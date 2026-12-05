module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Song, Kai Wan, Zhenyu Liao, Giuseppe
   Caire, "An Achievable and Analytic Solution to Information Bottleneck for Gaussian Mixtures",
   arXiv:2302.03549 (v1), https://arxiv.org/abs/2302.03549. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2302_03549.Defs

import PaperLib.Statistics.Bayesian.SmoothedNegentropy
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Soft Quantization Channel, Variational Rate Bound, and Classification Error

Nonlinear-plus-Gaussian channel, Bayesian posterior mean $\mathbb{E}[Y \mid X] = \tanh(\beta X)$,
soft quantization channel $T = \alpha \tanh(\beta X) + \widehat{N}$ with $\widehat{N} \sim
\mathcal{N}(0, 1)$, density and moments $f(\beta), g(\beta)$ of $\widehat{X} = \tanh(\beta X)$,
bimodal variational complexity bound, and sign-decoding error from `arXiv:2302.03549v1`.

## Main declarations
* `additiveGaussianKernel`, `additiveCondDensity`, `ibRelevance_additiveGaussianKernel_eq_integral`,
  `bpskPosteriorMean_eq_tanh`, `bpskPosteriorKernel`, `integral_bipolarSign_bpskPosteriorKernel`.
* `softQuantKernel`, `softQuantRelevance`, `ibSoftQuantOptimalRate`, `tanhObsMap`, `tanhGmmMeasure`,
  `tanhObsChannel`, `tanhGmmDensity`, `softMomentF`, `softMomentG`, `tanhGmmMeasure_eq_withDensity`,
  `ibComplexity_softQuantKernel_eq_mutualInfo_tanhGmmMeasure`,
  `one_add_softMomentF_sub_two_softMomentG_pos`, `softVariationalDensity`,
  `ibComplexity_softQuantKernel_ne_top`, `toReal_ibComplexity_softQuantKernel_le_three_parts`,
  `toReal_ibComplexity_softQuantKernel_le_variational`, `misclassProb_softQuantKernel`.

## Source correspondence
* `\label{sec: main_results}`, `\label{eq:conditional proba}`
  (`paper_v7.tex:376-403`): `additiveGaussianKernel`, `additiveCondDensity`,
  `additiveGaussianKernel_comp_awgnBpskKernel_eq_withDensity`,
  `ibRelevance_additiveGaussianKernel_eq_integral`.
* `\label{subsec:tanh}`,
  `\label{eq:variation IB constr 2}` (`paper_v7.tex:520-541, 3403-3405`): `bpskPosteriorKernel`,
  `bpskPosteriorMean_eq_tanh`, `gmmMeasure_compProd_bpskPosteriorKernel_swap`,
  `integral_bipolarSign_bpskPosteriorKernel`, `softQuantKernel`, `softQuantRelevance`,
  `ibSoftQuantOptimalRate`, `ibSoftQuantOptimalRate_le_ibOptimalRate`, `tanhObsMap`,
  `tanhGmmMeasure`, `tanhObsChannel`, `ibComplexity_softQuantKernel_eq_mutualInfo_tanhGmmMeasure`.
* `\label{eq:p_yhat}`, `\label{eq:UB}`
  (`paper_v7.tex:558-576, 3407-3438, 3471-3480`): `tanhGmmDensity`, `tanhGmmMeasure_eq_withDensity`,
  `softMomentF`, `softMomentG`, `softMomentG_eq_two_mul_setIntegral_Ioo_neg`,
  `one_add_softMomentF_sub_two_softMomentG_pos`, `softVariationalDensity`,
  `integral_tanhGmmMeasure_half_sq_gaussianReal`,
  `toReal_ibComplexity_softQuantKernel_le_variational`,
  `toReal_ibComplexity_softQuantKernel_le_three_parts`.
* `\label{prop:soft_quantization}`,
  `\label{eq: error_c}` (`paper_v7.tex:786-802, 3597-3619`): `misclassProb_softQuantKernel`.

## Formalization Notes
None.
-/

public section
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2302_03549
private lemma ac_and_llr_withDensity {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p q : ℝ → ℝ} (hp_m : Measurable p) (hq_m : Measurable q) (hp : ∀ t, 0 < p t)
    (hq : ∀ t, 0 < q t) (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (p t))
    (hν : ν = volume.withDensity fun t ↦ ENNReal.ofReal (q t)) :
    μ ≪ ν ∧ llr μ ν =ᵐ[μ] fun t ↦ log (p t / q t) := by
  have hac_p : μ ≪ volume := hμ ▸ withDensity_absolutelyContinuous _ _
  have hac_q : ν ≪ volume := hν ▸ withDensity_absolutelyContinuous _ _
  have hvol_q : volume ≪ ν := Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
    have h0' : ∫⁻ t in s, ENNReal.ofReal (q t) = 0 := by rwa [← withDensity_apply _ hs, ← hν]
    have hae : ∀ᵐ t ∂volume.restrict s, False := by
      filter_upwards [(lintegral_eq_zero_iff hq_m.ennreal_ofReal).mp h0'] with t ht
      exact (ENNReal.ofReal_pos.mpr (hq t)).ne' ht
    simpa [ae_iff] using hae
  refine ⟨hac_p.trans hvol_q, hac_p.ae_le ?_⟩; filter_upwards [hvol_q.ae_le
    (Measure.rnDeriv_eq_div hac_p hac_q), hμ ▸ volume.rnDeriv_withDensity hp_m.ennreal_ofReal,
    hν ▸ volume.rnDeriv_withDensity hq_m.ennreal_ofReal] with t h1 h2 h3
  rw [llr, h1, h2, h3, ENNReal.toReal_div, ENNReal.toReal_ofReal (hp t).le,
    ENNReal.toReal_ofReal (hq t).le]
private lemma isProbabilityMeasure_map_of_measurable (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf : Measurable f) : IsProbabilityMeasure (ν.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩
/-! ### Generic nonlinear-plus-Gaussian channel and conditional output densities -/
/-- Generic nonlinear-plus-unit-Gaussian Markov channel $x \mapsto \mathcal{N}(f(x), 1)$. -/
noncomputable def additiveGaussianKernel (f : ℝ → ℝ) (hf : Measurable f) : Kernel ℝ ℝ :=
  ⟨fun x ↦ gaussianReal (f x) 1, measurable_gaussianReal.comp (hf.prodMk measurable_const)⟩
lemma additiveGaussianKernel_def (f : ℝ → ℝ) (hf : Measurable f) (x : ℝ) :
    additiveGaussianKernel f hf x = gaussianReal (f x) 1 := by rfl
@[simp] theorem additiveGaussianKernel_apply (f : ℝ → ℝ) (hf : Measurable f) (x : ℝ) :
    additiveGaussianKernel f hf x = gaussianReal (f x) 1 := by rfl
instance instIsMarkovKernelAdditiveGaussianKernel (f : ℝ → ℝ) (hf : Measurable f) :
    IsMarkovKernel (additiveGaussianKernel f hf) :=
  ⟨fun x ↦ by rw [additiveGaussianKernel_apply]; infer_instance⟩
/-- Conditional Lebesgue density $p_{T \mid Y}(t \mid b)$ of $T = f(X) + N$ given $Y = b$. -/
noncomputable def additiveCondDensity (β : ℝ) (f : ℝ → ℝ) (b : Bool) (t : ℝ) : ℝ :=
  ∫ x, (sqrt (2 * π))⁻¹ * Real.exp (-(x - β * bipolarSign b) ^ 2 / 2) * gaussianPDFReal (f x) 1 t
lemma additiveCondDensity_def (β : ℝ) (f : ℝ → ℝ) (b : Bool) (t : ℝ) : additiveCondDensity β f b t =
    ∫ x, (sqrt (2 * π))⁻¹ * Real.exp (-(x - β * bipolarSign b) ^ 2 / 2) *
      gaussianPDFReal (f x) 1 t := by rfl
private lemma gaussianPDFReal_unit_eq (m x : ℝ) : gaussianPDFReal m 1 x =
    (sqrt (2 * π))⁻¹ * Real.exp (-(x - m) ^ 2 / 2) := by simp [gaussianPDFReal]
private lemma gaussianPDFReal_unit_le (m x : ℝ) : gaussianPDFReal m 1 x ≤ (sqrt (2 * π))⁻¹ := by
  rw [gaussianPDFReal_unit_eq]; exact mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (by linarith [sq_nonneg (x - m)]))
private lemma integrable_additiveCondDensity_integrand (β : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (b : Bool) (t : ℝ) : Integrable (fun x ↦ (sqrt (2 * π))⁻¹ *
      Real.exp (-(x - β * bipolarSign b) ^ 2 / 2) * gaussianPDFReal (f x) 1 t) := by
  refine ((integrable_gaussianPDFReal (β * bipolarSign b) 1).mul_const
    (sqrt (2 * π))⁻¹).mono' (by simp only [gaussianPDFReal_unit_eq]; fun_prop)
    (Eventually.of_forall fun x ↦ by
      rw [norm_of_nonneg (mul_nonneg (by positivity) (gaussianPDFReal_nonneg (f x) 1 t)),
        ← gaussianPDFReal_unit_eq (β * bipolarSign b) x]
      exact mul_le_mul_of_nonneg_left (gaussianPDFReal_unit_le _ t) (gaussianPDFReal_nonneg _ 1 x))
theorem additiveCondDensity_eq_integral_awgnBpskKernel (β : ℝ) (f : ℝ → ℝ) (b : Bool) (t : ℝ) :
    additiveCondDensity β f b t = ∫ x, gaussianPDFReal (f x) 1 t ∂awgnBpskKernel β b := by
  rw [awgnBpskKernel_apply, gaussianReal_of_var_ne_zero _ one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ 1)
      (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top), additiveCondDensity_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [toReal_gaussianPDF, smul_eq_mul, gaussianPDFReal_unit_eq (β * bipolarSign b) x])
private lemma additiveCondDensity_eq_smoothedPDF (β : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (b : Bool)
    (t : ℝ) : additiveCondDensity β f b t =
      gaussianSmoothedPDF ((awgnBpskKernel β b).map f) 1 t := by
  rw [additiveCondDensity_eq_integral_awgnBpskKernel, gaussianSmoothedPDF_def, toNNReal_one,
    integral_map hf.aemeasurable (by simp only [gaussianPDFReal_unit_eq]; fun_prop)]
theorem additiveCondDensity_pos (β : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (b : Bool) (t : ℝ) :
    0 < additiveCondDensity β f b t := by
  have := isProbabilityMeasure_map_of_measurable (awgnBpskKernel β b) hf
  rw [additiveCondDensity_eq_smoothedPDF β hf b t]; exact gaussianSmoothedPDF_pos _ zero_lt_one t
theorem additiveCondDensity_nonneg (β : ℝ) (f : ℝ → ℝ) (b : Bool) (t : ℝ) :
    0 ≤ additiveCondDensity β f b t :=
  integral_nonneg fun x ↦ mul_nonneg (by positivity) (gaussianPDFReal_nonneg (f x) 1 t)
private lemma measurable_additiveCondDensity (β : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (b : Bool) :
    Measurable (additiveCondDensity β f b) := by
  have := isProbabilityMeasure_map_of_measurable (awgnBpskKernel β b) hf
  rw [funext (additiveCondDensity_eq_smoothedPDF β hf b)]; exact (continuous_iff_continuousAt.mpr
    fun t ↦ (hasDerivAt_gaussianSmoothedPDF _ zero_lt_one t).continuousAt).measurable
private lemma additiveGaussianKernel_bind_eq_withDensity (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf : Measurable f) : additiveGaussianKernel f hf ∘ₘ ν =
      volume.withDensity fun t ↦ ENNReal.ofReal (gaussianSmoothedPDF (ν.map f) 1 t) := by
  ext s hs; rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable, withDensity_apply _ hs]
  have hg_m : Measurable (Function.uncurry fun x t : ℝ ↦
      ENNReal.ofReal (gaussianPDFReal (f x) 1 t)) := by
    simp only [Function.uncurry_def, gaussianPDFReal_unit_eq]; fun_prop
  have hlhs : (∫⁻ x, additiveGaussianKernel f hf x s ∂ν) =
      ∫⁻ x, (∫⁻ t in s, ENNReal.ofReal (gaussianPDFReal (f x) 1 t)) ∂ν := lintegral_congr fun x ↦
    by rw [additiveGaussianKernel_apply, gaussianReal_of_var_ne_zero _ one_ne_zero,
      withDensity_apply _ hs]; rfl
  rw [hlhs, lintegral_lintegral_swap hg_m.aemeasurable]
  refine setLIntegral_congr_fun hs fun t _ ↦ ?_
  have hc : Continuous fun u : ℝ ↦ gaussianPDFReal u 1 t := by
    simp only [gaussianPDFReal_unit_eq]; fun_prop
  have hint : Integrable (fun x ↦ gaussianPDFReal (f x) 1 t) ν :=
    (integrable_const (sqrt (2 * π))⁻¹).mono' (hc.measurable.comp hf).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [norm_of_nonneg (gaussianPDFReal_nonneg _ 1 t)]; exact gaussianPDFReal_unit_le _ t)
  rw [gaussianSmoothedPDF_def, toNNReal_one, integral_map hf.aemeasurable
    hc.aestronglyMeasurable, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x ↦ gaussianPDFReal_nonneg (f x) 1 t)]
/-- Composing `additiveGaussianKernel f hf` with `awgnBpskKernel β` yields the probability measure
with Lebesgue density `additiveCondDensity β f b`. -/
theorem additiveGaussianKernel_comp_awgnBpskKernel_eq_withDensity (β : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) (b : Bool) : (additiveGaussianKernel f hf ∘ₖ awgnBpskKernel β) b =
      volume.withDensity fun t ↦ ENNReal.ofReal (additiveCondDensity β f b t) := by
  rw [Kernel.comp_apply, additiveGaussianKernel_bind_eq_withDensity (awgnBpskKernel β b) hf]
  simp_rw [additiveCondDensity_eq_smoothedPDF β hf b]
/-- Differential-entropy integral formula for the prediction relevance $I(Y; T)$ of a bounded
measurable nonlinear-plus-Gaussian channel $T = f(X) + N$. -/
theorem ibRelevance_additiveGaussianKernel_eq_integral (β : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) : ibRelevance β (additiveGaussianKernel f hf) =
      -(∫ t, (additiveCondDensity β f true t + additiveCondDensity β f false t) / 2 *
          log ((additiveCondDensity β f true t + additiveCondDensity β f false t) / 2)) +
        (∫ t, additiveCondDensity β f true t / 2 * log (additiveCondDensity β f true t)) +
        ∫ t, additiveCondDensity β f false t / 2 * log (additiveCondDensity β f false t) := by
  rcases hf_bdd with ⟨C, hC⟩; let p₁ := additiveCondDensity β f true
  let κ : Kernel Bool ℝ := additiveGaussianKernel f hf ∘ₖ awgnBpskKernel β
  let p₀ := additiveCondDensity β f false; let pm : ℝ → ℝ := fun t ↦ (p₁ t + p₀ t) / 2
  have hp_m : ∀ b, Measurable (additiveCondDensity β f b) := measurable_additiveCondDensity β hf
  have hpm_m : Measurable pm := ((hp_m true).add (hp_m false)).div_const 2
  have hpm_sm : pm = gaussianSmoothedPDF ((gmmMeasure β).map f) 1 := funext fun t ↦ by
    have hc : Continuous fun u : ℝ ↦ gaussianPDFReal u 1 t := by
      simp only [gaussianPDFReal_unit_eq]; fun_prop
    rw [gaussianSmoothedPDF_def, toNNReal_one, integral_map hf.aemeasurable
      hc.aestronglyMeasurable, integral_gmmMeasure]; dsimp only [pm, p₁, p₀]
    rw [additiveCondDensity_def, additiveCondDensity_def,
      ← integral_add (integrable_additiveCondDensity_integrand β hf true t)
        (integrable_additiveCondDensity_integrand β hf false t), ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [gmmDensity_def, gaussianPDFReal_unit_eq]; ring)
  have hμ_wd : κ ∘ₘ uniformBoolMeasure = volume.withDensity fun t ↦ ENNReal.ofReal (pm t) := by
    rw [← Measure.comp_assoc, ← gmmMeasure_def,
      additiveGaussianKernel_bind_eq_withDensity (gmmMeasure β) hf, ← hpm_sm]
  have hmem (ν : Measure ℝ) [IsProbabilityMeasure ν] : MemLp id 2 (ν.map f) := by
    have := isProbabilityMeasure_map_of_measurable ν hf
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id,
      integrable_map_measure (by fun_prop) hf.aemeasurable]
    exact (integrable_const (C ^ 2)).mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
      rw [Function.comp_apply, id_eq, norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr ((hC x).trans (le_abs_self C)))
  have hp_int (b : Bool) :
      Integrable fun t ↦ additiveCondDensity β f b t * log (additiveCondDensity β f b t) := by
    have := isProbabilityMeasure_map_of_measurable (awgnBpskKernel β b) hf
    simpa only [additiveCondDensity_eq_smoothedPDF β hf b] using
      integrable_gaussianSmoothedNegentropy ((awgnBpskKernel β b).map f) (hmem _) zero_lt_one
  have hpm_int : Integrable fun t ↦ pm t * log (pm t) := by
    have := isProbabilityMeasure_map_of_measurable (gmmMeasure β) hf
    simpa only [← hpm_sm] using integrable_gaussianSmoothedNegentropy ((gmmMeasure β).map f)
      (hmem _) zero_lt_one
  have hpm_pos (t : ℝ) : 0 < pm t := by
    dsimp [pm, p₀, p₁]; linarith [additiveCondDensity_pos β hf true t,
      additiveCondDensity_pos β hf false t]
  have hcross_int (b : Bool) : Integrable fun t ↦ additiveCondDensity β f b t * log (pm t) :=
    (hpm_int.norm.const_mul 2).mono' (by have := hp_m b; fun_prop) (Eventually.of_forall fun t ↦ by
      have hle : additiveCondDensity β f b t ≤ 2 * pm t := by
        cases b <;> dsimp [pm, p₀, p₁] <;>
          linarith [additiveCondDensity_nonneg β f true t, additiveCondDensity_nonneg β f false t]
      rw [norm_eq_abs, norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (additiveCondDensity_nonneg β f b t), abs_of_pos (hpm_pos t), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _))
  have hkl (b : Bool) : (klDiv (κ b) (κ ∘ₘ uniformBoolMeasure)).toReal =
      (∫ t, additiveCondDensity β f b t * log (additiveCondDensity β f b t)) -
        ∫ t, additiveCondDensity β f b t * log (pm t) := by
    have : IsProbabilityMeasure (κ b) := inferInstance
    have : IsProbabilityMeasure (κ ∘ₘ uniformBoolMeasure) := inferInstance
    obtain ⟨hac_bm, hllr_ae⟩ := ac_and_llr_withDensity (hp_m b) hpm_m
      (additiveCondDensity_pos β hf b) hpm_pos
      (additiveGaussianKernel_comp_awgnBpskKernel_eq_withDensity β hf b) hμ_wd
    rw [toReal_klDiv_of_measure_eq hac_bm (by simp), integral_congr_ae hllr_ae,
      additiveGaussianKernel_comp_awgnBpskKernel_eq_withDensity β hf b,
      integral_withDensity_eq_integral_toReal_smul (hp_m b).ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_sub (hp_int b)
          (hcross_int b)]; exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (additiveCondDensity_nonneg β f b t), smul_eq_mul,
        log_div (additiveCondDensity_pos β hf b t).ne' (hpm_pos t).ne', mul_sub])
  have hmi : mutualInfo (uniformBoolMeasure ⊗ₘ κ) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) *
      klDiv (κ false) (κ ∘ₘ uniformBoolMeasure) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) *
      klDiv (κ true) (κ ∘ₘ uniformBoolMeasure) := by
    rw [← channelMutualInfo_def, channelMutualInfo_eq_lintegral_klDiv]
    nth_rw 1 [uniformBoolMeasure_def]; simp [lintegral_dirac, ENNReal.smul_def, smul_eq_mul]
  have hfin_b (b : Bool) : klDiv (κ b) (κ ∘ₘ uniformBoolMeasure) ≠ ∞ :=
    ((klDiv_apply_comp_uniformBoolMeasure_le_log_two κ b).trans_lt ENNReal.ofReal_lt_top).ne
  rw [ibRelevance_def, hmi, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (hfin_b false)) (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin_b true)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, hkl false, hkl true]; simp only [ENNReal.coe_toReal, NNReal.coe_inv,
    NNReal.coe_two]; have hsum_pm : 2⁻¹ * (∫ t, p₀ t * log (pm t)) +
      2⁻¹ * (∫ t, p₁ t * log (pm t)) = ∫ t, pm t * log (pm t) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hcross_int false).const_mul _) ((hcross_int true).const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp [pm]; ring)
  have hdiv (b : Bool) : 2⁻¹ * (∫ t, additiveCondDensity β f b t *
      log (additiveCondDensity β f b t)) =
        ∫ t, additiveCondDensity β f b t / 2 * log (additiveCondDensity β f b t) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  linarith [hdiv true, hdiv false]
/-! ### Bayesian posterior kernel and MMSE conditional expectation -/
/-- Exact posterior mean formula for the symmetric BPSK source under unit-variance AWGN. -/
theorem bpskPosteriorMean_eq_tanh (β x : ℝ) :
    (gaussianPDFReal β 1 x - gaussianPDFReal (-β) 1 x) / (2 * gmmDensity β x) = tanh (β * x) := by
  have hnum : gaussianPDFReal β 1 x - gaussianPDFReal (-β) 1 x =
      2 * ((sqrt (2 * π))⁻¹ * Real.exp (-(x ^ 2 + β ^ 2) / 2)) * sinh (β * x) := by
    rw [gaussianPDFReal_unit_eq, gaussianPDFReal_unit_eq, sinh_eq,
      show -(x - β) ^ 2 / 2 = -(x ^ 2 + β ^ 2) / 2 + β * x by ring,
      show -(x - -β) ^ 2 / 2 = -(x ^ 2 + β ^ 2) / 2 + -(β * x) by ring, exp_add, exp_add]; ring
  have hden : 2 * gmmDensity β x =
      2 * ((sqrt (2 * π))⁻¹ * Real.exp (-(x ^ 2 + β ^ 2) / 2)) * cosh (β * x) := by
    rw [gmmDensity_eq_exp_mul_cosh]; ring
  rw [hnum, hden, mul_div_mul_left _ _ (by positivity), ← tanh_eq_sinh_div_cosh]
private lemma measurable_bpskPosteriorWeight (β m : ℝ) :
    Measurable fun x ↦ ENNReal.ofReal (gaussianPDFReal m 1 x / (2 * gmmDensity β x)) :=
  ((measurable_gaussianPDFReal m 1).div
    ((continuous_gmmDensity β).measurable.const_mul 2)).ennreal_ofReal
/-- Bayesian posterior Markov kernel $P_{Y \mid X}$ of $Y \in \mathrm{Bool}$ given $X = x$. -/
noncomputable def bpskPosteriorKernel (β : ℝ) : Kernel ℝ Bool :=
  ⟨fun x ↦ ENNReal.ofReal (gaussianPDFReal (-β) 1 x / (2 * gmmDensity β x)) • Measure.dirac false +
    ENNReal.ofReal (gaussianPDFReal β 1 x / (2 * gmmDensity β x)) • Measure.dirac true,
   ((measurable_bpskPosteriorWeight β (-β)).smul_measure _).add
    ((measurable_bpskPosteriorWeight β β).smul_measure _)⟩
lemma bpskPosteriorKernel_def (β x : ℝ) : bpskPosteriorKernel β x =
    ENNReal.ofReal (gaussianPDFReal (-β) 1 x / (2 * gmmDensity β x)) • Measure.dirac false +
      ENNReal.ofReal (gaussianPDFReal β 1 x / (2 * gmmDensity β x)) • Measure.dirac true := by rfl
instance instIsMarkovKernelBpskPosteriorKernel (β : ℝ) : IsMarkovKernel (bpskPosteriorKernel β) :=
  ⟨fun x ↦ ⟨by
    have hd : 0 < 2 * gmmDensity β x := mul_pos zero_lt_two (gmmDensity_pos β x)
    have hpos : 0 < gaussianPDFReal (-β) 1 x + gaussianPDFReal β 1 x := by
      linarith [gaussianPDFReal_pos (-β) 1 x one_ne_zero, gaussianPDFReal_pos β 1 x one_ne_zero]
    rw [bpskPosteriorKernel_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (div_nonneg
        (gaussianPDFReal_nonneg _ 1 x) hd.le) (div_nonneg (gaussianPDFReal_nonneg _ 1 x) hd.le),
      ← add_div, gmmDensity_def, show (gaussianPDFReal (-β) 1 x + gaussianPDFReal β 1 x) /
        (2 * ((gaussianPDFReal (-β) 1 x + gaussianPDFReal β 1 x) / 2)) = 1 by field_simp [hpos.ne'],
      ENNReal.ofReal_one]⟩⟩
/-- Bayes' rule for the BPSK-AWGN joint distribution via `bpskPosteriorKernel β`. -/
theorem gmmMeasure_compProd_bpskPosteriorKernel_swap (β : ℝ) :
    (gmmMeasure β ⊗ₘ bpskPosteriorKernel β).map Prod.swap = bpskAwgnJoint β := by
  classical refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply measurable_swap (hs.prod ht),
    show Prod.swap ⁻¹' (s ×ˢ t) = t ×ˢ s by ext ⟨x, b⟩; simp [and_comm],
    Measure.compProd_apply_prod ht hs, bpskAwgnJoint_def, Measure.compProd_apply_prod hs ht,
    ← lintegral_indicator hs, uniformBoolMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac, ENNReal.smul_def, ENNReal.smul_def,
    smul_eq_mul, smul_eq_mul, gmmMeasure_eq_withDensity,
    setLIntegral_withDensity_eq_setLIntegral_mul _
      (continuous_gmmDensity β).measurable.ennreal_ofReal
      (Kernel.measurable_coe (bpskPosteriorKernel β) hs) ht]
  have hbr (b : Bool) : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * s.indicator (fun b ↦ awgnBpskKernel β b t) b =
      ∫⁻ x in t, ENNReal.ofReal (gmmDensity β x) * (ENNReal.ofReal
        (gaussianPDFReal (β * bipolarSign b) 1 x / (2 * gmmDensity β x)) * Measure.dirac b s) := by
    by_cases hb : b ∈ s
    · rw [indicator_of_mem hb, Measure.dirac_apply' b hs, indicator_of_mem hb, Pi.one_apply,
        awgnBpskKernel_apply, gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ ht,
        show ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) by
          rw [← NNReal.coe_two, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal],
        ← lintegral_const_mul _ (measurable_gaussianPDF _ 1)]
      refine setLIntegral_congr_fun ht fun x _ ↦ ?_; have hgpos := gmmDensity_pos β x
      dsimp only [gaussianPDF]; rw [mul_one, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hgpos.le]; congr 1; field_simp [hgpos.ne']
    · simp [hb, Measure.dirac_apply' b hs]
  have hf := hbr false; have htr := hbr true
  simp only [bipolarSign_false, mul_neg, mul_one, bipolarSign_true] at hf htr
  rw [hf, htr, ← lintegral_add_left (by have := continuous_gmmDensity β; fun_prop)]
  exact setLIntegral_congr_fun ht fun x _ ↦ by
    simp [Pi.mul_apply, bpskPosteriorKernel_def, smul_eq_mul, mul_add]
/-- The Bayesian posterior expectation $\mathbb{E}[Y \mid X = x]$ equals $\tanh(\beta x)$. -/
theorem integral_bipolarSign_bpskPosteriorKernel (β x : ℝ) :
    ∫ b, bipolarSign b ∂bpskPosteriorKernel β x = tanh (β * x) := by
  have hd : 0 < 2 * gmmDensity β x := mul_pos zero_lt_two (gmmDensity_pos β x)
  rw [bpskPosteriorKernel_def, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (div_nonneg (gaussianPDFReal_nonneg _ 1 x) hd.le),
    ENNReal.toReal_ofReal (div_nonneg (gaussianPDFReal_nonneg _ 1 x) hd.le), bipolarSign_false,
    bipolarSign_true, smul_eq_mul, smul_eq_mul, ← bpskPosteriorMean_eq_tanh]; ring
/-! ### Soft quantization channel, preprocessed observation law, and moment bounds -/
/-- Hyperbolic-tangent soft quantization preprocessing map $\widehat{X} = \tanh(\beta X)$. -/
noncomputable def tanhObsMap (β x : ℝ) : ℝ := tanh (β * x)
lemma tanhObsMap_def (β x : ℝ) : tanhObsMap β x = tanh (β * x) := by rfl
@[simp] theorem tanhObsMap_apply (β x : ℝ) : tanhObsMap β x = tanh (β * x) := by rfl
@[fun_prop] theorem measurable_tanhObsMap (β : ℝ) : Measurable (tanhObsMap β) := by
  unfold tanhObsMap; fun_prop
theorem tanhObsMap_mem_Ioo (β x : ℝ) : tanhObsMap β x ∈ Ioo (-1 : ℝ) 1 :=
  tanh_bijOn.mapsTo (mem_univ (β * x))
theorem tanhObsMap_injective {β : ℝ} (hβ : β ≠ 0) : Function.Injective (tanhObsMap β) :=
  fun _ _ h ↦ mul_right_injective₀ hβ (tanh_injective h)
/-- Marginal distribution of the soft-quantized observation $\widehat{X} = \tanh(\beta X)$. -/
noncomputable def tanhGmmMeasure (β : ℝ) : Measure ℝ := (gmmMeasure β).map (tanhObsMap β)
lemma tanhGmmMeasure_def (β : ℝ) : tanhGmmMeasure β = (gmmMeasure β).map (tanhObsMap β) := by rfl
instance instIsProbabilityMeasureTanhGmmMeasure (β : ℝ) : IsProbabilityMeasure (tanhGmmMeasure β) :=
  isProbabilityMeasure_map_of_measurable (gmmMeasure β) (measurable_tanhObsMap β)
/-- Unit-variance Gaussian channel $u \mapsto \mathcal{N}(\alpha u, 1)$ from $\widehat{X}$. -/
noncomputable def tanhObsChannel (α : ℝ) : Kernel ℝ ℝ := ⟨fun u ↦ gaussianReal (α * u) 1,
  measurable_gaussianReal.comp ((by fun_prop : Measurable fun u ↦ α * u).prodMk measurable_const)⟩
lemma tanhObsChannel_def (α u : ℝ) : tanhObsChannel α u = gaussianReal (α * u) 1 := by rfl
@[simp] theorem tanhObsChannel_apply (α u : ℝ) :
    tanhObsChannel α u = gaussianReal (α * u) 1 := by rfl
instance instIsMarkovKernelTanhObsChannel (α : ℝ) : IsMarkovKernel (tanhObsChannel α) :=
  ⟨fun u ↦ by rw [tanhObsChannel_apply]; infer_instance⟩
/-- Soft quantization representation channel $x \mapsto \mathcal{N}(\alpha \tanh(\beta x), 1)$. -/
noncomputable def softQuantKernel (β α : ℝ) : Kernel ℝ ℝ :=
  ⟨fun x ↦ gaussianReal (α * tanh (β * x)) 1, measurable_gaussianReal.comp
    ((by fun_prop : Measurable fun x ↦ α * tanh (β * x)).prodMk measurable_const)⟩
lemma softQuantKernel_def (β α x : ℝ) :
    softQuantKernel β α x = gaussianReal (α * tanh (β * x)) 1 := by rfl
@[simp] theorem softQuantKernel_apply (β α x : ℝ) :
    softQuantKernel β α x = gaussianReal (α * tanh (β * x)) 1 := by rfl
instance instIsMarkovKernelSoftQuantKernel (β α : ℝ) : IsMarkovKernel (softQuantKernel β α) :=
  ⟨fun x ↦ by rw [softQuantKernel_apply]; infer_instance⟩
/-- Exact complexity preservation $I(X; T) = I(\widehat{X}; T)$ for all $\beta, \alpha$. -/
theorem ibComplexity_softQuantKernel_eq_mutualInfo_tanhGmmMeasure (β α : ℝ) :
    ibComplexity β (softQuantKernel β α) = mutualInfo (tanhGmmMeasure β ⊗ₘ tanhObsChannel α) := by
  have h : softQuantKernel β α = (tanhObsChannel α).comap (tanhObsMap β)
    (measurable_tanhObsMap β) := by ext x s _; simp
  rw [h, ibComplexity_comap_eq, tanhGmmMeasure_def]
/-- Prediction relevance $I(Y; T)$ achieved by the soft quantization channel at gain $\alpha$. -/
noncomputable def softQuantRelevance (β α : ℝ) : ℝ := ibRelevance β (softQuantKernel β α)
lemma softQuantRelevance_def (β α : ℝ) :
    softQuantRelevance β α = ibRelevance β (softQuantKernel β α) := by rfl
/-- Set of relevance values achievable by gains $\alpha \ge 0$ satisfying $I(X; T) \le R$. -/
def ibSoftQuantAchievableSet (β R : ℝ) : Set ℝ := {v | ∃ α ≥ (0 : ℝ),
  ibComplexity β (softQuantKernel β α) ≤ ENNReal.ofReal R ∧ v = softQuantRelevance β α}
lemma mem_ibSoftQuantAchievableSet_iff (β R v : ℝ) : v ∈ ibSoftQuantAchievableSet β R ↔ ∃ α ≥ 0,
    ibComplexity β (softQuantKernel β α) ≤ ENNReal.ofReal R ∧ v = softQuantRelevance β α := by rfl
/-- Optimal relevance curve of the soft-quantization subproblem over $\alpha \ge 0$. -/
noncomputable def ibSoftQuantOptimalRate (β R : ℝ) : ℝ := sSup (ibSoftQuantAchievableSet β R)
lemma ibSoftQuantOptimalRate_def (β R : ℝ) :
    ibSoftQuantOptimalRate β R = sSup (ibSoftQuantAchievableSet β R) := by rfl
private lemma zero_mem_and_subset_ibSoftQuantAchievableSet (β R : ℝ) :
    (0 : ℝ) ∈ ibSoftQuantAchievableSet β R ∧
      ibSoftQuantAchievableSet β R ⊆ ibAchievableSet β R := by
  have h0 : softQuantKernel β 0 = Kernel.const ℝ (gaussianReal 0 1) := by ext x s _; simp
  refine ⟨⟨0, le_rfl, by simp [h0], by simp [softQuantRelevance_def, h0]⟩, ?_⟩
  rintro v ⟨α, -, hR, rfl⟩; rw [mem_ibAchievableSet_iff]; exact ⟨_, inferInstance, hR, rfl⟩
theorem softQuantRelevance_le_ibSoftQuantOptimalRate (β R : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hR : ibComplexity β (softQuantKernel β α) ≤ ENNReal.ofReal R) :
    softQuantRelevance β α ≤ ibSoftQuantOptimalRate β R :=
  le_csSup ((bddAbove_ibAchievableSet β R).mono
    (zero_mem_and_subset_ibSoftQuantAchievableSet β R).2) ⟨α, hα, hR, rfl⟩
theorem ibSoftQuantOptimalRate_nonneg (β R : ℝ) : 0 ≤ ibSoftQuantOptimalRate β R :=
  le_csSup ((bddAbove_ibAchievableSet β R).mono
    (zero_mem_and_subset_ibSoftQuantAchievableSet β R).2)
    (zero_mem_and_subset_ibSoftQuantAchievableSet β R).1
theorem ibSoftQuantOptimalRate_le_ibOptimalRate (β R : ℝ) :
    ibSoftQuantOptimalRate β R ≤ ibOptimalRate β R := by
  rw [ibSoftQuantOptimalRate_def, ibOptimalRate_def]; exact csSup_le_csSup
    (bddAbove_ibAchievableSet β R) ⟨0, (zero_mem_and_subset_ibSoftQuantAchievableSet β R).1⟩
    (zero_mem_and_subset_ibSoftQuantAchievableSet β R).2
/-- Closed-form Lebesgue density $p_{\widehat{X}}(u)$ of $\widehat{X} = \tanh(\beta X)$. -/
noncomputable def tanhGmmDensity (β u : ℝ) : ℝ := if u ∈ Ioo (-1 : ℝ) 1 then
  (β * sqrt (2 * π))⁻¹ * Real.exp (-((β⁻¹ * artanh u) ^ 2 + β ^ 2) / 2) *
    (1 - u ^ 2) ^ (-(3 / 2 : ℝ)) else 0
lemma tanhGmmDensity_def (β u : ℝ) : tanhGmmDensity β u = if u ∈ Ioo (-1 : ℝ) 1 then
    (β * sqrt (2 * π))⁻¹ * Real.exp (-((β⁻¹ * artanh u) ^ 2 + β ^ 2) / 2) *
      (1 - u ^ 2) ^ (-(3 / 2 : ℝ)) else 0 := by rfl
theorem tanhGmmDensity_nonneg {β : ℝ} (hβ : 0 ≤ β) (u : ℝ) : 0 ≤ tanhGmmDensity β u := by
  rw [tanhGmmDensity_def]; split_ifs with hu
  · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (mul_nonneg hβ (by positivity))) (exp_nonneg _))
      (rpow_nonneg (by nlinarith [hu.1, hu.2]) _)
  · exact le_rfl
theorem tanhGmmDensity_even (β u : ℝ) : tanhGmmDensity β (-u) = tanhGmmDensity β u := by
  by_cases hu : u ∈ Ioo (-1 : ℝ) 1
  · have hnu : -u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    simp [tanhGmmDensity_def, hu, hnu, artanh_neg_eq_neg_artanh]
  · have hnu : -u ∉ Ioo (-1 : ℝ) 1 := fun h ↦ hu ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [tanhGmmDensity_def, hu, hnu]
private lemma measurable_tanhGmmDensity (β : ℝ) : Measurable (tanhGmmDensity β) :=
  ContinuousOn.measurable_piecewise ((continuousOn_const.mul
    (((((continuousOn_const.mul continuousOn_artanh).pow 2).add
      continuousOn_const).neg.div_const 2).rexp)).mul ((continuousOn_const.sub
        (continuousOn_id.pow 2)).rpow_const fun u hu ↦ Or.inl
          (by dsimp only [Pi.sub_apply, Pi.pow_apply, id_eq]; nlinarith [hu.1, hu.2])))
    continuousOn_const measurableSet_Ioo
/-- For $\beta > 0$, `tanhGmmMeasure β` has Lebesgue density `tanhGmmDensity β`. -/
theorem tanhGmmMeasure_eq_withDensity {β : ℝ} (hβ : 0 < β) :
    tanhGmmMeasure β = volume.withDensity (fun u ↦ ENNReal.ofReal (tanhGmmDensity β u)) := by
  ext s hs; rw [tanhGmmMeasure_def, Measure.map_apply (measurable_tanhObsMap β) hs,
    gmmMeasure_eq_withDensity, withDensity_apply _ (measurable_tanhObsMap β hs),
    withDensity_apply _ hs]
  let A : Set ℝ := s ∩ Ioo (-1 : ℝ) 1; have hA : MeasurableSet A := hs.inter measurableSet_Ioo
  let φ (u : ℝ) : ℝ := β⁻¹ * artanh u
  have hφ_img : φ '' A = tanhObsMap β ⁻¹' s := by
    ext x; simp only [A, φ, mem_image, mem_inter_iff, mem_preimage, tanhObsMap_apply]
    exact ⟨fun ⟨u, ⟨hus, huI⟩, hx⟩ ↦ by rwa [← hx, mul_inv_cancel_left₀ hβ.ne', tanh_artanh huI],
      fun hxs ↦ ⟨tanh (β * x), ⟨hxs, tanh_bijOn.mapsTo (mem_univ _)⟩,
        by rw [artanh_tanh, inv_mul_cancel_left₀ hβ.ne']⟩⟩
  have hφ_deriv : ∀ u ∈ A, HasDerivWithinAt φ (β⁻¹ * (1 - u ^ 2)⁻¹) A u := fun u hu ↦ by
    simpa only [mul_comm (1 - u ^ 2)⁻¹ β⁻¹] using
      ((hasDerivAt_artanh hu.2).const_mul β⁻¹).hasDerivWithinAt
  have hφ_inj : InjOn φ A := fun _ hu₁ _ hu₂ heq ↦
    artanh_injOn hu₁.2 hu₂.2 (mul_left_cancel₀ (inv_ne_zero hβ.ne') heq)
  have hrhs : ∫⁻ u in s, ENNReal.ofReal (tanhGmmDensity β u) =
      ∫⁻ u in A, ENNReal.ofReal (tanhGmmDensity β u) := by
    rw [← lintegral_indicator hs, ← lintegral_indicator hA]; refine lintegral_congr fun u ↦ ?_
    by_cases huI : u ∈ Ioo (-1 : ℝ) 1 <;> by_cases hus : u ∈ s <;>
      simp only [A, mem_inter_iff, tanhGmmDensity_def, huI, hus, and_true, and_false,
        not_false_eq_true, indicator_of_mem, indicator_of_notMem, ↓reduceIte, ENNReal.ofReal_zero]
  rw [← hφ_img, lintegral_image_eq_lintegral_abs_deriv_mul hA hφ_deriv hφ_inj, hrhs]
  refine setLIntegral_congr_fun hA fun u hu ↦ ?_
  have hw : 0 < 1 - u ^ 2 := by nlinarith [hu.2.1, hu.2.2]
  have hd_pos : 0 < β⁻¹ * (1 - u ^ 2)⁻¹ := mul_pos (inv_pos.mpr hβ) (inv_pos.mpr hw)
  rw [abs_of_pos hd_pos, ← ENNReal.ofReal_mul hd_pos.le]; congr 1; rw [tanhGmmDensity_def]
  simp only [hu.2, ↓reduceIte, gmmDensity_eq_exp_mul_cosh, φ, mul_inv_cancel_left₀ hβ.ne',
    cosh_artanh hu.2, one_div, sqrt_eq_rpow (1 - u ^ 2)]
  have hrpow : (1 - u ^ 2)⁻¹ * ((1 - u ^ 2) ^ (2⁻¹ : ℝ))⁻¹ = (1 - u ^ 2) ^ (-(3 / 2 : ℝ)) := by
    rw [← rpow_neg_one (1 - u ^ 2), ← rpow_neg hw.le, ← rpow_add hw]; norm_num
  rw [mul_inv, ← hrpow]; ring
/-- Second moment $f(\beta) = \mathbb{E}[\widehat{X}^2] = \mathbb{E}[\tanh^2(\beta X)]$. -/
noncomputable def softMomentF (β : ℝ) : ℝ := ∫ u, u ^ 2 ∂tanhGmmMeasure β
lemma softMomentF_def (β : ℝ) : softMomentF β = ∫ u, u ^ 2 ∂tanhGmmMeasure β := by rfl
/-- First absolute moment $g(\beta) = \mathbb{E}[|\widehat{X}|] = \mathbb{E}[|\tanh(\beta X)|]$. -/
noncomputable def softMomentG (β : ℝ) : ℝ := ∫ u, |u| ∂tanhGmmMeasure β
lemma softMomentG_def (β : ℝ) : softMomentG β = ∫ u, |u| ∂tanhGmmMeasure β := by rfl
private lemma abs_tanh_lt_one (y : ℝ) : |tanh y| < 1 := abs_lt.mpr (tanh_bijOn.mapsTo (mem_univ y))
theorem ae_abs_lt_one_tanhGmmMeasure (β : ℝ) : ∀ᵐ u ∂tanhGmmMeasure β, |u| < 1 := by
  rw [tanhGmmMeasure_def, ae_map_iff (measurable_tanhObsMap β).aemeasurable
    (measurableSet_lt continuous_abs.measurable measurable_const)]
  exact Eventually.of_forall fun x ↦ abs_tanh_lt_one (β * x)
theorem integrable_sq_tanhGmmMeasure (β : ℝ) : Integrable (fun u ↦ u ^ 2) (tanhGmmMeasure β) := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_abs_lt_one_tanhGmmMeasure β] with u hu
  rw [norm_of_nonneg (sq_nonneg u), ← sq_abs]; nlinarith [abs_nonneg u]
theorem integrable_abs_tanhGmmMeasure (β : ℝ) : Integrable (fun u ↦ |u|) (tanhGmmMeasure β) := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_abs_lt_one_tanhGmmMeasure β] with u hu
  rw [norm_of_nonneg (abs_nonneg u)]; exact hu.le
theorem softMomentF_eq_integral_gmmMeasure (β : ℝ) :
    softMomentF β = ∫ x, (tanh (β * x)) ^ 2 ∂gmmMeasure β := by
  rw [softMomentF_def, tanhGmmMeasure_def,
    integral_map (measurable_tanhObsMap β).aemeasurable (by fun_prop)]; rfl
theorem softMomentG_eq_integral_gmmMeasure (β : ℝ) :
    softMomentG β = ∫ x, |tanh (β * x)| ∂gmmMeasure β := by
  rw [softMomentG_def, tanhGmmMeasure_def,
    integral_map (measurable_tanhObsMap β).aemeasurable (by fun_prop)]; rfl
private lemma integral_tanhGmmMeasure_eq_setIntegral_Ioo {β : ℝ} (hβ : 0 < β) (g : ℝ → ℝ) :
    ∫ u, g u ∂tanhGmmMeasure β = ∫ u in Ioo (-1 : ℝ) 1, tanhGmmDensity β u * g u := by
  rw [tanhGmmMeasure_eq_withDensity hβ, integral_withDensity_eq_integral_toReal_smul
    (measurable_tanhGmmDensity β).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (tanhGmmDensity_nonneg hβ.le u), smul_eq_mul]
  by_cases hu : u ∈ Ioo (-1 : ℝ) 1
  · simp [hu]
  · rw [indicator_of_notMem hu, tanhGmmDensity_def]; simp only [hu, ↓reduceIte, zero_mul]
theorem softMomentF_eq_setIntegral_Ioo {β : ℝ} (hβ : 0 < β) :
    softMomentF β = ∫ u in Ioo (-1 : ℝ) 1, tanhGmmDensity β u * u ^ 2 :=
  integral_tanhGmmMeasure_eq_setIntegral_Ioo hβ _
theorem softMomentG_eq_setIntegral_Ioo {β : ℝ} (hβ : 0 < β) :
    softMomentG β = ∫ u in Ioo (-1 : ℝ) 1, tanhGmmDensity β u * |u| :=
  integral_tanhGmmMeasure_eq_setIntegral_Ioo hβ _
theorem softMomentG_eq_two_mul_setIntegral_Ioo_neg {β : ℝ} (hβ : 0 < β) :
    softMomentG β = 2 * ∫ u in Ioo (-1 : ℝ) 0, tanhGmmDensity β u * (-u) := by
  have hint_full : Integrable fun u ↦ tanhGmmDensity β u * |u| := by
    have h := integrable_abs_tanhGmmMeasure β; rw [tanhGmmMeasure_eq_withDensity hβ,
      integrable_withDensity_iff (measurable_tanhGmmDensity β).ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h
    exact h.congr (Eventually.of_forall fun u ↦ by
      simp [ENNReal.toReal_ofReal (tanhGmmDensity_nonneg hβ.le u), mul_comm])
  have hdisj : Disjoint (Ioo (-1 : ℝ) 0) (Ico (0 : ℝ) 1) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  rw [softMomentG_eq_setIntegral_Ioo hβ, ← Ioo_union_Ico_eq_Ioo (by norm_num : (-1 : ℝ) < 0)
    zero_le_one, setIntegral_union hdisj measurableSet_Ico hint_full.integrableOn
      hint_full.integrableOn, integral_Ico_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ by rw [abs_of_neg hu.2]),
    show (∫ u in Ioo (0 : ℝ) 1, tanhGmmDensity β u * |u|) =
      ∫ u in Ioo (-1 : ℝ) 0, tanhGmmDensity β u * (-u) by
      have himg : (fun u : ℝ ↦ -u) '' Ioo (-1 : ℝ) 0 = Ioo (0 : ℝ) 1 := by
        ext u; simp only [mem_image, mem_Ioo]
        exact ⟨fun ⟨v, ⟨hv1, hv2⟩, hvu⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨hu1, hu2⟩ ↦ ⟨-u, ⟨by linarith, by linarith⟩, neg_neg u⟩⟩
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun u _ ↦ (hasDerivAt_neg u).hasDerivWithinAt) neg_injective.injOn]
      exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        simp [tanhGmmDensity_even, abs_of_neg hu.2], two_mul]
@[simp] theorem softMomentF_zero : softMomentF 0 = 0 := by simp [softMomentF_eq_integral_gmmMeasure]
@[simp] theorem softMomentG_zero : softMomentG 0 = 0 := by simp [softMomentG_eq_integral_gmmMeasure]
theorem softMomentF_nonneg (β : ℝ) : 0 ≤ softMomentF β := integral_nonneg fun u ↦ sq_nonneg u
theorem softMomentG_nonneg (β : ℝ) : 0 ≤ softMomentG β := integral_nonneg fun u ↦ abs_nonneg u
private lemma integral_gmmMeasure_pos_of_pos (β : ℝ) {h : ℝ → ℝ}
    (hh : Integrable h (gmmMeasure β)) (hp : ∀ x, 0 < h x) : 0 < ∫ x, h x ∂gmmMeasure β := by
  have hsupp : Function.support h = univ := eq_univ_of_forall fun x ↦ (hp x).ne'
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hp x).le) hh, hsupp, measure_univ]
  exact zero_lt_one
private lemma integral_gmmMeasure_lt_one (β : ℝ) {h : ℝ → ℝ} (hh : Integrable h (gmmMeasure β))
    (hlt : ∀ x, h x < 1) : ∫ x, h x ∂gmmMeasure β < 1 := by
  have hp := integral_gmmMeasure_pos_of_pos β ((integrable_const 1).sub hh)
    fun x ↦ sub_pos.mpr (hlt x)
  rw [Pi.sub_def, integral_sub (integrable_const 1) hh, integral_const, probReal_univ, one_smul]
    at hp; linarith
private lemma integrable_tanh_sq_and_abs_gmm (β : ℝ) :
    Integrable (fun x : ℝ ↦ (tanh (β * x)) ^ 2) (gmmMeasure β) ∧
      Integrable (fun x : ℝ ↦ |tanh (β * x)|) (gmmMeasure β) :=
  ⟨(integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
      rw [norm_of_nonneg (sq_nonneg _), ← sq_abs]
      nlinarith [abs_tanh_lt_one (β * x), abs_nonneg (tanh (β * x))]),
   (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
      rw [norm_of_nonneg (abs_nonneg _)]; exact (abs_tanh_lt_one (β * x)).le)⟩
theorem softMomentF_lt_one (β : ℝ) : softMomentF β < 1 := by
  rw [softMomentF_eq_integral_gmmMeasure]; exact integral_gmmMeasure_lt_one β
    (integrable_tanh_sq_and_abs_gmm β).1 fun x ↦ by
      rw [← sq_abs]; nlinarith [abs_tanh_lt_one (β * x), abs_nonneg (tanh (β * x))]
theorem softMomentG_lt_one (β : ℝ) : softMomentG β < 1 := by
  rw [softMomentG_eq_integral_gmmMeasure]; exact integral_gmmMeasure_lt_one β
    (integrable_tanh_sq_and_abs_gmm β).2 fun x ↦ abs_tanh_lt_one (β * x)
/-- Strict positivity $1 + f(\beta) - 2 g(\beta) > 0$ for every $\beta \in \mathbb{R}$. -/
theorem one_add_softMomentF_sub_two_softMomentG_pos (β : ℝ) :
    0 < 1 + softMomentF β - 2 * softMomentG β := by
  obtain ⟨hf, hg⟩ := integrable_tanh_sq_and_abs_gmm β
  have h1 := (integrable_const (1 : ℝ)).add hf; have h2 := hg.const_mul 2
  have hpos := integral_gmmMeasure_pos_of_pos β (h1.sub h2) fun x ↦ by
    dsimp only [Pi.sub_apply, Pi.add_apply]
    have hsq : 1 + (tanh (β * x)) ^ 2 - 2 * |tanh (β * x)| = (1 - |tanh (β * x)|) ^ 2 := by
      linarith [sq_abs (tanh (β * x))]
    rw [hsq]; exact sq_pos_of_pos (sub_pos.mpr (abs_tanh_lt_one (β * x)))
  rw [Pi.sub_def, integral_sub h1 h2, Pi.add_def, integral_add (integrable_const 1) hf,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    ← softMomentF_eq_integral_gmmMeasure, ← softMomentG_eq_integral_gmmMeasure] at hpos; exact hpos
/-! ### Variational output distribution and complexity upper bound -/
/-- Bimodal variational output density $q_T(t)$ from mixing $\mathcal{N}(\pm \alpha, 1)$. -/
noncomputable def softVariationalDensity (α t : ℝ) : ℝ :=
  (sqrt (2 * π))⁻¹ * Real.exp (-(t ^ 2 + α ^ 2) / 2) * cosh (α * t)
lemma softVariationalDensity_def (α t : ℝ) : softVariationalDensity α t =
    (sqrt (2 * π))⁻¹ * Real.exp (-(t ^ 2 + α ^ 2) / 2) * cosh (α * t) := by rfl
theorem softVariationalDensity_eq_gmmDensity (α t : ℝ) :
    softVariationalDensity α t = gmmDensity α t := (gmmDensity_eq_exp_mul_cosh α t).symm
theorem integral_bipolarSourceMeasure_gaussianPDFReal_eq_softVariationalDensity (α t : ℝ) :
    ∫ u, gaussianPDFReal (α * u) 1 t ∂bipolarSourceMeasure = softVariationalDensity α t := by
  rw [bipolarSourceMeasure_eq_smul_dirac, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure_nnreal)
    ((integrable_dirac (by simp)).smul_measure_nnreal), integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac, integral_dirac,
    softVariationalDensity_eq_gmmDensity, gmmDensity_def]
  simp only [mul_neg, mul_one, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_two]; ring
private lemma continuous_log_cosh : Continuous fun x : ℝ ↦ log (cosh x) :=
  Continuous.log continuous_cosh fun x ↦ (cosh_pos x).ne'
private lemma log_cosh_nonneg (x : ℝ) : 0 ≤ log (cosh x) := log_nonneg (one_le_cosh x)
theorem integrable_log_cosh_gaussianReal (α m : ℝ) :
    Integrable (fun t : ℝ ↦ log (cosh (α * t))) (gaussianReal m 1) := by
  refine ((TauCeti.Probability.integrable_abs_gaussianReal m 1).const_mul |α|).mono'
    (continuous_log_cosh.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  have hcosh_le : cosh (α * t) ≤ Real.exp |α * t| := by
    rw [cosh_eq]
    linarith [exp_le_exp.mpr (le_abs_self (α * t)), exp_le_exp.mpr (neg_le_abs (α * t))]
  rw [norm_of_nonneg (log_cosh_nonneg (α * t))]
  exact (log_le_log (cosh_pos _) hcosh_le).trans_eq (by rw [log_exp, abs_mul])
private lemma klDiv_gaussianReal_gmmMeasure_aux (α u : ℝ) :
    klDiv (gaussianReal (α * u) 1) (gmmMeasure α) ≠ ∞ ∧
      (klDiv (gaussianReal (α * u) 1) (gmmMeasure α)).toReal =
        α ^ 2 * (1 + u ^ 2) / 2 - ∫ t, log (cosh (α * t)) ∂gaussianReal (α * u) 1 := by
  obtain ⟨hac, hllr_ae⟩ := ac_and_llr_withDensity (measurable_gaussianPDFReal (α * u) 1)
    (continuous_gmmDensity α).measurable (fun t ↦ gaussianPDFReal_pos (α * u) 1 t one_ne_zero)
    (gmmDensity_pos α) (gaussianReal_of_var_ne_zero (α * u) one_ne_zero)
    (gmmMeasure_eq_withDensity α)
  have hllr_eq : llr (gaussianReal (α * u) 1) (gmmMeasure α) =ᵐ[gaussianReal (α * u) 1]
      fun t ↦ (α * u * t + α ^ 2 * (1 - u ^ 2) / 2) - log (cosh (α * t)) := by
    filter_upwards [hllr_ae] with t ht
    rw [ht, log_div (gaussianPDFReal_pos (α * u) 1 t one_ne_zero).ne' (gmmDensity_pos α t).ne',
      gaussianPDFReal_unit_eq, gmmDensity_eq_exp_mul_cosh, log_mul (by positivity) (exp_ne_zero _),
      log_mul (mul_pos (by positivity) (exp_pos _)).ne' (cosh_pos _).ne',
      log_mul (by positivity) (exp_ne_zero _), log_exp, log_exp]; ring
  have hint_id : Integrable (fun t : ℝ ↦ t) (gaussianReal (α * u) 1) :=
    (memLp_id_gaussianReal 2).integrable one_le_two
  have hint_lin : Integrable (fun t : ℝ ↦ α * u * t + α ^ 2 * (1 - u ^ 2) / 2)
      (gaussianReal (α * u) 1) := (hint_id.const_mul (α * u)).add (integrable_const _)
  have hint_lc := integrable_log_cosh_gaussianReal α (α * u)
  refine ⟨klDiv_ne_top hac ((integrable_congr hllr_eq).mpr (hint_lin.sub hint_lc)), ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr_eq,
    integral_sub hint_lin hint_lc, integral_add (hint_id.const_mul (α * u)) (integrable_const _),
    integral_const_mul, integral_id_gaussianReal, integral_const, probReal_univ, one_smul]; ring
theorem toReal_klDiv_gaussianReal_gmmMeasure (α u : ℝ) :
    (klDiv (gaussianReal (α * u) 1) (gmmMeasure α)).toReal =
      α ^ 2 * (1 + u ^ 2) / 2 - ∫ t, log (cosh (α * t)) ∂gaussianReal (α * u) 1 :=
  (klDiv_gaussianReal_gmmMeasure_aux α u).2
theorem klDiv_gaussianReal_gmmMeasure_ne_top (α u : ℝ) :
    klDiv (gaussianReal (α * u) 1) (gmmMeasure α) ≠ ∞ := (klDiv_gaussianReal_gmmMeasure_aux α u).1
theorem klDiv_gaussianReal_gmmMeasure (α u : ℝ) : klDiv (gaussianReal (α * u) 1) (gmmMeasure α) =
    ENNReal.ofReal (α ^ 2 * (1 + u ^ 2) / 2 - ∫ t, log (cosh (α * t)) ∂gaussianReal (α * u) 1) := by
  rw [← ENNReal.ofReal_toReal (klDiv_gaussianReal_gmmMeasure_ne_top α u),
    toReal_klDiv_gaussianReal_gmmMeasure]
theorem integral_tanhGmmMeasure_half_sq_gaussianReal (β α : ℝ) :
    ∫ u, (∫ t, t ^ 2 / 2 ∂gaussianReal (α * u) 1) ∂tanhGmmMeasure β =
      ∫ u, (1 + α ^ 2 * u ^ 2) / 2 ∂tanhGmmMeasure β := by
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only
  rw [integral_div, TauCeti.Probability.integral_sq_gaussianReal, NNReal.coe_one]; ring
theorem integrable_integral_log_cosh_tanhGmmMeasure (β α : ℝ) :
    Integrable (fun u ↦ ∫ t, log (cosh (α * t)) ∂gaussianReal (α * u) 1) (tanhGmmMeasure β) := by
  have hm : Measurable fun u : ℝ ↦ ∫ t, log (cosh (α * t)) ∂gaussianReal (α * u) 1 := by
    have heq : (fun u : ℝ ↦ ∫ t, log (cosh (α * t)) ∂gaussianReal (α * u) 1) =
        fun u ↦ ∫ z, log (cosh (α * (z + α * u))) ∂gaussianReal 0 1 := funext fun u ↦ by
      have hmap : gaussianReal (α * u) 1 = (gaussianReal 0 1).map (fun z ↦ z + α * u) := by
        simpa using (gaussianReal_map_add_const (μ := 0) (v := 1) (α * u)).symm
      have hcont : Continuous fun t : ℝ ↦ log (cosh (α * t)) :=
        continuous_log_cosh.comp (continuous_const.mul continuous_id)
      rw [hmap, integral_map (by fun_prop) hcont.aestronglyMeasurable]
    rw [heq]; exact (continuous_log_cosh.comp (continuous_const.mul (continuous_snd.add
      (continuous_const.mul continuous_fst)))).stronglyMeasurable.integral_prod_right'.measurable
  refine (integrable_const (α ^ 2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_abs_lt_one_tanhGmmMeasure β] with u hu
  have hnn : 0 ≤ ∫ t, log (cosh (α * t)) ∂gaussianReal (α * u) 1 :=
    integral_nonneg fun t ↦ log_cosh_nonneg (α * t)
  have hkl_nn : 0 ≤ (klDiv (gaussianReal (α * u) 1) (gmmMeasure α)).toReal := ENNReal.toReal_nonneg
  rw [toReal_klDiv_gaussianReal_gmmMeasure] at hkl_nn
  have hu2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  rw [norm_of_nonneg hnn]; nlinarith [sq_nonneg α]
/-- Compression complexity $I(X; T)$ of the soft quantization channel is finite. -/
theorem ibComplexity_softQuantKernel_ne_top (β α : ℝ) :
    ibComplexity β (softQuantKernel β α) ≠ ∞ := by
  rw [ibComplexity_softQuantKernel_eq_mutualInfo_tanhGmmMeasure, ← channelMutualInfo_def]
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (channelMutualInfo_le_of_ae_klDiv_le (ν := gmmMeasure α) (c := ENNReal.ofReal (α ^ 2)) ?_)
  filter_upwards [ae_abs_lt_one_tanhGmmMeasure β] with u hu
  rw [tanhObsChannel_apply, klDiv_gaussianReal_gmmMeasure]
  have hnn : 0 ≤ ∫ t, log (cosh (α * t)) ∂gaussianReal (α * u) 1 :=
    integral_nonneg fun t ↦ log_cosh_nonneg (α * t)
  have hu2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg α])
private lemma integral_one_add_mul_sq_tanhGmmMeasure (β c : ℝ) :
    ∫ u, (1 + c * u ^ 2) / 2 ∂tanhGmmMeasure β = (1 + c * softMomentF β) / 2 := by
  rw [show (fun u : ℝ ↦ (1 + c * u ^ 2) / 2) = fun u ↦ (2⁻¹ : ℝ) + c / 2 * u ^ 2 by ext u; ring,
    integral_add (integrable_const _) ((integrable_sq_tanhGmmMeasure β).const_mul (c / 2)),
    integral_const, probReal_univ, one_smul, integral_const_mul, softMomentF_def]; ring
/-- Variational complexity upper bound on $I(X; T)$ via $f(\beta)$ and $\ln \cosh(\alpha T)$. -/
theorem toReal_ibComplexity_softQuantKernel_le_variational (β α : ℝ) :
    (ibComplexity β (softQuantKernel β α)).toReal ≤ α ^ 2 / 2 * (1 + softMomentF β) -
      ∫ u, (∫ t, log (cosh (α * t)) ∂gaussianReal (α * u) 1) ∂tanhGmmMeasure β := by
  have hle_enn := channelMutualInfo_le_lintegral_klDiv (tanhGmmMeasure β) (tanhObsChannel α)
    (gmmMeasure α)
  rw [channelMutualInfo_def, ← ibComplexity_softQuantKernel_eq_mutualInfo_tanhGmmMeasure] at hle_enn
  let d (u : ℝ) : ℝ := α ^ 2 * (1 + u ^ 2) / 2 - ∫ t, log (cosh (α * t)) ∂gaussianReal (α * u) 1
  have hd_nn (u : ℝ) : 0 ≤ d u := by
    dsimp [d]; rw [← toReal_klDiv_gaussianReal_gmmMeasure]; exact ENNReal.toReal_nonneg
  have hint_quad : Integrable (fun u : ℝ ↦ α ^ 2 * (1 + u ^ 2) / 2) (tanhGmmMeasure β) :=
    (((integrable_const (1 : ℝ)).add (integrable_sq_tanhGmmMeasure β)).const_mul
      (α ^ 2)).div_const 2; have hint_lc := integrable_integral_log_cosh_tanhGmmMeasure β α
  have hint_d : Integrable d (tanhGmmMeasure β) := hint_quad.sub hint_lc
  rw [show (∫⁻ u, klDiv (tanhObsChannel α u) (gmmMeasure α) ∂tanhGmmMeasure β) =
      ENNReal.ofReal (∫ u, d u ∂tanhGmmMeasure β) by
    rw [ofReal_integral_eq_lintegral_ofReal hint_d (Eventually.of_forall hd_nn)]
    exact lintegral_congr fun u ↦ by rw [tanhObsChannel_apply, klDiv_gaussianReal_gmmMeasure]]
    at hle_enn; have hrhs_eq : ∫ u, d u ∂tanhGmmMeasure β = α ^ 2 / 2 * (1 + softMomentF β) -
      ∫ u, (∫ t, log (cosh (α * t)) ∂gaussianReal (α * u) 1) ∂tanhGmmMeasure β := by
    rw [show d = fun u ↦ (α ^ 2 * (1 + u ^ 2) / 2) -
        ∫ t, log (cosh (α * t)) ∂gaussianReal (α * u) 1 from rfl, integral_sub hint_quad hint_lc,
      show (fun u : ℝ ↦ α ^ 2 * (1 + u ^ 2) / 2) = fun u ↦ α ^ 2 * ((1 + 1 * u ^ 2) / 2) by
        ext u; ring, integral_const_mul, integral_one_add_mul_sq_tanhGmmMeasure]; ring
  rw [← hrhs_eq]; exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg hd_nn) hle_enn
/-- Three-part variational decomposition upper bound on $I(X; T)$ prior to evaluating the Gaussian
conditional second moment $\mathbb{E}[\frac{1}{2} T^2 \mid \widehat{X}]$. -/
theorem toReal_ibComplexity_softQuantKernel_le_three_parts (β α : ℝ) :
    (ibComplexity β (softQuantKernel β α)).toReal ≤ (α ^ 2 - 1) / 2 +
      (∫ u, (∫ t, t ^ 2 / 2 ∂gaussianReal (α * u) 1) ∂tanhGmmMeasure β) -
      ∫ u, (∫ t, log (cosh (α * t)) ∂gaussianReal (α * u) 1) ∂tanhGmmMeasure β := by
  refine (toReal_ibComplexity_softQuantKernel_le_variational β α).trans_eq ?_
  rw [integral_tanhGmmMeasure_half_sq_gaussianReal, integral_one_add_mul_sq_tanhGmmMeasure]; ring
/-! ### Misclassification error probability of soft quantization -/
private lemma integrable_additiveCondDensity_volume (β : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (b : Bool) : Integrable (additiveCondDensity β f b) := by
  have := isProbabilityMeasure_map_of_measurable (awgnBpskKernel β b) hf
  simpa only [funext (additiveCondDensity_eq_smoothedPDF β hf b)] using
    integrable_gaussianSmoothedPDF ((awgnBpskKernel β b).map f) zero_lt_one
/-- Exact misclassification probability of threshold sign decoding $\widehat{Y} = \mathbb{1}_{T \ge
0}$ under the soft quantization channel $T = \alpha \tanh(\beta X) + \widehat{N}$. -/
theorem misclassProb_softQuantKernel (β α : ℝ) :
    misclassProb β (softQuantKernel β α) (fun t : ℝ ↦ decide (0 ≤ t)) = (2 * π)⁻¹ * ∫ t in Ioi 0,
      ∫ x, Real.exp (-((t ^ 2 + α ^ 2 * (tanh (β * x)) ^ 2 + x ^ 2 + β ^ 2) / 2)) *
        cosh (t * α * tanh (β * x) - β * x) := by
  let f (x : ℝ) : ℝ := α * tanh (β * x); have hf : Measurable f := by dsimp [f]; fun_prop
  have hest : Measurable fun t : ℝ ↦ decide (0 ≤ t) := by
    rw [show (fun t : ℝ ↦ decide (0 ≤ t)) = fun t ↦ if t ∈ Ici (0 : ℝ) then true else false by
      ext t; by_cases h : 0 ≤ t <;> simp [h]]
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hsk : softQuantKernel β α = additiveGaussianKernel f hf := by ext x s _; simp [f]
  have hreal_eq (b : Bool) {s : Set ℝ} (hs : MeasurableSet s) :
      ((softQuantKernel β α ∘ₖ awgnBpskKernel β) b).real s =
        ∫ t in s, additiveCondDensity β f b t := by
    rw [hsk, additiveGaussianKernel_comp_awgnBpskKernel_eq_withDensity β hf b, measureReal_def,
      withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_additiveCondDensity_volume β hf b).integrableOn
        (Eventually.of_forall fun t ↦ additiveCondDensity_nonneg β f b t),
      ENNReal.toReal_ofReal (integral_nonneg fun t ↦ additiveCondDensity_nonneg β f b t)]
  rw [misclassProb_eq_half_add_half β (softQuantKernel β α) hest,
    show {t : ℝ | decide (0 ≤ t) = true} = Ici (0 : ℝ) by ext t; simp,
    show {t : ℝ | decide (0 ≤ t) = false} = Iio (0 : ℝ) by ext t; simp,
    hreal_eq false measurableSet_Ici, hreal_eq true measurableSet_Iio, integral_Ici_eq_integral_Ioi,
    show ∫ t in Iio (0 : ℝ), additiveCondDensity β f true t =
      ∫ t in Ioi (0 : ℝ), additiveCondDensity β f true (-t) by
      rw [integral_comp_neg_Ioi, neg_zero, integral_Iic_eq_integral_Iio],
    ← integral_div, ← integral_div, ← integral_add
      (((integrable_additiveCondDensity_volume β hf false).div_const 2).integrableOn)
      ((((integrable_additiveCondDensity_volume β hf true).comp_neg).div_const 2).integrableOn),
    ← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [additiveCondDensity_def, additiveCondDensity_def, ← integral_div, ← integral_div,
    ← integral_add ((integrable_additiveCondDensity_integrand β hf false t).div_const 2)
      ((integrable_additiveCondDensity_integrand β hf true (-t)).div_const 2), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [bipolarSign_false, bipolarSign_true, gaussianPDFReal_unit_eq, gaussianPDFReal_unit_eq]
  have hexp (a b : ℝ) : (sqrt (2 * π))⁻¹ * Real.exp a * ((sqrt (2 * π))⁻¹ * Real.exp b) =
      (2 * π)⁻¹ * Real.exp (a + b) := by
    have hs : (sqrt (2 * π))⁻¹ * (sqrt (2 * π))⁻¹ = (2 * π)⁻¹ := by
      rw [← mul_inv, mul_self_sqrt two_pi_pos.le]
    rw [exp_add, ← hs]; ring
  rw [hexp, hexp, show -(x - β * -1) ^ 2 / 2 + -(t - f x) ^ 2 / 2 =
      -((t ^ 2 + α ^ 2 * (tanh (β * x)) ^ 2 + x ^ 2 + β ^ 2) / 2) +
        (t * α * tanh (β * x) - β * x) by dsimp [f]; ring,
    show -(x - β * 1) ^ 2 / 2 + -(-t - f x) ^ 2 / 2 = -((t ^ 2 + α ^ 2 * (tanh (β * x)) ^ 2 +
      x ^ 2 + β ^ 2) / 2) + -(t * α * tanh (β * x) - β * x) by dsimp [f]; ring,
    exp_add, exp_add, cosh_eq]; ring
end Papers.arxiv_2302_03549
