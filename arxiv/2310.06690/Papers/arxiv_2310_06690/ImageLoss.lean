module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Bo, Yiheng Duan, Shuo Shao, Meixia
   Tao, "Joint Coding-Modulation for Digital Semantic Communications via Variational
   Autoencoder", arXiv:2310.06690 (v1), https://arxiv.org/abs/2310.06690. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2310_06690.VariationalBound

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.StrongLaw

/-!
# Loss Function for Image Semantic Communications

Formalizes Section III-C (Eqs. (11)–(13), Corollary 1 `\label{corollaryImage}`) and Appendix D
(Eqs. (29)–(32)) of `arXiv:2310.06690v1`, under
standard Lean axioms.

## Main declarations

* `isotropicGaussianKernel`, `gaussianMseScale`, `gaussianCrossEntropyConst`,
  `integral_norm_sub_sq_multivariateGaussian_smul_one`, `gaussian_source_mutualInfo_lower_bound`,
  `semanticCrossEntropyScore`, `discrete_semantic_mutualInfo_lower_bound`.
* `empiricalImageLoss`, `populationImageLoss`, `tendsto_emp_semanticCrossEntropy_ae`,
  `tendsto_emp_sampleLabelLogLik_ae`, `tendsto_emp_sourceMse_ae`,
  `integral_sourceMse_eq_posteriorMeanMse_add_var`, `tendsto_emp_sourceMse_gaussianPosterior_ae`,
  `emp_sourceMse_ne_posteriorMeanMse_counterexample`,
  `generalLoss_image_eq_populationImageLoss_add_const`,
  `ae_tendsto_empiricalImageLoss_add_const_le_miObj`, `imageJcmCorollary_witness`.

## Source correspondence

* Section III-C, Eqs. (11)–(13), Corollary 1: `isotropicGaussianKernel`,
  `empiricalImageLoss`, `populationImageLoss`, `generalLoss_image_eq_populationImageLoss_add_const`,
  `populationImageLoss_add_const_le_miObj`, `ae_tendsto_empiricalImageLoss_add_const_le_miObj`.
* Appendix D, Eqs. (29)–(32):
  `gaussian_source_mutualInfo_lower_bound`, `discrete_semantic_mutualInfo_lower_bound`,
  `tendsto_emp_semanticCrossEntropy_ae`, `tendsto_emp_sourceMse_gaussianPosterior_ae`.

## Formalization Notes

In `arXiv:2310.06690v1`, Appendix D Eq. (32) (`\label{emp2}`, lines 1529–1530) omits
$+ k \sigma_1^2$ from the empirical MSE limit under Eq. (11) ($\sigma_1 > 0$; repaired in
`tendsto_emp_sourceMse_gaussianPosterior_ae`, witnessed by
`emp_sourceMse_ne_posteriorMeanMse_counterexample`); under weight $2 \sigma_2^2 \lambda$ it cancels
against $-k \sigma_1^2 / (2 \sigma_2^2)$ in $b$
(`generalLoss_image_eq_populationImageLoss_add_const`). Step `(b)` of Eq. (29) (line 1440) writes
$(2\pi)^{k/2}\sigma_i$ for $(2\pi)^{k/2}\sigma_i^k$.
-/
@[expose] public section
namespace Papers.arxiv_2310_06690
open Filter MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section

/-! ### 1. Isotropic Gaussian Kernels and Quadratic Log-Density -/
section IsotropicGaussianKernel
variable {ZHat : Type*} [MeasurableSpace ZHat] {k : ℕ}
section KernelAPI
variable (meanFn : ZHat → EuclideanSpace ℝ (Fin k)) (hMean : Measurable meanFn) (σSq : ℝ)
/-- Isotropic Gaussian Markov kernel with fiberwise mean `meanFn` and covariance `σSq • 1`. -/
def isotropicGaussianKernel : Kernel ZHat (EuclideanSpace ℝ (Fin k)) where
  toFun zHat := multivariateGaussian (meanFn zHat) (σSq • (1 : Matrix (Fin k) (Fin k) ℝ))
  measurable' := measurable_multivariateGaussian.comp (hMean.prodMk measurable_const)
/-- Definitional unfolding of `isotropicGaussianKernel`. -/
theorem isotropicGaussianKernel_def : ⇑(isotropicGaussianKernel meanFn hMean σSq) =
    fun zHat ↦ multivariateGaussian (meanFn zHat) (σSq • (1 : Matrix (Fin k) (Fin k) ℝ)) := (rfl)
/-- Pointwise evaluation of `isotropicGaussianKernel` at `zHat`. -/
@[simp, grind =]
theorem isotropicGaussianKernel_apply (z : ZHat) : isotropicGaussianKernel meanFn hMean σSq z =
    multivariateGaussian (meanFn z) (σSq • (1 : Matrix (Fin k) (Fin k) ℝ)) := (rfl)
/-- Every `isotropicGaussianKernel` is a Markov kernel. -/
instance isMarkovKernel_isotropicGaussianKernel :
    IsMarkovKernel (isotropicGaussianKernel meanFn hMean σSq) :=
  ⟨fun z ↦ by rw [isotropicGaussianKernel_apply]; infer_instance⟩
end KernelAPI
private lemma posDef_smul_one {σSq : ℝ} (hσSq : 0 < σSq) :
    (σSq • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := Matrix.PosDef.one.smul hσSq
/-- Fiberwise Lebesgue absolute continuity of `isotropicGaussianKernel` for $\sigma > 0$. -/
theorem isotropicGaussianKernel_absolutelyContinuous_volume
    (meanFn : ZHat → EuclideanSpace ℝ (Fin k)) (hMean : Measurable meanFn)
    {σSq : ℝ} (hσSq : 0 < σSq) (zHat : ZHat) :
    isotropicGaussianKernel meanFn hMean σSq zHat ≪ volume :=
  isotropicGaussianKernel_apply meanFn hMean σSq zHat ▸
    multivariateGaussian_absolutelyContinuous_volume (meanFn zHat) (posDef_smul_one hσSq)
private lemma inner_inv_smul_one {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin k)) :
    ⟪v, (c • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹.toEuclideanLin v⟫ = ‖v‖ ^ 2 / c := by
  have hinv : (c • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) :=
    Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_mul, one_smul])
  rw [hinv, map_smul, LinearMap.smul_apply, show Matrix.toEuclideanLin 1 v = v by simp,
    real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_inv_mul]
private lemma log_multivariateGaussianPDFReal_smul_one (m : EuclideanSpace ℝ (Fin k))
    {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin k)) :
    Real.log (multivariateGaussianPDFReal m ((σ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)) x) =
      -((k : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) - ‖x - m‖ ^ 2 / (2 * σ ^ 2) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hdet : ((σ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)).det = (σ ^ 2) ^ k := by simp
  have hdet_pos : 0 < ((σ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)).det := hdet ▸ by positivity
  rw [multivariateGaussianPDFReal_def]; dsimp only
  rw [Fintype.card_fin, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet_pos _).ne', Real.log_exp,
    Real.log_rpow (by positivity), Real.log_rpow hdet_pos, hdet, Real.log_pow,
    inner_inv_smul_one hσ2.ne' (x - m), Real.log_mul (by positivity) hσ2.ne']; ring
/-- Lebesgue-a.e. quadratic log-density of `isotropicGaussianKernel` for $\sigma_2 > 0$. -/
theorem log_decoderDensity_isotropicGaussianKernel_ae_volume
    (fΨ : ZHat → EuclideanSpace ℝ (Fin k)) (hfΨ : Measurable fΨ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂)
    (zHat : ZHat) : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin k))),
      Real.log (decoderDensity volume (isotropicGaussianKernel fΨ hfΨ (σ₂ ^ 2)) zHat x) =
        -((k : ℝ) / 2) * Real.log (2 * Real.pi * σ₂ ^ 2) - ‖x - fΨ zHat‖ ^ 2 / (2 * σ₂ ^ 2) := by
  filter_upwards [rnDeriv_multivariateGaussian (posDef_smul_one (k := k) (sq_pos_of_pos hσ₂))
    (fΨ zHat)] with x hx
  rw [decoderDensity_def, isotropicGaussianKernel_apply, hx, toReal_multivariateGaussianPDF,
    log_multivariateGaussianPDFReal_smul_one (fΨ zHat) hσ₂ x]
end IsotropicGaussianKernel

/-! ### 2. Gaussian Cross-Entropy to MSE and Source Mutual-Information Lower Bound -/
section GaussianSourceBound
/-- Positive quadratic scale $d = 1 / (2 \sigma_2^2)$ in the Gaussian cross-entropy identity. -/
def gaussianMseScale (σ₂ : ℝ) : ℝ := 1 / (2 * σ₂ ^ 2)
/-- Definitional unfolding of `gaussianMseScale`. -/
theorem gaussianMseScale_def (σ₂ : ℝ) : gaussianMseScale σ₂ = 1 / (2 * σ₂ ^ 2) := (rfl)
/-- For $\sigma_2 > 0$, `gaussianMseScale σ₂` is strictly positive. -/
theorem gaussianMseScale_pos {σ₂ : ℝ} (hσ₂ : 0 < σ₂) : 0 < gaussianMseScale σ₂ := by
  rw [gaussianMseScale_def]; positivity
/-- Additive Gaussian log-normalizer and variance constant $b$. -/
def gaussianCrossEntropyConst (k : ℕ) (σ₁ σ₂ : ℝ) : ℝ :=
  -((k : ℝ) / 2) * Real.log (2 * Real.pi * σ₂ ^ 2) - (k : ℝ) * σ₁ ^ 2 / (2 * σ₂ ^ 2)
/-- Definitional unfolding of `gaussianCrossEntropyConst`. -/
theorem gaussianCrossEntropyConst_def (k : ℕ) (σ₁ σ₂ : ℝ) : gaussianCrossEntropyConst k σ₁ σ₂ =
    -((k : ℝ) / 2) * Real.log (2 * Real.pi * σ₂ ^ 2) - (k : ℝ) * σ₁ ^ 2 / (2 * σ₂ ^ 2) := (rfl)
variable {ZHat : Type*} [MeasurableSpace ZHat] {k : ℕ}
private lemma integrable_norm_sub_sq_multivariateGaussian
    (μ c : EuclideanSpace ℝ (Fin k)) (S : Matrix (Fin k) (Fin k) ℝ) :
    Integrable (fun x ↦ ‖x - c‖ ^ 2) (multivariateGaussian μ S) := by
  have hsub : MemLp (fun x : EuclideanSpace ℝ (Fin k) ↦ x - c) 2 (multivariateGaussian μ S) :=
    IsGaussian.memLp_two_id.sub (memLp_const c)
  exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
/-- Second-moment decomposition of squared distance under $\mathcal{N}(\mu, \sigma_1^2 I_k)$. -/
theorem integral_norm_sub_sq_multivariateGaussian_smul_one
    (μ c : EuclideanSpace ℝ (Fin k)) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) :
    (∫ x, ‖x - c‖ ^ 2 ∂multivariateGaussian μ ((σ₁ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ))) =
      ‖μ - c‖ ^ 2 + (k : ℝ) * σ₁ ^ 2 := by
  rw [TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix _
      IsGaussian.memLp_two_id c, integral_id_multivariateGaussian,
    covMatrix_multivariateGaussian μ (posDef_smul_one (k := k) (sq_pos_of_pos hσ₁)).posSemidef,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
private lemma integrable_log_decoderDensity_isotropicGaussian
    (fΨ : ZHat → EuclideanSpace ℝ (Fin k)) (hfΨ : Measurable fΨ) (μ : EuclideanSpace ℝ (Fin k))
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (zHat : ZHat) :
    Integrable (fun x ↦ Real.log (decoderDensity volume
      (isotropicGaussianKernel fΨ hfΨ (σ₂ ^ 2)) zHat x))
      (multivariateGaussian μ ((σ₁ ^ 2) • 1)) := by
  have hae := (multivariateGaussian_absolutelyContinuous_volume μ
    (posDef_smul_one (k := k) (sq_pos_of_pos hσ₁))).ae_le
      (log_decoderDensity_isotropicGaussianKernel_ae_volume fΨ hfΨ hσ₂ zHat)
  exact (integrable_congr hae).mpr ((integrable_const _).sub
    ((integrable_norm_sub_sq_multivariateGaussian μ (fΨ zHat) _).div_const (2 * σ₂ ^ 2)))
/-- Expected isotropic Gaussian log-density under $\mathcal{N}(\mu, \sigma_1^2 I_k)$ via MSE. -/
theorem integral_log_decoderDensity_isotropicGaussian
    (fΨ : ZHat → EuclideanSpace ℝ (Fin k)) (hfΨ : Measurable fΨ) (μ : EuclideanSpace ℝ (Fin k))
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (zHat : ZHat) :
    (∫ x, Real.log (decoderDensity volume (isotropicGaussianKernel fΨ hfΨ (σ₂ ^ 2)) zHat x)
        ∂multivariateGaussian μ ((σ₁ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ))) =
      gaussianCrossEntropyConst k σ₁ σ₂ - gaussianMseScale σ₂ * ‖μ - fΨ zHat‖ ^ 2 := by
  have hae := (multivariateGaussian_absolutelyContinuous_volume μ
    (posDef_smul_one (k := k) (sq_pos_of_pos hσ₁))).ae_le
      (log_decoderDensity_isotropicGaussianKernel_ae_volume fΨ hfΨ hσ₂ zHat)
  have hsq := integrable_norm_sub_sq_multivariateGaussian μ (fΨ zHat) ((σ₁ ^ 2) • 1)
  rw [integral_congr_ae hae, integral_sub (integrable_const _) (hsq.div_const _), integral_const,
    probReal_univ, one_smul, integral_div,
    integral_norm_sub_sq_multivariateGaussian_smul_one μ (fΨ zHat) hσ₁,
    gaussianCrossEntropyConst_def, gaussianMseScale_def]; ring
section PosteriorGaussian
variable {ρX : Measure (EuclideanSpace ℝ (Fin k) × ZHat)} [IsProbabilityMeasure ρX]
  {μPost fΨ : ZHat → EuclideanSpace ℝ (Fin k)} {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁)
  (hPost : ∀ᵐ zHat ∂ρX.snd,
    posteriorKernel ρX zHat = multivariateGaussian (μPost zHat) ((σ₁ ^ 2) • 1))
include hσ₁ hPost
/-- Marginalized Gaussian cross-entropy identity via scaled posterior-mean MSE. -/
theorem integral_posteriorKernel_log_decoderDensity_isotropicGaussian
    (hfΨ : Measurable fΨ) (hσ₂ : 0 < σ₂)
    (hMse_int : Integrable (fun zHat ↦ ‖μPost zHat - fΨ zHat‖ ^ 2) ρX.snd) :
    (∫ zHat, (∫ x, Real.log (decoderDensity volume
        (isotropicGaussianKernel fΨ hfΨ (σ₂ ^ 2)) zHat x) ∂posteriorKernel ρX zHat) ∂ρX.snd) =
      -gaussianMseScale σ₂ * (∫ zHat, ‖μPost zHat - fΨ zHat‖ ^ 2 ∂ρX.snd) +
        gaussianCrossEntropyConst k σ₁ σ₂ := by
  have hae : ∀ᵐ z ∂ρX.snd,
      (∫ x, Real.log (decoderDensity volume (isotropicGaussianKernel fΨ hfΨ (σ₂ ^ 2)) z x)
        ∂posteriorKernel ρX z) =
        gaussianCrossEntropyConst k σ₁ σ₂ - gaussianMseScale σ₂ * ‖μPost z - fΨ z‖ ^ 2 := by
    filter_upwards [hPost] with z hz
    rw [hz, integral_log_decoderDensity_isotropicGaussian fΨ hfΨ (μPost z) hσ₁ hσ₂ z]
  rw [integral_congr_ae hae, integral_sub (integrable_const _) (hMse_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul]; ring
/-- Joint `ρX`-integrability of `‖x - fΨ zHat‖ ^ 2` under an isotropic Gaussian posterior. -/
theorem integrable_norm_sub_sq_of_gaussian_posterior (hfΨ : Measurable fΨ)
    (hMse_int : Integrable (fun zHat ↦ ‖μPost zHat - fΨ zHat‖ ^ 2) ρX.snd) :
    Integrable (fun xz : EuclideanSpace ℝ (Fin k) × ZHat ↦ ‖xz.1 - fΨ xz.2‖ ^ 2) ρX := by
  let g : ZHat × EuclideanSpace ℝ (Fin k) → ℝ := fun zx ↦ ‖zx.2 - fΨ zx.1‖ ^ 2
  have hg_meas : Measurable g := ((measurable_snd.sub (hfΨ.comp measurable_fst)).norm).pow_const 2
  have hg_comp : Integrable g (ρX.snd ⊗ₘ posteriorKernel ρX) := by
    rw [Measure.integrable_compProd_iff hg_meas.aestronglyMeasurable]
    refine ⟨?_, (hMse_int.add (integrable_const ((k : ℝ) * σ₁ ^ 2))).congr ?_⟩
    · filter_upwards [hPost] with z hz
      exact hz ▸ integrable_norm_sub_sq_multivariateGaussian (μPost z) (fΨ z) _
    · filter_upwards [hPost] with z hz
      simp_rw [show ∀ x, ‖g (z, x)‖ = g (z, x) from fun _ ↦ Real.norm_of_nonneg (sq_nonneg _), hz]
      exact (integral_norm_sub_sq_multivariateGaussian_smul_one (μPost z) (fΨ z) hσ₁).symm
  rw [← map_swap_eq_compProd_posteriorKernel] at hg_comp
  exact (integrable_map_equiv MeasurableEquiv.prodComm g).mp hg_comp
private lemma mutualInfo_ne_top_of_gaussian_posterior (hμPost : Measurable μPost)
    (hAC_X : ρX.fst ≪ volume) (hInt_X : Integrable (fun x ↦
      (ρX.fst.rnDeriv volume x).toReal * Real.log ((ρX.fst.rnDeriv volume x).toReal)) volume) :
    mutualInfo ρX ≠ ⊤ := by
  let S₁ : Matrix (Fin k) (Fin k) ℝ := (σ₁ ^ 2) • 1
  have hS₁ : S₁.PosDef := posDef_smul_one (sq_pos_of_pos hσ₁)
  let R : Measure (ZHat × EuclideanSpace ℝ (Fin k)) := ρX.snd.prod volume
  let γ : Measure (ZHat × EuclideanSpace ℝ (Fin k)) := ρX.map Prod.swap
  have _ : IsProbabilityMeasure γ :=
    ⟨by rw [Measure.map_apply measurable_swap .univ, Set.preimage_univ, measure_univ]⟩
  let π₀ : Measure (ZHat × EuclideanSpace ℝ (Fin k)) := ρX.snd.prod ρX.fst
  let g₁ : ZHat × EuclideanSpace ℝ (Fin k) → ℝ := fun q ↦
    -((k : ℝ) / 2) * Real.log (2 * Real.pi * σ₁ ^ 2) - ‖q.2 - μPost q.1‖ ^ 2 / (2 * σ₁ ^ 2)
  have hg₁ : Measurable g₁ := measurable_const.sub
    (((measurable_snd.sub (hμPost.comp measurable_fst)).norm.pow_const 2).div_const _)
  have hγ_wd : γ = R.withDensity (fun q ↦ ENNReal.ofReal (Real.exp (g₁ q))) := by
    have hp_eq : ∀ q : ZHat × EuclideanSpace ℝ (Fin k),
        ENNReal.ofReal (Real.exp (g₁ q)) = multivariateGaussianPDF (μPost q.1) S₁ q.2 := fun q ↦ by
      rw [multivariateGaussianPDF_def]; dsimp only [g₁]
      rw [← Real.exp_log (multivariateGaussianPDFReal_pos hS₁.det_pos (μPost q.1) q.2),
        log_multivariateGaussianPDFReal_smul_one (μPost q.1) hσ₁ q.2]
    refine Measure.ext fun s hs ↦ ?_
    rw [show γ = _ from map_swap_eq_compProd_posteriorKernel ρX, Measure.compProd_apply hs,
      withDensity_apply _ hs, ← lintegral_indicator hs,
      lintegral_prod _ (hg₁.exp.ennreal_ofReal.indicator hs).aemeasurable]
    refine lintegral_congr_ae ?_; filter_upwards [hPost] with z hz
    rw [hz, multivariateGaussian_eq_withDensity hS₁,
      withDensity_apply _ (hs.preimage measurable_prodMk_left),
      ← lintegral_indicator (hs.preimage measurable_prodMk_left)]
    exact lintegral_congr fun x ↦ by by_cases hx : (z, x) ∈ s <;> simp [hx, hp_eq (z, x)]
  have hγR : γ ≪ R := hγ_wd ▸ withDensity_absolutelyContinuous R _
  have hvol_fst : (volume : Measure (EuclideanSpace ℝ (Fin k))) ≪ ρX.fst :=
    Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ by
      have h0 : (ρX.snd ⊗ₘ posteriorKernel ρX) (Set.univ ×ˢ A) = 0 := by
        rw [compProd_snd_posteriorKernel, show (Set.univ : Set ZHat) ×ˢ A = Prod.snd ⁻¹' A by
          ext ⟨_, _⟩; simp, ← Measure.map_apply measurable_snd hA]
        change (ρX.map Prod.swap).snd A = 0; rwa [Measure.snd_map_swap]
      rw [Measure.compProd_apply (MeasurableSet.univ.prod hA), lintegral_eq_zero_iff
        (Kernel.measurable_kernel_prodMk_left (MeasurableSet.univ.prod hA))] at h0
      obtain ⟨z, hz1, hz2⟩ := (hPost.and h0).exists; dsimp only [Pi.zero_apply] at hz2
      rw [show Prod.mk z ⁻¹' ((Set.univ : Set ZHat) ×ˢ A) = A by ext; simp, hz1] at hz2
      exact volume_absolutelyContinuous_multivariateGaussian (μPost z) hS₁ hz2
  have hγπ₀ : γ ≪ π₀ := hγR.trans (Measure.AbsolutelyContinuous.prod .rfl hvol_fst)
  have hπ₀_rn : π₀.rnDeriv R =ᵐ[R] fun q ↦ ρX.fst.rnDeriv volume q.2 := by
    have hwd : π₀ = R.withDensity (fun q ↦ ρX.fst.rnDeriv volume q.2) := by
      simpa [π₀, R, withDensity_one, Measure.withDensity_rnDeriv_eq ρX.fst volume hAC_X] using
        prod_withDensity (μ := ρX.snd) (ν := (volume : Measure (EuclideanSpace ℝ (Fin k))))
          (f := 1) measurable_const (Measure.measurable_rnDeriv ρX.fst volume)
    exact hwd ▸ Measure.rnDeriv_withDensity R ((Measure.measurable_rnDeriv _ _).comp measurable_snd)
  have hint_γR : Integrable (llr γ R) γ :=
    (integrable_congr (hγR.ae_le (hγ_wd ▸ TauCeti.llr_withDensity_exp hg₁.aemeasurable))).mpr
      ((integrable_const _).sub (((integrable_map_equiv MeasurableEquiv.prodComm _).mpr
        (integrable_norm_sub_sq_of_gaussian_posterior hσ₁ hPost hμPost (by simp))).div_const _))
  have hsnd_γ : γ.map Prod.snd = ρX.fst := by rw [← Measure.snd, Measure.snd_map_swap]
  have hllr_π₀R : llr π₀ R =ᵐ[γ] fun q ↦ llr ρX.fst volume q.2 := by
    filter_upwards [hγR.ae_le hπ₀_rn] with q hq; simp [llr_def, hq]
  have hint_π₀R : Integrable (llr π₀ R) γ := (integrable_congr hllr_π₀R).mpr <|
    (integrable_map_measure (measurable_llr ρX.fst volume).aestronglyMeasurable
      measurable_snd.aemeasurable).mp
      (hsnd_γ.symm ▸ (integrable_rnDeriv_mul_log_iff hAC_X).mp hInt_X)
  have hllr_γπ₀ : llr γ π₀ =ᵐ[γ] fun q ↦ llr γ R q - llr π₀ R q := by
    filter_upwards [TauCeti.llr_add_llr hγπ₀ hγR] with q hq
    simp only [Pi.add_apply] at hq; linarith
  rw [← mutualInfo_swap ρX, mutualInfo_def]
  simpa [γ, π₀, Measure.fst_map_swap, Measure.snd_map_swap] using
    klDiv_ne_top hγπ₀ ((integrable_congr hllr_γπ₀).mpr (hint_γR.sub hint_π₀R))
/-- **Gaussian source mutual-information variational lower bound** via posterior-mean MSE. -/
theorem gaussian_source_mutualInfo_lower_bound (hμPost : Measurable μPost) (hfΨ : Measurable fΨ)
    (hσ₂ : 0 < σ₂) (hAC_X : ρX.fst ≪ volume) (hInt_X : Integrable (fun x ↦
      (ρX.fst.rnDeriv volume x).toReal * Real.log ((ρX.fst.rnDeriv volume x).toReal)) volume)
    (hMse_int : Integrable (fun zHat ↦ ‖μPost zHat - fΨ zHat‖ ^ 2) ρX.snd) :
    mutualInfo ρX ≠ ⊤ ∧
      -gaussianMseScale σ₂ * (∫ zHat, ‖μPost zHat - fΨ zHat‖ ^ 2 ∂ρX.snd) +
          gaussianCrossEntropyConst k σ₁ σ₂ + (multivariateDiffEntropy ρX.fst).toReal ≤
        (mutualInfo ρX).toReal := by
  let qDeO := isotropicGaussianKernel fΨ hfΨ (σ₂ ^ 2)
  let S₁ := (σ₁ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)
  let S₂ := (σ₂ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)
  have hS₁ : S₁.PosDef := posDef_smul_one (sq_pos_of_pos hσ₁)
  have hS₂ : S₂.PosDef := posDef_smul_one (sq_pos_of_pos hσ₂)
  let gKL : ZHat → ℝ := fun z ↦ 2⁻¹ * (Real.log (S₂.det / S₁.det) - (k : ℝ) + (S₂⁻¹ * S₁).trace) +
    ‖μPost z - fΨ z‖ ^ 2 / (2 * σ₂ ^ 2)
  have hgKL_int : Integrable gKL ρX.snd := (integrable_const _).add (hMse_int.div_const _)
  have hkl_ae : ∀ᵐ z ∂ρX.snd, klDiv (posteriorKernel ρX z) (qDeO z) = ENNReal.ofReal (gKL z) := by
    filter_upwards [hPost] with z hz
    rw [hz, show qDeO z = multivariateGaussian (fΨ z) S₂ from rfl,
      ← ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top hS₁ hS₂),
      toReal_klDiv_multivariateGaussian (μPost z) (fΨ z) hS₁ hS₂, Fintype.card_fin,
      inner_inv_smul_one (sq_pos_of_pos hσ₂).ne' (fΨ z - μPost z), norm_sub_rev]
    congr 1; dsimp only [gKL]; ring
  have hKL : klDiv (ρX.map Prod.swap) (ρX.snd ⊗ₘ qDeO) ≠ ⊤ := by
    rw [klDiv_map_swap_compProd_eq_lintegral, lintegral_congr_ae hkl_ae]
    exact (lintegral_ofReal_le_lintegral_eNorm gKL).trans_lt hgKL_int.2 |>.ne
  have hCond : ∀ᵐ z ∂ρX.snd,
      Integrable (fun x ↦ Real.log (decoderDensity volume qDeO z x)) (posteriorKernel ρX z) := by
    filter_upwards [hPost] with z hz
    exact hz ▸ integrable_log_decoderDensity_isotropicGaussian fΨ hfΨ (μPost z) hσ₁ hσ₂ z
  let qQuad : ZHat × EuclideanSpace ℝ (Fin k) → ℝ := fun zx ↦
    -((k : ℝ) / 2) * Real.log (2 * Real.pi * σ₂ ^ 2) - ‖zx.2 - fΨ zx.1‖ ^ 2 / (2 * σ₂ ^ 2)
  have hqQuad : Integrable qQuad (ρX.snd ⊗ₘ posteriorKernel ρX) := by
    rw [← map_swap_eq_compProd_posteriorKernel]
    exact (integrable_const _).sub (((integrable_map_equiv MeasurableEquiv.prodComm _).mpr
      (integrable_norm_sub_sq_of_gaussian_posterior hσ₁ hPost hfΨ hMse_int)).div_const _)
  have hOut_q : Integrable (fun z ↦ ∫ x, ‖qQuad (z, x)‖ ∂posteriorKernel ρX z) ρX.snd := by
    have h := hqQuad.norm; rw [Measure.compProd] at h; simpa using h.integral_compProd
  have hOut : Integrable (fun z ↦
      ∫ x, ‖Real.log (decoderDensity volume qDeO z x)‖ ∂posteriorKernel ρX z) ρX.snd := by
    refine hOut_q.congr ?_; filter_upwards [hPost] with z hz; rw [hz]
    have hae : ∀ᵐ x ∂multivariateGaussian (μPost z) S₁,
        Real.log (decoderDensity volume qDeO z x) = qQuad (z, x) :=
      (multivariateGaussian_absolutelyContinuous_volume (μPost z) hS₁).ae_le
        (log_decoderDensity_isotropicGaussianKernel_ae_volume fΨ hfΨ hσ₂ z)
    exact integral_congr_ae (hae.mono fun _ hx ↦ congrArg norm hx.symm)
  have hvlb := variational_lower_bound_conditional hAC_X hInt_X
    (ae_of_all _ (isotropicGaussianKernel_absolutelyContinuous_volume fΨ hfΨ (sq_pos_of_pos hσ₂)))
    hKL hCond hOut
  rw [integral_posteriorKernel_log_decoderDensity_isotropicGaussian hσ₁ hPost hfΨ hσ₂ hMse_int,
    toReal_relDiffEntropy_volume] at hvlb
  exact ⟨mutualInfo_ne_top_of_gaussian_posterior hσ₁ hPost hμPost hAC_X hInt_X, hvlb⟩
end PosteriorGaussian
end GaussianSourceBound

/-! ### 3. Discrete `L`-Class Semantic Cross-Entropy and Mutual-Information Lower Bound -/
section DiscreteSemanticBound
variable {ZHat : Type*} [MeasurableSpace ZHat] {L : ℕ}
/-- Discrete $L$-class semantic cross-entropy score on `Fin L`. -/
def semanticCrossEntropyScore (pPost qDeS : Kernel ZHat (Fin L)) (zHat : ZHat) : ℝ :=
  ∑ l : Fin L, (pPost zHat).real {l} * Real.log ((qDeS zHat).real {l})
/-- Definitional unfolding of `semanticCrossEntropyScore`. -/
theorem semanticCrossEntropyScore_def (pPost qDeS : Kernel ZHat (Fin L)) (zHat : ZHat) :
    semanticCrossEntropyScore pPost qDeS zHat =
      ∑ l : Fin L, (pPost zHat).real {l} * Real.log ((qDeS zHat).real {l}) := (rfl)
/-- Expected log decoder density wrt `Measure.count` equals `semanticCrossEntropyScore`. -/
theorem integral_log_decoderDensity_count_eq_semanticCrossEntropyScore
    (pPost qDeS : Kernel ZHat (Fin L)) [IsFiniteKernel pPost] [IsFiniteKernel qDeS] (zHat : ZHat) :
    (∫ l, Real.log (decoderDensity Measure.count qDeS zHat l) ∂pPost zHat) =
      semanticCrossEntropyScore pPost qDeS zHat := by
  rw [integral_fintype Integrable.of_finite, semanticCrossEntropyScore_def]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [decoderDensity_count_eq_real_singleton, smul_eq_mul]
private lemma measurable_log_real_singleton_fin (qDeS : Kernel ZHat (Fin L)) :
    Measurable fun sz : Fin L × ZHat ↦ Real.log ((qDeS sz.2).real {sz.1}) := by
  rw [show (fun sz : Fin L × ZHat ↦ Real.log ((qDeS sz.2).real {sz.1})) =
      fun sz ↦ ∑ l : Fin L, if sz.1 = l then Real.log ((qDeS sz.2).real {l}) else 0 by
    ext ⟨_, _⟩; simp]
  exact Finset.measurable_sum Finset.univ fun l _ ↦ Measurable.ite
    ((measurableSet_singleton l).preimage measurable_fst)
    (((qDeS.measurable_coe (measurableSet_singleton l)).comp measurable_snd).ennreal_toReal.log)
    measurable_const
/-- Uniform probability floor implies finite conditional KL and log-likelihood integrability. -/
theorem klDiv_ne_top_and_integrable_log_of_pos_floor [NeZero L]
    (ρS : Measure (Fin L × ZHat)) [IsProbabilityMeasure ρS]
    (qDeS : Kernel ZHat (Fin L)) [IsMarkovKernel qDeS]
    {δ : ℝ} (hδ : 0 < δ) (hFloor : ∀ zHat l, δ ≤ (qDeS zHat).real {l}) :
    klDiv (ρS.map Prod.swap) (ρS.snd ⊗ₘ qDeS) ≠ ⊤ ∧
      Integrable (fun sz : Fin L × ZHat ↦ Real.log ((qDeS sz.2).real {sz.1})) ρS := by
  have hInt : Integrable (fun sz : Fin L × ZHat ↦ Real.log ((qDeS sz.2).real {sz.1})) ρS := by
    refine Integrable.of_bound (measurable_log_real_singleton_fin qDeS).aestronglyMeasurable
      |Real.log δ| (.of_forall fun ⟨l, z⟩ ↦ ?_)
    have h1 := Real.log_le_log hδ (hFloor z l)
    have h2 := Real.log_nonpos (hδ.le.trans (hFloor z l)) (by simp)
    rw [Real.norm_eq_abs, abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
  have hkl_le : ∀ z, klDiv (posteriorKernel ρS z) (qDeS z) ≤ ENNReal.ofReal (-Real.log δ) :=
    fun z ↦ by
      let μ := posteriorKernel ρS z
      have hac : μ ≪ qDeS z := fun E hE ↦ by
        have he : E = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun l hl ↦ by
          have h0 : (qDeS z).real {l} = 0 := by
            simp [measureReal_def, measure_mono_null (Set.singleton_subset_iff.mpr hl) hE]
          linarith [hFloor z l]
        rw [he, measure_empty]
      rw [klDiv_of_ac_of_integrable hac Integrable.of_finite]
      simp only [probReal_univ, add_sub_cancel_right]; refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_fintype Integrable.of_finite]
      calc ∑ l : Fin L, μ.real {l} • llr μ (qDeS z) l
          ≤ ∑ l : Fin L, μ.real {l} * (-Real.log δ) := Finset.sum_le_sum fun l _ ↦ by
            rw [smul_eq_mul]; by_cases hμ0 : μ.real {l} = 0
            · simp [hμ0]
            · have hμ_pos : 0 < μ.real {l} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hμ0)
              have hq_pos : 0 < (qDeS z).real {l} := hδ.trans_le (hFloor z l)
              have hq_ne : (qDeS z) {l} ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hq_pos
              rw [llr, Measure.rnDeriv_eq_measure_singleton_div hq_ne (measure_ne_top _ _),
                ENNReal.toReal_div, ← measureReal_def, ← measureReal_def]
              refine mul_le_mul_of_nonneg_left ?_ hμ_pos.le
              simpa [one_div, Real.log_inv] using Real.log_le_log (div_pos hμ_pos hq_pos)
                (div_le_div₀ zero_le_one (by simp) hδ (hFloor z l))
        _ = -Real.log δ := by
            rw [← Finset.sum_mul, show ∑ l : Fin L, μ.real {l} = 1 by simp [probReal_univ], one_mul]
  rw [klDiv_map_swap_compProd_eq_lintegral]
  exact ⟨ne_top_of_le_ne_top (by simp) (lintegral_mono hkl_le), hInt⟩
/-- **Discrete $L$-class semantic mutual-information variational lower bound**. -/
theorem discrete_semantic_mutualInfo_lower_bound [NeZero L]
    {ρS : Measure (Fin L × ZHat)} [IsProbabilityMeasure ρS]
    {qDeS : Kernel ZHat (Fin L)} [IsMarkovKernel qDeS]
    (hKL_S : klDiv (ρS.map Prod.swap) (ρS.snd ⊗ₘ qDeS) ≠ ⊤)
    (hInt_qS : Integrable (fun sz : Fin L × ZHat ↦ Real.log ((qDeS sz.2).real {sz.1})) ρS) :
    (∫ zHat, semanticCrossEntropyScore (posteriorKernel ρS) qDeS zHat ∂ρS.snd) +
        shannonEntropyReal ρS.fst ≤ (mutualInfo ρS).toReal := by
  have hAC_S : ρS.fst ≪ Measure.count := fun E hE ↦ by
    rw [Measure.count_eq_zero_iff.mp hE, measure_empty]
  have hAC_dec : ∀ᵐ zHat ∂ρS.snd, qDeS zHat ≪ Measure.count :=
    ae_of_all _ fun _ E hE ↦ by rw [Measure.count_eq_zero_iff.mp hE, measure_empty]
  simpa only [integral_log_decoderDensity_count_eq_semanticCrossEntropyScore,
    toReal_relDiffEntropy_count] using variational_lower_bound hAC_S Integrable.of_finite hAC_dec
      hKL_S (by simpa only [decoderDensity_count_eq_real_singleton] using hInt_qS)
end DiscreteSemanticBound

/-! ### 4. Empirical Image Loss, Strong-Law Limits, Variance Offset, and Main JCM Bound -/
section EmpiricalImageLossAndMainBound
section LossDefsAndLimits
variable {Z ZHat : Type*} [MeasurableSpace ZHat] {L k : ℕ}
/-- Empirical image semantic communication objective on $N$ i.i.d. JCM channel trajectories. -/
def empiricalImageLoss (pPostS qDeS : Kernel ZHat (Fin L))
    (fΨ : ZHat → EuclideanSpace ℝ (Fin k)) (lam : ℝ) (N : ℕ)
    (ω : ℕ → ((Fin L × EuclideanSpace ℝ (Fin k)) × Z) × ZHat) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
    (semanticCrossEntropyScore pPostS qDeS (ω n).2 - lam * ‖(ω n).1.1.2 - fΨ (ω n).2‖ ^ 2)
/-- Definitional unfolding of `empiricalImageLoss`. -/
theorem empiricalImageLoss_def (pPostS qDeS : Kernel ZHat (Fin L))
    (fΨ : ZHat → EuclideanSpace ℝ (Fin k)) (lam : ℝ) (N : ℕ)
    (ω : ℕ → ((Fin L × EuclideanSpace ℝ (Fin k)) × Z) × ZHat) :
    empiricalImageLoss pPostS qDeS fΨ lam N ω =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        (semanticCrossEntropyScore pPostS qDeS (ω n).2 - lam * ‖(ω n).1.1.2 - fΨ (ω n).2‖ ^ 2) :=
  (rfl)
variable [MeasurableSpace Z] (μSX : Measure (Fin L × EuclideanSpace ℝ (Fin k)))
  [IsProbabilityMeasure μSX] (κEn : Kernel (EuclideanSpace ℝ (Fin k)) Z) [IsMarkovKernel κEn]
  (κCh : Kernel Z ZHat) [IsMarkovKernel κCh]
/-- Asymptotic population image semantic communication objective. -/
def populationImageLoss [NeZero L] (qDeS : Kernel ZHat (Fin L))
    (fΨ : ZHat → EuclideanSpace ℝ (Fin k)) (lam : ℝ) : ℝ :=
  (∫ zHat, semanticCrossEntropyScore (posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh))
      qDeS zHat ∂jcmReceivedLaw μSX κEn κCh) -
    lam * ∫ xz, ‖xz.1 - fΨ xz.2‖ ^ 2 ∂jcmSourceReceivedLaw μSX κEn κCh
/-- Definitional unfolding of `populationImageLoss`. -/
theorem populationImageLoss_def [NeZero L] (qDeS : Kernel ZHat (Fin L))
    (fΨ : ZHat → EuclideanSpace ℝ (Fin k)) (lam : ℝ) :
    populationImageLoss μSX κEn κCh qDeS fΨ lam =
      (∫ zHat, semanticCrossEntropyScore (posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh))
          qDeS zHat ∂jcmReceivedLaw μSX κEn κCh) -
        lam * ∫ xz, ‖xz.1 - fΨ xz.2‖ ^ 2 ∂jcmSourceReceivedLaw μSX κEn κCh := (rfl)
private lemma tendsto_emp_map_ae {α : Type*} [MeasurableSpace α]
    {π : ((Fin L × EuclideanSpace ℝ (Fin k)) × Z) × ZHat → α} (hπ : Measurable π) {g : α → ℝ}
    (hg : Integrable g ((jcmJointLaw μSX κEn κCh).map π)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ jcmJointLaw μSX κEn κCh),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (π (ω n)))
        atTop (𝓝 (∫ a, g a ∂(jcmJointLaw μSX κEn κCh).map π)) := by
  have hgJ : Integrable (fun p ↦ g (π p)) (jcmJointLaw μSX κEn κCh) :=
    (integrable_map_measure hg.aestronglyMeasurable hπ.aemeasurable).mp hg
  simpa only [smul_eq_mul, integral_map hπ.aemeasurable hg.aestronglyMeasurable] using
    strong_law_ae_infinitePi (jcmJointLaw μSX κEn κCh) hgJ
section SemanticSLLN
variable [NeZero L] (qDeS : Kernel ZHat (Fin L)) [IsMarkovKernel qDeS]
  (hInt_qS : Integrable (fun sz : Fin L × ZHat ↦ Real.log ((qDeS sz.2).real {sz.1}))
    (jcmSemanticReceivedLaw μSX κEn κCh))
include hInt_qS
private lemma integrable_semanticCrossEntropyScore :
    Integrable (fun zHat ↦ semanticCrossEntropyScore
      (posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh)) qDeS zHat)
      (jcmReceivedLaw μSX κEn κCh) := by
  have h1 := integrable_posteriorKernel_log_decoderDensity (mU := Measure.count) (qDe := qDeS)
    (by simpa only [decoderDensity_count_eq_real_singleton] using hInt_qS)
  rw [snd_jcmSemanticReceivedLaw] at h1
  simpa only [integral_log_decoderDensity_count_eq_semanticCrossEntropyScore] using h1
/-- **Strong-law convergence of empirical semantic cross-entropy** along i.i.d. JCM trajectories. -/
theorem tendsto_emp_semanticCrossEntropy_ae :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ jcmJointLaw μSX κEn κCh),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        semanticCrossEntropyScore (posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh))
          qDeS (ω n).2) atTop
        (𝓝 (∫ zHat, semanticCrossEntropyScore
          (posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh)) qDeS zHat
          ∂jcmReceivedLaw μSX κEn κCh)) := by
  have hg := integrable_semanticCrossEntropyScore μSX κEn κCh qDeS hInt_qS
  rw [jcmReceivedLaw_def, Measure.snd] at hg ⊢
  exact tendsto_emp_map_ae μSX κEn κCh measurable_snd hg
/-- **Strong-law convergence of direct sample-label log-likelihood** to cross-entropy score. -/
theorem tendsto_emp_sampleLabelLogLik_ae :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ jcmJointLaw μSX κEn κCh),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        Real.log ((qDeS (ω n).2).real {(ω n).1.1.1})) atTop
        (𝓝 (∫ zHat, semanticCrossEntropyScore
          (posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh)) qDeS zHat
          ∂jcmReceivedLaw μSX κEn κCh)) := by
  have ht := (integral_posteriorKernel_log_decoderDensity (mU := Measure.count) (qDe := qDeS)
    (by simpa only [decoderDensity_count_eq_real_singleton] using hInt_qS)).symm
  rw [snd_jcmSemanticReceivedLaw] at ht
  simp_rw [integral_log_decoderDensity_count_eq_semanticCrossEntropyScore,
    decoderDensity_count_eq_real_singleton] at ht
  rw [← ht, jcmSemanticReceivedLaw_def]
  exact tendsto_emp_map_ae μSX κEn κCh (by fun_prop)
    (jcmSemanticReceivedLaw_def μSX κEn κCh ▸ hInt_qS)
end SemanticSLLN
/-- **Strong-law convergence of empirical source MSE** along i.i.d. JCM trajectories. -/
theorem tendsto_emp_sourceMse_ae (fΨ : ZHat → EuclideanSpace ℝ (Fin k))
    (hInt_mse : Integrable (fun xz : EuclideanSpace ℝ (Fin k) × ZHat ↦ ‖xz.1 - fΨ xz.2‖ ^ 2)
      (jcmSourceReceivedLaw μSX κEn κCh)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ jcmJointLaw μSX κEn κCh),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖(ω n).1.1.2 - fΨ (ω n).2‖ ^ 2)
        atTop (𝓝 (∫ xz, ‖xz.1 - fΨ xz.2‖ ^ 2 ∂jcmSourceReceivedLaw μSX κEn κCh)) := by
  rw [jcmSourceReceivedLaw_def] at hInt_mse ⊢
  exact tendsto_emp_map_ae μSX κEn κCh (by fun_prop) hInt_mse
/-- **Strong-law convergence of `empiricalImageLoss`** to `populationImageLoss`. -/
theorem tendsto_empiricalImageLoss_ae [NeZero L] (qDeS : Kernel ZHat (Fin L)) [IsMarkovKernel qDeS]
    (fΨ : ZHat → EuclideanSpace ℝ (Fin k)) (lam : ℝ)
    (hInt_qS : Integrable (fun sz : Fin L × ZHat ↦ Real.log ((qDeS sz.2).real {sz.1}))
      (jcmSemanticReceivedLaw μSX κEn κCh))
    (hInt_mse : Integrable (fun xz : EuclideanSpace ℝ (Fin k) × ZHat ↦ ‖xz.1 - fΨ xz.2‖ ^ 2)
      (jcmSourceReceivedLaw μSX κEn κCh)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ jcmJointLaw μSX κEn κCh),
      Tendsto (fun N : ℕ ↦ empiricalImageLoss
        (posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh)) qDeS fΨ lam N ω)
        atTop (𝓝 (populationImageLoss μSX κEn κCh qDeS fΨ lam)) := by
  filter_upwards [tendsto_emp_semanticCrossEntropy_ae μSX κEn κCh qDeS hInt_qS,
    tendsto_emp_sourceMse_ae μSX κEn κCh fΨ hInt_mse] with ω hCE hMSE
  rw [populationImageLoss_def]; refine (hCE.sub (hMSE.const_mul lam)).congr fun N ↦ ?_
  rw [empiricalImageLoss_def, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]; ring
section SourcePosteriorMse
variable {μPost fΨ : ZHat → EuclideanSpace ℝ (Fin k)} (hfΨ : Measurable fΨ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
  (hPost : ∀ᵐ zHat ∂jcmReceivedLaw μSX κEn κCh,
    posteriorKernel (jcmSourceReceivedLaw μSX κEn κCh) zHat =
      multivariateGaussian (μPost zHat) ((σ₁ ^ 2) • 1))
  (hMse_int : Integrable (fun zHat ↦ ‖μPost zHat - fΨ zHat‖ ^ 2) (jcmReceivedLaw μSX κEn κCh))
include hfΨ hσ₁ hPost hMse_int
/-- **Conditional variance decomposition**: population source MSE equals posterior-mean MSE plus
$k \sigma_1^2$. -/
theorem integral_sourceMse_eq_posteriorMeanMse_add_var :
    (∫ xz, ‖xz.1 - fΨ xz.2‖ ^ 2 ∂jcmSourceReceivedLaw μSX κEn κCh) =
      (∫ zHat, ‖μPost zHat - fΨ zHat‖ ^ 2 ∂jcmReceivedLaw μSX κEn κCh) + (k : ℝ) * σ₁ ^ 2 := by
  let ρX := jcmSourceReceivedLaw μSX κEn κCh
  have hsnd : ρX.snd = jcmReceivedLaw μSX κEn κCh := snd_jcmSourceReceivedLaw μSX κEn κCh
  let g : ZHat × EuclideanSpace ℝ (Fin k) → ℝ := fun zx ↦ ‖zx.2 - fΨ zx.1‖ ^ 2
  have hg_swap : Integrable g (ρX.map MeasurableEquiv.prodComm) :=
    (integrable_map_equiv MeasurableEquiv.prodComm g).mpr
      (integrable_norm_sub_sq_of_gaussian_posterior hσ₁ (hsnd ▸ hPost) hfΨ (hsnd ▸ hMse_int))
  have hcomp : ρX.map MeasurableEquiv.prodComm = ρX.snd ⊗ₘ posteriorKernel ρX :=
    map_swap_eq_compProd_posteriorKernel ρX
  rw [hcomp] at hg_swap; change (∫ xz, g (MeasurableEquiv.prodComm xz) ∂ρX) = _
  rw [← integral_map_equiv MeasurableEquiv.prodComm g, hcomp, Measure.integral_compProd hg_swap,
    hsnd]
  have hae : ∀ᵐ z ∂jcmReceivedLaw μSX κEn κCh, (∫ x, ‖x - fΨ z‖ ^ 2 ∂posteriorKernel ρX z) =
      ‖μPost z - fΨ z‖ ^ 2 + (k : ℝ) * σ₁ ^ 2 := by
    filter_upwards [hPost] with z hz
    rw [hz, integral_norm_sub_sq_multivariateGaussian_smul_one (μPost z) (fΨ z) hσ₁]
  rw [integral_congr_ae hae, integral_add hMse_int (integrable_const _), integral_const,
    probReal_univ, one_smul]
/-- **Repaired strong-law limit for empirical source MSE** under an isotropic Gaussian posterior. -/
theorem tendsto_emp_sourceMse_gaussianPosterior_ae :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ jcmJointLaw μSX κEn κCh),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖(ω n).1.1.2 - fΨ (ω n).2‖ ^ 2)
        atTop (𝓝 ((∫ zHat, ‖μPost zHat - fΨ zHat‖ ^ 2 ∂jcmReceivedLaw μSX κEn κCh) +
          (k : ℝ) * σ₁ ^ 2)) := by
  have hsnd := snd_jcmSourceReceivedLaw μSX κEn κCh
  rw [← integral_sourceMse_eq_posteriorMeanMse_add_var μSX κEn κCh hfΨ hσ₁ hPost hMse_int]
  exact tendsto_emp_sourceMse_ae μSX κEn κCh fΨ
    (integrable_norm_sub_sq_of_gaussian_posterior hσ₁ (hsnd ▸ hPost) hfΨ (hsnd ▸ hMse_int))
section ImageVILB
variable [NeZero L] (qDeS : Kernel ZHat (Fin L)) [IsMarkovKernel qDeS] {σ₂ : ℝ} (hσ₂ : 0 < σ₂)
  (hInt_qS : Integrable (fun sz : Fin L × ZHat ↦ Real.log ((qDeS sz.2).real {sz.1}))
    (jcmSemanticReceivedLaw μSX κEn κCh))
include hσ₂ hInt_qS
/-- **Exact variational loss specialization for image semantic communications**. -/
theorem generalLoss_image_eq_populationImageLoss_add_const (lam : ℝ) :
    generalLoss Measure.count volume μSX κEn κCh qDeS
        (isotropicGaussianKernel fΨ hfΨ (σ₂ ^ 2)) (2 * σ₂ ^ 2 * lam) =
      populationImageLoss μSX κEn κCh qDeS fΨ lam + shannonEntropyReal μSX.fst +
        2 * σ₂ ^ 2 * lam * ((multivariateDiffEntropy μSX.snd).toReal -
          ((k : ℝ) / 2) * Real.log (2 * Real.pi * σ₂ ^ 2)) := by
  let ρS := jcmSemanticReceivedLaw μSX κEn κCh; let ρX := jcmSourceReceivedLaw μSX κEn κCh
  let qDeO := isotropicGaussianKernel fΨ hfΨ (σ₂ ^ 2)
  have hsndX : ρX.snd = jcmReceivedLaw μSX κEn κCh := snd_jcmSourceReceivedLaw μSX κEn κCh
  have hintS : Integrable
      (fun z ↦ ∫ s, Real.log (decoderDensity Measure.count qDeS z s) ∂posteriorKernel ρS z)
      (jcmReceivedLaw μSX κEn κCh) := by
    simpa only [integral_log_decoderDensity_count_eq_semanticCrossEntropyScore] using
      integrable_semanticCrossEntropyScore μSX κEn κCh qDeS hInt_qS
  have haeO : ∀ᵐ z ∂jcmReceivedLaw μSX κEn κCh,
      (∫ x, Real.log (decoderDensity volume qDeO z x) ∂posteriorKernel ρX z) =
        gaussianCrossEntropyConst k σ₁ σ₂ - gaussianMseScale σ₂ * ‖μPost z - fΨ z‖ ^ 2 := by
    filter_upwards [hPost] with z hz
    rw [hz, integral_log_decoderDensity_isotropicGaussian fΨ hfΨ (μPost z) hσ₁ hσ₂ z]
  have hintO : Integrable
      (fun z ↦ ∫ x, Real.log (decoderDensity volume qDeO z x) ∂posteriorKernel ρX z)
      (jcmReceivedLaw μSX κEn κCh) :=
    ((integrable_const _).sub (hMse_int.const_mul (gaussianMseScale σ₂))).congr
      (haeO.mono fun _ h ↦ h.symm)
  let F : ZHat → ℝ := fun z ↦
    (∫ s, Real.log (decoderDensity Measure.count qDeS z s) ∂posteriorKernel ρS z) +
      (2 * σ₂ ^ 2 * lam) * ∫ x, Real.log (decoderDensity volume qDeO z x) ∂posteriorKernel ρX z
  rw [generalLoss_def, ← integral_jcmReceivedLaw μSX κEn κCh (g := F)
      (hintS.add (hintO.const_mul _)), integral_add hintS (hintO.const_mul _), integral_const_mul]
  have hO_eq := integral_posteriorKernel_log_decoderDensity_isotropicGaussian hσ₁ (hsndX ▸ hPost)
    hfΨ hσ₂ (hsndX ▸ hMse_int)
  rw [hsndX] at hO_eq; simp_rw [integral_log_decoderDensity_count_eq_semanticCrossEntropyScore]
  rw [hO_eq, entropyConstant_def, toReal_relDiffEntropy_count, toReal_relDiffEntropy_volume,
    populationImageLoss_def,
    integral_sourceMse_eq_posteriorMeanMse_add_var μSX κEn κCh hfΨ hσ₁ hPost hMse_int,
    gaussianMseScale_def, gaussianCrossEntropyConst_def]
  field_simp [(sq_pos_of_pos hσ₂).ne']; ring
variable (hμPost : Measurable μPost)
  (hKL_S : klDiv ((jcmSemanticReceivedLaw μSX κEn κCh).map Prod.swap)
    (jcmReceivedLaw μSX κEn κCh ⊗ₘ qDeS) ≠ ⊤)
  (hAC_X : μSX.snd ≪ volume)
  (hInt_X : Integrable (fun x ↦ (μSX.snd.rnDeriv volume x).toReal *
    Real.log ((μSX.snd.rnDeriv volume x).toReal)) volume)
include hμPost hKL_S hAC_X hInt_X
/-- **Population image loss variational lower bound on `miObj`** for $\lambda \ge 0$. -/
theorem populationImageLoss_add_const_le_miObj {lam : ℝ} (hlam : 0 ≤ lam) :
    populationImageLoss μSX κEn κCh qDeS fΨ lam + shannonEntropyReal μSX.fst +
        2 * σ₂ ^ 2 * lam * ((multivariateDiffEntropy μSX.snd).toReal -
          ((k : ℝ) / 2) * Real.log (2 * Real.pi * σ₂ ^ 2)) ≤
      miObj μSX κEn κCh (2 * σ₂ ^ 2 * lam) := by
  have hsndS := snd_jcmSemanticReceivedLaw μSX κEn κCh
  have hsndX := snd_jcmSourceReceivedLaw μSX κEn κCh
  have hfstX := fst_jcmSourceReceivedLaw μSX κEn κCh
  have hSem := discrete_semantic_mutualInfo_lower_bound (hsndS ▸ hKL_S) hInt_qS
  rw [hsndS, fst_jcmSemanticReceivedLaw] at hSem
  have hSrc := (gaussian_source_mutualInfo_lower_bound hσ₁ (hsndX ▸ hPost) hμPost hfΨ hσ₂
    (hfstX ▸ hAC_X) (hfstX ▸ hInt_X) (hsndX ▸ hMse_int)).2
  rw [hsndX, hfstX] at hSrc
  have hlam' : 0 ≤ 2 * σ₂ ^ 2 * lam := mul_nonneg (by positivity) hlam
  refine le_trans (le_of_eq ?_) (miObj_def μSX κEn κCh _ ▸
    add_le_add hSem (mul_le_mul_of_nonneg_left hSrc hlam'))
  rw [populationImageLoss_def,
    integral_sourceMse_eq_posteriorMeanMse_add_var μSX κEn κCh hfΨ hσ₁ hPost hMse_int,
    gaussianMseScale_def, gaussianCrossEntropyConst_def]
  field_simp [(sq_pos_of_pos hσ₂).ne']; ring
/-- **Asymptotic variational lower bound for image semantic communications**. -/
theorem ae_tendsto_empiricalImageLoss_add_const_le_miObj {lam : ℝ} (hlam : 0 ≤ lam) :
    let c := shannonEntropyReal μSX.fst + 2 * σ₂ ^ 2 * lam *
      ((multivariateDiffEntropy μSX.snd).toReal - ((k : ℝ) / 2) * Real.log (2 * Real.pi * σ₂ ^ 2))
    generalLoss Measure.count volume μSX κEn κCh qDeS
        (isotropicGaussianKernel fΨ hfΨ (σ₂ ^ 2)) (2 * σ₂ ^ 2 * lam) ≤
      miObj μSX κEn κCh (2 * σ₂ ^ 2 * lam) ∧
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ jcmJointLaw μSX κEn κCh),
      Tendsto (fun N : ℕ ↦ empiricalImageLoss
        (posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh)) qDeS fΨ lam N ω + c)
        atTop (𝓝 (generalLoss Measure.count volume μSX κEn κCh qDeS
          (isotropicGaussianKernel fΨ hfΨ (σ₂ ^ 2)) (2 * σ₂ ^ 2 * lam))) := by
  intro c; have hsndX := snd_jcmSourceReceivedLaw μSX κEn κCh
  have hgen := generalLoss_image_eq_populationImageLoss_add_const μSX κEn κCh hfΨ hσ₁ hPost hMse_int
    qDeS hσ₂ hInt_qS lam
  have hle := populationImageLoss_add_const_le_miObj μSX κEn κCh hfΨ hσ₁ hPost hMse_int qDeS hσ₂
    hInt_qS hμPost hKL_S hAC_X hInt_X hlam
  refine ⟨by linarith [hgen, hle], ?_⟩
  filter_upwards [tendsto_empiricalImageLoss_ae μSX κEn κCh qDeS fΨ lam hInt_qS
    (integrable_norm_sub_sq_of_gaussian_posterior hσ₁ (hsndX ▸ hPost) hfΨ (hsndX ▸ hMse_int))]
    with ω hω
  simpa only [c, ← add_assoc, ← hgen] using hω.add_const c
end ImageVILB
end SourcePosteriorMse
end LossDefsAndLimits
private lemma condKernel_congr {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] {μ₁ μ₂ : Measure (α × Ω)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (h : μ₁ = μ₂) :
    μ₁.condKernel = μ₂.condKernel := by subst h; rfl
/-- Product semantic-source law $\mathrm{Uniform}(\mathrm{Fin}\ 2) \otimes \mathcal{N}(0, 1)$. -/
abbrev awgnWitnessLaw : Measure (Fin 2 × EuclideanSpace ℝ (Fin 1)) :=
  (PMF.uniformFintype (Fin 2)).toMeasure.prod (multivariateGaussian 0 ((1 ^ 2 : ℝ) • 1))
/-- Unit-power deterministic BPSK encoder sending every input to $1 \in \mathbb{C}^1$. -/
abbrev awgnWitnessEnc : Kernel (EuclideanSpace ℝ (Fin 1)) (Fin 1 → ℂ) :=
  Kernel.const _ (Measure.dirac fun _ ↦ (1 : ℂ))
private lemma awgnBpsk_posterior_eq_gaussian :
    ∀ᵐ zHat ∂jcmReceivedLaw awgnWitnessLaw awgnWitnessEnc (awgnChannelKernel 1 1),
      posteriorKernel (jcmSourceReceivedLaw awgnWitnessLaw awgnWitnessEnc
        (awgnChannelKernel 1 1)) zHat = multivariateGaussian 0 ((1 ^ 2 : ℝ) • 1) := by
  let G₀ : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 ((1 ^ 2 : ℝ) • 1)
  let ν := awgnChannelKernel 1 1 (fun _ ↦ (1 : ℂ))
  have hc : awgnChannelKernel 1 1 ∘ₖ awgnWitnessEnc = Kernel.const _ ν := by
    ext x s hs; rw [Kernel.comp_apply' _ _ _ hs, Kernel.const_apply,
      lintegral_dirac' _ ((awgnChannelKernel 1 1).measurable_coe hs), Kernel.const_apply]
  have hρX : jcmSourceReceivedLaw awgnWitnessLaw awgnWitnessEnc (awgnChannelKernel 1 1) =
      G₀.prod ν := by
    rw [jcmSourceReceivedLaw_eq_compProd, hc, Measure.compProd_const, Measure.snd_prod]
  have hrec : jcmReceivedLaw awgnWitnessLaw awgnWitnessEnc (awgnChannelKernel 1 1) = ν := by
    rw [← snd_jcmSourceReceivedLaw awgnWitnessLaw awgnWitnessEnc _, hρX, Measure.snd_prod]
  rw [posteriorKernel_def, condKernel_congr (by rw [hρX, Measure.prod_swap,
    ← Measure.compProd_const]), hrec]
  exact condKernel_compProd ν (Kernel.const (Fin 1 → ℂ) G₀)
/-- **Concrete discrepancy counterexample on JCM carriers**: posterior-mean MSE vanishes while
empirical sample MSE converges almost surely to $1 \ne 0$. -/
theorem emp_sourceMse_ne_posteriorMeanMse_counterexample :
    let μSX := awgnWitnessLaw; let κEn := awgnWitnessEnc; let κCh := awgnChannelKernel 1 1
    let μPost : (Fin 1 → ℂ) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0; let fΨ := μPost
    (∀ᵐ z ∂jcmReceivedLaw μSX κEn κCh, posteriorKernel (jcmSourceReceivedLaw μSX κEn κCh) z =
        multivariateGaussian (μPost z) ((1 ^ 2 : ℝ) • 1)) ∧
    (∫ z, ‖μPost z - fΨ z‖ ^ 2 ∂jcmReceivedLaw μSX κEn κCh) = 0 ∧
    (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ jcmJointLaw μSX κEn κCh),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖(ω n).1.1.2 - fΨ (ω n).2‖ ^ 2)
        atTop (𝓝 1)) ∧
    (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ jcmJointLaw μSX κEn κCh),
      ¬ Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖(ω n).1.1.2 - fΨ (ω n).2‖ ^ 2)
        atTop (𝓝 (∫ z, ‖μPost z - fΨ z‖ ^ 2 ∂jcmReceivedLaw μSX κEn κCh))) := by
  intro μSX κEn κCh μPost fΨ; have hPost := awgnBpsk_posterior_eq_gaussian
  have hMean0 : (∫ z, ‖μPost z - fΨ z‖ ^ 2 ∂jcmReceivedLaw μSX κEn κCh) = 0 := by simp [μPost, fΨ]
  have hT1 : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ jcmJointLaw μSX κEn κCh),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖(ω n).1.1.2 - fΨ (ω n).2‖ ^ 2)
        atTop (𝓝 1) := by
    simpa only [hMean0, zero_add, Nat.cast_one, one_pow, mul_one] using
      tendsto_emp_sourceMse_gaussianPosterior_ae μSX κEn κCh (μPost := μPost) (fΨ := fΨ)
        measurable_const zero_lt_one hPost (by simp [μPost, fΨ])
  exact ⟨hPost, hMean0, hT1,
    hT1.mono fun _ h1 h0 ↦ one_ne_zero (tendsto_nhds_unique h1 (hMean0 ▸ h0))⟩
/-- **Intended-domain AWGN JCM witness** exhibiting power/SNR feasibility, `generalLoss < miObj`,
and almost-sure empirical image loss convergence. -/
theorem imageJcmCorollary_witness {lam : ℝ} (hlam : 0 < lam) :
    let μSX := awgnWitnessLaw; let κEn := awgnWitnessEnc; let κCh := awgnChannelKernel 1 1
    let qDeS := Kernel.const (Fin 1 → ℂ) (PMF.uniformFintype (Fin 2)).toMeasure
    let fΨ : (Fin 1 → ℂ) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    let c := shannonEntropyReal μSX.fst + 2 * (1 : ℝ) ^ 2 * lam *
      ((multivariateDiffEntropy μSX.snd).toReal -
        (((1 : ℕ) : ℝ) / 2) * Real.log (2 * Real.pi * (1 : ℝ) ^ 2))
    SatisfiesAvgPowerConstraint (κEn ∘ₘ μSX.snd) 1 ∧ 0 < channelSNR 1 1 ∧
    generalLoss Measure.count volume μSX κEn κCh qDeS
        (isotropicGaussianKernel fΨ measurable_const ((1 : ℝ) ^ 2)) (2 * (1 : ℝ) ^ 2 * lam) <
      miObj μSX κEn κCh (2 * (1 : ℝ) ^ 2 * lam) ∧
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ jcmJointLaw μSX κEn κCh),
      Tendsto (fun N : ℕ ↦ empiricalImageLoss
        (posteriorKernel (jcmSemanticReceivedLaw μSX κEn κCh)) qDeS fΨ lam N ω + c)
        atTop (𝓝 (generalLoss Measure.count volume μSX κEn κCh qDeS
          (isotropicGaussianKernel fΨ measurable_const ((1 : ℝ) ^ 2))
          (2 * (1 : ℝ) ^ 2 * lam))) := by
  intro μSX κEn κCh qDeS fΨ c; have hPost := awgnBpsk_posterior_eq_gaussian
  have hsnd_μ : μSX.snd = multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [μSX, awgnWitnessLaw]; rw [Measure.snd_prod]; simp
  have hAC_G := multivariateGaussian_absolutelyContinuous_volume
    (0 : EuclideanSpace ℝ (Fin 1)) Matrix.PosDef.one
  have hInt_X : Integrable (fun x ↦ (μSX.snd.rnDeriv volume x).toReal *
      Real.log ((μSX.snd.rnDeriv volume x).toReal)) volume := by
    rw [hsnd_μ]
    have hb := congrArg Neg.neg (multivariateDiffEntropy_multivariateGaussian
      (m := (0 : EuclideanSpace ℝ (Fin 1))) Matrix.PosDef.one)
    rw [multivariateDiffEntropy_def, relDiffEntropy_def, neg_neg, ← EReal.coe_neg] at hb
    exact (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hAC_G).mpr
      (hb ▸ ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩)
  obtain ⟨hKL_S', hInt_qS⟩ := klDiv_ne_top_and_integrable_log_of_pos_floor
    (jcmSemanticReceivedLaw μSX κEn κCh) qDeS (δ := 2⁻¹) (by norm_num) fun _ _ ↦ by
      simp [qDeS, measureReal_def]
  let μPost : (Fin 1 → ℂ) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hKL_S := snd_jcmSemanticReceivedLaw μSX κEn κCh ▸ hKL_S'
  obtain ⟨-, htend⟩ := ae_tendsto_empiricalImageLoss_add_const_le_miObj μSX κEn κCh (fΨ := fΨ)
    measurable_const zero_lt_one hPost (by simp [fΨ]) qDeS zero_lt_one hInt_qS
    measurable_const hKL_S (hsnd_μ ▸ hAC_G) hInt_X hlam.le
  have hgen1 := generalLoss_image_eq_populationImageLoss_add_const μSX κEn κCh (fΨ := fΨ)
    measurable_const zero_lt_one hPost (by simp [fΨ]) qDeS zero_lt_one hInt_qS lam
  have hle0 := populationImageLoss_add_const_le_miObj μSX κEn κCh (fΨ := μPost) measurable_const
    zero_lt_one hPost (by simp [μPost]) qDeS zero_lt_one hInt_qS measurable_const hKL_S
    (hsnd_μ ▸ hAC_G) hInt_X hlam.le
  have hmse1 := integral_sourceMse_eq_posteriorMeanMse_add_var μSX κEn κCh (fΨ := fΨ)
    measurable_const zero_lt_one hPost (by simp [fΨ])
  have hmse0 := integral_sourceMse_eq_posteriorMeanMse_add_var μSX κEn κCh (fΨ := μPost)
    measurable_const zero_lt_one hPost (by simp [μPost])
  simp only [μPost, fΨ, sub_self, norm_zero, zero_sub, norm_neg, one_pow, zero_pow two_ne_zero,
    integral_const, probReal_univ, one_smul, Nat.cast_one, mul_one, zero_add] at hmse1 hmse0
  have hv_ne : fΨ 0 ≠ 0 := fun h ↦
    one_ne_zero (α := ℝ) (by simpa [fΨ] using congrFun (congrArg WithLp.ofLp h) 0)
  have hgap : 0 < lam * ‖fΨ 0‖ ^ 2 := mul_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr hv_ne))
  simp only [fΨ] at hgap
  have hlt : generalLoss Measure.count volume μSX κEn κCh qDeS
      (isotropicGaussianKernel fΨ measurable_const ((1 : ℝ) ^ 2)) (2 * (1 : ℝ) ^ 2 * lam) <
      miObj μSX κEn κCh (2 * (1 : ℝ) ^ 2 * lam) := by
    refine lt_of_lt_of_le ?_ hle0
    rw [hgen1, populationImageLoss_def, populationImageLoss_def, hmse1, hmse0]; linarith [hgap]
  have hpow : SatisfiesAvgPowerConstraint (κEn ∘ₘ μSX.snd) 1 := by
    have hb : κEn ∘ₘ μSX.snd = .dirac fun _ ↦ 1 := by simp [κEn, Measure.const_comp]
    rw [satisfiesAvgPowerConstraint_iff, hb]; exact ⟨integrable_dirac (by simp), by simp⟩
  exact ⟨hpow, channelSNR_pos zero_lt_one zero_lt_one, hlt, htend⟩
end EmpiricalImageLossAndMainBound
end
end Papers.arxiv_2310_06690
