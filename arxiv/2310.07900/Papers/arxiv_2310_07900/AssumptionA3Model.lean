module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruchira Ray, Marco Avella Medina, Cynthia
   Rush, "Asymptotics for power posterior mean estimation", arXiv:2310.07900 (v2),
   https://arxiv.org/abs/2310.07900, DOI: https://doi.org/10.1109/Allerton58177.2023.10313460.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07900.WitnessesAndErrata

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Normalized Mixture Model for the Pointwise-in-$n$ Assumption `(A3)` Counterexample

Defines the normalized 1-dimensional parametric probability density family
`normalizedPerturbedModel` and data-generating laws `scaledGaussianLaw`
($\mathcal{N}(0, (n+4)^{-1} I_1)$, well-specified at $\theta^* = 0$), and establishes unit
sample-space normalization, model regularity, unique global MLE
$\hat{\theta}^{ML}_n(\omega) = \omega$, Assumptions `(A0)` and `(A2)`, and
normalizing-constant lower bounds used in `AssumptionA3Counterexample.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2310_07900

section PointwiseA3Model

/-- Measurable equivalence between 1-dimensional Euclidean space and `ℝ`. -/
private noncomputable def finOneMeasEquiv' : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_finOneMeasEquiv' :
    MeasurePreserving finOneMeasEquiv' volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

lemma finOne_norm_sq' (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]

lemma finOne_norm_eq_abs' (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |x.ofLp 0| := by
  have h : ‖x‖ ^ 2 = |x.ofLp 0| ^ 2 := by rw [finOne_norm_sq', sq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x.ofLp 0)]

private lemma finOne_toEuclideanLin_one' (x : EuclideanSpace ℝ (Fin 1)) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x = x := by
  ext i; fin_cases i; simp [Matrix.toEuclideanLin]

private lemma finOne_det_smul_one' (c : ℝ) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = c := by simp

private lemma finOne_inv_smul_one' {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, mul_one]

lemma tendsto_sqrt_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop := by
  have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  exact h1.congr fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm

/-- Secondary peak parameter interval $[2, 3] \subseteq \mathbb{R}^1$. -/
@[nolint defsWithUnderscore]
def I23 : Set (EuclideanSpace ℝ (Fin 1)) :=
  {θ : EuclideanSpace ℝ (Fin 1) | θ.ofLp 0 ∈ Set.Icc (2 : ℝ) 3}

/-- Unfolding equation for `I23`. -/
lemma I23_def : I23 = {θ : EuclideanSpace ℝ (Fin 1) | θ.ofLp 0 ∈ Set.Icc (2 : ℝ) 3} := by
  unfold I23; rfl

lemma measurableSet_I23 : MeasurableSet I23 :=
  measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable

private lemma gaussianLocationPrior_eq_exp' (θ : EuclideanSpace ℝ (Fin 1)) :
    gaussianLocationPrior θ =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-‖θ‖ ^ 2 / 2) := by
  rw [gaussianLocationPrior_def, multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, Nat.cast_one, Matrix.det_one, Real.one_rpow, mul_one,
    inv_one, sub_zero, finOne_toEuclideanLin_one', real_inner_self_eq_norm_sq]

lemma gaussianLocationPrior_rpow_integrable {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖ ^ m * gaussianLocationPrior θ) volume := by
  have hcov : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have h_int := integrable_norm_rpow_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
    hcov.posSemidef hm
  rw [multivariateGaussian_eq_withDensity hcov 0,
    integrable_withDensity_iff (measurable_multivariateGaussianPDF 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (ae_of_all _ fun θ ↦ multivariateGaussianPDF_lt_top 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) θ)]
    at h_int
  refine h_int.congr (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [gaussianLocationPrior_def, toReal_multivariateGaussianPDF]

lemma gaussianLocationPrior_integrable : Integrable gaussianLocationPrior volume := by
  simpa using gaussianLocationPrior_rpow_integrable (m := 0) le_rfl

lemma integrable_multivariateGaussianPDFReal_posDef'
    (μ : EuclideanSpace ℝ (Fin 1)) {cov : Matrix (Fin 1) (Fin 1) ℝ} (hcov : cov.PosDef) :
    Integrable (multivariateGaussianPDFReal μ cov) volume := by
  have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ))
      (multivariateGaussian μ cov) := integrable_const 1
  rw [multivariateGaussian_eq_withDensity hcov μ,
    integrable_withDensity_iff (measurable_multivariateGaussianPDF μ cov)
      (ae_of_all _ fun x ↦ multivariateGaussianPDF_lt_top μ cov x)] at h1
  exact h1.congr (ae_of_all _ fun x ↦ by simp [toReal_multivariateGaussianPDF])

lemma integral_multivariateGaussianPDFReal_posDef'
    (μ : EuclideanSpace ℝ (Fin 1)) {cov : Matrix (Fin 1) (Fin 1) ℝ} (hcov : cov.PosDef) :
    ∫ θ, multivariateGaussianPDFReal μ cov θ ∂volume = 1 := by
  have h1 := integral_withDensity_ofReal (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    (measurable_multivariateGaussianPDFReal μ cov).aemeasurable
    (ae_of_all _ fun θ ↦ multivariateGaussianPDFReal_nonneg μ cov θ) (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, ← multivariateGaussianPDF_def] at h1
  rw [← h1, ← multivariateGaussian_eq_withDensity hcov μ]
  simp

lemma integral_mul_multivariateGaussianPDFReal {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : EuclideanSpace ℝ (Fin 1))
    {cov : Matrix (Fin 1) (Fin 1) ℝ} (hcov : cov.PosDef)
    (g : EuclideanSpace ℝ (Fin 1) → F) :
    ∫ θ, multivariateGaussianPDFReal μ cov θ • g θ ∂volume =
      ∫ θ, g θ ∂(multivariateGaussian μ cov) := by
  have h_with := integral_withDensity_ofReal
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    (measurable_multivariateGaussianPDFReal μ cov).aemeasurable
    (ae_of_all _ fun θ ↦ multivariateGaussianPDFReal_nonneg μ cov θ) g
  simp only [← multivariateGaussianPDF_def] at h_with
  rw [← h_with, ← multivariateGaussian_eq_withDensity hcov μ]

lemma multivariateGaussian_map_coord0 (μ : EuclideanSpace ℝ (Fin 1))
    {s : ℝ} (hs : 0 < s) :
    (multivariateGaussian μ (s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))).map
        (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ.ofLp 0) =
      gaussianReal (μ.ofLp 0) (Real.toNNReal (s⁻¹)) := by
  have hcov : (s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (inv_pos.mpr hs)
  have hcoord : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ.ofLp 0) =
      fun θ ↦ ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), θ⟫ :=
    funext fun θ ↦ by simp [EuclideanSpace.inner_single_left]
  rw [hcoord, map_inner_multivariateGaussian μ
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) hcov.posSemidef]
  have h_mean : ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), μ⟫ = μ.ofLp 0 := by
    simp [EuclideanSpace.inner_single_left]
  have h_var : ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      (s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))⟫ = s⁻¹ := by
    rw [map_smul, LinearMap.smul_apply, finOne_toEuclideanLin_one', inner_smul_right,
      EuclideanSpace.inner_single_left]
    simp
  rw [h_mean, h_var]

lemma multivariateGaussianPDFReal_finOne_eq (μ : EuclideanSpace ℝ (Fin 1))
    {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 1)) :
    multivariateGaussianPDFReal μ ((1 / s) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * s ^ ((1 : ℝ) / 2) *
        Real.exp (-(s / 2) * ‖x - μ‖ ^ 2) := by
  rw [one_div s, multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, Nat.cast_one]
  have hdet : (s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det ^ (-(1 : ℝ) / 2) =
      s ^ ((1 : ℝ) / 2) := by
    rw [finOne_det_smul_one', Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
    congr 1; ring
  have hquad : -⟪x - μ, (s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹.toEuclideanLin (x - μ)⟫ / 2 =
      -(s / 2) * ‖x - μ‖ ^ 2 := by
    rw [finOne_inv_smul_one' (inv_ne_zero hs.ne'), inv_inv s, map_smul, LinearMap.smul_apply,
      finOne_toEuclideanLin_one', inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  rw [hdet, hquad]

/-- Data-generating law $P_{0,n} = \mathcal{N}(0, (n+4)^{-1} I_1)$ for the `(A3)` counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def scaledGaussianLaw (n : ℕ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  multivariateGaussian 0 ((1 / ((n : ℝ) + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))

/-- Unfolding equation for `scaledGaussianLaw`. -/
lemma scaledGaussianLaw_def (n : ℕ) :
    scaledGaussianLaw n =
      multivariateGaussian 0 ((1 / ((n : ℝ) + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  unfold scaledGaussianLaw; rfl

instance instIsProbabilityMeasureScaledGaussianLaw (n : ℕ) :
    IsProbabilityMeasure (scaledGaussianLaw n) := by
  unfold scaledGaussianLaw; infer_instance

/-- Common peak value $\sqrt{(n+4)/(2\pi)}$ of the normalized mixture model at $\theta = \omega$. -/
@[nolint defsWithUnderscore]
noncomputable def normPeakConst (n : ℕ) : ℝ :=
  (2 * Real.pi) ^ (-(1 : ℝ) / 2) * ((n : ℝ) + 4) ^ ((1 : ℝ) / 2)

/-- Unfolding equation for `normPeakConst`. -/
lemma normPeakConst_def (n : ℕ) :
    normPeakConst n = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * ((n : ℝ) + 4) ^ ((1 : ℝ) / 2) := by
  unfold normPeakConst; rfl

lemma normPeakConst_pos (n : ℕ) : 0 < normPeakConst n :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)

/-- Properly normalized parametric family of probability densities for the `(A3)` counterexample:
a $\mathcal{N}(\theta, (n+4)^{-1} I_1)$ density outside $[2, 3]$, and a $1/2$--$1/2$ mixture of
$\mathcal{N}(\theta, (4(n+4))^{-1} I_1)$ and $\mathrm{Unif}([-1/2, 1/2])$ on $[2, 3]$. -/
@[nolint defsWithUnderscore]
noncomputable def normalizedPerturbedModel (n : ℕ)
    (ω θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if θ.ofLp 0 ∈ Set.Icc (2 : ℝ) 3 then
    (1 / 2 : ℝ) * multivariateGaussianPDFReal θ
        ((1 / (4 * ((n : ℝ) + 4))) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ω +
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 / 2 : ℝ)) (ω.ofLp 0)
  else
    multivariateGaussianPDFReal θ
      ((1 / ((n : ℝ) + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ω

/-- Unfolding equation for `normalizedPerturbedModel`. -/
lemma normalizedPerturbedModel_def (n : ℕ) (ω θ : EuclideanSpace ℝ (Fin 1)) :
    normalizedPerturbedModel n ω θ =
      if θ.ofLp 0 ∈ Set.Icc (2 : ℝ) 3 then
        (1 / 2 : ℝ) * multivariateGaussianPDFReal θ
            ((1 / (4 * ((n : ℝ) + 4))) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ω +
          (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 / 2 : ℝ)) (ω.ofLp 0)
      else
        multivariateGaussianPDFReal θ
          ((1 / ((n : ℝ) + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ω := by
  unfold normalizedPerturbedModel; rfl

lemma normalizedPerturbedModel_of_not_I23 {n : ℕ}
    {ω θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∉ I23) :
    normalizedPerturbedModel n ω θ =
      normPeakConst n * Real.exp (-(((n : ℝ) + 4) / 2) * ‖θ - ω‖ ^ 2) := by
  have hθ' : θ.ofLp 0 ∉ Set.Icc (2 : ℝ) 3 := hθ
  rw [normalizedPerturbedModel]
  simp only [hθ', ↓reduceIte]
  rw [multivariateGaussianPDFReal_finOne_eq θ (by positivity : (0 : ℝ) < (n : ℝ) + 4), norm_sub_rev]
  rfl

lemma normalizedPerturbedModel_of_I23 {n : ℕ}
    {ω θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∈ I23) :
    normalizedPerturbedModel n ω θ =
      normPeakConst n * Real.exp (-(2 * ((n : ℝ) + 4)) * ‖θ - ω‖ ^ 2) +
        (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 / 2 : ℝ)) (ω.ofLp 0) := by
  have hθ' : θ.ofLp 0 ∈ Set.Icc (2 : ℝ) 3 := hθ
  rw [normalizedPerturbedModel]
  simp only [hθ', ↓reduceIte]
  rw [multivariateGaussianPDFReal_finOne_eq θ (by positivity : (0 : ℝ) < 4 * ((n : ℝ) + 4)),
    norm_sub_rev]
  have h4 : (4 * ((n : ℝ) + 4)) ^ ((1 : ℝ) / 2) = 2 * ((n : ℝ) + 4) ^ ((1 : ℝ) / 2) := by
    rw [Real.mul_rpow (by norm_num) (by positivity),
      show (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 by norm_num]
  have hexp : -(4 * ((n : ℝ) + 4) / 2) * ‖θ - ω‖ ^ 2 = -(2 * ((n : ℝ) + 4)) * ‖θ - ω‖ ^ 2 := by
    ring
  rw [h4, hexp, normPeakConst]
  ring_nf

lemma normalizedPerturbedModel_integral_eq_one (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin 1)) :
    ∫ ω, normalizedPerturbedModel n ω θ ∂volume = 1 := by
  by_cases hθ : θ.ofLp 0 ∈ Set.Icc (2 : ℝ) 3
  · have h_fun : (fun ω ↦ normalizedPerturbedModel n ω θ) = fun ω ↦
        (1 / 2 : ℝ) * multivariateGaussianPDFReal θ
            ((1 / (4 * ((n : ℝ) + 4))) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ω +
          (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 / 2 : ℝ)) (ω.ofLp 0) :=
      funext fun ω ↦ by rw [normalizedPerturbedModel]; simp only [hθ, ↓reduceIte]
    have hcov : ((1 / (4 * ((n : ℝ) + 4))) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (by positivity)
    have h1 : Integrable (fun ω ↦ (1 / 2 : ℝ) * multivariateGaussianPDFReal θ
        ((1 / (4 * ((n : ℝ) + 4))) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ω) volume :=
      (integrable_multivariateGaussianPDFReal_posDef' θ hcov).const_mul _
    let E : Set (EuclideanSpace ℝ (Fin 1)) :=
      {ω : EuclideanSpace ℝ (Fin 1) | ω.ofLp 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
    have hE_meas : MeasurableSet E :=
      measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
    have hE_vol : volume E = ENNReal.ofReal 1 := by
      rw [show E = finOneMeasEquiv' ⁻¹' Set.Icc (-1 / 2 : ℝ) (1 / 2) from rfl,
        measurePreserving_finOneMeasEquiv'.measure_preimage
          (s := Set.Icc (-1 / 2 : ℝ) (1 / 2)) measurableSet_Icc.nullMeasurableSet,
        Real.volume_Icc]
      norm_num
    have hE_ind : (fun ω : EuclideanSpace ℝ (Fin 1) ↦
        (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 / 2 : ℝ)) (ω.ofLp 0)) =
        E.indicator (fun _ ↦ (1 / 2 : ℝ)) := by
      ext ω
      by_cases hω : ω ∈ E
      · have hω' : ω.ofLp 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := hω
        rw [indicator_of_mem hω', indicator_of_mem hω]
      · have hω' : ω.ofLp 0 ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) := hω
        rw [indicator_of_notMem hω', indicator_of_notMem hω]
    have h2 : Integrable (fun ω : EuclideanSpace ℝ (Fin 1) ↦
        (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 / 2 : ℝ)) (ω.ofLp 0)) volume := by
      rw [hE_ind]
      exact (integrableOn_const (hs := by rw [hE_vol]; exact ENNReal.ofReal_lt_top.ne)
        (C := (1 / 2 : ℝ))).integrable_indicator hE_meas
    rw [h_fun, integral_add h1 h2, integral_const_mul,
      integral_multivariateGaussianPDFReal_posDef' θ hcov, hE_ind,
      integral_indicator hE_meas, setIntegral_const, smul_eq_mul, Measure.real, hE_vol,
      ENNReal.toReal_ofReal zero_le_one]
    norm_num
  · have h_fun : (fun ω ↦ normalizedPerturbedModel n ω θ) = fun ω ↦
        multivariateGaussianPDFReal θ
          ((1 / ((n : ℝ) + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ω :=
      funext fun ω ↦ by rw [normalizedPerturbedModel]; simp only [hθ, ↓reduceIte]
    have hcov : ((1 / ((n : ℝ) + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (by positivity)
    rw [h_fun, integral_multivariateGaussianPDFReal_posDef' θ hcov]

lemma normalizedPerturbedModel_pos (n : ℕ) (ω θ : EuclideanSpace ℝ (Fin 1)) :
    0 < normalizedPerturbedModel n ω θ := by
  by_cases hθ : θ ∈ I23
  · rw [normalizedPerturbedModel_of_I23 hθ]
    have h1 : 0 < normPeakConst n * Real.exp (-(2 * ((n : ℝ) + 4)) * ‖θ - ω‖ ^ 2) :=
      mul_pos (normPeakConst_pos n) (Real.exp_pos _)
    have h2 : 0 ≤ (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 / 2 : ℝ)) (ω.ofLp 0) :=
      indicator_nonneg (fun _ _ ↦ by norm_num) _
    linarith
  · rw [normalizedPerturbedModel_of_not_I23 hθ]
    exact mul_pos (normPeakConst_pos n) (Real.exp_pos _)

lemma normalizedPerturbedModel_le (n : ℕ) (ω θ : EuclideanSpace ℝ (Fin 1)) :
    normalizedPerturbedModel n ω θ ≤ normPeakConst n + 1 / 2 := by
  by_cases hθ : θ ∈ I23
  · rw [normalizedPerturbedModel_of_I23 hθ]
    have hexp : Real.exp (-(2 * ((n : ℝ) + 4)) * ‖θ - ω‖ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos : 0 ≤ 2 * ((n : ℝ) + 4) * ‖θ - ω‖ ^ 2 := by positivity
      linarith
    have hind : (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 / 2 : ℝ)) (ω.ofLp 0) ≤
        1 / 2 := by
      by_cases hω : ω.ofLp 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
      · rw [indicator_of_mem hω]
      · rw [indicator_of_notMem hω]; norm_num
    nlinarith [(normPeakConst_pos n).le]
  · rw [normalizedPerturbedModel_of_not_I23 hθ]
    have hexp : Real.exp (-(((n : ℝ) + 4) / 2) * ‖θ - ω‖ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos : 0 ≤ ((n : ℝ) + 4) / 2 * ‖θ - ω‖ ^ 2 := by positivity
      linarith
    nlinarith [(normPeakConst_pos n).le]

lemma normalizedPerturbedModel_ge_fast_gaussian (n : ℕ)
    (ω θ : EuclideanSpace ℝ (Fin 1)) :
    normPeakConst n * Real.exp (-(2 * ((n : ℝ) + 4)) * ‖θ - ω‖ ^ 2) ≤
      normalizedPerturbedModel n ω θ := by
  by_cases hθ : θ ∈ I23
  · rw [normalizedPerturbedModel_of_I23 hθ]
    have h2 : 0 ≤ (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 / 2 : ℝ)) (ω.ofLp 0) :=
      indicator_nonneg (fun _ _ ↦ by norm_num) _
    linarith
  · rw [normalizedPerturbedModel_of_not_I23 hθ]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (normPeakConst_pos n).le
    have hpos : 0 ≤ ((n : ℝ) + 4) * ‖θ - ω‖ ^ 2 := by positivity
    linarith

lemma normalizedPerturbedModel_le_slow_gaussian_of_not_E {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin 1)} (hω : ω.ofLp 0 ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (θ : EuclideanSpace ℝ (Fin 1)) :
    normalizedPerturbedModel n ω θ ≤
      normPeakConst n * Real.exp (-(((n : ℝ) + 4) / 2) * ‖θ - ω‖ ^ 2) := by
  by_cases hθ : θ ∈ I23
  · rw [normalizedPerturbedModel_of_I23 hθ, indicator_of_notMem hω, add_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (normPeakConst_pos n).le
    have hpos : 0 ≤ ((n : ℝ) + 4) * ‖θ - ω‖ ^ 2 := by positivity
    linarith
  · rw [normalizedPerturbedModel_of_not_I23 hθ]

lemma measurable_joint_normalizedPerturbedModel (n : ℕ) :
    Measurable (Function.uncurry (normalizedPerturbedModel n)) := by
  have h_eq : Function.uncurry (normalizedPerturbedModel n) = fun p ↦
      if p.2.ofLp 0 ∈ Set.Icc (2 : ℝ) 3 then
        normPeakConst n * Real.exp (-(2 * ((n : ℝ) + 4)) * ‖p.2 - p.1‖ ^ 2) +
          (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 / 2 : ℝ)) (p.1.ofLp 0)
      else
        normPeakConst n * Real.exp (-(((n : ℝ) + 4) / 2) * ‖p.2 - p.1‖ ^ 2) := by
    ext ⟨ω, θ⟩
    by_cases hθ : θ ∈ I23
    · have hθ' : θ.ofLp 0 ∈ Set.Icc (2 : ℝ) 3 := hθ
      simp [Function.uncurry, hθ', normalizedPerturbedModel_of_I23 hθ]
    · have hθ' : θ.ofLp 0 ∉ Set.Icc (2 : ℝ) 3 := hθ
      simp [Function.uncurry, hθ', normalizedPerturbedModel_of_not_I23 hθ]
  rw [h_eq]
  have h_pred : MeasurableSet
      {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
        p.2.ofLp 0 ∈ Set.Icc (2 : ℝ) 3} :=
    measurableSet_Icc.preimage
      ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp measurable_snd)
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      normPeakConst n * Real.exp (-(2 * ((n : ℝ) + 4)) * ‖p.2 - p.1‖ ^ 2) +
        (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 / 2 : ℝ)) (p.1.ofLp 0)) :=
    (by fun_prop : Measurable _).add
      (Measurable.indicator (by fun_prop) (measurableSet_Icc.preimage
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp measurable_fst)))
  have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      normPeakConst n * Real.exp (-(((n : ℝ) + 4) / 2) * ‖p.2 - p.1‖ ^ 2)) := by
    fun_prop
  exact Measurable.ite h_pred h1 h2

lemma measurable_normalizedPerturbedModel (n : ℕ)
    (ω : EuclideanSpace ℝ (Fin 1)) :
    Measurable (normalizedPerturbedModel n ω) :=
  (measurable_joint_normalizedPerturbedModel n).comp (measurable_const.prodMk measurable_id)

/-- Uniform positive lower bound on the $[2, 3]$ unnormalized posterior mass when
$\omega_0 \in [-1/2, 1/2]$. -/
@[nolint defsWithUnderscore]
noncomputable def zMinConst : ℝ :=
  (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * ∫ θ in I23, gaussianLocationPrior θ ∂volume

/-- Unfolding equation for `zMinConst`. -/
lemma zMinConst_def :
    zMinConst = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * ∫ θ in I23, gaussianLocationPrior θ ∂volume := by
  unfold zMinConst; rfl

lemma zMinConst_pos : 0 < zMinConst := by
  have h_vol : volume I23 = ENNReal.ofReal 1 := by
    rw [show I23 = finOneMeasEquiv' ⁻¹' Set.Icc (2 : ℝ) 3 from rfl,
      measurePreserving_finOneMeasEquiv'.measure_preimage
        (s := Set.Icc (2 : ℝ) 3) measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
    norm_num
  have h_prior_lb : ∀ θ ∈ I23,
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(9 : ℝ) / 2) ≤ gaussianLocationPrior θ := by
    intro θ hθ
    rw [gaussianLocationPrior_eq_exp']
    have hnorm : ‖θ‖ ^ 2 ≤ 9 := by
      rw [finOne_norm_sq']; have hθ' : (2 : ℝ) ≤ θ.ofLp 0 ∧ θ.ofLp 0 ≤ 3 := hθ; nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (Real.rpow_nonneg (by positivity) _)
  have hc_pos : 0 < (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(9 : ℝ) / 2) := by positivity
  have h_int_pos : 0 < ∫ θ in I23, gaussianLocationPrior θ ∂volume := by
    have h_const_int : IntegrableOn
        (fun _ ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(9 : ℝ) / 2)) I23 volume :=
      integrableOn_const (hs := by rw [h_vol]; exact ENNReal.ofReal_lt_top.ne)
    have h_mono := setIntegral_mono_on h_const_int gaussianLocationPrior_integrable.integrableOn
      measurableSet_I23 h_prior_lb
    rw [setIntegral_const, smul_eq_mul, Measure.real, h_vol, ENNReal.toReal_ofReal zero_le_one,
      one_mul] at h_mono
    linarith
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) h_int_pos

private lemma conjugate_exponent_identity' (τ : ℝ) (ω θ : EuclideanSpace ℝ (Fin 1))
    (hs : τ * (1 / 2 : ℝ) + 1 ≠ 0) :
    -(τ * (1 / 2 : ℝ) / 2) * ‖θ - ω‖ ^ 2 + (-‖θ‖ ^ 2 / 2) =
      -((τ * (1 / 2 : ℝ) + 1) / 2) *
          ‖θ - (τ * (1 / 2 : ℝ) / (τ * (1 / 2 : ℝ) + 1)) • ω‖ ^ 2 -
        (τ * (1 / 2 : ℝ) / (2 * (τ * (1 / 2 : ℝ) + 1))) * ‖ω‖ ^ 2 := by
  set s := τ * (1 / 2 : ℝ) + 1
  have hs' : (2 : ℝ) + τ ≠ 0 := by intro h; apply hs; dsimp only [s]; linarith
  rw [finOne_norm_sq' (θ - ω), finOne_norm_sq' θ,
    finOne_norm_sq' (θ - (τ * (1 / 2 : ℝ) / s) • ω), finOne_norm_sq' ω]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  set t := θ.ofLp 0
  set w := ω.ofLp 0
  have h1 : (t - (τ * (1 / 2 : ℝ) / s) * w) ^ 2 =
      t ^ 2 - 2 * (τ * (1 / 2 : ℝ) / s) * t * w + (τ * (1 / 2 : ℝ) / s) ^ 2 * w ^ 2 := by ring
  have h2 : s * (t ^ 2 - 2 * (τ * (1 / 2 : ℝ) / s) * t * w +
      (τ * (1 / 2 : ℝ) / s) ^ 2 * w ^ 2) =
      s * t ^ 2 - 2 * (τ * (1 / 2 : ℝ)) * t * w + (τ * (1 / 2 : ℝ)) ^ 2 / s * w ^ 2 := by
    field_simp [hs]
  rw [h1]
  calc
    -(τ * (1 / 2 : ℝ) / 2) * (t - w) ^ 2 + -t ^ 2 / 2 =
        -(s * t ^ 2 - 2 * (τ * (1 / 2 : ℝ)) * t * w +
            (τ * (1 / 2 : ℝ)) ^ 2 / s * w ^ 2) / 2 -
          (τ * (1 / 2 : ℝ) / (2 * s)) * w ^ 2 := by
      have hs_val : s = (2 + τ) / 2 := by dsimp only [s]; ring
      rw [hs_val]; field_simp [hs']; ring
    _ = -(s / 2) * (t ^ 2 - 2 * (τ * (1 / 2 : ℝ) / s) * t * w +
          (τ * (1 / 2 : ℝ) / s) ^ 2 * w ^ 2) -
        (τ * (1 / 2 : ℝ) / (2 * s)) * w ^ 2 := by
      rw [← h2]; ring

lemma exp_quad_rpow_half_mul_prior {τ : ℝ} (hτ : 0 < τ)
    (ω θ : EuclideanSpace ℝ (Fin 1)) :
    Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ =
      ((τ * (1 / 2 : ℝ) + 1) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(τ * (1 / 2 : ℝ) / (2 * (τ * (1 / 2 : ℝ) + 1))) * ‖ω‖ ^ 2)) *
        multivariateGaussianPDFReal
          ((τ * (1 / 2 : ℝ) / (τ * (1 / 2 : ℝ) + 1)) • ω)
          ((τ * (1 / 2 : ℝ) + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) θ := by
  set s := τ * (1 / 2 : ℝ) + 1
  have hs : 0 < s := by positivity
  set μ_post : EuclideanSpace ℝ (Fin 1) := (τ * (1 / 2 : ℝ) / s) • ω
  set cov_post : Matrix (Fin 1) (Fin 1) ℝ := s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have h_rpow : Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) =
      Real.exp (-(τ * (1 / 2 : ℝ) / 2) * ‖θ - ω‖ ^ 2) := by
    rw [← Real.exp_mul]; congr 1; ring
  have h_pdf : multivariateGaussianPDFReal μ_post cov_post θ =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * s ^ ((1 : ℝ) / 2) *
        Real.exp (-(s / 2) * ‖θ - μ_post‖ ^ 2) := by
    rw [show cov_post = (1 / s) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by simp [cov_post],
      multivariateGaussianPDFReal_finOne_eq μ_post hs θ]
  have h_s_cancel : s ^ (-(1 : ℝ) / 2) * s ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hs]; norm_num
  rw [h_rpow, gaussianLocationPrior_eq_exp',
    show Real.exp (-(τ * (1 / 2 : ℝ) / 2) * ‖θ - ω‖ ^ 2) *
        ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-‖θ‖ ^ 2 / 2)) =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
        (Real.exp (-(τ * (1 / 2 : ℝ) / 2) * ‖θ - ω‖ ^ 2) * Real.exp (-‖θ‖ ^ 2 / 2)) by ring,
    ← Real.exp_add, conjugate_exponent_identity' τ ω θ hs.ne', sub_eq_add_neg, Real.exp_add,
    h_pdf]
  set C : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  set A : ℝ := Real.exp (-(s / 2) * ‖θ - μ_post‖ ^ 2)
  set B : ℝ := Real.exp (-(τ * (1 / 2 : ℝ) / (2 * s) * ‖ω‖ ^ 2))
  have hB : Real.exp (-(τ * (1 / 2 : ℝ) / (2 * s)) * ‖ω‖ ^ 2) = B := by
    dsimp only [B]; congr 1; ring
  rw [hB]
  calc
    C * (A * B) = (s ^ (-(1 : ℝ) / 2) * s ^ ((1 : ℝ) / 2)) * (C * (A * B)) := by
      rw [h_s_cancel, one_mul]
    _ = (s ^ (-(1 : ℝ) / 2) * B) * (C * s ^ ((1 : ℝ) / 2) * A) := by ring

lemma normalizedPerturbedModel_isRegular :
    IsRegularStatisticalModel normalizedPerturbedModel gaussianLocationPrior Set.univ (1 / 2) := by
  have hReg0 := (isRegularStatisticalModel_def ..).mp gaussianLocation_joint_regular_model.1
  rcases hReg0 with ⟨hα, hΘ, hπ_meas, hπ_nn, _, _, _, _⟩
  have h_int_univ : ∀ n ω, Integrable (fun θ ↦ normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) *
      gaussianLocationPrior θ) volume := by
    intro n ω
    have h_meas : Measurable (fun θ ↦ normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) *
        gaussianLocationPrior θ) :=
      ((measurable_normalizedPerturbedModel n ω).pow_const (1 / 2 : ℝ)).mul hπ_meas
    refine (gaussianLocationPrior_integrable.const_mul
        ((normPeakConst n + 1 / 2) ^ (1 / 2 : ℝ))).mono'
      h_meas.aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
    have hnn : 0 ≤ normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) * gaussianLocationPrior θ :=
      mul_nonneg (Real.rpow_nonneg (normalizedPerturbedModel_pos n ω θ).le _)
        (hπ_nn θ (mem_univ θ))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (normalizedPerturbedModel_pos n ω θ).le
        (normalizedPerturbedModel_le n ω θ) (by norm_num))
      (hπ_nn θ (mem_univ θ))
  refine (isRegularStatisticalModel_def ..).mpr
    ⟨hα, hΘ, hπ_meas, hπ_nn, measurable_joint_normalizedPerturbedModel,
      fun n ω θ _ ↦ (normalizedPerturbedModel_pos n ω θ).le,
      fun n ω ↦ (h_int_univ n ω).integrableOn, fun n ω ↦ ?_⟩
  rw [powerPosteriorNormConst_def, Measure.restrict_univ]
  set τ : ℝ := 4 * ((n : ℝ) + 4)
  have hτ : 0 < τ := by positivity
  set s : ℝ := τ * (1 / 2 : ℝ) + 1
  have hs : 0 < s := by positivity
  set cov_post : Matrix (Fin 1) (Fin 1) ℝ := s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hcov : cov_post.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr hs)
  have h_lb_int : Integrable (fun θ ↦ normPeakConst n ^ (1 / 2 : ℝ) *
      (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ)) volume := by
    have h_eq : (fun θ ↦ normPeakConst n ^ (1 / 2 : ℝ) *
        (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ)) =
        fun θ ↦ (normPeakConst n ^ (1 / 2 : ℝ) * (s ^ (-(1 : ℝ) / 2) *
          Real.exp (-(τ * (1 / 2 : ℝ) / (2 * s)) * ‖ω‖ ^ 2))) *
          multivariateGaussianPDFReal ((τ * (1 / 2 : ℝ) / s) • ω) cov_post θ := by
      ext θ; rw [exp_quad_rpow_half_mul_prior hτ ω θ]; ring
    rw [h_eq]
    exact (integrable_multivariateGaussianPDFReal_posDef' _ hcov).const_mul _
  have h_lb_val : 0 < ∫ θ, normPeakConst n ^ (1 / 2 : ℝ) *
      (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) ∂volume := by
    have h_eq : (fun θ ↦ normPeakConst n ^ (1 / 2 : ℝ) *
        (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ)) =
        fun θ ↦ (normPeakConst n ^ (1 / 2 : ℝ) * (s ^ (-(1 : ℝ) / 2) *
          Real.exp (-(τ * (1 / 2 : ℝ) / (2 * s)) * ‖ω‖ ^ 2))) *
          multivariateGaussianPDFReal ((τ * (1 / 2 : ℝ) / s) • ω) cov_post θ := by
      ext θ; rw [exp_quad_rpow_half_mul_prior hτ ω θ]; ring
    rw [h_eq, integral_const_mul, integral_multivariateGaussianPDFReal_posDef' _ hcov, mul_one]
    exact mul_pos (Real.rpow_pos_of_pos (normPeakConst_pos n) _)
      (mul_pos (Real.rpow_pos_of_pos hs _) (Real.exp_pos _))
  have h_mono : ∫ θ, normPeakConst n ^ (1 / 2 : ℝ) *
      (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) ∂volume ≤
      ∫ θ, normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) * gaussianLocationPrior θ ∂volume := by
    refine integral_mono h_lb_int (h_int_univ n ω) fun θ ↦ ?_
    have h_mul : normPeakConst n ^ (1 / 2 : ℝ) *
        (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) =
        (normPeakConst n * Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2)) ^ (1 / 2 : ℝ) *
          gaussianLocationPrior θ := by
      rw [Real.mul_rpow (normPeakConst_pos n).le (Real.exp_pos _).le]; ring
    rw [h_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hπ_nn θ (mem_univ θ))
    refine Real.rpow_le_rpow (mul_nonneg (normPeakConst_pos n).le (Real.exp_pos _).le) ?_
      (by norm_num)
    have hτ_eq : -(τ / 2) * ‖θ - ω‖ ^ 2 = -(2 * ((n : ℝ) + 4)) * ‖θ - ω‖ ^ 2 := by
      dsimp only [τ]; ring
    rw [hτ_eq]
    exact normalizedPerturbedModel_ge_fast_gaussian n ω θ
  exact lt_of_lt_of_le h_lb_val h_mono

lemma normalizedPerturbedModel_scaled_nonneg (n : ℕ)
    (ω h : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
      Set.univ (1 / 2) n 0 h := by
  have hReg := (isRegularStatisticalModel_def ..).mp normalizedPerturbedModel_isRegular
  exact scaledPowerPosteriorDensity_nonneg n 0
    (fun θ _ ↦ (normalizedPerturbedModel_pos n ω θ).le)
    hReg.2.2.2.1 (hReg.2.2.2.2.2.2.2 n ω).le h

lemma normalizedPerturbedModel_unique_mle (n : ℕ)
    (ω θ : EuclideanSpace ℝ (Fin 1)) (hθ : θ ≠ gaussianLocationMLE n ω) :
    normalizedPerturbedModel n ω θ <
      normalizedPerturbedModel n ω (gaussianLocationMLE n ω) := by
  rw [gaussianLocationMLE_def] at hθ ⊢
  have h_at_ω : normalizedPerturbedModel n ω ω = normPeakConst n := by
    by_cases hω : ω ∈ I23
    · have hω_not_E : ω.ofLp 0 ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun hE ↦ by
        have h1 : (2 : ℝ) ≤ ω.ofLp 0 := hω.1
        linarith [hE.2]
      rw [normalizedPerturbedModel_of_I23 hω, indicator_of_notMem hω_not_E, sub_self, norm_zero]
      simp
    · rw [normalizedPerturbedModel_of_not_I23 hω, sub_self, norm_zero]
      simp
  rw [h_at_ω]
  by_cases h_mem : θ ∈ I23
  · rw [normalizedPerturbedModel_of_I23 h_mem]
    by_cases hω : ω.ofLp 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [indicator_of_mem hω]
      have h_dist : (3 / 2 : ℝ) ≤ θ.ofLp 0 - ω.ofLp 0 := by linarith [hω.2, h_mem.1]
      have h_norm_sq : (9 / 4 : ℝ) ≤ ‖θ - ω‖ ^ 2 := by
        rw [finOne_norm_sq']
        have hsub : (θ - ω).ofLp 0 = θ.ofLp 0 - ω.ofLp 0 := rfl
        rw [hsub]; nlinarith
      have hn4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hexp_le : Real.exp (-(2 * ((n : ℝ) + 4)) * ‖θ - ω‖ ^ 2) ≤ Real.exp (-2 : ℝ) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hexp_lt : Real.exp (-2 : ℝ) < 1 / 4 := by
        have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
        have he2 : (4 : ℝ) < Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)]
        linarith
      have h_peak_gt : (7 / 10 : ℝ) < normPeakConst n := by
        have hpi : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
        have hdiv : (49 / 100 : ℝ) < ((n : ℝ) + 4) / (2 * Real.pi) := by
          rw [lt_div_iff₀ (by positivity)]; nlinarith
        have h_peak_sq : normPeakConst n ^ 2 = ((n : ℝ) + 4) / (2 * Real.pi) := by
          rw [normPeakConst, mul_pow, ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (by positivity)]
          norm_num
          rw [div_eq_mul_inv, mul_comm, Real.rpow_neg_one]
        nlinarith [normPeakConst_pos n]
      nlinarith [normPeakConst_pos n]
    · rw [indicator_of_notMem hω, add_zero]
      have h_norm_pos : 0 < ‖θ - ω‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hθ))
      have h_exp_lt : Real.exp (-(2 * ((n : ℝ) + 4)) * ‖θ - ω‖ ^ 2) < 1 := by
        rw [Real.exp_lt_one_iff]
        have hn_pos : (0 : ℝ) < 2 * ((n : ℝ) + 4) := by positivity
        nlinarith
      exact mul_lt_of_lt_one_right (normPeakConst_pos n) h_exp_lt
  · rw [normalizedPerturbedModel_of_not_I23 h_mem]
    have h_norm_pos : 0 < ‖θ - ω‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hθ))
    have h_exp_lt : Real.exp (-(((n : ℝ) + 4) / 2) * ‖θ - ω‖ ^ 2) < 1 := by
      rw [Real.exp_lt_one_iff]
      have hn_pos : (0 : ℝ) < ((n : ℝ) + 4) / 2 := by positivity
      nlinarith
    exact mul_lt_of_lt_one_right (normPeakConst_pos n) h_exp_lt

private lemma scaledGaussianLaw_map_coord (n : ℕ) :
    (scaledGaussianLaw n).map (fun ω : EuclideanSpace ℝ (Fin 1) ↦ ω.ofLp 0) =
      gaussianReal 0 (Real.toNNReal (1 / ((n : ℝ) + 4))) := by
  have hS : ((1 / ((n : ℝ) + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  have hcoord : (fun ω : EuclideanSpace ℝ (Fin 1) ↦ ω.ofLp 0) =
      fun ω ↦ ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), ω⟫ :=
    funext fun ω ↦ by simp [EuclideanSpace.inner_single_left]
  rw [hcoord, scaledGaussianLaw,
    map_inner_multivariateGaussian 0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) hS]
  have hmean : ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))⟫ = 0 :=
    inner_zero_right _
  have hvar : ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      ((1 / ((n : ℝ) + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))⟫ = 1 / ((n : ℝ) + 4) := by
    rw [map_smul, LinearMap.smul_apply, finOne_toEuclideanLin_one', inner_smul_right,
      EuclideanSpace.inner_single_left]
    simp
  rw [hmean, hvar]

private lemma scaledGaussianLaw_integral_norm_sq (n : ℕ) :
    ∫ ω, ‖ω‖ ^ 2 ∂(scaledGaussianLaw n) = 1 / ((n : ℝ) + 4) := by
  have h_eq : (fun ω : EuclideanSpace ℝ (Fin 1) ↦ ‖ω‖ ^ 2) = fun ω ↦ (ω.ofLp 0) ^ 2 :=
    funext finOne_norm_sq'
  rw [h_eq, (integral_map (μ := scaledGaussianLaw n)
    (φ := fun ω : EuclideanSpace ℝ (Fin 1) ↦ ω.ofLp 0) (f := fun x : ℝ ↦ x ^ 2)
    finOneMeasEquiv'.measurable.aemeasurable (by fun_prop)).symm,
    scaledGaussianLaw_map_coord n, integral_sq_gaussianReal,
    Real.coe_toNNReal _ (by positivity), zero_pow (by decide), add_zero]

lemma scaledGaussianLaw_assumptionA0 :
    AssumptionA0 scaledGaussianLaw Set.univ gaussianLocationMLE 0 1 := by
  rw [assumptionA0_def]
  have h_meas_mle : ∀ n, Measurable (gaussianLocationMLE n) := fun n ↦ by
    rw [show gaussianLocationMLE n = id from funext (gaussianLocationMLE_def n)]
    exact measurable_id
  refine ⟨by simp, Matrix.PosSemidef.one, fun n ↦ (h_meas_mle n).aemeasurable, ?_, ?_⟩
  · intro ε hε
    have h_upper : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 4)) / ε ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 4 tendsto_natCast_atTop_atTop)
      simpa using h1.div_const (ε ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    have hint_sq : Integrable (fun ω : EuclideanSpace ℝ (Fin 1) ↦ ‖ω‖ ^ 2)
        (scaledGaussianLaw n) := by
      have h1 := integrable_norm_rpow_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (Matrix.PosSemidef.one.smul (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 4)))
        (by norm_num : (0 : ℝ) ≤ 2)
      simpa [scaledGaussianLaw] using h1
    have h_markov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq (ε ^ 2)
    have h_sub : {ω : EuclideanSpace ℝ (Fin 1) | ε < dist (gaussianLocationMLE n ω) 0} ⊆
        {ω : EuclideanSpace ℝ (Fin 1) | ε ^ 2 ≤ ‖ω‖ ^ 2} := by
      intro ω hω
      rw [mem_ofPred_eq, gaussianLocationMLE_def, dist_zero_right] at hω
      rw [mem_ofPred_eq]
      exact sq_le_sq.mpr (by rw [abs_of_pos hε, abs_of_nonneg (norm_nonneg ω)]; exact hω.le)
    have h_mono := measureReal_mono h_sub (measure_ne_top (scaledGaussianLaw n) _)
    rw [le_div_iff₀ (sq_pos_of_pos hε), mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left h_mono (sq_nonneg ε))
      (h_markov.trans_eq (scaledGaussianLaw_integral_norm_sq n))
  · rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun _ ↦ by simp_rw [gaussianLocationMLE_def]; fun_prop) (by fun_prop)]
    intro g
    have h_map : ∀ n : ℕ,
        (scaledGaussianLaw n).map
          (fun ω : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt (n : ℝ) • (gaussianLocationMLE n ω - 0)) =
        (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).map
          (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt ((n : ℝ) / ((n : ℝ) + 4)) • z) := by
      intro n
      have hS_n : ((1 / ((n : ℝ) + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (by positivity)
      have h1 : (fun ω : EuclideanSpace ℝ (Fin 1) ↦
          Real.sqrt (n : ℝ) • (gaussianLocationMLE n ω - 0)) =
          fun ω ↦ (0 : EuclideanSpace ℝ (Fin 1)) + Real.sqrt (n : ℝ) • ω := by
        ext ω; simp [gaussianLocationMLE_def]
      rw [h1, scaledGaussianLaw, map_add_smul_multivariateGaussian 0 hS_n 0 (Real.sqrt n),
        smul_zero, add_zero, smul_smul, Real.sq_sqrt (Nat.cast_nonneg n), mul_one_div]
      have h2 : (fun z : EuclideanSpace ℝ (Fin 1) ↦
          Real.sqrt ((n : ℝ) / ((n : ℝ) + 4)) • z) =
          fun z ↦ (0 : EuclideanSpace ℝ (Fin 1)) + Real.sqrt ((n : ℝ) / ((n : ℝ) + 4)) • z := by
        ext z; simp
      rw [h2, map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one 0
        (Real.sqrt ((n : ℝ) / ((n : ℝ) + 4))), smul_zero, add_zero, Real.sq_sqrt (by positivity)]
    have h_int_eq : ∀ n : ℕ,
        (∫ ω, g (Real.sqrt (n : ℝ) • (gaussianLocationMLE n ω - 0)) ∂(scaledGaussianLaw n)) =
        ∫ z, g (Real.sqrt ((n : ℝ) / ((n : ℝ) + 4)) • z)
          ∂(multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      intro n
      have h_lhs : (∫ ω, g (Real.sqrt (n : ℝ) • (gaussianLocationMLE n ω - 0))
          ∂(scaledGaussianLaw n)) =
          ∫ x, g x ∂((scaledGaussianLaw n).map
            (fun ω : EuclideanSpace ℝ (Fin 1) ↦
              Real.sqrt (n : ℝ) • (gaussianLocationMLE n ω - 0))) :=
        (integral_map (by simp_rw [gaussianLocationMLE_def]; fun_prop)
          g.continuous.aestronglyMeasurable).symm
      rw [h_lhs, h_map n, integral_map (by fun_prop) g.continuous.aestronglyMeasurable]
    simp_rw [h_int_eq]
    have h_scale_tendsto : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n : ℝ) + 4)))
        atTop (𝓝 1) := by
      have h_div : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 1) := by
        have h_eq : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 4)) =
            fun n : ℕ ↦ 1 - 4 / ((n : ℝ) + 4) := by
          ext n; have hn : (n : ℝ) + 4 ≠ 0 := by positivity
          field_simp [hn]; ring
        rw [h_eq]
        have h1 : Tendsto (fun n : ℕ ↦ (4 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop 4 tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.sub h1
      simpa only [Function.comp_def, Real.sqrt_one] using
        (Real.continuous_sqrt.tendsto 1).comp h_div
    have h_meas_fn : ∀ n : ℕ,
        AEStronglyMeasurable
          (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (Real.sqrt ((n : ℝ) / ((n : ℝ) + 4)) • z))
          (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      intro n
      have hc : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦
          Real.sqrt ((n : ℝ) / ((n : ℝ) + 4)) • z) := by fun_prop
      exact (g.continuous.comp hc).aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖) h_meas_fn
      (integrable_const ‖g‖) (fun _ ↦ ae_of_all _ fun z ↦ g.norm_coe_le_norm _)
      (ae_of_all _ fun z ↦ ?_)
    have h_pt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n : ℝ) + 4)) • z)
        atTop (𝓝 ((1 : ℝ) • z)) :=
      h_scale_tendsto.smul_const z
    rw [one_smul] at h_pt
    exact (g.continuous.tendsto z).comp h_pt

private lemma normalizedPerturbedModel_lanRemainder_eq {n : ℕ} (hn : 1 ≤ n)
    (ω h : EuclideanSpace ℝ (Fin 1))
    (hh : (0 : EuclideanSpace ℝ (Fin 1)) + (Real.sqrt n)⁻¹ • h ∉ I23) :
    lanRemainder (normalizedPerturbedModel n ω) (gaussianLocationMLE n ω) 0
      (1 : Matrix (Fin 1) (Fin 1) ℝ) n h =
      (4 / (n : ℝ)) * ⟪h, Real.sqrt n • ω⟫ - (4 / (2 * (n : ℝ))) * ‖h‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h0_not : (0 : EuclideanSpace ℝ (Fin 1)) ∉ I23 := fun h_mem ↦ by
    have h2 : (2 : ℝ) ≤ (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 := h_mem.1
    norm_num at h2
  rw [lanRemainder_def, normalizedPerturbedModel_of_not_I23 hh,
    normalizedPerturbedModel_of_not_I23 h0_not]
  rw [mul_div_mul_left _ _ (normPeakConst_pos n).ne', ← Real.exp_sub, Real.log_exp]
  simp only [gaussianLocationMLE_def, zero_add, sub_zero, zero_sub, norm_neg,
    finOne_toEuclideanLin_one']
  have hfactor : -(((n : ℝ) + 4) / 2) * ‖(Real.sqrt n)⁻¹ • h - ω‖ ^ 2 -
      -(((n : ℝ) + 4) / 2) * ‖ω‖ ^ 2 =
      -(((n : ℝ) + 4) / 2) * (‖(Real.sqrt n)⁻¹ • h - ω‖ ^ 2 - ‖ω‖ ^ 2) := by ring
  have hnorm_sub : ‖(Real.sqrt n)⁻¹ • h - ω‖ ^ 2 - ‖ω‖ ^ 2 =
      (1 / (n : ℝ)) * ‖h‖ ^ 2 - 2 * (Real.sqrt n)⁻¹ * ⟪h, ω⟫ := by
    rw [finOne_norm_sq' ((Real.sqrt n)⁻¹ • h - ω), finOne_norm_sq' ω, finOne_norm_sq' h]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, star_trivial]
    have hsq_inv : ((Real.sqrt n)⁻¹) ^ 2 = 1 / (n : ℝ) := by
      rw [inv_pow, Real.sq_sqrt hn_pos.le, one_div]
    calc
      ((Real.sqrt n)⁻¹ * h.ofLp 0 - ω.ofLp 0) ^ 2 - (ω.ofLp 0) ^ 2 =
          ((Real.sqrt n)⁻¹) ^ 2 * (h.ofLp 0) ^ 2 -
            2 * (Real.sqrt n)⁻¹ * (h.ofLp 0 * ω.ofLp 0) := by ring
      _ = (1 / (n : ℝ)) * (h.ofLp 0) ^ 2 -
            2 * (Real.sqrt n)⁻¹ * (ω.ofLp 0 * h.ofLp 0) := by rw [hsq_inv]; ring
  rw [hfactor, hnorm_sub, inner_smul_right, real_inner_self_eq_norm_sq]
  have hsqrt_inv : (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) / (n : ℝ) := by
    rw [inv_eq_one_div, div_eq_div_iff hsqrt_pos.ne' hn_pos.ne', one_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [hsqrt_inv]
  field_simp [hn_pos.ne']
  ring

lemma normalizedPerturbedModel_assumptionA2 :
    AssumptionA2 scaledGaussianLaw normalizedPerturbedModel gaussianLocationMLE 0 1 := by
  rw [assumptionA2_def]
  refine ⟨Matrix.PosDef.one, ?_, ?_⟩
  · intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
    let R₀ : ℝ := max R 1
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have h_tend : Tendsto (fun n : ℕ ↦ R₀ / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_sqrt_natCast_atTop
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      h_tend.eventually (eventually_lt_nhds (zero_lt_one' ℝ))] with n hn hR_lt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have h_empty : {ω : EuclideanSpace ℝ (Fin 1) | ¬ (0 < normalizedPerturbedModel n ω 0 ∧
        (∀ h ∈ K, 0 < normalizedPerturbedModel n ω (0 + (Real.sqrt n)⁻¹ • h)) ∧
        BddAbove ((fun h ↦ |lanRemainder (normalizedPerturbedModel n ω)
          (gaussianLocationMLE n ω) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) n h|) '' K))} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      refine ⟨normalizedPerturbedModel_pos n ω 0,
        fun h _ ↦ normalizedPerturbedModel_pos n ω _, ?_⟩
      refine ⟨(4 * R₀ / (n : ℝ)) * ‖Real.sqrt n • ω‖ + 4 * R₀ ^ 2 / (2 * (n : ℝ)), ?_⟩
      rintro _ ⟨h, hh, rfl⟩
      dsimp only
      have hh_norm : ‖h‖ ≤ R₀ := by
        have h1 := hR hh; rw [Metric.mem_closedBall, dist_zero_right] at h1
        exact le_trans h1 (le_max_left R 1)
      have h_not_I23 : (0 : EuclideanSpace ℝ (Fin 1)) + (Real.sqrt n)⁻¹ • h ∉ I23 := by
        intro h_mem
        have h_norm : ‖(0 : EuclideanSpace ℝ (Fin 1)) + (Real.sqrt n)⁻¹ • h‖ < 1 := by
          rw [zero_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
            inv_mul_eq_div]
          exact lt_of_le_of_lt (div_le_div_of_nonneg_right hh_norm hsqrt_pos.le) hR_lt
        have h_abs : |((0 + (Real.sqrt n)⁻¹ • h : EuclideanSpace ℝ (Fin 1)).ofLp 0)| < 1 := by
          rwa [← finOne_norm_eq_abs']
        linarith [h_mem.1, (abs_lt.mp h_abs).2]
      rw [normalizedPerturbedModel_lanRemainder_eq hn ω h h_not_I23]
      calc
        |(4 / (n : ℝ)) * ⟪h, Real.sqrt n • ω⟫ - (4 / (2 * (n : ℝ))) * ‖h‖ ^ 2| ≤
            (4 / (n : ℝ)) * |⟪h, Real.sqrt n • ω⟫| + (4 / (2 * (n : ℝ))) * ‖h‖ ^ 2 := by
          refine (abs_sub _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / (n : ℝ)),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / (2 * (n : ℝ))),
            abs_of_nonneg (sq_nonneg ‖h‖)]
        _ ≤ (4 / (n : ℝ)) * (R₀ * ‖Real.sqrt n • ω‖) + (4 / (2 * (n : ℝ))) * R₀ ^ 2 := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left
              (le_trans (abs_real_inner_le_norm h _)
                (mul_le_mul_of_nonneg_right hh_norm (norm_nonneg _)))
              (by positivity))
            (mul_le_mul_of_nonneg_left
              (sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hR₀_pos]; exact hh_norm))
              (by positivity))
        _ = (4 * R₀ / (n : ℝ)) * ‖Real.sqrt n • ω‖ + 4 * R₀ ^ 2 / (2 * (n : ℝ)) := by ring
    rw [h_empty, measureReal_empty]
  · intro K hK ε hε
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
    let R₀ : ℝ := max R 1
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have h_tend : Tendsto (fun n : ℕ ↦ R₀ / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_sqrt_natCast_atTop
    have h_quad_tendsto : Tendsto (fun n : ℕ ↦ 4 * R₀ ^ 2 / (2 * (n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (4 * R₀ ^ 2 / 2)) atTop (𝓝 0) := by
        have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
          (4 * R₀ ^ 2 / 2)
        rwa [zero_mul] at h0
      exact h1.congr fun n ↦ by ring
    have h_upper : Tendsto (fun n : ℕ ↦ (8 * R₀ / (ε * (n : ℝ))) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (8 * R₀ / ε)) atTop (𝓝 0) := by
        have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (8 * R₀ / ε)
        rwa [zero_mul] at h0
      have h2 := h1.pow 2; rw [zero_pow (by decide)] at h2
      exact h2.congr fun n ↦ by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1,
      h_tend.eventually (eventually_lt_nhds (zero_lt_one' ℝ)),
      h_quad_tendsto.eventually (eventually_lt_nhds (half_pos hε))] with n hn hR_lt h_quad_lt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have h_sub : {ω : EuclideanSpace ℝ (Fin 1) |
        ε < sSup ((fun h ↦ |lanRemainder (normalizedPerturbedModel n ω)
          (gaussianLocationMLE n ω) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) n h|) '' K)} ⊆
        {ω : EuclideanSpace ℝ (Fin 1) | (ε * (n : ℝ) / (8 * R₀)) ^ 2 ≤ ‖Real.sqrt n • ω‖ ^ 2} := by
      intro ω hω
      rw [mem_ofPred_eq] at hω ⊢
      have h_ne : ((fun h ↦ |lanRemainder (normalizedPerturbedModel n ω)
          (gaussianLocationMLE n ω) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) n h|) '' K).Nonempty := by
        by_contra h_empty; rw [not_nonempty_iff_eq_empty] at h_empty
        rw [h_empty, Real.sSup_empty] at hω; linarith
      have h_sup_le : sSup ((fun h ↦ |lanRemainder (normalizedPerturbedModel n ω)
          (gaussianLocationMLE n ω) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) n h|) '' K) ≤
          (4 * R₀ / (n : ℝ)) * ‖Real.sqrt n • ω‖ + 4 * R₀ ^ 2 / (2 * (n : ℝ)) := by
        refine csSup_le h_ne ?_
        rintro _ ⟨h, hh, rfl⟩
        dsimp only
        have hh_norm : ‖h‖ ≤ R₀ := by
          have h1 := hR hh; rw [Metric.mem_closedBall, dist_zero_right] at h1
          exact le_trans h1 (le_max_left R 1)
        have h_not_I23 : (0 : EuclideanSpace ℝ (Fin 1)) + (Real.sqrt n)⁻¹ • h ∉ I23 := by
          intro h_mem
          have h_norm : ‖(0 : EuclideanSpace ℝ (Fin 1)) + (Real.sqrt n)⁻¹ • h‖ < 1 := by
            rw [zero_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
              inv_mul_eq_div]
            exact lt_of_le_of_lt (div_le_div_of_nonneg_right hh_norm hsqrt_pos.le) hR_lt
          have h_abs : |((0 + (Real.sqrt n)⁻¹ • h : EuclideanSpace ℝ (Fin 1)).ofLp 0)| < 1 := by
            rwa [← finOne_norm_eq_abs']
          linarith [h_mem.1, (abs_lt.mp h_abs).2]
        rw [normalizedPerturbedModel_lanRemainder_eq hn ω h h_not_I23]
        calc
          |(4 / (n : ℝ)) * ⟪h, Real.sqrt n • ω⟫ - (4 / (2 * (n : ℝ))) * ‖h‖ ^ 2| ≤
              (4 / (n : ℝ)) * |⟪h, Real.sqrt n • ω⟫| + (4 / (2 * (n : ℝ))) * ‖h‖ ^ 2 := by
            refine (abs_sub _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / (n : ℝ)),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / (2 * (n : ℝ))),
              abs_of_nonneg (sq_nonneg ‖h‖)]
          _ ≤ (4 / (n : ℝ)) * (R₀ * ‖Real.sqrt n • ω‖) + (4 / (2 * (n : ℝ))) * R₀ ^ 2 := by
            refine add_le_add
              (mul_le_mul_of_nonneg_left
                (le_trans (abs_real_inner_le_norm h _)
                  (mul_le_mul_of_nonneg_right hh_norm (norm_nonneg _)))
                (by positivity))
              (mul_le_mul_of_nonneg_left
                (sq_le_sq.mpr (by
                  rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hR₀_pos]; exact hh_norm))
                (by positivity))
          _ = (4 * R₀ / (n : ℝ)) * ‖Real.sqrt n • ω‖ + 4 * R₀ ^ 2 / (2 * (n : ℝ)) := by ring
      have h_gt : ε / 2 < (4 * R₀ / (n : ℝ)) * ‖Real.sqrt n • ω‖ := by linarith
      have h_norm_gt : ε * (n : ℝ) / (8 * R₀) ≤ ‖Real.sqrt n • ω‖ := by
        have h1 : (ε / 2) / (4 * R₀ / (n : ℝ)) < ‖Real.sqrt n • ω‖ :=
          (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * R₀ / (n : ℝ))).mpr (by rwa [mul_comm])
        have h2 : ε * (n : ℝ) / (8 * R₀) = (ε / 2) / (4 * R₀ / (n : ℝ)) := by
          field_simp [hn_pos.ne', hR₀_pos.ne']; ring
        linarith
      exact sq_le_sq.mpr (by
        rw [abs_of_pos (by positivity), abs_of_nonneg (norm_nonneg _)]; exact h_norm_gt)
    have hint_sq : Integrable (fun ω : EuclideanSpace ℝ (Fin 1) ↦ ‖Real.sqrt n • ω‖ ^ 2)
        (scaledGaussianLaw n) := by
      have h1 := integrable_norm_rpow_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (Matrix.PosSemidef.one.smul (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 4)))
        (by norm_num : (0 : ℝ) ≤ 2)
      have h2 : (fun ω : EuclideanSpace ℝ (Fin 1) ↦ ‖Real.sqrt n • ω‖ ^ 2) =
          fun ω ↦ (n : ℝ) * ‖ω‖ ^ 2 := by
        ext ω; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hn_pos.le]
      rw [h2]; simpa [scaledGaussianLaw] using h1.const_mul (n : ℝ)
    have h_int_eq : ∫ ω, ‖Real.sqrt n • ω‖ ^ 2 ∂(scaledGaussianLaw n) =
        (n : ℝ) / ((n : ℝ) + 4) := by
      have h2 : (fun ω : EuclideanSpace ℝ (Fin 1) ↦ ‖Real.sqrt n • ω‖ ^ 2) =
          fun ω ↦ (n : ℝ) * ‖ω‖ ^ 2 := by
        ext ω; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hn_pos.le]
      rw [h2, integral_const_mul, scaledGaussianLaw_integral_norm_sq n, mul_one_div]
    have h_markov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq ((ε * (n : ℝ) / (8 * R₀)) ^ 2)
    have h_mono := measureReal_mono h_sub (measure_ne_top (scaledGaussianLaw n) _)
    have h_pos_c : 0 < (ε * (n : ℝ) / (8 * R₀)) ^ 2 := by positivity
    have h_le1 : (scaledGaussianLaw n).real
        {ω | (ε * (n : ℝ) / (8 * R₀)) ^ 2 ≤ ‖Real.sqrt n • ω‖ ^ 2} ≤
        ((n : ℝ) / ((n : ℝ) + 4)) / ((ε * (n : ℝ) / (8 * R₀)) ^ 2) := by
      rw [le_div_iff₀ h_pos_c, mul_comm]; exact h_markov.trans_eq h_int_eq
    have h_le2 : ((n : ℝ) / ((n : ℝ) + 4)) / ((ε * (n : ℝ) / (8 * R₀)) ^ 2) ≤
        (8 * R₀ / (ε * (n : ℝ))) ^ 2 := by
      have h_frac : (n : ℝ) / ((n : ℝ) + 4) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have h_inv : (((ε * (n : ℝ) / (8 * R₀)) ^ 2))⁻¹ = (8 * R₀ / (ε * (n : ℝ))) ^ 2 := by
        rw [← inv_pow, inv_div]
      rw [div_eq_mul_inv, h_inv]
      exact mul_le_of_le_one_left (sq_nonneg _) h_frac
    exact h_mono.trans (h_le1.trans h_le2)

private lemma fourth_pow_add_le' (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  nlinarith [sq_nonneg ((a + b) ^ 2 - 2 * (a ^ 2 + b ^ 2))]

lemma gaussianReal_fourth_moment_le' (m : ℝ) (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂gaussianReal m v ≤ 8 * (3 * (v : ℝ) ^ 2 + m ^ 4) := by
  have h4pow : ∀ t : ℝ, |t| ^ 4 = t ^ 4 := fun t ↦ by
    calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
      _ = (t ^ 2) ^ 2 := by rw [sq_abs]
      _ = t ^ 4 := by ring
  have hint4 : Integrable (fun x : ℝ ↦ (x - m) ^ 4) (gaussianReal m v) := by
    have hmem : MemLp id ((4 : ℕ) : ℝ≥0∞) (gaussianReal m v) :=
      memLp_id_gaussianReal' 4 (ENNReal.natCast_ne_top 4)
    exact ((hmem.sub (memLp_const m)).integrable_norm_pow (by decide : 4 ≠ 0)).congr
      (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, h4pow])
  have hint_lhs : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal m v) := by
    have hmem : MemLp id ((4 : ℕ) : ℝ≥0∞) (gaussianReal m v) :=
      memLp_id_gaussianReal' 4 (ENNReal.natCast_ne_top 4)
    exact (hmem.integrable_norm_pow (by decide : 4 ≠ 0)).congr
      (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, h4pow])
  calc
    ∫ x, x ^ 4 ∂gaussianReal m v ≤ ∫ x, 8 * ((x - m) ^ 4 + m ^ 4) ∂gaussianReal m v := by
      refine integral_mono hint_lhs ((hint4.add (integrable_const (m ^ 4))).const_mul 8) fun x ↦ ?_
      have h_split : x = (x - m) + m := by ring
      calc x ^ 4 = ((x - m) + m) ^ 4 := by rw [← h_split]
        _ ≤ 8 * ((x - m) ^ 4 + m ^ 4) := fourth_pow_add_le' (x - m) m
    _ = 8 * (∫ x, (x - m) ^ 4 ∂gaussianReal m v + ∫ _, m ^ 4 ∂gaussianReal m v) := by
      rw [integral_const_mul, integral_add hint4 (integrable_const _)]
    _ = 8 * (3 * (v : ℝ) ^ 2 + m ^ 4) := by
      rw [integral_sub_pow_four_gaussianReal, integral_const]; simp

private lemma measurable_powerPosteriorNormConst_of_reg {ι : Type*} [Fintype ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ}
    {π : EuclideanSpace ℝ ι → ℝ} {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ}
    (hReg : IsRegularStatisticalModel f π Θ α) (n : ℕ) :
    Measurable (fun ω ↦ powerPosteriorNormConst (f n ω) π Θ α) := by
  obtain ⟨_, _, hπ_meas, _, hf_meas, _, _, _⟩ := (isRegularStatisticalModel_def ..).mp hReg
  simpa only [powerPosteriorNormConst_def, Function.uncurry_apply_pair, Pi.mul_apply,
    Function.comp_apply] using (StronglyMeasurable.integral_prod_right' (ν := volume.restrict Θ)
      (((hf_meas n).pow_const α).mul (hπ_meas.comp measurable_snd)).stronglyMeasurable).measurable

private lemma measurable_uncurry_scaled_of_reg {ι : Type*} [Fintype ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {f : (n : ℕ) → Ω n → EuclideanSpace ℝ ι → ℝ}
    {π : EuclideanSpace ℝ ι → ℝ} {Θ : Set (EuclideanSpace ℝ ι)} {α : ℝ}
    (hReg : IsRegularStatisticalModel f π Θ α) (n : ℕ)
    (θStar : EuclideanSpace ℝ ι) :
    Measurable (Function.uncurry fun ω h ↦
      scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h) := by
  have hZ_meas := measurable_powerPosteriorNormConst_of_reg hReg n
  obtain ⟨_, hΘ, hπ_meas, _, hf_meas, _, _, _⟩ := (isRegularStatisticalModel_def ..).mp hReg
  let g_quot : Ω n × EuclideanSpace ℝ ι → ℝ :=
    fun p ↦ f n p.1 p.2 ^ α * π p.2 / powerPosteriorNormConst (f n p.1) π Θ α
  have h_quot : Measurable g_quot :=
    (((hf_meas n).pow_const α).mul (hπ_meas.comp measurable_snd)).div (hZ_meas.comp measurable_fst)
  have h_eq : Function.uncurry (fun ω h ↦
      scaledPowerPosteriorDensity (f n ω) π Θ α n θStar h) =
      fun p : Ω n × EuclideanSpace ℝ ι ↦ (n : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) *
        (Set.univ ×ˢ Θ).indicator g_quot (p.1, θStar + (Real.sqrt n)⁻¹ • p.2) := by
    ext ⟨ω, h⟩; by_cases hh : θStar + (Real.sqrt n)⁻¹ • h ∈ Θ <;>
      simp [scaledPowerPosteriorDensity_def, powerPosteriorDensity_apply_of_mem,
        powerPosteriorDensity_apply_of_notMem, g_quot, hh]
  rw [h_eq]
  exact measurable_const.mul ((h_quot.indicator (MeasurableSet.univ.prod hΘ)).comp (by fun_prop))

lemma measurable_joint_scaled_normalizedPerturbedModel (n : ℕ) :
    Measurable (Function.uncurry fun ω h ↦
      scaledPowerPosteriorDensity (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) n 0 h) :=
  measurable_uncurry_scaled_of_reg normalizedPerturbedModel_isRegular n 0

lemma normalizedPerturbedModel_normConst_ge_zMin {n : ℕ}
    {ω : EuclideanSpace ℝ (Fin 1)} (hω : ω.ofLp 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    zMinConst ≤ powerPosteriorNormConst (normalizedPerturbedModel n ω) gaussianLocationPrior
      Set.univ (1 / 2) := by
  have hReg := (isRegularStatisticalModel_def ..).mp normalizedPerturbedModel_isRegular
  have hint_univ : Integrable (fun θ ↦ normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) *
      gaussianLocationPrior θ) volume := by
    rw [← integrableOn_univ]; exact hReg.2.2.2.2.2.2.1 n ω
  have h_I23_ge : zMinConst ≤ ∫ θ in I23,
      normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) * gaussianLocationPrior θ ∂volume := by
    have h_const_int : IntegrableOn
        (fun θ ↦ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) I23 volume :=
      (gaussianLocationPrior_integrable.const_mul _).integrableOn
    have h_le : ∀ θ ∈ I23, (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ ≤
        normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) * gaussianLocationPrior θ := by
      intro θ hθ
      refine mul_le_mul_of_nonneg_right ?_ (hReg.2.2.2.1 θ (mem_univ θ))
      refine Real.rpow_le_rpow (by norm_num) ?_ (by norm_num)
      rw [normalizedPerturbedModel_of_I23 hθ, indicator_of_mem hω]
      linarith [mul_nonneg (normPeakConst_pos n).le (Real.exp_pos
        (-(2 * ((n : ℝ) + 4)) * ‖θ - ω‖ ^ 2)).le]
    calc
      zMinConst = ∫ θ in I23, (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ ∂volume := by
        rw [zMinConst, integral_const_mul]
      _ ≤ ∫ θ in I23, normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) *
          gaussianLocationPrior θ ∂volume :=
        setIntegral_mono_on h_const_int hint_univ.integrableOn measurableSet_I23 h_le
  calc
    zMinConst ≤ ∫ θ in I23,
        normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) * gaussianLocationPrior θ ∂volume := h_I23_ge
    _ ≤ ∫ θ, normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) * gaussianLocationPrior θ ∂volume :=
      setIntegral_le_integral hint_univ (ae_of_all _ fun θ ↦
        mul_nonneg (Real.rpow_nonneg (normalizedPerturbedModel_pos n ω θ).le _)
          (hReg.2.2.2.1 θ (mem_univ θ)))
    _ = powerPosteriorNormConst (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) := by
      rw [powerPosteriorNormConst_def, Measure.restrict_univ]

lemma normalizedPerturbedModel_normConst_ge_of_not_E (n : ℕ)
    (ω : EuclideanSpace ℝ (Fin 1)) :
    normPeakConst n ^ (1 / 2 : ℝ) * (2 * ((n : ℝ) + 4) + 1) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ‖ω‖ ^ 2) ≤
      powerPosteriorNormConst (normalizedPerturbedModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) := by
  have hReg := (isRegularStatisticalModel_def ..).mp normalizedPerturbedModel_isRegular
  have hint_univ : Integrable (fun θ ↦ normalizedPerturbedModel n ω θ ^ (1 / 2 : ℝ) *
      gaussianLocationPrior θ) volume := by
    rw [← integrableOn_univ]; exact hReg.2.2.2.2.2.2.1 n ω
  set τ : ℝ := 4 * ((n : ℝ) + 4)
  have hτ : 0 < τ := by positivity
  set s : ℝ := τ * (1 / 2 : ℝ) + 1
  have hs : 0 < s := by positivity
  have hs_eq : s = 2 * ((n : ℝ) + 4) + 1 := by dsimp only [s, τ]; ring
  set cov_post : Matrix (Fin 1) (Fin 1) ℝ := s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hcov : cov_post.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr hs)
  have h_lb_int : Integrable (fun θ ↦ normPeakConst n ^ (1 / 2 : ℝ) *
      (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ)) volume := by
    have h_eq : (fun θ ↦ normPeakConst n ^ (1 / 2 : ℝ) *
        (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ)) =
        fun θ ↦ (normPeakConst n ^ (1 / 2 : ℝ) * (s ^ (-(1 : ℝ) / 2) *
          Real.exp (-(τ * (1 / 2 : ℝ) / (2 * s)) * ‖ω‖ ^ 2))) *
          multivariateGaussianPDFReal ((τ * (1 / 2 : ℝ) / s) • ω) cov_post θ := by
      ext θ; rw [exp_quad_rpow_half_mul_prior hτ ω θ]; ring
    rw [h_eq]
    exact (integrable_multivariateGaussianPDFReal_posDef' _ hcov).const_mul _
  have h_eval : ∫ θ, normPeakConst n ^ (1 / 2 : ℝ) *
      (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) ∂volume =
      normPeakConst n ^ (1 / 2 : ℝ) * (s ^ (-(1 : ℝ) / 2) *
        Real.exp (-(τ * (1 / 2 : ℝ) / (2 * s)) * ‖ω‖ ^ 2)) := by
    have h_eq : (fun θ ↦ normPeakConst n ^ (1 / 2 : ℝ) *
        (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ)) =
        fun θ ↦ (normPeakConst n ^ (1 / 2 : ℝ) * (s ^ (-(1 : ℝ) / 2) *
          Real.exp (-(τ * (1 / 2 : ℝ) / (2 * s)) * ‖ω‖ ^ 2))) *
          multivariateGaussianPDFReal ((τ * (1 / 2 : ℝ) / s) • ω) cov_post θ := by
      ext θ; rw [exp_quad_rpow_half_mul_prior hτ ω θ]; ring
    rw [h_eq, integral_const_mul, integral_multivariateGaussianPDFReal_posDef' _ hcov, mul_one]
  have h_exp_ge : Real.exp (-(1 / 2 : ℝ) * ‖ω‖ ^ 2) ≤
      Real.exp (-(τ * (1 / 2 : ℝ) / (2 * s)) * ‖ω‖ ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hcoeff : τ * (1 / 2 : ℝ) / (2 * s) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      dsimp only [s]; nlinarith [hτ]
    nlinarith [sq_nonneg ‖ω‖]
  have h_mono := integral_mono h_lb_int hint_univ fun θ ↦ by
    have h_mul : normPeakConst n ^ (1 / 2 : ℝ) *
        (Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2) ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) =
        (normPeakConst n * Real.exp (-(τ / 2) * ‖θ - ω‖ ^ 2)) ^ (1 / 2 : ℝ) *
          gaussianLocationPrior θ := by
      rw [Real.mul_rpow (normPeakConst_pos n).le (Real.exp_pos _).le]; ring
    rw [h_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hReg.2.2.2.1 θ (mem_univ θ))
    refine Real.rpow_le_rpow (mul_nonneg (normPeakConst_pos n).le (Real.exp_pos _).le) ?_
      (by norm_num)
    rw [show -(τ / 2) * ‖θ - ω‖ ^ 2 = -(2 * ((n : ℝ) + 4)) * ‖θ - ω‖ ^ 2 by dsimp only [τ]; ring]
    exact normalizedPerturbedModel_ge_fast_gaussian n ω θ
  rw [powerPosteriorNormConst_def, Measure.restrict_univ]
  rw [h_eval] at h_mono
  have h_le : normPeakConst n ^ (1 / 2 : ℝ) * s ^ (-(1 : ℝ) / 2) *
      Real.exp (-(1 / 2 : ℝ) * ‖ω‖ ^ 2) ≤
      normPeakConst n ^ (1 / 2 : ℝ) * (s ^ (-(1 : ℝ) / 2) *
        Real.exp (-(τ * (1 / 2 : ℝ) / (2 * s)) * ‖ω‖ ^ 2)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h_exp_ge (Real.rpow_nonneg hs.le _))
      (Real.rpow_nonneg (normPeakConst_pos n).le _)
  rw [hs_eq] at h_le h_mono
  linarith

end PointwiseA3Model

end Papers.arxiv_2310_07900
