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

public import Papers.arxiv_2310_07900.TechnicalLemmas
public import Papers.arxiv_2310_07900.LikelihoodRatioLAN

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Intended-Domain Non-Vacuity Witness and Errata Counterexamples

Formalizes a concrete conjugate Gaussian location model on $\mathbb{R}^1$ jointly satisfying
model regularity and Assumptions `(A0)`–`(A3)`, together with compiling counterexamples on
canonical carriers for the Eq. (6), Lemma 1, and Lemma 2 discrepancies documented in
`README.md#formalization-notes` (with the `(A3)` counterexample in
`AssumptionA3Counterexample.lean`).

## Main declarations

* `Papers.arxiv_2310_07900.gaussianLocationModel`,
  `Papers.arxiv_2310_07900.gaussianLocationPrior`,
  `Papers.arxiv_2310_07900.gaussianLocationLaw`,
  `Papers.arxiv_2310_07900.gaussianLocationMLE`: the 1-dimensional Gaussian location model
  $f_n(\omega, \theta) = \exp(-\frac{n+1}{2}\|\theta - \omega\|^2)$, standard normal prior
  $\pi$, data law $P_{0,n} = \mathcal{N}(0, (n+1)^{-1} I_1)$, and MLE
  $\hat{\theta}^{ML}_n(\omega) = \omega$.
* `Papers.arxiv_2310_07900.gaussianLocationNormConst_eq`,
  `Papers.arxiv_2310_07900.gaussianLocation_powerPosteriorDensity_eq`,
  `Papers.arxiv_2310_07900.gaussianLocation_bayesEstimator_eq`: exact closed-form conjugate
  $\alpha$-posterior density and Bayes estimator
  $\hat{\theta}^B = \frac{(n+1)\alpha}{(n+1)\alpha + 1}\,\omega$.
* `Papers.arxiv_2310_07900.gaussianLocation_joint_regular_model`,
  `Papers.arxiv_2310_07900.exists_joint_regular_model_witness`: joint verification of
  `IsRegularStatisticalModel` and `AssumptionA0`–`AssumptionA3` with $p = 1$,
  $\Theta = \mathbb{R}^1$, $\theta^* = 0$, $V_{\theta^*} = \tilde{V}_{\theta^*} = 1$,
  $\alpha = 1/2$, and $k_0 = 2$.
* `Papers.arxiv_2310_07900.erratum_eq5_scaled_gaussian_integral_ne_one`: counterexample
  showing the extra $n^{-p/2}$ factor in Eq. (6) (line 149) gives total
  integral $2^{-1/2} \ne 1$, contradicting Remark 1.
* `Papers.arxiv_2310_07900.erratum_lemma1_without_mass_mismatch_false`: counterexample
  showing Lemma 1 (line 466) fails without the relative mass-mismatch term
  when $\int_K \varphi \ne \int_K \psi$.
* `Papers.arxiv_2310_07900.erratum_lemma2_nonuniform_moment_counterexample`: counterexample
  showing Lemma 2 (line 555) fails when uniform moment boundedness in $n$ is omitted.

## Source correspondence

From `conference_101719.tex` (`arXiv:2310.07900v2`):

* Section II-B (lines 91–110) and Section II-D (lines 183–196):
  `gaussianLocation_bayesEstimator_eq`, `gaussianLocation_joint_regular_model`,
  `exists_joint_regular_model_witness`.
* Section II-C, Eq. (6) (line 149) and Remark 1 (line 165):
  `erratum_eq5_scaled_gaussian_integral_ne_one`.
* Section V, Lemma 1 (line 466) and unnumbered display in proof
  (line 526):
  `erratum_lemma1_without_mass_mismatch_false`.
* Section V, Lemma 2 (line 555) and Eq. (32) (line 631):
  `erratum_lemma2_nonuniform_moment_counterexample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2310_07900

/-! ### 1. 1-Dimensional Euclidean Helpers -/

section FinOneHelpers

private noncomputable def finOneMeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma finOneMeasEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    finOneMeasEquiv x = x.ofLp 0 := rfl

private lemma measurePreserving_finOneMeasEquiv :
    MeasurePreserving finOneMeasEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private lemma finOne_norm_sq (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]

private lemma finOne_norm_eq_abs (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |x.ofLp 0| := by
  have h : ‖x‖ ^ 2 = |x.ofLp 0| ^ 2 := by rw [finOne_norm_sq, sq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x.ofLp 0)]

private lemma finOne_inner_eq (x y : EuclideanSpace ℝ (Fin 1)) :
    ⟪x, y⟫ = x.ofLp 0 * y.ofLp 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma finOne_single_zero_inner (x : EuclideanSpace ℝ (Fin 1)) :
    ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), x⟫ = x.ofLp 0 := by
  simp [EuclideanSpace.inner_single_left]

private lemma finOne_toEuclideanLin_one (x : EuclideanSpace ℝ (Fin 1)) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x = x := by
  ext i
  fin_cases i
  simp [Matrix.toEuclideanLin]

private lemma finOne_det_smul_one (c : ℝ) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = c := by
  simp

private lemma finOne_inv_smul_one {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, mul_one]

private lemma finOne_smul_one_posSemidef {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul hc

private lemma finOne_smul_one_posDef {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hc

end FinOneHelpers

/-! ### 2. Conjugate Gaussian Location Model and Closed-Form Bayes Estimator -/

section ConjugateGaussianModel

/-- The 1-dimensional Gaussian location model likelihood
$f_n(\omega, \theta) = \exp(-\frac{n+1}{2}\|\theta - \omega\|^2)$. -/
@[nolint defsWithUnderscore]
noncomputable def gaussianLocationModel (n : ℕ)
    (ω θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (-((n : ℝ) + 1) / 2 * ‖θ - ω‖ ^ 2)

/-- Unfolding equation for `gaussianLocationModel`. -/
lemma gaussianLocationModel_def (n : ℕ) (ω θ : EuclideanSpace ℝ (Fin 1)) :
    gaussianLocationModel n ω θ = Real.exp (-((n : ℝ) + 1) / 2 * ‖θ - ω‖ ^ 2) := by
  unfold gaussianLocationModel; rfl

/-- Standard normal prior density $\pi = \phi(\cdot \mid 0, I_1)$ on $\mathbb{R}^1$. -/
@[nolint defsWithUnderscore]
noncomputable def gaussianLocationPrior (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  multivariateGaussianPDFReal 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) θ

/-- Unfolding equation for `gaussianLocationPrior`. -/
lemma gaussianLocationPrior_def (θ : EuclideanSpace ℝ (Fin 1)) :
    gaussianLocationPrior θ =
      multivariateGaussianPDFReal 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) θ := by
  unfold gaussianLocationPrior; rfl

/-- Data-generating law $P_{0,n} = \mathcal{N}(0, (n+1)^{-1} I_1)$ on $\mathbb{R}^1$. -/
@[nolint defsWithUnderscore]
noncomputable def gaussianLocationLaw (n : ℕ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  multivariateGaussian 0 ((1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))

/-- Unfolding equation for `gaussianLocationLaw`. -/
lemma gaussianLocationLaw_def (n : ℕ) :
    gaussianLocationLaw n =
      multivariateGaussian 0 ((1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  unfold gaussianLocationLaw; rfl

instance instIsProbabilityMeasureGaussianLocationLaw (n : ℕ) :
    IsProbabilityMeasure (gaussianLocationLaw n) := by
  unfold gaussianLocationLaw
  infer_instance

/-- Maximum likelihood estimator $\hat{\theta}^{ML}_n(\omega) = \omega$. -/
@[nolint defsWithUnderscore]
def gaussianLocationMLE (_ : ℕ) (ω : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  ω

/-- Unfolding equation for `gaussianLocationMLE`. -/
lemma gaussianLocationMLE_def (n : ℕ) (ω : EuclideanSpace ℝ (Fin 1)) :
    gaussianLocationMLE n ω = ω := by
  unfold gaussianLocationMLE; rfl

private lemma gaussianLocationPrior_eq_exp (θ : EuclideanSpace ℝ (Fin 1)) :
    gaussianLocationPrior θ =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-‖θ‖ ^ 2 / 2) := by
  rw [gaussianLocationPrior_def, multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, Nat.cast_one, Matrix.det_one, Real.one_rpow, mul_one,
    inv_one, sub_zero, finOne_toEuclideanLin_one, real_inner_self_eq_norm_sq]

private lemma conjugate_exponent_identity (τ α : ℝ) (hτ : 0 < τ) (hα : 0 < α)
    (ω θ : EuclideanSpace ℝ (Fin 1)) :
    -(τ * α / 2) * ‖θ - ω‖ ^ 2 + (-‖θ‖ ^ 2 / 2) =
      -((τ * α + 1) / 2) * ‖θ - ((τ * α) / (τ * α + 1)) • ω‖ ^ 2 -
        (τ * α / (2 * (τ * α + 1))) * ‖ω‖ ^ 2 := by
  set s := τ * α + 1
  have hs : s ≠ 0 := by positivity
  rw [finOne_norm_sq (θ - ω), finOne_norm_sq θ,
    finOne_norm_sq (θ - ((τ * α) / s) • ω), finOne_norm_sq ω]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  set t := θ.ofLp 0
  set w := ω.ofLp 0
  have h1 : (t - ((τ * α) / s) * w) ^ 2 =
      t ^ 2 - 2 * ((τ * α) / s) * t * w + ((τ * α) / s) ^ 2 * w ^ 2 := by ring
  rw [h1]
  have h2 : s * (t ^ 2 - 2 * ((τ * α) / s) * t * w + ((τ * α) / s) ^ 2 * w ^ 2) =
      s * t ^ 2 - 2 * (τ * α) * t * w + ((τ * α) ^ 2 / s) * w ^ 2 := by
    field_simp [hs]
  calc
    -(τ * α / 2) * (t - w) ^ 2 + -t ^ 2 / 2 =
        -(s * t ^ 2 - 2 * (τ * α) * t * w + ((τ * α) ^ 2 / s) * w ^ 2) / 2 -
          (τ * α / (2 * s)) * w ^ 2 := by
      dsimp only [s]
      field_simp [hs]
      ring
    _ = -(s / 2) * (t ^ 2 - 2 * ((τ * α) / s) * t * w + ((τ * α) / s) ^ 2 * w ^ 2) -
          (τ * α / (2 * s)) * w ^ 2 := by
      rw [← h2]
      ring

private lemma gaussianLocation_integrand_eq (n : ℕ) (ω : EuclideanSpace ℝ (Fin 1))
    {α : ℝ} (hα : 0 < α) (θ : EuclideanSpace ℝ (Fin 1)) :
    gaussianLocationModel n ω θ ^ α * gaussianLocationPrior θ =
      ((((n : ℝ) + 1) * α + 1) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(((n : ℝ) + 1) * α / (2 * (((n : ℝ) + 1) * α + 1))) * ‖ω‖ ^ 2)) *
        multivariateGaussianPDFReal
          ((((n : ℝ) + 1) * α / (((n : ℝ) + 1) * α + 1)) • ω)
          ((((n : ℝ) + 1) * α + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) θ := by
  set τ : ℝ := (n : ℝ) + 1
  have hτ : 0 < τ := by positivity
  set s : ℝ := τ * α + 1
  have hs : 0 < s := by positivity
  set μ_post : EuclideanSpace ℝ (Fin 1) := ((τ * α) / s) • ω
  set cov_post : Matrix (Fin 1) (Fin 1) ℝ := s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have h_rpow : gaussianLocationModel n ω θ ^ α = Real.exp (-(τ * α / 2) * ‖θ - ω‖ ^ 2) := by
    rw [gaussianLocationModel_def, ← Real.exp_mul]
    congr 1
    dsimp only [τ]
    ring
  have h_pdf : multivariateGaussianPDFReal μ_post cov_post θ =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * s ^ ((1 : ℝ) / 2) *
        Real.exp (-(s / 2) * ‖θ - μ_post‖ ^ 2) := by
    rw [multivariateGaussianPDFReal_def]
    simp only [Fintype.card_fin, Nat.cast_one]
    have hdet : cov_post.det ^ (-(1 : ℝ) / 2) = s ^ ((1 : ℝ) / 2) := by
      dsimp only [cov_post]
      rw [finOne_det_smul_one, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
      congr 1
      ring
    have hquad : -⟪θ - μ_post, cov_post⁻¹.toEuclideanLin (θ - μ_post)⟫ / 2 =
        -(s / 2) * ‖θ - μ_post‖ ^ 2 := by
      dsimp only [cov_post]
      rw [finOne_inv_smul_one (inv_ne_zero hs.ne'), inv_inv s, map_smul, LinearMap.smul_apply,
        finOne_toEuclideanLin_one, inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    rw [hdet, hquad]
  have h_s_cancel : s ^ (-(1 : ℝ) / 2) * s ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hs]
    norm_num
  rw [h_rpow, gaussianLocationPrior_eq_exp,
    show Real.exp (-(τ * α / 2) * ‖θ - ω‖ ^ 2) *
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-‖θ‖ ^ 2 / 2)) =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
        (Real.exp (-(τ * α / 2) * ‖θ - ω‖ ^ 2) * Real.exp (-‖θ‖ ^ 2 / 2)) by ring,
    ← Real.exp_add, conjugate_exponent_identity τ α hτ hα ω θ,
    sub_eq_add_neg, Real.exp_add, h_pdf]
  set C : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  set A : ℝ := Real.exp (-(s / 2) * ‖θ - μ_post‖ ^ 2)
  set B : ℝ := Real.exp (-((τ * α / (2 * s)) * ‖ω‖ ^ 2))
  have hB : Real.exp (-(τ * α / (2 * s)) * ‖ω‖ ^ 2) = B := by
    dsimp only [B]; congr 1; ring
  rw [hB]
  calc
    C * (A * B) = (s ^ (-(1 : ℝ) / 2) * s ^ ((1 : ℝ) / 2)) * (C * (A * B)) := by
      rw [h_s_cancel, one_mul]
    _ = (s ^ (-(1 : ℝ) / 2) * B) * (C * s ^ ((1 : ℝ) / 2) * A) := by ring

private lemma integrable_multivariateGaussianPDFReal_posDef
    (μ : EuclideanSpace ℝ (Fin 1)) {cov : Matrix (Fin 1) (Fin 1) ℝ} (hcov : cov.PosDef) :
    Integrable (multivariateGaussianPDFReal μ cov) volume := by
  have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ))
      (multivariateGaussian μ cov) := integrable_const 1
  rw [multivariateGaussian_eq_withDensity hcov μ,
    integrable_withDensity_iff (measurable_multivariateGaussianPDF μ cov)
      (ae_of_all _ fun x ↦ multivariateGaussianPDF_lt_top μ cov x)] at h1
  refine h1.congr (ae_of_all _ fun x ↦ ?_)
  simp [toReal_multivariateGaussianPDF]

private lemma integral_multivariateGaussianPDFReal_posDef
    (μ : EuclideanSpace ℝ (Fin 1)) {cov : Matrix (Fin 1) (Fin 1) ℝ} (hcov : cov.PosDef) :
    ∫ θ, multivariateGaussianPDFReal μ cov θ ∂volume = 1 := by
  have h1 := integral_withDensity_ofReal (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    (measurable_multivariateGaussianPDFReal μ cov).aemeasurable
    (ae_of_all _ fun θ ↦ multivariateGaussianPDFReal_nonneg μ cov θ) (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, ← multivariateGaussianPDF_def] at h1
  rw [← h1, ← multivariateGaussian_eq_withDensity hcov μ]
  simp

/-- Closed-form normalizing constant of the conjugate Gaussian location $\alpha$-posterior. -/
theorem gaussianLocationNormConst_eq (n : ℕ) (ω : EuclideanSpace ℝ (Fin 1))
    {α : ℝ} (hα : 0 < α) :
    powerPosteriorNormConst (gaussianLocationModel n ω) gaussianLocationPrior Set.univ α =
      (((n : ℝ) + 1) * α + 1) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(((n : ℝ) + 1) * α / (2 * (((n : ℝ) + 1) * α + 1))) * ‖ω‖ ^ 2) := by
  have hs : 0 < ((n : ℝ) + 1) * α + 1 := by positivity
  have hcov : ((((n : ℝ) + 1) * α + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    finOne_smul_one_posDef (inv_pos.mpr hs)
  rw [powerPosteriorNormConst_def, setIntegral_univ]
  have h_eq : (fun θ ↦ gaussianLocationModel n ω θ ^ α * gaussianLocationPrior θ) =
      fun θ ↦ ((((n : ℝ) + 1) * α + 1) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(((n : ℝ) + 1) * α / (2 * (((n : ℝ) + 1) * α + 1))) * ‖ω‖ ^ 2)) *
        multivariateGaussianPDFReal
          ((((n : ℝ) + 1) * α / (((n : ℝ) + 1) * α + 1)) • ω)
          ((((n : ℝ) + 1) * α + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) θ :=
    funext (gaussianLocation_integrand_eq n ω hα)
  rw [h_eq, integral_const_mul, integral_multivariateGaussianPDFReal_posDef _ hcov, mul_one]

/-- Exact Gaussian density identity for the conjugate Gaussian location $\alpha$-posterior. -/
theorem gaussianLocation_powerPosteriorDensity_eq (n : ℕ) (ω : EuclideanSpace ℝ (Fin 1))
    {α : ℝ} (hα : 0 < α) :
    powerPosteriorDensity (gaussianLocationModel n ω) gaussianLocationPrior Set.univ α =
      multivariateGaussianPDFReal
        ((((n : ℝ) + 1) * α / (((n : ℝ) + 1) * α + 1)) • ω)
        ((((n : ℝ) + 1) * α + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  ext θ
  have hs : 0 < ((n : ℝ) + 1) * α + 1 := by positivity
  have hC_ne : (((n : ℝ) + 1) * α + 1) ^ (-(1 : ℝ) / 2) *
      Real.exp (-(((n : ℝ) + 1) * α / (2 * (((n : ℝ) + 1) * α + 1))) * ‖ω‖ ^ 2) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hs _).ne' (Real.exp_pos _).ne'
  rw [powerPosteriorDensity_apply_of_mem (mem_univ θ),
    gaussianLocation_integrand_eq n ω hα θ,
    gaussianLocationNormConst_eq n ω hα,
    mul_div_cancel_left₀ _ hC_ne]

/-- Exact closed-form $\alpha$-posterior mean estimator
$\hat{\theta}^B = \frac{(n+1)\alpha}{(n+1)\alpha + 1}\,\omega$. -/
theorem gaussianLocation_bayesEstimator_eq (n : ℕ) (ω : EuclideanSpace ℝ (Fin 1))
    {α : ℝ} (hα : 0 < α) :
    bayesEstimator (gaussianLocationModel n ω) gaussianLocationPrior Set.univ α =
      (((n : ℝ) + 1) * α / (((n : ℝ) + 1) * α + 1)) • ω := by
  have hs : 0 < ((n : ℝ) + 1) * α + 1 := by positivity
  set μ_post : EuclideanSpace ℝ (Fin 1) :=
    (((n : ℝ) + 1) * α / (((n : ℝ) + 1) * α + 1)) • ω
  set cov_post : Matrix (Fin 1) (Fin 1) ℝ :=
    (((n : ℝ) + 1) * α + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hcov : cov_post.PosDef := finOne_smul_one_posDef (inv_pos.mpr hs)
  rw [bayesEstimator_def, gaussianLocation_powerPosteriorDensity_eq n ω hα]
  have h_with := integral_withDensity_ofReal
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    (measurable_multivariateGaussianPDFReal μ_post cov_post).aemeasurable
    (ae_of_all _ fun θ ↦ multivariateGaussianPDFReal_nonneg μ_post cov_post θ)
    (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ)
  simp only [← multivariateGaussianPDF_def] at h_with
  rw [← h_with, ← multivariateGaussian_eq_withDensity hcov μ_post]
  have hint_id : Integrable (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ)
      (multivariateGaussian μ_post cov_post) := by
    have h1 := integrable_norm_rpow_multivariateGaussian μ_post hcov.posSemidef zero_le_one
    refine Integrable.mono' h1 (by fun_prop) (ae_of_all _ fun θ ↦ ?_)
    simp
  have h_proj := (EuclideanSpace.proj (0 : Fin 1)).integral_comp_comm hint_id
  ext i
  fin_cases i
  simp

end ConjugateGaussianModel

/-! ### 3. Joint Verification of Regularity and Assumptions (A0)–(A3) -/

section JointWitness

private lemma gaussianLocation_isRegular :
    IsRegularStatisticalModel gaussianLocationModel gaussianLocationPrior Set.univ (1 / 2) := by
  rw [isRegularStatisticalModel_def]
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨hα, MeasurableSet.univ, measurable_multivariateGaussianPDFReal _ _,
    fun θ _ ↦ multivariateGaussianPDFReal_nonneg _ _ θ, ?_, ?_, ?_, ?_⟩
  · intro n
    unfold Function.uncurry gaussianLocationModel
    fun_prop
  · intro n ω θ _
    exact (Real.exp_pos _).le
  · intro n ω
    rw [integrableOn_univ]
    have hs : 0 < ((n : ℝ) + 1) * (1 / 2 : ℝ) + 1 := by positivity
    have hcov :
        ((((n : ℝ) + 1) * (1 / 2 : ℝ) + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
      finOne_smul_one_posDef (inv_pos.mpr hs)
    have h_eq : (fun θ ↦ gaussianLocationModel n ω θ ^ (1 / 2 : ℝ) * gaussianLocationPrior θ) =
        fun θ ↦ ((((n : ℝ) + 1) * (1 / 2 : ℝ) + 1) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(((n : ℝ) + 1) * (1 / 2 : ℝ) /
            (2 * (((n : ℝ) + 1) * (1 / 2 : ℝ) + 1))) * ‖ω‖ ^ 2)) *
          multivariateGaussianPDFReal
            ((((n : ℝ) + 1) * (1 / 2 : ℝ) / (((n : ℝ) + 1) * (1 / 2 : ℝ) + 1)) • ω)
            ((((n : ℝ) + 1) * (1 / 2 : ℝ) + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) θ :=
      funext (gaussianLocation_integrand_eq n ω hα)
    rw [h_eq]
    exact (integrable_multivariateGaussianPDFReal_posDef _ hcov).const_mul _
  · intro n ω
    rw [gaussianLocationNormConst_eq n ω hα]
    have hs : 0 < ((n : ℝ) + 1) * (1 / 2 : ℝ) + 1 := by positivity
    exact mul_pos (Real.rpow_pos_of_pos hs _) (Real.exp_pos _)

private lemma gaussianLocation_assumptionA1 :
    AssumptionA1 gaussianLocationPrior Set.univ 0 := by
  rw [assumptionA1_def]
  refine ⟨1, zero_lt_one, subset_univ _, ?_, fun θ _ ↦ ?_⟩
  · have hcont : Continuous gaussianLocationPrior := by
      have h_eq : gaussianLocationPrior =
          fun θ ↦ (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-‖θ‖ ^ 2 / 2) :=
        funext gaussianLocationPrior_eq_exp
      rw [h_eq]
      fun_prop
    exact hcont.continuousOn
  · exact multivariateGaussianPDFReal_pos
      (by simp : (0 : ℝ) < (1 : Matrix (Fin 1) (Fin 1) ℝ).det) 0 θ

private lemma gaussianLocationLaw_map_coord (n : ℕ) :
    (gaussianLocationLaw n).map (fun ω : EuclideanSpace ℝ (Fin 1) ↦ ω.ofLp 0) =
      gaussianReal 0 (Real.toNNReal (1 / ((n : ℝ) + 1))) := by
  have hS : ((1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    finOne_smul_one_posSemidef (by positivity)
  have hcoord : (fun ω : EuclideanSpace ℝ (Fin 1) ↦ ω.ofLp 0) =
      fun ω ↦ ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), ω⟫ :=
    funext fun ω ↦ (finOne_single_zero_inner ω).symm
  rw [hcoord, gaussianLocationLaw,
    map_inner_multivariateGaussian 0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) hS]
  have hmean : ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))⟫ = 0 :=
    inner_zero_right _
  have hvar : ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      ((1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))⟫ = 1 / ((n : ℝ) + 1) := by
    rw [map_smul, LinearMap.smul_apply, finOne_toEuclideanLin_one,
      inner_smul_right, finOne_single_zero_inner]
    simp
  rw [hmean, hvar]

private lemma gaussianLocationLaw_integral_norm_sq (n : ℕ) :
    ∫ ω, ‖ω‖ ^ 2 ∂(gaussianLocationLaw n) = 1 / ((n : ℝ) + 1) := by
  have h_eq : (fun ω : EuclideanSpace ℝ (Fin 1) ↦ ‖ω‖ ^ 2) =
      fun ω ↦ (ω.ofLp 0) ^ 2 := funext finOne_norm_sq
  rw [h_eq, (integral_map (μ := gaussianLocationLaw n)
    (φ := fun ω : EuclideanSpace ℝ (Fin 1) ↦ ω.ofLp 0) (f := fun x : ℝ ↦ x ^ 2)
    finOneMeasEquiv.measurable.aemeasurable (by fun_prop)).symm,
    gaussianLocationLaw_map_coord n, integral_sq_gaussianReal,
    Real.coe_toNNReal _ (by positivity), zero_pow (by decide), add_zero]

private lemma gaussianLocation_assumptionA0 :
    AssumptionA0 gaussianLocationLaw Set.univ gaussianLocationMLE 0 1 := by
  rw [assumptionA0_def]
  refine ⟨by simp, Matrix.PosSemidef.one, fun _ ↦ by unfold gaussianLocationMLE; fun_prop, ?_, ?_⟩
  · intro ε hε
    have h_upper : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) / ε ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.div_const (ε ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    have hint_sq : Integrable (fun ω : EuclideanSpace ℝ (Fin 1) ↦ ‖ω‖ ^ 2)
        (gaussianLocationLaw n) := by
      have h1 := integrable_norm_rpow_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (finOne_smul_one_posSemidef (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)))
        (by norm_num : (0 : ℝ) ≤ 2)
      simpa [gaussianLocationLaw] using h1
    have h_markov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq (ε ^ 2)
    have h_sub : {ω : EuclideanSpace ℝ (Fin 1) | ε < dist (gaussianLocationMLE n ω) 0} ⊆
        {ω : EuclideanSpace ℝ (Fin 1) | ε ^ 2 ≤ ‖ω‖ ^ 2} := by
      intro ω hω
      rw [mem_ofPred_eq, gaussianLocationMLE, dist_zero_right] at hω
      rw [mem_ofPred_eq]
      exact sq_le_sq.mpr (by rw [abs_of_pos hε, abs_of_nonneg (norm_nonneg ω)]; exact hω.le)
    have h_mono : (gaussianLocationLaw n).real {ω | ε < dist (gaussianLocationMLE n ω) 0} ≤
        (gaussianLocationLaw n).real {ω | ε ^ 2 ≤ ‖ω‖ ^ 2} :=
      measureReal_mono h_sub (measure_ne_top _ _)
    rw [le_div_iff₀ (sq_pos_of_pos hε), mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left h_mono (sq_nonneg ε))
      (h_markov.trans_eq (gaussianLocationLaw_integral_norm_sq n))
  · rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun _ ↦ by unfold gaussianLocationMLE; fun_prop) (by fun_prop)]
    intro g
    have h_map : ∀ n : ℕ,
        (gaussianLocationLaw n).map
          (fun ω : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt (n : ℝ) • (gaussianLocationMLE n ω - 0)) =
        (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).map
          (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)) • z) := by
      intro n
      have hS_n : ((1 / ((n : ℝ) + 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
        finOne_smul_one_posSemidef (by positivity)
      have h1 : (fun ω : EuclideanSpace ℝ (Fin 1) ↦
          Real.sqrt (n : ℝ) • (gaussianLocationMLE n ω - 0)) =
          fun ω ↦ (0 : EuclideanSpace ℝ (Fin 1)) + Real.sqrt (n : ℝ) • ω := by
        ext ω
        simp [gaussianLocationMLE]
      rw [h1, gaussianLocationLaw, map_add_smul_multivariateGaussian 0 hS_n 0 (Real.sqrt n),
        smul_zero, add_zero, smul_smul, Real.sq_sqrt (Nat.cast_nonneg n), mul_one_div]
      have h2 : (fun z : EuclideanSpace ℝ (Fin 1) ↦
          Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)) • z) =
          fun z ↦ (0 : EuclideanSpace ℝ (Fin 1)) + Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)) • z := by
        ext z
        simp
      rw [h2, map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one 0
        (Real.sqrt ((n : ℝ) / ((n : ℝ) + 1))), smul_zero, add_zero,
        Real.sq_sqrt (by positivity)]
    have h_int_eq : ∀ n : ℕ,
        (∫ ω, g (Real.sqrt (n : ℝ) • (gaussianLocationMLE n ω - 0)) ∂(gaussianLocationLaw n)) =
        ∫ z, g (Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)) • z)
          ∂(multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      intro n
      have h_lhs : (∫ ω, g (Real.sqrt (n : ℝ) • (gaussianLocationMLE n ω - 0))
          ∂(gaussianLocationLaw n)) =
          ∫ x, g x ∂((gaussianLocationLaw n).map
            (fun ω : EuclideanSpace ℝ (Fin 1) ↦
              Real.sqrt (n : ℝ) • (gaussianLocationMLE n ω - 0))) :=
        (integral_map (by unfold gaussianLocationMLE; fun_prop)
          g.continuous.aestronglyMeasurable).symm
      rw [h_lhs, h_map n, integral_map (by fun_prop) g.continuous.aestronglyMeasurable]
    simp_rw [h_int_eq]
    have h_scale_tendsto : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)))
        atTop (𝓝 1) := by
      have h_div : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have h_eq : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =
            fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) := by
          ext n
          have hn : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn]
          ring
        rw [h_eq]
        have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [sub_zero] at hsub
      simpa only [Function.comp_def, Real.sqrt_one] using
        (Real.continuous_sqrt.tendsto 1).comp h_div
    have h_meas_fn : ∀ n : ℕ,
        AEStronglyMeasurable
          (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)) • z))
          (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      intro n
      have hc : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦
          Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)) • z) := by fun_prop
      exact (g.continuous.comp hc).aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖) h_meas_fn
      (integrable_const ‖g‖)
      (fun _ ↦ ae_of_all _ fun z ↦ g.norm_coe_le_norm _)
      (ae_of_all _ fun z ↦ ?_)
    have h_pt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)) • z)
        atTop (𝓝 ((1 : ℝ) • z)) :=
      h_scale_tendsto.smul_const z
    rw [one_smul] at h_pt
    exact (g.continuous.tendsto z).comp h_pt

private lemma gaussianLocation_lanRemainder_eq {n : ℕ} (hn : 1 ≤ n)
    (ω h : EuclideanSpace ℝ (Fin 1)) :
    lanRemainder (gaussianLocationModel n ω) (gaussianLocationMLE n ω) 0
      (1 : Matrix (Fin 1) (Fin 1) ℝ) n h =
      (1 / (n : ℝ)) * ⟪h, Real.sqrt n • ω⟫ - (1 / (2 * (n : ℝ))) * ‖h‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  rw [lanRemainder_def, gaussianLocationModel_def, gaussianLocationModel_def,
    ← Real.exp_sub, Real.log_exp]
  simp only [gaussianLocationMLE, zero_add, sub_zero, zero_sub, norm_neg,
    finOne_toEuclideanLin_one]
  have hfactor : -((n : ℝ) + 1) / 2 * ‖(Real.sqrt n)⁻¹ • h - ω‖ ^ 2 -
      -((n : ℝ) + 1) / 2 * ‖ω‖ ^ 2 =
      -((n : ℝ) + 1) / 2 * (‖(Real.sqrt n)⁻¹ • h - ω‖ ^ 2 - ‖ω‖ ^ 2) := by ring
  have hnorm_sub : ‖(Real.sqrt n)⁻¹ • h - ω‖ ^ 2 - ‖ω‖ ^ 2 =
      (1 / (n : ℝ)) * ‖h‖ ^ 2 - 2 * (Real.sqrt n)⁻¹ * ⟪h, ω⟫ := by
    rw [finOne_norm_sq ((Real.sqrt n)⁻¹ • h - ω), finOne_norm_sq ω,
      finOne_norm_sq h, finOne_inner_eq]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hsq_inv : ((Real.sqrt n)⁻¹) ^ 2 = 1 / (n : ℝ) := by
      rw [inv_pow, Real.sq_sqrt hn_pos.le, one_div]
    calc
      ((Real.sqrt n)⁻¹ * h.ofLp 0 - ω.ofLp 0) ^ 2 - (ω.ofLp 0) ^ 2 =
          ((Real.sqrt n)⁻¹) ^ 2 * (h.ofLp 0) ^ 2 -
            2 * (Real.sqrt n)⁻¹ * (h.ofLp 0 * ω.ofLp 0) := by ring
      _ = (1 / (n : ℝ)) * (h.ofLp 0) ^ 2 -
            2 * (Real.sqrt n)⁻¹ * (h.ofLp 0 * ω.ofLp 0) := by rw [hsq_inv]
  rw [hfactor, hnorm_sub, inner_smul_right]
  have hsqrt_mul : Real.sqrt n * (Real.sqrt n)⁻¹ = 1 := mul_inv_cancel₀ hsqrt_pos.ne'
  calc
    -((n : ℝ) + 1) / 2 * ((1 / (n : ℝ)) * ‖h‖ ^ 2 - 2 * (Real.sqrt n)⁻¹ * ⟪h, ω⟫) -
        Real.sqrt n * ⟪h, ω⟫ + 1 / 2 * ⟪h, h⟫ =
      (1 / (n : ℝ)) * (Real.sqrt n * ⟪h, ω⟫) - (1 / (2 * (n : ℝ))) * ‖h‖ ^ 2 +
        (Real.sqrt n * (Real.sqrt n)⁻¹ - 1) * (((n : ℝ) + 1) / (n : ℝ)) *
          (Real.sqrt n * ⟪h, ω⟫) +
        (1 / 2) * (⟪h, h⟫ - ‖h‖ ^ 2) := by
      field_simp [hn_pos.ne', hsqrt_pos.ne']
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      rw [hsq]
      linear_combination -(2 * ⟪h, ω⟫) * hsq
    _ = (1 / (n : ℝ)) * (Real.sqrt n * ⟪h, ω⟫) - (1 / (2 * (n : ℝ))) * ‖h‖ ^ 2 := by
      rw [hsqrt_mul, real_inner_self_eq_norm_sq]
      ring

private lemma gaussianLocation_assumptionA2 :
    AssumptionA2 gaussianLocationLaw gaussianLocationModel gaussianLocationMLE 0 1 := by
  rw [assumptionA2_def]
  refine ⟨Matrix.PosDef.one, ?_, ?_⟩
  · intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
    let R₀ : ℝ := max R 1
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h_empty : {ω : EuclideanSpace ℝ (Fin 1) | ¬ (0 < gaussianLocationModel n ω 0 ∧
        (∀ h ∈ K, 0 < gaussianLocationModel n ω (0 + (Real.sqrt n)⁻¹ • h)) ∧
        BddAbove ((fun h ↦ |lanRemainder (gaussianLocationModel n ω)
          (gaussianLocationMLE n ω) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) n h|) '' K))} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      refine ⟨by unfold gaussianLocationModel; exact Real.exp_pos _,
        fun h _ ↦ by unfold gaussianLocationModel; exact Real.exp_pos _, ?_⟩
      refine ⟨(R₀ / (n : ℝ)) * ‖Real.sqrt n • ω‖ + R₀ ^ 2 / (2 * (n : ℝ)), ?_⟩
      rintro _ ⟨h, hh, rfl⟩
      dsimp only
      have hh_norm : ‖h‖ ≤ R₀ := by
        have h1 := hR hh
        rw [Metric.mem_closedBall, dist_zero_right] at h1
        exact le_trans h1 (le_max_left R 1)
      rw [gaussianLocation_lanRemainder_eq hn ω h]
      calc
        |(1 / (n : ℝ)) * ⟪h, Real.sqrt n • ω⟫ - (1 / (2 * (n : ℝ))) * ‖h‖ ^ 2| ≤
            |(1 / (n : ℝ)) * ⟪h, Real.sqrt n • ω⟫| + |(1 / (2 * (n : ℝ))) * ‖h‖ ^ 2| :=
          abs_sub _ _
        _ = (1 / (n : ℝ)) * |⟪h, Real.sqrt n • ω⟫| + (1 / (2 * (n : ℝ))) * ‖h‖ ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * (n : ℝ))),
            abs_of_nonneg (sq_nonneg ‖h‖)]
        _ ≤ (1 / (n : ℝ)) * (R₀ * ‖Real.sqrt n • ω‖) + (1 / (2 * (n : ℝ))) * R₀ ^ 2 := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left
              (le_trans (abs_real_inner_le_norm h _)
                (mul_le_mul_of_nonneg_right hh_norm (norm_nonneg _)))
              (by positivity))
            (mul_le_mul_of_nonneg_left
              (sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hR₀_pos]; exact hh_norm))
              (by positivity))
        _ = (R₀ / (n : ℝ)) * ‖Real.sqrt n • ω‖ + R₀ ^ 2 / (2 * (n : ℝ)) := by ring
    rw [h_empty, measureReal_empty]
  · intro K hK ε hε
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
    let R₀ : ℝ := max R 1
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have h_quad_tendsto : Tendsto (fun n : ℕ ↦ R₀ ^ 2 / (2 * (n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (R₀ ^ 2 / 2)) atTop (𝓝 (0 * (R₀ ^ 2 / 2))) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (R₀ ^ 2 / 2)
      rw [zero_mul] at h1
      refine h1.congr fun n ↦ by ring
    have h_upper : Tendsto (fun n : ℕ ↦ (2 * R₀ / (ε * (n : ℝ))) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (2 * R₀ / ε)) atTop (𝓝 (0 * (2 * R₀ / ε))) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 * R₀ / ε)
      rw [zero_mul] at h1
      have h2 := h1.pow 2
      rw [zero_pow (by decide)] at h2
      refine h2.congr fun n ↦ by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1,
      h_quad_tendsto.eventually (eventually_lt_nhds (half_pos hε))] with n hn h_quad_lt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h_sub : {ω : EuclideanSpace ℝ (Fin 1) |
        ε < sSup ((fun h ↦ |lanRemainder (gaussianLocationModel n ω)
          (gaussianLocationMLE n ω) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) n h|) '' K)} ⊆
        {ω : EuclideanSpace ℝ (Fin 1) | (ε * (n : ℝ) / (2 * R₀)) ^ 2 ≤ ‖Real.sqrt n • ω‖ ^ 2} := by
      intro ω hω
      rw [mem_ofPred_eq] at hω ⊢
      have h_ne : ((fun h ↦ |lanRemainder (gaussianLocationModel n ω)
          (gaussianLocationMLE n ω) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) n h|) '' K).Nonempty := by
        by_contra h_empty
        rw [not_nonempty_iff_eq_empty] at h_empty
        rw [h_empty, Real.sSup_empty] at hω
        linarith
      have h_sup_le : sSup ((fun h ↦ |lanRemainder (gaussianLocationModel n ω)
          (gaussianLocationMLE n ω) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) n h|) '' K) ≤
          (R₀ / (n : ℝ)) * ‖Real.sqrt n • ω‖ + R₀ ^ 2 / (2 * (n : ℝ)) := by
        refine csSup_le h_ne ?_
        rintro _ ⟨h, hh, rfl⟩
        dsimp only
        have hh_norm : ‖h‖ ≤ R₀ := by
          have h1 := hR hh
          rw [Metric.mem_closedBall, dist_zero_right] at h1
          exact le_trans h1 (le_max_left R 1)
        rw [gaussianLocation_lanRemainder_eq hn ω h]
        calc
          |(1 / (n : ℝ)) * ⟪h, Real.sqrt n • ω⟫ - (1 / (2 * (n : ℝ))) * ‖h‖ ^ 2| ≤
              (1 / (n : ℝ)) * |⟪h, Real.sqrt n • ω⟫| + (1 / (2 * (n : ℝ))) * ‖h‖ ^ 2 := by
            refine (abs_sub _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * (n : ℝ))),
              abs_of_nonneg (sq_nonneg ‖h‖)]
          _ ≤ (1 / (n : ℝ)) * (R₀ * ‖Real.sqrt n • ω‖) + (1 / (2 * (n : ℝ))) * R₀ ^ 2 := by
            refine add_le_add
              (mul_le_mul_of_nonneg_left
                (le_trans (abs_real_inner_le_norm h _)
                  (mul_le_mul_of_nonneg_right hh_norm (norm_nonneg _)))
                (by positivity))
              (mul_le_mul_of_nonneg_left
                (sq_le_sq.mpr (by
                  rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hR₀_pos]; exact hh_norm))
                (by positivity))
          _ = (R₀ / (n : ℝ)) * ‖Real.sqrt n • ω‖ + R₀ ^ 2 / (2 * (n : ℝ)) := by ring
      have h_gt : ε / 2 < (R₀ / (n : ℝ)) * ‖Real.sqrt n • ω‖ := by linarith
      have h_norm_gt : ε * (n : ℝ) / (2 * R₀) ≤ ‖Real.sqrt n • ω‖ := by
        have h1 : (ε / 2) / (R₀ / (n : ℝ)) < ‖Real.sqrt n • ω‖ :=
          (div_lt_iff₀ (by positivity : (0 : ℝ) < R₀ / (n : ℝ))).mpr (by rwa [mul_comm])
        have h2 : ε * (n : ℝ) / (2 * R₀) = (ε / 2) / (R₀ / (n : ℝ)) := by
          field_simp [hn_pos.ne', hR₀_pos.ne']
        linarith
      exact sq_le_sq.mpr (by
        rw [abs_of_pos (by positivity), abs_of_nonneg (norm_nonneg _)]
        exact h_norm_gt)
    have hint_sq : Integrable (fun ω : EuclideanSpace ℝ (Fin 1) ↦ ‖Real.sqrt n • ω‖ ^ 2)
        (gaussianLocationLaw n) := by
      have h1 := integrable_norm_rpow_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (finOne_smul_one_posSemidef (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)))
        (by norm_num : (0 : ℝ) ≤ 2)
      have h2 : (fun ω : EuclideanSpace ℝ (Fin 1) ↦ ‖Real.sqrt n • ω‖ ^ 2) =
          fun ω ↦ (n : ℝ) * ‖ω‖ ^ 2 := by
        ext ω
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hn_pos.le]
      rw [h2]
      simpa [gaussianLocationLaw] using h1.const_mul (n : ℝ)
    have h_int_eq : ∫ ω, ‖Real.sqrt n • ω‖ ^ 2 ∂(gaussianLocationLaw n) =
        (n : ℝ) / ((n : ℝ) + 1) := by
      have h2 : (fun ω : EuclideanSpace ℝ (Fin 1) ↦ ‖Real.sqrt n • ω‖ ^ 2) =
          fun ω ↦ (n : ℝ) * ‖ω‖ ^ 2 := by
        ext ω
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hn_pos.le]
      rw [h2, integral_const_mul, gaussianLocationLaw_integral_norm_sq n, mul_one_div]
    have h_markov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq ((ε * (n : ℝ) / (2 * R₀)) ^ 2)
    have h_mono := measureReal_mono h_sub (measure_ne_top (gaussianLocationLaw n) _)
    have h_pos_c : 0 < (ε * (n : ℝ) / (2 * R₀)) ^ 2 := by positivity
    have h_le1 : (gaussianLocationLaw n).real
        {ω | (ε * (n : ℝ) / (2 * R₀)) ^ 2 ≤ ‖Real.sqrt n • ω‖ ^ 2} ≤
        ((n : ℝ) / ((n : ℝ) + 1)) / ((ε * (n : ℝ) / (2 * R₀)) ^ 2) := by
      rw [le_div_iff₀ h_pos_c, mul_comm]
      exact h_markov.trans_eq h_int_eq
    have h_le2 : ((n : ℝ) / ((n : ℝ) + 1)) / ((ε * (n : ℝ) / (2 * R₀)) ^ 2) ≤
        (2 * R₀ / (ε * (n : ℝ))) ^ 2 := by
      have h_frac : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have h_inv : (((ε * (n : ℝ) / (2 * R₀)) ^ 2))⁻¹ = (2 * R₀ / (ε * (n : ℝ))) ^ 2 := by
        rw [← inv_pow, inv_div]
      rw [div_eq_mul_inv, h_inv]
      exact mul_le_of_le_one_left (sq_nonneg _) h_frac
    exact h_mono.trans (h_le1.trans h_le2)

private lemma fourth_pow_add_le (a b : ℝ) :
    (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  calc
    (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := by nlinarith [sq_nonneg (a + b)]
    _ = 4 * (a ^ 2 + b ^ 2) ^ 2 := by ring
    _ ≤ 4 * (2 * (a ^ 4 + b ^ 4)) := by linarith
    _ = 8 * (a ^ 4 + b ^ 4) := by ring

private lemma abs_pow_four (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  calc
    |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    _ = (x ^ 2) ^ 2 := by rw [sq_abs]
    _ = x ^ 4 := by ring

private lemma gaussianReal_fourth_moment_le (m : ℝ) (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂gaussianReal m v ≤ 8 * (3 * (v : ℝ) ^ 2 + m ^ 4) := by
  have hint4 : Integrable (fun x : ℝ ↦ (x - m) ^ 4) (gaussianReal m v) := by
    have hmem := memLp_id_gaussianReal' 4 (ENNReal.natCast_ne_top 4) (μ := m) (v := v)
    have h1 := (hmem.sub (memLp_const m)).integrable_norm_pow (by decide : 4 ≠ 0)
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    simp [Real.norm_eq_abs, abs_pow_four]
  have hint_rhs : Integrable (fun x : ℝ ↦ 8 * ((x - m) ^ 4 + m ^ 4)) (gaussianReal m v) :=
    (hint4.add (integrable_const (m ^ 4))).const_mul 8
  have hint_lhs : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal m v) := by
    have hmem := memLp_id_gaussianReal' 4 (ENNReal.natCast_ne_top 4) (μ := m) (v := v)
    have h1 := hmem.integrable_norm_pow (by decide : 4 ≠ 0)
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    simp [Real.norm_eq_abs, abs_pow_four]
  calc
    ∫ x, x ^ 4 ∂gaussianReal m v ≤
        ∫ x, 8 * ((x - m) ^ 4 + m ^ 4) ∂gaussianReal m v := by
      refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
      have h_split : x = (x - m) + m := by ring
      calc
        x ^ 4 = ((x - m) + m) ^ 4 := by rw [← h_split]
        _ ≤ 8 * ((x - m) ^ 4 + m ^ 4) := fourth_pow_add_le (x - m) m
    _ = 8 * (∫ x, (x - m) ^ 4 ∂gaussianReal m v + ∫ _, m ^ 4 ∂gaussianReal m v) := by
      rw [integral_const_mul, integral_add hint4 (integrable_const _)]
    _ = 8 * (3 * (v : ℝ) ^ 2 + m ^ 4) := by
      rw [integral_sub_pow_four_gaussianReal, integral_const]
      simp

private lemma gaussianLocation_inner_fourth_moment_bound (n : ℕ)
    (ω : EuclideanSpace ℝ (Fin 1)) :
    ∫ h, ‖h‖ ^ ((2 : ℕ) * (1 + (1 : ℝ))) *
      scaledPowerPosteriorDensity (gaussianLocationModel n ω) gaussianLocationPrior
        Set.univ (1 / 2) n 0 h ∂volume ≤
      96 + 8 * (n : ℝ) ^ 2 * (ω.ofLp 0) ^ 4 := by
  have hexp : ((2 : ℕ) * (1 + (1 : ℝ))) = 4 := by norm_num
  rw [hexp]
  rcases eq_or_ne n 0 with rfl | hn_ne
  · simp [scaledPowerPosteriorDensity_def]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn_ne
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hα : (0 : ℝ) < 1 / 2 := by norm_num
    set s : ℝ := ((n : ℝ) + 1) * (1 / 2 : ℝ) + 1
    have hs : 0 < s := by positivity
    set μ_post : EuclideanSpace ℝ (Fin 1) := (((n : ℝ) + 1) * (1 / 2 : ℝ) / s) • ω
    set cov_post : Matrix (Fin 1) (Fin 1) ℝ := s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hcov : cov_post.PosDef := finOne_smul_one_posDef (inv_pos.mpr hs)
    have h_change :
        (∫ h, ‖h‖ ^ (4 : ℝ) *
          scaledPowerPosteriorDensity (gaussianLocationModel n ω) gaussianLocationPrior
            Set.univ (1 / 2) n 0 h ∂volume) =
        (n : ℝ) ^ 2 * ∫ θ, ‖θ‖ ^ 4 ∂(multivariateGaussian μ_post cov_post) := by
      have h_scaled := integral_scaled_eq_integral
        (fun θ : EuclideanSpace ℝ (Fin 1) ↦
          ‖Real.sqrt n • (θ - 0)‖ ^ (4 : ℝ) *
            powerPosteriorDensity (gaussianLocationModel n ω) gaussianLocationPrior
              Set.univ (1 / 2) θ) hn 0
      have h_lhs_eq :
          (∫ h, ‖h‖ ^ (4 : ℝ) *
            scaledPowerPosteriorDensity (gaussianLocationModel n ω) gaussianLocationPrior
              Set.univ (1 / 2) n 0 h ∂volume) =
          ∫ h, (n : ℝ) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) *
            (‖Real.sqrt n • ((0 + (Real.sqrt n)⁻¹ • h) - 0)‖ ^ (4 : ℝ) *
              powerPosteriorDensity (gaussianLocationModel n ω) gaussianLocationPrior
                Set.univ (1 / 2) (0 + (Real.sqrt n)⁻¹ • h)) ∂volume := by
        refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
        rw [scaledPowerPosteriorDensity_def]
        dsimp only
        simp only [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hsqrt_pos.ne', one_smul]
        ring
      rw [h_lhs_eq, h_scaled]
      have h_integrand :
          (fun θ : EuclideanSpace ℝ (Fin 1) ↦
            ‖Real.sqrt n • (θ - 0)‖ ^ (4 : ℝ) *
              powerPosteriorDensity (gaussianLocationModel n ω) gaussianLocationPrior
                Set.univ (1 / 2) θ) =
          fun θ ↦ (n : ℝ) ^ 2 * (‖θ‖ ^ 4 * multivariateGaussianPDFReal μ_post cov_post θ) := by
        ext θ
        rw [gaussianLocation_powerPosteriorDensity_eq n ω hα,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        simp only [sub_zero, norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
        dsimp only [μ_post, cov_post, s]
        have h_pow4 : (Real.sqrt n * ‖θ‖) ^ 4 = (n : ℝ) ^ 2 * ‖θ‖ ^ 4 := by
          calc
            (Real.sqrt n * ‖θ‖) ^ 4 = ((Real.sqrt n) ^ 2) ^ 2 * ‖θ‖ ^ 4 := by ring
            _ = (n : ℝ) ^ 2 * ‖θ‖ ^ 4 := by rw [Real.sq_sqrt hn_pos.le]
        rw [h_pow4]
        ring
      rw [h_integrand, integral_const_mul]
      congr 1
      have h_with := integral_withDensity_ofReal
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
        (measurable_multivariateGaussianPDFReal μ_post cov_post).aemeasurable
        (ae_of_all _ fun θ ↦ multivariateGaussianPDFReal_nonneg μ_post cov_post θ)
        (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖ ^ 4)
      simp only [smul_eq_mul, mul_comm, ← multivariateGaussianPDF_def] at h_with
      rw [← h_with, ← multivariateGaussian_eq_withDensity hcov μ_post]
    have h_coord_map :
        (multivariateGaussian μ_post cov_post).map (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ.ofLp 0) =
        gaussianReal (μ_post.ofLp 0) (Real.toNNReal s⁻¹) := by
      have hcoord : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ.ofLp 0) =
          fun θ ↦ ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), θ⟫ :=
        funext fun θ ↦ (finOne_single_zero_inner θ).symm
      rw [hcoord, map_inner_multivariateGaussian μ_post (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        hcov.posSemidef]
      have hmean : ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), μ_post⟫ = μ_post.ofLp 0 :=
        finOne_single_zero_inner μ_post
      have hvar : ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
          cov_post.toEuclideanLin (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))⟫ = s⁻¹ := by
        dsimp only [cov_post]
        rw [map_smul, LinearMap.smul_apply, finOne_toEuclideanLin_one,
          inner_smul_right, finOne_single_zero_inner]
        simp
      rw [hmean, hvar]
    have h_mom4 : ∫ θ, ‖θ‖ ^ 4 ∂(multivariateGaussian μ_post cov_post) ≤
        8 * (3 * (s⁻¹) ^ 2 + (μ_post.ofLp 0) ^ 4) := by
      have h_eq : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖ ^ 4) =
          fun θ ↦ (θ.ofLp 0) ^ 4 := by
        ext θ
        calc
          ‖θ‖ ^ 4 = (‖θ‖ ^ 2) ^ 2 := by ring
          _ = ((θ.ofLp 0) ^ 2) ^ 2 := by rw [finOne_norm_sq]
          _ = (θ.ofLp 0) ^ 4 := by ring
      rw [h_eq, (integral_map (μ := multivariateGaussian μ_post cov_post)
        (φ := fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ.ofLp 0) (f := fun x : ℝ ↦ x ^ 4)
        finOneMeasEquiv.measurable.aemeasurable (by fun_prop)).symm, h_coord_map]
      exact (gaussianReal_fourth_moment_le (μ_post.ofLp 0) (Real.toNNReal s⁻¹)).trans_eq
        (by rw [Real.coe_toNNReal _ (inv_nonneg.mpr hs.le)])
    have hs_ge : (n : ℝ) / 2 ≤ s := by
      dsimp only [s]
      linarith
    have hv_le : s⁻¹ ≤ 2 / (n : ℝ) := by
      rw [inv_le_comm₀ hs (by positivity)]
      have hinv : (2 / (n : ℝ))⁻¹ = (n : ℝ) / 2 := inv_div 2 (n : ℝ)
      rw [hinv]
      exact hs_ge
    have hm_le : (μ_post.ofLp 0) ^ 4 ≤ (ω.ofLp 0) ^ 4 := by
      dsimp only [μ_post]
      simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]
      have hratio_nonneg : 0 ≤ ((n : ℝ) + 1) * (1 / 2 : ℝ) / s := by positivity
      have hratio_le : ((n : ℝ) + 1) * (1 / 2 : ℝ) / s ≤ 1 := by
        rw [div_le_one hs]
        dsimp only [s]
        linarith
      have hpow_le : (((n : ℝ) + 1) * (1 / 2 : ℝ) / s) ^ 4 ≤ 1 :=
        pow_le_one₀ hratio_nonneg hratio_le
      exact mul_le_of_le_one_left (by positivity) hpow_le
    rw [h_change]
    calc
      (n : ℝ) ^ 2 * ∫ θ, ‖θ‖ ^ 4 ∂(multivariateGaussian μ_post cov_post) ≤
          (n : ℝ) ^ 2 * (8 * (3 * (s⁻¹) ^ 2 + (μ_post.ofLp 0) ^ 4)) :=
        mul_le_mul_of_nonneg_left h_mom4 (sq_nonneg _)
      _ ≤ (n : ℝ) ^ 2 * (8 * (3 * (2 / (n : ℝ)) ^ 2 + (ω.ofLp 0) ^ 4)) := by
        gcongr
      _ = 96 + 8 * (n : ℝ) ^ 2 * (ω.ofLp 0) ^ 4 := by
        field_simp [hn_pos.ne']
        ring

private lemma gaussianLocation_outer_fourth_moment_integrable (n : ℕ) :
    Integrable (fun ω : EuclideanSpace ℝ (Fin 1) ↦
      ∫ h, ‖h‖ ^ ((2 : ℕ) * (1 + (1 : ℝ))) *
        scaledPowerPosteriorDensity (gaussianLocationModel n ω) gaussianLocationPrior
          Set.univ (1 / 2) n 0 h ∂volume) (gaussianLocationLaw n) := by
  have hexp : ((2 : ℕ) * (1 + (1 : ℝ))) = 4 := by norm_num
  rw [hexp]
  have h_dom_int : Integrable (fun ω : EuclideanSpace ℝ (Fin 1) ↦
      96 + 8 * (n : ℝ) ^ 2 * (ω.ofLp 0) ^ 4) (gaussianLocationLaw n) := by
    have h4 : Integrable (fun ω : EuclideanSpace ℝ (Fin 1) ↦ (ω.ofLp 0) ^ 4)
        (gaussianLocationLaw n) := by
      have h1 := integrable_norm_rpow_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (finOne_smul_one_posSemidef (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)))
        (by norm_num : (0 : ℝ) ≤ 4)
      refine h1.congr (ae_of_all _ fun ω ↦ ?_)
      have hrpow4 : ‖ω‖ ^ (4 : ℝ) = (ω.ofLp 0) ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc
          ‖ω‖ ^ 4 = (‖ω‖ ^ 2) ^ 2 := by ring
          _ = ((ω.ofLp 0) ^ 2) ^ 2 := by rw [finOne_norm_sq]
          _ = (ω.ofLp 0) ^ 4 := by ring
      exact hrpow4
    exact (integrable_const 96).add (h4.const_mul _)
  have h_meas : Measurable (fun ω : EuclideanSpace ℝ (Fin 1) ↦
      ∫ h, ‖h‖ ^ (4 : ℝ) * scaledPowerPosteriorDensity (gaussianLocationModel n ω)
        gaussianLocationPrior Set.univ (1 / 2) n 0 h ∂volume) := by
    have h_sm : StronglyMeasurable (Function.uncurry
        (fun (ω h : EuclideanSpace ℝ (Fin 1)) ↦
          ‖h‖ ^ (4 : ℝ) * scaledPowerPosteriorDensity (gaussianLocationModel n ω)
            gaussianLocationPrior Set.univ (1 / 2) n 0 h)) := by
      have h_eq : Function.uncurry
          (fun (ω h : EuclideanSpace ℝ (Fin 1)) ↦
            ‖h‖ ^ (4 : ℝ) * scaledPowerPosteriorDensity (gaussianLocationModel n ω)
              gaussianLocationPrior Set.univ (1 / 2) n 0 h) =
          fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
            ‖p.2‖ ^ (4 : ℝ) * ((n : ℝ) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) *
              multivariateGaussianPDFReal
                ((((n : ℝ) + 1) * (1 / 2 : ℝ) / (((n : ℝ) + 1) * (1 / 2 : ℝ) + 1)) • p.1)
                ((((n : ℝ) + 1) * (1 / 2 : ℝ) + 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))
                (0 + (Real.sqrt n)⁻¹ • p.2)) := by
        ext p
        dsimp only [Function.uncurry]
        rw [scaledPowerPosteriorDensity_def,
          gaussianLocation_powerPosteriorDensity_eq n p.1 (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [h_eq]
      simp only [multivariateGaussianPDFReal_def]
      exact (by fun_prop : Measurable _).stronglyMeasurable
    exact h_sm.integral_prod_right'.measurable
  refine h_dom_int.mono' h_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have h_nn : 0 ≤ ∫ h, ‖h‖ ^ (4 : ℝ) * scaledPowerPosteriorDensity
      (gaussianLocationModel n ω) gaussianLocationPrior Set.univ (1 / 2) n 0 h ∂volume := by
    refine integral_nonneg fun h ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg h) _) ?_
    refine scaledPowerPosteriorDensity_nonneg (f := gaussianLocationModel n ω)
      (π := gaussianLocationPrior) n 0
      (fun θ _ ↦ (Real.exp_pos _).le)
      (fun θ _ ↦ multivariateGaussianPDFReal_nonneg _ _ θ) ?_ h
    rw [gaussianLocationNormConst_eq n ω (by norm_num : (0 : ℝ) < 1 / 2)]
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg h_nn, ← hexp]
  exact gaussianLocation_inner_fourth_moment_bound n ω

private lemma gaussianLocation_assumptionA3 :
    AssumptionA3 gaussianLocationLaw gaussianLocationModel gaussianLocationPrior
      Set.univ (1 / 2) 0 2 := by
  rw [assumptionA3_def]
  refine ⟨1, zero_lt_one, 120, by norm_num, ?_,
    gaussianLocation_outer_fourth_moment_integrable, ?_⟩
  · intro n ω
    have hexp : ((2 : ℕ) * (1 + (1 : ℝ))) = 4 := by norm_num
    rw [hexp]
    rcases eq_or_ne n 0 with rfl | hn_ne
    · have h0 : (fun h : EuclideanSpace ℝ (Fin 1) ↦
          ‖h‖ ^ (4 : ℝ) * scaledPowerPosteriorDensity (gaussianLocationModel 0 ω)
            gaussianLocationPrior Set.univ (1 / 2) 0 0 h) = 0 := by
        ext h
        simp [scaledPowerPosteriorDensity_def]
      rw [h0]
      exact integrable_zero _ _ _
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn_ne
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hα : (0 : ℝ) < 1 / 2 := by norm_num
      set s : ℝ := ((n : ℝ) + 1) * (1 / 2 : ℝ) + 1
      have hs : 0 < s := by positivity
      set μ_post : EuclideanSpace ℝ (Fin 1) := (((n : ℝ) + 1) * (1 / 2 : ℝ) / s) • ω
      set cov_post : Matrix (Fin 1) (Fin 1) ℝ := s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)
      have hcov : cov_post.PosDef := finOne_smul_one_posDef (inv_pos.mpr hs)
      have h_int_cov := integrable_norm_rpow_multivariateGaussian μ_post hcov.posSemidef
        (by norm_num : (0 : ℝ) ≤ 4)
      rw [multivariateGaussian_eq_withDensity hcov μ_post,
        integrable_withDensity_iff (measurable_multivariateGaussianPDF μ_post cov_post)
          (ae_of_all _ fun θ ↦ multivariateGaussianPDF_lt_top μ_post cov_post θ)] at h_int_cov
      have h_int_pdf : Integrable (fun θ : EuclideanSpace ℝ (Fin 1) ↦
          ‖Real.sqrt n • (θ - 0)‖ ^ (4 : ℝ) *
            powerPosteriorDensity (gaussianLocationModel n ω) gaussianLocationPrior
              Set.univ (1 / 2) θ) volume := by
        have h_eq : (fun θ : EuclideanSpace ℝ (Fin 1) ↦
            ‖Real.sqrt n • (θ - 0)‖ ^ (4 : ℝ) *
              powerPosteriorDensity (gaussianLocationModel n ω) gaussianLocationPrior
                Set.univ (1 / 2) θ) =
            fun θ ↦ (n : ℝ) ^ 2 * (‖θ‖ ^ (4 : ℝ) *
              (multivariateGaussianPDF μ_post cov_post θ).toReal) := by
          ext θ
          rw [gaussianLocation_powerPosteriorDensity_eq n ω hα, toReal_multivariateGaussianPDF,
            show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
          simp only [sub_zero, norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
          dsimp only [μ_post, cov_post, s]
          have h_pow4 : (Real.sqrt n * ‖θ‖) ^ 4 = (n : ℝ) ^ 2 * ‖θ‖ ^ 4 := by
            calc
              (Real.sqrt n * ‖θ‖) ^ 4 = ((Real.sqrt n) ^ 2) ^ 2 * ‖θ‖ ^ 4 := by ring
              _ = (n : ℝ) ^ 2 * ‖θ‖ ^ 4 := by rw [Real.sq_sqrt hn_pos.le]
          rw [h_pow4]
          ring
        rw [h_eq]
        exact h_int_cov.const_mul ((n : ℝ) ^ 2)
      have h_comp : Integrable (fun h : EuclideanSpace ℝ (Fin 1) ↦
          ‖Real.sqrt n • ((Real.sqrt n)⁻¹ • h - 0)‖ ^ (4 : ℝ) *
            powerPosteriorDensity (gaussianLocationModel n ω) gaussianLocationPrior
              Set.univ (1 / 2) ((Real.sqrt n)⁻¹ • h)) volume :=
        h_int_pdf.comp_smul (inv_ne_zero hsqrt_pos.ne')
      have h_final : (fun h : EuclideanSpace ℝ (Fin 1) ↦
          ‖h‖ ^ (4 : ℝ) * scaledPowerPosteriorDensity (gaussianLocationModel n ω)
            gaussianLocationPrior Set.univ (1 / 2) n 0 h) =
          fun h ↦ (n : ℝ) ^ (-(1 : ℝ) / 2) *
            (‖Real.sqrt n • ((Real.sqrt n)⁻¹ • h - 0)‖ ^ (4 : ℝ) *
              powerPosteriorDensity (gaussianLocationModel n ω) gaussianLocationPrior
                Set.univ (1 / 2) ((Real.sqrt n)⁻¹ • h)) := by
        ext h
        rw [scaledPowerPosteriorDensity_def]
        dsimp only
        simp only [Fintype.card_fin, Nat.cast_one, zero_add, sub_zero, smul_smul,
          mul_inv_cancel₀ hsqrt_pos.ne', one_smul]
        norm_num
        ring
      rw [h_final]
      exact h_comp.const_mul _
  · intro n
    have h_fourth : Integrable (fun ω : EuclideanSpace ℝ (Fin 1) ↦ (ω.ofLp 0) ^ 4)
        (gaussianLocationLaw n) := by
      have h1 := integrable_norm_rpow_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (finOne_smul_one_posSemidef (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)))
        (by norm_num : (0 : ℝ) ≤ 4)
      refine h1.congr (ae_of_all _ fun ω ↦ ?_)
      have hrpow4 : ‖ω‖ ^ (4 : ℝ) = (ω.ofLp 0) ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc
          ‖ω‖ ^ 4 = (‖ω‖ ^ 2) ^ 2 := by ring
          _ = ((ω.ofLp 0) ^ 2) ^ 2 := by rw [finOne_norm_sq]
          _ = (ω.ofLp 0) ^ 4 := by ring
      exact hrpow4
    have h_fourth_val : ∫ ω, (ω.ofLp 0) ^ 4 ∂(gaussianLocationLaw n) =
        3 * (1 / ((n : ℝ) + 1)) ^ 2 := by
      have h_eq : (fun ω : EuclideanSpace ℝ (Fin 1) ↦ (ω.ofLp 0) ^ 4) =
          fun ω ↦ (ω.ofLp 0 - 0) ^ 4 := by
        ext ω; simp
      rw [h_eq, (integral_map (μ := gaussianLocationLaw n)
        (φ := fun ω : EuclideanSpace ℝ (Fin 1) ↦ ω.ofLp 0) (f := fun x : ℝ ↦ (x - 0) ^ 4)
        finOneMeasEquiv.measurable.aemeasurable (by fun_prop)).symm,
        gaussianLocationLaw_map_coord n, integral_sub_pow_four_gaussianReal,
        Real.coe_toNNReal _ (by positivity)]
    have h_dom_int : Integrable (fun ω : EuclideanSpace ℝ (Fin 1) ↦
        96 + 8 * (n : ℝ) ^ 2 * (ω.ofLp 0) ^ 4) (gaussianLocationLaw n) :=
      (integrable_const 96).add (h_fourth.const_mul _)
    calc
      ∫ ω, (∫ h, ‖h‖ ^ ((2 : ℕ) * (1 + (1 : ℝ))) *
          scaledPowerPosteriorDensity (gaussianLocationModel n ω) gaussianLocationPrior
            Set.univ (1 / 2) n 0 h ∂volume) ∂(gaussianLocationLaw n) ≤
        ∫ ω, (96 + 8 * (n : ℝ) ^ 2 * (ω.ofLp 0) ^ 4) ∂(gaussianLocationLaw n) :=
        integral_mono (gaussianLocation_outer_fourth_moment_integrable n) h_dom_int
          (gaussianLocation_inner_fourth_moment_bound n)
      _ = 96 + 8 * (n : ℝ) ^ 2 * (3 * (1 / ((n : ℝ) + 1)) ^ 2) := by
        rw [integral_add (integrable_const 96) (h_fourth.const_mul _),
          integral_const, integral_const_mul, h_fourth_val]
        simp
      _ ≤ 120 := by
        have h_frac : ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 ≤ 1 :=
          pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; linarith)
        have h_alg : 8 * (n : ℝ) ^ 2 * (3 * (1 / ((n : ℝ) + 1)) ^ 2) =
            24 * ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 := by ring
        rw [h_alg]
        linarith

/-- The 1-dimensional conjugate Gaussian location model jointly satisfies model regularity and
Assumptions `(A0)`–`(A3)` with $\Theta = \mathbb{R}^1$, $\theta^* = 0$, $V_{\theta^*} = 1$,
$\tilde{V}_{\theta^*} = 1$, $\alpha = 1/2$, and $k_0 = 2$. -/
theorem gaussianLocation_joint_regular_model :
    IsRegularStatisticalModel gaussianLocationModel gaussianLocationPrior Set.univ (1 / 2) ∧
      AssumptionA0 gaussianLocationLaw Set.univ gaussianLocationMLE 0 1 ∧
      AssumptionA1 gaussianLocationPrior Set.univ 0 ∧
      AssumptionA2 gaussianLocationLaw gaussianLocationModel gaussianLocationMLE 0 1 ∧
      AssumptionA3 gaussianLocationLaw gaussianLocationModel gaussianLocationPrior
        Set.univ (1 / 2) 0 2 :=
  ⟨gaussianLocation_isRegular, gaussianLocation_assumptionA0, gaussianLocation_assumptionA1,
    gaussianLocation_assumptionA2, gaussianLocation_assumptionA3⟩

/-- Existence of a non-degenerate regular statistical model on $\mathbb{R}^1$ jointly satisfying
`IsRegularStatisticalModel` and `AssumptionA0`–`AssumptionA3`. -/
theorem exists_joint_regular_model_witness :
    ∃ (P₀ : (n : ℕ) → Measure (EuclideanSpace ℝ (Fin 1)))
      (_ : ∀ n, IsProbabilityMeasure (P₀ n))
      (f : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (π : EuclideanSpace ℝ (Fin 1) → ℝ)
      (θHat : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsRegularStatisticalModel f π Set.univ (1 / 2) ∧
      AssumptionA0 P₀ Set.univ θHat 0 1 ∧
      AssumptionA1 π Set.univ 0 ∧
      AssumptionA2 P₀ f θHat 0 1 ∧
      AssumptionA3 P₀ f π Set.univ (1 / 2) 0 2 := by
  use gaussianLocationLaw, instIsProbabilityMeasureGaussianLocationLaw,
    gaussianLocationModel, gaussianLocationPrior, gaussianLocationMLE
  exact gaussianLocation_joint_regular_model

end JointWitness

/-! ### 4. Compiling Counterexamples for README.md#formalization-notes -/

section ErrataCounterexamples

/-- **Erratum 1 Counterexample** (Eq. (6), line 149 vs. Remark 1,
line 165): multiplying
`scaledLimitingGaussianDensity (1 : ℝ) 2 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)`
by the extra factor $n^{-p/2} = 2^{-1/2}$ yields integral $2^{-1/2} \ne 1$. -/
theorem erratum_eq5_scaled_gaussian_integral_ne_one :
    (∫ h : EuclideanSpace ℝ (Fin 1),
      (2 : ℝ) ^ (-(1 : ℝ) / 2) *
        scaledLimitingGaussianDensity (1 : ℝ) 2 0 0
          (1 : Matrix (Fin 1) (Fin 1) ℝ) h ∂volume) =
      (2 : ℝ) ^ (-(1 : ℝ) / 2) ∧
    (∫ h : EuclideanSpace ℝ (Fin 1),
      (2 : ℝ) ^ (-(1 : ℝ) / 2) *
        scaledLimitingGaussianDensity (1 : ℝ) 2 0 0
          (1 : Matrix (Fin 1) (Fin 1) ℝ) h ∂volume) ≠ 1 := by
  have hint :
      (∫ h : EuclideanSpace ℝ (Fin 1),
        (2 : ℝ) ^ (-(1 : ℝ) / 2) *
          scaledLimitingGaussianDensity (1 : ℝ) 2 0 0
            (1 : Matrix (Fin 1) (Fin 1) ℝ) h ∂volume) =
        (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [integral_const_mul,
      integral_scaledLimitingGaussianDensity_eq_one zero_lt_one 2 0 0 Matrix.PosDef.one,
      mul_one]
  refine ⟨hint, ?_⟩
  rw [hint]
  intro h_eq
  have h_sq := congrArg (fun x : ℝ ↦ x ^ 2) h_eq
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h_sq
  norm_num at h_sq

private lemma volume_finOne_closedBall_zero_one :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = ENNReal.ofReal 2 := by
  have h_pre : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 =
      finOneMeasEquiv ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    ext x
    rw [Metric.mem_closedBall, dist_zero_right, finOne_norm_eq_abs, abs_le, mem_preimage,
      finOneMeasEquiv_apply, Set.mem_Icc]
  rw [h_pre, measurePreserving_finOneMeasEquiv.measure_preimage
    (s := Set.Icc (-1 : ℝ) 1) measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
  norm_num

private lemma volumeReal_finOne_closedBall_zero_one :
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
  rw [Measure.real, volume_finOne_closedBall_zero_one, ENNReal.toReal_ofReal (by norm_num)]

private lemma volume_finOne_Ioc_one_three :
    volume {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioc (1 : ℝ) 3} = ENNReal.ofReal 2 := by
  rw [show {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioc (1 : ℝ) 3} =
      finOneMeasEquiv ⁻¹' Set.Ioc (1 : ℝ) 3 from rfl,
    measurePreserving_finOneMeasEquiv.measure_preimage
      (s := Set.Ioc (1 : ℝ) 3) measurableSet_Ioc.nullMeasurableSet, Real.volume_Ioc]
  norm_num

/-- **Erratum 2 Counterexample** (Lemma 1, line 466 and unnumbered display in proof,
line 526): on $K = \overline{B_0(1)} \subseteq \mathbb{R}^1$ with $s(h) = 1$,
$\varphi(h) = \frac{1}{2}\mathbbm{1}_K(h)$, and
$\psi(h) = \frac{1}{4}\mathbbm{1}_K(h) + \frac{1}{4}\mathbbm{1}_{(1,3]}(h_0)$, every hypothesis
of Lemma 1 holds (including $\int \varphi = \int \psi = 1$), $\tilde{f}^+ = \tilde{f}^- = 0$
on $K \times K$, the tail integral on $K^c$ is $1/2$, and
$\int s(h)|\varphi(h) - \psi(h)|\,dh = 1 > 1/2$, refuting the inequality without the relative
mass-mismatch term. -/
theorem erratum_lemma1_without_mass_mismatch_false :
    let K : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let J : Set (EuclideanSpace ℝ (Fin 1)) :=
      {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Ioc (1 : ℝ) 3}
    let s : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := K.indicator (fun _ ↦ (1 / 2 : ℝ))
    let ψ : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ K.indicator (fun _ ↦ (1 / 4 : ℝ)) x + J.indicator (fun _ ↦ (1 / 4 : ℝ)) x
    IsCompact K ∧ K.Nonempty ∧
      (∀ x, 0 ≤ s x) ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, 0 ≤ ψ x) ∧
      (∀ x ∈ K, 0 < φ x) ∧ (∀ x ∈ K, 0 < ψ x) ∧
      IntegrableOn φ K volume ∧ IntegrableOn ψ K volume ∧
      (0 < ∫ g in K, φ g ∂volume) ∧ (0 < ∫ g in K, ψ g ∂volume) ∧
      (∫ h, φ h ∂volume = 1) ∧ (∫ h, ψ h ∂volume = 1) ∧
      Integrable (fun h ↦ s h * φ h) volume ∧ Integrable (fun h ↦ s h * ψ h) volume ∧
      (∫ h, s h * |φ h - ψ h| ∂volume) = 1 ∧
      ¬ ((∫ h, s h * |φ h - ψ h| ∂volume) ≤
        sSup ((fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
            lrRatioPos φ ψ p.1 p.2) '' (K ×ˢ K)) * (∫ h, s h * ψ h ∂volume) +
          sSup ((fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
            lrRatioNeg φ ψ p.1 p.2) '' (K ×ˢ K)) * (∫ h, s h * φ h ∂volume) +
          ∫ h in Kᶜ, s h * (ψ h + φ h) ∂volume) := by
  intro K J s φ ψ
  have hK : IsCompact K := isCompact_closedBall 0 1
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hK_meas : MeasurableSet K := hK.measurableSet
  have hJ_meas : MeasurableSet J :=
    measurableSet_Ioc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  have hK_fin : volume K < ⊤ := by
    rw [volume_finOne_closedBall_zero_one]; exact ENNReal.ofReal_lt_top
  have hJ_fin : volume J < ⊤ := by rw [volume_finOne_Ioc_one_three]; exact ENNReal.ofReal_lt_top
  have hJ_real : volume.real J = 2 := by
    rw [Measure.real, volume_finOne_Ioc_one_three, ENNReal.toReal_ofReal (by norm_num)]
  have hKJ_disj : Disjoint K J := by
    rw [Set.disjoint_left]
    intro x hxK hxJ
    have h_abs : |x.ofLp 0| ≤ 1 := by
      rw [← finOne_norm_eq_abs, ← dist_zero_right]; exact Metric.mem_closedBall.mp hxK
    linarith [(abs_le.mp h_abs).2, hxJ.1]
  have h_notJ : ∀ {x}, x ∈ K → x ∉ J := fun hxK hxJ ↦ hKJ_disj.le_bot ⟨hxK, hxJ⟩
  have hφ_int_on : IntegrableOn φ K volume :=
    (integrableOn_const (hs := hK_fin.ne) (C := (1 / 2 : ℝ))).congr_fun
      (fun x hx ↦ by simp [φ, indicator_of_mem hx]) hK_meas
  have hψ_int_on : IntegrableOn ψ K volume :=
    (integrableOn_const (hs := hK_fin.ne) (C := (1 / 4 : ℝ))).congr_fun
      (fun x hx ↦ by simp [ψ, indicator_of_mem hx, indicator_of_notMem (h_notJ hx)]) hK_meas
  have hIφ : ∫ g in K, φ g ∂volume = 1 := by
    rw [show ∫ g in K, φ g ∂volume = ∫ _ in K, (1 / 2 : ℝ) ∂volume from
        setIntegral_congr_fun hK_meas fun g hg ↦ by simp [φ, indicator_of_mem hg],
      setIntegral_const, smul_eq_mul, volumeReal_finOne_closedBall_zero_one]; norm_num
  have hIψ : ∫ g in K, ψ g ∂volume = 1 / 2 := by
    rw [show ∫ g in K, ψ g ∂volume = ∫ _ in K, (1 / 4 : ℝ) ∂volume from
        setIntegral_congr_fun hK_meas fun g hg ↦ by
          simp [ψ, indicator_of_mem hg, indicator_of_notMem (h_notJ hg)],
      setIntegral_const, smul_eq_mul, volumeReal_finOne_closedBall_zero_one]; norm_num
  have h_int_φK : Integrable (K.indicator (fun _ ↦ (1 / 2 : ℝ))) volume :=
    (integrableOn_const (hs := hK_fin.ne) (C := (1 / 2 : ℝ))).integrable_indicator hK_meas
  have h_int_ψK : Integrable (K.indicator (fun _ ↦ (1 / 4 : ℝ))) volume :=
    (integrableOn_const (hs := hK_fin.ne) (C := (1 / 4 : ℝ))).integrable_indicator hK_meas
  have h_int_ψJ : Integrable (J.indicator (fun _ ↦ (1 / 4 : ℝ))) volume :=
    (integrableOn_const (hs := hJ_fin.ne) (C := (1 / 4 : ℝ))).integrable_indicator hJ_meas
  have hφ_int_one : ∫ h, φ h ∂volume = 1 := by
    rw [show φ = K.indicator (fun _ ↦ (1 / 2 : ℝ)) from rfl, integral_indicator hK_meas,
      setIntegral_const, smul_eq_mul, volumeReal_finOne_closedBall_zero_one]; norm_num
  have hψ_int_one : ∫ h, ψ h ∂volume = 1 := by
    change ∫ h, (K.indicator (fun _ ↦ (1 / 4 : ℝ)) h +
      J.indicator (fun _ ↦ (1 / 4 : ℝ)) h) ∂volume = 1
    rw [integral_add h_int_ψK h_int_ψJ, integral_indicator hK_meas, integral_indicator hJ_meas,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      volumeReal_finOne_closedBall_zero_one, hJ_real]; norm_num
  have hsφ_int : Integrable (fun h ↦ s h * φ h) volume := by simpa [s, φ] using h_int_φK
  have hsψ_int : Integrable (fun h ↦ s h * ψ h) volume := by
    rw [show (fun h ↦ s h * ψ h) = (K.indicator fun _ ↦ (1 / 4 : ℝ)) +
      (J.indicator fun _ ↦ (1 / 4 : ℝ)) by ext h; simp [s, ψ]]
    exact h_int_ψK.add h_int_ψJ
  have h_lhs : ∫ h, s h * |φ h - ψ h| ∂volume = 1 := by
    have h_eq : (fun h ↦ s h * |φ h - ψ h|) = ψ := by
      ext h; by_cases hhK : h ∈ K
      · simp [s, φ, ψ, indicator_of_mem hhK, indicator_of_notMem (h_notJ hhK)]; norm_num
      · by_cases hhJ : h ∈ J
        · simp [s, φ, ψ, indicator_of_notMem hhK, indicator_of_mem hhJ]
        · simp [s, φ, ψ, indicator_of_notMem hhK, indicator_of_notMem hhJ]
    rw [h_eq, hψ_int_one]
  have h_spos : sSup ((fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      lrRatioPos φ ψ p.1 p.2) '' (K ×ˢ K)) = 0 := by
    have h_img : ((fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        lrRatioPos φ ψ p.1 p.2) '' (K ×ˢ K)) = {0} := by
      ext y; simp only [mem_image, mem_prod, Prod.exists, mem_singleton_iff]
      constructor
      · rintro ⟨g, h, ⟨hg, hh⟩, rfl⟩
        simp [lrRatioPos_def, posPart_apply, φ, ψ, indicator_of_mem hg, indicator_of_mem hh,
          indicator_of_notMem (h_notJ hg), indicator_of_notMem (h_notJ hh)]; norm_num
      · rintro rfl; rcases hK_ne with ⟨g₀, hg₀⟩; refine ⟨g₀, g₀, ⟨hg₀, hg₀⟩, ?_⟩
        simp [lrRatioPos_def, posPart_apply, φ, ψ, indicator_of_mem hg₀,
          indicator_of_notMem (h_notJ hg₀)]; norm_num
    rw [h_img, csSup_singleton]
  have h_sneg : sSup ((fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      lrRatioNeg φ ψ p.1 p.2) '' (K ×ˢ K)) = 0 := by
    rw [sSup_lrRatioNeg_eq_sSup_lrRatioPos, h_spos]
  have h_tail : ∫ h in Kᶜ, s h * (ψ h + φ h) ∂volume = 1 / 2 := by
    have hcongr : ∫ h in Kᶜ, s h * (ψ h + φ h) ∂volume =
        ∫ h in Kᶜ, J.indicator (fun _ ↦ (1 / 4 : ℝ)) h ∂volume :=
      setIntegral_congr_fun hK_meas.compl fun h hh ↦ by
        rw [mem_compl_iff] at hh; simp [s, φ, ψ, indicator_of_notMem hh]
    rw [hcongr, ← integral_indicator hK_meas.compl,
      show Kᶜ.indicator (J.indicator (fun _ ↦ (1 / 4 : ℝ))) =
          J.indicator (fun _ ↦ (1 / 4 : ℝ)) by
        ext h; by_cases hhJ : h ∈ J
        · rw [indicator_of_mem (show h ∈ Kᶜ from fun hxK ↦ hKJ_disj.le_bot ⟨hxK, hhJ⟩),
            indicator_of_mem hhJ]
        · simp [indicator_of_notMem hhJ],
      integral_indicator hJ_meas, setIntegral_const, smul_eq_mul, hJ_real]; norm_num
  refine ⟨hK, hK_ne, fun _ ↦ zero_le_one,
    fun x ↦ indicator_nonneg (fun _ _ ↦ by norm_num) x,
    fun x ↦ add_nonneg (indicator_nonneg (fun _ _ ↦ by norm_num) x)
      (indicator_nonneg (fun _ _ ↦ by norm_num) x),
    fun x hx ↦ by simp [φ, indicator_of_mem hx],
    fun x hx ↦ by simp [ψ, indicator_of_mem hx, indicator_of_notMem (h_notJ hx)],
    hφ_int_on, hψ_int_on, by linarith [hIφ], by linarith [hIψ], hφ_int_one, hψ_int_one,
    hsφ_int, hsψ_int, h_lhs, ?_⟩
  rw [h_lhs, h_spos, h_sneg, h_tail]
  norm_num

/-- **Erratum 3 Counterexample** (Lemma 2, line 555 and Eq. (32), line 631):
for $p = 1$, $k = 1$, $\gamma = 1$, $r_n = n + 1 \to \infty$, and
$f_{Z,n}(z) = \frac{1}{2(r_n + 1)}\mathbbm{1}_{[r_n + 1, 3(r_n + 1)]}(z_0)$,
$\mathbb{E}[\|Z_n\|_2^2] < \infty$ for every $n$, yet
$\int_{\|z\|_2 > r_n} \|z\|_2 f_{Z,n}(z)\,dz \ge r_n + 1 \ge 1$ for every $n$, refuting
Lemma 2 when uniform boundedness in $n$ is omitted. -/
theorem erratum_lemma2_nonuniform_moment_counterexample :
    let r : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let P₀ : ℕ → Measure PUnit.{1} := fun _ ↦ Measure.dirac PUnit.unit
    let fZ : ℕ → PUnit.{1} → EuclideanSpace ℝ (Fin 1) → ℝ := fun n _ z ↦
      (Set.Icc (r n + 1) (3 * (r n + 1))).indicator
        (fun _ ↦ (1 : ℝ) / (2 * (r n + 1))) (z.ofLp 0)
    Tendsto r atTop atTop ∧
      (∀ n, Measurable (Function.uncurry (fZ n))) ∧
      (∀ n ω, Measurable (fZ n ω)) ∧
      (∀ n ω z, 0 ≤ fZ n ω z) ∧
      (∀ n ω, ∫ z, fZ n ω z ∂volume = 1) ∧
      (∀ n ω, Integrable (fun z ↦ ‖z‖ ^ ((1 : ℕ) * (1 + (1 : ℝ))) * fZ n ω z) volume) ∧
      (∀ n, r n + 1 ≤
        ∫ ω, (∫ z in {z : EuclideanSpace ℝ (Fin 1) | r n < ‖z‖},
          ‖z‖ ^ (1 : ℝ) * fZ n ω z ∂volume) ∂(P₀ n)) ∧
      ¬ (∀ᶠ n in atTop,
        ∫ ω, (∫ z in {z : EuclideanSpace ℝ (Fin 1) | r n < ‖z‖},
          ‖z‖ ^ (1 : ℝ) * fZ n ω z ∂volume) ∂(P₀ n) < 1 / 2) := by
  intro r P₀ fZ
  have hr_tendsto : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hfZ_joint : ∀ n, Measurable (Function.uncurry (fZ n)) := fun n ↦
    Measurable.indicator (by fun_prop)
      (measurableSet_Icc.preimage
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp measurable_snd))
  have hfZ_meas : ∀ n ω, Measurable (fZ n ω) := fun n ω ↦
    Measurable.indicator (by fun_prop) (measurableSet_Icc.preimage (by fun_prop))
  have h_dens_int_one : ∀ n ω, ∫ z, fZ n ω z ∂volume = 1 := by
    intro n ω
    have hrn : 0 < r n + 1 := by dsimp only [r]; positivity
    let g : ℝ → ℝ := (Set.Icc (r n + 1) (3 * (r n + 1))).indicator
      (fun _ ↦ (1 : ℝ) / (2 * (r n + 1)))
    rw [show fZ n ω = fun z ↦ g (finOneMeasEquiv z) from rfl,
      measurePreserving_finOneMeasEquiv.integral_comp' g]
    dsimp only [g]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      show 3 * (r n + 1) - (r n + 1) = 2 * (r n + 1) by ring]
    exact mul_one_div_cancel (by positivity)
  have h_dens_integrable : ∀ n ω, Integrable (fZ n ω) volume := by
    intro n ω
    let g : ℝ → ℝ := (Set.Icc (r n + 1) (3 * (r n + 1))).indicator
      (fun _ ↦ (1 : ℝ) / (2 * (r n + 1)))
    rw [show fZ n ω = g ∘ finOneMeasEquiv from rfl,
      measurePreserving_finOneMeasEquiv.integrable_comp_emb finOneMeasEquiv.measurableEmbedding]
    have hfin : volume (Set.Icc (r n + 1) (3 * (r n + 1))) < ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    exact (integrableOn_const (hs := hfin.ne)).integrable_indicator measurableSet_Icc
  have h_mom2_int : ∀ n ω,
      Integrable (fun z ↦ ‖z‖ ^ ((1 : ℕ) * (1 + (1 : ℝ))) * fZ n ω z) volume := by
    intro n ω
    rw [show ((1 : ℕ) * (1 + (1 : ℝ))) = 2 by norm_num]
    have haesm : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 1) ↦
        ‖z‖ ^ (2 : ℝ) * fZ n ω z) volume :=
      ((continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num)).measurable.mul
        (hfZ_meas n ω)).aestronglyMeasurable
    refine ((h_dens_integrable n ω).const_mul (9 * (r n + 1) ^ 2)).mono'
      haesm (ae_of_all _ fun z ↦ ?_)
    have hnn : 0 ≤ ‖z‖ ^ (2 : ℝ) * fZ n ω z := mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _)
      (indicator_nonneg (fun _ _ ↦ by dsimp only [r]; positivity) (z.ofLp 0))
    have hrpow2 : ‖z‖ ^ (2 : ℝ) = (z.ofLp 0) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, finOne_norm_sq]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, hrpow2]
    by_cases hz : z.ofLp 0 ∈ Set.Icc (r n + 1) (3 * (r n + 1))
    · rw [Set.mem_Icc] at hz
      have hrn : 0 ≤ r n + 1 := by dsimp only [r]; positivity
      exact mul_le_mul_of_nonneg_right (by nlinarith)
        (indicator_nonneg (fun _ _ ↦ by dsimp only [r]; positivity) (z.ofLp 0))
    · simp [fZ, indicator_of_notMem hz]
  have h_tail_lower : ∀ n, r n + 1 ≤
      ∫ ω, (∫ z in {z : EuclideanSpace ℝ (Fin 1) | r n < ‖z‖},
        ‖z‖ ^ (1 : ℝ) * fZ n ω z ∂volume) ∂(P₀ n) := by
    intro n
    dsimp only [P₀]
    rw [integral_dirac]
    set S : Set (EuclideanSpace ℝ (Fin 1)) :=
      {z : EuclideanSpace ℝ (Fin 1) | z.ofLp 0 ∈ Set.Icc (r n + 1) (3 * (r n + 1))}
    have hS_meas : MeasurableSet S := measurableSet_Icc.preimage (by fun_prop)
    have hS_sub : S ⊆ {z : EuclideanSpace ℝ (Fin 1) | r n < ‖z‖} := by
      intro z hz
      rw [mem_ofPred_eq, Set.mem_Icc] at hz
      rw [mem_ofPred_eq, finOne_norm_eq_abs]
      have hrn : 0 ≤ r n + 1 := by dsimp only [r]; positivity
      rw [abs_of_nonneg (by linarith)]; linarith
    have haesm_tail : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 1) ↦
        ‖z‖ ^ (1 : ℝ) * fZ n PUnit.unit z)
        (volume.restrict {z : EuclideanSpace ℝ (Fin 1) | r n < ‖z‖}) :=
      ((continuous_norm.rpow_const fun _ ↦ Or.inr zero_le_one).measurable.mul
        (hfZ_meas n PUnit.unit)).aestronglyMeasurable
    have h_tail_int : IntegrableOn (fun z ↦ ‖z‖ ^ (1 : ℝ) * fZ n PUnit.unit z)
        {z : EuclideanSpace ℝ (Fin 1) | r n < ‖z‖} volume := by
      refine ((h_dens_integrable n PUnit.unit).const_mul (3 * (r n + 1))).integrableOn.mono'
        haesm_tail (ae_of_all _ fun z ↦ ?_)
      have hnn : 0 ≤ ‖z‖ ^ (1 : ℝ) * fZ n PUnit.unit z :=
        mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _)
          (indicator_nonneg (fun _ _ ↦ by dsimp only [r]; positivity) (z.ofLp 0))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.rpow_one, finOne_norm_eq_abs]
      by_cases hz : z.ofLp 0 ∈ Set.Icc (r n + 1) (3 * (r n + 1))
      · rw [Set.mem_Icc] at hz
        have hrn : 0 ≤ r n + 1 := by dsimp only [r]; positivity
        rw [abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_right hz.2
          (indicator_nonneg (fun _ _ ↦ by dsimp only [r]; positivity) (z.ofLp 0))
      · have h0 : fZ n PUnit.unit z = 0 := by simp [fZ, indicator_of_notMem hz]
        rw [h0, mul_zero, mul_zero]
    have h_S_int : IntegrableOn (fun z ↦ (r n + 1) * fZ n PUnit.unit z) S volume :=
      ((h_dens_integrable n PUnit.unit).const_mul (r n + 1)).integrableOn
    calc
      r n + 1 = (r n + 1) * ∫ z, fZ n PUnit.unit z ∂volume := by
        rw [h_dens_int_one n PUnit.unit, mul_one]
      _ = ∫ z, (r n + 1) * fZ n PUnit.unit z ∂volume := (integral_const_mul _ _).symm
      _ = ∫ z in S, (r n + 1) * fZ n PUnit.unit z ∂volume := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero
          (f := fun z ↦ (r n + 1) * fZ n PUnit.unit z) fun z hz ↦ ?_
        have hz' : z.ofLp 0 ∉ Set.Icc (r n + 1) (3 * (r n + 1)) := hz
        simp [fZ, indicator_of_notMem hz']
      _ ≤ ∫ z in S, ‖z‖ ^ (1 : ℝ) * fZ n PUnit.unit z ∂volume := by
        refine setIntegral_mono_on h_S_int (h_tail_int.mono_set hS_sub) hS_meas fun z hz ↦ ?_
        rw [mem_ofPred_eq, Set.mem_Icc] at hz
        have hrn : 0 ≤ r n + 1 := by dsimp only [r]; positivity
        rw [Real.rpow_one, finOne_norm_eq_abs, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_right hz.1
          (indicator_nonneg (fun _ _ ↦ by dsimp only [r]; positivity) (z.ofLp 0))
      _ ≤ ∫ z in {z : EuclideanSpace ℝ (Fin 1) | r n < ‖z‖},
            ‖z‖ ^ (1 : ℝ) * fZ n PUnit.unit z ∂volume := by
        refine setIntegral_mono_set h_tail_int
          (ae_of_all _ fun z ↦ ?_) (Eventually.of_forall hS_sub)
        exact mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _)
          (indicator_nonneg (fun _ _ ↦ by dsimp only [r]; positivity) (z.ofLp 0))
  refine ⟨hr_tendsto, hfZ_joint, hfZ_meas,
    fun n ω z ↦ indicator_nonneg (fun _ _ ↦ by dsimp only [r]; positivity) (z.ofLp 0),
    h_dens_int_one, h_mom2_int, h_tail_lower, ?_⟩
  intro h_ev
  obtain ⟨n, hn⟩ := h_ev.exists
  have h1 := h_tail_lower n
  have hrn : (1 : ℝ) ≤ r n + 1 := by dsimp only [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith

end ErrataCounterexamples

end Papers.arxiv_2310_07900
