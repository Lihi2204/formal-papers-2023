module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Baur, Benedikt Fesl, Wolfgang
   Utschick, "Leveraging Variational Autoencoders for Parameterized MMSE Estimation",
   arXiv:2307.05352 (v3), https://arxiv.org/abs/2307.05352, DOI:
   https://doi.org/10.1109/TSP.2024.3439097. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
public import TauCeti.Probability.Moments.Covariance

/-!
# Core Definitions for VAE-Parameterized MMSE Estimation

Shared definitions and evaluation lemmas for `arXiv:2307.05352v3` (*Leveraging Variational
Autoencoders for Parameterized MMSE Estimation* by Michael Baur, Benedikt Fesl, and Wolfgang
Utschick), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` probability, matrix, and
information-theoretic carriers.

## Main declarations

- `Papers.arxiv_2307_05352.linearObservation`, `Papers.arxiv_2307_05352.bayesianMse`,
  `Papers.arxiv_2307_05352.marginalObsDensity`, `Papers.arxiv_2307_05352.bayesPosteriorMean`:
  linear inverse problem, Bayesian mean squared error, and Bayes' rule conditional mean integral.
- `Papers.arxiv_2307_05352.complexGaussianEuclidean`,
  `Papers.arxiv_2307_05352.cgDecoderKernel`, `Papers.arxiv_2307_05352.cgMarginalDensity`,
  `Papers.arxiv_2307_05352.cgPosteriorDensity`, `Papers.arxiv_2307_05352.vaeElbo`,
  `Papers.arxiv_2307_05352.latentPriorMeasure`,
  `Papers.arxiv_2307_05352.variationalEncoderMeasure`,
  `Papers.arxiv_2307_05352.reparameterizeLatent`,
  `Papers.arxiv_2307_05352.negDecoderLogLikelihood`,
  `Papers.arxiv_2307_05352.analyticEncoderKL`: conditionally Gaussian VAE likelihood, posterior,
  ELBO, reparameterization map, and closed-form Gaussian likelihood/KL expressions.
- `Papers.arxiv_2307_05352.condLmmseGain`, `Papers.arxiv_2307_05352.condLmmse`,
  `Papers.arxiv_2307_05352.condLmmseInfo`, `Papers.arxiv_2307_05352.vaeVariationalEstimator`,
  `Papers.arxiv_2307_05352.mcVaeEstimator`, `Papers.arxiv_2307_05352.mapVaeEstimator`,
  `Papers.arxiv_2307_05352.vaeGenieEstimator`, `Papers.arxiv_2307_05352.vaeRealObsMean`,
  `Papers.arxiv_2307_05352.vaeRealObsCov`: conditional LMMSE and VAE-based estimators.
- `Papers.arxiv_2307_05352.smallestEigenvalue`, `Papers.arxiv_2307_05352.snrFactorC1`,
  `Papers.arxiv_2307_05352.snrFactorC2`, `Papers.arxiv_2307_05352.posteriorLatentMean`,
  `Papers.arxiv_2307_05352.posteriorLatentCov`: spectral, SNR, and posterior-moment quantities
  appearing in the MAP-VAE error bound.
- `Papers.arxiv_2307_05352.spectralCov`, `Papers.arxiv_2307_05352.circulantDftCov`,
  `Papers.arxiv_2307_05352.kroneckerDftMatrix`, `Papers.arxiv_2307_05352.blockCirculantDftCov`,
  `Papers.arxiv_2307_05352.diagNegDecoderLogLikelihood`,
  `Papers.arxiv_2307_05352.vaeNoisyBatchLoss`, `Papers.arxiv_2307_05352.vaeGenieBatchLoss`,
  `Papers.arxiv_2307_05352.vaeRealBatchLoss`, `Papers.arxiv_2307_05352.ulaSteeringVec`,
  `Papers.arxiv_2307_05352.spatialCovMatrix`, `Papers.arxiv_2307_05352.multipathChannelMatrix`,
  `Papers.arxiv_2307_05352.genieCovEstimator`, `Papers.arxiv_2307_05352.sampleCovMatrix`,
  `Papers.arxiv_2307_05352.globalCovEstimator`, `Papers.arxiv_2307_05352.lsEstimator`:
  structured DFT/Kronecker covariances, training objectives, channel models, and baselines.

## Source correspondence

- `content/system.tex` (`\label{eq:system-inv_prob}`–`\label{eq:vae-kl}`): linear observation
  model, Bayesian MSE, Bayes' rule conditional mean, CG VAE model, ELBO, and closed-form KL.
- `content/model.tex` (`\label{eq:lmmse-vae}`–`\label{eq:c1_c2_exp}`): conditional LMMSE,
  Monte Carlo and MAP-VAE estimators, circulant DFT covariance, estimator variants, and SNR
  factors.
- `content/practical.tex` (`\label{eq:system-mimo}`–`\label{eq:global-cov}`): MIMO pilot model,
  block-circulant Kronecker-DFT covariance,
  per-sample training objectives, 3GPP ULA spatial covariance, multipath model, and baselines.
- `content/app.tex`: information-form Gaussian conditional mean.

## Formalization Notes

None in definitions; statement discrepancies in compiled theorems/equations are documented in
`README.md#formalization-notes` and proved in `CmeBound.lean` and `ChannelEstimation.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05352

open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix Kronecker

/-! ### 1. Complex Euclidean Gaussian Carrier & Linear Signal Model -/

/-- Proper circularly-symmetric complex Gaussian law on `EuclideanSpace ℂ ι` with mean `m` and
complex covariance matrix `C`, pushed forward from
`TauCeti.Probability.properComplexGaussianMeasure` via `WithLp.toLp 2`. -/
def complexGaussianEuclidean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℂ ι) (C : Matrix ι ι ℂ) : Measure (EuclideanSpace ℂ ι) :=
  (properComplexGaussianMeasure m.ofLp C).map (WithLp.toLp 2)

theorem complexGaussianEuclidean_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℂ ι) (C : Matrix ι ι ℂ) :
    complexGaussianEuclidean m C =
      (properComplexGaussianMeasure m.ofLp C).map (WithLp.toLp 2) := by
  rfl

/-- `complexGaussianEuclidean m C` is a probability measure for all `(m, C)`. -/
instance instIsProbabilityMeasureComplexGaussianEuclidean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℂ ι) (C : Matrix ι ι ℂ) :
    IsProbabilityMeasure (complexGaussianEuclidean m C) := by
  have hmeas : Measurable (WithLp.toLp 2 : (ι → ℂ) → EuclideanSpace ℂ ι) :=
    (EuclideanSpace.equiv ι ℂ).symm.continuous.measurable
  exact ⟨by rw [complexGaussianEuclidean_def, Measure.map_apply hmeas MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Conditionally Gaussian decoder Markov kernel `z ↦ N_ℂ(μ_θ(z), C_θ(z))` on
`EuclideanSpace ℂ ι`, falling back to the Dirac kernel at `0` if `(μ_θ, C_θ)` is not measurable. -/
def cgDecoderKernel {κ ι : Type*} [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ) :
    Kernel κ (EuclideanSpace ℂ ι) := by
  classical
  exact if h : Measurable μ_θ ∧ Measurable C_θ then
    { toFun := fun z ↦ complexGaussianEuclidean (μ_θ z) (C_θ z)
      measurable' := by
        have hmeas_toLp : Measurable (WithLp.toLp 2 : (ι → ℂ) → EuclideanSpace ℂ ι) :=
          (EuclideanSpace.equiv ι ℂ).symm.continuous.measurable
        have hmeas_ofLp : Measurable fun z : κ ↦ (μ_θ z).ofLp :=
          (EuclideanSpace.equiv ι ℂ).continuous.measurable.comp h.1
        have hmeas_mat : Measurable fun z : κ ↦ fun i j : ι ↦ C_θ z i j := h.2
        exact (Measure.measurable_map _ hmeas_toLp).comp
          (measurable_properComplexGaussianMeasure.comp (hmeas_ofLp.prodMk hmeas_mat)) }
  else
    Kernel.const κ (Measure.dirac 0)

/-- The conditionally Gaussian decoder kernel is a Markov kernel for all parameter maps. -/
instance instIsMarkovKernelCgDecoderKernel {κ ι : Type*} [MeasurableSpace κ]
    [Fintype ι] [DecidableEq ι] (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ) :
    IsMarkovKernel (cgDecoderKernel μ_θ C_θ) := by
  classical
  unfold cgDecoderKernel
  split_ifs with h
  · refine ⟨fun z ↦ ?_⟩
    change IsProbabilityMeasure (complexGaussianEuclidean (μ_θ z) (C_θ z))
    infer_instance
  · infer_instance

/-- Pointwise evaluation of `cgDecoderKernel` under measurable decoder parameter maps. -/
theorem cgDecoderKernel_apply {κ ι : Type*} [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    {μ_θ : κ → EuclideanSpace ℂ ι} {C_θ : κ → Matrix ι ι ℂ}
    (hμ : Measurable μ_θ) (hC : Measurable C_θ) (z : κ) :
    cgDecoderKernel μ_θ C_θ z = complexGaussianEuclidean (μ_θ z) (C_θ z) := by
  classical
  simp [cgDecoderKernel, hμ, hC]
  rfl

/-- Linear inverse observation map `y = A h + n` on complex Euclidean spaces
(`eq:system-inv_prob`). -/
def linearObservation {ν ι : Type*} [Fintype ι]
    (A : Matrix ν ι ℂ) (h : EuclideanSpace ℂ ι) (n : EuclideanSpace ℂ ν) :
    EuclideanSpace ℂ ν :=
  WithLp.toLp 2 (A *ᵥ h.ofLp + n.ofLp)

theorem linearObservation_def {ν ι : Type*} [Fintype ι]
    (A : Matrix ν ι ℂ) (h : EuclideanSpace ℂ ι) (n : EuclideanSpace ℂ ν) :
    linearObservation A h n = WithLp.toLp 2 (A *ᵥ h.ofLp + n.ofLp) := by
  rfl

@[simp]
theorem linearObservation_ofLp {ν ι : Type*} [Fintype ι]
    (A : Matrix ν ι ℂ) (h : EuclideanSpace ℂ ι) (n : EuclideanSpace ℂ ν) :
    (linearObservation A h n).ofLp = A *ᵥ h.ofLp + n.ofLp := by
  rfl

@[simp]
theorem linearObservation_apply {ν ι : Type*} [Fintype ι]
    (A : Matrix ν ι ℂ) (h : EuclideanSpace ℂ ι) (n : EuclideanSpace ℂ ν) (i : ν) :
    (linearObservation A h n).ofLp i = (A *ᵥ h.ofLp) i + n.ofLp i := by
  rfl

/-- Bayesian mean squared error `E[‖h - hHat‖₂²]` on `EuclideanSpace ℂ ι` (`eq:bmse`). -/
def bayesianMse {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (h hHat : Ω → EuclideanSpace ℂ ι) : ℝ :=
  ∫ ω, ‖h ω - hHat ω‖ ^ 2 ∂P

theorem bayesianMse_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (h hHat : Ω → EuclideanSpace ℂ ι) :
    bayesianMse P h hHat = ∫ ω, ‖h ω - hHat ω‖ ^ 2 ∂P := by
  rfl

/-- Marginal observation density `p(y) = ∫ p_n(y - A h) p(h) dh` for `y = A h + n`. -/
def marginalObsDensity {ν ι : Type*} [Fintype ι]
    (A : Matrix ν ι ℂ) (p_h : (ι → ℂ) → ℝ) (p_n : (ν → ℂ) → ℝ) (y : ν → ℂ) : ℝ :=
  ∫ h, p_n (y - A *ᵥ h) * p_h h

theorem marginalObsDensity_def {ν ι : Type*} [Fintype ι]
    (A : Matrix ν ι ℂ) (p_h : (ι → ℂ) → ℝ) (p_n : (ν → ℂ) → ℝ) (y : ν → ℂ) :
    marginalObsDensity A p_h p_n y = ∫ h, p_n (y - A *ᵥ h) * p_h h := by
  rfl

/-- Bayes' rule integral expression `∫ h (p_n(y - A h) p(h) / p(y)) dh` for the conditional mean
estimator (`eq:cme-bayes`). -/
def bayesPosteriorMean {ν ι : Type*} [Fintype ι]
    (A : Matrix ν ι ℂ) (p_h : (ι → ℂ) → ℝ) (p_n : (ν → ℂ) → ℝ) (y : ν → ℂ) : ι → ℂ :=
  ∫ h, ((p_n (y - A *ᵥ h) * p_h h / marginalObsDensity A p_h p_n y : ℝ) : ℂ) • h

theorem bayesPosteriorMean_def {ν ι : Type*} [Fintype ι]
    (A : Matrix ν ι ℂ) (p_h : (ι → ℂ) → ℝ) (p_n : (ν → ℂ) → ℝ) (y : ν → ℂ) :
    bayesPosteriorMean A p_h p_n y =
      ∫ h, ((p_n (y - A *ᵥ h) * p_h h / marginalObsDensity A p_h p_n y : ℝ) : ℂ) • h := by
  rfl

/-! ### 2. Conditionally Gaussian VAE Model, ELBO & Analytic KL -/

/-- Marginal likelihood density `p_θ(h) = ∫ p_θ(h | z) dp(z)` of the conditionally Gaussian VAE
model (`eq:p_h`). -/
def cgMarginalDensity {κ ι : Type*} [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (p_z : Measure κ) (μ_θ : κ → ι → ℂ) (C_θ : κ → Matrix ι ι ℂ) (h : ι → ℂ) : ℝ :=
  ∫ z, properComplexGaussianPDFReal (μ_θ z) (C_θ z) h ∂p_z

theorem cgMarginalDensity_def {κ ι : Type*} [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (p_z : Measure κ) (μ_θ : κ → ι → ℂ) (C_θ : κ → Matrix ι ι ℂ) (h : ι → ℂ) :
    cgMarginalDensity p_z μ_θ C_θ h =
      ∫ z, properComplexGaussianPDFReal (μ_θ z) (C_θ z) h ∂p_z := by
  rfl

/-- Posterior Radon-Nikodym density `p_θ(z | h) / p(z) = p_θ(h | z) / ∫ p_θ(h | z') dp(z')`
with respect to the latent prior measure `p_z` (`eq:posterior`). -/
def cgPosteriorDensity {κ ι : Type*} [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (p_z : Measure κ) (μ_θ : κ → ι → ℂ) (C_θ : κ → Matrix ι ι ℂ) (h : ι → ℂ) (z : κ) : ℝ :=
  properComplexGaussianPDFReal (μ_θ z) (C_θ z) h / cgMarginalDensity p_z μ_θ C_θ h

theorem cgPosteriorDensity_def {κ ι : Type*} [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (p_z : Measure κ) (μ_θ : κ → ι → ℂ) (C_θ : κ → Matrix ι ι ℂ) (h : ι → ℂ) (z : κ) :
    cgPosteriorDensity p_z μ_θ C_θ h z =
      properComplexGaussianPDFReal (μ_θ z) (C_θ z) h / cgMarginalDensity p_z μ_θ C_θ h := by
  rfl

/-- Posterior latent measure `p_θ(· | h)` defined via `withDensity` against `p_z`
(`eq:posterior`). -/
def cgPosteriorMeasure {κ ι : Type*} [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (p_z : Measure κ) (μ_θ : κ → ι → ℂ) (C_θ : κ → Matrix ι ι ℂ) (h : ι → ℂ) : Measure κ :=
  p_z.withDensity fun z ↦ ENNReal.ofReal (cgPosteriorDensity p_z μ_θ C_θ h z)

theorem cgPosteriorMeasure_def {κ ι : Type*} [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (p_z : Measure κ) (μ_θ : κ → ι → ℂ) (C_θ : κ → Matrix ι ι ℂ) (h : ι → ℂ) :
    cgPosteriorMeasure p_z μ_θ C_θ h =
      p_z.withDensity fun z ↦ ENNReal.ofReal (cgPosteriorDensity p_z μ_θ C_θ h z) := by
  rfl

/-- Evidence lower bound `L_{θ,φ}(h) = E_q[log p_θ(h | z)] - D_KL(q ‖ p_z)` (`eq:vae`). -/
def vaeElbo {κ ι : Type*} [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (q p_z : Measure κ) (μ_θ : κ → ι → ℂ) (C_θ : κ → Matrix ι ι ℂ) (h : ι → ℂ) : ℝ :=
  (∫ z, Real.log (properComplexGaussianPDFReal (μ_θ z) (C_θ z) h) ∂q) - (klDiv q p_z).toReal

theorem vaeElbo_def {κ ι : Type*} [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]
    (q p_z : Measure κ) (μ_θ : κ → ι → ℂ) (C_θ : κ → Matrix ι ι ℂ) (h : ι → ℂ) :
    vaeElbo q p_z μ_θ C_θ h =
      (∫ z, Real.log (properComplexGaussianPDFReal (μ_θ z) (C_θ z) h) ∂q) -
        (klDiv q p_z).toReal := by
  rfl

/-- Standard isotropic real Gaussian prior `p(z) = N(0, I)` on `EuclideanSpace ℝ κ` (`eq:prior`). -/
def latentPriorMeasure (κ : Type*) [Fintype κ] [DecidableEq κ] : Measure (EuclideanSpace ℝ κ) :=
  multivariateGaussian 0 1

theorem latentPriorMeasure_def (κ : Type*) [Fintype κ] [DecidableEq κ] :
    latentPriorMeasure κ = multivariateGaussian 0 1 := by
  rfl

/-- Diagonal-covariance real Gaussian encoder `q_φ(z | y) = N(μ_φ(y), diag(σ_φ²(y)))`
(`eq:q_phi`). -/
def variationalEncoderMeasure {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ_φ : EuclideanSpace ℝ κ) (σ_φ : κ → ℝ) : Measure (EuclideanSpace ℝ κ) :=
  multivariateGaussian μ_φ (Matrix.diagonal fun i ↦ σ_φ i ^ 2)

theorem variationalEncoderMeasure_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ_φ : EuclideanSpace ℝ κ) (σ_φ : κ → ℝ) :
    variationalEncoderMeasure μ_φ σ_φ =
      multivariateGaussian μ_φ (Matrix.diagonal fun i ↦ σ_φ i ^ 2) := by
  rfl

/-- Reparameterization map `z = μ_φ(y) + σ_φ(y) ⊙ ε` (`content/system.tex:134`). -/
def reparameterizeLatent {κ : Type*}
    (μ_φ : EuclideanSpace ℝ κ) (σ_φ : κ → ℝ) (ε : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun i ↦ μ_φ.ofLp i + σ_φ i * ε.ofLp i

theorem reparameterizeLatent_def {κ : Type*}
    (μ_φ : EuclideanSpace ℝ κ) (σ_φ : κ → ℝ) (ε : EuclideanSpace ℝ κ) :
    reparameterizeLatent μ_φ σ_φ ε = WithLp.toLp 2 fun i ↦ μ_φ.ofLp i + σ_φ i * ε.ofLp i := by
  rfl

@[simp]
theorem reparameterizeLatent_ofLp_apply {κ : Type*}
    (μ_φ : EuclideanSpace ℝ κ) (σ_φ : κ → ℝ) (ε : EuclideanSpace ℝ κ) (i : κ) :
    (reparameterizeLatent μ_φ σ_φ ε).ofLp i = μ_φ.ofLp i + σ_φ i * ε.ofLp i := by
  rfl

/-- Single-sample negative complex Gaussian decoder log-likelihood
`log det(π C_θ(z̃)) + (h - μ_θ(z̃))ᴴ C_θ(z̃)⁻¹ (h - μ_θ(z̃))` (`eq:vae-dec-like`). -/
def negDecoderLogLikelihood {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℂ) (C : Matrix ι ι ℂ) (h : ι → ℂ) : ℝ :=
  Real.log (((Real.pi : ℂ) • C).det.re) + (star (h - μ) ⬝ᵥ (C⁻¹ *ᵥ (h - μ))).re

theorem negDecoderLogLikelihood_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℂ) (C : Matrix ι ι ℂ) (h : ι → ℂ) :
    negDecoderLogLikelihood μ C h =
      Real.log (((Real.pi : ℂ) • C).det.re) + (star (h - μ) ⬝ᵥ (C⁻¹ *ᵥ (h - μ))).re := by
  rfl

/-- Closed-form KL divergence `2⁻¹ (∑_i (-log σ_i² + μ_i² + σ_i²) - N_L)` between
`N(μ_φ, diag(σ_φ²))` and `N(0, I)` (`eq:vae-kl`). -/
def analyticEncoderKL {κ : Type*} [Fintype κ]
    (μ_φ : EuclideanSpace ℝ κ) (σ_φ : κ → ℝ) : ℝ :=
  (2⁻¹ : ℝ) *
    ((∑ i : κ, (-Real.log (σ_φ i ^ 2) + μ_φ.ofLp i ^ 2 + σ_φ i ^ 2)) - Fintype.card κ)

theorem analyticEncoderKL_def {κ : Type*} [Fintype κ]
    (μ_φ : EuclideanSpace ℝ κ) (σ_φ : κ → ℝ) :
    analyticEncoderKL μ_φ σ_φ =
      (2⁻¹ : ℝ) *
        ((∑ i : κ, (-Real.log (σ_φ i ^ 2) + μ_φ.ofLp i ^ 2 + σ_φ i ^ 2)) - Fintype.card κ) := by
  rfl

/-! ### 3. Conditional LMMSE, Sample-Average & MAP-VAE Estimators -/

/-- Wiener / LMMSE gain matrix `C Aᴴ (A C Aᴴ + S_n)⁻¹` (`eq:lmmse-vae`). -/
def condLmmseGain {ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (C : Matrix ι ι ℂ) (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) : Matrix ι ν ℂ :=
  C * Aᴴ * (A * C * Aᴴ + S_n)⁻¹

theorem condLmmseGain_def {ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (C : Matrix ι ι ℂ) (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) :
    condLmmseGain C A S_n = C * Aᴴ * (A * C * Aᴴ + S_n)⁻¹ := by
  rfl

/-- Conditional LMMSE estimator
`t_θ(z, y) = μ_θ(z) + C_θ(z) Aᴴ (A C_θ(z) Aᴴ + S_n)⁻¹ (y - A μ_θ(z))`
on `EuclideanSpace ℂ ι` (`eq:lmmse-vae`). -/
def condLmmse {κ ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (z : κ) (y : EuclideanSpace ℂ ν) :
    EuclideanSpace ℂ ι :=
  μ_θ z + WithLp.toLp 2 (condLmmseGain (C_θ z) A S_n *ᵥ (y.ofLp - A *ᵥ (μ_θ z).ofLp))

theorem condLmmse_def {κ ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (z : κ) (y : EuclideanSpace ℂ ν) :
    condLmmse μ_θ C_θ A S_n z y =
      μ_θ z + WithLp.toLp 2 (condLmmseGain (C_θ z) A S_n *ᵥ (y.ofLp - A *ᵥ (μ_θ z).ofLp)) := by
  rfl

@[simp]
theorem condLmmse_ofLp {κ ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (z : κ) (y : EuclideanSpace ℂ ν) :
    (condLmmse μ_θ C_θ A S_n z y).ofLp =
      (μ_θ z).ofLp + condLmmseGain (C_θ z) A S_n *ᵥ (y.ofLp - A *ᵥ (μ_θ z).ofLp) := by
  rfl

/-- Information-form Gaussian conditional mean
`μ_θ(z) + (Aᴴ S_n⁻¹ A + C_θ(z)⁻¹)⁻¹ Aᴴ S_n⁻¹ (y - A μ_θ(z))` (`eq:app-lmmse-init`). -/
def condLmmseInfo {κ ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν] [DecidableEq ι]
    (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (z : κ) (y : EuclideanSpace ℂ ν) :
    EuclideanSpace ℂ ι :=
  μ_θ z + WithLp.toLp 2
    (((Aᴴ * S_n⁻¹ * A + (C_θ z)⁻¹)⁻¹ * Aᴴ * S_n⁻¹) *ᵥ (y.ofLp - A *ᵥ (μ_θ z).ofLp))

theorem condLmmseInfo_def {κ ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν] [DecidableEq ι]
    (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (z : κ) (y : EuclideanSpace ℂ ν) :
    condLmmseInfo μ_θ C_θ A S_n z y =
      μ_θ z + WithLp.toLp 2
        (((Aᴴ * S_n⁻¹ * A + (C_θ z)⁻¹)⁻¹ * Aᴴ * S_n⁻¹) *ᵥ (y.ofLp - A *ᵥ (μ_θ z).ofLp)) := by
  rfl

@[simp]
theorem condLmmseInfo_ofLp {κ ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν] [DecidableEq ι]
    (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (z : κ) (y : EuclideanSpace ℂ ν) :
    (condLmmseInfo μ_θ C_θ A S_n z y).ofLp =
      (μ_θ z).ofLp +
        ((Aᴴ * S_n⁻¹ * A + (C_θ z)⁻¹)⁻¹ * Aᴴ * S_n⁻¹) *ᵥ (y.ofLp - A *ᵥ (μ_θ z).ofLp) := by
  rfl

/-- Variational posterior expectation estimator `E_{q_φ(·|y)}[t_θ(z, y)]` (`eq:vae-est-q`). -/
def vaeVariationalEstimator {κ ν ι : Type*} [MeasurableSpace κ]
    [Fintype ν] [Fintype ι] [DecidableEq ν]
    (q_φ : EuclideanSpace ℂ ν → Measure κ)
    (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (y : EuclideanSpace ℂ ν) :
    EuclideanSpace ℂ ι :=
  ∫ z, condLmmse μ_θ C_θ A S_n z y ∂(q_φ y)

theorem vaeVariationalEstimator_def {κ ν ι : Type*} [MeasurableSpace κ]
    [Fintype ν] [Fintype ι] [DecidableEq ν]
    (q_φ : EuclideanSpace ℂ ν → Measure κ)
    (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (y : EuclideanSpace ℂ ν) :
    vaeVariationalEstimator q_φ μ_θ C_θ A S_n y =
      ∫ z, condLmmse μ_θ C_θ A S_n z y ∂(q_φ y) := by
  rfl

/-- `K`-sample Monte Carlo VAE estimator `hHat_VAE^(K)(y) = K⁻¹ ∑_{k=1}^K t_θ(z^(k), y)`
(`eq:vae-estimator`). -/
def mcVaeEstimator {κ ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (K : ℕ) (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (zSamples : Fin K → κ) (y : EuclideanSpace ℂ ν) :
    EuclideanSpace ℂ ι :=
  (K : ℝ)⁻¹ • ∑ k : Fin K, condLmmse μ_θ C_θ A S_n (zSamples k) y

theorem mcVaeEstimator_def {κ ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (K : ℕ) (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (zSamples : Fin K → κ) (y : EuclideanSpace ℂ ν) :
    mcVaeEstimator K μ_θ C_θ A S_n zSamples y =
      (K : ℝ)⁻¹ • ∑ k : Fin K, condLmmse μ_θ C_θ A S_n (zSamples k) y := by
  rfl

/-- Single-pass MAP-VAE estimator `hHat_VAE(y) = t_θ(μ_φ(y), y)` (`eq:vae-estimator-mu`),
directly implementing the `VAE-noisy` evaluation rule (`subsec:vae-est-variants`). -/
def mapVaeEstimator {κ ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (μ_φ : EuclideanSpace ℂ ν → κ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (y : EuclideanSpace ℂ ν) :
    EuclideanSpace ℂ ι :=
  condLmmse μ_θ C_θ A S_n (μ_φ y) y

theorem mapVaeEstimator_def {κ ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (μ_φ : EuclideanSpace ℂ ν → κ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (y : EuclideanSpace ℂ ν) :
    mapVaeEstimator μ_θ C_θ μ_φ A S_n y = condLmmse μ_θ C_θ A S_n (μ_φ y) y := by
  rfl

@[simp]
theorem mapVaeEstimator_ofLp {κ ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (μ_φ : EuclideanSpace ℂ ν → κ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (y : EuclideanSpace ℂ ν) :
    (mapVaeEstimator μ_θ C_θ μ_φ A S_n y).ofLp =
      (μ_θ (μ_φ y)).ofLp +
        condLmmseGain (C_θ (μ_φ y)) A S_n *ᵥ (y.ofLp - A *ᵥ (μ_θ (μ_φ y)).ofLp) := by
  rfl

/-- `VAE-genie` evaluation rule (`subsec:vae-est-variants`): the encoder receives noiseless
ground-truth `h`, while `condLmmse` evaluates at noisy observation `y`. -/
def vaeGenieEstimator {κ ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (μ_φ_genie : EuclideanSpace ℂ ι → κ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ)
    (h : EuclideanSpace ℂ ι) (y : EuclideanSpace ℂ ν) :
    EuclideanSpace ℂ ι :=
  condLmmse μ_θ C_θ A S_n (μ_φ_genie h) y

theorem vaeGenieEstimator_def {κ ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (μ_φ_genie : EuclideanSpace ℂ ι → κ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ)
    (h : EuclideanSpace ℂ ι) (y : EuclideanSpace ℂ ν) :
    vaeGenieEstimator μ_θ C_θ μ_φ_genie A S_n h y = condLmmse μ_θ C_θ A S_n (μ_φ_genie h) y := by
  rfl

/-- `VAE-real` conditional observation mean `A μ_θ(z)` (`content/model.tex:144`). -/
def vaeRealObsMean {κ ν ι : Type*} [Fintype ι]
    (A : Matrix ν ι ℂ) (μ_θ : κ → EuclideanSpace ℂ ι) (z : κ) : EuclideanSpace ℂ ν :=
  WithLp.toLp 2 (A *ᵥ (μ_θ z).ofLp)

theorem vaeRealObsMean_def {κ ν ι : Type*} [Fintype ι]
    (A : Matrix ν ι ℂ) (μ_θ : κ → EuclideanSpace ℂ ι) (z : κ) :
    vaeRealObsMean A μ_θ z = WithLp.toLp 2 (A *ᵥ (μ_θ z).ofLp) := by
  rfl

@[simp]
theorem vaeRealObsMean_ofLp {κ ν ι : Type*} [Fintype ι]
    (A : Matrix ν ι ℂ) (μ_θ : κ → EuclideanSpace ℂ ι) (z : κ) :
    (vaeRealObsMean A μ_θ z).ofLp = A *ᵥ (μ_θ z).ofLp := by
  rfl

/-- `VAE-real` conditional observation covariance `A C_θ(z) Aᴴ + S_n` (`content/model.tex:146`). -/
def vaeRealObsCov {κ ν ι : Type*} [Fintype ι]
    (A : Matrix ν ι ℂ) (C_θ : κ → Matrix ι ι ℂ) (S_n : Matrix ν ν ℂ) (z : κ) :
    Matrix ν ν ℂ :=
  A * C_θ z * Aᴴ + S_n

theorem vaeRealObsCov_def {κ ν ι : Type*} [Fintype ι]
    (A : Matrix ν ι ℂ) (C_θ : κ → Matrix ι ι ℂ) (S_n : Matrix ν ν ℂ) (z : κ) :
    vaeRealObsCov A C_θ S_n z = A * C_θ z * Aᴴ + S_n := by
  rfl

/-! ### 4. Spectral, SNR & Posterior-Moment Quantities for the MAP-VAE Error Bound -/

/-- Smallest real eigenvalue `ξ_min` of a Hermitian `ι × ι` matrix on a nonempty index type,
defined as the last entry of `Matrix.IsHermitian.eigenvalues₀` (`content/model.tex:230`). -/
def smallestEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (C : Matrix ι ι ℂ) (hC : C.IsHermitian) : ℝ :=
  hC.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

theorem smallestEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (C : Matrix ι ι ℂ) (hC : C.IsHermitian) :
    smallestEigenvalue C hC =
      hC.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rfl

/-- High-SNR vanishing factor `C_1 = √(E[ς⁴ / (ξ_min(y) + ς²)²])` (`eq:c1_c2_exp`). -/
def snrFactorC1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξMin : Ω → ℝ) (ς : ℝ) : ℝ :=
  Real.sqrt (∫ ω, ς ^ 4 / (ξMin ω + ς ^ 2) ^ 2 ∂P)

theorem snrFactorC1_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξMin : Ω → ℝ) (ς : ℝ) :
    snrFactorC1 P ξMin ς = Real.sqrt (∫ ω, ς ^ 4 / (ξMin ω + ς ^ 2) ^ 2 ∂P) := by
  rfl

/-- Low-SNR vanishing factor `C_2 = √(N / ς²)` (`eq:c1_c2_exp`). -/
def snrFactorC2 (N : ℕ) (ς : ℝ) : ℝ :=
  Real.sqrt ((N : ℝ) / ς ^ 2)

theorem snrFactorC2_def (N : ℕ) (ς : ℝ) :
    snrFactorC2 N ς = Real.sqrt ((N : ℝ) / ς ^ 2) := by
  rfl

/-- Posterior mean `μ_{p_θ(z|y)}(y₀) = ∫ z dp_θ(z | y = y₀)` via Mathlib's regular conditional
distribution `ProbabilityTheory.condDistrib` (`content/app.tex:276`). -/
def posteriorLatentMean {Ω κ β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Fintype κ]
    (z : Ω → EuclideanSpace ℝ κ) (y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] (y₀ : β) :
    EuclideanSpace ℝ κ :=
  ∫ z₀, z₀ ∂(condDistrib z y P y₀)

theorem posteriorLatentMean_def {Ω κ β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Fintype κ]
    (z : Ω → EuclideanSpace ℝ κ) (y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] (y₀ : β) :
    posteriorLatentMean z y P y₀ = ∫ z₀, z₀ ∂(condDistrib z y P y₀) := by
  rfl

/-- Posterior covariance matrix `C_{p_θ(z|y)}(y₀) = Cov_{p_θ(z | y = y₀)}(z)` via
`TauCeti.covMatrix` and `ProbabilityTheory.condDistrib` (`content/app.tex:276`). -/
def posteriorLatentCov {Ω κ β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Fintype κ]
    (z : Ω → EuclideanSpace ℝ κ) (y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] (y₀ : β) :
    Matrix κ κ ℝ :=
  TauCeti.covMatrix (condDistrib z y P y₀)

theorem posteriorLatentCov_def {Ω κ β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Fintype κ]
    (z : Ω → EuclideanSpace ℝ κ) (y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] (y₀ : β) :
    posteriorLatentCov z y P y₀ = TauCeti.covMatrix (condDistrib z y P y₀) := by
  rfl

/-! ### 5. Structured DFT Covariances, MIMO Channel Estimation, Losses & Baselines -/

/-- Unitary spectral covariance parameterization `Qᴴ diag(c) Q` with real profile `c : ι → ℝ`. -/
def spectralCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℂ) (c : ι → ℝ) : Matrix ι ι ℂ :=
  Qᴴ * Matrix.diagonal (fun i ↦ (c i : ℂ)) * Q

theorem spectralCov_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℂ) (c : ι → ℝ) :
    spectralCov Q c = Qᴴ * Matrix.diagonal (fun i ↦ (c i : ℂ)) * Q := by
  rfl

/-- Circulant covariance parameterization `F_Nᴴ diag(c) F_N` via the normalized DFT matrix
`Matrix.dftMatrix N` (`eq:circulant`). -/
def circulantDftCov {N : ℕ} (c : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  spectralCov (Matrix.dftMatrix N) c

theorem circulantDftCov_def {N : ℕ} (c : Fin N → ℝ) :
    circulantDftCov c = (Matrix.dftMatrix N)ᴴ * Matrix.diagonal (fun i ↦ (c i : ℂ)) *
      Matrix.dftMatrix N := by
  rfl

/-- Kronecker-product 2D DFT matrix `Q = F_{N_tx} ⊗ F_{N_rx}` (`content/practical.tex:37`). -/
def kroneckerDftMatrix (Ntx Nrx : ℕ) :
    Matrix (Fin Ntx × Fin Nrx) (Fin Ntx × Fin Nrx) ℂ :=
  Matrix.dftMatrix Ntx ⊗ₖ Matrix.dftMatrix Nrx

theorem kroneckerDftMatrix_def (Ntx Nrx : ℕ) :
    kroneckerDftMatrix Ntx Nrx = Matrix.dftMatrix Ntx ⊗ₖ Matrix.dftMatrix Nrx := by
  rfl

/-- Block-circulant MIMO covariance parameterization `Qᴴ diag(c) Q` with `Q = F_{N_tx} ⊗ F_{N_rx}`
(`eq:block-circ-vae`). -/
def blockCirculantDftCov {Ntx Nrx : ℕ} (c : Fin Ntx × Fin Nrx → ℝ) :
    Matrix (Fin Ntx × Fin Nrx) (Fin Ntx × Fin Nrx) ℂ :=
  spectralCov (kroneckerDftMatrix Ntx Nrx) c

theorem blockCirculantDftCov_def {Ntx Nrx : ℕ} (c : Fin Ntx × Fin Nrx → ℝ) :
    blockCirculantDftCov c = spectralCov (kroneckerDftMatrix Ntx Nrx) c := by
  rfl

/-- Diagonalized negative decoder log-likelihood
`N log π + ∑_i (λ_i |h_{Q,i} - (Q μ)_i|² - log λ_i)` for `h_Q = Q h` and `λ = c⁻¹`
(`eq:dec-like-diag`). -/
def diagNegDecoderLogLikelihood {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℂ) (μ : ι → ℂ) (lam : ι → ℝ) (h : ι → ℂ) : ℝ :=
  (Fintype.card ι : ℝ) * Real.log Real.pi +
    ∑ i : ι, (lam i * ‖(Q *ᵥ h) i - (Q *ᵥ μ) i‖ ^ 2 - Real.log (lam i))

theorem diagNegDecoderLogLikelihood_def {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℂ) (μ : ι → ℂ) (lam : ι → ℝ) (h : ι → ℂ) :
    diagNegDecoderLogLikelihood Q μ lam h =
      (Fintype.card ι : ℝ) * Real.log Real.pi +
        ∑ i : ι, (lam i * ‖(Q *ᵥ h) i - (Q *ᵥ μ) i‖ ^ 2 - Real.log (lam i)) := by
  rfl

/-- Per-sample `VAE-noisy` training objective (omitting additive constants `N log π - N_L / 2`,
`eq:loss_training` and Table I row 2). -/
def vaeNoisyBatchLoss {κ ι : Type*} [Fintype κ] [Fintype ι]
    (Q : Matrix ι ι ℂ) (μ_θ : ι → ℂ) (lam_θ : ι → ℝ)
    (μ_φ : EuclideanSpace ℝ κ) (σ_φ : κ → ℝ) (h : ι → ℂ) : ℝ :=
  (∑ i : ι, (lam_θ i * ‖(Q *ᵥ h) i - (Q *ᵥ μ_θ) i‖ ^ 2 - Real.log (lam_θ i))) +
    ∑ j : κ, (-Real.log (σ_φ j) + (2⁻¹ : ℝ) * (μ_φ.ofLp j ^ 2 + σ_φ j ^ 2))

theorem vaeNoisyBatchLoss_def {κ ι : Type*} [Fintype κ] [Fintype ι]
    (Q : Matrix ι ι ℂ) (μ_θ : ι → ℂ) (lam_θ : ι → ℝ)
    (μ_φ : EuclideanSpace ℝ κ) (σ_φ : κ → ℝ) (h : ι → ℂ) :
    vaeNoisyBatchLoss Q μ_θ lam_θ μ_φ σ_φ h =
      (∑ i : ι, (lam_θ i * ‖(Q *ᵥ h) i - (Q *ᵥ μ_θ) i‖ ^ 2 - Real.log (lam_θ i))) +
        ∑ j : κ, (-Real.log (σ_φ j) + (2⁻¹ : ℝ) * (μ_φ.ofLp j ^ 2 + σ_φ j ^ 2)) := by
  rfl

/-- Per-sample `VAE-genie` training objective (Table I row 1, encoder evaluated at `h`). -/
def vaeGenieBatchLoss {κ ι : Type*} [Fintype κ] [Fintype ι]
    (Q : Matrix ι ι ℂ) (μ_θ : ι → ℂ) (lam_θ : ι → ℝ)
    (μ_φ_h : EuclideanSpace ℝ κ) (σ_φ_h : κ → ℝ) (h : ι → ℂ) : ℝ :=
  vaeNoisyBatchLoss Q μ_θ lam_θ μ_φ_h σ_φ_h h

theorem vaeGenieBatchLoss_def {κ ι : Type*} [Fintype κ] [Fintype ι]
    (Q : Matrix ι ι ℂ) (μ_θ : ι → ℂ) (lam_θ : ι → ℝ)
    (μ_φ_h : EuclideanSpace ℝ κ) (σ_φ_h : κ → ℝ) (h : ι → ℂ) :
    vaeGenieBatchLoss Q μ_θ lam_θ μ_φ_h σ_φ_h h =
      vaeNoisyBatchLoss Q μ_θ lam_θ μ_φ_h σ_φ_h h := by
  rfl

/-- Per-sample `VAE-real` training objective (Table I row 3), using `y_Q = Q Aᴴ y` and
`(c_θ + ς² 1)⁻¹` without ground-truth channel access. -/
def vaeRealBatchLoss {κ ι : Type*} [Fintype κ] [Fintype ι]
    (Q A : Matrix ι ι ℂ) (μ_θ : ι → ℂ) (c_θ : ι → ℝ) (ς : ℝ)
    (μ_φ : EuclideanSpace ℝ κ) (σ_φ : κ → ℝ) (y : ι → ℂ) : ℝ :=
  (∑ i : ι, ((c_θ i + ς ^ 2)⁻¹ * ‖(Q *ᵥ (Aᴴ *ᵥ y)) i - (Q *ᵥ μ_θ) i‖ ^ 2 +
      Real.log (c_θ i + ς ^ 2))) +
    ∑ j : κ, (-Real.log (σ_φ j) + (2⁻¹ : ℝ) * (μ_φ.ofLp j ^ 2 + σ_φ j ^ 2))

theorem vaeRealBatchLoss_def {κ ι : Type*} [Fintype κ] [Fintype ι]
    (Q A : Matrix ι ι ℂ) (μ_θ : ι → ℂ) (c_θ : ι → ℝ) (ς : ℝ)
    (μ_φ : EuclideanSpace ℝ κ) (σ_φ : κ → ℝ) (y : ι → ℂ) :
    vaeRealBatchLoss Q A μ_θ c_θ ς μ_φ σ_φ y =
      (∑ i : ι, ((c_θ i + ς ^ 2)⁻¹ * ‖(Q *ᵥ (Aᴴ *ᵥ y)) i - (Q *ᵥ μ_θ) i‖ ^ 2 +
          Real.log (c_θ i + ς ^ 2))) +
        ∑ j : κ, (-Real.log (σ_φ j) + (2⁻¹ : ℝ) * (μ_φ.ofLp j ^ 2 + σ_φ j ^ 2)) := by
  rfl

/-- Half-wavelength uniform linear array (ULA) steering vector
`a(ϑ) = [1, exp(j π sin ϑ), ..., exp(j π (N-1) sin ϑ)]ᴴ` (`content/practical.tex:192`). -/
def ulaSteeringVec (N : ℕ) (ϑ : ℝ) : Fin N → ℂ :=
  fun k ↦ star (Complex.exp (Complex.I * Real.pi * Real.sin ϑ * ((k : ℕ) : ℂ)))

theorem ulaSteeringVec_def (N : ℕ) (ϑ : ℝ) :
    ulaSteeringVec N ϑ =
      fun k : Fin N ↦ star (Complex.exp (Complex.I * Real.pi * Real.sin ϑ * ((k : ℕ) : ℂ))) := by
  rfl

@[simp]
theorem ulaSteeringVec_apply (N : ℕ) (ϑ : ℝ) (k : Fin N) :
    ulaSteeringVec N ϑ k =
      star (Complex.exp (Complex.I * Real.pi * Real.sin ϑ * ((k : ℕ) : ℂ))) := by
  rfl

/-- 3GPP spatial channel covariance matrix `C = ∫_{-π}^{π} g(ϑ) a(ϑ) a(ϑ)ᴴ dϑ` (`eq:ccm-3gpp`). -/
def spatialCovMatrix (N : ℕ) (g : ℝ → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦
    ∫ ϑ in (-Real.pi)..Real.pi, (g ϑ : ℂ) * ulaSteeringVec N ϑ j * star (ulaSteeringVec N ϑ k)

theorem spatialCovMatrix_def (N : ℕ) (g : ℝ → ℝ) :
    spatialCovMatrix N g =
      Matrix.of fun j k ↦
        ∫ ϑ in (-Real.pi)..Real.pi,
          (g ϑ : ℂ) * ulaSteeringVec N ϑ j * star (ulaSteeringVec N ϑ k) := by
  rfl

@[simp]
theorem spatialCovMatrix_apply (N : ℕ) (g : ℝ → ℝ) (j k : Fin N) :
    spatialCovMatrix N g j k =
      ∫ ϑ in (-Real.pi)..Real.pi,
        (g ϑ : ℂ) * ulaSteeringVec N ϑ j * star (ulaSteeringVec N ϑ k) := by
  rfl

/-- Geometric multipath MIMO channel matrix `H = ∑_{ℓ=1}^L G_ℓ exp(-2 π j f_c τ_ℓ)`
(`content/practical.tex:204`). -/
def multipathChannelMatrix {Nrx Ntx : ℕ} (L : ℕ)
    (G : Fin L → Matrix (Fin Nrx) (Fin Ntx) ℂ) (f_c : ℝ) (τ : Fin L → ℝ) :
    Matrix (Fin Nrx) (Fin Ntx) ℂ :=
  ∑ ℓ : Fin L, Complex.exp (-2 * Real.pi * Complex.I * (f_c : ℂ) * (τ ℓ : ℂ)) • G ℓ

theorem multipathChannelMatrix_def {Nrx Ntx : ℕ} (L : ℕ)
    (G : Fin L → Matrix (Fin Nrx) (Fin Ntx) ℂ) (f_c : ℝ) (τ : Fin L → ℝ) :
    multipathChannelMatrix L G f_c τ =
      ∑ ℓ : Fin L, Complex.exp (-2 * Real.pi * Complex.I * (f_c : ℂ) * (τ ℓ : ℂ)) • G ℓ := by
  rfl

/-- Genie-covariance baseline LMMSE estimator `C_δ Aᴴ (A C_δ Aᴴ + S_n)⁻¹ y` (`eq:genie-cov`). -/
def genieCovEstimator {ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (C_δ : Matrix ι ι ℂ) (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ)
    (y : EuclideanSpace ℂ ν) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (condLmmseGain C_δ A S_n *ᵥ y.ofLp)

theorem genieCovEstimator_def {ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (C_δ : Matrix ι ι ℂ) (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ)
    (y : EuclideanSpace ℂ ν) :
    genieCovEstimator C_δ A S_n y = WithLp.toLp 2 (condLmmseGain C_δ A S_n *ᵥ y.ofLp) := by
  rfl

@[simp]
theorem genieCovEstimator_ofLp {ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (C_δ : Matrix ι ι ℂ) (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ)
    (y : EuclideanSpace ℂ ν) :
    (genieCovEstimator C_δ A S_n y).ofLp = condLmmseGain C_δ A S_n *ᵥ y.ofLp := by
  rfl

/-- Empirical sample covariance matrix `C_hat = T_r⁻¹ ∑_{i=1}^{T_r} h_i h_iᴴ`
(`content/practical.tex:233`). -/
def sampleCovMatrix {ι : Type*} (Tr : ℕ) (hTrain : Fin Tr → ι → ℂ) : Matrix ι ι ℂ :=
  ((Tr : ℂ)⁻¹) • ∑ i : Fin Tr, Matrix.vecMulVec (hTrain i) (star (hTrain i))

theorem sampleCovMatrix_def {ι : Type*} (Tr : ℕ) (hTrain : Fin Tr → ι → ℂ) :
    sampleCovMatrix Tr hTrain =
      ((Tr : ℂ)⁻¹) • ∑ i : Fin Tr, Matrix.vecMulVec (hTrain i) (star (hTrain i)) := by
  rfl

/-- Global-covariance baseline LMMSE estimator `C_hat Aᴴ (A C_hat Aᴴ + S_n)⁻¹ y`
(`eq:global-cov`). -/
def globalCovEstimator {ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (Tr : ℕ) (hTrain : Fin Tr → ι → ℂ) (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ)
    (y : EuclideanSpace ℂ ν) : EuclideanSpace ℂ ι :=
  genieCovEstimator (sampleCovMatrix Tr hTrain) A S_n y

theorem globalCovEstimator_def {ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (Tr : ℕ) (hTrain : Fin Tr → ι → ℂ) (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ)
    (y : EuclideanSpace ℂ ν) :
    globalCovEstimator Tr hTrain A S_n y =
      genieCovEstimator (sampleCovMatrix Tr hTrain) A S_n y := by
  rfl

/-- Matched-filter / unitary-pilot least-squares baseline `hHat_LS(y) = Aᴴ y`
(`content/practical.tex:242`). -/
def lsEstimator {ν ι : Type*} [Fintype ν]
    (A : Matrix ν ι ℂ) (y : EuclideanSpace ℂ ν) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (Aᴴ *ᵥ y.ofLp)

theorem lsEstimator_def {ν ι : Type*} [Fintype ν]
    (A : Matrix ν ι ℂ) (y : EuclideanSpace ℂ ν) :
    lsEstimator A y = WithLp.toLp 2 (Aᴴ *ᵥ y.ofLp) := by
  rfl

@[simp]
theorem lsEstimator_ofLp {ν ι : Type*} [Fintype ν]
    (A : Matrix ν ι ℂ) (y : EuclideanSpace ℂ ν) :
    (lsEstimator A y).ofLp = Aᴴ *ᵥ y.ofLp := by
  rfl

end Papers.arxiv_2307_05352
