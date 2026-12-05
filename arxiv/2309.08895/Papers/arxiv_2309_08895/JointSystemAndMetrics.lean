module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Dazhi He, Liang
   Qian, Yin Xu, Meixia Tao, Wenjun Zhang, "CDDM: Channel Denoising Diffusion Models for
   Wireless Semantic Communications", arXiv:2309.08895 (v1), https://arxiv.org/abs/2309.08895.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2309_08895.ChannelModel
public import Papers.arxiv_2309_08895.ConditionalEntropy
public import Papers.arxiv_2309_08895.ForwardDiffusion

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Joint CDDM and JSCC System, Training Losses, and Evaluation Metrics

This module formalizes the joint Channel Denoising Diffusion Model (CDDM) and Joint Source-Channel
Coding (JSCC) semantic communication architecture, its three-stage training objectives, end-to-end
channel-inversion and Lipschitz distortion bounds, image and channel evaluation metrics (MSE, PSNR,
MSSSIM in dB, SNR, and channel bandwidth ratio), noisy channel estimation distribution, linear
diffusion noise schedule, and a concrete non-degenerate intended-domain witness.

## Main declarations

* `Papers.«arxiv-2309.08895».SemanticCodec`, `Papers.«arxiv-2309.08895».jsccDirectRecon`,
  `Papers.«arxiv-2309.08895».jointCDDMJSCC`, and `Papers.«arxiv-2309.08895».awgnJointCDDMJSCC`:
  the joint JSCC encoder/decoder and CDDM noise-predictor architecture and end-to-end Rayleigh and
  AWGN reconstruction pipelines.
* `Papers.«arxiv-2309.08895».rayleighReparamSample_eq_forwardReparam`,
  `Papers.«arxiv-2309.08895».jointCDDMJSCC_reparam_exact`,
  `Papers.«arxiv-2309.08895».awgnJointCDDMJSCC_reparam_exact`, and
  `Papers.«arxiv-2309.08895».jointCDDMJSCC_dist_le`: exact channel-noise elimination under
  KL-matched reverse sampling and end-to-end Lipschitz distortion bounds.
* `Papers.«arxiv-2309.08895».stageOneLossGivenChannel`, `Papers.«arxiv-2309.08895».stageOneLoss`,
  `Papers.«arxiv-2309.08895».stageTwoLossGivenChannel`, `Papers.«arxiv-2309.08895».stageTwoLoss`,
  `Papers.«arxiv-2309.08895».stageThreeLossGivenChannel`, and
  `Papers.«arxiv-2309.08895».stageThreeLoss`: the three-stage training objectives and their
  nonnegativity and exact-recovery properties.
* `Papers.«arxiv-2309.08895».channelBandwidthRatio`, `Papers.«arxiv-2309.08895».meanSquaredError`,
  `Papers.«arxiv-2309.08895».psnr`, `Papers.«arxiv-2309.08895».msssimDb`,
  `Papers.«arxiv-2309.08895».ssimIndex`, `Papers.«arxiv-2309.08895».snrFromNoiseStd`, and
  `Papers.«arxiv-2309.08895».snrDb`: wireless semantic image quality and compression metrics.
* `Papers.«arxiv-2309.08895».channelEstErrorLaw`, `Papers.«arxiv-2309.08895».noisyChannelEstimate`,
  `Papers.«arxiv-2309.08895».noisyChannelEstimate_conditional_law`, and
  `Papers.«arxiv-2309.08895».noisyChannelEstimate_joint_law`: complex Gaussian channel estimation
  error model and its conditional and joint laws.
* `Papers.«arxiv-2309.08895».linearAlphaSchedule`, `Papers.«arxiv-2309.08895».cddmPaperAlpha`,
  `Papers.«arxiv-2309.08895».cifar10MaxStep`, `Papers.«arxiv-2309.08895».div2kMaxStep`, and
  `Papers.«arxiv-2309.08895».intended_domain_nonvacuity_witness`: the linear diffusion schedule and
  concrete non-degenerate intended-domain witness for `k = 2`, `T = 1000`, and `t = 52`.

## Source correspondence

Formalized from `CDDM.tex` (`arXiv:2309.08895v1`), Section IV
(joint CDDM and JSCC system structure and three-stage training algorithm) and Section V (evaluation
metrics, channel estimation error model, and training schedule parameters). All results are proved
under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex
open scoped Matrix MatrixOrder RealInnerProductSpace NNReal ComplexOrder

namespace Papers.arxiv_2309_08895

/-! ### Joint CDDM and JSCC system structure and end-to-end denoising -/

/-- Joint semantic communication codec combining a JSCC encoder `S → ℝ^(2 * k)`, a JSCC
decoder `ℝ^(2 * k) → S`, and a step-indexed CDDM noise predictor `ℝ^(2 * k) → ℕ → ℝ^(2 * k)`. -/
@[ext]
structure SemanticCodec (S : Type*) (k : ℕ) where
  /-- JSCC encoder mapping a source element `s` to `2 * k` real channel symbols. -/
  encode : S → EuclideanSpace ℝ (Fin (2 * k))
  /-- JSCC decoder mapping `2 * k` real symbols to a reconstructed source element. -/
  decode : EuclideanSpace ℝ (Fin (2 * k)) → S
  /-- CDDM noise predictor `\epsilon_\theta(x_t, t)` conditioned on state and step. -/
  noisePred : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k))

/-- Stage-1 baseline JSCC reconstruction without CDDM over a Rayleigh fading channel with
MMSE equalization: `\hat{s} = g_\varphi(y_r)`. -/
def jsccDirectRecon {S : Type*} {k : ℕ} (codec : SemanticCodec S k) (h_c : Fin k → ℂ)
    (σ : ℝ) (s : S) (n_c : Fin k → ℂ) : S :=
  codec.decode (rayleighNormalizedOutput h_c σ (codec.encode s) n_c)

/-- Unfolding formula for `jsccDirectRecon`. -/
theorem jsccDirectRecon_def {S : Type*} {k : ℕ} (codec : SemanticCodec S k) (h_c : Fin k → ℂ)
    (σ : ℝ) (s : S) (n_c : Fin k → ℂ) :
    jsccDirectRecon codec h_c σ s n_c =
      codec.decode (rayleighNormalizedOutput h_c σ (codec.encode s) n_c) :=
  rfl

/-- End-to-end joint CDDM + JSCC reconstruction over a Rayleigh fading channel with MMSE
equalization and `m`-step reverse diffusion sampling:
`\hat{s} = g_\varphi(\mathrm{sampleCDDM}(y_r, m))`. -/
def jointCDDMJSCC {S : Type*} {k : ℕ} (codec : SemanticCodec S k) (h_c : Fin k → ℂ)
    (σ : ℝ) (α : ℕ → ℝ) (m : ℕ) (s : S) (n_c : Fin k → ℂ) : S :=
  codec.decode
    (sampleCDDM α (mmseNoiseMatrix h_c σ) codec.noisePred m
      (rayleighNormalizedOutput h_c σ (codec.encode s) n_c))

/-- Unfolding formula for `jointCDDMJSCC`. -/
theorem jointCDDMJSCC_def {S : Type*} {k : ℕ} (codec : SemanticCodec S k) (h_c : Fin k → ℂ)
    (σ : ℝ) (α : ℕ → ℝ) (m : ℕ) (s : S) (n_c : Fin k → ℂ) :
    jointCDDMJSCC codec h_c σ α m s n_c =
      codec.decode
        (sampleCDDM α (mmseNoiseMatrix h_c σ) codec.noisePred m
          (rayleighNormalizedOutput h_c σ (codec.encode s) n_c)) :=
  rfl

/-- Baseline JSCC reconstruction without CDDM over an AWGN channel. -/
def awgnJsccDirectRecon {S : Type*} {k : ℕ} (codec : SemanticCodec S k) (σ : ℝ) (s : S)
    (n_c : Fin k → ℂ) : S :=
  codec.decode (awgnNormalizedOutput σ (codec.encode s) n_c)

/-- Unfolding formula for `awgnJsccDirectRecon`. -/
theorem awgnJsccDirectRecon_def {S : Type*} {k : ℕ} (codec : SemanticCodec S k) (σ : ℝ) (s : S)
    (n_c : Fin k → ℂ) :
    awgnJsccDirectRecon codec σ s n_c =
      codec.decode (awgnNormalizedOutput σ (codec.encode s) n_c) :=
  rfl

/-- End-to-end joint CDDM + JSCC reconstruction over an AWGN channel (`W_n = I_{2k}`) with
`m`-step reverse diffusion sampling. -/
def awgnJointCDDMJSCC {S : Type*} {k : ℕ} (codec : SemanticCodec S k) (σ : ℝ)
    (α : ℕ → ℝ) (m : ℕ) (s : S) (n_c : Fin k → ℂ) : S :=
  codec.decode
    (sampleCDDM α (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) codec.noisePred m
      (awgnNormalizedOutput σ (codec.encode s) n_c))

/-- Unfolding formula for `awgnJointCDDMJSCC`. -/
theorem awgnJointCDDMJSCC_def {S : Type*} {k : ℕ} (codec : SemanticCodec S k) (σ : ℝ)
    (α : ℕ → ℝ) (m : ℕ) (s : S) (n_c : Fin k → ℂ) :
    awgnJointCDDMJSCC codec σ α m s n_c =
      codec.decode
        (sampleCDDM α (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) codec.noisePred m
          (awgnNormalizedOutput σ (codec.encode s) n_c)) :=
  rfl

/-- Noise-reparameterized Rayleigh received vector
`y_r(\epsilon) = (1 + \sigma^2)^{-1/2} W_s x + (\sigma / (1 + \sigma^2)^{1/2}) W_n \epsilon`. -/
def rayleighReparamSample {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    (x ε : EuclideanSpace ℝ (Fin (2 * k))) : EuclideanSpace ℝ (Fin (2 * k)) :=
  (1 / Real.sqrt (1 + σ ^ 2)) • (mmseSignalMatrix h_c σ).toEuclideanLin x +
    (σ / Real.sqrt (1 + σ ^ 2)) • (mmseNoiseMatrix h_c σ).toEuclideanLin ε

/-- Unfolding formula for `rayleighReparamSample`. -/
theorem rayleighReparamSample_def {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    (x ε : EuclideanSpace ℝ (Fin (2 * k))) :
    rayleighReparamSample h_c σ x ε =
      (1 / Real.sqrt (1 + σ ^ 2)) • (mmseSignalMatrix h_c σ).toEuclideanLin x +
        (σ / Real.sqrt (1 + σ ^ 2)) • (mmseNoiseMatrix h_c σ).toEuclideanLin ε :=
  rfl

/-- Under the KL-matching schedule condition `cumAlpha α m = 1 / (1 + σ^2)` with `0 ≤ σ`, the
reparameterized Rayleigh channel output equals the `m`-step forward diffusion state
`forwardReparam α (mmseNoiseMatrix h_c σ) (initialSource h_c σ x) m ε`. -/
theorem rayleighReparamSample_eq_forwardReparam {k : ℕ} (h_c : Fin k → ℂ) {σ : ℝ} (hσ : 0 ≤ σ)
    (α : ℕ → ℝ) {m : ℕ} (hm : cumAlpha α m = 1 / (1 + σ ^ 2))
    (x ε : EuclideanSpace ℝ (Fin (2 * k))) :
    rayleighReparamSample h_c σ x ε =
      forwardReparam α (mmseNoiseMatrix h_c σ) (initialSource h_c σ x) m ε := by
  have hden : 0 < 1 + σ ^ 2 := by positivity
  have h1 : Real.sqrt (cumAlpha α m) = 1 / Real.sqrt (1 + σ ^ 2) := by
    rw [hm, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h2 : Real.sqrt (1 - cumAlpha α m) = σ / Real.sqrt (1 + σ ^ 2) := by
    rw [hm, show 1 - 1 / (1 + σ ^ 2) = σ ^ 2 / (1 + σ ^ 2) by field_simp [hden.ne']; ring,
      Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ]
  rw [rayleighReparamSample_def, forwardReparam_def, initialSource_def, h1, h2]

/-- Exact Rayleigh channel noise cancellation: when `cumAlpha α m = 1 / (1 + σ^2)` and
`codec.noisePred` recovers `ε` along steps `1, ..., m`, CDDM eliminates the additive channel
noise and reconstructs `codec.decode (initialSource h_c σ (codec.encode s))`. -/
theorem jointCDDMJSCC_reparam_exact {S : Type*} {k : ℕ} (codec : SemanticCodec S k)
    (h_c : Fin k → ℂ) {σ : ℝ} (hσ : 0 ≤ σ) (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i)
    {m : ℕ} (hm : cumAlpha α m = 1 / (1 + σ ^ 2)) (s : S)
    (ε : EuclideanSpace ℝ (Fin (2 * k)))
    (heps : ∀ t ∈ Finset.Icc 1 m,
      codec.noisePred
        (forwardReparam α (mmseNoiseMatrix h_c σ) (initialSource h_c σ (codec.encode s)) t ε) t =
        ε) :
    codec.decode
        (sampleCDDM α (mmseNoiseMatrix h_c σ) codec.noisePred m
          (rayleighReparamSample h_c σ (codec.encode s) ε)) =
      codec.decode (initialSource h_c σ (codec.encode s)) := by
  rw [rayleighReparamSample_eq_forwardReparam h_c hσ α hm (codec.encode s) ε,
    sampleCDDM_exact_recovery α hpos (mmseNoiseMatrix h_c σ) (initialSource h_c σ (codec.encode s))
      ε codec.noisePred m heps]

/-- Noise-reparameterized AWGN received vector
`y_r(\epsilon) = (1 + \sigma^2)^{-1/2} x + (\sigma / (1 + \sigma^2)^{1/2}) \epsilon`. -/
def awgnReparamSample {k : ℕ} (σ : ℝ) (x ε : EuclideanSpace ℝ (Fin (2 * k))) :
    EuclideanSpace ℝ (Fin (2 * k)) :=
  (1 / Real.sqrt (1 + σ ^ 2)) • x + (σ / Real.sqrt (1 + σ ^ 2)) • ε

/-- Unfolding formula for `awgnReparamSample`. -/
theorem awgnReparamSample_def {k : ℕ} (σ : ℝ) (x ε : EuclideanSpace ℝ (Fin (2 * k))) :
    awgnReparamSample σ x ε =
      (1 / Real.sqrt (1 + σ ^ 2)) • x + (σ / Real.sqrt (1 + σ ^ 2)) • ε :=
  rfl

/-- Pushing forward standard Gaussian noise under `awgnReparamSample σ x` reproduces the
conditional AWGN channel output distribution. -/
theorem awgn_reparameterization_eq {k : ℕ} (σ : ℝ) (hσ : 0 ≤ σ)
    (x : EuclideanSpace ℝ (Fin (2 * k))) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))).map
        (awgnReparamSample σ x) =
      (complexNoiseLaw k σ).map (awgnNormalizedOutput σ x) := by
  let L : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
    (σ / Real.sqrt (1 + σ ^ 2)) • (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
  let c : EuclideanSpace ℝ (Fin (2 * k)) := (1 / Real.sqrt (1 + σ ^ 2)) • x
  have hstd : ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k))) =
      ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) := by
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
    simp
  have hmap : awgnReparamSample σ x = fun ε ↦ L.toEuclideanLin ε + c := funext fun ε ↦ by
    simp [awgnReparamSample_def, L, c, add_comm]
  have hpos : 0 < 1 + σ ^ 2 := by positivity
  have hcov : L * (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) * Lᵀ =
      (σ ^ 2 / (1 + σ ^ 2)) • (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) := by
    simp only [L, Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
      smul_smul]
    congr 1
    rw [div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt hpos.le]
  rw [hstd, hmap,
    TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L c,
    LinearMap.map_zero, zero_add, hcov, awgn_conditional_distribution σ hσ x]

/-- Exact AWGN channel recovery: when `cumAlpha α m = 1 / (1 + σ^2)`, `codec.noisePred`
recovers `ε` along steps `1, ..., m`, and `codec.decode (codec.encode s) = s`, the AWGN
joint CDDM + JSCC pipeline recovers `s` identically. -/
theorem awgnJointCDDMJSCC_reparam_exact {S : Type*} {k : ℕ} (codec : SemanticCodec S k)
    {σ : ℝ} (hσ : 0 ≤ σ) (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i)
    {m : ℕ} (hm : cumAlpha α m = 1 / (1 + σ ^ 2)) (s : S)
    (ε : EuclideanSpace ℝ (Fin (2 * k)))
    (heps : ∀ t ∈ Finset.Icc 1 m,
      codec.noisePred
        (forwardReparam α (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (codec.encode s) t ε) t =
        ε)
    (hdec : codec.decode (codec.encode s) = s) :
    codec.decode
        (sampleCDDM α (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) codec.noisePred m
          (awgnReparamSample σ (codec.encode s) ε)) =
      s := by
  have hden : 0 < 1 + σ ^ 2 := by positivity
  have h1 : Real.sqrt (cumAlpha α m) = 1 / Real.sqrt (1 + σ ^ 2) := by
    rw [hm, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h2 : Real.sqrt (1 - cumAlpha α m) = σ / Real.sqrt (1 + σ ^ 2) := by
    rw [hm, show 1 - 1 / (1 + σ ^ 2) = σ ^ 2 / (1 + σ ^ 2) by field_simp [hden.ne']; ring,
      Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ]
  have hrep : awgnReparamSample σ (codec.encode s) ε =
      forwardReparam α (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (codec.encode s) m ε := by
    rw [awgnReparamSample_def, forwardReparam_def, h1, h2, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hrep, sampleCDDM_exact_recovery α hpos (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (codec.encode s) ε codec.noisePred m heps, hdec]

/-- End-to-end Lipschitz distortion bound for `jointCDDMJSCC`: if `codec.decode` is
`L`-Lipschitz, then the reconstruction distortion `dist s (jointCDDMJSCC ...)` is bounded by
the noiseless MMSE-attenuated distortion plus `L` times the CDDM denoising error. -/
theorem jointCDDMJSCC_dist_le {S : Type*} [PseudoMetricSpace S] {k : ℕ}
    (codec : SemanticCodec S k) (h_c : Fin k → ℂ) (σ : ℝ) (α : ℕ → ℝ) (m : ℕ)
    (L : ℝ) (hL : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin (2 * k)),
      dist (codec.decode y₁) (codec.decode y₂) ≤ L * ‖y₁ - y₂‖)
    (s : S) (n_c : Fin k → ℂ) :
    dist s (jointCDDMJSCC codec h_c σ α m s n_c) ≤
      dist s (codec.decode (initialSource h_c σ (codec.encode s))) +
        L * ‖sampleCDDM α (mmseNoiseMatrix h_c σ) codec.noisePred m
            (rayleighNormalizedOutput h_c σ (codec.encode s) n_c) -
          initialSource h_c σ (codec.encode s)‖ := by
  rw [jointCDDMJSCC_def]
  have htri : dist s
      (codec.decode
        (sampleCDDM α (mmseNoiseMatrix h_c σ) codec.noisePred m
          (rayleighNormalizedOutput h_c σ (codec.encode s) n_c))) ≤
      dist s (codec.decode (initialSource h_c σ (codec.encode s))) +
        dist (codec.decode (initialSource h_c σ (codec.encode s)))
          (codec.decode
            (sampleCDDM α (mmseNoiseMatrix h_c σ) codec.noisePred m
              (rayleighNormalizedOutput h_c σ (codec.encode s) n_c))) :=
    dist_triangle _ _ _
  have hdec : dist (codec.decode (initialSource h_c σ (codec.encode s)))
      (codec.decode
        (sampleCDDM α (mmseNoiseMatrix h_c σ) codec.noisePred m
          (rayleighNormalizedOutput h_c σ (codec.encode s) n_c))) ≤
      L * ‖sampleCDDM α (mmseNoiseMatrix h_c σ) codec.noisePred m
          (rayleighNormalizedOutput h_c σ (codec.encode s) n_c) -
        initialSource h_c σ (codec.encode s)‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact hL _ _
  linarith

/-! ### Three-stage training objectives -/

/-- Stage-1 JSCC end-to-end training loss conditioned on channel realization `h_c` (without CDDM):
`L_1(\phi, \varphi \mid h_c) = \mathbb{E}_{s \sim p_s} \mathbb{E}_{n_c} d(s, g_\varphi(y_r))`. -/
def stageOneLossGivenChannel {S : Type*} [MeasurableSpace S] {k : ℕ}
    (sourceLaw : Measure S) (h_c : Fin k → ℂ) (σ : ℝ) (d : S → S → ℝ)
    (codec : SemanticCodec S k) : ℝ :=
  ∫ s, ∫ n_c, d s (jsccDirectRecon codec h_c σ s n_c) ∂(complexNoiseLaw k σ) ∂sourceLaw

/-- Unfolding formula for `stageOneLossGivenChannel`. -/
theorem stageOneLossGivenChannel_def {S : Type*} [MeasurableSpace S] {k : ℕ}
    (sourceLaw : Measure S) (h_c : Fin k → ℂ) (σ : ℝ) (d : S → S → ℝ)
    (codec : SemanticCodec S k) :
    stageOneLossGivenChannel sourceLaw h_c σ d codec =
      ∫ s, ∫ n_c, d s (jsccDirectRecon codec h_c σ s n_c) ∂(complexNoiseLaw k σ) ∂sourceLaw :=
  rfl

/-- Nonnegativity of `stageOneLossGivenChannel` under a nonnegative distortion function `d`. -/
theorem stageOneLossGivenChannel_nonneg {S : Type*} [MeasurableSpace S] {k : ℕ}
    (sourceLaw : Measure S) (h_c : Fin k → ℂ) (σ : ℝ) (d : S → S → ℝ)
    (hd : ∀ s s', 0 ≤ d s s') (codec : SemanticCodec S k) :
    0 ≤ stageOneLossGivenChannel sourceLaw h_c σ d codec :=
  integral_nonneg fun s ↦ integral_nonneg fun _n_c ↦ hd s _

/-- Full Rayleigh-fading Stage-1 JSCC training loss `L_1(\phi, \varphi)` averaged over
`h_c \sim \mathbb{CN}(0, I_k)`. -/
def stageOneLoss {S : Type*} [MeasurableSpace S] {k : ℕ}
    (sourceLaw : Measure S) (σ : ℝ) (d : S → S → ℝ) (codec : SemanticCodec S k) : ℝ :=
  ∫ h_c, stageOneLossGivenChannel sourceLaw h_c σ d codec ∂(rayleighFadingLaw k)

/-- Unfolding formula for `stageOneLoss`. -/
theorem stageOneLoss_def {S : Type*} [MeasurableSpace S] {k : ℕ}
    (sourceLaw : Measure S) (σ : ℝ) (d : S → S → ℝ) (codec : SemanticCodec S k) :
    stageOneLoss sourceLaw σ d codec =
      ∫ h_c, stageOneLossGivenChannel sourceLaw h_c σ d codec ∂(rayleighFadingLaw k) :=
  rfl

/-- Nonnegativity of `stageOneLoss` under a nonnegative distortion function `d`. -/
theorem stageOneLoss_nonneg {S : Type*} [MeasurableSpace S] {k : ℕ}
    (sourceLaw : Measure S) (σ : ℝ) (d : S → S → ℝ)
    (hd : ∀ s s', 0 ≤ d s s') (codec : SemanticCodec S k) :
    0 ≤ stageOneLoss sourceLaw σ d codec :=
  integral_nonneg fun h_c ↦ stageOneLossGivenChannel_nonneg sourceLaw h_c σ d hd codec

/-- Stage-2 CDDM training objective conditioned on channel realization `h_c`, optimizing
`codec.noisePred` via `cddmTrainingLoss` on the pushforward encoded distribution
`sourceLaw.map codec.encode`. -/
def stageTwoLossGivenChannel {S : Type*} [MeasurableSpace S] {k : ℕ}
    (sourceLaw : Measure S) (h_c : Fin k → ℂ) (σ : ℝ) (α : ℕ → ℝ) (T : ℕ)
    (codec : SemanticCodec S k) : ℝ :=
  cddmTrainingLoss (sourceLaw.map codec.encode) h_c σ α T codec.noisePred

/-- Unfolding formula for `stageTwoLossGivenChannel`. -/
theorem stageTwoLossGivenChannel_def {S : Type*} [MeasurableSpace S] {k : ℕ}
    (sourceLaw : Measure S) (h_c : Fin k → ℂ) (σ : ℝ) (α : ℕ → ℝ) (T : ℕ)
    (codec : SemanticCodec S k) :
    stageTwoLossGivenChannel sourceLaw h_c σ α T codec =
      cddmTrainingLoss (sourceLaw.map codec.encode) h_c σ α T codec.noisePred :=
  rfl

/-- Nonnegativity of `stageTwoLossGivenChannel`. -/
theorem stageTwoLossGivenChannel_nonneg {S : Type*} [MeasurableSpace S] {k : ℕ}
    (sourceLaw : Measure S) (h_c : Fin k → ℂ) (σ : ℝ) (α : ℕ → ℝ) (T : ℕ)
    (codec : SemanticCodec S k) :
    0 ≤ stageTwoLossGivenChannel sourceLaw h_c σ α T codec :=
  cddmTrainingLoss_nonneg (sourceLaw.map codec.encode) h_c σ α T codec.noisePred

/-- Full Rayleigh-fading Stage-2 CDDM training objective averaged over
`h_c \sim \mathbb{CN}(0, I_k)`. -/
def stageTwoLoss {S : Type*} [MeasurableSpace S] {k : ℕ}
    (sourceLaw : Measure S) (σ : ℝ) (α : ℕ → ℝ) (T : ℕ)
    (codec : SemanticCodec S k) : ℝ :=
  ∫ h_c, stageTwoLossGivenChannel sourceLaw h_c σ α T codec ∂(rayleighFadingLaw k)

/-- Unfolding formula for `stageTwoLoss`. -/
theorem stageTwoLoss_def {S : Type*} [MeasurableSpace S] {k : ℕ}
    (sourceLaw : Measure S) (σ : ℝ) (α : ℕ → ℝ) (T : ℕ)
    (codec : SemanticCodec S k) :
    stageTwoLoss sourceLaw σ α T codec =
      ∫ h_c, stageTwoLossGivenChannel sourceLaw h_c σ α T codec ∂(rayleighFadingLaw k) :=
  rfl

/-- Nonnegativity of `stageTwoLoss`. -/
theorem stageTwoLoss_nonneg {S : Type*} [MeasurableSpace S] {k : ℕ}
    (sourceLaw : Measure S) (σ : ℝ) (α : ℕ → ℝ) (T : ℕ)
    (codec : SemanticCodec S k) :
    0 ≤ stageTwoLoss sourceLaw σ α T codec :=
  integral_nonneg fun h_c ↦ stageTwoLossGivenChannel_nonneg sourceLaw h_c σ α T codec

/-- Stage-3 joint decoder fine-tuning objective conditioned on channel realization `h_c`:
`L_3(\varphi \mid h_c) = \mathbb{E}_{s \sim p_s} \mathbb{E}_{n_c}`
`d(s, g_\varphi(\mathrm{sampleCDDM}(y_r, m)))`. -/
def stageThreeLossGivenChannel {S : Type*} [MeasurableSpace S] {k : ℕ}
    (sourceLaw : Measure S) (h_c : Fin k → ℂ) (σ : ℝ) (α : ℕ → ℝ) (m : ℕ)
    (d : S → S → ℝ) (codec : SemanticCodec S k) : ℝ :=
  ∫ s, ∫ n_c, d s (jointCDDMJSCC codec h_c σ α m s n_c) ∂(complexNoiseLaw k σ) ∂sourceLaw

/-- Unfolding formula for `stageThreeLossGivenChannel`. -/
theorem stageThreeLossGivenChannel_def {S : Type*} [MeasurableSpace S] {k : ℕ}
    (sourceLaw : Measure S) (h_c : Fin k → ℂ) (σ : ℝ) (α : ℕ → ℝ) (m : ℕ)
    (d : S → S → ℝ) (codec : SemanticCodec S k) :
    stageThreeLossGivenChannel sourceLaw h_c σ α m d codec =
      ∫ s, ∫ n_c, d s (jointCDDMJSCC codec h_c σ α m s n_c) ∂(complexNoiseLaw k σ) ∂sourceLaw :=
  rfl

/-- Nonnegativity of `stageThreeLossGivenChannel` under a nonnegative distortion function `d`. -/
theorem stageThreeLossGivenChannel_nonneg {S : Type*} [MeasurableSpace S] {k : ℕ}
    (sourceLaw : Measure S) (h_c : Fin k → ℂ) (σ : ℝ) (α : ℕ → ℝ) (m : ℕ)
    (d : S → S → ℝ) (hd : ∀ s s', 0 ≤ d s s') (codec : SemanticCodec S k) :
    0 ≤ stageThreeLossGivenChannel sourceLaw h_c σ α m d codec :=
  integral_nonneg fun s ↦ integral_nonneg fun _n_c ↦ hd s _

/-- Full Rayleigh-fading Stage-3 joint decoder fine-tuning loss `L_3(\varphi)` averaged over
`h_c \sim \mathbb{CN}(0, I_k)`. -/
def stageThreeLoss {S : Type*} [MeasurableSpace S] {k : ℕ}
    (sourceLaw : Measure S) (σ : ℝ) (α : ℕ → ℝ) (m : ℕ)
    (d : S → S → ℝ) (codec : SemanticCodec S k) : ℝ :=
  ∫ h_c, stageThreeLossGivenChannel sourceLaw h_c σ α m d codec ∂(rayleighFadingLaw k)

/-- Unfolding formula for `stageThreeLoss`. -/
theorem stageThreeLoss_def {S : Type*} [MeasurableSpace S] {k : ℕ}
    (sourceLaw : Measure S) (σ : ℝ) (α : ℕ → ℝ) (m : ℕ)
    (d : S → S → ℝ) (codec : SemanticCodec S k) :
    stageThreeLoss sourceLaw σ α m d codec =
      ∫ h_c, stageThreeLossGivenChannel sourceLaw h_c σ α m d codec ∂(rayleighFadingLaw k) :=
  rfl

/-- Nonnegativity of `stageThreeLoss` under a nonnegative distortion function `d`. -/
theorem stageThreeLoss_nonneg {S : Type*} [MeasurableSpace S] {k : ℕ}
    (sourceLaw : Measure S) (σ : ℝ) (α : ℕ → ℝ) (m : ℕ)
    (d : S → S → ℝ) (hd : ∀ s s', 0 ≤ d s s') (codec : SemanticCodec S k) :
    0 ≤ stageThreeLoss sourceLaw σ α m d codec :=
  integral_nonneg fun h_c ↦ stageThreeLossGivenChannel_nonneg sourceLaw h_c σ α m d hd codec

/-! ### Evaluation metrics, CBR, noisy channel estimation, and training schedule -/

/-- Channel bandwidth ratio `\mathrm{CBR} = k / (3 H W)` for transmitting an `H × W` RGB image
(`3 H W` real source samples) over `k` complex channel uses. -/
def channelBandwidthRatio (k H W : ℕ) : ℝ :=
  (k : ℝ) / (3 * (H : ℝ) * (W : ℝ))

/-- Unfolding formula for `channelBandwidthRatio`. -/
theorem channelBandwidthRatio_def (k H W : ℕ) :
    channelBandwidthRatio k H W = (k : ℝ) / (3 * (H : ℝ) * (W : ℝ)) :=
  rfl

/-- Nonnegativity of `channelBandwidthRatio`. -/
theorem channelBandwidthRatio_nonneg (k H W : ℕ) : 0 ≤ channelBandwidthRatio k H W := by
  rw [channelBandwidthRatio_def]
  positivity

/-- CIFAR-10 (`32 × 32` RGB) benchmark configuration with `k = 384` complex channel uses has
`\mathrm{CBR} = 1 / 8`. -/
theorem channelBandwidthRatio_cifar10 : channelBandwidthRatio 384 32 32 = 1 / 8 := by
  rw [channelBandwidthRatio_def]
  norm_num

/-- DIV2K (`256 × 256` RGB crop) benchmark configuration with `k = 4608` complex channel uses has
`\mathrm{CBR} = 3 / 128`. -/
theorem channelBandwidthRatio_div2k : channelBandwidthRatio 4608 256 256 = 3 / 128 := by
  rw [channelBandwidthRatio_def]
  norm_num

/-- Mean squared error `\mathrm{MSE}(x, y) = \|x - y\|_2^2 / d` on `d`-dimensional Euclidean
vectors. -/
def meanSquaredError {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x - y‖ ^ 2 / (d : ℝ)

/-- Unfolding formula for `meanSquaredError`. -/
theorem meanSquaredError_def {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    meanSquaredError x y = ‖x - y‖ ^ 2 / (d : ℝ) :=
  rfl

/-- Coordinate sum formula for `meanSquaredError`. -/
theorem meanSquaredError_eq_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    meanSquaredError x y = (∑ i : Fin d, (x i - y i) ^ 2) / (d : ℝ) := by
  rw [meanSquaredError_def, EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of `meanSquaredError`. -/
theorem meanSquaredError_nonneg {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ meanSquaredError x y := by
  rw [meanSquaredError_def]
  positivity

/-- Zero self-MSE identity `meanSquaredError x x = 0`. -/
@[simp]
theorem meanSquaredError_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    meanSquaredError x x = 0 := by
  simp [meanSquaredError_def]

/-- Symmetry of `meanSquaredError`. -/
theorem meanSquaredError_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    meanSquaredError x y = meanSquaredError y x := by
  rw [meanSquaredError_def, meanSquaredError_def, norm_sub_rev]

/-- For `0 < d`, `meanSquaredError x y = 0` iff `x = y`. -/
theorem meanSquaredError_eq_zero_iff {d : ℕ} (hd : 0 < d) (x y : EuclideanSpace ℝ (Fin d)) :
    meanSquaredError x y = 0 ↔ x = y := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [meanSquaredError_def, div_eq_zero_iff]
  simp [hd_pos.ne', sub_eq_zero]

/-- Peak signal-to-noise ratio in decibels:
`\mathrm{PSNR}(s, \hat{s}) = 10 \log_{10}(\mathrm{MAX}^2 / \mathrm{MSE}(s, \hat{s}))`. -/
def psnr {d : ℕ} (maxVal : ℝ) (s s_hat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  10 * Real.logb 10 (maxVal ^ 2 / meanSquaredError s s_hat)

/-- Unfolding formula for `psnr`. -/
theorem psnr_def {d : ℕ} (maxVal : ℝ) (s s_hat : EuclideanSpace ℝ (Fin d)) :
    psnr maxVal s s_hat = 10 * Real.logb 10 (maxVal ^ 2 / meanSquaredError s s_hat) :=
  rfl

/-- Smaller positive MSE yields strictly higher PSNR for `0 < maxVal`. -/
theorem psnr_strictAnti_mse {d : ℕ} (maxVal : ℝ) (hmax : 0 < maxVal)
    {s₁ s₁_hat s₂ s₂_hat : EuclideanSpace ℝ (Fin d)}
    (hmse₁ : 0 < meanSquaredError s₁ s₁_hat)
    (hlt : meanSquaredError s₁ s₁_hat < meanSquaredError s₂ s₂_hat) :
    psnr maxVal s₂ s₂_hat < psnr maxVal s₁ s₁_hat := by
  rw [psnr_def, psnr_def]
  have hmax2 : 0 < maxVal ^ 2 := sq_pos_of_pos hmax
  have hmse₂ : 0 < meanSquaredError s₂ s₂_hat := hmse₁.trans hlt
  have hratio : maxVal ^ 2 / meanSquaredError s₂ s₂_hat <
      maxVal ^ 2 / meanSquaredError s₁ s₁_hat :=
    div_lt_div_of_pos_left hmax2 hmse₁ hlt
  have hlog : Real.logb 10 (maxVal ^ 2 / meanSquaredError s₂ s₂_hat) <
      Real.logb 10 (maxVal ^ 2 / meanSquaredError s₁ s₁_hat) :=
    Real.logb_lt_logb (by norm_num) (div_pos hmax2 hmse₂) hratio
  linarith

/-- Scale invariance of `psnr` under simultaneous positive scaling of `maxVal` and the signal
vectors. -/
theorem psnr_smul_invariant {d : ℕ} {c : ℝ} (hc : 0 < c) (maxVal : ℝ)
    (s s_hat : EuclideanSpace ℝ (Fin d)) :
    psnr (c * maxVal) (c • s) (c • s_hat) = psnr maxVal s s_hat := by
  rw [psnr_def, psnr_def]
  have hmse : meanSquaredError (c • s) (c • s_hat) = c ^ 2 * meanSquaredError s s_hat := by
    rw [meanSquaredError_def, meanSquaredError_def, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hc.le, mul_pow]
    ring
  rw [hmse, mul_pow]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  congr 2
  by_cases h0 : meanSquaredError s s_hat = 0
  · simp [h0]
  · field_simp [hc2, h0]

/-- Multi-scale structural similarity index converted to decibels:
`\mathrm{MSSSIM\ (dB)} = -10 \log_{10}(1 - \mathrm{MSSSIM})`. -/
def msssimDb (msssim : ℝ) : ℝ :=
  -10 * Real.logb 10 (1 - msssim)

/-- Unfolding formula for `msssimDb`. -/
theorem msssimDb_def (msssim : ℝ) : msssimDb msssim = -10 * Real.logb 10 (1 - msssim) :=
  rfl

/-- At `msssim = 0`, `msssimDb 0 = 0`. -/
@[simp]
theorem msssimDb_zero : msssimDb 0 = 0 := by
  simp [msssimDb_def]

/-- Nonnegativity of `msssimDb` for `0 ≤ msssim` and `msssim < 1`. -/
theorem msssimDb_nonneg {msssim : ℝ} (h0 : 0 ≤ msssim) (h1 : msssim < 1) :
    0 ≤ msssimDb msssim := by
  rw [msssimDb_def]
  have hpos : 0 < 1 - msssim := sub_pos.mpr h1
  have hle : 1 - msssim ≤ 1 := sub_le_self 1 h0
  have hlog : Real.logb 10 (1 - msssim) ≤ 0 :=
    Real.logb_nonpos (by norm_num) hpos.le hle
  linarith

/-- Strict monotonicity of `msssimDb` on `{m : ℝ | m < 1}`: higher similarity yields strictly
higher `msssimDb`. -/
theorem msssimDb_strictMono {m₁ m₂ : ℝ} (h₁ : m₁ < m₂) (h₂ : m₂ < 1) :
    msssimDb m₁ < msssimDb m₂ := by
  rw [msssimDb_def, msssimDb_def]
  have hpos₂ : 0 < 1 - m₂ := sub_pos.mpr h₂
  have hsub : 1 - m₂ < 1 - m₁ := sub_lt_sub_left h₁ 1
  have hlog : Real.logb 10 (1 - m₂) < Real.logb 10 (1 - m₁) :=
    Real.logb_lt_logb (by norm_num) hpos₂ hsub
  linarith

/-- Single-scale structural similarity index (SSIM) luminance-contrast-structure index. -/
def ssimIndex (μx μy σx σy σxy C₁ C₂ : ℝ) : ℝ :=
  ((2 * μx * μy + C₁) * (2 * σxy + C₂)) /
    ((μx ^ 2 + μy ^ 2 + C₁) * (σx ^ 2 + σy ^ 2 + C₂))

/-- Unfolding formula for `ssimIndex`. -/
theorem ssimIndex_def (μx μy σx σy σxy C₁ C₂ : ℝ) :
    ssimIndex μx μy σx σy σxy C₁ C₂ =
      ((2 * μx * μy + C₁) * (2 * σxy + C₂)) /
        ((μx ^ 2 + μy ^ 2 + C₁) * (σx ^ 2 + σy ^ 2 + C₂)) :=
  rfl

/-- Exact self-similarity `ssimIndex μ μ σ σ (σ ^ 2) C₁ C₂ = 1` when `0 < C₁` and `0 < C₂`. -/
theorem ssimIndex_self (μ σ : ℝ) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ssimIndex μ μ σ σ (σ ^ 2) C₁ C₂ = 1 := by
  rw [ssimIndex_def]
  have hd₁ : 0 < μ ^ 2 + μ ^ 2 + C₁ := by positivity
  have hd₂ : 0 < σ ^ 2 + σ ^ 2 + C₂ := by positivity
  have hnum : (2 * μ * μ + C₁) * (2 * σ ^ 2 + C₂) =
      (μ ^ 2 + μ ^ 2 + C₁) * (σ ^ 2 + σ ^ 2 + C₂) := by ring
  rw [hnum, div_self (mul_pos hd₁ hd₂).ne']

/-- Boundedness `|ssimIndex μx μy σx σy σxy C₁ C₂| ≤ 1` whenever `0 < C₁`, `0 < C₂`, and
`|σxy| ≤ σx * σy` (Cauchy–Schwarz covariance bound). -/
theorem abs_ssimIndex_le_one (μx μy σx σy σxy : ℝ) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hcs : |σxy| ≤ σx * σy) :
    |ssimIndex μx μy σx σy σxy C₁ C₂| ≤ 1 := by
  rw [ssimIndex_def]
  have hd₁ : 0 < μx ^ 2 + μy ^ 2 + C₁ := by positivity
  have hd₂ : 0 < σx ^ 2 + σy ^ 2 + C₂ := by positivity
  have hden : 0 < (μx ^ 2 + μy ^ 2 + C₁) * (σx ^ 2 + σy ^ 2 + C₂) := mul_pos hd₁ hd₂
  rw [abs_div, abs_of_pos hden, div_le_one hden, abs_mul]
  have h1 : |2 * μx * μy + C₁| ≤ μx ^ 2 + μy ^ 2 + C₁ := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (μx - μy), sq_nonneg (μx + μy)]
  have h2 : |2 * σxy + C₂| ≤ σx ^ 2 + σy ^ 2 + C₂ := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hcs
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (σx - σy), sq_nonneg (σx + σy)]
  exact mul_le_mul h1 h2 (abs_nonneg _) hd₁.le

/-- Linear signal-to-noise ratio `\mathrm{SNR} = P / (2 \sigma^2)` for transmit power `P` and
complex noise variance `2 \sigma^2` per channel use. -/
def snrFromNoiseStd (P σ : ℝ) : ℝ :=
  P / (2 * σ ^ 2)

/-- Unfolding formula for `snrFromNoiseStd`. -/
theorem snrFromNoiseStd_def (P σ : ℝ) : snrFromNoiseStd P σ = P / (2 * σ ^ 2) :=
  rfl

/-- Signal-to-noise ratio in decibels `\mathrm{SNR}_{\mathrm{dB}} = 10 \log_{10}(\mathrm{SNR})`. -/
def snrDb (snr : ℝ) : ℝ :=
  10 * Real.logb 10 snr

/-- Unfolding formula for `snrDb`. -/
theorem snrDb_def (snr : ℝ) : snrDb snr = 10 * Real.logb 10 snr :=
  rfl

/-- Strict antitonicity of `snrFromNoiseStd P` in `0 < σ` for `0 < P`. -/
theorem snrFromNoiseStd_strictAnti {P : ℝ} (hP : 0 < P) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hlt : σ₁ < σ₂) :
    snrFromNoiseStd P σ₂ < snrFromNoiseStd P σ₁ := by
  rw [snrFromNoiseStd_def, snrFromNoiseStd_def]
  have hsq : 2 * σ₁ ^ 2 < 2 * σ₂ ^ 2 := by nlinarith
  exact div_lt_div_of_pos_left hP (by positivity) hsq

/-- Strict monotonicity of `snrDb` on `{s : ℝ | 0 < s}`. -/
theorem snrDb_strictMono {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hlt : s₁ < s₂) :
    snrDb s₁ < snrDb s₂ := by
  rw [snrDb_def, snrDb_def]
  linarith [Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) hs₁ hlt]

/-- Complex Gaussian channel estimation error distribution `\Delta \mathbf{h} \sim`
`\mathbb{CN}(0, \sigma_h^2 \mathbf{I}_k)`. -/
def channelEstErrorLaw (k : ℕ) (σ_h : ℝ) : Measure (Fin k → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0
    (((σ_h : ℂ) ^ 2) • (1 : Matrix (Fin k) (Fin k) ℂ))

/-- Unfolding formula for `channelEstErrorLaw`. -/
theorem channelEstErrorLaw_def (k : ℕ) (σ_h : ℝ) :
    channelEstErrorLaw k σ_h =
      TauCeti.Probability.properComplexGaussianMeasure 0
        (((σ_h : ℂ) ^ 2) • (1 : Matrix (Fin k) (Fin k) ℂ)) :=
  rfl

/-- Noisy channel estimate `\hat{\mathbf{h}} = \mathbf{h} + \Delta\mathbf{h}`. -/
def noisyChannelEstimate {k : ℕ} (h_c Δh : Fin k → ℂ) : Fin k → ℂ :=
  h_c + Δh

/-- Unfolding formula for `noisyChannelEstimate`. -/
theorem noisyChannelEstimate_def {k : ℕ} (h_c Δh : Fin k → ℂ) :
    noisyChannelEstimate h_c Δh = h_c + Δh :=
  rfl

private theorem posSemidef_complexScalarOne (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).PosSemidef := by
  have hre : ((c : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)) =
      c • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Complex.real_smul]
  rw [hre]
  exact Matrix.PosSemidef.one.smul hc

/-- Conditional distribution of `\hat{\mathbf{h}} = \mathbf{h} + \Delta\mathbf{h}` given
`\mathbf{h}`:
`\hat{\mathbf{h}} \mid \mathbf{h} \sim \mathbb{CN}(\mathbf{h}, \sigma_h^2 \mathbf{I}_k)`. -/
theorem noisyChannelEstimate_conditional_law {k : ℕ} (h_c : Fin k → ℂ) (σ_h : ℝ) :
    (channelEstErrorLaw k σ_h).map (noisyChannelEstimate h_c) =
      TauCeti.Probability.properComplexGaussianMeasure h_c
        (((σ_h : ℂ) ^ 2) • (1 : Matrix (Fin k) (Fin k) ℂ)) := by
  have hC : (((σ_h : ℂ) ^ 2) • (1 : Matrix (Fin k) (Fin k) ℂ)).PosSemidef := by
    simpa [Complex.ofReal_pow] using posSemidef_complexScalarOne k (sq_nonneg σ_h)
  have hmap : noisyChannelEstimate h_c =
      fun Δh ↦ (1 : Matrix (Fin k) (Fin k) ℂ) *ᵥ Δh + h_c := funext fun Δh ↦ by
    simp [noisyChannelEstimate_def, add_comm]
  rw [channelEstErrorLaw_def, hmap,
    TauCeti.Probability.map_affine_properComplexGaussianMeasure 0 hC 1 h_c,
    Matrix.mulVec_zero, zero_add, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

private theorem multivariateGaussian_conv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    ((ProbabilityTheory.multivariateGaussian 0 S₁).prod
        (ProbabilityTheory.multivariateGaussian 0 S₂)).map (fun p ↦ p.1 + p.2) =
      ProbabilityTheory.multivariateGaussian 0 (S₁ + S₂) := by
  apply Measure.ext_of_charFun
  funext ξ
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    charFun_multivariateGaussian (hS₁.add hS₂) ξ]
  have hint :
      (∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          Complex.exp (Complex.ofReal ⟪p.1 + p.2, ξ⟫ * Complex.I)
          ∂((ProbabilityTheory.multivariateGaussian 0 S₁).prod
            (ProbabilityTheory.multivariateGaussian 0 S₂))) =
        (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.ofReal ⟪x, ξ⟫ * Complex.I)
          ∂ProbabilityTheory.multivariateGaussian 0 S₁) *
        (∫ y : EuclideanSpace ℝ ι, Complex.exp (Complex.ofReal ⟪y, ξ⟫ * Complex.I)
          ∂ProbabilityTheory.multivariateGaussian 0 S₂) := by
    have hmul :
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          Complex.exp (Complex.ofReal ⟪p.1 + p.2, ξ⟫ * Complex.I)) =
        fun p ↦ Complex.exp (Complex.ofReal ⟪p.1, ξ⟫ * Complex.I) *
          Complex.exp (Complex.ofReal ⟪p.2, ξ⟫ * Complex.I) := funext fun p ↦ by
      rw [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [hmul]
    exact integral_prod_mul
      (fun x : EuclideanSpace ℝ ι ↦ Complex.exp (Complex.ofReal ⟪x, ξ⟫ * Complex.I))
      (fun y : EuclideanSpace ℝ ι ↦ Complex.exp (Complex.ofReal ⟪y, ξ⟫ * Complex.I))
  rw [hint, ← charFun_apply, ← charFun_apply, charFun_multivariateGaussian hS₁ ξ,
    charFun_multivariateGaussian hS₂ ξ, ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.add_mulVec,
    dotProduct_add, Complex.ofReal_add]
  ring

/-- Joint marginal distribution of the noisy channel estimate
`\hat{\mathbf{h}} = \mathbf{h} + \Delta\mathbf{h}` under independent Rayleigh fading
`\mathbf{h} \sim \mathbb{CN}(0, \mathbf{I}_k)` and estimation error
`\Delta\mathbf{h} \sim \mathbb{CN}(0, \sigma_h^2 \mathbf{I}_k)`:
`\hat{\mathbf{h}} \sim \mathbb{CN}(0, (1 + \sigma_h^2) \mathbf{I}_k)`. -/
theorem noisyChannelEstimate_joint_law (k : ℕ) (σ_h : ℝ) :
    ((rayleighFadingLaw k).prod (channelEstErrorLaw k σ_h)).map
        (fun p ↦ noisyChannelEstimate p.1 p.2) =
      TauCeti.Probability.properComplexGaussianMeasure 0
        (((1 + (σ_h : ℂ) ^ 2) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)) := by
  let C₁ : Matrix (Fin k) (Fin k) ℂ := 1
  let C₂ : Matrix (Fin k) (Fin k) ℂ := ((σ_h : ℂ) ^ 2) • (1 : Matrix (Fin k) (Fin k) ℂ)
  let Csum : Matrix (Fin k) (Fin k) ℂ :=
    (((1 + (σ_h : ℂ) ^ 2) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ))
  have hC₁ : C₁.PosSemidef := Matrix.PosSemidef.one
  have hC₂ : C₂.PosSemidef := by
    simpa [C₂, Complex.ofReal_pow] using posSemidef_complexScalarOne k (sq_nonneg σ_h)
  have hS₁ : (TauCeti.Probability.complexGaussianRealCovariance C₁).PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C₁).2 hC₁
  have hS₂ : (TauCeti.Probability.complexGaussianRealCovariance C₂).PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C₂).2 hC₂
  have hCsum : C₁ + C₂ = Csum := by
    ext i j
    by_cases hij : i = j <;> simp [C₁, C₂, Csum, hij, add_smul]
  have hSsum : TauCeti.Probability.complexGaussianRealCovariance C₁ +
      TauCeti.Probability.complexGaussianRealCovariance C₂ =
      TauCeti.Probability.complexGaussianRealCovariance Csum := by
    rw [← hCsum]
    simp [TauCeti.Probability.complexGaussianRealCovariance_def, Matrix.realify_add, smul_add]
  let e := TauCeti.complexToRealEuclidean (Fin k)
  have hmeas_e : Measurable (e : (Fin k → ℂ) → EuclideanSpace ℝ (Fin k ⊕ Fin k)) :=
    e.continuous.measurable
  have hmeas_symm : Measurable (e.symm : EuclideanSpace ℝ (Fin k ⊕ Fin k) → (Fin k → ℂ)) :=
    e.symm.continuous.measurable
  have hprod : ((rayleighFadingLaw k).prod (channelEstErrorLaw k σ_h)).map
      (fun p ↦ (e p.1, e p.2)) =
      (ProbabilityTheory.multivariateGaussian 0
          (TauCeti.Probability.complexGaussianRealCovariance C₁)).prod
        (ProbabilityTheory.multivariateGaussian 0
          (TauCeti.Probability.complexGaussianRealCovariance C₂)) := by
    rw [rayleighFadingLaw_def, channelEstErrorLaw_def]
    change ((TauCeti.Probability.properComplexGaussianMeasure 0 C₁).prod
        (TauCeti.Probability.properComplexGaussianMeasure 0 C₂)).map
        (Prod.map e e) = _
    rw [← Measure.map_prod_map _ _ hmeas_e hmeas_e,
      TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure,
      TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure]
    simp
  let pairE : (Fin k → ℂ) × (Fin k → ℂ) →
      EuclideanSpace ℝ (Fin k ⊕ Fin k) × EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
    fun p ↦ (e p.1, e p.2)
  let addU : EuclideanSpace ℝ (Fin k ⊕ Fin k) × EuclideanSpace ℝ (Fin k ⊕ Fin k) →
      EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
    fun u ↦ u.1 + u.2
  have h1 : ((rayleighFadingLaw k).prod (channelEstErrorLaw k σ_h)).map
      (fun p ↦ e p.1 + e p.2) =
      ProbabilityTheory.multivariateGaussian 0
        (TauCeti.Probability.complexGaussianRealCovariance C₁ +
          TauCeti.Probability.complexGaussianRealCovariance C₂) := by
    have hcomp1 : (fun p : (Fin k → ℂ) × (Fin k → ℂ) ↦ e p.1 + e p.2) = addU ∘ pairE := rfl
    rw [hcomp1, ← Measure.map_map (g := addU) (f := pairE) (by fun_prop) (by fun_prop)]
    change Measure.map addU
        (((rayleighFadingLaw k).prod (channelEstErrorLaw k σ_h)).map
          (fun p ↦ (e p.1, e p.2))) = _
    rw [hprod]
    exact multivariateGaussian_conv hS₁ hS₂
  have hcomp2 : (fun p : (Fin k → ℂ) × (Fin k → ℂ) ↦ noisyChannelEstimate p.1 p.2) =
      e.symm ∘ (fun p : (Fin k → ℂ) × (Fin k → ℂ) ↦ e p.1 + e p.2) :=
    funext fun p ↦ by simp [noisyChannelEstimate_def, map_add]
  rw [hcomp2, ← Measure.map_map (g := e.symm)
      (f := fun p : (Fin k → ℂ) × (Fin k → ℂ) ↦ e p.1 + e p.2) hmeas_symm (by fun_prop),
    h1, hSsum, TauCeti.Probability.properComplexGaussianMeasure_def]
  simp [e, Csum]

/-- Linear diffusion noise schedule interpolating from `α₁` at `t = 1` to `α_T` at `t = T`. -/
def linearAlphaSchedule (α₁ α_T : ℝ) (T t : ℕ) : ℝ :=
  α₁ - (((t - 1 : ℕ) : ℝ) / ((T - 1 : ℕ) : ℝ)) * (α₁ - α_T)

/-- Unfolding formula for `linearAlphaSchedule`. -/
theorem linearAlphaSchedule_def (α₁ α_T : ℝ) (T t : ℕ) :
    linearAlphaSchedule α₁ α_T T t =
      α₁ - (((t - 1 : ℕ) : ℝ) / ((T - 1 : ℕ) : ℝ)) * (α₁ - α_T) :=
  rfl

/-- At `t = 1`, `linearAlphaSchedule α₁ α_T T 1` equals `α₁`. -/
@[simp]
theorem linearAlphaSchedule_one (α₁ α_T : ℝ) (T : ℕ) :
    linearAlphaSchedule α₁ α_T T 1 = α₁ := by
  simp [linearAlphaSchedule_def]

/-- At `t = T` for `2 ≤ T`, `linearAlphaSchedule α₁ α_T T T` equals `α_T`. -/
theorem linearAlphaSchedule_terminal (α₁ α_T : ℝ) {T : ℕ} (hT : 2 ≤ T) :
    linearAlphaSchedule α₁ α_T T T = α_T := by
  rw [linearAlphaSchedule_def]
  have hne : ((T - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_self hne, one_mul, sub_sub_cancel]

/-- On `Finset.Icc 1 T` for `2 ≤ T` and `α_T < α₁`, `linearAlphaSchedule α₁ α_T T` is strictly
decreasing. -/
theorem linearAlphaSchedule_strictAntiOn (α₁ α_T : ℝ) (hα : α_T < α₁) {T : ℕ} (hT : 2 ≤ T) :
    StrictAntiOn (linearAlphaSchedule α₁ α_T T) (Finset.Icc 1 T : Set ℕ) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  simp only [Finset.coe_Icc, Set.mem_Icc] at ht₁ ht₂
  rw [linearAlphaSchedule_def, linearAlphaSchedule_def]
  have hden : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum : (((t₁ - 1 : ℕ) : ℝ)) < (((t₂ - 1 : ℕ) : ℝ)) :=
    Nat.cast_lt.mpr (by omega)
  have hfrac : (((t₁ - 1 : ℕ) : ℝ) / ((T - 1 : ℕ) : ℝ)) <
      (((t₂ - 1 : ℕ) : ℝ) / ((T - 1 : ℕ) : ℝ)) :=
    div_lt_div_of_pos_right hnum hden
  have hdiff : 0 < α₁ - α_T := sub_pos.mpr hα
  linarith [mul_lt_mul_of_pos_right hfrac hdiff]

/-- On `Finset.Icc 1 T` for `2 ≤ T` and `0 < α_T < α₁ < 1`, every value of
`linearAlphaSchedule α₁ α_T T` lies strictly in `(0, 1)`. -/
theorem linearAlphaSchedule_mem_Ioo (α₁ α_T : ℝ) (h0 : 0 < α_T) (hα : α_T < α₁) (h1 : α₁ < 1)
    {T : ℕ} (hT : 2 ≤ T) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    0 < linearAlphaSchedule α₁ α_T T t ∧ linearAlphaSchedule α₁ α_T T t < 1 := by
  have ht_b := Finset.mem_Icc.mp ht
  have hanti := linearAlphaSchedule_strictAntiOn α₁ α_T hα hT
  have h1_mem : (1 : ℕ) ∈ (Finset.Icc 1 T : Set ℕ) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hT_mem : T ∈ (Finset.Icc 1 T : Set ℕ) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have ht_mem : t ∈ (Finset.Icc 1 T : Set ℕ) := ht
  have hlower : α_T ≤ linearAlphaSchedule α₁ α_T T t :=
    calc α_T = linearAlphaSchedule α₁ α_T T T := (linearAlphaSchedule_terminal α₁ α_T hT).symm
      _ ≤ linearAlphaSchedule α₁ α_T T t := hanti.antitoneOn ht_mem hT_mem ht_b.2
  have hupper : linearAlphaSchedule α₁ α_T T t ≤ α₁ :=
    calc linearAlphaSchedule α₁ α_T T t
        ≤ linearAlphaSchedule α₁ α_T T 1 := hanti.antitoneOn h1_mem ht_mem ht_b.1
      _ = α₁ := linearAlphaSchedule_one α₁ α_T T
  exact ⟨h0.trans_le hlower, hupper.trans_lt h1⟩

/-- Paper experimental schedule `T = 1000` decreasing linearly from `\alpha_1 = 0.9999` to
`\alpha_{1000} = 0.9800` on `t \le 1000`. -/
def cddmPaperAlpha (t : ℕ) : ℝ :=
  if t ≤ 1000 then linearAlphaSchedule (9999 / 10000) (9800 / 10000) 1000 t else 9800 / 10000

/-- Unfolding formula for `cddmPaperAlpha`. -/
theorem cddmPaperAlpha_def (t : ℕ) :
    cddmPaperAlpha t =
      if t ≤ 1000 then linearAlphaSchedule (9999 / 10000) (9800 / 10000) 1000 t
      else 9800 / 10000 :=
  rfl

/-- At `t = 1`, `cddmPaperAlpha 1 = 9999 / 10000`. -/
@[simp]
theorem cddmPaperAlpha_one : cddmPaperAlpha 1 = 9999 / 10000 := by
  simp [cddmPaperAlpha_def]

/-- At `t = 1000`, `cddmPaperAlpha 1000 = 9800 / 10000`. -/
@[simp]
theorem cddmPaperAlpha_terminal : cddmPaperAlpha 1000 = 9800 / 10000 := by
  simp [cddmPaperAlpha_def, linearAlphaSchedule_terminal]

/-- Positivity `0 < cddmPaperAlpha t` for all `t : ℕ`. -/
theorem cddmPaperAlpha_pos (t : ℕ) : 0 < cddmPaperAlpha t := by
  rw [cddmPaperAlpha_def]
  split_ifs with ht
  · rcases Nat.eq_zero_or_pos t with rfl | ht1
    · norm_num [linearAlphaSchedule_def]
    · exact (linearAlphaSchedule_mem_Ioo (9999 / 10000) (9800 / 10000) (by norm_num)
        (by norm_num) (by norm_num) (by omega) (Finset.mem_Icc.mpr ⟨ht1, ht⟩)).1
  · norm_num

/-- Strict upper bound `cddmPaperAlpha t < 1` for all `t : ℕ`. -/
theorem cddmPaperAlpha_lt_one (t : ℕ) : cddmPaperAlpha t < 1 := by
  rw [cddmPaperAlpha_def]
  split_ifs with ht
  · rcases Nat.eq_zero_or_pos t with rfl | ht1
    · norm_num [linearAlphaSchedule_def]
    · exact (linearAlphaSchedule_mem_Ioo (9999 / 10000) (9800 / 10000) (by norm_num)
        (by norm_num) (by norm_num) (by omega) (Finset.mem_Icc.mpr ⟨ht1, ht⟩)).2
  · norm_num

/-- Recommended maximum reverse sampling step `t_{\max} = 93` for the CIFAR-10 dataset. -/
def cifar10MaxStep : ℕ := 93

/-- Recommended maximum reverse sampling step `t_{\max} = 52` for the DIV2K dataset. -/
def div2kMaxStep : ℕ := 52

/-! ### Concrete non-degenerate intended-domain witness (`k = 2`, `T = 1000`, `t = 52`) -/

private theorem coord_eq_inner_single_witness {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (ε : EuclideanSpace ℝ ι) :
    ε i = ⟪EuclideanSpace.single i (1 : ℝ), ε⟫ := by
  rw [EuclideanSpace.inner_single_left]
  simp

private theorem memLp_coord_stdGaussian_witness {ι : Type*} [Fintype ι] (i : ι) :
    MeasureTheory.MemLp (fun ε : EuclideanSpace ℝ ι ↦ ε i) 2
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  simpa only [coord_eq_inner_single_witness i] using
    TauCeti.Probability.memLp_inner_stdGaussian (EuclideanSpace.single i (1 : ℝ)) 2 (by simp)

private theorem integral_coord_stdGaussian_witness {ι : Type*} [Fintype ι] (i : ι) :
    (∫ ε : EuclideanSpace ℝ ι, ε i ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
  classical
  have hstd : ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι) =
      ProbabilityTheory.multivariateGaussian 0 (1 : Matrix ι ι ℝ) := by
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
    simp
  have hmap : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map
      (fun ε : EuclideanSpace ℝ ι ↦ ε i) = ProbabilityTheory.gaussianReal 0 1 := by
    rw [show (fun ε : EuclideanSpace ℝ ι ↦ ε i) =
        fun ε ↦ ⟪EuclideanSpace.single i (1 : ℝ), ε⟫ from
        funext fun ε ↦ coord_eq_inner_single_witness i ε,
      hstd, TauCeti.Probability.map_inner_multivariateGaussian 0
        (EuclideanSpace.single i (1 : ℝ)) Matrix.PosSemidef.one]
    simp
  have hint_map : (∫ x : ℝ, x ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map
      (fun ε : EuclideanSpace ℝ ι ↦ ε i)) =
      ∫ ε : EuclideanSpace ℝ ι, ε i ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι) :=
    integral_map (by fun_prop) (by fun_prop)
  rw [← hint_map, hmap, integral_id_gaussianReal]

private theorem integral_coord_sq_stdGaussian_witness {ι : Type*} [Fintype ι] (i : ι) :
    (∫ ε : EuclideanSpace ℝ ι, (ε i) ^ 2
      ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) = 1 := by
  classical
  have h := TauCeti.Probability.integral_sq_inner_stdGaussian (EuclideanSpace.single i (1 : ℝ))
  have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  simpa [coord_eq_inner_single_witness i, hnorm] using h

private theorem entropyThreshold_le_sq_of_linear_comb {α : ℕ → ℝ} (hpos : ∀ s, 0 < α s)
    (hlt : ∀ s, α s < 1) {t : ℕ} (ht : 2 ≤ t) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hcomb : c * gammaCoeff α (t - 1) + (1 - c) * betaCoeff α t ≤
      Real.sqrt (1 - cumAlpha α t)) :
    entropyThreshold α t ((1 - c) ^ 2) ≤ c ^ 2 := by
  let D : ℝ := gammaCoeff α (t - 1) ^ 2 - betaCoeff α t * gammaCoeff α (t - 1)
  have hDneg : D < 0 := gamma_sq_sub_beta_mul_gamma_neg α hpos hlt ht
  have h1m : 0 ≤ 1 - cumAlpha α t := (one_sub_cumAlpha_pos α hpos hlt (by omega)).le
  have hnonneg : 0 ≤ c * gammaCoeff α (t - 1) + (1 - c) * betaCoeff α t :=
    add_nonneg (mul_nonneg hc0 (gammaCoeff_nonneg α (t - 1)))
      (mul_nonneg (sub_nonneg.mpr hc1) (betaCoeff_pos α hpos hlt (by omega)).le)
  have hsq : (c * gammaCoeff α (t - 1) + (1 - c) * betaCoeff α t) ^ 2 ≤ 1 - cumAlpha α t := by
    calc (c * gammaCoeff α (t - 1) + (1 - c) * betaCoeff α t) ^ 2
        ≤ Real.sqrt (1 - cumAlpha α t) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg (1 - cumAlpha α t)]) hcomb
      _ = 1 - cumAlpha α t := Real.sq_sqrt h1m
  rw [entropyThreshold_def]
  change (1 - cumAlpha α t - betaCoeff α t * gammaCoeff α (t - 1)) / D -
      ((betaCoeff α t ^ 2 - betaCoeff α t * gammaCoeff α (t - 1)) / D) * (1 - c) ^ 2 ≤ c ^ 2
  rw [div_mul_eq_mul_div, div_sub_div_same, div_le_iff_of_neg hDneg]
  dsimp only [D]
  nlinarith

private theorem cddmPaperAlpha_52_bounds :
    (81 / 100 : ℝ) ≤ cddmPaperAlpha 52 ∧
      (1 / 1000 : ℝ) ≤ 1 - cddmPaperAlpha 52 ∧
      (4 / 5 : ℝ) ≤ cumAlpha cddmPaperAlpha 51 := by
  have h52 : cddmPaperAlpha 52 = 9999 / 10000 - (51 / 999 : ℝ) * (199 / 10000) := by
    norm_num [cddmPaperAlpha_def, linearAlphaSchedule_def]
  refine ⟨by rw [h52]; norm_num, by rw [h52]; norm_num, ?_⟩
  have hanti := linearAlphaSchedule_strictAntiOn (9999 / 10000) (9800 / 10000)
    (by norm_num) (by omega : 2 ≤ 1000)
  have hlow : ∀ i ∈ Finset.Icc 1 51, (1 + (-1 / 500 : ℝ)) ≤ cddmPaperAlpha i := by
    intro i hi
    have hi_b := Finset.mem_Icc.mp hi
    have hi_le : i ≤ 1000 := by omega
    rw [cddmPaperAlpha_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi_le h)]
    have h52_mem : (52 : ℕ) ∈ (Finset.Icc 1 1000 : Set ℕ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hi_mem : i ∈ (Finset.Icc 1 1000 : Set ℕ) :=
      Finset.mem_Icc.mpr ⟨hi_b.1, hi_le⟩
    have hle : linearAlphaSchedule (9999 / 10000) (9800 / 10000) 1000 52 ≤
        linearAlphaSchedule (9999 / 10000) (9800 / 10000) 1000 i :=
      hanti.antitoneOn hi_mem h52_mem (by omega)
    have h52_lin : (1 + (-1 / 500 : ℝ)) ≤
        linearAlphaSchedule (9999 / 10000) (9800 / 10000) 1000 52 := by
      norm_num [linearAlphaSchedule_def]
    exact h52_lin.trans hle
  have hprod_aux :
      ∀ n ≤ 51, (1 + (-1 / 500 : ℝ)) ^ n ≤ ∏ i ∈ Finset.Icc 1 n, cddmPaperAlpha i := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
      exact mul_le_mul (ih (by omega))
        (hlow (n + 1) (Finset.mem_Icc.mpr ⟨by omega, hn⟩))
        (by norm_num) (cumAlpha_pos cddmPaperAlpha cddmPaperAlpha_pos n).le
  have hprod : (1 + (-1 / 500 : ℝ)) ^ 51 ≤ cumAlpha cddmPaperAlpha 51 := by
    rw [cumAlpha_def]
    exact hprod_aux 51 le_rfl
  have hbern : (4 / 5 : ℝ) ≤ (1 + (-1 / 500 : ℝ)) ^ 51 := by
    have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ -1 / 500) 51
    linarith
  exact hbern.trans hprod

private theorem entropyThreshold_cddmPaperAlpha_52_le :
    entropyThreshold cddmPaperAlpha 52 (1 / 100000000) ≤ (9999 / 10000) ^ 2 := by
  obtain ⟨hα52_low, hα52_gap, hcum51⟩ := cddmPaperAlpha_52_bounds
  have hpos := cddmPaperAlpha_pos
  have hlt := cddmPaperAlpha_lt_one
  have h1m52_pos : 0 < 1 - cumAlpha cddmPaperAlpha 52 :=
    one_sub_cumAlpha_pos cddmPaperAlpha hpos hlt (by omega)
  have h1m52_le : 1 - cumAlpha cddmPaperAlpha 52 ≤ 1 := by
    linarith [cumAlpha_pos cddmPaperAlpha hpos 52]
  have hsplit : 1 - cumAlpha cddmPaperAlpha 52 =
      gammaCoeff cddmPaperAlpha 51 ^ 2 +
        cumAlpha cddmPaperAlpha 51 * (1 - cddmPaperAlpha 52) := by
    rw [gammaCoeff_def, Real.sq_sqrt (one_sub_cumAlpha_pos cddmPaperAlpha hpos hlt (by omega)).le,
      show cumAlpha cddmPaperAlpha 52 = cumAlpha cddmPaperAlpha 51 * cddmPaperAlpha 52 from
        cumAlpha_succ cddmPaperAlpha 51]
    ring
  have hgamma_sq : gammaCoeff cddmPaperAlpha 51 ^ 2 ≤
      ((2499 / 2500 : ℝ) * Real.sqrt (1 - cumAlpha cddmPaperAlpha 52)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1m52_pos.le]
    nlinarith
  have hgamma : gammaCoeff cddmPaperAlpha 51 ≤
      (2499 / 2500 : ℝ) * Real.sqrt (1 - cumAlpha cddmPaperAlpha 52) := by
    have hsqrt_sq :
        Real.sqrt (gammaCoeff cddmPaperAlpha 51 ^ 2) ≤
          Real.sqrt (((2499 / 2500 : ℝ) * Real.sqrt (1 - cumAlpha cddmPaperAlpha 52)) ^ 2) :=
      Real.sqrt_le_sqrt hgamma_sq
    rwa [Real.sqrt_sq (gammaCoeff_nonneg cddmPaperAlpha 51),
      Real.sqrt_sq (by positivity)] at hsqrt_sq
  have hbeta : betaCoeff cddmPaperAlpha 52 ≤
      (10 / 9 : ℝ) * Real.sqrt (1 - cumAlpha cddmPaperAlpha 52) := by
    rw [betaCoeff_def, div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h910 : (9 / 10 : ℝ) ≤ Real.sqrt (cddmPaperAlpha 52) := by
      have hs := Real.sqrt_le_sqrt hα52_low
      rwa [show Real.sqrt (81 / 100 : ℝ) = 9 / 10 by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)]; norm_num] at hs
    rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr (hpos 52))]
    linarith
  have hcomb : (9999 / 10000 : ℝ) * gammaCoeff cddmPaperAlpha 51 +
      (1 - (9999 / 10000 : ℝ)) * betaCoeff cddmPaperAlpha 52 ≤
      Real.sqrt (1 - cumAlpha cddmPaperAlpha 52) := by
    nlinarith [Real.sqrt_nonneg (1 - cumAlpha cddmPaperAlpha 52)]
  simpa only [show (1 - (9999 / 10000 : ℝ)) ^ 2 = (1 / 100000000 : ℝ) by norm_num] using
    entropyThreshold_le_sq_of_linear_comb hpos hlt (by omega : 2 ≤ 52) (by norm_num) (by norm_num)
      hcomb

private theorem toEuclideanLin_inv_mul_cancel {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAB : A * B = 1) (v : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin (B.toEuclideanLin v) = v := by
  ext j
  change (A *ᵥ (B *ᵥ v.ofLp)) j = v.ofLp j
  rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]

/-- Concrete non-degenerate intended-domain witness (`k = 2`, `T = 1000`, `t = 52`) demonstrating
joint satisfiability of the channel model, transmit power constraint, positive-definite Bayes
posterior covariance, conditional differential entropy reduction at `t = div2kMaxStep = 52`, and
exact multi-step channel noise cancellation. -/
theorem intended_domain_nonvacuity_witness :
    let k : ℕ := 2
    let h_c : Fin k → ℂ := ![1 + Complex.I, (2 : ℂ)]
    let σ : ℝ := 1 / 2
    let α : ℕ → ℝ := cddmPaperAlpha
    let t : ℕ := div2kMaxStep
    let τ : ℝ := 1 / 100000000
    let W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ := mmseNoiseMatrix h_c σ
    let x₀ : EuclideanSpace ℝ (Fin (2 * k)) := WithLp.toLp 2 ![1, -1 / 2, 1 / 4, -1 / 8]
    let epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)) :=
      fun x_t s ↦ ((9999 / 10000 : ℝ) / Real.sqrt (1 - cumAlpha α s)) •
        (W_n⁻¹.toEuclideanLin (x_t - Real.sqrt (cumAlpha α s) • x₀))
    let codec : SemanticCodec (EuclideanSpace ℝ (Fin (2 * k))) k :=
      { encode := fun x ↦ (1 / 2 : ℝ) • x
        decode := fun y ↦ (2 : ℝ) • y
        noisePred := fun x_t s ↦ (1 / Real.sqrt (1 - cumAlpha α s)) •
          (W_n⁻¹.toEuclideanLin (x_t - Real.sqrt (cumAlpha α s) • initialSource h_c σ
            ((1 / 2 : ℝ) • x₀))) }
    HasTransmitPowerBound (Measure.dirac x₀) (fun s ↦ realToComplexSymbols k (codec.encode s)) ∧
      (W_n ^ 2).PosDef ∧
      (bayesPosteriorCovScalar α t • W_n ^ 2).PosDef ∧
      (∀ i : Fin (2 * k),
        MeasureTheory.MemLp
          (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦
            epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
              Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i)
          2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) ∧
        HasCoordLossBound α W_n x₀ epsTheta t i τ ∧
        HasZeroMeanNoisePred α W_n x₀ epsTheta t i ∧
        InformationTheory.diffEntropy (reverseCoordLaw α W_n x₀ epsTheta t i) ≤
          InformationTheory.diffEntropy (forwardCoordLaw α W_n x₀ t i)) ∧
      (∀ ε : EuclideanSpace ℝ (Fin (2 * k)),
        codec.decode
            (sampleCDDM α W_n codec.noisePred t
              (forwardReparam α W_n (initialSource h_c σ (codec.encode x₀)) t ε)) =
          codec.decode (initialSource h_c σ (codec.encode x₀))) := by
  intro k h_c σ α t τ W_n x₀ epsTheta codec
  have hh : ∀ i : Fin k, h_c i ≠ 0 := by
    intro i
    fin_cases i
    · intro h0
      have hre := congrArg Complex.re h0
      norm_num [h_c] at hre
    · norm_num [h_c]
  have hWn_diag : ∀ j : Fin (2 * k), W_n j j ≠ 0 :=
    mmseNoiseMatrix_diag_ne_zero h_c σ hh
  have hWn_inv_mul : W_n⁻¹ * W_n = 1 := by
    let d : Fin (2 * k) → ℝ := fun j ↦ W_n j j
    have hdiag : W_n = Matrix.diagonal d := by
      ext j₁ j₂
      by_cases hij : j₁ = j₂
      · subst hij; simp [d]
      · simp [W_n, mmseNoiseMatrix_apply_of_ne h_c σ hij, Matrix.diagonal_apply_ne _ hij]
    have hmul_r : Matrix.diagonal d * Matrix.diagonal (fun j ↦ (d j)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun j ↦ mul_inv_cancel₀ (hWn_diag j))
    have hmul_l : Matrix.diagonal (fun j ↦ (d j)⁻¹) * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun j ↦ inv_mul_cancel₀ (hWn_diag j))
    have hinv : W_n⁻¹ = Matrix.diagonal (fun j ↦ (d j)⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hdiag]
      exact hmul_r
    rw [hinv, hdiag]
    exact hmul_l
  have hpower : HasTransmitPowerBound (Measure.dirac x₀)
      (fun s ↦ realToComplexSymbols k (codec.encode s)) := by
    rw [hasTransmitPowerBound_realToComplexSymbols,
      MeasureTheory.integral_dirac (fun s ↦ ‖codec.encode s‖ ^ 2) x₀]
    dsimp only [codec]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, EuclideanSpace.norm_sq_eq]
    have hx₀_norm : (∑ i : Fin (2 * k), ‖x₀ i‖ ^ 2) = 85 / 64 := by
      change (∑ i : Fin 4, ‖x₀ i‖ ^ 2) = 85 / 64
      rw [Fin.sum_univ_four]
      norm_num [x₀]
    rw [hx₀_norm]
    norm_num
  have hWn2_pd : (W_n ^ 2).PosDef := posDef_sq_mmseNoiseMatrix h_c σ hh
  have hpost_pd : (bayesPosteriorCovScalar α t • W_n ^ 2).PosDef :=
    bayesPosteriorCov_posDef h_c σ hh α cddmPaperAlpha_pos cddmPaperAlpha_lt_one
      (by norm_num [t, div2kMaxStep])
  have hent : ∀ i : Fin (2 * k),
      MeasureTheory.MemLp
        (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦
          epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
            Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i)
        2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) ∧
      HasCoordLossBound α W_n x₀ epsTheta t i τ ∧
      HasZeroMeanNoisePred α W_n x₀ epsTheta t i ∧
      InformationTheory.diffEntropy (reverseCoordLaw α W_n x₀ epsTheta t i) ≤
        InformationTheory.diffEntropy (forwardCoordLaw α W_n x₀ t i) := by
    intro i
    have h1m_pos : 0 < 1 - cumAlpha α t :=
      one_sub_cumAlpha_pos α cddmPaperAlpha_pos cddmPaperAlpha_lt_one
        (by norm_num [t, div2kMaxStep])
    have hsqrt_ne : Real.sqrt (1 - cumAlpha α t) ≠ 0 := (Real.sqrt_pos.mpr h1m_pos).ne'
    have heps_eval : ∀ ε : EuclideanSpace ℝ (Fin (2 * k)),
        epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
          Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t =
          (9999 / 10000 : ℝ) • ε := fun ε ↦ by
      dsimp only [epsTheta]
      rw [add_sub_cancel_left, map_smul, toEuclideanLin_inv_mul_cancel hWn_inv_mul, smul_smul,
        div_mul_cancel₀ _ hsqrt_ne]
    have hcoord_eval : (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦
        epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
          Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i) =
        fun ε ↦ (9999 / 10000 : ℝ) * ε i := funext fun ε ↦ by
      rw [heps_eval ε, PiLp.smul_apply, smul_eq_mul]
    have hmem : MeasureTheory.MemLp
        (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦
          epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
            Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i)
        2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) := by
      rw [hcoord_eval]
      exact (memLp_coord_stdGaussian_witness i).const_mul (9999 / 10000 : ℝ)
    have hloss : HasCoordLossBound α W_n x₀ epsTheta t i τ := by
      rw [hasCoordLossBound_iff]
      simp_rw [heps_eval, PiLp.smul_apply, smul_eq_mul]
      have hsq_fn : (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦
          (ε i - (9999 / 10000 : ℝ) * ε i) ^ 2) =
          fun ε ↦ (1 / 100000000 : ℝ) * (ε i) ^ 2 := funext fun ε ↦ by ring
      rw [hsq_fn, integral_const_mul, integral_coord_sq_stdGaussian_witness i]
      norm_num [τ]
    have hmean : HasZeroMeanNoisePred α W_n x₀ epsTheta t i := by
      rw [hasZeroMeanNoisePred_iff]
      simp_rw [heps_eval, PiLp.smul_apply, smul_eq_mul]
      rw [integral_const_mul, integral_coord_stdGaussian_witness i, mul_zero]
    have hthresh : (∫ ε : EuclideanSpace ℝ (Fin (2 * k)),
        (epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
          Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i) ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) ≥
        entropyThreshold α t τ := by
      simp_rw [heps_eval, PiLp.smul_apply, smul_eq_mul]
      have hsq_fn : (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦
          ((9999 / 10000 : ℝ) * ε i) ^ 2) =
          fun ε ↦ (9999 / 10000 : ℝ) ^ 2 * (ε i) ^ 2 := funext fun ε ↦ by ring
      rw [hsq_fn, integral_const_mul, integral_coord_sq_stdGaussian_witness i, mul_one]
      exact entropyThreshold_cddmPaperAlpha_52_le
    have hW_eq : W_n = Matrix.diagonal (fun j : Fin (2 * k) ↦ W_n j j) := by
      ext j₁ j₂
      by_cases hij : j₁ = j₂
      · subst hij; simp
      · simp [W_n, mmseNoiseMatrix_apply_of_ne h_c σ hij, Matrix.diagonal_apply_ne _ hij]
    have hred := conditional_entropy_reduction_of_ge_two α cddmPaperAlpha_pos cddmPaperAlpha_lt_one
      W_n hW_eq x₀ epsTheta (by norm_num [t, div2kMaxStep] : 2 ≤ t) i (hWn_diag i)
      hmem hloss hmean hthresh
    exact ⟨hmem, hloss, hmean, hred⟩
  have hrec : ∀ ε : EuclideanSpace ℝ (Fin (2 * k)),
      codec.decode
          (sampleCDDM α W_n codec.noisePred t
            (forwardReparam α W_n (initialSource h_c σ (codec.encode x₀)) t ε)) =
        codec.decode (initialSource h_c σ (codec.encode x₀)) := by
    intro ε
    congr 1
    refine sampleCDDM_exact_recovery α cddmPaperAlpha_pos W_n
      (initialSource h_c σ (codec.encode x₀)) ε codec.noisePred t ?_
    intro s hs
    have hs_pos : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have h1m_pos : 0 < 1 - cumAlpha α s :=
      one_sub_cumAlpha_pos α cddmPaperAlpha_pos cddmPaperAlpha_lt_one hs_pos
    have hsqrt_ne : Real.sqrt (1 - cumAlpha α s) ≠ 0 := (Real.sqrt_pos.mpr h1m_pos).ne'
    dsimp only [codec]
    rw [forwardReparam_def, add_sub_cancel_left, map_smul,
      toEuclideanLin_inv_mul_cancel hWn_inv_mul, smul_smul, div_mul_cancel₀ _ hsqrt_ne, one_smul]
  exact ⟨hpower, hWn2_pd, hpost_pd, hent, hrec⟩

end Papers.arxiv_2309_08895
