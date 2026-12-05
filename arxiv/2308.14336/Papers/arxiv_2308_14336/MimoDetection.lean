module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yifeng Xiong, Fan Liu, and Marco Lops, "Generalized Deterministic-Random Tradeoff in Integrated
Sensing and Communications: The Sensing-Optimal Operating Point", arXiv:2308.14336 (v1),
https://arxiv.org/abs/2308.14336. Original paper copyright (c) 2023 Yifeng Xiong, Fan Liu, and
Marco Lops, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2308_14336.GeneralTradeoff
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Colocated MIMO Radar Binary Detection and Fixed-Power Sensing-Optimal Covariance

Formalization of Section 3.1 and the first half of Section 3.2 of Y. Xiong, F. Liu, and M. Lops,
*"Generalized Deterministic-Random Tradeoff in Integrated Sensing and Communications: The
Sensing-Optimal Operating Point"* (`arXiv:2308.14336v1`).

## Main declarations

- **Signal model & CFAR** (`sync_icassp.tex:231--247`): `mimoRadarReceivedSignal`,
  `whiteNoiseVecCov`, `hasLaw_mimoRadarReceivedSignal_cond`, `cfarTestStatistic`,
  `cfarDetectorDecision`, `besselI_zero_left_eq_integral_exp_mul_cos`, `strictMonoOn_besselI_zero`,
  `likelihoodRatioIntegrand`, `integral_uniformMeasure_complexGaussianPDFReal_ratio`,
  `likelihoodRatio_avg_le_iff_cfarTestStatistic_le`,
  `cfarDetectorDecision_iff_marginalLikelihoodRatio_ge`.
- **Exponential laws, SNR & Note 3** (`sync_icassp.tex:248--273`): `trace_channelCov_re_eq`,
  `mul_trace_channel_sampleCovariance_re`, `testStatMeanH0`, `testStatMeanH1`,
  `paperTestStatMeanH1`, `radarSNR`, `falseAlarmProb`, `detectionProbFromThreshold`,
  `detectionProb`, `h0NoiseMeasure`, `hasLaw_cfarTestStatistic_H0`, `integral_cfarTestStatistic_H0`,
  `prob_gt_cfarTestStatistic_H0`, `rayleighH1Cov`, `rayleighH1Measure`, `rayleighReceivedSignal`,
  `hasLaw_rayleighScatter_H1`, `hasLaw_cfarTestStatistic_H1`, `integral_cfarTestStatistic_H1`,
  `prob_gt_cfarTestStatistic_H1`, `prob_gt_H1_eq_detectionProb_prob_gt_H0`,
  `erratum3_testStatMeanH1_missing_N0`.
- **Fixed-power optimization (Eqs. (21)--(25))** (`sync_icassp.tex:274--303`):
  `fixedPowerCovSet`, `maximizes_detectionProb_iff_maximizes_channelTrace`,
  `trace_mul_re_le_maxEigenvalue_mul_trace`, `trace_channelCov_le_maxEigenvalue_mul_power`,
  `trace_mul_re_eq_maxEigenvalue_mul_trace_iff`, `eigenspaceCov`,
  `maximizes_channelTrace_eigenspaceCov`, `maximizes_detectionProb_eigenspaceCov`,
  `exists_eigenspaceCov_eq_of_maximizes_channelTrace`, `rankOneOptCov`,
  `eq_rankOneOptCov_of_unique_maxEigenvalue`, `principalEigenspaceDiagDist`,
  `ae_mem_optSliceSet_principalEigenspaceDiagDist`,
  `principalEigenspaceDiagDist_fin_one_eq_dirac`, `eq_dirac_rankOneOptCov_of_ae_mem_optSliceSet`.
- **Formalization note (Note 3, `sync_icassp.tex:253`)**: Omits $N_0$ in the second term of
  $\mathbb{E}[Z \mid \mathcal{H}_1]$ (`testStatMeanH1` vs. `paperTestStatMeanH1`; witness
  `erratum3_testStatMeanH1_missing_N0`; see
  `Papers/arxiv-2308.14336/README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2308_14336

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder Matrix

/-! ### Section 3.1: Colocated MIMO Radar Signal Model and CFAR Detector -/

section SignalModelAndCFAR

/-- Received sensing signal matrix $\mathbf{Y}_{\mathrm{s}} = A e^{j\theta} \mathbf{H}_{\mathrm{s}}
\mathbf{X} + \mathbf{W}$ (line 234). -/
noncomputable def mimoRadarReceivedSignal {Ns M T : ℕ} (A θ : ℝ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ)
    (W : Matrix (Fin Ns) (Fin T) ℂ) : Matrix (Fin Ns) (Fin T) ℂ :=
  ((A : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • (Hs * X) + W
theorem mimoRadarReceivedSignal_def {Ns M T : ℕ} (A θ : ℝ) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (X : Matrix (Fin M) (Fin T) ℂ) (W : Matrix (Fin Ns) (Fin T) ℂ) :
    mimoRadarReceivedSignal A θ Hs X W =
      ((A : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • (Hs * X) + W := by rfl
@[simp, grind =]
theorem mimoRadarReceivedSignal_zero_amplitude {Ns M T : ℕ} (θ : ℝ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ)
    (W : Matrix (Fin Ns) (Fin T) ℂ) :
    mimoRadarReceivedSignal 0 θ Hs X W = W := by simp [mimoRadarReceivedSignal_def]

/-- CFAR matched-filter test statistic $Z = |\mathrm{Tr}(\mathbf{Y}_{\mathrm{s}}^{\mathrm{H}}
\mathbf{H}_{\mathrm{s}} \mathbf{X})|^2$ (Eq. (19)). -/
noncomputable def cfarTestStatistic {Ns M T : ℕ} (Ys : Matrix (Fin Ns) (Fin T) ℂ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ) : ℝ :=
  Complex.normSq (Matrix.trace (Ys.conjTranspose * (Hs * X)))
theorem cfarTestStatistic_def {Ns M T : ℕ} (Ys : Matrix (Fin Ns) (Fin T) ℂ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ) : cfarTestStatistic Ys Hs X =
      Complex.normSq (Matrix.trace (Ys.conjTranspose * (Hs * X))) := by rfl
theorem cfarTestStatistic_nonneg {Ns M T : ℕ} (Ys : Matrix (Fin Ns) (Fin T) ℂ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ) :
    0 ≤ cfarTestStatistic Ys Hs X := by rw [cfarTestStatistic_def]; exact Complex.normSq_nonneg _
@[simp, grind =]
theorem cfarTestStatistic_zero_left {Ns M T : ℕ} (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (X : Matrix (Fin M) (Fin T) ℂ) : cfarTestStatistic 0 Hs X = 0 := by simp [cfarTestStatistic_def]
@[simp, grind =]
theorem cfarTestStatistic_zero_right {Ns M T : ℕ} (Ys : Matrix (Fin Ns) (Fin T) ℂ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) :
    cfarTestStatistic Ys Hs 0 = 0 := by simp [cfarTestStatistic_def]

/-- Trace inner-product decomposition (Eq. (19)). -/
theorem trace_conjTranspose_mul_eq_sum_col_dotProduct {Ns M T : ℕ}
    (Ys : Matrix (Fin Ns) (Fin T) ℂ) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (X : Matrix (Fin M) (Fin T) ℂ) : Matrix.trace (Ys.conjTranspose * (Hs * X)) =
      ∑ i : Fin T, star (Ys.col i) ⬝ᵥ (Hs *ᵥ X.col i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dotProduct, Pi.star_apply, Matrix.col_apply, Matrix.mulVec]

/-- Column-sum representation of the CFAR test statistic $Z$ (Eq. (19)). -/
theorem cfarTestStatistic_eq_normSq_sum_col {Ns M T : ℕ} (Ys : Matrix (Fin Ns) (Fin T) ℂ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ) : cfarTestStatistic Ys Hs X =
      Complex.normSq (∑ i : Fin T, star (Ys.col i) ⬝ᵥ (Hs *ᵥ X.col i)) := by
  rw [cfarTestStatistic_def, trace_conjTranspose_mul_eq_sum_col_dotProduct]

/-- The CFAR threshold detector decision predicate $Z \ge \lambda$ (Eq. (19)). -/
def cfarDetectorDecision {Ns M T : ℕ} (Ys : Matrix (Fin Ns) (Fin T) ℂ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ) (lam : ℝ) : Prop :=
  lam ≤ cfarTestStatistic Ys Hs X
theorem cfarDetectorDecision_def {Ns M T : ℕ} (Ys : Matrix (Fin Ns) (Fin T) ℂ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ) (lam : ℝ) :
    cfarDetectorDecision Ys Hs X lam = (lam ≤ cfarTestStatistic Ys Hs X) := by rfl
@[simp, grind =]
theorem cfarDetectorDecision_iff {Ns M T : ℕ} (Ys : Matrix (Fin Ns) (Fin T) ℂ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ) (lam : ℝ) :
    cfarDetectorDecision Ys Hs X lam ↔ lam ≤ cfarTestStatistic Ys Hs X := by rfl

end SignalModelAndCFAR

/-! ### White Gaussian Noise, Bessel $I_0$, and Phase-Marginalized Likelihood Ratio -/

section LikelihoodRatioAndBesselI0

/-- White complex Gaussian noise covariance $N_0 \mathbf{I}$ on flattened observations. -/
def whiteNoiseVecCov (Ns T : ℕ) (N0 : ℝ) : Matrix (Fin Ns × Fin T) (Fin Ns × Fin T) ℂ :=
  (N0 : ℂ) • (1 : Matrix (Fin Ns × Fin T) (Fin Ns × Fin T) ℂ)
theorem whiteNoiseVecCov_def (Ns T : ℕ) (N0 : ℝ) : whiteNoiseVecCov Ns T N0 =
    (N0 : ℂ) • (1 : Matrix (Fin Ns × Fin T) (Fin Ns × Fin T) ℂ) := by rfl
@[simp, grind =]
theorem whiteNoiseVecCov_apply (Ns T : ℕ) (N0 : ℝ) (p q : Fin Ns × Fin T) :
    whiteNoiseVecCov Ns T N0 p q = if p = q then (N0 : ℂ) else 0 := by
  simp [whiteNoiseVecCov_def, Matrix.one_apply]
theorem posSemidef_whiteNoiseVecCov {Ns T : ℕ} {N0 : ℝ} (hN0 : 0 ≤ N0) :
    (whiteNoiseVecCov Ns T N0).PosSemidef := by
  rw [whiteNoiseVecCov_def]; exact Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨hN0, rfl⟩)
theorem posDef_whiteNoiseVecCov {Ns T : ℕ} {N0 : ℝ} (hN0 : 0 < N0) :
    (whiteNoiseVecCov Ns T N0).PosDef := by
  rw [whiteNoiseVecCov_def]; exact Matrix.PosDef.one.smul (Complex.pos_iff.mpr ⟨hN0, rfl⟩)

private lemma whiteNoiseVecCov_inv {Ns T : ℕ} {N0 : ℝ} (hN0 : N0 ≠ 0) :
    (whiteNoiseVecCov Ns T N0)⁻¹ =
      ((N0 : ℂ)⁻¹) • (1 : Matrix (Fin Ns × Fin T) (Fin Ns × Fin T) ℂ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [whiteNoiseVecCov_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hN0), one_smul]

private lemma whiteNoiseVecCov_quadForm_re {Ns T : ℕ} {N0 : ℝ} (hN0 : N0 ≠ 0)
    (v : Fin Ns × Fin T → ℂ) : (star v ⬝ᵥ ((whiteNoiseVecCov Ns T N0)⁻¹ *ᵥ v)).re =
      N0⁻¹ * ∑ p : Fin Ns × Fin T, Complex.normSq (v p) := by
  rw [whiteNoiseVecCov_inv hN0, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, ← Complex.ofReal_inv]
  have hdot : star v ⬝ᵥ v = ∑ p : Fin Ns × Fin T, (Complex.normSq (v p) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hdot, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [Complex.re_sum, Complex.ofReal_re]

/-- Under $\mathcal{H}_1$ conditioned on $(A, \theta)$, white Gaussian noise produces
$\mathcal{CN}(A e^{j\theta}\mathrm{vec}(\mathbf{H}_{\mathrm{s}}\mathbf{X}), N_0 \mathbf{I})$
(line 234). -/
theorem hasLaw_mimoRadarReceivedSignal_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ns M T : ℕ} (A θ : ℝ) {N0 : ℝ} (hN0 : 0 ≤ N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (X : Matrix (Fin M) (Fin T) ℂ) {W : Ω → Matrix (Fin Ns) (Fin T) ℂ}
    (hW : HasLaw (fun ω (p : Fin Ns × Fin T) ↦ W ω p.1 p.2)
      (properComplexGaussianMeasure 0 (whiteNoiseVecCov Ns T N0)) P) :
    HasLaw (fun ω (p : Fin Ns × Fin T) ↦ mimoRadarReceivedSignal A θ Hs X (W ω) p.1 p.2)
      (properComplexGaussianMeasure
        (fun p ↦ ((A : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * (Hs * X) p.1 p.2)
        (whiteNoiseVecCov Ns T N0)) P := by
  let c : Fin Ns × Fin T → ℂ :=
    fun p ↦ ((A : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * (Hs * X) p.1 p.2
  rw [show (fun ω (p : Fin Ns × Fin T) ↦ mimoRadarReceivedSignal A θ Hs X (W ω) p.1 p.2) =
      fun ω ↦ (1 : Matrix (Fin Ns × Fin T) (Fin Ns × Fin T) ℂ) *ᵥ
        (fun p ↦ W ω p.1 p.2) + c by funext ω p; simp [mimoRadarReceivedSignal_def, c, add_comm]]
  simpa only [Matrix.mulVec_zero, zero_add, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_one] using
    hW.affine_properComplexGaussianMeasure (posSemidef_whiteNoiseVecCov hN0) 1 c

/-- Integral representation
$I_0(u) = \frac{1}{2\pi}\int_{-\pi}^{\pi} e^{u\cos\theta}\,\mathrm{d}\theta$ (lines 239--244). -/
theorem besselI_zero_left_eq_integral_exp_mul_cos (u : ℝ) : Real.besselI 0 u =
    (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, Real.exp (u * Real.cos θ) := by
  have hint := Real.integral_exp_mul_cos_mul_cos u 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hint
  rw [hint, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
@[simp, grind =]
theorem besselI_zero_neg (u : ℝ) : Real.besselI 0 (-u) = Real.besselI 0 u := by
  have hs1 := Real.hasSum_besselI_natCast 0 (-u); have hs2 := Real.hasSum_besselI_natCast 0 u
  simp only [Nat.cast_zero, add_zero] at hs1 hs2
  simp_rw [neg_div, (even_two_mul _).neg_pow] at hs1; exact hs1.unique hs2
/-- Strict monotonicity of `Real.besselI 0` on $[0, \infty)$. -/
theorem strictMonoOn_besselI_zero : StrictMonoOn (Real.besselI 0) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (by simpa only [Nat.cast_zero] using (Real.continuous_besselI_natCast 0).continuousOn)
    fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  have hderiv := Real.hasDerivAt_besselI 0 hx.ne'
  simp only [zero_div, zero_mul, add_zero, zero_add] at hderiv
  rw [hderiv.deriv]; exact Real.besselI_pos (by norm_num) hx
theorem monotoneOn_besselI_zero : MonotoneOn (Real.besselI 0) (Set.Ici 0) :=
  strictMonoOn_besselI_zero.monotoneOn

/-- Phase-marginalized likelihood ratio integrand
$\exp(-\frac{A^2}{N_0} E)\, I_0(\frac{2A}{N_0} r)$ (lines 239--242). -/
noncomputable def likelihoodRatioIntegrand (A N0 signalEnergy corrMag : ℝ) : ℝ :=
  Real.exp (-(A ^ 2 / N0) * signalEnergy) * Real.besselI 0 (2 * A / N0 * corrMag)
theorem likelihoodRatioIntegrand_def (A N0 signalEnergy corrMag : ℝ) :
    likelihoodRatioIntegrand A N0 signalEnergy corrMag =
      Real.exp (-(A ^ 2 / N0) * signalEnergy) * Real.besselI 0 (2 * A / N0 * corrMag) := by rfl
theorem likelihoodRatioIntegrand_pos (A N0 signalEnergy corrMag : ℝ) :
    0 < likelihoodRatioIntegrand A N0 signalEnergy corrMag := by
  rw [likelihoodRatioIntegrand_def]; exact mul_pos (Real.exp_pos _) (Real.besselI_zero_left_pos _)

/-- **Exact phase marginalization of the MIMO radar likelihood ratio** (lines 234--244). -/
theorem integral_uniformMeasure_complexGaussianPDFReal_ratio {Ns M T : ℕ}
    (A : ℝ) {N0 : ℝ} (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (X : Matrix (Fin M) (Fin T) ℂ) (Ys : Matrix (Fin Ns) (Fin T) ℂ) :
    (∫ θ, properComplexGaussianPDFReal
        (fun p ↦ ((A : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * (Hs * X) p.1 p.2)
        (whiteNoiseVecCov Ns T N0) (fun p ↦ Ys p.1 p.2) /
      properComplexGaussianPDFReal 0 (whiteNoiseVecCov Ns T N0) (fun p ↦ Ys p.1 p.2)
      ∂uniformMeasure (-Real.pi) Real.pi) = likelihoodRatioIntegrand A N0
        (∑ i : Fin Ns, ∑ t : Fin T, Complex.normSq ((Hs * X) i t))
        (Real.sqrt (cfarTestStatistic Ys Hs X)) := by
  let w : ℂ := ∑ p : Fin Ns × Fin T, star (Ys p.1 p.2) * (Hs * X) p.1 p.2
  let E : ℝ := ∑ i : Fin Ns, ∑ t : Fin T, Complex.normSq ((Hs * X) i t)
  have hE : ∑ p : Fin Ns × Fin T, Complex.normSq ((Hs * X) p.1 p.2) = E :=
    Fintype.sum_prod_type fun p : Fin Ns × Fin T ↦ Complex.normSq ((Hs * X) p.1 p.2)
  have hnorm_w : ‖w‖ = Real.sqrt (cfarTestStatistic Ys Hs X) := by
    have hw : w = Matrix.trace (Ys.conjTranspose * (Hs * X)) := by
      simp only [w, Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply]; rw [Finset.sum_comm]
    rw [hw, cfarTestStatistic_def, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hden_pos : 0 < Real.pi ^ Fintype.card (Fin Ns × Fin T) * (whiteNoiseVecCov Ns T N0).det.re :=
    mul_pos (pow_pos Real.pi_pos _) (Complex.pos_iff.mp (posDef_whiteNoiseVecCov hN0).det_pos).1
  have hintegrand (θ : ℝ) : properComplexGaussianPDFReal
        (fun p ↦ ((A : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * (Hs * X) p.1 p.2)
        (whiteNoiseVecCov Ns T N0) (fun p ↦ Ys p.1 p.2) /
      properComplexGaussianPDFReal 0 (whiteNoiseVecCov Ns T N0) (fun p ↦ Ys p.1 p.2) =
      Real.exp (-(A ^ 2 / N0) * E) * Real.exp ((2 * A / N0 *
        Real.sqrt (cfarTestStatistic Ys Hs X)) * Real.cos (θ + Complex.arg w)) := by
    let e : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    rw [properComplexGaussianPDFReal_of_posDef _ _ (posDef_whiteNoiseVecCov hN0),
      properComplexGaussianPDFReal_of_posDef 0 _ (posDef_whiteNoiseVecCov hN0),
      div_div_div_cancel_right₀ hden_pos.ne', ← Real.exp_sub, sub_zero,
      whiteNoiseVecCov_quadForm_re hN0.ne', whiteNoiseVecCov_quadForm_re hN0.ne']
    have hnormSq_e : Complex.normSq e = 1 := by
      rw [show e = Complex.exp ((θ : ℂ) * Complex.I) by simp [e, mul_comm],
        Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hterm (p : Fin Ns × Fin T) :
        Complex.normSq (Ys p.1 p.2 - ((A : ℂ) * e) * (Hs * X) p.1 p.2) =
          Complex.normSq (Ys p.1 p.2) - 2 * A * (e * (star (Ys p.1 p.2) * (Hs * X) p.1 p.2)).re +
            A ^ 2 * Complex.normSq ((Hs * X) p.1 p.2) := by
      rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
        hnormSq_e, mul_one, ← sq]
      have hc : (starRingEnd ℂ) (Ys p.1 p.2 * (starRingEnd ℂ) (((A : ℂ) * e) *
          (Hs * X) p.1 p.2)) = (A : ℂ) * (e * (star (Ys p.1 p.2) * (Hs * X) p.1 p.2)) := by
        rw [map_mul, Complex.conj_conj, RCLike.star_def]; ring
      rw [← Complex.conj_re (Ys p.1 p.2 * _), hc, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]; ring
    have hsum_sub : (∑ p : Fin Ns × Fin T, Complex.normSq (((fun q : Fin Ns × Fin T ↦
          Ys q.1 q.2) - fun q : Fin Ns × Fin T ↦ ((A : ℂ) * e) * (Hs * X) q.1 q.2) p)) =
        (∑ p : Fin Ns × Fin T, Complex.normSq (Ys p.1 p.2)) - 2 * A * (e * w).re + A ^ 2 * E := by
      simp_rw [Pi.sub_apply, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hE]
      rw [show e * w = ∑ p : Fin Ns × Fin T, e * (star (Ys p.1 p.2) * (Hs * X) p.1 p.2) from
        Finset.mul_sum _ _ _, Complex.re_sum]
    have hpolar : (e * w).re =
        Real.sqrt (cfarTestStatistic Ys Hs X) * Real.cos (θ + Complex.arg w) := by
      have harg : e * w = (‖w‖ : ℂ) * Complex.exp (((θ + Complex.arg w : ℝ) : ℂ) * Complex.I) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
        dsimp [e]; rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm Complex.I (θ : ℂ)]
        ring
      rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
        Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im, mul_zero,
        zero_mul, sub_zero, add_zero, hnorm_w]
    rw [hsum_sub, ← Real.exp_add]; congr 1; rw [hpolar]; ring
  simp_rw [hintegrand]
  rw [integral_uniformMeasure (by linarith [Real.pi_pos]), smul_eq_mul,
    intervalIntegral.integral_const_mul, sub_neg_eq_add, ← two_mul, ← mul_assoc,
    mul_comm ((2 * Real.pi)⁻¹) (Real.exp _), mul_assoc, likelihoodRatioIntegrand_def]; congr 1
  let f : ℝ → ℝ :=
    fun x ↦ Real.exp ((2 * A / N0 * Real.sqrt (cfarTestStatistic Ys Hs X)) * Real.cos x)
  have hper : Function.Periodic f (2 * Real.pi) := fun x ↦ by dsimp [f]; rw [Real.cos_periodic]
  have hper_eq := hper.intervalIntegral_add_eq (-Real.pi + Complex.arg w) (-Real.pi)
  rw [show -Real.pi + Complex.arg w + 2 * Real.pi = Real.pi + Complex.arg w by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper_eq
  rw [intervalIntegral.integral_comp_add_right f (Complex.arg w) (a := -Real.pi) (b := Real.pi),
    hper_eq, ← besselI_zero_left_eq_integral_exp_mul_cos]

theorem strictMonoOn_likelihoodRatioIntegrand {A N0 : ℝ} (hA : 0 < A) (hN0 : 0 < N0)
    (signalEnergy : ℝ) : StrictMonoOn (likelihoodRatioIntegrand A N0 signalEnergy) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt; rw [Set.mem_Ici] at hr₁ hr₂
  rw [likelihoodRatioIntegrand_def, likelihoodRatioIntegrand_def]; have hc : 0 < 2 * A / N0 := by
    positivity
  exact mul_lt_mul_of_pos_left (strictMonoOn_besselI_zero (mul_nonneg hc.le hr₁)
    (mul_nonneg hc.le hr₂) (mul_lt_mul_of_pos_left hlt hc)) (Real.exp_pos _)

theorem monotoneOn_likelihoodRatioIntegrand {A N0 : ℝ} (hA : 0 ≤ A) (hN0 : 0 < N0)
    (signalEnergy : ℝ) : MonotoneOn (likelihoodRatioIntegrand A N0 signalEnergy) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle; rw [Set.mem_Ici] at hr₁ hr₂
  rw [likelihoodRatioIntegrand_def, likelihoodRatioIntegrand_def]; have hc : 0 ≤ 2 * A / N0 := by
    positivity
  exact mul_le_mul_of_nonneg_left (monotoneOn_besselI_zero (mul_nonneg hc hr₁)
    (mul_nonneg hc hr₂) (mul_le_mul_of_nonneg_left hle hc)) (Real.exp_nonneg _)

theorem likelihoodRatioIntegrand_le_iff_sq_le {A N0 : ℝ} (hA : 0 < A) (hN0 : 0 < N0)
    (signalEnergy : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    likelihoodRatioIntegrand A N0 signalEnergy r₁ ≤
      likelihoodRatioIntegrand A N0 signalEnergy r₂ ↔ r₁ ^ 2 ≤ r₂ ^ 2 := by
  rw [(strictMonoOn_likelihoodRatioIntegrand hA hN0 signalEnergy).le_iff_le hr₁ hr₂]
  exact ⟨fun h ↦ pow_le_pow_left₀ hr₁ h 2, fun h ↦ le_of_pow_le_pow_left₀ (by decide) hr₂ h⟩

private lemma besselI_zero_le_exp_abs (u : ℝ) : Real.besselI 0 u ≤ Real.exp |u| := by
  rw [besselI_zero_left_eq_integral_exp_mul_cos]
  have hle : (∫ θ in (-Real.pi)..Real.pi, Real.exp (u * Real.cos θ)) ≤
      ∫ _ in (-Real.pi)..Real.pi, Real.exp |u| := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const fun θ _ ↦ ?_
    rw [Real.exp_le_exp]; exact (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg u) (Real.abs_cos_le_one θ))
  refine (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (by positivity))).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

private lemma cfarTestStatistic_le_normSq_mul {Ns M T : ℕ} (Ys : Matrix (Fin Ns) (Fin T) ℂ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ) :
    cfarTestStatistic Ys Hs X ≤ (∑ i : Fin Ns, ∑ t : Fin T, Complex.normSq (Ys i t)) *
        (∑ i : Fin Ns, ∑ t : Fin T, Complex.normSq ((Hs * X) i t)) := by
  rw [cfarTestStatistic_def]
  have htr : Matrix.trace (Ys.conjTranspose * (Hs * X)) =
      ∑ p : Fin Ns × Fin T, star (Ys p.1 p.2) * (Hs * X) p.1 p.2 := by
    simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]; rw [Finset.sum_comm]
  have hnorm : ‖Matrix.trace (Ys.conjTranspose * (Hs * X))‖ ≤
      ∑ p : Fin Ns × Fin T, ‖Ys p.1 p.2‖ * ‖(Hs * X) p.1 p.2‖ := by
    rw [htr]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [norm_mul, norm_star]
  simpa only [Fintype.sum_prod_type, Complex.normSq_eq_norm_sq] using
    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin Ns × Fin T)) (fun p ↦ ‖Ys p.1 p.2‖)
      (fun p ↦ ‖(Hs * X) p.1 p.2‖))

/-- For any finite measure `μ_A` and $N_0 > 0$, `likelihoodRatioIntegrand` is `μ_A`-integrable. -/
theorem integrable_likelihoodRatioIntegrand {Ns M T : ℕ} (μ_A : Measure ℝ) [IsFiniteMeasure μ_A]
    {N0 : ℝ} (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ)
    (Ys : Matrix (Fin Ns) (Fin T) ℂ) :
    Integrable (fun A : ℝ ↦ likelihoodRatioIntegrand A N0
        (∑ i : Fin Ns, ∑ t : Fin T, Complex.normSq ((Hs * X) i t))
        (Real.sqrt (cfarTestStatistic Ys Hs X))) μ_A := by
  let E := ∑ i : Fin Ns, ∑ t : Fin T, Complex.normSq ((Hs * X) i t)
  let Ysq := ∑ i : Fin Ns, ∑ t : Fin T, Complex.normSq (Ys i t)
  let r := Real.sqrt (cfarTestStatistic Ys Hs X)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hcont : Continuous (fun A : ℝ ↦ likelihoodRatioIntegrand A N0 E r) := by
    simp only [likelihoodRatioIntegrand_def]
    have h0 := Real.continuous_besselI_natCast 0; simp only [Nat.cast_zero] at h0
    exact (Real.continuous_exp.comp (by fun_prop)).mul (h0.comp (by fun_prop))
  refine Integrable.of_bound hcont.aestronglyMeasurable (Real.exp (Ysq / N0)) ?_
  filter_upwards with A; rw [Real.norm_of_nonneg (likelihoodRatioIntegrand_pos A N0 E r).le]
  have hle1 : likelihoodRatioIntegrand A N0 E r ≤
      Real.exp (-(A ^ 2 / N0) * E + 2 * |A| / N0 * r) := by
    rw [likelihoodRatioIntegrand_def]
    refine (mul_le_mul_of_nonneg_left (besselI_zero_le_exp_abs _) (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_add, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hN0, abs_of_nonneg hr0]
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Complex.normSq_nonneg _
  have hY0 : 0 ≤ Ysq := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Complex.normSq_nonneg _
  have hcs : r ≤ Real.sqrt Ysq * Real.sqrt E := by
    rw [← Real.sqrt_mul hY0]; exact Real.sqrt_le_sqrt (cfarTestStatistic_le_normSq_mul Ys Hs X)
  have hexp : 2 * |A| * r ≤ A ^ 2 * E + Ysq := by
    have h1 : 2 * |A| * r ≤ 2 * (|A| * Real.sqrt E) * Real.sqrt Ysq := by
      nlinarith [abs_nonneg A, hcs]
    nlinarith [sq_nonneg (|A| * Real.sqrt E - Real.sqrt Ysq), Real.sq_sqrt hY0,
      show (|A| * Real.sqrt E) ^ 2 = A ^ 2 * E by rw [mul_pow, sq_abs, Real.sq_sqrt hE0]]
  refine hle1.trans (Real.exp_le_exp.mpr ?_)
  rw [show -(A ^ 2 / N0) * E + 2 * |A| / N0 * r = (-A ^ 2 * E + 2 * |A| * r) / N0 by ring]
  exact div_le_div_of_nonneg_right (by linarith) hN0.le

private lemma integral_likelihoodRatioIntegrand_le_iff (μ_A : Measure ℝ)
    (hA_nonneg : ∀ᵐ A ∂μ_A, 0 ≤ A) (hA_pos : 0 < μ_A (Set.Ioi 0)) {N0 E r₁ r₂ : ℝ}
    (hN0 : 0 < N0) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hint₁ : Integrable (fun A : ℝ ↦ likelihoodRatioIntegrand A N0 E r₁) μ_A)
    (hint₂ : Integrable (fun A : ℝ ↦ likelihoodRatioIntegrand A N0 E r₂) μ_A) :
    (∫ A, likelihoodRatioIntegrand A N0 E r₁ ∂μ_A) ≤
      (∫ A, likelihoodRatioIntegrand A N0 E r₂ ∂μ_A) ↔ r₁ ≤ r₂ := by
  refine ⟨fun hle ↦ ?_, fun hr ↦ integral_mono_ae hint₁ hint₂
    (hA_nonneg.mono fun A hA0 ↦ monotoneOn_likelihoodRatioIntegrand hA0 hN0 E hr₁ hr₂ hr)⟩
  by_contra hlt; rw [not_le] at hlt
  have hdiff : (0 : ℝ → ℝ) ≤ᵐ[μ_A] fun A ↦
      likelihoodRatioIntegrand A N0 E r₁ - likelihoodRatioIntegrand A N0 E r₂ :=
    hA_nonneg.mono fun A hA0 ↦ sub_nonneg.mpr
      (monotoneOn_likelihoodRatioIntegrand hA0 hN0 E hr₂ hr₁ hlt.le)
  have hsupp : 0 < μ_A (Function.support fun A ↦
      likelihoodRatioIntegrand A N0 E r₁ - likelihoodRatioIntegrand A N0 E r₂) := by
    refine lt_of_lt_of_le hA_pos (measure_mono fun A (hA0 : 0 < A) ↦ ?_)
    rw [Function.mem_support]
    exact (sub_pos.mpr (strictMonoOn_likelihoodRatioIntegrand hA0 hN0 E hr₂ hr₁ hlt)).ne'
  have hpos := (integral_pos_iff_support_of_nonneg_ae hdiff (hint₁.sub hint₂)).mpr hsupp
  rw [integral_sub hint₁ hint₂] at hpos; linarith

/-- **Optimality of the CFAR detector for any amplitude distribution** (lines 239--247). -/
theorem likelihoodRatio_avg_le_iff_cfarTestStatistic_le {Ns M T : ℕ}
    (μ_A : Measure ℝ) [IsFiniteMeasure μ_A] (hA_nonneg : ∀ᵐ A ∂μ_A, 0 ≤ A)
    (hA_pos : 0 < μ_A (Set.Ioi 0)) {N0 : ℝ} (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (X : Matrix (Fin M) (Fin T) ℂ) (Ys₁ Ys₂ : Matrix (Fin Ns) (Fin T) ℂ) :
    (∫ A, likelihoodRatioIntegrand A N0 (∑ i : Fin Ns, ∑ t : Fin T, Complex.normSq ((Hs * X) i t))
        (Real.sqrt (cfarTestStatistic Ys₁ Hs X)) ∂μ_A) ≤
      (∫ A, likelihoodRatioIntegrand A N0
        (∑ i : Fin Ns, ∑ t : Fin T, Complex.normSq ((Hs * X) i t))
        (Real.sqrt (cfarTestStatistic Ys₂ Hs X)) ∂μ_A) ↔
      cfarTestStatistic Ys₁ Hs X ≤ cfarTestStatistic Ys₂ Hs X := by
  rw [integral_likelihoodRatioIntegrand_le_iff μ_A hA_nonneg hA_pos hN0 (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (integrable_likelihoodRatioIntegrand μ_A hN0 Hs X Ys₁)
      (integrable_likelihoodRatioIntegrand μ_A hN0 Hs X Ys₂),
    Real.sqrt_le_sqrt_iff (cfarTestStatistic_nonneg Ys₂ Hs X)]

/-- Equivalence between `cfarDetectorDecision` and thresholding the marginalized likelihood ratio
(Eq. (19)). -/
theorem cfarDetectorDecision_iff_marginalLikelihoodRatio_ge {Ns M T : ℕ}
    (μ_A : Measure ℝ) [IsFiniteMeasure μ_A] (hA_nonneg : ∀ᵐ A ∂μ_A, 0 ≤ A)
    (hA_pos : 0 < μ_A (Set.Ioi 0)) {N0 : ℝ} (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (X : Matrix (Fin M) (Fin T) ℂ) (Ys : Matrix (Fin Ns) (Fin T) ℂ) (lam : ℝ)
    (hIntLam : Integrable (fun A : ℝ ↦ likelihoodRatioIntegrand A N0
      (∑ i : Fin Ns, ∑ t : Fin T, Complex.normSq ((Hs * X) i t)) (Real.sqrt lam)) μ_A) :
    cfarDetectorDecision Ys Hs X lam ↔ (∫ A, likelihoodRatioIntegrand A N0
        (∑ i : Fin Ns, ∑ t : Fin T, Complex.normSq ((Hs * X) i t)) (Real.sqrt lam) ∂μ_A) ≤
      (∫ A, likelihoodRatioIntegrand A N0
        (∑ i : Fin Ns, ∑ t : Fin T, Complex.normSq ((Hs * X) i t))
        (Real.sqrt (cfarTestStatistic Ys Hs X)) ∂μ_A) := by
  rw [cfarDetectorDecision_iff, integral_likelihoodRatioIntegrand_le_iff μ_A hA_nonneg hA_pos hN0
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hIntLam
      (integrable_likelihoodRatioIntegrand μ_A hN0 Hs X Ys),
    Real.sqrt_le_sqrt_iff (cfarTestStatistic_nonneg Ys Hs X)]

end LikelihoodRatioAndBesselI0

/-! ### Sample Covariance, Exponential Laws ($\mathcal{H}_0$, $\mathcal{H}_1$), and Radar SNR -/

section ExponentialLawsAndSNR

theorem trace_mul_conjTranspose_re {Ns T : ℕ} (A : Matrix (Fin Ns) (Fin T) ℂ) :
    (Matrix.trace (A * A.conjTranspose)).re =
      ∑ i : Fin Ns, ∑ t : Fin T, Complex.normSq (A i t) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]

/-- Channel output energy identity (lines 239, 252--257) for `Matrix.sampleCovariance`. -/
theorem mul_trace_channel_sampleCovariance_re {Ns M T : ℕ} (hT : 0 < T)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ) :
    (T : ℝ) * (Matrix.trace (Hs * Matrix.sampleCovariance X * Hs.conjTranspose)).re =
      ∑ i : Fin Ns, ∑ t : Fin T, Complex.normSq ((Hs * X) i t) := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [← trace_mul_conjTranspose_re (Hs * X)]
  have hmat : Hs * Matrix.sampleCovariance X * Hs.conjTranspose =
      (1 / (T : ℝ)) • ((Hs * X) * (Hs * X).conjTranspose) := by
    simp only [Matrix.sampleCovariance_def, Fintype.card_fin, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hmat, Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ← mul_assoc, one_div, mul_inv_cancel₀ hT_ne, one_mul]

theorem trace_channelCov_re_eq {Ns M : ℕ} (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (R : Matrix (Fin M) (Fin M) ℂ) : (Matrix.trace (Hs * R * Hs.conjTranspose)).re =
      (Matrix.trace (Hs.conjTranspose * Hs * R)).re := by
  rw [Matrix.trace_mul_comm (Hs * R) Hs.conjTranspose, Matrix.mul_assoc]

theorem trace_channelCov_re_nonneg {Ns M : ℕ} (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosSemidef) :
    0 ≤ (Matrix.trace (Hs * R * Hs.conjTranspose)).re :=
  (Complex.nonneg_iff.mp (hR.mul_mul_conjTranspose_same Hs).trace_nonneg).1

/-- Conditional mean under $\mathcal{H}_0$: $\mathbb{E}[Z \mid \mathcal{H}_0] = T N_0
\mathrm{Tr}(\mathbf{H}_{\mathrm{s}}\mathbf{R}_{\mathbf{X}}\mathbf{H}_{\mathrm{s}}^{\mathrm{H}})$
(line 254). -/
def testStatMeanH0 (T N0 channelTrace : ℝ) : ℝ := T * N0 * channelTrace
theorem testStatMeanH0_def (T N0 channelTrace : ℝ) :
    testStatMeanH0 T N0 channelTrace = T * N0 * channelTrace := by rfl

/-- Conditional mean under $\mathcal{H}_1$: $\mathbb{E}[Z \mid \mathcal{H}_1] =
\overline{A^2} T^2 \mathrm{Tr}^2(\mathbf{H}_{\mathrm{s}}\mathbf{R}_{\mathbf{X}}
\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}) + T N_0 \mathrm{Tr}(\mathbf{H}_{\mathrm{s}}
\mathbf{R}_{\mathbf{X}}\mathbf{H}_{\mathrm{s}}^{\mathrm{H}})$ (lines 252, 265). -/
def testStatMeanH1 (A2Bar T N0 channelTrace : ℝ) : ℝ :=
  A2Bar * T ^ 2 * channelTrace ^ 2 + T * N0 * channelTrace
theorem testStatMeanH1_def (A2Bar T N0 channelTrace : ℝ) : testStatMeanH1 A2Bar T N0 channelTrace =
    A2Bar * T ^ 2 * channelTrace ^ 2 + T * N0 * channelTrace := by rfl

/-- Literal expression on `sync_icassp.tex:253`, omitting $N_0$ in the second term. -/
def paperTestStatMeanH1 (A2Bar T channelTrace : ℝ) : ℝ :=
  A2Bar * T ^ 2 * channelTrace ^ 2 + T * channelTrace
theorem paperTestStatMeanH1_def (A2Bar T channelTrace : ℝ) : paperTestStatMeanH1 A2Bar T
    channelTrace = A2Bar * T ^ 2 * channelTrace ^ 2 + T * channelTrace := by rfl

/-- Radar SNR $\rho = \frac{\overline{A^2} T}{N_0} \mathrm{Tr}(\mathbf{H}_{\mathrm{s}}
\mathbf{R}_{\mathbf{X}}\mathbf{H}_{\mathrm{s}}^{\mathrm{H}})$ (line 259). -/
noncomputable def radarSNR (A2Bar T N0 channelTrace : ℝ) : ℝ := (A2Bar * T / N0) * channelTrace
theorem radarSNR_def (A2Bar T N0 channelTrace : ℝ) :
    radarSNR A2Bar T N0 channelTrace = (A2Bar * T / N0) * channelTrace := by rfl
theorem radarSNR_nonneg {A2Bar T N0 channelTrace : ℝ} (hA : 0 ≤ A2Bar) (hT : 0 ≤ T)
    (hN0 : 0 ≤ N0) (hTr : 0 ≤ channelTrace) : 0 ≤ radarSNR A2Bar T N0 channelTrace := by
  rw [radarSNR_def]; positivity
theorem strictMono_radarSNR {A2Bar T N0 : ℝ} (hA : 0 < A2Bar) (hT : 0 < T) (hN0 : 0 < N0) :
    StrictMono (radarSNR A2Bar T N0) := fun _ _ hlt ↦ by
  rw [radarSNR_def, radarSNR_def]; exact mul_lt_mul_of_pos_left hlt (by positivity)
theorem testStatMeanH1_eq_one_add_radarSNR_mul_testStatMeanH0 (A2Bar T : ℝ) {N0 : ℝ}
    (hN0 : N0 ≠ 0) (channelTrace : ℝ) : testStatMeanH1 A2Bar T N0 channelTrace =
      (1 + radarSNR A2Bar T N0 channelTrace) * testStatMeanH0 T N0 channelTrace := by
  rw [testStatMeanH1_def, radarSNR_def, testStatMeanH0_def]; field_simp; ring

/-- False-alarm probability $P_{\mathrm{FA}}$ under the exponential null law (line 264). -/
noncomputable def falseAlarmProb (lam T N0 channelTrace : ℝ) : ℝ :=
  Real.exp (-lam / (T * N0 * channelTrace))
theorem falseAlarmProb_def (lam T N0 channelTrace : ℝ) :
    falseAlarmProb lam T N0 channelTrace = Real.exp (-lam / (T * N0 * channelTrace)) := by rfl

/-- Detection probability in terms of threshold $\lambda$ (line 265). -/
noncomputable def detectionProbFromThreshold (lam A2Bar T N0 channelTrace : ℝ) : ℝ :=
  Real.exp (-lam / (A2Bar * T ^ 2 * channelTrace ^ 2 + T * N0 * channelTrace))
theorem detectionProbFromThreshold_def (lam A2Bar T N0 channelTrace : ℝ) :
    detectionProbFromThreshold lam A2Bar T N0 channelTrace =
      Real.exp (-lam / (A2Bar * T ^ 2 * channelTrace ^ 2 + T * N0 * channelTrace)) := by rfl

/-- CFAR detection probability $P_{\mathrm{d}}(\rho) = P_{\mathrm{FA}}^{1/(1+\rho)}$
(lines 270--272). -/
noncomputable def detectionProb (pFA ρ : ℝ) : ℝ := pFA ^ (1 / (1 + ρ))
theorem detectionProb_def (pFA ρ : ℝ) : detectionProb pFA ρ = pFA ^ (1 / (1 + ρ)) := by rfl
theorem detectionProbFromThreshold_eq_detectionProb (lam A2Bar T : ℝ) {N0 : ℝ} (hN0 : N0 ≠ 0)
    (channelTrace : ℝ) : detectionProbFromThreshold lam A2Bar T N0 channelTrace =
      detectionProb (falseAlarmProb lam T N0 channelTrace)
        (radarSNR A2Bar T N0 channelTrace) := by
  have hmean := testStatMeanH1_eq_one_add_radarSNR_mul_testStatMeanH0 A2Bar T hN0 channelTrace
  rw [testStatMeanH1_def, testStatMeanH0_def] at hmean
  rw [detectionProbFromThreshold_def, detectionProb_def, falseAlarmProb_def,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, hmean]
  congr 1; rw [mul_comm (1 + radarSNR A2Bar T N0 channelTrace), ← div_div, ← mul_one_div]
theorem detectionProb_eq_exp {pFA : ℝ} (hp : 0 < pFA) (ρ : ℝ) :
    detectionProb pFA ρ = Real.exp (Real.log pFA / (1 + ρ)) := by
  rw [detectionProb_def, Real.rpow_def_of_pos hp, mul_one_div]
@[simp, grind =]
theorem detectionProb_zero (pFA : ℝ) : detectionProb pFA 0 = pFA := by simp [detectionProb_def]
theorem detectionProb_pos {pFA : ℝ} (hp : 0 < pFA) (ρ : ℝ) : 0 < detectionProb pFA ρ := by
  rw [detectionProb_def]; exact Real.rpow_pos_of_pos hp _
theorem detectionProb_lt_one {pFA ρ : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1) (hρ : -1 < ρ) :
    detectionProb pFA ρ < 1 := by
  rw [detectionProb_eq_exp hp0, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (Real.log_neg hp0 hp1) (by linarith)
theorem strictMonoOn_detectionProb {pFA : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1) :
    StrictMonoOn (detectionProb pFA) (Set.Ioi (-1)) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt; rw [Set.mem_Ioi] at hρ₁ hρ₂
  rw [detectionProb_eq_exp hp0, detectionProb_eq_exp hp0, Real.exp_lt_exp]
  have hinv : (1 + ρ₂)⁻¹ < (1 + ρ₁)⁻¹ := (inv_lt_inv₀ (by linarith) (by linarith)).mpr (by linarith)
  simpa only [div_eq_mul_inv] using mul_lt_mul_of_neg_left hinv (Real.log_neg hp0 hp1)
theorem detectionProb_le_detectionProb_iff {pFA ρ₁ ρ₂ : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1)
    (hρ₁ : -1 < ρ₁) (hρ₂ : -1 < ρ₂) :
    detectionProb pFA ρ₁ ≤ detectionProb pFA ρ₂ ↔ ρ₁ ≤ ρ₂ :=
  (strictMonoOn_detectionProb hp0 hp1).le_iff_le hρ₁ hρ₂
theorem detectionProb_lt_detectionProb_iff {pFA ρ₁ ρ₂ : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1)
    (hρ₁ : -1 < ρ₁) (hρ₂ : -1 < ρ₂) :
    detectionProb pFA ρ₁ < detectionProb pFA ρ₂ ↔ ρ₁ < ρ₂ :=
  (strictMonoOn_detectionProb hp0 hp1).lt_iff_lt hρ₁ hρ₂

private lemma hasLaw_cfarTestStatistic_of_linear {Ns M T : ℕ} {Ω κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] [DecidableEq κ] {μ : Measure Ω} {C : Matrix κ κ ℂ} (hC : C.PosSemidef)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ)
    (Z : Ω → Matrix (Fin Ns) (Fin T) ℂ) (L : Matrix (Fin 1) κ ℂ) (f : Ω → κ → ℂ)
    (hf : HasLaw f (properComplexGaussianMeasure 0 C) μ)
    (hZ : ∀ ω, Matrix.trace ((Z ω).conjTranspose * (Hs * X)) = star ((L *ᵥ f ω) 0))
    {mean : ℝ} (hmean_pos : 0 < mean) (hmean : ((L * C * Lᴴ) 0 0).re = mean) :
    HasLaw (fun ω ↦ cfarTestStatistic (Z ω) Hs X) (expMeasure mean⁻¹) μ := by
  have hL : HasLaw (fun ω ↦ L *ᵥ f ω) (properComplexGaussianMeasure 0 (L * C * Lᴴ)) μ := by
    simpa only [Matrix.mulVec_zero, add_zero] using hf.affine_properComplexGaussianMeasure hC L 0
  have hnorm : (fun ω ↦ cfarTestStatistic (Z ω) Hs X) = fun ω ↦ ‖(L *ᵥ f ω) 0 - 0‖ ^ 2 := by
    funext ω; rw [sub_zero, ← Complex.normSq_eq_norm_sq, cfarTestStatistic_def, hZ ω,
      RCLike.star_def, Complex.normSq_conj]
  have hsq := hL.norm_sq_sub_eval_properComplexGaussianMeasure (hC.mul_mul_conjTranspose_same L) 0
  simp only [Pi.zero_apply] at hsq; rw [← hnorm, hmean] at hsq
  rwa [expMeasure_map_const_mul hmean_pos, one_div] at hsq

private lemma testStatMeanH0_pos {T : ℕ} (hT : 0 < T) {N0 tr : ℝ} (hN0 : 0 < N0) (htr : 0 < tr) :
    0 < testStatMeanH0 (T : ℝ) N0 tr := by rw [testStatMeanH0_def]; positivity

private lemma testStatMeanH1_pos {T : ℕ} (hT : 0 < T) {A2Bar N0 tr : ℝ} (hA : 0 ≤ A2Bar)
    (hN0 : 0 < N0) (htr : 0 < tr) : 0 < testStatMeanH1 A2Bar (T : ℝ) N0 tr := by
  rw [testStatMeanH1_def]; have : (0 : ℝ) < T := Nat.cast_pos.mpr hT; positivity

/-- Null-hypothesis noise measure $\mathcal{H}_0$:
$\mathbf{W} \sim \mathcal{CN}(0, N_0\mathbf{I})$. -/
noncomputable def h0NoiseMeasure (Ns T : ℕ) (N0 : ℝ) : Measure ((Fin Ns × Fin T) → ℂ) :=
  properComplexGaussianMeasure 0 (whiteNoiseVecCov Ns T N0)
theorem h0NoiseMeasure_def (Ns T : ℕ) (N0 : ℝ) :
    h0NoiseMeasure Ns T N0 = properComplexGaussianMeasure 0 (whiteNoiseVecCov Ns T N0) := by rfl
instance isProbabilityMeasure_h0NoiseMeasure (Ns T : ℕ) (N0 : ℝ) :
    IsProbabilityMeasure (h0NoiseMeasure Ns T N0) := by rw [h0NoiseMeasure_def]; infer_instance

/-- **Exponential law of $Z$ under $\mathcal{H}_0$** (lines 249--254). -/
theorem hasLaw_cfarTestStatistic_H0 {Ns M T : ℕ} (hT : 0 < T) {N0 : ℝ} (hN0 : 0 < N0)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ)
    (hTr : 0 < (Matrix.trace (Hs * Matrix.sampleCovariance X * Hs.conjTranspose)).re) :
    HasLaw (fun ω : (Fin Ns × Fin T) → ℂ ↦
        cfarTestStatistic (Matrix.of fun i t ↦ ω (i, t)) Hs X)
      (expMeasure (testStatMeanH0 (T : ℝ) N0
        (Matrix.trace (Hs * Matrix.sampleCovariance X * Hs.conjTranspose)).re)⁻¹)
      (h0NoiseMeasure Ns T N0) := by
  let L_of (S : Matrix (Fin Ns) (Fin T) ℂ) : Matrix (Fin 1) (Fin Ns × Fin T) ℂ :=
    Matrix.of fun _ p ↦ star (S p.1 p.2)
  have htr (S : Matrix (Fin Ns) (Fin T) ℂ) (ω : (Fin Ns × Fin T) → ℂ) :
      Matrix.trace ((Matrix.of fun i t ↦ ω (i, t)).conjTranspose * S) = star ((L_of S *ᵥ ω) 0) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct, L_of, Matrix.of_apply, star_sum, star_mul', star_star,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦
      mul_comm _ _
  have hcov (S : Matrix (Fin Ns) (Fin T) ℂ) :
      ((L_of S * whiteNoiseVecCov Ns T N0 * (L_of S)ᴴ) 0 0).re =
        N0 * ∑ i : Fin Ns, ∑ t : Fin T, Complex.normSq (S i t) := by
    have hmat : (L_of S * whiteNoiseVecCov Ns T N0 * (L_of S)ᴴ) 0 0 =
        (N0 : ℂ) * ∑ p : Fin Ns × Fin T, (Complex.normSq (S p.1 p.2) : ℂ) := by
      simp only [Matrix.mul_apply, whiteNoiseVecCov_apply, Matrix.conjTranspose_apply, L_of,
        Matrix.of_apply, star_star, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [mul_right_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.normSq_eq_norm_sq, mul_comm _ (N0 : ℂ)]
    rw [hmat, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp only [Complex.re_sum, Complex.ofReal_re, Fintype.sum_prod_type]
  refine hasLaw_cfarTestStatistic_of_linear (posSemidef_whiteNoiseVecCov hN0.le) Hs X
    (fun ω ↦ Matrix.of fun i t ↦ ω (i, t)) (L_of (Hs * X)) id
    (by rw [h0NoiseMeasure_def]; exact HasLaw.id) (htr (Hs * X)) (testStatMeanH0_pos hT hN0 hTr) ?_
  rw [hcov (Hs * X), ← mul_trace_channel_sampleCovariance_re hT Hs X, testStatMeanH0_def]; ring

/-- **Conditional expectation under $\mathcal{H}_0$** (line 254). -/
theorem integral_cfarTestStatistic_H0 {Ns M T : ℕ} (hT : 0 < T) {N0 : ℝ} (hN0 : 0 < N0)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ)
    (hTr : 0 < (Matrix.trace (Hs * Matrix.sampleCovariance X * Hs.conjTranspose)).re) :
    (∫ ω : (Fin Ns × Fin T) → ℂ,
      cfarTestStatistic (Matrix.of fun i t ↦ ω (i, t)) Hs X ∂(h0NoiseMeasure Ns T N0)) =
      testStatMeanH0 (T : ℝ) N0
        (Matrix.trace (Hs * Matrix.sampleCovariance X * Hs.conjTranspose)).re := by
  rw [(hasLaw_cfarTestStatistic_H0 hT hN0 Hs X hTr).integral_eq,
    integral_id_expMeasure (inv_pos.mpr (testStatMeanH0_pos hT hN0 hTr)), inv_inv]

/-- **False-alarm probability under $\mathcal{H}_0$** (line 264). -/
theorem prob_gt_cfarTestStatistic_H0 {Ns M T : ℕ} (hT : 0 < T) {N0 : ℝ} (hN0 : 0 < N0)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ)
    (hTr : 0 < (Matrix.trace (Hs * Matrix.sampleCovariance X * Hs.conjTranspose)).re)
    {lam : ℝ} (hlam : 0 ≤ lam) : ((h0NoiseMeasure Ns T N0) {ω : (Fin Ns × Fin T) → ℂ |
      lam < cfarTestStatistic (Matrix.of fun i t ↦ ω (i, t)) Hs X}).toReal = falseAlarmProb lam
        (T : ℝ) N0 (Matrix.trace (Hs * Matrix.sampleCovariance X * Hs.conjTranspose)).re := by
  rw [(hasLaw_cfarTestStatistic_H0 hT hN0 Hs X hTr).measure_eq
      (p := fun z : ℝ ↦ lam < z) measurableSet_Ioi,
    show {z : ℝ | lam < z} = Set.Ioi lam from rfl,
    measure_Ioi_expMeasure (inv_pos.mpr (testStatMeanH0_pos hT hN0 hTr))]
  simp only [hlam, ↓reduceIte, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    falseAlarmProb_def, testStatMeanH0_def]; congr 1; ring

/-- Joint complex covariance matrix for independent Rayleigh scattering $\mathcal{CN}(0,
\overline{A^2})$ and white noise $\mathcal{CN}(0, N_0\mathbf{I})$. -/
def rayleighH1Cov (Ns T : ℕ) (A2Bar N0 : ℝ) :
    Matrix (Fin 1 ⊕ (Fin Ns × Fin T)) (Fin 1 ⊕ (Fin Ns × Fin T)) ℂ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ (A2Bar : ℂ)) 0 0 (whiteNoiseVecCov Ns T N0)
theorem rayleighH1Cov_def (Ns T : ℕ) (A2Bar N0 : ℝ) : rayleighH1Cov Ns T A2Bar N0 =
    Matrix.fromBlocks (Matrix.of fun _ _ ↦ (A2Bar : ℂ)) 0 0 (whiteNoiseVecCov Ns T N0) := by rfl
theorem posSemidef_rayleighH1Cov {Ns T : ℕ} {A2Bar N0 : ℝ} (hA : 0 ≤ A2Bar) (hN0 : 0 ≤ N0) :
    (rayleighH1Cov Ns T A2Bar N0).PosSemidef := by
  rw [rayleighH1Cov_def]
  have h1 : (Matrix.of fun (_ _ : Fin 1) ↦ (A2Bar : ℂ)).IsHermitian := by ext i j; simp
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (h1.fromBlocks (by simp) (posSemidef_whiteNoiseVecCov hN0).isHermitian) fun x ↦ ?_
  have hquad : star x ⬝ᵥ (Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ (A2Bar : ℂ))
      0 0 (whiteNoiseVecCov Ns T N0) *ᵥ x) = ((A2Bar * Complex.normSq (x (Sum.inl 0)) +
        N0 * ∑ p : Fin Ns × Fin T, Complex.normSq (x (Sum.inr p)) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.isValue,
      Pi.star_apply, RCLike.star_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply,
      whiteNoiseVecCov_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have h1' : (starRingEnd ℂ) (x (Sum.inl 0)) * ((A2Bar : ℂ) * x (Sum.inl 0)) =
        (A2Bar : ℂ) * (Complex.normSq (x (Sum.inl 0)) : ℂ) := by
      rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
    have h2' : (∑ p : Fin Ns × Fin T, (starRingEnd ℂ) (x (Sum.inr p)) *
        ∑ q : Fin Ns × Fin T, (if p = q then (N0 : ℂ) else 0) * x (Sum.inr q)) =
        (N0 : ℂ) * ∑ p : Fin Ns × Fin T, (Complex.normSq (x (Sum.inr p)) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
    rw [h1', h2']; push_cast; rfl
  rw [hquad]; exact Complex.nonneg_iff.mpr ⟨add_nonneg (mul_nonneg hA (Complex.normSq_nonneg _))
    (mul_nonneg hN0 (Finset.sum_nonneg fun p _ ↦ Complex.normSq_nonneg _)), rfl⟩

/-- Joint probability measure under $\mathcal{H}_1$ with Rayleigh target fading. -/
noncomputable def rayleighH1Measure (Ns T : ℕ) (A2Bar N0 : ℝ) :
    Measure ((Fin 1 ⊕ (Fin Ns × Fin T)) → ℂ) :=
  properComplexGaussianMeasure 0 (rayleighH1Cov Ns T A2Bar N0)
theorem rayleighH1Measure_def (Ns T : ℕ) (A2Bar N0 : ℝ) : rayleighH1Measure Ns T A2Bar N0 =
    properComplexGaussianMeasure 0 (rayleighH1Cov Ns T A2Bar N0) := by rfl
instance isProbabilityMeasure_rayleighH1Measure (Ns T : ℕ) (A2Bar N0 : ℝ) :
    IsProbabilityMeasure (rayleighH1Measure Ns T A2Bar N0) := by
  rw [rayleighH1Measure_def]; infer_instance

/-- Target complex scattering coefficient $A e^{j\theta}$ on the joint $\mathcal{H}_1$ space. -/
def rayleighScatter {Ns T : ℕ} (ω : (Fin 1 ⊕ (Fin Ns × Fin T)) → ℂ) : ℂ := ω (Sum.inl 0)
theorem rayleighScatter_def {Ns T : ℕ} (ω : (Fin 1 ⊕ (Fin Ns × Fin T)) → ℂ) :
    rayleighScatter ω = ω (Sum.inl 0) := by rfl

/-- Noise matrix $\mathbf{W}$ on the joint $\mathcal{H}_1$ space. -/
def noiseMatrix {Ns T : ℕ} (ω : (Fin 1 ⊕ (Fin Ns × Fin T)) → ℂ) : Matrix (Fin Ns) (Fin T) ℂ :=
  Matrix.of fun i t ↦ ω (Sum.inr (i, t))
theorem noiseMatrix_def {Ns T : ℕ} (ω : (Fin 1 ⊕ (Fin Ns × Fin T)) → ℂ) :
    noiseMatrix ω = Matrix.of fun i t ↦ ω (Sum.inr (i, t)) := by rfl
@[simp, grind =]
theorem noiseMatrix_apply {Ns T : ℕ} (ω : (Fin 1 ⊕ (Fin Ns × Fin T)) → ℂ)
    (i : Fin Ns) (t : Fin T) : noiseMatrix ω i t = ω (Sum.inr (i, t)) := by rfl

/-- Received MIMO radar signal under $\mathcal{H}_1$ with Rayleigh scattering. -/
def rayleighReceivedSignal {Ns M T : ℕ} (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (X : Matrix (Fin M) (Fin T) ℂ) (ω : (Fin 1 ⊕ (Fin Ns × Fin T)) → ℂ) :
    Matrix (Fin Ns) (Fin T) ℂ := rayleighScatter ω • (Hs * X) + noiseMatrix ω
theorem rayleighReceivedSignal_def {Ns M T : ℕ} (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (X : Matrix (Fin M) (Fin T) ℂ) (ω : (Fin 1 ⊕ (Fin Ns × Fin T)) → ℂ) :
    rayleighReceivedSignal Hs X ω = rayleighScatter ω • (Hs * X) + noiseMatrix ω := by rfl
theorem rayleighReceivedSignal_eq_mimoRadarReceivedSignal {Ns M T : ℕ}
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ)
    (ω : (Fin 1 ⊕ (Fin Ns × Fin T)) → ℂ) : rayleighReceivedSignal Hs X ω =
      mimoRadarReceivedSignal ‖rayleighScatter ω‖ (Complex.arg (rayleighScatter ω))
        Hs X (noiseMatrix ω) := by
  rw [rayleighReceivedSignal_def, mimoRadarReceivedSignal_def]
  congr 1; rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]

/-- Marginal law $A e^{j\theta} \sim \mathcal{CN}(0, \overline{A^2})$ under $\mathcal{H}_1$. -/
theorem hasLaw_rayleighScatter_H1 {Ns T : ℕ} {A2Bar N0 : ℝ} (hA : 0 ≤ A2Bar) (hN0 : 0 ≤ N0) :
    HasLaw (fun (ω : (Fin 1 ⊕ (Fin Ns × Fin T)) → ℂ) (_ : Fin 1) ↦ rayleighScatter ω)
      (properComplexGaussianMeasure 0 (Matrix.of fun _ _ ↦ (A2Bar : ℂ)))
      (rayleighH1Measure Ns T A2Bar N0) := by
  rw [rayleighH1Measure_def]
  have hsub := (HasLaw.id (μ := properComplexGaussianMeasure 0
    (rayleighH1Cov Ns T A2Bar N0))).comp_properComplexGaussianMeasure
      (posSemidef_rayleighH1Cov hA hN0) Sum.inl
  have hfun : (fun (ω : (Fin 1 ⊕ (Fin Ns × Fin T)) → ℂ) (_ : Fin 1) ↦ rayleighScatter ω) =
      fun ω ↦ ω ∘ Sum.inl := by funext ω i; fin_cases i; exact rayleighScatter_def ω
  have hcov : (rayleighH1Cov Ns T A2Bar N0).submatrix Sum.inl Sum.inl =
      Matrix.of fun _ _ ↦ (A2Bar : ℂ) := by ext i j; simp [rayleighH1Cov_def]
  rw [hfun, ← hcov]; simpa using hsub

/-- **Exponential law of $Z$ under Rayleigh-faded $\mathcal{H}_1$** (lines 248--253). -/
theorem hasLaw_cfarTestStatistic_H1 {Ns M T : ℕ} (hT : 0 < T) {A2Bar N0 : ℝ}
    (hA : 0 ≤ A2Bar) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ)
    (hTr : 0 < (Matrix.trace (Hs * Matrix.sampleCovariance X * Hs.conjTranspose)).re) :
    HasLaw (fun ω : (Fin 1 ⊕ (Fin Ns × Fin T)) → ℂ ↦
        cfarTestStatistic (rayleighReceivedSignal Hs X ω) Hs X)
      (expMeasure (testStatMeanH1 A2Bar (T : ℝ) N0
        (Matrix.trace (Hs * Matrix.sampleCovariance X * Hs.conjTranspose)).re)⁻¹)
      (rayleighH1Measure Ns T A2Bar N0) := by
  let L_of (S : Matrix (Fin Ns) (Fin T) ℂ) : Matrix (Fin 1) (Fin 1 ⊕ (Fin Ns × Fin T)) ℂ :=
    Matrix.of fun _ q ↦ match q with
      | Sum.inl _ => ((∑ p : Fin Ns × Fin T, Complex.normSq (S p.1 p.2) : ℝ) : ℂ)
      | Sum.inr p => star (S p.1 p.2)
  have htr (S : Matrix (Fin Ns) (Fin T) ℂ) (ω : (Fin 1 ⊕ (Fin Ns × Fin T)) → ℂ) :
      Matrix.trace ((rayleighScatter ω • S + noiseMatrix ω).conjTranspose * S) =
        star ((L_of S *ᵥ ω) 0) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, rayleighScatter_def, noiseMatrix_apply,
      Matrix.mulVec, dotProduct, L_of, Matrix.of_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
      Fin.isValue, RCLike.star_def, map_add, map_mul, map_sum, Complex.conj_ofReal,
      Complex.conj_conj]
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; congr 1
    · rw [mul_comm (starRingEnd ℂ (ω (Sum.inl 0)))]; congr 1
      simp only [Fintype.sum_prod_type]; rw [Finset.sum_comm]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by
        rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hcov (S : Matrix (Fin Ns) (Fin T) ℂ) :
      ((L_of S * rayleighH1Cov Ns T A2Bar N0 * (L_of S)ᴴ) 0 0).re =
        A2Bar * (∑ i : Fin Ns, ∑ t : Fin T, Complex.normSq (S i t)) ^ 2 +
          N0 * ∑ i : Fin Ns, ∑ t : Fin T, Complex.normSq (S i t) := by
    have hmat : (L_of S * rayleighH1Cov Ns T A2Bar N0 * (L_of S)ᴴ) 0 0 =
        ((A2Bar * (∑ p : Fin Ns × Fin T, Complex.normSq (S p.1 p.2)) ^ 2 +
          N0 * ∑ p : Fin Ns × Fin T, Complex.normSq (S p.1 p.2) : ℝ) : ℂ) := by
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.isValue,
        rayleighH1Cov_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply,
        mul_zero, zero_add, add_zero, Finset.sum_const_zero, whiteNoiseVecCov_apply,
        Matrix.conjTranspose_apply, L_of, RCLike.star_def, Complex.conj_ofReal, Complex.conj_conj,
        mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsum_inr : (∑ p : Fin Ns × Fin T, (starRingEnd ℂ) (S p.1 p.2) * (N0 : ℂ) * S p.1 p.2) =
          (N0 : ℂ) * ∑ p : Fin Ns × Fin T, (Complex.normSq (S p.1 p.2) : ℂ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [mul_comm ((starRingEnd ℂ) (S p.1 p.2)) (N0 : ℂ), mul_assoc, Complex.conj_mul',
          ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
      rw [hsum_inr]; push_cast; ring
    rw [hmat, Complex.ofReal_re, Fintype.sum_prod_type]
  refine hasLaw_cfarTestStatistic_of_linear (posSemidef_rayleighH1Cov hA hN0.le) Hs X
    (rayleighReceivedSignal Hs X) (L_of (Hs * X)) id
    (by rw [rayleighH1Measure_def]; exact HasLaw.id) (htr (Hs * X))
    (testStatMeanH1_pos hT hA hN0 hTr) ?_
  rw [hcov (Hs * X), ← mul_trace_channel_sampleCovariance_re hT Hs X, testStatMeanH1_def]; ring

/-- **Conditional expectation under $\mathcal{H}_1$** (lines 252 and 265). -/
theorem integral_cfarTestStatistic_H1 {Ns M T : ℕ} (hT : 0 < T) {A2Bar N0 : ℝ}
    (hA : 0 ≤ A2Bar) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ)
    (hTr : 0 < (Matrix.trace (Hs * Matrix.sampleCovariance X * Hs.conjTranspose)).re) :
    (∫ ω : (Fin 1 ⊕ (Fin Ns × Fin T)) → ℂ,
      cfarTestStatistic (rayleighReceivedSignal Hs X ω) Hs X ∂(rayleighH1Measure Ns T A2Bar N0)) =
      testStatMeanH1 A2Bar (T : ℝ) N0
        (Matrix.trace (Hs * Matrix.sampleCovariance X * Hs.conjTranspose)).re := by
  rw [(hasLaw_cfarTestStatistic_H1 hT hA hN0 Hs X hTr).integral_eq,
    integral_id_expMeasure (inv_pos.mpr (testStatMeanH1_pos hT hA hN0 hTr)), inv_inv]

/-- **Detection probability from threshold under $\mathcal{H}_1$** (line 265). -/
theorem prob_gt_cfarTestStatistic_H1 {Ns M T : ℕ} (hT : 0 < T) {A2Bar N0 : ℝ}
    (hA : 0 ≤ A2Bar) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ)
    (hTr : 0 < (Matrix.trace (Hs * Matrix.sampleCovariance X * Hs.conjTranspose)).re)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ((rayleighH1Measure Ns T A2Bar N0) {ω : (Fin 1 ⊕ (Fin Ns × Fin T)) → ℂ |
      lam < cfarTestStatistic (rayleighReceivedSignal Hs X ω) Hs X}).toReal =
      detectionProbFromThreshold lam A2Bar (T : ℝ) N0
        (Matrix.trace (Hs * Matrix.sampleCovariance X * Hs.conjTranspose)).re := by
  rw [(hasLaw_cfarTestStatistic_H1 hT hA hN0 Hs X hTr).measure_eq
      (p := fun z : ℝ ↦ lam < z) measurableSet_Ioi,
    show {z : ℝ | lam < z} = Set.Ioi lam from rfl,
    measure_Ioi_expMeasure (inv_pos.mpr (testStatMeanH1_pos hT hA hN0 hTr))]
  simp only [hlam, ↓reduceIte, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    detectionProbFromThreshold_def, testStatMeanH1_def]; congr 1; ring

/-- **CFAR law $P_{\mathrm{d}} = P_{\mathrm{FA}}^{1/(1+\rho)}$** (line 270) from stochastic
tail probabilities. -/
theorem prob_gt_H1_eq_detectionProb_prob_gt_H0 {Ns M T : ℕ} (hT : 0 < T) {A2Bar N0 : ℝ}
    (hA : 0 ≤ A2Bar) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ)
    (hTr : 0 < (Matrix.trace (Hs * Matrix.sampleCovariance X * Hs.conjTranspose)).re)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ((rayleighH1Measure Ns T A2Bar N0) {ω : (Fin 1 ⊕ (Fin Ns × Fin T)) → ℂ |
      lam < cfarTestStatistic (rayleighReceivedSignal Hs X ω) Hs X}).toReal =
      detectionProb ((h0NoiseMeasure Ns T N0) {ω : (Fin Ns × Fin T) → ℂ |
          lam < cfarTestStatistic (Matrix.of fun i t ↦ ω (i, t)) Hs X}).toReal
        (radarSNR A2Bar (T : ℝ) N0
          (Matrix.trace (Hs * Matrix.sampleCovariance X * Hs.conjTranspose)).re) := by
  rw [prob_gt_cfarTestStatistic_H1 hT hA hN0 Hs X hTr hlam,
    prob_gt_cfarTestStatistic_H0 hT hN0 Hs X hTr hlam]
  exact detectionProbFromThreshold_eq_detectionProb lam A2Bar (T : ℝ) hN0.ne' _

theorem integral_cfarTestStatistic_H1_gt_paperTestStatMeanH1 {Ns M T : ℕ} (hT : 0 < T)
    {A2Bar N0 : ℝ} (hA : 0 ≤ A2Bar) (hN0 : 1 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (X : Matrix (Fin M) (Fin T) ℂ)
    (hTr : 0 < (Matrix.trace (Hs * Matrix.sampleCovariance X * Hs.conjTranspose)).re) :
    paperTestStatMeanH1 A2Bar (T : ℝ)
        (Matrix.trace (Hs * Matrix.sampleCovariance X * Hs.conjTranspose)).re <
      ∫ ω : (Fin 1 ⊕ (Fin Ns × Fin T)) → ℂ, cfarTestStatistic (rayleighReceivedSignal Hs X ω) Hs X
        ∂(rayleighH1Measure Ns T A2Bar N0) := by
  rw [integral_cfarTestStatistic_H1 hT hA (by linarith) Hs X hTr, testStatMeanH1_def,
    paperTestStatMeanH1_def]; have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  nlinarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hN0 hTpos) hTr]

/-- **Erratum 3 witness (`sync_icassp.tex:253`)**: at $N_0 = 2$, $\mathbb{E}[Z \mid \mathcal{H}_1]$
equals `testStatMeanH1` and strictly exceeds `paperTestStatMeanH1`. -/
theorem erratum3_testStatMeanH1_missing_N0 :
    let Hs : Matrix (Fin 2) (Fin 2) ℂ := 1; let X : Matrix (Fin 2) (Fin 2) ℂ := 1
    let tr := (Matrix.trace (Hs * Matrix.sampleCovariance X * Hs.conjTranspose)).re
    (∫ ω : (Fin 1 ⊕ (Fin 2 × Fin 2)) → ℂ,
      cfarTestStatistic (rayleighReceivedSignal Hs X ω) Hs X ∂(rayleighH1Measure 2 2 1 2)) =
        testStatMeanH1 1 2 2 tr ∧ paperTestStatMeanH1 1 2 tr <
        ∫ ω : (Fin 1 ⊕ (Fin 2 × Fin 2)) → ℂ,
          cfarTestStatistic (rayleighReceivedSignal Hs X ω) Hs X
          ∂(rayleighH1Measure 2 2 1 2) := by
  dsimp only; have hT : (0 : ℕ) < 2 := Nat.zero_lt_two; let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
  have htr_val : (Matrix.trace (I₂ * Matrix.sampleCovariance I₂ * I₂ᴴ)).re = 1 := by
    have hmul := mul_trace_channel_sampleCovariance_re hT I₂ I₂
    simp only [I₂, Matrix.mul_one, Nat.cast_ofNat] at hmul
    have hsum : (∑ i : Fin 2, ∑ t : Fin 2, Complex.normSq (I₂ i t)) = 2 := by
      simp [I₂, Matrix.one_apply]
    rw [hsum] at hmul; linarith
  have hTr : 0 < (Matrix.trace (I₂ * Matrix.sampleCovariance I₂ * I₂ᴴ)).re := by
    rw [htr_val]; norm_num
  exact ⟨by simpa only [Nat.cast_ofNat] using
      integral_cfarTestStatistic_H1 hT zero_le_one (by norm_num) I₂ I₂ hTr,
    by simpa only [Nat.cast_ofNat] using
      integral_cfarTestStatistic_H1_gt_paperTestStatMeanH1 hT zero_le_one (by norm_num) I₂ I₂ hTr⟩

end ExponentialLawsAndSNR

/-! ### Section 3.2 (First Half): Fixed-Power Covariance Maximization (Eqs. (21)--(25)) -/

section FixedPowerCovOptimization

/-- Feasible set of PSD covariance matrices with $\mathrm{Tr}(\mathbf{R}_{\mathbf{X}}) = P$. -/
def fixedPowerCovSet (M : ℕ) (P : ℝ) : Set (Matrix (Fin M) (Fin M) ℂ) :=
  {R | R.PosSemidef ∧ (Matrix.trace R).re = P}
theorem fixedPowerCovSet_def (M : ℕ) (P : ℝ) :
    fixedPowerCovSet M P = {R | R.PosSemidef ∧ (Matrix.trace R).re = P} := by rfl
@[simp, grind =]
theorem mem_fixedPowerCovSet_iff {M : ℕ} {P : ℝ} {R : Matrix (Fin M) (Fin M) ℂ} :
    R ∈ fixedPowerCovSet M P ↔ R.PosSemidef ∧ (Matrix.trace R).re = P := by rfl

theorem detectionProb_radarSNR_le_iff_trace_le {Ns M : ℕ} {pFA A2Bar T N0 : ℝ} (hp0 : 0 < pFA)
    (hp1 : pFA < 1) (hA : 0 < A2Bar) (hT : 0 < T) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    {R₁ R₂ : Matrix (Fin M) (Fin M) ℂ} (hR₁ : R₁.PosSemidef) (hR₂ : R₂.PosSemidef) :
    detectionProb pFA (radarSNR A2Bar T N0 (Matrix.trace (Hs * R₁ * Hs.conjTranspose)).re) ≤
      detectionProb pFA (radarSNR A2Bar T N0 (Matrix.trace (Hs * R₂ * Hs.conjTranspose)).re) ↔
      (Matrix.trace (Hs * R₁ * Hs.conjTranspose)).re ≤
        (Matrix.trace (Hs * R₂ * Hs.conjTranspose)).re := by
  have hρ₁ : -1 < radarSNR A2Bar T N0 (Matrix.trace (Hs * R₁ * Hs.conjTranspose)).re := by
    linarith [radarSNR_nonneg hA.le hT.le hN0.le (trace_channelCov_re_nonneg Hs hR₁)]
  have hρ₂ : -1 < radarSNR A2Bar T N0 (Matrix.trace (Hs * R₂ * Hs.conjTranspose)).re := by
    linarith [radarSNR_nonneg hA.le hT.le hN0.le (trace_channelCov_re_nonneg Hs hR₂)]
  rw [detectionProb_le_detectionProb_iff hp0 hp1 hρ₁ hρ₂]
  exact (strictMono_radarSNR hA hT hN0).le_iff_le

/-- Equivalence of Eqs. (21) and (22) (lines 280--287). -/
theorem maximizes_detectionProb_iff_maximizes_channelTrace {Ns M : ℕ} {pFA A2Bar T N0 : ℝ}
    (hp0 : 0 < pFA) (hp1 : pFA < 1) (hA : 0 < A2Bar) (hT : 0 < T) (hN0 : 0 < N0)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) {S : Set (Matrix (Fin M) (Fin M) ℂ)}
    (hS : ∀ R ∈ S, R.PosSemidef) {R_opt : Matrix (Fin M) (Fin M) ℂ} (hR_opt : R_opt ∈ S) :
    (∀ R ∈ S, detectionProb pFA
        (radarSNR A2Bar T N0 (Matrix.trace (Hs * R * Hs.conjTranspose)).re) ≤ detectionProb pFA
          (radarSNR A2Bar T N0 (Matrix.trace (Hs * R_opt * Hs.conjTranspose)).re)) ↔
      (∀ R ∈ S, (Matrix.trace (Hs * R * Hs.conjTranspose)).re ≤
        (Matrix.trace (Hs * R_opt * Hs.conjTranspose)).re) :=
  forall₂_congr fun R hR ↦
    detectionProb_radarSNR_le_iff_trace_le hp0 hp1 hA hT hN0 Hs (hS R hR) (hS R_opt hR_opt)

theorem trace_mul_re_eq_sum_eigenvalues_mul_eigenbasis_diag {M : ℕ}
    (G : Matrix (Fin M) (Fin M) ℂ) (hG : G.IsHermitian) (R : Matrix (Fin M) (Fin M) ℂ) :
    (Matrix.trace (G * R)).re = ∑ i : Fin M, hG.eigenvalues i *
      (((hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ).conjTranspose * R *
        (hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)) i i).re := by
  set U : Matrix (Fin M) (Fin M) ℂ := (hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
  set D : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hG.eigenvalues)
  have hspec : G = U * D * U.conjTranspose := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, D] using
      hG.spectral_theorem
  have htr : Matrix.trace (G * R) = Matrix.trace (D * (U.conjTranspose * R * U)) := by
    rw [hspec, Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr]; simp only [Matrix.trace, Matrix.diag_apply, D, Matrix.diagonal_mul,
    Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem trace_re_eq_sum_eigenbasis_diag {M : ℕ} (G : Matrix (Fin M) (Fin M) ℂ)
    (hG : G.IsHermitian) (R : Matrix (Fin M) (Fin M) ℂ) : (Matrix.trace R).re = ∑ i : Fin M,
      (((hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ).conjTranspose * R *
        (hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)) i i).re := by
  set U : Matrix (Fin M) (Fin M) ℂ := (hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
  have hU : U * U.conjTranspose = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, U] using
      Unitary.coe_mul_star_self hG.eigenvectorUnitary
  have htr : Matrix.trace R = Matrix.trace (U.conjTranspose * R * U) := by
    calc Matrix.trace R = Matrix.trace (U * (U.conjTranspose * R)) := by
          rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
      _ = Matrix.trace (U.conjTranspose * R * U) := Matrix.trace_mul_comm _ _
  rw [htr]; simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]

private theorem eigenbasis_diag_re_nonneg {M : ℕ} (G : Matrix (Fin M) (Fin M) ℂ)
    (hG : G.IsHermitian) {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosSemidef) (i : Fin M) :
    0 ≤ (((hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ).conjTranspose * R *
      (hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)) i i).re :=
  (Complex.nonneg_iff.mp (hR.conjTranspose_mul_mul_same _).diag_nonneg).1

/-- Hermitian Rayleigh--trace upper bound using canonical `hG.maxEigenvalue` (lines 285--291). -/
theorem trace_mul_re_le_maxEigenvalue_mul_trace {M : ℕ} [Nonempty (Fin M)]
    (G : Matrix (Fin M) (Fin M) ℂ) (hG : G.IsHermitian) {R : Matrix (Fin M) (Fin M) ℂ}
    (hR : R.PosSemidef) : (Matrix.trace (G * R)).re ≤ hG.maxEigenvalue * (Matrix.trace R).re := by
  rw [trace_mul_re_eq_sum_eigenvalues_mul_eigenbasis_diag G hG R,
    trace_re_eq_sum_eigenbasis_diag G hG R, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (hG.eigenvalues_le_maxEigenvalue i) (eigenbasis_diag_re_nonneg G hG hR i)

/-- Fixed-power channel trace bound (Eqs. (22)--(23)). -/
theorem trace_channelCov_le_maxEigenvalue_mul_power {Ns M : ℕ} [Nonempty (Fin M)]
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosSemidef)
    {P : ℝ} (hP : (Matrix.trace R).re = P) : (Matrix.trace (Hs * R * Hs.conjTranspose)).re ≤
      (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue * P := by
  rw [trace_channelCov_re_eq, ← hP]
  exact trace_mul_re_le_maxEigenvalue_mul_trace (Hs.conjTranspose * Hs)
    (Matrix.isHermitian_conjTranspose_mul_self Hs) hR

/-- Equality characterization for the Hermitian Rayleigh--trace bound (Eq. (23)). -/
theorem trace_mul_re_eq_maxEigenvalue_mul_trace_iff {M : ℕ} [Nonempty (Fin M)]
    (G : Matrix (Fin M) (Fin M) ℂ) (hG : G.IsHermitian) {R : Matrix (Fin M) (Fin M) ℂ}
    (hR : R.PosSemidef) : (Matrix.trace (G * R)).re = hG.maxEigenvalue * (Matrix.trace R).re ↔
      ∀ i : Fin M, hG.eigenvalues i < hG.maxEigenvalue →
        (((hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ).conjTranspose * R *
          (hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)) i i).re = 0 := by
  set U : Matrix (Fin M) (Fin M) ℂ := (hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
  have hdiff : hG.maxEigenvalue * (Matrix.trace R).re - (Matrix.trace (G * R)).re =
      ∑ i : Fin M, (hG.maxEigenvalue - hG.eigenvalues i) * ((U.conjTranspose * R * U) i i).re := by
    rw [trace_mul_re_eq_sum_eigenvalues_mul_eigenbasis_diag G hG R,
      trace_re_eq_sum_eigenbasis_diag G hG R, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      0 ≤ (hG.maxEigenvalue - hG.eigenvalues i) * ((U.conjTranspose * R * U) i i).re :=
    fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hG.eigenvalues_le_maxEigenvalue i))
      (eigenbasis_diag_re_nonneg G hG hR i)
  rw [← sub_eq_zero, neg_eq_zero.symm, neg_sub, hdiff, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  refine ⟨fun h i hi ↦ ?_, fun h i _ ↦ ?_⟩
  · exact (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (sub_ne_zero.mpr hi.ne.symm)
  · by_cases hlt : hG.eigenvalues i < hG.maxEigenvalue
    · rw [h i hlt, mul_zero]
    · rw [le_antisymm (hG.eigenvalues_le_maxEigenvalue i) (not_lt.mp hlt), sub_self, zero_mul]

private theorem posSemidef_col_eq_zero_of_diag_re_eq_zero {M : ℕ}
    {P_mat : Matrix (Fin M) (Fin M) ℂ} (hP : P_mat.PosSemidef) {i : Fin M}
    (hi : (P_mat i i).re = 0) (j : Fin M) : P_mat j i = 0 := by
  have hdiag : P_mat i i = 0 := Complex.ext hi (Complex.nonneg_iff.mp hP.diag_nonneg).2.symm
  have hdot : star (Pi.single i (1 : ℂ)) ⬝ᵥ (P_mat *ᵥ Pi.single i (1 : ℂ)) = 0 := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply, hdiag]
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] using
    congr_fun (hP.dotProduct_mulVec_zero_iff.mp hdot) j

private theorem posSemidef_row_eq_zero_of_diag_re_eq_zero {M : ℕ}
    {P_mat : Matrix (Fin M) (Fin M) ℂ} (hP : P_mat.PosSemidef) {i : Fin M}
    (hi : (P_mat i i).re = 0) (j : Fin M) : P_mat i j = 0 := by
  have hcol := posSemidef_col_eq_zero_of_diag_re_eq_zero hP hi j
  have hsymm : P_mat i j = star (P_mat j i) := by
    simpa only [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hP.isHermitian i) j).symm
  rw [hsymm, hcol, star_zero]

/-! ### General-Multiplicity Optimal Covariance Structure and Distribution (Eqs. (23)--(24)) -/

section GeneralMultiplicityEigenspace

/-- Transmit covariance $\mathbf{U}_{\max}\mathrm{diag}(\mathbf{d})\mathbf{U}_{\max}^{\mathrm{H}}$
(Eq. (23), lines 288--291). -/
def eigenspaceCov {M : ℕ} {ι : Type*} [Fintype ι] (U_max : Matrix (Fin M) ι ℂ) (d : ι → ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ ∑ k : ι, U_max i k * ((d k : ℂ) * star (U_max j k))
theorem eigenspaceCov_def {M : ℕ} {ι : Type*} [Fintype ι] (U_max : Matrix (Fin M) ι ℂ)
    (d : ι → ℝ) : eigenspaceCov U_max d =
      Matrix.of fun i j ↦ ∑ k : ι, U_max i k * ((d k : ℂ) * star (U_max j k)) := by rfl
@[simp, grind =]
theorem eigenspaceCov_apply {M : ℕ} {ι : Type*} [Fintype ι] (U_max : Matrix (Fin M) ι ℂ)
    (d : ι → ℝ) (i j : Fin M) :
    eigenspaceCov U_max d i j = ∑ k : ι, U_max i k * ((d k : ℂ) * star (U_max j k)) := by rfl
theorem eigenspaceCov_eq_mul_diagonal {M : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U_max : Matrix (Fin M) ι ℂ) (d : ι → ℝ) : eigenspaceCov U_max d =
      U_max * Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ d) * U_maxᴴ := by
  ext i j; rw [eigenspaceCov_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal]; exact Finset.sum_congr rfl fun k _ ↦ by ring
theorem posSemidef_eigenspaceCov {M : ℕ} {ι : Type*} [Fintype ι] (U_max : Matrix (Fin M) ι ℂ)
    {d : ι → ℝ} (hd : ∀ k, 0 ≤ d k) : (eigenspaceCov U_max d).PosSemidef := by
  classical
  rw [eigenspaceCov_eq_mul_diagonal]
  have hdiag : (Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ d)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun k ↦ by
      simpa only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] using
        Complex.nonneg_iff.mpr ⟨hd k, rfl⟩
  simpa only [Matrix.conjTranspose_conjTranspose] using hdiag.conjTranspose_mul_mul_same U_maxᴴ
theorem trace_eigenspaceCov {M : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U_max : Matrix (Fin M) ι ℂ} (hU : U_maxᴴ * U_max = 1) (d : ι → ℝ) :
    Matrix.trace (eigenspaceCov U_max d) = ((∑ k : ι, d k : ℝ) : ℂ) := by
  rw [eigenspaceCov_eq_mul_diagonal, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU,
    Matrix.one_mul, Matrix.trace_diagonal]
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sum]
@[simp, grind =]
theorem trace_eigenspaceCov_re {M : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U_max : Matrix (Fin M) ι ℂ} (hU : U_maxᴴ * U_max = 1) (d : ι → ℝ) :
    (Matrix.trace (eigenspaceCov U_max d)).re = ∑ k : ι, d k := by
  rw [trace_eigenspaceCov hU d, Complex.ofReal_re]
theorem eigenspaceCov_mem_fixedPowerCovSet {M : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U_max : Matrix (Fin M) ι ℂ} (hU : U_maxᴴ * U_max = 1) {d : ι → ℝ} (hd : ∀ k, 0 ≤ d k)
    {P : ℝ} (hP : ∑ k : ι, d k = P) : eigenspaceCov U_max d ∈ fixedPowerCovSet M P :=
  ⟨posSemidef_eigenspaceCov U_max hd, by rw [trace_eigenspaceCov_re hU d, hP]⟩
theorem trace_mul_eigenspaceCov_re {M : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix (Fin M) (Fin M) ℂ) (lam : ℝ) {U_max : Matrix (Fin M) ι ℂ}
    (hU : U_maxᴴ * U_max = 1) (hGU : G * U_max = (lam : ℂ) • U_max) (d : ι → ℝ) :
    (Matrix.trace (G * eigenspaceCov U_max d)).re = lam * ∑ k : ι, d k := by
  rw [eigenspaceCov_eq_mul_diagonal, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hGU, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU,
    Matrix.one_mul, Matrix.trace_diagonal]
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum, zero_mul, sub_zero]

/-- **Sufficiency of Eq. (23)** for channel output trace maximization. -/
theorem maximizes_channelTrace_eigenspaceCov {Ns M : ℕ} [Nonempty (Fin M)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    {U_max : Matrix (Fin M) ι ℂ} (hU : U_maxᴴ * U_max = 1)
    (hEig : (Hsᴴ * Hs) * U_max =
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue : ℂ) • U_max)
    {d : ι → ℝ} (hd : ∀ k, 0 ≤ d k) {P : ℝ} (hP : ∑ k : ι, d k = P) :
    eigenspaceCov U_max d ∈ fixedPowerCovSet M P ∧
      ∀ R ∈ fixedPowerCovSet M P, (Matrix.trace (Hs * R * Hsᴴ)).re ≤
        (Matrix.trace (Hs * eigenspaceCov U_max d * Hsᴴ)).re := by
  refine ⟨eigenspaceCov_mem_fixedPowerCovSet hU hd hP, fun R hR ↦ ?_⟩
  rcases mem_fixedPowerCovSet_iff.mp hR with ⟨hR_psd, hR_tr⟩
  rw [trace_channelCov_re_eq Hs (eigenspaceCov U_max d), trace_mul_eigenspaceCov_re (Hsᴴ * Hs)
    (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue hU hEig d, hP]
  exact trace_channelCov_le_maxEigenvalue_mul_power Hs hR_psd hR_tr

/-- **Sufficiency of Eq. (23)** for detection probability maximization. -/
theorem maximizes_detectionProb_eigenspaceCov {Ns M : ℕ} [Nonempty (Fin M)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {pFA A2Bar T N0 P : ℝ} (hp0 : 0 < pFA)
    (hp1 : pFA < 1) (hA : 0 ≤ A2Bar) (hT : 0 < T) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    {U_max : Matrix (Fin M) ι ℂ} (hU : U_maxᴴ * U_max = 1)
    (hEig : (Hsᴴ * Hs) * U_max =
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue : ℂ) • U_max)
    {d : ι → ℝ} (hd : ∀ k, 0 ≤ d k) (hP : ∑ k : ι, d k = P) :
    eigenspaceCov U_max d ∈ fixedPowerCovSet M P ∧
      ∀ R ∈ fixedPowerCovSet M P,
        detectionProb pFA (radarSNR A2Bar T N0 (Matrix.trace (Hs * R * Hsᴴ)).re) ≤
          detectionProb pFA
            (radarSNR A2Bar T N0 (Matrix.trace (Hs * eigenspaceCov U_max d * Hsᴴ)).re) := by
  obtain ⟨hmem, hmax⟩ := maximizes_channelTrace_eigenspaceCov Hs hU hEig hd hP
  refine ⟨hmem, fun R hR ↦ ?_⟩
  have hρ₁ : -1 < radarSNR A2Bar T N0 (Matrix.trace (Hs * R * Hsᴴ)).re := by
    linarith [radarSNR_nonneg hA hT.le hN0.le
      (trace_channelCov_re_nonneg Hs (mem_fixedPowerCovSet_iff.mp hR).1)]
  have hρ₂ : -1 < radarSNR A2Bar T N0 (Matrix.trace (Hs * eigenspaceCov U_max d * Hsᴴ)).re := by
    linarith [radarSNR_nonneg hA hT.le hN0.le
      (trace_channelCov_re_nonneg Hs (posSemidef_eigenspaceCov U_max hd))]
  rw [detectionProb_le_detectionProb_iff hp0 hp1 hρ₁ hρ₂, radarSNR_def, radarSNR_def]
  exact mul_le_mul_of_nonneg_left (hmax R hR) (by positivity)

private lemma sum_subtype_eq_sum_of_zero {α : Type*} [Fintype α] {β : Type*} [AddCommMonoid β]
    (p : α → Prop) [DecidablePred p] (f : α → β) (hf : ∀ a, ¬ p a → f a = 0) :
    (∑ a : {a // p a}, f a.1) = ∑ a : α, f a := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p,
    Finset.sum_eq_zero (fun a ha ↦ hf a (Finset.mem_filter.mp ha).2), add_zero]
  exact Finset.sum_bij (fun k _ ↦ k.1)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- **Necessity of Eq. (23) (lines 288--291)** for arbitrary
multiplicity of $\lambda_{\max}(\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}\mathbf{H}_{\mathrm{s}})$. -/
theorem exists_eigenspaceCov_eq_of_maximizes_channelTrace {Ns M : ℕ} [Nonempty (Fin M)]
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) {R : Matrix (Fin M) (Fin M) ℂ} {P : ℝ}
    (hR : R ∈ fixedPowerCovSet M P)
    (hmax : (Matrix.trace (Hs * R * Hsᴴ)).re =
      (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue * P) :
    let hG := Matrix.isHermitian_conjTranspose_mul_self Hs
    ∃ (_ : Fintype {i : Fin M // hG.eigenvalues i = hG.maxEigenvalue})
      (_ : DecidableEq {i : Fin M // hG.eigenvalues i = hG.maxEigenvalue})
      (U_max : Matrix (Fin M) {i : Fin M // hG.eigenvalues i = hG.maxEigenvalue} ℂ)
      (d : {i : Fin M // hG.eigenvalues i = hG.maxEigenvalue} → ℝ),
      U_maxᴴ * U_max = 1 ∧ (Hsᴴ * Hs) * U_max = ((hG.maxEigenvalue : ℝ) : ℂ) • U_max ∧
      (∀ k, 0 ≤ d k) ∧ ∑ k, d k = P ∧ R = eigenspaceCov U_max d := by
  classical
  dsimp only; set G := Hsᴴ * Hs; set hG := Matrix.isHermitian_conjTranspose_mul_self Hs
  let S_max := {i : Fin M // hG.eigenvalues i = hG.maxEigenvalue}
  rcases mem_fixedPowerCovSet_iff.mp hR with ⟨hR_psd, hR_tr⟩
  rw [trace_channelCov_re_eq, ← hR_tr] at hmax
  have h_zero := (trace_mul_re_eq_maxEigenvalue_mul_trace_iff G hG hR_psd).mp hmax
  set U : Matrix (Fin M) (Fin M) ℂ := (hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
  set P_mat : Matrix (Fin M) (Fin M) ℂ := Uᴴ * R * U
  have hP_psd : P_mat.PosSemidef := hR_psd.conjTranspose_mul_mul_same U
  have hP_sub_zero (i j : Fin M)
      (hij : hG.eigenvalues i ≠ hG.maxEigenvalue ∨ hG.eigenvalues j ≠ hG.maxEigenvalue) :
      P_mat i j = 0 := hij.elim
    (fun hi ↦ posSemidef_row_eq_zero_of_diag_re_eq_zero hP_psd
      (h_zero i (lt_of_le_of_ne (hG.eigenvalues_le_maxEigenvalue i) hi)) j)
    (fun hj ↦ posSemidef_col_eq_zero_of_diag_re_eq_zero hP_psd
      (h_zero j (lt_of_le_of_ne (hG.eigenvalues_le_maxEigenvalue j) hj)) i)
  let P_sub : Matrix S_max S_max ℂ := P_mat.submatrix Subtype.val Subtype.val
  have hP_sub_psd : P_sub.PosSemidef := hP_psd.submatrix Subtype.val
  have hP_sub_herm : P_sub.IsHermitian := hP_sub_psd.isHermitian
  set V : Matrix S_max S_max ℂ := (hP_sub_herm.eigenvectorUnitary : Matrix S_max S_max ℂ)
  let d : S_max → ℝ := hP_sub_herm.eigenvalues
  let U_Gmax : Matrix (Fin M) S_max ℂ := U.submatrix id Subtype.val
  let U_max : Matrix (Fin M) S_max ℂ := U_Gmax * V
  have hU_mul : U * Uᴴ = 1 := by simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, U]
    using Unitary.coe_mul_star_self hG.eigenvectorUnitary
  refine ⟨inferInstance, inferInstance, U_max, d, ?_, ?_, hP_sub_psd.eigenvalues_nonneg, ?_, ?_⟩
  · have hU_unit : Uᴴ * U = 1 := by simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, U]
      using Unitary.coe_star_mul_self hG.eigenvectorUnitary
    have hUG_orth : U_Gmaxᴴ * U_Gmax = 1 := by
      ext j k; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U_Gmax,
        Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Subtype.coe_inj] using congr_fun (congr_fun hU_unit j.1) k.1
    have hV_unit : Vᴴ * V = 1 := by simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, V]
      using Unitary.coe_star_mul_self hP_sub_herm.eigenvectorUnitary
    rw [show U_maxᴴ * U_max = Vᴴ * (U_Gmaxᴴ * U_Gmax) * V by simp only [U_max,
      Matrix.conjTranspose_mul, Matrix.mul_assoc], hUG_orth, Matrix.mul_one, hV_unit]
  · have hG_UG : G * U_Gmax = ((hG.maxEigenvalue : ℝ) : ℂ) • U_Gmax := by
      ext a k; simp only [Matrix.mul_apply, U_Gmax, Matrix.submatrix_apply, id_eq,
        Matrix.smul_apply, smul_eq_mul]
      have hcol : (fun j : Fin M ↦ U j k.1) = ⇑(hG.eigenvectorBasis k.1) :=
        funext fun j ↦ hG.eigenvectorUnitary_apply j k.1
      have heig := congr_fun (hG.mulVec_eigenvectorBasis k.1) a
      simp only [Matrix.mulVec, dotProduct, ← hcol, Pi.smul_apply, Complex.real_smul, k.2] at heig
      rw [heig, mul_comm]
    dsimp only [U_max]; rw [← Matrix.mul_assoc G, hG_UG, Matrix.smul_mul]
  · have htr_re_sub : (Matrix.trace P_sub).re = ∑ k : S_max, d k := by
      have htr : Matrix.trace P_sub = (∑ k : S_max, (d k : ℂ)) := by
        simpa only [d, RCLike.ofReal_eq_complex_ofReal] using hP_sub_herm.trace_eq_sum_eigenvalues
      rw [htr, Complex.re_sum]; simp only [Complex.ofReal_re]
    have htr_P : (Matrix.trace P_sub).re = (Matrix.trace P_mat).re := by
      simp only [Matrix.trace, Matrix.diag_apply, P_sub, Matrix.submatrix_apply, Complex.re_sum]
      exact sum_subtype_eq_sum_of_zero (fun i ↦ hG.eigenvalues i = hG.maxEigenvalue)
        (fun i ↦ (P_mat i i).re) fun i hi ↦ by rw [hP_sub_zero i i (Or.inl hi), Complex.zero_re]
    have htr_R : (Matrix.trace R).re = (Matrix.trace P_mat).re := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
    rw [← htr_re_sub, htr_P, ← htr_R, hR_tr]
  · have hP_spec : P_sub = V * Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ d) * Vᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, V, d] using
        hP_sub_herm.spectral_theorem
    have hR_rec : R = U * P_mat * Uᴴ := by
      rw [show R = (U * Uᴴ) * R * (U * Uᴴ) by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]]
      simp only [P_mat, Matrix.mul_assoc]
    have hcov_sub : eigenspaceCov U_max d = U_Gmax * P_sub * U_Gmaxᴴ := by
      rw [eigenspaceCov_eq_mul_diagonal]; dsimp only [U_max]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc U_Gmax V, Matrix.mul_assoc U_Gmax (V * _),
        ← Matrix.mul_assoc (V * _), ← hP_spec, ← Matrix.mul_assoc]
    rw [hcov_sub]; ext a b; rw [hR_rec]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U_Gmax, P_sub,
      Matrix.submatrix_apply, id_eq]
    have hcol (k : Fin M) :
        (∑ j : S_max, U a j.1 * P_mat j.1 k) = ∑ j : Fin M, U a j * P_mat j k :=
      sum_subtype_eq_sum_of_zero (fun j ↦ hG.eigenvalues j = hG.maxEigenvalue)
        (fun j ↦ U a j * P_mat j k) fun j hj ↦ by rw [hP_sub_zero j k (Or.inl hj), mul_zero]
    rw [sum_subtype_eq_sum_of_zero (fun k ↦ hG.eigenvalues k = hG.maxEigenvalue)
      (fun k ↦ (∑ j : S_max, U a j.1 * P_mat j.1 k) * star (U b k)) fun k hk ↦ by
        rw [Finset.sum_eq_zero fun j _ ↦ by rw [hP_sub_zero j.1 k (Or.inr hk), mul_zero]]
        exact zero_mul _]
    exact (Finset.sum_congr rfl fun k _ ↦ by rw [hcol k]).symm

end GeneralMultiplicityEigenspace

/-! ### Rank-One Principal Eigenvector Covariance and Multiplicity-One Uniqueness (Eq. (25)) -/

section RankOneAndMultiplicityOne

/-- Rank-one transmit covariance $\mathbf{R}_{\mathbf{X}}^{\mathrm{opt}} =
P \mathbf{u}_{\max} \mathbf{u}_{\max}^{\mathrm{H}}$ (line 300). -/
def rankOneOptCov {M : ℕ} (P : ℝ) (u_max : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (P : ℂ) • Matrix.vecMulVec u_max (star u_max)
theorem rankOneOptCov_def {M : ℕ} (P : ℝ) (u_max : Fin M → ℂ) :
    rankOneOptCov P u_max = (P : ℂ) • Matrix.vecMulVec u_max (star u_max) := by rfl
@[simp, grind =]
theorem rankOneOptCov_apply {M : ℕ} (P : ℝ) (u_max : Fin M → ℂ) (i j : Fin M) :
    rankOneOptCov P u_max i j = (P : ℂ) * (u_max i * star (u_max j)) := by
  simp [rankOneOptCov_def, Matrix.vecMulVec_apply]
theorem posSemidef_rankOneOptCov {M : ℕ} {P : ℝ} (hP : 0 ≤ P) (u_max : Fin M → ℂ) :
    (rankOneOptCov P u_max).PosSemidef := by
  rw [rankOneOptCov_def]
  exact (Matrix.posSemidef_vecMulVec_self_star u_max).smul (Complex.nonneg_iff.mpr ⟨hP, rfl⟩)
theorem trace_rankOneOptCov {M : ℕ} (P : ℝ) {u_max : Fin M → ℂ} (hu : star u_max ⬝ᵥ u_max = 1) :
    Matrix.trace (rankOneOptCov P u_max) = (P : ℂ) := by
  have htr : Matrix.trace (Matrix.vecMulVec u_max (star u_max)) = star u_max ⬝ᵥ u_max := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
      mul_comm]
  rw [rankOneOptCov_def, Matrix.trace_smul, htr, hu, smul_eq_mul, mul_one]
@[simp, grind =]
theorem trace_rankOneOptCov_re {M : ℕ} (P : ℝ) {u_max : Fin M → ℂ} (hu : star u_max ⬝ᵥ u_max = 1) :
    (Matrix.trace (rankOneOptCov P u_max)).re = P := by
  rw [trace_rankOneOptCov P hu, Complex.ofReal_re]
theorem rankOneOptCov_mem_fixedPowerCovSet {M : ℕ} {P : ℝ} (hP : 0 ≤ P) {u_max : Fin M → ℂ}
    (hu : star u_max ⬝ᵥ u_max = 1) : rankOneOptCov P u_max ∈ fixedPowerCovSet M P :=
  ⟨posSemidef_rankOneOptCov hP u_max, trace_rankOneOptCov_re P hu⟩
theorem trace_mul_rankOneOptCov_re {M : ℕ} (G : Matrix (Fin M) (Fin M) ℂ) (P lam : ℝ)
    {u_max : Fin M → ℂ} (hu : star u_max ⬝ᵥ u_max = 1)
    (hGu : G *ᵥ u_max = (lam : ℂ) • u_max) :
    (Matrix.trace (G * rankOneOptCov P u_max)).re = lam * P := by
  have htr : Matrix.trace (G * Matrix.vecMulVec u_max (star u_max)) =
      star u_max ⬝ᵥ (G *ᵥ u_max) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [rankOneOptCov_def, Matrix.mul_smul, Matrix.trace_smul, htr, hGu, dotProduct_smul, hu]
  simp [mul_comm]

theorem dotProduct_star_eigenvectorUnitary_col_self {M : ℕ}
    (G : Matrix (Fin M) (Fin M) ℂ) (hG : G.IsHermitian) (i₀ : Fin M) :
    star (fun j : Fin M ↦ (hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) j i₀) ⬝ᵥ
      (fun j : Fin M ↦ (hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) j i₀) = 1 := by
  set U : Matrix (Fin M) (Fin M) ℂ := (hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
  have hU : U.conjTranspose * U = 1 := by
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, U] using
      Unitary.coe_star_mul_self hG.eigenvectorUnitary
  simpa only [dotProduct, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq] using congr_fun (congr_fun hU i₀) i₀

theorem mulVec_eigenvectorUnitary_col {M : ℕ}
    (G : Matrix (Fin M) (Fin M) ℂ) (hG : G.IsHermitian) (i₀ : Fin M) :
    G *ᵥ (fun j : Fin M ↦ (hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) j i₀) =
      (hG.eigenvalues i₀ : ℂ) •
        (fun j : Fin M ↦ (hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) j i₀) := by
  have hcol : (fun j : Fin M ↦ (hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) j i₀) =
      ⇑(hG.eigenvectorBasis i₀) := funext fun j ↦ hG.eigenvectorUnitary_apply j i₀
  ext j; simpa only [hcol, Pi.smul_apply, Complex.real_smul, smul_eq_mul] using
    congr_fun (hG.mulVec_eigenvectorBasis i₀) j

/-- Multiplicity-one uniqueness of the optimal transmit covariance matrix (line 300). -/
theorem eq_rankOneOptCov_of_unique_maxEigenvalue {M : ℕ} [Nonempty (Fin M)]
    (G : Matrix (Fin M) (Fin M) ℂ) (hG : G.IsHermitian) {i₀ : Fin M}
    (hi₀ : hG.eigenvalues i₀ = hG.maxEigenvalue)
    (h_unique : ∀ i : Fin M, i ≠ i₀ → hG.eigenvalues i < hG.maxEigenvalue)
    {R : Matrix (Fin M) (Fin M) ℂ} (hR : R.PosSemidef) {P : ℝ}
    (hR_tr : (Matrix.trace R).re = P) : (Matrix.trace (G * R)).re = hG.maxEigenvalue * P ↔
      R = rankOneOptCov P
        (fun j : Fin M ↦ (hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) j i₀) := by
  set U : Matrix (Fin M) (Fin M) ℂ := (hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
  refine ⟨fun h_opt ↦ ?_, ?_⟩
  · rw [← hR_tr] at h_opt
    have h_zero := (trace_mul_re_eq_maxEigenvalue_mul_trace_iff G hG hR).mp h_opt
    set P_mat : Matrix (Fin M) (Fin M) ℂ := U.conjTranspose * R * U
    have hP_psd : P_mat.PosSemidef := hR.conjTranspose_mul_mul_same U
    have hP_diag_zero (i : Fin M) (hi : i ≠ i₀) : (P_mat i i).re = 0 := h_zero i (h_unique i hi)
    have hP_i0 : P_mat i₀ i₀ = (P : ℂ) := by
      have hsum := trace_re_eq_sum_eigenbasis_diag G hG R; rw [hR_tr] at hsum
      rw [hsum, Finset.sum_eq_single i₀ (fun i _ hi ↦ hP_diag_zero i hi)
        (fun hm ↦ (hm (Finset.mem_univ i₀)).elim)] at *
      exact Complex.ext hsum.symm (Complex.nonneg_iff.mp hP_psd.diag_nonneg).2.symm
    have hP_entry (j k : Fin M) : P_mat j k = if j = i₀ ∧ k = i₀ then (P : ℂ) else 0 := by
      split_ifs with hjk
      · rcases hjk with ⟨rfl, rfl⟩; exact hP_i0
      · by_cases hj : j = i₀
        · exact posSemidef_col_eq_zero_of_diag_re_eq_zero hP_psd
            (hP_diag_zero k (fun hk ↦ hjk ⟨hj, hk⟩)) j
        · exact posSemidef_row_eq_zero_of_diag_re_eq_zero hP_psd (hP_diag_zero j hj) k
    have hU : U * U.conjTranspose = 1 := by simpa only [Unitary.coe_star,
      Matrix.star_eq_conjTranspose, U] using Unitary.coe_mul_star_self hG.eigenvectorUnitary
    rw [show R = U * P_mat * U.conjTranspose by
      rw [show R = (U * U.conjTranspose) * R * (U * U.conjTranspose) by
        rw [hU, Matrix.one_mul, Matrix.mul_one]]; simp only [P_mat, Matrix.mul_assoc]]
    ext a b; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hP_entry, rankOneOptCov_apply]
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj]) (fun hm ↦
        (hm (Finset.mem_univ i₀)).elim), Finset.sum_eq_single i₀ (fun k _ hk ↦ by simp [hk])
        (fun hm ↦ (hm (Finset.mem_univ i₀)).elim)]
    simp [mul_left_comm, mul_assoc]
  · rintro rfl; exact trace_mul_rankOneOptCov_re G P hG.maxEigenvalue
      (dotProduct_star_eigenvectorUnitary_col_self G hG i₀)
      (by rw [← hi₀]; exact mulVec_eigenvectorUnitary_col G hG i₀)

/-- Pushforward distribution of transmit covariance matrices on the principal eigenspace
(lines 292--297). -/
noncomputable def principalEigenspaceDiagDist {M : ℕ} {ι : Type*} [Fintype ι]
    (U_max : Matrix (Fin M) ι ℂ) (ν_P : Measure (ι → ℝ)) :
    Measure (Matrix (Fin M) (Fin M) ℂ) := ν_P.map (eigenspaceCov U_max)
theorem principalEigenspaceDiagDist_def {M : ℕ} {ι : Type*} [Fintype ι]
    (U_max : Matrix (Fin M) ι ℂ) (ν_P : Measure (ι → ℝ)) :
    principalEigenspaceDiagDist U_max ν_P = ν_P.map (eigenspaceCov U_max) := by rfl
private lemma continuous_eigenspaceCov {M : ℕ} {ι : Type*} [Fintype ι]
    (U_max : Matrix (Fin M) ι ℂ) : Continuous (eigenspaceCov U_max) :=
  continuous_pi fun _ ↦ continuous_pi fun _ ↦ by simp only [eigenspaceCov_apply]; fun_prop
instance isProbabilityMeasure_principalEigenspaceDiagDist {M : ℕ} {ι : Type*} [Fintype ι]
    (U_max : Matrix (Fin M) ι ℂ) (ν_P : Measure (ι → ℝ)) [IsProbabilityMeasure ν_P] :
    IsProbabilityMeasure (principalEigenspaceDiagDist U_max ν_P) := by
  rw [principalEigenspaceDiagDist_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_eigenspaceCov U_max).measurable.aemeasurable).mpr inferInstance

/-- **Conditional optimal covariance distribution (lines 292--297)**:
`principalEigenspaceDiagDist U_max ν_P` is a probability measure supported a.e. on
`optSliceSet` at power $P$. -/
theorem ae_mem_optSliceSet_principalEigenspaceDiagDist {Ns M : ℕ} [Nonempty (Fin M)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {pFA A2Bar T N0 P : ℝ} (hp0 : 0 < pFA)
    (hp1 : pFA < 1) (hA : 0 ≤ A2Bar) (hT : 0 < T) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    {U_max : Matrix (Fin M) ι ℂ} (hU : U_maxᴴ * U_max = 1)
    (hEig : (Hsᴴ * Hs) * U_max =
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue : ℂ) • U_max)
    {ν_P : Measure (ι → ℝ)} [IsProbabilityMeasure ν_P]
    (hν : ∀ᵐ d ∂ν_P, (∀ k, 0 ≤ d k) ∧ ∑ k, d k = P) :
    IsProbabilityMeasure (principalEigenspaceDiagDist U_max ν_P) ∧
      ∀ᵐ R ∂principalEigenspaceDiagDist U_max ν_P,
        R ∈ optSliceSet {R : Matrix (Fin M) (Fin M) ℂ | R.PosSemidef}
          (fun R ↦ -detectionProb pFA (radarSNR A2Bar T N0 (Matrix.trace (Hs * R * Hsᴴ)).re))
          (fun R ↦ (Matrix.trace R).re) P := by
  let g := Matrix.isHermitian_conjTranspose_mul_self Hs
  let S_eq : Set (Matrix (Fin M) (Fin M) ℂ) := {R | R.PosSemidef} ∩
    {R | (Matrix.trace R).re = P} ∩ {R | (Matrix.trace (Hs * R * Hsᴴ)).re = g.maxEigenvalue * P}
  have hS_closed : IsClosed S_eq := by
    have htr : Continuous (fun R : Matrix (Fin M) (Fin M) ℂ ↦ (Matrix.trace R).re) := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]; fun_prop
    have hch : Continuous (fun R : Matrix (Fin M) (Fin M) ℂ ↦ (Matrix.trace (Hs * R * Hsᴴ)).re) :=
      by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]; fun_prop
    exact ((isClosed_posSemidef M).inter (isClosed_eq htr continuous_const)).inter
      (isClosed_eq hch continuous_const)
  have hsub : ∀ R ∈ S_eq, R ∈ optSliceSet {R : Matrix (Fin M) (Fin M) ℂ | R.PosSemidef}
      (fun R ↦ -detectionProb pFA (radarSNR A2Bar T N0 (Matrix.trace (Hs * R * Hsᴴ)).re))
      (fun R ↦ (Matrix.trace R).re) P := by
    rintro R ⟨⟨hR_psd, hR_tr⟩, hR_ch⟩
    refine (mem_optSliceSet_iff _ _ _ _ _).mpr
      ⟨hR_psd, hR_tr, fun R' hR'_psd hR'_tr ↦ neg_le_neg ?_⟩
    have hρ' : -1 < radarSNR A2Bar T N0 (Matrix.trace (Hs * R' * Hsᴴ)).re := by
      linarith [radarSNR_nonneg hA hT.le hN0.le (trace_channelCov_re_nonneg Hs hR'_psd)]
    have hρ : -1 < radarSNR A2Bar T N0 (Matrix.trace (Hs * R * Hsᴴ)).re := by
      linarith [radarSNR_nonneg hA hT.le hN0.le (trace_channelCov_re_nonneg Hs hR_psd)]
    rw [detectionProb_le_detectionProb_iff hp0 hp1 hρ' hρ, radarSNR_def, radarSNR_def, hR_ch]
    exact mul_le_mul_of_nonneg_left (trace_channelCov_le_maxEigenvalue_mul_power Hs hR'_psd hR'_tr)
      (by positivity)
  have hae_eq : ∀ᵐ R ∂(ν_P.map (eigenspaceCov U_max)), R ∈ S_eq := by
    refine (ae_map_iff (continuous_eigenspaceCov U_max).measurable.aemeasurable
      hS_closed.measurableSet).mpr ?_
    filter_upwards [hν] with d ⟨hd, hP⟩
    refine ⟨⟨posSemidef_eigenspaceCov U_max hd, ?_⟩, ?_⟩
    · change (Matrix.trace (eigenspaceCov U_max d)).re = P; rw [trace_eigenspaceCov_re hU d, hP]
    · rw [trace_channelCov_re_eq Hs, trace_mul_eigenspaceCov_re (Hsᴴ * Hs) g.maxEigenvalue
        hU hEig d, hP]
  refine ⟨inferInstance, ?_⟩; rw [principalEigenspaceDiagDist_def]; exact hae_eq.mono hsub

/-- Specialization of Eq. (24) to multiplicity $1$ (`ι = Fin 1`, line 300). -/
theorem principalEigenspaceDiagDist_fin_one_eq_dirac {M : ℕ} (u_max : Fin M → ℂ) (P : ℝ)
    {ν_P : Measure (Fin 1 → ℝ)} [IsProbabilityMeasure ν_P]
    (hν : ∀ᵐ d ∂ν_P, ∑ k : Fin 1, d k = P) :
    principalEigenspaceDiagDist (Matrix.of fun i (_ : Fin 1) ↦ u_max i) ν_P =
      Measure.dirac (rankOneOptCov P u_max) := by
  let U_max : Matrix (Fin M) (Fin 1) ℂ := Matrix.of fun i (_ : Fin 1) ↦ u_max i
  have hae : (eigenspaceCov U_max) =ᵐ[ν_P] fun _ ↦ rankOneOptCov P u_max := by
    filter_upwards [hν] with d hd; rw [Fin.sum_univ_one] at hd; ext i j
    simp only [eigenspaceCov_apply, Fin.sum_univ_one, U_max, Matrix.of_apply,
      rankOneOptCov_apply, hd]; ring
  rw [principalEigenspaceDiagDist_def, Measure.map_congr hae, Measure.map_const, measure_univ,
    one_smul]

/-- **Multiplicity-1 optimal conditional distribution uniqueness (line 300)**. -/
theorem eq_dirac_rankOneOptCov_of_ae_mem_optSliceSet {Ns M : ℕ} [Nonempty (Fin M)]
    {pFA A2Bar T N0 P : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1) (hA : 0 < A2Bar) (hT : 0 < T)
    (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ) {i₀ : Fin M}
    (hi₀ : (Matrix.isHermitian_conjTranspose_mul_self Hs).eigenvalues i₀ =
      (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue)
    (h_unique : ∀ i : Fin M, i ≠ i₀ →
      (Matrix.isHermitian_conjTranspose_mul_self Hs).eigenvalues i <
        (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue)
    {μ : Measure (Matrix (Fin M) (Fin M) ℂ)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ R ∂μ, R ∈ optSliceSet {R : Matrix (Fin M) (Fin M) ℂ | R.PosSemidef}
      (fun R ↦ -detectionProb pFA (radarSNR A2Bar T N0 (Matrix.trace (Hs * R * Hsᴴ)).re))
      (fun R ↦ (Matrix.trace R).re) P) : μ = Measure.dirac (rankOneOptCov P (fun j : Fin M ↦
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).eigenvectorUnitary :
        Matrix (Fin M) (Fin M) ℂ) j i₀)) := by
  let g := Matrix.isHermitian_conjTranspose_mul_self Hs
  let u_max : Fin M → ℂ := fun j ↦ (g.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) j i₀
  have hu := dotProduct_star_eigenvectorUnitary_col_self (Hsᴴ * Hs) g i₀
  have hGu : (Hsᴴ * Hs) *ᵥ u_max = (g.maxEigenvalue : ℂ) • u_max := by
    rw [← hi₀]; exact mulVec_eigenvectorUnitary_col (Hsᴴ * Hs) g i₀
  have hae : ∀ᵐ R ∂μ, R = rankOneOptCov P u_max := by
    filter_upwards [hμ] with R hR
    rcases (mem_optSliceSet_iff _ _ _ _ _).mp hR with ⟨hR_psd, hR_tr, hopt⟩
    have hP0 : 0 ≤ P := by rw [← hR_tr]; exact (Complex.nonneg_iff.mp hR_psd.trace_nonneg).1
    have hle_tr := (detectionProb_radarSNR_le_iff_trace_le hp0 hp1 hA hT hN0 Hs
      (posSemidef_rankOneOptCov hP0 u_max) hR_psd).mp (neg_le_neg_iff.mp
        (hopt _ (posSemidef_rankOneOptCov hP0 u_max) (trace_rankOneOptCov_re P hu)))
    have h_opt_tr : (Matrix.trace ((Hsᴴ * Hs) * R)).re = g.maxEigenvalue * P := by
      refine le_antisymm ?_ ?_
      · rw [← trace_channelCov_re_eq]
        exact trace_channelCov_le_maxEigenvalue_mul_power Hs hR_psd hR_tr
      · rw [← trace_channelCov_re_eq]
        exact (trace_channelCov_re_eq Hs _ ▸ (trace_mul_rankOneOptCov_re (Hsᴴ * Hs) P
          g.maxEigenvalue hu hGu).symm).trans_le hle_tr
    exact (eq_rankOneOptCov_of_unique_maxEigenvalue (Hsᴴ * Hs) g hi₀ h_unique hR_psd hR_tr).mp
      h_opt_tr
  have hnull : μ {R | ¬ R = rankOneOptCov P u_max} = 0 := ae_iff.mp hae
  ext s hs; by_cases hx : rankOneOptCov P u_max ∈ s
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hx, Pi.one_apply]
    have hsc : μ sᶜ = 0 := measure_mono_null (t := {R | ¬ R = rankOneOptCov P u_max})
      (fun R hRs hEq ↦ hRs (by rw [hEq]; exact hx)) hnull
    have hadd := measure_add_measure_compl (μ := μ) hs
    rw [hsc, add_zero, measure_univ] at hadd; exact hadd
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hx]
    exact measure_mono_null (t := {R | ¬ R = rankOneOptCov P u_max})
      (fun R hRs hEq ↦ hx (by rw [← hEq]; exact hRs)) hnull

end RankOneAndMultiplicityOne

end FixedPowerCovOptimization

end Papers.arxiv_2308_14336
