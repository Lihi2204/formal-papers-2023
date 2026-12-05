module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Yashvanth, Chandra R. Murthy, "Does an
   IRS Degrade Out-of-Band Performance?", arXiv:2302.12616 (v1),
   https://arxiv.org/abs/2302.12616, DOI: https://doi.org/10.1109/SPAWC53906.2023.10304535.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# IRS-Aided Multi-Operator Downlink System Model, Optimal Phase Configuration, and Ergodic Rates

This module formalizes Section II (`\label{sec:ch_model}`) and the first part of Section III
(`\label{sec:OOB_perf_analysis}`, Equations (1)–(7)) of L. Yashvanth and C. R. Murthy,
*"Does an IRS Degrade Out-of-Band Performance?"* (`arXiv:2302.12616v1`).

We model an $N$-element intelligent reflecting surface (IRS) shared by two cellular operators X and
Y operating in non-overlapping frequency bands and serving $K$ and $Q$ single-antenna user
equipments (UEs), respectively:

1. **Downlink Cascaded Channels and Received Signals (`\label{eq:airtel_downlink}`,
   `\label{eq:jio_downlink}`)**:
   - The diagonal IRS reflection matrix $\boldsymbol{\Theta} = \mathrm{diag}(e^{j\theta_1}, \dots,
     e^{j\theta_N})$ (`irsPhaseMatrix`), its unitarity (`irsPhaseMatrix_mul_conjTranspose`),
     the effective cascaded channel $h_d + \mathbf{g}^T \boldsymbol{\Theta} \mathbf{f}$
     (`irsCascadedChannel`), and the received baseband signal
     $y = (h_d + \mathbf{g}^T \boldsymbol{\Theta} \mathbf{f})x + n$ (`downlinkSignal`).
2. **Rate-Optimal In-Band IRS Phase Alignment (`\label{eq:basic_optimal_angle_X}`) and Beamforming
   Rate**:
   - Operator X's rate-optimal phase configuration
     $\theta_{n,k}^* = \arg(h_{d,k}) - (\arg(f_n^X) + \arg(g_{k,n}))$ (`optimalPhaseConfig`),
     coherent signal addition
     $|h_{d,k} + \mathbf{g}_k^T \boldsymbol{\Theta}^* \mathbf{f}^X| = |h_{d,k}| + \sum_{n=1}^N
     |f_n^X g_{k,n}|$ (`norm_irsCascadedChannel_optimalPhaseConfig`), and global phase optimality
     over all $\theta \in \mathbb{R}^N$ for both the effective channel power gain
     (`norm_sq_irsCascadedChannel_le_coherentChannelGain`) and the instantaneous spectral
     efficiency $R_k^{\mathrm{BF}}$ (`spectralEfficiency_irsCascadedChannel_le_beamformingRate`).
3. **Rayleigh Fading Laws, Circular Symmetry, and Round-Robin Ergodic Sum-SEs
   (`\label{eq:basic_airtel_rate}`, `\label{eq:basic_jio_rate}`, `\label{eq:sum-rate-template}`)**:
   - Scalar and $N$-dimensional isotropic proper complex Gaussian fading laws
     `complexGaussianLaw β` ($\mathcal{CN}(0, \beta)$) and `complexGaussianVecLaw N β`
     ($\mathcal{CN}(\mathbf{0}, \beta \mathbf{I}_N)$) built on
     `TauCeti.Probability.properComplexGaussianMeasure` and bridged to
     `ProbabilityTheory.stdComplexGaussianMeasure` and `MeasureTheory.Measure.pi`.
   - Circular symmetry invariance under unit-modulus phase rotations (`complexGaussianLaw_map_unit`,
     `complexGaussianVecLaw_map_irsPhaseMatrix`, `identDistrib_mul_exp_of_indepFun`,
     `identDistrib_irsCascadedChannel_of_indepFun`,
     `identDistrib_irsCascadedChannel_of_indepFun_randomPhase`), proving that
     $f_n^Y g_{q,n} e^{j\theta_{n,k}} \stackrel{d}{=} f_n^Y g_{q,n}$ and that the out-of-band (OOB)
     effective channel law and ergodic spectral efficiency are invariant under both deterministic
     and independent random phase vectors $\theta(\omega) \in \mathbb{R}^N$, including Operator X's
     optimal phase configuration $\theta_{n,k}^*(\omega)$.
   - Single-user ergodic spectral efficiencies $\langle R_k^{(X)} \rangle$ (`ergodicSEInBand`) and
     $\langle R_q^{(Y)} \rangle$ (`ergodicSEOutOfBand`) and round-robin ergodic sum spectral
     efficiencies $\bar{R}^{(X)}$ (`ergodicSumSEInBand`) and $\bar{R}^{(Y)}$
     (`ergodicSumSEOutOfBand`).

## Main declarations

- `Papers.«arxiv-2302.12616».irsPhaseMatrix`, `Papers.«arxiv-2302.12616».irsCascadedChannel`,
  `Papers.«arxiv-2302.12616».downlinkSignal`
- `Papers.«arxiv-2302.12616».optimalPhaseConfig`, `Papers.«arxiv-2302.12616».coherentChannelGain`,
  `Papers.«arxiv-2302.12616».unconfiguredChannelGain`,
  `Papers.«arxiv-2302.12616».norm_irsCascadedChannel_optimalPhaseConfig`,
  `Papers.«arxiv-2302.12616».norm_sq_irsCascadedChannel_le_coherentChannelGain`
- `Papers.«arxiv-2302.12616».spectralEfficiency`, `Papers.«arxiv-2302.12616».beamformingRate`,
  `Papers.«arxiv-2302.12616».spectralEfficiency_irsCascadedChannel_optimalPhaseConfig`,
  `Papers.«arxiv-2302.12616».spectralEfficiency_irsCascadedChannel_le_beamformingRate`
- `Papers.«arxiv-2302.12616».complexGaussianLaw`,
  `Papers.«arxiv-2302.12616».complexGaussianVecLaw`,
  `Papers.«arxiv-2302.12616».complexGaussianVecLaw_eq_pi`,
  `Papers.«arxiv-2302.12616».complexGaussianLaw_map_unit`,
  `Papers.«arxiv-2302.12616».complexGaussianVecLaw_map_irsPhaseMatrix`,
  `Papers.«arxiv-2302.12616».identDistrib_mul_exp_of_indepFun`,
  `Papers.«arxiv-2302.12616».identDistrib_irsCascadedChannel_of_indepFun`,
  `Papers.«arxiv-2302.12616».identDistrib_irsCascadedChannel_of_indepFun_randomPhase`
- `Papers.«arxiv-2302.12616».ergodicSEInBand`, `Papers.«arxiv-2302.12616».ergodicSEOutOfBand`,
  `Papers.«arxiv-2302.12616».ergodicSEOutOfBand_eq_with_phase`,
  `Papers.«arxiv-2302.12616».ergodicSEOutOfBand_eq_with_randomPhase`,
  `Papers.«arxiv-2302.12616».ergodicSEOutOfBand_eq_with_optimalPhaseConfig`,
  `Papers.«arxiv-2302.12616».ergodicSumSEInBand`,
  `Papers.«arxiv-2302.12616».ergodicSumSEOutOfBand`

## Source correspondence

- `IRS_arxiv_june.tex` (`arXiv:2302.12616v1`):
  - Section II (`\label{sec:ch_model}`), Equations `\label{eq:airtel_downlink}` and
    `\label{eq:jio_downlink}`: `irsPhaseMatrix`, `irsCascadedChannel`, `downlinkSignal`,
    `complexGaussianLaw`, `complexGaussianVecLaw`.
  - Section III (`\label{sec:OOB_perf_analysis}`), Equation `\label{eq:basic_optimal_angle_X}` and
    $R_k^{\mathrm{BF}}$: `optimalPhaseConfig`, `coherentChannelGain`, `beamformingRate`,
    `norm_irsCascadedChannel_optimalPhaseConfig`,
    `spectralEfficiency_irsCascadedChannel_optimalPhaseConfig`,
    `spectralEfficiency_irsCascadedChannel_le_beamformingRate`.
  - Section III, Equations `\label{eq:basic_airtel_rate}`, `\label{eq:basic_jio_rate}`, and
    `\label{eq:sum-rate-template}`: `ergodicSEInBand`, `ergodicSEOutOfBand`,
    `identDistrib_mul_exp_of_indepFun`, `identDistrib_irsCascadedChannel_of_indepFun_randomPhase`,
    `ergodicSEOutOfBand_eq_with_phase`, `ergodicSEOutOfBand_eq_with_randomPhase`,
    `ergodicSEOutOfBand_eq_with_optimalPhaseConfig`, `ergodicSumSEInBand`, `ergodicSumSEOutOfBand`.
-/

public section

open Finset MeasureTheory Matrix ProbabilityTheory Real
open scoped BigOperators ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2302_12616

/-! ### 1. IRS Diagonal Phase Matrix, Cascaded Channel, and Downlink Signal Model -/

section DownlinkModel

variable {N : ℕ}

/-- The $N \times N$ diagonal IRS reflection matrix
$\boldsymbol{\Theta} = \mathrm{diag}(e^{j\theta_1}, \dots, e^{j\theta_N})$ with unit-modulus
reflection coefficients $e^{j\theta_n}$ (`\label{eq:airtel_downlink}`,
`\label{eq:jio_downlink}`). -/
noncomputable def irsPhaseMatrix (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ Complex.exp ((θ n : ℂ) * Complex.I)

theorem irsPhaseMatrix_def (θ : Fin N → ℝ) :
    irsPhaseMatrix θ = Matrix.diagonal fun n ↦ Complex.exp ((θ n : ℂ) * Complex.I) := by rfl

@[simp, grind =]
theorem irsPhaseMatrix_apply_same (θ : Fin N → ℝ) (n : Fin N) :
    irsPhaseMatrix θ n n = Complex.exp ((θ n : ℂ) * Complex.I) :=
  Matrix.diagonal_apply_eq _ n

@[simp, grind =]
theorem irsPhaseMatrix_apply_ne (θ : Fin N → ℝ) {n m : Fin N} (h : n ≠ m) :
    irsPhaseMatrix θ n m = 0 :=
  Matrix.diagonal_apply_ne _ h

@[simp, grind =]
theorem irsPhaseMatrix_zero :
    irsPhaseMatrix (0 : Fin N → ℝ) = (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext n m
  by_cases h : n = m
  · subst h
    simp [irsPhaseMatrix]
  · simp [irsPhaseMatrix, h]

/-- Each diagonal entry of `irsPhaseMatrix θ` has unit complex norm. -/
theorem norm_irsPhaseMatrix_apply_same (θ : Fin N → ℝ) (n : Fin N) :
    ‖irsPhaseMatrix θ n n‖ = 1 := by
  rw [irsPhaseMatrix_apply_same, Complex.norm_exp_ofReal_mul_I]

/-- The diagonal IRS phase matrix $\boldsymbol{\Theta}$ is unitary:
$\boldsymbol{\Theta}\boldsymbol{\Theta}^{\mathrm{H}} = \mathbf{I}_N$. -/
@[simp, grind =]
theorem irsPhaseMatrix_mul_conjTranspose (θ : Fin N → ℝ) :
    irsPhaseMatrix θ * (irsPhaseMatrix θ)ᴴ = 1 := by
  rw [irsPhaseMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have hunit : (fun n : Fin N ↦ Complex.exp ((θ n : ℂ) * Complex.I) *
      (star fun n : Fin N ↦ Complex.exp ((θ n : ℂ) * Complex.I)) n) = fun _ ↦ (1 : ℂ) := by
    ext n
    simp only [Pi.star_apply, Complex.star_def]
    simpa [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I] using
      Complex.mul_conj (Complex.exp ((θ n : ℂ) * Complex.I))
  rw [hunit, Matrix.diagonal_one]

/-- The effective downlink channel $h_d + \mathbf{g}^T \boldsymbol{\Theta} \mathbf{f}$ from a
single-antenna base station to a single-antenna UE via direct channel $h_d \in \mathbb{C}$,
BS-to-IRS channel $\mathbf{f} \in \mathbb{C}^N$, IRS-to-UE channel $\mathbf{g} \in \mathbb{C}^N$,
and IRS phase configuration $\boldsymbol{\Theta} = \mathrm{diag}(e^{j\theta_1}, \dots,
e^{j\theta_N})$ (`\label{eq:airtel_downlink}`, `\label{eq:jio_downlink}`). -/
noncomputable def irsCascadedChannel (h_d : ℂ) (g f : Fin N → ℂ) (θ : Fin N → ℝ) : ℂ :=
  h_d + g ⬝ᵥ (irsPhaseMatrix θ *ᵥ f)

theorem irsCascadedChannel_def (h_d : ℂ) (g f : Fin N → ℂ) (θ : Fin N → ℝ) :
    irsCascadedChannel h_d g f θ = h_d + g ⬝ᵥ (irsPhaseMatrix θ *ᵥ f) := by rfl

/-- Componentwise sum expansion of the effective cascaded channel:
$h_d + \mathbf{g}^T \boldsymbol{\Theta} \mathbf{f} = h_d + \sum_{n=1}^N g_n e^{j\theta_n} f_n$. -/
@[simp, grind =]
theorem irsCascadedChannel_eq_sum (h_d : ℂ) (g f : Fin N → ℂ) (θ : Fin N → ℝ) :
    irsCascadedChannel h_d g f θ =
      h_d + ∑ n : Fin N, g n * (Complex.exp ((θ n : ℂ) * Complex.I) * f n) := by
  simp [irsCascadedChannel, irsPhaseMatrix, dotProduct, Matrix.mulVec_diagonal]

/-- At zero phase shift $\theta = 0$, the effective cascaded channel is
$h_d + \sum_{n=1}^N f_n g_n$. -/
theorem irsCascadedChannel_zero_phase (h_d : ℂ) (g f : Fin N → ℂ) :
    irsCascadedChannel h_d g f 0 = (∑ n : Fin N, f n * g n) + h_d := by
  rw [irsCascadedChannel_eq_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [mul_comm]

/-- In the absence of an IRS ($N = 0$), the effective cascaded channel reduces to the direct path
$h_d$. -/
theorem irsCascadedChannel_fin_zero (h_d : ℂ) (g f : Fin 0 → ℂ) (θ : Fin 0 → ℝ) :
    irsCascadedChannel h_d g f θ = h_d := by
  simp [irsCascadedChannel_eq_sum]

/-- Received baseband downlink signal $y = (h_d + \mathbf{g}^T \boldsymbol{\Theta} \mathbf{f})x + n$
at a UE served with transmitted data symbol $x \in \mathbb{C}$ and additive receiver noise
$n \in \mathbb{C}$ (`\label{eq:airtel_downlink}`, `\label{eq:jio_downlink}`). -/
noncomputable def downlinkSignal (h_d : ℂ) (g f : Fin N → ℂ) (θ : Fin N → ℝ)
    (x n_awgn : ℂ) : ℂ :=
  irsCascadedChannel h_d g f θ * x + n_awgn

theorem downlinkSignal_def (h_d : ℂ) (g f : Fin N → ℂ) (θ : Fin N → ℝ) (x n_awgn : ℂ) :
    downlinkSignal h_d g f θ x n_awgn = irsCascadedChannel h_d g f θ * x + n_awgn := by rfl

@[simp, grind =]
theorem downlinkSignal_eq_sum (h_d : ℂ) (g f : Fin N → ℂ) (θ : Fin N → ℝ) (x n_awgn : ℂ) :
    downlinkSignal h_d g f θ x n_awgn =
      (h_d + ∑ n : Fin N, g n * (Complex.exp ((θ n : ℂ) * Complex.I) * f n)) * x + n_awgn := by
  rw [downlinkSignal_def, irsCascadedChannel_eq_sum]

end DownlinkModel

/-! ### 2. Rate-Optimal Phase Configuration and Beamforming Rate -/

section OptimalPhase

variable {N : ℕ}

/-- Rate-optimal IRS phase configuration for an in-band UE with direct channel $h_d$, BS-to-IRS
channel $\mathbf{f}$, and IRS-to-UE channel $\mathbf{g}$ (`\label{eq:basic_optimal_angle_X}`):
$\theta_n^* = \angle h_d - (\angle f_n + \angle g_n)$ for $n = 1, \dots, N$. -/
noncomputable def optimalPhaseConfig (h_d : ℂ) (f g : Fin N → ℂ) (n : Fin N) : ℝ :=
  Complex.arg h_d - (Complex.arg (f n) + Complex.arg (g n))

theorem optimalPhaseConfig_def (h_d : ℂ) (f g : Fin N → ℂ) (n : Fin N) :
    optimalPhaseConfig h_d f g n =
      Complex.arg h_d - (Complex.arg (f n) + Complex.arg (g n)) := by rfl

@[simp, grind =]
theorem optimalPhaseConfig_apply (h_d : ℂ) (f g : Fin N → ℂ) (n : Fin N) :
    optimalPhaseConfig h_d f g n =
      Complex.arg h_d - (Complex.arg (f n) + Complex.arg (g n)) := by rfl

/-- Coherently aligned channel power gain $\left(|h_d| + \sum_{n=1}^N |f_n g_n|\right)^2$ achieved
by an in-band UE when the IRS is configured with `optimalPhaseConfig`
(`\label{eq:basic_optimal_angle_X}`, `\label{eq:basic_airtel_rate}`). -/
noncomputable def coherentChannelGain (h_d : ℂ) (f g : Fin N → ℂ) : ℝ :=
  ((∑ n : Fin N, ‖f n * g n‖) + ‖h_d‖) ^ 2

theorem coherentChannelGain_def (h_d : ℂ) (f g : Fin N → ℂ) :
    coherentChannelGain h_d f g = ((∑ n : Fin N, ‖f n * g n‖) + ‖h_d‖) ^ 2 := by rfl

theorem coherentChannelGain_nonneg (h_d : ℂ) (f g : Fin N → ℂ) :
    0 ≤ coherentChannelGain h_d f g :=
  sq_nonneg _

/-- Channel power gain $\left|\sum_{n=1}^N f_n g_n + h_d\right|^2$ of an out-of-band UE under a
circularly symmetric unaligned IRS (`\label{eq:basic_jio_rate}`, `\label{eq:aux_RV_defn}`). -/
noncomputable def unconfiguredChannelGain (h_d : ℂ) (f g : Fin N → ℂ) : ℝ :=
  ‖(∑ n : Fin N, f n * g n) + h_d‖ ^ 2

theorem unconfiguredChannelGain_def (h_d : ℂ) (f g : Fin N → ℂ) :
    unconfiguredChannelGain h_d f g = ‖(∑ n : Fin N, f n * g n) + h_d‖ ^ 2 := by rfl

theorem unconfiguredChannelGain_nonneg (h_d : ℂ) (f g : Fin N → ℂ) :
    0 ≤ unconfiguredChannelGain h_d f g :=
  sq_nonneg _

theorem norm_sq_irsCascadedChannel_zero_phase (h_d : ℂ) (g f : Fin N → ℂ) :
    ‖irsCascadedChannel h_d g f 0‖ ^ 2 = unconfiguredChannelGain h_d f g := by
  rw [irsCascadedChannel_zero_phase, unconfiguredChannelGain_def]

/-- Each reflected path under `optimalPhaseConfig` aligns in phase with $\arg(h_d)$:
$g_n e^{j\theta_n^*} f_n = |f_n g_n| e^{j\arg(h_d)}$. -/
private lemma reflected_term_optimalPhaseConfig (h_d : ℂ) (f g : Fin N → ℂ) (n : Fin N) :
    g n * (Complex.exp ((optimalPhaseConfig h_d f g n : ℂ) * Complex.I) * f n) =
      (‖f n * g n‖ : ℂ) * Complex.exp ((Complex.arg h_d : ℂ) * Complex.I) := by
  have hf := (Complex.norm_mul_exp_arg_mul_I (f n)).symm
  have hg := (Complex.norm_mul_exp_arg_mul_I (g n)).symm
  have hfg : (‖f n * g n‖ : ℂ) = (‖f n‖ : ℂ) * (‖g n‖ : ℂ) := by
    rw [norm_mul, Complex.ofReal_mul]
  have hexp :
      Complex.exp ((Complex.arg (g n) : ℂ) * Complex.I) *
        Complex.exp ((optimalPhaseConfig h_d f g n : ℂ) * Complex.I) *
        Complex.exp ((Complex.arg (f n) : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg h_d : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [optimalPhaseConfig_apply, Complex.ofReal_sub, Complex.ofReal_add]
    ring
  calc
    g n * (Complex.exp ((optimalPhaseConfig h_d f g n : ℂ) * Complex.I) * f n)
        = ((‖g n‖ : ℂ) * Complex.exp ((Complex.arg (g n) : ℂ) * Complex.I)) *
            (Complex.exp ((optimalPhaseConfig h_d f g n : ℂ) * Complex.I) *
              ((‖f n‖ : ℂ) * Complex.exp ((Complex.arg (f n) : ℂ) * Complex.I))) := by
           nth_rw 1 [hg, hf]
    _ = ((‖f n‖ : ℂ) * (‖g n‖ : ℂ)) *
          (Complex.exp ((Complex.arg (g n) : ℂ) * Complex.I) *
            Complex.exp ((optimalPhaseConfig h_d f g n : ℂ) * Complex.I) *
            Complex.exp ((Complex.arg (f n) : ℂ) * Complex.I)) := by ring
    _ = (‖f n * g n‖ : ℂ) * Complex.exp ((Complex.arg h_d : ℂ) * Complex.I) := by
          rw [hfg, hexp]

/-- Under `optimalPhaseConfig`, the effective cascaded channel factors as a nonnegative real
amplitude sum multiplied by the unit complex phase $e^{j\arg(h_d)}$. -/
theorem irsCascadedChannel_optimalPhaseConfig (h_d : ℂ) (f g : Fin N → ℂ) :
    irsCascadedChannel h_d g f (optimalPhaseConfig h_d f g) =
      (((∑ n : Fin N, ‖f n * g n‖) + ‖h_d‖ : ℝ) : ℂ) *
        Complex.exp ((Complex.arg h_d : ℂ) * Complex.I) := by
  rw [irsCascadedChannel_eq_sum]
  simp_rw [reflected_term_optimalPhaseConfig]
  rw [← Finset.sum_mul]
  nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I h_d]
  push_cast
  ring

/-- **Coherent Phase Alignment (`\label{eq:basic_optimal_angle_X}`)**: configuring the IRS with
`optimalPhaseConfig` yields exact coherent addition of the direct path and all $N$ reflected paths:
$\left|h_d + \mathbf{g}^T \boldsymbol{\Theta}^* \mathbf{f}\right| =
\sum_{n=1}^N |f_n g_n| + |h_d|$. -/
theorem norm_irsCascadedChannel_optimalPhaseConfig (h_d : ℂ) (f g : Fin N → ℂ) :
    ‖irsCascadedChannel h_d g f (optimalPhaseConfig h_d f g)‖ =
      (∑ n : Fin N, ‖f n * g n‖) + ‖h_d‖ := by
  have hnonneg : 0 ≤ (∑ n : Fin N, ‖f n * g n‖) + ‖h_d‖ :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
  rw [irsCascadedChannel_optimalPhaseConfig, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_of_nonneg hnonneg]

/-- Under `optimalPhaseConfig`, the squared magnitude of the effective channel equals
`coherentChannelGain h_d f g`. -/
theorem norm_sq_irsCascadedChannel_optimalPhaseConfig (h_d : ℂ) (f g : Fin N → ℂ) :
    ‖irsCascadedChannel h_d g f (optimalPhaseConfig h_d f g)‖ ^ 2 =
      coherentChannelGain h_d f g := by
  rw [norm_irsCascadedChannel_optimalPhaseConfig, coherentChannelGain_def]

/-- For every IRS phase configuration $\theta : \mathrm{Fin}\,N \to \mathbb{R}$, the effective
channel magnitude is bounded above by the coherently aligned amplitude sum
$\sum_{n=1}^N |f_n g_n| + |h_d|$. -/
theorem norm_irsCascadedChannel_le (h_d : ℂ) (g f : Fin N → ℂ) (θ : Fin N → ℝ) :
    ‖irsCascadedChannel h_d g f θ‖ ≤ (∑ n : Fin N, ‖f n * g n‖) + ‖h_d‖ := by
  rw [irsCascadedChannel_eq_sum, add_comm]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, mul_comm]

/-- **Phase Optimality for Channel Power Gain**: `optimalPhaseConfig` maximizes the effective
channel power gain $|h_d + \mathbf{g}^T \boldsymbol{\Theta} \mathbf{f}|^2$ over all phase vectors
$\theta \in \mathbb{R}^N$. -/
theorem norm_sq_irsCascadedChannel_le_coherentChannelGain
    (h_d : ℂ) (g f : Fin N → ℂ) (θ : Fin N → ℝ) :
    ‖irsCascadedChannel h_d g f θ‖ ^ 2 ≤ coherentChannelGain h_d f g := by
  rw [coherentChannelGain_def]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_irsCascadedChannel_le h_d g f θ) 2

/-- Instantaneous spectral efficiency $\log_2(1 + \frac{P}{\sigma^2} \gamma_{\mathrm{ch}})$ (in
bps/Hz) as a function of transmit power $P$, noise variance $\sigma^2$, and effective channel power
gain $\gamma_{\mathrm{ch}}$. -/
noncomputable def spectralEfficiency (P σ_sq gain : ℝ) : ℝ :=
  Real.logb 2 (1 + gain * (P / σ_sq))

theorem spectralEfficiency_def (P σ_sq gain : ℝ) :
    spectralEfficiency P σ_sq gain = Real.logb 2 (1 + gain * (P / σ_sq)) := by rfl

@[fun_prop]
theorem measurable_spectralEfficiency (P σ_sq : ℝ) :
    Measurable (spectralEfficiency P σ_sq) := by
  unfold spectralEfficiency Real.logb
  fun_prop

/-- Monotonicity of `spectralEfficiency` in the channel power gain for $0 \le P$, $0 < \sigma^2$,
and nonnegative channel gain. -/
theorem spectralEfficiency_le_spectralEfficiency {P σ_sq g₁ g₂ : ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σ_sq) (hg₁ : 0 ≤ g₁) (hle : g₁ ≤ g₂) :
    spectralEfficiency P σ_sq g₁ ≤ spectralEfficiency P σ_sq g₂ := by
  rw [spectralEfficiency_def, spectralEfficiency_def]
  have hsnr : 0 ≤ P / σ_sq := div_nonneg hP hσ.le
  refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
  linarith [mul_le_mul_of_nonneg_right hle hsnr]

/-- Instantaneous beamforming rate $R_k^{\mathrm{BF}} =
\log_2\left(1 + \frac{P}{\sigma^2}\left||h_{d,k}| + \sum_{n=1}^N |f_n^X g_{k,n}|\right|^2\right)$
achieved by UE-$k$ of Operator X under optimal IRS phase configuration (Section III, Equation (4)).
-/
noncomputable def beamformingRate (P σ_sq : ℝ) (h_d : ℂ) (f g : Fin N → ℂ) : ℝ :=
  spectralEfficiency P σ_sq (coherentChannelGain h_d f g)

theorem beamformingRate_def (P σ_sq : ℝ) (h_d : ℂ) (f g : Fin N → ℂ) :
    beamformingRate P σ_sq h_d f g =
      Real.logb 2 (1 + ((∑ n : Fin N, ‖f n * g n‖) + ‖h_d‖) ^ 2 * (P / σ_sq)) := by rfl

/-- Configuring the IRS with `optimalPhaseConfig` achieves the beamforming rate
$R_k^{\mathrm{BF}}$ (Section III, Equations (3)–(4)). -/
theorem spectralEfficiency_irsCascadedChannel_optimalPhaseConfig
    (P σ_sq : ℝ) (h_d : ℂ) (f g : Fin N → ℂ) :
    spectralEfficiency P σ_sq
        (‖irsCascadedChannel h_d g f (optimalPhaseConfig h_d f g)‖ ^ 2) =
      beamformingRate P σ_sq h_d f g := by
  rw [norm_sq_irsCascadedChannel_optimalPhaseConfig, beamformingRate]

/-- **Rate Optimality of `optimalPhaseConfig` (Section III, Equations (3)–(4))**: for $0 \le P$
and $0 < \sigma^2$, the instantaneous rate under any IRS phase configuration
$\theta : \mathrm{Fin}\,N \to \mathbb{R}$ is bounded above by $R_k^{\mathrm{BF}}$. -/
theorem spectralEfficiency_irsCascadedChannel_le_beamformingRate
    {P σ_sq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σ_sq) (h_d : ℂ) (g f : Fin N → ℂ) (θ : Fin N → ℝ) :
    spectralEfficiency P σ_sq (‖irsCascadedChannel h_d g f θ‖ ^ 2) ≤
      beamformingRate P σ_sq h_d f g :=
  spectralEfficiency_le_spectralEfficiency hP hσ (sq_nonneg _)
    (norm_sq_irsCascadedChannel_le_coherentChannelGain h_d g f θ)

end OptimalPhase

/-! ### 3. Rayleigh Fading Channel Laws and Circular Symmetry -/

section RayleighFading

open TauCeti.Probability

/-- Circularly symmetric proper complex Gaussian law $\mathcal{CN}(0, \beta)$ on $\mathbb{C}$ with
complex variance (pathloss factor) $\beta$, defined as the coordinate evaluation of
`TauCeti.Probability.properComplexGaussianMeasure` on $\mathrm{Fin}\,1 \to \mathbb{C}$
(Section II, `\label{sec:ch_model}`). -/
noncomputable def complexGaussianLaw (β : ℝ) : Measure ℂ :=
  (properComplexGaussianMeasure (0 : Fin 1 → ℂ) ((β : ℂ) • 1)).map fun w ↦ w 0

theorem complexGaussianLaw_def (β : ℝ) :
    complexGaussianLaw β =
      (properComplexGaussianMeasure (0 : Fin 1 → ℂ) ((β : ℂ) • 1)).map fun w ↦ w 0 := by rfl

instance isProbabilityMeasure_complexGaussianLaw (β : ℝ) :
    IsProbabilityMeasure (complexGaussianLaw β) := by
  rw [complexGaussianLaw_def]
  infer_instance

/-- At unit variance $\beta = 1$, `complexGaussianLaw 1` coincides with
`ProbabilityTheory.stdComplexGaussianMeasure` ($\mathcal{CN}(0, 1)$). -/
@[simp, grind =]
theorem complexGaussianLaw_one :
    complexGaussianLaw 1 = stdComplexGaussianMeasure := by
  simp [complexGaussianLaw_def, stdComplexGaussianMeasure_def]

/-- At zero variance $\beta = 0$, `complexGaussianLaw 0` is the point mass at $0 \in \mathbb{C}$. -/
@[simp, grind =]
theorem complexGaussianLaw_zero :
    complexGaussianLaw 0 = Measure.dirac 0 := by
  rw [complexGaussianLaw_def, Complex.ofReal_zero, zero_smul, properComplexGaussianMeasure_zero,
    Measure.map_dirac' (measurable_pi_apply (0 : Fin 1))]
  rfl

/-- Isotropic $N$-dimensional proper complex Gaussian law $\mathcal{CN}(\mathbf{0}, \beta
\mathbf{I}_N)$ on $\mathrm{Fin}\,N \to \mathbb{C}$ with pathloss factor $\beta$
(Section II, `\label{sec:ch_model}`). -/
noncomputable def complexGaussianVecLaw (N : ℕ) (β : ℝ) : Measure (Fin N → ℂ) :=
  properComplexGaussianMeasure (0 : Fin N → ℂ) ((β : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))

theorem complexGaussianVecLaw_def (N : ℕ) (β : ℝ) :
    complexGaussianVecLaw N β =
      properComplexGaussianMeasure (0 : Fin N → ℂ)
        ((β : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by rfl

instance isProbabilityMeasure_complexGaussianVecLaw (N : ℕ) (β : ℝ) :
    IsProbabilityMeasure (complexGaussianVecLaw N β) := by
  rw [complexGaussianVecLaw_def]
  infer_instance

@[simp, grind =]
theorem complexGaussianVecLaw_one (N : ℕ) :
    complexGaussianVecLaw N 1 =
      properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ) := by
  simp [complexGaussianVecLaw_def]

@[simp, grind =]
theorem complexGaussianVecLaw_zero (N : ℕ) :
    complexGaussianVecLaw N 0 = Measure.dirac 0 := by
  simp [complexGaussianVecLaw_def]

/-- For $0 \le \beta$, the covariance matrix $\beta \mathbf{I}_\iota$ over $\mathbb{C}$ is positive
semidefinite. -/
theorem posSemidef_complex_smul_one {ι : Type*} [Finite ι] [DecidableEq ι]
    {β : ℝ} (hβ : 0 ≤ β) :
    (((β : ℂ) • (1 : Matrix ι ι ℂ))).PosSemidef := by
  let _ := Fintype.ofFinite ι
  have h1 : (1 : Matrix ι ι ℂ).PosSemidef := Matrix.PosSemidef.one
  have hβc : (0 : ℂ) ≤ (β : ℂ) := by exact_mod_cast hβ
  exact h1.smul hβc

/-- Scaling representation $h = \sqrt{\beta}\,\tilde{h}$ with $\tilde{h} \sim \mathcal{CN}(0, 1)$
(Section II, line 94): for $0 \le \beta$, `complexGaussianLaw β` is the pushforward of
`stdComplexGaussianMeasure` under multiplication by $\sqrt{\beta}$. -/
theorem complexGaussianLaw_eq_map_sqrt_mul {β : ℝ} (hβ : 0 ≤ β) :
    complexGaussianLaw β =
      stdComplexGaussianMeasure.map fun z ↦ (Real.sqrt β : ℂ) * z := by
  rw [complexGaussianLaw_def, stdComplexGaussianMeasure_def,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef := Matrix.PosSemidef.one
  let L : Matrix (Fin 1) (Fin 1) ℂ := (Real.sqrt β : ℂ) • 1
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin 1 → ℂ) h1 L 0
  have hLcov : L * 1 * Lᴴ = (β : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    simp only [L, Matrix.mul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.one_mul, smul_smul, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  rw [Matrix.mulVec_zero, add_zero, hLcov] at haff
  rw [← haff, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext w
  simp [L, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Scaling representation $\mathbf{g} = \sqrt{\beta}\,\tilde{\mathbf{g}}$ with
$\tilde{\mathbf{g}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$ (Section II, line 94). -/
theorem complexGaussianVecLaw_eq_map_sqrt_smul (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    complexGaussianVecLaw N β =
      (Measure.pi fun _ : Fin N ↦ stdComplexGaussianMeasure).map
        fun z ↦ (Real.sqrt β : ℂ) • z := by
  rw [← properComplexGaussianMeasure_zero_one_eq_pi (Fin N), complexGaussianVecLaw_def]
  have h1 : (1 : Matrix (Fin N) (Fin N) ℂ).PosSemidef := Matrix.PosSemidef.one
  let L : Matrix (Fin N) (Fin N) ℂ := (Real.sqrt β : ℂ) • 1
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin N → ℂ) h1 L 0
  have hLcov : L * 1 * Lᴴ = (β : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    simp only [L, Matrix.mul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.one_mul, smul_smul, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ]
  rw [Matrix.mulVec_zero, add_zero, hLcov] at haff
  rw [← haff]
  congr 1
  funext z
  simp [L, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Each coordinate marginal of `complexGaussianVecLaw N β` has law `complexGaussianLaw β`. -/
@[simp]
theorem map_eval_complexGaussianVecLaw (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (n : Fin N) :
    (complexGaussianVecLaw N β).map (fun z ↦ z n) = complexGaussianLaw β := by
  have hC := posSemidef_complex_smul_one (ι := Fin N) hβ
  have hc := map_comp_properComplexGaussianMeasure (0 : Fin N → ℂ) hC (fun _ : Fin 1 ↦ n)
  have hsub : (((β : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).submatrix
      (fun _ : Fin 1 ↦ n) (fun _ : Fin 1 ↦ n) =
      (β : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext a b
    fin_cases a
    fin_cases b
    simp
  rw [show (0 : Fin N → ℂ) ∘ (fun _ : Fin 1 ↦ n) = 0 from rfl, hsub] at hc
  rw [complexGaussianLaw_def, ← hc, complexGaussianVecLaw_def,
    Measure.map_map (measurable_pi_apply 0) (by fun_prop)]
  rfl

/-- An isotropic $N$-dimensional proper complex Gaussian vector $\mathcal{CN}(\mathbf{0}, \beta
\mathbf{I}_N)$ has independent identically distributed $\mathcal{CN}(0, \beta)$ coordinates:
`complexGaussianVecLaw N β = Measure.pi (fun _ : Fin N ↦ complexGaussianLaw β)`. -/
theorem complexGaussianVecLaw_eq_pi (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    complexGaussianVecLaw N β = Measure.pi fun _ : Fin N ↦ complexGaussianLaw β := by
  let P := Measure.pi fun _ : Fin N ↦ stdComplexGaussianMeasure
  have hind : iIndepFun (fun (i : Fin N) (z : Fin N → ℂ) ↦ z i) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  let scale : ℂ → ℂ := fun w ↦ (Real.sqrt β : ℂ) * w
  have hind_sc : iIndepFun (fun (i : Fin N) (z : Fin N → ℂ) ↦ scale (z i)) P :=
    hind.comp (fun _ ↦ scale) (fun _ ↦ by fun_prop)
  have hlaw_sc (i : Fin N) :
      HasLaw (fun z : Fin N → ℂ ↦ scale (z i)) (complexGaussianLaw β) P := by
    rw [complexGaussianLaw_eq_map_sqrt_mul hβ]
    exact (hasLaw_map (by fun_prop : Measurable scale).aemeasurable).fun_comp
      (measurePreserving_eval (fun _ : Fin N ↦ stdComplexGaussianMeasure) i).hasLaw
  have hpi := (hind_sc.hasLaw_pi hlaw_sc).map_eq
  rw [complexGaussianVecLaw_eq_map_sqrt_smul N hβ, ← hpi]
  rfl

/-- **Circular Symmetry of `complexGaussianLaw`**: multiplication by any unit-norm complex number
$u \in \mathbb{C}$ ($\|u\| = 1$) preserves $\mathcal{CN}(0, \beta)$. -/
@[simp]
theorem complexGaussianLaw_map_unit (β : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    (complexGaussianLaw β).map (fun z ↦ u * z) = complexGaussianLaw β := by
  rw [complexGaussianLaw_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have hrot := properComplexGaussianMeasure_centered_rotation
    ((β : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) hu
  have hcomp : ((fun z : ℂ ↦ u * z) ∘ fun w : Fin 1 → ℂ ↦ w 0) =
      (fun w : Fin 1 → ℂ ↦ w 0) ∘ (fun w ↦ u • w) := by rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hrot]

/-- Right multiplication by $e^{j\theta}$ preserves $\mathcal{CN}(0, \beta)$. -/
@[simp]
theorem complexGaussianLaw_map_exp_mul_I (β : ℝ) (θ : ℝ) :
    (complexGaussianLaw β).map (fun z ↦ z * Complex.exp ((θ : ℂ) * Complex.I)) =
      complexGaussianLaw β := by
  have hcomm : (fun z : ℂ ↦ z * Complex.exp ((θ : ℂ) * Complex.I)) =
      fun z ↦ Complex.exp ((θ : ℂ) * Complex.I) * z := by
    funext z; ring
  rw [hcomm]
  exact complexGaussianLaw_map_unit β (Complex.norm_exp_ofReal_mul_I θ)

/-- **Circular Symmetry of `complexGaussianVecLaw` under IRS Phase Shifts**: applying any diagonal
IRS reflection matrix $\boldsymbol{\Theta} = \mathrm{diag}(e^{j\theta_1}, \dots, e^{j\theta_N})$
preserves $\mathcal{CN}(\mathbf{0}, \beta \mathbf{I}_N)$. -/
@[simp, grind =]
theorem complexGaussianVecLaw_map_irsPhaseMatrix (N : ℕ) (β : ℝ) (θ : Fin N → ℝ) :
    (complexGaussianVecLaw N β).map (fun z ↦ irsPhaseMatrix θ *ᵥ z) =
      complexGaussianVecLaw N β := by
  by_cases hβ : 0 ≤ β
  · have hC := posSemidef_complex_smul_one (ι := Fin N) hβ
    have haff := map_affine_properComplexGaussianMeasure (0 : Fin N → ℂ) hC (irsPhaseMatrix θ) 0
    have hcov : irsPhaseMatrix θ * ((β : ℂ) • 1) * (irsPhaseMatrix θ)ᴴ =
        (β : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, irsPhaseMatrix_mul_conjTranspose]
    simpa [complexGaussianVecLaw_def, hcov] using haff
  · by_cases hN : N = 0
    · subst hN
      have hzero : (fun z : Fin 0 → ℂ ↦ irsPhaseMatrix θ *ᵥ z) = id := by
        funext z; ext i; exact Fin.elim0 i
      rw [hzero, Measure.map_id]
    · have : NeZero N := ⟨hN⟩
      have hnot : ¬ (((β : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).PosSemidef := by
        intro hC
        have hdiag : 0 ≤ (((β : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) 0 0).re :=
          (RCLike.nonneg_iff.mp hC.diag_nonneg).1
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Complex.ofReal_re] at hdiag
        exact hβ hdiag
      rw [complexGaussianVecLaw_def, properComplexGaussianMeasure_of_not_posSemidef _ hnot,
        Measure.map_dirac' (by fun_prop), Matrix.mulVec_zero]

/-- **Circular Symmetry Invariance of Reflected Path Products (Section III, line 121)**:
if $f_n^Y$ and $g_{q,n}$ are independent with $g_{q,n} \sim \mathcal{CN}(0, \beta_{\mathbf{g},q})$,
then for any phase angle $\theta \in \mathbb{R}$,
$f_n^Y g_{q,n} e^{j\theta} \stackrel{d}{=} f_n^Y g_{q,n}$. -/
theorem identDistrib_mul_exp_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f_n g_n : Ω → ℂ} {β_g : ℝ} (hf : AEMeasurable f_n P)
    (hg : HasLaw g_n (complexGaussianLaw β_g) P) (hind : IndepFun f_n g_n P) (θ : ℝ) :
    IdentDistrib (fun ω ↦ f_n ω * g_n ω * Complex.exp ((θ : ℂ) * Complex.I))
      (fun ω ↦ f_n ω * g_n ω) P P := by
  let _ : IsProbabilityMeasure P := hg.isProbabilityMeasure
  let rot : ℂ → ℂ := fun z ↦ z * Complex.exp ((θ : ℂ) * Complex.I)
  have hrot_meas : Measurable rot := by fun_prop
  have hg_rot : HasLaw (fun ω ↦ rot (g_n ω)) (complexGaussianLaw β_g) P :=
    (HasLaw.mk hrot_meas.aemeasurable (complexGaussianLaw_map_exp_mul_I β_g θ)).fun_comp hg
  have hind_rot : IndepFun f_n (fun ω ↦ rot (g_n ω)) P :=
    hind.comp measurable_id hrot_meas
  have hpair : IdentDistrib (fun ω ↦ (f_n ω, rot (g_n ω))) (fun ω ↦ (f_n ω, g_n ω)) P P := by
    refine ⟨hf.prodMk hg_rot.aemeasurable, hf.prodMk hg.aemeasurable, ?_⟩
    rw [(hind_rot.hasLaw_prod ⟨hf, rfl⟩ hg_rot).map_eq,
      (hind.hasLaw_prod ⟨hf, rfl⟩ hg).map_eq]
  have hcomp := hpair.comp (by fun_prop : Measurable fun p : ℂ × ℂ ↦ p.1 * p.2)
  simpa only [Function.comp_def, rot, mul_assoc] using hcomp

/-- **Circular Symmetry Invariance of the Out-of-Band Effective Channel**
(`\label{eq:basic_jio_rate}`):
if $(h_{d,q}, \mathbf{f}^Y)$ is independent of $\mathbf{g}_q \sim \mathcal{CN}(\mathbf{0},
\beta_{\mathbf{g},q}\mathbf{I}_N)$, then for any phase configuration $\theta : \mathrm{Fin}\,N \to
\mathbb{R}$, the effective channel $h_{d,q} + \mathbf{g}_q^T \boldsymbol{\Theta} \mathbf{f}^Y$ has
the same distribution as the zero-phase channel $\sum_{n=1}^N f_n^Y g_{q,n} + h_{d,q}$. -/
theorem identDistrib_irsCascadedChannel_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {h_d : Ω → ℂ} {f g : Ω → Fin N → ℂ} {β_g : ℝ}
    (hhf : AEMeasurable (fun ω ↦ (h_d ω, f ω)) P)
    (hg : HasLaw g (complexGaussianVecLaw N β_g) P)
    (hind : IndepFun (fun ω ↦ (h_d ω, f ω)) g P) (θ : Fin N → ℝ) :
    IdentDistrib (fun ω ↦ irsCascadedChannel (h_d ω) (g ω) (f ω) θ)
      (fun ω ↦ (∑ n : Fin N, f ω n * g ω n) + h_d ω) P P := by
  let _ : IsProbabilityMeasure P := hg.isProbabilityMeasure
  let rot : (Fin N → ℂ) → (Fin N → ℂ) := fun z ↦ irsPhaseMatrix θ *ᵥ z
  have hrot_meas : Measurable rot := by fun_prop
  have hg_rot : HasLaw (fun ω ↦ rot (g ω)) (complexGaussianVecLaw N β_g) P :=
    (HasLaw.mk hrot_meas.aemeasurable
      (complexGaussianVecLaw_map_irsPhaseMatrix N β_g θ)).fun_comp hg
  have hind_rot : IndepFun (fun ω ↦ (h_d ω, f ω)) (fun ω ↦ rot (g ω)) P :=
    hind.comp measurable_id hrot_meas
  have hpair : IdentDistrib (fun ω ↦ ((h_d ω, f ω), rot (g ω)))
      (fun ω ↦ ((h_d ω, f ω), g ω)) P P := by
    refine ⟨hhf.prodMk hg_rot.aemeasurable, hhf.prodMk hg.aemeasurable, ?_⟩
    rw [(hind_rot.hasLaw_prod ⟨hhf, rfl⟩ hg_rot).map_eq,
      (hind.hasLaw_prod ⟨hhf, rfl⟩ hg).map_eq]
  let combine : (ℂ × (Fin N → ℂ)) × (Fin N → ℂ) → ℂ :=
    fun p ↦ (∑ n : Fin N, p.1.2 n * p.2 n) + p.1.1
  have hmeas : Measurable combine := by fun_prop
  have hcomp := hpair.comp hmeas
  have hleft : (combine ∘ fun ω ↦ ((h_d ω, f ω), rot (g ω))) =
      fun ω ↦ irsCascadedChannel (h_d ω) (g ω) (f ω) θ := by
    funext ω
    simp only [Function.comp_apply, combine, rot, irsCascadedChannel_eq_sum, irsPhaseMatrix_def,
      Matrix.mulVec_diagonal]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [← hleft]
  exact hcomp

/-- Measurability of the optimal IRS phase configuration map
$(h_d, \mathbf{f}, \mathbf{g}) \mapsto \theta^*(h_d, \mathbf{f}, \mathbf{g})$. -/
@[fun_prop]
theorem measurable_optimalPhaseConfig {N : ℕ} :
    Measurable fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
      optimalPhaseConfig q.1 q.2.1 q.2.2 := by
  refine measurable_pi_iff.2 fun n ↦ ?_
  simp only [optimalPhaseConfig_apply]
  exact (Complex.measurable_arg.comp measurable_fst).sub
    ((Complex.measurable_arg.comp ((measurable_pi_apply n).comp
        (measurable_fst.comp measurable_snd))).add
      (Complex.measurable_arg.comp ((measurable_pi_apply n).comp
        (measurable_snd.comp measurable_snd))))

/-- **Circular Symmetry Invariance under an Independent Random IRS Phase Configuration**
(Section III, lines 106 and 121, `\label{eq:basic_jio_rate}`):
if a random phase configuration $\theta : \Omega \to \mathrm{Fin}\,N \to \mathbb{R}$ together with
$(h_{d,q}, \mathbf{f}^Y)$ is independent of $\mathbf{g}_q \sim \mathcal{CN}(\mathbf{0},
\beta_{\mathbf{g},q}\mathbf{I}_N)$, then the effective channel
$h_{d,q} + \mathbf{g}_q^T \boldsymbol{\Theta}(\omega) \mathbf{f}^Y$ has the same distribution as
the zero-phase channel $\sum_{n=1}^N f_n^Y g_{q,n} + h_{d,q}$. -/
theorem identDistrib_irsCascadedChannel_of_indepFun_randomPhase {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {θ : Ω → Fin N → ℝ} {h_d : Ω → ℂ} {f g : Ω → Fin N → ℂ} {β_g : ℝ}
    (hθhf : AEMeasurable (fun ω ↦ (θ ω, (h_d ω, f ω))) P)
    (hg : HasLaw g (complexGaussianVecLaw N β_g) P)
    (hind : IndepFun (fun ω ↦ (θ ω, (h_d ω, f ω))) g P) :
    IdentDistrib (fun ω ↦ irsCascadedChannel (h_d ω) (g ω) (f ω) (θ ω))
      (fun ω ↦ (∑ n : Fin N, f ω n * g ω n) + h_d ω) P P := by
  let _ : IsProbabilityMeasure P := hg.isProbabilityMeasure
  let X : Ω → (Fin N → ℝ) × (ℂ × (Fin N → ℂ)) := fun ω ↦ (θ ω, (h_d ω, f ω))
  let μX : Measure ((Fin N → ℝ) × (ℂ × (Fin N → ℂ))) := P.map X
  let μg : Measure (Fin N → ℂ) := complexGaussianVecLaw N β_g
  have : IsProbabilityMeasure μX :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hθhf MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hjoint : HasLaw (fun ω ↦ (X ω, g ω)) (μX.prod μg) P :=
    hind.hasLaw_prod ⟨hθhf, rfl⟩ hg
  let φ₁ : ((Fin N → ℝ) × (ℂ × (Fin N → ℂ))) × (Fin N → ℂ) → ℂ :=
    fun p ↦ irsCascadedChannel p.1.2.1 p.2 p.1.2.2 p.1.1
  let φ₂ : ((Fin N → ℝ) × (ℂ × (Fin N → ℂ))) × (Fin N → ℂ) → ℂ :=
    fun p ↦ (∑ n : Fin N, p.1.2.2 n * p.2 n) + p.1.2.1
  have hφ₁ : Measurable φ₁ := by
    simp only [φ₁, irsCascadedChannel_eq_sum]
    fun_prop
  have hφ₂ : Measurable φ₂ := by
    simp only [φ₂]
    fun_prop
  refine ⟨hφ₁.comp_aemeasurable hjoint.aemeasurable, hφ₂.comp_aemeasurable hjoint.aemeasurable, ?_⟩
  change P.map (φ₁ ∘ fun ω ↦ (X ω, g ω)) = P.map (φ₂ ∘ fun ω ↦ (X ω, g ω))
  rw [← AEMeasurable.map_map_of_aemeasurable hφ₁.aemeasurable hjoint.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable hφ₂.aemeasurable hjoint.aemeasurable,
    hjoint.map_eq]
  ext s hs
  rw [Measure.map_apply hφ₁ hs, Measure.map_apply hφ₂ hs,
    Measure.prod_apply (hφ₁ hs), Measure.prod_apply (hφ₂ hs)]
  refine lintegral_congr fun x ↦ ?_
  let rot : (Fin N → ℂ) → (Fin N → ℂ) := fun z ↦ irsPhaseMatrix x.1 *ᵥ z
  have hrot_meas : Measurable rot := by fun_prop
  have hrot_eq : μg.map rot = μg := complexGaussianVecLaw_map_irsPhaseMatrix N β_g x.1
  have hpre : Prod.mk x ⁻¹' (φ₁ ⁻¹' s) = rot ⁻¹' (Prod.mk x ⁻¹' (φ₂ ⁻¹' s)) := by
    ext z
    simp only [Set.mem_preimage, φ₁, φ₂, rot, irsCascadedChannel_eq_sum, irsPhaseMatrix_def,
      Matrix.mulVec_diagonal]
    have hsum' : x.2.1 + ∑ n : Fin N, z n * (Complex.exp ((x.1 n : ℂ) * Complex.I) * x.2.2 n) =
        (∑ n : Fin N, x.2.2 n * (Complex.exp ((x.1 n : ℂ) * Complex.I) * z n)) + x.2.1 := by
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hsum']
  rw [hpre, ← Measure.map_apply hrot_meas ((hφ₂ hs).preimage measurable_prodMk_left), hrot_eq]

end RayleighFading

/-! ### 4. Single-User and Round-Robin Ergodic Sum Spectral Efficiencies -/

section ErgodicRates

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- Ergodic spectral efficiency $\langle R_k^{(X)} \rangle$ of scheduled UE-$k$ served by Operator X
when the $N$-element IRS is configured with the optimal phase angles for UE-$k$
(`\label{eq:basic_airtel_rate}`):
$$\langle R_k^{(X)} \rangle = \mathbb{E}\left[\log_2\left(1 + \left|\sum_{n=1}^N |f_n^X g_{k,n}| +
|h_{d,k}|\right|^2 \frac{P}{\sigma^2}\right)\right].$$ -/
noncomputable def ergodicSEInBand (P : Measure Ω) (P_tx σ_sq : ℝ)
    (h_d : Ω → ℂ) (f g : Ω → Fin N → ℂ) : ℝ :=
  ∫ ω, Real.logb 2
    (1 + ((∑ n : Fin N, ‖f ω n * g ω n‖) + ‖h_d ω‖) ^ 2 * (P_tx / σ_sq)) ∂P

theorem ergodicSEInBand_def (P : Measure Ω) (P_tx σ_sq : ℝ)
    (h_d : Ω → ℂ) (f g : Ω → Fin N → ℂ) :
    ergodicSEInBand P P_tx σ_sq h_d f g =
      ∫ ω, Real.logb 2
        (1 + ((∑ n : Fin N, ‖f ω n * g ω n‖) + ‖h_d ω‖) ^ 2 * (P_tx / σ_sq)) ∂P := by rfl

@[simp, grind =]
theorem ergodicSEInBand_eq_integral_beamformingRate (P : Measure Ω) (P_tx σ_sq : ℝ)
    (h_d : Ω → ℂ) (f g : Ω → Fin N → ℂ) :
    ergodicSEInBand P P_tx σ_sq h_d f g =
      ∫ ω, beamformingRate P_tx σ_sq (h_d ω) (f ω) (g ω) ∂P := by rfl

/-- Ergodic spectral efficiency $\langle R_q^{(Y)} \rangle$ of scheduled UE-$q$ served by
out-of-band Operator Y (`\label{eq:basic_jio_rate}`):
$$\langle R_q^{(Y)} \rangle = \mathbb{E}\left[\log_2\left(1 + \left|\sum_{n=1}^N f_n^Y g_{q,n} +
h_{d,q}\right|^2 \frac{P}{\sigma^2}\right)\right].$$ -/
noncomputable def ergodicSEOutOfBand (P : Measure Ω) (P_tx σ_sq : ℝ)
    (h_d : Ω → ℂ) (f g : Ω → Fin N → ℂ) : ℝ :=
  ∫ ω, Real.logb 2
    (1 + ‖(∑ n : Fin N, f ω n * g ω n) + h_d ω‖ ^ 2 * (P_tx / σ_sq)) ∂P

theorem ergodicSEOutOfBand_def (P : Measure Ω) (P_tx σ_sq : ℝ)
    (h_d : Ω → ℂ) (f g : Ω → Fin N → ℂ) :
    ergodicSEOutOfBand P P_tx σ_sq h_d f g =
      ∫ ω, Real.logb 2
        (1 + ‖(∑ n : Fin N, f ω n * g ω n) + h_d ω‖ ^ 2 * (P_tx / σ_sq)) ∂P := by rfl

@[simp, grind =]
theorem ergodicSEOutOfBand_eq_integral_unconfiguredChannelGain (P : Measure Ω) (P_tx σ_sq : ℝ)
    (h_d : Ω → ℂ) (f g : Ω → Fin N → ℂ) :
    ergodicSEOutOfBand P P_tx σ_sq h_d f g =
      ∫ ω, spectralEfficiency P_tx σ_sq (unconfiguredChannelGain (h_d ω) (f ω) (g ω)) ∂P := by rfl

/-- By circular symmetry (`identDistrib_irsCascadedChannel_of_indepFun`), the out-of-band ergodic
spectral efficiency of UE-$q$ under any deterministic IRS phase configuration
$\theta : \mathrm{Fin}\,N \to \mathbb{R}$ equals `ergodicSEOutOfBand` (`\label{eq:basic_jio_rate}`).
-/
theorem ergodicSEOutOfBand_eq_with_phase {P : Measure Ω} (P_tx σ_sq : ℝ)
    {h_d : Ω → ℂ} {f g : Ω → Fin N → ℂ} {β_g : ℝ}
    (hhf : AEMeasurable (fun ω ↦ (h_d ω, f ω)) P)
    (hg : HasLaw g (complexGaussianVecLaw N β_g) P)
    (hind : IndepFun (fun ω ↦ (h_d ω, f ω)) g P) (θ : Fin N → ℝ) :
    (∫ ω, spectralEfficiency P_tx σ_sq
        (‖irsCascadedChannel (h_d ω) (g ω) (f ω) θ‖ ^ 2) ∂P) =
      ergodicSEOutOfBand P P_tx σ_sq h_d f g := by
  have hid := identDistrib_irsCascadedChannel_of_indepFun hhf hg hind θ
  have hrate := hid.comp (by fun_prop : Measurable fun z : ℂ ↦
    spectralEfficiency P_tx σ_sq (‖z‖ ^ 2))
  simpa only [Function.comp_def, ergodicSEOutOfBand_def, spectralEfficiency_def] using
    hrate.integral_eq

/-- By circular symmetry (`identDistrib_irsCascadedChannel_of_indepFun_randomPhase`), the
out-of-band ergodic spectral efficiency of UE-$q$ under any independent random IRS phase
configuration $\theta : \Omega \to \mathrm{Fin}\,N \to \mathbb{R}$ equals `ergodicSEOutOfBand`
(Section III, lines 106 and 121, `\label{eq:basic_jio_rate}`). -/
theorem ergodicSEOutOfBand_eq_with_randomPhase {P : Measure Ω} (P_tx σ_sq : ℝ)
    {θ : Ω → Fin N → ℝ} {h_d : Ω → ℂ} {f g : Ω → Fin N → ℂ} {β_g : ℝ}
    (hθhf : AEMeasurable (fun ω ↦ (θ ω, (h_d ω, f ω))) P)
    (hg : HasLaw g (complexGaussianVecLaw N β_g) P)
    (hind : IndepFun (fun ω ↦ (θ ω, (h_d ω, f ω))) g P) :
    (∫ ω, spectralEfficiency P_tx σ_sq
        (‖irsCascadedChannel (h_d ω) (g ω) (f ω) (θ ω)‖ ^ 2) ∂P) =
      ergodicSEOutOfBand P P_tx σ_sq h_d f g := by
  have hid := identDistrib_irsCascadedChannel_of_indepFun_randomPhase hθhf hg hind
  have hrate := hid.comp (by fun_prop : Measurable fun z : ℂ ↦
    spectralEfficiency P_tx σ_sq (‖z‖ ^ 2))
  simpa only [Function.comp_def, ergodicSEOutOfBand_def, spectralEfficiency_def] using
    hrate.integral_eq

/-- Specialization to Operator X's rate-optimal phase configuration
$\theta^*_{k}(\omega) = \mathrm{optimalPhaseConfig}(h_{d,k}(\omega), \mathbf{f}^X(\omega),
\mathbf{g}_k(\omega))$ (Section III, lines 106 and 121, `\label{eq:basic_jio_rate}`):
when Operator X's channels together with $(h_{d,q}, \mathbf{f}^Y)$ are independent of
$\mathbf{g}_q \sim \mathcal{CN}(\mathbf{0}, \beta_{\mathbf{g},q}\mathbf{I}_N)$, the ergodic SE
of OOB UE-$q$ under Operator X's optimal IRS phase configuration equals `ergodicSEOutOfBand`. -/
theorem ergodicSEOutOfBand_eq_with_optimalPhaseConfig {P : Measure Ω} (P_tx σ_sq : ℝ)
    {h_dX : Ω → ℂ} {fX gX : Ω → Fin N → ℂ}
    {h_dY : Ω → ℂ} {fY gY : Ω → Fin N → ℂ} {β_gY : ℝ}
    (hXY : AEMeasurable (fun ω ↦ ((h_dX ω, (fX ω, gX ω)), (h_dY ω, fY ω))) P)
    (hgY : HasLaw gY (complexGaussianVecLaw N β_gY) P)
    (hind : IndepFun (fun ω ↦ ((h_dX ω, (fX ω, gX ω)), (h_dY ω, fY ω))) gY P) :
    (∫ ω, spectralEfficiency P_tx σ_sq
        (‖irsCascadedChannel (h_dY ω) (gY ω) (fY ω)
          (optimalPhaseConfig (h_dX ω) (fX ω) (gX ω))‖ ^ 2) ∂P) =
      ergodicSEOutOfBand P P_tx σ_sq h_dY fY gY := by
  let ψ : (ℂ × ((Fin N → ℂ) × (Fin N → ℂ))) × (ℂ × (Fin N → ℂ)) →
      (Fin N → ℝ) × (ℂ × (Fin N → ℂ)) :=
    fun p ↦ (optimalPhaseConfig p.1.1 p.1.2.1 p.1.2.2, p.2)
  have hψ : Measurable ψ :=
    (measurable_optimalPhaseConfig.comp measurable_fst).prodMk measurable_snd
  exact ergodicSEOutOfBand_eq_with_randomPhase P_tx σ_sq (hψ.comp_aemeasurable hXY) hgY
    (hind.comp hψ measurable_id)

/-- Round-robin ergodic sum spectral efficiency $\bar{R}^{(X)} = \frac{1}{K} \sum_{k=1}^K
\langle R_k^{(X)} \rangle$ of in-band Operator X serving $K$ UEs
(`\label{eq:sum-rate-template}`). -/
noncomputable def ergodicSumSEInBand {K : ℕ} (P : Measure Ω) (P_tx σ_sq : ℝ)
    (h_d : Fin K → Ω → ℂ) (f : Ω → Fin N → ℂ) (g : Fin K → Ω → Fin N → ℂ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, ergodicSEInBand P P_tx σ_sq (h_d k) f (g k)

theorem ergodicSumSEInBand_def {K : ℕ} (P : Measure Ω) (P_tx σ_sq : ℝ)
    (h_d : Fin K → Ω → ℂ) (f : Ω → Fin N → ℂ) (g : Fin K → Ω → Fin N → ℂ) :
    ergodicSumSEInBand P P_tx σ_sq h_d f g =
      (1 / (K : ℝ)) * ∑ k : Fin K, ergodicSEInBand P P_tx σ_sq (h_d k) f (g k) := by rfl

/-- Round-robin ergodic sum spectral efficiency $\bar{R}^{(Y)} = \frac{1}{Q} \sum_{q=1}^Q
\langle R_q^{(Y)} \rangle$ of out-of-band Operator Y serving $Q$ UEs
(`\label{eq:sum-rate-template}`). -/
noncomputable def ergodicSumSEOutOfBand {Q : ℕ} (P : Measure Ω) (P_tx σ_sq : ℝ)
    (h_d : Fin Q → Ω → ℂ) (f : Ω → Fin N → ℂ) (g : Fin Q → Ω → Fin N → ℂ) : ℝ :=
  (1 / (Q : ℝ)) * ∑ q : Fin Q, ergodicSEOutOfBand P P_tx σ_sq (h_d q) f (g q)

theorem ergodicSumSEOutOfBand_def {Q : ℕ} (P : Measure Ω) (P_tx σ_sq : ℝ)
    (h_d : Fin Q → Ω → ℂ) (f : Ω → Fin N → ℂ) (g : Fin Q → Ω → Fin N → ℂ) :
    ergodicSumSEOutOfBand P P_tx σ_sq h_d f g =
      (1 / (Q : ℝ)) * ∑ q : Fin Q, ergodicSEOutOfBand P P_tx σ_sq (h_d q) f (g q) := by rfl

end ErgodicRates

end Papers.arxiv_2302_12616
