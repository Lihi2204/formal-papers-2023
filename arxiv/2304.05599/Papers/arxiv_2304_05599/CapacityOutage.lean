module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi Kara, Hakan Kaya, Halim
   Yanikomeroglu, Chan-Tong Lam, Ben K. Ng, "Bit-Interleaved Multiple Access: Improved Fairness,
   Reliability, and Latency for Massive IoT Networks", arXiv:2304.05599 (v1),
   https://arxiv.org/abs/2304.05599v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_05599/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Papers.arxiv_2304_05599.Defs

import PaperLib.Probability.Distributions.ComplexGaussianFading
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Ergodic Capacity, Outage Probability, and Order-Statistic Laws

Information-theoretic performance analysis of Bit-Interleaved Multiple Access (BIMA) and the
conventional NOMA benchmark over flat-fading Rayleigh channels under both Instantaneous Channel
Ordering (ICO) and Statistical Channel Ordering (SCO).

## Main declarations

- `Papers.arxiv_2304_05599.map_normSq_complexGaussianMeasure`,
  `Papers.arxiv_2304_05599.integral_normSq_complexGaussianMeasure`: exponential power-gain law
  and second moment of circularly symmetric complex Gaussian fading coefficients.
- `Papers.arxiv_2304_05599.klDiv_complexGaussianMeasure`,
  `Papers.arxiv_2304_05599.channelMutualInfo_complexAWGNKernel_le`,
  `Papers.arxiv_2304_05599.channelMutualInfo_complexAWGNKernel_complexGaussianMeasure`,
  `Papers.arxiv_2304_05599.bimaAchievableRate_eq_share_mul_capacity`,
  `Papers.arxiv_2304_05599.sum_bimaBitShare_eq_one`: complex AWGN Shannon capacity converse and
  achievability, per-device BIMA achievable rate, and bit-allocation share normalization.
- `Papers.arxiv_2304_05599.icoGainPDF`, `Papers.arxiv_2304_05599.icoGainPDF_eq_orderStat_exp`,
  `Papers.arxiv_2304_05599.icoGainPDF_of_nonneg`, `Papers.arxiv_2304_05599.icoGainPDF_eq_sum`,
  `Papers.arxiv_2304_05599.icoGainMeasure_eq_withDensity`: Lebesgue density and binomial
  expansion of the $(i + 1)$-th largest exponential order statistic under ICO.
- `Papers.arxiv_2304_05599.integral_logb_one_add_mul_exp_Ioi`,
  `Papers.arxiv_2304_05599.cauchyExpIntegral_neg_eq_neg_integral_Ioi`,
  `Papers.arxiv_2304_05599.bimaErgodicCapacity_ico_eq`,
  `Papers.arxiv_2304_05599.bimaErgodicCapacity_sco_eq`,
  `Papers.arxiv_2304_05599.sum_bimaErgodicCapacity_ico_eq`,
  `Papers.arxiv_2304_05599.sum_bimaErgodicCapacity_sco_eq`: exponential-logarithmic integral
  identity and closed-form BIMA per-device and sum ergodic capacities under ICO and SCO.
- `Papers.arxiv_2304_05599.bimaOutageProb_eq_cdf`,
  `Papers.arxiv_2304_05599.cdf_icoGainMeasure_eq`,
  `Papers.arxiv_2304_05599.bimaOutageProb_ico_eq`,
  `Papers.arxiv_2304_05599.bimaOutageProb_sco_eq`: CDF threshold reduction and closed-form BIMA
  outage probabilities under ICO and SCO.
- `Papers.arxiv_2304_05599.convOutageProb_eq_sinr_lt`,
  `Papers.arxiv_2304_05599.convOutageProb_eq`,
  `Papers.arxiv_2304_05599.convOutageProb_eq34_counterexample`: conventional NOMA SINR
  outage event, piecewise repaired outage probability formula, and concrete Table I counterexample.

## Source correspondence

- `main.tex` (`arXiv:2304.05599v1`), Section II (`complexAWGNKernel`,
  Rayleigh flat-fading power gain), Section III-A Theorem 2 and Eqs. (14)–(19) (BIMA achievable
  rate, ICO PDF, ICO/SCO ergodic capacity, ergodic sum rate), Section III-B Eqs. (20)–(23) (BIMA
  outage threshold and ICO/SCO outage probability), Section III-D Eqs. (31)–(34) (conventional NOMA
  outage probability), Appendix B Eqs. (B.1)–(B.3) (proof of Eq. (16)), and Appendix C Eqs.
  (C.1)–(C.3) (proof of Eq. (22)).

## Formalization notes

- Inline prose after Eq. (17) (`main.tex:709`) omits a leading minus sign in the Cauchy
  principal-value exponential integral representation on negative arguments; see
  `cauchyExpIntegral_neg_eq_neg_integral_Ioi`.
- Eq. (34) (`main.tex:830`) prints a spurious $\gamma_i$ factor inside the CDF argument and omits
  the unit-probability branch when $\alpha_i \le \eta_i (\sum_{j > i} \alpha_j \delta_j +
  \sum_{p < i} \alpha_p)$; repaired in `convOutageProb_eq` and witnessed on the Table I $L = 3$,
  $M_i = 16$ power allocation in `convOutageProb_eq34_counterexample`.
-/

public section

namespace Papers.arxiv_2304_05599

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

/-! ### Rayleigh Power-Gain Law and Complex AWGN Shannon Capacity -/

/-- Pushing a zero-mean circularly symmetric complex Gaussian distribution
$\mathcal{CN}(0,\sigma^2)$ with $\sigma^2 \ne 0$ forward along $z \mapsto \|z\|^2$ yields the
exponential distribution $\mathrm{Exp}(1/\sigma^2)$. -/
theorem map_normSq_complexGaussianMeasure {σSq : ℝ≥0} (hσ : σSq ≠ 0) :
    (complexGaussianMeasure 0 σSq).map (fun z : ℂ ↦ ‖z‖ ^ 2) =
      expMeasure (1 / (σSq : ℝ)) := by
  have hσ_pos : (0 : ℝ) < σSq := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ)
  rw [InformationTheory.map_norm_sq_complexGaussian1D hσ_pos, one_div (σSq : ℝ)]

/-- Squared norm $z \mapsto \|z\|^2$ is integrable under any zero-mean circular complex Gaussian
distribution $\mathcal{CN}(0, \sigma^2)$. -/
theorem integrable_normSq_complexGaussianMeasure (σSq : ℝ≥0) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (complexGaussianMeasure 0 σSq) :=
  InformationTheory.integrable_norm_sq_complexGaussian1D 0 (σSq : ℝ)

/-- Second moment $\int \|z\|^2 \, d\mathcal{CN}(0, \sigma^2)(z) = \sigma^2$. -/
theorem integral_normSq_complexGaussianMeasure (σSq : ℝ≥0) :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂complexGaussianMeasure 0 σSq = (σSq : ℝ) :=
  InformationTheory.integral_norm_sq_complexGaussian1D (NNReal.coe_nonneg σSq)

/-- Transition distribution of the complex flat-fading AWGN channel kernel at input
$x \in \mathbb{C}$: $\kappa(x) = \mathcal{CN}(\sqrt{P} x h, N_0)$. -/
theorem complexAWGNKernel_apply (P : ℝ) (h : ℂ) (N₀ : ℝ≥0) (x : ℂ) :
    complexAWGNKernel P h N₀ x = complexGaussianMeasure ((Real.sqrt P : ℂ) * x * h) N₀ := by
  rw [InformationTheory.complexAWGNKernel_apply, mul_right_comm]

/-- Under a unit-power circular Gaussian input $\mathcal{CN}(0, 1)$ and $P \ge 0$, the output law of
the complex flat-fading AWGN channel is $\mathcal{CN}(0, P\|h\|^2 + N_0)$. -/
theorem complexAWGNKernel_comp_complexGaussianMeasure {P : ℝ} (hP : 0 ≤ P) (h : ℂ) (N₀ : ℝ≥0) :
    complexAWGNKernel P h N₀ ∘ₘ complexGaussianMeasure 0 1 =
      complexGaussianMeasure 0 (Real.toNNReal (P * ‖h‖ ^ 2) + N₀) := by
  change InformationTheory.complexAWGNKernel ((Real.sqrt P : ℂ) * h) (N₀ : ℝ) ∘ₘ
      InformationTheory.complexGaussian1D 0 1 =
    InformationTheory.complexGaussian1D 0 ((Real.toNNReal (P * ‖h‖ ^ 2) + N₀ : ℝ≥0) : ℝ)
  rw [InformationTheory.comp_complexAWGNKernel_complexGaussian1D_zero
    ((Real.sqrt P : ℂ) * h) zero_le_one (NNReal.coe_nonneg N₀)]
  congr 1
  rw [NNReal.coe_add, Real.coe_toNNReal _ (mul_nonneg hP (sq_nonneg _)), one_mul, norm_mul,
    mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg P), Real.sq_sqrt hP]

/-- Closed-form Kullback-Leibler divergence between two nondegenerate circularly symmetric complex
Gaussian distributions $\mathcal{CN}(m_1, v_1)$ and $\mathcal{CN}(m_2, v_2)$. -/
theorem klDiv_complexGaussianMeasure (m₁ m₂ : ℂ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    klDiv (complexGaussianMeasure m₁ v₁) (complexGaussianMeasure m₂ v₂) =
      ENNReal.ofReal (Real.log ((v₂ : ℝ) / v₁) + ((v₁ : ℝ) + ‖m₁ - m₂‖ ^ 2) / v₂ - 1) :=
  InformationTheory.klDiv_complexGaussian1D m₁ m₂
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁))
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂))

/-- Converse bound for the complex flat-fading AWGN channel: every input probability distribution
$\mu$ on $\mathbb{C}$ satisfying $\int \|x\|^2 \, d\mu(x) \le 1$ has mutual information at most
$\log_2(1 + (P / N_0)\|h\|^2)$ bits per channel use. -/
theorem channelMutualInfo_complexAWGNKernel_le {P : ℝ} (hP : 0 ≤ P) (h : ℂ) {N₀ : ℝ≥0}
    (hN₀ : N₀ ≠ 0) {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℂ ↦ ‖x‖ ^ 2) μ) (hpow : ∫ x : ℂ, ‖x‖ ^ 2 ∂μ ≤ 1) :
    (channelMutualInfo μ (complexAWGNKernel P h N₀)).toReal / Real.log 2 ≤
      Real.logb 2 (1 + (P / (N₀ : ℝ)) * ‖h‖ ^ 2) := by
  have hN₀_pos : (0 : ℝ) < N₀ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hN₀)
  have hle := InformationTheory.toReal_channelMutualInfo_complexAWGNKernel_div_log_two_le
    μ hint ((Real.sqrt P : ℂ) * h) zero_le_one hN₀_pos hpow
  rw [InformationTheory.complexAWGNCapacityBits_def, one_mul, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg P), Real.sq_sqrt hP, mul_div_right_comm] at hle
  exact hle

/-- Achievability for the complex flat-fading AWGN channel: the unit-power circular Gaussian input
$\mathcal{CN}(0, 1)$ satisfies the unit average power constraint with equality and achieves mutual
information $\log_2(1 + (P / N_0)\|h\|^2)$ bits per channel use. -/
theorem channelMutualInfo_complexAWGNKernel_complexGaussianMeasure {P : ℝ} (hP : 0 ≤ P) (h : ℂ)
    {N₀ : ℝ≥0} (hN₀ : N₀ ≠ 0) :
    (∫ x : ℂ, ‖x‖ ^ 2 ∂complexGaussianMeasure 0 1 = 1) ∧
      (channelMutualInfo (complexGaussianMeasure 0 1) (complexAWGNKernel P h N₀)).toReal /
          Real.log 2 =
        Real.logb 2 (1 + (P / (N₀ : ℝ)) * ‖h‖ ^ 2) := by
  refine ⟨integral_normSq_complexGaussianMeasure 1, ?_⟩
  have hN₀_pos : (0 : ℝ) < N₀ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hN₀)
  have heq :=
    InformationTheory.toReal_channelMutualInfo_complexGaussian1D_complexAWGNKernel_div_log_two
      ((Real.sqrt P : ℂ) * h) zero_le_one hN₀_pos
  rw [InformationTheory.complexAWGNCapacityBits_def, one_mul, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg P), Real.sq_sqrt hP, mul_div_right_comm] at heq
  exact heq

/-- Multiplying device $i$'s bit-allocation share $\frac{\log_2 M_i}{\log_2 M_{bw}}$ by the
circular Gaussian Shannon capacity of the flat-fading complex AWGN channel yields the BIMA
instantaneous achievable rate `bimaAchievableRate`. -/
theorem bimaAchievableRate_eq_share_mul_capacity {L : ℕ} (M : Fin L → ℕ)
    (hM : ∀ j : Fin L, 2 ≤ M j) {P : ℝ} (hP : 0 ≤ P)
    (h : ℂ) {N₀ : ℝ≥0} (hN₀ : N₀ ≠ 0) (i : Fin L) :
    0 < Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ) ∧
      (Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ)) *
          ((channelMutualInfo (complexGaussianMeasure 0 1) (complexAWGNKernel P h N₀)).toReal /
            Real.log 2) =
        bimaAchievableRate M (bimaSNR (P / (N₀ : ℝ)) (‖h‖ ^ 2)) i := by
  have hMbw : 2 ≤ bimaModulationOrder M := by
    rw [bimaModulationOrder_apply, ← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i)]
    exact (hM i).trans (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun j _ ↦ by
      have := hM j; omega))
  have hshare : 0 < Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ) :=
    div_pos (Real.logb_pos one_lt_two (by exact_mod_cast (by have := hM i; omega : 1 < M i)))
      (Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < bimaModulationOrder M)))
  refine ⟨hshare, ?_⟩
  rw [(channelMutualInfo_complexAWGNKernel_complexGaussianMeasure hP h hN₀).2, bimaSNR_apply]
  rfl

/-- When $L \ge 1$ and every device uses modulation order $M_i \ge 2$, the per-device BIMA
bit-allocation shares $\frac{\log_2 M_i}{\log_2 M_{bw}}$ sum to $1$, and the per-device
instantaneous rates at common SNR sum to $\log_2(1 + \mathrm{snr})$. -/
theorem sum_bimaBitShare_eq_one {L : ℕ} (hL : 0 < L) {M : Fin L → ℕ}
    (hM : ∀ i : Fin L, 2 ≤ M i) (snr : ℝ) :
    (∑ i : Fin L, Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ) = 1) ∧
      (∑ i : Fin L, bimaAchievableRate M snr i = Real.logb 2 (1 + snr)) := by
  have hM_pos : ∀ i : Fin L, 0 < (M i : ℝ) := fun i ↦ by
    have := hM i; exact_mod_cast (by omega : 0 < M i)
  have hlog_prod : Real.logb 2 (bimaModulationOrder M : ℝ) =
      ∑ i : Fin L, Real.logb 2 (M i : ℝ) := by
    rw [bimaModulationOrder_apply, Nat.cast_prod, Real.logb,
      Real.log_prod (fun i _ ↦ (hM_pos i).ne'), Finset.sum_div]
    rfl
  let i₀ : Fin L := ⟨0, hL⟩
  have hi₀_pos : 0 < Real.logb 2 (M i₀ : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by have := hM i₀; omega : 1 < M i₀))
  have hsum_pos : 0 < ∑ i : Fin L, Real.logb 2 (M i : ℝ) :=
    Finset.sum_pos' (fun i _ ↦ Real.logb_nonneg one_lt_two
      (by exact_mod_cast (by have := hM i; omega : 1 ≤ M i))) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
  have hshare :
      ∑ i : Fin L, Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ) = 1 := by
    rw [← Finset.sum_div, hlog_prod, div_self hsum_pos.ne']
  refine ⟨hshare, ?_⟩
  have hbima : ∀ i : Fin L, bimaAchievableRate M snr i =
      (Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ)) *
        Real.logb 2 (1 + snr) := fun _ ↦ rfl
  simp_rw [hbima, ← Finset.sum_mul, hshare, one_mul]

/-! ### ICO Order-Statistic Density and Ergodic Capacity Closed Forms -/

/-- Probability density function of the $(i + 1)$-th largest power gain $\gamma_i = \|h_i\|^2$
among $L$ independent identically distributed $\mathrm{Exp}(1/\sigma^2)$ channels under
Instantaneous Channel Ordering (ICO), supported on $[0, \infty)$. -/
noncomputable def icoGainPDF (L : ℕ) (σSq : ℝ) (i : Fin L) (γ : ℝ) : ℝ :=
  if 0 ≤ γ then
    (L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) * (1 / σSq) *
      Real.exp (-(((i.1 + 1 : ℕ) : ℝ) * γ / σSq)) *
      (1 - Real.exp (-(γ / σSq))) ^ (L - 1 - i.1)
  else 0

lemma icoGainPDF_def (L : ℕ) (σSq : ℝ) (i : Fin L) (γ : ℝ) :
    icoGainPDF L σSq i γ =
      if 0 ≤ γ then
        (L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) * (1 / σSq) *
          Real.exp (-(((i.1 + 1 : ℕ) : ℝ) * γ / σSq)) *
          (1 - Real.exp (-(γ / σSq))) ^ (L - 1 - i.1)
      else 0 := by rfl

/-- On $[0, \infty)$, `icoGainPDF` evaluates to the factored exponential order-statistic formula. -/
theorem icoGainPDF_of_nonneg (L : ℕ) (σSq : ℝ) (i : Fin L) {γ : ℝ} (hγ : 0 ≤ γ) :
    icoGainPDF L σSq i γ =
      (L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) * (1 / σSq) *
        Real.exp (-(((i.1 + 1 : ℕ) : ℝ) * γ / σSq)) *
        (1 - Real.exp (-(γ / σSq))) ^ (L - 1 - i.1) := by
  simp [icoGainPDF, hγ]

lemma icoGainPDF_of_neg (L : ℕ) (σSq : ℝ) (i : Fin L) {γ : ℝ} (hγ : γ < 0) :
    icoGainPDF L σSq i γ = 0 := by
  simp [icoGainPDF, not_le.mpr hγ]

lemma icoGainPDF_nonneg (L : ℕ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) (γ : ℝ) :
    0 ≤ icoGainPDF L σSq i γ := by
  by_cases hγ : 0 ≤ γ
  · rw [icoGainPDF_of_nonneg L σSq i hγ]
    have hexp_le : Real.exp (-(γ / σSq)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hγ hσ.le))
    have h1me : 0 ≤ 1 - Real.exp (-(γ / σSq)) := sub_nonneg.mpr hexp_le
    positivity
  · rw [icoGainPDF_of_neg L σSq i (not_le.mp hγ)]

/-- Order-statistic representation of `icoGainPDF` in terms of the parent exponential density
$f_\gamma$ and cumulative distribution function $F_\gamma$ on $[0, \infty)$. -/
theorem icoGainPDF_eq_orderStat_exp (L : ℕ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    icoGainPDF L σSq i γ =
      (L : ℝ) * exponentialPDFReal (1 / σSq) γ * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) *
        cdf (expMeasure (1 / σSq)) γ ^ (L - 1 - i.1) *
        (1 - cdf (expMeasure (1 / σSq)) γ) ^ i.1 := by
  have hr : 0 < 1 / σSq := one_div_pos.mpr hσ
  have hpdf : exponentialPDFReal (1 / σSq) γ = (1 / σSq) * Real.exp (-(γ / σSq)) := by
    have h1 := exponentialPDF_of_nonneg (r := 1 / σSq) hγ
    have h2 : (exponentialPDF (1 / σSq) γ).toReal = exponentialPDFReal (1 / σSq) γ :=
      ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hr γ)
    rw [← h2, h1, ENNReal.toReal_ofReal (by positivity)]
    congr 2
    ring
  rw [icoGainPDF_of_nonneg L σSq i hγ, hpdf, cdf_expMeasure_eq hr]
  simp only [hγ, ↓reduceIte]
  have hdiv_eq : (σSq)⁻¹ * γ = γ / σSq := by ring
  simp only [one_div] at *
  rw [hdiv_eq]
  have h1mc : 1 - (1 - Real.exp (-(γ / σSq))) = Real.exp (-(γ / σSq)) := by ring
  rw [h1mc, ← Real.exp_nat_mul]
  have hexp : Real.exp (-(γ / σSq)) * Real.exp ((i.1 : ℝ) * -(γ / σSq)) =
      Real.exp (-(((i.1 + 1 : ℕ) : ℝ) * γ / σSq)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  calc (L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) * (σSq)⁻¹ *
        Real.exp (-(((i.1 + 1 : ℕ) : ℝ) * γ / σSq)) * (1 - Real.exp (-(γ / σSq))) ^ (L - 1 - i.1)
      = (L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) * (σSq)⁻¹ *
        (Real.exp (-(γ / σSq)) * Real.exp ((i.1 : ℝ) * -(γ / σSq))) *
        (1 - Real.exp (-(γ / σSq))) ^ (L - 1 - i.1) := by rw [hexp]
    _ = _ := by ring

/-- Binomial expansion of `icoGainPDF` on $[0, \infty)$ as a finite alternating linear combination
of exponential decays. -/
theorem icoGainPDF_eq_sum (L : ℕ) (σSq : ℝ) (i : Fin L) {γ : ℝ} (hγ : 0 ≤ γ) :
    icoGainPDF L σSq i γ =
      (L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) *
        ∑ p ∈ Finset.range (L - 1 - i.1 + 1),
          (-1 : ℝ) ^ p * (Nat.choose (L - 1 - i.1) p : ℝ) * (1 / σSq) *
            Real.exp (-(((i.1 + 1 + p : ℕ) : ℝ) * γ / σSq)) := by
  rw [icoGainPDF_of_nonneg L σSq i hγ]
  let m := L - 1 - i.1
  have hbin : (1 - Real.exp (-(γ / σSq))) ^ m =
      ∑ p ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ p * (Nat.choose m p : ℝ) * Real.exp (-(γ / σSq)) ^ p := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
    ring
  rw [hbin, mul_assoc ((L : ℝ) * (Nat.choose (L - 1) m : ℝ)),
    mul_assoc ((L : ℝ) * (Nat.choose (L - 1) m : ℝ)), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Real.exp_nat_mul]
  have hexp : Real.exp (-(((i.1 + 1 : ℕ) : ℝ) * γ / σSq)) * Real.exp ((p : ℝ) * -(γ / σSq)) =
      Real.exp (-(((i.1 + 1 + p : ℕ) : ℝ) * γ / σSq)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  calc (1 / σSq) * Real.exp (-(((i.1 + 1 : ℕ) : ℝ) * γ / σSq)) *
        ((-1 : ℝ) ^ p * (Nat.choose m p : ℝ) * Real.exp ((p : ℝ) * -(γ / σSq)))
      = (-1 : ℝ) ^ p * (Nat.choose m p : ℝ) * (1 / σSq) *
        (Real.exp (-(((i.1 + 1 : ℕ) : ℝ) * γ / σSq)) * Real.exp ((p : ℝ) * -(γ / σSq))) := by ring
    _ = _ := by rw [hexp]

private lemma hasDerivAt_orderStatPoly {L n : ℕ} (hn1 : 1 ≤ n) (hnL : n ≤ L) (u : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ ∑ j ∈ Finset.Icc n L, (L.choose j : ℝ) * x ^ j * (1 - x) ^ (L - j))
      ((L : ℝ) * ((L - 1).choose (n - 1) : ℝ) * u ^ (n - 1) * (1 - u) ^ (L - n)) u := by
  let A : ℕ → ℝ := fun m ↦ (L : ℝ) * ((L - 1).choose m : ℝ) * u ^ m * (1 - u) ^ (L - 1 - m)
  have hterm : ∀ j ∈ Finset.Icc n L,
      HasDerivAt (fun x : ℝ ↦ (L.choose j : ℝ) * x ^ j * (1 - x) ^ (L - j))
        (A (j - 1) - A j) u := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj1 : 1 ≤ j := hn1.trans hj.1
    rcases hj.2.eq_or_lt with rfl | hjL
    · have hAL : A j = 0 := by
        simp [A, Nat.choose_eq_zero_of_lt (by omega : j - 1 < j)]
      have hAL1 : A (j - 1) = (j : ℝ) * u ^ (j - 1) := by
        simp [A, Nat.choose_self]
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ j) ((j : ℝ) * u ^ (j - 1)) u :=
        hasDerivAt_pow j u
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
      · simp
      · rw [hAL, hAL1, sub_zero]
    · have hd1 : HasDerivAt (fun x : ℝ ↦ (L.choose j : ℝ) * x ^ j)
          ((L.choose j : ℝ) * ((j : ℝ) * u ^ (j - 1))) u :=
        (hasDerivAt_pow j u).const_mul (L.choose j : ℝ)
      have h1sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
        simpa using (hasDerivAt_id' u).const_sub 1
      have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (L - j))
          (((L - j : ℕ) : ℝ) * (1 - u) ^ (L - j - 1) * (-1)) u :=
        (hasDerivAt_pow (L - j) (1 - u)).comp u h1sub
      refine (hd1.mul hd2).congr_deriv ?_
      have hbin1 : L.choose j * j = L * (L - 1).choose (j - 1) := by
        have h := Nat.add_one_mul_choose_eq (L - 1) (j - 1)
        rwa [show L - 1 + 1 = L by omega, show j - 1 + 1 = j by omega, eq_comm] at h
      have hbin2 : L.choose j * (L - j) = L * (L - 1).choose j := by
        have h := Nat.add_one_mul_choose_eq (L - 1) (L - 1 - j)
        rw [show L - 1 + 1 = L by omega, show L - 1 - j + 1 = L - j by omega,
          Nat.choose_symm hj.2, Nat.choose_symm (by omega : j ≤ L - 1)] at h
        exact h.symm
      have hc1 : (L.choose j : ℝ) * (j : ℝ) = (L : ℝ) * ((L - 1).choose (j - 1) : ℝ) := by
        exact_mod_cast hbin1
      have hc2 : (L.choose j : ℝ) * ((L - j : ℕ) : ℝ) = (L : ℝ) * ((L - 1).choose j : ℝ) := by
        exact_mod_cast hbin2
      have hsub1 : L - j = L - 1 - (j - 1) := by omega
      have hsub2 : L - j - 1 = L - 1 - j := by omega
      dsimp [A]
      rw [← hsub1, ← hsub2]
      linear_combination u ^ (j - 1) * (1 - u) ^ (L - j) * hc1 -
        u ^ j * (1 - u) ^ (L - j - 1) * hc2
  have hsum := HasDerivAt.sum hterm
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)).congr_deriv ?_
  have hIco : Finset.Icc n L = Finset.Ico n (L + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIco, Finset.sum_Ico_eq_sum_range]
  have htel : ∑ m ∈ Finset.range (L + 1 - n), (A (n + m - 1) - A (n + m)) =
      ∑ m ∈ Finset.range (L + 1 - n), (A (n - 1 + m) - A (n - 1 + (m + 1))) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [show n + m - 1 = n - 1 + m by omega, show n + m = n - 1 + (m + 1) by omega]
  rw [htel, Finset.sum_range_sub', show n - 1 + (L + 1 - n) = L by omega]
  have hAL : A L = 0 := by
    simp [A, Nat.choose_eq_zero_of_lt (by omega : L - 1 < L)]
  rw [hAL, sub_zero]
  dsimp [A]
  rw [show L - 1 - (n - 1) = L - n by omega]

/-- Under Instantaneous Channel Ordering (ICO) with $\sigma^2 > 0$, the channel power-gain law
`icoGainMeasure L σSq i` has Lebesgue probability density `icoGainPDF L σSq i`. -/
theorem icoGainMeasure_eq_withDensity (L : ℕ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) :
    icoGainMeasure L σSq i =
      volume.withDensity (fun γ ↦ ENNReal.ofReal (icoGainPDF L σSq i γ)) := by
  have hr : 0 < 1 / σSq := one_div_pos.mpr hσ
  have _ : IsProbabilityMeasure (expMeasure (1 / σSq)) := isProbabilityMeasure_expMeasure hr
  let k : Fin L := ⟨L - 1 - i.1, by omega⟩
  have hico : icoGainMeasure L σSq i =
      (Measure.pi fun _ : Fin L ↦ expMeasure (1 / σSq)).map (TauCeti.orderStatistic k) := rfl
  have _ : IsProbabilityMeasure (icoGainMeasure L σSq i) := by
    rw [hico]
    exact (Measure.isProbabilityMeasure_map_iff
      (TauCeti.measurable_orderStatistic _).aemeasurable).mpr inferInstance
  have hk1 : (k : ℕ) + 1 = L - i.1 := by dsimp [k]; omega
  let P : ℝ → ℝ :=
    fun u ↦ ∑ j ∈ Finset.Icc (L - i.1) L, (L.choose j : ℝ) * u ^ j * (1 - u) ^ (L - j)
  let G : ℝ → ℝ := fun γ ↦ P (1 - Real.exp (-(γ / σSq)))
  let fCont : ℝ → ℝ := fun γ ↦
    (L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) * (1 / σSq) *
      Real.exp (-(((i.1 + 1 : ℕ) : ℝ) * γ / σSq)) * (1 - Real.exp (-(γ / σSq))) ^ (L - 1 - i.1)
  have hcdf_M : ∀ γ : ℝ, cdf (icoGainMeasure L σSq i) γ = if 0 ≤ γ then G γ else 0 := by
    intro γ
    rw [hico, TauCeti.Probability.cdf_map_orderStatistic_pi,
      hk1, cdf_expMeasure_eq hr]
    by_cases hγ : 0 ≤ γ
    · simp only [hγ, ↓reduceIte, G, P]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : -(1 / σSq * γ) = -(γ / σSq) := by ring
      rw [h1]
    · simp only [hγ, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [zero_pow (by omega : j ≠ 0), mul_zero, zero_mul]
  have hG0 : G 0 = 0 := by
    simp only [G, P, zero_div, neg_zero, Real.exp_zero, sub_self]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [zero_pow (by omega : j ≠ 0), mul_zero, zero_mul]
  have hderiv : ∀ γ : ℝ, HasDerivAt G (fCont γ) γ := by
    intro γ
    have hu : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-(x / σSq)))
        ((1 / σSq) * Real.exp (-(γ / σSq))) γ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(x / σSq)) (-(1 / σSq)) γ :=
        (((hasDerivAt_id' γ).div_const σSq).neg).congr_deriv (by ring)
      exact (h1.exp.const_sub 1).congr_deriv (by ring)
    have hP := hasDerivAt_orderStatPoly (by omega : 1 ≤ L - i.1) (by omega : L - i.1 ≤ L)
      (1 - Real.exp (-(γ / σSq)))
    refine (hP.comp γ hu).congr_deriv ?_
    have hsub1 : L - i.1 - 1 = L - 1 - i.1 := by omega
    have hsub2 : L - (L - i.1) = i.1 := by omega
    have h1mu : 1 - (1 - Real.exp (-(γ / σSq))) = Real.exp (-(γ / σSq)) := by ring
    rw [hsub1, hsub2, h1mu, ← Real.exp_nat_mul]
    have hexp : Real.exp ((i.1 : ℝ) * -(γ / σSq)) * Real.exp (-(γ / σSq)) =
        Real.exp (-(((i.1 + 1 : ℕ) : ℝ) * γ / σSq)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    dsimp [fCont]
    calc (L : ℝ) * ((L - 1).choose (L - 1 - i.1) : ℝ) *
          (1 - Real.exp (-(γ / σSq))) ^ (L - 1 - i.1) *
          Real.exp ((i.1 : ℝ) * -(γ / σSq)) * (1 / σSq * Real.exp (-(γ / σSq)))
        = (L : ℝ) * ((L - 1).choose (L - 1 - i.1) : ℝ) * (1 / σSq) *
            (Real.exp ((i.1 : ℝ) * -(γ / σSq)) * Real.exp (-(γ / σSq))) *
            (1 - Real.exp (-(γ / σSq))) ^ (L - 1 - i.1) := by ring
      _ = _ := by rw [hexp]
  let ν : Measure ℝ := volume.withDensity (fun γ ↦ ENNReal.ofReal (icoGainPDF L σSq i γ))
  have hν_neg : ∀ b ≤ (0 : ℝ), ν (Set.Iic b) = 0 := by
    intro b hb
    rw [← measure_congr (Iio_ae_eq_Iic' (measure_singleton b)),
      withDensity_apply _ measurableSet_Iio]
    refine setLIntegral_eq_zero measurableSet_Iio fun γ hγ ↦ ?_
    simp [icoGainPDF_of_neg L σSq i (lt_of_lt_of_le hγ hb)]
  have hIic : ∀ b : ℝ, ν (Set.Iic b) = icoGainMeasure L σSq i (Set.Iic b) := by
    intro b
    rw [← ofReal_cdf (icoGainMeasure L σSq i) b, hcdf_M b]
    by_cases hb : 0 ≤ b
    · simp only [hb, ↓reduceIte]
      rcases hb.eq_or_lt with rfl | hb_pos
      · rw [hν_neg 0 le_rfl, hG0, ENNReal.ofReal_zero]
      · have hsplit : Set.Iic b = Set.Iic 0 ∪ Set.Ioc 0 b := (Iic_union_Ioc_eq_Iic hb_pos.le).symm
        have hdisj : Disjoint (Set.Iic 0) (Set.Ioc 0 b) :=
          Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ by
            linarith [Set.mem_Iic.mp hx1, (Set.mem_Ioc.mp hx2).1]
        rw [hsplit, measure_union hdisj measurableSet_Ioc, hν_neg 0 le_rfl,
          zero_add, withDensity_apply _ measurableSet_Ioc]
        have heq_on : ∀ γ ∈ Set.Ioc 0 b, icoGainPDF L σSq i γ = fCont γ :=
          fun γ hγ ↦ icoGainPDF_of_nonneg L σSq i hγ.1.le
        have hint : IntervalIntegrable fCont volume 0 b :=
          (by fun_prop : Continuous fCont).intervalIntegrable 0 b
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun γ _ ↦ hderiv γ) hint
        rw [hG0, sub_zero, intervalIntegral.integral_of_le hb_pos.le] at hftc
        have hnn_f : ∀ᵐ γ ∂volume.restrict (Set.Ioc 0 b), 0 ≤ fCont γ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with γ hγ
          rw [← heq_on γ hγ]
          exact icoGainPDF_nonneg L hσ i γ
        have hl : ∫⁻ γ in Set.Ioc 0 b, ENNReal.ofReal (icoGainPDF L σSq i γ) =
            ∫⁻ γ in Set.Ioc 0 b, ENNReal.ofReal (fCont γ) :=
          setLIntegral_congr_fun measurableSet_Ioc fun γ hγ ↦ by rw [heq_on γ hγ]
        rw [hl, ← ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb_pos.le).mp hint) hnn_f, hftc]
    · simp only [hb, ↓reduceIte, ENNReal.ofReal_zero, hν_neg b (not_le.mp hb).le]
  have hν_univ : ν Set.univ = 1 := by
    have hU : (Set.univ : Set ℝ) = ⋃ m : ℕ, Set.Iic (m : ℝ) := by
      ext x; exact ⟨fun _ ↦ Set.mem_iUnion.mpr (exists_nat_ge x), fun _ ↦ Set.mem_univ x⟩
    have hmono : Monotone fun m : ℕ ↦ Set.Iic (m : ℝ) :=
      fun _ _ hm ↦ Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hm)
    have h1 : Tendsto (fun m : ℕ ↦ ν (Set.Iic (m : ℝ))) atTop (𝓝 (ν Set.univ)) := by
      rw [hU]; exact tendsto_measure_iUnion_atTop hmono
    have h2 : Tendsto (fun m : ℕ ↦ icoGainMeasure L σSq i (Set.Iic (m : ℝ))) atTop (𝓝 1) := by
      rw [← measure_univ (μ := icoGainMeasure L σSq i), hU]
      exact tendsto_measure_iUnion_atTop hmono
    exact tendsto_nhds_unique h1 (h2.congr fun m ↦ (hIic (m : ℝ)).symm)
  let _ : IsProbabilityMeasure ν := ⟨hν_univ⟩
  exact Measure.ext_of_Iic (icoGainMeasure L σSq i) ν fun b ↦ (hIic b).symm

private lemma integrableOn_logb_mul_exp_Ioi {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam) :
    IntegrableOn (fun γ : ℝ ↦ Real.logb 2 (1 + ρ * γ) * (lam * Real.exp (-(lam * γ))))
      (Set.Ioi 0) := by
  have hpow1 := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hlam
    (fun γ : ℝ ↦ γ)).mp (by simpa using TauCeti.Probability.integrable_pow_expMeasure hlam 1)
  have hdom : IntegrableOn (fun γ : ℝ ↦ (ρ / Real.log 2) * ((lam * Real.exp (-(lam * γ))) * γ))
      (Set.Ioi 0) := hpow1.const_mul (ρ / Real.log 2)
  have hmeas : Measurable
      (fun γ : ℝ ↦ Real.logb 2 (1 + ρ * γ) * (lam * Real.exp (-(lam * γ)))) := by
    change Measurable fun γ : ℝ ↦
      (Real.log (1 + ρ * γ) / Real.log 2) * (lam * Real.exp (-(lam * γ)))
    fun_prop
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnn : 0 ≤ Real.logb 2 (1 + ρ * γ) * (lam * Real.exp (-(lam * γ))) :=
    mul_nonneg (Real.logb_nonneg one_lt_two (by linarith [mul_pos hρ hγ])) (by positivity)
  rw [Real.norm_of_nonneg hnn, Real.logb]
  have hlog_le : Real.log (1 + ρ * γ) ≤ ρ * γ := by
    have h1 := Real.add_one_le_exp (ρ * γ)
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_exp, add_comm] at h2
  calc (Real.log (1 + ρ * γ) / Real.log 2) * (lam * Real.exp (-(lam * γ)))
      ≤ (ρ * γ / Real.log 2) * (lam * Real.exp (-(lam * γ))) := by
        gcongr
    _ = (ρ / Real.log 2) * ((lam * Real.exp (-(lam * γ))) * γ) := by ring

/-- Fundamental exponential-logarithmic integral identity on $(0, \infty)$: for $\rho > 0$ and
$\lambda > 0$,
$\int_{(0,\infty)} \log_2(1 + \rho\gamma) \lambda e^{-\lambda\gamma}\,d\gamma =
-\log_2(e) e^{\lambda/\rho} \mathrm{Ei}(-\lambda/\rho)$. -/
theorem integral_logb_one_add_mul_exp_Ioi {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam) :
    ∫ γ in Set.Ioi 0, Real.logb 2 (1 + ρ * γ) * (lam * Real.exp (-(lam * γ))) =
      -Real.logb 2 (Real.exp 1) * Real.exp (lam / ρ) * Real.cauchyExpIntegral (-(lam / ρ)) := by
  let a : ℝ := lam / ρ
  have ha : 0 < a := div_pos hlam hρ
  let F : ℝ → ℝ := fun γ ↦
    (-Real.log (1 + ρ * γ) * Real.exp (-(lam * γ)) -
      Real.exp a * Real.expIntegralE1 (a + lam * γ)) / Real.log 2
  let f : ℝ → ℝ := fun γ ↦ Real.logb 2 (1 + ρ * γ) * (lam * Real.exp (-(lam * γ)))
  have hderiv : ∀ γ : ℝ, 0 ≤ γ → HasDerivAt F (f γ) γ := by
    intro γ hγ
    have h1p : 0 < 1 + ρ * γ := by positivity
    have hu_pos : 0 < a + lam * γ := by positivity
    have hd_log : HasDerivAt (fun x : ℝ ↦ -Real.log (1 + ρ * x)) (-ρ / (1 + ρ * γ)) γ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + ρ * x) ρ γ :=
        (((hasDerivAt_id' γ).const_mul ρ).const_add 1).congr_deriv (by ring)
      exact (h1.log h1p.ne').neg.congr_deriv (by ring)
    have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(lam * x)))
        (-lam * Real.exp (-(lam * γ))) γ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(lam * x)) (-lam) γ :=
        (((hasDerivAt_id' γ).const_mul lam).neg).congr_deriv (by ring)
      exact h1.exp.congr_deriv (by ring)
    have hd_E1 : HasDerivAt (fun x : ℝ ↦ Real.exp a * Real.expIntegralE1 (a + lam * x))
        (Real.exp a * (-Real.exp (-(a + lam * γ)) / (a + lam * γ) * lam)) γ := by
      have hu : HasDerivAt (fun x : ℝ ↦ a + lam * x) lam γ :=
        (((hasDerivAt_id' γ).const_mul lam).const_add a).congr_deriv (by ring)
      exact ((Real.hasDerivAt_expIntegralE1 hu_pos).comp γ hu).const_mul (Real.exp a)
    refine (((hd_log.mul hd_exp).sub hd_E1).div_const (Real.log 2)).congr_deriv ?_
    have he1 : Real.exp a * (-Real.exp (-(a + lam * γ)) / (a + lam * γ) * lam) =
        -(ρ / (1 + ρ * γ)) * Real.exp (-(lam * γ)) := by
      have hexp : Real.exp a * Real.exp (-(a + lam * γ)) = Real.exp (-(lam * γ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hrat : lam / (a + lam * γ) = ρ / (1 + ρ * γ) := by
        dsimp [a]; field_simp [hρ.ne', h1p.ne', hu_pos.ne']
      calc Real.exp a * (-Real.exp (-(a + lam * γ)) / (a + lam * γ) * lam)
          = -(Real.exp a * Real.exp (-(a + lam * γ))) * (lam / (a + lam * γ)) := by ring
        _ = -(ρ / (1 + ρ * γ)) * Real.exp (-(lam * γ)) := by rw [hexp, hrat]; ring
    rw [he1]
    dsimp [f, Real.logb]
    ring
  have hF0 : F 0 = -Real.logb 2 (Real.exp 1) * Real.exp a * Real.expIntegralE1 a := by
    simp only [F, mul_zero, add_zero, Real.log_one, neg_zero, zero_mul, Real.exp_zero, zero_sub,
      Real.logb, Real.log_exp]
    ring
  have hlim_F : Tendsto F atTop (𝓝 0) := by
    have hpow_lim : Tendsto (fun R : ℝ ↦ (lam * R) * Real.exp (-(lam * R))) atTop (𝓝 0) := by
      have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop' hlam)
      exact hcomp.congr fun R ↦ by simp
    have hterm1 : Tendsto (fun R : ℝ ↦ Real.log (1 + ρ * R) * Real.exp (-(lam * R))) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hpow_lim.const_mul (ρ / lam))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hlog_nn : 0 ≤ Real.log (1 + ρ * R) :=
        Real.log_nonneg (le_add_of_nonneg_right (by positivity))
      have hlog_le : Real.log (1 + ρ * R) ≤ ρ * R := by
        have h1 := Real.add_one_le_exp (ρ * R)
        have h2 := Real.log_le_log (by positivity) h1
        rwa [Real.log_exp, add_comm] at h2
      rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (Real.exp_nonneg _))]
      calc Real.log (1 + ρ * R) * Real.exp (-(lam * R))
          ≤ (ρ * R) * Real.exp (-(lam * R)) := by gcongr
        _ = ρ / lam * (lam * R * Real.exp (-(lam * R))) := by field_simp [hlam.ne']
    have hterm2 : Tendsto (fun R : ℝ ↦ Real.expIntegralE1 (a + lam * R)) atTop (𝓝 0) := by
      have hexp_lim : Tendsto (fun R : ℝ ↦ (Real.exp (-a) / a) * Real.exp (-(lam * R))) atTop
          (𝓝 0) := by
        have hcomp := (tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop' hlam)).const_mul (Real.exp (-a) / a)
        simpa using hcomp
      refine squeeze_zero_norm' ?_ hexp_lim
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hu : 0 < a + lam * R := by positivity
      rw [Real.norm_of_nonneg (Real.expIntegralE1_pos hu).le]
      calc Real.expIntegralE1 (a + lam * R)
          ≤ Real.exp (-(a + lam * R)) / (a + lam * R) := Real.expIntegralE1_le_exp_neg_div hu
        _ ≤ Real.exp (-(a + lam * R)) / a :=
            div_le_div_of_nonneg_left (Real.exp_nonneg _) ha (by linarith [mul_nonneg hlam.le hR])
        _ = (Real.exp (-a) / a) * Real.exp (-(lam * R)) := by
            rw [neg_add, Real.exp_add]; ring
    have hcomb := ((hterm1.neg).sub (hterm2.const_mul (Real.exp a))).div_const (Real.log 2)
    simpa [F] using hcomb
  have hint_Ioi := integrableOn_logb_mul_exp_Ioi hρ hlam
  have hlim1 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_Ioi tendsto_id
  have hlim2 : Tendsto (fun R : ℝ ↦ ∫ γ in (0 : ℝ)..R, f γ) atTop (𝓝 (-F 0)) := by
    have hsub : Tendsto (fun R : ℝ ↦ F R - F 0) atTop (𝓝 (0 - F 0)) :=
      hlim_F.sub tendsto_const_nhds
    rw [zero_sub] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hint_R : IntervalIntegrable f volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        (hint_Ioi.mono_set Ioc_subset_Ioi_self)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun γ hγ ↦ hderiv γ (by rw [uIcc_of_le hR] at hγ; exact hγ.1)) hint_R).symm
  rw [tendsto_nhds_unique hlim1 hlim2, hF0, Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 ha]
  ring

/-- For every $x > 0$, the Cauchy principal-value exponential integral at $-x$ is strictly negative
and equals $-\int_{(x,\infty)} \frac{e^{-t}}{t}\,dt$. -/
theorem cauchyExpIntegral_neg_eq_neg_integral_Ioi {x : ℝ} (hx : 0 < x) :
    Real.cauchyExpIntegral (-x) = -(∫ t in Set.Ioi x, Real.exp (-t) / t) ∧
      Real.cauchyExpIntegral (-x) < 0 := by
  rw [Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hx]
  exact ⟨by rw [Real.expIntegralE1_apply], neg_lt_zero.mpr (Real.expIntegralE1_pos hx)⟩

private lemma bimaBitShare_pos' {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j : Fin L, 2 ≤ M j) (i : Fin L) :
    0 < Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ) := by
  have hMbw : 2 ≤ bimaModulationOrder M := by
    rw [bimaModulationOrder_apply, ← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i)]
    exact (hM i).trans (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun j _ ↦ by
      have := hM j; omega))
  exact div_pos (Real.logb_pos one_lt_two (by exact_mod_cast (by have := hM i; omega : 1 < M i)))
    (Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < bimaModulationOrder M)))

/-- Integral representation of the BIMA ergodic capacity of device $i$ under ICO against
`icoGainPDF` on $(0, \infty)$ for $M_j \ge 2$, $\rho \ge 0$, and $\sigma^2 > 0$. -/
theorem bimaErgodicCapacity_ico_eq_integral_pdf {L : ℕ} (M : Fin L → ℕ)
    (hM : ∀ j : Fin L, 2 ≤ M j) {ρ : ℝ} (hρ : 0 ≤ ρ) {σSq : ℝ}
    (hσ : 0 < σSq) (i : Fin L) :
    0 ≤ bimaErgodicCapacity M ρ (icoGainMeasure L σSq i) i ∧
      bimaErgodicCapacity M ρ (icoGainMeasure L σSq i) i =
        (Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ)) *
          ∫ γ in Set.Ioi 0, Real.logb 2 (1 + ρ * γ) * icoGainPDF L σSq i γ := by
  have hmeas : Measurable (icoGainPDF L σSq i) := by
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    fun_prop
  have hcap : bimaErgodicCapacity M ρ (icoGainMeasure L σSq i) i =
      ∫ γ : ℝ, bimaAchievableRate M (bimaSNR ρ γ) i ∂icoGainMeasure L σSq i := rfl
  have hrate : ∀ γ : ℝ, bimaAchievableRate M (bimaSNR ρ γ) i =
      (Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ)) *
        Real.logb 2 (1 + ρ * γ) := fun γ ↦ by
    rw [bimaSNR_apply]
    rfl
  have heq : bimaErgodicCapacity M ρ (icoGainMeasure L σSq i) i =
      (Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ)) *
        ∫ γ in Set.Ioi 0, Real.logb 2 (1 + ρ * γ) * icoGainPDF L σSq i γ := by
    rw [hcap, icoGainMeasure_eq_withDensity L hσ i,
      TauCeti.Probability.integral_withDensity_ofReal hmeas.aemeasurable
        (Eventually.of_forall (icoGainPDF_nonneg L hσ i))]
    simp_rw [smul_eq_mul, hrate]
    have hsplit : (∫ γ : ℝ, icoGainPDF L σSq i γ *
        ((Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ)) *
          Real.logb 2 (1 + ρ * γ))) =
        (Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ)) *
          ∫ γ : ℝ, Real.logb 2 (1 + ρ * γ) * icoGainPDF L σSq i γ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun γ ↦ by ring)
    rw [hsplit]
    congr 1
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with γ hγ0
    rcases lt_trichotomy γ 0 with hlt | rfl | hgt
    · simp [not_lt.mpr hlt.le, icoGainPDF_of_neg L σSq i hlt]
    · exact absurd rfl hγ0
    · simp [Set.mem_Ioi.mpr hgt]
  refine ⟨?_, heq⟩
  rw [heq]
  refine mul_nonneg (bimaBitShare_pos' hM i).le ?_
  exact setIntegral_nonneg measurableSet_Ioi fun γ hγ ↦
    mul_nonneg (Real.logb_nonneg one_lt_two (by linarith [mul_nonneg hρ hγ.le]))
      (icoGainPDF_nonneg L hσ i γ)

private lemma integrable_range_sum {μ : Measure ℝ} (n : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ p ∈ Finset.range n, Integrable (f p) μ) :
    Integrable (fun x ↦ ∑ p ∈ Finset.range n, f p x) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf_sub : ∀ p ∈ Finset.range n, Integrable (f p) μ :=
      fun p hp ↦ hf p (Finset.mem_range_succ_iff.mpr (Nat.le_of_lt (Finset.mem_range.mp hp)))
    have hf_n : Integrable (f n) μ := hf n (Finset.self_mem_range_succ n)
    have hadd := (ih hf_sub).add hf_n
    exact hadd.congr (Eventually.of_forall fun x ↦ (Finset.sum_range_succ (fun p ↦ f p x) n).symm)

private lemma integral_range_sum {μ : Measure ℝ} (n : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ p ∈ Finset.range n, Integrable (f p) μ) :
    (∫ x, (∑ p ∈ Finset.range n, f p x) ∂μ) = ∑ p ∈ Finset.range n, ∫ x, f p x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf_sub : ∀ p ∈ Finset.range n, Integrable (f p) μ :=
      fun p hp ↦ hf p (Finset.mem_range_succ_iff.mpr (Nat.le_of_lt (Finset.mem_range.mp hp)))
    have hf_n : Integrable (f n) μ := hf n (Finset.self_mem_range_succ n)
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_range_sum n f hf_sub) hf_n, ih hf_sub]

/-- Closed-form BIMA ergodic capacity of device $i$ under Instantaneous Channel Ordering (ICO) for
$M_j \ge 2$, $\rho > 0$, and $\sigma^2 > 0$. -/
theorem bimaErgodicCapacity_ico_eq {L : ℕ} (M : Fin L → ℕ) (hM : ∀ j : Fin L, 2 ≤ M j)
    {ρ σSq : ℝ} (hρ : 0 < ρ) (hσ : 0 < σSq) (i : Fin L) :
    0 ≤ bimaErgodicCapacity M ρ (icoGainMeasure L σSq i) i ∧
      bimaErgodicCapacity M ρ (icoGainMeasure L σSq i) i =
        -(Real.logb 2 (Real.exp 1) * Real.logb 2 (M i : ℝ) /
            Real.logb 2 (bimaModulationOrder M : ℝ)) *
          (L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) *
          ∑ p ∈ Finset.range (L - 1 - i.1 + 1),
            (-1 : ℝ) ^ p * (Nat.choose (L - 1 - i.1) p : ℝ) * (1 / ((i.1 + 1 + p : ℕ) : ℝ)) *
              Real.exp (((i.1 + 1 + p : ℕ) : ℝ) / (ρ * σSq)) *
              Real.cauchyExpIntegral (-(((i.1 + 1 + p : ℕ) : ℝ) / (ρ * σSq))) := by
  obtain ⟨hnn, hint⟩ := bimaErgodicCapacity_ico_eq_integral_pdf M hM hρ.le hσ i
  refine ⟨hnn, ?_⟩
  rw [hint]
  let m := L - 1 - i.1
  let term : ℕ → ℝ → ℝ := fun p γ ↦
    ((-1 : ℝ) ^ p * (Nat.choose m p : ℝ) * (1 / ((i.1 + 1 + p : ℕ) : ℝ))) *
      (Real.logb 2 (1 + ρ * γ) *
        ((((i.1 + 1 + p : ℕ) : ℝ) / σSq) * Real.exp (-((((i.1 + 1 + p : ℕ) : ℝ) / σSq) * γ))))
  have heq_on : Set.EqOn (fun γ ↦ Real.logb 2 (1 + ρ * γ) * icoGainPDF L σSq i γ)
      (fun γ ↦ ((L : ℝ) * (Nat.choose (L - 1) m : ℝ)) * ∑ p ∈ Finset.range (m + 1), term p γ)
      (Set.Ioi 0) := by
    intro γ (hγ : 0 < γ)
    dsimp only
    rw [icoGainPDF_eq_sum L σSq i hγ.le]
    have hmul : Real.logb 2 (1 + ρ * γ) *
        ((L : ℝ) * (Nat.choose (L - 1) m : ℝ) *
          ∑ p ∈ Finset.range (m + 1), (-1 : ℝ) ^ p * (Nat.choose m p : ℝ) * (1 / σSq) *
            Real.exp (-(((i.1 + 1 + p : ℕ) : ℝ) * γ / σSq))) =
        ((L : ℝ) * (Nat.choose (L - 1) m : ℝ)) *
          ∑ p ∈ Finset.range (m + 1), Real.logb 2 (1 + ρ * γ) *
            ((-1 : ℝ) ^ p * (Nat.choose m p : ℝ) * (1 / σSq) *
              Real.exp (-(((i.1 + 1 + p : ℕ) : ℝ) * γ / σSq))) := by
      rw [← mul_assoc, mul_comm (Real.logb 2 (1 + ρ * γ)), mul_assoc, Finset.mul_sum]
    rw [hmul]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hm_pos : (0 : ℝ) < ((i.1 + 1 + p : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < i.1 + 1 + p)
    dsimp [term]
    have hexp_eq : -((((i.1 + 1 + p : ℕ) : ℝ) / σSq) * γ) =
        -(((i.1 + 1 + p : ℕ) : ℝ) * γ / σSq) := by ring
    rw [hexp_eq]
    field_simp [hm_pos.ne', hσ.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi heq_on, integral_const_mul,
    integral_range_sum (m + 1) term (fun p _ ↦ ?_)]
  · have hsum_eval : (∑ p ∈ Finset.range (m + 1), ∫ γ in Set.Ioi 0, term p γ) =
        (-Real.logb 2 (Real.exp 1)) *
          ∑ p ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ p * (Nat.choose m p : ℝ) * (1 / ((i.1 + 1 + p : ℕ) : ℝ)) *
              Real.exp (((i.1 + 1 + p : ℕ) : ℝ) / (ρ * σSq)) *
              Real.cauchyExpIntegral (-(((i.1 + 1 + p : ℕ) : ℝ) / (ρ * σSq))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hm_pos : (0 : ℝ) < ((i.1 + 1 + p : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < i.1 + 1 + p)
      have hlam : 0 < ((i.1 + 1 + p : ℕ) : ℝ) / σSq := div_pos hm_pos hσ
      dsimp [term]
      rw [integral_const_mul, integral_logb_one_add_mul_exp_Ioi hρ hlam]
      have hdiv : ((i.1 + 1 + p : ℕ) : ℝ) / σSq / ρ = ((i.1 + 1 + p : ℕ) : ℝ) / (ρ * σSq) := by
        field_simp [hρ.ne', hσ.ne']
      rw [hdiv]
      ring
    rw [hsum_eval]
    dsimp [m]
    ring
  · have hm_pos : (0 : ℝ) < ((i.1 + 1 + p : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < i.1 + 1 + p)
    exact (integrableOn_logb_mul_exp_Ioi hρ (div_pos hm_pos hσ)).const_mul _

/-- Closed-form BIMA ergodic capacity of device $i$ under Statistical Channel Ordering (SCO) for
$M_j \ge 2$, $\rho > 0$, and $\sigma_i^2 > 0$. -/
theorem bimaErgodicCapacity_sco_eq {L : ℕ} (M : Fin L → ℕ) (hM : ∀ j : Fin L, 2 ≤ M j)
    {ρ : ℝ} (hρ : 0 < ρ) {σSq : Fin L → ℝ} (i : Fin L) (hσ : 0 < σSq i) :
    0 ≤ bimaErgodicCapacity M ρ (scoGainMeasure σSq i) i ∧
      bimaErgodicCapacity M ρ (scoGainMeasure σSq i) i =
        -(Real.logb 2 (Real.exp 1) * Real.logb 2 (M i : ℝ) /
            Real.logb 2 (bimaModulationOrder M : ℝ)) *
          Real.exp (1 / (ρ * σSq i)) * Real.cauchyExpIntegral (-(1 / (ρ * σSq i))) := by
  have hr : 0 < 1 / σSq i := one_div_pos.mpr hσ
  have hcap : bimaErgodicCapacity M ρ (scoGainMeasure σSq i) i =
      ∫ γ : ℝ, bimaAchievableRate M (bimaSNR ρ γ) i ∂scoGainMeasure σSq i := rfl
  have hsco : scoGainMeasure σSq i = expMeasure (1 / σSq i) := rfl
  have hrate : ∀ γ : ℝ, bimaAchievableRate M (bimaSNR ρ γ) i =
      (Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ)) *
        Real.logb 2 (1 + ρ * γ) := fun γ ↦ by
    rw [bimaSNR_apply]
    rfl
  have hint_eq : bimaErgodicCapacity M ρ (scoGainMeasure σSq i) i =
      (Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ)) *
        ∫ γ in Set.Ioi 0,
          Real.logb 2 (1 + ρ * γ) * (1 / σSq i * Real.exp (-(1 / σSq i * γ))) := by
    rw [hcap, hsco]
    simp_rw [hrate]
    rw [integral_const_mul, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ by simp [smul_eq_mul, mul_comm]
  have hnn : 0 ≤ bimaErgodicCapacity M ρ (scoGainMeasure σSq i) i := by
    rw [hint_eq]
    refine mul_nonneg (bimaBitShare_pos' hM i).le ?_
    exact setIntegral_nonneg measurableSet_Ioi fun γ hγ ↦ mul_nonneg
      (Real.logb_nonneg one_lt_two (by linarith [mul_nonneg hρ.le hγ.le])) (by positivity)
  refine ⟨hnn, ?_⟩
  rw [hint_eq, integral_logb_one_add_mul_exp_Ioi hρ hr]
  have hdiv : 1 / σSq i / ρ = 1 / (ρ * σSq i) := by field_simp [hρ.ne', hσ.ne']
  rw [hdiv]
  ring

/-- Ergodic sum capacity of BIMA under Instantaneous Channel Ordering (ICO) across all $L$
devices for $M_j \ge 2$, $\rho > 0$, and $\sigma^2 > 0$. -/
theorem sum_bimaErgodicCapacity_ico_eq {L : ℕ} (M : Fin L → ℕ) (hM : ∀ j : Fin L, 2 ≤ M j)
    {ρ σSq : ℝ} (hρ : 0 < ρ) (hσ : 0 < σSq) :
    0 ≤ ∑ i : Fin L, bimaErgodicCapacity M ρ (icoGainMeasure L σSq i) i ∧
      ∑ i : Fin L, bimaErgodicCapacity M ρ (icoGainMeasure L σSq i) i =
        ∑ i : Fin L,
          -(Real.logb 2 (Real.exp 1) * Real.logb 2 (M i : ℝ) /
              Real.logb 2 (bimaModulationOrder M : ℝ)) *
            (L : ℝ) * (Nat.choose (L - 1) (L - 1 - i.1) : ℝ) *
            ∑ p ∈ Finset.range (L - 1 - i.1 + 1),
              (-1 : ℝ) ^ p * (Nat.choose (L - 1 - i.1) p : ℝ) * (1 / ((i.1 + 1 + p : ℕ) : ℝ)) *
                Real.exp (((i.1 + 1 + p : ℕ) : ℝ) / (ρ * σSq)) *
                Real.cauchyExpIntegral (-(((i.1 + 1 + p : ℕ) : ℝ) / (ρ * σSq))) :=
  ⟨Finset.sum_nonneg fun i _ ↦ (bimaErgodicCapacity_ico_eq M hM hρ hσ i).1,
    Finset.sum_congr rfl fun i _ ↦ (bimaErgodicCapacity_ico_eq M hM hρ hσ i).2⟩

/-- Ergodic sum capacity of BIMA under Statistical Channel Ordering (SCO) across all $L$
devices for $M_j \ge 2$, $\rho > 0$, and $\sigma_i^2 > 0$. -/
theorem sum_bimaErgodicCapacity_sco_eq {L : ℕ} (M : Fin L → ℕ) (hM : ∀ j : Fin L, 2 ≤ M j)
    {ρ : ℝ} (hρ : 0 < ρ) {σSq : Fin L → ℝ} (hσ : ∀ i : Fin L, 0 < σSq i) :
    0 ≤ ∑ i : Fin L, bimaErgodicCapacity M ρ (scoGainMeasure σSq i) i ∧
      ∑ i : Fin L, bimaErgodicCapacity M ρ (scoGainMeasure σSq i) i =
        ∑ i : Fin L,
          -(Real.logb 2 (Real.exp 1) * Real.logb 2 (M i : ℝ) /
              Real.logb 2 (bimaModulationOrder M : ℝ)) *
            Real.exp (1 / (ρ * σSq i)) * Real.cauchyExpIntegral (-(1 / (ρ * σSq i))) :=
  ⟨Finset.sum_nonneg fun i _ ↦ (bimaErgodicCapacity_sco_eq M hM hρ i (hσ i)).1,
    Finset.sum_congr rfl fun i _ ↦ (bimaErgodicCapacity_sco_eq M hM hρ i (hσ i)).2⟩

/-! ### Outage Probability Closed Forms and Conventional NOMA Benchmark -/

private lemma measureReal_eq_of_inter_Ici_eq {μ : Measure ℝ} (hsupp : μ (Set.Iio 0) = 0)
    {A B : Set ℝ} (hAB : ∀ γ : ℝ, 0 ≤ γ → (γ ∈ A ↔ γ ∈ B)) :
    μ.real A = μ.real B := by
  have hae : A =ᵐ[μ] B := by
    have h0 : ∀ᵐ γ ∂μ, 0 ≤ γ := by
      rw [ae_iff]
      have hset : {γ : ℝ | ¬ 0 ≤ γ} = Set.Iio 0 := by
        ext γ
        simp [Set.mem_Iio]
      rwa [hset]
    filter_upwards [h0] with γ hγ
    exact hAB γ hγ
  exact measureReal_congr hae

/-- For $\rho > 0$, modulation orders $M_j \ge 2$, and any atomless channel-gain probability
measure $\mu_\gamma$ supported on $[0, \infty)$, the BIMA outage probability of device $i$ equals
$\mathrm{cdf}\,\mu_\gamma(\phi_i)$ at `bimaOutageThreshold M ρ Rtarget i`. -/
theorem bimaOutageProb_eq_cdf {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j : Fin L, 2 ≤ M j) {ρ : ℝ}
    (hρ : 0 < ρ) (Rtarget : Fin L → ℝ) (μγ : Measure ℝ) [IsProbabilityMeasure μγ]
    [NullSingletonClass μγ] (hsupp : μγ (Set.Iio 0) = 0) (i : Fin L) :
    bimaOutageProb M ρ Rtarget μγ i = cdf μγ (bimaOutageThreshold M ρ Rtarget i) := by
  have hMi_pos : 0 < Real.logb 2 (M i : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by have := hM i; omega : 1 < M i))
  have hMbw_gt : 1 < (bimaModulationOrder M : ℝ) := by
    have hge : 2 ≤ bimaModulationOrder M := by
      rw [bimaModulationOrder_apply]
      calc 2 ≤ M i := hM i
        _ = M i * 1 := (mul_one _).symm
        _ ≤ M i * ∏ j ∈ Finset.univ.erase i, M j :=
            Nat.mul_le_mul_left _ (Finset.one_le_prod fun j _ ↦ by have := hM j; omega)
        _ = ∏ j : Fin L, M j := Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i)
    exact_mod_cast (by omega : 1 < bimaModulationOrder M)
  have hMbw_pos : 0 < Real.logb 2 (bimaModulationOrder M : ℝ) :=
    Real.logb_pos one_lt_two hMbw_gt
  have hs_pos : 0 < Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ) :=
    div_pos hMi_pos hMbw_pos
  have hout : bimaOutageProb M ρ Rtarget μγ i =
      μγ.real {γ : ℝ | bimaAchievableRate M (bimaSNR ρ γ) i < Rtarget i} := rfl
  have hrate : ∀ γ : ℝ, bimaAchievableRate M (bimaSNR ρ γ) i =
      (Real.logb 2 (M i : ℝ) / Real.logb 2 (bimaModulationOrder M : ℝ)) *
        Real.logb 2 (1 + ρ * γ) := fun γ ↦ by
    rw [bimaSNR_apply]
    rfl
  have hthr : bimaOutageThreshold M ρ Rtarget i =
      (1 / ρ) * ((2 : ℝ) ^ (Real.logb 2 (bimaModulationOrder M : ℝ) * Rtarget i /
        Real.logb 2 (M i : ℝ)) - 1) := rfl
  rw [hout]
  have h1 := measureReal_eq_of_inter_Ici_eq hsupp
    (A := {γ : ℝ | bimaAchievableRate M (bimaSNR ρ γ) i < Rtarget i})
    (B := Set.Iio (bimaOutageThreshold M ρ Rtarget i)) fun γ hγ ↦ by
      simp only [Set.mem_ofPred, Set.mem_Iio, hrate, hthr]
      have h1p : 0 < 1 + ρ * γ := by positivity
      rw [← lt_div_iff₀' hs_pos, div_div_eq_mul_div, mul_comm (Rtarget i),
        Real.logb_lt_iff_lt_rpow one_lt_two h1p]
      constructor <;> intro hlt
      · rw [one_div]
        exact (lt_inv_mul_iff₀ hρ).mpr (by linarith)
      · rw [one_div] at hlt
        have hlt' := (lt_inv_mul_iff₀ hρ).mp hlt
        linarith
  rw [h1, measureReal_congr (Iio_ae_eq_Iic' (measure_singleton _)), ← cdf_eq_real]

/-- Binomial double-sum expansion of the cumulative distribution function of
`icoGainMeasure L σSq i` on $[0, \infty)$ for $\sigma^2 > 0$. -/
theorem cdf_icoGainMeasure_eq (L : ℕ) {σSq : ℝ} (hσ : 0 < σSq) (i : Fin L) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    cdf (icoGainMeasure L σSq i) γ =
      ∑ j ∈ Finset.Icc (L - i.1) L, ∑ p ∈ Finset.range (L - j + 1),
        (Nat.choose L j : ℝ) * (Nat.choose (L - j) p : ℝ) * (-1 : ℝ) ^ p *
          (1 - Real.exp (-(γ / σSq))) ^ (j + p) := by
  have hr : 0 < 1 / σSq := one_div_pos.mpr hσ
  have _ : IsProbabilityMeasure (expMeasure (1 / σSq)) := isProbabilityMeasure_expMeasure hr
  let k : Fin L := ⟨L - 1 - i.1, by omega⟩
  have hico : icoGainMeasure L σSq i =
      (Measure.pi fun _ : Fin L ↦ expMeasure (1 / σSq)).map (TauCeti.orderStatistic k) := rfl
  have hk1 : (k : ℕ) + 1 = L - i.1 := by dsimp [k]; omega
  rw [hico, TauCeti.Probability.cdf_map_orderStatistic_pi,
    hk1, cdf_expMeasure_eq hr]
  simp only [hγ, ↓reduceIte]
  have h1 : -(1 / σSq * γ) = -(γ / σSq) := by ring
  rw [h1]
  let F := 1 - Real.exp (-(γ / σSq))
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbin : (1 - F) ^ (L - j) =
      ∑ p ∈ Finset.range (L - j + 1), (Nat.choose (L - j) p : ℝ) * (-1 : ℝ) ^ p * F ^ p := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
    ring
  rw [hbin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [pow_add]
  ring

private lemma bimaOutageThreshold_nonneg {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j : Fin L, 2 ≤ M j)
    {ρ : ℝ} (hρ : 0 < ρ) {Rtarget : Fin L → ℝ} {i : Fin L} (hR : 0 ≤ Rtarget i) :
    0 ≤ bimaOutageThreshold M ρ Rtarget i := by
  change 0 ≤ (1 / ρ) * ((2 : ℝ) ^ (Real.logb 2 (bimaModulationOrder M : ℝ) * Rtarget i /
    Real.logb 2 (M i : ℝ)) - 1)
  have hMi : 0 ≤ Real.logb 2 (M i : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by have := hM i; omega : 1 ≤ M i))
  have hMbw : 0 ≤ Real.logb 2 (bimaModulationOrder M : ℝ) := by
    refine Real.logb_nonneg one_lt_two ?_
    rw [bimaModulationOrder_apply]
    exact_mod_cast Finset.one_le_prod fun j _ ↦ by have := hM j; omega
  have hexp_nn :
      0 ≤ Real.logb 2 (bimaModulationOrder M : ℝ) * Rtarget i / Real.logb 2 (M i : ℝ) :=
    div_nonneg (mul_nonneg hMbw hR) hMi
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^
      (Real.logb 2 (bimaModulationOrder M : ℝ) * Rtarget i / Real.logb 2 (M i : ℝ)) :=
    Real.one_le_rpow (by norm_num) hexp_nn
  exact mul_nonneg (one_div_pos.mpr hρ).le (sub_nonneg.mpr h2ge1)

/-- Closed-form BIMA outage probability of device $i$ under Instantaneous Channel Ordering (ICO)
for $\sigma^2 > 0$, $\rho > 0$, target rate $R_{\mathrm{target},i} \ge 0$, and $M_j \ge 2$. -/
theorem bimaOutageProb_ico_eq {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j : Fin L, 2 ≤ M j) {ρ σSq : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σSq) {Rtarget : Fin L → ℝ} (i : Fin L) (hR : 0 ≤ Rtarget i) :
    bimaOutageProb M ρ Rtarget (icoGainMeasure L σSq i) i =
      ∑ j ∈ Finset.Icc (L - i.1) L, ∑ p ∈ Finset.range (L - j + 1),
        (Nat.choose L j : ℝ) * (Nat.choose (L - j) p : ℝ) * (-1 : ℝ) ^ p *
          (1 - Real.exp (-(bimaOutageThreshold M ρ Rtarget i / σSq))) ^ (j + p) := by
  have hr : 0 < 1 / σSq := one_div_pos.mpr hσ
  have _ : IsProbabilityMeasure (expMeasure (1 / σSq)) := isProbabilityMeasure_expMeasure hr
  have _ : IsProbabilityMeasure (icoGainMeasure L σSq i) := by
    have hico : icoGainMeasure L σSq i =
        (Measure.pi fun _ : Fin L ↦ expMeasure (1 / σSq)).map
          (TauCeti.orderStatistic ⟨L - 1 - i.1, by omega⟩) := rfl
    rw [hico]
    exact (Measure.isProbabilityMeasure_map_iff
      (TauCeti.measurable_orderStatistic _).aemeasurable).mpr inferInstance
  have _ : NullSingletonClass (icoGainMeasure L σSq i) := by
    rw [icoGainMeasure_eq_withDensity L hσ i]; infer_instance
  have hsupp : icoGainMeasure L σSq i (Set.Iio 0) = 0 := by
    rw [icoGainMeasure_eq_withDensity L hσ i, withDensity_apply _ measurableSet_Iio]
    refine setLIntegral_eq_zero measurableSet_Iio fun γ hγ ↦ ?_
    simp [icoGainPDF_of_neg L σSq i hγ]
  rw [bimaOutageProb_eq_cdf hM hρ Rtarget (icoGainMeasure L σSq i) hsupp i,
    cdf_icoGainMeasure_eq L hσ i (bimaOutageThreshold_nonneg hM hρ hR)]

/-- Closed-form BIMA outage probability of device $i$ under Statistical Channel Ordering (SCO) for
$\sigma_i^2 > 0$, $\rho > 0$, target rate $R_{\mathrm{target},i} \ge 0$, and $M_j \ge 2$. -/
theorem bimaOutageProb_sco_eq {L : ℕ} {M : Fin L → ℕ} (hM : ∀ j : Fin L, 2 ≤ M j) {ρ : ℝ}
    (hρ : 0 < ρ) {σSq : Fin L → ℝ} {Rtarget : Fin L → ℝ} (i : Fin L) (hσ : 0 < σSq i)
    (hR : 0 ≤ Rtarget i) :
    bimaOutageProb M ρ Rtarget (scoGainMeasure σSq i) i =
      1 - Real.exp (-(bimaOutageThreshold M ρ Rtarget i / σSq i)) := by
  have hr : 0 < 1 / σSq i := one_div_pos.mpr hσ
  have hsco : scoGainMeasure σSq i = expMeasure (1 / σSq i) := rfl
  have _ : IsProbabilityMeasure (scoGainMeasure σSq i) := by
    rw [hsco]
    exact isProbabilityMeasure_expMeasure hr
  have _ : NullSingletonClass (scoGainMeasure σSq i) := by
    rw [hsco]
    infer_instance
  have hsupp : scoGainMeasure σSq i (Set.Iio 0) = 0 := by
    rw [hsco, TauCeti.Probability.expMeasure_eq_withDensity,
      withDensity_apply _ measurableSet_Iio]
    exact lintegral_exponentialPDF_of_nonpos le_rfl
  have hφ := bimaOutageThreshold_nonneg hM hρ hR
  rw [bimaOutageProb_eq_cdf hM hρ Rtarget (scoGainMeasure σSq i) hsupp i, hsco,
    cdf_expMeasure_eq hr]
  simp only [hφ, ↓reduceIte]
  congr 2
  ring

/-- Equivalence between rate outage $R_i^{(\mathrm{conv})} < R_{\mathrm{target},i}$ and SINR outage
$\mathrm{SINR}_i^{(\mathrm{conv})} < 2^{R_{\mathrm{target},i}} - 1$ for conventional NOMA on any
channel-gain measure $\mu_\gamma$ supported on $[0, \infty)$. -/
theorem convOutageProb_eq_sinr_lt {L : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) {α δ : Fin L → ℝ}
    (hα : ∀ j : Fin L, 0 ≤ α j) (hδ : ∀ j : Fin L, 0 ≤ δ j) (Rtarget : Fin L → ℝ)
    (μγ : Measure ℝ) (hsupp : μγ (Set.Iio 0) = 0) (i : Fin L) :
    convOutageProb ρ α δ Rtarget μγ i =
      μγ.real {γ : ℝ | convSINR ρ α γ δ i < (2 : ℝ) ^ Rtarget i - 1} := by
  have hout : convOutageProb ρ α δ Rtarget μγ i =
      μγ.real {γ : ℝ | convAchievableRate ρ α γ δ i < Rtarget i} := rfl
  rw [hout]
  refine measureReal_eq_of_inter_Ici_eq hsupp fun γ hγ ↦ ?_
  have hrate : convAchievableRate ρ α γ δ i = Real.logb 2 (1 + convSINR ρ α γ δ i) := rfl
  simp only [Set.mem_ofPred, hrate]
  have hden :
      0 < ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j + ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1 := by
    have h1 : 0 ≤ ∑ j ∈ Finset.Ioi i, α j * δ j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hα j) (hδ j)
    have h2 : 0 ≤ ∑ p ∈ Finset.Iio i, α p := Finset.sum_nonneg fun p _ ↦ hα p
    positivity
  have hsinr_nn : 0 ≤ convSINR ρ α γ δ i := by
    have hsinr : convSINR ρ α γ δ i =
        ρ * α i * γ /
          (ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j +
            ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1) := rfl
    rw [hsinr]
    exact div_nonneg (mul_nonneg (mul_nonneg hρ (hα i)) hγ) hden.le
  rw [Real.logb_lt_iff_lt_rpow one_lt_two (by linarith)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Piecewise closed-form outage probability of device $i$ in conventional NOMA for $\rho > 0$,
$\alpha_j \ge 0$, $\delta_j \ge 0$, $R_{\mathrm{target},i} > 0$, and any atomless probability
measure $\mu_\gamma$ supported on $[0, \infty)$: letting $\eta_i = 2^{R_{\mathrm{target},i}} - 1$
and $I_i = \sum_{j > i} \alpha_j \delta_j + \sum_{p < i} \alpha_p$, the outage probability equals
$\mathrm{cdf}\,\mu_\gamma(\eta_i / (\rho(\alpha_i - \eta_i I_i)))$ when $\eta_i I_i < \alpha_i$ and
$1$ when $\alpha_i \le \eta_i I_i$. -/
theorem convOutageProb_eq {L : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {α δ : Fin L → ℝ}
    (hα : ∀ j : Fin L, 0 ≤ α j) (hδ : ∀ j : Fin L, 0 ≤ δ j) {Rtarget : Fin L → ℝ}
    (μγ : Measure ℝ) [IsProbabilityMeasure μγ] [NullSingletonClass μγ]
    (hsupp : μγ (Set.Iio 0) = 0) (i : Fin L) (hR : 0 < Rtarget i) :
    let η := (2 : ℝ) ^ Rtarget i - 1
    let Ii := (∑ j ∈ Finset.Ioi i, α j * δ j) + ∑ p ∈ Finset.Iio i, α p
    convOutageProb ρ α δ Rtarget μγ i =
      if η * Ii < α i then cdf μγ (η / (ρ * (α i - η * Ii))) else 1 := by
  intro η Ii
  have hη : 0 < η := by
    dsimp [η]
    linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hR]
  have hIi_nn : 0 ≤ Ii := add_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hα j) (hδ j))
    (Finset.sum_nonneg fun p _ ↦ hα p)
  rw [convOutageProb_eq_sinr_lt hρ.le hα hδ Rtarget μγ hsupp i]
  split_ifs with hlt
  · have hpos : 0 < ρ * (α i - η * Ii) := mul_pos hρ (sub_pos.mpr hlt)
    have h1 := measureReal_eq_of_inter_Ici_eq hsupp
      (A := {γ : ℝ | convSINR ρ α γ δ i < η})
      (B := Set.Iio (η / (ρ * (α i - η * Ii)))) fun γ hγ ↦ by
        have hsinr : convSINR ρ α γ δ i =
            ρ * α i * γ /
              (ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j +
                ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1) := rfl
        simp only [Set.mem_ofPred, Set.mem_Iio, hsinr]
        have hden : 0 < ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j +
            ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1 := by
          have : ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j +
              ρ * γ * ∑ p ∈ Finset.Iio i, α p = ρ * γ * Ii := by dsimp [Ii]; ring
          rw [this]; positivity
        rw [div_lt_iff₀ hden, lt_div_iff₀' hpos]
        constructor <;> intro h
        · nlinarith [show ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j +
            ρ * γ * ∑ p ∈ Finset.Iio i, α p = ρ * γ * Ii by dsimp [Ii]; ring]
        · nlinarith [show ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j +
            ρ * γ * ∑ p ∈ Finset.Iio i, α p = ρ * γ * Ii by dsimp [Ii]; ring]
    rw [h1, measureReal_congr (Iio_ae_eq_Iic' (measure_singleton _)), ← cdf_eq_real]
  · have hle : α i ≤ η * Ii := not_lt.mp hlt
    have h1 := measureReal_eq_of_inter_Ici_eq hsupp
      (A := {γ : ℝ | convSINR ρ α γ δ i < η}) (B := Set.univ) fun γ hγ ↦ by
        have hsinr : convSINR ρ α γ δ i =
            ρ * α i * γ /
              (ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j +
                ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1) := rfl
        simp only [Set.mem_ofPred, Set.mem_univ, iff_true, hsinr]
        have hsum_eq : ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j +
            ρ * γ * ∑ p ∈ Finset.Iio i, α p = ρ * γ * Ii := by dsimp [Ii]; ring
        have hden : 0 < ρ * γ * ∑ j ∈ Finset.Ioi i, α j * δ j +
            ρ * γ * ∑ p ∈ Finset.Iio i, α p + 1 := by rw [hsum_eq]; positivity
        rw [div_lt_iff₀ hden, hsum_eq]
        have hmul : ρ * α i * γ ≤ ρ * (η * Ii) * γ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hρ.le) hγ
        linarith
    rw [h1, probReal_univ]

/-- Concrete three-device $16$-QAM witness $\alpha = (0.0012, 0.0588, 0.9400)$ with unit-variance
Rayleigh SCO fading ($\mu_\gamma = \mathrm{Exp}(1)$), $\delta = 0$, $\rho = 1$, and target rate
$R_{\mathrm{target},i} = 16 / 3$ satisfying `ValidPowerAllocation`, for which user $3$ suffers
certain outage (`convOutageProb = 1`) while the unbranched expression
$\mathrm{cdf}\,\mu_\gamma(\eta_3 \gamma / (\rho (\alpha_3 - \eta_3 (\alpha_1 + \alpha_2))))$
evaluates to $0$ for every $\gamma \ge 0$. -/
theorem convOutageProb_eq34_counterexample :
    let M : Fin 3 → ℕ := ![16, 16, 16]
    let α : Fin 3 → ℝ := ![12 / 10000, 588 / 10000, 9400 / 10000]
    let δ : Fin 3 → ℝ := 0
    let Rtarget : Fin 3 → ℝ := fun _ ↦ 16 / 3
    let σSq : Fin 3 → ℝ := fun _ ↦ 1
    let i₃ : Fin 3 := ⟨2, by omega⟩
    let μγ : Measure ℝ := scoGainMeasure σSq i₃
    let η₃ : ℝ := (2 : ℝ) ^ Rtarget i₃ - 1
    let I₃ : ℝ := (∑ j ∈ Finset.Ioi i₃, α j * δ j) + ∑ p ∈ Finset.Iio i₃, α p
    ValidPowerAllocation M α ∧
      convOutageProb 1 α δ Rtarget μγ i₃ = 1 ∧
      ∀ γ : ℝ, 0 ≤ γ → cdf μγ (η₃ * γ / (1 * (α i₃ - η₃ * I₃))) = 0 := by
  intro M α δ Rtarget σSq i₃ μγ η₃ I₃
  have hsqrt16 : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpa : ValidPowerAllocation M α := by
    refine ⟨fun i ↦ ?_, fun _ ↦ by norm_num [α], ?_⟩
    · fin_cases i
      · change ((M 0 : ℝ) - 1) *
          (∑ j ∈ Finset.Iio (0 : Fin 3),
            Real.sqrt (α j / ((M j : ℝ) - 1)) * (Real.sqrt (M j : ℝ) - 1)) ^ 2 < α 0
        have hI0 : Finset.Iio (0 : Fin 3) = ∅ := by decide
        rw [hI0, Finset.sum_empty]
        norm_num [α]
      · change ((M 1 : ℝ) - 1) *
          (∑ j ∈ Finset.Iio (1 : Fin 3),
            Real.sqrt (α j / ((M j : ℝ) - 1)) * (Real.sqrt (M j : ℝ) - 1)) ^ 2 < α 1
        have hI1 : Finset.Iio (1 : Fin 3) = {0} := by decide
        rw [hI1, Finset.sum_singleton]
        simp only [M, α, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, hsqrt16]
        rw [show (4 : ℝ) - 1 = 3 by norm_num, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12 / 10000 / (16 - 1))]
        norm_num
      · change ((M 2 : ℝ) - 1) *
          (∑ j ∈ Finset.Iio (2 : Fin 3),
            Real.sqrt (α j / ((M j : ℝ) - 1)) * (Real.sqrt (M j : ℝ) - 1)) ^ 2 < α 2
        have hI2 : Finset.Iio (2 : Fin 3) = {0, 1} := by decide
        rw [hI2, Finset.sum_pair (by decide)]
        have hα2 : α 2 = 9400 / 10000 := rfl
        have hM2 : M 2 = 16 := rfl
        rw [hα2, hM2]
        simp only [M, α, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, hsqrt16]
        have hs : Real.sqrt (588 / 10000 / (16 - 1)) = 7 * Real.sqrt (12 / 10000 / (16 - 1)) := by
          rw [show (588 : ℝ) / 10000 / (16 - 1) = 7 ^ 2 * (12 / 10000 / (16 - 1)) by norm_num,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        rw [hs, show Real.sqrt (12 / 10000 / (16 - 1)) * (4 - 1) +
            7 * Real.sqrt (12 / 10000 / (16 - 1)) * (4 - 1) =
            24 * Real.sqrt (12 / 10000 / (16 - 1)) by ring,
          mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
    · rw [Fin.sum_univ_three]
      norm_num [α]
  have hI₃_val : I₃ = 600 / 10000 := by
    have hIoi : Finset.Ioi i₃ = ∅ := by decide
    have hIio : Finset.Iio i₃ = {0, 1} := by decide
    dsimp [I₃]
    rw [hIoi, hIio, Finset.sum_empty, zero_add, Finset.sum_pair (by decide)]
    norm_num [α]
  have hη₃_gt : 31 < η₃ := by
    dsimp [η₃, Rtarget]
    have h32 : (32 : ℝ) < (2 : ℝ) ^ ((16 : ℝ) / 3) := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
    linarith
  have hden_neg : α i₃ - η₃ * I₃ < 0 := by
    have hα3 : α i₃ = 9400 / 10000 := by rfl
    rw [hα3, hI₃_val]
    linarith
  have hμγ : μγ = expMeasure (1 / σSq i₃) := rfl
  have : IsProbabilityMeasure μγ := by
    rw [hμγ]
    exact isProbabilityMeasure_expMeasure (by norm_num [σSq])
  have : NullSingletonClass μγ := by
    rw [hμγ]
    infer_instance
  have hsupp : μγ (Set.Iio 0) = 0 := by
    rw [hμγ, TauCeti.Probability.expMeasure_eq_withDensity,
      withDensity_apply _ measurableSet_Iio]
    exact lintegral_exponentialPDF_of_nonpos le_rfl
  have hα_nn : ∀ j : Fin 3, 0 ≤ α j := fun j ↦ by fin_cases j <;> norm_num [α]
  have hδ_nn : ∀ j : Fin 3, 0 ≤ δ j := fun _ ↦ le_rfl
  have hout : convOutageProb 1 α δ Rtarget μγ i₃ = 1 := by
    have h := convOutageProb_eq (Rtarget := Rtarget) (by norm_num : (0 : ℝ) < 1) hα_nn hδ_nn
      μγ hsupp i₃ (by norm_num [Rtarget])
    dsimp only at h
    rw [h]
    split_ifs with hlt
    · exfalso
      dsimp [η₃, I₃] at hden_neg
      linarith
    · rfl
  refine ⟨hpa, hout, fun γ hγ ↦ ?_⟩
  have harg_nonpos : η₃ * γ / (α i₃ - η₃ * I₃) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hγ) (by linarith)
  rw [one_mul, hμγ, cdf_expMeasure_eq (by norm_num [σSq])]
  rcases harg_nonpos.lt_or_eq with hlt | heq
  · simp [not_le.mpr hlt]
  · simp [heq]

end Papers.arxiv_2304_05599
