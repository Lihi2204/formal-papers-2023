module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saulo Queiroz, João P. Vilela, Edmundo
   Monteiro, "Computation-Limited Signals: A Channel Capacity Regime Constrained by
   Computational Complexity", arXiv:2310.05794 (v3), https://arxiv.org/abs/2310.05794v3, DOI:
   https://doi.org/10.1109/LCOMM.2024.3417711. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FastFourier.Basic
public import Papers.arxiv_2310_05794.Asymptotics
public import Papers.arxiv_2310_05794.Throughput
public import Papers.arxiv_2310_05794.CompLimited

/-!
# OFDM Parameters, Equitable Wi-Fi Case Study, and Comp-Limited OFDM Analysis

This module formalizes Section V ("Examples") of Queiroz, Vilela, and Monteiro,
*Computation-Limited Signals: A Channel Capacity Regime Constrained by Computational Complexity*
(`arXiv:2310.05794v3`), covering:

1. **Section V-A**: Common $N$-subcarrier OFDM parameters
   ($W = N \Delta f$, $T_{\mathrm{sym}} = 1/\Delta f$, $\log_2 M$ bits/subcarrier, frame bits
   $N \log_2 M$), the $N \log_2 N$ DFT instruction model $T_{\mathrm{DFT}}(N)$, and exact
   bridges to `PaperLib.NumericalAnalysis.FastFourier.Basic` (`Fourier.cooleyTukeyFFT1D`,
   `Fourier.cooleyTukeyFFT1D_eq_dft1D`, and `Fourier.cooleyTukeyFFT1DOps`).
2. **Section V-B**: Quantitative comparison
   between 64-subcarrier IEEE 802.11a and 512-subcarrier IEEE 802.11ac ($8\times$ classic rate
   gain, $12\times$ DFT complexity ratio and exact Cooley–Tukey operation ratio $6912/576 = 12$,
   minimum real-time processor rates $\mathcal{I}_{64} = 120$ and $\mathcal{I}_{512} = 1440$
   instructions/$\mu$s, and equitable SC throughput ratio $80 / (240/13) = 13/3 \approx 4.3$).
3. **Section V-C**: Uncoded OFDM linear maximum frame bits
   $B_{\max\text{-OFDM}}(N) = c N$, total OFDM complexity
   $T_{\mathrm{OFDM}}(N) = T_{\mathrm{DFT}}(N) + T_{\mathrm{aux}}(N)$ with $O(N)$ auxiliary
   stages, OFDM SC capacity both in reduced DFT-only form and with $T_{\mathrm{aux}} = O(N)$
   explicitly retained inside $T_{\mathrm{OFDM}}$, Theorem 1 characterizing when uncoded OFDM is
   comp-limited, and a joint intended-domain non-vacuity verification on IEEE 802.11 parameters.

## Main declarations

* `Papers.arxiv_2310_05794.ofdmBandwidth`, `Papers.arxiv_2310_05794.ofdmSymbolPeriod`,
  `Papers.arxiv_2310_05794.ofdmBitsPerSubcarrier`, `Papers.arxiv_2310_05794.ofdmFrameBits`,
  `Papers.arxiv_2310_05794.dftComplexity`: OFDM waveform parameters and DFT complexity model.
* `Papers.arxiv_2310_05794.cooleyTukeyFFT1DOps_cast_eq_mul_dftComplexity`,
  `Papers.arxiv_2310_05794.cooleyTukeyFFT1D_eq_dft1D_and_ops`,
  `Papers.arxiv_2310_05794.isLimitTheta_cooleyTukeyFFT1DOps_dftComplexity`:
  Bridges to `Fourier.cooleyTukeyFFT1D` and `Fourier.cooleyTukeyFFT1DOps`.
* `Papers.arxiv_2310_05794.wifi_classic_rate_gain`,
  `Papers.arxiv_2310_05794.wifi_dftComplexity_ratio`,
  `Papers.arxiv_2310_05794.wifi_cooleyTukeyFFT1DOps_ratio`,
  `Papers.arxiv_2310_05794.wifi80211ac_min_processor_rate`,
  `Papers.arxiv_2310_05794.wifi80211a_min_processor_rate`,
  `Papers.arxiv_2310_05794.wifi_equitable_scThroughput_gain`:
  IEEE 802.11a vs. IEEE 802.11ac case study identities.
* `Papers.arxiv_2310_05794.ofdmMaxBits`, `Papers.arxiv_2310_05794.ofdmTotalComplexity`,
  `Papers.arxiv_2310_05794.ofdmScCapacity`, `Papers.arxiv_2310_05794.ofdmTotalScCapacity`:
  OFDM maximum bits, total baseband complexity, and SC capacities.
* `Papers.arxiv_2310_05794.isCompLimited_ofdm_dftComplexity`,
  `Papers.arxiv_2310_05794.isCompLimited_ofdm_iff_not_linear`,
  `Papers.arxiv_2310_05794.isCompLimited_ofdmTotal_dftComplexity`,
  `Papers.arxiv_2310_05794.isCompLimited_ofdmTotal_of_isLimitBigOmega_dftComplexity`,
  `Papers.arxiv_2310_05794.not_isCompLimited_ofdmTotal_of_isLimitTheta_id`,
  `Papers.arxiv_2310_05794.isCompLimited_ofdmTotal_iff_not_linear`,
  `Papers.arxiv_2310_05794.isCompLimited_ofdmTotal_iff_not_isLimitBigO_id`:
  Comp-Limited OFDM Signal characterization in both reduced and full-complexity models.
* `Papers.arxiv_2310_05794.ofdm_intended_domain_nonvacuity`:
  Joint intended-domain verification on concrete IEEE 802.11 and Cooley–Tukey FFT parameters.

## Source correspondence

* `\label{sec:examples}`, `\label{subsec:parameters}`:
  `Papers.arxiv_2310_05794.ofdmBandwidth`,
  `Papers.arxiv_2310_05794.ofdmSymbolPeriod`,
  `Papers.arxiv_2310_05794.ofdmBitsPerSubcarrier`,
  `Papers.arxiv_2310_05794.ofdmFrameBits`,
  `Papers.arxiv_2310_05794.ofdmSymbolPeriod_mul_ofdmBandwidth`,
  `Papers.arxiv_2310_05794.dftComplexity`,
  `Papers.arxiv_2310_05794.dftComplexity_two_pow`,
  `Papers.arxiv_2310_05794.cooleyTukeyFFT1DOps_cast_eq_mul_dftComplexity`,
  `Papers.arxiv_2310_05794.cooleyTukeyFFT1D_eq_dft1D_and_ops`,
  `Papers.arxiv_2310_05794.isLimitTheta_cooleyTukeyFFT1DOps_dftComplexity`.
* `\label{subsec:fairwifi}`, `\label{fig:fftcomparison}`:
  `Papers.arxiv_2310_05794.wifi80211aSubcarriers`,
  `Papers.arxiv_2310_05794.wifi80211acSubcarriers`,
  `Papers.arxiv_2310_05794.wifiSymbolPeriodUs`,
  `Papers.arxiv_2310_05794.wifiEquitableProcessorRateUs`,
  `Papers.arxiv_2310_05794.wifi80211aMinProcessorRateUs`,
  `Papers.arxiv_2310_05794.wifi_classic_rate_80211a`,
  `Papers.arxiv_2310_05794.wifi_classic_rate_80211ac`,
  `Papers.arxiv_2310_05794.wifi_classic_rate_gain`,
  `Papers.arxiv_2310_05794.dftComplexity_wifi80211a`,
  `Papers.arxiv_2310_05794.dftComplexity_wifi80211ac`,
  `Papers.arxiv_2310_05794.wifi_dftComplexity_ratio`,
  `Papers.arxiv_2310_05794.cooleyTukeyFFT1DOps_wifi80211a`,
  `Papers.arxiv_2310_05794.cooleyTukeyFFT1DOps_wifi80211ac`,
  `Papers.arxiv_2310_05794.wifi_cooleyTukeyFFT1DOps_ratio`,
  `Papers.arxiv_2310_05794.wifi80211ac_min_processor_rate`,
  `Papers.arxiv_2310_05794.wifi80211a_min_processor_rate`,
  `Papers.arxiv_2310_05794.wifi_min_processor_rate_ratio`,
  `Papers.arxiv_2310_05794.wifi80211ac_compTime_equitable`,
  `Papers.arxiv_2310_05794.wifi80211a_compTime_equitable`,
  `Papers.arxiv_2310_05794.wifi80211ac_scThroughput_equitable`,
  `Papers.arxiv_2310_05794.wifi80211a_scThroughput_equitable`,
  `Papers.arxiv_2310_05794.wifi80211a_scThroughput_equitable_approx`,
  `Papers.arxiv_2310_05794.wifi_equitable_scThroughput_gain`,
  `Papers.arxiv_2310_05794.wifi_equitable_scThroughput_gain_approx`,
  `Papers.arxiv_2310_05794.wifi_equitable_scThroughput_gain_lt_half_classic`.
* `\label{th:complimitedofdm}`:
  `Papers.arxiv_2310_05794.ofdmMaxBits`,
  `Papers.arxiv_2310_05794.ofdmTotalComplexity`,
  `Papers.arxiv_2310_05794.ofdmScCapacity`,
  `Papers.arxiv_2310_05794.ofdmTotalScCapacity`,
  `Papers.arxiv_2310_05794.isLimitTheta_ofdmTotalComplexity_of_isLimitLittleO`,
  `Papers.arxiv_2310_05794.isLimitTheta_ofdmTotalComplexity_of_linear_aux`,
  `Papers.arxiv_2310_05794.isLimitTheta_ofdmTotalComplexity_of_isBigO_id`,
  `Papers.arxiv_2310_05794.isCompLimited_ofdm_dftComplexity`,
  `Papers.arxiv_2310_05794.isCompLimited_ofdm_of_isLimitBigOmega_dftComplexity`,
  `Papers.arxiv_2310_05794.not_isCompLimited_ofdm_of_isLimitTheta_id`,
  `Papers.arxiv_2310_05794.isCompLimited_ofdm_iff_not_linear`,
  `Papers.arxiv_2310_05794.isCompLimited_ofdmTotal_dftComplexity`,
  `Papers.arxiv_2310_05794.isCompLimited_ofdmTotal_of_isLimitBigOmega_dftComplexity`,
  `Papers.arxiv_2310_05794.not_isCompLimited_ofdmTotal_of_isLimitTheta_id`,
  `Papers.arxiv_2310_05794.isCompLimited_ofdmTotal_iff_not_linear`,
  `Papers.arxiv_2310_05794.isCompLimited_ofdmTotal_iff_not_isLimitBigO_id`,
  `Papers.arxiv_2310_05794.ofdm_intended_domain_nonvacuity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_05794

open Filter Asymptotics
open scoped Topology

/-! ### Section V-A: Common OFDM Parameters and FFT Complexity Bridge -/

section OfdmParameters

/-- The bandwidth $W = N \Delta f$ (in Hz) of an $N$-subcarrier OFDM signal with subcarrier
spacing $\Delta f$. -/
def ofdmBandwidth (N Δf : ℝ) : ℝ :=
  N * Δf

/-- Definitional unfolding of `ofdmBandwidth`. -/
@[grind =]
theorem ofdmBandwidth_def (N Δf : ℝ) :
    ofdmBandwidth N Δf = N * Δf := by
  rfl

/-- The symbol period $T_{\mathrm{sym}} = 1 / \Delta f$ (in seconds) of an OFDM signal with
subcarrier spacing $\Delta f$. -/
noncomputable def ofdmSymbolPeriod (Δf : ℝ) : ℝ :=
  1 / Δf

/-- Definitional unfolding of `ofdmSymbolPeriod`. -/
@[grind =]
theorem ofdmSymbolPeriod_def (Δf : ℝ) :
    ofdmSymbolPeriod Δf = 1 / Δf := by
  rfl

/-- The number of bits per subcarrier $\log_2 M$ for an $M$-point constellation diagram. -/
noncomputable def ofdmBitsPerSubcarrier (M : ℝ) : ℝ :=
  Real.logb 2 M

/-- Definitional unfolding of `ofdmBitsPerSubcarrier`. -/
@[grind =]
theorem ofdmBitsPerSubcarrier_def (M : ℝ) :
    ofdmBitsPerSubcarrier M = Real.logb 2 M := by
  rfl

/-- The total number of bits $N \log_2 M$ in an $N$-subcarrier OFDM frame with an $M$-point
constellation diagram. -/
noncomputable def ofdmFrameBits (M N : ℝ) : ℝ :=
  N * Real.logb 2 M

/-- Definitional unfolding of `ofdmFrameBits`. -/
@[grind =]
theorem ofdmFrameBits_def (M N : ℝ) :
    ofdmFrameBits M N = N * Real.logb 2 M := by
  rfl

/-- For a binary constellation ($M = 2$, i.e., $1$ bit per subcarrier), the total number of bits
in an $N$-subcarrier OFDM frame equals $N$. -/
@[simp, grind =]
theorem ofdmFrameBits_two (N : ℝ) :
    ofdmFrameBits 2 N = N := by
  rw [ofdmFrameBits_def, Real.logb_self_eq_one (by norm_num), mul_one]

/-- The product of the OFDM symbol period $1 / \Delta f$ and the OFDM bandwidth $N \Delta f$
equals the subcarrier count $N$ whenever $\Delta f \ne 0$. -/
theorem ofdmSymbolPeriod_mul_ofdmBandwidth (N : ℝ) {Δf : ℝ} (hΔf : Δf ≠ 0) :
    ofdmSymbolPeriod Δf * ofdmBandwidth N Δf = N := by
  rw [ofdmSymbolPeriod_def, ofdmBandwidth_def, one_div, inv_mul_eq_div,
    mul_div_cancel_right₀ N hΔf]

/-- The instruction count model $T_{\mathrm{DFT}}(N) = N \log_2 N$ for an $N$-point DFT
computation. -/
noncomputable def dftComplexity (N : ℝ) : ℝ :=
  N * Real.logb 2 N

/-- Definitional unfolding of `dftComplexity`. -/
@[grind =]
theorem dftComplexity_def (N : ℝ) :
    dftComplexity N = N * Real.logb 2 N := by
  rfl

/-- Evaluation of the $N$-point DFT instruction count at a power of two $N = 2^k$:
$T_{\mathrm{DFT}}(2^k) = 2^k \cdot k$. -/
theorem dftComplexity_two_pow (k : ℕ) :
    dftComplexity ((2 : ℝ) ^ k) = (2 : ℝ) ^ k * k := by
  rw [dftComplexity_def, ← Real.rpow_natCast 2 k, Real.logb_rpow (by norm_num) (by norm_num)]

private lemma tendsto_logb_two_atTop :
    Filter.Tendsto (Real.logb 2) Filter.atTop Filter.atTop :=
  Filter.Tendsto.atTop_div_const (Real.log_pos one_lt_two) Real.tendsto_log_atTop

/-- The $N$-point DFT instruction count $T_{\mathrm{DFT}}(N) = N \log_2 N$ is strictly positive for
all $N > 1$. -/
theorem dftComplexity_pos {N : ℝ} (hN : 1 < N) :
    0 < dftComplexity N := by
  rw [dftComplexity_def]
  exact mul_pos (zero_lt_one.trans hN) (Real.logb_pos one_lt_two hN)

/-- The $N$-point DFT instruction count $T_{\mathrm{DFT}}(N) = N \log_2 N$ diverges to $\infty$ as
$N \to \infty$. -/
theorem tendsto_dftComplexity_atTop :
    Filter.Tendsto dftComplexity Filter.atTop Filter.atTop :=
  tendsto_id.atTop_mul_atTop₀ tendsto_logb_two_atTop

/-- The $N \log_2 N$ DFT instruction count grows strictly faster than linear time:
$T_{\mathrm{DFT}}(N) = \omega(N)$ as $N \to \infty$. -/
theorem isLimitLittleOmega_dftComplexity_id :
    IsLimitLittleOmega Filter.atTop dftComplexity id := by
  rw [isLimitLittleOmega_iff]
  have heq : Real.logb 2 =ᶠ[Filter.atTop] fun N ↦ dftComplexity N / id N :=
    (eventually_ne_atTop (0 : ℝ)).mono fun N hN ↦ by
      dsimp only
      rw [dftComplexity_def, id, mul_div_cancel_left₀ _ hN]
  exact tendsto_logb_two_atTop.congr' heq

/-- As $N \to \infty$, the normalized ratio $N / (N \log_2 N)$ converges to $0$. -/
theorem tendsto_div_dftComplexity_zero :
    Filter.Tendsto (fun N : ℝ ↦ N / dftComplexity N) Filter.atTop (nhds 0) :=
  (isLimitLittleO_iff Filter.atTop id dftComplexity).mp
    isLimitLittleOmega_dftComplexity_id.isLimitLittleO_symm

/-- Exact proportionality between the radix-2 Cooley–Tukey FFT complex arithmetic operation count
`Fourier.cooleyTukeyFFT1DOps L` and `dftComplexity ((2 : ℝ) ^ L)`:
`cooleyTukeyFFT1DOps L = (3 / 2) * T_DFT(2^L)` for every `L : ℕ`. -/
theorem cooleyTukeyFFT1DOps_cast_eq_mul_dftComplexity (L : ℕ) :
    (Fourier.cooleyTukeyFFT1DOps L : ℝ) = (3 / 2 : ℝ) * dftComplexity ((2 : ℝ) ^ L) := by
  have hnat : (2 * Fourier.cooleyTukeyFFT1DOps L : ℝ) = (3 * L * 2 ^ L : ℕ) := by
    exact_mod_cast Fourier.cooleyTukeyFFT1DOps_eq L
  push_cast at hnat
  rw [dftComplexity_two_pow]
  linarith

/-- Combined semantic and complexity bridge to `PaperLib.NumericalAnalysis.FastFourier.Basic`:
for any radix-2 level `L : ℕ` and input `x : Fin (2 ^ L) → ℂ`, `Fourier.cooleyTukeyFFT1D L x`
computes `Fourier.dft1D (2 ^ L) x` identically, with exact operation count `(3 / 2) * T_DFT(2^L)`
bounded by `3 * 2 ^ L * L`. -/
theorem cooleyTukeyFFT1D_eq_dft1D_and_ops (L : ℕ) (x : Fin (2 ^ L) → ℂ) :
    Fourier.cooleyTukeyFFT1D L x = Fourier.dft1D (2 ^ L) x ∧
      (Fourier.cooleyTukeyFFT1DOps L : ℝ) = (3 / 2 : ℝ) * dftComplexity ((2 : ℝ) ^ L) ∧
      Fourier.cooleyTukeyFFT1DOps L ≤ 3 * 2 ^ L * L :=
  ⟨Fourier.cooleyTukeyFFT1D_eq_dft1D L x,
    cooleyTukeyFFT1DOps_cast_eq_mul_dftComplexity L,
    Fourier.cooleyTukeyFFT1DOps_le L⟩

/-- Asymptotically as $L \to \infty$, the radix-2 Cooley–Tukey FFT operation count has the exact
same order of growth $\Theta(N \log_2 N)$ as `dftComplexity (2 ^ L)` with ratio limit $3 / 2$. -/
theorem isLimitTheta_cooleyTukeyFFT1DOps_dftComplexity :
    IsLimitTheta Filter.atTop (fun L : ℕ ↦ (Fourier.cooleyTukeyFFT1DOps L : ℝ))
      (fun L : ℕ ↦ dftComplexity ((2 : ℝ) ^ L)) := by
  rw [isLimitTheta_iff]
  refine ⟨3 / 2, by norm_num, ?_⟩
  have heq : (fun _ : ℕ ↦ (3 / 2 : ℝ)) =ᶠ[Filter.atTop]
      fun L ↦ (Fourier.cooleyTukeyFFT1DOps L : ℝ) / dftComplexity ((2 : ℝ) ^ L) := by
    refine (eventually_ge_atTop 1).mono fun L hL ↦ ?_
    dsimp only
    rw [cooleyTukeyFFT1DOps_cast_eq_mul_dftComplexity]
    have hdft_ne : dftComplexity ((2 : ℝ) ^ L) ≠ 0 := by
      rw [dftComplexity_two_pow]
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hL)
      exact (mul_pos (pow_pos two_pos L) hLpos).ne'
    exact (mul_div_cancel_right₀ (3 / 2 : ℝ) hdft_ne).symm
  exact tendsto_const_nhds.congr' heq

/-- Mathlib `Asymptotics.IsTheta` bridge between `Fourier.cooleyTukeyFFT1DOps L` and
`dftComplexity ((2 : ℝ) ^ L)` as $L \to \infty$. -/
theorem isTheta_cooleyTukeyFFT1DOps_dftComplexity :
    (fun L : ℕ ↦ (Fourier.cooleyTukeyFFT1DOps L : ℝ)) =Θ[Filter.atTop]
      fun L : ℕ ↦ dftComplexity ((2 : ℝ) ^ L) := by
  have hdft_ne : ∀ᶠ L : ℕ in Filter.atTop, dftComplexity ((2 : ℝ) ^ L) ≠ 0 :=
    (eventually_ge_atTop 1).mono fun L hL ↦ by
      rw [dftComplexity_two_pow]
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hL)
      exact (mul_pos (pow_pos two_pos L) hLpos).ne'
  exact isLimitTheta_cooleyTukeyFFT1DOps_dftComplexity.isTheta hdft_ne

end OfdmParameters

/-! ### Section V-B: Fairer Wi-Fi Data Rate Comparison (IEEE 802.11a vs. IEEE 802.11ac) -/

section WifiCaseStudy

/-- The number of OFDM subcarriers $N = 64$ in the legacy IEEE 802.11a standard. -/
def wifi80211aSubcarriers : ℝ :=
  64

/-- Definitional unfolding of `wifi80211aSubcarriers`. -/
@[grind =]
theorem wifi80211aSubcarriers_def : wifi80211aSubcarriers = 64 := by
  rfl

/-- The number of OFDM subcarriers $N = 512$ in the IEEE 802.11ac standard. -/
def wifi80211acSubcarriers : ℝ :=
  512

/-- Definitional unfolding of `wifi80211acSubcarriers`. -/
@[grind =]
theorem wifi80211acSubcarriers_def : wifi80211acSubcarriers = 512 := by
  rfl

/-- The OFDM symbol period $T_{\mathrm{sym}} = 3.2\ \mu\mathrm{s} = 16 / 5\ \mu\mathrm{s}$
(excluding cyclic prefix) shared by the IEEE 802.11a and IEEE 802.11ac configurations. -/
noncomputable def wifiSymbolPeriodUs : ℝ :=
  16 / 5

/-- Definitional unfolding of `wifiSymbolPeriodUs`. -/
@[grind =]
theorem wifiSymbolPeriodUs_def : wifiSymbolPeriodUs = 16 / 5 := by
  rfl

/-- The minimum processor performance $\mathcal{I}_{512} = 1440$ instructions per microsecond
required for real-time 512-point DFT execution within $T_{\mathrm{sym}} = 3.2\ \mu\mathrm{s}$,
also used as the common benchmark instruction rate in the equitable comparison. -/
def wifiEquitableProcessorRateUs : ℝ :=
  1440

/-- Definitional unfolding of `wifiEquitableProcessorRateUs`. -/
@[grind =]
theorem wifiEquitableProcessorRateUs_def : wifiEquitableProcessorRateUs = 1440 := by
  rfl

/-- The minimum processor performance $\mathcal{I}_{64} = 120$ instructions per microsecond
required for real-time 64-point DFT execution within $T_{\mathrm{sym}} = 3.2\ \mu\mathrm{s}$. -/
def wifi80211aMinProcessorRateUs : ℝ :=
  120

/-- Definitional unfolding of `wifi80211aMinProcessorRateUs`. -/
@[grind =]
theorem wifi80211aMinProcessorRateUs_def : wifi80211aMinProcessorRateUs = 120 := by
  rfl

/-- Classic uncoded data rate $N / T_{\mathrm{sym}} = 64 / 3.2 = 20$ bits per microsecond for the
64-subcarrier IEEE 802.11a configuration. -/
theorem wifi_classic_rate_80211a :
    wifi80211aSubcarriers / wifiSymbolPeriodUs = 20 := by
  rw [wifi80211aSubcarriers_def, wifiSymbolPeriodUs_def]
  norm_num

/-- Classic uncoded data rate $N / T_{\mathrm{sym}} = 512 / 3.2 = 160$ bits per microsecond for
the 512-subcarrier IEEE 802.11ac configuration. -/
theorem wifi_classic_rate_80211ac :
    wifi80211acSubcarriers / wifiSymbolPeriodUs = 160 := by
  rw [wifi80211acSubcarriers_def, wifiSymbolPeriodUs_def]
  norm_num

/-- Widening the OFDM subcarrier count from $N = 64$ (IEEE 802.11a) to $N = 512$ (IEEE 802.11ac)
at fixed symbol period $T_{\mathrm{sym}} = 3.2\ \mu\mathrm{s}$ yields an $8\times$ gain in the
classic data rate formula. -/
theorem wifi_classic_rate_gain :
    (wifi80211acSubcarriers / wifiSymbolPeriodUs) /
      (wifi80211aSubcarriers / wifiSymbolPeriodUs) = 8 := by
  rw [wifi_classic_rate_80211ac, wifi_classic_rate_80211a]
  norm_num

/-- The 64-point DFT instruction count for IEEE 802.11a is
$T_{\mathrm{DFT}}(64) = 64 \log_2 64 = 384$ instructions. -/
theorem dftComplexity_wifi80211a :
    dftComplexity wifi80211aSubcarriers = 384 := by
  have h64 : wifi80211aSubcarriers = (2 : ℝ) ^ (6 : ℕ) := by
    rw [wifi80211aSubcarriers_def]
    norm_num
  rw [h64, dftComplexity_two_pow]
  norm_num

/-- The 512-point DFT instruction count for IEEE 802.11ac is
$T_{\mathrm{DFT}}(512) = 512 \log_2 512 = 4608$ instructions. -/
theorem dftComplexity_wifi80211ac :
    dftComplexity wifi80211acSubcarriers = 4608 := by
  have h512 : wifi80211acSubcarriers = (2 : ℝ) ^ (9 : ℕ) := by
    rw [wifi80211acSubcarriers_def]
    norm_num
  rw [h512, dftComplexity_two_pow]
  norm_num

/-- Increasing the subcarrier count from $N = 64$ to $N = 512$ causes a $12\times$ increase in
DFT time complexity: $T_{\mathrm{DFT}}(512) / T_{\mathrm{DFT}}(64) = 12$. -/
theorem wifi_dftComplexity_ratio :
    dftComplexity wifi80211acSubcarriers / dftComplexity wifi80211aSubcarriers = 12 := by
  rw [dftComplexity_wifi80211ac, dftComplexity_wifi80211a]
  norm_num

/-- Exact radix-2 Cooley–Tukey FFT complex arithmetic operation count for 64-point IEEE 802.11a
($2^6 = 64$): `Fourier.cooleyTukeyFFT1DOps 6 = 576`. -/
theorem cooleyTukeyFFT1DOps_wifi80211a :
    Fourier.cooleyTukeyFFT1DOps 6 = 576 := by
  have h := Fourier.cooleyTukeyFFT1DOps_eq 6
  omega

/-- Exact radix-2 Cooley–Tukey FFT complex arithmetic operation count for 512-point IEEE 802.11ac
($2^9 = 512$): `Fourier.cooleyTukeyFFT1DOps 9 = 6912`. -/
theorem cooleyTukeyFFT1DOps_wifi80211ac :
    Fourier.cooleyTukeyFFT1DOps 9 = 6912 := by
  have h := Fourier.cooleyTukeyFFT1DOps_eq 9
  omega

/-- The verified radix-2 Cooley–Tukey FFT complex arithmetic operation count increases by the exact
same factor of $12\times$ from 64-point IEEE 802.11a to 512-point IEEE 802.11ac
($6912 / 576 = 12$). -/
theorem wifi_cooleyTukeyFFT1DOps_ratio :
    (Fourier.cooleyTukeyFFT1DOps 9 : ℝ) / (Fourier.cooleyTukeyFFT1DOps 6 : ℝ) = 12 := by
  rw [cooleyTukeyFFT1DOps_wifi80211ac, cooleyTukeyFFT1DOps_wifi80211a]
  norm_num

/-- The minimum processor instruction rate required to compute a 512-point DFT within the
symbol duration $T_{\mathrm{sym}} = 3.2\ \mu\mathrm{s}$ is
$\mathcal{I}_{512} = T_{\mathrm{DFT}}(512) / 3.2 = 1440$ instructions per microsecond. -/
theorem wifi80211ac_min_processor_rate :
    dftComplexity wifi80211acSubcarriers / wifiSymbolPeriodUs =
      wifiEquitableProcessorRateUs := by
  rw [dftComplexity_wifi80211ac, wifiSymbolPeriodUs_def, wifiEquitableProcessorRateUs_def]
  norm_num

/-- The minimum processor instruction rate required to compute a 64-point DFT within the
symbol duration $T_{\mathrm{sym}} = 3.2\ \mu\mathrm{s}$ is
$\mathcal{I}_{64} = T_{\mathrm{DFT}}(64) / 3.2 = 120$ instructions per microsecond. -/
theorem wifi80211a_min_processor_rate :
    dftComplexity wifi80211aSubcarriers / wifiSymbolPeriodUs =
      wifi80211aMinProcessorRateUs := by
  rw [dftComplexity_wifi80211a, wifiSymbolPeriodUs_def, wifi80211aMinProcessorRateUs_def]
  norm_num

/-- The minimum required processor instruction rate for 512-point IEEE 802.11ac is $12\times$
that of 64-point IEEE 802.11a ($\mathcal{I}_{512} / \mathcal{I}_{64} = 1440 / 120 = 12$). -/
theorem wifi_min_processor_rate_ratio :
    wifiEquitableProcessorRateUs / wifi80211aMinProcessorRateUs = 12 := by
  rw [wifiEquitableProcessorRateUs_def, wifi80211aMinProcessorRateUs_def]
  norm_num

/-- Under the equitable processor instruction rate $\mathcal{I} = 1440$ instructions per
microsecond, the 512-point DFT runtime is $T_{\mathrm{comp}}(512) = 4608 / 1440 = 16 / 5 = 3.2$
microseconds. -/
theorem wifi80211ac_compTime_equitable :
    compTime dftComplexity wifiEquitableProcessorRateUs wifi80211acSubcarriers = 16 / 5 := by
  rw [compTime_def, dftComplexity_wifi80211ac, wifiEquitableProcessorRateUs_def]
  norm_num

/-- Under the equitable processor instruction rate $\mathcal{I} = 1440$ instructions per
microsecond, the 64-point DFT runtime is $T_{\mathrm{comp}}(64) = 384 / 1440 = 4 / 15 \approx
0.2667$ microseconds. -/
theorem wifi80211a_compTime_equitable :
    compTime dftComplexity wifiEquitableProcessorRateUs wifi80211aSubcarriers = 4 / 15 := by
  rw [compTime_def, dftComplexity_wifi80211a, wifiEquitableProcessorRateUs_def]
  norm_num

/-- Under the equitable processor instruction rate $\mathcal{I}_{512} = 1440$ instructions per
microsecond, the spectro-computational throughput of the 512-point IEEE 802.11ac signal is
$SC_R(512) = 512 / (3.2 + 3.2) = 512 / 6.4 = 80$ bits per microsecond. -/
theorem wifi80211ac_scThroughput_equitable :
    scThroughput id dftComplexity wifiEquitableProcessorRateUs wifiSymbolPeriodUs
      wifi80211acSubcarriers = 80 := by
  rw [scThroughput_def, wifi80211ac_compTime_equitable, wifi80211acSubcarriers_def,
    wifiSymbolPeriodUs_def, id]
  norm_num

/-- Under the equitable processor instruction rate $\mathcal{I}_{64} = 1440$ instructions per
microsecond, the exact spectro-computational throughput of the 64-point IEEE 802.11a signal is
$SC_R(64) = 64 / (4 / 15 + 16 / 5) = 240 / 13 \approx 18.46$ bits per microsecond. -/
theorem wifi80211a_scThroughput_equitable :
    scThroughput id dftComplexity wifiEquitableProcessorRateUs wifiSymbolPeriodUs
      wifi80211aSubcarriers = 240 / 13 := by
  rw [scThroughput_def, wifi80211a_compTime_equitable, wifi80211aSubcarriers_def,
    wifiSymbolPeriodUs_def, id]
  norm_num

/-- The exact equitable spectro-computational throughput $SC_R(64) = 240 / 13$ of the 64-point
signal agrees with the two-decimal value $18.46$ bits per microsecond to within $1 / 500$. -/
theorem wifi80211a_scThroughput_equitable_approx :
    |scThroughput id dftComplexity wifiEquitableProcessorRateUs wifiSymbolPeriodUs
      wifi80211aSubcarriers - 1846 / 100| < 1 / 500 := by
  rw [wifi80211a_scThroughput_equitable]
  norm_num

/-- Under equitable computational resources ($\mathcal{I}_{64} = \mathcal{I}_{512} = 1440$
instructions per microsecond), the spectro-computational throughput ratio between the 512-point
and 64-point signals is $SC_R(512) / SC_R(64) = 80 / (240 / 13) = 13 / 3 \approx 4.33$. -/
theorem wifi_equitable_scThroughput_gain :
    scThroughput id dftComplexity wifiEquitableProcessorRateUs wifiSymbolPeriodUs
      wifi80211acSubcarriers /
    scThroughput id dftComplexity wifiEquitableProcessorRateUs wifiSymbolPeriodUs
      wifi80211aSubcarriers = 13 / 3 := by
  rw [wifi80211ac_scThroughput_equitable, wifi80211a_scThroughput_equitable]
  norm_num

/-- The equitable spectro-computational throughput gain $SC_R(512) / SC_R(64) = 13 / 3$ agrees
with the one-decimal value $4.3$ to within $1 / 25$. -/
theorem wifi_equitable_scThroughput_gain_approx :
    |scThroughput id dftComplexity wifiEquitableProcessorRateUs wifiSymbolPeriodUs
      wifi80211acSubcarriers /
    scThroughput id dftComplexity wifiEquitableProcessorRateUs wifiSymbolPeriodUs
      wifi80211aSubcarriers - 43 / 10| < 1 / 25 := by
  rw [wifi_equitable_scThroughput_gain]
  norm_num

/-- Under equitable computational resources, the spectro-computational throughput gain
$SC_R(512) / SC_R(64) = 13 / 3$ is strictly less than $8 / 2 + 1 / 2$ (nearly half of the
classic $8\times$ data rate gain). -/
theorem wifi_equitable_scThroughput_gain_lt_half_classic :
    scThroughput id dftComplexity wifiEquitableProcessorRateUs wifiSymbolPeriodUs
      wifi80211acSubcarriers /
    scThroughput id dftComplexity wifiEquitableProcessorRateUs wifiSymbolPeriodUs
      wifi80211aSubcarriers < 8 / 2 + 1 / 2 := by
  rw [wifi_equitable_scThroughput_gain]
  norm_num

end WifiCaseStudy

/-! ### Section V-C: Is OFDM a Comp-Limited Signal? -/

section OfdmCompLimited

/-- Maximum number of bits $B_{\max\text{-OFDM}}(N) = c N$ in an $N$-subcarrier OFDM frame in the
fixed-SNR regime with $c > 0$ bits per subcarrier. -/
def ofdmMaxBits (c N : ℝ) : ℝ :=
  c * N

/-- Definitional unfolding of `ofdmMaxBits`. -/
@[grind =]
theorem ofdmMaxBits_def (c N : ℝ) :
    ofdmMaxBits c N = c * N := by
  rfl

/-- At $c = 1$ bit per subcarrier (normalized binary constellation $M = 2$), `ofdmMaxBits 1 N`
evaluates to $N$. -/
@[simp, grind =]
theorem ofdmMaxBits_one (N : ℝ) :
    ofdmMaxBits 1 N = N := by
  rw [ofdmMaxBits_def, one_mul]

/-- Unapplied identity `ofdmMaxBits 1 = id`. -/
theorem ofdmMaxBits_one_eq_id :
    ofdmMaxBits 1 = id := by
  funext N
  rw [ofdmMaxBits_one, id]

/-- For an $M$-point constellation diagram, the OFDM frame bit count $N \log_2 M$ equals
`ofdmMaxBits (Real.logb 2 M) N`. -/
theorem ofdmFrameBits_eq_ofdmMaxBits (M N : ℝ) :
    ofdmFrameBits M N = ofdmMaxBits (Real.logb 2 M) N := by
  rw [ofdmFrameBits_def, ofdmMaxBits_def, mul_comm]

/-- For constant subcarrier spacing $\Delta f \neq 0$, the linear OFDM frame bit count
$B_{\max\text{-OFDM}}(N) = c N$ coincides with the fixed-SNR channel bit count
$B_{\max}(W) = (c / \Delta f) W$ at the OFDM bandwidth $W = N \Delta f$. -/
theorem ofdmMaxBits_eq_fixedSnrMaxBits_ofdmBandwidth (c Δf N : ℝ) (hΔf : Δf ≠ 0) :
    ofdmMaxBits c N = fixedSnrMaxBits (c / Δf) (ofdmBandwidth N Δf) := by
  rw [ofdmMaxBits_def, fixedSnrMaxBits_def, ofdmBandwidth_def,
    div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hΔf]

/-- For $c > 0$, the OFDM maximum bit count satisfies $B_{\max\text{-OFDM}}(N) = \Theta(N)$ as
$N \to \infty$. -/
theorem isLimitTheta_ofdmMaxBits_id {c : ℝ} (hc : 0 < c) :
    IsLimitTheta Filter.atTop (ofdmMaxBits c) id := by
  rw [isLimitTheta_iff]
  refine ⟨c, hc, ?_⟩
  have heq : (fun _ : ℝ ↦ c) =ᶠ[Filter.atTop] fun N ↦ ofdmMaxBits c N / id N :=
    (eventually_ne_atTop (0 : ℝ)).mono fun N hN ↦ by
      dsimp only
      rw [ofdmMaxBits_def, id, mul_div_cancel_right₀ c hN]
  exact tendsto_const_nhds.congr' heq

/-- Overall uncoded OFDM time complexity $T_{\mathrm{OFDM}}(N) = T_{\mathrm{DFT}}(N) +
T_{\mathrm{aux}}(N)$, decomposed into the (I)DFT complexity $T_{\mathrm{DFT}}(N)$ and the sum
$T_{\mathrm{aux}}(N)$ of all remaining auxiliary baseband procedures (mapping/demapping, cyclic
prefix addition/deletion, pilot signal detection, and equalization). -/
def ofdmTotalComplexity (T_dft T_aux : ℝ → ℝ) (N : ℝ) : ℝ :=
  T_dft N + T_aux N

/-- Definitional unfolding of `ofdmTotalComplexity`. -/
@[grind =]
theorem ofdmTotalComplexity_def (T_dft T_aux : ℝ → ℝ) (N : ℝ) :
    ofdmTotalComplexity T_dft T_aux N = T_dft N + T_aux N := by
  rfl

/-- When the auxiliary OFDM procedures satisfy $T_{\mathrm{aux}}(N) = o(T_{\mathrm{DFT}}(N))$ and
$T_{\mathrm{DFT}}(N)$ is eventually nonzero, the ratio $T_{\mathrm{OFDM}}(N) / T_{\mathrm{DFT}}(N)$
converges to $1$ as $N \to \infty$. -/
theorem tendsto_ofdmTotalComplexity_div_one {T_dft T_aux : ℝ → ℝ}
    (hdft : ∀ᶠ N in Filter.atTop, T_dft N ≠ 0)
    (haux : IsLimitLittleO Filter.atTop T_aux T_dft) :
    Filter.Tendsto (fun N ↦ ofdmTotalComplexity T_dft T_aux N / T_dft N)
      Filter.atTop (nhds 1) := by
  rw [isLimitLittleO_iff] at haux
  have hadd : Filter.Tendsto (fun N ↦ 1 + T_aux N / T_dft N) Filter.atTop (nhds 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add haux
  have heq : (fun N ↦ 1 + T_aux N / T_dft N) =ᶠ[Filter.atTop]
      fun N ↦ ofdmTotalComplexity T_dft T_aux N / T_dft N :=
    hdft.mono fun N hN ↦ by
      dsimp only
      rw [ofdmTotalComplexity_def, add_div, div_self hN]
  exact hadd.congr' heq

/-- When the auxiliary OFDM procedures satisfy $T_{\mathrm{aux}}(N) = o(T_{\mathrm{DFT}}(N))$ and
$T_{\mathrm{DFT}}(N)$ is eventually nonzero, the total uncoded OFDM complexity has the same
asymptotic order of growth as the DFT complexity:
$T_{\mathrm{OFDM}}(N) = \Theta(T_{\mathrm{DFT}}(N))$. -/
theorem isLimitTheta_ofdmTotalComplexity_of_isLimitLittleO {T_dft T_aux : ℝ → ℝ}
    (hdft : ∀ᶠ N in Filter.atTop, T_dft N ≠ 0)
    (haux : IsLimitLittleO Filter.atTop T_aux T_dft) :
    IsLimitTheta Filter.atTop (ofdmTotalComplexity T_dft T_aux) T_dft := by
  rw [isLimitTheta_iff]
  exact ⟨1, one_pos, tendsto_ofdmTotalComplexity_div_one hdft haux⟩

/-- When the auxiliary OFDM procedures (such as least-squares pilot detection, equalization, cyclic
prefix addition/deletion, and constellation mapping) satisfy $T_{\mathrm{aux}}(N) = O(N)$ in the
limit-based sense and the DFT procedure grows superlinearly $T_{\mathrm{DFT}}(N) = \omega(N)$, we
have $T_{\mathrm{aux}}(N) = o(T_{\mathrm{DFT}}(N))$ and hence
$T_{\mathrm{OFDM}}(N) = \Theta(T_{\mathrm{DFT}}(N))$. -/
theorem isLimitTheta_ofdmTotalComplexity_of_linear_aux {T_dft T_aux : ℝ → ℝ}
    (hdft : IsLimitLittleOmega Filter.atTop T_dft id)
    (haux : IsLimitBigO Filter.atTop T_aux id) :
    IsLimitTheta Filter.atTop (ofdmTotalComplexity T_dft T_aux) T_dft := by
  rcases isLimitBigO_iff_exists_nonneg.mp haux with ⟨c, _, hlim_aux⟩
  have hlim_dft : Filter.Tendsto (fun N ↦ id N / T_dft N) Filter.atTop (nhds 0) :=
    (isLimitLittleO_iff Filter.atTop id T_dft).mp hdft.isLimitLittleO_symm
  have hlittle : IsLimitLittleO Filter.atTop T_aux T_dft := by
    rw [isLimitLittleO_iff]
    have hprod : Filter.Tendsto (fun N ↦ (T_aux N / id N) * (id N / T_dft N))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hlim_aux.mul hlim_dft
    have heq : (fun N ↦ (T_aux N / id N) * (id N / T_dft N)) =ᶠ[Filter.atTop]
        fun N ↦ T_aux N / T_dft N :=
      (eventually_ne_atTop (0 : ℝ)).mono fun N hN ↦ div_mul_div_cancel₀ hN
    exact hprod.congr' heq
  have hdft_ne : ∀ᶠ N in Filter.atTop, T_dft N ≠ 0 := by
    have hdft_lim : Filter.Tendsto (fun N ↦ T_dft N / id N) Filter.atTop Filter.atTop :=
      (isLimitLittleOmega_iff Filter.atTop T_dft id).mp hdft
    have hgt : ∀ᶠ N in Filter.atTop, 1 < T_dft N / id N :=
      hdft_lim.eventually (eventually_gt_atTop 1)
    exact (hgt.and (eventually_ne_atTop (0 : ℝ))).mono fun N ⟨h1, _⟩ h0 ↦ by
      rw [h0, zero_div] at h1
      linarith
  exact isLimitTheta_ofdmTotalComplexity_of_isLimitLittleO hdft_ne hlittle

/-- When the auxiliary OFDM procedures satisfy $T_{\mathrm{aux}}(N) = O(N)$ in Mathlib's
`Asymptotics.IsBigO` sense (requiring only a linear upper envelope without assuming a ratio limit
for $T_{\mathrm{aux}}(N)/N$) and $T_{\mathrm{DFT}}(N) = \omega(N)$, we still obtain
$T_{\mathrm{OFDM}}(N) = \Theta(T_{\mathrm{DFT}}(N))$ with ratio limit $1$. -/
theorem isLimitTheta_ofdmTotalComplexity_of_isBigO_id {T_dft T_aux : ℝ → ℝ}
    (hdft : IsLimitLittleOmega Filter.atTop T_dft id)
    (haux : T_aux =O[Filter.atTop] id) :
    IsLimitTheta Filter.atTop (ofdmTotalComplexity T_dft T_aux) T_dft := by
  have hdft_ne : ∀ᶠ N in Filter.atTop, T_dft N ≠ 0 := by
    have hdft_lim : Filter.Tendsto (fun N ↦ T_dft N / id N) Filter.atTop Filter.atTop :=
      (isLimitLittleOmega_iff Filter.atTop T_dft id).mp hdft
    have hgt : ∀ᶠ N in Filter.atTop, 1 < T_dft N / id N :=
      hdft_lim.eventually (eventually_gt_atTop 1)
    exact (hgt.and (eventually_ne_atTop (0 : ℝ))).mono fun N ⟨h1, _⟩ h0 ↦ by
      rw [h0, zero_div] at h1
      linarith
  have hid_o : id =o[Filter.atTop] T_dft :=
    (isLittleO_iff_isLimitLittleO hdft_ne).mpr hdft.isLimitLittleO_symm
  have haux_o : IsLimitLittleO Filter.atTop T_aux T_dft :=
    (isLittleO_iff_isLimitLittleO hdft_ne).mp (haux.trans_isLittleO hid_o)
  exact isLimitTheta_ofdmTotalComplexity_of_isLimitLittleO hdft_ne haux_o

/-- The spectro-computational algorithmic capacity of an $N$-subcarrier uncoded OFDM signal
$SC_{C\text{-OFDM}}(N) = c N / \mathcal{L}_{\mathrm{DFT}}(N)$ with $c$ bits per subcarrier and
DFT complexity lower bound $\mathcal{L}_{\mathrm{DFT}}(N)$. -/
noncomputable def ofdmScCapacity (c : ℝ) (L_dft : ℝ → ℝ) (N : ℝ) : ℝ :=
  scCapacity (ofdmMaxBits c) L_dft N

/-- Definitional unfolding of `ofdmScCapacity`. -/
@[grind =]
theorem ofdmScCapacity_def (c : ℝ) (L_dft : ℝ → ℝ) (N : ℝ) :
    ofdmScCapacity c L_dft N = scCapacity (ofdmMaxBits c) L_dft N := by
  rfl

/-- Explicit ratio formula $SC_{C\text{-OFDM}}(N) = c N / \mathcal{L}_{\mathrm{DFT}}(N)$. -/
theorem ofdmScCapacity_eq (c : ℝ) (L_dft : ℝ → ℝ) (N : ℝ) :
    ofdmScCapacity c L_dft N = c * N / L_dft N := by
  rw [ofdmScCapacity_def, scCapacity_def, ofdmMaxBits_def]

/-- At normalized bit factor $c = 1$, the OFDM SC capacity evaluates to
$SC_{C\text{-OFDM}}(N) = N / \mathcal{L}_{\mathrm{DFT}}(N)$. -/
theorem ofdmScCapacity_one (L_dft : ℝ → ℝ) (N : ℝ) :
    ofdmScCapacity 1 L_dft N = N / L_dft N := by
  rw [ofdmScCapacity_eq, one_mul]

/-- The full uncoded OFDM spectro-computational capacity retaining both the DFT lower bound
$\mathcal{L}_{\mathrm{DFT}}(N)$ and the auxiliary baseband complexity
$\mathcal{L}_{\mathrm{aux}}(N)$:
$SC_{C\text{-OFDM}}(N) = c N / (\mathcal{L}_{\mathrm{DFT}}(N) + \mathcal{L}_{\mathrm{aux}}(N))$. -/
noncomputable def ofdmTotalScCapacity (c : ℝ) (L_dft L_aux : ℝ → ℝ) (N : ℝ) : ℝ :=
  scCapacity (ofdmMaxBits c) (ofdmTotalComplexity L_dft L_aux) N

/-- Definitional unfolding of `ofdmTotalScCapacity`. -/
@[grind =]
theorem ofdmTotalScCapacity_def (c : ℝ) (L_dft L_aux : ℝ → ℝ) (N : ℝ) :
    ofdmTotalScCapacity c L_dft L_aux N = scCapacity (ofdmMaxBits c)
      (ofdmTotalComplexity L_dft L_aux) N := by
  rfl

/-- Explicit ratio formula for the full uncoded OFDM SC capacity retaining auxiliary complexity. -/
theorem ofdmTotalScCapacity_eq (c : ℝ) (L_dft L_aux : ℝ → ℝ) (N : ℝ) :
    ofdmTotalScCapacity c L_dft L_aux N = c * N / (L_dft N + L_aux N) := by
  rw [ofdmTotalScCapacity_def, scCapacity_def, ofdmMaxBits_def, ofdmTotalComplexity_def]

/-- For any constant $c \in \mathbb{R}$, the linear OFDM bit count $B_{\max\text{-OFDM}}(N) = c N$
satisfies $B_{\max\text{-OFDM}}(N) = o(N \log_2 N)$ as $N \to \infty$. -/
theorem isLimitLittleO_ofdmMaxBits_dftComplexity (c : ℝ) :
    IsLimitLittleO Filter.atTop (ofdmMaxBits c) dftComplexity := by
  rw [isLimitLittleO_iff]
  have hmul : Filter.Tendsto (fun N : ℝ ↦ c * (N / dftComplexity N)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_div_dftComplexity_zero
  have heq : (fun N : ℝ ↦ c * (N / dftComplexity N)) =
      fun N ↦ ofdmMaxBits c N / dftComplexity N := by
    funext N
    rw [ofdmMaxBits_def, mul_div_assoc]
  rwa [heq] at hmul

/-- Under the $N \log_2 N$ DFT complexity bound, the OFDM SC capacity
$SC_{C\text{-OFDM}}(N) = c N / (N \log_2 N)$ converges to $0$ as $N \to \infty$. -/
theorem ofdmScCapacity_dftComplexity_tendsto_zero (c : ℝ) :
    Filter.Tendsto (ofdmScCapacity c dftComplexity) Filter.atTop (nhds 0) := by
  have heq : ofdmScCapacity c dftComplexity = scCapacity (ofdmMaxBits c) dftComplexity :=
    funext (ofdmScCapacity_def c dftComplexity)
  rw [heq, ← isCompLimited_iff]
  exact (isCompLimited_iff_isLimitLittleO Filter.atTop (ofdmMaxBits c) dftComplexity).mpr
    (isLimitLittleO_ofdmMaxBits_dftComplexity c)

/-- With $\mathcal{L}_{\mathrm{DFT}}(N) = N \log_2 N$, the uncoded OFDM signal is
computation-limited for any bit factor $c$. -/
theorem isCompLimited_ofdm_dftComplexity (c : ℝ) :
    IsCompLimited Filter.atTop (ofdmMaxBits c) dftComplexity := by
  rw [isCompLimited_iff_isLimitLittleO]
  exact isLimitLittleO_ofdmMaxBits_dftComplexity c

/-- If the lower-bound complexity $\mathcal{L}_{\mathrm{DFT}}(N)$ of the $N$-point DFT problem
satisfies $\mathcal{L}_{\mathrm{DFT}}(N) = \Omega(N \log_2 N)$, then the uncoded OFDM signal is
computation-limited: $\lim_{N \to \infty} SC_{C\text{-OFDM}}(N) = 0$. -/
theorem isCompLimited_ofdm_of_isLimitBigOmega_dftComplexity {c : ℝ} {L_dft : ℝ → ℝ}
    (hL : IsLimitBigOmega Filter.atTop L_dft dftComplexity) :
    IsCompLimited Filter.atTop (ofdmMaxBits c) L_dft := by
  rw [isCompLimited_iff]
  rcases isLimitBigO_iff_exists_nonneg.mp hL.isLimitBigO_symm with ⟨c₂, _, hlim₂⟩
  have hlim₁ : Filter.Tendsto (fun N ↦ ofdmMaxBits c N / dftComplexity N)
      Filter.atTop (nhds 0) :=
    (isLimitLittleO_iff Filter.atTop (ofdmMaxBits c) dftComplexity).mp
      (isLimitLittleO_ofdmMaxBits_dftComplexity c)
  have hprod : Filter.Tendsto
      (fun N ↦ (ofdmMaxBits c N / dftComplexity N) * (dftComplexity N / L_dft N))
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using hlim₁.mul hlim₂
  have hdft_ne : ∀ᶠ N in Filter.atTop, dftComplexity N ≠ 0 :=
    (eventually_gt_atTop (1 : ℝ)).mono fun N hN ↦ (dftComplexity_pos hN).ne'
  have heq : (fun N ↦ (ofdmMaxBits c N / dftComplexity N) * (dftComplexity N / L_dft N))
      =ᶠ[Filter.atTop] scCapacity (ofdmMaxBits c) L_dft :=
    hdft_ne.mono fun N hN ↦ by
      dsimp only
      rw [scCapacity_def, div_mul_div_cancel₀ hN]
  exact hprod.congr' heq

/-- If the $N$-point DFT lower bound is $\mathcal{L}_{\mathrm{DFT}}(N) = \Theta(N \log_2 N)$, then
the uncoded OFDM signal is computation-limited. -/
theorem isCompLimited_ofdm_of_isLimitTheta_dftComplexity {c : ℝ} {L_dft : ℝ → ℝ}
    (hL : IsLimitTheta Filter.atTop L_dft dftComplexity) :
    IsCompLimited Filter.atTop (ofdmMaxBits c) L_dft :=
  isCompLimited_ofdm_of_isLimitBigOmega_dftComplexity
    ((isLimitBigOmega_iff Filter.atTop L_dft dftComplexity).mpr (Or.inr hL))

/-- For a linear DFT lower bound $\mathcal{L}_{\mathrm{DFT}}(N) = c_1 N$, the OFDM SC capacity
$SC_{C\text{-OFDM}}(N) = (c N) / (c_1 N)$ converges to $c / c_1$ as $N \to \infty$. -/
theorem tendsto_ofdmScCapacity_linear (c c₁ : ℝ) :
    Filter.Tendsto (ofdmScCapacity c (fun N ↦ c₁ * N)) Filter.atTop (nhds (c / c₁)) := by
  have heq : (fun _ : ℝ ↦ c / c₁) =ᶠ[Filter.atTop] ofdmScCapacity c (fun N ↦ c₁ * N) :=
    (eventually_ne_atTop (0 : ℝ)).mono fun N hN ↦ by
      dsimp only
      rw [ofdmScCapacity_eq, mul_div_mul_right c c₁ hN]
  exact tendsto_const_nhds.congr' heq

/-- If $\mathcal{L}_{\mathrm{DFT}}(N) = c_1 N$ for constants $c > 0$ and $c_1 > 0$, then the OFDM
SC capacity converges to $c / c_1 > 0$ and the uncoded OFDM signal is not computation-limited. -/
theorem not_isCompLimited_ofdm_of_linear_lower_bound {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) :
    ¬ IsCompLimited Filter.atTop (ofdmMaxBits c) (fun N ↦ c₁ * N) := by
  rw [isCompLimited_iff]
  intro hzero
  have hlim := tendsto_ofdmScCapacity_linear c c₁
  have hzero' : Filter.Tendsto (ofdmScCapacity c (fun N ↦ c₁ * N)) Filter.atTop (nhds 0) := by
    have heq : ofdmScCapacity c (fun N ↦ c₁ * N) =
        scCapacity (ofdmMaxBits c) (fun N ↦ c₁ * N) :=
      funext (ofdmScCapacity_def c (fun N ↦ c₁ * N))
    rwa [heq]
  have heq : (0 : ℝ) = c / c₁ := tendsto_nhds_unique hzero' hlim
  exact (div_pos hc hc₁).ne heq

/-- If $c > 0$ and the $N$-point DFT problem has linear lower-bound complexity
$\mathcal{L}_{\mathrm{DFT}}(N) = \Theta(N)$, then the OFDM SC capacity converges to a strictly
positive finite limit $L_{\lim} > 0$ as $N \to \infty$. -/
theorem exists_pos_tendsto_ofdmScCapacity_of_isLimitTheta_id {c : ℝ} {L_dft : ℝ → ℝ}
    (hc : 0 < c) (hL : IsLimitTheta Filter.atTop L_dft id) :
    ∃ L_lim > 0, Filter.Tendsto (ofdmScCapacity c L_dft) Filter.atTop (nhds L_lim) := by
  rcases (isLimitTheta_iff Filter.atTop id L_dft).mp hL.symm with ⟨c_inv, hc_inv, hlim⟩
  refine ⟨c * c_inv, mul_pos hc hc_inv, ?_⟩
  have hmul : Filter.Tendsto (fun N ↦ c * (id N / L_dft N))
      Filter.atTop (nhds (c * c_inv)) :=
    tendsto_const_nhds.mul hlim
  have heq : (fun N ↦ c * (id N / L_dft N)) = ofdmScCapacity c L_dft := by
    funext N
    rw [ofdmScCapacity_eq, id, mul_div_assoc]
  rwa [heq] at hmul

/-- If $c > 0$ and the $N$-point DFT problem has linear lower-bound complexity
$\mathcal{L}_{\mathrm{DFT}}(N) = \Theta(N)$, then the uncoded OFDM signal is not
computation-limited. -/
theorem not_isCompLimited_ofdm_of_isLimitTheta_id {c : ℝ} {L_dft : ℝ → ℝ}
    (hc : 0 < c) (hL : IsLimitTheta Filter.atTop L_dft id) :
    ¬ IsCompLimited Filter.atTop (ofdmMaxBits c) L_dft := by
  rcases exists_pos_tendsto_ofdmScCapacity_of_isLimitTheta_id hc hL with ⟨L_lim, hpos, hlim⟩
  rw [isCompLimited_iff]
  intro hzero
  have heq_fn : ofdmScCapacity c L_dft = scCapacity (ofdmMaxBits c) L_dft :=
    funext (ofdmScCapacity_def c L_dft)
  rw [← heq_fn] at hzero
  have heq : (0 : ℝ) = L_lim := tendsto_nhds_unique hzero hlim
  exact hpos.ne heq

/-- Full characterization (DFT-only lower bound): for any $N$-point DFT lower-bound complexity
function $\mathcal{L}_{\mathrm{DFT}}(N) = \Omega(N)$ and constant $c > 0$, the uncoded OFDM
signal is computation-limited if and only if the $N$-point DFT problem cannot be solved in linear
time complexity $\mathcal{L}_{\mathrm{DFT}}(N) = \Theta(N)$. -/
theorem isCompLimited_ofdm_iff_not_linear {c : ℝ} {L_dft : ℝ → ℝ}
    (hc : 0 < c) (hΩ : IsLimitBigOmega Filter.atTop L_dft id) :
    IsCompLimited Filter.atTop (ofdmMaxBits c) L_dft ↔
      ¬ IsLimitTheta Filter.atTop L_dft id := by
  refine ⟨fun hcomp htheta ↦ not_isCompLimited_ofdm_of_isLimitTheta_id hc htheta hcomp,
    fun hnot ↦ ?_⟩
  rw [isLimitBigOmega_iff] at hΩ
  rcases hΩ with hω | htheta
  · rw [isCompLimited_iff]
    have h0 : Filter.Tendsto (fun N ↦ id N / L_dft N) Filter.atTop (nhds 0) :=
      (isLimitLittleO_iff Filter.atTop id L_dft).mp hω.isLimitLittleO_symm
    have hmul : Filter.Tendsto (fun N ↦ c * (id N / L_dft N)) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul h0
    have heq : (fun N ↦ c * (id N / L_dft N)) = scCapacity (ofdmMaxBits c) L_dft := by
      funext N
      rw [scCapacity_def, ofdmMaxBits_def, id, mul_div_assoc]
    rwa [heq] at hmul
  · exact False.elim (hnot htheta)

/-- Full characterization (DFT-only lower bound vs. $O(N)$): for any $\mathcal{L}_{\mathrm{DFT}}(N)
= \Omega(N)$ and $c > 0$, uncoded OFDM is computation-limited if and only if the $N$-point DFT
cannot be solved in $O(N)$ time complexity. -/
theorem isCompLimited_ofdm_iff_not_isLimitBigO_id {c : ℝ} {L_dft : ℝ → ℝ}
    (hc : 0 < c) (hΩ : IsLimitBigOmega Filter.atTop L_dft id) :
    IsCompLimited Filter.atTop (ofdmMaxBits c) L_dft ↔
      ¬ IsLimitBigO Filter.atTop L_dft id := by
  rw [isCompLimited_ofdm_iff_not_linear hc hΩ]
  refine not_congr ⟨fun htheta ↦ (isLimitBigO_iff Filter.atTop L_dft id).mpr (Or.inr htheta),
    fun hbigO ↦ ?_⟩
  rw [isLimitBigO_iff] at hbigO
  rcases hbigO with ho | htheta
  · exact False.elim (not_isLimitBigOmega_of_isLimitLittleO ho hΩ)
  · exact htheta

private lemma ofdmTotalScCapacity_le_ofdmScCapacity {c : ℝ} {L_dft L_aux : ℝ → ℝ}
    (hc : 0 ≤ c) (haux : ∀ᶠ N in Filter.atTop, 0 ≤ L_aux N)
    (hdft : ∀ᶠ N in Filter.atTop, 0 < L_dft N) :
    ∀ᶠ N in Filter.atTop, 0 ≤ ofdmTotalScCapacity c L_dft L_aux N ∧
      ofdmTotalScCapacity c L_dft L_aux N ≤ ofdmScCapacity c L_dft N := by
  refine ((haux.and hdft).and (eventually_gt_atTop (0 : ℝ))).mono ?_
  rintro N ⟨⟨hauxN, hdftN⟩, hN⟩
  rw [ofdmTotalScCapacity_eq, ofdmScCapacity_eq]
  have hcN : 0 ≤ c * N := mul_nonneg hc hN.le
  refine ⟨div_nonneg hcN (add_nonneg hdftN.le hauxN), ?_⟩
  exact div_le_div_of_nonneg_left hcN hdftN (le_add_of_nonneg_right hauxN)

/-- Full-complexity OFDM comp-limited result retaining auxiliary complexity: with
$\mathcal{L}_{\mathrm{DFT}}(N) = N \log_2 N$ and any auxiliary lower bound
$\mathcal{L}_{\mathrm{aux}}(N) = O(N)$ with $\mathcal{L}_{\mathrm{aux}}(N) \ge 0$, the full uncoded
OFDM system with total complexity $\mathcal{L}_{\mathrm{OFDM}}(N) = \mathcal{L}_{\mathrm{DFT}}(N) +
\mathcal{L}_{\mathrm{aux}}(N)$ is computation-limited for any bit factor $c$. -/
theorem isCompLimited_ofdmTotal_dftComplexity {c : ℝ} {L_aux : ℝ → ℝ}
    (haux : L_aux =O[Filter.atTop] id) :
    IsCompLimited Filter.atTop (ofdmMaxBits c)
      (ofdmTotalComplexity dftComplexity L_aux) := by
  have htheta := isLimitTheta_ofdmTotalComplexity_of_isBigO_id
    isLimitLittleOmega_dftComplexity_id haux
  rcases (isLimitTheta_iff Filter.atTop dftComplexity
      (ofdmTotalComplexity dftComplexity L_aux)).mp htheta.symm with ⟨_, _, hlim_k⟩
  have hlim_o : Filter.Tendsto (fun N ↦ ofdmMaxBits c N / dftComplexity N)
      Filter.atTop (nhds 0) :=
    (isLimitLittleO_iff Filter.atTop (ofdmMaxBits c) dftComplexity).mp
      (isLimitLittleO_ofdmMaxBits_dftComplexity c)
  rw [isCompLimited_iff]
  have hdft_ne : ∀ᶠ N in Filter.atTop, dftComplexity N ≠ 0 :=
    (eventually_gt_atTop (1 : ℝ)).mono fun N hN ↦ (dftComplexity_pos hN).ne'
  have hprod : Filter.Tendsto
      (fun N ↦ (ofdmMaxBits c N / dftComplexity N) *
        (dftComplexity N / ofdmTotalComplexity dftComplexity L_aux N))
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using hlim_o.mul hlim_k
  have heq : (fun N ↦ (ofdmMaxBits c N / dftComplexity N) *
      (dftComplexity N / ofdmTotalComplexity dftComplexity L_aux N)) =ᶠ[Filter.atTop]
      scCapacity (ofdmMaxBits c) (ofdmTotalComplexity dftComplexity L_aux) :=
    hdft_ne.mono fun N hN ↦ by
      dsimp only
      rw [scCapacity_def, div_mul_div_cancel₀ hN]
  exact hprod.congr' heq

/-- Full-complexity OFDM comp-limited result under $\mathcal{L}_{\mathrm{DFT}}(N) =
\Omega(N \log_2 N)$ retaining nonnegative auxiliary complexity $\mathcal{L}_{\mathrm{aux}}(N) \ge
0$ inside $\mathcal{L}_{\mathrm{OFDM}} = \mathcal{L}_{\mathrm{DFT}} + \mathcal{L}_{\mathrm{aux}}$.
-/
theorem isCompLimited_ofdmTotal_of_isLimitBigOmega_dftComplexity {c : ℝ} (hc : 0 ≤ c)
    {L_dft L_aux : ℝ → ℝ} (hL : IsLimitBigOmega Filter.atTop L_dft dftComplexity)
    (haux_nn : ∀ᶠ N in Filter.atTop, 0 ≤ L_aux N) :
    IsCompLimited Filter.atTop (ofdmMaxBits c) (ofdmTotalComplexity L_dft L_aux) := by
  have hcomp_dft : IsCompLimited Filter.atTop (ofdmMaxBits c) L_dft :=
    isCompLimited_ofdm_of_isLimitBigOmega_dftComplexity hL
  have hL_pos : ∀ᶠ N in Filter.atTop, 0 < L_dft N := by
    have hgt : ∀ᶠ N in Filter.atTop, 0 < L_dft N / dftComplexity N := by
      rw [isLimitBigOmega_iff] at hL
      rcases hL with hω | hΘ
      · exact ((isLimitLittleOmega_iff Filter.atTop L_dft dftComplexity).mp hω).eventually
          (eventually_gt_atTop 0)
      · rcases (isLimitTheta_iff Filter.atTop L_dft dftComplexity).mp hΘ with ⟨k, hk, hlim⟩
        exact hlim.eventually (eventually_gt_nhds (by linarith : (0 : ℝ) < k))
    refine (hgt.and (eventually_gt_atTop (1 : ℝ))).mono fun N ⟨hdiv, hN⟩ ↦ ?_
    exact (div_pos_iff_of_pos_right (dftComplexity_pos hN)).mp hdiv
  have hbound := ofdmTotalScCapacity_le_ofdmScCapacity hc haux_nn hL_pos
  have heq1 : ofdmTotalScCapacity c L_dft L_aux =
      scCapacity (ofdmMaxBits c) (ofdmTotalComplexity L_dft L_aux) :=
    funext (ofdmTotalScCapacity_def c L_dft L_aux)
  have heq2 : ofdmScCapacity c L_dft = scCapacity (ofdmMaxBits c) L_dft :=
    funext (ofdmScCapacity_def c L_dft)
  rw [isCompLimited_iff] at hcomp_dft ⊢
  rw [← heq1]
  rw [← heq2] at hcomp_dft
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp_dft
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Full-complexity OFDM non-comp-limited result retaining nonnegative $O(N)$ auxiliary complexity
$\mathcal{L}_{\mathrm{aux}}$: if $c > 0$, $\mathcal{L}_{\mathrm{DFT}}(N) = \Theta(N)$,
$\mathcal{L}_{\mathrm{aux}}(N) \ge 0$, and $\mathcal{L}_{\mathrm{aux}} = O(N)$, then
$\mathcal{L}_{\mathrm{DFT}}(N) + \mathcal{L}_{\mathrm{aux}}(N)$ remains bounded by a constant
multiple of $N$, so $SC_{C\text{-OFDM}}(N) = c N / (\mathcal{L}_{\mathrm{DFT}}(N) +
\mathcal{L}_{\mathrm{aux}}(N))$ stays bounded below by a positive constant and OFDM is not
comp-limited. -/
theorem not_isCompLimited_ofdmTotal_of_isLimitTheta_id {c : ℝ} (hc : 0 < c)
    {L_dft L_aux : ℝ → ℝ} (hL : IsLimitTheta Filter.atTop L_dft id)
    (haux_nn : ∀ᶠ N in Filter.atTop, 0 ≤ L_aux N)
    (haux_O : L_aux =O[Filter.atTop] id) :
    ¬ IsCompLimited Filter.atTop (ofdmMaxBits c) (ofdmTotalComplexity L_dft L_aux) := by
  rcases (isLimitTheta_iff Filter.atTop L_dft id).mp hL with ⟨c₁, hc₁, hlim⟩
  have hdft_le : ∀ᶠ N in Filter.atTop, 0 < L_dft N ∧ L_dft N ≤ (c₁ + 1) * N := by
    have hball : ∀ᶠ N in Filter.atTop, L_dft N / id N ∈ Set.Ioo 0 (c₁ + 1) := by
      refine hlim.eventually (IsOpen.mem_nhds isOpen_Ioo ⟨hc₁, by linarith⟩)
    refine (hball.and (eventually_gt_atTop (0 : ℝ))).mono fun N ⟨⟨hpos, hlt⟩, hN⟩ ↦ ?_
    rw [id] at hpos hlt
    refine ⟨(div_pos_iff_of_pos_right hN).mp hpos, ?_⟩
    exact (div_le_iff₀ hN).mp hlt.le
  rcases haux_O.exists_pos with ⟨C, hC_pos, hC⟩
  rw [Asymptotics.isBigOWith_iff] at hC
  have haux_le : ∀ᶠ N in Filter.atTop, L_aux N ≤ C * N :=
    ((hC.and haux_nn).and (eventually_gt_atTop (0 : ℝ))).mono fun N ⟨⟨hCN, hnn⟩, hN⟩ ↦ by
      rw [Real.norm_of_nonneg hnn, id, Real.norm_of_nonneg hN.le] at hCN
      exact hCN
  have hden : ∀ᶠ N in Filter.atTop, 0 < ofdmTotalComplexity L_dft L_aux N ∧
      ofdmTotalComplexity L_dft L_aux N ≤ (c₁ + 1 + C) * N := by
    refine ((hdft_le.and haux_nn).and haux_le).mono fun N ⟨⟨⟨hd_pos, hd_le⟩, ha_nn⟩, ha_le⟩ ↦ ?_
    rw [ofdmTotalComplexity_def]
    refine ⟨add_pos_of_pos_of_nonneg hd_pos ha_nn, ?_⟩
    linarith
  have hfloor : ∀ᶠ N in Filter.atTop, c / (c₁ + 1 + C) ≤
      scCapacity (ofdmMaxBits c) (ofdmTotalComplexity L_dft L_aux) N := by
    refine (hden.and (eventually_gt_atTop (0 : ℝ))).mono fun N ⟨⟨hpos, hle⟩, hN⟩ ↦ ?_
    rw [scCapacity_def, ofdmMaxBits_def]
    have hK : 0 < c₁ + 1 + C := by linarith
    rw [div_le_div_iff₀ hK hpos]
    have hmul : c * (ofdmTotalComplexity L_dft L_aux N) ≤ c * ((c₁ + 1 + C) * N) :=
      mul_le_mul_of_nonneg_left hle hc.le
    linarith [show c * ((c₁ + 1 + C) * N) = c * N * (c₁ + 1 + C) by ring]
  rw [isCompLimited_iff]
  intro hzero
  have hlt : ∀ᶠ N in Filter.atTop,
      scCapacity (ofdmMaxBits c) (ofdmTotalComplexity L_dft L_aux) N < c / (c₁ + 1 + C) :=
    hzero.eventually (eventually_lt_nhds (div_pos hc (by linarith)))
  rcases (hfloor.and hlt).exists with ⟨N, hge, hltN⟩
  linarith

/-- Full-complexity characterization retaining auxiliary stages $T_{\mathrm{aux}} = O(N)$: for
$c > 0$, any $N$-point DFT lower bound $\mathcal{L}_{\mathrm{DFT}}(N) = \Omega(N)$, and any
nonnegative $O(N)$ auxiliary baseband complexity $\mathcal{L}_{\mathrm{aux}}(N)$, the full
uncoded OFDM system with total complexity $\mathcal{L}_{\mathrm{DFT}} + \mathcal{L}_{\mathrm{aux}}$
is computation-limited if and only if the $N$-point DFT cannot be solved in linear time
$\Theta(N)$. -/
theorem isCompLimited_ofdmTotal_iff_not_linear {c : ℝ} (hc : 0 < c) {L_dft L_aux : ℝ → ℝ}
    (hΩ : IsLimitBigOmega Filter.atTop L_dft id)
    (haux_nn : ∀ᶠ N in Filter.atTop, 0 ≤ L_aux N)
    (haux_O : L_aux =O[Filter.atTop] id) :
    IsCompLimited Filter.atTop (ofdmMaxBits c) (ofdmTotalComplexity L_dft L_aux) ↔
      ¬ IsLimitTheta Filter.atTop L_dft id := by
  refine ⟨fun hcomp htheta ↦
      not_isCompLimited_ofdmTotal_of_isLimitTheta_id hc htheta haux_nn haux_O hcomp,
    fun hnot ↦ ?_⟩
  rw [isLimitBigOmega_iff] at hΩ
  rcases hΩ with hω | htheta
  · have hL_pos : ∀ᶠ N in Filter.atTop, 0 < L_dft N := by
      have hgt : ∀ᶠ N in Filter.atTop, 1 < L_dft N / id N :=
        ((isLimitLittleOmega_iff Filter.atTop L_dft id).mp hω).eventually (eventually_gt_atTop 1)
      refine (hgt.and (eventually_gt_atTop (0 : ℝ))).mono fun N ⟨hdiv, hN⟩ ↦ ?_
      rw [id, lt_div_iff₀ hN, one_mul] at hdiv
      exact hN.trans hdiv
    have hcomp_dft : IsCompLimited Filter.atTop (ofdmMaxBits c) L_dft := by
      rw [isCompLimited_iff]
      have h0 : Filter.Tendsto (fun N ↦ id N / L_dft N) Filter.atTop (nhds 0) :=
        (isLimitLittleO_iff Filter.atTop id L_dft).mp hω.isLimitLittleO_symm
      have hmul : Filter.Tendsto (fun N ↦ c * (id N / L_dft N)) Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul h0
      have heq : (fun N ↦ c * (id N / L_dft N)) = scCapacity (ofdmMaxBits c) L_dft := by
        funext N
        rw [scCapacity_def, ofdmMaxBits_def, id, mul_div_assoc]
      rwa [heq] at hmul
    have hbound := ofdmTotalScCapacity_le_ofdmScCapacity hc.le haux_nn hL_pos
    have heq1 : ofdmTotalScCapacity c L_dft L_aux =
        scCapacity (ofdmMaxBits c) (ofdmTotalComplexity L_dft L_aux) :=
      funext (ofdmTotalScCapacity_def c L_dft L_aux)
    have heq2 : ofdmScCapacity c L_dft = scCapacity (ofdmMaxBits c) L_dft :=
      funext (ofdmScCapacity_def c L_dft)
    rw [isCompLimited_iff] at hcomp_dft ⊢
    rw [← heq1]
    rw [← heq2] at hcomp_dft
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp_dft
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  · exact False.elim (hnot htheta)

/-- Full-complexity characterization retaining auxiliary stages $T_{\mathrm{aux}} = O(N)$ vs.
$O(N)$: for $c > 0$, $\mathcal{L}_{\mathrm{DFT}}(N) = \Omega(N)$, and nonnegative $O(N)$
auxiliary complexity $\mathcal{L}_{\mathrm{aux}}$, the full uncoded OFDM system is comp-limited
if and only if the $N$-point DFT cannot be solved in $O(N)$ time. -/
theorem isCompLimited_ofdmTotal_iff_not_isLimitBigO_id {c : ℝ} (hc : 0 < c)
    {L_dft L_aux : ℝ → ℝ} (hΩ : IsLimitBigOmega Filter.atTop L_dft id)
    (haux_nn : ∀ᶠ N in Filter.atTop, 0 ≤ L_aux N)
    (haux_O : L_aux =O[Filter.atTop] id) :
    IsCompLimited Filter.atTop (ofdmMaxBits c) (ofdmTotalComplexity L_dft L_aux) ↔
      ¬ IsLimitBigO Filter.atTop L_dft id := by
  rw [isCompLimited_ofdmTotal_iff_not_linear hc hΩ haux_nn haux_O]
  refine not_congr ⟨fun htheta ↦ (isLimitBigO_iff Filter.atTop L_dft id).mpr (Or.inr htheta),
    fun hbigO ↦ ?_⟩
  rw [isLimitBigO_iff] at hbigO
  rcases hbigO with ho | htheta
  · exact False.elim (not_isLimitBigOmega_of_isLimitLittleO ho hΩ)
  · exact htheta

/-- Joint intended-domain non-vacuity verification on the concrete IEEE 802.11 OFDM parameters
($M = 2$ BPSK so $B_{\max\text{-OFDM}}(N) = N$, $T_{\mathrm{sym}} = 3.2\ \mu\mathrm{s}$,
processor rate $\mathcal{I} = 1440$ instructions/$\mu$s, FFT complexity
$T_{\mathrm{DFT}}(N) = N \log_2 N$, verified Cooley–Tukey FFT operation counts at $2^6 = 64$ and
$2^9 = 512$, and nontrivial linear auxiliary complexity $T_{\mathrm{aux}}(N) = 3 N$): all
hypotheses of the Scalability Condition, Comp-Limited Regime, and Comp-Limited OFDM
characterizations are jointly inhabited and non-vacuous. -/
theorem ofdm_intended_domain_nonvacuity :
    let L_aux : ℝ → ℝ := fun N ↦ 3 * N
    0 < wifiEquitableProcessorRateUs ∧
      0 < wifiSymbolPeriodUs ∧
      (∀ᶠ N in Filter.atTop, 0 ≤ L_aux N) ∧
      L_aux =O[Filter.atTop] id ∧
      Fourier.cooleyTukeyFFT1DOps 6 = 576 ∧
      Fourier.cooleyTukeyFFT1DOps 9 = 6912 ∧
      Filter.Tendsto dftComplexity Filter.atTop Filter.atTop ∧
      HasAsymptoticRatioLimit Filter.atTop (ofdmMaxBits 1) dftComplexity ∧
      IsLimitBigOmega Filter.atTop dftComplexity id ∧
      ¬ IsLimitTheta Filter.atTop dftComplexity id ∧
      IsCompLimited Filter.atTop (ofdmMaxBits 1) dftComplexity ∧
      IsCompLimited Filter.atTop (ofdmMaxBits 1) (ofdmTotalComplexity dftComplexity L_aux) ∧
      Filter.Tendsto (normScThroughput (ofdmMaxBits 1) dftComplexity)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun N ↦ scThroughput (ofdmMaxBits 1) (ofdmTotalComplexity dftComplexity L_aux)
          wifiEquitableProcessorRateUs wifiSymbolPeriodUs N)
        Filter.atTop (nhds 0) ∧
      ¬ IsCompLimited Filter.atTop (ofdmMaxBits 1) (ofdmTotalComplexity id L_aux) := by
  intro L_aux
  have hI : 0 < wifiEquitableProcessorRateUs := by
    rw [wifiEquitableProcessorRateUs_def]
    norm_num
  have hsym : 0 < wifiSymbolPeriodUs := by
    rw [wifiSymbolPeriodUs_def]
    norm_num
  have haux_nn : ∀ᶠ N in Filter.atTop, 0 ≤ L_aux N :=
    (eventually_ge_atTop (0 : ℝ)).mono fun N hN ↦ mul_nonneg (by norm_num) hN
  have haux_O : L_aux =O[Filter.atTop] id := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨3, Eventually.of_forall fun N ↦ ?_⟩
    change ‖3 * N‖ ≤ 3 * ‖N‖
    rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
  have hΩ : IsLimitBigOmega Filter.atTop dftComplexity id :=
    (isLimitBigOmega_iff Filter.atTop dftComplexity id).mpr
      (Or.inl isLimitLittleOmega_dftComplexity_id)
  have hcomp : IsCompLimited Filter.atTop (ofdmMaxBits 1) dftComplexity :=
    isCompLimited_ofdm_dftComplexity 1
  have hcomp_tot :
      IsCompLimited Filter.atTop (ofdmMaxBits 1) (ofdmTotalComplexity dftComplexity L_aux) :=
    isCompLimited_ofdmTotal_dftComplexity haux_O
  have hnot_theta : ¬ IsLimitTheta Filter.atTop dftComplexity id :=
    (isCompLimited_ofdm_iff_not_linear one_pos hΩ).mp hcomp
  have hlim : HasAsymptoticRatioLimit Filter.atTop (ofdmMaxBits 1) dftComplexity :=
    hasAsymptoticRatioLimit_iff_trichotomy.mpr
      (Or.inl (isLimitLittleO_ofdmMaxBits_dftComplexity 1))
  have hnorm : Filter.Tendsto (normScThroughput (ofdmMaxBits 1) dftComplexity)
      Filter.atTop (nhds 0) :=
    tendsto_normScThroughput_zero_of_isLimitLittleO (isLimitLittleO_ofdmMaxBits_dftComplexity 1)
  have htot_top : Filter.Tendsto (ofdmTotalComplexity dftComplexity L_aux)
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_dftComplexity_atTop
    exact haux_nn.mono fun N hN ↦ by
      rw [ofdmTotalComplexity_def]
      exact le_add_of_nonneg_right hN
  have hcomp_o : IsLimitLittleO Filter.atTop (ofdmMaxBits 1)
      (ofdmTotalComplexity dftComplexity L_aux) :=
    (isCompLimited_iff_isLimitLittleO Filter.atTop (ofdmMaxBits 1)
      (ofdmTotalComplexity dftComplexity L_aux)).mp hcomp_tot
  have hsc : Filter.Tendsto
      (fun N ↦ scThroughput (ofdmMaxBits 1) (ofdmTotalComplexity dftComplexity L_aux)
        wifiEquitableProcessorRateUs wifiSymbolPeriodUs N)
      Filter.atTop (nhds 0) :=
    tendsto_scThroughput_zero_of_isLimitLittleO hI htot_top hcomp_o wifiSymbolPeriodUs
  have hnot_id : ¬ IsCompLimited Filter.atTop (ofdmMaxBits 1) (ofdmTotalComplexity id L_aux) :=
    not_isCompLimited_ofdmTotal_of_isLimitTheta_id one_pos
      (IsLimitTheta.refl (eventually_ne_atTop 0)) haux_nn haux_O
  exact ⟨hI, hsym, haux_nn, haux_O, cooleyTukeyFFT1DOps_wifi80211a,
    cooleyTukeyFFT1DOps_wifi80211ac, tendsto_dftComplexity_atTop, hlim, hΩ, hnot_theta, hcomp,
    hcomp_tot, hnorm, hsc, hnot_id⟩

end OfdmCompLimited

end Papers.arxiv_2310_05794
