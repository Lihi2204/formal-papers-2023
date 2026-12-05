module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammadali Mohammadi, Tung T. Vu, Hien Quoc Ngo, and Michail Matthaiou, "Network-Assisted
Full-Duplex Cell-Free Massive MIMO: Spectral and Energy Efficiencies", arXiv:2304.07161 (v1),
https://arxiv.org/abs/2304.07161. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2304_07161.Baselines

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section VI Benchmark Network Witness and Baseline Discrepancy Counterexamples

Formalizes the concrete Section VI multi-AP, multi-user benchmark network witness (`M = 4`,
`K_d = K_u = 2`, `N = 2`, `\tau_c = 200`, `\tau_t = 4`, `B = 50` MHz), intended-domain feasibility
and strict metric positivity for `NAFD`, `HD`, and `FD` under standard Lean axioms, and genuine
feasible-domain counterexamples separating the printed and repaired baseline power and uplink SINR
formulas from Mohammadi, Vu, Ngo, and Matthaiou (`arXiv:2304.07161v1`).

## Main declarations

- **Section VI benchmark parameters and operating point**: `section6BenchmarkNetwork`,
  `section6BenchmarkChannel`, `section6BenchmarkPower`, `section6BenchmarkFullDuplex`,
  `section6BenchmarkPoint`, `benchmark_gamma_eq`.
- **Intended-domain feasibility and strict positivity**: `section6Benchmark_isFeasibleSE`,
  `section6Benchmark_isFeasibleEE`, `section6Benchmark_ulSE_dlSE_pos`,
  `section6Benchmark_metrics_pos`, `section6Benchmark_baselines_feasible`.
- **Printed vs. repaired baseline discrepancy witnesses**:
  `exists_totalPowerHDPrinted_ne_totalPowerHD`, `exists_totalPowerFDPrinted_ne_totalPowerFD`,
  `exists_ulSINRFDPrinted_ne_ulSINRFD`.

## Source correspondence & formalization notes

Sections V–VI of `arXiv:2304.07161v1`: `\label{Sec:Numer}`,
`\eqref{eq:Ptotal:HD}`, `\eqref{eq:Ptotal:FD}`, and `\eqref{eq:SINRulFD}`; see
`Papers/arxiv_2304_07161/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2304_07161

noncomputable section

/-! ### 1. Section VI Benchmark Network Parameters and Operating Point -/

/-- Benchmark network dimensions (`M = 4, K_d = 2, K_u = 2, N = 2, \tau_c = 200, \tau_t = 4,
B = 50\text{ MHz}`). -/
@[expose] def section6BenchmarkNetwork : CellFreeDimensions :=
  ⟨4, 2, 2, 2, 200, 4, 50_000_000, 16 / 10 ^ 13, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem section6BenchmarkNetwork_def : section6BenchmarkNetwork =
    ⟨4, 2, 2, 2, 200, 4, 50_000_000, 16 / 10 ^ 13, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ := by rfl

/-- Benchmark channel statistics (`\tilde{\rho}_d = 1\text{ W}`,
`\tilde{\rho}_u = \tilde{\rho}_t = 0.1\text{ W}` normalized by `\sigma_n^2`). -/
@[expose] def section6BenchmarkChannel : ChannelStatistics section6BenchmarkNetwork :=
  ⟨10 ^ 12 / 16, 10 ^ 13 / 16, 10 ^ 12 / 16,
    fun _ _ ↦ 1 / 10 ^ 10, fun _ _ ↦ 1 / 10 ^ 10, fun _ _ ↦ 1 / 10 ^ 12,
    fun m i ↦ if m = i then 0 else 1 / 10 ^ 12, by norm_num, by norm_num, by norm_num,
    fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    fun _ _ ↦ by split_ifs <;> norm_num, fun _ ↦ by simp⟩

theorem section6BenchmarkChannel_def : section6BenchmarkChannel =
    ⟨10 ^ 12 / 16, 10 ^ 13 / 16, 10 ^ 12 / 16,
      fun _ _ ↦ 1 / 10 ^ 10, fun _ _ ↦ 1 / 10 ^ 10, fun _ _ ↦ 1 / 10 ^ 12,
      fun m i ↦ if m = i then 0 else 1 / 10 ^ 12, by norm_num, by norm_num, by norm_num,
      fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
      fun _ _ ↦ by split_ifs <;> norm_num, fun _ ↦ by simp⟩ := by rfl

/-- Benchmark circuit and backhaul power consumption rates. -/
@[expose] def section6BenchmarkPower : CircuitPowerRates section6BenchmarkNetwork :=
  ⟨fun _ ↦ 2 / 5, 3 / 10, fun _ ↦ 1 / 5, fun _ ↦ 1 / 5, fun _ ↦ 825 / 1000, fun _ ↦ 825 / 1000,
    fun _ ↦ 1 / 4_000_000_000, fun _ ↦ 1 / 10, fun _ ↦ 1 / 10, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num⟩

theorem section6BenchmarkPower_def : section6BenchmarkPower =
    ⟨fun _ ↦ 2 / 5, 3 / 10, fun _ ↦ 1 / 5, fun _ ↦ 1 / 5, fun _ ↦ 825 / 1000, fun _ ↦ 825 / 1000,
      fun _ ↦ 1 / 4_000_000_000, fun _ ↦ 1 / 10, fun _ ↦ 1 / 10, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num⟩ := by rfl

/-- Benchmark full-duplex hardware specification (`N_t = N_r = 1`, `50` dB residual SI). -/
@[expose] def section6BenchmarkFullDuplex : FullDuplexHardware section6BenchmarkNetwork :=
  ⟨1, 1, rfl, by norm_num, by norm_num, 10 ^ 5 * (16 / 10 ^ 13), by norm_num, fun _ ↦ 0,
    fun _ ↦ le_rfl⟩

theorem section6BenchmarkFullDuplex_def : section6BenchmarkFullDuplex =
    ⟨1, 1, rfl, by norm_num, by norm_num, 10 ^ 5 * (16 / 10 ^ 13), by norm_num, fun _ ↦ 0,
      fun _ ↦ le_rfl⟩ := by rfl

/-- Concrete feasible NAFD operating point on `section6BenchmarkNetwork` (APs 0, 1 DL; 2, 3 UL). -/
@[expose] def section6BenchmarkPoint : NAFDVariables section6BenchmarkNetwork :=
  ⟨fun m ↦ if m.val < 2 then 1 else 0, fun m ↦ if m.val < 2 then 0 else 1,
    fun m _ ↦ if m.val < 2 then 50_000 else 0, fun _ ↦ 1, fun _ _ ↦ 1⟩

theorem section6BenchmarkPoint_def : section6BenchmarkPoint =
    ⟨fun m ↦ if m.val < 2 then 1 else 0, fun m ↦ if m.val < 2 then 0 else 1,
      fun m _ ↦ if m.val < 2 then 50_000 else 0, fun _ ↦ 1, fun _ _ ↦ 1⟩ := by rfl

private def benchmarkHDPoint : NAFDVariables section6BenchmarkNetwork :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 50_000, fun _ ↦ 1, fun _ _ ↦ 1⟩

private def benchmarkFDPoint : NAFDVariables section6BenchmarkNetwork :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 2_000, fun _ ↦ 1, fun _ _ ↦ 1⟩

private lemma benchmark_sumAPs (f : Fin section6BenchmarkNetwork.numAPs → ℝ) :
    (∑ m, f m) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  change (∑ m : Fin 4, f ⟨m.val, m.isLt⟩) = _; rw [Fin.sum_univ_four]; rfl

private lemma benchmark_sum2 {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    (∑ i, f i) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; rw [Fin.sum_univ_two]; rfl

private lemma benchmark_sumUL (f : Fin section6BenchmarkNetwork.numULUsers → ℝ) :
    (∑ l, f l) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := benchmark_sum2 rfl f

private lemma benchmark_sumDL (f : Fin section6BenchmarkNetwork.numDLUsers → ℝ) :
    (∑ k, f k) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := benchmark_sum2 rfl f

/-- Exact MMSE channel-estimate variances `\gamma_{mk}^{\dl} = \gamma_{m\ell}^{\ul} =
25 / (26 \cdot 10^{10})` on `section6BenchmarkChannel`. -/
theorem benchmark_gamma_eq :
    (∀ m k, gammaDL section6BenchmarkChannel m k = 25 / (26 * 10 ^ 10)) ∧
    (∀ m l, gammaUL section6BenchmarkChannel m l = 25 / (26 * 10 ^ 10)) :=
  ⟨fun _ _ ↦ by
     rw [gammaDL_def]; simp [section6BenchmarkNetwork, section6BenchmarkChannel]; norm_num,
   fun _ _ ↦ by
     rw [gammaUL_def]; simp [section6BenchmarkNetwork, section6BenchmarkChannel]; norm_num⟩

/-! ### 2. Feasibility and Strict Metric Positivity on the Benchmark Network -/

private lemma benchmark_se_ge_one_fifth {sinr : ℝ} (hsinr : 1 / 5 ≤ sinr) :
    (1 / 5 : ℝ) ≤ prelogFactor section6BenchmarkNetwork * Real.logb 2 (1 + sinr) := by
  have hpre : prelogFactor section6BenchmarkNetwork = 196 / 200 := by
    rw [prelogFactor_def]; simp [section6BenchmarkNetwork]
  have hpow : (2 : ℝ) ≤ (1 + sinr) ^ 4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (6 / 5 : ℝ) ≤ 1 + sinr) 4)
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hpow
  rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow] at h1
  have hlog4 : (1 : ℝ) ≤ 4 * Real.logb 2 (1 + sinr) := by exact_mod_cast h1
  rw [hpre]; linarith

private lemma benchmark_hd_se_ge_one_fifth {sinr : ℝ} (hsinr : 1 ≤ sinr) :
    (1 / 5 : ℝ) ≤
      (1 / 2 : ℝ) * prelogFactor section6BenchmarkNetwork * Real.logb 2 (1 + sinr) := by
  have hpre : prelogFactor section6BenchmarkNetwork = 196 / 200 := by
    rw [prelogFactor_def]; simp [section6BenchmarkNetwork]
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
    (by linarith : (2 : ℝ) ≤ 1 + sinr)
  rw [Real.logb_self_eq_one (by norm_num)] at h1; rw [hpre]; linarith

/-- Non-vacuity: `section6BenchmarkPoint` satisfies `IsFeasibleSE` with `S_{QoS} = 1 / 5`. -/
theorem section6Benchmark_isFeasibleSE :
    IsFeasibleSE section6BenchmarkNetwork section6BenchmarkChannel
      (fun _ ↦ 1 / 5) (fun _ ↦ 1 / 5) section6BenchmarkPoint := by
  rw [isFeasibleSE_iff, isBinaryMode_iff, isFeasibleBase_iff]
  refine ⟨fun m ↦ by simp [section6BenchmarkPoint]; omega,
    ⟨fun m ↦ by simp [section6BenchmarkPoint]; split_ifs <;> norm_num,
     fun m _ ↦ by simp [section6BenchmarkPoint]; split_ifs <;> norm_num,
     fun m ha _ ↦ by simp [section6BenchmarkPoint] at ha ⊢; omega,
     fun m ↦ ?_, fun _ ↦ by simp [section6BenchmarkPoint],
     fun _ _ ↦ by simp [section6BenchmarkPoint]⟩, fun l ↦ ?_, fun k ↦ ?_⟩
  · rw [benchmark_sumDL]; simp only [benchmark_gamma_eq.1]
    simp [section6BenchmarkPoint, section6BenchmarkNetwork]; split_ifs <;> norm_num
  · rw [ulSE_def]; refine benchmark_se_ge_one_fifth ?_
    rw [ulSINR_def, ulSignalNum_def, ulInterferencePlusNoise_def]
    simp only [benchmark_sumAPs, benchmark_sumUL, benchmark_sumDL,
      benchmark_gamma_eq.1, benchmark_gamma_eq.2]
    simp [section6BenchmarkNetwork, section6BenchmarkChannel, section6BenchmarkPoint]; norm_num
  · rw [dlSE_def]; refine benchmark_se_ge_one_fifth ?_
    rw [dlSINR_def, dlSignalStrength_def, dlInterferencePlusNoise_def,
      mul_pow, mul_pow, Real.sq_sqrt section6BenchmarkChannel.dlMaxPower_pos.le]
    simp only [benchmark_sumAPs, benchmark_sumDL, benchmark_sumUL, benchmark_gamma_eq.1]
    simp [section6BenchmarkNetwork, section6BenchmarkChannel, section6BenchmarkPoint]; norm_num

/-- Non-vacuity: `section6BenchmarkPoint` satisfies `IsFeasibleEE` with `S_{QoS} = 1 / 5`. -/
theorem section6Benchmark_isFeasibleEE :
    IsFeasibleEE section6BenchmarkNetwork section6BenchmarkChannel
      (fun _ ↦ 1 / 5) (fun _ ↦ 1 / 5) section6BenchmarkPoint := by
  rw [isFeasibleEE_iff]; exact section6Benchmark_isFeasibleSE

/-- Strict positivity of both total uplink SE and total downlink SE at `section6BenchmarkPoint`. -/
theorem section6Benchmark_ulSE_dlSE_pos :
    0 < (∑ l, ulSE section6BenchmarkNetwork section6BenchmarkChannel section6BenchmarkPoint l) ∧
    0 < (∑ k, dlSE section6BenchmarkNetwork section6BenchmarkChannel section6BenchmarkPoint k) := by
  obtain ⟨_, _, hul, hdl⟩ := (isFeasibleSE_iff _ _ _ _ _).mp section6Benchmark_isFeasibleSE
  exact ⟨by rw [benchmark_sumUL]; linarith [hul ⟨0, by decide⟩, hul ⟨1, by decide⟩],
    by rw [benchmark_sumDL]; linarith [hdl ⟨0, by decide⟩, hdl ⟨1, by decide⟩]⟩

/-- Strict positivity of total UL SE, total DL SE, `sumSE`, `totalPower`, `energyEfficiency`, and
`energyEfficiencyFullBH` at `section6BenchmarkPoint`. -/
theorem section6Benchmark_metrics_pos :
    0 < (∑ l, ulSE section6BenchmarkNetwork section6BenchmarkChannel section6BenchmarkPoint l) ∧
    0 < (∑ k, dlSE section6BenchmarkNetwork section6BenchmarkChannel section6BenchmarkPoint k) ∧
    0 < sumSE section6BenchmarkNetwork section6BenchmarkChannel section6BenchmarkPoint ∧
    0 < totalPower section6BenchmarkNetwork section6BenchmarkChannel
      section6BenchmarkPower section6BenchmarkPoint ∧
    0 < energyEfficiency section6BenchmarkNetwork section6BenchmarkChannel
      section6BenchmarkPower section6BenchmarkPoint ∧
    0 < energyEfficiencyFullBH section6BenchmarkNetwork section6BenchmarkChannel
      section6BenchmarkPower section6BenchmarkPoint := by
  obtain ⟨hul_pos, hdl_pos⟩ := section6Benchmark_ulSE_dlSE_pos
  have hse : 0 < sumSE section6BenchmarkNetwork section6BenchmarkChannel
      section6BenchmarkPoint := by
    rw [sumSE_def]; linarith
  have heff : 0 < effectiveCircuitAndTxPower section6BenchmarkNetwork section6BenchmarkChannel
      section6BenchmarkPower section6BenchmarkPoint := by
    rw [effectiveCircuitAndTxPower_def, fixedUEPower_def]
    simp only [benchmark_sumAPs, benchmark_sumUL, benchmark_sumDL, benchmark_gamma_eq.1]
    simp [section6BenchmarkNetwork, section6BenchmarkChannel, section6BenchmarkPower,
      section6BenchmarkPoint]; norm_num
  have hbh : 0 ≤ backhaulPower section6BenchmarkNetwork section6BenchmarkChannel
      section6BenchmarkPower section6BenchmarkPoint := by
    rw [backhaulPower_def]
    refine mul_nonneg section6BenchmarkNetwork.bandwidth_pos.le (Finset.sum_nonneg fun m _ ↦ ?_)
    have ha : 0 ≤ section6BenchmarkPoint.a m := by
      simp [section6BenchmarkPoint]; split_ifs <;> norm_num
    have hb : 0 ≤ section6BenchmarkPoint.b m := by
      simp [section6BenchmarkPoint]; split_ifs <;> norm_num
    exact mul_nonneg (add_nonneg (mul_nonneg hb hul_pos.le) (mul_nonneg ha hdl_pos.le))
      (section6BenchmarkPower.backhaulTraffic_nonneg m)
  have htot : 0 < totalPower section6BenchmarkNetwork section6BenchmarkChannel
      section6BenchmarkPower section6BenchmarkPoint := by rw [totalPower_def]; linarith
  have hbhf : 0 ≤ backhaulPowerFull section6BenchmarkNetwork section6BenchmarkChannel
      section6BenchmarkPower section6BenchmarkPoint := by
    rw [backhaulPowerFull_def]
    exact mul_nonneg section6BenchmarkNetwork.bandwidth_pos.le (Finset.sum_nonneg fun m _ ↦
      mul_nonneg hse.le (section6BenchmarkPower.backhaulTraffic_nonneg m))
  have htotf : 0 < totalPowerFullBH section6BenchmarkNetwork section6BenchmarkChannel
      section6BenchmarkPower section6BenchmarkPoint := by rw [totalPowerFullBH_def]; linarith
  have hee : 0 < energyEfficiency section6BenchmarkNetwork section6BenchmarkChannel
      section6BenchmarkPower section6BenchmarkPoint := by
    rw [energyEfficiency_def]
    exact div_pos (mul_pos section6BenchmarkNetwork.bandwidth_pos hse)
      (mul_pos (prelogFactor_pos _) htot)
  have heef : 0 < energyEfficiencyFullBH section6BenchmarkNetwork section6BenchmarkChannel
      section6BenchmarkPower section6BenchmarkPoint := by
    rw [energyEfficiencyFullBH_def]
    exact div_pos (mul_pos section6BenchmarkNetwork.bandwidth_pos hse)
      (mul_pos (prelogFactor_pos _) htotf)
  exact ⟨hul_pos, hdl_pos, hse, htot, hee, heef⟩

private lemma benchmarkHD_isFeasibleSEHD :
    IsFeasibleSEHD section6BenchmarkNetwork section6BenchmarkChannel
      (fun _ ↦ 1 / 5) (fun _ ↦ 1 / 5) benchmarkHDPoint := by
  rw [isFeasibleSEHD_iff, isFeasibleBaseHD_iff]
  refine ⟨⟨fun _ _ ↦ by simp [benchmarkHDPoint], fun m ↦ ?_, fun _ ↦ by simp [benchmarkHDPoint],
    fun _ _ ↦ by simp [benchmarkHDPoint]⟩, fun l ↦ ?_, fun k ↦ ?_⟩
  · rw [benchmark_sumDL]; simp only [benchmark_gamma_eq.1]
    simp [benchmarkHDPoint, section6BenchmarkNetwork]; norm_num
  · rw [ulSEHD_def]; refine benchmark_hd_se_ge_one_fifth ?_
    rw [ulSINRHD_def]
    simp only [benchmark_sumAPs, benchmark_sumUL, benchmark_gamma_eq.2]
    simp [section6BenchmarkNetwork, section6BenchmarkChannel, benchmarkHDPoint]; norm_num
  · rw [dlSEHD_def]; refine benchmark_hd_se_ge_one_fifth ?_
    rw [dlSINRHD_def]
    simp only [benchmark_sumAPs, benchmark_sumDL, benchmark_gamma_eq.1]
    simp [section6BenchmarkNetwork, section6BenchmarkChannel, benchmarkHDPoint]; norm_num

private lemma benchmarkFD_isFeasibleSEFD :
    IsFeasibleSEFD section6BenchmarkNetwork section6BenchmarkChannel
      section6BenchmarkFullDuplex (fun _ ↦ 1 / 5) (fun _ ↦ 1 / 5) benchmarkFDPoint := by
  rw [isFeasibleSEFD_iff, isFeasibleBaseFD_iff]
  refine ⟨⟨fun _ _ ↦ by simp [benchmarkFDPoint], fun m ↦ ?_, fun _ ↦ by simp [benchmarkFDPoint],
    fun _ _ ↦ by simp [benchmarkFDPoint]⟩, fun l ↦ ?_, fun k ↦ ?_⟩
  · rw [benchmark_sumDL]; simp only [benchmark_gamma_eq.1]
    simp [benchmarkFDPoint, section6BenchmarkFullDuplex]; norm_num
  · rw [ulSEFD_def]; refine benchmark_se_ge_one_fifth ?_
    rw [ulSINRFD_def]
    simp only [benchmark_sumAPs, benchmark_sumUL, benchmark_sumDL,
      benchmark_gamma_eq.1, benchmark_gamma_eq.2]
    simp [section6BenchmarkChannel, section6BenchmarkFullDuplex, benchmarkFDPoint]; norm_num
  · rw [dlSEFD_def]; refine benchmark_se_ge_one_fifth ?_
    rw [dlSignalFD_def, dlInterferenceFD_def, mul_pow, mul_pow,
      Real.sq_sqrt section6BenchmarkChannel.dlMaxPower_pos.le]
    simp only [benchmark_sumAPs, benchmark_sumDL, benchmark_sumUL, benchmark_gamma_eq.1]
    simp [section6BenchmarkChannel, section6BenchmarkFullDuplex, benchmarkFDPoint]; norm_num

/-- Non-vacuity of `IsFeasibleSEHD` and `IsFeasibleSEFD` on `section6BenchmarkNetwork`
(`S_{QoS} = 1 / 5`). -/
theorem section6Benchmark_baselines_feasible :
    (∃ x, IsFeasibleSEHD section6BenchmarkNetwork section6BenchmarkChannel
      (fun _ ↦ 1 / 5) (fun _ ↦ 1 / 5) x) ∧
    (∃ x, IsFeasibleSEFD section6BenchmarkNetwork section6BenchmarkChannel
      section6BenchmarkFullDuplex (fun _ ↦ 1 / 5) (fun _ ↦ 1 / 5) x) :=
  ⟨⟨benchmarkHDPoint, benchmarkHD_isFeasibleSEHD⟩, ⟨benchmarkFDPoint, benchmarkFD_isFeasibleSEFD⟩⟩

/-! ### 3. Baseline Formula Discrepancy Counterexamples -/

/-- Genuine `IsFeasibleSEHD` witness (`B ≠ 1`) separating `totalPowerHDPrinted`
and `totalPowerHD`. -/
theorem exists_totalPowerHDPrinted_ne_totalPowerHD :
    ∃ (d : CellFreeDimensions) (c : ChannelStatistics d) (p : CircuitPowerRates d)
      (x : NAFDVariables d), d.bandwidth ≠ 1 ∧
      IsFeasibleSEHD d c (fun _ ↦ 1 / 5) (fun _ ↦ 1 / 5) x ∧
      totalPowerHDPrinted d c p x ≠ totalPowerHD d c p x := by
  refine ⟨section6BenchmarkNetwork, section6BenchmarkChannel, section6BenchmarkPower,
    benchmarkHDPoint, by simp [section6BenchmarkNetwork], benchmarkHD_isFeasibleSEHD, ?_⟩
  obtain ⟨_, hul, hdl⟩ := (isFeasibleSEHD_iff _ _ _ _ _).mp benchmarkHD_isFeasibleSEHD
  have hse : 0 < sumSEHD section6BenchmarkNetwork section6BenchmarkChannel benchmarkHDPoint := by
    rw [sumSEHD_def, benchmark_sumUL, benchmark_sumDL]
    linarith [hul ⟨0, by decide⟩, hul ⟨1, by decide⟩, hdl ⟨0, by decide⟩, hdl ⟨1, by decide⟩]
  have hdiff := (totalPowerHD_sub_printed section6BenchmarkNetwork section6BenchmarkChannel
    section6BenchmarkPower benchmarkHDPoint).1
  have hB : section6BenchmarkNetwork.bandwidth = 50_000_000 := rfl
  have hbt (m : Fin section6BenchmarkNetwork.numAPs) :
      section6BenchmarkPower.backhaulTraffic m = 1 / 4_000_000_000 := rfl
  rw [hB, benchmark_sumAPs] at hdiff; simp only [hbt] at hdiff; intro heq; linarith

/-- Genuine `IsFeasibleSEFD` witness (`B ≠ 1`) separating `totalPowerFDPrinted`
and `totalPowerFD`. -/
theorem exists_totalPowerFDPrinted_ne_totalPowerFD :
    ∃ (d : CellFreeDimensions) (c : ChannelStatistics d) (p : CircuitPowerRates d)
      (fd : FullDuplexHardware d) (x : NAFDVariables d), d.bandwidth ≠ 1 ∧
      IsFeasibleSEFD d c fd (fun _ ↦ 1 / 5) (fun _ ↦ 1 / 5) x ∧
      totalPowerFDPrinted d c p fd x ≠ totalPowerFD d c p fd x := by
  refine ⟨section6BenchmarkNetwork, section6BenchmarkChannel, section6BenchmarkPower,
    section6BenchmarkFullDuplex, benchmarkFDPoint, by simp [section6BenchmarkNetwork],
    benchmarkFD_isFeasibleSEFD, ?_⟩
  obtain ⟨_, hul, hdl⟩ := (isFeasibleSEFD_iff _ _ _ _ _ _).mp benchmarkFD_isFeasibleSEFD
  have hse : 0 < sumSEFD section6BenchmarkNetwork section6BenchmarkChannel
      section6BenchmarkFullDuplex benchmarkFDPoint := by
    rw [sumSEFD_def, benchmark_sumUL, benchmark_sumDL]
    linarith [hul ⟨0, by decide⟩, hul ⟨1, by decide⟩, hdl ⟨0, by decide⟩, hdl ⟨1, by decide⟩]
  have hdiff := (totalPowerFD_sub_printed section6BenchmarkNetwork section6BenchmarkChannel
    section6BenchmarkPower section6BenchmarkFullDuplex benchmarkFDPoint).1
  have hB : section6BenchmarkNetwork.bandwidth = 50_000_000 := rfl
  have hbt (m : Fin section6BenchmarkNetwork.numAPs) :
      section6BenchmarkPower.backhaulTraffic m = 1 / 4_000_000_000 := rfl
  rw [hB, benchmark_sumAPs] at hdiff; simp only [hbt] at hdiff; intro heq; linarith

/-- Genuine `IsFeasibleBaseFD` witnesses separating `ulSINRFDPrinted` (`\eqref{eq:SINRulFD}`) from
`ulSINRFD` both when `N_t ≠ N_r` (`\sigma_{\SI}^2 = 0`) and when `\sigma_{\SI}^2 > 0`
(`N_t = N_r`). -/
theorem exists_ulSINRFDPrinted_ne_ulSINRFD :
    (∃ (d : CellFreeDimensions) (c : ChannelStatistics d) (fd : FullDuplexHardware d)
      (x : NAFDVariables d) (l : Fin d.numULUsers),
      fd.numTxAntennas ≠ fd.numRxAntennas ∧ fd.residualSIPower = 0 ∧
      IsFeasibleBaseFD c fd x ∧ ulSINRFDPrinted c fd x l ≠ ulSINRFD c fd x l) ∧
    (∃ (d : CellFreeDimensions) (c : ChannelStatistics d) (fd : FullDuplexHardware d)
      (x : NAFDVariables d) (l : Fin d.numULUsers),
      fd.numTxAntennas = fd.numRxAntennas ∧ 0 < fd.residualSIPower ∧
      IsFeasibleBaseFD c fd x ∧ ulSINRFDPrinted c fd x l ≠ ulSINRFD c fd x l) := by
  refine ⟨?_, ?_⟩
  · let d3 : CellFreeDimensions :=
      ⟨2, 1, 1, 3, 4, 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num, by norm_num⟩
    let c3 : ChannelStatistics d3 :=
      ⟨1 / 2, 1, 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 0, fun m i ↦ if m = i then 0 else 1,
        by norm_num, by norm_num, by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
        fun _ _ ↦ le_rfl, fun _ _ ↦ by split_ifs <;> norm_num, fun _ ↦ by simp⟩
    let fd3 : FullDuplexHardware d3 :=
      ⟨2, 1, rfl, by norm_num, by norm_num, 0, le_rfl, fun _ ↦ 0, fun _ ↦ le_rfl⟩
    let x3 : NAFDVariables d3 := ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ 1⟩
    have hγDL (m : Fin d3.numAPs) (k : Fin d3.numDLUsers) : gammaDL c3 m k = 1 / 2 := by
      rw [gammaDL_def]; simp [d3, c3]; norm_num
    have hγUL (m : Fin d3.numAPs) (l : Fin d3.numULUsers) : gammaUL c3 m l = 1 / 2 := by
      rw [gammaUL_def]; simp [d3, c3]; norm_num
    refine ⟨d3, c3, fd3, x3, ⟨0, by decide⟩, by simp [fd3], rfl, ?_, ?_⟩
    · rw [isFeasibleBaseFD_iff]
      refine ⟨fun _ _ ↦ by simp [x3], fun m ↦ ?_, fun _ ↦ by simp [x3], fun _ _ ↦ by simp [x3]⟩
      change (∑ k : Fin 1, gammaDL c3 m k * (x3.theta m k) ^ 2) ≤ 1 / (fd3.numTxAntennas : ℝ)
      rw [Fin.sum_univ_one, hγDL]; simp [x3, fd3]
    · rw [ulSINRFDPrinted_def, ulSINRFD_def]
      simp only [benchmark_sum2 (n := d3.numAPs) rfl, hγUL, hγDL]; simp [c3, fd3, x3]; norm_num
  · refine ⟨section6BenchmarkNetwork, section6BenchmarkChannel, section6BenchmarkFullDuplex,
      benchmarkFDPoint, ⟨0, by decide⟩, rfl, by simp [section6BenchmarkFullDuplex],
      ((isFeasibleSEFD_iff _ _ _ _ _ _).mp benchmarkFD_isFeasibleSEFD).1, ?_⟩
    rw [ulSINRFDPrinted_def, ulSINRFD_def]
    simp only [benchmark_sumAPs, benchmark_sumUL, benchmark_sumDL,
      benchmark_gamma_eq.1, benchmark_gamma_eq.2]
    simp [section6BenchmarkChannel, section6BenchmarkFullDuplex, benchmarkFDPoint]; norm_num

end

end Papers.arxiv_2304_07161
