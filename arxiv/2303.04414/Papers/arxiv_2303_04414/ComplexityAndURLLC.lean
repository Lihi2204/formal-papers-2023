/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malong Ke, Zhen Gao, Mingyu Zhou, Dezhi
   Zheng, Derrick Wing Kwan Ng, H. Vincent Poor, "Next-Generation URLLC with Massive Devices: A
   Unified Semi-Blind Detection Framework for Sourced and Unsourced Random Access",
   arXiv:2303.04414 (v2), https://arxiv.org/abs/2303.04414. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2303_04414.SICAndCoding

/-!
# Computational Complexity, URLLC Enhancements, and Performance Metrics

Formalization of the computational complexity expressions (`Section V-E`), multi-carrier and
concurrent-access URLLC complexity, 5G NR flexible frame slot/subframe durations, adaptive
transmit power control (`Section VII`), and BER, non-coherent payload efficiency, and
transmission latency metrics (`Section VIII`) of `arXiv:2303.04414v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_04414.ampComplexity`, `Papers.arxiv_2303_04414.lsComplexity`,
  `Papers.arxiv_2303_04414.svdComplexity`, `Papers.arxiv_2303_04414.initComplexity`,
  `Papers.arxiv_2303_04414.jcseComplexity`, `Papers.arxiv_2303_04414.resComplexity`,
  `Papers.arxiv_2303_04414.sicComplexitySourced`,
  `Papers.arxiv_2303_04414.sicComplexityUnsourced`,
  `Papers.arxiv_2303_04414.jcseComplexity_le_of_le`,
  `Papers.arxiv_2303_04414.sicComplexityUnsourced_le_sourced`.
* `Papers.arxiv_2303_04414.multiCarrierComplexity`,
  `Papers.arxiv_2303_04414.urllcEnhancedComplexity`,
  `Papers.arxiv_2303_04414.nrSymbolsPerSlot`,
  `Papers.arxiv_2303_04414.nrSlotDurationSec`,
  `Papers.arxiv_2303_04414.nrSubframeDurationSec`,
  `Papers.arxiv_2303_04414.nrSubframeDurationSec_eq_one_ms`,
  `Papers.arxiv_2303_04414.atpcPower`,
  `Papers.arxiv_2303_04414.atpc_equalizes_rxPower`.
* `Papers.arxiv_2303_04414.berBitErrors`, `Papers.arxiv_2303_04414.berMetric`,
  `Papers.arxiv_2303_04414.berMetric_nonneg_le_one`,
  `Papers.arxiv_2303_04414.berMetric_eq_zero_iff`,
  `Papers.arxiv_2303_04414.payloadEfficiencyNCD`,
  `Papers.arxiv_2303_04414.txLatencyNCD`,
  `Papers.arxiv_2303_04414.txLatencySBD`.

## Source correspondence

- `cmplt_amp`, `cmplt_ls`, `cmplt_svd`, `cmplt_init`, `cmplt_jcse`, `cmplt_basic`, `cmplt_mc`,
  `URLLC`, `Fig_FlxFrameStr`, `Eq_BER`, `Eq_PE1`, `Eq_delayNCD`, and `Eq_delaySBD` in
  `manuscript.tex` (`arXiv:2303.04414v2`).
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2303_04414

/-! ### Section V-E Computational Complexity Functions -/

section ComputationalComplexity

/-- Computational complexity `C_amp(N, K, L_p, U_a)` of AMP-based joint ADD and CE (`cmplt_amp`,
`manuscript.tex:954`). -/
def ampComplexity (N K Lp Ua : ℕ) : ℕ :=
  Ua * (4 * N * K * Lp + 3 * K * Lp + 16 * N * Lp + 20 * N * K)

/-- Defining equation for `ampComplexity`. -/
theorem ampComplexity_def (N K Lp Ua : ℕ) :
    ampComplexity N K Lp Ua =
      Ua * (4 * N * K * Lp + 3 * K * Lp + 16 * N * Lp + 20 * N * K) := (rfl)

/-- Computational complexity `C_ls(N, K_a, L_d)` of LS-based coherent data detection (`cmplt_ls`,
`manuscript.tex:960`). -/
def lsComplexity (N Ka Ld : ℕ) : ℕ :=
  Ka ^ 3 + N * Ka ^ 2 + N * Ka * Ld

/-- Defining equation for `lsComplexity`. -/
theorem lsComplexity_def (N Ka Ld : ℕ) :
    lsComplexity N Ka Ld = Ka ^ 3 + N * Ka ^ 2 + N * Ka * Ld := (rfl)

/-- Computational complexity `C_svd(N, L)` of SVD-based rank selection (`cmplt_svd`,
`manuscript.tex:971`). -/
def svdComplexity (N L : ℕ) : ℕ :=
  2 * N * L ^ 2 + L ^ 3 + L + N * L

/-- Defining equation for `svdComplexity`. -/
theorem svdComplexity_def (N L : ℕ) :
    svdComplexity N L = 2 * N * L ^ 2 + L ^ 3 + L + N * L := (rfl)

/-- Computational complexity `C_init(N, K, K_a, L, L_r, U_a)` of RI-aided initialization
(`cmplt_init`, `manuscript.tex:977`). -/
def initComplexity (N K Ka L Lr Ua : ℕ) : ℕ :=
  ampComplexity N K Lr Ua + lsComplexity N Ka (L - Lr)

/-- Defining equation for `initComplexity`. -/
theorem initComplexity_def (N K Ka L Lr Ua : ℕ) :
    initComplexity N K Ka L Lr Ua =
      ampComplexity N K Lr Ua + lsComplexity N Ka (L - Lr) := (rfl)

/-- Computational complexity `C_jcse(N, K_a, L, U)` of BiG-AMP-based JCSE (`cmplt_jcse`,
`manuscript.tex:983`). -/
def jcseComplexity (N Ka L U : ℕ) : ℕ :=
  U * (N * Ka + Ka * L + N * L)

/-- Defining equation for `jcseComplexity`. -/
theorem jcseComplexity_def (N Ka L U : ℕ) :
    jcseComplexity N Ka L U = U * (N * Ka + Ka * L + N * L) := (rfl)

/-- Computational complexity `C_res(N, |Â^{j-1}|_c, L)` for residual signal cancellation
(`manuscript.tex:997`). -/
def resComplexity (N AprevCard L : ℕ) : ℕ :=
  N * AprevCard * L

/-- Overall SIC semi-blind detection complexity for sourced RA over `J` iterations with per-step
estimated active counts `Khat` and prior detected counts `Aprev` (`cmplt_basic`,
`manuscript.tex:993-996`). -/
def sicComplexitySourced (N K L Lr Ua U J : ℕ) (Khat Aprev : Fin J → ℕ) : ℕ :=
  ∑ j : Fin J,
    (svdComplexity N L + initComplexity N K (Khat j) L Lr Ua +
      jcseComplexity N (Khat j) L U + resComplexity N (Aprev j) L)

/-- Defining equation for `sicComplexitySourced`. -/
theorem sicComplexitySourced_def (N K L Lr Ua U J : ℕ) (Khat Aprev : Fin J → ℕ) :
    sicComplexitySourced N K L Lr Ua U J Khat Aprev =
      ∑ j : Fin J,
        (svdComplexity N L + initComplexity N K (Khat j) L Lr Ua +
          jcseComplexity N (Khat j) L U + resComplexity N (Aprev j) L) := (rfl)

/-- Overall SIC semi-blind detection complexity for unsourced RA, omitting RI-aided initialization
(`manuscript.tex:998`). -/
def sicComplexityUnsourced (N L U J : ℕ) (Khat Aprev : Fin J → ℕ) : ℕ :=
  ∑ j : Fin J,
    (svdComplexity N L + jcseComplexity N (Khat j) L U + resComplexity N (Aprev j) L)

/-- Defining equation for `sicComplexityUnsourced`. -/
theorem sicComplexityUnsourced_def (N L U J : ℕ) (Khat Aprev : Fin J → ℕ) :
    sicComplexityUnsourced N L U J Khat Aprev =
      ∑ j : Fin J,
        (svdComplexity N L + jcseComplexity N (Khat j) L U + resComplexity N (Aprev j) L) :=
  (rfl)

/-- Monotonicity of `jcseComplexity` in the active device count: `K_a ≤ K` implies
`C_jcse(N, K_a, L, U) ≤ C_jcse(N, K, L, U)`. -/
theorem jcseComplexity_le_of_le {N Ka K L U : ℕ} (hKa : Ka ≤ K) :
    jcseComplexity N Ka L U ≤ jcseComplexity N K L U := by
  rw [jcseComplexity_def, jcseComplexity_def]
  gcongr

/-- Monotonicity of `lsComplexity` in the active device count. -/
theorem lsComplexity_le_of_le {N Ka K Ld : ℕ} (hKa : Ka ≤ K) :
    lsComplexity N Ka Ld ≤ lsComplexity N K Ld := by
  rw [lsComplexity_def, lsComplexity_def]
  gcongr

/-- Sourced SIC complexity decomposes into unsourced SIC complexity plus the sum of per-iteration
RI-aided initialization complexities. -/
theorem sicComplexitySourced_eq_unsourced_add (N K L Lr Ua U J : ℕ)
    (Khat Aprev : Fin J → ℕ) :
    sicComplexitySourced N K L Lr Ua U J Khat Aprev =
      sicComplexityUnsourced N L U J Khat Aprev +
        ∑ j : Fin J, initComplexity N K (Khat j) L Lr Ua := by
  rw [sicComplexitySourced_def, sicComplexityUnsourced_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  omega

/-- Unsourced SIC complexity never exceeds sourced SIC complexity (`manuscript.tex:998`). -/
theorem sicComplexityUnsourced_le_sourced (N K L Lr Ua U J : ℕ)
    (Khat Aprev : Fin J → ℕ) :
    sicComplexityUnsourced N L U J Khat Aprev ≤
      sicComplexitySourced N K L Lr Ua U J Khat Aprev := by
  rw [sicComplexitySourced_eq_unsourced_add]
  exact Nat.le_add_right _ _

end ComputationalComplexity

/-! ### Section VII URLLC Enhancements: Multi-Carrier, Frame Structure, and ATPC -/

section URLLCEnhancements

/-- Computational complexity `C_mc` of multi-carrier semi-blind detection across `N_sc`
subcarriers (`cmplt_mc`, `manuscript.tex:1066-1069`), where `L_sc = (L - L_r) / N_sc`,
`L_1 = L_sc + L_r`, and `L_2 = L_sc + L_r - L_i`. -/
def multiCarrierComplexity (N K Ka L Lr Li Ua U Nsc J : ℕ)
    (Khat Aprev : Fin J → ℕ) : ℕ :=
  let Lsc := (L - Lr) / Nsc
  let L1 := Lsc + Lr
  let L2 := Lsc + Lr - Li
  sicComplexitySourced N K L1 Lr Ua U J Khat Aprev +
    (Nsc - 1) * (svdComplexity N L2 + jcseComplexity N Ka L2 U)

/-- Defining equation for `multiCarrierComplexity`. -/
theorem multiCarrierComplexity_def (N K Ka L Lr Li Ua U Nsc J : ℕ)
    (Khat Aprev : Fin J → ℕ) :
    multiCarrierComplexity N K Ka L Lr Li Ua U Nsc J Khat Aprev =
      let Lsc := (L - Lr) / Nsc
      let L1 := Lsc + Lr
      let L2 := Lsc + Lr - Li
      sicComplexitySourced N K L1 Lr Ua U J Khat Aprev +
        (Nsc - 1) * (svdComplexity N L2 + jcseComplexity N Ka L2 U) := (rfl)

/-- For single-carrier deployment (`N_sc = 1`) with `L_r ≤ L`, `multiCarrierComplexity` reduces
to `sicComplexitySourced`. -/
theorem multiCarrierComplexity_one {N K Ka L Lr Li Ua U J : ℕ} (hLr : Lr ≤ L)
    (Khat Aprev : Fin J → ℕ) :
    multiCarrierComplexity N K Ka L Lr Li Ua U 1 J Khat Aprev =
      sicComplexitySourced N K L Lr Ua U J Khat Aprev := by
  simp only [multiCarrierComplexity_def, Nat.div_one, Nat.sub_self, zero_mul, add_zero]
  rw [Nat.sub_add_cancel hLr]

/-- Overall computational complexity `N_b * C_mc(...)` of the URLLC-enhanced semi-blind
detection framework with `N_b` concurrent sub-bands (`manuscript.tex:1105`). -/
def urllcEnhancedComplexity (Nb N K Ka L Lr Li Ua U Nsc J : ℕ)
    (Khat Aprev : Fin J → ℕ) : ℕ :=
  Nb * multiCarrierComplexity N K Ka L Lr Li Ua U Nsc J Khat Aprev

/-- Without sub-band repetition (`N_b = 1`), `urllcEnhancedComplexity` equals
`multiCarrierComplexity`. -/
theorem urllcEnhancedComplexity_one (N K Ka L Lr Li Ua U Nsc J : ℕ)
    (Khat Aprev : Fin J → ℕ) :
    urllcEnhancedComplexity 1 N K Ka L Lr Li Ua U Nsc J Khat Aprev =
      multiCarrierComplexity N K Ka L Lr Li Ua U Nsc J Khat Aprev :=
  one_mul _

/-- Number of OFDM symbols per 5G NR slot (`manuscript.tex:1090`, `Fig7.pdf`). -/
def nrSymbolsPerSlot : ℕ := 14

/-- Duration (in seconds) of a 14-symbol 5G NR slot at subcarrier spacing `scsHz` Hz
(`manuscript.tex:1091-1093`, `Fig7.pdf`): `15 / scsHz`, yielding `1 ms` at `15 kHz` and
`62.5 μs` at `240 kHz`. -/
def nrSlotDurationSec (scsHz : ℝ) : ℝ :=
  15 / scsHz

/-- Duration (in seconds) of a 5G NR subframe at numerology `μ` (`scsHz = 15000 * 2 ^ μ` Hz)
containing `2 ^ μ` slots of 14 OFDM symbols (`manuscript.tex:1089`, `Fig7.pdf`). -/
def nrSubframeDurationSec (μ : ℕ) : ℝ :=
  (2 ^ μ : ℝ) * nrSlotDurationSec (15000 * (2 ^ μ : ℝ))

/-- At `15 kHz` SCS (`15000 Hz`), a 14-symbol slot spans `1 ms = 1 / 1000 s`
(`manuscript.tex:1092`, `Fig7.pdf`). -/
theorem nrSlotDurationSec_15kHz : nrSlotDurationSec 15000 = 1 / 1000 := by
  unfold nrSlotDurationSec; norm_num

/-- At `240 kHz` SCS (`240000 Hz`), a 14-symbol mini-slot spans `62.5 μs = 1 / 16000 s`
(`manuscript.tex:1093`). -/
theorem nrSlotDurationSec_240kHz : nrSlotDurationSec 240000 = 1 / 16000 := by
  unfold nrSlotDurationSec; norm_num

/-- Increasing the subcarrier spacing monotonically reduces the 14-symbol slot/TTI duration. -/
theorem nrSlotDurationSec_anti {scs₁ scs₂ : ℝ} (h1 : 0 < scs₁) (hle : scs₁ ≤ scs₂) :
    nrSlotDurationSec scs₂ ≤ nrSlotDurationSec scs₁ :=
  div_le_div_of_nonneg_left (by norm_num) h1 hle

/-- Every 5G NR subframe across all numerologies `μ` has duration `1 ms = 1 / 1000 s`
(10 subframes per `10 ms` radio frame, `manuscript.tex:1089`). -/
theorem nrSubframeDurationSec_eq_one_ms (μ : ℕ) :
    nrSubframeDurationSec μ = 1 / 1000 := by
  unfold nrSubframeDurationSec nrSlotDurationSec
  have hpow : (2 ^ μ : ℝ) ≠ 0 := pow_ne_zero μ (by norm_num)
  field_simp
  norm_num

/-- Adaptive transmit power control (ATPC) power allocation
`P_k = P_max * d_k ^ α̃ / d_max ^ α̃` (`manuscript.tex:1113`). -/
def atpcPower (Pmax dk dmax alphaTilde : ℝ) : ℝ :=
  Pmax * dk ^ alphaTilde / dmax ^ alphaTilde

/-- Defining equation for `atpcPower`. -/
theorem atpcPower_def (Pmax dk dmax alphaTilde : ℝ) :
    atpcPower Pmax dk dmax alphaTilde = Pmax * dk ^ alphaTilde / dmax ^ alphaTilde := (rfl)

/-- Nonnegativity of `atpcPower` for nonnegative `P_max`, `d_k`, and `d_max`. -/
theorem atpcPower_nonneg {Pmax dk dmax alphaTilde : ℝ} (hP : 0 ≤ Pmax) (hdk : 0 ≤ dk)
    (hdmax : 0 ≤ dmax) : 0 ≤ atpcPower Pmax dk dmax alphaTilde := by
  rw [atpcPower_def]
  have h1 : 0 ≤ dk ^ alphaTilde := Real.rpow_nonneg hdk alphaTilde
  have h2 : 0 ≤ dmax ^ alphaTilde := Real.rpow_nonneg hdmax alphaTilde
  positivity

/-- For any device inside the cell (`0 ≤ d_k ≤ d_max`, `0 < d_max`) and `0 ≤ α̃`,
`atpcPower` never exceeds `P_max`. -/
theorem atpcPower_le_Pmax {Pmax dk dmax alphaTilde : ℝ} (hP : 0 ≤ Pmax) (hdk : 0 ≤ dk)
    (hdle : dk ≤ dmax) (hdmax : 0 < dmax) (halpha : 0 ≤ alphaTilde) :
    atpcPower Pmax dk dmax alphaTilde ≤ Pmax := by
  rw [atpcPower_def, div_le_iff₀ (Real.rpow_pos_of_pos hdmax alphaTilde)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hdk hdle halpha) hP

/-- Exact received-power / SNR equalization under ATPC (`manuscript.tex:1113-1115`): for any
devices at positive distances `d₁, d₂ > 0` with path-loss gain `g₀ / d_k ^ α̃`, the received
signal power `P_k * (g₀ / d_k ^ α̃)` equals `P_max * g₀ / d_max ^ α̃` independently of distance. -/
theorem atpc_equalizes_rxPower {Pmax d₁ d₂ dmax alphaTilde g₀ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    atpcPower Pmax d₁ dmax alphaTilde * (g₀ / d₁ ^ alphaTilde) =
        Pmax * g₀ / dmax ^ alphaTilde ∧
      atpcPower Pmax d₁ dmax alphaTilde * (g₀ / d₁ ^ alphaTilde) =
        atpcPower Pmax d₂ dmax alphaTilde * (g₀ / d₂ ^ alphaTilde) := by
  have h1 : d₁ ^ alphaTilde ≠ 0 := (Real.rpow_pos_of_pos hd₁ alphaTilde).ne'
  have h2 : d₂ ^ alphaTilde ≠ 0 := (Real.rpow_pos_of_pos hd₂ alphaTilde).ne'
  have eq1 : atpcPower Pmax d₁ dmax alphaTilde * (g₀ / d₁ ^ alphaTilde) =
      Pmax * g₀ / dmax ^ alphaTilde := by rw [atpcPower_def]; field_simp
  have eq2 : atpcPower Pmax d₂ dmax alphaTilde * (g₀ / d₂ ^ alphaTilde) =
      Pmax * g₀ / dmax ^ alphaTilde := by rw [atpcPower_def]; field_simp
  exact ⟨eq1, eq1.trans eq2.symm⟩

end URLLCEnhancements

/-! ### Section VIII Remaining Performance and Latency Metrics -/

section RemainingMetrics

/-- Number of payload bit errors `‖[B]_{A ∩ Â, B_d} - [B̂]_{A ∩ Â, B_d}‖_0` across jointly
detected active devices (`Eq_BER`, `manuscript.tex:1195`). -/
def berBitErrors {K Bd : ℕ} (A Ahat : Finset (Fin K))
    (B Bhat : Fin K → Fin Bd → ZMod 2) : ℕ :=
  by classical exact
    (((A ∩ Ahat) ×ˢ (Finset.univ : Finset (Fin Bd))).filter
      fun kb ↦ B kb.1 kb.2 ≠ Bhat kb.1 kb.2).card

/-- Defining equation for `berBitErrors`. -/
theorem berBitErrors_def {K Bd : ℕ} (A Ahat : Finset (Fin K))
    (B Bhat : Fin K → Fin Bd → ZMod 2) :
    berBitErrors A Ahat B Bhat =
      by classical exact
        (((A ∩ Ahat) ×ˢ (Finset.univ : Finset (Fin Bd))).filter
          fun kb ↦ B kb.1 kb.2 ≠ Bhat kb.1 kb.2).card := (rfl)

/-- Bit error rate (`Eq_BER`, `manuscript.tex:1195`):
`BER = (‖[B]_{A ∩ Â, B_d} - [B̂]_{A ∩ Â, B_d}‖_0 + B_d |A \ Â|) / (K_a B_d)`. -/
def berMetric {K Bd : ℕ} (Ka : ℕ) (A Ahat : Finset (Fin K))
    (B Bhat : Fin K → Fin Bd → ZMod 2) : ℝ :=
  ((berBitErrors A Ahat B Bhat + Bd * (A \ Ahat).card : ℕ) : ℝ) / ((Ka * Bd : ℕ) : ℝ)

/-- Defining equation for `berMetric`. -/
theorem berMetric_def {K Bd : ℕ} (Ka : ℕ) (A Ahat : Finset (Fin K))
    (B Bhat : Fin K → Fin Bd → ZMod 2) :
    berMetric Ka A Ahat B Bhat =
      ((berBitErrors A Ahat B Bhat + Bd * (A \ Ahat).card : ℕ) : ℝ) / ((Ka * Bd : ℕ) : ℝ) :=
  (rfl)

/-- When `A.card = Ka`, the bit error rate satisfies `0 ≤ berMetric Ka A Ahat B Bhat ≤ 1`. -/
theorem berMetric_nonneg_le_one {K Bd Ka : ℕ} (A Ahat : Finset (Fin K))
    (B Bhat : Fin K → Fin Bd → ZMod 2) (hA : A.card = Ka) :
    0 ≤ berMetric Ka A Ahat B Bhat ∧ berMetric Ka A Ahat B Bhat ≤ 1 := by
  classical
  rw [berMetric_def]
  refine ⟨by positivity, ?_⟩
  have hbit : berBitErrors A Ahat B Bhat ≤ (A ∩ Ahat).card * Bd := by
    rw [berBitErrors_def]
    calc (((A ∩ Ahat) ×ˢ (Finset.univ : Finset (Fin Bd))).filter
            fun kb ↦ B kb.1 kb.2 ≠ Bhat kb.1 kb.2).card
      _ ≤ ((A ∩ Ahat) ×ˢ (Finset.univ : Finset (Fin Bd))).card := Finset.card_filter_le _ _
      _ = (A ∩ Ahat).card * Bd := by simp [Finset.card_product]
  have hnum : berBitErrors A Ahat B Bhat + Bd * (A \ Ahat).card ≤ Ka * Bd := by
    calc berBitErrors A Ahat B Bhat + Bd * (A \ Ahat).card
      _ ≤ (A ∩ Ahat).card * Bd + (A \ Ahat).card * Bd := by
            rw [mul_comm Bd (A \ Ahat).card]; exact Nat.add_le_add_right hbit _
      _ = ((A ∩ Ahat).card + (A \ Ahat).card) * Bd := by rw [← Nat.add_mul]
      _ = A.card * Bd := by rw [Finset.card_inter_add_card_sdiff]
      _ = Ka * Bd := by rw [hA]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr hnum) (Nat.cast_nonneg _)

/-- For `0 < Ka` and `0 < Bd`, `berMetric Ka A Ahat B Bhat = 0` if and only if every active
device in `A` is detected (`A ⊆ Ahat`) and all its `B_d` payload bits are recovered error-free. -/
theorem berMetric_eq_zero_iff {K Bd Ka : ℕ} (hKa : 0 < Ka) (hBd : 0 < Bd)
    (A Ahat : Finset (Fin K)) (B Bhat : Fin K → Fin Bd → ZMod 2) :
    berMetric Ka A Ahat B Bhat = 0 ↔
      A ⊆ Ahat ∧ ∀ k ∈ A, ∀ b : Fin Bd, B k b = Bhat k b := by
  classical
  rw [berMetric_def, div_eq_zero_iff]
  have hden : ((Ka * Bd : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hKa.ne' hBd.ne')
  simp only [hden, or_false, Nat.cast_eq_zero, Nat.add_eq_zero_iff, mul_eq_zero, hBd.ne',
    false_or, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, berBitErrors_def,
    Finset.filter_eq_empty_iff, Finset.mem_product, Finset.mem_inter, Finset.mem_univ,
    and_true, ne_eq, not_not]
  refine ⟨fun ⟨hbits, hsub⟩ ↦ ⟨hsub, fun k hk b ↦ hbits (x := (k, b)) ⟨hk, hsub hk⟩⟩,
    fun ⟨hsub, hbits⟩ ↦ ⟨fun kb hkb ↦ hbits kb.1 hkb.1 kb.2, hsub⟩⟩

/-- Payload efficiency of traditional common-codebook non-coherent detection (`Eq_PE1`,
`manuscript.tex:1525`): `PE_ncd = B_d / (Q * L)`. -/
def payloadEfficiencyNCD (Bd Q L : ℕ) : ℝ :=
  (Bd : ℝ) / ((Q * L : ℕ) : ℝ)

/-- Nonnegativity of `payloadEfficiencyNCD`. -/
theorem payloadEfficiencyNCD_nonneg (Bd Q L : ℕ) : 0 ≤ payloadEfficiencyNCD Bd Q L := by
  unfold payloadEfficiencyNCD; positivity

/-- Whenever the semi-blind frame symbol length `frameSymbolLength (Bi + Bc + Bd) M` does not
exceed the non-coherent block length `Q * L`, semi-blind detection achieves at least the
payload efficiency of non-coherent detection. -/
theorem payloadEfficiencyNCD_le_sbd {Bd Bi Bc M Q L : ℕ}
    (hLen : 0 < frameSymbolLength (Bi + Bc + Bd) M)
    (hle : frameSymbolLength (Bi + Bc + Bd) M ≤ Q * L) :
    payloadEfficiencyNCD Bd Q L ≤ payloadEfficiencySBD Bd Bi Bc M := by
  rw [payloadEfficiencyNCD, payloadEfficiencySBD_def]
  have hpos : (0 : ℝ) < (frameSymbolLength (Bi + Bc + Bd) M : ℝ) := Nat.cast_pos.mpr hLen
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg Bd) hpos (Nat.cast_le.mpr hle)

/-- Transmission latency of traditional non-coherent detection (`Eq_delayNCD`,
`manuscript.tex:1542`): `d_ncd = Q * L / N_scs`. -/
def txLatencyNCD (Q L : ℕ) (Nscs : ℝ) : ℝ :=
  ((Q * L : ℕ) : ℝ) / Nscs

/-- Nonnegativity of `txLatencyNCD` for nonnegative subcarrier spacing `N_scs`. -/
theorem txLatencyNCD_nonneg (Q L : ℕ) {Nscs : ℝ} (hNscs : 0 ≤ Nscs) :
    0 ≤ txLatencyNCD Q L Nscs := by
  unfold txLatencyNCD; positivity

/-- Transmission latency of the unified semi-blind detection framework for unsourced RA
(`Eq_delaySBD`, `manuscript.tex:1548`): `d_sbd = (⌈(B_d + B_c) / log₂ M⌉ + 1) / (N_scs * N_sc)`. -/
def txLatencySBD (Bd Bc M Nsc : ℕ) (Nscs : ℝ) : ℝ :=
  (frameSymbolLength (Bd + Bc) M : ℝ) / (Nscs * (Nsc : ℝ))

/-- Closed-form expression for `txLatencySBD` matching `Eq_delaySBD` (`manuscript.tex:1548`). -/
theorem txLatencySBD_eq_ceil (Bd Bc M Nsc : ℕ) (Nscs : ℝ) :
    txLatencySBD Bd Bc M Nsc Nscs =
      ((Nat.ceil (((Bd + Bc : ℕ) : ℝ) / Real.logb 2 M) + 1 : ℕ) : ℝ) / (Nscs * (Nsc : ℝ)) := by
  rw [txLatencySBD, frameSymbolLength_def]

/-- Nonnegativity of `txLatencySBD` for nonnegative subcarrier spacing `N_scs`. -/
theorem txLatencySBD_nonneg (Bd Bc M Nsc : ℕ) {Nscs : ℝ} (hNscs : 0 ≤ Nscs) :
    0 ≤ txLatencySBD Bd Bc M Nsc Nscs := by
  unfold txLatencySBD; positivity

/-- Increasing the subcarrier spacing `N_scs` (e.g. from `15 kHz` to `240 kHz`) monotonically
reduces `txLatencySBD`. -/
theorem txLatencySBD_anti_scs (Bd Bc M Nsc : ℕ) {scs₁ scs₂ : ℝ} (h1 : 0 < scs₁)
    (hle : scs₁ ≤ scs₂) :
    txLatencySBD Bd Bc M Nsc scs₂ ≤ txLatencySBD Bd Bc M Nsc scs₁ := by
  unfold txLatencySBD
  by_cases hNsc : Nsc = 0
  · subst hNsc; simp
  · have hNsc_pos : (0 : ℝ) < (Nsc : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNsc)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos h1 hNsc_pos)
      (mul_le_mul_of_nonneg_right hle hNsc_pos.le)

/-- Multi-carrier deployment (`N_sc ≥ 1`) achieves at most the single-carrier (`N_sc = 1`)
transmission latency. -/
theorem txLatencySBD_le_single_carrier (Bd Bc M : ℕ) {Nsc : ℕ} (hNsc : 1 ≤ Nsc)
    {Nscs : ℝ} (hNscs : 0 ≤ Nscs) :
    txLatencySBD Bd Bc M Nsc Nscs ≤ txLatencySBD Bd Bc M 1 Nscs := by
  simp only [txLatencySBD, Nat.cast_one, mul_one]
  by_cases h0 : Nscs = 0
  · subst h0; simp
  · have hpos : 0 < Nscs := lt_of_le_of_ne hNscs (Ne.symm h0)
    have hNsc_ge : (1 : ℝ) ≤ (Nsc : ℝ) := by exact_mod_cast hNsc
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos
      (le_mul_of_one_le_right hpos.le hNsc_ge)

end RemainingMetrics

end Papers.arxiv_2303_04414
