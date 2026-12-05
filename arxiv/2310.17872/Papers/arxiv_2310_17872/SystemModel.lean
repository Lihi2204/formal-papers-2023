module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangxin Qian, Jun Zhao, "User Association
   and Resource Allocation in Large Language Model Based Mobile Edge Computing System over 6G
   Wireless Communications", arXiv:2310.17872 (v1), https://arxiv.org/abs/2310.17872v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticTransform
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LLM-Empowered MEC System Model and Joint Optimization Problem Formulation

This module formalizes Section II of `arXiv:2310.17872v1` (Qian and Zhao, 2023), defining the
wireless mobile edge computing (MEC) network parameters, decision variables, uplink/downlink
Shannon transmission rates, four-stage collaborative adapter training latency and energy
consumption, user service score, user service-cost ratio (SCR), and Dinkelbach's parameterized
optimization problem.

## Main declarations

- `Papers.arxiv_2310_17872.SystemParams`, `Papers.arxiv_2310_17872.SystemParams.Valid`,
  `Papers.arxiv_2310_17872.Allocation`.
- `Papers.arxiv_2310_17872.channelGainOfFading`, `Papers.arxiv_2310_17872.adapterParamCount`,
  `Papers.arxiv_2310_17872.uplinkRate`, `Papers.arxiv_2310_17872.downlinkRate`.
- `Papers.arxiv_2310_17872.timeT1`, `Papers.arxiv_2310_17872.timeT2`,
  `Papers.arxiv_2310_17872.timeT3`, `Papers.arxiv_2310_17872.timeT4`,
  `Papers.arxiv_2310_17872.serverTime`, `Papers.arxiv_2310_17872.userTime`,
  `Papers.arxiv_2310_17872.pairDelay`, `Papers.arxiv_2310_17872.totalDelay`.
- `Papers.arxiv_2310_17872.energyT1`, `Papers.arxiv_2310_17872.energyT2`,
  `Papers.arxiv_2310_17872.energyT3`, `Papers.arxiv_2310_17872.energyT4`,
  `Papers.arxiv_2310_17872.userEnergyLiteral`, `Papers.arxiv_2310_17872.userEnergyAssigned`,
  `Papers.arxiv_2310_17872.serverEnergy`, `Papers.arxiv_2310_17872.totalEnergyLiteral`,
  `Papers.arxiv_2310_17872.totalEnergyAssigned`.
- `Papers.arxiv_2310_17872.serviceScore`, `Papers.arxiv_2310_17872.totalServiceScore`,
  `Papers.arxiv_2310_17872.weightedCost`, `Papers.arxiv_2310_17872.serviceCostRatio`,
  `Papers.arxiv_2310_17872.dinkelbachObjective`,
  `Papers.arxiv_2310_17872.dinkelbachObjectiveLiteral`,
  `Papers.arxiv_2310_17872.dinkelbachObjective_sub_dinkelbachObjectiveLiteral`,
  `Papers.arxiv_2310_17872.IsFeasibleProb1`,
  `Papers.arxiv_2310_17872.existsUnique_assoc_eq_one`,
  `Papers.arxiv_2310_17872.assoc_eq_zero_of_ne_unique`,
  `Papers.arxiv_2310_17872.IsFeasiblePositiveRates`.

## Source correspondence

- Section II, eq. (`\ref{trustvalue}`), Problem,
  and constraints (`\ref{x_constr1}`)–(`\ref{T_constr}`) in
  `main.tex` (`arXiv:2310.17872v1`).

## Source discrepancies

- In `main.tex` line 223, user local training energy is written
  `E^{(t_1)}_{n,m} = e_n \kappa_n \varphi_n d_n t_n F_n^2` without an association indicator
  `x_{n,m}`, while summing `E_{u,n,m} + E_{s,n,m}` over `(n, m)` in eq. (2) (`main.tex` line
  234) and Problem (`\ref{prob1}`) (`main.tex` line 239) and then rewriting the sum as
  `\sum_n e_n \kappa_n \varphi_n d_n t_n F_n^2` in Problem (`\ref{prob5}`) (`main.tex` line 281)
  and `\mathcal{F}` (`main.tex` line 328). Both the literal formulation (`userEnergyLiteral`,
  `totalEnergyLiteral`, `dinkelbachObjectiveLiteral`) and the association-weighted formulation
  (`userEnergyAssigned`, `totalEnergyAssigned`, `dinkelbachObjective`, where
  `\sum_m x_{n,m} = 1` recovers the single-user sum) are formalized below, together with
  `totalEnergyLiteral_sub_totalEnergyAssigned` and
  `dinkelbachObjective_sub_dinkelbachObjectiveLiteral`.
-/

public section

namespace Papers.arxiv_2310_17872

/-! ### System Parameters and Decision Variables -/

/-- Physical and weighting parameters of the `N`-user, `M`-server LLM-empowered MEC system
(Section II of `arXiv:2310.17872v1`). -/
@[ext]
structure SystemParams (N M : ℕ) where
  /-- Noise power spectral density `σ^2`. -/
  noiseDensity : ℝ
  /-- Total bandwidth budget `b_max` per server. -/
  maxBandwidth : ℝ
  /-- Maximum transmit power `p_max^{(n)}` of user `n`. -/
  userMaxPower : Fin N → ℝ
  /-- Maximum transmit power `p_max^{(m)}` of server `m`. -/
  serverMaxPower : Fin M → ℝ
  /-- Maximum GPU computing speed `F_max^{(n)}` of user `n`. -/
  userMaxFreq : Fin N → ℝ
  /-- Maximum GPU computing speed `F_max^{(m)}` of server `m`. -/
  serverMaxFreq : Fin M → ℝ
  /-- Wireless channel gain `g_{n,m} = h_{n,m} l_{n,m}` between user `n` and server `m`. -/
  channelGain : Fin N → Fin M → ℝ
  /-- Total adapter parameter count `d_n` for user `n`. -/
  adapterSize : Fin N → ℝ
  /-- FLOPs per token per adapter parameter `t_n` for user `n`. -/
  flopsPerParam : Fin N → ℝ
  /-- Local training epochs `e_n` for user `n`. -/
  userEpochs : Fin N → ℝ
  /-- Edge training epochs `e_m` for server `m`. -/
  serverEpochs : Fin M → ℝ
  /-- Number of available GPUs `g_n` at user `n`. -/
  userGpus : Fin N → ℝ
  /-- Number of available GPUs `g_m` at server `m`. -/
  serverGpus : Fin M → ℝ
  /-- Effective switched capacitance `κ_n` of user `n`'s GPUs. -/
  userCap : Fin N → ℝ
  /-- Effective switched capacitance `κ_m` of server `m`'s GPUs. -/
  serverCap : Fin M → ℝ
  /-- Floating-point bit width `ω_b` per adapter parameter. -/
  bitWidth : ℝ
  /-- Service score range parameter `ϖ_1`. -/
  scoreScale : ℝ
  /-- Service score normalization parameter `ϖ_2`. -/
  scoreNorm : ℝ
  /-- Delay weight `ω_t` in the SCR denominator. -/
  delayWeight : ℝ
  /-- Energy weight `ω_e` in the SCR denominator. -/
  energyWeight : ℝ

/-- Strict positivity of all physical constants, resource budgets, and objective weights. -/
@[expose] def SystemParams.Valid {N M : ℕ} (P : SystemParams N M) : Prop :=
  0 < P.noiseDensity ∧ 0 < P.maxBandwidth ∧
  (∀ n, 0 < P.userMaxPower n) ∧ (∀ m, 0 < P.serverMaxPower m) ∧
  (∀ n, 0 < P.userMaxFreq n) ∧ (∀ m, 0 < P.serverMaxFreq m) ∧
  (∀ n m, 0 < P.channelGain n m) ∧ (∀ n, 0 < P.adapterSize n) ∧
  (∀ n, 0 < P.flopsPerParam n) ∧ (∀ n, 0 < P.userEpochs n) ∧
  (∀ m, 0 < P.serverEpochs m) ∧ (∀ n, 0 < P.userGpus n) ∧
  (∀ m, 0 < P.serverGpus m) ∧ (∀ n, 0 < P.userCap n) ∧
  (∀ m, 0 < P.serverCap m) ∧ 0 < P.bitWidth ∧
  0 < P.scoreScale ∧ 0 < P.scoreNorm ∧ 0 < P.delayWeight ∧ 0 < P.energyWeight

lemma SystemParams.valid_iff {N M : ℕ} (P : SystemParams N M) :
    P.Valid ↔
      0 < P.noiseDensity ∧ 0 < P.maxBandwidth ∧
      (∀ n, 0 < P.userMaxPower n) ∧ (∀ m, 0 < P.serverMaxPower m) ∧
      (∀ n, 0 < P.userMaxFreq n) ∧ (∀ m, 0 < P.serverMaxFreq m) ∧
      (∀ n m, 0 < P.channelGain n m) ∧ (∀ n, 0 < P.adapterSize n) ∧
      (∀ n, 0 < P.flopsPerParam n) ∧ (∀ n, 0 < P.userEpochs n) ∧
      (∀ m, 0 < P.serverEpochs m) ∧ (∀ n, 0 < P.userGpus n) ∧
      (∀ m, 0 < P.serverGpus m) ∧ (∀ n, 0 < P.userCap n) ∧
      (∀ m, 0 < P.serverCap m) ∧ 0 < P.bitWidth ∧
      0 < P.scoreScale ∧ 0 < P.scoreNorm ∧ 0 < P.delayWeight ∧ 0 < P.energyWeight :=
  Iff.rfl

/-- Joint optimization decision variables `(x, φ, b, p_u, p_s, f_u, f_s, T)` in Problem (3). -/
@[ext]
structure Allocation (N M : ℕ) where
  /-- User-server association variables `x_{n,m}`. -/
  assoc : Fin N → Fin M → ℝ
  /-- Local adapter training ratios `φ_n ∈ [0, 1]`. -/
  offload : Fin N → ℝ
  /-- Allocated bandwidth `b_{n,m}` between user `n` and server `m`. -/
  bandwidth : Fin N → Fin M → ℝ
  /-- User transmit power `p_n`. -/
  userPower : Fin N → ℝ
  /-- Server transmit power `p_{n,m}` allocated on link `(n, m)`. -/
  serverPower : Fin N → Fin M → ℝ
  /-- User GPU computation speed `F_n`. -/
  userFreq : Fin N → ℝ
  /-- Server GPU computation speed `F_{n,m}` allocated on link `(n, m)`. -/
  serverFreq : Fin N → Fin M → ℝ
  /-- Auxiliary total-delay epigraph variable `T`. -/
  delayAux : ℝ

/-- Channel gain decomposition `g_{n,m} = h_{n,m} l_{n,m}` into large-scale slow fading `h_{n,m}`
and small-scale Rayleigh fading `l_{n,m}` (`main.tex` line 210). -/
@[expose] def channelGainOfFading (h l : ℝ) : ℝ := h * l

lemma channelGainOfFading_def (h l : ℝ) : channelGainOfFading h l = h * l := rfl
@[simp] lemma channelGainOfFading_apply (h l : ℝ) : channelGainOfFading h l = h * l := rfl

/-- Total bottleneck adapter parameter count
`d = d_in * d_adapt + d_adapt * d_out + d_adapt + d_out` (`main.tex` line 214). -/
@[expose] def adapterParamCount (dIn dAdapt dOut : ℝ) : ℝ :=
  dIn * dAdapt + dAdapt * dOut + dAdapt + dOut

lemma adapterParamCount_def (dIn dAdapt dOut : ℝ) :
    adapterParamCount dIn dAdapt dOut = dIn * dAdapt + dAdapt * dOut + dAdapt + dOut := rfl

@[simp] lemma adapterParamCount_apply (dIn dAdapt dOut : ℝ) :
    adapterParamCount dIn dAdapt dOut = dIn * dAdapt + dAdapt * dOut + dAdapt + dOut := rfl

/-! ### Transmission Rates, Latency, Energy, Service Score, and SCR -/

/-- Uplink FDMA transmission rate
`r_{n,m}(b_{n,m}, p_n) = b_{n,m} \log_2(1 + g_{n,m} p_n / (σ^2 b_{n,m}))` (`main.tex` line 210). -/
@[expose] noncomputable def uplinkRate {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  Optimization.perspectiveLogRate (P.channelGain n m / P.noiseDensity)
    (a.bandwidth n m) (a.userPower n)

lemma uplinkRate_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) (n : Fin N) (m : Fin M) :
    uplinkRate P a n m = Optimization.perspectiveLogRate (P.channelGain n m / P.noiseDensity)
      (a.bandwidth n m) (a.userPower n) := rfl

@[simp] lemma uplinkRate_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    uplinkRate P a n m =
      a.bandwidth n m * Real.logb 2 (1 + P.channelGain n m * a.userPower n /
        (P.noiseDensity * a.bandwidth n m)) := by
  rw [uplinkRate_def, Optimization.perspectiveLogRate_apply]; ring_nf

/-- Downlink FDMA transmission rate
`r_{m,n} = b_{n,m} \log_2(1 + g_{n,m} p_{n,m} / (σ^2 b_{n,m}))` (`main.tex` line 221). -/
@[expose] noncomputable def downlinkRate {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  Optimization.perspectiveLogRate (P.channelGain n m / P.noiseDensity)
    (a.bandwidth n m) (a.serverPower n m)

lemma downlinkRate_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    downlinkRate P a n m = Optimization.perspectiveLogRate (P.channelGain n m / P.noiseDensity)
      (a.bandwidth n m) (a.serverPower n m) := rfl

@[simp] lemma downlinkRate_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    downlinkRate P a n m =
      a.bandwidth n m * Real.logb 2 (1 + P.channelGain n m * a.serverPower n m /
        (P.noiseDensity * a.bandwidth n m)) := by
  rw [downlinkRate_def, Optimization.perspectiveLogRate_apply]; ring_nf

/-- Positivity of `uplinkRate` whenever channel gain, noise density, bandwidth, and user power
are strictly positive. -/
theorem uplinkRate_pos {N M : ℕ} {P : SystemParams N M} {a : Allocation N M}
    {n : Fin N} {m : Fin M} (hg : 0 < P.channelGain n m) (hσ : 0 < P.noiseDensity)
    (hb : 0 < a.bandwidth n m) (hp : 0 < a.userPower n) :
    0 < uplinkRate P a n m := by
  rw [uplinkRate_apply]
  have hpos : 0 < P.channelGain n m * a.userPower n / (P.noiseDensity * a.bandwidth n m) := by
    positivity
  exact mul_pos hb (Real.logb_pos (by norm_num) (by linarith))

/-- Positivity of `downlinkRate` whenever channel gain, noise density, bandwidth, and server power
are strictly positive. -/
theorem downlinkRate_pos {N M : ℕ} {P : SystemParams N M} {a : Allocation N M}
    {n : Fin N} {m : Fin M} (hg : 0 < P.channelGain n m) (hσ : 0 < P.noiseDensity)
    (hb : 0 < a.bandwidth n m) (hp : 0 < a.serverPower n m) :
    0 < downlinkRate P a n m := by
  rw [downlinkRate_apply]
  have hpos : 0 < P.channelGain n m * a.serverPower n m / (P.noiseDensity * a.bandwidth n m) := by
    positivity
  exact mul_pos hb (Real.logb_pos (by norm_num) (by linarith))

/-- User local adapter training time `T^{(t_1)}_{n,m} = t_n φ_n d_n e_n / (g_n F_n)`
(`main.tex` line 219). -/
@[expose] noncomputable def timeT1 {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) : ℝ :=
  P.flopsPerParam n * a.offload n * P.adapterSize n * P.userEpochs n /
    (P.userGpus n * a.userFreq n)

lemma timeT1_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) (n : Fin N) :
    timeT1 P a n = P.flopsPerParam n * a.offload n * P.adapterSize n * P.userEpochs n /
      (P.userGpus n * a.userFreq n) := rfl

@[simp] lemma timeT1_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) (n : Fin N) :
    timeT1 P a n = P.flopsPerParam n * a.offload n * P.adapterSize n * P.userEpochs n /
      (P.userGpus n * a.userFreq n) := rfl

/-- Uplink adapter parameter transmission time `T^{(t_2)}_{n,m} = x_{n,m} φ_n d_n ω_b / r_{n,m}`
(`main.tex` line 219). -/
@[expose] noncomputable def timeT2 {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  a.assoc n m * a.offload n * P.adapterSize n * P.bitWidth / uplinkRate P a n m

lemma timeT2_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) (n : Fin N) (m : Fin M) :
    timeT2 P a n m = a.assoc n m * a.offload n * P.adapterSize n * P.bitWidth /
      uplinkRate P a n m := rfl

@[simp] lemma timeT2_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    timeT2 P a n m = a.assoc n m * a.offload n * P.adapterSize n * P.bitWidth /
      uplinkRate P a n m := rfl

/-- Server adapter training time `T^{(t_3)}_{n,m} = t_n (1 - φ_n) x_{n,m} d_n e_m / (g_m F_{n,m})`
(`main.tex` line 221). -/
@[expose] noncomputable def timeT3 {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  P.flopsPerParam n * (1 - a.offload n) * a.assoc n m * P.adapterSize n * P.serverEpochs m /
    (P.serverGpus m * a.serverFreq n m)

lemma timeT3_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) (n : Fin N) (m : Fin M) :
    timeT3 P a n m = P.flopsPerParam n * (1 - a.offload n) * a.assoc n m * P.adapterSize n *
      P.serverEpochs m / (P.serverGpus m * a.serverFreq n m) := rfl

@[simp] lemma timeT3_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    timeT3 P a n m = P.flopsPerParam n * (1 - a.offload n) * a.assoc n m * P.adapterSize n *
      P.serverEpochs m / (P.serverGpus m * a.serverFreq n m) := rfl

/-- Downlink adapter parameter transmission time
`T^{(t_4)}_{n,m} = x_{n,m} (1 - φ_n) d_n ω_b / r_{m,n}` (`main.tex` line 221). -/
@[expose] noncomputable def timeT4 {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  a.assoc n m * (1 - a.offload n) * P.adapterSize n * P.bitWidth / downlinkRate P a n m

lemma timeT4_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) (n : Fin N) (m : Fin M) :
    timeT4 P a n m = a.assoc n m * (1 - a.offload n) * P.adapterSize n * P.bitWidth /
      downlinkRate P a n m := rfl

@[simp] lemma timeT4_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    timeT4 P a n m = a.assoc n m * (1 - a.offload n) * P.adapterSize n * P.bitWidth /
      downlinkRate P a n m := rfl

/-- Server-side delay `T_{s,n,m} = T^{(t_2)}_{n,m} + T^{(t_3)}_{n,m}` (`main.tex` line 221). -/
@[expose] noncomputable def serverTime {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  timeT2 P a n m + timeT3 P a n m

lemma serverTime_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) (n : Fin N) (m : Fin M) :
    serverTime P a n m = timeT2 P a n m + timeT3 P a n m := rfl

@[simp] lemma serverTime_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    serverTime P a n m = timeT2 P a n m + timeT3 P a n m := rfl

/-- User-side delay `T_{u,n,m} = T^{(t_1)}_{n,m} + T^{(t_4)}_{n,m}` (`main.tex` line 221). -/
@[expose] noncomputable def userTime {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  timeT1 P a n + timeT4 P a n m

lemma userTime_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) (n : Fin N) (m : Fin M) :
    userTime P a n m = timeT1 P a n + timeT4 P a n m := rfl

@[simp] lemma userTime_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    userTime P a n m = timeT1 P a n + timeT4 P a n m := rfl

/-- Combined delay `T_{s,n,m} + T_{u,n,m}` on pair `(n, m)` (`main.tex` lines 221, 248). -/
@[expose] noncomputable def pairDelay {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  serverTime P a n m + userTime P a n m

lemma pairDelay_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) (n : Fin N) (m : Fin M) :
    pairDelay P a n m = serverTime P a n m + userTime P a n m := rfl

@[simp] lemma pairDelay_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    pairDelay P a n m = serverTime P a n m + userTime P a n m := rfl

/-- Total system delay `T_total = \max_{n, m} (T_{s,n,m} + T_{u,n,m})` (`main.tex` line 221),
defaulting to `0` when the user-server pair set is empty. -/
@[expose] noncomputable def totalDelay {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) : ℝ :=
  if h : (Finset.univ : Finset (Fin N × Fin M)).Nonempty then
    Finset.sup' Finset.univ h fun p : Fin N × Fin M ↦ pairDelay P a p.1 p.2
  else
    0

lemma totalDelay_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    totalDelay P a = if h : (Finset.univ : Finset (Fin N × Fin M)).Nonempty then
      Finset.sup' Finset.univ h fun p : Fin N × Fin M ↦ pairDelay P a p.1 p.2
    else
      0 := rfl

@[simp] lemma totalDelay_apply {N M : ℕ} [NeZero N] [NeZero M] (P : SystemParams N M)
    (a : Allocation N M) :
    totalDelay P a = Finset.sup' Finset.univ Finset.univ_nonempty
      fun p : Fin N × Fin M ↦ pairDelay P a p.1 p.2 := by
  simp only [totalDelay, dite_eq_left, Finset.univ_nonempty]

/-- Every pair delay `pairDelay P a n m` is bounded above by `totalDelay P a`. -/
theorem pairDelay_le_totalDelay {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    pairDelay P a n m ≤ totalDelay P a := by
  have hne : (Finset.univ : Finset (Fin N × Fin M)).Nonempty := ⟨(n, m), Finset.mem_univ _⟩
  simp only [totalDelay, dite_eq_left, hne]
  exact Finset.le_sup' (fun p : Fin N × Fin M ↦ pairDelay P a p.1 p.2) (Finset.mem_univ (n, m))

/-- `totalDelay P a ≤ T` if and only if `pairDelay P a n m ≤ T` for all `n, m` (for nonempty
systems `[NeZero N] [NeZero M]`). -/
theorem totalDelay_le_iff {N M : ℕ} [NeZero N] [NeZero M] (P : SystemParams N M)
    (a : Allocation N M) (T : ℝ) :
    totalDelay P a ≤ T ↔ ∀ n m, pairDelay P a n m ≤ T := by
  rw [totalDelay_apply, Finset.sup'_le_iff]
  exact ⟨fun h n m ↦ h (n, m) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

/-- Local GPU training energy `E^{(t_1)}_n = e_n κ_n φ_n d_n t_n F_n^2` of user `n`
(`main.tex` line 223). -/
@[expose] noncomputable def energyT1 {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) : ℝ :=
  P.userEpochs n * P.userCap n * a.offload n * P.adapterSize n * P.flopsPerParam n *
    a.userFreq n ^ 2

lemma energyT1_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) (n : Fin N) :
    energyT1 P a n = P.userEpochs n * P.userCap n * a.offload n * P.adapterSize n *
      P.flopsPerParam n * a.userFreq n ^ 2 := rfl

@[simp] lemma energyT1_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) (n : Fin N) :
    energyT1 P a n = P.userEpochs n * P.userCap n * a.offload n * P.adapterSize n *
      P.flopsPerParam n * a.userFreq n ^ 2 := rfl

/-- Uplink transmission energy `E^{(t_2)}_{n,m} = p_n T^{(t_2)}_{n,m}` (`main.tex` line 223). -/
@[expose] noncomputable def energyT2 {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  a.userPower n * timeT2 P a n m

lemma energyT2_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) (n : Fin N) (m : Fin M) :
    energyT2 P a n m = a.userPower n * timeT2 P a n m := rfl

@[simp] lemma energyT2_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    energyT2 P a n m = a.userPower n * timeT2 P a n m := rfl

/-- Server training energy `E^{(t_3)}_{n,m} = e_m κ_m x_{n,m} (1 - φ_n) d_n t_n F_{n,m}^2`
(`main.tex` line 223). -/
@[expose] noncomputable def energyT3 {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  P.serverEpochs m * P.serverCap m * a.assoc n m * (1 - a.offload n) * P.adapterSize n *
    P.flopsPerParam n * a.serverFreq n m ^ 2

lemma energyT3_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) (n : Fin N) (m : Fin M) :
    energyT3 P a n m = P.serverEpochs m * P.serverCap m * a.assoc n m * (1 - a.offload n) *
      P.adapterSize n * P.flopsPerParam n * a.serverFreq n m ^ 2 := rfl

@[simp] lemma energyT3_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    energyT3 P a n m = P.serverEpochs m * P.serverCap m * a.assoc n m * (1 - a.offload n) *
      P.adapterSize n * P.flopsPerParam n * a.serverFreq n m ^ 2 := rfl

/-- Downlink transmission energy `E^{(t_4)}_{n,m} = p_{n,m} T^{(t_4)}_{n,m}`
(`main.tex` line 223). -/
@[expose] noncomputable def energyT4 {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  a.serverPower n m * timeT4 P a n m

lemma energyT4_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) (n : Fin N) (m : Fin M) :
    energyT4 P a n m = a.serverPower n m * timeT4 P a n m := rfl

@[simp] lemma energyT4_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    energyT4 P a n m = a.serverPower n m * timeT4 P a n m := rfl

/-- User-side energy `E_{u,n,m} = E^{(t_1)}_{n,m} + E^{(t_2)}_{n,m}` under the literal unindexed
first term from `main.tex` line 223. -/
@[expose] noncomputable def userEnergyLiteral {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  energyT1 P a n + energyT2 P a n m

lemma userEnergyLiteral_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    userEnergyLiteral P a n m = energyT1 P a n + energyT2 P a n m := rfl

@[simp] lemma userEnergyLiteral_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    userEnergyLiteral P a n m = energyT1 P a n + energyT2 P a n m := rfl

/-- Association-weighted user-side energy `x_{n,m} E^{(t_1)}_n + E^{(t_2)}_{n,m}` matching the
collapsed single-user sum `\sum_n A_n φ_n` in eqs. (6) and (9). -/
@[expose] noncomputable def userEnergyAssigned {N M : ℕ} (P : SystemParams N M)
    (a : Allocation N M) (n : Fin N) (m : Fin M) : ℝ :=
  a.assoc n m * energyT1 P a n + energyT2 P a n m

lemma userEnergyAssigned_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    userEnergyAssigned P a n m = a.assoc n m * energyT1 P a n + energyT2 P a n m := rfl

@[simp] lemma userEnergyAssigned_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    userEnergyAssigned P a n m = a.assoc n m * energyT1 P a n + energyT2 P a n m := rfl

/-- Server-side energy `E_{s,n,m} = E^{(t_3)}_{n,m} + E^{(t_4)}_{n,m}` (`main.tex` line 223). -/
@[expose] noncomputable def serverEnergy {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  energyT3 P a n m + energyT4 P a n m

lemma serverEnergy_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    serverEnergy P a n m = energyT3 P a n m + energyT4 P a n m := rfl

@[simp] lemma serverEnergy_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    serverEnergy P a n m = energyT3 P a n m + energyT4 P a n m := rfl

/-- Total system energy using literal `userEnergyLiteral` (`main.tex` line 223). -/
@[expose] noncomputable def totalEnergyLiteral {N M : ℕ} (P : SystemParams N M)
    (a : Allocation N M) : ℝ :=
  ∑ n, ∑ m, (userEnergyLiteral P a n m + serverEnergy P a n m)

lemma totalEnergyLiteral_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    totalEnergyLiteral P a = ∑ n, ∑ m, (userEnergyLiteral P a n m + serverEnergy P a n m) := rfl

@[simp] lemma totalEnergyLiteral_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    totalEnergyLiteral P a = ∑ n, ∑ m, (userEnergyLiteral P a n m + serverEnergy P a n m) := rfl

/-- Total system energy using `userEnergyAssigned` (`main.tex` lines 281, 328). -/
@[expose] noncomputable def totalEnergyAssigned {N M : ℕ} (P : SystemParams N M)
    (a : Allocation N M) : ℝ :=
  ∑ n, ∑ m, (userEnergyAssigned P a n m + serverEnergy P a n m)

lemma totalEnergyAssigned_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    totalEnergyAssigned P a = ∑ n, ∑ m, (userEnergyAssigned P a n m + serverEnergy P a n m) := rfl

@[simp] lemma totalEnergyAssigned_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    totalEnergyAssigned P a = ∑ n, ∑ m, (userEnergyAssigned P a n m + serverEnergy P a n m) := rfl

/-- Under the partition-of-unity constraint `\sum_m x_{n,m} = 1`, `totalEnergyAssigned` collapses
the local training term to `\sum_n energyT1 P a n`, whereas `totalEnergyLiteral` scales it by
`M`. -/
theorem totalEnergyLiteral_sub_totalEnergyAssigned {N M : ℕ} (P : SystemParams N M)
    (a : Allocation N M) (hsum : ∀ n, ∑ m, a.assoc n m = 1) :
    totalEnergyLiteral P a - totalEnergyAssigned P a =
      ((M : ℝ) - 1) * ∑ n, energyT1 P a n := by
  simp only [totalEnergyLiteral_apply, totalEnergyAssigned_apply, userEnergyLiteral_apply,
    userEnergyAssigned_apply]
  have hdiff : ∀ n : Fin N,
      (∑ m : Fin M, (energyT1 P a n + energyT2 P a n m + serverEnergy P a n m)) -
        (∑ m : Fin M, (a.assoc n m * energyT1 P a n + energyT2 P a n m + serverEnergy P a n m)) =
      ((M : ℝ) - 1) * energyT1 P a n := by
    intro n
    rw [← Finset.sum_sub_distrib]
    have hterm : ∑ m : Fin M,
        ((energyT1 P a n + energyT2 P a n m + serverEnergy P a n m) -
          (a.assoc n m * energyT1 P a n + energyT2 P a n m + serverEnergy P a n m)) =
        ∑ m : Fin M, (1 - a.assoc n m) * energyT1 P a n :=
      Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hsum n]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ hdiff n

/-- User service score
`v_{n,m} = ϖ_1 \ln(1 + ϖ_2 (p_{n,m}/p_max^{(m)} + F_{n,m}/F_max^{(m)} + b_{n,m}/b_max))`
(eq. (`\ref{trustvalue}`), `main.tex` line 227). -/
@[expose] noncomputable def serviceScore {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  P.scoreScale * Real.log (1 + P.scoreNorm *
    (a.serverPower n m / P.serverMaxPower m + a.serverFreq n m / P.serverMaxFreq m +
      a.bandwidth n m / P.maxBandwidth))

lemma serviceScore_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    serviceScore P a n m = P.scoreScale * Real.log (1 + P.scoreNorm *
      (a.serverPower n m / P.serverMaxPower m + a.serverFreq n m / P.serverMaxFreq m +
        a.bandwidth n m / P.maxBandwidth)) := rfl

@[simp] lemma serviceScore_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    serviceScore P a n m = P.scoreScale * Real.log (1 + P.scoreNorm *
      (a.serverPower n m / P.serverMaxPower m + a.serverFreq n m / P.serverMaxFreq m +
        a.bandwidth n m / P.maxBandwidth)) := rfl

/-- Nonnegativity of `serviceScore` under valid parameters and nonnegative resources. -/
theorem serviceScore_nonneg {N M : ℕ} {P : SystemParams N M} {a : Allocation N M}
    {n : Fin N} {m : Fin M} (hP : P.Valid) (hp : 0 ≤ a.serverPower n m)
    (hf : 0 ≤ a.serverFreq n m) (hb : 0 ≤ a.bandwidth n m) :
    0 ≤ serviceScore P a n m := by
  obtain ⟨_, hbmax, _, hpsmax, _, hfsmax, _, _, _, _, _, _, _, _, _, _, hϖ₁, hϖ₂, _, _⟩ := hP
  have hps0 := hpsmax m; have hfs0 := hfsmax m
  have hnonneg : 0 ≤ P.scoreNorm * (a.serverPower n m / P.serverMaxPower m +
      a.serverFreq n m / P.serverMaxFreq m + a.bandwidth n m / P.maxBandwidth) := by positivity
  rw [serviceScore_apply]
  exact mul_nonneg (le_of_lt hϖ₁) (Real.log_nonneg (by linarith))

/-- Strict positivity of `serviceScore` under valid parameters and strictly positive resources. -/
theorem serviceScore_pos {N M : ℕ} {P : SystemParams N M} {a : Allocation N M}
    {n : Fin N} {m : Fin M} (hP : P.Valid) (hp : 0 < a.serverPower n m)
    (hf : 0 < a.serverFreq n m) (hb : 0 < a.bandwidth n m) :
    0 < serviceScore P a n m := by
  obtain ⟨_, hbmax, _, hpsmax, _, hfsmax, _, _, _, _, _, _, _, _, _, _, hϖ₁, hϖ₂, _, _⟩ := hP
  have hps0 := hpsmax m; have hfs0 := hfsmax m
  have hpos : 0 < P.scoreNorm * (a.serverPower n m / P.serverMaxPower m +
      a.serverFreq n m / P.serverMaxFreq m + a.bandwidth n m / P.maxBandwidth) := by positivity
  rw [serviceScore_apply]
  exact mul_pos hϖ₁ (Real.log_pos (by linarith))

/-- Total weighted user service score `\mathcal{V} = \sum_{n,m} x_{n,m} v_{n,m}`
(`main.tex` line 234). -/
@[expose] noncomputable def totalServiceScore {N M : ℕ} (P : SystemParams N M)
    (a : Allocation N M) : ℝ :=
  ∑ n, ∑ m, a.assoc n m * serviceScore P a n m

lemma totalServiceScore_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    totalServiceScore P a = ∑ n, ∑ m, a.assoc n m * serviceScore P a n m := rfl

@[simp] lemma totalServiceScore_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    totalServiceScore P a = ∑ n, ∑ m, a.assoc n m * serviceScore P a n m := rfl

/-- Weighted delay-energy cost `\omega_t T_{total} + \omega_e E_{total}` (`main.tex` line 233). -/
@[expose] noncomputable def weightedCost {N M : ℕ} (P : SystemParams N M)
    (a : Allocation N M) : ℝ :=
  P.delayWeight * totalDelay P a + P.energyWeight * totalEnergyAssigned P a

lemma weightedCost_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    weightedCost P a = P.delayWeight * totalDelay P a + P.energyWeight * totalEnergyAssigned P a :=
  rfl

@[simp] lemma weightedCost_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    weightedCost P a = P.delayWeight * totalDelay P a + P.energyWeight * totalEnergyAssigned P a :=
  rfl

/-- User service-cost ratio `\mathrm{SCR} = \mathcal{V} / (\omega_t T_{total} + \omega_e E_{total})`
(`main.tex` line 233). -/
@[expose] noncomputable def serviceCostRatio {N M : ℕ} (P : SystemParams N M)
    (a : Allocation N M) : ℝ :=
  totalServiceScore P a / weightedCost P a

lemma serviceCostRatio_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    serviceCostRatio P a = totalServiceScore P a / weightedCost P a := rfl

@[simp] lemma serviceCostRatio_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    serviceCostRatio P a = totalServiceScore P a / weightedCost P a := rfl

/-- Dinkelbach linearized objective in Problem (`\ref{prob1}`) (`main.tex` line 239). -/
@[expose] noncomputable def dinkelbachObjective {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (a : Allocation N M) : ℝ :=
  (∑ n, ∑ m, (a.assoc n m * serviceScore P a n m -
    y * P.energyWeight * (userEnergyAssigned P a n m + serverEnergy P a n m))) -
    y * P.delayWeight * a.delayAux

lemma dinkelbachObjective_def {N M : ℕ} (P : SystemParams N M) (y : ℝ) (a : Allocation N M) :
    dinkelbachObjective P y a =
      (∑ n, ∑ m, (a.assoc n m * serviceScore P a n m -
        y * P.energyWeight * (userEnergyAssigned P a n m + serverEnergy P a n m))) -
        y * P.delayWeight * a.delayAux := rfl

@[simp] lemma dinkelbachObjective_apply {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (a : Allocation N M) :
    dinkelbachObjective P y a =
      (∑ n, ∑ m, (a.assoc n m * serviceScore P a n m -
        y * P.energyWeight * (userEnergyAssigned P a n m + serverEnergy P a n m))) -
        y * P.delayWeight * a.delayAux := rfl

/-- Literal Dinkelbach objective in Problem (`\ref{prob1}`) (`main.tex` line 239) using the
unindexed local training energy term `userEnergyLiteral` (`main.tex` line 223). -/
@[expose] noncomputable def dinkelbachObjectiveLiteral {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (a : Allocation N M) : ℝ :=
  (∑ n, ∑ m, (a.assoc n m * serviceScore P a n m -
    y * P.energyWeight * (userEnergyLiteral P a n m + serverEnergy P a n m))) -
    y * P.delayWeight * a.delayAux

lemma dinkelbachObjectiveLiteral_def {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (a : Allocation N M) :
    dinkelbachObjectiveLiteral P y a =
      (∑ n, ∑ m, (a.assoc n m * serviceScore P a n m -
        y * P.energyWeight * (userEnergyLiteral P a n m + serverEnergy P a n m))) -
        y * P.delayWeight * a.delayAux := rfl

@[simp] lemma dinkelbachObjectiveLiteral_apply {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (a : Allocation N M) :
    dinkelbachObjectiveLiteral P y a =
      (∑ n, ∑ m, (a.assoc n m * serviceScore P a n m -
        y * P.energyWeight * (userEnergyLiteral P a n m + serverEnergy P a n m))) -
        y * P.delayWeight * a.delayAux := rfl

/-- Under `\sum_m x_{n,m} = 1`, `dinkelbachObjective` exceeds `dinkelbachObjectiveLiteral` by
`y * ω_e * ((M - 1) * \sum_n energyT1 P a n)`. -/
theorem dinkelbachObjective_sub_dinkelbachObjectiveLiteral {N M : ℕ} (P : SystemParams N M)
    (y : ℝ) (a : Allocation N M) (hsum : ∀ n, ∑ m, a.assoc n m = 1) :
    dinkelbachObjective P y a - dinkelbachObjectiveLiteral P y a =
      y * P.energyWeight * (((M : ℝ) - 1) * ∑ n, energyT1 P a n) := by
  rw [← totalEnergyLiteral_sub_totalEnergyAssigned P a hsum]
  simp only [dinkelbachObjective_apply, dinkelbachObjectiveLiteral_apply, totalEnergyLiteral_apply,
    totalEnergyAssigned_apply]
  have hdiff :
      (∑ n : Fin N, ∑ m : Fin M, (a.assoc n m * serviceScore P a n m -
        y * P.energyWeight * (userEnergyAssigned P a n m + serverEnergy P a n m))) -
      (∑ n : Fin N, ∑ m : Fin M, (a.assoc n m * serviceScore P a n m -
        y * P.energyWeight * (userEnergyLiteral P a n m + serverEnergy P a n m))) =
      y * P.energyWeight *
        ((∑ n : Fin N, ∑ m : Fin M, (userEnergyLiteral P a n m + serverEnergy P a n m)) -
         (∑ n : Fin N, ∑ m : Fin M, (userEnergyAssigned P a n m + serverEnergy P a n m))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  linarith

/-- Feasibility predicate of Problem (`\ref{prob1}`) combining constraints (`\ref{x_constr1}`)
through (`\ref{T_constr}`) (`main.tex` lines 240–248). -/
@[expose] def IsFeasibleProb1 {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) : Prop :=
  (∀ n m, a.assoc n m = 0 ∨ a.assoc n m = 1) ∧
  (∀ n, ∑ m, a.assoc n m = 1) ∧
  (∀ n, 0 ≤ a.offload n ∧ a.offload n ≤ 1) ∧
  (∀ m, ∑ n, a.assoc n m * a.bandwidth n m ≤ P.maxBandwidth) ∧
  (∀ n, a.userPower n ≤ P.userMaxPower n) ∧
  (∀ m, ∑ n, a.assoc n m * a.serverPower n m ≤ P.serverMaxPower m) ∧
  (∀ n, a.userFreq n ≤ P.userMaxFreq n) ∧
  (∀ m, ∑ n, a.assoc n m * a.serverFreq n m ≤ P.serverMaxFreq m) ∧
  (∀ n m, 0 ≤ a.bandwidth n m) ∧
  (∀ n, 0 ≤ a.userPower n) ∧
  (∀ n m, 0 ≤ a.serverPower n m) ∧
  (∀ n, 0 ≤ a.userFreq n) ∧
  (∀ n m, 0 ≤ a.serverFreq n m) ∧
  (∀ n m, pairDelay P a n m ≤ a.delayAux)

lemma isFeasibleProb1_iff {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    IsFeasibleProb1 P a ↔
      (∀ n m, a.assoc n m = 0 ∨ a.assoc n m = 1) ∧ (∀ n, ∑ m, a.assoc n m = 1) ∧
      (∀ n, 0 ≤ a.offload n ∧ a.offload n ≤ 1) ∧
      (∀ m, ∑ n, a.assoc n m * a.bandwidth n m ≤ P.maxBandwidth) ∧
      (∀ n, a.userPower n ≤ P.userMaxPower n) ∧
      (∀ m, ∑ n, a.assoc n m * a.serverPower n m ≤ P.serverMaxPower m) ∧
      (∀ n, a.userFreq n ≤ P.userMaxFreq n) ∧
      (∀ m, ∑ n, a.assoc n m * a.serverFreq n m ≤ P.serverMaxFreq m) ∧
      (∀ n m, 0 ≤ a.bandwidth n m) ∧ (∀ n, 0 ≤ a.userPower n) ∧
      (∀ n m, 0 ≤ a.serverPower n m) ∧ (∀ n, 0 ≤ a.userFreq n) ∧
      (∀ n m, 0 ≤ a.serverFreq n m) ∧ (∀ n m, pairDelay P a n m ≤ a.delayAux) := Iff.rfl

/-- Under feasibility in Problem (`\ref{prob1}`), if user `n` is associated to server `m`
(`x_{n,m} = 1`), then `x_{n,m'} = 0` for every other server `m' ≠ m` (`main.tex` line 208). -/
theorem assoc_eq_zero_of_ne_unique {N M : ℕ} {P : SystemParams N M} {a : Allocation N M}
    (ha : IsFeasibleProb1 P a) {n : Fin N} {m m' : Fin M} (hm : a.assoc n m = 1)
    (hne : m' ≠ m) : a.assoc n m' = 0 := by
  rcases ha with ⟨hx01, hxsum, _⟩
  rcases hx01 n m' with h0 | h1
  · exact h0
  · have hnonneg : ∀ k : Fin M, 0 ≤ a.assoc n k := fun k ↦ by
      rcases hx01 n k with hk0 | hk1 <;> linarith
    have hsum_ge : a.assoc n m + a.assoc n m' ≤ ∑ k : Fin M, a.assoc n k := by
      have hsub : ({m, m'} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hnonneg k
      rwa [Finset.sum_pair hne.symm] at hle
    linarith [hxsum n]

/-- Under feasibility in Problem (`\ref{prob1}`), each user `n` connects to one and only one
server `m` (`x_{n,m} = 1`) (`main.tex` line 208). -/
theorem existsUnique_assoc_eq_one {N M : ℕ} {P : SystemParams N M} {a : Allocation N M}
    (ha : IsFeasibleProb1 P a) (n : Fin N) : ∃! m : Fin M, a.assoc n m = 1 := by
  have hx01 := ha.1
  have hxsum := ha.2.1
  have hex : ∃ m : Fin M, a.assoc n m = 1 := by
    by_contra! hall
    have hzero : ∑ m : Fin M, a.assoc n m = 0 :=
      Finset.sum_eq_zero fun m _ ↦ (hx01 n m).resolve_right (hall m)
    linarith [hxsum n]
  obtain ⟨m, hm⟩ := hex
  refine ⟨m, hm, fun m' hm' ↦ ?_⟩
  by_contra hne
  have hzero := assoc_eq_zero_of_ne_unique ha hm hne
  linarith

/-- Feasibility together with strictly positive resource allocations ensuring nonzero rates and
nonzero denominator in the SCR objective. -/
@[expose] def IsFeasiblePositiveRates {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    Prop :=
  IsFeasibleProb1 P a ∧
  (∀ n m, 0 < a.bandwidth n m) ∧ (∀ n, 0 < a.userPower n) ∧
  (∀ n m, 0 < a.serverPower n m) ∧ (∀ n, 0 < a.userFreq n) ∧ (∀ n m, 0 < a.serverFreq n m)

lemma isFeasiblePositiveRates_iff {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    IsFeasiblePositiveRates P a ↔
      IsFeasibleProb1 P a ∧
      (∀ n m, 0 < a.bandwidth n m) ∧ (∀ n, 0 < a.userPower n) ∧
      (∀ n m, 0 < a.serverPower n m) ∧ (∀ n, 0 < a.userFreq n) ∧
      (∀ n m, 0 < a.serverFreq n m) := Iff.rfl

/-- Under `SystemParams.Valid` and `IsFeasiblePositiveRates`, the weighted delay-energy cost
`weightedCost P a` is strictly positive whenever `N > 0`. -/
theorem weightedCost_pos {N M : ℕ} [NeZero N] {P : SystemParams N M}
    {a : Allocation N M} (hP : P.Valid) (ha : IsFeasiblePositiveRates P a) :
    0 < weightedCost P a := by
  obtain ⟨ha1, hbw, hpu, hps, hfu, hfs⟩ := ha
  obtain ⟨hσ, _, _, _, _, _, hg, hd, ht, heu, hes, hgu, hgs, hκu, hκs, hωb, _, _, hωt, hωe⟩ := hP
  obtain ⟨hx01, hxsum, hφ, _, _, _, _, _, _, _, _, _, _, _⟩ := ha1
  let n₀ : Fin N := 0
  have hex : ∃ m₀ : Fin M, a.assoc n₀ m₀ = 1 := by
    by_contra! hall
    have hzero : ∑ m : Fin M, a.assoc n₀ m = 0 :=
      Finset.sum_eq_zero fun m _ ↦ (hx01 n₀ m).resolve_right (hall m)
    linarith [hxsum n₀]
  obtain ⟨m₀, hm₀⟩ := hex
  have hr_up : 0 < uplinkRate P a n₀ m₀ := uplinkRate_pos (hg n₀ m₀) hσ (hbw n₀ m₀) (hpu n₀)
  have hr_dn : 0 < downlinkRate P a n₀ m₀ := downlinkRate_pos (hg n₀ m₀) hσ (hbw n₀ m₀) (hps n₀ m₀)
  have hT2_nonneg : 0 ≤ timeT2 P a n₀ m₀ := by
    rw [timeT2_apply, hm₀]; have := (hφ n₀).1; have := hd n₀; positivity
  have hT4_nonneg : 0 ≤ timeT4 P a n₀ m₀ := by
    rw [timeT4_apply, hm₀]; have : 0 ≤ 1 - a.offload n₀ := by linarith [(hφ n₀).2]
    have := hd n₀; positivity
  have hT13_pos : 0 < timeT1 P a n₀ + timeT3 P a n₀ m₀ := by
    rw [timeT1_apply, timeT3_apply, hm₀]
    have hht := ht n₀; have hhd := hd n₀; have hheu := heu n₀; have hhes := hes m₀
    have hhgu := hgu n₀; have hhgs := hgs m₀; have hhfu := hfu n₀; have hhfs := hfs n₀ m₀
    have h1 : 0 ≤ P.flopsPerParam n₀ * a.offload n₀ * P.adapterSize n₀ * P.userEpochs n₀ /
        (P.userGpus n₀ * a.userFreq n₀) := by have := (hφ n₀).1; positivity
    have h3 : 0 ≤ P.flopsPerParam n₀ * (1 - a.offload n₀) * 1 * P.adapterSize n₀ *
        P.serverEpochs m₀ / (P.serverGpus m₀ * a.serverFreq n₀ m₀) := by
      have : 0 ≤ 1 - a.offload n₀ := by linarith [(hφ n₀).2]
      positivity
    rcases lt_or_eq_of_le (hφ n₀).1 with hφ_pos | hφ_zero
    · have h1' : 0 < P.flopsPerParam n₀ * a.offload n₀ * P.adapterSize n₀ * P.userEpochs n₀ /
          (P.userGpus n₀ * a.userFreq n₀) := by positivity
      linarith
    · have h3' : 0 < P.flopsPerParam n₀ * (1 - a.offload n₀) * 1 * P.adapterSize n₀ *
          P.serverEpochs m₀ / (P.serverGpus m₀ * a.serverFreq n₀ m₀) := by
        rw [show 1 - a.offload n₀ = 1 by linarith]; positivity
      linarith
  have hpair_pos : 0 < pairDelay P a n₀ m₀ := by
    simp only [pairDelay_apply, serverTime_apply, userTime_apply]; linarith
  have htd_pos : 0 < totalDelay P a :=
    lt_of_lt_of_le hpair_pos (pairDelay_le_totalDelay P a n₀ m₀)
  have he_nonneg : 0 ≤ totalEnergyAssigned P a := by
    rw [totalEnergyAssigned_apply]
    refine Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦ ?_
    have hx_nonneg : 0 ≤ a.assoc n m := by rcases hx01 n m with h0 | h1 <;> linarith
    have := (hφ n).1; have : 0 ≤ 1 - a.offload n := by linarith [(hφ n).2]
    have := uplinkRate_pos (hg n m) hσ (hbw n m) (hpu n)
    have := downlinkRate_pos (hg n m) hσ (hbw n m) (hps n m)
    have := ht n; have := hd n; have := heu n; have := hes m; have := hκu n; have := hκs m
    have := hfu n; have := hfs n m; have := hpu n; have := hps n m
    simp only [userEnergyAssigned_apply, serverEnergy_apply, energyT1_apply, energyT2_apply,
      energyT3_apply, energyT4_apply, timeT2_apply, timeT4_apply]
    positivity
  rw [weightedCost_apply]; nlinarith

/-- Under `SystemParams.Valid` and `IsFeasiblePositiveRates`, the total user service score
`totalServiceScore P a` is strictly positive whenever `N > 0`. -/
theorem totalServiceScore_pos {N M : ℕ} [NeZero N] {P : SystemParams N M}
    {a : Allocation N M} (hP : P.Valid) (ha : IsFeasiblePositiveRates P a) :
    0 < totalServiceScore P a := by
  obtain ⟨ha1, hbw, _, hps, _, hfs⟩ := ha
  obtain ⟨hx01, hxsum, _, _, _, _, _, _, _, _, _, _, _, _⟩ := ha1
  let n₀ : Fin N := 0
  have hex : ∃ m₀ : Fin M, a.assoc n₀ m₀ = 1 := by
    by_contra! hall
    have hzero : ∑ m : Fin M, a.assoc n₀ m = 0 :=
      Finset.sum_eq_zero fun m _ ↦ (hx01 n₀ m).resolve_right (hall m)
    linarith [hxsum n₀]
  obtain ⟨m₀, hm₀⟩ := hex
  have hterm_nonneg : ∀ n m, 0 ≤ a.assoc n m * serviceScore P a n m := fun n m ↦
    mul_nonneg (by rcases hx01 n m with h0 | h1 <;> linarith)
      (serviceScore_nonneg hP (le_of_lt (hps n m)) (le_of_lt (hfs n m)) (le_of_lt (hbw n m)))
  have hpos0 : 0 < a.assoc n₀ m₀ * serviceScore P a n₀ m₀ := by
    rw [hm₀, one_mul]
    exact serviceScore_pos hP (hps n₀ m₀) (hfs n₀ m₀) (hbw n₀ m₀)
  have hrow_pos : 0 < ∑ m : Fin M, a.assoc n₀ m * serviceScore P a n₀ m :=
    lt_of_lt_of_le hpos0 (Finset.single_le_sum (fun m _ ↦ hterm_nonneg n₀ m) (Finset.mem_univ m₀))
  rw [totalServiceScore_apply]
  exact lt_of_lt_of_le hrow_pos
    (Finset.single_le_sum (fun n _ ↦ Finset.sum_nonneg fun m _ ↦ hterm_nonneg n m)
      (Finset.mem_univ n₀))

/-- Under `SystemParams.Valid` and `IsFeasiblePositiveRates`, `serviceCostRatio P a` is strictly
positive whenever `N > 0`. -/
theorem serviceCostRatio_pos {N M : ℕ} [NeZero N] {P : SystemParams N M}
    {a : Allocation N M} (hP : P.Valid) (ha : IsFeasiblePositiveRates P a) :
    0 < serviceCostRatio P a := by
  rw [serviceCostRatio_apply]
  exact div_pos (totalServiceScore_pos hP ha) (weightedCost_pos hP ha)

end Papers.arxiv_2310_17872
