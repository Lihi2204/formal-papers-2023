module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed S. Al-Abiad, Md. Zoheb Hassan, Md.
   Jahangir Hossain, "Decentralized Model Dissemination Empowered Federated Learning in mmWave
   Aerial-Terrestrial Integrated Networks", arXiv:2303.00032 (v1),
   https://arxiv.org/abs/2303.00032v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# FedMoD System Model, Federated Averaging, and Latency/Energy Definitions

Core definitions and algebraic identities for the millimeter-wave (mmWave) aerial-terrestrial
integrated network (ATIN) channel model, uplink/downlink/relay transmission timing, hierarchical
federated learning (FedMoD) loss and parameter aggregation, and per-iteration latency and energy
consumption from `arXiv:2303.00032v1`.

## Main declarations

* `Papers.arxiv_2303_00032.udUavDist`, `Papers.arxiv_2303_00032.pathLossDB`,
  `Papers.arxiv_2303_00032.channelGainFromPL`, `Papers.arxiv_2303_00032.shannonRate`:
  3D user-to-UAV Euclidean distance, free-space path loss in decibels, linear channel gain, and
  Shannon transmission rate, together with the exact Friis identity
  `channelGainFromPL_pathLossDB`.
* `Papers.arxiv_2303_00032.uavAntennaGain`, `Papers.arxiv_2303_00032.uavReceivedPower`,
  `Papers.arxiv_2303_00032.uavInterference`, `Papers.arxiv_2303_00032.uavSINR`,
  `Papers.arxiv_2303_00032.uavSINR_eq_uavReceivedPower_div`,
  `Papers.arxiv_2303_00032.downlinkMulticastRate`: directional air-to-air (A2A) beamforming
  gain, received power, co-channel interference, SINR, and UAV downlink multicast rate.
* `Papers.arxiv_2303_00032.txDuration`, `Papers.arxiv_2303_00032.minScheduledRate`,
  `Papers.arxiv_2303_00032.maxUplinkDuration`, `Papers.arxiv_2303_00032.sourceIdleTime`,
  `Papers.arxiv_2303_00032.relayIdleTime`, `Papers.arxiv_2303_00032.relayTxDuration`:
  uplink transmission duration, bottleneck rate identity
  `maxUplinkDuration_eq_txDuration_minScheduledRate`, source vs. diagram idle-time formulas, and
  two-hop D2D-relay transmission duration.
* `Papers.arxiv_2303_00032.empiricalLoss`, `Papers.arxiv_2303_00032.sampleRatio`,
  `Papers.arxiv_2303_00032.weightedLoss`,
  `Papers.arxiv_2303_00032.weightedLoss_empiricalLoss_eq`,
  `Papers.arxiv_2303_00032.localSGDStep`, `Papers.arxiv_2303_00032.weightedModelAvg`,
  `Papers.arxiv_2303_00032.hierarchical_model_aggregation`,
  `Papers.arxiv_2303_00032.hierarchical_loss_aggregation`: empirical dataset loss, sample-count
  weights, empirical loss aggregation, local SGD update, and exact two-tier cluster-to-global
  model and loss aggregation.
* `Papers.arxiv_2303_00032.localCompTime`, `Papers.arxiv_2303_00032.uavClusterTime`,
  `Papers.arxiv_2303_00032.totalFLTime`, `Papers.arxiv_2303_00032.totalFLTime_le_split_max`,
  `Papers.arxiv_2303_00032.udCompEnergy`, `Papers.arxiv_2303_00032.commEnergy`,
  `Papers.arxiv_2303_00032.uavHoverPower`, `Papers.arxiv_2303_00032.uavHoverEnergy`,
  `Papers.arxiv_2303_00032.uavTotalEnergy`, `Papers.arxiv_2303_00032.udTotalEnergy`: FL
  latency and energy consumption components.

## Source correspondence

From `UAV_V5_archived.tex` (`arXiv:2303.00032v1`):

* Section II-A (, lines 245–279): `udUavDist`, `pathLossDB`, `channelGainFromPL`,
  `shannonRate`, `MeetsRateThreshold`, `uavAntennaGain` (eq. 1), `uavReceivedPower` (eq. 2),
  `uavSINR` (eq. 3), `uavSINR_eq_uavReceivedPower_div`, `uavInterference` (eq. 4),
  `downlinkMulticastRate`.
* Section II-B (, lines 300–316): `txDuration`, `minScheduledRate`,
  `maxUplinkDuration`, `maxUplinkDuration_eq_txDuration_minScheduledRate`, `sourceIdleTime`,
  `relayIdleTime`, `relayTxDuration`.
* Section III-A (, , lines 330–355) and Section III-C (,
  line 476): `empiricalLoss`, `sampleRatio`, `weightedLoss`, `weightedLoss_empiricalLoss_eq`,
  `localSGDStep`, `weightedModelAvg`, `hierarchical_model_aggregation`,
  `hierarchical_loss_aggregation`, `uniform_cluster_model_aggregation`,
  `literal_div_D_global_model_counterexample`, `uniform_cluster_avg_unequal_sizes_counterexample`.
* Section IV-A (, , lines 591–628): `localCompTime`, `uavClusterTime`,
  `totalFLTime`, `totalFLTime_le_split_max`, `udCompEnergy`, `commEnergy`, `uavHoverPower`,
  `uavHoverEnergy`, `uavTotalEnergy`, `udTotalEnergy`.

## Formalization notes

* Section II-B, line 308 writes $T^{\bar{u}}_{\mathrm{idle}} = \frac{s}{R^{\bar{u}}_{k,b}} -
  \frac{s}{R^u_{\min}}$, which is non-positive whenever $R^{\bar{u}}_{k,b} \ge R^u_{\min} > 0$ and
  $s > 0$; Figure 2 (`Timev2.pdf`) depicts the positive waiting interval
  $\frac{s}{R^u_{\min}} - \frac{s}{R^{\bar{u}}_{k,b}}$. Both `sourceIdleTime` and `relayIdleTime`
  are defined here, and the resulting emptiness of literal C6 is proved in `D2DScheduling.lean`.
* Section III-C, eq. (, line 476) writes $\frac{1}{D}\sum_{k=1}^5 \tilde{w}_k$ for
  cluster averages $\tilde{w}_k = \sum_{u \in \mathcal{U}_k} \hat{m}_u w_u$; exact recovery of the
  global weighted average $\sum_{u \in \mathcal{U}_{\mathrm{inv}}} m_u w_u$ weights each cluster
  by $\tilde{m}_k = \lvert\tilde{\mathcal{D}}_k\rvert / \lvert\mathcal{D}\rvert$
  (`hierarchical_model_aggregation`), reducing to $\frac{1}{\lvert\mathcal{K}\rvert}\sum_k
  \tilde{w}_k$ under equal-sized cluster datasets (`uniform_cluster_model_aggregation`), whereas
  dividing by dataset size $|\mathcal{D}|$ or unweighted cluster count over unequal clusters
  disagrees (`literal_div_D_global_model_counterexample`,
  `uniform_cluster_avg_unequal_sizes_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_00032

open scoped BigOperators

/-! ### Section II-A: Wireless ATIN Channel and Air-to-Air SINR Model -/

/-- Three-dimensional Euclidean distance between a UAV at `(x_k, y_k, H_k)` in
`EuclideanSpace ℝ (Fin 3)` and a ground user device at `(x_u, y_u)` in
`EuclideanSpace ℝ (Fin 2)` at ground altitude `0`. -/
def udUavDist (uavPos : EuclideanSpace ℝ (Fin 3)) (udPos : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt ((uavPos 0 - udPos 0) ^ 2 + (uavPos 1 - udPos 1) ^ 2 + (uavPos 2) ^ 2)

theorem udUavDist_def (uavPos : EuclideanSpace ℝ (Fin 3)) (udPos : EuclideanSpace ℝ (Fin 2)) :
    udUavDist uavPos udPos =
      Real.sqrt ((uavPos 0 - udPos 0) ^ 2 + (uavPos 1 - udPos 1) ^ 2 + (uavPos 2) ^ 2) := by
  rfl

/-- The user-to-UAV distance is always nonnegative. -/
theorem udUavDist_nonneg (uavPos : EuclideanSpace ℝ (Fin 3)) (udPos : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ udUavDist uavPos udPos := by
  rw [udUavDist_def]
  exact Real.sqrt_nonneg _

/-- If the UAV hovers at nonzero altitude `uavPos 2 ≠ 0`, its distance to any ground user device
is strictly positive. -/
theorem udUavDist_pos_of_alt_ne_zero {uavPos : EuclideanSpace ℝ (Fin 3)}
    (udPos : EuclideanSpace ℝ (Fin 2)) (hH : uavPos 2 ≠ 0) :
    0 < udUavDist uavPos udPos := by
  rw [udUavDist_def]
  apply Real.sqrt_pos.2
  have h0 : 0 ≤ (uavPos 0 - udPos 0) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ (uavPos 1 - udPos 1) ^ 2 := sq_nonneg _
  have h2 : 0 < (uavPos 2) ^ 2 := sq_pos_of_ne_zero hH
  linarith

/-- Free-space line-of-sight path loss in decibels `20 * log₁₀ (4 * π * fc * d / c)`. -/
def pathLossDB (fc c d : ℝ) : ℝ :=
  20 * Real.logb 10 (4 * Real.pi * fc * d / c)

theorem pathLossDB_def (fc c d : ℝ) :
    pathLossDB fc c d = 20 * Real.logb 10 (4 * Real.pi * fc * d / c) := by
  rfl

/-- Linear channel gain `10 ^ (-pl / 10)` associated with a path loss `pl` in decibels. -/
def channelGainFromPL (pl : ℝ) : ℝ :=
  (10 : ℝ) ^ (-pl / 10)

theorem channelGainFromPL_def (pl : ℝ) :
    channelGainFromPL pl = (10 : ℝ) ^ (-pl / 10) := by
  rfl

/-- Linear channel gain from decibels is strictly positive for every real path loss `pl`. -/
theorem channelGainFromPL_pos (pl : ℝ) : 0 < channelGainFromPL pl := by
  rw [channelGainFromPL_def]
  positivity

/-- Exact Friis dB-to-linear identity: for positive carrier frequency `fc`, wave speed `c`, and
distance `d`, `10 ^ (-PL / 10) = (c / (4 * π * fc * d)) ^ 2`. -/
theorem channelGainFromPL_pathLossDB {fc c d : ℝ} (hfc : 0 < fc) (hc : 0 < c) (hd : 0 < d) :
    channelGainFromPL (pathLossDB fc c d) = (c / (4 * Real.pi * fc * d)) ^ 2 := by
  rw [channelGainFromPL_def, pathLossDB_def]
  have harg : 0 < 4 * Real.pi * fc * d / c := by positivity
  have hexp : -(20 * Real.logb 10 (4 * Real.pi * fc * d / c)) / 10 =
      Real.logb 10 (4 * Real.pi * fc * d / c) * (-2 : ℝ) := by ring
  rw [hexp, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) ≠ 1) harg]
  have hinv :
      (4 * Real.pi * fc * d / c) ^ (-2 : ℝ) = ((4 * Real.pi * fc * d / c) ^ (2 : ℕ))⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg harg.le, Real.rpow_natCast]
  rw [hinv]
  field_simp [Real.pi_ne_zero, hfc.ne', hc.ne', hd.ne']

/-- Achievable Shannon transmission rate `W * log₂ (1 + p * |h| ^ 2 / N0)` over bandwidth `W`
with transmit power `p`, channel gain `h`, and AWGN noise power `N0`. -/
def shannonRate (W p h N0 : ℝ) : ℝ :=
  W * Real.logb 2 (1 + p * |h| ^ 2 / N0)

theorem shannonRate_def (W p h N0 : ℝ) :
    shannonRate W p h N0 = W * Real.logb 2 (1 + p * |h| ^ 2 / N0) := by
  rfl

@[simp]
theorem shannonRate_zero_power (W h N0 : ℝ) : shannonRate W 0 h N0 = 0 := by
  simp [shannonRate_def]

/-- For nonnegative bandwidth `W`, nonnegative power `p`, and positive noise power `N0`, the
Shannon transmission rate is nonnegative. -/
theorem shannonRate_nonneg {W p N0 : ℝ} (hW : 0 ≤ W) (hp : 0 ≤ p) (hN0 : 0 < N0) (h : ℝ) :
    0 ≤ shannonRate W p h N0 := by
  rw [shannonRate_def]
  apply mul_nonneg hW
  have h1 : 1 ≤ 1 + p * |h| ^ 2 / N0 := by
    have hq : 0 ≤ p * |h| ^ 2 / N0 := div_nonneg (mul_nonneg hp (sq_nonneg _)) hN0.le
    linarith
  exact Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1

/-- For positive bandwidth `W`, positive power `p`, nonzero channel gain `h ≠ 0`, and positive
noise power `N0`, the Shannon transmission rate is strictly positive. -/
theorem shannonRate_pos {W p h N0 : ℝ} (hW : 0 < W) (hp : 0 < p) (hh : h ≠ 0) (hN0 : 0 < N0) :
    0 < shannonRate W p h N0 := by
  rw [shannonRate_def]
  apply mul_pos hW
  have h1 : 1 < 1 + p * |h| ^ 2 / N0 := by
    have hsq : 0 < |h| ^ 2 := sq_pos_of_ne_zero (abs_ne_zero.2 hh)
    have hq : 0 < p * |h| ^ 2 / N0 := div_pos (mul_pos hp hsq) hN0
    linarith
  exact Real.logb_pos (by norm_num : (1 : ℝ) < 2) h1

/-- Coverage rate threshold predicate `R0 ≤ R` for mmWave link admission. -/
def MeetsRateThreshold (R R0 : ℝ) : Prop :=
  R0 ≤ R

theorem meetsRateThreshold_def (R R0 : ℝ) : MeetsRateThreshold R R0 = (R0 ≤ R) := by
  rfl

@[simp]
theorem meetsRateThreshold_iff {R R0 : ℝ} : MeetsRateThreshold R R0 ↔ R0 ≤ R := by
  rfl

/-- Two-lobe directional UAV antenna gain: main-lobe gain `Gm` when the sector angle `Φ` lies in
`[-θb / 2, θb / 2]`, and side-lobe gain `Gs` otherwise. -/
def uavAntennaGain (θb Gm Gs Φ : ℝ) : ℝ :=
  if -θb / 2 ≤ Φ ∧ Φ ≤ θb / 2 then Gm else Gs

theorem uavAntennaGain_def (θb Gm Gs Φ : ℝ) :
    uavAntennaGain θb Gm Gs Φ = (if -θb / 2 ≤ Φ ∧ Φ ≤ θb / 2 then Gm else Gs) := by
  rfl

@[simp]
theorem uavAntennaGain_of_mem_beam {θb Gm Gs Φ : ℝ} (h1 : -θb / 2 ≤ Φ) (h2 : Φ ≤ θb / 2) :
    uavAntennaGain θb Gm Gs Φ = Gm := by
  simp [uavAntennaGain_def, h1, h2]

@[simp]
theorem uavAntennaGain_of_not_mem_beam {θb Gm Gs Φ : ℝ} (h : ¬ (-θb / 2 ≤ Φ ∧ Φ ≤ θb / 2)) :
    uavAntennaGain θb Gm Gs Φ = Gs := by
  simp [uavAntennaGain_def, h]

/-- Air-to-air received power `P * GA * ζA * HA * d ^ (-αA)` at distance `d` with path-loss
exponent `αA`. -/
def uavReceivedPower (P GA ζA HA d αA : ℝ) : ℝ :=
  P * GA * ζA * HA * d ^ (-αA)

theorem uavReceivedPower_def (P GA ζA HA d αA : ℝ) :
    uavReceivedPower P GA ζA HA d αA = P * GA * ζA * HA * d ^ (-αA) := by
  rfl

/-- Aggregate air-to-air interference power from all transmitting UAVs `j ∈ Uset` other than `k`. -/
def uavInterference {K : Type*} [DecidableEq K] (Uset : Finset K) (k : K) (P ζA αA : ℝ)
    (GA HA d : K → ℝ) : ℝ :=
  ∑ j ∈ Uset.erase k, uavReceivedPower P (GA j) ζA (HA j) (d j) αA

theorem uavInterference_def {K : Type*} [DecidableEq K] (Uset : Finset K) (k : K) (P ζA αA : ℝ)
    (GA HA d : K → ℝ) :
    uavInterference Uset k P ζA αA GA HA d =
      ∑ j ∈ Uset.erase k, uavReceivedPower P (GA j) ζA (HA j) (d j) αA := by
  rfl

@[simp]
theorem uavInterference_singleton {K : Type*} [DecidableEq K] (k : K) (P ζA αA : ℝ)
    (GA HA d : K → ℝ) :
    uavInterference {k} k P ζA αA GA HA d = 0 := by
  simp [uavInterference_def]

/-- Air-to-air signal-to-interference-plus-noise ratio
`(PA * Gm * ζA * HA * d ^ (-αA)) / (I + σ ^ 2)`. -/
def uavSINR (PA Gm ζA HA d αA I σ : ℝ) : ℝ :=
  PA * Gm * ζA * HA * d ^ (-αA) / (I + σ ^ 2)

theorem uavSINR_def (PA Gm ζA HA d αA I σ : ℝ) :
    uavSINR PA Gm ζA HA d αA I σ = PA * Gm * ζA * HA * d ^ (-αA) / (I + σ ^ 2) := by
  rfl

/-- Air-to-air SINR expressed as received power `uavReceivedPower` divided by interference plus
noise `I + σ ^ 2`. -/
theorem uavSINR_eq_uavReceivedPower_div (P Gm ζA HA d αA I σ : ℝ) :
    uavSINR P Gm ζA HA d αA I σ = uavReceivedPower P Gm ζA HA d αA / (I + σ ^ 2) := by
  rfl

/-- Common downlink multicast transmission rate `min_{u ∈ Uk} Rdl u` adopted by a UAV across its
nonempty scheduled user cluster `Uk`. -/
def downlinkMulticastRate {U : Type*} (Uk : Finset U) (hUk : Uk.Nonempty) (Rdl : U → ℝ) : ℝ :=
  Uk.inf' hUk Rdl

theorem downlinkMulticastRate_def {U : Type*} (Uk : Finset U) (hUk : Uk.Nonempty) (Rdl : U → ℝ) :
    downlinkMulticastRate Uk hUk Rdl = Uk.inf' hUk Rdl := by
  rfl

@[simp]
theorem downlinkMulticastRate_le {U : Type*} {Uk : Finset U} (hUk : Uk.Nonempty) (Rdl : U → ℝ)
    {u : U} (hu : u ∈ Uk) :
    downlinkMulticastRate Uk hUk Rdl ≤ Rdl u := by
  rw [downlinkMulticastRate_def]
  exact Finset.inf'_le Rdl hu

@[simp]
theorem le_downlinkMulticastRate_iff {U : Type*} {Uk : Finset U} (hUk : Uk.Nonempty) (Rdl : U → ℝ)
    {c : ℝ} :
    c ≤ downlinkMulticastRate Uk hUk Rdl ↔ ∀ u ∈ Uk, c ≤ Rdl u := by
  rw [downlinkMulticastRate_def]
  exact Finset.le_inf'_iff hUk Rdl

/-! ### Section II-B: Uplink Bottleneck Duration, Idle Time, and Two-Hop Relay Timing -/

/-- Payload transmission duration `s / R` required to send `s` bits at rate `R`. -/
def txDuration (s R : ℝ) : ℝ :=
  s / R

theorem txDuration_def (s R : ℝ) : txDuration s R = s / R := by
  rfl

@[simp]
theorem txDuration_zero_bits (R : ℝ) : txDuration 0 R = 0 := by
  simp [txDuration_def]

/-- For nonnegative payload `s` and positive rates `0 < R₁ ≤ R₂`, transmission duration is
antitone in the rate. -/
theorem txDuration_anti_rate {s R₁ R₂ : ℝ} (hs : 0 ≤ s) (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) :
    txDuration s R₂ ≤ txDuration s R₁ := by
  rw [txDuration_def, txDuration_def]
  exact div_le_div_of_nonneg_left hs hR₁ hR

/-- Minimum uplink rate `min_{u ∈ Ulos} R u` across a nonempty scheduled LOS user set `Ulos`. -/
def minScheduledRate {U : Type*} (Ulos : Finset U) (hU : Ulos.Nonempty) (R : U → ℝ) : ℝ :=
  Ulos.inf' hU R

theorem minScheduledRate_def {U : Type*} (Ulos : Finset U) (hU : Ulos.Nonempty) (R : U → ℝ) :
    minScheduledRate Ulos hU R = Ulos.inf' hU R := by
  rfl

@[simp]
theorem minScheduledRate_le {U : Type*} {Ulos : Finset U} (hU : Ulos.Nonempty) (R : U → ℝ)
    {u : U} (hu : u ∈ Ulos) :
    minScheduledRate Ulos hU R ≤ R u := by
  rw [minScheduledRate_def]
  exact Finset.inf'_le R hu

@[simp]
theorem le_minScheduledRate_iff {U : Type*} {Ulos : Finset U} (hU : Ulos.Nonempty) (R : U → ℝ)
    {c : ℝ} :
    c ≤ minScheduledRate Ulos hU R ↔ ∀ u ∈ Ulos, c ≤ R u := by
  rw [minScheduledRate_def]
  exact Finset.le_inf'_iff hU R

theorem minScheduledRate_pos {U : Type*} {Ulos : Finset U} (hU : Ulos.Nonempty) {R : U → ℝ}
    (hR : ∀ u ∈ Ulos, 0 < R u) :
    0 < minScheduledRate Ulos hU R := by
  rw [minScheduledRate_def]
  exact (Finset.lt_inf'_iff hU).2 hR

/-- Maximum uplink transmission duration `max_{u ∈ Ulos} (s / R u)` over a nonempty LOS set. -/
def maxUplinkDuration {U : Type*} (Ulos : Finset U) (hU : Ulos.Nonempty) (s : ℝ)
    (R : U → ℝ) : ℝ :=
  Ulos.sup' hU (fun u ↦ txDuration s (R u))

theorem maxUplinkDuration_def {U : Type*} (Ulos : Finset U) (hU : Ulos.Nonempty) (s : ℝ)
    (R : U → ℝ) :
    maxUplinkDuration Ulos hU s R = Ulos.sup' hU (fun u ↦ txDuration s (R u)) := by
  rfl

/-- The maximum uplink transmission duration across `Ulos` equals `s` divided by
`minScheduledRate Ulos hU R` whenever `0 ≤ s` and all scheduled rates are positive. -/
theorem maxUplinkDuration_eq_txDuration_minScheduledRate {U : Type*} (Ulos : Finset U)
    (hU : Ulos.Nonempty) {s : ℝ} (hs : 0 ≤ s) {R : U → ℝ} (hR : ∀ u ∈ Ulos, 0 < R u) :
    maxUplinkDuration Ulos hU s R = txDuration s (minScheduledRate Ulos hU R) := by
  have hmin_pos : 0 < minScheduledRate Ulos hU R := minScheduledRate_pos hU hR
  apply le_antisymm
  · rw [maxUplinkDuration_def, Finset.sup'_le_iff]
    intro u hu
    exact txDuration_anti_rate hs hmin_pos (minScheduledRate_le hU R hu)
  · obtain ⟨uMin, huMin, hEq⟩ := Finset.exists_mem_eq_inf' hU R
    rw [minScheduledRate_def, hEq, maxUplinkDuration_def]
    exact Finset.le_sup' (fun u ↦ txDuration s (R u)) huMin

/-- Literal difference `s / RuBar - s / Rmin` written in the prose formula for idle time. -/
def sourceIdleTime (s RuBar Rmin : ℝ) : ℝ :=
  txDuration s RuBar - txDuration s Rmin

theorem sourceIdleTime_def (s RuBar Rmin : ℝ) :
    sourceIdleTime s RuBar Rmin = txDuration s RuBar - txDuration s Rmin := by
  rfl

/-- Nonnegative waiting duration `s / Rmin - s / RuBar` available at a faster LOS relay `uBar`
before the bottleneck uplink slot `s / Rmin` ends. -/
def relayIdleTime (s RuBar Rmin : ℝ) : ℝ :=
  txDuration s Rmin - txDuration s RuBar

theorem relayIdleTime_def (s RuBar Rmin : ℝ) :
    relayIdleTime s RuBar Rmin = txDuration s Rmin - txDuration s RuBar := by
  rfl

@[simp]
theorem sourceIdleTime_eq_neg_relayIdleTime (s RuBar Rmin : ℝ) :
    sourceIdleTime s RuBar Rmin = -relayIdleTime s RuBar Rmin := by
  simp [sourceIdleTime_def, relayIdleTime_def]

/-- For `0 ≤ s` and `0 < Rmin ≤ RuBar`, the relay idle window `relayIdleTime` is nonnegative. -/
theorem relayIdleTime_nonneg {s RuBar Rmin : ℝ} (hs : 0 ≤ s) (hRmin : 0 < Rmin)
    (hR : Rmin ≤ RuBar) :
    0 ≤ relayIdleTime s RuBar Rmin := by
  rw [relayIdleTime_def]
  exact sub_nonneg.2 (txDuration_anti_rate hs hRmin hR)

/-- Two-hop D2D-plus-mmWave transmission duration `s / Rd2d + s / RuBar` for forwarding a non-LOS
user's model via relay `uBar`. -/
def relayTxDuration (s Rd2d RuBar : ℝ) : ℝ :=
  txDuration s Rd2d + txDuration s RuBar

theorem relayTxDuration_def (s Rd2d RuBar : ℝ) :
    relayTxDuration s Rd2d RuBar = txDuration s Rd2d + txDuration s RuBar := by
  rfl

theorem relayTxDuration_pos {s Rd2d RuBar : ℝ} (hs : 0 < s) (h1 : 0 < Rd2d) (h2 : 0 < RuBar) :
    0 < relayTxDuration s Rd2d RuBar := by
  rw [relayTxDuration_def, txDuration_def, txDuration_def]
  exact add_pos (div_pos hs h1) (div_pos hs h2)

/-! ### Section III-A: Empirical Loss, Sample Ratios, SGD, and Two-Tier Aggregation -/

section FederatedLearning

variable {D U K E : Type*}

/-- Empirical local training loss `(Du.card)⁻¹ * ∑ x ∈ Du, f x w` on a finite dataset `Du`. -/
def empiricalLoss (Du : Finset D) (f : D → E → ℝ) (w : E) : ℝ :=
  (Du.card : ℝ)⁻¹ * ∑ x ∈ Du, f x w

theorem empiricalLoss_def (Du : Finset D) (f : D → E → ℝ) (w : E) :
    empiricalLoss Du f w = (Du.card : ℝ)⁻¹ * ∑ x ∈ Du, f x w := by
  rfl

@[simp]
theorem empiricalLoss_empty (f : D → E → ℝ) (w : E) :
    empiricalLoss (∅ : Finset D) f w = 0 := by
  simp [empiricalLoss_def]

/-- Ratio `Du.card / Dtot.card` of sample cardinalities between two finite datasets. -/
def sampleRatio (Du Dtot : Finset D) : ℝ :=
  (Du.card : ℝ) / (Dtot.card : ℝ)

theorem sampleRatio_def (Du Dtot : Finset D) :
    sampleRatio Du Dtot = (Du.card : ℝ) / (Dtot.card : ℝ) := by
  rfl

theorem sampleRatio_nonneg (Du Dtot : Finset D) : 0 ≤ sampleRatio Du Dtot := by
  rw [sampleRatio_def]
  positivity

/-- Multiplicative chain rule `(Dk.card / Dtot.card) * (Du.card / Dk.card) = Du.card / Dtot.card`
for a nonempty cluster dataset `Dk`. -/
theorem sampleRatio_mul_sampleRatio {Du Dk Dtot : Finset D} (hDk : Dk.Nonempty) :
    sampleRatio Dk Dtot * sampleRatio Du Dk = sampleRatio Du Dtot := by
  rw [sampleRatio_def, sampleRatio_def, sampleRatio_def]
  have hcard : (Dk.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hDk.card_pos.ne'
  field_simp [hcard]

/-- When pairwise disjoint local datasets `Du u` (`u ∈ S`) partition a nonempty dataset `Dtot`,
their sample ratios sum to `1`. -/
theorem sum_sampleRatio_eq_one [DecidableEq D] {S : Finset U} {Du : U → Finset D} {Dtot : Finset D}
    (hdisj : (S : Set U).PairwiseDisjoint Du) (hU : S.biUnion Du = Dtot) (hne : Dtot.Nonempty) :
    ∑ u ∈ S, sampleRatio (Du u) Dtot = 1 := by
  simp only [sampleRatio_def, ← Finset.sum_div]
  have hcard : (∑ u ∈ S, ((Du u).card : ℝ)) = (Dtot.card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion hdisj).symm.trans (congrArg Finset.card hU)
  have hpos : (Dtot.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hne.card_pos.ne'
  rw [hcard, div_self hpos]

/-- Weighted average loss `∑ u ∈ S, m u * Fu u w` across a finite participant set `S`. -/
def weightedLoss (S : Finset U) (m : U → ℝ) (Fu : U → E → ℝ) (w : E) : ℝ :=
  ∑ u ∈ S, m u * Fu u w

theorem weightedLoss_def (S : Finset U) (m : U → ℝ) (Fu : U → E → ℝ) (w : E) :
    weightedLoss S m Fu w = ∑ u ∈ S, m u * Fu u w := by
  rfl

@[simp]
theorem weightedLoss_empty (m : U → ℝ) (Fu : U → E → ℝ) (w : E) :
    weightedLoss (∅ : Finset U) m Fu w = 0 := by
  simp [weightedLoss_def]

/-- When pairwise disjoint nonempty local datasets `Du u` (`u ∈ S`) partition `Dtot`, the
sample-ratio-weighted average of local empirical losses equals the global empirical loss on
`Dtot`. -/
theorem weightedLoss_empiricalLoss_eq [DecidableEq D] {S : Finset U} {Du : U → Finset D}
    {Dtot : Finset D} (hdisj : (S : Set U).PairwiseDisjoint Du) (hpart : S.biUnion Du = Dtot)
    (hne : ∀ u ∈ S, (Du u).Nonempty) (f : D → E → ℝ) (w : E) :
    weightedLoss S (fun u ↦ sampleRatio (Du u) Dtot) (fun u ↦ empiricalLoss (Du u) f) w =
      empiricalLoss Dtot f w := by
  rw [weightedLoss_def, empiricalLoss_def]
  have hsum :
      (∑ u ∈ S, sampleRatio (Du u) Dtot * empiricalLoss (Du u) f w) =
        ∑ u ∈ S, (Dtot.card : ℝ)⁻¹ * ∑ x ∈ Du u, f x w := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [sampleRatio_def, empiricalLoss_def]
    have hcard : ((Du u).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hne u hu).card_pos.ne'
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul, div_eq_inv_mul]
  rw [hsum, ← Finset.mul_sum, ← Finset.sum_biUnion hdisj, hpart]

/-- Single local stochastic gradient descent step `w - lr • g`. -/
def localSGDStep [AddCommGroup E] [Module ℝ E] (lr : ℝ) (w g : E) : E :=
  w - lr • g

theorem localSGDStep_def [AddCommGroup E] [Module ℝ E] (lr : ℝ) (w g : E) :
    localSGDStep lr w g = w - lr • g := by
  rfl

@[simp]
theorem localSGDStep_zero_lr [AddCommGroup E] [Module ℝ E] (w g : E) :
    localSGDStep 0 w g = w := by
  simp [localSGDStep_def]

/-- Weighted parameter average `∑ u ∈ S, m u • w u` across a finite set `S` of participants or
clusters. -/
def weightedModelAvg [AddCommMonoid E] [Module ℝ E] (S : Finset U) (m : U → ℝ) (w : U → E) : E :=
  ∑ u ∈ S, m u • w u

theorem weightedModelAvg_def [AddCommMonoid E] [Module ℝ E] (S : Finset U) (m : U → ℝ)
    (w : U → E) :
    weightedModelAvg S m w = ∑ u ∈ S, m u • w u := by
  rfl

@[simp]
theorem weightedModelAvg_empty [AddCommMonoid E] [Module ℝ E] (m : U → ℝ) (w : U → E) :
    weightedModelAvg (∅ : Finset U) m w = 0 := by
  simp [weightedModelAvg_def]

/-- If every client updates via `localSGDStep lr (w u) (g u)`, the weighted model average evolves
by subtracting `lr` times the weighted stochastic gradient average. -/
theorem weightedModelAvg_localSGDStep [AddCommGroup E] [Module ℝ E] (S : Finset U) (m : U → ℝ)
    (lr : ℝ) (w g : U → E) :
    weightedModelAvg S m (fun u ↦ localSGDStep lr (w u) (g u)) =
      weightedModelAvg S m w - lr • weightedModelAvg S m g := by
  simp only [weightedModelAvg_def, localSGDStep_def, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [smul_comm]

/-- Two-tier hierarchical parameter aggregation: when pairwise disjoint UAV clusters `Uk k`
(`k ∈ Kset`) partition `Uinv` and client weights factor as `m u = mTilde k * mHat k u`, weighting
each cluster's local aggregate by `mTilde k` recovers the exact global weighted model average. -/
theorem hierarchical_model_aggregation [DecidableEq U] [AddCommMonoid E] [Module ℝ E]
    {Kset : Finset K} {Uk : K → Finset U} {Uinv : Finset U}
    (hdisj : (Kset : Set K).PairwiseDisjoint Uk) (hpart : Kset.biUnion Uk = Uinv)
    {mTilde : K → ℝ} {mHat : K → U → ℝ} {m : U → ℝ}
    (hm : ∀ k ∈ Kset, ∀ u ∈ Uk k, m u = mTilde k * mHat k u) (w : U → E) :
    weightedModelAvg Kset mTilde (fun k ↦ weightedModelAvg (Uk k) (mHat k) w) =
      weightedModelAvg Uinv m w := by
  rw [← hpart, weightedModelAvg_def, weightedModelAvg_def, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [weightedModelAvg_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [hm k hk u hu, mul_smul]

/-- Two-tier hierarchical loss aggregation: under the same cluster partition and weight
factorization `m u = mTilde k * mHat k u`, the `mTilde`-weighted average of cluster losses equals
the global weighted loss. -/
theorem hierarchical_loss_aggregation [DecidableEq U]
    {Kset : Finset K} {Uk : K → Finset U} {Uinv : Finset U}
    (hdisj : (Kset : Set K).PairwiseDisjoint Uk) (hpart : Kset.biUnion Uk = Uinv)
    {mTilde : K → ℝ} {mHat : K → U → ℝ} {m : U → ℝ}
    (hm : ∀ k ∈ Kset, ∀ u ∈ Uk k, m u = mTilde k * mHat k u) (Fu : U → E → ℝ) (w : E) :
    weightedLoss Kset mTilde (fun k ↦ weightedLoss (Uk k) (mHat k) Fu) w =
      weightedLoss Uinv m Fu w := by
  rw [← hpart, weightedLoss_def, weightedLoss_def, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [weightedLoss_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [hm k hk u hu, mul_assoc]

/-- Under uniform cluster shares `mTilde k = (Kset.card)⁻¹`, cluster-weighted aggregation reduces
to the unweighted arithmetic mean `(Kset.card)⁻¹ • ∑ k ∈ Kset, wCluster k`. -/
theorem uniform_cluster_model_aggregation [AddCommMonoid E] [Module ℝ E]
    (Kset : Finset K) (wCluster : K → E) :
    weightedModelAvg Kset (fun _ ↦ (Kset.card : ℝ)⁻¹) wCluster =
      (Kset.card : ℝ)⁻¹ • ∑ k ∈ Kset, wCluster k := by
  rw [weightedModelAvg_def, Finset.smul_sum]

end FederatedLearning

/-- Concrete five-cluster, two-sample-per-device counterexample showing that dividing the sum of
cluster averages by total sample count `Dtot.card` (`10`) instead of `Kset.card` (`5`) differs
from the global sample-weighted average (`1 / 2 ≠ 1`), even when all clusters have equal size. -/
theorem literal_div_D_global_model_counterexample :
    let Kset : Finset (Fin 5) := Finset.univ
    let Du : Fin 5 → Finset ℕ := fun u ↦ {2 * u.val, 2 * u.val + 1}
    let Dtot : Finset ℕ := Kset.biUnion Du
    let m : Fin 5 → ℝ := fun u ↦ sampleRatio (Du u) Dtot
    let mHat : Fin 5 → Fin 5 → ℝ := fun k u ↦ sampleRatio (Du u) (Du k)
    let w : Fin 5 → ℝ := fun _ ↦ 1
    let wCluster : Fin 5 → ℝ := fun k ↦ weightedModelAvg ({k} : Finset (Fin 5)) (mHat k) w
    Dtot.card = 10 ∧
      ((Dtot.card : ℝ)⁻¹ • ∑ k ∈ Kset, wCluster k) ≠ weightedModelAvg Kset m w := by
  intro Kset Du Dtot m mHat w wCluster
  have hDtot : Dtot = Finset.range 10 := by decide
  have hcard : Dtot.card = 10 := by rw [hDtot, Finset.card_range]
  have hwc : ∀ k : Fin 5, wCluster k = 1 := fun k ↦ by
    have hk : (Du k).card = 2 := by
      fin_cases k <;> decide
    simp [wCluster, weightedModelAvg_def, mHat, sampleRatio_def, hk, w]
  have hm : ∀ u : Fin 5, m u = 1 / 5 := fun u ↦ by
    have hu : (Du u).card = 2 := by
      fin_cases u <;> decide
    simp only [m, sampleRatio_def, hcard, hu]
    norm_num
  refine ⟨hcard, ?_⟩
  have hL : (Dtot.card : ℝ)⁻¹ • ∑ k ∈ Kset, wCluster k = 1 / 2 := by
    simp [hcard, hwc, Kset]
    norm_num
  have hR : weightedModelAvg Kset m w = 1 := by
    simp [weightedModelAvg_def, hm, w, Kset]
  rw [hL, hR]
  norm_num

/-- Concrete two-cluster counterexample with unequal cluster dataset sizes (`1` vs `3` samples)
showing that the unweighted cluster arithmetic mean (`2`) differs from the exact sample-weighted
global average (`3`), whereas `hierarchical_model_aggregation` recovers `3`. -/
theorem uniform_cluster_avg_unequal_sizes_counterexample :
    let Kset : Finset (Fin 2) := Finset.univ
    let Du : Fin 2 → Finset ℕ := fun u ↦ if u = 0 then {0} else {1, 2, 3}
    let Dtot : Finset ℕ := Kset.biUnion Du
    let m : Fin 2 → ℝ := fun u ↦ sampleRatio (Du u) Dtot
    let mHat : Fin 2 → Fin 2 → ℝ := fun k u ↦ sampleRatio (Du u) (Du k)
    let mTilde : Fin 2 → ℝ := fun k ↦ sampleRatio (Du k) Dtot
    let w : Fin 2 → ℝ := fun u ↦ if u = 0 then 0 else 4
    let wCluster : Fin 2 → ℝ := fun k ↦ weightedModelAvg ({k} : Finset (Fin 2)) (mHat k) w
    weightedModelAvg Kset mTilde wCluster = weightedModelAvg Kset m w ∧
      ((Kset.card : ℝ)⁻¹ • ∑ k ∈ Kset, wCluster k) ≠ weightedModelAvg Kset m w := by
  intro Kset Du Dtot m mHat mTilde w wCluster
  have hdisj : (Kset : Set (Fin 2)).PairwiseDisjoint (fun k ↦ ({k} : Finset (Fin 2))) := by
    intro a _ b _ hab
    simp [hab]
  have hpart : Kset.biUnion (fun k ↦ ({k} : Finset (Fin 2))) = Kset := by
    ext x; simp [Kset]
  have hHier : weightedModelAvg Kset mTilde wCluster = weightedModelAvg Kset m w := by
    refine hierarchical_model_aggregation hdisj hpart (fun k _ u hu ↦ ?_) w
    rw [Finset.mem_singleton] at hu
    subst u
    have hDu : (Du k).Nonempty := by fin_cases k <;> simp [Du]
    simpa [m, mTilde, mHat] using (sampleRatio_mul_sampleRatio (Du := Du k) (Dk := Du k)
      (Dtot := Dtot) hDu).symm
  have hDtot : Dtot = {0, 1, 2, 3} := by decide
  have hcard : Dtot.card = 4 := by rw [hDtot]; decide
  have hwc0 : wCluster 0 = 0 := by
    simp [wCluster, weightedModelAvg_def, mHat, sampleRatio_def, Du, w]
  have hwc1 : wCluster 1 = 4 := by
    simp [wCluster, weightedModelAvg_def, mHat, sampleRatio_def, Du, w]
  have hm1 : m 1 = 3 / 4 := by
    simp [m, sampleRatio_def, hcard, Du]
  refine ⟨hHier, ?_⟩
  have hL : (Kset.card : ℝ)⁻¹ • ∑ k ∈ Kset, wCluster k = 2 := by
    simp [Kset, Fin.sum_univ_two, hwc0, hwc1]
    norm_num
  have hR : weightedModelAvg Kset m w = 3 := by
    simp [weightedModelAvg_def, Kset, Fin.sum_univ_two, hm1, w]
  rw [hL, hR]
  norm_num

/-! ### Section IV-A: Federated Learning Latency and Energy Consumption Model -/

/-- Local learning computation time `Tl * (Qu * Du / fu)` for `Tl` local iterations processing
`Du` samples at `Qu` CPU cycles/sample and CPU clock frequency `fu`. -/
def localCompTime (Tl Qu Du fu : ℝ) : ℝ :=
  Tl * (Qu * Du / fu)

theorem localCompTime_def (Tl Qu Du fu : ℝ) :
    localCompTime Tl Qu Du fu = Tl * (Qu * Du / fu) := by
  rfl

/-- Single-iteration FL duration `max_{u ∈ Uk} Tcomp u + max_{u ∈ Uk} Tcom u + s / Rk` at UAV `k`
serving a nonempty user cluster `Uk`. -/
def uavClusterTime {U : Type*} (Uk : Finset U) (hUk : Uk.Nonempty) (Tcomp Tcom : U → ℝ)
    (s Rk : ℝ) : ℝ :=
  Uk.sup' hUk Tcomp + Uk.sup' hUk Tcom + txDuration s Rk

theorem uavClusterTime_def {U : Type*} (Uk : Finset U) (hUk : Uk.Nonempty) (Tcomp Tcom : U → ℝ)
    (s Rk : ℝ) :
    uavClusterTime Uk hUk Tcomp Tcom s Rk =
      Uk.sup' hUk Tcomp + Uk.sup' hUk Tcom + txDuration s Rk := by
  rfl

/-- Total FL latency `T * (max_{k ∈ Kset} τk k + Tdiss)` across `T` global iterations over a
nonempty UAV set `Kset` with inter-UAV dissemination delay `Tdiss`. -/
def totalFLTime {K : Type*} (Kset : Finset K) (hK : Kset.Nonempty) (T : ℝ) (τk : K → ℝ)
    (Tdiss : ℝ) : ℝ :=
  T * (Kset.sup' hK τk + Tdiss)

theorem totalFLTime_def {K : Type*} (Kset : Finset K) (hK : Kset.Nonempty) (T : ℝ) (τk : K → ℝ)
    (Tdiss : ℝ) :
    totalFLTime Kset hK T τk Tdiss = T * (Kset.sup' hK τk + Tdiss) := by
  rfl

/-- Total FL latency using per-UAV cluster maxima is upper-bounded by splitting the computation,
uplink communication, and downlink broadcast maxima across the global user set `Uinv` and UAV
set `Kset`. -/
theorem totalFLTime_le_split_max {K U : Type*} [DecidableEq K] [DecidableEq U] {Kset : Finset K}
    (hK : Kset.Nonempty) {Uk : K → Finset U} (hUk : ∀ k ∈ Kset, (Uk k).Nonempty)
    {Uinv : Finset U} (hpart : Kset.biUnion Uk = Uinv) (hU : Uinv.Nonempty) {T : ℝ} (hT : 0 ≤ T)
    (Tcomp Tcom : U → ℝ) (s : ℝ) (Rk : K → ℝ) (Tdiss : ℝ) :
    totalFLTime Kset hK T
        (fun k ↦ if hk : k ∈ Kset then uavClusterTime (Uk k) (hUk k hk) Tcomp Tcom s (Rk k)
          else 0)
        Tdiss ≤
      T * (Uinv.sup' hU Tcomp + Uinv.sup' hU Tcom +
        Kset.sup' hK (fun k ↦ txDuration s (Rk k)) + Tdiss) := by
  rw [totalFLTime_def]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hT
  rw [Finset.sup'_le_iff]
  intro k hk
  simp only [hk, ↓reduceDIte, uavClusterTime_def]
  have hsub : Uk k ⊆ Uinv := by
    rw [← hpart]
    exact Finset.subset_biUnion_of_mem Uk hk
  have h1 : (Uk k).sup' (hUk k hk) Tcomp ≤ Uinv.sup' hU Tcomp := by
    rw [Finset.sup'_le_iff]
    exact fun u hu ↦ Finset.le_sup' Tcomp (hsub hu)
  have h2 : (Uk k).sup' (hUk k hk) Tcom ≤ Uinv.sup' hU Tcom := by
    rw [Finset.sup'_le_iff]
    exact fun u hu ↦ Finset.le_sup' Tcom (hsub hu)
  have h3 : txDuration s (Rk k) ≤ Kset.sup' hK (fun k' ↦ txDuration s (Rk k')) :=
    Finset.le_sup' (fun k' ↦ txDuration s (Rk k')) hk
  linarith

/-- Per-iteration local CMOS computation energy `Tloc * Cu * Du * α * fu ^ 2` at a user device. -/
def udCompEnergy (Tloc Cu Du α fu : ℝ) : ℝ :=
  Tloc * Cu * Du * α * fu ^ 2

theorem udCompEnergy_def (Tloc Cu Du α fu : ℝ) :
    udCompEnergy Tloc Cu Du α fu = Tloc * Cu * Du * α * fu ^ 2 := by
  rfl

/-- Per-iteration wireless transmission energy `P * Tcom` at transmit power `P` over duration
`Tcom`. -/
def commEnergy (P Tcom : ℝ) : ℝ :=
  P * Tcom

theorem commEnergy_def (P Tcom : ℝ) : commEnergy P Tcom = P * Tcom := by
  rfl

/-- Rotary-wing UAV hovering power `sqrt ((mass * g) ^ 3 / (2 * π * rp ^ 2 * np * ρ))`. -/
def uavHoverPower (mass g rp np ρ : ℝ) : ℝ :=
  Real.sqrt ((mass * g) ^ 3 / (2 * Real.pi * rp ^ 2 * np * ρ))

theorem uavHoverPower_def (mass g rp np ρ : ℝ) :
    uavHoverPower mass g rp np ρ =
      Real.sqrt ((mass * g) ^ 3 / (2 * Real.pi * rp ^ 2 * np * ρ)) := by
  rfl

theorem uavHoverPower_nonneg (mass g rp np ρ : ℝ) : 0 ≤ uavHoverPower mass g rp np ρ := by
  rw [uavHoverPower_def]
  exact Real.sqrt_nonneg _

/-- Per-iteration UAV hovering energy `phov * τiter`. -/
def uavHoverEnergy (phov τiter : ℝ) : ℝ :=
  phov * τiter

theorem uavHoverEnergy_def (phov τiter : ℝ) : uavHoverEnergy phov τiter = phov * τiter := by
  rfl

/-- Total UAV energy `T * (Ehov + Ecom)` over `T` global iterations. -/
def uavTotalEnergy (T Ehov Ecom : ℝ) : ℝ :=
  T * (Ehov + Ecom)

theorem uavTotalEnergy_def (T Ehov Ecom : ℝ) :
    uavTotalEnergy T Ehov Ecom = T * (Ehov + Ecom) := by
  rfl

/-- Total user-device energy `T * (Ecomp + Ecom)` over `T` global iterations. -/
def udTotalEnergy (T Ecomp Ecom : ℝ) : ℝ :=
  T * (Ecomp + Ecom)

theorem udTotalEnergy_def (T Ecomp Ecom : ℝ) :
    udTotalEnergy T Ecomp Ecom = T * (Ecomp + Ecom) := by
  rfl

end Papers.arxiv_2303_00032
