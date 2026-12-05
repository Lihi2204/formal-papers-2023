module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammadali Mohammadi, Tung T. Vu, Hien Quoc Ngo, and Michail Matthaiou, "Network-Assisted
Full-Duplex Cell-Free Massive MIMO: Spectral and Energy Efficiencies", arXiv:2304.07161 (v1),
https://arxiv.org/abs/2304.07161. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Network-Assisted Full-Duplex Cell-Free Massive MIMO

Formalizes the core system dimensions, channel statistics, circuit and backhaul power consumption
rates, NAFD and auxiliary optimization variables, downlink/uplink SINRs, achievable spectral
efficiencies (SEs), circuit and backhaul power consumption, energy efficiency (EE), and
full-backhaul upper bounds from Mohammadi, Vu, Ngo, and Matthaiou, *Network-Assisted Full-Duplex
Cell-Free Massive MIMO: Spectral and Energy Efficiencies* (`arXiv:2304.07161v1`).

## Main declarations

- **Dimensions, channels, and power rates**: `CellFreeDimensions`, `prelogFactor`,
  `ChannelStatistics`, `gammaDL`, `gammaUL`, `CircuitPowerRates`, `fixedUEPower`,
  `FullDuplexHardware`.
- **Variables**: `NAFDVariables`, `UplinkAuxVariables`, `canonicalUplinkAux`, `SEPenaltyPoint`,
  `EEPenaltyPoint`, `QoSSlackExtension`.
- **NAFD SINR, SE, power, and EE**: `dlSignalStrength`, `dlInterferencePlusNoise`, `dlSINR`,
  `dlSE`, `ulSignalNum`, `ulInterferencePlusNoise`, `ulSINR`, `ulSE`, `sumSE`, `ulTransmitPower`,
  `apPowerPiecewise`, `apPowerPoly`, `backhaulRateSx`, `backhaulRateRepaired`, `backhaulPower`,
  `backhaulPowerFromSx`, `effectiveCircuitAndTxPower`, `totalPower`, `backhaulPowerFull`,
  `totalPowerFullBH`, `energyEfficiency`, `energyEfficiencyFullBH`,
  `appendixDIExpectationPrinted`, `appendixDIExpectationRepaired`.

## Source correspondence

Sections II–IV & Appendix A of `arXiv:2304.07161v1` (`ArXiv.tex`):
`\label{phase:ULforCE}`, `\eqref{a}`–`\eqref{PbhvFD}`, `\eqref{eq:EE:def}`, `\eqref{Pbhfull}`,
`\eqref{eq:Ptotal:upper}`, and `\eqref{eq:ykdl:detect}`–`\eqref{eq:EDIkkp}`.

## Formalization notes

Models both the printed expressions and their sharp mathematical repairs for `\eqref{eq:Sx}` and
`\eqref{eq:EDIkkp}`; see `Papers/arxiv_2304_07161/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2304_07161

noncomputable section

/-! ### 1. Domain Structures -/

/-- Network dimensions, coherence/pilot lengths, bandwidth, and noise variance. -/
@[ext]
structure CellFreeDimensions where
  /-- Number of access points `M`. -/
  numAPs : ℕ
  /-- Number of downlink user equipments `K_d`. -/
  numDLUsers : ℕ
  /-- Number of uplink user equipments `K_u`. -/
  numULUsers : ℕ
  /-- Number of antennas per access point `N`. -/
  numAntennas : ℕ
  /-- Coherence block length `\tau_c`. -/
  coherenceLen : ℕ
  /-- Pilot sequence length `\tau_t`. -/
  pilotLen : ℕ
  /-- System bandwidth `B` (in Hz). -/
  bandwidth : ℝ
  /-- Receiver noise variance `\sigma_n^2` (in Watt). -/
  noiseVar : ℝ
  /-- Positivity of the number of APs. -/
  numAPs_pos : 0 < numAPs
  /-- Positivity of the number of DL UEs. -/
  numDLUsers_pos : 0 < numDLUsers
  /-- Positivity of the number of UL UEs. -/
  numULUsers_pos : 0 < numULUsers
  /-- Positivity of the number of antennas per AP. -/
  numAntennas_pos : 0 < numAntennas
  /-- Positivity of the pilot length. -/
  pilotLen_pos : 0 < pilotLen
  /-- Pilot length is strictly smaller than coherence block length. -/
  pilotLen_lt_coherenceLen : pilotLen < coherenceLen
  /-- Pairwise orthogonal pilots require `\tau_t \ge K_d + K_u`. -/
  pilotLen_ge_users : numDLUsers + numULUsers ≤ pilotLen
  /-- Positivity of system bandwidth. -/
  bandwidth_pos : 0 < bandwidth
  /-- Positivity of noise variance. -/
  noiseVar_pos : 0 < noiseVar

/-- Payload data pre-log factor `(\tau_c - \tau_t) / \tau_c`. -/
def prelogFactor (d : CellFreeDimensions) : ℝ :=
  ((d.coherenceLen - d.pilotLen : ℕ) : ℝ) / (d.coherenceLen : ℝ)

theorem prelogFactor_def (d : CellFreeDimensions) :
    prelogFactor d = ((d.coherenceLen - d.pilotLen : ℕ) : ℝ) / (d.coherenceLen : ℝ) := by
  rfl

/-- Positivity of the payload pre-log factor `(\tau_c - \tau_t) / \tau_c`. -/
theorem prelogFactor_pos (d : CellFreeDimensions) : 0 < prelogFactor d := by
  rw [prelogFactor_def]
  have hsub : 0 < d.coherenceLen - d.pilotLen := Nat.sub_pos_of_lt d.pilotLen_lt_coherenceLen
  have hcoh : 0 < d.coherenceLen := lt_trans d.pilotLen_pos d.pilotLen_lt_coherenceLen
  positivity

/-- Strict upper bound `(\tau_c - \tau_t) / \tau_c < 1`. -/
theorem prelogFactor_lt_one (d : CellFreeDimensions) : prelogFactor d < 1 := by
  rw [prelogFactor_def]
  have hcoh : (0 : ℝ) < (d.coherenceLen : ℝ) := by
    exact_mod_cast lt_trans d.pilotLen_pos d.pilotLen_lt_coherenceLen
  rw [div_lt_one hcoh]
  exact_mod_cast Nat.sub_lt (lt_trans d.pilotLen_pos d.pilotLen_lt_coherenceLen) d.pilotLen_pos

/-- Large-scale fading statistics and normalized power budgets. -/
@[ext]
structure ChannelStatistics (d : CellFreeDimensions) where
  /-- Normalized pilot transmit power `\rho_t`. -/
  pilotPower : ℝ
  /-- Maximum normalized DL transmit power at each AP `\rho_d`. -/
  dlMaxPower : ℝ
  /-- Maximum normalized UL transmit power at each UL UE `\rho_u`. -/
  ulMaxPower : ℝ
  /-- AP-to-DL-UE large-scale fading coefficients `\beta_{mk}^{\dl}`. -/
  betaDL : Fin d.numAPs → Fin d.numDLUsers → ℝ
  /-- UL-UE-to-AP large-scale fading coefficients `\beta_{m\ell}^{\ul}`. -/
  betaUL : Fin d.numAPs → Fin d.numULUsers → ℝ
  /-- UL-UE-to-DL-UE cross-link large-scale fading coefficients `\beta_{k\ell}^{\mathtt{du}}`. -/
  betaDU : Fin d.numDLUsers → Fin d.numULUsers → ℝ
  /-- AP-to-AP cross-link large-scale fading coefficients `\beta_{mi}`. -/
  betaAP : Fin d.numAPs → Fin d.numAPs → ℝ
  /-- Positivity of pilot transmit power. -/
  pilotPower_pos : 0 < pilotPower
  /-- Positivity of maximum AP DL transmit power. -/
  dlMaxPower_pos : 0 < dlMaxPower
  /-- Positivity of maximum UL UE transmit power. -/
  ulMaxPower_pos : 0 < ulMaxPower
  /-- Nonnegativity of AP-to-DL-UE large-scale fading. -/
  betaDL_nonneg : ∀ m k, 0 ≤ betaDL m k
  /-- Nonnegativity of UL-UE-to-AP large-scale fading. -/
  betaUL_nonneg : ∀ m l, 0 ≤ betaUL m l
  /-- Nonnegativity of UE-to-UE large-scale fading. -/
  betaDU_nonneg : ∀ k l, 0 ≤ betaDU k l
  /-- Nonnegativity of AP-to-AP large-scale fading. -/
  betaAP_nonneg : ∀ m i, 0 ≤ betaAP m i
  /-- Zero diagonal AP-to-AP interference in NAFD mode (`\beta_{mm} = 0`). -/
  betaAP_diag : ∀ m, betaAP m m = 0

attribute [local simp] ChannelStatistics.betaAP_diag

/-- Circuit and backhaul power consumption rates. -/
@[ext]
structure CircuitPowerRates (d : CellFreeDimensions) where
  /-- AP power amplifier efficiency `\zeta_m \in (0, 1]`. -/
  paEffAP : Fin d.numAPs → ℝ
  /-- UL UE power amplifier efficiency `\chi \in (0, 1]`. -/
  paEffUE : ℝ
  /-- Internal DL circuit power per antenna at AP `m`, `P_{\mathtt{cdl},m}`. -/
  circuitDL : Fin d.numAPs → ℝ
  /-- Internal UL circuit power per antenna at AP `m`, `P_{\mathtt{cul},m}`. -/
  circuitUL : Fin d.numAPs → ℝ
  /-- Fixed DL backhaul power at AP `m`, `P_{\mathtt{fdl},m}`. -/
  backhaulFixedDL : Fin d.numAPs → ℝ
  /-- Fixed UL backhaul power at AP `m`, `P_{\mathtt{ful},m}`. -/
  backhaulFixedUL : Fin d.numAPs → ℝ
  /-- Traffic-dependent backhaul power coefficient `P_{\mathtt{bt},m}` (W/(bit/s)). -/
  backhaulTraffic : Fin d.numAPs → ℝ
  /-- Fixed UL UE circuit power `P_{\mathtt{U},\ell}`. -/
  ueCircuitUL : Fin d.numULUsers → ℝ
  /-- Fixed DL UE circuit power `P_{\mathtt{D},k}`. -/
  ueCircuitDL : Fin d.numDLUsers → ℝ
  /-- Positivity of AP power amplifier efficiency. -/
  paEffAP_pos : ∀ m, 0 < paEffAP m
  /-- Upper bound `\zeta_m \le 1`. -/
  paEffAP_le_one : ∀ m, paEffAP m ≤ 1
  /-- Positivity of UE power amplifier efficiency. -/
  paEffUE_pos : 0 < paEffUE
  /-- Upper bound `\chi \le 1`. -/
  paEffUE_le_one : paEffUE ≤ 1
  /-- Nonnegativity of AP DL circuit power. -/
  circuitDL_nonneg : ∀ m, 0 ≤ circuitDL m
  /-- Nonnegativity of AP UL circuit power. -/
  circuitUL_nonneg : ∀ m, 0 ≤ circuitUL m
  /-- Nonnegativity of fixed DL backhaul power. -/
  backhaulFixedDL_nonneg : ∀ m, 0 ≤ backhaulFixedDL m
  /-- Nonnegativity of fixed UL backhaul power. -/
  backhaulFixedUL_nonneg : ∀ m, 0 ≤ backhaulFixedUL m
  /-- Nonnegativity of traffic-dependent backhaul power coefficient. -/
  backhaulTraffic_nonneg : ∀ m, 0 ≤ backhaulTraffic m
  /-- Nonnegativity of fixed UL UE circuit power. -/
  ueCircuitUL_nonneg : ∀ l, 0 ≤ ueCircuitUL l
  /-- Nonnegativity of fixed DL UE circuit power. -/
  ueCircuitDL_nonneg : ∀ k, 0 ≤ ueCircuitDL k

/-- Antenna split and self-interference hardware parameters for the FD baseline. -/
@[ext]
structure FullDuplexHardware (d : CellFreeDimensions) where
  /-- Number of transmit antennas per AP `N_t`. -/
  numTxAntennas : ℕ
  /-- Number of receive antennas per AP `N_r`. -/
  numRxAntennas : ℕ
  /-- Antenna-number-preserved condition `N_t + N_r = N`. -/
  antenna_preserved : numTxAntennas + numRxAntennas = d.numAntennas
  /-- Positivity of transmit antenna count. -/
  numTx_pos : 0 < numTxAntennas
  /-- Positivity of receive antenna count. -/
  numRx_pos : 0 < numRxAntennas
  /-- Residual self-interference channel variance `\sigma_{\SI}^2`. -/
  residualSIPower : ℝ
  /-- Nonnegativity of residual SI power. -/
  residualSIPower_nonneg : 0 ≤ residualSIPower
  /-- Per-receive-antenna SIS circuit power `P_{\text{SIS},m}`. -/
  sisPower : Fin d.numAPs → ℝ
  /-- Nonnegativity of per-antenna SIS power. -/
  sisPower_nonneg : ∀ m, 0 ≤ sisPower m

/-- Primary NAFD optimization variables `(a, b, \theta, \varsigma, \alpha)`. -/
@[ext]
structure NAFDVariables (d : CellFreeDimensions) where
  /-- DL mode indicator variables `a_m`. -/
  a : Fin d.numAPs → ℝ
  /-- UL mode indicator variables `b_m`. -/
  b : Fin d.numAPs → ℝ
  /-- DL power control coefficients `\theta_{mk}`. -/
  theta : Fin d.numAPs → Fin d.numDLUsers → ℝ
  /-- UL transmit power control coefficients `\varsigma_\ell`. -/
  varsigma : Fin d.numULUsers → ℝ
  /-- Large-scale fading decoding (LSFD) weights `\alpha_{m\ell}`. -/
  alpha : Fin d.numAPs → Fin d.numULUsers → ℝ

/-- Auxiliary epigraph/SCA variables for uplink SINR reformulation. -/
@[ext]
structure UplinkAuxVariables (d : CellFreeDimensions) where
  /-- Auxiliary variables `\omega_{m\ell}` with `\omega_{m\ell}^2 \le b_m \varsigma_\ell`. -/
  omega : Fin d.numAPs → Fin d.numULUsers → ℝ
  /-- Auxiliary variables `\bar{\omega}_{mq}` with `\bar{\omega}_{mq}^2 \ge b_m \varsigma_q`. -/
  omegaBar : Fin d.numAPs → Fin d.numULUsers → ℝ
  /-- Auxiliary variables `\tilde{\omega}_{m\ell} \le \omega_{m\ell} \alpha_{m\ell}`. -/
  omegaTilde : Fin d.numAPs → Fin d.numULUsers → ℝ
  /-- Auxiliary variables `\hat{\omega}_{m\ell q} \ge \bar{\omega}_{mq} \alpha_{m\ell}`. -/
  omegaHat : Fin d.numAPs → Fin d.numULUsers → Fin d.numULUsers → ℝ
  /-- Auxiliary variables `\tilde{\alpha}_{m\ell} \ge \alpha_{m\ell}^2`. -/
  alphaTilde : Fin d.numAPs → Fin d.numULUsers → ℝ
  /-- Auxiliary variables `\hat{\alpha}_{m\ell} \ge b_m \tilde{\alpha}_{m\ell}`. -/
  alphaHat : Fin d.numAPs → Fin d.numULUsers → ℝ
  /-- Auxiliary variables `\bar{\eta}_{ik} \ge \theta_{ik}^2`. -/
  etaBar : Fin d.numAPs → Fin d.numDLUsers → ℝ
  /-- Auxiliary variables `\hat{\eta}_{mi\ell k} \ge \hat{\alpha}_{m\ell} \bar{\eta}_{ik}`. -/
  etaHat : Fin d.numAPs → Fin d.numAPs → Fin d.numULUsers → Fin d.numDLUsers → ℝ

/-- Canonical tight auxiliary variable assignment induced by primary NAFD variables `x`. -/
def canonicalUplinkAux {d : CellFreeDimensions} (x : NAFDVariables d) :
    UplinkAuxVariables d where
  omega := fun m l ↦ Real.sqrt (x.b m * x.varsigma l)
  omegaBar := fun m q ↦ Real.sqrt (x.b m * x.varsigma q)
  omegaTilde := fun m l ↦ Real.sqrt (x.b m * x.varsigma l) * x.alpha m l
  omegaHat := fun m l q ↦ Real.sqrt (x.b m * x.varsigma q) * x.alpha m l
  alphaTilde := fun m l ↦ (x.alpha m l) ^ 2
  alphaHat := fun m l ↦ x.b m * (x.alpha m l) ^ 2
  etaBar := fun i k ↦ (x.theta i k) ^ 2
  etaHat := fun m i l k ↦ x.b m * (x.alpha m l) ^ 2 * (x.theta i k) ^ 2

@[simp] theorem canonicalUplinkAux_omega {d : CellFreeDimensions} (x : NAFDVariables d)
    (m : Fin d.numAPs) (l : Fin d.numULUsers) :
    (canonicalUplinkAux x).omega m l = Real.sqrt (x.b m * x.varsigma l) := by rfl

@[simp] theorem canonicalUplinkAux_omegaBar {d : CellFreeDimensions} (x : NAFDVariables d)
    (m : Fin d.numAPs) (q : Fin d.numULUsers) :
    (canonicalUplinkAux x).omegaBar m q = Real.sqrt (x.b m * x.varsigma q) := by rfl

@[simp] theorem canonicalUplinkAux_omegaTilde {d : CellFreeDimensions} (x : NAFDVariables d)
    (m : Fin d.numAPs) (l : Fin d.numULUsers) :
    (canonicalUplinkAux x).omegaTilde m l = Real.sqrt (x.b m * x.varsigma l) * x.alpha m l := by
  rfl

@[simp] theorem canonicalUplinkAux_omegaHat {d : CellFreeDimensions} (x : NAFDVariables d)
    (m : Fin d.numAPs) (l q : Fin d.numULUsers) :
    (canonicalUplinkAux x).omegaHat m l q = Real.sqrt (x.b m * x.varsigma q) * x.alpha m l := by
  rfl

@[simp] theorem canonicalUplinkAux_alphaTilde {d : CellFreeDimensions} (x : NAFDVariables d)
    (m : Fin d.numAPs) (l : Fin d.numULUsers) :
    (canonicalUplinkAux x).alphaTilde m l = (x.alpha m l) ^ 2 := by rfl

@[simp] theorem canonicalUplinkAux_alphaHat {d : CellFreeDimensions} (x : NAFDVariables d)
    (m : Fin d.numAPs) (l : Fin d.numULUsers) :
    (canonicalUplinkAux x).alphaHat m l = x.b m * (x.alpha m l) ^ 2 := by rfl

@[simp] theorem canonicalUplinkAux_etaBar {d : CellFreeDimensions} (x : NAFDVariables d)
    (i : Fin d.numAPs) (k : Fin d.numDLUsers) :
    (canonicalUplinkAux x).etaBar i k = (x.theta i k) ^ 2 := by rfl

@[simp] theorem canonicalUplinkAux_etaHat {d : CellFreeDimensions} (x : NAFDVariables d)
    (m i : Fin d.numAPs) (l : Fin d.numULUsers) (k : Fin d.numDLUsers) :
    (canonicalUplinkAux x).etaHat m i l k = x.b m * (x.alpha m l) ^ 2 * (x.theta i k) ^ 2 := by
  rfl

/-- Augmented point for the penalized/SCA spectral efficiency formulation. -/
@[ext]
structure SEPenaltyPoint (d : CellFreeDimensions) where
  /-- Primary NAFD variables. -/
  x : NAFDVariables d
  /-- UL SE epigraph variables `q_{\ul,\ell}`. -/
  qUL : Fin d.numULUsers → ℝ
  /-- DL SE epigraph variables `q_{\dl,k}`. -/
  qDL : Fin d.numDLUsers → ℝ
  /-- Auxiliary uplink reformulation variables. -/
  aux : UplinkAuxVariables d

/-- Augmented point for the penalized/SCA energy efficiency formulation. -/
@[ext]
structure EEPenaltyPoint (d : CellFreeDimensions) where
  /-- Underlying SE penalty point. -/
  se : SEPenaltyPoint d
  /-- Epigraph ratio variable `t`. -/
  t : ℝ
  /-- Total power epigraph variable `\hat{p}`. -/
  pHat : ℝ

/-- Nonnegative QoS slack extension `(z_{\ul}, z_{\dl})` for Remarks 1 and 2. -/
@[ext]
structure QoSSlackExtension (d : CellFreeDimensions) where
  /-- UL QoS slack variables `z_{\ul,\ell} \ge 0`. -/
  zUL : Fin d.numULUsers → ℝ
  /-- DL QoS slack variables `z_{\dl,k} \ge 0`. -/
  zDL : Fin d.numDLUsers → ℝ

section ChannelVariances
variable {d : CellFreeDimensions} (c : ChannelStatistics d)

/-- MMSE downlink channel estimate variance `\gamma_{mk}^{\dl}`. -/
def gammaDL (m : Fin d.numAPs) (k : Fin d.numDLUsers) : ℝ :=
  (d.pilotLen : ℝ) * c.pilotPower * (c.betaDL m k) ^ 2 /
    ((d.pilotLen : ℝ) * c.pilotPower * c.betaDL m k + 1)

theorem gammaDL_def (m : Fin d.numAPs) (k : Fin d.numDLUsers) :
    gammaDL c m k = (d.pilotLen : ℝ) * c.pilotPower * (c.betaDL m k) ^ 2 /
      ((d.pilotLen : ℝ) * c.pilotPower * c.betaDL m k + 1) := by rfl

/-- MMSE uplink channel estimate variance `\gamma_{m\ell}^{\ul}`. -/
def gammaUL (m : Fin d.numAPs) (l : Fin d.numULUsers) : ℝ :=
  (d.pilotLen : ℝ) * c.pilotPower * (c.betaUL m l) ^ 2 /
    ((d.pilotLen : ℝ) * c.pilotPower * c.betaUL m l + 1)

theorem gammaUL_def (m : Fin d.numAPs) (l : Fin d.numULUsers) :
    gammaUL c m l = (d.pilotLen : ℝ) * c.pilotPower * (c.betaUL m l) ^ 2 /
      ((d.pilotLen : ℝ) * c.pilotPower * c.betaUL m l + 1) := by rfl

private lemma mmse_var_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    0 ≤ a * b ^ 2 / (a * b + 1) := by positivity

private lemma mmse_var_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    a * b ^ 2 / (a * b + 1) ≤ b := by
  have hden : 0 < a * b + 1 := by positivity
  rw [div_le_iff₀ hden]; nlinarith

private lemma mmse_var_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < a * b ^ 2 / (a * b + 1) := by positivity

/-- Nonnegativity of MMSE downlink channel variance `\gamma_{mk}^{\dl}`. -/
theorem gammaDL_nonneg (m : Fin d.numAPs) (k : Fin d.numDLUsers) : 0 ≤ gammaDL c m k :=
  mmse_var_nonneg (mul_pos (Nat.cast_pos.mpr d.pilotLen_pos) c.pilotPower_pos)
    (c.betaDL_nonneg m k)

/-- Upper bound `\gamma_{mk}^{\dl} \le \beta_{mk}^{\dl}`. -/
theorem gammaDL_le_betaDL (m : Fin d.numAPs) (k : Fin d.numDLUsers) :
    gammaDL c m k ≤ c.betaDL m k :=
  mmse_var_le (mul_pos (Nat.cast_pos.mpr d.pilotLen_pos) c.pilotPower_pos)
    (c.betaDL_nonneg m k)

/-- Nonnegativity of MMSE uplink channel variance `\gamma_{m\ell}^{\ul}`. -/
theorem gammaUL_nonneg (m : Fin d.numAPs) (l : Fin d.numULUsers) : 0 ≤ gammaUL c m l :=
  mmse_var_nonneg (mul_pos (Nat.cast_pos.mpr d.pilotLen_pos) c.pilotPower_pos)
    (c.betaUL_nonneg m l)

/-- Upper bound `\gamma_{m\ell}^{\ul} \le \beta_{m\ell}^{\ul}`. -/
theorem gammaUL_le_betaUL (m : Fin d.numAPs) (l : Fin d.numULUsers) :
    gammaUL c m l ≤ c.betaUL m l :=
  mmse_var_le (mul_pos (Nat.cast_pos.mpr d.pilotLen_pos) c.pilotPower_pos)
    (c.betaUL_nonneg m l)

/-- Strict positivity of `\gamma_{mk}^{\dl}` when `\beta_{mk}^{\dl} > 0`. -/
theorem gammaDL_pos_of_pos (m : Fin d.numAPs) (k : Fin d.numDLUsers) (h : 0 < c.betaDL m k) :
    0 < gammaDL c m k :=
  mmse_var_pos (mul_pos (Nat.cast_pos.mpr d.pilotLen_pos) c.pilotPower_pos) h

/-- Strict positivity of `\gamma_{m\ell}^{\ul}` when `\beta_{m\ell}^{\ul} > 0`. -/
theorem gammaUL_pos_of_pos (m : Fin d.numAPs) (l : Fin d.numULUsers) (h : 0 < c.betaUL m l) :
    0 < gammaUL c m l :=
  mmse_var_pos (mul_pos (Nat.cast_pos.mpr d.pilotLen_pos) c.pilotPower_pos) h

end ChannelVariances

/-- Total fixed UE circuit power `P_{\mathtt{U,fixed}}`. -/
def fixedUEPower {d : CellFreeDimensions} (p : CircuitPowerRates d) : ℝ :=
  (∑ l, p.ueCircuitUL l) + (∑ k, p.ueCircuitDL k)

theorem fixedUEPower_def {d : CellFreeDimensions} (p : CircuitPowerRates d) :
    fixedUEPower p = (∑ l, p.ueCircuitUL l) + (∑ k, p.ueCircuitDL k) := by rfl

/-- Nonnegativity of `fixedUEPower p`. -/
theorem fixedUEPower_nonneg {d : CellFreeDimensions} (p : CircuitPowerRates d) :
    0 ≤ fixedUEPower p :=
  add_nonneg (Finset.sum_nonneg fun l _ ↦ p.ueCircuitUL_nonneg l)
    (Finset.sum_nonneg fun k _ ↦ p.ueCircuitDL_nonneg k)

/-! ### 2. NAFD Signal, SINR, Spectral Efficiency, Power, and Energy Efficiency -/

section NAFDSignal
variable {d : CellFreeDimensions} (c : ChannelStatistics d) (x : NAFDVariables d)

/-- Desired DL signal amplitude `\Xi_k(\theta)` for DL UE `k`. -/
def dlSignalStrength (k : Fin d.numDLUsers) : ℝ :=
  (d.numAntennas : ℝ) * Real.sqrt c.dlMaxPower * ∑ m, x.theta m k * gammaDL c m k

theorem dlSignalStrength_def (k : Fin d.numDLUsers) :
    dlSignalStrength c x k =
      (d.numAntennas : ℝ) * Real.sqrt c.dlMaxPower * ∑ m, x.theta m k * gammaDL c m k := by rfl

/-- Effective DL interference-plus-noise variance `\Omega_k(\theta, \varsigma)` for DL UE `k`. -/
def dlInterferencePlusNoise (k : Fin d.numDLUsers) : ℝ :=
  c.dlMaxPower * (d.numAntennas : ℝ) *
    (∑ k', ∑ m, (x.theta m k') ^ 2 * c.betaDL m k * gammaDL c m k') +
    c.ulMaxPower * (∑ l, x.varsigma l * c.betaDU k l) + 1

theorem dlInterferencePlusNoise_def (k : Fin d.numDLUsers) :
    dlInterferencePlusNoise c x k = c.dlMaxPower * (d.numAntennas : ℝ) *
      (∑ k', ∑ m, (x.theta m k') ^ 2 * c.betaDL m k * gammaDL c m k') +
      c.ulMaxPower * (∑ l, x.varsigma l * c.betaDU k l) + 1 := by rfl

/-- Positivity of `dlInterferencePlusNoise c x k` when `0 \le \varsigma_\ell`. -/
theorem dlInterferencePlusNoise_pos (hvar : ∀ l, 0 ≤ x.varsigma l) (k : Fin d.numDLUsers) :
    0 < dlInterferencePlusNoise c x k := by
  rw [dlInterferencePlusNoise_def]
  have h1 : 0 ≤ c.dlMaxPower * (d.numAntennas : ℝ) *
      ∑ k', ∑ m, (x.theta m k') ^ 2 * c.betaDL m k * gammaDL c m k' :=
    mul_nonneg (mul_nonneg c.dlMaxPower_pos.le (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun k' _ ↦ Finset.sum_nonneg fun m _ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (c.betaDL_nonneg m k)) (gammaDL_nonneg c m k'))
  have h2 : 0 ≤ c.ulMaxPower * ∑ l, x.varsigma l * c.betaDU k l :=
    mul_nonneg c.ulMaxPower_pos.le
      (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hvar l) (c.betaDU_nonneg k l))
  linarith

/-- Downlink SINR `\Xi_k^2 / \Omega_k` for DL UE `k`. -/
def dlSINR (k : Fin d.numDLUsers) : ℝ :=
  (dlSignalStrength c x k) ^ 2 / dlInterferencePlusNoise c x k

theorem dlSINR_def (k : Fin d.numDLUsers) :
    dlSINR c x k = (dlSignalStrength c x k) ^ 2 / dlInterferencePlusNoise c x k := by rfl

/-- Uplink desired signal numerator in `\text{SINR}_{\ul,\ell}^{\vFD}`. -/
def ulSignalNum (l : Fin d.numULUsers) : ℝ :=
  (d.numAntennas : ℝ) * c.ulMaxPower *
    (∑ m, Real.sqrt (x.b m * x.varsigma l) * x.alpha m l * gammaUL c m l) ^ 2

theorem ulSignalNum_def (l : Fin d.numULUsers) :
    ulSignalNum c x l = (d.numAntennas : ℝ) * c.ulMaxPower *
      (∑ m, Real.sqrt (x.b m * x.varsigma l) * x.alpha m l * gammaUL c m l) ^ 2 := by rfl

/-- Uplink interference-plus-noise denominator in `\text{SINR}_{\ul,\ell}^{\vFD}`. -/
def ulInterferencePlusNoise (l : Fin d.numULUsers) : ℝ :=
  c.ulMaxPower *
    (∑ m, ∑ q, x.b m * x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l) +
    c.dlMaxPower * (d.numAntennas : ℝ) * (∑ m, ∑ i, ∑ k,
      x.b m * (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 *
        gammaUL c m l * c.betaAP m i * gammaDL c i k) +
    ∑ m, x.b m * (x.alpha m l) ^ 2 * gammaUL c m l

theorem ulInterferencePlusNoise_def (l : Fin d.numULUsers) :
    ulInterferencePlusNoise c x l = c.ulMaxPower *
      (∑ m, ∑ q, x.b m * x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l) +
      c.dlMaxPower * (d.numAntennas : ℝ) * (∑ m, ∑ i, ∑ k,
        x.b m * (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 *
          gammaUL c m l * c.betaAP m i * gammaDL c i k) +
      ∑ m, x.b m * (x.alpha m l) ^ 2 * gammaUL c m l := by rfl

/-- Uplink SINR `\text{SINR}_{\ul,\ell}^{\vFD}` for UL UE `\ell`. -/
def ulSINR (l : Fin d.numULUsers) : ℝ :=
  ulSignalNum c x l / ulInterferencePlusNoise c x l

theorem ulSINR_def (l : Fin d.numULUsers) :
    ulSINR c x l = ulSignalNum c x l / ulInterferencePlusNoise c x l := by rfl

end NAFDSignal

/-- Achievable downlink spectral efficiency `\mathcal{S}_{\dl,k}^{\vFD}`. -/
def dlSE (d : CellFreeDimensions) (c : ChannelStatistics d)
    (x : NAFDVariables d) (k : Fin d.numDLUsers) : ℝ :=
  prelogFactor d * Real.logb 2 (1 + dlSINR c x k)

theorem dlSE_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (x : NAFDVariables d) (k : Fin d.numDLUsers) :
    dlSE d c x k = prelogFactor d * Real.logb 2 (1 + dlSINR c x k) := by rfl

/-- Achievable uplink spectral efficiency `\mathcal{S}_{\ul,\ell}^{\vFD}`. -/
def ulSE (d : CellFreeDimensions) (c : ChannelStatistics d)
    (x : NAFDVariables d) (l : Fin d.numULUsers) : ℝ :=
  prelogFactor d * Real.logb 2 (1 + ulSINR c x l)

theorem ulSE_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (x : NAFDVariables d) (l : Fin d.numULUsers) :
    ulSE d c x l = prelogFactor d * Real.logb 2 (1 + ulSINR c x l) := by rfl

/-- Network sum spectral efficiency `\mathcal{S}^{\vFD}(\mathbf{x})`. -/
def sumSE (d : CellFreeDimensions) (c : ChannelStatistics d) (x : NAFDVariables d) : ℝ :=
  (∑ l, ulSE d c x l) + (∑ k, dlSE d c x k)

theorem sumSE_def (d : CellFreeDimensions) (c : ChannelStatistics d) (x : NAFDVariables d) :
    sumSE d c x = (∑ l, ulSE d c x l) + (∑ k, dlSE d c x k) := by rfl

/-- Transmit power consumption `P_\ell` at UL UE `\ell`. -/
def ulTransmitPower (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) (l : Fin d.numULUsers) : ℝ :=
  (1 / p.paEffUE) * c.ulMaxPower * d.noiseVar * x.varsigma l

theorem ulTransmitPower_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) (l : Fin d.numULUsers) :
    ulTransmitPower d c p x l = (1 / p.paEffUE) * c.ulMaxPower * d.noiseVar * x.varsigma l := by
  rfl

/-- Piecewise AP power consumption `P_m^{\vFD}` conditioned on `a_m = 1`. -/
def apPowerPiecewise (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) (m : Fin d.numAPs) : ℝ :=
  if x.a m = 1 then
    (1 / p.paEffAP m) * c.dlMaxPower * d.noiseVar *
      ((d.numAntennas : ℝ) * ∑ k, gammaDL c m k * (x.theta m k) ^ 2) +
      (d.numAntennas : ℝ) * p.circuitDL m
  else (d.numAntennas : ℝ) * p.circuitUL m

theorem apPowerPiecewise_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) (m : Fin d.numAPs) :
    apPowerPiecewise d c p x m = if x.a m = 1 then
      (1 / p.paEffAP m) * c.dlMaxPower * d.noiseVar *
        ((d.numAntennas : ℝ) * ∑ k, gammaDL c m k * (x.theta m k) ^ 2) +
        (d.numAntennas : ℝ) * p.circuitDL m
    else (d.numAntennas : ℝ) * p.circuitUL m := by rfl

@[simp]
theorem apPowerPiecewise_of_eq_one (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) (m : Fin d.numAPs) (h : x.a m = 1) :
    apPowerPiecewise d c p x m =
      (1 / p.paEffAP m) * c.dlMaxPower * d.noiseVar *
        ((d.numAntennas : ℝ) * ∑ k, gammaDL c m k * (x.theta m k) ^ 2) +
        (d.numAntennas : ℝ) * p.circuitDL m := by
  rw [apPowerPiecewise_def]; split_ifs; rfl

@[simp]
theorem apPowerPiecewise_of_ne_one (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) (m : Fin d.numAPs) (h : x.a m ≠ 1) :
    apPowerPiecewise d c p x m = (d.numAntennas : ℝ) * p.circuitUL m := by
  rw [apPowerPiecewise_def]; split_ifs with h1
  · exact absurd h1 h
  · rfl

/-- Polynomial reformulation of AP power consumption `P_m^{\vFD}`. -/
def apPowerPoly (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) (m : Fin d.numAPs) : ℝ :=
  (1 / p.paEffAP m) * c.dlMaxPower * d.noiseVar *
    ((d.numAntennas : ℝ) * ∑ k, gammaDL c m k * (x.theta m k) ^ 2) +
    x.a m * (d.numAntennas : ℝ) * p.circuitDL m + x.b m * (d.numAntennas : ℝ) * p.circuitUL m

theorem apPowerPoly_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) (m : Fin d.numAPs) :
    apPowerPoly d c p x m = (1 / p.paEffAP m) * c.dlMaxPower * d.noiseVar *
      ((d.numAntennas : ℝ) * ∑ k, gammaDL c m k * (x.theta m k) ^ 2) +
      x.a m * (d.numAntennas : ℝ) * p.circuitDL m +
      x.b m * (d.numAntennas : ℝ) * p.circuitUL m := by rfl

/-- Printed backhaul rate `R_m^{\vFD}(\mathbf{x})` with `a_m` on UL and `b_m` on DL. -/
def backhaulRateSx (d : CellFreeDimensions) (c : ChannelStatistics d)
    (x : NAFDVariables d) (m : Fin d.numAPs) : ℝ :=
  d.bandwidth * (x.a m * (∑ l, ulSE d c x l) + x.b m * (∑ k, dlSE d c x k))

theorem backhaulRateSx_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (x : NAFDVariables d) (m : Fin d.numAPs) :
    backhaulRateSx d c x m =
      d.bandwidth * (x.a m * (∑ l, ulSE d c x l) + x.b m * (∑ k, dlSE d c x k)) := by rfl

/-- Repaired backhaul rate assigning UL traffic to UL APs (`b_m`) and DL to DL APs (`a_m`). -/
def backhaulRateRepaired (d : CellFreeDimensions) (c : ChannelStatistics d)
    (x : NAFDVariables d) (m : Fin d.numAPs) : ℝ :=
  d.bandwidth * (x.b m * (∑ l, ulSE d c x l) + x.a m * (∑ k, dlSE d c x k))

theorem backhaulRateRepaired_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (x : NAFDVariables d) (m : Fin d.numAPs) :
    backhaulRateRepaired d c x m =
      d.bandwidth * (x.b m * (∑ l, ulSE d c x l) + x.a m * (∑ k, dlSE d c x k)) := by rfl

/-- Total rate-dependent backhaul power consumption `P_{bh}^{\vFD}`. -/
def backhaulPower (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) : ℝ :=
  d.bandwidth * ∑ m, (x.b m * (∑ l, ulSE d c x l) + x.a m * (∑ k, dlSE d c x k)) *
    p.backhaulTraffic m

theorem backhaulPower_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) :
    backhaulPower d c p x = d.bandwidth * ∑ m,
      (x.b m * (∑ l, ulSE d c x l) + x.a m * (∑ k, dlSE d c x k)) * p.backhaulTraffic m := by rfl

/-- Rate-dependent backhaul power obtained by substituting `backhaulRateSx`. -/
def backhaulPowerFromSx (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) : ℝ :=
  ∑ m, backhaulRateSx d c x m * p.backhaulTraffic m

theorem backhaulPowerFromSx_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) :
    backhaulPowerFromSx d c p x = ∑ m, backhaulRateSx d c x m * p.backhaulTraffic m := by rfl

/-- Effective circuit and transmit power `\widetilde{P}(\mathbf{x})` excluding backhaul load. -/
def effectiveCircuitAndTxPower (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) : ℝ :=
  (∑ m, ((d.numAntennas : ℝ) * c.dlMaxPower * d.noiseVar / p.paEffAP m) *
      (∑ k, gammaDL c m k * (x.theta m k) ^ 2)) +
    (∑ l, (c.ulMaxPower * d.noiseVar / p.paEffUE) * x.varsigma l) + fixedUEPower p +
    (∑ m, x.a m * ((d.numAntennas : ℝ) * p.circuitDL m + p.backhaulFixedDL m)) +
    (∑ m, x.b m * ((d.numAntennas : ℝ) * p.circuitUL m + p.backhaulFixedUL m))

theorem effectiveCircuitAndTxPower_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) :
    effectiveCircuitAndTxPower d c p x =
      (∑ m, ((d.numAntennas : ℝ) * c.dlMaxPower * d.noiseVar / p.paEffAP m) *
          (∑ k, gammaDL c m k * (x.theta m k) ^ 2)) +
        (∑ l, (c.ulMaxPower * d.noiseVar / p.paEffUE) * x.varsigma l) + fixedUEPower p +
        (∑ m, x.a m * ((d.numAntennas : ℝ) * p.circuitDL m + p.backhaulFixedDL m)) +
        (∑ m, x.b m * ((d.numAntennas : ℝ) * p.circuitUL m + p.backhaulFixedUL m)) := by rfl

/-- Total NAFD network power consumption `P_{\mathtt{total}}^{\vFD}(\mathbf{x})`. -/
def totalPower (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) : ℝ :=
  effectiveCircuitAndTxPower d c p x + backhaulPower d c p x

theorem totalPower_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) :
    totalPower d c p x = effectiveCircuitAndTxPower d c p x + backhaulPower d c p x := by rfl

/-- Full-backhaul rate-dependent power upper bound `P_{bh,full}^{\vFD}`. -/
def backhaulPowerFull (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) : ℝ :=
  d.bandwidth * ∑ m, sumSE d c x * p.backhaulTraffic m

theorem backhaulPowerFull_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) :
    backhaulPowerFull d c p x = d.bandwidth * ∑ m, sumSE d c x * p.backhaulTraffic m := by rfl

/-- Full-backhaul total power consumption upper bound
`P_{\mathtt{total},fbh}^{\vFD}(\mathbf{x})`. -/
def totalPowerFullBH (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) : ℝ :=
  effectiveCircuitAndTxPower d c p x + backhaulPowerFull d c p x

theorem totalPowerFullBH_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) :
    totalPowerFullBH d c p x =
      effectiveCircuitAndTxPower d c p x + backhaulPowerFull d c p x := by rfl

/-- NAFD network energy efficiency `\mathtt{EE}^{\vFD}(\mathbf{x})` (in bit/Joule). -/
def energyEfficiency (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) : ℝ :=
  (d.bandwidth * sumSE d c x) / (prelogFactor d * totalPower d c p x)

theorem energyEfficiency_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) :
    energyEfficiency d c p x =
      (d.bandwidth * sumSE d c x) / (prelogFactor d * totalPower d c p x) := by rfl

/-- Full-backhaul energy efficiency lower bound `\mathtt{EE}_{fullbh}^{\vFD}(\mathbf{x})`. -/
def energyEfficiencyFullBH (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) : ℝ :=
  (d.bandwidth * sumSE d c x) / (prelogFactor d * totalPowerFullBH d c p x)

theorem energyEfficiencyFullBH_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) :
    energyEfficiencyFullBH d c p x =
      (d.bandwidth * sumSE d c x) / (prelogFactor d * totalPowerFullBH d c p x) := by rfl

/-- Printed Appendix A formula for `\mathbb{E}\{|\mathbb{DI}_{kk'}|^2\}` with index `k`
instead of `k'`. -/
def appendixDIExpectationPrinted (d : CellFreeDimensions) (c : ChannelStatistics d)
    (x : NAFDVariables d) (k _k' : Fin d.numDLUsers) : ℝ :=
  c.dlMaxPower * (d.numAntennas : ℝ) * ∑ m, (x.theta m k) ^ 2 * gammaDL c m k * c.betaDL m k

theorem appendixDIExpectationPrinted_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (x : NAFDVariables d) (k k' : Fin d.numDLUsers) :
    appendixDIExpectationPrinted d c x k k' =
      c.dlMaxPower * (d.numAntennas : ℝ) *
        ∑ m, (x.theta m k) ^ 2 * gammaDL c m k * c.betaDL m k := by rfl

/-- Repaired Appendix A formula for `\mathbb{E}\{|\mathbb{DI}_{kk'}|^2\}`. -/
def appendixDIExpectationRepaired (d : CellFreeDimensions) (c : ChannelStatistics d)
    (x : NAFDVariables d) (k k' : Fin d.numDLUsers) : ℝ :=
  c.dlMaxPower * (d.numAntennas : ℝ) * ∑ m, (x.theta m k') ^ 2 * c.betaDL m k * gammaDL c m k'

theorem appendixDIExpectationRepaired_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (x : NAFDVariables d) (k k' : Fin d.numDLUsers) :
    appendixDIExpectationRepaired d c x k k' =
      c.dlMaxPower * (d.numAntennas : ℝ) *
        ∑ m, (x.theta m k') ^ 2 * c.betaDL m k * gammaDL c m k' := by rfl

end

end Papers.arxiv_2304_07161
