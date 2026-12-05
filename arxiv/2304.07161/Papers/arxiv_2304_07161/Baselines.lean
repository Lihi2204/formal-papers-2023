module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammadali Mohammadi, Tung T. Vu, Hien Quoc Ngo, and Michail Matthaiou, "Network-Assisted
Full-Duplex Cell-Free Massive MIMO: Spectral and Energy Efficiencies", arXiv:2304.07161 (v1),
https://arxiv.org/abs/2304.07161. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Probability.Distributions.ComplexGaussian
public import Papers.arxiv_2304_07161.Feasibility

import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Baseline Schemes, Greedy Mode Assignment, and Analytical Baseline Comparisons

Formalizes the Section V baselines (`R-NAFD`, `G-NAFD`, `HD`, `FD`), Algorithm 3 greedy AP mode
assignment, `NAFD`-to-`HD` reductions, residual self-interference monotonicity, and stochastic and
analytical comparisons for printed baseline power and uplink SINR formulas (`arXiv:2304.07161v1`).

## Main declarations

- **Baselines (`G-NAFD`, `HD`, `FD`)**: `greedyFixedVariables`, `dlSINRHD`, `ulSINRHD`, `dlSEHD`,
  `ulSEHD`, `sumSEHD`, `circuitAndTxPowerHD`, `totalPowerHD`, `totalPowerHDPrinted`,
  `energyEfficiencyHD`, `IsFeasibleBaseHD`, `IsFeasibleSEHD`, `IsFeasibleEEHD`, `dlSignalFD`,
  `dlInterferenceFD`, `ulSINRFD`, `ulSINRFDPrinted`, `dlSEFD`, `ulSEFD`, `sumSEFD`,
  `circuitAndTxPowerFD`, `totalPowerFD`, `totalPowerFDPrinted`, `energyEfficiencyFD`,
  `IsFeasibleBaseFD`, `IsFeasibleSEFD`, `IsFeasibleEEFD`.
- **Random & greedy AP mode assignment (`R-NAFD`, `G-NAFD`, Algorithm 3)**:
  `IsFeasibleFixedModeSE`, `IsFeasibleFixedModeEEFullBH`, `r_nafd_se_le_nafd`,
  `r_nafd_eeFullBH_le_nafd`, `modeIndicator`, `greedySumSE`, `greedyModeStep`, `greedyModeIter`,
  `greedyModeAssignment`, `greedyModeIter_disjoint_and_card`, `greedyModeAssignment_partition`,
  `greedyModeAssignment_binary_and_sum_one`, `greedyModeIter_succ_greedy_max`,
  `greedyFixedVariables_dlPower_eq`, `greedyFixedVariables_isFeasibleBase`,
  `greedyModeAssignment_isBinary_and_feasibleBase`.
- **Reductions, CLI/SI moments, printed vs. repaired identities & SI monotonicity**:
  `hd_dl_reduction`, `hd_ul_and_sumSE_reduction`, `totalPowerHD_sub_printed`,
  `totalPowerFD_sub_printed`, `fd_cli_bilinear_normSq_expectation`,
  `exists_fd_cli_gaussian_ensemble`, `ulSINRFDPrinted_eq_ulSINRFD`, `residualSI_antitone`,
  `residualSI_strictAnti`.

## Source correspondence & formalization notes

Section V of `arXiv:2304.07161v1`: `\label{sec:bench}`, `\eqref{P:SE:RvFD}`,
`\eqref{P:EE:RvFD}`, `\eqref{SEHDdlk}`–`\eqref{eq:Ptotal:FD}`, `\label{fig:SEvsSI}`. Models both
printed and repaired `\eqref{eq:Ptotal:HD}`, `\eqref{eq:Ptotal:FD}`, `\eqref{eq:SINRulFD}`
(`Benchmark.lean`, `Papers/arxiv_2304_07161/README.md`).
-/

public section

namespace Papers.arxiv_2304_07161

open MeasureTheory ProbabilityTheory TauCeti.Probability

noncomputable section

/-! ### 1. Baseline Rate, Power, and Feasibility Definitions (`G-NAFD`, `HD`, `FD`) -/

/-- Fixed power control and LSFD weights used in the greedy NAFD baseline (`G-NAFD`). -/
def greedyFixedVariables (d : CellFreeDimensions) (c : ChannelStatistics d)
    (a b : Fin d.numAPs → ℝ) : NAFDVariables d :=
  ⟨a, b, fun m k ↦ a m / Real.sqrt ((d.numAntennas : ℝ) * (d.numDLUsers : ℝ) * gammaDL c m k),
    fun _ ↦ 1, fun _ _ ↦ 1⟩
theorem greedyFixedVariables_def (d : CellFreeDimensions) (c : ChannelStatistics d)
    (a b : Fin d.numAPs → ℝ) : greedyFixedVariables d c a b =
      ⟨a, b, fun m k ↦ a m / Real.sqrt ((d.numAntennas : ℝ) * (d.numDLUsers : ℝ) * gammaDL c m k),
        fun _ ↦ 1, fun _ _ ↦ 1⟩ := by rfl
@[simp] theorem greedyFixedVariables_a (d : CellFreeDimensions) (c : ChannelStatistics d)
    (a b : Fin d.numAPs → ℝ) : (greedyFixedVariables d c a b).a = a := by rfl
@[simp] theorem greedyFixedVariables_b (d : CellFreeDimensions) (c : ChannelStatistics d)
    (a b : Fin d.numAPs → ℝ) : (greedyFixedVariables d c a b).b = b := by rfl
@[simp] theorem greedyFixedVariables_theta (d : CellFreeDimensions) (c : ChannelStatistics d)
    (a b : Fin d.numAPs → ℝ) (m) (k) : (greedyFixedVariables d c a b).theta m k =
      a m / Real.sqrt ((d.numAntennas : ℝ) * (d.numDLUsers : ℝ) * gammaDL c m k) := by rfl
@[simp] theorem greedyFixedVariables_varsigma (d : CellFreeDimensions) (c : ChannelStatistics d)
    (a b : Fin d.numAPs → ℝ) (l) : (greedyFixedVariables d c a b).varsigma l = 1 := by rfl
@[simp] theorem greedyFixedVariables_alpha (d : CellFreeDimensions) (c : ChannelStatistics d)
    (a b : Fin d.numAPs → ℝ) (m) (l) : (greedyFixedVariables d c a b).alpha m l = 1 := by rfl

section HDSignal
variable {d : CellFreeDimensions} (c : ChannelStatistics d) (x : NAFDVariables d)

/-- Downlink SINR `\mathrm{SINR}_{\dl,k}^{\HD}` in the conventional HD baseline. -/
def dlSINRHD (k : Fin d.numDLUsers) : ℝ :=
  ((d.numAntennas : ℝ) ^ 2 * c.dlMaxPower * (∑ m, x.theta m k * gammaDL c m k) ^ 2) /
    (c.dlMaxPower * (d.numAntennas : ℝ) *
      (∑ k', ∑ m, (x.theta m k') ^ 2 * c.betaDL m k * gammaDL c m k') + 1)
theorem dlSINRHD_def (k : Fin d.numDLUsers) : dlSINRHD c x k =
    ((d.numAntennas : ℝ) ^ 2 * c.dlMaxPower * (∑ m, x.theta m k * gammaDL c m k) ^ 2) /
      (c.dlMaxPower * (d.numAntennas : ℝ) *
        (∑ k', ∑ m, (x.theta m k') ^ 2 * c.betaDL m k * gammaDL c m k') + 1) := by rfl

/-- Uplink SINR `\mathrm{SINR}_{\ul,\ell}^{\HD}` in the conventional HD baseline (`b_m = 1`). -/
def ulSINRHD (l : Fin d.numULUsers) : ℝ :=
  ((d.numAntennas : ℝ) * c.ulMaxPower *
    (∑ m, Real.sqrt (x.varsigma l) * x.alpha m l * gammaUL c m l) ^ 2) /
    (c.ulMaxPower * (∑ m, ∑ q, x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l) +
      ∑ m, (x.alpha m l) ^ 2 * gammaUL c m l)
theorem ulSINRHD_def (l : Fin d.numULUsers) : ulSINRHD c x l =
    ((d.numAntennas : ℝ) * c.ulMaxPower *
      (∑ m, Real.sqrt (x.varsigma l) * x.alpha m l * gammaUL c m l) ^ 2) /
    (c.ulMaxPower * (∑ m, ∑ q, x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l) +
      ∑ m, (x.alpha m l) ^ 2 * gammaUL c m l) := by rfl

/-- Base power and LSFD weight feasibility for the conventional HD baseline (`N` antennas). -/
def IsFeasibleBaseHD : Prop :=
  (∀ m k, 0 ≤ x.theta m k) ∧
  (∀ m, (∑ k, gammaDL c m k * (x.theta m k) ^ 2) ≤ 1 / (d.numAntennas : ℝ)) ∧
  (∀ l, 0 ≤ x.varsigma l ∧ x.varsigma l ≤ 1) ∧ (∀ m l, |x.alpha m l| ^ 2 ≤ 1)
@[simp] theorem isFeasibleBaseHD_iff : IsFeasibleBaseHD c x ↔ (∀ m k, 0 ≤ x.theta m k) ∧
    (∀ m, (∑ k, gammaDL c m k * (x.theta m k) ^ 2) ≤ 1 / (d.numAntennas : ℝ)) ∧
    (∀ l, 0 ≤ x.varsigma l ∧ x.varsigma l ≤ 1) ∧ (∀ m l, |x.alpha m l| ^ 2 ≤ 1) := by rfl

end HDSignal

section HDBaseline
variable (d : CellFreeDimensions) (c : ChannelStatistics d) (p : CircuitPowerRates d)

/-- Downlink spectral efficiency `\mathcal{S}_{\dl,k}^{\HD}` in the conventional HD baseline. -/
def dlSEHD (x : NAFDVariables d) (k : Fin d.numDLUsers) : ℝ :=
  (1 / 2 : ℝ) * prelogFactor d * Real.logb 2 (1 + dlSINRHD c x k)
theorem dlSEHD_def (x : NAFDVariables d) (k : Fin d.numDLUsers) :
    dlSEHD d c x k = (1 / 2 : ℝ) * prelogFactor d * Real.logb 2 (1 + dlSINRHD c x k) := by rfl

/-- Uplink spectral efficiency `\mathcal{S}_{\ul,\ell}^{\HD}` in the conventional HD baseline. -/
def ulSEHD (x : NAFDVariables d) (l : Fin d.numULUsers) : ℝ :=
  (1 / 2 : ℝ) * prelogFactor d * Real.logb 2 (1 + ulSINRHD c x l)
theorem ulSEHD_def (x : NAFDVariables d) (l : Fin d.numULUsers) :
    ulSEHD d c x l = (1 / 2 : ℝ) * prelogFactor d * Real.logb 2 (1 + ulSINRHD c x l) := by rfl

/-- Sum spectral efficiency `\mathcal{S}^{\HD}(\mathbf{x})` in the conventional HD baseline. -/
def sumSEHD (x : NAFDVariables d) : ℝ := (∑ l, ulSEHD d c x l) + (∑ k, dlSEHD d c x k)
theorem sumSEHD_def (x : NAFDVariables d) :
    sumSEHD d c x = (∑ l, ulSEHD d c x l) + (∑ k, dlSEHD d c x k) := by rfl

/-- Rate-independent transmit, circuit, and fixed-backhaul power in HD (`\eqref{eq:Ptotal:HD}`). -/
def circuitAndTxPowerHD (x : NAFDVariables d) : ℝ :=
  (∑ m, ((d.numAntennas : ℝ) * c.dlMaxPower * d.noiseVar / p.paEffAP m) *
      (∑ k, gammaDL c m k * (x.theta m k) ^ 2)) + fixedUEPower p +
    (∑ l, (c.ulMaxPower * d.noiseVar / p.paEffUE) * x.varsigma l) +
    (∑ m, ((d.numAntennas : ℝ) * p.circuitDL m + p.backhaulFixedDL m)) +
    (∑ m, ((d.numAntennas : ℝ) * p.circuitUL m + p.backhaulFixedUL m))
theorem circuitAndTxPowerHD_def (x : NAFDVariables d) : circuitAndTxPowerHD d c p x =
    (∑ m, ((d.numAntennas : ℝ) * c.dlMaxPower * d.noiseVar / p.paEffAP m) *
        (∑ k, gammaDL c m k * (x.theta m k) ^ 2)) + fixedUEPower p +
      (∑ l, (c.ulMaxPower * d.noiseVar / p.paEffUE) * x.varsigma l) +
      (∑ m, ((d.numAntennas : ℝ) * p.circuitDL m + p.backhaulFixedDL m)) +
      (∑ m, ((d.numAntennas : ℝ) * p.circuitUL m + p.backhaulFixedUL m)) := by rfl

/-- Repaired HD total power `P_{\mathtt{total}}^{\HD}(\mathbf{x})` including bandwidth `B`. -/
def totalPowerHD (x : NAFDVariables d) : ℝ := (1 / 2 : ℝ) *
  (circuitAndTxPowerHD d c p x + d.bandwidth * ∑ m, sumSEHD d c x * p.backhaulTraffic m)
theorem totalPowerHD_def (x : NAFDVariables d) : totalPowerHD d c p x = (1 / 2 : ℝ) *
    (circuitAndTxPowerHD d c p x + d.bandwidth * ∑ m, sumSEHD d c x * p.backhaulTraffic m) := by rfl

/-- Printed HD total power `\eqref{eq:Ptotal:HD}` omitting bandwidth `B` on the backhaul load. -/
def totalPowerHDPrinted (x : NAFDVariables d) : ℝ :=
  (1 / 2 : ℝ) * (circuitAndTxPowerHD d c p x + ∑ m, sumSEHD d c x * p.backhaulTraffic m)
theorem totalPowerHDPrinted_def (x : NAFDVariables d) : totalPowerHDPrinted d c p x =
    (1 / 2 : ℝ) * (circuitAndTxPowerHD d c p x + ∑ m, sumSEHD d c x * p.backhaulTraffic m) := by rfl

/-- Energy efficiency `\mathtt{EE}^{\HD}(\mathbf{x})` in the conventional HD baseline. -/
def energyEfficiencyHD (x : NAFDVariables d) : ℝ :=
  (d.bandwidth * sumSEHD d c x) / (prelogFactor d * totalPowerHD d c p x)
theorem energyEfficiencyHD_def (x : NAFDVariables d) : energyEfficiencyHD d c p x =
    (d.bandwidth * sumSEHD d c x) / (prelogFactor d * totalPowerHD d c p x) := by rfl

/-- Feasibility predicate for SE optimization in the conventional HD baseline. -/
def IsFeasibleSEHD (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (x : NAFDVariables d) : Prop :=
  IsFeasibleBaseHD c x ∧ (∀ l, ulSEHD d c x l ≥ sUL l) ∧ (∀ k, dlSEHD d c x k ≥ sDL k)
@[simp] theorem isFeasibleSEHD_iff (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (x : NAFDVariables d) : IsFeasibleSEHD d c sUL sDL x ↔
      IsFeasibleBaseHD c x ∧ (∀ l, ulSEHD d c x l ≥ sUL l) ∧ (∀ k, dlSEHD d c x k ≥ sDL k) := by rfl

/-- Feasibility predicate for EE optimization in the conventional HD baseline. -/
def IsFeasibleEEHD (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (x : NAFDVariables d) : Prop := IsFeasibleSEHD d c sUL sDL x
@[simp] theorem isFeasibleEEHD_iff (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (x : NAFDVariables d) : IsFeasibleEEHD d c sUL sDL x ↔ IsFeasibleSEHD d c sUL sDL x := by rfl

end HDBaseline

section FDSignal
variable {d : CellFreeDimensions} (c : ChannelStatistics d) (fd : FullDuplexHardware d)
  (x : NAFDVariables d)

/-- Desired DL signal amplitude `\Xi_k^{\FD}(\theta)` in the traditional FD baseline. -/
def dlSignalFD (k : Fin d.numDLUsers) : ℝ :=
  (fd.numTxAntennas : ℝ) * Real.sqrt c.dlMaxPower * ∑ m, x.theta m k * gammaDL c m k
theorem dlSignalFD_def (k : Fin d.numDLUsers) : dlSignalFD c fd x k =
    (fd.numTxAntennas : ℝ) * Real.sqrt c.dlMaxPower * ∑ m, x.theta m k * gammaDL c m k := by rfl

/-- Effective DL interference-plus-noise `\Omega_k^{\FD}(\theta, \varsigma)` in the FD baseline. -/
def dlInterferenceFD (k : Fin d.numDLUsers) : ℝ :=
  c.dlMaxPower * (fd.numTxAntennas : ℝ) *
    (∑ k', ∑ m, (x.theta m k') ^ 2 * c.betaDL m k * gammaDL c m k') +
    c.ulMaxPower * (∑ l, x.varsigma l * c.betaDU k l) + 1
theorem dlInterferenceFD_def (k : Fin d.numDLUsers) : dlInterferenceFD c fd x k =
    c.dlMaxPower * (fd.numTxAntennas : ℝ) *
      (∑ k', ∑ m, (x.theta m k') ^ 2 * c.betaDL m k * gammaDL c m k') +
    c.ulMaxPower * (∑ l, x.varsigma l * c.betaDU k l) + 1 := by rfl

/-- Repaired FD uplink SINR `\mathrm{SINR}_{\ul,\ell}^{\FD}` with factor `N_t` on AP-to-AP CLI and
residual self-interference variance `\sigma_{\SI}^2` on `m = i`. -/
def ulSINRFD (l : Fin d.numULUsers) : ℝ :=
  ((fd.numRxAntennas : ℝ) * c.ulMaxPower *
    (∑ m, Real.sqrt (x.varsigma l) * x.alpha m l * gammaUL c m l) ^ 2) /
    (c.ulMaxPower * (∑ m, ∑ q, x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l) +
      c.dlMaxPower * (fd.numTxAntennas : ℝ) * (∑ m, ∑ i, ∑ k, (x.theta i k) ^ 2 *
        (x.alpha m l) ^ 2 * gammaUL c m l *
        (if m = i then fd.residualSIPower else c.betaAP m i) * gammaDL c i k) +
      ∑ m, (x.alpha m l) ^ 2 * gammaUL c m l)
theorem ulSINRFD_def (l : Fin d.numULUsers) : ulSINRFD c fd x l =
    ((fd.numRxAntennas : ℝ) * c.ulMaxPower *
      (∑ m, Real.sqrt (x.varsigma l) * x.alpha m l * gammaUL c m l) ^ 2) /
    (c.ulMaxPower * (∑ m, ∑ q, x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l) +
      c.dlMaxPower * (fd.numTxAntennas : ℝ) * (∑ m, ∑ i, ∑ k, (x.theta i k) ^ 2 *
        (x.alpha m l) ^ 2 * gammaUL c m l *
        (if m = i then fd.residualSIPower else c.betaAP m i) * gammaDL c i k) +
      ∑ m, (x.alpha m l) ^ 2 * gammaUL c m l) := by rfl

/-- Printed FD uplink SINR `\eqref{eq:SINRulFD}` with `N_r` on CLI and `\beta_{mm} = 0`. -/
def ulSINRFDPrinted (l : Fin d.numULUsers) : ℝ :=
  ((fd.numRxAntennas : ℝ) * c.ulMaxPower *
    (∑ m, Real.sqrt (x.varsigma l) * x.alpha m l * gammaUL c m l) ^ 2) /
    (c.ulMaxPower * (∑ m, ∑ q, x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l) +
      c.dlMaxPower * (fd.numRxAntennas : ℝ) * (∑ m, ∑ i, ∑ k,
        (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 * gammaUL c m l * c.betaAP m i * gammaDL c i k) +
      ∑ m, (x.alpha m l) ^ 2 * gammaUL c m l)
theorem ulSINRFDPrinted_def (l : Fin d.numULUsers) : ulSINRFDPrinted c fd x l =
    ((fd.numRxAntennas : ℝ) * c.ulMaxPower *
      (∑ m, Real.sqrt (x.varsigma l) * x.alpha m l * gammaUL c m l) ^ 2) /
    (c.ulMaxPower * (∑ m, ∑ q, x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l) +
      c.dlMaxPower * (fd.numRxAntennas : ℝ) * (∑ m, ∑ i, ∑ k,
        (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 * gammaUL c m l * c.betaAP m i * gammaDL c i k) +
      ∑ m, (x.alpha m l) ^ 2 * gammaUL c m l) := by rfl

/-- Base power and LSFD weight feasibility for the traditional FD baseline (`N_t` antennas). -/
def IsFeasibleBaseFD : Prop :=
  (∀ m k, 0 ≤ x.theta m k) ∧
  (∀ m, (∑ k, gammaDL c m k * (x.theta m k) ^ 2) ≤ 1 / (fd.numTxAntennas : ℝ)) ∧
  (∀ l, 0 ≤ x.varsigma l ∧ x.varsigma l ≤ 1) ∧ (∀ m l, |x.alpha m l| ^ 2 ≤ 1)
@[simp] theorem isFeasibleBaseFD_iff : IsFeasibleBaseFD c fd x ↔ (∀ m k, 0 ≤ x.theta m k) ∧
    (∀ m, (∑ k, gammaDL c m k * (x.theta m k) ^ 2) ≤ 1 / (fd.numTxAntennas : ℝ)) ∧
    (∀ l, 0 ≤ x.varsigma l ∧ x.varsigma l ≤ 1) ∧ (∀ m l, |x.alpha m l| ^ 2 ≤ 1) := by rfl

end FDSignal

section FDBaseline
variable (d : CellFreeDimensions) (c : ChannelStatistics d) (p : CircuitPowerRates d)
  (fd : FullDuplexHardware d)

/-- Downlink spectral efficiency `\mathcal{S}_{\dl,k}^{\FD}` in the traditional FD baseline. -/
def dlSEFD (x : NAFDVariables d) (k : Fin d.numDLUsers) : ℝ :=
  prelogFactor d * Real.logb 2 (1 + (dlSignalFD c fd x k) ^ 2 / dlInterferenceFD c fd x k)
theorem dlSEFD_def (x : NAFDVariables d) (k : Fin d.numDLUsers) : dlSEFD d c fd x k =
    prelogFactor d * Real.logb 2 (1 + (dlSignalFD c fd x k) ^ 2 / dlInterferenceFD c fd x k) := by
  rfl

/-- Uplink spectral efficiency `\mathcal{S}_{\ul,\ell}^{\FD}` in the traditional FD baseline. -/
def ulSEFD (x : NAFDVariables d) (l : Fin d.numULUsers) : ℝ :=
  prelogFactor d * Real.logb 2 (1 + ulSINRFD c fd x l)
theorem ulSEFD_def (x : NAFDVariables d) (l : Fin d.numULUsers) :
    ulSEFD d c fd x l = prelogFactor d * Real.logb 2 (1 + ulSINRFD c fd x l) := by rfl

/-- Sum spectral efficiency `\mathcal{S}^{\FD}(\mathbf{x})` in the traditional FD baseline. -/
def sumSEFD (x : NAFDVariables d) : ℝ := (∑ l, ulSEFD d c fd x l) + (∑ k, dlSEFD d c fd x k)
theorem sumSEFD_def (x : NAFDVariables d) :
    sumSEFD d c fd x = (∑ l, ulSEFD d c fd x l) + (∑ k, dlSEFD d c fd x k) := by rfl

/-- Rate-independent transmit, circuit, backhaul, and SIS power in FD (`\eqref{eq:Ptotal:FD}`). -/
def circuitAndTxPowerFD (x : NAFDVariables d) : ℝ :=
  (∑ m, ((fd.numTxAntennas : ℝ) * c.dlMaxPower * d.noiseVar / p.paEffAP m) *
      (∑ k, gammaDL c m k * (x.theta m k) ^ 2)) +
    (∑ l, (c.ulMaxPower * d.noiseVar / p.paEffUE) * x.varsigma l) + fixedUEPower p +
    (∑ m, ((fd.numTxAntennas : ℝ) * p.circuitDL m + p.backhaulFixedDL m)) +
    (∑ m, ((fd.numRxAntennas : ℝ) * p.circuitUL m + p.backhaulFixedUL m)) +
    (∑ m, (fd.numRxAntennas : ℝ) * fd.sisPower m)
theorem circuitAndTxPowerFD_def (x : NAFDVariables d) : circuitAndTxPowerFD d c p fd x =
    (∑ m, ((fd.numTxAntennas : ℝ) * c.dlMaxPower * d.noiseVar / p.paEffAP m) *
        (∑ k, gammaDL c m k * (x.theta m k) ^ 2)) +
      (∑ l, (c.ulMaxPower * d.noiseVar / p.paEffUE) * x.varsigma l) + fixedUEPower p +
      (∑ m, ((fd.numTxAntennas : ℝ) * p.circuitDL m + p.backhaulFixedDL m)) +
      (∑ m, ((fd.numRxAntennas : ℝ) * p.circuitUL m + p.backhaulFixedUL m)) +
      (∑ m, (fd.numRxAntennas : ℝ) * fd.sisPower m) := by rfl

/-- Repaired FD total power `P_{\mathtt{total}}^{\FD}(\mathbf{x})` including bandwidth `B`. -/
def totalPowerFD (x : NAFDVariables d) : ℝ :=
  circuitAndTxPowerFD d c p fd x + d.bandwidth * ∑ m, sumSEFD d c fd x * p.backhaulTraffic m
theorem totalPowerFD_def (x : NAFDVariables d) : totalPowerFD d c p fd x =
    circuitAndTxPowerFD d c p fd x + d.bandwidth * ∑ m, sumSEFD d c fd x * p.backhaulTraffic m := by
  rfl

/-- Printed FD total power `\eqref{eq:Ptotal:FD}` omitting bandwidth `B` on the backhaul load. -/
def totalPowerFDPrinted (x : NAFDVariables d) : ℝ :=
  circuitAndTxPowerFD d c p fd x + ∑ m, sumSEFD d c fd x * p.backhaulTraffic m
theorem totalPowerFDPrinted_def (x : NAFDVariables d) : totalPowerFDPrinted d c p fd x =
    circuitAndTxPowerFD d c p fd x + ∑ m, sumSEFD d c fd x * p.backhaulTraffic m := by rfl

/-- Energy efficiency `\mathtt{EE}^{\FD}(\mathbf{x})` in the traditional FD baseline. -/
def energyEfficiencyFD (x : NAFDVariables d) : ℝ :=
  (d.bandwidth * sumSEFD d c fd x) / (prelogFactor d * totalPowerFD d c p fd x)
theorem energyEfficiencyFD_def (x : NAFDVariables d) : energyEfficiencyFD d c p fd x =
    (d.bandwidth * sumSEFD d c fd x) / (prelogFactor d * totalPowerFD d c p fd x) := by rfl

/-- Feasibility predicate for SE optimization in the traditional FD baseline. -/
def IsFeasibleSEFD (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (x : NAFDVariables d) : Prop :=
  IsFeasibleBaseFD c fd x ∧ (∀ l, ulSEFD d c fd x l ≥ sUL l) ∧ (∀ k, dlSEFD d c fd x k ≥ sDL k)
@[simp] theorem isFeasibleSEFD_iff (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (x : NAFDVariables d) : IsFeasibleSEFD d c fd sUL sDL x ↔ IsFeasibleBaseFD c fd x ∧
      (∀ l, ulSEFD d c fd x l ≥ sUL l) ∧ (∀ k, dlSEFD d c fd x k ≥ sDL k) := by rfl

/-- Feasibility predicate for EE optimization in the traditional FD baseline. -/
def IsFeasibleEEFD (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (x : NAFDVariables d) : Prop := IsFeasibleSEFD d c fd sUL sDL x
@[simp] theorem isFeasibleEEFD_iff (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
    (x : NAFDVariables d) : IsFeasibleEEFD d c fd sUL sDL x ↔ IsFeasibleSEFD d c fd sUL sDL x := by
  rfl

end FDBaseline

/-! ### 2. Random AP Mode Assignment (`R-NAFD`) and `NAFD` Dominance -/

section RandomMode
variable (d : CellFreeDimensions) (c : ChannelStatistics d) (p : CircuitPowerRates d)
  (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) (a b : Fin d.numAPs → ℝ)

/-- Fixed-mode SE feasibility predicate (`\eqref{P:SE:RvFD}`) for a given mode pair `(a, b)`. -/
def IsFeasibleFixedModeSE (x : NAFDVariables d) : Prop :=
  x.a = a ∧ x.b = b ∧ IsFeasibleSE d c sUL sDL x
@[simp] theorem isFeasibleFixedModeSE_iff (x : NAFDVariables d) :
    IsFeasibleFixedModeSE d c sUL sDL a b x ↔ x.a = a ∧ x.b = b ∧ IsFeasibleSE d c sUL sDL x := by
  rfl

/-- Fixed-mode full-backhaul EE feasibility predicate (`\eqref{P:EE:RvFD}`) for `(a, b)`. -/
def IsFeasibleFixedModeEEFullBH (x : NAFDVariables d) : Prop :=
  x.a = a ∧ x.b = b ∧ IsFeasibleEEFullBH d c sUL sDL x
@[simp] theorem isFeasibleFixedModeEEFullBH_iff (x : NAFDVariables d) :
    IsFeasibleFixedModeEEFullBH d c sUL sDL a b x ↔
      x.a = a ∧ x.b = b ∧ IsFeasibleEEFullBH d c sUL sDL x := by rfl

/-- `NAFD` sum-SE dominance over `R-NAFD(a, b)`: every fixed-mode feasible point is `NAFD`-feasible
and bounded above by the joint `NAFD` supremum, and the `R-NAFD` `sSup` never exceeds `NAFD`'s. -/
theorem r_nafd_se_le_nafd (hBdd : BddAbove (sumSE d c '' {y | IsFeasibleSE d c sUL sDL y})) :
    (∀ x, IsFeasibleFixedModeSE d c sUL sDL a b x → IsFeasibleSE d c sUL sDL x ∧
      sumSE d c x ≤ sSup (sumSE d c '' {y | IsFeasibleSE d c sUL sDL y})) ∧
    ({x | IsFeasibleFixedModeSE d c sUL sDL a b x}.Nonempty →
      sSup (sumSE d c '' {x | IsFeasibleFixedModeSE d c sUL sDL a b x}) ≤
        sSup (sumSE d c '' {y | IsFeasibleSE d c sUL sDL y})) := by
  have hpt (x : NAFDVariables d) (hx : IsFeasibleFixedModeSE d c sUL sDL a b x) :
      IsFeasibleSE d c sUL sDL x ∧
        sumSE d c x ≤ sSup (sumSE d c '' {y | IsFeasibleSE d c sUL sDL y}) := by
    rw [isFeasibleFixedModeSE_iff] at hx; exact ⟨hx.2.2, le_csSup hBdd ⟨x, hx.2.2, rfl⟩⟩
  exact ⟨hpt, fun hNe ↦ csSup_le (hNe.image _) fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ (hpt x hx).2⟩

/-- `NAFD` full-backhaul EE dominance over `R-NAFD(a, b)`. -/
theorem r_nafd_eeFullBH_le_nafd
    (hBdd : BddAbove (energyEfficiencyFullBH d c p '' {y | IsFeasibleEEFullBH d c sUL sDL y})) :
    (∀ x, IsFeasibleFixedModeEEFullBH d c sUL sDL a b x → IsFeasibleEEFullBH d c sUL sDL x ∧
      energyEfficiencyFullBH d c p x ≤
        sSup (energyEfficiencyFullBH d c p '' {y | IsFeasibleEEFullBH d c sUL sDL y})) ∧
    ({x | IsFeasibleFixedModeEEFullBH d c sUL sDL a b x}.Nonempty →
      sSup (energyEfficiencyFullBH d c p '' {x | IsFeasibleFixedModeEEFullBH d c sUL sDL a b x}) ≤
        sSup (energyEfficiencyFullBH d c p '' {y | IsFeasibleEEFullBH d c sUL sDL y})) := by
  have hpt (x : NAFDVariables d) (hx : IsFeasibleFixedModeEEFullBH d c sUL sDL a b x) :
      IsFeasibleEEFullBH d c sUL sDL x ∧ energyEfficiencyFullBH d c p x ≤
        sSup (energyEfficiencyFullBH d c p '' {y | IsFeasibleEEFullBH d c sUL sDL y}) := by
    rw [isFeasibleFixedModeEEFullBH_iff] at hx; exact ⟨hx.2.2, le_csSup hBdd ⟨x, hx.2.2, rfl⟩⟩
  exact ⟨hpt, fun hNe ↦ csSup_le (hNe.image _) fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ (hpt x hx).2⟩

end RandomMode

/-! ### 3. Greedy AP Mode Assignment (`G-NAFD`, Algorithm 3) -/

/-- Binary `{0, 1}` mode indicator vector associated with a subset `S` of access points. -/
def modeIndicator {d : CellFreeDimensions} (S : Finset (Fin d.numAPs)) : Fin d.numAPs → ℝ :=
  fun m ↦ if m ∈ S then 1 else 0
theorem modeIndicator_def {d : CellFreeDimensions} (S : Finset (Fin d.numAPs)) :
    modeIndicator S = fun m ↦ if m ∈ S then 1 else 0 := by rfl
@[simp] theorem modeIndicator_apply {d : CellFreeDimensions} (S : Finset (Fin d.numAPs))
    (m : Fin d.numAPs) : modeIndicator S m = if m ∈ S then 1 else 0 := by rfl

section GreedyMode
variable (d : CellFreeDimensions) (c : ChannelStatistics d)

/-- Sum SE `\mathcal{S}_{sum}(\mathcal{A}_{\ul}, \mathcal{A}_{\dl})` for fixed `G-NAFD` weights. -/
def greedySumSE (A_ul A_dl : Finset (Fin d.numAPs)) : ℝ :=
  sumSE d c (greedyFixedVariables d c (modeIndicator A_dl) (modeIndicator A_ul))
theorem greedySumSE_def (A_ul A_dl : Finset (Fin d.numAPs)) : greedySumSE d c A_ul A_dl =
    sumSE d c (greedyFixedVariables d c (modeIndicator A_dl) (modeIndicator A_ul)) := by rfl

/-- Single greedy step of Algorithm 3: picks an unassigned AP maximizing
the single-AP UL or DL extension of `greedySumSE` and inserts it into `A_ul` or `A_dl`. -/
def greedyModeStep (state : Finset (Fin d.numAPs) × Finset (Fin d.numAPs)) :
    Finset (Fin d.numAPs) × Finset (Fin d.numAPs) :=
  let U : Finset (Fin d.numAPs) := Finset.univ \ (state.1 ∪ state.2)
  if hU : U.Nonempty then
    let iUL := (U.exists_max_image (fun i ↦ greedySumSE d c (insert i state.1) state.2) hU).choose
    let iDL := (U.exists_max_image (fun i ↦ greedySumSE d c state.1 (insert i state.2)) hU).choose
    if greedySumSE d c (insert iUL state.1) state.2 ≥
        greedySumSE d c state.1 (insert iDL state.2) then (insert iUL state.1, state.2)
    else (state.1, insert iDL state.2)
  else state
theorem greedyModeStep_def (state : Finset (Fin d.numAPs) × Finset (Fin d.numAPs)) :
    greedyModeStep d c state =
    let U : Finset (Fin d.numAPs) := Finset.univ \ (state.1 ∪ state.2)
    if hU : U.Nonempty then
      let iUL := (U.exists_max_image (fun i ↦ greedySumSE d c (insert i state.1) state.2) hU).choose
      let iDL := (U.exists_max_image (fun i ↦ greedySumSE d c state.1 (insert i state.2)) hU).choose
      if greedySumSE d c (insert iUL state.1) state.2 ≥
          greedySumSE d c state.1 (insert iDL state.2) then (insert iUL state.1, state.2)
      else (state.1, insert iDL state.2)
    else state := by rfl

/-- `t`-step iterate of Algorithm 3 initialized at `(∅, ∅)`. -/
def greedyModeIter : ℕ → Finset (Fin d.numAPs) × Finset (Fin d.numAPs)
  | 0 => (∅, ∅)
  | t + 1 => greedyModeStep d c (greedyModeIter t)
@[simp] theorem greedyModeIter_zero : greedyModeIter d c 0 = (∅, ∅) := by rfl
theorem greedyModeIter_succ (t : ℕ) :
    greedyModeIter d c (t + 1) = greedyModeStep d c (greedyModeIter d c t) := by rfl

/-- Terminal AP mode partition `(A_ul, A_dl)` produced by Algorithm 3 after `M` iterations. -/
def greedyModeAssignment : Finset (Fin d.numAPs) × Finset (Fin d.numAPs) :=
  greedyModeIter d c d.numAPs
theorem greedyModeAssignment_def : greedyModeAssignment d c = greedyModeIter d c d.numAPs := by rfl

private lemma unassigned_nonempty {S : Finset (Fin d.numAPs)} (h : S.card < d.numAPs) :
    (Finset.univ \ S).Nonempty := by
  rw [Finset.sdiff_nonempty]; intro hsub
  exact absurd (by simpa [Fintype.card_fin] using Finset.card_le_card hsub) (not_le_of_gt h)

/-- At every iteration `t ≤ M`, Algorithm 3 maintains disjoint UL/DL AP sets of total size `t`. -/
theorem greedyModeIter_disjoint_and_card {t : ℕ} (ht : t ≤ d.numAPs) :
    Disjoint (greedyModeIter d c t).1 (greedyModeIter d c t).2 ∧
      ((greedyModeIter d c t).1 ∪ (greedyModeIter d c t).2).card = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨hdisj, hcard⟩ := ih (Nat.le_of_succ_le ht); set s := greedyModeIter d c t
    have hU := unassigned_nonempty d (S := s.1 ∪ s.2) (by omega)
    have hiUL := (Finset.mem_sdiff.mp ((Finset.univ \ (s.1 ∪ s.2)).exists_max_image
      (fun i ↦ greedySumSE d c (insert i s.1) s.2) hU).choose_spec.1).2
    have hiDL := (Finset.mem_sdiff.mp ((Finset.univ \ (s.1 ∪ s.2)).exists_max_image
      (fun i ↦ greedySumSE d c s.1 (insert i s.2)) hU).choose_spec.1).2
    rw [greedyModeIter_succ, greedyModeStep_def]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hU)]; split_ifs
    · exact ⟨Finset.disjoint_insert_left.mpr ⟨fun h ↦ hiUL (Finset.mem_union_right _ h), hdisj⟩,
        by rw [Finset.insert_union, Finset.card_insert_of_notMem hiUL, hcard]⟩
    · exact ⟨Finset.disjoint_insert_right.mpr ⟨fun h ↦ hiDL (Finset.mem_union_left _ h), hdisj⟩,
        by rw [Finset.union_insert, Finset.card_insert_of_notMem hiDL, hcard]⟩

/-- At termination `t = M`, Algorithm 3 partitions `Fin d.numAPs` into disjoint UL and DL sets. -/
theorem greedyModeAssignment_partition :
    Disjoint (greedyModeAssignment d c).1 (greedyModeAssignment d c).2 ∧
      (greedyModeAssignment d c).1 ∪ (greedyModeAssignment d c).2 = Finset.univ := by
  rw [greedyModeAssignment_def]
  obtain ⟨hdisj, hcard⟩ := greedyModeIter_disjoint_and_card d c le_rfl
  exact ⟨hdisj, Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)⟩

/-- Mode indicators `(a, b)` of `greedyModeAssignment d c` are binary and sum to `1` at every AP. -/
theorem greedyModeAssignment_binary_and_sum_one :
    let A := greedyModeAssignment d c
    IsBinaryMode (greedyFixedVariables d c (modeIndicator A.2) (modeIndicator A.1)) ∧
      ∀ m, modeIndicator A.2 m + modeIndicator A.1 m = 1 := by
  intro A; obtain ⟨hdisj, huniv⟩ := greedyModeAssignment_partition d c
  refine ⟨(isBinaryMode_iff _).mpr fun m ↦ ⟨by by_cases hm : m ∈ A.2 <;> simp [hm],
    by by_cases hm : m ∈ A.1 <;> simp [hm]⟩, fun m ↦ ?_⟩
  rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ m) with hm1 | hm2
  · simp [A, hm1, Finset.disjoint_left.mp hdisj hm1]
  · simp [A, hm2, Finset.disjoint_right.mp hdisj hm2]

/-- Single-step greedy optimality of Algorithm 3: at step `t < M`, the unassigned AP set is
nonempty and step `t + 1` achieves `greedySumSE` at least every single-AP UL or DL extension. -/
theorem greedyModeIter_succ_greedy_max {t : ℕ} (ht : t < d.numAPs) :
    let s := greedyModeIter d c t
    (Finset.univ \ (s.1 ∪ s.2)).Nonempty ∧ ∀ i ∈ Finset.univ \ (s.1 ∪ s.2),
      greedySumSE d c (insert i s.1) s.2 ≤
        greedySumSE d c (greedyModeIter d c (t + 1)).1 (greedyModeIter d c (t + 1)).2 ∧
      greedySumSE d c s.1 (insert i s.2) ≤
        greedySumSE d c (greedyModeIter d c (t + 1)).1 (greedyModeIter d c (t + 1)).2 := by
  intro s; obtain ⟨_, hcard⟩ := greedyModeIter_disjoint_and_card d c ht.le
  change (s.1 ∪ s.2).card = t at hcard
  have hU := unassigned_nonempty d (S := s.1 ∪ s.2) (by omega)
  refine ⟨hU, fun i hi ↦ ?_⟩
  have hUL := ((Finset.univ \ (s.1 ∪ s.2)).exists_max_image
    (fun j ↦ greedySumSE d c (insert j s.1) s.2) hU).choose_spec.2 i hi
  have hDL := ((Finset.univ \ (s.1 ∪ s.2)).exists_max_image
    (fun j ↦ greedySumSE d c s.1 (insert j s.2)) hU).choose_spec.2 i hi
  rw [greedyModeIter_succ, greedyModeStep_def]; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hU)]; split_ifs with hcmp
  exacts [⟨hUL, le_trans hDL hcmp⟩, ⟨le_trans hUL (le_of_not_ge hcmp), hDL⟩]

/-- Per-AP DL power `(∑ k, \gamma_{mk}^{\dl} \theta_{mk}^2) = a_m^2 / N` for `\beta^{\dl} > 0`. -/
theorem greedyFixedVariables_dlPower_eq (hbeta : ∀ m k, 0 < c.betaDL m k)
    (a b : Fin d.numAPs → ℝ) (m : Fin d.numAPs) :
    (∑ k, gammaDL c m k * ((greedyFixedVariables d c a b).theta m k) ^ 2) =
      (a m) ^ 2 / (d.numAntennas : ℝ) := by
  have hN : (0 : ℝ) < d.numAntennas := Nat.cast_pos.mpr d.numAntennas_pos
  have hKd : (0 : ℝ) < d.numDLUsers := Nat.cast_pos.mpr d.numDLUsers_pos
  have hterm (k) : gammaDL c m k * ((greedyFixedVariables d c a b).theta m k) ^ 2 =
      (a m) ^ 2 / ((d.numAntennas : ℝ) * (d.numDLUsers : ℝ)) := by
    have hγ := gammaDL_pos_of_pos c m k (hbeta m k); rw [greedyFixedVariables_theta, div_pow,
      Real.sq_sqrt (by positivity)]; field_simp [hN.ne', hKd.ne', hγ.ne']
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN.ne', hKd.ne']

/-- Base feasibility of `greedyFixedVariables` for `\beta^{\dl} > 0`, `0 ≤ a ≤ 1`, `a + b = 1`. -/
theorem greedyFixedVariables_isFeasibleBase (hbeta : ∀ m k, 0 < c.betaDL m k)
    {a b : Fin d.numAPs → ℝ} (ha : ∀ m, 0 ≤ a m ∧ a m ≤ 1) (hab : ∀ m, a m + b m = 1) :
    IsFeasibleBase c (greedyFixedVariables d c a b) := by
  rw [isFeasibleBase_iff]; refine ⟨hab, fun m k ↦ div_nonneg (ha m).1 (Real.sqrt_nonneg _),
    fun m hm0 k ↦ ?_, fun m ↦ ?_, fun _ ↦ by simp, fun _ _ ↦ by simp⟩
  · rw [greedyFixedVariables_a] at hm0; rw [greedyFixedVariables_theta, hm0, zero_div]
  · rw [greedyFixedVariables_dlPower_eq d c hbeta a b m]
    exact div_le_div_of_nonneg_right (by nlinarith [ha m]) (Nat.cast_nonneg _)

/-- At termination of Algorithm 3, `greedyFixedVariables` is binary-mode and base-feasible. -/
theorem greedyModeAssignment_isBinary_and_feasibleBase (hbeta : ∀ m k, 0 < c.betaDL m k) :
    let A := greedyModeAssignment d c
    let x := greedyFixedVariables d c (modeIndicator A.2) (modeIndicator A.1)
    IsBinaryMode x ∧ IsFeasibleBase c x := by
  intro A x; obtain ⟨hbin, hab⟩ := greedyModeAssignment_binary_and_sum_one d c
  exact ⟨hbin, greedyFixedVariables_isFeasibleBase d c hbeta
    (fun m ↦ by simp only [modeIndicator_apply]; split_ifs <;> norm_num) hab⟩

end GreedyMode

/-! ### 4. `HD` and `FD` Reductions, Discrepancies, CLI/SI Moments, and Residual SI Monotonicity -/

/-- Downlink `HD` reduction (`c.betaDU = 0`): `dlSINR = dlSINRHD` and `dlSEHD = (1 / 2) * dlSE`. -/
theorem hd_dl_reduction (d : CellFreeDimensions) (c : ChannelStatistics d) (x : NAFDVariables d)
    (hdu : c.betaDU = 0) (k : Fin d.numDLUsers) :
    dlSINR c x k = dlSINRHD c x k ∧ dlSEHD d c x k = (1 / 2 : ℝ) * dlSE d c x k := by
  have hsinr : dlSINR c x k = dlSINRHD c x k := by
    rw [dlSINR_def, dlSignalStrength_def, dlInterferencePlusNoise_def, dlSINRHD_def, hdu,
      mul_pow, mul_pow, Real.sq_sqrt c.dlMaxPower_pos.le]; simp
  exact ⟨hsinr, by rw [dlSEHD_def, dlSE_def, hsinr, mul_assoc]⟩

/-- Uplink and sum-SE `HD` reductions (`c.betaAP = 0`, `∀ m, x.b m = 1`, and `c.betaDU = 0`). -/
theorem hd_ul_and_sumSE_reduction (d : CellFreeDimensions) (c : ChannelStatistics d)
    (x : NAFDVariables d) (hAP : c.betaAP = 0) (hb : ∀ m, x.b m = 1) :
    (∀ l, ulSINR c x l = ulSINRHD c x l ∧ ulSEHD d c x l = (1 / 2 : ℝ) * ulSE d c x l) ∧
    (c.betaDU = 0 → sumSEHD d c x = (1 / 2 : ℝ) * sumSE d c x) := by
  have hul (l : Fin d.numULUsers) :
      ulSINR c x l = ulSINRHD c x l ∧ ulSEHD d c x l = (1 / 2 : ℝ) * ulSE d c x l := by
    have hs : ulSINR c x l = ulSINRHD c x l := by
      rw [ulSINR_def, ulSignalNum_def, ulInterferencePlusNoise_def, ulSINRHD_def, hAP]; simp [hb]
    exact ⟨hs, by rw [ulSEHD_def, ulSE_def, hs, mul_assoc]⟩
  exact ⟨hul, fun hdu ↦ by rw [sumSEHD_def, sumSE_def]; simp_rw [(hul _).2,
    (hd_dl_reduction d c x hdu _).2, ← Finset.mul_sum, ← mul_add]⟩

/-- Difference between repaired and printed `HD` total power (`\eqref{eq:Ptotal:HD}`). -/
theorem totalPowerHD_sub_printed (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (x : NAFDVariables d) :
    (totalPowerHD d c p x - totalPowerHDPrinted d c p x =
      (1 / 2 : ℝ) * (d.bandwidth - 1) * ∑ m, sumSEHD d c x * p.backhaulTraffic m) ∧
    (d.bandwidth = 1 → totalPowerHDPrinted d c p x = totalPowerHD d c p x) := by
  have h : totalPowerHD d c p x - totalPowerHDPrinted d c p x =
      (1 / 2 : ℝ) * (d.bandwidth - 1) * ∑ m, sumSEHD d c x * p.backhaulTraffic m := by
    rw [totalPowerHD_def, totalPowerHDPrinted_def]; ring
  exact ⟨h, fun hB ↦ by rw [hB] at h; linarith⟩

/-- Difference between repaired and printed `FD` total power (`\eqref{eq:Ptotal:FD}`). -/
theorem totalPowerFD_sub_printed (d : CellFreeDimensions) (c : ChannelStatistics d)
    (p : CircuitPowerRates d) (fd : FullDuplexHardware d) (x : NAFDVariables d) :
    (totalPowerFD d c p fd x - totalPowerFDPrinted d c p fd x =
      (d.bandwidth - 1) * ∑ m, sumSEFD d c fd x * p.backhaulTraffic m) ∧
    (d.bandwidth = 1 → totalPowerFDPrinted d c p fd x = totalPowerFD d c p fd x) := by
  have h : totalPowerFD d c p fd x - totalPowerFDPrinted d c p fd x =
      (d.bandwidth - 1) * ∑ m, sumSEFD d c fd x * p.backhaulTraffic m := by
    rw [totalPowerFD_def, totalPowerFDPrinted_def]; ring
  exact ⟨h, fun hB ↦ by rw [hB] at h; linarith⟩

/-- Stochastic bilinear second-moment identity justifying the `FD` uplink CLI/SI coefficient:
`E[‖(\hat{g}_{m\ell}^{\ul})^\dagger Z_{mi} (\hat{g}_{ik}^{\dl})^*‖^2] = N_r N_t \tilde{\beta}_{mi}
\gamma_{m\ell}^{\ul} \gamma_{ik}^{\dl}`, giving factor `N_t` after dividing by `N_r > 0`. -/
theorem fd_cli_bilinear_normSq_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : CellFreeDimensions} (c : ChannelStatistics d) (fd : FullDuplexHardware d)
    (m i : Fin d.numAPs) (l : Fin d.numULUsers) (k : Fin d.numDLUsers)
    {gHatUL : Ω → Fin fd.numRxAntennas → ℂ} {gHatDL : Ω → Fin fd.numTxAntennas → ℂ}
    {Zmi : Ω → (Fin fd.numRxAntennas × Fin fd.numTxAntennas) → ℂ}
    (hIndULDL : IndepFun gHatUL gHatDL P) (hIndZ : IndepFun (fun ω ↦ (gHatUL ω, gHatDL ω)) Zmi P)
    (hLawUL : HasLaw gHatUL (properComplexGaussianMeasure 0 ((gammaUL c m l : ℂ) • 1)) P)
    (hLawZ : HasLaw Zmi (properComplexGaussianMeasure 0
      (((if m = i then fd.residualSIPower else c.betaAP m i : ℝ) : ℂ) • 1)) P)
    (hLawDL : HasLaw gHatDL (properComplexGaussianMeasure 0 ((gammaDL c i k : ℂ) • 1)) P) :
    let betaTilde : ℝ := if m = i then fd.residualSIPower else c.betaAP m i
    (∫ ω, ‖∑ r : Fin fd.numRxAntennas, ∑ t : Fin fd.numTxAntennas,
        star (gHatUL ω r) * Zmi ω (r, t) * star (gHatDL ω t)‖ ^ 2 ∂P =
      (fd.numRxAntennas : ℝ) * (fd.numTxAntennas : ℝ) * betaTilde * gammaUL c m l * gammaDL c i k) ∧
    ((∫ ω, ‖∑ r : Fin fd.numRxAntennas, ∑ t : Fin fd.numTxAntennas,
        star (gHatUL ω r) * Zmi ω (r, t) * star (gHatDL ω t)‖ ^ 2 ∂P) / (fd.numRxAntennas : ℝ) =
      (fd.numTxAntennas : ℝ) * gammaUL c m l * betaTilde * gammaDL c i k) := by
  intro betaTilde; have hβ : 0 ≤ betaTilde := by
    dsimp only [betaTilde]; split_ifs; exacts [fd.residualSIPower_nonneg, c.betaAP_nonneg m i]
  have hint := ProbabilityTheory.integral_normSq_bilinear_properComplexGaussianMeasure_of_indep
    hIndULDL hIndZ hLawUL (gammaUL_nonneg c m l) hLawZ hβ hLawDL (gammaDL_nonneg c i k)
  simp only [Fintype.card_fin] at hint
  have hNr : (fd.numRxAntennas : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr fd.numRx_pos.ne'
  exact ⟨hint, by rw [hint]; dsimp only [betaTilde]; field_simp [hNr]⟩

/-- Non-vacuity of `fd_cli_bilinear_normSq_expectation` on the canonical product Gaussian space. -/
theorem exists_fd_cli_gaussian_ensemble {d : CellFreeDimensions} (c : ChannelStatistics d)
    (fd : FullDuplexHardware d) (m i : Fin d.numAPs) (l : Fin d.numULUsers) (k : Fin d.numDLUsers) :
    let Ω := ((Fin fd.numRxAntennas → ℂ) × (Fin fd.numTxAntennas → ℂ)) ×
      ((Fin fd.numRxAntennas × Fin fd.numTxAntennas) → ℂ)
    let betaTilde : ℝ := if m = i then fd.residualSIPower else c.betaAP m i
    ∃ (P : Measure Ω) (gHatUL : Ω → Fin fd.numRxAntennas → ℂ)
      (Zmi : Ω → (Fin fd.numRxAntennas × Fin fd.numTxAntennas) → ℂ)
      (gHatDL : Ω → Fin fd.numTxAntennas → ℂ),
        IndepFun gHatUL gHatDL P ∧ IndepFun (fun ω ↦ (gHatUL ω, gHatDL ω)) Zmi P ∧
        HasLaw gHatUL (properComplexGaussianMeasure 0 ((gammaUL c m l : ℂ) • 1)) P ∧
        HasLaw Zmi (properComplexGaussianMeasure 0 ((betaTilde : ℂ) • 1)) P ∧
        HasLaw gHatDL (properComplexGaussianMeasure 0 ((gammaDL c i k : ℂ) • 1)) P := by
  intro Ω betaTilde
  let μUL := properComplexGaussianMeasure 0
    ((gammaUL c m l : ℂ) • (1 : Matrix (Fin fd.numRxAntennas) (Fin fd.numRxAntennas) ℂ))
  let μDL := properComplexGaussianMeasure 0
    ((gammaDL c i k : ℂ) • (1 : Matrix (Fin fd.numTxAntennas) (Fin fd.numTxAntennas) ℂ))
  let μZ := properComplexGaussianMeasure 0 ((betaTilde : ℂ) • (1 :
    Matrix (Fin fd.numRxAntennas × Fin fd.numTxAntennas)
      (Fin fd.numRxAntennas × Fin fd.numTxAntennas) ℂ))
  let P : Measure Ω := (μUL.prod μDL).prod μZ
  have h1 : P.map Prod.fst = μUL.prod μDL := by
    simp only [P, Measure.map_fst_prod, measure_univ, one_smul]
  have hUL : P.map (Prod.fst ∘ Prod.fst) = μUL := by
    simp [← Measure.map_map measurable_fst measurable_fst, h1, μUL, μDL]
  have hDL : P.map (Prod.snd ∘ Prod.fst) = μDL := by
    simp [← Measure.map_map measurable_snd measurable_fst, h1, μUL, μDL]
  have hZ : P.map Prod.snd = μZ := by simp only [P, Measure.map_snd_prod, measure_univ, one_smul]
  refine ⟨P, Prod.fst ∘ Prod.fst, Prod.snd, Prod.snd ∘ Prod.fst, ?_, ?_,
    ⟨(measurable_fst.comp measurable_fst).aemeasurable, hUL⟩, ⟨measurable_snd.aemeasurable, hZ⟩,
    ⟨(measurable_snd.comp measurable_fst).aemeasurable, hDL⟩⟩
  · rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), hUL, hDL]; exact h1
  · change IndepFun Prod.fst Prod.snd P
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, h1, hZ]; exact Measure.map_id

/-- Agreement of printed and repaired `FD` uplink SINR when `N_t = N_r` and `\sigma_{\SI}^2 = 0`. -/
theorem ulSINRFDPrinted_eq_ulSINRFD {d : CellFreeDimensions} (c : ChannelStatistics d)
    (fd : FullDuplexHardware d) (x : NAFDVariables d)
    (hant : fd.numTxAntennas = fd.numRxAntennas) (hsi : fd.residualSIPower = 0)
    (l : Fin d.numULUsers) : ulSINRFDPrinted c fd x l = ulSINRFD c fd x l := by
  have hbeta (m i : Fin d.numAPs) :
      (if m = i then fd.residualSIPower else c.betaAP m i) = c.betaAP m i := by
    split_ifs with hmi
    · subst hmi; rw [hsi, c.betaAP_diag]
    · rfl
  rw [ulSINRFDPrinted_def, ulSINRFD_def, hant]; simp_rw [hbeta]

private def fdCLISum {d : CellFreeDimensions} (c : ChannelStatistics d) (σ : ℝ)
    (x : NAFDVariables d) (l : Fin d.numULUsers) : ℝ :=
  ∑ m, ∑ i, ∑ k, (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 * gammaUL c m l *
    (if m = i then σ else c.betaAP m i) * gammaDL c i k

private lemma fd_denom_noise_le {d : CellFreeDimensions} (c : ChannelStatistics d)
    (fd : FullDuplexHardware d) {x : NAFDVariables d} (hvar : ∀ q, 0 ≤ x.varsigma q)
    (l : Fin d.numULUsers) : (∑ m, (x.alpha m l) ^ 2 * gammaUL c m l) ≤
      c.ulMaxPower * (∑ m, ∑ q, x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l) +
      c.dlMaxPower * (fd.numTxAntennas : ℝ) * fdCLISum c fd.residualSIPower x l +
      ∑ m, (x.alpha m l) ^ 2 * gammaUL c m l := by
  have hUL : 0 ≤ c.ulMaxPower *
      (∑ m, ∑ q, x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l) :=
    mul_nonneg c.ulMaxPower_pos.le (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun q _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hvar q) (sq_nonneg _)) (c.betaUL_nonneg m q))
        (gammaUL_nonneg c m l))
  have hCLI : 0 ≤ c.dlMaxPower * (fd.numTxAntennas : ℝ) * fdCLISum c fd.residualSIPower x l := by
    refine mul_nonneg (mul_nonneg c.dlMaxPower_pos.le (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ ?_)
    have hb : 0 ≤ (if m = i then fd.residualSIPower else c.betaAP m i) := by
      split_ifs; exacts [fd.residualSIPower_nonneg, c.betaAP_nonneg m i]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (gammaUL_nonneg c m l)) hb) (gammaDL_nonneg c i k)
  linarith

private lemma fdCLISum_term_le {d : CellFreeDimensions} (c : ChannelStatistics d) {σ₁ σ₂ : ℝ}
    (hσ : σ₁ ≤ σ₂) (x : NAFDVariables d) (l : Fin d.numULUsers)
    (m i : Fin d.numAPs) (k : Fin d.numDLUsers) :
    (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 * gammaUL c m l *
      (if m = i then σ₁ else c.betaAP m i) * gammaDL c i k ≤
    (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 * gammaUL c m l *
      (if m = i then σ₂ else c.betaAP m i) * gammaDL c i k := by
  have hb : (if m = i then σ₁ else c.betaAP m i) ≤ (if m = i then σ₂ else c.betaAP m i) := by
    split_ifs; exacts [hσ, le_rfl]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gammaUL_nonneg c m l)))
    (gammaDL_nonneg c i k)

private lemma ulSINRFD_nonneg {d : CellFreeDimensions} (c : ChannelStatistics d)
    (fd : FullDuplexHardware d) {x : NAFDVariables d} (hvar : ∀ q, 0 ≤ x.varsigma q)
    (l : Fin d.numULUsers) : 0 ≤ ulSINRFD c fd x l := by
  rw [ulSINRFD_def]; have hρu := c.ulMaxPower_pos
  exact div_nonneg (by positivity) (le_trans (Finset.sum_nonneg fun m _ ↦
    mul_nonneg (sq_nonneg _) (gammaUL_nonneg c m l)) (fd_denom_noise_le c fd hvar l))

/-- Antitonicity of `ulSINRFD`, `ulSEFD`, and `sumSEFD` in `fd.residualSIPower`. -/
theorem residualSI_antitone (d : CellFreeDimensions) (c : ChannelStatistics d)
    {fd₁ fd₂ : FullDuplexHardware d} {x : NAFDVariables d}
    (htx : fd₁.numTxAntennas = fd₂.numTxAntennas) (hrx : fd₁.numRxAntennas = fd₂.numRxAntennas)
    (hvar : ∀ q, 0 ≤ x.varsigma q) (hsi : fd₁.residualSIPower ≤ fd₂.residualSIPower) :
    (∀ l, ulSINRFD c fd₂ x l ≤ ulSINRFD c fd₁ x l ∧ ulSEFD d c fd₂ x l ≤ ulSEFD d c fd₁ x l) ∧
      sumSEFD d c fd₂ x ≤ sumSEFD d c fd₁ x := by
  have hul (l : Fin d.numULUsers) :
      ulSINRFD c fd₂ x l ≤ ulSINRFD c fd₁ x l ∧ ulSEFD d c fd₂ x l ≤ ulSEFD d c fd₁ x l := by
    have hsinr : ulSINRFD c fd₂ x l ≤ ulSINRFD c fd₁ x l := by
      rw [ulSINRFD_def, ulSINRFD_def, ← htx, ← hrx]; have hρu := c.ulMaxPower_pos
      change _ / (_ + _ * fdCLISum c fd₂.residualSIPower x l + _) ≤
        _ / (_ + _ * fdCLISum c fd₁.residualSIPower x l + _)
      have hNoise : 0 ≤ ∑ m, (x.alpha m l) ^ 2 * gammaUL c m l :=
        Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) (gammaUL_nonneg c m l)
      have hden_ge := fd_denom_noise_le c fd₁ hvar l
      by_cases hN0 : (∑ m, (x.alpha m l) ^ 2 * gammaUL c m l) = 0
      · have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
          mul_nonneg (sq_nonneg (x.alpha m l)) (gammaUL_nonneg c m l)).mp hN0
        have hlin0 (m : Fin d.numAPs) :
            Real.sqrt (x.varsigma l) * x.alpha m l * gammaUL c m l = 0 := by
          rcases mul_eq_zero.mp (hterm0 m (Finset.mem_univ m)) with ha | hγ
          exacts [by simp [sq_eq_zero_iff.mp ha], by simp [hγ]]
        simp [hlin0]
      · have hN_pos := lt_of_le_of_ne hNoise (Ne.symm hN0)
        have hCLI_le : fdCLISum c fd₁.residualSIPower x l ≤ fdCLISum c fd₂.residualSIPower x l :=
          Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
            fdCLISum_term_le c hsi x l m i k
        refine div_le_div_of_nonneg_left (by positivity) (by linarith) ?_
        linarith [mul_le_mul_of_nonneg_left hCLI_le
          (mul_nonneg c.dlMaxPower_pos.le (Nat.cast_nonneg (α := ℝ) fd₁.numTxAntennas))]
    have hpos : 0 < 1 + ulSINRFD c fd₂ x l := by linarith [ulSINRFD_nonneg c fd₂ hvar l]
    refine ⟨hsinr, ?_⟩; rw [ulSEFD_def, ulSEFD_def]
    exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le (by norm_num) hpos (by linarith)) (prelogFactor_pos d).le
  refine ⟨hul, ?_⟩; rw [sumSEFD_def, sumSEFD_def]
  have hdl (k) : dlSEFD d c fd₂ x k = dlSEFD d c fd₁ x k := by
    simp only [dlSEFD_def, dlSignalFD_def, dlInterferenceFD_def, htx]
  simp_rw [hdl]; linarith [Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ (hul l).2]

/-- Strict decrease of `ulSINRFD`, `ulSEFD`, and `sumSEFD` in `fd.residualSIPower`. -/
theorem residualSI_strictAnti (d : CellFreeDimensions) (c : ChannelStatistics d)
    {fd₁ fd₂ : FullDuplexHardware d} {x : NAFDVariables d}
    (htx : fd₁.numTxAntennas = fd₂.numTxAntennas) (hrx : fd₁.numRxAntennas = fd₂.numRxAntennas)
    (hvar : ∀ q, 0 ≤ x.varsigma q) {l : Fin d.numULUsers} (hvar_l : 0 < x.varsigma l)
    (halpha : ∀ m, 0 ≤ x.alpha m l)
    (hact : ∃ m k, x.alpha m l ≠ 0 ∧ 0 < c.betaUL m l ∧ x.theta m k ≠ 0 ∧ 0 < c.betaDL m k)
    (hsi : fd₁.residualSIPower < fd₂.residualSIPower) :
    (ulSINRFD c fd₂ x l < ulSINRFD c fd₁ x l ∧ ulSEFD d c fd₂ x l < ulSEFD d c fd₁ x l) ∧
      sumSEFD d c fd₂ x < sumSEFD d c fd₁ x := by
  obtain ⟨m₀, k₀, ha₀, hbUL, hθ₀, hbDL⟩ := hact; have hρu := c.ulMaxPower_pos
  have hγUL := gammaUL_pos_of_pos c m₀ l hbUL; have hγDL := gammaDL_pos_of_pos c m₀ k₀ hbDL
  have ha₀_pos : 0 < x.alpha m₀ l := lt_of_le_of_ne (halpha m₀) (Ne.symm ha₀)
  have hNr : (0 : ℝ) < fd₁.numRxAntennas := Nat.cast_pos.mpr fd₁.numRx_pos
  have hNt : (0 : ℝ) < fd₁.numTxAntennas := Nat.cast_pos.mpr fd₁.numTx_pos
  have hsinr : ulSINRFD c fd₂ x l < ulSINRFD c fd₁ x l := by
    rw [ulSINRFD_def, ulSINRFD_def, ← htx, ← hrx]; have hden_ge := fd_denom_noise_le c fd₁ hvar l
    change _ / (_ + _ * fdCLISum c fd₂.residualSIPower x l + _) <
      _ / (_ + _ * fdCLISum c fd₁.residualSIPower x l + _)
    have hsum_pos : 0 < ∑ m, Real.sqrt (x.varsigma l) * x.alpha m l * gammaUL c m l :=
      lt_of_lt_of_le (by positivity) (Finset.single_le_sum
        (f := fun m ↦ Real.sqrt (x.varsigma l) * x.alpha m l * gammaUL c m l)
        (fun m _ ↦ mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (halpha m)) (gammaUL_nonneg c m l))
        (Finset.mem_univ m₀))
    have hNoise_pos : 0 < ∑ m, (x.alpha m l) ^ 2 * gammaUL c m l :=
      lt_of_lt_of_le (by positivity) (Finset.single_le_sum
        (f := fun m ↦ (x.alpha m l) ^ 2 * gammaUL c m l)
        (fun m _ ↦ mul_nonneg (sq_nonneg _) (gammaUL_nonneg c m l)) (Finset.mem_univ m₀))
    have hCLI_lt : fdCLISum c fd₁.residualSIPower x l < fdCLISum c fd₂.residualSIPower x l :=
      Finset.sum_lt_sum (fun m _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
        fdCLISum_term_le c hsi.le x l m i k) ⟨m₀, Finset.mem_univ m₀, Finset.sum_lt_sum
          (fun i _ ↦ Finset.sum_le_sum fun k _ ↦ fdCLISum_term_le c hsi.le x l m₀ i k)
          ⟨m₀, Finset.mem_univ m₀, Finset.sum_lt_sum
            (fun k _ ↦ fdCLISum_term_le c hsi.le x l m₀ m₀ k) ⟨k₀, Finset.mem_univ k₀, by
              simp only [↓reduceIte]; exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsi
                (mul_pos (mul_pos (sq_pos_of_ne_zero hθ₀) (sq_pos_of_pos ha₀_pos)) hγUL)) hγDL⟩⟩⟩
    refine div_lt_div_of_pos_left (by positivity) (by linarith) ?_
    linarith [mul_lt_mul_of_pos_left hCLI_lt (mul_pos c.dlMaxPower_pos hNt)]
  have hpos : 0 < 1 + ulSINRFD c fd₂ x l := by linarith [ulSINRFD_nonneg c fd₂ hvar l]
  have hse : ulSEFD d c fd₂ x l < ulSEFD d c fd₁ x l := by
    rw [ulSEFD_def, ulSEFD_def]; exact mul_lt_mul_of_pos_left
      (Real.logb_lt_logb (by norm_num) hpos (by linarith)) (prelogFactor_pos d)
  refine ⟨⟨hsinr, hse⟩, ?_⟩; rw [sumSEFD_def, sumSEFD_def]
  have hdl (k) : dlSEFD d c fd₂ x k = dlSEFD d c fd₁ x k := by
    simp only [dlSEFD_def, dlSignalFD_def, dlInterferenceFD_def, htx]
  simp_rw [hdl]; linarith [Finset.sum_lt_sum (fun l' (_ : l' ∈ Finset.univ) ↦
    ((residualSI_antitone d c htx hrx hvar hsi.le).1 l').2) ⟨l, Finset.mem_univ l, hse⟩]

end

end Papers.arxiv_2304_07161
