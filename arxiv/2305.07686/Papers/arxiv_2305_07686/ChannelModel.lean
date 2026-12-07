module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Tyrovolas, Sotiris A. Tegos,
   Vasilis K. Papanikolaou, Yue Xiao, Prodromos-Vasileios Mekikis, Panagiotis D. Diamantoulakis,
   Sotiris Ioannidis, Christos K. Liaskos, George K. Karagiannidis, "Zero-Energy Reconfigurable
   Intelligent Surfaces (zeRIS)", arXiv:2305.07686 (v3), https://arxiv.org/abs/2305.07686.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Energy Reconfigurable Intelligent Surfaces: Channel and HaR Models

This module formalizes the physical-layer channel model, harvest-and-reflect (HaR) protocols,
performance metrics, and simulation parameter configurations for zero-energy reconfigurable
intelligent surfaces (zeRIS) under standard Lean axioms.

## Main declarations

- Path-loss and RF link quantities: `refPathLoss`, `linkPathLoss`, `endToEndPathLoss`,
  `totalAntennaGain`, `transmitSNR`, `phaseResidual`, `beamSteeringPhase`, `ehOptimalPhase`,
  together with positivity and phase-cancellation identities.
- Link configuration and admissibility: `ZeRISLink` (with derived `ZeRISLink.snr`,
  `ZeRISLink.gain`, `ZeRISLink.pathLoss`) and `AdmissibleLink` with field and derived positivity
  accessors.
- HaR protocol equations:
  - Power Splitting (PS): `psRate`, `psEnergyReq`, `psEnergyHarvestedGen`, `psEnergyHarvested`,
    `psRate_eq_logb_sum`, `psEnergyHarvestedGen_beamSteering`, and
    `psEnergyHarvestedGen_ehOptimal_max`.
  - Time Switching (TS): `tsRate`, `tsEnergyReq`, `tsEnergyHarvested`, `tsRate_eq_logb_sum`,
    and `tsEnergyHarvested_eq_sum`.
  - Element Splitting (ES): `esRate`, `esEnergyReq`, `esEnergyHarvested`, `esRate_eq_logb_sum`,
    and `esEnergyHarvested_eq_sum`.
- Reliability and efficiency metrics: `jointOutageProb`, `energyEfficiency`,
  `jointOutageProb_nonneg`, `jointOutageProb_le_one`, `energyEfficiency_nonneg`,
  `energyEfficiency_le`, and `energyEfficiency_anti_outage`.
- Concrete benchmark link instantiations: `table1BSLink`, `table1UELink` (`_def`), together with
  admissibility proofs `admissibleLink_table1BSLink` and `admissibleLink_table1UELink`.

## Source correspondence

- Section II.B.1 (eqs. 1–6): Path-loss model, transmit SNR, phase residual, beam-steering phase
  configuration, and Power Splitting (PS) rate, required energy, and harvested energy.
- Section II.B.2 (eqs. 7–10): Time Switching (TS) rate, required energy, and harvested energy.
- Section II.B.3 (eqs. 11–14): Element Splitting (ES) rate, required energy, and harvested energy.
- Section III, Definitions 1–2 and Remark 1 (eqs. 15–16): Joint energy-data rate outage
  probability `P_{q₁}^{q₂}` and network energy efficiency `ℰ_{q₁}^{q₂}`.
- Section IV, Table I and deployment parameters: BS-side (`table1BSLink`) and UE-side
  (`table1UELink`) numerical link configurations.
-/

public section

open MeasureTheory
open scoped BigOperators Real

namespace Papers.arxiv_2305_07686

/-! ### Path-Loss and RF Link Quantities -/

/-- Reference path loss `C₀ = λ² / (16 π²)` at the reference distance for carrier wavelength
`lam`. -/
@[expose]
noncomputable def refPathLoss (lam : ℝ) : ℝ :=
  lam ^ 2 / (16 * π ^ 2)

/-- Definitional unfolding lemma for `refPathLoss`. -/
theorem refPathLoss_def (lam : ℝ) : refPathLoss lam = lam ^ 2 / (16 * π ^ 2) :=
  rfl

/-- Positivity of `refPathLoss` for positive carrier wavelength `lam`. -/
theorem refPathLoss_pos {lam : ℝ} (hlam : 0 < lam) : 0 < refPathLoss lam :=
  div_pos (sq_pos_of_pos hlam) (by positivity)

/-- Distance-dependent link path loss `ℓ_u = C₀ d_u^(-a_u)` for reference path loss `C0`,
propagation distance `d`, and path-loss exponent `a`. -/
@[expose]
noncomputable def linkPathLoss (C0 d a : ℝ) : ℝ :=
  C0 * d ^ (-a)

/-- Definitional unfolding lemma for `linkPathLoss`. -/
theorem linkPathLoss_def (C0 d a : ℝ) : linkPathLoss C0 d a = C0 * d ^ (-a) :=
  rfl

/-- Positivity of `linkPathLoss` when reference path loss `C0` and distance `d` are positive. -/
theorem linkPathLoss_pos {C0 d a : ℝ} (hC0 : 0 < C0) (hd : 0 < d) :
    0 < linkPathLoss C0 d a :=
  mul_pos hC0 (Real.rpow_pos_of_pos hd (-a))

/-- End-to-end cascaded link path loss `ℓ = ℓ₁ ℓ₂` across the BS-zeRIS and zeRIS-UE hops. -/
@[expose]
def endToEndPathLoss (l1 l2 : ℝ) : ℝ :=
  l1 * l2

/-- Definitional unfolding lemma for `endToEndPathLoss`. -/
theorem endToEndPathLoss_def (l1 l2 : ℝ) : endToEndPathLoss l1 l2 = l1 * l2 :=
  rfl

/-- Total antenna gain product `G = G_t G_r` of transmit and receive antenna gains. -/
@[expose]
def totalAntennaGain (Gt Gr : ℝ) : ℝ :=
  Gt * Gr

/-- Definitional unfolding lemma for `totalAntennaGain`. -/
theorem totalAntennaGain_def (Gt Gr : ℝ) : totalAntennaGain Gt Gr = Gt * Gr :=
  rfl

/-- Transmit signal-to-noise ratio `γ_t = P_t / σ²`. -/
@[expose]
noncomputable def transmitSNR (Pt sigma2 : ℝ) : ℝ :=
  Pt / sigma2

/-- Definitional unfolding lemma for `transmitSNR`. -/
theorem transmitSNR_def (Pt sigma2 : ℝ) : transmitSNR Pt sigma2 = Pt / sigma2 :=
  rfl

/-- Cascaded phase residual `φ_i = ω_i + arg(h₁ᵢ) + arg(h₂ᵢ)` at reflecting element `i` under
induced phase-shift vector `omega` and hop channel vectors `h1`, `h2`. -/
@[expose]
noncomputable def phaseResidual {N : ℕ} (omega : Fin N → ℝ) (h1 h2 : Fin N → ℂ)
    (i : Fin N) : ℝ :=
  omega i + Complex.arg (h1 i) + Complex.arg (h2 i)

/-- Definitional unfolding lemma for `phaseResidual`. -/
theorem phaseResidual_def {N : ℕ} (omega : Fin N → ℝ) (h1 h2 : Fin N → ℂ) (i : Fin N) :
    phaseResidual omega h1 h2 i = omega i + Complex.arg (h1 i) + Complex.arg (h2 i) :=
  rfl

/-- Beam-steering phase shift `ω_i = -arg(h₁ᵢ) - arg(h₂ᵢ)` aligning the cascaded BS-zeRIS-UE
link at reflecting element `i`. -/
@[expose]
noncomputable def beamSteeringPhase {N : ℕ} (h1 h2 : Fin N → ℂ) (i : Fin N) : ℝ :=
  -Complex.arg (h1 i) - Complex.arg (h2 i)

/-- Definitional unfolding lemma for `beamSteeringPhase`. -/
theorem beamSteeringPhase_def {N : ℕ} (h1 h2 : Fin N → ℂ) (i : Fin N) :
    beamSteeringPhase h1 h2 i = -Complex.arg (h1 i) - Complex.arg (h2 i) :=
  rfl

/-- Energy-harvesting optimal phase shift `ω_i = -arg(h₁ᵢ)` maximizing incident RF power
combining on the BS-zeRIS hop at reflecting element `i`. -/
@[expose]
noncomputable def ehOptimalPhase {N : ℕ} (h1 : Fin N → ℂ) (i : Fin N) : ℝ :=
  -Complex.arg (h1 i)

/-- Definitional unfolding lemma for `ehOptimalPhase`. -/
theorem ehOptimalPhase_def {N : ℕ} (h1 : Fin N → ℂ) (i : Fin N) :
    ehOptimalPhase h1 i = -Complex.arg (h1 i) :=
  rfl

/-- Beam-steering phase shifts cancel the cascaded channel phase residual at every element. -/
@[simp]
theorem phaseResidual_beamSteeringPhase {N : ℕ} (h1 h2 : Fin N → ℂ) (i : Fin N) :
    phaseResidual (beamSteeringPhase h1 h2) h1 h2 i = 0 := by
  rw [phaseResidual_def, beamSteeringPhase_def]
  ring

/-- Energy-harvesting optimal phase shifts cancel the first-hop channel phase at every element. -/
@[simp]
theorem ehOptimalPhase_add_arg {N : ℕ} (h1 : Fin N → ℂ) (i : Fin N) :
    ehOptimalPhase h1 i + Complex.arg (h1 i) = 0 := by
  rw [ehOptimalPhase_def]
  ring

/-! ### Link Parameters and Admissibility -/

/-- Physical-layer parameters of a point-to-point downlink assisted by a zero-energy
reconfigurable intelligent surface (zeRIS). -/
@[ext]
structure ZeRISLink where
  /-- Number `N` of reflecting elements on the zeRIS. -/
  N : ℕ
  /-- Base station transmit power `P_t` (W). -/
  Pt : ℝ
  /-- Base station transmit antenna gain `G_t` (linear). -/
  Gt : ℝ
  /-- User equipment receive antenna gain `G_r` (linear). -/
  Gr : ℝ
  /-- Additive white Gaussian noise variance `σ²`. -/
  sigma2 : ℝ
  /-- BS-zeRIS hop path loss `ℓ₁`. -/
  l1 : ℝ
  /-- zeRIS-UE hop path loss `ℓ₂`. -/
  l2 : ℝ
  /-- Power consumption `P_e` per active beam-steering reflecting element (W). -/
  Pe : ℝ
  /-- Power consumption `P_circ` of the zeRIS controller circuitry (W). -/
  Pcirc : ℝ
  /-- RF-to-DC energy conversion efficiency `ζ ∈ (0, 1]`. -/
  zeta : ℝ
  /-- Time-slot duration `T` (s). -/
  T : ℝ

/-- Transmit signal-to-noise ratio `γ_t = P_t / σ²` of a `ZeRISLink`. -/
@[expose]
noncomputable def ZeRISLink.snr (link : ZeRISLink) : ℝ :=
  transmitSNR link.Pt link.sigma2

/-- Definitional unfolding lemma for `ZeRISLink.snr`. -/
theorem ZeRISLink.snr_def (link : ZeRISLink) : link.snr = link.Pt / link.sigma2 :=
  rfl

/-- Total end-to-end antenna gain `G = G_t G_r` of a `ZeRISLink`. -/
@[expose]
def ZeRISLink.gain (link : ZeRISLink) : ℝ :=
  totalAntennaGain link.Gt link.Gr

/-- Definitional unfolding lemma for `ZeRISLink.gain`. -/
theorem ZeRISLink.gain_def (link : ZeRISLink) : link.gain = link.Gt * link.Gr :=
  rfl

/-- End-to-end cascaded path loss `ℓ = ℓ₁ ℓ₂` of a `ZeRISLink`. -/
@[expose]
def ZeRISLink.pathLoss (link : ZeRISLink) : ℝ :=
  endToEndPathLoss link.l1 link.l2

/-- Definitional unfolding lemma for `ZeRISLink.pathLoss`. -/
theorem ZeRISLink.pathLoss_def (link : ZeRISLink) : link.pathLoss = link.l1 * link.l2 :=
  rfl

/-- Physical admissibility predicate for a `ZeRISLink`: positive element count, transmit power,
antenna gains, noise variance, hop path losses, positive efficiency in `(0, 1]`, positive slot
duration, and nonnegative circuit/element power consumptions. -/
@[expose]
def AdmissibleLink (link : ZeRISLink) : Prop :=
  0 < link.N ∧ 0 < link.Pt ∧ 0 < link.Gt ∧ 0 < link.Gr ∧ 0 < link.sigma2 ∧
    0 < link.l1 ∧ 0 < link.l2 ∧ 0 ≤ link.Pe ∧ 0 ≤ link.Pcirc ∧
    0 < link.zeta ∧ link.zeta ≤ 1 ∧ 0 < link.T

/-- Definitional unfolding lemma for `AdmissibleLink`. -/
theorem AdmissibleLink_def (link : ZeRISLink) :
    AdmissibleLink link ↔
      0 < link.N ∧ 0 < link.Pt ∧ 0 < link.Gt ∧ 0 < link.Gr ∧ 0 < link.sigma2 ∧
        0 < link.l1 ∧ 0 < link.l2 ∧ 0 ≤ link.Pe ∧ 0 ≤ link.Pcirc ∧
        0 < link.zeta ∧ link.zeta ≤ 1 ∧ 0 < link.T := by
  exact (Iff.rfl : AdmissibleLink link ↔ _)

/-- Positive reflecting-element count `0 < link.N` for an admissible link. -/
theorem AdmissibleLink.N_pos {link : ZeRISLink} (h : AdmissibleLink link) : 0 < link.N :=
  h.1

/-- Positive transmit power `0 < link.Pt` for an admissible link. -/
theorem AdmissibleLink.Pt_pos {link : ZeRISLink} (h : AdmissibleLink link) : 0 < link.Pt :=
  h.2.1

/-- Positive transmit antenna gain `0 < link.Gt` for an admissible link. -/
theorem AdmissibleLink.Gt_pos {link : ZeRISLink} (h : AdmissibleLink link) : 0 < link.Gt :=
  h.2.2.1

/-- Positive receive antenna gain `0 < link.Gr` for an admissible link. -/
theorem AdmissibleLink.Gr_pos {link : ZeRISLink} (h : AdmissibleLink link) : 0 < link.Gr :=
  h.2.2.2.1

/-- Positive noise variance `0 < link.sigma2` for an admissible link. -/
theorem AdmissibleLink.sigma2_pos {link : ZeRISLink} (h : AdmissibleLink link) :
    0 < link.sigma2 :=
  h.2.2.2.2.1

/-- Positive BS-zeRIS hop path loss `0 < link.l1` for an admissible link. -/
theorem AdmissibleLink.l1_pos {link : ZeRISLink} (h : AdmissibleLink link) : 0 < link.l1 :=
  h.2.2.2.2.2.1

/-- Positive zeRIS-UE hop path loss `0 < link.l2` for an admissible link. -/
theorem AdmissibleLink.l2_pos {link : ZeRISLink} (h : AdmissibleLink link) : 0 < link.l2 :=
  h.2.2.2.2.2.2.1

/-- Nonnegative element power consumption `0 ≤ link.Pe` for an admissible link. -/
theorem AdmissibleLink.Pe_nonneg {link : ZeRISLink} (h : AdmissibleLink link) :
    0 ≤ link.Pe :=
  h.2.2.2.2.2.2.2.1

/-- Nonnegative controller power consumption `0 ≤ link.Pcirc` for an admissible link. -/
theorem AdmissibleLink.Pcirc_nonneg {link : ZeRISLink} (h : AdmissibleLink link) :
    0 ≤ link.Pcirc :=
  h.2.2.2.2.2.2.2.2.1

/-- Positive energy conversion efficiency `0 < link.zeta` for an admissible link. -/
theorem AdmissibleLink.zeta_pos {link : ZeRISLink} (h : AdmissibleLink link) :
    0 < link.zeta :=
  h.2.2.2.2.2.2.2.2.2.1

/-- Upper bound `link.zeta ≤ 1` on energy conversion efficiency for an admissible link. -/
theorem AdmissibleLink.zeta_le_one {link : ZeRISLink} (h : AdmissibleLink link) :
    link.zeta ≤ 1 :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- Positive time-slot duration `0 < link.T` for an admissible link. -/
theorem AdmissibleLink.T_pos {link : ZeRISLink} (h : AdmissibleLink link) : 0 < link.T :=
  h.2.2.2.2.2.2.2.2.2.2.2

/-- Positive transmit SNR `0 < link.snr` for an admissible link. -/
theorem AdmissibleLink.snr_pos {link : ZeRISLink} (h : AdmissibleLink link) : 0 < link.snr :=
  div_pos h.Pt_pos h.sigma2_pos

/-- Positive total antenna gain `0 < link.gain` for an admissible link. -/
theorem AdmissibleLink.gain_pos {link : ZeRISLink} (h : AdmissibleLink link) : 0 < link.gain :=
  mul_pos h.Gt_pos h.Gr_pos

/-- Positive end-to-end path loss `0 < link.pathLoss` for an admissible link. -/
theorem AdmissibleLink.pathLoss_pos {link : ZeRISLink} (h : AdmissibleLink link) :
    0 < link.pathLoss :=
  mul_pos h.l1_pos h.l2_pos

/-! ### Harvest-and-Reflect (HaR) Protocols: PS, TS, and ES -/

private theorem norm_sum_ofReal_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ‖∑ i ∈ s, ((f i : ℝ) : ℂ)‖ = ∑ i ∈ s, f i := by
  rw [← Complex.ofReal_sum, Complex.norm_of_nonneg (Finset.sum_nonneg hf)]

/-- Instantaneous achievable rate `R_PS` (bit/s/Hz) under Power Splitting (PS) with splitting
factor `rho` and beam-steering phase alignment across all `N` elements. -/
@[expose]
noncomputable def psRate (link : ZeRISLink) (rho : ℝ) (h1 h2 : Fin link.N → ℂ) : ℝ :=
  Real.logb 2 (1 + link.snr * link.gain * link.pathLoss * (1 - rho) *
    ‖∑ i : Fin link.N, ((‖h1 i‖ * ‖h2 i‖ : ℝ) : ℂ)‖ ^ 2)

/-- Definitional unfolding lemma for `psRate`. -/
theorem psRate_def (link : ZeRISLink) (rho : ℝ) (h1 h2 : Fin link.N → ℂ) :
    psRate link rho h1 h2 =
      Real.logb 2 (1 + link.snr * link.gain * link.pathLoss * (1 - rho) *
        ‖∑ i : Fin link.N, ((‖h1 i‖ * ‖h2 i‖ : ℝ) : ℂ)‖ ^ 2) :=
  rfl

/-- Simplification of `psRate` replacing the complex modulus of the nonnegative sum of channel
amplitude products with the real sum `∑ i, ‖h1 i‖ * ‖h2 i‖`. -/
theorem psRate_eq_logb_sum (link : ZeRISLink) (rho : ℝ) (h1 h2 : Fin link.N → ℂ) :
    psRate link rho h1 h2 =
      Real.logb 2 (1 + link.snr * link.gain * link.pathLoss * (1 - rho) *
        (∑ i : Fin link.N, ‖h1 i‖ * ‖h2 i‖) ^ 2) := by
  rw [psRate_def link, norm_sum_ofReal_of_nonneg Finset.univ (fun i ↦ ‖h1 i‖ * ‖h2 i‖)
    (fun i _ ↦ mul_nonneg (norm_nonneg (h1 i)) (norm_nonneg (h2 i)))]

/-- Required operating energy `E_PS = T (N P_e + P_circ)` under Power Splitting (PS), where all
`N` elements participate simultaneously in beam-steering and energy absorption. -/
@[expose]
def psEnergyReq (link : ZeRISLink) : ℝ :=
  link.T * ((link.N : ℝ) * link.Pe + link.Pcirc)

/-- Definitional unfolding lemma for `psEnergyReq`. -/
theorem psEnergyReq_def (link : ZeRISLink) :
    psEnergyReq link = link.T * ((link.N : ℝ) * link.Pe + link.Pcirc) :=
  rfl

/-- Harvested energy `Q_PS` under Power Splitting (PS) for an arbitrary element phase-shift
profile `omega`. -/
@[expose]
noncomputable def psEnergyHarvestedGen (link : ZeRISLink) (rho : ℝ)
    (omega : Fin link.N → ℝ) (h1 : Fin link.N → ℂ) : ℝ :=
  link.T * rho * link.zeta * link.Pt * link.Gt * link.l1 *
    ‖∑ i : Fin link.N, ((‖h1 i‖ : ℝ) : ℂ) *
      Complex.exp (((omega i + Complex.arg (h1 i) : ℝ) : ℂ) * Complex.I)‖ ^ 2

/-- Definitional unfolding lemma for `psEnergyHarvestedGen`. -/
theorem psEnergyHarvestedGen_def (link : ZeRISLink) (rho : ℝ)
    (omega : Fin link.N → ℝ) (h1 : Fin link.N → ℂ) :
    psEnergyHarvestedGen link rho omega h1 =
      link.T * rho * link.zeta * link.Pt * link.Gt * link.l1 *
        ‖∑ i : Fin link.N, ((‖h1 i‖ : ℝ) : ℂ) *
          Complex.exp (((omega i + Complex.arg (h1 i) : ℝ) : ℂ) * Complex.I)‖ ^ 2 :=
  rfl

/-- Harvested energy `Q_PS` under Power Splitting (PS) when the zeRIS is configured for
beam-steering (`ω_i = -arg(h₁ᵢ) - arg(h₂ᵢ)`). -/
@[expose]
noncomputable def psEnergyHarvested (link : ZeRISLink) (rho : ℝ)
    (h1 h2 : Fin link.N → ℂ) : ℝ :=
  link.T * rho * link.zeta * link.Pt * link.Gt * link.l1 *
    ‖∑ i : Fin link.N, ((‖h1 i‖ : ℝ) : ℂ) *
      Complex.exp (((Complex.arg (h2 i) : ℝ) : ℂ) * Complex.I)‖ ^ 2

/-- Definitional unfolding lemma for `psEnergyHarvested`. -/
theorem psEnergyHarvested_def (link : ZeRISLink) (rho : ℝ)
    (h1 h2 : Fin link.N → ℂ) :
    psEnergyHarvested link rho h1 h2 =
      link.T * rho * link.zeta * link.Pt * link.Gt * link.l1 *
        ‖∑ i : Fin link.N, ((‖h1 i‖ : ℝ) : ℂ) *
          Complex.exp (((Complex.arg (h2 i) : ℝ) : ℂ) * Complex.I)‖ ^ 2 :=
  rfl

/-- Evaluating general PS harvested energy `psEnergyHarvestedGen` at `beamSteeringPhase h1 h2`
yields `psEnergyHarvested link rho h1 h2` via complex conjugation of the phasor sum. -/
theorem psEnergyHarvestedGen_beamSteering (link : ZeRISLink) (rho : ℝ)
    (h1 h2 : Fin link.N → ℂ) :
    psEnergyHarvestedGen link rho (beamSteeringPhase h1 h2) h1 =
      psEnergyHarvested link rho h1 h2 := by
  rw [psEnergyHarvestedGen_def, psEnergyHarvested_def]
  congr 2
  have hconj :
      (∑ i : Fin link.N, ((‖h1 i‖ : ℝ) : ℂ) *
        Complex.exp (((beamSteeringPhase h1 h2 i + Complex.arg (h1 i) : ℝ) : ℂ) * Complex.I)) =
      star (∑ i : Fin link.N, ((‖h1 i‖ : ℝ) : ℂ) *
        Complex.exp (((Complex.arg (h2 i) : ℝ) : ℂ) * Complex.I)) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hphase : beamSteeringPhase h1 h2 i + Complex.arg (h1 i) = -Complex.arg (h2 i) := by
      simp [beamSteeringPhase]
      ring
    rw [hphase, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [mul_comm]
  rw [hconj, norm_star]

/-- Evaluating general PS harvested energy at `ehOptimalPhase h1` gives
`T ρ ζ P_t G_t ℓ₁ (∑ i, ‖h₁ᵢ‖)²`, which upper-bounds `psEnergyHarvestedGen` for every phase
profile `omega` whenever the multiplicative prefactors are nonnegative. -/
theorem psEnergyHarvestedGen_ehOptimal_max (link : ZeRISLink) (rho : ℝ)
    (h1 : Fin link.N → ℂ) (hT : 0 ≤ link.T) (hrho : 0 ≤ rho) (hzeta : 0 ≤ link.zeta)
    (hPt : 0 ≤ link.Pt) (hGt : 0 ≤ link.Gt) (hl1 : 0 ≤ link.l1) :
    psEnergyHarvestedGen link rho (ehOptimalPhase h1) h1 =
      link.T * rho * link.zeta * link.Pt * link.Gt * link.l1 *
        (∑ i : Fin link.N, ‖h1 i‖) ^ 2 ∧
    ∀ omega : Fin link.N → ℝ,
      psEnergyHarvestedGen link rho omega h1 ≤
        psEnergyHarvestedGen link rho (ehOptimalPhase h1) h1 := by
  have heq :
      psEnergyHarvestedGen link rho (ehOptimalPhase h1) h1 =
        link.T * rho * link.zeta * link.Pt * link.Gt * link.l1 *
          (∑ i : Fin link.N, ‖h1 i‖) ^ 2 := by
    rw [psEnergyHarvestedGen_def]
    have hsum :
        (∑ i : Fin link.N, ((‖h1 i‖ : ℝ) : ℂ) *
          Complex.exp (((ehOptimalPhase h1 i + Complex.arg (h1 i) : ℝ) : ℂ) * Complex.I)) =
        ∑ i : Fin link.N, ((‖h1 i‖ : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hsum, norm_sum_ofReal_of_nonneg Finset.univ (fun i ↦ ‖h1 i‖)
      (fun i _ ↦ norm_nonneg (h1 i))]
  refine ⟨heq, fun omega ↦ ?_⟩
  rw [heq, psEnergyHarvestedGen_def]
  have hpref : 0 ≤ link.T * rho * link.zeta * link.Pt * link.Gt * link.l1 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hT hrho) hzeta) hPt) hGt) hl1
  refine mul_le_mul_of_nonneg_left ?_ hpref
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  calc
    ‖∑ i : Fin link.N, ((‖h1 i‖ : ℝ) : ℂ) *
        Complex.exp (((omega i + Complex.arg (h1 i) : ℝ) : ℂ) * Complex.I)‖
      ≤ ∑ i : Fin link.N, ‖((‖h1 i‖ : ℝ) : ℂ) *
          Complex.exp (((omega i + Complex.arg (h1 i) : ℝ) : ℂ) * Complex.I)‖ :=
        norm_sum_le _ _
    _ = ∑ i : Fin link.N, ‖h1 i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, Complex.norm_of_nonneg (norm_nonneg (h1 i)),
          Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Instantaneous achievable rate `R_TS` (bit/s/Hz) under Time Switching (TS) with energy
harvesting time fraction `tau`. -/
@[expose]
noncomputable def tsRate (link : ZeRISLink) (tau : ℝ) (h1 h2 : Fin link.N → ℂ) : ℝ :=
  (1 - tau) * Real.logb 2 (1 + link.snr * link.gain * link.pathLoss *
    ‖∑ i : Fin link.N, ((‖h1 i‖ * ‖h2 i‖ : ℝ) : ℂ)‖ ^ 2)

/-- Definitional unfolding lemma for `tsRate`. -/
theorem tsRate_def (link : ZeRISLink) (tau : ℝ) (h1 h2 : Fin link.N → ℂ) :
    tsRate link tau h1 h2 =
      (1 - tau) * Real.logb 2 (1 + link.snr * link.gain * link.pathLoss *
        ‖∑ i : Fin link.N, ((‖h1 i‖ * ‖h2 i‖ : ℝ) : ℂ)‖ ^ 2) :=
  rfl

/-- Simplification of `tsRate` using the real sum `∑ i, ‖h1 i‖ * ‖h2 i‖`. -/
theorem tsRate_eq_logb_sum (link : ZeRISLink) (tau : ℝ) (h1 h2 : Fin link.N → ℂ) :
    tsRate link tau h1 h2 =
      (1 - tau) * Real.logb 2 (1 + link.snr * link.gain * link.pathLoss *
        (∑ i : Fin link.N, ‖h1 i‖ * ‖h2 i‖) ^ 2) := by
  rw [tsRate_def link, norm_sum_ofReal_of_nonneg Finset.univ (fun i ↦ ‖h1 i‖ * ‖h2 i‖)
    (fun i _ ↦ mul_nonneg (norm_nonneg (h1 i)) (norm_nonneg (h2 i)))]

/-- Required operating energy `E_TS = T ((1 - τ) N P_e + P_circ)` under Time Switching (TS). -/
@[expose]
def tsEnergyReq (link : ZeRISLink) (tau : ℝ) : ℝ :=
  link.T * ((1 - tau) * (link.N : ℝ) * link.Pe + link.Pcirc)

/-- Definitional unfolding lemma for `tsEnergyReq`. -/
theorem tsEnergyReq_def (link : ZeRISLink) (tau : ℝ) :
    tsEnergyReq link tau = link.T * ((1 - tau) * (link.N : ℝ) * link.Pe + link.Pcirc) :=
  rfl

/-- Harvested energy `Q_TS` under Time Switching (TS) with energy-harvesting phase configuration
`ω_i = -arg(h₁ᵢ)` during the fraction `τ T`. -/
@[expose]
noncomputable def tsEnergyHarvested (link : ZeRISLink) (tau : ℝ) (h1 : Fin link.N → ℂ) : ℝ :=
  link.T * (tau * link.zeta * link.Pt * link.Gt * link.l1 *
    ‖∑ i : Fin link.N, ((‖h1 i‖ : ℝ) : ℂ)‖ ^ 2)

/-- Definitional unfolding lemma for `tsEnergyHarvested`. -/
theorem tsEnergyHarvested_def (link : ZeRISLink) (tau : ℝ) (h1 : Fin link.N → ℂ) :
    tsEnergyHarvested link tau h1 =
      link.T * (tau * link.zeta * link.Pt * link.Gt * link.l1 *
        ‖∑ i : Fin link.N, ((‖h1 i‖ : ℝ) : ℂ)‖ ^ 2) :=
  rfl

/-- Simplification of `tsEnergyHarvested` using the real sum `∑ i, ‖h1 i‖`. -/
theorem tsEnergyHarvested_eq_sum (link : ZeRISLink) (tau : ℝ) (h1 : Fin link.N → ℂ) :
    tsEnergyHarvested link tau h1 =
      link.T * (tau * link.zeta * link.Pt * link.Gt * link.l1 *
        (∑ i : Fin link.N, ‖h1 i‖) ^ 2) := by
  rw [tsEnergyHarvested_def link, norm_sum_ofReal_of_nonneg Finset.univ (fun i ↦ ‖h1 i‖)
    (fun i _ ↦ norm_nonneg (h1 i))]

/-- Instantaneous achievable rate `R_ES = B log₂(1 + γ_t G ℓ |∑_{i ≥ N₁} |h₁ᵢ| |h₂ᵢ||²)` under
Element Splitting (ES) with bandwidth `B` (Hz), where the first `N1` elements harvest energy and
the remaining elements (`N1 ≤ i.1`) perform beam-steering. -/
@[expose]
noncomputable def esRate (link : ZeRISLink) (B : ℝ) (N1 : ℕ) (h1 h2 : Fin link.N → ℂ) : ℝ :=
  B * Real.logb 2 (1 + link.snr * link.gain * link.pathLoss *
    ‖∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ N1 ≤ i.1),
      ((‖h1 i‖ * ‖h2 i‖ : ℝ) : ℂ)‖ ^ 2)

/-- Definitional unfolding lemma for `esRate`. -/
theorem esRate_def (link : ZeRISLink) (B : ℝ) (N1 : ℕ) (h1 h2 : Fin link.N → ℂ) :
    esRate link B N1 h1 h2 =
      B * Real.logb 2 (1 + link.snr * link.gain * link.pathLoss *
        ‖∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ N1 ≤ i.1),
          ((‖h1 i‖ * ‖h2 i‖ : ℝ) : ℂ)‖ ^ 2) :=
  rfl

/-- Simplification of `esRate` using the filtered real sum over reflecting elements
`N1 ≤ i.1`. -/
theorem esRate_eq_logb_sum (link : ZeRISLink) (B : ℝ) (N1 : ℕ) (h1 h2 : Fin link.N → ℂ) :
    esRate link B N1 h1 h2 =
      B * Real.logb 2 (1 + link.snr * link.gain * link.pathLoss *
        (∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ N1 ≤ i.1),
          ‖h1 i‖ * ‖h2 i‖) ^ 2) := by
  rw [esRate_def, norm_sum_ofReal_of_nonneg
    (Finset.univ.filter (fun i : Fin link.N ↦ N1 ≤ i.1))
    (fun i ↦ ‖h1 i‖ * ‖h2 i‖)
    (fun i _ ↦ mul_nonneg (norm_nonneg (h1 i)) (norm_nonneg (h2 i)))]

/-- Required operating energy `E_ES = T (N₂ P_e + P_circ)` under Element Splitting (ES) when `N2`
elements are configured for beam-steering. -/
@[expose]
def esEnergyReq (link : ZeRISLink) (N2 : ℕ) : ℝ :=
  link.T * ((N2 : ℝ) * link.Pe + link.Pcirc)

/-- Definitional unfolding lemma for `esEnergyReq`. -/
theorem esEnergyReq_def (link : ZeRISLink) (N2 : ℕ) :
    esEnergyReq link N2 = link.T * ((N2 : ℝ) * link.Pe + link.Pcirc) :=
  rfl

/-- Harvested energy `Q_ES` under Element Splitting (ES), summing over the `N1` absorbing
elements (`i.1 < N1`) configured with `ω_i = -arg(h₁ᵢ)`. -/
@[expose]
noncomputable def esEnergyHarvested (link : ZeRISLink) (N1 : ℕ) (h1 : Fin link.N → ℂ) : ℝ :=
  link.T * link.zeta * link.Pt * link.Gt * link.l1 *
    ‖∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ i.1 < N1),
      ((‖h1 i‖ : ℝ) : ℂ)‖ ^ 2

/-- Definitional unfolding lemma for `esEnergyHarvested`. -/
theorem esEnergyHarvested_def (link : ZeRISLink) (N1 : ℕ) (h1 : Fin link.N → ℂ) :
    esEnergyHarvested link N1 h1 =
      link.T * link.zeta * link.Pt * link.Gt * link.l1 *
        ‖∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ i.1 < N1),
          ((‖h1 i‖ : ℝ) : ℂ)‖ ^ 2 :=
  rfl

/-- Simplification of `esEnergyHarvested` using the filtered real sum over absorbing elements
`i.1 < N1`. -/
theorem esEnergyHarvested_eq_sum (link : ZeRISLink) (N1 : ℕ) (h1 : Fin link.N → ℂ) :
    esEnergyHarvested link N1 h1 =
      link.T * link.zeta * link.Pt * link.Gt * link.l1 *
        (∑ i ∈ Finset.univ.filter (fun i : Fin link.N ↦ i.1 < N1), ‖h1 i‖) ^ 2 := by
  rw [esEnergyHarvested_def, norm_sum_ofReal_of_nonneg
    (Finset.univ.filter (fun i : Fin link.N ↦ i.1 < N1))
    (fun i ↦ ‖h1 i‖)
    (fun i _ ↦ norm_nonneg (h1 i))]

/-! ### Joint Outage Probability and Network Energy Efficiency -/

/-- Joint energy-data rate outage probability `P_{q₁}^{q₂} = Pr(Q ≤ E ∪ R ≤ R_thr)` for
harvested energy `Q`, required energy `E`, instantaneous rate `R`, and target rate `Rthr`. -/
@[expose]
noncomputable def jointOutageProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Q E R : Ω → ℝ) (Rthr : ℝ) : ℝ :=
  P.real {ω | Q ω ≤ E ω ∨ R ω ≤ Rthr}

/-- Definitional unfolding lemma for `jointOutageProb`. -/
theorem jointOutageProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Q E R : Ω → ℝ) (Rthr : ℝ) :
    jointOutageProb P Q E R Rthr = P.real {ω | Q ω ≤ E ω ∨ R ω ≤ Rthr} :=
  rfl

/-- Joint energy-data rate outage probability is always nonnegative. -/
theorem jointOutageProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Q E R : Ω → ℝ) (Rthr : ℝ) :
    0 ≤ jointOutageProb P Q E R Rthr :=
  MeasureTheory.measureReal_nonneg

/-- Joint energy-data rate outage probability is at most `1` under any probability measure. -/
theorem jointOutageProb_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (Q E R : Ω → ℝ) (Rthr : ℝ) :
    jointOutageProb P Q E R Rthr ≤ 1 :=
  MeasureTheory.measureReal_le_one

/-- Network energy efficiency `ℰ = (R_thr / P_t) (1 - P_out)` (bit/J/Hz) for transmit power
`Pt`, target rate `Rthr`, and joint outage probability `Pout`. -/
@[expose]
noncomputable def energyEfficiency (Pt Rthr Pout : ℝ) : ℝ :=
  (Rthr / Pt) * (1 - Pout)

/-- Definitional unfolding lemma for `energyEfficiency`. -/
theorem energyEfficiency_def (Pt Rthr Pout : ℝ) :
    energyEfficiency Pt Rthr Pout = (Rthr / Pt) * (1 - Pout) :=
  rfl

/-- Energy efficiency is nonnegative when `0 ≤ Pt`, `0 ≤ Rthr`, and `Pout ≤ 1`. -/
theorem energyEfficiency_nonneg {Pt Rthr Pout : ℝ} (hPt : 0 ≤ Pt) (hRthr : 0 ≤ Rthr)
    (hPout : Pout ≤ 1) :
    0 ≤ energyEfficiency Pt Rthr Pout :=
  mul_nonneg (div_nonneg hRthr hPt) (sub_nonneg.mpr hPout)

/-- Energy efficiency is upper-bounded by `Rthr / Pt` when `0 ≤ Pt`, `0 ≤ Rthr`, and
`0 ≤ Pout`. -/
theorem energyEfficiency_le {Pt Rthr Pout : ℝ} (hPt : 0 ≤ Pt) (hRthr : 0 ≤ Rthr)
    (hPout : 0 ≤ Pout) :
    energyEfficiency Pt Rthr Pout ≤ Rthr / Pt :=
  mul_le_of_le_one_right (div_nonneg hRthr hPt) (sub_le_self 1 hPout)

/-- Energy efficiency is antitone (non-increasing) in the joint outage probability `Pout` when
`0 ≤ Pt` and `0 ≤ Rthr`. -/
theorem energyEfficiency_anti_outage {Pt Rthr Pout1 Pout2 : ℝ} (hPt : 0 ≤ Pt)
    (hRthr : 0 ≤ Rthr) (hPout : Pout1 ≤ Pout2) :
    energyEfficiency Pt Rthr Pout2 ≤ energyEfficiency Pt Rthr Pout1 :=
  mul_le_mul_of_nonneg_left (sub_le_sub_left hPout 1) (div_nonneg hRthr hPt)

/-! ### Benchmark Simulation Link Configurations -/

/-- BS-side zeRIS benchmark link configuration (`N = 275`, `d₁ = 20 m` LoS hop with path-loss
exponent `2`, `d₂ = 40 m` fading hop with path-loss exponent `2.5`, `C₀ = -30 dB`, `P_t = 0.5 W`,
`G_t = 4 dB`, `G_r = 0 dB`, `σ² = -100 dB`, `P_e = 2 μW`, `P_circ = 50 mW`, `ζ = 0.65`,
`T = 1 s`). -/
@[expose]
noncomputable def table1BSLink : ZeRISLink where
  N := 275
  Pt := (1 : ℝ) / 2
  Gt := (10 : ℝ) ^ ((4 : ℝ) / 10)
  Gr := 1
  sigma2 := (10 : ℝ) ^ (-10 : ℤ)
  l1 := linkPathLoss ((10 : ℝ) ^ (-3 : ℤ)) 20 2
  l2 := linkPathLoss ((10 : ℝ) ^ (-3 : ℤ)) 40 (5 / 2)
  Pe := 2 * (10 : ℝ) ^ (-6 : ℤ)
  Pcirc := 50 * (10 : ℝ) ^ (-3 : ℤ)
  zeta := (65 : ℝ) / 100
  T := 1

/-- Definitional unfolding lemma for `table1BSLink`. -/
theorem table1BSLink_def :
    table1BSLink =
      { N := 275, Pt := (1 : ℝ) / 2, Gt := (10 : ℝ) ^ ((4 : ℝ) / 10), Gr := 1,
        sigma2 := (10 : ℝ) ^ (-10 : ℤ),
        l1 := linkPathLoss ((10 : ℝ) ^ (-3 : ℤ)) 20 2,
        l2 := linkPathLoss ((10 : ℝ) ^ (-3 : ℤ)) 40 (5 / 2),
        Pe := 2 * (10 : ℝ) ^ (-6 : ℤ), Pcirc := 50 * (10 : ℝ) ^ (-3 : ℤ),
        zeta := (65 : ℝ) / 100, T := 1 } :=
  rfl

/-- UE-side zeRIS benchmark link configuration (`N = 1100`, `d₁ = 40 m` fading hop with path-loss
exponent `2.5`, `d₂ = 20 m` LoS hop with path-loss exponent `2`, `C₀ = -30 dB`, `P_t = 0.5 W`,
`G_t = 4 dB`, `G_r = 0 dB`, `σ² = -100 dB`, `P_e = 2 μW`, `P_circ = 50 mW`, `ζ = 0.65`,
`T = 1 s`). -/
@[expose]
noncomputable def table1UELink : ZeRISLink where
  N := 1100
  Pt := (1 : ℝ) / 2
  Gt := (10 : ℝ) ^ ((4 : ℝ) / 10)
  Gr := 1
  sigma2 := (10 : ℝ) ^ (-10 : ℤ)
  l1 := linkPathLoss ((10 : ℝ) ^ (-3 : ℤ)) 40 (5 / 2)
  l2 := linkPathLoss ((10 : ℝ) ^ (-3 : ℤ)) 20 2
  Pe := 2 * (10 : ℝ) ^ (-6 : ℤ)
  Pcirc := 50 * (10 : ℝ) ^ (-3 : ℤ)
  zeta := (65 : ℝ) / 100
  T := 1

/-- Definitional unfolding lemma for `table1UELink`. -/
theorem table1UELink_def :
    table1UELink =
      { N := 1100, Pt := (1 : ℝ) / 2, Gt := (10 : ℝ) ^ ((4 : ℝ) / 10), Gr := 1,
        sigma2 := (10 : ℝ) ^ (-10 : ℤ),
        l1 := linkPathLoss ((10 : ℝ) ^ (-3 : ℤ)) 40 (5 / 2),
        l2 := linkPathLoss ((10 : ℝ) ^ (-3 : ℤ)) 20 2,
        Pe := 2 * (10 : ℝ) ^ (-6 : ℤ), Pcirc := 50 * (10 : ℝ) ^ (-3 : ℤ),
        zeta := (65 : ℝ) / 100, T := 1 } :=
  rfl

/-- The BS-side zeRIS benchmark link configuration satisfies `AdmissibleLink`. -/
theorem admissibleLink_table1BSLink : AdmissibleLink table1BSLink := by
  refine ⟨by norm_num [table1BSLink], by norm_num [table1BSLink], ?_, by norm_num [table1BSLink],
    by norm_num [table1BSLink], ?_, ?_, by norm_num [table1BSLink], by norm_num [table1BSLink],
    by norm_num [table1BSLink], by norm_num [table1BSLink], by norm_num [table1BSLink]⟩
  · exact Real.rpow_pos_of_pos (by norm_num) _
  · exact linkPathLoss_pos (by norm_num) (by norm_num)
  · exact linkPathLoss_pos (by norm_num) (by norm_num)

/-- The UE-side zeRIS benchmark link configuration satisfies `AdmissibleLink`. -/
theorem admissibleLink_table1UELink : AdmissibleLink table1UELink := by
  refine ⟨by norm_num [table1UELink], by norm_num [table1UELink], ?_, by norm_num [table1UELink],
    by norm_num [table1UELink], ?_, ?_, by norm_num [table1UELink], by norm_num [table1UELink],
    by norm_num [table1UELink], by norm_num [table1UELink], by norm_num [table1UELink]⟩
  · exact Real.rpow_pos_of_pos (by norm_num) _
  · exact linkPathLoss_pos (by norm_num) (by norm_num)
  · exact linkPathLoss_pos (by norm_num) (by norm_num)

end Papers.arxiv_2305_07686
