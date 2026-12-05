module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Petrov, Josep Miquel Jornet, Arjun
   Singh, "Near-field 6G Networks: Why Mobile Terahertz Communications MUST Operate in the Near
   Field", arXiv:2308.04418 (v1), https://arxiv.org/abs/2308.04418v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.RadioPropagation.Decibel
public import PaperLib.InformationTheory.ChannelCapacity.RadioPropagation.SlantPath
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Far-Field and Link-Budget System Model for Terahertz Square Antenna Arrays

This module defines the geometric and radio-propagation model for a line-of-sight point-to-point
terahertz (THz) communication link between two aligned broadside planar square antenna arrays,
building on the canonical `RadioPropagation` definitions (`wavelength`, `apertureGain`,
`friisReceivedWatts`, `thermalNoiseWatts`, `toDecibel`, `fromDecibel`, `amplitudeToDecibel`,
`dBmToWatts`) and `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `Papers.arxiv_2308_04418.txArray`, `Papers.arxiv_2308_04418.rxArray`: coaxial broadside
  square aperture sets in `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2308_04418.arrayDiagonal`, `Papers.arxiv_2308_04418.transverseHalfSum`:
  diagonal length $\sqrt{2} D$ and maximum transverse offset $(D_1 + D_2) / \sqrt{2}$.
- `Papers.arxiv_2308_04418.singleArrayFraunhoferDist`,
  `Papers.arxiv_2308_04418.exactTwoArrayFraunhoferDist`,
  `Papers.arxiv_2308_04418.twoArrayFraunhoferDist`: classical and two-array Fraunhofer
  far-field thresholds.
- `Papers.arxiv_2308_04418.farFieldCondition`, `Papers.arxiv_2308_04418.squareArrayGain`,
  `Papers.arxiv_2308_04418.farFieldSNR`, `Papers.arxiv_2308_04418.snrCondition`: the
  far-field distance constraint (Condition 1) and Friis link-budget SNR constraint (Condition 2).
- `Papers.arxiv_2308_04418.generalMaxBandwidth`,
  `Papers.arxiv_2308_04418.stationaryMaxBandwidth`, `Papers.arxiv_2308_04418.fixedRxQ`,
  `Papers.arxiv_2308_04418.fixedRxMaxBandwidth`, `Papers.arxiv_2308_04418.mobilityPenalty`,
  `Papers.arxiv_2308_04418.antennaAsymmetryPenalty`,
  `Papers.arxiv_2308_04418.mobileMaxBandwidth`,
  `Papers.arxiv_2308_04418.requiredTxPowerDBm`: closed-form stationary, fixed-UE, and mobile
  bandwidth limits and required transmit power in $\mathrm{dBm}$.

## Source correspondence

- `mobile_near_field_theory_43_arxiv.tex` (`arXiv:2308.04418v1`):
  - Section `\ref{sec:system_model}` and Figure `\ref{fig:setup}`: system setup, $\lambda = c/f$,
    $M = d_{\max}/d_{\min}$, $L = D_1/D_2$.
  - Equations `\eqref{eq:d_f_arrays}`, `\eqref{eq:condition1}`, `\eqref{eq:condition2_orig}`,
    `\eqref{eq:condition2}`, `\eqref{eq:bw_general}`, `\eqref{eq:bw_final_stationary}`,
    `\eqref{eq:bw_final_mobile_fixed_D2}`, `\eqref{eq:bw_final_mobile_ineq}`,
    `\eqref{eq:bw_final_mobile}`, `\eqref{eq:p_Tx_final_mobile}`.
  - Appendix `\ref{app:fraunhofer_distance_array}` and Figure `\ref{fig:app_a_1}`:
    `txArray`, `rxArray`, `arrayDiagonal`, `transverseHalfSum`, `exactTwoArrayFraunhoferDist`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_04418

open PaperLib

/-! ### 3D Square Antenna Arrays and Fraunhofer Distances -/

/-- Centered broadside transmit square antenna array of side length `D₁` lying in the plane
`x₂ = 0` in `EuclideanSpace ℝ (Fin 3)`. -/
def txArray (D₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| ≤ D₁ / 2 ∧ |p 1| ≤ D₁ / 2 ∧ p 2 = 0}

/-- Definitional unfolding of `txArray`. -/
theorem txArray_def (D₁ : ℝ) :
    txArray D₁ = {p : EuclideanSpace ℝ (Fin 3) | |p 0| ≤ D₁ / 2 ∧ |p 1| ≤ D₁ / 2 ∧ p 2 = 0} :=
  rfl

/-- Membership characterization for `txArray`. -/
@[simp]
theorem mem_txArray_iff {D₁ : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ txArray D₁ ↔ |p 0| ≤ D₁ / 2 ∧ |p 1| ≤ D₁ / 2 ∧ p 2 = 0 :=
  Iff.rfl

/-- Centered broadside receive square antenna array of side length `D₂` lying in the parallel
plane `x₂ = d` in `EuclideanSpace ℝ (Fin 3)`. -/
def rxArray (D₂ d : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | |q 0| ≤ D₂ / 2 ∧ |q 1| ≤ D₂ / 2 ∧ q 2 = d}

/-- Definitional unfolding of `rxArray`. -/
theorem rxArray_def (D₂ d : ℝ) :
    rxArray D₂ d = {q : EuclideanSpace ℝ (Fin 3) | |q 0| ≤ D₂ / 2 ∧ |q 1| ≤ D₂ / 2 ∧ q 2 = d} :=
  rfl

/-- Membership characterization for `rxArray`. -/
@[simp]
theorem mem_rxArray_iff {D₂ d : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ rxArray D₂ d ↔ |q 0| ≤ D₂ / 2 ∧ |q 1| ≤ D₂ / 2 ∧ q 2 = d :=
  Iff.rfl

/-- Diagonal length $D^{(r)} = \sqrt{2} D$ of a $D \times D$ square antenna array. -/
noncomputable def arrayDiagonal (D : ℝ) : ℝ := Real.sqrt 2 * D

/-- Definitional unfolding of `arrayDiagonal`. -/
theorem arrayDiagonal_def (D : ℝ) : arrayDiagonal D = Real.sqrt 2 * D := rfl

@[simp]
theorem arrayDiagonal_zero : arrayDiagonal 0 = 0 := by
  simp [arrayDiagonal_def]

/-- Half-sum of array diagonals $(D_1^{(r)} + D_2^{(r)}) / 2 = (D_1 + D_2) / \sqrt{2}$, giving
the maximum transverse coordinate displacement along each in-plane axis combined. -/
noncomputable def transverseHalfSum (D₁ D₂ : ℝ) : ℝ := (D₁ + D₂) / Real.sqrt 2

/-- Definitional unfolding of `transverseHalfSum`. -/
theorem transverseHalfSum_def (D₁ D₂ : ℝ) :
    transverseHalfSum D₁ D₂ = (D₁ + D₂) / Real.sqrt 2 := rfl

/-- Equality between `(arrayDiagonal D₁ + arrayDiagonal D₂) / 2` and
`transverseHalfSum D₁ D₂`. -/
theorem arrayDiagonal_add_div_two (D₁ D₂ : ℝ) :
    (arrayDiagonal D₁ + arrayDiagonal D₂) / 2 = transverseHalfSum D₁ D₂ := by
  rw [arrayDiagonal_def, arrayDiagonal_def, transverseHalfSum_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  rw [h2]
  ring

/-- Squared transverse displacement `transverseHalfSum D₁ D₂ ^ 2 = (D₁ + D₂) ^ 2 / 2`. -/
theorem transverseHalfSum_sq (D₁ D₂ : ℝ) :
    transverseHalfSum D₁ D₂ ^ 2 = (D₁ + D₂) ^ 2 / 2 := by
  rw [transverseHalfSum_def, div_pow, Real.sq_sqrt (by norm_num)]

/-- Classical single-aperture Fraunhofer distance $d_{\mathrm{F}} = 2 D^2 / \lambda$. -/
noncomputable def singleArrayFraunhoferDist (D lam : ℝ) : ℝ := 2 * D ^ 2 / lam

/-- Definitional unfolding of `singleArrayFraunhoferDist`. -/
theorem singleArrayFraunhoferDist_def (D lam : ℝ) :
    singleArrayFraunhoferDist D lam = 2 * D ^ 2 / lam := rfl

/-- Exact $\pi/8$ phase-discrepancy separation threshold
$4 (D_1 + D_2)^2 / \lambda - \lambda / 32$ solving
$(d + \lambda/16)^2 = d^2 + (D_1 + D_2)^2 / 2$. -/
noncomputable def exactTwoArrayFraunhoferDist (D₁ D₂ lam : ℝ) : ℝ :=
  4 * (D₁ + D₂) ^ 2 / lam - lam / 32

/-- Definitional unfolding of `exactTwoArrayFraunhoferDist`. -/
theorem exactTwoArrayFraunhoferDist_def (D₁ D₂ lam : ℝ) :
    exactTwoArrayFraunhoferDist D₁ D₂ lam = 4 * (D₁ + D₂) ^ 2 / lam - lam / 32 := rfl

/-- Two-array Fraunhofer far-field distance $d_{\mathrm{F}} = 4 (D_1 + D_2)^2 / \lambda$. -/
noncomputable def twoArrayFraunhoferDist (D₁ D₂ lam : ℝ) : ℝ := 4 * (D₁ + D₂) ^ 2 / lam

/-- Definitional unfolding of `twoArrayFraunhoferDist`. -/
theorem twoArrayFraunhoferDist_def (D₁ D₂ lam : ℝ) :
    twoArrayFraunhoferDist D₁ D₂ lam = 4 * (D₁ + D₂) ^ 2 / lam := rfl

/-! ### Far-Field and Link-Budget Constraints -/

/-- Exclusive far-field operation constraint: the minimal communication separation `dMin`
satisfies $d_{\min} \ge d_{\mathrm{F}} = 4 (D_1 + D_2)^2 / \lambda$. -/
def farFieldCondition (D₁ D₂ lam dMin : ℝ) : Prop :=
  twoArrayFraunhoferDist D₁ D₂ lam ≤ dMin

/-- Definitional unfolding of `farFieldCondition`. -/
theorem farFieldCondition_def (D₁ D₂ lam dMin : ℝ) :
    farFieldCondition D₁ D₂ lam dMin ↔ twoArrayFraunhoferDist D₁ D₂ lam ≤ dMin :=
  Iff.rfl

/-- Linear antenna gain $G = 4 \pi D^2 / \lambda^2$ of a $D \times D$ square aperture at speed
`c` and carrier frequency `fc`, instantiated via `RadioPropagation.apertureGain`. -/
noncomputable def squareArrayGain (D c fc : ℝ) : ℝ :=
  RadioPropagation.apertureGain (D ^ 2) c fc

/-- Definitional unfolding of `squareArrayGain`. -/
theorem squareArrayGain_def (D c fc : ℝ) :
    squareArrayGain D c fc = RadioPropagation.apertureGain (D ^ 2) c fc := rfl

/-- Wavelength expression `squareArrayGain D c fc = 4 * Real.pi * D ^ 2 / lam ^ 2` when
`lam = RadioPropagation.wavelength c fc` and `c, fc ≠ 0`. -/
theorem squareArrayGain_eq_wavelength {D c fc : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0) :
    squareArrayGain D c fc = 4 * Real.pi * D ^ 2 / RadioPropagation.wavelength c fc ^ 2 := by
  rw [squareArrayGain_def, RadioPropagation.apertureGain_def, RadioPropagation.wavelength_def]
  field_simp

/-- Far-field Friis signal-to-noise ratio $S(d) = P_{\mathrm{Tx}} G_1 G_2 (\lambda / (4\pi d))^2 /
(B N_{\mathrm{F}} k T)$ expressed via `RadioPropagation.friisReceivedWatts` and
`RadioPropagation.thermalNoiseWatts`. -/
noncomputable def farFieldSNR (c fc P_Tx D₁ D₂ B N_F k T d : ℝ) : ℝ :=
  RadioPropagation.friisReceivedWatts c P_Tx (squareArrayGain D₁ c fc)
    (squareArrayGain D₂ c fc) d fc / (N_F * RadioPropagation.thermalNoiseWatts k T B)

/-- Definitional unfolding of `farFieldSNR`. -/
theorem farFieldSNR_def (c fc P_Tx D₁ D₂ B N_F k T d : ℝ) :
    farFieldSNR c fc P_Tx D₁ D₂ B N_F k T d =
      RadioPropagation.friisReceivedWatts c P_Tx (squareArrayGain D₁ c fc)
        (squareArrayGain D₂ c fc) d fc / (N_F * RadioPropagation.thermalNoiseWatts k T B) :=
  rfl

/-- Simplified wavelength-domain formula for `farFieldSNR`. -/
theorem farFieldSNR_eq_wavelength {c fc P_Tx D₁ D₂ B N_F k T d : ℝ}
    (hc : c ≠ 0) (hfc : fc ≠ 0) (hd : d ≠ 0) :
    farFieldSNR c fc P_Tx D₁ D₂ B N_F k T d =
      P_Tx * D₁ ^ 2 * D₂ ^ 2 /
        (RadioPropagation.wavelength c fc ^ 2 * d ^ 2 * B * N_F * k * T) := by
  rw [farFieldSNR_def, squareArrayGain_def, squareArrayGain_def,
    RadioPropagation.friisReceivedWatts_aperture hc hfc hd,
    RadioPropagation.thermalNoiseWatts_def, RadioPropagation.wavelength_def]
  field_simp

/-- Cell-edge SNR reliability constraint: the SNR at maximal distance `dMax` meets threshold
`S_L`, i.e., `S_L ≤ farFieldSNR c fc P_Tx D₁ D₂ B N_F k T dMax`. -/
def snrCondition (c fc P_Tx D₁ D₂ B N_F k T dMax S_L : ℝ) : Prop :=
  S_L ≤ farFieldSNR c fc P_Tx D₁ D₂ B N_F k T dMax

/-- Definitional unfolding of `snrCondition`. -/
theorem snrCondition_def (c fc P_Tx D₁ D₂ B N_F k T dMax S_L : ℝ) :
    snrCondition c fc P_Tx D₁ D₂ B N_F k T dMax S_L ↔
      S_L ≤ farFieldSNR c fc P_Tx D₁ D₂ B N_F k T dMax :=
  Iff.rfl

/-- Equivalent sum bound for `farFieldCondition`: for `D₁ + D₂ ≥ 0`, `lam > 0`, and `dMin ≥ 0`,
`farFieldCondition D₁ D₂ lam dMin ↔ D₁ + D₂ ≤ Real.sqrt (lam * dMin) / 2`. -/
theorem farFieldCondition_iff_sum_le {D₁ D₂ lam dMin : ℝ}
    (hD : 0 ≤ D₁ + D₂) (hlam : 0 < lam) (hd : 0 ≤ dMin) :
    farFieldCondition D₁ D₂ lam dMin ↔ D₁ + D₂ ≤ Real.sqrt (lam * dMin) / 2 := by
  rw [farFieldCondition_def, twoArrayFraunhoferDist_def, div_le_iff₀ hlam]
  constructor
  · intro h
    have hsq : (2 * (D₁ + D₂)) ^ 2 ≤ lam * dMin := by linarith
    have hle : 2 * (D₁ + D₂) ≤ Real.sqrt (lam * dMin) := Real.le_sqrt_of_sq_le hsq
    linarith
  · intro h
    have hle : 2 * (D₁ + D₂) ≤ Real.sqrt (lam * dMin) := by linarith
    have hsq : (2 * (D₁ + D₂)) ^ 2 ≤ Real.sqrt (lam * dMin) ^ 2 :=
      sq_le_sq' (by linarith) hle
    rw [Real.sq_sqrt (mul_nonneg hlam.le hd)] at hsq
    linarith

/-- Equivalent product bound for `snrCondition` in linear and dB threshold forms. -/
theorem snrCondition_iff_prod_ge {c fc P_Tx D₁ D₂ B N_F k T dMax S_L_dB : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hP : 0 < P_Tx) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hB : 0 < B) (hNF : 0 < N_F) (hk : 0 < k) (hT : 0 < T) (hd : 0 < dMax) :
    snrCondition c fc P_Tx D₁ D₂ B N_F k T dMax (RadioPropagation.fromDecibel S_L_dB) ↔
      RadioPropagation.wavelength c fc * dMax * Real.sqrt (N_F * k * T * B / P_Tx) *
        (10 : ℝ) ^ (S_L_dB / 20) ≤ D₁ * D₂ := by
  set lam := RadioPropagation.wavelength c fc
  have hlam : 0 < lam := RadioPropagation.wavelength_pos hc hfc
  have hSNR : farFieldSNR c fc P_Tx D₁ D₂ B N_F k T dMax =
      P_Tx * (D₁ * D₂) ^ 2 / (lam ^ 2 * dMax ^ 2 * (N_F * k * T * B)) := by
    rw [farFieldSNR_eq_wavelength hc.ne' hfc.ne' hd.ne']
    ring
  have hrpow : ((10 : ℝ) ^ (S_L_dB / 20)) ^ 2 = RadioPropagation.fromDecibel S_L_dB := by
    rw [RadioPropagation.fromDecibel_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hden : 0 < lam ^ 2 * dMax ^ 2 * (N_F * k * T * B) := by positivity
  rw [snrCondition_def, hSNR, le_div_iff₀ hden]
  have hS : 0 < RadioPropagation.fromDecibel S_L_dB := RadioPropagation.fromDecibel_pos S_L_dB
  have hrhs_nonneg : 0 ≤ lam * dMax * Real.sqrt (N_F * k * T * B / P_Tx) *
      (10 : ℝ) ^ (S_L_dB / 20) := by positivity
  have hprod_sq :
      (lam * dMax * Real.sqrt (N_F * k * T * B / P_Tx) * (10 : ℝ) ^ (S_L_dB / 20)) ^ 2 =
        RadioPropagation.fromDecibel S_L_dB *
          (lam ^ 2 * dMax ^ 2 * (N_F * k * T * B)) / P_Tx := by
    have hZ : Real.sqrt (N_F * k * T * B / P_Tx) ^ 2 = N_F * k * T * B / P_Tx :=
      Real.sq_sqrt (by positivity)
    calc
      (lam * dMax * Real.sqrt (N_F * k * T * B / P_Tx) * (10 : ℝ) ^ (S_L_dB / 20)) ^ 2
          = lam ^ 2 * dMax ^ 2 * Real.sqrt (N_F * k * T * B / P_Tx) ^ 2 *
              ((10 : ℝ) ^ (S_L_dB / 20)) ^ 2 := by ring
      _ = lam ^ 2 * dMax ^ 2 * (N_F * k * T * B / P_Tx) *
            RadioPropagation.fromDecibel S_L_dB := by rw [hZ, hrpow]
      _ = RadioPropagation.fromDecibel S_L_dB *
            (lam ^ 2 * dMax ^ 2 * (N_F * k * T * B)) / P_Tx := by
            ring
  constructor
  · intro h
    have hsq :
        (lam * dMax * Real.sqrt (N_F * k * T * B / P_Tx) * (10 : ℝ) ^ (S_L_dB / 20)) ^ 2 ≤
          (D₁ * D₂) ^ 2 := by
      rw [hprod_sq, div_le_iff₀ hP]
      linarith
    exact le_of_sq_le_sq hsq (mul_nonneg hD₁ hD₂)
  · intro h
    have hsq :
        (lam * dMax * Real.sqrt (N_F * k * T * B / P_Tx) * (10 : ℝ) ^ (S_L_dB / 20)) ^ 2 ≤
          (D₁ * D₂) ^ 2 := sq_le_sq' (by linarith) h
    rw [hprod_sq, div_le_iff₀ hP] at hsq
    linarith

/-! ### Closed-Form Bandwidth Limits and Transmit-Power Formula -/

/-- General far-field bandwidth limit
$B_{\max} = (P_{\mathrm{Tx}} d_{\min}^2) / (256 d_{\max}^2 S_{\mathrm{L}} N_{\mathrm{F}} k T)$. -/
noncomputable def generalMaxBandwidth (P_Tx dMin dMax S_L N_F k T : ℝ) : ℝ :=
  (P_Tx * dMin ^ 2) / (256 * dMax ^ 2 * S_L * N_F * k * T)

/-- Definitional unfolding of `generalMaxBandwidth`. -/
theorem generalMaxBandwidth_def (P_Tx dMin dMax S_L N_F k T : ℝ) :
    generalMaxBandwidth P_Tx dMin dMax S_L N_F k T =
      (P_Tx * dMin ^ 2) / (256 * dMax ^ 2 * S_L * N_F * k * T) :=
  rfl

/-- Stationary far-field maximum bandwidth in logarithmic $\mathrm{dBm}$ / $\mathrm{dB}$ form:
$B_{\mathrm{Stationary}}^{(\max)} = \frac{1}{256 k T} \cdot
10^{(P_{\mathrm{Tx},\mathrm{dBm}} - S_{\mathrm{L},\mathrm{dB}} -
N_{\mathrm{F},\mathrm{dB}} - 30)/10}$. -/
noncomputable def stationaryMaxBandwidth (P_Tx_dBm S_L_dB N_F_dB k T : ℝ) : ℝ :=
  (1 / (256 * k * T)) *
    RadioPropagation.fromDecibel (P_Tx_dBm - S_L_dB - N_F_dB - 30)

/-- Definitional unfolding of `stationaryMaxBandwidth`. -/
theorem stationaryMaxBandwidth_def (P_Tx_dBm S_L_dB N_F_dB k T : ℝ) :
    stationaryMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T =
      (1 / (256 * k * T)) * RadioPropagation.fromDecibel (P_Tx_dBm - S_L_dB - N_F_dB - 30) :=
  rfl

/-- Auxiliary quantity $Q = D_2^{(\max)}(\sqrt{\lambda d_{\min}} - 2 D_2^{(\max)})$ for a fixed
receive array aperture $D_2^{(\max)}$. -/
noncomputable def fixedRxQ (D₂Max lam dMin : ℝ) : ℝ :=
  D₂Max * (Real.sqrt (lam * dMin) - 2 * D₂Max)

/-- Definitional unfolding of `fixedRxQ`. -/
theorem fixedRxQ_def (D₂Max lam dMin : ℝ) :
    fixedRxQ D₂Max lam dMin = D₂Max * (Real.sqrt (lam * dMin) - 2 * D₂Max) :=
  rfl

/-- Maximum far-field bandwidth when the receive array size is fixed to `D₂Max`. -/
noncomputable def fixedRxMaxBandwidth
    (D₂Max lam dMin dMax P_Tx_dBm S_L_dB N_F_dB k T : ℝ) : ℝ :=
  (fixedRxQ D₂Max lam dMin ^ 2 / (4 * k * T * lam ^ 2 * dMax ^ 2)) *
    RadioPropagation.fromDecibel (P_Tx_dBm - S_L_dB - N_F_dB - 30)

/-- Definitional unfolding of `fixedRxMaxBandwidth`. -/
theorem fixedRxMaxBandwidth_def
    (D₂Max lam dMin dMax P_Tx_dBm S_L_dB N_F_dB k T : ℝ) :
    fixedRxMaxBandwidth D₂Max lam dMin dMax P_Tx_dBm S_L_dB N_F_dB k T =
      (fixedRxQ D₂Max lam dMin ^ 2 / (4 * k * T * lam ^ 2 * dMax ^ 2)) *
        RadioPropagation.fromDecibel (P_Tx_dBm - S_L_dB - N_F_dB - 30) :=
  rfl

/-- Mobility bandwidth penalty factor $M^2$ for $M = d_{\max} / d_{\min}$. -/
def mobilityPenalty (M : ℝ) : ℝ := M ^ 2

/-- Definitional unfolding of `mobilityPenalty`. -/
theorem mobilityPenalty_def (M : ℝ) : mobilityPenalty M = M ^ 2 := rfl

/-- Antenna-inequality bandwidth penalty factor $(L + 1)^4 / (16 L^2)$ for
$L = D_1 / D_2$. -/
noncomputable def antennaAsymmetryPenalty (L : ℝ) : ℝ := (L + 1) ^ 4 / (16 * L ^ 2)

/-- Definitional unfolding of `antennaAsymmetryPenalty`. -/
theorem antennaAsymmetryPenalty_def (L : ℝ) :
    antennaAsymmetryPenalty L = (L + 1) ^ 4 / (16 * L ^ 2) := rfl

/-- Mobile far-field maximum bandwidth under mobility coefficient `M = dMax / dMin` and antenna
inequality coefficient `L = D₁ / D₂`. -/
noncomputable def mobileMaxBandwidth (P_Tx_dBm S_L_dB N_F_dB k T M L : ℝ) : ℝ :=
  (L ^ 2 / (16 * k * T * M ^ 2 * (L + 1) ^ 4)) *
    RadioPropagation.fromDecibel (P_Tx_dBm - S_L_dB - N_F_dB - 30)

/-- Definitional unfolding of `mobileMaxBandwidth`. -/
theorem mobileMaxBandwidth_def (P_Tx_dBm S_L_dB N_F_dB k T M L : ℝ) :
    mobileMaxBandwidth P_Tx_dBm S_L_dB N_F_dB k T M L =
      (L ^ 2 / (16 * k * T * M ^ 2 * (L + 1) ^ 4)) *
        RadioPropagation.fromDecibel (P_Tx_dBm - S_L_dB - N_F_dB - 30) :=
  rfl

/-- Exact required transmit power in $\mathrm{dBm}$ to support target bandwidth `B` under
exclusively far-field mobile operation with mobility coefficient `M` and antenna ratio `L`. -/
noncomputable def requiredTxPowerDBm (S_L_dB N_F_dB k T B M L : ℝ) : ℝ :=
  (30 + RadioPropagation.toDecibel 256) + S_L_dB + N_F_dB +
    RadioPropagation.toDecibel (k * T) + RadioPropagation.toDecibel B +
    RadioPropagation.amplitudeToDecibel M +
    RadioPropagation.amplitudeToDecibel ((L + 1) ^ 2 / (4 * L))

/-- Definitional unfolding of `requiredTxPowerDBm`. -/
theorem requiredTxPowerDBm_def (S_L_dB N_F_dB k T B M L : ℝ) :
    requiredTxPowerDBm S_L_dB N_F_dB k T B M L =
      (30 + RadioPropagation.toDecibel 256) + S_L_dB + N_F_dB +
        RadioPropagation.toDecibel (k * T) + RadioPropagation.toDecibel B +
        RadioPropagation.amplitudeToDecibel M +
        RadioPropagation.amplitudeToDecibel ((L + 1) ^ 2 / (4 * L)) :=
  rfl

end Papers.arxiv_2308_04418
