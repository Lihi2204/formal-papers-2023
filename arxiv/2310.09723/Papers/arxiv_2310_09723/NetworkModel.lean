module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitish Deshpande, Miguel R. Castellanos,
   Saeed R. Khosravirad, Jinfeng Du, Harish Viswanathan, Robert W. Heath, "A generalization of
   the achievable rate of a MISO system using Bode-Fano wideband matching theory",
   arXiv:2310.09723 (v1), https://arxiv.org/abs/2310.09723v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Order.Interval.Set.LinearOrder

/-!
# Multiport MISO Circuit Scattering Model and Passivity Analysis

This module formalizes the circuit-theoretic two-port and multiport scattering model of a
multiple-input single-output (MISO) wireless communication system from
Deshpande--Castellanos--Khosravirad--Du--Viswanathan--Heath (`arXiv:2310.09723v1`), covering
root power waves, passband spectral symmetry, the unilateral antenna-channel/beamformer/matching
network cascade, scattering passivity, power loss ratio, transmission coefficient bounds, and
SNR reduction relative to an ideal lossless matching network.

## Main declarations

- `incidentWave`, `reflectedWave`, `noiseWave`, `normSq_incidentWave_sub_reflectedWave`:
  root power waves at a port of characteristic impedance `Z₀` and power-flow identity.
- `noisePSD`, `spectralSNR`, `passbandRate`, `symmetric_passband_rate_eq`:
  thermal noise PSD, spectral SNR, passband achievable rate, and positive-frequency symmetry.
- `unilateralChannelMatrix`, `beamformerMatrix`, `equivalentLoadScattering`,
  `arrayIncidentWave`, `matchingLoadWave`, `idealChannelGain`, `equivalentSISOChannel`,
  `beamformer_cascade`, `matching_cascade`, `miso_to_siso_cascade`:
  unilateral MISO scattering cascade and reduction to an equivalent SISO channel.
- `IsPassiveScattering`, `IsStrictlyPassiveScattering`,
  `equivalentLoadScattering_norm_le_one`, `matching_denom_ne_zero_of_passive`:
  scattering passivity and non-vanishing of the matching feedback denominator.
- `powerLossRatio`, `transmissionCoeff`, `powerLossRatio_eq_stochastic`,
  `transmissionCoeff_nonneg`, `transmissionCoeff_le_one_of_passive`,
  `idealSNR`, `noMatchSNR`, `snr_eq_idealSNR_mul_transmissionCoeff`,
  `noMatchSNR_eq_idealSNR_mul`, `achievableRate_le_idealRate`:
  power loss ratio, transmission coefficient bounds `0 ≤ T ≤ 1`, and achievable rate upper bound.

## Source correspondence

- `arXiv:2310.09723v1`, Section II.B (`\label{subsec 2 port linear}`,
  Eq. `\label{eqn Pt j omega}`).
- `arXiv:2310.09723v1`, Section II.C (`\label{subsec ckt model MISO}`,
  Eqs. `\label{eqn: SHf}`).
- `arXiv:2310.09723v1`, Section III.A (`\label{subsec general form of BF MC}`,
  Eqs. `\label{eqn:  power loss ratio}`).
- `arXiv:2310.09723v1`, Section III.B (`\label{subsec rate opt formulation}`,
  Eqs. `\label{eqn: SNR omega in terms of tau}`), and Section V (`\mathsf{SNR}_{\text{No-match}}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_09723

open MeasureTheory
open scoped Matrix

/-! ### Root Power Waves and Passband Symmetry -/

/-- Incident root power wave `(v + Z₀ * i) / (2 * √(Re Z₀))` at a port with characteristic
impedance `Z₀`, voltage `v`, and entering current `i`. -/
noncomputable def incidentWave (Z₀ v i : ℂ) : ℂ :=
  (v + Z₀ * i) / (2 * Real.sqrt Z₀.re)

theorem incidentWave_def :
    incidentWave = fun (Z₀ v i : ℂ) ↦ (v + Z₀ * i) / (2 * Real.sqrt Z₀.re) := by rfl

@[simp]
theorem incidentWave_apply (Z₀ v i : ℂ) :
    incidentWave Z₀ v i = (v + Z₀ * i) / (2 * Real.sqrt Z₀.re) := by rfl

/-- Reflected root power wave `(v - Z₀* * i) / (2 * √(Re Z₀))` at a port with characteristic
impedance `Z₀`, voltage `v`, and entering current `i`. -/
noncomputable def reflectedWave (Z₀ v i : ℂ) : ℂ :=
  (v - star Z₀ * i) / (2 * Real.sqrt Z₀.re)

theorem reflectedWave_def :
    reflectedWave = fun (Z₀ v i : ℂ) ↦ (v - star Z₀ * i) / (2 * Real.sqrt Z₀.re) := by rfl

@[simp]
theorem reflectedWave_apply (Z₀ v i : ℂ) :
    reflectedWave Z₀ v i = (v - star Z₀ * i) / (2 * Real.sqrt Z₀.re) := by rfl

/-- Receiver background-noise root power wave `vN / √(Re Z₀)` produced by a series noise
voltage source `vN` across load impedance `Z₀`. -/
noncomputable def noiseWave (Z₀ vN : ℂ) : ℂ :=
  vN / Real.sqrt Z₀.re

theorem noiseWave_def :
    noiseWave = fun (Z₀ vN : ℂ) ↦ vN / Real.sqrt Z₀.re := by rfl

@[simp]
theorem noiseWave_apply (Z₀ vN : ℂ) :
    noiseWave Z₀ vN = vN / Real.sqrt Z₀.re := by rfl

/-- Net power identity for root power waves: when `0 < Z₀.re`, the difference of squared
magnitudes of the incident and reflected root power waves equals `Re(v * i*)`. -/
theorem normSq_incidentWave_sub_reflectedWave (Z₀ v i : ℂ) (hZ : 0 < Z₀.re) :
    ‖incidentWave Z₀ v i‖ ^ 2 - ‖reflectedWave Z₀ v i‖ ^ 2 = (v * star i).re := by
  have hsqrt : 0 < Real.sqrt Z₀.re := Real.sqrt_pos.mpr hZ
  have hnorm_den : ‖(2 : ℂ) * (Real.sqrt Z₀.re : ℂ)‖ = 2 * Real.sqrt Z₀.re := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [incidentWave_apply, reflectedWave_apply, norm_div, norm_div, hnorm_den,
    div_pow, div_pow, ← sub_div]
  have hsq : (2 * Real.sqrt Z₀.re) ^ 2 = 4 * Z₀.re := by
    rw [mul_pow, Real.sq_sqrt hZ.le]
    ring
  have hnum : ‖v + Z₀ * i‖ ^ 2 - ‖v - star Z₀ * i‖ ^ 2 = 4 * Z₀.re * (v * star i).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hsq, hnum]
  field_simp [hZ.ne']

/-- Thermal noise power spectral density `k_B * T` at temperature `temp` with Boltzmann
constant `kB`. -/
def noisePSD (kB temp : ℝ) : ℝ :=
  kB * temp

theorem noisePSD_def : noisePSD = fun kB temp ↦ kB * temp := by rfl

@[simp]
theorem noisePSD_apply (kB temp : ℝ) : noisePSD kB temp = kB * temp := by rfl

/-- Spectral signal-to-noise ratio `P_RS / N₀` at a given frequency. -/
noncomputable def spectralSNR (pRS n0 : ℝ) : ℝ :=
  pRS / n0

theorem spectralSNR_def : spectralSNR = fun pRS n0 ↦ pRS / n0 := by rfl

@[simp]
theorem spectralSNR_apply (pRS n0 : ℝ) : spectralSNR pRS n0 = pRS / n0 := by rfl

/-- Achievable rate (in bits/s) obtained by integrating `log₂(1 + snr f)` over the passband
`[fMin, fMax]`. -/
noncomputable def passbandRate (snr : ℝ → ℝ) (fMin fMax : ℝ) : ℝ :=
  ∫ f in Set.Icc fMin fMax, Real.logb 2 (1 + snr f)

theorem passbandRate_def :
    passbandRate = fun snr fMin fMax ↦
      ∫ f in Set.Icc fMin fMax, Real.logb 2 (1 + snr f) := by rfl

@[simp]
theorem passbandRate_apply (snr : ℝ → ℝ) (fMin fMax : ℝ) :
    passbandRate snr fMin fMax = ∫ f in Set.Icc fMin fMax, Real.logb 2 (1 + snr f) := by rfl

/-- For an even SNR spectrum `snr (-f) = snr f` with integrable capacity density, the
two-sided mutual information integral with factor `1 / 2` equals the positive-frequency
integral. -/
theorem symmetric_passband_rate_eq (snr : ℝ → ℝ) (hsym : ∀ f, snr (-f) = snr f)
    (hint : Integrable fun f ↦ Real.logb 2 (1 + snr f)) :
    (∫ f : ℝ, (1 / 2 : ℝ) * Real.logb 2 (1 + snr f)) =
      ∫ f in Set.Ioi (0 : ℝ), Real.logb 2 (1 + snr f) := by
  let g : ℝ → ℝ := fun f ↦ Real.logb 2 (1 + snr f)
  have hsplit : ∫ f : ℝ, g f =
      (∫ f in Set.Iic (0 : ℝ), g f) + ∫ f in Set.Ioi (0 : ℝ), g f := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have hcomp : ∫ f in Set.Iic (0 : ℝ), g f = ∫ f in Set.Ioi (0 : ℝ), g f := by
    have hneg := integral_comp_neg_Ioi (0 : ℝ) g
    simp only [neg_zero] at hneg
    rw [← hneg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp [g, hsym x]
  rw [integral_const_mul, hsplit, hcomp]
  ring

/-! ### Multiport MISO Circuit Scattering Cascade -/

/-- Unilateral `(N + 1)`-port scattering matrix combining the `N`-port transmit array `S_T`,
the forward channel vector `s_RT`, the zero reverse-coupling block `0`, and the receive antenna
reflection `S_R`. -/
def unilateralChannelMatrix {N : ℕ} (S_T : Matrix (Fin N) (Fin N) ℂ)
    (s_RT : Fin N → ℂ) (S_R : ℂ) : Matrix (Fin N ⊕ Fin 1) (Fin N ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks S_T 0 (Matrix.of fun _ j ↦ s_RT j) (Matrix.of fun _ _ ↦ S_R)

theorem unilateralChannelMatrix_def {N : ℕ} :
    @unilateralChannelMatrix N = fun S_T s_RT S_R ↦
      Matrix.fromBlocks S_T 0 (Matrix.of fun _ j ↦ s_RT j) (Matrix.of fun _ _ ↦ S_R) := by rfl

@[simp]
theorem unilateralChannelMatrix_apply {N : ℕ} (S_T : Matrix (Fin N) (Fin N) ℂ)
    (s_RT : Fin N → ℂ) (S_R : ℂ) :
    unilateralChannelMatrix S_T s_RT S_R =
      Matrix.fromBlocks S_T 0 (Matrix.of fun _ j ↦ s_RT j) (Matrix.of fun _ _ ↦ S_R) := by rfl

/-- `(1 + N)`-port analog beamforming scattering matrix with input port reflection `S_F11`,
reverse transmission `s_F12`, forward beamforming vector `s_F21`, and output-side array port
coupling `S_F22`. -/
def beamformerMatrix {N : ℕ} (S_F11 : ℂ) (s_F12 s_F21 : Fin N → ℂ)
    (S_F22 : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin 1 ⊕ Fin N) (Fin 1 ⊕ Fin N) ℂ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ S_F11) (Matrix.of fun _ j ↦ s_F12 j)
    (Matrix.of fun i _ ↦ s_F21 i) S_F22

theorem beamformerMatrix_def {N : ℕ} :
    @beamformerMatrix N = fun S_F11 s_F12 s_F21 S_F22 ↦
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ S_F11) (Matrix.of fun _ j ↦ s_F12 j)
        (Matrix.of fun i _ ↦ s_F21 i) S_F22 := by
  rfl

@[simp]
theorem beamformerMatrix_apply {N : ℕ} (S_F11 : ℂ) (s_F12 s_F21 : Fin N → ℂ)
    (S_F22 : Matrix (Fin N) (Fin N) ℂ) :
    beamformerMatrix S_F11 s_F12 s_F21 S_F22 =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ S_F11) (Matrix.of fun _ j ↦ s_F12 j)
        (Matrix.of fun i _ ↦ s_F21 i) S_F22 := by
  rfl

/-- Applying the unilateral `(N + 1)`-port scattering matrix to an incident transmit wave vector
`a_A` with matched receiver port (zero incident receiver wave) yields `S_T *ᵥ a_A` at the
transmitter ports and `s_RT ⬝ᵥ a_A` at the receiver port. -/
theorem unilateralChannelMatrix_mulVec {N : ℕ} (S_T : Matrix (Fin N) (Fin N) ℂ)
    (s_RT : Fin N → ℂ) (S_R : ℂ) (a_A : Fin N → ℂ) :
    unilateralChannelMatrix S_T s_RT S_R *ᵥ Sum.elim a_A (fun _ ↦ 0) =
      Sum.elim (S_T *ᵥ a_A) (fun _ ↦ s_RT ⬝ᵥ a_A) := by
  rw [unilateralChannelMatrix_apply, Matrix.fromBlocks_mulVec]
  ext x
  rcases x with i | _
  · simp [Matrix.mulVec]
  · simp [Matrix.mulVec, dotProduct]

/-- Applying the analog beamformer matrix to input wave `a_F` and array reflected wave vector
`b_A` produces reflected beamformer input `S_F11 * a_F + s_F12 ⬝ᵥ b_A` and incident array
wave `a_F • s_F21 + S_F22 *ᵥ b_A`. -/
theorem beamformerMatrix_mulVec {N : ℕ} (S_F11 : ℂ) (s_F12 s_F21 : Fin N → ℂ)
    (S_F22 : Matrix (Fin N) (Fin N) ℂ) (a_F : ℂ) (b_A : Fin N → ℂ) :
    beamformerMatrix S_F11 s_F12 s_F21 S_F22 *ᵥ Sum.elim (fun _ ↦ a_F) b_A =
      Sum.elim (fun _ ↦ S_F11 * a_F + s_F12 ⬝ᵥ b_A) (a_F • s_F21 + S_F22 *ᵥ b_A) := by
  rw [beamformerMatrix_apply, Matrix.fromBlocks_mulVec]
  ext x
  rcases x with _ | i
  · simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Equivalent single-port scattering parameter `S_eq` seen looking into the cascade of the
analog beamforming network and the `N`-port transmit antenna array. -/
noncomputable def equivalentLoadScattering {N : ℕ} (S_T : Matrix (Fin N) (Fin N) ℂ)
    (S_F11 : ℂ) (s_F12 s_F21 : Fin N → ℂ) (S_F22 : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  S_F11 + s_F12 ⬝ᵥ (S_T *ᵥ ((1 - S_F22 * S_T)⁻¹ *ᵥ s_F21))

theorem equivalentLoadScattering_def {N : ℕ} :
    @equivalentLoadScattering N = fun S_T S_F11 s_F12 s_F21 S_F22 ↦
      S_F11 + s_F12 ⬝ᵥ (S_T *ᵥ ((1 - S_F22 * S_T)⁻¹ *ᵥ s_F21)) := by rfl

@[simp]
theorem equivalentLoadScattering_apply {N : ℕ} (S_T : Matrix (Fin N) (Fin N) ℂ)
    (S_F11 : ℂ) (s_F12 s_F21 : Fin N → ℂ) (S_F22 : Matrix (Fin N) (Fin N) ℂ) :
    equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22 =
      S_F11 + s_F12 ⬝ᵥ (S_T *ᵥ ((1 - S_F22 * S_T)⁻¹ *ᵥ s_F21)) := by rfl

/-- For a single transmit antenna (`N = 1`) with no analog beamformer (`S_F11 = 0`,
`S_F22 = 0`, `s_F12 = 1`, `s_F21 = 1`), the equivalent load scattering parameter reduces to
`S_T 0 0`. -/
theorem equivalentLoadScattering_single (S_T : Matrix (Fin 1) (Fin 1) ℂ) :
    equivalentLoadScattering S_T 0 1 1 0 = S_T 0 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Incident root power wave vector `a_A` at the transmit antenna array expressed in terms of
the wave `a_F` entering the analog beamformer. -/
noncomputable def arrayIncidentWave {N : ℕ} (S_T S_F22 : Matrix (Fin N) (Fin N) ℂ)
    (s_F21 : Fin N → ℂ) (a_F : ℂ) : Fin N → ℂ :=
  a_F • ((1 - S_F22 * S_T)⁻¹ *ᵥ s_F21)

theorem arrayIncidentWave_def {N : ℕ} :
    @arrayIncidentWave N = fun S_T S_F22 s_F21 a_F ↦
      a_F • ((1 - S_F22 * S_T)⁻¹ *ᵥ s_F21) := by rfl

@[simp]
theorem arrayIncidentWave_apply {N : ℕ} (S_T S_F22 : Matrix (Fin N) (Fin N) ℂ)
    (s_F21 : Fin N → ℂ) (a_F : ℂ) :
    arrayIncidentWave S_T S_F22 s_F21 a_F = a_F • ((1 - S_F22 * S_T)⁻¹ *ᵥ s_F21) := by rfl

/-- Incident root power wave `a_F` entering the equivalent load from the transmit matching
network in terms of the transmit source wave `a_T`. -/
noncomputable def matchingLoadWave (S_M21 S_M22 S_eq a_T : ℂ) : ℂ :=
  (S_M21 / (1 - S_M22 * S_eq)) * a_T

theorem matchingLoadWave_def :
    matchingLoadWave = fun S_M21 S_M22 S_eq a_T ↦
      (S_M21 / (1 - S_M22 * S_eq)) * a_T := by rfl

@[simp]
theorem matchingLoadWave_apply (S_M21 S_M22 S_eq a_T : ℂ) :
    matchingLoadWave S_M21 S_M22 S_eq a_T = (S_M21 / (1 - S_M22 * S_eq)) * a_T := by rfl

/-- Complex MISO-to-load channel gain `s_RT ⬝ᵥ ((1 - S_F22 * S_T)⁻¹ *ᵥ s_F21)` prior to
transmit matching mismatch. -/
noncomputable def idealChannelGain {N : ℕ} (s_RT : Fin N → ℂ)
    (S_T S_F22 : Matrix (Fin N) (Fin N) ℂ) (s_F21 : Fin N → ℂ) : ℂ :=
  s_RT ⬝ᵥ ((1 - S_F22 * S_T)⁻¹ *ᵥ s_F21)

theorem idealChannelGain_def {N : ℕ} :
    @idealChannelGain N = fun s_RT S_T S_F22 s_F21 ↦
      s_RT ⬝ᵥ ((1 - S_F22 * S_T)⁻¹ *ᵥ s_F21) := by rfl

@[simp]
theorem idealChannelGain_apply {N : ℕ} (s_RT : Fin N → ℂ)
    (S_T S_F22 : Matrix (Fin N) (Fin N) ℂ) (s_F21 : Fin N → ℂ) :
    idealChannelGain s_RT S_T S_F22 s_F21 = s_RT ⬝ᵥ ((1 - S_F22 * S_T)⁻¹ *ᵥ s_F21) := by rfl

/-- Equivalent SISO frequency-domain channel coefficient `H_SISO` relating the received signal
root power wave `b_RS` to the transmit source wave `a_T`. -/
noncomputable def equivalentSISOChannel {N : ℕ} (s_RT : Fin N → ℂ)
    (S_T : Matrix (Fin N) (Fin N) ℂ) (S_F11 : ℂ) (s_F12 s_F21 : Fin N → ℂ)
    (S_F22 : Matrix (Fin N) (Fin N) ℂ) (S_M21 S_M22 : ℂ) : ℂ :=
  (s_RT ⬝ᵥ ((1 - S_F22 * S_T)⁻¹ *ᵥ s_F21)) * S_M21 /
    (1 - S_M22 * equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22)

theorem equivalentSISOChannel_def {N : ℕ} :
    @equivalentSISOChannel N = fun s_RT S_T S_F11 s_F12 s_F21 S_F22 S_M21 S_M22 ↦
      (s_RT ⬝ᵥ ((1 - S_F22 * S_T)⁻¹ *ᵥ s_F21)) * S_M21 /
        (1 - S_M22 * equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22) := by rfl

@[simp]
theorem equivalentSISOChannel_apply {N : ℕ} (s_RT : Fin N → ℂ)
    (S_T : Matrix (Fin N) (Fin N) ℂ) (S_F11 : ℂ) (s_F12 s_F21 : Fin N → ℂ)
    (S_F22 : Matrix (Fin N) (Fin N) ℂ) (S_M21 S_M22 : ℂ) :
    equivalentSISOChannel s_RT S_T S_F11 s_F12 s_F21 S_F22 S_M21 S_M22 =
      (s_RT ⬝ᵥ ((1 - S_F22 * S_T)⁻¹ *ᵥ s_F21)) * S_M21 /
        (1 - S_M22 * equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22) := by rfl

/-- Solving the feedback loop between the analog beamformer and the transmit antenna array
expresses `a_A` via `arrayIncidentWave` and `b_F` as `S_eq * a_F`. -/
theorem beamformer_cascade {N : ℕ} (S_T : Matrix (Fin N) (Fin N) ℂ)
    (S_F11 : ℂ) (s_F12 s_F21 : Fin N → ℂ) (S_F22 : Matrix (Fin N) (Fin N) ℂ)
    (a_A b_A : Fin N → ℂ) (a_F b_F : ℂ)
    (hb_A : b_A = S_T *ᵥ a_A)
    (ha_A : a_A = a_F • s_F21 + S_F22 *ᵥ b_A)
    (hb_F : b_F = S_F11 * a_F + s_F12 ⬝ᵥ b_A)
    (hU : IsUnit (1 - S_F22 * S_T)) :
    a_A = arrayIncidentWave S_T S_F22 s_F21 a_F ∧
    b_F = equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22 * a_F := by
  have ha_eq : (1 - S_F22 * S_T) *ᵥ a_A = a_F • s_F21 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← hb_A, ha_A]
    abel
  have hdet : IsUnit (1 - S_F22 * S_T).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have ha_sol : a_A = arrayIncidentWave S_T S_F22 s_F21 a_F := by
    calc a_A = (1 - S_F22 * S_T)⁻¹ *ᵥ ((1 - S_F22 * S_T) *ᵥ a_A) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (1 - S_F22 * S_T)⁻¹ *ᵥ (a_F • s_F21) := by rw [ha_eq]
      _ = arrayIncidentWave S_T S_F22 s_F21 a_F := by
            rw [Matrix.mulVec_smul, arrayIncidentWave_apply]
  refine ⟨ha_sol, ?_⟩
  rw [hb_F, hb_A, ha_sol, arrayIncidentWave_apply, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul, equivalentLoadScattering_apply]
  ring

/-- Solving the feedback loop between the transmit matching network and the equivalent load
expresses `a_F` via `matchingLoadWave`. -/
theorem matching_cascade (S_M21 S_M22 S_eq a_T a_F b_F : ℂ)
    (ha_F : a_F = S_M21 * a_T + S_M22 * b_F)
    (hb_F : b_F = S_eq * a_F)
    (hDen : 1 - S_M22 * S_eq ≠ 0) :
    a_F = matchingLoadWave S_M21 S_M22 S_eq a_T := by
  have hlin : (1 - S_M22 * S_eq) * a_F = S_M21 * a_T := by
    calc (1 - S_M22 * S_eq) * a_F = a_F - S_M22 * (S_eq * a_F) := by ring
      _ = a_F - S_M22 * b_F := by rw [hb_F]
      _ = S_M21 * a_T := by rw [ha_F]; ring
  rw [matchingLoadWave_apply, div_mul_eq_mul_div, eq_div_iff hDen]
  rw [← hlin]
  ring

/-- Full three-stage scattering cascade reduction: eliminating internal port waves reduces the
MISO transmitter/channel system to the scalar relation `b_RS = H_SISO * a_T`. -/
theorem miso_to_siso_cascade {N : ℕ} (S_T : Matrix (Fin N) (Fin N) ℂ)
    (s_RT : Fin N → ℂ) (S_R : ℂ)
    (S_F11 : ℂ) (s_F12 s_F21 : Fin N → ℂ) (S_F22 : Matrix (Fin N) (Fin N) ℂ)
    (S_M21 S_M22 : ℂ)
    (a_A b_A : Fin N → ℂ) (a_T a_F b_F b_RS : ℂ)
    (hH : Sum.elim b_A (fun _ ↦ b_RS) =
      unilateralChannelMatrix S_T s_RT S_R *ᵥ Sum.elim a_A (fun _ ↦ 0))
    (ha_A : a_A = a_F • s_F21 + S_F22 *ᵥ b_A)
    (hb_F : b_F = S_F11 * a_F + s_F12 ⬝ᵥ b_A)
    (ha_F : a_F = S_M21 * a_T + S_M22 * b_F)
    (hU : IsUnit (1 - S_F22 * S_T))
    (hDen : 1 - S_M22 * equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22 ≠ 0) :
    b_RS = equivalentSISOChannel s_RT S_T S_F11 s_F12 s_F21 S_F22 S_M21 S_M22 * a_T := by
  rw [unilateralChannelMatrix_mulVec] at hH
  have hb_A : b_A = S_T *ᵥ a_A := by
    ext i
    exact congr_fun hH (Sum.inl i)
  have hb_RS : b_RS = s_RT ⬝ᵥ a_A := congr_fun hH (Sum.inr 0)
  obtain ⟨ha_sol, hb_sol⟩ :=
    beamformer_cascade S_T S_F11 s_F12 s_F21 S_F22 a_A b_A a_F b_F hb_A ha_A hb_F hU
  have haF_sol := matching_cascade S_M21 S_M22
    (equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22) a_T a_F b_F ha_F hb_sol hDen
  rw [hb_RS, ha_sol, arrayIncidentWave_apply, dotProduct_smul, smul_eq_mul, haF_sol,
    matchingLoadWave_apply, equivalentSISOChannel_apply]
  ring

/-! ### Passivity, Power Loss Ratio, and SNR Reduction -/

/-- A square scattering matrix `S` is passive if the total reflected power never exceeds the
total incident power for any incident wave vector `x`. -/
def IsPassiveScattering {m : ℕ} (S : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ x : Fin m → ℂ, ∑ i, ‖(S *ᵥ x) i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2

theorem isPassiveScattering_def {m : ℕ} :
    @IsPassiveScattering m = fun S ↦
      ∀ x : Fin m → ℂ, ∑ i, ‖(S *ᵥ x) i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 := by rfl

@[simp]
theorem isPassiveScattering_iff {m : ℕ} (S : Matrix (Fin m) (Fin m) ℂ) :
    IsPassiveScattering S ↔ ∀ x : Fin m → ℂ, ∑ i, ‖(S *ᵥ x) i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 := by
  rfl

/-- A square scattering matrix `S` is strictly passive if every nonzero incident wave vector
`x` suffers strictly positive net power dissipation. -/
def IsStrictlyPassiveScattering {m : ℕ} (S : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ x : Fin m → ℂ, x ≠ 0 → ∑ i, ‖(S *ᵥ x) i‖ ^ 2 < ∑ i, ‖x i‖ ^ 2

theorem isStrictlyPassiveScattering_def {m : ℕ} :
    @IsStrictlyPassiveScattering m = fun S ↦
      ∀ x : Fin m → ℂ, x ≠ 0 → ∑ i, ‖(S *ᵥ x) i‖ ^ 2 < ∑ i, ‖x i‖ ^ 2 := by rfl

@[simp]
theorem isStrictlyPassiveScattering_iff {m : ℕ} (S : Matrix (Fin m) (Fin m) ℂ) :
    IsStrictlyPassiveScattering S ↔
      ∀ x : Fin m → ℂ, x ≠ 0 → ∑ i, ‖(S *ᵥ x) i‖ ^ 2 < ∑ i, ‖x i‖ ^ 2 := by
  rfl

/-- Every strictly passive scattering matrix is passive. -/
theorem IsStrictlyPassiveScattering.isPassiveScattering {m : ℕ} {S : Matrix (Fin m) (Fin m) ℂ}
    (hS : IsStrictlyPassiveScattering S) : IsPassiveScattering S := by
  rw [isPassiveScattering_iff]
  intro x
  by_cases hx : x = 0
  · subst hx; simp
  · exact (hS x hx).le

private theorem reindex_beamformer_mulVec_sumSq {N : ℕ} (S_F11 : ℂ) (s_F12 s_F21 : Fin N → ℂ)
    (S_F22 : Matrix (Fin N) (Fin N) ℂ) (a_F : ℂ) (b_A : Fin N → ℂ) :
    let e := (finSumFinEquiv : Fin 1 ⊕ Fin N ≃ Fin (1 + N))
    let S_F := Matrix.reindex e e (beamformerMatrix S_F11 s_F12 s_F21 S_F22)
    let x := Sum.elim (fun _ ↦ a_F) b_A ∘ e.symm
    (∑ k, ‖(S_F *ᵥ x) k‖ ^ 2 =
      ‖S_F11 * a_F + s_F12 ⬝ᵥ b_A‖ ^ 2 + ∑ i, ‖(a_F • s_F21 + S_F22 *ᵥ b_A) i‖ ^ 2) ∧
    (∑ k, ‖x k‖ ^ 2 = ‖a_F‖ ^ 2 + ∑ i, ‖b_A i‖ ^ 2) := by
  intro e S_F x
  have hmul : ∀ u : Fin 1 ⊕ Fin N,
      (S_F *ᵥ x) (e u) =
        (beamformerMatrix S_F11 s_F12 s_F21 S_F22 *ᵥ Sum.elim (fun _ ↦ a_F) b_A) u := by
    intro u
    simp only [S_F, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      e.symm_apply_apply]
    refine (Equiv.sum_comp e fun k ↦
      beamformerMatrix S_F11 s_F12 s_F21 S_F22 u (e.symm k) * x k).symm.trans ?_
    simp [x]
  have hsum_out : ∑ k, ‖(S_F *ᵥ x) k‖ ^ 2 =
      ‖S_F11 * a_F + s_F12 ⬝ᵥ b_A‖ ^ 2 + ∑ i, ‖(a_F • s_F21 + S_F22 *ᵥ b_A) i‖ ^ 2 := by
    calc ∑ k, ‖(S_F *ᵥ x) k‖ ^ 2
        = ∑ u : Fin 1 ⊕ Fin N, ‖(S_F *ᵥ x) (e u)‖ ^ 2 := (Equiv.sum_comp e _).symm
      _ = ∑ u : Fin 1 ⊕ Fin N,
            ‖(beamformerMatrix S_F11 s_F12 s_F21 S_F22 *ᵥ
              Sum.elim (fun _ ↦ a_F) b_A) u‖ ^ 2 := by
          refine Fintype.sum_congr _ _ fun u ↦ ?_
          rw [hmul u]
      _ = ‖S_F11 * a_F + s_F12 ⬝ᵥ b_A‖ ^ 2 +
            ∑ i, ‖(a_F • s_F21 + S_F22 *ᵥ b_A) i‖ ^ 2 := by
          rw [beamformerMatrix_mulVec, Fintype.sum_sum_type]
          simp
  have hsum_in : ∑ k, ‖x k‖ ^ 2 = ‖a_F‖ ^ 2 + ∑ i, ‖b_A i‖ ^ 2 := by
    calc ∑ k, ‖x k‖ ^ 2
        = ∑ u : Fin 1 ⊕ Fin N, ‖x (e u)‖ ^ 2 := (Equiv.sum_comp e _).symm
      _ = ∑ u : Fin 1 ⊕ Fin N, ‖Sum.elim (fun _ ↦ a_F) b_A u‖ ^ 2 := by
          refine Fintype.sum_congr _ _ fun u ↦ by simp [x]
      _ = ‖a_F‖ ^ 2 + ∑ i, ‖b_A i‖ ^ 2 := by
          rw [Fintype.sum_sum_type]; simp
  exact ⟨hsum_out, hsum_in⟩

private theorem equivalentLoadScattering_cascade_unit {N : ℕ} (S_T : Matrix (Fin N) (Fin N) ℂ)
    (S_F11 : ℂ) (s_F12 s_F21 : Fin N → ℂ) (S_F22 : Matrix (Fin N) (Fin N) ℂ)
    (hU : IsUnit (1 - S_F22 * S_T)) :
    let a_A := (1 - S_F22 * S_T)⁻¹ *ᵥ s_F21
    let b_A := S_T *ᵥ a_A
    (1 : ℂ) • s_F21 + S_F22 *ᵥ b_A = a_A ∧
      S_F11 * 1 + s_F12 ⬝ᵥ b_A = equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22 := by
  intro a_A b_A
  have hdet : IsUnit (1 - S_F22 * S_T).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have ha : (1 : ℂ) • s_F21 + S_F22 *ᵥ b_A = a_A := by
    have hmul : (1 - S_F22 * S_T) *ᵥ a_A = s_F21 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hmul
    rw [one_smul, ← hmul]
    simp [b_A]
  have hS : S_F11 * 1 + s_F12 ⬝ᵥ b_A =
      equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22 := by
    rw [mul_one, equivalentLoadScattering_apply]
  exact ⟨ha, hS⟩

private theorem beamformer_unit_input_powers {N : ℕ} (S_T : Matrix (Fin N) (Fin N) ℂ)
    (S_F11 : ℂ) (s_F12 s_F21 : Fin N → ℂ) (S_F22 : Matrix (Fin N) (Fin N) ℂ)
    (hU : IsUnit (1 - S_F22 * S_T)) :
    let e := (finSumFinEquiv : Fin 1 ⊕ Fin N ≃ Fin (1 + N))
    let S_F := Matrix.reindex e e (beamformerMatrix S_F11 s_F12 s_F21 S_F22)
    let a_A := (1 - S_F22 * S_T)⁻¹ *ᵥ s_F21
    let b_A := S_T *ᵥ a_A
    let x := Sum.elim (fun (_ : Fin 1) ↦ (1 : ℂ)) b_A ∘ e.symm
    (∑ k, ‖(S_F *ᵥ x) k‖ ^ 2 =
      ‖equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22‖ ^ 2 + ∑ i, ‖a_A i‖ ^ 2) ∧
    (∑ k, ‖x k‖ ^ 2 = 1 + ∑ i, ‖b_A i‖ ^ 2) := by
  intro e S_F a_A b_A x
  obtain ⟨ha, hS⟩ := equivalentLoadScattering_cascade_unit S_T S_F11 s_F12 s_F21 S_F22 hU
  obtain ⟨hsum_out, hsum_in⟩ :=
    reindex_beamformer_mulVec_sumSq S_F11 s_F12 s_F21 S_F22 1 b_A
  rw [hS, ha] at hsum_out
  rw [norm_one, one_pow] at hsum_in
  exact ⟨hsum_out, hsum_in⟩

/-- If both the analog beamforming network and the transmit antenna array are passive, then the
equivalent load scattering parameter satisfies `‖S_eq‖ ≤ 1`. -/
theorem equivalentLoadScattering_norm_le_one {N : ℕ}
    (S_T : Matrix (Fin N) (Fin N) ℂ) (S_F11 : ℂ) (s_F12 s_F21 : Fin N → ℂ)
    (S_F22 : Matrix (Fin N) (Fin N) ℂ)
    (hF : IsPassiveScattering
      (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (beamformerMatrix S_F11 s_F12 s_F21 S_F22)))
    (hT : IsPassiveScattering S_T)
    (hU : IsUnit (1 - S_F22 * S_T)) :
    ‖equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22‖ ≤ 1 := by
  obtain ⟨hsum_out, hsum_in⟩ := beamformer_unit_input_powers S_T S_F11 s_F12 s_F21 S_F22 hU
  let a_A := (1 - S_F22 * S_T)⁻¹ *ᵥ s_F21
  have hpassF := hF (Sum.elim (fun (_ : Fin 1) ↦ (1 : ℂ)) (S_T *ᵥ a_A) ∘ finSumFinEquiv.symm)
  have hsq : ‖equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22‖ ^ 2 ≤ 1 ^ 2 := by
    linarith [hsum_out, hsum_in, hpassF, hT a_A]
  nlinarith [norm_nonneg (equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22)]

/-- If the beamformer is passive, the transmit array is strictly passive, and the unit-input
array excitation `(I - S_F22 * S_T)⁻¹ *ᵥ s_F21` is nonzero, then `‖S_eq‖ < 1`. -/
theorem equivalentLoadScattering_norm_lt_one_of_strict_array {N : ℕ}
    (S_T : Matrix (Fin N) (Fin N) ℂ) (S_F11 : ℂ) (s_F12 s_F21 : Fin N → ℂ)
    (S_F22 : Matrix (Fin N) (Fin N) ℂ)
    (hF : IsPassiveScattering
      (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (beamformerMatrix S_F11 s_F12 s_F21 S_F22)))
    (hT : IsStrictlyPassiveScattering S_T)
    (hU : IsUnit (1 - S_F22 * S_T))
    (ha_ne : (1 - S_F22 * S_T)⁻¹ *ᵥ s_F21 ≠ 0) :
    ‖equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22‖ < 1 := by
  obtain ⟨hsum_out, hsum_in⟩ := beamformer_unit_input_powers S_T S_F11 s_F12 s_F21 S_F22 hU
  let b_A := S_T *ᵥ ((1 - S_F22 * S_T)⁻¹ *ᵥ s_F21)
  have hpassF := hF (Sum.elim (fun (_ : Fin 1) ↦ (1 : ℂ)) b_A ∘ finSumFinEquiv.symm)
  have hsq : ‖equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22‖ ^ 2 < 1 ^ 2 := by
    linarith [hsum_out, hsum_in, hpassF, hT _ ha_ne]
  nlinarith [norm_nonneg (equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22)]

/-- If the analog beamformer is strictly passive and the transmit array is passive, then
`‖S_eq‖ < 1`. -/
theorem equivalentLoadScattering_norm_lt_one_of_strict_beamformer {N : ℕ}
    (S_T : Matrix (Fin N) (Fin N) ℂ) (S_F11 : ℂ) (s_F12 s_F21 : Fin N → ℂ)
    (S_F22 : Matrix (Fin N) (Fin N) ℂ)
    (hF : IsStrictlyPassiveScattering
      (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (beamformerMatrix S_F11 s_F12 s_F21 S_F22)))
    (hT : IsPassiveScattering S_T)
    (hU : IsUnit (1 - S_F22 * S_T)) :
    ‖equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22‖ < 1 := by
  obtain ⟨hsum_out, hsum_in⟩ := beamformer_unit_input_powers S_T S_F11 s_F12 s_F21 S_F22 hU
  let a_A := (1 - S_F22 * S_T)⁻¹ *ᵥ s_F21
  have hx_ne : Sum.elim (fun (_ : Fin 1) ↦ (1 : ℂ)) (S_T *ᵥ a_A) ∘ finSumFinEquiv.symm ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 (finSumFinEquiv (Sum.inl 0))
    simp at h1
  have hsq : ‖equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22‖ ^ 2 < 1 ^ 2 := by
    linarith [hsum_out, hsum_in, hF _ hx_ne, hT a_A]
  nlinarith [norm_nonneg (equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22)]

private theorem matching_row_sumSq_le_one (S_M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : IsPassiveScattering S_M) :
    ‖S_M 1 0‖ ^ 2 + ‖S_M 1 1‖ ^ 2 ≤ 1 := by
  let x : Fin 2 → ℂ := ![star (S_M 1 0), star (S_M 1 1)]
  have hx : ∑ i, ‖x i‖ ^ 2 = ‖S_M 1 0‖ ^ 2 + ‖S_M 1 1‖ ^ 2 := by
    simp [x, Fin.sum_univ_two]
  have hrow : (S_M *ᵥ x) 1 = ((‖S_M 1 0‖ ^ 2 + ‖S_M 1 1‖ ^ 2 : ℝ) : ℂ) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, x, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hnorm1 : ‖(S_M *ᵥ x) 1‖ ^ 2 = (‖S_M 1 0‖ ^ 2 + ‖S_M 1 1‖ ^ 2) ^ 2 := by
    rw [hrow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpass := hM x
  rw [Fin.sum_univ_two, hx, hnorm1] at hpass
  have hr : 0 ≤ ‖S_M 1 0‖ ^ 2 + ‖S_M 1 1‖ ^ 2 := by positivity
  nlinarith [sq_nonneg ‖(S_M *ᵥ x) 0‖]

/-- If the two-port matching network `S_M` is passive and `‖S_eq‖ < 1`, then the matching
feedback denominator `1 - S_M 1 1 * S_eq` is nonzero. -/
theorem matching_denom_ne_zero_of_passive (S_M : Matrix (Fin 2) (Fin 2) ℂ) (S_eq : ℂ)
    (hM : IsPassiveScattering S_M) (hSeq : ‖S_eq‖ < 1) :
    1 - S_M 1 1 * S_eq ≠ 0 := by
  have hrow := matching_row_sumSq_le_one S_M hM
  have h11_sq : ‖S_M 1 1‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖S_M 1 0‖]
  have h11 : ‖S_M 1 1‖ ≤ 1 := by nlinarith [norm_nonneg (S_M 1 1)]
  intro hzero
  have heq : S_M 1 1 * S_eq = 1 := (sub_eq_zero.mp hzero).symm
  have hnorm : ‖S_M 1 1 * S_eq‖ = 1 := by rw [heq, norm_one]
  rw [norm_mul] at hnorm
  nlinarith [norm_nonneg S_eq]

/-- Power loss ratio `r²` measuring the fraction of available input power lost due to
reflection and dissipation in the matching network. -/
noncomputable def powerLossRatio (S_M21 S_M22 S_eq : ℂ) : ℝ :=
  1 - (‖S_M21‖ ^ 2 / ‖1 - S_M22 * S_eq‖ ^ 2) * (1 - ‖S_eq‖ ^ 2)

theorem powerLossRatio_def :
    powerLossRatio = fun S_M21 S_M22 S_eq ↦
      1 - (‖S_M21‖ ^ 2 / ‖1 - S_M22 * S_eq‖ ^ 2) * (1 - ‖S_eq‖ ^ 2) := by rfl

@[simp]
theorem powerLossRatio_apply (S_M21 S_M22 S_eq : ℂ) :
    powerLossRatio S_M21 S_M22 S_eq =
      1 - (‖S_M21‖ ^ 2 / ‖1 - S_M22 * S_eq‖ ^ 2) * (1 - ‖S_eq‖ ^ 2) := by rfl

/-- Transmission coefficient `T = (|S_M21|² / |1 - S_M22 * S_eq|²) * (1 - |S_eq|²)` measuring
the fraction of available source power delivered to the equivalent load. -/
noncomputable def transmissionCoeff (S_M21 S_M22 S_eq : ℂ) : ℝ :=
  (‖S_M21‖ ^ 2 / ‖1 - S_M22 * S_eq‖ ^ 2) * (1 - ‖S_eq‖ ^ 2)

theorem transmissionCoeff_def :
    transmissionCoeff = fun S_M21 S_M22 S_eq ↦
      (‖S_M21‖ ^ 2 / ‖1 - S_M22 * S_eq‖ ^ 2) * (1 - ‖S_eq‖ ^ 2) := by rfl

@[simp]
theorem transmissionCoeff_apply (S_M21 S_M22 S_eq : ℂ) :
    transmissionCoeff S_M21 S_M22 S_eq =
      (‖S_M21‖ ^ 2 / ‖1 - S_M22 * S_eq‖ ^ 2) * (1 - ‖S_eq‖ ^ 2) := by rfl

/-- The transmission coefficient equals `1 - powerLossRatio`. -/
theorem transmissionCoeff_eq_one_sub_powerLossRatio (S_M21 S_M22 S_eq : ℂ) :
    transmissionCoeff S_M21 S_M22 S_eq = 1 - powerLossRatio S_M21 S_M22 S_eq := by
  simp [transmissionCoeff_apply, powerLossRatio_apply]

/-- Stochastic interpretation of the power loss ratio: `1 - E[|a_F|² - |b_F|²] / E[|a_T|²]`
for any positive-power random transmit wave `a_T`. -/
theorem powerLossRatio_eq_stochastic {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a_T a_F b_F : Ω → ℂ) (S_M21 S_M22 S_eq : ℂ)
    (hpos : 0 < ∫ ω, ‖a_T ω‖ ^ 2 ∂μ)
    (ha_F : a_F = (S_M21 / (1 - S_M22 * S_eq)) • a_T)
    (hb_F : b_F = S_eq • a_F) :
    1 - (∫ ω, (‖a_F ω‖ ^ 2 - ‖b_F ω‖ ^ 2) ∂μ) / (∫ ω, ‖a_T ω‖ ^ 2 ∂μ) =
      powerLossRatio S_M21 S_M22 S_eq := by
  let c : ℂ := S_M21 / (1 - S_M22 * S_eq)
  have hpoint : ∀ ω, ‖a_F ω‖ ^ 2 - ‖b_F ω‖ ^ 2 =
      (‖c‖ ^ 2 * (1 - ‖S_eq‖ ^ 2)) * ‖a_T ω‖ ^ 2 := by
    intro ω
    have h1 : a_F ω = c * a_T ω := congr_fun ha_F ω
    have h2 : b_F ω = S_eq * a_F ω := congr_fun hb_F ω
    simp only [h2, h1, norm_mul, mul_pow]
    ring
  have hint_eq : ∫ ω, (‖a_F ω‖ ^ 2 - ‖b_F ω‖ ^ 2) ∂μ =
      (‖c‖ ^ 2 * (1 - ‖S_eq‖ ^ 2)) * ∫ ω, ‖a_T ω‖ ^ 2 ∂μ := by
    simp_rw [hpoint]
    exact integral_const_mul _ _
  rw [hint_eq, mul_div_cancel_right₀ _ hpos.ne', powerLossRatio_apply]
  have hc : ‖c‖ ^ 2 = ‖S_M21‖ ^ 2 / ‖1 - S_M22 * S_eq‖ ^ 2 := by
    simp only [c, norm_div, div_pow]
  rw [hc]

/-- When `‖S_eq‖ ≤ 1`, the transmission coefficient is nonnegative. -/
theorem transmissionCoeff_nonneg (S_M21 S_M22 S_eq : ℂ) (hSeq : ‖S_eq‖ ≤ 1) :
    0 ≤ transmissionCoeff S_M21 S_M22 S_eq := by
  rw [transmissionCoeff_apply]
  have h1 : 0 ≤ 1 - ‖S_eq‖ ^ 2 := by nlinarith [norm_nonneg S_eq]
  positivity

/-- When the matching network `S_M` is passive and `‖S_eq‖ < 1`, the transmission coefficient
satisfies `T ≤ 1`. -/
theorem transmissionCoeff_le_one_of_passive (S_M : Matrix (Fin 2) (Fin 2) ℂ) (S_eq : ℂ)
    (hM : IsPassiveScattering S_M) (hSeq : ‖S_eq‖ < 1) :
    transmissionCoeff (S_M 1 0) (S_M 1 1) S_eq ≤ 1 := by
  have hden := matching_denom_ne_zero_of_passive S_M S_eq hM hSeq
  have hrow := matching_row_sumSq_le_one S_M hM
  have hid : ‖1 - S_M 1 1 * S_eq‖ ^ 2 - (1 - ‖S_M 1 1‖ ^ 2) * (1 - ‖S_eq‖ ^ 2) =
      ‖S_M 1 1 - star S_eq‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hbound : (1 - ‖S_M 1 1‖ ^ 2) * (1 - ‖S_eq‖ ^ 2) ≤ ‖1 - S_M 1 1 * S_eq‖ ^ 2 := by
    linarith [sq_nonneg ‖S_M 1 1 - star S_eq‖]
  have h1Seq : 0 ≤ 1 - ‖S_eq‖ ^ 2 := by nlinarith [norm_nonneg S_eq]
  have hnum : ‖S_M 1 0‖ ^ 2 * (1 - ‖S_eq‖ ^ 2) ≤ ‖1 - S_M 1 1 * S_eq‖ ^ 2 := by
    calc ‖S_M 1 0‖ ^ 2 * (1 - ‖S_eq‖ ^ 2)
        ≤ (1 - ‖S_M 1 1‖ ^ 2) * (1 - ‖S_eq‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) h1Seq
      _ ≤ ‖1 - S_M 1 1 * S_eq‖ ^ 2 := hbound
  have hden_pos : 0 < ‖1 - S_M 1 1 * S_eq‖ ^ 2 := by positivity
  rw [transmissionCoeff_apply, div_mul_eq_mul_div, div_le_one hden_pos]
  exact hnum

/-- Ideal lossless spectral SNR `(‖hGain‖² / (1 - ‖S_eq‖²)) * (eS / n0)` achieved when
`T = 1`. -/
noncomputable def idealSNR (hGain S_eq : ℂ) (eS n0 : ℝ) : ℝ :=
  (‖hGain‖ ^ 2 / (1 - ‖S_eq‖ ^ 2)) * (eS / n0)

theorem idealSNR_def :
    idealSNR = fun hGain S_eq eS n0 ↦ (‖hGain‖ ^ 2 / (1 - ‖S_eq‖ ^ 2)) * (eS / n0) := by rfl

@[simp]
theorem idealSNR_apply (hGain S_eq : ℂ) (eS n0 : ℝ) :
    idealSNR hGain S_eq eS n0 = (‖hGain‖ ^ 2 / (1 - ‖S_eq‖ ^ 2)) * (eS / n0) := by rfl

/-- Unmatched spectral SNR `‖hGain‖² * (eS / n0)` when the transmit source is connected
directly to the equivalent load without a matching network. -/
noncomputable def noMatchSNR (hGain : ℂ) (eS n0 : ℝ) : ℝ :=
  ‖hGain‖ ^ 2 * (eS / n0)

theorem noMatchSNR_def :
    noMatchSNR = fun hGain eS n0 ↦ ‖hGain‖ ^ 2 * (eS / n0) := by rfl

@[simp]
theorem noMatchSNR_apply (hGain : ℂ) (eS n0 : ℝ) :
    noMatchSNR hGain eS n0 = ‖hGain‖ ^ 2 * (eS / n0) := by rfl

/-- The spectral SNR of the cascaded MISO link factors as `idealSNR` multiplied by the
transmission coefficient `transmissionCoeff`, whenever `‖S_eq‖ ≠ 1`. -/
theorem snr_eq_idealSNR_mul_transmissionCoeff {N : ℕ} (s_RT : Fin N → ℂ)
    (S_T : Matrix (Fin N) (Fin N) ℂ) (S_F11 : ℂ) (s_F12 s_F21 : Fin N → ℂ)
    (S_F22 : Matrix (Fin N) (Fin N) ℂ) (S_M21 S_M22 : ℂ) (pT n0 : ℝ)
    (hSeq : ‖equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22‖ ≠ 1) :
    spectralSNR
        (‖equivalentSISOChannel s_RT S_T S_F11 s_F12 s_F21 S_F22 S_M21 S_M22‖ ^ 2 * pT) n0 =
      idealSNR (idealChannelGain s_RT S_T S_F22 s_F21)
          (equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22) pT n0 *
        transmissionCoeff S_M21 S_M22
          (equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22) := by
  let S_eq := equivalentLoadScattering S_T S_F11 s_F12 s_F21 S_F22
  have h1Seq : 1 - ‖S_eq‖ ^ 2 ≠ 0 := by
    intro h0
    have hsq : ‖S_eq‖ ^ 2 = 1 := by linarith
    have hnorm : ‖S_eq‖ = 1 := by
      nlinarith [norm_nonneg S_eq]
    exact hSeq hnorm
  simp only [spectralSNR_apply, equivalentSISOChannel_apply, idealSNR_apply,
    idealChannelGain_apply, transmissionCoeff_apply, norm_div, norm_mul, div_pow, mul_pow]
  change (‖s_RT ⬝ᵥ ((1 - S_F22 * S_T)⁻¹ *ᵥ s_F21)‖ ^ 2 * ‖S_M21‖ ^ 2 /
      ‖1 - S_M22 * S_eq‖ ^ 2 * pT) / n0 =
    ‖s_RT ⬝ᵥ ((1 - S_F22 * S_T)⁻¹ *ᵥ s_F21)‖ ^ 2 / (1 - ‖S_eq‖ ^ 2) * (pT / n0) *
      (‖S_M21‖ ^ 2 / ‖1 - S_M22 * S_eq‖ ^ 2 * (1 - ‖S_eq‖ ^ 2))
  field_simp [h1Seq]

/-- The unmatched SNR equals `idealSNR` reduced by the mismatch factor `1 - ‖S_eq‖²`. -/
theorem noMatchSNR_eq_idealSNR_mul (hGain S_eq : ℂ) (eS n0 : ℝ) (hSeq : ‖S_eq‖ ≠ 1) :
    noMatchSNR hGain eS n0 = idealSNR hGain S_eq eS n0 * (1 - ‖S_eq‖ ^ 2) := by
  have h1Seq : 1 - ‖S_eq‖ ^ 2 ≠ 0 := by
    intro h0
    have hsq : ‖S_eq‖ ^ 2 = 1 := by linarith
    exact hSeq (by nlinarith [norm_nonneg S_eq])
  simp only [noMatchSNR_apply, idealSNR_apply]
  field_simp [h1Seq]

/-- Upper bound on the achievable passband rate: for any physically realizable matching
network satisfying `0 ≤ trans f ≤ 1` on `[fMin, fMax]`, the achievable rate cannot exceed the
ideal lossless rate. -/
theorem achievableRate_le_idealRate (snrIdeal trans : ℝ → ℝ) (fMin fMax : ℝ)
    (hSNR : ∀ f ∈ Set.Icc fMin fMax, 0 ≤ snrIdeal f)
    (hT0 : ∀ f ∈ Set.Icc fMin fMax, 0 ≤ trans f)
    (hT1 : ∀ f ∈ Set.Icc fMin fMax, trans f ≤ 1)
    (hint1 : IntegrableOn (fun f ↦ Real.logb 2 (1 + snrIdeal f * trans f))
      (Set.Icc fMin fMax))
    (hint2 : IntegrableOn (fun f ↦ Real.logb 2 (1 + snrIdeal f))
      (Set.Icc fMin fMax)) :
    passbandRate (fun f ↦ snrIdeal f * trans f) fMin fMax ≤
      passbandRate snrIdeal fMin fMax := by
  rw [passbandRate_apply, passbandRate_apply]
  refine setIntegral_mono_on hint1 hint2 measurableSet_Icc fun f hf ↦ ?_
  have h0 : 0 ≤ snrIdeal f * trans f := mul_nonneg (hSNR f hf) (hT0 f hf)
  have hle : snrIdeal f * trans f ≤ snrIdeal f :=
    mul_le_of_le_one_right (hSNR f hf) (hT1 f hf)
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

end Papers.arxiv_2310_09723
