module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Teng, Wannian An, Chen Dong, Xiaoqi
   Qin, Xiaodong Xu, "Performance Analysis of MDMA-Based Cooperative MRC Networks with Relays in
   Dissimilar Rayleigh Fading Channels", arXiv:2311.15593 (v1),
   https://arxiv.org/abs/2311.15593. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# MDMA Cooperative MRC Relay Network: System Model and Direct Outage

Formalizes Section II and the direct-link, relay-decoding, and total-probability step-2 outage
expressions of Section III of Teng, An, Dong, Qin, and Xu, *Performance Analysis of MDMA-Based
Cooperative MRC Networks with Relays in Dissimilar Rayleigh Fading Channels* (`arXiv:2311.15593v1`).

## Main declarations

- `Papers.arxiv_2311_15593.CooperativeRelayNetwork`: Network geometry and transmission parameters
  for a two-source (`S1`, `S2`), `m`-relay (`R_1, ..., R_m`), single-destination (`D`) cooperative
  network with path-loss exponent `α`, transmit power `P_S`, noise variance `N_0`, target rate
  `R_0`, total bit budget `B_t`, and shared semantic information ratio `η`.
- `Papers.arxiv_2311_15593.properComplexGaussianScalar`,
  `Papers.arxiv_2311_15593.receivedSignal`, `Papers.arxiv_2311_15593.receivedSnr`:
  Complex Gaussian Rayleigh fading law `CN(0, d^(-α))`, AWGN received signal, and instantaneous
  SNR `P_S * ‖h‖^2 / N_0`.
- `Papers.arxiv_2311_15593.hasLaw_norm_sq_of_properComplexGaussian` and
  `Papers.arxiv_2311_15593.hasLaw_receivedSnr_of_properComplexGaussian`: Derivation of the
  exponential channel-gain squared-norm and SNR distributions from `CN(0, d^(-α))`.
- `Papers.arxiv_2311_15593.outageProbStep1_eq`,
  `Papers.arxiv_2311_15593.relayFailureProb_eq`,
  `Papers.arxiv_2311_15593.measureReal_decodingSet_eq`, and
  `Papers.arxiv_2311_15593.condOutageStep2_measureReal_eq_sum`: Closed-form Phase I step-1
  direct outage probability, relay failure probability, decoding-set probabilities, and conditional
  step-2 total-probability decomposition over nonempty decoding sets.

## Source correspondence

- `conference_101719.tex`: Section II (line 99; Eqs. 1–10) and
  Section III (Eqs. 11–13, 15, 41).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for convolution-indexing and
state-transition-matrix boundary notes in downstream modules.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal ComplexOrder

namespace Papers.arxiv_2311_15593

public section

noncomputable section

/-- Parameters of a two-source, `m`-relay, single-destination MDMA cooperative decode-and-forward
network over dissimilar Rayleigh fading channels. -/
@[ext]
structure CooperativeRelayNetwork (m : ℕ) where
  /-- Distance from source 1 to destination. -/
  dS1D : ℝ
  /-- Distance from source 2 to destination. -/
  dS2D : ℝ
  /-- Distances from source 1 to each relay. -/
  dS1R : Fin m → ℝ
  /-- Distances from source 2 to each relay. -/
  dS2R : Fin m → ℝ
  /-- Distances from each relay to destination. -/
  dRD : Fin m → ℝ
  /-- Path-loss exponent `α`. -/
  alpha : ℝ
  /-- Node transmit power `P_S`. -/
  powerS : ℝ
  /-- Additive white Gaussian noise variance `N_0`. -/
  noiseVar : ℝ
  /-- Target data transmission rate `R_0`. -/
  targetRate : ℝ
  /-- Total information bit budget `B_t`. -/
  totalBits : ℝ
  /-- Ratio `η = B_s / B_t` of shared semantic information bits to total bits. -/
  sharedRatio : ℝ
  /-- Positivity of source-1-to-destination distance. -/
  dS1D_pos : 0 < dS1D
  /-- Positivity of source-2-to-destination distance. -/
  dS2D_pos : 0 < dS2D
  /-- Positivity of source-1-to-relay distances. -/
  dS1R_pos : ∀ i, 0 < dS1R i
  /-- Positivity of source-2-to-relay distances. -/
  dS2R_pos : ∀ i, 0 < dS2R i
  /-- Positivity of relay-to-destination distances. -/
  dRD_pos : ∀ i, 0 < dRD i
  /-- Positivity of path-loss exponent `α`. -/
  alpha_pos : 0 < alpha
  /-- Positivity of transmit power `P_S`. -/
  powerS_pos : 0 < powerS
  /-- Positivity of noise variance `N_0`. -/
  noiseVar_pos : 0 < noiseVar
  /-- Positivity of target transmission rate `R_0`. -/
  targetRate_pos : 0 < targetRate
  /-- Positivity of total bit budget `B_t`. -/
  totalBits_pos : 0 < totalBits
  /-- Shared semantic bit ratio lies in `[0, 1]`. -/
  sharedRatio_mem_Icc : sharedRatio ∈ Set.Icc (0 : ℝ) 1

namespace CooperativeRelayNetwork

variable {m : ℕ} (P : CooperativeRelayNetwork m)

/-- Transmit signal-to-noise ratio `P_S / N_0`. -/
def snr : ℝ := P.powerS / P.noiseVar

lemma snr_def : P.snr = P.powerS / P.noiseVar := (rfl)

lemma snr_pos : 0 < P.snr := div_pos P.powerS_pos P.noiseVar_pos

/-- Network SNR decoding threshold `2 ^ R_0 - 1`. -/
def snrThreshold : ℝ := (2 : ℝ) ^ P.targetRate - 1

lemma snrThreshold_def : P.snrThreshold = (2 : ℝ) ^ P.targetRate - 1 := (rfl)

lemma snrThreshold_pos : 0 < P.snrThreshold := by
  rw [snrThreshold_def, sub_pos]
  exact Real.one_lt_rpow (by norm_num) P.targetRate_pos

/-- Number of shared semantic information bits `η * B_t`. -/
def sharedBits : ℝ := P.sharedRatio * P.totalBits

lemma sharedBits_def : P.sharedBits = P.sharedRatio * P.totalBits := (rfl)

/-- Number of personalized semantic information bits `(1 - η) * B_t`. -/
def personalizedBits : ℝ := (1 - P.sharedRatio) * P.totalBits

lemma personalizedBits_def : P.personalizedBits = (1 - P.sharedRatio) * P.totalBits := (rfl)

/-- Number of time slots `⌈η B_t / R_0⌉` required for shared information. -/
def sharedSlots : ℕ := Nat.ceil (P.sharedBits / P.targetRate)

lemma sharedSlots_def : P.sharedSlots = Nat.ceil (P.sharedBits / P.targetRate) := (rfl)

/-- Number of time slots `⌈(1 - η) B_t / R_0⌉` required for personalized information. -/
def personalizedSlots : ℕ := Nat.ceil (P.personalizedBits / P.targetRate)

lemma personalizedSlots_def :
    P.personalizedSlots = Nat.ceil (P.personalizedBits / P.targetRate) := (rfl)

lemma sharedSlots_pos (hη : 0 < P.sharedRatio) : 0 < P.sharedSlots := by
  rw [sharedSlots_def, Nat.ceil_pos]
  exact div_pos (mul_pos hη P.totalBits_pos) P.targetRate_pos

lemma personalizedSlots_pos (hη : P.sharedRatio < 1) : 0 < P.personalizedSlots := by
  rw [personalizedSlots_def, Nat.ceil_pos]
  exact div_pos (mul_pos (sub_pos.mpr hη) P.totalBits_pos) P.targetRate_pos

/-- Exponential fading rate `d_{S1D}^α / SNR` of the direct source-1-to-destination SNR. -/
def rateS1D : ℝ := P.dS1D ^ P.alpha / P.snr

lemma rateS1D_def : P.rateS1D = P.dS1D ^ P.alpha / P.snr := (rfl)

lemma rateS1D_pos : 0 < P.rateS1D :=
  div_pos (Real.rpow_pos_of_pos P.dS1D_pos _) P.snr_pos

/-- Exponential fading rate `d_{S2D}^α / SNR` of the direct source-2-to-destination SNR. -/
def rateS2D : ℝ := P.dS2D ^ P.alpha / P.snr

lemma rateS2D_def : P.rateS2D = P.dS2D ^ P.alpha / P.snr := (rfl)

lemma rateS2D_pos : 0 < P.rateS2D :=
  div_pos (Real.rpow_pos_of_pos P.dS2D_pos _) P.snr_pos

/-- Exponential fading rate `d_{S1Ri}^α / SNR` of the source-1-to-relay SNR. -/
def rateS1R (i : Fin m) : ℝ := P.dS1R i ^ P.alpha / P.snr

lemma rateS1R_def (i : Fin m) : P.rateS1R i = P.dS1R i ^ P.alpha / P.snr := (rfl)

lemma rateS1R_pos (i : Fin m) : 0 < P.rateS1R i :=
  div_pos (Real.rpow_pos_of_pos (P.dS1R_pos i) _) P.snr_pos

/-- Exponential fading rate `d_{S2Ri}^α / SNR` of the source-2-to-relay SNR. -/
def rateS2R (i : Fin m) : ℝ := P.dS2R i ^ P.alpha / P.snr

lemma rateS2R_def (i : Fin m) : P.rateS2R i = P.dS2R i ^ P.alpha / P.snr := (rfl)

lemma rateS2R_pos (i : Fin m) : 0 < P.rateS2R i :=
  div_pos (Real.rpow_pos_of_pos (P.dS2R_pos i) _) P.snr_pos

/-- Exponential fading rate `d_{RiD}^α / SNR` of the relay-to-destination SNR. -/
def rateRD (i : Fin m) : ℝ := P.dRD i ^ P.alpha / P.snr

lemma rateRD_def (i : Fin m) : P.rateRD i = P.dRD i ^ P.alpha / P.snr := (rfl)

lemma rateRD_pos (i : Fin m) : 0 < P.rateRD i :=
  div_pos (Real.rpow_pos_of_pos (P.dRD_pos i) _) P.snr_pos

/-- Closed-form direct-link outage probability `1 - exp (-rateS1D * Γ_th)` for source 1. -/
def outageStep1S1 : ℝ := 1 - Real.exp (-(P.rateS1D * P.snrThreshold))

lemma outageStep1S1_def :
    P.outageStep1S1 = 1 - Real.exp (-(P.rateS1D * P.snrThreshold)) := (rfl)

lemma outageStep1S1_mem_Ioo : P.outageStep1S1 ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [outageStep1S1_def, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · linarith [Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr (mul_pos P.rateS1D_pos P.snrThreshold_pos))]
  · linarith [Real.exp_pos (-(P.rateS1D * P.snrThreshold))]

/-- Closed-form direct-link outage probability `1 - exp (-rateS2D * Γ_th)` for source 2. -/
def outageStep1S2 : ℝ := 1 - Real.exp (-(P.rateS2D * P.snrThreshold))

lemma outageStep1S2_def :
    P.outageStep1S2 = 1 - Real.exp (-(P.rateS2D * P.snrThreshold)) := (rfl)

lemma outageStep1S2_mem_Ioo : P.outageStep1S2 ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [outageStep1S2_def, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · linarith [Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr (mul_pos P.rateS2D_pos P.snrThreshold_pos))]
  · linarith [Real.exp_pos (-(P.rateS2D * P.snrThreshold))]

/-- Closed-form source-1-to-relay decoding failure probability `1 - exp (-rateS1R i * Γ_th)`. -/
def relayFailProbS1 (i : Fin m) : ℝ := 1 - Real.exp (-(P.rateS1R i * P.snrThreshold))

lemma relayFailProbS1_def (i : Fin m) :
    P.relayFailProbS1 i = 1 - Real.exp (-(P.rateS1R i * P.snrThreshold)) := (rfl)

lemma relayFailProbS1_mem_Ioo (i : Fin m) : P.relayFailProbS1 i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [relayFailProbS1_def, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
      (mul_pos (P.rateS1R_pos i) P.snrThreshold_pos))]
  · linarith [Real.exp_pos (-(P.rateS1R i * P.snrThreshold))]

/-- Closed-form source-2-to-relay decoding failure probability `1 - exp (-rateS2R i * Γ_th)`. -/
def relayFailProbS2 (i : Fin m) : ℝ := 1 - Real.exp (-(P.rateS2R i * P.snrThreshold))

lemma relayFailProbS2_def (i : Fin m) :
    P.relayFailProbS2 i = 1 - Real.exp (-(P.rateS2R i * P.snrThreshold)) := (rfl)

lemma relayFailProbS2_mem_Ioo (i : Fin m) : P.relayFailProbS2 i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [relayFailProbS2_def, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
      (mul_pos (P.rateS2R_pos i) P.snrThreshold_pos))]
  · linarith [Real.exp_pos (-(P.rateS2R i * P.snrThreshold))]

/-- Source-swap involution exchanging source 1 and source 2 distances and shared/personalized
ratio `η ↦ 1 - η`. -/
def swapSources : CooperativeRelayNetwork m where
  dS1D := P.dS2D
  dS2D := P.dS1D
  dS1R := P.dS2R
  dS2R := P.dS1R
  dRD := P.dRD
  alpha := P.alpha
  powerS := P.powerS
  noiseVar := P.noiseVar
  targetRate := P.targetRate
  totalBits := P.totalBits
  sharedRatio := 1 - P.sharedRatio
  dS1D_pos := P.dS2D_pos
  dS2D_pos := P.dS1D_pos
  dS1R_pos := P.dS2R_pos
  dS2R_pos := P.dS1R_pos
  dRD_pos := P.dRD_pos
  alpha_pos := P.alpha_pos
  powerS_pos := P.powerS_pos
  noiseVar_pos := P.noiseVar_pos
  targetRate_pos := P.targetRate_pos
  totalBits_pos := P.totalBits_pos
  sharedRatio_mem_Icc := ⟨sub_nonneg.mpr P.sharedRatio_mem_Icc.2,
    sub_le_self 1 P.sharedRatio_mem_Icc.1⟩

@[simp]
lemma swapSources_dS1D : P.swapSources.dS1D = P.dS2D := by rw [swapSources]

@[simp]
lemma swapSources_dS2D : P.swapSources.dS2D = P.dS1D := by rw [swapSources]

@[simp]
lemma swapSources_dS1R : P.swapSources.dS1R = P.dS2R := by rw [swapSources]

@[simp]
lemma swapSources_dS2R : P.swapSources.dS2R = P.dS1R := by rw [swapSources]

@[simp]
lemma swapSources_dRD : P.swapSources.dRD = P.dRD := by rw [swapSources]

@[simp]
lemma swapSources_alpha : P.swapSources.alpha = P.alpha := by rw [swapSources]

@[simp]
lemma swapSources_powerS : P.swapSources.powerS = P.powerS := by rw [swapSources]

@[simp]
lemma swapSources_noiseVar : P.swapSources.noiseVar = P.noiseVar := by rw [swapSources]

@[simp]
lemma swapSources_targetRate : P.swapSources.targetRate = P.targetRate := by rw [swapSources]

@[simp]
lemma swapSources_snr : P.swapSources.snr = P.snr := by
  rw [snr_def, snr_def, swapSources_powerS, swapSources_noiseVar]

@[simp]
lemma swapSources_snrThreshold : P.swapSources.snrThreshold = P.snrThreshold := by
  rw [snrThreshold_def, snrThreshold_def, swapSources_targetRate]

@[simp]
lemma swapSources_rateS1D : P.swapSources.rateS1D = P.rateS2D := by
  rw [rateS1D_def, rateS2D_def, swapSources_dS1D, swapSources_alpha, swapSources_snr]

@[simp]
lemma swapSources_rateS1R (i : Fin m) : P.swapSources.rateS1R i = P.rateS2R i := by
  rw [rateS1R_def, rateS2R_def, swapSources_dS1R, swapSources_alpha, swapSources_snr]

@[simp]
lemma swapSources_rateRD (i : Fin m) : P.swapSources.rateRD i = P.rateRD i := by
  rw [rateRD_def, rateRD_def, swapSources_dRD, swapSources_alpha, swapSources_snr]

end CooperativeRelayNetwork

/-- Centered circularly symmetric complex Gaussian distribution `CN(0, v)` on `ℂ` with complex
variance `v`. -/
def properComplexGaussianScalar (v : ℝ) : Measure ℂ :=
  (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
    (Matrix.diagonal fun _ : Unit ↦ (v : ℂ))).map (fun f ↦ f ())

lemma properComplexGaussianScalar_def (v : ℝ) :
    properComplexGaussianScalar v =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (v : ℂ))).map (fun f ↦ f ()) := (rfl)

/-- Complex baseband AWGN channel output `y = √P_S * h * x_S + n`. -/
def receivedSignal (powerS : ℝ) (h xS n : ℂ) : ℂ :=
  (Real.sqrt powerS : ℂ) * h * xS + n

lemma receivedSignal_def (powerS : ℝ) (h xS n : ℂ) :
    receivedSignal powerS h xS n = (Real.sqrt powerS : ℂ) * h * xS + n := (rfl)

/-- Instantaneous received SNR `P_S * ‖h‖^2 / N_0` for a unit-energy symbol (`‖x_S‖ = 1`). -/
def receivedSnr (powerS noiseVar : ℝ) (h : ℂ) : ℝ :=
  powerS * ‖h‖ ^ 2 / noiseVar

lemma receivedSnr_def (powerS noiseVar : ℝ) (h : ℂ) :
    receivedSnr powerS noiseVar h = powerS * ‖h‖ ^ 2 / noiseVar := (rfl)

/-- For any unit-energy transmitted symbol (`‖x_S‖ = 1`) and `0 ≤ P_S`, the noiseless received
signal power equals `P_S * ‖h‖^2`. -/
lemma norm_sq_signal_part {powerS : ℝ} (hP : 0 ≤ powerS) (h xS : ℂ) (hx : ‖xS‖ = 1) :
    ‖(Real.sqrt powerS : ℂ) * h * xS‖ ^ 2 = powerS * ‖h‖ ^ 2 := by
  rw [norm_mul, norm_mul, hx, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt hP]

/-- If `h ~ CN(0, d^(-α))` with `0 < d`, then the squared channel gain `‖h‖^2` has the exponential
law `Exp(d^α)`. -/
theorem hasLaw_norm_sq_of_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → ℂ} {d alpha : ℝ} (hd : 0 < d)
    (hlaw : HasLaw h (properComplexGaussianScalar (d ^ (-alpha))) μ) :
    HasLaw (fun ω ↦ ‖h ω‖ ^ 2) (expMeasure (d ^ alpha)) μ := by
  have hv_nonneg : 0 ≤ d ^ (-alpha) := (Real.rpow_pos_of_pos hd _).le
  have hv_pos : 0 < d ^ (-alpha) := Real.rpow_pos_of_pos hd _
  have hC : (Matrix.diagonal fun _ : Unit ↦ ((d ^ (-alpha) : ℝ) : ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro _
    exact Complex.zero_le_real.mpr hv_nonneg
  have hmap_base := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Unit → ℂ) hC ()
  have hmap_sq : (properComplexGaussianScalar (d ^ (-alpha))).map (fun z : ℂ ↦ ‖z‖ ^ 2) =
      expMeasure (d ^ alpha) := by
    rw [properComplexGaussianScalar_def, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : ((fun z : ℂ ↦ ‖z‖ ^ 2) ∘ fun f : Unit → ℂ ↦ f ()) =
        fun f : Unit → ℂ ↦ ‖f () - (0 : Unit → ℂ) ()‖ ^ 2 := by
      ext f
      simp
    rw [hcomp, hmap_base]
    simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re]
    rw [TauCeti.Probability.expMeasure_map_const_mul hv_pos, Real.rpow_neg hd.le, div_inv_eq_mul,
      one_mul]
  exact (HasLaw.mk (by fun_prop) hmap_sq).fun_comp hlaw

/-- Under Rayleigh fading `h ~ CN(0, d^(-α))`, the instantaneous received SNR
`γ = P_S * ‖h‖^2 / N_0` follows `Exp(d^α / (P_S / N_0))`. -/
theorem hasLaw_receivedSnr_of_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → ℂ} {d alpha powerS noiseVar : ℝ} (hd : 0 < d) (hP : 0 < powerS) (hN : 0 < noiseVar)
    (hlaw : HasLaw h (properComplexGaussianScalar (d ^ (-alpha))) μ) :
    HasLaw (fun ω ↦ receivedSnr powerS noiseVar (h ω))
      (expMeasure (d ^ alpha / (powerS / noiseVar))) μ := by
  have hsq := hasLaw_norm_sq_of_properComplexGaussian hd hlaw
  have hsnr : 0 < powerS / noiseVar := div_pos hP hN
  have hscale : HasLaw (fun x : ℝ ↦ (powerS / noiseVar) * x)
      (expMeasure (d ^ alpha / (powerS / noiseVar))) (expMeasure (d ^ alpha)) :=
    { aemeasurable := (measurable_const_mul _).aemeasurable
      map_eq := TauCeti.Probability.expMeasure_map_const_mul hsnr }
  have heq : (fun ω ↦ receivedSnr powerS noiseVar (h ω)) =
      (fun x ↦ (powerS / noiseVar) * x) ∘ (fun ω ↦ ‖h ω‖ ^ 2) := by
    ext ω
    simp [receivedSnr_def, div_mul_eq_mul_div]
  rw [heq]
  exact hscale.comp hsq

/-- Under an exponential squared-gain law `|h|^2 ~ Exp(d^α)`, the instantaneous received SNR
`γ = P_S * |h|^2 / N_0` follows `Exp(d^α / (P_S / N_0))`. -/
theorem hasLaw_snr_of_unitExp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {sqGain : Ω → ℝ} {d alpha powerS noiseVar : ℝ}
    (hP : 0 < powerS) (hN : 0 < noiseVar)
    (hlaw : HasLaw sqGain (expMeasure (d ^ alpha)) μ) :
    HasLaw (fun ω ↦ powerS * sqGain ω / noiseVar)
      (expMeasure (d ^ alpha / (powerS / noiseVar))) μ := by
  have hsnr : 0 < powerS / noiseVar := div_pos hP hN
  have hscale : HasLaw (fun x : ℝ ↦ (powerS / noiseVar) * x)
      (expMeasure (d ^ alpha / (powerS / noiseVar))) (expMeasure (d ^ alpha)) :=
    { aemeasurable := (measurable_const_mul _).aemeasurable
      map_eq := TauCeti.Probability.expMeasure_map_const_mul hsnr }
  have heq : (fun ω ↦ powerS * sqGain ω / noiseVar) =
      (fun x ↦ (powerS / noiseVar) * x) ∘ sqGain := by
    ext ω
    simp [div_mul_eq_mul_div]
  rw [heq]
  exact hscale.comp hlaw

/-- Helper lemma: for `X ~ Exp(r)` (`0 < r`) and `0 ≤ x`,
`μ.real {ω | X ω < x} = 1 - exp (-r * x)`. -/
private lemma measureReal_lt_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    (hlaw : HasLaw X (expMeasure r) μ) :
    μ.real {ω | X ω < x} = 1 - Real.exp (-(r * x)) := by
  have _ : NullSingletonClass (expMeasure r) := TauCeti.Probability.nullSingletonClass_expMeasure r
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h1 : μ.real {ω | X ω < x} = (expMeasure r).real (Set.Iio x) :=
    hlaw.measureReal_eq measurableSet_Iio
  rw [h1, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real, cdf_expMeasure_eq hr, ite_eq_left hx]

/-- Phase I step-1 direct-link outage probability: for `γ_{S1D} ~ Exp(rateS1D)`,
`ℙ(γ_{S1D} < Γ_th) = 1 - exp (-rateS1D * Γ_th)`. -/
theorem outageProbStep1_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (P : CooperativeRelayNetwork m) {γS1D : Ω → ℝ}
    (hlaw : HasLaw γS1D (expMeasure P.rateS1D) μ) :
    μ.real {ω | γS1D ω < P.snrThreshold} = P.outageStep1S1 :=
  measureReal_lt_of_hasLaw_expMeasure P.rateS1D_pos P.snrThreshold_pos.le hlaw

/-- Phase I step-1 direct-link outage probability directly from the complex Gaussian channel
`h_{S1D} ~ CN(0, d_{S1D}^(-α))`. -/
theorem outageProbStep1_eq_of_channel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (P : CooperativeRelayNetwork m) {hS1D : Ω → ℂ}
    (hlaw : HasLaw hS1D (properComplexGaussianScalar (P.dS1D ^ (-P.alpha))) μ) :
    μ.real {ω | receivedSnr P.powerS P.noiseVar (hS1D ω) < P.snrThreshold} = P.outageStep1S1 :=
  outageProbStep1_eq P (hasLaw_receivedSnr_of_properComplexGaussian P.dS1D_pos P.powerS_pos
    P.noiseVar_pos hlaw)

/-- Phase II source-2 step-1 direct-link outage probability: for `γ_{S2D} ~ Exp(rateS2D)`,
`ℙ(γ_{S2D} < Γ_th) = 1 - exp (-rateS2D * Γ_th)`. -/
theorem outageProbStep1S2_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (P : CooperativeRelayNetwork m) {γS2D : Ω → ℝ}
    (hlaw : HasLaw γS2D (expMeasure P.rateS2D) μ) :
    μ.real {ω | γS2D ω < P.snrThreshold} = P.outageStep1S2 :=
  measureReal_lt_of_hasLaw_expMeasure P.rateS2D_pos P.snrThreshold_pos.le hlaw

/-- Relay decoding failure probability for source 1:
`A_i = ℙ(γ_{S1Ri} < Γ_th) = 1 - exp (-rateS1R i * Γ_th)`. -/
theorem relayFailureProb_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (P : CooperativeRelayNetwork m) (i : Fin m) {γS1Ri : Ω → ℝ}
    (hlaw : HasLaw γS1Ri (expMeasure (P.rateS1R i)) μ) :
    μ.real {ω | γS1Ri ω < P.snrThreshold} = P.relayFailProbS1 i :=
  measureReal_lt_of_hasLaw_expMeasure (P.rateS1R_pos i) P.snrThreshold_pos.le hlaw

/-- Relay decoding failure probability for source 2:
`Â_i = ℙ(γ_{S2Ri} < Γ_th) = 1 - exp (-rateS2R i * Γ_th)`. -/
theorem relayFailureProbS2_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (P : CooperativeRelayNetwork m) (i : Fin m) {γS2Ri : Ω → ℝ}
    (hlaw : HasLaw γS2Ri (expMeasure (P.rateS2R i)) μ) :
    μ.real {ω | γS2Ri ω < P.snrThreshold} = P.relayFailProbS2 i :=
  measureReal_lt_of_hasLaw_expMeasure (P.rateS2R_pos i) P.snrThreshold_pos.le hlaw

/-- Random decoding set `C(ω)` of relays `i : Fin m` whose received SNR meets the decoding
threshold `Γ_th ≤ γ_{SR_i}(ω)`. -/
def decodingSet {Ω : Type*} {m : ℕ} (γSR : Fin m → Ω → ℝ) (Γth : ℝ) (ω : Ω) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i ↦ Γth ≤ γSR i ω

lemma decodingSet_def {Ω : Type*} {m : ℕ} (γSR : Fin m → Ω → ℝ) (Γth : ℝ) (ω : Ω) :
    decodingSet γSR Γth ω =
      @Finset.filter (Fin m) (fun i ↦ Γth ≤ γSR i ω) (Classical.decPred _) Finset.univ :=
  (rfl)

@[simp]
lemma mem_decodingSet_iff {Ω : Type*} {m : ℕ} {γSR : Fin m → Ω → ℝ} {Γth : ℝ} {ω : Ω}
    {i : Fin m} : i ∈ decodingSet γSR Γth ω ↔ Γth ≤ γSR i ω := by
  classical
  simp [decodingSet_def]

/-- Measurability of the decoding-set map `ω ↦ decodingSet γSR Γth ω` when each coordinate
`γSR i` is measurable. -/
lemma measurable_decodingSet {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {γSR : Fin m → Ω → ℝ}
    (hγSR : ∀ i, Measurable (γSR i)) (Γth : ℝ) :
    Measurable (decodingSet γSR Γth) := by
  refine measurable_to_countable fun ω₀ ↦ ?_
  set C : Finset (Fin m) := decodingSet γSR Γth ω₀
  have h_eq : decodingSet γSR Γth ⁻¹' {C} =
      (⋂ i ∈ C, {ω | Γth ≤ γSR i ω}) ∩ (⋂ i ∈ Finset.univ \ C, {ω | ¬ Γth ≤ γSR i ω}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.ext_iff, mem_decodingSet_iff,
      Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨fun i hi ↦ (h i).mpr hi, fun i hi hle ↦ hi ((h i).mp hle)⟩
    · intro h i
      exact ⟨fun hle ↦ by_contra fun hi ↦ h.2 i hi hle, h.1 i⟩
  rw [h_eq]
  exact MeasurableSet.inter
    (Finset.measurableSet_biInter C fun i _ ↦ measurableSet_le measurable_const (hγSR i))
    (Finset.measurableSet_biInter _ fun i _ ↦
      (measurableSet_le measurable_const (hγSR i)).compl)

/-- Exact probability of a given relay decoding subset `C = S` under mutually independent
exponentially distributed source-to-relay SNRs `γ_{SR_i} ~ Exp(r_{SR,i})`. -/
theorem measureReal_decodingSet_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {γSR : Fin m → Ω → ℝ} {rSR : Fin m → ℝ} {Γth : ℝ}
    (hrSR : ∀ i, 0 < rSR i) (hΓ : 0 ≤ Γth) (hindep : iIndepFun γSR P)
    (hlaw : ∀ i, HasLaw (γSR i) (expMeasure (rSR i)) P) (S : Finset (Fin m)) :
    P.real {ω | decodingSet γSR Γth ω = S} =
      (∏ j ∈ S, Real.exp (-(rSR j * Γth))) *
        (∏ k ∈ Finset.univ \ S, (1 - Real.exp (-(rSR k * Γth)))) := by
  classical
  let g : Fin m → Ω → ℝ := fun i ↦ (hlaw i).aemeasurable.mk (γSR i)
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦ (hlaw i).aemeasurable.measurable_mk
  have hg_ae : ∀ i, γSR i =ᵐ[P] g i := fun i ↦ (hlaw i).aemeasurable.ae_eq_mk
  have hg_indep : iIndepFun g P := hindep.congr hg_ae
  have hg_law : ∀ i, HasLaw (g i) (expMeasure (rSR i)) P :=
    fun i ↦ (hlaw i).congr (hg_ae i).symm
  have h_ae_set : {ω | decodingSet γSR Γth ω = S} =ᵐ[P] {ω | decodingSet g Γth ω = S} := by
    have h_all : ∀ᵐ ω ∂P, ∀ i, γSR i ω = g i ω := ae_all_iff.mpr hg_ae
    filter_upwards [h_all] with ω hω
    have heq : decodingSet γSR Γth ω = decodingSet g Γth ω := by
      ext i
      simp only [mem_decodingSet_iff, hω i]
    simp [heq]
  rw [measureReal_congr h_ae_set]
  let sets : Fin m → Set ℝ := fun i ↦ if i ∈ S then Set.Ici Γth else Set.Iio Γth
  have hsets_meas : ∀ i, MeasurableSet (sets i) := fun i ↦ by
    by_cases hi : i ∈ S <;> simp [sets, hi]
  have h_pre : {ω | decodingSet g Γth ω = S} = ⋂ i : Fin m, g i ⁻¹' sets i := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_decodingSet_iff, Set.mem_iInter,
      Set.mem_preimage, sets]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, Set.mem_Ici]
        exact (h i).mpr hi
      · simp only [hi, ↓reduceIte, Set.mem_Iio]
        exact not_le.mp fun hle ↦ hi ((h i).mp hle)
    · intro h i
      have hi := h i
      by_cases hiS : i ∈ S
      · simp only [hiS, ↓reduceIte, Set.mem_Ici] at hi
        exact iff_of_true hi hiS
      · simp only [hiS, ↓reduceIte, Set.mem_Iio] at hi
        exact iff_of_false (not_le.mpr hi) hiS
  have h_meas_prod : P (⋂ i : Fin m, g i ⁻¹' sets i) = ∏ i : Fin m, P (g i ⁻¹' sets i) :=
    hg_indep.meas_iInter fun i ↦ ⟨sets i, hsets_meas i, rfl⟩
  rw [h_pre, measureReal_def, h_meas_prod, ENNReal.toReal_prod]
  have h_coord : ∀ i : Fin m,
      (P (g i ⁻¹' sets i)).toReal =
        if i ∈ S then Real.exp (-(rSR i * Γth)) else 1 - Real.exp (-(rSR i * Γth)) := by
    intro i
    by_cases hi : i ∈ S
    · simp only [sets, hi, ↓reduceIte]
      have h_lt : P.real {ω | g i ω < Γth} = 1 - Real.exp (-(rSR i * Γth)) :=
        measureReal_lt_of_hasLaw_expMeasure (hrSR i) hΓ (hg_law i)
      have h_compl : g i ⁻¹' Set.Ici Γth = {ω | g i ω < Γth}ᶜ := by
        ext ω
        simp
      rw [← measureReal_def, h_compl,
        measureReal_compl (measurableSet_lt (hg_meas i) measurable_const), probReal_univ, h_lt]
      ring
    · simp only [sets, hi, ↓reduceIte]
      have h_lt : P.real {ω | g i ω < Γth} = 1 - Real.exp (-(rSR i * Γth)) :=
        measureReal_lt_of_hasLaw_expMeasure (hrSR i) hΓ (hg_law i)
      simpa [measureReal_def, Set.preimage, Set.mem_Iio] using h_lt
  simp_rw [h_coord, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
  congr 1
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext i
  simp [Finset.mem_sdiff]

/-- Probability of the empty relay decoding set `C = ∅`:
`ℙ(C = ∅) = ∏ i, (1 - exp (-r_{SR,i} * Γ_th))`. -/
theorem measureReal_decodingSet_empty_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {γSR : Fin m → Ω → ℝ} {rSR : Fin m → ℝ} {Γth : ℝ}
    (hrSR : ∀ i, 0 < rSR i) (hΓ : 0 ≤ Γth) (hindep : iIndepFun γSR P)
    (hlaw : ∀ i, HasLaw (γSR i) (expMeasure (rSR i)) P) :
    P.real {ω | decodingSet γSR Γth ω = ∅} =
      ∏ i : Fin m, (1 - Real.exp (-(rSR i * Γth))) := by
  simpa using measureReal_decodingSet_eq hrSR hΓ hindep hlaw ∅

/-- Probability of a nonempty relay decoding set `C ≠ ∅`:
`ℙ(C ≠ ∅) = 1 - ∏ i, (1 - exp (-r_{SR,i} * Γ_th))`. -/
theorem measureReal_decodingSet_nonempty_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {γSR : Fin m → Ω → ℝ} {rSR : Fin m → ℝ} {Γth : ℝ}
    (hrSR : ∀ i, 0 < rSR i) (hΓ : 0 ≤ Γth) (hindep : iIndepFun γSR P)
    (hlaw : ∀ i, HasLaw (γSR i) (expMeasure (rSR i)) P) :
    P.real {ω | decodingSet γSR Γth ω ≠ ∅} =
      1 - ∏ i : Fin m, (1 - Real.exp (-(rSR i * Γth))) := by
  classical
  let g : Fin m → Ω → ℝ := fun i ↦ (hlaw i).aemeasurable.mk (γSR i)
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦ (hlaw i).aemeasurable.measurable_mk
  have hg_ae : ∀ i, γSR i =ᵐ[P] g i := fun i ↦ (hlaw i).aemeasurable.ae_eq_mk
  have h_ae_set : {ω | decodingSet γSR Γth ω = ∅} =ᵐ[P] {ω | decodingSet g Γth ω = ∅} := by
    have h_all : ∀ᵐ ω ∂P, ∀ i, γSR i ω = g i ω := ae_all_iff.mpr hg_ae
    filter_upwards [h_all] with ω hω
    have heq : decodingSet γSR Γth ω = decodingSet g Γth ω := by
      ext i
      simp only [mem_decodingSet_iff, hω i]
    simp [heq]
  have h_meas_empty : MeasurableSet {ω | decodingSet g Γth ω = ∅} :=
    measurable_decodingSet hg_meas Γth (measurableSet_singleton ∅)
  have h_compl : {ω | decodingSet γSR Γth ω ≠ ∅} = {ω | decodingSet γSR Γth ω = ∅}ᶜ := rfl
  rw [h_compl, measureReal_congr h_ae_set.compl, measureReal_compl h_meas_empty, probReal_univ,
    ← measureReal_congr h_ae_set, measureReal_decodingSet_empty_eq hrSR hΓ hindep hlaw]

/-- Total-probability partition of the nonempty-decoding-set step-2 MRC outage event
`{γ_{S1D} + ∑_{R_i ∈ C} γ_{R_i D} < Γ_th} ∩ {C ≠ ∅}` over all nonempty subsets `C ⊆ Fin m`. -/
theorem outageEventStep2_measureReal_eq_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m : ℕ} (γS1D : Ω → ℝ) (γSR γRD : Fin m → Ω → ℝ) (Γth : ℝ)
    (hγS1D : Measurable γS1D) (hγSR : ∀ i, Measurable (γSR i))
    (hγRD : ∀ i, Measurable (γRD i)) :
    μ.real ({ω | γS1D ω + ∑ i ∈ decodingSet γSR Γth ω, γRD i ω < Γth} ∩
      {ω | decodingSet γSR Γth ω ≠ ∅}) =
      ∑ C ∈ Finset.univ.powerset.erase ∅,
        μ.real ({ω | γS1D ω + ∑ i ∈ C, γRD i ω < Γth} ∩
          {ω | decodingSet γSR Γth ω = C}) := by
  classical
  have h_meas_C : Measurable (decodingSet γSR Γth) := measurable_decodingSet hγSR Γth
  have h_part : ({ω | γS1D ω + ∑ i ∈ decodingSet γSR Γth ω, γRD i ω < Γth} ∩
      {ω | decodingSet γSR Γth ω ≠ ∅}) =
      ⋃ C ∈ Finset.univ.powerset.erase ∅,
        ({ω | γS1D ω + ∑ i ∈ C, γRD i ω < Γth} ∩ {ω | decodingSet γSR Γth ω = C}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ne_eq, Set.mem_iUnion, Finset.mem_erase,
      Finset.mem_powerset, Finset.subset_univ, and_true, exists_prop]
    constructor
    · rintro ⟨hlt, hne⟩
      exact ⟨decodingSet γSR Γth ω, hne, hlt, rfl⟩
    · rintro ⟨C, hne, hlt, rfl⟩
      exact ⟨hlt, hne⟩
  rw [h_part, measureReal_biUnion_finset]
  · intro C _ D _ hCD
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hCD ?_
    exact h1.2.symm.trans h2.2
  · intro C _
    refine MeasurableSet.inter ?_ (h_meas_C (measurableSet_singleton C))
    exact measurableSet_lt
      (hγS1D.add (Finset.measurable_fun_sum C fun i _ ↦ hγRD i)) measurable_const

/-- Total-probability decomposition of the conditional step-2 outage probability given direct-link
failure `{γ_{S1D} < Γ_th}` and a nonempty decoding set `{C ≠ ∅}`: when `γ_{SR}` is independent of
`(γ_{S1D}, γ_{RD})`, conditioning factors cleanly over nonempty decoding sets `S ⊆ Fin m`. -/
theorem condOutageStep2_measureReal_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {γS1D : Ω → ℝ} {γSR γRD : Fin m → Ω → ℝ} {Γth : ℝ}
    (hγS1D : Measurable γS1D) (hγSR : ∀ i, Measurable (γSR i))
    (hγRD : ∀ i, Measurable (γRD i))
    (hindep : IndepFun (fun ω i ↦ γSR i ω) (fun ω ↦ (γS1D ω, fun i ↦ γRD i ω)) P)
    (hD_pos : P.real {ω | γS1D ω < Γth} ≠ 0) :
    P.real ({ω | γS1D ω + ∑ i ∈ decodingSet γSR Γth ω, γRD i ω < Γth} ∩
        {ω | γS1D ω < Γth} ∩ {ω | decodingSet γSR Γth ω ≠ ∅}) /
      P.real ({ω | γS1D ω < Γth} ∩ {ω | decodingSet γSR Γth ω ≠ ∅}) =
      (∑ S ∈ Finset.univ.powerset.erase ∅,
        (P.real ({ω | γS1D ω + ∑ i ∈ S, γRD i ω < Γth} ∩ {ω | γS1D ω < Γth}) /
          P.real {ω | γS1D ω < Γth}) * P.real {ω | decodingSet γSR Γth ω = S}) /
        (1 - P.real {ω | decodingSet γSR Γth ω = ∅}) := by
  classical
  have h_meas_C : Measurable (decodingSet γSR Γth) := measurable_decodingSet hγSR Γth
  have h_meas_D : MeasurableSet {ω | γS1D ω < Γth} := measurableSet_lt hγS1D measurable_const
  have h_D_comap : MeasurableSet[(inferInstance : MeasurableSpace (ℝ × (Fin m → ℝ))).comap
      (fun ω ↦ (γS1D ω, fun i ↦ γRD i ω))] {ω | γS1D ω < Γth} :=
    ⟨{p : ℝ × (Fin m → ℝ) | p.1 < Γth}, measurableSet_lt measurable_fst measurable_const, rfl⟩
  have h_f_meas : Measurable (fun v : Fin m → ℝ ↦ Finset.univ.filter (fun i ↦ Γth ≤ v i)) := by
    let f : (Fin m → ℝ) → Finset (Fin m) := fun v ↦ Finset.univ.filter (fun i ↦ Γth ≤ v i)
    refine measurable_to_countable fun v₀ ↦ ?_
    set C : Finset (Fin m) := f v₀
    have h_eq : f ⁻¹' {C} =
        (⋂ i ∈ C, {v : Fin m → ℝ | Γth ≤ v i}) ∩
          (⋂ i ∈ Finset.univ \ C, {v : Fin m → ℝ | ¬ Γth ≤ v i}) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.ext_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff,
        Set.mem_ofPred_eq, f]
      constructor
      · intro h
        exact ⟨fun i hi ↦ (h i).mpr hi, fun i hi hle ↦ hi ((h i).mp hle)⟩
      · intro h i
        exact ⟨fun hle ↦ by_contra fun hi ↦ h.2 i hi hle, h.1 i⟩
    rw [h_eq]
    exact MeasurableSet.inter
      (Finset.measurableSet_biInter C fun i _ ↦
        measurableSet_le measurable_const (measurable_pi_apply i))
      (Finset.measurableSet_biInter _ fun i _ ↦
        (measurableSet_le measurable_const (measurable_pi_apply i)).compl)
  have h_C_ne_comap : MeasurableSet[(inferInstance : MeasurableSpace (Fin m → ℝ)).comap
      (fun ω i ↦ γSR i ω)] {ω | decodingSet γSR Γth ω ≠ ∅} := by
    refine ⟨{v : Fin m → ℝ | Finset.univ.filter (fun i ↦ Γth ≤ v i) ≠ ∅},
      h_f_meas (measurableSet_singleton ∅).compl, ?_⟩
    ext ω
    simp [decodingSet_def]
  have h_denom :
      P.real ({ω | γS1D ω < Γth} ∩ {ω | decodingSet γSR Γth ω ≠ ∅}) =
        P.real {ω | γS1D ω < Γth} * P.real {ω | decodingSet γSR Γth ω ≠ ∅} := by
    have h_inter := hindep.symm.meas_inter h_D_comap h_C_ne_comap
    simp only [measureReal_def, h_inter, ENNReal.toReal_mul]
  have h_compl_C :
      1 - P.real {ω | decodingSet γSR Γth ω = ∅} = P.real {ω | decodingSet γSR Γth ω ≠ ∅} := by
    have h_meas_empty : MeasurableSet {ω | decodingSet γSR Γth ω = ∅} :=
      h_meas_C (measurableSet_singleton ∅)
    have h_ne : {ω | decodingSet γSR Γth ω ≠ ∅} = {ω | decodingSet γSR Γth ω = ∅}ᶜ := rfl
    rw [h_ne, measureReal_compl h_meas_empty, probReal_univ]
  have h_part :
      ({ω | γS1D ω + ∑ i ∈ decodingSet γSR Γth ω, γRD i ω < Γth} ∩ {ω | γS1D ω < Γth} ∩
          {ω | decodingSet γSR Γth ω ≠ ∅}) =
        ⋃ S ∈ Finset.univ.powerset.erase ∅,
          ({ω | γS1D ω + ∑ i ∈ S, γRD i ω < Γth} ∩ {ω | γS1D ω < Γth} ∩
            {ω | decodingSet γSR Γth ω = S}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ne_eq, Set.mem_iUnion, Finset.mem_erase,
      Finset.mem_powerset, Finset.subset_univ, and_true, exists_prop]
    constructor
    · rintro ⟨⟨hlt, hD⟩, hne⟩
      exact ⟨decodingSet γSR Γth ω, hne, ⟨hlt, hD⟩, rfl⟩
    · rintro ⟨S, hne, ⟨hlt, hD⟩, rfl⟩
      exact ⟨⟨hlt, hD⟩, hne⟩
  have h_num :
      P.real ({ω | γS1D ω + ∑ i ∈ decodingSet γSR Γth ω, γRD i ω < Γth} ∩
          {ω | γS1D ω < Γth} ∩ {ω | decodingSet γSR Γth ω ≠ ∅}) =
        ∑ S ∈ Finset.univ.powerset.erase ∅,
          P.real ({ω | γS1D ω + ∑ i ∈ S, γRD i ω < Γth} ∩ {ω | γS1D ω < Γth}) *
            P.real {ω | decodingSet γSR Γth ω = S} := by
    rw [h_part, measureReal_biUnion_finset]
    · refine Finset.sum_congr rfl fun S _ ↦ ?_
      have h_S_comap :
          MeasurableSet[(inferInstance : MeasurableSpace (Fin m → ℝ)).comap (fun ω i ↦ γSR i ω)]
            {ω | decodingSet γSR Γth ω = S} := by
        refine ⟨{v : Fin m → ℝ | Finset.univ.filter (fun i ↦ Γth ≤ v i) = S},
          h_f_meas (measurableSet_singleton S), ?_⟩
        ext ω
        simp [decodingSet_def]
      have h_E_comap :
          MeasurableSet[(inferInstance : MeasurableSpace (ℝ × (Fin m → ℝ))).comap
            (fun ω ↦ (γS1D ω, fun i ↦ γRD i ω))]
            ({ω | γS1D ω + ∑ i ∈ S, γRD i ω < Γth} ∩ {ω | γS1D ω < Γth}) := by
        refine ⟨{q : ℝ × (Fin m → ℝ) | q.1 + ∑ i ∈ S, q.2 i < Γth} ∩
            {q : ℝ × (Fin m → ℝ) | q.1 < Γth}, ?_, rfl⟩
        exact (measurableSet_lt (measurable_fst.add
          (Finset.measurable_fun_sum S fun i _ ↦ (measurable_pi_apply i).comp measurable_snd))
          measurable_const).inter (measurableSet_lt measurable_fst measurable_const)
      have h_inter := hindep.symm.meas_inter h_E_comap h_S_comap
      simp only [measureReal_def, h_inter, ENNReal.toReal_mul]
    · intro S _ T _ hST
      refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hST ?_
      exact h1.2.symm.trans h2.2
    · intro S _
      refine MeasurableSet.inter ?_ (h_meas_C (measurableSet_singleton S))
      exact (measurableSet_lt
        (hγS1D.add (Finset.measurable_fun_sum S fun i _ ↦ hγRD i)) measurable_const).inter h_meas_D
  rw [h_num, h_denom, h_compl_C]
  have h_terms :
      (∑ S ∈ Finset.univ.powerset.erase ∅,
        P.real ({ω | γS1D ω + ∑ i ∈ S, γRD i ω < Γth} ∩ {ω | γS1D ω < Γth}) *
          P.real {ω | decodingSet γSR Γth ω = S}) =
        P.real {ω | γS1D ω < Γth} * ∑ S ∈ Finset.univ.powerset.erase ∅,
          (P.real ({ω | γS1D ω + ∑ i ∈ S, γRD i ω < Γth} ∩ {ω | γS1D ω < Γth}) /
            P.real {ω | γS1D ω < Γth}) * P.real {ω | decodingSet γSR Γth ω = S} := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hD_pos]
  rw [h_terms, mul_div_mul_left _ _ hD_pos]

end

end

end Papers.arxiv_2311_15593
