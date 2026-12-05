module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sapna Thapar, Deepak Mishra, and Ravikant Saini, "Secure Transmission in NOMA-enabled Industrial
IoT with Resource-Constrained Untrusted Devices", arXiv:2308.08800 (v1),
https://arxiv.org/abs/2308.08800v1. Original paper copyright (c) 2023 Sapna Thapar, Deepak Mishra,
and Ravikant Saini, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Exponential

/-!
# NOMA-Enabled IIoT System Model and Secrecy Rates (`arXiv:2308.08800v1`)

Formalization of Section II (*NOMA-enabled IIoT with Untrusted Devices*) of Sapna Thapar, Deepak
Mishra, and Ravikant Saini, *Secure Transmission in NOMA-enabled Industrial IoT with
Resource-Constrained Untrusted Devices*, `arXiv:2308.08800v1`
(`R1.tex`).

The network consists of a single-antenna base station serving two untrusted single-antenna IIoT
devices $U_1$ (`0 : Fin 2`) and $U_2$ (`1 : Fin 2`) over Rayleigh-faded channels with linear
residual interference (RI) from imperfect successive interference cancellation (SIC).

## Main declarations

* `InformationTheory.NOMA.otherDevice`: opposite device index map (`0 ↦ 1`, `1 ↦ 0`) on `Fin 2`.
* `InformationTheory.NOMA.pathLossMean`, `InformationTheory.NOMA.rayleighPowerMeasure`: exponential
  channel power gain law with mean $\lambda_n = L_p d_n^{-e}$ and unit mass on $(0, \infty)$.
* `InformationTheory.NOMA.transmitSNR`, `InformationTheory.NOMA.channelPowerGain`: transmit SNR
  $\rho_t = P_t / \sigma^2$ and channel power gain $|h_n|^2 = \|h_n\|^2$.
* `InformationTheory.NOMA.superposedSignal`, `InformationTheory.NOMA.receivedSignal`: baseband NOMA
  superposition coding and AWGN channel reception.
* `InformationTheory.NOMA.DecodingOrder`, `InformationTheory.NOMA.decodingMatrix`,
  `InformationTheory.NOMA.decodingOrderOne`, `InformationTheory.NOMA.decodingOrderTwo`,
  `InformationTheory.NOMA.decodingOrderThree`, `InformationTheory.NOMA.decodingOrderFour`,
  `InformationTheory.NOMA.allDecodingOrders`, `InformationTheory.NOMA.secureDecodingOrders`:
  column-permutation representation of $2 \times 2$ SIC decoding orders, enumeration of all four
  orders $\mathbb{D}$, and the secure subset $\mathbb{S} = \{\mathbf{D}_2, \mathbf{D}_4\}$.
* `InformationTheory.NOMA.sigPowerCoeff`, `InformationTheory.NOMA.interfPowerCoeff`: signal and
  imperfect-SIC residual interference power coefficients matching Table 1.
* `InformationTheory.NOMA.sinr`, `InformationTheory.NOMA.dataRate`,
  `InformationTheory.NOMA.secrecyRate`, `InformationTheory.NOMA.minSecrecyRate`,
  `InformationTheory.NOMA.IsJointlySecure`: received SINR, Shannon data rate, physical-layer
  secrecy rate, secrecy fairness objective, and joint security predicate, together with
  complex-channel convenience wrappers (`sinrComplex`, `dataRateComplex`, `secrecyRateComplex`,
  `minSecrecyRateComplex`, `IsJointlySecureComplex`).

## Source correspondence

* Section `\label{network_model}` (lines 88–102): `otherDevice`, `pathLossMean`,
  `rayleighPowerMeasure`, `channelPowerGain`.
* Section `\label{NOMA_principle}` (lines 104–117, Equations `(1)`–`(2)`): `superposedSignal`,
  `receivedSignal`.
* Section `\label{total_decoding_orders}` (lines 119–121): `DecodingOrder`, `decodingMatrix`,
  `decodingOrderOne`–`decodingOrderFour`, `allDecodingOrders`.
* Section `\label{achievable_secrecyrates}` and Table `\label{table1}` (lines 122–159,
  Equations `(3)`–`(5)`): `transmitSNR`, `sigPowerCoeff`, `interfPowerCoeff`, `sinr`, `dataRate`,
  `secrecyRate`, `minSecrecyRate`, `IsJointlySecure`, and complex-channel wrappers.
* Remark `\label{remark3}` (lines 245–247): `secureDecodingOrders`.

## Formalization Notes

None.
-/

@[expose] public section

namespace InformationTheory.NOMA

/-! ### Device Indexing -/

/-- The opposite device index in a two-device NOMA network (`0 ↦ 1`, `1 ↦ 0`). -/
def otherDevice (n : Fin 2) : Fin 2 := 1 - n

/-- Definitional equation for `otherDevice`. -/
theorem otherDevice_def (n : Fin 2) : otherDevice n = 1 - n := rfl

/-- The device opposite to `0` is `1`. -/
@[simp, grind =]
theorem otherDevice_zero : otherDevice 0 = 1 := rfl

/-- The device opposite to `1` is `0`. -/
@[simp, grind =]
theorem otherDevice_one : otherDevice 1 = 0 := rfl

/-- Applying `otherDevice` twice recovers the original device index. -/
@[simp, grind =]
theorem otherDevice_otherDevice (n : Fin 2) : otherDevice (otherDevice n) = n := by
  fin_cases n <;> rfl

/-- Each device is distinct from its opposite device. -/
@[simp]
theorem otherDevice_ne (n : Fin 2) : otherDevice n ≠ n := by
  fin_cases n <;> decide

/-- Each device is distinct from its opposite device (symmetric form). -/
@[simp]
theorem ne_otherDevice (n : Fin 2) : n ≠ otherDevice n :=
  (otherDevice_ne n).symm

/-- Equality `otherDevice n = m` is equivalent to `n ≠ m` on `Fin 2`. -/
theorem otherDevice_eq_iff (n m : Fin 2) : otherDevice n = m ↔ n ≠ m := by
  fin_cases n <;> fin_cases m <;> decide

/-- Equality `n = otherDevice m` is equivalent to `n ≠ m` on `Fin 2`. -/
theorem eq_otherDevice_iff (n m : Fin 2) : n = otherDevice m ↔ n ≠ m := by
  fin_cases n <;> fin_cases m <;> decide

/-! ### Channel Model and Transmit SNR -/

/-- Mean parameter $\lambda_n = L_p d_n^{-e}$ of the exponential channel power gain distribution
for path loss constant `Lp`, distance `d`, and path loss exponent `e`. -/
noncomputable def pathLossMean (Lp d e : ℝ) : ℝ := Lp * d ^ (-e)

/-- Definitional equation for `pathLossMean`. -/
theorem pathLossMean_def (Lp d e : ℝ) : pathLossMean Lp d e = Lp * d ^ (-e) := rfl

/-- The path loss mean parameter is positive when `0 < Lp` and `0 < d`. -/
theorem pathLossMean_pos {Lp d e : ℝ} (hLp : 0 < Lp) (hd : 0 < d) :
    0 < pathLossMean Lp d e :=
  mul_pos hLp (Real.rpow_pos_of_pos hd (-e))

/-- The path loss mean parameter is nonnegative when `0 ≤ Lp` and `0 ≤ d`. -/
theorem pathLossMean_nonneg {Lp d e : ℝ} (hLp : 0 ≤ Lp) (hd : 0 ≤ d) :
    0 ≤ pathLossMean Lp d e :=
  mul_nonneg hLp (Real.rpow_nonneg hd (-e))

/-- Exponential probability measure on `ℝ` with mean `pathLossMean Lp d e` (rate
`(pathLossMean Lp d e)⁻¹`), modeling the Rayleigh-faded channel power gain $|h_n|^2$. -/
noncomputable def rayleighPowerMeasure (Lp d e : ℝ) : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.expMeasure (pathLossMean Lp d e)⁻¹

/-- Definitional equation for `rayleighPowerMeasure`. -/
theorem rayleighPowerMeasure_def (Lp d e : ℝ) :
    rayleighPowerMeasure Lp d e = ProbabilityTheory.expMeasure (pathLossMean Lp d e)⁻¹ := rfl

/-- `rayleighPowerMeasure Lp d e` is a probability measure when `0 < Lp` and `0 < d`. -/
theorem isProbabilityMeasure_rayleighPowerMeasure {Lp d e : ℝ} (hLp : 0 < Lp) (hd : 0 < d) :
    MeasureTheory.IsProbabilityMeasure (rayleighPowerMeasure Lp d e) :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr (pathLossMean_pos hLp hd))

/-- Under `rayleighPowerMeasure Lp d e` with `0 < Lp` and `0 < d`, the channel power gain is
strictly positive with probability `1`. -/
theorem rayleighPowerMeasure_Ioi_zero {Lp d e : ℝ} (hLp : 0 < Lp) (hd : 0 < d) :
    rayleighPowerMeasure Lp d e (Set.Ioi 0) = 1 := by
  have hprob : MeasureTheory.IsProbabilityMeasure (rayleighPowerMeasure Lp d e) :=
    isProbabilityMeasure_rayleighPowerMeasure hLp hd
  have hr : 0 < (pathLossMean Lp d e)⁻¹ := inv_pos.mpr (pathLossMean_pos hLp hd)
  have _ := ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hic : rayleighPowerMeasure Lp d e (Set.Iic 0) = 0 := by
    rw [rayleighPowerMeasure_def, ← ProbabilityTheory.ofReal_cdf _ 0,
      ProbabilityTheory.cdf_expMeasure_eq hr 0]
    simp
  rw [← Set.compl_Iic, MeasureTheory.prob_compl_eq_one_sub measurableSet_Iic, hic, tsub_zero]

/-- Base station transmit signal-to-noise ratio $\rho_t = P_t / \sigma^2$ for transmit power `Pt`
and AWGN variance `σSq`. -/
noncomputable def transmitSNR (Pt σSq : ℝ) : ℝ := Pt / σSq

/-- Definitional equation for `transmitSNR`. -/
theorem transmitSNR_def (Pt σSq : ℝ) : transmitSNR Pt σSq = Pt / σSq := rfl

/-- The transmit SNR is positive when `0 < Pt` and `0 < σSq`. -/
theorem transmitSNR_pos {Pt σSq : ℝ} (hPt : 0 < Pt) (hσSq : 0 < σSq) :
    0 < transmitSNR Pt σSq :=
  div_pos hPt hσSq

/-- The transmit SNR is nonnegative when `0 ≤ Pt` and `0 ≤ σSq`. -/
theorem transmitSNR_nonneg {Pt σSq : ℝ} (hPt : 0 ≤ Pt) (hσSq : 0 ≤ σSq) :
    0 ≤ transmitSNR Pt σSq :=
  div_nonneg hPt hσSq

/-- Channel power gain $|h|^2 = \|h\|^2$ for a complex channel gain coefficient `h : ℂ`. -/
noncomputable def channelPowerGain (h : ℂ) : ℝ := ‖h‖ ^ 2

/-- Definitional equation for `channelPowerGain`. -/
theorem channelPowerGain_def (h : ℂ) : channelPowerGain h = ‖h‖ ^ 2 := rfl

/-- Channel power gain is always nonnegative. -/
@[simp]
theorem channelPowerGain_nonneg (h : ℂ) : 0 ≤ channelPowerGain h :=
  sq_nonneg ‖h‖

/-- Channel power gain is strictly positive if and only if the channel coefficient is nonzero. -/
@[simp]
theorem channelPowerGain_pos_iff (h : ℂ) : 0 < channelPowerGain h ↔ h ≠ 0 := by
  rw [channelPowerGain_def, sq_pos_iff, norm_ne_zero_iff]

/-- Channel power gain equals `Complex.normSq h`. -/
theorem channelPowerGain_eq_normSq (h : ℂ) : channelPowerGain h = Complex.normSq h :=
  (Complex.normSq_eq_norm_sq h).symm

/-! ### Baseband NOMA Transmission -/

/-- Baseband superposed signal
$\mathrm{x} = \sqrt{\alpha P_t}\mathrm{x}_1 + \sqrt{(1 - \alpha)P_t}\mathrm{x}_2$
broadcast by the base station for power allocation coefficient `α`, transmit power `Pt`, and
unit-power device message signals `x : Fin 2 → ℂ`. -/
noncomputable def superposedSignal (α Pt : ℝ) (x : Fin 2 → ℂ) : ℂ :=
  (Real.sqrt (α * Pt) : ℂ) * x 0 + (Real.sqrt ((1 - α) * Pt) : ℂ) * x 1

/-- Definitional equation for `superposedSignal`. -/
theorem superposedSignal_def (α Pt : ℝ) :
    superposedSignal α Pt = fun x ↦
      (Real.sqrt (α * Pt) : ℂ) * x 0 + (Real.sqrt ((1 - α) * Pt) : ℂ) * x 1 := rfl

/-- Evaluation of `superposedSignal` on message signals `x : Fin 2 → ℂ`. -/
@[simp, grind =]
theorem superposedSignal_apply (α Pt : ℝ) (x : Fin 2 → ℂ) :
    superposedSignal α Pt x =
      (Real.sqrt (α * Pt) : ℂ) * x 0 + (Real.sqrt ((1 - α) * Pt) : ℂ) * x 1 := rfl

/-- Baseband received signal $\mathrm{y}_n = h_n \mathrm{x} + w_n$ at device `n : Fin 2` for channel
coefficients `h : Fin 2 → ℂ`, power allocation `α`, transmit power `Pt`, message signals
`x : Fin 2 → ℂ`, and AWGN `w : Fin 2 → ℂ`. -/
noncomputable def receivedSignal (h : Fin 2 → ℂ) (α Pt : ℝ) (x w : Fin 2 → ℂ) (n : Fin 2) : ℂ :=
  h n * superposedSignal α Pt x + w n

/-- Definitional equation for `receivedSignal`. -/
theorem receivedSignal_def (h : Fin 2 → ℂ) (α Pt : ℝ) (x w : Fin 2 → ℂ) :
    receivedSignal h α Pt x w = fun n ↦ h n * superposedSignal α Pt x + w n := rfl

/-- Evaluation of `receivedSignal` at device `n : Fin 2`. -/
@[simp, grind =]
theorem receivedSignal_apply (h : Fin 2 → ℂ) (α Pt : ℝ) (x w : Fin 2 → ℂ) (n : Fin 2) :
    receivedSignal h α Pt x w n = h n * superposedSignal α Pt x + w n := rfl

/-! ### SIC Decoding Orders -/

/-- A network SIC decoding order `D : Fin 2 → Equiv.Perm (Fin 2)`, where `D m k = n` means device
`m` decodes the signal of device `n` at stage `k` (with `0` denoting the first stage and `1`
denoting the second stage). -/
abbrev DecodingOrder := Fin 2 → Equiv.Perm (Fin 2)

/-- The $2 \times 2$ decoding order matrix $\mathbf{D}$ associated with `D : DecodingOrder`,
whose `(k, m)` entry `D m k` is the device decoded by device `m` at stage `k`. -/
def decodingMatrix (D : DecodingOrder) : Matrix (Fin 2) (Fin 2) (Fin 2) :=
  Matrix.of fun k m ↦ D m k

/-- Definitional equation for `decodingMatrix`. -/
theorem decodingMatrix_def (D : DecodingOrder) :
    decodingMatrix D = Matrix.of fun k m ↦ D m k := rfl

/-- Entrywise evaluation of `decodingMatrix D` at stage `k` and device `m`. -/
@[simp, grind =]
theorem decodingMatrix_apply (D : DecodingOrder) (k m : Fin 2) :
    decodingMatrix D k m = D m k := rfl

/-- Conventional decoding order $\mathbf{D}_1 = [2, 2; 1, 1]$ (`[1, 1; 0, 0]` in 0-based
indexing): both devices decode $U_2$ (`1`) first and $U_1$ (`0`) second. -/
def decodingOrderOne : DecodingOrder := fun _ ↦ Equiv.swap 0 1

/-- Decoding order $\mathbf{D}_2 = [2, 1; 1, 2]$ (`[1, 0; 0, 1]` in 0-based indexing): each
device decodes the other device's signal first and its own signal second. -/
def decodingOrderTwo : DecodingOrder := fun m ↦ if m = 0 then Equiv.swap 0 1 else 1

/-- Decoding order $\mathbf{D}_3 = [1, 2; 2, 1]$ (`[0, 1; 1, 0]` in 0-based indexing): each
device decodes its own signal first and the other device's signal second. -/
def decodingOrderThree : DecodingOrder := fun m ↦ if m = 0 then 1 else Equiv.swap 0 1

/-- Decoding order $\mathbf{D}_4 = [1, 1; 2, 2]$ (`[0, 0; 1, 1]` in 0-based indexing): both
devices decode $U_1$ (`0`) first and $U_2$ (`1`) second. -/
def decodingOrderFour : DecodingOrder := fun _ ↦ 1

/-- Evaluation of $\mathbf{D}_1$ at device `0`, stage `0`. -/
@[simp]
theorem decodingOrderOne_apply_zero_zero : decodingOrderOne 0 0 = 1 := rfl

/-- Evaluation of $\mathbf{D}_1$ at device `0`, stage `1`. -/
@[simp]
theorem decodingOrderOne_apply_zero_one : decodingOrderOne 0 1 = 0 := rfl

/-- Evaluation of $\mathbf{D}_1$ at device `1`, stage `0`. -/
@[simp]
theorem decodingOrderOne_apply_one_zero : decodingOrderOne 1 0 = 1 := rfl

/-- Evaluation of $\mathbf{D}_1$ at device `1`, stage `1`. -/
@[simp]
theorem decodingOrderOne_apply_one_one : decodingOrderOne 1 1 = 0 := rfl

/-- Decoding stage of device `0` at device `0` under $\mathbf{D}_1$. -/
@[simp]
theorem decodingOrderOne_symm_zero_zero : (decodingOrderOne 0).symm 0 = 1 := rfl

/-- Decoding stage of device `1` at device `0` under $\mathbf{D}_1$. -/
@[simp]
theorem decodingOrderOne_symm_zero_one : (decodingOrderOne 0).symm 1 = 0 := rfl

/-- Decoding stage of device `0` at device `1` under $\mathbf{D}_1$. -/
@[simp]
theorem decodingOrderOne_symm_one_zero : (decodingOrderOne 1).symm 0 = 1 := rfl

/-- Decoding stage of device `1` at device `1` under $\mathbf{D}_1$. -/
@[simp]
theorem decodingOrderOne_symm_one_one : (decodingOrderOne 1).symm 1 = 0 := rfl

/-- Evaluation of $\mathbf{D}_2$ at device `0`, stage `0`. -/
@[simp]
theorem decodingOrderTwo_apply_zero_zero : decodingOrderTwo 0 0 = 1 := rfl

/-- Evaluation of $\mathbf{D}_2$ at device `0`, stage `1`. -/
@[simp]
theorem decodingOrderTwo_apply_zero_one : decodingOrderTwo 0 1 = 0 := rfl

/-- Evaluation of $\mathbf{D}_2$ at device `1`, stage `0`. -/
@[simp]
theorem decodingOrderTwo_apply_one_zero : decodingOrderTwo 1 0 = 0 := rfl

/-- Evaluation of $\mathbf{D}_2$ at device `1`, stage `1`. -/
@[simp]
theorem decodingOrderTwo_apply_one_one : decodingOrderTwo 1 1 = 1 := rfl

/-- Decoding stage of device `0` at device `0` under $\mathbf{D}_2$. -/
@[simp]
theorem decodingOrderTwo_symm_zero_zero : (decodingOrderTwo 0).symm 0 = 1 := rfl

/-- Decoding stage of device `1` at device `0` under $\mathbf{D}_2$. -/
@[simp]
theorem decodingOrderTwo_symm_zero_one : (decodingOrderTwo 0).symm 1 = 0 := rfl

/-- Decoding stage of device `0` at device `1` under $\mathbf{D}_2$. -/
@[simp]
theorem decodingOrderTwo_symm_one_zero : (decodingOrderTwo 1).symm 0 = 0 := rfl

/-- Decoding stage of device `1` at device `1` under $\mathbf{D}_2$. -/
@[simp]
theorem decodingOrderTwo_symm_one_one : (decodingOrderTwo 1).symm 1 = 1 := rfl

/-- Evaluation of $\mathbf{D}_3$ at device `0`, stage `0`. -/
@[simp]
theorem decodingOrderThree_apply_zero_zero : decodingOrderThree 0 0 = 0 := rfl

/-- Evaluation of $\mathbf{D}_3$ at device `0`, stage `1`. -/
@[simp]
theorem decodingOrderThree_apply_zero_one : decodingOrderThree 0 1 = 1 := rfl

/-- Evaluation of $\mathbf{D}_3$ at device `1`, stage `0`. -/
@[simp]
theorem decodingOrderThree_apply_one_zero : decodingOrderThree 1 0 = 1 := rfl

/-- Evaluation of $\mathbf{D}_3$ at device `1`, stage `1`. -/
@[simp]
theorem decodingOrderThree_apply_one_one : decodingOrderThree 1 1 = 0 := rfl

/-- Decoding stage of device `0` at device `0` under $\mathbf{D}_3$. -/
@[simp]
theorem decodingOrderThree_symm_zero_zero : (decodingOrderThree 0).symm 0 = 0 := rfl

/-- Decoding stage of device `1` at device `0` under $\mathbf{D}_3$. -/
@[simp]
theorem decodingOrderThree_symm_zero_one : (decodingOrderThree 0).symm 1 = 1 := rfl

/-- Decoding stage of device `0` at device `1` under $\mathbf{D}_3$. -/
@[simp]
theorem decodingOrderThree_symm_one_zero : (decodingOrderThree 1).symm 0 = 1 := rfl

/-- Decoding stage of device `1` at device `1` under $\mathbf{D}_3$. -/
@[simp]
theorem decodingOrderThree_symm_one_one : (decodingOrderThree 1).symm 1 = 0 := rfl

/-- Evaluation of $\mathbf{D}_4$ at device `0`, stage `0`. -/
@[simp]
theorem decodingOrderFour_apply_zero_zero : decodingOrderFour 0 0 = 0 := rfl

/-- Evaluation of $\mathbf{D}_4$ at device `0`, stage `1`. -/
@[simp]
theorem decodingOrderFour_apply_zero_one : decodingOrderFour 0 1 = 1 := rfl

/-- Evaluation of $\mathbf{D}_4$ at device `1`, stage `0`. -/
@[simp]
theorem decodingOrderFour_apply_one_zero : decodingOrderFour 1 0 = 0 := rfl

/-- Evaluation of $\mathbf{D}_4$ at device `1`, stage `1`. -/
@[simp]
theorem decodingOrderFour_apply_one_one : decodingOrderFour 1 1 = 1 := rfl

/-- Decoding stage of device `0` at device `0` under $\mathbf{D}_4$. -/
@[simp]
theorem decodingOrderFour_symm_zero_zero : (decodingOrderFour 0).symm 0 = 0 := rfl

/-- Decoding stage of device `1` at device `0` under $\mathbf{D}_4$. -/
@[simp]
theorem decodingOrderFour_symm_zero_one : (decodingOrderFour 0).symm 1 = 1 := rfl

/-- Decoding stage of device `0` at device `1` under $\mathbf{D}_4$. -/
@[simp]
theorem decodingOrderFour_symm_one_zero : (decodingOrderFour 1).symm 0 = 0 := rfl

/-- Decoding stage of device `1` at device `1` under $\mathbf{D}_4$. -/
@[simp]
theorem decodingOrderFour_symm_one_one : (decodingOrderFour 1).symm 1 = 1 := rfl

/-- Decoding orders $\mathbf{D}_1$ and $\mathbf{D}_2$ are distinct. -/
theorem decodingOrderOne_ne_decodingOrderTwo : decodingOrderOne ≠ decodingOrderTwo := by
  decide

/-- Decoding orders $\mathbf{D}_1$ and $\mathbf{D}_3$ are distinct. -/
theorem decodingOrderOne_ne_decodingOrderThree : decodingOrderOne ≠ decodingOrderThree := by
  decide

/-- Decoding orders $\mathbf{D}_1$ and $\mathbf{D}_4$ are distinct. -/
theorem decodingOrderOne_ne_decodingOrderFour : decodingOrderOne ≠ decodingOrderFour := by
  decide

/-- Decoding orders $\mathbf{D}_2$ and $\mathbf{D}_3$ are distinct. -/
theorem decodingOrderTwo_ne_decodingOrderThree : decodingOrderTwo ≠ decodingOrderThree := by
  decide

/-- Decoding orders $\mathbf{D}_2$ and $\mathbf{D}_4$ are distinct. -/
theorem decodingOrderTwo_ne_decodingOrderFour : decodingOrderTwo ≠ decodingOrderFour := by
  decide

/-- Decoding orders $\mathbf{D}_3$ and $\mathbf{D}_4$ are distinct. -/
theorem decodingOrderThree_ne_decodingOrderFour : decodingOrderThree ≠ decodingOrderFour := by
  decide

private lemma perm_fin2_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  rcases eq_or_ne (σ 0) 0 with h0 | h0
  · left
    refine Equiv.ext fun x ↦ ?_
    have h1 : σ 1 = 1 := by
      have hne : σ 1 ≠ 0 := by
        simpa [h0] using σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
      omega
    fin_cases x <;> simp [h0, h1]
  · right
    have h0' : σ 0 = 1 := by omega
    refine Equiv.ext fun x ↦ ?_
    have h1 : σ 1 = 0 := by
      have hne : σ 1 ≠ 1 := by
        simpa [h0'] using σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
      omega
    fin_cases x <;> simp [h0', h1]

/-- Every decoding order in a two-device network is one of $\mathbf{D}_1, \mathbf{D}_2,
\mathbf{D}_3, \mathbf{D}_4$. -/
theorem decodingOrder_cases (D : DecodingOrder) :
    D = decodingOrderOne ∨ D = decodingOrderTwo ∨
      D = decodingOrderThree ∨ D = decodingOrderFour := by
  rcases perm_fin2_cases (D 0) with h0 | h0 <;> rcases perm_fin2_cases (D 1) with h1 | h1
  · right; right; right; ext m k; fin_cases m <;> fin_cases k <;> simp [h0, h1]
  · right; right; left; ext m k; fin_cases m <;> fin_cases k <;> simp [h0, h1]
  · right; left; ext m k; fin_cases m <;> fin_cases k <;> simp [h0, h1]
  · left; ext m k; fin_cases m <;> fin_cases k <;> simp [h0, h1]

/-- Universal quantification over `DecodingOrder` reduces to checking the four canonical
decoding orders $\mathbf{D}_1, \mathbf{D}_2, \mathbf{D}_3, \mathbf{D}_4$. -/
theorem forall_decodingOrder (P : DecodingOrder → Prop) :
    (∀ D, P D) ↔
      P decodingOrderOne ∧ P decodingOrderTwo ∧
        P decodingOrderThree ∧ P decodingOrderFour := by
  refine ⟨fun h ↦ ⟨h _, h _, h _, h _⟩, fun ⟨h1, h2, h3, h4⟩ D ↦ ?_⟩
  rcases decodingOrder_cases D with rfl | rfl | rfl | rfl <;> assumption

/-- Existential quantification over `DecodingOrder` reduces to checking the four canonical
decoding orders $\mathbf{D}_1, \mathbf{D}_2, \mathbf{D}_3, \mathbf{D}_4$. -/
theorem exists_decodingOrder (P : DecodingOrder → Prop) :
    (∃ D, P D) ↔
      P decodingOrderOne ∨ P decodingOrderTwo ∨
        P decodingOrderThree ∨ P decodingOrderFour := by
  refine ⟨fun ⟨D, hD⟩ ↦ ?_, ?_⟩
  · rcases decodingOrder_cases D with rfl | rfl | rfl | rfl
    · exact Or.inl hD
    · exact Or.inr (Or.inl hD)
    · exact Or.inr (Or.inr (Or.inl hD))
    · exact Or.inr (Or.inr (Or.inr hD))
  · rintro (h | h | h | h) <;> exact ⟨_, h⟩

/-- The finite set $\mathbb{D} = \{\mathbf{D}_1, \mathbf{D}_2, \mathbf{D}_3, \mathbf{D}_4\}$ of all
four decoding orders. -/
def allDecodingOrders : Finset DecodingOrder :=
  {decodingOrderOne, decodingOrderTwo, decodingOrderThree, decodingOrderFour}

/-- Definitional equation for `allDecodingOrders`. -/
theorem allDecodingOrders_def :
    allDecodingOrders =
      {decodingOrderOne, decodingOrderTwo, decodingOrderThree, decodingOrderFour} := rfl

/-- Every `D : DecodingOrder` belongs to `allDecodingOrders`. -/
@[simp]
theorem mem_allDecodingOrders (D : DecodingOrder) : D ∈ allDecodingOrders := by
  rcases decodingOrder_cases D with rfl | rfl | rfl | rfl <;> simp [allDecodingOrders_def]

/-- `allDecodingOrders` equals `Finset.univ`. -/
theorem allDecodingOrders_eq_univ : allDecodingOrders = Finset.univ := by
  ext D
  simp

/-- `allDecodingOrders` has cardinality `4`. -/
theorem card_allDecodingOrders : allDecodingOrders.card = 4 := by
  decide

/-- There are exactly `4` decoding orders in `DecodingOrder`. -/
theorem card_decodingOrder : Fintype.card DecodingOrder = 4 := by
  rw [← Finset.card_univ, ← allDecodingOrders_eq_univ, card_allDecodingOrders]

/-- The finite set $\mathbb{S} = \{\mathbf{D}_2, \mathbf{D}_4\}$ of secure decoding orders. -/
def secureDecodingOrders : Finset DecodingOrder :=
  {decodingOrderTwo, decodingOrderFour}

/-- Definitional equation for `secureDecodingOrders`. -/
theorem secureDecodingOrders_def :
    secureDecodingOrders = {decodingOrderTwo, decodingOrderFour} := rfl

/-- Membership characterization for `secureDecodingOrders`: `D ∈ secureDecodingOrders` iff
`D = decodingOrderTwo ∨ D = decodingOrderFour`. -/
@[simp, grind =]
theorem mem_secureDecodingOrders (D : DecodingOrder) :
    D ∈ secureDecodingOrders ↔ D = decodingOrderTwo ∨ D = decodingOrderFour := by
  rw [secureDecodingOrders_def]
  simp

/-- `secureDecodingOrders` has cardinality `2`. -/
theorem card_secureDecodingOrders : secureDecodingOrders.card = 2 := by
  decide

/-- Every secure decoding order belongs to `allDecodingOrders`. -/
theorem secureDecodingOrders_subset_allDecodingOrders :
    secureDecodingOrders ⊆ allDecodingOrders := by
  intro D _
  exact mem_allDecodingOrders D

/-! ### Signal and Residual Interference Power Coefficients (Table 1) -/

/-- Signal power allocation coefficient $a$ for decoding device `n : Fin 2`: $\alpha$ for device
`0` ($U_1$) and $1 - \alpha$ for device `1` ($U_2$). -/
def sigPowerCoeff (α : ℝ) (n : Fin 2) : ℝ :=
  if n = 0 then α else 1 - α

/-- Definitional equation for `sigPowerCoeff`. -/
theorem sigPowerCoeff_def (α : ℝ) (n : Fin 2) :
    sigPowerCoeff α n = if n = 0 then α else 1 - α := rfl

/-- Signal power coefficient for device `0` ($U_1$) is `α`. -/
@[simp, grind =]
theorem sigPowerCoeff_zero (α : ℝ) : sigPowerCoeff α 0 = α := rfl

/-- Signal power coefficient for device `1` ($U_2$) is `1 - α`. -/
@[simp, grind =]
theorem sigPowerCoeff_one (α : ℝ) : sigPowerCoeff α 1 = 1 - α := rfl

/-- Signal power coefficients are nonnegative when `0 ≤ α ≤ 1`. -/
theorem sigPowerCoeff_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : Fin 2) :
    0 ≤ sigPowerCoeff α n := by
  fin_cases n <;> simp <;> linarith

/-- Signal power coefficients are positive when `0 < α < 1`. -/
theorem sigPowerCoeff_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : Fin 2) :
    0 < sigPowerCoeff α n := by
  fin_cases n <;> simp <;> linarith

/-- Signal power coefficients are at most `1` when `0 ≤ α ≤ 1`. -/
theorem sigPowerCoeff_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : Fin 2) :
    sigPowerCoeff α n ≤ 1 := by
  fin_cases n <;> simp <;> linarith

/-- The signal power coefficients of `n` and `otherDevice n` sum to `1`. -/
theorem sigPowerCoeff_add_otherDevice (α : ℝ) (n : Fin 2) :
    sigPowerCoeff α n + sigPowerCoeff α (otherDevice n) = 1 := by
  fin_cases n <;> simp

/-- Effective interference power coefficient $b$ at device `m` when decoding device `n` under
decoding order `D` with linear residual interference factors `β : Fin 2 → Fin 2 → ℝ` (Table 1).
If `n` is decoded at stage `0` (`(D m).symm n = 0`), the full power of `otherDevice n` acts as
interference; if `n` is decoded at stage `1`, only the fraction `β (otherDevice n) m` remains. -/
def interfPowerCoeff (α : ℝ) (β : Fin 2 → Fin 2 → ℝ) (D : DecodingOrder)
    (n m : Fin 2) : ℝ :=
  if (D m).symm n = 0 then sigPowerCoeff α (otherDevice n)
  else sigPowerCoeff α (otherDevice n) * β (otherDevice n) m

/-- Definitional equation for `interfPowerCoeff`. -/
theorem interfPowerCoeff_def (α : ℝ) (β : Fin 2 → Fin 2 → ℝ) (D : DecodingOrder)
    (n m : Fin 2) :
    interfPowerCoeff α β D n m =
      if (D m).symm n = 0 then sigPowerCoeff α (otherDevice n)
      else sigPowerCoeff α (otherDevice n) * β (otherDevice n) m := rfl

/-- Table 1 interference coefficient for `(n, m) = (0, 0)` under $\mathbf{D}_1$. -/
@[simp]
theorem interfPowerCoeff_d1_00 (α : ℝ) (β : Fin 2 → Fin 2 → ℝ) :
    interfPowerCoeff α β decodingOrderOne 0 0 = (1 - α) * β 1 0 := by
  simp [interfPowerCoeff_def]

/-- Table 1 interference coefficient for `(n, m) = (0, 1)` under $\mathbf{D}_1$. -/
@[simp]
theorem interfPowerCoeff_d1_01 (α : ℝ) (β : Fin 2 → Fin 2 → ℝ) :
    interfPowerCoeff α β decodingOrderOne 0 1 = (1 - α) * β 1 1 := by
  simp [interfPowerCoeff_def]

/-- Table 1 interference coefficient for `(n, m) = (1, 0)` under $\mathbf{D}_1$. -/
@[simp]
theorem interfPowerCoeff_d1_10 (α : ℝ) (β : Fin 2 → Fin 2 → ℝ) :
    interfPowerCoeff α β decodingOrderOne 1 0 = α := by
  simp [interfPowerCoeff_def]

/-- Table 1 interference coefficient for `(n, m) = (1, 1)` under $\mathbf{D}_1$. -/
@[simp]
theorem interfPowerCoeff_d1_11 (α : ℝ) (β : Fin 2 → Fin 2 → ℝ) :
    interfPowerCoeff α β decodingOrderOne 1 1 = α := by
  simp [interfPowerCoeff_def]

/-- Table 1 interference coefficient for `(n, m) = (0, 0)` under $\mathbf{D}_2$. -/
@[simp]
theorem interfPowerCoeff_d2_00 (α : ℝ) (β : Fin 2 → Fin 2 → ℝ) :
    interfPowerCoeff α β decodingOrderTwo 0 0 = (1 - α) * β 1 0 := by
  simp [interfPowerCoeff_def]

/-- Table 1 interference coefficient for `(n, m) = (0, 1)` under $\mathbf{D}_2$. -/
@[simp]
theorem interfPowerCoeff_d2_01 (α : ℝ) (β : Fin 2 → Fin 2 → ℝ) :
    interfPowerCoeff α β decodingOrderTwo 0 1 = 1 - α := by
  simp [interfPowerCoeff_def]

/-- Table 1 interference coefficient for `(n, m) = (1, 0)` under $\mathbf{D}_2$. -/
@[simp]
theorem interfPowerCoeff_d2_10 (α : ℝ) (β : Fin 2 → Fin 2 → ℝ) :
    interfPowerCoeff α β decodingOrderTwo 1 0 = α := by
  simp [interfPowerCoeff_def]

/-- Table 1 interference coefficient for `(n, m) = (1, 1)` under $\mathbf{D}_2$. -/
@[simp]
theorem interfPowerCoeff_d2_11 (α : ℝ) (β : Fin 2 → Fin 2 → ℝ) :
    interfPowerCoeff α β decodingOrderTwo 1 1 = α * β 0 1 := by
  simp [interfPowerCoeff_def]

/-- Table 1 interference coefficient for `(n, m) = (0, 0)` under $\mathbf{D}_3$. -/
@[simp]
theorem interfPowerCoeff_d3_00 (α : ℝ) (β : Fin 2 → Fin 2 → ℝ) :
    interfPowerCoeff α β decodingOrderThree 0 0 = 1 - α := by
  simp [interfPowerCoeff_def]

/-- Table 1 interference coefficient for `(n, m) = (0, 1)` under $\mathbf{D}_3$. -/
@[simp]
theorem interfPowerCoeff_d3_01 (α : ℝ) (β : Fin 2 → Fin 2 → ℝ) :
    interfPowerCoeff α β decodingOrderThree 0 1 = (1 - α) * β 1 1 := by
  simp [interfPowerCoeff_def]

/-- Table 1 interference coefficient for `(n, m) = (1, 0)` under $\mathbf{D}_3$. -/
@[simp]
theorem interfPowerCoeff_d3_10 (α : ℝ) (β : Fin 2 → Fin 2 → ℝ) :
    interfPowerCoeff α β decodingOrderThree 1 0 = α * β 0 0 := by
  simp [interfPowerCoeff_def]

/-- Table 1 interference coefficient for `(n, m) = (1, 1)` under $\mathbf{D}_3$. -/
@[simp]
theorem interfPowerCoeff_d3_11 (α : ℝ) (β : Fin 2 → Fin 2 → ℝ) :
    interfPowerCoeff α β decodingOrderThree 1 1 = α := by
  simp [interfPowerCoeff_def]

/-- Table 1 interference coefficient for `(n, m) = (0, 0)` under $\mathbf{D}_4$. -/
@[simp]
theorem interfPowerCoeff_d4_00 (α : ℝ) (β : Fin 2 → Fin 2 → ℝ) :
    interfPowerCoeff α β decodingOrderFour 0 0 = 1 - α := by
  simp [interfPowerCoeff_def]

/-- Table 1 interference coefficient for `(n, m) = (0, 1)` under $\mathbf{D}_4$. -/
@[simp]
theorem interfPowerCoeff_d4_01 (α : ℝ) (β : Fin 2 → Fin 2 → ℝ) :
    interfPowerCoeff α β decodingOrderFour 0 1 = 1 - α := by
  simp [interfPowerCoeff_def]

/-- Table 1 interference coefficient for `(n, m) = (1, 0)` under $\mathbf{D}_4$. -/
@[simp]
theorem interfPowerCoeff_d4_10 (α : ℝ) (β : Fin 2 → Fin 2 → ℝ) :
    interfPowerCoeff α β decodingOrderFour 1 0 = α * β 0 0 := by
  simp [interfPowerCoeff_def]

/-- Table 1 interference coefficient for `(n, m) = (1, 1)` under $\mathbf{D}_4$. -/
@[simp]
theorem interfPowerCoeff_d4_11 (α : ℝ) (β : Fin 2 → Fin 2 → ℝ) :
    interfPowerCoeff α β decodingOrderFour 1 1 = α * β 0 1 := by
  simp [interfPowerCoeff_def]

/-- Interference power coefficients are nonnegative when `0 ≤ α ≤ 1` and all `β i j ≥ 0`. -/
theorem interfPowerCoeff_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j)
    (D : DecodingOrder) (n m : Fin 2) :
    0 ≤ interfPowerCoeff α β D n m := by
  rw [interfPowerCoeff_def]
  split_ifs
  · exact sigPowerCoeff_nonneg hα0 hα1 _
  · exact mul_nonneg (sigPowerCoeff_nonneg hα0 hα1 _) (hβ _ _)

/-! ### Received SINR, Data Rates, and Secrecy Rates -/

/-- Received signal-to-interference-plus-noise ratio $\Gamma^{[o]}_{nm}$ at device `m` when
decoding device `n` under decoding order `D`, channel power gains `g : Fin 2 → ℝ`, transmit SNR
`ρt`, power allocation `α`, and residual interference factors `β : Fin 2 → Fin 2 → ℝ`. -/
noncomputable def sinr (g : Fin 2 → ℝ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (n m : Fin 2) : ℝ :=
  (sigPowerCoeff α n * g m) / (interfPowerCoeff α β D n m * g m + 1 / ρt)

/-- Definitional equation for `sinr`. -/
theorem sinr_def (g : Fin 2 → ℝ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (n m : Fin 2) :
    sinr g ρt α β D n m =
      (sigPowerCoeff α n * g m) / (interfPowerCoeff α β D n m * g m + 1 / ρt) := rfl

/-- Single-fraction form of `sinr` obtained by clearing `1 / ρt` when `ρt ≠ 0`. -/
theorem sinr_eq (g : Fin 2 → ℝ) {ρt : ℝ} (hρ : ρt ≠ 0) (α : ℝ)
    (β : Fin 2 → Fin 2 → ℝ) (D : DecodingOrder) (n m : Fin 2) :
    sinr g ρt α β D n m =
      (sigPowerCoeff α n * g m * ρt) / (interfPowerCoeff α β D n m * g m * ρt + 1) := by
  rw [sinr_def]
  field_simp

/-- The SINR denominator `interfPowerCoeff α β D n m * g m + 1 / ρt` is strictly positive under
standard nonnegativity assumptions and `0 < ρt`. -/
theorem sinr_denom_pos {g : Fin 2 → ℝ} (hg : ∀ m, 0 ≤ g m)
    {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j)
    (D : DecodingOrder) (n m : Fin 2) :
    0 < interfPowerCoeff α β D n m * g m + 1 / ρt :=
  add_pos_of_nonneg_of_pos
    (mul_nonneg (interfPowerCoeff_nonneg hα0 hα1 hβ D n m) (hg m))
    (one_div_pos.mpr hρ)

/-- Received SINR is nonnegative when `g ≥ 0`, `0 < ρt`, `0 ≤ α ≤ 1`, and `β ≥ 0`. -/
theorem sinr_nonneg {g : Fin 2 → ℝ} (hg : ∀ m, 0 ≤ g m)
    {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j)
    (D : DecodingOrder) (n m : Fin 2) :
    0 ≤ sinr g ρt α β D n m := by
  rw [sinr_def]
  exact div_nonneg
    (mul_nonneg (sigPowerCoeff_nonneg hα0 hα1 n) (hg m))
    (sinr_denom_pos hg hρ hα0 hα1 hβ D n m).le

/-- Received SINR is strictly positive when `0 < g m` and `0 < sigPowerCoeff α n` under
standard nonnegativity assumptions and `0 < ρt`. -/
theorem sinr_pos {g : Fin 2 → ℝ} (hg : ∀ m, 0 ≤ g m) {m : Fin 2} (hgm : 0 < g m)
    {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {n : Fin 2} (hαn : 0 < sigPowerCoeff α n)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j)
    (D : DecodingOrder) :
    0 < sinr g ρt α β D n m := by
  rw [sinr_def]
  exact div_pos (mul_pos hαn hgm) (sinr_denom_pos hg hρ hα0 hα1 hβ D n m)

/-- Achievable Shannon data rate $R^{[o]}_{nm} = \log_2(1 + \Gamma^{[o]}_{nm})$ at device `m`
when decoding device `n` under decoding order `D`. -/
noncomputable def dataRate (g : Fin 2 → ℝ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (n m : Fin 2) : ℝ :=
  Real.logb 2 (1 + sinr g ρt α β D n m)

/-- Definitional equation for `dataRate`. -/
theorem dataRate_def (g : Fin 2 → ℝ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (n m : Fin 2) :
    dataRate g ρt α β D n m = Real.logb 2 (1 + sinr g ρt α β D n m) := rfl

/-- Achievable data rate is nonnegative when `g ≥ 0`, `0 < ρt`, `0 ≤ α ≤ 1`, and `β ≥ 0`. -/
theorem dataRate_nonneg {g : Fin 2 → ℝ} (hg : ∀ m, 0 ≤ g m)
    {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j)
    (D : DecodingOrder) (n m : Fin 2) :
    0 ≤ dataRate g ρt α β D n m := by
  rw [dataRate_def]
  exact Real.logb_nonneg (b := 2) (by norm_num)
    (by linarith [sinr_nonneg hg hρ hα0 hα1 hβ D n m])

/-- Strict monotonicity of `dataRate` with respect to `sinr` whenever both SINRs are
nonnegative. -/
theorem dataRate_lt_dataRate_iff_of_nonneg
    {g₁ g₂ : Fin 2 → ℝ} {ρt₁ ρt₂ α₁ α₂ : ℝ} {β₁ β₂ : Fin 2 → Fin 2 → ℝ}
    {D₁ D₂ : DecodingOrder} {n₁ m₁ n₂ m₂ : Fin 2}
    (h₁ : 0 ≤ sinr g₁ ρt₁ α₁ β₁ D₁ n₁ m₁)
    (h₂ : 0 ≤ sinr g₂ ρt₂ α₂ β₂ D₂ n₂ m₂) :
    dataRate g₁ ρt₁ α₁ β₁ D₁ n₁ m₁ < dataRate g₂ ρt₂ α₂ β₂ D₂ n₂ m₂ ↔
      sinr g₁ ρt₁ α₁ β₁ D₁ n₁ m₁ < sinr g₂ ρt₂ α₂ β₂ D₂ n₂ m₂ := by
  rw [dataRate_def, dataRate_def,
    Real.logb_lt_logb_iff (b := 2) (by norm_num) (by linarith) (by linarith)]
  exact add_lt_add_iff_left 1

/-- Strict comparison of data rates reduces to strict comparison of SINRs under standard
nonnegativity assumptions. -/
theorem dataRate_lt_dataRate_iff {g : Fin 2 → ℝ} (hg : ∀ m, 0 ≤ g m)
    {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j)
    (D₁ D₂ : DecodingOrder) (n₁ m₁ n₂ m₂ : Fin 2) :
    dataRate g ρt α β D₁ n₁ m₁ < dataRate g ρt α β D₂ n₂ m₂ ↔
      sinr g ρt α β D₁ n₁ m₁ < sinr g ρt α β D₂ n₂ m₂ :=
  dataRate_lt_dataRate_iff_of_nonneg
    (sinr_nonneg hg hρ hα0 hα1 hβ D₁ n₁ m₁)
    (sinr_nonneg hg hρ hα0 hα1 hβ D₂ n₂ m₂)

/-- Monotonicity of `dataRate` with respect to `sinr` whenever both SINRs are nonnegative. -/
theorem dataRate_le_dataRate_iff_of_nonneg
    {g₁ g₂ : Fin 2 → ℝ} {ρt₁ ρt₂ α₁ α₂ : ℝ} {β₁ β₂ : Fin 2 → Fin 2 → ℝ}
    {D₁ D₂ : DecodingOrder} {n₁ m₁ n₂ m₂ : Fin 2}
    (h₁ : 0 ≤ sinr g₁ ρt₁ α₁ β₁ D₁ n₁ m₁)
    (h₂ : 0 ≤ sinr g₂ ρt₂ α₂ β₂ D₂ n₂ m₂) :
    dataRate g₁ ρt₁ α₁ β₁ D₁ n₁ m₁ ≤ dataRate g₂ ρt₂ α₂ β₂ D₂ n₂ m₂ ↔
      sinr g₁ ρt₁ α₁ β₁ D₁ n₁ m₁ ≤ sinr g₂ ρt₂ α₂ β₂ D₂ n₂ m₂ := by
  rw [dataRate_def, dataRate_def,
    Real.logb_le_logb (b := 2) (by norm_num) (by linarith) (by linarith)]
  exact add_le_add_iff_left 1

/-- Comparison of data rates reduces to comparison of SINRs under standard nonnegativity
assumptions. -/
theorem dataRate_le_dataRate_iff {g : Fin 2 → ℝ} (hg : ∀ m, 0 ≤ g m)
    {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j)
    (D₁ D₂ : DecodingOrder) (n₁ m₁ n₂ m₂ : Fin 2) :
    dataRate g ρt α β D₁ n₁ m₁ ≤ dataRate g ρt α β D₂ n₂ m₂ ↔
      sinr g ρt α β D₁ n₁ m₁ ≤ sinr g ρt α β D₂ n₂ m₂ :=
  dataRate_le_dataRate_iff_of_nonneg
    (sinr_nonneg hg hρ hα0 hα1 hβ D₁ n₁ m₁)
    (sinr_nonneg hg hρ hα0 hα1 hβ D₂ n₂ m₂)

/-- Physical-layer secrecy rate $R^{[o]}_{sn} = \max\{0, R^{[o]}_{nn} - R^{[o]}_{nm}\}$ of device
`n` against the untrusted other device `otherDevice n` under decoding order `D`. -/
noncomputable def secrecyRate (g : Fin 2 → ℝ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (n : Fin 2) : ℝ :=
  max 0 (dataRate g ρt α β D n n - dataRate g ρt α β D n (otherDevice n))

/-- Definitional equation for `secrecyRate`. -/
theorem secrecyRate_def (g : Fin 2 → ℝ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (n : Fin 2) :
    secrecyRate g ρt α β D n =
      max 0 (dataRate g ρt α β D n n - dataRate g ρt α β D n (otherDevice n)) := rfl

/-- Secrecy rate is always nonnegative. -/
@[simp]
theorem secrecyRate_nonneg (g : Fin 2 → ℝ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (n : Fin 2) :
    0 ≤ secrecyRate g ρt α β D n :=
  le_max_left 0 _

/-- Secrecy rate of device `n` is positive if and only if the legitimate data rate exceeds the
eavesdropping data rate at `otherDevice n`. -/
theorem secrecyRate_pos_iff (g : Fin 2 → ℝ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (n : Fin 2) :
    0 < secrecyRate g ρt α β D n ↔
      dataRate g ρt α β D n (otherDevice n) < dataRate g ρt α β D n n := by
  rw [secrecyRate_def, lt_max_iff]
  simp [sub_pos]

/-- Under standard nonnegativity assumptions, secrecy rate of device `n` is positive if and only
if the legitimate SINR exceeds the eavesdropping SINR at `otherDevice n`. -/
theorem secrecyRate_pos_iff_sinr {g : Fin 2 → ℝ} (hg : ∀ m, 0 ≤ g m)
    {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j)
    (D : DecodingOrder) (n : Fin 2) :
    0 < secrecyRate g ρt α β D n ↔
      sinr g ρt α β D n (otherDevice n) < sinr g ρt α β D n n := by
  rw [secrecyRate_pos_iff, dataRate_lt_dataRate_iff hg hρ hα0 hα1 hβ]

/-- Secrecy rate vanishes whenever the legitimate data rate is at most the eavesdropping rate. -/
theorem secrecyRate_eq_zero_of_le {g : Fin 2 → ℝ} {ρt α : ℝ} {β : Fin 2 → Fin 2 → ℝ}
    {D : DecodingOrder} {n : Fin 2}
    (h : dataRate g ρt α β D n n ≤ dataRate g ρt α β D n (otherDevice n)) :
    secrecyRate g ρt α β D n = 0 := by
  rw [secrecyRate_def]
  exact max_eq_left (sub_nonpos.mpr h)

/-- Under standard nonnegativity assumptions, secrecy rate vanishes whenever the legitimate SINR
is at most the eavesdropping SINR. -/
theorem secrecyRate_eq_zero_of_sinr_le {g : Fin 2 → ℝ} (hg : ∀ m, 0 ≤ g m)
    {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j)
    {D : DecodingOrder} {n : Fin 2}
    (h : sinr g ρt α β D n n ≤ sinr g ρt α β D n (otherDevice n)) :
    secrecyRate g ρt α β D n = 0 :=
  secrecyRate_eq_zero_of_le ((dataRate_le_dataRate_iff hg hρ hα0 hα1 hβ D D n n n _).mpr h)

/-- Secrecy rate equals `R_{nn} - R_{n,other}` whenever `R_{n,other} ≤ R_{nn}`. -/
theorem secrecyRate_eq_sub_of_le {g : Fin 2 → ℝ} {ρt α : ℝ} {β : Fin 2 → Fin 2 → ℝ}
    {D : DecodingOrder} {n : Fin 2}
    (h : dataRate g ρt α β D n (otherDevice n) ≤ dataRate g ρt α β D n n) :
    secrecyRate g ρt α β D n =
      dataRate g ρt α β D n n - dataRate g ρt α β D n (otherDevice n) := by
  rw [secrecyRate_def]
  exact max_eq_right (sub_nonneg.mpr h)

/-- Secrecy rate equals `R_{nn} - R_{n,other}` whenever `R_{n,other} < R_{nn}`. -/
theorem secrecyRate_eq_sub_of_lt {g : Fin 2 → ℝ} {ρt α : ℝ} {β : Fin 2 → Fin 2 → ℝ}
    {D : DecodingOrder} {n : Fin 2}
    (h : dataRate g ρt α β D n (otherDevice n) < dataRate g ρt α β D n n) :
    secrecyRate g ρt α β D n =
      dataRate g ρt α β D n n - dataRate g ρt α β D n (otherDevice n) :=
  secrecyRate_eq_sub_of_le h.le

/-- Monotonicity of secrecy rate under SINR dominance: if decoding order `D₂` yields at least as
large a legitimate SINR `sinr ... D₂ n n` and at most as large an eavesdropping SINR
`sinr ... D₂ n (otherDevice n)` as `D₁`, then `secrecyRate ... D₁ n ≤ secrecyRate ... D₂ n`. -/
theorem secrecyRate_le_secrecyRate_of_sinr {g : Fin 2 → ℝ} (hg : ∀ m, 0 ≤ g m)
    {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j)
    {D₁ D₂ : DecodingOrder} {n : Fin 2}
    (hmain : sinr g ρt α β D₁ n n ≤ sinr g ρt α β D₂ n n)
    (heve : sinr g ρt α β D₂ n (otherDevice n) ≤ sinr g ρt α β D₁ n (otherDevice n)) :
    secrecyRate g ρt α β D₁ n ≤ secrecyRate g ρt α β D₂ n := by
  rw [secrecyRate_def, secrecyRate_def]
  refine max_le_max_left 0 (sub_le_sub ?_ ?_)
  · exact (dataRate_le_dataRate_iff hg hρ hα0 hα1 hβ D₁ D₂ n n n n).mpr hmain
  · exact (dataRate_le_dataRate_iff hg hρ hα0 hα1 hβ D₂ D₁
      n (otherDevice n) n (otherDevice n)).mpr heve

/-! ### Secrecy Fairness Objective and Joint Security -/

/-- Minimum secrecy rate $\min\{R^{[o]}_{s1}, R^{[o]}_{s2}\}$ across both devices, the secrecy
fairness objective. -/
noncomputable def minSecrecyRate (g : Fin 2 → ℝ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) : ℝ :=
  min (secrecyRate g ρt α β D 0) (secrecyRate g ρt α β D 1)

/-- Definitional equation for `minSecrecyRate`. -/
theorem minSecrecyRate_def (g : Fin 2 → ℝ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) :
    minSecrecyRate g ρt α β D =
      min (secrecyRate g ρt α β D 0) (secrecyRate g ρt α β D 1) := rfl

/-- Minimum secrecy rate is always nonnegative. -/
@[simp]
theorem minSecrecyRate_nonneg (g : Fin 2 → ℝ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) :
    0 ≤ minSecrecyRate g ρt α β D :=
  le_min (secrecyRate_nonneg _ _ _ _ _ 0) (secrecyRate_nonneg _ _ _ _ _ 1)

/-- Minimum secrecy rate is positive iff both devices achieve positive secrecy rates. -/
theorem minSecrecyRate_pos_iff (g : Fin 2 → ℝ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) :
    0 < minSecrecyRate g ρt α β D ↔
      0 < secrecyRate g ρt α β D 0 ∧ 0 < secrecyRate g ρt α β D 1 :=
  lt_min_iff

/-- Minimum secrecy rate is at most the secrecy rate of each device `n : Fin 2`. -/
theorem minSecrecyRate_le (g : Fin 2 → ℝ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (n : Fin 2) :
    minSecrecyRate g ρt α β D ≤ secrecyRate g ρt α β D n := by
  fin_cases n
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- Monotonicity of `minSecrecyRate` with respect to pointwise secrecy rate inequalities. -/
theorem minSecrecyRate_le_minSecrecyRate_of_le {g : Fin 2 → ℝ} {ρt α : ℝ}
    {β : Fin 2 → Fin 2 → ℝ} {D₁ D₂ : DecodingOrder}
    (h0 : secrecyRate g ρt α β D₁ 0 ≤ secrecyRate g ρt α β D₂ 0)
    (h1 : secrecyRate g ρt α β D₁ 1 ≤ secrecyRate g ρt α β D₂ 1) :
    minSecrecyRate g ρt α β D₁ ≤ minSecrecyRate g ρt α β D₂ :=
  min_le_min h0 h1

/-- Joint security predicate for a two-device NOMA network: `0 ≤ α ≤ 1` together with strictly
positive secrecy rates `0 < secrecyRate g ρt α β D 0` and `0 < secrecyRate g ρt α β D 1`. -/
def IsJointlySecure (g : Fin 2 → ℝ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) : Prop :=
  (0 ≤ α ∧ α ≤ 1) ∧ 0 < secrecyRate g ρt α β D 0 ∧ 0 < secrecyRate g ρt α β D 1

/-- Definitional equation for `IsJointlySecure`. -/
theorem isJointlySecure_def (g : Fin 2 → ℝ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) :
    IsJointlySecure g ρt α β D =
      ((0 ≤ α ∧ α ≤ 1) ∧ 0 < secrecyRate g ρt α β D 0 ∧ 0 < secrecyRate g ρt α β D 1) := rfl

/-- Characterization of `IsJointlySecure` via power allocation bounds and individual positive
secrecy rates. -/
@[simp, grind =]
theorem isJointlySecure_iff (g : Fin 2 → ℝ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) :
    IsJointlySecure g ρt α β D ↔
      (0 ≤ α ∧ α ≤ 1) ∧ 0 < secrecyRate g ρt α β D 0 ∧ 0 < secrecyRate g ρt α β D 1 :=
  Iff.rfl

/-- Joint security is equivalent to `0 ≤ α ≤ 1` together with positivity of the minimum
secrecy rate. -/
theorem isJointlySecure_iff_minSecrecyRate_pos (g : Fin 2 → ℝ) (ρt α : ℝ)
    (β : Fin 2 → Fin 2 → ℝ) (D : DecodingOrder) :
    IsJointlySecure g ρt α β D ↔
      (0 ≤ α ∧ α ≤ 1) ∧ 0 < minSecrecyRate g ρt α β D := by
  rw [isJointlySecure_iff, minSecrecyRate_pos_iff]

/-! ### Complex-Channel Convenience Wrappers -/

/-- Received SINR at device `m` when decoding device `n` under complex channel coefficients
`h : Fin 2 → ℂ`. -/
noncomputable def sinrComplex (h : Fin 2 → ℂ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (n m : Fin 2) : ℝ :=
  sinr (fun k ↦ channelPowerGain (h k)) ρt α β D n m

/-- Definitional equation for `sinrComplex`. -/
theorem sinrComplex_def (h : Fin 2 → ℂ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (n m : Fin 2) :
    sinrComplex h ρt α β D n m =
      sinr (fun k ↦ channelPowerGain (h k)) ρt α β D n m := rfl

/-- Reduction of `sinrComplex` to `sinr` on channel power gains. -/
@[simp, grind =]
theorem sinrComplex_eq (h : Fin 2 → ℂ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (n m : Fin 2) :
    sinrComplex h ρt α β D n m =
      sinr (fun k ↦ channelPowerGain (h k)) ρt α β D n m := rfl

/-- Achievable data rate at device `m` when decoding device `n` under complex channel
coefficients `h : Fin 2 → ℂ`. -/
noncomputable def dataRateComplex (h : Fin 2 → ℂ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (n m : Fin 2) : ℝ :=
  dataRate (fun k ↦ channelPowerGain (h k)) ρt α β D n m

/-- Definitional equation for `dataRateComplex`. -/
theorem dataRateComplex_def (h : Fin 2 → ℂ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (n m : Fin 2) :
    dataRateComplex h ρt α β D n m =
      dataRate (fun k ↦ channelPowerGain (h k)) ρt α β D n m := rfl

/-- Reduction of `dataRateComplex` to `dataRate` on channel power gains. -/
@[simp, grind =]
theorem dataRateComplex_eq (h : Fin 2 → ℂ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (n m : Fin 2) :
    dataRateComplex h ρt α β D n m =
      dataRate (fun k ↦ channelPowerGain (h k)) ρt α β D n m := rfl

/-- Achievable secrecy rate of device `n` under complex channel coefficients `h : Fin 2 → ℂ`. -/
noncomputable def secrecyRateComplex (h : Fin 2 → ℂ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (n : Fin 2) : ℝ :=
  secrecyRate (fun k ↦ channelPowerGain (h k)) ρt α β D n

/-- Definitional equation for `secrecyRateComplex`. -/
theorem secrecyRateComplex_def (h : Fin 2 → ℂ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (n : Fin 2) :
    secrecyRateComplex h ρt α β D n =
      secrecyRate (fun k ↦ channelPowerGain (h k)) ρt α β D n := rfl

/-- Reduction of `secrecyRateComplex` to `secrecyRate` on channel power gains. -/
@[simp, grind =]
theorem secrecyRateComplex_eq (h : Fin 2 → ℂ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (n : Fin 2) :
    secrecyRateComplex h ρt α β D n =
      secrecyRate (fun k ↦ channelPowerGain (h k)) ρt α β D n := rfl

/-- Minimum secrecy rate across both devices under complex channel coefficients
`h : Fin 2 → ℂ`. -/
noncomputable def minSecrecyRateComplex (h : Fin 2 → ℂ) (ρt α : ℝ)
    (β : Fin 2 → Fin 2 → ℝ) (D : DecodingOrder) : ℝ :=
  minSecrecyRate (fun k ↦ channelPowerGain (h k)) ρt α β D

/-- Definitional equation for `minSecrecyRateComplex`. -/
theorem minSecrecyRateComplex_def (h : Fin 2 → ℂ) (ρt α : ℝ)
    (β : Fin 2 → Fin 2 → ℝ) (D : DecodingOrder) :
    minSecrecyRateComplex h ρt α β D =
      minSecrecyRate (fun k ↦ channelPowerGain (h k)) ρt α β D := rfl

/-- Reduction of `minSecrecyRateComplex` to `minSecrecyRate` on channel power gains. -/
@[simp, grind =]
theorem minSecrecyRateComplex_eq (h : Fin 2 → ℂ) (ρt α : ℝ)
    (β : Fin 2 → Fin 2 → ℝ) (D : DecodingOrder) :
    minSecrecyRateComplex h ρt α β D =
      minSecrecyRate (fun k ↦ channelPowerGain (h k)) ρt α β D := rfl

/-- Joint security predicate under complex channel coefficients `h : Fin 2 → ℂ`. -/
def IsJointlySecureComplex (h : Fin 2 → ℂ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) : Prop :=
  IsJointlySecure (fun k ↦ channelPowerGain (h k)) ρt α β D

/-- Definitional equation for `IsJointlySecureComplex`. -/
theorem isJointlySecureComplex_def (h : Fin 2 → ℂ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) :
    IsJointlySecureComplex h ρt α β D =
      IsJointlySecure (fun k ↦ channelPowerGain (h k)) ρt α β D := rfl

/-- Reduction of `IsJointlySecureComplex` to `IsJointlySecure` on channel power gains. -/
@[simp, grind =]
theorem isJointlySecureComplex_iff (h : Fin 2 → ℂ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) :
    IsJointlySecureComplex h ρt α β D ↔
      IsJointlySecure (fun k ↦ channelPowerGain (h k)) ρt α β D :=
  Iff.rfl

end InformationTheory.NOMA
