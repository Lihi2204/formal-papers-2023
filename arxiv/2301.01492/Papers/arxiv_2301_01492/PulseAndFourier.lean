module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Loskot, "A Pulse-Shape Binary
   Multiplex Modulation", arXiv:2301.01492 (v1), https://arxiv.org/abs/2301.01492. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Root Raised-Cosine Pulses, Fourier Transform, and Quarter-Symbol Integrals

Formalization of the root raised-cosine (RRC) pulse shape, linear and faster-than-Nyquist
modulation signal models, Fourier duality between the unit-roll-off RRC pulse and its cosine
spectrum, Parseval autocorrelation shift formula, and the repaired quarter-symbol overlap
integrals from Sections 2 and 4 of Pavel Loskot, "A Pulse-Shape Binary Multiplex Modulation"
(`arXiv:2301.01492v1`).

## Main declarations

* `Papers.«arxiv-2301.01492».rrcPulse`: Continuous removable-singularity extension of the root
  raised-cosine pulse with roll-off factor `α`.
* `Papers.«arxiv-2301.01492».rrc1Pulse`: Unit roll-off (`α = 1`) RRC pulse, together with
  `rrc1Pulse_eq_rrcPulse`, `rrc1Pulse_neg`, `rrc1Pulse_zero`, `rrc1Pulse_quarter`,
  `rrc1Pulse_neg_quarter`, `rrc1Pulse_apply_of_ne`, `continuous_rrc1Pulse`,
  `integrable_rrc1Pulse`, and `integrable_rrc1Pulse_mul_shift`.
* `Papers.«arxiv-2301.01492».rrc1Freq`: Frequency-domain RRC spectrum supported on `[-1, 1]`,
  with `rrc1Freq_neg`, `continuous_rrc1Freq`, and `integrable_rrc1Freq`.
* `Papers.«arxiv-2301.01492».unitEnergyPulse`, `Papers.«arxiv-2301.01492».finLinearModSignal`,
  `Papers.«arxiv-2301.01492».psbmFinSignal`, `Papers.«arxiv-2301.01492».oqpskFinSignal`:
  Unit-energy scaled pulse and finite-window linear, pulse-shape binary multiplex (PSBM), and
  offset-QPSK modulated signals (with `oqpskFinSignal_def` and `oqpskFinSignal_apply`).
* `Papers.«arxiv-2301.01492».correlative_coding_reindexing`: FIR correlative-coding index
  rearrangement for finite-support symbol sequences.
* `Papers.«arxiv-2301.01492».ftn_packing_period_eq` and
  `Papers.«arxiv-2301.01492».finLinearModSignal_ftn_eq`: Faster-than-Nyquist symbol period
  and signal packing identities.
* `Papers.«arxiv-2301.01492».fourierIntegral_rrc1Freq`,
  `Papers.«arxiv-2301.01492».fourierIntegral_rrc1Pulse`,
  `Papers.«arxiv-2301.01492».fourierIntegral_unitEnergyPulse_rrc1`, and
  `Papers.«arxiv-2301.01492».psd_psbm_formula`: Forward and inverse Fourier transform identities
  for `rrc1Freq`, `rrc1Pulse`, and `unitEnergyPulse rrc1Pulse (2 * Ts)`, and the PSBM power
  spectral density formula.
* `Papers.«arxiv-2301.01492».integral_rrc1Pulse_mul_shift`: Parseval representation of the
  time-shifted overlap integral `∫ t, rrc1Pulse t * rrc1Pulse (t - a)`.
* `Papers.«arxiv-2301.01492».integral_rrc1Pulse_quarter_shift`: Exact repaired quarter-symbol
  overlap integral for all `n : ℕ`, along with `integral_rrc1Pulse_sq`,
  `integral_rrc1Pulse_quarter_one`, `integral_rrc1Pulse_quarter_three`,
  `integral_rrc1Pulse_quarter_five`, `integral_rrc1Pulse_quarter_five_ne_unsigned`,
  `integral_rrc1Pulse_half_int_shift`, `integral_unitEnergyPulse_rrc1`, and
  `psbm_matched_filter_sum`.

## Source correspondence

* Section 2, Eqs. (1), (3), (4) (`main3.tex:156–178`): `finLinearModSignal`, `unitEnergyPulse`,
  `rrcPulse`.
* Section 2, Eq. (5) (`main3.tex:185`) and Section 4, Eqs. (24)–(25) (`main3.tex:427–435`):
  `psd_psbm_formula`.
* Section 2, Eqs. (6)–(7) (`main3.tex:192–204`): `correlative_coding_reindexing`.
* Section 2, Eq. (9) (`main3.tex:223`): `oqpskFinSignal`, `oqpskFinSignal_def`,
  `oqpskFinSignal_apply`.
* Section 2, Eq. (10) (`main3.tex:231`): `ftn_packing_period_eq` and `finLinearModSignal_ftn_eq`.
* Section 4, Eq. (16) (`main3.tex:331–333`) for `rrc_1(t)`: `rrc1Pulse` and `rrc1Pulse_eq_rrcPulse`.
* Section 4, Lemma 1 / Eq. (17) (`main3.tex:338–350`): `integral_rrc1Pulse_quarter_shift` (repaired)
  and special cases.
* Section 4, Definition 2 / Eq. (18) (`main3.tex:370–377`), Eq. (19) (`main3.tex:381–389`), and
  Eqs. (24)–(25) (`main3.tex:427–435`): `psbmFinSignal`,
  `integral_rrc1Pulse_half_int_shift`, `integral_unitEnergyPulse_rrc1`,
  `psbm_matched_filter_sum`, `rrc1Freq`, `fourierIntegral_rrc1Freq`,
  `fourierIntegral_rrc1Pulse`, `fourierIntegral_unitEnergyPulse_rrc1`, `psd_psbm_formula`.

## Source statement notes

In `arXiv:2301.01492v1` (Section 4, Lemma 1, Eq. (17), `main3.tex:338–350`), the quarter-symbol
overlap integral for odd `n > 1` is stated without the alternating sign factor
`(-1) ^ ((n + 1) / 2)`. That sign equals `+1` for `n = 1` (giving `8 / (3 * π)`) and
`n ≡ 3 [MOD 4]` (such as `n = 3`, giving `8 / (15 * π)`), but equals `-1` for `n ≡ 1 [MOD 4]`
with `n > 1` (for example, at `n = 5` the exact integral is `-8 / (105 * π)`, proved in
`integral_rrc1Pulse_quarter_five` and contrasted with the unsigned value in
`integral_rrc1Pulse_quarter_five_ne_unsigned`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_01492

open Complex MeasureTheory Real Set
open scoped BigOperators FourierTransform RealInnerProductSpace

section PulseAndModulation

/-- Root raised-cosine pulse with roll-off factor `α`, defined via its continuous
removable-singularity extension across `t = 0` and `16 * α ^ 2 * t ^ 2 = 1`. -/
def rrcPulse (α t : ℝ) : ℝ :=
  if t = 0 then 1 - α + 4 * α / π
  else if 16 * α ^ 2 * t ^ 2 = 1 then
    (α / Real.sqrt 2) *
      ((1 + 2 / π) * Real.sin (π / (4 * α)) + (1 - 2 / π) * Real.cos (π / (4 * α)))
  else
    (1 / (1 - 16 * α ^ 2 * t ^ 2)) *
      (Real.sin ((1 - α) * π * t) / (π * t) + 4 * α * Real.cos ((1 + α) * π * t) / π)

/-- Unfolding lemma for `rrcPulse`. -/
lemma rrcPulse_def (α t : ℝ) :
    rrcPulse α t =
      if t = 0 then 1 - α + 4 * α / π
      else if 16 * α ^ 2 * t ^ 2 = 1 then
        (α / Real.sqrt 2) *
          ((1 + 2 / π) * Real.sin (π / (4 * α)) + (1 - 2 / π) * Real.cos (π / (4 * α)))
      else
        (1 / (1 - 16 * α ^ 2 * t ^ 2)) *
          (Real.sin ((1 - α) * π * t) / (π * t) + 4 * α * Real.cos ((1 + α) * π * t) / π) := by
  rfl

/-- Unit roll-off (`α = 1`) root raised-cosine pulse, extended continuously at `|t| = 1 / 4`. -/
def rrc1Pulse (t : ℝ) : ℝ :=
  if |t| = 1 / 4 then 1 else 4 * Real.cos (2 * π * t) / (π * (1 - 16 * t ^ 2))

/-- Unfolding lemma for `rrc1Pulse`. -/
lemma rrc1Pulse_def (t : ℝ) :
    rrc1Pulse t =
      if |t| = 1 / 4 then 1 else 4 * Real.cos (2 * π * t) / (π * (1 - 16 * t ^ 2)) := by
  rfl

/-- Even symmetry of the unit-roll-off RRC pulse. -/
@[simp]
theorem rrc1Pulse_neg (t : ℝ) : rrc1Pulse (-t) = rrc1Pulse t := by
  simp only [rrc1Pulse, abs_neg, mul_neg, Real.cos_neg, neg_sq]

/-- Value of the unit-roll-off RRC pulse at the origin. -/
@[simp]
theorem rrc1Pulse_zero : rrc1Pulse 0 = 4 / π := by
  simp [rrc1Pulse]

/-- Value of the unit-roll-off RRC pulse at `t = 1 / 4`. -/
theorem rrc1Pulse_quarter : rrc1Pulse (1 / 4) = 1 := by
  simp [rrc1Pulse]

/-- Value of the unit-roll-off RRC pulse at `t = -1 / 4`. -/
@[simp]
theorem rrc1Pulse_neg_quarter : rrc1Pulse (-1 / 4) = 1 := by
  rw [show (-1 / 4 : ℝ) = -(1 / 4) by norm_num, rrc1Pulse_neg, rrc1Pulse_quarter]

/-- Closed-form expression for `rrc1Pulse t` away from `t = ±1 / 4`. -/
theorem rrc1Pulse_apply_of_ne {t : ℝ} (h1 : t ≠ 1 / 4) (h2 : t ≠ -1 / 4) :
    rrc1Pulse t = 4 * Real.cos (2 * π * t) / (π * (1 - 16 * t ^ 2)) := by
  have habs : |t| ≠ 1 / 4 := by
    rw [ne_eq, abs_eq (by norm_num)]
    push Not
    exact ⟨h1, fun h ↦ h2 (by linarith)⟩
  rw [rrc1Pulse_def, ite_eq_right_iff]
  intro h
  exact absurd h habs

/-- The unit-roll-off RRC pulse agrees everywhere with `rrcPulse 1`. -/
theorem rrc1Pulse_eq_rrcPulse (t : ℝ) : rrc1Pulse t = rrcPulse 1 t := by
  by_cases h0 : t = 0
  · subst h0
    simp [rrcPulse]
  · by_cases hq : t = 1 / 4
    · subst hq
      have hsq : (16 : ℝ) * 1 ^ 2 * (1 / 4) ^ 2 = 1 := by norm_num
      have hne : (1 / 4 : ℝ) ≠ 0 := by norm_num
      rw [rrc1Pulse_quarter, rrcPulse_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        ite_eq_left_iff.mpr (fun h ↦ absurd hsq h)]
      simp only [one_div, mul_one, Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp
      ring
    · by_cases hnq : t = -1 / 4
      · subst hnq
        have hsq : (16 : ℝ) * 1 ^ 2 * (-1 / 4) ^ 2 = 1 := by norm_num
        have hne : (-1 / 4 : ℝ) ≠ 0 := by norm_num
        rw [rrc1Pulse_neg_quarter, rrcPulse_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          ite_eq_left_iff.mpr (fun h ↦ absurd hsq h)]
        simp only [one_div, mul_one, Real.sin_pi_div_four, Real.cos_pi_div_four]
        have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
        field_simp
        ring
      · have hsq : (16 : ℝ) * 1 ^ 2 * t ^ 2 ≠ 1 := by
          intro h
          have h1 : (4 * t) ^ 2 = 1 ^ 2 := by linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h2 | h2
          · exact hq (by linarith)
          · exact hnq (by linarith)
        rw [rrc1Pulse_apply_of_ne hq hnq, rrcPulse_def,
          ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hsq)]
        simp only [sub_self, zero_mul, Real.sin_zero, zero_div, zero_add, one_add_one_eq_two,
          mul_one]
        have hpi : π ≠ 0 := Real.pi_ne_zero
        field_simp

private lemma rrc1Pulse_eq_sinc_of_ne {t : ℝ} (ht : t ≠ -1 / 4) :
    rrc1Pulse t = (2 / (1 + 4 * t)) * Real.sinc (π * (1 - 4 * t) / 2) := by
  by_cases hq : t = 1 / 4
  · subst hq
    rw [rrc1Pulse_quarter]
    norm_num
  · have h1 : 1 - 4 * t ≠ 0 := sub_ne_zero.mpr (fun h ↦ hq (by linarith))
    have h2 : 1 + 4 * t ≠ 0 := fun h ↦ ht (by linarith)
    have hu : π * (1 - 4 * t) / 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero Real.pi_ne_zero h1) two_ne_zero
    rw [rrc1Pulse_apply_of_ne hq ht, Real.sinc_of_ne_zero hu]
    have hcos : Real.cos (2 * π * t) = Real.sin (π * (1 - 4 * t) / 2) := by
      rw [show π * (1 - 4 * t) / 2 = π / 2 - 2 * π * t by ring, Real.sin_pi_div_two_sub]
    rw [hcos, show 1 - 16 * t ^ 2 = (1 - 4 * t) * (1 + 4 * t) by ring]
    field_simp
    ring

/-- Continuity of the unit-roll-off RRC pulse on `ℝ`. -/
theorem continuous_rrc1Pulse : Continuous rrc1Pulse := by
  let g : ℝ → ℝ := fun t ↦ (2 / (1 + 4 * t)) * Real.sinc (π * (1 - 4 * t) / 2)
  have hg : ContinuousOn g (Ioi (-1 / 4)) := by
    refine ContinuousOn.mul ?_ (Real.continuous_sinc.comp (by fun_prop)).continuousOn
    refine ContinuousOn.div₀ continuousOn_const (by fun_prop) fun t ht ↦ ?_
    have hlt : -1 / 4 < t := ht
    linarith
  have h_ioi : ContinuousOn rrc1Pulse (Ioi (-1 / 4)) :=
    hg.congr fun t ht ↦ rrc1Pulse_eq_sinc_of_ne (ne_of_gt ht)
  have h_iio : ContinuousOn rrc1Pulse (Iio (1 / 4)) := by
    have hneg_cont : ContinuousOn (fun t ↦ g (-t)) (Iio (1 / 4)) := by
      refine ContinuousOn.mul ?_ (Real.continuous_sinc.comp (by fun_prop)).continuousOn
      refine ContinuousOn.div₀ continuousOn_const (by fun_prop) fun t ht ↦ ?_
      have hlt : t < 1 / 4 := ht
      linarith
    refine hneg_cont.congr fun t ht ↦ ?_
    have hgt : -1 / 4 < -t := by linarith [show t < 1 / 4 from ht]
    rw [← rrc1Pulse_neg, rrc1Pulse_eq_sinc_of_ne (ne_of_gt hgt)]
  have huniv : Ioi (-1 / 4 : ℝ) ∪ Iio (1 / 4 : ℝ) = univ := by
    ext t
    simp only [mem_union, mem_Ioi, mem_Iio, mem_univ, iff_true]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · right; linarith
    · left; norm_num
    · left; linarith
  rw [← continuousOn_univ, ← huniv]
  exact h_ioi.union_of_isOpen h_iio isOpen_Ioi isOpen_Iio

private lemma abs_rrc1Pulse_le_two (t : ℝ) : |rrc1Pulse t| ≤ 2 := by
  wlog ht : 0 ≤ t generalizing t
  · rw [← rrc1Pulse_neg]
    exact this (-t) (by linarith)
  have hne : t ≠ -1 / 4 := by linarith
  rw [rrc1Pulse_eq_sinc_of_ne hne, abs_mul]
  have h1 : 0 < 1 + 4 * t := by linarith
  have h2 : |2 / (1 + 4 * t)| ≤ 2 := by
    rw [abs_of_pos (div_pos two_pos h1)]
    exact div_le_self zero_le_two (by linarith)
  calc
    |2 / (1 + 4 * t)| * |Real.sinc (π * (1 - 4 * t) / 2)|
        ≤ 2 * 1 := mul_le_mul h2 (Real.abs_sinc_le_one _) (abs_nonneg _) zero_le_two
    _ = 2 := mul_one 2

private lemma integrableOn_rrc1Pulse_of_one_le_sq {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : ∀ t ∈ s, 1 ≤ t ^ 2) : IntegrableOn rrc1Pulse s := by
  have h_const : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) s :=
    integrable_inv_one_add_sq.integrableOn
  refine (h_const.const_mul 4).mono' continuous_rrc1Pulse.aestronglyMeasurable.restrict ?_
  refine ae_restrict_of_forall_mem hs fun t ht ↦ ?_
  have htsq : 1 ≤ t ^ 2 := hsub t ht
  have hq1 : t ≠ 1 / 4 := fun h ↦ by rw [h] at htsq; norm_num at htsq
  have hq2 : t ≠ -1 / 4 := fun h ↦ by rw [h] at htsq; norm_num at htsq
  rw [Real.norm_eq_abs, rrc1Pulse_apply_of_ne hq1 hq2, abs_div, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos Real.pi_pos, ← div_eq_mul_inv]
  have hden : 1 + t ^ 2 ≤ |1 - 16 * t ^ 2| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have hpi : 1 ≤ π := by linarith [Real.two_le_pi]
  have hprod : 1 + t ^ 2 ≤ π * |1 - 16 * t ^ 2| := by
    calc
      1 + t ^ 2 ≤ 1 * |1 - 16 * t ^ 2| := by linarith
      _ ≤ π * |1 - 16 * t ^ 2| := mul_le_mul_of_nonneg_right hpi (abs_nonneg _)
  calc
    4 * |Real.cos (2 * π * t)| / (π * |1 - 16 * t ^ 2|)
        ≤ 4 * 1 / (π * |1 - 16 * t ^ 2|) := by
          gcongr
          exact Real.abs_cos_le_one _
    _ = 4 / (π * |1 - 16 * t ^ 2|) := by ring
    _ ≤ 4 / (1 + t ^ 2) := by gcongr

/-- Global Lebesgue integrability of `rrc1Pulse` on `ℝ`. -/
theorem integrable_rrc1Pulse : Integrable rrc1Pulse := by
  have h_iic : IntegrableOn rrc1Pulse (Iic (-1)) :=
    integrableOn_rrc1Pulse_of_one_le_sq measurableSet_Iic fun t ht ↦ by
      have hlt : t ≤ -1 := ht
      nlinarith [mul_self_nonneg (t + 1)]
  have h_icc : IntegrableOn rrc1Pulse (Icc (-1) 1) := continuous_rrc1Pulse.integrableOn_Icc
  have h_ici : IntegrableOn rrc1Pulse (Ici 1) :=
    integrableOn_rrc1Pulse_of_one_le_sq measurableSet_Ici fun t ht ↦ by
      have hgt : 1 ≤ t := ht
      nlinarith [mul_self_nonneg (t - 1)]
  have huniv : Iic (-1 : ℝ) ∪ Icc (-1 : ℝ) 1 ∪ Ici (1 : ℝ) = univ := by
    ext x
    simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    rcases le_total x (-1) with h1 | h1
    · left; left; exact h1
    · rcases le_total x 1 with h2 | h2
      · left; right; exact ⟨h1, h2⟩
      · right; exact h2
  rw [← integrableOn_univ, ← huniv]
  exact (h_iic.union h_icc).union h_ici

/-- Global Lebesgue integrability of `t ↦ rrc1Pulse t * rrc1Pulse (t - a)` for any shift `a`. -/
theorem integrable_rrc1Pulse_mul_shift (a : ℝ) :
    Integrable (fun t : ℝ ↦ rrc1Pulse t * rrc1Pulse (t - a)) := by
  have hcont : Continuous (fun t : ℝ ↦ rrc1Pulse (t - a)) :=
    continuous_rrc1Pulse.comp (continuous_id.sub continuous_const)
  refine (integrable_rrc1Pulse.bdd_mul (c := 2) hcont.aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)).congr (ae_of_all _ fun t ↦ mul_comm _ _)
  simpa [Real.norm_eq_abs] using abs_rrc1Pulse_le_two (t - a)

/-- Frequency-domain spectrum of the unit-roll-off RRC pulse, supported on `[-1, 1]`. -/
def rrc1Freq (f : ℝ) : ℝ :=
  if |f| ≤ 1 then Real.cos (π * f / 2) else 0

/-- Unfolding lemma for `rrc1Freq`. -/
lemma rrc1Freq_def (f : ℝ) :
    rrc1Freq f = if |f| ≤ 1 then Real.cos (π * f / 2) else 0 := by
  rfl

/-- Even symmetry of `rrc1Freq`. -/
@[simp]
theorem rrc1Freq_neg (f : ℝ) : rrc1Freq (-f) = rrc1Freq f := by
  simp only [rrc1Freq, abs_neg, mul_neg, neg_div, Real.cos_neg]

/-- Value of `rrc1Freq` at zero frequency. -/
@[simp]
theorem rrc1Freq_zero : rrc1Freq 0 = 1 := by
  simp [rrc1Freq]

/-- Vanishing of `rrc1Freq` outside `[-1, 1]`. -/
lemma rrc1Freq_of_one_lt_abs {f : ℝ} (hf : 1 < |f|) : rrc1Freq f = 0 := by
  simp [rrc1Freq, not_le.mpr hf]

/-- Continuity of `rrc1Freq` on `ℝ`. -/
theorem continuous_rrc1Freq : Continuous rrc1Freq := by
  refine Continuous.if (fun f hf ↦ ?_) (by fun_prop) continuous_zero
  have hset : {x : ℝ | |x| ≤ 1} = Icc (-1 : ℝ) 1 := by
    ext x
    simp [abs_le]
  rw [hset, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)] at hf
  rcases hf with rfl | rfl
  · rw [show π * (-1 : ℝ) / 2 = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  · simp

private lemma rrc1Freq_eq_indicator :
    rrc1Freq = (Icc (-1 : ℝ) 1).indicator (fun f ↦ Real.cos (π * f / 2)) := by
  ext f
  by_cases hf : f ∈ Icc (-1 : ℝ) 1
  · have habs : |f| ≤ 1 := abs_le.mpr hf
    simp [rrc1Freq, hf, habs]
  · have habs : ¬(|f| ≤ 1) := mt abs_le.mp hf
    simp [rrc1Freq, hf, habs]

/-- Global Lebesgue integrability of `rrc1Freq` on `ℝ`. -/
theorem integrable_rrc1Freq : Integrable rrc1Freq := by
  rw [rrc1Freq_eq_indicator]
  have hcont : Continuous (fun f : ℝ ↦ Real.cos (π * f / 2)) := by fun_prop
  exact hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc

/-- Unit-energy scaled pulse `p(t) = p₀(t / Ts) / √Ts`. -/
def unitEnergyPulse (p₀ : ℝ → ℝ) (Ts t : ℝ) : ℝ :=
  p₀ (t / Ts) / Real.sqrt Ts

/-- Unfolding lemma for `unitEnergyPulse`. -/
lemma unitEnergyPulse_def (p₀ : ℝ → ℝ) (Ts t : ℝ) :
    unitEnergyPulse p₀ Ts t = p₀ (t / Ts) / Real.sqrt Ts := by
  rfl

/-- Finite-window linearly modulated signal `∑ k ∈ [a, b], s_k p(t - k Ts)`. -/
def finLinearModSignal (a b : ℤ) (s : ℤ → ℂ) (p : ℝ → ℝ) (Ts t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc a b, s k * (p (t - k * Ts) : ℂ)

/-- Unfolding lemma for `finLinearModSignal`. -/
lemma finLinearModSignal_def (a b : ℤ) (s : ℤ → ℂ) (p : ℝ → ℝ) (Ts t : ℝ) :
    finLinearModSignal a b s p Ts t = ∑ k ∈ Finset.Icc a b, s k * (p (t - k * Ts) : ℂ) := by
  rfl

/-- Finite-window pulse-shape binary multiplex (PSBM) modulated signal using `rrc1Pulse` scaled
by `2 * Ts` with symbol spacing `Ts` (50% packing). -/
def psbmFinSignal (a b : ℤ) (s : ℤ → ℂ) (Ts t : ℝ) : ℂ :=
  finLinearModSignal a b s (fun u ↦ unitEnergyPulse rrc1Pulse (2 * Ts) u) Ts t

/-- Unfolding lemma for `psbmFinSignal`. -/
lemma psbmFinSignal_def (a b : ℤ) (s : ℤ → ℂ) (Ts t : ℝ) :
    psbmFinSignal a b s Ts t =
      finLinearModSignal a b s (fun u ↦ unitEnergyPulse rrc1Pulse (2 * Ts) u) Ts t := by
  rfl

/-- Finite-window offset-QPSK modulated signal, delaying the imaginary quadrature component by
half a symbol period `Ts / 2`. -/
def oqpskFinSignal (a b : ℤ) (c : ℤ → ℂ) (p : ℝ → ℝ) (Ts t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc a b,
    (((c k).re : ℂ) * (p (t - k * Ts) : ℂ) +
      Complex.I * ((c k).im : ℂ) * (p (t - k * Ts - Ts / 2) : ℂ))

/-- Unfolding lemma for `oqpskFinSignal`. -/
lemma oqpskFinSignal_def (a b : ℤ) (c : ℤ → ℂ) (p : ℝ → ℝ) (Ts : ℝ) :
    oqpskFinSignal a b c p Ts = fun t ↦
      ∑ k ∈ Finset.Icc a b,
        (((c k).re : ℂ) * (p (t - k * Ts) : ℂ) +
          Complex.I * ((c k).im : ℂ) * (p (t - k * Ts - Ts / 2) : ℂ)) := by
  rfl

/-- Pointwise evaluation lemma for `oqpskFinSignal`. -/
@[simp]
lemma oqpskFinSignal_apply (a b : ℤ) (c : ℤ → ℂ) (p : ℝ → ℝ) (Ts t : ℝ) :
    oqpskFinSignal a b c p Ts t =
      ∑ k ∈ Finset.Icc a b,
        (((c k).re : ℂ) * (p (t - k * Ts) : ℂ) +
          Complex.I * ((c k).im : ℂ) * (p (t - k * Ts - Ts / 2) : ℂ)) := by
  rfl

/-- Correlative coding index reindexing: for data `c : ℤ → ℂ` supported on `Finset.Icc a b`
and FIR filter weights `v : Fin K → ℂ` generating `s k = ∑ i : Fin K, v i * c (k - i)`,
the modulated waveform over `Finset.Icc a (b + K - 1)` equals the compound-pulse sum over
`Finset.Icc a b`. -/
theorem correlative_coding_reindexing (a b : ℤ) (K : ℕ) (c s : ℤ → ℂ) (v : Fin K → ℂ)
    (p : ℝ → ℝ) (Ts t : ℝ)
    (hc : ∀ k, k ∉ Finset.Icc a b → c k = 0)
    (hs : ∀ k, s k = ∑ i : Fin K, v i * c (k - i)) :
    ∑ k ∈ Finset.Icc a (b + K - 1), s k * (p (t - k * Ts) : ℂ) =
      ∑ k ∈ Finset.Icc a b, c k * (∑ i : Fin K, v i * (p (t - (k + i) * Ts) : ℂ)) := by
  have h1 :
      ∑ k ∈ Finset.Icc a (b + K - 1), s k * (p (t - k * Ts) : ℂ) =
        ∑ i : Fin K, v i *
          ∑ k ∈ Finset.Icc a (b + K - 1), c (k - i) * (p (t - k * Ts) : ℂ) := by
    simp_rw [hs, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [h1]
  have h2 :
      ∀ i : Fin K,
        (∑ k ∈ Finset.Icc a (b + K - 1), c (k - i) * (p (t - k * Ts) : ℂ)) =
          ∑ m ∈ Finset.Icc a b, c m * (p (t - (m + i) * Ts) : ℂ) := by
    intro i
    have himg :
        (Finset.Icc a (b + K - 1)).image (fun k : ℤ ↦ k - (i : ℤ)) =
          Finset.Icc (a - i) (b + K - 1 - i) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
        omega
      · rintro ⟨hm1, hm2⟩
        refine ⟨m + i, ⟨by omega, by omega⟩, by omega⟩
    have hinj : ∀ k₁ ∈ Finset.Icc a (b + K - 1), ∀ k₂ ∈ Finset.Icc a (b + K - 1),
        k₁ - (i : ℤ) = k₂ - (i : ℤ) → k₁ = k₂ := fun k₁ _ k₂ _ h ↦ by omega
    have hsum_img :
        (∑ k ∈ Finset.Icc a (b + K - 1), c (k - i) * (p (t - k * Ts) : ℂ)) =
          ∑ m ∈ Finset.Icc (a - i) (b + K - 1 - i), c m * (p (t - (m + i) * Ts) : ℂ) := by
      rw [← himg, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : ((k - (i : ℤ) : ℤ) : ℝ) + ((i : ℕ) : ℝ) = (k : ℝ) := by
        push_cast
        ring
      rw [hk]
    rw [hsum_img]
    have hsub : Finset.Icc a b ⊆ Finset.Icc (a - i) (b + K - 1 - i) := by
      intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      have hi : (i : ℤ) ≤ (K : ℤ) - 1 := by omega
      omega
    symm
    refine Finset.sum_subset hsub fun m _ hm_not ↦ ?_
    rw [hc m hm_not, zero_mul]
  simp_rw [h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Faster-than-Nyquist symbol period identity: if `Tp = Ts / (1 - τ)` with `τ ≠ 1`, then
`k * (1 - τ) * Tp = k * Ts`. -/
theorem ftn_packing_period_eq {k Tp Ts τ : ℝ} (hτ : τ ≠ 1) (hTp : Tp = Ts / (1 - τ)) :
    k * (1 - τ) * Tp = k * Ts := by
  have h1 : 1 - τ ≠ 0 := sub_ne_zero.mpr hτ.symm
  rw [hTp]
  field_simp

/-- Faster-than-Nyquist linear modulation signal identity (Eq. (10)): reparametrizing the
symbol spacing by `(1 - τ) * Tp` with `Tp = Ts / (1 - τ)` recovers `finLinearModSignal`. -/
theorem finLinearModSignal_ftn_eq (a b : ℤ) (s : ℤ → ℂ) (p : ℝ → ℝ)
    {Tp Ts τ : ℝ} (hτ : τ ≠ 1) (hTp : Tp = Ts / (1 - τ)) (t : ℝ) :
    ∑ k ∈ Finset.Icc a b, s k * (p (t - (k : ℝ) * (1 - τ) * Tp) : ℂ) =
      finLinearModSignal a b s p Ts t := by
  rw [finLinearModSignal_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ftn_packing_period_eq hτ hTp]

end PulseAndModulation

section FourierAndQuarterShift

private lemma integral_exp_real_mul_I (c : ℝ) :
    ∫ f in (-1 : ℝ)..1, Complex.exp (((f * c : ℝ) : ℂ) * Complex.I) =
      if c = 0 then 2 else ((2 * Real.sin c / c : ℝ) : ℂ) := by
  by_cases hc : c = 0
  · subst hc
    simp
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
    have hcC : (c : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) Complex.I_ne_zero
    let F : ℝ → ℂ := fun f ↦ Complex.exp (((f * c : ℝ) : ℂ) * Complex.I) / ((c : ℂ) * Complex.I)
    have hderiv : ∀ f ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt F (Complex.exp (((f * c : ℝ) : ℂ) * Complex.I)) f := by
      intro f _
      have h1 : HasDerivAt (fun x : ℝ ↦ (((x * c : ℝ) : ℂ) * Complex.I))
          ((c : ℂ) * Complex.I) f := by
        have hlin : HasDerivAt (fun x : ℝ ↦ x * c) c f := by
          simpa using (hasDerivAt_id f).mul_const c
        simpa using hlin.ofReal_comp.mul_const Complex.I
      convert (h1.cexp).div_const ((c : ℂ) * Complex.I) using 1
      field_simp
      rw [div_self (Complex.ofReal_ne_zero.mpr hc)]
    have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (((x * c : ℝ) : ℂ) * Complex.I))
        volume (-1) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hnum : Complex.exp (((1 * c : ℝ) : ℂ) * Complex.I) -
        Complex.exp ((((-1 : ℝ) * c : ℝ) : ℂ) * Complex.I) =
        2 * Complex.I * Complex.sin (c : ℂ) := by
      rw [Complex.sin]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [← sub_div, hnum]
    push_cast
    field_simp

/-- Forward Fourier transform of the unit-roll-off RRC spectrum `rrc1Freq` equals `rrc1Pulse`. -/
theorem fourierIntegral_rrc1Freq (t : ℝ) :
    𝓕 (fun f ↦ (rrc1Freq f : ℂ)) t = (rrc1Pulse t : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hint_eq :
      (fun f : ℝ ↦ Complex.exp (↑(-2 * π * f * t) * Complex.I) • (rrc1Freq f : ℂ)) =
        (Icc (-1 : ℝ) 1).indicator
          (fun f : ℝ ↦
            Complex.exp (↑(-2 * π * f * t) * Complex.I) * (Real.cos (π * f / 2) : ℂ)) := by
    ext f
    by_cases hf : f ∈ Icc (-1 : ℝ) 1
    · have habs : |f| ≤ 1 := abs_le.mpr hf
      simp [rrc1Freq, hf, habs, smul_eq_mul]
    · have habs : ¬(|f| ≤ 1) := mt abs_le.mp hf
      simp [rrc1Freq, hf, habs, smul_eq_mul]
  rw [hint_eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hi1 : IntervalIntegrable
      (fun f : ℝ ↦ Complex.exp (((f * (π / 2 - 2 * π * t) : ℝ) : ℂ) * Complex.I))
      volume (-1) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun f : ℝ ↦ Complex.exp (((f * -(π / 2 + 2 * π * t) : ℝ) : ℂ) * Complex.I))
      volume (-1) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hsplit :
      (∫ f in (-1 : ℝ)..1,
        Complex.exp (↑(-2 * π * f * t) * Complex.I) * (Real.cos (π * f / 2) : ℂ)) =
      (1 / 2 : ℂ) *
        ((∫ f in (-1 : ℝ)..1, Complex.exp (((f * (π / 2 - 2 * π * t) : ℝ) : ℂ) * Complex.I)) +
         (∫ f in (-1 : ℝ)..1, Complex.exp (((f * -(π / 2 + 2 * π * t) : ℝ) : ℂ) * Complex.I))) := by
    rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun f _ ↦ ?_
    have hcos_eq : (Real.cos (π * f / 2) : ℂ) =
        (Complex.exp (((π * f / 2 : ℝ) : ℂ) * Complex.I) +
          Complex.exp (((-(π * f / 2) : ℝ) : ℂ) * Complex.I)) / 2 := by
      rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [hcos_eq]
    have hexp1 :
        Complex.exp (↑(-2 * π * f * t) * Complex.I) *
          (Complex.exp (((π * f / 2 : ℝ) : ℂ) * Complex.I) / 2) =
          (1 / 2 : ℂ) * Complex.exp (((f * (π / 2 - 2 * π * t) : ℝ) : ℂ) * Complex.I) := by
      rw [mul_div_assoc', ← Complex.exp_add, div_eq_mul_inv, mul_comm _ (2 : ℂ)⁻¹, ← one_div]
      congr 2
      push_cast
      ring
    have hexp2 :
        Complex.exp (↑(-2 * π * f * t) * Complex.I) *
          (Complex.exp (((-(π * f / 2) : ℝ) : ℂ) * Complex.I) / 2) =
          (1 / 2 : ℂ) * Complex.exp (((f * -(π / 2 + 2 * π * t) : ℝ) : ℂ) * Complex.I) := by
      rw [mul_div_assoc', ← Complex.exp_add, div_eq_mul_inv, mul_comm _ (2 : ℂ)⁻¹, ← one_div]
      congr 2
      push_cast
      ring
    rw [add_div, mul_add, hexp1, hexp2, ← mul_add]
  rw [hsplit, integral_exp_real_mul_I, integral_exp_real_mul_I]
  by_cases hq : t = 1 / 4
  · subst hq
    have hc1 : π / 2 - 2 * π * (1 / 4 : ℝ) = 0 := by ring
    have hc2 : -(π / 2 + 2 * π * (1 / 4 : ℝ)) = -π := by ring
    have hne : (-π : ℝ) ≠ 0 := neg_ne_zero.mpr Real.pi_ne_zero
    rw [hc1, hc2, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    have hval : (1 / 2 : ℂ) * (2 + ((2 * Real.sin (-π) / -π : ℝ) : ℂ)) = 1 := by simp
    rw [hval, rrc1Pulse_quarter, Complex.ofReal_one]
  · by_cases hnq : t = -1 / 4
    · subst hnq
      have hc1 : π / 2 - 2 * π * (-1 / 4 : ℝ) = π := by ring
      have hc2 : -(π / 2 + 2 * π * (-1 / 4 : ℝ)) = 0 := by ring
      rw [hc1, hc2, ite_eq_right_iff.mpr (fun h ↦ absurd h Real.pi_ne_zero),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hval : (1 / 2 : ℂ) * (((2 * Real.sin π / π : ℝ) : ℂ) + 2) = 1 := by simp
      rw [hval, rrc1Pulse_neg_quarter, Complex.ofReal_one]
    · have hc1 : π / 2 - 2 * π * t ≠ 0 := by
        intro h
        apply hq
        have hpi : π ≠ 0 := Real.pi_ne_zero
        have h1 : π * (1 / 2 - 2 * t) = 0 := by linarith
        rcases mul_eq_zero.mp h1 with hpi0 | ht0
        · exact absurd hpi0 hpi
        · linarith
      have hc2 : -(π / 2 + 2 * π * t) ≠ 0 := by
        intro h
        apply hnq
        have hpi : π ≠ 0 := Real.pi_ne_zero
        have h1 : π * (1 / 2 + 2 * t) = 0 := by linarith
        rcases mul_eq_zero.mp h1 with hpi0 | ht0
        · exact absurd hpi0 hpi
        · linarith
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hc2), rrc1Pulse_apply_of_ne hq hnq]
      have hs1 : Real.sin (π / 2 - 2 * π * t) = Real.cos (2 * π * t) :=
        Real.sin_pi_div_two_sub _
      have hs2 : Real.sin (-(π / 2 + 2 * π * t)) = -Real.cos (2 * π * t) := by
        rw [Real.sin_neg, show π / 2 + 2 * π * t = π / 2 - (-2 * π * t) by ring,
          Real.sin_pi_div_two_sub, show -2 * π * t = -(2 * π * t) by ring, Real.cos_neg]
      have hreal :
          (1 / 2 : ℝ) * (2 * Real.sin (π / 2 - 2 * π * t) / (π / 2 - 2 * π * t) +
            2 * Real.sin (-(π / 2 + 2 * π * t)) / -(π / 2 + 2 * π * t)) =
            4 * Real.cos (2 * π * t) / (π * (1 - 16 * t ^ 2)) := by
        rw [hs1, hs2]
        have hpi : π ≠ 0 := Real.pi_ne_zero
        have h1m : 1 - 4 * t ≠ 0 := fun h ↦ hq (by linarith)
        have h1p : 1 + 4 * t ≠ 0 := fun h ↦ hnq (by linarith)
        have h16 : (1 - 4 * t) * (1 + 4 * t) = 1 - 16 * t ^ 2 := by ring
        have hterm1 :
            2 * Real.cos (2 * π * t) / (π / 2 - 2 * π * t) =
              4 * Real.cos (2 * π * t) * (1 + 4 * t) / (π * (1 - 16 * t ^ 2)) := by
          have hd : π * (1 - 4 * t) / 2 ≠ 0 := by simp [hpi, h1m]
          have hden : π * ((1 - 4 * t) * (1 + 4 * t)) ≠ 0 := by simp [hpi, h1m, h1p]
          rw [← h16, show π / 2 - 2 * π * t = π * (1 - 4 * t) / 2 by ring,
            div_eq_div_iff hd hden]
          ring
        have hterm2 :
            2 * -Real.cos (2 * π * t) / -(π / 2 + 2 * π * t) =
              4 * Real.cos (2 * π * t) * (1 - 4 * t) / (π * (1 - 16 * t ^ 2)) := by
          have hd : -(π * (1 + 4 * t) / 2) ≠ 0 := by simp [hpi, h1p]
          have hden : π * ((1 - 4 * t) * (1 + 4 * t)) ≠ 0 := by simp [hpi, h1m, h1p]
          rw [← h16, show -(π / 2 + 2 * π * t) = -(π * (1 + 4 * t) / 2) by ring,
            div_eq_div_iff hd hden]
          ring
        rw [hterm1, hterm2]
        ring
      simpa using congr_arg (fun x : ℝ ↦ (x : ℂ)) hreal

/-- Inverse Fourier duality: the Fourier transform of `rrc1Pulse` equals `rrc1Freq`. -/
theorem fourierIntegral_rrc1Pulse (f : ℝ) :
    𝓕 (fun t ↦ (rrc1Pulse t : ℂ)) f = (rrc1Freq f : ℂ) := by
  let g : ℝ → ℂ := fun ξ ↦ (rrc1Freq ξ : ℂ)
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp continuous_rrc1Freq
  have hg_int : Integrable g := integrable_rrc1Freq.ofReal
  have hFg_eq : 𝓕 g = fun t ↦ (rrc1Pulse t : ℂ) := funext fourierIntegral_rrc1Freq
  have hFg_int : Integrable (𝓕 g) := by
    rw [hFg_eq]
    exact integrable_rrc1Pulse.ofReal
  have hinv_eq : 𝓕⁻ g = fun t ↦ (rrc1Pulse t : ℂ) := by
    ext t
    rw [Real.fourierInv_eq_fourier_neg, fourierIntegral_rrc1Freq, rrc1Pulse_neg]
  have hinv := hg_cont.fourier_fourierInv_eq hg_int hFg_int
  rw [hinv_eq] at hinv
  exact congr_fun hinv f

/-- Parseval formula for the time-shifted overlap integral of `rrc1Pulse`. -/
theorem integral_rrc1Pulse_mul_shift (a : ℝ) :
    ∫ t : ℝ, rrc1Pulse t * rrc1Pulse (t - a) =
      ∫ f in (-1 : ℝ)..1, Real.cos (π * f / 2) ^ 2 * Real.cos (2 * π * a * f) := by
  let F : ℝ → ℂ := fun f ↦ (rrc1Freq f : ℂ)
  let G : ℝ → ℂ := fun t ↦ (rrc1Pulse (t - a) : ℂ)
  have hF_int : Integrable F := integrable_rrc1Freq.ofReal
  have hG_int : Integrable G := (integrable_rrc1Pulse.comp_sub_right a).ofReal
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hF_int hG_int
  have hlhs :
      (∫ t : ℝ, (VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) F t) • G t) =
        ((∫ t : ℝ, rrc1Pulse t * rrc1Pulse (t - a) : ℝ) : ℂ) := by
    have hint_eq :
        (fun t : ℝ ↦ (VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) F t) • G t) =
          fun t : ℝ ↦ ((rrc1Pulse t * rrc1Pulse (t - a) : ℝ) : ℂ) := by
      ext t
      have ht : VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) F t = (rrc1Pulse t : ℂ) :=
        fourierIntegral_rrc1Freq t
      simp only [ht, G, smul_eq_mul, Complex.ofReal_mul]
    rw [hint_eq, integral_complex_ofReal]
  have hrhs_fn :
      ∀ f : ℝ,
        F f • VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ).flip G f =
          ((rrc1Freq f ^ 2 : ℝ) : ℂ) * Complex.exp (↑(-2 * π * a * f) * Complex.I) := by
    intro f
    have hflip_eq :
        VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ).flip G f =
          VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) G f := by
      rw [VectorFourier.fourierIntegral, VectorFourier.fourierIntegral]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp
    have hG_comp : G = (fun t : ℝ ↦ (rrc1Pulse t : ℂ)) ∘ (fun t : ℝ ↦ t + (-a)) := by
      ext t
      simp [G, sub_eq_add_neg]
    have hshift := VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ ℝ)
      (fun t : ℝ ↦ (rrc1Pulse t : ℂ)) (-a)
    have hinner : ((innerₗ ℝ) (-a)) f = -a * f := by
      simp [mul_comm]
    have hshift_f :
        VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) G f =
          Complex.exp (↑(-2 * π * a * f) * Complex.I) * (rrc1Freq f : ℂ) := by
      rw [hG_comp, hshift]
      simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      have hf_eq : VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ)
          (fun t : ℝ ↦ (rrc1Pulse t : ℂ)) f = (rrc1Freq f : ℂ) :=
        fourierIntegral_rrc1Pulse f
      rw [hf_eq, hinner]
      congr 2
      push_cast
      ring
    rw [hflip_eq, hshift_f]
    simp only [F, smul_eq_mul]
    push_cast
    ring
  have hrhs :
      (∫ f : ℝ, F f • VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ).flip G f) =
        ∫ f in (-1 : ℝ)..1,
          ((Real.cos (π * f / 2) ^ 2 : ℝ) : ℂ) * Complex.exp (↑(-2 * π * a * f) * Complex.I) := by
    simp_rw [hrhs_fn]
    have hind :
        (fun f : ℝ ↦ ((rrc1Freq f ^ 2 : ℝ) : ℂ) * Complex.exp (↑(-2 * π * a * f) * Complex.I)) =
          (Icc (-1 : ℝ) 1).indicator
            (fun f : ℝ ↦ ((Real.cos (π * f / 2) ^ 2 : ℝ) : ℂ) *
              Complex.exp (↑(-2 * π * a * f) * Complex.I)) := by
      ext f
      by_cases hf : f ∈ Icc (-1 : ℝ) 1
      · have habs : |f| ≤ 1 := abs_le.mpr hf
        simp [rrc1Freq, hf, habs]
      · have habs : ¬(|f| ≤ 1) := mt abs_le.mp hf
        simp [rrc1Freq, hf, habs]
    rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcomplex :
      ((∫ t : ℝ, rrc1Pulse t * rrc1Pulse (t - a) : ℝ) : ℂ) =
        ∫ f in (-1 : ℝ)..1,
          ((Real.cos (π * f / 2) ^ 2 : ℝ) : ℂ) * Complex.exp (↑(-2 * π * a * f) * Complex.I) :=
    hlhs.symm.trans (hflip.trans hrhs)
  have hint_c : IntervalIntegrable
      (fun f : ℝ ↦ ((Real.cos (π * f / 2) ^ 2 : ℝ) : ℂ) *
        Complex.exp (↑(-2 * π * a * f) * Complex.I)) volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hre := congr_arg Complex.re hcomplex
  rw [Complex.ofReal_re, ← Complex.reCLM_apply,
    ← Complex.reCLM.intervalIntegral_comp_comm hint_c] at hre
  rw [hre]
  refine intervalIntegral.integral_congr fun f _ ↦ ?_
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re]
  rw [show (-2 : ℝ) * π * a * f = -(2 * π * a * f) by ring, Real.cos_neg]
  ring

private lemma intervalIntegral_cos_pi_mul_div_two (m : ℤ) :
    ∫ f in (-1 : ℝ)..1, Real.cos (π * (m : ℝ) * f / 2) =
      if m = 0 then 2 else 4 * Real.sin (π * (m : ℝ) / 2) / (π * (m : ℝ)) := by
  by_cases hm : m = 0
  · subst hm
    simp
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hpm : π * (m : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero hmR
    let F : ℝ → ℝ := fun f ↦ 2 * Real.sin (π * (m : ℝ) * f / 2) / (π * (m : ℝ))
    have hderiv : ∀ f ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt F (Real.cos (π * (m : ℝ) * f / 2)) f := by
      intro f _
      have hlin : HasDerivAt (fun x : ℝ ↦ π * (m : ℝ) * x / 2) (π * (m : ℝ) / 2) f := by
        simpa using ((hasDerivAt_id f).const_mul (π * (m : ℝ))).div_const 2
      have hsin : HasDerivAt (fun x : ℝ ↦ 2 * Real.sin (π * (m : ℝ) * x / 2) / (π * (m : ℝ)))
          (2 * (Real.cos (π * (m : ℝ) * f / 2) * (π * (m : ℝ) / 2)) / (π * (m : ℝ))) f :=
        (hlin.sin.const_mul 2).div_const (π * (m : ℝ))
      convert hsin using 1
      field_simp
    have hint : IntervalIntegrable (fun x : ℝ ↦ Real.cos (π * (m : ℝ) * x / 2)) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hneg : π * (m : ℝ) * (-1 : ℝ) / 2 = -(π * (m : ℝ) / 2) := by ring
    have hpos : π * (m : ℝ) * (1 : ℝ) / 2 = π * (m : ℝ) / 2 := by ring
    dsimp only [F]
    rw [hpos, hneg, Real.sin_neg]
    ring

private lemma sin_pi_mul_int_div_two_even (k : ℤ) :
    Real.sin (π * ((2 * k : ℤ) : ℝ) / 2) = 0 := by
  have h : π * ((2 * k : ℤ) : ℝ) / 2 = k * π := by
    push_cast
    ring
  rw [h]
  exact Real.sin_int_mul_pi k

private lemma sin_pi_mul_int_div_two_odd (k : ℕ) :
    Real.sin (π * (((2 * k + 1 : ℕ) : ℝ)) / 2) = (-1 : ℝ) ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have h : π * (((2 * (k + 1) + 1 : ℕ) : ℝ)) / 2 =
        π * (((2 * k + 1 : ℕ) : ℝ)) / 2 + π := by
      push_cast
      ring
    rw [h, Real.sin_add_pi, ih, pow_succ]
    ring

/-- Quarter-symbol overlap integral for `rrc1Pulse` across all `n : ℕ`, including the alternating
sign factor `(-1) ^ ((n + 1) / 2)` for odd `n > 1`. -/
theorem integral_rrc1Pulse_quarter_shift (n : ℕ) :
    ∫ t : ℝ, rrc1Pulse t * rrc1Pulse (t - (n : ℝ) / 4) =
      if n = 0 then 1
      else if n = 2 then 1 / 2
      else if Even n then 0
      else (-1 : ℝ) ^ ((n + 1) / 2) * 8 / (π * ((n : ℝ) - 2) * n * (n + 2)) := by
  rw [integral_rrc1Pulse_mul_shift ((n : ℝ) / 4)]
  have htrig :
      ∀ f : ℝ,
        Real.cos (π * f / 2) ^ 2 * Real.cos (2 * π * ((n : ℝ) / 4) * f) =
          (1 / 2) * Real.cos (π * ((n : ℤ) : ℝ) * f / 2) +
          (1 / 4) * Real.cos (π * (((n : ℤ) - 2 : ℤ) : ℝ) * f / 2) +
          (1 / 4) * Real.cos (π * (((n : ℤ) + 2 : ℤ) : ℝ) * f / 2) := by
    intro f
    have hsq : Real.cos (π * f / 2) ^ 2 = (1 + Real.cos (π * f)) / 2 := by
      rw [Real.cos_sq, show 2 * (π * f / 2) = π * f by ring]
      ring
    have hprod : 2 * Real.cos (π * f) * Real.cos (π * (n : ℝ) * f / 2) =
        Real.cos (π * (((n : ℤ) - 2 : ℤ) : ℝ) * f / 2) +
          Real.cos (π * (((n : ℤ) + 2 : ℤ) : ℝ) * f / 2) := by
      rw [Real.two_mul_cos_mul_cos]
      have h1 : π * f - π * (n : ℝ) * f / 2 = -(π * (((n : ℤ) - 2 : ℤ) : ℝ) * f / 2) := by
        push_cast
        ring
      have h2 : π * f + π * (n : ℝ) * f / 2 = π * (((n : ℤ) + 2 : ℤ) : ℝ) * f / 2 := by
        push_cast
        ring
      rw [h1, h2, Real.cos_neg]
    have harg : 2 * π * ((n : ℝ) / 4) * f = π * (n : ℝ) * f / 2 := by ring
    calc
      Real.cos (π * f / 2) ^ 2 * Real.cos (2 * π * ((n : ℝ) / 4) * f)
          = ((1 + Real.cos (π * f)) / 2) * Real.cos (π * (n : ℝ) * f / 2) := by
              rw [hsq, harg]
      _ = 1 / 2 * Real.cos (π * (n : ℝ) * f / 2) +
            1 / 4 * (2 * Real.cos (π * f) * Real.cos (π * (n : ℝ) * f / 2)) := by
              ring
      _ = 1 / 2 * Real.cos (π * ((n : ℤ) : ℝ) * f / 2) +
            1 / 4 * Real.cos (π * (((n : ℤ) - 2 : ℤ) : ℝ) * f / 2) +
            1 / 4 * Real.cos (π * (((n : ℤ) + 2 : ℤ) : ℝ) * f / 2) := by
              rw [hprod]
              push_cast
              ring
  have hint_decomp :
      (∫ f in (-1 : ℝ)..1, Real.cos (π * f / 2) ^ 2 * Real.cos (2 * π * ((n : ℝ) / 4) * f)) =
        (1 / 2) * (∫ f in (-1 : ℝ)..1, Real.cos (π * ((n : ℤ) : ℝ) * f / 2)) +
        (1 / 4) * (∫ f in (-1 : ℝ)..1, Real.cos (π * (((n : ℤ) - 2 : ℤ) : ℝ) * f / 2)) +
        (1 / 4) * (∫ f in (-1 : ℝ)..1, Real.cos (π * (((n : ℤ) + 2 : ℤ) : ℝ) * f / 2)) := by
    simp_rw [htrig]
    have hi1 : IntervalIntegrable
        (fun f : ℝ ↦ Real.cos (π * ((n : ℤ) : ℝ) * f / 2)) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun f : ℝ ↦ Real.cos (π * (((n : ℤ) - 2 : ℤ) : ℝ) * f / 2)) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi3 : IntervalIntegrable
        (fun f : ℝ ↦ Real.cos (π * (((n : ℤ) + 2 : ℤ) : ℝ) * f / 2)) volume (-1) 1 :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ((hi1.const_mul _).add (hi2.const_mul _)) (hi3.const_mul _),
      intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hint_decomp, intervalIntegral_cos_pi_mul_div_two (n : ℤ),
    intervalIntegral_cos_pi_mul_div_two ((n : ℤ) - 2),
    intervalIntegral_cos_pi_mul_div_two ((n : ℤ) + 2)]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have heven : Even (k + k) := ⟨k, rfl⟩
    by_cases hk0 : k = 0
    · subst hk0
      have hs2 : Real.sin (-(π * 2) / 2) = 0 := by
        rw [show -(π * 2) / 2 = -π by ring, Real.sin_neg, Real.sin_pi]
        norm_num
      norm_num
      rw [hs2]
    · by_cases hk1 : k = 1
      · subst hk1
        have hs4 : Real.sin (π * 4 / 2) = 0 := by
          rw [show π * 4 / 2 = ((2 : ℤ) : ℝ) * π by push_cast; ring, Real.sin_int_mul_pi]
        simp [hs4]
        norm_num
      · have hn0 : k + k ≠ 0 := by omega
        have hn2 : k + k ≠ 2 := by omega
        have hm1 : ((k + k : ℕ) : ℤ) ≠ 0 := by omega
        have hm2 : ((k + k : ℕ) : ℤ) - 2 ≠ 0 := by omega
        have hm3 : ((k + k : ℕ) : ℤ) + 2 ≠ 0 := by omega
        have hs1 : Real.sin (π * (((k + k : ℕ) : ℤ) : ℝ) / 2) = 0 := by
          simpa [two_mul] using sin_pi_mul_int_div_two_even (k : ℤ)
        have hs2 : Real.sin (π * ((((k + k : ℕ) : ℤ) - 2 : ℤ) : ℝ) / 2) = 0 := by
          have hsub : (((k + k : ℕ) : ℤ) - 2 : ℤ) = 2 * ((k : ℤ) - 1) := by omega
          rw [hsub]
          exact sin_pi_mul_int_div_two_even ((k : ℤ) - 1)
        have hs3 : Real.sin (π * ((((k + k : ℕ) : ℤ) + 2 : ℤ) : ℝ) / 2) = 0 := by
          have hadd : (((k + k : ℕ) : ℤ) + 2 : ℤ) = 2 * ((k : ℤ) + 1) := by omega
          rw [hadd]
          exact sin_pi_mul_int_div_two_even ((k : ℤ) + 1)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
          ite_eq_left_iff.mpr (fun h ↦ absurd heven h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hm1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hm2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hm3),
          hs1, hs2, hs3]
        ring
  · have hn0 : 2 * k + 1 ≠ 0 := by omega
    have hn2 : 2 * k + 1 ≠ 2 := by omega
    have hnot_even : ¬Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
    have hm1 : ((2 * k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hm2 : ((2 * k + 1 : ℕ) : ℤ) - 2 ≠ 0 := by omega
    have hm3 : ((2 * k + 1 : ℕ) : ℤ) + 2 ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_even),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hm1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hm2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hm3)]
    have hs1 : Real.sin (π * (((2 * k + 1 : ℕ) : ℤ) : ℝ) / 2) = (-1 : ℝ) ^ k := by
      simpa using sin_pi_mul_int_div_two_odd k
    have hs3 : Real.sin (π * ((((2 * k + 1 : ℕ) : ℤ) + 2 : ℤ) : ℝ) / 2) = -((-1 : ℝ) ^ k) := by
      have hcast : ((((2 * k + 1 : ℕ) : ℤ) + 2 : ℤ) : ℝ) = ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hcast, sin_pi_mul_int_div_two_odd (k + 1), pow_succ]
      ring
    have hs2 : Real.sin (π * ((((2 * k + 1 : ℕ) : ℤ) - 2 : ℤ) : ℝ) / 2) = -((-1 : ℝ) ^ k) := by
      cases k with
      | zero =>
        norm_num
        rw [show (-π : ℝ) / 2 = -(π / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
      | succ k' =>
        have hcast : ((((2 * (k' + 1) + 1 : ℕ) : ℤ) - 2 : ℤ) : ℝ) =
            ((2 * k' + 1 : ℕ) : ℝ) := by
          push_cast
          ring
        rw [hcast, sin_pi_mul_int_div_two_odd k', pow_succ]
        ring
    rw [hs1, hs2, hs3]
    have hpow : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hpow]
    push_cast
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hd1 : (2 : ℝ) * (k : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (2 : ℝ) * (k : ℝ) + 1 - 2 ≠ 0 := by
      intro h
      have h2k : (2 : ℝ) * (k : ℝ) = 1 := by linarith
      have : (2 * k : ℕ) = 1 := by exact_mod_cast h2k
      omega
    have hd3 : (2 : ℝ) * (k : ℝ) + 1 + 2 ≠ 0 := by positivity
    field_simp
    ring

/-- Unit `L²` norm squared of `rrc1Pulse`: `∫ t, rrc1Pulse t ^ 2 = 1`. -/
theorem integral_rrc1Pulse_sq : ∫ t : ℝ, rrc1Pulse t ^ 2 = 1 := by
  have h := integral_rrc1Pulse_quarter_shift 0
  simp only [Nat.cast_zero, zero_div, sub_zero, ↓reduceIte] at h
  simpa [sq] using h

/-- First quarter-symbol overlap integral (`n = 1`): `8 / (3 * π)`. -/
theorem integral_rrc1Pulse_quarter_one :
    ∫ t : ℝ, rrc1Pulse t * rrc1Pulse (t - 1 / 4) = 8 / (3 * π) := by
  have h := integral_rrc1Pulse_quarter_shift 1
  norm_num at h
  rw [h]
  ring

/-- Third quarter-symbol overlap integral (`n = 3`): `8 / (15 * π)`. -/
theorem integral_rrc1Pulse_quarter_three :
    ∫ t : ℝ, rrc1Pulse t * rrc1Pulse (t - 3 / 4) = 8 / (15 * π) := by
  have h := integral_rrc1Pulse_quarter_shift 3
  have hnot : ¬Even 3 := by decide
  rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at h
  norm_num at h
  rw [h]
  ring

/-- Fifth quarter-symbol overlap integral (`n = 5`): `-8 / (105 * π)`. -/
theorem integral_rrc1Pulse_quarter_five :
    ∫ t : ℝ, rrc1Pulse t * rrc1Pulse (t - 5 / 4) = -8 / (105 * π) := by
  have h := integral_rrc1Pulse_quarter_shift 5
  have hnot : ¬Even 5 := by decide
  rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at h
  norm_num at h
  rw [h]
  ring

private lemma integral_rrc1Pulse_half_int_shift_nonneg (k : ℕ) :
    ∫ t : ℝ, rrc1Pulse t * rrc1Pulse (t - (k : ℝ) / 2) =
      if k = 0 then 1 else if k = 1 then 1 / 2 else 0 := by
  have harg : (k : ℝ) / 2 = ((2 * k : ℕ) : ℝ) / 4 := by
    push_cast
    ring
  rw [harg, integral_rrc1Pulse_quarter_shift (2 * k)]
  rcases k with _ | _ | k'
  · simp
  · norm_num
  · have hne0 : 2 * (k' + 2) ≠ 0 := by omega
    have hne2 : 2 * (k' + 2) ≠ 2 := by omega
    have hev : Even (2 * (k' + 2)) := ⟨k' + 2, by ring⟩
    simp [hne0, hne2, hev]

/-- Half-integer shift overlap integral for `rrc1Pulse` across all `m : ℤ`. -/
theorem integral_rrc1Pulse_half_int_shift (m : ℤ) :
    ∫ t : ℝ, rrc1Pulse t * rrc1Pulse (t - (m : ℝ) / 2) =
      if m = 0 then 1 else if |m| = 1 then 1 / 2 else 0 := by
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    simp only [Int.cast_natCast]
    rw [integral_rrc1Pulse_half_int_shift_nonneg m]
    rcases m with _ | _ | m'
    · simp
    · norm_num
    · have habs : |((m' + 2 : ℕ) : ℤ)| = (m' + 2 : ℕ) := Int.abs_natCast (m' + 2)
      rw [habs]
      norm_cast
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
    subst hk
    simp only [Int.cast_neg, Int.cast_natCast]
    have hsub :
        (∫ t : ℝ, rrc1Pulse t * rrc1Pulse (t - -((k + 1 : ℕ) : ℝ) / 2)) =
          ∫ u : ℝ, rrc1Pulse u * rrc1Pulse (u - ((k + 1 : ℕ) : ℝ) / 2) := by
      have hshift :
          (∫ t : ℝ, rrc1Pulse t * rrc1Pulse (t - -((k + 1 : ℕ) : ℝ) / 2)) =
            ∫ u : ℝ,
              rrc1Pulse (u + -((k + 1 : ℕ) : ℝ) / 2) *
                rrc1Pulse ((u + -((k + 1 : ℕ) : ℝ) / 2) - -((k + 1 : ℕ) : ℝ) / 2) :=
        (integral_add_right_eq_self _ _).symm
      rw [hshift]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [mul_comm]
      congr 2 <;> ring
    rw [hsub, integral_rrc1Pulse_half_int_shift_nonneg (k + 1)]
    rcases k with _ | k'
    · norm_num
    · have hne0 : (-((k' + 1 + 1 : ℕ) : ℤ)) ≠ 0 := by omega
      have habs : |(-((k' + 1 + 1 : ℕ) : ℤ))| = (k' + 2 : ℕ) := by
        rw [abs_neg, Int.abs_natCast]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), habs]
      norm_cast

/-- Matched-filter symbol-spaced overlap integral for the unit-energy PSBM pulse
`unitEnergyPulse rrc1Pulse (2 * Ts)` when `0 < Ts`. -/
theorem integral_unitEnergyPulse_rrc1 (Ts : ℝ) (hTs : 0 < Ts) (m : ℤ) :
    ∫ t : ℝ,
      unitEnergyPulse rrc1Pulse (2 * Ts) t * unitEnergyPulse rrc1Pulse (2 * Ts) (t - m * Ts) =
      if m = 0 then 1 else if |m| = 1 then 1 / 2 else 0 := by
  have ha : 0 < 2 * Ts := by linarith
  have hrewrite :
      (fun t : ℝ ↦
        unitEnergyPulse rrc1Pulse (2 * Ts) t * unitEnergyPulse rrc1Pulse (2 * Ts) (t - m * Ts)) =
        fun t : ℝ ↦ (2 * Ts)⁻¹ *
          (rrc1Pulse ((2 * Ts)⁻¹ * t) * rrc1Pulse ((2 * Ts)⁻¹ * t - (m : ℝ) / 2)) := by
    ext t
    simp only [unitEnergyPulse]
    have hsq : Real.sqrt (2 * Ts) * Real.sqrt (2 * Ts) = 2 * Ts :=
      Real.mul_self_sqrt ha.le
    have harg1 : t / (2 * Ts) = (2 * Ts)⁻¹ * t := div_eq_inv_mul t (2 * Ts)
    have harg2 : (t - (m : ℝ) * Ts) / (2 * Ts) = (2 * Ts)⁻¹ * t - (m : ℝ) / 2 := by
      field_simp
    rw [harg1, harg2]
    calc
      rrc1Pulse ((2 * Ts)⁻¹ * t) / Real.sqrt (2 * Ts) *
          (rrc1Pulse ((2 * Ts)⁻¹ * t - (m : ℝ) / 2) / Real.sqrt (2 * Ts))
          = (Real.sqrt (2 * Ts) * Real.sqrt (2 * Ts))⁻¹ *
              (rrc1Pulse ((2 * Ts)⁻¹ * t) * rrc1Pulse ((2 * Ts)⁻¹ * t - (m : ℝ) / 2)) := by
                ring
      _ = (2 * Ts)⁻¹ *
            (rrc1Pulse ((2 * Ts)⁻¹ * t) * rrc1Pulse ((2 * Ts)⁻¹ * t - (m : ℝ) / 2)) := by
              rw [hsq]
  rw [hrewrite, integral_const_mul,
    Measure.integral_comp_mul_left
      (fun u : ℝ ↦ rrc1Pulse u * rrc1Pulse (u - (m : ℝ) / 2)) (2 * Ts)⁻¹]
  simp only [smul_eq_mul]
  rw [← mul_assoc, inv_inv, abs_of_pos ha, inv_mul_cancel₀ ha.ne', one_mul,
    integral_rrc1Pulse_half_int_shift m]

/-- Fourier transform of the unit-energy scaled PSBM pulse
`unitEnergyPulse rrc1Pulse (2 * Ts)` when `0 < Ts`. -/
theorem fourierIntegral_unitEnergyPulse_rrc1 (Ts : ℝ) (hTs : 0 < Ts) (f : ℝ) :
    𝓕 (fun t ↦ (unitEnergyPulse rrc1Pulse (2 * Ts) t : ℂ)) f =
      ((Real.sqrt (2 * Ts) * rrc1Freq (2 * Ts * f) : ℝ) : ℂ) := by
  have ha : 0 < 2 * Ts := by linarith
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hrewrite :
      (fun t : ℝ ↦
        Complex.exp (↑(-2 * π * t * f) * Complex.I) •
          (unitEnergyPulse rrc1Pulse (2 * Ts) t : ℂ)) =
        fun t : ℝ ↦ ((Real.sqrt (2 * Ts))⁻¹ : ℂ) •
          (Complex.exp (↑(-2 * π * ((2 * Ts)⁻¹ * t) * (2 * Ts * f)) * Complex.I) •
            (rrc1Pulse ((2 * Ts)⁻¹ * t) : ℂ)) := by
    ext t
    simp only [unitEnergyPulse, smul_eq_mul]
    have h1 : (-2 : ℝ) * π * t * f = -2 * π * ((2 * Ts)⁻¹ * t) * (2 * Ts * f) := by
      field_simp
    rw [h1, div_eq_inv_mul t (2 * Ts)]
    push_cast
    ring
  rw [hrewrite, integral_smul,
    Measure.integral_comp_mul_left
      (fun u : ℝ ↦
        Complex.exp (↑(-2 * π * u * (2 * Ts * f)) * Complex.I) • (rrc1Pulse u : ℂ))
      (2 * Ts)⁻¹]
  have hf_eq :
      (∫ u : ℝ, Complex.exp (↑(-2 * π * u * (2 * Ts * f)) * Complex.I) • (rrc1Pulse u : ℂ)) =
        (rrc1Freq (2 * Ts * f) : ℂ) := by
    simpa [Real.fourier_real_eq_integral_exp_smul] using fourierIntegral_rrc1Pulse (2 * Ts * f)
  rw [hf_eq, inv_inv, abs_of_pos ha, Complex.real_smul, smul_eq_mul]
  have hsq : Real.sqrt (2 * Ts) * Real.sqrt (2 * Ts) = 2 * Ts := Real.mul_self_sqrt ha.le
  have hsne : Real.sqrt (2 * Ts) ≠ 0 := Real.sqrt_ne_zero'.mpr ha
  have hscale : (Real.sqrt (2 * Ts))⁻¹ * (2 * Ts) = Real.sqrt (2 * Ts) := by
    rw [inv_mul_eq_div, div_eq_iff hsne, hsq]
  rw [← mul_assoc]
  norm_cast
  rw [hscale]

/-- Power spectral density formula for PSBM signaling (Eq. (5) instantiated via Section 4,
Eqs. (24)–(25)): substituting the Fourier transform of `unitEnergyPulse rrc1Pulse (2 * Ts)` from
`fourierIntegral_unitEnergyPulse_rrc1` simplifies
`(1 / Ts) * ‖P(f)‖ ^ 2 * ∑ k, R(k) e^{i 2π f k Ts}` to
`2 * rrc1Freq (2 * Ts * f) ^ 2 * ∑ k, R(k) e^{i 2π f k Ts}`. -/
theorem psd_psbm_formula {Ts f : ℝ} (hTs : 0 < Ts) (I : Finset ℤ) (R : ℤ → ℂ) :
    ((1 / Ts : ℝ) : ℂ) *
      ((‖𝓕 (fun t ↦ (unitEnergyPulse rrc1Pulse (2 * Ts) t : ℂ)) f‖ ^ 2 : ℝ) : ℂ) *
      (∑ k ∈ I, R k * Complex.exp (↑(2 * π * f * (k : ℝ) * Ts) * Complex.I)) =
    2 * ((rrc1Freq (2 * Ts * f) ^ 2 : ℝ) : ℂ) *
      (∑ k ∈ I, R k * Complex.exp (↑(2 * π * f * (k : ℝ) * Ts) * Complex.I)) := by
  have hnorm :
      ‖𝓕 (fun t ↦ (unitEnergyPulse rrc1Pulse (2 * Ts) t : ℂ)) f‖ ^ 2 =
        2 * Ts * rrc1Freq (2 * Ts * f) ^ 2 := by
    rw [fourierIntegral_unitEnergyPulse_rrc1 Ts hTs f, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  have hfactor :
      ((1 / Ts : ℝ) : ℂ) *
          ((‖𝓕 (fun t ↦ (unitEnergyPulse rrc1Pulse (2 * Ts) t : ℂ)) f‖ ^ 2 : ℝ) : ℂ) =
        2 * ((rrc1Freq (2 * Ts * f) ^ 2 : ℝ) : ℂ) := by
    rw [hnorm]
    push_cast
    have hTs0 : (Ts : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTs.ne'
    field_simp
  rw [hfactor]

private lemma integrable_unitEnergyPulse_rrc1_pair (Ts : ℝ) (hTs : 0 < Ts) (k n : ℤ) :
    Integrable (fun t : ℝ ↦
      unitEnergyPulse rrc1Pulse (2 * Ts) (t - k * Ts) *
        unitEnergyPulse rrc1Pulse (2 * Ts) (t - n * Ts)) := by
  have ha : 0 < 2 * Ts := by linarith
  have hrewrite :
      (fun t : ℝ ↦
        unitEnergyPulse rrc1Pulse (2 * Ts) (t - k * Ts) *
          unitEnergyPulse rrc1Pulse (2 * Ts) (t - n * Ts)) =
        fun t : ℝ ↦ (2 * Ts)⁻¹ *
          (rrc1Pulse ((2 * Ts)⁻¹ * t - (k : ℝ) / 2) *
            rrc1Pulse (((2 * Ts)⁻¹ * t - (k : ℝ) / 2) - ((n - k : ℤ) : ℝ) / 2)) := by
    ext t
    simp only [unitEnergyPulse]
    have hsq : Real.sqrt (2 * Ts) * Real.sqrt (2 * Ts) = 2 * Ts := Real.mul_self_sqrt ha.le
    have h1 : (t - (k : ℝ) * Ts) / (2 * Ts) = (2 * Ts)⁻¹ * t - (k : ℝ) / 2 := by
      field_simp
    have h2 : (t - (n : ℝ) * Ts) / (2 * Ts) =
        ((2 * Ts)⁻¹ * t - (k : ℝ) / 2) - ((n - k : ℤ) : ℝ) / 2 := by
      push_cast
      field_simp
      ring
    rw [h1, h2]
    let u : ℝ := (2 * Ts)⁻¹ * t - (k : ℝ) / 2
    let v : ℝ := u - ((n - k : ℤ) : ℝ) / 2
    change rrc1Pulse u / Real.sqrt (2 * Ts) * (rrc1Pulse v / Real.sqrt (2 * Ts)) =
      (2 * Ts)⁻¹ * (rrc1Pulse u * rrc1Pulse v)
    rw [div_mul_div_comm, hsq, div_eq_inv_mul]
  rw [hrewrite]
  have h1 := (integrable_rrc1Pulse_mul_shift (((n - k : ℤ) : ℝ) / 2)).comp_sub_right ((k : ℝ) / 2)
  have h2 := h1.comp_mul_left' (inv_ne_zero ha.ne')
  exact h2.const_mul (2 * Ts)⁻¹

/-- Matched-filter output identity for finite-window PSBM signaling: for `s` supported on
`Finset.Icc a b` and `0 < Ts`, the matched-filter output at sample index `n` equals
`(1 / 2) * s (n - 1) + s n + (1 / 2) * s (n + 1)`. -/
theorem psbm_matched_filter_sum (a b : ℤ) (s : ℤ → ℂ)
    (hs : ∀ k, k ∉ Finset.Icc a b → s k = 0)
    (Ts : ℝ) (hTs : 0 < Ts) (n : ℤ) :
    ∫ t : ℝ,
      psbmFinSignal a b s Ts t * (unitEnergyPulse rrc1Pulse (2 * Ts) (t - n * Ts) : ℂ) =
      (1 / 2 : ℂ) * s (n - 1) + s n + (1 / 2 : ℂ) * s (n + 1) := by
  have hintegrand :
      (fun t : ℝ ↦
        psbmFinSignal a b s Ts t * (unitEnergyPulse rrc1Pulse (2 * Ts) (t - n * Ts) : ℂ)) =
        fun t : ℝ ↦ ∑ k ∈ Finset.Icc a b,
          s k * ((unitEnergyPulse rrc1Pulse (2 * Ts) (t - k * Ts) *
            unitEnergyPulse rrc1Pulse (2 * Ts) (t - n * Ts) : ℝ) : ℂ) := by
    ext t
    rw [psbmFinSignal_def, finLinearModSignal_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  rw [hintegrand, MeasureTheory.integral_finsetSum]
  · have hterm :
        ∀ k : ℤ,
          (∫ t : ℝ,
            ((unitEnergyPulse rrc1Pulse (2 * Ts) (t - k * Ts) *
              unitEnergyPulse rrc1Pulse (2 * Ts) (t - n * Ts) : ℝ) : ℂ)) =
            if k = n then (1 : ℂ) else if k = n - 1 ∨ k = n + 1 then (1 / 2 : ℂ) else 0 := by
      intro k
      rw [integral_complex_ofReal]
      have hshift :
          (∫ t : ℝ,
            unitEnergyPulse rrc1Pulse (2 * Ts) (t - k * Ts) *
              unitEnergyPulse rrc1Pulse (2 * Ts) (t - n * Ts)) =
            ∫ u : ℝ,
              unitEnergyPulse rrc1Pulse (2 * Ts) u *
                unitEnergyPulse rrc1Pulse (2 * Ts) (u - ((n - k : ℤ) : ℝ) * Ts) := by
        have hadd := (integral_add_right_eq_self (μ := volume)
          (fun t : ℝ ↦
            unitEnergyPulse rrc1Pulse (2 * Ts) (t - k * Ts) *
              unitEnergyPulse rrc1Pulse (2 * Ts) (t - n * Ts))
          ((k : ℝ) * Ts)).symm
        rw [hadd]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        have h1 : u + (k : ℝ) * Ts - (k : ℝ) * Ts = u := by ring
        have h2 : u + (k : ℝ) * Ts - (n : ℝ) * Ts = u - ((n - k : ℤ) : ℝ) * Ts := by
          push_cast
          ring
        rw [h1, h2]
      rw [hshift, integral_unitEnergyPulse_rrc1 Ts hTs (n - k)]
      by_cases hkn : k = n
      · subst hkn
        simp
      · have hnk0 : n - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hkn)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnk0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hkn)]
        by_cases hadj : k = n - 1 ∨ k = n + 1
        · have habs : |n - k| = 1 := by
            rcases hadj with rfl | rfl
            · norm_num
            · rw [show n - (n + 1) = (-1 : ℤ) by omega]
              norm_num
          simp [hadj, habs]
        · have habs : |n - k| ≠ 1 := by
            rw [ne_eq, abs_eq (by norm_num)]
            push Not
            omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hadj),
            ite_eq_right_iff.mpr (fun h ↦ absurd h habs), Complex.ofReal_zero]
    have hpull :
        ∀ k : ℤ,
          (∫ t : ℝ, s k *
            ((unitEnergyPulse rrc1Pulse (2 * Ts) (t - k * Ts) *
              unitEnergyPulse rrc1Pulse (2 * Ts) (t - n * Ts) : ℝ) : ℂ)) =
            s k *
              (if k = n then (1 : ℂ) else if k = n - 1 ∨ k = n + 1 then (1 / 2 : ℂ) else 0) :=
      fun k ↦ by rw [integral_const_mul, hterm k]
    simp_rw [hpull]
    let T : Finset ℤ := {n - 1, n, n + 1}
    have hsub1 : Finset.Icc a b ⊆ Finset.Icc a b ∪ T := Finset.subset_union_left
    have hsub2 : T ⊆ Finset.Icc a b ∪ T := Finset.subset_union_right
    have hsum1 :
        (∑ k ∈ Finset.Icc a b,
          s k * (if k = n then (1 : ℂ) else if k = n - 1 ∨ k = n + 1 then (1 / 2 : ℂ) else 0)) =
          ∑ k ∈ Finset.Icc a b ∪ T,
            s k *
              (if k = n then (1 : ℂ) else if k = n - 1 ∨ k = n + 1 then (1 / 2 : ℂ) else 0) := by
      refine Finset.sum_subset hsub1 fun k _ hk_not ↦ ?_
      rw [hs k hk_not, zero_mul]
    have hsum2 :
        (∑ k ∈ Finset.Icc a b ∪ T,
          s k *
            (if k = n then (1 : ℂ) else if k = n - 1 ∨ k = n + 1 then (1 / 2 : ℂ) else 0)) =
          ∑ k ∈ T,
            s k *
              (if k = n then (1 : ℂ) else if k = n - 1 ∨ k = n + 1 then (1 / 2 : ℂ) else 0) := by
      symm
      refine Finset.sum_subset hsub2 fun k _ hk_not ↦ ?_
      have hk1 : k ≠ n := fun h ↦ hk_not (by simp [T, h])
      have hk2 : ¬(k = n - 1 ∨ k = n + 1) := by
        rintro (rfl | rfl) <;> exact hk_not (by simp [T])
      simp [hk1, hk2]
    rw [hsum1, hsum2]
    have hmem1 : n - 1 ∉ ({n, n + 1} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hmem2 : n ∉ ({n + 1} : Finset ℤ) := by
      simp only [Finset.mem_singleton]
      omega
    rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton]
    have hn1 : n - 1 ≠ n := by omega
    have hn2 : n + 1 ≠ n := by omega
    simp only [hn1, hn2, ↓reduceIte, true_or, or_true, mul_one]
    ring
  · intro k _
    exact ((integrable_unitEnergyPulse_rrc1_pair Ts hTs k n).ofReal).const_mul (s k)

/-- Counterexample witness at `n = 5` showing that the unsigned rational formula
`8 / (π * (n - 2) * n * (n + 2))` differs from the true quarter-symbol overlap integral
`-8 / (105 * π)`. -/
theorem integral_rrc1Pulse_quarter_five_ne_unsigned :
    ∫ t : ℝ, rrc1Pulse t * rrc1Pulse (t - 5 / 4) ≠
      8 / (π * ((5 : ℝ) - 2) * 5 * (5 + 2)) := by
  rw [integral_rrc1Pulse_quarter_five]
  have hpi : 0 < π := Real.pi_pos
  rw [ne_eq, div_eq_div_iff (by positivity) (by positivity)]
  linarith

end FourierAndQuarterShift

end Papers.arxiv_2301_01492

end
