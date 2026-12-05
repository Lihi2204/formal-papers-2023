module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying
   Li, Guanghui Song, Chongwen Huang, "Asynchronous Grant-Free Random Access: Receiver Design
   with Partially Uni-Directional Message Passing and Interference Suppression Analysis",
   arXiv:2305.09954 (v1), https://arxiv.org/abs/2305.09954. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09954/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Group.Integral

/-!
# Pulse-Shaping Waveforms, Auto-Correlation, and MUI Suppression (`arXiv:2305.09954`)

Formalization of pulse-shaping waveform theory, auto-correlation properties, Cauchy–Schwarz
multi-user interference (MUI) suppression bounds, and the rectangular waveform benchmark (including
Fig. 2(a)–(c) and the uniform-delay average MUI factor `2 / 3`) from Sections II-A, II-B, and III-E
of Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying Li, Guanghui Song, and Chongwen Huang,
*"Asynchronous Grant-Free Random Access: Receiver Design with Partially Uni-Directional Message
Passing and Interference Suppression Analysis"*, `arXiv:2305.09954v1`
(`WCL.tex`, CC0 1.0).

## Main declarations

- `Papers.arxiv_2305_09954.PulseWaveform`: measurable unit-energy pulse-shaping waveform
  `s : ℝ → ℝ` supported on `[0, T_s]` for `0 < T_s`, with `@[simp, grind =]` boundary-vanishing
  lemmas (`s_eq_zero_of_lt`, `s_eq_zero_of_gt`, `s_eq_zero_of_notMem`) and `@[simp]` full-line
  energy (`integral_sq_univ`).
- `Papers.arxiv_2305_09954.PulseWaveform.autocorr`: auto-correlation
  `ρ_τ = ∫_{0}^{T_s} s(t) s(t - τ) dt` with symmetry (`autocorr_neg`), unit value at zero
  (`autocorr_zero`), vanishing for `T_s ≤ |τ|` (`autocorr_eq_zero_of_abs_ge`, `autocorr_period`),
  and nonnegativity (`autocorr_nonneg`).
- `Papers.arxiv_2305_09954.PulseWaveform.abs_autocorr_add_abs_autocorr_sub_le_one`,
  `Papers.arxiv_2305_09954.PulseWaveform.autocorr_sq_add_autocorr_sub_sq_le_one`, and
  `Papers.arxiv_2305_09954.PulseWaveform.autocorr_sq_add_autocorr_sub_sq_lt_one`: Cauchy–Schwarz
  MUI suppression bounds `|ρ_δ| + |ρ_{T_s - δ}| ≤ 1` and `ρ_δ^2 + ρ_{T_s - δ}^2 ≤ 1`, with strict
  inequality `ρ_δ^2 + ρ_{T_s - δ}^2 < 1` for every `0 < δ < T_s`.
- `Papers.arxiv_2305_09954.rectWaveform`, `Papers.arxiv_2305_09954.rectWaveform_autocorr_eq`,
  `Papers.arxiv_2305_09954.rectWaveform_muiFactor_eq`,
  `Papers.arxiv_2305_09954.rectWaveform_muiFactor_min`, and
  `Papers.arxiv_2305_09954.rectWaveform_uniform_avg_muiFactor`: rectangular pulse-shaping waveform
  benchmark on `[0, T_s]`, triangular auto-correlation `max 0 (1 - |τ| / T_s)`, quadratic MUI
  factor `1 - 2 (τ / T_s) (1 - τ / T_s)` with minimum `1 / 2` at `τ = T_s / 2`, and average MUI
  factor `2 / 3` under i.i.d. uniform delays on `[0, T_s]`.

## Source correspondence

- `WCL.tex` (`arXiv:2305.09954v1`):
  - Fig. 2 (`\label{waveform}`, lines 111–116) & Section II-A (line 122): `PulseWaveform`,
    `rectWaveform`.
  - Section II-B (`\label{rcvsd}`, lines 156, 171): `PulseWaveform.autocorr`,
    `PulseWaveform.autocorr_neg`, `PulseWaveform.autocorr_zero`, `PulseWaveform.autocorr_period`.
  - Section III-E (`\label{SINRana}`, `\eqref{impracticalproof}`, `\eqref{proof}`, lines 511–528):
    `PulseWaveform.abs_autocorr_add_abs_autocorr_sub_le_one`,
    `PulseWaveform.autocorr_sq_add_autocorr_sub_sq_le_one`,
    `PulseWaveform.autocorr_sq_add_autocorr_sub_sq_lt_one`,
    `rectWaveform_autocorr_of_nonneg_of_le`, `rectWaveform_autocorr_eq`,
    `rectWaveform_muiFactor_eq`, `rectWaveform_muiFactor_min`,
    `rectWaveform_uniform_avg_muiFactor`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2305_09954

/-! ### Pulse-shaping waveforms -/

/-- A unit-energy pulse-shaping waveform `s : ℝ → ℝ` supported on `[0, T_s]` for `0 < T_s`. -/
@[ext]
structure PulseWaveform (T_s : ℝ) where
  /-- The real-valued baseband pulse-shaping waveform `s(t)`. -/
  s : ℝ → ℝ
  /-- Positivity of the symbol period `T_s`. -/
  period_pos : 0 < T_s
  /-- Lebesgue measurability of the waveform `s`. -/
  measurable : Measurable s
  /-- Vanishing of `s(t)` outside the symbol interval `[0, T_s]`. -/
  support_subset : ∀ t, t ∉ Set.Icc 0 T_s → s t = 0
  /-- Unit energy `∫_{0}^{T_s} s(t)^2 dt = 1` over the symbol interval. -/
  unit_energy : ∫ t in Set.Icc 0 T_s, (s t) ^ 2 = 1

namespace PulseWaveform

/-- Vanishing of `w.s t` outside `[0, T_s]`. -/
@[simp, grind =]
theorem s_eq_zero_of_notMem {T_s : ℝ} (w : PulseWaveform T_s) {t : ℝ}
    (ht : t ∉ Set.Icc 0 T_s) : w.s t = 0 :=
  w.support_subset t ht

/-- Vanishing of `w.s t` for `t < 0`. -/
theorem s_eq_zero_of_lt {T_s : ℝ} (w : PulseWaveform T_s) {t : ℝ} (ht : t < 0) :
    w.s t = 0 :=
  w.support_subset t (fun h ↦ not_le.mpr ht h.1)

/-- Vanishing of `w.s t` for `T_s < t`. -/
theorem s_eq_zero_of_gt {T_s : ℝ} (w : PulseWaveform T_s) {t : ℝ} (ht : T_s < t) :
    w.s t = 0 :=
  w.support_subset t (fun h ↦ not_le.mpr ht h.2)

/-- Full-line energy `∫ t, w.s t ^ 2 = 1` of a pulse-shaping waveform. -/
@[simp]
theorem integral_sq_univ {T_s : ℝ} (w : PulseWaveform T_s) :
    ∫ t, (w.s t) ^ 2 = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht ↦ by rw [w.s_eq_zero_of_notMem ht, zero_pow two_ne_zero]), w.unit_energy]

private lemma integrableOn_sq_Icc {T_s : ℝ} (w : PulseWaveform T_s) :
    IntegrableOn (fun t ↦ (w.s t) ^ 2) (Set.Icc 0 T_s) := by
  by_contra h
  have hz := integral_undef h
  rw [w.unit_energy] at hz
  exact one_ne_zero hz

private lemma integrable_sq {T_s : ℝ} (w : PulseWaveform T_s) :
    Integrable (fun t ↦ (w.s t) ^ 2) := by
  refine (integrableOn_iff_integrable_of_support_subset fun t ht ↦ ?_).mp w.integrableOn_sq_Icc
  simp only [Function.mem_support, ne_eq, sq_eq_zero_iff] at ht
  by_contra hmem
  exact ht (w.s_eq_zero_of_notMem hmem)

private lemma integrable_sq_sub {T_s : ℝ} (w : PulseWaveform T_s) (τ : ℝ) :
    Integrable (fun t ↦ (w.s (t - τ)) ^ 2) :=
  (measurePreserving_sub_right volume τ).integrable_comp_emb
    (MeasurableEquiv.subRight τ).measurableEmbedding |>.mpr w.integrable_sq

private lemma integral_sq_sub {T_s : ℝ} (w : PulseWaveform T_s) (τ : ℝ) :
    ∫ t, (w.s (t - τ)) ^ 2 = 1 := by
  rw [integral_sub_right_eq_self (fun t ↦ (w.s t) ^ 2) τ, w.integral_sq_univ]

private lemma integrable_mul_sub {T_s : ℝ} (w : PulseWaveform T_s) (τ : ℝ) :
    Integrable (fun t ↦ w.s t * w.s (t - τ)) := by
  have hdom : Integrable (fun t ↦ ((w.s t) ^ 2 + (w.s (t - τ)) ^ 2) / 2) :=
    (w.integrable_sq.add (w.integrable_sq_sub τ)).div_const 2
  refine Integrable.mono' hdom
    (w.measurable.mul (w.measurable.comp (measurable_id.sub_const τ))).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;>
    nlinarith [sq_nonneg (w.s t - w.s (t - τ)), sq_nonneg (w.s t + w.s (t - τ))]

private lemma integral_sq_Icc_nonneg {T_s : ℝ} (w : PulseWaveform T_s) (c d : ℝ) :
    0 ≤ ∫ t in Set.Icc c d, (w.s t) ^ 2 :=
  setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _

/-! ### Auto-correlation function -/

/-- The auto-correlation `ρ_τ = ∫_{0}^{T_s} s(t) s(t - τ) dt` of a pulse-shaping waveform `w` at
delay `τ`. -/
noncomputable def autocorr {T_s : ℝ} (w : PulseWaveform T_s) (τ : ℝ) : ℝ :=
  ∫ t in Set.Icc 0 T_s, w.s t * w.s (t - τ)

/-- Unfolding lemma for `PulseWaveform.autocorr`. -/
theorem autocorr_def {T_s : ℝ} (w : PulseWaveform T_s) (τ : ℝ) :
    w.autocorr τ = ∫ t in Set.Icc 0 T_s, w.s t * w.s (t - τ) :=
  rfl

/-- Expresses `w.autocorr τ` as an integral over all of `ℝ` using compact support in `[0, T_s]`. -/
theorem autocorr_eq_integral_univ {T_s : ℝ} (w : PulseWaveform T_s) (τ : ℝ) :
    w.autocorr τ = ∫ t, w.s t * w.s (t - τ) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht ↦ by simp [w.s_eq_zero_of_notMem ht])

/-- Auto-correlation at zero delay equals unit symbol energy `1`. -/
@[simp, grind =]
theorem autocorr_zero {T_s : ℝ} (w : PulseWaveform T_s) :
    w.autocorr 0 = 1 := by
  rw [autocorr_def]
  simp only [sub_zero, ← sq, w.unit_energy]

/-- Even symmetry `ρ_{-τ} = ρ_τ` of the pulse-shaping auto-correlation function. -/
theorem autocorr_neg {T_s : ℝ} (w : PulseWaveform T_s) (τ : ℝ) :
    w.autocorr (-τ) = w.autocorr τ := by
  rw [w.autocorr_eq_integral_univ, w.autocorr_eq_integral_univ,
    ← integral_add_right_eq_self (fun t ↦ w.s t * w.s (t - -τ)) (-τ)]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  have h1 : t + -τ - -τ = t := by ring
  have h2 : t + -τ = t - τ := by ring
  rw [h1, h2, mul_comm]

private lemma autocorr_eq_zero_of_le {T_s : ℝ} (w : PulseWaveform T_s) {τ : ℝ}
    (hτ : T_s ≤ τ) : w.autocorr τ = 0 := by
  rw [autocorr_def, integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  have hlt : t - τ < 0 := sub_lt_zero.mpr (ht.2.trans_le hτ)
  rw [w.s_eq_zero_of_lt hlt, mul_zero]

/-- Vanishing of `w.autocorr τ` whenever `|τ| ≥ T_s`. -/
theorem autocorr_eq_zero_of_abs_ge {T_s : ℝ} (w : PulseWaveform T_s) {τ : ℝ}
    (hτ : T_s ≤ |τ|) : w.autocorr τ = 0 := by
  rcases le_total 0 τ with h0 | h0
  · exact w.autocorr_eq_zero_of_le (abs_of_nonneg h0 ▸ hτ)
  · rw [← w.autocorr_neg τ]
    exact w.autocorr_eq_zero_of_le (abs_of_nonpos h0 ▸ hτ)

/-- Auto-correlation at full symbol period `T_s` vanishes (`ρ_{T_s} = 0`). -/
@[simp, grind =]
theorem autocorr_period {T_s : ℝ} (w : PulseWaveform T_s) :
    w.autocorr T_s = 0 :=
  w.autocorr_eq_zero_of_abs_ge (le_abs_self T_s)

/-- Nonnegativity of `w.autocorr τ` when the waveform `w.s` is everywhere nonnegative. -/
theorem autocorr_nonneg {T_s : ℝ} (w : PulseWaveform T_s) (hs : ∀ t, 0 ≤ w.s t) (τ : ℝ) :
    0 ≤ w.autocorr τ :=
  integral_nonneg fun t ↦ mul_nonneg (hs t) (hs (t - τ))

/-! ### Cauchy–Schwarz MUI suppression bounds -/

private lemma setIntegral_mul_sub_sq_le {T_s : ℝ} (w : PulseWaveform T_s)
    {A : Set ℝ} (hA : MeasurableSet A) (τ : ℝ) :
    (∫ t in A, w.s t * w.s (t - τ)) ^ 2 ≤
      (∫ t in A, (w.s t) ^ 2) * (∫ t in A, (w.s (t - τ)) ^ 2) := by
  set I := ∫ t in A, w.s t * w.s (t - τ)
  set u := ∫ t in A, (w.s t) ^ 2
  set v := ∫ t in A, (w.s (t - τ)) ^ 2
  have hu : 0 ≤ u := setIntegral_nonneg hA fun _ _ ↦ sq_nonneg _
  have hv : 0 ≤ v := setIntegral_nonneg hA fun _ _ ↦ sq_nonneg _
  have hquad : ∀ c : ℝ, 0 ≤ u - 2 * c * I + c ^ 2 * v := by
    intro c
    have h1 : IntegrableOn (fun t ↦ (w.s t) ^ 2 - 2 * c * (w.s t * w.s (t - τ))) A :=
      w.integrable_sq.integrableOn.sub ((w.integrable_mul_sub τ).integrableOn.const_mul (2 * c))
    have h2 : IntegrableOn (fun t ↦ c ^ 2 * (w.s (t - τ)) ^ 2) A :=
      (w.integrable_sq_sub τ).integrableOn.const_mul (c ^ 2)
    have hnonneg : 0 ≤ ∫ t in A, ((w.s t) ^ 2 - 2 * c * (w.s t * w.s (t - τ)) +
        c ^ 2 * (w.s (t - τ)) ^ 2) :=
      setIntegral_nonneg hA fun t _ ↦ by
        have hsq : (w.s t - c * w.s (t - τ)) ^ 2 =
            (w.s t) ^ 2 - 2 * c * (w.s t * w.s (t - τ)) + c ^ 2 * (w.s (t - τ)) ^ 2 := by ring
        rw [← hsq]
        exact sq_nonneg _
    rw [integral_add h1 h2, integral_sub w.integrable_sq.integrableOn
      ((w.integrable_mul_sub τ).integrableOn.const_mul (2 * c)),
      integral_const_mul, integral_const_mul] at hnonneg
    exact hnonneg
  rcases eq_or_lt_of_le hv with hv0 | hvpos
  · have hI0 : I = 0 := by
      by_contra hne
      have hbad := hquad ((u + 1) / (2 * I))
      have hcalc : u - 2 * ((u + 1) / (2 * I)) * I + ((u + 1) / (2 * I)) ^ 2 * v = -1 := by
        rw [← hv0]
        field_simp
        ring
      linarith
    rw [hI0, sq, zero_mul]
    exact mul_nonneg hu hv
  · have hgood := hquad (I / v)
    have hcalc : (u - 2 * (I / v) * I + (I / v) ^ 2 * v) * v = u * v - I ^ 2 := by
      field_simp
      ring
    nlinarith

private lemma abs_autocorr_le_one {T_s : ℝ} (w : PulseWaveform T_s) (τ : ℝ) :
    |w.autocorr τ| ≤ 1 := by
  have hsq : w.autocorr τ ^ 2 ≤ 1 := by
    rw [w.autocorr_eq_integral_univ]
    have hcs := w.setIntegral_mul_sub_sq_le MeasurableSet.univ τ
    simp_rw [setIntegral_univ] at hcs
    rw [w.integral_sq_univ, w.integral_sq_sub τ, mul_one] at hcs
    exact hcs
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by linarith) zero_le_one)

private lemma autocorr_eq_setIntegral_Icc {T_s : ℝ} (w : PulseWaveform T_s)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T_s) :
    w.autocorr τ = ∫ t in Set.Icc τ T_s, w.s t * w.s (t - τ) := by
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((w.integrable_mul_sub τ).intervalIntegrable (a := 0) (b := τ))
    ((w.integrable_mul_sub τ).intervalIntegrable (a := τ) (b := T_s))
  rw [autocorr_def, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le w.period_pos.le,
    ← hadj]
  have hzero : ∫ t in (0 : ℝ)..τ, w.s t * w.s (t - τ) = 0 := by
    rw [intervalIntegral.integral_of_le hτ0, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    simp [w.s_eq_zero_of_lt (sub_lt_zero.mpr ht.2)]
  rw [hzero, zero_add, intervalIntegral.integral_of_le hτT, ← integral_Icc_eq_integral_Ioc]

private lemma integral_sq_Icc_add {T_s : ℝ} (w : PulseWaveform T_s)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T_s) :
    (∫ t in Set.Icc 0 τ, (w.s t) ^ 2) + (∫ t in Set.Icc τ T_s, (w.s t) ^ 2) = 1 := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hτ0, ← intervalIntegral.integral_of_le hτT,
    intervalIntegral.integral_add_adjacent_intervals
      w.integrable_sq.intervalIntegrable w.integrable_sq.intervalIntegrable,
    intervalIntegral.integral_of_le w.period_pos.le, ← integral_Icc_eq_integral_Ioc,
    w.unit_energy]

private lemma integral_sq_sub_Icc {T_s : ℝ} (w : PulseWaveform T_s)
    {τ : ℝ} (hτT : τ ≤ T_s) :
    ∫ t in Set.Icc τ T_s, (w.s (t - τ)) ^ 2 = ∫ u in Set.Icc 0 (T_s - τ), (w.s u) ^ 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτT,
    intervalIntegral.integral_comp_sub_right (fun u ↦ (w.s u) ^ 2) τ, sub_self,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hτT), ← integral_Icc_eq_integral_Ioc]

private lemma autocorr_sq_le_mul_energy {T_s : ℝ} (w : PulseWaveform T_s)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδT : δ ≤ T_s) :
    let a := ∫ u in Set.Icc 0 (T_s - δ), (w.s u) ^ 2
    let b := ∫ t in Set.Icc δ T_s, (w.s t) ^ 2
    0 ≤ b ∧ 0 ≤ a ∧ 0 ≤ 1 - b ∧ 0 ≤ 1 - a ∧
      w.autocorr δ ^ 2 ≤ b * a ∧ w.autocorr (T_s - δ) ^ 2 ≤ (1 - a) * (1 - b) := by
  intro a b
  have hsub0 : 0 ≤ T_s - δ := sub_nonneg.mpr hδT
  have hsubT : T_s - δ ≤ T_s := sub_le_self T_s hδ0
  have h1a : a + ∫ t in Set.Icc (T_s - δ) T_s, (w.s t) ^ 2 = 1 :=
    w.integral_sq_Icc_add hsub0 hsubT
  have h1b : (∫ t in Set.Icc 0 δ, (w.s t) ^ 2) + b = 1 :=
    w.integral_sq_Icc_add hδ0 hδT
  refine ⟨w.integral_sq_Icc_nonneg δ T_s, w.integral_sq_Icc_nonneg 0 (T_s - δ), ?_, ?_, ?_, ?_⟩
  · linarith [w.integral_sq_Icc_nonneg 0 δ]
  · linarith [w.integral_sq_Icc_nonneg (T_s - δ) T_s]
  · rw [w.autocorr_eq_setIntegral_Icc hδ0 hδT]
    have hle := w.setIntegral_mul_sub_sq_le (A := Set.Icc δ T_s) measurableSet_Icc δ
    rwa [w.integral_sq_sub_Icc hδT] at hle
  · rw [w.autocorr_eq_setIntegral_Icc hsub0 hsubT]
    have hle := w.setIntegral_mul_sub_sq_le (A := Set.Icc (T_s - δ) T_s)
      measurableSet_Icc (T_s - δ)
    rw [w.integral_sq_sub_Icc hsubT, sub_sub_cancel] at hle
    have hfa : ∫ t in Set.Icc (T_s - δ) T_s, (w.s t) ^ 2 = 1 - a := by linarith
    have hfb : ∫ u in Set.Icc 0 δ, (w.s u) ^ 2 = 1 - b := by linarith
    rwa [hfa, hfb] at hle

private lemma autocorr_sq_lt_one_of_pos {T_s : ℝ} (w : PulseWaveform T_s)
    {τ : ℝ} (hτ : 0 < τ) : w.autocorr τ ^ 2 < 1 := by
  have hle : w.autocorr τ ^ 2 ≤ 1 := by
    nlinarith [w.abs_autocorr_le_one τ, sq_abs (w.autocorr τ), abs_nonneg (w.autocorr τ)]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨ε, hε2, hεI⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ε * w.autocorr τ = 1 := by
    rcases sq_eq_one_iff.mp heq with h1 | h1
    · exact ⟨1, by norm_num, by rw [h1, mul_one]⟩
    · exact ⟨-1, by norm_num, by rw [h1]; norm_num⟩
  have hexp : (fun t ↦ (w.s t - ε * w.s (t - τ)) ^ 2) =
      fun t ↦ (w.s t) ^ 2 - 2 * ε * (w.s t * w.s (t - τ)) + ε ^ 2 * (w.s (t - τ)) ^ 2 := by
    ext t; ring
  have hint_sq : Integrable (fun t ↦ (w.s t - ε * w.s (t - τ)) ^ 2) := by
    rw [hexp]
    exact (w.integrable_sq.sub ((w.integrable_mul_sub τ).const_mul (2 * ε))).add
      ((w.integrable_sq_sub τ).const_mul (ε ^ 2))
  have hint0 : ∫ t, (w.s t - ε * w.s (t - τ)) ^ 2 = 0 := by
    have hsub : Integrable (fun t ↦ (w.s t) ^ 2 - 2 * ε * (w.s t * w.s (t - τ))) :=
      w.integrable_sq.sub ((w.integrable_mul_sub τ).const_mul (2 * ε))
    have hterm : Integrable (fun t ↦ ε ^ 2 * (w.s (t - τ)) ^ 2) :=
      (w.integrable_sq_sub τ).const_mul (ε ^ 2)
    rw [hexp, integral_add hsub hterm,
      integral_sub w.integrable_sq ((w.integrable_mul_sub τ).const_mul (2 * ε)),
      integral_const_mul, integral_const_mul, w.integral_sq_univ, w.integral_sq_sub τ,
      ← w.autocorr_eq_integral_univ τ]
    linarith
  have hae : ∀ᵐ t ∂volume, w.s t = ε * w.s (t - τ) := by
    have h0 := (integral_eq_zero_iff_of_nonneg (fun t ↦ sq_nonneg _) hint_sq).mp hint0
    exact h0.mono fun t ht ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
  have hshift : ∀ n : ℕ, ∀ᵐ t ∂volume, w.s t = ε ^ n * w.s (t - n * τ) := by
    intro n
    induction n with
    | zero => exact ae_of_all _ fun t ↦ by simp
    | succ n ih =>
      have ih' := (measurePreserving_sub_right volume τ).quasiMeasurePreserving.ae ih
      filter_upwards [hae, ih'] with t ht1 ht2
      rw [ht1, ht2, ← mul_assoc, ← pow_succ']
      congr 2
      push_cast
      ring
  obtain ⟨n, hn⟩ := exists_nat_gt (T_s / τ)
  have hnT : T_s < n * τ := (div_lt_iff₀ hτ).mp hn
  have hzero : ∀ᵐ t ∂volume, (w.s t) ^ 2 = 0 := by
    filter_upwards [hshift n] with t ht
    by_cases hmem : t ∈ Set.Icc 0 T_s
    · have hlt : t - n * τ < 0 := by linarith [hmem.2]
      rw [ht, w.s_eq_zero_of_lt hlt, mul_zero, zero_pow two_ne_zero]
    · rw [w.s_eq_zero_of_notMem hmem, zero_pow two_ne_zero]
  have hz := integral_eq_zero_of_ae hzero
  rw [w.integral_sq_univ] at hz
  exact one_ne_zero hz

/-- Cauchy–Schwarz MUI amplitude bound `|ρ_δ| + |ρ_{T_s - δ}| ≤ 1` for all delays `δ`. -/
theorem abs_autocorr_add_abs_autocorr_sub_le_one {T_s : ℝ} (w : PulseWaveform T_s) (δ : ℝ) :
    |w.autocorr δ| + |w.autocorr (T_s - δ)| ≤ 1 := by
  rcases le_total δ 0 with hδ0 | hδ0
  · have hsub : T_s ≤ |T_s - δ| :=
      (by linarith : T_s ≤ T_s - δ).trans (le_abs_self (T_s - δ))
    rw [w.autocorr_eq_zero_of_abs_ge hsub, abs_zero, add_zero]
    exact w.abs_autocorr_le_one δ
  · rcases le_total T_s δ with hδT | hδT
    · have hdel : T_s ≤ |δ| := hδT.trans (le_abs_self δ)
      rw [w.autocorr_eq_zero_of_abs_ge hdel, abs_zero, zero_add]
      exact w.abs_autocorr_le_one (T_s - δ)
    · set a := ∫ u in Set.Icc 0 (T_s - δ), (w.s u) ^ 2
      set b := ∫ t in Set.Icc δ T_s, (w.s t) ^ 2
      obtain ⟨hb0, ha0, h1b0, h1a0, hcs1, hcs2⟩ := w.autocorr_sq_le_mul_energy hδ0 hδT
      have habs1 : |w.autocorr δ| ≤ Real.sqrt b * Real.sqrt a := by
        refine abs_le.mpr (abs_le_of_sq_le_sq' ?_
          (mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg a)))
        calc w.autocorr δ ^ 2 ≤ b * a := hcs1
          _ = (Real.sqrt b * Real.sqrt b) * (Real.sqrt a * Real.sqrt a) := by
            rw [Real.mul_self_sqrt hb0, Real.mul_self_sqrt ha0]
          _ = (Real.sqrt b * Real.sqrt a) ^ 2 := by ring
      have habs2 : |w.autocorr (T_s - δ)| ≤ Real.sqrt (1 - b) * Real.sqrt (1 - a) := by
        refine abs_le.mpr (abs_le_of_sq_le_sq' ?_
          (mul_nonneg (Real.sqrt_nonneg (1 - b)) (Real.sqrt_nonneg (1 - a))))
        calc w.autocorr (T_s - δ) ^ 2 ≤ (1 - a) * (1 - b) := hcs2
          _ = (Real.sqrt (1 - b) * Real.sqrt (1 - b)) *
              (Real.sqrt (1 - a) * Real.sqrt (1 - a)) := by
            rw [Real.mul_self_sqrt h1b0, Real.mul_self_sqrt h1a0]; ring
          _ = (Real.sqrt (1 - b) * Real.sqrt (1 - a)) ^ 2 := by ring
      nlinarith [sq_nonneg (Real.sqrt b - Real.sqrt a),
        sq_nonneg (Real.sqrt (1 - b) - Real.sqrt (1 - a)),
        Real.mul_self_sqrt hb0, Real.mul_self_sqrt ha0,
        Real.mul_self_sqrt h1b0, Real.mul_self_sqrt h1a0]

/-- Cauchy–Schwarz MUI power bound `ρ_δ^2 + ρ_{T_s - δ}^2 ≤ 1` for all delays `δ`. -/
theorem autocorr_sq_add_autocorr_sub_sq_le_one {T_s : ℝ} (w : PulseWaveform T_s) (δ : ℝ) :
    w.autocorr δ ^ 2 + w.autocorr (T_s - δ) ^ 2 ≤ 1 := by
  have h := w.abs_autocorr_add_abs_autocorr_sub_le_one δ
  nlinarith [abs_nonneg (w.autocorr δ), abs_nonneg (w.autocorr (T_s - δ)),
    sq_abs (w.autocorr δ), sq_abs (w.autocorr (T_s - δ))]

/-- Strict Cauchy–Schwarz MUI suppression `ρ_δ^2 + ρ_{T_s - δ}^2 < 1` for every `0 < δ < T_s`. -/
theorem autocorr_sq_add_autocorr_sub_sq_lt_one {T_s : ℝ} (w : PulseWaveform T_s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδT : δ < T_s) :
    w.autocorr δ ^ 2 + w.autocorr (T_s - δ) ^ 2 < 1 := by
  set a := ∫ u in Set.Icc 0 (T_s - δ), (w.s u) ^ 2
  set b := ∫ t in Set.Icc δ T_s, (w.s t) ^ 2
  obtain ⟨hb0, ha0, h1b0, h1a0, hcs1, hcs2⟩ := w.autocorr_sq_le_mul_energy hδ0.le hδT.le
  have hrem1 : 0 ≤ a * (1 - b) := mul_nonneg ha0 h1b0
  have hrem2 : 0 ≤ b * (1 - a) := mul_nonneg hb0 h1a0
  rcases lt_or_eq_of_le (add_nonneg hrem1 hrem2) with hpos | hzero
  · linarith
  · have hmul1 : a * (1 - b) = 0 := by linarith
    have hmul2 : b * (1 - a) = 0 := by linarith
    have hab : a = b := by linarith
    rcases mul_eq_zero.mp hmul1 with ha | h1b'
    · have hb : b = 0 := by linarith
      have hdel0 : w.autocorr δ ^ 2 ≤ 0 := by nlinarith
      have hsublt : w.autocorr (T_s - δ) ^ 2 < 1 :=
        w.autocorr_sq_lt_one_of_pos (sub_pos.mpr hδT)
      linarith
    · have ha : a = 1 := by linarith
      have hb : b = 1 := by linarith
      have hsub0 : w.autocorr (T_s - δ) ^ 2 ≤ 0 := by nlinarith
      have hdellt : w.autocorr δ ^ 2 < 1 := w.autocorr_sq_lt_one_of_pos hδ0
      linarith

end PulseWaveform

/-! ### Rectangular waveform benchmark -/

/-- The rectangular pulse-shaping waveform of unit energy on `[0, T_s]` for `0 < T_s`. -/
noncomputable def rectWaveform (T_s : ℝ) (hT : 0 < T_s) : PulseWaveform T_s where
  s t := if t ∈ Set.Icc 0 T_s then (Real.sqrt T_s)⁻¹ else 0
  period_pos := hT
  measurable := measurable_const.ite measurableSet_Icc measurable_const
  support_subset _ ht := by simp [ht]
  unit_energy := by
    have hsq : ∀ t ∈ Set.Icc 0 T_s,
        (if t ∈ Set.Icc 0 T_s then (Real.sqrt T_s)⁻¹ else (0 : ℝ)) ^ 2 = T_s⁻¹ := by
      intro t ht
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht)), inv_pow, Real.sq_sqrt hT.le]
    rw [setIntegral_congr_fun measurableSet_Icc hsq, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT.le,
      mul_inv_cancel₀ hT.ne']

/-- Pointwise evaluation of `rectWaveform`. -/
@[simp]
theorem rectWaveform_s (T_s : ℝ) (hT : 0 < T_s) (t : ℝ) :
    (rectWaveform T_s hT).s t = if t ∈ Set.Icc 0 T_s then (Real.sqrt T_s)⁻¹ else 0 :=
  rfl

/-- Auto-correlation `ρ_τ = 1 - τ / T_s` of the rectangular waveform for `0 ≤ τ ≤ T_s`. -/
theorem rectWaveform_autocorr_of_nonneg_of_le (T_s : ℝ) (hT : 0 < T_s) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T_s) :
    (rectWaveform T_s hT).autocorr τ = 1 - τ / T_s := by
  rw [(rectWaveform T_s hT).autocorr_eq_setIntegral_Icc hτ0 hτT,
    integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
  have hconst : ∀ t ∈ Set.Ioo τ T_s,
      (rectWaveform T_s hT).s t * (rectWaveform T_s hT).s (t - τ) = T_s⁻¹ := by
    intro t ht
    have ht1 : t ∈ Set.Icc 0 T_s := ⟨hτ0.trans ht.1.le, ht.2.le⟩
    have ht2 : t - τ ∈ Set.Icc 0 T_s := ⟨sub_nonneg.mpr ht.1.le, by linarith [ht.2]⟩
    simp [ht1, ht2, ← mul_inv, Real.mul_self_sqrt hT.le]
  rw [setIntegral_congr_fun measurableSet_Ioo hconst, setIntegral_const, smul_eq_mul,
    Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hτT)]
  field_simp

/-- Full-line triangular auto-correlation `ρ_τ = max 0 (1 - |τ| / T_s)` of `rectWaveform`. -/
theorem rectWaveform_autocorr_eq (T_s : ℝ) (hT : 0 < T_s) (τ : ℝ) :
    (rectWaveform T_s hT).autocorr τ = max 0 (1 - |τ| / T_s) := by
  have habs : (rectWaveform T_s hT).autocorr τ = (rectWaveform T_s hT).autocorr |τ| := by
    rcases le_total 0 τ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, (rectWaveform T_s hT).autocorr_neg τ]
  rw [habs]
  rcases le_total |τ| T_s with hle | hge
  · rw [rectWaveform_autocorr_of_nonneg_of_le T_s hT (abs_nonneg τ) hle, max_eq_right]
    rw [sub_nonneg, div_le_one hT]
    exact hle
  · rw [(rectWaveform T_s hT).autocorr_eq_zero_of_abs_ge (by simpa using hge), max_eq_left]
    rw [sub_nonpos, one_le_div hT]
    exact hge

/-- Quadratic MUI factor `ρ_τ^2 + ρ_{T_s - τ}^2 = 1 - 2 (τ / T_s) (1 - τ / T_s)` for
`0 ≤ τ ≤ T_s`. -/
theorem rectWaveform_muiFactor_eq (T_s : ℝ) (hT : 0 < T_s) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T_s) :
    (rectWaveform T_s hT).autocorr τ ^ 2 + (rectWaveform T_s hT).autocorr (T_s - τ) ^ 2 =
      1 - 2 * (τ / T_s) * (1 - τ / T_s) := by
  rw [rectWaveform_autocorr_of_nonneg_of_le T_s hT hτ0 hτT,
    rectWaveform_autocorr_of_nonneg_of_le T_s hT (sub_nonneg.mpr hτT) (sub_le_self T_s hτ0)]
  field_simp
  ring

/-- Minimum MUI factor `1 / 2` of `rectWaveform` on `[0, T_s]`, attained at `τ = T_s / 2`. -/
theorem rectWaveform_muiFactor_min (T_s : ℝ) (hT : 0 < T_s) :
    (∀ τ, 0 ≤ τ → τ ≤ T_s →
      1 / 2 ≤ (rectWaveform T_s hT).autocorr τ ^ 2 +
        (rectWaveform T_s hT).autocorr (T_s - τ) ^ 2) ∧
    (rectWaveform T_s hT).autocorr (T_s / 2) ^ 2 +
      (rectWaveform T_s hT).autocorr (T_s - T_s / 2) ^ 2 = 1 / 2 := by
  refine ⟨fun τ hτ0 hτT ↦ ?_, ?_⟩
  · rw [rectWaveform_muiFactor_eq T_s hT hτ0 hτT]
    nlinarith [sq_nonneg (τ / T_s - 1 / 2)]
  · rw [rectWaveform_muiFactor_eq T_s hT (by positivity) (by linarith)]
    field_simp
    ring

private lemma intervalIntegral_muiPoly (T_s c : ℝ) :
    ∫ u in (0 : ℝ)..c, (1 - 2 * (u / T_s) + 2 * (u / T_s) ^ 2) =
      c - c ^ 2 / T_s + 2 * c ^ 3 / (3 * T_s ^ 2) := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ 1 - 2 * (u / T_s)) volume 0 c :=
    (continuous_const.sub (continuous_const.mul (continuous_id.div_const T_s))).intervalIntegrable
      0 c
  have h2 : IntervalIntegrable (fun u : ℝ ↦ 2 * (u / T_s) ^ 2) volume 0 c :=
    (continuous_const.mul ((continuous_id.div_const T_s).pow 2)).intervalIntegrable 0 c
  have hsub : ∫ u in (0 : ℝ)..c, (1 - 2 * (u / T_s)) =
      (∫ _ in (0 : ℝ)..c, (1 : ℝ)) - ∫ u in (0 : ℝ)..c, 2 * (u / T_s) :=
    intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_const.mul (continuous_id.div_const T_s)).intervalIntegrable 0 c)
  have hlin : ∫ u in (0 : ℝ)..c, 2 * (u / T_s) = (2 / T_s) * ∫ u in (0 : ℝ)..c, u := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext u
    ring
  have hsq : ∫ u in (0 : ℝ)..c, 2 * (u / T_s) ^ 2 =
      (2 / T_s ^ 2) * ∫ u in (0 : ℝ)..c, u ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext u
    ring
  rw [intervalIntegral.integral_add h1 h2, hsub, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, mul_one, hlin, integral_id, hsq, integral_pow]
  norm_num
  ring

private lemma rectWaveform_inner_avg (T_s : ℝ) (hT : 0 < T_s) {x : ℝ}
    (hx0 : 0 ≤ x) (hxT : x ≤ T_s) :
    ∫ y, ((rectWaveform T_s hT).autocorr |x - y| ^ 2 +
      (rectWaveform T_s hT).autocorr (T_s - |x - y|) ^ 2)
      ∂(TauCeti.Probability.uniformMeasure 0 T_s) = 2 / 3 := by
  rw [TauCeti.Probability.integral_uniformMeasure hT.le, smul_eq_mul]
  let F : ℝ → ℝ := fun y ↦ (rectWaveform T_s hT).autocorr |x - y| ^ 2 +
    (rectWaveform T_s hT).autocorr (T_s - |x - y|) ^ 2
  let P : ℝ → ℝ := fun u ↦ 1 - 2 * (u / T_s) + 2 * (u / T_s) ^ 2
  have hF_eq : ∀ y ∈ Set.Icc 0 T_s, F y = P |x - y| := by
    intro y hy
    have hxy0 : 0 ≤ |x - y| := abs_nonneg (x - y)
    have hxyT : |x - y| ≤ T_s := abs_sub_le_iff.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    dsimp [F, P]
    rw [rectWaveform_muiFactor_eq T_s hT hxy0 hxyT]
    ring
  have hF_cont : Continuous F := by
    dsimp [F]
    simp_rw [rectWaveform_autocorr_eq T_s hT]
    fun_prop
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hF_cont.intervalIntegrable (μ := volume) 0 x)
    (hF_cont.intervalIntegrable (μ := volume) x T_s)
  have hleft : ∫ y in (0 : ℝ)..x, F y = ∫ u in (0 : ℝ)..x, P u := by
    have hcongr : ∫ y in (0 : ℝ)..x, F y = ∫ y in (0 : ℝ)..x, P (x - y) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hx0] at hy
      have hyIcc : y ∈ Set.Icc 0 T_s := ⟨hy.1, hy.2.trans hxT⟩
      rw [hF_eq y hyIcc, abs_of_nonneg (sub_nonneg.mpr hy.2)]
    rw [hcongr, intervalIntegral.integral_comp_sub_left P x, sub_self, sub_zero]
  have hright : ∫ y in x..T_s, F y = ∫ u in (0 : ℝ)..(T_s - x), P u := by
    have hcongr : ∫ y in x..T_s, F y = ∫ y in x..T_s, P (y - x) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hxT] at hy
      have hyIcc : y ∈ Set.Icc 0 T_s := ⟨hx0.trans hy.1, hy.2⟩
      rw [hF_eq y hyIcc, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    rw [hcongr, intervalIntegral.integral_comp_sub_right P x, sub_self]
  rw [sub_zero]
  change T_s⁻¹ * ∫ y in (0 : ℝ)..T_s, F y = 2 / 3
  rw [← hadj, hleft, hright, intervalIntegral_muiPoly T_s x, intervalIntegral_muiPoly T_s (T_s - x)]
  field_simp
  ring

/-- Average MUI factor `2 / 3` of the rectangular waveform under i.i.d. uniform user delays on
`[0, T_s]`. -/
theorem rectWaveform_uniform_avg_muiFactor (T_s : ℝ) (hT : 0 < T_s) :
    ∫ p : ℝ × ℝ, ((rectWaveform T_s hT).autocorr |p.1 - p.2| ^ 2 +
      (rectWaveform T_s hT).autocorr (T_s - |p.1 - p.2|) ^ 2)
      ∂((TauCeti.Probability.uniformMeasure 0 T_s).prod
        (TauCeti.Probability.uniformMeasure 0 T_s)) = 2 / 3 := by
  let μ := TauCeti.Probability.uniformMeasure 0 T_s
  have hprob : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hT
  let F : ℝ × ℝ → ℝ := fun p ↦ (rectWaveform T_s hT).autocorr |p.1 - p.2| ^ 2 +
    (rectWaveform T_s hT).autocorr (T_s - |p.1 - p.2|) ^ 2
  have hF_cont : Continuous F := by
    dsimp [F]
    simp_rw [rectWaveform_autocorr_eq T_s hT]
    fun_prop
  have hF_int : Integrable F (μ.prod μ) := by
    refine Integrable.of_bound hF_cont.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by dsimp [F]; positivity)]
    exact (rectWaveform T_s hT).autocorr_sq_add_autocorr_sub_sq_le_one |p.1 - p.2|
  change ∫ p : ℝ × ℝ, F p ∂(μ.prod μ) = 2 / 3
  rw [integral_prod F hF_int]
  have hae : ∀ᵐ x ∂μ, ∫ y, F (x, y) ∂μ = 2 / 3 :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono
      fun x hx ↦ rectWaveform_inner_avg T_s hT hx.1.le hx.2
  rw [integral_congr_ae hae, integral_const, smul_eq_mul]
  simp

end Papers.arxiv_2305_09954
