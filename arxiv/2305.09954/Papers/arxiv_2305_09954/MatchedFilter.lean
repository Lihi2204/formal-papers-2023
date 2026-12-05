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

public import Papers.arxiv_2305_09954.Waveform

import Mathlib.MeasureTheory.Group.Integral

/-!
# Matched-Filter Receiver Model and Stacked Linear Mixing (`arXiv:2305.09954`)

Formalizes the continuous-time transmitted and received baseband pilot signals, matched-filter
sampling, effective pilot matrix, synchronous reduction, modulo-`T_s` delay shift reduction,
guard-interval separation, and stacked multi-antenna linear mixing model from Sections II-A,
II-B, III-B, and IV-F of Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying Li, Guanghui Song, and
Chongwen Huang, *"Asynchronous Grant-Free Random Access: Receiver Design with Partially
Uni-Directional Message Passing and Interference Suppression Analysis"*, `arXiv:2305.09954v1`
(`WCL.tex`, CC0 1.0).

## Main declarations

- `Papers.arxiv_2305_09954.pilotExt`: zero-padded integer-indexed extension of a finite pilot
  sequence `p : Fin L_p → ℂ`, with `@[simp, grind =]` evaluation lemmas (`pilotExt_natCast`,
  `pilotExt_of_neg`, `pilotExt_of_ge`).
- `Papers.arxiv_2305_09954.effChannelGain`, `Papers.arxiv_2305_09954.basebandChannelGain`,
  `Papers.arxiv_2305_09954.norm_basebandChannelGain`,
  `Papers.arxiv_2305_09954.noiselessSignal`: active-user effective channel gain,
  carrier-phase-rotated baseband channel gain, and continuous-time multi-user pilot signal (Eq. 1).
- `Papers.arxiv_2305_09954.matchedFilterSample`, `Papers.arxiv_2305_09954.effPilot`,
  `Papers.arxiv_2305_09954.effPilotMatrix`: user-aligned matched-filter sampler (Eq. 2(a)),
  effective pilot coefficient `p̄^l_{k,k'}` (Eq. 3), and per-user effective pilot matrix `P̄_k`.
- `Papers.arxiv_2305_09954.matchedFilterSample_noiselessSignal_eq`,
  `Papers.arxiv_2305_09954.matchedFilterSample_noiselessSignal_split`,
  `Papers.arxiv_2305_09954.matchedFilterSample_noisySignal_eq`: exact evaluation of the
  matched-filter output on noiseless and noisy received signals (Eq. 2(a) = Eq. 2(b) = Eq. 2(c))
  for monotone delays with relative spread `< T_s`.
- `Papers.arxiv_2305_09954.effPilot_sync_eq`,
  `Papers.arxiv_2305_09954.matchedFilterSample_noiselessSignal_sync`: reduction to the synchronous
  pilot matrix when all users share a common delay `τ₀`.
- `Papers.arxiv_2305_09954.delay_shift_reduction`,
  `Papers.arxiv_2305_09954.delay_shift_reduction_fin`: modulo-`T_s` integer-symbol delay shift
  reduction bringing pairwise and `K`-user delays into `[0, T_s)` relative spread.
- `Papers.arxiv_2305_09954.guardInterval_disjoint_pilot_windows`,
  `Papers.arxiv_2305_09954.guardInterval_disjoint_pilot_windows_start`,
  `Papers.arxiv_2305_09954.guardInterval_disjoint_data_integral`: vanishing of data pulses and
  matched-filter data integrals after guard interval `T_GI > max |τ_k - τ_{k'}|`.
- `Papers.arxiv_2305_09954.stackedPilotMatrix`, `Papers.arxiv_2305_09954.stackedBlockMatrix`,
  `Papers.arxiv_2305_09954.stackedLinearModel_eq_iff`,
  `Papers.arxiv_2305_09954.stackedBlockMatrix_matchedFilterSample_eq`,
  `Papers.arxiv_2305_09954.matchedFilter_concrete_witness`: equivalence between the stacked
  multi-antenna linear mixing model `Ȳ = P̄ H + N̄` (Eq. 36) and per-user matched-filter
  equations `Y^m_k = P̄_k h^m + n^m_k` (Eq. 6), continuous-time specialization, and witness.

## Source correspondence

- `WCL.tex` (`arXiv:2305.09954v1`):
  - Section II-A (lines 117–125): `pilotExt`, `guardInterval_disjoint_pilot_windows`,
    `guardInterval_disjoint_pilot_windows_start`, `guardInterval_disjoint_data_integral`.
  - Section II-B (`\label{rcvsd}`, Eq. 1 `\label{time_rcv}`, lines 136–146): `effChannelGain`,
    `basebandChannelGain`, `noiselessSignal`, `delay_shift_reduction`,
    `delay_shift_reduction_fin`.
  - Section II-B (Eq. 2 `\label{digital_rcv}`, Eq. 3 `\label{eff_pilot}`, lines 147–173):
    `matchedFilterSample`, `effPilot`, `effPilotMatrix`,
    `matchedFilterSample_noiselessSignal_eq`, `matchedFilterSample_noiselessSignal_split`,
    `matchedFilterSample_noisySignal_eq`, `effPilot_sync_eq`,
    `matchedFilterSample_noiselessSignal_sync`.
  - Section III-B (Eq. 6 `\label{rcv_vec}`, lines 194–197) & Section IV-F (Eq. 36 `\label{tot}`,
    lines 605–609): `stackedPilotMatrix`, `stackedBlockMatrix`, `stackedLinearModel_eq_iff`,
    `stackedBlockMatrix_matchedFilterSample_eq`, `matchedFilter_concrete_witness`.

## Formalization Notes

- In Eq. (2)(b) (`\label{digital_rcv}`, line 152) and Eq. (3) (`\label{eff_pilot}`, line 161) of
  `WCL.tex` (`arXiv:2305.09954v1`), for `k' > k` (`0 ≤ τ_{k'} - τ_k < T_s`), the printed formula
  transposes the two auto-correlation subscripts, writing
  `p^{l-1}_{k'} ρ_{τ_{k'} - τ_k} + p^l_{k'} ρ_{T_s - (τ_{k'} - τ_k)}`. Direct evaluation of the
  matched-filter integral in Eq. (2)(a) (as well as Fig. 3 `\label{MUI}` and the zero-delay-error
  specialization of line 542) yields
  `p^{l-1}_{k'} ρ_{T_s - (τ_{k'} - τ_k)} + p^l_{k'} ρ_{τ_{k'} - τ_k}`, which is used in
  `effPilot` and `matchedFilterSample_noiselessSignal_split`.
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2305_09954

/-! ### Pilot index extension -/

/-- Zero-padded integer-indexed extension of a finite pilot sequence `p : Fin L_p → ℂ`. -/
def pilotExt {L_p : ℕ} (p : Fin L_p → ℂ) (l : ℤ) : ℂ :=
  if h : 0 ≤ l ∧ l < L_p then p ⟨l.toNat, (Int.toNat_lt h.1).mpr h.2⟩ else 0

/-- Unfolding lemma for `pilotExt`. -/
theorem pilotExt_def {L_p : ℕ} (p : Fin L_p → ℂ) (l : ℤ) :
    pilotExt p l =
      if h : 0 ≤ l ∧ l < L_p then p ⟨l.toNat, (Int.toNat_lt h.1).mpr h.2⟩ else 0 :=
  rfl

/-- Evaluation of `pilotExt` on in-range natural number indices. -/
@[simp, grind =]
theorem pilotExt_natCast {L_p : ℕ} (p : Fin L_p → ℂ) {l : ℕ} (hl : l < L_p) :
    pilotExt p (l : ℤ) = p ⟨l, hl⟩ := by
  rw [pilotExt_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨Int.natCast_nonneg l, Int.ofNat_lt.mpr hl⟩ h

/-- Vanishing of `pilotExt` on negative integer indices. -/
@[simp, grind =]
theorem pilotExt_of_neg {L_p : ℕ} (p : Fin L_p → ℂ) {l : ℤ} (hl : l < 0) :
    pilotExt p l = 0 := by
  rw [pilotExt_def]
  exact dite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hl h.1)

/-- Vanishing of `pilotExt` on integer indices `≥ L_p`. -/
@[simp, grind =]
theorem pilotExt_of_ge {L_p : ℕ} (p : Fin L_p → ℂ) {l : ℤ} (hl : (L_p : ℤ) ≤ l) :
    pilotExt p l = 0 := by
  rw [pilotExt_def]
  exact dite_eq_right_iff.mpr fun h ↦ False.elim (not_lt_of_ge hl h.2)

/-! ### Channel gains and continuous-time signal -/

/-- Activity-gated effective channel gain `α_k g^m_k`. -/
def effChannelGain (α : Bool) (g : ℂ) : ℂ :=
  if α then g else 0

/-- Unfolding lemma for `effChannelGain`. -/
theorem effChannelGain_def (α : Bool) (g : ℂ) :
    effChannelGain α g = if α then g else 0 :=
  rfl

/-- Effective channel gain of an active user (`α = true`). -/
@[simp]
theorem effChannelGain_true (g : ℂ) : effChannelGain true g = g :=
  rfl

/-- Effective channel gain of an inactive user (`α = false`). -/
@[simp]
theorem effChannelGain_false (g : ℂ) : effChannelGain false g = 0 :=
  rfl

/-- Carrier-phase-rotated baseband equivalent channel gain
`g^m_k = ḡ^m_k exp(-j 2 π f_c τ_k)`. -/
noncomputable def basebandChannelGain (gBar : ℂ) (f_c τ : ℝ) : ℂ :=
  gBar * Complex.exp (-Complex.I * (2 * Real.pi * f_c * τ))

/-- Unfolding lemma for `basebandChannelGain`. -/
theorem basebandChannelGain_def (gBar : ℂ) (f_c τ : ℝ) :
    basebandChannelGain gBar f_c τ =
      gBar * Complex.exp (-Complex.I * (2 * Real.pi * f_c * τ)) :=
  rfl

/-- Carrier phase rotation preserves the norm of `basebandChannelGain`. -/
@[simp]
theorem norm_basebandChannelGain (gBar : ℂ) (f_c τ : ℝ) :
    ‖basebandChannelGain gBar f_c τ‖ = ‖gBar‖ := by
  rw [basebandChannelGain_def, norm_mul]
  have hexp : -Complex.I * (2 * (Real.pi : ℂ) * (f_c : ℂ) * (τ : ℂ)) =
      ((-(2 * Real.pi * f_c * τ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Noiseless continuous-time received baseband pilot waveform on a single antenna (Eq. 1). -/
noncomputable def noiselessSignal {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (α : Fin K → Bool) (g : Fin K → ℂ) (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ)
    (t : ℝ) : ℂ :=
  ∑ k : Fin K, ∑ l : Fin L_p,
    effChannelGain (α k) (g k) * p k l * (w.s (t - (l : ℝ) * T_s - τ k) : ℂ)

/-- Unfolding lemma for `noiselessSignal`. -/
theorem noiselessSignal_def {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (α : Fin K → Bool) (g : Fin K → ℂ) (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ)
    (t : ℝ) :
    noiselessSignal w α g p τ t =
      ∑ k : Fin K, ∑ l : Fin L_p,
        effChannelGain (α k) (g k) * p k l * (w.s (t - (l : ℝ) * T_s - τ k) : ℂ) :=
  rfl

/-! ### Matched-filter sampling and effective pilot matrix -/

/-- Sampled output of the matched filter aligned with delay `τ_k` on symbol index `l` (Eq. 2(a)). -/
noncomputable def matchedFilterSample {T_s : ℝ} (w : PulseWaveform T_s)
    (τ_k : ℝ) (l : ℕ) (y : ℝ → ℂ) : ℂ :=
  ∫ t in Set.Icc ((l : ℝ) * T_s + τ_k) (((l : ℝ) + 1) * T_s + τ_k),
    y t * (w.s (t - (l : ℝ) * T_s - τ_k) : ℂ)

/-- Unfolding lemma for `matchedFilterSample`. -/
theorem matchedFilterSample_def {T_s : ℝ} (w : PulseWaveform T_s)
    (τ_k : ℝ) (l : ℕ) (y : ℝ → ℂ) :
    matchedFilterSample w τ_k l y =
      ∫ t in Set.Icc ((l : ℝ) * T_s + τ_k) (((l : ℝ) + 1) * T_s + τ_k),
        y t * (w.s (t - (l : ℝ) * T_s - τ_k) : ℂ) :=
  rfl

/-- Effective pilot symbol `p̄^l_{k,k'}` of user `k'` at the `k`-th matched filter (Eq. 3). -/
noncomputable def effPilot {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) (k k' : Fin K) (l : Fin L_p) : ℂ :=
  if k' = k then
    p k l
  else if k' < k then
    pilotExt (p k') (l : ℤ) * (w.autocorr (τ k - τ k') : ℂ) +
      pilotExt (p k') ((l : ℤ) + 1) * (w.autocorr (T_s - (τ k - τ k')) : ℂ)
  else
    pilotExt (p k') ((l : ℤ) - 1) * (w.autocorr (T_s - (τ k' - τ k)) : ℂ) +
      pilotExt (p k') (l : ℤ) * (w.autocorr (τ k' - τ k) : ℂ)

/-- Unfolding lemma for `effPilot`. -/
theorem effPilot_def {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) (k k' : Fin K) (l : Fin L_p) :
    effPilot w p τ k k' l =
      if k' = k then
        p k l
      else if k' < k then
        pilotExt (p k') (l : ℤ) * (w.autocorr (τ k - τ k') : ℂ) +
          pilotExt (p k') ((l : ℤ) + 1) * (w.autocorr (T_s - (τ k - τ k')) : ℂ)
      else
        pilotExt (p k') ((l : ℤ) - 1) * (w.autocorr (T_s - (τ k' - τ k)) : ℂ) +
          pilotExt (p k') (l : ℤ) * (w.autocorr (τ k' - τ k) : ℂ) :=
  rfl

/-- Diagonal entry `p̄^l_{k,k} = p^l_k` of the effective pilot symbol. -/
@[simp]
theorem effPilot_self {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) (k : Fin K) (l : Fin L_p) :
    effPilot w p τ k k l = p k l := by
  simp [effPilot_def]

/-- Evaluation of `effPilot` for an earlier-arriving interfering user `k' < k`. -/
theorem effPilot_of_lt {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) {k k' : Fin K} (hk : k' < k) (l : Fin L_p) :
    effPilot w p τ k k' l =
      pilotExt (p k') (l : ℤ) * (w.autocorr (τ k - τ k') : ℂ) +
        pilotExt (p k') ((l : ℤ) + 1) * (w.autocorr (T_s - (τ k - τ k')) : ℂ) := by
  simp [effPilot_def, hk.ne, hk]

/-- Evaluation of `effPilot` for a later-arriving interfering user `k < k'`. -/
theorem effPilot_of_gt {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) {k k' : Fin K} (hk : k < k') (l : Fin L_p) :
    effPilot w p τ k k' l =
      pilotExt (p k') ((l : ℤ) - 1) * (w.autocorr (T_s - (τ k' - τ k)) : ℂ) +
        pilotExt (p k') (l : ℤ) * (w.autocorr (τ k' - τ k) : ℂ) := by
  simp [effPilot_def, hk.ne', not_lt_of_gt hk]

/-- Per-user `L_p × K` effective pilot matrix `P̄_k` at the `k`-th matched filter. -/
noncomputable def effPilotMatrix {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) (k : Fin K) : Matrix (Fin L_p) (Fin K) ℂ :=
  Matrix.of fun l k' ↦ effPilot w p τ k k' l

/-- Unfolding lemma for `effPilotMatrix`. -/
theorem effPilotMatrix_def {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) (k : Fin K) :
    effPilotMatrix w p τ k = Matrix.of fun l k' ↦ effPilot w p τ k k' l :=
  rfl

/-- Entrywise evaluation of `effPilotMatrix`. -/
@[simp]
theorem effPilotMatrix_apply {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) (k : Fin K) (l : Fin L_p) (k' : Fin K) :
    effPilotMatrix w p τ k l k' = effPilot w p τ k k' l :=
  rfl

/-! ### Matched-filter evaluation and reductions -/

private lemma integrable_pulse_sq {T_s : ℝ} (w : PulseWaveform T_s) :
    Integrable (fun t ↦ (w.s t) ^ 2) :=
  Integrable.of_integral_ne_zero (by rw [w.integral_sq_univ]; exact one_ne_zero)

private lemma integrable_pulse_mul_pulse {T_s : ℝ} (w : PulseWaveform T_s) (a b : ℝ) :
    Integrable (fun t ↦ w.s (t - a) * w.s (t - b)) := by
  have ha : Integrable (fun t ↦ (w.s (t - a)) ^ 2) :=
    (measurePreserving_sub_right volume a).integrable_comp_emb
      (MeasurableEquiv.subRight a).measurableEmbedding |>.mpr (integrable_pulse_sq w)
  have hb : Integrable (fun t ↦ (w.s (t - b)) ^ 2) :=
    (measurePreserving_sub_right volume b).integrable_comp_emb
      (MeasurableEquiv.subRight b).measurableEmbedding |>.mpr (integrable_pulse_sq w)
  have hdom : Integrable (fun t ↦ ((w.s (t - a)) ^ 2 + (w.s (t - b)) ^ 2) / 2) :=
    (ha.add hb).div_const 2
  refine Integrable.mono' hdom
    ((w.measurable.comp (measurable_id.sub_const a)).mul
      (w.measurable.comp (measurable_id.sub_const b))).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;>
    nlinarith [sq_nonneg (w.s (t - a) - w.s (t - b)), sq_nonneg (w.s (t - a) + w.s (t - b))]

private lemma setIntegral_pulse_mul_pulse {T_s : ℝ} (w : PulseWaveform T_s) (a b : ℝ) :
    ∫ t in Set.Icc b (T_s + b), w.s (t - a) * w.s (t - b) = w.autocorr (b - a) := by
  have hcompl : ∀ t ∉ Set.Icc b (T_s + b), w.s (t - a) * w.s (t - b) = 0 := by
    intro t ht
    have hnot : t - b ∉ Set.Icc 0 T_s := fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [w.s_eq_zero_of_notMem hnot, mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← integral_add_right_eq_self (fun t ↦ w.s (t - a) * w.s (t - b)) b]
  have hcongr : (fun t ↦ w.s (t + b - a) * w.s (t + b - b)) =
      fun t ↦ w.s t * w.s (t - (a - b)) := by
    ext t
    have h1 : t + b - b = t := by ring
    have h2 : t + b - a = t - (a - b) := by ring
    rw [h1, h2, mul_comm]
  rw [hcongr, ← w.autocorr_eq_integral_univ (a - b), ← w.autocorr_neg (b - a)]
  ring_nf

private lemma autocorr_int_mul_period_add {T_s : ℝ} (w : PulseWaveform T_s)
    (m : ℤ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδT : δ < T_s) :
    w.autocorr ((m : ℝ) * T_s + δ) =
      if m = 0 then w.autocorr δ
      else if m = -1 then w.autocorr (T_s - δ)
      else 0 := by
  have hT : 0 < T_s := w.period_pos
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rcases eq_or_ne m (-1) with rfl | hm1
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hm0 h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), ← w.autocorr_neg (T_s - δ)]
      ring_nf
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hm0 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hm1 h))]
      refine w.autocorr_eq_zero_of_abs_ge ?_
      rcases lt_or_gt_of_ne hm0 with hlt | hgt
      · have hmle : (m : ℝ) ≤ -2 := by exact_mod_cast (by omega : m ≤ -2)
        have hle : (m : ℝ) * T_s + δ ≤ -T_s := by nlinarith
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hmge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        exact (by nlinarith : T_s ≤ (m : ℝ) * T_s + δ).trans (le_abs_self _)

private lemma sum_fin_eq_int_shift {L_p : ℕ} (q : Fin L_p → ℂ) (s : ℤ) (a : ℂ) :
    (∑ l' : Fin L_p, if (l' : ℤ) = s then q l' * a else 0) = pilotExt q s * a := by
  by_cases hs : 0 ≤ s ∧ s < L_p
  · let l₀ : Fin L_p := ⟨s.toNat, (Int.toNat_lt hs.1).mpr hs.2⟩
    have hcongr : (∑ l' : Fin L_p, if (l' : ℤ) = s then q l' * a else 0) =
        ∑ l' : Fin L_p, if l' = l₀ then q l' * a else 0 := by
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      have heq : ((l' : ℤ) = s) ↔ l' = l₀ := by
        rw [Fin.ext_iff]
        change ((l' : ℕ) : ℤ) = s ↔ (l' : ℕ) = s.toNat
        omega
      simp [heq]
    rw [hcongr, Finset.sum_ite_eq' Finset.univ l₀ (fun x ↦ q x * a),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ l₀))), pilotExt_def]
    split_ifs
    rfl
  · rw [pilotExt_def, dite_eq_right_iff.mpr (fun h ↦ False.elim (hs h)), zero_mul]
    refine Finset.sum_eq_zero fun l' _ ↦ ?_
    have hne : (l' : ℤ) ≠ s := by omega
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)

private lemma sum_fin_shift_add {L_p : ℕ} (q : Fin L_p → ℂ) (s : ℤ) (a b : ℂ) :
    (∑ l' : Fin L_p, q l' *
      ((if (l' : ℤ) = s then a else 0) + (if (l' : ℤ) = s + 1 then b else 0))) =
      pilotExt q s * a + pilotExt q (s + 1) * b := by
  have hexp : (∑ l' : Fin L_p, q l' *
      ((if (l' : ℤ) = s then a else 0) + (if (l' : ℤ) = s + 1 then b else 0))) =
      (∑ l' : Fin L_p, if (l' : ℤ) = s then q l' * a else 0) +
        (∑ l' : Fin L_p, if (l' : ℤ) = s + 1 then q l' * b else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rcases eq_or_ne (l' : ℤ) s with h1 | h1
    · simp [h1]
    · by_cases h2 : (l' : ℤ) = s + 1 <;> simp [h1, h2]
  rw [hexp, sum_fin_eq_int_shift, sum_fin_eq_int_shift]

private lemma sum_fin_sub_one_add {L_p : ℕ} (q : Fin L_p → ℂ) (l : Fin L_p) (a b : ℂ) :
    (∑ l' : Fin L_p, q l' *
      ((if (l' : ℤ) = (l : ℤ) - 1 then a else 0) +
        (if (l' : ℤ) = (l : ℤ) then b else 0))) =
      pilotExt q ((l : ℤ) - 1) * a + pilotExt q (l : ℤ) * b := by
  simpa only [sub_add_cancel] using sum_fin_shift_add q ((l : ℤ) - 1) a b

private lemma inner_sum_autocorr_eq_effPilot {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ)
    (hmono : Monotone τ) (hspread : ∀ k₁ k₂, |τ k₁ - τ k₂| < T_s)
    (k k' : Fin K) (l : Fin L_p) :
    (∑ l' : Fin L_p, p k' l' *
      (w.autocorr (((l : ℝ) - (l' : ℝ)) * T_s + (τ k - τ k')) : ℂ)) =
      effPilot w p τ k k' l := by
  have hT : 0 < T_s := w.period_pos
  rcases lt_trichotomy k' k with hk | hkk | hk
  · rw [effPilot_of_lt w p τ hk]
    have hδ0 : 0 ≤ τ k - τ k' := sub_nonneg.mpr (hmono hk.le)
    have hδT : τ k - τ k' < T_s := (abs_lt.mp (hspread k k')).2
    have hcongr : (∑ l' : Fin L_p, p k' l' *
        (w.autocorr (((l : ℝ) - (l' : ℝ)) * T_s + (τ k - τ k')) : ℂ)) =
        ∑ l' : Fin L_p, p k' l' *
          ((if (l' : ℤ) = (l : ℤ) then (w.autocorr (τ k - τ k') : ℂ) else 0) +
            (if (l' : ℤ) = (l : ℤ) + 1 then
              (w.autocorr (T_s - (τ k - τ k')) : ℂ) else 0)) := by
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      have hcast : (((l : ℝ) - (l' : ℝ)) * T_s + (τ k - τ k')) =
          (((l : ℤ) - (l' : ℤ) : ℤ) : ℝ) * T_s + (τ k - τ k') := by
        push_cast; ring
      rw [hcast, autocorr_int_mul_period_add w ((l : ℤ) - (l' : ℤ)) hδ0 hδT]
      split_ifs <;> first | omega | simp
    rw [hcongr, sum_fin_shift_add]
  · subst hkk
    rw [effPilot_self]
    have hcongr : (∑ l' : Fin L_p, p k' l' *
        (w.autocorr (((l : ℝ) - (l' : ℝ)) * T_s + (τ k' - τ k')) : ℂ)) =
        ∑ l' : Fin L_p, if l' = l then p k' l' else 0 := by
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      have hcast : (((l : ℝ) - (l' : ℝ)) * T_s + (τ k' - τ k')) =
          (((l : ℤ) - (l' : ℤ) : ℤ) : ℝ) * T_s + 0 := by
        push_cast; ring
      rw [hcast, autocorr_int_mul_period_add w ((l : ℤ) - (l' : ℤ)) le_rfl hT]
      by_cases h0 : l' = l
      · subst h0; simp
      · have hm0 : (l : ℤ) - (l' : ℤ) ≠ 0 := fun heq ↦ h0 (Fin.ext (by omega))
        split_ifs with ha hb
        · exact absurd ha hm0
        · simp
        · simp
    rw [hcongr, Finset.sum_ite_eq' Finset.univ l (p k'),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ l)))]
  · rw [effPilot_of_gt w p τ hk]
    have hδ0 : 0 ≤ τ k' - τ k := sub_nonneg.mpr (hmono hk.le)
    have hδT : τ k' - τ k < T_s := (abs_lt.mp (hspread k' k)).2
    have hcongr : (∑ l' : Fin L_p, p k' l' *
        (w.autocorr (((l : ℝ) - (l' : ℝ)) * T_s + (τ k - τ k')) : ℂ)) =
        ∑ l' : Fin L_p, p k' l' *
          ((if (l' : ℤ) = (l : ℤ) - 1 then
              (w.autocorr (T_s - (τ k' - τ k)) : ℂ) else 0) +
            (if (l' : ℤ) = (l : ℤ) then (w.autocorr (τ k' - τ k) : ℂ) else 0)) := by
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      have hneg : (((l : ℝ) - (l' : ℝ)) * T_s + (τ k - τ k')) =
          -((((l' : ℤ) - (l : ℤ) : ℤ) : ℝ) * T_s + (τ k' - τ k)) := by
        push_cast; ring
      rw [hneg, w.autocorr_neg,
        autocorr_int_mul_period_add w ((l' : ℤ) - (l : ℤ)) hδ0 hδT]
      split_ifs <;> first | omega | simp
    rw [hcongr, sum_fin_sub_one_add]

private lemma integrableOn_signal_term {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (α : Fin K → Bool) (g : Fin K → ℂ)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) (S : Set ℝ)
    (k k' : Fin K) (l l' : Fin L_p) :
    IntegrableOn (fun t : ℝ ↦ (effChannelGain (α k') (g k') * p k' l') *
      ((w.s (t - (l' : ℝ) * T_s - τ k') * w.s (t - (l : ℝ) * T_s - τ k) : ℝ) : ℂ)) S := by
  have hsub : (fun t : ℝ ↦ (effChannelGain (α k') (g k') * p k' l') *
      ((w.s (t - (l' : ℝ) * T_s - τ k') * w.s (t - (l : ℝ) * T_s - τ k) : ℝ) : ℂ)) =
      fun t : ℝ ↦ (effChannelGain (α k') (g k') * p k' l') *
        ((w.s (t - ((l' : ℝ) * T_s + τ k')) *
          w.s (t - ((l : ℝ) * T_s + τ k)) : ℝ) : ℂ) := by
    ext t; simp only [sub_add_eq_sub_sub]
  rw [hsub]
  exact (integrable_pulse_mul_pulse w
    ((l' : ℝ) * T_s + τ k') ((l : ℝ) * T_s + τ k)).integrableOn.ofReal.const_mul _

private lemma noiselessSignal_mul_pulse_eq {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (α : Fin K → Bool) (g : Fin K → ℂ)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) (k : Fin K) (l : Fin L_p) :
    (fun t : ℝ ↦ noiselessSignal w α g p τ t * (w.s (t - (l : ℝ) * T_s - τ k) : ℂ)) =
      fun t : ℝ ↦ ∑ k' : Fin K, ∑ l' : Fin L_p,
        (effChannelGain (α k') (g k') * p k' l') *
          ((w.s (t - (l' : ℝ) * T_s - τ k') * w.s (t - (l : ℝ) * T_s - τ k) : ℝ) : ℂ) := by
  ext t
  rw [noiselessSignal_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  push_cast; ring

/-- Evaluation of the `l`-th sample of the `k`-th matched filter on the noiseless received signal
in terms of the effective pilot symbols `effPilot` (Eq. 2(a) = Eq. 2(c)). -/
theorem matchedFilterSample_noiselessSignal_eq {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (α : Fin K → Bool) (g : Fin K → ℂ)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ)
    (hmono : Monotone τ) (hspread : ∀ k₁ k₂, |τ k₁ - τ k₂| < T_s)
    (k : Fin K) (l : Fin L_p) :
    matchedFilterSample w (τ k) l (noiselessSignal w α g p τ) =
      ∑ k' : Fin K, effChannelGain (α k') (g k') * effPilot w p τ k k' l := by
  rw [matchedFilterSample_def]
  set S : Set ℝ := Set.Icc ((l : ℝ) * T_s + τ k) (((l : ℝ) + 1) * T_s + τ k)
  rw [noiselessSignal_mul_pulse_eq, integral_finsetSum Finset.univ
    (fun k' _ ↦ integrable_finsetSum Finset.univ
      (fun l' _ ↦ integrableOn_signal_term w α g p τ S k k' l l'))]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [integral_finsetSum Finset.univ
      (fun l' _ ↦ integrableOn_signal_term w α g p τ S k k' l l'),
    ← inner_sum_autocorr_eq_effPilot w p τ hmono hspread k k' l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [integral_const_mul, integral_complex_ofReal]
  rw [show S = Set.Icc ((l : ℝ) * T_s + τ k) (T_s + ((l : ℝ) * T_s + τ k)) by
      dsimp only [S]; congr 1; ring,
    show (fun t : ℝ ↦ w.s (t - (l' : ℝ) * T_s - τ k') * w.s (t - (l : ℝ) * T_s - τ k)) =
      fun t : ℝ ↦ w.s (t - ((l' : ℝ) * T_s + τ k')) * w.s (t - ((l : ℝ) * T_s + τ k)) by
      ext t; ring_nf,
    setIntegral_pulse_mul_pulse,
    show ((l : ℝ) * T_s + τ k) - ((l' : ℝ) * T_s + τ k') =
      ((l : ℝ) - (l' : ℝ)) * T_s + (τ k - τ k') by ring,
    mul_assoc]

/-- Explicit decomposition of the matched-filter sample into desired signal (`k' = k`),
earlier-user interference (`k' < k`), and later-user interference (`k < k'`)
(Eq. 2(a) = Eq. 2(b)). -/
theorem matchedFilterSample_noiselessSignal_split {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (α : Fin K → Bool) (g : Fin K → ℂ)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ)
    (hmono : Monotone τ) (hspread : ∀ k₁ k₂, |τ k₁ - τ k₂| < T_s)
    (k : Fin K) (l : Fin L_p) :
    matchedFilterSample w (τ k) l (noiselessSignal w α g p τ) =
      effChannelGain (α k) (g k) * p k l +
        ∑ k' ∈ Finset.univ.filter (· < k), effChannelGain (α k') (g k') *
          (pilotExt (p k') (l : ℤ) * (w.autocorr (τ k - τ k') : ℂ) +
            pilotExt (p k') ((l : ℤ) + 1) * (w.autocorr (T_s - (τ k - τ k')) : ℂ)) +
        ∑ k' ∈ Finset.univ.filter (k < ·), effChannelGain (α k') (g k') *
          (pilotExt (p k') ((l : ℤ) - 1) * (w.autocorr (T_s - (τ k' - τ k)) : ℂ) +
            pilotExt (p k') (l : ℤ) * (w.autocorr (τ k' - τ k) : ℂ)) := by
  rw [matchedFilterSample_noiselessSignal_eq w α g p τ hmono hspread k l]
  let f : Fin K → ℂ := fun k' ↦ effChannelGain (α k') (g k') * effPilot w p τ k k' l
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin K)) (· = k) f
  have hself : (∑ k' ∈ Finset.univ.filter (· = k), f k') = f k := by
    rw [show Finset.univ.filter (· = k) = {k} by ext x; simp, Finset.sum_singleton]
  have hrest : Finset.univ.filter (fun x ↦ ¬ x = k) =
      Finset.univ.filter (· < k) ∪ Finset.univ.filter (k < ·) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.univ.filter (· < k)) (Finset.univ.filter (k < ·)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  rw [← hsplit, hself, hrest, Finset.sum_union hdisj, ← add_assoc]
  dsimp only [f]
  rw [effPilot_self]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun k' hk' ↦
      congr_arg _ (effPilot_of_lt w p τ (Finset.mem_filter.mp hk').2 l)
  · exact Finset.sum_congr rfl fun k' hk' ↦
      congr_arg _ (effPilot_of_gt w p τ (Finset.mem_filter.mp hk').2 l)

/-- Evaluation of the `l`-th sample of the `k`-th matched filter on a noisy received signal
`y t = noiselessSignal w α g p τ t + n t` (Eq. 1 `\label{time_rcv}`) when the matched-filter
noise integrand is `IntegrableOn` the symbol window (Eq. 2(a) = Eq. 2(c)). -/
theorem matchedFilterSample_noisySignal_eq {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (α : Fin K → Bool) (g : Fin K → ℂ)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ)
    (hmono : Monotone τ) (hspread : ∀ k₁ k₂, |τ k₁ - τ k₂| < T_s)
    (y n : ℝ → ℂ) (k : Fin K) (l : Fin L_p)
    (hy : ∀ t, y t = noiselessSignal w α g p τ t + n t)
    (hn : IntegrableOn (fun t ↦ n t * (w.s (t - (l : ℝ) * T_s - τ k) : ℂ))
      (Set.Icc ((l : ℝ) * T_s + τ k) (((l : ℝ) + 1) * T_s + τ k))) :
    matchedFilterSample w (τ k) l y =
      (∑ k' : Fin K, effChannelGain (α k') (g k') * effPilot w p τ k k' l) +
        matchedFilterSample w (τ k) l n := by
  rw [matchedFilterSample_def, matchedFilterSample_def,
    show (fun t : ℝ ↦ y t * (w.s (t - (l : ℝ) * T_s - τ k) : ℂ)) =
      fun t : ℝ ↦ noiselessSignal w α g p τ t * (w.s (t - (l : ℝ) * T_s - τ k) : ℂ) +
        n t * (w.s (t - (l : ℝ) * T_s - τ k) : ℂ) by ext t; rw [hy t, add_mul],
    integral_add (by
      rw [noiselessSignal_mul_pulse_eq]
      exact integrable_finsetSum Finset.univ fun k' _ ↦ integrable_finsetSum Finset.univ
        fun l' _ ↦ integrableOn_signal_term w α g p τ _ k k' l l') hn]
  exact congrArg (· + _) (matchedFilterSample_noiselessSignal_eq w α g p τ hmono hspread k l)

/-- In the synchronous regime `∀ k, τ k = τ₀`, `effPilot` reduces to `p k' l`. -/
theorem effPilot_sync_eq {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) (τ₀ : ℝ) (hτ : ∀ k, τ k = τ₀)
    (k k' : Fin K) (l : Fin L_p) :
    effPilot w p τ k k' l = p k' l := by
  rcases lt_trichotomy k' k with hk | hkk | hk
  · rw [effPilot_of_lt w p τ hk l, hτ k, hτ k', sub_self, w.autocorr_zero, sub_zero,
      w.autocorr_period, pilotExt_natCast (p k') l.isLt]
    simp
  · subst hkk
    exact effPilot_self w p τ k' l
  · rw [effPilot_of_gt w p τ hk l, hτ k', hτ k, sub_self, sub_zero, w.autocorr_period,
      w.autocorr_zero, pilotExt_natCast (p k') l.isLt]
    simp

/-- In the synchronous regime `∀ k, τ k = τ₀`, the matched-filter sample reduces to the
interference-free linear combination `∑ k', effChannelGain (α k') (g k') * p k' l`. -/
theorem matchedFilterSample_noiselessSignal_sync {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (α : Fin K → Bool) (g : Fin K → ℂ)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) (τ₀ : ℝ) (hτ : ∀ k, τ k = τ₀)
    (k : Fin K) (l : Fin L_p) :
    matchedFilterSample w (τ k) l (noiselessSignal w α g p τ) =
      ∑ k' : Fin K, effChannelGain (α k') (g k') * p k' l := by
  have hmono : Monotone τ := fun k₁ k₂ _ ↦ by rw [hτ k₁, hτ k₂]
  have hspread : ∀ k₁ k₂, |τ k₁ - τ k₂| < T_s := fun k₁ k₂ ↦ by
    rw [hτ k₁, hτ k₂, sub_self, abs_zero]
    exact w.period_pos
  rw [matchedFilterSample_noiselessSignal_eq w α g p τ hmono hspread k l]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [effPilot_sync_eq w p τ τ₀ hτ k k' l]

/-- Modulo-`T_s` delay shift reduction: for `τ₁ ≤ τ₂`, subtracting `q = ⌊(τ₂ - τ₁) / T_s⌋`
symbol periods yields an effective delay `τ₂' = τ₂ - q T_s` satisfying `0 ≤ τ₂' - τ₁ < T_s` and
shifting the symbol index by `q`. -/
theorem delay_shift_reduction {T_s : ℝ} (w : PulseWaveform T_s)
    (τ₁ τ₂ : ℝ) (hτ : τ₁ ≤ τ₂) (l : ℕ) (t : ℝ) :
    let q := Nat.floor ((τ₂ - τ₁) / T_s)
    let τ₂' := τ₂ - (q : ℝ) * T_s
    (0 ≤ τ₂' - τ₁ ∧ τ₂' - τ₁ < T_s) ∧
      w.s (t - (l : ℝ) * T_s - τ₂) = w.s (t - ((l + q : ℕ) : ℝ) * T_s - τ₂') := by
  intro q τ₂'
  have hT : 0 < T_s := w.period_pos
  have hdiv : 0 ≤ (τ₂ - τ₁) / T_s := div_nonneg (sub_nonneg.mpr hτ) hT.le
  have hle : (q : ℝ) ≤ (τ₂ - τ₁) / T_s := Nat.floor_le hdiv
  have hlt : (τ₂ - τ₁) / T_s < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmul_le : (q : ℝ) * T_s ≤ τ₂ - τ₁ := (le_div_iff₀ hT).mp hle
  have hmul_lt : τ₂ - τ₁ < ((q : ℝ) + 1) * T_s := (div_lt_iff₀ hT).mp hlt
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp only [τ₂']; linarith
  · dsimp only [τ₂']; linarith
  · congr 1
    dsimp only [τ₂']
    push_cast
    ring

/-- Multi-user modulo-`T_s` delay shift reduction: for any `K` users with `∀ k, τ₀ ≤ τ k`,
subtracting `q k = ⌊(τ k - τ₀) / T_s⌋` symbol periods yields effective delays
`τEff k = τ k - q k * T_s` in `[τ₀, τ₀ + T_s)` with pairwise spread `|τEff k₁ - τEff k₂| < T_s`
and shifted waveform alignment (Section II-B, line 145). -/
theorem delay_shift_reduction_fin {K : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τ : Fin K → ℝ) (τ₀ : ℝ) (hτ : ∀ k, τ₀ ≤ τ k) :
    let q : Fin K → ℕ := fun k ↦ Nat.floor ((τ k - τ₀) / T_s)
    let τEff : Fin K → ℝ := fun k ↦ τ k - (q k : ℝ) * T_s
    (∀ k, 0 ≤ τEff k - τ₀ ∧ τEff k - τ₀ < T_s) ∧
      (∀ k₁ k₂, |τEff k₁ - τEff k₂| < T_s) ∧
      (∀ k (l : ℕ) (t : ℝ),
        w.s (t - (l : ℝ) * T_s - τ k) = w.s (t - ((l + q k : ℕ) : ℝ) * T_s - τEff k)) := by
  intro q τEff
  have h1 : ∀ k, 0 ≤ τEff k - τ₀ ∧ τEff k - τ₀ < T_s :=
    fun k ↦ (delay_shift_reduction w τ₀ (τ k) (hτ k) 0 0).1
  refine ⟨h1, fun k₁ k₂ ↦ abs_lt.mpr ⟨?_, ?_⟩,
    fun k l t ↦ (delay_shift_reduction w τ₀ (τ k) (hτ k) l t).2⟩
  · linarith [(h1 k₁).1, (h1 k₂).2]
  · linarith [(h1 k₁).2, (h1 k₂).1]

/-- Guard-interval separation: when `∀ k₁ k₂, |τ k₁ - τ k₂| < T_GI`, any data symbol starting at
`t ≥ L_p * T_s + T_GI + τ k'` vanishes throughout every pilot matched-filter window
`[l * T_s + τ k, (l + 1) * T_s + τ k]` (`l < L_p`). -/
theorem guardInterval_disjoint_pilot_windows {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) (T_GI : ℝ)
    (hGI : ∀ k₁ k₂, |τ k₁ - τ k₂| < T_GI) (k k' : Fin K) {l : ℕ} (hl : l < L_p)
    {t u : ℝ} (ht : (L_p : ℝ) * T_s + T_GI + τ k' ≤ t)
    (hu : u ∈ Set.Icc ((l : ℝ) * T_s + τ k) (((l : ℝ) + 1) * T_s + τ k)) :
    w.s (u - t) = 0 := by
  have hT : 0 < T_s := w.period_pos
  have hl_le : (l : ℝ) + 1 ≤ (L_p : ℝ) := by exact_mod_cast hl
  have hτ_lt : τ k - τ k' < T_GI := (abs_lt.mp (hGI k k')).2
  have hu_le : u ≤ (L_p : ℝ) * T_s + τ k := by
    have hmul : ((l : ℝ) + 1) * T_s ≤ (L_p : ℝ) * T_s :=
      mul_le_mul_of_nonneg_right hl_le hT.le
    linarith [hu.2]
  exact w.s_eq_zero_of_lt (by linarith)

/-- Specialization of `guardInterval_disjoint_pilot_windows` at the start
`L_p * T_s + T_GI + τ k'` of user `k'`'s payload data transmission. -/
theorem guardInterval_disjoint_pilot_windows_start {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) (T_GI : ℝ)
    (hGI : ∀ k₁ k₂, |τ k₁ - τ k₂| < T_GI) (k k' : Fin K) {l : ℕ} (hl : l < L_p)
    {u : ℝ} (hu : u ∈ Set.Icc ((l : ℝ) * T_s + τ k) (((l : ℝ) + 1) * T_s + τ k)) :
    w.s (u - ((L_p : ℝ) * T_s + T_GI + τ k')) = 0 :=
  guardInterval_disjoint_pilot_windows w τ T_GI hGI k k' hl le_rfl hu

/-- Exact vanishing of the `k`-th matched-filter sample on the `l_d`-th payload data pulse of
user `k'` for every pilot index `l < L_p` when `∀ k₁ k₂, |τ k₁ - τ k₂| < T_GI`
(Section II-A, line 124). -/
theorem guardInterval_disjoint_data_integral {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (τ : Fin K → ℝ) (T_GI : ℝ)
    (hGI : ∀ k₁ k₂, |τ k₁ - τ k₂| < T_GI) (k k' : Fin K) {l : ℕ} (hl : l < L_p)
    (l_d : ℕ) (d : ℂ) :
    matchedFilterSample w (τ k) l
      (fun t ↦ d * (w.s (t - ((L_p + l_d : ℕ) : ℝ) * T_s - T_GI - τ k') : ℂ)) = 0 := by
  rw [matchedFilterSample_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
  have ht : (L_p : ℝ) * T_s + T_GI + τ k' ≤ ((L_p + l_d : ℕ) : ℝ) * T_s + T_GI + τ k' := by
    push_cast
    nlinarith [w.period_pos]
  have hsub : u - ((L_p + l_d : ℕ) : ℝ) * T_s - T_GI - τ k' =
      u - (((L_p + l_d : ℕ) : ℝ) * T_s + T_GI + τ k') := by ring
  rw [hsub, guardInterval_disjoint_pilot_windows w τ T_GI hGI k k' hl ht hu]
  simp

/-! ### Stacked global linear mixing model -/

/-- Stacked `(K × L_p) × K` effective pilot matrix `P̄ = [P̄_1^T, ..., P̄_K^T]^T` (Eq. 36). -/
noncomputable def stackedPilotMatrix {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) :
    Matrix (Fin K × Fin L_p) (Fin K) ℂ :=
  Matrix.of fun kl k' ↦ effPilot w p τ kl.1 k' kl.2

/-- Unfolding lemma for `stackedPilotMatrix`. -/
theorem stackedPilotMatrix_def {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) :
    stackedPilotMatrix w p τ = Matrix.of fun kl k' ↦ effPilot w p τ kl.1 k' kl.2 :=
  rfl

/-- Entrywise evaluation of `stackedPilotMatrix`. -/
@[simp]
theorem stackedPilotMatrix_apply {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) (kl : Fin K × Fin L_p) (k' : Fin K) :
    stackedPilotMatrix w p τ kl k' = effPilot w p τ kl.1 k' kl.2 :=
  rfl

/-- Stacked `(K × L_p) × M` block matrix assembling per-antenna, per-filter vectors `X m k l`
into a global matrix (Eq. 36). -/
def stackedBlockMatrix {K M L_p : ℕ} (X : Fin M → Fin K → Fin L_p → ℂ) :
    Matrix (Fin K × Fin L_p) (Fin M) ℂ :=
  Matrix.of fun kl m ↦ X m kl.1 kl.2

/-- Unfolding lemma for `stackedBlockMatrix`. -/
theorem stackedBlockMatrix_def {K M L_p : ℕ} (X : Fin M → Fin K → Fin L_p → ℂ) :
    stackedBlockMatrix X = Matrix.of fun kl m ↦ X m kl.1 kl.2 :=
  rfl

/-- Entrywise evaluation of `stackedBlockMatrix`. -/
@[simp]
theorem stackedBlockMatrix_apply {K M L_p : ℕ} (X : Fin M → Fin K → Fin L_p → ℂ)
    (kl : Fin K × Fin L_p) (m : Fin M) :
    stackedBlockMatrix X kl m = X m kl.1 kl.2 :=
  rfl

/-- Equivalence between the global stacked linear mixing model `Ȳ = P̄ H + N̄` (Eq. 36) and
the per-antenna, per-matched-filter vector equations `y^m_k = P̄_k h^m + n^m_k` (Eq. 6). -/
theorem stackedLinearModel_eq_iff {K M L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ)
    (Y N : Fin M → Fin K → Fin L_p → ℂ) (H : Matrix (Fin K) (Fin M) ℂ) :
    stackedBlockMatrix Y = stackedPilotMatrix w p τ * H + stackedBlockMatrix N ↔
      ∀ m k, Matrix.of (fun l (_ : Unit) ↦ Y m k l) =
        effPilotMatrix w p τ k * Matrix.of (fun k' (_ : Unit) ↦ H k' m) +
          Matrix.of (fun l (_ : Unit) ↦ N m k l) := by
  constructor
  · intro h m k
    ext l u
    have hklm := congr_fun (congr_fun h (k, l)) m
    simpa only [Matrix.add_apply, Matrix.mul_apply, stackedBlockMatrix_apply,
      stackedPilotMatrix_apply, Matrix.of_apply, effPilotMatrix_apply] using hklm
  · intro h
    ext kl m
    rcases kl with ⟨k, l⟩
    have hmk := congr_fun (congr_fun (h m k) l) ()
    simpa only [Matrix.add_apply, Matrix.mul_apply, stackedBlockMatrix_apply,
      stackedPilotMatrix_apply, Matrix.of_apply, effPilotMatrix_apply] using hmk

/-- Stacked linear mixing identity for noiseless matched-filter samples with additive noise:
assembling `matchedFilterSample w (τ k) l (noiselessSignal w α (g m) p τ) + N m k l` across all
antennas `m`, matched filters `k`, and pilot indices `l` yields `Ȳ = P̄ H + N̄` (Eq. 36) with
effective channel matrix `H_{k',m} = effChannelGain (α k') (g m k')`. -/
theorem stackedBlockMatrix_matchedFilterSample_eq {K M L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (α : Fin K → Bool) (g : Fin M → Fin K → ℂ)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ)
    (hmono : Monotone τ) (hspread : ∀ k₁ k₂, |τ k₁ - τ k₂| < T_s)
    (N : Fin M → Fin K → Fin L_p → ℂ) :
    stackedBlockMatrix (fun m k l ↦
        matchedFilterSample w (τ k) l (noiselessSignal w α (g m) p τ) + N m k l) =
      stackedPilotMatrix w p τ *
        Matrix.of (fun k' m ↦ effChannelGain (α k') (g m k')) +
      stackedBlockMatrix N := by
  rw [stackedLinearModel_eq_iff]
  intro m k
  ext l u
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, effPilotMatrix_apply]
  rw [matchedFilterSample_noiselessSignal_eq w α (g m) p τ hmono hspread k l]
  simp only [mul_comm]

/-- Unconditional non-degenerate concrete witness (`K = 3`, `M = 2`, `L_p = 4`, `T_s = 1`,
`rectWaveform 1 one_pos`, `τ = ![0, 1/4, 1/2]`, `T_GI = 3/4`, active/inactive UEs
`α = ![true, false, true]`) verifying strict delay monotonicity, symbol-period and
guard-interval spread bounds, and `stackedBlockMatrix_matchedFilterSample_eq`. -/
theorem matchedFilter_concrete_witness :
    let w := rectWaveform 1 one_pos
    let τ : Fin 3 → ℝ := ![0, 1 / 4, 1 / 2]
    let T_GI : ℝ := 3 / 4
    let α : Fin 3 → Bool := ![true, false, true]
    let g : Fin 2 → Fin 3 → ℂ := fun m k ↦ ((m : ℂ) + 1) * ((k : ℂ) + 1)
    let p : Fin 3 → Fin 4 → ℂ := fun k l ↦ ((k : ℂ) + 1) + Complex.I * ((l : ℂ) + 1)
    let N : Fin 2 → Fin 3 → Fin 4 → ℂ := fun m k l ↦ ((m : ℂ) + (k : ℂ) + (l : ℂ)) / 10
    StrictMono τ ∧
      (∀ k₁ k₂ : Fin 3, |τ k₁ - τ k₂| < 1) ∧
      (∀ k₁ k₂ : Fin 3, |τ k₁ - τ k₂| < T_GI) ∧
      stackedBlockMatrix (fun m k l ↦
          matchedFilterSample w (τ k) l (noiselessSignal w α (g m) p τ) + N m k l) =
        stackedPilotMatrix w p τ *
          Matrix.of (fun k' m ↦ effChannelGain (α k') (g m k')) +
        stackedBlockMatrix N := by
  intro w τ T_GI α g p N
  have hmono : StrictMono τ := fun i j hij ↦ by
    (fin_cases i <;> fin_cases j <;> simp_all [τ]); norm_num
  have hspread : ∀ k₁ k₂ : Fin 3, |τ k₁ - τ k₂| < 1 := fun k₁ k₂ ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> simp [τ] <;> norm_num
  have hGI : ∀ k₁ k₂ : Fin 3, |τ k₁ - τ k₂| < T_GI := fun k₁ k₂ ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> simp [τ, T_GI] <;> norm_num
  exact ⟨hmono, hspread, hGI,
    stackedBlockMatrix_matchedFilterSample_eq w α g p τ hmono.monotone hspread N⟩

end Papers.arxiv_2305_09954
