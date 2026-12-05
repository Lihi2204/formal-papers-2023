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

public import Papers.arxiv_2305_09954.MatchedFilter

import Mathlib.MeasureTheory.Group.Integral

/-!
# Matched-Filter Receiver Model Under Imperfect Delay Information (`arXiv:2305.09954`)

Formalizes the imperfect transmission delay model (`\eqref{time_rcv_actual}`,
`\eqref{digital_rcv_Imp}`), the four-regime cross-user interference decomposition
$\tilde{\Theta}^m_k(l)$, its exact reduction to
$\sum_{k' \neq k} h^m_{k'} \bar{p}^l_{k,k'}$ under zero neighbor delay error, and the equivalent
noise decomposition from Section III-F of Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying Li, Guanghui
Song, and Chongwen Huang, *"Asynchronous Grant-Free Random Access: Receiver Design with Partially
Uni-Directional Message Passing and Interference Suppression Analysis"*, `arXiv:2305.09954v1`
(`WCL.tex`, CC0 1.0).

## Main declarations

* `Papers.arxiv_2305_09954.delayError`, `Papers.arxiv_2305_09954.delaySign`: delay estimation
  error $\tilde{\tau}^{\mathrm{err}}_k = \tilde{\tau}_k - \tau_k$ and three-valued sign function.
* `Papers.arxiv_2305_09954.imperfectSelfPilot`,
  `Papers.arxiv_2305_09954.imperfectCrossPilot`,
  `Papers.arxiv_2305_09954.imperfectInterference`,
  `Papers.arxiv_2305_09954.imperfectEquivNoise`: self-user attenuated/ISI pilot term, four-regime
  cross-user interference kernel, aggregate cross-user interference $\tilde{\Theta}^m_k(l)$, and
  equivalent noise $\tilde{w}^m_k(l)$ (Eq. `\eqref{digital_rcv_Imp}`).
* `Papers.arxiv_2305_09954.selfUserSample_eq_imperfectSelfPilot`,
  `Papers.arxiv_2305_09954.crossUserSample_eq_imperfectCrossPilot`: exact self-user and
  four-regime cross-user matched-filter inner sum identities for $|\tilde{\tau}^{\mathrm{err}}_k| <
  T_s$ and $\tilde{\tau}_{k'} - \tau_k \in (-2 T_s, 2 T_s]$.
* `Papers.arxiv_2305_09954.matchedFilterSample_imperfectDelay_eq`,
  `Papers.arxiv_2305_09954.matchedFilterSample_imperfectDelay_four_sums`,
  `Papers.arxiv_2305_09954.matchedFilterSample_imperfectDelay_model_eq`: exact evaluation of the
  mismatched matched-filter sample for $|\tilde{\tau}^{\mathrm{err}}_k| \le T_s / 2$ (Eqs.
  `\eqref{digital_rcv_Imp}` `(e)`, `(f)`, `(g)`).
* `Papers.arxiv_2305_09954.imperfectInterference_zero_err_eq`: exact reduction
  $\tilde{\Theta}^m_k(l) = \sum_{k' \neq k} h^m_{k'} \bar{p}^l_{k,k'}$ when neighbor delay errors
  vanish.

## Source correspondence

* `WCL.tex` (`arXiv:2305.09954v1`):
  * Section III-F (`\label{nonidealTA}`, lines 529–555):
    * Eq. `\eqref{time_rcv_actual}`, `\eqref{digital_rcv_Imp}` `(e)`–`(g)` (lines 533–555):
      `delayError`, `delaySign`, `imperfectSelfPilot`, `imperfectCrossPilot`,
      `imperfectInterference`, `imperfectEquivNoise`, `selfUserSample_eq_imperfectSelfPilot`,
      `crossUserSample_eq_imperfectCrossPilot`, `matchedFilterSample_imperfectDelay_eq`,
      `matchedFilterSample_imperfectDelay_four_sums`, `imperfectInterference_zero_err_eq`,
      `matchedFilterSample_imperfectDelay_model_eq`.

## Formalization Notes

None (uses `effPilot` from `MatchedFilter.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2305_09954

open MeasureTheory
open scoped BigOperators ComplexOrder

/-! ### 1. Delay Error, Sign Function, and Imperfect-Delay Kernel -/

/-- Transmission delay estimation error $\tilde{\tau}^{\mathrm{err}}_k = \tilde{\tau}_k - \tau_k$.
-/
def delayError {K : ℕ} (τActual τ : Fin K → ℝ) (k : Fin K) : ℝ :=
  τActual k - τ k

/-- Definitional unfolding of `delayError`. -/
theorem delayError_def {K : ℕ} (τActual τ : Fin K → ℝ) (k : Fin K) :
    delayError τActual τ k = τActual k - τ k :=
  rfl

/-- Three-valued sign function `sign(x) ∈ {-1, 0, 1}` for `x < 0`, `x = 0`, and `x > 0`. -/
noncomputable def delaySign (x : ℝ) : ℤ :=
  if x < 0 then -1 else if 0 < x then 1 else 0

/-- Definitional unfolding of `delaySign`. -/
theorem delaySign_def (x : ℝ) :
    delaySign x = if x < 0 then -1 else if 0 < x then 1 else 0 :=
  rfl

/-- `delaySign` evaluates to `-1` on negative reals. -/
@[simp]
theorem delaySign_of_neg {x : ℝ} (hx : x < 0) : delaySign x = -1 := by
  rw [delaySign_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))]

/-- `delaySign` evaluates to `0` at `0`. -/
@[simp]
theorem delaySign_zero : delaySign 0 = 0 := by
  rw [delaySign_def]
  simp

/-- `delaySign` evaluates to `1` on positive reals. -/
@[simp]
theorem delaySign_of_pos {x : ℝ} (hx : 0 < x) : delaySign x = 1 := by
  rw [delaySign_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_asymm hx h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))]

/-- Self-user effective pilot contribution under delay mismatch `τErr = τActual k - τ k`:
`p^l_k ρ_{|τErr|} + p^{l - sign(τErr)}_k ρ_{T_s - |τErr|}` (Eq. `\eqref{digital_rcv_Imp}` `(e)`).
-/
noncomputable def imperfectSelfPilot {L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin L_p → ℂ) (τErr : ℝ) (l : Fin L_p) : ℂ :=
  p l * (w.autocorr |τErr| : ℂ) +
    pilotExt p ((l : ℤ) - delaySign τErr) * (w.autocorr (T_s - |τErr|) : ℂ)

/-- Definitional unfolding of `imperfectSelfPilot`. -/
theorem imperfectSelfPilot_def {L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin L_p → ℂ) (τErr : ℝ) (l : Fin L_p) :
    imperfectSelfPilot w p τErr l =
      p l * (w.autocorr |τErr| : ℂ) +
        pilotExt p ((l : ℤ) - delaySign τErr) * (w.autocorr (T_s - |τErr|) : ℂ) :=
  rfl

/-- At zero delay error `τErr = 0`, `imperfectSelfPilot` reduces to the unattenuated `p l`. -/
@[simp]
theorem imperfectSelfPilot_zero {L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin L_p → ℂ) (l : Fin L_p) :
    imperfectSelfPilot w p 0 l = p l := by
  rw [imperfectSelfPilot_def, abs_zero, sub_zero, w.autocorr_zero, w.autocorr_period]
  simp

/-- Four-regime cross-user effective pilot kernel for `k' ≠ k` under relative delay mismatch
`Δ = τActual k' - τ k ∈ (-2 T_s, 2 T_s]` (Eq. `\eqref{digital_rcv_Imp}` `(e)`). -/
noncomputable def imperfectCrossPilot {L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin L_p → ℂ) (Δ : ℝ) (l : Fin L_p) : ℂ :=
  if T_s < Δ ∧ Δ ≤ 2 * T_s then
    pilotExt p ((l : ℤ) - 2) * (w.autocorr (2 * T_s - Δ) : ℂ) +
      pilotExt p ((l : ℤ) - 1) * (w.autocorr (Δ - T_s) : ℂ)
  else if 0 < Δ ∧ Δ ≤ T_s then
    pilotExt p ((l : ℤ) - 1) * (w.autocorr (T_s - Δ) : ℂ) +
      pilotExt p (l : ℤ) * (w.autocorr Δ : ℂ)
  else if -T_s < Δ ∧ Δ ≤ 0 then
    pilotExt p (l : ℤ) * (w.autocorr (-Δ) : ℂ) +
      pilotExt p ((l : ℤ) + 1) * (w.autocorr (T_s + Δ) : ℂ)
  else if -2 * T_s < Δ ∧ Δ ≤ -T_s then
    pilotExt p ((l : ℤ) + 1) * (w.autocorr (-Δ - T_s) : ℂ) +
      pilotExt p ((l : ℤ) + 2) * (w.autocorr (2 * T_s + Δ) : ℂ)
  else 0

/-- Definitional unfolding of `imperfectCrossPilot`. -/
theorem imperfectCrossPilot_def {L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin L_p → ℂ) (Δ : ℝ) (l : Fin L_p) :
    imperfectCrossPilot w p Δ l =
      if T_s < Δ ∧ Δ ≤ 2 * T_s then
        pilotExt p ((l : ℤ) - 2) * (w.autocorr (2 * T_s - Δ) : ℂ) +
          pilotExt p ((l : ℤ) - 1) * (w.autocorr (Δ - T_s) : ℂ)
      else if 0 < Δ ∧ Δ ≤ T_s then
        pilotExt p ((l : ℤ) - 1) * (w.autocorr (T_s - Δ) : ℂ) +
          pilotExt p (l : ℤ) * (w.autocorr Δ : ℂ)
      else if -T_s < Δ ∧ Δ ≤ 0 then
        pilotExt p (l : ℤ) * (w.autocorr (-Δ) : ℂ) +
          pilotExt p ((l : ℤ) + 1) * (w.autocorr (T_s + Δ) : ℂ)
      else if -2 * T_s < Δ ∧ Δ ≤ -T_s then
        pilotExt p ((l : ℤ) + 1) * (w.autocorr (-Δ - T_s) : ℂ) +
          pilotExt p ((l : ℤ) + 2) * (w.autocorr (2 * T_s + Δ) : ℂ)
      else 0 :=
  rfl

/-- Aggregate multi-user interference term $\tilde{\Theta}^m_k(l)$ across `k' ≠ k` in
Eq. `\eqref{digital_rcv_Imp}` `(f)`. -/
noncomputable def imperfectInterference {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (α : Fin K → Bool) (g : Fin K → ℂ) (p : Fin K → Fin L_p → ℂ)
    (τ τActual : Fin K → ℝ) (k : Fin K) (l : Fin L_p) : ℂ :=
  ∑ k' ∈ Finset.univ.erase k,
    effChannelGain (α k') (g k') * imperfectCrossPilot w (p k') (τActual k' - τ k) l

/-- Definitional unfolding of `imperfectInterference`. -/
theorem imperfectInterference_def {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (α : Fin K → Bool) (g : Fin K → ℂ) (p : Fin K → Fin L_p → ℂ)
    (τ τActual : Fin K → ℝ) (k : Fin K) (l : Fin L_p) :
    imperfectInterference w α g p τ τActual k l =
      ∑ k' ∈ Finset.univ.erase k,
        effChannelGain (α k') (g k') * imperfectCrossPilot w (p k') (τActual k' - τ k) l :=
  rfl

/-- Equivalent noise term $\tilde{w}^m_k(l)$ collecting self-ISI, AWGN, and cross-user delay
mismatch residual in Eq. `\eqref{digital_rcv_Imp}` `(g)`. -/
noncomputable def imperfectEquivNoise {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (α : Fin K → Bool) (g : Fin K → ℂ) (p : Fin K → Fin L_p → ℂ)
    (τ τActual : Fin K → ℝ) (n : ℂ) (k : Fin K) (l : Fin L_p) : ℂ :=
  effChannelGain (α k) (g k) *
      (pilotExt (p k) ((l : ℤ) - delaySign (τActual k - τ k)) *
        (w.autocorr (T_s - |τActual k - τ k|) : ℂ)) +
    n +
    (imperfectInterference w α g p τ τActual k l -
      ∑ k' ∈ Finset.univ.erase k, effChannelGain (α k') (g k') * effPilot w p τ k k' l)

/-- Definitional unfolding of `imperfectEquivNoise`. -/
theorem imperfectEquivNoise_def {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (α : Fin K → Bool) (g : Fin K → ℂ) (p : Fin K → Fin L_p → ℂ)
    (τ τActual : Fin K → ℝ) (n : ℂ) (k : Fin K) (l : Fin L_p) :
    imperfectEquivNoise w α g p τ τActual n k l =
      effChannelGain (α k) (g k) *
          (pilotExt (p k) ((l : ℤ) - delaySign (τActual k - τ k)) *
            (w.autocorr (T_s - |τActual k - τ k|) : ℂ)) +
        n +
        (imperfectInterference w α g p τ τActual k l -
          ∑ k' ∈ Finset.univ.erase k, effChannelGain (α k') (g k') * effPilot w p τ k k' l) :=
  rfl

/-! ### 2. Matched-Filter Expansion Under Delay Mismatch -/

private lemma integrable_pulse_sq_imp {T_s : ℝ} (w : PulseWaveform T_s) :
    Integrable (fun t ↦ (w.s t) ^ 2) := by
  by_contra h
  have hz := integral_undef h
  rw [w.integral_sq_univ] at hz
  exact one_ne_zero hz

private lemma integrable_pulse_mul_pulse_imp {T_s : ℝ} (w : PulseWaveform T_s) (a b : ℝ) :
    Integrable (fun t ↦ w.s (t - a) * w.s (t - b)) := by
  have ha : Integrable (fun t ↦ (w.s (t - a)) ^ 2) :=
    (measurePreserving_sub_right volume a).integrable_comp_emb
      (MeasurableEquiv.subRight a).measurableEmbedding |>.mpr (integrable_pulse_sq_imp w)
  have hb : Integrable (fun t ↦ (w.s (t - b)) ^ 2) :=
    (measurePreserving_sub_right volume b).integrable_comp_emb
      (MeasurableEquiv.subRight b).measurableEmbedding |>.mpr (integrable_pulse_sq_imp w)
  have hdom : Integrable (fun t ↦ ((w.s (t - a)) ^ 2 + (w.s (t - b)) ^ 2) / 2) :=
    (ha.add hb).div_const 2
  refine Integrable.mono' hdom
    ((w.measurable.comp (measurable_id.sub_const a)).mul
      (w.measurable.comp (measurable_id.sub_const b))).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;>
    nlinarith [sq_nonneg (w.s (t - a) - w.s (t - b)), sq_nonneg (w.s (t - a) + w.s (t - b))]

private lemma setIntegral_pulse_mul_pulse_imp {T_s : ℝ} (w : PulseWaveform T_s) (a b : ℝ) :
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

private lemma autocorr_int_mul_period_add_imp {T_s : ℝ} (w : PulseWaveform T_s)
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
        have hnonpos : (m : ℝ) * T_s + δ ≤ 0 := by linarith
        rw [abs_of_nonpos hnonpos]
        linarith
      · have hmge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        have hge : T_s ≤ (m : ℝ) * T_s + δ := by nlinarith
        exact hge.trans (le_abs_self _)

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
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ l₀))),
      pilotExt_def]
    split_ifs
    rfl
  · rw [pilotExt_def]
    rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hs h)), zero_mul]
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

private lemma sum_shift_window {L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (q : Fin L_p → ℂ) (l : Fin L_p) (s : ℤ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδT : δ < T_s) :
    (∑ l' : Fin L_p, q l' *
      (w.autocorr ((((l : ℤ) - (l' : ℤ) + s : ℤ) : ℝ) * T_s + δ) : ℂ)) =
      pilotExt q ((l : ℤ) + s) * (w.autocorr δ : ℂ) +
        pilotExt q ((l : ℤ) + s + 1) * (w.autocorr (T_s - δ) : ℂ) := by
  have hcongr : (∑ l' : Fin L_p, q l' *
      (w.autocorr ((((l : ℤ) - (l' : ℤ) + s : ℤ) : ℝ) * T_s + δ) : ℂ)) =
      ∑ l' : Fin L_p, q l' *
        ((if (l' : ℤ) = (l : ℤ) + s then (w.autocorr δ : ℂ) else 0) +
          (if (l' : ℤ) = (l : ℤ) + s + 1 then (w.autocorr (T_s - δ) : ℂ) else 0)) := by
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [autocorr_int_mul_period_add_imp w ((l : ℤ) - (l' : ℤ) + s) hδ0 hδT]
    by_cases ha : (l : ℤ) - (l' : ℤ) + s = 0
    · have h1 : (l' : ℤ) = (l : ℤ) + s := by omega
      have h2 : (l' : ℤ) ≠ (l : ℤ) + s + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ha)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)), add_zero]
    · by_cases hb : (l : ℤ) - (l' : ℤ) + s = -1
      · have h1 : (l' : ℤ) ≠ (l : ℤ) + s := by omega
        have h2 : (l' : ℤ) = (l : ℤ) + s + 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ha h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hb)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2)), zero_add]
      · have h1 : (l' : ℤ) ≠ (l : ℤ) + s := by omega
        have h2 : (l' : ℤ) ≠ (l : ℤ) + s + 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ha h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hb h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)), Complex.ofReal_zero, add_zero]
  rw [hcongr, sum_fin_shift_add]

private lemma sum_shift_window_real {L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (q : Fin L_p → ℂ) (l : Fin L_p) (s : ℤ) (δ : ℝ) {Δ' : ℝ}
    (hδ0 : 0 ≤ δ) (hδT : δ < T_s) (hΔ' : Δ' = (s : ℝ) * T_s + δ) :
    (∑ l' : Fin L_p, q l' *
      (w.autocorr (((l : ℝ) - (l' : ℝ)) * T_s + Δ') : ℂ)) =
      pilotExt q ((l : ℤ) + s) * (w.autocorr δ : ℂ) +
        pilotExt q ((l : ℤ) + s + 1) * (w.autocorr (T_s - δ) : ℂ) := by
  have hcongr : (∑ l' : Fin L_p, q l' *
      (w.autocorr (((l : ℝ) - (l' : ℝ)) * T_s + Δ') : ℂ)) =
      ∑ l' : Fin L_p, q l' *
        (w.autocorr ((((l : ℤ) - (l' : ℤ) + s : ℤ) : ℝ) * T_s + δ) : ℂ) := by
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    congr 3; rw [hΔ']; push_cast; ring
  rw [hcongr, sum_shift_window w q l s hδ0 hδT]

/-- Exact self-user matched-filter inner sum for **all** delay errors satisfying
`|τActual k - τ k| < T_s` (extending Eq. `\eqref{digital_rcv_Imp}` `(e)` beyond `T_s / 2`). -/
theorem selfUserSample_eq_imperfectSelfPilot {L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (q : Fin L_p → ℂ) (τ_k τActual_k : ℝ) (herr : |τActual_k - τ_k| < T_s) (l : Fin L_p) :
    (∑ l' : Fin L_p, q l' *
      (w.autocorr (((l : ℝ) - (l' : ℝ)) * T_s + (τ_k - τActual_k)) : ℂ)) =
      imperfectSelfPilot w q (τActual_k - τ_k) l := by
  set τErr := τActual_k - τ_k
  rw [imperfectSelfPilot_def]
  rcases lt_trichotomy τErr 0 with hneg | hzero | hpos
  · have hδ0 : 0 ≤ -τErr := (neg_pos.mpr hneg).le
    have hδT : -τErr < T_s := by rwa [abs_of_neg hneg] at herr
    rw [sum_shift_window_real w q l 0 (-τErr) hδ0 hδT (by push_cast [τErr]; ring),
      delaySign_of_neg hneg, abs_of_neg hneg, add_zero, sub_neg_eq_add, pilotExt_natCast q l.isLt,
      show (l : ℤ) + 1 = (l : ℤ) - -1 by ring, add_comm]
  · rw [sum_shift_window_real w q l 0 0 le_rfl w.period_pos
        (by dsimp [τErr] at hzero; push_cast; linarith),
      hzero, abs_zero, delaySign_zero, sub_zero, sub_zero, add_zero, w.autocorr_zero,
      w.autocorr_period, pilotExt_natCast q l.isLt]
    simp
  · have hδ0 : 0 ≤ T_s - τErr := by rw [abs_of_pos hpos] at herr; linarith
    have hδT : T_s - τErr < T_s := by linarith
    rw [sum_shift_window_real w q l (-1) (T_s - τErr) hδ0 hδT (by push_cast [τErr]; ring),
      delaySign_of_pos hpos, abs_of_pos hpos, show T_s - (T_s - τErr) = τErr by ring,
      show (l : ℤ) + (-1) + 1 = (l : ℤ) by ring, pilotExt_natCast q l.isLt,
      sub_eq_add_neg (l : ℤ) 1, add_comm]

/-- Exact four-regime cross-user matched-filter inner sum for relative delay differences
`τActual k' - τ k ∈ (-2 T_s, 2 T_s]` (Eq. `\eqref{digital_rcv_Imp}` `(e)`). -/
theorem crossUserSample_eq_imperfectCrossPilot {L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (q : Fin L_p → ℂ) (τ_k τActual_k' : ℝ)
    (hlo : -2 * T_s < τActual_k' - τ_k) (hhi : τActual_k' - τ_k ≤ 2 * T_s)
    (l : Fin L_p) :
    (∑ l' : Fin L_p, q l' *
      (w.autocorr (((l : ℝ) - (l' : ℝ)) * T_s + (τ_k - τActual_k')) : ℂ)) =
      imperfectCrossPilot w q (τActual_k' - τ_k) l := by
  set Δ := τActual_k' - τ_k
  rw [imperfectCrossPilot_def]
  by_cases h1 : T_s < Δ ∧ Δ ≤ 2 * T_s
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)),
      sum_shift_window_real w q l (-2) (2 * T_s - Δ) (by linarith [h1.2]) (by linarith [h1.1])
        (by push_cast [Δ]; ring),
      show T_s - (2 * T_s - Δ) = Δ - T_s by ring,
      show (l : ℤ) + (-2) = (l : ℤ) - 2 by ring,
      show (l : ℤ) - 2 + 1 = (l : ℤ) - 1 by ring]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]
    by_cases h2 : 0 < Δ ∧ Δ ≤ T_s
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2)),
        sum_shift_window_real w q l (-1) (T_s - Δ) (by linarith [h2.2]) (by linarith [h2.1])
          (by push_cast [Δ]; ring),
        show T_s - (T_s - Δ) = Δ by ring,
        show (l : ℤ) + (-1) = (l : ℤ) - 1 by ring,
        show (l : ℤ) - 1 + 1 = (l : ℤ) by ring]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h))]
      by_cases h3 : -T_s < Δ ∧ Δ ≤ 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h3)),
          sum_shift_window_real w q l 0 (-Δ) (by linarith [h3.2]) (by linarith [h3.1])
            (by push_cast [Δ]; ring),
          show T_s - (-Δ) = T_s + Δ by ring, add_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h3 h))]
        have h4 : -2 * T_s < Δ ∧ Δ ≤ -T_s := by
          refine ⟨hlo, ?_⟩
          by_contra hgt
          push Not at hgt
          rcases le_or_gt Δ 0 with hle0 | hgt0
          · exact h3 ⟨hgt, hle0⟩
          · rcases le_or_gt Δ T_s with hleT | hgtT
            · exact h2 ⟨hgt0, hleT⟩
            · exact h1 ⟨hgtT, hhi⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h4)),
          sum_shift_window_real w q l 1 (-Δ - T_s) (by linarith [h4.2]) (by linarith [h4.1])
            (by push_cast [Δ]; ring),
          show T_s - (-Δ - T_s) = 2 * T_s + Δ by ring,
          show (l : ℤ) + 1 + 1 = (l : ℤ) + 2 by ring]

private lemma matchedFilterSample_noiselessSignal_imperfect_sum {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (α : Fin K → Bool) (g : Fin K → ℂ)
    (p : Fin K → Fin L_p → ℂ) (τ τActual : Fin K → ℝ) (k : Fin K) (l : Fin L_p) :
    matchedFilterSample w (τ k) l (noiselessSignal w α g p τActual) =
      ∑ k' : Fin K, effChannelGain (α k') (g k') *
        (∑ l' : Fin L_p, p k' l' *
          (w.autocorr (((l : ℝ) - (l' : ℝ)) * T_s + (τ k - τActual k')) : ℂ)) := by
  rw [matchedFilterSample_def]
  set S : Set ℝ := Set.Icc ((l : ℝ) * T_s + τ k) (((l : ℝ) + 1) * T_s + τ k)
  have hint : ∀ k' : Fin K, ∀ l' : Fin L_p,
      IntegrableOn (fun t : ℝ ↦ (effChannelGain (α k') (g k') * p k' l') *
        ((w.s (t - (l' : ℝ) * T_s - τActual k') * w.s (t - (l : ℝ) * T_s - τ k) : ℝ) : ℂ)) S := by
    intro k' l'
    have hsub : (fun t : ℝ ↦ (effChannelGain (α k') (g k') * p k' l') *
        ((w.s (t - (l' : ℝ) * T_s - τActual k') * w.s (t - (l : ℝ) * T_s - τ k) : ℝ) : ℂ)) =
        fun t : ℝ ↦ (effChannelGain (α k') (g k') * p k' l') *
          ((w.s (t - ((l' : ℝ) * T_s + τActual k')) *
            w.s (t - ((l : ℝ) * T_s + τ k)) : ℝ) : ℂ) := by
      ext t; simp only [sub_add_eq_sub_sub]
    rw [hsub]
    exact (integrable_pulse_mul_pulse_imp w
      ((l' : ℝ) * T_s + τActual k') ((l : ℝ) * T_s + τ k)).integrableOn.ofReal.const_mul _
  have hintegrand : (fun t : ℝ ↦ noiselessSignal w α g p τActual t *
      (w.s (t - (l : ℝ) * T_s - τ k) : ℂ)) =
      fun t : ℝ ↦ ∑ k' : Fin K, ∑ l' : Fin L_p,
        (effChannelGain (α k') (g k') * p k' l') *
          ((w.s (t - (l' : ℝ) * T_s - τActual k') * w.s (t - (l : ℝ) * T_s - τ k) : ℝ) : ℂ) := by
    ext t
    rw [noiselessSignal_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    push_cast; ring
  rw [hintegrand, integral_finsetSum Finset.univ
    (fun k' _ ↦ integrable_finsetSum Finset.univ (fun l' _ ↦ hint k' l'))]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun l' _ ↦ hint k' l'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [integral_const_mul, integral_complex_ofReal]
  have hS : S = Set.Icc ((l : ℝ) * T_s + τ k) (T_s + ((l : ℝ) * T_s + τ k)) := by
    dsimp only [S]; congr 1; ring
  have hsub : (fun t : ℝ ↦
      w.s (t - (l' : ℝ) * T_s - τActual k') * w.s (t - (l : ℝ) * T_s - τ k)) =
      fun t : ℝ ↦ w.s (t - ((l' : ℝ) * T_s + τActual k')) *
        w.s (t - ((l : ℝ) * T_s + τ k)) := by
    ext t; ring_nf
  rw [hS, hsub, setIntegral_pulse_mul_pulse_imp]
  have hdiff : ((l : ℝ) * T_s + τ k) - ((l' : ℝ) * T_s + τActual k') =
      ((l : ℝ) - (l' : ℝ)) * T_s + (τ k - τActual k') := by
    ring
  rw [hdiff, mul_assoc]

/-- Exact matched-filter sample decomposition under imperfect delay information
(`\eqref{digital_rcv_Imp}` `(e)` & `(f)`): when pairwise nominal delays satisfy
`|τ k₁ - τ k₂| < T_s` and delay errors satisfy `|τActual k' - τ k'| ≤ T_s / 2`, the matched-filter
output splits into `imperfectSelfPilot` plus `imperfectInterference`. -/
theorem matchedFilterSample_imperfectDelay_eq {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (α : Fin K → Bool) (g : Fin K → ℂ)
    (p : Fin K → Fin L_p → ℂ) (τ τActual : Fin K → ℝ)
    (hspread : ∀ k₁ k₂ : Fin K, |τ k₁ - τ k₂| < T_s)
    (herr : ∀ k' : Fin K, |τActual k' - τ k'| ≤ T_s / 2)
    (k : Fin K) (l : Fin L_p) :
    matchedFilterSample w (τ k) l (noiselessSignal w α g p τActual) =
      effChannelGain (α k) (g k) * imperfectSelfPilot w (p k) (τActual k - τ k) l +
        imperfectInterference w α g p τ τActual k l := by
  have hT : 0 < T_s := w.period_pos
  rw [matchedFilterSample_noiselessSignal_imperfect_sum, imperfectInterference_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  congr 1
  · congr 1
    exact selfUserSample_eq_imperfectSelfPilot w (p k) (τ k) (τActual k)
      (by linarith [herr k]) l
  · refine Finset.sum_congr rfl fun k' _ ↦ ?_
    congr 1
    have h1 := abs_le.mp (herr k')
    have h2 := abs_lt.mp (hspread k' k)
    exact crossUserSample_eq_imperfectCrossPilot w (p k') (τ k) (τActual k')
      (by linarith) (by linarith) l

private lemma imperfectCrossPilot_of_gt_period {L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin L_p → ℂ) {Δ : ℝ} (hlo : T_s < Δ) (hhi : Δ ≤ 2 * T_s) (l : Fin L_p) :
    imperfectCrossPilot w p Δ l =
      pilotExt p ((l : ℤ) - 2) * (w.autocorr (2 * T_s - Δ) : ℂ) +
        pilotExt p ((l : ℤ) - 1) * (w.autocorr (Δ - T_s) : ℂ) := by
  rw [imperfectCrossPilot_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hlo, hhi⟩))]

private lemma imperfectCrossPilot_of_pos_le {L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin L_p → ℂ) {Δ : ℝ} (hlo : 0 < Δ) (hhi : Δ ≤ T_s) (l : Fin L_p) :
    imperfectCrossPilot w p Δ l =
      pilotExt p ((l : ℤ) - 1) * (w.autocorr (T_s - Δ) : ℂ) +
        pilotExt p (l : ℤ) * (w.autocorr Δ : ℂ) := by
  have hn1 : ¬ (T_s < Δ ∧ Δ ≤ 2 * T_s) := fun h ↦ by linarith [h.1, hhi]
  rw [imperfectCrossPilot_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hn1 h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hlo, hhi⟩))]

private lemma imperfectCrossPilot_of_neg_le {L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin L_p → ℂ) {Δ : ℝ} (hlo : -T_s < Δ) (hhi : Δ ≤ 0) (l : Fin L_p) :
    imperfectCrossPilot w p Δ l =
      pilotExt p (l : ℤ) * (w.autocorr (-Δ) : ℂ) +
        pilotExt p ((l : ℤ) + 1) * (w.autocorr (T_s + Δ) : ℂ) := by
  have hT := w.period_pos
  have hn1 : ¬ (T_s < Δ ∧ Δ ≤ 2 * T_s) := fun h ↦ by linarith [h.1]
  have hn2 : ¬ (0 < Δ ∧ Δ ≤ T_s) := fun h ↦ by linarith [h.1]
  rw [imperfectCrossPilot_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hn1 h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hn2 h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hlo, hhi⟩))]

private lemma imperfectCrossPilot_of_le_neg_period {L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin L_p → ℂ) {Δ : ℝ} (hlo : -2 * T_s < Δ) (hhi : Δ ≤ -T_s) (l : Fin L_p) :
    imperfectCrossPilot w p Δ l =
      pilotExt p ((l : ℤ) + 1) * (w.autocorr (-Δ - T_s) : ℂ) +
        pilotExt p ((l : ℤ) + 2) * (w.autocorr (2 * T_s + Δ) : ℂ) := by
  have hT := w.period_pos
  have hn1 : ¬ (T_s < Δ ∧ Δ ≤ 2 * T_s) := fun h ↦ by linarith [h.1]
  have hn2 : ¬ (0 < Δ ∧ Δ ≤ T_s) := fun h ↦ by linarith [h.1]
  have hn3 : ¬ (-T_s < Δ ∧ Δ ≤ 0) := fun h ↦ by linarith [h.1]
  rw [imperfectCrossPilot_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hn1 h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hn2 h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hn3 h)),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hlo, hhi⟩))]

private lemma sum_filter_disjoint_four {ι : Type*} (s : Finset ι)
    (p₁ p₂ p₃ p₄ : ι → Prop)
    [DecidablePred p₁] [DecidablePred p₂] [DecidablePred p₃] [DecidablePred p₄]
    (hpart : ∀ x ∈ s, p₁ x ∨ p₂ x ∨ p₃ x ∨ p₄ x)
    (h12 : ∀ x ∈ s, ¬ (p₁ x ∧ p₂ x))
    (h13 : ∀ x ∈ s, ¬ (p₁ x ∧ p₃ x))
    (h14 : ∀ x ∈ s, ¬ (p₁ x ∧ p₄ x))
    (h23 : ∀ x ∈ s, ¬ (p₂ x ∧ p₃ x))
    (h24 : ∀ x ∈ s, ¬ (p₂ x ∧ p₄ x))
    (h34 : ∀ x ∈ s, ¬ (p₃ x ∧ p₄ x))
    (f : ι → ℂ) :
    (∑ x ∈ s, f x) =
      (∑ x ∈ s.filter p₁, f x) + (∑ x ∈ s.filter p₂, f x) +
        (∑ x ∈ s.filter p₃, f x) + (∑ x ∈ s.filter p₄, f x) := by
  classical
  have hunion : s = s.filter p₁ ∪ (s.filter p₂ ∪ (s.filter p₃ ∪ s.filter p₄)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases hpart x hx with h | h | h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (Or.inl ⟨hx, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hx, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hx, h⟩))
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hd34 : Disjoint (s.filter p₃) (s.filter p₄) := by
    rw [Finset.disjoint_filter]; exact fun x hx a b ↦ h34 x hx ⟨a, b⟩
  have hd234 : Disjoint (s.filter p₂) (s.filter p₃ ∪ s.filter p₄) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_filter, Finset.disjoint_filter]
    exact ⟨fun x hx a b ↦ h23 x hx ⟨a, b⟩, fun x hx a b ↦ h24 x hx ⟨a, b⟩⟩
  have hd1234 : Disjoint (s.filter p₁) (s.filter p₂ ∪ (s.filter p₃ ∪ s.filter p₄)) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right,
      Finset.disjoint_filter, Finset.disjoint_filter, Finset.disjoint_filter]
    exact ⟨fun x hx a b ↦ h12 x hx ⟨a, b⟩,
      ⟨fun x hx a b ↦ h13 x hx ⟨a, b⟩, fun x hx a b ↦ h14 x hx ⟨a, b⟩⟩⟩
  conv_lhs => rw [hunion]
  rw [Finset.sum_union hd1234, Finset.sum_union hd234, Finset.sum_union hd34]
  ring

/-- Explicit four-sum expansion of `imperfectInterference` matching Eq. `\eqref{digital_rcv_Imp}`
`(e)` across the four delay-difference regimes `(T_s, 2T_s]`, `(0, T_s]`, `(-T_s, 0]`, and
`(-2T_s, -T_s]`. -/
theorem matchedFilterSample_imperfectDelay_four_sums {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (α : Fin K → Bool) (g : Fin K → ℂ)
    (p : Fin K → Fin L_p → ℂ) (τ τActual : Fin K → ℝ)
    (hspread : ∀ k₁ k₂ : Fin K, |τ k₁ - τ k₂| < T_s)
    (herr : ∀ k' : Fin K, |τActual k' - τ k'| ≤ T_s / 2)
    (k : Fin K) (l : Fin L_p) :
    let S := Finset.univ.erase k
    matchedFilterSample w (τ k) l (noiselessSignal w α g p τActual) =
      effChannelGain (α k) (g k) *
          (p k l * (w.autocorr |τActual k - τ k| : ℂ) +
            pilotExt (p k) ((l : ℤ) - delaySign (τActual k - τ k)) *
              (w.autocorr (T_s - |τActual k - τ k|) : ℂ)) +
        (∑ k' ∈ S.filter (fun k' ↦ T_s < τActual k' - τ k ∧ τActual k' - τ k ≤ 2 * T_s),
          effChannelGain (α k') (g k') *
            (pilotExt (p k') ((l : ℤ) - 2) * (w.autocorr (2 * T_s + τ k - τActual k') : ℂ) +
              pilotExt (p k') ((l : ℤ) - 1) * (w.autocorr (τActual k' - τ k - T_s) : ℂ))) +
        (∑ k' ∈ S.filter (fun k' ↦ 0 < τActual k' - τ k ∧ τActual k' - τ k ≤ T_s),
          effChannelGain (α k') (g k') *
            (pilotExt (p k') ((l : ℤ) - 1) * (w.autocorr (T_s + τ k - τActual k') : ℂ) +
              pilotExt (p k') (l : ℤ) * (w.autocorr (τActual k' - τ k) : ℂ))) +
        (∑ k' ∈ S.filter (fun k' ↦ 0 ≤ τ k - τActual k' ∧ τ k - τActual k' < T_s),
          effChannelGain (α k') (g k') *
            (pilotExt (p k') (l : ℤ) * (w.autocorr (τ k - τActual k') : ℂ) +
              pilotExt (p k') ((l : ℤ) + 1) * (w.autocorr (T_s + τActual k' - τ k) : ℂ))) +
        (∑ k' ∈ S.filter (fun k' ↦ T_s ≤ τ k - τActual k' ∧ τ k - τActual k' < 2 * T_s),
          effChannelGain (α k') (g k') *
            (pilotExt (p k') ((l : ℤ) + 1) * (w.autocorr (τ k - τActual k' - T_s) : ℂ) +
              pilotExt (p k') ((l : ℤ) + 2) * (w.autocorr (2 * T_s + τActual k' - τ k) : ℂ))) := by
  classical
  have hT : 0 < T_s := w.period_pos
  rw [matchedFilterSample_imperfectDelay_eq w α g p τ τActual hspread herr k l,
    imperfectSelfPilot_def, imperfectInterference_def]
  set S := Finset.univ.erase k
  let p₁ : Fin K → Prop := fun k' ↦ T_s < τActual k' - τ k ∧ τActual k' - τ k ≤ 2 * T_s
  let p₂ : Fin K → Prop := fun k' ↦ 0 < τActual k' - τ k ∧ τActual k' - τ k ≤ T_s
  let p₃ : Fin K → Prop := fun k' ↦ 0 ≤ τ k - τActual k' ∧ τ k - τActual k' < T_s
  let p₄ : Fin K → Prop := fun k' ↦ T_s ≤ τ k - τActual k' ∧ τ k - τActual k' < 2 * T_s
  have hpart : ∀ k' ∈ S, p₁ k' ∨ p₂ k' ∨ p₃ k' ∨ p₄ k' := by
    intro k' _
    have h1 := abs_le.mp (herr k')
    have h2 := abs_lt.mp (hspread k' k)
    dsimp only [p₁, p₂, p₃, p₄]
    rcases le_or_gt (τActual k' - τ k) 0 with hle0 | hgt0
    · rcases lt_or_ge (τ k - τActual k') T_s with hltT | hgeT
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, hltT⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hgeT, by linarith⟩))
    · rcases le_or_gt (τActual k' - τ k) T_s with hleT | hgtT
      · exact Or.inr (Or.inl ⟨hgt0, hleT⟩)
      · exact Or.inl ⟨hgtT, by linarith⟩
  have hsplit := sum_filter_disjoint_four S p₁ p₂ p₃ p₄ hpart
    (fun _ _ ⟨a, b⟩ ↦ by dsimp only [p₁, p₂] at a b; linarith [a.1, b.2])
    (fun _ _ ⟨a, b⟩ ↦ by dsimp only [p₁, p₃] at a b; linarith [a.1, b.1, hT])
    (fun _ _ ⟨a, b⟩ ↦ by dsimp only [p₁, p₄] at a b; linarith [a.1, b.1, hT])
    (fun _ _ ⟨a, b⟩ ↦ by dsimp only [p₂, p₃] at a b; linarith [a.1, b.1])
    (fun _ _ ⟨a, b⟩ ↦ by dsimp only [p₂, p₄] at a b; linarith [a.1, b.1, hT])
    (fun _ _ ⟨a, b⟩ ↦ by dsimp only [p₃, p₄] at a b; linarith [a.2, b.1])
    (fun k' ↦ effChannelGain (α k') (g k') * imperfectCrossPilot w (p k') (τActual k' - τ k) l)
  rw [hsplit]
  have hs1 : (∑ k' ∈ S.filter p₁,
      effChannelGain (α k') (g k') * imperfectCrossPilot w (p k') (τActual k' - τ k) l) =
      ∑ k' ∈ S.filter p₁, effChannelGain (α k') (g k') *
        (pilotExt (p k') ((l : ℤ) - 2) * (w.autocorr (2 * T_s + τ k - τActual k') : ℂ) +
          pilotExt (p k') ((l : ℤ) - 1) * (w.autocorr (τActual k' - τ k - T_s) : ℂ)) := by
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hp := (Finset.mem_filter.mp hk').2
    rw [imperfectCrossPilot_of_gt_period w (p k') hp.1 hp.2 l,
      show 2 * T_s - (τActual k' - τ k) = 2 * T_s + τ k - τActual k' by ring]
  have hs2 : (∑ k' ∈ S.filter p₂,
      effChannelGain (α k') (g k') * imperfectCrossPilot w (p k') (τActual k' - τ k) l) =
      ∑ k' ∈ S.filter p₂, effChannelGain (α k') (g k') *
        (pilotExt (p k') ((l : ℤ) - 1) * (w.autocorr (T_s + τ k - τActual k') : ℂ) +
          pilotExt (p k') (l : ℤ) * (w.autocorr (τActual k' - τ k) : ℂ)) := by
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hp := (Finset.mem_filter.mp hk').2
    rw [imperfectCrossPilot_of_pos_le w (p k') hp.1 hp.2 l,
      show T_s - (τActual k' - τ k) = T_s + τ k - τActual k' by ring]
  have hs3 : (∑ k' ∈ S.filter p₃,
      effChannelGain (α k') (g k') * imperfectCrossPilot w (p k') (τActual k' - τ k) l) =
      ∑ k' ∈ S.filter p₃, effChannelGain (α k') (g k') *
        (pilotExt (p k') (l : ℤ) * (w.autocorr (τ k - τActual k') : ℂ) +
          pilotExt (p k') ((l : ℤ) + 1) * (w.autocorr (T_s + τActual k' - τ k) : ℂ)) := by
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hp := (Finset.mem_filter.mp hk').2
    rw [imperfectCrossPilot_of_neg_le w (p k') (by linarith [hp.2]) (by linarith [hp.1]) l,
      show -(τActual k' - τ k) = τ k - τActual k' by ring,
      show T_s + (τActual k' - τ k) = T_s + τActual k' - τ k by ring]
  have hs4 : (∑ k' ∈ S.filter p₄,
      effChannelGain (α k') (g k') * imperfectCrossPilot w (p k') (τActual k' - τ k) l) =
      ∑ k' ∈ S.filter p₄, effChannelGain (α k') (g k') *
        (pilotExt (p k') ((l : ℤ) + 1) * (w.autocorr (τ k - τActual k' - T_s) : ℂ) +
          pilotExt (p k') ((l : ℤ) + 2) * (w.autocorr (2 * T_s + τActual k' - τ k) : ℂ)) := by
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hp := (Finset.mem_filter.mp hk').2
    rw [imperfectCrossPilot_of_le_neg_period w (p k')
        (by linarith [hp.2]) (by linarith [hp.1]) l,
      show -(τActual k' - τ k) - T_s = τ k - τActual k' - T_s by ring,
      show 2 * T_s + (τActual k' - τ k) = 2 * T_s + τActual k' - τ k by ring]
  rw [hs1, hs2, hs3, hs4]
  ring

/-- When interfering users `k' ≠ k` have zero delay error (`τActual k' = τ k'`),
`imperfectInterference` reduces identically to `∑ k' ≠ k, h^m_{k'} p̄^l_{k,k'}`. -/
theorem imperfectInterference_zero_err_eq {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (α : Fin K → Bool) (g : Fin K → ℂ)
    (p : Fin K → Fin L_p → ℂ) (τ τActual : Fin K → ℝ)
    (hmono : Monotone τ) (hspread : ∀ k₁ k₂ : Fin K, |τ k₁ - τ k₂| < T_s)
    (k : Fin K) (hz : ∀ k' ∈ Finset.univ.erase k, τActual k' = τ k') (l : Fin L_p) :
    imperfectInterference w α g p τ τActual k l =
      ∑ k' ∈ Finset.univ.erase k, effChannelGain (α k') (g k') * effPilot w p τ k k' l := by
  rw [imperfectInterference_def]
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  rw [hz k' hk']
  congr 1
  have hne : k' ≠ k := Finset.ne_of_mem_erase hk'
  have hT : 0 < T_s := w.period_pos
  rcases lt_or_gt_of_ne hne with hk | hk
  · rw [effPilot_of_lt w p τ hk l]
    have h0 : 0 ≤ τ k - τ k' := sub_nonneg.mpr (hmono hk.le)
    have hlt : τ k - τ k' < T_s := (abs_lt.mp (hspread k k')).2
    rw [imperfectCrossPilot_of_neg_le w (p k') (by linarith) (by linarith) l,
      show -(τ k' - τ k) = τ k - τ k' by ring,
      show T_s + (τ k' - τ k) = T_s - (τ k - τ k') by ring]
  · rw [effPilot_of_gt w p τ hk l]
    have h0 : 0 ≤ τ k' - τ k := sub_nonneg.mpr (hmono hk.le)
    have hlt : τ k' - τ k < T_s := (abs_lt.mp (hspread k' k)).2
    rcases eq_or_lt_of_le h0 with heq | hpos
    · have hτ : τ k' = τ k := sub_eq_zero.mp heq.symm
      rw [hτ, sub_self, sub_zero, w.autocorr_zero, w.autocorr_period,
        imperfectCrossPilot_of_neg_le w (p k') (by linarith) le_rfl l]
      simp
    · exact imperfectCrossPilot_of_pos_le w (p k') hpos hlt.le l

/-- Linear model with attenuated desired signal and equivalent noise (Eq. `\eqref{digital_rcv_Imp}`
`(g)`): `ỹ^m_k(l) = ρ_{|τ^err_k|} h^m_k p^l_k + ∑_{k' ≠ k} h^m_{k'} p̄^l_{k,k'} + w̃^m_k(l)`. -/
theorem matchedFilterSample_imperfectDelay_model_eq {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (α : Fin K → Bool) (g : Fin K → ℂ)
    (p : Fin K → Fin L_p → ℂ) (τ τActual : Fin K → ℝ)
    (hspread : ∀ k₁ k₂ : Fin K, |τ k₁ - τ k₂| < T_s)
    (herr : ∀ k' : Fin K, |τActual k' - τ k'| ≤ T_s / 2)
    (n : ℂ) (k : Fin K) (l : Fin L_p) :
    matchedFilterSample w (τ k) l (noiselessSignal w α g p τActual) + n =
      effChannelGain (α k) (g k) * p k l * (w.autocorr |τActual k - τ k| : ℂ) +
        (∑ k' ∈ Finset.univ.erase k, effChannelGain (α k') (g k') * effPilot w p τ k k' l) +
        imperfectEquivNoise w α g p τ τActual n k l := by
  rw [matchedFilterSample_imperfectDelay_eq w α g p τ τActual hspread herr k l,
    imperfectSelfPilot_def, imperfectEquivNoise_def]
  ring

end Papers.arxiv_2305_09954
