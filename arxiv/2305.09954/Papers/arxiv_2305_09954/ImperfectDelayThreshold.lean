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

public import Papers.arxiv_2305_09954.ImperfectDelay
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Imperfect-Delay Breakdown Threshold and SBL Variance Absorption (`arXiv:2305.09954`)

Formalizes the extension of Eq. `\eqref{digital_rcv_Imp}` `(e)` beyond
$|\tilde{\tau}^{\mathrm{err}}_k| \le T_s / 2$ to $|\tilde{\tau}^{\mathrm{err}}_k| < T_s$, SBL
multi-antenna channel power attenuation $\rho_{|\tilde{\tau}^{\mathrm{err}}_k|} h_k \sim
\mathcal{CN}(0, \rho_{|\tilde{\tau}^{\mathrm{err}}_k|}^2 I_M)$ and second-moment absorption,
deterministic and stochastic $|\tilde{\tau}^{\mathrm{err}}_k| > T_s / 2$ self-ISI breakdown
thresholds, and a concrete multi-user multi-antenna witness from Section III-F
(`\label{nonidealTA}`, lines 549–555) of Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying Li, Guanghui
Song, and Chongwen Huang, *"Asynchronous Grant-Free Random Access: Receiver Design with Partially
Uni-Directional Message Passing and Interference Suppression Analysis"*, `arXiv:2305.09954v1`
(`WCL.tex`, CC0 1.0).

## Main declarations

* `Papers.arxiv_2305_09954.matchedFilterSample_imperfectDelay_eq_of_lt_period`: extension of Eq.
  `\eqref{digital_rcv_Imp}` `(e)` to $|\tilde{\tau}^{\mathrm{err}}_k| < T_s$ (line 549).
* `Papers.arxiv_2305_09954.map_attenuated_channel_properComplexGaussian`,
  `Papers.arxiv_2305_09954.map_attenuated_channel_multiAntenna_properComplexGaussian`,
  `Papers.arxiv_2305_09954.integral_normSq_attenuated_channel_eq`: scalar and `Fin M → ℂ`
  complex Gaussian pushforward and SBL second-moment absorption (line 551).
* `Papers.arxiv_2305_09954.targetCoeff_eq_zero_of_abs_ge`,
  `Papers.arxiv_2305_09954.selfInterferencePower_lt_targetPower_of_lt_half`,
  `Papers.arxiv_2305_09954.selfInterferencePower_gt_targetPower_of_gt_half`,
  `Papers.arxiv_2305_09954.expected_selfInterferencePower_lt_targetPower_of_lt_half`,
  `Papers.arxiv_2305_09954.expected_selfInterferencePower_gt_targetPower_of_gt_half`,
  `Papers.arxiv_2305_09954.rectWaveform_autocorr_strictAntiOn_Icc`,
  `Papers.arxiv_2305_09954.rectWaveform_selfInterferencePower_gt_targetPower`: deterministic and
  stochastic $|\tilde{\tau}^{\mathrm{err}}_k| > T_s / 2$ breakdown thresholds (line 553).
* `Papers.arxiv_2305_09954.imperfectDelay_concrete_witness`: unconditional `K = 3, M = 2, L_p = 4`
  witness verifying `< T_s / 2` dominance, `> T_s / 2` breakdown, extended Eq. `(e)`, and SBL
  variance absorption.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_09954

open MeasureTheory
open scoped BigOperators ComplexOrder Matrix

/-! ### 1. Extension of Eq. `(e)` Beyond `T_s / 2` -/

private lemma integrable_pulse_mul_pulse_thresh {T_s : ℝ} (w : PulseWaveform T_s) (a b : ℝ) :
    Integrable (fun t ↦ w.s (t - a) * w.s (t - b)) := by
  have hsq : Integrable (fun t ↦ (w.s t) ^ 2) :=
    Integrable.of_integral_ne_zero (by rw [w.integral_sq_univ]; exact one_ne_zero)
  have ha : Integrable (fun t ↦ (w.s (t - a)) ^ 2) :=
    (measurePreserving_sub_right volume a).integrable_comp_emb
      (MeasurableEquiv.subRight a).measurableEmbedding |>.mpr hsq
  have hb : Integrable (fun t ↦ (w.s (t - b)) ^ 2) :=
    (measurePreserving_sub_right volume b).integrable_comp_emb
      (MeasurableEquiv.subRight b).measurableEmbedding |>.mpr hsq
  have hdom : Integrable (fun t ↦ ((w.s (t - a)) ^ 2 + (w.s (t - b)) ^ 2) / 2) :=
    (ha.add hb).div_const 2
  refine Integrable.mono' hdom
    ((w.measurable.comp (measurable_id.sub_const a)).mul
      (w.measurable.comp (measurable_id.sub_const b))).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;>
    nlinarith [sq_nonneg (w.s (t - a) - w.s (t - b)), sq_nonneg (w.s (t - a) + w.s (t - b))]

private lemma setIntegral_pulse_mul_pulse_thresh {T_s : ℝ} (w : PulseWaveform T_s) (a b : ℝ) :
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
    rw [show t + b - b = t by ring, show t + b - a = t - (a - b) by ring, mul_comm]
  rw [hcongr, ← w.autocorr_eq_integral_univ (a - b), ← w.autocorr_neg (b - a)]
  ring_nf

private lemma matchedFilterSample_noiselessSignal_imperfect_sum_thresh {K L_p : ℕ} {T_s : ℝ}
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
    rw [show (fun t : ℝ ↦ (effChannelGain (α k') (g k') * p k' l') *
        ((w.s (t - (l' : ℝ) * T_s - τActual k') * w.s (t - (l : ℝ) * T_s - τ k) : ℝ) : ℂ)) =
        fun t : ℝ ↦ (effChannelGain (α k') (g k') * p k' l') *
          ((w.s (t - ((l' : ℝ) * T_s + τActual k')) *
            w.s (t - ((l : ℝ) * T_s + τ k)) : ℝ) : ℂ) by
      ext t; simp only [sub_add_eq_sub_sub]]
    exact (integrable_pulse_mul_pulse_thresh w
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
  rw [integral_const_mul, integral_complex_ofReal,
    show S = Set.Icc ((l : ℝ) * T_s + τ k) (T_s + ((l : ℝ) * T_s + τ k)) by
      dsimp only [S]; congr 1; ring,
    show (fun t : ℝ ↦ w.s (t - (l' : ℝ) * T_s - τActual k') * w.s (t - (l : ℝ) * T_s - τ k)) =
      fun t : ℝ ↦ w.s (t - ((l' : ℝ) * T_s + τActual k')) *
        w.s (t - ((l : ℝ) * T_s + τ k)) by ext t; ring_nf,
    setIntegral_pulse_mul_pulse_thresh,
    show ((l : ℝ) * T_s + τ k) - ((l' : ℝ) * T_s + τActual k') =
      ((l : ℝ) - (l' : ℝ)) * T_s + (τ k - τActual k') by ring,
    mul_assoc]

/-- Extension of Eq. `\eqref{digital_rcv_Imp}` `(e)` beyond `T_s / 2`: when pairwise nominal
delays satisfy `|τ k₁ - τ k₂| < T_s`, user `k` has delay error `|τActual k - τ k| < T_s` (including
`T_s / 2 < |τActual k - τ k| < T_s`), and interfering users `k' ≠ k` satisfy
`|τActual k' - τ k'| ≤ T_s`, the matched-filter sample decomposes into `imperfectSelfPilot` plus
`imperfectInterference`. -/
theorem matchedFilterSample_imperfectDelay_eq_of_lt_period {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (α : Fin K → Bool) (g : Fin K → ℂ)
    (p : Fin K → Fin L_p → ℂ) (τ τActual : Fin K → ℝ)
    (hspread : ∀ k₁ k₂ : Fin K, |τ k₁ - τ k₂| < T_s)
    (k : Fin K) (hk : |τActual k - τ k| < T_s)
    (hk' : ∀ k' ∈ Finset.univ.erase k, |τActual k' - τ k'| ≤ T_s)
    (l : Fin L_p) :
    matchedFilterSample w (τ k) l (noiselessSignal w α g p τActual) =
      effChannelGain (α k) (g k) * imperfectSelfPilot w (p k) (τActual k - τ k) l +
        imperfectInterference w α g p τ τActual k l := by
  rw [matchedFilterSample_noiselessSignal_imperfect_sum_thresh, imperfectInterference_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  congr 1
  · congr 1
    exact selfUserSample_eq_imperfectSelfPilot w (p k) (τ k) (τActual k) hk l
  · refine Finset.sum_congr rfl fun k' hk'Mem ↦ ?_
    congr 1
    have h1 := abs_le.mp (hk' k' hk'Mem)
    have h2 := abs_lt.mp (hspread k' k)
    exact crossUserSample_eq_imperfectCrossPilot w (p k') (τ k) (τActual k')
      (by linarith) (by linarith) l

/-! ### 2. SBL Channel Power Attenuation and Second-Moment Absorption -/

/-- Under active Rayleigh fading $h^m_k \sim \mathcal{CN}(0, 1)$, the attenuated channel gain
$\rho_{|\tilde{\tau}^{\mathrm{err}}_k|} h^m_k$ follows
$\mathcal{CN}(0, \rho_{|\tilde{\tau}^{\mathrm{err}}_k|}^2)$ (Section III-F). -/
theorem map_attenuated_channel_properComplexGaussian {T_s : ℝ} (w : PulseWaveform T_s)
    (τErr : ℝ) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ) 1).map
        (fun h (_ : Unit) ↦ (w.autocorr |τErr| : ℂ) * h ()) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ ((w.autocorr |τErr|) ^ 2 : ℂ)) := by
  let L : Matrix Unit Unit ℂ := Matrix.diagonal fun _ : Unit ↦ (w.autocorr |τErr| : ℂ)
  have hmap : (fun h : Unit → ℂ ↦ fun (_ : Unit) ↦ (w.autocorr |τErr| : ℂ) * h ()) =
      fun h ↦ L *ᵥ h + 0 := by
    ext h u; cases u; simp [L]
  rw [hmap, TauCeti.Probability.map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one L 0]
  congr 1
  · ext u; simp
  · ext u v; cases u; cases v; simp [L, sq]

/-- Across all $M$ receive antennas, under $h_k \sim \mathcal{CN}(0, I_M)$, the attenuated channel
vector $\rho_{|\tilde{\tau}^{\mathrm{err}}_k|} h_k$ follows
$\mathcal{CN}(0, \rho_{|\tilde{\tau}^{\mathrm{err}}_k|}^2 I_M)$ (Section III-F). -/
theorem map_attenuated_channel_multiAntenna_properComplexGaussian (M : ℕ) {T_s : ℝ}
    (w : PulseWaveform T_s) (τErr : ℝ) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1).map
        (fun h (m : Fin M) ↦ (w.autocorr |τErr| : ℂ) * h m) =
      TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
        (((w.autocorr |τErr|) ^ 2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
  let L : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.diagonal fun _ : Fin M ↦ (w.autocorr |τErr| : ℂ)
  have hmap : (fun h : Fin M → ℂ ↦ fun (m : Fin M) ↦ (w.autocorr |τErr| : ℂ) * h m) =
      fun h ↦ L *ᵥ h + 0 := by
    ext h m; simp [L]
  rw [hmap, TauCeti.Probability.map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one L 0]
  congr 1
  · ext m; simp
  · ext i j
    by_cases hij : i = j
    · subst hij; simp [L, sq]
    · simp [L, hij]

private lemma integral_normSq_scaled_channel_eq {M : ℕ} (c : ℝ) (m : Fin M) (q : ℂ) :
    (∫ h : Fin M → ℂ, Complex.normSq ((c : ℂ) * h m * q)
        ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1) =
      c ^ 2 * Complex.normSq q := by
  have hcongr : (fun h : Fin M → ℂ ↦ Complex.normSq ((c : ℂ) * h m * q)) =
      fun h : Fin M → ℂ ↦ (c ^ 2 * Complex.normSq q) * ‖h m - 0‖ ^ 2 := by
    ext h
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, ← sq, sub_zero,
      Complex.normSq_eq_norm_sq]
    ring
  rw [hcongr, integral_const_mul]
  have hm := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin M → ℂ) Matrix.PosSemidef.one m
  simp only [Pi.zero_apply, Matrix.one_apply_eq, Complex.one_re] at hm
  rw [hm, mul_one]

/-- SBL second-moment absorption (Section III-F): under $h_k \sim \mathcal{CN}(0, I_M)$, the
expected squared modulus of the attenuated gain on antenna `m` equals
$\rho_{|\tilde{\tau}^{\mathrm{err}}_k|}^2$. -/
theorem integral_normSq_attenuated_channel_eq {M : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (τErr : ℝ) (m : Fin M) :
    ∫ h : Fin M → ℂ, Complex.normSq ((w.autocorr |τErr| : ℂ) * h m)
      ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1 =
      (w.autocorr |τErr|) ^ 2 := by
  simpa only [mul_one, Complex.normSq_one] using
    integral_normSq_scaled_channel_eq (w.autocorr |τErr|) m 1

/-! ### 3. Half-Symbol Mismatch Breakdown Threshold and Concrete Witness -/

/-- Complete loss of target pilot matching (`w.autocorr |τErr| = 0`) when the delay error meets or
exceeds one symbol period (`T_s ≤ |τErr|`). -/
theorem targetCoeff_eq_zero_of_abs_ge {T_s : ℝ} (w : PulseWaveform T_s)
    {τErr : ℝ} (herr : T_s ≤ |τErr|) :
    w.autocorr |τErr| = 0 :=
  w.autocorr_eq_zero_of_abs_ge (by rwa [abs_abs])

/-- When the delay error is strictly below half a symbol period (`|τErr| < T_s / 2`) for a
nonnegative pulse waveform `w` whose auto-correlation is strictly decreasing on `[0, T_s]`, the
target signal power `ρ_{|τErr|}^2` strictly exceeds the self-ISI power `ρ_{T_s - |τErr|}^2`. -/
theorem selfInterferencePower_lt_targetPower_of_lt_half {T_s : ℝ}
    (w : PulseWaveform T_s) (hs : ∀ t, 0 ≤ w.s t)
    (hanti : StrictAntiOn w.autocorr (Set.Icc 0 T_s))
    {τErr : ℝ} (herr : |τErr| < T_s / 2) :
    (w.autocorr (T_s - |τErr|)) ^ 2 < (w.autocorr |τErr|) ^ 2 := by
  have h0 : 0 ≤ |τErr| := abs_nonneg _
  have ha : w.autocorr (T_s - |τErr|) < w.autocorr |τErr| :=
    hanti ⟨h0, by linarith⟩ ⟨by linarith, sub_le_self T_s h0⟩ (by linarith)
  have hnn : 0 ≤ w.autocorr (T_s - |τErr|) := w.autocorr_nonneg hs _
  nlinarith

/-- Mismatch breakdown threshold (Section III-F): when the delay error strictly exceeds half a
symbol period (`T_s / 2 < |τErr| < T_s`) for a nonnegative pulse waveform `w` whose auto-correlation
is strictly decreasing on `[0, T_s]`, the self-ISI power `ρ_{T_s - |τErr|}^2` strictly exceeds the
target signal power `ρ_{|τErr|}^2`. -/
theorem selfInterferencePower_gt_targetPower_of_gt_half {T_s : ℝ}
    (w : PulseWaveform T_s) (hs : ∀ t, 0 ≤ w.s t)
    (hanti : StrictAntiOn w.autocorr (Set.Icc 0 T_s))
    {τErr : ℝ} (hlo : T_s / 2 < |τErr|) (hhi : |τErr| < T_s) :
    (w.autocorr |τErr|) ^ 2 < (w.autocorr (T_s - |τErr|)) ^ 2 := by
  have h0 : 0 ≤ |τErr| := abs_nonneg _
  have ha : w.autocorr |τErr| < w.autocorr (T_s - |τErr|) :=
    hanti ⟨by linarith, sub_le_self T_s h0⟩ ⟨h0, hhi.le⟩ (by linarith)
  have hnn : 0 ≤ w.autocorr |τErr| := w.autocorr_nonneg hs _
  nlinarith

private lemma delaySign_mem_range (x : ℝ) :
    delaySign x = -1 ∨ delaySign x = 0 ∨ delaySign x = 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · exact Or.inl (delaySign_of_neg h)
  · exact Or.inr (Or.inl delaySign_zero)
  · exact Or.inr (Or.inr (delaySign_of_pos h))

/-- Stochastic target-signal dominance for `|τErr| < T_s / 2`: under unit-energy pilots and
$h_k \sim \mathcal{CN}(0, I_M)$, the expected power of the self-ISI term
$\rho_{T_s - |\tau^{\mathrm{err}}|} h^m_k p^{l - \mathrm{sign}(\tau^{\mathrm{err}})}_k$ is
strictly smaller than the expected target-signal power
$\mathbb{E}[|\rho_{|\tau^{\mathrm{err}}|} h^m_k p^l_k|^2]$. -/
theorem expected_selfInterferencePower_lt_targetPower_of_lt_half {M L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (hs : ∀ t, 0 ≤ w.s t)
    (hanti : StrictAntiOn w.autocorr (Set.Icc 0 T_s))
    (p : Fin L_p → ℂ) (hp : ∀ l', Complex.normSq (p l') = 1)
    {τErr : ℝ} (herr : |τErr| < T_s / 2) (m : Fin M) (l : Fin L_p) :
    (∫ h : Fin M → ℂ,
        Complex.normSq ((w.autocorr (T_s - |τErr|) : ℂ) * h m *
          pilotExt p ((l : ℤ) - delaySign τErr))
        ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1) <
      ∫ h : Fin M → ℂ, Complex.normSq ((w.autocorr |τErr| : ℂ) * h m * p l)
        ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1 := by
  rw [integral_normSq_scaled_channel_eq, integral_normSq_scaled_channel_eq, hp l, mul_one]
  have hle : Complex.normSq (pilotExt p ((l : ℤ) - delaySign τErr)) ≤ 1 := by
    rw [pilotExt_def]
    split_ifs with h
    · exact (hp ⟨((l : ℤ) - delaySign τErr).toNat, (Int.toNat_lt h.1).mpr h.2⟩).le
    · simp
  exact lt_of_le_of_lt (mul_le_of_le_one_right (sq_nonneg _) hle)
    (selfInterferencePower_lt_targetPower_of_lt_half w hs hanti herr)

/-- Stochastic mismatch breakdown for `T_s / 2 < |τErr| < T_s`: under unit-energy pilots and
$h_k \sim \mathcal{CN}(0, I_M)$, for any interior symbol index `0 < l` with `l + 1 < L_p`, the
expected power of the self-ISI term
$\rho_{T_s - |\tau^{\mathrm{err}}|} h^m_k p^{l - \mathrm{sign}(\tau^{\mathrm{err}})}_k$ strictly
exceeds the expected target-signal power
$\mathbb{E}[|\rho_{|\tau^{\mathrm{err}}|} h^m_k p^l_k|^2]$. -/
theorem expected_selfInterferencePower_gt_targetPower_of_gt_half {M L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (hs : ∀ t, 0 ≤ w.s t)
    (hanti : StrictAntiOn w.autocorr (Set.Icc 0 T_s))
    (p : Fin L_p → ℂ) (hp : ∀ l', Complex.normSq (p l') = 1)
    {τErr : ℝ} (hlo : T_s / 2 < |τErr|) (hhi : |τErr| < T_s)
    (m : Fin M) {l : Fin L_p} (hl0 : 0 < (l : ℕ)) (hl1 : (l : ℕ) + 1 < L_p) :
    (∫ h : Fin M → ℂ, Complex.normSq ((w.autocorr |τErr| : ℂ) * h m * p l)
        ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1) <
      ∫ h : Fin M → ℂ,
        Complex.normSq ((w.autocorr (T_s - |τErr|) : ℂ) * h m *
          pilotExt p ((l : ℤ) - delaySign τErr))
        ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1 := by
  rw [integral_normSq_scaled_channel_eq, integral_normSq_scaled_channel_eq, hp l, mul_one]
  have hsgn := delaySign_mem_range τErr
  have hin : 0 ≤ (l : ℤ) - delaySign τErr ∧ (l : ℤ) - delaySign τErr < L_p := by
    rcases hsgn with h | h | h <;> omega
  have hpext : Complex.normSq (pilotExt p ((l : ℤ) - delaySign τErr)) = 1 := by
    rw [pilotExt_def]
    split_ifs
    exact hp _
  rw [hpext, mul_one]
  exact selfInterferencePower_gt_targetPower_of_gt_half w hs hanti hlo hhi

private lemma rectWaveform_nonneg (T_s : ℝ) (hT : 0 < T_s) (t : ℝ) :
    0 ≤ (rectWaveform T_s hT).s t := by
  rw [rectWaveform_s]; split_ifs <;> positivity

/-- Strict anti-monotonicity of the triangular auto-correlation `1 - |τ| / T_s` on `[0, T_s]` for
the rectangular waveform `rectWaveform T_s hT`. -/
theorem rectWaveform_autocorr_strictAntiOn_Icc {T_s : ℝ} (hT : 0 < T_s) :
    StrictAntiOn (rectWaveform T_s hT).autocorr (Set.Icc 0 T_s) := by
  intro x hx y hy hxy
  rw [rectWaveform_autocorr_of_nonneg_of_le T_s hT hx.1 hx.2,
    rectWaveform_autocorr_of_nonneg_of_le T_s hT hy.1 hy.2]
  have hdiv : x / T_s < y / T_s := div_lt_div_of_pos_right hxy hT
  linarith

/-- Explicit mismatch breakdown threshold for `rectWaveform T_s hT`: whenever
`T_s / 2 < |τErr| < T_s`, the self-ISI power `(rectWaveform T_s hT).autocorr (T_s - |τErr|) ^ 2`
strictly exceeds the target signal power `(rectWaveform T_s hT).autocorr |τErr| ^ 2`. -/
theorem rectWaveform_selfInterferencePower_gt_targetPower {T_s : ℝ} (hT : 0 < T_s)
    {τErr : ℝ} (hlo : T_s / 2 < |τErr|) (hhi : |τErr| < T_s) :
    ((rectWaveform T_s hT).autocorr |τErr|) ^ 2 <
      ((rectWaveform T_s hT).autocorr (T_s - |τErr|)) ^ 2 :=
  selfInterferencePower_gt_targetPower_of_gt_half (rectWaveform T_s hT)
    (rectWaveform_nonneg T_s hT) (rectWaveform_autocorr_strictAntiOn_Icc hT) hlo hhi

/-- Unconditional non-degenerate concrete witness (`K = 3`, `M = 2`, `L_p = 4`, `T_s = 1`)
verifying `< T_s / 2` dominance, `> T_s / 2` breakdown, extended Eq. `(e)` at
`|τErr| = 3 / 4 > 1 / 2`, and multi-antenna SBL variance absorption. -/
theorem imperfectDelay_concrete_witness :
    let w := rectWaveform 1 one_pos
    let τ : Fin 3 → ℝ := ![0, 1 / 4, 1 / 2]
    let τActual : Fin 3 → ℝ := ![1 / 4, 1 / 2, 5 / 4]
    let α : Fin 3 → Bool := ![true, false, true]
    let g : Fin 3 → ℂ := ![1 + Complex.I, 2, -1 + 2 * Complex.I]
    let p : Fin 3 → Fin 4 → ℂ := fun k l ↦ if (k.1 + l.1) % 2 = 0 then 1 else Complex.I
    let m₀ : Fin 2 := 0
    let l₁ : Fin 4 := 1
    StrictMono τ ∧
      (∀ k₁ k₂ : Fin 3, |τ k₁ - τ k₂| < 1) ∧
      |τActual 0 - τ 0| < 1 / 2 ∧
      (1 / 2 < |τActual 2 - τ 2| ∧ |τActual 2 - τ 2| < 1) ∧
      ((w.autocorr (1 - |τActual 0 - τ 0|)) ^ 2 < (w.autocorr |τActual 0 - τ 0|) ^ 2) ∧
      ((∫ h : Fin 2 → ℂ,
          Complex.normSq ((w.autocorr (1 - |τActual 0 - τ 0|) : ℂ) * h m₀ *
            pilotExt (p 0) ((l₁ : ℤ) - delaySign (τActual 0 - τ 0)))
          ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1) <
        ∫ h : Fin 2 → ℂ, Complex.normSq ((w.autocorr |τActual 0 - τ 0| : ℂ) * h m₀ * p 0 l₁)
          ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1) ∧
      ((w.autocorr |τActual 2 - τ 2|) ^ 2 < (w.autocorr (1 - |τActual 2 - τ 2|)) ^ 2) ∧
      ((∫ h : Fin 2 → ℂ, Complex.normSq ((w.autocorr |τActual 2 - τ 2| : ℂ) * h m₀ * p 2 l₁)
          ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1) <
        ∫ h : Fin 2 → ℂ,
          Complex.normSq ((w.autocorr (1 - |τActual 2 - τ 2|) : ℂ) * h m₀ *
            pilotExt (p 2) ((l₁ : ℤ) - delaySign (τActual 2 - τ 2)))
          ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1) ∧
      (∀ l : Fin 4,
        matchedFilterSample w (τ 2) l (noiselessSignal w α g p τActual) =
          effChannelGain (α 2) (g 2) * imperfectSelfPilot w (p 2) (τActual 2 - τ 2) l +
            imperfectInterference w α g p τ τActual 2 l) ∧
      ((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1).map
          (fun h (m : Fin 2) ↦ (w.autocorr |τActual 2 - τ 2| : ℂ) * h m) =
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ)
          (((w.autocorr |τActual 2 - τ 2|) ^ 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
      (∀ m : Fin 2,
        ∫ h : Fin 2 → ℂ, Complex.normSq ((w.autocorr |τActual 2 - τ 2| : ℂ) * h m)
          ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1 =
          (w.autocorr |τActual 2 - τ 2|) ^ 2) := by
  intro w τ τActual α g p m₀ l₁
  have hmono : StrictMono τ := fun i j hij ↦ by
    (fin_cases i <;> fin_cases j <;> simp_all [τ]); norm_num
  have hspread : ∀ k₁ k₂ : Fin 3, |τ k₁ - τ k₂| < 1 := fun k₁ k₂ ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> simp [τ] <;> norm_num
  have herr0 : |τActual 0 - τ 0| < 1 / 2 := by simp [τ, τActual]; norm_num
  have herr2_lo : 1 / 2 < |τActual 2 - τ 2| := by simp [τ, τActual]; norm_num
  have herr2_hi : |τActual 2 - τ 2| < 1 := by simp [τ, τActual]; norm_num
  have hk' : ∀ k' ∈ Finset.univ.erase (2 : Fin 3), |τActual k' - τ k'| ≤ 1 := fun k' hk' ↦ by
    fin_cases k' <;> simp [τ, τActual] at hk' ⊢ <;> norm_num
  have hp : ∀ k l, Complex.normSq (p k l) = 1 := fun k l ↦ by
    dsimp only [p]; split_ifs <;> simp
  have hnn := rectWaveform_nonneg 1 one_pos
  have hanti := rectWaveform_autocorr_strictAntiOn_Icc one_pos
  exact ⟨hmono, hspread, herr0, ⟨herr2_lo, herr2_hi⟩,
    selfInterferencePower_lt_targetPower_of_lt_half w hnn hanti herr0,
    expected_selfInterferencePower_lt_targetPower_of_lt_half
      w hnn hanti (p 0) (hp 0) herr0 m₀ l₁,
    rectWaveform_selfInterferencePower_gt_targetPower one_pos herr2_lo herr2_hi,
    expected_selfInterferencePower_gt_targetPower_of_gt_half
      w hnn hanti (p 2) (hp 2) herr2_lo herr2_hi m₀ (by decide) (by decide),
    fun l ↦ matchedFilterSample_imperfectDelay_eq_of_lt_period
      w α g p τ τActual hspread 2 herr2_hi hk' l,
    map_attenuated_channel_multiAntenna_properComplexGaussian 2 w (τActual 2 - τ 2),
    fun m ↦ integral_normSq_attenuated_channel_eq w (τActual 2 - τ 2) m⟩

end Papers.arxiv_2305_09954
