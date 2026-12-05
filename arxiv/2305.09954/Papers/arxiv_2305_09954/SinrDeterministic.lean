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

/-!
# Deterministic SINR Analysis and Unit-Energy Bounds (`arXiv:2305.09954`)

Formalizes the asynchronous and synchronous forward-message SINR definitions (`\eqref{aSINR}`,
`\eqref{sSINR}`), synchronous reduction, deterministic unit-energy interference power expansions
(`\eqref{genreralproof}`), equal-symbol and general unit-energy upper bounds
(`\eqref{impracticalproof}`), rectangular-waveform upper-bound attainment, and a concrete
non-degenerate witness from Section III-E of Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying Li,
Guanghui Song, and Chongwen Huang, *"Asynchronous Grant-Free Random Access: Receiver Design with
Partially Uni-Directional Message Passing and Interference Suppression Analysis"*,
`arXiv:2305.09954v1` (`WCL.tex`, CC0 1.0).

## Main declarations

* `Papers.arxiv_2305_09954.sinrAsy`, `Papers.arxiv_2305_09954.sinrAsy_def`,
  `Papers.arxiv_2305_09954.sinrSyn`, `Papers.arxiv_2305_09954.sinrSyn_def`,
  `Papers.arxiv_2305_09954.sinrAsy_sync_eq`: asynchronous and synchronous forward-message SINR
  definitions (`\eqref{aSINR}`, `\eqref{sSINR}`) and common-delay reduction.
* `Papers.arxiv_2305_09954.effPilot_normSq_of_lt_eq`,
  `Papers.arxiv_2305_09954.effPilot_normSq_of_gt_eq`: exact squared-modulus expansions of
  $\bar{p}^l_{k,k'}$ for earlier-arriving (`k' < k`) and later-arriving (`k < k'`) interfering
  users (`\eqref{genreralproof}`).
* `Papers.arxiv_2305_09954.effPilot_normSq_eq_add_sq_of_eq`,
  `Papers.arxiv_2305_09954.effPilot_normSq_le_add_sq_of_unit_energy`,
  `Papers.arxiv_2305_09954.effPilot_normSq_le_one_of_unit_energy`,
  `Papers.arxiv_2305_09954.sinrSyn_le_sinrAsy_of_unit_energy`: equal-symbol attainment,
  Cauchy–Schwarz unit-energy interference upper bounds (`\eqref{impracticalproof}`), and pointwise
  SINR dominance.
* `Papers.arxiv_2305_09954.rectWaveform_effPilot_normSq_eq_one`,
  `Papers.arxiv_2305_09954.sinrDeterministic_concrete_witness`: rectangular-waveform equality
  attainment (`|\bar{p}^l_{k,k'}|^2 = 1`) and concrete `K = 3, L_p = 4` witness exhibiting both
  strict SINR improvement for non-constant pilots and upper-bound attainment for constant pilots.

## Source correspondence

* `WCL.tex` (`arXiv:2305.09954v1`):
  * Section III-E (`\label{SINRana}`, lines 485–515):
    * Synchronous reduction and Eq. `\eqref{aSINR}`, `\eqref{sSINR}` (lines 486, 494–500):
      `sinrAsy`, `sinrAsy_def`, `sinrSyn`, `sinrSyn_def`, `sinrAsy_sync_eq`.
    * Eq. `\eqref{genreralproof}` (lines 501–507): `effPilot_normSq_of_lt_eq`,
      `effPilot_normSq_of_gt_eq`.
    * Eq. `\eqref{impracticalproof}` (lines 508–515): `effPilot_normSq_eq_add_sq_of_eq`,
      `effPilot_normSq_le_add_sq_of_unit_energy`, `effPilot_normSq_le_one_of_unit_energy`,
      `sinrSyn_le_sinrAsy_of_unit_energy`, `rectWaveform_effPilot_normSq_eq_one`,
      `sinrDeterministic_concrete_witness`.

## Formalization Notes

None (uses the repaired effective pilot definition `effPilot` from `MatchedFilter.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2305_09954

open scoped BigOperators

/-! ### 1. Asynchronous and Synchronous Forward-Message SINR -/

/-- Forward-message SINR $\mathrm{SINR}^{\mathrm{asy}}_k$ from factor node $f^{m,k}_{\delta(l)}$ to
variable node $h^m_k$ in the asynchronous receiver (`\eqref{aSINR}`). -/
noncomputable def sinrAsy {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) (lamHat : ℝ) (vBwd : Fin K → ℝ)
    (k : Fin K) (l : Fin L_p) : ℝ :=
  Complex.normSq (effPilot w p τ k k l) /
    (lamHat⁻¹ + ∑ k' ∈ Finset.univ.erase k, vBwd k' * Complex.normSq (effPilot w p τ k k' l))

/-- Definitional unfolding of `sinrAsy`. -/
theorem sinrAsy_def {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) (lamHat : ℝ) (vBwd : Fin K → ℝ)
    (k : Fin K) (l : Fin L_p) :
    sinrAsy w p τ lamHat vBwd k l =
      Complex.normSq (effPilot w p τ k k l) /
        (lamHat⁻¹ +
          ∑ k' ∈ Finset.univ.erase k, vBwd k' * Complex.normSq (effPilot w p τ k k' l)) :=
  rfl

/-- Forward-message SINR $\mathrm{SINR}^{\mathrm{syn}}_k$ from factor node $f^m_{\delta(l)}$ to
variable node $h^m_k$ in the synchronous receiver (`\eqref{sSINR}`). -/
noncomputable def sinrSyn {K L_p : ℕ} (p : Fin K → Fin L_p → ℂ)
    (lamHat : ℝ) (vBwd : Fin K → ℝ) (k : Fin K) (l : Fin L_p) : ℝ :=
  Complex.normSq (p k l) /
    (lamHat⁻¹ + ∑ k' ∈ Finset.univ.erase k, vBwd k' * Complex.normSq (p k' l))

/-- Definitional unfolding of `sinrSyn`. -/
theorem sinrSyn_def {K L_p : ℕ} (p : Fin K → Fin L_p → ℂ)
    (lamHat : ℝ) (vBwd : Fin K → ℝ) (k : Fin K) (l : Fin L_p) :
    sinrSyn p lamHat vBwd k l =
      Complex.normSq (p k l) /
        (lamHat⁻¹ + ∑ k' ∈ Finset.univ.erase k, vBwd k' * Complex.normSq (p k' l)) :=
  rfl

/-- When all users share a common transmission delay `τ₀`, `sinrAsy` reduces to `sinrSyn`. -/
theorem sinrAsy_sync_eq {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) (τ₀ : ℝ) (hτ : ∀ k', τ k' = τ₀)
    (lamHat : ℝ) (vBwd : Fin K → ℝ) (k : Fin K) (l : Fin L_p) :
    sinrAsy w p τ lamHat vBwd k l = sinrSyn p lamHat vBwd k l := by
  rw [sinrAsy_def, sinrSyn_def, effPilot_self]
  congr 2
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [effPilot_sync_eq w p τ τ₀ hτ k k' l]

/-! ### 2. Deterministic Unit-Energy Pilot Interference Analysis -/

private lemma normSq_add_real_mul (z₁ z₂ : ℂ) (a b : ℝ) :
    Complex.normSq (z₁ * (a : ℂ) + z₂ * (b : ℂ)) =
      Complex.normSq z₁ * a ^ 2 + Complex.normSq z₂ * b ^ 2 +
        2 * a * b * (star z₁ * z₂).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma two_mul_re_star_mul_self (z : ℂ) :
    (star z * z).re = Complex.normSq z := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Exact squared-modulus expansion of the effective pilot symbol $\bar{p}^l_{k,k'}$ for an
earlier-arriving interfering user $k' < k$ at interior pilot index `l + 1 < L_p`
(Eq. `\eqref{genreralproof}`). -/
theorem effPilot_normSq_of_lt_eq {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) {k k' : Fin K} (hk : k' < k)
    {l : Fin L_p} (hl : (l : ℕ) + 1 < L_p) :
    let δ := τ k - τ k'
    Complex.normSq (effPilot w p τ k k' l) =
      Complex.normSq (p k' l) * (w.autocorr δ) ^ 2 +
        Complex.normSq (p k' ⟨(l : ℕ) + 1, hl⟩) * (w.autocorr (T_s - δ)) ^ 2 +
        2 * w.autocorr δ * w.autocorr (T_s - δ) *
          (star (p k' l) * p k' ⟨(l : ℕ) + 1, hl⟩).re := by
  rw [effPilot_of_lt w p τ hk l, pilotExt_natCast (p k') l.isLt]
  have hcast : ((l : ℤ) + 1) = (((l : ℕ) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hcast, pilotExt_natCast (p k') hl]
  exact normSq_add_real_mul (p k' l) (p k' ⟨(l : ℕ) + 1, hl⟩)
    (w.autocorr (τ k - τ k')) (w.autocorr (T_s - (τ k - τ k')))

/-- Exact squared-modulus expansion of the effective pilot symbol $\bar{p}^l_{k,k'}$ for a
later-arriving interfering user $k < k'$ at interior pilot index `0 < l`
(Eq. `\eqref{genreralproof}`). -/
theorem effPilot_normSq_of_gt_eq {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) {k k' : Fin K} (hk : k < k')
    {l : Fin L_p} (hl : 0 < (l : ℕ)) :
    let δ := τ k' - τ k
    have hl0 : (l : ℕ) - 1 < L_p := by omega
    Complex.normSq (effPilot w p τ k k' l) =
      Complex.normSq (p k' ⟨(l : ℕ) - 1, hl0⟩) * (w.autocorr (T_s - δ)) ^ 2 +
        Complex.normSq (p k' l) * (w.autocorr δ) ^ 2 +
        2 * w.autocorr (T_s - δ) * w.autocorr δ *
          (star (p k' ⟨(l : ℕ) - 1, hl0⟩) * p k' l).re := by
  have hl0 : (l : ℕ) - 1 < L_p := by omega
  rw [effPilot_of_gt w p τ hk l, pilotExt_natCast (p k') l.isLt]
  have hcast : ((l : ℤ) - 1) = (((l : ℕ) - 1 : ℕ) : ℤ) := by omega
  rw [hcast, pilotExt_natCast (p k') hl0]
  exact normSq_add_real_mul (p k' ⟨(l : ℕ) - 1, hl0⟩) (p k' l)
    (w.autocorr (T_s - (τ k' - τ k))) (w.autocorr (τ k' - τ k))

/-- Equal-symbol upper attainment in Eq. `\eqref{impracticalproof}`: if adjacent unit-energy pilot
symbols coincide ($p^l_{k'} = p^{l+1}_{k'}$), then $|\bar{p}^l_{k,k'}|^2 =
(\rho_\delta + \rho_{T_s - \delta})^2$. -/
theorem effPilot_normSq_eq_add_sq_of_eq {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) {k k' : Fin K} (hk : k' < k)
    {l : Fin L_p} (hl : (l : ℕ) + 1 < L_p)
    (hp1 : Complex.normSq (p k' l) = 1)
    (heq : p k' ⟨(l : ℕ) + 1, hl⟩ = p k' l) :
    Complex.normSq (effPilot w p τ k k' l) =
      (w.autocorr (τ k - τ k') + w.autocorr (T_s - (τ k - τ k'))) ^ 2 := by
  rw [effPilot_normSq_of_lt_eq w p τ hk hl, heq, hp1, two_mul_re_star_mul_self, hp1]
  ring

private lemma norm_pilotExt_le_one {L_p : ℕ} (p : Fin L_p → ℂ)
    (hp : ∀ l', Complex.normSq (p l') = 1) (m : ℤ) :
    ‖pilotExt p m‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, pilotExt_def]
  split_ifs with h
  · exact (hp ⟨m.toNat, (Int.toNat_lt h.1).mpr h.2⟩).le
  · simp

private lemma normSq_add_real_mul_le_abs {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ ≤ 1) (hz₂ : ‖z₂‖ ≤ 1)
    (a b : ℝ) :
    Complex.normSq (z₁ * (a : ℂ) + z₂ * (b : ℂ)) ≤ (|a| + |b|) ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  have htri : ‖z₁ * (a : ℂ) + z₂ * (b : ℂ)‖ ≤ |a| + |b| := by
    calc
      ‖z₁ * (a : ℂ) + z₂ * (b : ℂ)‖ ≤ ‖z₁ * (a : ℂ)‖ + ‖z₂ * (b : ℂ)‖ := norm_add_le _ _
      _ = ‖z₁‖ * |a| + ‖z₂‖ * |b| := by simp [Complex.norm_real]
      _ ≤ 1 * |a| + 1 * |b| :=
        add_le_add (mul_le_mul_of_nonneg_right hz₁ (abs_nonneg a))
          (mul_le_mul_of_nonneg_right hz₂ (abs_nonneg b))
      _ = |a| + |b| := by ring
  exact sq_le_sq' (by linarith [norm_nonneg (z₁ * (a : ℂ) + z₂ * (b : ℂ))]) htri

private lemma effPilot_normSq_le_add_abs_sq {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (p : Fin K → Fin L_p → ℂ)
    (hp : ∀ k' l', Complex.normSq (p k' l') = 1)
    (τ : Fin K → ℝ) (hmono : Monotone τ) {k k' : Fin K} (hne : k' ≠ k) (l : Fin L_p) :
    Complex.normSq (effPilot w p τ k k' l) ≤
      (|w.autocorr (|τ k - τ k'|)| + |w.autocorr (T_s - |τ k - τ k'|)|) ^ 2 := by
  rcases lt_or_gt_of_ne hne with hk | hk
  · have hδ0 : 0 ≤ τ k - τ k' := sub_nonneg.mpr (hmono hk.le)
    rw [abs_of_nonneg hδ0, effPilot_of_lt w p τ hk l]
    exact normSq_add_real_mul_le_abs
      (norm_pilotExt_le_one (p k') (hp k') _)
      (norm_pilotExt_le_one (p k') (hp k') _) _ _
  · have hδ0 : 0 ≤ τ k' - τ k := sub_nonneg.mpr (hmono hk.le)
    rw [abs_sub_comm, abs_of_nonneg hδ0, effPilot_of_gt w p τ hk l, add_comm (|w.autocorr _|)]
    exact normSq_add_real_mul_le_abs
      (norm_pilotExt_le_one (p k') (hp k') _)
      (norm_pilotExt_le_one (p k') (hp k') _) _ _

/-- Upper bound $|\bar{p}^l_{k,k'}|^2 \le (\rho_{|\tau_k - \tau_{k'}|} +
\rho_{T_s - |\tau_k - \tau_{k'}|})^2$ for any nonnegative pulse waveform `w` and unit-energy
pilot sequence (Eq. `\eqref{impracticalproof}`). -/
theorem effPilot_normSq_le_add_sq_of_unit_energy {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (hs : ∀ t, 0 ≤ w.s t) (p : Fin K → Fin L_p → ℂ)
    (hp : ∀ k' l', Complex.normSq (p k' l') = 1)
    (τ : Fin K → ℝ) (hmono : Monotone τ) {k k' : Fin K} (hne : k' ≠ k) (l : Fin L_p) :
    Complex.normSq (effPilot w p τ k k' l) ≤
      (w.autocorr |τ k - τ k'| + w.autocorr (T_s - |τ k - τ k'|)) ^ 2 := by
  have h := effPilot_normSq_le_add_abs_sq w p hp τ hmono hne l
  rwa [abs_of_nonneg (w.autocorr_nonneg hs _), abs_of_nonneg (w.autocorr_nonneg hs _)] at h

/-- Every cross-user effective pilot symbol under unit-energy pilots satisfies
`Complex.normSq (effPilot w p τ k k' l) ≤ 1` (Eq. `\eqref{impracticalproof}`). -/
theorem effPilot_normSq_le_one_of_unit_energy {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (p : Fin K → Fin L_p → ℂ)
    (hp : ∀ k' l', Complex.normSq (p k' l') = 1)
    (τ : Fin K → ℝ) (hmono : Monotone τ)
    {k k' : Fin K} (hne : k' ≠ k) (l : Fin L_p) :
    Complex.normSq (effPilot w p τ k k' l) ≤ 1 := by
  have h1 := effPilot_normSq_le_add_abs_sq w p hp τ hmono hne l
  have hsum := w.abs_autocorr_add_abs_autocorr_sub_le_one |τ k - τ k'|
  have hnn : 0 ≤ |w.autocorr (|τ k - τ k'|)| + |w.autocorr (T_s - |τ k - τ k'|)| :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsq : (|w.autocorr (|τ k - τ k'|)| + |w.autocorr (T_s - |τ k - τ k'|)|) ^ 2 ≤ 1 ^ 2 :=
    sq_le_sq' (by linarith) hsum
  linarith

/-- Pointwise SINR dominance for deterministic unit-energy pilots:
`sinrSyn p lamHat vBwd k l ≤ sinrAsy w p τ lamHat vBwd k l`
when `lamHat` and `vBwd` match across synchronous and asynchronous receivers
(Eq. `\eqref{impracticalproof}`). -/
theorem sinrSyn_le_sinrAsy_of_unit_energy {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (p : Fin K → Fin L_p → ℂ)
    (hp : ∀ k' l', Complex.normSq (p k' l') = 1)
    (τ : Fin K → ℝ) (hmono : Monotone τ)
    {lamHat : ℝ} (hlam : 0 < lamHat) (k : Fin K)
    {vBwd : Fin K → ℝ} (hv : ∀ k' ∈ Finset.univ.erase k, 0 ≤ vBwd k')
    (l : Fin L_p) :
    sinrSyn p lamHat vBwd k l ≤ sinrAsy w p τ lamHat vBwd k l := by
  rw [sinrSyn_def, sinrAsy_def, effPilot_self, hp k l]
  have hden_pos : 0 < lamHat⁻¹ +
      ∑ k' ∈ Finset.univ.erase k, vBwd k' * Complex.normSq (effPilot w p τ k k' l) := by
    have h1 : 0 < lamHat⁻¹ := inv_pos.mpr hlam
    have h2 : 0 ≤ ∑ k' ∈ Finset.univ.erase k,
        vBwd k' * Complex.normSq (effPilot w p τ k k' l) :=
      Finset.sum_nonneg fun k' hk' ↦ mul_nonneg (hv k' hk') (Complex.normSq_nonneg _)
    linarith
  refine div_le_div_of_nonneg_left zero_le_one hden_pos ?_
  gcongr with k' hk'
  · exact hv k' hk'
  · rw [hp k' l]
    exact effPilot_normSq_le_one_of_unit_energy w p hp τ hmono
      (Finset.ne_of_mem_erase hk') l

/-! ### 3. Rectangular-Waveform Upper-Bound Attainment and Concrete Witness -/

/-- Equal-symbol upper-bound attainment for the rectangular waveform (`WCL.tex`, Section III-E,
line 515): for `rectWaveform T_s hT`, when `k' < k` with `0 ≤ τ k - τ k' ≤ T_s` and adjacent
unit-energy pilot symbols coincide (`p k' ⟨l + 1, hl⟩ = p k' l`), equality
`|\bar{p}^l_{k,k'}|^2 = 1` holds in Eq. `\eqref{impracticalproof}`. -/
theorem rectWaveform_effPilot_normSq_eq_one {K L_p : ℕ} (T_s : ℝ) (hT : 0 < T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) {k k' : Fin K} (hk : k' < k)
    {l : Fin L_p} (hl : (l : ℕ) + 1 < L_p)
    (hδ0 : 0 ≤ τ k - τ k') (hδT : τ k - τ k' ≤ T_s)
    (hp1 : Complex.normSq (p k' l) = 1)
    (heq : p k' ⟨(l : ℕ) + 1, hl⟩ = p k' l) :
    Complex.normSq (effPilot (rectWaveform T_s hT) p τ k k' l) = 1 := by
  rw [effPilot_normSq_eq_add_sq_of_eq (rectWaveform T_s hT) p τ hk hl hp1 heq,
    rectWaveform_autocorr_of_nonneg_of_le T_s hT hδ0 hδT,
    rectWaveform_autocorr_of_nonneg_of_le T_s hT (sub_nonneg.mpr hδT) (sub_le_self T_s hδ0)]
  have hsum : (1 - (τ k - τ k') / T_s) + (1 - (T_s - (τ k - τ k')) / T_s) = 1 := by
    field_simp
    ring
  rw [hsum, one_pow]

/-- Unconditional non-degenerate concrete witness (`K = 3`, `L_p = 4`, `T_s = 1`,
`rectWaveform 1 one_pos`, strictly increasing delays `τ = ![0, 1 / 4, 1 / 2]`, positive noise
precision `lamHat = 1`, and positive backward variances `vBwd = ![1 / 2, 1 / 3, 1 / 4]`)
verifying both upper-bound attainment `|\bar{p}^l_{k,k'}|^2 = 1` for constant unit-energy pilots
and strict SINR improvement `sinrSyn < sinrAsy` for non-constant unit-energy pilots. -/
theorem sinrDeterministic_concrete_witness :
    let w := rectWaveform 1 one_pos
    let τ : Fin 3 → ℝ := ![0, 1 / 4, 1 / 2]
    let lamHat : ℝ := 1
    let vBwd : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 4]
    let pConst : Fin 3 → Fin 4 → ℂ :=
      fun k _ ↦ if k = 0 then 1 else if k = 1 then Complex.I else -1
    let pAlt : Fin 3 → Fin 4 → ℂ :=
      fun _ l ↦ if (l : ℕ) % 2 = 0 then 1 else -1
    StrictMono τ ∧
      (∀ k₁ k₂ : Fin 3, |τ k₁ - τ k₂| < 1) ∧
      (∀ k' l', Complex.normSq (pConst k' l') = 1) ∧
      (∀ k' l', Complex.normSq (pAlt k' l') = 1) ∧
      (∀ {k k' : Fin 3}, k' < k → ∀ {l : Fin 4}, (l : ℕ) + 1 < 4 →
        Complex.normSq (effPilot w pConst τ k k' l) = 1) ∧
      sinrSyn pConst lamHat vBwd 2 1 = sinrAsy w pConst τ lamHat vBwd 2 1 ∧
      (∀ k l, sinrSyn pAlt lamHat vBwd k l ≤ sinrAsy w pAlt τ lamHat vBwd k l) ∧
      sinrSyn pAlt lamHat vBwd 2 1 < sinrAsy w pAlt τ lamHat vBwd 2 1 := by
  intro w τ lamHat vBwd pConst pAlt
  have hmono : StrictMono τ := fun i j hij ↦ by
    (fin_cases i <;> fin_cases j <;> simp_all [τ]); norm_num
  have hspread : ∀ k₁ k₂ : Fin 3, |τ k₁ - τ k₂| < 1 := fun k₁ k₂ ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> simp [τ] <;> norm_num
  have hpConst1 : ∀ k' l', Complex.normSq (pConst k' l') = 1 := fun k' l' ↦ by
    fin_cases k' <;> simp [pConst]
  have hpAlt1 : ∀ k' l', Complex.normSq (pAlt k' l') = 1 := fun k' l' ↦ by
    fin_cases l' <;> simp [pAlt]
  have hAttain : ∀ {k k' : Fin 3}, k' < k → ∀ {l : Fin 4}, (l : ℕ) + 1 < 4 →
      Complex.normSq (effPilot w pConst τ k k' l) = 1 := by
    intro k k' hk l hl
    have hδ0 : 0 ≤ τ k - τ k' := sub_nonneg.mpr (hmono hk).le
    have hδT : τ k - τ k' ≤ 1 := (abs_lt.mp (hspread k k')).2.le
    exact rectWaveform_effPilot_normSq_eq_one 1 one_pos pConst τ hk hl hδ0 hδT
      (hpConst1 k' l) (by simp [pConst])
  have hSinrEq : sinrSyn pConst lamHat vBwd 2 1 = sinrAsy w pConst τ lamHat vBwd 2 1 := by
    rw [sinrSyn_def, sinrAsy_def, effPilot_self, hpConst1 2 1]
    congr 2
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hne : k' ≠ 2 := Finset.ne_of_mem_erase hk'
    have hklt : k' < (2 : Fin 3) := lt_of_le_of_ne (Fin.le_last k') hne
    rw [hpConst1 k' 1, hAttain hklt (by decide)]
  have hDom : ∀ k l, sinrSyn pAlt lamHat vBwd k l ≤ sinrAsy w pAlt τ lamHat vBwd k l := by
    intro k l
    refine sinrSyn_le_sinrAsy_of_unit_energy w pAlt hpAlt1 τ hmono.monotone one_pos k
      (fun k' _ ↦ ?_) l
    fin_cases k' <;> simp [vBwd]
  have hStrict : sinrSyn pAlt lamHat vBwd 2 1 < sinrAsy w pAlt τ lamHat vBwd 2 1 := by
    have h02 : Complex.normSq (effPilot w pAlt τ 2 0 1) = 0 := by
      rw [effPilot_normSq_of_lt_eq w pAlt τ (by decide : (0 : Fin 3) < 2) (by decide : 1 + 1 < 4)]
      have hτ20 : τ 2 - τ 0 = 1 / 2 := by simp [τ]
      rw [hτ20, rectWaveform_autocorr_of_nonneg_of_le 1 one_pos (by norm_num) (by norm_num),
        rectWaveform_autocorr_of_nonneg_of_le 1 one_pos (by norm_num) (by norm_num)]
      simp [pAlt]
      norm_num
    have h12 : Complex.normSq (effPilot w pAlt τ 2 1 1) = 1 / 4 := by
      rw [effPilot_normSq_of_lt_eq w pAlt τ (by decide : (1 : Fin 3) < 2) (by decide : 1 + 1 < 4)]
      have hτ21 : τ 2 - τ 1 = 1 / 4 := by simp [τ]; norm_num
      rw [hτ21, rectWaveform_autocorr_of_nonneg_of_le 1 one_pos (by norm_num) (by norm_num),
        rectWaveform_autocorr_of_nonneg_of_le 1 one_pos (by norm_num) (by norm_num)]
      simp [pAlt]
      norm_num
    have herase : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    rw [sinrSyn_def, sinrAsy_def, effPilot_self, hpAlt1 2 1, herase]
    simp only [Finset.mem_singleton, Fin.isValue, zero_ne_one, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, hpAlt1, mul_one, h02, mul_zero, h12]
    simp [lamHat, vBwd]
    norm_num
  exact ⟨hmono, hspread, hpConst1, hpAlt1, hAttain, hSinrEq, hDom, hStrict⟩

end Papers.arxiv_2305_09954
