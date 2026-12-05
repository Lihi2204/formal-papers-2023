/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Bui, Zichao Di, "A Stochastic ADMM
   Algorithm for Large-Scale Ptychography with Weighted Difference of Anisotropic and Isotropic
   Total Variation", arXiv:2301.02386 (v1), https://arxiv.org/abs/2301.02386, DOI:
   https://doi.org/10.1088/1361-6420/ad2cfa. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02386.PrimalGradientContinuity

/-!
# Pathwise Simultaneous Gradient Subsequence Extraction

Deterministic trajectory-wise subsequence lemma used in the proof of KKT subsequential
convergence (`arXiv:2301.02386v1`, `main.tex`, Appendix B,
Theorem `\ref{thm:kkt}`):

From boundedness of `(ω^t, z^t)`, uniform continuity of the primal-only `ω`-gradient surrogate on
primal closed balls, convergence of `ω^{t+1} - ω^t` and `z^{t+1} - z^t` to `0`, weighted
gradient-square summability with non-summable step sizes, and convergence of the martingale
difference partial sums, extracts a single strictly increasing subsequence `φ : ℕ → ℕ` along which
both `Xω (φ k) → 0` and `Xz (φ k) → 0` simultaneously.

## Main declarations

- `exists_simultaneous_grad_subseq`

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.02386v1`):
- `Theorem \ref{thm:kkt}` (`lines 577–579`, proof `lines 1182–1334`): pathwise simultaneous
  subsequence extraction `exists_simultaneous_grad_subseq` resolving the two-subsequence gap at
  `lines 1209–1213`.
-/

public section

open Filter Set MeasureTheory
open scoped BigOperators Real Topology

namespace Papers.arxiv_2301_02386

section SimultaneousSubsequence

private lemma sum_Ico_norm_lt_of_tendsto {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {L : E}
    (hlim : Tendsto (fun T ↦ ∑ k ∈ Finset.range T, u k) atTop (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ a b : ℕ, T₀ ≤ a → a ≤ b → ‖∑ k ∈ Finset.Ico a b, u k‖ < ε := by
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  refine ⟨T₀, fun a b ha hab ↦ ?_⟩
  have hico : ∑ k ∈ Finset.Ico a b, u k =
      ((∑ k ∈ Finset.range b, u k) - L) - ((∑ k ∈ Finset.range a, u k) - L) := by
    rw [Finset.sum_Ico_eq_sub _ hab]
    abel
  have ha' : ‖(∑ k ∈ Finset.range a, u k) - L‖ < ε / 2 := by
    simpa [Real.dist_eq, dist_eq_norm] using hT₀ a ha
  have hb' : ‖(∑ k ∈ Finset.range b, u k) - L‖ < ε / 2 := by
    simpa [Real.dist_eq, dist_eq_norm] using hT₀ b (ha.trans hab)
  rw [hico]
  exact (norm_sub_le _ _).trans_lt (by linarith)

private lemma sum_Ico_nonneg_lt_of_summable {u : ℕ → ℝ} (hu_nn : ∀ k, 0 ≤ u k)
    (hu_sum : Summable u) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ a b : ℕ, T₀ ≤ a → a ≤ b → ∑ k ∈ Finset.Ico a b, u k < ε := by
  obtain ⟨T₀, hT₀⟩ := sum_Ico_norm_lt_of_tendsto hu_sum.hasSum.tendsto_sum_nat hε
  refine ⟨T₀, fun a b ha hab ↦ ?_⟩
  have h1 := hT₀ a b ha hab
  rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hu_nn k)] at h1

private lemma exists_lt_of_summable_mul_sq {E : Type*} [NormedAddCommGroup E]
    {δ : ℕ → ℝ} {X : ℕ → E}
    (hδ_nn : ∀ t, 0 ≤ δ t) (hδ_nsum : ¬ Summable δ)
    (hsum : Summable (fun t ↦ δ t * ‖X t‖ ^ 2))
    {c : ℝ} (hc : 0 < c) (T : ℕ) :
    ∃ t ≥ T, ‖X t‖ < c := by
  by_contra hnot
  push Not at hnot
  have hshift : Summable (fun k ↦ δ (k + T) * ‖X (k + T)‖ ^ 2) :=
    (summable_nat_add_iff T).mpr hsum
  have hδ_shift : Summable (fun k ↦ δ (k + T)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ hδ_nn _) (fun k ↦ ?_)
      (hshift.const_smul (c ^ 2)⁻¹)
    have hc2 : c ^ 2 ≤ ‖X (k + T)‖ ^ 2 :=
      pow_le_pow_left₀ hc.le (hnot (k + T) (Nat.le_add_left T k)) 2
    have hmul : c ^ 2 * δ (k + T) ≤ δ (k + T) * ‖X (k + T)‖ ^ 2 := by
      rw [mul_comm (δ (k + T))]
      exact mul_le_mul_of_nonneg_right hc2 (hδ_nn (k + T))
    have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (sq_nonneg c))
    rw [← mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hc).ne', one_mul] at hinv
    simpa [smul_eq_mul] using hinv
  exact hδ_nsum ((summable_nat_add_iff T).mp hδ_shift)

private lemma exists_simultaneous_grad_lt {Eω Ez : Type*}
    [NormedAddCommGroup Eω] [NormedSpace ℝ Eω]
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    {ω : ℕ → Eω} {z : ℕ → Ez} {Xω gω : ℕ → Eω} {Xz gz : ℕ → Ez}
    {δω δz : ℕ → ℝ} {gradPrimal : Eω × Ez → Eω} {C : ℝ}
    (hω_bdd : ∀ t, ‖ω t‖ ≤ C) (hz_bdd : ∀ t, ‖z t‖ ≤ C)
    (huc : UniformContinuousOn gradPrimal (Metric.closedBall 0 C ×ˢ Metric.closedBall 0 C))
    (hdiff : Tendsto (fun t ↦ Xω t - gradPrimal (ω t, z t)) atTop (𝓝 0))
    (hω_step : ∀ t, ω (t + 1) - ω t = -(δω t • gω t))
    (hz_step : ∀ t, z (t + 1) - z t = -(δz t • gz t))
    (hω_lim0 : Tendsto (fun t ↦ ω (t + 1) - ω t) atTop (𝓝 0))
    (hz_lim0 : Tendsto (fun t ↦ z (t + 1) - z t) atTop (𝓝 0))
    (hδω_nn : ∀ t, 0 ≤ δω t) (hδω_nsum : ¬ Summable δω)
    (hδω_sum : Summable (fun t ↦ δω t * ‖Xω t‖ ^ 2))
    (hδz_nn : ∀ t, 0 ≤ δz t) (hδz_nsum : ¬ Summable δz)
    (hδz_sum : Summable (fun t ↦ δz t * ‖Xz t‖ ^ 2))
    (hMω : ∃ Lω : Eω,
      Tendsto (fun T ↦ ∑ k ∈ Finset.range T, δω k • (Xω k - gω k)) atTop (𝓝 Lω))
    (hMz : ∃ Lz : Ez,
      Tendsto (fun T ↦ ∑ k ∈ Finset.range T, δz k • (Xz k - gz k)) atTop (𝓝 Lz))
    {ε : ℝ} (hε : 0 < ε) (T₀ : ℕ) :
    ∃ t ≥ T₀, ‖Xω t‖ < ε ∧ ‖Xz t‖ < ε := by
  by_contra hnot
  push Not at hnot
  have hge_or : ∀ t ≥ T₀, ε ≤ ‖Xω t‖ ∨ ε ≤ ‖Xz t‖ := fun t ht ↦ by
    by_cases hω : ‖Xω t‖ < ε
    · exact Or.inr (hnot t ht hω)
    · exact Or.inl (not_lt.mp hω)
  let f : ℕ → Eω := fun t ↦ gradPrimal (ω t, z t)
  have hmem_ball : ∀ t, (ω t, z t) ∈ Metric.closedBall 0 C ×ˢ Metric.closedBall 0 C := fun t ↦
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hω_bdd t,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hz_bdd t⟩
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc (ε / 8) (by positivity)
  obtain ⟨Lω, hLω⟩ := hMω
  obtain ⟨Lz, hLz⟩ := hMz
  obtain ⟨Ta, hTa⟩ := Metric.tendsto_atTop.mp hdiff (ε / 8) (by positivity)
  obtain ⟨Tb1, hTb1⟩ := Metric.tendsto_atTop.mp hω_lim0 η hη_pos
  obtain ⟨Tb2, hTb2⟩ := Metric.tendsto_atTop.mp hz_lim0 η hη_pos
  obtain ⟨Tc, hTc⟩ := sum_Ico_nonneg_lt_of_summable
    (fun k ↦ mul_nonneg (hδω_nn k) (sq_nonneg _)) hδω_sum
    (mul_pos (div_pos hε zero_lt_four) (half_pos hη_pos))
  obtain ⟨Td, hTd⟩ := sum_Ico_nonneg_lt_of_summable
    (fun k ↦ mul_nonneg (hδz_nn k) (sq_nonneg _)) hδz_sum (mul_pos hε (half_pos hη_pos))
  obtain ⟨Te, hTe⟩ := sum_Ico_norm_lt_of_tendsto hLω (half_pos hη_pos)
  obtain ⟨Tf, hTf⟩ := sum_Ico_norm_lt_of_tendsto hLz (half_pos hη_pos)
  let T₁ := max T₀ (max Ta (max Tb1 (max Tb2 (max Tc (max Td (max Te Tf))))))
  have hT₀_T₁ : T₀ ≤ T₁ := by dsimp only [T₁]; omega
  have hTa_T₁ : Ta ≤ T₁ := by dsimp only [T₁]; omega
  have hTb1_T₁ : Tb1 ≤ T₁ := by dsimp only [T₁]; omega
  have hTb2_T₁ : Tb2 ≤ T₁ := by dsimp only [T₁]; omega
  have hTc_T₁ : Tc ≤ T₁ := by dsimp only [T₁]; omega
  have hTd_T₁ : Td ≤ T₁ := by dsimp only [T₁]; omega
  have hTe_T₁ : Te ≤ T₁ := by dsimp only [T₁]; omega
  have hTf_T₁ : Tf ≤ T₁ := by dsimp only [T₁]; omega
  have hdiff_lt : ∀ t ≥ T₁, ‖Xω t - f t‖ < ε / 8 := fun t ht ↦ by
    simpa [f, dist_zero_right] using hTa t (hTa_T₁.trans ht)
  obtain ⟨t₀, ht₀, hXω_t₀⟩ :=
    exists_lt_of_summable_mul_sq hδω_nn hδω_nsum hδω_sum (by positivity : 0 < ε / 4) T₁
  obtain ⟨t₁, ht₁, hXz_t₁⟩ :=
    exists_lt_of_summable_mul_sq hδz_nn hδz_nsum hδz_sum hε t₀
  have hXω_t₁ : ε ≤ ‖Xω t₁‖ :=
    (hge_or t₁ (hT₀_T₁.trans (ht₀.trans ht₁))).resolve_right (not_le_of_gt hXz_t₁)
  have hf_t₀ : ‖f t₀‖ < 3 * ε / 8 := by
    have htri : ‖f t₀‖ ≤ ‖Xω t₀‖ + ‖Xω t₀ - f t₀‖ := by
      have h := norm_sub_le (Xω t₀) (Xω t₀ - f t₀)
      rwa [sub_sub_cancel] at h
    linarith [hdiff_lt t₀ ht₀]
  have hf_t₁ : 7 * ε / 8 < ‖f t₁‖ := by
    have htri : ‖Xω t₁‖ ≤ ‖f t₁‖ + ‖Xω t₁ - f t₁‖ := by
      have h := norm_add_le (f t₁) (Xω t₁ - f t₁)
      rwa [add_sub_cancel] at h
    linarith [hdiff_lt t₁ (ht₀.trans ht₁)]
  let S_hi : Finset ℕ := (Finset.Icc t₀ t₁).filter (fun t ↦ 3 * ε / 4 ≤ ‖f t‖)
  have hS_hi_ne : S_hi.Nonempty :=
    ⟨t₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht₁, le_rfl⟩, by linarith⟩⟩
  let b : ℕ := S_hi.min' hS_hi_ne
  have hb_mem : b ∈ S_hi := Finset.min'_mem S_hi hS_hi_ne
  have hb_Icc : t₀ ≤ b ∧ b ≤ t₁ := Finset.mem_Icc.mp (Finset.mem_filter.mp hb_mem).1
  have hb_norm : 3 * ε / 4 ≤ ‖f b‖ := (Finset.mem_filter.mp hb_mem).2
  have ht₀_lt_b : t₀ < b := lt_of_le_of_ne hb_Icc.1 fun heq ↦ by
    have : 3 * ε / 4 ≤ ‖f t₀‖ := heq ▸ hb_norm
    linarith
  have hb_min : ∀ k, t₀ ≤ k → k < b → ‖f k‖ < 3 * ε / 4 := fun k hk1 hk2 ↦ by
    by_contra hnot_lt
    push Not at hnot_lt
    have hk_mem : k ∈ S_hi := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hk1, hk2.le.trans hb_Icc.2⟩, hnot_lt⟩
    exact absurd (Finset.min'_le S_hi k hk_mem) (not_le_of_gt hk2)
  let S_lo : Finset ℕ := (Finset.Ico t₀ b).filter (fun t ↦ ‖f t‖ < ε / 2)
  have hS_lo_ne : S_lo.Nonempty :=
    ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, ht₀_lt_b⟩, by linarith⟩⟩
  let a : ℕ := S_lo.max' hS_lo_ne
  have ha_mem : a ∈ S_lo := Finset.max'_mem S_lo hS_lo_ne
  have ha_Ico : t₀ ≤ a ∧ a < b := Finset.mem_Ico.mp (Finset.mem_filter.mp ha_mem).1
  have ha_norm : ‖f a‖ < ε / 2 := (Finset.mem_filter.mp ha_mem).2
  have ha_max : ∀ k, a < k → k < b → ε / 2 ≤ ‖f k‖ := fun k hk1 hk2 ↦ by
    by_contra hnot_ge
    push Not at hnot_ge
    have hk_mem : k ∈ S_lo := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨ha_Ico.1.trans hk1.le, hk2⟩, hnot_ge⟩
    exact absurd (Finset.le_max' S_lo k hk_mem) (not_le_of_gt hk1)
  have hf_succ_diff : ‖f (a + 1) - f a‖ < ε / 8 := by
    have hωa : dist (ω (a + 1)) (ω a) < η := by
      simpa [dist_zero_right, dist_eq_norm] using hTb1 a (hTb1_T₁.trans (ht₀.trans ha_Ico.1))
    have hza : dist (z (a + 1)) (z a) < η := by
      simpa [dist_zero_right, dist_eq_norm] using hTb2 a (hTb2_T₁.trans (ht₀.trans ha_Ico.1))
    have hpair : dist (ω (a + 1), z (a + 1)) (ω a, z a) < η :=
      (max_lt_iff.mpr ⟨hωa, hza⟩)
    simpa [f, dist_eq_norm] using hη _ (hmem_ball (a + 1)) _ (hmem_ball a) hpair
  have hf_a1 : ‖f (a + 1)‖ < 5 * ε / 8 := by
    have htri : ‖f (a + 1)‖ ≤ ‖f a‖ + ‖f (a + 1) - f a‖ := by
      have h := norm_add_le (f a) (f (a + 1) - f a)
      rwa [add_sub_cancel] at h
    linarith
  have ha1_le_b : a + 1 ≤ b := ha_Ico.2
  have hf_jump : ε / 8 ≤ ‖f b - f (a + 1)‖ := by
    have htri : ‖f b‖ ≤ ‖f (a + 1)‖ + ‖f b - f (a + 1)‖ := by
      have h := norm_add_le (f (a + 1)) (f b - f (a + 1))
      rwa [add_sub_cancel] at h
    linarith
  have hstep_gap : η ≤ ‖ω b - ω (a + 1)‖ ∨ η ≤ ‖z b - z (a + 1)‖ := by
    by_contra hboth
    push Not at hboth
    have hpair : dist (ω b, z b) (ω (a + 1), z (a + 1)) < η := by
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
      exact hboth
    have hlt := hη _ (hmem_ball b) _ (hmem_ball (a + 1)) hpair
    rw [dist_eq_norm] at hlt
    linarith
  have hω_trap : ‖ω b - ω (a + 1)‖ < η := by
    have htel : ω b - ω (a + 1) =
        ∑ k ∈ Finset.Ico (a + 1) b, (δω k • (Xω k - gω k)) -
        ∑ k ∈ Finset.Ico (a + 1) b, (δω k • Xω k) := by
      have h1 : ω b - ω (a + 1) = ∑ k ∈ Finset.Ico (a + 1) b, (ω (k + 1) - ω k) := by
        rw [Finset.sum_Ico_eq_sub _ ha1_le_b, Finset.sum_range_sub, Finset.sum_range_sub]
        abel
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hω_step k, smul_sub]
      abel
    have hm1 : ‖∑ k ∈ Finset.Ico (a + 1) b, δω k • (Xω k - gω k)‖ < η / 2 :=
      hTe (a + 1) b (hTe_T₁.trans (ht₀.trans (ha_Ico.1.trans (Nat.le_succ a)))) ha1_le_b
    have hterm_le : ∑ k ∈ Finset.Ico (a + 1) b, δω k * ‖Xω k‖ ≤
        (4 / ε) * ∑ k ∈ Finset.Ico (a + 1) b, δω k * ‖Xω k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_ico := Finset.mem_Ico.mp hk
      have hk_T1 : T₁ ≤ k := ht₀.trans (ha_Ico.1.trans (Nat.le_trans (Nat.le_succ a) hk_ico.1))
      have hfk_ge : ε / 2 ≤ ‖f k‖ := ha_max k (Nat.lt_of_succ_le hk_ico.1) hk_ico.2
      have hX_ge : ε / 4 ≤ ‖Xω k‖ := by
        have htri : ‖f k‖ ≤ ‖Xω k‖ + ‖Xω k - f k‖ := by
          have h := norm_sub_le (Xω k) (Xω k - f k)
          rwa [sub_sub_cancel] at h
        linarith [hdiff_lt k hk_T1]
      have hsq_le : ‖Xω k‖ ≤ (4 / ε) * ‖Xω k‖ ^ 2 := by
        have h1 : (ε / 4) * ‖Xω k‖ ≤ ‖Xω k‖ * ‖Xω k‖ :=
          mul_le_mul_of_nonneg_right hX_ge (norm_nonneg _)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / ε)
        have hid : 4 / ε * (ε / 4 * ‖Xω k‖) = ‖Xω k‖ := by field_simp [hε.ne']
        rw [hid, ← sq] at h2
        exact h2
      have hmul := mul_le_mul_of_nonneg_left hsq_le (hδω_nn k)
      linarith
    have hsum_sq : ∑ k ∈ Finset.Ico (a + 1) b, δω k * ‖Xω k‖ ^ 2 < (ε / 4) * (η / 2) :=
      hTc (a + 1) b (hTc_T₁.trans (ht₀.trans (ha_Ico.1.trans (Nat.le_succ a)))) ha1_le_b
    have hm2 : ‖∑ k ∈ Finset.Ico (a + 1) b, δω k • Xω k‖ < η / 2 := by
      have hn : ‖∑ k ∈ Finset.Ico (a + 1) b, δω k • Xω k‖ ≤
          ∑ k ∈ Finset.Ico (a + 1) b, δω k * ‖Xω k‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (hδω_nn k)]
      have hlt2 : (4 / ε) * ∑ k ∈ Finset.Ico (a + 1) b, δω k * ‖Xω k‖ ^ 2 <
          (4 / ε) * ((ε / 4) * (η / 2)) :=
        mul_lt_mul_of_pos_left hsum_sq (by positivity)
      have hid : (4 / ε) * ((ε / 4) * (η / 2)) = η / 2 := by field_simp [hε.ne']
      linarith
    rw [htel]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hz_trap : ‖z b - z (a + 1)‖ < η := by
    have htel : z b - z (a + 1) =
        ∑ k ∈ Finset.Ico (a + 1) b, (δz k • (Xz k - gz k)) -
        ∑ k ∈ Finset.Ico (a + 1) b, (δz k • Xz k) := by
      have h1 : z b - z (a + 1) = ∑ k ∈ Finset.Ico (a + 1) b, (z (k + 1) - z k) := by
        rw [Finset.sum_Ico_eq_sub _ ha1_le_b, Finset.sum_range_sub, Finset.sum_range_sub]
        abel
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hz_step k, smul_sub]
      abel
    have hm1 : ‖∑ k ∈ Finset.Ico (a + 1) b, δz k • (Xz k - gz k)‖ < η / 2 :=
      hTf (a + 1) b (hTf_T₁.trans (ht₀.trans (ha_Ico.1.trans (Nat.le_succ a)))) ha1_le_b
    have hterm_le : ∑ k ∈ Finset.Ico (a + 1) b, δz k * ‖Xz k‖ ≤
        (1 / ε) * ∑ k ∈ Finset.Ico (a + 1) b, δz k * ‖Xz k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_ico := Finset.mem_Ico.mp hk
      have hk_T1 : T₁ ≤ k := ht₀.trans (ha_Ico.1.trans (Nat.le_trans (Nat.le_succ a) hk_ico.1))
      have hfk_lt : ‖f k‖ < 3 * ε / 4 :=
        hb_min k (ha_Ico.1.trans (Nat.le_trans (Nat.le_succ a) hk_ico.1)) hk_ico.2
      have hX_lt : ‖Xω k‖ < ε := by
        have htri : ‖Xω k‖ ≤ ‖f k‖ + ‖Xω k - f k‖ := by
          have h := norm_add_le (f k) (Xω k - f k)
          rwa [add_sub_cancel] at h
        linarith [hdiff_lt k hk_T1]
      have hXz_ge : ε ≤ ‖Xz k‖ :=
        (hge_or k (hT₀_T₁.trans hk_T1)).resolve_left (not_le_of_gt hX_lt)
      have hsq_le : ‖Xz k‖ ≤ (1 / ε) * ‖Xz k‖ ^ 2 := by
        have h1 : ε * ‖Xz k‖ ≤ ‖Xz k‖ * ‖Xz k‖ :=
          mul_le_mul_of_nonneg_right hXz_ge (norm_nonneg _)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / ε)
        have hid : 1 / ε * (ε * ‖Xz k‖) = ‖Xz k‖ := by field_simp [hε.ne']
        rw [hid, ← sq] at h2
        exact h2
      have hmul := mul_le_mul_of_nonneg_left hsq_le (hδz_nn k)
      linarith
    have hsum_sq : ∑ k ∈ Finset.Ico (a + 1) b, δz k * ‖Xz k‖ ^ 2 < ε * (η / 2) :=
      hTd (a + 1) b (hTd_T₁.trans (ht₀.trans (ha_Ico.1.trans (Nat.le_succ a)))) ha1_le_b
    have hm2 : ‖∑ k ∈ Finset.Ico (a + 1) b, δz k • Xz k‖ < η / 2 := by
      have hn : ‖∑ k ∈ Finset.Ico (a + 1) b, δz k • Xz k‖ ≤
          ∑ k ∈ Finset.Ico (a + 1) b, δz k * ‖Xz k‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (hδz_nn k)]
      have hlt2 : (1 / ε) * ∑ k ∈ Finset.Ico (a + 1) b, δz k * ‖Xz k‖ ^ 2 <
          (1 / ε) * (ε * (η / 2)) :=
        mul_lt_mul_of_pos_left hsum_sq (by positivity)
      have hid : (1 / ε) * (ε * (η / 2)) = η / 2 := by field_simp [hε.ne']
      linarith
    rw [htel]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  rcases hstep_gap with h1 | h2
  · linarith
  · linarith

/-- Pathwise extraction of a single strictly increasing subsequence `φ : ℕ → ℕ` along which both
`Xω (φ k) → 0` and `Xz (φ k) → 0` simultaneously, combining weighted gradient-square summability,
non-summable step sizes, martingale-difference partial sums, and uniform continuity of the
primal-only `ω`-gradient surrogate. -/
theorem exists_simultaneous_grad_subseq {Eω Ez : Type*}
    [NormedAddCommGroup Eω] [NormedSpace ℝ Eω]
    [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    {ω : ℕ → Eω} {z : ℕ → Ez} {Xω gω : ℕ → Eω} {Xz gz : ℕ → Ez}
    {δω δz : ℕ → ℝ} {gradPrimal : Eω × Ez → Eω} {C : ℝ}
    (hω_bdd : ∀ t, ‖ω t‖ ≤ C) (hz_bdd : ∀ t, ‖z t‖ ≤ C)
    (huc : UniformContinuousOn gradPrimal (Metric.closedBall 0 C ×ˢ Metric.closedBall 0 C))
    (hdiff : Tendsto (fun t ↦ Xω t - gradPrimal (ω t, z t)) atTop (𝓝 0))
    (hω_step : ∀ t, ω (t + 1) - ω t = -(δω t • gω t))
    (hz_step : ∀ t, z (t + 1) - z t = -(δz t • gz t))
    (hω_lim0 : Tendsto (fun t ↦ ω (t + 1) - ω t) atTop (𝓝 0))
    (hz_lim0 : Tendsto (fun t ↦ z (t + 1) - z t) atTop (𝓝 0))
    (hδω_nn : ∀ t, 0 ≤ δω t) (hδω_nsum : ¬ Summable δω)
    (hδω_sum : Summable (fun t ↦ δω t * ‖Xω t‖ ^ 2))
    (hδz_nn : ∀ t, 0 ≤ δz t) (hδz_nsum : ¬ Summable δz)
    (hδz_sum : Summable (fun t ↦ δz t * ‖Xz t‖ ^ 2))
    (hMω : ∃ Lω : Eω,
      Tendsto (fun T ↦ ∑ k ∈ Finset.range T, δω k • (Xω k - gω k)) atTop (𝓝 Lω))
    (hMz : ∃ Lz : Ez,
      Tendsto (fun T ↦ ∑ k ∈ Finset.range T, δz k • (Xz k - gz k)) atTop (𝓝 Lz)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ Xω (φ k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ Xz (φ k)) atTop (𝓝 0) := by
  have hfreq : ∀ ε > 0, ∀ T₀ : ℕ, ∃ t ≥ T₀, ‖Xω t‖ < ε ∧ ‖Xz t‖ < ε := fun ε hε T₀ ↦
    exists_simultaneous_grad_lt hω_bdd hz_bdd huc hdiff hω_step hz_step hω_lim0 hz_lim0
      hδω_nn hδω_nsum hδω_sum hδz_nn hδz_nsum hδz_sum hMω hMz hε T₀
  let chooseNext : ℕ → ℕ → ℕ := fun k T ↦
    Classical.choose (hfreq (1 / (k + 1 : ℝ)) (by positivity) T)
  have hchoose_ge : ∀ k T, T ≤ chooseNext k T := fun k T ↦
    (Classical.choose_spec (hfreq (1 / (k + 1 : ℝ)) (by positivity) T)).1
  have hchoose_lt : ∀ k T,
      ‖Xω (chooseNext k T)‖ < 1 / (k + 1 : ℝ) ∧ ‖Xz (chooseNext k T)‖ < 1 / (k + 1 : ℝ) :=
    fun k T ↦ (Classical.choose_spec (hfreq (1 / (k + 1 : ℝ)) (by positivity) T)).2
  let φ : ℕ → ℕ := Nat.rec (chooseNext 0 0) (fun k prev ↦ chooseNext (k + 1) (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hchoose_ge (k + 1) (φ k + 1))
  have hφ_lt : ∀ k, ‖Xω (φ k)‖ < 1 / (k + 1 : ℝ) ∧ ‖Xz (φ k)‖ < 1 / (k + 1 : ℝ) := fun k ↦ by
    cases k with
    | zero => simpa [φ] using hchoose_lt 0 0
    | succ k => simpa [φ] using hchoose_lt (k + 1) (φ k + 1)
  refine ⟨φ, hφ_strict, ?_, ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hφ_lt k).1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hφ_lt k).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat

end SimultaneousSubsequence

end Papers.arxiv_2301_02386
