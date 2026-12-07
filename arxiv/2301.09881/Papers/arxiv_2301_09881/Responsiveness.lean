module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lewis-Pye, Ittai Abraham, "Fever:
   Optimal Responsive View Synchronisation", arXiv:2301.09881, https://arxiv.org/abs/2301.09881.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09881.CoreLemmas

import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fever: Optimistic Responsiveness Between Consecutive Honest Leaders (Section 5.1)

This module formalizes Section 5.1 ("A note on optimistic responsiveness and Byzantine leaders",
lines 500–506) of Andrew Lewis-Pye and Ittai Abraham, *Fever: Optimal Responsive View
Synchronisation* (`arXiv:2301.09881`).

## Main results

* `FeverExecution.section5_1_consecutive_honest_leaders`: For an initial view `v` with correct
  `lead(v)` and `t(v) ≥ GST`, letting `v' = v + (f* + 1) * k` be the least initial view `> v`
  with correct leader (with `f*` Byzantine-led initial views in `(v, v')`), even when `f > 0`:
  1. `lead(v)` produces a QC for `v` at `tp` and `lead(v')` produces a QC for `v'` at `tp'` with
     `tp' - tp ≤ 3 * k * x * Δ * f* + 2 * k * (k * (x + 1) + 2) * δ = O(f* * Δ + δ)`; and
  2. Correct processors send at most `(f* + 4) * n = O(f* * n + n)` Fever protocol words in
     `(tp + δ, tp']`.
-/

public section

namespace Papers.arxiv_2301_09881

namespace FeverExecution

variable {P : FeverParams} (E : FeverExecution P)

/-- Helper for Section 5.1 (`f* = 0`): when `v` and `v + k` both have correct leaders and
`t(v) ≥ GST`, and `(k * (x + 1) + 2) * δ ≤ Γ`, all `k` views `v, v + 1, ..., v + k - 1` complete
at network speed, so `lead(v + k)` produces a QC for `v + k` within `(k * (x + 1) + 1) * δ` of
`tp` (the QC production time of `v`). -/
private theorem consecutive_honest_small_delta {v : ℕ} (hv : P.IsInitial v)
    (hlead : P.lead v ∉ E.byzantine) (hlead_next : P.lead (v + P.k) ∉ E.byzantine)
    (hgst : E.gst ≤ E.tView v) {tp : ℝ} (hprod : E.qcProd v = some tp)
    (hsmall : ((P.k : ℝ) * (P.x + 1) + 2) * E.δ ≤ P.Γ) :
    ∃ tp', E.qcProd (v + P.k) = some tp' ∧
      tp' - tp ≤ ((P.k : ℝ) * (P.x + 1) + 1) * E.δ := by
  have hx2_lt_Γ : (P.x + 2) * E.δ < P.Γ := by
    have hk3 : (3 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk
    have hcoeff : P.x + 2 < (P.k : ℝ) * (P.x + 1) + 2 := by nlinarith [P.hx]
    have hmul := mul_lt_mul_of_pos_right hcoeff E.hδ_pos
    linarith
  have htp_gt_tv : E.tView v < tp := by
    obtain ⟨⟨S, hSc, hSsign⟩, _⟩ := E.hqc_prod_valid v tp hlead hprod
    obtain ⟨q, hq⟩ := Finset.card_pos.mp
      (by have := card_correct_quorum_ge E.hbyz hSc; omega : 0 < (S \ E.byzantine).card)
    simp only [Finset.mem_sdiff] at hq
    obtain ⟨ts, hts0, hts_lt, hqview⟩ := hSsign q hq.1 hq.2
    have := E.tView_le hq.2 v
    have := E.toRawTrace.reachTime_le_of_clock_ge hts0 (E.toRawTrace.view_eq_some_clock_ge hqview)
    linarith
  have htp_gst : E.gst ≤ tp := le_trans hgst (le_of_lt htp_gt_tv)
  have htp_le_s0 : ∀ h0 : E.toRawTrace.HasCorrectQC v, tp ≤ E.toRawTrace.firstQCTime h0 := by
    intro h0
    obtain ⟨p, hp, hqcp⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime h0
    obtain ⟨tp', hprod', htp'_le⟩ := E.hqc_honest_origin p v _ hp hlead hqcp
    rw [hprod] at hprod'; injection hprod' with heq; rwa [← heq] at htp'_le
  -- Tight bound: `tp ≤ t(v) + Γ + (x + 2) * δ`
  have htp_tight : tp ≤ E.tView v + P.Γ + (P.x + 2) * E.δ := by
    obtain ⟨ts, hvcSent, hts_le⟩ := E.initial_view_vc_sent_by hv hlead
    have hmax : max E.gst (E.tView v + P.Γ) = E.tView v + P.Γ :=
      max_eq_right (by linarith [P.hΓ_pos])
    rw [hmax] at hts_le
    set τ₀ := E.tView v + P.Γ + 2 * E.δ
    by_cases hearly : ∃ h0 : E.toRawTrace.HasCorrectQC v,
        E.toRawTrace.firstQCTime h0 ≤ τ₀ + P.x * E.δ
    · obtain ⟨h0, hs0_le⟩ := hearly
      have := htp_le_s0 h0
      linarith
    · push Not at hearly
      obtain ⟨_, hrcvs⟩ := E.hvc_broadcast v ts hlead hvcSent
      have hτ₀_gst : E.gst ≤ τ₀ := by linarith [P.hΓ_pos, E.hδ_pos]
      have htk_gt : τ₀ + P.x * E.δ < E.tView (v + P.k) := by
        obtain ⟨_, _, hcase⟩ := E.lemma3_next_initial_view_time hv
        rcases hcase with hbase | ⟨j, hjk, hj, hjeq⟩
        · have hk3 : (3 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk
          nlinarith [P.hΓ_pos]
        · have hdiff0 : 0 ≤ ((P.k - 1 - j : ℕ) : ℝ) * P.Γ :=
            mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.hΓ_pos)
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · have := hearly hj; linarith
          · obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hv hjpos hjk hj
            have := hearly h0; linarith
      have hcompl := E.hview_completion v τ₀ (correctSet P E.byzantine) hlead hτ₀_gst
        (card_correctSet_ge E.hbyz) (fun q hq => mem_correctSet_iff.mp hq)
        (fun q hq τ' h1 h2 _ => by
          rw [mem_correctSet_iff] at hq
          obtain ⟨r, hvcr, hr_le⟩ := hrcvs q hq
          have hr_le' : r ≤ τ' := by
            have : max E.gst ts ≤ E.tView v + P.Γ + E.δ :=
              max_le (by linarith [P.hΓ_pos, E.hδ_pos]) hts_le
            linarith
          have hclk := E.toRawTrace.vc_le_clock hvcr hr_le'
          obtain ⟨w, hw, _⟩ := E.toRawTrace.le_view_of_isInitial_clock_le hv (by linarith)
          have hτ'0 : 0 ≤ τ' := le_trans E.hgst (le_trans hτ₀_gst h1)
          have hw_lt : w < v + P.k := (E.view_lt_of_lt_tView hq hτ'0 (lt_trans h2 htk_gt)).2 w hw
          have hw_eq : w = v := by
            by_contra hne
            have hnotInit : ¬ P.IsInitial w := by
              have hweq : w = v + (w - v) := by omega
              rw [hweq]; exact P.not_isInitial_add hv (by omega) (by omega)
            rcases E.toRawTrace.view_eq_some_cases hw with ⟨hi, _⟩ | ⟨u', r', heq, hqcu', hr'⟩
            · exact absurd hi hnotInit
            · have hju' : u' - v < P.k := by omega
              have hu'eq : u' = v + (u' - v) := by omega
              rw [hu'eq] at hqcu'
              have hqcu := E.toRawTrace.hasCorrectQC_of_qcRecv hq hqcu'
              have hsu_le := le_trans (E.toRawTrace.firstQCTime_le hqcu hq hqcu') hr'
              rcases Nat.eq_zero_or_pos (u' - v) with h0 | hpos
              · have heq0 : v = v + (u' - v) := by omega
                have hqc0 : E.toRawTrace.HasCorrectQC v := by rw [heq0]; exact hqcu
                have hcong := E.toRawTrace.firstQCTime_congr heq0 hqc0 hqcu
                have := hearly hqc0; linarith
              · obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hv hpos hju' hqcu
                have := hearly h0; linarith
          rwa [hw_eq] at hw)
      obtain ⟨tp', hprod', htp'_le, _⟩ := hcompl
      rw [hprod] at hprod'; injection hprod' with heq; subst heq
      linarith
  -- Induction on `m ∈ [1, k]`: all correct processors reach `≥ v + m` by `tp + ((m-1)*(x+1)+1)*δ`.
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ P.k →
      ∀ q, q ∉ E.byzantine →
        ∃ w, E.toRawTrace.view q (tp + (((m - 1 : ℕ) : ℝ) * (P.x + 1) + 1) * E.δ) = some w ∧
          v + m ≤ w := by
    intro m hm1
    induction m with
    | zero => omega
    | succ m ih =>
      intro hmk
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · intro q hq
        obtain ⟨_, hrcvs⟩ := E.hqc_prod_valid v tp hlead hprod
        obtain ⟨r, hqcr, _, hr_le⟩ := hrcvs q hq
        rw [max_eq_right htp_gst] at hr_le
        have hle' : r ≤ tp + (((1 - 1 : ℕ) : ℝ) * (P.x + 1) + 1) * E.δ := by simp; linarith
        exact E.toRawTrace.le_view_of_qcRecv hqcr hle'
      · have hall_m := ih hmpos (by omega)
        have hmk' : m < P.k := by omega
        have hleadm : P.lead (v + m) ∉ E.byzantine := by rwa [P.lead_add_of_lt hv hmk']
        set τ := tp + (((m - 1 : ℕ) : ℝ) * (P.x + 1) + 1) * E.δ
        have hx1_nonneg : 0 ≤ P.x + 1 := by linarith [P.hx]
        have hτ_gst : E.gst ≤ τ := by
          have : 0 ≤ (((m - 1 : ℕ) : ℝ) * (P.x + 1) + 1) * E.δ :=
            mul_nonneg (by positivity) (le_of_lt E.hδ_pos)
          linarith
        have hτ_step : tp + ((((m + 1) - 1 : ℕ) : ℝ) * (P.x + 1) + 1) * E.δ =
            τ + (P.x + 1) * E.δ := by
          simp only [Nat.add_sub_cancel]
          have hcast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
            have : (m - 1) + 1 = m := by omega
            rw [← this]; push_cast; ring
          dsimp only [τ]
          rw [← hcast]
          ring
        by_cases hqc_m : ∃ hm_qc : E.toRawTrace.HasCorrectQC (v + m),
            E.toRawTrace.firstQCTime hm_qc ≤ τ + P.x * E.δ
        · obtain ⟨hm_qc, hsm_le⟩ := hqc_m
          obtain ⟨p, hp, hqcp⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime hm_qc
          obtain ⟨tpm, hprodm, htpm_le⟩ := E.hqc_honest_origin p (v + m) _ hp hleadm hqcp
          obtain ⟨_, hrcvs⟩ := E.hqc_prod_valid (v + m) tpm hleadm hprodm
          have htpm_le_sm : max E.gst tpm ≤ E.toRawTrace.firstQCTime hm_qc := by
            refine max_le ?_ htpm_le
            obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hv hmpos hmk' hm_qc
            have := htp_le_s0 h0
            linarith
          intro q hq
          obtain ⟨r, hqcr, _, hr_le⟩ := hrcvs q hq
          rw [hτ_step]
          have hle_step : r ≤ τ + (P.x + 1) * E.δ := by linarith
          have h1 := E.toRawTrace.le_view_of_qcRecv hqcr hle_step
          have : v + m + 1 = v + (m + 1) := by omega
          rwa [this] at h1
        · push Not at hqc_m
          have hτx_lt_tk : τ + P.x * E.δ < E.tView (v + P.k) := by
            have hbound_k : τ + P.x * E.δ < tp + P.Γ := by
              have hτ_step' : tp + ((m : ℝ) * (P.x + 1) + 1) * E.δ = τ + (P.x + 1) * E.δ := by
                simpa only [Nat.add_sub_cancel] using hτ_step
              have hm_cast : (m : ℝ) * (P.x + 1) + 1 ≤ (P.k : ℝ) * (P.x + 1) + 1 := by
                have h1 : (m : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast (le_of_lt hmk')
                nlinarith [P.hx]
              have hstep_le : τ + P.x * E.δ ≤ tp + ((m : ℝ) * (P.x + 1) + 1) * E.δ := by
                linarith [E.hδ_pos]
              nlinarith [E.hδ_pos]
            obtain ⟨_, _, hcase⟩ := E.lemma3_next_initial_view_time hv
            rcases hcase with hbase | ⟨i, hik, hi, hieq⟩
            · have hk3 : (3 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk
              nlinarith [P.hΓ_pos]
            · have hdiff0 : 0 ≤ ((P.k - 1 - i : ℕ) : ℝ) * P.Γ :=
                mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.hΓ_pos)
              by_cases him : i < m
              · have h1_le : (1 : ℝ) ≤ ((P.k - 1 - i : ℕ) : ℝ) := by
                  exact_mod_cast (show 1 ≤ P.k - 1 - i by omega)
                have hsi_ge_tp : tp ≤ E.toRawTrace.firstQCTime hi := by
                  rcases Nat.eq_zero_or_pos i with rfl | hipos
                  · exact htp_le_s0 hi
                  · obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hv hipos hik hi
                    exact le_trans (htp_le_s0 h0) (le_of_lt hs0_lt)
                nlinarith [P.hΓ_pos]
              · push Not at him
                rcases eq_or_lt_of_le him with rfl | hlt
                · have := hqc_m hi; linarith
                · obtain ⟨hm_qc, hlt'⟩ := E.firstQCTime_epoch_lt hv hlt hik hi
                  have := hqc_m hm_qc; linarith
          have hcompl := E.hview_completion (v + m) τ (correctSet P E.byzantine) hleadm hτ_gst
            (card_correctSet_ge E.hbyz) (fun q hq => mem_correctSet_iff.mp hq)
            (fun q hq τ' h1 h2 _ => by
              rw [mem_correctSet_iff] at hq
              obtain ⟨w₀, hw₀, hvw₀⟩ := hall_m q hq
              obtain ⟨w, hw, hw₀w⟩ := E.toRawTrace.view_isSome_of_le h1 hw₀
              have hτ'0 : 0 ≤ τ' := le_trans E.hgst (le_trans hτ_gst h1)
              have hw_lt : w < v + P.k :=
                (E.view_lt_of_lt_tView hq hτ'0 (lt_trans h2 hτx_lt_tk)).2 w hw
              have hw_eq : w = v + m := by
                by_contra hne
                have hnotInit : ¬ P.IsInitial w := by
                  have hweq : w = v + (w - v) := by omega
                  rw [hweq]; exact P.not_isInitial_add hv (by omega) (by omega)
                rcases E.toRawTrace.view_eq_some_cases hw with ⟨hi, _⟩ | ⟨u', r', heq, hqcu', hr'⟩
                · exact absurd hi hnotInit
                · have hju' : u' - v < P.k := by omega
                  have hu'eq : u' = v + (u' - v) := by omega
                  rw [hu'eq] at hqcu'
                  have hqcu := E.toRawTrace.hasCorrectQC_of_qcRecv hq hqcu'
                  have hsu_le := le_trans (E.toRawTrace.firstQCTime_le hqcu hq hqcu') hr'
                  rcases eq_or_lt_of_le (show m ≤ u' - v by omega) with hm_eq | hlt_m
                  · have heqm : v + m = v + (u' - v) := by omega
                    have hqcm : E.toRawTrace.HasCorrectQC (v + m) := by rw [heqm]; exact hqcu
                    have hcong := E.toRawTrace.firstQCTime_congr heqm hqcm hqcu
                    have := hqc_m hqcm; linarith
                  · obtain ⟨hm_qc, hlt'⟩ := E.firstQCTime_epoch_lt hv hlt_m hju' hqcu
                    have := hqc_m hm_qc; linarith
              rwa [hw_eq] at hw)
          obtain ⟨_, _, _, hall⟩ := hcompl
          intro q hq
          obtain ⟨r, hqcr, hr_le⟩ := hall q hq
          rw [hτ_step]
          have hle_step : r ≤ τ + (P.x + 1) * E.δ := by linarith [E.hδ_pos]
          have h1 := E.toRawTrace.le_view_of_qcRecv hqcr hle_step
          have : v + m + 1 = v + (m + 1) := by omega
          rwa [this] at h1
  -- Apply `hind` at `m = P.k`: all correct processors are in view `≥ v + k` by `τ_k`.
  have hall_k := hind P.k (by have := P.hk_pos; omega) (le_refl P.k)
  set τ_k := tp + (((P.k - 1 : ℕ) : ℝ) * (P.x + 1) + 1) * E.δ
  have hx1_nonneg : 0 ≤ P.x + 1 := by linarith [P.hx]
  have hτk_gst : E.gst ≤ τ_k := by
    have : 0 ≤ (((P.k - 1 : ℕ) : ℝ) * (P.x + 1) + 1) * E.δ :=
      mul_nonneg (by positivity) (le_of_lt E.hδ_pos)
    linarith
  have hτk_step : τ_k + P.x * E.δ ≤ tp + ((P.k : ℝ) * (P.x + 1) + 1) * E.δ := by
    have hcast : (((P.k - 1 : ℕ) : ℝ) + 1) = (P.k : ℝ) := by
      have : (P.k - 1) + 1 = P.k := by have := P.hk_pos; omega
      rw [← this]; push_cast; ring
    dsimp only [τ_k]
    nlinarith [E.hδ_pos]
  by_cases hqc_k : ∃ hk_qc : E.toRawTrace.HasCorrectQC (v + P.k),
      E.toRawTrace.firstQCTime hk_qc ≤ τ_k + P.x * E.δ
  · obtain ⟨hk_qc, hsk_le⟩ := hqc_k
    obtain ⟨p, hp, hqcp⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime hk_qc
    obtain ⟨tp', hprod', htp'_le⟩ := E.hqc_honest_origin p (v + P.k) _ hp hlead_next hqcp
    exact ⟨tp', hprod', by linarith⟩
  · push Not at hqc_k
    have htvk_ge_tp : tp ≤ E.tView (v + P.k) := by
      obtain ⟨_, _, hcase⟩ := E.lemma3_next_initial_view_time hv
      rcases hcase with hbase | ⟨j, hjk, hj, hjeq⟩
      · have hk3 : (3 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk
        nlinarith [P.hΓ_pos]
      · have hdiff0 : 0 ≤ ((P.k - 1 - j : ℕ) : ℝ) * P.Γ :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.hΓ_pos)
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · have := htp_le_s0 hj; linarith
        · obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hv hjpos hjk hj
          have := htp_le_s0 h0; linarith
    have hv_next_init : P.IsInitial (v + P.k) := P.isInitial_add_k hv
    have hτkx_lt_t2k : τ_k + P.x * E.δ < E.tView (v + P.k + P.k) := by
      obtain ⟨_, _, hcase⟩ := E.lemma3_next_initial_view_time hv_next_init
      rcases hcase with hbase | ⟨j, hjk, hj, hjeq⟩
      · have hk3 : (3 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk
        have hlt_Γ : τ_k + P.x * E.δ < tp + P.Γ := by nlinarith [E.hδ_pos]
        nlinarith [P.hΓ_pos]
      · have hdiff0 : 0 ≤ ((P.k - 1 - j : ℕ) : ℝ) * P.Γ :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.hΓ_pos)
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · have := hqc_k hj; linarith
        · obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hv_next_init hjpos hjk hj
          have := hqc_k h0; linarith
    have hcompl := E.hview_completion (v + P.k) τ_k (correctSet P E.byzantine) hlead_next hτk_gst
      (card_correctSet_ge E.hbyz) (fun q hq => mem_correctSet_iff.mp hq)
      (fun q hq τ' h1 h2 _ => by
        rw [mem_correctSet_iff] at hq
        obtain ⟨w₀, hw₀, hvw₀⟩ := hall_k q hq
        obtain ⟨w, hw, hw₀w⟩ := E.toRawTrace.view_isSome_of_le h1 hw₀
        have hτ'0 : 0 ≤ τ' := le_trans E.hgst (le_trans hτk_gst h1)
        have hw_lt : w < v + P.k + P.k :=
          (E.view_lt_of_lt_tView hq hτ'0 (lt_trans h2 hτkx_lt_t2k)).2 w hw
        have hw_eq : w = v + P.k := by
          by_contra hne
          have hnotInit : ¬ P.IsInitial w := by
            have hweq : w = (v + P.k) + (w - (v + P.k)) := by omega
            rw [hweq]; exact P.not_isInitial_add hv_next_init (by omega) (by omega)
          rcases E.toRawTrace.view_eq_some_cases hw with ⟨hi, _⟩ | ⟨u', r', heq, hqcu', hr'⟩
          · exact absurd hi hnotInit
          · have hju' : u' - (v + P.k) < P.k := by omega
            have hu'eq : u' = (v + P.k) + (u' - (v + P.k)) := by omega
            rw [hu'eq] at hqcu'
            have hqcu := E.toRawTrace.hasCorrectQC_of_qcRecv hq hqcu'
            have hsu_le := le_trans (E.toRawTrace.firstQCTime_le hqcu hq hqcu') hr'
            rcases Nat.eq_zero_or_pos (u' - (v + P.k)) with h0 | hpos
            · have heq0 : v + P.k = (v + P.k) + (u' - (v + P.k)) := by omega
              have hqc0 : E.toRawTrace.HasCorrectQC (v + P.k) := by rw [heq0]; exact hqcu
              have hcong := E.toRawTrace.firstQCTime_congr heq0 hqc0 hqcu
              have := hqc_k hqc0; linarith
            · obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hv_next_init hpos hju' hqcu
              have := hqc_k h0; linarith
        rwa [hw_eq] at hw)
    obtain ⟨tp', hprod', htp'_le, _⟩ := hcompl
    exact ⟨tp', hprod', by linarith⟩

/-- **Section 5.1 (Optimistic Responsiveness Between Consecutive Honest Leaders After GST)**
(lines 500–506 of `arXiv:2301.09881`):
Let `v` be initial with correct `lead(v)` and `t(v) ≥ GST`, and let `v'` be the least initial view
`> v` with correct `lead(v')`, with `f*` initial views in `(v, v')` having Byzantine leaders (so
`v' = v + (f* + 1) * k`). Then (even when `f > 0`):
1. `lead(v)` produces a QC for `v` at `tp` and `lead(v')` produces a QC for `v'` at `tp'` with
   `tp' - tp ≤ 3 * k * x * Δ * f* + 2 * k * (k * (x + 1) + 2) * δ = O(f* * Δ + δ)`; and
2. Between `tp + δ` and `tp'`, correct processors send at most `(f* + 4) * n = O(f* * n + n)`
   Fever protocol words across all views `< V`. -/
theorem section5_1_consecutive_honest_leaders {v fStar : ℕ} (hv : P.IsInitial v)
    (hlead : P.lead v ∉ E.byzantine) (hgst : E.gst ≤ E.tView v)
    (hlead_next : P.lead (v + (fStar + 1) * P.k) ∉ E.byzantine)
    (hbyz_between : ∀ j, 1 ≤ j → j ≤ fStar → P.lead (v + j * P.k) ∈ E.byzantine) :
    ∃ tp tp', E.qcProd v = some tp ∧ E.qcProd (v + (fStar + 1) * P.k) = some tp' ∧
      tp' - tp ≤ 3 * (P.k : ℝ) * P.x * P.Δ * (fStar : ℝ) +
        2 * (P.k : ℝ) * ((P.k : ℝ) * (P.x + 1) + 2) * E.δ ∧
      ∀ V : ℕ, E.toRawTrace.feverWordCount (tp + E.δ) tp' V ≤ (fStar + 4) * P.n := by
  classical
  set v' := v + (fStar + 1) * P.k
  have hv'_init : P.IsInitial v' := by
    rw [P.isInitial_iff_dvd] at hv ⊢
    exact dvd_add hv (dvd_mul_left P.k (fStar + 1))
  have hk0 : 0 < P.k - 2 := by have := P.hk; omega
  obtain ⟨tp, _, hprod, htp_le, _, _, _, _⟩ := E.lemma4_honest_leader_qcs hv hlead hgst hk0
  have hprod_v : E.qcProd v = some tp := hprod
  have htv_lt_tp : E.tView v < tp := by
    obtain ⟨⟨S, hSc, hSsign⟩, _⟩ := E.hqc_prod_valid v tp hlead hprod_v
    obtain ⟨q, hq⟩ := Finset.card_pos.mp
      (by have := card_correct_quorum_ge E.hbyz hSc; omega : 0 < (S \ E.byzantine).card)
    simp only [Finset.mem_sdiff] at hq
    obtain ⟨ts, hts0, hts_lt, hqview⟩ := hSsign q hq.1 hq.2
    have := E.tView_le hq.2 v
    have := E.toRawTrace.reachTime_le_of_clock_ge hts0 (E.toRawTrace.view_eq_some_clock_ge hqview)
    linarith
  have htv'_gt : E.tView v < E.tView v' :=
    E.tView_strict_mono hv'_init (by
      dsimp only [v']
      have := P.hk_pos
      have : 0 < (fStar + 1) * P.k := Nat.mul_pos (Nat.succ_pos fStar) this
      omega)
  have hgst_v' : E.gst ≤ E.tView v' := le_trans hgst (le_of_lt htv'_gt)
  obtain ⟨tp', _, hprod', htp'_le, htk', _, hle_kΓ', _⟩ :=
    E.lemma4_honest_leader_qcs hv'_init hlead_next hgst_v' hk0
  have hprod_v' : E.qcProd v' = some tp' := hprod'
  have htv'_le : E.tView v' ≤ E.tView v + ((fStar + 1 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ := by
    have hstep : ∀ m : ℕ, E.tView (v + m * P.k) ≤ E.tView v + (m : ℝ) * (P.k : ℝ) * P.Γ := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hvm : P.IsInitial (v + m * P.k) := by
          rw [P.isInitial_iff_dvd] at hv ⊢
          exact dvd_add hv (dvd_mul_left P.k m)
        have h3 := (E.lemma3_next_initial_view_time hvm).1
        have heq : v + (m + 1) * P.k = v + m * P.k + P.k := by ring
        rw [heq]
        push_cast
        linarith
    exact hstep (fStar + 1)
  -- Part 1: Latency bound
  have hlat : tp' - tp ≤ 3 * (P.k : ℝ) * P.x * P.Δ * (fStar : ℝ) +
      2 * (P.k : ℝ) * ((P.k : ℝ) * (P.x + 1) + 2) * E.δ := by
    rcases Nat.eq_zero_or_pos fStar with rfl | hfpos
    · have hv'_eq : v' = v + P.k := by dsimp only [v']; ring
      have hlead_k : P.lead (v + P.k) ∉ E.byzantine := by rwa [← hv'_eq]
      by_cases hsmall : ((P.k : ℝ) * (P.x + 1) + 2) * E.δ ≤ P.Γ
      · obtain ⟨tp'', hprod'', hdiff⟩ :=
          E.consecutive_honest_small_delta hv hlead hlead_k hgst hprod_v hsmall
        rw [hv'_eq] at hprod_v'
        rw [hprod_v'] at hprod''; injection hprod'' with heq; subst heq
        have hk3 : (3 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk
        have hx2 : 2 ≤ P.x := P.hx
        have hδ : 0 < E.δ := E.hδ_pos
        have hcoeff : (P.k : ℝ) * (P.x + 1) + 1 ≤
            2 * (P.k : ℝ) * ((P.k : ℝ) * (P.x + 1) + 2) := by
          have hpos : 0 ≤ (P.k : ℝ) * (P.x + 1) + 2 := by positivity
          nlinarith
        have hmul := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hδ)
        simp only [Nat.cast_zero, mul_zero, zero_add]
        linarith
      · push Not at hsmall
        have htp'_le_2k : tp' - tp ≤ 2 * (P.k : ℝ) * P.Γ := by
          have h1 : tp' ≤ E.tView v' + (P.k : ℝ) * P.Γ := le_trans htp'_le hle_kΓ'
          have h2 : E.tView v' ≤ E.tView v + (P.k : ℝ) * P.Γ := by simpa using htv'_le
          linarith
        have hkpos : (0 : ℝ) < (P.k : ℝ) := by exact_mod_cast P.hk_pos
        simp only [Nat.cast_zero, mul_zero, zero_add]
        nlinarith
    · have htp'_bound : tp' - tp ≤ ((fStar + 2 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ := by
        have h1 : tp' ≤ E.tView v' + (P.k : ℝ) * P.Γ := le_trans htp'_le hle_kΓ'
        have h2 : ((fStar + 1 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ + (P.k : ℝ) * P.Γ =
            ((fStar + 2 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ := by push_cast; ring
        linarith
      have hf1 : (1 : ℝ) ≤ (fStar : ℝ) := by exact_mod_cast hfpos
      have h3f : ((fStar + 2 : ℕ) : ℝ) ≤ 3 * (fStar : ℝ) := by push_cast; linarith
      have hkΓ : 0 < (P.k : ℝ) * P.Γ := mul_pos (by exact_mod_cast P.hk_pos) P.hΓ_pos
      have hpos2 : 0 ≤ 2 * (P.k : ℝ) * ((P.k : ℝ) * (P.x + 1) + 2) * E.δ := by
        have hk : (0 : ℝ) < (P.k : ℝ) := by exact_mod_cast P.hk_pos
        have hx : 0 < P.x := by linarith [P.hx]
        have hδ : 0 < E.δ := E.hδ_pos
        positivity
      rw [P.Γ_eq] at htp'_bound hkΓ
      nlinarith
  -- Part 2: Word complexity in `(tp + δ, tp']` is `≤ (f* + 4) * n`
  refine ⟨tp, tp', hprod_v, hprod_v', hlat, fun V => ?_⟩
  rw [E.toRawTrace.feverWordCount_eq]
  have hall_ge : ∀ q, q ∉ E.byzantine →
      ∃ w, E.toRawTrace.view q (tp + E.δ) = some w ∧ v + 1 ≤ w := by
    intro q hq
    obtain ⟨_, hrcvs⟩ := E.hqc_prod_valid v tp hlead hprod_v
    obtain ⟨r, hqcr, _, hr_le⟩ := hrcvs q hq
    rw [max_eq_right (le_trans hgst (le_of_lt htv_lt_tp))] at hr_le
    exact E.toRawTrace.le_view_of_qcRecv hqcr hr_le
  have htp'_le_tk : tp' ≤ E.tView (v' + P.k) := le_trans htp'_le htk'
  let epochs := (Finset.Icc (v / P.k + 1) (v / P.k + fStar + 2)).image (· * P.k)
  have hview_sub : ((correctSet P E.byzantine ×ˢ Finset.range V).filter fun pq =>
      ∃ ts, E.viewMsgSent pq.1 pq.2 = some ts ∧ tp + E.δ < ts ∧ ts ≤ tp') ⊆
      correctSet P E.byzantine ×ˢ epochs := by
    intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_product, mem_correctSet_iff] at hpq ⊢
    rcases hpq with ⟨⟨hq, _⟩, ts, hsent, hts_gt, hts_le⟩
    refine ⟨hq, ?_⟩
    obtain ⟨hu_init, _, hqview⟩ := (E.hviewMsg_rule pq.1 pq.2 ts hq).mp hsent
    have hts0 : 0 ≤ ts := by linarith [E.hgst, hgst, htv_lt_tp, E.hδ_pos]
    have hv_lt : v + 1 ≤ pq.2 := by
      obtain ⟨w₀, hw₀, hvw₀⟩ := hall_ge pq.1 hq
      have := E.view_monotonicity (le_of_lt hts_gt) hw₀ hqview
      omega
    have hu_le : pq.2 ≤ v' + P.k := by
      have hle_tk : ts ≤ E.tView (v' + P.k) := le_trans hts_le htp'_le_tk
      rcases lt_or_eq_of_le hle_tk with hlt | heq
      · exact le_of_lt ((E.view_lt_of_lt_tView hq hts0 hlt).2 pq.2 hqview)
      · rw [heq] at hqview; exact E.lemma2_no_higher_view hq hqview
    simp only [epochs, Finset.mem_image, Finset.mem_Icc]
    refine ⟨pq.2 / P.k, ⟨?_, ?_⟩, ?_⟩
    · have h1 := P.nextInitView_le_of_isInitial hu_init (show v < pq.2 by omega)
      rw [P.nextInitView_eq_add_k hv] at h1
      have h2 := Nat.div_le_div_right h1 (c := P.k)
      rw [Nat.add_div_right _ P.hk_pos] at h2
      exact h2
    · have hv'k : (v' + P.k) / P.k = v / P.k + fStar + 2 := by
        have hv_eq : v = (v / P.k) * P.k := by rw [← P.initView_eq, P.initView_eq_self hv]
        have heq : v' + P.k = (v / P.k + fStar + 2) * P.k := by dsimp only [v']; nlinarith
        rw [heq, Nat.mul_div_cancel _ P.hk_pos]
      rw [← hv'k]
      exact Nat.div_le_div_right hu_le
    · rw [← P.initView_eq, P.initView_eq_self hu_init]
  have hview_card : ((correctSet P E.byzantine ×ˢ Finset.range V).filter fun pq =>
      ∃ ts, E.viewMsgSent pq.1 pq.2 = some ts ∧ tp + E.δ < ts ∧ ts ≤ tp').card ≤
      (fStar + 2) * P.n := by
    have h1 := Finset.card_le_card hview_sub
    rw [Finset.card_product] at h1
    have hcorr_le : (correctSet P E.byzantine).card ≤ P.n := by
      calc (correctSet P E.byzantine).card ≤ (Finset.univ : Finset (Fin P.n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = P.n := by rw [Finset.card_univ, Fintype.card_fin]
    have hep_le : epochs.card ≤ fStar + 2 := by
      have h2 : epochs.card ≤ (Finset.Icc (v / P.k + 1) (v / P.k + fStar + 2)).card :=
        Finset.card_image_le
      rw [Nat.card_Icc] at h2; omega
    calc _ ≤ (correctSet P E.byzantine).card * epochs.card := h1
      _ ≤ P.n * (fStar + 2) := Nat.mul_le_mul hcorr_le hep_le
      _ = (fStar + 2) * P.n := Nat.mul_comm _ _
  have hvc_sub : ((Finset.range V).filter fun u =>
      P.lead u ∉ E.byzantine ∧ ∃ ts, E.vcSent u = some ts ∧ tp + E.δ < ts ∧ ts ≤ tp') ⊆
      ({v'} : Finset ℕ) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hu ⊢
    rcases hu with ⟨_, hlead_u, ts, hvc_u, hts_gt, hts_le⟩
    have hu_init : P.IsInitial u := (E.hvcSent_valid u ts hvc_u).2
    have hu_gt_v : v < u := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · obtain ⟨⟨S, hSc, hSsign⟩, _⟩ := E.hqc_prod_valid u tp hlead hprod_v
        obtain ⟨ts', hvc', hts'_le⟩ := E.hvc_form u (S \ E.byzantine) (tp + E.δ) hv hlead
          (card_correct_quorum_ge E.hbyz hSc) fun q hq => by
            simp only [Finset.mem_sdiff] at hq
            obtain ⟨tsq, htsq0, htsq_lt, hqview⟩ := hSsign q hq.1 hq.2
            obtain ⟨hmsg, hr_le⟩ := E.viewMsgSent_of_view_eq_some hv hq.2 htsq0 hqview
            obtain ⟨trv, hrecv, _, htrv_le⟩ := E.hviewMsg_delivery q u _ hq.2 hlead hmsg
            have hmax : max E.gst (E.toRawTrace.reachTime q u) ≤ tp :=
              max_le (le_trans hgst (le_of_lt htv_lt_tp)) (by linarith)
            exact ⟨trv, hrecv, by linarith⟩
        rw [hvc_u] at hvc'; injection hvc' with heq; linarith
      · have huk_le : u + P.k ≤ v := by
          have := P.nextInitView_le_of_isInitial hv hlt
          rwa [P.nextInitView_eq_add_k hu_init] at this
        have hvc_early : ∃ ts', E.vcSent u = some ts' ∧ ts' ≤ tp + E.δ := by
          have htuk_le_tp : E.tView (u + P.k) ≤ tp := by
            rcases eq_or_lt_of_le huk_le with rfl | hlt'
            · exact le_of_lt htv_lt_tp
            · exact le_of_lt (lt_trans (E.tView_strict_mono hv hlt') htv_lt_tp)
          obtain ⟨_, _, hcase⟩ := E.lemma3_next_initial_view_time hu_init
          rcases hcase with hbase | ⟨j, hjk, hj, hjeq⟩
          · obtain ⟨ts', hvc', hts'_le⟩ := E.initial_view_vc_sent_by hu_init hlead_u
            have hk3 : (3 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk
            have htuΓ : E.tView u + P.Γ ≤ tp := by nlinarith [P.hΓ_pos]
            have hmax : max E.gst (E.tView u + P.Γ) ≤ tp :=
              max_le (le_trans hgst (le_of_lt htv_lt_tp)) htuΓ
            exact ⟨ts', hvc', by linarith⟩
          · have hsj_le : E.toRawTrace.firstQCTime hj ≤ tp := by
              have hdiff0 : 0 ≤ ((P.k - 1 - j : ℕ) : ℝ) * P.Γ :=
                mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.hΓ_pos)
              linarith
            have hqc0_le : ∃ p, p ∉ E.byzantine ∧ ∃ r, E.qcRecv p u = some r ∧ r ≤ tp := by
              rcases Nat.eq_zero_or_pos j with rfl | hjpos
              · obtain ⟨p, hp, hqcp⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime hj
                exact ⟨p, hp, _, hqcp, hsj_le⟩
              · obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hu_init hjpos hjk hj
                obtain ⟨p, hp, hqcp⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime h0
                exact ⟨p, hp, _, hqcp, le_trans (le_of_lt hs0_lt) hsj_le⟩
            rcases hqc0_le with ⟨p, hp, r, hqcp, hr_le⟩
            obtain ⟨S, hSc, hSsign⟩ := E.hqc_unforgeable p u r hp hqcp
            refine E.hvc_form u (S \ E.byzantine) (tp + E.δ) hu_init hlead_u
              (card_correct_quorum_ge E.hbyz hSc) fun q hq => ?_
            simp only [Finset.mem_sdiff] at hq
            obtain ⟨tsq, htsq0, htsq_lt, hqview⟩ := hSsign q hq.1 hq.2
            obtain ⟨hmsg, hrq_le⟩ := E.viewMsgSent_of_view_eq_some hu_init hq.2 htsq0 hqview
            obtain ⟨trv, hrecv, _, htrv_le⟩ := E.hviewMsg_delivery q u _ hq.2 hlead_u hmsg
            have hmax : max E.gst (E.toRawTrace.reachTime q u) ≤ tp :=
              max_le (le_trans hgst (le_of_lt htv_lt_tp)) (by linarith)
            exact ⟨trv, hrecv, by linarith⟩
        obtain ⟨ts', hvc', hts'_le⟩ := hvc_early
        rw [hvc_u] at hvc'; injection hvc' with heq; linarith
    have hu_le_v' : u ≤ v' := by
      by_contra hgt; push Not at hgt
      have hu_ge_k : v' + P.k ≤ u := by
        have := P.nextInitView_le_of_isInitial hu_init hgt
        rwa [P.nextInitView_eq_add_k hv'_init] at this
      obtain ⟨⟨S, hSc, hSrecv⟩, _⟩ := E.hvc_broadcast u ts hlead_u hvc_u
      obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hSc
      obtain ⟨trv, hrecv, htrv_le⟩ := hSrecv q hqS
      obtain ⟨ts_q, hsent_q, htsq_lt⟩ := E.hviewMsg_auth q u trv hqcorr hlead_u hrecv
      obtain ⟨_, _, hqview⟩ := (E.hviewMsg_rule q u ts_q hqcorr).mp hsent_q
      have htsq0 : 0 ≤ ts_q := (E.hviewMsgSent_valid q u ts_q hsent_q).1
      have htsq_lt_tk : ts_q < E.tView (v' + P.k) :=
        lt_of_lt_of_le (lt_of_lt_of_le htsq_lt htrv_le) (le_trans hts_le htp'_le_tk)
      have := (E.view_lt_of_lt_tView hqcorr htsq0 htsq_lt_tk).2 u hqview
      omega
    by_contra hne
    have hlt : u < v' := by omega
    have hu_eq : u = (u / P.k) * P.k := by rw [← P.initView_eq, P.initView_eq_self hu_init]
    have hv_eq : v = (v / P.k) * P.k := by rw [← P.initView_eq, P.initView_eq_self hv]
    have hj_ge : 1 ≤ u / P.k - v / P.k := by
      have : v / P.k < u / P.k := by
        by_contra hle; push Not at hle
        have := Nat.mul_le_mul_right P.k hle; omega
      omega
    have hj_le : u / P.k - v / P.k ≤ fStar := by
      have hv'div : v' / P.k = v / P.k + fStar + 1 := by
        have heq : v' = (v / P.k + fStar + 1) * P.k := by dsimp only [v']; nlinarith
        rw [heq, Nat.mul_div_cancel _ P.hk_pos]
      have : u / P.k < v' / P.k := by
        by_contra hge; push Not at hge
        have hv'eq : v' = (v' / P.k) * P.k := by
          rw [← P.initView_eq, P.initView_eq_self hv'_init]
        have := Nat.mul_le_mul_right P.k hge
        omega
      omega
    have hbyz := hbyz_between (u / P.k - v / P.k) hj_ge hj_le
    have hidx : v + (u / P.k - v / P.k) * P.k = u := by
      have : v / P.k ≤ u / P.k := by omega
      have h1 : v + (u / P.k - v / P.k) * P.k = (v / P.k + (u / P.k - v / P.k)) * P.k := by
        nlinarith
      rw [h1, show v / P.k + (u / P.k - v / P.k) = u / P.k by omega]
      exact hu_eq.symm
    rw [hidx] at hbyz
    exact hlead_u hbyz
  have hvc_card : P.n * ((Finset.range V).filter fun u =>
      P.lead u ∉ E.byzantine ∧ ∃ ts, E.vcSent u = some ts ∧ tp + E.δ < ts ∧ ts ≤ tp').card ≤
      P.n := by
    have h1 := Finset.card_le_card hvc_sub
    rw [Finset.card_singleton] at h1
    calc P.n * _ ≤ P.n * 1 := Nat.mul_le_mul_left P.n h1
      _ = P.n := Nat.mul_one P.n
  have hsum : (fStar + 2) * P.n + P.n ≤ (fStar + 4) * P.n := by
    have : (fStar + 2) * P.n + P.n = (fStar + 3) * P.n := by ring
    have : (fStar + 3) * P.n ≤ (fStar + 4) * P.n := Nat.mul_le_mul_right P.n (by omega)
    omega
  omega

/-- Companion to `section5_1_consecutive_honest_leaders`: under the condition implicitly assumed
in Section 5.1 (lines 504–505 of `arXiv:2301.09881`) that every correct processor has already
reached view `≥ v` by `tp` and every earlier honest initial view `u < v` already broadcast its VC
by `tp`, the exact `(f* + 4) * n` word bound holds over `(tp, tp']`. -/
theorem section5_1_consecutive_honest_leaders_from_tp {v fStar : ℕ} (hv : P.IsInitial v)
    (hlead : P.lead v ∉ E.byzantine) (hgst : E.gst ≤ E.tView v)
    (hlead_next : P.lead (v + (fStar + 1) * P.k) ∉ E.byzantine)
    (hbyz_between : ∀ j, 1 ≤ j → j ≤ fStar → P.lead (v + j * P.k) ∈ E.byzantine)
    (hall_at_tp : ∀ {tp}, E.qcProd v = some tp →
      ∀ q, q ∉ E.byzantine → ∃ w, E.toRawTrace.view q tp = some w ∧ v ≤ w)
    (hpre_vc_tp : ∀ {tp}, E.qcProd v = some tp →
      ∀ u, P.IsInitial u → u < v → P.lead u ∉ E.byzantine →
        ∃ ts, E.vcSent u = some ts ∧ ts ≤ tp) :
    ∃ tp tp', E.qcProd v = some tp ∧ E.qcProd (v + (fStar + 1) * P.k) = some tp' ∧
      tp' - tp ≤ 3 * (P.k : ℝ) * P.x * P.Δ * (fStar : ℝ) +
        2 * (P.k : ℝ) * ((P.k : ℝ) * (P.x + 1) + 2) * E.δ ∧
      ∀ V : ℕ, E.toRawTrace.feverWordCount tp tp' V ≤ (fStar + 4) * P.n := by
  classical
  set v' := v + (fStar + 1) * P.k
  have hv'_init : P.IsInitial v' := by
    rw [P.isInitial_iff_dvd] at hv ⊢
    exact dvd_add hv (dvd_mul_left P.k (fStar + 1))
  obtain ⟨tp, tp', hprod_v, hprod_v', hlat, _⟩ :=
    E.section5_1_consecutive_honest_leaders hv hlead hgst hlead_next hbyz_between
  have htp0 : 0 ≤ tp := E.hqcProd_nonneg v tp hprod_v
  have hk0 : 0 < P.k - 2 := by have := P.hk; omega
  have htv'_gt : E.tView v < E.tView v' :=
    E.tView_strict_mono hv'_init (by
      dsimp only [v']
      have := P.hk_pos
      have : 0 < (fStar + 1) * P.k := Nat.mul_pos (Nat.succ_pos fStar) this
      omega)
  have hgst_v' : E.gst ≤ E.tView v' := le_trans hgst (le_of_lt htv'_gt)
  obtain ⟨tp'', _, hprod'', htp''_le, htk', _, _, _⟩ :=
    E.lemma4_honest_leader_qcs hv'_init hlead_next hgst_v' hk0
  have htp'_le_tk : tp' ≤ E.tView (v' + P.k) := by
    rw [Nat.add_zero] at hprod''
    change E.qcProd v' = some tp' at hprod_v'
    rw [hprod_v'] at hprod''
    injection hprod'' with heq
    rw [heq]
    exact le_trans htp''_le htk'
  refine ⟨tp, tp', hprod_v, hprod_v', hlat, fun V => ?_⟩
  rw [E.toRawTrace.feverWordCount_eq]
  let epochs := (Finset.Icc (v / P.k + 1) (v / P.k + fStar + 2)).image (· * P.k)
  have hview_sub : ((correctSet P E.byzantine ×ˢ Finset.range V).filter fun pq =>
      ∃ ts, E.viewMsgSent pq.1 pq.2 = some ts ∧ tp < ts ∧ ts ≤ tp') ⊆
      correctSet P E.byzantine ×ˢ epochs := by
    intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_product, mem_correctSet_iff] at hpq ⊢
    rcases hpq with ⟨⟨hq, _⟩, ts, hsent, hts_gt, hts_le⟩
    refine ⟨hq, ?_⟩
    obtain ⟨hu_init, hts_reach, hqview⟩ := (E.hviewMsg_rule pq.1 pq.2 ts hq).mp hsent
    have hts0 : 0 ≤ ts := le_trans htp0 (le_of_lt hts_gt)
    have hv_lt : v + 1 ≤ pq.2 := by
      obtain ⟨w₀, hw₀, hvw₀⟩ := hall_at_tp hprod_v pq.1 hq
      have hw₀_le := E.view_monotonicity (le_of_lt hts_gt) hw₀ hqview
      have hne_v : pq.2 ≠ v := by
        intro heqv
        rw [heqv] at hw₀_le
        have hw₀_eq : w₀ = v := le_antisymm hw₀_le hvw₀
        have hr_le := (E.viewMsgSent_of_view_eq_some hv hq htp0 (hw₀_eq ▸ hw₀)).2
        rw [heqv] at hts_reach
        linarith
      omega
    have hu_le : pq.2 ≤ v' + P.k := by
      have hle_tk : ts ≤ E.tView (v' + P.k) := le_trans hts_le htp'_le_tk
      rcases lt_or_eq_of_le hle_tk with hlt | heq
      · exact le_of_lt ((E.view_lt_of_lt_tView hq hts0 hlt).2 pq.2 hqview)
      · rw [heq] at hqview; exact E.lemma2_no_higher_view hq hqview
    simp only [epochs, Finset.mem_image, Finset.mem_Icc]
    refine ⟨pq.2 / P.k, ⟨?_, ?_⟩, ?_⟩
    · have h1 := P.nextInitView_le_of_isInitial hu_init (show v < pq.2 by omega)
      rw [P.nextInitView_eq_add_k hv] at h1
      have h2 := Nat.div_le_div_right h1 (c := P.k)
      rw [Nat.add_div_right _ P.hk_pos] at h2
      exact h2
    · have hv'k : (v' + P.k) / P.k = v / P.k + fStar + 2 := by
        have hv_eq : v = (v / P.k) * P.k := by rw [← P.initView_eq, P.initView_eq_self hv]
        have heq : v' + P.k = (v / P.k + fStar + 2) * P.k := by dsimp only [v']; nlinarith
        rw [heq, Nat.mul_div_cancel _ P.hk_pos]
      rw [← hv'k]
      exact Nat.div_le_div_right hu_le
    · rw [← P.initView_eq, P.initView_eq_self hu_init]
  have hview_card : ((correctSet P E.byzantine ×ˢ Finset.range V).filter fun pq =>
      ∃ ts, E.viewMsgSent pq.1 pq.2 = some ts ∧ tp < ts ∧ ts ≤ tp').card ≤
      (fStar + 2) * P.n := by
    have h1 := Finset.card_le_card hview_sub
    rw [Finset.card_product] at h1
    have hcorr_le : (correctSet P E.byzantine).card ≤ P.n := by
      calc (correctSet P E.byzantine).card ≤ (Finset.univ : Finset (Fin P.n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = P.n := by rw [Finset.card_univ, Fintype.card_fin]
    have hep_le : epochs.card ≤ fStar + 2 := by
      have h2 : epochs.card ≤ (Finset.Icc (v / P.k + 1) (v / P.k + fStar + 2)).card :=
        Finset.card_image_le
      rw [Nat.card_Icc] at h2; omega
    calc _ ≤ (correctSet P E.byzantine).card * epochs.card := h1
      _ ≤ P.n * (fStar + 2) := Nat.mul_le_mul hcorr_le hep_le
      _ = (fStar + 2) * P.n := Nat.mul_comm _ _
  have hvc_sub : ((Finset.range V).filter fun u =>
      P.lead u ∉ E.byzantine ∧ ∃ ts, E.vcSent u = some ts ∧ tp < ts ∧ ts ≤ tp') ⊆
      ({v, v'} : Finset ℕ) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with ⟨_, hlead_u, ts, hvc_u, hts_gt, hts_le⟩
    have hu_init : P.IsInitial u := (E.hvcSent_valid u ts hvc_u).2
    have hu_ge_v : v ≤ u := by
      by_contra hlt; push Not at hlt
      obtain ⟨ts', hvc', hts'_le⟩ := hpre_vc_tp hprod_v u hu_init hlt hlead_u
      rw [hvc_u] at hvc'; injection hvc' with heq; linarith
    have hu_le_v' : u ≤ v' := by
      by_contra hgt; push Not at hgt
      have hu_ge_k : v' + P.k ≤ u := by
        have := P.nextInitView_le_of_isInitial hu_init hgt
        rwa [P.nextInitView_eq_add_k hv'_init] at this
      obtain ⟨⟨S, hSc, hSrecv⟩, _⟩ := E.hvc_broadcast u ts hlead_u hvc_u
      obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hSc
      obtain ⟨trv, hrecv, htrv_le⟩ := hSrecv q hqS
      obtain ⟨ts_q, hsent_q, htsq_lt⟩ := E.hviewMsg_auth q u trv hqcorr hlead_u hrecv
      obtain ⟨_, _, hqview⟩ := (E.hviewMsg_rule q u ts_q hqcorr).mp hsent_q
      have htsq0 : 0 ≤ ts_q := (E.hviewMsgSent_valid q u ts_q hsent_q).1
      have htsq_lt_tk : ts_q < E.tView (v' + P.k) :=
        lt_of_lt_of_le (lt_of_lt_of_le htsq_lt htrv_le) (le_trans hts_le htp'_le_tk)
      have := (E.view_lt_of_lt_tView hqcorr htsq0 htsq_lt_tk).2 u hqview
      omega
    rcases eq_or_lt_of_le hu_ge_v with rfl | hgt_v
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hu_le_v' with rfl | hlt_v'
      · exact Or.inr rfl
      · exfalso
        have hu_eq : u = (u / P.k) * P.k := by rw [← P.initView_eq, P.initView_eq_self hu_init]
        have hv_eq : v = (v / P.k) * P.k := by rw [← P.initView_eq, P.initView_eq_self hv]
        have hj_ge : 1 ≤ u / P.k - v / P.k := by
          have : v / P.k < u / P.k := by
            by_contra hle; push Not at hle
            have := Nat.mul_le_mul_right P.k hle; omega
          omega
        have hj_le : u / P.k - v / P.k ≤ fStar := by
          have hv'div : v' / P.k = v / P.k + fStar + 1 := by
            have heq : v' = (v / P.k + fStar + 1) * P.k := by dsimp only [v']; nlinarith
            rw [heq, Nat.mul_div_cancel _ P.hk_pos]
          have : u / P.k < v' / P.k := by
            by_contra hge; push Not at hge
            have hv'eq : v' = (v' / P.k) * P.k := by
              rw [← P.initView_eq, P.initView_eq_self hv'_init]
            have := Nat.mul_le_mul_right P.k hge
            omega
          omega
        have hbyz := hbyz_between (u / P.k - v / P.k) hj_ge hj_le
        have hidx : v + (u / P.k - v / P.k) * P.k = u := by
          have : v / P.k ≤ u / P.k := by omega
          have h1 : v + (u / P.k - v / P.k) * P.k = (v / P.k + (u / P.k - v / P.k)) * P.k := by
            nlinarith
          rw [h1, show v / P.k + (u / P.k - v / P.k) = u / P.k by omega]
          exact hu_eq.symm
        rw [hidx] at hbyz
        exact hlead_u hbyz
  have hvc_card : P.n * ((Finset.range V).filter fun u =>
      P.lead u ∉ E.byzantine ∧ ∃ ts, E.vcSent u = some ts ∧ tp < ts ∧ ts ≤ tp').card ≤
      2 * P.n := by
    have h1 := le_trans (Finset.card_le_card hvc_sub) Finset.card_le_two
    calc P.n * _ ≤ P.n * 2 := Nat.mul_le_mul_left P.n h1
      _ = 2 * P.n := Nat.mul_comm _ _
  have hsum : (fStar + 2) * P.n + 2 * P.n = (fStar + 4) * P.n := by ring
  omega

end FeverExecution

end Papers.arxiv_2301_09881
