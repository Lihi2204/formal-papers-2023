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

public import Papers.arxiv_2301_09881.DriftingTrace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fever: Synchrony Restoration and Drift Preservation (Section 5.2)

This module derives `DriftingFeverExecution.sync_restore` and
`DriftingFeverExecution.partialClockSync_forever` from the trace-level semantics in
`DriftingTrace.lean` without any assumed `hsync_broadcast` quiescence field.

## Main results

* `DriftingFeverExecution.sync_restore`: Derived synchrony restoration inside every synchronous
  interval `[t_i, t_i + ℓ]` under `(1 + ρ)/(1 - ρ) * Γ + (1 + ρ) * (x_vc + 3) * Δ < k * Γ`.
* `DriftingFeverExecution.partialClockSync_forever`: Derived global `(†_{Γ, τ})` preservation for
  all `τ ≥ 0`.
-/

public section

namespace Papers.arxiv_2301_09881

namespace DriftingFeverExecution

variable {P : FeverParams} (E : DriftingFeverExecution P)

private theorem syncStart_nonneg (m : ℕ) : 0 ≤ E.syncStart m := by
  induction m with
  | zero => exact E.hsync_zero_nonneg
  | succ m ihm => linarith [E.hsync_step_ge m, E.hℓ_nonneg]

private theorem exists_honest_epoch_in_sync (i : ℕ)
    (hℓ : ((P.t + 1 : ℝ) * (P.k : ℝ) + 1) * P.Γ / (1 - E.ρ) + (E.xVc + 3) * P.Δ ≤ E.ℓ) :
    ∃ v : ℕ, P.IsInitial v ∧ P.lead v ∉ E.byzantine ∧
      E.syncStart i < E.tView v ∧
      E.tView v + P.Γ / (1 - E.ρ) + (E.xVc + 3) * P.Δ ≤ E.syncStart i + E.ℓ := by
  set τi := E.syncStart i
  have hτi0 : 0 ≤ τi := E.syncStart_nonneg i
  have h1ρ : 0 < 1 - E.ρ := by linarith [E.hρ_lt_one]
  obtain ⟨p_max, hp_mem, hp_max⟩ :=
    Finset.exists_max_image (correctSet P E.byzantine)
      (fun p => E.toDriftingTrace.clock p τi) (correctSet_nonempty E.hbyz)
  have hp_corr : p_max ∉ E.byzantine := mem_correctSet_iff.mp hp_mem
  have hp_clk0 : 0 ≤ E.toDriftingTrace.clock p_max τi := by
    obtain ⟨p0, hp0_corr, hp0_eq⟩ := E.hinit_zero
    have h0_le := E.clock_drift_lower hp0_corr (le_refl 0) hτi0
    have hhw0 := E.toDriftingTrace.hwClock_le_clock p0 0
    have hnonneg : 0 ≤ (1 - E.ρ) * (τi - 0) := mul_nonneg (le_of_lt h1ρ) (sub_nonneg.mpr hτi0)
    have hp0_le := hp_max p0 (mem_correctSet_iff.mpr hp0_corr)
    linarith
  have hview_some : ∃ w_i, E.toDriftingTrace.view p_max τi = some w_i := by
    obtain ⟨w, hw, _⟩ := E.toDriftingTrace.le_view_of_isInitial_clock_le P.isInitial_zero
      (by rw [P.viewClock_zero]; exact hp_clk0)
    exact ⟨w, hw⟩
  obtain ⟨w_i, hw_i⟩ := hview_some
  let v₀ := P.nextInitView w_i
  have hv₀_init : P.IsInitial v₀ := P.isInitial_nextInitView w_i
  have hclk_lt_v₀ : E.toDriftingTrace.clock p_max τi < P.viewClock v₀ :=
    E.view_eq_some_clock_lt_nextInit hw_i
  have htv₀_gt : τi < E.tView v₀ := by
    obtain ⟨q₀, hq₀_corr, hq₀_eq⟩ := E.exists_correct_reachTime_eq_tView v₀
    rw [← hq₀_eq]
    by_contra hle; push Not at hle
    have hq₀_lt : E.toDriftingTrace.clock q₀ τi < P.viewClock v₀ :=
      lt_of_le_of_lt (hp_max q₀ (mem_correctSet_iff.mpr hq₀_corr)) hclk_lt_v₀
    have hq₀_mono := E.clock_mono hq₀_corr (E.reachTime_nonneg v₀) hle
    have hq₀_ge := E.viewClock_le_clock_reachTime hq₀_corr v₀
    linarith
  have hv₀_diff : P.viewClock v₀ - E.toDriftingTrace.clock p_max τi ≤ (P.k : ℝ) * P.Γ := by
    have hge := E.view_eq_some_clock_ge hp_corr hw_i
    have hv₀_le : v₀ ≤ w_i + P.k := by
      dsimp [v₀]
      rw [P.nextInitView_eq_initView_add]
      have := P.initView_le w_i
      omega
    have hvc_le : P.viewClock v₀ ≤ P.viewClock w_i + (P.k : ℝ) * P.Γ := by
      have := P.viewClock_le_iff.mpr hv₀_le
      rw [P.viewClock_add] at this
      exact this
    linarith
  let leadFn : Fin (P.t + 1) → Fin P.n := fun j => P.lead (v₀ + j.val * P.k)
  have hinj : Function.Injective leadFn := by
    intro j₁ j₂ heq
    have hval := congrArg Fin.val heq
    dsimp only [leadFn] at hval
    rw [P.lead_val, P.lead_val] at hval
    have hv₀_div : v₀ = (v₀ / P.k) * P.k := by rw [← P.initView_eq, P.initView_eq_self hv₀_init]
    have hdiv₁ : (v₀ + j₁.val * P.k) / P.k = v₀ / P.k + j₁.val := by
      rw [show v₀ + j₁.val * P.k = (v₀ / P.k + j₁.val) * P.k by nlinarith,
        Nat.mul_div_cancel _ P.hk_pos]
    have hdiv₂ : (v₀ + j₂.val * P.k) / P.k = v₀ / P.k + j₂.val := by
      rw [show v₀ + j₂.val * P.k = (v₀ / P.k + j₂.val) * P.k by nlinarith,
        Nat.mul_div_cancel _ P.hk_pos]
    rw [hdiv₁, hdiv₂] at hval
    have ht_lt_n := P.t_lt_n
    ext
    rcases le_total j₁.val j₂.val with h12 | h21
    · have hdiff : j₂.val - j₁.val < P.n := by omega
      have hmod : (v₀ / P.k + j₁.val + (j₂.val - j₁.val)) % P.n = (v₀ / P.k + j₁.val) % P.n := by
        rw [show v₀ / P.k + j₁.val + (j₂.val - j₁.val) = v₀ / P.k + j₂.val by omega, ← hval]
      have h0 : (j₂.val - j₁.val) % P.n = 0 := by
        have := congrArg (fun x => (x + (P.n - (v₀ / P.k + j₁.val) % P.n)) % P.n) hmod
        have hlt_n : (v₀ / P.k + j₁.val) % P.n < P.n := Nat.mod_lt _ P.hn
        have hl : ((v₀ / P.k + j₁.val + (j₂.val - j₁.val)) % P.n +
            (P.n - (v₀ / P.k + j₁.val) % P.n)) % P.n = (j₂.val - j₁.val) % P.n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.add_assoc, Nat.add_comm (j₂.val - j₁.val), ← Nat.add_assoc]
          have hdm := Nat.div_add_mod (v₀ / P.k + j₁.val) P.n
          have h1 : (v₀ / P.k + j₁.val + (P.n - (v₀ / P.k + j₁.val) % P.n)) % P.n = 0 := by
            have h1_eq : v₀ / P.k + j₁.val + (P.n - (v₀ / P.k + j₁.val) % P.n) =
                P.n * ((v₀ / P.k + j₁.val) / P.n + 1) := by
              rw [mul_add, mul_one]; omega
            rw [h1_eq]
            exact Nat.mul_mod_right _ _
          rw [Nat.add_mod, h1, zero_add, Nat.mod_mod]
        have hr : ((v₀ / P.k + j₁.val) % P.n + (P.n - (v₀ / P.k + j₁.val) % P.n)) % P.n = 0 := by
          rw [Nat.add_sub_cancel' (le_of_lt hlt_n), Nat.mod_self]
        rw [hl, hr] at this
        exact this
      rw [Nat.mod_eq_of_lt hdiff] at h0
      omega
    · have hdiff : j₁.val - j₂.val < P.n := by omega
      have hmod : (v₀ / P.k + j₂.val + (j₁.val - j₂.val)) % P.n = (v₀ / P.k + j₂.val) % P.n := by
        rw [show v₀ / P.k + j₂.val + (j₁.val - j₂.val) = v₀ / P.k + j₁.val by omega, hval]
      have h0 : (j₁.val - j₂.val) % P.n = 0 := by
        have := congrArg (fun x => (x + (P.n - (v₀ / P.k + j₂.val) % P.n)) % P.n) hmod
        have hlt_n : (v₀ / P.k + j₂.val) % P.n < P.n := Nat.mod_lt _ P.hn
        have hl : ((v₀ / P.k + j₂.val + (j₁.val - j₂.val)) % P.n +
            (P.n - (v₀ / P.k + j₂.val) % P.n)) % P.n = (j₁.val - j₂.val) % P.n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.add_assoc, Nat.add_comm (j₁.val - j₂.val), ← Nat.add_assoc]
          have hdm := Nat.div_add_mod (v₀ / P.k + j₂.val) P.n
          have h1 : (v₀ / P.k + j₂.val + (P.n - (v₀ / P.k + j₂.val) % P.n)) % P.n = 0 := by
            have h1_eq : v₀ / P.k + j₂.val + (P.n - (v₀ / P.k + j₂.val) % P.n) =
                P.n * ((v₀ / P.k + j₂.val) / P.n + 1) := by
              rw [mul_add, mul_one]; omega
            rw [h1_eq]
            exact Nat.mul_mod_right _ _
          rw [Nat.add_mod, h1, zero_add, Nat.mod_mod]
        have hr : ((v₀ / P.k + j₂.val) % P.n + (P.n - (v₀ / P.k + j₂.val) % P.n)) % P.n = 0 := by
          rw [Nat.add_sub_cancel' (le_of_lt hlt_n), Nat.mod_self]
        rw [hl, hr] at this
        exact this
      rw [Nat.mod_eq_of_lt hdiff] at h0
      omega
  have himg_card : (Finset.univ.image leadFn).card = P.t + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hex_honest : ∃ j : Fin (P.t + 1), leadFn j ∉ E.byzantine := by
    by_contra hnone; push Not at hnone
    have hsub : Finset.univ.image leadFn ⊆ E.byzantine := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact hnone j
    have := le_trans (le_of_eq himg_card.symm) (Finset.card_le_card hsub)
    linarith [E.hbyz]
  obtain ⟨j, hj⟩ := hex_honest
  let v := v₀ + j.val * P.k
  have hv_init : P.IsInitial v := by
    rw [P.isInitial_iff_dvd] at hv₀_init ⊢
    exact dvd_add hv₀_init (dvd_mul_left P.k j.val)
  have htv_ge : E.tView v₀ ≤ E.tView v := by
    obtain ⟨q, hq_corr, hq_eq⟩ := E.exists_correct_reachTime_eq_tView v
    rw [← hq_eq]
    refine le_trans (E.tView_le hq_corr v₀) (E.reachTime_le_of_le_clock (E.reachTime_nonneg v) ?_)
    exact le_trans (P.viewClock_le_iff.mpr (Nat.le_add_right v₀ (j.val * P.k)))
      (E.viewClock_le_clock_reachTime hq_corr v)
  let τ_hi := τi + ((j.val + 1 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ / (1 - E.ρ)
  have hτ_hi_ge : τi ≤ τ_hi := by
    have : 0 ≤ ((j.val + 1 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ / (1 - E.ρ) := by
      have := P.hΓ_pos; positivity
    linarith
  have hp_reach_v : E.toDriftingTrace.reachTime p_max v ≤ τ_hi := by
    refine E.reachTime_le_of_le_clock (le_trans hτi0 hτ_hi_ge) ?_
    have hdrift := E.clock_drift_lower hp_corr hτi0 hτ_hi_ge
    have hdiff : (1 - E.ρ) * (τ_hi - τi) = ((j.val + 1 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ := by
      dsimp only [τ_hi]
      have hsub : τi + ((j.val + 1 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ / (1 - E.ρ) - τi =
          ((j.val + 1 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ / (1 - E.ρ) := by ring
      rw [hsub]
      field_simp
    have hcv : P.viewClock v = P.viewClock v₀ + (j.val : ℝ) * (P.k : ℝ) * P.Γ := by
      dsimp only [v]
      rw [P.viewClock_add]
      push_cast
      ring
    have hj1 : ((j.val + 1 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ =
        (P.k : ℝ) * P.Γ + (j.val : ℝ) * (P.k : ℝ) * P.Γ := by
      push_cast; ring
    linarith
  have htv_le : E.tView v ≤ τi + ((P.t + 1 : ℝ) * (P.k : ℝ)) * P.Γ / (1 - E.ρ) := by
    have hj_le : ((j.val + 1 : ℕ) : ℝ) ≤ (P.t + 1 : ℝ) := by
      exact_mod_cast (show j.val + 1 ≤ P.t + 1 by omega)
    have hhk : 0 ≤ (P.k : ℝ) * P.Γ / (1 - E.ρ) := by
      have := P.hΓ_pos; positivity
    have hmul : ((j.val + 1 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ / (1 - E.ρ) ≤
        ((P.t + 1 : ℝ) * (P.k : ℝ)) * P.Γ / (1 - E.ρ) := by
      have h1 : ((j.val + 1 : ℕ) : ℝ) * ((P.k : ℝ) * P.Γ / (1 - E.ρ)) ≤
          (P.t + 1 : ℝ) * ((P.k : ℝ) * P.Γ / (1 - E.ρ)) :=
        mul_le_mul_of_nonneg_right hj_le hhk
      linarith [show ((j.val + 1 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ / (1 - E.ρ) =
          ((j.val + 1 : ℕ) : ℝ) * ((P.k : ℝ) * P.Γ / (1 - E.ρ)) by ring,
        show ((P.t + 1 : ℝ) * (P.k : ℝ)) * P.Γ / (1 - E.ρ) =
          (P.t + 1 : ℝ) * ((P.k : ℝ) * P.Γ / (1 - E.ρ)) by ring]
    linarith [E.tView_le hp_corr v]
  have hadd_eq : ((P.t + 1 : ℝ) * (P.k : ℝ)) * P.Γ / (1 - E.ρ) + P.Γ / (1 - E.ρ) =
      ((P.t + 1 : ℝ) * (P.k : ℝ) + 1) * P.Γ / (1 - E.ρ) := by ring
  exact ⟨v, hv_init, hj, lt_of_lt_of_le htv₀_gt htv_ge, by linarith⟩

private theorem tView_add_k_gt_end {v : ℕ} (hv : P.IsInitial v) {τ_lim : ℝ}
    (_hlim_ge : E.tView v ≤ τ_lim)
    (hgap : (1 + E.ρ) / (1 - E.ρ) * P.Γ + (1 + E.ρ) * (E.xVc + 3) * P.Δ < (P.k : ℝ) * P.Γ)
    (hlim_le : τ_lim ≤ E.tView v + P.Γ / (1 - E.ρ) + (E.xVc + 3) * P.Δ)
    (hno_qc : ∀ q, q ∉ E.byzantine → ∀ r, E.qcRecv q v = some r →
      min τ_lim (E.tView (v + P.k)) < r) :
    τ_lim < E.tView (v + P.k) := by
  by_contra hle; push Not at hle
  set τ_hit := E.tView (v + P.k)
  have hmin_eq : min τ_lim τ_hit = τ_hit := min_eq_right hle
  rw [hmin_eq] at hno_qc
  obtain ⟨p_k, hp_k_corr, hp_k_eq⟩ := E.exists_correct_reachTime_eq_tView (v + P.k)
  have hp_k_clk : P.viewClock (v + P.k) ≤ E.toDriftingTrace.clock p_k τ_hit := by
    have hclk := E.viewClock_le_clock_reachTime hp_k_corr (v + P.k)
    rwa [hp_k_eq] at hclk
  have hv_le_vk : E.tView v ≤ τ_hit := by
    have h1 := E.tView_le hp_k_corr v
    have h2 : E.toDriftingTrace.reachTime p_k v ≤ E.toDriftingTrace.reachTime p_k (v + P.k) :=
      E.reachTime_le_of_le_clock (E.reachTime_nonneg (v + P.k))
        (le_trans (P.viewClock_le_iff.mpr (Nat.le_add_right v P.k))
          (E.viewClock_le_clock_reachTime hp_k_corr (v + P.k)))
    linarith
  have h1ρ_pos : 0 < 1 - E.ρ := by linarith [E.hρ_lt_one]
  have h1ρ_nonneg : 0 ≤ 1 + E.ρ := by linarith [E.hρ_nonneg]
  have hupper : P.viewClock (v + P.k) ≤ P.viewClock v + (1 + E.ρ) * (τ_hit - E.tView v) := by
    rcases E.toDriftingTrace.clock_attained p_k τ_hit with
        h | ⟨u, r, hvc, hr, hclk⟩ | ⟨u, r, hqc, hr, hclk⟩
    · have hhw0 := E.toDriftingTrace.hwClock_le_clock p_k (E.tView v)
      have hclk0 := E.lemma2_clock_le hv hp_k_corr
      have hdr := (E.hhwClock_drift p_k hp_k_corr (E.tView v) τ_hit (E.tView_nonneg v) hv_le_vk).2
      linarith
    · by_cases hr_le : r ≤ E.tView v
      · have h1 := E.toDriftingTrace.vc_le_clock hvc hr_le
        have hclk0 := E.lemma2_clock_le hv hp_k_corr
        have hdr := (E.hhwClock_drift p_k hp_k_corr (E.tView v) τ_hit (E.tView_nonneg v) hv_le_vk).2
        linarith
      · push Not at hr_le
        have hu_init : P.IsInitial u := (E.hvcRecv_valid p_k u r hvc).2
        have hu_lt : u < v + P.k := by
          by_contra hge; push Not at hge
          obtain ⟨S, hScard, hS⟩ := E.hvc_unforgeable p_k u r hp_k_corr hvc
          obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hScard
          obtain ⟨ts, hts0, hts_lt, hqview⟩ := hS q hqS hqcorr
          have := (E.view_lt_of_lt_tView hqcorr hts0 (lt_of_lt_of_le hts_lt hr)).2 u hqview
          omega
        have hu_le_v : u ≤ v := P.le_of_isInitial_lt_add_k hv hu_init hu_lt
        have hcu_le : P.viewClock u ≤ P.viewClock v := P.viewClock_le_iff.mpr hu_le_v
        have hr0 := (E.hvcRecv_valid p_k u r hvc).1
        have hdr := (E.hhwClock_drift p_k hp_k_corr r τ_hit hr0 hr).2
        have hmul : (1 + E.ρ) * (τ_hit - r) ≤ (1 + E.ρ) * (τ_hit - E.tView v) :=
          mul_le_mul_of_nonneg_left (by linarith) h1ρ_nonneg
        linarith
    · by_cases hr_le : r ≤ E.tView v
      · have h1 := E.toDriftingTrace.qc_le_clock hqc hr_le
        have hclk0 := E.lemma2_clock_le hv hp_k_corr
        have hdr := (E.hhwClock_drift p_k hp_k_corr (E.tView v) τ_hit (E.tView_nonneg v) hv_le_vk).2
        linarith
      · push Not at hr_le
        have hu_lt_v : u < v := by
          by_contra hge; push Not at hge
          by_cases hu_lt_vk : u < v + P.k
          · have hsub : u - v < P.k := by omega
            rw [show u = v + (u - v) by omega] at hqc
            obtain ⟨q, r', hqcorr, hqc', hle'⟩ :=
              E.qc_epoch_reduces_to_zero hv hsub hp_k_corr hqc
            exact absurd (le_trans hle' hr) (not_le_of_gt (hno_qc q hqcorr r' hqc'))
          · push Not at hu_lt_vk
            obtain ⟨S, hScard, hS⟩ := E.hqc_unforgeable p_k u r hp_k_corr hqc
            have hScard' : P.t + 1 ≤ S.card := by have := P.three_mul_t_lt; omega
            obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hScard'
            obtain ⟨ts, hts0, hts_lt, hqview⟩ := hS q hqS hqcorr
            have := (E.view_lt_of_lt_tView hqcorr hts0 (lt_of_lt_of_le hts_lt hr)).2 u hqview
            omega
        have hcu_le : P.viewClock (u + 1) ≤ P.viewClock v :=
          P.viewClock_le_iff.mpr (by omega)
        have hr0 := E.hqcRecv_nonneg p_k u r hqc
        have hdr := (E.hhwClock_drift p_k hp_k_corr r τ_hit hr0 hr).2
        have hmul : (1 + E.ρ) * (τ_hit - r) ≤ (1 + E.ρ) * (τ_hit - E.tView v) :=
          mul_le_mul_of_nonneg_left (by linarith) h1ρ_nonneg
        linarith
  have hdiff : (P.k : ℝ) * P.Γ ≤ (1 + E.ρ) * (τ_hit - E.tView v) := by
    have := P.viewClock_add v P.k
    linarith
  have hτ_diff : (1 + E.ρ) * (τ_hit - E.tView v) ≤
      (1 + E.ρ) * (P.Γ / (1 - E.ρ) + (E.xVc + 3) * P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith) h1ρ_nonneg
  have hmul_eq : (1 + E.ρ) * (P.Γ / (1 - E.ρ) + (E.xVc + 3) * P.Δ) =
      (1 + E.ρ) / (1 - E.ρ) * P.Γ + (1 + E.ρ) * (E.xVc + 3) * P.Δ := by ring
  linarith

/-- **Derived Synchrony Restoration Theorem** (Section 5.2, lines 514 & 530): in any synchronous
interval `[t_i, t_i + ℓ]` throughout which `(†_{Γ, τ})` holds up to `t_i + ℓ`, clock spread at
some `τ_s ∈ [t_i, t_i + ℓ]` is restored to at most `syncRestoredSpread P ρ x_vc`, provided
`ℓ ≥ ((t + 1) * k + 1) * Γ / (1 - ρ) + (x_vc + 3) * Δ` and
`(1 + ρ)/(1 - ρ) * Γ + (1 + ρ) * (x_vc + 3) * Δ < k * Γ`. -/
theorem sync_restore (i : ℕ)
    (hgap : (1 + E.ρ) / (1 - E.ρ) * P.Γ + (1 + E.ρ) * (E.xVc + 3) * P.Δ < (P.k : ℝ) * P.Γ)
    (hℓ : ((P.t + 1 : ℝ) * (P.k : ℝ) + 1) * P.Γ / (1 - E.ρ) + (E.xVc + 3) * P.Δ ≤ E.ℓ)
    (hsync : ∀ τ, 0 ≤ τ → τ ≤ E.syncStart i + E.ℓ →
      PartialClockSync P E.byzantine P.Γ (fun p => E.toDriftingTrace.clock p τ)) :
    ∃ τs, E.syncStart i ≤ τs ∧ τs ≤ E.syncStart i + E.ℓ ∧
      PartialClockSync P E.byzantine (syncRestoredSpread P E.ρ E.xVc)
        (fun p => E.toDriftingTrace.clock p τs) := by
  classical
  obtain ⟨v, hv_init, hv_lead, htv_gt, htv_end⟩ := E.exists_honest_epoch_in_sync i hℓ
  have h1ρ_pos : 0 < 1 - E.ρ := by linarith [E.hρ_lt_one]
  have h1ρ_nonneg : 0 ≤ 1 + E.ρ := by linarith [E.hρ_nonneg]
  set τ₁ := E.tView v + P.Γ / (1 - E.ρ)
  set τ_end := τ₁ + (E.xVc + 2) * P.Δ
  set τ_cap := τ₁ + (E.xVc + 3) * P.Δ
  have hτ_cap_le : τ_cap ≤ E.syncStart i + E.ℓ := htv_end
  have htv_le_τ₁ : E.tView v ≤ τ₁ := by
    have : 0 ≤ P.Γ / (1 - E.ρ) := div_nonneg (le_of_lt P.hΓ_pos) (le_of_lt h1ρ_pos)
    linarith
  have hτ₁_le_end : τ₁ ≤ τ_end := by
    have : 0 ≤ (E.xVc + 2) * P.Δ := by have := E.hx_vc; have := P.hΔ; positivity
    linarith
  have hτ_end_le_cap : τ_end ≤ τ_cap := by
    have := P.hΔ; linarith
  -- Step 1: Produce `qcProd v = some tp` with `t(v) < tp ≤ τ_end` and all correct processors
  -- receiving `QC(v)` in `[tp, min (tp + Δ) τ_cap]`.
  have hqc_all : ∃ tp : ℝ, E.qcProd v = some tp ∧ E.tView v < tp ∧ tp ≤ τ_end ∧
      ∀ q, q ∉ E.byzantine → ∃ r, E.qcRecv q v = some r ∧ tp ≤ r ∧ r ≤ min (tp + P.Δ) τ_cap := by
    by_cases hfast : ∃ q, q ∉ E.byzantine ∧ ∃ r, E.qcRecv q v = some r ∧ r ≤ τ_end
    · obtain ⟨q₀, hq₀_corr, r₀, hqc₀, hr₀_le⟩ := hfast
      obtain ⟨tp, hprod, htp_le⟩ := E.hqc_honest_origin q₀ v r₀ hq₀_corr hv_lead hqc₀
      obtain ⟨S_auth, hS_card, hS_auth⟩ := E.hqc_prod_auth v tp hv_lead hprod
      have hS_card' : P.t + 1 ≤ S_auth.card := by have := P.three_mul_t_lt; omega
      obtain ⟨qa, hqaS, hqa_corr⟩ := exists_correct_mem_of_card_ge E.hbyz hS_card'
      obtain ⟨tsa, htsa0, htsa_lt, hqaview⟩ := hS_auth qa hqaS hqa_corr
      have htv_lt_tp : E.tView v < tp := by
        have hclk := E.view_eq_some_clock_ge hqa_corr hqaview
        have hreach := E.reachTime_le_of_le_clock htsa0 hclk
        exact lt_of_le_of_lt (E.tView_le hqa_corr v) (lt_of_le_of_lt hreach htsa_lt)
      have htp_sync_lo : E.syncStart i ≤ tp := le_of_lt (lt_trans htv_gt htv_lt_tp)
      have htp_sync_hi : tp ≤ E.syncStart i + E.ℓ :=
        le_trans (le_trans htp_le hr₀_le) (le_trans hτ_end_le_cap hτ_cap_le)
      have hdeliv := E.hqc_prod_delivery_sync i v tp hv_lead hprod htp_sync_lo htp_sync_hi
      refine ⟨tp, hprod, htv_lt_tp, le_trans htp_le hr₀_le, fun q hq => ?_⟩
      obtain ⟨r, hr_eq, htp_r, hr_le⟩ := hdeliv q hq
      exact ⟨r, hr_eq, htp_r, le_min hr_le (by linarith)⟩
    · push Not at hfast
      have hno_qc : ∀ q, q ∉ E.byzantine → ∀ r, E.qcRecv q v = some r →
          min τ_end (E.tView (v + P.k)) < r := by
        intro q hq r hqr
        exact lt_of_le_of_lt (min_le_left _ _) (by
          by_contra hle; push Not at hle
          exact absurd hle (not_le_of_gt (hfast q hq r hqr)))
      have hend_lt_vk : τ_end < E.tView (v + P.k) :=
        E.tView_add_k_gt_end hv_init (le_trans htv_le_τ₁ hτ₁_le_end) hgap
          (le_trans hτ_end_le_cap (le_refl _)) hno_qc
      have hno_qc_j : ∀ j < P.k, ∀ q, q ∉ E.byzantine → ∀ r, E.qcRecv q (v + j) = some r →
          τ_end < r := by
        intro j hj q hq r hqr
        obtain ⟨q', r', hq'corr, hqr', hr'_le⟩ := E.qc_epoch_reduces_to_zero hv_init hj hq hqr
        by_contra hle; push Not at hle
        exact absurd (le_trans hr'_le hle) (not_le_of_gt (hfast q' hq'corr r' hqr'))
      -- Every `q ∈ S₀` (from `(†_{Γ, t(v)})`) sends `view v` by `τ₁`, `VC(v)` is broadcast by
      -- `τ₁ + Δ` and received by all correct processors by `τ₁ + 2Δ`.
      obtain ⟨p₀, hp₀_corr, hp₀_eq⟩ := E.exists_correct_reachTime_eq_tView v
      have hp₀_clk : E.toDriftingTrace.clock p₀ (E.tView v) = P.viewClock v :=
        le_antisymm (E.lemma2_clock_le hv_init hp₀_corr)
          (hp₀_eq ▸ E.viewClock_le_clock_reachTime hp₀_corr v)
      have hsync_tv := hsync (E.tView v) (E.tView_nonneg v)
        (le_trans (le_trans htv_le_τ₁ hτ₁_le_end) (le_trans hτ_end_le_cap hτ_cap_le))
      let S₀ := Finset.univ.filter fun q =>
        q ∉ E.byzantine ∧ E.toDriftingTrace.clock p₀ (E.tView v) - P.Γ ≤
          E.toDriftingTrace.clock q (E.tView v)
      have hS₀_card : P.t + 1 ≤ S₀.card := partialClockSync_iff.mp hsync_tv p₀ hp₀_corr
      have hS₀_recv : ∀ q ∈ S₀, ∃ trv, E.viewMsgRecv q v = some trv ∧ trv ≤ τ₁ + P.Δ := by
        intro q hqS
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hqS
        have hq_corr := hqS.1
        have hq_drift := E.clock_drift_lower hq_corr (E.tView_nonneg v) htv_le_τ₁
        have hq_clk_τ₁ : P.viewClock v ≤ E.toDriftingTrace.clock q τ₁ := by
          have hdiff : (1 - E.ρ) * (τ₁ - E.tView v) = P.Γ := by
            dsimp only [τ₁]; rw [add_sub_cancel_left]; field_simp
          linarith
        have hts_le : E.toDriftingTrace.reachTime q v ≤ τ₁ :=
          E.reachTime_le_of_le_clock (le_trans (E.tView_nonneg v) htv_le_τ₁) hq_clk_τ₁
        have hts_ge : E.tView v ≤ E.toDriftingTrace.reachTime q v := E.tView_le hq_corr v
        set ts := E.toDriftingTrace.reachTime q v
        have hts_lt_vk : ts < E.tView (v + P.k) :=
          lt_of_le_of_lt (le_trans hts_le hτ₁_le_end) hend_lt_vk
        have hts_clk := E.viewClock_le_clock_reachTime hq_corr v
        obtain ⟨w, hw_view, hvw⟩ := E.toDriftingTrace.le_view_of_isInitial_clock_le hv_init hts_clk
        have hw_lt : w < v + P.k :=
          (E.view_lt_of_lt_tView hq_corr (E.reachTime_nonneg v) hts_lt_vk).2 w hw_view
        have hw_eq : w = v := by
          rcases eq_or_lt_of_le hvw with rfl | hgt
          · rfl
          · exfalso
            rcases E.toDriftingTrace.view_eq_some_cases hw_view with
                ⟨hw_init, _⟩ | ⟨u, r, hu, hqc, hr⟩
            · have : 0 < w - v := by omega
              have : w - v < P.k := by omega
              rw [show w = v + (w - v) by omega] at hw_init
              exact P.not_isInitial_add hv_init (by omega) (by omega) hw_init
            · have huv : v ≤ u := by omega
              have huk : u - v < P.k := by omega
              rw [show u = v + (u - v) by omega] at hqc
              have hgt_end := hno_qc_j (u - v) huk q hq_corr r hqc
              linarith
        rw [hw_eq] at hw_view
        have hsent : E.viewMsgSent q v = some ts :=
          (E.hviewMsg_rule q v ts hq_corr).2 ⟨hv_init, rfl, hw_view⟩
        have hts_sync_lo : E.syncStart i ≤ ts := le_of_lt (lt_of_lt_of_le htv_gt hts_ge)
        have hts_sync_hi : ts ≤ E.syncStart i + E.ℓ :=
          le_trans (le_trans hts_le (le_trans hτ₁_le_end hτ_end_le_cap)) hτ_cap_le
        obtain ⟨trv, hrecv, _, htrv_le⟩ :=
          E.hviewMsg_delivery_sync i q v ts hq_corr hv_lead hsent hts_sync_lo hts_sync_hi
        exact ⟨trv, hrecv, by linarith⟩
      obtain ⟨ts_vc, hvc_sent, hts_vc_le⟩ :=
        E.hvc_form v S₀ (τ₁ + P.Δ) hv_init hv_lead hS₀_card hS₀_recv
      have hts_vc_ge : E.tView v < ts_vc := by
        obtain ⟨S_vc, hSvc_card, hSvc⟩ := E.hvc_sent_auth v ts_vc hv_lead hvc_sent
        obtain ⟨qv, hqvS, hqv_corr⟩ := exists_correct_mem_of_card_ge E.hbyz hSvc_card
        obtain ⟨trv, hrecv, htrv_le⟩ := hSvc qv hqvS
        obtain ⟨ts_q, hsent_q, htsq_lt⟩ := E.hviewMsg_auth qv v trv hqv_corr hv_lead hrecv
        obtain ⟨_, htsq_eq, _⟩ := (E.hviewMsg_rule qv v ts_q hqv_corr).1 hsent_q
        rw [htsq_eq] at htsq_lt
        exact lt_of_le_of_lt (E.tView_le hqv_corr v) (lt_of_lt_of_le htsq_lt htrv_le)
      have hts_vc_sync_lo : E.syncStart i ≤ ts_vc := le_of_lt (lt_trans htv_gt hts_vc_ge)
      have hts_vc_sync_hi : ts_vc ≤ E.syncStart i + E.ℓ := by
        have : τ₁ + P.Δ ≤ τ_end := by have := E.hx_vc; have := P.hΔ; nlinarith
        exact le_trans (le_trans hts_vc_le this) (le_trans hτ_end_le_cap hτ_cap_le)
      have hvc_deliv :=
        E.hvc_broadcast_sync i v ts_vc hv_lead hvc_sent hts_vc_sync_lo hts_vc_sync_hi
      -- Apply `hview_completion_sync` on `Q := correctSet P E.byzantine` across `[τ₁ + 2Δ, τ_end)`.
      have hcomp := E.hview_completion_sync i v (τ₁ + 2 * P.Δ) (correctSet P E.byzantine) hv_lead
        (by have := P.hΔ; linarith)
        (by have : τ₁ + 2 * P.Δ + E.xVc * P.Δ = τ_end := by dsimp [τ_end]; ring
            linarith)
        (card_correctSet_ge E.hbyz)
        (fun q hq => mem_correctSet_iff.mp hq)
        (fun q hq τ' hτ'_lo hτ'_hi hno_q => by
          have hq_corr := mem_correctSet_iff.mp hq
          obtain ⟨r_vc, hvc_q, _, hr_vc_le⟩ := hvc_deliv q hq_corr
          have hr_vc_le_τ' : r_vc ≤ τ' := by linarith
          have hq_clk : P.viewClock v ≤ E.toDriftingTrace.clock q τ' := by
            have := E.toDriftingTrace.vc_le_clock hvc_q hr_vc_le_τ'
            have h1 := (E.hhwClock_drift q hq_corr r_vc τ' (E.hvcRecv_valid q v r_vc hvc_q).1
              hr_vc_le_τ').1
            have h2 : 0 ≤ (1 - E.ρ) * (τ' - r_vc) :=
              mul_nonneg (le_of_lt h1ρ_pos) (by linarith)
            linarith
          obtain ⟨w, hw_view, hvw⟩ := E.toDriftingTrace.le_view_of_isInitial_clock_le hv_init hq_clk
          have hτ'0 : 0 ≤ τ' := by
            have := E.tView_nonneg v; have := P.hΔ; linarith
          have hτ'_lt_vk : τ' < E.tView (v + P.k) := by
            have h1 : τ₁ + 2 * P.Δ + E.xVc * P.Δ = τ_end := by dsimp [τ_end]; ring
            linarith
          have hw_lt : w < v + P.k := (E.view_lt_of_lt_tView hq_corr hτ'0 hτ'_lt_vk).2 w hw_view
          have hw_eq : w = v := by
            rcases eq_or_lt_of_le hvw with rfl | hgt
            · rfl
            · exfalso
              rcases E.toDriftingTrace.view_eq_some_cases hw_view with
                  ⟨hw_init, _⟩ | ⟨u, r, hu, hqc, hr⟩
              · rw [show w = v + (w - v) by omega] at hw_init
                exact P.not_isInitial_add hv_init (by omega) (by omega) hw_init
              · have huk : u - v < P.k := by omega
                rw [show u = v + (u - v) by omega] at hqc
                have hgt_end := hno_qc_j (u - v) huk q hq_corr r hqc
                have h1 : τ₁ + 2 * P.Δ + E.xVc * P.Δ = τ_end := by dsimp [τ_end]; ring
                linarith
          rwa [hw_eq] at hw_view)
      obtain ⟨tp, hprod, htp_le, hdeliv_end⟩ := hcomp
      have htp_le' : tp ≤ τ_end := by
        have h1 : τ₁ + 2 * P.Δ + E.xVc * P.Δ = τ_end := by dsimp [τ_end]; ring
        linarith
      obtain ⟨S_auth, hS_card, hS_auth⟩ := E.hqc_prod_auth v tp hv_lead hprod
      have hS_card' : P.t + 1 ≤ S_auth.card := by have := P.three_mul_t_lt; omega
      obtain ⟨qa, hqaS, hqa_corr⟩ := exists_correct_mem_of_card_ge E.hbyz hS_card'
      obtain ⟨tsa, htsa0, htsa_lt, hqaview⟩ := hS_auth qa hqaS hqa_corr
      have htv_lt_tp : E.tView v < tp := by
        have hclk := E.view_eq_some_clock_ge hqa_corr hqaview
        have hreach := E.reachTime_le_of_le_clock htsa0 hclk
        exact lt_of_le_of_lt (E.tView_le hqa_corr v) (lt_of_le_of_lt hreach htsa_lt)
      have hdeliv_sync := E.hqc_prod_delivery_sync i v tp hv_lead hprod
        (le_of_lt (lt_trans htv_gt htv_lt_tp)) (le_trans (le_trans htp_le' hτ_end_le_cap) hτ_cap_le)
      refine ⟨tp, hprod, htv_lt_tp, htp_le', fun q hq => ?_⟩
      obtain ⟨r, hr_eq, htp_r, hr_le⟩ := hdeliv_sync q hq
      exact ⟨r, hr_eq, htp_r, le_min hr_le (le_trans hr_le (by linarith))⟩
  obtain ⟨tp, _, htv_lt_tp, htp_le_end, hqc_deliv⟩ := hqc_all
  -- Step 2: Choose `τ_s` as the `(t + 1)`-th smallest receipt time of `QC(v)` among correct
  -- processors.
  let S_corr := correctSet P E.byzantine
  let recvTime : Fin P.n → ℝ := fun q => (E.qcRecv q v).getD 0
  have hrecvTime_spec : ∀ q ∈ S_corr, E.qcRecv q v = some (recvTime q) ∧
      tp ≤ recvTime q ∧ recvTime q ≤ min (tp + P.Δ) τ_cap := by
    intro q hq
    obtain ⟨r, hqr, htp_r, hr_le⟩ := hqc_deliv q (mem_correctSet_iff.mp hq)
    have hreq : recvTime q = r := by simp [recvTime, hqr]
    rw [hreq]
    exact ⟨hqr, htp_r, hr_le⟩
  let goodTimes := S_corr.image recvTime
  let candTimes := goodTimes.filter fun τ => P.t + 1 ≤ (S_corr.filter fun q => recvTime q ≤ τ).card
  have hcand_ne : candTimes.Nonempty := by
    have hgood_ne : goodTimes.Nonempty := (correctSet_nonempty E.hbyz).image _
    set τ_max := goodTimes.max' hgood_ne
    refine ⟨τ_max, Finset.mem_filter.mpr ⟨Finset.max'_mem _ hgood_ne, ?_⟩⟩
    have hsub : S_corr ⊆ S_corr.filter fun q => recvTime q ≤ τ_max := by
      intro q hq
      exact Finset.mem_filter.mpr ⟨hq, Finset.le_max' _ _ (Finset.mem_image_of_mem _ hq)⟩
    exact le_trans (le_trans (by have := P.two_mul_t_succ_le_n; omega : P.t + 1 ≤ P.n - P.t)
      (card_correctSet_ge E.hbyz)) (Finset.card_le_card hsub)
  set τs := candTimes.min' hcand_ne
  have hτs_mem : τs ∈ candTimes := Finset.min'_mem candTimes hcand_ne
  have hτs_good : τs ∈ goodTimes := (Finset.mem_filter.mp hτs_mem).1
  have hτs_ge_card : P.t + 1 ≤ (S_corr.filter fun q => recvTime q ≤ τs).card :=
    (Finset.mem_filter.mp hτs_mem).2
  obtain ⟨qs, hqs_mem, hqs_eq⟩ := Finset.mem_image.mp hτs_good
  have hτs_lo : tp ≤ τs := hqs_eq ▸ (hrecvTime_spec qs hqs_mem).2.1
  have hτs_hi : τs ≤ min (tp + P.Δ) τ_cap := hqs_eq ▸ (hrecvTime_spec qs hqs_mem).2.2
  have hτs_le_cap : τs ≤ τ_cap := le_trans hτs_hi (min_le_right _ _)
  have hτs_le_tpΔ : τs ≤ tp + P.Δ := le_trans hτs_hi (min_le_left _ _)
  have hτs_ge_tv : E.tView v < τs := lt_of_lt_of_le htv_lt_tp hτs_lo
  have hτs_nonneg : 0 ≤ τs := le_trans (E.tView_nonneg v) (le_of_lt hτs_ge_tv)
  -- Strictly fewer than `t + 1` correct processors received `QC(v)` strictly before `τ_s`.
  have hlt_card : (S_corr.filter fun q => recvTime q < τs).card < P.t + 1 := by
    by_cases hne : (S_corr.filter fun q => recvTime q < τs).Nonempty
    · have himg_ne : ((S_corr.filter fun q => recvTime q < τs).image recvTime).Nonempty :=
        hne.image _
      set τ' := ((S_corr.filter fun q => recvTime q < τs).image recvTime).max' himg_ne
      have hτ'_mem := Finset.max'_mem _ himg_ne
      obtain ⟨q', hq'f, hq'eq⟩ := Finset.mem_image.mp hτ'_mem
      have hq'S := (Finset.mem_filter.mp hq'f).1
      have hq'lt : recvTime q' < τs := (Finset.mem_filter.mp hq'f).2
      have hτ'_good : τ' ∈ goodTimes := by
        dsimp only [τ']; rw [← hq'eq]; exact Finset.mem_image_of_mem _ hq'S
      have hτ'_lt : τ' < τs := by linarith only [hq'eq, hq'lt]
      have hnot : τ' ∉ candTimes := fun hc => absurd (Finset.min'_le _ _ hc) (not_le_of_gt hτ'_lt)
      have hlt_t1 : (S_corr.filter fun q => recvTime q ≤ τ').card < P.t + 1 := by
        by_contra hge; push Not at hge
        exact hnot (Finset.mem_filter.mpr ⟨hτ'_good, hge⟩)
      have hsub :
          S_corr.filter (fun q => recvTime q < τs) ⊆
            S_corr.filter (fun q => recvTime q ≤ τ') := by
        intro q hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
          Finset.le_max' _ _ (Finset.mem_image_of_mem _ hq)⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) hlt_t1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.succ_pos _
  -- Step 3: No correct processor receives `QC(v + 1)` (or `QC(v + j)` for `1 ≤ j < k`) by `τ_s`.
  have hno_qc1 : ∀ p, p ∉ E.byzantine → ∀ r, E.qcRecv p (v + 1) = some r → τs < r := by
    intro p hp r hqc
    by_contra hle; push Not at hle
    obtain ⟨t_first, ht0, htu, Q, hQcard, hQ⟩ := E.hqc_min_formation_time p (v + 1) r hp hqc
    have hQsub : Q ⊆ S_corr.filter fun q => recvTime q < τs := by
      intro q hq
      obtain ⟨hq_corr, hqview⟩ := hQ q hq
      have hqS : q ∈ S_corr := mem_correctSet_iff.mpr hq_corr
      refine Finset.mem_filter.mpr ⟨hqS, ?_⟩
      rcases E.toDriftingTrace.view_eq_some_cases hqview with ⟨hinit, _⟩ | ⟨u, r', hu, hqc', hr'⟩
      · exfalso
        have hk3 := P.hk
        exact P.not_isInitial_add hv_init (by omega) (by omega) hinit
      · have hueq : u = v := by omega
        rw [hueq] at hqc'
        rw [(hrecvTime_spec q hqS).1] at hqc'
        injection hqc' with hr'eq
        rw [hr'eq]
        linarith only [hle, htu, E.hu_pos, hr', hr'eq]
    have := le_trans hQcard (Finset.card_le_card hQsub)
    omega
  have hno_qcj : ∀ j, 1 ≤ j → j < P.k → ∀ p, p ∉ E.byzantine → ∀ r,
      E.qcRecv p (v + j) = some r → τs < r := by
    intro j
    induction j with
    | zero => intro h1; omega
    | succ m ih =>
      intro _ hjk p hp r hqc
      by_cases hm0 : m = 0
      · subst hm0; exact hno_qc1 p hp r hqc
      · obtain ⟨q, r', hqcorr, hqc', hr'_lt⟩ :=
          E.qc_epoch_sequential hv_init (by omega) hjk hp hqc
        rw [show v + (m + 1) - 1 = v + m by omega] at hqc'
        exact lt_trans (ih (by omega) (by omega) q hqcorr r' hqc') hr'_lt
  -- Step 4: Show `τ_s < t(v + k)`.
  have hτs_lt_vk : τs < E.tView (v + P.k) := by
    by_contra hle; push Not at hle
    set τ_hit := E.tView (v + P.k)
    obtain ⟨p_k, hp_k_corr, hp_k_eq⟩ := E.exists_correct_reachTime_eq_tView (v + P.k)
    have hp_k_clk : P.viewClock (v + P.k) ≤ E.toDriftingTrace.clock p_k τ_hit := by
      have hclk := E.viewClock_le_clock_reachTime hp_k_corr (v + P.k)
      rwa [hp_k_eq] at hclk
    have hv_le_vk : E.tView v ≤ τ_hit := by
      have h1 := E.tView_le hp_k_corr v
      have h2 : E.toDriftingTrace.reachTime p_k v ≤ E.toDriftingTrace.reachTime p_k (v + P.k) :=
        E.reachTime_le_of_le_clock (E.reachTime_nonneg (v + P.k))
          (le_trans (P.viewClock_le_iff.mpr (Nat.le_add_right v P.k))
            (E.viewClock_le_clock_reachTime hp_k_corr (v + P.k)))
      linarith only [h1, h2, hp_k_eq]
    have hupper : P.viewClock (v + P.k) ≤ P.viewClock (v + 1) +
        max ((1 + E.ρ) * P.Δ) ((1 + E.ρ) * (τ_cap - E.tView v) - P.Γ) := by
      have hrhs_max : (1 + E.ρ) * (τ_cap - E.tView v) - P.Γ ≤
          max ((1 + E.ρ) * P.Δ) ((1 + E.ρ) * (τ_cap - E.tView v) - P.Γ) := le_max_right _ _
      have hlhs_max : (1 + E.ρ) * P.Δ ≤
          max ((1 + E.ρ) * P.Δ) ((1 + E.ρ) * (τ_cap - E.tView v) - P.Γ) := le_max_left _ _
      rcases E.toDriftingTrace.clock_attained p_k τ_hit with
          h | ⟨u, r, hvc, hr, hclk⟩ | ⟨u, r, hqc, hr, hclk⟩
      · have hhw0 := E.toDriftingTrace.hwClock_le_clock p_k (E.tView v)
        have hclk0 := E.lemma2_clock_le hv_init hp_k_corr
        have hdr := (E.hhwClock_drift p_k hp_k_corr (E.tView v) τ_hit (E.tView_nonneg v) hv_le_vk).2
        have hmul : (1 + E.ρ) * (τ_hit - E.tView v) ≤ (1 + E.ρ) * (τ_cap - E.tView v) :=
          mul_le_mul_of_nonneg_left (by linarith only [hle, hτs_le_cap]) h1ρ_nonneg
        have hsucc := P.viewClock_succ v
        linarith only [hp_k_clk, h, hhw0, hclk0, hdr, hmul, hsucc, hrhs_max]
      · by_cases hr_le : r ≤ E.tView v
        · have h1 := E.toDriftingTrace.vc_le_clock hvc hr_le
          have hclk0 := E.lemma2_clock_le hv_init hp_k_corr
          have hdr := (E.hhwClock_drift p_k hp_k_corr (E.tView v) τ_hit
            (E.tView_nonneg v) hv_le_vk).2
          have hmul : (1 + E.ρ) * (τ_hit - E.tView v) ≤ (1 + E.ρ) * (τ_cap - E.tView v) :=
            mul_le_mul_of_nonneg_left (by linarith only [hle, hτs_le_cap]) h1ρ_nonneg
          have hsucc := P.viewClock_succ v
          linarith only [hp_k_clk, hclk, h1, hclk0, hdr, hmul, hsucc, hrhs_max]
        · push Not at hr_le
          have hu_init : P.IsInitial u := (E.hvcRecv_valid p_k u r hvc).2
          have hu_lt : u < v + P.k := by
            by_contra hge; push Not at hge
            obtain ⟨S, hScard, hS⟩ := E.hvc_unforgeable p_k u r hp_k_corr hvc
            obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hScard
            obtain ⟨ts, hts0, hts_lt, hqview⟩ := hS q hqS hqcorr
            have := (E.view_lt_of_lt_tView hqcorr hts0 (lt_of_lt_of_le hts_lt hr)).2 u hqview
            omega
          have hu_le_v : u ≤ v := P.le_of_isInitial_lt_add_k hv_init hu_init hu_lt
          have hcu_le : P.viewClock u ≤ P.viewClock v := P.viewClock_le_iff.mpr hu_le_v
          have hr0 := (E.hvcRecv_valid p_k u r hvc).1
          have hdr := (E.hhwClock_drift p_k hp_k_corr r τ_hit hr0 hr).2
          have hmul : (1 + E.ρ) * (τ_hit - r) ≤ (1 + E.ρ) * (τ_cap - E.tView v) :=
            mul_le_mul_of_nonneg_left (by linarith only [hr_le, hle, hτs_le_cap]) h1ρ_nonneg
          have hsucc := P.viewClock_succ v
          linarith only [hp_k_clk, hclk, hcu_le, hdr, hmul, hsucc, hrhs_max]
      · by_cases hr_le : r ≤ E.tView v
        · have h1 := E.toDriftingTrace.qc_le_clock hqc hr_le
          have hclk0 := E.lemma2_clock_le hv_init hp_k_corr
          have hdr := (E.hhwClock_drift p_k hp_k_corr (E.tView v) τ_hit
            (E.tView_nonneg v) hv_le_vk).2
          have hmul : (1 + E.ρ) * (τ_hit - E.tView v) ≤ (1 + E.ρ) * (τ_cap - E.tView v) :=
            mul_le_mul_of_nonneg_left (by linarith only [hle, hτs_le_cap]) h1ρ_nonneg
          have hsucc := P.viewClock_succ v
          linarith only [hp_k_clk, hclk, h1, hclk0, hdr, hmul, hsucc, hrhs_max]
        · push Not at hr_le
          have hu_le_v : u ≤ v := by
            by_contra hgt; push Not at hgt
            by_cases hu_lt_vk : u < v + P.k
            · have hj1 : 1 ≤ u - v := by omega
              have hjk : u - v < P.k := by omega
              rw [show u = v + (u - v) by omega] at hqc
              have := hno_qcj (u - v) hj1 hjk p_k hp_k_corr r hqc
              linarith only [this, hr, hle]
            · push Not at hu_lt_vk
              obtain ⟨S, hScard, hS⟩ := E.hqc_unforgeable p_k u r hp_k_corr hqc
              have hScard' : P.t + 1 ≤ S.card := by have := P.three_mul_t_lt; omega
              obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hScard'
              obtain ⟨ts, hts0, hts_lt, hqview⟩ := hS q hqS hqcorr
              have := (E.view_lt_of_lt_tView hqcorr hts0 (lt_of_lt_of_le hts_lt hr)).2 u hqview
              omega
          rcases eq_or_lt_of_le hu_le_v with huv_eq | hu_lt_v
          · have hpk_S : p_k ∈ S_corr := mem_correctSet_iff.mpr hp_k_corr
            rw [huv_eq] at hqc hclk
            rw [(hrecvTime_spec p_k hpk_S).1] at hqc
            injection hqc with hr_eq
            have htp_r : tp ≤ r := hr_eq ▸ (hrecvTime_spec p_k hpk_S).2.1
            have hr0 := E.hqcRecv_nonneg p_k v r (by rw [(hrecvTime_spec p_k hpk_S).1, hr_eq])
            have hdr := (E.hhwClock_drift p_k hp_k_corr r τ_hit hr0 hr).2
            have hmul : (1 + E.ρ) * (τ_hit - r) ≤ (1 + E.ρ) * P.Δ :=
              mul_le_mul_of_nonneg_left (by linarith only [hle, hτs_le_tpΔ, htp_r]) h1ρ_nonneg
            linarith only [hp_k_clk, hclk, hdr, hmul, hlhs_max]
          · have hcu_le : P.viewClock (u + 1) ≤ P.viewClock v :=
              P.viewClock_le_iff.mpr (by omega)
            have hr0 := E.hqcRecv_nonneg p_k u r hqc
            have hdr := (E.hhwClock_drift p_k hp_k_corr r τ_hit hr0 hr).2
            have hmul : (1 + E.ρ) * (τ_hit - r) ≤ (1 + E.ρ) * (τ_cap - E.tView v) :=
              mul_le_mul_of_nonneg_left (by linarith only [hr_le, hle, hτs_le_cap]) h1ρ_nonneg
            have hsucc := P.viewClock_succ v
            linarith only [hp_k_clk, hclk, hcu_le, hdr, hmul, hsucc, hrhs_max]
    have hmul_eq : (1 + E.ρ) * (τ_cap - E.tView v) =
        (1 + E.ρ) / (1 - E.ρ) * P.Γ + (1 + E.ρ) * (E.xVc + 3) * P.Δ := by
      dsimp only [τ_cap, τ₁]; ring
    have hΔ_lt : (1 + E.ρ) * P.Δ < (1 + E.ρ) * (τ_cap - E.tView v) := by
      have : P.Δ < P.Γ / (1 - E.ρ) + (E.xVc + 3) * P.Δ := by
        have := P.hΓ_pos; have := E.hx_vc; have := P.hΔ
        have : 0 < P.Γ / (1 - E.ρ) := div_pos P.hΓ_pos h1ρ_pos
        nlinarith
      rw [show τ_cap - E.tView v = P.Γ / (1 - E.ρ) + (E.xVc + 3) * P.Δ by
        dsimp only [τ_cap, τ₁]; ring]
      nlinarith [E.hρ_nonneg]
    have hmax_lt : P.viewClock (v + 1) +
        max ((1 + E.ρ) * P.Δ) ((1 + E.ρ) * (τ_cap - E.tView v) - P.Γ) < P.viewClock (v + P.k) := by
      have hvk_eq : P.viewClock (v + P.k) = P.viewClock v + (P.k : ℝ) * P.Γ := P.viewClock_add v P.k
      have hv1_eq : P.viewClock (v + 1) = P.viewClock v + P.Γ := P.viewClock_succ v
      have h1 : P.Γ + (1 + E.ρ) * P.Δ < (P.k : ℝ) * P.Γ := by
        have h_ge : P.Γ ≤ (1 + E.ρ) / (1 - E.ρ) * P.Γ := by
          have : 1 ≤ (1 + E.ρ) / (1 - E.ρ) := by
            rw [le_div_iff₀ h1ρ_pos]; linarith [E.hρ_nonneg]
          nlinarith [P.hΓ_pos]
        have h5 : (1 + E.ρ) * P.Δ ≤ (1 + E.ρ) * (E.xVc + 3) * P.Δ := by
          have := E.hx_vc; have := P.hΔ; nlinarith [E.hρ_nonneg]
        linarith only [h_ge, h5, hgap]
      have h2 : P.Γ + ((1 + E.ρ) * (τ_cap - E.tView v) - P.Γ) < (P.k : ℝ) * P.Γ := by
        linarith only [hmul_eq, hgap]
      rw [hvk_eq, hv1_eq]
      rcases le_total ((1 + E.ρ) * P.Δ) ((1 + E.ρ) * (τ_cap - E.tView v) - P.Γ) with hle' | hle'
      · rw [max_eq_right hle']; linarith only [h2]
      · rw [max_eq_left hle']; linarith only [h1]
    linarith only [hupper, hmax_lt]
  -- Step 5: Conclude `PartialClockSync P byzantine (syncRestoredSpread P ρ x_vc)` at `τ_s`.
  refine ⟨τs, le_trans (le_of_lt htv_gt) (le_of_lt hτs_ge_tv), le_trans hτs_le_cap hτ_cap_le, ?_⟩
  rw [partialClockSync_iff]
  intro p hp
  have hp_up : E.toDriftingTrace.clock p τs ≤
      P.viewClock (v + 1) + syncRestoredSpread P E.ρ E.xVc := by
    have hspread_eq : (1 + E.ρ) * (τ_cap - E.tView v) - P.Γ =
        (2 * E.ρ / (1 - E.ρ)) * P.Γ + (1 + E.ρ) * (E.xVc + 3) * P.Δ := by
      dsimp only [τ_cap, τ₁]
      have : (1 + E.ρ) * (P.Γ / (1 - E.ρ)) - P.Γ = (2 * E.ρ / (1 - E.ρ)) * P.Γ := by
        field_simp; ring
      have hlin : (1 + E.ρ) *
          (E.tView v + P.Γ / (1 - E.ρ) + (E.xVc + 3) * P.Δ - E.tView v) - P.Γ =
          ((1 + E.ρ) * (P.Γ / (1 - E.ρ)) - P.Γ) + (1 + E.ρ) * (E.xVc + 3) * P.Δ := by ring
      linarith only [this, hlin]
    have hrhs1 : (1 + E.ρ) * P.Δ ≤ syncRestoredSpread P E.ρ E.xVc := le_max_left _ _
    have hrhs2 : (1 + E.ρ) * (τ_cap - E.tView v) - P.Γ ≤ syncRestoredSpread P E.ρ E.xVc := by
      rw [hspread_eq]; exact le_max_right _ _
    rcases E.toDriftingTrace.clock_attained p τs with
        h | ⟨u, r, hvc, hr, hclk⟩ | ⟨u, r, hqc, hr, hclk⟩
    · have hhw0 := E.toDriftingTrace.hwClock_le_clock p (E.tView v)
      have hclk0 := E.lemma2_clock_le hv_init hp
      have hdr := (E.hhwClock_drift p hp (E.tView v) τs (E.tView_nonneg v) (le_of_lt hτs_ge_tv)).2
      have hmul : (1 + E.ρ) * (τs - E.tView v) ≤ (1 + E.ρ) * (τ_cap - E.tView v) :=
        mul_le_mul_of_nonneg_left (by linarith only [hτs_le_cap]) h1ρ_nonneg
      have hsucc := P.viewClock_succ v
      linarith only [h, hhw0, hclk0, hdr, hmul, hsucc, hrhs2]
    · by_cases hr_le : r ≤ E.tView v
      · have h1 := E.toDriftingTrace.vc_le_clock hvc hr_le
        have hclk0 := E.lemma2_clock_le hv_init hp
        have hdr := (E.hhwClock_drift p hp (E.tView v) τs (E.tView_nonneg v) (le_of_lt hτs_ge_tv)).2
        have hmul : (1 + E.ρ) * (τs - E.tView v) ≤ (1 + E.ρ) * (τ_cap - E.tView v) :=
          mul_le_mul_of_nonneg_left (by linarith only [hτs_le_cap]) h1ρ_nonneg
        have hsucc := P.viewClock_succ v
        linarith only [hclk, h1, hclk0, hdr, hmul, hsucc, hrhs2]
      · push Not at hr_le
        have hu_init : P.IsInitial u := (E.hvcRecv_valid p u r hvc).2
        have hu_lt : u < v + P.k := by
          by_contra hge; push Not at hge
          obtain ⟨S, hScard, hS⟩ := E.hvc_unforgeable p u r hp hvc
          obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hScard
          obtain ⟨ts, hts0, hts_lt, hqview⟩ := hS q hqS hqcorr
          have hlt_vk : ts < E.tView (v + P.k) :=
            lt_trans (lt_of_lt_of_le hts_lt hr) hτs_lt_vk
          have := (E.view_lt_of_lt_tView hqcorr hts0 hlt_vk).2 u hqview
          omega
        have hu_le_v : u ≤ v := P.le_of_isInitial_lt_add_k hv_init hu_init hu_lt
        have hcu_le : P.viewClock u ≤ P.viewClock v := P.viewClock_le_iff.mpr hu_le_v
        have hr0 := (E.hvcRecv_valid p u r hvc).1
        have hdr := (E.hhwClock_drift p hp r τs hr0 hr).2
        have hmul : (1 + E.ρ) * (τs - r) ≤ (1 + E.ρ) * (τ_cap - E.tView v) :=
          mul_le_mul_of_nonneg_left (by linarith only [hr_le, hτs_le_cap]) h1ρ_nonneg
        have hsucc := P.viewClock_succ v
        linarith only [hclk, hcu_le, hdr, hmul, hsucc, hrhs2]
    · by_cases hr_le : r ≤ E.tView v
      · have h1 := E.toDriftingTrace.qc_le_clock hqc hr_le
        have hclk0 := E.lemma2_clock_le hv_init hp
        have hdr := (E.hhwClock_drift p hp (E.tView v) τs (E.tView_nonneg v) (le_of_lt hτs_ge_tv)).2
        have hmul : (1 + E.ρ) * (τs - E.tView v) ≤ (1 + E.ρ) * (τ_cap - E.tView v) :=
          mul_le_mul_of_nonneg_left (by linarith only [hτs_le_cap]) h1ρ_nonneg
        have hsucc := P.viewClock_succ v
        linarith only [hclk, h1, hclk0, hdr, hmul, hsucc, hrhs2]
      · push Not at hr_le
        have hu_le_v : u ≤ v := by
          by_contra hgt; push Not at hgt
          by_cases hu_lt_vk : u < v + P.k
          · have hj1 : 1 ≤ u - v := by omega
            have hjk : u - v < P.k := by omega
            rw [show u = v + (u - v) by omega] at hqc
            have := hno_qcj (u - v) hj1 hjk p hp r hqc
            linarith only [this, hr]
          · push Not at hu_lt_vk
            obtain ⟨S, hScard, hS⟩ := E.hqc_unforgeable p u r hp hqc
            have hScard' : P.t + 1 ≤ S.card := by have := P.three_mul_t_lt; omega
            obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hScard'
            obtain ⟨ts, hts0, hts_lt, hqview⟩ := hS q hqS hqcorr
            have hlt_vk : ts < E.tView (v + P.k) :=
              lt_trans (lt_of_lt_of_le hts_lt hr) hτs_lt_vk
            have := (E.view_lt_of_lt_tView hqcorr hts0 hlt_vk).2 u hqview
            omega
        rcases eq_or_lt_of_le hu_le_v with huv_eq | hu_lt_v
        · have hp_S : p ∈ S_corr := mem_correctSet_iff.mpr hp
          rw [huv_eq] at hqc hclk
          rw [(hrecvTime_spec p hp_S).1] at hqc
          injection hqc with hr_eq
          have htp_r : tp ≤ r := hr_eq ▸ (hrecvTime_spec p hp_S).2.1
          have hr0 := E.hqcRecv_nonneg p v r (by rw [(hrecvTime_spec p hp_S).1, hr_eq])
          have hdr := (E.hhwClock_drift p hp r τs hr0 hr).2
          have hmul : (1 + E.ρ) * (τs - r) ≤ (1 + E.ρ) * P.Δ :=
            mul_le_mul_of_nonneg_left (by linarith only [hτs_le_tpΔ, htp_r]) h1ρ_nonneg
          linarith only [hclk, hdr, hmul, hrhs1]
        · have hcu_le : P.viewClock (u + 1) ≤ P.viewClock v := P.viewClock_le_iff.mpr (by omega)
          have hr0 := E.hqcRecv_nonneg p u r hqc
          have hdr := (E.hhwClock_drift p hp r τs hr0 hr).2
          have hmul : (1 + E.ρ) * (τs - r) ≤ (1 + E.ρ) * (τ_cap - E.tView v) :=
            mul_le_mul_of_nonneg_left (by linarith only [hr_le, hτs_le_cap]) h1ρ_nonneg
          have hsucc := P.viewClock_succ v
          linarith only [hclk, hcu_le, hdr, hmul, hsucc, hrhs2]
  have hsub : S_corr.filter (fun q => recvTime q ≤ τs) ⊆ Finset.univ.filter fun q =>
      q ∉ E.byzantine ∧
        E.toDriftingTrace.clock p τs - syncRestoredSpread P E.ρ E.xVc ≤
          E.toDriftingTrace.clock q τs := by
    intro q hq
    have hqS := (Finset.mem_filter.mp hq).1
    have hq_le := (Finset.mem_filter.mp hq).2
    have hq_corr := mem_correctSet_iff.mp hqS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hq_corr, ?_⟩
    have hqr := (hrecvTime_spec q hqS).1
    have h1 := E.toDriftingTrace.qc_le_clock hqr hq_le
    have h2 := (E.hhwClock_drift q hq_corr (recvTime q) τs
      (E.hqcRecv_nonneg q v (recvTime q) hqr) hq_le).1
    have h3 : 0 ≤ (1 - E.ρ) * (τs - recvTime q) :=
      mul_nonneg (le_of_lt h1ρ_pos) (sub_nonneg.mpr hq_le)
    linarith only [hp_up, h1, h2, h3]
  exact le_trans hτs_ge_card (Finset.card_le_card hsub)

end DriftingFeverExecution

/-- Core inductive preservation theorem for oscillating synchrony and bounded clock drift
(Section 5.2, lines 528–535). -/
theorem partialClockSync_forever_core {P : FeverParams}
    (B : Finset (Fin P.n)) (clock : Fin P.n → ℝ → ℝ)
    (ρ Δ₀ u ℓ tMax : ℝ) (hρ_nonneg : 0 ≤ ρ) (hℓ_nonneg : 0 ≤ ℓ) (hT_pos : 0 < tMax)
    (syncStart : ℕ → ℝ) (hsync_zero_nonneg : 0 ≤ syncStart 0) (hsync_zero_lt : syncStart 0 < tMax)
    (hsync_step_ge : ∀ i, syncStart i + ℓ ≤ syncStart (i + 1))
    (hsync_step_lt : ∀ i, syncStart (i + 1) - syncStart i < tMax)
    (hsync_unbounded : ∀ τ : ℝ, ∃ i : ℕ, τ < syncStart i)
    (hinit_tight : PartialClockSync P B Δ₀ (fun p => clock p 0))
    (hsync_restore : ∀ i,
      (∀ τ, 0 ≤ τ → τ ≤ syncStart i + ℓ → PartialClockSync P B P.Γ (fun p => clock p τ)) →
      ∃ τs, syncStart i ≤ τs ∧ τs ≤ syncStart i + ℓ ∧
        PartialClockSync P B Δ₀ (fun p => clock p τs))
    (hspread_evolution : ∀ τ₀ τ Γ₀, 0 ≤ τ₀ → τ₀ ≤ τ →
      PartialClockSync P B Γ₀ (fun p => clock p τ₀) →
      PartialClockSync P B (max Γ₀ (P.Γ - (1 - ρ) * u) + 2 * ρ * (τ - τ₀))
        (fun p => clock p τ))
    (hbudget_Δ : Δ₀ + 2 * ρ * (2 * tMax) ≤ P.Γ)
    (hbudget_u : 2 * ρ * (2 * tMax) ≤ (1 - ρ) * u) :
    ∀ τ : ℝ, 0 ≤ τ → PartialClockSync P B P.Γ (fun p => clock p τ) := by
  have hmax : max Δ₀ (P.Γ - (1 - ρ) * u) + 2 * ρ * (2 * tMax) ≤ P.Γ := by
    rcases le_total Δ₀ (P.Γ - (1 - ρ) * u) with hle | hle
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hle]; linarith
  have hsync_nonneg : ∀ m : ℕ, 0 ≤ syncStart m := by
    intro m; induction m with
    | zero => exact hsync_zero_nonneg
    | succ m ihm => linarith [hsync_step_ge m]
  have hprop : ∀ τ₀ τ, 0 ≤ τ₀ → τ₀ ≤ τ → τ - τ₀ ≤ 2 * tMax →
      PartialClockSync P B Δ₀ (fun p => clock p τ₀) →
      PartialClockSync P B P.Γ (fun p => clock p τ) := by
    intro τ₀ τ hτ₀ hle hdiff hsync₀
    refine (hspread_evolution τ₀ τ Δ₀ hτ₀ hle hsync₀).mono ?_
    have h2ρ : 0 ≤ 2 * ρ := by linarith
    have hdrift : 2 * ρ * (τ - τ₀) ≤ 2 * ρ * (2 * tMax) := by nlinarith
    linarith
  have hind : ∀ i : ℕ, ∀ τ : ℝ, 0 ≤ τ → τ ≤ syncStart i →
      PartialClockSync P B P.Γ (fun p => clock p τ) := by
    intro i; induction i with
    | zero =>
      intro τ hτ0 hτ_le
      exact hprop 0 τ (le_refl 0) hτ0 (by linarith) hinit_tight
    | succ i ih =>
      have hbound_i : ∀ τ : ℝ, 0 ≤ τ → τ ≤ syncStart i + ℓ →
          PartialClockSync P B P.Γ (fun p => clock p τ) := by
        intro τ hτ0 hτ_le
        rcases le_or_gt τ (syncStart i) with hle | _
        · exact ih τ hτ0 hle
        · cases i with
          | zero =>
            exact hprop 0 τ (le_refl 0) hτ0
              (by linarith [hsync_step_ge 0, hsync_step_lt 0]) hinit_tight
          | succ j =>
            have hprev : ∀ τ', 0 ≤ τ' → τ' ≤ syncStart j + ℓ →
                PartialClockSync P B P.Γ (fun p => clock p τ') :=
              fun τ' h0 hle' => ih τ' h0 (le_trans hle' (hsync_step_ge j))
            obtain ⟨τs, hτs_ge, _, hτs_sync⟩ := hsync_restore j hprev
            exact hprop τs τ (le_trans (hsync_nonneg j) hτs_ge) (by linarith [hsync_step_ge j])
              (by linarith [hsync_step_lt j, hsync_step_ge (j + 1), hsync_step_lt (j + 1)])
              hτs_sync
      obtain ⟨τs, hτs_ge, hτs_le, hτs_sync⟩ := hsync_restore i hbound_i
      intro τ hτ0 hτ_le
      rcases le_or_gt τ τs with hle | hgt
      · exact hbound_i τ hτ0 (le_trans hle hτs_le)
      · exact hprop τs τ (le_trans (hsync_nonneg i) hτs_ge) (le_of_lt hgt)
          (by linarith [hsync_step_lt i]) hτs_sync
  intro τ hτ0
  obtain ⟨i, hi⟩ := hsync_unbounded τ
  exact hind i τ hτ0 (le_of_lt hi)

namespace DriftingFeverExecution

variable {P : FeverParams} (E : DriftingFeverExecution P)

/-- **Section 5.2 Derived Global Preservation Theorem** (lines 528–535, repaired for
`(x_vc + 3) * Δ < Γ`): under the drift budget `syncRestoredSpread P ρ x_vc + 2ρ(2T_max) ≤ Γ` and
`2ρ(2T_max) ≤ (1 - ρ)u`, derived `sync_restore` and `spread_evolution` jointly prove `(†_{Γ, τ})`
for all `τ ≥ 0`. -/
theorem partialClockSync_forever
    (hgap : (1 + E.ρ) / (1 - E.ρ) * P.Γ + (1 + E.ρ) * (E.xVc + 3) * P.Δ < (P.k : ℝ) * P.Γ)
    (hℓ : ((P.t + 1 : ℝ) * (P.k : ℝ) + 1) * P.Γ / (1 - E.ρ) + (E.xVc + 3) * P.Δ ≤ E.ℓ)
    (hbudget_Δ : syncRestoredSpread P E.ρ E.xVc + 2 * E.ρ * (2 * E.tMax) ≤ P.Γ)
    (hbudget_u : 2 * E.ρ * (2 * E.tMax) ≤ (1 - E.ρ) * E.u) :
    ∀ τ : ℝ, 0 ≤ τ → PartialClockSync P E.byzantine P.Γ (fun p => E.toDriftingTrace.clock p τ) :=
  partialClockSync_forever_core E.byzantine E.toDriftingTrace.clock E.ρ
    (syncRestoredSpread P E.ρ E.xVc) E.u E.ℓ E.tMax E.hρ_nonneg E.hℓ_nonneg E.hT_pos
    E.syncStart E.hsync_zero_nonneg E.hsync_zero_lt E.hsync_step_ge E.hsync_step_lt
    E.hsync_unbounded
    (E.hinit_tight.mono (le_max_left ((1 + E.ρ) * P.Δ) _))
    (fun i hs => E.sync_restore i hgap hℓ hs)
    (fun _ _ _ h0 hle hs => E.spread_evolution h0 hle hs)
    hbudget_Δ hbudget_u

end DriftingFeverExecution

end Papers.arxiv_2301_09881
