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
import Mathlib.Tactic.Ring

/-!
# Fever: Word Complexity, Latency, and Theorem 1

This module proves Lemma 5 and Theorem 1 of Andrew Lewis-Pye and
Ittai Abraham, *Fever: Optimal Responsive View Synchronisation* (`arXiv:2301.09881`).

## Main definitions

* `FeverExecution.HasStartedByGST`: Standard partial-synchrony startup condition ensuring that at
  least `t + 1` correct processors have begun the protocol (`clock ≥ 0`) by `GST` (implied
  automatically by `Γ ≤ GST` or synchronized start `initClock = 0`).
* `FeverExecution.tStar`: The least time `t* > GST` at which some correct leader `lead(v)`
  produces a QC for view `v` (Section 2, "Complexity measures", line 310).

## Main results

* `FeverExecution.pre_gst_vc_sent`: Every initial view `u` with `t(u + k) ≤ GST` and correct
  leader broadcasts its VC by `GST + δ`.
* `FeverExecution.lemma5_word_complexity`: Worst-case Fever word complexity in
  `(GST + 2 * δ, t*]` (and `(GST + 2 * Δ, t*]`) is at most `(f + 6) * n = O(fn + n)`.
* `FeverExecution.lemma5_word_complexity_of_pre_gst_vc`: When pre-GST honest initial views
  broadcast their VCs at or before `GST`, the same `(f + 6) * n` bound holds from `GST + δ` (and
  `GST + Δ`).
* `FeverExecution.lemma5_latency`: Worst-case latency `t* - GST` is at most
  `3 * k * x * Δ * f + (3 * x + 6) * δ = O(Δ * f + δ)` for all `0 ≤ f ≤ t`.
* `FeverExecution.theorem1_fever`: Theorem 1 (`\label{t1}`, lines 164–172), together with
  specializations `theorem1_f_zero` (`O(n)` words, `O(δ)` latency) and `theorem1_f_eq_t`
  (`O(n²)` words, `O(Δ * n)` latency).
-/

public section

namespace Papers.arxiv_2301_09881

namespace FeverExecution

variable {P : FeverParams} (E : FeverExecution P)

/-! ### Round-robin leader structure and existence of post-GST QCs -/

/-- Standard partial-synchrony startup condition: at least `t + 1` correct processors have local
clock `≥ 0` at `GST`. Implied automatically by either `P.Γ ≤ E.gst` or all `initClock = 0`. -/
def HasStartedByGST : Prop :=
  ∃ S : Finset (Fin P.n), P.t + 1 ≤ S.card ∧
    ∀ q ∈ S, q ∉ E.byzantine ∧ 0 ≤ E.toRawTrace.clock q E.gst

/-- Characterization of `HasStartedByGST`. -/
theorem hasStartedByGST_iff :
    E.HasStartedByGST ↔
      ∃ S : Finset (Fin P.n), P.t + 1 ≤ S.card ∧
        ∀ q ∈ S, q ∉ E.byzantine ∧ 0 ≤ E.toRawTrace.clock q E.gst := by
  rfl

/-- `P.Γ ≤ E.gst` implies `HasStartedByGST` (via `(†_{Γ, 0})`). -/
theorem hasStartedByGST_of_Γ_le_gst (h : P.Γ ≤ E.gst) : E.HasStartedByGST := by
  obtain ⟨p₀, hp₀, hinit0⟩ := E.hinit_zero
  have hsync := partialClockSync_iff.mp E.hinit_sync p₀ hp₀
  refine ⟨Finset.univ.filter fun q => q ∉ E.byzantine ∧ E.initClock p₀ - P.Γ ≤ E.initClock q,
    hsync, fun q hq => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  have hclk := E.toRawTrace.initClock_add_le_clock q E.gst
  exact ⟨hq.1, by linarith⟩

/-- Synchronized start (`∀ q ∉ B, initClock q = 0`) implies `HasStartedByGST`. -/
theorem hasStartedByGST_of_sync_start (h : ∀ q, q ∉ E.byzantine → E.initClock q = 0) :
    E.HasStartedByGST := by
  refine ⟨correctSet P E.byzantine, ?_, fun q hq => ?_⟩
  · have h1 := card_correctSet_ge E.hbyz
    have h2 := P.three_mul_t_lt
    omega
  · rw [mem_correctSet_iff] at hq
    have hclk := E.toRawTrace.initClock_add_le_clock q E.gst
    rw [h q hq, zero_add] at hclk
    exact ⟨hq, le_trans E.hgst hclk⟩

/-- Modular injectivity helper: integers `a, b` with `|a - b| < n` and `a % n = b % n` are equal.
-/
private theorem eq_of_mod_eq_of_sub_lt {n a b : ℕ} (hn : 0 < n) (hmod : a % n = b % n)
    (hlt1 : a - b < n) (hlt2 : b - a < n) : a = b := by
  have haux : ∀ x y : ℕ, x < y → y - x < n → x % n ≠ y % n := by
    intro x y hxy hdiff hEq
    have hy : y = x + (y - x) := by omega
    rw [hy, Nat.add_mod, Nat.mod_eq_of_lt hdiff] at hEq
    have hxmod := Nat.mod_lt x hn
    by_cases hsum : x % n + (y - x) < n
    · rw [Nat.mod_eq_of_lt hsum] at hEq
      omega
    · have hsub : (x % n + (y - x)) % n = x % n + (y - x) - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hEq
      omega
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd hmod (haux a b hlt hlt2)
  · rfl
  · exact absurd hmod.symm (haux b a hgt hlt1)

/-- In any block of `f + 1` consecutive epochs starting at an epoch index `e₀`, at least one epoch
has a correct leader. -/
theorem exists_correct_epoch_in_window (e₀ : ℕ) :
    ∃ d ≤ E.toRawTrace.actualFaults, P.lead ((e₀ + d) * P.k) ∉ E.byzantine := by
  by_contra h
  push Not at h
  have hlt_n : E.toRawTrace.actualFaults + 1 ≤ P.n := by
    rw [E.toRawTrace.actualFaults_eq]
    have h1 := E.hbyz
    have h2 := P.t_lt_n
    omega
  let img := (Finset.range (E.toRawTrace.actualFaults + 1)).image fun d => P.lead ((e₀ + d) * P.k)
  have hinj : Set.InjOn (fun d => P.lead ((e₀ + d) * P.k))
      (Finset.range (E.toRawTrace.actualFaults + 1) : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    simp only [Finset.coe_range, Set.mem_Iio] at hd₁ hd₂
    have hval : (e₀ + d₁) % P.n = (e₀ + d₂) % P.n := by
      have := congrArg Fin.val heq
      simpa [FeverParams.lead_val, Nat.mul_div_cancel _ P.hk_pos] using this
    have := eq_of_mod_eq_of_sub_lt P.hn hval (by omega) (by omega)
    omega
  have hsub : img ⊆ E.byzantine := by
    intro p hp
    simp only [img, Finset.mem_image, Finset.mem_range] at hp
    rcases hp with ⟨d, hd, rfl⟩
    exact h d (by omega)
  have hcard_img : img.card = E.toRawTrace.actualFaults + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hle : img.card ≤ E.byzantine.card := Finset.card_le_card hsub
  rw [E.toRawTrace.actualFaults_eq] at hcard_img
  omega

/-- Least epoch offset `d ≤ f` from `e₀` having a correct leader. -/
theorem exists_least_correct_epoch (e₀ : ℕ) :
    ∃ d ≤ E.toRawTrace.actualFaults,
      P.lead ((e₀ + d) * P.k) ∉ E.byzantine ∧
      ∀ d' < d, P.lead ((e₀ + d') * P.k) ∈ E.byzantine := by
  classical
  have hex : ∃ d, P.lead ((e₀ + d) * P.k) ∉ E.byzantine := by
    obtain ⟨d, _, hd⟩ := E.exists_correct_epoch_in_window e₀
    exact ⟨d, hd⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun d' hd' => ?_⟩
  · obtain ⟨d, hd_le, hd_corr⟩ := E.exists_correct_epoch_in_window e₀
    exact le_trans (Nat.find_min' hex hd_corr) hd_le
  · have := Nat.find_min hex hd'
    push Not at this
    exact this

/-- A correct processor attaining the maximum local clock at `GST`. -/
theorem exists_max_clock_at_gst :
    ∃ p, p ∉ E.byzantine ∧
      (∀ q, q ∉ E.byzantine → E.toRawTrace.clock q E.gst ≤ E.toRawTrace.clock p E.gst) ∧
      ∃ v, E.toRawTrace.view p E.gst = some v := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (correctSet P E.byzantine)
    (fun q => E.toRawTrace.clock q E.gst) (correctSet_nonempty E.hbyz)
  rw [mem_correctSet_iff] at hp
  obtain ⟨p₀, hp₀, hinit0⟩ := E.hinit_zero
  have hclk0 : 0 ≤ E.toRawTrace.clock p₀ E.gst := by
    have := E.toRawTrace.initClock_add_le_clock p₀ E.gst
    linarith [E.hgst]
  have hclkp : 0 ≤ E.toRawTrace.clock p E.gst :=
    le_trans hclk0 (hmax p₀ (mem_correctSet_iff.mpr hp₀))
  obtain ⟨v, hv, _⟩ := E.toRawTrace.le_view_of_isInitial_clock_le P.isInitial_zero
    (by simpa [FeverParams.viewClock_zero] using hclkp)
  exact ⟨p, hp, fun q hq => hmax q (mem_correctSet_iff.mpr hq), v, hv⟩

/-- For any correct processor `p` with maximum clock at `GST` and view `v`, let `v₁` be the least
initial view `> v` with a correct leader. Then `E.gst < E.tView v₁`, and `lead(v₁)` produces a QC
for `v₁` at some `tp` with
`E.gst < tp ≤ E.tView (v₁ + k) ≤ E.gst + (f + 2) * k * Γ`. -/
theorem exists_post_gst_honest_qc :
    ∃ v₁ tp, P.IsInitial v₁ ∧ P.lead v₁ ∉ E.byzantine ∧
      E.gst < E.tView v₁ ∧
      E.qcProd v₁ = some tp ∧
      E.gst < tp ∧
      tp ≤ E.tView (v₁ + P.k) ∧
      tp ≤ E.gst + ((E.toRawTrace.actualFaults + 2 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ := by
  obtain ⟨p, hp, hmax, v, hpv⟩ := E.exists_max_clock_at_gst
  set e_next := v / P.k + 1
  obtain ⟨d, hd_le, hd_corr, _⟩ := E.exists_least_correct_epoch e_next
  set v₁ := (e_next + d) * P.k
  have hv₁_init : P.IsInitial v₁ := by
    rw [P.isInitial_iff_dvd]
    exact dvd_mul_left P.k (e_next + d)
  have hgst_lt_tv₁ : E.gst < E.tView v₁ := by
    by_contra hle
    push Not at hle
    obtain ⟨q, hq, hqv₁, _⟩ := E.lemma2_exists_enter hv₁_init
    have hclk_q : P.viewClock v₁ ≤ E.toRawTrace.clock q E.gst :=
      le_trans (E.toRawTrace.view_eq_some_clock_ge hqv₁) (E.toRawTrace.clock_mono q hle)
    have hclk_p : E.toRawTrace.clock q E.gst ≤ E.toRawTrace.clock p E.gst := hmax q hq
    have hclk_lt : E.toRawTrace.clock p E.gst < P.viewClock (P.nextInitView v) :=
      E.toRawTrace.view_eq_some_clock_lt_nextInit hpv
    have hv₁_ge : P.nextInitView v ≤ v₁ := by
      rw [P.nextInitView_eq]
      exact Nat.mul_le_mul_right P.k (Nat.le_add_right e_next d)
    have : P.viewClock (P.nextInitView v) ≤ P.viewClock v₁ := P.viewClock_le_iff.mpr hv₁_ge
    linarith
  have htv₁_le : E.tView v₁ ≤ E.gst + ((d + 1 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ := by
    have hclkp_ge : P.viewClock (P.initView v) ≤ E.toRawTrace.clock p E.gst :=
      le_trans (P.viewClock_le_iff.mpr (P.initView_le v)) (E.toRawTrace.view_eq_some_clock_ge hpv)
    have hdiff_nat : v₁ = P.initView v + (d + 1) * P.k := by
      rw [P.initView_eq]
      dsimp only [v₁, e_next]
      ring
    have hshift_nonneg : 0 ≤ ((d + 1 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg (d + 1)) (Nat.cast_nonneg P.k)) (le_of_lt P.hΓ_pos)
    have hτ0 : 0 ≤ E.gst + ((d + 1 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ := by linarith [E.hgst]
    have hmono := E.toRawTrace.clock_mono_add p
      (show E.gst ≤ E.gst + ((d + 1 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ by linarith)
    have hvc : P.viewClock v₁ =
        P.viewClock (P.initView v) + ((d + 1 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ := by
      rw [hdiff_nat, P.viewClock_add]
      push_cast
      ring
    have hreach := E.toRawTrace.reachTime_le_of_clock_ge hτ0 (by linarith)
    exact le_trans (E.tView_le hp v₁) hreach
  have hk0 : 0 < P.k - 2 := by have := P.hk; omega
  obtain ⟨tp, _, hprod, htp_le, htk, _, hle_kΓ, _⟩ :=
    E.lemma4_honest_leader_qcs hv₁_init hd_corr (le_of_lt hgst_lt_tv₁) hk0
  have hprod' : E.qcProd v₁ = some tp := hprod
  have htp_gt_tv₁ : E.tView v₁ < tp := by
    obtain ⟨⟨S, hSc, hSsign⟩, _⟩ := E.hqc_prod_valid v₁ tp hd_corr hprod'
    obtain ⟨q, hq⟩ := Finset.card_pos.mp
      (by have := card_correct_quorum_ge E.hbyz hSc; omega : 0 < (S \ E.byzantine).card)
    simp only [Finset.mem_sdiff] at hq
    obtain ⟨ts, hts0, hts_lt, hqview⟩ := hSsign q hq.1 hq.2
    have hreach := E.toRawTrace.reachTime_le_of_clock_ge hts0
      (E.toRawTrace.view_eq_some_clock_ge hqview)
    have := E.tView_le hq.2 v₁
    linarith
  have hd_cast : ((d + 2 : ℕ) : ℝ) ≤ ((E.toRawTrace.actualFaults + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show d + 2 ≤ E.toRawTrace.actualFaults + 2 by omega)
  have htp_bound : tp ≤ E.gst + ((E.toRawTrace.actualFaults + 2 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ := by
    have h1 : tp ≤ E.tView v₁ + (P.k : ℝ) * P.Γ := le_trans htp_le hle_kΓ
    have hkΓ : 0 < (P.k : ℝ) * P.Γ := mul_pos (by exact_mod_cast P.hk_pos) P.hΓ_pos
    have h2 : ((d + 1 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ + (P.k : ℝ) * P.Γ =
        ((d + 2 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ := by
      push_cast; ring
    nlinarith
  exact ⟨v₁, tp, hv₁_init, hd_corr, hgst_lt_tv₁, hprod', lt_trans hgst_lt_tv₁ htp_gt_tv₁,
    le_trans htp_le htk, htp_bound⟩

/-- The finite set of views `v < V` where a correct `lead(v)` produces a QC strictly after `GST`
and at or before some witness time `tp_wit`. -/
private noncomputable def postGSTQCViews : Finset ℕ := by
  classical
  let wit := E.exists_post_gst_honest_qc.choose_spec.choose
  let V := (E.nonZeno wit).choose
  exact (Finset.range V).filter fun v =>
    P.lead v ∉ E.byzantine ∧ ∃ tp, E.qcProd v = some tp ∧ E.gst < tp ∧ tp ≤ wit

private theorem postGSTQCViews_nonempty : E.postGSTQCViews.Nonempty := by
  classical
  unfold postGSTQCViews
  set v₁ := E.exists_post_gst_honest_qc.choose
  set tp₁ := E.exists_post_gst_honest_qc.choose_spec.choose
  have hspec := E.exists_post_gst_honest_qc.choose_spec.choose_spec
  have hnz := (E.nonZeno tp₁).choose_spec
  have hv₁_lt : v₁ < (E.nonZeno tp₁).choose := by
    by_contra hge
    exact absurd (hnz.2.2 v₁ (Nat.le_of_not_lt hge) tp₁ hspec.2.2.2.1) (not_lt.mpr (le_refl _))
  refine ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv₁_lt, hspec.2.1, tp₁,
    hspec.2.2.2.1, hspec.2.2.2.2.1, le_refl _⟩⟩

/-- **Definition (`t*`)** (Section 2, "Complexity measures", line 310 of `arXiv:2301.09881`):
the least time `> GST` at which some correct leader `lead(v)` produces a QC for view `v`. -/
noncomputable def tStar : ℝ :=
  E.postGSTQCViews.inf' E.postGSTQCViews_nonempty fun v => (E.qcProd v).getD 0

/-- `E.gst < E.tStar`, and `E.tStar` is attained by some view `v` with correct `lead(v)`. -/
theorem tStar_attained :
    ∃ v, P.lead v ∉ E.byzantine ∧ E.qcProd v = some E.tStar ∧ E.gst < E.tStar := by
  classical
  obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_inf' E.postGSTQCViews_nonempty
    (fun u => (E.qcProd u).getD 0)
  have hmem := hv
  unfold postGSTQCViews at hmem
  rw [Finset.mem_filter] at hmem
  rcases hmem.2.2 with ⟨tp, hprod, hgst_lt, _⟩
  have htp_eq : tp = E.tStar := by
    unfold tStar
    rw [heq, hprod, Option.getD_some]
  subst htp_eq
  exact ⟨v, hmem.2.1, hprod, hgst_lt⟩

/-- `E.gst < E.tStar`. -/
theorem gst_lt_tStar : E.gst < E.tStar :=
  let ⟨_, _, _, h⟩ := E.tStar_attained; h

/-- Minimality of `t*`: whenever a correct leader `lead(v)` produces a QC for `v` at `tp > GST`,
`E.tStar ≤ tp`. -/
theorem tStar_le_of_qcProd {v : ℕ} {tp : ℝ} (hlead : P.lead v ∉ E.byzantine)
    (hprod : E.qcProd v = some tp) (hgt : E.gst < tp) : E.tStar ≤ tp := by
  classical
  set wit := E.exists_post_gst_honest_qc.choose_spec.choose
  have hwit_mem : E.exists_post_gst_honest_qc.choose ∈ E.postGSTQCViews := by
    unfold postGSTQCViews
    have hspec := E.exists_post_gst_honest_qc.choose_spec.choose_spec
    have hnz := (E.nonZeno wit).choose_spec
    have hlt : E.exists_post_gst_honest_qc.choose < (E.nonZeno wit).choose := by
      by_contra hge
      exact absurd (hnz.2.2 _ (Nat.le_of_not_lt hge) wit hspec.2.2.2.1) (not_lt.mpr (le_refl _))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hspec.2.1, wit,
      hspec.2.2.2.1, hspec.2.2.2.2.1, le_refl _⟩
  have htStar_le_wit : E.tStar ≤ wit := by
    unfold tStar
    have hle := Finset.inf'_le (f := fun u => (E.qcProd u).getD 0) hwit_mem
    have hspec := E.exists_post_gst_honest_qc.choose_spec.choose_spec
    rw [hspec.2.2.2.1, Option.getD_some] at hle
    exact hle
  rcases le_or_gt tp wit with hle_wit | hgt_wit
  · have hnz := (E.nonZeno wit).choose_spec
    have hv_lt : v < (E.nonZeno wit).choose := by
      by_contra hge
      exact absurd (hnz.2.2 v (Nat.le_of_not_lt hge) tp hprod) (not_lt.mpr hle_wit)
    have hv_mem : v ∈ E.postGSTQCViews := by
      unfold postGSTQCViews
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, hlead, tp, hprod, hgt, hle_wit⟩
    unfold tStar
    have hle := Finset.inf'_le (f := fun u => (E.qcProd u).getD 0) hv_mem
    rw [hprod, Option.getD_some] at hle
    exact hle
  · linarith

/-! ### Lemma 5 Part 1: Worst-Case Word Complexity `O(fn + n)` -/

/-- Pre-GST VC broadcast lemma: for every initial view `u` with `t(u + k) ≤ GST` and correct
leader `lead(u)`, at least `t + 1` correct processors send `view u` at or before `GST`, so
`lead(u)` broadcasts a VC for `u` by `GST + δ`. -/
theorem pre_gst_vc_sent {u : ℕ} (hu : P.IsInitial u) (hlead : P.lead u ∉ E.byzantine)
    (huk : E.tView (u + P.k) ≤ E.gst) :
    ∃ ts, E.vcSent u = some ts ∧ ts ≤ E.gst + E.δ := by
  obtain ⟨_, _, hcase⟩ := E.lemma3_next_initial_view_time hu
  rcases hcase with hbase | ⟨j, hjk, hj, hjeq⟩
  · -- No early QC: `t(u) + Γ < t(u) + k * Γ = t(u + k) ≤ gst`
    obtain ⟨ts, hvc, hts_le⟩ := E.initial_view_vc_sent_by hu hlead
    have hk3 : (3 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk
    have htuΓ_le : E.tView u + P.Γ ≤ E.gst := by nlinarith [P.hΓ_pos]
    rw [max_eq_left htuΓ_le] at hts_le
    exact ⟨ts, hvc, hts_le⟩
  · -- Early QC for `u + j`: by sequentiality, QC for `u` was seen at `s_0 ≤ s_j ≤ gst`
    have hsj_le : E.toRawTrace.firstQCTime hj ≤ E.gst := by
      have hdiff0 : 0 ≤ ((P.k - 1 - j : ℕ) : ℝ) * P.Γ :=
        mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.hΓ_pos)
      linarith
    have hqc0_le : ∃ p, p ∉ E.byzantine ∧ ∃ r, E.qcRecv p u = some r ∧ r ≤ E.gst := by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · obtain ⟨p, hp, hqcp⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime hj
        exact ⟨p, hp, E.toRawTrace.firstQCTime hj, hqcp, hsj_le⟩
      · obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hu hjpos hjk hj
        obtain ⟨p, hp, hqcp⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime h0
        exact ⟨p, hp, E.toRawTrace.firstQCTime h0, hqcp, le_trans (le_of_lt hs0_lt) hsj_le⟩
    rcases hqc0_le with ⟨p, hp, r, hqcp, hr_le⟩
    obtain ⟨S, hSc, hSsign⟩ := E.hqc_unforgeable p u r hp hqcp
    refine E.hvc_form u (S \ E.byzantine) (E.gst + E.δ) hu hlead
      (card_correct_quorum_ge E.hbyz hSc) fun q hq => ?_
    simp only [Finset.mem_sdiff] at hq
    obtain ⟨ts, hts0, hts_lt, hqview⟩ := hSsign q hq.1 hq.2
    obtain ⟨hmsg, hrq_le⟩ := E.viewMsgSent_of_view_eq_some hu hq.2 hts0 hqview
    obtain ⟨trv, hrecv, _, htrv_le⟩ := E.hviewMsg_delivery q u _ hq.2 hlead hmsg
    have hmax : max E.gst (E.toRawTrace.reachTime q u) = E.gst :=
      max_eq_left (by linarith)
    rw [hmax] at htrv_le
    exact ⟨trv, hrecv, htrv_le⟩

/-- Counting lemma for round-robin epochs: if `e₀ < e₁` are epoch indices such that every epoch
strictly between `e₀` and `e₁` (except at most one epoch `e_mid`) has a Byzantine leader, then
`e₁ - e₀ ≤ f + 2`. -/
private theorem epoch_gap_le_f_add_two {e₀ e_mid e₁ : ℕ}
    (hbyz : ∀ e, e₀ < e → e < e₁ → e ≠ e_mid → P.lead (e * P.k) ∈ E.byzantine) :
    e₁ - e₀ ≤ E.toRawTrace.actualFaults + 2 := by
  by_contra hgt
  push Not at hgt
  have hf_lt : E.toRawTrace.actualFaults + 1 < P.n ∨ P.n = 1 := by
    rw [E.toRawTrace.actualFaults_eq]
    have h1 := E.hbyz
    have h2 := P.three_mul_t_lt
    omega
  rcases hf_lt with hlt_n | hn1
  · let S := (Finset.Icc (e₀ + 1) (e₀ + E.toRawTrace.actualFaults + 2)).erase e_mid
    have hS_card : E.toRawTrace.actualFaults + 1 ≤ S.card := by
      have hIcc : (Finset.Icc (e₀ + 1) (e₀ + E.toRawTrace.actualFaults + 2)).card =
          E.toRawTrace.actualFaults + 2 := by
        rw [Nat.card_Icc]; omega
      have herase := Finset.pred_card_le_card_erase (s := Finset.Icc (e₀ + 1)
        (e₀ + E.toRawTrace.actualFaults + 2)) (a := e_mid)
      dsimp only [S]
      omega
    have hinj : Set.InjOn (fun e => P.lead (e * P.k)) (S : Set ℕ) := by
      intro a ha b hb heq
      simp only [S, Finset.coe_erase, Finset.coe_Icc, Set.mem_sdiff, Set.mem_Icc,
        Set.mem_singleton_iff] at ha hb
      have hval : a % P.n = b % P.n := by
        have := congrArg Fin.val heq
        simpa [FeverParams.lead_val, Nat.mul_div_cancel _ P.hk_pos] using this
      exact eq_of_mod_eq_of_sub_lt P.hn hval (by omega) (by omega)
    have hsub : S.image (fun e => P.lead (e * P.k)) ⊆ E.byzantine := by
      intro p hp
      simp only [Finset.mem_image] at hp
      rcases hp with ⟨e, he, rfl⟩
      simp only [S, Finset.mem_erase, Finset.mem_Icc] at he
      exact hbyz e (by omega) (by omega) he.1
    have hcard_le : S.card ≤ E.byzantine.card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    rw [E.toRawTrace.actualFaults_eq] at hS_card
    omega
  · have hf0 : E.byzantine.card = 0 := by
      have h1 := E.hbyz
      have h2 := P.three_mul_t_lt
      omega
    have hB_empty : E.byzantine = ∅ := Finset.card_eq_zero.mp hf0
    by_cases h1 : e₀ + 1 = e_mid
    · have hmem := hbyz (e₀ + 2) (by omega) (by omega) (by omega)
      rw [hB_empty] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    · have hmem := hbyz (e₀ + 1) (by omega) (by omega) h1
      rw [hB_empty] at hmem
      exact absurd hmem (Finset.notMem_empty _)

/-- Core word-complexity counting lemma: given a cutoff time `t_start ≥ 0` after which every `view`
message sent by a correct processor in `(t_start, t*]` has view `≥ v₀`, an upper initial view `v₁`
with `t* ≤ t(v₁ + k)` and `v₁ / k - v₀ / k ≤ f + 2`, and a threshold `v_cut` such that every
initial view `u < v_cut` with correct leader already broadcast its VC by `t_start` while every
initial view in `(v_cut, v₁)` has a Byzantine leader, the total Fever protocol words in
`(t_start, t*]` across all views `< V` is at most `(f + 6) * n`. -/
private theorem feverWordCount_le_of_window {t_start : ℝ} {v₀ v_cut v₁ V : ℕ}
    (hv₁_init : P.IsInitial v₁) (hstart_ge : 0 ≤ t_start)
    (hv₀_msg : ∀ q u ts, q ∉ E.byzantine → E.viewMsgSent q u = some ts →
      t_start < ts → ts ≤ E.tStar → v₀ ≤ u)
    (hvc_cut : ∀ u, P.IsInitial u → u < v_cut → P.lead u ∉ E.byzantine →
      ∃ ts, E.vcSent u = some ts ∧ ts ≤ t_start)
    (hbyz_mid : ∀ u, P.IsInitial u → v_cut < u → u < v₁ → P.lead u ∈ E.byzantine)
    (hgap : v₁ / P.k - v₀ / P.k ≤ E.toRawTrace.actualFaults + 2)
    (htStar_le : E.tStar ≤ E.tView (v₁ + P.k)) :
    E.toRawTrace.feverWordCount t_start E.tStar V ≤ (E.toRawTrace.actualFaults + 6) * P.n := by
  classical
  rw [E.toRawTrace.feverWordCount_eq]
  -- Part A: Bound `viewMsgWordCount` by `(f + 4) * n`
  let initEpochs := (Finset.Icc (v₀ / P.k) (v₁ / P.k + 1)).image (· * P.k)
  have hview_sub : ((correctSet P E.byzantine ×ˢ Finset.range V).filter fun pq =>
      ∃ ts, E.viewMsgSent pq.1 pq.2 = some ts ∧ t_start < ts ∧ ts ≤ E.tStar) ⊆
      correctSet P E.byzantine ×ˢ initEpochs := by
    intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_product, mem_correctSet_iff] at hpq ⊢
    rcases hpq with ⟨⟨hq, _⟩, ts, hsent, hts_gt, hts_le⟩
    refine ⟨hq, ?_⟩
    obtain ⟨hu_init, _, hqview⟩ := (E.hviewMsg_rule pq.1 pq.2 ts hq).mp hsent
    have hts0 : 0 ≤ ts := le_trans hstart_ge (le_of_lt hts_gt)
    have hv₀_le : v₀ ≤ pq.2 := hv₀_msg pq.1 pq.2 ts hq hsent hts_gt hts_le
    have hu_le : pq.2 ≤ v₁ + P.k := by
      have hle_tk : ts ≤ E.tView (v₁ + P.k) := le_trans hts_le htStar_le
      rcases lt_or_eq_of_le hle_tk with hlt | heq
      · exact le_of_lt ((E.view_lt_of_lt_tView hq hts0 hlt).2 pq.2 hqview)
      · rw [heq] at hqview
        exact E.lemma2_no_higher_view hq hqview
    simp only [initEpochs, Finset.mem_image, Finset.mem_Icc]
    refine ⟨pq.2 / P.k, ⟨Nat.div_le_div_right hv₀_le, ?_⟩, ?_⟩
    · have : (v₁ + P.k) / P.k = v₁ / P.k + 1 := by rw [Nat.add_div_right _ P.hk_pos]
      rw [← this]
      exact Nat.div_le_div_right hu_le
    · rw [← P.initView_eq]
      exact P.initView_eq_self hu_init
  have hview_card : ((correctSet P E.byzantine ×ˢ Finset.range V).filter fun pq =>
      ∃ ts, E.viewMsgSent pq.1 pq.2 = some ts ∧ t_start < ts ∧ ts ≤ E.tStar).card ≤
      (E.toRawTrace.actualFaults + 4) * P.n := by
    have h1 := Finset.card_le_card hview_sub
    rw [Finset.card_product] at h1
    have hcorr_le : (correctSet P E.byzantine).card ≤ P.n := by
      calc (correctSet P E.byzantine).card ≤ (Finset.univ : Finset (Fin P.n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = P.n := by rw [Finset.card_univ, Fintype.card_fin]
    have hinit_le : initEpochs.card ≤ E.toRawTrace.actualFaults + 4 := by
      have h2 : initEpochs.card ≤ (Finset.Icc (v₀ / P.k) (v₁ / P.k + 1)).card :=
        Finset.card_image_le
      rw [Nat.card_Icc] at h2
      omega
    calc _ ≤ (correctSet P E.byzantine).card * initEpochs.card := h1
      _ ≤ P.n * (E.toRawTrace.actualFaults + 4) := Nat.mul_le_mul hcorr_le hinit_le
      _ = (E.toRawTrace.actualFaults + 4) * P.n := Nat.mul_comm _ _
  -- Part B: Bound `vcBroadcastWordCount` by `2 * n` (only `v_cut` and `v₁` can fire!)
  have hvc_sub : ((Finset.range V).filter fun u =>
      P.lead u ∉ E.byzantine ∧ ∃ ts, E.vcSent u = some ts ∧ t_start < ts ∧ ts ≤ E.tStar) ⊆
      ({v_cut, v₁} : Finset ℕ) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    rcases hu with ⟨_, hlead_u, ts, hvc_u, hts_gt, hts_le⟩
    have hu_init : P.IsInitial u := (E.hvcSent_valid u ts hvc_u).2
    have hu_ge_cut : v_cut ≤ u := by
      by_contra hlt
      push Not at hlt
      obtain ⟨ts', hvc', hts'_le⟩ := hvc_cut u hu_init hlt hlead_u
      rw [hvc_u] at hvc'
      injection hvc' with heq
      linarith
    have hu_le_v₁ : u ≤ v₁ := by
      by_contra hgt
      push Not at hgt
      have hu_ge_k : v₁ + P.k ≤ u := by
        have := P.nextInitView_le_of_isInitial hu_init hgt
        rwa [P.nextInitView_eq_add_k hv₁_init] at this
      obtain ⟨⟨S, hSc, hSrecv⟩, _⟩ := E.hvc_broadcast u ts hlead_u hvc_u
      obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hSc
      obtain ⟨trv, hrecv, htrv_le⟩ := hSrecv q hqS
      obtain ⟨ts_q, hsent_q, htsq_lt⟩ := E.hviewMsg_auth q u trv hqcorr hlead_u hrecv
      obtain ⟨_, _, hqview⟩ := (E.hviewMsg_rule q u ts_q hqcorr).mp hsent_q
      have htsq0 : 0 ≤ ts_q := (E.hviewMsgSent_valid q u ts_q hsent_q).1
      have htsq_lt_tk : ts_q < E.tView (v₁ + P.k) :=
        lt_of_lt_of_le (lt_of_lt_of_le htsq_lt htrv_le) (le_trans hts_le htStar_le)
      have := (E.view_lt_of_lt_tView hqcorr htsq0 htsq_lt_tk).2 u hqview
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_lt_of_le hu_ge_cut with rfl | hgt_cut
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hu_le_v₁ with rfl | hlt_v₁
      · exact Or.inr rfl
      · exact absurd (hbyz_mid u hu_init hgt_cut hlt_v₁) hlead_u
  have hvc_card : P.n * ((Finset.range V).filter fun u =>
      P.lead u ∉ E.byzantine ∧ ∃ ts, E.vcSent u = some ts ∧ t_start < ts ∧ ts ≤ E.tStar).card ≤
      2 * P.n := by
    have h3 : _ ≤ 2 := le_trans (Finset.card_le_card hvc_sub) Finset.card_le_two
    calc P.n * _ ≤ P.n * 2 := Nat.mul_le_mul_left P.n h3
      _ = 2 * P.n := Nat.mul_comm _ _
  have hsum : (E.toRawTrace.actualFaults + 4) * P.n + 2 * P.n =
      (E.toRawTrace.actualFaults + 6) * P.n := by ring
  omega

/-- Parameterized Lemma 5 word-complexity proof: if every pre-GST initial view `u` with
`t(u + k) ≤ GST` and correct leader broadcasts its VC at some `ts` satisfying
`ts ≤ t_start` and `max GST ts + δ ≤ t_start`, then
`feverWordCount t_start t* V ≤ (f + 6) * n`. -/
private theorem lemma5_word_complexity_from {t_start : ℝ} (hstart_ge : 0 ≤ t_start)
    (hpre_vc : ∀ u, P.IsInitial u → E.tView (u + P.k) ≤ E.gst → P.lead u ∉ E.byzantine →
      ∃ ts, E.vcSent u = some ts ∧ ts ≤ t_start ∧ max E.gst ts + E.δ ≤ t_start)
    (V : ℕ) :
    E.toRawTrace.feverWordCount t_start E.tStar V ≤ (E.toRawTrace.actualFaults + 6) * P.n := by
  classical
  obtain ⟨p, hp, hmax, v, hpv⟩ := E.exists_max_clock_at_gst
  set e_cur := v / P.k
  set v_cut := e_cur * P.k
  have hv_cut_eq : v_cut = P.initView v := (P.initView_eq v).symm
  have hv_cut_init : P.IsInitial v_cut := by rw [hv_cut_eq]; exact P.isInitial_initView v
  obtain ⟨d, _, hd_corr, hd_min⟩ := E.exists_least_correct_epoch (e_cur + 1)
  set v₁ := (e_cur + 1 + d) * P.k
  have hv₁_init : P.IsInitial v₁ := by
    rw [P.isInitial_iff_dvd]; exact dvd_mul_left P.k _
  have hgst_lt_tv₁ : E.gst < E.tView v₁ := by
    by_contra hle
    push Not at hle
    obtain ⟨q, hq, hqv₁, _⟩ := E.lemma2_exists_enter hv₁_init
    have hclk_q := le_trans (E.toRawTrace.view_eq_some_clock_ge hqv₁)
      (E.toRawTrace.clock_mono q hle)
    have hclk_p := hmax q hq
    have hclk_lt := E.toRawTrace.view_eq_some_clock_lt_nextInit hpv
    have hv₁_ge : P.nextInitView v ≤ v₁ := by
      rw [P.nextInitView_eq]
      exact Nat.mul_le_mul_right P.k (Nat.le_add_right (e_cur + 1) d)
    have := P.viewClock_le_iff.mpr hv₁_ge
    linarith
  have htStar_le : E.tStar ≤ E.tView (v₁ + P.k) := by
    have hk0 : 0 < P.k - 2 := by have := P.hk; omega
    obtain ⟨tp, _, hprod, htp_le, htk, _, _, _⟩ :=
      E.lemma4_honest_leader_qcs hv₁_init hd_corr (le_of_lt hgst_lt_tv₁) hk0
    have hprod' : E.qcProd v₁ = some tp := hprod
    have htp_gt : E.gst < tp := by
      obtain ⟨⟨S, hSc, hSsign⟩, _⟩ := E.hqc_prod_valid v₁ tp hd_corr hprod'
      obtain ⟨q, hq⟩ := Finset.card_pos.mp
        (by have := card_correct_quorum_ge E.hbyz hSc; omega : 0 < (S \ E.byzantine).card)
      simp only [Finset.mem_sdiff] at hq
      obtain ⟨ts, hts0, hts_lt, hqview⟩ := hSsign q hq.1 hq.2
      have := E.tView_le hq.2 v₁
      have := E.toRawTrace.reachTime_le_of_clock_ge hts0 (E.toRawTrace.view_eq_some_clock_ge hqview)
      linarith
    exact le_trans (E.tStar_le_of_qcProd hd_corr hprod' htp_gt) (le_trans htp_le htk)
  have hvc_cut_full : ∀ u, P.IsInitial u → u < v_cut → P.lead u ∉ E.byzantine →
      ∃ ts, E.vcSent u = some ts ∧ ts ≤ t_start ∧ max E.gst ts + E.δ ≤ t_start := by
    intro u hu hult hlead_u
    have huk_le_cut : u + P.k ≤ v_cut := by
      have := P.nextInitView_le_of_isInitial hv_cut_init hult
      rwa [P.nextInitView_eq_add_k hu] at this
    have htuk_le_gst : E.tView (u + P.k) ≤ E.gst := by
      have huk_le_v : u + P.k ≤ v :=
        le_trans huk_le_cut (by rw [hv_cut_eq]; exact P.initView_le v)
      have hclkp : P.viewClock (u + P.k) ≤ E.toRawTrace.clock p E.gst :=
        le_trans (P.viewClock_le_iff.mpr huk_le_v) (E.toRawTrace.view_eq_some_clock_ge hpv)
      exact le_trans (E.tView_le hp (u + P.k))
        (E.toRawTrace.reachTime_le_of_clock_ge E.hgst hclkp)
    exact hpre_vc u hu htuk_le_gst hlead_u
  have hvc_cut : ∀ u, P.IsInitial u → u < v_cut → P.lead u ∉ E.byzantine →
      ∃ ts, E.vcSent u = some ts ∧ ts ≤ t_start := by
    intro u hu hult hlead_u
    obtain ⟨ts, hvc, h1, _⟩ := hvc_cut_full u hu hult hlead_u
    exact ⟨ts, hvc, h1⟩
  have hbyz_mid : ∀ u, P.IsInitial u → v_cut < u → u < v₁ → P.lead u ∈ E.byzantine := by
    intro u hu hgt hlt
    have hu_eq : u = (u / P.k) * P.k := by rw [← P.initView_eq]; exact (P.initView_eq_self hu).symm
    have hdiv_gt : e_cur < u / P.k := by
      by_contra hle; push Not at hle
      have : (u / P.k) * P.k ≤ e_cur * P.k := Nat.mul_le_mul_right P.k hle
      omega
    have hdiv_lt : u / P.k < e_cur + 1 + d := by
      by_contra hge; push Not at hge
      have : (e_cur + 1 + d) * P.k ≤ (u / P.k) * P.k := Nat.mul_le_mul_right P.k hge
      omega
    have hspec := hd_min (u / P.k - (e_cur + 1)) (by omega)
    have hidx : (e_cur + 1 + (u / P.k - (e_cur + 1))) * P.k = u := by
      rw [show e_cur + 1 + (u / P.k - (e_cur + 1)) = u / P.k by omega]
      exact hu_eq.symm
    rwa [hidx] at hspec
  let prevCorr := (Finset.range e_cur).filter fun e => P.lead (e * P.k) ∉ E.byzantine
  by_cases hne : prevCorr.Nonempty
  · set e₀ := prevCorr.max' hne
    have he₀_mem : e₀ ∈ prevCorr := Finset.max'_mem prevCorr hne
    simp only [prevCorr, Finset.mem_filter, Finset.mem_range] at he₀_mem
    set v₀ := e₀ * P.k
    have hv₀_init : P.IsInitial v₀ := by
      rw [P.isInitial_iff_dvd]; exact dvd_mul_left P.k e₀
    have hv₀_lt : v₀ < v_cut := Nat.mul_lt_mul_of_pos_right he₀_mem.1 P.hk_pos
    obtain ⟨ts₀, hvc₀, _, hts₀_deliv⟩ := hvc_cut_full v₀ hv₀_init hv₀_lt he₀_mem.2
    refine E.feverWordCount_le_of_window (v₀ := v₀) hv₁_init hstart_ge ?_ hvc_cut hbyz_mid ?_
      htStar_le
    · intro q u ts hq hsent hts_gt _
      obtain ⟨_, _, hqview⟩ := (E.hviewMsg_rule q u ts hq).mp hsent
      obtain ⟨_, hrcvs⟩ := E.hvc_broadcast v₀ ts₀ he₀_mem.2 hvc₀
      obtain ⟨r, hvcr, hr_le⟩ := hrcvs q hq
      have hclk := E.toRawTrace.vc_le_clock hvcr (le_trans hr_le hts₀_deliv)
      obtain ⟨w₀, hw₀, hv₀w₀⟩ := E.toRawTrace.le_view_of_isInitial_clock_le hv₀_init (by linarith)
      have := E.view_monotonicity (le_of_lt hts_gt) hw₀ hqview
      omega
    · have hv₁_div : v₁ / P.k = e_cur + 1 + d := Nat.mul_div_cancel _ P.hk_pos
      have hv₀_div : v₀ / P.k = e₀ := Nat.mul_div_cancel _ P.hk_pos
      rw [hv₁_div, hv₀_div]
      refine E.epoch_gap_le_f_add_two (e_mid := e_cur) fun e he_gt he_lt he_ne => ?_
      rcases lt_or_gt_of_ne he_ne with hlt_cur | hgt_cur
      · by_contra hcorr
        have hmem : e ∈ prevCorr :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_cur, hcorr⟩
        have hle_max := Finset.le_max' prevCorr e hmem
        omega
      · have hspec := hd_min (e - (e_cur + 1)) (by omega)
        have hidx : e_cur + 1 + (e - (e_cur + 1)) = e := by omega
        rwa [hidx] at hspec
  · -- No epoch `< e_cur` has a correct leader: use `v₀ = 0` directly!
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have he_all_byz : ∀ e < e_cur + 1 + d, e ≠ e_cur → P.lead (e * P.k) ∈ E.byzantine := by
      intro e he_lt he_ne
      rcases lt_or_gt_of_ne he_ne with hlt_cur | hgt_cur
      · by_contra hcorr
        have hmem : e ∈ prevCorr :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_cur, hcorr⟩
        rw [hne] at hmem
        exact absurd hmem (Finset.notMem_empty e)
      · have hspec := hd_min (e - (e_cur + 1)) (by omega)
        have hidx : e_cur + 1 + (e - (e_cur + 1)) = e := by omega
        rwa [hidx] at hspec
    have hv₁_div_le : v₁ / P.k - 0 / P.k ≤ E.toRawTrace.actualFaults + 2 := by
      have hv₁_div : v₁ / P.k = e_cur + 1 + d := Nat.mul_div_cancel _ P.hk_pos
      rw [hv₁_div, Nat.zero_div, Nat.sub_zero]
      exact E.epoch_gap_le_f_add_two (e₀ := 0) (e_mid := e_cur) (e₁ := e_cur + 1 + d)
        (fun e _ he_lt he_ne => he_all_byz e he_lt he_ne)
    exact E.feverWordCount_le_of_window (v₀ := 0) hv₁_init hstart_ge
      (fun _ _ _ _ _ _ _ => Nat.zero_le _) hvc_cut hbyz_mid hv₁_div_le htStar_le

/-- **Lemma 5 (Part 1: Word Complexity)** (`\label{lem5}`, Section 4 line 490 of
`arXiv:2301.09881`): in `(GST + 2 * δ, t*]` (and hence in `(GST + 2 * Δ, t*]`), correct processors
send at most `(f + 6) * n = O(fn + n)` Fever protocol words across all views `< V`.

See `counterexample_word_complexity_gst_plus_delta` for why starting at `GST + 2 * δ`
(or `GST + 2 * Δ`) rather than `GST + Δ` is sharp when pre-GST `view` messages are delayed until
`GST + Δ`. -/
theorem lemma5_word_complexity (V : ℕ) :
    E.toRawTrace.feverWordCount (E.gst + 2 * E.δ) E.tStar V ≤
      (E.toRawTrace.actualFaults + 6) * P.n ∧
    E.toRawTrace.feverWordCount (E.gst + 2 * P.Δ) E.tStar V ≤
      (E.toRawTrace.actualFaults + 6) * P.n := by
  have hbound_2δ :
      E.toRawTrace.feverWordCount (E.gst + 2 * E.δ) E.tStar V ≤
        (E.toRawTrace.actualFaults + 6) * P.n := by
    refine E.lemma5_word_complexity_from (by linarith [E.hgst, E.hδ_pos]) (fun u hu huk hlu => ?_) V
    obtain ⟨ts, hvc, hts_le⟩ := E.pre_gst_vc_sent hu hlu huk
    have hmax : max E.gst ts ≤ E.gst + E.δ := max_le (by linarith [E.hδ_pos]) hts_le
    exact ⟨ts, hvc, by linarith [E.hδ_pos], by linarith⟩
  exact ⟨hbound_2δ,
    le_trans (E.toRawTrace.feverWordCount_mono_left (by linarith [E.hδ_le]) V) hbound_2δ⟩

/-- Companion to Lemma 5 (Part 1): under the condition implicitly assumed in line 490 of
`arXiv:2301.09881` that every pre-GST initial view `u` (`t(u + k) ≤ GST`) with correct leader
already broadcasts its VC by `GST`, the same `(f + 6) * n` bound holds from `GST + δ` (and hence
from `GST + Δ`). -/
theorem lemma5_word_complexity_of_pre_gst_vc
    (hpre : ∀ u, P.IsInitial u → E.tView (u + P.k) ≤ E.gst → P.lead u ∉ E.byzantine →
      ∃ ts, E.vcSent u = some ts ∧ ts ≤ E.gst) (V : ℕ) :
    E.toRawTrace.feverWordCount (E.gst + E.δ) E.tStar V ≤
      (E.toRawTrace.actualFaults + 6) * P.n ∧
    E.toRawTrace.feverWordCount (E.gst + P.Δ) E.tStar V ≤
      (E.toRawTrace.actualFaults + 6) * P.n := by
  have hbound_δ :
      E.toRawTrace.feverWordCount (E.gst + E.δ) E.tStar V ≤
        (E.toRawTrace.actualFaults + 6) * P.n := by
    refine E.lemma5_word_complexity_from (by linarith [E.hgst, E.hδ_pos]) (fun u hu huk hlu => ?_) V
    obtain ⟨ts, hvc, hts_le⟩ := hpre u hu huk hlu
    have hmax : max E.gst ts = E.gst := max_eq_left hts_le
    exact ⟨ts, hvc, by linarith [E.hδ_pos], by linarith⟩
  exact ⟨hbound_δ,
    le_trans (E.toRawTrace.feverWordCount_mono_left (by linarith [E.hδ_le]) V) hbound_δ⟩

/-! ### Lemma 5 Part 2: Worst-Case Latency `O(Δ * f + δ)` -/

/-- **Lemma 5 (Latency, `f > 0` case)** (`\label{lem5}`, Section 4 line 492): whenever `f > 0`,
`t* - GST ≤ (f + 2) * k * Γ ≤ 3 * k * x * Δ * f`. -/
theorem lemma5_latency_pos_faults (hf : 0 < E.toRawTrace.actualFaults) :
    E.tStar - E.gst ≤ ((E.toRawTrace.actualFaults + 2 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ ∧
    E.tStar - E.gst ≤ 3 * (P.k : ℝ) * P.x * P.Δ * (E.toRawTrace.actualFaults : ℝ) := by
  obtain ⟨v₁, tp, _, hlead, _, hprod, hgst_lt, _, htp_le⟩ := E.exists_post_gst_honest_qc
  have htStar_le : E.tStar ≤ tp := E.tStar_le_of_qcProd hlead hprod hgst_lt
  have h1 : E.tStar - E.gst ≤ ((E.toRawTrace.actualFaults + 2 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ := by
    linarith
  refine ⟨h1, ?_⟩
  have hf1 : (1 : ℝ) ≤ (E.toRawTrace.actualFaults : ℝ) := by exact_mod_cast hf
  have h3f : ((E.toRawTrace.actualFaults + 2 : ℕ) : ℝ) ≤ 3 * (E.toRawTrace.actualFaults : ℝ) := by
    push_cast; linarith
  have hkΓ : 0 < (P.k : ℝ) * P.Γ := mul_pos (by exact_mod_cast P.hk_pos) P.hΓ_pos
  rw [P.Γ_eq] at h1 hkΓ
  nlinarith

/-- Helper 1 for `f = 0` latency: if `f = 0`, `u` is a fresh initial view (`GST < t(u)`), and at
least `t + 1` processors reach clock `c_u` by time `τ ≥ GST`, then `t* ≤ τ + (x + 2) * δ`. -/
private theorem tStar_le_of_fresh_init_quorum (hf0 : E.byzantine = ∅) {u : ℕ}
    (hu : P.IsInitial u) (hfresh : E.gst < E.tView u) {τ : ℝ} (hτ_gst : E.gst ≤ τ)
    {S : Finset (Fin P.n)} (hScard : P.t + 1 ≤ S.card)
    (hSreach : ∀ q ∈ S, E.toRawTrace.reachTime q u ≤ τ) :
    E.tStar ≤ τ + (P.x + 2) * E.δ := by
  have hlead_u : P.lead u ∉ E.byzantine := by simp [hf0]
  -- If any QC for `u` is seen by `τ + (x + 2) * δ`, then `qcProd u = some tp` with `gst < tp`
  by_cases hqc_early : ∃ h0 : E.toRawTrace.HasCorrectQC u,
      E.toRawTrace.firstQCTime h0 ≤ τ + (P.x + 2) * E.δ
  · obtain ⟨h0, hs0_le⟩ := hqc_early
    obtain ⟨p, hp, hqcp⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime h0
    obtain ⟨tp, hprod, htp_le⟩ := E.hqc_honest_origin p u _ hp hlead_u hqcp
    obtain ⟨⟨S', hS'c, hS'sign⟩, _⟩ := E.hqc_prod_valid u tp hlead_u hprod
    obtain ⟨q, hq⟩ := Finset.card_pos.mp
      (by have := card_correct_quorum_ge E.hbyz hS'c; omega : 0 < (S' \ E.byzantine).card)
    simp only [Finset.mem_sdiff] at hq
    obtain ⟨ts, hts0, hts_lt, hqview⟩ := hS'sign q hq.1 hq.2
    have htv_lt_tp : E.tView u < tp := by
      have := E.tView_le hq.2 u
      have := E.toRawTrace.reachTime_le_of_clock_ge hts0 (E.toRawTrace.view_eq_some_clock_ge hqview)
      linarith
    exact le_trans (E.tStar_le_of_qcProd hlead_u hprod (lt_trans hfresh htv_lt_tp))
      (le_trans htp_le hs0_le)
  · push Not at hqc_early
    by_cases htk_early : E.tView u + (P.k : ℝ) * P.Γ ≤ τ + (P.x + 2) * E.δ
    · have hk0 : 0 < P.k - 2 := by have := P.hk; omega
      obtain ⟨tp, h0, hprod, htp_le, _, _, hle_kΓ, _⟩ :=
        E.lemma4_honest_leader_qcs hu hlead_u (le_of_lt hfresh) hk0
      have h0' : E.toRawTrace.HasCorrectQC u := h0
      have : E.toRawTrace.firstQCTime h0' ≤ τ + (P.x + 2) * E.δ := le_trans hle_kΓ htk_early
      exact absurd this (not_le.mpr (hqc_early h0'))
    · push Not at htk_early
      have htk_gt : τ + (P.x + 2) * E.δ < E.tView (u + P.k) := by
        obtain ⟨_, _, hcase⟩ := E.lemma3_next_initial_view_time hu
        rcases hcase with hbase | ⟨j, hjk, hj, hjeq⟩
        · linarith
        · have hdiff0 : 0 ≤ ((P.k - 1 - j : ℕ) : ℝ) * P.Γ :=
            mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.hΓ_pos)
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · have : τ + (P.x + 2) * E.δ < E.toRawTrace.firstQCTime hj := hqc_early hj
            linarith
          · obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hu hjpos hjk hj
            have : τ + (P.x + 2) * E.δ < E.toRawTrace.firstQCTime h0 := hqc_early h0
            linarith
      have hno_qc_epoch : ∀ q, ∀ j < P.k, ∀ r, E.qcRecv q (u + j) = some r →
          τ + (P.x + 2) * E.δ < r := by
        intro q j hjk r hqcr
        have hqcorr : q ∉ E.byzantine := by simp [hf0]
        have hj : E.toRawTrace.HasCorrectQC (u + j) :=
          E.toRawTrace.hasCorrectQC_of_qcRecv hqcorr hqcr
        have hsj_le : E.toRawTrace.firstQCTime hj ≤ r := E.toRawTrace.firstQCTime_le hj hqcorr hqcr
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · exact lt_of_lt_of_le (hqc_early hj) hsj_le
        · obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hu hjpos hjk hj
          exact lt_trans (hqc_early h0) (lt_of_lt_of_le hs0_lt hsj_le)
      have hS_msgs : ∀ q ∈ S, ∃ trv, E.viewMsgRecv q u = some trv ∧ trv ≤ τ + E.δ := by
        intro q hqS
        have hqcorr : q ∉ E.byzantine := by simp [hf0]
        have hreach_le : E.toRawTrace.reachTime q u ≤ τ := hSreach q hqS
        have hclk := E.toRawTrace.viewClock_le_clock_reachTime q u
        obtain ⟨w, hw, huw⟩ := E.toRawTrace.le_view_of_isInitial_clock_le hu hclk
        have hw_eq : w = u := by
          have hr_lt_tk : E.toRawTrace.reachTime q u < E.tView (u + P.k) := by
            have hxδ : 0 < (P.x + 2) * E.δ := mul_pos (by linarith [P.hx]) E.hδ_pos
            linarith
          have hw_lt_k : w < u + P.k :=
            (E.view_lt_of_lt_tView hqcorr (E.toRawTrace.reachTime_nonneg q u) hr_lt_tk).2 w hw
          by_contra hne
          have hnotInit : ¬ P.IsInitial w := by
            have hweq : w = u + (w - u) := by omega
            rw [hweq]; exact P.not_isInitial_add hu (by omega) (by omega)
          rcases E.toRawTrace.view_eq_some_cases hw with ⟨hi, _⟩ | ⟨u', r, heq, hqcu', hr⟩
          · exact absurd hi hnotInit
          · have hjlt : u' - u < P.k := by omega
            have hu'eq : u' = u + (u' - u) := by omega
            rw [hu'eq] at hqcu'
            have hlt_r := hno_qc_epoch q (u' - u) hjlt r hqcu'
            have hxδ : 0 < (P.x + 2) * E.δ := mul_pos (by linarith [P.hx]) E.hδ_pos
            linarith
        rw [hw_eq] at hw
        have hsent := (E.hviewMsg_rule q u (E.toRawTrace.reachTime q u) hqcorr).mpr ⟨hu, rfl, hw⟩
        obtain ⟨trv, hrecv, _, htrv_le⟩ := E.hviewMsg_delivery q u _ hqcorr hlead_u hsent
        have hmax : max E.gst (E.toRawTrace.reachTime q u) ≤ τ := max_le hτ_gst hreach_le
        exact ⟨trv, hrecv, by linarith⟩
      -- `lead(u)` sends VC by `τ + δ`, so all processors stay in view `u` on `[τ + 2δ, τ + (x+2)δ)`
      obtain ⟨ts_vc, hvcSent, hts_vc_le⟩ := E.hvc_form u S (τ + E.δ) hu hlead_u hScard hS_msgs
      obtain ⟨_, hrcvs⟩ := E.hvc_broadcast u ts_vc hlead_u hvcSent
      have hτ2_gst : E.gst ≤ τ + 2 * E.δ := by linarith [E.hδ_pos]
      have hcompl := E.hview_completion u (τ + 2 * E.δ) (correctSet P E.byzantine) hlead_u hτ2_gst
        (card_correctSet_ge E.hbyz) (fun q hq => mem_correctSet_iff.mp hq)
        (fun q hq τ' h1 h2 _ => by
          rw [mem_correctSet_iff] at hq
          obtain ⟨r, hvcr, hr_le⟩ := hrcvs q hq
          have hr_le_τ' : r ≤ τ' := by
            have : max E.gst ts_vc ≤ τ + E.δ := max_le (by linarith [E.hδ_pos]) hts_vc_le
            linarith
          have hclk := E.toRawTrace.vc_le_clock hvcr hr_le_τ'
          obtain ⟨w, hw, huw⟩ := E.toRawTrace.le_view_of_isInitial_clock_le hu (by linarith)
          have hτ'0 : 0 ≤ τ' := le_trans E.hgst (le_trans hτ2_gst h1)
          have hτ'_lt_bound : τ' < τ + (P.x + 2) * E.δ := by linarith
          have hw_lt_k : w < u + P.k :=
            (E.view_lt_of_lt_tView hq hτ'0 (lt_trans hτ'_lt_bound htk_gt)).2 w hw
          have hw_eq : w = u := by
            by_contra hne
            have hnotInit : ¬ P.IsInitial w := by
              have hweq : w = u + (w - u) := by omega
              rw [hweq]; exact P.not_isInitial_add hu (by omega) (by omega)
            rcases E.toRawTrace.view_eq_some_cases hw with ⟨hi, _⟩ | ⟨u', r', heq, hqcu', hr'⟩
            · exact absurd hi hnotInit
            · have hjlt : u' - u < P.k := by omega
              have hu'eq : u' = u + (u' - u) := by omega
              rw [hu'eq] at hqcu'
              have := hno_qc_epoch q (u' - u) hjlt r' hqcu'
              linarith
          rwa [hw_eq] at hw)
      obtain ⟨_, _, _, hall⟩ := hcompl
      obtain ⟨q₀, hq₀⟩ := correctSet_nonempty E.hbyz
      rw [mem_correctSet_iff] at hq₀
      obtain ⟨r₀, hqc₀, hr₀_le⟩ := hall q₀ hq₀
      have h0 := E.toRawTrace.hasCorrectQC_of_qcRecv hq₀ hqc₀
      have hs0_le : E.toRawTrace.firstQCTime h0 ≤ τ + (P.x + 2) * E.δ := by
        have := E.toRawTrace.firstQCTime_le h0 hq₀ hqc₀
        linarith
      exact absurd hs0_le (not_le.mpr (hqc_early h0))

/-- Helper 2 for `f = 0` latency: given a view `w` with `u := initView w` such that all processors
are already in view `≥ w` at `τ ≥ GST` and no QC for `w` was produced at or before `GST`, either
`t* ≤ τ + x * δ` or at least `t + 1` processors reach clock `c_{u + k}` strictly before
`τ + x * δ`. -/
private theorem tStar_or_next_init_quorum (hf0 : E.byzantine = ∅) {w : ℕ} {τ : ℝ}
    (hτ_gst : E.gst ≤ τ)
    (hall_ge : ∀ q : Fin P.n, ∃ w', E.toRawTrace.view q τ = some w' ∧ w ≤ w')
    (hno_pre : ∀ tp, E.qcProd w = some tp → E.gst < tp) :
    E.tStar ≤ τ + P.x * E.δ ∨
      ∃ S : Finset (Fin P.n), P.t + 1 ≤ S.card ∧
        ∀ q ∈ S, E.toRawTrace.reachTime q (P.nextInitView w) < τ + P.x * E.δ := by
  classical
  have hlead_w : P.lead w ∉ E.byzantine := by simp [hf0]
  set S_fast := Finset.univ.filter fun q : Fin P.n =>
    E.toRawTrace.reachTime q (P.nextInitView w) < τ + P.x * E.δ
  by_cases hfast : P.t + 1 ≤ S_fast.card
  · right
    exact ⟨S_fast, hfast, fun q hq => (Finset.mem_filter.mp hq).2⟩
  · left
    push Not at hfast
    by_cases hqc_w : ∃ h0 : E.toRawTrace.HasCorrectQC w,
        E.toRawTrace.firstQCTime h0 ≤ τ + P.x * E.δ
    · obtain ⟨h0, hs_le⟩ := hqc_w
      obtain ⟨p, hp, hqcp⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime h0
      obtain ⟨tp, hprod, htp_le⟩ := E.hqc_honest_origin p w _ hp hlead_w hqcp
      exact le_trans (E.tStar_le_of_qcProd hlead_w hprod (hno_pre tp hprod)) (le_trans htp_le hs_le)
    · push Not at hqc_w
      set Q := Finset.univ \ S_fast
      have hQ_card : P.n - P.t ≤ Q.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      have hcompl := E.hview_completion w τ Q hlead_w hτ_gst hQ_card
        (fun q _ => by simp [hf0]) (fun q hq τ' hτ_le hτ'_lt _ => by
          have hqcorr : q ∉ E.byzantine := by simp [hf0]
          have hq_slow : τ + P.x * E.δ ≤ E.toRawTrace.reachTime q (P.nextInitView w) := by
            simp only [Q, Finset.mem_sdiff, Finset.mem_univ, true_and, S_fast, Finset.mem_filter,
              not_lt] at hq
            exact hq
          obtain ⟨w₀, hw₀, hww₀⟩ := hall_ge q
          obtain ⟨w', hw', hw₀w'⟩ := E.toRawTrace.view_isSome_of_le hτ_le hw₀
          have hτ'0 : 0 ≤ τ' := le_trans E.hgst (le_trans hτ_gst hτ_le)
          have hw'_lt : w' < P.nextInitView w := by
            have hclk_lt := E.toRawTrace.clock_lt_viewClock_of_lt_reachTime hτ'0
              (lt_of_lt_of_le hτ'_lt hq_slow)
            have hclk_ge := E.toRawTrace.view_eq_some_clock_ge hw'
            exact P.viewClock_lt_iff.mp (lt_of_le_of_lt hclk_ge hclk_lt)
          have hw'_eq : w' = w := by
            by_contra hne
            have hu := P.isInitial_initView w
            have hnotInit : ¬ P.IsInitial w' := by
              have hweq : w' = P.initView w + (w' - P.initView w) := by
                have := P.initView_le w; omega
              rw [hweq]
              refine P.not_isInitial_add hu (by have := P.initView_le w; omega) ?_
              have := P.nextInitView_eq_initView_add w; omega
            rcases E.toRawTrace.view_eq_some_cases hw' with ⟨hi, _⟩ | ⟨u', r, heq, hqcu', hr⟩
            · exact absurd hi hnotInit
            · -- `w ≤ u' < nextInitView w`: by sequentiality, QC for `w` was seen by `r ≤ τ'`
              have hu'_ge : w ≤ u' := by omega
              have hu'_lt : u' < P.initView w + P.k := by
                have := P.nextInitView_eq_initView_add w; omega
              have hju' : u' - P.initView w < P.k := by
                have := P.initView_le w; omega
              have hu'eq : u' = P.initView w + (u' - P.initView w) := by
                have := P.initView_le w; omega
              rw [hu'eq] at hqcu'
              have hqc_u' := E.toRawTrace.hasCorrectQC_of_qcRecv hqcorr hqcu'
              have hsu'_le : E.toRawTrace.firstQCTime hqc_u' ≤ τ' :=
                le_trans (E.toRawTrace.firstQCTime_le hqc_u' hqcorr hqcu') hr
              rcases eq_or_lt_of_le hu'_ge with hwu' | hwu'
              · have hweq : w = P.initView w + (u' - P.initView w) := by omega
                have h0 : E.toRawTrace.HasCorrectQC w := by rw [hweq]; exact hqc_u'
                have hcong := E.toRawTrace.firstQCTime_congr hweq h0 hqc_u'
                have := hqc_w h0
                linarith
              · have hlt_j : w - P.initView w < u' - P.initView w := by
                  have := P.initView_le w; omega
                obtain ⟨hw_qc, hlt_s⟩ := E.firstQCTime_epoch_lt hu hlt_j hju' hqc_u'
                have hweq : w = P.initView w + (w - P.initView w) := by
                  have := P.initView_le w; omega
                have h0 : E.toRawTrace.HasCorrectQC w := by rw [hweq]; exact hw_qc
                have hcong := E.toRawTrace.firstQCTime_congr hweq h0 hw_qc
                have := hqc_w h0
                linarith
          rwa [hw'_eq] at hw')
      obtain ⟨tp, hprod, htp_le, _⟩ := hcompl
      exact le_trans (E.tStar_le_of_qcProd hlead_w hprod (hno_pre tp hprod)) htp_le

/-- Helper for `f = 0` latency: find the highest view `w ∈ [u, u + k)` (for initial `u`) with
either `w = u` or a pre-GST QC for `w - 1`, or conclude that a pre-GST QC for `u + k - 1` exists.
-/
private theorem highest_pre_gst_view_in_epoch (u : ℕ) :
    (∃ tp, E.qcProd (u + P.k - 1) = some tp ∧ tp ≤ E.gst) ∨
    ∃ w, u ≤ w ∧ w < u + P.k ∧
      (w = u ∨ ∃ tp, E.qcProd (w - 1) = some tp ∧ tp ≤ E.gst) ∧
      (∀ tp, E.qcProd w = some tp → E.gst < tp) := by
  classical
  by_cases hlast : ∃ tp, E.qcProd (u + P.k - 1) = some tp ∧ tp ≤ E.gst
  · exact Or.inl hlast
  · right
    let S := (Finset.range P.k).filter fun j => ∀ tp, E.qcProd (u + j) = some tp → E.gst < tp
    have hSne : S.Nonempty := by
      refine ⟨P.k - 1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := P.hk_pos; omega), ?_⟩⟩
      intro tp hprod
      have heq : u + (P.k - 1) = u + P.k - 1 := by have := P.hk_pos; omega
      rw [heq] at hprod
      by_contra hle; push Not at hle
      exact hlast ⟨tp, hprod, hle⟩
    set j := S.min' hSne
    have hj_mem : j ∈ S := Finset.min'_mem S hSne
    simp only [S, Finset.mem_filter, Finset.mem_range] at hj_mem
    refine ⟨u + j, Nat.le_add_right u j, by omega, ?_, hj_mem.2⟩
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · exact Or.inl (by omega)
    · right
      have hprev_not : j - 1 ∉ S := fun h => by
        have := Finset.min'_le S (j - 1) h; omega
      simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_forall, not_lt] at hprev_not
      obtain ⟨tp, hprod, hle⟩ := hprev_not (by omega)
      have heq : u + (j - 1) = u + j - 1 := by omega
      rw [heq] at hprod
      exact ⟨tp, hprod, hle⟩

/-- **Lemma 5 (Latency, `f = 0` case — Optimistic Responsiveness)** (`\label{lem5}`, Section 4
line 492 of `arXiv:2301.09881`): when `f = 0` and at least `t + 1` processors have started by
`GST` (`HasStartedByGST`), the latency is at most `(3 * x + 6) * δ = O(δ)`. -/
theorem lemma5_latency_zero_faults (hf0 : E.toRawTrace.actualFaults = 0)
    (hstart : E.HasStartedByGST) :
    E.tStar - E.gst ≤ (3 * P.x + 6) * E.δ := by
  classical
  have hB : E.byzantine = ∅ :=
    Finset.card_eq_zero.mp (by rwa [← E.toRawTrace.actualFaults_eq])
  obtain ⟨p_max, _, hmax, v_max, hv_max⟩ := E.exists_max_clock_at_gst
  set v_init := P.initView v_max
  have hv_init : P.IsInitial v_init := P.isInitial_initView v_max
  have hv_next_eq : P.nextInitView v_max = v_init + P.k := P.nextInitView_eq_initView_add v_max
  have hfresh_next : E.gst < E.tView (v_init + P.k) := by
    by_contra hle; push Not at hle
    obtain ⟨q, hq, hqv, _⟩ := E.lemma2_exists_enter (P.isInitial_add_k hv_init)
    have hclk_q := le_trans (E.toRawTrace.view_eq_some_clock_ge hqv) (E.toRawTrace.clock_mono q hle)
    have hclk_p := hmax q hq
    have hclk_lt := E.toRawTrace.view_eq_some_clock_lt_nextInit hv_max
    rw [hv_next_eq] at hclk_lt
    linarith
  -- Helper: given `τ ≥ gst + δ` where all processors are in view `≥ v_init`, `t* ≤ τ + (2x+2)δ`.
  have hfrom_vinit : ∀ τ, E.gst + E.δ ≤ τ →
      (∀ q : Fin P.n, ∃ w', E.toRawTrace.view q τ = some w' ∧ v_init ≤ w') →
      E.tStar ≤ τ + (2 * P.x + 2) * E.δ := by
    intro τ hτ_ge hall_vinit
    have hτ_gst : E.gst ≤ τ := by linarith [E.hδ_pos]
    rcases E.highest_pre_gst_view_in_epoch v_init with ⟨tp, hprod, hle⟩ |
        ⟨w, hwu, hwk, hprec, hno_pre⟩
    · have hlead : P.lead (v_init + P.k - 1) ∉ E.byzantine := by simp [hB]
      obtain ⟨_, hrcvs⟩ := E.hqc_prod_valid (v_init + P.k - 1) tp hlead hprod
      have hreach_all : ∀ q ∈ (Finset.univ : Finset (Fin P.n)),
          E.toRawTrace.reachTime q (v_init + P.k) ≤ E.gst + E.δ := by
        intro q _
        obtain ⟨r, hqcr, _, hr_le⟩ := hrcvs q (by simp [hB])
        have hr_le' : r ≤ E.gst + E.δ := by
          have : max E.gst tp = E.gst := max_eq_left hle; linarith
        have hclk := E.toRawTrace.qc_le_clock hqcr hr_le'
        have heq : v_init + P.k - 1 + 1 = v_init + P.k := by have := P.hk_pos; omega
        rw [heq] at hclk
        exact E.toRawTrace.reachTime_le_of_clock_ge (by linarith [E.hgst, E.hδ_pos]) (by linarith)
      have hcard_univ : P.t + 1 ≤ (Finset.univ : Finset (Fin P.n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; have := P.t_lt_n; omega
      have h1 := E.tStar_le_of_fresh_init_quorum hB (P.isInitial_add_k hv_init) hfresh_next
        (by linarith [E.hδ_pos]) hcard_univ hreach_all
      nlinarith [E.hδ_pos, P.hx]
    · have hτ_all_w : ∀ q : Fin P.n, ∃ w', E.toRawTrace.view q τ = some w' ∧ w ≤ w' := by
        intro q
        by_cases hweq : w = v_init
        · subst hweq; exact hall_vinit q
        · rcases hprec with h1 | ⟨tp, hprod, hle⟩
          · exact absurd h1 hweq
          · have hlead : P.lead (w - 1) ∉ E.byzantine := by simp [hB]
            obtain ⟨_, hrcvs⟩ := E.hqc_prod_valid (w - 1) tp hlead hprod
            obtain ⟨r, hqcr, _, hr_le⟩ := hrcvs q (by simp [hB])
            have hr_le' : r ≤ τ := by
              have : max E.gst tp = E.gst := max_eq_left hle; linarith
            have h1 := E.toRawTrace.le_view_of_qcRecv hqcr hr_le'
            have heq : w - 1 + 1 = w := by omega
            rwa [heq] at h1
      have hnext_w : P.nextInitView w = v_init + P.k :=
        P.nextInitView_of_between hv_init hwu hwk
      rcases E.tStar_or_next_init_quorum hB hτ_gst hτ_all_w hno_pre with
          ht1 | ⟨S, hSc, hSreach⟩
      · nlinarith [E.hδ_pos, P.hx]
      · rw [hnext_w] at hSreach
        have hxδ : 0 ≤ P.x * E.δ := mul_nonneg (by linarith [P.hx]) (le_of_lt E.hδ_pos)
        have h1 := E.tStar_le_of_fresh_init_quorum hB (P.isInitial_add_k hv_init) hfresh_next
          (by linarith) hSc (fun q hq => le_of_lt (hSreach q hq))
        linarith
  -- Quorum helper: given `|S| ≥ t + 1` reaching `v_init` by `τ ≥ gst`, `t* ≤ τ + (2x + 4)δ`.
  have hfrom_vinit_quorum : ∀ τ, E.gst ≤ τ →
      (∃ S : Finset (Fin P.n), P.t + 1 ≤ S.card ∧
        ∀ q ∈ S, E.toRawTrace.reachTime q v_init ≤ τ) →
      E.tStar ≤ τ + (2 * P.x + 4) * E.δ := by
    intro τ hτ_gst ⟨S, hSc, hSreach⟩
    have hlead_vi : P.lead v_init ∉ E.byzantine := by simp [hB]
    by_cases hpre0 : ∃ tp, E.qcProd v_init = some tp ∧ tp ≤ E.gst
    · obtain ⟨tp, hprod, hle⟩ := hpre0
      obtain ⟨_, hrcvs⟩ := E.hqc_prod_valid v_init tp hlead_vi hprod
      have hall : ∀ q : Fin P.n,
          ∃ w', E.toRawTrace.view q (τ + E.δ) = some w' ∧ v_init ≤ w' := by
        intro q
        obtain ⟨r, hqcr, _, hr_le⟩ := hrcvs q (by simp [hB])
        have hr_le' : r ≤ τ + E.δ := by
          have : max E.gst tp = E.gst := max_eq_left hle; linarith
        obtain ⟨w', hw', hle'⟩ := E.toRawTrace.le_view_of_qcRecv hqcr hr_le'
        exact ⟨w', hw', by omega⟩
      have h1 := hfrom_vinit (τ + E.δ) (by linarith) hall
      linarith [E.hδ_pos]
    · push Not at hpre0
      by_cases hqc_now : ∃ h0 : E.toRawTrace.HasCorrectQC v_init, E.toRawTrace.firstQCTime h0 ≤ τ
      · obtain ⟨h0, hs_le⟩ := hqc_now
        obtain ⟨p, hp, hqcp⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime h0
        obtain ⟨tp, hprod, htp_le⟩ := E.hqc_honest_origin p v_init _ hp hlead_vi hqcp
        have h1 := E.tStar_le_of_qcProd hlead_vi hprod (hpre0 tp hprod)
        have hxδ : 0 ≤ (2 * P.x + 4) * E.δ := mul_nonneg (by linarith [P.hx]) (le_of_lt E.hδ_pos)
        linarith
      · push Not at hqc_now
        have hvc_by : ∃ ts, E.vcSent v_init = some ts ∧ ts ≤ τ + E.δ := by
          by_cases htk_le : E.tView (v_init + P.k) ≤ τ
          · obtain ⟨_, _, hcase⟩ := E.lemma3_next_initial_view_time hv_init
            rcases hcase with hbase | ⟨j, hjk, hj, hjeq⟩
            · obtain ⟨ts, hvc, hts_le⟩ := E.initial_view_vc_sent_by hv_init hlead_vi
              have hk3 : (3 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk
              have htuΓ : E.tView v_init + P.Γ ≤ τ := by nlinarith [P.hΓ_pos]
              have hmax : max E.gst (E.tView v_init + P.Γ) ≤ τ := max_le hτ_gst htuΓ
              exact ⟨ts, hvc, by linarith⟩
            · exfalso
              have hdiff0 : 0 ≤ ((P.k - 1 - j : ℕ) : ℝ) * P.Γ :=
                mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.hΓ_pos)
              have hsj_le : E.toRawTrace.firstQCTime hj ≤ τ := by linarith
              rcases Nat.eq_zero_or_pos j with rfl | hjpos
              · exact absurd hsj_le (not_le.mpr (hqc_now hj))
              · obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hv_init hjpos hjk hj
                exact absurd (le_trans (le_of_lt hs0_lt) hsj_le) (not_le.mpr (hqc_now h0))
          · push Not at htk_le
            refine E.hvc_form v_init S (τ + E.δ) hv_init hlead_vi hSc fun q hqS => ?_
            have hqcorr : q ∉ E.byzantine := by simp [hB]
            have hr_le : E.toRawTrace.reachTime q v_init ≤ τ := hSreach q hqS
            have hclk := E.toRawTrace.viewClock_le_clock_reachTime q v_init
            obtain ⟨w, hw, hvw⟩ := E.toRawTrace.le_view_of_isInitial_clock_le hv_init hclk
            have hw_lt_k : w < v_init + P.k :=
              (E.view_lt_of_lt_tView hqcorr (E.toRawTrace.reachTime_nonneg q v_init)
                (lt_of_le_of_lt hr_le htk_le)).2 w hw
            have hw_eq : w = v_init := by
              by_contra hne
              have hnotInit : ¬ P.IsInitial w := by
                have hweq : w = v_init + (w - v_init) := by omega
                rw [hweq]; exact P.not_isInitial_add hv_init (by omega) (by omega)
              rcases E.toRawTrace.view_eq_some_cases hw with ⟨hi, _⟩ | ⟨u', r, heq, hqcu', hr⟩
              · exact absurd hi hnotInit
              · have hju' : u' - v_init < P.k := by omega
                have hu'eq : u' = v_init + (u' - v_init) := by omega
                rw [hu'eq] at hqcu'
                have hqcu := E.toRawTrace.hasCorrectQC_of_qcRecv hqcorr hqcu'
                have hsu_le : E.toRawTrace.firstQCTime hqcu ≤ τ :=
                  le_trans (le_trans (E.toRawTrace.firstQCTime_le hqcu hqcorr hqcu') hr) hr_le
                rcases Nat.eq_zero_or_pos (u' - v_init) with h0 | hpos
                · have heq0 : v_init = v_init + (u' - v_init) := by omega
                  have hqc0 : E.toRawTrace.HasCorrectQC v_init := by rw [heq0]; exact hqcu
                  have hcong := E.toRawTrace.firstQCTime_congr heq0 hqc0 hqcu
                  have := hqc_now hqc0; linarith
                · obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hv_init hpos hju' hqcu
                  exact absurd (le_trans (le_of_lt hs0_lt) hsu_le) (not_le.mpr (hqc_now h0))
            rw [hw_eq] at hw
            have hsent := (E.hviewMsg_rule q v_init (E.toRawTrace.reachTime q v_init) hqcorr).mpr
              ⟨hv_init, rfl, hw⟩
            obtain ⟨trv, hrecv, _, htrv_le⟩ := E.hviewMsg_delivery q v_init _ hqcorr hlead_vi hsent
            have hmax : max E.gst (E.toRawTrace.reachTime q v_init) ≤ τ := max_le hτ_gst hr_le
            exact ⟨trv, hrecv, by linarith⟩
        obtain ⟨ts_vc, hvcSent, hts_vc_le⟩ := hvc_by
        obtain ⟨_, hrcvs⟩ := E.hvc_broadcast v_init ts_vc hlead_vi hvcSent
        have hall : ∀ q : Fin P.n,
            ∃ w', E.toRawTrace.view q (τ + 2 * E.δ) = some w' ∧ v_init ≤ w' := by
          intro q
          obtain ⟨r, hvcr, hr_le⟩ := hrcvs q (by simp [hB])
          have hr_le' : r ≤ τ + 2 * E.δ := by
            have : max E.gst ts_vc ≤ τ + E.δ := max_le (by linarith [E.hδ_pos]) hts_vc_le
            linarith
          have hclk := E.toRawTrace.vc_le_clock hvcr hr_le'
          exact E.toRawTrace.le_view_of_isInitial_clock_le hv_init (by linarith)
        have h1 := hfrom_vinit (τ + 2 * E.δ) (by linarith [E.hδ_pos]) hall
        linarith
  -- Split on `d ≥ t + 1` vs `d < t + 1` at `GST` (Section 4, line 492)
  set S_cur := Finset.univ.filter fun q : Fin P.n => E.toRawTrace.reachTime q v_init ≤ E.gst
  by_cases hd : P.t + 1 ≤ S_cur.card
  · have h1 := hfrom_vinit_quorum E.gst (le_refl _)
      ⟨S_cur, hd, fun q hq => (Finset.mem_filter.mp hq).2⟩
    nlinarith [E.hδ_pos, P.hx]
  · push Not at hd
    have hv_init_ge_k : P.k ≤ v_init := by
      by_contra hlt; push Not at hlt
      have hv0 : v_init = 0 := by
        have := P.initView_eq_self hv_init
        rw [P.initView_eq] at this
        have hdiv0 : v_init / P.k = 0 := Nat.div_eq_of_lt hlt
        rw [hdiv0, zero_mul] at this
        exact this.symm
      obtain ⟨S₀, hS₀c, hS₀clk⟩ := hstart
      have hsub : S₀ ⊆ S_cur := by
        intro q hq
        simp only [S_cur, Finset.mem_filter, Finset.mem_univ, true_and, hv0]
        exact E.toRawTrace.reachTime_le_of_clock_ge E.hgst
          (by rw [P.viewClock_zero]; exact (hS₀clk q hq).2)
      have := Finset.card_le_card hsub
      omega
    set v₀ := v_init - P.k
    have hv₀_init : P.IsInitial v₀ := P.isInitial_sub_k hv_init
    have hv₀_add : v₀ + P.k = v_init := by omega
    have hlead_v₀ : P.lead v₀ ∉ E.byzantine := by simp [hB]
    have htvinit_le_gst : E.tView (v₀ + P.k) ≤ E.gst := by
      rw [hv₀_add]
      have hclk : P.viewClock v_init ≤ E.toRawTrace.clock p_max E.gst :=
        le_trans (P.viewClock_le_iff.mpr (P.initView_le v_max))
          (E.toRawTrace.view_eq_some_clock_ge hv_max)
      exact le_trans (E.tView_le (by simp [hB]) v_init)
        (E.toRawTrace.reachTime_le_of_clock_ge E.hgst hclk)
    obtain ⟨ts₀, hvc₀, hts₀_le⟩ := E.pre_gst_vc_sent hv₀_init hlead_v₀ htvinit_le_gst
    obtain ⟨_, hrcvs₀⟩ := E.hvc_broadcast v₀ ts₀ hlead_v₀ hvc₀
    rcases E.highest_pre_gst_view_in_epoch v₀ with ⟨tp, hprod, hle⟩ |
        ⟨w, hwu, hwk, hprec, hno_pre⟩
    · have hlead : P.lead (v₀ + P.k - 1) ∉ E.byzantine := by simp [hB]
      obtain ⟨_, hrcvs⟩ := E.hqc_prod_valid (v₀ + P.k - 1) tp hlead hprod
      have hall : ∀ q : Fin P.n,
          ∃ w', E.toRawTrace.view q (E.gst + E.δ) = some w' ∧ v_init ≤ w' := by
        intro q
        obtain ⟨r, hqcr, _, hr_le⟩ := hrcvs q (by simp [hB])
        have hr_le' : r ≤ E.gst + E.δ := by
          have : max E.gst tp = E.gst := max_eq_left hle; linarith
        have h1 := E.toRawTrace.le_view_of_qcRecv hqcr hr_le'
        have heq : v₀ + P.k - 1 + 1 = v_init := by have := P.hk_pos; omega
        rwa [heq] at h1
      have h1 := hfrom_vinit (E.gst + E.δ) (le_refl _) hall
      nlinarith [E.hδ_pos, P.hx]
    · have hall_w : ∀ q : Fin P.n,
          ∃ w', E.toRawTrace.view q (E.gst + 2 * E.δ) = some w' ∧ w ≤ w' := by
        intro q
        by_cases hweq : w = v₀
        · subst hweq
          obtain ⟨r, hvcr, hr_le⟩ := hrcvs₀ q (by simp [hB])
          have hr_le' : r ≤ E.gst + 2 * E.δ := by
            have : max E.gst ts₀ ≤ E.gst + E.δ := max_le (by linarith [E.hδ_pos]) hts₀_le
            linarith
          have hclk := E.toRawTrace.vc_le_clock hvcr hr_le'
          exact E.toRawTrace.le_view_of_isInitial_clock_le hv₀_init (by linarith)
        · rcases hprec with h1 | ⟨tp, hprod, hle⟩
          · exact absurd h1 hweq
          · have hlead : P.lead (w - 1) ∉ E.byzantine := by simp [hB]
            obtain ⟨_, hrcvs⟩ := E.hqc_prod_valid (w - 1) tp hlead hprod
            obtain ⟨r, hqcr, _, hr_le⟩ := hrcvs q (by simp [hB])
            have hr_le' : r ≤ E.gst + 2 * E.δ := by
              have : max E.gst tp = E.gst := max_eq_left hle; linarith [E.hδ_pos]
            have h1 := E.toRawTrace.le_view_of_qcRecv hqcr hr_le'
            have heq : w - 1 + 1 = w := by omega
            rwa [heq] at h1
      have hnext_w : P.nextInitView w = v_init := by
        rw [P.nextInitView_of_between hv₀_init hwu hwk, hv₀_add]
      rcases E.tStar_or_next_init_quorum hB (by linarith [E.hδ_pos]) hall_w hno_pre with
          ht1 | ⟨S, hSc, hSreach⟩
      · nlinarith [E.hδ_pos, P.hx]
      · rw [hnext_w] at hSreach
        have h1 := hfrom_vinit_quorum (E.gst + (P.x + 2) * E.δ)
          (by linarith [mul_pos (show 0 < P.x + 2 by linarith [P.hx]) E.hδ_pos])
          ⟨S, hSc, fun q hq => le_of_lt (by linarith [hSreach q hq])⟩
        linarith

/-- **Lemma 5 (Part 2: Unified Worst-Case Latency)** (`\label{lem5}`, Section 4 line 492 of
`arXiv:2301.09881`): for all `0 ≤ f ≤ t` and actual post-GST delay `0 < δ ≤ Δ` (assuming
`HasStartedByGST` when `f = 0`), the worst-case latency satisfies
`t* - GST ≤ 3 * k * x * Δ * f + (3 * x + 6) * δ = O(Δ * f + δ)`. -/
theorem lemma5_latency (hstart : E.HasStartedByGST) :
    E.tStar - E.gst ≤
      3 * (P.k : ℝ) * P.x * P.Δ * (E.toRawTrace.actualFaults : ℝ) + (3 * P.x + 6) * E.δ := by
  rcases Nat.eq_zero_or_pos E.toRawTrace.actualFaults with hf0 | hfpos
  · have h := E.lemma5_latency_zero_faults hf0 hstart
    rw [hf0]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    exact h
  · have h := (E.lemma5_latency_pos_faults hfpos).2
    have hpos : 0 ≤ (3 * P.x + 6) * E.δ := mul_nonneg (by linarith [P.hx]) (le_of_lt E.hδ_pos)
    linarith

/-! ### Theorem 1 (`\label{t1}`, Section 1 lines 164–172) -/

/-- **Theorem 1** (`\label{t1}`, Section 1 lines 164–172 of `arXiv:2301.09881`):
Fever achieves optimal resilience `t = ⌊(n - 1) / 3⌋` in the partial synchrony model with
maximum delay `Δ` after `GST` and partial initial clock synchronisation `(†_{Γ, 0})`, such that
for every execution with `0 ≤ f ≤ t` Byzantine processors, actual post-GST delay `δ ≤ Δ`, and
startup by `GST`:
1. View monotonicity (Condition 1) and honest-leader view completion liveness (repaired
   Condition 2) hold;
2. Worst-case Fever word complexity in `(GST + 2 * Δ, t*]` is `≤ (f + 6) * n = O(f * n + n)`;
3. Worst-case latency `t* - GST` is `≤ 3 * k * x * Δ * f + (3 * x + 6) * δ = O(Δ * f + δ)`.
In particular, when `f = 0` this yields `≤ 6 * n = O(n)` words and `≤ (3 * x + 6) * δ = O(δ)`
latency, and when `f = t` this yields `≤ (t + 6) * n = O(n²)` words and
`≤ (3 * k * x * t + 3 * x + 6) * Δ = O(Δ * n)` latency. -/
theorem theorem1_fever (hstart : E.HasStartedByGST) :
    -- Optimal resilience: `t` is the largest integer `< n / 3`
    (3 * P.t < P.n ∧ P.n ≤ 3 * (P.t + 1)) ∧
    -- View synchronisation Condition (1): monotonicity
    (∀ p τ₁ τ₂ v₁ v₂, τ₁ ≤ τ₂ → E.toRawTrace.view p τ₁ = some v₁ →
      E.toRawTrace.view p τ₂ = some v₂ → v₁ ≤ v₂) ∧
    -- View synchronisation liveness: some correct leader produces a QC at `t* > GST`
    (∃ v, P.lead v ∉ E.byzantine ∧ E.qcProd v = some E.tStar ∧ E.gst < E.tStar) ∧
    -- (1) Worst-case word complexity `O(fn + n)`
    (∀ V : ℕ, E.toRawTrace.feverWordCount (E.gst + 2 * P.Δ) E.tStar V ≤
      (E.toRawTrace.actualFaults + 6) * P.n) ∧
    -- (2) Worst-case latency `O(Δ f + δ)`
    (E.tStar - E.gst ≤
      3 * (P.k : ℝ) * P.x * P.Δ * (E.toRawTrace.actualFaults : ℝ) + (3 * P.x + 6) * E.δ) := by
  refine ⟨⟨P.three_mul_t_lt, P.n_le_three_mul_t_succ⟩,
    fun _ _ _ _ _ hτ h1 h2 => E.view_monotonicity hτ h1 h2,
    E.tStar_attained,
    fun V => (E.lemma5_word_complexity V).2,
    E.lemma5_latency hstart⟩

/-- Specialization of Theorem 1 for `f = 0`: `O(n)` word complexity (`≤ 6 * n`) and `O(δ)`
latency (`≤ (3 * x + 6) * δ`). -/
theorem theorem1_f_zero (hf0 : E.toRawTrace.actualFaults = 0) (hstart : E.HasStartedByGST) :
    (∀ V : ℕ, E.toRawTrace.feverWordCount (E.gst + 2 * P.Δ) E.tStar V ≤ 6 * P.n) ∧
    E.tStar - E.gst ≤ (3 * P.x + 6) * E.δ := by
  have h1 := E.theorem1_fever hstart
  refine ⟨fun V => ?_, E.lemma5_latency_zero_faults hf0 hstart⟩
  have hwc := h1.2.2.2.1 V
  rw [hf0, zero_add] at hwc
  exact hwc

/-- Specialization of Theorem 1 for `f = t` (worst-case faults): `O(n²)` word complexity
(`≤ 7 * n²`) and `O(Δ * n)` latency (`≤ (3 * k * x + 3 * x + 6) * Δ * n`). -/
theorem theorem1_f_eq_t (hstart : E.HasStartedByGST) :
    (∀ V : ℕ, E.toRawTrace.feverWordCount (E.gst + 2 * P.Δ) E.tStar V ≤ 7 * P.n * P.n) ∧
    E.tStar - E.gst ≤ (3 * (P.k : ℝ) * P.x + 3 * P.x + 6) * P.Δ * (P.n : ℝ) := by
  have h1 := E.theorem1_fever hstart
  have hf_le_n : E.toRawTrace.actualFaults ≤ P.n := by
    rw [E.toRawTrace.actualFaults_eq]
    exact le_trans E.hbyz (le_of_lt P.t_lt_n)
  have hn1 : 1 ≤ P.n := P.hn
  refine ⟨fun V => ?_, ?_⟩
  · have hwc := h1.2.2.2.1 V
    have h6 : E.toRawTrace.actualFaults + 6 ≤ 7 * P.n := by omega
    calc E.toRawTrace.feverWordCount (E.gst + 2 * P.Δ) E.tStar V
        ≤ (E.toRawTrace.actualFaults + 6) * P.n := hwc
      _ ≤ (7 * P.n) * P.n := Nat.mul_le_mul_right P.n h6
  · have hlat := h1.2.2.2.2
    have hf_real : (E.toRawTrace.actualFaults : ℝ) ≤ (P.n : ℝ) := by exact_mod_cast hf_le_n
    have hn_real : (1 : ℝ) ≤ (P.n : ℝ) := by exact_mod_cast hn1
    have hx_pos : 0 < P.x := by linarith [P.hx]
    have hk_pos : (0 : ℝ) < (P.k : ℝ) := by exact_mod_cast P.hk_pos
    have hterm1 : 3 * (P.k : ℝ) * P.x * P.Δ * (E.toRawTrace.actualFaults : ℝ) ≤
        3 * (P.k : ℝ) * P.x * P.Δ * (P.n : ℝ) := by
      have hkx : 0 ≤ 3 * (P.k : ℝ) * P.x := mul_nonneg (by linarith) (le_of_lt hx_pos)
      have : 0 ≤ 3 * (P.k : ℝ) * P.x * P.Δ := mul_nonneg hkx (le_of_lt P.hΔ)
      nlinarith
    have hterm2 : (3 * P.x + 6) * E.δ ≤ (3 * P.x + 6) * P.Δ * (P.n : ℝ) := by
      have h3x : 0 < 3 * P.x + 6 := by linarith [P.hx]
      have h2a : (3 * P.x + 6) * E.δ ≤ (3 * P.x + 6) * P.Δ := by nlinarith [E.hδ_le]
      have h3xΔ : 0 < (3 * P.x + 6) * P.Δ := mul_pos h3x P.hΔ
      have h2b : (3 * P.x + 6) * P.Δ ≤ (3 * P.x + 6) * P.Δ * (P.n : ℝ) := by
        nlinarith [h3xΔ, hn_real]
      linarith
    linarith

end FeverExecution

end Papers.arxiv_2301_09881
