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

public import Papers.arxiv_2301_09881.Defs

import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fever: Schedule-Parameterized Executions for Random Leader Analysis

This module generalizes `FeverExecution P` and `RawTrace.feverWordCount` to arbitrary
epoch-indexed leader schedules `leadFn : ℕ → Fin P.n` (where view `v` has leader
`leadFn (v / P.k)`), enabling end-to-end trace-level formalization of Section 4 line 495 and Table 1
(successive random leader permutations against a static oblivious adversary).

## Main definitions

* `RawTrace.scheduledVcBroadcastWordCount`, `RawTrace.scheduledFeverWordCount`: Fever word counters
  parameterized by an epoch leader schedule `leadFn : ℕ → Fin P.n`.
* `ScheduledFeverExecution`: Continuous-time Fever execution parameterized by
  `leadFn : ℕ → Fin P.n`.
* `ScheduledFeverExecution.tStar`: Least post-GST honest-leader QC production time `t* > GST`.

## Main results

* `ScheduledFeverExecution.lemma1_partial_clock_sync`: Preservation of `(†_{Γ, τ})` for `τ ≥ 0`.
* `ScheduledFeverExecution.lemma2_clock_le`, `lemma2_no_higher_view`, `lemma2_exists_enter`:
  First-entry properties for initial views.
* `ScheduledFeverExecution.lemma3_next_initial_view_time`: Exact time `t(v + k)`.
* `ScheduledFeverExecution.honest_epoch_qc_prod`: A correct post-GST initial-view leader produces
  a QC for `v` at `tp ∈ (gst, t(v + k)]`.
* `ScheduledFeverExecution.latency_le_of_gst_epoch`: Latency bound `t* - GST ≤ (d_fwd + 2) * k * Γ`.
* `ScheduledFeverExecution.wordCount_le_of_gst_epoch`: Word-complexity bound
  `scheduledFeverWordCount (GST + 2 * Δ) t* V ≤ (d_fwd + d_bwd + 6) * n`.
-/

public section

namespace Papers.arxiv_2301_09881

namespace RawTrace

variable {P : FeverParams} (tr : RawTrace P)

/-- Number of Fever `view` messages sent by correct processors in `(a, b]` across views `< V`. -/
noncomputable def scheduledViewMsgWordCount (a b : ℝ) (V : ℕ) : ℕ :=
  ((correctSet P tr.byzantine ×ˢ Finset.range V).filter
    (fun pq => ∃ ts, tr.viewMsgSent pq.1 pq.2 = some ts ∧ a < ts ∧ ts ≤ b)).card

/-- Number of Fever VC words broadcast by correct leaders under schedule `leadFn` in `(a, b]`. -/
noncomputable def scheduledVcBroadcastWordCount (leadFn : ℕ → Fin P.n)
    (a b : ℝ) (V : ℕ) : ℕ :=
  P.n * ((Finset.range V).filter fun u =>
    leadFn (u / P.k) ∉ tr.byzantine ∧ ∃ ts, tr.vcSent u = some ts ∧ a < ts ∧ ts ≤ b).card

/-- Total Fever protocol words (`view` messages plus VC broadcasts) sent by correct processors
under leader schedule `leadFn` in `(a, b]` across views `< V`. -/
noncomputable def scheduledFeverWordCount (leadFn : ℕ → Fin P.n)
    (a b : ℝ) (V : ℕ) : ℕ :=
  tr.scheduledViewMsgWordCount a b V + tr.scheduledVcBroadcastWordCount leadFn a b V

/-- Decomposition of `scheduledFeverWordCount` into `view` messages and VC broadcasts. -/
theorem scheduledFeverWordCount_eq (leadFn : ℕ → Fin P.n) (a b : ℝ) (V : ℕ) :
    tr.scheduledFeverWordCount leadFn a b V =
      ((correctSet P tr.byzantine ×ˢ Finset.range V).filter
        (fun pq => ∃ ts, tr.viewMsgSent pq.1 pq.2 = some ts ∧ a < ts ∧ ts ≤ b)).card +
      P.n * ((Finset.range V).filter fun u =>
        leadFn (u / P.k) ∉ tr.byzantine ∧
          ∃ ts, tr.vcSent u = some ts ∧ a < ts ∧ ts ≤ b).card := by
  rfl

/-- Shrinking the left endpoint `(a₂, b] ⊆ (a₁, b]` does not increase
`scheduledFeverWordCount`. -/
theorem scheduledFeverWordCount_mono_left (leadFn : ℕ → Fin P.n) {a₁ a₂ b : ℝ}
    (h : a₁ ≤ a₂) (V : ℕ) :
    tr.scheduledFeverWordCount leadFn a₂ b V ≤ tr.scheduledFeverWordCount leadFn a₁ b V := by
  classical
  unfold scheduledFeverWordCount scheduledViewMsgWordCount scheduledVcBroadcastWordCount
  refine Nat.add_le_add (Finset.card_le_card fun pq hpq => ?_)
    (Nat.mul_le_mul_left P.n (Finset.card_le_card fun u hu => ?_))
  · simp only [Finset.mem_filter] at hpq ⊢
    rcases hpq with ⟨hmem, ts, hts, hgt, hle⟩
    exact ⟨hmem, ts, hts, lt_of_le_of_lt h hgt, hle⟩
  · simp only [Finset.mem_filter] at hu ⊢
    rcases hu with ⟨hmem, hlead, ts, hts, hgt, hle⟩
    exact ⟨hmem, hlead, ts, hts, lt_of_le_of_lt h hgt, hle⟩

end RawTrace

/-- A continuous-time Fever execution parameterized by an epoch leader schedule
`leadFn : ℕ → Fin P.n` (view `v` has leader `leadFn (v / P.k)`), capturing the oblivious
random-permutation leader model of Table 1 and Section 4 (line 495). -/
structure ScheduledFeverExecution (P : FeverParams) (leadFn : ℕ → Fin P.n)
    extends RawTrace P where
  /-- At most `t` processors are Byzantine. -/
  hbyz : byzantine.card ≤ P.t
  /-- Global Stabilisation Time is non-negative. -/
  hgst : 0 ≤ gst
  /-- Actual post-GST network delay bound is strictly positive. -/
  hδ_pos : 0 < δ
  /-- Actual post-GST network delay bound is at most `Δ`. -/
  hδ_le : δ ≤ P.Δ
  /-- All correct processors start with initial clocks `≤ 0`. -/
  hinit_le : ∀ p, p ∉ byzantine → initClock p ≤ 0
  /-- At least one correct processor begins the protocol at global time `0`. -/
  hinit_zero : ∃ p, p ∉ byzantine ∧ initClock p = 0
  /-- Partial initial clock synchronisation `(†_{Γ, 0})`. -/
  hinit_sync : PartialClockSync P byzantine P.Γ initClock
  /-- All `viewMsgSent` timestamps are non-negative and occur only on initial views. -/
  hviewMsgSent_valid : ∀ p v ts, viewMsgSent p v = some ts → 0 ≤ ts ∧ P.IsInitial v
  /-- All `vcSent` timestamps are non-negative and occur only on initial views. -/
  hvcSent_valid : ∀ v ts, vcSent v = some ts → 0 ≤ ts ∧ P.IsInitial v
  /-- All `vcRecv` timestamps are non-negative and occur only on initial views. -/
  hvcRecv_valid : ∀ p v r, vcRecv p v = some r → 0 ≤ r ∧ P.IsInitial v
  /-- All `qcProd` timestamps are non-negative. -/
  hqcProd_nonneg : ∀ v tp, qcProd v = some tp → 0 ≤ tp
  /-- All `qcRecv` timestamps are non-negative. -/
  hqcRecv_nonneg : ∀ p v r, qcRecv p v = some r → 0 ≤ r
  /-- Fever `view` message rule. -/
  hviewMsg_rule : ∀ p v ts, p ∉ byzantine →
    (viewMsgSent p v = some ts ↔
      P.IsInitial v ∧ ts = toRawTrace.reachTime p v ∧ toRawTrace.view p ts = some v)
  /-- Partial synchrony delivery of `view v` messages sent to correct leaders `leadFn (v / k)`. -/
  hviewMsg_delivery : ∀ p v ts, p ∉ byzantine → leadFn (v / P.k) ∉ byzantine →
    viewMsgSent p v = some ts →
    ∃ trv, viewMsgRecv p v = some trv ∧ ts < trv ∧ trv ≤ max gst ts + δ
  /-- Authenticated channels for `view v` messages received by correct leaders `leadFn (v / k)`. -/
  hviewMsg_auth : ∀ p v trv, p ∉ byzantine → leadFn (v / P.k) ∉ byzantine →
    viewMsgRecv p v = some trv →
    ∃ ts, viewMsgSent p v = some ts ∧ ts < trv
  /-- Fever VC formation rule for correct leader `leadFn (v / k)`. -/
  hvc_form : ∀ v (S : Finset (Fin P.n)) (τ : ℝ),
    P.IsInitial v → leadFn (v / P.k) ∉ byzantine → P.t + 1 ≤ S.card →
    (∀ q ∈ S, ∃ trv, viewMsgRecv q v = some trv ∧ trv ≤ τ) →
    ∃ ts, vcSent v = some ts ∧ ts ≤ τ
  /-- Soundness of honest-leader VC broadcasts under `leadFn`. -/
  hvc_broadcast : ∀ v ts, leadFn (v / P.k) ∉ byzantine → vcSent v = some ts →
    (∃ S : Finset (Fin P.n), P.t + 1 ≤ S.card ∧
      ∀ q ∈ S, ∃ trv, viewMsgRecv q v = some trv ∧ trv ≤ ts) ∧
    (∀ q, q ∉ byzantine → ∃ r, vcRecv q v = some r ∧ r ≤ max gst ts + δ)
  /-- Cryptographic unforgeability of VCs. -/
  hvc_unforgeable : ∀ p v r, p ∉ byzantine → vcRecv p v = some r →
    ∃ S : Finset (Fin P.n), P.t + 1 ≤ S.card ∧
      ∀ q ∈ S, q ∉ byzantine → ∃ ts, 0 ≤ ts ∧ ts < r ∧ toRawTrace.view q ts = some v
  /-- Cryptographic unforgeability of QCs. -/
  hqc_unforgeable : ∀ p v r, p ∉ byzantine → qcRecv p v = some r →
    ∃ S : Finset (Fin P.n), P.n - P.t ≤ S.card ∧
      ∀ q ∈ S, q ∉ byzantine → ∃ ts, 0 ≤ ts ∧ ts < r ∧ toRawTrace.view q ts = some v
  /-- Honest-leader QC origin under `leadFn`. -/
  hqc_honest_origin : ∀ p v r, p ∉ byzantine → leadFn (v / P.k) ∉ byzantine →
    qcRecv p v = some r → ∃ tp, qcProd v = some tp ∧ tp ≤ r
  /-- Honest-leader QC production validity and partial-synchrony broadcast under `leadFn`. -/
  hqc_prod_valid : ∀ v tp, leadFn (v / P.k) ∉ byzantine → qcProd v = some tp →
    (∃ S : Finset (Fin P.n), P.n - P.t ≤ S.card ∧
      ∀ q ∈ S, q ∉ byzantine → ∃ ts, 0 ≤ ts ∧ ts < tp ∧ toRawTrace.view q ts = some v) ∧
    (∀ q, q ∉ byzantine → ∃ r, qcRecv q v = some r ∧ tp ≤ r ∧ r ≤ max gst tp + δ)
  /-- Underlying protocol view completion under `leadFn`. -/
  hview_completion : ∀ v (τ : ℝ) (Q : Finset (Fin P.n)),
    leadFn (v / P.k) ∉ byzantine → gst ≤ τ →
    P.n - P.t ≤ Q.card → (∀ q ∈ Q, q ∉ byzantine) →
    (∀ q ∈ Q, ∀ τ', τ ≤ τ' → τ' < τ + P.x * δ →
      (∀ r, qcRecv q v = some r → τ' < r) → toRawTrace.view q τ' = some v) →
    ∃ tp, qcProd v = some tp ∧ tp ≤ τ + P.x * δ ∧
      ∀ q, q ∉ byzantine → ∃ r, qcRecv q v = some r ∧ r ≤ τ + P.x * δ

namespace ScheduledFeverExecution

variable {P : FeverParams} {leadFn : ℕ → Fin P.n} (E : ScheduledFeverExecution P leadFn)

/-- Convenience accessor for `t(v)` (`firstReachTime`) on a `ScheduledFeverExecution`. -/
noncomputable def tView (v : ℕ) : ℝ := E.toRawTrace.firstReachTime E.hbyz v

theorem tView_nonneg (v : ℕ) : 0 ≤ E.tView v :=
  E.toRawTrace.firstReachTime_nonneg E.hbyz v

theorem tView_le {p : Fin P.n} (hp : p ∉ E.byzantine) (v : ℕ) :
    E.tView v ≤ E.toRawTrace.reachTime p v :=
  E.toRawTrace.firstReachTime_le E.hbyz hp v

theorem exists_correct_reachTime_eq_tView (v : ℕ) :
    ∃ p, p ∉ E.byzantine ∧ E.toRawTrace.reachTime p v = E.tView v :=
  E.toRawTrace.exists_correct_reachTime_eq E.hbyz v

theorem two_mul_δ_le_Γ : 2 * E.δ ≤ P.Γ :=
  le_trans (by linarith [E.hδ_le]) P.two_mul_Δ_le_Γ

theorem x_mul_δ_le_Γ : P.x * E.δ ≤ P.Γ := by
  have hx0 : 0 ≤ P.x := by linarith [P.hx]
  rw [P.Γ_eq]
  exact mul_le_mul_of_nonneg_left E.hδ_le hx0

theorem δ_lt_Γ : E.δ < P.Γ :=
  lt_of_le_of_lt E.hδ_le P.Δ_lt_Γ

private noncomputable def certTimestamps (τ : ℝ) : Finset ℝ :=
  let V := (E.nonZeno τ).choose
  let pairs := correctSet P E.byzantine ×ˢ Finset.range V
  let vcTs := pairs.biUnion fun pu =>
    match E.vcRecv pu.1 pu.2 with
    | some r => if r ≤ τ then {r} else ∅
    | none => ∅
  let qcTs := pairs.biUnion fun pu =>
    match E.qcRecv pu.1 pu.2 with
    | some r => if r ≤ τ then {r} else ∅
    | none => ∅
  vcTs ∪ qcTs

private theorem mem_certTimestamps_iff {τ r : ℝ} :
    r ∈ E.certTimestamps τ ↔
      r ≤ τ ∧ ∃ p, p ∉ E.byzantine ∧ ∃ u, E.vcRecv p u = some r ∨ E.qcRecv p u = some r := by
  classical
  unfold certTimestamps
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_product, mem_correctSet_iff,
    Finset.mem_range]
  constructor
  · rintro (⟨⟨p, u⟩, ⟨hp, _⟩, hr⟩ | ⟨⟨p, u⟩, ⟨hp, _⟩, hr⟩)
    · cases hvc : E.vcRecv p u with
      | none => simp [hvc] at hr
      | some r' =>
        simp only [hvc] at hr
        split_ifs at hr with hle
        · simp only [Finset.mem_singleton] at hr; subst hr; exact ⟨hle, p, hp, u, Or.inl hvc⟩
        · simp at hr
    · cases hqc : E.qcRecv p u with
      | none => simp [hqc] at hr
      | some r' =>
        simp only [hqc] at hr
        split_ifs at hr with hle
        · simp only [Finset.mem_singleton] at hr; subst hr; exact ⟨hle, p, hp, u, Or.inr hqc⟩
        · simp at hr
  · rintro ⟨hle, p, hp, u, hvc | hqc⟩
    · left
      have hspec := (E.nonZeno τ).choose_spec
      have hu : u < (E.nonZeno τ).choose := by
        by_contra hge
        exact absurd (hspec.1 p u (Nat.le_of_not_lt hge) r hvc) (not_lt.mpr hle)
      refine ⟨⟨p, u⟩, ⟨hp, hu⟩, ?_⟩; simp [hvc, hle]
    · right
      have hspec := (E.nonZeno τ).choose_spec
      have hu : u < (E.nonZeno τ).choose := by
        by_contra hge
        exact absurd (hspec.2.1 p u (Nat.le_of_not_lt hge) r hqc) (not_lt.mpr hle)
      refine ⟨⟨p, u⟩, ⟨hp, hu⟩, ?_⟩; simp [hqc, hle]

private theorem card_certTimestamps_lt {τ ts r : ℝ}
    (hts : ts < r) (hr : r ≤ τ) (hmem : r ∈ E.certTimestamps τ) :
    (E.certTimestamps ts).card < (E.certTimestamps τ).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro x hx; rw [mem_certTimestamps_iff] at hx ⊢
    exact ⟨le_trans hx.1 (le_trans (le_of_lt hts) hr), hx.2⟩
  · intro heq; have : r ∈ E.certTimestamps ts := heq ▸ hmem
    rw [mem_certTimestamps_iff] at this; linarith

private theorem lemma1_aux : ∀ m : ℕ, ∀ τ : ℝ, 0 ≤ τ →
    (E.certTimestamps τ).card = m →
    PartialClockSync P E.byzantine P.Γ (fun p => E.toRawTrace.clock p τ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro τ hτ hcard
    rw [partialClockSync_iff]
    intro p hp
    rcases E.toRawTrace.clock_attained p τ with hinit | ⟨u, r, hvc, hr, hclk⟩ |
        ⟨u, r, hqc, hr, hclk⟩
    · refine le_trans (partialClockSync_iff.mp E.hinit_sync p hp) (Finset.card_le_card ?_)
      intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨hq.1, by have := E.toRawTrace.initClock_add_le_clock q τ; linarith⟩
    · obtain ⟨S, hScard, hSsign⟩ := E.hvc_unforgeable p u r hp hvc
      obtain ⟨p', hp'S, hp'corr⟩ := exists_correct_mem_of_card_ge E.hbyz hScard
      obtain ⟨ts, hts0, hts_lt, hp'view⟩ := hSsign p' hp'S hp'corr
      have hr_mem : r ∈ E.certTimestamps τ :=
        (E.mem_certTimestamps_iff).mpr ⟨hr, p, hp, u, Or.inl hvc⟩
      have hlt_card : (E.certTimestamps ts).card < m := by
        rw [← hcard]; exact E.card_certTimestamps_lt hts_lt hr hr_mem
      have hsync_ts := partialClockSync_iff.mp (ih _ hlt_card ts hts0 rfl) p' hp'corr
      refine le_trans hsync_ts (Finset.card_le_card ?_)
      intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      have hp'clk := E.toRawTrace.view_eq_some_clock_ge hp'view
      have hqmono := E.toRawTrace.clock_mono_add q (le_trans (le_of_lt hts_lt) hr)
      exact ⟨hq.1, by linarith⟩
    · obtain ⟨S, hScard, hSsign⟩ := E.hqc_unforgeable p u r hp hqc
      refine le_trans (card_correct_quorum_ge E.hbyz hScard) (Finset.card_le_card ?_)
      intro q hq; simp only [Finset.mem_sdiff] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨ts, _, hts_lt, hqview⟩ := hSsign q hq.1 hq.2
      have hqclk := E.toRawTrace.view_eq_some_clock_ge hqview
      have hqmono := E.toRawTrace.clock_mono_add q (le_trans (le_of_lt hts_lt) hr)
      have hsucc := P.viewClock_succ u
      exact ⟨hq.2, by linarith⟩

/-- Lemma 1 for `ScheduledFeverExecution`. -/
theorem lemma1_partial_clock_sync {τ : ℝ} (hτ : 0 ≤ τ) :
    PartialClockSync P E.byzantine P.Γ (fun p => E.toRawTrace.clock p τ) :=
  E.lemma1_aux (E.certTimestamps τ).card τ hτ rfl

theorem view_lt_of_lt_tView {v : ℕ} {p : Fin P.n} {τ : ℝ}
    (hp : p ∉ E.byzantine) (hτ0 : 0 ≤ τ) (hlt : τ < E.tView v) :
    E.toRawTrace.clock p τ < P.viewClock v ∧
    ∀ w, E.toRawTrace.view p τ = some w → w < v := by
  have hltp : τ < E.toRawTrace.reachTime p v := lt_of_lt_of_le hlt (E.tView_le hp v)
  have hclk := E.toRawTrace.clock_lt_viewClock_of_lt_reachTime hτ0 hltp
  refine ⟨hclk, fun w hw => ?_⟩
  by_contra hge; push Not at hge
  have := P.viewClock_le_iff.mpr hge
  have := E.toRawTrace.view_eq_some_clock_ge hw
  linarith

theorem lemma2_clock_le {v : ℕ} {p : Fin P.n} (hp : p ∉ E.byzantine) :
    E.toRawTrace.clock p (E.tView v) ≤ P.viewClock v := by
  by_contra hgt; push Not at hgt
  set τ := E.tView v
  rcases E.toRawTrace.clock_attained p τ with hinit | ⟨u, r, hvc, hr, hclk⟩ |
      ⟨u, r, hqc, hr, hclk⟩
  · have hinit_le := E.hinit_le p hp
    set τ' := P.viewClock v - E.initClock p
    have hτ'lt : τ' < τ := by linarith
    have hreach : E.toRawTrace.reachTime p v ≤ τ' :=
      E.toRawTrace.reachTime_le_of_clock_ge (by linarith [P.viewClock_nonneg v])
        (by have := E.toRawTrace.initClock_add_le_clock p τ'; linarith)
    have := E.tView_le hp v; linarith
  · by_cases huv : v ≤ u
    · obtain ⟨S, hScard, hSsign⟩ := E.hvc_unforgeable p u r hp hvc
      obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hScard
      obtain ⟨ts, hts0, hts_lt, hqview⟩ := hSsign q hqS hqcorr
      have hclk_q :=
        le_trans (P.viewClock_le_iff.mpr huv) (E.toRawTrace.view_eq_some_clock_ge hqview)
      have := E.toRawTrace.reachTime_le_of_clock_ge hts0 hclk_q
      have := E.tView_le hqcorr v; linarith
    · push Not at huv
      have hr0 := (E.hvcRecv_valid p u r hvc).1
      have hcu := P.viewClock_lt_iff.mpr huv
      set τ' := r + (P.viewClock v - P.viewClock u)
      have hr_le_τ' : r ≤ τ' := by linarith
      have hτ'lt : τ' < τ := by linarith
      have hreach : E.toRawTrace.reachTime p v ≤ τ' :=
        E.toRawTrace.reachTime_le_of_clock_ge (by linarith)
          (by have := E.toRawTrace.vc_le_clock hvc hr_le_τ'; linarith)
      have := E.tView_le hp v; linarith
  · by_cases huv : v ≤ u
    · obtain ⟨S, hScard, hSsign⟩ := E.hqc_unforgeable p u r hp hqc
      have hSc := card_correct_quorum_ge E.hbyz hScard
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (S \ E.byzantine).card)
      simp only [Finset.mem_sdiff] at hq
      obtain ⟨ts, hts0, hts_lt, hqview⟩ := hSsign q hq.1 hq.2
      have hclk_q :=
        le_trans (P.viewClock_le_iff.mpr huv) (E.toRawTrace.view_eq_some_clock_ge hqview)
      have := E.toRawTrace.reachTime_le_of_clock_ge hts0 hclk_q
      have := E.tView_le hq.2 v; linarith
    · push Not at huv
      have hr0 := E.hqcRecv_nonneg p u r hqc
      have hcu := P.viewClock_le_iff.mpr (by omega : u + 1 ≤ v)
      set τ' := r + (P.viewClock v - P.viewClock (u + 1))
      have hr_le_τ' : r ≤ τ' := by linarith
      have hτ'lt : τ' < τ := by linarith
      have hreach : E.toRawTrace.reachTime p v ≤ τ' :=
        E.toRawTrace.reachTime_le_of_clock_ge (by linarith)
          (by have := E.toRawTrace.qc_le_clock hqc hr_le_τ'; linarith)
      have := E.tView_le hp v; linarith

theorem lemma2_no_higher_view {v : ℕ} {p : Fin P.n} {w : ℕ}
    (hp : p ∉ E.byzantine) (hw : E.toRawTrace.view p (E.tView v) = some w) : w ≤ v := by
  refine E.toRawTrace.view_le_of_bounds hw
    (fun u _ hcu => P.viewClock_le_iff.mp (le_trans hcu (E.lemma2_clock_le hp))) ?_
  intro u r hqc hr
  by_contra hgt; push Not at hgt
  obtain ⟨S, hScard, hSsign⟩ := E.hqc_unforgeable p u r hp hqc
  have hSc := card_correct_quorum_ge E.hbyz hScard
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (S \ E.byzantine).card)
  simp only [Finset.mem_sdiff] at hq
  obtain ⟨ts, hts0, hts_lt, hqview⟩ := hSsign q hq.1 hq.2
  have hclk_q := le_trans (P.viewClock_le_iff.mpr (by omega : v ≤ u))
    (E.toRawTrace.view_eq_some_clock_ge hqview)
  have := E.toRawTrace.reachTime_le_of_clock_ge hts0 hclk_q
  have := E.tView_le hq.2 v; linarith

theorem lemma2_exists_enter {v : ℕ} (hv : P.IsInitial v) :
    ∃ p, p ∉ E.byzantine ∧ E.toRawTrace.view p (E.tView v) = some v ∧
      E.toRawTrace.clock p (E.tView v) = P.viewClock v := by
  obtain ⟨p, hp, hreach⟩ := E.exists_correct_reachTime_eq_tView v
  have hge : P.viewClock v ≤ E.toRawTrace.clock p (E.tView v) := by
    rw [← hreach]; exact E.toRawTrace.viewClock_le_clock_reachTime p v
  have hle := E.lemma2_clock_le (v := v) hp
  obtain ⟨w, hw, hvw⟩ := E.toRawTrace.le_view_of_isInitial_clock_le hv hge
  have heq := le_antisymm (E.lemma2_no_higher_view hp hw) hvw
  rw [heq] at hw
  exact ⟨p, hp, hw, le_antisymm hle hge⟩

theorem viewMsgSent_of_view_eq_some {v : ℕ} (hv : P.IsInitial v) {p : Fin P.n} {τ : ℝ}
    (hp : p ∉ E.byzantine) (hτ0 : 0 ≤ τ) (hpv : E.toRawTrace.view p τ = some v) :
    E.viewMsgSent p v = some (E.toRawTrace.reachTime p v) ∧ E.toRawTrace.reachTime p v ≤ τ := by
  have hle := E.toRawTrace.reachTime_le_of_clock_ge hτ0 (E.toRawTrace.view_eq_some_clock_ge hpv)
  have hge_clk := E.toRawTrace.viewClock_le_clock_reachTime p v
  obtain ⟨w, hw, hvw⟩ := E.toRawTrace.le_view_of_isInitial_clock_le hv hge_clk
  have heq := le_antisymm (E.toRawTrace.view_mono hle hw hpv) hvw
  rw [heq] at hw
  exact ⟨(E.hviewMsg_rule p v (E.toRawTrace.reachTime p v) hp).mpr ⟨hv, rfl, hw⟩, hle⟩

theorem qc_epoch_sequential {v j : ℕ} (hv : P.IsInitial v) (hj0 : 0 < j) (hjk : j < P.k)
    {p : Fin P.n} {r : ℝ} (hp : p ∉ E.byzantine) (hqc : E.qcRecv p (v + j) = some r) :
    ∃ q r', q ∉ E.byzantine ∧ E.qcRecv q (v + j - 1) = some r' ∧ r' < r := by
  obtain ⟨S, hScard, hSsign⟩ := E.hqc_unforgeable p (v + j) r hp hqc
  have hSc := card_correct_quorum_ge E.hbyz hScard
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (S \ E.byzantine).card)
  simp only [Finset.mem_sdiff] at hq
  obtain ⟨ts, _, hts_lt, hqview⟩ := hSsign q hq.1 hq.2
  have hnotInit := P.not_isInitial_add hv hj0 hjk
  rcases E.toRawTrace.view_eq_some_cases hqview with ⟨hi, _⟩ | ⟨u, r', heq, hqc', hr'⟩
  · exact absurd hi hnotInit
  · have hu : u = v + j - 1 := by omega
    subst hu; exact ⟨q, r', hq.2, hqc', lt_of_le_of_lt hr' hts_lt⟩

theorem firstQCTime_epoch_lt {v j₁ j₂ : ℕ} (hv : P.IsInitial v)
    (hj12 : j₁ < j₂) (hj2k : j₂ < P.k) (h2 : E.toRawTrace.HasCorrectQC (v + j₂)) :
    ∃ h1 : E.toRawTrace.HasCorrectQC (v + j₁),
      E.toRawTrace.firstQCTime h1 < E.toRawTrace.firstQCTime h2 := by
  induction j₂ with
  | zero => omega
  | succ m ih =>
    obtain ⟨p, hp, hqc⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime h2
    obtain ⟨q, r', hq, hqcm, hr'lt⟩ := E.qc_epoch_sequential hv (Nat.succ_pos m) hj2k hp hqc
    have hqcm' : E.qcRecv q (v + m) = some r' := by
      have : v + (m + 1) - 1 = v + m := by omega
      rwa [this] at hqcm
    have hm := E.toRawTrace.hasCorrectQC_of_qcRecv hq hqcm'
    have hsm_lt := lt_of_le_of_lt (E.toRawTrace.firstQCTime_le hm hq hqcm') hr'lt
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj12) with hlt | rfl
    · obtain ⟨h1, hs1_lt⟩ := ih hlt (by omega) hm
      exact ⟨h1, lt_trans hs1_lt hsm_lt⟩
    · exact ⟨hm, hsm_lt⟩

theorem lemma3_next_initial_view_time {v : ℕ} (hv : P.IsInitial v) :
    E.tView (v + P.k) ≤ E.tView v + (P.k : ℝ) * P.Γ ∧
    (∀ j < P.k, ∀ hj : E.toRawTrace.HasCorrectQC (v + j),
      E.tView (v + P.k) ≤ E.toRawTrace.firstQCTime hj + ((P.k - 1 - j : ℕ) : ℝ) * P.Γ) ∧
    (E.tView (v + P.k) = E.tView v + (P.k : ℝ) * P.Γ ∨
      ∃ j < P.k, ∃ hj : E.toRawTrace.HasCorrectQC (v + j),
        E.tView (v + P.k) = E.toRawTrace.firstQCTime hj + ((P.k - 1 - j : ℕ) : ℝ) * P.Γ) := by
  have hle_base : E.tView (v + P.k) ≤ E.tView v + (P.k : ℝ) * P.Γ := by
    obtain ⟨p, hp, _, hpclk⟩ := E.lemma2_exists_enter hv
    have hdiff0 := mul_nonneg (Nat.cast_nonneg P.k) (le_of_lt P.hΓ_pos)
    have hmono := E.toRawTrace.clock_mono_add p (show E.tView v ≤ E.tView v + (P.k : ℝ) * P.Γ by
      linarith)
    have hclk_ge : P.viewClock (v + P.k) ≤ E.toRawTrace.clock p (E.tView v + (P.k : ℝ) * P.Γ) := by
      rw [P.viewClock_add]; linarith
    exact le_trans (E.tView_le hp (v + P.k))
      (E.toRawTrace.reachTime_le_of_clock_ge (by linarith [E.tView_nonneg v]) hclk_ge)
  have hle_qc : ∀ j < P.k, ∀ hj : E.toRawTrace.HasCorrectQC (v + j),
      E.tView (v + P.k) ≤ E.toRawTrace.firstQCTime hj + ((P.k - 1 - j : ℕ) : ℝ) * P.Γ := by
    intro j hjlt hj
    obtain ⟨p, hp, hqc⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime hj
    set s := E.toRawTrace.firstQCTime hj
    set τ := s + ((P.k - 1 - j : ℕ) : ℝ) * P.Γ
    have hs0 := E.hqcRecv_nonneg p (v + j) s hqc
    have hdiff0 := mul_nonneg (Nat.cast_nonneg (P.k - 1 - j)) (le_of_lt P.hΓ_pos)
    have hclk := E.toRawTrace.qc_le_clock hqc (show s ≤ τ by linarith)
    have hvc_eq : P.viewClock (v + P.k) =
        P.viewClock (v + j + 1) + ((P.k - 1 - j : ℕ) : ℝ) * P.Γ := by
      rw [show v + P.k = (v + j + 1) + (P.k - 1 - j) by omega, P.viewClock_add]
    exact le_trans (E.tView_le hp (v + P.k))
      (E.toRawTrace.reachTime_le_of_clock_ge (by linarith) (by dsimp only [τ] at hclk ⊢; linarith))
  refine ⟨hle_base, hle_qc, ?_⟩
  obtain ⟨p, hp, _, hpclk⟩ := E.lemma2_exists_enter (P.isInitial_add_k hv)
  set τk := E.tView (v + P.k)
  rcases E.toRawTrace.clock_attained p τk with hinit | ⟨u, r, hvc, hr, hclk⟩ |
      ⟨u, r, hqc, hr, hclk⟩
  · left
    have := E.toRawTrace.initClock_add_le_clock p (E.tView v)
    have := E.lemma2_clock_le (v := v) hp
    have := P.viewClock_add v P.k; linarith
  · left
    have huInit := (E.hvcRecv_valid p u r hvc).2
    have hult : u < v + P.k := by
      by_contra hge; push Not at hge
      obtain ⟨S, hScard, hSsign⟩ := E.hvc_unforgeable p u r hp hvc
      obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hScard
      obtain ⟨ts, hts0, hts_lt, hqview⟩ := hSsign q hqS hqcorr
      have hclk_q := le_trans (P.viewClock_le_iff.mpr hge)
        (E.toRawTrace.view_eq_some_clock_ge hqview)
      have := E.toRawTrace.reachTime_le_of_clock_ge hts0 hclk_q
      have := E.tView_le hqcorr (v + P.k); linarith
    have hcu := P.viewClock_le_iff.mpr (P.le_of_isInitial_lt_add_k hv huInit hult)
    have := P.viewClock_add v P.k
    rcases le_or_gt r (E.tView v) with hrv | hrv
    · have := E.toRawTrace.vc_le_clock hvc hrv
      have := E.lemma2_clock_le (v := v) hp; linarith
    · linarith
  · have hult : u < v + P.k := by
      by_contra hge; push Not at hge
      obtain ⟨S, hScard, hSsign⟩ := E.hqc_unforgeable p u r hp hqc
      have hSc := card_correct_quorum_ge E.hbyz hScard
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (S \ E.byzantine).card)
      simp only [Finset.mem_sdiff] at hq
      obtain ⟨ts, hts0, hts_lt, hqview⟩ := hSsign q hq.1 hq.2
      have hclk_q := le_trans (P.viewClock_le_iff.mpr hge)
        (E.toRawTrace.view_eq_some_clock_ge hqview)
      have := E.toRawTrace.reachTime_le_of_clock_ge hts0 hclk_q
      have := E.tView_le hq.2 (v + P.k); linarith
    by_cases huv : u < v
    · left
      have hcu := P.viewClock_le_iff.mpr (by omega : u + 1 ≤ v)
      have := P.viewClock_add v P.k
      rcases le_or_gt r (E.tView v) with hrv | hrv
      · have := E.toRawTrace.qc_le_clock hqc hrv
        have := E.lemma2_clock_le (v := v) hp; linarith
      · linarith
    · right; push Not at huv
      set j := u - v
      have hjk : j < P.k := by omega
      have hu_eq : v + j = u := by omega
      have hqc' : E.qcRecv p (v + j) = some r := by rwa [hu_eq]
      have hj := E.toRawTrace.hasCorrectQC_of_qcRecv hp hqc'
      have hs_le := E.toRawTrace.firstQCTime_le hj hp hqc'
      have hvc_eq : P.viewClock (v + P.k) =
          P.viewClock (u + 1) + ((P.k - 1 - j : ℕ) : ℝ) * P.Γ := by
        rw [show v + P.k = (u + 1) + (P.k - 1 - j) by omega, P.viewClock_add]
      exact ⟨j, hjk, hj, le_antisymm (hle_qc j hjk hj) (by linarith)⟩

private theorem exists_qcRecv_of_view_gt_lt_add_k {v w : ℕ} (hv : P.IsInitial v)
    {q : Fin P.n} {τ : ℝ} (hw : E.toRawTrace.view q τ = some w)
    (hvw : v < w) (hwk : w < v + P.k) :
    ∃ u r, v ≤ u ∧ u + 1 = w ∧ E.qcRecv q u = some r ∧ r ≤ τ := by
  have hnotInit : ¬ P.IsInitial w := by
    rw [show w = v + (w - v) by omega]
    exact P.not_isInitial_add hv (by omega) (by omega)
  rcases E.toRawTrace.view_eq_some_cases hw with ⟨hi, _⟩ | ⟨u, r, heq, hqcu, hr⟩
  · exact absurd hi hnotInit
  · exact ⟨u, r, by omega, heq.symm, hqcu, hr⟩

theorem initial_view_msgs_by {v : ℕ} (hv : P.IsInitial v) :
    ∃ S : Finset (Fin P.n), P.t + 1 ≤ S.card ∧
      ∀ q ∈ S, q ∉ E.byzantine ∧
        ∃ ts, E.viewMsgSent q v = some ts ∧ ts ≤ E.tView v + P.Γ := by
  by_cases hqc : ∃ p, p ∉ E.byzantine ∧ ∃ r, E.qcRecv p v = some r ∧ r ≤ E.tView v + P.Γ
  · rcases hqc with ⟨p, hp, r, hqcp, hr⟩
    obtain ⟨S, hScard, hSsign⟩ := E.hqc_unforgeable p v r hp hqcp
    refine ⟨S \ E.byzantine, card_correct_quorum_ge E.hbyz hScard, fun q hq => ?_⟩
    simp only [Finset.mem_sdiff] at hq
    obtain ⟨ts, hts0, hts_lt, hqview⟩ := hSsign q hq.1 hq.2
    obtain ⟨hmsg, hr_le⟩ := E.viewMsgSent_of_view_eq_some hv hq.2 hts0 hqview
    exact ⟨hq.2, E.toRawTrace.reachTime q v, hmsg, by linarith⟩
  · push Not at hqc
    obtain ⟨p₀, hp₀, _, hp₀clk⟩ := E.lemma2_exists_enter hv
    have hsync := partialClockSync_iff.mp (E.lemma1_partial_clock_sync (E.tView_nonneg v)) p₀ hp₀
    set S := Finset.univ.filter fun q =>
      q ∉ E.byzantine ∧ E.toRawTrace.clock p₀ (E.tView v) - P.Γ ≤ E.toRawTrace.clock q (E.tView v)
    refine ⟨S, hsync, fun q hq => ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hτ0 : 0 ≤ E.tView v + P.Γ := by linarith [E.tView_nonneg v, P.hΓ_pos]
    have hclk_q : P.viewClock v ≤ E.toRawTrace.clock q (E.tView v + P.Γ) := by
      have := E.toRawTrace.clock_mono_add q
        (show E.tView v ≤ E.tView v + P.Γ by linarith [P.hΓ_pos])
      linarith
    have hreach_le := E.toRawTrace.reachTime_le_of_clock_ge hτ0 hclk_q
    refine ⟨hq.1, E.toRawTrace.reachTime q v, ?_, hreach_le⟩
    obtain ⟨w, hw, hvw⟩ := E.toRawTrace.le_view_of_isInitial_clock_le hv
      (E.toRawTrace.viewClock_le_clock_reachTime q v)
    have hw_eq : w = v := by
      by_contra hne
      by_cases hwk : w < v + P.k
      · obtain ⟨u, r, huv, heq_uw, hqcu, hr⟩ :=
          E.exists_qcRecv_of_view_gt_lt_add_k hv hw (by omega) hwk
        have hr_le := le_trans hr hreach_le
        rcases eq_or_lt_of_le huv with rfl | hult
        · exact absurd hr_le (not_le.mpr (hqc q hq.1 r hqcu))
        · set j := u - v
          have hjpos : 0 < j := by dsimp only [j]; omega
          have hjk : j < P.k := by dsimp only [j]; omega
          have hqcu' : E.qcRecv q (v + j) = some r := by rwa [show v + j = u by omega]
          have hj := E.toRawTrace.hasCorrectQC_of_qcRecv hq.1 hqcu'
          obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hv hjpos hjk hj
          obtain ⟨q₀, hq₀, hqc₀⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime h0
          have hsj_le := E.toRawTrace.firstQCTime_le hj hq.1 hqcu'
          exact absurd (by linarith : E.toRawTrace.firstQCTime h0 ≤ E.tView v + P.Γ)
            (not_le.mpr (hqc q₀ hq₀ _ hqc₀))
      · push Not at hwk
        have hclk_k := le_trans (P.viewClock_le_iff.mpr hwk) (E.toRawTrace.view_eq_some_clock_ge hw)
        have hreach_k := le_trans (E.tView_le hq.1 (v + P.k))
          (E.toRawTrace.reachTime_le_of_clock_ge (E.toRawTrace.reachTime_nonneg q v) hclk_k)
        have htk_le := le_trans hreach_k hreach_le
        obtain ⟨_, _, hcase⟩ := E.lemma3_next_initial_view_time hv
        rcases hcase with hbase | ⟨j, hjk, hj, hjeq⟩
        · have hk3 : (3 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk
          nlinarith [P.hΓ_pos]
        · have hdiff0 := mul_nonneg (Nat.cast_nonneg (P.k - 1 - j)) (le_of_lt P.hΓ_pos)
          have hsj_le : E.toRawTrace.firstQCTime hj ≤ E.tView v + P.Γ := by linarith
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · obtain ⟨q₀, hq₀, hqc₀⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime hj
            exact absurd hsj_le (not_le.mpr (hqc q₀ hq₀ _ hqc₀))
          · obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hv hjpos hjk hj
            obtain ⟨q₀, hq₀, hqc₀⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime h0
            exact absurd (by linarith : E.toRawTrace.firstQCTime h0 ≤ E.tView v + P.Γ)
              (not_le.mpr (hqc q₀ hq₀ _ hqc₀))
    rw [hw_eq] at hw
    exact (E.hviewMsg_rule q v (E.toRawTrace.reachTime q v) hq.1).mpr ⟨hv, rfl, hw⟩

theorem initial_view_vc_sent_by {v : ℕ} (hv : P.IsInitial v)
    (hlead : leadFn (v / P.k) ∉ E.byzantine) :
    ∃ ts, E.vcSent v = some ts ∧ ts ≤ max E.gst (E.tView v + P.Γ) + E.δ := by
  obtain ⟨S, hScard, hSmsgs⟩ := E.initial_view_msgs_by hv
  refine E.hvc_form v S (max E.gst (E.tView v + P.Γ) + E.δ) hv hlead hScard ?_
  intro q hq
  obtain ⟨hqcorr, ts, hsent, hts_le⟩ := hSmsgs q hq
  obtain ⟨trv, hrecv, _, htrv_le⟩ := E.hviewMsg_delivery q v ts hqcorr hlead hsent
  exact ⟨trv, hrecv, le_trans htrv_le (by
    have := max_le_max_left E.gst hts_le; linarith)⟩

/-- Pre-GST VC broadcast lemma for `ScheduledFeverExecution`. -/
theorem pre_gst_vc_sent {u : ℕ} (hu : P.IsInitial u) (hlead : leadFn (u / P.k) ∉ E.byzantine)
    (huk : E.tView (u + P.k) ≤ E.gst) :
    ∃ ts, E.vcSent u = some ts ∧ ts ≤ E.gst + E.δ := by
  obtain ⟨_, _, hcase⟩ := E.lemma3_next_initial_view_time hu
  rcases hcase with hbase | ⟨j, hjk, hj, hjeq⟩
  · obtain ⟨ts, hvc, hts_le⟩ := E.initial_view_vc_sent_by hu hlead
    have hk3 : (3 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk
    have htuΓ_le : E.tView u + P.Γ ≤ E.gst := by nlinarith [P.hΓ_pos]
    rw [max_eq_left htuΓ_le] at hts_le
    exact ⟨ts, hvc, hts_le⟩
  · have hsj_le : E.toRawTrace.firstQCTime hj ≤ E.gst := by
      have hdiff0 := mul_nonneg (Nat.cast_nonneg (P.k - 1 - j)) (le_of_lt P.hΓ_pos)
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
    have hmax : max E.gst (E.toRawTrace.reachTime q u) = E.gst := max_eq_left (by linarith)
    rw [hmax] at htrv_le
    exact ⟨trv, hrecv, htrv_le⟩

/-- Honest-leader QC production for a post-GST initial view `v` (`j = 0`): if `leadFn (v / P.k)`
is correct and `GST ≤ t(v)`, then `leadFn (v / P.k)` produces a QC for `v` at some time `tp` with
`GST < tp ≤ t(v + k)` (and `t(v) < tp ≤ t(v) + k * Γ`). -/
theorem honest_epoch_qc_prod {v : ℕ} (hv : P.IsInitial v)
    (hlead : leadFn (v / P.k) ∉ E.byzantine) (hgst : E.gst ≤ E.tView v) :
    ∃ tp, E.qcProd v = some tp ∧ E.tView v < tp ∧ tp ≤ E.tView (v + P.k) := by
  have hs0_le_tvk : ∀ h0 : E.toRawTrace.HasCorrectQC v,
      E.toRawTrace.firstQCTime h0 ≤ E.tView v + (P.k : ℝ) * P.Γ →
      E.toRawTrace.firstQCTime h0 ≤ E.tView (v + P.k) := by
    intro h0 hbase
    obtain ⟨_, _, hcase⟩ := E.lemma3_next_initial_view_time hv
    rcases hcase with h0eq | ⟨i, hik, hi, hieq⟩
    · linarith
    · rw [hieq]
      have hdiff0 := mul_nonneg (Nat.cast_nonneg (P.k - 1 - i)) (le_of_lt P.hΓ_pos)
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · have heq : E.toRawTrace.firstQCTime h0 = E.toRawTrace.firstQCTime hi := rfl
        linarith
      · obtain ⟨h0', hs0_lt⟩ := E.firstQCTime_epoch_lt hv hipos hik hi
        have heq : E.toRawTrace.firstQCTime h0 = E.toRawTrace.firstQCTime h0' := rfl
        linarith
  have htp_gt_tv : ∀ tp, E.qcProd v = some tp → E.tView v < tp := by
    intro tp hprod
    obtain ⟨⟨S, hSc, hSsign⟩, _⟩ := E.hqc_prod_valid v tp hlead hprod
    obtain ⟨q, hq⟩ := Finset.card_pos.mp
      (by have := card_correct_quorum_ge E.hbyz hSc; omega : 0 < (S \ E.byzantine).card)
    simp only [Finset.mem_sdiff] at hq
    obtain ⟨ts, hts0, hts_lt, hqview⟩ := hSsign q hq.1 hq.2
    have := E.tView_le hq.2 v
    have := E.toRawTrace.reachTime_le_of_clock_ge hts0 (E.toRawTrace.view_eq_some_clock_ge hqview)
    linarith
  obtain ⟨ts_vc, hvcSent, hts_le⟩ := E.initial_view_vc_sent_by hv hlead
  rw [max_eq_right (by linarith [P.hΓ_pos])] at hts_le
  set τ₀ := E.tView v + P.Γ + 2 * E.δ
  have hτ₀_gst : E.gst ≤ τ₀ := by linarith [P.hΓ_pos, E.hδ_pos]
  have hτ₀_bound : τ₀ + P.x * E.δ ≤ E.tView v + (P.k : ℝ) * P.Γ := by
    have hk3 : (3 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk
    have hxδ := E.x_mul_δ_le_Γ
    have h2δ := E.two_mul_δ_le_Γ
    nlinarith [P.hΓ_pos]
  have hτ₀_view : ∀ q, q ∉ E.byzantine → ∃ w, E.toRawTrace.view q τ₀ = some w ∧ v ≤ w := by
    intro q hq
    obtain ⟨_, hrcvs⟩ := E.hvc_broadcast v ts_vc hlead hvcSent
    obtain ⟨r, hvcq, hr_le⟩ := hrcvs q hq
    have hmaxts : max E.gst ts_vc ≤ E.tView v + P.Γ + E.δ :=
      max_le (by linarith [P.hΓ_pos, E.hδ_pos]) hts_le
    have hclk := E.toRawTrace.vc_le_clock hvcq (show r ≤ τ₀ by linarith)
    exact E.toRawTrace.le_view_of_isInitial_clock_le hv (by linarith)
  by_cases hseen : ∃ h0 : E.toRawTrace.HasCorrectQC v,
      E.toRawTrace.firstQCTime h0 < τ₀ + P.x * E.δ
  · obtain ⟨h0, hs0_lt⟩ := hseen
    obtain ⟨p, hp, hqcp⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime h0
    obtain ⟨tp, hprod, htp_le⟩ := E.hqc_honest_origin p v _ hp hlead hqcp
    exact ⟨tp, hprod, htp_gt_tv tp hprod,
      le_trans htp_le (hs0_le_tvk h0 (le_of_lt (lt_of_lt_of_le hs0_lt hτ₀_bound)))⟩
  · push Not at hseen
    have hstay : ∀ q ∈ correctSet P E.byzantine, ∀ τ', τ₀ ≤ τ' → τ' < τ₀ + P.x * E.δ →
        (∀ r, E.qcRecv q v = some r → τ' < r) → E.toRawTrace.view q τ' = some v := by
      intro q hq τ' hτ'_lo hτ'_hi _
      rw [mem_correctSet_iff] at hq
      obtain ⟨w₀, hw₀, hvw₀⟩ := hτ₀_view q hq
      obtain ⟨w, hw, hw₀w⟩ := E.toRawTrace.view_isSome_of_le hτ'_lo hw₀
      have hvw : v ≤ w := le_trans hvw₀ hw₀w
      have hw_eq : w = v := by
        by_contra hne
        by_cases hwk : w < v + P.k
        · obtain ⟨u, r, huv, heq_uw, hqcu, hr⟩ :=
            E.exists_qcRecv_of_view_gt_lt_add_k hv hw (by omega) hwk
          rcases eq_or_lt_of_le huv with rfl | hult
          · have h0 := E.toRawTrace.hasCorrectQC_of_qcRecv hq hqcu
            have hs0 := E.toRawTrace.firstQCTime_le h0 hq hqcu
            linarith [hseen h0]
          · set j := u - v
            have hjpos : 0 < j := by dsimp only [j]; omega
            have hjk : j < P.k := by dsimp only [j]; omega
            have hqcu' : E.qcRecv q (v + j) = some r := by rwa [show v + j = u by omega]
            have hj := E.toRawTrace.hasCorrectQC_of_qcRecv hq hqcu'
            obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hv hjpos hjk hj
            have hsj := E.toRawTrace.firstQCTime_le hj hq hqcu'
            linarith [hseen h0]
        · push Not at hwk
          have hclk_k :=
            le_trans (P.viewClock_le_iff.mpr hwk) (E.toRawTrace.view_eq_some_clock_ge hw)
          have hreach_k := le_trans (E.tView_le hq (v + P.k))
            (E.toRawTrace.reachTime_le_of_clock_ge (by linarith [E.hgst]) hclk_k)
          have htk_lt : E.tView (v + P.k) < E.tView v + (P.k : ℝ) * P.Γ := by linarith
          obtain ⟨_, _, hcase⟩ := E.lemma3_next_initial_view_time hv
          rcases hcase with h0eq | ⟨j, hjk, hj, hjeq⟩
          · linarith
          · have hdiff0 := mul_nonneg (Nat.cast_nonneg (P.k - 1 - j)) (le_of_lt P.hΓ_pos)
            rcases Nat.eq_zero_or_pos j with rfl | hjpos
            · linarith [hseen hj]
            · obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hv hjpos hjk hj
              linarith [hseen h0]
      rwa [hw_eq] at hw
    obtain ⟨tp, hprod, _, hrcvs⟩ := E.hview_completion v τ₀ (correctSet P E.byzantine)
      hlead hτ₀_gst (card_correctSet_ge E.hbyz) (fun _ hq => (mem_correctSet_iff.mp hq)) hstay
    obtain ⟨q₀, hq₀⟩ := correctSet_nonempty E.hbyz
    rw [mem_correctSet_iff] at hq₀
    obtain ⟨r₀, hqc₀, hr₀_le⟩ := hrcvs q₀ hq₀
    have h0 := E.toRawTrace.hasCorrectQC_of_qcRecv hq₀ hqc₀
    have hs0_le := le_trans (E.toRawTrace.firstQCTime_le h0 hq₀ hqc₀) hr₀_le
    obtain ⟨p₁, hp₁, hqcp₁⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime h0
    obtain ⟨tp', hprod', htp'_le⟩ := E.hqc_honest_origin p₁ v _ hp₁ hlead hqcp₁
    rw [hprod] at hprod'
    injection hprod' with htp_eq
    subst htp_eq
    exact ⟨tp, hprod, htp_gt_tv tp hprod,
      le_trans htp'_le (hs0_le_tvk h0 (le_trans hs0_le hτ₀_bound))⟩

theorem exists_max_clock_at_gst :
    ∃ p, p ∉ E.byzantine ∧
      (∀ q, q ∉ E.byzantine → E.toRawTrace.clock q E.gst ≤ E.toRawTrace.clock p E.gst) ∧
      ∃ v, E.toRawTrace.view p E.gst = some v := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (correctSet P E.byzantine)
    (fun q => E.toRawTrace.clock q E.gst) (correctSet_nonempty E.hbyz)
  rw [mem_correctSet_iff] at hp
  obtain ⟨p₀, hp₀, hinit0⟩ := E.hinit_zero
  have hclk0 : 0 ≤ E.toRawTrace.clock p₀ E.gst := by
    have := E.toRawTrace.initClock_add_le_clock p₀ E.gst; linarith [E.hgst]
  have hclkp := le_trans hclk0 (hmax p₀ (mem_correctSet_iff.mpr hp₀))
  obtain ⟨v, hv, _⟩ := E.toRawTrace.le_view_of_isInitial_clock_le P.isInitial_zero
    (by simpa [FeverParams.viewClock_zero] using hclkp)
  exact ⟨p, hp, fun q hq => hmax q (mem_correctSet_iff.mpr hq), v, hv⟩

theorem exists_post_gst_honest_qc_of
    (hfuture : ∀ e₀ : ℕ, ∃ e ≥ e₀, leadFn e ∉ E.byzantine) :
    ∃ v₁ tp, P.IsInitial v₁ ∧ leadFn (v₁ / P.k) ∉ E.byzantine ∧
      E.gst < E.tView v₁ ∧ E.qcProd v₁ = some tp ∧ E.gst < tp ∧ tp ≤ E.tView (v₁ + P.k) := by
  obtain ⟨p, hp, hmax, v, hpv⟩ := E.exists_max_clock_at_gst
  obtain ⟨e₁, he₁, he₁_corr⟩ := hfuture (v / P.k + 1)
  set v₁ := e₁ * P.k
  have hv₁_init : P.IsInitial v₁ := by rw [P.isInitial_iff_dvd]; exact dvd_mul_left P.k e₁
  have hlead₁ : leadFn (v₁ / P.k) ∉ E.byzantine := by
    rwa [Nat.mul_div_cancel _ P.hk_pos]
  have hgst_lt_tv₁ : E.gst < E.tView v₁ := by
    by_contra hle; push Not at hle
    obtain ⟨q, hq, hqv₁, _⟩ := E.lemma2_exists_enter hv₁_init
    have hclk_q := le_trans (E.toRawTrace.view_eq_some_clock_ge hqv₁)
      (E.toRawTrace.clock_mono q hle)
    have hclk_p := hmax q hq
    have hclk_lt := E.toRawTrace.view_eq_some_clock_lt_nextInit hpv
    have hv₁_ge : P.nextInitView v ≤ v₁ := by
      rw [P.nextInitView_eq]; exact Nat.mul_le_mul_right P.k he₁
    have := P.viewClock_le_iff.mpr hv₁_ge
    linarith
  obtain ⟨tp, hprod, htp_gt, htp_le⟩ :=
    E.honest_epoch_qc_prod hv₁_init hlead₁ (le_of_lt hgst_lt_tv₁)
  exact ⟨v₁, tp, hv₁_init, hlead₁, hgst_lt_tv₁, hprod, lt_trans hgst_lt_tv₁ htp_gt, htp_le⟩

private noncomputable def postGSTQCViews
    (hfuture : ∀ e₀ : ℕ, ∃ e ≥ e₀, leadFn e ∉ E.byzantine) : Finset ℕ := by
  classical
  let wit := (E.exists_post_gst_honest_qc_of hfuture).choose_spec.choose
  let V := (E.nonZeno wit).choose
  exact (Finset.range V).filter fun v =>
    leadFn (v / P.k) ∉ E.byzantine ∧ ∃ tp, E.qcProd v = some tp ∧ E.gst < tp ∧ tp ≤ wit

private theorem postGSTQCViews_nonempty
    (hfuture : ∀ e₀ : ℕ, ∃ e ≥ e₀, leadFn e ∉ E.byzantine) :
    (E.postGSTQCViews hfuture).Nonempty := by
  classical
  unfold postGSTQCViews
  set v₁ := (E.exists_post_gst_honest_qc_of hfuture).choose
  set tp₁ := (E.exists_post_gst_honest_qc_of hfuture).choose_spec.choose
  have hspec := (E.exists_post_gst_honest_qc_of hfuture).choose_spec.choose_spec
  have hnz := (E.nonZeno tp₁).choose_spec
  have hv₁_lt : v₁ < (E.nonZeno tp₁).choose := by
    by_contra hge
    exact absurd (hnz.2.2 v₁ (Nat.le_of_not_lt hge) tp₁ hspec.2.2.2.1) (not_lt.mpr (le_refl _))
  refine ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv₁_lt, hspec.2.1, tp₁,
    hspec.2.2.2.1, hspec.2.2.2.2.1, le_refl _⟩⟩

/-- Least time `t* > GST` at which some correct leader `leadFn (v / P.k)` produces a QC for `v`. -/
noncomputable def tStar (hfuture : ∀ e₀ : ℕ, ∃ e ≥ e₀, leadFn e ∉ E.byzantine) : ℝ :=
  (E.postGSTQCViews hfuture).inf' (E.postGSTQCViews_nonempty hfuture) fun v => (E.qcProd v).getD 0

theorem gst_lt_tStar (hfuture : ∀ e₀ : ℕ, ∃ e ≥ e₀, leadFn e ∉ E.byzantine) :
    E.gst < E.tStar hfuture := by
  classical
  obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_inf' (E.postGSTQCViews_nonempty hfuture)
    (fun u => (E.qcProd u).getD 0)
  have hmem := hv
  unfold postGSTQCViews at hmem
  rw [Finset.mem_filter] at hmem
  rcases hmem.2.2 with ⟨tp, hprod, hgst_lt, _⟩
  have htp_eq : tp = E.tStar hfuture := by
    unfold tStar; rw [heq, hprod, Option.getD_some]
  rwa [← htp_eq]

theorem tStar_le_of_qcProd (hfuture : ∀ e₀ : ℕ, ∃ e ≥ e₀, leadFn e ∉ E.byzantine)
    {v : ℕ} {tp : ℝ} (hlead : leadFn (v / P.k) ∉ E.byzantine)
    (hprod : E.qcProd v = some tp) (hgt : E.gst < tp) : E.tStar hfuture ≤ tp := by
  classical
  set wit := (E.exists_post_gst_honest_qc_of hfuture).choose_spec.choose
  have hwit_mem : (E.exists_post_gst_honest_qc_of hfuture).choose ∈ E.postGSTQCViews hfuture := by
    unfold postGSTQCViews
    have hspec := (E.exists_post_gst_honest_qc_of hfuture).choose_spec.choose_spec
    have hnz := (E.nonZeno wit).choose_spec
    have hlt : (E.exists_post_gst_honest_qc_of hfuture).choose < (E.nonZeno wit).choose := by
      by_contra hge
      exact absurd (hnz.2.2 _ (Nat.le_of_not_lt hge) wit hspec.2.2.2.1) (not_lt.mpr (le_refl _))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hspec.2.1, wit,
      hspec.2.2.2.1, hspec.2.2.2.2.1, le_refl _⟩
  have htStar_le_wit : E.tStar hfuture ≤ wit := by
    unfold tStar
    have hle := Finset.inf'_le (f := fun u => (E.qcProd u).getD 0) hwit_mem
    have hspec := (E.exists_post_gst_honest_qc_of hfuture).choose_spec.choose_spec
    rw [hspec.2.2.2.1, Option.getD_some] at hle
    exact hle
  rcases le_or_gt tp wit with hle_wit | hgt_wit
  · have hnz := (E.nonZeno wit).choose_spec
    have hv_lt : v < (E.nonZeno wit).choose := by
      by_contra hge
      exact absurd (hnz.2.2 v (Nat.le_of_not_lt hge) tp hprod) (not_lt.mpr hle_wit)
    have hv_mem : v ∈ E.postGSTQCViews hfuture := by
      unfold postGSTQCViews
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv_lt, hlead, tp, hprod, hgt, hle_wit⟩
    unfold tStar
    have hle := Finset.inf'_le (f := fun u => (E.qcProd u).getD 0) hv_mem
    rw [hprod, Option.getD_some] at hle
    exact hle
  · linarith

/-- Latency bound for `ScheduledFeverExecution` parameterized by the offset `d_fwd` from the
current epoch at `GST` to the next honest-leader epoch: `t* - GST ≤ (d_fwd + 2) * k * Γ`. -/
theorem latency_le_of_gst_epoch (hfuture : ∀ e₀ : ℕ, ∃ e ≥ e₀, leadFn e ∉ E.byzantine)
    {p : Fin P.n} (hp : p ∉ E.byzantine)
    (hmax : ∀ q, q ∉ E.byzantine → E.toRawTrace.clock q E.gst ≤ E.toRawTrace.clock p E.gst)
    {v : ℕ} (hpv : E.toRawTrace.view p E.gst = some v)
    {d_fwd : ℕ} (hfwd : ∃ d ≤ d_fwd, leadFn (v / P.k + 1 + d) ∉ E.byzantine) :
    E.tStar hfuture - E.gst ≤ ((d_fwd + 2 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ := by
  obtain ⟨d, hd_le, hd_corr⟩ := hfwd
  set e_cur := v / P.k
  set v₁ := (e_cur + 1 + d) * P.k
  have hv₁_init : P.IsInitial v₁ := by rw [P.isInitial_iff_dvd]; exact dvd_mul_left P.k _
  have hlead₁ : leadFn (v₁ / P.k) ∉ E.byzantine := by
    rwa [Nat.mul_div_cancel _ P.hk_pos]
  have hgst_lt_tv₁ : E.gst < E.tView v₁ := by
    by_contra hle; push Not at hle
    obtain ⟨q, hq, hqv₁, _⟩ := E.lemma2_exists_enter hv₁_init
    have hclk_q := le_trans (E.toRawTrace.view_eq_some_clock_ge hqv₁)
      (E.toRawTrace.clock_mono q hle)
    have hclk_p := hmax q hq
    have hclk_lt := E.toRawTrace.view_eq_some_clock_lt_nextInit hpv
    have hv₁_ge : P.nextInitView v ≤ v₁ := by
      rw [P.nextInitView_eq]; exact Nat.mul_le_mul_right P.k (Nat.le_add_right (e_cur + 1) d)
    have := P.viewClock_le_iff.mpr hv₁_ge
    linarith
  obtain ⟨tp, hprod, htp_gt, htp_le⟩ :=
    E.honest_epoch_qc_prod hv₁_init hlead₁ (le_of_lt hgst_lt_tv₁)
  have htStar_le := E.tStar_le_of_qcProd hfuture hlead₁ hprod (lt_trans hgst_lt_tv₁ htp_gt)
  have htvk_le : E.tView (v₁ + P.k) ≤ E.gst + ((d + 2 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ := by
    have hclkp_ge : P.viewClock (P.initView v) ≤ E.toRawTrace.clock p E.gst :=
      le_trans (P.viewClock_le_iff.mpr (P.initView_le v)) (E.toRawTrace.view_eq_some_clock_ge hpv)
    have hdiff_nat : v₁ + P.k = P.initView v + (d + 2) * P.k := by
      rw [P.initView_eq]; dsimp only [v₁, e_cur]; ring
    have hshift0 : 0 ≤ ((d + 2 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt P.hΓ_pos)
    have hmono := E.toRawTrace.clock_mono_add p (show E.gst ≤ E.gst + ((d + 2 : ℕ) : ℝ) *
      (P.k : ℝ) * P.Γ by linarith)
    have hvc : P.viewClock (v₁ + P.k) =
        P.viewClock (P.initView v) + ((d + 2 : ℕ) : ℝ) * (P.k : ℝ) * P.Γ := by
      rw [hdiff_nat, P.viewClock_add]; push_cast; ring
    exact le_trans (E.tView_le hp (v₁ + P.k))
      (E.toRawTrace.reachTime_le_of_clock_ge (by linarith [E.hgst]) (by linarith))
  have hd_cast : ((d + 2 : ℕ) : ℝ) ≤ ((d_fwd + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : d + 2 ≤ d_fwd + 2)
  have hkΓ : 0 ≤ (P.k : ℝ) * P.Γ := mul_nonneg (Nat.cast_nonneg P.k) (le_of_lt P.hΓ_pos)
  nlinarith

/-- Core word-complexity counting lemma for `ScheduledFeverExecution`. -/
private theorem scheduledWordCount_le_of_window
    (hfuture : ∀ e₀ : ℕ, ∃ e ≥ e₀, leadFn e ∉ E.byzantine)
    {t_start : ℝ} {v₀ v_cut v₁ V : ℕ}
    (hv₁_init : P.IsInitial v₁) (hstart_ge : 0 ≤ t_start)
    (hv₀_msg : ∀ q u ts, q ∉ E.byzantine → E.viewMsgSent q u = some ts →
      t_start < ts → ts ≤ E.tStar hfuture → v₀ ≤ u)
    (hvc_cut : ∀ u, P.IsInitial u → u < v_cut → leadFn (u / P.k) ∉ E.byzantine →
      ∃ ts, E.vcSent u = some ts ∧ ts ≤ t_start)
    (hbyz_mid : ∀ u, P.IsInitial u → v_cut < u → u < v₁ → leadFn (u / P.k) ∈ E.byzantine)
    {d_fwd d_bwd : ℕ}
    (hgap : v₁ / P.k - v₀ / P.k ≤ d_fwd + d_bwd + 2)
    (htStar_le : E.tStar hfuture ≤ E.tView (v₁ + P.k)) :
    E.toRawTrace.scheduledFeverWordCount leadFn t_start (E.tStar hfuture) V ≤
      (d_fwd + d_bwd + 6) * P.n := by
  classical
  rw [E.toRawTrace.scheduledFeverWordCount_eq]
  let initEpochs := (Finset.Icc (v₀ / P.k) (v₁ / P.k + 1)).image (· * P.k)
  have hview_sub : ((correctSet P E.byzantine ×ˢ Finset.range V).filter fun pq =>
      ∃ ts, E.viewMsgSent pq.1 pq.2 = some ts ∧ t_start < ts ∧ ts ≤ E.tStar hfuture) ⊆
      correctSet P E.byzantine ×ˢ initEpochs := by
    intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_product, mem_correctSet_iff] at hpq ⊢
    rcases hpq with ⟨⟨hq, _⟩, ts, hsent, hts_gt, hts_le⟩
    refine ⟨hq, ?_⟩
    obtain ⟨hu_init, _, hqview⟩ := (E.hviewMsg_rule pq.1 pq.2 ts hq).mp hsent
    have hts0 := le_trans hstart_ge (le_of_lt hts_gt)
    have hv₀_le := hv₀_msg pq.1 pq.2 ts hq hsent hts_gt hts_le
    have hu_le : pq.2 ≤ v₁ + P.k := by
      have hle_tk := le_trans hts_le htStar_le
      rcases lt_or_eq_of_le hle_tk with hlt | heq
      · exact le_of_lt ((E.view_lt_of_lt_tView hq hts0 hlt).2 pq.2 hqview)
      · rw [heq] at hqview; exact E.lemma2_no_higher_view hq hqview
    simp only [initEpochs, Finset.mem_image, Finset.mem_Icc]
    refine ⟨pq.2 / P.k, ⟨Nat.div_le_div_right hv₀_le, ?_⟩, ?_⟩
    · have : (v₁ + P.k) / P.k = v₁ / P.k + 1 := by rw [Nat.add_div_right _ P.hk_pos]
      rw [← this]; exact Nat.div_le_div_right hu_le
    · rw [← P.initView_eq]; exact P.initView_eq_self hu_init
  have hview_card : ((correctSet P E.byzantine ×ˢ Finset.range V).filter fun pq =>
      ∃ ts, E.viewMsgSent pq.1 pq.2 = some ts ∧ t_start < ts ∧ ts ≤ E.tStar hfuture).card ≤
      (d_fwd + d_bwd + 4) * P.n := by
    have h1 := Finset.card_le_card hview_sub
    rw [Finset.card_product] at h1
    have hcorr_le : (correctSet P E.byzantine).card ≤ P.n := by
      calc (correctSet P E.byzantine).card ≤ (Finset.univ : Finset (Fin P.n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = P.n := by rw [Finset.card_univ, Fintype.card_fin]
    have hinit_le : initEpochs.card ≤ d_fwd + d_bwd + 4 := by
      have h2 : initEpochs.card ≤ (Finset.Icc (v₀ / P.k) (v₁ / P.k + 1)).card :=
        Finset.card_image_le
      rw [Nat.card_Icc] at h2; omega
    calc _ ≤ (correctSet P E.byzantine).card * initEpochs.card := h1
      _ ≤ P.n * (d_fwd + d_bwd + 4) := Nat.mul_le_mul hcorr_le hinit_le
      _ = (d_fwd + d_bwd + 4) * P.n := Nat.mul_comm _ _
  have hvc_sub : ((Finset.range V).filter fun u =>
      leadFn (u / P.k) ∉ E.byzantine ∧
        ∃ ts, E.vcSent u = some ts ∧ t_start < ts ∧ ts ≤ E.tStar hfuture) ⊆
      ({v_cut, v₁} : Finset ℕ) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    rcases hu with ⟨_, hlead_u, ts, hvc_u, hts_gt, hts_le⟩
    have hu_init := (E.hvcSent_valid u ts hvc_u).2
    have hu_ge_cut : v_cut ≤ u := by
      by_contra hlt; push Not at hlt
      obtain ⟨ts', hvc', hts'_le⟩ := hvc_cut u hu_init hlt hlead_u
      rw [hvc_u] at hvc'; injection hvc' with heq; linarith
    have hu_le_v₁ : u ≤ v₁ := by
      by_contra hgt; push Not at hgt
      have hu_ge_k : v₁ + P.k ≤ u := by
        have := P.nextInitView_le_of_isInitial hu_init hgt
        rwa [P.nextInitView_eq_add_k hv₁_init] at this
      obtain ⟨⟨S, hSc, hSrecv⟩, _⟩ := E.hvc_broadcast u ts hlead_u hvc_u
      obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hSc
      obtain ⟨trv, hrecv, htrv_le⟩ := hSrecv q hqS
      obtain ⟨ts_q, hsent_q, htsq_lt⟩ := E.hviewMsg_auth q u trv hqcorr hlead_u hrecv
      obtain ⟨_, _, hqview⟩ := (E.hviewMsg_rule q u ts_q hqcorr).mp hsent_q
      have htsq0 := (E.hviewMsgSent_valid q u ts_q hsent_q).1
      have htsq_lt_tk := lt_of_lt_of_le (lt_of_lt_of_le htsq_lt htrv_le) (le_trans hts_le htStar_le)
      have := (E.view_lt_of_lt_tView hqcorr htsq0 htsq_lt_tk).2 u hqview
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_lt_of_le hu_ge_cut with rfl | hgt_cut
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hu_le_v₁ with rfl | hlt_v₁
      · exact Or.inr rfl
      · exact absurd (hbyz_mid u hu_init hgt_cut hlt_v₁) hlead_u
  have hvc_card : P.n * ((Finset.range V).filter fun u =>
      leadFn (u / P.k) ∉ E.byzantine ∧
        ∃ ts, E.vcSent u = some ts ∧ t_start < ts ∧ ts ≤ E.tStar hfuture).card ≤ 2 * P.n := by
    have h3 := le_trans (Finset.card_le_card hvc_sub) Finset.card_le_two
    calc P.n * _ ≤ P.n * 2 := Nat.mul_le_mul_left P.n h3
      _ = 2 * P.n := Nat.mul_comm _ _
  have hsum : (d_fwd + d_bwd + 4) * P.n + 2 * P.n = (d_fwd + d_bwd + 6) * P.n := by ring
  omega

/-- Word-complexity bound for `ScheduledFeverExecution` parameterized by forward and backward
honest-leader epoch gaps `d_fwd` and `d_bwd` around the GST epoch `v / P.k`:
`scheduledFeverWordCount (GST + 2 * Δ) t* V ≤ (d_fwd + d_bwd + 6) * n`. -/
theorem wordCount_le_of_gst_epoch (hfuture : ∀ e₀ : ℕ, ∃ e ≥ e₀, leadFn e ∉ E.byzantine)
    {p : Fin P.n} (hp : p ∉ E.byzantine)
    (hmax : ∀ q, q ∉ E.byzantine → E.toRawTrace.clock q E.gst ≤ E.toRawTrace.clock p E.gst)
    {v : ℕ} (hpv : E.toRawTrace.view p E.gst = some v)
    {d_fwd d_bwd : ℕ} (hfwd : ∃ d ≤ d_fwd, leadFn (v / P.k + 1 + d) ∉ E.byzantine)
    (hbwd : (∃ e₀ < v / P.k, leadFn e₀ ∉ E.byzantine ∧ v / P.k - e₀ ≤ d_bwd + 1) ∨
      v / P.k ≤ d_bwd + 1) (V : ℕ) :
    E.toRawTrace.scheduledFeverWordCount leadFn (E.gst + 2 * P.Δ) (E.tStar hfuture) V ≤
      (d_fwd + d_bwd + 6) * P.n := by
  classical
  refine le_trans (E.toRawTrace.scheduledFeverWordCount_mono_left leadFn
    (by linarith [E.hδ_le] : E.gst + 2 * E.δ ≤ E.gst + 2 * P.Δ) V) ?_
  set e_cur := v / P.k
  set v_cut := e_cur * P.k
  have hv_cut_eq : v_cut = P.initView v := (P.initView_eq v).symm
  have hv_cut_init : P.IsInitial v_cut := by rw [hv_cut_eq]; exact P.isInitial_initView v
  let fwdSet := (Finset.range (d_fwd + 1)).filter fun d => leadFn (e_cur + 1 + d) ∉ E.byzantine
  have hfwd_ne : fwdSet.Nonempty := by
    obtain ⟨d, hd, hcorr⟩ := hfwd
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcorr⟩⟩
  set d := fwdSet.min' hfwd_ne
  have hd_mem := Finset.min'_mem fwdSet hfwd_ne
  simp only [fwdSet, Finset.mem_filter, Finset.mem_range] at hd_mem
  have hd_le : d ≤ d_fwd := Nat.lt_succ_iff.mp hd_mem.1
  have hd_corr : leadFn (e_cur + 1 + d) ∉ E.byzantine := hd_mem.2
  have hd_min : ∀ d' < d, leadFn (e_cur + 1 + d') ∈ E.byzantine := by
    intro d' hd'
    by_contra hcorr
    have hmem : d' ∈ fwdSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcorr⟩
    have := Finset.min'_le fwdSet d' hmem
    omega
  set v₁ := (e_cur + 1 + d) * P.k
  have hv₁_init : P.IsInitial v₁ := by rw [P.isInitial_iff_dvd]; exact dvd_mul_left P.k _
  have hlead₁ : leadFn (v₁ / P.k) ∉ E.byzantine := by rwa [Nat.mul_div_cancel _ P.hk_pos]
  have hgst_lt_tv₁ : E.gst < E.tView v₁ := by
    by_contra hle; push Not at hle
    obtain ⟨q, hq, hqv₁, _⟩ := E.lemma2_exists_enter hv₁_init
    have hclk_q :=
      le_trans (E.toRawTrace.view_eq_some_clock_ge hqv₁) (E.toRawTrace.clock_mono q hle)
    have hclk_p := hmax q hq
    have hclk_lt := E.toRawTrace.view_eq_some_clock_lt_nextInit hpv
    have hv₁_ge : P.nextInitView v ≤ v₁ := by
      rw [P.nextInitView_eq]; exact Nat.mul_le_mul_right P.k (Nat.le_add_right (e_cur + 1) d)
    have := P.viewClock_le_iff.mpr hv₁_ge
    linarith
  have htStar_le : E.tStar hfuture ≤ E.tView (v₁ + P.k) := by
    obtain ⟨tp, hprod, htp_gt, htp_le⟩ :=
      E.honest_epoch_qc_prod hv₁_init hlead₁ (le_of_lt hgst_lt_tv₁)
    exact le_trans (E.tStar_le_of_qcProd hfuture hlead₁ hprod (lt_trans hgst_lt_tv₁ htp_gt)) htp_le
  set t_start := E.gst + 2 * E.δ
  have hstart_ge : 0 ≤ t_start := by linarith [E.hgst, E.hδ_pos]
  have hvc_cut_full : ∀ u, P.IsInitial u → u < v_cut → leadFn (u / P.k) ∉ E.byzantine →
      ∃ ts, E.vcSent u = some ts ∧ ts ≤ t_start ∧ max E.gst ts + E.δ ≤ t_start := by
    intro u hu hult hlead_u
    have huk_le_cut : u + P.k ≤ v_cut := by
      have := P.nextInitView_le_of_isInitial hv_cut_init hult
      rwa [P.nextInitView_eq_add_k hu] at this
    have htuk_le_gst : E.tView (u + P.k) ≤ E.gst := by
      have huk_le_v : u + P.k ≤ v :=
        le_trans huk_le_cut (by rw [hv_cut_eq]; exact P.initView_le v)
      have hclkp := le_trans (P.viewClock_le_iff.mpr huk_le_v)
        (E.toRawTrace.view_eq_some_clock_ge hpv)
      exact le_trans (E.tView_le hp (u + P.k))
        (E.toRawTrace.reachTime_le_of_clock_ge E.hgst hclkp)
    obtain ⟨ts, hvc, hts_le⟩ := E.pre_gst_vc_sent hu hlead_u htuk_le_gst
    have hmax := max_le (by linarith [E.hδ_pos] : E.gst ≤ E.gst + E.δ) hts_le
    exact ⟨ts, hvc, by linarith [E.hδ_pos], by linarith⟩
  have hvc_cut : ∀ u, P.IsInitial u → u < v_cut → leadFn (u / P.k) ∉ E.byzantine →
      ∃ ts, E.vcSent u = some ts ∧ ts ≤ t_start := by
    intro u hu hult hlead_u
    obtain ⟨ts, hvc, h1, _⟩ := hvc_cut_full u hu hult hlead_u
    exact ⟨ts, hvc, h1⟩
  have hbyz_mid : ∀ u, P.IsInitial u → v_cut < u → u < v₁ → leadFn (u / P.k) ∈ E.byzantine := by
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
    have hidx : e_cur + 1 + (u / P.k - (e_cur + 1)) = u / P.k := by omega
    rwa [hidx] at hspec
  let prevCorr := (Finset.range e_cur).filter fun e => leadFn e ∉ E.byzantine
  by_cases hne : prevCorr.Nonempty
  · set e₀ := prevCorr.max' hne
    have he₀_mem := Finset.max'_mem prevCorr hne
    simp only [prevCorr, Finset.mem_filter, Finset.mem_range] at he₀_mem
    have he₀_lt : e₀ < e_cur := he₀_mem.1
    have he₀_corr : leadFn e₀ ∉ E.byzantine := he₀_mem.2
    set v₀ := e₀ * P.k
    have hv₀_init : P.IsInitial v₀ := by rw [P.isInitial_iff_dvd]; exact dvd_mul_left P.k e₀
    have hv₀_lt : v₀ < v_cut := Nat.mul_lt_mul_of_pos_right he₀_lt P.hk_pos
    have hlead₀ : leadFn (v₀ / P.k) ∉ E.byzantine := by
      rw [Nat.mul_div_cancel _ P.hk_pos]; exact he₀_corr
    obtain ⟨ts₀, hvc₀, _, hts₀_deliv⟩ := hvc_cut_full v₀ hv₀_init hv₀_lt hlead₀
    have hbwd_gap : e_cur - e₀ ≤ d_bwd + 1 := by
      rcases hbwd with ⟨e₀', he₀'_lt, he₀'_corr, he₀'_gap⟩ | hcur_le
      · have hmem : e₀' ∈ prevCorr :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he₀'_lt, he₀'_corr⟩
        have hle_max : e₀' ≤ e₀ := Finset.le_max' prevCorr e₀' hmem
        omega
      · omega
    refine E.scheduledWordCount_le_of_window hfuture (v₀ := v₀) (d_fwd := d_fwd) (d_bwd := d_bwd)
      hv₁_init hstart_ge ?_ hvc_cut hbyz_mid ?_ htStar_le
    · intro q u ts hq hsent hts_gt _
      obtain ⟨_, _, hqview⟩ := (E.hviewMsg_rule q u ts hq).mp hsent
      obtain ⟨_, hrcvs⟩ := E.hvc_broadcast v₀ ts₀ hlead₀ hvc₀
      obtain ⟨r, hvcr, hr_le⟩ := hrcvs q hq
      have hclk := E.toRawTrace.vc_le_clock hvcr (le_trans hr_le hts₀_deliv)
      obtain ⟨w₀, hw₀, hv₀w₀⟩ := E.toRawTrace.le_view_of_isInitial_clock_le hv₀_init (by linarith)
      have := E.toRawTrace.view_mono (le_of_lt hts_gt) hw₀ hqview
      omega
    · have hv₁_div : v₁ / P.k = e_cur + 1 + d := Nat.mul_div_cancel _ P.hk_pos
      have hv₀_div : v₀ / P.k = e₀ := Nat.mul_div_cancel _ P.hk_pos
      rw [hv₁_div, hv₀_div]; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hcur_le : e_cur ≤ d_bwd + 1 := by
      rcases hbwd with ⟨e₀', he₀'_lt, he₀'_corr, _⟩ | hcur_le
      · have hmem : e₀' ∈ prevCorr :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he₀'_lt, he₀'_corr⟩
        rw [hne] at hmem; exact absurd hmem (Finset.notMem_empty e₀')
      · exact hcur_le
    have hgap : v₁ / P.k - 0 / P.k ≤ d_fwd + d_bwd + 2 := by
      have hv₁_div : v₁ / P.k = e_cur + 1 + d := Nat.mul_div_cancel _ P.hk_pos
      rw [hv₁_div, Nat.zero_div, Nat.sub_zero]; omega
    exact E.scheduledWordCount_le_of_window hfuture (v₀ := 0) (d_fwd := d_fwd) (d_bwd := d_bwd)
      hv₁_init hstart_ge (fun _ _ _ _ _ _ _ => Nat.zero_le _) hvc_cut hbyz_mid hgap htStar_le

end ScheduledFeverExecution

end Papers.arxiv_2301_09881
