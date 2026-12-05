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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fever: Core Protocol Lemmas (Lemmas 1–4 and View Synchronisation)

This module proves the core structural lemmas of Section 4 of Andrew Lewis-Pye
and Ittai Abraham, *Fever: Optimal Responsive View Synchronisation* (`arXiv:2301.09881`):

## Main results

* `FeverExecution.view_monotonicity`: Condition (1) of the view synchronisation task
  (Section 2, line 301).
* `FeverExecution.lemma1_partial_clock_sync`: Lemma 1 (`\label{lem1}`, lines 418–441), proving
  that `(†_{Γ, τ})` holds at all global times `τ ≥ 0`.
* `FeverExecution.lemma2_first_initial_view`: Lemma 2 (`\label{lem2}`, lines 443–454),
  characterizing the first entry time `t(v)` into an initial view `v`.
* `FeverExecution.qc_epoch_sequential`: Sequentiality of QCs within an epoch (Section 4,
  line 462).
* `FeverExecution.lemma3_next_initial_view_time`: Lemma 3 (`\label{lem3}`, lines 466–472),
  expressing `t(v + k)` as the exact minimum over `t(v) + k * Γ` and `s_j + (k - 1 - j) * Γ`.
* `FeverExecution.initial_view_vc_sent_by`: Unconditional VC broadcast bound for every initial
  view with a correct leader.
* `FeverExecution.lemma4_honest_leader_qcs`: Repaired Lemma 4 (`\label{lem4}`, lines 479–484),
  showing that a correct leader `lead(v)` with `t(v) ≥ GST` produces QCs for all views in
  `[v, v + k - 2)` by time `min (t(v + k)) (t(v) + Γ + 2 * δ + (j + 1) * Γ)` and all correct
  processors receive them.
* `FeverExecution.view_sync_liveness`: Repaired Condition (2) of the view synchronisation task
  (Section 2, line 302).
-/

public section

namespace Papers.arxiv_2301_09881

namespace FeverExecution

variable {P : FeverParams} (E : FeverExecution P)

/-- Condition (1) of the view synchronisation task (Section 2, line 301): correct processors never
enter a lower view. -/
theorem view_monotonicity {p : Fin P.n} {τ₁ τ₂ : ℝ} {v₁ v₂ : ℕ}
    (hτ : τ₁ ≤ τ₂) (hv₁ : E.toRawTrace.view p τ₁ = some v₁)
    (hv₂ : E.toRawTrace.view p τ₂ = some v₂) : v₁ ≤ v₂ :=
  E.toRawTrace.view_mono hτ hv₁ hv₂

/-- Finite set of all VC and QC receipt timestamps at correct processors up to time `τ`. -/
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
        · simp only [Finset.mem_singleton] at hr
          subst hr
          exact ⟨hle, p, hp, u, Or.inl hvc⟩
        · simp at hr
    · cases hqc : E.qcRecv p u with
      | none => simp [hqc] at hr
      | some r' =>
        simp only [hqc] at hr
        split_ifs at hr with hle
        · simp only [Finset.mem_singleton] at hr
          subst hr
          exact ⟨hle, p, hp, u, Or.inr hqc⟩
        · simp at hr
  · rintro ⟨hle, p, hp, u, hvc | hqc⟩
    · left
      have hspec := (E.nonZeno τ).choose_spec
      have hu : u < (E.nonZeno τ).choose := by
        by_contra hge
        exact absurd (hspec.1 p u (Nat.le_of_not_lt hge) r hvc) (not_lt.mpr hle)
      refine ⟨⟨p, u⟩, ⟨hp, hu⟩, ?_⟩
      simp [hvc, hle]
    · right
      have hspec := (E.nonZeno τ).choose_spec
      have hu : u < (E.nonZeno τ).choose := by
        by_contra hge
        exact absurd (hspec.2.1 p u (Nat.le_of_not_lt hge) r hqc) (not_lt.mpr hle)
      refine ⟨⟨p, u⟩, ⟨hp, hu⟩, ?_⟩
      simp [hqc, hle]

private theorem card_certTimestamps_lt {τ ts r : ℝ}
    (hts : ts < r) (hr : r ≤ τ) (hmem : r ∈ E.certTimestamps τ) :
    (E.certTimestamps ts).card < (E.certTimestamps τ).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro x hx
    rw [mem_certTimestamps_iff] at hx ⊢
    exact ⟨le_trans hx.1 (le_trans (le_of_lt hts) hr), hx.2⟩
  · intro heq
    have : r ∈ E.certTimestamps ts := heq ▸ hmem
    rw [mem_certTimestamps_iff] at this
    linarith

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
    · -- Case 0: attained by initial clock ticking
      refine le_trans (partialClockSync_iff.mp E.hinit_sync p hp) (Finset.card_le_card ?_)
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨hq.1, ?_⟩
      have hqclk := E.toRawTrace.initClock_add_le_clock q τ
      linarith
    · -- Case 1: attained by a VC for view `u` received at `r ≤ τ`
      obtain ⟨S, hScard, hSsign⟩ := E.hvc_unforgeable p u r hp hvc
      obtain ⟨p', hp'S, hp'corr⟩ := exists_correct_mem_of_card_ge E.hbyz hScard
      obtain ⟨ts, hts0, hts_lt, hp'view⟩ := hSsign p' hp'S hp'corr
      have hr_mem : r ∈ E.certTimestamps τ :=
        (E.mem_certTimestamps_iff).mpr ⟨hr, p, hp, u, Or.inl hvc⟩
      have hlt_card : (E.certTimestamps ts).card < m := by
        rw [← hcard]
        exact E.card_certTimestamps_lt hts_lt hr hr_mem
      have hsync_ts := partialClockSync_iff.mp (ih _ hlt_card ts hts0 rfl) p' hp'corr
      refine le_trans hsync_ts (Finset.card_le_card ?_)
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨hq.1, ?_⟩
      have hp'clk : P.viewClock u ≤ E.toRawTrace.clock p' ts :=
        E.toRawTrace.view_eq_some_clock_ge hp'view
      have hqmono : E.toRawTrace.clock q ts + (τ - ts) ≤ E.toRawTrace.clock q τ :=
        E.toRawTrace.clock_mono_add q (le_trans (le_of_lt hts_lt) hr)
      linarith
    · -- Case 2: attained by a QC for view `u` received at `r ≤ τ`
      obtain ⟨S, hScard, hSsign⟩ := E.hqc_unforgeable p u r hp hqc
      have hcorr_card : P.t + 1 ≤ (S \ E.byzantine).card :=
        card_correct_quorum_ge E.hbyz hScard
      refine le_trans hcorr_card (Finset.card_le_card ?_)
      intro q hq
      simp only [Finset.mem_sdiff] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hq.2, ?_⟩
      obtain ⟨ts, _, hts_lt, hqview⟩ := hSsign q hq.1 hq.2
      have hqclk : P.viewClock u ≤ E.toRawTrace.clock q ts :=
        E.toRawTrace.view_eq_some_clock_ge hqview
      have hqmono : E.toRawTrace.clock q ts + (τ - ts) ≤ E.toRawTrace.clock q τ :=
        E.toRawTrace.clock_mono_add q (le_trans (le_of_lt hts_lt) hr)
      have hsucc : P.viewClock (u + 1) = P.viewClock u + P.Γ := P.viewClock_succ u
      linarith

/-- **Lemma 1** (`\label{lem1}`, Section 4 lines 418–441 of `arXiv:2301.09881`): for every global
time `τ ≥ 0`, partial clock synchronisation `(†_{Γ, τ})` holds. -/
theorem lemma1_partial_clock_sync {τ : ℝ} (hτ : 0 ≤ τ) :
    PartialClockSync P E.byzantine P.Γ (fun p => E.toRawTrace.clock p τ) :=
  E.lemma1_aux (E.certTimestamps τ).card τ hτ rfl

/-- Strictly before `t(v)`, no correct processor has reached clock `c_v` or entered any view
`≥ v`. -/
theorem view_lt_of_lt_tView {v : ℕ} {p : Fin P.n} {τ : ℝ}
    (hp : p ∉ E.byzantine) (hτ0 : 0 ≤ τ) (hlt : τ < E.tView v) :
    E.toRawTrace.clock p τ < P.viewClock v ∧
    ∀ w, E.toRawTrace.view p τ = some w → w < v := by
  have hltp : τ < E.toRawTrace.reachTime p v := lt_of_lt_of_le hlt (E.tView_le hp v)
  have hclk : E.toRawTrace.clock p τ < P.viewClock v :=
    E.toRawTrace.clock_lt_viewClock_of_lt_reachTime hτ0 hltp
  refine ⟨hclk, fun w hw => ?_⟩
  by_contra hge
  push Not at hge
  have h1 : P.viewClock v ≤ P.viewClock w := P.viewClock_le_iff.mpr hge
  have h2 : P.viewClock w ≤ E.toRawTrace.clock p τ := E.toRawTrace.view_eq_some_clock_ge hw
  linarith

/-- Lemma 2(iii): at `t(v)` (for any initial `v`), `c(p) ≤ c_v` for every correct processor `p`. -/
theorem lemma2_clock_le {v : ℕ} {p : Fin P.n} (hp : p ∉ E.byzantine) :
    E.toRawTrace.clock p (E.tView v) ≤ P.viewClock v := by
  by_contra hgt
  push Not at hgt
  set τ := E.tView v
  have hτ0 : 0 ≤ τ := E.tView_nonneg v
  rcases E.toRawTrace.clock_attained p τ with hinit | ⟨u, r, hvc, hr, hclk⟩ |
      ⟨u, r, hqc, hr, hclk⟩
  · have hinit_le : E.initClock p ≤ 0 := E.hinit_le p hp
    set τ' := P.viewClock v - E.initClock p
    have hτ'0 : 0 ≤ τ' := by linarith [P.viewClock_nonneg v]
    have hτ'lt : τ' < τ := by linarith
    have hreach : E.toRawTrace.reachTime p v ≤ τ' :=
      E.toRawTrace.reachTime_le_of_clock_ge hτ'0
        (by have := E.toRawTrace.initClock_add_le_clock p τ'; linarith)
    have := E.tView_le hp v
    linarith
  · by_cases huv : v ≤ u
    · obtain ⟨S, hScard, hSsign⟩ := E.hvc_unforgeable p u r hp hvc
      obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hScard
      obtain ⟨ts, hts0, hts_lt, hqview⟩ := hSsign q hqS hqcorr
      have hclk_q : P.viewClock v ≤ E.toRawTrace.clock q ts :=
        le_trans (P.viewClock_le_iff.mpr huv) (E.toRawTrace.view_eq_some_clock_ge hqview)
      have hreach : E.toRawTrace.reachTime q v ≤ ts :=
        E.toRawTrace.reachTime_le_of_clock_ge hts0 hclk_q
      have := E.tView_le hqcorr v
      linarith
    · push Not at huv
      have hr0 : 0 ≤ r := (E.hvcRecv_valid p u r hvc).1
      have hcu : P.viewClock u < P.viewClock v := P.viewClock_lt_iff.mpr huv
      set τ' := r + (P.viewClock v - P.viewClock u)
      have hτ'0 : 0 ≤ τ' := by linarith
      have hr_le_τ' : r ≤ τ' := by linarith
      have hτ'lt : τ' < τ := by linarith
      have hreach : E.toRawTrace.reachTime p v ≤ τ' :=
        E.toRawTrace.reachTime_le_of_clock_ge hτ'0
          (by have := E.toRawTrace.vc_le_clock hvc hr_le_τ'; linarith)
      have := E.tView_le hp v
      linarith
  · by_cases huv : v ≤ u
    · obtain ⟨S, hScard, hSsign⟩ := E.hqc_unforgeable p u r hp hqc
      have hSc : P.t + 1 ≤ (S \ E.byzantine).card := card_correct_quorum_ge E.hbyz hScard
      have hne : (S \ E.byzantine).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨q, hq⟩ := hne
      simp only [Finset.mem_sdiff] at hq
      obtain ⟨ts, hts0, hts_lt, hqview⟩ := hSsign q hq.1 hq.2
      have hclk_q : P.viewClock v ≤ E.toRawTrace.clock q ts :=
        le_trans (P.viewClock_le_iff.mpr huv) (E.toRawTrace.view_eq_some_clock_ge hqview)
      have hreach : E.toRawTrace.reachTime q v ≤ ts :=
        E.toRawTrace.reachTime_le_of_clock_ge hts0 hclk_q
      have := E.tView_le hq.2 v
      linarith
    · push Not at huv
      have hr0 : 0 ≤ r := E.hqcRecv_nonneg p u r hqc
      have hcu : P.viewClock (u + 1) ≤ P.viewClock v := P.viewClock_le_iff.mpr (by omega)
      set τ' := r + (P.viewClock v - P.viewClock (u + 1))
      have hτ'0 : 0 ≤ τ' := by linarith
      have hr_le_τ' : r ≤ τ' := by linarith
      have hτ'lt : τ' < τ := by linarith
      have hreach : E.toRawTrace.reachTime p v ≤ τ' :=
        E.toRawTrace.reachTime_le_of_clock_ge hτ'0
          (by have := E.toRawTrace.qc_le_clock hqc hr_le_τ'; linarith)
      have := E.tView_le hp v
      linarith

/-- Lemma 2(ii): at `t(v)`, no correct processor enters any view `w > v`. -/
theorem lemma2_no_higher_view {v : ℕ} {p : Fin P.n} {w : ℕ}
    (hp : p ∉ E.byzantine) (hw : E.toRawTrace.view p (E.tView v) = some w) : w ≤ v := by
  refine E.toRawTrace.view_le_of_bounds hw ?_ ?_
  · intro u _ hcu
    exact P.viewClock_le_iff.mp (le_trans hcu (E.lemma2_clock_le hp))
  · intro u r hqc hr
    by_contra hgt
    push Not at hgt
    have huv : v ≤ u := by omega
    obtain ⟨S, hScard, hSsign⟩ := E.hqc_unforgeable p u r hp hqc
    have hSc : P.t + 1 ≤ (S \ E.byzantine).card := card_correct_quorum_ge E.hbyz hScard
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (S \ E.byzantine).card)
    simp only [Finset.mem_sdiff] at hq
    obtain ⟨ts, hts0, hts_lt, hqview⟩ := hSsign q hq.1 hq.2
    have hclk_q : P.viewClock v ≤ E.toRawTrace.clock q ts :=
      le_trans (P.viewClock_le_iff.mpr huv) (E.toRawTrace.view_eq_some_clock_ge hqview)
    have hreach : E.toRawTrace.reachTime q v ≤ ts :=
      E.toRawTrace.reachTime_le_of_clock_ge hts0 hclk_q
    have := E.tView_le hq.2 v
    linarith

/-- Lemma 2(i): for any initial `v`, some correct processor enters view `v` at `t(v)`. -/
theorem lemma2_exists_enter {v : ℕ} (hv : P.IsInitial v) :
    ∃ p, p ∉ E.byzantine ∧ E.toRawTrace.view p (E.tView v) = some v ∧
      E.toRawTrace.clock p (E.tView v) = P.viewClock v := by
  obtain ⟨p, hp, hreach⟩ := E.exists_correct_reachTime_eq_tView v
  have hge : P.viewClock v ≤ E.toRawTrace.clock p (E.tView v) := by
    rw [← hreach]
    exact E.toRawTrace.viewClock_le_clock_reachTime p v
  have hle : E.toRawTrace.clock p (E.tView v) ≤ P.viewClock v := E.lemma2_clock_le hp
  obtain ⟨w, hw, hvw⟩ := E.toRawTrace.le_view_of_isInitial_clock_le hv hge
  have hwv : w ≤ v := E.lemma2_no_higher_view hp hw
  have heq : w = v := le_antisymm hwv hvw
  rw [heq] at hw
  exact ⟨p, hp, hw, le_antisymm hle hge⟩

/-- **Lemma 2** (`\label{lem2}`, Section 4 lines 443–454 of `arXiv:2301.09881`): if `v` is initial
and `τ` is the first time any correct processor enters a view `≥ v`, then `τ = t(v)`, and:
(i) a correct processor enters view `v` at `τ`;
(ii) no correct processor enters any view `v' > v` at `τ`; and
(iii) `c(p) ≤ c_v` for all correct `p` at `τ`. -/
theorem lemma2_first_initial_view {v : ℕ} (hv : P.IsInitial v) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hfirst : (∃ p, p ∉ E.byzantine ∧ ∃ w, E.toRawTrace.view p τ = some w ∧ v ≤ w) ∧
      ∀ τ', 0 ≤ τ' → τ' < τ → ∀ p, p ∉ E.byzantine → ∀ w, E.toRawTrace.view p τ' = some w → w < v) :
    τ = E.tView v ∧
    (∃ p, p ∉ E.byzantine ∧ E.toRawTrace.view p τ = some v) ∧
    (∀ p, p ∉ E.byzantine → ∀ v', E.toRawTrace.view p τ = some v' → v' ≤ v) ∧
    (∀ p, p ∉ E.byzantine → E.toRawTrace.clock p τ ≤ P.viewClock v) := by
  have hτ_eq : τ = E.tView v := by
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      obtain ⟨p, hp, hv_enter, _⟩ := E.lemma2_exists_enter hv
      have := hfirst.2 (E.tView v) (E.tView_nonneg v) hgt p hp v hv_enter
      omega
    · rcases hfirst.1 with ⟨p, hp, w, hw, hvw⟩
      have hclk : P.viewClock v ≤ E.toRawTrace.clock p τ :=
        le_trans (P.viewClock_le_iff.mpr hvw) (E.toRawTrace.view_eq_some_clock_ge hw)
      exact le_trans (E.tView_le hp v) (E.toRawTrace.reachTime_le_of_clock_ge hτ0 hclk)
  subst hτ_eq
  obtain ⟨p, hp, hpv, _⟩ := E.lemma2_exists_enter hv
  exact ⟨rfl, ⟨p, hp, hpv⟩, fun q hq v' hv' => E.lemma2_no_higher_view hq hv',
    fun q hq => E.lemma2_clock_le hq⟩

/-- Consequences of Definition 1 and Lemma 2 (Section 4, line 460): any entry into a view `v' > v`
occurs strictly after `t(v)`. -/
theorem tView_lt_of_view_gt {v v' : ℕ} {p : Fin P.n} {τ : ℝ}
    (hp : p ∉ E.byzantine) (hτ0 : 0 ≤ τ) (hv' : E.toRawTrace.view p τ = some v')
    (hlt : v < v') : E.tView v < τ := by
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hlt' | rfl
  · have := (E.view_lt_of_lt_tView hp hτ0 hlt').2 v' hv'
    omega
  · have := E.lemma2_no_higher_view hp hv'
    omega

/-- Strict monotonicity of `t(v)` on initial views (Section 4, line 460). -/
theorem tView_strict_mono {v v' : ℕ} (hv' : P.IsInitial v') (hlt : v < v') :
    E.tView v < E.tView v' := by
  obtain ⟨p, hp, hpv', _⟩ := E.lemma2_exists_enter hv'
  exact E.tView_lt_of_view_gt hp (E.tView_nonneg v') hpv' hlt

/-- Every correct processor that is in an initial view `v` at some time `τ ≥ 0` entered `v` at
`reachTime p v ≤ τ` and sent a `view v` message at `reachTime p v`. -/
theorem viewMsgSent_of_view_eq_some {v : ℕ} (hv : P.IsInitial v) {p : Fin P.n} {τ : ℝ}
    (hp : p ∉ E.byzantine) (hτ0 : 0 ≤ τ) (hpv : E.toRawTrace.view p τ = some v) :
    E.viewMsgSent p v = some (E.toRawTrace.reachTime p v) ∧
      E.toRawTrace.reachTime p v ≤ τ := by
  have hle : E.toRawTrace.reachTime p v ≤ τ :=
    E.toRawTrace.reachTime_le_of_clock_ge hτ0 (E.toRawTrace.view_eq_some_clock_ge hpv)
  have hge_clk : P.viewClock v ≤ E.toRawTrace.clock p (E.toRawTrace.reachTime p v) :=
    E.toRawTrace.viewClock_le_clock_reachTime p v
  obtain ⟨w, hw, hvw⟩ := E.toRawTrace.le_view_of_isInitial_clock_le hv hge_clk
  have hwv : w ≤ v := E.toRawTrace.view_mono hle hw hpv
  have heq : w = v := le_antisymm hwv hvw
  rw [heq] at hw
  exact ⟨(E.hviewMsg_rule p v (E.toRawTrace.reachTime p v) hp).mpr ⟨hv, rfl, hw⟩, hle⟩

/-- Sequentiality of QCs within an epoch (Section 4, line 462): for initial `v` and `0 < j < k`,
no correct processor can see a QC for `v + j` before some correct processor sees a QC for
`v + j - 1`. -/
theorem qc_epoch_sequential {v j : ℕ} (hv : P.IsInitial v) (hj0 : 0 < j) (hjk : j < P.k)
    {p : Fin P.n} {r : ℝ} (hp : p ∉ E.byzantine) (hqc : E.qcRecv p (v + j) = some r) :
    ∃ q r', q ∉ E.byzantine ∧ E.qcRecv q (v + j - 1) = some r' ∧ r' < r := by
  obtain ⟨S, hScard, hSsign⟩ := E.hqc_unforgeable p (v + j) r hp hqc
  have hSc : P.t + 1 ≤ (S \ E.byzantine).card := card_correct_quorum_ge E.hbyz hScard
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (S \ E.byzantine).card)
  simp only [Finset.mem_sdiff] at hq
  obtain ⟨ts, _, hts_lt, hqview⟩ := hSsign q hq.1 hq.2
  have hnotInit : ¬ P.IsInitial (v + j) := P.not_isInitial_add hv hj0 hjk
  rcases E.toRawTrace.view_eq_some_cases hqview with ⟨hi, _⟩ | ⟨u, r', heq, hqc', hr'⟩
  · exact absurd hi hnotInit
  · have hu : u = v + j - 1 := by omega
    subst hu
    exact ⟨q, r', hq.2, hqc', lt_of_le_of_lt hr' hts_lt⟩

/-- Strict monotonicity of first QC receipt times across views within the same epoch `[v, v + k)`
(Section 4, line 462). -/
theorem firstQCTime_epoch_lt {v j₁ j₂ : ℕ} (hv : P.IsInitial v)
    (hj12 : j₁ < j₂) (hj2k : j₂ < P.k) (h2 : E.toRawTrace.HasCorrectQC (v + j₂)) :
    ∃ h1 : E.toRawTrace.HasCorrectQC (v + j₁),
      E.toRawTrace.firstQCTime h1 < E.toRawTrace.firstQCTime h2 := by
  induction j₂ with
  | zero => omega
  | succ m ih =>
    obtain ⟨p, hp, hqc⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime h2
    have hstep := E.qc_epoch_sequential hv (Nat.succ_pos m) hj2k hp hqc
    obtain ⟨q, r', hq, hqcm, hr'lt⟩ := hstep
    have hqcm' : E.qcRecv q (v + m) = some r' := by
      have : v + (m + 1) - 1 = v + m := by omega
      rwa [this] at hqcm
    have hm : E.toRawTrace.HasCorrectQC (v + m) := E.toRawTrace.hasCorrectQC_of_qcRecv hq hqcm'
    have hsm_lt : E.toRawTrace.firstQCTime hm < E.toRawTrace.firstQCTime h2 :=
      lt_of_le_of_lt (E.toRawTrace.firstQCTime_le hm hq hqcm') hr'lt
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj12) with hlt | rfl
    · obtain ⟨h1, hs1_lt⟩ := ih hlt (by omega) hm
      exact ⟨h1, lt_trans hs1_lt hsm_lt⟩
    · exact ⟨hm, hsm_lt⟩

/-- The finite minimum appearing on the right-hand side of Lemma 3. -/
noncomputable def lemma3RHS (v : ℕ) : ℝ := by
  classical
  exact (Finset.range P.k).fold min (E.tView v + (P.k : ℝ) * P.Γ) fun j =>
    if hj : E.toRawTrace.HasCorrectQC (v + j) then
      E.toRawTrace.firstQCTime hj + ((P.k - 1 - j : ℕ) : ℝ) * P.Γ
    else
      E.tView v + (P.k : ℝ) * P.Γ

/-- **Lemma 3** (`\label{lem3}`, Section 4 lines 466–472 of `arXiv:2301.09881`): for any initial
view `v`, the first time `t(v + k)` at which any correct processor enters view `v + k` is the
minimum of `{t(v) + k * Γ} ∪ {s_j + (k - 1 - j) * Γ : j ∈ [0, k), s_j ↓}`. -/
theorem lemma3_next_initial_view_time {v : ℕ} (hv : P.IsInitial v) :
    E.tView (v + P.k) ≤ E.tView v + (P.k : ℝ) * P.Γ ∧
    (∀ j < P.k, ∀ hj : E.toRawTrace.HasCorrectQC (v + j),
      E.tView (v + P.k) ≤ E.toRawTrace.firstQCTime hj + ((P.k - 1 - j : ℕ) : ℝ) * P.Γ) ∧
    (E.tView (v + P.k) = E.tView v + (P.k : ℝ) * P.Γ ∨
      ∃ j < P.k, ∃ hj : E.toRawTrace.HasCorrectQC (v + j),
        E.tView (v + P.k) = E.toRawTrace.firstQCTime hj + ((P.k - 1 - j : ℕ) : ℝ) * P.Γ) := by
  have hle_base : E.tView (v + P.k) ≤ E.tView v + (P.k : ℝ) * P.Γ := by
    obtain ⟨p, hp, _, hpclk⟩ := E.lemma2_exists_enter hv
    have hmono := E.toRawTrace.clock_mono_add p
      (show E.tView v ≤ E.tView v + (P.k : ℝ) * P.Γ by
        have := mul_nonneg (Nat.cast_nonneg P.k) (le_of_lt P.hΓ_pos)
        linarith)
    have hclk_ge : P.viewClock (v + P.k) ≤ E.toRawTrace.clock p (E.tView v + (P.k : ℝ) * P.Γ) := by
      rw [P.viewClock_add]
      linarith
    have hτ0 : 0 ≤ E.tView v + (P.k : ℝ) * P.Γ := by
      have := E.tView_nonneg v
      have := mul_nonneg (Nat.cast_nonneg P.k) (le_of_lt P.hΓ_pos)
      linarith
    exact le_trans (E.tView_le hp (v + P.k)) (E.toRawTrace.reachTime_le_of_clock_ge hτ0 hclk_ge)
  have hle_qc : ∀ j < P.k, ∀ hj : E.toRawTrace.HasCorrectQC (v + j),
      E.tView (v + P.k) ≤ E.toRawTrace.firstQCTime hj + ((P.k - 1 - j : ℕ) : ℝ) * P.Γ := by
    intro j hjlt hj
    obtain ⟨p, hp, hqc⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime hj
    set s := E.toRawTrace.firstQCTime hj
    set τ := s + ((P.k - 1 - j : ℕ) : ℝ) * P.Γ
    have hs0 : 0 ≤ s := E.hqcRecv_nonneg p (v + j) s hqc
    have hdiff0 : 0 ≤ ((P.k - 1 - j : ℕ) : ℝ) * P.Γ :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.hΓ_pos)
    have hτ0 : 0 ≤ τ := by linarith
    have hs_le_τ : s ≤ τ := by linarith
    have hclk := E.toRawTrace.qc_le_clock hqc hs_le_τ
    have hsum : v + P.k = (v + j + 1) + (P.k - 1 - j) := by omega
    have hvc_eq : P.viewClock (v + P.k) =
        P.viewClock (v + j + 1) + ((P.k - 1 - j : ℕ) : ℝ) * P.Γ := by
      rw [hsum, P.viewClock_add]
    have hclk_ge : P.viewClock (v + P.k) ≤ E.toRawTrace.clock p τ := by
      dsimp only [τ] at hclk ⊢
      linarith
    exact le_trans (E.tView_le hp (v + P.k)) (E.toRawTrace.reachTime_le_of_clock_ge hτ0 hclk_ge)
  refine ⟨hle_base, hle_qc, ?_⟩
  -- Lower bound: show `t(v + k)` is attained by either `t(v) + k * Γ` or some `s_j + (k-1-j) * Γ`
  obtain ⟨p, hp, _, hpclk⟩ := E.lemma2_exists_enter (P.isInitial_add_k hv)
  set τk := E.tView (v + P.k)
  rcases E.toRawTrace.clock_attained p τk with hinit | ⟨u, r, hvc, hr, hclk⟩ |
      ⟨u, r, hqc, hr, hclk⟩
  · left
    have h1 : E.initClock p + E.tView v ≤ E.toRawTrace.clock p (E.tView v) :=
      E.toRawTrace.initClock_add_le_clock p (E.tView v)
    have h2 : E.toRawTrace.clock p (E.tView v) ≤ P.viewClock v := E.lemma2_clock_le hp
    have hadd := P.viewClock_add v P.k
    linarith
  · -- VC case: must have `u ≤ v` since `u` is initial and `u < v + k`
    left
    have huInit : P.IsInitial u := (E.hvcRecv_valid p u r hvc).2
    have hult : u < v + P.k := by
      by_contra hge
      push Not at hge
      obtain ⟨S, hScard, hSsign⟩ := E.hvc_unforgeable p u r hp hvc
      obtain ⟨q, hqS, hqcorr⟩ := exists_correct_mem_of_card_ge E.hbyz hScard
      obtain ⟨ts, hts0, hts_lt, hqview⟩ := hSsign q hqS hqcorr
      have hclk_q : P.viewClock (v + P.k) ≤ E.toRawTrace.clock q ts :=
        le_trans (P.viewClock_le_iff.mpr hge) (E.toRawTrace.view_eq_some_clock_ge hqview)
      have hreach := E.toRawTrace.reachTime_le_of_clock_ge hts0 hclk_q
      have := E.tView_le hqcorr (v + P.k)
      linarith
    have huv : u ≤ v := P.le_of_isInitial_lt_add_k hv huInit hult
    have hcu : P.viewClock u ≤ P.viewClock v := P.viewClock_le_iff.mpr huv
    have hadd := P.viewClock_add v P.k
    rcases le_or_gt r (E.tView v) with hrv | hrv
    · have h1 := E.toRawTrace.vc_le_clock hvc hrv
      have h2 := E.lemma2_clock_le (v := v) hp
      linarith
    · linarith
  · -- QC case: must have `u < v + k`; split `u < v` vs `v ≤ u < v + k`
    have hult : u < v + P.k := by
      by_contra hge
      push Not at hge
      obtain ⟨S, hScard, hSsign⟩ := E.hqc_unforgeable p u r hp hqc
      have hSc : P.t + 1 ≤ (S \ E.byzantine).card := card_correct_quorum_ge E.hbyz hScard
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (S \ E.byzantine).card)
      simp only [Finset.mem_sdiff] at hq
      obtain ⟨ts, hts0, hts_lt, hqview⟩ := hSsign q hq.1 hq.2
      have hclk_q : P.viewClock (v + P.k) ≤ E.toRawTrace.clock q ts :=
        le_trans (P.viewClock_le_iff.mpr hge) (E.toRawTrace.view_eq_some_clock_ge hqview)
      have hreach := E.toRawTrace.reachTime_le_of_clock_ge hts0 hclk_q
      have := E.tView_le hq.2 (v + P.k)
      linarith
    by_cases huv : u < v
    · left
      have hcu : P.viewClock (u + 1) ≤ P.viewClock v := P.viewClock_le_iff.mpr (by omega)
      have hadd := P.viewClock_add v P.k
      rcases le_or_gt r (E.tView v) with hrv | hrv
      · have h1 := E.toRawTrace.qc_le_clock hqc hrv
        have h2 := E.lemma2_clock_le (v := v) hp
        linarith
      · linarith
    · right
      push Not at huv
      set j := u - v
      have hjk : j < P.k := by omega
      have hu_eq : v + j = u := by omega
      have hqc' : E.qcRecv p (v + j) = some r := by rwa [hu_eq]
      have hj : E.toRawTrace.HasCorrectQC (v + j) := E.toRawTrace.hasCorrectQC_of_qcRecv hp hqc'
      have hs_le : E.toRawTrace.firstQCTime hj ≤ r := E.toRawTrace.firstQCTime_le hj hp hqc'
      have hsum : v + P.k = (u + 1) + (P.k - 1 - j) := by omega
      have hvc_eq : P.viewClock (v + P.k) =
          P.viewClock (u + 1) + ((P.k - 1 - j : ℕ) : ℝ) * P.Γ := by
        rw [hsum, P.viewClock_add]
      have hge_rhs : E.toRawTrace.firstQCTime hj + ((P.k - 1 - j : ℕ) : ℝ) * P.Γ ≤ τk := by
        linarith
      exact ⟨j, hjk, hj, le_antisymm (hle_qc j hjk hj) hge_rhs⟩

/-- Exact equality form of Lemma 3 (`t(v + k) = lemma3RHS v`). -/
theorem lemma3_eq_rhs {v : ℕ} (hv : P.IsInitial v) :
    E.tView (v + P.k) = E.lemma3RHS v := by
  classical
  obtain ⟨hbase, hqc, hcase⟩ := E.lemma3_next_initial_view_time hv
  unfold lemma3RHS
  apply le_antisymm
  · -- `t(v + k) ≤ fold min`
    have hle : ∀ s : Finset ℕ, (∀ j ∈ s, j < P.k) →
        E.tView (v + P.k) ≤ s.fold min (E.tView v + (P.k : ℝ) * P.Γ) (fun j =>
          if hj : E.toRawTrace.HasCorrectQC (v + j) then
            E.toRawTrace.firstQCTime hj + ((P.k - 1 - j : ℕ) : ℝ) * P.Γ
          else E.tView v + (P.k : ℝ) * P.Γ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simpa using hbase
      | insert a s ha ih =>
        intro hs
        rw [Finset.fold_insert ha]
        refine le_min ?_ (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))
        split_ifs with hja
        · exact hqc a (hs a (Finset.mem_insert_self a s)) hja
        · exact hbase
    exact hle (Finset.range P.k) (fun j hj => Finset.mem_range.mp hj)
  · -- `fold min ≤ t(v + k)`
    rcases hcase with h0 | ⟨j, hjk, hj, heq⟩
    · rw [h0]
      have hfold : ∀ s : Finset ℕ, ∀ f : ℕ → ℝ,
          s.fold min (E.tView v + (P.k : ℝ) * P.Γ) f ≤ E.tView v + (P.k : ℝ) * P.Γ := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.fold_insert ha]
          exact le_trans (min_le_right _ _) ih
      exact hfold _ _
    · rw [heq]
      have hmem : ∀ s : Finset ℕ, ∀ f : ℕ → ℝ, j ∈ s →
          s.fold min (E.tView v + (P.k : ℝ) * P.Γ) f ≤ f j := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => intro h; exact absurd h (Finset.notMem_empty j)
        | insert a s ha ih =>
          intro h
          rw [Finset.fold_insert ha]
          rcases Finset.mem_insert.mp h with rfl | h'
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (ih h')
      have := hmem (Finset.range P.k)
        (fun j' => if hj' : E.toRawTrace.HasCorrectQC (v + j') then
          E.toRawTrace.firstQCTime hj' + ((P.k - 1 - j' : ℕ) : ℝ) * P.Γ
        else E.tView v + (P.k : ℝ) * P.Γ)
        (Finset.mem_range.mpr hjk)
      simpa [hj] using this

/-- If `v` is initial and a processor is in a strictly higher view `w` within the same epoch
(`v < w < v + k`) at time `τ`, then it has already received a QC for `w - 1` by time `τ`. -/
private theorem exists_qcRecv_of_view_gt_lt_add_k {v w : ℕ} (hv : P.IsInitial v)
    {q : Fin P.n} {τ : ℝ} (hw : E.toRawTrace.view q τ = some w)
    (hvw : v < w) (hwk : w < v + P.k) :
    ∃ u r, v ≤ u ∧ u + 1 = w ∧ E.qcRecv q u = some r ∧ r ≤ τ := by
  have hnotInit : ¬ P.IsInitial w := by
    have hjlt : w - v < P.k := by omega
    have hjpos : 0 < w - v := by omega
    rw [show w = v + (w - v) by omega]
    exact P.not_isInitial_add hv hjpos hjlt
  rcases E.toRawTrace.view_eq_some_cases hw with ⟨hi, _⟩ | ⟨u, r, heq, hqcu, hr⟩
  · exact absurd hi hnotInit
  · exact ⟨u, r, by omega, heq.symm, hqcu, hr⟩

/-- Unconditional VC broadcast lemma: for any initial view `v` with a correct leader, at least
`t + 1` correct processors send `view v` by time `E.tView v + P.Γ`, and hence `lead(v)` forms and
broadcasts a VC for `v` by time `max E.gst (E.tView v + P.Γ) + E.δ`. -/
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
    refine ⟨hq.1, E.toRawTrace.reachTime q v, ?_, ?_⟩
    · have hτ0 : 0 ≤ E.tView v + P.Γ := by linarith [E.tView_nonneg v, P.hΓ_pos]
      have hclk_q : P.viewClock v ≤ E.toRawTrace.clock q (E.tView v + P.Γ) := by
        have hmono := E.toRawTrace.clock_mono_add q (show E.tView v ≤ E.tView v + P.Γ by
          linarith [P.hΓ_pos])
        linarith
      have hreach_le : E.toRawTrace.reachTime q v ≤ E.tView v + P.Γ :=
        E.toRawTrace.reachTime_le_of_clock_ge hτ0 hclk_q
      have hge_clk := E.toRawTrace.viewClock_le_clock_reachTime q v
      obtain ⟨w, hw, hvw⟩ := E.toRawTrace.le_view_of_isInitial_clock_le hv hge_clk
      have hw_eq : w = v := by
        by_contra hne
        have hlt : v < w := by omega
        by_cases hwk : w < v + P.k
        · obtain ⟨u, r, huv, heq, hqcu, hr⟩ :=
            E.exists_qcRecv_of_view_gt_lt_add_k hv hw (by omega) hwk
          have huk : u < v + P.k := by omega
          have hr_le : r ≤ E.tView v + P.Γ := le_trans hr hreach_le
          rcases eq_or_lt_of_le huv with rfl | hult
          · exact absurd hr_le (not_le.mpr (hqc q hq.1 r hqcu))
          · set j := u - v
            have hjpos : 0 < j := by omega
            have hjk : j < P.k := by omega
            have hu_eq : u = v + j := by omega
            rw [hu_eq] at hqcu
            have hj : E.toRawTrace.HasCorrectQC (v + j) :=
              E.toRawTrace.hasCorrectQC_of_qcRecv hq.1 hqcu
            obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hv hjpos hjk hj
            obtain ⟨q₀, hq₀, hqc₀⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime h0
            have hsj_le : E.toRawTrace.firstQCTime hj ≤ r :=
              E.toRawTrace.firstQCTime_le hj hq.1 hqcu
            have h0lt : E.toRawTrace.firstQCTime h0 < E.tView v + P.Γ :=
              lt_of_lt_of_le (lt_of_lt_of_le hs0_lt hsj_le) hr_le
            exact absurd (le_of_lt h0lt) (not_le.mpr (hqc q₀ hq₀ _ hqc₀))
        · push Not at hwk
          have hreach_k : E.tView (v + P.k) ≤ E.toRawTrace.reachTime q v := by
            have hclk_k : P.viewClock (v + P.k) ≤
                E.toRawTrace.clock q (E.toRawTrace.reachTime q v) :=
              le_trans (P.viewClock_le_iff.mpr hwk) (E.toRawTrace.view_eq_some_clock_ge hw)
            exact le_trans (E.tView_le hq.1 (v + P.k))
              (E.toRawTrace.reachTime_le_of_clock_ge (E.toRawTrace.reachTime_nonneg q v) hclk_k)
          have htk_le : E.tView (v + P.k) ≤ E.tView v + P.Γ := le_trans hreach_k hreach_le
          obtain ⟨_, _, hcase⟩ := E.lemma3_next_initial_view_time hv
          rcases hcase with hbase | ⟨j, hjk, hj, hjeq⟩
          · have hk3 : (3 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk
            nlinarith [P.hΓ_pos]
          · have hsj_le : E.toRawTrace.firstQCTime hj ≤ E.tView v + P.Γ := by
              have hdiff0 : 0 ≤ ((P.k - 1 - j : ℕ) : ℝ) * P.Γ :=
                mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.hΓ_pos)
              linarith
            rcases Nat.eq_zero_or_pos j with rfl | hjpos
            · obtain ⟨q₀, hq₀, hqc₀⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime hj
              exact absurd hsj_le (not_le.mpr (hqc q₀ hq₀ _ hqc₀))
            · obtain ⟨h0, hs0_lt⟩ := E.firstQCTime_epoch_lt hv hjpos hjk hj
              obtain ⟨q₀, hq₀, hqc₀⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime h0
              have h0lt : E.toRawTrace.firstQCTime h0 < E.tView v + P.Γ :=
                lt_of_lt_of_le hs0_lt hsj_le
              exact absurd (le_of_lt h0lt) (not_le.mpr (hqc q₀ hq₀ _ hqc₀))
      rw [hw_eq] at hw
      exact (E.hviewMsg_rule q v (E.toRawTrace.reachTime q v) hq.1).mpr ⟨hv, rfl, hw⟩
    · have hτ0 : 0 ≤ E.tView v + P.Γ := by linarith [E.tView_nonneg v, P.hΓ_pos]
      have hmono := E.toRawTrace.clock_mono_add q (show E.tView v ≤ E.tView v + P.Γ by
        linarith [P.hΓ_pos])
      exact E.toRawTrace.reachTime_le_of_clock_ge hτ0 (by linarith)

/-- Unconditional VC broadcast bound: for every initial view `v` with a correct leader, `lead(v)`
forms and broadcasts a VC for `v` by `max E.gst (E.tView v + P.Γ) + E.δ`. -/
theorem initial_view_vc_sent_by {v : ℕ} (hv : P.IsInitial v) (hlead : P.lead v ∉ E.byzantine) :
    ∃ ts, E.vcSent v = some ts ∧ ts ≤ max E.gst (E.tView v + P.Γ) + E.δ := by
  obtain ⟨S, hScard, hSmsgs⟩ := E.initial_view_msgs_by hv
  refine E.hvc_form v S (max E.gst (E.tView v + P.Γ) + E.δ) hv hlead hScard ?_
  intro q hq
  obtain ⟨hqcorr, ts, hsent, hts_le⟩ := hSmsgs q hq
  obtain ⟨trv, hrecv, _, htrv_le⟩ := E.hviewMsg_delivery q v ts hqcorr hlead hsent
  exact ⟨trv, hrecv, le_trans htrv_le (by
    have : max E.gst ts ≤ max E.gst (E.tView v + P.Γ) := max_le_max_left E.gst hts_le
    linarith)⟩

/-- Inductive invariant for Lemma 4 at stage `m ≤ k - 2`. -/
private def Lemma4Inv {v : ℕ} (m : ℕ) : Prop :=
  (∀ j < m,
    ∃ (tp : ℝ) (hj : E.toRawTrace.HasCorrectQC (v + j)),
      E.qcProd (v + j) = some tp ∧
      tp ≤ E.toRawTrace.firstQCTime hj ∧
      E.toRawTrace.firstQCTime hj ≤ E.tView (v + P.k) ∧
      E.toRawTrace.firstQCTime hj ≤ E.tView v + P.Γ + 2 * E.δ + ((j + 1 : ℕ) : ℝ) * P.Γ ∧
      ∀ q, q ∉ E.byzantine →
        ∃ r, E.qcRecv q (v + j) = some r ∧
          r ≤ E.tView v + P.Γ + 2 * E.δ + ((j + 1 : ℕ) : ℝ) * P.Γ + E.δ) ∧
  (∃ τ : ℝ, E.gst ≤ τ ∧
    (∀ q, q ∉ E.byzantine → ∃ w, E.toRawTrace.view q τ = some w ∧ v + m ≤ w) ∧
    τ ≤ E.tView v + P.Γ + 2 * E.δ + (m : ℝ) * P.Γ ∧
    ∀ i < m, ∀ hi : E.toRawTrace.HasCorrectQC (v + i),
      τ ≤ E.toRawTrace.firstQCTime hi + E.δ + ((m - 1 - i : ℕ) : ℝ) * P.Γ)

private theorem firstQCTime_le_tView_add_k_of_bounds {v j : ℕ} (hv : P.IsInitial v)
    (hjk : j < P.k) (hj : E.toRawTrace.HasCorrectQC (v + j))
    (hbase : E.toRawTrace.firstQCTime hj ≤ E.tView v + (P.k : ℝ) * P.Γ)
    (hprev : ∀ i < j, ∀ hi : E.toRawTrace.HasCorrectQC (v + i),
      E.toRawTrace.firstQCTime hj ≤ E.toRawTrace.firstQCTime hi + ((P.k - 1 - i : ℕ) : ℝ) * P.Γ) :
    E.toRawTrace.firstQCTime hj ≤ E.tView (v + P.k) := by
  obtain ⟨_, _, hcase⟩ := E.lemma3_next_initial_view_time hv
  rcases hcase with h0 | ⟨i, hik, hi, hieq⟩
  · linarith
  · rw [hieq]
    have hdiff0 : 0 ≤ ((P.k - 1 - i : ℕ) : ℝ) * P.Γ :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.hΓ_pos)
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hprev i hij hi
    · linarith
    · obtain ⟨hj', hsj_lt⟩ := E.firstQCTime_epoch_lt hv hji hik hi
      have hseq : E.toRawTrace.firstQCTime hj = E.toRawTrace.firstQCTime hj' := rfl
      linarith

private theorem lemma4_inv_zero {v : ℕ} (hv : P.IsInitial v)
    (hlead : P.lead v ∉ E.byzantine) (hgst : E.gst ≤ E.tView v) :
    E.Lemma4Inv (v := v) 0 := by
  refine ⟨fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
  obtain ⟨ts, hvcSent, hts_le⟩ := E.initial_view_vc_sent_by hv hlead
  have hmax : max E.gst (E.tView v + P.Γ) = E.tView v + P.Γ :=
    max_eq_right (by linarith [P.hΓ_pos])
  rw [hmax] at hts_le
  set τ₀ := E.tView v + P.Γ + 2 * E.δ
  refine ⟨τ₀, by linarith [P.hΓ_pos, E.hδ_pos], ?_, by simp [τ₀], fun i hi => by omega⟩
  intro q hq
  obtain ⟨_, hrcvs⟩ := E.hvc_broadcast v ts hlead hvcSent
  obtain ⟨r, hvcq, hr_le⟩ := hrcvs q hq
  have hr_le_τ₀ : r ≤ τ₀ := by
    have hmaxts : max E.gst ts ≤ E.tView v + P.Γ + E.δ :=
      max_le (by linarith [P.hΓ_pos, E.hδ_pos]) hts_le
    linarith
  have hclk : P.viewClock v ≤ E.toRawTrace.clock q τ₀ := by
    have := E.toRawTrace.vc_le_clock hvcq hr_le_τ₀
    linarith
  obtain ⟨w, hw, hvw⟩ := E.toRawTrace.le_view_of_isInitial_clock_le hv hclk
  exact ⟨w, hw, by simpa using hvw⟩

private theorem lemma4_inv_step {v m : ℕ} (hv : P.IsInitial v)
    (hlead : P.lead v ∉ E.byzantine) (hgst : E.gst ≤ E.tView v)
    (hm : m < P.k - 2) (hinv : E.Lemma4Inv (v := v) m) :
    E.Lemma4Inv (v := v) (m + 1) ∨
      (m + 2 ≤ P.k - 2 ∧ E.Lemma4Inv (v := v) (m + 2)) ∨
      (m + 1 = P.k - 2 ∧ ∀ j < P.k - 2,
        ∃ (tp : ℝ) (hj : E.toRawTrace.HasCorrectQC (v + j)),
          E.qcProd (v + j) = some tp ∧
          tp ≤ E.toRawTrace.firstQCTime hj ∧
          E.toRawTrace.firstQCTime hj ≤ E.tView (v + P.k) ∧
          E.toRawTrace.firstQCTime hj ≤ E.tView v + P.Γ + 2 * E.δ + ((j + 1 : ℕ) : ℝ) * P.Γ ∧
          ∀ q, q ∉ E.byzantine →
            ∃ r, E.qcRecv q (v + j) = some r ∧
              r ≤ E.tView v + P.Γ + 2 * E.δ + ((j + 1 : ℕ) : ℝ) * P.Γ + E.δ) := by
  obtain ⟨hprev_qc, τ, hτ_gst, hτ_view, hτ_upper, hτ_prev⟩ := hinv
  have hmk : m < P.k := by omega
  have hleadm : P.lead (v + m) ∉ E.byzantine := by rwa [P.lead_add_of_lt hv hmk]
  have hτ_plus_Γ_le_k : τ + P.Γ ≤ E.tView v + (P.k : ℝ) * P.Γ := by
    have h2δ : 2 * E.δ ≤ P.Γ := E.two_mul_δ_le_Γ
    have hcast : ((m + 3 : ℕ) : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast (show m + 3 ≤ P.k by omega)
    have hcast' : (m : ℝ) + 3 ≤ (P.k : ℝ) := by push_cast at hcast; exact hcast
    nlinarith [P.hΓ_pos]
  have hτ_plus_xδ_le_Γ : τ + P.x * E.δ ≤ τ + P.Γ := by linarith [E.x_mul_δ_le_Γ]
  -- Helper: check `s_i + (k - 1 - i) * Γ ≥ τ + Γ` for every `i < m`
  have hprev_slack : ∀ i < m, ∀ hi : E.toRawTrace.HasCorrectQC (v + i),
      τ + P.Γ ≤ E.toRawTrace.firstQCTime hi + ((P.k - 1 - i : ℕ) : ℝ) * P.Γ := by
    intro i him hi
    have h1 := hτ_prev i him hi
    have hδ_le : E.δ ≤ P.Γ := le_of_lt E.δ_lt_Γ
    have hnat : (m - 1 - i) + 2 ≤ P.k - 1 - i := by omega
    have hcast : ((m - 1 - i : ℕ) : ℝ) + 2 ≤ ((P.k - 1 - i : ℕ) : ℝ) := by
      have : (((m - 1 - i) + 2 : ℕ) : ℝ) ≤ ((P.k - 1 - i : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at this
      exact this
    nlinarith [P.hΓ_pos]
  -- Case 1: Some correct processor already saw a QC for `v + m` at or before `τ`
  by_cases hseen : ∃ hm_qc : E.toRawTrace.HasCorrectQC (v + m), E.toRawTrace.firstQCTime hm_qc ≤ τ
  · left
    obtain ⟨hm_qc, hsm_le⟩ := hseen
    obtain ⟨p, hp, hqcp⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime hm_qc
    obtain ⟨tp, hprod, htp_le⟩ := E.hqc_honest_origin p (v + m) _ hp hleadm hqcp
    obtain ⟨_, hrcvs⟩ := E.hqc_prod_valid (v + m) tp hleadm hprod
    have hsm_le_tk : E.toRawTrace.firstQCTime hm_qc ≤ E.tView (v + P.k) :=
      E.firstQCTime_le_tView_add_k_of_bounds hv hmk hm_qc
        (by linarith [P.hΓ_pos])
        (fun i him hi => le_trans (by linarith [P.hΓ_pos]) (hprev_slack i him hi))
    have hsm_upper :
        E.toRawTrace.firstQCTime hm_qc ≤ E.tView v + P.Γ + 2 * E.δ + ((m + 1 : ℕ) : ℝ) * P.Γ := by
      push_cast
      linarith [P.hΓ_pos]
    have htp_gst : E.gst ≤ max E.gst tp := le_max_left _ _
    have hmax_tp : max E.gst tp ≤ E.toRawTrace.firstQCTime hm_qc := by
      refine max_le ?_ htp_le
      have htv_le_sm : E.tView v ≤ E.toRawTrace.firstQCTime hm_qc := by
        obtain ⟨S, hSc, hSsign⟩ := E.hqc_unforgeable p (v + m) _ hp hqcp
        obtain ⟨q, hq⟩ := Finset.card_pos.mp
          (by have := card_correct_quorum_ge E.hbyz hSc; omega : 0 < (S \ E.byzantine).card)
        simp only [Finset.mem_sdiff] at hq
        obtain ⟨ts, hts0, hts_lt, hqview⟩ := hSsign q hq.1 hq.2
        have hclk : P.viewClock v ≤ E.toRawTrace.clock q ts :=
          le_trans (P.viewClock_le_iff.mpr (Nat.le_add_right v m))
            (E.toRawTrace.view_eq_some_clock_ge hqview)
        have := E.tView_le hq.2 v
        have := E.toRawTrace.reachTime_le_of_clock_ge hts0 hclk
        linarith
      linarith
    set τ' := E.toRawTrace.firstQCTime hm_qc + E.δ
    refine ⟨?_, τ', by linarith [E.hδ_pos], ?_, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
      · exact hprev_qc j hjm
      · refine ⟨tp, hm_qc, hprod, htp_le, hsm_le_tk, hsm_upper, fun q hq => ?_⟩
        obtain ⟨r, hqcr, _, hr_le⟩ := hrcvs q hq
        exact ⟨r, hqcr, by linarith⟩
    · intro q hq
      obtain ⟨r, hqcr, _, hr_le⟩ := hrcvs q hq
      exact E.toRawTrace.le_view_of_qcRecv hqcr (by linarith)
    · push_cast
      linarith [E.δ_lt_Γ]
    · intro i hi hi_qc
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with him | rfl
      · have h1 := hτ_prev i him hi_qc
        have hnat : (m - 1 - i) + 1 = m - i := by omega
        have hcast : ((m - i : ℕ) : ℝ) = ((m - 1 - i : ℕ) : ℝ) + 1 := by
          rw [← hnat]; push_cast; ring
        have : m + 1 - 1 - i = m - i := by omega
        rw [this, hcast]
        linarith [E.δ_lt_Γ]
      · have : i + 1 - 1 - i = 0 := by omega
        rw [this]
        have hseq : E.toRawTrace.firstQCTime hi_qc = E.toRawTrace.firstQCTime hm_qc := rfl
        simp [τ', hseq]
  · -- Case 2/3: No correct processor has seen a QC for `v + m` at or before `τ`
    push Not at hseen
    -- Check if all correct processors remain in view `v + m` on `[τ, τ + x * δ)` until QC
    by_cases hstay : ∀ q ∈ correctSet P E.byzantine, ∀ τ', τ ≤ τ' → τ' < τ + P.x * E.δ →
        (∀ r, E.qcRecv q (v + m) = some r → τ' < r) →
        E.toRawTrace.view q τ' = some (v + m)
    · -- Case 2: View completion fires at `τ`!
      left
      obtain ⟨tp, hprod, htp_le, hall⟩ := E.hview_completion (v + m) τ (correctSet P E.byzantine)
        hleadm hτ_gst (card_correctSet_ge E.hbyz)
        (fun q hq => mem_correctSet_iff.mp hq)
        hstay
      obtain ⟨q₀, hq₀⟩ := correctSet_nonempty E.hbyz
      rw [mem_correctSet_iff] at hq₀
      obtain ⟨r₀, hqc₀, hr₀_le⟩ := hall q₀ hq₀
      have hm_qc : E.toRawTrace.HasCorrectQC (v + m) :=
        E.toRawTrace.hasCorrectQC_of_qcRecv hq₀ hqc₀
      have hsm_le_xδ : E.toRawTrace.firstQCTime hm_qc ≤ τ + P.x * E.δ :=
        le_trans (E.toRawTrace.firstQCTime_le hm_qc hq₀ hqc₀) hr₀_le
      have htp_le_sm : tp ≤ E.toRawTrace.firstQCTime hm_qc := by
        obtain ⟨p, hp, hqcp⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime hm_qc
        obtain ⟨tp', hprod', htp'_le⟩ := E.hqc_honest_origin p (v + m) _ hp hleadm hqcp
        rw [hprod] at hprod'
        injection hprod' with heq
        rwa [← heq] at htp'_le
      have hsm_le_tk : E.toRawTrace.firstQCTime hm_qc ≤ E.tView (v + P.k) :=
        E.firstQCTime_le_tView_add_k_of_bounds hv hmk hm_qc
          (by linarith) (fun i him hi => le_trans (by linarith) (hprev_slack i him hi))
      have hsm_upper :
          E.toRawTrace.firstQCTime hm_qc ≤ E.tView v + P.Γ + 2 * E.δ + ((m + 1 : ℕ) : ℝ) * P.Γ := by
        push_cast; linarith
      obtain ⟨_, hrcvs⟩ := E.hqc_prod_valid (v + m) tp hleadm hprod
      have hmax_tp : max E.gst tp ≤ E.toRawTrace.firstQCTime hm_qc := by
        refine max_le ?_ htp_le_sm
        exact le_trans hτ_gst (le_of_lt (hseen hm_qc))
      set τ' := min (τ + P.Γ) (E.toRawTrace.firstQCTime hm_qc + E.δ)
      refine ⟨?_, τ',
        le_min (by linarith [P.hΓ_pos]) (by linarith [hseen hm_qc, E.hδ_pos]), ?_, ?_, ?_⟩
      · intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | rfl
        · exact hprev_qc j hjm
        · refine ⟨tp, hm_qc, hprod, htp_le_sm, hsm_le_tk, hsm_upper, fun q hq => ?_⟩
          obtain ⟨r, hqcr, hr_le⟩ := hall q hq
          exact ⟨r, hqcr, by push_cast; linarith [E.hδ_pos]⟩
      · intro q hq
        obtain ⟨r, hqcr, hr_le_xδ⟩ := hall q hq
        obtain ⟨r', hqcr', _, hr'_le⟩ := hrcvs q hq
        rw [hqcr] at hqcr'
        injection hqcr' with hreq
        subst hreq
        exact E.toRawTrace.le_view_of_qcRecv hqcr (le_min (by linarith) (by linarith))
      · have : τ' ≤ τ + P.Γ := min_le_left _ _
        push_cast; linarith
      · intro i hi hi_qc
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with him | rfl
        · have h1 := hτ_prev i him hi_qc
          have h2 : τ' ≤ τ + P.Γ := min_le_left _ _
          have hnat : (m - 1 - i) + 1 = m - i := by omega
          have hcast : ((m - i : ℕ) : ℝ) = ((m - 1 - i : ℕ) : ℝ) + 1 := by
            rw [← hnat]; push_cast; ring
          have : m + 1 - 1 - i = m - i := by omega
          rw [this, hcast]
          linarith
        · have : i + 1 - 1 - i = 0 := by omega
          rw [this]
          have hseq : E.toRawTrace.firstQCTime hi_qc = E.toRawTrace.firstQCTime hm_qc := rfl
          simp [τ', hseq]
    · -- Case 3: Some correct processor left `v + m` early, forcing `s_{m+1} < τ + x * δ`!
      push Not at hstay
      obtain ⟨q, hqmem, τ', hτ_le_τ', hτ'_lt, hno_qc, hview_ne⟩ := hstay
      rw [mem_correctSet_iff] at hqmem
      obtain ⟨w₀, hw₀, hvw₀⟩ := hτ_view q hqmem
      obtain ⟨w, hw, hw₀_le⟩ := E.toRawTrace.view_isSome_of_le hτ_le_τ' hw₀
      have hwm_gt : v + m < w := by
        have : v + m ≤ w := le_trans hvw₀ hw₀_le
        by_contra hle
        have : w = v + m := by omega
        rw [this] at hw
        exact hview_ne hw
      have hm1k : m + 1 < P.k := by omega
      have hsm1_exists : ∃ hm1_qc : E.toRawTrace.HasCorrectQC (v + (m + 1)),
          E.toRawTrace.firstQCTime hm1_qc ≤ τ' := by
        by_cases hwk : w < v + P.k
        · obtain ⟨u, r, _, heq, hqcu, hr⟩ :=
            E.exists_qcRecv_of_view_gt_lt_add_k hv hw (by omega) hwk
          have hneq : u ≠ v + m := by
            intro hu_eq
            rw [hu_eq] at hqcu
            exact absurd hr (not_le.mpr (hno_qc r hqcu))
          have hu_ge : v + (m + 1) ≤ u := by omega
          have huk : u < v + P.k := by omega
          set d := u - v
          have hdk : d < P.k := by omega
          have hu_eq : u = v + d := by omega
          rw [hu_eq] at hqcu
          have hd_qc : E.toRawTrace.HasCorrectQC (v + d) :=
            E.toRawTrace.hasCorrectQC_of_qcRecv hqmem hqcu
          have hsd_le : E.toRawTrace.firstQCTime hd_qc ≤ τ' :=
            le_trans (E.toRawTrace.firstQCTime_le hd_qc hqmem hqcu) hr
          rcases eq_or_lt_of_le (show m + 1 ≤ d by omega) with hd_eq | hlt
          · have hveq : v + (m + 1) = v + d := by omega
            have hm1 : E.toRawTrace.HasCorrectQC (v + (m + 1)) := by
              rw [hveq]; exact hd_qc
            have hcong := E.toRawTrace.firstQCTime_congr hveq hm1 hd_qc
            exact ⟨hm1, by linarith⟩
          · obtain ⟨hm1, hlt1⟩ := E.firstQCTime_epoch_lt hv hlt hdk hd_qc
            exact ⟨hm1, le_trans (le_of_lt hlt1) hsd_le⟩
        · push Not at hwk
          have hτ'0 : 0 ≤ τ' := le_trans E.hgst (le_trans hτ_gst hτ_le_τ')
          have htk_le : E.tView (v + P.k) ≤ τ' := by
            have hclk :=
              le_trans (P.viewClock_le_iff.mpr hwk) (E.toRawTrace.view_eq_some_clock_ge hw)
            exact le_trans (E.tView_le hqmem (v + P.k))
              (E.toRawTrace.reachTime_le_of_clock_ge hτ'0 hclk)
          obtain ⟨_, _, hcase⟩ := E.lemma3_next_initial_view_time hv
          rcases hcase with hbase | ⟨i, hik, hi, hieq⟩
          · linarith
          · have hi_ge : m + 1 ≤ i := by
              by_contra hlt
              push Not at hlt
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with him | rfl
              · have := hprev_slack i him hi
                linarith
              · have hsm_gt : τ < E.toRawTrace.firstQCTime hi := hseen hi
                have h2 : (2 : ℝ) ≤ ((P.k - 1 - i : ℕ) : ℝ) := by
                  exact_mod_cast (show 2 ≤ P.k - 1 - i by omega)
                nlinarith [P.hΓ_pos]
            have hsi_le : E.toRawTrace.firstQCTime hi ≤ τ' := by
              have hdiff0 : 0 ≤ ((P.k - 1 - i : ℕ) : ℝ) * P.Γ :=
                mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.hΓ_pos)
              linarith
            rcases eq_or_lt_of_le hi_ge with rfl | hlt
            · exact ⟨hi, hsi_le⟩
            · obtain ⟨hm1, hlt1⟩ := E.firstQCTime_epoch_lt hv hlt hik hi
              exact ⟨hm1, le_trans (le_of_lt hlt1) hsi_le⟩
      obtain ⟨hm1_qc, hsm1_le_τ'⟩ := hsm1_exists
      have hsm1_lt_xδ : E.toRawTrace.firstQCTime hm1_qc < τ + P.x * E.δ :=
        lt_of_le_of_lt hsm1_le_τ' hτ'_lt
      obtain ⟨hm_qc, hsm_lt_sm1⟩ := E.firstQCTime_epoch_lt hv (Nat.lt_succ_self m) hm1k hm1_qc
      have hleadm1 : P.lead (v + (m + 1)) ∉ E.byzantine := by rwa [P.lead_add_of_lt hv hm1k]
      obtain ⟨p_m, hp_m, hqcp_m⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime hm_qc
      obtain ⟨tp_m, hprod_m, htp_m_le⟩ := E.hqc_honest_origin p_m (v + m) _ hp_m hleadm hqcp_m
      obtain ⟨_, hrcvs_m⟩ := E.hqc_prod_valid (v + m) tp_m hleadm hprod_m
      obtain ⟨p_m1, hp_m1, hqcp_m1⟩ := E.toRawTrace.exists_correct_qcRecv_eq_firstQCTime hm1_qc
      obtain ⟨tp_m1, hprod_m1, htp_m1_le⟩ :=
        E.hqc_honest_origin p_m1 (v + (m + 1)) _ hp_m1 hleadm1 hqcp_m1
      obtain ⟨_, hrcvs_m1⟩ := E.hqc_prod_valid (v + (m + 1)) tp_m1 hleadm1 hprod_m1
      have hsm_le_tk : E.toRawTrace.firstQCTime hm_qc ≤ E.tView (v + P.k) :=
        E.firstQCTime_le_tView_add_k_of_bounds hv hmk hm_qc
          (by linarith) (fun i him hi => le_trans (by linarith) (hprev_slack i him hi))
      have hsm_upper :
          E.toRawTrace.firstQCTime hm_qc ≤ E.tView v + P.Γ + 2 * E.δ + ((m + 1 : ℕ) : ℝ) * P.Γ := by
        push_cast; linarith
      have hmax_tpm : max E.gst tp_m ≤ E.toRawTrace.firstQCTime hm_qc :=
        max_le (le_trans hτ_gst (le_of_lt (hseen hm_qc))) htp_m_le
      have hmax_tpm1 : max E.gst tp_m1 ≤ E.toRawTrace.firstQCTime hm1_qc :=
        max_le (le_trans hτ_gst (le_trans (le_of_lt (hseen hm_qc)) (le_of_lt hsm_lt_sm1))) htp_m1_le
      -- Split on whether `m + 1 = P.k - 2` or `m + 2 ≤ P.k - 2`
      by_cases hlast : m + 1 = P.k - 2
      · right; right
        refine ⟨hlast, fun j hj => ?_⟩
        have hj' : j < m + 1 := by omega
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with hjm | rfl
        · exact hprev_qc j hjm
        · refine ⟨tp_m, hm_qc, hprod_m, htp_m_le, hsm_le_tk, hsm_upper, fun q hq => ?_⟩
          obtain ⟨r, hqcr, _, hr_le⟩ := hrcvs_m q hq
          exact ⟨r, hqcr, by linarith⟩
      · right; left
        have hm2 : m + 2 ≤ P.k - 2 := by omega
        have hsm1_le_tk : E.toRawTrace.firstQCTime hm1_qc ≤ E.tView (v + P.k) := by
          refine E.firstQCTime_le_tView_add_k_of_bounds hv hm1k hm1_qc (by linarith) ?_
          intro i hi hi_qc
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with him | rfl
          · exact le_trans (by linarith) (hprev_slack i him hi_qc)
          · have hsm_gt : τ < E.toRawTrace.firstQCTime hi_qc := hseen hi_qc
            have h2 : (2 : ℝ) ≤ ((P.k - 1 - i : ℕ) : ℝ) := by
              exact_mod_cast (show 2 ≤ P.k - 1 - i by omega)
            nlinarith [P.hΓ_pos]
        have hsm1_upper :
            E.toRawTrace.firstQCTime hm1_qc ≤
              E.tView v + P.Γ + 2 * E.δ + ((m + 2 : ℕ) : ℝ) * P.Γ := by
          push_cast; linarith [P.hΓ_pos]
        set τ₂ := E.toRawTrace.firstQCTime hm1_qc + E.δ
        refine ⟨hm2, ?_, τ₂, by linarith [hseen hm_qc, hsm_lt_sm1, E.hδ_pos], ?_, ?_, ?_⟩
        · intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm1 | rfl
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjm1) with hjm | rfl
            · exact hprev_qc j hjm
            · refine ⟨tp_m, hm_qc, hprod_m, htp_m_le, hsm_le_tk, hsm_upper, fun q hq => ?_⟩
              obtain ⟨r, hqcr, _, hr_le⟩ := hrcvs_m q hq
              exact ⟨r, hqcr, by linarith⟩
          · refine ⟨tp_m1, hm1_qc, hprod_m1, htp_m1_le, hsm1_le_tk, hsm1_upper, fun q hq => ?_⟩
            obtain ⟨r, hqcr, _, hr_le⟩ := hrcvs_m1 q hq
            exact ⟨r, hqcr, by linarith⟩
        · intro q hq
          obtain ⟨r, hqcr, _, hr_le⟩ := hrcvs_m1 q hq
          have : v + (m + 1) + 1 = v + (m + 2) := by omega
          rw [← this]
          exact E.toRawTrace.le_view_of_qcRecv hqcr (by linarith)
        · push_cast
          linarith [E.δ_lt_Γ]
        · intro i hi hi_qc
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with him1 | rfl
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp him1) with him | rfl
            · have h1 := hτ_prev i him hi_qc
              have hnat : (m - 1 - i) + 2 = m + 2 - 1 - i := by omega
              have hcast : ((m + 2 - 1 - i : ℕ) : ℝ) = ((m - 1 - i : ℕ) : ℝ) + 2 := by
                rw [← hnat]; push_cast; ring
              rw [hcast]
              linarith [E.δ_lt_Γ]
            · have h1 : i + 2 - 1 - i = 1 := by omega
              rw [h1]
              have hsm_gt : τ < E.toRawTrace.firstQCTime hi_qc := hseen hi_qc
              push_cast
              linarith
          · have h1 : m + 2 - 1 - (m + 1) = 0 := by omega
            rw [h1]
            have hseq : E.toRawTrace.firstQCTime hi_qc = E.toRawTrace.firstQCTime hm1_qc := rfl
            simp [τ₂, hseq]

private theorem lemma4_run {v : ℕ} (hv : P.IsInitial v)
    (hlead : P.lead v ∉ E.byzantine) (hgst : E.gst ≤ E.tView v) :
    ∀ d : ℕ, ∀ m : ℕ, m + d = P.k - 2 → E.Lemma4Inv (v := v) m →
      ∀ j < P.k - 2,
        ∃ (tp : ℝ) (hj : E.toRawTrace.HasCorrectQC (v + j)),
          E.qcProd (v + j) = some tp ∧
          tp ≤ E.toRawTrace.firstQCTime hj ∧
          E.toRawTrace.firstQCTime hj ≤ E.tView (v + P.k) ∧
          E.toRawTrace.firstQCTime hj ≤ E.tView v + P.Γ + 2 * E.δ + ((j + 1 : ℕ) : ℝ) * P.Γ ∧
          ∀ q, q ∉ E.byzantine →
            ∃ r, E.qcRecv q (v + j) = some r ∧
              r ≤ E.tView v + P.Γ + 2 * E.δ + ((j + 1 : ℕ) : ℝ) * P.Γ + E.δ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m hmd hinv
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · have hm_eq : m = P.k - 2 := by omega
      rw [← hm_eq]
      exact hinv.1
    · have hmlt : m < P.k - 2 := by omega
      rcases E.lemma4_inv_step hv hlead hgst hmlt hinv with h1 | ⟨hm2, h2⟩ | ⟨_, hdone⟩
      · exact ih (d - 1) (by omega) (m + 1) (by omega) h1
      · exact ih (d - 2) (by omega) (m + 2) (by omega) h2
      · exact hdone

/-- **Lemma 4 (repaired)** (`\label{lem4}`, Section 4 lines 479–484 of `arXiv:2301.09881`):
if `v` is initial, `lead(v)` is correct, and `t(v) ≥ GST`, then for every `j ∈ [0, k - 2)`:
1. `lead(v)` produces a QC for `v + j` at some time `tp ≤ s_j ≤ t(v + k)`;
2. the first receipt time satisfies `s_j ≤ t(v) + Γ + 2 * δ + (j + 1) * Γ ≤ t(v) + k * Γ`; and
3. every correct processor receives a QC for `v + j` by `t(v) + Γ + 2 * δ + (j + 1) * Γ + δ`.

See `Witnesses.counterexample_lemma4_fast_quorum` for why the literal phrasing "all correct
processors see QCs before entering `v + k`" requires this fast-quorum clarification. -/
theorem lemma4_honest_leader_qcs {v : ℕ} (hv : P.IsInitial v)
    (hlead : P.lead v ∉ E.byzantine) (hgst : E.gst ≤ E.tView v)
    {j : ℕ} (hjlt : j < P.k - 2) :
    ∃ (tp : ℝ) (hj : E.toRawTrace.HasCorrectQC (v + j)),
      E.qcProd (v + j) = some tp ∧
      tp ≤ E.toRawTrace.firstQCTime hj ∧
      E.toRawTrace.firstQCTime hj ≤ E.tView (v + P.k) ∧
      E.toRawTrace.firstQCTime hj ≤ E.tView v + P.Γ + 2 * E.δ + ((j + 1 : ℕ) : ℝ) * P.Γ ∧
      E.toRawTrace.firstQCTime hj ≤ E.tView v + (P.k : ℝ) * P.Γ ∧
      ∀ q, q ∉ E.byzantine →
        ∃ r, E.qcRecv q (v + j) = some r ∧
          r ≤ E.tView v + P.Γ + 2 * E.δ + ((j + 1 : ℕ) : ℝ) * P.Γ + E.δ := by
  obtain ⟨tp, hj, hprod, htp_le, htk, hupper, hall⟩ :=
    E.lemma4_run hv hlead hgst (P.k - 2) 0 (by omega) (E.lemma4_inv_zero hv hlead hgst) j hjlt
  have hle_kΓ : E.toRawTrace.firstQCTime hj ≤ E.tView v + (P.k : ℝ) * P.Γ := by
    have h2δ : 2 * E.δ ≤ P.Γ := E.two_mul_δ_le_Γ
    have hcast : ((j + 1 : ℕ) : ℝ) + 2 ≤ (P.k : ℝ) := by
      have : ((j + 3 : ℕ) : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast (show j + 3 ≤ P.k by omega)
      push_cast at this ⊢
      linarith
    nlinarith [P.hΓ_pos]
  exact ⟨tp, hj, hprod, htp_le, htk, hupper, hle_kΓ, hall⟩

/-- **View Synchronisation Task Condition (2) (repaired)** (Section 2, line 302 of
`arXiv:2301.09881`): for every initial view `v` with correct leader and `t(v) ≥ GST`, letting
`τ₀ := t(v) + Γ + 2 * δ ≥ GST`, either a QC for `v` is already seen by some correct processor
strictly before `τ₀ + Γ`, or every correct processor stays in view `v` throughout
`[τ₀, τ₀ + Γ)` until seeing a QC for `v`; and in all cases, `lead(v)` produces a QC for `v` by
`t(v) + k * Γ` and every correct processor receives it. -/
theorem view_sync_liveness {v : ℕ} (hv : P.IsInitial v)
    (hlead : P.lead v ∉ E.byzantine) (hgst : E.gst ≤ E.tView v) :
    let τ₀ := E.tView v + P.Γ + 2 * E.δ
    E.gst ≤ τ₀ ∧
    ((∃ h0 : E.toRawTrace.HasCorrectQC v, E.toRawTrace.firstQCTime h0 < τ₀ + P.Γ) ∨
      ∀ q, q ∉ E.byzantine → ∀ τ', τ₀ ≤ τ' → τ' < τ₀ + P.Γ →
        (∀ r, E.qcRecv q v = some r → τ' < r) → E.toRawTrace.view q τ' = some v) ∧
    (∃ tp, E.qcProd v = some tp ∧ tp ≤ E.tView (v + P.k) ∧
      ∀ q, q ∉ E.byzantine →
        ∃ r, E.qcRecv q v = some r ∧ r ≤ E.tView v + (P.k : ℝ) * P.Γ + E.δ) := by
  have hk0 : 0 < P.k - 2 := by have := P.hk; omega
  obtain ⟨tp, h0, hprod, htp_le, htk, hupper, hle_kΓ, hall⟩ :=
    E.lemma4_honest_leader_qcs hv hlead hgst hk0
  have h0' : E.toRawTrace.HasCorrectQC v := h0
  have hprod' : E.qcProd v = some tp := hprod
  have htp_le' : tp ≤ E.toRawTrace.firstQCTime h0' := htp_le
  have htk' : E.toRawTrace.firstQCTime h0' ≤ E.tView (v + P.k) := htk
  have hτ₀_gst : E.gst ≤ E.tView v + P.Γ + 2 * E.δ := by linarith [P.hΓ_pos, E.hδ_pos]
  refine ⟨hτ₀_gst, ?_, tp, hprod', le_trans htp_le' htk', fun q hq => ?_⟩
  · by_cases hlt : E.toRawTrace.firstQCTime h0' < E.tView v + P.Γ + 2 * E.δ + P.Γ
    · exact Or.inl ⟨h0', hlt⟩
    · right
      push Not at hlt
      obtain ⟨_, τ₀, _, hτ₀_view, hτ₀_upper, _⟩ := E.lemma4_inv_zero hv hlead hgst
      intro q hq τ' hτ₀_le hτ'_lt _
      have hτ₀_le' : τ₀ ≤ τ' := by
        simp only [Nat.cast_zero, zero_mul, add_zero] at hτ₀_upper
        linarith
      obtain ⟨w₀, hw₀, hvw₀⟩ := hτ₀_view q hq
      obtain ⟨w, hw, hw₀_le⟩ := E.toRawTrace.view_isSome_of_le hτ₀_le' hw₀
      have hvw : v ≤ w := le_trans (by simpa using hvw₀) hw₀_le
      suffices hwv : w ≤ v by
        rw [le_antisymm hwv hvw] at hw
        exact hw
      by_contra hgt
      push Not at hgt
      by_cases hwk : w < v + P.k
      · obtain ⟨u, r, huv, heq, hqcu, hr⟩ :=
          E.exists_qcRecv_of_view_gt_lt_add_k hv hw hgt hwk
        set d := u - v
        have hdk : d < P.k := by omega
        have hueq : u = v + d := by omega
        rw [hueq] at hqcu
        have hd_qc : E.toRawTrace.HasCorrectQC (v + d) :=
          E.toRawTrace.hasCorrectQC_of_qcRecv hq hqcu
        have hsd_le : E.toRawTrace.firstQCTime hd_qc ≤ τ' :=
          le_trans (E.toRawTrace.firstQCTime_le hd_qc hq hqcu) hr
        rcases Nat.eq_zero_or_pos d with hd0 | hdpos
        · have hcong := E.toRawTrace.firstQCTime_congr (show v = v + d by omega) h0' hd_qc
          linarith
        · obtain ⟨h0'', hs0_lt⟩ := E.firstQCTime_epoch_lt hv hdpos hdk hd_qc
          have : E.toRawTrace.firstQCTime h0' = E.toRawTrace.firstQCTime h0'' := rfl
          linarith
      · push Not at hwk
        have hτ'0 : 0 ≤ τ' := le_trans E.hgst (le_trans hτ₀_gst hτ₀_le)
        have htk_le : E.tView (v + P.k) ≤ τ' := by
          have hclk := le_trans (P.viewClock_le_iff.mpr hwk) (E.toRawTrace.view_eq_some_clock_ge hw)
          exact le_trans (E.tView_le hq (v + P.k))
            (E.toRawTrace.reachTime_le_of_clock_ge hτ'0 hclk)
        obtain ⟨_, _, hcase⟩ := E.lemma3_next_initial_view_time hv
        rcases hcase with hbase | ⟨i, hik, hi, hieq⟩
        · have h2δ : 2 * E.δ ≤ P.Γ := E.two_mul_δ_le_Γ
          have hk3 : (3 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk
          nlinarith [P.hΓ_pos]
        · have hsi_le : E.toRawTrace.firstQCTime hi ≤ τ' := by
            have hdiff0 : 0 ≤ ((P.k - 1 - i : ℕ) : ℝ) * P.Γ :=
              mul_nonneg (Nat.cast_nonneg _) (le_of_lt P.hΓ_pos)
            linarith
          rcases Nat.eq_zero_or_pos i with rfl | hipos
          · have : E.toRawTrace.firstQCTime h0' = E.toRawTrace.firstQCTime hi := rfl
            linarith
          · obtain ⟨h0'', hs0_lt⟩ := E.firstQCTime_epoch_lt hv hipos hik hi
            have : E.toRawTrace.firstQCTime h0' = E.toRawTrace.firstQCTime h0'' := rfl
            linarith
  · obtain ⟨r, hqcr, hr_le⟩ := hall q hq
    have h2δ : 2 * E.δ ≤ P.Γ := E.two_mul_δ_le_Γ
    have hk3 : (3 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast P.hk
    refine ⟨r, hqcr, ?_⟩
    push_cast at hr_le
    nlinarith [P.hΓ_pos]

end FeverExecution

end Papers.arxiv_2301_09881
