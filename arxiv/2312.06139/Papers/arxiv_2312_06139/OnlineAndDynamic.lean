module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prakash Gawas, Antoine Legrain,
   Louis-Martin Rousseau, "Notification Timing for On-Demand Personnel Scheduling",
   arXiv:2312.06139, https://arxiv.org/abs/2312.06139. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06139.BumpModel
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Online Impossibility, Two-Stage Stochastic MIP, and Policy Function Approximations

This module formalizes the online competitive-ratio impossibility theorem, the dynamic stochastic
two-stage formulation (`MIP_{DNTP-S}`), the single-scenario full-information formulation
(`MIP_{NTP2}`), and the Policy Function Approximations (`NA`, `NAW`, `ONP`) from Gawas, Legrain,
and Rousseau, *Notification Timing for On-Demand Personnel Scheduling* (arXiv:2312.06139), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_06139.OnlineObservableState`, `observableAt`, `OnlineNotificationPolicy`,
  `simulateOnlineEpochs`, `onlineSchedule`, `onlineRespondedSet`, `onlineVacancies`,
  `onlinePotentialBumps`: causal discrete-epoch simulation of online notification policies.
* `Papers.arxiv_2312_06139.exists_adversarial_instance_for_online_policy`,
  `online_competitive_ratio_unbounded`: adversarial lower bound and unbounded competitive ratio for
  every causal online policy.
* `Papers.arxiv_2312_06139.cutoffPotentialBumps`, `shiftVacancies`,
  `card_notified_at_le_iff_step_le`, `eqws9_equality_counterexample`: cutoff potential bumps,
  vacancies, and concurrency-cap equivalence vs. equality discrepancy.
* `Papers.arxiv_2312_06139.VerbatimDNTPSRecourse`, `DNTPSRecourse`,
  `dntps_mutual_exclusivity_counterexample`, `waitAndSee_le_dntpsObjective`: two-stage recourse
  formulations, mutual-exclusivity counterexample and repair, and Wait-and-See lower bound.
* `Papers.arxiv_2312_06139.MIPNTP2Solution`, `HasEqwo13Constraint`,
  `mipNTP2_eqwo13_counterexample`, `mipNTP2Objective_ge_of_integer_schedule`: single-scenario
  full-information MIP, incompatibility counterexample with concurrency cap, and integer-schedule
  exactness.
* `Papers.arxiv_2312_06139.notifyAllSchedule`, `nawSchedule`, `cumulativeNotifications`,
  `compileONPThresholds`, `empiricalMeanAggregator`, `onpTargetCount`, `onpSchedule`,
  `onpOnlinePolicy`: static and offline-compiled dynamic threshold policies.

## Source correspondence

* Online vs. offline comparison and adversarial theorem: `pdes.tex`, Section 2.9
  and `appendix.tex`, Proof of Theorem 4.
* Two-stage stochastic model `MIP_{DNTP-S}`: `dntp.tex`, Section 3 (`\label{desc_dntp}`,
  `\label{eqws2}`–`\label{eqws13}`).
* Single-scenario full-information model `MIP_{NTP2}`: `appendix.tex`
  (`\label{eqwo1}`–`\label{eqwo11}`).
* Policy Function Approximations (`NA`, `NAW(η, w)`, `ONP` Algorithm 1): `dntp.tex`, Section 3.2.

## Formalization Notes

* In `dntp.tex`, constraint `\eqref{eqws9}` writes the batch-concurrency bound as equality
  `s_i + 1 = s_{i+W}` rather than inequality `s_i + 1 ≤ s_{i+W}` (as in `\eqref{eqwo9}`);
  waiting additional epochs between batches satisfies the per-epoch cap `≤ W` yet violates
  equality (`eqws9_equality_counterexample`).
* In `dntp.tex`, `MIP_{DNTP-S}` omits `zBar_{iω} + zHat_{iω} ≤ 1`. Without mutual exclusivity,
  setting both binary indicators to `1` turns `(1 - zBar_{iω} + zHat_{iω})` into `1` in
  `\eqref{eqws5}`, disabling the bump constraint and undercounting bumps at zero cost
  (`dntps_mutual_exclusivity_counterexample`).
* In `appendix.tex`, adding `\eqref{eqwo13}` (`s_{i+1} - s_i ≤ H(1 - z_i)` when `r_i ≤ r_{i+1}`)
  forces simultaneous notifications across equal-delay employees, conflicting with the concurrency
  cap `\eqref{eqwo9}` and falsely inducing shift vacancies (`mipNTP2_eqwo13_counterexample`).
-/

public section

namespace Papers.arxiv_2312_06139

/-! ### 1. Causal Online Notification Policies and Adversarial Impossibility -/

/-- Causal information observable by an online algorithm at a discrete epoch: which employees have
been notified and at what epoch, and which have already responded and at what epoch. -/
@[ext]
structure OnlineObservableState (M : ℕ) where
  /-- Notification epoch `some s` if employee `i` has been notified, or `none` otherwise. -/
  notifiedAt : Fin M → Option ℕ
  /-- Response epoch `some e` if employee `i` has responded by the current epoch, or `none`. -/
  respondedAt : Fin M → Option ℕ

/-- Initial observable state before any notifications are sent. -/
def emptyObservableState (M : ℕ) : OnlineObservableState M where
  notifiedAt := fun _ ↦ none
  respondedAt := fun _ ↦ none

/-- Definitional expansion of `emptyObservableState`. -/
theorem emptyObservableState_def (M : ℕ) :
    emptyObservableState M = ⟨fun _ ↦ none, fun _ ↦ none⟩ := by rfl

/-- Observable notification record at `emptyObservableState`. -/
@[simp, grind =] theorem emptyObservableState_notifiedAt (M : ℕ) (i : Fin M) :
    (emptyObservableState M).notifiedAt i = none := by rfl

/-- Observable response record at `emptyObservableState`. -/
@[simp, grind =] theorem emptyObservableState_respondedAt (M : ℕ) (i : Fin M) :
    (emptyObservableState M).respondedAt i = none := by rfl

/-- Causal observable state at epoch `t` given past notification times `notifs` and true response
delays `r`; responses occurring after `t` remain hidden as `none`. -/
def observableAt {M : ℕ} (notifs : Fin M → Option ℕ) (t : ℕ) (r : Fin M → ℕ) :
    OnlineObservableState M where
  notifiedAt := notifs
  respondedAt i :=
    match notifs i with
    | some s => if s + r i ≤ t then some (s + r i) else none
    | none => none

/-- Definitional expansion of `observableAt`. -/
theorem observableAt_def {M : ℕ} (notifs : Fin M → Option ℕ) (t : ℕ) (r : Fin M → ℕ) :
    observableAt notifs t r =
      { notifiedAt := notifs
        respondedAt := fun i ↦
          match notifs i with
          | some s => if s + r i ≤ t then some (s + r i) else none
          | none => none } := by rfl

/-- Notification field of `observableAt`. -/
@[simp, grind =] theorem observableAt_notifiedAt {M : ℕ} (notifs : Fin M → Option ℕ) (t : ℕ)
    (r : Fin M → ℕ) (i : Fin M) :
    (observableAt notifs t r).notifiedAt i = notifs i := by rfl

/-- Response field of `observableAt`. -/
@[simp, grind =] theorem observableAt_respondedAt {M : ℕ} (notifs : Fin M → Option ℕ) (t : ℕ)
    (r : Fin M → ℕ) (i : Fin M) :
    (observableAt notifs t r).respondedAt i =
      match notifs i with
      | some s => if s + r i ≤ t then some (s + r i) else none
      | none => none := by rfl

/-- Before any notification is sent, the epoch-`0` observable state is independent of the true
response delays `r` and equals `emptyObservableState M`. -/
@[simp, grind =] theorem observableAt_zero_empty (M : ℕ) (r : Fin M → ℕ) :
    observableAt (fun _ : Fin M ↦ none) 0 r = emptyObservableState M := by rfl

/-- A causal online notification policy takes the current epoch `t` and causal observable state
and selects the subset of employees to notify at epoch `t`. -/
abbrev OnlineNotificationPolicy (M : ℕ) : Type := ℕ → OnlineObservableState M → Finset (Fin M)

/-- Step-by-step execution of a causal online policy `pol` against response delays `r`:
`simulateOnlineEpochs pol r k` is the notification record after processing epochs `0, ..., k - 1`.
Employees already notified retain their original notification epoch. -/
def simulateOnlineEpochs {M : ℕ} (pol : OnlineNotificationPolicy M) (r : Fin M → ℕ) :
    ℕ → (Fin M → Option ℕ)
  | 0 => fun _ ↦ none
  | t + 1 =>
    let prev := simulateOnlineEpochs pol r t
    let chosen := pol t (observableAt prev t r)
    fun i ↦
      match prev i with
      | some s => some s
      | none => if i ∈ chosen then some t else none

/-- Base-case expansion of `simulateOnlineEpochs` as a function at step `0`. -/
@[simp, grind =] theorem simulateOnlineEpochs_zero_eq {M : ℕ} (pol : OnlineNotificationPolicy M)
    (r : Fin M → ℕ) :
    simulateOnlineEpochs pol r 0 = fun _ ↦ none := by rfl

/-- Recursive step expansion of `simulateOnlineEpochs` at `t + 1`. -/
theorem simulateOnlineEpochs_succ {M : ℕ} (pol : OnlineNotificationPolicy M) (r : Fin M → ℕ)
    (t : ℕ) (i : Fin M) :
    simulateOnlineEpochs pol r (t + 1) i =
      match simulateOnlineEpochs pol r t i with
      | some s => some s
      | none =>
        if i ∈ pol t (observableAt (simulateOnlineEpochs pol r t) t r) then some t else none := by
  rfl

/-- Once an employee is notified at epoch `s`, all subsequent simulation steps preserve `some s`. -/
theorem simulateOnlineEpochs_mono_some {M : ℕ} (pol : OnlineNotificationPolicy M)
    (r : Fin M → ℕ) {t₁ t₂ : ℕ} {i : Fin M} {s : ℕ}
    (h1 : simulateOnlineEpochs pol r t₁ i = some s) (hle : t₁ ≤ t₂) :
    simulateOnlineEpochs pol r t₂ i = some s := by
  induction t₂ with
  | zero =>
    obtain rfl : t₁ = 0 := Nat.le_zero.mp hle
    exact h1
  | succ t₂ ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact h1
    · rw [simulateOnlineEpochs_succ, ih (Nat.le_of_lt_succ hlt)]

/-- Any notification epoch `s` recorded by step `k` satisfies `s < k`. -/
theorem simulateOnlineEpochs_some_lt {M : ℕ} (pol : OnlineNotificationPolicy M) (r : Fin M → ℕ) :
    ∀ (k : ℕ) (i : Fin M) (s : ℕ), simulateOnlineEpochs pol r k i = some s → s < k
  | 0, _, _, h => by simp at h
  | k + 1, i, s, h => by
    rw [simulateOnlineEpochs_succ] at h
    rcases hprev : simulateOnlineEpochs pol r k i with _ | s₀
    · simp only [hprev] at h
      split_ifs at h
      obtain rfl := Option.some.inj h
      exact Nat.lt_succ_self k
    · simp only [hprev] at h
      obtain rfl := Option.some.inj h
      exact Nat.lt_succ_of_lt (simulateOnlineEpochs_some_lt pol r k i s₀ hprev)

/-- If employee `i` is still unnotified at step `k` and later receives notification at epoch `s`,
then `k ≤ s`. -/
theorem le_of_simulateOnlineEpochs_none_some {M : ℕ} (pol : OnlineNotificationPolicy M)
    (r : Fin M → ℕ) {k : ℕ} {i : Fin M} {s : ℕ}
    (hnone : simulateOnlineEpochs pol r k i = none) :
    ∀ {n : ℕ}, simulateOnlineEpochs pol r n i = some s → k ≤ s
  | 0, hsome => by simp at hsome
  | n + 1, hsome => by
    by_cases hnk : n + 1 ≤ k
    · have hcon := simulateOnlineEpochs_mono_some pol r hsome hnk
      rw [hnone] at hcon
      cases hcon
    · rw [simulateOnlineEpochs_succ] at hsome
      rcases hprev : simulateOnlineEpochs pol r n i with _ | s₀
      · simp only [hprev] at hsome
        split_ifs at hsome
        obtain rfl := Option.some.inj hsome
        omega
      · simp only [hprev] at hsome
        obtain rfl := Option.some.inj hsome
        exact le_of_simulateOnlineEpochs_none_some pol r hnone hprev

/-- Notification schedule produced by causal online policy `pol` over epochs `0, 1, ..., H` under
realized response delays `r`. -/
def onlineSchedule {M : ℕ} (pol : OnlineNotificationPolicy M) (H : ℕ) (r : Fin M → ℕ) :
    Fin M → Option ℕ :=
  simulateOnlineEpochs pol r (H + 1)

/-- Definitional expansion of `onlineSchedule`. -/
theorem onlineSchedule_def {M : ℕ} (pol : OnlineNotificationPolicy M) (H : ℕ) (r : Fin M → ℕ) :
    onlineSchedule pol H r = simulateOnlineEpochs pol r (H + 1) := by rfl

/-- Any notification epoch assigned by `onlineSchedule pol H r` is at most `H`. -/
theorem onlineSchedule_some_le {M : ℕ} (pol : OnlineNotificationPolicy M) (H : ℕ) (r : Fin M → ℕ)
    {i : Fin M} {s : ℕ} (h : onlineSchedule pol H r i = some s) : s ≤ H :=
  Nat.lt_succ_iff.mp (simulateOnlineEpochs_some_lt pol r (H + 1) i s h)

/-- Response epoch of employee `i` when notified according to `sched`, defaulting to `0` if
unnotified (guarded by membership in `onlineRespondedSet`). -/
def onlineResponseTime {M : ℕ} (sched : Fin M → Option ℕ) (r : Fin M → ℕ) (i : Fin M) : ℕ :=
  match sched i with
  | some s => s + r i
  | none => 0

/-- Definitional expansion of `onlineResponseTime`. -/
@[simp, grind =] theorem onlineResponseTime_apply {M : ℕ} (sched : Fin M → Option ℕ)
    (r : Fin M → ℕ) (i : Fin M) :
    onlineResponseTime sched r i = match sched i with | some s => s + r i | none => 0 := by rfl
alias onlineResponseTime_def := onlineResponseTime_apply

/-- Evaluation of `onlineResponseTime` when `sched i = some s`. -/
theorem onlineResponseTime_some {M : ℕ} {sched : Fin M → Option ℕ}
    {r : Fin M → ℕ} {i : Fin M} {s : ℕ} (h : sched i = some s) :
    onlineResponseTime sched r i = s + r i := by
  simp [h]

/-- Set of employees who are notified and respond within horizon `H` under `pol` and `r`. -/
def onlineRespondedSet {M : ℕ} (pol : OnlineNotificationPolicy M) (H : ℕ) (r : Fin M → ℕ) :
    Finset (Fin M) :=
  Finset.univ.filter fun i ↦ (onlineSchedule pol H r i).any fun s ↦ decide (s + r i ≤ H)

/-- Membership characterization for `onlineRespondedSet`. -/
@[simp, grind =] theorem mem_onlineRespondedSet {M : ℕ} (pol : OnlineNotificationPolicy M)
    (H : ℕ) (r : Fin M → ℕ) (i : Fin M) :
    i ∈ onlineRespondedSet pol H r ↔
      ∃ s : ℕ, onlineSchedule pol H r i = some s ∧ s + r i ≤ H := by
  unfold onlineRespondedSet
  rw [Finset.mem_filter]
  cases onlineSchedule pol H r i <;> simp

/-- Number of vacant shifts out of `M` shifts when `onlineRespondedSet pol H r` responds within
`H`. -/
def onlineVacancies {M : ℕ} (pol : OnlineNotificationPolicy M) (H : ℕ) (r : Fin M → ℕ) : ℕ :=
  M - (onlineRespondedSet pol H r).card

/-- Definitional expansion of `onlineVacancies`. -/
@[grind =] theorem onlineVacancies_def {M : ℕ} (pol : OnlineNotificationPolicy M) (H : ℕ)
    (r : Fin M → ℕ) :
    onlineVacancies pol H r = M - (onlineRespondedSet pol H r).card := by rfl

/-- Total potential bumps incurred among employees responding within `H` under online policy `pol`
and delays `r`. -/
def onlinePotentialBumps {M : ℕ} (pol : OnlineNotificationPolicy M) (H : ℕ) (r : Fin M → ℕ) : ℕ :=
  ∑ i ∈ onlineRespondedSet pol H r,
    ((onlineRespondedSet pol H r).filter fun j ↦
      i < j ∧
        onlineResponseTime (onlineSchedule pol H r) r j <
          onlineResponseTime (onlineSchedule pol H r) r i).card

/-- Definitional expansion of `onlinePotentialBumps`. -/
@[grind =] theorem onlinePotentialBumps_def {M : ℕ} (pol : OnlineNotificationPolicy M) (H : ℕ)
    (r : Fin M → ℕ) :
    onlinePotentialBumps pol H r =
      ∑ i ∈ onlineRespondedSet pol H r,
        ((onlineRespondedSet pol H r).filter fun j ↦
          i < j ∧
            onlineResponseTime (onlineSchedule pol H r) r j <
              onlineResponseTime (onlineSchedule pol H r) r i).card := by rfl

private theorem sum_card_Ioi_fin_online (M : ℕ) :
    (∑ i : Fin M, (Finset.univ.filter fun j : Fin M ↦ i < j).card) = M.choose 2 := by
  have hsum : (∑ i : Fin M, (Finset.univ.filter fun j : Fin M ↦ i < j).card) =
      ((Finset.univ : Finset (Fin M × Fin M)).filter fun p ↦ p.1 < p.2).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun ⟨i, j⟩ _ ↦ (i, j)) ?_ ?_ ?_
    · rintro ⟨i, j⟩ h; simpa using h
    · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl
    · rintro ⟨i, j⟩ h
      simp only [Finset.mem_filter] at h
      exact ⟨⟨i, j⟩, by simp [h], rfl⟩
  have hpow : (Finset.powersetCard 2 (Finset.univ : Finset (Fin M))).card = M.choose 2 := by
    simp [Finset.card_powersetCard]
  rw [hsum, ← hpow]
  refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin M))) ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_filter] at h
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair h.2.ne⟩
  · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    simp only [Finset.mem_filter, Fin.lt_def] at h₁ h₂
    dsimp only at heq
    have hi₁ : i₁ ∈ ({i₂, j₂} : Finset (Fin M)) := heq ▸ Finset.mem_insert_self i₁ {j₁}
    have hj₁ : j₁ ∈ ({i₂, j₂} : Finset (Fin M)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi₁ hj₁
    ext <;> (dsimp only; omega)
  · intro S hS
    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2 with ⟨a, b, hab, rfl⟩
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact ⟨(a, b), by simp [hlt], rfl⟩
    · exact absurd rfl hab
    · exact ⟨(b, a), by simp [hgt], by ext x; simp [or_comm]⟩

/-- Online potential bumps under any policy and response delays are at most `M.choose 2`. -/
theorem onlinePotentialBumps_le_choose_two {M : ℕ} (pol : OnlineNotificationPolicy M)
    (H : ℕ) (r : Fin M → ℕ) :
    onlinePotentialBumps pol H r ≤ M.choose 2 := by
  rw [onlinePotentialBumps_def, ← sum_card_Ioi_fin_online]
  refine (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact Finset.card_le_card fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩

/-- When an online policy notifies every employee at `s i` with `s i + I.r i ≤ I.H`, its
online potential bumps equal `totalPotentialBumps I s` and its vacancies are zero. -/
theorem onlinePotentialBumps_eq_totalPotentialBumps (I : NTPInstance)
    (pol : OnlineNotificationPolicy I.M) (s : Fin I.M → ℕ)
    (hsched : ∀ i : Fin I.M, onlineSchedule pol I.H I.r i = some (s i))
    (hH : WithinHorizon I s) :
    onlinePotentialBumps pol I.H I.r = totalPotentialBumps I s ∧
      onlineVacancies pol I.H I.r = 0 := by
  have hresp : onlineRespondedSet pol I.H I.r = Finset.univ := by
    ext i
    rw [withinHorizon_iff] at hH
    simp [mem_onlineRespondedSet, hsched i, hH i]
  refine ⟨?_, ?_⟩
  · rw [onlinePotentialBumps_def, totalPotentialBumps_apply, hresp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [potentialBumpsBy_apply]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_potentialBumpSet,
      responseTime_apply, onlineResponseTime_some (hsched j), onlineResponseTime_some (hsched i)]
  · simp [onlineVacancies_def, hresp]

/-- Adversarial online vs. offline lower bound: for every `M ≥ 1`, horizon `H ≥ M`, and causal
online policy `pol`, there exists a response-delay vector `r` with positive delays on which `pol`
either suffers all `M.choose 2` potential bumps or leaves at least one shift vacant, while an
offline schedule for `⟨M, H, r⟩` achieves zero potential bumps and zero vacancies. -/
theorem exists_adversarial_instance_for_online_policy {M H : ℕ} (hM : 1 ≤ M) (hMH : M ≤ H)
    (pol : OnlineNotificationPolicy M) :
    ∃ r : Fin M → ℕ, (∀ i : Fin M, 1 ≤ r i) ∧
      ((onlinePotentialBumps pol H r = M.choose 2 ∧ onlineVacancies pol H r = 0) ∨
        1 ≤ onlineVacancies pol H r) ∧
      (∃ sOff : Fin M → ℕ, IsFeasibleSchedule ⟨M, H, r⟩ sOff ∧
        totalPotentialBumps ⟨M, H, r⟩ sOff = 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  by_cases hall : pol 0 (emptyObservableState (m + 1)) = Finset.univ
  · let r : Fin (m + 1) → ℕ := fun i ↦ H - i.val
    have honline : ∀ i : Fin (m + 1), onlineSchedule pol H r i = some 0 := fun i ↦ by
      rw [onlineSchedule_def]
      refine simulateOnlineEpochs_mono_some pol r ?_ (Nat.succ_le_succ (Nat.zero_le H))
      rw [simulateOnlineEpochs_succ]; simp [hall]
    have hresp : onlineRespondedSet pol H r = Finset.univ := by
      ext i; simp [mem_onlineRespondedSet, honline i, r]
    have hbumps : onlinePotentialBumps pol H r = (m + 1).choose 2 := by
      rw [onlinePotentialBumps_def, hresp, ← sum_card_Ioi_fin_online (m + 1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        onlineResponseTime_some (honline j), onlineResponseTime_some (honline i)]
      refine ⟨fun h ↦ h.1, fun hij ↦ ⟨hij, ?_⟩⟩
      have hi : i.val < m + 1 := i.isLt
      have hj : j.val < m + 1 := j.isLt
      have hij' : i.val < j.val := hij
      dsimp only [r]; omega
    let sOff : Fin (m + 1) → ℕ := fun i ↦ i.val
    refine ⟨r, fun i ↦ by have hi : i.val < m + 1 := i.isLt; dsimp only [r]; omega,
      Or.inl ⟨hbumps, by simp [onlineVacancies_def, hresp]⟩, ⟨sOff, ?_, ?_⟩⟩
    · rw [isFeasibleSchedule_iff, respectsSeniority_iff, withinHorizon_iff]
      exact ⟨fun _ _ hij ↦ hij, fun i ↦ by
        have hi : i.val < m + 1 := i.isLt; dsimp only [sOff, r]; omega⟩
    · rw [totalPotentialBumps_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [potentialBumpsBy_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      rw [mem_potentialBumpSet, responseTime_apply, responseTime_apply] at hj
      have hi : i.val < m + 1 := i.isLt; have hj' : j.val < m + 1 := j.isLt
      dsimp only [sOff, r] at hj; omega
  · have hne : (Finset.univ \ pol 0 (emptyObservableState (m + 1))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hall; ext i
      simpa using fun hnot ↦ Finset.notMem_empty i (hemp ▸ Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ i, hnot⟩)
    obtain ⟨i₀, hi₀⟩ := hne
    have hi₀_not : i₀ ∉ pol 0 (emptyObservableState (m + 1)) := (Finset.mem_sdiff.mp hi₀).2
    let r : Fin (m + 1) → ℕ := fun _ ↦ H
    have hstep1 : simulateOnlineEpochs pol r 1 i₀ = none := by
      rw [simulateOnlineEpochs_succ]; simp [hi₀_not]
    have hi₀_not_resp : i₀ ∉ onlineRespondedSet pol H r := by
      rw [mem_onlineRespondedSet]; rintro ⟨s, hs, hsH⟩
      have hspos := le_of_simulateOnlineEpochs_none_some pol r hstep1 hs
      dsimp only [r] at hsH; omega
    have hcard_lt : (onlineRespondedSet pol H r).card < m + 1 := by
      have hssub : onlineRespondedSet pol H r ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun heq ↦ hi₀_not_resp (heq ▸ Finset.mem_univ i₀)
      simpa using Finset.card_lt_card hssub
    let sOff : Fin (m + 1) → ℕ := fun _ ↦ 0
    refine ⟨r, fun _ ↦ by dsimp only [r]; omega,
      Or.inr (by rw [onlineVacancies_def]; omega), ⟨sOff, ?_, ?_⟩⟩
    · rw [isFeasibleSchedule_iff, respectsSeniority_iff, withinHorizon_iff]
      exact ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ by simp [sOff, r]⟩
    · rw [totalPotentialBumps_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [potentialBumpsBy_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      rw [mem_potentialBumpSet, responseTime_apply, responseTime_apply] at hj
      dsimp only [sOff, r] at hj; omega

/-- Competitive ratio unboundedness for causal online notification policies: for `2 ≤ M ≤ H`,
positive vacancy penalty `G > 0`, any causal policy `pol`, and any candidate ratio `c : ℝ`, there
exists a positive-delay instance whose optimal offline weighted cost is `0` while `pol` incurs
weighted cost at least `min (M.choose 2) G > 0`, strictly exceeding `c * 0`. -/
theorem online_competitive_ratio_unbounded {M H : ℕ} (hM : 2 ≤ M) (hMH : M ≤ H)
    {G : ℝ} (hG : 0 < G) (pol : OnlineNotificationPolicy M) (c : ℝ) :
    ∃ r : Fin M → ℕ, (∀ i : Fin M, 1 ≤ r i) ∧
      (∃ sOff : Fin M → ℕ, IsFeasibleSchedule ⟨M, H, r⟩ sOff ∧
        totalPotentialBumps ⟨M, H, r⟩ sOff = 0 ∧
        c * (G * 0 + (totalPotentialBumps ⟨M, H, r⟩ sOff : ℝ)) <
          G * (onlineVacancies pol H r : ℝ) + (onlinePotentialBumps pol H r : ℝ)) ∧
      0 < min (M.choose 2 : ℝ) G ∧
      min (M.choose 2 : ℝ) G ≤
        G * (onlineVacancies pol H r : ℝ) + (onlinePotentialBumps pol H r : ℝ) := by
  obtain ⟨r, hrpos, hbad, sOff, hsOff, hzero⟩ :=
    exists_adversarial_instance_for_online_policy (by omega : 1 ≤ M) hMH pol
  have hchoose_pos : (0 : ℝ) < (M.choose 2 : ℝ) := by
    have h1 : 1 ≤ M.choose 2 := by
      rw [Nat.choose_two_right]
      have hmul : 2 ≤ M * (M - 1) := by
        calc
          2 = 2 * 1 := by norm_num
          _ ≤ M * (M - 1) := Nat.mul_le_mul hM (by omega)
      exact Nat.div_pos hmul (by norm_num)
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h1
  have hmin_pos : (0 : ℝ) < min (M.choose 2 : ℝ) G := lt_min hchoose_pos hG
  have hcost_ge : min (M.choose 2 : ℝ) G ≤
      G * (onlineVacancies pol H r : ℝ) + (onlinePotentialBumps pol H r : ℝ) := by
    rcases hbad with ⟨hbumps, hvac⟩ | hvac
    · rw [hbumps, hvac]
      simp only [Nat.cast_zero, mul_zero, zero_add]
      exact min_le_left _ _
    · have hvacR : (1 : ℝ) ≤ (onlineVacancies pol H r : ℝ) := by exact_mod_cast hvac
      have hbumpsR : (0 : ℝ) ≤ (onlinePotentialBumps pol H r : ℝ) := Nat.cast_nonneg _
      have hG_le : G ≤ G * (onlineVacancies pol H r : ℝ) + (onlinePotentialBumps pol H r : ℝ) := by
        nlinarith
      exact (min_le_right _ _).trans hG_le
  refine ⟨r, hrpos, ⟨sOff, hsOff, hzero, ?_⟩, hmin_pos, hcost_ge⟩
  rw [hzero]
  simpa using lt_of_lt_of_le hmin_pos hcost_ge

/-! ### 2. Stochastic `MIP_{DNTP-S}` and Single-Scenario `MIP_{NTP2}` Formulations -/

/-- Set of junior employees `j > i` bumped by employee `i` within cutoff `D` and horizon `H`. -/
def cutoffPotentialBumpSet {M : ℕ} (H D : ℕ) (r s : Fin M → ℕ) (i : Fin M) : Finset (Fin M) :=
  Finset.univ.filter fun j ↦
    i < j ∧ s i + r i ≤ H ∧ s j + r j ≤ H ∧ r i ≤ D ∧ s j + r j < s i + r i

/-- Definitional expansion of `cutoffPotentialBumpSet`. -/
theorem cutoffPotentialBumpSet_def {M : ℕ} (H D : ℕ) (r s : Fin M → ℕ) (i : Fin M) :
    cutoffPotentialBumpSet H D r s i =
      Finset.univ.filter fun j ↦
        i < j ∧ s i + r i ≤ H ∧ s j + r j ≤ H ∧ r i ≤ D ∧ s j + r j < s i + r i := by rfl

/-- Membership characterization for `cutoffPotentialBumpSet`. -/
@[simp, grind =] theorem mem_cutoffPotentialBumpSet {M : ℕ} (H D : ℕ) (r s : Fin M → ℕ)
    (i j : Fin M) :
    j ∈ cutoffPotentialBumpSet H D r s i ↔
      i < j ∧ s i + r i ≤ H ∧ s j + r j ≤ H ∧ r i ≤ D ∧ s j + r j < s i + r i := by
  simp [cutoffPotentialBumpSet]

/-- Total potential bumps under cutoff `D` and horizon `H`. -/
def cutoffPotentialBumps {M : ℕ} (H D : ℕ) (r s : Fin M → ℕ) : ℕ :=
  ∑ i : Fin M, (cutoffPotentialBumpSet H D r s i).card

/-- Definitional expansion of `cutoffPotentialBumps`. -/
@[grind =] theorem cutoffPotentialBumps_def {M : ℕ} (H D : ℕ) (r s : Fin M → ℕ) :
    cutoffPotentialBumps H D r s = ∑ i : Fin M, (cutoffPotentialBumpSet H D r s i).card := by rfl

/-- When all employees respond within `I.H` and have delays at most `D`, `cutoffPotentialBumps`
coincides with `totalPotentialBumps`. -/
theorem cutoffPotentialBumps_eq_totalPotentialBumps (I : NTPInstance) (D : ℕ) (s : Fin I.M → ℕ)
    (hH : WithinHorizon I s) (hD : ∀ i : Fin I.M, I.r i ≤ D) :
    cutoffPotentialBumps I.H D I.r s = totalPotentialBumps I s := by
  rw [cutoffPotentialBumps_def, totalPotentialBumps_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [potentialBumpsBy_apply]
  congr 1
  ext j
  rw [withinHorizon_iff] at hH
  simp [mem_cutoffPotentialBumpSet, mem_potentialBumpSet, responseTime_apply, hH i, hH j, hD i]

/-- Number of unfilled shifts out of `L` given horizon `H`, delays `r`, and schedule `s`. -/
def shiftVacancies {M : ℕ} (L H : ℕ) (r s : Fin M → ℕ) : ℕ :=
  L - (Finset.univ.filter fun i : Fin M ↦ s i + r i ≤ H).card

/-- Definitional expansion of `shiftVacancies`. -/
@[grind =] theorem shiftVacancies_def {M : ℕ} (L H : ℕ) (r s : Fin M → ℕ) :
    shiftVacancies L H r s = L - (Finset.univ.filter fun i : Fin M ↦ s i + r i ≤ H).card := by rfl

/-- Under `RespectsSeniority s` and `0 < W`, notifying at most `W` employees at every epoch is
equivalent to the MIP concurrency inequality `s i + 1 ≤ s (i + W)`. -/
theorem card_notified_at_le_iff_step_le {M W : ℕ} (hW : 0 < W) {s : Fin M → ℕ}
    (hs : RespectsSeniority s) :
    (∀ t : ℕ, (Finset.univ.filter fun i : Fin M ↦ s i = t).card ≤ W) ↔
      ∀ (i : Fin M) (hw : i.val + W < M), s i + 1 ≤ s ⟨i.val + W, hw⟩ := by
  obtain ⟨w, hwW⟩ := Nat.exists_eq_succ_of_ne_zero hW.ne'
  rw [Nat.succ_eq_add_one] at hwW
  subst hwW
  rw [respectsSeniority_iff] at hs
  constructor
  · intro hcard i hw
    by_contra! hle
    have hsi_ge : s ⟨i.val + (w + 1), hw⟩ ≤ s i := by omega
    have hsub : Finset.image (fun k : Fin (w + 1 + 1) ↦ (⟨i.val + k.val, by omega⟩ : Fin M))
        Finset.univ ⊆ Finset.univ.filter fun j : Fin M ↦ s j = s i := by
      intro j hj
      rw [Finset.mem_image] at hj
      rcases hj with ⟨k, -, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : s i ≤ s ⟨i.val + k.val, by omega⟩ :=
        hs i ⟨i.val + k.val, by omega⟩ (Fin.le_def.mpr (by dsimp only; omega))
      have h2 : s ⟨i.val + k.val, by omega⟩ ≤ s ⟨i.val + (w + 1), hw⟩ :=
        hs ⟨i.val + k.val, by omega⟩ ⟨i.val + (w + 1), hw⟩
          (Fin.le_def.mpr (by dsimp only; omega))
      omega
    have hinj : Function.Injective
        (fun k : Fin (w + 1 + 1) ↦ (⟨i.val + k.val, by omega⟩ : Fin M)) := by
      intro a b hab
      ext
      have := congrArg Fin.val hab
      dsimp only at this
      omega
    have hcard_img : (w + 1) + 1 ≤ (Finset.univ.filter fun j : Fin M ↦ s j = s i).card := by
      calc
        (w + 1) + 1 = (Finset.univ : Finset (Fin (w + 1 + 1))).card := by simp
        _ = (Finset.image (fun k : Fin (w + 1 + 1) ↦ (⟨i.val + k.val, by omega⟩ : Fin M))
              Finset.univ).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Finset.univ.filter fun j : Fin M ↦ s j = s i).card := Finset.card_le_card hsub
    have hleW := hcard (s i)
    omega
  · intro hstep t
    let S := Finset.univ.filter fun i : Fin M ↦ s i = t
    by_cases hne : S.Nonempty
    · let iMin := S.min' hne
      have hiMin_eq : s iMin = t := (Finset.mem_filter.mp (S.min'_mem hne)).2
      have hsub : S.image (fun i : Fin M ↦ i.val) ⊆
          Finset.Ico iMin.val (iMin.val + (w + 1)) := by
        intro v hv
        rw [Finset.mem_image] at hv
        rcases hv with ⟨j, hj, rfl⟩
        have hj_eq : s j = t := (Finset.mem_filter.mp hj).2
        have hle : iMin ≤ j := S.min'_le j hj
        have hlt : j.val < iMin.val + (w + 1) := by
          by_contra! hge
          have hw : iMin.val + (w + 1) < M := lt_of_le_of_lt hge j.isLt
          have h1 := hstep iMin hw
          have h2 := hs ⟨iMin.val + (w + 1), hw⟩ j (Fin.le_def.mpr hge)
          omega
        exact Finset.mem_Ico.mpr ⟨Fin.le_def.mp hle, hlt⟩
      calc
        S.card = (S.image (fun i : Fin M ↦ i.val)).card :=
          (Finset.card_image_of_injective S Fin.val_injective).symm
        _ ≤ (Finset.Ico iMin.val (iMin.val + (w + 1))).card := Finset.card_le_card hsub
        _ = w + 1 := by simp
    · change S.card ≤ w + 1
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le (w + 1)

/-- Counterexample to the batch-concurrency equality `s_i + 1 = s_{i+W}`: for `M = 4`, `W = 2`,
`H = 10`, the schedule `s = ![0, 0, 5, 5]` respects seniority, lies within `H`, and notifies at
most `W` employees per epoch, yet violates `s 0 + 1 = s 2`. -/
theorem eqws9_equality_counterexample :
    ∃ (M W H : ℕ) (s : Fin M → ℕ),
      0 < W ∧ RespectsSeniority s ∧ (∀ i : Fin M, s i ≤ H) ∧
      (∀ t : ℕ, (Finset.univ.filter fun i : Fin M ↦ s i = t).card ≤ W) ∧
      (∀ (i : Fin M) (hw : i.val + W < M), s i + 1 ≤ s ⟨i.val + W, hw⟩) ∧
      ∃ (i : Fin M) (hw : i.val + W < M), s i + 1 ≠ s ⟨i.val + W, hw⟩ := by
  let s : Fin 4 → ℕ := ![0, 0, 5, 5]
  have hs_mono : RespectsSeniority s := by
    rw [respectsSeniority_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [s]
  have hs_hor : ∀ i : Fin 4, s i ≤ 10 := by
    intro i; fin_cases i <;> simp [s]
  have hs_step : ∀ (i : Fin 4) (hw : i.val + 2 < 4), s i + 1 ≤ s ⟨i.val + 2, hw⟩ := by
    rintro ⟨i, hi⟩ hw
    interval_cases i <;> simp [s] at hw ⊢
  have hs_cap : ∀ t : ℕ, (Finset.univ.filter fun i : Fin 4 ↦ s i = t).card ≤ 2 :=
    (card_notified_at_le_iff_step_le (M := 4) (W := 2) (by norm_num) hs_mono).mpr hs_step
  refine ⟨4, 2, 10, s, by norm_num, hs_mono, hs_hor, hs_cap, hs_step, ⟨0, by norm_num⟩,
    by norm_num, by simp [s]⟩

/-- Unrepaired second-stage recourse variables and constraints of `MIP_{DNTP-S}` omitting the
mutual-exclusivity constraint `zBar i + zHat i ≤ 1`. -/
@[ext]
structure VerbatimDNTPSRecourse (M L H D : ℕ) (r s : Fin M → ℕ) where
  /-- Binary indicator `y_{ij}` for whether senior employee `i` bumps `j` in this scenario. -/
  y : Fin M → Fin M → ℕ
  /-- Binary indicator `zBar i` that employee `i` responds within `H` and receives a shift. -/
  zBar : Fin M → ℕ
  /-- Binary indicator `zHat i` that employee `i` responds within `H` and gets no shift. -/
  zHat : Fin M → ℕ
  /-- Number of vacant shifts `θ` in this scenario. -/
  theta : ℝ
  /-- Lower bound on response time when employee `i` does not respond within `H`. -/
  resp_lb : ∀ i : Fin M,
    ((H + 1 : ℕ) : ℝ) * (1 - (zBar i : ℝ) - (zHat i : ℝ)) ≤ (s i + r i : ℝ)
  /-- Upper bound on response time when employee `i` responds within `H`. -/
  resp_ub : ∀ i : Fin M,
    (s i + r i : ℝ) ≤ (H : ℝ) + (r i : ℝ) * (1 - (zBar i : ℝ) - (zHat i : ℝ))
  /-- Big-M bump constraint with delay gap `δ_{ij} = r_i - r_j` and cutoff `D`. -/
  bigM_bump : ∀ i j : Fin M, i < j → r j ≤ r i → r i ≤ D →
    (s i : ℝ) - (s j : ℝ) + ((r i : ℝ) - (r j : ℝ)) ≤
      ((r i : ℝ) - (r j : ℝ)) * (y i j : ℝ) +
        ((H : ℝ) + (r i : ℝ)) * (1 - (zBar i : ℝ) + (zHat i : ℝ))
  /-- Shift coverage constraint relating assigned employees and vacant shifts `θ`. -/
  shift_cover : (L : ℝ) ≤ (∑ i : Fin M, (zBar i : ℝ)) + theta
  /-- Seniority-consistent shift allocation (`∑_{j < i} zHat_j ≤ i * (1 - zBar_i)`). -/
  seniority_unassigned : ∀ i : Fin M,
    (∑ j ∈ Finset.univ.filter (· < i), (zHat j : ℝ)) ≤ (i.val : ℝ) * (1 - (zBar i : ℝ))
  /-- Binary domain constraint on `y_{ij}` for `i < j`. -/
  y_binary : ∀ i j : Fin M, i < j → y i j = 0 ∨ y i j = 1
  /-- Binary domain constraint on `zBar i`. -/
  zBar_binary : ∀ i : Fin M, zBar i = 0 ∨ zBar i = 1
  /-- Binary domain constraint on `zHat i`. -/
  zHat_binary : ∀ i : Fin M, zHat i = 0 ∨ zHat i = 1
  /-- Nonnegativity of vacant shift count `θ`. -/
  theta_nonneg : 0 ≤ theta

/-- Second-stage recourse objective `G * θ + ∑_{i < j} y_{ij}` for `VerbatimDNTPSRecourse`. -/
def verbatimDNTPSRecourseObjective {M L H D : ℕ} {r s : Fin M → ℕ} (G : ℝ)
    (rec : VerbatimDNTPSRecourse M L H D r s) : ℝ :=
  G * rec.theta + ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·), (rec.y i j : ℝ)

/-- Definitional expansion of `verbatimDNTPSRecourseObjective`. -/
@[grind =] theorem verbatimDNTPSRecourseObjective_def {M L H D : ℕ} {r s : Fin M → ℕ} (G : ℝ)
    (rec : VerbatimDNTPSRecourse M L H D r s) :
    verbatimDNTPSRecourseObjective G rec =
      G * rec.theta + ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·), (rec.y i j : ℝ) := by rfl

/-- Repaired second-stage recourse of `MIP_{DNTP-S}`, restoring mutual exclusivity
`zBar i + zHat i ≤ 1`. -/
@[ext]
structure DNTPSRecourse (M L H D : ℕ) (r s : Fin M → ℕ)
    extends VerbatimDNTPSRecourse M L H D r s where
  /-- Mutual exclusivity preventing an employee from being counted as both assigned and
  unassigned. -/
  z_mutex : ∀ i : Fin M, zBar i + zHat i ≤ 1

/-- Second-stage recourse objective `G * θ + ∑_{i < j} y_{ij}` for repaired `DNTPSRecourse`. -/
def dntpsRecourseObjective {M L H D : ℕ} {r s : Fin M → ℕ} (G : ℝ)
    (rec : DNTPSRecourse M L H D r s) : ℝ :=
  verbatimDNTPSRecourseObjective G rec.toVerbatimDNTPSRecourse

/-- Definitional expansion of `dntpsRecourseObjective`. -/
@[grind =] theorem dntpsRecourseObjective_def {M L H D : ℕ} {r s : Fin M → ℕ} (G : ℝ)
    (rec : DNTPSRecourse M L H D r s) :
    dntpsRecourseObjective G rec =
      G * rec.theta + ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·), (rec.y i j : ℝ) := by rfl

/-- When `0 ≤ G`, the repaired `DNTPSRecourse` objective is always nonnegative. -/
theorem dntpsRecourseObjective_nonneg {M L H D : ℕ} {r s : Fin M → ℕ} {G : ℝ} (hG : 0 ≤ G)
    (rec : DNTPSRecourse M L H D r s) : 0 ≤ dntpsRecourseObjective G rec := by
  rw [dntpsRecourseObjective_def]
  have h1 : 0 ≤ G * rec.theta := mul_nonneg hG rec.theta_nonneg
  have h2 : 0 ≤ ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·), (rec.y i j : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith

/-- Counterexample showing why `MIP_{DNTP-S}` requires `zBar i + zHat i ≤ 1`: for `M = 2`,
`L = 1`, `H = 10`, `D = 10`, `G = 100`, `r = ![2, 1]`, and `s = ![0, 0]`,
`VerbatimDNTPSRecourse` admits `zBar = ![1, 0]`, `zHat = ![1, 1]`, `y = 0`, `θ = 0` with objective
`0`, whereas every repaired `DNTPSRecourse` has objective at least `1` (achieved at `1`). -/
theorem dntps_mutual_exclusivity_counterexample :
    let M := 2
    let L := 1
    let H := 10
    let D := 10
    let G : ℝ := 100
    let r : Fin M → ℕ := ![2, 1]
    let s : Fin M → ℕ := ![0, 0]
    (∃ recV : VerbatimDNTPSRecourse M L H D r s,
      recV.zBar = ![1, 0] ∧ recV.zHat = ![1, 1] ∧
        verbatimDNTPSRecourseObjective G recV = 0) ∧
      (∀ rec : DNTPSRecourse M L H D r s, 1 ≤ dntpsRecourseObjective G rec) ∧
      (∃ rec : DNTPSRecourse M L H D r s, dntpsRecourseObjective G rec = 1) := by
  dsimp only
  have hflt01 : (Finset.univ.filter fun j : Fin 2 ↦ j < 1) = {0} := by decide
  have hverb : ∃ recV : VerbatimDNTPSRecourse 2 1 10 10 ![2, 1] ![0, 0],
      recV.zBar = ![1, 0] ∧ recV.zHat = ![1, 1] ∧
        verbatimDNTPSRecourseObjective 100 recV = 0 := by
    refine ⟨{
      y := fun _ _ ↦ 0, zBar := ![1, 0], zHat := ![1, 1], theta := 0
      resp_lb := fun i ↦ by fin_cases i <;> norm_num
      resp_ub := fun i ↦ by fin_cases i <;> norm_num
      bigM_bump := fun i j hij _ _ ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
        · norm_num
      shift_cover := by rw [Fin.sum_univ_two]; norm_num
      seniority_unassigned := fun i ↦ by
        fin_cases i
        · norm_num
        · change ∑ j ∈ Finset.univ.filter (· < (1 : Fin 2)),
            ((![1, 1] : Fin 2 → ℕ) j : ℝ) ≤ (1 : Fin 2).val * (1 - ((![1, 0] : Fin 2 → ℕ) 1 : ℝ))
          rw [hflt01]; norm_num
      y_binary := fun _ _ _ ↦ Or.inl rfl
      zBar_binary := fun i ↦ by fin_cases i <;> simp
      zHat_binary := fun i ↦ by fin_cases i <;> simp
      theta_nonneg := le_rfl }, rfl, rfl, by simp [verbatimDNTPSRecourseObjective_def]⟩
  have hrep_ge : ∀ rec : DNTPSRecourse 2 1 10 10 ![2, 1] ![0, 0],
      1 ≤ dntpsRecourseObjective 100 rec := by
    intro rec
    by_cases htheta : 1 ≤ rec.theta
    · have hy : 0 ≤ ∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (i < ·), (rec.y i j : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      rw [dntpsRecourseObjective_def]; linarith
    · have hlt : rec.theta < 1 := not_le.mp htheta
      have hcov := rec.shift_cover; rw [Fin.sum_univ_two] at hcov; norm_num at hcov
      have hz0_one : rec.zBar 0 = 1 := by
        rcases rec.zBar_binary 0 with h0 | h0
        · rcases rec.zBar_binary 1 with h1 | h1
          · simp only [h0, h1, Nat.cast_zero, add_zero] at hcov; linarith
          · have hsen := rec.seniority_unassigned 1
            rw [hflt01, Finset.sum_singleton, h1] at hsen; norm_num at hsen
            have hzh0_0 : rec.zHat 0 = 0 := by
              rcases rec.zHat_binary 0 with ha | ha <;> [exact ha; simp [ha] at hsen]
            have hlb := rec.resp_lb 0; rw [h0, hzh0_0] at hlb; norm_num at hlb
        · exact h0
      have hzh0 : rec.zHat 0 = 0 := by have := rec.z_mutex 0; omega
      have hbm := rec.bigM_bump 0 1 (by decide) (by norm_num) (by norm_num)
      rw [hz0_one, hzh0] at hbm; norm_num at hbm
      have hy01 : rec.y 0 1 = 1 := by
        rcases rec.y_binary 0 1 (by decide) with hy0 | hy1
        · rw [hy0] at hbm; norm_num at hbm
        · exact hy1
      have hinner : (rec.y 0 1 : ℝ) ≤ ∑ j ∈ Finset.univ.filter ((0 : Fin 2) < ·), (rec.y 0 j : ℝ) :=
        Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)
      have houter : (∑ j ∈ Finset.univ.filter ((0 : Fin 2) < ·), (rec.y 0 j : ℝ)) ≤
          ∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (i < ·), (rec.y i j : ℝ) :=
        Finset.single_le_sum
          (f := fun i : Fin 2 ↦ ∑ j ∈ Finset.univ.filter (i < ·), (rec.y i j : ℝ))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ (0 : Fin 2))
      have hge := hinner.trans houter; rw [hy01] at hge
      have hGtheta : 0 ≤ (100 : ℝ) * rec.theta := mul_nonneg (by norm_num) rec.theta_nonneg
      rw [dntpsRecourseObjective_def, Fin.sum_univ_two]; norm_num at hge; linarith
  have hrep_ex : ∃ rec : DNTPSRecourse 2 1 10 10 ![2, 1] ![0, 0],
      dntpsRecourseObjective 100 rec = 1 := by
    let rec0 : DNTPSRecourse 2 1 10 10 ![2, 1] ![0, 0] := {
      y := fun i j ↦ if i < j then 1 else 0, zBar := ![1, 0], zHat := ![0, 1], theta := 0
      resp_lb := fun i ↦ by fin_cases i <;> norm_num
      resp_ub := fun i ↦ by fin_cases i <;> norm_num
      bigM_bump := fun i j hij _ _ ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢
      shift_cover := by rw [Fin.sum_univ_two]; norm_num
      seniority_unassigned := fun i ↦ by
        fin_cases i
        · norm_num
        · change ∑ j ∈ Finset.univ.filter (· < (1 : Fin 2)),
            ((![0, 1] : Fin 2 → ℕ) j : ℝ) ≤ (1 : Fin 2).val * (1 - ((![1, 0] : Fin 2 → ℕ) 1 : ℝ))
          rw [hflt01]; norm_num
      y_binary := fun i j hij ↦ by simp [hij]
      zBar_binary := fun i ↦ by fin_cases i <;> simp
      zHat_binary := fun i ↦ by fin_cases i <;> simp
      theta_nonneg := le_rfl, z_mutex := fun i ↦ by fin_cases i <;> norm_num }
    refine ⟨rec0, ?_⟩
    rw [dntpsRecourseObjective_def, Fin.sum_univ_two]; dsimp only [rec0]
    have hflt0 : (Finset.univ.filter fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by decide
    have hflt1 : (Finset.univ.filter fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by decide
    rw [hflt0, hflt1]
    simp only [mul_zero, Fin.isValue, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_boole,
      Finset.filter_empty, Finset.card_empty, add_zero, zero_add, Nat.cast_eq_one]
    decide
  exact ⟨hverb, hrep_ge, hrep_ex⟩

/-- First-stage feasibility of a notification schedule `s : Fin M → ℕ` in `MIP_{DNTP-S}`:
respects seniority, stays within `H`, and satisfies the per-epoch concurrency cap `W`. -/
def IsDNTPSFirstStageFeasible (M H W : ℕ) (s : Fin M → ℕ) : Prop :=
  RespectsSeniority s ∧ (∀ i : Fin M, s i ≤ H) ∧
    (∀ (i : Fin M) (hw : i.val + W < M), s i + 1 ≤ s ⟨i.val + W, hw⟩)

/-- Definitional expansion of `IsDNTPSFirstStageFeasible`. -/
@[simp, grind =] theorem isDNTPSFirstStageFeasible_iff (M H W : ℕ) (s : Fin M → ℕ) :
    IsDNTPSFirstStageFeasible M H W s ↔
      RespectsSeniority s ∧ (∀ i : Fin M, s i ≤ H) ∧
        (∀ (i : Fin M) (hw : i.val + W < M), s i + 1 ≤ s ⟨i.val + W, hw⟩) := by rfl
alias isDNTPSFirstStageFeasible_def := isDNTPSFirstStageFeasible_iff

/-- Optimal second-stage repaired recourse cost `Q(s, r)` for a given first-stage schedule `s`
and realized delays `r`. -/
noncomputable def dntpsRecourseValue (M L H D : ℕ) (G : ℝ) (r s : Fin M → ℕ) : ℝ :=
  sInf (Set.range (dntpsRecourseObjective (M := M) (L := L) (H := H) (D := D) (r := r) (s := s) G))

/-- Wait-and-See single-scenario optimal cost `min_{s'} Q(s', r)` over all first-stage feasible
schedules `s'`. -/
noncomputable def waitAndSeeScenarioCost (M L H D W : ℕ) (G : ℝ) (r : Fin M → ℕ) : ℝ :=
  sInf (dntpsRecourseValue M L H D G r '' {s' | IsDNTPSFirstStageFeasible M H W s'})

private theorem card_filter_lt_fin_online {M : ℕ} (i : Fin M) :
    ((Finset.univ : Finset (Fin M)).filter (· < i)).card = i.val := by
  refine (Finset.card_bij (fun (u : Fin M) _ ↦ u.val)
    (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) i.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
    (Finset.card_range i.val)

/-- Every schedule `s` respecting seniority and staying within `H` admits a valid repaired
`DNTPSRecourse` for any shift count `L`, cutoff `D`, and response delays `r`. -/
theorem nonempty_dntpsRecourse_of_le (M L H D : ℕ) (r s : Fin M → ℕ)
    (hs_mono : RespectsSeniority s) (hs_hor : ∀ i : Fin M, s i ≤ H) :
    Nonempty (DNTPSRecourse M L H D r s) := by
  refine ⟨{
    y := fun _ _ ↦ 0
    zBar := fun _ ↦ 0
    zHat := fun i ↦ if s i + r i ≤ H then 1 else 0
    theta := (L : ℝ)
    resp_lb := fun i ↦ by
      split_ifs with h
      · simp only [Nat.cast_zero, Nat.cast_one, sub_zero, sub_self, mul_zero]
        positivity
      · have hgt : H + 1 ≤ s i + r i := by omega
        simp only [Nat.cast_zero, sub_zero, mul_one]
        have hcast : ((H + 1 : ℕ) : ℝ) ≤ ((s i + r i : ℕ) : ℝ) := Nat.cast_le.mpr hgt
        simpa using hcast
    resp_ub := fun i ↦ by
      split_ifs with h
      · simp only [Nat.cast_zero, Nat.cast_one, sub_zero, sub_self, mul_zero, add_zero]
        have hcast : ((s i + r i : ℕ) : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr h
        simpa using hcast
      · have hle : s i + r i ≤ H + r i := Nat.add_le_add_right (hs_hor i) (r i)
        simp only [Nat.cast_zero, sub_zero, mul_one]
        have hcast : ((s i + r i : ℕ) : ℝ) ≤ ((H + r i : ℕ) : ℝ) := Nat.cast_le.mpr hle
        simpa using hcast
    bigM_bump := fun i j hij _ _ ↦ by
      have hsij : (s i : ℝ) ≤ (s j : ℝ) :=
        Nat.cast_le.mpr ((respectsSeniority_iff s).mp hs_mono i j (le_of_lt hij))
      have hsi : (s i : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (hs_hor i)
      have hzh : (0 : ℝ) ≤ ((if s i + r i ≤ H then 1 else 0 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hrj : (0 : ℝ) ≤ (r j : ℝ) := Nat.cast_nonneg _
      have hHr : (0 : ℝ) ≤ (H : ℝ) + (r i : ℝ) := by positivity
      simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add]
      nlinarith
    shift_cover := by simp
    seniority_unassigned := fun i ↦ by
      simp only [Nat.cast_zero, sub_zero, mul_one]
      have hle : ∑ j ∈ Finset.univ.filter (· < i),
          ((if s j + r j ≤ H then 1 else 0 : ℕ) : ℝ) ≤
          ∑ _j ∈ Finset.univ.filter (· < i), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
      refine hle.trans ?_
      simp [card_filter_lt_fin_online i]
    y_binary := fun _ _ _ ↦ Or.inl rfl
    zBar_binary := fun _ ↦ Or.inl rfl
    zHat_binary := fun _ ↦ by split_ifs <;> simp
    theta_nonneg := Nat.cast_nonneg L
    z_mutex := fun _ ↦ by split_ifs <;> norm_num }⟩

/-- When `0 ≤ G` and `s` satisfies seniority and horizon bounds, `dntpsRecourseValue` is
nonnegative. -/
theorem dntpsRecourseValue_nonneg {M L H D : ℕ} {G : ℝ} (hG : 0 ≤ G) {r s : Fin M → ℕ}
    (hs_mono : RespectsSeniority s) (hs_hor : ∀ i : Fin M, s i ≤ H) :
    0 ≤ dntpsRecourseValue M L H D G r s := by
  obtain ⟨rec⟩ := nonempty_dntpsRecourse_of_le M L H D r s hs_mono hs_hor
  rw [dntpsRecourseValue]
  refine le_csInf ⟨dntpsRecourseObjective G rec, rec, rfl⟩ ?_
  rintro _ ⟨rec', rfl⟩
  exact dntpsRecourseObjective_nonneg hG rec'

/-- For any first-stage feasible schedule `s`, the Wait-and-See scenario cost for `r` is at most
the recourse value `dntpsRecourseValue` at `s`. -/
theorem waitAndSeeScenarioCost_le {M L H D W : ℕ} {G : ℝ} (hG : 0 ≤ G) (r : Fin M → ℕ)
    {s : Fin M → ℕ} (hs : IsDNTPSFirstStageFeasible M H W s) :
    waitAndSeeScenarioCost M L H D W G r ≤ dntpsRecourseValue M L H D G r s := by
  rw [waitAndSeeScenarioCost]
  refine csInf_le ⟨0, ?_⟩ ⟨s, hs, rfl⟩
  rintro _ ⟨s', hs', rfl⟩
  exact dntpsRecourseValue_nonneg hG hs'.1 hs'.2.1

/-- Wait-and-See lower bound for `MIP_{DNTP-S}`: for any finite scenario set `Ω : Finset σ` and
any first-stage feasible schedule `s`, the empirical Wait-and-See cost is at most the expected
second-stage recourse objective at `s`. -/
theorem waitAndSee_le_dntpsObjective {σ : Type*} (Ω : Finset σ) {M L H D W : ℕ} {G : ℝ}
    (hG : 0 ≤ G) (r : σ → Fin M → ℕ) {s : Fin M → ℕ} (hs : IsDNTPSFirstStageFeasible M H W s) :
    (1 / (Ω.card : ℝ)) * ∑ ω ∈ Ω, waitAndSeeScenarioCost M L H D W G (r ω) ≤
      (1 / (Ω.card : ℝ)) * ∑ ω ∈ Ω, dntpsRecourseValue M L H D G (r ω) s := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun ω _ ↦ waitAndSeeScenarioCost_le hG (r ω) hs

/-- Feasible solution to the single-scenario full-information formulation `MIP_{NTP2}` with shift
count `L`, horizon `H`, delay cutoff `D`, and per-epoch concurrency cap `W`. -/
@[ext]
structure MIPNTP2Solution (M L H D W : ℕ) (r : Fin M → ℕ) where
  /-- Notification time `s_i` for employee `i`. -/
  s : Fin M → ℝ
  /-- Binary indicator `z_i` equal to `1` if employee `i` responds within `H`. -/
  z : Fin M → ℕ
  /-- Binary indicator `y_{ij}` for whether senior employee `i` potentially bumps `j`. -/
  y : Fin M → Fin M → ℕ
  /-- Number of vacant shifts `θ`. -/
  theta : ℝ
  /-- Seniority monotonicity of notification times (`s_i ≤ s_j` for `i < j`). -/
  seniority : ∀ i j : Fin M, i < j → s i ≤ s j
  /-- Lower bound on response time when `z_i = 0`. -/
  resp_lb : ∀ i : Fin M, ((H + 1 : ℕ) : ℝ) * (1 - (z i : ℝ)) ≤ s i + (r i : ℝ)
  /-- Upper bound on response time when `z_i = 1`. -/
  resp_ub : ∀ i : Fin M, s i + (r i : ℝ) ≤ (H : ℝ) + (r i : ℝ) * (1 - (z i : ℝ))
  /-- Big-M cutoff bump constraint (`δ_{ij} = r_i - r_j`). -/
  bigM_bump : ∀ i j : Fin M, i < j → r j ≤ r i → r i ≤ D →
    s i - s j + ((r i : ℝ) - (r j : ℝ)) ≤
      ((r i : ℝ) - (r j : ℝ)) * (y i j : ℝ) + ((H : ℝ) + (r i : ℝ)) * (1 - (z i : ℝ))
  /-- Shift coverage constraint relating responding employees and vacant shifts `θ`. -/
  shift_cover : (L : ℝ) ≤ (∑ i : Fin M, (z i : ℝ)) + theta
  /-- Per-epoch notification concurrency cap (`s_i + 1 ≤ s_{i + W}`). -/
  cap : ∀ (i : Fin M) (hw : i.val + W < M), s i + 1 ≤ s ⟨i.val + W, hw⟩
  /-- Binary domain constraint on `y_{ij}` for `i < j`. -/
  y_binary : ∀ i j : Fin M, i < j → y i j = 0 ∨ y i j = 1
  /-- Nonnegativity of notification times `s_i`. -/
  s_nonneg : ∀ i : Fin M, 0 ≤ s i
  /-- Binary domain constraint on `z_i`. -/
  z_binary : ∀ i : Fin M, z i = 0 ∨ z i = 1
  /-- Nonnegativity of vacant shift count `θ`. -/
  theta_nonneg : 0 ≤ theta
  /-- Employee `i` can bump `j` only if `i` responds within `H`. -/
  y_le_zi : ∀ i j : Fin M, i < j → y i j ≤ z i
  /-- Employee `i` can bump `j` only if `j` responds within `H`. -/
  y_le_zj : ∀ i j : Fin M, i < j → y i j ≤ z j

/-- Objective value `G * θ + ∑_{i < j} y_{ij}` of a `MIPNTP2Solution`. -/
def mipNTP2Objective {M L H D W : ℕ} {r : Fin M → ℕ} (G : ℝ)
    (sol : MIPNTP2Solution M L H D W r) : ℝ :=
  G * sol.theta + ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·), (sol.y i j : ℝ)

/-- Definitional expansion of `mipNTP2Objective`. -/
@[grind =] theorem mipNTP2Objective_def {M L H D W : ℕ} {r : Fin M → ℕ} (G : ℝ)
    (sol : MIPNTP2Solution M L H D W r) :
    mipNTP2Objective G sol =
      G * sol.theta + ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·), (sol.y i j : ℝ) := by rfl

/-- Simultaneous-notification constraint on nondecreasing adjacent delays: whenever
`r_i ≤ r_{i+1}`, `s_{i+1} - s_i ≤ H * (1 - z_i)`. -/
def HasEqwo13Constraint {M L H D W : ℕ} {r : Fin M → ℕ}
    (sol : MIPNTP2Solution M L H D W r) : Prop :=
  ∀ (i : Fin M) (hi : i.val + 1 < M), r i ≤ r ⟨i.val + 1, hi⟩ →
    sol.s ⟨i.val + 1, hi⟩ - sol.s i ≤ (H : ℝ) * (1 - (sol.z i : ℝ))

/-- Definitional expansion of `HasEqwo13Constraint`. -/
@[simp, grind =] theorem hasEqwo13Constraint_iff {M L H D W : ℕ} {r : Fin M → ℕ}
    (sol : MIPNTP2Solution M L H D W r) :
    HasEqwo13Constraint sol ↔
      ∀ (i : Fin M) (hi : i.val + 1 < M), r i ≤ r ⟨i.val + 1, hi⟩ →
        sol.s ⟨i.val + 1, hi⟩ - sol.s i ≤ (H : ℝ) * (1 - (sol.z i : ℝ)) := by rfl
alias hasEqwo13Constraint_def := hasEqwo13Constraint_iff

/-- Conflict between `HasEqwo13Constraint` and the concurrency cap `s_i + 1 ≤ s_{i + W}`: for
`M = 3`, `L = 3`, `W = 2`, `H = 10`, `D = 10`, `G = 100`, `r = ![1, 1, 1]`, every
`MIPNTP2Solution` satisfying `HasEqwo13Constraint` has `1 ≤ θ` and objective `≥ 100`, whereas
without `HasEqwo13Constraint` the integer schedule `s = ![0, 0, 1]` achieves objective `0`. -/
theorem mipNTP2_eqwo13_counterexample :
    let M := 3
    let L := 3
    let H := 10
    let D := 10
    let W := 2
    let G : ℝ := 100
    let r : Fin M → ℕ := ![1, 1, 1]
    (∀ sol : MIPNTP2Solution M L H D W r, HasEqwo13Constraint sol →
      1 ≤ sol.theta ∧ 100 ≤ mipNTP2Objective G sol) ∧
      (∃ sol : MIPNTP2Solution M L H D W r,
        sol.s = (fun i ↦ ((![0, 0, 1] : Fin M → ℕ) i : ℝ)) ∧
          mipNTP2Objective G sol = 0) := by
  dsimp only
  have hbad : ∀ sol : MIPNTP2Solution 3 3 10 10 2 ![1, 1, 1], HasEqwo13Constraint sol →
      1 ≤ sol.theta ∧ 100 ≤ mipNTP2Objective 100 sol := by
    intro sol h13
    have htheta : 1 ≤ sol.theta := by
      by_contra! hlt
      have hcov := sol.shift_cover; rw [Fin.sum_univ_three] at hcov; norm_num at hcov
      have hz0 : sol.z 0 = 1 := by
        rcases sol.z_binary 0 with h0 | h0
        · have hz1 : (sol.z 1 : ℝ) ≤ 1 := by rcases sol.z_binary 1 with h1 | h1 <;> simp [h1]
          have hz2 : (sol.z 2 : ℝ) ≤ 1 := by rcases sol.z_binary 2 with h2 | h2 <;> simp [h2]
          simp only [h0, Nat.cast_zero, zero_add] at hcov; linarith
        · exact h0
      have hz1 : sol.z 1 = 1 := by
        rcases sol.z_binary 1 with h1 | h1
        · have hz0' : (sol.z 0 : ℝ) ≤ 1 := by simp [hz0]
          have hz2 : (sol.z 2 : ℝ) ≤ 1 := by rcases sol.z_binary 2 with h2 | h2 <;> simp [h2]
          simp only [h1, Nat.cast_zero, add_zero] at hcov; linarith
        · exact h1
      have h01 := h13 0 (by decide) (by norm_num); rw [hz0] at h01
      have h12 := h13 1 (by decide) (by norm_num); rw [hz1] at h12
      norm_num at h01 h12
      have hcap := sol.cap 0 (by decide)
      have hs01 := sol.seniority 0 1 (by decide)
      have hs12 := sol.seniority 1 2 (by decide)
      change sol.s 0 + 1 ≤ sol.s 2 at hcap; linarith
    refine ⟨htheta, ?_⟩
    have hy : 0 ≤ ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·), (sol.y i j : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    rw [mipNTP2Objective_def]; linarith
  have hgood : ∃ sol : MIPNTP2Solution 3 3 10 10 2 ![1, 1, 1],
      sol.s = (fun i ↦ ((![0, 0, 1] : Fin 3 → ℕ) i : ℝ)) ∧ mipNTP2Objective 100 sol = 0 := by
    let sol0 : MIPNTP2Solution 3 3 10 10 2 ![1, 1, 1] := {
      s := fun i ↦ ((![0, 0, 1] : Fin 3 → ℕ) i : ℝ), z := fun _ ↦ 1, y := fun _ _ ↦ 0, theta := 0
      seniority := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢
      resp_lb := fun i ↦ by fin_cases i <;> norm_num
      resp_ub := fun i ↦ by fin_cases i <;> norm_num
      bigM_bump := fun i j hij _ _ ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢
      shift_cover := by rw [Fin.sum_univ_three]; norm_num
      cap := fun ⟨i, hi⟩ hw ↦ by interval_cases i <;> simp at hw ⊢
      y_binary := fun _ _ _ ↦ Or.inl rfl, s_nonneg := fun _ ↦ Nat.cast_nonneg _
      z_binary := fun _ ↦ Or.inr rfl, theta_nonneg := le_rfl
      y_le_zi := fun _ _ _ ↦ by norm_num, y_le_zj := fun _ _ _ ↦ by norm_num }
    exact ⟨sol0, rfl, by simp [mipNTP2Objective_def, sol0]⟩
  exact ⟨hbad, hgood⟩

/-- Canonical `MIPNTP2Solution` induced by a discrete schedule `s : Fin M → ℕ` that respects
seniority, stays within `H`, and satisfies the concurrency cap `W`. -/
def MIPNTP2Solution.ofIntegerSchedule {M : ℕ} (L H D W : ℕ) (r s : Fin M → ℕ)
    (hs_mono : RespectsSeniority s) (hs_hor : ∀ i : Fin M, s i ≤ H)
    (hs_cap : ∀ (i : Fin M) (hw : i.val + W < M), s i + 1 ≤ s ⟨i.val + W, hw⟩) :
    MIPNTP2Solution M L H D W r where
  s i := (s i : ℝ)
  z i := if s i + r i ≤ H then 1 else 0
  y i j := if j ∈ cutoffPotentialBumpSet H D r s i then 1 else 0
  theta := (shiftVacancies L H r s : ℝ)
  seniority i j hij := Nat.cast_le.mpr ((respectsSeniority_iff s).mp hs_mono i j (le_of_lt hij))
  resp_lb i := by
    split_ifs with h
    · simp only [Nat.cast_one, sub_self, mul_zero]; positivity
    · simp only [Nat.cast_zero, sub_zero, mul_one]
      have hcast : ((H + 1 : ℕ) : ℝ) ≤ ((s i + r i : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      simpa using hcast
  resp_ub i := by
    split_ifs with h
    · simp only [Nat.cast_one, sub_self, mul_zero, add_zero]
      have hcast : ((s i + r i : ℕ) : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr h
      simpa using hcast
    · simp only [Nat.cast_zero, sub_zero, mul_one]
      have hcast : ((s i + r i : ℕ) : ℝ) ≤ ((H + r i : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.add_le_add_right (hs_hor i) (r i))
      simpa using hcast
  bigM_bump i j hij hrji hriD := by
    have hsij : (s i : ℝ) ≤ (s j : ℝ) :=
      Nat.cast_le.mpr ((respectsSeniority_iff s).mp hs_mono i j (le_of_lt hij))
    have hsi : (s i : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (hs_hor i)
    have hr_le : (r j : ℝ) ≤ (r i : ℝ) := Nat.cast_le.mpr hrji
    split_ifs with hy hz hz
    · simp only [Nat.cast_one, mul_one, sub_self, mul_zero, add_zero]; linarith
    · simp only [Nat.cast_one, mul_one, Nat.cast_zero, sub_zero]
      have : (0 : ℝ) ≤ (H : ℝ) + (r i : ℝ) := by positivity
      linarith
    · rw [mem_cutoffPotentialBumpSet] at hy; push Not at hy
      have hle_resp : s i + r i ≤ s j + r j :=
        if hjH : s j + r j ≤ H then hy hij hz hjH hriD else by omega
      have hle_R : (s i : ℝ) + (r i : ℝ) ≤ (s j : ℝ) + (r j : ℝ) := by
        have hcast : ((s i + r i : ℕ) : ℝ) ≤ ((s j + r j : ℕ) : ℝ) := Nat.cast_le.mpr hle_resp
        simpa using hcast
      simp only [Nat.cast_zero, mul_zero, Nat.cast_one, sub_self, add_zero]; linarith
    · have hpos : (0 : ℝ) ≤ (s j : ℝ) + (r j : ℝ) := by positivity
      simp only [Nat.cast_zero, mul_zero, sub_zero, mul_one, zero_add]; linarith
  shift_cover := by
    have hsum : (∑ i : Fin M, ((if s i + r i ≤ H then 1 else 0 : ℕ) : ℝ)) =
        ((Finset.univ.filter fun i : Fin M ↦ s i + r i ≤ H).card : ℝ) := by
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_boole]
    rw [hsum, shiftVacancies_def]
    by_cases hle : (Finset.univ.filter fun i : Fin M ↦ s i + r i ≤ H).card ≤ L
    · rw [Nat.cast_sub hle]; linarith
    · have hgt : L ≤ (Finset.univ.filter fun i : Fin M ↦ s i + r i ≤ H).card := by omega
      rw [Nat.sub_eq_zero_of_le hgt, Nat.cast_zero, add_zero]; exact Nat.cast_le.mpr hgt
  cap i hw := by
    have hcast : ((s i + 1 : ℕ) : ℝ) ≤ (s ⟨i.val + W, hw⟩ : ℝ) := Nat.cast_le.mpr (hs_cap i hw)
    simpa using hcast
  y_binary _ _ _ := by split_ifs <;> simp
  s_nonneg _ := Nat.cast_nonneg _
  z_binary _ := by split_ifs <;> simp
  theta_nonneg := Nat.cast_nonneg _
  y_le_zi i j _ := by
    split_ifs with hy hz
    · exact le_rfl
    · exact absurd ((mem_cutoffPotentialBumpSet ..).mp hy).2.1 hz
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  y_le_zj i j _ := by
    split_ifs with hy hz
    · exact le_rfl
    · exact absurd ((mem_cutoffPotentialBumpSet ..).mp hy).2.2.1 hz
    · exact Nat.zero_le _
    · exact Nat.zero_le _

/-- Objective of `MIPNTP2Solution.ofIntegerSchedule` equals
`G * shiftVacancies L H r s + cutoffPotentialBumps H D r s`. -/
@[simp, grind =] theorem mipNTP2Objective_ofIntegerSchedule {M : ℕ} (L H D W : ℕ) (r s : Fin M → ℕ)
    (G : ℝ) (hs_mono : RespectsSeniority s) (hs_hor : ∀ i : Fin M, s i ≤ H)
    (hs_cap : ∀ (i : Fin M) (hw : i.val + W < M), s i + 1 ≤ s ⟨i.val + W, hw⟩) :
    mipNTP2Objective G (MIPNTP2Solution.ofIntegerSchedule L H D W r s hs_mono hs_hor hs_cap) =
      G * (shiftVacancies L H r s : ℝ) + (cutoffPotentialBumps H D r s : ℝ) := by
  rw [mipNTP2Objective_def, cutoffPotentialBumps_def]
  dsimp only [MIPNTP2Solution.ofIntegerSchedule]; congr 1; rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : cutoffPotentialBumpSet H D r s i ⊆ Finset.univ.filter (i < ·) := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_cutoffPotentialBumpSet ..).mp hj).1⟩
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_boole]
  congr 1; rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]

/-- Exactness of `MIP_{NTP2}` at integer notification schedules: for `0 ≤ G`, every
`MIPNTP2Solution` whose notification times `sol.s` coincide with an integer schedule `s` has
objective at least `G * shiftVacancies L H r s + cutoffPotentialBumps H D r s`. -/
theorem mipNTP2Objective_ge_of_integer_schedule {M L H D W : ℕ} {r : Fin M → ℕ} {G : ℝ}
    (hG : 0 ≤ G) (sol : MIPNTP2Solution M L H D W r) (s : Fin M → ℕ)
    (hs_eq : ∀ i : Fin M, sol.s i = (s i : ℝ)) :
    G * (shiftVacancies L H r s : ℝ) + (cutoffPotentialBumps H D r s : ℝ) ≤
      mipNTP2Objective G sol := by
  have hz_le : ∀ i : Fin M, (sol.z i : ℝ) ≤ ((if s i + r i ≤ H then 1 else 0 : ℕ) : ℝ) := by
    intro i; rcases sol.z_binary i with hz0 | hz1
    · rw [hz0, Nat.cast_zero]; split_ifs <;> norm_num
    · have hub := sol.resp_ub i; rw [hz1, hs_eq i] at hub
      simp only [Nat.cast_one, sub_self, mul_zero, add_zero] at hub
      have hcast : ((s i + r i : ℕ) : ℝ) ≤ (H : ℝ) := by simpa using hub
      have hle : s i + r i ≤ H := Nat.cast_le.mp hcast
      simp [hz1, hle]
  have hsum_z : (∑ i : Fin M, (sol.z i : ℝ)) ≤
      ((Finset.univ.filter fun i : Fin M ↦ s i + r i ≤ H).card : ℝ) :=
    (Finset.sum_le_sum fun i _ ↦ hz_le i).trans_eq (by
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_boole])
  have hvac_le : (shiftVacancies L H r s : ℝ) ≤ sol.theta := by
    rw [shiftVacancies_def]
    by_cases hle : (Finset.univ.filter fun i : Fin M ↦ s i + r i ≤ H).card ≤ L
    · rw [Nat.cast_sub hle]; have hcov := sol.shift_cover; linarith
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]; exact sol.theta_nonneg
  have hy_le : ∀ i j : Fin M, j ∈ cutoffPotentialBumpSet H D r s i → 1 ≤ sol.y i j := by
    intro i j hj
    rcases (mem_cutoffPotentialBumpSet ..).mp hj with ⟨hij, hiH, _, hriD, hlt⟩
    have hsij : s i ≤ s j := by
      have := sol.seniority i j hij; rw [hs_eq i, hs_eq j] at this; exact Nat.cast_le.mp this
    have hzi : sol.z i = 1 := by
      rcases sol.z_binary i with hz0 | hz1
      · have hlb := sol.resp_lb i; rw [hz0, hs_eq i] at hlb; norm_num at hlb
        have hcast : ((H + 1 : ℕ) : ℝ) ≤ ((s i + r i : ℕ) : ℝ) := by push_cast; linarith
        have : H + 1 ≤ s i + r i := Nat.cast_le.mp hcast
        omega
      · exact hz1
    have hbm := sol.bigM_bump i j hij (by omega) hriD
    rw [hzi, hs_eq i, hs_eq j] at hbm; norm_num at hbm
    rcases sol.y_binary i j hij with hy0 | hy1
    · rw [hy0] at hbm; norm_num at hbm
      have hcast : ((s i + r i : ℕ) : ℝ) ≤ ((s j + r j : ℕ) : ℝ) := by push_cast; linarith
      have : s i + r i ≤ s j + r j := Nat.cast_le.mp hcast
      omega
    · omega
  have hbumps_le : (cutoffPotentialBumps H D r s : ℝ) ≤
      ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (i < ·), (sol.y i j : ℝ) := by
    rw [cutoffPotentialBumps_def, Nat.cast_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsub : cutoffPotentialBumpSet H D r s i ⊆ Finset.univ.filter (i < ·) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_cutoffPotentialBumpSet ..).mp hj).1⟩
    calc ((cutoffPotentialBumpSet H D r s i).card : ℝ)
        = ∑ _j ∈ cutoffPotentialBumpSet H D r s i, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ cutoffPotentialBumpSet H D r s i, (sol.y i j : ℝ) :=
        Finset.sum_le_sum fun j hj ↦ by exact_mod_cast hy_le i j hj
      _ ≤ ∑ j ∈ Finset.univ.filter (i < ·), (sol.y i j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
  rw [mipNTP2Objective_def]
  have hGvac : G * (shiftVacancies L H r s : ℝ) ≤ G * sol.theta :=
    mul_le_mul_of_nonneg_left hvac_le hG
  linarith

/-! ### 3. Policy Function Approximations (`NA`, `NAW`, and `ONP`) -/

/-- Notify-All (`NA`) schedule notifying all `M` employees simultaneously at epoch `0`. -/
def notifyAllSchedule (M : ℕ) : Fin M → ℕ := fun _ ↦ 0

/-- Evaluation of `notifyAllSchedule`. -/
@[simp, grind =] theorem notifyAllSchedule_apply (M : ℕ) (i : Fin M) :
    notifyAllSchedule M i = 0 := by rfl

/-- `notifyAllSchedule M` respects seniority. -/
theorem respectsSeniority_notifyAllSchedule (M : ℕ) :
    RespectsSeniority (notifyAllSchedule M) := by
  rw [respectsSeniority_iff]; intro _ _ _; exact le_rfl

/-- Static `NAW(η, w)` schedule notifying `η` employees every `w` epochs. -/
def nawSchedule (M η w : ℕ) : Fin M → ℕ := fun i ↦ w * (i.val / η)

/-- Evaluation of `nawSchedule`. -/
@[simp, grind =] theorem nawSchedule_apply (M η w : ℕ) (i : Fin M) :
    nawSchedule M η w i = w * (i.val / η) := by rfl

/-- `nawSchedule M η w` respects seniority. -/
theorem respectsSeniority_nawSchedule (M η w : ℕ) : RespectsSeniority (nawSchedule M η w) := by
  rw [respectsSeniority_iff]; intro i j hij
  exact Nat.mul_le_mul_left w (Nat.div_le_div_right hij)

/-- When `0 < M` and `M ≤ η`, `nawSchedule M η w` notifies everyone at epoch `0`, coinciding
with `notifyAllSchedule M`. -/
theorem nawSchedule_eq_notifyAllSchedule {M η w : ℕ} (_hM : 0 < M) (hMη : M ≤ η) :
    nawSchedule M η w = notifyAllSchedule M := by
  ext i; simp [Nat.div_eq_of_lt (lt_of_lt_of_le i.isLt hMη)]

/-- Whenever `1 ≤ η ≤ W` and `1 ≤ w`, `nawSchedule M η w` sends at most `W` notifications at
any epoch `t`. -/
theorem nawSchedule_concurrency_cap {M η w W : ℕ} (hη : 1 ≤ η) (hηW : η ≤ W) (hw : 1 ≤ w)
    (t : ℕ) :
    (Finset.univ.filter fun i : Fin M ↦ nawSchedule M η w i = t).card ≤ W := by
  by_cases hdiv : w ∣ t
  · rcases hdiv with ⟨q, rfl⟩
    let S := Finset.univ.filter fun i : Fin M ↦ nawSchedule M η w i = w * q
    have hsub : S.image (fun i : Fin M ↦ i.val) ⊆ Finset.Ico (q * η) (q * η + η) := by
      intro v hv; rw [Finset.mem_image] at hv; rcases hv with ⟨i, hi, rfl⟩
      have hdiv_eq : i.val / η = q := Nat.eq_of_mul_eq_mul_left hw (Finset.mem_filter.mp hi).2
      have hmod := Nat.div_add_mod i.val η; have hlt := Nat.mod_lt i.val hη
      rw [hdiv_eq, mul_comm] at hmod; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    calc S.card = (S.image (fun i : Fin M ↦ i.val)).card :=
        (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ (Finset.Ico (q * η) (q * η + η)).card := Finset.card_le_card hsub
      _ = η := by simp
      _ ≤ W := hηW
  · have hemp : Finset.univ.filter (fun i : Fin M ↦ nawSchedule M η w i = t) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
      exact hdiv ⟨i.val / η, (Finset.mem_filter.mp hi).2.symm⟩
    rw [hemp, Finset.card_empty]; exact Nat.zero_le W

/-- Cumulative number of employees notified on or before epoch `k` under schedule `s`. -/
def cumulativeNotifications {M : ℕ} (s : Fin M → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin M ↦ s i ≤ k).card

/-- Definitional expansion of `cumulativeNotifications`. -/
@[grind =] theorem cumulativeNotifications_def {M : ℕ} (s : Fin M → ℕ) (k : ℕ) :
    cumulativeNotifications s k = (Finset.univ.filter fun i : Fin M ↦ s i ≤ k).card := by rfl

/-- `cumulativeNotifications s` is monotone nondecreasing in the epoch `k`. -/
theorem cumulativeNotifications_mono {M : ℕ} (s : Fin M → ℕ) :
    Monotone (cumulativeNotifications s) := fun _ _ hk ↦
  Finset.card_le_card fun _ hi ↦ by
    rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2.trans hk⟩

/-- `cumulativeNotifications s k` is always at most `M`. -/
theorem cumulativeNotifications_le {M : ℕ} (s : Fin M → ℕ) (k : ℕ) :
    cumulativeNotifications s k ≤ M := by
  rw [cumulativeNotifications_def]; exact (Finset.card_filter_le _ _).trans_eq (by simp)

private theorem cumulativeNotifications_le_iff_lt {M : ℕ} {s : Fin M → ℕ}
    (hs : RespectsSeniority s) (i : Fin M) (k : ℕ) :
    cumulativeNotifications s k ≤ i.val ↔ k < s i := by
  rw [respectsSeniority_iff] at hs; rw [cumulativeNotifications_def]; constructor
  · intro hcard; by_contra! hle
    have hsub : Finset.image (fun m : Fin (i.val + 1) ↦ (⟨m.val, by omega⟩ : Fin M))
        Finset.univ ⊆ Finset.univ.filter fun j : Fin M ↦ s j ≤ k := by
      intro j hj; rw [Finset.mem_image] at hj; rcases hj with ⟨m, -, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hs ⟨m.val, by omega⟩ i (Fin.le_def.mpr (by dsimp only; omega))).trans hle⟩
    have hinj : Function.Injective
        (fun m : Fin (i.val + 1) ↦ (⟨m.val, by omega⟩ : Fin M)) :=
      fun _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)
    have hge : i.val + 1 ≤ (Finset.univ.filter fun j : Fin M ↦ s j ≤ k).card :=
      (by simp : i.val + 1 = (Finset.univ : Finset (Fin (i.val + 1))).card).trans_le
        ((Finset.card_image_of_injective _ hinj).symm.trans_le (Finset.card_le_card hsub))
    omega
  · intro hlt
    have hsub : (Finset.univ.filter fun j : Fin M ↦ s j ≤ k).image (fun j : Fin M ↦ j.val) ⊆
        Finset.range i.val := by
      intro v hv; rw [Finset.mem_image] at hv; rcases hv with ⟨j, hj, rfl⟩
      have hjk := (Finset.mem_filter.mp hj).2
      have hji : j < i := by by_contra! hij; have := hs i j hij; omega
      exact Finset.mem_range.mpr hji
    calc (Finset.univ.filter fun j : Fin M ↦ s j ≤ k).card
        = ((Finset.univ.filter fun j : Fin M ↦ s j ≤ k).image (fun j : Fin M ↦ j.val)).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range i.val).card := Finset.card_le_card hsub
      _ = i.val := Finset.card_range i.val

/-- Schedule recovery from cumulative notification counts: for any `RespectsSeniority s` with
`∀ i, s i ≤ H`, `s i` equals the number of epochs `k ≤ H` strictly prior to `i`'s notification. -/
theorem recoverSchedule_cumulativeNotifications {M H : ℕ} {s : Fin M → ℕ}
    (hs : RespectsSeniority s) (hH : ∀ i : Fin M, s i ≤ H) (i : Fin M) :
    s i = ((Finset.range (H + 1)).filter fun k ↦ cumulativeNotifications s k ≤ i.val).card := by
  have heq : (Finset.range (H + 1)).filter (fun k ↦ cumulativeNotifications s k ≤ i.val) =
      Finset.range (s i) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, cumulativeNotifications_le_iff_lt hs i k]
    have := hH i; omega
  rw [heq, Finset.card_range]

/-- Compile time-varying ONP threshold levels `Λ_k` by applying aggregator `q` to the cumulative
notifications of scenario schedules `scenSched ω` at each epoch `k`. -/
def compileONPThresholds {Ω : Type*} {M : ℕ} (scenSched : Ω → (Fin M → ℕ))
    (q : (Ω → ℝ) → ℝ) (k : ℕ) : ℝ :=
  q (fun ω ↦ (cumulativeNotifications (scenSched ω) k : ℝ))

/-- Whenever aggregator `q` is monotone, `compileONPThresholds scenSched q` is monotone in `k`. -/
theorem monotone_compileONPThresholds {Ω : Type*} {M : ℕ} (scenSched : Ω → (Fin M → ℕ))
    {q : (Ω → ℝ) → ℝ} (hq : Monotone q) :
    Monotone (compileONPThresholds scenSched q) := fun _ _ hk ↦
  hq fun ω ↦ Nat.cast_le.mpr (cumulativeNotifications_mono (scenSched ω) hk)

/-- Empirical mean aggregator over a finite scenario sample `S : Finset Ω`. -/
noncomputable def empiricalMeanAggregator {Ω : Type*} (S : Finset Ω) (v : Ω → ℝ) : ℝ :=
  (∑ ω ∈ S, v ω) / (S.card : ℝ)

/-- `empiricalMeanAggregator S` is monotone on `Ω → ℝ`. -/
theorem monotone_empiricalMeanAggregator {Ω : Type*} (S : Finset Ω) :
    Monotone (empiricalMeanAggregator S) := fun _ _ huv ↦
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ ↦ huv ω) (Nat.cast_nonneg _)

/-- For a nonempty finite sample `S`, `compileONPThresholds scenSched (empiricalMeanAggregator S) k`
lies in `[0, M]`. -/
theorem compileONPThresholds_empiricalMean_mem_Icc {Ω : Type*} {M : ℕ}
    (scenSched : Ω → (Fin M → ℕ)) {S : Finset Ω} (hS : S.Nonempty) (k : ℕ) :
    compileONPThresholds scenSched (empiricalMeanAggregator S) k ∈ Set.Icc (0 : ℝ) (M : ℝ) := by
  rw [compileONPThresholds, empiricalMeanAggregator, Set.mem_Icc]
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hpos.le, ?_⟩
  rw [div_le_iff₀ hpos]
  calc (∑ ω ∈ S, (cumulativeNotifications (scenSched ω) k : ℝ))
      ≤ ∑ _ω ∈ S, (M : ℝ) :=
      Finset.sum_le_sum fun ω _ ↦ Nat.cast_le.mpr (cumulativeNotifications_le (scenSched ω) k)
    _ = (M : ℝ) * (S.card : ℝ) := by simp [mul_comm]

/-- Nearest-integer cumulative target count `min M ⌊thresholds k⌉₊` at epoch `k`. -/
noncomputable def onpTargetCount (M : ℕ) (thresholds : ℕ → ℝ) (k : ℕ) : ℕ :=
  min M (round (thresholds k)).toNat

/-- Whenever `thresholds` is monotone nondecreasing, `onpTargetCount M thresholds` is monotone
nondecreasing. -/
theorem onpTargetCount_mono {M : ℕ} {thresholds : ℕ → ℝ} (hmono : Monotone thresholds) :
    Monotone (onpTargetCount M thresholds) := by
  intro k₁ k₂ hk; refine min_le_min le_rfl (Int.toNat_le_toNat ?_)
  rw [round_eq, round_eq]; exact Int.floor_mono (by linarith [hmono hk])

/-- Offline Notification Policy (`ONP`) schedule extracted from cumulative thresholds over
epochs `0..H`. -/
noncomputable def onpSchedule (M H : ℕ) (thresholds : ℕ → ℝ) : Fin M → ℕ := fun i ↦
  ((Finset.range (H + 1)).filter fun k ↦ onpTargetCount M thresholds k ≤ i.val).card

/-- `onpSchedule M H thresholds` respects seniority for any threshold curve `thresholds`. -/
theorem respectsSeniority_onpSchedule (M H : ℕ) (thresholds : ℕ → ℝ) :
    RespectsSeniority (onpSchedule M H thresholds) := by
  rw [respectsSeniority_iff]; intro i j hij
  exact Finset.card_le_card fun k hk ↦ by
    rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.trans hij⟩

/-- Causal online policy implementing ONP: at epoch `t`, notifies all unnotified employees whose
seniority index is below `onpTargetCount M thresholds t`. -/
noncomputable def onpOnlinePolicy (M : ℕ) (thresholds : ℕ → ℝ) : OnlineNotificationPolicy M :=
  fun t obs ↦ Finset.univ.filter fun i : Fin M ↦
    obs.notifiedAt i = none ∧ i.val < onpTargetCount M thresholds t

/-- When unnotified employees form the seniority suffix `{i | n ≤ i.val}` and
`n ≤ (round (thresholds t)).toNat ≤ M`, the number of notifications sent by `onpOnlinePolicy` at
epoch `t` equals the rounded residual `⌊thresholds t - n⌉₊`. -/
theorem onpOnlinePolicy_card_eq_round_residual {M t n : ℕ} {thresholds : ℕ → ℝ}
    {obs : OnlineObservableState M}
    (hobs : ∀ i : Fin M, obs.notifiedAt i = none ↔ n ≤ i.val)
    (hn : n ≤ (round (thresholds t)).toNat) (hM : (round (thresholds t)).toNat ≤ M) :
    (onpOnlinePolicy M thresholds t obs).card = (round (thresholds t - (n : ℝ))).toNat := by
  have hT : onpTargetCount M thresholds t = (round (thresholds t)).toNat := min_eq_right hM
  have hset : (onpOnlinePolicy M thresholds t obs).image (fun i : Fin M ↦ i.val) =
      Finset.Ico n (round (thresholds t)).toNat := by
    ext v; rw [Finset.mem_image, Finset.mem_Ico]; constructor
    · rintro ⟨i, hi, rfl⟩; rw [onpOnlinePolicy, Finset.mem_filter] at hi
      refine ⟨(hobs i).mp hi.2.1, ?_⟩; rw [← hT]; exact hi.2.2
    · rintro ⟨hnv, hvT⟩; refine ⟨⟨v, lt_of_lt_of_le hvT hM⟩, ?_, rfl⟩
      rw [onpOnlinePolicy, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (hobs _).mpr hnv, ?_⟩; rw [hT]; exact hvT
  have hcard : (onpOnlinePolicy M thresholds t obs).card = (round (thresholds t)).toNat - n := by
    calc (onpOnlinePolicy M thresholds t obs).card
        = ((onpOnlinePolicy M thresholds t obs).image (fun i : Fin M ↦ i.val)).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ = (Finset.Ico n (round (thresholds t)).toNat).card := by rw [hset]
      _ = (round (thresholds t)).toNat - n := Nat.card_Ico _ _
  rw [hcard, round_sub_natCast]; omega

private theorem onpSchedule_le_iff {M H : ℕ} {thresholds : ℕ → ℝ}
    (hmono : Monotone thresholds) (i : Fin M) {k : ℕ} (hk : k ≤ H) :
    onpSchedule M H thresholds i ≤ k ↔ i.val < onpTargetCount M thresholds k := by
  have hTmono := onpTargetCount_mono (M := M) hmono; rw [onpSchedule]; constructor
  · intro hcard; by_contra! hle
    have hsub : Finset.range (k + 1) ⊆
        (Finset.range (H + 1)).filter fun t ↦ onpTargetCount M thresholds t ≤ i.val := fun t ht ↦
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega),
        (hTmono (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))).trans hle⟩
    have := (Finset.card_range (k + 1)).symm.trans_le (Finset.card_le_card hsub); omega
  · intro hlt
    have hsub : (Finset.range (H + 1)).filter (fun t ↦ onpTargetCount M thresholds t ≤ i.val) ⊆
        Finset.range k := by
      intro t ht; rw [Finset.mem_filter] at ht
      by_contra hge; rw [Finset.mem_range, not_lt] at hge
      have := hTmono hge; omega
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range k)

/-- For monotone `thresholds` and every `k ≤ H`, the cumulative notifications under `onpSchedule`
match `onpTargetCount M thresholds k`. -/
theorem onpSchedule_cumulativeNotifications {M H : ℕ} {thresholds : ℕ → ℝ}
    (hmono : Monotone thresholds) {k : ℕ} (hk : k ≤ H) :
    cumulativeNotifications (onpSchedule M H thresholds) k = onpTargetCount M thresholds k := by
  rw [cumulativeNotifications_def]
  have heq : (Finset.univ.filter fun i : Fin M ↦ onpSchedule M H thresholds i ≤ k).image
      (fun i : Fin M ↦ i.val) = Finset.range (onpTargetCount M thresholds k) := by
    ext v; rw [Finset.mem_image, Finset.mem_range]; constructor
    · rintro ⟨i, hi, rfl⟩; exact (onpSchedule_le_iff hmono i hk).mp (Finset.mem_filter.mp hi).2
    · intro hv; have hvM : v < M := lt_of_lt_of_le hv (min_le_left _ _)
      exact ⟨⟨v, hvM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (onpSchedule_le_iff hmono ⟨v, hvM⟩ hk).mpr hv⟩, rfl⟩
  calc (Finset.univ.filter fun i : Fin M ↦ onpSchedule M H thresholds i ≤ k).card
      = ((Finset.univ.filter fun i : Fin M ↦ onpSchedule M H thresholds i ≤ k).image
          (fun i : Fin M ↦ i.val)).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ = (Finset.range (onpTargetCount M thresholds k)).card := by rw [heq]
    _ = onpTargetCount M thresholds k := Finset.card_range _

/-- Exact equivalence between the causal online execution of `onpOnlinePolicy` and the offline
schedule `onpSchedule`: when `thresholds` is monotone and reaches target `M` by epoch `H`,
`onlineSchedule (onpOnlinePolicy M thresholds) H r i = some (onpSchedule M H thresholds i)` for
every employee `i` and response-delay vector `r`. -/
theorem onlineSchedule_onpOnlinePolicy_eq {M H : ℕ} {thresholds : ℕ → ℝ}
    (hmono : Monotone thresholds) (hH : onpTargetCount M thresholds H = M)
    (r : Fin M → ℕ) (i : Fin M) :
    onlineSchedule (onpOnlinePolicy M thresholds) H r i = some (onpSchedule M H thresholds i) := by
  have hsim : ∀ k ≤ H + 1, ∀ j : Fin M,
      simulateOnlineEpochs (onpOnlinePolicy M thresholds) r k j =
        if onpSchedule M H thresholds j < k then some (onpSchedule M H thresholds j) else none := by
    intro k hk; induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j; have ihk := ih (Nat.le_of_succ_le hk); rw [simulateOnlineEpochs_succ]
      by_cases hlt : onpSchedule M H thresholds j < k
      · simp only [ihk j, hlt, ↓reduceIte, Nat.lt_succ_of_lt hlt]
      · simp only [ihk j, hlt, ↓reduceIte]
        have hkH : k ≤ H := Nat.lt_succ_iff.mp hk
        have hmem_iff : j ∈ onpOnlinePolicy M thresholds k
            (observableAt (simulateOnlineEpochs (onpOnlinePolicy M thresholds) r k) k r) ↔
            j.val < onpTargetCount M thresholds k := by
          rw [onpOnlinePolicy, Finset.mem_filter]; simp [ihk j, hlt]
        rw [← onpSchedule_le_iff hmono j hkH] at hmem_iff
        split_ifs with hmem hlt2
        · have := hmem_iff.mp hmem; have heq : onpSchedule M H thresholds j = k := by omega
          rw [heq]
        · have := hmem_iff.mp hmem; omega
        · have := mt hmem_iff.mpr hmem; omega
        · rfl
  have hleH : onpSchedule M H thresholds i ≤ H := by
    rw [onpSchedule_le_iff hmono i le_rfl, hH]; exact i.isLt
  simp only [onlineSchedule_def, hsim (H + 1) le_rfl i, Nat.lt_succ_iff.mpr hleH, ↓reduceIte]

end Papers.arxiv_2312_06139
