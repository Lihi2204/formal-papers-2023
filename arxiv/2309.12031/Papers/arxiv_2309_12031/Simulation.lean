module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Jäger, Philipp Warode, "Simple
   Approximation Algorithms for Minimizing the Total Weighted Completion Time of
   Precedence-Constrained Jobs", arXiv:2309.12031, https://arxiv.org/abs/2309.12031. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12031.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Non-Clairvoyant Rate Rules and Event-Driven Simulation

Formalizes non-clairvoyant tentative-schedule updates (`arXiv:2309.12031`, Sections 2–4):

* `RateRule`: a non-clairvoyant processing-rate rule mapping each upward-closed unfinished job
  set `U` (without inspecting processing times `p`) to valid rates `R(U)`.
* `SimResult`, `activeSet`, `nextEvent`, `simulateFrom`, `simulate`: event-driven piecewise
  simulation updating processing rates at time `0` and at the first `n - 1` job completion times,
  recording completion times `C_j`, active times `μ_j`, and inactive times `λ_j`.
* `simulateFrom_shift`, `simulateFrom_active_add_inactive`: shift equivariance and
  `C_j = μ_j + λ_j`.
* `simulatePiecewise`, `simulateSchedule`, `simulateSingleSchedule`: realization of any simulated
  rate rule as a genuine `FeasibleSchedule` with interval-integrable rates.
-/

public section

namespace Papers.arxiv_2309_12031

open Finset

/-! ### Non-clairvoyant rate rules -/

/-- A non-clairvoyant rate rule for instance `I` on `m` identical parallel machines: its rate
assignment for any upward-closed set `U` of unfinished jobs depends only on `U` (not on the
unknown processing times `p`). -/
structure RateRule {J : Type*} [Fintype J] (I : SchedulingInstance J) (m : ℕ) where
  /-- Constant processing rate `R_j(U)` assigned to each job `j` while unfinished set is `U`. -/
  rate : Finset J → J → ℝ
  /-- Rates are nonnegative. -/
  rate_nonneg : ∀ U, I.IsUpwardClosed U → ∀ j, 0 ≤ rate U j
  /-- Each job receives rate at most `1`. -/
  rate_le_one : ∀ U, I.IsUpwardClosed U → ∀ j, rate U j ≤ 1
  /-- Total rate across all jobs is at most `m`. -/
  sum_rate_le : ∀ U, I.IsUpwardClosed U → ∑ j : J, rate U j ≤ m
  /-- Unavailable or finished jobs receive rate `0`. -/
  rate_zero_of_not_available : ∀ U, I.IsUpwardClosed U → ∀ j, j ∉ I.available U → rate U j = 0
  /-- Whenever `U` is nonempty, some available job receives strictly positive rate. -/
  exists_pos_rate : ∀ U, I.IsUpwardClosed U → U.Nonempty → ∃ i ∈ I.available U, 0 < rate U i

/-! ### Event-driven simulation -/

/-- Result of simulating a `RateRule` from an unfinished subset `U` with remaining processing
times `rem`: the list of emitted phases, completion times, active times `μ`, and inactive
times `λ`. -/
structure SimResult (J : Type*) where
  /-- Sequence of constant-rate phases. -/
  phases : List (SchedulePhase J)
  /-- Completion time of each job in `U` (and final clock outside `U`). -/
  completion : J → ℝ
  /-- Total active time `μ_j` of each job in `U`. -/
  activeTime : J → ℝ
  /-- Total inactive time `λ_j` of each job in `U`. -/
  inactiveTime : J → ℝ

/-- The set `A(U, r)` of active jobs in `U` under rate vector `r`: jobs `j ∈ U` that have an
available ancestor `i ∈ F(U)` (possibly `i = j`) with `r i < 1` (`arXiv:2309.12031`, Sec. 4). -/
noncomputable def activeSet {J : Type*} (I : SchedulingInstance J) (U : Finset J)
    (r : J → ℝ) : Finset J := by
  classical exact U.filter fun j => ∃ i ∈ I.available U, I.Reachable i j ∧ r i < 1

theorem mem_activeSet {J : Type*} {I : SchedulingInstance J} {U : Finset J} {r : J → ℝ} {j : J} :
    j ∈ activeSet I U r ↔ j ∈ U ∧ ∃ i ∈ I.available U, I.Reachable i j ∧ r i < 1 := by
  classical simp [activeSet]

/-- Next job to finish and duration `Δ` of the current constant-rate phase from unfinished set `U`
with remaining processing times `rem` under rate vector `r`. -/
noncomputable def nextEvent {J : Type*} (I : SchedulingInstance J) (U : Finset J)
    (rem r : J → ℝ) (hpos : ∃ i ∈ I.available U, 0 < r i) : J × ℝ := by
  classical
  by_cases hzero : ∃ i ∈ I.available U, rem i = 0
  · exact (hzero.choose, 0)
  · let P : Finset J := (I.available U).filter fun i => 0 < r i
    have hPne : P.Nonempty := by
      obtain ⟨i, hiF, hri⟩ := hpos
      exact ⟨i, Finset.mem_filter.mpr ⟨hiF, hri⟩⟩
    have hex := Finset.exists_min_image P (fun i => rem i / r i) hPne
    exact (hex.choose, rem hex.choose / r hex.choose)

/-- Core specification of `nextEvent`: the chosen job `j` is available, `0 ≤ Δ`, every remaining
processing time stays nonnegative (`r i * Δ ≤ rem i`), and `j` completes (`r j * Δ = rem j`). -/
theorem nextEvent_spec {J : Type*} {I : SchedulingInstance J} {U : Finset J} {rem r : J → ℝ}
    (hpos : ∃ i ∈ I.available U, 0 < r i)
    (hrem : ∀ i ∈ U, 0 ≤ rem i) (hrnn : ∀ i, 0 ≤ r i) :
    let ev := nextEvent I U rem r hpos
    ev.1 ∈ I.available U ∧ 0 ≤ ev.2 ∧
      (∀ i ∈ I.available U, r i * ev.2 ≤ rem i) ∧
      r ev.1 * ev.2 = rem ev.1 ∧
      (0 < ev.2 → 0 < r ev.1) := by
  classical
  unfold nextEvent
  split_ifs with hzero
  · set j := hzero.choose
    have hj := hzero.choose_spec
    refine ⟨hj.1, le_rfl, fun i hi => ?_, by rw [hj.2, mul_zero],
      fun hlt => absurd hlt (lt_irrefl 0)⟩
    simpa using hrem i (I.available_subset U hi)
  · push Not at hzero
    set P : Finset J := (I.available U).filter fun i => 0 < r i
    have hPne : P.Nonempty := by
      obtain ⟨i, hiF, hri⟩ := hpos
      exact ⟨i, Finset.mem_filter.mpr ⟨hiF, hri⟩⟩
    set hex := Finset.exists_min_image P (fun i => rem i / r i) hPne
    set j := hex.choose
    have hjP : j ∈ P := hex.choose_spec.1
    have hjmin : ∀ i ∈ P, rem j / r j ≤ rem i / r i := hex.choose_spec.2
    have hjF : j ∈ I.available U := (Finset.mem_filter.mp hjP).1
    have hrj : 0 < r j := (Finset.mem_filter.mp hjP).2
    have hremj : 0 ≤ rem j := hrem j (I.available_subset U hjF)
    refine ⟨hjF, div_nonneg hremj hrj.le, fun i hi => ?_, ?_, fun _ => hrj⟩
    · by_cases hri : 0 < r i
      · have hiP : i ∈ P := Finset.mem_filter.mpr ⟨hi, hri⟩
        have hle := hjmin i hiP
        have hmul := (le_div_iff₀ hri).mp hle
        linarith [mul_comm (rem j / r j) (r i)]
      · have hri0 : r i = 0 := le_antisymm (not_lt.mp hri) (hrnn i)
        simpa [hri0] using hrem i (I.available_subset U hi)
    · exact mul_div_cancel₀ _ hrj.ne'

private theorem nextEvent_fst_mem {J : Type*} {I : SchedulingInstance J} {U : Finset J}
    {rem r : J → ℝ} (hpos : ∃ i ∈ I.available U, 0 < r i) :
    (nextEvent I U rem r hpos).1 ∈ I.available U := by
  classical
  unfold nextEvent
  split_ifs with hzero
  · exact hzero.choose_spec.1
  · let P : Finset J := (I.available U).filter fun i => 0 < r i
    have hPne : P.Nonempty := by
      obtain ⟨i, hiF, hri⟩ := hpos
      exact ⟨i, Finset.mem_filter.mpr ⟨hiF, hri⟩⟩
    exact (Finset.mem_filter.mp
      (Finset.exists_min_image P (fun i => rem i / r i) hPne).choose_spec.1).1

section Simulation

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Event-driven simulation of a non-clairvoyant `RateRule` starting at time `t` with unfinished
jobs `U` and remaining processing times `rem`, defined by well-founded recursion on `U.card`. -/
noncomputable def simulateFrom (I : SchedulingInstance J) {m : ℕ} (rule : RateRule I m) :
    (U : Finset J) → I.IsUpwardClosed U → (t : ℝ) → (rem : J → ℝ) → SimResult J :=
  fun U hU t rem =>
    if hne : U.Nonempty then
      let r := rule.rate U
      let hpos := rule.exists_pos_rate U hU hne
      let ev := nextEvent I U rem r hpos
      let j := ev.1
      let Δ := max 0 ev.2
      let hΔ : 0 ≤ Δ := le_max_left 0 ev.2
      let ph : SchedulePhase J := ⟨t, Δ, hΔ, r⟩
      let rem' : J → ℝ := fun i => if i ∈ I.available U then rem i - r i * Δ else rem i
      have hjF : j ∈ I.available U := nextEvent_fst_mem hpos
      have hjU : j ∈ U := I.available_subset U hjF
      have _hcard : (U.erase j).card < U.card := Finset.card_erase_lt_of_mem hjU
      let hU' : I.IsUpwardClosed (U.erase j) := I.isUpwardClosed_erase hU hjF
      let sub := simulateFrom I rule (U.erase j) hU' (t + Δ) rem'
      let A := activeSet I U r
      { phases := ph :: sub.phases
        completion := fun k => if k = j then t + Δ else sub.completion k
        activeTime := fun k =>
          if k = j then (if k ∈ A then Δ else 0)
          else (if k ∈ A then Δ else 0) + sub.activeTime k
        inactiveTime := fun k =>
          if k = j then (if k ∈ A then 0 else Δ)
          else (if k ∈ A then 0 else Δ) + sub.inactiveTime k }
    else
      { phases := []
        completion := fun _ => t
        activeTime := fun _ => 0
        inactiveTime := fun _ => 0 }
termination_by U _ _ _ => U.card

/-- Full simulation of a `RateRule` on instance `I` from time `0` with all jobs unfinished. -/
noncomputable def simulate (I : SchedulingInstance J) {m : ℕ} (rule : RateRule I m) :
    SimResult J :=
  simulateFrom I rule Finset.univ I.isUpwardClosed_univ 0 I.p

theorem simulate_eq_simulateFrom (I : SchedulingInstance J) {m : ℕ} (rule : RateRule I m) :
    simulate I rule = simulateFrom I rule Finset.univ I.isUpwardClosed_univ 0 I.p := by
  rfl

theorem simulateFrom_empty (I : SchedulingInstance J) {m : ℕ} (rule : RateRule I m)
    (hU : I.IsUpwardClosed ∅) (t : ℝ) (rem : J → ℝ) :
    simulateFrom I rule ∅ hU t rem = ⟨[], fun _ => t, fun _ => 0, fun _ => 0⟩ := by
  rw [simulateFrom]
  simp

/-- Unfolding equation for `simulateFrom` on a nonempty unfinished set `U` when `rem ≥ 0` on `U`. -/
theorem simulateFrom_nonempty (I : SchedulingInstance J) {m : ℕ} (rule : RateRule I m)
    {U : Finset J} (hU : I.IsUpwardClosed U) (hne : U.Nonempty) (t : ℝ) {rem : J → ℝ}
    (hrem : ∀ i ∈ U, 0 ≤ rem i) :
    let r := rule.rate U
    let hpos := rule.exists_pos_rate U hU hne
    let ev := nextEvent I U rem r hpos
    let j := ev.1
    let Δ := ev.2
    let hspec := nextEvent_spec hpos hrem (rule.rate_nonneg U hU)
    let hU' := I.isUpwardClosed_erase hU hspec.1
    let rem' : J → ℝ := fun i => if i ∈ I.available U then rem i - r i * Δ else rem i
    let sub := simulateFrom I rule (U.erase j) hU' (t + Δ) rem'
    let A := activeSet I U r
    (simulateFrom I rule U hU t rem).phases = ⟨t, Δ, hspec.2.1, r⟩ :: sub.phases ∧
    (simulateFrom I rule U hU t rem).completion =
      (fun k => if k = j then t + Δ else sub.completion k) ∧
    (simulateFrom I rule U hU t rem).activeTime =
      (fun k => if k = j then (if k ∈ A then Δ else 0)
        else (if k ∈ A then Δ else 0) + sub.activeTime k) ∧
    (simulateFrom I rule U hU t rem).inactiveTime =
      (fun k => if k = j then (if k ∈ A then 0 else Δ)
        else (if k ∈ A then 0 else Δ) + sub.inactiveTime k) := by
  intro r hpos ev j Δ hspec hU' rem' sub A
  have hmax : max 0 Δ = Δ := max_eq_right hspec.2.1
  have hunf : simulateFrom I rule U hU t rem =
      { phases := ⟨t, Δ, hspec.2.1, r⟩ :: sub.phases
        completion := fun k => if k = j then t + Δ else sub.completion k
        activeTime := fun k => if k = j then (if k ∈ A then Δ else 0)
          else (if k ∈ A then Δ else 0) + sub.activeTime k
        inactiveTime := fun k => if k = j then (if k ∈ A then 0 else Δ)
          else (if k ∈ A then 0 else Δ) + sub.inactiveTime k } := by
    rw [simulateFrom]
    simp only [hne, ↓reduceDIte]
    dsimp only [r, hpos, ev, j, Δ, hU', rem', sub, A] at hmax ⊢
    simp only [hmax]
  rw [hunf]
  exact ⟨rfl, rfl, rfl, rfl⟩

private lemma nextEvent_step_ready {I : SchedulingInstance J} {m : ℕ} (rule : RateRule I m)
    {U : Finset J} (hU : I.IsUpwardClosed U) (hne : U.Nonempty)
    {rem : J → ℝ} (hrem : ∀ i ∈ U, 0 ≤ rem i) {n : ℕ} (hcard : U.card = n + 1) :
    let r := rule.rate U
    let hpos := rule.exists_pos_rate U hU hne
    let ev := nextEvent I U rem r hpos
    ev.1 ∈ I.available U ∧ 0 ≤ ev.2 ∧
      (∀ i ∈ I.available U, r i * ev.2 ≤ rem i) ∧
      r ev.1 * ev.2 = rem ev.1 ∧ (0 < ev.2 → 0 < r ev.1) ∧
      ev.1 ∈ U ∧ (U.erase ev.1).card = n ∧
      ∀ i ∈ U.erase ev.1,
        0 ≤ (if i ∈ I.available U then rem i - r i * ev.2 else rem i) := by
  have hspec := nextEvent_spec (rule.exists_pos_rate U hU hne) hrem (rule.rate_nonneg U hU)
  have hjU : (nextEvent I U rem (rule.rate U) (rule.exists_pos_rate U hU hne)).1 ∈ U :=
    I.available_subset U hspec.1
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2, hjU,
    by rw [Finset.card_erase_of_mem hjU, hcard]; omega, fun i hi => ?_⟩
  split_ifs with hiF
  · linarith [hspec.2.2.1 i hiF]
  · exact hrem i (Finset.mem_of_mem_erase hi)

/-- Time-shift equivariance of `simulateFrom`: shifting the start clock by `t` shifts completion
times by `t` and leaves active/inactive times unchanged. -/
theorem simulateFrom_shift (I : SchedulingInstance J) {m : ℕ} (rule : RateRule I m)
    {U : Finset J} (hU : I.IsUpwardClosed U) (t : ℝ) {rem : J → ℝ}
    (hrem : ∀ i ∈ U, 0 ≤ rem i) :
    (∀ k ∈ U, (simulateFrom I rule U hU t rem).completion k =
      t + (simulateFrom I rule U hU 0 rem).completion k) ∧
    (∀ k ∈ U, (simulateFrom I rule U hU t rem).activeTime k =
      (simulateFrom I rule U hU 0 rem).activeTime k) ∧
    (∀ k ∈ U, (simulateFrom I rule U hU t rem).inactiveTime k =
      (simulateFrom I rule U hU 0 rem).inactiveTime k) := by
  suffices h : ∀ (n : ℕ) (U : Finset J) (hU : I.IsUpwardClosed U), U.card = n →
      ∀ (t : ℝ) (rem : J → ℝ), (∀ i ∈ U, 0 ≤ rem i) →
        (∀ k ∈ U, (simulateFrom I rule U hU t rem).completion k =
          t + (simulateFrom I rule U hU 0 rem).completion k) ∧
        (∀ k ∈ U, (simulateFrom I rule U hU t rem).activeTime k =
          (simulateFrom I rule U hU 0 rem).activeTime k) ∧
        (∀ k ∈ U, (simulateFrom I rule U hU t rem).inactiveTime k =
          (simulateFrom I rule U hU 0 rem).inactiveTime k) from
    h U.card U hU rfl t rem hrem
  intro n
  induction n with
  | zero =>
    intro U hU hcard t rem _
    have hU0 : U = ∅ := Finset.card_eq_zero.mp hcard
    subst hU0
    simp
  | succ n ih =>
    intro U hU hcard t rem hrem
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    have ht := simulateFrom_nonempty I rule hU hne t hrem
    have h0 := simulateFrom_nonempty I rule hU hne 0 hrem
    obtain ⟨hjF, _, _, _, _, _, hU'card, hrem'⟩ := nextEvent_step_ready rule hU hne hrem hcard
    set ev := nextEvent I U rem (rule.rate U) (rule.exists_pos_rate U hU hne)
    let rem' : J → ℝ := fun i => if i ∈ I.available U then rem i - rule.rate U i * ev.2 else rem i
    have ih1 := ih (U.erase ev.1) (I.isUpwardClosed_erase hU hjF) hU'card (t + ev.2) rem' hrem'
    have ih2 := ih (U.erase ev.1) (I.isUpwardClosed_erase hU hjF) hU'card ev.2 rem' hrem'
    refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · rw [ht.2.1, h0.2.1]
      dsimp only
      by_cases hkj : k = ev.1
      · rw [ite_eq_left hkj, ite_eq_left hkj]; ring
      · rw [ite_eq_right hkj, ite_eq_right hkj]
        have hk' : k ∈ U.erase ev.1 := Finset.mem_erase.mpr ⟨hkj, hk⟩
        rw [ih1.1 k hk', zero_add, ih2.1 k hk']
        ring
    · rw [ht.2.2.1, h0.2.2.1]
      dsimp only
      by_cases hkj : k = ev.1
      · rw [ite_eq_left hkj, ite_eq_left hkj]
      · rw [ite_eq_right hkj, ite_eq_right hkj]
        have hk' : k ∈ U.erase ev.1 := Finset.mem_erase.mpr ⟨hkj, hk⟩
        rw [ih1.2.1 k hk', zero_add, ih2.2.1 k hk']
    · rw [ht.2.2.2, h0.2.2.2]
      dsimp only
      by_cases hkj : k = ev.1
      · rw [ite_eq_left hkj, ite_eq_left hkj]
      · rw [ite_eq_right hkj, ite_eq_right hkj]
        have hk' : k ∈ U.erase ev.1 := Finset.mem_erase.mpr ⟨hkj, hk⟩
        rw [ih1.2.2 k hk', zero_add, ih2.2.2 k hk']

/-- In `simulateFrom`, every job `k ∈ U` satisfies `C_k = t + μ_k + λ_k`
(in particular `C_k = μ_k + λ_k` at `t = 0`, `arXiv:2309.12031`, Section 4). -/
theorem simulateFrom_active_add_inactive (I : SchedulingInstance J) {m : ℕ} (rule : RateRule I m)
    {U : Finset J} (hU : I.IsUpwardClosed U) (t : ℝ) {rem : J → ℝ}
    (hrem : ∀ i ∈ U, 0 ≤ rem i) :
    ∀ k ∈ U, (simulateFrom I rule U hU t rem).completion k =
      t + (simulateFrom I rule U hU t rem).activeTime k +
        (simulateFrom I rule U hU t rem).inactiveTime k := by
  suffices h : ∀ (n : ℕ) (U : Finset J) (hU : I.IsUpwardClosed U), U.card = n →
      ∀ (t : ℝ) (rem : J → ℝ), (∀ i ∈ U, 0 ≤ rem i) →
        ∀ k ∈ U, (simulateFrom I rule U hU t rem).completion k =
          t + (simulateFrom I rule U hU t rem).activeTime k +
            (simulateFrom I rule U hU t rem).inactiveTime k from
    h U.card U hU rfl t rem hrem
  intro n
  induction n with
  | zero =>
    intro U hU hcard _ _ _ k hk
    have hU0 : U = ∅ := Finset.card_eq_zero.mp hcard
    subst hU0
    exact absurd hk (Finset.notMem_empty k)
  | succ n ih =>
    intro U hU hcard t rem hrem k hk
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hs := simulateFrom_nonempty I rule hU hne t hrem
    obtain ⟨hjF, _, _, _, _, _, hU'card, hrem'⟩ := nextEvent_step_ready rule hU hne hrem hcard
    set ev := nextEvent I U rem (rule.rate U) (rule.exists_pos_rate U hU hne)
    let rem' : J → ℝ := fun i => if i ∈ I.available U then rem i - rule.rate U i * ev.2 else rem i
    rw [hs.2.1, hs.2.2.1, hs.2.2.2]
    dsimp only
    by_cases hkj : k = ev.1
    · rw [ite_eq_left hkj, ite_eq_left hkj, ite_eq_left hkj]
      split_ifs <;> ring
    · rw [ite_eq_right hkj, ite_eq_right hkj, ite_eq_right hkj]
      have hk' : k ∈ U.erase ev.1 := Finset.mem_erase.mpr ⟨hkj, hk⟩
      have hsub := ih (U.erase ev.1) (I.isUpwardClosed_erase hU hjF) hU'card (t + ev.2) rem' hrem'
        k hk'
      split_ifs <;> linarith

/-- Every simulated `RateRule` yields a genuine `PiecewiseSchedule` (and hence `FeasibleSchedule`)
on `m` identical parallel machines with the same completion times. -/
theorem simulateFrom_properties (I : SchedulingInstance J) {m : ℕ} (rule : RateRule I m)
    {U : Finset J} (hU : I.IsUpwardClosed U) (t : ℝ) {rem : J → ℝ}
    (hrem : ∀ i ∈ U, 0 ≤ rem i) :
    let res := simulateFrom I rule U hU t rem
    (∀ k ∈ U, t ≤ res.completion k) ∧
    (∀ k ∈ U, ∀ l ∈ U, I.prec k l → res.completion k ≤ res.completion l) ∧
    (∀ (idx : ℕ) (hidx : idx < res.phases.length),
      (res.phases[idx]).startTime = t + ((res.phases.take idx).map SchedulePhase.duration).sum) ∧
    (∀ ph ∈ res.phases, (∀ j, 0 ≤ ph.rate j) ∧ (∀ j, ph.rate j ≤ 1) ∧
      (∑ j : J, ph.rate j ≤ m) ∧ t ≤ ph.startTime ∧
      (∀ k ∈ U, ∀ l ∈ U, I.prec k l → ph.startTime < res.completion k → ph.rate l = 0)) ∧
    (∀ j ∈ U, rem j ≤ (res.phases.map fun ph => ph.workBefore j (res.completion j)).sum) := by
  suffices h : ∀ (n : ℕ) (U : Finset J) (hU : I.IsUpwardClosed U), U.card = n →
      ∀ (t : ℝ) (rem : J → ℝ), (∀ i ∈ U, 0 ≤ rem i) →
        let res := simulateFrom I rule U hU t rem
        (∀ k ∈ U, t ≤ res.completion k) ∧
        (∀ k ∈ U, ∀ l ∈ U, I.prec k l → res.completion k ≤ res.completion l) ∧
        (∀ (idx : ℕ) (hidx : idx < res.phases.length),
          (res.phases[idx]).startTime =
            t + ((res.phases.take idx).map SchedulePhase.duration).sum) ∧
        (∀ ph ∈ res.phases, (∀ j, 0 ≤ ph.rate j) ∧ (∀ j, ph.rate j ≤ 1) ∧
          (∑ j : J, ph.rate j ≤ m) ∧ t ≤ ph.startTime ∧
          (∀ k ∈ U, ∀ l ∈ U, I.prec k l → ph.startTime < res.completion k → ph.rate l = 0)) ∧
        (∀ j ∈ U, rem j ≤
          (res.phases.map fun ph => ph.workBefore j (res.completion j)).sum) from
    h U.card U hU rfl t rem hrem
  intro n
  induction n with
  | zero =>
    intro U hU hcard t rem _
    have hU0 : U = ∅ := Finset.card_eq_zero.mp hcard
    subst hU0
    simp [simulateFrom_empty]
  | succ n ih =>
    intro U hU hcard t rem hrem
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hs := simulateFrom_nonempty I rule hU hne t hrem
    set r := rule.rate U
    set hpos := rule.exists_pos_rate U hU hne
    set ev := nextEvent I U rem r hpos
    set j := ev.1
    set Δ := ev.2
    have hspec := nextEvent_spec hpos hrem (rule.rate_nonneg U hU)
    have hjU : j ∈ U := I.available_subset U hspec.1
    have hU'card : (U.erase j).card = n := by
      rw [Finset.card_erase_of_mem hjU, hcard]; omega
    let hU' := I.isUpwardClosed_erase hU hspec.1
    let rem' : J → ℝ := fun i => if i ∈ I.available U then rem i - r i * Δ else rem i
    have hrem' : ∀ i ∈ U.erase j, 0 ≤ rem' i := by
      intro i hi
      dsimp only [rem']
      split_ifs with hiF
      · linarith [hspec.2.2.1 i hiF]
      · exact hrem i (Finset.mem_of_mem_erase hi)
    have hsub := ih (U.erase j) hU' hU'card (t + Δ) rem' hrem'
    set sub := simulateFrom I rule (U.erase j) hU' (t + Δ) rem'
    let ph₀ : SchedulePhase J := ⟨t, Δ, hspec.2.1, r⟩
    have hres_ph : (simulateFrom I rule U hU t rem).phases = ph₀ :: sub.phases := hs.1
    have hres_comp : (simulateFrom I rule U hU t rem).completion =
        fun k => if k = j then t + Δ else sub.completion k := hs.2.1
    dsimp only
    rw [hres_ph, hres_comp]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      by_cases hkj : k = j
      · simp only [hkj, ↓reduceIte]; linarith [hspec.2.1]
      · simp only [hkj, ↓reduceIte]
        have hk' : k ∈ U.erase j := Finset.mem_erase.mpr ⟨hkj, hk⟩
        linarith [hspec.2.1, hsub.1 k hk']
    · intro k hk l hl hkl
      by_cases hkj : k = j <;> by_cases hlj : l = j
      · simp [hkj, hlj]
      · simp only [hkj, hlj, ↓reduceIte]
        exact hsub.1 l (Finset.mem_erase.mpr ⟨hlj, hl⟩)
      · subst hlj
        exact absurd hkl ((I.mem_available.mp hspec.1).2 k hk)
      · simp only [hkj, hlj, ↓reduceIte]
        exact hsub.2.1 k (Finset.mem_erase.mpr ⟨hkj, hk⟩) l (Finset.mem_erase.mpr ⟨hlj, hl⟩) hkl
    · intro idx hidx
      cases idx with
      | zero => simp [ph₀]
      | succ idx' =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hidx
        simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons, ph₀]
        rw [hsub.2.2.1 idx' hidx]
        ring
    · intro ph hph
      rcases List.mem_cons.mp hph with rfl | hphsub
      · refine ⟨rule.rate_nonneg U hU, rule.rate_le_one U hU, rule.sum_rate_le U hU, le_rfl,
          fun k hk l _ hkl _ => ?_⟩
        refine rule.rate_zero_of_not_available U hU l fun hlF => ?_
        exact (I.mem_available.mp hlF).2 k hk hkl
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hsub.2.2.2.1 ph hphsub
        refine ⟨h1, h2, h3, by linarith [hspec.2.1], fun k hk l hl hkl hlt => ?_⟩
        by_cases hkj : k = j
        · simp only [hkj, ↓reduceIte] at hlt
          linarith
        · simp only [hkj, ↓reduceIte] at hlt
          have hlj : l ≠ j := fun hlj => by
            subst hlj
            exact (I.mem_available.mp hspec.1).2 k hk hkl
          exact h5 k (Finset.mem_erase.mpr ⟨hkj, hk⟩) l (Finset.mem_erase.mpr ⟨hlj, hl⟩) hkl hlt
    · intro x hx
      by_cases hxj : x = j
      · subst hxj
        simp only [↓reduceIte, List.map_cons, List.sum_cons]
        have hph0_work : ph₀.workBefore j (t + Δ) = r j * Δ :=
          ph₀.workBefore_of_le j le_rfl
        have htail_nn : 0 ≤ (sub.phases.map fun ph => ph.workBefore j (t + Δ)).sum :=
          List.sum_nonneg fun v hv => by
            obtain ⟨ph, hph, rfl⟩ := List.mem_map.mp hv
            exact ph.workBefore_nonneg ((hsub.2.2.2.1 ph hph).1 j) _
        rw [hph0_work]
        linarith [hspec.2.2.2.1]
      · simp only [hxj, ↓reduceIte, List.map_cons, List.sum_cons]
        have hx' : x ∈ U.erase j := Finset.mem_erase.mpr ⟨hxj, hx⟩
        have hle : t + Δ ≤ sub.completion x := hsub.1 x hx'
        have hph0_work : ph₀.workBefore x (sub.completion x) = r x * Δ :=
          ph₀.workBefore_of_le x hle
        have hsub_done := hsub.2.2.2.2 x hx'
        rw [hph0_work]
        dsimp only [rem'] at hsub_done
        by_cases hxF : x ∈ I.available U
        · simp only [hxF, ↓reduceIte] at hsub_done
          linarith
        · simp only [hxF, ↓reduceIte] at hsub_done
          have hrx0 : r x = 0 := rule.rate_zero_of_not_available U hU x hxF
          rw [hrx0, zero_mul, zero_add]
          exact hsub_done

/-- The `PiecewiseSchedule` produced by simulating a `RateRule` on instance `I`. -/
noncomputable def simulatePiecewise (I : SchedulingInstance J) {m : ℕ} (rule : RateRule I m) :
    PiecewiseSchedule I m 1 := by
  have hp := simulateFrom_properties I rule I.isUpwardClosed_univ 0 (fun i _ => I.p_nonneg i)
  refine
    { phases := (simulateFrom I rule Finset.univ I.isUpwardClosed_univ 0 I.p).phases
      completion := (simulateFrom I rule Finset.univ I.isUpwardClosed_univ 0 I.p).completion
      contiguous := fun k hk => by simpa using hp.2.2.1 k hk
      rate_nonneg := fun ph hph => (hp.2.2.2.1 ph hph).1
      rate_le_cap := fun ph hph => (hp.2.2.2.1 ph hph).2.1
      sum_rate_le := fun ph hph => (hp.2.2.2.1 ph hph).2.2.1
      completion_nonneg := fun j => hp.1 j (Finset.mem_univ j)
      prec_completion := fun k j hkj => hp.2.1 k (Finset.mem_univ k) j (Finset.mem_univ j) hkj
      prec_phase := fun ph hph k j hkj hlt =>
        (hp.2.2.2.1 ph hph).2.2.2.2 k (Finset.mem_univ k) j (Finset.mem_univ j) hkj hlt
      completed := fun j => hp.2.2.2.2 j (Finset.mem_univ j) }

/-- The genuine `ParallelMachineSchedule` (with interval-integrable rate functions) produced by
simulating a `RateRule` on instance `I`. -/
noncomputable def simulateSchedule (I : SchedulingInstance J) {m : ℕ} (rule : RateRule I m) :
    ParallelMachineSchedule I m :=
  (simulatePiecewise I rule).toFeasibleSchedule zero_le_one (Nat.cast_nonneg m)

theorem simulateSchedule_completion (I : SchedulingInstance J) {m : ℕ} (rule : RateRule I m) :
    (simulateSchedule I rule).completion = (simulate I rule).completion := by
  unfold simulateSchedule
  rw [PiecewiseSchedule.toFeasibleSchedule_completion]
  unfold simulatePiecewise simulate
  rfl

/-- On a single machine (`m = 1`), `simulateSchedule` produces a `SingleMachineSchedule`. -/
noncomputable def simulateSingleSchedule (I : SchedulingInstance J) (rule : RateRule I 1) :
    SingleMachineSchedule I :=
  let S := simulateSchedule I rule
  { rate := S.rate
    completion := S.completion
    integrable := S.integrable
    rate_nonneg := S.rate_nonneg
    rate_le_cap := S.rate_le_cap
    sum_rate_le := fun t => by simpa using S.sum_rate_le t
    completion_nonneg := S.completion_nonneg
    prec_completion := S.prec_completion
    rate_zero_of_lt_pred := S.rate_zero_of_lt_pred
    completed := S.completed }

theorem simulateSingleSchedule_completion (I : SchedulingInstance J) (rule : RateRule I 1) :
    (simulateSingleSchedule I rule).completion = (simulate I rule).completion := by
  unfold simulateSingleSchedule
  exact simulateSchedule_completion I rule

end Simulation

end Papers.arxiv_2309_12031
