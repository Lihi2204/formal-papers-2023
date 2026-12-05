module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roel Brouwer, Marjan van den Akker, Han
   Hoogeveen, "A hybrid local search algorithm for the Continuous Energy-Constrained Scheduling
   Problem", arXiv:2311.16177, https://arxiv.org/abs/2311.16177, DOI:
   https://doi.org/10.1007/s10951-024-00824-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Algebra.BigOperators.Fin
public import Papers.arxiv_2311_16177.Problem

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Event-Based Modeling and Piecewise-Constant Rate Reduction for CECSP

Formalization of Section 4 and the event-order notation `E(i)`, `I(e)`
from Section 6.1 of Roel Brouwer, Marjan van den Akker, and Han Hoogeveen, *A hybrid local search
algorithm for the Continuous Energy-Constrained Scheduling Problem* (arXiv:2311.16177).

## Main declarations

* `Papers.arxiv_2311_16177.startEvent`, `Papers.arxiv_2311_16177.compEvent`,
`Papers.arxiv_2311_16177.eventJob`,
  `Papers.arxiv_2311_16177.isStartEvent`, `Papers.arxiv_2311_16177.eventEquivSum`,
  `Papers.arxiv_2311_16177.sum_event_pair`:
  0-based `Fin (2 * n)` indexing linking each job `j : Fin n` to its start event `2j` and
  completion event `2j + 1`.
* `Papers.arxiv_2311_16177.CEventOrder`, `Papers.arxiv_2311_16177.CEventOrder.posOf`,
`Papers.arxiv_2311_16177.CEventOrder.eventAt`,
  `Papers.arxiv_2311_16177.CEventOrder.intervalEvent`,
  `Papers.arxiv_2311_16177.CEventOrder.intervalNextEvent`,
  `Papers.arxiv_2311_16177.CEventOrder.IsActiveInterval`,
  `Papers.arxiv_2311_16177.CEventOrder.IsActiveAtEvent`:
  valid chronological orderings of all `2n` events respecting `E(start_j) < E(comp_j)`.
* `Papers.arxiv_2311_16177.CECSPSchedule.eventTime`,
`Papers.arxiv_2311_16177.CECSPInstance.eventObj`,
  `Papers.arxiv_2311_16177.CEventOrder.Follows`,
  `Papers.arxiv_2311_16177.exists_eventOrder_follows`:
  schedule event-time vectors, monotonicity along an event order, and existence of a following
  event order for every schedule with `S_j ≤ C_j`.
* `Papers.arxiv_2311_16177.CEventOrder.intervalEnergy`,
`Papers.arxiv_2311_16177.CEventOrder.intervalAvgRate`,
  `Papers.arxiv_2311_16177.CEventOrder.IsIntervalConstant`,
  `Papers.arxiv_2311_16177.CEventOrder.intervalEnergyAtEvent`,
  `Papers.arxiv_2311_16177.CEventOrder.scheduleOfIntervalEnergies`,
  `Papers.arxiv_2311_16177.CEventOrder.piecewiseConstantSchedule`:
  shared interval-energy discretization and piecewise-constant schedule construction.
* `Papers.arxiv_2311_16177.CEventOrder.exists_intervalConstant_of_isFeasible`,
  `Papers.arxiv_2311_16177.CEventOrder.exists_intervalConstant_optimal_of_follows_isOptimal`,
  `Papers.arxiv_2311_16177.CECSPInstance.exists_intervalConstant_optimal_of_isOptimal`:
  interval-constant rate reduction preserving feasibility and optimality.

## Source correspondence

* `\label{sec:modeling}` (Section 4, lines 180–222): event-based schedule decomposition,
  Theorem 1 (`exists_intervalConstant_of_isFeasible`), Corollary 2
  (`exists_intervalConstant_optimal_of_follows_isOptimal`,
  `exists_intervalConstant_optimal_of_isOptimal`), and event index mapping (`startEvent`,
  `compEvent`).
* `\label{sec:hybrid-ls}` (Section 6.1, lines 368–384): order lookup maps `I(e)` (`eventAt`)
  and `E(i)` (`posOf`) and active interval sets (`IsActiveInterval`).

## Formalization Notes

None beyond the half-open interval convention C4–C5 handled in `Problem.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2311_16177

open MeasureTheory

/-! ### Event indexing for `2n` start and completion events -/

section EventIndexing

/-- Index `2j` of the start event associated with job `j : Fin n`. -/
def startEvent {n : ℕ} (j : Fin n) : Fin (2 * n) :=
  ⟨2 * j.val, by omega⟩

/-- Index `2j + 1` of the completion event associated with job `j : Fin n`. -/
def compEvent {n : ℕ} (j : Fin n) : Fin (2 * n) :=
  ⟨2 * j.val + 1, by omega⟩

/-- Job index `i / 2` corresponding to event `i : Fin (2 * n)`. -/
def eventJob {n : ℕ} (i : Fin (2 * n)) : Fin n :=
  ⟨i.val / 2, by omega⟩

/-- Boolean predicate distinguishing start events (even index) from completion events (odd). -/
def isStartEvent {n : ℕ} (i : Fin (2 * n)) : Bool :=
  decide (i.val % 2 = 0)

lemma startEvent_def {n : ℕ} (j : Fin n) : startEvent j = ⟨2 * j.val, by omega⟩ := rfl

lemma compEvent_def {n : ℕ} (j : Fin n) : compEvent j = ⟨2 * j.val + 1, by omega⟩ := rfl

lemma eventJob_def {n : ℕ} (i : Fin (2 * n)) : eventJob i = ⟨i.val / 2, by omega⟩ := rfl

lemma isStartEvent_def {n : ℕ} (i : Fin (2 * n)) :
    isStartEvent i = decide (i.val % 2 = 0) := rfl

@[simp, grind =]
lemma val_startEvent {n : ℕ} (j : Fin n) : (startEvent j).val = 2 * j.val := rfl

@[simp, grind =]
lemma val_compEvent {n : ℕ} (j : Fin n) : (compEvent j).val = 2 * j.val + 1 := rfl

@[simp, grind =]
lemma val_eventJob {n : ℕ} (i : Fin (2 * n)) : (eventJob i).val = i.val / 2 := rfl

@[simp, grind =]
lemma isStartEvent_eq_true_iff {n : ℕ} (i : Fin (2 * n)) :
    isStartEvent i = true ↔ i.val % 2 = 0 := by
  simp [isStartEvent_def]

@[simp, grind =]
lemma isStartEvent_startEvent {n : ℕ} (j : Fin n) : isStartEvent (startEvent j) = true := by
  simp [isStartEvent_def]

@[simp, grind =]
lemma isStartEvent_compEvent {n : ℕ} (j : Fin n) : isStartEvent (compEvent j) = false := by
  simp [isStartEvent_def, Nat.add_mod]

@[simp, grind =]
lemma eventJob_startEvent {n : ℕ} (j : Fin n) : eventJob (startEvent j) = j := by
  ext
  simp

@[simp, grind =]
lemma eventJob_compEvent {n : ℕ} (j : Fin n) : eventJob (compEvent j) = j := by
  ext
  simp only [val_eventJob, val_compEvent]
  omega

theorem startEvent_injective {n : ℕ} : Function.Injective (startEvent (n := n)) := by
  intro j₁ j₂ h
  ext
  have hv := congrArg Fin.val h
  simp only [val_startEvent] at hv
  omega

theorem compEvent_injective {n : ℕ} : Function.Injective (compEvent (n := n)) := by
  intro j₁ j₂ h
  ext
  have hv := congrArg Fin.val h
  simp only [val_compEvent] at hv
  omega

@[simp]
theorem startEvent_ne_compEvent {n : ℕ} (j₁ j₂ : Fin n) : startEvent j₁ ≠ compEvent j₂ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [val_startEvent, val_compEvent] at hv
  omega

@[simp]
theorem compEvent_ne_startEvent {n : ℕ} (j₁ j₂ : Fin n) : compEvent j₁ ≠ startEvent j₂ :=
  (startEvent_ne_compEvent j₂ j₁).symm

lemma startEvent_eventJob_of_isStartEvent {n : ℕ} {i : Fin (2 * n)}
    (h : isStartEvent i = true) : startEvent (eventJob i) = i := by
  rw [isStartEvent_eq_true_iff] at h
  ext
  simp only [val_startEvent, val_eventJob]
  omega

lemma compEvent_eventJob_of_not_isStartEvent {n : ℕ} {i : Fin (2 * n)}
    (h : isStartEvent i = false) : compEvent (eventJob i) = i := by
  have hmod : i.val % 2 = 1 := by
    have hne : i.val % 2 ≠ 0 := by
      intro h0
      have ht : isStartEvent i = true := (isStartEvent_eq_true_iff i).mpr h0
      rw [h] at ht
      cases ht
    omega
  ext
  simp only [val_compEvent, val_eventJob]
  omega

/-- Every event index in `Fin (2 * n)` is either a start event or a completion event. -/
theorem event_cases {n : ℕ} (i : Fin (2 * n)) :
    (∃ j : Fin n, i = startEvent j) ∨ (∃ j : Fin n, i = compEvent j) := by
  cases h : isStartEvent i
  · exact Or.inr ⟨eventJob i, (compEvent_eventJob_of_not_isStartEvent h).symm⟩
  · exact Or.inl ⟨eventJob i, (startEvent_eventJob_of_isStartEvent h).symm⟩

/-- Canonical equivalence identifying `Fin (2 * n)` with start-or-completion job events. -/
def eventEquivSum (n : ℕ) : Fin (2 * n) ≃ Fin n ⊕ Fin n where
  toFun i := if isStartEvent i then Sum.inl (eventJob i) else Sum.inr (eventJob i)
  invFun s := match s with | .inl j => startEvent j | .inr j => compEvent j
  left_inv i := by
    dsimp only
    split_ifs with h
    · exact startEvent_eventJob_of_isStartEvent h
    · have hfalse : isStartEvent i = false := Bool.eq_false_iff.mpr h
      exact compEvent_eventJob_of_not_isStartEvent hfalse
  right_inv s := by
    rcases s with j | j <;> simp

@[simp]
lemma eventEquivSum_startEvent {n : ℕ} (j : Fin n) :
    eventEquivSum n (startEvent j) = Sum.inl j := by
  simp [eventEquivSum]

@[simp]
lemma eventEquivSum_compEvent {n : ℕ} (j : Fin n) :
    eventEquivSum n (compEvent j) = Sum.inr j := by
  simp [eventEquivSum]

@[simp]
lemma eventEquivSum_symm_inl {n : ℕ} (j : Fin n) :
    (eventEquivSum n).symm (Sum.inl j) = startEvent j := rfl

@[simp]
lemma eventEquivSum_symm_inr {n : ℕ} (j : Fin n) :
    (eventEquivSum n).symm (Sum.inr j) = compEvent j := rfl

/-- Partitioning a sum over all `2n` events into start/completion pairs per job. -/
theorem sum_event_pair {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (2 * n) → M) :
    (∑ i : Fin (2 * n), f i) = ∑ j : Fin n, (f (startEvent j) + f (compEvent j)) := by
  calc ∑ i : Fin (2 * n), f i
      = ∑ s : Fin n ⊕ Fin n, f ((eventEquivSum n).symm s) :=
        Fintype.sum_equiv (eventEquivSum n) f (fun s ↦ f ((eventEquivSum n).symm s))
          fun i ↦ by simp
    _ = (∑ j : Fin n, f (startEvent j)) + ∑ j : Fin n, f (compEvent j) := by
        rw [Fintype.sum_sum_type]
        rfl
    _ = ∑ j : Fin n, (f (startEvent j) + f (compEvent j)) := by
        rw [Finset.sum_add_distrib]

end EventIndexing

/-! ### Schedule event timing and event-time objectives -/

section ScheduleEventTime

/-- Vector of event times `t_i` associated with a schedule `(S, C, p)`: `t_{2j} = S_j` and
`t_{2j+1} = C_j`. -/
def CECSPSchedule.eventTime {n : ℕ} (sched : CECSPSchedule n) (i : Fin (2 * n)) : ℝ :=
  if isStartEvent i then sched.S (eventJob i) else sched.C (eventJob i)

lemma CECSPSchedule.eventTime_def {n : ℕ} (sched : CECSPSchedule n) (i : Fin (2 * n)) :
    sched.eventTime i = if isStartEvent i then sched.S (eventJob i) else sched.C (eventJob i) :=
  rfl

@[simp, grind =]
lemma CECSPSchedule.eventTime_startEvent {n : ℕ} (sched : CECSPSchedule n) (j : Fin n) :
    sched.eventTime (startEvent j) = sched.S j := by
  simp [CECSPSchedule.eventTime_def]

@[simp, grind =]
lemma CECSPSchedule.eventTime_compEvent {n : ℕ} (sched : CECSPSchedule n) (j : Fin n) :
    sched.eventTime (compEvent j) = sched.C j := by
  simp [CECSPSchedule.eventTime_def]

/-- Total weighted completion-time objective evaluated directly on an event-time vector `t`. -/
def CECSPInstance.eventObj {n : ℕ} (inst : CECSPInstance n) (t : Fin (2 * n) → ℝ) : ℝ :=
  ∑ j : Fin n, (inst.w j * t (compEvent j) + inst.B j)

lemma CECSPInstance.eventObj_def {n : ℕ} (inst : CECSPInstance n) (t : Fin (2 * n) → ℝ) :
    inst.eventObj t = ∑ j : Fin n, (inst.w j * t (compEvent j) + inst.B j) := rfl

@[simp]
theorem CECSPInstance.eventObj_eventTime {n : ℕ} (inst : CECSPInstance n)
    (sched : CECSPSchedule n) : inst.eventObj sched.eventTime = inst.objective sched := by
  simp [CECSPInstance.eventObj_def, CECSPInstance.objective_def]

end ScheduleEventTime

/-! ### Event orderings, position lookups, and active job sets -/

section EventOrders

/-- A valid chronological ordering of the `2n` start and completion events of `n` jobs, ensuring
that every job's start event strictly precedes its completion event. -/
@[ext]
structure CEventOrder (n : ℕ) where
  /-- Bijection `E` mapping each event index `i : Fin (2 * n)` to its chronological position. -/
  toPos : Fin (2 * n) ≃ Fin (2 * n)
  /-- Each job's start event strictly precedes its completion event in the ordering. -/
  start_lt_comp : ∀ j : Fin n, toPos (startEvent j) < toPos (compEvent j)

namespace CEventOrder

section WithOrd

variable {n : ℕ} (ord : CEventOrder n)

/-- Chronological position `E(i)` of event `i` in the ordering `ord`. -/
def posOf (i : Fin (2 * n)) : Fin (2 * n) :=
  ord.toPos i

/-- Event index `I(e)` appearing at chronological position `e` in `ord`. -/
def eventAt (e : Fin (2 * n)) : Fin (2 * n) :=
  ord.toPos.symm e

lemma posOf_def (i : Fin (2 * n)) : ord.posOf i = ord.toPos i := rfl

lemma eventAt_def (e : Fin (2 * n)) : ord.eventAt e = ord.toPos.symm e := rfl

@[simp, grind =]
lemma posOf_eventAt (e : Fin (2 * n)) : ord.posOf (ord.eventAt e) = e :=
  ord.toPos.apply_symm_apply e

@[simp, grind =]
lemma eventAt_posOf (i : Fin (2 * n)) : ord.eventAt (ord.posOf i) = i :=
  ord.toPos.symm_apply_apply i

theorem posOf_injective : Function.Injective ord.posOf :=
  ord.toPos.injective

theorem eventAt_injective : Function.Injective ord.eventAt :=
  ord.toPos.symm.injective

theorem posOf_start_lt_comp (j : Fin n) : ord.posOf (startEvent j) < ord.posOf (compEvent j) :=
  ord.start_lt_comp j

/-- Left boundary event `I(e)` of the `e`-th inter-event interval (`0 ≤ e < 2n - 1`). -/
def intervalEvent (e : Fin (2 * n - 1)) : Fin (2 * n) :=
  ord.eventAt ⟨e.val, by omega⟩

/-- Right boundary event `I(e + 1)` of the `e`-th inter-event interval (`0 ≤ e < 2n - 1`). -/
def intervalNextEvent (e : Fin (2 * n - 1)) : Fin (2 * n) :=
  ord.eventAt ⟨e.val + 1, by omega⟩

lemma intervalEvent_def (e : Fin (2 * n - 1)) :
    ord.intervalEvent e = ord.eventAt ⟨e.val, by omega⟩ := rfl

lemma intervalNextEvent_def (e : Fin (2 * n - 1)) :
    ord.intervalNextEvent e = ord.eventAt ⟨e.val + 1, by omega⟩ := rfl

@[simp, grind =]
lemma posOf_intervalEvent (e : Fin (2 * n - 1)) :
    ord.posOf (ord.intervalEvent e) = ⟨e.val, by omega⟩ :=
  ord.posOf_eventAt ⟨e.val, by omega⟩

@[simp, grind =]
lemma posOf_intervalNextEvent (e : Fin (2 * n - 1)) :
    ord.posOf (ord.intervalNextEvent e) = ⟨e.val + 1, by omega⟩ :=
  ord.posOf_eventAt ⟨e.val + 1, by omega⟩

theorem intervalEvent_injective : Function.Injective ord.intervalEvent := by
  intro e₁ e₂ h
  ext
  have hv := congrArg (fun x ↦ (ord.posOf x).val) h
  simpa using hv

theorem intervalEvent_ne_intervalNextEvent (e : Fin (2 * n - 1)) :
    ord.intervalEvent e ≠ ord.intervalNextEvent e := by
  intro h
  have hv := congrArg (fun x ↦ (ord.posOf x).val) h
  simp only [posOf_intervalEvent, posOf_intervalNextEvent] at hv
  omega

/-- The final event `I(2n - 1)` in the ordering `ord`, when `0 < n`. -/
def lastEvent (hn : 0 < n) : Fin (2 * n) :=
  ord.eventAt ⟨2 * n - 1, by omega⟩

lemma lastEvent_def (hn : 0 < n) : ord.lastEvent hn = ord.eventAt ⟨2 * n - 1, by omega⟩ := rfl

@[simp, grind =]
lemma posOf_lastEvent (hn : 0 < n) : ord.posOf (ord.lastEvent hn) = ⟨2 * n - 1, by omega⟩ :=
  ord.posOf_eventAt ⟨2 * n - 1, by omega⟩

theorem intervalEvent_ne_lastEvent (hn : 0 < n) (e : Fin (2 * n - 1)) :
    ord.intervalEvent e ≠ ord.lastEvent hn := by
  intro h
  have hv := congrArg (fun x ↦ (ord.posOf x).val) h
  simp only [posOf_intervalEvent, posOf_lastEvent] at hv
  omega

/-- Partition of all event indices into interval-starting events and the final event. -/
theorem eq_intervalEvent_or_lastEvent (hn : 0 < n) (i : Fin (2 * n)) :
    (∃ e : Fin (2 * n - 1), i = ord.intervalEvent e) ∨ i = ord.lastEvent hn := by
  by_cases hlt : (ord.posOf i).val < 2 * n - 1
  · refine Or.inl ⟨⟨(ord.posOf i).val, hlt⟩, ?_⟩
    apply ord.posOf_injective
    simp
  · refine Or.inr ?_
    apply ord.posOf_injective
    ext
    simp only [posOf_lastEvent]
    have hlt2 : (ord.posOf i).val < 2 * n := (ord.posOf i).isLt
    omega

/-- Predicate indicating that job `j` is active during the `e`-th inter-event interval:
`E(start_j) ≤ e < E(comp_j)`. -/
def IsActiveInterval (j : Fin n) (e : Fin (2 * n - 1)) : Prop :=
  (ord.posOf (startEvent j)).val ≤ e.val ∧ e.val < (ord.posOf (compEvent j)).val

lemma isActiveInterval_def (j : Fin n) (e : Fin (2 * n - 1)) :
    ord.IsActiveInterval j e =
      ((ord.posOf (startEvent j)).val ≤ e.val ∧ e.val < (ord.posOf (compEvent j)).val) := rfl

@[simp, grind =]
lemma isActiveInterval_iff (j : Fin n) (e : Fin (2 * n - 1)) :
    ord.IsActiveInterval j e ↔
      (ord.posOf (startEvent j)).val ≤ e.val ∧ e.val < (ord.posOf (compEvent j)).val :=
  Iff.rfl

/-- Predicate indicating that job `j` is active in the interval initiated by event `i`:
`E(start_j) ≤ E(i) < E(comp_j)`. -/
def IsActiveAtEvent (j : Fin n) (i : Fin (2 * n)) : Prop :=
  ord.posOf (startEvent j) ≤ ord.posOf i ∧ ord.posOf i < ord.posOf (compEvent j)

lemma isActiveAtEvent_def (j : Fin n) (i : Fin (2 * n)) :
    ord.IsActiveAtEvent j i =
      (ord.posOf (startEvent j) ≤ ord.posOf i ∧ ord.posOf i < ord.posOf (compEvent j)) := rfl

@[simp, grind =]
lemma isActiveAtEvent_iff (j : Fin n) (i : Fin (2 * n)) :
    ord.IsActiveAtEvent j i ↔
      ord.posOf (startEvent j) ≤ ord.posOf i ∧ ord.posOf i < ord.posOf (compEvent j) :=
  Iff.rfl

lemma isActiveAtEvent_intervalEvent_iff (j : Fin n) (e : Fin (2 * n - 1)) :
    ord.IsActiveAtEvent j (ord.intervalEvent e) ↔ ord.IsActiveInterval j e := by
  simp [isActiveAtEvent_iff, isActiveInterval_iff, Fin.le_def, Fin.lt_def]

lemma not_isActiveAtEvent_compEvent (j : Fin n) :
    ¬ ord.IsActiveAtEvent j (compEvent j) := by
  simp [isActiveAtEvent_iff]

lemma not_isActiveAtEvent_lastEvent (hn : 0 < n) (j : Fin n) :
    ¬ ord.IsActiveAtEvent j (ord.lastEvent hn) := by
  simp only [isActiveAtEvent_iff, posOf_lastEvent, Fin.lt_def, not_and, not_lt]
  intro _
  have hlt := (ord.posOf (compEvent j)).isLt
  omega

/-- Decidable instance for `IsActiveInterval`. -/
instance (j : Fin n) (e : Fin (2 * n - 1)) : Decidable (ord.IsActiveInterval j e) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Decidable instance for `IsActiveAtEvent`. -/
instance (j : Fin n) (i : Fin (2 * n)) : Decidable (ord.IsActiveAtEvent j i) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Any sum over all events `i` of a quantity vanishing at the final event reduces to a sum over
the `2n - 1` interval positions `e`. -/
theorem sum_fin_eq_sum_intervals {M : Type*} [AddCommMonoid M]
    (f : Fin (2 * n) → M) (hlast : ∀ hn : 0 < n, f (ord.lastEvent hn) = 0) :
    (∑ i : Fin (2 * n), f i) = ∑ e : Fin (2 * n - 1), f (ord.intervalEvent e) := by
  classical
  by_cases hn : n = 0
  · subst hn
    simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    let hbij : Fin (2 * n) ≃ Option (Fin (2 * n - 1)) :=
      { toFun := fun i ↦
          if hi : (ord.posOf i).val < 2 * n - 1 then some ⟨(ord.posOf i).val, hi⟩ else none
        invFun := fun o ↦ match o with | some e => ord.intervalEvent e | none => ord.lastEvent hpos
        left_inv := fun i ↦ by
          dsimp only
          split_ifs with hi
          · apply ord.posOf_injective; simp
          · apply ord.posOf_injective
            ext
            simp only [posOf_lastEvent]
            have hlt : (ord.posOf i).val < 2 * n := (ord.posOf i).isLt
            omega
        right_inv := fun o ↦ by
          rcases o with _ | e
          · simp
          · simp }
    calc ∑ i : Fin (2 * n), f i
        = ∑ o : Option (Fin (2 * n - 1)), f (hbij.symm o) :=
          Fintype.sum_equiv hbij f (fun o ↦ f (hbij.symm o)) fun i ↦ by simp
      _ = f (ord.lastEvent hpos) + ∑ e : Fin (2 * n - 1), f (ord.intervalEvent e) := by
          rw [Fintype.sum_option]
          rfl
      _ = ∑ e : Fin (2 * n - 1), f (ord.intervalEvent e) := by
          rw [hlast hpos, zero_add]

/-! ### Schedule following an event order and existence of sorted event orders -/

/-- A schedule `sched` follows `ord` if its event times are nondecreasing along `ord`. -/
def Follows (sched : CECSPSchedule n) : Prop :=
  Monotone fun e : Fin (2 * n) ↦ sched.eventTime (ord.eventAt e)

lemma follows_def (sched : CECSPSchedule n) :
    ord.Follows sched = Monotone fun e : Fin (2 * n) ↦ sched.eventTime (ord.eventAt e) := rfl

@[simp, grind =]
lemma follows_iff (sched : CECSPSchedule n) :
    ord.Follows sched ↔ Monotone fun e : Fin (2 * n) ↦ sched.eventTime (ord.eventAt e) :=
  Iff.rfl

/-- `Follows` holds iff consecutive interval start times are nondecreasing. -/
theorem follows_iff_consecutive {sched : CECSPSchedule n} :
    ord.Follows sched ↔
      ∀ e : Fin (2 * n - 1),
        sched.eventTime (ord.intervalEvent e) ≤ sched.eventTime (ord.intervalNextEvent e) := by
  constructor
  · intro hfol e
    exact hfol (Nat.le_succ e.val)
  · intro hconsec e₁ e₂ hle
    let f : ℕ → ℝ := fun k ↦
      if hk : k < 2 * n then sched.eventTime (ord.eventAt ⟨k, hk⟩) else 0
    have hstep : ∀ k, k + 1 < 2 * n → f k ≤ f (k + 1) := fun k hk ↦ by
      have hk1 : k < 2 * n := Nat.lt_of_succ_lt hk
      have hk2 : k < 2 * n - 1 := by omega
      have hc := hconsec ⟨k, hk2⟩
      simpa [f, hk1, hk, intervalEvent_def, intervalNextEvent_def] using hc
    have hmono : ∀ d, ∀ k, k + d < 2 * n → f k ≤ f (k + d) := by
      intro d
      induction d with
      | zero => intro k hk; exact le_rfl
      | succ d ih =>
        intro k hk
        have ihk := ih k (by omega)
        have hst := hstep (k + d) (by simpa [Nat.add_assoc] using hk)
        simpa [Nat.add_assoc] using ihk.trans hst
    have hsub : e₁.val + (e₂.val - e₁.val) = e₂.val := Nat.add_sub_of_le hle
    have hf := hmono (e₂.val - e₁.val) e₁.val (by simp [hsub])
    have hle1 : f e₁.val = sched.eventTime (ord.eventAt e₁) := by
      simp [f, e₁.isLt]
    have hle2 : f (e₁.val + (e₂.val - e₁.val)) = sched.eventTime (ord.eventAt e₂) := by
      simp [f, hsub]
    linarith

/-- Any event time function monotone along `ord` yields a `SortedLE` list of positions. -/
theorem sortedLE_of_monotone_eventAt {t : Fin (2 * n) → ℝ}
    (hmon : Monotone fun e : Fin (2 * n) ↦ t (ord.eventAt e)) :
    (List.ofFn fun e : Fin (2 * n) ↦ t (ord.eventAt e)).SortedLE :=
  hmon.sortedLE_ofFn

/-- Under `monotone` event times along `ord`, every active half-open job window `[t_{S_j}, t_{C_j})`
decomposes into the active inter-event intervals `[t_{I(e)}, t_{I(e+1)})`. -/
theorem Ico_start_comp_eq_biUnion_of_monotone {t : Fin (2 * n) → ℝ}
    (hmon : Monotone fun e : Fin (2 * n) ↦ t (ord.eventAt e)) (j : Fin n) :
    Set.Ico (t (startEvent j)) (t (compEvent j)) =
      ⋃ (e : Fin (2 * n - 1)) (_ : ord.IsActiveInterval j e),
        Set.Ico (t (ord.intervalEvent e)) (t (ord.intervalNextEvent e)) := by
  let pts : List ℝ := List.ofFn fun e : Fin (2 * n) ↦ t (ord.eventAt e)
  have hm : pts.SortedLE := ord.sortedLE_of_monotone_eventAt hmon
  have ha_le_b : (ord.posOf (startEvent j)).val ≤ (ord.posOf (compEvent j)).val :=
    (ord.posOf_start_lt_comp j).le
  have hb_lt : (ord.posOf (compEvent j)).val < pts.length := by
    simp [pts]
  have hU := CECSPInstance.biUnion_Ico_consecutive_eq hm ha_le_b hb_lt
  have hpts_len : pts.length - 1 = 2 * n - 1 := by simp [pts]
  have ha_eq : pts[(ord.posOf (startEvent j)).val]'(lt_of_le_of_lt ha_le_b hb_lt) =
      t (startEvent j) := by
    simp [pts]
  have hb_eq : pts[(ord.posOf (compEvent j)).val]'hb_lt = t (compEvent j) := by
    simp [pts]
  rw [ha_eq, hb_eq] at hU
  rw [← hU]
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨e, ⟨h1, h2⟩, hx⟩
    exact ⟨⟨e.val, by omega⟩, ⟨h1, h2⟩, by simpa [pts, intervalEvent_def, intervalNextEvent_def]
      using hx⟩
  · rintro ⟨e, ⟨h1, h2⟩, hx⟩
    refine ⟨⟨e.val, by simp [pts]⟩, ⟨h1, h2⟩, ?_⟩
    simpa [pts, intervalEvent_def, intervalNextEvent_def] using hx

/-- Consecutive intervals `[t_{I(e)}, t_{I(e+1)})` of any monotone event-time assignment along
`ord` are pairwise disjoint. -/
theorem pairwiseDisjoint_Ico_of_monotone {t : Fin (2 * n) → ℝ}
    (hmon : Monotone fun e : Fin (2 * n) ↦ t (ord.eventAt e)) :
    Pairwise fun e e' : Fin (2 * n - 1) ↦
      Disjoint (Set.Ico (t (ord.intervalEvent e)) (t (ord.intervalNextEvent e)))
        (Set.Ico (t (ord.intervalEvent e')) (t (ord.intervalNextEvent e'))) := by
  intro e e' hne
  wlog hlt : e < e'
  · exact (this ord hmon hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  have hle : t (ord.intervalNextEvent e) ≤ t (ord.intervalEvent e') := by
    apply hmon
    change e.val + 1 ≤ e'.val
    exact hlt
  exact Set.disjoint_left.2 fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]

end WithOrd

theorem Follows.eventTime_le_of_pos_le {n : ℕ} {ord : CEventOrder n} {sched : CECSPSchedule n}
    (hfol : ord.Follows sched) {i₁ i₂ : Fin (2 * n)} (hpos : ord.posOf i₁ ≤ ord.posOf i₂) :
    sched.eventTime i₁ ≤ sched.eventTime i₂ := by
  simpa using hfol hpos

end CEventOrder

/-- Key used to sort all `2n` events deterministically into a valid following event order even
when simultaneous events (`S_j = C_j` or coinciding start/completion times) occur. -/
private noncomputable def sortKey {n : ℕ} (sched : CECSPSchedule n) (i : Fin (2 * n)) :
    ℝ ×ₗ ℕ ×ₗ ℕ :=
  toLex (sched.eventTime i, toLex (if isStartEvent i then 0 else 1, i.val))

private lemma sortKey_start_lt_comp {n : ℕ} {sched : CECSPSchedule n}
    (hSC : ∀ j, sched.S j ≤ sched.C j) (j : Fin n) :
    sortKey sched (startEvent j) < sortKey sched (compEvent j) := by
  rw [sortKey, sortKey, Prod.Lex.toLex_lt_toLex]
  rcases eq_or_lt_of_le (hSC j) with heq | hlt
  · refine Or.inr ⟨by simp [heq], ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inl (by simp)
  · exact Or.inl (by simpa using hlt)

/-- **Existence of a following event order**: every schedule satisfying `S_j ≤ C_j` follows at
least one valid `CEventOrder n`. -/
theorem exists_eventOrder_follows {n : ℕ} (sched : CECSPSchedule n)
    (hSC : ∀ j : Fin n, sched.S j ≤ sched.C j) :
    ∃ ord : CEventOrder n, ord.Follows sched := by
  classical
  let leKey : Fin (2 * n) → Fin (2 * n) → Bool :=
    fun a b ↦ decide (sortKey sched a ≤ sortKey sched b)
  let L : List (Fin (2 * n)) := (List.finRange (2 * n)).mergeSort leKey
  have hperm : L.Perm (List.finRange (2 * n)) := List.mergeSort_perm _ _
  have hlen : L.length = 2 * n := hperm.length_eq.trans (List.length_finRange)
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange (2 * n))
  have hsorted : L.Pairwise (fun a b ↦ sortKey sched a ≤ sortKey sched b) := by
    have hp := List.pairwise_mergeSort (le := leKey)
      (fun a b c hab hbc ↦ by
        simp only [leKey, decide_eq_true_eq] at hab hbc ⊢
        exact hab.trans hbc)
      (fun a b ↦ by
        simp only [leKey, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (sortKey sched a) (sortKey sched b))
      (List.finRange (2 * n))
    exact hp.imp (by simp only [leKey, decide_eq_true_eq]; exact fun h ↦ h)
  let eventAtMap : Fin (2 * n) → Fin (2 * n) := fun e ↦ L[e.val]'(by omega)
  have hinj : Function.Injective eventAtMap := by
    intro e₁ e₂ h
    ext
    exact (List.Nodup.getElem_inj_iff hnodup).mp h
  have hbij : Function.Bijective eventAtMap :=
    (Fintype.bijective_iff_injective_and_card eventAtMap).mpr ⟨hinj, rfl⟩
  let eventEquiv : Fin (2 * n) ≃ Fin (2 * n) := Equiv.ofBijective eventAtMap hbij
  have hmono_key : Monotone fun e : Fin (2 * n) ↦ sortKey sched (eventEquiv e) := by
    intro e₁ e₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hsorted) e₁.val e₂.val (by omega) (by omega) hlt
  let posEquiv : Fin (2 * n) ≃ Fin (2 * n) := eventEquiv.symm
  have hstart : ∀ j : Fin n, posEquiv (startEvent j) < posEquiv (compEvent j) := by
    intro j
    by_contra hnot
    have hle : posEquiv (compEvent j) ≤ posEquiv (startEvent j) := not_lt.mp hnot
    have hk := hmono_key hle
    have hsk : sortKey sched (compEvent j) ≤ sortKey sched (startEvent j) := by
      simpa [posEquiv] using hk
    exact not_lt_of_ge hsk (sortKey_start_lt_comp hSC j)
  refine ⟨⟨posEquiv, hstart⟩, fun e₁ e₂ hle ↦ ?_⟩
  have hk := hmono_key hle
  rw [Prod.Lex.le_iff] at hk
  have htime : sched.eventTime (eventEquiv e₁) ≤ sched.eventTime (eventEquiv e₂) := by
    rcases hk with hlt | ⟨heq, _⟩
    · exact le_of_lt (by simpa [sortKey] using hlt)
    · exact le_of_eq (by simpa [sortKey] using heq)
  simpa [CEventOrder.eventAt_def, posEquiv] using htime

end EventOrders

/-- Any feasible schedule induces at least one following `CEventOrder n`. -/
theorem CECSPInstance.IsFeasibleSchedule.exists_eventOrder_follows {n : ℕ}
    {inst : CECSPInstance n} {sched : CECSPSchedule n} (h : inst.IsFeasibleSchedule sched) :
    ∃ ord : CEventOrder n, ord.Follows sched :=
  Papers.arxiv_2311_16177.exists_eventOrder_follows sched h.start_le_comp

/-! ### Interval energies, constant rates, and shared piecewise-constant reconstruction -/

namespace CEventOrder

section Endpoints

variable {n : ℕ} (ord : CEventOrder n)

/-- Left endpoint time `t_{I(e)}` of the `e`-th inter-event interval under schedule `sched`. -/
def intervalStart (sched : CECSPSchedule n) (e : Fin (2 * n - 1)) : ℝ :=
  sched.eventTime (ord.intervalEvent e)

/-- Right endpoint time `t_{I(e+1)}` of the `e`-th inter-event interval under schedule `sched`. -/
def intervalEnd (sched : CECSPSchedule n) (e : Fin (2 * n - 1)) : ℝ :=
  sched.eventTime (ord.intervalNextEvent e)

lemma intervalStart_def (sched : CECSPSchedule n) (e : Fin (2 * n - 1)) :
    ord.intervalStart sched e = sched.eventTime (ord.intervalEvent e) := rfl

lemma intervalEnd_def (sched : CECSPSchedule n) (e : Fin (2 * n - 1)) :
    ord.intervalEnd sched e = sched.eventTime (ord.intervalNextEvent e) := rfl

end Endpoints

theorem Follows.intervalStart_le_intervalEnd {n : ℕ} {ord : CEventOrder n}
    {sched : CECSPSchedule n} (hfol : ord.Follows sched) (e : Fin (2 * n - 1)) :
    ord.intervalStart sched e ≤ ord.intervalEnd sched e :=
  (ord.follows_iff_consecutive.mp hfol) e

section IntervalQuantities

variable {n : ℕ} (ord : CEventOrder n)

/-- Integrated resource consumed by job `j` on the `e`-th inter-event interval
`[t_{I(e)}, t_{I(e+1)})`. -/
noncomputable def intervalEnergy (sched : CECSPSchedule n) (j : Fin n)
    (e : Fin (2 * n - 1)) : ℝ :=
  ∫ t in Set.Ico (ord.intervalStart sched e) (ord.intervalEnd sched e), sched.p j t

lemma intervalEnergy_def (sched : CECSPSchedule n) (j : Fin n) (e : Fin (2 * n - 1)) :
    ord.intervalEnergy sched j e =
      ∫ t in Set.Ico (ord.intervalStart sched e) (ord.intervalEnd sched e), sched.p j t := rfl

/-- Average consumption rate `\bar{p}_j` of job `j` across the `e`-th inter-event interval. -/
noncomputable def intervalAvgRate (sched : CECSPSchedule n) (j : Fin n)
    (e : Fin (2 * n - 1)) : ℝ :=
  ord.intervalEnergy sched j e / (ord.intervalEnd sched e - ord.intervalStart sched e)

lemma intervalAvgRate_def (sched : CECSPSchedule n) (j : Fin n) (e : Fin (2 * n - 1)) :
    ord.intervalAvgRate sched j e =
      ord.intervalEnergy sched j e / (ord.intervalEnd sched e - ord.intervalStart sched e) := rfl

/-- A schedule is interval-constant with respect to `ord` if each job's consumption profile
is constant on every inter-event interval `[t_{I(e)}, t_{I(e+1)})`. -/
def IsIntervalConstant (sched : CECSPSchedule n) : Prop :=
  ∀ (j : Fin n) (e : Fin (2 * n - 1)),
    ∃ c : ℝ, ∀ t ∈ Set.Ico (ord.intervalStart sched e) (ord.intervalEnd sched e), sched.p j t = c

lemma isIntervalConstant_def (sched : CECSPSchedule n) :
    ord.IsIntervalConstant sched =
      (∀ (j : Fin n) (e : Fin (2 * n - 1)),
        ∃ c : ℝ, ∀ t ∈ Set.Ico (ord.intervalStart sched e) (ord.intervalEnd sched e),
          sched.p j t = c) := rfl

@[simp, grind =]
lemma isIntervalConstant_iff (sched : CECSPSchedule n) :
    ord.IsIntervalConstant sched ↔
      ∀ (j : Fin n) (e : Fin (2 * n - 1)),
        ∃ c : ℝ, ∀ t ∈ Set.Ico (ord.intervalStart sched e) (ord.intervalEnd sched e),
          sched.p j t = c := Iff.rfl

/-- Event-indexed interval energy `p_{j, i}` extracted from schedule `sched` along `ord`:
equals `intervalEnergy ord sched j e` when `i = intervalEvent e` and `j` is active on `e`, and `0`
otherwise (including at the completion event of `j` and the final event). -/
noncomputable def intervalEnergyAtEvent (sched : CECSPSchedule n) (j : Fin n)
    (i : Fin (2 * n)) : ℝ :=
  if hi : (ord.posOf i).val < 2 * n - 1 then
    if ord.IsActiveAtEvent j i then
      ord.intervalEnergy sched j ⟨(ord.posOf i).val, hi⟩
    else 0
  else 0

lemma intervalEnergyAtEvent_def (sched : CECSPSchedule n) (j : Fin n) (i : Fin (2 * n)) :
    ord.intervalEnergyAtEvent sched j i =
      if hi : (ord.posOf i).val < 2 * n - 1 then
        if ord.IsActiveAtEvent j i then
          ord.intervalEnergy sched j ⟨(ord.posOf i).val, hi⟩
        else 0
      else 0 := rfl

@[simp]
lemma intervalEnergyAtEvent_intervalEvent (sched : CECSPSchedule n) (j : Fin n)
    (e : Fin (2 * n - 1)) :
    ord.intervalEnergyAtEvent sched j (ord.intervalEvent e) =
      if ord.IsActiveInterval j e then ord.intervalEnergy sched j e else 0 := by
  simp [intervalEnergyAtEvent_def, Fin.le_def, Fin.lt_def]

@[simp]
lemma intervalEnergyAtEvent_lastEvent (sched : CECSPSchedule n) (j : Fin n) (hn : 0 < n) :
    ord.intervalEnergyAtEvent sched j (ord.lastEvent hn) = 0 := by
  simp [intervalEnergyAtEvent_def]

lemma intervalEnergyAtEvent_eq_zero_of_not_active (sched : CECSPSchedule n) {j : Fin n}
    {i : Fin (2 * n)} (hnot : ¬ ord.IsActiveAtEvent j i) :
    ord.intervalEnergyAtEvent sched j i = 0 := by
  rw [intervalEnergyAtEvent_def]
  split_ifs <;> rfl

@[simp]
lemma intervalEnergyAtEvent_compEvent (sched : CECSPSchedule n) (j : Fin n) :
    ord.intervalEnergyAtEvent sched j (compEvent j) = 0 :=
  ord.intervalEnergyAtEvent_eq_zero_of_not_active sched (ord.not_isActiveAtEvent_compEvent j)

theorem intervalEnergyAtEvent_bounds_of_isFeasible {inst : CECSPInstance n}
    {sched : CECSPSchedule n} (hfeas : inst.IsFeasibleSchedule sched) (hfol : ord.Follows sched)
    {j : Fin n} {i : Fin (2 * n)} (hact : ord.IsActiveAtEvent j i)
    (hi : (ord.posOf i).val < 2 * n - 1) :
    let e : Fin (2 * n - 1) := ⟨(ord.posOf i).val, hi⟩
    let dt := ord.intervalEnd sched e - ord.intervalStart sched e
    inst.pMin j * dt ≤ ord.intervalEnergyAtEvent sched j i ∧
      ord.intervalEnergyAtEvent sched j i ≤ inst.pMax j * dt := by
  let e : Fin (2 * n - 1) := ⟨(ord.posOf i).val, hi⟩
  have hie : i = ord.intervalEvent e := by
    apply ord.posOf_injective
    simp [e]
  have hact_e : ord.IsActiveInterval j e := by
    rwa [← ord.isActiveAtEvent_intervalEvent_iff, ← hie]
  have heq : ord.intervalEnergyAtEvent sched j i = ord.intervalEnergy sched j e := by
    have ⟨ha1, ha2⟩ := hact_e
    simp [hie, ha1, ha2]
  have hle : ord.intervalStart sched e ≤ ord.intervalEnd sched e :=
    hfol.intervalStart_le_intervalEnd e
  have hS : sched.S j ≤ ord.intervalStart sched e := by
    rw [intervalStart_def, ← hie]
    simpa using hfol.eventTime_le_of_pos_le hact.1
  have hC : ord.intervalEnd sched e ≤ sched.C j := by
    have hpos_le : ord.posOf (ord.intervalNextEvent e) ≤ ord.posOf (compEvent j) := by
      change (ord.posOf (ord.intervalNextEvent e)).val ≤ (ord.posOf (compEvent j)).val
      simp only [posOf_intervalNextEvent]
      exact hact_e.2
    simpa [intervalEnd_def] using hfol.eventTime_le_of_pos_le hpos_le
  simpa [heq, intervalEnergy_def] using hfeas.integral_Ico_bounds hle hS hC

theorem intervalEnergyAtEvent_nonneg {inst : CECSPInstance n} {sched : CECSPSchedule n}
    (hw : inst.IsWellFormed) (hfeas : inst.IsFeasibleSchedule sched) (hfol : ord.Follows sched)
    (j : Fin n) (i : Fin (2 * n)) : 0 ≤ ord.intervalEnergyAtEvent sched j i := by
  by_cases hi : (ord.posOf i).val < 2 * n - 1
  · by_cases hact : ord.IsActiveAtEvent j i
    · have hbd := (ord.intervalEnergyAtEvent_bounds_of_isFeasible hfeas hfol hact hi).1
      have hle : ord.intervalStart sched ⟨(ord.posOf i).val, hi⟩ ≤
          ord.intervalEnd sched ⟨(ord.posOf i).val, hi⟩ :=
        hfol.intervalStart_le_intervalEnd ⟨(ord.posOf i).val, hi⟩
      exact (mul_nonneg (hw.pMin_nonneg j) (sub_nonneg.mpr hle)).trans hbd
    · rw [ord.intervalEnergyAtEvent_eq_zero_of_not_active sched hact]
  · simp [intervalEnergyAtEvent_def, hi]

theorem intervalEnergyAtEvent_le_pMax_mul_of_lt {inst : CECSPInstance n}
    {sched : CECSPSchedule n} (hw : inst.IsWellFormed) (hfeas : inst.IsFeasibleSchedule sched)
    (hfol : ord.Follows sched) (j : Fin n) {i i' : Fin (2 * n)}
    (hlt : ord.posOf i < ord.posOf i') :
    ord.intervalEnergyAtEvent sched j i ≤
      inst.pMax j * (sched.eventTime i' - sched.eventTime i) := by
  have hi : (ord.posOf i).val < 2 * n - 1 := by
    have hlt' : (ord.posOf i').val < 2 * n := (ord.posOf i').isLt
    change (ord.posOf i).val < (ord.posOf i').val at hlt
    omega
  let e : Fin (2 * n - 1) := ⟨(ord.posOf i).val, hi⟩
  have hie : i = ord.intervalEvent e := by
    apply ord.posOf_injective; simp [e]
  have hnext_le : ord.posOf (ord.intervalNextEvent e) ≤ ord.posOf i' := by
    change (ord.posOf (ord.intervalNextEvent e)).val ≤ (ord.posOf i').val
    simp only [posOf_intervalNextEvent]
    exact hlt
  have hdt : ord.intervalEnd sched e - ord.intervalStart sched e ≤
      sched.eventTime i' - sched.eventTime i := by
    have h1 : ord.intervalStart sched e = sched.eventTime i := by
      simp [intervalStart_def, hie]
    have h2 : ord.intervalEnd sched e ≤ sched.eventTime i' := by
      simpa [intervalEnd_def] using hfol.eventTime_le_of_pos_le hnext_le
    linarith
  by_cases hact : ord.IsActiveAtEvent j i
  · have hbd := (ord.intervalEnergyAtEvent_bounds_of_isFeasible hfeas hfol hact hi).2
    have hmul : inst.pMax j * (ord.intervalEnd sched e - ord.intervalStart sched e) ≤
        inst.pMax j * (sched.eventTime i' - sched.eventTime i) :=
      mul_le_mul_of_nonneg_left hdt (hw.pMax_nonneg j)
    exact hbd.trans hmul
  · rw [ord.intervalEnergyAtEvent_eq_zero_of_not_active sched hact]
    exact mul_nonneg (hw.pMax_nonneg j)
      (sub_nonneg.mpr (hfol.eventTime_le_of_pos_le hlt.le))

theorem sum_intervalEnergyAtEvent_le_P_of_lt {inst : CECSPInstance n} {sched : CECSPSchedule n}
    (hfeas : inst.IsFeasibleSchedule sched) (hfol : ord.Follows sched)
    {i i' : Fin (2 * n)} (hlt : ord.posOf i < ord.posOf i') :
    (∑ j : Fin n, ord.intervalEnergyAtEvent sched j i) ≤
      inst.P * (sched.eventTime i' - sched.eventTime i) := by
  have hi : (ord.posOf i).val < 2 * n - 1 := by
    have hlt' : (ord.posOf i').val < 2 * n := (ord.posOf i').isLt
    change (ord.posOf i).val < (ord.posOf i').val at hlt
    omega
  let e : Fin (2 * n - 1) := ⟨(ord.posOf i).val, hi⟩
  have hie : i = ord.intervalEvent e := by
    apply ord.posOf_injective; simp [e]
  have hle : ord.intervalStart sched e ≤ ord.intervalEnd sched e :=
    hfol.intervalStart_le_intervalEnd e
  have hsum_int := hfeas.sum_integral_Ico_le hle
  have hterm_le : ∀ j : Fin n, ord.intervalEnergyAtEvent sched j i ≤
      ∫ t in Set.Ico (ord.intervalStart sched e) (ord.intervalEnd sched e), sched.p j t := by
    intro j
    rw [hie, intervalEnergyAtEvent_intervalEvent]
    split_ifs with hact
    · rfl
    · refine setIntegral_nonneg measurableSet_Ico fun t ht ↦ ?_
      by_cases hmem : sched.S j ≤ t ∧ t < sched.C j
      · have hact_def : (ord.posOf (startEvent j)).val ≤ e.val ∧
            e.val < (ord.posOf (compEvent j)).val := by
          by_contra hnot
          have hor : e.val < (ord.posOf (startEvent j)).val ∨
              (ord.posOf (compEvent j)).val ≤ e.val := by
            omega
          rcases hor with hleft | hright
          · have hlt_start : ord.posOf (ord.intervalNextEvent e) ≤ ord.posOf (startEvent j) := by
              change (ord.posOf (ord.intervalNextEvent e)).val ≤ (ord.posOf (startEvent j)).val
              simp only [posOf_intervalNextEvent]
              exact hleft
            have hle_t : ord.intervalEnd sched e ≤ sched.S j := by
              simpa [intervalEnd_def] using hfol.eventTime_le_of_pos_le hlt_start
            have hlt_S : t < sched.S j := lt_of_lt_of_le ht.2 hle_t
            exact not_lt_of_ge hmem.1 hlt_S
          · have hge_pos : ord.posOf (compEvent j) ≤ ord.posOf (ord.intervalEvent e) := by
              change (ord.posOf (compEvent j)).val ≤ (ord.posOf (ord.intervalEvent e)).val
              simp only [posOf_intervalEvent]
              exact hright
            have hge_t : sched.C j ≤ ord.intervalStart sched e := by
              simpa [intervalStart_def] using hfol.eventTime_le_of_pos_le hge_pos
            have hlt_C : sched.C j ≤ t := hge_t.trans ht.1
            exact not_lt_of_ge hlt_C hmem.2
        exact absurd hact_def hact
      · have hor : t < sched.S j ∨ sched.C j ≤ t := by
          rcases lt_or_ge t (sched.S j) with hlt_s | hge_s
          · exact Or.inl hlt_s
          · exact Or.inr (not_lt.mp fun hlt_c ↦ hmem ⟨hge_s, hlt_c⟩)
        rw [hfeas.inactive_zero hor]
  calc ∑ j : Fin n, ord.intervalEnergyAtEvent sched j i
      ≤ ∑ j : Fin n, ∫ t in Set.Ico (ord.intervalStart sched e) (ord.intervalEnd sched e),
          sched.p j t := Finset.sum_le_sum fun j _ ↦ hterm_le j
    _ ≤ inst.P * (ord.intervalEnd sched e - ord.intervalStart sched e) := hsum_int
    _ ≤ inst.P * (sched.eventTime i' - sched.eventTime i) := by
        refine mul_le_mul_of_nonneg_left ?_ hfeas.P_nonneg
        have h1 : ord.intervalStart sched e = sched.eventTime i := by
          simp [intervalStart_def, hie]
        have hnext_le : ord.posOf (ord.intervalNextEvent e) ≤ ord.posOf i' := by
          change (ord.posOf (ord.intervalNextEvent e)).val ≤ (ord.posOf i').val
          simp only [posOf_intervalNextEvent]
          exact hlt
        have h2 : ord.intervalEnd sched e ≤ sched.eventTime i' := by
          simpa [intervalEnd_def] using hfol.eventTime_le_of_pos_le hnext_le
        linarith

/-- Sum of `intervalEnergyAtEvent ord sched j i` over active events equals total work `E_j`. -/
theorem sum_intervalEnergyAtEvent_eq {inst : CECSPInstance n} {sched : CECSPSchedule n}
    (hfeas : inst.IsFeasibleSchedule sched) (hfol : ord.Follows sched) (j : Fin n) :
    (∑ i : Fin (2 * n), ord.intervalEnergyAtEvent sched j i) = inst.E j := by
  classical
  have hsum : (∑ i : Fin (2 * n), ord.intervalEnergyAtEvent sched j i) =
      ∑ e : Fin (2 * n - 1),
        if ord.IsActiveInterval j e then ord.intervalEnergy sched j e else 0 := by
    rw [ord.sum_fin_eq_sum_intervals (fun i ↦ ord.intervalEnergyAtEvent sched j i)
      fun hn ↦ ord.intervalEnergyAtEvent_lastEvent sched j hn]
    refine Finset.sum_congr rfl fun e _ ↦ by
      rw [intervalEnergyAtEvent_intervalEvent]
  rw [hsum, ← Finset.sum_filter]
  have hU : Set.Ico (sched.S j) (sched.C j) =
      ⋃ e ∈ (Finset.univ.filter fun e : Fin (2 * n - 1) ↦ ord.IsActiveInterval j e),
        Set.Ico (ord.intervalStart sched e) (ord.intervalEnd sched e) := by
    simpa [intervalStart_def, intervalEnd_def, Finset.mem_filter, Finset.mem_univ, true_and]
      using ord.Ico_start_comp_eq_biUnion_of_monotone hfol j
  have hdisj : Set.Pairwise
      (↑(Finset.univ.filter fun e : Fin (2 * n - 1) ↦ ord.IsActiveInterval j e))
      (fun e₁ e₂ ↦
        Disjoint (Set.Ico (ord.intervalStart sched e₁) (ord.intervalEnd sched e₁))
          (Set.Ico (ord.intervalStart sched e₂) (ord.intervalEnd sched e₂))) := by
    intro e₁ _ e₂ _ hne
    exact ord.pairwiseDisjoint_Ico_of_monotone hfol hne
  have hint_on : ∀ e ∈ Finset.univ.filter (fun e : Fin (2 * n - 1) ↦ ord.IsActiveInterval j e),
      IntegrableOn (sched.p j)
        (Set.Ico (ord.intervalStart sched e) (ord.intervalEnd sched e)) := fun e _ ↦
    hfeas.integrableOn_Ico j _ _
  have hbi := integral_biUnion_finset
    (Finset.univ.filter fun e : Fin (2 * n - 1) ↦ ord.IsActiveInterval j e)
    (fun _ _ ↦ measurableSet_Ico) hdisj hint_on
  rw [← hU, hfeas.integral_Ico_eq j] at hbi
  exact hbi.symm

/-! ### Shared piecewise-constant schedule builder -/

/-- Instantaneous rate profile of job `j` constructed from interval energy matrix `p` and event
times `t` along event order `ord`. -/
noncomputable def rateOfIntervalEnergies (t : Fin (2 * n) → ℝ) (p : Fin n → Fin (2 * n) → ℝ)
    (j : Fin n) (τ : ℝ) : ℝ :=
  ∑ e : Fin (2 * n - 1),
    Set.indicator (Set.Ico (t (ord.intervalEvent e)) (t (ord.intervalNextEvent e)))
      (fun _ ↦ if ord.IsActiveInterval j e then
        p j (ord.intervalEvent e) / (t (ord.intervalNextEvent e) - t (ord.intervalEvent e))
      else 0) τ

lemma rateOfIntervalEnergies_def (t : Fin (2 * n) → ℝ) (p : Fin n → Fin (2 * n) → ℝ)
    (j : Fin n) (τ : ℝ) :
    ord.rateOfIntervalEnergies t p j τ =
      ∑ e : Fin (2 * n - 1),
        Set.indicator (Set.Ico (t (ord.intervalEvent e)) (t (ord.intervalNextEvent e)))
          (fun _ ↦ if ord.IsActiveInterval j e then
            p j (ord.intervalEvent e) / (t (ord.intervalNextEvent e) - t (ord.intervalEvent e))
          else 0) τ := rfl

/-- Schedule constructed from event times `t` and interval energies `p` along `ord`. -/
noncomputable def scheduleOfIntervalEnergies (t : Fin (2 * n) → ℝ) (p : Fin n → Fin (2 * n) → ℝ) :
    CECSPSchedule n where
  S j := t (startEvent j)
  C j := t (compEvent j)
  p := ord.rateOfIntervalEnergies t p

@[simp]
lemma scheduleOfIntervalEnergies_S (t : Fin (2 * n) → ℝ) (p : Fin n → Fin (2 * n) → ℝ)
    (j : Fin n) : (ord.scheduleOfIntervalEnergies t p).S j = t (startEvent j) := rfl

@[simp]
lemma scheduleOfIntervalEnergies_C (t : Fin (2 * n) → ℝ) (p : Fin n → Fin (2 * n) → ℝ)
    (j : Fin n) : (ord.scheduleOfIntervalEnergies t p).C j = t (compEvent j) := rfl

@[simp]
lemma scheduleOfIntervalEnergies_p (t : Fin (2 * n) → ℝ) (p : Fin n → Fin (2 * n) → ℝ)
    (j : Fin n) (τ : ℝ) :
    (ord.scheduleOfIntervalEnergies t p).p j τ = ord.rateOfIntervalEnergies t p j τ := rfl

lemma scheduleOfIntervalEnergies_eventTime (t : Fin (2 * n) → ℝ) (p : Fin n → Fin (2 * n) → ℝ) :
    (ord.scheduleOfIntervalEnergies t p).eventTime = t := by
  ext i
  rcases event_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp

theorem follows_scheduleOfIntervalEnergies {t : Fin (2 * n) → ℝ}
    (hmon : Monotone fun e : Fin (2 * n) ↦ t (ord.eventAt e)) (p : Fin n → Fin (2 * n) → ℝ) :
    ord.Follows (ord.scheduleOfIntervalEnergies t p) := by
  simpa [follows_iff, scheduleOfIntervalEnergies_eventTime] using hmon

theorem rateOfIntervalEnergies_eq_on_interval {t : Fin (2 * n) → ℝ}
    (hmon : Monotone fun e : Fin (2 * n) ↦ t (ord.eventAt e))
    (p : Fin n → Fin (2 * n) → ℝ) (j : Fin n) {e : Fin (2 * n - 1)} {τ : ℝ}
    (hτ : τ ∈ Set.Ico (t (ord.intervalEvent e)) (t (ord.intervalNextEvent e))) :
    ord.rateOfIntervalEnergies t p j τ =
      if ord.IsActiveInterval j e then
        p j (ord.intervalEvent e) / (t (ord.intervalNextEvent e) - t (ord.intervalEvent e))
      else 0 := by
  have hdisj := ord.pairwiseDisjoint_Ico_of_monotone hmon
  rw [rateOfIntervalEnergies_def, Finset.sum_eq_single e]
  · simp [Set.indicator_of_mem hτ]
  · intro e' _ hne
    have hnmem : τ ∉ Set.Ico (t (ord.intervalEvent e')) (t (ord.intervalNextEvent e')) :=
      Set.disjoint_left.mp (hdisj hne.symm) hτ
    simp [Set.indicator_of_notMem hnmem]
  · intro hnot
    exact absurd (Finset.mem_univ e) hnot

theorem isIntervalConstant_scheduleOfIntervalEnergies {t : Fin (2 * n) → ℝ}
    (hmon : Monotone fun e : Fin (2 * n) ↦ t (ord.eventAt e))
    (p : Fin n → Fin (2 * n) → ℝ) :
    ord.IsIntervalConstant (ord.scheduleOfIntervalEnergies t p) := by
  intro j e
  refine ⟨if ord.IsActiveInterval j e then
      p j (ord.intervalEvent e) / (t (ord.intervalNextEvent e) - t (ord.intervalEvent e))
    else 0, fun τ hτ ↦ ?_⟩
  have hτ' : τ ∈ Set.Ico (t (ord.intervalEvent e)) (t (ord.intervalNextEvent e)) := by
    simpa [intervalStart_def, intervalEnd_def, scheduleOfIntervalEnergies_eventTime] using hτ
  simpa using ord.rateOfIntervalEnergies_eq_on_interval hmon p j hτ'

theorem rateOfIntervalEnergies_eq_zero_of_not_mem_Ico {t : Fin (2 * n) → ℝ}
    (hmon : Monotone fun e : Fin (2 * n) ↦ t (ord.eventAt e))
    (p : Fin n → Fin (2 * n) → ℝ) {j : Fin n} {τ : ℝ}
    (hτ : τ < t (startEvent j) ∨ t (compEvent j) ≤ τ) :
    ord.rateOfIntervalEnergies t p j τ = 0 := by
  rw [rateOfIntervalEnergies_def]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  by_cases hmem : τ ∈ Set.Ico (t (ord.intervalEvent e)) (t (ord.intervalNextEvent e))
  · rw [Set.indicator_of_mem hmem]
    split_ifs with hact
    · have hS : t (startEvent j) ≤ t (ord.intervalEvent e) := by
        simpa [CEventOrder.intervalEvent_def] using
          hmon (show ord.posOf (startEvent j) ≤ ⟨e.val, by omega⟩ from hact.1)
      have hC : t (ord.intervalNextEvent e) ≤ t (compEvent j) := by
        simpa [CEventOrder.intervalNextEvent_def] using
          hmon (show ⟨e.val + 1, by omega⟩ ≤ ord.posOf (compEvent j) from hact.2)
      rcases hτ with hlt | hge <;> linarith [hmem.1, hmem.2]
    · rfl
  · rw [Set.indicator_of_notMem hmem]

theorem integrable_rateOfIntervalEnergies (t : Fin (2 * n) → ℝ)
    (p : Fin n → Fin (2 * n) → ℝ) (j : Fin n) :
    Integrable (ord.rateOfIntervalEnergies t p j) := by
  rw [show ord.rateOfIntervalEnergies t p j = fun τ ↦
      ∑ e : Fin (2 * n - 1),
        Set.indicator (Set.Ico (t (ord.intervalEvent e)) (t (ord.intervalNextEvent e)))
          (fun _ ↦ if ord.IsActiveInterval j e then
            p j (ord.intervalEvent e) / (t (ord.intervalNextEvent e) - t (ord.intervalEvent e))
          else 0) τ from rfl]
  refine integrable_finsetSum Finset.univ fun e _ ↦ ?_
  exact (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico

theorem integral_rateOfIntervalEnergies {t : Fin (2 * n) → ℝ}
    (hmon : Monotone fun e : Fin (2 * n) ↦ t (ord.eventAt e))
    (p : Fin n → Fin (2 * n) → ℝ) (j : Fin n)
    (hzero : ∀ e : Fin (2 * n - 1), ord.IsActiveInterval j e →
      t (ord.intervalNextEvent e) = t (ord.intervalEvent e) → p j (ord.intervalEvent e) = 0) :
    ∫ τ, ord.rateOfIntervalEnergies t p j τ =
      ∑ e : Fin (2 * n - 1), if ord.IsActiveInterval j e then p j (ord.intervalEvent e) else 0 := by
  have hint : ∀ e ∈ (Finset.univ : Finset (Fin (2 * n - 1))),
      Integrable (Set.indicator (Set.Ico (t (ord.intervalEvent e)) (t (ord.intervalNextEvent e)))
        (fun _ ↦ if ord.IsActiveInterval j e then
          p j (ord.intervalEvent e) / (t (ord.intervalNextEvent e) - t (ord.intervalEvent e))
        else 0)) := fun e _ ↦
    (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico
  rw [show ord.rateOfIntervalEnergies t p j = fun τ ↦
      ∑ e : Fin (2 * n - 1),
        Set.indicator (Set.Ico (t (ord.intervalEvent e)) (t (ord.intervalNextEvent e)))
          (fun _ ↦ if ord.IsActiveInterval j e then
            p j (ord.intervalEvent e) / (t (ord.intervalNextEvent e) - t (ord.intervalEvent e))
          else 0) τ from rfl,
    integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul]
  have hle : t (ord.intervalEvent e) ≤ t (ord.intervalNextEvent e) :=
    hmon (Nat.le_succ e.val)
  rw [Real.volume_real_Ico_of_le hle]
  split_ifs with hact
  · rcases eq_or_lt_of_le hle with heq | hlt
    · rw [hzero e hact heq.symm, heq, sub_self, zero_mul]
    · have hpos : t (ord.intervalNextEvent e) - t (ord.intervalEvent e) ≠ 0 :=
        sub_ne_zero.mpr hlt.ne'
      field_simp [hpos]
  · simp

/-- Shared feasibility criterion for `scheduleOfIntervalEnergies`: reduces CECSP schedule
feasibility to finite algebraic bounds on the event times `t` and interval energies `p`. -/
theorem isFeasibleSchedule_scheduleOfIntervalEnergies {inst : CECSPInstance n}
    (hP : 0 ≤ inst.P) {t : Fin (2 * n) → ℝ} {p : Fin n → Fin (2 * n) → ℝ}
    (hmon : Monotone fun e : Fin (2 * n) ↦ t (ord.eventAt e))
    (hr : ∀ j, inst.r j ≤ t (startEvent j))
    (hd : ∀ j, t (compEvent j) ≤ inst.d j)
    (hE : ∀ j, (∑ e : Fin (2 * n - 1),
      if ord.IsActiveInterval j e then p j (ord.intervalEvent e) else 0) = inst.E j)
    (hbounds : ∀ (j : Fin n) (e : Fin (2 * n - 1)), ord.IsActiveInterval j e →
      let dt := t (ord.intervalNextEvent e) - t (ord.intervalEvent e)
      inst.pMin j * dt ≤ p j (ord.intervalEvent e) ∧
        p j (ord.intervalEvent e) ≤ inst.pMax j * dt)
    (hcap : ∀ e : Fin (2 * n - 1),
      (∑ j : Fin n, if ord.IsActiveInterval j e then p j (ord.intervalEvent e) else 0) ≤
        inst.P * (t (ord.intervalNextEvent e) - t (ord.intervalEvent e))) :
    inst.IsFeasibleSchedule (ord.scheduleOfIntervalEnergies t p) := by
  have hzero : ∀ (j : Fin n) (e : Fin (2 * n - 1)), ord.IsActiveInterval j e →
      t (ord.intervalNextEvent e) = t (ord.intervalEvent e) → p j (ord.intervalEvent e) = 0 := by
    intro j e hact heq
    have hbd := hbounds j e hact
    dsimp only at hbd
    simp only [heq, sub_self, mul_zero] at hbd
    exact le_antisymm hbd.2 hbd.1
  rw [CECSPInstance.isFeasibleSchedule_iff]
  refine ⟨fun j ↦ ord.integrable_rateOfIntervalEnergies t p j,
    fun j ↦ by
      simp only [scheduleOfIntervalEnergies_S, scheduleOfIntervalEnergies_C]
      simpa using hmon (ord.posOf_start_lt_comp j).le,
    fun j ↦ (ord.integral_rateOfIntervalEnergies hmon p j (hzero j)).trans (hE j),
    hr, hd,
    fun j τ hτ ↦ ord.rateOfIntervalEnergies_eq_zero_of_not_mem_Ico hmon p hτ,
    fun j τ hτ ↦ ?_, fun τ ↦ ?_⟩
  · have hmem : τ ∈ Set.Ico (t (startEvent j)) (t (compEvent j)) := hτ
    rw [ord.Ico_start_comp_eq_biUnion_of_monotone hmon j, Set.mem_iUnion] at hmem
    rcases hmem with ⟨e, he⟩
    rw [Set.mem_iUnion] at he
    rcases he with ⟨hact, hτe⟩
    have hlt : t (ord.intervalEvent e) < t (ord.intervalNextEvent e) :=
      lt_of_le_of_lt hτe.1 hτe.2
    have hdt : 0 < t (ord.intervalNextEvent e) - t (ord.intervalEvent e) := sub_pos.mpr hlt
    have hbd := hbounds j e hact
    have hrate : (ord.scheduleOfIntervalEnergies t p).p j τ =
        p j (ord.intervalEvent e) / (t (ord.intervalNextEvent e) - t (ord.intervalEvent e)) := by
      rw [scheduleOfIntervalEnergies_p, ord.rateOfIntervalEnergies_eq_on_interval hmon p j hτe]
      have ⟨ha1, ha2⟩ := hact
      simp [ha1, ha2]
    rw [hrate]
    exact ⟨(le_div_iff₀ hdt).mpr hbd.1, (div_le_iff₀ hdt).mpr hbd.2⟩
  · by_cases hex : ∃ e : Fin (2 * n - 1),
        τ ∈ Set.Ico (t (ord.intervalEvent e)) (t (ord.intervalNextEvent e))
    · rcases hex with ⟨e, hτe⟩
      have hlt : t (ord.intervalEvent e) < t (ord.intervalNextEvent e) :=
        lt_of_le_of_lt hτe.1 hτe.2
      have hdt : 0 < t (ord.intervalNextEvent e) - t (ord.intervalEvent e) := sub_pos.mpr hlt
      have hterm : ∀ j : Fin n, (ord.scheduleOfIntervalEnergies t p).p j τ =
          (if ord.IsActiveInterval j e then p j (ord.intervalEvent e) else 0) /
            (t (ord.intervalNextEvent e) - t (ord.intervalEvent e)) := by
        intro j
        rw [scheduleOfIntervalEnergies_p, ord.rateOfIntervalEnergies_eq_on_interval hmon p j hτe]
        split_ifs <;> simp
      simp_rw [hterm, ← Finset.sum_div]
      exact (div_le_iff₀ hdt).mpr (hcap e)
    · have hzero_sum : ∀ j : Fin n, ord.rateOfIntervalEnergies t p j τ = 0 := by
        intro j
        rw [rateOfIntervalEnergies_def]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        have hnmem : τ ∉ Set.Ico (t (ord.intervalEvent e)) (t (ord.intervalNextEvent e)) :=
          fun hm ↦ hex ⟨e, hm⟩
        simp [Set.indicator_of_notMem hnmem]
      simpa [scheduleOfIntervalEnergies_p, hzero_sum] using hP

/-! ### Interval-constant schedule reduction (Theorem 1 and Corollary 2) -/

/-- Canonical interval-constant schedule `S'` constructed from a feasible schedule `sched`
following `ord`, averaging `sched.p j` on every inter-event interval. -/
noncomputable def piecewiseConstantSchedule (sched : CECSPSchedule n) : CECSPSchedule n :=
  ord.scheduleOfIntervalEnergies sched.eventTime (ord.intervalEnergyAtEvent sched)

lemma piecewiseConstantSchedule_def (sched : CECSPSchedule n) :
    ord.piecewiseConstantSchedule sched =
      ord.scheduleOfIntervalEnergies sched.eventTime (ord.intervalEnergyAtEvent sched) := rfl

@[simp]
lemma piecewiseConstantSchedule_S (sched : CECSPSchedule n) (j : Fin n) :
    (ord.piecewiseConstantSchedule sched).S j = sched.S j := by
  simp [piecewiseConstantSchedule_def]

@[simp]
lemma piecewiseConstantSchedule_C (sched : CECSPSchedule n) (j : Fin n) :
    (ord.piecewiseConstantSchedule sched).C j = sched.C j := by
  simp [piecewiseConstantSchedule_def]

@[simp]
lemma piecewiseConstantSchedule_eventTime (sched : CECSPSchedule n) :
    (ord.piecewiseConstantSchedule sched).eventTime = sched.eventTime := by
  simp [piecewiseConstantSchedule_def, scheduleOfIntervalEnergies_eventTime]

theorem follows_piecewiseConstantSchedule {sched : CECSPSchedule n} (hfol : ord.Follows sched) :
    ord.Follows (ord.piecewiseConstantSchedule sched) :=
  ord.follows_scheduleOfIntervalEnergies hfol _

theorem isIntervalConstant_piecewiseConstantSchedule {sched : CECSPSchedule n}
    (hfol : ord.Follows sched) : ord.IsIntervalConstant (ord.piecewiseConstantSchedule sched) :=
  ord.isIntervalConstant_scheduleOfIntervalEnergies hfol _

theorem objective_piecewiseConstantSchedule (inst : CECSPInstance n) (sched : CECSPSchedule n) :
    inst.objective (ord.piecewiseConstantSchedule sched) = inst.objective sched := by
  simp [CECSPInstance.objective_def]

theorem isFeasibleSchedule_piecewiseConstantSchedule {inst : CECSPInstance n}
    {sched : CECSPSchedule n} (hfeas : inst.IsFeasibleSchedule sched) (hfol : ord.Follows sched) :
    inst.IsFeasibleSchedule (ord.piecewiseConstantSchedule sched) := by
  rw [piecewiseConstantSchedule_def]
  refine ord.isFeasibleSchedule_scheduleOfIntervalEnergies hfeas.P_nonneg hfol
    (fun j ↦ by simpa using hfeas.release_le_start j)
    (fun j ↦ by simpa using hfeas.comp_le_deadline j)
    (fun j ↦ ?_) (fun j e hact ↦ ?_) (fun e ↦ ?_)
  · have hsum := ord.sum_intervalEnergyAtEvent_eq hfeas hfol j
    have hred : (∑ i : Fin (2 * n), ord.intervalEnergyAtEvent sched j i) =
        ∑ e : Fin (2 * n - 1),
          if ord.IsActiveInterval j e then
            ord.intervalEnergyAtEvent sched j (ord.intervalEvent e)
          else 0 := by
      rw [ord.sum_fin_eq_sum_intervals (fun i ↦ ord.intervalEnergyAtEvent sched j i)
        fun hn ↦ ord.intervalEnergyAtEvent_lastEvent sched j hn]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [intervalEnergyAtEvent_intervalEvent]
      split_ifs <;> simp
    exact hred.symm.trans hsum
  · have hi : (ord.posOf (ord.intervalEvent e)).val < 2 * n - 1 := by simp
    have hact_ev : ord.IsActiveAtEvent j (ord.intervalEvent e) :=
      (ord.isActiveAtEvent_intervalEvent_iff j e).mpr hact
    have hbd := ord.intervalEnergyAtEvent_bounds_of_isFeasible hfeas hfol hact_ev hi
    simpa [intervalStart_def, intervalEnd_def] using hbd
  · have hcap_e := ord.sum_intervalEnergyAtEvent_le_P_of_lt hfeas hfol
      (show ord.posOf (ord.intervalEvent e) < ord.posOf (ord.intervalNextEvent e) by
        simp [Fin.lt_def])
    have hterm : ∀ j : Fin n,
        (if ord.IsActiveInterval j e then
          ord.intervalEnergyAtEvent sched j (ord.intervalEvent e)
        else 0) = ord.intervalEnergyAtEvent sched j (ord.intervalEvent e) := by
      intro j
      rw [intervalEnergyAtEvent_intervalEvent]
      split_ifs <;> rfl
    simp_rw [hterm]
    exact hcap_e

/-- **Interval-constant rate reduction**: for any feasible schedule `sched` following an event
order `ord`, there exists a feasible schedule `sched'` with identical start and completion times
(hence identical objective value) whose consumption profile is constant on every interval. -/
theorem exists_intervalConstant_of_isFeasible {inst : CECSPInstance n}
    {sched : CECSPSchedule n} (hfeas : inst.IsFeasibleSchedule sched)
    (hfol : ord.Follows sched) :
    ∃ sched' : CECSPSchedule n,
      sched'.S = sched.S ∧
      sched'.C = sched.C ∧
      inst.IsFeasibleSchedule sched' ∧
      ord.Follows sched' ∧
      inst.objective sched' = inst.objective sched ∧
      ord.IsIntervalConstant sched' :=
  ⟨ord.piecewiseConstantSchedule sched,
    funext (ord.piecewiseConstantSchedule_S sched),
    funext (ord.piecewiseConstantSchedule_C sched),
    ord.isFeasibleSchedule_piecewiseConstantSchedule hfeas hfol,
    ord.follows_piecewiseConstantSchedule hfol,
    ord.objective_piecewiseConstantSchedule inst sched,
    ord.isIntervalConstant_piecewiseConstantSchedule hfol⟩

/-- **Optimality of interval-constant schedules (fixed order)**: any optimal schedule following
`ord` admits an interval-constant optimal schedule following `ord` with identical start and
completion times. -/
theorem exists_intervalConstant_optimal_of_follows_isOptimal {inst : CECSPInstance n}
    {sched : CECSPSchedule n} (hopt : inst.IsOptimalSchedule sched) (hfol : ord.Follows sched) :
    ∃ sched' : CECSPSchedule n,
      sched'.S = sched.S ∧
      sched'.C = sched.C ∧
      inst.IsOptimalSchedule sched' ∧
      ord.Follows sched' ∧
      ord.IsIntervalConstant sched' := by
  obtain ⟨sched', hS, hC, hfeas', hfol', hobj', hconst'⟩ :=
    ord.exists_intervalConstant_of_isFeasible hopt.1 hfol
  refine ⟨sched', hS, hC, ⟨hfeas', fun s hs ↦ ?_⟩, hfol', hconst'⟩
  rw [hobj']
  exact hopt.2 s hs

end IntervalQuantities

end CEventOrder

/-- **Optimality of interval-constant schedules**: for any optimal schedule `sched`, there exist
an event order `ord` and an optimal schedule `sched'` following `ord` with identical start and
completion times whose consumption profile is constant on every inter-event interval. -/
theorem CECSPInstance.exists_intervalConstant_optimal_of_isOptimal {n : ℕ}
    {inst : CECSPInstance n} {sched : CECSPSchedule n} (hopt : inst.IsOptimalSchedule sched) :
    ∃ (ord : CEventOrder n) (sched' : CECSPSchedule n),
      sched'.S = sched.S ∧
      sched'.C = sched.C ∧
      inst.IsOptimalSchedule sched' ∧
      ord.Follows sched' ∧
      ord.IsIntervalConstant sched' := by
  obtain ⟨ord, hfol⟩ := hopt.1.exists_eventOrder_follows
  obtain ⟨sched', hS, hC, hopt', hfol', hconst'⟩ :=
    ord.exists_intervalConstant_optimal_of_follows_isOptimal hopt hfol
  exact ⟨ord, sched', hS, hC, hopt', hfol', hconst'⟩

/-! ### Non-vacuity and non-constant schedule witnesses -/

section Witnesses

private theorem ramp_integrableOn_Ico :
    IntegrableOn (fun t : ℝ ↦ 1 + t) (Set.Ico (0 : ℝ) 1) :=
  (continuousOn_const.add continuousOn_id).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

/-- Concrete 2-job continuous witness where job 0 has a strictly increasing linear consumption ramp
`p₀(t) = 1 + t` on `[0, 1)` (not interval-constant) and job 1 has a degenerate zero-energy event
`S₁ = C₁ = 1`: verifies `exists_eventOrder_follows`, non-constancy, and exact interval-constant
averaging via `piecewiseConstantSchedule`. -/
theorem exists_nonConstant_ramp_and_piecewiseConstant_witness :
    ∃ (inst : CECSPInstance 2) (sched : CECSPSchedule 2) (ord : CEventOrder 2),
      inst.IsWellFormed ∧
      inst.IsFeasibleSchedule sched ∧
      ord.Follows sched ∧
      ¬ ord.IsIntervalConstant sched ∧
      inst.IsFeasibleSchedule (ord.piecewiseConstantSchedule sched) ∧
      ord.IsIntervalConstant (ord.piecewiseConstantSchedule sched) ∧
      inst.objective (ord.piecewiseConstantSchedule sched) = inst.objective sched := by
  let inst : CECSPInstance 2 :=
    { P := 3, E := ![3 / 2, 0], r := ![0, 1], d := ![1, 1],
      pMin := ![1, 0], pMax := ![2, 1], w := ![1, 1], B := ![0, 0] }
  let sched : CECSPSchedule 2 :=
    { S := ![0, 1], C := ![1, 1],
      p := ![Set.indicator (Set.Ico (0 : ℝ) 1) (fun t ↦ 1 + t), fun _ ↦ 0] }
  have hw : inst.IsWellFormed := by
    refine ⟨by norm_num [inst], fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
      fin_cases j <;> norm_num [inst]
  have hint0 : Integrable (sched.p 0) := by
    simpa [sched] using ramp_integrableOn_Ico.integrable_indicator measurableSet_Ico
  have hfeas : inst.IsFeasibleSchedule sched := by
    rw [CECSPInstance.isFeasibleSchedule_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_,
      fun j t ht ↦ ?_, fun j t ht ↦ ?_, fun t ↦ ?_⟩
    · fin_cases j <;> dsimp
      · exact hint0
      · simp [sched]
    · fin_cases j <;> norm_num [sched]
    · fin_cases j <;> dsimp
      · have heq : ∫ t, sched.p 0 t = ∫ t in Set.Ico (0 : ℝ) 1, (1 + t) := by
          simpa [sched] using integral_indicator measurableSet_Ico
        have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
        have hi2 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
          (continuous_id : Continuous (fun t : ℝ ↦ t)).intervalIntegrable 0 1
        rw [heq, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const, integral_id]
        norm_num [inst]
      · simp [sched, inst]
    · fin_cases j <;> norm_num [sched, inst]
    · fin_cases j <;> norm_num [sched, inst]
    · fin_cases j <;> dsimp at *
      · have hnot : t ∉ Set.Ico (0 : ℝ) 1 := by
          simp only [Set.mem_Ico, not_and, not_lt]
          simp only [sched] at ht
          rcases ht with hlt | hge
          · exact fun h0 ↦ absurd hlt (not_lt.mpr h0)
          · exact fun _ ↦ hge
        simp [sched, Set.indicator_of_notMem hnot]
      · simp [sched]
    · fin_cases j <;> dsimp at *
      · simp only [sched, Matrix.cons_val_zero] at ht
        have hmem : t ∈ Set.Ico (0 : ℝ) 1 := ht
        rw [show sched.p 0 t = 1 + t by
          simp [sched, Set.indicator_of_mem hmem]]
        simp only [inst, Matrix.cons_val_zero]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · simp only [sched, Matrix.cons_val_one, Matrix.cons_val_zero] at ht
        linarith [ht.1, ht.2]
    · rw [Fin.sum_univ_two]
      by_cases hmem : t ∈ Set.Ico (0 : ℝ) 1
      · have h1 : sched.p 0 t = 1 + t := by simp [sched, Set.indicator_of_mem hmem]
        have h2 : sched.p 1 t = 0 := by simp [sched]
        simp only [inst]
        linarith [hmem.1, hmem.2]
      · have h1 : sched.p 0 t = 0 := by simp [sched, Set.indicator_of_notMem hmem]
        have h2 : sched.p 1 t = 0 := by simp [sched]
        norm_num [h1, h2, inst]
  obtain ⟨ord, hfol⟩ := hfeas.exists_eventOrder_follows
  have hnotconst : ¬ ord.IsIntervalConstant sched := by
    intro hc
    have he0 : ord.intervalEvent ⟨0, by norm_num⟩ = startEvent 0 := by
      apply ord.posOf_injective
      have hpS0 : ord.posOf (startEvent 0) = ⟨0, by norm_num⟩ := by
        by_contra hne
        let ev0 := ord.eventAt ⟨0, by norm_num⟩
        have hpos0 : ord.posOf ev0 = ⟨0, by norm_num⟩ := by simp [ev0]
        have hle0 : sched.eventTime ev0 ≤ sched.eventTime (startEvent 0) := by
          simpa [ev0] using hfol (Fin.zero_le (ord.posOf (startEvent 0)))
        rcases event_cases ev0 with ⟨j, hj⟩ | ⟨j, hj⟩ <;> fin_cases j <;> dsimp at hj
        · rw [hj] at hpos0
          exact absurd hpos0 hne
        · have hev : sched.eventTime (startEvent 1) = 1 := by simp [sched]
          have hst0 : sched.eventTime (startEvent 0) = 0 := by simp [sched]
          rw [hj, hev, hst0] at hle0
          norm_num at hle0
        · have hev : sched.eventTime (compEvent 0) = 1 := by simp [sched]
          have hst0 : sched.eventTime (startEvent 0) = 0 := by simp [sched]
          rw [hj, hev, hst0] at hle0
          norm_num at hle0
        · have hev : sched.eventTime (compEvent 1) = 1 := by simp [sched]
          have hst0 : sched.eventTime (startEvent 0) = 0 := by simp [sched]
          rw [hj, hev, hst0] at hle0
          norm_num at hle0
      simp [CEventOrder.intervalEvent_def, hpS0]
    have hstart0 : ord.intervalStart sched ⟨0, by norm_num⟩ = 0 := by
      rw [CEventOrder.intervalStart_def, he0]
      simp [sched]
    have hend0 : ord.intervalEnd sched ⟨0, by norm_num⟩ = 1 := by
      have h1 : ord.intervalNextEvent ⟨0, by norm_num⟩ ≠ startEvent 0 := by
        intro heq
        rw [← he0] at heq
        exact ord.intervalEvent_ne_intervalNextEvent ⟨0, by norm_num⟩ heq.symm
      rcases event_cases (ord.intervalNextEvent ⟨0, by norm_num⟩) with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
        fin_cases j <;> dsimp at hj
      · exact absurd hj h1
      · rw [CEventOrder.intervalEnd_def]; dsimp; rw [hj]; simp [sched]
      · rw [CEventOrder.intervalEnd_def]; dsimp; rw [hj]; simp [sched]
      · rw [CEventOrder.intervalEnd_def]; dsimp; rw [hj]; simp [sched]
    obtain ⟨c, hc0⟩ := hc 0 ⟨0, by norm_num⟩
    have hv1 := hc0 (1 / 4) (by rw [hstart0, hend0]; constructor <;> norm_num)
    have hv2 := hc0 (3 / 4) (by rw [hstart0, hend0]; constructor <;> norm_num)
    have hp1 : sched.p 0 (1 / 4) = 5 / 4 := by
      simp only [sched, Matrix.cons_val_zero]
      rw [Set.indicator_of_mem (by constructor <;> norm_num)]
      norm_num
    have hp2 : sched.p 0 (3 / 4) = 7 / 4 := by
      simp only [sched, Matrix.cons_val_zero]
      rw [Set.indicator_of_mem (by constructor <;> norm_num)]
      norm_num
    linarith
  exact ⟨inst, sched, ord, hw, hfeas, hfol, hnotconst,
    ord.isFeasibleSchedule_piecewiseConstantSchedule hfeas hfol,
    ord.isIntervalConstant_piecewiseConstantSchedule hfol,
    ord.objective_piecewiseConstantSchedule inst sched⟩

end Witnesses

end Papers.arxiv_2311_16177
