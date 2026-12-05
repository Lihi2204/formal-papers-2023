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

public import Papers.arxiv_2311_16177.EventModeling
public import Papers.arxiv_2311_16177.MILPFormulation

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hybrid Local Search Decomposition, Fixed-Order LP, and Neighborhood Operators

Formalization of Section 6 (`\label{sec:hybrid-ls}`, Algorithm `\label{alg:overview}`, Section 6.1,
Section 6.2, Section 6.3 implicit precedences) and the simulated annealing parameter specification
from Section 8.1 of Roel Brouwer, Marjan van den Akker, and Han
Hoogeveen, *A hybrid local search algorithm for the Continuous Energy-Constrained Scheduling
Problem* (arXiv:2311.16177).

## Main declarations

* `CECSPInstance.minProcessingTime`, `CECSPInstance.earliestEventTime`,
  `CECSPInstance.latestEventTime`, `CECSPInstance.IsImplicitPrecedence`,
  `CEventOrder.RespectsPrecedence`: implicit event-window precedence preprocessing and soundness
  for feasible schedules (`IsFeasibleSchedule.respectsImplicitPrecedence_of_follows`).
* `FixedOrderLPAssignment`, `CECSPInstance.fixedOrderLPObjective`,
  `CECSPInstance.IsFixedOrderLPFeasible`, `FixedOrderLPAssignment.HasZeroSlack`: fixed-order
  linear program with violation slacks `(s^-, s^+, s^t)` and penalties `(L^B, L^R)`.
* `CECSPInstance.isFeasibleSchedule_of_zero_slack`,
  `CECSPInstance.exists_zero_slack_lp_of_isFeasibleSchedule_follows`,
  `CECSPInstance.exists_isFixedOrderLPFeasible_of_timing`: equivalence between zero-slack
  fixed-order LP solutions and feasible schedules following the order, plus slack-assisted
  feasibility for any timing-compatible event order.
* `CEventOrder.swapAdjacent`, `CEventOrder.moveEvent`, `CEventOrder.moveJob`: the three
  neighborhood operators on event orders and preservation of `RespectsPrecedence`.
* `SAParams`, `paperSAParams`, `SAParams.temperatureAt`, `HybridLSState`, `HybridLSState.run`:
  simulated annealing cooling schedule and Algorithm 1 best-so-far invariant.
* `exists_exampleInstance_hybridLS_witness`: concrete verification on the 3-job benchmark instance.

## Source correspondence

* `\label{alg:overview}` (Section 6, lines 342–359): `HybridLSState`, `HybridLSState.step`,
  `HybridLSState.run`, `HybridLSState.bestScore_run_le`.
* Section 6.1 (lines 361–410, `\label{eq:lp-intervalorder}`–`\label{eq:lp-objective-add}`):
  `FixedOrderLPAssignment`, `fixedOrderLPObjective`, `IsFixedOrderLPFeasible`,
  `isFeasibleSchedule_of_zero_slack`, `exists_zero_slack_lp_of_isFeasibleSchedule_follows`.
* Section 6.2 (lines 412–428): `CEventOrder.swapAdjacent`, `CEventOrder.moveEvent`,
  `CEventOrder.moveJob`.
* `\label{sec:init-sol}` (Section 6.3, lines 449–453): `minProcessingTime`, `earliestEventTime`,
  `latestEventTime`, `IsImplicitPrecedence`.
* `\label{tab:sa-params}` (Section 8.1, lines 548–579): `SAParams`, `paperSAParams`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_16177

/-! ### Implicit precedence preprocessing (Section 6.3) -/

section ImplicitPrecedence

variable {n : ℕ} (inst : CECSPInstance n)

/-- Minimum processing time `u_j = E_j / P_j^+` required to complete job `j`. -/
noncomputable def CECSPInstance.minProcessingTime (j : Fin n) : ℝ :=
  inst.E j / inst.pMax j

lemma CECSPInstance.minProcessingTime_def (j : Fin n) :
    inst.minProcessingTime j = inst.E j / inst.pMax j := rfl

/-- Earliest possible time of event `i`: `r_j` for start events and `r_j + u_j` for completions. -/
noncomputable def CECSPInstance.earliestEventTime (i : Fin (2 * n)) : ℝ :=
  if isStartEvent i then inst.r (eventJob i)
  else inst.r (eventJob i) + inst.minProcessingTime (eventJob i)

/-- Latest possible time of event `i`: `\bar{d}_j - u_j` for starts and `\bar{d}_j` for
completions. -/
noncomputable def CECSPInstance.latestEventTime (i : Fin (2 * n)) : ℝ :=
  if isStartEvent i then inst.d (eventJob i) - inst.minProcessingTime (eventJob i)
  else inst.d (eventJob i)

@[simp, grind =]
lemma CECSPInstance.earliestEventTime_startEvent (j : Fin n) :
    inst.earliestEventTime (startEvent j) = inst.r j := by
  simp [CECSPInstance.earliestEventTime]

@[simp, grind =]
lemma CECSPInstance.earliestEventTime_compEvent (j : Fin n) :
    inst.earliestEventTime (compEvent j) = inst.r j + inst.minProcessingTime j := by
  simp [CECSPInstance.earliestEventTime]

@[simp, grind =]
lemma CECSPInstance.latestEventTime_startEvent (j : Fin n) :
    inst.latestEventTime (startEvent j) = inst.d j - inst.minProcessingTime j := by
  simp [CECSPInstance.latestEventTime]

@[simp, grind =]
lemma CECSPInstance.latestEventTime_compEvent (j : Fin n) :
    inst.latestEventTime (compEvent j) = inst.d j := by
  simp [CECSPInstance.latestEventTime]

/-- Implicit precedence relation `prec(i, i')` deduced in Section 6.3: either `(i, i')` is the
start/completion pair `(S_j, C_j)` of some job `j`, or the latest possible time of `i` lies
strictly before the earliest possible time of `i'`. -/
def CECSPInstance.IsImplicitPrecedence (i i' : Fin (2 * n)) : Prop :=
  (∃ j : Fin n, i = startEvent j ∧ i' = compEvent j) ∨
    inst.latestEventTime i < inst.earliestEventTime i'

lemma CECSPInstance.isImplicitPrecedence_def (i i' : Fin (2 * n)) :
    inst.IsImplicitPrecedence i i' =
      ((∃ j : Fin n, i = startEvent j ∧ i' = compEvent j) ∨
        inst.latestEventTime i < inst.earliestEventTime i') := rfl

@[simp, grind =]
lemma CECSPInstance.isImplicitPrecedence_iff (i i' : Fin (2 * n)) :
    inst.IsImplicitPrecedence i i' ↔
      (∃ j : Fin n, i = startEvent j ∧ i' = compEvent j) ∨
        inst.latestEventTime i < inst.earliestEventTime i' := Iff.rfl

/-- An event ordering `ord` respects a binary precedence relation `prec`. -/
def CEventOrder.RespectsPrecedence (ord : CEventOrder n)
    (prec : Fin (2 * n) → Fin (2 * n) → Prop) : Prop :=
  ∀ i i' : Fin (2 * n), prec i i' → ord.posOf i < ord.posOf i'

lemma CEventOrder.respectsPrecedence_def (ord : CEventOrder n)
    (prec : Fin (2 * n) → Fin (2 * n) → Prop) :
    ord.RespectsPrecedence prec =
      (∀ i i' : Fin (2 * n), prec i i' → ord.posOf i < ord.posOf i') := rfl

@[simp, grind =]
lemma CEventOrder.respectsPrecedence_iff (ord : CEventOrder n)
    (prec : Fin (2 * n) → Fin (2 * n) → Prop) :
    ord.RespectsPrecedence prec ↔
      ∀ i i' : Fin (2 * n), prec i i' → ord.posOf i < ord.posOf i' := Iff.rfl

variable {inst}

/-- In any feasible schedule, job `j` runs for at least `u_j = E_j / P_j^+`. -/
theorem CECSPInstance.IsFeasibleSchedule.minProcessingTime_le_duration
    {sched : CECSPSchedule n} (hfeas : inst.IsFeasibleSchedule sched) {j : Fin n}
    (hpMax : 0 < inst.pMax j) :
    inst.minProcessingTime j ≤ sched.C j - sched.S j := by
  rw [CECSPInstance.minProcessingTime_def, div_le_iff₀ hpMax]
  linarith [(hfeas.duration_bounds j).2]

/-- Every event time in a feasible schedule lies within
`[earliestEventTime i, latestEventTime i]`. -/
theorem CECSPInstance.IsFeasibleSchedule.eventTime_mem_possibleRange
    {sched : CECSPSchedule n} (hfeas : inst.IsFeasibleSchedule sched)
    (hpMax : ∀ j, 0 < inst.pMax j) (i : Fin (2 * n)) :
    sched.eventTime i ∈ Set.Icc (inst.earliestEventTime i) (inst.latestEventTime i) := by
  rcases event_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp only [CECSPSchedule.eventTime_startEvent, CECSPInstance.earliestEventTime_startEvent,
      CECSPInstance.latestEventTime_startEvent, Set.mem_Icc]
    have hdur := hfeas.minProcessingTime_le_duration (hpMax j)
    have hd := hfeas.comp_le_deadline j
    exact ⟨hfeas.release_le_start j, by linarith⟩
  · simp only [CECSPSchedule.eventTime_compEvent, CECSPInstance.earliestEventTime_compEvent,
      CECSPInstance.latestEventTime_compEvent, Set.mem_Icc]
    have hdur := hfeas.minProcessingTime_le_duration (hpMax j)
    have hr := hfeas.release_le_start j
    exact ⟨by linarith, hfeas.comp_le_deadline j⟩

/-- Soundness of implicit precedences: if `prec(i, i')` holds and all jobs have positive energy
and upper rate bound, then `t_i < t_{i'}` in every feasible schedule. -/
theorem CECSPInstance.IsFeasibleSchedule.eventTime_lt_of_isImplicitPrecedence
    {sched : CECSPSchedule n} (hfeas : inst.IsFeasibleSchedule sched)
    (hE : ∀ j, 0 < inst.E j) (hpMax : ∀ j, 0 < inst.pMax j) {i i' : Fin (2 * n)}
    (hprec : inst.IsImplicitPrecedence i i') :
    sched.eventTime i < sched.eventTime i' := by
  rcases hprec with ⟨j, rfl, rfl⟩ | hlt
  · simp only [CECSPSchedule.eventTime_startEvent, CECSPSchedule.eventTime_compEvent]
    have hu : 0 < inst.minProcessingTime j := div_pos (hE j) (hpMax j)
    have hdur := hfeas.minProcessingTime_le_duration (hpMax j)
    linarith
  · have hi := (hfeas.eventTime_mem_possibleRange hpMax i).2
    have hi' := (hfeas.eventTime_mem_possibleRange hpMax i').1
    linarith

/-- Every event order following a feasible schedule satisfies all implicit precedences. -/
theorem CECSPInstance.IsFeasibleSchedule.respectsImplicitPrecedence_of_follows
    {sched : CECSPSchedule n} (hfeas : inst.IsFeasibleSchedule sched)
    (hE : ∀ j, 0 < inst.E j) (hpMax : ∀ j, 0 < inst.pMax j) {ord : CEventOrder n}
    (hfol : ord.Follows sched) :
    ord.RespectsPrecedence inst.IsImplicitPrecedence := by
  intro i i' hprec
  by_contra hle
  push Not at hle
  have htle := hfol.eventTime_le_of_pos_le hle
  have htlt := hfeas.eventTime_lt_of_isImplicitPrecedence hE hpMax hprec
  linarith

end ImplicitPrecedence

/-! ### Fixed-order linear program with violation slacks (Section 6.1) -/

section FixedOrderLP

/-- Decision variables `(t, p, s^-, s^+, s^t)` for the fixed-order linear program of Section 6.1. -/
@[ext]
structure FixedOrderLPAssignment (n : ℕ) where
  /-- Event times `t_i` for all `2n` events. -/
  t : Fin (2 * n) → ℝ
  /-- Resource consumption `p_{j,i}` of job `j` during the interval initiated by event `i`. -/
  p : Fin n → Fin (2 * n) → ℝ
  /-- Lower-bound violation slack `s^-_{j,i}`. -/
  sMin : Fin n → Fin (2 * n) → ℝ
  /-- Upper-bound violation slack `s^+_{j,i}`. -/
  sMax : Fin n → Fin (2 * n) → ℝ
  /-- Shared resource capacity violation slack `s^t_i`. -/
  sCap : Fin (2 * n) → ℝ

variable {n : ℕ} (inst : CECSPInstance n) (ord : CEventOrder n)

/-- Penalized fixed-order LP objective combining weighted completion times and active-interval
slack penalties with weights `L^B` and `L^R` (Equations (1) and (22)). -/
def CECSPInstance.fixedOrderLPObjective (L_B L_R : ℝ) (vars : FixedOrderLPAssignment n) : ℝ :=
  inst.eventObj vars.t +
    ∑ e : Fin (2 * n - 1),
      (L_R * vars.sCap (ord.intervalEvent e) +
        ∑ j : Fin n,
          if ord.IsActiveInterval j e then
            L_B * (vars.sMin j (ord.intervalEvent e) + vars.sMax j (ord.intervalEvent e))
          else 0)

lemma CECSPInstance.fixedOrderLPObjective_def (L_B L_R : ℝ) (vars : FixedOrderLPAssignment n) :
    inst.fixedOrderLPObjective ord L_B L_R vars =
      inst.eventObj vars.t +
        ∑ e : Fin (2 * n - 1),
          (L_R * vars.sCap (ord.intervalEvent e) +
            ∑ j : Fin n,
              if ord.IsActiveInterval j e then
                L_B * (vars.sMin j (ord.intervalEvent e) + vars.sMax j (ord.intervalEvent e))
              else 0) := rfl

/-- Feasibility of `(t, p, s^-, s^+, s^t)` for the fixed-order LP (Equations (17)–(21) together
with release-date, deadline, and nonnegativity constraints). -/
def CECSPInstance.IsFixedOrderLPFeasible (vars : FixedOrderLPAssignment n) : Prop :=
  (∀ i, 0 ≤ vars.t i) ∧
  (∀ (j : Fin n) (e : Fin (2 * n - 1)), ord.IsActiveInterval j e →
    0 ≤ vars.p j (ord.intervalEvent e)) ∧
  (∀ (j : Fin n) (e : Fin (2 * n - 1)), ord.IsActiveInterval j e →
    0 ≤ vars.sMin j (ord.intervalEvent e)) ∧
  (∀ (j : Fin n) (e : Fin (2 * n - 1)), ord.IsActiveInterval j e →
    0 ≤ vars.sMax j (ord.intervalEvent e)) ∧
  (∀ e : Fin (2 * n - 1), 0 ≤ vars.sCap (ord.intervalEvent e)) ∧
  (∀ e : Fin (2 * n - 1), vars.t (ord.intervalEvent e) ≤ vars.t (ord.intervalNextEvent e)) ∧
  (∀ j, inst.r j ≤ vars.t (startEvent j)) ∧
  (∀ j, vars.t (compEvent j) ≤ inst.d j) ∧
  (∀ j, (∑ e : Fin (2 * n - 1),
    if ord.IsActiveInterval j e then vars.p j (ord.intervalEvent e) else 0) = inst.E j) ∧
  (∀ (j : Fin n) (e : Fin (2 * n - 1)), ord.IsActiveInterval j e →
    vars.p j (ord.intervalEvent e) ≥
      inst.pMin j * (vars.t (ord.intervalNextEvent e) - vars.t (ord.intervalEvent e)) -
        vars.sMin j (ord.intervalEvent e)) ∧
  (∀ (j : Fin n) (e : Fin (2 * n - 1)), ord.IsActiveInterval j e →
    vars.p j (ord.intervalEvent e) ≤
      inst.pMax j * (vars.t (ord.intervalNextEvent e) - vars.t (ord.intervalEvent e)) +
        vars.sMax j (ord.intervalEvent e)) ∧
  (∀ e : Fin (2 * n - 1),
    (∑ j : Fin n, if ord.IsActiveInterval j e then vars.p j (ord.intervalEvent e) else 0) ≤
      inst.P * (vars.t (ord.intervalNextEvent e) - vars.t (ord.intervalEvent e)) +
        vars.sCap (ord.intervalEvent e))

/-- Predicate asserting that all active slack variables vanish in a fixed-order LP solution. -/
def FixedOrderLPAssignment.HasZeroSlack (vars : FixedOrderLPAssignment n) : Prop :=
  (∀ (j : Fin n) (e : Fin (2 * n - 1)), ord.IsActiveInterval j e →
    vars.sMin j (ord.intervalEvent e) = 0 ∧ vars.sMax j (ord.intervalEvent e) = 0) ∧
  (∀ e : Fin (2 * n - 1), vars.sCap (ord.intervalEvent e) = 0)

variable {inst ord}

/-- With nonnegative penalty weights `L^B, L^R ≥ 0`, the penalized LP objective upper-bounds the
schedule objective `eventObj t`. -/
theorem CECSPInstance.eventObj_le_fixedOrderLPObjective {L_B L_R : ℝ}
    (hLB : 0 ≤ L_B) (hLR : 0 ≤ L_R)
    {vars : FixedOrderLPAssignment n} (hfeas : inst.IsFixedOrderLPFeasible ord vars) :
    inst.eventObj vars.t ≤ inst.fixedOrderLPObjective ord L_B L_R vars := by
  rcases hfeas with ⟨_, _, hsMin, hsMax, hsCap, _, _, _, _, _, _, _⟩
  rw [CECSPInstance.fixedOrderLPObjective_def]
  have hpen : 0 ≤ ∑ e : Fin (2 * n - 1),
      (L_R * vars.sCap (ord.intervalEvent e) +
        ∑ j : Fin n,
          if ord.IsActiveInterval j e then
            L_B * (vars.sMin j (ord.intervalEvent e) + vars.sMax j (ord.intervalEvent e))
          else 0) := by
    refine Finset.sum_nonneg fun e _ ↦ add_nonneg (mul_nonneg hLR (hsCap e)) ?_
    refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs with hact
    · exact mul_nonneg hLB (add_nonneg (hsMin j e hact) (hsMax j e hact))
    · exact le_rfl
  linarith

/-- When all active slack variables vanish, `fixedOrderLPObjective` equals `eventObj vars.t`. -/
theorem CECSPInstance.fixedOrderLPObjective_eq_eventObj_of_hasZeroSlack
    (L_B L_R : ℝ) {vars : FixedOrderLPAssignment n} (hz : vars.HasZeroSlack ord) :
    inst.fixedOrderLPObjective ord L_B L_R vars = inst.eventObj vars.t := by
  rw [CECSPInstance.fixedOrderLPObjective_def]
  have hzero : ∑ e : Fin (2 * n - 1),
      (L_R * vars.sCap (ord.intervalEvent e) +
        ∑ j : Fin n,
          if ord.IsActiveInterval j e then
            L_B * (vars.sMin j (ord.intervalEvent e) + vars.sMax j (ord.intervalEvent e))
          else 0) = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [hz.2 e, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hact
    · rw [(hz.1 j e hact).1, (hz.1 j e hact).2, add_zero, mul_zero]
    · rfl
  rw [hzero, add_zero]

private lemma monotone_fin_of_le_succ {m : ℕ} {f : Fin m → ℝ}
    (hstep : ∀ k (hk : k + 1 < m), f ⟨k, by omega⟩ ≤ f ⟨k + 1, hk⟩) :
    Monotone f := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
      have heq : a = b := Fin.ext (by omega)
      subst heq; exact le_rfl
  | succ d ih =>
      have hb' : a.val + d < m := by have := b.isLt; omega
      have h1 := ih (b := ⟨a.val + d, hb'⟩) (by change a.val ≤ a.val + d; omega) (by simp)
      have h2 := hstep (a.val + d) (by have := b.isLt; omega)
      have heq : (⟨a.val + d + 1, by have := b.isLt; omega⟩ : Fin m) = b :=
        Fin.ext (by simp; omega)
      rw [heq] at h2
      exact h1.trans h2

/-- Any zero-slack fixed-order LP solution induces a feasible CECSP schedule following `ord` with
the same objective value. -/
theorem CECSPInstance.isFeasibleSchedule_of_zero_slack (hP : 0 ≤ inst.P) (L_B L_R : ℝ)
    {vars : FixedOrderLPAssignment n} (hfeas : inst.IsFixedOrderLPFeasible ord vars)
    (hz : vars.HasZeroSlack ord) :
    let sched := ord.scheduleOfIntervalEnergies vars.t vars.p
    inst.IsFeasibleSchedule sched ∧ ord.Follows sched ∧
      inst.objective sched = inst.fixedOrderLPObjective ord L_B L_R vars := by
  rcases hfeas with ⟨_, _, _, _, _, hstep, hr, hd, hE, hlb, hub, hcap⟩
  have hmon : Monotone fun e : Fin (2 * n) ↦ vars.t (ord.eventAt e) :=
    monotone_fin_of_le_succ fun k hk ↦ by
      simpa [CEventOrder.intervalEvent_def, CEventOrder.intervalNextEvent_def] using
        hstep ⟨k, by omega⟩
  have hsched : inst.IsFeasibleSchedule (ord.scheduleOfIntervalEnergies vars.t vars.p) := by
    refine ord.isFeasibleSchedule_scheduleOfIntervalEnergies hP hmon hr hd hE ?_ ?_
    · intro j e hact
      have h1 := hlb j e hact
      have h2 := hub j e hact
      rw [(hz.1 j e hact).1, sub_zero] at h1
      rw [(hz.1 j e hact).2, add_zero] at h2
      exact ⟨h1, h2⟩
    · intro e
      have hc := hcap e
      rw [hz.2 e, add_zero] at hc
      exact hc
  have hfol : ord.Follows (ord.scheduleOfIntervalEnergies vars.t vars.p) := by
    intro e₁ e₂ hle
    simpa [CEventOrder.scheduleOfIntervalEnergies_eventTime] using hmon hle
  have hobj : inst.objective (ord.scheduleOfIntervalEnergies vars.t vars.p) =
      inst.fixedOrderLPObjective ord L_B L_R vars := by
    rw [inst.fixedOrderLPObjective_eq_eventObj_of_hasZeroSlack L_B L_R hz,
      ← inst.eventObj_eventTime, CEventOrder.scheduleOfIntervalEnergies_eventTime]
  exact ⟨hsched, hfol, hobj⟩

/-- Conversely, every feasible schedule following `ord` (with nonnegative event times) yields a
zero-slack fixed-order LP solution with identical objective value. -/
theorem CECSPInstance.exists_zero_slack_lp_of_isFeasibleSchedule_follows
    (hw : inst.IsWellFormed) {sched : CECSPSchedule n} (hfeas : inst.IsFeasibleSchedule sched)
    (hfol : ord.Follows sched) (ht0 : ∀ i, 0 ≤ sched.eventTime i) (L_B L_R : ℝ) :
    ∃ vars : FixedOrderLPAssignment n,
      inst.IsFixedOrderLPFeasible ord vars ∧ vars.HasZeroSlack ord ∧
        inst.fixedOrderLPObjective ord L_B L_R vars = inst.objective sched := by
  let vars : FixedOrderLPAssignment n :=
    { t := sched.eventTime
      p := fun j i ↦ ord.intervalEnergyAtEvent sched j i
      sMin := fun _ _ ↦ 0
      sMax := fun _ _ ↦ 0
      sCap := fun _ ↦ 0 }
  have hz : vars.HasZeroSlack ord := ⟨fun _ _ _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl⟩
  have hlp : inst.IsFixedOrderLPFeasible ord vars := by
    refine ⟨ht0,
      fun j e _ ↦ ord.intervalEnergyAtEvent_nonneg hw hfeas hfol j (ord.intervalEvent e),
      fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl,
      fun e ↦ by simpa [vars, CEventOrder.intervalStart_def, CEventOrder.intervalEnd_def] using
        hfol.intervalStart_le_intervalEnd e,
      fun j ↦ by simpa [vars] using hfeas.release_le_start j,
      fun j ↦ by simpa [vars] using hfeas.comp_le_deadline j,
      fun j ↦ ?_, fun j e hact ↦ ?_, fun j e hact ↦ ?_, fun e ↦ ?_⟩
    · have hsum := ord.sum_intervalEnergyAtEvent_eq hfeas hfol j
      rw [ord.sum_fin_eq_sum_intervals (fun i ↦ ord.intervalEnergyAtEvent sched j i)
        (fun hn ↦ ord.intervalEnergyAtEvent_lastEvent sched j hn)] at hsum
      calc (∑ e : Fin (2 * n - 1),
            if ord.IsActiveInterval j e then ord.intervalEnergyAtEvent sched j (ord.intervalEvent e)
            else 0)
          = ∑ e : Fin (2 * n - 1), ord.intervalEnergyAtEvent sched j (ord.intervalEvent e) := by
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              split_ifs with hact
              · rfl
              · have hnot : ¬ ord.IsActiveAtEvent j (ord.intervalEvent e) := by
                  rwa [ord.isActiveAtEvent_intervalEvent_iff]
                exact (ord.intervalEnergyAtEvent_eq_zero_of_not_active sched hnot).symm
        _ = inst.E j := hsum
    · have hact' : ord.IsActiveAtEvent j (ord.intervalEvent e) :=
        (ord.isActiveAtEvent_intervalEvent_iff j e).mpr hact
      have hi : (ord.posOf (ord.intervalEvent e)).val < 2 * n - 1 := by simp
      have hbd := (ord.intervalEnergyAtEvent_bounds_of_isFeasible hfeas hfol hact' hi).1
      simpa [vars, CEventOrder.intervalStart_def, CEventOrder.intervalEnd_def] using hbd
    · have hact' : ord.IsActiveAtEvent j (ord.intervalEvent e) :=
        (ord.isActiveAtEvent_intervalEvent_iff j e).mpr hact
      have hi : (ord.posOf (ord.intervalEvent e)).val < 2 * n - 1 := by simp
      have hbd := (ord.intervalEnergyAtEvent_bounds_of_isFeasible hfeas hfol hact' hi).2
      simpa [vars, CEventOrder.intervalStart_def, CEventOrder.intervalEnd_def] using hbd
    · have hle : ord.intervalStart sched e ≤ ord.intervalEnd sched e :=
        hfol.intervalStart_le_intervalEnd e
      have hsum := hfeas.sum_integral_Ico_le hle
      have hterm : ∀ j : Fin n,
          (if ord.IsActiveInterval j e then ord.intervalEnergyAtEvent sched j (ord.intervalEvent e)
           else 0) ≤ ∫ τ in Set.Ico (ord.intervalStart sched e) (ord.intervalEnd sched e),
            sched.p j τ := fun j ↦ by
        split_ifs with hact
        · rw [ord.intervalEnergyAtEvent_intervalEvent sched j e]
          simp [CEventOrder.intervalEnergy_def, (CEventOrder.isActiveInterval_iff ord j e).mp hact]
        · refine MeasureTheory.setIntegral_nonneg measurableSet_Ico fun τ _ ↦ ?_
          by_cases hwin : sched.S j ≤ τ ∧ τ < sched.C j
          · exact (hw.pMin_nonneg j).trans (hfeas.active_bounds hwin).1
          · simp only [not_and, not_lt] at hwin
            have hout : τ < sched.S j ∨ sched.C j ≤ τ :=
              if hlt : τ < sched.S j then Or.inl hlt else Or.inr (hwin (not_lt.mp hlt))
            exact (hfeas.inactive_zero hout).ge
      calc (∑ j : Fin n,
            if ord.IsActiveInterval j e then ord.intervalEnergyAtEvent sched j (ord.intervalEvent e)
            else 0)
          ≤ ∑ j : Fin n,
              ∫ τ in Set.Ico (ord.intervalStart sched e) (ord.intervalEnd sched e), sched.p j τ :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ ≤ inst.P * (ord.intervalEnd sched e - ord.intervalStart sched e) := hsum
        _ = inst.P * (vars.t (ord.intervalNextEvent e) - vars.t (ord.intervalEvent e)) +
              vars.sCap (ord.intervalEvent e) := by
            simp [vars, CEventOrder.intervalStart_def, CEventOrder.intervalEnd_def]
  refine ⟨vars, hlp, hz, ?_⟩
  rw [inst.fixedOrderLPObjective_eq_eventObj_of_hasZeroSlack L_B L_R hz]
  exact inst.eventObj_eventTime sched

/-- Slack-assisted LP feasibility (Section 6.1): for any timing-compatible event vector `t`
satisfying `0 ≤ t`, release dates, deadlines, and `ord`-monotonicity, choosing sufficiently large
nonnegative slacks extends `t` to a feasible fixed-order LP assignment. -/
theorem CECSPInstance.exists_isFixedOrderLPFeasible_of_timing
    (hw : inst.IsWellFormed) {t : Fin (2 * n) → ℝ} (ht0 : ∀ i, 0 ≤ t i)
    (hstep : ∀ e : Fin (2 * n - 1), t (ord.intervalEvent e) ≤ t (ord.intervalNextEvent e))
    (hr : ∀ j, inst.r j ≤ t (startEvent j)) (hd : ∀ j, t (compEvent j) ≤ inst.d j) :
    ∃ vars : FixedOrderLPAssignment n, vars.t = t ∧ inst.IsFixedOrderLPFeasible ord vars := by
  let p : Fin n → Fin (2 * n) → ℝ := fun j i ↦
    if i = startEvent j then inst.E j else 0
  let sMin : Fin n → Fin (2 * n) → ℝ := fun j i ↦
    if h : (ord.posOf i).val + 1 < 2 * n then
      max 0 (inst.pMin j * (t (ord.eventAt ⟨(ord.posOf i).val + 1, h⟩) - t i) - p j i)
    else 0
  let sMax : Fin n → Fin (2 * n) → ℝ := fun j i ↦ max 0 (p j i)
  let sCap : Fin (2 * n) → ℝ := fun i ↦ max 0 (∑ j : Fin n, p j i)
  let vars : FixedOrderLPAssignment n :=
    { t := t, p := p, sMin := sMin, sMax := sMax, sCap := sCap }
  refine ⟨vars, rfl, ht0, ?_, ?_, fun _ _ _ ↦ le_max_left _ _,
    fun _ ↦ le_max_left _ _, hstep, hr, hd, ?_, ?_, ?_, ?_⟩
  · intro j e _
    dsimp [vars, p]
    split_ifs
    · exact hw.E_nonneg j
    · exact le_rfl
  · intro j e _
    dsimp [vars, sMin]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · intro j
    have he_lt : (ord.posOf (startEvent j)).val < 2 * n - 1 := by
      have hlt := ord.posOf_start_lt_comp j
      have hbc : (ord.posOf (compEvent j)).val < 2 * n := (ord.posOf (compEvent j)).isLt
      change (ord.posOf (startEvent j)).val < (ord.posOf (compEvent j)).val at hlt
      omega
    let e₀ : Fin (2 * n - 1) := ⟨(ord.posOf (startEvent j)).val, he_lt⟩
    have he₀_ev : ord.intervalEvent e₀ = startEvent j := by
      apply ord.posOf_injective; simp [e₀]
    have he₀_act : ord.IsActiveInterval j e₀ := by
      rw [CEventOrder.isActiveInterval_iff]
      refine ⟨by simp [e₀], ?_⟩
      change (ord.posOf (startEvent j)).val < (ord.posOf (compEvent j)).val
      exact ord.posOf_start_lt_comp j
    rw [Finset.sum_eq_single e₀]
    · split_ifs
      simp [vars, p, he₀_ev]
    · intro e _ hne
      have hnev : ord.intervalEvent e ≠ startEvent j := by
        intro heq
        apply hne
        ext
        have hpos := congrArg (fun x ↦ (ord.posOf x).val) heq
        simp only [CEventOrder.posOf_intervalEvent] at hpos
        exact hpos
      simp [vars, p, hnev]
    · intro hnot
      exact absurd (Finset.mem_univ e₀) hnot
  · intro j e _
    have h1 : inst.pMin j * (t (ord.intervalNextEvent e) - t (ord.intervalEvent e)) -
        p j (ord.intervalEvent e) ≤ sMin j (ord.intervalEvent e) := by
      dsimp [sMin]
      split_ifs with hlt
      · simp [CEventOrder.intervalNextEvent_def]
      · exfalso; apply hlt; simp; omega
    dsimp [vars]
    linarith
  · intro j e _
    have hdt : 0 ≤ inst.pMax j * (t (ord.intervalNextEvent e) - t (ord.intervalEvent e)) :=
      mul_nonneg (hw.pMax_nonneg j) (sub_nonneg.mpr (hstep e))
    have h2 : p j (ord.intervalEvent e) ≤ sMax j (ord.intervalEvent e) := le_max_right _ _
    dsimp [vars]
    linarith
  · intro e
    have hdt : 0 ≤ inst.P * (t (ord.intervalNextEvent e) - t (ord.intervalEvent e)) :=
      mul_nonneg hw.P_nonneg (sub_nonneg.mpr (hstep e))
    have hsum : (∑ j : Fin n, if ord.IsActiveInterval j e then p j (ord.intervalEvent e) else 0) ≤
        ∑ j : Fin n, p j (ord.intervalEvent e) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs
      · exact le_rfl
      · dsimp [p]; split_ifs <;> [exact hw.E_nonneg j; exact le_rfl]
    have h2 : (∑ j : Fin n, p j (ord.intervalEvent e)) ≤ sCap (ord.intervalEvent e) :=
      le_max_right _ _
    dsimp [vars]
    linarith

end FixedOrderLP

/-! ### Neighborhood operators on event orders (Section 6.2) -/

section NeighborhoodOperators

variable {n : ℕ}

/-- Neighborhood operator 1 (Section 6.2): swap two adjacent events at positions `e` and `e + 1`,
provided they do not form a job's `(startEvent j, compEvent j)` pair. -/
def CEventOrder.swapAdjacent (ord : CEventOrder n) (e : Fin (2 * n - 1))
    (hne : ¬ ∃ j : Fin n, ord.intervalEvent e = startEvent j ∧
      ord.intervalNextEvent e = compEvent j) : CEventOrder n where
  toPos := ord.toPos.trans (Equiv.swap ⟨e.val, by omega⟩ ⟨e.val + 1, by omega⟩)
  start_lt_comp j := by
    let p₁ : Fin (2 * n) := ⟨e.val, by omega⟩
    let p₂ : Fin (2 * n) := ⟨e.val + 1, by omega⟩
    have hlt := ord.start_lt_comp j
    change ord.posOf (startEvent j) < ord.posOf (compEvent j) at hlt
    by_cases h1 : ord.posOf (startEvent j) = p₁
    · by_cases h2 : ord.posOf (compEvent j) = p₂
      · exfalso
        apply hne
        refine ⟨j, ?_, ?_⟩
        · apply ord.posOf_injective; simp [p₁, h1]
        · apply ord.posOf_injective; simp [p₂, h2]
      · change Equiv.swap p₁ p₂ (ord.posOf (startEvent j)) <
          Equiv.swap p₁ p₂ (ord.posOf (compEvent j))
        rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by
          intro heq; rw [h1, heq] at hlt; exact lt_irrefl _ hlt) h2]
        have hgt : p₂ < ord.posOf (compEvent j) := by
          change p₂.val < (ord.posOf (compEvent j)).val
          have hltv : p₁.val < (ord.posOf (compEvent j)).val := h1 ▸ hlt
          have hnev : (ord.posOf (compEvent j)).val ≠ p₂.val := fun hv ↦ h2 (Fin.ext hv)
          simp only [p₁, p₂] at hltv hnev ⊢
          omega
        exact hgt
    · by_cases h2 : ord.posOf (compEvent j) = p₂
      · change Equiv.swap p₁ p₂ (ord.posOf (startEvent j)) <
          Equiv.swap p₁ p₂ (ord.posOf (compEvent j))
        rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 (by
          intro heq; rw [heq, h2] at hlt; exact lt_irrefl _ hlt)]
        have hlt1 : ord.posOf (startEvent j) < p₁ := by
          change (ord.posOf (startEvent j)).val < p₁.val
          have hltv : (ord.posOf (startEvent j)).val < p₂.val := h2 ▸ hlt
          have hnev : (ord.posOf (startEvent j)).val ≠ p₁.val := fun hv ↦ h1 (Fin.ext hv)
          simp only [p₁, p₂] at hltv hnev ⊢
          omega
        exact hlt1
      · change Equiv.swap p₁ p₂ (ord.posOf (startEvent j)) <
          Equiv.swap p₁ p₂ (ord.posOf (compEvent j))
        by_cases hs2 : ord.posOf (startEvent j) = p₂
        · rw [hs2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by
            intro heq; rw [hs2, heq] at hlt; simp [p₁, p₂] at hlt) h2]
          have hgt : p₂ < ord.posOf (compEvent j) := hs2 ▸ hlt
          exact lt_trans (by simp [p₁, p₂]) hgt
        · rw [Equiv.swap_apply_of_ne_of_ne h1 hs2]
          by_cases hc1 : ord.posOf (compEvent j) = p₁
          · rw [hc1, Equiv.swap_apply_left]
            have hlt1 : ord.posOf (startEvent j) < p₁ := hc1 ▸ hlt
            exact lt_trans hlt1 (by simp [p₁, p₂])
          · rw [Equiv.swap_apply_of_ne_of_ne hc1 h2]
            exact hlt

lemma CEventOrder.posOf_swapAdjacent (ord : CEventOrder n) (e : Fin (2 * n - 1))
    (hne : ¬ ∃ j : Fin n, ord.intervalEvent e = startEvent j ∧
      ord.intervalNextEvent e = compEvent j) (i : Fin (2 * n)) :
    (ord.swapAdjacent e hne).posOf i =
      Equiv.swap ⟨e.val, by omega⟩ ⟨e.val + 1, by omega⟩ (ord.posOf i) := rfl

/-- Adjacent swap preserves `RespectsPrecedence prec` whenever the swapped pair is not constrained
by `prec`. -/
theorem CEventOrder.respectsPrecedence_swapAdjacent (ord : CEventOrder n)
    {prec : Fin (2 * n) → Fin (2 * n) → Prop} (hresp : ord.RespectsPrecedence prec)
    (e : Fin (2 * n - 1))
    (hne : ¬ ∃ j : Fin n, ord.intervalEvent e = startEvent j ∧
      ord.intervalNextEvent e = compEvent j)
    (hnprec : ¬ prec (ord.intervalEvent e) (ord.intervalNextEvent e)) :
    (ord.swapAdjacent e hne).RespectsPrecedence prec := by
  intro i i' hprec
  have hlt := hresp i i' hprec
  rw [CEventOrder.posOf_swapAdjacent, CEventOrder.posOf_swapAdjacent]
  let p₁ : Fin (2 * n) := ⟨e.val, by omega⟩
  let p₂ : Fin (2 * n) := ⟨e.val + 1, by omega⟩
  by_cases h1 : ord.posOf i = p₁
  · by_cases h2 : ord.posOf i' = p₂
    · exfalso
      apply hnprec
      have hi : ord.intervalEvent e = i := by apply ord.posOf_injective; simp [p₁, h1]
      have hi' : ord.intervalNextEvent e = i' := by apply ord.posOf_injective; simp [p₂, h2]
      rwa [hi, hi']
    · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by
        intro heq; rw [h1, heq] at hlt; exact lt_irrefl _ hlt) h2]
      change p₂.val < (ord.posOf i').val
      have hltv : p₁.val < (ord.posOf i').val := h1 ▸ hlt
      have hnev : (ord.posOf i').val ≠ p₂.val := fun hv ↦ h2 (Fin.ext hv)
      simp only [p₁, p₂] at hltv hnev ⊢; omega
  · by_cases h2 : ord.posOf i' = p₂
    · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 (by
        intro heq; rw [heq, h2] at hlt; exact lt_irrefl _ hlt)]
      change (ord.posOf i).val < p₁.val
      have hltv : (ord.posOf i).val < p₂.val := h2 ▸ hlt
      have hnev : (ord.posOf i).val ≠ p₁.val := fun hv ↦ h1 (Fin.ext hv)
      simp only [p₁, p₂] at hltv hnev ⊢; omega
    · by_cases hs2 : ord.posOf i = p₂
      · rw [hs2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by
          intro heq; rw [hs2, heq] at hlt; simp [p₂] at hlt) h2]
        exact lt_trans (by simp [p₂]) (hs2 ▸ hlt)
      · rw [Equiv.swap_apply_of_ne_of_ne h1 hs2]
        by_cases hc1 : ord.posOf i' = p₁
        · rw [hc1, Equiv.swap_apply_left]
          exact lt_trans (hc1 ▸ hlt) (by simp [p₁])
        · rw [Equiv.swap_apply_of_ne_of_ne hc1 h2]
          exact hlt

/-- Position permutation moving index `src` to `dst` and shifting intermediate positions by `±1`. -/
def movePosFun (m : ℕ) (src dst k : Fin m) : Fin m :=
  if k = src then dst
  else if src < k ∧ k ≤ dst then ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
  else if h : dst ≤ k ∧ k < src then
    ⟨k.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ h.2) src.isLt⟩
  else k

lemma movePosFun_left_inv (m : ℕ) (src dst k : Fin m) :
    movePosFun m dst src (movePosFun m src dst k) = k := by
  have := src.isLt
  have := dst.isLt
  have := k.isLt
  ext
  dsimp [movePosFun]
  split_ifs <;> simp_all <;> simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at * <;> omega

/-- Equivalence on `Fin m` moving position `src` to `dst` while preserving relative order of all
other positions. -/
def movePosPerm (m : ℕ) (src dst : Fin m) : Fin m ≃ Fin m where
  toFun := movePosFun m src dst
  invFun := movePosFun m dst src
  left_inv := movePosFun_left_inv m src dst
  right_inv := movePosFun_left_inv m dst src

lemma movePosPerm_apply (m : ℕ) (src dst k : Fin m) :
    movePosPerm m src dst k = movePosFun m src dst k := rfl

@[simp]
lemma movePosPerm_apply_self (m : ℕ) (src dst : Fin m) :
    movePosPerm m src dst src = dst := by
  rw [movePosPerm_apply]
  simp [movePosFun]

lemma movePosPerm_strictMono_of_ne {m : ℕ} (src dst a b : Fin m) (ha : a ≠ src) (hb : b ≠ src)
    (hlt : a < b) : movePosPerm m src dst a < movePosPerm m src dst b := by
  change (movePosFun m src dst a).val < (movePosFun m src dst b).val
  have := src.isLt; have := dst.isLt; have := a.isLt; have := b.isLt
  dsimp [movePosFun]
  split_ifs <;> simp_all <;> omega

lemma movePosPerm_lt_of_lt_of_ne {m : ℕ} (src dst b : Fin m) (hb : b ≠ src) (hlt : dst < b) :
    dst < movePosPerm m src dst b := by
  change dst.val < (movePosFun m src dst b).val
  have := src.isLt; have := dst.isLt; have := b.isLt
  dsimp [movePosFun]
  split_ifs <;> simp_all ; omega

lemma movePosPerm_lt_of_lt_of_ne' {m : ℕ} (src dst a : Fin m) (ha : a ≠ src) (hlt : a < dst) :
    movePosPerm m src dst a < dst := by
  change (movePosFun m src dst a).val < dst.val
  have := src.isLt; have := dst.isLt; have := a.isLt
  dsimp [movePosFun]
  split_ifs <;> simp_all <;> omega

/-- Neighborhood operator 2 (Section 6.2): move the event at position `src` to `dst` within its
precedence-feasible range, shifting intermediate events accordingly. -/
def CEventOrder.moveEvent (ord : CEventOrder n) (src dst : Fin (2 * n))
    (hvalid : ∀ j : Fin n,
      (ord.eventAt src = startEvent j → dst < ord.posOf (compEvent j)) ∧
      (ord.eventAt src = compEvent j → ord.posOf (startEvent j) < dst)) : CEventOrder n where
  toPos := ord.toPos.trans (movePosPerm (2 * n) src dst)
  start_lt_comp j := by
    change movePosPerm (2 * n) src dst (ord.posOf (startEvent j)) <
      movePosPerm (2 * n) src dst (ord.posOf (compEvent j))
    by_cases hs : ord.posOf (startEvent j) = src
    · have hev : ord.eventAt src = startEvent j := by rw [← hs, ord.eventAt_posOf]
      have hc_ne : ord.posOf (compEvent j) ≠ src := by
        intro hc
        exact (ord.posOf_start_lt_comp j).ne (hs.trans hc.symm)
      rw [hs, movePosPerm_apply_self]
      exact movePosPerm_lt_of_lt_of_ne src dst _ hc_ne ((hvalid j).1 hev)
    · by_cases hc : ord.posOf (compEvent j) = src
      · have hev : ord.eventAt src = compEvent j := by rw [← hc, ord.eventAt_posOf]
        rw [hc, movePosPerm_apply_self]
        exact movePosPerm_lt_of_lt_of_ne' src dst _ hs ((hvalid j).2 hev)
      · exact movePosPerm_strictMono_of_ne src dst _ _ hs hc (ord.posOf_start_lt_comp j)

lemma CEventOrder.posOf_moveEvent (ord : CEventOrder n) (src dst : Fin (2 * n))
    {hvalid : ∀ j : Fin n,
      (ord.eventAt src = startEvent j → dst < ord.posOf (compEvent j)) ∧
      (ord.eventAt src = compEvent j → ord.posOf (startEvent j) < dst)}
    (i : Fin (2 * n)) :
    (ord.moveEvent src dst hvalid).posOf i = movePosPerm (2 * n) src dst (ord.posOf i) := rfl

/-- Moving a single event to `dst` preserves `RespectsPrecedence prec` whenever `dst` lies strictly
after all predecessors and strictly before all successors of `ord.eventAt src`. -/
theorem CEventOrder.respectsPrecedence_moveEvent (ord : CEventOrder n)
    {prec : Fin (2 * n) → Fin (2 * n) → Prop} (hresp : ord.RespectsPrecedence prec)
    (hirrefl : ∀ i, ¬ prec i i) (src dst : Fin (2 * n))
    (hvalid : ∀ j : Fin n,
      (ord.eventAt src = startEvent j → dst < ord.posOf (compEvent j)) ∧
      (ord.eventAt src = compEvent j → ord.posOf (startEvent j) < dst))
    (hsucc : ∀ i' : Fin (2 * n), prec (ord.eventAt src) i' → dst < ord.posOf i')
    (hpred : ∀ i' : Fin (2 * n), prec i' (ord.eventAt src) → ord.posOf i' < dst) :
    (ord.moveEvent src dst hvalid).RespectsPrecedence prec := by
  intro i i' hprec
  rw [CEventOrder.posOf_moveEvent, CEventOrder.posOf_moveEvent]
  by_cases hi : ord.posOf i = src
  · have hev : ord.eventAt src = i := by rw [← hi, ord.eventAt_posOf]
    have hi'_ne : ord.posOf i' ≠ src := by
      intro hi'
      have heq : i = i' := ord.posOf_injective (hi.trans hi'.symm)
      subst heq; exact hirrefl i hprec
    rw [hi, movePosPerm_apply_self]
    exact movePosPerm_lt_of_lt_of_ne src dst _ hi'_ne (hsucc i' (hev.symm ▸ hprec))
  · by_cases hi' : ord.posOf i' = src
    · have hev : ord.eventAt src = i' := by rw [← hi', ord.eventAt_posOf]
      rw [hi', movePosPerm_apply_self]
      exact movePosPerm_lt_of_lt_of_ne' src dst _ hi (hpred i (hev.symm ▸ hprec))
    · exact movePosPerm_strictMono_of_ne src dst _ _ hi hi' (hresp i i' hprec)

lemma moveJob_left_valid (ord : CEventOrder n) (j : Fin n) (dstS : Fin (2 * n))
    (hdir : dstS ≤ ord.posOf (startEvent j)) (k : Fin n) :
    (ord.eventAt (ord.posOf (startEvent j)) = startEvent k → dstS < ord.posOf (compEvent k)) ∧
      (ord.eventAt (ord.posOf (startEvent j)) = compEvent k →
        ord.posOf (startEvent k) < dstS) :=
  ⟨fun hk ↦ by
    rw [ord.eventAt_posOf] at hk
    have hjk : k = j := by
      have hv := congrArg Fin.val hk; simp at hv; exact Fin.ext (by omega)
    subst hjk
    exact lt_of_le_of_lt hdir (ord.posOf_start_lt_comp k),
   fun hk ↦ by
    rw [ord.eventAt_posOf] at hk
    exact absurd hk (startEvent_ne_compEvent j k)⟩

lemma moveJob_right_valid (ord : CEventOrder n) (j : Fin n) (dstS dstC : Fin (2 * n))
    (hlt : dstS < dstC) (hdir : ¬ dstS ≤ ord.posOf (startEvent j)) (k : Fin n) :
    (ord.eventAt (ord.posOf (compEvent j)) = startEvent k → dstC < ord.posOf (compEvent k)) ∧
      (ord.eventAt (ord.posOf (compEvent j)) = compEvent k →
        ord.posOf (startEvent k) < dstC) :=
  ⟨fun hk ↦ by
    rw [ord.eventAt_posOf] at hk
    exact absurd hk (compEvent_ne_startEvent j k),
   fun hk ↦ by
    rw [ord.eventAt_posOf] at hk
    have hjk : k = j := by
      have hv := congrArg Fin.val hk; simp at hv; exact Fin.ext (by omega)
    subst hjk
    exact lt_trans (not_le.mp hdir) hlt⟩

/-- Neighborhood operator 3 (Section 6.2): move both events `(startEvent j, compEvent j)` of job `j`
simultaneously to `(dstS, dstC)` with `dstS < dstC`. -/
def CEventOrder.moveJob (ord : CEventOrder n) (j : Fin n) (dstS dstC : Fin (2 * n))
    (hlt : dstS < dstC) : CEventOrder n :=
  if hdir : dstS ≤ ord.posOf (startEvent j) then
    let ord₁ := ord.moveEvent (ord.posOf (startEvent j)) dstS (moveJob_left_valid ord j dstS hdir)
    ord₁.moveEvent (ord₁.posOf (compEvent j)) dstC fun k ↦
      ⟨fun hk ↦ by
        rw [ord₁.eventAt_posOf] at hk
        exact absurd hk (compEvent_ne_startEvent j k),
       fun hk ↦ by
        rw [ord₁.eventAt_posOf] at hk
        have hjk : k = j := by
          have hv := congrArg Fin.val hk; simp at hv; exact Fin.ext (by omega)
        subst hjk
        have hposS : ord₁.posOf (startEvent k) = dstS := by
          simp [ord₁, CEventOrder.posOf_moveEvent]
        rwa [hposS]⟩
  else
    let ord₁ :=
      ord.moveEvent (ord.posOf (compEvent j)) dstC (moveJob_right_valid ord j dstS dstC hlt hdir)
    ord₁.moveEvent (ord₁.posOf (startEvent j)) dstS fun k ↦
      ⟨fun hk ↦ by
        rw [ord₁.eventAt_posOf] at hk
        have hjk : k = j := by
          have hv := congrArg Fin.val hk; simp at hv; exact Fin.ext (by omega)
        subst hjk
        have hposC : ord₁.posOf (compEvent k) = dstC := by
          simp [ord₁, CEventOrder.posOf_moveEvent]
        rwa [hposC],
       fun hk ↦ by
        rw [ord₁.eventAt_posOf] at hk
        exact absurd hk (startEvent_ne_compEvent j k)⟩

@[simp]
lemma CEventOrder.posOf_moveJob_startEvent (ord : CEventOrder n) (j : Fin n)
    (dstS dstC : Fin (2 * n)) (hlt : dstS < dstC) :
    (ord.moveJob j dstS dstC hlt).posOf (startEvent j) = dstS := by
  dsimp [CEventOrder.moveJob]
  split_ifs with hdir
  · rw [CEventOrder.posOf_moveEvent]
    let ord₁ := ord.moveEvent (ord.posOf (startEvent j)) dstS (moveJob_left_valid ord j dstS hdir)
    have hposS : ord₁.posOf (startEvent j) = dstS := by
      simp [ord₁, CEventOrder.posOf_moveEvent]
    have hSC : dstS < ord₁.posOf (compEvent j) := by
      rw [← hposS]
      exact ord₁.start_lt_comp j
    have hne : dstS ≠ ord₁.posOf (compEvent j) := ne_of_lt hSC
    change movePosPerm (2 * n) (ord₁.posOf (compEvent j)) dstC (ord₁.posOf (startEvent j)) = dstS
    rw [hposS, movePosPerm_apply]
    simp [movePosFun, hne, not_lt_of_gt hSC, not_le_of_gt hlt]
  · simp [CEventOrder.posOf_moveEvent]

@[simp]
lemma CEventOrder.posOf_moveJob_compEvent (ord : CEventOrder n) (j : Fin n)
    (dstS dstC : Fin (2 * n)) (hlt : dstS < dstC) :
    (ord.moveJob j dstS dstC hlt).posOf (compEvent j) = dstC := by
  dsimp [CEventOrder.moveJob]
  split_ifs with hdir
  · simp [CEventOrder.posOf_moveEvent]
  · rw [CEventOrder.posOf_moveEvent]
    let ord₁ :=
      ord.moveEvent (ord.posOf (compEvent j)) dstC (moveJob_right_valid ord j dstS dstC hlt hdir)
    have hposC : ord₁.posOf (compEvent j) = dstC := by
      simp [ord₁, CEventOrder.posOf_moveEvent]
    have hSC : ord₁.posOf (startEvent j) < dstC := by
      rw [← hposC]
      exact ord₁.start_lt_comp j
    have hne : dstC ≠ ord₁.posOf (startEvent j) := ne_of_gt hSC
    change movePosPerm (2 * n) (ord₁.posOf (startEvent j)) dstS (ord₁.posOf (compEvent j)) = dstC
    rw [hposC, movePosPerm_apply]
    simp [movePosFun, hne, not_le_of_gt hlt, not_lt_of_gt hSC]

end NeighborhoodOperators

/-! ### Simulated annealing cooling and Algorithm 1 invariant (Section 6 & 8.1) -/

section SimulatedAnnealing

/-- Parameter configuration for the simulated annealing hybrid local search (Table 3). -/
@[ext]
structure SAParams where
  /-- Initial temperature `T_{init}`. -/
  tInit : ℝ
  /-- Temperature update period `\alpha_{period}`. -/
  alphaPeriod : ℕ
  /-- Multiplicative cooling factor `\alpha`. -/
  alpha : ℝ
  /-- Penalty weight `L^B` for lower/upper rate bound slack variables. -/
  penaltyBound : ℝ
  /-- Penalty weight `L^R` for shared resource capacity slack variables. -/
  penaltyResource : ℝ
  /-- Selection probability `p_s` of the adjacent-swap operator. -/
  pSwap : ℝ
  /-- Selection probability `p_m` of the single-event move operator. -/
  pSingleMove : ℝ
  /-- Selection probability `p_p` of the paired job-event move operator. -/
  pPairedMove : ℝ

/-- Parameter settings reported in Table 3 for `n` jobs. -/
noncomputable def paperSAParams (n : ℕ) : SAParams where
  tInit := n
  alphaPeriod := (2 * n - 1) * 4
  alpha := 95 / 100
  penaltyBound := 5
  penaltyResource := 5
  pSwap := 75 / 100
  pSingleMove := 15 / 100
  pPairedMove := 10 / 100

theorem paperSAParams_prob_sum (n : ℕ) :
    (paperSAParams n).pSwap + (paperSAParams n).pSingleMove +
      (paperSAParams n).pPairedMove = 1 := by
  dsimp [paperSAParams]
  norm_num

/-- Temperature `T` after `iter` iterations under periodic geometric cooling every `alphaPeriod`
iterations (`if iter % alphaPeriod = 0 then T * alpha else T`). -/
def SAParams.temperatureAt (params : SAParams) : ℕ → ℝ
  | 0 => params.tInit
  | iter + 1 =>
      if (iter + 1) % params.alphaPeriod = 0 then
        params.temperatureAt iter * params.alpha
      else
        params.temperatureAt iter

/-- Closed-form expression `T_{init} * \alpha^{\lfloor iter / \alpha_{period} \rfloor}` for the
temperature schedule. -/
theorem SAParams.temperatureAt_eq_pow (params : SAParams) (iter : ℕ) :
    params.temperatureAt iter = params.tInit * params.alpha ^ (iter / params.alphaPeriod) := by
  induction iter with
  | zero => simp [SAParams.temperatureAt, Nat.zero_div]
  | succ k ih =>
      simp only [SAParams.temperatureAt, ih, Nat.succ_div, Nat.dvd_iff_mod_eq_zero]
      split_ifs with hmod
      · rw [pow_succ, mul_assoc]
      · simp

theorem SAParams.temperatureAt_pos (params : SAParams) (ht : 0 < params.tInit)
    (ha : 0 < params.alpha) (iter : ℕ) : 0 < params.temperatureAt iter := by
  induction iter with
  | zero => exact ht
  | succ k ih =>
      simp only [SAParams.temperatureAt]
      split_ifs
      · exact mul_pos ih ha
      · exact ih

/-- Search state of Algorithm 1: current event order and LP score,
best-seen event order and score, and current temperature. -/
@[ext]
structure HybridLSState (n : ℕ) where
  /-- Current event order `\mathcal{E}`. -/
  currOrder : CEventOrder n
  /-- LP score of `currOrder`. -/
  currScore : ℝ
  /-- Best event order `\mathcal{E}_{best}` seen so far. -/
  bestOrder : CEventOrder n
  /-- Best score `best\_score` seen so far. -/
  bestScore : ℝ
  /-- Current simulated annealing temperature `T`. -/
  temp : ℝ

/-- One iteration of Algorithm 1 given candidate `(candOrder, candScore)` and acceptance decision
`accept`. -/
noncomputable def HybridLSState.step {n : ℕ} (params : SAParams) (iter : ℕ) (st : HybridLSState n)
    (candOrder : CEventOrder n) (candScore : ℝ) (accept : Bool) : HybridLSState n :=
  let nextCurrOrder := if accept then candOrder else st.currOrder
  let nextCurrScore := if accept then candScore else st.currScore
  let improved := accept ∧ candScore < st.bestScore
  let nextBestOrder := if improved then candOrder else st.bestOrder
  let nextBestScore := if improved then candScore else st.bestScore
  let nextTemp := if (iter + 1) % params.alphaPeriod = 0 then st.temp * params.alpha else st.temp
  { currOrder := nextCurrOrder
    currScore := nextCurrScore
    bestOrder := nextBestOrder
    bestScore := nextBestScore
    temp := nextTemp }

theorem HybridLSState.bestScore_step_le {n : ℕ} (params : SAParams) (iter : ℕ)
    (st : HybridLSState n) (candOrder : CEventOrder n) (candScore : ℝ) (accept : Bool) :
    (st.step params iter candOrder candScore accept).bestScore ≤ st.bestScore := by
  dsimp [HybridLSState.step]
  split_ifs with h
  · exact h.2.le
  · exact le_rfl

/-- Running Algorithm 1 for `k` steps with candidate oracle `(candOrder iter, candScore iter,
accept iter)` preserves `bestScore ≤ initial bestScore`. -/
noncomputable def HybridLSState.run {n : ℕ} (params : SAParams)
    (oracle : ℕ → CEventOrder n × ℝ × Bool) : ℕ → HybridLSState n → HybridLSState n
  | 0, st => st
  | k + 1, st =>
      let st' := HybridLSState.run params oracle k st
      let stepData := oracle k
      st'.step params k stepData.1 stepData.2.1 stepData.2.2

theorem HybridLSState.bestScore_run_le {n : ℕ} (params : SAParams)
    (oracle : ℕ → CEventOrder n × ℝ × Bool) (k : ℕ) (st : HybridLSState n) :
    (HybridLSState.run params oracle k st).bestScore ≤ st.bestScore := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      exact (HybridLSState.bestScore_step_le params k _ _ _ _).trans ih

end SimulatedAnnealing

/-! ### Non-vacuity witness on the 3-job benchmark instance -/

section Witnesses

/-- Concrete verification on `exampleInstance`: implicit precedences hold along `exampleOrder`,
an adjacent swap produces a valid distinct neighbor order, and the optimal schedule corresponds to
a zero-slack fixed-order LP solution of objective `163 / 6`. -/
theorem exists_exampleInstance_hybridLS_witness :
    exampleOrder.RespectsPrecedence exampleInstance.IsImplicitPrecedence ∧
    (∃ (e : Fin 5) (hne : ¬ ∃ j : Fin 3,
        exampleOrder.intervalEvent e = startEvent j ∧
        exampleOrder.intervalNextEvent e = compEvent j),
      exampleOrder.swapAdjacent e hne ≠ exampleOrder) ∧
    (∃ vars : FixedOrderLPAssignment 3,
      exampleInstance.IsFixedOrderLPFeasible exampleOrder vars ∧
      vars.HasZeroSlack exampleOrder ∧
      exampleInstance.fixedOrderLPObjective exampleOrder 5 5 vars = 163 / 6) := by
  have hE : ∀ j : Fin 3, 0 < exampleInstance.E j := fun j ↦ by
    rw [exampleInstance_def]
    fin_cases j <;> norm_num
  have hpMax : ∀ j : Fin 3, 0 < exampleInstance.pMax j := fun j ↦ by
    rw [exampleInstance_def]
    fin_cases j <;> norm_num
  have htime : exampleSchedule.eventTime = ![0, 8 / 3, 3 / 2, 2, 5 / 2, 7 / 2] :=
    CEventOrder.scheduleOfIntervalEnergies_eventTime _ _ _
  have hfol : exampleOrder.Follows exampleSchedule := by
    intro e₁ e₂ hle
    have he : ∀ e : Fin 6, exampleOrder.eventAt e = (![0, 2, 3, 4, 1, 5] : Fin 6 → Fin 6) e :=
      fun e ↦ by fin_cases e <;> rfl
    dsimp only
    rw [htime, he e₁, he e₂]
    fin_cases e₁ <;> fin_cases e₂ <;> first | exact absurd hle (by decide) | norm_num
  have hresp := exampleSchedule_isOptimal.1.respectsImplicitPrecedence_of_follows hE hpMax hfol
  have hne0 : ¬ ∃ j : Fin 3,
      exampleOrder.intervalEvent ⟨0, by norm_num⟩ = startEvent j ∧
      exampleOrder.intervalNextEvent ⟨0, by norm_num⟩ = compEvent j := by
    rintro ⟨j, hj1, hj2⟩
    fin_cases j <;> revert hj1 hj2 <;> decide
  have hswap_ne : exampleOrder.swapAdjacent ⟨0, by norm_num⟩ hne0 ≠ exampleOrder := by
    intro heq
    have h0 : (exampleOrder.swapAdjacent ⟨0, by norm_num⟩ hne0).posOf ⟨0, by norm_num⟩ =
        exampleOrder.posOf ⟨0, by norm_num⟩ :=
      congrArg (fun o : CEventOrder 3 ↦ o.posOf ⟨0, by norm_num⟩) heq
    rw [CEventOrder.posOf_swapAdjacent, exampleOrder_posOf] at h0
    simp at h0
  have ht0 : ∀ i : Fin 6, 0 ≤ exampleSchedule.eventTime i := fun i ↦ by
    rw [htime]
    fin_cases i <;> norm_num
  obtain ⟨vars, hlp, hz, hobj⟩ :=
    CECSPInstance.exists_zero_slack_lp_of_isFeasibleSchedule_follows
      exampleInstance_isWellFormed exampleSchedule_isOptimal.1 hfol ht0 5 5
  rw [exampleSchedule_objective] at hobj
  exact ⟨hresp, ⟨⟨0, by norm_num⟩, hne0, hswap_ne⟩, ⟨vars, hlp, hz, hobj⟩⟩

end Witnesses

end Papers.arxiv_2311_16177
