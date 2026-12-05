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
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2311_16177.Problem
public import TauCeti.Combinatorics.Network.AugmentingPath
public import TauCeti.Combinatorics.Network.Flow

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.Network.ShortestAugmentation

/-!
# Maximum-Flow Feasibility Test for Relaxed CECSP

Formalization of Section 7.2 of Roel Brouwer, Marjan van den Akker, and Han
Hoogeveen, *A hybrid local search algorithm for the Continuous Energy-Constrained Scheduling
Problem* (arXiv:2311.16177).

Given a CECSP instance `inst` of `n` jobs, sorting all distinct release times `r_j` and deadlines
`\bar{d}_j` partitions the active scheduling horizon into at most `2n - 1` consecutive breakpoint
intervals `I_e = [t_e^L, t_e^R)`. Dropping lower consumption bounds `P_j^-` reduces CECSP
feasibility to an ordinary `source`-`sink` maximum flow problem on a bipartite job-interval network
with total demand `∑ j, E_j`.

## Main declarations

* `Papers.arxiv_2311_16177.CECSPFlowNode`: four-layer vertex type (`.source`, `.job j`, `.interval
e`,
  `.sink`).
* `Papers.arxiv_2311_16177.CECSPInstance.CanProcessIn`: compatibility predicate
  `r_j ≤ t_e^L ∧ t_e^R ≤ \bar{d}_j`.
* `Papers.arxiv_2311_16177.FlowArc`: directed arcs of the bipartite feasibility network.
* `Papers.arxiv_2311_16177.flowCap`: arc capacities (`E_j`, `(t_e^R - t_e^L) P_j^+`, `(t_e^R -
t_e^L) P`).
* `Papers.arxiv_2311_16177.flowOfRelaxedSchedule`, `Papers.arxiv_2311_16177.scheduleOfFlow`:
bidirectional maps between
  lower-bound-relaxed schedules and flows of value `∑ j, E_j`.
* `Papers.arxiv_2311_16177.CECSPInstance.exists_isRelaxedFeasibleSchedule_iff_exists_flow_val_eq`,
  `Papers.arxiv_2311_16177.CECSPInstance.exists_isRelaxedFeasibleSchedule_iff_max_flow_eq`:
  exact max-flow characterization of relaxed CECSP feasibility.
* `Papers.arxiv_2311_16177.CECSPInstance.not_exists_isFeasibleSchedule_of_max_flow_lt`,
  `CECSPInstance.exists_cut_arrowSum_lt_of_not_exists_isRelaxedFeasibleSchedule`:
  infeasibility certificates from sub-demand maximum flows and minimum cuts.

## Source correspondence

* `\label{sec:flow}` (Section 7.2, lines 498–519): `CECSPFlowNode`, `CanProcessIn`, `FlowArc`,
  `flowCap`, `exists_isRelaxedFeasibleSchedule_iff_exists_flow_val_eq`,
  `exists_isRelaxedFeasibleSchedule_iff_max_flow_eq`,
  `not_exists_isFeasibleSchedule_of_max_flow_lt`, and
  `exists_cut_arrowSum_lt_of_not_exists_isRelaxedFeasibleSchedule`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_16177

open MeasureTheory TauCeti

/-! ### Flow network vertices, compatibility predicate, and arcs -/

section NetworkDefs

/-- Vertices of the bipartite CECSP relaxed feasibility flow network with `n` jobs and `m`
breakpoint intervals. -/
inductive CECSPFlowNode (n m : ℕ) where
  /-- Unique source node supplying job work demands. -/
  | source
  /-- Job node corresponding to job `j : Fin n`. -/
  | job (j : Fin n)
  /-- Breakpoint interval node corresponding to interval `e : Fin m`. -/
  | interval (e : Fin m)
  /-- Unique sink node absorbing interval capacities. -/
  | sink
  deriving DecidableEq, Repr

/-- Canonical equivalence identifying `CECSPFlowNode n m` with a nested sum type. -/
def flowNodeEquivSum (n m : ℕ) : CECSPFlowNode n m ≃ Unit ⊕ Fin n ⊕ Fin m ⊕ Unit where
  toFun v :=
    match v with
    | .source => Sum.inl ()
    | .job j => Sum.inr (Sum.inl j)
    | .interval e => Sum.inr (Sum.inr (Sum.inl e))
    | .sink => Sum.inr (Sum.inr (Sum.inr ()))
  invFun s :=
    match s with
    | Sum.inl () => .source
    | Sum.inr (Sum.inl j) => .job j
    | Sum.inr (Sum.inr (Sum.inl e)) => .interval e
    | Sum.inr (Sum.inr (Sum.inr ())) => .sink
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨⟩ | j | e | ⟨⟩ <;> rfl

instance instFintypeCECSPFlowNode (n m : ℕ) : Fintype (CECSPFlowNode n m) :=
  Fintype.ofEquiv _ (flowNodeEquivSum n m).symm

theorem sum_flowNode {n m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : CECSPFlowNode n m → M) :
    (∑ v : CECSPFlowNode n m, f v) =
      f .source + (∑ j : Fin n, f (.job j)) + (∑ e : Fin m, f (.interval e)) + f .sink := by
  calc ∑ v : CECSPFlowNode n m, f v
      = ∑ s : Unit ⊕ Fin n ⊕ Fin m ⊕ Unit, f ((flowNodeEquivSum n m).symm s) :=
        Fintype.sum_equiv (flowNodeEquivSum n m) f (fun s ↦ f ((flowNodeEquivSum n m).symm s))
          fun v ↦ by cases v <;> rfl
    _ = f .source + ((∑ j : Fin n, f (.job j)) +
          ((∑ e : Fin m, f (.interval e)) + f .sink)) := by
        simp [flowNodeEquivSum, Fintype.sum_sum_type]
    _ = f .source + (∑ j : Fin n, f (.job j)) + (∑ e : Fin m, f (.interval e)) + f .sink := by
        ac_rfl

@[simp]
theorem flowNode_source_ne_sink {n m : ℕ} :
    (CECSPFlowNode.source : CECSPFlowNode n m) ≠ .sink := by
  intro h
  cases h

/-- Compatibility predicate: job `j` can be processed during breakpoint interval `e` if
`[t_e^L, t_e^R) ⊆ [r_j, \bar{d}_j)`. -/
def CECSPInstance.CanProcessIn {n : ℕ} (inst : CECSPInstance n) (j : Fin n)
    (e : Fin inst.breakpointIntervalCount) : Prop :=
  inst.r j ≤ inst.intervalLeft e ∧ inst.intervalRight e ≤ inst.d j

lemma CECSPInstance.canProcessIn_def {n : ℕ} (inst : CECSPInstance n) (j : Fin n)
    (e : Fin inst.breakpointIntervalCount) :
    inst.CanProcessIn j e = (inst.r j ≤ inst.intervalLeft e ∧ inst.intervalRight e ≤ inst.d j) :=
  rfl

@[simp, grind =]
lemma CECSPInstance.canProcessIn_iff {n : ℕ} (inst : CECSPInstance n) (j : Fin n)
    (e : Fin inst.breakpointIntervalCount) :
    inst.CanProcessIn j e ↔ inst.r j ≤ inst.intervalLeft e ∧ inst.intervalRight e ≤ inst.d j :=
  Iff.rfl

theorem CECSPInstance.intervalLength_pos {n : ℕ} (inst : CECSPInstance n)
    (e : Fin inst.breakpointIntervalCount) :
    0 < inst.intervalRight e - inst.intervalLeft e :=
  sub_pos.mpr (inst.intervalLeft_lt_intervalRight e)

theorem CECSPInstance.CanProcessIn.Ico_subset {n : ℕ} {inst : CECSPInstance n}
    {j : Fin n} {e : Fin inst.breakpointIntervalCount} (h : inst.CanProcessIn j e) :
    Set.Ico (inst.intervalLeft e) (inst.intervalRight e) ⊆ Set.Ico (inst.r j) (inst.d j) :=
  fun _ hx ↦ ⟨h.1.trans hx.1, lt_of_lt_of_le hx.2 h.2⟩

/-- Directed arcs of the bipartite relaxed-feasibility flow network for `inst`. -/
inductive FlowArc {n : ℕ} (inst : CECSPInstance n) :
    CECSPFlowNode n inst.breakpointIntervalCount →
    CECSPFlowNode n inst.breakpointIntervalCount → Type where
  /-- Source-to-job arc carrying work assigned to job `j`. -/
  | srcJob (j : Fin n) : FlowArc inst .source (.job j)
  /-- Job-to-interval arc carrying work of job `j` processed during compatible interval `e`. -/
  | jobInt (j : Fin n) (e : Fin inst.breakpointIntervalCount) (h : inst.CanProcessIn j e) :
      FlowArc inst (.job j) (.interval e)
  /-- Interval-to-sink arc carrying total work consumed during interval `e`. -/
  | intSink (e : Fin inst.breakpointIntervalCount) : FlowArc inst (.interval e) .sink

instance instSubsingletonFlowArc {n : ℕ} (inst : CECSPInstance n)
    (u v : CECSPFlowNode n inst.breakpointIntervalCount) : Subsingleton (FlowArc inst u v) :=
  ⟨fun a b ↦ by cases a <;> cases b <;> rfl⟩

noncomputable instance instFintypeFlowArc {n : ℕ} (inst : CECSPInstance n)
    (u v : CECSPFlowNode n inst.breakpointIntervalCount) : Fintype (FlowArc inst u v) := by
  classical
  cases u with
  | source =>
    cases v with
    | job j =>
      exact ⟨{.srcJob j}, fun a ↦ by cases a; exact Finset.mem_singleton_self _⟩
    | _ => exact ⟨∅, fun a ↦ by cases a⟩
  | job j =>
    cases v with
    | interval e =>
      exact if h : inst.CanProcessIn j e then
        ⟨{.jobInt j e h}, fun a ↦ by cases a; exact Finset.mem_singleton_self _⟩
      else
        ⟨∅, fun a ↦ by cases a with | jobInt _ _ ha => exact absurd ha h⟩
    | _ => exact ⟨∅, fun a ↦ by cases a⟩
  | interval e =>
    cases v with
    | sink =>
      exact ⟨{.intSink e}, fun a ↦ by cases a; exact Finset.mem_singleton_self _⟩
    | _ => exact ⟨∅, fun a ↦ by cases a⟩
  | sink => exact ⟨∅, fun a ↦ by cases a⟩

@[simp]
lemma sum_flowArc_source_job {n : ℕ} {inst : CECSPInstance n} {M : Type*} [AddCommMonoid M]
    (j : Fin n) (g : FlowArc inst .source (.job j) → M) :
    (∑ a : FlowArc inst .source (.job j), g a) = g (.srcJob j) :=
  Fintype.sum_eq_single (FlowArc.srcJob j) fun a ha ↦
    absurd (Subsingleton.elim a (FlowArc.srcJob j)) ha

@[simp]
lemma sum_flowArc_interval_sink {n : ℕ} {inst : CECSPInstance n} {M : Type*} [AddCommMonoid M]
    (e : Fin inst.breakpointIntervalCount) (g : FlowArc inst (.interval e) .sink → M) :
    (∑ a : FlowArc inst (.interval e) .sink, g a) = g (.intSink e) :=
  Fintype.sum_eq_single (FlowArc.intSink e) fun a ha ↦
    absurd (Subsingleton.elim a (FlowArc.intSink e)) ha

lemma sum_flowArc_job_interval_of_canProcessIn {n : ℕ} {inst : CECSPInstance n}
    {M : Type*} [AddCommMonoid M] {j : Fin n} {e : Fin inst.breakpointIntervalCount}
    (h : inst.CanProcessIn j e) (g : FlowArc inst (.job j) (.interval e) → M) :
    (∑ a : FlowArc inst (.job j) (.interval e), g a) = g (.jobInt j e h) :=
  Fintype.sum_eq_single (FlowArc.jobInt j e h) fun a ha ↦
    absurd (Subsingleton.elim a (FlowArc.jobInt j e h)) ha

lemma sum_flowArc_job_interval_of_not_canProcessIn {n : ℕ} {inst : CECSPInstance n}
    {M : Type*} [AddCommMonoid M] {j : Fin n} {e : Fin inst.breakpointIntervalCount}
    (h : ¬ inst.CanProcessIn j e) (g : FlowArc inst (.job j) (.interval e) → M) :
    (∑ a : FlowArc inst (.job j) (.interval e), g a) = 0 :=
  Fintype.sum_eq_zero _ fun a ↦ by cases a with | jobInt _ _ ha => exact absurd ha h

@[simp]
lemma sum_flowArc_to_source {n : ℕ} {inst : CECSPInstance n} {M : Type*} [AddCommMonoid M]
    (u : CECSPFlowNode n inst.breakpointIntervalCount) (g : FlowArc inst u .source → M) :
    (∑ a : FlowArc inst u .source, g a) = 0 :=
  Fintype.sum_eq_zero _ fun a ↦ by cases a

@[simp]
lemma sum_flowArc_from_sink {n : ℕ} {inst : CECSPInstance n} {M : Type*} [AddCommMonoid M]
    (v : CECSPFlowNode n inst.breakpointIntervalCount) (g : FlowArc inst .sink v → M) :
    (∑ a : FlowArc inst .sink v, g a) = 0 :=
  Fintype.sum_eq_zero _ fun a ↦ by cases a

@[simp]
lemma sum_flowArc_job_to_job {n : ℕ} {inst : CECSPInstance n} {M : Type*} [AddCommMonoid M]
    (u : CECSPFlowNode n inst.breakpointIntervalCount) (j : Fin n)
    (hns : u ≠ .source) (g : FlowArc inst u (.job j) → M) :
    (∑ a : FlowArc inst u (.job j), g a) = 0 :=
  Fintype.sum_eq_zero _ fun a ↦ by cases a; exact absurd rfl hns

@[simp]
lemma sum_flowArc_from_source_nonjob {n : ℕ} {inst : CECSPInstance n} {M : Type*}
    [AddCommMonoid M] (v : CECSPFlowNode n inst.breakpointIntervalCount)
    (hnj : ∀ j, v ≠ .job j) (g : FlowArc inst .source v → M) :
    (∑ a : FlowArc inst .source v, g a) = 0 :=
  Fintype.sum_eq_zero _ fun a ↦ by cases a with | srcJob j => exact absurd rfl (hnj j)

@[simp]
lemma sum_flowArc_job_out_nonint {n : ℕ} {inst : CECSPInstance n} {M : Type*} [AddCommMonoid M]
    (j : Fin n) (v : CECSPFlowNode n inst.breakpointIntervalCount)
    (hne : ∀ e, v ≠ .interval e) (g : FlowArc inst (.job j) v → M) :
    (∑ a : FlowArc inst (.job j) v, g a) = 0 :=
  Fintype.sum_eq_zero _ fun a ↦ by cases a with | jobInt _ e _ => exact absurd rfl (hne e)

@[simp]
lemma sum_flowArc_in_interval_nonjob {n : ℕ} {inst : CECSPInstance n} {M : Type*} [AddCommMonoid M]
    (u : CECSPFlowNode n inst.breakpointIntervalCount) (e : Fin inst.breakpointIntervalCount)
    (hnj : ∀ j, u ≠ .job j) (g : FlowArc inst u (.interval e) → M) :
    (∑ a : FlowArc inst u (.interval e), g a) = 0 :=
  Fintype.sum_eq_zero _ fun a ↦ by cases a with | jobInt j _ _ => exact absurd rfl (hnj j)

@[simp]
lemma sum_flowArc_from_interval_nonsink {n : ℕ} {inst : CECSPInstance n} {M : Type*}
    [AddCommMonoid M] (e : Fin inst.breakpointIntervalCount)
    (v : CECSPFlowNode n inst.breakpointIntervalCount) (hns : v ≠ .sink)
    (g : FlowArc inst (.interval e) v → M) :
    (∑ a : FlowArc inst (.interval e) v, g a) = 0 :=
  Fintype.sum_eq_zero _ fun a ↦ by cases a; exact absurd rfl hns

@[simp]
lemma sum_flowArc_to_sink_nonint {n : ℕ} {inst : CECSPInstance n} {M : Type*} [AddCommMonoid M]
    (u : CECSPFlowNode n inst.breakpointIntervalCount) (hne : ∀ e, u ≠ .interval e)
    (g : FlowArc inst u .sink → M) :
    (∑ a : FlowArc inst u .sink, g a) = 0 :=
  Fintype.sum_eq_zero _ fun a ↦ by cases a with | intSink e => exact absurd rfl (hne e)

/-- Arc capacities of the feasibility network: `E_j` on `.srcJob j`, `(t_e^R - t_e^L) P_j^+` on
`.jobInt j e h`, and `(t_e^R - t_e^L) P` on `.intSink e`. -/
noncomputable def flowCap {n : ℕ} (inst : CECSPInstance n) : Assignment (FlowArc inst) ℝ :=
  fun _ _ a ↦
    match a with
    | .srcJob j => inst.E j
    | .jobInt j e _ => (inst.intervalRight e - inst.intervalLeft e) * inst.pMax j
    | .intSink e => (inst.intervalRight e - inst.intervalLeft e) * inst.P

@[simp]
lemma flowCap_srcJob {n : ℕ} (inst : CECSPInstance n) (j : Fin n) :
    flowCap inst (.srcJob j) = inst.E j := rfl

@[simp]
lemma flowCap_jobInt {n : ℕ} (inst : CECSPInstance n) (j : Fin n)
    (e : Fin inst.breakpointIntervalCount) (h : inst.CanProcessIn j e) :
    flowCap inst (.jobInt j e h) = (inst.intervalRight e - inst.intervalLeft e) * inst.pMax j :=
  rfl

@[simp]
lemma flowCap_intSink {n : ℕ} (inst : CECSPInstance n) (e : Fin inst.breakpointIntervalCount) :
    flowCap inst (.intSink e) = (inst.intervalRight e - inst.intervalLeft e) * inst.P := rfl

theorem flowCap_nonneg {n : ℕ} {inst : CECSPInstance n}
    (hP : 0 ≤ inst.P) (hE : ∀ j, 0 ≤ inst.E j) (hpMax : ∀ j, 0 ≤ inst.pMax j) :
    0 ≤ flowCap inst := by
  intro u v a
  cases a with
  | srcJob j => exact hE j
  | jobInt j e _ =>
    exact mul_nonneg (sub_pos.mpr (inst.intervalLeft_lt_intervalRight e)).le (hpMax j)
  | intSink e =>
    exact mul_nonneg (sub_pos.mpr (inst.intervalLeft_lt_intervalRight e)).le hP

theorem arrowSum_flowCap_source {n : ℕ} (inst : CECSPInstance n) :
    arrowSum (flowCap inst) {.source} ({.source}ᶜ) = ∑ j : Fin n, inst.E j := by
  rw [arrowSum_def, Finset.sum_singleton]
  have h1 : ∀ v ∈ ({.source}ᶜ : Finset (CECSPFlowNode n inst.breakpointIntervalCount)),
      (∑ a : FlowArc inst .source v, flowCap inst a) =
        ∑ j : Fin n, if v = .job j then inst.E j else 0 := by
    intro v _
    cases v with
    | source => simp
    | job j =>
      rw [sum_flowArc_source_job, flowCap_srcJob, Finset.sum_eq_single j]
      · simp
      · intro j' _ hne
        simp [hne.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    | interval e =>
      rw [sum_flowArc_from_source_nonjob _ (fun j ↦ by intro h; cases h)]
      simp
    | sink =>
      rw [sum_flowArc_from_source_nonjob _ (fun j ↦ by intro h; cases h)]
      simp
  calc ∑ v ∈ ({.source}ᶜ : Finset (CECSPFlowNode n inst.breakpointIntervalCount)),
        ∑ a : FlowArc inst .source v, flowCap inst a
      = ∑ v ∈ ({.source}ᶜ : Finset (CECSPFlowNode n inst.breakpointIntervalCount)),
          ∑ j : Fin n, (if v = .job j then inst.E j else 0) :=
        Finset.sum_congr rfl h1
    _ = ∑ j : Fin n, ∑ v ∈ ({.source}ᶜ : Finset (CECSPFlowNode n inst.breakpointIntervalCount)),
          if v = .job j then inst.E j else 0 := Finset.sum_comm
    _ = ∑ j : Fin n, inst.E j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_ite_eq']
        simp

end NetworkDefs

/-! ### Excess identities and flow-value characterizations -/

section FlowCalculus

variable {n : ℕ} {inst : CECSPInstance n}

private lemma excessAt_source_eq {f : Assignment (FlowArc inst) ℝ} :
    excessAt f .source = -∑ j : Fin n, f (.srcJob j) := by
  rw [excessAt_def, sum_flowNode, sum_flowNode]
  simp

private lemma excessAt_job_eq {f : Assignment (FlowArc inst) ℝ} (j : Fin n) :
    excessAt f (.job j) =
      f (.srcJob j) -
        ∑ e : Fin inst.breakpointIntervalCount,
          ∑ a : FlowArc inst (.job j) (.interval e), f a := by
  rw [excessAt_def, sum_flowNode, sum_flowNode]
  simp

private lemma excessAt_interval_eq {f : Assignment (FlowArc inst) ℝ}
    (e : Fin inst.breakpointIntervalCount) :
    excessAt f (.interval e) =
      (∑ j : Fin n, ∑ a : FlowArc inst (.job j) (.interval e), f a) - f (.intSink e) := by
  rw [excessAt_def, sum_flowNode, sum_flowNode]
  simp

private lemma excessAt_sink_eq {f : Assignment (FlowArc inst) ℝ} :
    excessAt f .sink = ∑ e : Fin inst.breakpointIntervalCount, f (.intSink e) := by
  rw [excessAt_def, sum_flowNode, sum_flowNode]
  simp

theorem flow_val_eq_sum_srcJob (f : Flow (flowCap inst) .source .sink) :
    f.val = ∑ j : Fin n, f.toFun (.srcJob j) := by
  have hs := f.toBoundedFlow.excessAt_source
  rw [excessAt_source_eq] at hs
  linarith

theorem flow_val_le_sum_E (f : Flow (flowCap inst) .source .sink) :
    f.val ≤ ∑ j : Fin n, inst.E j := by
  rw [flow_val_eq_sum_srcJob]
  exact Finset.sum_le_sum fun j _ ↦ f.le_upper (.srcJob j)

theorem flow_srcJob_eq_E_of_val_eq (f : Flow (flowCap inst) .source .sink)
    (hval : f.val = ∑ j : Fin n, inst.E j) (j : Fin n) :
    f.toFun (.srcJob j) = inst.E j := by
  classical
  have hle : ∀ j' ∈ (Finset.univ : Finset (Fin n)), f.toFun (.srcJob j') ≤ inst.E j' :=
    fun j' _ ↦ f.le_upper (.srcJob j')
  have hsum : (∑ j' : Fin n, f.toFun (.srcJob j')) = ∑ j' : Fin n, inst.E j' :=
    (flow_val_eq_sum_srcJob f).symm.trans hval
  have hzero : ∑ j' : Fin n, (inst.E j' - f.toFun (.srcJob j')) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j' hj' ↦ sub_nonneg.mpr (hle j' hj')] at hzero
  linarith [hzero j (Finset.mem_univ j)]

theorem flow_conserve_job (f : Flow (flowCap inst) .source .sink) (j : Fin n) :
    (∑ e : Fin inst.breakpointIntervalCount,
      ∑ a : FlowArc inst (.job j) (.interval e), f.toFun a) = f.toFun (.srcJob j) := by
  have hc := f.conserve (.job j) (by intro h; cases h) (by intro h; cases h)
  rw [excessAt_job_eq] at hc
  linarith

theorem flow_conserve_interval (f : Flow (flowCap inst) .source .sink)
    (e : Fin inst.breakpointIntervalCount) :
    (∑ j : Fin n, ∑ a : FlowArc inst (.job j) (.interval e), f.toFun a) =
      f.toFun (.intSink e) := by
  have hc := f.conserve (.interval e) (by intro h; cases h) (by intro h; cases h)
  rw [excessAt_interval_eq] at hc
  linarith

end FlowCalculus

/-! ### Forward and backward reductions between relaxed CECSP and flows -/

section Equivalence

/-- Arc-level flow value assigned to each arc of the feasibility network from a lower-bound
relaxed schedule `sched`. -/
noncomputable def arcFlowOfRelaxed {n : ℕ} (inst : CECSPInstance n)
    (sched : CECSPSchedule n) {u v : CECSPFlowNode n inst.breakpointIntervalCount}
    (a : FlowArc inst u v) : ℝ :=
  match a with
  | .srcJob j => inst.E j
  | .jobInt j e _ =>
    ∫ t in Set.Ico (inst.intervalLeft e) (inst.intervalRight e), sched.p j t
  | .intSink e =>
    ∑ j : Fin n, ∑ _ : FlowArc inst (.job j) (.interval e),
      ∫ t in Set.Ico (inst.intervalLeft e) (inst.intervalRight e), sched.p j t

@[simp]
lemma arcFlowOfRelaxed_srcJob {n : ℕ} (inst : CECSPInstance n) (sched : CECSPSchedule n)
    (j : Fin n) : arcFlowOfRelaxed inst sched (.srcJob j) = inst.E j := rfl

@[simp]
lemma arcFlowOfRelaxed_jobInt {n : ℕ} (inst : CECSPInstance n) (sched : CECSPSchedule n)
    (j : Fin n) (e : Fin inst.breakpointIntervalCount) (h : inst.CanProcessIn j e) :
    arcFlowOfRelaxed inst sched (.jobInt j e h) =
      ∫ t in Set.Ico (inst.intervalLeft e) (inst.intervalRight e), sched.p j t := rfl

@[simp]
lemma arcFlowOfRelaxed_intSink {n : ℕ} (inst : CECSPInstance n) (sched : CECSPSchedule n)
    (e : Fin inst.breakpointIntervalCount) :
    arcFlowOfRelaxed inst sched (.intSink e) =
      ∑ j : Fin n, ∑ _ : FlowArc inst (.job j) (.interval e),
        ∫ t in Set.Ico (inst.intervalLeft e) (inst.intervalRight e), sched.p j t := rfl

variable {n : ℕ} (inst : CECSPInstance n)

/-- Flow in `Flow (flowCap inst) .source .sink` constructed from a lower-bound-relaxed feasible
schedule `sched`. -/
noncomputable def flowOfRelaxedSchedule {sched : CECSPSchedule n}
    (hE : ∀ j, 0 ≤ inst.E j) (hpMax : ∀ j, 0 ≤ inst.pMax j)
    (hrel : inst.IsRelaxedFeasibleSchedule sched) :
    Flow (flowCap inst) .source .sink where
  toFun _ _ a := arcFlowOfRelaxed inst sched a
  mem_Icc := by
    refine ⟨fun u v a ↦ ?_, fun u v a ↦ ?_⟩
    · dsimp only
      cases a with
      | srcJob j => exact hE j
      | jobInt j e h =>
        rw [arcFlowOfRelaxed_jobInt]
        exact (hrel.integral_Ico_le (hpMax j) (inst.intervalLeft_lt_intervalRight e).le).1
      | intSink e =>
        rw [arcFlowOfRelaxed_intSink]
        exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun _ _ ↦
          (hrel.integral_Ico_le (hpMax j) (inst.intervalLeft_lt_intervalRight e).le).1
    · dsimp only
      cases a with
      | srcJob j => rfl
      | jobInt j e h =>
        rw [arcFlowOfRelaxed_jobInt, flowCap_jobInt, mul_comm]
        exact (hrel.integral_Ico_le (hpMax j) (inst.intervalLeft_lt_intervalRight e).le).2
      | intSink e =>
        rw [arcFlowOfRelaxed_intSink, flowCap_intSink, mul_comm]
        have hterm : ∀ j : Fin n,
            (∑ _ : FlowArc inst (.job j) (.interval e),
              ∫ t in Set.Ico (inst.intervalLeft e) (inst.intervalRight e), sched.p j t) ≤
              ∫ t in Set.Ico (inst.intervalLeft e) (inst.intervalRight e), sched.p j t := by
          intro j
          by_cases hcan : inst.CanProcessIn j e
          · rw [sum_flowArc_job_interval_of_canProcessIn hcan]
          · rw [sum_flowArc_job_interval_of_not_canProcessIn hcan]
            exact (hrel.integral_Ico_le (hpMax j) (inst.intervalLeft_lt_intervalRight e).le).1
        exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans
          (hrel.sum_integral_Ico_le (inst.intervalLeft_lt_intervalRight e).le)
  conserve v hvs hvt := by
    classical
    cases v with
    | source => exact absurd rfl hvs
    | sink => exact absurd rfl hvt
    | job j =>
      rw [excessAt_job_eq]
      have hterm : ∀ e : Fin inst.breakpointIntervalCount,
          (∑ a : FlowArc inst (.job j) (.interval e), arcFlowOfRelaxed inst sched a) =
            if inst.CanProcessIn j e then
              ∫ t in Set.Ico (inst.intervalLeft e) (inst.intervalRight e), sched.p j t
            else 0 := by
        intro e
        by_cases hcan : inst.CanProcessIn j e
        · rw [sum_flowArc_job_interval_of_canProcessIn hcan, arcFlowOfRelaxed_jobInt]
          simp only [hcan, ↓reduceIte]
        · rw [sum_flowArc_job_interval_of_not_canProcessIn hcan]
          simp only [hcan, ↓reduceIte]
      rw [arcFlowOfRelaxed_srcJob]
      simp_rw [hterm]
      have hrd : inst.r j ≤ inst.d j :=
        (hrel.release_le_start j).trans ((hrel.start_le_comp j).trans (hrel.comp_le_deadline j))
      have hU := inst.Ico_release_deadline_eq_biUnion hrd
      have hdisj : Set.Pairwise
          (↑(Finset.univ.filter fun e : Fin inst.breakpointIntervalCount ↦
            inst.CanProcessIn j e))
          (fun e₁ e₂ ↦
            Disjoint (Set.Ico (inst.intervalLeft e₁) (inst.intervalRight e₁))
              (Set.Ico (inst.intervalLeft e₂) (inst.intervalRight e₂))) := by
        intro e₁ _ e₂ _ hne
        exact inst.pairwiseDisjoint_Ico_breakpoint hne
      have hint_on : ∀ e ∈ Finset.univ.filter (fun e : Fin inst.breakpointIntervalCount ↦
          inst.CanProcessIn j e),
          IntegrableOn (sched.p j) (Set.Ico (inst.intervalLeft e) (inst.intervalRight e)) :=
        fun e _ ↦ (hrel.integrable j).integrableOn
      have hbi := integral_biUnion_finset
        (Finset.univ.filter fun e : Fin inst.breakpointIntervalCount ↦ inst.CanProcessIn j e)
        (fun _ _ ↦ measurableSet_Ico) hdisj hint_on
      have hU' : Set.Ico (inst.r j) (inst.d j) =
          ⋃ e ∈ Finset.univ.filter (fun e : Fin inst.breakpointIntervalCount ↦
            inst.CanProcessIn j e),
            Set.Ico (inst.intervalLeft e) (inst.intervalRight e) := by
        simpa [CECSPInstance.canProcessIn_iff, Finset.mem_filter, Finset.mem_univ, true_and]
          using hU
      have hind : (Set.Ico (inst.r j) (inst.d j)).indicator (sched.p j) = sched.p j := by
        ext t
        rw [Set.indicator_apply]
        split_ifs with ht
        · rfl
        · have hnmem : t < sched.S j ∨ sched.C j ≤ t := by
            by_contra hnot
            have hS : sched.S j ≤ t := not_lt.mp fun hlt ↦ hnot (Or.inl hlt)
            have hC : t < sched.C j := not_le.mp fun hge ↦ hnot (Or.inr hge)
            exact ht
              ⟨(hrel.release_le_start j).trans hS, lt_of_lt_of_le hC (hrel.comp_le_deadline j)⟩
          exact (hrel.inactive_zero hnmem).symm
      have hint_rd : ∫ t in Set.Ico (inst.r j) (inst.d j), sched.p j t = inst.E j := by
        rw [← integral_indicator measurableSet_Ico, hind, hrel.totalEnergy]
      rw [← Finset.sum_filter, ← hbi, ← hU', hint_rd, sub_self]
    | interval e =>
      rw [excessAt_interval_eq]
      have hterm : ∀ j : Fin n,
          (∑ a : FlowArc inst (.job j) (.interval e), arcFlowOfRelaxed inst sched a) =
            ∑ _ : FlowArc inst (.job j) (.interval e),
              ∫ t in Set.Ico (inst.intervalLeft e) (inst.intervalRight e), sched.p j t := by
        intro j
        by_cases hcan : inst.CanProcessIn j e
        · rw [sum_flowArc_job_interval_of_canProcessIn hcan, arcFlowOfRelaxed_jobInt]
          symm
          rw [sum_flowArc_job_interval_of_canProcessIn hcan]
        · rw [sum_flowArc_job_interval_of_not_canProcessIn hcan,
            sum_flowArc_job_interval_of_not_canProcessIn hcan]
      rw [arcFlowOfRelaxed_intSink]
      simp_rw [hterm, sub_self]
  excessAt_sink_nonneg := by
    rw [excessAt_sink_eq]
    simp only [arcFlowOfRelaxed_intSink]
    exact Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun _ _ ↦
      (hrel.integral_Ico_le (hpMax j) (inst.intervalLeft_lt_intervalRight e).le).1

@[simp]
lemma flowOfRelaxedSchedule_toFun {sched : CECSPSchedule n}
    (hE : ∀ j, 0 ≤ inst.E j) (hpMax : ∀ j, 0 ≤ inst.pMax j)
    (hrel : inst.IsRelaxedFeasibleSchedule sched)
    {u v : CECSPFlowNode n inst.breakpointIntervalCount} (a : FlowArc inst u v) :
    (flowOfRelaxedSchedule inst hE hpMax hrel).toFun a = arcFlowOfRelaxed inst sched a := rfl

@[simp]
theorem val_flowOfRelaxedSchedule {sched : CECSPSchedule n}
    (hE : ∀ j, 0 ≤ inst.E j) (hpMax : ∀ j, 0 ≤ inst.pMax j)
    (hrel : inst.IsRelaxedFeasibleSchedule sched) :
    (flowOfRelaxedSchedule inst hE hpMax hrel).val = ∑ j : Fin n, inst.E j := by
  rw [flow_val_eq_sum_srcJob]
  simp

/-- Lower-bound-relaxed CECSP schedule reconstructed from a flow `f` in `Flow (flowCap inst)`. -/
noncomputable def scheduleOfFlow (f : Flow (flowCap inst) .source .sink) : CECSPSchedule n where
  S j := inst.r j
  C j := inst.d j
  p j τ := ∑ e : Fin inst.breakpointIntervalCount,
    Set.indicator (Set.Ico (inst.intervalLeft e) (inst.intervalRight e))
      (fun _ ↦
        (∑ a : FlowArc inst (.job j) (.interval e), f.toFun a) /
          (inst.intervalRight e - inst.intervalLeft e)) τ

theorem isRelaxedFeasibleSchedule_scheduleOfFlow (f : Flow (flowCap inst) .source .sink)
    (hrd : ∀ j, inst.r j ≤ inst.d j) (hP : 0 ≤ inst.P) (hpMax : ∀ j, 0 ≤ inst.pMax j)
    (hval : f.val = ∑ j : Fin n, inst.E j) :
    inst.IsRelaxedFeasibleSchedule (scheduleOfFlow inst f) := by
  rw [CECSPInstance.isRelaxedFeasibleSchedule_iff]
  have hrate_bounds : ∀ (j : Fin n) (e : Fin inst.breakpointIntervalCount),
      0 ≤ (∑ a : FlowArc inst (.job j) (.interval e), f.toFun a) /
          (inst.intervalRight e - inst.intervalLeft e) ∧
        (∑ a : FlowArc inst (.job j) (.interval e), f.toFun a) /
          (inst.intervalRight e - inst.intervalLeft e) ≤ inst.pMax j := by
    intro j e
    have hdt : 0 < inst.intervalRight e - inst.intervalLeft e := inst.intervalLength_pos e
    by_cases hcan : inst.CanProcessIn j e
    · rw [sum_flowArc_job_interval_of_canProcessIn hcan]
      have hlo : 0 ≤ f.toFun (.jobInt j e hcan) := f.nonneg (.jobInt j e hcan)
      have hhi : f.toFun (.jobInt j e hcan) ≤
          (inst.intervalRight e - inst.intervalLeft e) * inst.pMax j :=
        f.le_upper (.jobInt j e hcan)
      rw [mul_comm] at hhi
      exact ⟨div_nonneg hlo hdt.le, (div_le_iff₀ hdt).mpr hhi⟩
    · rw [sum_flowArc_job_interval_of_not_canProcessIn hcan, zero_div]
      exact ⟨le_rfl, hpMax j⟩
  refine ⟨fun j ↦ ?_, fun j ↦ hrd j, fun j ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun j τ hτ ↦ ?_, fun j τ _ ↦ ?_, fun τ ↦ ?_⟩
  · dsimp only [scheduleOfFlow]
    refine integrable_finsetSum Finset.univ fun e _ ↦ ?_
    exact (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico
  · have hint : ∀ e ∈ (Finset.univ : Finset (Fin inst.breakpointIntervalCount)),
        Integrable (Set.indicator (Set.Ico (inst.intervalLeft e) (inst.intervalRight e))
          (fun _ : ℝ ↦
            (∑ a : FlowArc inst (.job j) (.interval e), f.toFun a) /
              (inst.intervalRight e - inst.intervalLeft e))) := fun e _ ↦
      (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico
    dsimp only [scheduleOfFlow]
    rw [integral_finsetSum Finset.univ hint]
    have hterm : ∀ e : Fin inst.breakpointIntervalCount,
        (∫ τ, Set.indicator (Set.Ico (inst.intervalLeft e) (inst.intervalRight e))
          (fun _ : ℝ ↦
            (∑ a : FlowArc inst (.job j) (.interval e), f.toFun a) /
              (inst.intervalRight e - inst.intervalLeft e)) τ) =
          ∑ a : FlowArc inst (.job j) (.interval e), f.toFun a := by
      intro e
      rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ico_of_le (inst.intervalLeft_lt_intervalRight e).le]
      have hdt : inst.intervalRight e - inst.intervalLeft e ≠ 0 :=
        (inst.intervalLength_pos e).ne'
      field_simp [hdt]
    simp_rw [hterm]
    rw [flow_conserve_job f j, flow_srcJob_eq_E_of_val_eq f hval j]
  · dsimp only [scheduleOfFlow]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases hmem : τ ∈ Set.Ico (inst.intervalLeft e) (inst.intervalRight e)
    · rw [Set.indicator_of_mem hmem]
      by_cases hcan : inst.CanProcessIn j e
      · have hmem_rd : τ ∈ Set.Ico (inst.r j) (inst.d j) := hcan.Ico_subset hmem
        rcases hτ with hlt | hge
        · have hlt' : τ < inst.r j := hlt
          linarith [hmem_rd.1]
        · have hge' : inst.d j ≤ τ := hge
          linarith [hmem_rd.2]
      · rw [sum_flowArc_job_interval_of_not_canProcessIn hcan, zero_div]
    · rw [Set.indicator_of_notMem hmem]
  · dsimp only [scheduleOfFlow]
    by_cases hex : ∃ e : Fin inst.breakpointIntervalCount,
        τ ∈ Set.Ico (inst.intervalLeft e) (inst.intervalRight e)
    · rcases hex with ⟨e, hτe⟩
      rw [Finset.sum_eq_single e]
      · rw [Set.indicator_of_mem hτe]
        exact hrate_bounds j e
      · intro e' _ hne
        have hnmem : τ ∉ Set.Ico (inst.intervalLeft e') (inst.intervalRight e') :=
          Set.disjoint_left.mp (inst.pairwiseDisjoint_Ico_breakpoint hne.symm) hτe
        rw [Set.indicator_of_notMem hnmem]
      · intro hnot
        exact absurd (Finset.mem_univ e) hnot
    · have hzero : (∑ e : Fin inst.breakpointIntervalCount,
          Set.indicator (Set.Ico (inst.intervalLeft e) (inst.intervalRight e))
            (fun _ : ℝ ↦
              (∑ a : FlowArc inst (.job j) (.interval e), f.toFun a) /
                (inst.intervalRight e - inst.intervalLeft e)) τ) = 0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        have hnmem : τ ∉ Set.Ico (inst.intervalLeft e) (inst.intervalRight e) :=
          fun hm ↦ hex ⟨e, hm⟩
        rw [Set.indicator_of_notMem hnmem]
      rw [hzero]
      exact ⟨le_rfl, hpMax j⟩
  · by_cases hex : ∃ e : Fin inst.breakpointIntervalCount,
        τ ∈ Set.Ico (inst.intervalLeft e) (inst.intervalRight e)
    · rcases hex with ⟨e, hτe⟩
      have hterm : ∀ j : Fin n,
          (scheduleOfFlow inst f).p j τ =
            (∑ a : FlowArc inst (.job j) (.interval e), f.toFun a) /
              (inst.intervalRight e - inst.intervalLeft e) := by
        intro j
        dsimp only [scheduleOfFlow]
        rw [Finset.sum_eq_single e]
        · rw [Set.indicator_of_mem hτe]
        · intro e' _ hne
          have hnmem : τ ∉ Set.Ico (inst.intervalLeft e') (inst.intervalRight e') :=
            Set.disjoint_left.mp (inst.pairwiseDisjoint_Ico_breakpoint hne.symm) hτe
          rw [Set.indicator_of_notMem hnmem]
        · intro hnot
          exact absurd (Finset.mem_univ e) hnot
      simp_rw [hterm, ← Finset.sum_div, flow_conserve_interval f e]
      have hdt : 0 < inst.intervalRight e - inst.intervalLeft e := inst.intervalLength_pos e
      have hcap : f.toFun (.intSink e) ≤ (inst.intervalRight e - inst.intervalLeft e) * inst.P :=
        f.le_upper (.intSink e)
      rw [mul_comm] at hcap
      exact (div_le_iff₀ hdt).mpr hcap
    · have hzero : ∀ j : Fin n, (scheduleOfFlow inst f).p j τ = 0 := by
        intro j
        dsimp only [scheduleOfFlow]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        have hnmem : τ ∉ Set.Ico (inst.intervalLeft e) (inst.intervalRight e) :=
          fun hm ↦ hex ⟨e, hm⟩
        rw [Set.indicator_of_notMem hnmem]
      simpa [hzero] using hP

/-- **Relaxed feasibility vs flow of value `∑ j, E_j`**: a CECSP instance admits a lower-bound
relaxed feasible schedule iff the bipartite network `flowCap inst` admits an `s`-`t` flow of value
`∑ j, E_j`. -/
theorem CECSPInstance.exists_isRelaxedFeasibleSchedule_iff_exists_flow_val_eq
    (hrd : ∀ j, inst.r j ≤ inst.d j) (hP : 0 ≤ inst.P) (hE : ∀ j, 0 ≤ inst.E j)
    (hpMax : ∀ j, 0 ≤ inst.pMax j) :
    (∃ sched : CECSPSchedule n, inst.IsRelaxedFeasibleSchedule sched) ↔
      ∃ f : Flow (flowCap inst) .source .sink, f.val = ∑ j : Fin n, inst.E j :=
  ⟨fun ⟨sched, hrel⟩ ↦ ⟨flowOfRelaxedSchedule inst (sched := sched) hE hpMax hrel,
      val_flowOfRelaxedSchedule inst hE hpMax hrel⟩,
   fun ⟨f, hval⟩ ↦ ⟨scheduleOfFlow inst f,
      isRelaxedFeasibleSchedule_scheduleOfFlow inst f hrd hP hpMax hval⟩⟩

/-- **Max-flow characterization of relaxed CECSP**: a CECSP instance admits a lower-bound relaxed
feasible schedule iff every/some maximum flow in `flowCap inst` attains total demand `∑ j, E_j`. -/
theorem CECSPInstance.exists_isRelaxedFeasibleSchedule_iff_max_flow_eq
    (hrd : ∀ j, inst.r j ≤ inst.d j) (hP : 0 ≤ inst.P) (hE : ∀ j, 0 ≤ inst.E j)
    (hpMax : ∀ j, 0 ≤ inst.pMax j) :
    (∃ sched : CECSPSchedule n, inst.IsRelaxedFeasibleSchedule sched) ↔
      ∃ f : Flow (flowCap inst) .source .sink, f.IsMaximum ∧ f.val = ∑ j : Fin n, inst.E j := by
  rw [inst.exists_isRelaxedFeasibleSchedule_iff_exists_flow_val_eq hrd hP hE hpMax]
  constructor
  · rintro ⟨f, hfval⟩
    refine ⟨f, Flow.isMaximum_iff.2 fun g ↦ ?_, hfval⟩
    rw [hfval]
    exact flow_val_le_sum_E g
  · rintro ⟨f, _, hfval⟩
    exact ⟨f, hfval⟩

/-- Any maximum flow whose value falls strictly below total work `∑ j, E_j` certifies that the
full CECSP instance has no feasible schedule. -/
theorem CECSPInstance.not_exists_isFeasibleSchedule_of_max_flow_lt
    (hpMin : ∀ j, 0 ≤ inst.pMin j) (hE : ∀ j, 0 ≤ inst.E j) (hpMax : ∀ j, 0 ≤ inst.pMax j)
    {f : Flow (flowCap inst) .source .sink} (hfmax : f.IsMaximum)
    (hlt : f.val < ∑ j : Fin n, inst.E j) :
    ¬ ∃ sched : CECSPSchedule n, inst.IsFeasibleSchedule sched := by
  rintro ⟨sched, hfeas⟩
  let g := flowOfRelaxedSchedule inst hE hpMax (hfeas.to_isRelaxedFeasibleSchedule hpMin)
  have hle : g.val ≤ f.val := (Flow.isMaximum_iff.1 hfmax) g
  rw [val_flowOfRelaxedSchedule] at hle
  linarith

/-- Any `source`-`sink` cut of capacity strictly below `∑ j, E_j` certifies that no feasible
schedule exists. -/
theorem CECSPInstance.not_exists_isFeasibleSchedule_of_cut_lt
    (hpMin : ∀ j, 0 ≤ inst.pMin j) (hE : ∀ j, 0 ≤ inst.E j) (hpMax : ∀ j, 0 ≤ inst.pMax j)
    {S : Finset (CECSPFlowNode n inst.breakpointIntervalCount)}
    (hs : .source ∈ S) (ht : .sink ∉ S)
    (hlt : arrowSum (flowCap inst) S Sᶜ < ∑ j : Fin n, inst.E j) :
    ¬ ∃ sched : CECSPSchedule n, inst.IsFeasibleSchedule sched := by
  rintro ⟨sched, hfeas⟩
  let g := flowOfRelaxedSchedule inst hE hpMax (hfeas.to_isRelaxedFeasibleSchedule hpMin)
  have hcut := g.val_le_arrowSum hs ht
  rw [val_flowOfRelaxedSchedule] at hcut
  linarith

/-- **Max-flow / min-cut infeasibility duality**: whenever no relaxed feasible schedule exists,
there exists a `source`-`sink` vertex cut whose total capacity is strictly less than `∑ j, E_j`. -/
theorem CECSPInstance.exists_cut_arrowSum_lt_of_not_exists_isRelaxedFeasibleSchedule
    (hrd : ∀ j, inst.r j ≤ inst.d j) (hP : 0 ≤ inst.P) (hE : ∀ j, 0 ≤ inst.E j)
    (hpMax : ∀ j, 0 ≤ inst.pMax j)
    (hno : ¬ ∃ sched : CECSPSchedule n, inst.IsRelaxedFeasibleSchedule sched) :
    ∃ S : Finset (CECSPFlowNode n inst.breakpointIntervalCount),
      .source ∈ S ∧ .sink ∉ S ∧ arrowSum (flowCap inst) S Sᶜ < ∑ j : Fin n, inst.E j := by
  obtain ⟨f, S, hs, ht, hcap⟩ :=
    Flow.exists_val_eq_arrowSum flowNode_source_ne_sink (flowCap_nonneg hP hE hpMax)
  have hnot_eq : f.val ≠ ∑ j : Fin n, inst.E j := fun heq ↦
    hno ((inst.exists_isRelaxedFeasibleSchedule_iff_exists_flow_val_eq
      hrd hP hE hpMax).mpr ⟨f, heq⟩)
  have hlt : f.val < ∑ j : Fin n, inst.E j :=
    lt_of_le_of_ne (flow_val_le_sum_E f) hnot_eq
  exact ⟨S, hs, ht, hcap ▸ hlt⟩

end Equivalence

/-! ### Non-vacuity and cut-certificate witnesses -/

section Witnesses

/-- Concrete 2-job instance exhibiting a relaxed and full feasible schedule whose induced flow
attains maximum value `8 = E_0 + E_1`. -/
theorem exists_feasible_flow_witness :
    ∃ (inst : CECSPInstance 2) (sched : CECSPSchedule 2)
      (f : Flow (flowCap inst) .source .sink),
      inst.IsWellFormed ∧
      inst.IsFeasibleSchedule sched ∧
      f.IsMaximum ∧
      f.val = ∑ j : Fin 2, inst.E j := by
  let inst : CECSPInstance 2 :=
    { P := 4, E := ![4, 4], r := ![0, 1], d := ![2, 3],
      pMin := ![2, 2], pMax := ![3, 3], w := ![1, 1], B := ![0, 0] }
  let sched : CECSPSchedule 2 :=
    { S := ![0, 1], C := ![2, 3],
      p := ![Set.indicator (Set.Ico (0 : ℝ) 2) (fun _ ↦ 2),
             Set.indicator (Set.Ico (1 : ℝ) 3) (fun _ ↦ 2)] }
  have hw : inst.IsWellFormed := by
    refine ⟨by norm_num [inst], fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
      fin_cases j <;> norm_num [inst]
  have hfeas : inst.IsFeasibleSchedule sched := by
    rw [CECSPInstance.isFeasibleSchedule_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_,
      fun j t ht ↦ ?_, fun j t ht ↦ ?_, fun t ↦ ?_⟩
    · fin_cases j <;> dsimp [sched] <;>
        exact (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
          measurableSet_Ico
    · fin_cases j <;> norm_num [sched]
    · fin_cases j <;> dsimp [sched, inst]
      · rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
          Real.volume_real_Ico]
        norm_num
      · rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
          Real.volume_real_Ico]
        norm_num
    · fin_cases j <;> norm_num [sched, inst]
    · fin_cases j <;> norm_num [sched, inst]
    · fin_cases j <;> dsimp at *
      · have hnot : t ∉ Set.Ico (0 : ℝ) 2 := by
          simp only [Set.mem_Ico, not_and, not_lt]
          simp only [sched, Matrix.cons_val_zero] at ht
          rcases ht with hlt | hge
          · exact fun h0 ↦ absurd hlt (not_lt.mpr h0)
          · exact fun _ ↦ hge
        simp [sched, Set.indicator_of_notMem hnot]
      · have hnot : t ∉ Set.Ico (1 : ℝ) 3 := by
          simp only [Set.mem_Ico, not_and, not_lt]
          simp only [sched, Matrix.cons_val_one, Matrix.cons_val_zero] at ht
          rcases ht with hlt | hge
          · exact fun h0 ↦ absurd hlt (not_lt.mpr h0)
          · exact fun _ ↦ hge
        simp [sched, Set.indicator_of_notMem hnot]
    · fin_cases j <;> dsimp at *
      · simp only [sched, Matrix.cons_val_zero] at ht
        have hmem : t ∈ Set.Ico (0 : ℝ) 2 := ht
        rw [show sched.p 0 t = 2 by simp [sched, Set.indicator_of_mem hmem]]
        norm_num [inst]
      · simp only [sched, Matrix.cons_val_one, Matrix.cons_val_zero] at ht
        have hmem : t ∈ Set.Ico (1 : ℝ) 3 := ht
        rw [show sched.p 1 t = 2 by simp [sched, Set.indicator_of_mem hmem]]
        norm_num [inst]
    · rw [Fin.sum_univ_two]
      dsimp [sched, inst, Set.indicator]
      split_ifs <;> norm_num
  let f := flowOfRelaxedSchedule inst hw.E_nonneg hw.pMax_nonneg
    (hfeas.to_isRelaxedFeasibleSchedule hw.pMin_nonneg)
  have hval : f.val = ∑ j : Fin 2, inst.E j := by
    simp [f]
  have hfmax : f.IsMaximum := Flow.isMaximum_iff.2 fun g ↦ by
    rw [hval]
    exact flow_val_le_sum_E g
  exact ⟨inst, sched, f, hw, hfeas, hfmax, hval⟩

/-- Concrete 2-job infeasible instance whose minimum `source`-`sink` cut certifies both relaxed
and full CECSP infeasibility (`capacity = 3 < 4 = E_0 + E_1`). -/
theorem exists_infeasible_cut_witness :
    ∃ (inst : CECSPInstance 2)
      (S : Finset (CECSPFlowNode 2 inst.breakpointIntervalCount)),
      inst.IsWellFormed ∧
      .source ∈ S ∧
      .sink ∉ S ∧
      arrowSum (flowCap inst) S Sᶜ < ∑ j : Fin 2, inst.E j ∧
      (¬ ∃ sched : CECSPSchedule 2, inst.IsRelaxedFeasibleSchedule sched) ∧
      (¬ ∃ sched : CECSPSchedule 2, inst.IsFeasibleSchedule sched) := by
  let inst : CECSPInstance 2 :=
    { P := 3, E := ![2, 2], r := ![0, 0], d := ![1, 1],
      pMin := ![0, 0], pMax := ![3, 3], w := ![1, 1], B := ![0, 0] }
  have hw : inst.IsWellFormed := by
    refine ⟨by norm_num [inst], fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
      fin_cases j <;> norm_num [inst]
  have hrd : ∀ j, inst.r j ≤ inst.d j := fun j ↦ by fin_cases j <;> norm_num [inst]
  have hno_rel : ¬ ∃ sched : CECSPSchedule 2, inst.IsRelaxedFeasibleSchedule sched := by
    rintro ⟨sched, hrel⟩
    have hint : ∀ j : Fin 2, ∫ t in Set.Ico (0 : ℝ) 1, sched.p j t = inst.E j := fun j ↦ by
      have hind : (Set.Ico (0 : ℝ) 1).indicator (sched.p j) = sched.p j := by
        ext t
        rw [Set.indicator_apply]
        split_ifs with ht
        · rfl
        · have hnmem : t < sched.S j ∨ sched.C j ≤ t := by
            by_contra hnot
            have hS : sched.S j ≤ t := not_lt.mp fun hlt ↦ hnot (Or.inl hlt)
            have hC : t < sched.C j := not_le.mp fun hge ↦ hnot (Or.inr hge)
            have hrj : inst.r j = 0 := by fin_cases j <;> rfl
            have hdj : inst.d j = 1 := by fin_cases j <;> rfl
            exact ht ⟨hrj ▸ (hrel.release_le_start j).trans hS,
              hdj ▸ lt_of_lt_of_le hC (hrel.comp_le_deadline j)⟩
          exact (hrel.inactive_zero hnmem).symm
      rw [← integral_indicator measurableSet_Ico, hind, hrel.totalEnergy]
    have hsum := hrel.sum_integral_Ico_le (a := (0 : ℝ)) (b := 1) zero_le_one
    rw [Fin.sum_univ_two, hint 0, hint 1] at hsum
    norm_num [inst] at hsum
  obtain ⟨S, hs, ht, hlt⟩ :=
    inst.exists_cut_arrowSum_lt_of_not_exists_isRelaxedFeasibleSchedule
      hrd hw.P_nonneg hw.E_nonneg hw.pMax_nonneg hno_rel
  have hno_full : ¬ ∃ sched : CECSPSchedule 2, inst.IsFeasibleSchedule sched := fun ⟨s, hs'⟩ ↦
    hno_rel ⟨s, hs'.to_isRelaxedFeasibleSchedule hw.pMin_nonneg⟩
  exact ⟨inst, S, hw, hs, ht, hlt, hno_rel, hno_full⟩

end Witnesses

end Papers.arxiv_2311_16177
