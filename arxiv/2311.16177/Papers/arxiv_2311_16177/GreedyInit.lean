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

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Greedy Initial Event-Order Construction and Instance Characteristics for CECSP
Section 6.3 and Section 7 of Brouwer, van den Akker, and Hoogeveen (arXiv:2311.16177).

## Main declarations
* `Papers.arxiv_2311_16177.CECSPInstance.greedyMinReq`,
`Papers.arxiv_2311_16177.CECSPInstance.greedyMaxCap`,
  `CECSPInstance.greedyMinReq_le_period_energy_of_isRelaxedFeasibleSchedule`,
  `CECSPInstance.period_energy_le_greedyMaxCap_of_isRelaxedFeasibleSchedule`,
  `Papers.arxiv_2311_16177.CECSPInstance.greedyMinReq_le_greedyMaxCap`.
* `Papers.arxiv_2311_16177.CECSPInstance.eddJobs`,
`Papers.arxiv_2311_16177.CECSPInstance.eddJobs_perm_finRange`,
  `Papers.arxiv_2311_16177.CECSPInstance.eddJobs_nodup`,
  `Papers.arxiv_2311_16177.CECSPInstance.eddJobs_length`,
  `Papers.arxiv_2311_16177.CECSPInstance.eddJobs_pairwise_d_le`.
* `Papers.arxiv_2311_16177.GreedyState`,
`Papers.arxiv_2311_16177.CECSPInstance.greedyPeriodAlloc`,
  `Papers.arxiv_2311_16177.CECSPInstance.greedyPeriodStep`,
  `Papers.arxiv_2311_16177.CECSPInstance.greedyRunUpTo`,
  `Papers.arxiv_2311_16177.CECSPInstance.greedyFinalState`,
  `Papers.arxiv_2311_16177.CECSPInstance.greedyEventOrder`.
* `Papers.arxiv_2311_16177.CECSPInstance.greedyRelaxedSchedule`,
  `Papers.arxiv_2311_16177.CECSPInstance.isRelaxedFeasibleSchedule_greedyRelaxedSchedule`,
  `Papers.arxiv_2311_16177.CECSPInstance.greedyNoOverflow_of_sum_pMax_le_P`.
* `Papers.arxiv_2311_16177.CECSPInstance.IsAdversarial`,
`Papers.arxiv_2311_16177.InstanceGenScaling`,
  `Papers.arxiv_2311_16177.CECSPInstance.InGeneratedSupport`,
  `Papers.arxiv_2311_16177.smallInstanceScaling`,
  `Papers.arxiv_2311_16177.largeInstanceScaling`,
  `Papers.arxiv_2311_16177.CECSPInstance.InGeneratedSupport.isWellFormed`,
  `CECSPInstance.InGeneratedSupport.one_le_duration_of_isFeasibleSchedule`,
  `Papers.arxiv_2311_16177.CECSPInstance.InGeneratedSupport.window_feasible`.

## Source correspondence
* `\label{sec:init-sol}` (Section 6.3, lines 429–448): `greedyMinReq`, `greedyMaxCap`, `eddJobs`,
  `GreedyState`, `greedyPeriodStep`, `greedyFinalState`, `greedyEventOrder`,
  `greedyRelaxedSchedule`.
* `\label{sec:instances}` (Section 7, lines 455–497):
  `IsAdversarial`, `InstanceGenScaling`, `InGeneratedSupport`, `InGeneratedSupport.isWellFormed`,
  `InGeneratedSupport.one_le_duration_of_isFeasibleSchedule`, `InGeneratedSupport.window_feasible`.
* `\label{sec:param-instgen}` (Section 7.3, lines 520–543): `smallInstanceScaling`,
  `largeInstanceScaling`.

## Formalization Notes
None. -/

@[expose] public section
namespace Papers.arxiv_2311_16177
open MeasureTheory
namespace CECSPInstance
/-! ### Mandatory/maximum resource formulas and EDD ordering (Section 6.3) -/
section GreedyFormulas
variable {n : ℕ} (inst : CECSPInstance n)
/-- Mandatory minimum resource `max 0 (remE - (\bar{d}_j - tEnd) * P_j^+)` for job `j`. -/
def greedyMinReq (j : Fin n) (tEnd remE : ℝ) : ℝ :=
  max 0 (remE - (inst.d j - tEnd) * inst.pMax j)
lemma greedyMinReq_def (j : Fin n) (tEnd remE : ℝ) :
    inst.greedyMinReq j tEnd remE = max 0 (remE - (inst.d j - tEnd) * inst.pMax j) := rfl
/-- Maximum resource `min remE (P_j^+ * (tEnd - tStart))` on `[tStart, tEnd)`. -/
def greedyMaxCap (j : Fin n) (tStart tEnd remE : ℝ) : ℝ :=
  min remE (inst.pMax j * (tEnd - tStart))
lemma greedyMaxCap_def (j : Fin n) (tStart tEnd remE : ℝ) :
    inst.greedyMaxCap j tStart tEnd remE = min remE (inst.pMax j * (tEnd - tStart)) := rfl
lemma greedyMinReq_at_deadline {j : Fin n} {remE : ℝ} (hrem : 0 ≤ remE) :
    inst.greedyMinReq j (inst.d j) remE = remE := by
  rw [greedyMinReq_def, sub_self, zero_mul, sub_zero]; exact max_eq_right hrem
/-- Under `remE ≤ (\bar{d}_j - tStart) * P_j^+`, `greedyMinReq ≤ greedyMaxCap`. -/
theorem greedyMinReq_le_greedyMaxCap {j : Fin n} {tStart tEnd remE : ℝ}
    (hrem : 0 ≤ remE) (hpMax : 0 ≤ inst.pMax j) (hst : tStart ≤ tEnd) (htd : tEnd ≤ inst.d j)
    (hcap : remE ≤ (inst.d j - tStart) * inst.pMax j) :
    inst.greedyMinReq j tEnd remE ≤ inst.greedyMaxCap j tStart tEnd remE := by
  rw [greedyMinReq_def, greedyMaxCap_def]
  have hp : 0 ≤ (inst.d j - tEnd) * inst.pMax j := mul_nonneg (sub_nonneg.mpr htd) hpMax
  exact max_le (le_min hrem (mul_nonneg hpMax (sub_nonneg.mpr hst)))
    (le_min (by linarith) (by linarith))
private lemma integral_Ico_split_deadline {sched : CECSPSchedule n}
    (hrel : inst.IsRelaxedFeasibleSchedule sched) {j : Fin n} {tStart tEnd : ℝ}
    (hst : tStart ≤ tEnd) (htd : tEnd ≤ inst.d j) :
    ∫ t in Set.Ico tStart (inst.d j), sched.p j t =
      (∫ t in Set.Ico tStart tEnd, sched.p j t) + ∫ t in Set.Ico tEnd (inst.d j), sched.p j t := by
  rw [← Set.Ico_union_Ico_eq_Ico hst htd, setIntegral_union Set.Ico_disjoint_Ico_same
    measurableSet_Ico (hrel.integrable j).integrableOn (hrel.integrable j).integrableOn]
/-- **Necessity of `greedyMinReq`**: work on `[tStart, tEnd)` is at least `greedyMinReq`. -/
theorem greedyMinReq_le_period_energy_of_isRelaxedFeasibleSchedule {sched : CECSPSchedule n}
    (hrel : inst.IsRelaxedFeasibleSchedule sched) {j : Fin n} (hpMax : 0 ≤ inst.pMax j)
    {tStart tEnd : ℝ} (hst : tStart ≤ tEnd) (htd : tEnd ≤ inst.d j) :
    let remE := ∫ t in Set.Ico tStart (inst.d j), sched.p j t
    inst.greedyMinReq j tEnd remE ≤ ∫ t in Set.Ico tStart tEnd, sched.p j t := by
  dsimp only; rw [greedyMinReq_def]; exact max_le (hrel.integral_Ico_le hpMax hst).1 (by
    linarith [inst.integral_Ico_split_deadline hrel hst htd, (hrel.integral_Ico_le hpMax htd).2])
/-- **Upper bound `greedyMaxCap`**: work on `[tStart, tEnd)` is at most `greedyMaxCap`. -/
theorem period_energy_le_greedyMaxCap_of_isRelaxedFeasibleSchedule {sched : CECSPSchedule n}
    (hrel : inst.IsRelaxedFeasibleSchedule sched) {j : Fin n} (hpMax : 0 ≤ inst.pMax j)
    {tStart tEnd : ℝ} (hst : tStart ≤ tEnd) (htd : tEnd ≤ inst.d j) :
    let remE := ∫ t in Set.Ico tStart (inst.d j), sched.p j t
    ∫ t in Set.Ico tStart tEnd, sched.p j t ≤ inst.greedyMaxCap j tStart tEnd remE := by
  dsimp only; rw [greedyMaxCap_def]
  exact le_min (by linarith [inst.integral_Ico_split_deadline hrel hst htd,
    (hrel.integral_Ico_le hpMax htd).1]) (hrel.integral_Ico_le hpMax hst).2
/-- Jobs sorted in nondecreasing order of deadline `\bar{d}_j`, breaking ties by `j.val`. -/
noncomputable def eddJobs : List (Fin n) := by
  classical
  exact (List.finRange n).mergeSort fun j₁ j₂ ↦
    decide (toLex (inst.d j₁, j₁.val) ≤ toLex (inst.d j₂, j₂.val))
theorem eddJobs_perm_finRange : inst.eddJobs.Perm (List.finRange n) := by
  classical
  exact List.mergeSort_perm _ _
theorem eddJobs_nodup : inst.eddJobs.Nodup :=
  inst.eddJobs_perm_finRange.nodup_iff.mpr (List.nodup_finRange n)
theorem eddJobs_length : inst.eddJobs.length = n :=
  inst.eddJobs_perm_finRange.length_eq.trans List.length_finRange
@[simp] theorem mem_eddJobs (j : Fin n) : j ∈ inst.eddJobs :=
  inst.eddJobs_perm_finRange.mem_iff.mpr (List.mem_finRange j)
/-- Deadlines are monotone nondecreasing along `inst.eddJobs`. -/
theorem eddJobs_pairwise_d_le : inst.eddJobs.Pairwise fun j₁ j₂ ↦ inst.d j₁ ≤ inst.d j₂ := by
  classical
  let leKey : Fin n → Fin n → Bool :=
    fun j₁ j₂ ↦ decide (toLex (inst.d j₁, j₁.val) ≤ toLex (inst.d j₂, j₂.val))
  refine (List.pairwise_mergeSort (le := leKey)
    (fun _ _ _ a b ↦ by simp only [leKey, decide_eq_true_eq] at a b ⊢; exact a.trans b)
    (fun _ _ ↦ by simp only [leKey, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    (List.finRange n)).imp fun {j₁ j₂} h ↦ ?_
  simp only [leKey, decide_eq_true_eq] at h; rw [Prod.Lex.le_iff] at h
  rcases h with hlt | ⟨heq, _⟩ <;> [exact le_of_lt hlt; exact le_of_eq heq]
private lemma breakpointIntervalCount_pos_of_r_lt_d {j : Fin n} (hrd : inst.r j < inst.d j) :
    0 < inst.breakpointIntervalCount := by
  have hm : inst.r j ∈ Set.Ico (inst.r j) (inst.d j) := ⟨le_rfl, hrd⟩
  rw [inst.Ico_release_deadline_eq_biUnion hrd.le, Set.mem_iUnion] at hm
  rcases hm with ⟨e, _⟩; exact Nat.pos_of_ne_zero fun h0 ↦ by have := e.isLt; omega
private lemma intervalLeft_zero_le_r (hpos : 0 < inst.breakpointIntervalCount)
    {j : Fin n} (hrd : inst.r j < inst.d j) : inst.intervalLeft ⟨0, hpos⟩ ≤ inst.r j := by
  have hm : inst.r j ∈ Set.Ico (inst.r j) (inst.d j) := ⟨le_rfl, hrd⟩
  rw [inst.Ico_release_deadline_eq_biUnion hrd.le, Set.mem_iUnion] at hm
  rcases hm with ⟨e, he⟩; rw [Set.mem_iUnion] at he; rcases he with ⟨_, hl, _⟩
  by_cases he0 : (⟨0, hpos⟩ : Fin inst.breakpointIntervalCount) = e
  · simpa [← he0] using hl
  · exact ((inst.intervalLeft_lt_intervalRight ⟨0, hpos⟩).le.trans
      (inst.intervalRight_le_intervalLeft_of_lt
        (Nat.pos_of_ne_zero fun h0 ↦ he0 (Fin.ext h0.symm)))).trans hl
private lemma d_le_intervalRight_last (hpos : 0 < inst.breakpointIntervalCount)
    {j : Fin n} (hrd : inst.r j < inst.d j) : inst.d j ≤
      inst.intervalRight ⟨inst.breakpointIntervalCount - 1, Nat.sub_lt hpos zero_lt_one⟩ := by
  let eL : Fin inst.breakpointIntervalCount :=
    ⟨inst.breakpointIntervalCount - 1, Nat.sub_lt hpos zero_lt_one⟩; by_contra hlt
  have hx : max (inst.r j) (inst.intervalRight eL) ∈ Set.Ico (inst.r j) (inst.d j) :=
    ⟨le_max_left _ _, max_lt hrd (not_le.mp hlt)⟩
  rw [inst.Ico_release_deadline_eq_biUnion hrd.le, Set.mem_iUnion] at hx
  rcases hx with ⟨e, he⟩; rw [Set.mem_iUnion] at he; rcases he with ⟨_, _, hx_r⟩
  refine not_lt_of_ge (le_max_right _ _) (lt_of_lt_of_le hx_r ?_)
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt e.isLt : e ≤ eL) with heq | hl
  · rw [show e = eL from Fin.ext heq]
  · exact (inst.intervalRight_le_intervalLeft_of_lt hl).trans
      (inst.intervalLeft_lt_intervalRight eL).le
private lemma r_le_intervalLeft_and_intervalRight_le_d_of_overlap {j : Fin n}
    (hrd : inst.r j < inst.d j) {e : Fin inst.breakpointIntervalCount}
    (hr : inst.r j < inst.intervalRight e) (hd : inst.intervalLeft e < inst.d j) :
    inst.r j ≤ inst.intervalLeft e ∧ inst.intervalRight e ≤ inst.d j := by
  let x := max (inst.r j) (inst.intervalLeft e)
  have hx1 : x ∈ Set.Ico (inst.r j) (inst.d j) := ⟨le_max_left _ _, max_lt hrd hd⟩
  have hx2 : x ∈ Set.Ico (inst.intervalLeft e) (inst.intervalRight e) :=
    ⟨le_max_right _ _, max_lt hr (inst.intervalLeft_lt_intervalRight e)⟩
  rw [inst.Ico_release_deadline_eq_biUnion hrd.le, Set.mem_iUnion] at hx1
  rcases hx1 with ⟨e', he'⟩; rw [Set.mem_iUnion] at he'; rcases he' with ⟨hc, hx2'⟩
  have heq : e = e' := by
    by_contra hne; exact (Set.disjoint_left.mp (inst.pairwiseDisjoint_Ico_breakpoint hne) hx2) hx2'
  simpa [heq] using hc
end GreedyFormulas
end CECSPInstance

/-! ### Greedy state, period transitions, and execution -/
/-- Execution state of the greedy preprocessing algorithm. -/
@[ext] structure GreedyState (n : ℕ) where
  /-- Remaining unsatisfied resource requirement `\tilde{E}_j` of each job `j`. -/
  remE : Fin n → ℝ
  /-- Boolean flag recording whether job `j` has received positive resource in some period. -/
  started : Fin n → Bool
  /-- Boolean flag recording whether job `j` has had its full resource requirement satisfied. -/
  completed : Fin n → Bool
  /-- Chronological list of start and completion events emitted so far. -/
  events : List (Fin (2 * n))
namespace CECSPInstance
section GreedyDefs
variable {n : ℕ} (inst : CECSPInstance n)
/-- Initial state of the greedy algorithm before processing any breakpoint interval. -/
def greedyInitState : GreedyState n where
  remE := inst.E; started := fun _ ↦ false; completed := fun _ ↦ false; events := []
/-- Step 2 greedy surplus allocation loop over `L`, assigning `min (cap j - m j) pool`. -/
noncomputable def greedyExtraLoop {n : ℕ} (cap m : Fin n → ℝ) :
    List (Fin n) → ℝ → (Fin n → ℝ) × ℝ
  | [], pool => (fun _ ↦ 0, pool)
  | j :: rest, pool =>
    let give := min (cap j - m j) pool
    let (restAlloc, pool') := greedyExtraLoop cap m rest (pool - give)
    (fun k ↦ if k = j then give else restAlloc k, pool')
/-- Start-event emission helper for job `j`. -/
noncomputable def emitStartStep {n : ℕ} (alloc : Fin n → ℝ) (j : Fin n) (st : GreedyState n) :
    GreedyState n := by
  classical
  exact if 0 < alloc j ∧ st.started j = false then
    { st with started := fun k ↦ if k = j then true else st.started k
              events := st.events ++ [startEvent j] } else st
/-- Completion-event and remaining-work update helper for job `j`. -/
noncomputable def emitCompStep {n : ℕ} (alloc : Fin n → ℝ) (j : Fin n) (st : GreedyState n) :
    GreedyState n := by
  classical
  let rem' := st.remE j - alloc j
  exact if rem' = 0 ∧ st.completed j = false then
    { st with remE := fun k ↦ if k = j then rem' else st.remE k
              completed := fun k ↦ if k = j then true else st.completed k
              events := st.events ++ [compEvent j] }
  else { st with remE := fun k ↦ if k = j then rem' else st.remE k }
/-- Single-job event emission step updating `remE j`, emitting `startEvent j` and `compEvent j`. -/
noncomputable def emitJobStep {n : ℕ} (alloc : Fin n → ℝ) (j : Fin n) (st : GreedyState n) :
    GreedyState n := emitCompStep alloc j (emitStartStep alloc j st)
/-- Iterated event emission over an ordered job list `L`. -/
noncomputable def emitEventsLoop {n : ℕ} (alloc : Fin n → ℝ) :
    List (Fin n) → GreedyState n → GreedyState n
  | [], st => st
  | j :: rest, st => emitEventsLoop alloc rest (emitJobStep alloc j st)
/-- Availability predicate for job `j` during period `e` at greedy state `st`. -/
def greedyPeriodAvail (e : Fin inst.breakpointIntervalCount) (st : GreedyState n)
    (j : Fin n) : Prop :=
  inst.r j ≤ inst.intervalLeft e ∧ inst.intervalRight e ≤ inst.d j ∧ 0 < st.remE j
/-- Step 1 mandatory period resource `m j` assigned to job `j` in period `e`. -/
noncomputable def greedyPeriodMinReq (e : Fin inst.breakpointIntervalCount) (st : GreedyState n)
    (j : Fin n) : ℝ := by
  classical
  exact if inst.greedyPeriodAvail e st j then
    inst.greedyMinReq j (inst.intervalRight e) (st.remE j) else 0
/-- Maximum period resource capacity `greedyMaxCap` of job `j` in period `e`. -/
noncomputable def greedyPeriodMaxCap (e : Fin inst.breakpointIntervalCount) (st : GreedyState n)
    (j : Fin n) : ℝ := by
  classical
  exact if inst.greedyPeriodAvail e st j then
    inst.greedyMaxCap j (inst.intervalLeft e) (inst.intervalRight e) (st.remE j) else 0
lemma greedyPeriodMinReq_of_avail {e : Fin inst.breakpointIntervalCount} {st : GreedyState n}
    {j : Fin n} (h : inst.greedyPeriodAvail e st j) :
    inst.greedyPeriodMinReq e st j = inst.greedyMinReq j (inst.intervalRight e) (st.remE j) := by
  classical
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
lemma greedyPeriodMinReq_of_not_avail {e : Fin inst.breakpointIntervalCount} {st : GreedyState n}
    {j : Fin n} (h : ¬ inst.greedyPeriodAvail e st j) : inst.greedyPeriodMinReq e st j = 0 := by
  classical
  exact ite_eq_right_iff.mpr fun ha ↦ absurd ha h
lemma greedyPeriodMaxCap_of_avail {e : Fin inst.breakpointIntervalCount} {st : GreedyState n}
    {j : Fin n} (h : inst.greedyPeriodAvail e st j) : inst.greedyPeriodMaxCap e st j =
      inst.greedyMaxCap j (inst.intervalLeft e) (inst.intervalRight e) (st.remE j) := by
  classical
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
lemma greedyPeriodMaxCap_of_not_avail {e : Fin inst.breakpointIntervalCount} {st : GreedyState n}
    {j : Fin n} (h : ¬ inst.greedyPeriodAvail e st j) : inst.greedyPeriodMaxCap e st j = 0 := by
  classical
  exact ite_eq_right_iff.mpr fun ha ↦ absurd ha h
/-- Step 2 surplus allocation over `inst.eddJobs` when Step 1 satisfies `∑ j, m j ≤ P * dt`. -/
noncomputable def greedyPeriodExtra (e : Fin inst.breakpointIntervalCount) (st : GreedyState n) :
    Fin n → ℝ := by
  classical
  let cap := inst.greedyPeriodMaxCap e st; let m := inst.greedyPeriodMinReq e st
  let availCap := inst.P * (inst.intervalRight e - inst.intervalLeft e)
  exact if ∑ j : Fin n, m j ≤ availCap then
    (greedyExtraLoop cap m inst.eddJobs (availCap - ∑ j : Fin n, m j)).1 else fun _ ↦ 0
/-- Total greedy resource assigned to job `j` during breakpoint period `e`. -/
noncomputable def greedyPeriodAlloc (e : Fin inst.breakpointIntervalCount) (st : GreedyState n)
    (j : Fin n) : ℝ := inst.greedyPeriodMinReq e st j + inst.greedyPeriodExtra e st j
/-- One full period update of the greedy algorithm across breakpoint interval `e`. -/
noncomputable def greedyPeriodStep (e : Fin inst.breakpointIntervalCount) (st : GreedyState n) :
    GreedyState n := emitEventsLoop (inst.greedyPeriodAlloc e st) inst.eddJobs st
/-- State of the greedy algorithm after processing the first `k` breakpoint intervals. -/
noncomputable def greedyRunUpTo {n : ℕ} (inst : CECSPInstance n) : ℕ → GreedyState n
  | 0 => inst.greedyInitState
  | k + 1 => if hk : k < inst.breakpointIntervalCount then
      inst.greedyPeriodStep ⟨k, hk⟩ (greedyRunUpTo inst k) else greedyRunUpTo inst k
lemma greedyRunUpTo_succ_of_lt {k : ℕ} (hk : k < inst.breakpointIntervalCount) :
    inst.greedyRunUpTo (k + 1) = inst.greedyPeriodStep ⟨k, hk⟩ (inst.greedyRunUpTo k) := by
  rw [greedyRunUpTo]; simp only [hk, ↓reduceDIte]
/-- Final state of the greedy algorithm after processing all `breakpointIntervalCount` periods. -/
noncomputable def greedyFinalState : GreedyState n :=
  inst.greedyRunUpTo inst.breakpointIntervalCount
/-- Greedy resource allocated to job `j` in period `e` along the full execution. -/
noncomputable def greedyAllocAt (e : Fin inst.breakpointIntervalCount) (j : Fin n) : ℝ :=
  inst.greedyPeriodAlloc e (inst.greedyRunUpTo e.val) j
/-- `greedyFinalState` agrees with folding `greedyPeriodStep` over `List.finRange`. -/
theorem greedyFinalState_eq_foldl :
    inst.greedyFinalState = (List.finRange inst.breakpointIntervalCount).foldl
      (fun st e ↦ inst.greedyPeriodStep e st) inst.greedyInitState := by
  have ht : ∀ k ≤ inst.breakpointIntervalCount, ((List.finRange inst.breakpointIntervalCount).take
      k).foldl (fun st e ↦ inst.greedyPeriodStep e st) inst.greedyInitState =
      inst.greedyRunUpTo k := by
    intro k hk; induction k with
    | zero => simp [greedyRunUpTo]
    | succ k ih =>
      rw [List.take_succ_eq_append_getElem (by simpa using hk), List.foldl_append]
      simp [ih (Nat.le_of_lt hk), greedyRunUpTo_succ_of_lt inst hk]
  have h := ht inst.breakpointIntervalCount le_rfl; rw [List.take_of_length_le (by simp)] at h
  exact h.symm
end GreedyDefs
/-! ### Step 2, event emission, and period-invariant proofs -/
section GreedyProofs
variable {n : ℕ}
private lemma greedyExtraLoop_spec (cap m : Fin n → ℝ) (L : List (Fin n)) (pool : ℝ)
    (hnodup : L.Nodup) (hpool : 0 ≤ pool) (hm : ∀ j ∈ L, m j ≤ cap j) :
    let res := greedyExtraLoop cap m L pool
    (∀ j, 0 ≤ res.1 j) ∧ (∀ j ∈ L, res.1 j ≤ cap j - m j) ∧
    (∀ j, j ∉ L → res.1 j = 0) ∧ 0 ≤ res.2 ∧ (L.map res.1).sum + res.2 = pool := by
  induction L generalizing pool with
  | nil => simp [greedyExtraLoop, hpool]
  | cons j rest ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hj, hrest⟩
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (pool - min (cap j - m j) pool) hrest
      (sub_nonneg.mpr (min_le_right _ _)) fun k hk ↦ hm k (by simp [hk])
    dsimp only [greedyExtraLoop]; refine ⟨fun k ↦ by
        split_ifs
        · exact le_min (sub_nonneg.mpr (hm j (by simp))) hpool
        · exact i1 k,
      fun k hk ↦ ?_, fun k hk ↦ ?_, i4, ?_⟩
    · rcases List.mem_cons.mp hk with rfl | hkr; · simp
      · simp only [show k ≠ j from fun he ↦ hj (by rw [← he]; exact hkr), ↓reduceIte]
        exact i2 k hkr
    · simp only [show k ≠ j from fun he ↦ hk (by simp [he]), ↓reduceIte]
      exact i3 k fun hm' ↦ hk (by simp [hm'])
    · have hmap : rest.map (fun k ↦ if k = j then min (cap j - m j) pool else
          (greedyExtraLoop cap m rest (pool - min (cap j - m j) pool)).1 k) =
          rest.map (greedyExtraLoop cap m rest (pool - min (cap j - m j) pool)).1 :=
        List.map_congr_left fun k hk ↦ by
          simp [show k ≠ j from fun he ↦ hj (by rw [← he]; exact hk)]
      rw [List.map_cons, List.sum_cons, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hmap]; linarith
private lemma greedyPeriodAlloc_bounds (inst : CECSPInstance n)
    (e : Fin inst.breakpointIntervalCount) (st : GreedyState n)
    (hrem : ∀ j, 0 ≤ st.remE j) (hpMax : ∀ j, 0 ≤ inst.pMax j)
    (hcap : ∀ j, inst.greedyPeriodAvail e st j →
      st.remE j ≤ (inst.d j - inst.intervalLeft e) * inst.pMax j) :
    (∀ j, inst.greedyPeriodMinReq e st j ≤ inst.greedyPeriodAlloc e st j) ∧
    (∀ j, inst.greedyPeriodAlloc e st j ≤ inst.greedyPeriodMaxCap e st j) ∧
    (∀ j, 0 ≤ inst.greedyPeriodAlloc e st j) ∧ (∀ j, inst.greedyPeriodAlloc e st j ≤ st.remE j) ∧
    (∀ j, ¬ inst.greedyPeriodAvail e st j → inst.greedyPeriodAlloc e st j = 0) ∧
    (∑ j, inst.greedyPeriodMinReq e st j ≤
        inst.P * (inst.intervalRight e - inst.intervalLeft e) →
      ∑ j, inst.greedyPeriodAlloc e st j ≤
        inst.P * (inst.intervalRight e - inst.intervalLeft e)) := by
  classical
  have hpart : ∀ j, 0 ≤ inst.greedyPeriodMinReq e st j ∧
      inst.greedyPeriodMinReq e st j ≤ inst.greedyPeriodMaxCap e st j ∧
      inst.greedyPeriodMaxCap e st j ≤ st.remE j := fun j ↦ by
    by_cases ha : inst.greedyPeriodAvail e st j
    · rw [inst.greedyPeriodMinReq_of_avail ha, inst.greedyPeriodMaxCap_of_avail ha]
      exact ⟨le_max_left _ _, inst.greedyMinReq_le_greedyMaxCap (hrem j) (hpMax j)
        (inst.intervalLeft_lt_intervalRight e).le ha.2.1 (hcap j ha), min_le_left _ _⟩
    · rw [inst.greedyPeriodMinReq_of_not_avail ha, inst.greedyPeriodMaxCap_of_not_avail ha]
      exact ⟨le_rfl, le_rfl, hrem j⟩
  have hex : (∀ j, 0 ≤ inst.greedyPeriodExtra e st j) ∧ (∀ j, inst.greedyPeriodExtra e st j ≤
        inst.greedyPeriodMaxCap e st j - inst.greedyPeriodMinReq e st j) ∧
      (∑ j, inst.greedyPeriodMinReq e st j ≤ inst.P * (inst.intervalRight e - inst.intervalLeft e) →
        ∑ j, inst.greedyPeriodExtra e st j ≤ inst.P * (inst.intervalRight e - inst.intervalLeft e) -
          ∑ j, inst.greedyPeriodMinReq e st j) := by
    dsimp only [greedyPeriodExtra]; split_ifs with hs
    · let p := inst.P * (inst.intervalRight e - inst.intervalLeft e) -
        ∑ j, inst.greedyPeriodMinReq e st j
      obtain ⟨h1, h2, _, _, h5⟩ := greedyExtraLoop_spec (inst.greedyPeriodMaxCap e st)
        (inst.greedyPeriodMinReq e st) inst.eddJobs p inst.eddJobs_nodup (sub_nonneg.mpr hs)
        fun j _ ↦ (hpart j).2.1; refine ⟨h1, fun j ↦ h2 j (inst.mem_eddJobs j), fun _ ↦ ?_⟩
      have hp := (inst.eddJobs_perm_finRange.map (greedyExtraLoop (inst.greedyPeriodMaxCap e st)
        (inst.greedyPeriodMinReq e st) inst.eddJobs p).1).sum_eq
      rw [← Fin.sum_univ_def] at hp; linarith
    · exact ⟨fun _ ↦ le_rfl, fun j ↦ sub_nonneg.mpr (hpart j).2.1, fun h ↦ absurd h hs⟩
  refine ⟨fun j ↦ by dsimp [greedyPeriodAlloc]; linarith [hex.1 j],
    fun j ↦ by dsimp [greedyPeriodAlloc]; linarith [hex.2.1 j],
    fun j ↦ by dsimp [greedyPeriodAlloc]; linarith [(hpart j).1, hex.1 j],
    fun j ↦ by dsimp [greedyPeriodAlloc]; linarith [hex.2.1 j, (hpart j).2.2],
    fun j hna ↦ ?_, fun hno ↦ by
      simp_rw [greedyPeriodAlloc, Finset.sum_add_distrib]; linarith [hex.2.2 hno]⟩
  have h1 : inst.greedyPeriodMinReq e st j ≤ inst.greedyPeriodAlloc e st j := by
    dsimp [greedyPeriodAlloc]; linarith [hex.1 j]
  have h2 : inst.greedyPeriodAlloc e st j ≤ inst.greedyPeriodMaxCap e st j := by
    dsimp [greedyPeriodAlloc]; linarith [hex.2.1 j]
  rw [inst.greedyPeriodMinReq_of_not_avail hna] at h1
  rw [inst.greedyPeriodMaxCap_of_not_avail hna] at h2; exact le_antisymm h2 h1
private lemma emitJobStep_remE (alloc : Fin n → ℝ) (j k : Fin n) (st : GreedyState n) :
    (emitJobStep alloc j st).remE k = if k = j then st.remE j - alloc j else st.remE k := by
  classical
  have hsr : (emitStartStep alloc j st).remE = st.remE := by
    dsimp [emitStartStep]; split_ifs <;> rfl
  dsimp [emitJobStep, emitCompStep]; by_cases hkj : k = j <;> split_ifs <;> simp [hsr, hkj]
private lemma emitEventsLoop_remE (alloc : Fin n → ℝ) (L : List (Fin n)) (st : GreedyState n)
    (hnodup : L.Nodup) : (∀ j ∈ L, (emitEventsLoop alloc L st).remE j = st.remE j - alloc j) ∧
    (∀ j, j ∉ L → (emitEventsLoop alloc L st).remE j = st.remE j) := by
  induction L generalizing st with
  | nil => simp [emitEventsLoop]
  | cons j rest ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hj, hrest⟩
    obtain ⟨i1, i2⟩ := ih (emitJobStep alloc j st) hrest
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rcases List.mem_cons.mp hk with rfl | hkr
      · rw [emitEventsLoop, i2 k hj, emitJobStep_remE]
        exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      · rw [emitEventsLoop, i1 k hkr, emitJobStep_remE,
          ite_eq_right_iff.mpr fun (heq : k = j) ↦ absurd (by rw [← heq]; exact hkr) hj]
    · rw [emitEventsLoop, i2 k (fun hm ↦ hk (by simp [hm])), emitJobStep_remE,
        ite_eq_right_iff.mpr fun (heq : k = j) ↦ absurd (by simp [heq]) hk]
private lemma greedyPeriodStep_remE (inst : CECSPInstance n)
    (e : Fin inst.breakpointIntervalCount) (st : GreedyState n) (j : Fin n) :
    (inst.greedyPeriodStep e st).remE j = st.remE j - inst.greedyPeriodAlloc e st j :=
  (emitEventsLoop_remE (inst.greedyPeriodAlloc e st) inst.eddJobs st inst.eddJobs_nodup).1 j
    (inst.mem_eddJobs j)
/-- Loop invariant linking remaining energy, start/completion flags, and strict precedence. -/
def GreedyEventInv (inst : CECSPInstance n) (st : GreedyState n) : Prop :=
  (∀ j, 0 ≤ st.remE j ∧ st.remE j ≤ inst.E j) ∧ (∀ j, st.started j = true ↔ st.remE j < inst.E j) ∧
  (∀ j, st.completed j = true ↔ st.remE j = 0) ∧ st.events.Nodup ∧
  (∀ j, startEvent j ∈ st.events ↔ st.started j = true) ∧
  (∀ j, compEvent j ∈ st.events ↔ st.completed j = true) ∧
  (∀ j, st.completed j = true → ∃ (a b : ℕ) (ha : a < st.events.length)
    (hb : b < st.events.length), a < b ∧ st.events[a]'ha = startEvent j ∧
    st.events[b]'hb = compEvent j)
private lemma nodup_append_singleton {α : Type*} {L : List α} {x : α}
    (hL : L.Nodup) (hx : x ∉ L) : (L ++ [x]).Nodup :=
  List.nodup_append.mpr ⟨hL, List.nodup_singleton _, fun a ha b hb hab ↦ by
    rw [List.mem_singleton] at hb; subst hb; subst hab; exact hx ha⟩
private lemma ord_append {α : Type*} {L xs : List α} {u v : α}
    (h : ∃ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a < b ∧ L[a]'ha = u ∧ L[b]'hb = v) :
    ∃ (a b : ℕ) (ha : a < (L ++ xs).length) (hb : b < (L ++ xs).length),
      a < b ∧ (L ++ xs)[a]'ha = u ∧ (L ++ xs)[b]'hb = v := by
  obtain ⟨a, b, ha, hb, hab, hea, heb⟩ := h
  exact ⟨a, b, Nat.lt_of_lt_of_le ha (by simp), Nat.lt_of_lt_of_le hb (by simp), hab,
    by rwa [List.getElem_append_left ha], by rwa [List.getElem_append_left hb]⟩
private abbrev EmitStartPost (inst : CECSPInstance n) (alloc : Fin n → ℝ) (j : Fin n)
    (st st₁ : GreedyState n) : Prop :=
  st₁.remE = st.remE ∧ st₁.completed = st.completed ∧
  (st₁.started j = true ↔ st.remE j - alloc j < inst.E j) ∧
  (∀ k, k ≠ j → st₁.started k = st.started k) ∧ st₁.events.Nodup ∧
  (∀ k, startEvent k ∈ st₁.events ↔ st₁.started k = true) ∧
  (∀ k, compEvent k ∈ st₁.events ↔ st₁.completed k = true) ∧
  (∀ k, st₁.completed k = true → ∃ (a b : ℕ) (ha : a < st₁.events.length)
    (hb : b < st₁.events.length), a < b ∧ st₁.events[a]'ha = startEvent k ∧
    st₁.events[b]'hb = compEvent k)
private lemma emitStartStep_preserves {inst : CECSPInstance n} {alloc : Fin n → ℝ} {j : Fin n}
    {st : GreedyState n} (hinv : GreedyEventInv inst st) (h0 : 0 ≤ alloc j) :
    EmitStartPost inst alloc j st (emitStartStep alloc j st) := by
  classical
  rcases hinv with ⟨hrem, hstart, hcomp, hnodup, hmemS, hmemC, hord⟩; dsimp only [emitStartStep]
  by_cases hs : 0 < alloc j ∧ st.started j = false
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
    have hreq : st.remE j = inst.E j :=
      le_antisymm (hrem j).2 (not_lt.mp fun hlt ↦ by rw [(hstart j).mpr hlt] at hs; cases hs.2)
    refine ⟨rfl, rfl, ⟨fun _ ↦ by linarith [hs.1], fun _ ↦ by simp⟩, fun k hk ↦ by simp [hk],
      nodup_append_singleton hnodup (fun hm ↦ by
        have hst := (hmemS j).mp hm; rw [hs.2] at hst; cases hst),
      fun k ↦ by by_cases hkj : k = j <;> simp [hkj, List.mem_append, startEvent_injective.ne,
        hmemS k], fun k ↦ by simp [List.mem_append, hmemC k], fun k hk ↦ ord_append (hord k hk)⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
    refine ⟨rfl, rfl, ?_, fun _ _ ↦ rfl, hnodup, hmemS, hmemC, hord⟩
    by_cases hstj : st.started j = true
    · exact ⟨fun _ ↦ by linarith [(hstart j).mp hstj], fun _ ↦ hstj⟩
    · have hsf : st.started j = false := Bool.eq_false_iff.mpr hstj
      have hal0 : alloc j = 0 := le_antisymm (not_lt.mp fun hp ↦ hs ⟨hp, hsf⟩) h0
      have hreq : st.remE j = inst.E j :=
        le_antisymm (hrem j).2 (not_lt.mp fun hlt ↦ hstj ((hstart j).mpr hlt))
      simp [hsf, hal0, hreq]
private lemma emitCompStep_preserves {inst : CECSPInstance n} (hE : ∀ j, 0 < inst.E j)
    {alloc : Fin n → ℝ} {j : Fin n} {st st₁ : GreedyState n}
    (hrem : ∀ k, 0 ≤ st.remE k ∧ st.remE k ≤ inst.E k)
    (hstart : ∀ k, st.started k = true ↔ st.remE k < inst.E k)
    (hcomp : ∀ k, st.completed k = true ↔ st.remE k = 0)
    (h0 : 0 ≤ alloc j) (hle : alloc j ≤ st.remE j) (h1 : EmitStartPost inst alloc j st st₁) :
    GreedyEventInv inst (emitCompStep alloc j st₁) := by
  classical
  rcases h1 with ⟨hr1, hc1, hsj, hso, hnd, hmS, hmC, hord⟩; dsimp only [emitCompStep]; rw [hr1]
  have hrem' : ∀ k, 0 ≤ (if k = j then st.remE j - alloc j else st.remE k) ∧
      (if k = j then st.remE j - alloc j else st.remE k) ≤ inst.E k := fun k ↦ by
    split_ifs with hkj
    · subst hkj; exact ⟨sub_nonneg.mpr hle, by linarith [(hrem k).2, h0]⟩
    · exact hrem k
  have hstart' : ∀ k, st₁.started k = true ↔
      (if k = j then st.remE j - alloc j else st.remE k) < inst.E k := fun k ↦ by
    split_ifs with hkj
    · subst hkj; exact hsj
    · rw [hso k hkj]; exact hstart k
  by_cases hc : st.remE j - alloc j = 0 ∧ st₁.completed j = false
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    refine ⟨hrem', hstart', fun k ↦ ?_, nodup_append_singleton hnd fun hm ↦ ?_,
      fun k ↦ by simp [List.mem_append, hmS k], fun k ↦ ?_, fun k hk ↦ ?_⟩
    · dsimp only; split_ifs
      · simp [hc.1]
      · rw [hc1]; exact hcomp k
    · have hct := (hmC j).mp hm; rw [hc.2] at hct; cases hct
    · dsimp only; by_cases hkj : k = j
      · subst hkj; simp [List.mem_append]
      · simp [hkj, List.mem_append, compEvent_injective.ne hkj, hmC k]
    · dsimp only at hk ⊢; by_cases hkj : k = j
      · subst hkj; obtain ⟨a, ha, hea⟩ :=
          List.mem_iff_getElem.mp ((hmS k).mpr (hsj.mpr (by rw [hc.1]; exact hE k)))
        exact ⟨a, st₁.events.length, Nat.lt_of_lt_of_le ha (by simp), by simp, ha,
          by rwa [List.getElem_append_left ha], by simp⟩
      · simp only [hkj, ↓reduceIte] at hk; exact ord_append (hord k hk)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    refine ⟨hrem', hstart', fun k ↦ ?_, hnd, hmS, hmC, hord⟩
    dsimp only; split_ifs with hkj
    · rw [hkj]; by_cases hcj : st₁.completed j = true
      · exact ⟨fun _ ↦ by linarith [(hcomp j).mp (hc1 ▸ hcj)], fun _ ↦ hcj⟩
      · have hcf : st₁.completed j = false := Bool.eq_false_iff.mpr hcj
        simp [hcf, show st.remE j - alloc j ≠ 0 from fun hz ↦ hc ⟨hz, hcf⟩]
    · rw [hc1]; exact hcomp k
private lemma emitJobStep_preserves_eventInv {inst : CECSPInstance n}
    (hE : ∀ j : Fin n, 0 < inst.E j) {alloc : Fin n → ℝ} {j : Fin n} {st : GreedyState n}
    (hinv : GreedyEventInv inst st) (h0 : 0 ≤ alloc j) (hle : alloc j ≤ st.remE j) :
    GreedyEventInv inst (emitJobStep alloc j st) :=
  emitCompStep_preserves hE hinv.1 hinv.2.1 hinv.2.2.1 h0 hle (emitStartStep_preserves hinv h0)
private lemma emitEventsLoop_preserves_eventInv {inst : CECSPInstance n}
    (hE : ∀ j : Fin n, 0 < inst.E j) (alloc : Fin n → ℝ) (L : List (Fin n)) (st : GreedyState n)
    (hnodup : L.Nodup) (hinv : GreedyEventInv inst st) (h0 : ∀ j ∈ L, 0 ≤ alloc j)
    (hle : ∀ j ∈ L, alloc j ≤ st.remE j) : GreedyEventInv inst (emitEventsLoop alloc L st) := by
  induction L generalizing st with
  | nil => exact hinv
  | cons j rest ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hj_not, hnodup_rest⟩; refine ih _ hnodup_rest
      (emitJobStep_preserves_eventInv hE hinv (h0 j (by simp)) (hle j (by simp)))
      (fun k hk ↦ h0 k (by simp [hk])) fun k hk ↦ ?_
    rw [emitJobStep_remE, ite_eq_right_iff.mpr fun (heq : k = j) ↦
      absurd (by rw [← heq]; exact hk) hj_not]; exact hle k (by simp [hk])
private noncomputable def greedyTimeAt (inst : CECSPInstance n)
    (hpos : 0 < inst.breakpointIntervalCount) (k : ℕ) : ℝ :=
  if k = 0 then inst.intervalLeft ⟨0, hpos⟩
  else inst.intervalRight ⟨min (k - 1) (inst.breakpointIntervalCount - 1), by omega⟩
private lemma greedyTimeAt_lt (inst : CECSPInstance n) (hpos : 0 < inst.breakpointIntervalCount)
    {k : ℕ} (hk : k < inst.breakpointIntervalCount) :
    inst.greedyTimeAt hpos k = inst.intervalLeft ⟨k, hk⟩ := by
  cases k with
  | zero => simp [greedyTimeAt]
  | succ k => simp only [greedyTimeAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      min_eq_left (by omega : k ≤ inst.breakpointIntervalCount - 1)]; rfl
private lemma greedyTimeAt_succ (inst : CECSPInstance n) (hpos : 0 < inst.breakpointIntervalCount)
    {k : ℕ} (hk : k < inst.breakpointIntervalCount) :
    inst.greedyTimeAt hpos (k + 1) = inst.intervalRight ⟨k, hk⟩ := by
  simp only [greedyTimeAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    min_eq_left (Nat.le_sub_one_of_lt hk)]
private lemma E_eq_zero_of_r_eq_d {inst : CECSPInstance n} (hw : inst.IsWellFormed)
    (hcap : ∀ j, inst.E j ≤ (inst.d j - inst.r j) * inst.pMax j)
    {j : Fin n} (heq : inst.r j = inst.d j) : inst.E j = 0 := by
  have := hw.E_nonneg j; have := hcap j; rw [heq, sub_self, zero_mul] at *; linarith
private lemma greedyRunUpTo_energy_inv (inst : CECSPInstance n) (hw : inst.IsWellFormed)
    (hrd : ∀ j, inst.r j ≤ inst.d j) (hcap : ∀ j, inst.E j ≤ (inst.d j - inst.r j) * inst.pMax j)
    (hpos : 0 < inst.breakpointIntervalCount) :
    ∀ k ≤ inst.breakpointIntervalCount, ∀ j : Fin n,
      (0 ≤ (inst.greedyRunUpTo k).remE j ∧ (inst.greedyRunUpTo k).remE j ≤ inst.E j) ∧
      (inst.greedyTimeAt hpos k ≤ inst.r j → (inst.greedyRunUpTo k).remE j = inst.E j) ∧
      (inst.greedyTimeAt hpos k ≤ inst.d j → (inst.greedyRunUpTo k).remE j ≤
        (inst.d j - max (inst.r j) (inst.greedyTimeAt hpos k)) * inst.pMax j) ∧
      (inst.d j ≤ inst.greedyTimeAt hpos k → (inst.greedyRunUpTo k).remE j = 0) := by
  intro k hk; induction k with
  | zero =>
    intro j; rw [greedyRunUpTo, greedyInitState, greedyTimeAt_lt inst hpos hpos]
    rcases eq_or_lt_of_le (hrd j) with heq | hlt
    · have hE0 := E_eq_zero_of_r_eq_d hw hcap heq
      refine ⟨⟨hw.E_nonneg j, le_rfl⟩, fun _ ↦ rfl, fun hd ↦ ?_, fun _ ↦ hE0⟩
      dsimp only; rw [hE0]; exact mul_nonneg (sub_nonneg.mpr (max_le (hrd j) hd)) (hw.pMax_nonneg j)
    · refine ⟨⟨hw.E_nonneg j, le_rfl⟩, fun _ ↦ rfl, fun _ ↦ ?_,
        fun hd ↦ by linarith [inst.intervalLeft_zero_le_r hpos hlt]⟩
      rw [max_eq_left (inst.intervalLeft_zero_le_r hpos hlt)]; exact hcap j
  | succ k ih =>
    have ihk := ih (Nat.le_of_lt hk); let e : Fin inst.breakpointIntervalCount := ⟨k, hk⟩
    let st := inst.greedyRunUpTo k; have ht_prev := greedyTimeAt_lt inst hpos hk
    have ht_next := greedyTimeAt_succ inst hpos hk
    have hal := greedyPeriodAlloc_bounds inst e st (fun j ↦ (ihk j).1.1) hw.pMax_nonneg
      fun j ha ↦ by
        have hbd := (ihk j).2.2.1
          (by rw [ht_prev]; exact (inst.intervalLeft_lt_intervalRight e).le.trans ha.2.1)
        rwa [ht_prev, max_eq_right ha.1] at hbd
    intro j; rw [greedyRunUpTo_succ_of_lt inst hk, greedyPeriodStep_remE inst e st j, ht_next]
    have h0_le : 0 ≤ st.remE j - inst.greedyPeriodAlloc e st j := sub_nonneg.mpr (hal.2.2.2.1 j)
    have hle_E : st.remE j - inst.greedyPeriodAlloc e st j ≤ inst.E j := by
      linarith [(ihk j).1.2, hal.2.2.1 j]
    rcases eq_or_lt_of_le (hrd j) with heq | hlt
    · have hE0 := E_eq_zero_of_r_eq_d hw hcap heq
      have h0 : st.remE j - inst.greedyPeriodAlloc e st j = 0 := by linarith [(ihk j).1.2]
      refine ⟨⟨h0_le, hle_E⟩, fun _ ↦ by linarith, fun hd ↦ ?_, fun _ ↦ h0⟩
      rw [h0]; exact mul_nonneg (sub_nonneg.mpr (max_le (hrd j) hd)) (hw.pMax_nonneg j)
    refine ⟨⟨h0_le, hle_E⟩, fun hr ↦ ?_, fun hd ↦ ?_, fun hd ↦ ?_⟩
    · have hna : ¬ inst.greedyPeriodAvail e st j := fun ha ↦ by
        linarith [ha.1, inst.intervalLeft_lt_intervalRight e, hr]
      rw [hal.2.2.2.2.1 j hna, sub_zero]
      exact (ihk j).2.1 (by rw [ht_prev]; exact (inst.intervalLeft_lt_intervalRight e).le.trans hr)
    · rcases le_or_gt (inst.intervalRight e) (inst.r j) with hle_r | hgt_r
      · have hna : ¬ inst.greedyPeriodAvail e st j := fun ha ↦ by
          linarith [ha.1, inst.intervalLeft_lt_intervalRight e, hle_r]
        rw [hal.2.2.2.2.1 j hna, sub_zero, (ihk j).2.1
          (by rw [ht_prev]; exact (inst.intervalLeft_lt_intervalRight e).le.trans hle_r),
          max_eq_left hle_r]; exact hcap j
      · have hc := inst.r_le_intervalLeft_and_intervalRight_le_d_of_overlap hlt hgt_r
          (lt_of_lt_of_le (inst.intervalLeft_lt_intervalRight e) hd); rw [max_eq_right hgt_r.le]
        by_cases hpos' : 0 < st.remE j
        · have hm := hal.1 j
          rw [inst.greedyPeriodMinReq_of_avail ⟨hc.1, hc.2, hpos'⟩, greedyMinReq_def] at hm
          linarith [(le_max_right (0 : ℝ) _).trans hm]
        · have hz : st.remE j = 0 := le_antisymm (not_lt.mp hpos') (ihk j).1.1
          have ha0 : inst.greedyPeriodAlloc e st j = 0 := by linarith [hal.2.2.1 j, hal.2.2.2.1 j]
          rw [hz, ha0, sub_zero]; exact mul_nonneg (sub_nonneg.mpr hd) (hw.pMax_nonneg j)
    · rcases lt_or_ge (inst.intervalLeft e) (inst.d j) with hds | hds
      · have hc := inst.r_le_intervalLeft_and_intervalRight_le_d_of_overlap hlt
          (lt_of_lt_of_le hlt hd) hds; by_cases hpos' : 0 < st.remE j
        · have hm := hal.1 j
          rw [inst.greedyPeriodMinReq_of_avail ⟨hc.1, hc.2, hpos'⟩, le_antisymm hc.2 hd,
            inst.greedyMinReq_at_deadline (ihk j).1.1] at hm; linarith [hal.2.2.2.1 j]
        · have hz : st.remE j = 0 := le_antisymm (not_lt.mp hpos') (ihk j).1.1
          linarith [hal.2.2.1 j, hal.2.2.2.1 j]
      · have hz := (ihk j).2.2.2 (by rwa [ht_prev]); linarith [hal.2.2.1 j, hal.2.2.2.1 j]
/-- For every period `e`, `greedyAllocAt e j` obeys mandatory, capacity, nonnegativity, and
remaining-work bounds. -/
theorem greedyAllocAt_bounds (inst : CECSPInstance n) (hw : inst.IsWellFormed)
    (hrd : ∀ j, inst.r j ≤ inst.d j) (hcap : ∀ j, inst.E j ≤ (inst.d j - inst.r j) * inst.pMax j)
    (e : Fin inst.breakpointIntervalCount) : let st := inst.greedyRunUpTo e.val
    (∀ j, inst.greedyPeriodMinReq e st j ≤ inst.greedyAllocAt e j) ∧
    (∀ j, inst.greedyAllocAt e j ≤ inst.greedyPeriodMaxCap e st j) ∧
    (∀ j, 0 ≤ inst.greedyAllocAt e j) ∧ (∀ j, inst.greedyAllocAt e j ≤ st.remE j) ∧
    (∀ j, ¬ inst.greedyPeriodAvail e st j → inst.greedyAllocAt e j = 0) ∧
    (∑ j, inst.greedyPeriodMinReq e st j ≤ inst.P * (inst.intervalRight e - inst.intervalLeft e) →
      ∑ j, inst.greedyAllocAt e j ≤ inst.P * (inst.intervalRight e - inst.intervalLeft e)) := by
  have hpos : 0 < inst.breakpointIntervalCount :=
    Nat.pos_of_ne_zero fun h0 ↦ by have hlt := e.isLt; omega
  have hinv := inst.greedyRunUpTo_energy_inv hw hrd hcap hpos e.val e.isLt.le
  exact greedyPeriodAlloc_bounds inst e (inst.greedyRunUpTo e.val) (fun j ↦ (hinv j).1.1)
    hw.pMax_nonneg fun j ha ↦ by
      have ht := greedyTimeAt_lt inst hpos e.isLt; have hbd := (hinv j).2.2.1
        (by rw [ht]; exact (inst.intervalLeft_lt_intervalRight e).le.trans ha.2.1)
      rwa [ht, max_eq_right ha.1] at hbd
/-- At completion of the greedy loop, every job has zero remaining resource requirement. -/
theorem greedyFinalState_remE_eq_zero (inst : CECSPInstance n) (hw : inst.IsWellFormed)
    (hrd : ∀ j, inst.r j ≤ inst.d j) (hcap : ∀ j, inst.E j ≤ (inst.d j - inst.r j) * inst.pMax j)
    (j : Fin n) : inst.greedyFinalState.remE j = 0 := by
  rcases eq_or_lt_of_le (hrd j) with heq | hlt
  · have hE0 := E_eq_zero_of_r_eq_d hw hcap heq; by_cases hpos : 0 < inst.breakpointIntervalCount
    · have hinv := inst.greedyRunUpTo_energy_inv hw hrd hcap hpos inst.breakpointIntervalCount
        le_rfl j; change (inst.greedyRunUpTo inst.breakpointIntervalCount).remE j = 0
      linarith [hinv.1.1, hinv.1.2]
    · simp [greedyFinalState, Nat.eq_zero_of_not_pos hpos, greedyRunUpTo, greedyInitState, hE0]
  · have hpos := inst.breakpointIntervalCount_pos_of_r_lt_d hlt
    exact (inst.greedyRunUpTo_energy_inv hw hrd hcap hpos inst.breakpointIntervalCount
      le_rfl j).2.2.2 (by
      simpa [greedyTimeAt, hpos.ne'] using inst.d_le_intervalRight_last hpos hlt)
private lemma greedyRunUpTo_eventInv (inst : CECSPInstance n) (hw : inst.IsWellFormed)
    (hE : ∀ j, 0 < inst.E j) (hrd : ∀ j, inst.r j < inst.d j)
    (hcap : ∀ j, inst.E j ≤ (inst.d j - inst.r j) * inst.pMax j) :
    ∀ k ≤ inst.breakpointIntervalCount, GreedyEventInv inst (inst.greedyRunUpTo k) := by
  intro k hk; induction k with
  | zero =>
    refine ⟨fun j ↦ ⟨(hE j).le, le_rfl⟩, fun j ↦ by simp [greedyRunUpTo, greedyInitState],
      fun j ↦ ?_, List.nodup_nil, fun j ↦ by simp [greedyRunUpTo, greedyInitState],
      fun j ↦ by simp [greedyRunUpTo, greedyInitState],
      fun j h ↦ by simp [greedyRunUpTo, greedyInitState] at h⟩
    dsimp [greedyRunUpTo, greedyInitState]; simp [(hE j).ne']
  | succ k ih =>
    rw [greedyRunUpTo_succ_of_lt inst hk, greedyPeriodStep]
    have hbds := inst.greedyAllocAt_bounds hw (fun j ↦ (hrd j).le) hcap ⟨k, hk⟩
    exact emitEventsLoop_preserves_eventInv hE _ inst.eddJobs _ inst.eddJobs_nodup
      (ih (Nat.le_of_lt hk)) (fun j _ ↦ hbds.2.2.1 j) (fun j _ ↦ hbds.2.2.2.1 j)
/-- After all periods, `greedyFinalState.events` is duplicate-free, has length `2 * n`, is a
permutation of `List.finRange (2 * n)`, and places each `startEvent j` before `compEvent j`. -/
theorem greedyFinalState_events_valid (inst : CECSPInstance n) (hw : inst.IsWellFormed)
    (hE : ∀ j, 0 < inst.E j) (hrd : ∀ j, inst.r j < inst.d j)
    (hcap : ∀ j, inst.E j ≤ (inst.d j - inst.r j) * inst.pMax j) :
    inst.greedyFinalState.events.Nodup ∧ inst.greedyFinalState.events.Perm (List.finRange (2 * n)) ∧
    inst.greedyFinalState.events.length = 2 * n ∧ ∀ j : Fin n, ∃ (a b : ℕ)
      (ha : a < inst.greedyFinalState.events.length) (hb : b < inst.greedyFinalState.events.length),
      a < b ∧ inst.greedyFinalState.events[a]'ha = startEvent j ∧
      inst.greedyFinalState.events[b]'hb = compEvent j := by
  obtain ⟨_, hstart, hcomp, hnodup, hmemS, hmemC, hord⟩ :=
    inst.greedyRunUpTo_eventInv hw hE hrd hcap inst.breakpointIntervalCount le_rfl
  have hrem0 : ∀ j : Fin n, (inst.greedyRunUpTo inst.breakpointIntervalCount).remE j = 0 :=
    fun j ↦ inst.greedyFinalState_remE_eq_zero hw (fun k ↦ (hrd k).le) hcap j
  have hperm : inst.greedyFinalState.events.Perm (List.finRange (2 * n)) :=
    (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange (2 * n))).mpr fun i ↦
      ⟨fun _ ↦ List.mem_finRange i, fun _ ↦ by
        rcases event_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact (hmemS j).mpr ((hstart j).mpr (by rw [hrem0 j]; exact hE j))
        · exact (hmemC j).mpr ((hcomp j).mpr (hrem0 j))⟩
  exact ⟨hnodup, hperm, hperm.length_eq.trans List.length_finRange,
    fun j ↦ hord j ((hcomp j).mpr (hrem0 j))⟩
/-- Canonical valid `CEventOrder n` extracted from the greedy preprocessing algorithm. -/
noncomputable def greedyEventOrder (inst : CECSPInstance n) (hw : inst.IsWellFormed)
    (hE : ∀ j, 0 < inst.E j) (hrd : ∀ j, inst.r j < inst.d j)
    (hcap : ∀ j, inst.E j ≤ (inst.d j - inst.r j) * inst.pMax j) : CEventOrder n :=
  let hvalid := inst.greedyFinalState_events_valid hw hE hrd hcap
  let eventAtMap : Fin (2 * n) → Fin (2 * n) :=
    fun e ↦ inst.greedyFinalState.events[e.val]'(by have := hvalid.2.2.1; omega)
  have hbij : Function.Bijective eventAtMap := (Fintype.bijective_iff_injective_and_card
    eventAtMap).mpr ⟨fun e₁ e₂ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hvalid.1).mp h), rfl⟩
  let posEquiv := (Equiv.ofBijective eventAtMap hbij).symm
  { toPos := posEquiv
    start_lt_comp := fun j ↦ by
      obtain ⟨a, b, ha, hb, hab, hea, heb⟩ := hvalid.2.2.2 j
      have hpS : posEquiv (startEvent j) = ⟨a, by have := hvalid.2.2.1; omega⟩ :=
        (Equiv.ofBijective eventAtMap hbij).symm_apply_eq.mpr hea.symm
      have hpC : posEquiv (compEvent j) = ⟨b, by have := hvalid.2.2.1; omega⟩ :=
        (Equiv.ofBijective eventAtMap hbij).symm_apply_eq.mpr heb.symm
      rw [hpS, hpC]; exact hab }
@[simp] theorem greedyEventOrder_eventAt (inst : CECSPInstance n) (hw : inst.IsWellFormed)
    (hE : ∀ j, 0 < inst.E j) (hrd : ∀ j, inst.r j < inst.d j)
    (hcap : ∀ j, inst.E j ≤ (inst.d j - inst.r j) * inst.pMax j) (e : Fin (2 * n)) :
    (inst.greedyEventOrder hw hE hrd hcap).eventAt e = inst.greedyFinalState.events[e.val]'(by
      have hlen := (inst.greedyFinalState_events_valid hw hE hrd hcap).2.2.1; omega) := by
  rw [CEventOrder.eventAt_def, greedyEventOrder]; rfl
end GreedyProofs
/-! ### Relaxed schedule soundness when Step 1 never overflows -/
section GreedyRelaxedSoundness
variable {n : ℕ} (inst : CECSPInstance n)
/-- Piecewise-constant schedule with `S_j = r_j`, `C_j = \bar{d}_j` from `greedyAllocAt`. -/
noncomputable def greedyRelaxedSchedule : CECSPSchedule n where
  S j := inst.r j; C j := inst.d j
  p j τ := ∑ e : Fin inst.breakpointIntervalCount,
    Set.indicator (Set.Ico (inst.intervalLeft e) (inst.intervalRight e))
      (fun _ ↦ inst.greedyAllocAt e j / (inst.intervalRight e - inst.intervalLeft e)) τ
@[simp] lemma greedyRelaxedSchedule_S (j : Fin n) : inst.greedyRelaxedSchedule.S j = inst.r j := rfl
@[simp] lemma greedyRelaxedSchedule_C (j : Fin n) : inst.greedyRelaxedSchedule.C j = inst.d j := rfl
@[simp] lemma greedyRelaxedSchedule_p (j : Fin n) (τ : ℝ) :
    inst.greedyRelaxedSchedule.p j τ = ∑ e : Fin inst.breakpointIntervalCount,
      Set.indicator (Set.Ico (inst.intervalLeft e) (inst.intervalRight e))
        (fun _ ↦ inst.greedyAllocAt e j / (inst.intervalRight e - inst.intervalLeft e)) τ := rfl
private lemma greedyRelaxedSchedule_p_eq_on_Ico {j : Fin n} {e : Fin inst.breakpointIntervalCount}
    {τ : ℝ} (hτ : τ ∈ Set.Ico (inst.intervalLeft e) (inst.intervalRight e)) :
    inst.greedyRelaxedSchedule.p j τ =
      inst.greedyAllocAt e j / (inst.intervalRight e - inst.intervalLeft e) := by
  rw [greedyRelaxedSchedule_p, Finset.sum_eq_single e]; · rw [Set.indicator_of_mem hτ]
  · intro e' _ hne; rw [Set.indicator_of_notMem
      (Set.disjoint_left.mp (inst.pairwiseDisjoint_Ico_breakpoint hne.symm) hτ)]
  · intro hnot; exact absurd (Finset.mem_univ e) hnot
private lemma greedyRelaxedSchedule_p_eq_zero {j : Fin n} {τ : ℝ}
    (hnone : ¬ ∃ e : Fin inst.breakpointIntervalCount,
      τ ∈ Set.Ico (inst.intervalLeft e) (inst.intervalRight e)) :
    inst.greedyRelaxedSchedule.p j τ = 0 := by
  rw [greedyRelaxedSchedule_p]
  exact Finset.sum_eq_zero fun e _ ↦ by rw [Set.indicator_of_notMem (fun hm ↦ hnone ⟨e, hm⟩)]
private lemma greedyAllocAt_le_pMax_mul (hw : inst.IsWellFormed) (hrd : ∀ j, inst.r j ≤ inst.d j)
    (hcap : ∀ j, inst.E j ≤ (inst.d j - inst.r j) * inst.pMax j)
    (e : Fin inst.breakpointIntervalCount) (j : Fin n) :
    inst.greedyAllocAt e j ≤ inst.pMax j * (inst.intervalRight e - inst.intervalLeft e) := by
  have h1 := (inst.greedyAllocAt_bounds hw hrd hcap e).2.1 j
  by_cases ha : inst.greedyPeriodAvail e (inst.greedyRunUpTo e.val) j
  · rw [inst.greedyPeriodMaxCap_of_avail ha] at h1; exact h1.trans (min_le_right _ _)
  · rw [inst.greedyPeriodMaxCap_of_not_avail ha] at h1
    exact h1.trans (mul_nonneg (hw.pMax_nonneg j)
      (sub_pos.mpr (inst.intervalLeft_lt_intervalRight e)).le)
/-- Total greedy energy allocated to each job across all breakpoint periods equals `E_j`. -/
theorem sum_greedyAllocAt_eq_E (hw : inst.IsWellFormed) (hrd : ∀ j, inst.r j ≤ inst.d j)
    (hcap : ∀ j, inst.E j ≤ (inst.d j - inst.r j) * inst.pMax j) (j : Fin n) :
    (∑ e : Fin inst.breakpointIntervalCount, inst.greedyAllocAt e j) = inst.E j := by
  have hk : ∀ k ≤ inst.breakpointIntervalCount, (inst.greedyRunUpTo k).remE j +
      (∑ e : Fin inst.breakpointIntervalCount, if e.val < k then inst.greedyAllocAt e j else 0) =
        inst.E j := by
    intro k hk; induction k with
    | zero => simp [greedyRunUpTo, greedyInitState]
    | succ k ih =>
      let e₀ : Fin inst.breakpointIntervalCount := ⟨k, hk⟩
      have hrem : (inst.greedyRunUpTo (k + 1)).remE j =
          (inst.greedyRunUpTo k).remE j - inst.greedyAllocAt e₀ j := by
        rw [greedyRunUpTo_succ_of_lt inst hk]; exact greedyPeriodStep_remE inst e₀ _ j
      have hsplit : (∑ e : Fin inst.breakpointIntervalCount,
          if e.val < k + 1 then inst.greedyAllocAt e j else 0) = inst.greedyAllocAt e₀ j +
          ∑ e : Fin inst.breakpointIntervalCount,
            if e.val < k then inst.greedyAllocAt e j else 0 := by
        rw [show inst.greedyAllocAt e₀ j = ∑ e : Fin inst.breakpointIntervalCount,
            if e = e₀ then inst.greedyAllocAt e j else 0 from by simp, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_; by_cases he : e = e₀
        · subst he; simp [e₀]
        · have hne : e.val ≠ k := fun hv ↦ he (Fin.ext hv)
          have hiff : e.val < k + 1 ↔ e.val < k := by omega
          simp [he, hiff]
      linarith [ih (Nat.le_of_lt hk)]
  simpa [show (inst.greedyRunUpTo inst.breakpointIntervalCount).remE j = 0 from
      inst.greedyFinalState_remE_eq_zero hw hrd hcap j, Fin.isLt] using
    hk inst.breakpointIntervalCount le_rfl
/-- **Relaxed schedule soundness when Step 1 never overflows**: `inst.greedyRelaxedSchedule` is a
lower-bound-relaxed feasible schedule. -/
theorem isRelaxedFeasibleSchedule_greedyRelaxedSchedule (hw : inst.IsWellFormed)
    (hrd : ∀ j, inst.r j ≤ inst.d j) (hcap : ∀ j, inst.E j ≤ (inst.d j - inst.r j) * inst.pMax j)
    (hno_overflow : ∀ e : Fin inst.breakpointIntervalCount,
      ∑ j : Fin n, inst.greedyPeriodMinReq e (inst.greedyRunUpTo e.val) j ≤
        inst.P * (inst.intervalRight e - inst.intervalLeft e)) :
    inst.IsRelaxedFeasibleSchedule inst.greedyRelaxedSchedule := by
  rw [isRelaxedFeasibleSchedule_iff]; refine ⟨fun j ↦ ?_, hrd, fun j ↦ ?_, fun _ ↦ le_rfl,
    fun _ ↦ le_rfl, fun j τ hτ ↦ ?_, fun j τ _ ↦ ?_, fun τ ↦ ?_⟩
  · dsimp only [greedyRelaxedSchedule]; exact integrable_finsetSum Finset.univ fun e _ ↦
      (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico
  · dsimp only [greedyRelaxedSchedule]; rw [integral_finsetSum Finset.univ fun e _ ↦
      (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico]
    simp_rw [fun e : Fin inst.breakpointIntervalCount ↦ show (∫ τ, Set.indicator (Set.Ico
          (inst.intervalLeft e) (inst.intervalRight e)) (fun _ : ℝ ↦
            inst.greedyAllocAt e j / (inst.intervalRight e - inst.intervalLeft e)) τ) =
          inst.greedyAllocAt e j from by
        have hdt := sub_pos.mpr (inst.intervalLeft_lt_intervalRight e)
        rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
          Real.volume_real_Ico_of_le (inst.intervalLeft_lt_intervalRight e).le]
        field_simp [hdt.ne']]
    exact inst.sum_greedyAllocAt_eq_E hw hrd hcap j
  · rw [greedyRelaxedSchedule_p]; refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases hm : τ ∈ Set.Ico (inst.intervalLeft e) (inst.intervalRight e)
    · rw [Set.indicator_of_mem hm]
      by_cases ha : inst.greedyPeriodAvail e (inst.greedyRunUpTo e.val) j
      · simp only [greedyRelaxedSchedule_S, greedyRelaxedSchedule_C] at hτ
        rcases hτ with hlt | hge <;> [linarith [ha.1, hm.1]; linarith [ha.2.1, hm.2]]
      · rw [(inst.greedyAllocAt_bounds hw hrd hcap e).2.2.2.2.1 j ha, zero_div]
    · rw [Set.indicator_of_notMem hm]
  · by_cases hex : ∃ e, τ ∈ Set.Ico (inst.intervalLeft e) (inst.intervalRight e)
    · rcases hex with ⟨e, hτe⟩; rw [inst.greedyRelaxedSchedule_p_eq_on_Ico hτe]
      have hdt := sub_pos.mpr (inst.intervalLeft_lt_intervalRight e)
      exact ⟨div_nonneg ((inst.greedyAllocAt_bounds hw hrd hcap e).2.2.1 j) hdt.le,
        (div_le_iff₀ hdt).mpr (inst.greedyAllocAt_le_pMax_mul hw hrd hcap e j)⟩
    · rw [inst.greedyRelaxedSchedule_p_eq_zero hex]; exact ⟨le_rfl, hw.pMax_nonneg j⟩
  · by_cases hex : ∃ e, τ ∈ Set.Ico (inst.intervalLeft e) (inst.intervalRight e)
    · rcases hex with ⟨e, hτe⟩; have hdt := sub_pos.mpr (inst.intervalLeft_lt_intervalRight e)
      simp_rw [show ∀ j, inst.greedyRelaxedSchedule.p j τ =
          inst.greedyAllocAt e j / (inst.intervalRight e - inst.intervalLeft e) from
        fun j ↦ inst.greedyRelaxedSchedule_p_eq_on_Ico hτe, ← Finset.sum_div]
      exact (div_le_iff₀ hdt).mpr
        ((inst.greedyAllocAt_bounds hw hrd hcap e).2.2.2.2.2 (hno_overflow e))
    · simp_rw [show ∀ j, inst.greedyRelaxedSchedule.p j τ = 0 from
        fun j ↦ inst.greedyRelaxedSchedule_p_eq_zero hex, Finset.sum_const_zero]; exact hw.P_nonneg
/-- Sufficient condition ensuring Step 1 never overflows: `∑ j, P_j^+ ≤ P`. -/
theorem greedyNoOverflow_of_sum_pMax_le_P (hw : inst.IsWellFormed) (hrd : ∀ j, inst.r j ≤ inst.d j)
    (hcap : ∀ j, inst.E j ≤ (inst.d j - inst.r j) * inst.pMax j)
    (hP : (∑ j : Fin n, inst.pMax j) ≤ inst.P) (e : Fin inst.breakpointIntervalCount) :
    ∑ j : Fin n, inst.greedyPeriodMinReq e (inst.greedyRunUpTo e.val) j ≤
      inst.P * (inst.intervalRight e - inst.intervalLeft e) :=
  calc ∑ j : Fin n, inst.greedyPeriodMinReq e (inst.greedyRunUpTo e.val) j
      ≤ ∑ j : Fin n, inst.pMax j * (inst.intervalRight e - inst.intervalLeft e) :=
        Finset.sum_le_sum fun j _ ↦ ((inst.greedyAllocAt_bounds hw hrd hcap e).1 j).trans
          (inst.greedyAllocAt_le_pMax_mul hw hrd hcap e j)
    _ = (∑ j : Fin n, inst.pMax j) * (inst.intervalRight e - inst.intervalLeft e) := by
        rw [Finset.sum_mul]
    _ ≤ inst.P * (inst.intervalRight e - inst.intervalLeft e) :=
        mul_le_mul_of_nonneg_right hP (sub_pos.mpr (inst.intervalLeft_lt_intervalRight e)).le
end GreedyRelaxedSoundness
end CECSPInstance
/-! ### Section 7: Adversarial instances, scaling parameters, and support bounds -/
section InstanceCharacteristics
/-- Scaling parameters `(a_maxlow, a_minupp, a_rshift, a_pws)` governing CECSP test-instance
generation. -/
@[ext] structure InstanceGenScaling where
  /-- Maximum lower-bound rate fraction `a_maxlow` relative to total capacity `P`. -/
  aMaxLow : ℝ
  /-- Minimum upper-bound rate fraction `a_minupp` relative to job energy `E_j`. -/
  aMinUpp : ℝ
  /-- Release-window left shift fraction `a_rshift` controlling jobs available at time `0`. -/
  aRShift : ℝ
  /-- Processing-window scaling factor `a_pws` relative to full-utilization horizon
  `(∑ E_j) / P`. -/
  aPws : ℝ
/-- Benchmark scaling parameters `(1/4, 1/4, 1/8, 2)` used for small instances (`n = 5, 10`). -/
noncomputable def smallInstanceScaling : InstanceGenScaling := ⟨1 / 4, 1 / 4, 1 / 8, 2⟩
/-- Benchmark scaling parameters `(1/4, 1/4, 1/8, 3/2)` used for larger instances
(`n = 15, 20, 30, 50`). -/
noncomputable def largeInstanceScaling : InstanceGenScaling := ⟨1 / 4, 1 / 4, 1 / 8, 3 / 2⟩
lemma smallInstanceScaling_bounds : 0 ≤ smallInstanceScaling.aMaxLow ∧
    0 < smallInstanceScaling.aMinUpp ∧ smallInstanceScaling.aMinUpp ≤ 1 := by
  norm_num [smallInstanceScaling]
lemma largeInstanceScaling_bounds : 0 ≤ largeInstanceScaling.aMaxLow ∧
    0 < largeInstanceScaling.aMinUpp ∧ largeInstanceScaling.aMinUpp ≤ 1 := by
  norm_num [largeInstanceScaling]
namespace CECSPInstance
section Adversarial
variable {n : ℕ} (inst : CECSPInstance n)
/-- An instance is adversarial (`a = True`) when `w_j` increases monotonically with `\bar{d}_j`. -/
def IsAdversarial : Prop := ∀ j₁ j₂ : Fin n, inst.d j₁ ≤ inst.d j₂ → inst.w j₁ ≤ inst.w j₂
lemma isAdversarial_def :
    inst.IsAdversarial = (∀ j₁ j₂ : Fin n, inst.d j₁ ≤ inst.d j₂ → inst.w j₁ ≤ inst.w j₂) := rfl
@[simp, grind =] lemma isAdversarial_iff :
    inst.IsAdversarial ↔ ∀ j₁ j₂ : Fin n, inst.d j₁ ≤ inst.d j₂ → inst.w j₁ ≤ inst.w j₂ := Iff.rfl
/-- Along `inst.eddJobs`, weights of an adversarial instance are monotone nondecreasing. -/
theorem IsAdversarial.eddJobs_pairwise_w_le {inst : CECSPInstance n} (hadv : inst.IsAdversarial) :
    inst.eddJobs.Pairwise fun j₁ j₂ ↦ inst.w j₁ ≤ inst.w j₂ :=
  inst.eddJobs_pairwise_d_le.imp fun h ↦ hadv _ _ h
end Adversarial
section SupportBounds
variable {n : ℕ} (inst : CECSPInstance n) (sc : InstanceGenScaling)
/-- Support bounds of the uniform CECSP test-instance sampling distributions under scaling
parameters `sc`. -/
def InGeneratedSupport : Prop := 0 < inst.P ∧ ∀ j : Fin n, (10 ≤ inst.E j ∧ inst.E j ≤ 100) ∧
  (0 ≤ inst.pMin j ∧ inst.pMin j ≤ min (sc.aMaxLow * inst.P) (sc.aMinUpp * inst.E j)) ∧
  (sc.aMinUpp * inst.E j ≤ inst.pMax j ∧ inst.pMax j ≤ inst.E j) ∧
  (0 ≤ inst.r j ∧ inst.r j ≤ max 0 ((1 - sc.aRShift) * (∑ k : Fin n, inst.E k) / inst.P)) ∧
  (inst.E j / min inst.P (inst.pMax j) ≤ inst.d j - inst.r j ∧
    inst.d j - inst.r j ≤ sc.aPws * (∑ k : Fin n, inst.E k) / inst.P) ∧
  (0 ≤ inst.w j ∧ inst.w j ≤ 5) ∧ (0 ≤ inst.B j ∧ inst.B j ≤ 10)
lemma inGeneratedSupport_def : inst.InGeneratedSupport sc = (0 < inst.P ∧ ∀ j : Fin n,
    (10 ≤ inst.E j ∧ inst.E j ≤ 100) ∧
    (0 ≤ inst.pMin j ∧ inst.pMin j ≤ min (sc.aMaxLow * inst.P) (sc.aMinUpp * inst.E j)) ∧
    (sc.aMinUpp * inst.E j ≤ inst.pMax j ∧ inst.pMax j ≤ inst.E j) ∧
    (0 ≤ inst.r j ∧ inst.r j ≤ max 0 ((1 - sc.aRShift) * (∑ k : Fin n, inst.E k) / inst.P)) ∧
    (inst.E j / min inst.P (inst.pMax j) ≤ inst.d j - inst.r j ∧
      inst.d j - inst.r j ≤ sc.aPws * (∑ k : Fin n, inst.E k) / inst.P) ∧
    (0 ≤ inst.w j ∧ inst.w j ≤ 5) ∧ (0 ≤ inst.B j ∧ inst.B j ≤ 10)) := rfl
@[simp, grind =] lemma inGeneratedSupport_iff : inst.InGeneratedSupport sc ↔ 0 < inst.P ∧
    ∀ j : Fin n, (10 ≤ inst.E j ∧ inst.E j ≤ 100) ∧
    (0 ≤ inst.pMin j ∧ inst.pMin j ≤ min (sc.aMaxLow * inst.P) (sc.aMinUpp * inst.E j)) ∧
    (sc.aMinUpp * inst.E j ≤ inst.pMax j ∧ inst.pMax j ≤ inst.E j) ∧
    (0 ≤ inst.r j ∧ inst.r j ≤ max 0 ((1 - sc.aRShift) * (∑ k : Fin n, inst.E k) / inst.P)) ∧
    (inst.E j / min inst.P (inst.pMax j) ≤ inst.d j - inst.r j ∧
      inst.d j - inst.r j ≤ sc.aPws * (∑ k : Fin n, inst.E k) / inst.P) ∧
    (0 ≤ inst.w j ∧ inst.w j ≤ 5) ∧ (0 ≤ inst.B j ∧ inst.B j ≤ 10) := Iff.rfl
variable {inst sc}

/-- Every instance in `InGeneratedSupport` is well-formed. -/
theorem InGeneratedSupport.isWellFormed (hsup : inst.InGeneratedSupport sc) :
    inst.IsWellFormed := by
  rw [inGeneratedSupport_iff] at hsup; rw [isWellFormed_iff]
  exact ⟨hsup.1.le, fun j ↦ by linarith [(hsup.2 j).1.1], fun j ↦ (hsup.2 j).2.1.1,
    fun j ↦ (hsup.2 j).2.1.2.trans ((min_le_right _ _).trans (hsup.2 j).2.2.1.1)⟩
theorem InGeneratedSupport.E_pos (hsup : inst.InGeneratedSupport sc) (j : Fin n) :
    0 < inst.E j := by rw [inGeneratedSupport_iff] at hsup; linarith [(hsup.2 j).1.1]
theorem InGeneratedSupport.pMax_pos (hsup : inst.InGeneratedSupport sc)
    (ha : 0 < sc.aMinUpp) (j : Fin n) : 0 < inst.pMax j := by
  have hE := hsup.E_pos j; rw [inGeneratedSupport_iff] at hsup
  exact lt_of_lt_of_le (mul_pos ha hE) (hsup.2 j).2.2.1.1
theorem InGeneratedSupport.support_intervals_nonempty (hsup : inst.InGeneratedSupport sc)
    (h1 : 0 ≤ sc.aMaxLow) (h2 : 0 < sc.aMinUpp) (h3 : sc.aMinUpp ≤ 1) (j : Fin n) :
    0 ≤ min (sc.aMaxLow * inst.P) (sc.aMinUpp * inst.E j) ∧ sc.aMinUpp * inst.E j ≤ inst.E j := by
  have hE := hsup.E_pos j; rw [inGeneratedSupport_iff] at hsup
  exact ⟨le_min (mul_nonneg h1 hsup.1.le) (mul_nonneg h2.le hE.le), by nlinarith⟩
/-- In any feasible schedule for a generated instance, `1 ≤ C_j - S_j` since `P_j^+ ≤ E_j`. -/
theorem InGeneratedSupport.one_le_duration_of_isFeasibleSchedule
    (hsup : inst.InGeneratedSupport sc) {sched : CECSPSchedule n}
    (hfeas : inst.IsFeasibleSchedule sched) (j : Fin n) : 1 ≤ sched.C j - sched.S j := by
  have hE := hsup.E_pos j; rw [inGeneratedSupport_iff] at hsup
  have hmul : inst.pMax j * (sched.C j - sched.S j) ≤ inst.E j * (sched.C j - sched.S j) :=
    mul_le_mul_of_nonneg_right (hsup.2 j).2.2.1.2 (sub_nonneg.mpr (hfeas.start_le_comp j))
  nlinarith [(hfeas.duration_bounds j).2]
/-- Whenever `0 < aMinUpp`, every job's release-deadline window in a generated instance has
positive length and capacity `min P P_j^+` sufficient for `E_j`. -/
theorem InGeneratedSupport.window_feasible (hsup : inst.InGeneratedSupport sc)
    (ha : 0 < sc.aMinUpp) (j : Fin n) : 0 < inst.E j ∧ inst.r j < inst.d j ∧
      inst.E j ≤ (inst.d j - inst.r j) * min inst.P (inst.pMax j) := by
  have hE := hsup.E_pos j; have hpMax := hsup.pMax_pos ha j; rw [inGeneratedSupport_iff] at hsup
  have hm : 0 < min inst.P (inst.pMax j) := lt_min hsup.1 hpMax
  have hd : inst.E j / min inst.P (inst.pMax j) ≤ inst.d j - inst.r j := (hsup.2 j).2.2.2.2.1.1
  exact ⟨hE, sub_pos.mp (lt_of_lt_of_le (div_pos hE hm) hd), (div_le_iff₀ hm).mp hd⟩
theorem InGeneratedSupport.E_le_window_pMax (hsup : inst.InGeneratedSupport sc)
    (ha : 0 < sc.aMinUpp) (j : Fin n) : inst.E j ≤ (inst.d j - inst.r j) * inst.pMax j := by
  obtain ⟨_, hrd, hw⟩ := hsup.window_feasible ha j
  exact hw.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_pos.mpr hrd).le)
/-- Canonical greedy event order associated with any instance in `InGeneratedSupport`. -/
noncomputable def greedyEventOrderOfSupport (inst : CECSPInstance n) {sc : InstanceGenScaling}
    (hsup : inst.InGeneratedSupport sc) (ha : 0 < sc.aMinUpp) : CEventOrder n :=
  inst.greedyEventOrder hsup.isWellFormed hsup.E_pos
    (fun j ↦ (hsup.window_feasible ha j).2.1) (hsup.E_le_window_pMax ha)
end SupportBounds
end CECSPInstance
end InstanceCharacteristics

/-! ### Non-vacuity and overflow witnesses -/
section Witnesses
/-- Concrete 2-job adversarial instance in `InGeneratedSupport smallInstanceScaling` whose
greedy preprocessing succeeds without Step 1 overflow. -/
theorem exists_adversarial_support_greedyEventOrder_witness :
    ∃ (inst : CECSPInstance 2),
      inst.InGeneratedSupport smallInstanceScaling ∧ inst.IsAdversarial ∧ inst.IsWellFormed ∧
      (∃ (hsup : inst.InGeneratedSupport smallInstanceScaling),
        Nonempty { ord : CEventOrder 2 //
          ord = inst.greedyEventOrderOfSupport hsup smallInstanceScaling_bounds.2.1 }) ∧
      inst.IsRelaxedFeasibleSchedule inst.greedyRelaxedSchedule := by
  let inst : CECSPInstance 2 :=
    { P := 30, E := ![20, 40], r := ![0, 1], d := ![2, 4],
      pMin := ![2, 4], pMax := ![10, 16], w := ![1, 3], B := ![0, 1] }
  have hsup : inst.InGeneratedSupport smallInstanceScaling := by
    rw [CECSPInstance.inGeneratedSupport_iff]; refine ⟨by norm_num [inst], fun j ↦ ?_⟩
    fin_cases j <;> simp only [inst, smallInstanceScaling] <;> rw [Fin.sum_univ_two] <;> norm_num
  have hadv : inst.IsAdversarial := by
    rw [CECSPInstance.isAdversarial_iff]; intro j₁ j₂ hd
    fin_cases j₁ <;> fin_cases j₂ <;> simp [inst] at hd ⊢; linarith
  have hw := hsup.isWellFormed; have ha := smallInstanceScaling_bounds.2.1
  have hrd : ∀ j, inst.r j ≤ inst.d j := fun j ↦ (hsup.window_feasible ha j).2.1.le
  exact ⟨inst, hsup, hadv, hw, ⟨hsup, ⟨⟨_, rfl⟩⟩⟩,
    inst.isRelaxedFeasibleSchedule_greedyRelaxedSchedule hw hrd (hsup.E_le_window_pMax ha)
      (inst.greedyNoOverflow_of_sum_pMax_le_P hw hrd (hsup.E_le_window_pMax ha)
        (by rw [Fin.sum_univ_two]; norm_num [inst]))⟩
/-- Concrete 2-job instance where Step 1 overflows `P * (tEnd - tStart)` while `greedyEventOrder`
still constructs a valid complete `CEventOrder 2`. -/
theorem exists_step1_overflow_greedyEventOrder_witness : ∃ (inst : CECSPInstance 2),
      inst.IsWellFormed ∧ (∀ j, 0 < inst.E j) ∧ (∀ j, inst.r j < inst.d j) ∧
      (∀ j, inst.E j ≤ (inst.d j - inst.r j) * inst.pMax j) ∧
      (∃ e : Fin inst.breakpointIntervalCount,
        inst.P * (inst.intervalRight e - inst.intervalLeft e) <
          ∑ j : Fin 2, inst.greedyPeriodMinReq e (inst.greedyRunUpTo e.val) j) ∧
      (∃ ord : CEventOrder 2,
        ∀ j : Fin 2, ord.posOf (startEvent j) < ord.posOf (compEvent j)) := by
  let inst : CECSPInstance 2 :=
    { P := 20, E := ![15, 15], r := ![0, 0], d := ![1, 1],
      pMin := ![0, 0], pMax := ![20, 20], w := ![1, 1], B := ![0, 0] }
  have hw : inst.IsWellFormed := by
    refine ⟨by norm_num [inst], fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
      fin_cases j <;> norm_num [inst]
  have hE : ∀ j, 0 < inst.E j := fun j ↦ by fin_cases j <;> norm_num [inst]
  have hrd : ∀ j, inst.r j < inst.d j := fun j ↦ by fin_cases j <;> norm_num [inst]
  have hcap : ∀ j, inst.E j ≤ (inst.d j - inst.r j) * inst.pMax j :=
    fun j ↦ by fin_cases j <;> norm_num [inst]
  refine ⟨inst, hw, hE, hrd, hcap, ?_, ⟨inst.greedyEventOrder hw hE hrd hcap,
    (inst.greedyEventOrder hw hE hrd hcap).posOf_start_lt_comp⟩⟩
  by_contra hno; push Not at hno
  have hrel := inst.isRelaxedFeasibleSchedule_greedyRelaxedSchedule hw (fun j ↦ (hrd j).le) hcap hno
  have h01 := hrel.sum_integral_Ico_le (a := (0 : ℝ)) (b := 1) zero_le_one
  have h0 := hrel.integral_Ico_eq 0; have h1 := hrel.integral_Ico_eq 1; rw [Fin.sum_univ_two] at h01
  simp only [CECSPInstance.greedyRelaxedSchedule_S, CECSPInstance.greedyRelaxedSchedule_C,
    show inst.r 0 = 0 from rfl, show inst.d 0 = 1 from rfl, show inst.E 0 = 15 from rfl,
    show inst.r 1 = 0 from rfl, show inst.d 1 = 1 from rfl, show inst.E 1 = 15 from rfl] at h0 h1
  linarith
end Witnesses
end Papers.arxiv_2311_16177
