module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mansoor Davoodi, Ana Batista,
   Abhishek Senapati, and Justin M. Calabrese, "Personnel Scheduling and Testing Strategy
   during Pandemics: The case of COVID-19", arXiv:2301.03382 (v1),
   https://arxiv.org/abs/2301.03382v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical models, statements, and proofs formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2301_03382.OrderConcave

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Personnel Scheduling and Testing Strategy Optimization Models

This module formalizes the mixed-integer nonlinear programming (MINLP) optimization models
(Model 1 with recommended testing schedules and Model 2 with uniform daily random testing),
constraint families, feasibility equivalence, global optimum attainment, test-budget saturation,
comparative statics, and the order-concave dominance theorem (`model1OptVal ≤ model2OptVal`) for
Mansoor Davoodi, Ana Batista, Abhishek Senapati, and Justin M. Calabrese, *Personnel Scheduling
and Testing Strategy during Pandemics: The case of COVID-19* (`arXiv:2301.03382v1`).

## Main declarations

- **Binary schedules and constraint families**:
  - `Papers.arxiv_2301_03382.IsBinarySchedule`,
    `Papers.arxiv_2301_03382.boolScheduleToReal`,
    `Papers.arxiv_2301_03382.finite_setOf_isBinarySchedule`.
  - `Papers.arxiv_2301_03382.TaskRequirement`,
    `Papers.arxiv_2301_03382.MeetsTaskRequirement`,
    `Papers.arxiv_2301_03382.RoomLimit`, `Papers.arxiv_2301_03382.MeetsRoomLimit`,
    `Papers.arxiv_2301_03382.MeetsMinPresence`,
    `Papers.arxiv_2301_03382.MeetsTestCapacity`.
- **MINLP scheduling models (Model 1 and Model 2)**:
  - `Papers.arxiv_2301_03382.SchedulingProblem`,
    `Papers.arxiv_2301_03382.SchedulingProblem.ofScaledInit`,
    `Papers.arxiv_2301_03382.SchedulingProblem.ofDailyConstraints`,
    `Papers.arxiv_2301_03382.SchedulingProblem.IsFeasiblePresence`.
  - `Papers.arxiv_2301_03382.IsModel1Feasible`,
    `Papers.arxiv_2301_03382.model1FeasibleSet`,
    `Papers.arxiv_2301_03382.model1Objective`, `Papers.arxiv_2301_03382.model1OptVal`.
  - `Papers.arxiv_2301_03382.IsModel2Feasible`,
    `Papers.arxiv_2301_03382.model2FeasibleSet`,
    `Papers.arxiv_2301_03382.model2Objective`, `Papers.arxiv_2301_03382.model2OptVal`.
- **Feasibility equivalence, finite attainment, budget saturation, and comparative statics**:
  - `Papers.arxiv_2301_03382.model1FeasibleSet_finite`,
    `Papers.arxiv_2301_03382.model2FeasibleSet_finite`,
    `Papers.arxiv_2301_03382.model1FeasibleSet_nonempty_iff`.
  - `Papers.arxiv_2301_03382.exists_isLeast_model1`,
    `Papers.arxiv_2301_03382.exists_isLeast_model2`,
    `Papers.arxiv_2301_03382.model1OptVal_mem_and_le`,
    `Papers.arxiv_2301_03382.model2OptVal_mem_and_le`,
    `Papers.arxiv_2301_03382.exists_isLeast_model1_budget_saturated`.
  - `Papers.arxiv_2301_03382.model1OptVal_anti_testCap`,
    `Papers.arxiv_2301_03382.model2OptVal_anti_prTest`,
    `Papers.arxiv_2301_03382.model1OptVal_mono_minDays`,
    `Papers.arxiv_2301_03382.model2OptVal_mono_minDays`.
- **Order-concave dominance theorem, strict improvement, and heterogeneous-capacity sharpness**:
  - `Papers.arxiv_2301_03382.exists_sync_binary_test_le_randomObjective`,
    `Papers.arxiv_2301_03382.model1OptVal_le_model2OptVal`,
    `Papers.arxiv_2301_03382.scheduledObjective_lt_randomObjective_two_days`,
    `Papers.arxiv_2301_03382.model1OptVal_lt_model2OptVal_two_days`,
    `Papers.arxiv_2301_03382.exists_heterogeneous_testCap_gt_random`.

## Source correspondence

- `template.tex`:
  - Subsection 3.2:
    -  (Eq. 8): `TaskRequirement`, `MeetsTaskRequirement`.
    -  (Eq. 9): `RoomLimit`, `MeetsRoomLimit`.
    -  (Eq. 10): `MeetsTestCapacity`, `SchedulingProblem`, `IsModel1Feasible`,
      `model1FeasibleSet`, `model1Objective`, `model1OptVal`, `exists_isLeast_model1`,
      `exists_isLeast_model1_budget_saturated`.
    -  (Eq. 11): `IsModel2Feasible`, `model2FeasibleSet`, `model2Objective`,
      `model2OptVal`, `exists_isLeast_model2`, `model1FeasibleSet_nonempty_iff`.
    - Subsection 3.2 dominance claim (line 369) and heterogeneous capacity remark (line 389):
      `exists_sync_binary_test_le_randomObjective`, `model1OptVal_le_model2OptVal`,
      `scheduledObjective_lt_randomObjective_two_days`, `model1OptVal_lt_model2OptVal_two_days`,
      `exists_heterogeneous_testCap_gt_random`.
  - Section 5 (, line 505): `MeetsMinPresence`,
    `SchedulingProblem.ofScaledInit`, `SchedulingProblem.ofDailyConstraints`,
    `model1OptVal_mono_minDays`, `model2OptVal_mono_minDays`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_03382

/-! ### 1. Binary schedules and workplace scheduling constraint families -/

section BinarySchedules

variable {D n : ℕ}

/-- A `D × n` real matrix `x` is a binary schedule if every entry belongs to `{0, 1}`. -/
def IsBinarySchedule (x : Fin D → Fin n → ℝ) : Prop := ∀ d i, x d i = 0 ∨ x d i = 1
theorem isBinarySchedule_def (x : Fin D → Fin n → ℝ) :
    IsBinarySchedule x = ∀ d i, x d i = 0 ∨ x d i = 1 := rfl
@[simp, grind =] theorem isBinarySchedule_iff {x : Fin D → Fin n → ℝ} :
    IsBinarySchedule x ↔ ∀ d i, x d i = 0 ∨ x d i = 1 := Iff.rfl

/-- Every entry of a binary schedule is nonnegative. -/
theorem IsBinarySchedule.nonneg {x : Fin D → Fin n → ℝ} (hx : IsBinarySchedule x)
    (d : Fin D) (i : Fin n) : 0 ≤ x d i := by rcases hx d i with h0 | h1 <;> linarith

/-- Every entry of a binary schedule is at most `1`. -/
theorem IsBinarySchedule.le_one {x : Fin D → Fin n → ℝ} (hx : IsBinarySchedule x)
    (d : Fin D) (i : Fin n) : x d i ≤ 1 := by rcases hx d i with h0 | h1 <;> linarith

/-- Every daily row `x d` of a binary schedule lies in `[0, 1]^n`. -/
theorem IsBinarySchedule.isUnitVec {x : Fin D → Fin n → ℝ} (hx : IsBinarySchedule x)
    (d : Fin D) : IsUnitVec (x d) :=
  isUnitVec_iff.mpr fun i ↦ ⟨hx.nonneg d i, hx.le_one d i⟩

end BinarySchedules

/-- The all-zeros `D × n` schedule is binary. -/
theorem isBinarySchedule_zero (D n : ℕ) : IsBinarySchedule (0 : Fin D → Fin n → ℝ) :=
  fun _ _ ↦ Or.inl rfl

/-- The all-ones `D × n` schedule is binary. -/
theorem isBinarySchedule_one (D n : ℕ) : IsBinarySchedule (1 : Fin D → Fin n → ℝ) :=
  fun _ _ ↦ Or.inr rfl

/-- Canonical embedding of Boolean `D × n` schedules into real `0`/`1` matrices. -/
def boolScheduleToReal {D n : ℕ} (b : Fin D → Fin n → Bool) : Fin D → Fin n → ℝ :=
  fun d i ↦ if b d i then 1 else 0
theorem boolScheduleToReal_def {D n : ℕ} (b : Fin D → Fin n → Bool) :
    boolScheduleToReal b = fun d i ↦ if b d i then 1 else 0 := rfl
@[simp, grind =] theorem boolScheduleToReal_apply {D n : ℕ} (b : Fin D → Fin n → Bool)
    (d : Fin D) (i : Fin n) : boolScheduleToReal b d i = if b d i then 1 else 0 := rfl

/-- `boolScheduleToReal` is injective. -/
theorem boolScheduleToReal_injective (D n : ℕ) :
    Function.Injective (boolScheduleToReal (D := D) (n := n)) := by
  intro b₁ b₂ h; ext d i
  have hdi := congr_fun (congr_fun h d) i; simp only [boolScheduleToReal_apply] at hdi
  cases hb₁ : b₁ d i <;> cases hb₂ : b₂ d i <;> simp_all

/-- Every image of `boolScheduleToReal` is a binary schedule. -/
theorem isBinarySchedule_boolScheduleToReal {D n : ℕ} (b : Fin D → Fin n → Bool) :
    IsBinarySchedule (boolScheduleToReal b) := fun d i ↦ by
  rw [boolScheduleToReal_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Every binary real schedule arises from a Boolean schedule via `boolScheduleToReal`. -/
theorem exists_boolSchedule_of_isBinarySchedule {D n : ℕ} {x : Fin D → Fin n → ℝ}
    (hx : IsBinarySchedule x) : ∃ b : Fin D → Fin n → Bool, boolScheduleToReal b = x := by
  classical
  refine ⟨fun d i ↦ decide (x d i = 1), ?_⟩
  ext d i; rw [boolScheduleToReal_apply]; rcases hx d i with h0 | h1 <;> simp [*]

/-- The set of binary `D × n` real schedules equals `Set.range boolScheduleToReal`. -/
theorem setOf_isBinarySchedule_eq_range (D n : ℕ) :
    {x : Fin D → Fin n → ℝ | IsBinarySchedule x} = Set.range boolScheduleToReal := by
  ext x
  exact ⟨exists_boolSchedule_of_isBinarySchedule,
    fun ⟨b, hb⟩ ↦ hb ▸ isBinarySchedule_boolScheduleToReal b⟩

/-- There are only finitely many binary `D × n` real schedules. -/
theorem finite_setOf_isBinarySchedule (D n : ℕ) :
    {x : Fin D → Fin n → ℝ | IsBinarySchedule x}.Finite := by
  rw [setOf_isBinarySchedule_eq_range]; exact Set.finite_range boolScheduleToReal

/-- On-site task staffing requirement specifying a subset `employees` (`C_k`) of employees and the
minimum daily headcount `minPresent` (`b_k`) required from that subset. -/
@[ext]
structure TaskRequirement (n : ℕ) where
  /-- Subset `C_k` of employees qualified for task `k`. -/
  employees : Finset (Fin n)
  /-- Minimum number `b_k` of employees from `employees` required on-site each working day. -/
  minPresent : ℕ

/-- Workplace or room occupancy limit specifying a subset `employees` (`C'_k`) of employees and the
maximum daily headcount `maxPresent` (`b'_k`) allowed simultaneously on-site from that subset. -/
@[ext]
structure RoomLimit (n : ℕ) where
  /-- Subset `C'_k` of employees sharing room or workplace zone `k`. -/
  employees : Finset (Fin n)
  /-- Maximum number `b'_k` of employees from `employees` permitted on-site on any day. -/
  maxPresent : ℕ

section Constraints

variable {D n : ℕ}

/-- Daily task lower-bound constraint `∀ d, b_k ≤ ∑_{i ∈ C_k} x_i^d` (Equation 8). -/
def MeetsTaskRequirement (req : TaskRequirement n) (x : Fin D → Fin n → ℝ) : Prop :=
  ∀ d : Fin D, (req.minPresent : ℝ) ≤ ∑ i ∈ req.employees, x d i
theorem meetsTaskRequirement_def (req : TaskRequirement n) (x : Fin D → Fin n → ℝ) :
    MeetsTaskRequirement req x = ∀ d, (req.minPresent : ℝ) ≤ ∑ i ∈ req.employees, x d i := rfl
@[simp, grind =] theorem meetsTaskRequirement_iff {req : TaskRequirement n}
    {x : Fin D → Fin n → ℝ} :
    MeetsTaskRequirement req x ↔ ∀ d, (req.minPresent : ℝ) ≤ ∑ i ∈ req.employees, x d i := Iff.rfl

/-- Daily room capacity upper-bound constraint `∀ d, ∑_{i ∈ C'_k} x_i^d ≤ b'_k` (Equation 9). -/
def MeetsRoomLimit (lim : RoomLimit n) (x : Fin D → Fin n → ℝ) : Prop :=
  ∀ d : Fin D, ∑ i ∈ lim.employees, x d i ≤ (lim.maxPresent : ℝ)
theorem meetsRoomLimit_def (lim : RoomLimit n) (x : Fin D → Fin n → ℝ) :
    MeetsRoomLimit lim x = ∀ d, ∑ i ∈ lim.employees, x d i ≤ (lim.maxPresent : ℝ) := rfl
@[simp, grind =] theorem meetsRoomLimit_iff {lim : RoomLimit n} {x : Fin D → Fin n → ℝ} :
    MeetsRoomLimit lim x ↔ ∀ d, ∑ i ∈ lim.employees, x d i ≤ (lim.maxPresent : ℝ) := Iff.rfl

/-- Horizon-wide minimum on-site presence constraint `∀ i, minDays i ≤ ∑_d x_i^d` per employee. -/
def MeetsMinPresence (minDays : Fin n → ℕ) (x : Fin D → Fin n → ℝ) : Prop :=
  ∀ i : Fin n, (minDays i : ℝ) ≤ ∑ d : Fin D, x d i
theorem meetsMinPresence_def (minDays : Fin n → ℕ) (x : Fin D → Fin n → ℝ) :
    MeetsMinPresence minDays x = ∀ i, (minDays i : ℝ) ≤ ∑ d, x d i := rfl
@[simp, grind =] theorem meetsMinPresence_iff {minDays : Fin n → ℕ} {x : Fin D → Fin n → ℝ} :
    MeetsMinPresence minDays x ↔ ∀ i, (minDays i : ℝ) ≤ ∑ d, x d i := Iff.rfl

/-- Every binary schedule trivially satisfies zero minimum-presence bounds `minDays = 0`. -/
theorem IsBinarySchedule.meetsMinPresence_zero {x : Fin D → Fin n → ℝ} (hx : IsBinarySchedule x) :
    MeetsMinPresence 0 x := fun i ↦ by
  simp only [Pi.zero_apply, Nat.cast_zero]; exact Finset.sum_nonneg fun d _ ↦ hx.nonneg d i

/-- Relaxing minimum-presence bounds preserves `MeetsMinPresence`. -/
theorem MeetsMinPresence.anti_minDays {minDays₁ minDays₂ : Fin n → ℕ} {x : Fin D → Fin n → ℝ}
    (h : MeetsMinPresence minDays₂ x) (hle : minDays₁ ≤ minDays₂) :
    MeetsMinPresence minDays₁ x := fun i ↦ (Nat.cast_le.mpr (hle i)).trans (h i)

/-- Per-employee testing capacity constraint `∀ i, ∑_d t_i^d ≤ TC_i` over the `D`-day horizon. -/
def MeetsTestCapacity (testCap : Fin n → ℕ) (t : Fin D → Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ∑ d : Fin D, t d i ≤ (testCap i : ℝ)
theorem meetsTestCapacity_def (testCap : Fin n → ℕ) (t : Fin D → Fin n → ℝ) :
    MeetsTestCapacity testCap t = ∀ i, ∑ d, t d i ≤ (testCap i : ℝ) := rfl
@[simp, grind =] theorem meetsTestCapacity_iff {testCap : Fin n → ℕ} {t : Fin D → Fin n → ℝ} :
    MeetsTestCapacity testCap t ↔ ∀ i, ∑ d, t d i ≤ (testCap i : ℝ) := Iff.rfl

/-- Increasing per-employee testing capacities preserves `MeetsTestCapacity`. -/
theorem MeetsTestCapacity.mono_cap {testCap₁ testCap₂ : Fin n → ℕ} {t : Fin D → Fin n → ℝ}
    (h : MeetsTestCapacity testCap₁ t) (hle : testCap₁ ≤ testCap₂) :
    MeetsTestCapacity testCap₂ t := fun i ↦ (h i).trans (Nat.cast_le.mpr (hle i))

end Constraints

/-- The zero testing schedule `0` satisfies `MeetsTestCapacity` for every capacity vector. -/
theorem meetsTestCapacity_zero (D : ℕ) {n : ℕ} (testCap : Fin n → ℕ) :
    MeetsTestCapacity testCap (0 : Fin D → Fin n → ℝ) :=
  fun i ↦ by simp only [Pi.zero_apply, Finset.sum_const_zero]; exact Nat.cast_nonneg (testCap i)

/-! ### 2. MINLP personnel scheduling and testing models (Model 1 and Model 2) -/

/-- Personnel scheduling problem over `D` working days and `n` employees, bundling the workplace
contact graph, initial infection risk vector `PI^0`, daily task staffing requirements, daily room
occupancy limits, and per-employee minimum presence days. -/
@[ext]
structure SchedulingProblem (D n : ℕ) where
  /-- Underlying workplace contact network and disease parameters. -/
  graph : WorkplaceGraph n
  /-- Initial infection probability vector `PI^0` at day `0`. -/
  initRisk : Fin n → ℝ
  /-- Daily task lower-bound constraints. -/
  tasks : List (TaskRequirement n)
  /-- Daily room capacity upper-bound constraints. -/
  rooms : List (RoomLimit n)
  /-- Minimum number of on-site days required per employee across the `D`-day horizon. -/
  minDays : Fin n → ℕ

section Constructors

variable {D n : ℕ} (G : WorkplaceGraph n) (initRisk : Fin n → ℝ)
  (tasks : List (TaskRequirement n)) (rooms : List (RoomLimit n)) (minDays : Fin n → ℕ)

/-- Constructor for `SchedulingProblem` setting `initRisk := scaledInitRisk G`
(`PI^0 = {β_1 br, ..., β_n br}`). -/
def SchedulingProblem.ofScaledInit : SchedulingProblem D n :=
  ⟨G, scaledInitRisk G, tasks, rooms, minDays⟩
theorem SchedulingProblem.ofScaledInit_def :
    SchedulingProblem.ofScaledInit (D := D) G tasks rooms minDays =
      ⟨G, scaledInitRisk G, tasks, rooms, minDays⟩ := rfl
@[simp, grind =] theorem SchedulingProblem.ofScaledInit_graph :
    (SchedulingProblem.ofScaledInit (D := D) G tasks rooms minDays).graph = G := rfl
@[simp, grind =] theorem SchedulingProblem.ofScaledInit_initRisk :
    (SchedulingProblem.ofScaledInit (D := D) G tasks rooms minDays).initRisk = scaledInitRisk G :=
  rfl
@[simp, grind =] theorem SchedulingProblem.ofScaledInit_tasks :
    (SchedulingProblem.ofScaledInit (D := D) G tasks rooms minDays).tasks = tasks := rfl
@[simp, grind =] theorem SchedulingProblem.ofScaledInit_rooms :
    (SchedulingProblem.ofScaledInit (D := D) G tasks rooms minDays).rooms = rooms := rfl
@[simp, grind =] theorem SchedulingProblem.ofScaledInit_minDays :
    (SchedulingProblem.ofScaledInit (D := D) G tasks rooms minDays).minDays = minDays := rfl

/-- Constructor for `SchedulingProblem` with pure daily constraints (`minDays := 0`). -/
def SchedulingProblem.ofDailyConstraints : SchedulingProblem D n :=
  ⟨G, initRisk, tasks, rooms, 0⟩
theorem SchedulingProblem.ofDailyConstraints_def :
    SchedulingProblem.ofDailyConstraints (D := D) G initRisk tasks rooms =
      ⟨G, initRisk, tasks, rooms, 0⟩ := rfl
@[simp, grind =] theorem SchedulingProblem.ofDailyConstraints_graph :
    (SchedulingProblem.ofDailyConstraints (D := D) G initRisk tasks rooms).graph = G := rfl
@[simp, grind =] theorem SchedulingProblem.ofDailyConstraints_initRisk :
    (SchedulingProblem.ofDailyConstraints (D := D) G initRisk tasks rooms).initRisk = initRisk :=
  rfl
@[simp, grind =] theorem SchedulingProblem.ofDailyConstraints_tasks :
    (SchedulingProblem.ofDailyConstraints (D := D) G initRisk tasks rooms).tasks = tasks := rfl
@[simp, grind =] theorem SchedulingProblem.ofDailyConstraints_rooms :
    (SchedulingProblem.ofDailyConstraints (D := D) G initRisk tasks rooms).rooms = rooms := rfl
@[simp, grind =] theorem SchedulingProblem.ofDailyConstraints_minDays :
    (SchedulingProblem.ofDailyConstraints (D := D) G initRisk tasks rooms).minDays = 0 := rfl

end Constructors

section ProblemDefs

variable {D n : ℕ}

/-- Feasibility of a presence schedule `x` for `P`: binary entries together with all task, room,
and minimum-presence constraints. -/
def SchedulingProblem.IsFeasiblePresence (P : SchedulingProblem D n)
    (x : Fin D → Fin n → ℝ) : Prop :=
  IsBinarySchedule x ∧ (∀ r ∈ P.tasks, MeetsTaskRequirement r x) ∧
    (∀ l ∈ P.rooms, MeetsRoomLimit l x) ∧ MeetsMinPresence P.minDays x
theorem SchedulingProblem.isFeasiblePresence_def (P : SchedulingProblem D n)
    (x : Fin D → Fin n → ℝ) :
    P.IsFeasiblePresence x = (IsBinarySchedule x ∧ (∀ r ∈ P.tasks, MeetsTaskRequirement r x) ∧
      (∀ l ∈ P.rooms, MeetsRoomLimit l x) ∧ MeetsMinPresence P.minDays x) := rfl
@[simp, grind =] theorem SchedulingProblem.isFeasiblePresence_iff {P : SchedulingProblem D n}
    {x : Fin D → Fin n → ℝ} :
    P.IsFeasiblePresence x ↔ IsBinarySchedule x ∧ (∀ r ∈ P.tasks, MeetsTaskRequirement r x) ∧
      (∀ l ∈ P.rooms, MeetsRoomLimit l x) ∧ MeetsMinPresence P.minDays x := Iff.rfl

/-- Every feasible presence schedule is binary. -/
theorem SchedulingProblem.IsFeasiblePresence.isBinarySchedule {P : SchedulingProblem D n}
    {x : Fin D → Fin n → ℝ} (hx : P.IsFeasiblePresence x) : IsBinarySchedule x := hx.1

/-- Every daily row of a feasible presence schedule lies in `[0, 1]^n`. -/
theorem SchedulingProblem.IsFeasiblePresence.isUnitVec {P : SchedulingProblem D n}
    {x : Fin D → Fin n → ℝ} (hx : P.IsFeasiblePresence x) (d : Fin D) : IsUnitVec (x d) :=
  hx.1.isUnitVec d

/-- Feasibility predicate for Model 1: `xt.1` is a feasible presence schedule
and `xt.2` is a binary testing schedule obeying `MeetsTestCapacity testCap`. -/
def IsModel1Feasible (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    (xt : (Fin D → Fin n → ℝ) × (Fin D → Fin n → ℝ)) : Prop :=
  P.IsFeasiblePresence xt.1 ∧ IsBinarySchedule xt.2 ∧ MeetsTestCapacity testCap xt.2
theorem isModel1Feasible_def (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    (xt : (Fin D → Fin n → ℝ) × (Fin D → Fin n → ℝ)) :
    IsModel1Feasible P testCap xt =
      (P.IsFeasiblePresence xt.1 ∧ IsBinarySchedule xt.2 ∧ MeetsTestCapacity testCap xt.2) := rfl
@[simp, grind =] theorem isModel1Feasible_iff {P : SchedulingProblem D n} {testCap : Fin n → ℕ}
    {xt : (Fin D → Fin n → ℝ) × (Fin D → Fin n → ℝ)} :
    IsModel1Feasible P testCap xt ↔
      P.IsFeasiblePresence xt.1 ∧ IsBinarySchedule xt.2 ∧ MeetsTestCapacity testCap xt.2 := Iff.rfl

/-- Set of feasible `(x, t)` schedule pairs for Model 1. -/
def model1FeasibleSet (P : SchedulingProblem D n) (testCap : Fin n → ℕ) :
    Set ((Fin D → Fin n → ℝ) × (Fin D → Fin n → ℝ)) := {xt | IsModel1Feasible P testCap xt}
theorem model1FeasibleSet_def (P : SchedulingProblem D n) (testCap : Fin n → ℕ) :
    model1FeasibleSet P testCap = {xt | IsModel1Feasible P testCap xt} := rfl
@[simp, grind =] theorem mem_model1FeasibleSet {P : SchedulingProblem D n} {testCap : Fin n → ℕ}
    {xt : (Fin D → Fin n → ℝ) × (Fin D → Fin n → ℝ)} :
    xt ∈ model1FeasibleSet P testCap ↔ IsModel1Feasible P testCap xt := Iff.rfl

/-- Objective function `Z` of Model 1 evaluating expected infection risk under
presence schedule `xt.1` and testing schedule `xt.2`. -/
noncomputable def model1Objective (P : SchedulingProblem D n)
    (xt : (Fin D → Fin n → ℝ) × (Fin D → Fin n → ℝ)) : ℝ :=
  scheduledObjective P.graph P.initRisk xt.1 xt.2
theorem model1Objective_def (P : SchedulingProblem D n)
    (xt : (Fin D → Fin n → ℝ) × (Fin D → Fin n → ℝ)) :
    model1Objective P xt = scheduledObjective P.graph P.initRisk xt.1 xt.2 := rfl
@[simp, grind =] theorem model1Objective_apply (P : SchedulingProblem D n)
    (xt : (Fin D → Fin n → ℝ) × (Fin D → Fin n → ℝ)) :
    model1Objective P xt = scheduledObjective P.graph P.initRisk xt.1 xt.2 := rfl

/-- Optimal objective value of Model 1 over `model1FeasibleSet P testCap`. -/
noncomputable def model1OptVal (P : SchedulingProblem D n) (testCap : Fin n → ℕ) : ℝ :=
  sInf (model1Objective P '' model1FeasibleSet P testCap)
theorem model1OptVal_def (P : SchedulingProblem D n) (testCap : Fin n → ℕ) :
    model1OptVal P testCap = sInf (model1Objective P '' model1FeasibleSet P testCap) := rfl

/-- Feasibility predicate for Model 2. -/
def IsModel2Feasible (P : SchedulingProblem D n) (x : Fin D → Fin n → ℝ) : Prop :=
  P.IsFeasiblePresence x
theorem isModel2Feasible_def (P : SchedulingProblem D n) (x : Fin D → Fin n → ℝ) :
    IsModel2Feasible P x = P.IsFeasiblePresence x := rfl
@[simp, grind =] theorem isModel2Feasible_iff {P : SchedulingProblem D n} {x : Fin D → Fin n → ℝ} :
    IsModel2Feasible P x ↔ P.IsFeasiblePresence x := Iff.rfl

/-- Set of feasible presence schedules `x` for Model 2. -/
def model2FeasibleSet (P : SchedulingProblem D n) : Set (Fin D → Fin n → ℝ) :=
  {x | IsModel2Feasible P x}
theorem model2FeasibleSet_def (P : SchedulingProblem D n) :
    model2FeasibleSet P = {x | IsModel2Feasible P x} := rfl
@[simp, grind =] theorem mem_model2FeasibleSet {P : SchedulingProblem D n} {x : Fin D → Fin n → ℝ} :
    x ∈ model2FeasibleSet P ↔ IsModel2Feasible P x := Iff.rfl

/-- Objective function `Z` of Model 2 evaluating expected infection risk under
presence schedule `x` and daily random testing probability `prTest`. -/
noncomputable def model2Objective (P : SchedulingProblem D n) (prTest : ℝ)
    (x : Fin D → Fin n → ℝ) : ℝ :=
  randomObjective P.graph P.initRisk x prTest
theorem model2Objective_def (P : SchedulingProblem D n) (prTest : ℝ) (x : Fin D → Fin n → ℝ) :
    model2Objective P prTest x = randomObjective P.graph P.initRisk x prTest := rfl
@[simp, grind =] theorem model2Objective_apply (P : SchedulingProblem D n) (prTest : ℝ)
    (x : Fin D → Fin n → ℝ) :
    model2Objective P prTest x = randomObjective P.graph P.initRisk x prTest := rfl

/-- Optimal objective value of Model 2 over `model2FeasibleSet P`. -/
noncomputable def model2OptVal (P : SchedulingProblem D n) (prTest : ℝ) : ℝ :=
  sInf (model2Objective P prTest '' model2FeasibleSet P)
theorem model2OptVal_def (P : SchedulingProblem D n) (prTest : ℝ) :
    model2OptVal P prTest = sInf (model2Objective P prTest '' model2FeasibleSet P) := rfl

end ProblemDefs

/-! ### 3. Feasibility equivalence, finite attainment, budget saturation, and comparative statics -/

private lemma exists_minimizer_eq_sInf {α : Type*} {s : Set α} (hfin : s.Finite)
    (hne : s.Nonempty) (f : α → ℝ) :
    ∃ a ∈ s, (∀ b ∈ s, f a ≤ f b) ∧ f a = sInf (f '' s) ∧ IsLeast (f '' s) (f a) := by
  classical
  obtain ⟨a, ha_mem, ha_min⟩ :=
    Finset.exists_min_image hfin.toFinset f (hfin.toFinset_nonempty.mpr hne)
  have ha : a ∈ s := hfin.mem_toFinset.mp ha_mem
  have hle : ∀ b ∈ s, f a ≤ f b := fun b hb ↦ ha_min b (hfin.mem_toFinset.mpr hb)
  have hisLeast : IsLeast (f '' s) (f a) :=
    ⟨Set.mem_image_of_mem f ha, by rintro _ ⟨b, hb, rfl⟩; exact hle b hb⟩
  exact ⟨a, ha, hle, hisLeast.csInf_eq.symm, hisLeast⟩

section FeasibilityAndAttainment

variable {D n : ℕ}

/-- The feasible set of Model 2 is finite. -/
theorem model2FeasibleSet_finite (P : SchedulingProblem D n) : (model2FeasibleSet P).Finite :=
  (finite_setOf_isBinarySchedule D n).subset fun _ hx ↦ hx.1

/-- The feasible set of Model 1 is finite. -/
theorem model1FeasibleSet_finite (P : SchedulingProblem D n) (testCap : Fin n → ℕ) :
    (model1FeasibleSet P testCap).Finite :=
  ((finite_setOf_isBinarySchedule D n).prod (finite_setOf_isBinarySchedule D n)).subset
    fun _ hxt ↦ ⟨hxt.1.1, hxt.2.1⟩

/-- Pairing any Model 2 feasible presence schedule `x` with the zero testing schedule `0` yields a
Model 1 feasible pair `(x, 0)`. -/
theorem isModel1Feasible_zero_test {P : SchedulingProblem D n} {x : Fin D → Fin n → ℝ}
    (hx : IsModel2Feasible P x) (testCap : Fin n → ℕ) :
    IsModel1Feasible P testCap (x, 0) :=
  ⟨hx, isBinarySchedule_zero D n, meetsTestCapacity_zero D testCap⟩

/-- Model 1 is feasible for `testCap` if and only if Model 2 is feasible. -/
theorem model1FeasibleSet_nonempty_iff (P : SchedulingProblem D n) (testCap : Fin n → ℕ) :
    (model1FeasibleSet P testCap).Nonempty ↔ (model2FeasibleSet P).Nonempty :=
  ⟨fun ⟨xt, hxt⟩ ↦ ⟨xt.1, hxt.1⟩, fun ⟨x, hx⟩ ↦ ⟨(x, 0), isModel1Feasible_zero_test hx testCap⟩⟩

/-- Whenever Model 2 is feasible, Model 1 attains a global minimum on `model1FeasibleSet`. -/
theorem exists_isLeast_model1 (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    (hfeas : (model2FeasibleSet P).Nonempty) :
    ∃ xt ∈ model1FeasibleSet P testCap,
      IsLeast (model1Objective P '' model1FeasibleSet P testCap) (model1Objective P xt) := by
  obtain ⟨xt, hxt, _, _, hleast⟩ := exists_minimizer_eq_sInf (model1FeasibleSet_finite P testCap)
    ((model1FeasibleSet_nonempty_iff P testCap).mpr hfeas) (model1Objective P)
  exact ⟨xt, hxt, hleast⟩

/-- Whenever Model 2 is feasible, Model 2 attains a global minimum on `model2FeasibleSet`. -/
theorem exists_isLeast_model2 (P : SchedulingProblem D n) (prTest : ℝ)
    (hfeas : (model2FeasibleSet P).Nonempty) :
    ∃ x ∈ model2FeasibleSet P,
      IsLeast (model2Objective P prTest '' model2FeasibleSet P) (model2Objective P prTest x) := by
  obtain ⟨x, hx, _, _, hleast⟩ := exists_minimizer_eq_sInf
    (model2FeasibleSet_finite P) hfeas (model2Objective P prTest)
  exact ⟨x, hx, hleast⟩

/-- Attainment and lower-bound specification of `model1OptVal` when `model2FeasibleSet P` is
nonempty. -/
theorem model1OptVal_mem_and_le (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    (hfeas : (model2FeasibleSet P).Nonempty) :
    (∃ xt ∈ model1FeasibleSet P testCap, model1Objective P xt = model1OptVal P testCap) ∧
      ∀ xt ∈ model1FeasibleSet P testCap, model1OptVal P testCap ≤ model1Objective P xt := by
  obtain ⟨xt, hxt, hle, heq, _⟩ := exists_minimizer_eq_sInf (model1FeasibleSet_finite P testCap)
    ((model1FeasibleSet_nonempty_iff P testCap).mpr hfeas) (model1Objective P)
  rw [← model1OptVal_def] at heq
  exact ⟨⟨xt, hxt, heq⟩, fun xt' hxt' ↦ heq ▸ hle xt' hxt'⟩

/-- Attainment and lower-bound specification of `model2OptVal` when `model2FeasibleSet P` is
nonempty. -/
theorem model2OptVal_mem_and_le (P : SchedulingProblem D n) (prTest : ℝ)
    (hfeas : (model2FeasibleSet P).Nonempty) :
    (∃ x ∈ model2FeasibleSet P, model2Objective P prTest x = model2OptVal P prTest) ∧
      ∀ x ∈ model2FeasibleSet P, model2OptVal P prTest ≤ model2Objective P prTest x := by
  obtain ⟨x, hx, hle, heq, _⟩ := exists_minimizer_eq_sInf
    (model2FeasibleSet_finite P) hfeas (model2Objective P prTest)
  rw [← model2OptVal_def] at heq
  exact ⟨⟨x, hx, heq⟩, fun x' hx' ↦ heq ▸ hle x' hx'⟩

private lemma binary_col_sum_eq_card_filter {t : Fin D → Fin n → ℝ} (ht : IsBinarySchedule t)
    (i : Fin n) :
    ∑ d : Fin D, t d i = ((Finset.univ.filter fun d : Fin D ↦ t d i = 1).card : ℝ) := by
  classical
  have hcongr : ∑ d : Fin D, t d i = ∑ d : Fin D, if t d i = 1 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun d _ ↦ by rcases ht d i with h0 | h1 <;> simp [*]
  rw [hcongr, Finset.sum_boole]

/-- When `P.graph` is probability-bounded, `P.initRisk ∈ [0, 1]^n`, `model2FeasibleSet P` is
nonempty, and `∀ i, testCap i ≤ D`, Model 1 admits a global minimizer `(x⋆, t⋆)` that exhausts
the full testing budget `∑_d t⋆_i^d = testCap i` of every employee. -/
theorem exists_isLeast_model1_budget_saturated (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    (hG : P.graph.IsProbBounded) (hq0 : IsUnitVec P.initRisk)
    (hcap : ∀ i, testCap i ≤ D) (hfeas : (model2FeasibleSet P).Nonempty) :
    ∃ xt ∈ model1FeasibleSet P testCap,
      (∀ i : Fin n, ∑ d : Fin D, xt.2 d i = (testCap i : ℝ)) ∧
      model1Objective P xt = model1OptVal P testCap ∧
      IsLeast (model1Objective P '' model1FeasibleSet P testCap) (model1Objective P xt) := by
  classical
  obtain ⟨⟨⟨x, t⟩, hxt, hxt_eq⟩, hopt_le⟩ := model1OptVal_mem_and_le P testCap hfeas
  have ht_bin : IsBinarySchedule t := hxt.2.1
  have hcard_le : ∀ i : Fin n,
      (Finset.univ.filter fun d : Fin D ↦ t d i = 1).card ≤ testCap i := fun i ↦ by
    have hsum : ∑ d : Fin D, t d i ≤ (testCap i : ℝ) := hxt.2.2 i
    rw [binary_col_sum_eq_card_filter ht_bin i] at hsum; exact Nat.cast_le.mp hsum
  have hex_sup : ∀ i : Fin n, ∃ S : Finset (Fin D),
      (Finset.univ.filter fun d : Fin D ↦ t d i = 1) ⊆ S ∧ S.card = testCap i := fun i ↦ by
    obtain ⟨S, hsub, _, hcard⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ _) (hcard_le i) (by simpa using hcap i)
    exact ⟨S, hsub, hcard⟩
  choose S hS_sub hS_card using hex_sup
  let tStar : Fin D → Fin n → ℝ := fun d i ↦ if d ∈ S i then 1 else 0
  have htStar_bin : IsBinarySchedule tStar := fun d i ↦ by
    dsimp only [tStar]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have htStar_sum : ∀ i : Fin n, ∑ d : Fin D, tStar d i = (testCap i : ℝ) := fun i ↦ by
    simp only [tStar, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one, hS_card i]
  have ht_le : t ≤ tStar := fun d i ↦ by
    rcases ht_bin d i with h0 | h1
    · rw [h0]; exact htStar_bin.nonneg d i
    · have hd : d ∈ S i := hS_sub i (Finset.mem_filter.mpr ⟨Finset.mem_univ d, h1⟩)
      simp only [tStar, hd, ↓reduceIte, h1, le_rfl]
  have hxtStar : (x, tStar) ∈ model1FeasibleSet P testCap :=
    ⟨hxt.1, htStar_bin, fun i ↦ (htStar_sum i).le⟩
  have hobj_le : model1Objective P (x, tStar) ≤ model1Objective P (x, t) :=
    scheduledObjective_anti_test hG hq0 hxt.1.isUnitVec ht_bin.isUnitVec htStar_bin.isUnitVec ht_le
  have hobj_eq : model1Objective P (x, tStar) = model1OptVal P testCap :=
    le_antisymm (hobj_le.trans_eq hxt_eq) (hopt_le (x, tStar) hxtStar)
  refine ⟨(x, tStar), hxtStar, htStar_sum, hobj_eq, Set.mem_image_of_mem _ hxtStar, ?_⟩
  rintro _ ⟨xt', hxt', rfl⟩; exact hobj_eq.le.trans (hopt_le xt' hxt')

/-- Increasing per-employee testing capacities `testCap₁ ≤ testCap₂` weakly decreases
`model1OptVal`. -/
theorem model1OptVal_anti_testCap (P : SchedulingProblem D n) {testCap₁ testCap₂ : Fin n → ℕ}
    (hle : testCap₁ ≤ testCap₂) (hfeas : (model2FeasibleSet P).Nonempty) :
    model1OptVal P testCap₂ ≤ model1OptVal P testCap₁ := by
  obtain ⟨⟨xt, hxt, heq⟩, _⟩ := model1OptVal_mem_and_le P testCap₁ hfeas
  exact ((model1OptVal_mem_and_le P testCap₂ hfeas).2 xt
    ⟨hxt.1, hxt.2.1, hxt.2.2.mono_cap hle⟩).trans_eq heq

/-- Increasing the daily random testing probability `0 ≤ pr₁ ≤ pr₂ ≤ 1` weakly decreases
`model2OptVal` for any probability-bounded graph and initial risk vector in `[0, 1]^n`. -/
theorem model2OptVal_anti_prTest (P : SchedulingProblem D n) {pr₁ pr₂ : ℝ}
    (hpr₁ : 0 ≤ pr₁) (hle : pr₁ ≤ pr₂) (hpr₂ : pr₂ ≤ 1)
    (hG : P.graph.IsProbBounded) (hq0 : IsUnitVec P.initRisk)
    (hfeas : (model2FeasibleSet P).Nonempty) :
    model2OptVal P pr₂ ≤ model2OptVal P pr₁ := by
  obtain ⟨⟨x, hx, heq⟩, _⟩ := model2OptVal_mem_and_le P pr₁ hfeas
  have hanti : model2Objective P pr₂ x ≤ model2Objective P pr₁ x :=
    randomObjective_anti_prTest hG hq0 hx.isUnitVec hpr₁ (hle.trans hpr₂) (hpr₁.trans hle) hpr₂ hle
  exact ((model2OptVal_mem_and_le P pr₂ hfeas).2 x hx).trans (hanti.trans_eq heq)

private lemma model2FeasibleSet_anti_constraints {P₁ P₂ : SchedulingProblem D n}
    (htasks : ∀ r ∈ P₁.tasks, r ∈ P₂.tasks) (hrooms : ∀ l ∈ P₁.rooms, l ∈ P₂.rooms)
    (hmin : P₁.minDays ≤ P₂.minDays) : model2FeasibleSet P₂ ⊆ model2FeasibleSet P₁ :=
  fun _ hx ↦ ⟨hx.1, fun r hr ↦ hx.2.1 r (htasks r hr), fun l hl ↦ hx.2.2.1 l (hrooms l hl),
    hx.2.2.2.anti_minDays hmin⟩

/-- Tightening task, room, or minimum-presence constraints on the same workplace network and
initial risk shrinks `model2FeasibleSet` and weakly increases `model1OptVal`. -/
theorem model1OptVal_mono_constraints {P₁ P₂ : SchedulingProblem D n} (testCap : Fin n → ℕ)
    (hG : P₁.graph = P₂.graph) (hq : P₁.initRisk = P₂.initRisk)
    (htasks : ∀ r ∈ P₁.tasks, r ∈ P₂.tasks) (hrooms : ∀ l ∈ P₁.rooms, l ∈ P₂.rooms)
    (hmin : P₁.minDays ≤ P₂.minDays) (hfeas₂ : (model2FeasibleSet P₂).Nonempty) :
    model1OptVal P₁ testCap ≤ model1OptVal P₂ testCap := by
  have hsub := model2FeasibleSet_anti_constraints htasks hrooms hmin
  obtain ⟨⟨xt, hxt, heq⟩, _⟩ := model1OptVal_mem_and_le P₂ testCap hfeas₂
  have hobj : model1Objective P₁ xt = model1Objective P₂ xt := by
    simp only [model1Objective_apply, hG, hq]
  have hxt₁ : xt ∈ model1FeasibleSet P₁ testCap := ⟨hsub hxt.1, hxt.2⟩
  exact ((model1OptVal_mem_and_le P₁ testCap (hfeas₂.mono hsub)).2 xt hxt₁).trans_eq
    (hobj.trans heq)

/-- Tightening task, room, or minimum-presence constraints on the same workplace network and
initial risk shrinks `model2FeasibleSet` and weakly increases `model2OptVal`. -/
theorem model2OptVal_mono_constraints {P₁ P₂ : SchedulingProblem D n} (prTest : ℝ)
    (hG : P₁.graph = P₂.graph) (hq : P₁.initRisk = P₂.initRisk)
    (htasks : ∀ r ∈ P₁.tasks, r ∈ P₂.tasks) (hrooms : ∀ l ∈ P₁.rooms, l ∈ P₂.rooms)
    (hmin : P₁.minDays ≤ P₂.minDays) (hfeas₂ : (model2FeasibleSet P₂).Nonempty) :
    model2OptVal P₁ prTest ≤ model2OptVal P₂ prTest := by
  have hsub := model2FeasibleSet_anti_constraints htasks hrooms hmin
  obtain ⟨⟨x, hx, heq⟩, _⟩ := model2OptVal_mem_and_le P₂ prTest hfeas₂
  have hobj : model2Objective P₁ prTest x = model2Objective P₂ prTest x := by
    simp only [model2Objective_apply, hG, hq]
  exact ((model2OptVal_mem_and_le P₁ prTest (hfeas₂.mono hsub)).2 x (hsub hx)).trans_eq
    (hobj.trans heq)

/-- Tightening `minDays₁ ≤ minDays₂` weakly increases `model1OptVal` whenever the tighter problem
remains feasible. -/
theorem model1OptVal_mono_minDays (P : SchedulingProblem D n) (testCap : Fin n → ℕ)
    {minDays₁ minDays₂ : Fin n → ℕ} (hle : minDays₁ ≤ minDays₂)
    (hfeas : (model2FeasibleSet
      ({ P with minDays := minDays₂ } : SchedulingProblem D n)).Nonempty) :
    model1OptVal ({ P with minDays := minDays₁ } : SchedulingProblem D n) testCap ≤
      model1OptVal ({ P with minDays := minDays₂ } : SchedulingProblem D n) testCap :=
  model1OptVal_mono_constraints testCap rfl rfl (fun _ h ↦ h) (fun _ h ↦ h) hle hfeas

/-- Tightening `minDays₁ ≤ minDays₂` weakly increases `model2OptVal` whenever the tighter problem
remains feasible. -/
theorem model2OptVal_mono_minDays (P : SchedulingProblem D n) (prTest : ℝ)
    {minDays₁ minDays₂ : Fin n → ℕ} (hle : minDays₁ ≤ minDays₂)
    (hfeas : (model2FeasibleSet
      ({ P with minDays := minDays₂ } : SchedulingProblem D n)).Nonempty) :
    model2OptVal ({ P with minDays := minDays₁ } : SchedulingProblem D n) prTest ≤
      model2OptVal ({ P with minDays := minDays₂ } : SchedulingProblem D n) prTest :=
  model2OptVal_mono_constraints prTest rfl rfl (fun _ h ↦ h) (fun _ h ↦ h) hle hfeas

end FeasibilityAndAttainment

/-! ### 4. Order-concave dominance theorem (`model1OptVal ≤ model2OptVal`) -/

private def syncRetentionTraj {D n : ℕ} (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x : Fin D → Fin n → ℝ) (u : Fin D → ℝ) : Fin (D + 1) → Fin n → ℝ :=
  Nat.rec
    (motive := fun D ↦ (Fin n → ℝ) → (Fin D → Fin n → ℝ) → (Fin D → ℝ) → Fin (D + 1) → Fin n → ℝ)
    (fun q0 _ _ _ ↦ q0)
    (fun _ ih q0 x u d ↦
      Fin.cases q0 (fun k ↦ ih (contactGraphUpdate G (x 0) (u 0 • q0)) (Fin.tail x) (Fin.tail u) k)
        d)
    D q0 x u

private lemma syncRetentionTraj_zero {D n : ℕ} (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x : Fin D → Fin n → ℝ) (u : Fin D → ℝ) :
    syncRetentionTraj G q0 x u 0 = q0 := by cases D <;> rfl

private lemma syncRetentionTraj_succ_tail {D n : ℕ} (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x : Fin (D + 1) → Fin n → ℝ) (u : Fin (D + 1) → ℝ) (k : Fin (D + 1)) :
    syncRetentionTraj G q0 x u k.succ =
      syncRetentionTraj G (contactGraphUpdate G (x 0) (u 0 • q0)) (Fin.tail x) (Fin.tail u) k :=
  rfl

private lemma scheduledTrajectory_sync_eq_syncRetentionTraj {D n : ℕ} (G : WorkplaceGraph n)
    (q0 : Fin n → ℝ) (x : Fin D → Fin n → ℝ) (τ : Fin D → ℝ) :
    scheduledTrajectory G q0 x (fun d _ ↦ τ d) =
      syncRetentionTraj G q0 x (fun d ↦ 1 - τ d * (1 - G.falseNeg)) := by
  induction D generalizing q0 with
  | zero => ext d i; rw [Fin.eq_zero d, scheduledTrajectory_zero, syncRetentionTraj_zero]
  | succ D ih =>
    ext d i; refine Fin.cases ?_ (fun k ↦ ?_) d
    · rw [scheduledTrajectory_zero, syncRetentionTraj_zero]
    · rw [scheduledTrajectory_succ_eq_tail, syncRetentionTraj_succ_tail, scheduledUpdateStep_def,
        applyScheduledTest_const_eq_smul]
      exact congr_fun (congr_fun (ih (contactGraphUpdate G (x 0)
        ((1 - τ 0 * (1 - G.falseNeg)) • q0)) (Fin.tail x) (Fin.tail τ)) k) i

private lemma isOrderConcaveMap_syncRetentionTraj {D n : ℕ} {G : WorkplaceGraph n}
    {x : Fin D → Fin n → ℝ} {u : Fin D → ℝ} (hG : G.IsProbBounded)
    (hx : ∀ d, IsUnitVec (x d)) (hu : ∀ d, u d ∈ Set.Icc 0 1) (r : Fin (D + 1)) :
    IsOrderConcaveMap (fun q0 ↦ syncRetentionTraj G q0 x u r) := by
  induction D with
  | zero => rw [Fin.eq_zero r]; exact isOrderConcaveMap_id n
  | succ D ih =>
    refine Fin.cases (isOrderConcaveMap_id n) (fun k ↦ ?_) r
    exact (@ih (Fin.tail x) (Fin.tail u) (fun d ↦ hx d.succ) (fun d ↦ hu d.succ) k).comp
      ((isOrderConcaveMap_contactGraphUpdate hG (hx 0)).comp
        (isOrderConcaveMap_smul (hu 0).1 (hu 0).2))

private lemma syncRetentionTraj_congr_lt {D n : ℕ} (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x : Fin D → Fin n → ℝ) {u₁ u₂ : Fin D → ℝ} {r : Fin (D + 1)}
    (h : ∀ j : Fin D, j.1 < r.1 → u₁ j = u₂ j) :
    syncRetentionTraj G q0 x u₁ r = syncRetentionTraj G q0 x u₂ r := by
  induction D generalizing q0 with
  | zero => rw [Fin.eq_zero r, syncRetentionTraj_zero, syncRetentionTraj_zero]
  | succ D ih =>
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨k, rfl⟩
    · rw [syncRetentionTraj_zero, syncRetentionTraj_zero]
    · rw [syncRetentionTraj_succ_tail, syncRetentionTraj_succ_tail, h 0 (Nat.zero_lt_succ k.1)]
      exact ih _ (Fin.tail x) fun j hj ↦ h j.succ (Nat.succ_lt_succ hj)

private lemma syncRetentionTraj_split_update {D n : ℕ} {G : WorkplaceGraph n}
    {x : Fin D → Fin n → ℝ} {u : Fin D → ℝ} (hG : G.IsProbBounded)
    (hx : ∀ d, IsUnitVec (x d)) (hu : ∀ d, u d ∈ Set.Icc 0 1)
    (m : Fin D) {r : Fin (D + 1)} (hmr : m.1 < r.1) :
    ∃ G_after : (Fin n → ℝ) → (Fin n → ℝ), IsOrderConcaveMap G_after ∧
      ∀ (q0 : Fin n → ℝ) (c : ℝ),
        syncRetentionTraj G q0 x (Function.update u m c) r =
          G_after (c • syncRetentionTraj G q0 x u m.castSucc) := by
  induction D with
  | zero => exact m.elim0
  | succ D ih =>
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨k, rfl⟩
    · exact absurd hmr (Nat.not_lt_zero m.1)
    · rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m', rfl⟩
      · refine ⟨fun w ↦ syncRetentionTraj G (contactGraphUpdate G (x 0) w)
          (Fin.tail x) (Fin.tail u) k,
          (isOrderConcaveMap_syncRetentionTraj hG (fun d ↦ hx d.succ) (fun d ↦ hu d.succ) k).comp
            (isOrderConcaveMap_contactGraphUpdate hG (hx 0)), fun q0 c ↦ ?_⟩
        have htail : Fin.tail (Function.update u 0 c) = Fin.tail u := by ext j; simp [Fin.tail]
        rw [syncRetentionTraj_succ_tail, Function.update_self, htail, Fin.castSucc_zero,
          syncRetentionTraj_zero]
      · obtain ⟨G_after, hG_after, hsplit⟩ :=
          @ih (Fin.tail x) (Fin.tail u) (fun d ↦ hx d.succ) (fun d ↦ hu d.succ) m' k
            (Nat.lt_of_succ_lt_succ hmr)
        refine ⟨G_after, hG_after, fun q0 c ↦ ?_⟩
        have hu0 : Function.update u m'.succ c 0 = u 0 :=
          Function.update_of_ne (Fin.succ_ne_zero m').symm c u
        have htail : Fin.tail (Function.update u m'.succ c) =
            Function.update (Fin.tail u) m' c := by ext j; simp [Fin.tail, Function.update_apply]
        rw [syncRetentionTraj_succ_tail, hu0, htail, hsplit, Fin.castSucc_succ,
          syncRetentionTraj_succ_tail]

private def updatePair {D : ℕ} (u : Fin D → ℝ) (d₁ d₂ : Fin D) (v₁ v₂ : ℝ) : Fin D → ℝ :=
  Function.update (Function.update u d₁ v₁) d₂ v₂

private lemma updatePair_zero_succ {D : ℕ} (u : Fin (D + 1) → ℝ) (m : Fin D) (v₁ v₂ : ℝ) :
    updatePair u 0 m.succ v₁ v₂ 0 = v₁ ∧
      Fin.tail (updatePair u 0 m.succ v₁ v₂) = Function.update (Fin.tail u) m v₂ :=
  ⟨by simp [updatePair, Function.update_of_ne (Fin.succ_ne_zero m).symm],
    by ext j; simp [updatePair, Fin.tail, Function.update_apply]⟩

private lemma updatePair_succ_succ {D : ℕ} (u : Fin (D + 1) → ℝ) (d₁ d₂ : Fin D) (v₁ v₂ : ℝ) :
    updatePair u d₁.succ d₂.succ v₁ v₂ 0 = u 0 ∧
      Fin.tail (updatePair u d₁.succ d₂.succ v₁ v₂) = updatePair (Fin.tail u) d₁ d₂ v₁ v₂ :=
  ⟨by simp [updatePair, Function.update_of_ne (Fin.succ_ne_zero _).symm],
    by ext j; simp [updatePair, Fin.tail, Function.update_apply]⟩

private lemma syncRetentionTraj_tTransform_le {D n : ℕ} {G : WorkplaceGraph n}
    {q0 : Fin n → ℝ} {x : Fin D → Fin n → ℝ} {u : Fin D → ℝ}
    (hG : G.IsProbBounded) (hq0 : IsUnitVec q0) (hx : ∀ d, IsUnitVec (x d))
    (hu : ∀ d, u d ∈ Set.Icc 0 1) {d₁ d₂ : Fin D} (hd : d₁ < d₂)
    {a b lam : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (r : Fin (D + 1)) :
    let μ₁ := (1 - lam) * a + lam * b
    let μ₂ := (1 - lam) * b + lam * a
    (1 - lam) • syncRetentionTraj G q0 x (updatePair u d₁ d₂ a b) r +
      lam • syncRetentionTraj G q0 x (updatePair u d₁ d₂ b a) r ≤
      syncRetentionTraj G q0 x (updatePair u d₁ d₂ μ₁ μ₂) r := by
  dsimp only
  induction D generalizing q0 with
  | zero => exact d₁.elim0
  | succ D ih =>
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨k, rfl⟩
    · intro i; simp only [syncRetentionTraj_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact le_of_eq (by ring)
    · have hx' : ∀ d : Fin D, IsUnitVec (x d.succ) := fun d ↦ hx d.succ
      have hu' : ∀ d : Fin D, u d.succ ∈ Set.Icc 0 1 := fun d ↦ hu d.succ
      rcases Fin.eq_zero_or_eq_succ d₁ with rfl | ⟨d₁', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ d₂ with rfl | ⟨m, rfl⟩
        · exact absurd hd (lt_irrefl 0)
        · rw [syncRetentionTraj_succ_tail, syncRetentionTraj_succ_tail, syncRetentionTraj_succ_tail,
            (updatePair_zero_succ u m a b).1, (updatePair_zero_succ u m a b).2,
            (updatePair_zero_succ u m b a).1, (updatePair_zero_succ u m b a).2,
            (updatePair_zero_succ u m _ _).1, (updatePair_zero_succ u m _ _).2]
          rcases le_or_gt k.1 m.1 with hkm | hmk
          · have hcongr : ∀ q1 c,
                syncRetentionTraj G q1 (Fin.tail x) (Function.update (Fin.tail u) m c) k =
                  syncRetentionTraj G q1 (Fin.tail x) (Fin.tail u) k := fun q1 c ↦
              syncRetentionTraj_congr_lt G q1 (Fin.tail x) fun j hj ↦
                Function.update_of_ne (Fin.ne_of_lt (Nat.lt_of_lt_of_le hj hkm)) c (Fin.tail u)
            rw [hcongr, hcongr, hcongr]
            have hF : IsOrderConcaveMap (fun z ↦
                syncRetentionTraj G (contactGraphUpdate G (x 0) z) (Fin.tail x) (Fin.tail u) k) :=
              (isOrderConcaveMap_syncRetentionTraj hG hx' hu' k).comp
                (isOrderConcaveMap_contactGraphUpdate hG (hx 0))
            exact hF.smul_convex_comb_le hq0 ha0 hab hb1 hl0 hl1
          · obtain ⟨G_after, hG_after, hsplit⟩ :=
              @syncRetentionTraj_split_update D n G (Fin.tail x) (Fin.tail u) hG hx' hu' m k hmk
            rw [hsplit, hsplit, hsplit]
            have hM : IsOrderConcaveMap (fun z ↦ syncRetentionTraj G (contactGraphUpdate G (x 0) z)
                (Fin.tail x) (Fin.tail u) m.castSucc) :=
              (isOrderConcaveMap_syncRetentionTraj hG hx' hu' m.castSucc).comp
                (isOrderConcaveMap_contactGraphUpdate hG (hx 0))
            exact (IsOrderConcaveMap.tTransform_le hM hG_after hq0 ha0 hab hb1 hl0 hl1).2.2
      · rcases Fin.eq_zero_or_eq_succ d₂ with rfl | ⟨d₂', rfl⟩
        · exact absurd hd (not_lt_of_gt (Fin.succ_pos d₁'))
        · rw [syncRetentionTraj_succ_tail, syncRetentionTraj_succ_tail, syncRetentionTraj_succ_tail,
            (updatePair_succ_succ u d₁' d₂' a b).1, (updatePair_succ_succ u d₁' d₂' a b).2,
            (updatePair_succ_succ u d₁' d₂' b a).1, (updatePair_succ_succ u d₁' d₂' b a).2,
            (updatePair_succ_succ u d₁' d₂' _ _).1, (updatePair_succ_succ u d₁' d₂' _ _).2]
          have hq1 : IsUnitVec (contactGraphUpdate G (x 0) (u 0 • q0)) :=
            ((isOrderConcaveMap_contactGraphUpdate hG (hx 0)).comp
              (isOrderConcaveMap_smul (hu 0).1 (hu 0).2)).mapsTo_unit hq0
          exact @ih (contactGraphUpdate G (x 0) (u 0 • q0)) (Fin.tail x) (Fin.tail u) hq1
            hx' hu' d₁' d₂' (Fin.succ_lt_succ_iff.mp hd) k

private lemma sum_updatePair {D : ℕ} (τ : Fin D → ℝ) {d₁ d₂ : Fin D} (hne : d₁ ≠ d₂)
    {v₁ v₂ : ℝ} (hsum : v₁ + v₂ = τ d₁ + τ d₂) :
    ∑ d : Fin D, updatePair τ d₁ d₂ v₁ v₂ d = ∑ d : Fin D, τ d := by
  classical
  have hd₂_mem : d₂ ∈ (Finset.univ : Finset (Fin D)).erase d₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ d₂⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ d₁),
    ← Finset.add_sum_erase _ _ hd₂_mem,
    ← Finset.add_sum_erase Finset.univ τ (Finset.mem_univ d₁),
    ← Finset.add_sum_erase _ τ hd₂_mem]
  have h1 : updatePair τ d₁ d₂ v₁ v₂ d₁ = v₁ := by simp [updatePair, Function.update_of_ne hne]
  have h2 : updatePair τ d₁ d₂ v₁ v₂ d₂ = v₂ := by simp [updatePair]
  have hrest : ∑ d ∈ (Finset.univ.erase d₁).erase d₂, updatePair τ d₁ d₂ v₁ v₂ d =
      ∑ d ∈ (Finset.univ.erase d₁).erase d₂, τ d :=
    Finset.sum_congr rfl fun d hd ↦ by
      simp [updatePair, (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1,
        (Finset.mem_erase.mp hd).1]
  rw [h1, h2, hrest]; linarith

private lemma exists_two_frac_of_nat_sum {D tc : ℕ} {τ : Fin D → ℝ}
    (hτ_mem : ∀ d, τ d ∈ Set.Icc 0 1) (hτ_sum : ∑ d : Fin D, τ d = (tc : ℝ))
    {d₀ : Fin D} (hd₀ : τ d₀ ≠ 0 ∧ τ d₀ ≠ 1) :
    ∃ d₁ d₂ : Fin D, d₁ < d₂ ∧ (τ d₁ ≠ 0 ∧ τ d₁ ≠ 1) ∧ (τ d₂ ≠ 0 ∧ τ d₂ ≠ 1) := by
  classical
  by_contra hno
  have honly : ∀ d : Fin D, d ≠ d₀ → τ d = 0 ∨ τ d = 1 := fun d hne ↦ by
    by_contra hfrac; push Not at hfrac
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno ⟨d, d₀, hlt, hfrac, hd₀⟩
    · exact hno ⟨d₀, d, hgt, hd₀, hfrac⟩
  let ones := ((Finset.univ : Finset (Fin D)).erase d₀).filter fun d ↦ τ d = 1
  have herase_sum : ∑ d ∈ Finset.univ.erase d₀, τ d = (ones.card : ℝ) := by
    have hcongr : ∑ d ∈ Finset.univ.erase d₀, τ d =
        ∑ d ∈ Finset.univ.erase d₀, if τ d = 1 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun d hd ↦ by
        rcases honly d (Finset.mem_erase.mp hd).1 with h0 | h1 <;> simp [*]
    rw [hcongr, Finset.sum_boole]
  have hsplit := Finset.add_sum_erase Finset.univ τ (Finset.mem_univ d₀)
  rw [herase_sum, hτ_sum] at hsplit
  have h0_lt : 0 < τ d₀ := lt_of_le_of_ne (hτ_mem d₀).1 hd₀.1.symm
  have hlt_1 : τ d₀ < 1 := lt_of_le_of_ne (hτ_mem d₀).2 hd₀.2
  have hcard_lt : ones.card < tc := by exact_mod_cast (show (ones.card : ℝ) < (tc : ℝ) by linarith)
  have hcard_succ : ((ones.card + 1 : ℕ) : ℝ) ≤ (tc : ℝ) := Nat.cast_le.mpr hcard_lt
  push_cast at hcard_succ; linarith

private lemma card_frac_updatePair_lt {D : ℕ} [DecidablePred fun x : ℝ ↦ x ≠ 0 ∧ x ≠ 1]
    {τ : Fin D → ℝ} {d₁ d₂ : Fin D} (hne : d₁ ≠ d₂)
    (hd₁ : τ d₁ ≠ 0 ∧ τ d₁ ≠ 1) (hd₂ : τ d₂ ≠ 0 ∧ τ d₂ ≠ 1) {v₁ v₂ : ℝ}
    (hbin : (v₁ = 0 ∨ v₁ = 1) ∨ (v₂ = 0 ∨ v₂ = 1)) :
    (Finset.univ.filter fun d ↦ updatePair τ d₁ d₂ v₁ v₂ d ≠ 0 ∧
      updatePair τ d₁ d₂ v₁ v₂ d ≠ 1).card <
      (Finset.univ.filter fun d ↦ τ d ≠ 0 ∧ τ d ≠ 1).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun d hd_mem ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd_mem ⊢
    by_cases h2 : d = d₂
    · exact h2 ▸ hd₂
    · by_cases h1 : d = d₁
      · exact h1 ▸ hd₁
      · simpa [updatePair, h1, h2] using hd_mem
  · rcases hbin with hv₁ | hv₂
    · have hm : d₁ ∈ Finset.univ.filter fun d ↦ τ d ≠ 0 ∧ τ d ≠ 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ d₁, hd₁⟩
      rw [← heq, Finset.mem_filter] at hm
      have hv : updatePair τ d₁ d₂ v₁ v₂ d₁ = v₁ := by simp [updatePair, Function.update_of_ne hne]
      rw [hv] at hm; rcases hv₁ with rfl | rfl <;> [exact hm.2.1 rfl; exact hm.2.2 rfl]
    · have hm : d₂ ∈ Finset.univ.filter fun d ↦ τ d ≠ 0 ∧ τ d ≠ 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ d₂, hd₂⟩
      rw [← heq, Finset.mem_filter] at hm
      have hv : updatePair τ d₁ d₂ v₁ v₂ d₂ = v₂ := by simp [updatePair]
      rw [hv] at hm; rcases hv₂ with rfl | rfl <;> [exact hm.2.1 rfl; exact hm.2.2 rfl]

private lemma exists_binary_sync_le_of_sum_nat {D n tc : ℕ} {G : WorkplaceGraph n}
    {q0 : Fin n → ℝ} {x : Fin D → Fin n → ℝ}
    (hG : G.IsProbBounded) (hq0 : IsUnitVec q0) (hx : ∀ d, IsUnitVec (x d))
    (τ : Fin D → ℝ) (hτ_mem : ∀ d, τ d ∈ Set.Icc 0 1) (hτ_sum : ∑ d : Fin D, τ d = (tc : ℝ)) :
    ∃ τStar : Fin D → ℝ, (∀ d, τStar d = 0 ∨ τStar d = 1) ∧ ∑ d : Fin D, τStar d = (tc : ℝ) ∧
      scheduledObjective G q0 x (fun d _ ↦ τStar d) ≤
        scheduledObjective G q0 x (fun d _ ↦ τ d) := by
  classical
  set k := (Finset.univ.filter fun d : Fin D ↦ τ d ≠ 0 ∧ τ d ≠ 1).card with hk_def
  clear_value k
  induction k using Nat.strong_induction_on generalizing τ with
  | ind k ih =>
    by_cases hk0 : k = 0
    · refine ⟨τ, fun d ↦ ?_, hτ_sum, le_rfl⟩
      have hemp := Finset.card_eq_zero.mp (hk_def.symm.trans hk0)
      by_contra hnot; push Not at hnot
      exact Finset.notMem_empty d (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ d, hnot⟩)
    · obtain ⟨d₀, hd₀_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hk_def.symm.trans_ne hk0))
      obtain ⟨d₁, d₂, hd, hd₁, hd₂⟩ :=
        exists_two_frac_of_nat_sum hτ_mem hτ_sum (Finset.mem_filter.mp hd₀_mem).2
      have hτ₁_pos := lt_of_le_of_ne (hτ_mem d₁).1 hd₁.1.symm
      have hτ₁_lt1 := lt_of_le_of_ne (hτ_mem d₁).2 hd₁.2
      have hτ₂_pos := lt_of_le_of_ne (hτ_mem d₂).1 hd₂.1.symm
      have hτ₂_lt1 := lt_of_le_of_ne (hτ_mem d₂).2 hd₂.2
      have hex_unmix : ∃ (τ_lo τ_hi lam : ℝ),
          0 ≤ τ_lo ∧ τ_lo ≤ τ_hi ∧ τ_hi ≤ 1 ∧ 0 ≤ lam ∧ lam ≤ 1 ∧
          (1 - lam) * τ_hi + lam * τ_lo = τ d₁ ∧ (1 - lam) * τ_lo + lam * τ_hi = τ d₂ ∧
          τ_lo + τ_hi = τ d₁ + τ d₂ ∧ ((τ_lo = 0 ∨ τ_lo = 1) ∨ (τ_hi = 0 ∨ τ_hi = 1)) := by
        rcases le_or_gt (τ d₁ + τ d₂) 1 with hsum_le1 | hsum_gt1
        · have hpos : 0 < τ d₁ + τ d₂ := by linarith
          refine ⟨0, τ d₁ + τ d₂, τ d₂ / (τ d₁ + τ d₂), le_rfl, hpos.le, hsum_le1,
            div_nonneg hτ₂_pos.le hpos.le, (div_le_one hpos).mpr (by linarith),
            by field_simp [hpos.ne']; ring, by field_simp [hpos.ne']; ring, by ring,
            Or.inl (Or.inl rfl)⟩
        · have hden_pos : 0 < 2 - (τ d₁ + τ d₂) := by linarith
          refine ⟨τ d₁ + τ d₂ - 1, 1, (1 - τ d₁) / (2 - (τ d₁ + τ d₂)),
            by linarith, by linarith, le_rfl,
            div_nonneg (by linarith) hden_pos.le, (div_le_one hden_pos).mpr (by linarith),
            by field_simp [hden_pos.ne']; ring, by field_simp [hden_pos.ne']; ring, by ring,
            Or.inr (Or.inr rfl)⟩
      obtain ⟨τ_lo, τ_hi, lam, hlo0, hlohi, hhi1, hl0, hl1, hmix₁, hmix₂, hsum_eq, hbin_end⟩ :=
        hex_unmix
      let τ₁ := updatePair τ d₁ d₂ τ_hi τ_lo
      let τ₂ := updatePair τ d₁ d₂ τ_lo τ_hi
      have hmem_pair : ∀ v₁ v₂ : ℝ, v₁ ∈ Set.Icc 0 1 → v₂ ∈ Set.Icc 0 1 →
          ∀ d, updatePair τ d₁ d₂ v₁ v₂ d ∈ Set.Icc 0 1 := fun v₁ v₂ hv₁ hv₂ d ↦ by
        dsimp only [updatePair]; simp only [Function.update_apply]
        split_ifs <;> [exact hv₂; exact hv₁; exact hτ_mem d]
      have hτ₁_mem := hmem_pair τ_hi τ_lo ⟨hlo0.trans hlohi, hhi1⟩ ⟨hlo0, hlohi.trans hhi1⟩
      have hτ₂_mem := hmem_pair τ_lo τ_hi ⟨hlo0, hlohi.trans hhi1⟩ ⟨hlo0.trans hlohi, hhi1⟩
      have hτ₁_sum : ∑ d : Fin D, τ₁ d = (tc : ℝ) :=
        (sum_updatePair τ hd.ne ((add_comm _ _).trans hsum_eq)).trans hτ_sum
      have hτ₂_sum : ∑ d : Fin D, τ₂ d = (tc : ℝ) :=
        (sum_updatePair τ hd.ne hsum_eq).trans hτ_sum
      let u := fun d ↦ 1 - τ d * (1 - G.falseNeg)
      let a := 1 - τ_hi * (1 - G.falseNeg); let b := 1 - τ_lo * (1 - G.falseNeg)
      have hfn0 := hG.falseNeg_nonneg; have hfn1 := hG.falseNeg_le_one
      have hu_mem : ∀ d, u d ∈ Set.Icc 0 1 := fun d ↦
        ⟨by dsimp only [u]; nlinarith [(hτ_mem d).1, (hτ_mem d).2],
          by dsimp only [u]; nlinarith [(hτ_mem d).1, (hτ_mem d).2]⟩
      have hu₁_eq : (fun d ↦ 1 - τ₁ d * (1 - G.falseNeg)) = updatePair u d₁ d₂ a b := by
        ext d; dsimp only [τ₁, u, a, b, updatePair]
        simp only [Function.update_apply]; split_ifs <;> rfl
      have hu₂_eq : (fun d ↦ 1 - τ₂ d * (1 - G.falseNeg)) = updatePair u d₁ d₂ b a := by
        ext d; dsimp only [τ₂, u, a, b, updatePair]
        simp only [Function.update_apply]; split_ifs <;> rfl
      have hu_mid : updatePair u d₁ d₂ ((1 - lam) * a + lam * b) ((1 - lam) * b + lam * a) = u := by
        ext d
        have hm₁ : (1 - lam) * a + lam * b = u d₁ := by dsimp only [a, b, u]; rw [← hmix₁]; ring
        have hm₂ : (1 - lam) * b + lam * a = u d₂ := by dsimp only [a, b, u]; rw [← hmix₂]; ring
        dsimp only [updatePair]; simp only [Function.update_apply]
        split_ifs with h2 h1 <;> [exact h2 ▸ hm₂.symm ▸ rfl; exact h1 ▸ hm₁.symm ▸ rfl; rfl]
      have hobj_comb : (1 - lam) * scheduledObjective G q0 x (fun d _ ↦ τ₁ d) +
          lam * scheduledObjective G q0 x (fun d _ ↦ τ₂ d) ≤
          scheduledObjective G q0 x (fun d _ ↦ τ d) := by
        rw [scheduledObjective_def, scheduledObjective_def, scheduledObjective_def,
          scheduledTrajectory_sync_eq_syncRetentionTraj,
          scheduledTrajectory_sync_eq_syncRetentionTraj,
          scheduledTrajectory_sync_eq_syncRetentionTraj,
          hu₁_eq, hu₂_eq, ← expectedInfectionObjective_smul, ← expectedInfectionObjective_smul,
          ← expectedInfectionObjective_add]
        refine expectedInfectionObjective_mono fun d ↦ ?_
        have ht := syncRetentionTraj_tTransform_le (a := a) (b := b) hG hq0 hx hu_mem hd
          (by dsimp only [a]; nlinarith) (by dsimp only [a, b]; nlinarith)
          (by dsimp only [b]; nlinarith) hl0 hl1 d.succ
        dsimp only at ht; rwa [hu_mid] at ht
      rcases le_total (scheduledObjective G q0 x (fun d _ ↦ τ₁ d))
          (scheduledObjective G q0 x (fun d _ ↦ τ₂ d)) with hle12 | hle21
      · obtain ⟨τStar, hbin, hsum, hle⟩ := ih _
          (hk_def ▸ card_frac_updatePair_lt hd.ne hd₁ hd₂ hbin_end.symm) τ₁ hτ₁_mem hτ₁_sum rfl
        exact ⟨τStar, hbin, hsum, hle.trans (by nlinarith)⟩
      · obtain ⟨τStar, hbin, hsum, hle⟩ := ih _
          (hk_def ▸ card_frac_updatePair_lt hd.ne hd₁ hd₂ hbin_end) τ₂ hτ₂_mem hτ₂_sum rfl
        exact ⟨τStar, hbin, hsum, hle.trans (by nlinarith)⟩

/-- For any probability-bounded workplace graph `G`, initial risk `q0 ∈ [0, 1]^n`, presence
schedule `x` with `x d ∈ [0, 1]^n`, positive horizon `0 < D`, and uniform test budget `tc ≤ D`,
there exists a synchronized binary testing schedule `t` exhausting `tc` tests per employee whose
scheduled expected infection objective is at most the random-testing objective at daily probability
`tc / D`. -/
theorem exists_sync_binary_test_le_randomObjective {D n tc : ℕ} {G : WorkplaceGraph n}
    {q0 : Fin n → ℝ} {x : Fin D → Fin n → ℝ}
    (hD : 0 < D) (htc : tc ≤ D) (hG : G.IsProbBounded) (hq0 : IsUnitVec q0)
    (hx : ∀ d, IsUnitVec (x d)) :
    ∃ t : Fin D → Fin n → ℝ, IsBinarySchedule t ∧
      (∀ i : Fin n, ∑ d : Fin D, t d i = (tc : ℝ)) ∧
      MeetsTestCapacity (fun _ ↦ tc) t ∧
      scheduledObjective G q0 x t ≤ randomObjective G q0 x ((tc : ℝ) / (D : ℝ)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hpr_mem : ∀ _ : Fin D, ((tc : ℝ) / (D : ℝ)) ∈ Set.Icc 0 1 := fun _ ↦
    ⟨div_nonneg (Nat.cast_nonneg tc) hD_pos.le, (div_le_one hD_pos).mpr (Nat.cast_le.mpr htc)⟩
  have hpr_sum : ∑ _ : Fin D, ((tc : ℝ) / (D : ℝ)) = (tc : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ (tc : ℝ) hD_pos.ne'
  obtain ⟨τStar, hbin, hsum, hle⟩ :=
    exists_binary_sync_le_of_sum_nat hG hq0 hx (fun _ ↦ (tc : ℝ) / (D : ℝ)) hpr_mem hpr_sum
  refine ⟨fun d _ ↦ τStar d, fun d _ ↦ hbin d, fun _ ↦ hsum, fun _ ↦ hsum.le, ?_⟩
  rwa [randomObjective_eq_scheduledObjective]

/-- **Dominance of Model 1 over Model 2 under uniform test capacity**: for `0 < D`, `tc ≤ D`, a
probability-bounded workplace graph `P.graph`, initial infection vector `P.initRisk ∈ [0, 1]^n`,
and nonempty feasible set `model2FeasibleSet P`, the optimal expected infection risk of Model 1
under uniform test capacity `fun _ ↦ tc` is at most that of Model 2 under daily random testing
probability `tc / D`. -/
theorem model1OptVal_le_model2OptVal {D n tc : ℕ} (P : SchedulingProblem D n)
    (hD : 0 < D) (htc : tc ≤ D) (hG : P.graph.IsProbBounded) (hq0 : IsUnitVec P.initRisk)
    (hfeas : (model2FeasibleSet P).Nonempty) :
    model1OptVal P (fun _ ↦ tc) ≤ model2OptVal P ((tc : ℝ) / (D : ℝ)) := by
  obtain ⟨⟨xStar, hxStar, hx_eq⟩, _⟩ := model2OptVal_mem_and_le P ((tc : ℝ) / (D : ℝ)) hfeas
  obtain ⟨tStar, ht_bin, _, ht_cap, hobj_le⟩ :=
    exists_sync_binary_test_le_randomObjective hD htc hG hq0 hxStar.isUnitVec
  have hxtStar : (xStar, tStar) ∈ model1FeasibleSet P (fun _ ↦ tc) := ⟨hxStar, ht_bin, ht_cap⟩
  calc model1OptVal P (fun _ ↦ tc)
      ≤ model1Objective P (xStar, tStar) :=
        (model1OptVal_mem_and_le P (fun _ ↦ tc) hfeas).2 (xStar, tStar) hxtStar
    _ ≤ model2Objective P ((tc : ℝ) / (D : ℝ)) xStar := hobj_le
    _ = model2OptVal P ((tc : ℝ) / (D : ℝ)) := hx_eq

/-! ### 5. Strict improvement witness and sharpness of uniform test capacity -/

private lemma scheduledObjective_two_days {n : ℕ} (G : WorkplaceGraph n) (q0 : Fin n → ℝ)
    (x t : Fin 2 → Fin n → ℝ) :
    scheduledObjective G q0 x t = (1 / (2 * (n : ℝ))) *
      ((∑ i : Fin n, scheduledUpdateStep G (x 0) (t 0) q0 i) +
        ∑ i : Fin n,
          scheduledUpdateStep G (x 1) (t 1) (scheduledUpdateStep G (x 0) (t 0) q0) i) := by
  rw [scheduledObjective_def, expectedInfectionObjective_def, Fin.sum_univ_two,
    scheduledTrajectory_succ, Fin.castSucc_zero, scheduledTrajectory_zero,
    scheduledTrajectory_succ, show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl,
    scheduledTrajectory_succ, Fin.castSucc_zero, scheduledTrajectory_zero]; norm_num

/-- Two-day scheduling problem on the admissible two-employee network `erratum1Graph` (`FN = 1/5`,
`br = 1/1000`, `β = 1/10`, `p_{01} = 1/2`) requiring both employees on-site on both days. -/
noncomputable def twoDayProblem : SchedulingProblem 2 2 :=
  SchedulingProblem.ofScaledInit erratum1Graph [⟨Finset.univ, 2⟩] [⟨Finset.univ, 2⟩] (fun _ ↦ 2)
theorem twoDayProblem_def :
    twoDayProblem = SchedulingProblem.ofScaledInit erratum1Graph [⟨Finset.univ, 2⟩]
      [⟨Finset.univ, 2⟩] (fun _ ↦ 2) := rfl

/-- On `erratum1Graph` over `D = 2` days with both employees working on-site (`x = 1`), testing on
day `0` (`tc = 1` test per employee) yields a strictly lower expected infection risk than uniform
daily random testing at rate `1 / 2`. -/
theorem scheduledObjective_lt_randomObjective_two_days :
    scheduledObjective erratum1Graph (scaledInitRisk erratum1Graph) (1 : Fin 2 → Fin 2 → ℝ)
      (fun (d : Fin 2) _ ↦ if d = 0 then 1 else 0) <
      randomObjective erratum1Graph (scaledInitRisk erratum1Graph)
        (1 : Fin 2 → Fin 2 → ℝ) (1 / 2) := by
  have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [randomObjective_eq_scheduledObjective, scheduledObjective_two_days,
    scheduledObjective_two_days]
  simp only [Fin.sum_univ_two, scheduledUpdateStep_apply, contactGraphUpdate_apply,
    herase0, herase1, Finset.prod_singleton, applyScheduledTest_apply, scaledInitRisk_apply,
    erratum1Graph_contactProb, erratum1Graph_transProb, erratum1Graph_falseNeg,
    erratum1Graph_bgRisk, Pi.one_apply]; norm_num

/-- On `twoDayProblem`, `model2FeasibleSet twoDayProblem` equals `{1}`, and `model1OptVal` with
`tc = 1` test per employee is strictly smaller than `model2OptVal` at daily random testing
probability `1 / 2`. -/
theorem model1OptVal_lt_model2OptVal_two_days :
    model1OptVal twoDayProblem (fun _ ↦ 1) < model2OptVal twoDayProblem (1 / 2) := by
  have h1_mem : (1 : Fin 2 → Fin 2 → ℝ) ∈ model2FeasibleSet twoDayProblem := by
    rw [mem_model2FeasibleSet, isModel2Feasible_iff, twoDayProblem_def,
      SchedulingProblem.isFeasiblePresence_iff]
    refine ⟨isBinarySchedule_one 2 2, ?_, ?_, fun _ ↦ by norm_num [Fin.sum_univ_two]⟩
    · intro r hr; simp only [SchedulingProblem.ofScaledInit_tasks, List.mem_singleton] at hr
      subst hr; intro d; norm_num [Fin.sum_univ_two]
    · intro l hl; simp only [SchedulingProblem.ofScaledInit_rooms, List.mem_singleton] at hl
      subst hl; intro d; norm_num [Fin.sum_univ_two]
  have h1_unique : ∀ x ∈ model2FeasibleSet twoDayProblem, x = 1 := by
    intro x hx; rw [mem_model2FeasibleSet, isModel2Feasible_iff, twoDayProblem_def,
      SchedulingProblem.isFeasiblePresence_iff] at hx
    have htask := hx.2.1 ⟨Finset.univ, 2⟩ (by simp)
    ext d i; have hd := htask d; simp only [Fin.sum_univ_two, Nat.cast_ofNat] at hd
    have h0 := hx.1.le_one d 0; have h1 := hx.1.le_one d 1
    match i with | 0 | 1 => simp only [Pi.one_apply]; linarith
  have hfeas : (model2FeasibleSet twoDayProblem).Nonempty := ⟨1, h1_mem⟩
  obtain ⟨⟨xStar, hxStar, hx_eq⟩, _⟩ := model2OptVal_mem_and_le twoDayProblem (1 / 2) hfeas
  rw [h1_unique xStar hxStar] at hx_eq
  let t0 : Fin 2 → Fin 2 → ℝ := fun d _ ↦ if d = 0 then 1 else 0
  have ht0_feas : (1, t0) ∈ model1FeasibleSet twoDayProblem (fun _ ↦ 1) := by
    refine ⟨h1_mem, fun d _ ↦ by dsimp only [t0]; split_ifs <;> simp, fun _ ↦ ?_⟩
    dsimp only [t0]; norm_num [Fin.sum_univ_two]
  calc model1OptVal twoDayProblem (fun _ ↦ 1)
      ≤ model1Objective twoDayProblem (1, t0) :=
        (model1OptVal_mem_and_le twoDayProblem (fun _ ↦ 1) hfeas).2 (1, t0) ht0_feas
    _ < model2Objective twoDayProblem (1 / 2) 1 := by
        simpa only [model1Objective_apply, model2Objective_apply, twoDayProblem_def,
          SchedulingProblem.ofScaledInit_graph, SchedulingProblem.ofScaledInit_initRisk] using
          scheduledObjective_lt_randomObjective_two_days
    _ = model2OptVal twoDayProblem (1 / 2) := hx_eq

/-- Admissible four-employee star contact network (`FN = 0`, `br = 1/2`) centered at employee `3`
witnessing failure of binary dominance under heterogeneous test capacities `![0, 0, 0, 1]`. -/
noncomputable def heteroStarGraph : WorkplaceGraph 4 where
  contactProb := fun i j ↦
    if i = 3 then ![1 / 2, 1, 1 / 2, 0] j else if j = 3 then ![1 / 2, 1, 1 / 2, 0] i else 0
  transProb := ![1, 1, 0, 1]
  falseNeg := 0
  bgRisk := 1 / 2
theorem heteroStarGraph_contactProb (i j : Fin 4) :
    heteroStarGraph.contactProb i j =
      if i = 3 then ![1 / 2, 1, 1 / 2, 0] j else if j = 3 then ![1 / 2, 1, 1 / 2, 0] i else 0 :=
  rfl
@[simp, grind =] theorem heteroStarGraph_transProb (i : Fin 4) :
    heteroStarGraph.transProb i = (![1, 1, 0, 1] : Fin 4 → ℝ) i := rfl
@[simp, grind =] theorem heteroStarGraph_falseNeg : heteroStarGraph.falseNeg = 0 := rfl
@[simp, grind =] theorem heteroStarGraph_bgRisk : heteroStarGraph.bgRisk = 1 / 2 := rfl

/-- `heteroStarGraph` satisfies every standing admissibility condition of `WorkplaceGraph`. -/
theorem heteroStarGraph_isAdmissible : heteroStarGraph.IsAdmissible := by
  rw [WorkplaceGraph.isAdmissible_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, by norm_num, by norm_num⟩
  · match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      norm_num [heteroStarGraph_contactProb]
  · match i with | 0 | 1 | 2 | 3 => norm_num [heteroStarGraph_contactProb]
  · match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      norm_num [heteroStarGraph_contactProb]
  · match i with | 0 | 1 | 2 | 3 => norm_num

private lemma prod_erase_fin4 (f : Fin 4 → ℝ) (i : Fin 4) :
    ∏ j ∈ Finset.univ.erase i, f j =
      ![f 1 * (f 2 * f 3), f 0 * (f 2 * f 3), f 0 * (f 1 * f 3), f 0 * (f 1 * f 2)] i := by
  match i with
  | 0 => rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; rfl
  | 1 => rw [show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; rfl
  | 2 => rw [show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; rfl
  | 3 => rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; rfl

private lemma heteroStarGraph_step_eval (x t q : Fin 4 → ℝ) :
    scheduledUpdateStep heteroStarGraph x t q =
      ![1 - (1 - q 0 * (1 - t 0)) * (1 - (1 / 2) * x 0 * x 3 * (q 3 * (1 - t 3))),
        1 - (1 - q 1 * (1 - t 1)) * (1 - 1 * x 1 * x 3 * (q 3 * (1 - t 3))), q 2 * (1 - t 2),
        1 - (1 - q 3 * (1 - t 3)) * ((1 - (1 / 2) * x 3 * x 0 * (q 0 * (1 - t 0))) *
          ((1 - 1 * x 3 * x 1 * (q 1 * (1 - t 1))) *
            (1 - (1 / 2) * x 3 * x 2 * (q 2 * (1 - t 2)))))] := by
  ext i; rw [scheduledUpdateStep_apply, contactGraphUpdate_apply, prod_erase_fin4]
  match i with
  | 0 | 1 | 2 | 3 =>
    simp only [applyScheduledTest_apply, heteroStarGraph_contactProb, heteroStarGraph_transProb,
      heteroStarGraph_falseNeg]; norm_num

/-- **Sharpness of uniform test capacity**: when per-employee test capacities `testCap` vary across
employees (`testCap = ![0, 0, 0, 1]` over `D = 2` days) while each employee `i` tests daily at
fractional rate `testCap i / 2`, there exist an admissible four-employee network `G`, an initial
risk vector `q0 ∈ [0, 1]^4`, and a binary presence schedule `x` such that every binary testing
schedule `t` obeying `MeetsTestCapacity testCap t` yields strictly higher expected infection risk
than the fractional schedule `fun _ i ↦ testCap i / 2` (and hence so does their `sInf`). -/
theorem exists_heterogeneous_testCap_gt_random :
    ∃ (G : WorkplaceGraph 4) (q0 : Fin 4 → ℝ) (x : Fin 2 → Fin 4 → ℝ) (testCap : Fin 4 → ℕ),
      G.IsAdmissible ∧ IsUnitVec q0 ∧ IsBinarySchedule x ∧ (∀ i, testCap i ≤ 2) ∧
      (∀ t : Fin 2 → Fin 4 → ℝ, IsBinarySchedule t → MeetsTestCapacity testCap t →
        scheduledObjective G q0 x (fun _ i ↦ (testCap i : ℝ) / 2) <
          scheduledObjective G q0 x t) ∧
      scheduledObjective G q0 x (fun _ i ↦ (testCap i : ℝ) / 2) <
        sInf (scheduledObjective G q0 x ''
          {t | IsBinarySchedule t ∧ MeetsTestCapacity testCap t}) := by
  let q0 : Fin 4 → ℝ := ![0, 1, 9 / 10, 1]
  let x : Fin 2 → Fin 4 → ℝ := ![![1, 1, 1, 1], ![1, 0, 1, 1]]
  let testCap : Fin 4 → ℕ := ![0, 0, 0, 1]
  have hq0 : IsUnitVec q0 := isUnitVec_iff.mpr fun i ↦ by
    match i with | 0 | 1 | 2 | 3 => norm_num [q0]
  have hx : IsBinarySchedule x := fun d i ↦ by
    match d, i with | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 => simp [x]
  have hcap : ∀ i : Fin 4, testCap i ≤ 2 := fun i ↦ by match i with | 0 | 1 | 2 | 3 => decide
  have hall : ∀ t : Fin 2 → Fin 4 → ℝ, IsBinarySchedule t → MeetsTestCapacity testCap t →
      scheduledObjective heteroStarGraph q0 x (fun _ i ↦ (testCap i : ℝ) / 2) <
        scheduledObjective heteroStarGraph q0 x t := by
    have hfrac : scheduledObjective heteroStarGraph q0 x (fun _ i ↦ (testCap i : ℝ) / 2) =
        1999 / 2560 := by
      rw [scheduledObjective_two_days]
      simp only [Fin.sum_univ_four, heteroStarGraph_step_eval]; norm_num [q0, x, testCap]
    let t10 : Fin 2 → Fin 4 → ℝ := ![![0, 0, 0, 1], ![0, 0, 0, 0]]
    let t01 : Fin 2 → Fin 4 → ℝ := ![![0, 0, 0, 0], ![0, 0, 0, 1]]
    have ht10 : 1999 / 2560 < scheduledObjective heteroStarGraph q0 x t10 := by
      rw [scheduledObjective_two_days]
      simp only [Fin.sum_univ_four, heteroStarGraph_step_eval]; norm_num [q0, x, t10]
    have ht01 : 1999 / 2560 < scheduledObjective heteroStarGraph q0 x t01 := by
      rw [scheduledObjective_two_days]
      simp only [Fin.sum_univ_four, heteroStarGraph_step_eval]; norm_num [q0, x, t01]
    intro t ht_bin ht_cap
    have ht_zero_col : ∀ d : Fin 2, t d 0 = 0 ∧ t d 1 = 0 ∧ t d 2 = 0 := by
      have hc0 := ht_cap 0; have hc1 := ht_cap 1; have hc2 := ht_cap 2
      simp only [Fin.sum_univ_two, testCap, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Nat.cast_zero] at hc0 hc1 hc2
      intro d
      match d with
      | 0 | 1 =>
        exact ⟨by linarith [ht_bin.nonneg 0 0, ht_bin.nonneg 1 0],
          by linarith [ht_bin.nonneg 0 1, ht_bin.nonneg 1 1],
          by linarith [ht_bin.nonneg 0 2, ht_bin.nonneg 1 2]⟩
    have hc3 := ht_cap 3
    simp only [Fin.sum_univ_two, testCap, Matrix.cons_val, Nat.cast_one] at hc3
    have ht_le_or : t ≤ t10 ∨ t = t01 := by
      rcases ht_bin 1 3 with h1_0 | h1_1
      · left; intro d i; obtain ⟨hz0, hz1, hz2⟩ := ht_zero_col d
        match d, i with
        | 0, 0 | 1, 0 => simp [hz0, t10]
        | 0, 1 | 1, 1 => simp [hz1, t10]
        | 0, 2 | 1, 2 => simp [hz2, t10]
        | 0, 3 => simpa [t10] using ht_bin.le_one 0 3
        | 1, 3 => simp [h1_0, t10]
      · right; have h0_0 : t 0 3 = 0 := by linarith [ht_bin.nonneg 0 3]
        ext d i; obtain ⟨hz0, hz1, hz2⟩ := ht_zero_col d
        match d, i with
        | 0, 0 | 1, 0 => simp [hz0, t01]
        | 0, 1 | 1, 1 => simp [hz1, t01]
        | 0, 2 | 1, 2 => simp [hz2, t01]
        | 0, 3 => simp [h0_0, t01]
        | 1, 3 => simp [h1_1, t01]
    rw [hfrac]
    rcases ht_le_or with hle10 | rfl
    · have ht10_bin : IsBinarySchedule t10 := fun d i ↦ by
        match d, i with | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3 => simp [t10]
      exact ht10.trans_le (scheduledObjective_anti_test heteroStarGraph_isAdmissible.isProbBounded
        hq0 hx.isUnitVec ht_bin.isUnitVec ht10_bin.isUnitVec hle10)
    · exact ht01
  have hfin : {t : Fin 2 → Fin 4 → ℝ | IsBinarySchedule t ∧ MeetsTestCapacity testCap t}.Finite :=
    (finite_setOf_isBinarySchedule 2 4).subset fun _ ht ↦ ht.1
  have hne : {t : Fin 2 → Fin 4 → ℝ | IsBinarySchedule t ∧ MeetsTestCapacity testCap t}.Nonempty :=
    ⟨0, isBinarySchedule_zero 2 4, meetsTestCapacity_zero 2 testCap⟩
  obtain ⟨tStar, htStar, _, heq, _⟩ :=
    exists_minimizer_eq_sInf hfin hne (scheduledObjective heteroStarGraph q0 x)
  exact ⟨heteroStarGraph, q0, x, testCap, heteroStarGraph_isAdmissible, hq0, hx, hcap, hall,
    heq ▸ hall tStar htStar.1 htStar.2⟩

end Papers.arxiv_2301_03382
