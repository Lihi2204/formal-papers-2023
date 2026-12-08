module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Chandler, Bernd Porr, Alice
   Miller, Giulia Lafratta, "Model Checking for Closed-Loop Robot Reactive Planning",
   arXiv:2311.09780, https://arxiv.org/abs/2311.09780, DOI: https://doi.org/10.4204/EPTCS.395.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.TransitionSystem.Defs
public import Papers.arxiv_2311_09780.Prerequisites.Logic.TransitionSystem.SimulationLogic
public import PaperLib.Logic.TransitionSystem.RegularSafety
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Closed-Loop Reactive Planning

Core data types, geometric planner parameters, discrete control tasks, atomic propositions,
horizon state sets, and the 15-state task-driven finite transition system from Chandler, Porr,
Miller, and Lafratta (`arXiv:2311.09780`).

## Main declarations

* `PlannerParams`, `PlannerParams.defaultCulDeSac`: geometric clearance and horizon parameters
  `(dSafe, dMin, dMax, beta, wheelbase, tol)` and the benchmark cul-de-sac instance.
* `ControlTask`: discrete robot action alphabet `Act = {T0, TL, TR}`.
* `RobotProp`: atomic proposition alphabet `AP = {safe, horizon}`.
* `horizonStates`, `leftStates`, `rightStates`, `fixedStates`: fixed partition of the 15-state
  abstraction `Fin 15` into horizon states `{3, 4, 7, 8, 11, 12, 14}`, left/right lateral
  groups, and fixed states `{0, 1, 2, 13, 14}`.
* `taskDrivenSucc`, `taskDrivenTSOfSafe`, `extractPlan`: computable successor lists, labeled
  transition system parameterized by safe horizon states, and plan extraction excluding the final
  return-to-`T0` transition.
* `taskDrivenSymmSucc`, `taskDrivenSymmTSOfSafe`: variant adding the symmetric right-turnaround
  transition `s2 --TR--> s13` for comparison.

## Source correspondence

`main.tex`:
* `ControlTask`: `Act = {T_0, T_L, T_R}`.
* `RobotProp`: `AP = {safe, horizon}`.
* `horizonStates`, `leftStates`, `rightStates`, `fixedStates`, `taskDrivenTSOfSafe`: 15-state
  task-driven finite transition system `(S, Act, ->, I, AP, L)`.
* `PlannerParams`: parameters $d_{safe}, d_{min}, d_{max}, \beta, L, tol$.
* `extractPlan`: exclusion of the terminal transition to a safe horizon state returning to $T_0$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_09780

/-! ## Planner Parameters -/

/-- Geometric and horizon parameters for the 2D LiDAR point-cloud abstraction: safe rotation
clearance `dSafe`, minimum lateral travel threshold `dMin`, maximum lateral horizon `dMax`,
longitudinal extension factor `beta`, robot wheelbase `wheelbase`, and lateral tolerance `tol`. -/
@[ext]
structure PlannerParams where
  /-- Radius / half-width of the robot safe rotation zone (`d_safe > 0`). -/
  dSafe : ℝ
  /-- Minimum lateral travel threshold for three-step planning (`d_min > 0`). -/
  dMin : ℝ
  /-- Maximum lateral horizon distance (`d_min ≤ d_max`). -/
  dMax : ℝ
  /-- Longitudinal band extension factor (`β > 1`). -/
  beta : ℝ
  /-- Robot wheelbase `L > 0`. -/
  wheelbase : ℝ
  /-- Lateral corridor width tolerance `tol ≥ 0`. -/
  tol : ℝ
  /-- Positivity of `dSafe`. -/
  hdSafe : 0 < dSafe
  /-- Positivity of `dMin`. -/
  hdMin : 0 < dMin
  /-- Ordering `dMin ≤ dMax`. -/
  hdMax : dMin ≤ dMax
  /-- Strict extension factor `1 < beta`. -/
  hbeta : 1 < beta
  /-- Positivity of `wheelbase`. -/
  hwheelbase : 0 < wheelbase
  /-- Nonnegativity of `tol`. -/
  htol : 0 ≤ tol

namespace PlannerParams

/-- Concrete benchmark parameters for the cul-de-sac test case (`dSafe = 0.25`, `dMin = 0.5`,
`dMax = 1.0`, `beta = 2.0`, `wheelbase = 0.2`, `tol = 0.1`). -/
def defaultCulDeSac : PlannerParams where
  dSafe := 0.25
  dMin := 0.5
  dMax := 1.0
  beta := 2.0
  wheelbase := 0.2
  tol := 0.1
  hdSafe := by norm_num
  hdMin := by norm_num
  hdMax := by norm_num
  hbeta := by norm_num
  hwheelbase := by norm_num
  htol := by norm_num

@[simp] theorem defaultCulDeSac_dSafe : defaultCulDeSac.dSafe = 0.25 := rfl
@[simp] theorem defaultCulDeSac_dMin : defaultCulDeSac.dMin = 0.5 := rfl
@[simp] theorem defaultCulDeSac_dMax : defaultCulDeSac.dMax = 1.0 := rfl
@[simp] theorem defaultCulDeSac_beta : defaultCulDeSac.beta = 2.0 := rfl
@[simp] theorem defaultCulDeSac_wheelbase : defaultCulDeSac.wheelbase = 0.2 := rfl
@[simp] theorem defaultCulDeSac_tol : defaultCulDeSac.tol = 0.1 := rfl

/-- Default `PlannerParams` instance given by `PlannerParams.defaultCulDeSac`. -/
instance : Inhabited PlannerParams := ⟨defaultCulDeSac⟩

/-- Maximum lateral horizon `dMax` is strictly positive. -/
theorem dMax_pos (p : PlannerParams) : 0 < p.dMax := lt_of_lt_of_le p.hdMin p.hdMax

/-- Extended longitudinal horizon `beta * dSafe` strictly exceeds `dSafe`. -/
theorem dSafe_lt_beta_mul_dSafe (p : PlannerParams) : p.dSafe < p.beta * p.dSafe := by
  nlinarith [p.hdSafe, p.hbeta]

end PlannerParams

/-! ## Discrete Control Tasks, Atomic Propositions, and State Sets -/

/-- Discrete control tasks `Act = {T_0, T_L, T_R}`: straight resting task `T0`, left 90-degree
turn `TL`, and right 90-degree turn `TR`. -/
inductive ControlTask : Type where
  /-- Preferred resting task: drive straight ahead. -/
  | T0 : ControlTask
  /-- Temporary control task: turn 90 degrees left. -/
  | TL : ControlTask
  /-- Temporary control task: turn 90 degrees right. -/
  | TR : ControlTask
  deriving DecidableEq, Repr

/-- Finite enumeration of the three discrete control tasks `T0`, `TL`, `TR`. -/
instance : Fintype ControlTask where
  elems := {.T0, .TL, .TR}
  complete x := by cases x <;> simp

/-- Atomic propositions `AP = {safe, horizon}` labeling states of the task-driven transition
system. -/
inductive RobotProp : Type where
  /-- Runtime reachability proposition indicating disturbance-free execution corridor. -/
  | safe : RobotProp
  /-- A priori fixed proposition identifying valid planning horizon states. -/
  | horizon : RobotProp
  deriving DecidableEq, Repr

/-- Finite enumeration of the two atomic propositions `safe` and `horizon`. -/
instance : Fintype RobotProp where
  elems := {.safe, .horizon}
  complete x := by cases x <;> simp

/-- Fixed set of horizon states `{s3, s4, s7, s8, s11, s12, s14}` where `RobotProp.horizon` is
true a priori. -/
def horizonStates : Finset (Fin 15) := {3, 4, 7, 8, 11, 12, 14}

/-- Definitional unfolding of `horizonStates`. -/
lemma horizonStates_def : horizonStates = {3, 4, 7, 8, 11, 12, 14} := rfl

@[simp, grind =]
theorem mem_horizonStates_iff (s : Fin 15) :
    s ∈ horizonStates ↔ s = 3 ∨ s = 4 ∨ s = 7 ∨ s = 8 ∨ s = 11 ∨ s = 12 ∨ s = 14 := by
  rw [horizonStates_def]; simp

/-- Positive lateral state set `S_left = {s3, s5, s7, s9, s11}`. -/
def leftStates : Finset (Fin 15) := {3, 5, 7, 9, 11}

/-- Definitional unfolding of `leftStates`. -/
lemma leftStates_def : leftStates = {3, 5, 7, 9, 11} := rfl

@[simp, grind =]
theorem mem_leftStates_iff (s : Fin 15) :
    s ∈ leftStates ↔ s = 3 ∨ s = 5 ∨ s = 7 ∨ s = 9 ∨ s = 11 := by
  rw [leftStates_def]; simp

/-- Negative lateral state set `S_right = {s4, s6, s8, s10, s12}`. -/
def rightStates : Finset (Fin 15) := {4, 6, 8, 10, 12}

/-- Definitional unfolding of `rightStates`. -/
lemma rightStates_def : rightStates = {4, 6, 8, 10, 12} := rfl

@[simp, grind =]
theorem mem_rightStates_iff (s : Fin 15) :
    s ∈ rightStates ↔ s = 4 ∨ s = 6 ∨ s = 8 ∨ s = 10 ∨ s = 12 := by
  rw [rightStates_def]; simp

/-- Fixed spatial point states `{s0, s1, s2, s13, s14}` independent of lateral disturbances. -/
def fixedStates : Finset (Fin 15) := {0, 1, 2, 13, 14}

/-- Definitional unfolding of `fixedStates`. -/
lemma fixedStates_def : fixedStates = {0, 1, 2, 13, 14} := rfl

@[simp, grind =]
theorem mem_fixedStates_iff (s : Fin 15) :
    s ∈ fixedStates ↔ s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 13 ∨ s = 14 := by
  rw [fixedStates_def]; simp

/-- Left, right, and fixed states are pairwise disjoint. -/
theorem leftStates_rightStates_fixedStates_disjoint :
    Disjoint leftStates rightStates ∧ Disjoint leftStates fixedStates ∧
      Disjoint rightStates fixedStates := by
  decide

/-- Left, right, and fixed states partition all 15 states `Fin 15`. -/
theorem leftStates_union_rightStates_union_fixedStates :
    leftStates ∪ rightStates ∪ fixedStates = Finset.univ := by
  decide

/-! ## Task-Driven Finite Transition System and Plan Extraction -/

/-- Outgoing labeled transitions of the 15-state task-driven reasoning tree rooted at `s0`. -/
def taskDrivenSucc (s : Fin 15) : List (ControlTask × Fin 15) :=
  match s with
  | 0 => [(.TL, 1), (.TR, 2)]
  | 1 => [(.T0, 3), (.TL, 13)]
  | 2 => [(.T0, 4)]
  | 3 => [(.TR, 5), (.TL, 9)]
  | 4 => [(.TL, 6), (.TR, 10)]
  | 5 => [(.T0, 7)]
  | 6 => [(.T0, 8)]
  | 9 => [(.T0, 11)]
  | 10 => [(.T0, 12)]
  | 13 => [(.T0, 14)]
  | _ => []

/-- Definitional unfolding of `taskDrivenSucc`. -/
lemma taskDrivenSucc_def (s : Fin 15) :
    taskDrivenSucc s = match s with
      | 0 => [(.TL, 1), (.TR, 2)]
      | 1 => [(.T0, 3), (.TL, 13)]
      | 2 => [(.T0, 4)]
      | 3 => [(.TR, 5), (.TL, 9)]
      | 4 => [(.TL, 6), (.TR, 10)]
      | 5 => [(.T0, 7)]
      | 6 => [(.T0, 8)]
      | 9 => [(.T0, 11)]
      | 10 => [(.T0, 12)]
      | 13 => [(.T0, 14)]
      | _ => [] := rfl

/-- Task-driven finite transition system `TS` parameterized by the set `safeStates` of safe
horizon states (`I = {0}`, `L s` marks `.safe` on `safeStates` and `.horizon` on
`horizonStates`). -/
def taskDrivenTSOfSafe (safeStates : Finset (Fin 15)) :
    LabelledTS (Fin 15) ControlTask RobotProp where
  trans a := {r | (a, r.2) ∈ taskDrivenSucc r.1}
  init := {0}
  label s := (if s ∈ safeStates then {.safe} else ∅) ∪ (if s ∈ horizonStates then {.horizon} else ∅)

/-- Definitional unfolding of `taskDrivenTSOfSafe`. -/
lemma taskDrivenTSOfSafe_def (safeStates : Finset (Fin 15)) :
    taskDrivenTSOfSafe safeStates =
      { trans := fun a => {r | (a, r.2) ∈ taskDrivenSucc r.1}
        init := {0}
        label := fun s =>
          (if s ∈ safeStates then {.safe} else ∅) ∪
            (if s ∈ horizonStates then {.horizon} else ∅) } := rfl

@[simp, grind =]
theorem mem_taskDrivenTSOfSafe_trans_iff (safeStates : Finset (Fin 15))
    {a : ControlTask} {s t : Fin 15} :
    (s, t) ∈ (taskDrivenTSOfSafe safeStates).trans a ↔ (a, t) ∈ taskDrivenSucc s := Iff.rfl

@[simp, grind =]
theorem mem_taskDrivenTSOfSafe_init_iff (safeStates : Finset (Fin 15)) {s : Fin 15} :
    s ∈ (taskDrivenTSOfSafe safeStates).init ↔ s = 0 := Iff.rfl

@[simp, grind =]
theorem safe_mem_taskDrivenTSOfSafe_label_iff (safeStates : Finset (Fin 15)) (s : Fin 15) :
    RobotProp.safe ∈ (taskDrivenTSOfSafe safeStates).label s ↔ s ∈ safeStates := by
  simp [taskDrivenTSOfSafe_def]

@[simp, grind =]
theorem horizon_mem_taskDrivenTSOfSafe_label_iff (safeStates : Finset (Fin 15)) (s : Fin 15) :
    RobotProp.horizon ∈ (taskDrivenTSOfSafe safeStates).label s ↔ s ∈ horizonStates := by
  simp [taskDrivenTSOfSafe_def]

/-- Every state-action pair `(s, a)` has at most one successor in `taskDrivenTSOfSafe`. -/
theorem taskDrivenTSOfSafe_trans_deterministic {safeStates : Finset (Fin 15)}
    {s t₁ t₂ : Fin 15} {a : ControlTask}
    (h₁ : (s, t₁) ∈ (taskDrivenTSOfSafe safeStates).trans a)
    (h₂ : (s, t₂) ∈ (taskDrivenTSOfSafe safeStates).trans a) : t₁ = t₂ := by
  rw [mem_taskDrivenTSOfSafe_trans_iff, taskDrivenSucc_def] at h₁ h₂
  fin_cases s <;> cases a <;> simp at h₁ h₂ <;> exact h₁.trans h₂.symm

/-- Control-plan extraction from a finite solution path action sequence: drops the final
transition into a safe horizon state, which represents returning to the resting task `T0`. -/
def extractPlan (acts : List ControlTask) : List ControlTask := acts.dropLast

/-- Definitional unfolding of `extractPlan`. -/
lemma extractPlan_def (acts : List ControlTask) : extractPlan acts = acts.dropLast := rfl

@[simp, grind =]
theorem extractPlan_nil : extractPlan [] = [] := rfl

@[simp, grind =]
theorem extractPlan_append_singleton (acts : List ControlTask) (a : ControlTask) :
    extractPlan (acts ++ [a]) = acts := by
  simp [extractPlan_def]

/-- Symmetric turnaround successor variant adding the right-turnaround edge `s2 --TR--> s13` so
both `⟨T_L, T_L⟩` and `⟨T_R, T_R⟩` reach the turnaround horizon state `s14`. -/
def taskDrivenSymmSucc (s : Fin 15) : List (ControlTask × Fin 15) :=
  match s with
  | 2 => [(.T0, 4), (.TR, 13)]
  | _ => taskDrivenSucc s

/-- Definitional unfolding of `taskDrivenSymmSucc`. -/
lemma taskDrivenSymmSucc_def (s : Fin 15) :
    taskDrivenSymmSucc s = match s with
      | 2 => [(.T0, 4), (.TR, 13)]
      | _ => taskDrivenSucc s := rfl

/-- Task-driven finite transition system equipped with the symmetric right-turnaround edge
`s2 --TR--> s13`. -/
def taskDrivenSymmTSOfSafe (safeStates : Finset (Fin 15)) :
    LabelledTS (Fin 15) ControlTask RobotProp where
  trans a := {r | (a, r.2) ∈ taskDrivenSymmSucc r.1}
  init := {0}
  label s := (if s ∈ safeStates then {.safe} else ∅) ∪ (if s ∈ horizonStates then {.horizon} else ∅)

/-- Definitional unfolding of `taskDrivenSymmTSOfSafe`. -/
lemma taskDrivenSymmTSOfSafe_def (safeStates : Finset (Fin 15)) :
    taskDrivenSymmTSOfSafe safeStates =
      { trans := fun a => {r | (a, r.2) ∈ taskDrivenSymmSucc r.1}
        init := {0}
        label := fun s =>
          (if s ∈ safeStates then {.safe} else ∅) ∪
            (if s ∈ horizonStates then {.horizon} else ∅) } := rfl

@[simp, grind =]
theorem mem_taskDrivenSymmTSOfSafe_trans_iff (safeStates : Finset (Fin 15))
    {a : ControlTask} {s t : Fin 15} :
    (s, t) ∈ (taskDrivenSymmTSOfSafe safeStates).trans a ↔ (a, t) ∈ taskDrivenSymmSucc s :=
  Iff.rfl

@[simp, grind =]
theorem mem_taskDrivenSymmTSOfSafe_init_iff (safeStates : Finset (Fin 15)) {s : Fin 15} :
    s ∈ (taskDrivenSymmTSOfSafe safeStates).init ↔ s = 0 := Iff.rfl

@[simp, grind =]
theorem safe_mem_taskDrivenSymmTSOfSafe_label_iff (safeStates : Finset (Fin 15)) (s : Fin 15) :
    RobotProp.safe ∈ (taskDrivenSymmTSOfSafe safeStates).label s ↔ s ∈ safeStates := by
  simp [taskDrivenSymmTSOfSafe_def]

@[simp, grind =]
theorem horizon_mem_taskDrivenSymmTSOfSafe_label_iff (safeStates : Finset (Fin 15)) (s : Fin 15) :
    RobotProp.horizon ∈ (taskDrivenSymmTSOfSafe safeStates).label s ↔ s ∈ horizonStates := by
  simp [taskDrivenSymmTSOfSafe_def]

end Papers.arxiv_2311_09780
