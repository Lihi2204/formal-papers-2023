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

public import Papers.arxiv_2311_09780.Defs
public import Papers.arxiv_2311_09780.PointCloud
public import Papers.arxiv_2311_09780.HorizonUpdate
public import PaperLib.Logic.TransitionSystem.Defs
public import Papers.arxiv_2311_09780.Prerequisites.Logic.TransitionSystem.SimulationLogic
public import PaperLib.Logic.TransitionSystem.RegularSafety

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# LTL Specification, Product Model Checking, and Cul-de-Sac Planning Results

Formalization of LTL regular-safety trajectory specification, the 15-state task-driven finite
transition system, synchronous NFA product reduction, computable forward depth-first search
model checking, and the one-step vs. multi-step cul-de-sac results from Chandler, Porr, Miller,
and Lafratta (`arXiv:2311.09780`).

## Main declarations

* `robotInvariant`, `robotSafety`, `robotSolutionProp`, `robotInvariantNFA`,
  `robotFirstViolationNFA`: LTL state invariant $\varphi = \neg(\mathrm{safe} \land
  \mathrm{horizon})$, regular safety specification $\square \varphi$, negated solution
  condition, and two-state bad-prefix NFAs.
* `taskDrivenTS`, `taskDrivenSymmTS`, `canonicalActs`, `taskDrivenTSOfSafe_path_eq_canonicalActs`:
  concrete task-driven transition system updated by `safeHorizonStates`, full reachability of all
  15 states, and unique path characterization in the reasoning tree.
* `taskDrivenProdNFA`, `taskDrivenFirstProdNFA`, `disjoint_tracesFin_taskDrivenTS_iff`,
  `reachable_taskDrivenFirstProdNFA_accept_iff`, `reachable_taskDrivenProdNFA_accept_iff`,
  `runModelChecker`, `runModelChecker_sound`, `runModelChecker_eq_none_iff_safeHorizonStates`,
  `runModelChecker_reflectXAxis_isSome_iff`: synchronous product reachability reduction, sound and
  complete forward DFS plan synthesis, and reflection-invariance of plan existence.
* `lookaheadRange`, `disturbanceWithinSafeZone`, `longOffset_eq_zero_of_disturbanceWithinSafeZone`,
  `oneStepTSOfSafe`, `runOneStepModelChecker`, `comparison1_threeStep_culDeSac`,
  `comparison2_boxedIn_culDeSac`, `blocked_threeStep_no_plan`: formalizations of the closed-loop
  trigger, one-step vs. multi-step comparisons, and dead-end obstruction characterization.

## Source correspondence

`main.tex`:
* `\label{sect:ltl}`, Equations (1)–(2): `robotInvariant`, `robotSafety`, `robotSolutionProp`,
  `robotInvariantNFA`, `robotFirstViolationNFA`.
* `\label{sect:model}`, `\label{fig:ts}`: `taskDrivenTS`, `taskDrivenTSOfSafe_reachable`,
  `taskDrivenTSOfSafe_path_eq_canonicalActs`, `extractPlan_canonicalActs_horizon`.
* `\label{sect:product}`: `taskDrivenProdNFA`, `taskDrivenFirstProdNFA`,
  `disjoint_tracesFin_taskDrivenTS_iff`, `runModelChecker`, `runModelChecker_sound`,
  `runModelChecker_eq_none_iff_safeHorizonStates`.
* `\label{sect:implementation}`, `\label{fig:comparison2}`: `lookaheadRange`,
  `disturbanceWithinSafeZone`, `longOffset_eq_zero_of_disturbanceWithinSafeZone`,
  `comparison1_threeStep_culDeSac`, `comparison2_boxedIn_culDeSac`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_09780

/-! ## LTL Trajectory Specification and Violation NFAs -/

/-- State invariant formula `φ = ¬ (safe ∧ horizon)`. -/
def robotInvariant : LTL.Formula RobotProp :=
  ((LTL.Formula.atom RobotProp.safe).and (LTL.Formula.atom RobotProp.horizon)).neg

/-- Definitional unfolding of `robotInvariant`. -/
lemma robotInvariant_def :
    robotInvariant =
      ((LTL.Formula.atom RobotProp.safe).and (LTL.Formula.atom RobotProp.horizon)).neg := rfl

/-- Regular safety trajectory specification `□ φ` enforcing avoidance of unsafe horizon states. -/
def robotSafety : LTL.Formula RobotProp := robotInvariant.always

/-- Definitional unfolding of `robotSafety`. -/
lemma robotSafety_def : robotSafety = robotInvariant.always := rfl

/-- Solution-state condition `¬ φ = safe ∧ horizon` marking valid plan endpoints. -/
def robotSolutionProp : LTL.Formula RobotProp :=
  (LTL.Formula.atom RobotProp.safe).and (LTL.Formula.atom RobotProp.horizon)

/-- Definitional unfolding of `robotSolutionProp`. -/
lemma robotSolutionProp_def :
    robotSolutionProp =
      (LTL.Formula.atom RobotProp.safe).and (LTL.Formula.atom RobotProp.horizon) := rfl

/-- `robotInvariant` is a propositional state formula without temporal operators. -/
theorem robotInvariant_isStateFormula : robotInvariant.IsStateFormula := by
  simp [robotInvariant_def]

@[simp, grind =]
theorem satisfiesSet_robotInvariant_iff (u : ℕ → Set RobotProp) :
    LTL.Formula.SatisfiesSet u robotInvariant ↔
      ¬ (RobotProp.safe ∈ u 0 ∧ RobotProp.horizon ∈ u 0) := by
  simp [robotInvariant_def, LTL.Formula.satisfiesSet_def]

@[simp, grind =]
theorem satisfiesSet_robotSolutionProp_iff (u : ℕ → Set RobotProp) :
    LTL.Formula.SatisfiesSet u robotSolutionProp ↔
      RobotProp.safe ∈ u 0 ∧ RobotProp.horizon ∈ u 0 := by
  simp [robotSolutionProp_def, LTL.Formula.satisfiesSet_def]

/-- `robotInvariant` holds on a trace iff `robotSolutionProp` fails on that trace. -/
theorem satisfiesSet_robotInvariant_iff_not_solution (u : ℕ → Set RobotProp) :
    LTL.Formula.SatisfiesSet u robotInvariant ↔
      ¬ LTL.Formula.SatisfiesSet u robotSolutionProp := by
  simp

/-- Infinite-trace satisfaction characterization for `robotSafety = □ ¬ (safe ∧ horizon)`. -/
theorem satisfiesSet_robotSafety_iff (u : ℕ → Set RobotProp) :
    LTL.Formula.SatisfiesSet u robotSafety ↔
      ∀ i : ℕ, ¬ (RobotProp.safe ∈ u i ∧ RobotProp.horizon ∈ u i) := by
  rw [robotSafety_def, robotInvariant_isStateFormula.satisfiesSet_always_iff]
  simp

/-- Two-state sticky NFA recognizing finite traces violating `robotInvariant`. -/
noncomputable def robotInvariantNFA : NFA (Set RobotProp) Bool :=
  NFA.invariantViolation (fun s => LTL.Formula.SatisfiesSet (fun _ => s) robotInvariant)

/-- Definitional unfolding of `robotInvariantNFA`. -/
lemma robotInvariantNFA_def :
    robotInvariantNFA =
      NFA.invariantViolation (fun s => LTL.Formula.SatisfiesSet (fun _ => s) robotInvariant) :=
  rfl

/-- Two-state first-violation NFA terminating upon reaching a state satisfying `safe ∧ horizon`. -/
noncomputable def robotFirstViolationNFA : NFA (Set RobotProp) Bool :=
  NFA.invariantFirstViolation (fun s => LTL.Formula.SatisfiesSet (fun _ => s) robotInvariant)

/-- Definitional unfolding of `robotFirstViolationNFA`. -/
lemma robotFirstViolationNFA_def :
    robotFirstViolationNFA =
      NFA.invariantFirstViolation
        (fun s => LTL.Formula.SatisfiesSet (fun _ => s) robotInvariant) :=
  rfl

/-- `robotInvariantNFA` accepts a finite trace iff some label satisfies `safe ∧ horizon`. -/
@[simp, grind =]
theorem mem_accepts_robotInvariantNFA_iff (w : List (Set RobotProp)) :
    w ∈ robotInvariantNFA.accepts ↔
      ∃ a ∈ w, RobotProp.safe ∈ a ∧ RobotProp.horizon ∈ a := by
  rw [robotInvariantNFA_def, NFA.mem_accepts_invariantViolation_iff]
  simp

/-- `robotFirstViolationNFA` accepts `w` iff `w = xs ++ [a]` reaches `safe ∧ horizon` for the
first time at `a`. -/
theorem mem_accepts_robotFirstViolationNFA_iff (w : List (Set RobotProp)) :
    w ∈ robotFirstViolationNFA.accepts ↔
      ∃ xs : List (Set RobotProp), ∃ a : Set RobotProp,
        w = xs ++ [a] ∧
        (∀ b ∈ xs, ¬ (RobotProp.safe ∈ b ∧ RobotProp.horizon ∈ b)) ∧
        (RobotProp.safe ∈ a ∧ RobotProp.horizon ∈ a) := by
  rw [robotFirstViolationNFA_def, NFA.mem_accepts_invariantFirstViolation_iff]
  simp

/-! ## Task-Driven Transition System, Reachability, and Tree Path Uniqueness -/

/-- Task-driven finite transition system updated by `safeHorizonStates p D O`. -/
noncomputable def taskDrivenTS (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) : LabelledTS (Fin 15) ControlTask RobotProp :=
  taskDrivenTSOfSafe (safeHorizonStates p D O)

/-- Definitional unfolding of `taskDrivenTS`. -/
lemma taskDrivenTS_def (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    taskDrivenTS p D O = taskDrivenTSOfSafe (safeHorizonStates p D O) := rfl

/-- Symmetric turnaround task-driven transition system updated by `safeHorizonStates p D O`. -/
noncomputable def taskDrivenSymmTS (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) : LabelledTS (Fin 15) ControlTask RobotProp :=
  taskDrivenSymmTSOfSafe (safeHorizonStates p D O)

/-- Definitional unfolding of `taskDrivenSymmTS`. -/
lemma taskDrivenSymmTS_def (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    taskDrivenSymmTS p D O = taskDrivenSymmTSOfSafe (safeHorizonStates p D O) := rfl

/-- Canonical action sequence from initial state `s0` to each state `s : Fin 15` in the
task-driven reasoning tree. -/
def canonicalActs (s : Fin 15) : List ControlTask :=
  match s with
  | 0 => []
  | 1 => [.TL]
  | 2 => [.TR]
  | 3 => [.TL, .T0]
  | 4 => [.TR, .T0]
  | 5 => [.TL, .T0, .TR]
  | 6 => [.TR, .T0, .TL]
  | 7 => [.TL, .T0, .TR, .T0]
  | 8 => [.TR, .T0, .TL, .T0]
  | 9 => [.TL, .T0, .TL]
  | 10 => [.TR, .T0, .TR]
  | 11 => [.TL, .T0, .TL, .T0]
  | 12 => [.TR, .T0, .TR, .T0]
  | 13 => [.TL, .TL]
  | 14 => [.TL, .TL, .T0]

/-- Definitional unfolding of `canonicalActs`. -/
lemma canonicalActs_def (s : Fin 15) :
    canonicalActs s = match s with
      | 0 => []
      | 1 => [.TL]
      | 2 => [.TR]
      | 3 => [.TL, .T0]
      | 4 => [.TR, .T0]
      | 5 => [.TL, .T0, .TR]
      | 6 => [.TR, .T0, .TL]
      | 7 => [.TL, .T0, .TR, .T0]
      | 8 => [.TR, .T0, .TL, .T0]
      | 9 => [.TL, .T0, .TL]
      | 10 => [.TR, .T0, .TR]
      | 11 => [.TL, .T0, .TL, .T0]
      | 12 => [.TR, .T0, .TR, .T0]
      | 13 => [.TL, .TL]
      | 14 => [.TL, .TL, .T0] := rfl

/-- Concrete finite path from `0` to `s` along `canonicalActs s` in `taskDrivenTSOfSafe`. -/
def canonicalPath (safeStates : Finset (Fin 15)) (s : Fin 15) :
    (taskDrivenTSOfSafe safeStates).Path 0 s (canonicalActs s) :=
  match s with
  | 0 => .nil 0
  | 1 => .cons (t := 1) ControlTask.TL
      ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide)) (.nil 1)
  | 2 => .cons (t := 2) ControlTask.TR
      ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide)) (.nil 2)
  | 3 => .cons (t := 1) ControlTask.TL ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
      (.cons (t := 3) ControlTask.T0
        ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide)) (.nil 3))
  | 4 => .cons (t := 2) ControlTask.TR ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
      (.cons (t := 4) ControlTask.T0
        ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide)) (.nil 4))
  | 5 => .cons (t := 1) ControlTask.TL ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
      (.cons (t := 3) ControlTask.T0 ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
        (.cons (t := 5) ControlTask.TR
          ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide)) (.nil 5)))
  | 6 => .cons (t := 2) ControlTask.TR ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
      (.cons (t := 4) ControlTask.T0 ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
        (.cons (t := 6) ControlTask.TL
          ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide)) (.nil 6)))
  | 7 => .cons (t := 1) ControlTask.TL ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
      (.cons (t := 3) ControlTask.T0 ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
        (.cons (t := 5) ControlTask.TR ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
          (.cons (t := 7) ControlTask.T0
            ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide)) (.nil 7))))
  | 8 => .cons (t := 2) ControlTask.TR ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
      (.cons (t := 4) ControlTask.T0 ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
        (.cons (t := 6) ControlTask.TL ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
          (.cons (t := 8) ControlTask.T0
            ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide)) (.nil 8))))
  | 9 => .cons (t := 1) ControlTask.TL ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
      (.cons (t := 3) ControlTask.T0 ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
        (.cons (t := 9) ControlTask.TL
          ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide)) (.nil 9)))
  | 10 => .cons (t := 2) ControlTask.TR ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
      (.cons (t := 4) ControlTask.T0 ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
        (.cons (t := 10) ControlTask.TR
          ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide)) (.nil 10)))
  | 11 => .cons (t := 1) ControlTask.TL ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
      (.cons (t := 3) ControlTask.T0 ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
        (.cons (t := 9) ControlTask.TL ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
          (.cons (t := 11) ControlTask.T0
            ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide)) (.nil 11))))
  | 12 => .cons (t := 2) ControlTask.TR ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
      (.cons (t := 4) ControlTask.T0 ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
        (.cons (t := 10) ControlTask.TR ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
          (.cons (t := 12) ControlTask.T0
            ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide)) (.nil 12))))
  | 13 => .cons (t := 1) ControlTask.TL ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
      (.cons (t := 13) ControlTask.TL
        ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide)) (.nil 13))
  | 14 => .cons (t := 1) ControlTask.TL ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
      (.cons (t := 13) ControlTask.TL ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide))
        (.cons (t := 14) ControlTask.T0
          ((mem_taskDrivenTSOfSafe_trans_iff _).mpr (by decide)) (.nil 14)))

private def canonicalStates (s : Fin 15) : List (Fin 15) :=
  match s with
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 2]
  | 3 => [0, 1, 3]
  | 4 => [0, 2, 4]
  | 5 => [0, 1, 3, 5]
  | 6 => [0, 2, 4, 6]
  | 7 => [0, 1, 3, 5, 7]
  | 8 => [0, 2, 4, 6, 8]
  | 9 => [0, 1, 3, 9]
  | 10 => [0, 2, 4, 10]
  | 11 => [0, 1, 3, 9, 11]
  | 12 => [0, 2, 4, 10, 12]
  | 13 => [0, 1, 13]
  | 14 => [0, 1, 13, 14]

private lemma canonicalPath_states (safeStates : Finset (Fin 15)) (s : Fin 15) :
    (canonicalPath safeStates s).states = canonicalStates s := by
  fin_cases s <;> rfl

/-- Every state in `Fin 15` is reachable from `s0` in `taskDrivenTSOfSafe`. -/
theorem taskDrivenTSOfSafe_reachable (safeStates : Finset (Fin 15)) (s : Fin 15) :
    (taskDrivenTSOfSafe safeStates).Reachable s :=
  ⟨0, rfl, canonicalActs s, ⟨canonicalPath safeStates s⟩⟩

/-- Every state in `Fin 15` is reachable from `s0` in `taskDrivenTS p D O`. -/
theorem taskDrivenTS_reachable (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) (s : Fin 15) :
    (taskDrivenTS p D O).Reachable s :=
  taskDrivenTSOfSafe_reachable (safeHorizonStates p D O) s

private lemma canonicalActs_step_eq {u v : Fin 15} {a : ControlTask}
    (h : (a, v) ∈ taskDrivenSucc u) :
    canonicalActs v = canonicalActs u ++ [a] := by
  rw [taskDrivenSucc_def] at h
  fin_cases u <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl

private lemma canonicalActs_path_eq {safeStates : Finset (Fin 15)} {u s : Fin 15}
    {acts : List ControlTask} (p : (taskDrivenTSOfSafe safeStates).Path u s acts) :
    canonicalActs s = canonicalActs u ++ acts := by
  induction p with
  | nil u => simp
  | cons a h p' ih =>
    have hstep := canonicalActs_step_eq ((mem_taskDrivenTSOfSafe_trans_iff safeStates).mp h)
    rw [ih, hstep, List.append_assoc, List.singleton_append]

/-- Tree path uniqueness: every finite path from `0` to `s` in `taskDrivenTSOfSafe` has action
sequence `canonicalActs s`. -/
theorem taskDrivenTSOfSafe_path_eq_canonicalActs {safeStates : Finset (Fin 15)} {s : Fin 15}
    {acts : List ControlTask} (p : (taskDrivenTSOfSafe safeStates).Path 0 s acts) :
    acts = canonicalActs s := by
  simpa [canonicalActs_def] using (canonicalActs_path_eq p).symm

private lemma path_states_eq_of_acts {safeStates : Finset (Fin 15)} :
    ∀ {s t₁ t₂ : Fin 15} {acts : List ControlTask}
      (p₁ : (taskDrivenTSOfSafe safeStates).Path s t₁ acts)
      (p₂ : (taskDrivenTSOfSafe safeStates).Path s t₂ acts),
      p₁.states = p₂.states
  | _, _, _, [], .nil _, .nil _ => rfl
  | s, _, _, _ :: _, .cons _ h₁ p₁', .cons _ h₂ p₂' => by
    have hteq := taskDrivenTSOfSafe_trans_deterministic h₁ h₂
    subst hteq
    simpa using congrArg (s :: ·) (path_states_eq_of_acts p₁' p₂')

private lemma taskDrivenTSOfSafe_path_states_eq {safeStates : Finset (Fin 15)} {t : Fin 15}
    {acts : List ControlTask} (p : (taskDrivenTSOfSafe safeStates).Path 0 t acts) :
    p.states = (canonicalPath safeStates t).states := by
  have hacts := taskDrivenTSOfSafe_path_eq_canonicalActs p
  subst hacts
  exact path_states_eq_of_acts p (canonicalPath safeStates t)

/-- Every path from `0` to a horizon state `s ∈ horizonStates` ends with the transition `T0`,
and its extracted plan has length `1`, `2`, or `3`. -/
theorem extractPlan_canonicalActs_horizon {s : Fin 15} (hs : s ∈ horizonStates) :
    canonicalActs s = extractPlan (canonicalActs s) ++ [.T0] ∧
      (extractPlan (canonicalActs s)).length ∈ ({1, 2, 3} : Finset ℕ) := by
  rw [mem_horizonStates_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Explicit table of extracted control plans for all seven horizon states. -/
theorem extractPlan_horizon_eq (s : Fin 15) :
    (s = 3 → extractPlan (canonicalActs s) = [.TL]) ∧
    (s = 4 → extractPlan (canonicalActs s) = [.TR]) ∧
    (s = 7 → extractPlan (canonicalActs s) = [.TL, .T0, .TR]) ∧
    (s = 8 → extractPlan (canonicalActs s) = [.TR, .T0, .TL]) ∧
    (s = 11 → extractPlan (canonicalActs s) = [.TL, .T0, .TL]) ∧
    (s = 12 → extractPlan (canonicalActs s) = [.TR, .T0, .TR]) ∧
    (s = 14 → extractPlan (canonicalActs s) = [.TL, .TL]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> rfl

/-! ## Product Transition System, Regular Safety Reduction, and Forward DFS -/

/-- Synchronous product transition system `TS ⊗ A_{□ φ}` with the sticky invariant-violation NFA
for `taskDrivenTS p D O`. -/
noncomputable def taskDrivenProdNFA (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    LabelledTS (Fin 15 × Bool) ControlTask Bool :=
  (taskDrivenTS p D O).prodNFA robotInvariantNFA

/-- Definitional unfolding of `taskDrivenProdNFA`. -/
lemma taskDrivenProdNFA_def (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    taskDrivenProdNFA p D O = (taskDrivenTS p D O).prodNFA robotInvariantNFA := rfl

/-- Synchronous product transition system `TS ⊗ A_{□ φ}` with the terminating first-violation
NFA for `taskDrivenTS p D O`. -/
noncomputable def taskDrivenFirstProdNFA (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    LabelledTS (Fin 15 × Bool) ControlTask Bool :=
  (taskDrivenTS p D O).prodNFA robotFirstViolationNFA

/-- Definitional unfolding of `taskDrivenFirstProdNFA`. -/
lemma taskDrivenFirstProdNFA_def (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    taskDrivenFirstProdNFA p D O = (taskDrivenTS p D O).prodNFA robotFirstViolationNFA := rfl

/-- Regular safety reduction for `taskDrivenTSOfSafe`: finite traces are disjoint from
`robotInvariantNFA.accepts` iff `safeStates` is disjoint from `horizonStates`. -/
theorem disjoint_tracesFin_taskDrivenTSOfSafe_iff (safeStates : Finset (Fin 15)) :
    Disjoint (taskDrivenTSOfSafe safeStates).tracesFin robotInvariantNFA.accepts ↔
      Disjoint safeStates horizonStates := by
  rw [robotInvariantNFA_def, LabelledTS.disjoint_tracesFin_invariantViolation_iff_reachable,
    Finset.disjoint_left]
  constructor
  · intro h s hs hhor
    have hsat := h s (taskDrivenTSOfSafe_reachable safeStates s)
    simp only [satisfiesSet_robotInvariant_iff, safe_mem_taskDrivenTSOfSafe_label_iff,
      horizon_mem_taskDrivenTSOfSafe_label_iff, not_and] at hsat
    exact hsat hs hhor
  · intro h s _
    simp only [satisfiesSet_robotInvariant_iff, safe_mem_taskDrivenTSOfSafe_label_iff,
      horizon_mem_taskDrivenTSOfSafe_label_iff, not_and]
    exact @h s

/-- Regular safety reduction for `taskDrivenTS p D O`: `Traces_fin(TS) ∩ L(A_{□ φ}) = ∅` iff
no horizon state is safe (`safeHorizonStates p D O = ∅`). -/
theorem disjoint_tracesFin_taskDrivenTS_iff (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    Disjoint (taskDrivenTS p D O).tracesFin robotInvariantNFA.accepts ↔
      safeHorizonStates p D O = ∅ := by
  rw [taskDrivenTS_def, disjoint_tracesFin_taskDrivenTSOfSafe_iff]
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    exact Finset.disjoint_left.mp h hs (safeHorizonStates_subset_horizon p D O hs)
  · intro h
    rw [h]
    exact Finset.disjoint_empty_left _

/-- Finite traces of `taskDrivenTS p D O` are disjoint from `robotFirstViolationNFA.accepts` iff
`safeHorizonStates p D O = ∅`. -/
theorem disjoint_tracesFin_taskDrivenTS_firstViolation_iff (p : PlannerParams)
    (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    Disjoint (taskDrivenTS p D O).tracesFin robotFirstViolationNFA.accepts ↔
      safeHorizonStates p D O = ∅ := by
  rw [← disjoint_tracesFin_taskDrivenTS_iff p D O,
    Set.disjoint_left (t := (robotFirstViolationNFA.accepts : Set (List (Set RobotProp)))),
    Set.disjoint_left (t := (robotInvariantNFA.accepts : Set (List (Set RobotProp))))]
  have heq := LabelledTS.exists_trace_mem_invariantFirstViolation_iff (taskDrivenTS p D O)
    (fun s => LTL.Formula.SatisfiesSet (fun _ => s) robotInvariant)
  constructor
  · intro h w hw hacc
    rw [robotInvariantNFA_def] at hacc
    obtain ⟨w', hw', hacc'⟩ := heq.mpr ⟨w, hw, hacc⟩
    rw [← robotFirstViolationNFA_def] at hacc'
    exact h hw' hacc'
  · intro h w hw hacc
    rw [robotFirstViolationNFA_def] at hacc
    obtain ⟨w', hw', hacc'⟩ := heq.mp ⟨w, hw, hacc⟩
    rw [← robotInvariantNFA_def] at hacc'
    exact h hw' hacc'

private lemma safeHorizonStates_disjoint_canonicalPath_dropLast
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) {t : Fin 15}
    (ht : t ∈ safeHorizonStates p D O) :
    ∀ u ∈ (canonicalPath (safeHorizonStates p D O) t).states.dropLast,
      ¬ (u ∈ safeHorizonStates p D O ∧ u ∈ horizonStates) := by
  have hsub := safeHorizonStates_subset_horizon p D O ht
  rw [mem_horizonStates_iff] at hsub
  intro u hu ⟨hus, huhor⟩
  rw [canonicalPath_states] at hu
  rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [canonicalStates, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> simp at huhor
  · simp only [canonicalStates, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> simp at huhor
  · simp only [canonicalStates, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hu
    have ho1 : (leftLateralSet p D O).Nonempty :=
      ((mem_safeHorizonStates_iff_seven p D O).mp ht).1
    rcases hu with rfl | rfl | rfl | rfl
    · simp at huhor
    · simp at huhor
    · exact ho1.ne_empty ((mem_safeHorizonStates_iff_three p D O).mp hus)
    · simp at huhor
  · simp only [canonicalStates, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hu
    have ho2 : (rightLateralSet p D O).Nonempty :=
      ((mem_safeHorizonStates_iff_eight p D O).mp ht).2.1
    rcases hu with rfl | rfl | rfl | rfl
    · simp at huhor
    · simp at huhor
    · exact ho2.ne_empty ((mem_safeHorizonStates_iff_four p D O).mp hus)
    · simp at huhor
  · simp only [canonicalStates, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hu
    have ho1 : (leftLateralSet p D O).Nonempty :=
      ((mem_safeHorizonStates_iff_eleven p D O).mp ht).1
    rcases hu with rfl | rfl | rfl | rfl
    · simp at huhor
    · simp at huhor
    · exact ho1.ne_empty ((mem_safeHorizonStates_iff_three p D O).mp hus)
    · simp at huhor
  · simp only [canonicalStates, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hu
    have ho2 : (rightLateralSet p D O).Nonempty :=
      ((mem_safeHorizonStates_iff_twelve p D O).mp ht).2.1
    rcases hu with rfl | rfl | rfl | rfl
    · simp at huhor
    · simp at huhor
    · exact ho2.ne_empty ((mem_safeHorizonStates_iff_four p D O).mp hus)
    · simp at huhor
  · simp only [canonicalStates, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> simp at huhor

/-- Exact accepting-state reachability characterization in `taskDrivenFirstProdNFA`: `(t, true)`
is reachable in the first-violation product iff `t ∈ safeHorizonStates p D O`. -/
theorem reachable_taskDrivenFirstProdNFA_accept_iff (p : PlannerParams)
    (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) (t : Fin 15) :
    (taskDrivenFirstProdNFA p D O).Reachable (t, true) ↔ t ∈ safeHorizonStates p D O := by
  rw [taskDrivenFirstProdNFA_def, LabelledTS.prodNFA_reachable_iff]
  constructor
  · rintro ⟨s₀, _, acts, q, q₀, hq₀, ⟨ap⟩⟩
    have hacc : q.trace ∈ robotFirstViolationNFA.accepts :=
      NFA.accepts_iff_exists_path.mpr ⟨q₀, hq₀, true, rfl, ⟨ap⟩⟩
    obtain ⟨xs, a, heq, _, hsafe, _⟩ := (mem_accepts_robotFirstViolationNFA_iff q.trace).mp hacc
    have ha_eq : a = (taskDrivenTS p D O).label t := by
      have hl := congrArg (fun l : List (Set RobotProp) => l.getLast?) heq
      simpa [List.getLast?_eq_some_getLast q.trace_ne_nil] using hl.symm
    rw [ha_eq, taskDrivenTS_def, safe_mem_taskDrivenTSOfSafe_label_iff] at hsafe
    exact hsafe
  · intro ht
    have hsub := safeHorizonStates_subset_horizon p D O ht
    let q : (taskDrivenTS p D O).Path 0 t (canonicalActs t) :=
      canonicalPath (safeHorizonStates p D O) t
    have htrace_eq : q.trace =
        (q.states.dropLast.map (taskDrivenTS p D O).label) ++ [(taskDrivenTS p D O).label t] := by
      have hst : q.states = q.states.dropLast ++ [t] := by
        simpa [q.getLast_states] using (List.dropLast_append_getLast q.states_ne_nil).symm
      have hmap := congrArg (List.map (taskDrivenTS p D O).label) hst
      rw [q.map_label_states, List.map_append, List.map_singleton] at hmap
      exact hmap
    have hacc : q.trace ∈ robotFirstViolationNFA.accepts := by
      rw [mem_accepts_robotFirstViolationNFA_iff]
      refine ⟨q.states.dropLast.map (taskDrivenTS p D O).label, (taskDrivenTS p D O).label t,
        htrace_eq, ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_map.mp hb with ⟨u, hu, rfl⟩
        simpa [taskDrivenTS_def] using
          safeHorizonStates_disjoint_canonicalPath_dropLast p D O ht u hu
      · simpa [taskDrivenTS_def] using ht
      · simpa [taskDrivenTS_def] using hsub
    obtain ⟨q₀, hq₀, qf, hqf, hap⟩ := NFA.accepts_iff_exists_path.mp hacc
    have hqfeq : qf = true := hqf
    subst hqfeq
    exact ⟨0, rfl, canonicalActs t, q, q₀, hq₀, hap⟩

/-- Every safe horizon state `t ∈ safeHorizonStates p D O` yields a reachable accepting product
state `(t, true)` in `taskDrivenProdNFA p D O`. -/
theorem reachable_taskDrivenProdNFA_accept_of_mem {p : PlannerParams}
    {D : EuclideanSpace ℝ (Fin 2)} {O : Finset (EuclideanSpace ℝ (Fin 2))} {t : Fin 15}
    (ht : t ∈ safeHorizonStates p D O) :
    (taskDrivenProdNFA p D O).Reachable (t, true) := by
  have hf := (reachable_taskDrivenFirstProdNFA_accept_iff p D O t).mpr ht
  rw [taskDrivenFirstProdNFA_def, LabelledTS.prodNFA_reachable_iff] at hf
  rcases hf with ⟨s₀, hs₀, acts, q, q₀, hq₀, ⟨ap⟩⟩
  have hacc : q.trace ∈ robotInvariantNFA.accepts :=
    NFA.accepts_invariantFirstViolation_le _
      (NFA.accepts_iff_exists_path.mpr ⟨q₀, hq₀, true, rfl, ⟨ap⟩⟩)
  obtain ⟨q₀', hq₀', qf, hqf, hap'⟩ := NFA.accepts_iff_exists_path.mp hacc
  have hqfeq : qf = true := hqf
  subst hqfeq
  exact (LabelledTS.prodNFA_reachable_iff (taskDrivenTS p D O) robotInvariantNFA).mpr
    ⟨s₀, hs₀, acts, q, q₀', hq₀', hap'⟩

/-- Accepting-state reachability characterization in the sticky product `taskDrivenProdNFA p D O`:
`(t, true)` is reachable iff some state along the unique path `0 →* t` belongs to
`safeHorizonStates p D O`. -/
theorem reachable_taskDrivenProdNFA_accept_iff (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2))
    (O : Finset (EuclideanSpace ℝ (Fin 2))) (t : Fin 15) :
    (taskDrivenProdNFA p D O).Reachable (t, true) ↔
      ∃ u ∈ (canonicalPath (safeHorizonStates p D O) t).states, u ∈ safeHorizonStates p D O := by
  rw [taskDrivenProdNFA_def, LabelledTS.prodNFA_reachable_iff]
  constructor
  · rintro ⟨s₀, hs₀, acts, q, q₀, hq₀, ⟨ap⟩⟩
    have hacc : q.trace ∈ robotInvariantNFA.accepts :=
      NFA.accepts_iff_exists_path.mpr ⟨q₀, hq₀, true, rfl, ⟨ap⟩⟩
    obtain ⟨a, ha, hsafe, _⟩ := (mem_accepts_robotInvariantNFA_iff q.trace).mp hacc
    rw [← LabelledTS.Path.map_label_states, List.mem_map] at ha
    rcases ha with ⟨u, hu, rfl⟩
    rw [taskDrivenTS_def, safe_mem_taskDrivenTSOfSafe_label_iff] at hsafe
    have hs₀0 : s₀ = 0 := hs₀
    subst hs₀0
    have hst : q.states = (canonicalPath (safeHorizonStates p D O) t).states :=
      taskDrivenTSOfSafe_path_states_eq q
    exact ⟨u, hst ▸ hu, hsafe⟩
  · rintro ⟨u, hu, hus⟩
    let q : (taskDrivenTS p D O).Path 0 t (canonicalActs t) :=
      canonicalPath (safeHorizonStates p D O) t
    have hacc : q.trace ∈ robotInvariantNFA.accepts := by
      rw [mem_accepts_robotInvariantNFA_iff]
      refine ⟨(taskDrivenTS p D O).label u, ?_, ?_, ?_⟩
      · rw [← q.map_label_states]
        exact List.mem_map_of_mem hu
      · simpa [taskDrivenTS_def] using hus
      · simpa [taskDrivenTS_def] using safeHorizonStates_subset_horizon p D O hus
    obtain ⟨q₀, hq₀, qf, hqf, hap⟩ := NFA.accepts_iff_exists_path.mp hacc
    have hqfeq : qf = true := hqf
    subst hqfeq
    exact ⟨0, rfl, canonicalActs t, q, q₀, hq₀, hap⟩

/-- Product invariant-checking equivalence (`TS ⊗ A_{□ φ} ⊨ □ φ` iff `safeHorizonStates = ∅`). -/
theorem forall_reachable_taskDrivenProdNFA_false_iff (p : PlannerParams)
    (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (∀ x : Fin 15 × Bool, (taskDrivenProdNFA p D O).Reachable x → x.2 = false) ↔
      safeHorizonStates p D O = ∅ := by
  rw [← disjoint_tracesFin_taskDrivenTS_iff p D O, taskDrivenProdNFA_def, robotInvariantNFA_def]
  exact (LabelledTS.disjoint_tracesFin_invariantViolation_iff_prodNFA
    (taskDrivenTS p D O)
    (fun s => LTL.Formula.SatisfiesSet (fun _ => s) robotInvariant)).symm

/-- First-violation product invariant-checking equivalence (`∀ x, Reachable x → x.2 = false` iff
`safeHorizonStates = ∅`). -/
theorem forall_reachable_taskDrivenFirstProdNFA_false_iff (p : PlannerParams)
    (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (∀ x : Fin 15 × Bool, (taskDrivenFirstProdNFA p D O).Reachable x → x.2 = false) ↔
      safeHorizonStates p D O = ∅ := by
  rw [← disjoint_tracesFin_taskDrivenTS_firstViolation_iff p D O, taskDrivenFirstProdNFA_def,
    LabelledTS.disjoint_tracesFin_accepts_iff]
  simp [robotFirstViolationNFA_def]

/-- Computable state-invariant Boolean evaluator corresponding to `robotInvariant` for a finite
set `safeStates` of safe states. -/
def invBoolOfSafe (safeStates : Finset (Fin 15)) (s : Fin 15) : Bool :=
  !(decide (s ∈ safeStates) && decide (s ∈ horizonStates))

/-- Definitional unfolding of `invBoolOfSafe`. -/
lemma invBoolOfSafe_def (safeStates : Finset (Fin 15)) (s : Fin 15) :
    invBoolOfSafe safeStates s = !(decide (s ∈ safeStates) && decide (s ∈ horizonStates)) := rfl

private lemma invBoolOfSafe_eq_true_iff (safeStates : Finset (Fin 15)) (s : Fin 15) :
    invBoolOfSafe safeStates s = true ↔
      LTL.Formula.SatisfiesSet (fun _ => (taskDrivenTSOfSafe safeStates).label s)
        robotInvariant := by
  simp [invBoolOfSafe_def]
  tauto

/-- Computable forward depth-first search (f-DFS) model checker on the product transition
system returning `some (t, plan)` when a safe horizon state `t` is reachable along a path whose
extracted control plan is `plan`, and `none` when no solution path exists. -/
def runModelChecker (safeStates : Finset (Fin 15)) : Option (Fin 15 × List ControlTask) :=
  let invBool := invBoolOfSafe safeStates
  match LabelledTS.dfsFindPath
      (LabelledTS.prodInvariantSucc taskDrivenSucc invBool)
      (LabelledTS.prodInvariantInits [0] invBool) Prod.snd with
  | some (_, (t, _), acts) => some (t, extractPlan acts)
  | none => none

/-- Definitional unfolding of `runModelChecker`. -/
lemma runModelChecker_def (safeStates : Finset (Fin 15)) :
    runModelChecker safeStates =
      match LabelledTS.dfsFindPath
          (LabelledTS.prodInvariantSucc taskDrivenSucc (invBoolOfSafe safeStates))
          (LabelledTS.prodInvariantInits [0] (invBoolOfSafe safeStates)) Prod.snd with
      | some (_, (t, _), acts) => some (t, extractPlan acts)
      | none => none := rfl

private lemma taskDrivenSucc_mem_iff_trans (safeStates : Finset (Fin 15))
    (s : Fin 15) (a : ControlTask) (t : Fin 15) :
    (a, t) ∈ taskDrivenSucc s ↔ (s, t) ∈ (taskDrivenTSOfSafe safeStates).trans a := Iff.rfl

private lemma init_mem_singleton_iff (safeStates : Finset (Fin 15)) (s : Fin 15) :
    s ∈ ([0] : List (Fin 15)) ↔ s ∈ (taskDrivenTSOfSafe safeStates).init := by
  simp

private lemma runModelChecker_eq_none_iff_dfsFindPath (safeStates : Finset (Fin 15)) :
    runModelChecker safeStates = none ↔
      LabelledTS.dfsFindPath
          (LabelledTS.prodInvariantSucc taskDrivenSucc (invBoolOfSafe safeStates))
          (LabelledTS.prodInvariantInits [0] (invBoolOfSafe safeStates)) Prod.snd = none := by
  rw [runModelChecker_def]
  cases LabelledTS.dfsFindPath
      (LabelledTS.prodInvariantSucc taskDrivenSucc (invBoolOfSafe safeStates))
      (LabelledTS.prodInvariantInits [0] (invBoolOfSafe safeStates)) Prod.snd <;>
    simp

/-- Soundness and completeness of `runModelChecker` returning `none`: no solution path exists
iff `Traces_fin(TS) ∩ L(A_{□ φ}) = ∅`. -/
theorem runModelChecker_eq_none_iff (safeStates : Finset (Fin 15)) :
    runModelChecker safeStates = none ↔
      Disjoint (taskDrivenTSOfSafe safeStates).tracesFin robotInvariantNFA.accepts := by
  rw [runModelChecker_eq_none_iff_dfsFindPath, robotInvariantNFA_def]
  exact LabelledTS.dfsFindPath_prodInvariant_eq_none_iff (taskDrivenTSOfSafe safeStates)
    taskDrivenSucc (taskDrivenSucc_mem_iff_trans safeStates) [0]
    (init_mem_singleton_iff safeStates)
    (fun s => LTL.Formula.SatisfiesSet (fun _ => s) robotInvariant)
    (invBoolOfSafe safeStates) (invBoolOfSafe_eq_true_iff safeStates)

/-- Exact emptiness equivalence for `runModelChecker` applied to `safeHorizonStates p D O`. -/
theorem runModelChecker_eq_none_iff_safeHorizonStates (p : PlannerParams)
    (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    runModelChecker (safeHorizonStates p D O) = none ↔ safeHorizonStates p D O = ∅ := by
  rw [runModelChecker_eq_none_iff, ← taskDrivenTS_def, disjoint_tracesFin_taskDrivenTS_iff]

/-- Exact plan-existence equivalence for `runModelChecker` applied to `safeHorizonStates`. -/
theorem runModelChecker_isSome_iff_safeHorizonStates (p : PlannerParams)
    (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (runModelChecker (safeHorizonStates p D O)).isSome ↔
      (safeHorizonStates p D O).Nonempty := by
  rw [Option.isSome_iff_ne_none, Finset.nonempty_iff_ne_empty, not_iff_not]
  exact runModelChecker_eq_none_iff_safeHorizonStates p D O

/-- Soundness of `runModelChecker`: whenever `runModelChecker safeStates = some (t, plan)`,
`t ∈ safeStates ∩ horizonStates`, `plan` is a valid 1-, 2-, or 3-step plan extracted from the
unique path `0 →* t`, and the resulting trace is accepted by both `robotFirstViolationNFA` and
`robotInvariantNFA`. -/
theorem runModelChecker_sound {safeStates : Finset (Fin 15)} {t : Fin 15}
    {plan : List ControlTask} (h : runModelChecker safeStates = some (t, plan)) :
    t ∈ safeStates ∧ t ∈ horizonStates ∧
      plan = extractPlan (canonicalActs t) ∧
      plan.length ∈ ({1, 2, 3} : Finset ℕ) ∧
      ∃ q : (taskDrivenTSOfSafe safeStates).Path 0 t (plan ++ [.T0]),
        q.trace ∈ robotFirstViolationNFA.accepts ∧ q.trace ∈ robotInvariantNFA.accepts := by
  rw [runModelChecker_def] at h
  rcases hdfs : LabelledTS.dfsFindPath
      (LabelledTS.prodInvariantSucc taskDrivenSucc (invBoolOfSafe safeStates))
      (LabelledTS.prodInvariantInits [0] (invBoolOfSafe safeStates)) Prod.snd with
    _ | ⟨⟨s₀, b₀⟩, ⟨t', b⟩, acts⟩
  · rw [hdfs] at h; simp at h
  · rw [hdfs] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨hs₀, _, hviol, q, hacc1, hacc2⟩ := LabelledTS.dfsFindPath_prodInvariant_sound
      (taskDrivenTSOfSafe safeStates) taskDrivenSucc
      (fun s a u hmem => (taskDrivenSucc_mem_iff_trans safeStates s a u).mp hmem)
      [0] (fun s hs => (init_mem_singleton_iff safeStates s).mp hs)
      (fun s => LTL.Formula.SatisfiesSet (fun _ => s) robotInvariant)
      (invBoolOfSafe safeStates) (invBoolOfSafe_eq_true_iff safeStates) hdfs
    simp only [satisfiesSet_robotInvariant_iff, safe_mem_taskDrivenTSOfSafe_label_iff,
      horizon_mem_taskDrivenTSOfSafe_label_iff, Classical.not_not] at hviol
    have hs₀0 : s₀ = 0 := hs₀
    subst hs₀0
    have hacts := taskDrivenTSOfSafe_path_eq_canonicalActs q
    subst hacts
    obtain ⟨hcan, hlen⟩ := extractPlan_canonicalActs_horizon hviol.2
    have htr : ∀ {u : Fin 15} {a₁ a₂ : List ControlTask} (he : a₁ = a₂)
        (r : (taskDrivenTSOfSafe safeStates).Path 0 u a₁), (he ▸ r).trace = r.trace := by
      rintro _ _ _ rfl r; rfl
    refine ⟨hviol.1, hviol.2, rfl, hlen, hcan ▸ q, ?_, ?_⟩
    · rw [htr hcan q]; simpa [robotFirstViolationNFA_def] using hacc1
    · rw [htr hcan q]; simpa [robotInvariantNFA_def] using hacc2

/-- Point-cloud reflection across the `x`-axis preserves plan existence in `runModelChecker`. -/
theorem runModelChecker_reflectXAxis_isSome_iff [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) (O : Finset (EuclideanSpace ℝ (Fin 2))) :
    (runModelChecker (safeHorizonStates p D (O.image reflectXAxis))).isSome ↔
      (runModelChecker (safeHorizonStates p D O)).isSome := by
  rw [runModelChecker_isSome_iff_safeHorizonStates, runModelChecker_isSome_iff_safeHorizonStates]
  constructor
  · rintro ⟨s, hs⟩
    have hsub := safeHorizonStates_subset_horizon p D (O.image reflectXAxis) hs
    rw [mem_horizonStates_iff] at hsub
    rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4, (three_mem_safeHorizonStates_reflectXAxis_iff p D O).mp hs⟩
    · exact ⟨3, (four_mem_safeHorizonStates_reflectXAxis_iff p D O).mp hs⟩
    · exact ⟨8, (seven_mem_safeHorizonStates_reflectXAxis_iff p D O).mp hs⟩
    · exact ⟨7, (eight_mem_safeHorizonStates_reflectXAxis_iff p D O).mp hs⟩
    · exact ⟨12, (eleven_mem_safeHorizonStates_reflectXAxis_iff p D O).mp hs⟩
    · exact ⟨11, (twelve_mem_safeHorizonStates_reflectXAxis_iff p D O).mp hs⟩
    · exact ⟨14, (fourteen_mem_safeHorizonStates_reflectXAxis_iff p D O).mp hs⟩
  · rintro ⟨s, hs⟩
    have hsub := safeHorizonStates_subset_horizon p D O hs
    rw [mem_horizonStates_iff] at hsub
    rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4, (four_mem_safeHorizonStates_reflectXAxis_iff p D O).mpr hs⟩
    · exact ⟨3, (three_mem_safeHorizonStates_reflectXAxis_iff p D O).mpr hs⟩
    · exact ⟨8, (eight_mem_safeHorizonStates_reflectXAxis_iff p D O).mpr hs⟩
    · exact ⟨7, (seven_mem_safeHorizonStates_reflectXAxis_iff p D O).mpr hs⟩
    · exact ⟨12, (twelve_mem_safeHorizonStates_reflectXAxis_iff p D O).mpr hs⟩
    · exact ⟨11, (eleven_mem_safeHorizonStates_reflectXAxis_iff p D O).mpr hs⟩
    · exact ⟨14, (fourteen_mem_safeHorizonStates_reflectXAxis_iff p D O).mpr hs⟩

/-! ## Symmetric Turnaround Variant -/

private def taskDrivenTSOfSafe_to_symm_path {safeStates : Finset (Fin 15)} :
    ∀ {s t : Fin 15} {acts : List ControlTask},
      (taskDrivenTSOfSafe safeStates).Path s t acts →
      (taskDrivenSymmTSOfSafe safeStates).Path s t acts
  | _, _, _, .nil u => .nil u
  | u, _, _, .cons a h p' => by
    refine .cons a ?_ (taskDrivenTSOfSafe_to_symm_path p')
    rw [mem_taskDrivenSymmTSOfSafe_trans_iff, taskDrivenSymmSucc_def]
    rw [mem_taskDrivenTSOfSafe_trans_iff] at h
    by_cases hu : u = 2
    · subst hu
      rw [taskDrivenSucc_def] at h
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      decide
    · split
      · contradiction
      · exact h

/-- Disjointness of traces for `taskDrivenSymmTSOfSafe` matches `taskDrivenTSOfSafe`. -/
theorem disjoint_tracesFin_taskDrivenSymmTSOfSafe_iff (safeStates : Finset (Fin 15)) :
    Disjoint (taskDrivenSymmTSOfSafe safeStates).tracesFin robotInvariantNFA.accepts ↔
      Disjoint safeStates horizonStates := by
  rw [robotInvariantNFA_def, LabelledTS.disjoint_tracesFin_invariantViolation_iff_reachable,
    Finset.disjoint_left]
  constructor
  · intro h s hs hhor
    obtain ⟨s₀, hs₀, acts, ⟨q⟩⟩ := taskDrivenTSOfSafe_reachable safeStates s
    have hreach : (taskDrivenSymmTSOfSafe safeStates).Reachable s :=
      ⟨s₀, hs₀, acts, ⟨taskDrivenTSOfSafe_to_symm_path q⟩⟩
    have hsat := h s hreach
    simp only [satisfiesSet_robotInvariant_iff, safe_mem_taskDrivenSymmTSOfSafe_label_iff,
      horizon_mem_taskDrivenSymmTSOfSafe_label_iff, not_and] at hsat
    exact hsat hs hhor
  · intro h s _
    simp only [satisfiesSet_robotInvariant_iff, safe_mem_taskDrivenSymmTSOfSafe_label_iff,
      horizon_mem_taskDrivenSymmTSOfSafe_label_iff, not_and]
    exact @h s

private lemma step_symmTS {safeStates : Finset (Fin 15)} {s t : Fin 15} {a : ControlTask}
    (h : (a, t) ∈ taskDrivenSymmSucc s) :
    (s, t) ∈ (taskDrivenSymmTSOfSafe safeStates).trans a :=
  (mem_taskDrivenSymmTSOfSafe_trans_iff safeStates).mpr h

/-- Both `[.TL, .TL, .T0]` and `[.TR, .TR, .T0]` reach `s14` in `taskDrivenSymmTSOfSafe`. -/
theorem taskDrivenSymmTSOfSafe_turnaround_paths (safeStates : Finset (Fin 15)) :
    Nonempty ((taskDrivenSymmTSOfSafe safeStates).Path 0 14 [.TL, .TL, .T0]) ∧
      Nonempty ((taskDrivenSymmTSOfSafe safeStates).Path 0 14 [.TR, .TR, .T0]) :=
  ⟨⟨.cons (t := 1) ControlTask.TL (step_symmTS (by decide))
      (.cons (t := 13) ControlTask.TL (step_symmTS (by decide))
        (.cons (t := 14) ControlTask.T0 (step_symmTS (by decide)) (.nil 14)))⟩,
   ⟨.cons (t := 2) ControlTask.TR (step_symmTS (by decide))
      (.cons (t := 13) ControlTask.TR (step_symmTS (by decide))
        (.cons (t := 14) ControlTask.T0 (step_symmTS (by decide)) (.nil 14)))⟩⟩

/-! ## Closed-Loop Execution Trigger, One-Step Baseline, and Cul-de-Sac Comparisons -/

/-- Sensing lookahead distance `d = v * tLook` for forward velocity `v` and lookahead time
`tLook`. -/
def lookaheadRange (v tLook : ℝ) : ℝ := v * tLook

/-- Definitional unfolding of `lookaheadRange`. -/
lemma lookaheadRange_def (v tLook : ℝ) : lookaheadRange v tLook = v * tLook := rfl

/-- Execution trigger condition `‖D‖ < dSafe`: plan execution begins once the disturbance enters
the safe rotation threshold around the robot origin. -/
def disturbanceWithinSafeZone (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ‖D‖ < p.dSafe

/-- Definitional unfolding of `disturbanceWithinSafeZone`. -/
lemma disturbanceWithinSafeZone_def (p : PlannerParams) (D : EuclideanSpace ℝ (Fin 2)) :
    disturbanceWithinSafeZone p D = (‖D‖ < p.dSafe) := rfl

/-- Any disturbance inside the safe zone satisfies `D_x ≤ dSafe`, so the longitudinal
forward-simulation offset vanishes (`longOffset p.dSafe D = 0`). -/
theorem longOffset_eq_zero_of_disturbanceWithinSafeZone {p : PlannerParams}
    {D : EuclideanSpace ℝ (Fin 2)} (h : disturbanceWithinSafeZone p D) :
    longOffset p.dSafe D = 0 := by
  have hsq : ‖D‖ ^ 2 = D 0 ^ 2 + D 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hle : D 0 ≤ ‖D‖ := by
    by_contra hlt
    push Not at hlt
    have h1 : ‖D‖ ^ 2 < D 0 ^ 2 := by nlinarith [norm_nonneg D]
    linarith [sq_nonneg (D 1)]
  exact longOffset_eq_zero_of_le (le_trans hle h.le)

/-- One-step reactive successor lists restricted to single turns `⟨TL⟩` (to `s3`) and `⟨TR⟩`
(to `s4`). -/
def oneStepSucc (s : Fin 15) : List (ControlTask × Fin 15) :=
  match s with
  | 0 => [(.TL, 1), (.TR, 2)]
  | 1 => [(.T0, 3)]
  | 2 => [(.T0, 4)]
  | _ => []

/-- Definitional unfolding of `oneStepSucc`. -/
lemma oneStepSucc_def (s : Fin 15) :
    oneStepSucc s = match s with
      | 0 => [(.TL, 1), (.TR, 2)]
      | 1 => [(.T0, 3)]
      | 2 => [(.T0, 4)]
      | _ => [] := rfl

/-- One-step reactive transition system over `Fin 15` restricted to horizon `{3, 4}`. -/
def oneStepTSOfSafe (safeStates : Finset (Fin 15)) :
    LabelledTS (Fin 15) ControlTask RobotProp where
  trans a := {r | (a, r.2) ∈ oneStepSucc r.1}
  init := {0}
  label s := (if s ∈ safeStates then {.safe} else ∅) ∪ (if s ∈ horizonStates then {.horizon} else ∅)

/-- Definitional unfolding of `oneStepTSOfSafe`. -/
lemma oneStepTSOfSafe_def (safeStates : Finset (Fin 15)) :
    oneStepTSOfSafe safeStates =
      { trans := fun a => {r | (a, r.2) ∈ oneStepSucc r.1}
        init := {0}
        label := fun s =>
          (if s ∈ safeStates then {.safe} else ∅) ∪
            (if s ∈ horizonStates then {.horizon} else ∅) } := rfl

@[simp, grind =]
theorem mem_oneStepTSOfSafe_trans_iff (safeStates : Finset (Fin 15))
    {a : ControlTask} {s t : Fin 15} :
    (s, t) ∈ (oneStepTSOfSafe safeStates).trans a ↔ (a, t) ∈ oneStepSucc s := Iff.rfl

@[simp, grind =]
theorem mem_oneStepTSOfSafe_init_iff (safeStates : Finset (Fin 15)) {s : Fin 15} :
    s ∈ (oneStepTSOfSafe safeStates).init ↔ s = 0 := Iff.rfl

@[simp, grind =]
theorem safe_mem_oneStepTSOfSafe_label_iff (safeStates : Finset (Fin 15)) (s : Fin 15) :
    RobotProp.safe ∈ (oneStepTSOfSafe safeStates).label s ↔ s ∈ safeStates := by
  simp [oneStepTSOfSafe_def]

@[simp, grind =]
theorem horizon_mem_oneStepTSOfSafe_label_iff (safeStates : Finset (Fin 15)) (s : Fin 15) :
    RobotProp.horizon ∈ (oneStepTSOfSafe safeStates).label s ↔ s ∈ horizonStates := by
  simp [oneStepTSOfSafe_def]

/-- Computable f-DFS model checker for the one-step baseline planner. -/
def runOneStepModelChecker (safeStates : Finset (Fin 15)) :
    Option (Fin 15 × List ControlTask) :=
  let invBool := invBoolOfSafe safeStates
  match LabelledTS.dfsFindPath
      (LabelledTS.prodInvariantSucc oneStepSucc invBool)
      (LabelledTS.prodInvariantInits [0] invBool) Prod.snd with
  | some (_, (t, _), acts) => some (t, extractPlan acts)
  | none => none

/-- Definitional unfolding of `runOneStepModelChecker`. -/
lemma runOneStepModelChecker_def (safeStates : Finset (Fin 15)) :
    runOneStepModelChecker safeStates =
      match LabelledTS.dfsFindPath
          (LabelledTS.prodInvariantSucc oneStepSucc (invBoolOfSafe safeStates))
          (LabelledTS.prodInvariantInits [0] (invBoolOfSafe safeStates)) Prod.snd with
      | some (_, (t, _), acts) => some (t, extractPlan acts)
      | none => none := rfl

private lemma oneStepSucc_mem_iff_trans (safeStates : Finset (Fin 15))
    (s : Fin 15) (a : ControlTask) (t : Fin 15) :
    (a, t) ∈ oneStepSucc s ↔ (s, t) ∈ (oneStepTSOfSafe safeStates).trans a :=
  (mem_oneStepTSOfSafe_trans_iff safeStates).symm

private lemma oneStep_init_mem_iff (safeStates : Finset (Fin 15)) (s : Fin 15) :
    s ∈ ([0] : List (Fin 15)) ↔ s ∈ (oneStepTSOfSafe safeStates).init := by
  simp [mem_oneStepTSOfSafe_init_iff]

private lemma invBoolOfSafe_oneStep_iff (safeStates : Finset (Fin 15)) (s : Fin 15) :
    invBoolOfSafe safeStates s = true ↔
      LTL.Formula.SatisfiesSet (fun _ => (oneStepTSOfSafe safeStates).label s)
        robotInvariant := by
  simp [invBoolOfSafe_def]
  tauto

private lemma step_oneStepTS {safeStates : Finset (Fin 15)} {s t : Fin 15} {a : ControlTask}
    (h : (a, t) ∈ oneStepSucc s) : (s, t) ∈ (oneStepTSOfSafe safeStates).trans a :=
  (mem_oneStepTSOfSafe_trans_iff safeStates).mpr h

private lemma runOneStepModelChecker_eq_none_iff_dfsFindPath (safeStates : Finset (Fin 15)) :
    runOneStepModelChecker safeStates = none ↔
      LabelledTS.dfsFindPath
          (LabelledTS.prodInvariantSucc oneStepSucc (invBoolOfSafe safeStates))
          (LabelledTS.prodInvariantInits [0] (invBoolOfSafe safeStates)) Prod.snd = none := by
  rw [runOneStepModelChecker_def]
  cases LabelledTS.dfsFindPath
      (LabelledTS.prodInvariantSucc oneStepSucc (invBoolOfSafe safeStates))
      (LabelledTS.prodInvariantInits [0] (invBoolOfSafe safeStates)) Prod.snd <;>
    simp

/-- Exact characterization of when the one-step planner finds no plan: neither `s3` nor `s4`
lies in `safeStates`. -/
theorem runOneStepModelChecker_eq_none_iff (safeStates : Finset (Fin 15)) :
    runOneStepModelChecker safeStates = none ↔
      (3 : Fin 15) ∉ safeStates ∧ (4 : Fin 15) ∉ safeStates := by
  rw [runOneStepModelChecker_eq_none_iff_dfsFindPath,
    LabelledTS.dfsFindPath_prodInvariant_eq_none_iff (oneStepTSOfSafe safeStates)
      oneStepSucc (oneStepSucc_mem_iff_trans safeStates) [0] (oneStep_init_mem_iff safeStates)
      (fun s => LTL.Formula.SatisfiesSet (fun _ => s) robotInvariant)
      (invBoolOfSafe safeStates) (invBoolOfSafe_oneStep_iff safeStates),
    LabelledTS.disjoint_tracesFin_invariantViolation_iff_reachable]
  constructor
  · intro h
    have h3 : (oneStepTSOfSafe safeStates).Reachable 3 :=
      ⟨0, rfl, [.TL, .T0],
        ⟨.cons (t := 1) ControlTask.TL (step_oneStepTS (by decide))
          (.cons (t := 3) ControlTask.T0 (step_oneStepTS (by decide)) (.nil 3))⟩⟩
    have h4 : (oneStepTSOfSafe safeStates).Reachable 4 :=
      ⟨0, rfl, [.TR, .T0],
        ⟨.cons (t := 2) ControlTask.TR (step_oneStepTS (by decide))
          (.cons (t := 4) ControlTask.T0 (step_oneStepTS (by decide)) (.nil 4))⟩⟩
    have h3s := h 3 h3
    have h4s := h 4 h4
    simp only [satisfiesSet_robotInvariant_iff, safe_mem_oneStepTSOfSafe_label_iff,
      horizon_mem_oneStepTSOfSafe_label_iff, not_and] at h3s h4s
    exact ⟨fun hs3 => h3s hs3 (by simp), fun hs4 => h4s hs4 (by simp)⟩
  · intro ⟨hn3, hn4⟩ s ⟨s₀, hs₀, acts, ⟨q⟩⟩
    have hs₀0 : s₀ = 0 := hs₀
    subst hs₀0
    have hs_mem : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by
      cases q with
      | nil _ => exact Or.inl rfl
      | cons a₁ h₁ q₁ =>
        simp only [mem_oneStepTSOfSafe_trans_iff, oneStepSucc_def, List.mem_cons,
          List.not_mem_nil, or_false, Prod.mk.injEq] at h₁
        rcases h₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · cases q₁ with
          | nil _ => exact Or.inr (Or.inl rfl)
          | cons a₂ h₂ q₂ =>
            simp only [mem_oneStepTSOfSafe_trans_iff, oneStepSucc_def, List.mem_singleton,
              Prod.mk.injEq] at h₂
            rcases h₂ with ⟨_, rfl⟩
            cases q₂ with
            | nil _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            | cons a₃ h₃ _ =>
              simp only [mem_oneStepTSOfSafe_trans_iff, oneStepSucc_def, List.not_mem_nil] at h₃
        · cases q₁ with
          | nil _ => exact Or.inr (Or.inr (Or.inl rfl))
          | cons a₂ h₂ q₂ =>
            simp only [mem_oneStepTSOfSafe_trans_iff, oneStepSucc_def, List.mem_singleton,
              Prod.mk.injEq] at h₂
            rcases h₂ with ⟨_, rfl⟩
            cases q₂ with
            | nil _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
            | cons a₃ h₃ _ =>
              simp only [mem_oneStepTSOfSafe_trans_iff, oneStepSucc_def, List.not_mem_nil] at h₃
    simp only [satisfiesSet_robotInvariant_iff, safe_mem_oneStepTSOfSafe_label_iff,
      horizon_mem_oneStepTSOfSafe_label_iff, not_and]
    intro hs hhor
    rcases hs_mem with rfl | rfl | rfl | rfl | rfl
    · simp at hhor
    · simp at hhor
    · simp at hhor
    · exact hn3 hs
    · exact hn4 hs

/-- One-step empty-cloud witness: `runModelChecker` returns `some (3, [.TL])` while `s4` is
also a reachable accepting solution with plan `[.TR]`. -/
theorem oneStep_empty_cloud_plans :
    let O : Finset (EuclideanSpace ℝ (Fin 2)) := ∅
    runModelChecker (safeHorizonStates PlannerParams.defaultCulDeSac !₂[0.5, 0] O) =
        some (3, [.TL]) ∧
      extractPlan (canonicalActs 4) = [.TR] ∧
      (taskDrivenFirstProdNFA PlannerParams.defaultCulDeSac !₂[0.5, 0] O).Reachable (4, true) ∧
      (taskDrivenProdNFA PlannerParams.defaultCulDeSac !₂[0.5, 0] O).Reachable (4, true) := by
  intro O
  rw [safeHorizonStates_empty_cloud]
  refine ⟨by decide, rfl, ?_, ?_⟩
  · rw [reachable_taskDrivenFirstProdNFA_accept_iff, safeHorizonStates_empty_cloud]; simp
  · exact reachable_taskDrivenProdNFA_accept_of_mem
      (by rw [safeHorizonStates_empty_cloud]; simp)

/-- Asymmetric one-step witness: `o₁ = ∅, o₂ ≠ ∅` gives `some (3, [.TL])`, while `o₁ ≠ ∅, o₂ = ∅`
gives `some (4, [.TR])`. -/
theorem oneStep_asymmetric_plans :
    runModelChecker (safeHorizonStates PlannerParams.defaultCulDeSac !₂[0.5, 0]
        {!₂[0.5, -0.4]}) = some (3, [.TL]) ∧
      runModelChecker (safeHorizonStates PlannerParams.defaultCulDeSac !₂[0.5, 0]
        {!₂[0.5, 0.4]}) = some (4, [.TR]) := by
  rw [safeHorizonStates_left_empty_witness, safeHorizonStates_right_empty_witness]
  exact ⟨by decide, by decide⟩

/-- Three-step cul-de-sac comparison witness: `safeHorizonStates = {8, 12}`, the multi-step
model checker succeeds while the one-step baseline returns `none`, and both `(8, [.TR, .T0, .TL])`
and `(12, [.TR, .T0, .TR])` are valid reachable product solutions. -/
theorem comparison1_threeStep_culDeSac [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    let p := PlannerParams.defaultCulDeSac
    let D : EuclideanSpace ℝ (Fin 2) := !₂[0.5, 0]
    let O : Finset (EuclideanSpace ℝ (Fin 2)) :=
      {!₂[0.25, 0.7], !₂[0.25, -0.7], !₂[0.65, 0.45], !₂[-0.15, 0.45]}
    safeHorizonStates p D O = {8, 12} ∧
      (runModelChecker (safeHorizonStates p D O)).isSome = true ∧
      runOneStepModelChecker (safeHorizonStates p D O) = none ∧
      (taskDrivenFirstProdNFA p D O).Reachable (8, true) ∧
      (taskDrivenProdNFA p D O).Reachable (8, true) ∧
      extractPlan (canonicalActs 8) = [.TR, .T0, .TL] ∧
      (taskDrivenFirstProdNFA p D O).Reachable (12, true) ∧
      (taskDrivenProdNFA p D O).Reachable (12, true) ∧
      extractPlan (canonicalActs 12) = [.TR, .T0, .TR] := by
  intro p D O
  have hw := safeHorizonStates_threeStep_witness
  change safeHorizonStates p D O = {8, 12} at hw
  have h8 : (8 : Fin 15) ∈ safeHorizonStates p D O := by rw [hw]; simp
  have h12 : (12 : Fin 15) ∈ safeHorizonStates p D O := by rw [hw]; simp
  refine ⟨hw, ?_, ?_, ?_, reachable_taskDrivenProdNFA_accept_of_mem h8, rfl, ?_,
    reachable_taskDrivenProdNFA_accept_of_mem h12, rfl⟩
  · rw [hw]; decide
  · rw [hw, runOneStepModelChecker_eq_none_iff]; decide
  · exact (reachable_taskDrivenFirstProdNFA_accept_iff p D O 8).mpr h8
  · exact (reachable_taskDrivenFirstProdNFA_accept_iff p D O 12).mpr h12

/-- Boxed-in two-step turnaround comparison witness: `safeHorizonStates = {14}`, `runModelChecker`
deterministically produces the unique two-step turnaround plan `(14, [.TL, .TL])`, every product
solution path reaches `(14, true)` with extracted plan `[.TL, .TL]`, and the one-step baseline
finds no plan. -/
theorem comparison2_boxedIn_culDeSac [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    let p := PlannerParams.defaultCulDeSac
    let D : EuclideanSpace ℝ (Fin 2) := !₂[0.5, 0]
    let O : Finset (EuclideanSpace ℝ (Fin 2)) := {!₂[0.5, 0.4], !₂[0.5, -0.4]}
    safeHorizonStates p D O = {14} ∧
      runModelChecker (safeHorizonStates p D O) = some (14, [.TL, .TL]) ∧
      runOneStepModelChecker (safeHorizonStates p D O) = none ∧
      (∀ t : Fin 15, (taskDrivenFirstProdNFA p D O).Reachable (t, true) → t = 14) ∧
      (∀ t : Fin 15, (taskDrivenProdNFA p D O).Reachable (t, true) → t = 14) ∧
      (∀ acts : List ControlTask,
        Nonempty ((taskDrivenTS p D O).Path 0 14 acts) → extractPlan acts = [.TL, .TL]) := by
  intro p D O
  have hw := safeHorizonStates_boxedIn_witness
  change safeHorizonStates p D O = {14} at hw
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw]; decide
  · rw [hw, runOneStepModelChecker_eq_none_iff]; decide
  · intro t ht
    rw [reachable_taskDrivenFirstProdNFA_accept_iff, hw, Finset.mem_singleton] at ht
    exact ht
  · intro t ht
    rw [reachable_taskDrivenProdNFA_accept_iff] at ht
    rcases ht with ⟨u, hu, hus⟩
    rw [hw, Finset.mem_singleton] at hus
    subst hus
    rw [canonicalPath_states] at hu
    have h14 : ∀ t' : Fin 15, (14 : Fin 15) ∈ canonicalStates t' → t' = 14 := by decide
    exact h14 t hu
  · intro acts ⟨q⟩
    rw [taskDrivenTS_def] at q
    rw [taskDrivenTSOfSafe_path_eq_canonicalActs q]
    rfl

/-- Blocked three-step corridor witness: when `o₃, o₄, o₅, o₆` are all nonempty despite lateral
clearance `> dMin`, no safe horizon state remains, `runModelChecker = none`, and every finite trace
of `taskDrivenTS` satisfies the safety property `□ ¬ (safe ∧ horizon)`. -/
theorem blocked_threeStep_no_plan [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    let p := PlannerParams.defaultCulDeSac
    let D : EuclideanSpace ℝ (Fin 2) := !₂[0.5, 0]
    let O : Finset (EuclideanSpace ℝ (Fin 2)) :=
      {!₂[0.25, 0.7], !₂[0.25, -0.7], !₂[0.65, 0.45], !₂[-0.15, 0.45],
        !₂[0.65, -0.45], !₂[-0.15, -0.45]}
    safeHorizonStates p D O = ∅ ∧
      runModelChecker (safeHorizonStates p D O) = none ∧
      Disjoint (taskDrivenTS p D O).tracesFin robotInvariantNFA.accepts := by
  intro p D O
  have hw := safeHorizonStates_blocked_threeStep_empty_witness
  change safeHorizonStates p D O = ∅ at hw
  refine ⟨hw, ?_, ?_⟩
  · rw [runModelChecker_eq_none_iff_safeHorizonStates, hw]
  · rw [disjoint_tracesFin_taskDrivenTS_iff, hw]

end Papers.arxiv_2311_09780
