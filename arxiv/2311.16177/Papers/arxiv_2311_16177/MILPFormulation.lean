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
public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2311_16177.EventModeling

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mixed-Integer Linear Programming Formulation for CECSP

Formalization of Section 5 of Roel Brouwer, Marjan van den Akker, and Han
Hoogeveen, *A hybrid local search algorithm for the Continuous Energy-Constrained Scheduling
Problem* (arXiv:2311.16177).

## Main declarations

* `Papers.arxiv_2311_16177.MILPAssignment`: event-time, interval-energy, precedence, and
  immediate-successor decision variables `(t, p, a, b)` on `Fin (2 * n)`.
* `Papers.arxiv_2311_16177.CECSPInstance.milpObjective`: MILP objective
  `\sum_j (w_j t_{2j+1} + B_j)`.
* `Papers.arxiv_2311_16177.CECSPInstance.RespectsDurationBounds`,
  `Papers.arxiv_2311_16177.CECSPInstance.respectsDurationBounds_iff_div`: product-form valid
  inequalities for job durations avoiding zero-denominator division degeneracies, and exact
  equivalence with literal division inequalities when `0 < P_j^-, P_j^+`.
* `Papers.arxiv_2311_16177.CECSPInstance.IsLiteralMILPFeasible`: literal Equations `(2)`–`(16)`
  as printed in Section 5 of the paper.
* `Papers.arxiv_2311_16177.CECSPInstance.IsMILPFeasible`,
  `Papers.arxiv_2311_16177.CECSPInstance.IsMILPOptimal`,
  `Papers.arxiv_2311_16177.CECSPInstance.bigMBound`: repaired MILP formulation incorporating
  reflexive diagonal `a_{i,i} = 1`, explicit completion-interval zeroing `p_{j, 2j+1} = 0`,
  explicit start-before-completion constraints `a_{2j, 2j+1} = 1`, and tournament transitivity.
* `Papers.arxiv_2311_16177.not_literalMILP_of_aDiagZero_singleJob`,
  `Papers.arxiv_2311_16177.exists_literalMILP_aDiagOne_infeasible_CECSP`,
  `Papers.arxiv_2311_16177.exists_literalMILP_aDiagOne_compZero_infeasible_CECSP`: verified
  counterexamples on well-formed CECSP instances isolating both the diagonal `a_{i,i}` /
  `p_{j, 2j+1} = 0` interaction and the missing tournament transitivity constraint.
* `Papers.arxiv_2311_16177.CECSPInstance.IsMILPFeasible.eventOrder`,
  `Papers.arxiv_2311_16177.CECSPInstance.IsMILPFeasible.isFeasibleSchedule`,
  `Papers.arxiv_2311_16177.CECSPInstance.IsFeasibleSchedule.exists_isMILPFeasible`,
  `Papers.arxiv_2311_16177.CECSPInstance.exists_isMILPFeasible_iff_exists_isFeasibleSchedule`,
  `Papers.arxiv_2311_16177.CECSPInstance.exists_isMILPOptimal_iff_exists_isOptimalSchedule`: exact
  feasibility and optimality equivalence between the repaired MILP and CECSP schedules.
* `Papers.arxiv_2311_16177.exampleInstance`, `Papers.arxiv_2311_16177.exampleOrder`,
  `Papers.arxiv_2311_16177.exampleSchedule`,
  `Papers.arxiv_2311_16177.exampleSchedule_objective`,
  `Papers.arxiv_2311_16177.exampleSchedule_isOptimal`,
  `Papers.arxiv_2311_16177.exists_exampleInstance_milpOptimal`: three-job benchmark instance,
  verified globally optimal schedule (`163 / 6`), and optimal MILP solution.

## Source correspondence

* `\label{tab:example-instance}`, `\label{fig:example-instance}` (Section 1 / Section 3, lines
  125–146, 172): `exampleInstance`, `exampleSchedule`, `exampleSchedule_objective`,
  `exampleSchedule_isOptimal`, `exists_exampleInstance_milpOptimal`.
* `\label{sec:milp}` (Section 5, lines 223–334): `MILPAssignment`, `milpObjective`,
  `IsLiteralMILPFeasible` and `IsMILPFeasible`
  (`\label{eq:lp-totalwork-mip}` through `\label{eq:lp-valid-lower-limit-mip}`).

## Formalization Notes

* Under strict precedence `a_{i,i} = 0`, the constraint `p_{j,i} ≤ a_{2j-1, i} M` at `i = 2j-1`
  forces `p_{j, 2j-1} = 0`, making every single-job positive-work instance infeasible
  (`not_literalMILP_of_aDiagZero_singleJob`). Under reflexive precedence `a_{i,i} = 1`, omitting
  the prose condition `p_{j, 2j} = 0` allows post-completion work in `p_{j, 2j}` on an infeasible
  single-job instance (`exists_literalMILP_aDiagOne_infeasible_CECSP`).
* Even with `a_{i,i} = 1`, `p_{j, 2j} = 0`, and `a_{2j-1, 2j} = 1` added, Equations `(2)`–`(16)`
  do not enforce transitivity of the binary tournament `a`, allowing out-degree ties among
  completion events that let `b` skip a job's starting interval and drop its C5 lower bound on
  an infeasible 4-job instance for every `M ≥ 80`
  (`exists_literalMILP_aDiagOne_compZero_infeasible_CECSP`). `IsMILPFeasible` adds tournament
  transitivity and proves exact soundness and completeness.
-/

@[expose] public section

namespace Papers.arxiv_2311_16177

open MeasureTheory Optimization

/-! ### MILP decision variables, objective, and feasibility predicates -/

/-- Decision-variable vector `(t, p, a, b)` for the event-based MILP formulation of an `n`-job
CECSP instance. -/
@[ext]
structure MILPAssignment (n : ℕ) where
  /-- Event times `t_i` for all `2n` start and completion events. -/
  t : Fin (2 * n) → ℝ
  /-- Resource energy `p_{j, i}` consumed by job `j` during the interval initiated by event `i`. -/
  p : Fin n → Fin (2 * n) → ℝ
  /-- Binary pairwise ordering indicators `a_{i, i'}` (with `a_{i, i} = 1` in the repaired MILP). -/
  a : Fin (2 * n) → Fin (2 * n) → ℝ
  /-- Binary immediate-successor indicators `b_{i, i'}`. -/
  b : Fin (2 * n) → Fin (2 * n) → ℝ

namespace CECSPInstance

section MILPDefs

variable {n : ℕ} (inst : CECSPInstance n)

/-- MILP objective `\sum_j (w_j t_{2j+1} + B_j)` on an assignment `vars`. -/
def milpObjective (vars : MILPAssignment n) : ℝ :=
  inst.eventObj vars.t
lemma milpObjective_def (vars : MILPAssignment n) :
    inst.milpObjective vars = ∑ j : Fin n, (inst.w j * vars.t (compEvent j) + inst.B j) := by
  simp [milpObjective, eventObj_def]
@[simp]
lemma milpObjective_eq_eventObj (vars : MILPAssignment n) :
    inst.milpObjective vars = inst.eventObj vars.t := rfl
/-- Valid job-duration bounds in cleared product form `P_j^- (t_{2j+1} - t_{2j}) ≤ E_j` and
`E_j ≤ P_j^+ (t_{2j+1} - t_{2j})`, safe even when `P_j^- = 0`. -/
def RespectsDurationBounds (vars : MILPAssignment n) : Prop :=
  ∀ j : Fin n,
    inst.pMin j * (vars.t (compEvent j) - vars.t (startEvent j)) ≤ inst.E j ∧
      inst.E j ≤ inst.pMax j * (vars.t (compEvent j) - vars.t (startEvent j))
lemma respectsDurationBounds_def (vars : MILPAssignment n) :
    inst.RespectsDurationBounds vars = (∀ j : Fin n,
      inst.pMin j * (vars.t (compEvent j) - vars.t (startEvent j)) ≤ inst.E j ∧
        inst.E j ≤ inst.pMax j * (vars.t (compEvent j) - vars.t (startEvent j))) := rfl
@[simp, grind =]
lemma respectsDurationBounds_iff (vars : MILPAssignment n) :
    inst.RespectsDurationBounds vars ↔ (∀ j : Fin n,
      inst.pMin j * (vars.t (compEvent j) - vars.t (startEvent j)) ≤ inst.E j ∧
        inst.E j ≤ inst.pMax j * (vars.t (compEvent j) - vars.t (startEvent j))) := Iff.rfl

/-- Equivalence between `RespectsDurationBounds` and literal division inequalities when all
active rate bounds are strictly positive. -/
theorem respectsDurationBounds_iff_div (vars : MILPAssignment n)
    (hpMin : ∀ j, 0 < inst.pMin j) (hpMax : ∀ j, 0 < inst.pMax j) :
    inst.RespectsDurationBounds vars ↔
      ∀ j : Fin n,
        vars.t (compEvent j) - vars.t (startEvent j) ≤ inst.E j / inst.pMin j ∧
          inst.E j / inst.pMax j ≤ vars.t (compEvent j) - vars.t (startEvent j) := by
  refine forall_congr' fun j ↦ and_congr ?_ ?_
  · rw [le_div_iff₀ (hpMin j), mul_comm]
  · rw [div_le_iff₀ (hpMax j), mul_comm]

/-- Literal MILP constraints matching the published equations of Section 5 directly. -/
def IsLiteralMILPFeasible (M : ℝ) (vars : MILPAssignment n) : Prop :=
  (∀ i, 0 ≤ vars.t i) ∧ (∀ j i, 0 ≤ vars.p j i) ∧
  (∀ i i', IsBinary (vars.a i i')) ∧ (∀ i i', IsBinary (vars.b i i')) ∧
  (∀ j, (∑ i : Fin (2 * n), vars.p j i) = inst.E j) ∧ (∀ j, inst.r j ≤ vars.t (startEvent j)) ∧
  (∀ j, vars.t (compEvent j) ≤ inst.d j) ∧ (∀ j i, vars.p j i ≤ vars.a i (compEvent j) * M) ∧
  (∀ j i, vars.p j i ≤ vars.a (startEvent j) i * M) ∧
  (∀ j i i', i ≠ i' → vars.p j i ≤ inst.pMax j * (vars.t i' - vars.t i) + M * vars.a i' i) ∧
  (∀ j i i', i ≠ i' → inst.pMin j * (vars.t i' - vars.t i) -
    (1 - vars.b i i' + vars.a i' (startEvent j) + vars.a (compEvent j) i) * M ≤ vars.p j i) ∧
  (∀ i i', i ≠ i' → (∑ j : Fin n, vars.p j i) ≤
    inst.P * (vars.t i' - vars.t i) + M * vars.a i' i) ∧
  (∀ i i', i ≠ i' → vars.t i ≤ vars.t i' + M * vars.a i' i) ∧
  (∀ i i', i < i' → vars.a i i' + vars.a i' i = 1) ∧
  (∀ i i', i ≠ i' → (∑ i'', vars.a i i'') - (∑ i'', vars.a i' i'') ≤ 1 + (1 - vars.b i i') * M) ∧
  (∀ i i', i ≠ i' → 1 - (1 - vars.b i i') * M ≤ (∑ i'', vars.a i i'') - (∑ i'', vars.a i' i'')) ∧
  (∑ i, ∑ i' ∈ Finset.univ.filter (· ≠ i), vars.b i i') = ((2 * n - 1 : ℕ) : ℝ) ∧
  (∀ j : Fin n, vars.t (compEvent j) - vars.t (startEvent j) ≤ inst.E j / inst.pMin j ∧
    inst.E j / inst.pMax j ≤ vars.t (compEvent j) - vars.t (startEvent j))

lemma isLiteralMILPFeasible_def (M : ℝ) (vars : MILPAssignment n) :
    inst.IsLiteralMILPFeasible M vars = ((∀ i, 0 ≤ vars.t i) ∧ (∀ j i, 0 ≤ vars.p j i) ∧
      (∀ i i', IsBinary (vars.a i i')) ∧ (∀ i i', IsBinary (vars.b i i')) ∧
      (∀ j, (∑ i : Fin (2 * n), vars.p j i) = inst.E j) ∧ (∀ j, inst.r j ≤ vars.t (startEvent j)) ∧
      (∀ j, vars.t (compEvent j) ≤ inst.d j) ∧ (∀ j i, vars.p j i ≤ vars.a i (compEvent j) * M) ∧
      (∀ j i, vars.p j i ≤ vars.a (startEvent j) i * M) ∧ (∀ j i i', i ≠ i' →
        vars.p j i ≤ inst.pMax j * (vars.t i' - vars.t i) + M * vars.a i' i) ∧
      (∀ j i i', i ≠ i' → inst.pMin j * (vars.t i' - vars.t i) -
        (1 - vars.b i i' + vars.a i' (startEvent j) + vars.a (compEvent j) i) * M ≤ vars.p j i) ∧
      (∀ i i', i ≠ i' → (∑ j : Fin n, vars.p j i) ≤
        inst.P * (vars.t i' - vars.t i) + M * vars.a i' i) ∧
      (∀ i i', i ≠ i' → vars.t i ≤ vars.t i' + M * vars.a i' i) ∧
      (∀ i i', i < i' → vars.a i i' + vars.a i' i = 1) ∧ (∀ i i', i ≠ i' →
        (∑ i'', vars.a i i'') - (∑ i'', vars.a i' i'') ≤ 1 + (1 - vars.b i i') * M) ∧
      (∀ i i', i ≠ i' →
        1 - (1 - vars.b i i') * M ≤ (∑ i'', vars.a i i'') - (∑ i'', vars.a i' i'')) ∧
      (∑ i, ∑ i' ∈ Finset.univ.filter (· ≠ i), vars.b i i') = ((2 * n - 1 : ℕ) : ℝ) ∧
      (∀ j : Fin n, vars.t (compEvent j) - vars.t (startEvent j) ≤ inst.E j / inst.pMin j ∧
        inst.E j / inst.pMax j ≤ vars.t (compEvent j) - vars.t (startEvent j))) := rfl

/-- Repaired exact MILP feasibility predicate: enforces reflexive diagonal `a_{i,i} = 1`, explicit
completion-interval zeroing `p_{j, 2j+1} = 0`, explicit start-before-completion ordering
`a_{2j, 2j+1} = 1`, tournament transitivity `a_{i₁,i₂} + a_{i₂,i₃} ≤ 1 + a_{i₁,i₃}`, and
product-form duration bounds `RespectsDurationBounds`. -/
def IsMILPFeasible (M : ℝ) (vars : MILPAssignment n) : Prop :=
  (∀ i, 0 ≤ vars.t i) ∧ (∀ j i, 0 ≤ vars.p j i) ∧
  (∀ i i', IsBinary (vars.a i i')) ∧ (∀ i i', IsBinary (vars.b i i')) ∧
  (∀ j, vars.p j (compEvent j) = 0) ∧ (∀ i, vars.a i i = 1) ∧
  (∀ j, (∑ i : Fin (2 * n), vars.p j i) = inst.E j) ∧ (∀ j, inst.r j ≤ vars.t (startEvent j)) ∧
  (∀ j, vars.t (compEvent j) ≤ inst.d j) ∧ (∀ j i, vars.p j i ≤ vars.a i (compEvent j) * M) ∧
  (∀ j i, vars.p j i ≤ vars.a (startEvent j) i * M) ∧
  (∀ j i i', i ≠ i' → vars.p j i ≤ inst.pMax j * (vars.t i' - vars.t i) + M * vars.a i' i) ∧
  (∀ j i i', i ≠ i' → inst.pMin j * (vars.t i' - vars.t i) -
    (1 - vars.b i i' + vars.a i' (startEvent j) + vars.a (compEvent j) i) * M ≤ vars.p j i) ∧
  (∀ i i', i ≠ i' → (∑ j : Fin n, vars.p j i) ≤
    inst.P * (vars.t i' - vars.t i) + M * vars.a i' i) ∧
  (∀ i i', i ≠ i' → vars.t i ≤ vars.t i' + M * vars.a i' i) ∧
  (∀ i i', i < i' → vars.a i i' + vars.a i' i = 1) ∧
  (∀ j, vars.a (startEvent j) (compEvent j) = 1) ∧
  (∀ i₁ i₂ i₃, vars.a i₁ i₂ + vars.a i₂ i₃ ≤ 1 + vars.a i₁ i₃) ∧
  (∀ i i', i ≠ i' → (∑ i'', vars.a i i'') - (∑ i'', vars.a i' i'') ≤ 1 + (1 - vars.b i i') * M) ∧
  (∀ i i', i ≠ i' → 1 - (1 - vars.b i i') * M ≤ (∑ i'', vars.a i i'') - (∑ i'', vars.a i' i'')) ∧
  (∑ i, ∑ i' ∈ Finset.univ.filter (· ≠ i), vars.b i i') = ((2 * n - 1 : ℕ) : ℝ) ∧
  inst.RespectsDurationBounds vars

lemma isMILPFeasible_def (M : ℝ) (vars : MILPAssignment n) :
    inst.IsMILPFeasible M vars = ((∀ i, 0 ≤ vars.t i) ∧ (∀ j i, 0 ≤ vars.p j i) ∧
      (∀ i i', IsBinary (vars.a i i')) ∧ (∀ i i', IsBinary (vars.b i i')) ∧
      (∀ j, vars.p j (compEvent j) = 0) ∧ (∀ i, vars.a i i = 1) ∧
      (∀ j, (∑ i : Fin (2 * n), vars.p j i) = inst.E j) ∧ (∀ j, inst.r j ≤ vars.t (startEvent j)) ∧
      (∀ j, vars.t (compEvent j) ≤ inst.d j) ∧ (∀ j i, vars.p j i ≤ vars.a i (compEvent j) * M) ∧
      (∀ j i, vars.p j i ≤ vars.a (startEvent j) i * M) ∧ (∀ j i i', i ≠ i' →
        vars.p j i ≤ inst.pMax j * (vars.t i' - vars.t i) + M * vars.a i' i) ∧
      (∀ j i i', i ≠ i' → inst.pMin j * (vars.t i' - vars.t i) -
        (1 - vars.b i i' + vars.a i' (startEvent j) + vars.a (compEvent j) i) * M ≤ vars.p j i) ∧
      (∀ i i', i ≠ i' → (∑ j : Fin n, vars.p j i) ≤
        inst.P * (vars.t i' - vars.t i) + M * vars.a i' i) ∧
      (∀ i i', i ≠ i' → vars.t i ≤ vars.t i' + M * vars.a i' i) ∧
      (∀ i i', i < i' → vars.a i i' + vars.a i' i = 1) ∧
      (∀ j, vars.a (startEvent j) (compEvent j) = 1) ∧
      (∀ i₁ i₂ i₃, vars.a i₁ i₂ + vars.a i₂ i₃ ≤ 1 + vars.a i₁ i₃) ∧ (∀ i i', i ≠ i' →
        (∑ i'', vars.a i i'') - (∑ i'', vars.a i' i'') ≤ 1 + (1 - vars.b i i') * M) ∧
      (∀ i i', i ≠ i' →
        1 - (1 - vars.b i i') * M ≤ (∑ i'', vars.a i i'') - (∑ i'', vars.a i' i'')) ∧
      (∑ i, ∑ i' ∈ Finset.univ.filter (· ≠ i), vars.b i i') = ((2 * n - 1 : ℕ) : ℝ) ∧
      inst.RespectsDurationBounds vars) := rfl

@[grind =]
lemma isMILPFeasible_iff (M : ℝ) (vars : MILPAssignment n) :
    inst.IsMILPFeasible M vars ↔ (∀ i, 0 ≤ vars.t i) ∧ (∀ j i, 0 ≤ vars.p j i) ∧
      (∀ i i', IsBinary (vars.a i i')) ∧ (∀ i i', IsBinary (vars.b i i')) ∧
      (∀ j, vars.p j (compEvent j) = 0) ∧ (∀ i, vars.a i i = 1) ∧
      (∀ j, (∑ i : Fin (2 * n), vars.p j i) = inst.E j) ∧ (∀ j, inst.r j ≤ vars.t (startEvent j)) ∧
      (∀ j, vars.t (compEvent j) ≤ inst.d j) ∧ (∀ j i, vars.p j i ≤ vars.a i (compEvent j) * M) ∧
      (∀ j i, vars.p j i ≤ vars.a (startEvent j) i * M) ∧ (∀ j i i', i ≠ i' →
        vars.p j i ≤ inst.pMax j * (vars.t i' - vars.t i) + M * vars.a i' i) ∧
      (∀ j i i', i ≠ i' → inst.pMin j * (vars.t i' - vars.t i) -
        (1 - vars.b i i' + vars.a i' (startEvent j) + vars.a (compEvent j) i) * M ≤ vars.p j i) ∧
      (∀ i i', i ≠ i' → (∑ j : Fin n, vars.p j i) ≤
        inst.P * (vars.t i' - vars.t i) + M * vars.a i' i) ∧
      (∀ i i', i ≠ i' → vars.t i ≤ vars.t i' + M * vars.a i' i) ∧
      (∀ i i', i < i' → vars.a i i' + vars.a i' i = 1) ∧
      (∀ j, vars.a (startEvent j) (compEvent j) = 1) ∧
      (∀ i₁ i₂ i₃, vars.a i₁ i₂ + vars.a i₂ i₃ ≤ 1 + vars.a i₁ i₃) ∧ (∀ i i', i ≠ i' →
        (∑ i'', vars.a i i'') - (∑ i'', vars.a i' i'') ≤ 1 + (1 - vars.b i i') * M) ∧
      (∀ i i', i ≠ i' →
        1 - (1 - vars.b i i') * M ≤ (∑ i'', vars.a i i'') - (∑ i'', vars.a i' i'')) ∧
      (∑ i, ∑ i' ∈ Finset.univ.filter (· ≠ i), vars.b i i') = ((2 * n - 1 : ℕ) : ℝ) ∧
      inst.RespectsDurationBounds vars := Iff.rfl

/-- Optimality of an assignment `vars` for the repaired MILP formulation with constant `M`. -/
def IsMILPOptimal (M : ℝ) (vars : MILPAssignment n) : Prop :=
  inst.IsMILPFeasible M vars ∧
    ∀ vars', inst.IsMILPFeasible M vars' → inst.milpObjective vars ≤ inst.milpObjective vars'

lemma isMILPOptimal_def (M : ℝ) (vars : MILPAssignment n) :
    inst.IsMILPOptimal M vars = (inst.IsMILPFeasible M vars ∧
      ∀ vars', inst.IsMILPFeasible M vars' → inst.milpObjective vars ≤ inst.milpObjective vars') :=
  rfl

@[simp, grind =]
lemma isMILPOptimal_iff (M : ℝ) (vars : MILPAssignment n) :
    inst.IsMILPOptimal M vars ↔ (inst.IsMILPFeasible M vars ∧
      ∀ vars', inst.IsMILPFeasible M vars' → inst.milpObjective vars ≤ inst.milpObjective vars') :=
  Iff.rfl

/-- Explicit threshold sufficient for all Big-$M$ MILP constraints on any well-formed CECSP
instance with nonnegative release times. -/
def bigMBound : ℝ := (2 * n + 1 : ℝ) + (∑ j : Fin n, inst.E j) +
  (1 + inst.P + ∑ j : Fin n, inst.pMax j) * (∑ j : Fin n, max (inst.d j) 0)

lemma bigMBound_def :
    inst.bigMBound = (2 * n + 1 : ℝ) + (∑ j : Fin n, inst.E j) +
      (1 + inst.P + ∑ j : Fin n, inst.pMax j) * (∑ j : Fin n, max (inst.d j) 0) := rfl

end MILPDefs

/-! ### Projection lemmas for `IsMILPFeasible` -/

section MILPProjections

variable {n : ℕ} {inst : CECSPInstance n} {M : ℝ} {vars : MILPAssignment n}

theorem IsMILPFeasible.t_nonneg (h : inst.IsMILPFeasible M vars) (i : Fin (2 * n)) : 0 ≤ vars.t i :=
  h.1 i
theorem IsMILPFeasible.p_nonneg (h : inst.IsMILPFeasible M vars) (j : Fin n) (i : Fin (2 * n)) :
    0 ≤ vars.p j i := h.2.1 j i
theorem IsMILPFeasible.a_binary (h : inst.IsMILPFeasible M vars) (i i' : Fin (2 * n)) :
    IsBinary (vars.a i i') := h.2.2.1 i i'
theorem IsMILPFeasible.b_binary (h : inst.IsMILPFeasible M vars) (i i' : Fin (2 * n)) :
    IsBinary (vars.b i i') := h.2.2.2.1 i i'
theorem IsMILPFeasible.p_compEvent (h : inst.IsMILPFeasible M vars) (j : Fin n) :
    vars.p j (compEvent j) = 0 := h.2.2.2.2.1 j
theorem IsMILPFeasible.a_diag (h : inst.IsMILPFeasible M vars) (i : Fin (2 * n)) : vars.a i i = 1 :=
  h.2.2.2.2.2.1 i
theorem IsMILPFeasible.totalWork (h : inst.IsMILPFeasible M vars) (j : Fin n) :
    (∑ i : Fin (2 * n), vars.p j i) = inst.E j := h.2.2.2.2.2.2.1 j
theorem IsMILPFeasible.release_le (h : inst.IsMILPFeasible M vars) (j : Fin n) :
    inst.r j ≤ vars.t (startEvent j) := h.2.2.2.2.2.2.2.1 j
theorem IsMILPFeasible.comp_le (h : inst.IsMILPFeasible M vars) (j : Fin n) :
    vars.t (compEvent j) ≤ inst.d j := h.2.2.2.2.2.2.2.2.1 j
theorem IsMILPFeasible.p_le_a_comp (h : inst.IsMILPFeasible M vars) (j : Fin n)
    (i : Fin (2 * n)) : vars.p j i ≤ vars.a i (compEvent j) * M := h.2.2.2.2.2.2.2.2.2.1 j i
theorem IsMILPFeasible.p_le_a_start (h : inst.IsMILPFeasible M vars) (j : Fin n)
    (i : Fin (2 * n)) : vars.p j i ≤ vars.a (startEvent j) i * M := h.2.2.2.2.2.2.2.2.2.2.1 j i
theorem IsMILPFeasible.p_le_pMax (h : inst.IsMILPFeasible M vars) (j : Fin n)
    {i i' : Fin (2 * n)} (hne : i ≠ i') :
    vars.p j i ≤ inst.pMax j * (vars.t i' - vars.t i) + M * vars.a i' i :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 j i i' hne
theorem IsMILPFeasible.pMin_le_p (h : inst.IsMILPFeasible M vars) (j : Fin n)
    {i i' : Fin (2 * n)} (hne : i ≠ i') :
    inst.pMin j * (vars.t i' - vars.t i) -
      (1 - vars.b i i' + vars.a i' (startEvent j) + vars.a (compEvent j) i) * M ≤ vars.p j i :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1 j i i' hne
theorem IsMILPFeasible.cap_le (h : inst.IsMILPFeasible M vars) {i i' : Fin (2 * n)} (hne : i ≠ i') :
    (∑ j : Fin n, vars.p j i) ≤ inst.P * (vars.t i' - vars.t i) + M * vars.a i' i :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i i' hne
theorem IsMILPFeasible.order_t (h : inst.IsMILPFeasible M vars) {i i' : Fin (2 * n)}
    (hne : i ≠ i') : vars.t i ≤ vars.t i' + M * vars.a i' i :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i i' hne
theorem IsMILPFeasible.a_add_symm (h : inst.IsMILPFeasible M vars) {i i' : Fin (2 * n)}
    (hlt : i < i') : vars.a i i' + vars.a i' i = 1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i i' hlt
theorem IsMILPFeasible.a_add_symm_ne (h : inst.IsMILPFeasible M vars) {i i' : Fin (2 * n)}
    (hne : i ≠ i') : vars.a i i' + vars.a i' i = 1 :=
  (lt_or_gt_of_ne hne).elim h.a_add_symm fun hlt ↦ by rw [add_comm]; exact h.a_add_symm hlt
theorem IsMILPFeasible.a_start_comp (h : inst.IsMILPFeasible M vars) (j : Fin n) :
    vars.a (startEvent j) (compEvent j) = 1 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j
theorem IsMILPFeasible.a_trans (h : inst.IsMILPFeasible M vars) (i₁ i₂ i₃ : Fin (2 * n)) :
    vars.a i₁ i₂ + vars.a i₂ i₃ ≤ 1 + vars.a i₁ i₃ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i₁ i₂ i₃
theorem IsMILPFeasible.succ_upper (h : inst.IsMILPFeasible M vars) {i i' : Fin (2 * n)}
    (hne : i ≠ i') : (∑ i'' : Fin (2 * n), vars.a i i'') -
      (∑ i'' : Fin (2 * n), vars.a i' i'') ≤ 1 + (1 - vars.b i i') * M :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i i' hne
theorem IsMILPFeasible.succ_lower (h : inst.IsMILPFeasible M vars) {i i' : Fin (2 * n)}
    (hne : i ≠ i') : 1 - (1 - vars.b i i') * M ≤
      (∑ i'' : Fin (2 * n), vars.a i i'') - (∑ i'' : Fin (2 * n), vars.a i' i'') :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i i' hne
theorem IsMILPFeasible.sum_b_eq (h : inst.IsMILPFeasible M vars) :
    (∑ i : Fin (2 * n), ∑ i' ∈ Finset.univ.filter (· ≠ i), vars.b i i') =
      ((2 * n - 1 : ℕ) : ℝ) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem IsMILPFeasible.durationBounds (h : inst.IsMILPFeasible M vars) :
    inst.RespectsDurationBounds vars := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Every `IsMILPFeasible` assignment satisfies `IsLiteralMILPFeasible` whenever all rate bounds
`P_j^-` and `P_j^+` are strictly positive. -/
theorem IsMILPFeasible.to_isLiteralMILPFeasible (h : inst.IsMILPFeasible M vars)
    (hpMin : ∀ j, 0 < inst.pMin j) (hpMax : ∀ j, 0 < inst.pMax j) :
    inst.IsLiteralMILPFeasible M vars :=
  ⟨h.t_nonneg, h.p_nonneg, h.a_binary, h.b_binary, h.totalWork, h.release_le, h.comp_le,
    h.p_le_a_comp, h.p_le_a_start, fun j _ _ hne ↦ h.p_le_pMax j hne,
    fun j _ _ hne ↦ h.pMin_le_p j hne, fun _ _ hne ↦ h.cap_le hne, fun _ _ hne ↦ h.order_t hne,
    fun _ _ hlt ↦ h.a_add_symm hlt, fun _ _ hne ↦ h.succ_upper hne,
    fun _ _ hne ↦ h.succ_lower hne, h.sum_b_eq,
    (inst.respectsDurationBounds_iff_div vars hpMin hpMax).mp h.durationBounds⟩

end MILPProjections

end CECSPInstance

/-! ### Counterexamples for Section 5 literal MILP discrepancies -/

section MILPErrata

private lemma isFeasibleSchedule_constIndicator {n : ℕ} (inst : CECSPInstance n)
    (S C c : Fin n → ℝ) (hSC : ∀ j, S j ≤ C j) (hr : ∀ j, inst.r j ≤ S j)
    (hd : ∀ j, C j ≤ inst.d j) (hE : ∀ j, c j * (C j - S j) = inst.E j)
    (hbounds : ∀ j, inst.pMin j ≤ c j ∧ c j ≤ inst.pMax j)
    (hcap : ∀ t : ℝ, (∑ j : Fin n, if S j ≤ t ∧ t < C j then c j else 0) ≤ inst.P) :
    inst.IsFeasibleSchedule
      { S := S, C := C, p := fun j ↦ Set.indicator (Set.Ico (S j) (C j)) (fun _ ↦ c j) } := by
  refine ⟨fun j ↦ (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
      measurableSet_Ico, hSC, fun j ↦ ?_, hr, hd, fun j t ht ↦ ?_, fun j t ht ↦ ?_, fun t ↦ ?_⟩
  · rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico_of_le (hSC j), mul_comm, hE j]
  · dsimp only; refine Set.indicator_of_notMem (by
      simp only [Set.mem_Ico, not_and, not_lt]
      exact fun hS ↦ ht.elim (fun hlt ↦ absurd hlt (not_lt.mpr hS)) id) _
  · dsimp only at ht ⊢; rw [Set.indicator_of_mem ht]; exact hbounds j
  · refine (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)).trans (hcap t)
    simp [Set.indicator_apply, Set.mem_Ico]

private lemma not_exists_isFeasibleSchedule_of_window_cap {n : ℕ} (inst : CECSPInstance n)
    {a b : ℝ} (hab : a ≤ b) (hw : ∀ j : Fin n, a ≤ inst.r j ∧ inst.d j ≤ b)
    (hcap : inst.P * (b - a) < ∑ j : Fin n, inst.E j) :
    ¬ ∃ sched : CECSPSchedule n, inst.IsFeasibleSchedule sched := by
  rintro ⟨sched, hfeas⟩; have hsum := hfeas.sum_integral_Ico_le hab
  have hint : ∀ j : Fin n, ∫ t in Set.Ico a b, sched.p j t = inst.E j := fun j ↦ by
    have hind : (Set.Ico a b).indicator (sched.p j) = sched.p j := by
      ext t; rw [Set.indicator_apply]; split_ifs with ht
      · rfl
      · refine (hfeas.inactive_zero ?_).symm; by_contra hnot
        exact ht ⟨(hw j).1.trans ((hfeas.release_le_start j).trans (not_lt.mp fun h ↦
          hnot (Or.inl h))), lt_of_lt_of_le (not_le.mp fun h ↦ hnot (Or.inr h))
          ((hfeas.comp_le_deadline j).trans (hw j).2)⟩
    rw [← integral_indicator measurableSet_Ico, hind, hfeas.totalEnergy]
  simp_rw [hint] at hsum; linarith

/-- **Erratum 2a (strict diagonal)**: under `a_{i,i} = 0`, the constraint `p_{j,i} ≤ a_{2j-1, i} M`
at `i = 2j - 1` and `p_{j,i} ≤ a_{i, 2j} M` at `i = 2j` force `p_{0,0} = p_{0,1} = 0`, making
every positive-work single-job instance literally MILP-infeasible. -/
theorem not_literalMILP_of_aDiagZero_singleJob (inst : CECSPInstance 1) (hE : 0 < inst.E 0)
    (M : ℝ) (vars : MILPAssignment 1) (hdiag : ∀ i : Fin 2, vars.a i i = 0) :
    ¬ inst.IsLiteralMILPFeasible M vars := by
  intro hlit; rcases hlit with ⟨_, hp0, _, _, htot, _, _, hcomp, hstart, _⟩
  have hp00 : vars.p 0 0 = 0 := le_antisymm (by
    simpa [show startEvent (0 : Fin 1) = 0 from Fin.ext (by simp), hdiag 0] using hstart 0 0)
    (hp0 0 0)
  have hp01 : vars.p 0 1 = 0 := le_antisymm (by
    simpa [show compEvent (0 : Fin 1) = 1 from Fin.ext (by simp), hdiag 1] using hcomp 0 1)
    (hp0 0 1)
  have hsum := htot 0; rw [Fin.sum_univ_two, hp00, hp01] at hsum; linarith

/-- Concrete well-formed, CECSP-feasible 1-job instance that is literally MILP-infeasible for
every diagonal-zero assignment `a_{i,i} = 0`. -/
theorem exists_feasible_singleJob_not_literalMILP_of_aDiagZero :
    ∃ inst : CECSPInstance 1,
      inst.IsWellFormed ∧ (∃ sched : CECSPSchedule 1, inst.IsFeasibleSchedule sched) ∧
      ∀ (M : ℝ) (vars : MILPAssignment 1),
        (∀ i : Fin 2, vars.a i i = 0) → ¬ inst.IsLiteralMILPFeasible M vars := by
  let inst : CECSPInstance 1 :=
    { P := 2, E := ![1], r := ![0], d := ![1], pMin := ![1], pMax := ![2], w := ![1], B := ![0] }
  exact ⟨inst, ⟨by norm_num [inst], fun _ ↦ by norm_num [inst], fun _ ↦ by norm_num [inst],
      fun _ ↦ by norm_num [inst]⟩,
    ⟨_, isFeasibleSchedule_constIndicator inst ![0] ![1] ![1] (fun _ ↦ by norm_num)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num [inst]) (fun _ ↦ by norm_num [inst])
      (fun t ↦ by rw [Fin.sum_univ_one]; split_ifs <;> norm_num [inst])⟩,
    fun M vars hdiag ↦
      not_literalMILP_of_aDiagZero_singleJob inst (by norm_num [inst]) M vars hdiag⟩

/-- **Erratum 2a (reflexive diagonal without `p_{j, 2j} = 0`)**: there exists a well-formed,
strictly positive 1-job instance that has no feasible CECSP schedule (`E_0 = 1 > P (d_0 - r_0)`),
yet admits a solution to the literal MILP with `a_{i,i} = 1` and `a_{2j-1, 2j} = 1` for every
`M ≥ 2`. -/
theorem exists_literalMILP_aDiagOne_infeasible_CECSP :
    ∃ inst : CECSPInstance 1, inst.IsWellFormed ∧ 0 < inst.P ∧
      0 < inst.E 0 ∧ 0 ≤ inst.r 0 ∧ inst.r 0 < inst.d 0 ∧ 0 < inst.pMin 0 ∧
      (¬ ∃ sched : CECSPSchedule 1, inst.IsFeasibleSchedule sched) ∧
      ∀ M : ℝ, 2 ≤ M → ∃ vars : MILPAssignment 1,
        (∀ i, vars.a i i = 1) ∧ vars.a (startEvent 0) (compEvent 0) = 1 ∧
        inst.IsLiteralMILPFeasible M vars := by
  let inst : CECSPInstance 1 :=
    { P := 1 / 2, E := ![1], r := ![0], d := ![1],
      pMin := ![1 / 2], pMax := ![1], w := ![1], B := ![0] }
  have hs0 : startEvent (0 : Fin 1) = 0 := Fin.ext (by simp)
  have hc0 : compEvent (0 : Fin 1) = 1 := Fin.ext (by simp)
  refine ⟨inst, ⟨by norm_num [inst], fun _ ↦ by norm_num [inst], fun _ ↦ by norm_num [inst],
      fun _ ↦ by norm_num [inst]⟩, by norm_num [inst], by norm_num [inst], by norm_num [inst],
    by norm_num [inst], by norm_num [inst], not_exists_isFeasibleSchedule_of_window_cap inst
      zero_le_one (fun _ ↦ by norm_num [inst]) (by norm_num [inst]), fun M hM ↦ ?_⟩
  let vars : MILPAssignment 1 :=
    { t := ![0, 1], p := fun _ _ ↦ 1 / 2, a := ![![1, 1], ![0, 1]], b := ![![0, 1], ![0, 0]] }
  refine ⟨vars, fun i ↦ by fin_cases i <;> rfl, by rw [hs0, hc0]; rfl,
    fun i ↦ by fin_cases i <;> norm_num [vars], fun _ _ ↦ by norm_num [vars],
    fun i i' ↦ by fin_cases i <;> fin_cases i' <;> simp [vars, isBinary_iff],
    fun i i' ↦ by fin_cases i <;> fin_cases i' <;> simp [vars, isBinary_iff],
    fun _ ↦ by simp [vars, inst], fun j ↦ by fin_cases j; simp [vars, inst, hs0],
    fun j ↦ by fin_cases j; simp [vars, inst, hc0],
    fun j i ↦ by fin_cases j; fin_cases i <;> simp [vars, hc0] <;> linarith,
    fun j i ↦ by fin_cases j; fin_cases i <;> simp [vars, hs0] <;> linarith,
    fun j i i' hne ↦ by fin_cases j; fin_cases i <;> fin_cases i' <;>
      (first | exact absurd rfl hne | (dsimp [vars, inst]; norm_num; first | done | linarith)),
    fun j i i' hne ↦ by
      fin_cases j; fin_cases i <;> fin_cases i' <;> (first | exact absurd rfl hne |
        (dsimp [vars, inst]; rw [hs0, hc0]; norm_num; first | done | linarith)),
    fun i i' hne ↦ by fin_cases i <;> fin_cases i' <;>
      (first | exact absurd rfl hne | (dsimp [vars, inst]; norm_num; first | done | linarith)),
    fun i i' hne ↦ by fin_cases i <;> fin_cases i' <;>
      (first | exact absurd rfl hne | (dsimp [vars]; norm_num; first | done | linarith)),
    fun i i' hlt ↦ by fin_cases i <;> fin_cases i' <;>
      first | exact absurd hlt (by decide) | norm_num [vars],
    fun i i' hne ↦ by fin_cases i <;> fin_cases i' <;> (first | exact absurd rfl hne |
      (dsimp [vars]; rw [Fin.sum_univ_two]; norm_num; first | done | linarith)),
    fun i i' hne ↦ by fin_cases i <;> fin_cases i' <;> (first | exact absurd rfl hne |
      (dsimp [vars]; rw [Fin.sum_univ_two]; norm_num; first | done | linarith)),
    by have hf0 : Finset.univ.filter (· ≠ (0 : Fin 2)) = {1} := by decide
       have hf1 : Finset.univ.filter (· ≠ (1 : Fin 2)) = {0} := by decide
       rw [Fin.sum_univ_two, hf0, hf1]; norm_num [vars],
    fun j ↦ by fin_cases j; simp [vars, inst, hs0, hc0]⟩

section Erratum2bWitness

private def erratum2bInst : CECSPInstance 4 :=
  { P := 40, E := ![25, 10, 10, 10], r := ![0, 1, 1, 1], d := ![2, 2, 2, 2],
    pMin := ![12, 10, 10, 10], pMax := ![20, 10, 10, 10], w := ![1, 1, 1, 1], B := ![0, 0, 0, 0] }

private def erratum2bABool (i i' : Fin 8) : Bool :=
  if i = i' then true
  else if i.val % 2 = 0 ∧ i'.val % 2 = 0 then decide (i.val < i'.val)
  else if i.val % 2 = 0 ∧ i'.val % 2 = 1 then true
  else if i.val % 2 = 1 ∧ i'.val % 2 = 0 then false
  else decide ((i.val, i'.val) ∈ ([(3, 1), (1, 5), (1, 7), (3, 7), (5, 3), (7, 5)] :
    List (ℕ × ℕ)))

private def erratum2bBBool (i i' : Fin 8) : Bool :=
  decide ((i.val, i'.val) ∈ ([(0, 2), (2, 4), (4, 6), (1, 5), (1, 7), (3, 5), (3, 7)] :
    List (ℕ × ℕ)))

private def erratum2bTNat : Fin 8 → ℕ := ![0, 2, 1, 2, 1, 2, 1, 2]
private def erratum2bScoreNat : Fin 8 → ℕ := ![8, 3, 7, 3, 6, 2, 5, 2]

private def erratum2bVars : MILPAssignment 4 where
  t i := (erratum2bTNat i : ℝ)
  p j i := if i = 6 then (if j = 0 then 5 else 10) else if j = 0 ∧ i = 0 then 20 else 0
  a i i' := if erratum2bABool i i' then 1 else 0
  b i i' := if erratum2bBBool i i' then 1 else 0

private lemma erratum2b_startEvent (j : Fin 4) :
    startEvent j = (![0, 2, 4, 6] : Fin 4 → Fin 8) j := by fin_cases j <;> rfl
private lemma erratum2b_compEvent (j : Fin 4) :
    compEvent j = (![1, 3, 5, 7] : Fin 4 → Fin 8) j := by fin_cases j <;> rfl

private lemma erratum2b_score_eq (i : Fin 8) :
    (∑ i'' : Fin 8, erratum2bVars.a i i'') = (erratum2bScoreNat i : ℝ) := by
  rw [show (∑ i'' : Fin 8, erratum2bVars.a i i'') = ∑ i'' : Fin 8,
    if erratum2bABool i i'' = true then (1 : ℝ) else 0 from Finset.sum_congr rfl
      fun i'' _ ↦ by cases h : erratum2bABool i i'' <;> simp [erratum2bVars, h],
    Finset.sum_boole]
  exact_mod_cast (by revert i; decide :
    (Finset.univ.filter fun i'' : Fin 8 ↦ erratum2bABool i i'' = true).card = erratum2bScoreNat i)

private lemma erratum2b_t_bounds (i : Fin 8) : 0 ≤ erratum2bVars.t i ∧ erratum2bVars.t i ≤ 2 :=
  ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ((by revert i; decide : erratum2bTNat i ≤ 2))⟩

private lemma erratum2b_p_bounds (j : Fin 4) (i : Fin 8) :
    0 ≤ erratum2bVars.p j i ∧ erratum2bVars.p j i ≤ 20 := by
  dsimp [erratum2bVars]; split_ifs <;> norm_num

private lemma erratum2b_infeasible :
    ¬ ∃ sched : CECSPSchedule 4, erratum2bInst.IsFeasibleSchedule sched := by
  rintro ⟨sched, hfeas⟩
  have hS0 := hfeas.release_le_start 0; have hC0 := hfeas.comp_le_deadline 0
  have hbd0 := (hfeas.duration_bounds 0).2; norm_num [erratum2bInst] at hS0 hC0 hbd0
  have hp0 : 12 ≤ sched.p 0 1 := by
    simpa [erratum2bInst] using
      (hfeas.active_bounds (j := 0) (t := 1) ⟨by linarith, by linarith⟩).1
  have hp_tail : ∀ j : Fin 4, j ≠ 0 → 10 ≤ sched.p j 1 := fun j hj ↦ by
    have hpar : erratum2bInst.r j = 1 ∧ erratum2bInst.d j = 2 ∧ erratum2bInst.E j = 10 ∧
        erratum2bInst.pMin j = 10 ∧ erratum2bInst.pMax j = 10 := by
      fin_cases j <;> simp_all [erratum2bInst]
    have := hpar.1 ▸ hfeas.release_le_start j; have := hpar.2.1 ▸ hfeas.comp_le_deadline j
    have hd := (hfeas.duration_bounds j).2; rw [hpar.2.2.1, hpar.2.2.2.2] at hd
    exact hpar.2.2.2.1 ▸ (hfeas.active_bounds (j := j) (t := 1) ⟨by linarith, by linarith⟩).1
  have hcap := hfeas.capacity 1; rw [Fin.sum_univ_four] at hcap; norm_num [erratum2bInst] at hcap
  linarith [hp0, hp_tail 1 (by decide), hp_tail 2 (by decide), hp_tail 3 (by decide)]

private lemma erratum2b_order_t {i i' : Fin 8} (hne : i ≠ i')
    (ha0 : erratum2bVars.a i' i = 0) : erratum2bVars.t i ≤ erratum2bVars.t i' := by
  have hb : erratum2bABool i' i = false := by
    dsimp [erratum2bVars] at ha0; split_ifs at ha0 with h <;> simp_all
  exact Nat.cast_le.mpr ((by decide : ∀ a b : Fin 8, a ≠ b → erratum2bABool b a = false →
    erratum2bTNat a ≤ erratum2bTNat b) i i' hne hb)

private lemma erratum2b_p_le_a_comp {M : ℝ} (hM : 80 ≤ M) (j : Fin 4) (i : Fin 8) :
    erratum2bVars.p j i ≤ erratum2bVars.a i (compEvent j) * M := by
  by_cases hi : i = 0 ∨ i = 6
  · have ha_true : ∀ k : Fin 4, erratum2bABool 0 (compEvent k) = true ∧
        erratum2bABool 6 (compEvent k) = true := by decide
    have ha1 : erratum2bVars.a i (compEvent j) = 1 := by
      rcases hi with rfl | rfl <;> simp [erratum2bVars, (ha_true j).1, (ha_true j).2]
    rw [ha1, one_mul]; exact (erratum2b_p_bounds j i).2.trans (by linarith)
  · rcases not_or.mp hi with ⟨h0, h6⟩
    rw [show erratum2bVars.p j i = 0 by simp [erratum2bVars, h0, h6]]
    exact mul_nonneg (isBinary_ite _).nonneg (by linarith)

private lemma erratum2b_p_le_a_start {M : ℝ} (hM : 80 ≤ M) (j : Fin 4) (i : Fin 8) :
    erratum2bVars.p j i ≤ erratum2bVars.a (startEvent j) i * M := by
  by_cases hact : (j = 0 ∧ i = 0) ∨ i = 6
  · have ha_true : erratum2bABool (startEvent (0 : Fin 4)) 0 = true ∧
        ∀ k : Fin 4, erratum2bABool (startEvent k) 6 = true := by decide
    have ha1 : erratum2bVars.a (startEvent j) i = 1 := by
      rcases hact with ⟨rfl, rfl⟩ | rfl
      · simp [erratum2bVars, ha_true.1]
      · simp [erratum2bVars, ha_true.2 j]
    rw [ha1, one_mul]; exact (erratum2b_p_bounds j i).2.trans (by linarith)
  · rcases not_or.mp hact with ⟨h00, h6⟩
    rw [show erratum2bVars.p j i = 0 by simp [erratum2bVars, h00, h6]]
    exact mul_nonneg (isBinary_ite _).nonneg (by linarith)

private lemma erratum2b_t_ge_two_of_a_six {i' : Fin 8} (ha : erratum2bVars.a i' 6 = 0) :
    (2 : ℝ) ≤ (erratum2bTNat i' : ℝ) := by
  have hb0 : erratum2bABool i' 6 = false := by
    dsimp [erratum2bVars] at ha; split_ifs at ha with h <;> simp_all
  exact_mod_cast (by decide : ∀ a : Fin 8, erratum2bABool a 6 = false → 2 ≤ erratum2bTNat a) i' hb0

private lemma erratum2b_bigM_bound {M val C : ℝ} {i i' : Fin 8} (hM : 80 ≤ M) (hne : i ≠ i')
    (hC0 : 0 ≤ C) (hv_ti : val + C * erratum2bVars.t i ≤ 80)
    (hv_le : (i = 0 ∨ i = 6) → val ≤ C) (hv_zero : i ≠ 0 → i ≠ 6 → val = 0) :
    val ≤ C * (erratum2bVars.t i' - erratum2bVars.t i) + M * erratum2bVars.a i' i := by
  have := erratum2b_t_bounds i; have hti' := erratum2b_t_bounds i'
  rcases isBinary_ite (erratum2bABool i' i = true) with ha0 | ha1
  · change erratum2bVars.a i' i = 0 at ha0; rw [ha0, mul_zero, add_zero]
    have htle := erratum2b_order_t hne ha0
    by_cases hi0 : i = 0
    · subst hi0
      have hi'1 : (1 : ℝ) ≤ (erratum2bTNat i' : ℝ) := by
        exact_mod_cast (by decide : ∀ a : Fin 8, 0 ≠ a → 1 ≤ erratum2bTNat a) i' hne
      have h1 : 1 ≤ erratum2bVars.t i' - erratum2bVars.t 0 := by
        dsimp [erratum2bVars]; rw [show erratum2bTNat 0 = 0 from rfl]
        simp only [Nat.cast_zero, sub_zero]; exact hi'1
      exact (hv_le (Or.inl rfl)).trans (by nlinarith)
    · by_cases hi6 : i = 6
      · subst hi6; have := erratum2b_t_ge_two_of_a_six ha0
        have h1 : 1 ≤ erratum2bVars.t i' - erratum2bVars.t 6 := by
          dsimp [erratum2bVars]; rw [show erratum2bTNat 6 = 1 from rfl]; simp; linarith
        exact (hv_le (Or.inr rfl)).trans (by nlinarith)
      · rw [hv_zero hi0 hi6]; exact mul_nonneg hC0 (sub_nonneg.mpr htle)
  · change erratum2bVars.a i' i = 1 at ha1; rw [ha1, mul_one]
    have := mul_nonneg hC0 hti'.1; linarith

private lemma erratum2b_p_le_pMax {M : ℝ} (hM : 80 ≤ M) (j : Fin 4) {i i' : Fin 8}
    (hne : i ≠ i') :
    erratum2bVars.p j i ≤
      erratum2bInst.pMax j * (erratum2bVars.t i' - erratum2bVars.t i) +
        M * erratum2bVars.a i' i := by
  refine erratum2b_bigM_bound hM hne (by fin_cases j <;> norm_num [erratum2bInst]) ?_ ?_ ?_
  · fin_cases j <;> fin_cases i <;> norm_num [erratum2bVars, erratum2bInst, erratum2bTNat]
  · intro _; fin_cases j <;> fin_cases i <;> norm_num [erratum2bVars, erratum2bInst]
  · intro h0 h6; simp [erratum2bVars, h0, h6]

private lemma erratum2b_pMin_le_p {M : ℝ} (hM : 80 ≤ M) (j : Fin 4) {i i' : Fin 8}
    (_ : i ≠ i') :
    erratum2bInst.pMin j * (erratum2bVars.t i' - erratum2bVars.t i) -
      (1 - erratum2bVars.b i i' + erratum2bVars.a i' (startEvent j) +
        erratum2bVars.a (compEvent j) i) * M ≤ erratum2bVars.p j i := by
  have hpi := erratum2b_p_bounds j i; have hti := erratum2b_t_bounds i
  have hti' := erratum2b_t_bounds i'
  have hpmin : erratum2bInst.pMin j ≤ 12 := by fin_cases j <;> norm_num [erratum2bInst]
  have hpmin0 : 0 ≤ erratum2bInst.pMin j := by fin_cases j <;> norm_num [erratum2bInst]
  let coef : ℝ := 1 - erratum2bVars.b i i' + erratum2bVars.a i' (startEvent j) +
    erratum2bVars.a (compEvent j) i
  by_cases hzero : coef = 0
  · have hb1 : erratum2bVars.b i i' = 1 := by
      rcases isBinary_ite (erratum2bBBool i i' = true) with hb0 | hb1
      · change erratum2bVars.b i i' = 0 at hb0
        have : 0 ≤ erratum2bVars.a i' (startEvent j) := (isBinary_ite _).nonneg
        have : 0 ≤ erratum2bVars.a (compEvent j) i := (isBinary_ite _).nonneg
        dsimp [coef] at hzero; linarith
      · exact hb1
    have harith : erratum2bVars.a i' (startEvent j) = 0 := by
      have : 0 ≤ erratum2bVars.a i' (startEvent j) := (isBinary_ite _).nonneg
      have : 0 ≤ erratum2bVars.a (compEvent j) i := (isBinary_ite _).nonneg
      dsimp [coef] at hzero; exact le_antisymm (by linarith) ‹_›
    rw [show 1 - erratum2bVars.b i i' + erratum2bVars.a i' (startEvent j) +
        erratum2bVars.a (compEvent j) i = coef from rfl, hzero, zero_mul, sub_zero]
    rcases le_or_gt (erratum2bVars.t i') (erratum2bVars.t i) with hle | hlt
    · exact (mul_nonpos_of_nonneg_of_nonpos hpmin0 (sub_nonpos.mpr hle)).trans hpi.1
    · have hbb : erratum2bBBool i i' = true := by
        dsimp [erratum2bVars] at hb1; split_ifs at hb1 with h <;> simp_all
      obtain ⟨rfl, rfl⟩ := (by decide : ∀ a b : Fin 8, erratum2bBBool a b = true →
        erratum2bTNat a < erratum2bTNat b → a = 0 ∧ b = 2) i i' hbb
        (by simpa [erratum2bVars] using hlt)
      have ha_f : erratum2bABool 2 (startEvent j) = false := by
        dsimp [erratum2bVars] at harith; split_ifs at harith with h <;> simp_all
      obtain rfl := (by decide : ∀ k : Fin 4,
        erratum2bABool 2 (startEvent k) = false → k = 0) j ha_f
      norm_num [erratum2bVars, erratum2bInst, erratum2bTNat]
  · have hcoef_ge : 1 ≤ coef := by
      rcases isBinary_ite (erratum2bBBool i i' = true) with hb | hb <;>
        rcases isBinary_ite (erratum2bABool i' (startEvent j) = true) with ha1 | ha1 <;>
        rcases isBinary_ite (erratum2bABool (compEvent j) i = true) with ha2 | ha2 <;>
        · change erratum2bVars.b i i' = _ at hb; change erratum2bVars.a i' (startEvent j) = _ at ha1
          change erratum2bVars.a (compEvent j) i = _ at ha2
          dsimp only [coef] at hzero ⊢; rw [hb, ha1, ha2] at hzero ⊢
          first | (norm_num; done) | (exfalso; apply hzero; norm_num)
    have : erratum2bInst.pMin j * (erratum2bVars.t i' - erratum2bVars.t i) ≤ 24 := by
      nlinarith [hti.2, hti'.1]
    have : 80 ≤ coef * M := by nlinarith
    linarith

private lemma erratum2b_cap_le {M : ℝ} (hM : 80 ≤ M) {i i' : Fin 8} (hne : i ≠ i') :
    (∑ j : Fin 4, erratum2bVars.p j i) ≤
      erratum2bInst.P * (erratum2bVars.t i' - erratum2bVars.t i) + M * erratum2bVars.a i' i := by
  refine erratum2b_bigM_bound hM hne (by norm_num [erratum2bInst]) ?_ ?_ ?_
  · fin_cases i <;> norm_num [Fin.sum_univ_four, erratum2bVars, erratum2bInst, erratum2bTNat]
  · intro _; fin_cases i <;> norm_num [Fin.sum_univ_four, erratum2bVars, erratum2bInst]
  · intro h0 h6; exact Finset.sum_eq_zero fun j _ ↦ by simp [erratum2bVars, h0, h6]

private lemma erratum2b_succ_diff {M : ℝ} (hM : 80 ≤ M) (i i' : Fin 8) :
    1 - (1 - erratum2bVars.b i i') * M ≤
        (∑ i'' : Fin 8, erratum2bVars.a i i'') - (∑ i'' : Fin 8, erratum2bVars.a i' i'') ∧
      (∑ i'' : Fin 8, erratum2bVars.a i i'') - (∑ i'' : Fin 8, erratum2bVars.a i' i'') ≤
        1 + (1 - erratum2bVars.b i i') * M := by
  rw [erratum2b_score_eq, erratum2b_score_eq]
  rcases isBinary_ite (erratum2bBBool i i' = true) with hb0 | hb1
  · change erratum2bVars.b i i' = 0 at hb0; rw [hb0, sub_zero, one_mul]
    have hbd : ∀ k : Fin 8, 2 ≤ erratum2bScoreNat k ∧ erratum2bScoreNat k ≤ 8 := by decide
    have : (2 : ℝ) ≤ erratum2bScoreNat i := by exact_mod_cast (hbd i).1
    have : (erratum2bScoreNat i : ℝ) ≤ 8 := by exact_mod_cast (hbd i).2
    have : (2 : ℝ) ≤ erratum2bScoreNat i' := by exact_mod_cast (hbd i').1
    have : (erratum2bScoreNat i' : ℝ) ≤ 8 := by exact_mod_cast (hbd i').2
    exact ⟨by linarith, by linarith⟩
  · change erratum2bVars.b i i' = 1 at hb1; rw [hb1, sub_self, zero_mul, sub_zero, add_zero]
    have hbb : erratum2bBBool i i' = true := by
      dsimp [erratum2bVars] at hb1; split_ifs at hb1 with h <;> simp_all
    have : (erratum2bScoreNat i : ℝ) = (erratum2bScoreNat i' : ℝ) + 1 := by
      exact_mod_cast (by decide : ∀ a b : Fin 8, erratum2bBBool a b = true →
        erratum2bScoreNat a = erratum2bScoreNat b + 1) i i' hbb
    exact ⟨by linarith, by linarith⟩

end Erratum2bWitness

/-- **Erratum 2b (missing tournament transitivity)**: even when `a_{i,i} = 1`, `p_{j, 2j+1} = 0`,
and `a_{2j, 2j+1} = 1` are all added, there exists a well-formed, strictly positive 4-job instance
that is CECSP-infeasible yet admits a literal MILP solution for every `M ≥ 80` by forming a
non-transitive completion-event tournament whose out-degree ties allow `b` to omit the immediate
successor edge out of `startEvent 3`. -/
theorem exists_literalMILP_aDiagOne_compZero_infeasible_CECSP :
    ∃ inst : CECSPInstance 4, inst.IsWellFormed ∧ 0 < inst.P ∧
      (∀ j : Fin 4, 0 < inst.E j ∧ 0 ≤ inst.r j ∧ inst.r j < inst.d j ∧
        0 < inst.pMin j ∧ inst.pMin j ≤ inst.pMax j) ∧
      (¬ ∃ sched : CECSPSchedule 4, inst.IsFeasibleSchedule sched) ∧
      ∀ M : ℝ, 80 ≤ M →
        ∃ vars : MILPAssignment 4, (∀ i, vars.a i i = 1) ∧ (∀ j, vars.p j (compEvent j) = 0) ∧
          (∀ j, vars.a (startEvent j) (compEvent j) = 1) ∧ inst.IsLiteralMILPFeasible M vars := by
  refine ⟨erratum2bInst, ⟨by norm_num [erratum2bInst],
      fun j ↦ by fin_cases j <;> norm_num [erratum2bInst],
      fun j ↦ by fin_cases j <;> norm_num [erratum2bInst],
      fun j ↦ by fin_cases j <;> norm_num [erratum2bInst]⟩,
    by norm_num [erratum2bInst], fun j ↦ by fin_cases j <;> norm_num [erratum2bInst],
    erratum2b_infeasible, fun M hM ↦ ⟨erratum2bVars,
      fun i ↦ by simp [erratum2bVars, (by decide : ∀ x : Fin 8, erratum2bABool x x = true) i],
      fun j ↦ by rw [erratum2b_compEvent]; fin_cases j <;> simp [erratum2bVars],
      fun j ↦ by simp [erratum2bVars,
        (by decide : ∀ k : Fin 4, erratum2bABool (startEvent k) (compEvent k) = true) j],
      fun i ↦ (erratum2b_t_bounds i).1, fun j i ↦ (erratum2b_p_bounds j i).1,
      fun _ _ ↦ isBinary_ite _, fun _ _ ↦ isBinary_ite _,
      fun j ↦ by rw [Fin.sum_univ_eight]; fin_cases j <;> norm_num [erratum2bVars, erratum2bInst],
      fun j ↦ by rw [erratum2b_startEvent]; fin_cases j <;>
        norm_num [erratum2bVars, erratum2bInst, erratum2bTNat],
      fun j ↦ by rw [erratum2b_compEvent]; fin_cases j <;>
        norm_num [erratum2bVars, erratum2bInst, erratum2bTNat],
      erratum2b_p_le_a_comp hM, erratum2b_p_le_a_start hM,
      fun j _ _ hne ↦ erratum2b_p_le_pMax hM j hne, fun j _ _ hne ↦ erratum2b_pMin_le_p hM j hne,
      fun _ _ hne ↦ erratum2b_cap_le hM hne, fun i i' hne ↦ by
        have := erratum2b_t_bounds i; have := erratum2b_t_bounds i'
        rcases isBinary_ite (erratum2bABool i' i = true) with ha0 | ha1
        · change erratum2bVars.a i' i = 0 at ha0; rw [ha0, mul_zero, add_zero]
          exact erratum2b_order_t hne ha0
        · change erratum2bVars.a i' i = 1 at ha1; rw [ha1, mul_one]; linarith,
      fun i i' hlt ↦ by dsimp [erratum2bVars]; exact_mod_cast (by decide : ∀ a b : Fin 8, a < b →
        (if erratum2bABool a b then (1 : ℕ) else 0) +
          (if erratum2bABool b a then 1 else 0) = 1) i i' hlt,
      fun i i' _ ↦ (erratum2b_succ_diff hM i i').2, fun i i' _ ↦ (erratum2b_succ_diff hM i i').1,
      by dsimp [erratum2bVars]; norm_num; exact_mod_cast (by decide : (∑ i : Fin 8,
        ∑ i' ∈ Finset.univ.filter (· ≠ i), if erratum2bBBool i i' then (1 : ℕ) else 0) = 7),
      fun j ↦ by rw [erratum2b_startEvent, erratum2b_compEvent]; fin_cases j <;>
        norm_num [erratum2bVars, erratum2bInst, erratum2bTNat]⟩⟩

end MILPErrata

/-! ### Tournament extraction and soundness of the repaired MILP -/

section MILPSoundness

/-- Out-degree count of event `i` in the MILP ordering tournament (`∑ a_{i, i''}`). -/
noncomputable def milpSuccCount {n : ℕ} (vars : MILPAssignment n) (i : Fin (2 * n)) : ℕ := by
  classical exact (Finset.univ.filter fun i'' : Fin (2 * n) ↦ vars.a i i'' = 1).card

private lemma sum_a_eq_milpSuccCount {n : ℕ} {inst : CECSPInstance n} {M : ℝ}
    {vars : MILPAssignment n} (h : inst.IsMILPFeasible M vars) (i : Fin (2 * n)) :
    (∑ i'' : Fin (2 * n), vars.a i i'') = (milpSuccCount vars i : ℝ) := by
  classical
  rw [show (∑ i'' : Fin (2 * n), vars.a i i'') = ∑ i'' : Fin (2 * n),
    if vars.a i i'' = 1 then (1 : ℝ) else 0 from Finset.sum_congr rfl fun i'' _ ↦ by
      rcases h.a_binary i i'' with ha | ha <;> simp [ha], Finset.sum_boole]; rfl

lemma milpSuccCount_pos {n : ℕ} {inst : CECSPInstance n} {M : ℝ}
    {vars : MILPAssignment n} (h : inst.IsMILPFeasible M vars) (i : Fin (2 * n)) :
    0 < milpSuccCount vars i := by
  classical exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.a_diag i⟩⟩

lemma milpSuccCount_le {n : ℕ} (vars : MILPAssignment n) (i : Fin (2 * n)) :
    milpSuccCount vars i ≤ 2 * n := by
  classical exact (Finset.card_filter_le _ _).trans (by simp)

lemma milpSuccCount_lt_of_ne_of_a_eq_one {n : ℕ} {inst : CECSPInstance n} {M : ℝ}
    {vars : MILPAssignment n} (h : inst.IsMILPFeasible M vars) {i i' : Fin (2 * n)}
    (hne : i ≠ i') (ha : vars.a i i' = 1) :
    milpSuccCount vars i' < milpSuccCount vars i := by
  classical refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨i,
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.a_diag i⟩, ?_⟩)
  · intro i'' hi''; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'' ⊢
    have htr := h.a_trans i i' i''; rw [ha, hi''] at htr
    exact (h.a_binary i i'').eq_one_of_ne_zero fun h0 ↦ by linarith
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum := h.a_add_symm_ne hne; rw [ha] at hsum; linarith

/-- Event order extracted from a feasible MILP assignment `vars`. -/
noncomputable def CECSPInstance.IsMILPFeasible.eventOrder {n : ℕ} {inst : CECSPInstance n}
    {M : ℝ} {vars : MILPAssignment n} (h : inst.IsMILPFeasible M vars) : CEventOrder n := by
  have hinj : Function.Injective fun i : Fin (2 * n) ↦
      (⟨2 * n - milpSuccCount vars i, by
        have := milpSuccCount_pos h i; have := milpSuccCount_le vars i; omega⟩ : Fin (2 * n)) := by
    intro i₁ i₂ heq; by_contra hne
    have := milpSuccCount_pos h i₁; have := milpSuccCount_le vars i₁
    have := milpSuccCount_pos h i₂; have := milpSuccCount_le vars i₂
    have hsuc_eq : milpSuccCount vars i₁ = milpSuccCount vars i₂ := by
      have hval := congrArg Fin.val heq; dsimp only at hval; omega
    rcases h.a_binary i₁ i₂ with ha0 | ha1
    · exact (milpSuccCount_lt_of_ne_of_a_eq_one h (Ne.symm hne)
        (by linarith [h.a_add_symm_ne hne])).ne hsuc_eq
    · exact (milpSuccCount_lt_of_ne_of_a_eq_one h hne ha1).ne hsuc_eq.symm
  refine ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩),
    fun j ↦ ?_⟩
  change 2 * n - milpSuccCount vars (startEvent j) < 2 * n - milpSuccCount vars (compEvent j)
  have := milpSuccCount_lt_of_ne_of_a_eq_one h (startEvent_ne_compEvent j j) (h.a_start_comp j)
  have := milpSuccCount_le vars (startEvent j); have := milpSuccCount_pos h (compEvent j); omega

lemma CECSPInstance.IsMILPFeasible.val_posOf_eventOrder {n : ℕ} {inst : CECSPInstance n}
    {M : ℝ} {vars : MILPAssignment n} (h : inst.IsMILPFeasible M vars) (i : Fin (2 * n)) :
    (h.eventOrder.posOf i).val = 2 * n - milpSuccCount vars i := rfl

lemma CECSPInstance.IsMILPFeasible.milpSuccCount_eq_sub_posOf {n : ℕ} {inst : CECSPInstance n}
    {M : ℝ} {vars : MILPAssignment n} (h : inst.IsMILPFeasible M vars) (i : Fin (2 * n)) :
    milpSuccCount vars i = 2 * n - (h.eventOrder.posOf i).val := by
  have := milpSuccCount_pos h i; have := milpSuccCount_le vars i
  rw [h.val_posOf_eventOrder i]; omega

theorem CECSPInstance.IsMILPFeasible.a_eq_one_iff_pos_le {n : ℕ} {inst : CECSPInstance n}
    {M : ℝ} {vars : MILPAssignment n} (h : inst.IsMILPFeasible M vars) (i i' : Fin (2 * n)) :
    vars.a i i' = 1 ↔ h.eventOrder.posOf i ≤ h.eventOrder.posOf i' := by
  by_cases heq : i = i'
  · subst heq; simp [h.a_diag i]
  · rw [Fin.le_def, h.val_posOf_eventOrder i, h.val_posOf_eventOrder i']
    have := milpSuccCount_pos h i; have := milpSuccCount_le vars i
    have := milpSuccCount_pos h i'; have := milpSuccCount_le vars i'
    constructor
    · intro ha1; have := milpSuccCount_lt_of_ne_of_a_eq_one h heq ha1; omega
    · intro hle; by_contra hne1
      have ha0 := (h.a_binary i i').eq_zero_of_ne_one hne1
      have ha21 : vars.a i' i = 1 := by linarith [h.a_add_symm_ne heq]
      have := milpSuccCount_lt_of_ne_of_a_eq_one h (Ne.symm heq) ha21; omega

theorem CECSPInstance.IsMILPFeasible.a_eq_zero_iff_pos_lt {n : ℕ} {inst : CECSPInstance n}
    {M : ℝ} {vars : MILPAssignment n} (h : inst.IsMILPFeasible M vars) (i i' : Fin (2 * n)) :
    vars.a i' i = 0 ↔ h.eventOrder.posOf i < h.eventOrder.posOf i' := by
  rw [← not_iff_not]; push Not
  exact ⟨fun hne0 ↦ (h.a_eq_one_iff_pos_le i' i).mp ((h.a_binary i' i).eq_one_of_ne_zero hne0),
    fun hle ↦ by rw [(h.a_eq_one_iff_pos_le i' i).mpr hle]; norm_num⟩

theorem CECSPInstance.IsMILPFeasible.b_intervalEvent_eq_one {n : ℕ} {inst : CECSPInstance n}
    {M : ℝ} {vars : MILPAssignment n} (h : inst.IsMILPFeasible M vars) (e : Fin (2 * n - 1)) :
    vars.b (h.eventOrder.intervalEvent e) (h.eventOrder.intervalNextEvent e) = 1 := by
  classical
  let ord := h.eventOrder
  let B : Finset (Fin (2 * n) × Fin (2 * n)) :=
    Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ vars.b p.1 p.2 = 1
  let E : Finset (Fin (2 * n) × Fin (2 * n)) :=
    Finset.univ.image fun e' : Fin (2 * n - 1) ↦ (ord.intervalEvent e', ord.intervalNextEvent e')
  have hBE : B ⊆ E := by
    intro ⟨i, i'⟩ hp; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hu := h.succ_upper hp.1; have hl := h.succ_lower hp.1
    rw [hp.2, sub_self, zero_mul, sum_a_eq_milpSuccCount h i, sum_a_eq_milpSuccCount h i',
      add_zero] at hu
    rw [hp.2, sub_self, zero_mul, sum_a_eq_milpSuccCount h i, sum_a_eq_milpSuccCount h i',
      sub_zero] at hl
    have heq_score := le_antisymm hu hl
    have hsi := h.milpSuccCount_eq_sub_posOf i; have hsi' := h.milpSuccCount_eq_sub_posOf i'
    have := (ord.posOf i).isLt; have := (ord.posOf i').isLt
    have hdiff_nat : (ord.posOf i).val + 1 = (ord.posOf i').val := by
      have : ((2 * n - (ord.posOf i).val : ℕ) : ℤ) -
          ((2 * n - (ord.posOf i').val : ℕ) : ℤ) = 1 :=
        Int.cast_injective (α := ℝ) (by push_cast; rw [← hsi, ← hsi']; exact heq_score)
      omega
    refine Finset.mem_image.mpr ⟨⟨(ord.posOf i).val, by omega⟩, Finset.mem_univ _, ?_⟩
    ext1 <;> apply ord.posOf_injective <;> simp [hdiff_nat]
  have hB_card : B.card = 2 * n - 1 := by
    have hsum_eq : (∑ i : Fin (2 * n), ∑ i' ∈ Finset.univ.filter (· ≠ i), vars.b i i') =
        (B.card : ℝ) := by
      calc (∑ i : Fin (2 * n), ∑ i' ∈ Finset.univ.filter (· ≠ i), vars.b i i')
          = ∑ p : Fin (2 * n) × Fin (2 * n),
              if p.1 ≠ p.2 ∧ vars.b p.1 p.2 = 1 then (1 : ℝ) else 0 := by
            rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
            rcases h.b_binary i i' with hb | hb <;>
              by_cases hne : i ≠ i' <;> simp [hb, hne, eq_comm]
        _ = (B.card : ℝ) := by simp [B, Finset.sum_boole]
    have hsum := h.sum_b_eq; rw [hsum_eq] at hsum; exact_mod_cast hsum
  have hEq : B = E :=
    Finset.eq_of_subset_of_card_le hBE (Finset.card_image_le.trans (by simp [hB_card]))
  have hmemE : (ord.intervalEvent e, ord.intervalNextEvent e) ∈ E :=
    Finset.mem_image_of_mem _ (Finset.mem_univ e)
  rw [← hEq] at hmemE; exact (Finset.mem_filter.mp hmemE).2.2

/-- CECSP schedule reconstructed from a feasible MILP assignment `vars`. -/
noncomputable def CECSPInstance.IsMILPFeasible.toSchedule {n : ℕ} {inst : CECSPInstance n}
    {M : ℝ} {vars : MILPAssignment n} (h : inst.IsMILPFeasible M vars) : CECSPSchedule n :=
  h.eventOrder.scheduleOfIntervalEnergies vars.t vars.p

@[simp]
theorem CECSPInstance.IsMILPFeasible.toSchedule_S {n : ℕ} {inst : CECSPInstance n} {M : ℝ}
    {vars : MILPAssignment n} (h : inst.IsMILPFeasible M vars) (j : Fin n) :
    h.toSchedule.S j = vars.t (startEvent j) := rfl
@[simp]
theorem CECSPInstance.IsMILPFeasible.toSchedule_C {n : ℕ} {inst : CECSPInstance n} {M : ℝ}
    {vars : MILPAssignment n} (h : inst.IsMILPFeasible M vars) (j : Fin n) :
    h.toSchedule.C j = vars.t (compEvent j) := rfl
@[simp]
theorem CECSPInstance.IsMILPFeasible.objective_toSchedule {n : ℕ} (inst : CECSPInstance n)
    {M : ℝ} {vars : MILPAssignment n} (h : inst.IsMILPFeasible M vars) :
    inst.objective h.toSchedule = inst.milpObjective vars := by
  simp [CECSPInstance.objective_def, CECSPInstance.eventObj_def]

/-- **Soundness of the repaired MILP**: every `IsMILPFeasible` assignment induces a feasible CECSP
schedule with identical objective value (assuming standing resource capacity nonnegativity `0 ≤ P`).
-/
theorem CECSPInstance.IsMILPFeasible.isFeasibleSchedule {n : ℕ} {inst : CECSPInstance n}
    {M : ℝ} {vars : MILPAssignment n} (hP : 0 ≤ inst.P) (h : inst.IsMILPFeasible M vars) :
    inst.IsFeasibleSchedule h.toSchedule ∧
      inst.objective h.toSchedule = inst.milpObjective vars := by
  let ord := h.eventOrder
  have ha_e0 : ∀ e : Fin (2 * n - 1), vars.a (ord.intervalNextEvent e) (ord.intervalEvent e) = 0 :=
    fun e ↦ (h.a_eq_zero_iff_pos_lt (ord.intervalEvent e) (ord.intervalNextEvent e)).mpr
      (by dsimp only [ord]; rw [Fin.lt_def]; simp)
  have hmon : Monotone fun e : Fin (2 * n) ↦ vars.t (ord.eventAt e) := by
    rw [← ord.scheduleOfIntervalEnergies_eventTime vars.t vars.p]
    refine (ord.follows_iff_consecutive).mpr fun e ↦ ?_
    rw [CEventOrder.scheduleOfIntervalEnergies_eventTime]
    have ho := h.order_t (ord.intervalEvent_ne_intervalNextEvent e)
    rwa [ha_e0 e, mul_zero, add_zero] at ho
  have hp_zero_not_act : ∀ (j : Fin n) (i : Fin (2 * n)),
      ¬ ord.IsActiveAtEvent j i → vars.p j i = 0 := fun j i hnot ↦ by
    rw [CEventOrder.isActiveAtEvent_iff, not_and, not_lt] at hnot
    rcases lt_or_ge (ord.posOf i) (ord.posOf (startEvent j)) with hlt | hge
    · have ha0 : vars.a (startEvent j) i = 0 := by
        by_contra hne; exact not_le_of_gt hlt ((h.a_eq_one_iff_pos_le (startEvent j) i).mp
          ((h.a_binary (startEvent j) i).eq_one_of_ne_zero hne))
      exact le_antisymm (by simpa [ha0] using h.p_le_a_start j i) (h.p_nonneg j i)
    · rcases eq_or_lt_of_le (hnot hge) with heq | hlt
      · exact ord.posOf_injective heq.symm ▸ h.p_compEvent j
      · have ha0 : vars.a i (compEvent j) = 0 := by
          by_contra hne; exact not_le_of_gt hlt ((h.a_eq_one_iff_pos_le i (compEvent j)).mp
            ((h.a_binary i (compEvent j)).eq_one_of_ne_zero hne))
        exact le_antisymm (by simpa [ha0] using h.p_le_a_comp j i) (h.p_nonneg j i)
  refine ⟨ord.isFeasibleSchedule_scheduleOfIntervalEnergies hP hmon h.release_le h.comp_le
    (fun j ↦ ?_) (fun j e hact ↦ ?_) (fun e ↦ ?_), h.objective_toSchedule inst⟩
  · have hlast : ∀ hn : 0 < n, vars.p j (ord.lastEvent hn) = 0 := fun hn ↦
      hp_zero_not_act j (ord.lastEvent hn) (ord.not_isActiveAtEvent_lastEvent hn j)
    rw [← h.totalWork j, ord.sum_fin_eq_sum_intervals _ hlast]
    exact Finset.sum_congr rfl fun e _ ↦ by
      split_ifs with hact <;>
        [rfl; exact (hp_zero_not_act j _ (by rwa [ord.isActiveAtEvent_intervalEvent_iff])).symm]
  · have hne := ord.intervalEvent_ne_intervalNextEvent e
    have hlt_s : h.eventOrder.posOf (startEvent j) <
        h.eventOrder.posOf (ord.intervalNextEvent e) := by
      dsimp only [ord]; rw [Fin.lt_def, CEventOrder.posOf_intervalNextEvent]
      exact Nat.lt_succ_of_le ((ord.isActiveInterval_iff j e).mp hact).1
    have hlt_c : h.eventOrder.posOf (ord.intervalEvent e) < h.eventOrder.posOf (compEvent j) := by
      dsimp only [ord]; rw [Fin.lt_def, CEventOrder.posOf_intervalEvent]
      exact ((ord.isActiveInterval_iff j e).mp hact).2
    have hlo := h.pMin_le_p j hne
    rw [h.b_intervalEvent_eq_one e,
      (h.a_eq_zero_iff_pos_lt (startEvent j) (ord.intervalNextEvent e)).mpr hlt_s,
      (h.a_eq_zero_iff_pos_lt (ord.intervalEvent e) (compEvent j)).mpr hlt_c,
      sub_self, add_zero, add_zero, zero_mul, sub_zero] at hlo
    have hhi := h.p_le_pMax j hne; rw [ha_e0 e, mul_zero, add_zero] at hhi; exact ⟨hlo, hhi⟩
  · have hcap := h.cap_le (ord.intervalEvent_ne_intervalNextEvent e)
    rw [ha_e0 e, mul_zero, add_zero] at hcap
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans_le hcap
    split_ifs with hact <;>
      [rfl; exact (hp_zero_not_act j _ (by rwa [ord.isActiveAtEvent_intervalEvent_iff])).symm]

end MILPSoundness

/-! ### Completeness, equivalence, and optimality transfer -/

namespace CECSPInstance

section MILPCompleteness

/-- Canonical MILP assignment induced by a schedule `sched` following an event order `ord`. -/
noncomputable def milpAssignmentOfSchedule {n : ℕ} (ord : CEventOrder n)
    (sched : CECSPSchedule n) : MILPAssignment n where
  t := sched.eventTime
  p := ord.intervalEnergyAtEvent sched
  a i i' := if ord.posOf i ≤ ord.posOf i' then 1 else 0
  b i i' := if (ord.posOf i).val + 1 = (ord.posOf i').val then 1 else 0

@[simp]
lemma milpAssignmentOfSchedule_t {n : ℕ} (ord : CEventOrder n) (sched : CECSPSchedule n) :
    (milpAssignmentOfSchedule ord sched).t = sched.eventTime := rfl

lemma milpObjective_milpAssignmentOfSchedule {n : ℕ} (inst : CECSPInstance n)
    (ord : CEventOrder n) (sched : CECSPSchedule n) :
    inst.milpObjective (milpAssignmentOfSchedule ord sched) = inst.objective sched := by
  simp

private lemma sum_posOf_le_eq {n : ℕ} (ord : CEventOrder n) (i : Fin (2 * n)) :
    (∑ i'' : Fin (2 * n), if ord.posOf i ≤ ord.posOf i'' then (1 : ℝ) else 0) =
      ((2 * n - (ord.posOf i).val : ℕ) : ℝ) := by
  classical
  have hbij : (Finset.univ.filter fun e : Fin (2 * n) ↦ (ord.posOf i).val ≤ e.val) =
      Finset.image (fun k : Fin (2 * n - (ord.posOf i).val) ↦
        (⟨(ord.posOf i).val + k.val, by omega⟩ : Fin (2 * n))) Finset.univ := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hle ↦ ⟨⟨e.val - (ord.posOf i).val, by omega⟩, Fin.ext (by dsimp; omega)⟩,
      fun ⟨k, h⟩ ↦ h ▸ Nat.le_add_right _ _⟩
  calc (∑ i'' : Fin (2 * n), if ord.posOf i ≤ ord.posOf i'' then (1 : ℝ) else 0)
      = ∑ e : Fin (2 * n), if ord.posOf i ≤ e then (1 : ℝ) else 0 :=
        Fintype.sum_equiv ord.toPos _ _ fun _ ↦ rfl
    _ = ((Finset.univ.filter fun e : Fin (2 * n) ↦ (ord.posOf i).val ≤ e.val).card : ℝ) := by
        simp only [Fin.le_def, Finset.sum_boole]
    _ = ((2 * n - (ord.posOf i).val : ℕ) : ℝ) := by
        rw [hbij, Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ by
          ext; have hv := congrArg Fin.val h; dsimp at hv; omega),
          Finset.card_univ, Fintype.card_fin]

private lemma bigMBound_components {n : ℕ} {inst : CECSPInstance n} (hw : inst.IsWellFormed)
    {M : ℝ} (hM : inst.bigMBound ≤ M) :
    (∑ j : Fin n, inst.E j) ≤ M ∧
    ((∑ j : Fin n, inst.E j) + inst.P * ∑ j : Fin n, max (inst.d j) 0) ≤ M ∧
    (∀ j : Fin n, (∑ j' : Fin n, inst.E j') + inst.pMax j * ∑ j' : Fin n, max (inst.d j') 0 ≤ M) ∧
    (∑ j : Fin n, max (inst.d j) 0) ≤ M ∧ (2 * n + 1 : ℝ) ≤ M := by
  have hT0 : 0 ≤ ∑ j : Fin n, max (inst.d j) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hE0 : 0 ≤ ∑ j : Fin n, inst.E j := Finset.sum_nonneg fun j _ ↦ hw.E_nonneg j
  have hP0 := hw.P_nonneg
  have hpM0 : 0 ≤ ∑ j : Fin n, inst.pMax j := Finset.sum_nonneg fun j _ ↦ hw.pMax_nonneg j
  have hM' := hM; rw [bigMBound_def] at hM'; have : (0 : ℝ) ≤ (2 * n + 1 : ℝ) := by positivity
  exact ⟨by nlinarith, by nlinarith, fun j ↦ by
    have hpj := Finset.single_le_sum (fun j' _ ↦ hw.pMax_nonneg j') (Finset.mem_univ j)
    nlinarith, by nlinarith, by nlinarith⟩

private lemma milpAssignmentOfSchedule_pMin_le_p {n : ℕ} {inst : CECSPInstance n}
    {sched : CECSPSchedule n} {ord : CEventOrder n} (hw : inst.IsWellFormed)
    (hfeas : inst.IsFeasibleSchedule sched) (hfol : ord.Follows sched)
    (ht0 : ∀ i, 0 ≤ sched.eventTime i) (htT : ∀ i, sched.eventTime i ≤ ∑ j, max (inst.d j) 0)
    {M : ℝ} (hbig_pMax : ∀ j,
      (∑ j' : Fin n, inst.E j') + inst.pMax j * (∑ j' : Fin n, max (inst.d j') 0) ≤ M)
    (j : Fin n) {i i' : Fin (2 * n)} (_ : i ≠ i') :
    let vars := milpAssignmentOfSchedule ord sched
    inst.pMin j * (vars.t i' - vars.t i) -
      (1 - vars.b i i' + vars.a i' (startEvent j) + vars.a (compEvent j) i) * M ≤ vars.p j i := by
  classical
  dsimp only [milpAssignmentOfSchedule]
  let c : ℝ := 1 - (if (ord.posOf i).val + 1 = (ord.posOf i').val then (1 : ℝ) else 0) +
    (if ord.posOf i' ≤ ord.posOf (startEvent j) then (1 : ℝ) else 0) +
    (if ord.posOf (compEvent j) ≤ ord.posOf i then (1 : ℝ) else 0)
  by_cases hc : c = 0
  · have h01 : ∀ {P : Prop} [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun {_} ↦ by
      split_ifs <;> norm_num
    have hb1 : (ord.posOf i).val + 1 = (ord.posOf i').val := by
      by_contra hnb
      have : 0 ≤ if ord.posOf i' ≤ ord.posOf (startEvent j) then (1 : ℝ) else 0 := h01
      have : 0 ≤ if ord.posOf (compEvent j) ≤ ord.posOf i then (1 : ℝ) else 0 := h01
      simp only [c, hnb, ↓reduceIte, sub_zero] at hc; linarith
    have h1 : ¬ ord.posOf i' ≤ ord.posOf (startEvent j) := fun hle ↦ by
      have : 0 ≤ if ord.posOf (compEvent j) ≤ ord.posOf i then (1 : ℝ) else 0 := h01
      simp only [c, hb1, hle, ↓reduceIte, sub_self, zero_add] at hc; linarith
    have h2 : ¬ ord.posOf (compEvent j) ≤ ord.posOf i := fun hle ↦ by
      simp only [c, hb1, h1, hle, ↓reduceIte, sub_self] at hc; norm_num at hc
    have hle_s : ord.posOf (startEvent j) ≤ ord.posOf i := by
      change (ord.posOf (startEvent j)).val ≤ (ord.posOf i).val
      have : (ord.posOf (startEvent j)).val < (ord.posOf i').val := not_le.mp h1; omega
    have hi_lt : (ord.posOf i).val < 2 * n - 1 := by have := (ord.posOf i').isLt; omega
    have hbd :=
      (ord.intervalEnergyAtEvent_bounds_of_isFeasible hfeas hfol ⟨hle_s, not_le.mp h2⟩ hi_lt).1
    have he_next := ord.posOf_injective (by simp [hb1] :
      ord.posOf (ord.intervalNextEvent ⟨(ord.posOf i).val, hi_lt⟩) = ord.posOf i')
    have he_eq := ord.posOf_injective (by simp :
      ord.posOf (ord.intervalEvent ⟨(ord.posOf i).val, hi_lt⟩) = ord.posOf i)
    dsimp only [CEventOrder.intervalStart_def, CEventOrder.intervalEnd_def] at hbd
    rw [he_eq, he_next] at hbd; change inst.pMin j * (sched.eventTime i' - sched.eventTime i) -
      c * M ≤ _; rw [hc, zero_mul, sub_zero]; exact hbd
  · have hc1 : 1 ≤ c := by
      dsimp only [c] at hc ⊢
      split_ifs at hc ⊢ <;> first | (norm_num; done) | (exfalso; apply hc; norm_num)
    have hT0 : 0 ≤ ∑ j' : Fin n, max (inst.d j') 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    have h1 : inst.pMin j * (sched.eventTime i' - sched.eventTime i) ≤
        inst.pMax j * (∑ j' : Fin n, max (inst.d j') 0) := by
      rcases le_or_gt (sched.eventTime i) (sched.eventTime i') with hle | hgt
      · exact (mul_le_mul_of_nonneg_right (hw.pMin_le_pMax j) (sub_nonneg.mpr hle)).trans
          (mul_le_mul_of_nonneg_left (by linarith [htT i', ht0 i]) (hw.pMax_nonneg j))
      · exact (mul_nonpos_of_nonneg_of_nonpos (hw.pMin_nonneg j) (sub_nonpos.mpr hgt.le)).trans
          (mul_nonneg (hw.pMax_nonneg j) hT0)
    have := ord.intervalEnergyAtEvent_nonneg hw hfeas hfol j i
    have : 0 ≤ ∑ j' : Fin n, inst.E j' := Finset.sum_nonneg fun j' _ ↦ hw.E_nonneg j'
    have hM0 : 0 ≤ M := (mul_nonneg (hw.pMax_nonneg j) hT0).trans (by linarith [hbig_pMax j])
    have : M ≤ c * M := by nlinarith
    change inst.pMin j * (sched.eventTime i' - sched.eventTime i) - c * M ≤ _
    linarith [hbig_pMax j]

private lemma milpAssignmentOfSchedule_succ_diff {n : ℕ}
    (ord : CEventOrder n) (sched : CECSPSchedule n) {M : ℝ} (hbig : (2 * n + 1 : ℝ) ≤ M)
    (i i' : Fin (2 * n)) :
    let vars := milpAssignmentOfSchedule ord sched
    1 - (1 - vars.b i i') * M ≤ (∑ i'', vars.a i i'') - (∑ i'', vars.a i' i'') ∧
      (∑ i'', vars.a i i'') - (∑ i'', vars.a i' i'') ≤ 1 + (1 - vars.b i i') * M := by
  dsimp only [milpAssignmentOfSchedule]; rw [sum_posOf_le_eq, sum_posOf_le_eq]; split_ifs
  · rw [sub_self, zero_mul, sub_zero, add_zero]
    have := (ord.posOf i).isLt; have := (ord.posOf i').isLt
    have hz : ((2 * n - (ord.posOf i).val : ℕ) : ℤ) -
        ((2 * n - (ord.posOf i').val : ℕ) : ℤ) = 1 := by omega
    exact ⟨by exact_mod_cast hz.ge, by exact_mod_cast hz.le⟩
  · rw [sub_zero, one_mul]
    have : (0 : ℝ) ≤ ((2 * n - (ord.posOf i).val : ℕ) : ℝ) := by positivity
    have : (0 : ℝ) ≤ ((2 * n - (ord.posOf i').val : ℕ) : ℝ) := by positivity
    have : ((2 * n - (ord.posOf i).val : ℕ) : ℝ) ≤ 2 * n := mod_cast Nat.sub_le _ _
    have : ((2 * n - (ord.posOf i').val : ℕ) : ℝ) ≤ 2 * n := mod_cast Nat.sub_le _ _
    exact ⟨by linarith, by linarith⟩

private lemma milpAssignmentOfSchedule_sum_b_eq {n : ℕ}
    (ord : CEventOrder n) (sched : CECSPSchedule n) :
    (∑ i : Fin (2 * n), ∑ i' ∈ Finset.univ.filter (· ≠ i),
      (milpAssignmentOfSchedule ord sched).b i i') = ((2 * n - 1 : ℕ) : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hterm : ∀ i : Fin (2 * n),
        (∑ i' ∈ Finset.univ.filter (· ≠ i), (milpAssignmentOfSchedule ord sched).b i i') =
          if (ord.posOf i).val < 2 * n - 1 then (1 : ℝ) else 0 := fun i ↦ by
      dsimp only [milpAssignmentOfSchedule]; split_ifs with hi
      · let nxt := ord.intervalNextEvent ⟨(ord.posOf i).val, hi⟩
        have hne_nxt : nxt ≠ i := fun heq ↦ by
          have hv := congrArg (fun x ↦ (ord.posOf x).val) heq
          simp only [nxt, CEventOrder.posOf_intervalNextEvent] at hv; omega
        rw [Finset.sum_eq_single nxt]
        · simp [nxt]
        · intro i' _ hne'; simp [show (ord.posOf i).val + 1 ≠ (ord.posOf i').val from fun heq ↦
            hne' (ord.posOf_injective (Fin.ext (by simp [nxt, heq])))]
        · exact fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ nxt, hne_nxt⟩) hnot
      · refine Finset.sum_eq_zero fun i' _ ↦ ?_
        have := (ord.posOf i).isLt; have := (ord.posOf i').isLt
        simp [show (ord.posOf i).val + 1 ≠ (ord.posOf i').val by omega]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
      ord.sum_fin_eq_sum_intervals _ fun _ ↦ by
        simp only [CEventOrder.posOf_lastEvent, lt_self_iff_false, ↓reduceIte]]
    simp

/-- **Completeness of the repaired MILP**: every feasible CECSP schedule induces an
`IsMILPFeasible` assignment with identical objective value whenever `0 ≤ r_j` and
`bigMBound inst ≤ M`. -/
theorem IsFeasibleSchedule.exists_isMILPFeasible {n : ℕ} {inst : CECSPInstance n}
    {sched : CECSPSchedule n} (hw : inst.IsWellFormed) (hr0 : ∀ j, 0 ≤ inst.r j)
    (hfeas : inst.IsFeasibleSchedule sched) {M : ℝ} (hM : inst.bigMBound ≤ M) :
    ∃ vars : MILPAssignment n,
      inst.IsMILPFeasible M vars ∧ inst.milpObjective vars = inst.objective sched := by
  classical
  obtain ⟨ord, hfol⟩ := hfeas.exists_eventOrder_follows
  let vars := milpAssignmentOfSchedule ord sched
  have ⟨hbig_E, _, hbig_pMax, _, hbig_2n⟩ := bigMBound_components hw hM
  have hcomp : ∀ j : Fin n, sched.C j ≤ ∑ j' : Fin n, max (inst.d j') 0 := fun j ↦
    (hfeas.comp_le_deadline j).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun j' _ ↦ le_max_right _ _) (Finset.mem_univ j)))
  have ht_le_T : ∀ i : Fin (2 * n), vars.t i ≤ ∑ j : Fin n, max (inst.d j) 0 := fun i ↦ by
    rcases event_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ((by simpa [vars, milpAssignmentOfSchedule] using hfeas.start_le_comp j :
        vars.t (startEvent j) ≤ sched.C j)).trans (hcomp j)
    · simpa [vars, milpAssignmentOfSchedule] using hcomp j
  have ht_nonneg : ∀ i : Fin (2 * n), 0 ≤ vars.t i := fun i ↦ by
    rcases event_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simpa [vars, milpAssignmentOfSchedule] using
      ((hr0 j).trans (hfeas.release_le_start j)).trans
        (by first | exact le_rfl | exact hfeas.start_le_comp j)
  have hp_nonneg : ∀ j i, 0 ≤ vars.p j i := ord.intervalEnergyAtEvent_nonneg hw hfeas hfol
  have hp_le_sumE : ∀ j i, vars.p j i ≤ ∑ j' : Fin n, inst.E j' := fun j i ↦
    (Finset.single_le_sum (fun i' _ ↦ hp_nonneg j i') (Finset.mem_univ i)).trans
      ((ord.sum_intervalEnergyAtEvent_eq hfeas hfol j).le.trans
        (Finset.single_le_sum (fun j' _ ↦ hw.E_nonneg j') (Finset.mem_univ j)))
  have hsumP_le : ∀ i, (∑ j : Fin n, vars.p j i) ≤ ∑ j : Fin n, inst.E j := fun i ↦
    Finset.sum_le_sum fun j _ ↦ (Finset.single_le_sum (fun i' _ ↦ hp_nonneg j i')
      (Finset.mem_univ i)).trans (ord.sum_intervalEnergyAtEvent_eq hfeas hfol j).le
  refine ⟨vars, ⟨ht_nonneg, hp_nonneg, fun _ _ ↦ isBinary_ite _, fun _ _ ↦ isBinary_ite _,
    fun j ↦ ord.intervalEnergyAtEvent_compEvent sched j,
    fun i ↦ by simp [vars, milpAssignmentOfSchedule],
    fun j ↦ ord.sum_intervalEnergyAtEvent_eq hfeas hfol j,
    fun j ↦ by simpa [vars, milpAssignmentOfSchedule] using hfeas.release_le_start j,
    fun j ↦ by simpa [vars, milpAssignmentOfSchedule] using hfeas.comp_le_deadline j,
    fun j i ↦ by
      dsimp only [vars, milpAssignmentOfSchedule]; split_ifs with hle
      · rw [one_mul]; exact (hp_le_sumE j i).trans hbig_E
      · rw [ord.intervalEnergyAtEvent_eq_zero_of_not_active sched (by
          rw [CEventOrder.isActiveAtEvent_iff]; exact fun ⟨_, h⟩ ↦ hle h.le), zero_mul],
    fun j i ↦ by
      dsimp only [vars, milpAssignmentOfSchedule]; split_ifs with hle
      · rw [one_mul]; exact (hp_le_sumE j i).trans hbig_E
      · rw [ord.intervalEnergyAtEvent_eq_zero_of_not_active sched (by
          rw [CEventOrder.isActiveAtEvent_iff]; exact fun ⟨h, _⟩ ↦ hle h), zero_mul],
    fun j i i' _ ↦ by
      dsimp only [vars, milpAssignmentOfSchedule] at ht_le_T ht_nonneg hp_le_sumE ⊢
      split_ifs with hle
      · have : inst.pMax j * (sched.eventTime i - sched.eventTime i') ≤
            inst.pMax j * ∑ j, max (inst.d j) 0 :=
          mul_le_mul_of_nonneg_left (by linarith [ht_le_T i, ht_nonneg i']) (hw.pMax_nonneg j)
        have := hp_le_sumE j i; rw [mul_one]; linarith [hbig_pMax j]
      · rw [mul_zero, add_zero]
        exact ord.intervalEnergyAtEvent_le_pMax_mul_of_lt hw hfeas hfol j (not_le.mp hle),
    fun j i i' hne ↦ milpAssignmentOfSchedule_pMin_le_p hw hfeas hfol
      ht_nonneg ht_le_T hbig_pMax j hne,
    fun i i' _ ↦ by
      dsimp only [vars, milpAssignmentOfSchedule] at ht_le_T ht_nonneg hsumP_le ⊢
      split_ifs with hle
      · have : inst.P * (sched.eventTime i - sched.eventTime i') ≤ inst.P * ∑ j, max (inst.d j) 0 :=
          mul_le_mul_of_nonneg_left (by linarith [ht_le_T i, ht_nonneg i']) hw.P_nonneg
        have := hsumP_le i; rw [mul_one]; linarith
      · rw [mul_zero, add_zero]
        exact ord.sum_intervalEnergyAtEvent_le_P_of_lt hfeas hfol (not_le.mp hle),
    fun i i' _ ↦ by
      dsimp only [vars, milpAssignmentOfSchedule] at ht_le_T ht_nonneg ⊢; split_ifs with hle
      · rw [mul_one]; linarith [ht_le_T i, ht_nonneg i']
      · rw [mul_zero, add_zero]; exact hfol.eventTime_le_of_pos_le (not_le.mp hle).le,
    fun i i' hlt ↦ by
      dsimp only [vars, milpAssignmentOfSchedule]
      rcases lt_or_gt_of_ne (fun h ↦ hlt.ne (ord.posOf_injective h)) with h | h <;>
        simp [h.le, not_le.mpr h],
    fun j ↦ by simp [vars, milpAssignmentOfSchedule, (ord.posOf_start_lt_comp j).le],
    fun i₁ i₂ i₃ ↦ by
      dsimp only [vars, milpAssignmentOfSchedule]; split_ifs <;> norm_num
      rename_i h12 h23 h31; exact absurd (h12.trans h23) h31,
    fun i i' _ ↦ (milpAssignmentOfSchedule_succ_diff ord sched hbig_2n i i').2,
    fun i i' _ ↦ (milpAssignmentOfSchedule_succ_diff ord sched hbig_2n i i').1,
    milpAssignmentOfSchedule_sum_b_eq ord sched,
    fun j ↦ by simpa [vars, milpAssignmentOfSchedule] using hfeas.duration_bounds j⟩,
    inst.milpObjective_milpAssignmentOfSchedule ord sched⟩

/-- **Feasibility equivalence for the repaired MILP**: a well-formed CECSP instance with `0 ≤ r_j`
admits a repaired MILP assignment (for `M ≥ bigMBound inst`) if and only if it admits a feasible
CECSP schedule. -/
theorem exists_isMILPFeasible_iff_exists_isFeasibleSchedule {n : ℕ}
    {inst : CECSPInstance n} (hw : inst.IsWellFormed) (hr0 : ∀ j, 0 ≤ inst.r j)
    {M : ℝ} (hM : inst.bigMBound ≤ M) :
    (∃ vars : MILPAssignment n, inst.IsMILPFeasible M vars) ↔
      (∃ sched : CECSPSchedule n, inst.IsFeasibleSchedule sched) :=
  ⟨fun ⟨_, hvars⟩ ↦ ⟨_, (hvars.isFeasibleSchedule hw.P_nonneg).1⟩,
    fun ⟨_, hsched⟩ ↦ let ⟨vars, hvars, _⟩ := hsched.exists_isMILPFeasible hw hr0 hM; ⟨vars, hvars⟩⟩

/-- Every MILP-optimal assignment induces an optimal CECSP schedule with equal objective value. -/
theorem IsMILPOptimal.isOptimalSchedule {n : ℕ} {inst : CECSPInstance n}
    (hw : inst.IsWellFormed) (hr0 : ∀ j, 0 ≤ inst.r j) {M : ℝ} (hM : inst.bigMBound ≤ M)
    {vars : MILPAssignment n} (hopt : inst.IsMILPOptimal M vars) :
    inst.IsOptimalSchedule hopt.1.toSchedule ∧
      inst.objective hopt.1.toSchedule = inst.milpObjective vars := by
  have ⟨hfeas, hobj⟩ := hopt.1.isFeasibleSchedule hw.P_nonneg
  exact ⟨⟨hfeas, fun _ hfeas' ↦ by
    obtain ⟨vars', hvars', hobj'⟩ := hfeas'.exists_isMILPFeasible hw hr0 hM
    rw [hobj, ← hobj']; exact hopt.2 vars' hvars'⟩, hobj⟩

/-- **Optimality equivalence for the repaired MILP**: a well-formed CECSP instance with `0 ≤ r_j`
admits an optimal MILP assignment (for `M ≥ bigMBound inst`) if and only if it admits an optimal
CECSP schedule. -/
theorem exists_isMILPOptimal_iff_exists_isOptimalSchedule {n : ℕ}
    {inst : CECSPInstance n} (hw : inst.IsWellFormed) (hr0 : ∀ j, 0 ≤ inst.r j)
    {M : ℝ} (hM : inst.bigMBound ≤ M) :
    (∃ vars : MILPAssignment n, inst.IsMILPOptimal M vars) ↔
      (∃ sched : CECSPSchedule n, inst.IsOptimalSchedule sched) :=
  ⟨fun ⟨_, hopt⟩ ↦ ⟨_, (hopt.isOptimalSchedule hw hr0 hM).1⟩, fun ⟨_, hopt⟩ ↦ by
    obtain ⟨vars, hvars, hobj⟩ := hopt.1.exists_isMILPFeasible hw hr0 hM
    exact ⟨vars, hvars, fun vars' hvars' ↦ by
      have ⟨hfeas', hobj'⟩ := hvars'.isFeasibleSchedule hw.P_nonneg
      rw [hobj, ← hobj']; exact hopt.2 hvars'.toSchedule hfeas'⟩⟩

end MILPCompleteness

end CECSPInstance

/-! ### Positive and negative 2-job MILP witnesses -/

section Witnesses

/-- Concrete 2-job feasible instance witnessing both `IsMILPFeasible` and `IsFeasibleSchedule`
with matched objective value, together with a 2-job instance infeasible for both the repaired MILP
and CECSP. -/
theorem exists_twoJob_milp_feasible_and_infeasible_witnesses :
    (∃ (inst : CECSPInstance 2) (vars : MILPAssignment 2) (sched : CECSPSchedule 2) (M : ℝ),
      inst.IsWellFormed ∧ inst.bigMBound ≤ M ∧ inst.IsMILPFeasible M vars ∧
      inst.IsFeasibleSchedule sched ∧ inst.objective sched = inst.milpObjective vars ∧
      inst.milpObjective vars = 4) ∧
    (∃ (inst : CECSPInstance 2), inst.IsWellFormed ∧ (∀ j, 0 ≤ inst.r j) ∧
      (∀ (M : ℝ) (vars : MILPAssignment 2), inst.bigMBound ≤ M → ¬ inst.IsMILPFeasible M vars) ∧
      (¬ ∃ sched : CECSPSchedule 2, inst.IsFeasibleSchedule sched)) := by
  refine ⟨?_, ?_⟩
  · let inst : CECSPInstance 2 :=
      { P := 4, E := ![2, 2], r := ![0, 1], d := ![2, 2],
        pMin := ![1, 2], pMax := ![2, 2], w := ![1, 1], B := ![0, 0] }
    have hw : inst.IsWellFormed := ⟨by norm_num [inst], fun j ↦ by fin_cases j <;> norm_num [inst],
      fun j ↦ by fin_cases j <;> norm_num [inst], fun j ↦ by fin_cases j <;> norm_num [inst]⟩
    obtain ⟨vars, hvars, hobj⟩ := (isFeasibleSchedule_constIndicator inst ![0, 1] ![2, 2] ![1, 2]
      (fun j ↦ by fin_cases j <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num [inst])
      (fun j ↦ by fin_cases j <;> norm_num [inst]) (fun j ↦ by fin_cases j <;> norm_num [inst])
      (fun j ↦ by fin_cases j <;> norm_num [inst])
      (fun t ↦ by rw [Fin.sum_univ_two]; split_ifs <;> norm_num [inst])).exists_isMILPFeasible
        hw (fun j ↦ by fin_cases j <;> norm_num [inst]) (M := inst.bigMBound) le_rfl
    exact ⟨inst, vars, hvars.toSchedule, inst.bigMBound, hw, le_rfl, hvars,
      (hvars.isFeasibleSchedule hw.P_nonneg).1, (hvars.isFeasibleSchedule hw.P_nonneg).2,
      by rw [hobj, CECSPInstance.objective_def, Fin.sum_univ_two]; norm_num [inst]⟩
  · let inst : CECSPInstance 2 :=
      { P := 3, E := ![2, 2], r := ![0, 0], d := ![1, 1],
        pMin := ![1, 1], pMax := ![3, 3], w := ![1, 1], B := ![0, 0] }
    have hw : inst.IsWellFormed := ⟨by norm_num [inst], fun j ↦ by fin_cases j <;> norm_num [inst],
      fun j ↦ by fin_cases j <;> norm_num [inst], fun j ↦ by fin_cases j <;> norm_num [inst]⟩
    have hno := not_exists_isFeasibleSchedule_of_window_cap inst zero_le_one
      (fun j ↦ by fin_cases j <;> norm_num [inst]) (by rw [Fin.sum_univ_two]; norm_num [inst])
    exact ⟨inst, hw, fun j ↦ by fin_cases j <;> norm_num [inst],
      fun M _ vars hvars ↦ hno ⟨_, (hvars.isFeasibleSchedule hw.P_nonneg).1⟩, hno⟩

end Witnesses

/-! ### Three-job benchmark instance and global optimality -/

section ExampleBenchmark

/-- Three-job CECSP benchmark instance with resource capacity `50`, demands `[70, 20, 45]`,
release times `[0, 3/2, 5/2]`, deadlines `[3, 3, 4]`, minimum rates `[10, 10, 10]`, maximum rates
`[30, 40, 50]`, objective weights `[1, 7/2, 5]`, and zero fixed offsets. -/
noncomputable def exampleInstance : CECSPInstance 3 :=
  { P := 50, E := ![70, 20, 45], r := ![0, 3 / 2, 5 / 2], d := ![3, 3, 4],
    pMin := ![10, 10, 10], pMax := ![30, 40, 50], w := ![1, 7 / 2, 5], B := ![0, 0, 0] }

lemma exampleInstance_def :
    exampleInstance =
      { P := 50, E := ![70, 20, 45], r := ![0, 3 / 2, 5 / 2], d := ![3, 3, 4],
        pMin := ![10, 10, 10], pMax := ![30, 40, 50], w := ![1, 7 / 2, 5], B := ![0, 0, 0] } := rfl

/-- Optimal chronological event order for `exampleInstance`: start `0` (`0`), start `1` (`3/2`),
completion `1` (`2`), start `2` (`5/2`), completion `0` (`8/3`), completion `2` (`7/2`). -/
def exampleOrder : CEventOrder 3 where
  toPos :=
    { toFun := ![0, 4, 1, 2, 3, 5], invFun := ![0, 2, 3, 4, 1, 5]
      left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun e ↦ by fin_cases e <;> rfl }
  start_lt_comp j := by fin_cases j <;> decide

lemma exampleOrder_posOf (i : Fin 6) :
    exampleOrder.posOf i = (![0, 4, 1, 2, 3, 5] : Fin 6 → Fin 6) i := rfl

/-- Optimal piecewise-constant schedule for `exampleInstance` (`S = [0, 3/2, 5/2]`,
`C = [8/3, 2, 7/2]`) achieving total weighted completion time `163 / 6`. -/
noncomputable def exampleSchedule : CECSPSchedule 3 :=
  exampleOrder.scheduleOfIntervalEnergies ![0, 8 / 3, 3 / 2, 2, 5 / 2, 7 / 2]
    ![![45, 0, 5, 15, 5, 0], ![0, 0, 20, 0, 0, 0], ![0, 125 / 3, 0, 0, 10 / 3, 0]]

/-- `exampleInstance` satisfies all standing well-formedness inequalities. -/
theorem exampleInstance_isWellFormed : exampleInstance.IsWellFormed :=
  ⟨by norm_num [exampleInstance], fun j ↦ by fin_cases j <;> norm_num [exampleInstance],
    fun j ↦ by fin_cases j <;> norm_num [exampleInstance],
    fun j ↦ by fin_cases j <;> norm_num [exampleInstance]⟩

private def exampleActBool (j : Fin 3) (e : Fin 5) : Bool :=
  (j.val == 0 && e.val < 4) || (j.val == 1 && e.val == 1) || (j.val == 2 && 3 ≤ e.val)

/-- `exampleSchedule` is feasible for `exampleInstance`. -/
theorem exampleSchedule_isFeasible : exampleInstance.IsFeasibleSchedule exampleSchedule := by
  have hs : ∀ j : Fin 3, startEvent j = (![0, 2, 4] : Fin 3 → Fin 6) j :=
    fun j ↦ by fin_cases j <;> exact Fin.ext (by simp)
  have hc : ∀ j : Fin 3, compEvent j = (![1, 3, 5] : Fin 3 → Fin 6) j :=
    fun j ↦ by fin_cases j <;> exact Fin.ext (by simp)
  have hiv : ∀ e : Fin 5, exampleOrder.intervalEvent e = (![0, 2, 3, 4, 1] : Fin 5 → Fin 6) e :=
    fun e ↦ by fin_cases e <;> rfl
  have hin : ∀ e : Fin 5, exampleOrder.intervalNextEvent e =
      (![2, 3, 4, 1, 5] : Fin 5 → Fin 6) e := fun e ↦ by fin_cases e <;> rfl
  have hact : ∀ j e, exampleOrder.IsActiveInterval j e ↔ exampleActBool j e = true := fun j e ↦ by
    rw [CEventOrder.isActiveInterval_iff, hs j, hc j]
    fin_cases j <;> fin_cases e <;> simp [exampleActBool, exampleOrder, CEventOrder.posOf_def]
  refine exampleOrder.isFeasibleSchedule_scheduleOfIntervalEnergies
    exampleInstance_isWellFormed.P_nonneg (fun e₁ e₂ hle ↦ by
      have he : ∀ e : Fin 6, exampleOrder.eventAt e = (![0, 2, 3, 4, 1, 5] : Fin 6 → Fin 6) e :=
        fun e ↦ by fin_cases e <;> rfl
      dsimp only; rw [he e₁, he e₂]
      fin_cases e₁ <;> fin_cases e₂ <;> first | exact absurd hle (by decide) | norm_num)
    (fun j ↦ by rw [hs j]; fin_cases j <;> norm_num [exampleInstance])
    (fun j ↦ by rw [hc j]; fin_cases j <;> norm_num [exampleInstance])
    (fun j ↦ by rw [Fin.sum_univ_five]; simp_rw [hact]
                fin_cases j <;> rw [hiv 0, hiv 1, hiv 2, hiv 3, hiv 4] <;>
                  norm_num [exampleActBool, exampleInstance])
    (fun j e ha ↦ by rw [hact] at ha; rw [hiv e, hin e]; fin_cases j <;> fin_cases e <;>
      first | (exfalso; revert ha; decide) | norm_num [exampleInstance])
    (fun e ↦ by rw [Fin.sum_univ_three, hiv e, hin e]; simp_rw [hact]
                fin_cases e <;> norm_num [exampleActBool, exampleInstance])

/-- The objective value of `exampleSchedule` on `exampleInstance` equals `163 / 6`. -/
theorem exampleSchedule_objective : exampleInstance.objective exampleSchedule = 163 / 6 := by
  rw [CECSPInstance.objective_def, Fin.sum_univ_three]
  dsimp [exampleSchedule]
  rw [show compEvent (0 : Fin 3) = 1 from Fin.ext (by simp),
    show compEvent (1 : Fin 3) = 3 from Fin.ext (by simp),
    show compEvent (2 : Fin 3) = 5 from Fin.ext (by simp)]
  norm_num [exampleInstance]

private lemma integral_Ico_split {f : ℝ → ℝ} (hf : Integrable f) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∫ t in Set.Ico a b, f t) + ∫ t in Set.Ico b c, f t = ∫ t in Set.Ico a c, f t := by
  rw [← setIntegral_union (Set.disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
    measurableSet_Ico hf.integrableOn hf.integrableOn, Set.Ico_union_Ico_eq_Ico hab hbc]

private lemma integral_Ico_eq_E_of_subset {n : ℕ} {inst : CECSPInstance n}
    {sched : CECSPSchedule n} (hfeas : inst.IsFeasibleSchedule sched) {j : Fin n}
    {a b : ℝ} (ha : a ≤ sched.S j) (hb : sched.C j ≤ b) :
    ∫ t in Set.Ico a b, sched.p j t = inst.E j := by
  rw [← integral_indicator measurableSet_Ico, show (Set.Ico a b).indicator (sched.p j) = sched.p j
    from funext fun t ↦ by
      rw [Set.indicator_apply]; split_ifs with ht
      · rfl
      · exact (hfeas.inactive_zero (by by_contra h; exact ht ⟨ha.trans (not_lt.mp fun h1 ↦
          h (Or.inl h1)), (not_le.mp fun h2 ↦ h (Or.inr h2)).trans_le hb⟩)).symm,
    hfeas.totalEnergy]

private lemma integral_Ico_eq_zero_of_disj {n : ℕ} {inst : CECSPInstance n}
    {sched : CECSPSchedule n} (hfeas : inst.IsFeasibleSchedule sched) {j : Fin n}
    {a b : ℝ} (hdisj : b ≤ sched.S j ∨ sched.C j ≤ a) :
    ∫ t in Set.Ico a b, sched.p j t = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ ht ↦ hfeas.inactive_zero
    (hdisj.elim (fun h ↦ Or.inl (lt_of_lt_of_le ht.2 h)) (fun h ↦ Or.inr (h.trans ht.1)))

/-- `exampleSchedule` is globally optimal for `exampleInstance`. -/
theorem exampleSchedule_isOptimal : exampleInstance.IsOptimalSchedule exampleSchedule := by
  refine ⟨exampleSchedule_isFeasible, fun sched hfeas ↦ ?_⟩
  rw [exampleSchedule_objective, CECSPInstance.objective_def, Fin.sum_univ_three]
  norm_num [exampleInstance]
  have hrel := hfeas.to_isRelaxedFeasibleSchedule
    (fun j ↦ by fin_cases j <;> norm_num [exampleInstance])
  have hs (a b c : ℝ) (h1 : a ≤ b) (h2 : b ≤ c) :=
    integral_Ico_split (hfeas.integrable 0) h1 h2
  have hz : ∀ {a b}, b ≤ sched.S 0 ∨ sched.C 0 ≤ a → ∫ t in Set.Ico a b, sched.p 0 t = 0 :=
    integral_Ico_eq_zero_of_disj hfeas
  have hS0 := hfeas.release_le_start 0; have hC0 := hfeas.comp_le_deadline 0
  have hS1 := hfeas.release_le_start 1; have hC1 := hfeas.comp_le_deadline 1
  have hS2 := hfeas.release_le_start 2; have hC2 := hfeas.comp_le_deadline 2
  have hd0 := (hfeas.duration_bounds 0).2; have hd1 := (hfeas.duration_bounds 1).2
  have hd2 := (hfeas.duration_bounds 2).2
  norm_num [exampleInstance] at hS0 hC0 hS1 hC1 hS2 hC2 hd0 hd1 hd2
  let R : ℝ := ∫ t in Set.Ico (5 / 2 : ℝ) 3, sched.p 0 t
  have hC0_lb : 7 / 3 ≤ sched.C 0 := by linarith only [hS0, hd0]
  have hC1_lb : 2 ≤ sched.C 1 := by linarith only [hS1, hd1]
  have hC2_lb : 17 / 5 ≤ sched.C 2 := by linarith only [hS2, hd2]
  rcases le_or_gt (5 / 2) (sched.C 1) with h1ge | h1lt
  · linarith only [h1ge, hC0_lb, hC2_lb]
  · have hI01 := (hrel.integral_Ico_le (j := 0) (a := 0) (b := 3 / 2)
      (by norm_num [exampleInstance]) (by norm_num)).2
    have hsum12 := hfeas.sum_integral_Ico_le (a := 3 / 2) (b := sched.C 1)
      (by linarith only [hC1_lb])
    rw [Fin.sum_univ_three, integral_Ico_eq_E_of_subset hfeas hS1 le_rfl] at hsum12
    have hp2_12 := (hrel.integral_Ico_le (j := 2) (a := 3 / 2) (b := sched.C 1)
      (by norm_num [exampleInstance]) (by linarith only [hC1_lb])).1
    have hI03 := (hrel.integral_Ico_le (j := 0) (a := sched.C 1) (b := 5 / 2)
      (by norm_num [exampleInstance]) h1lt.le).2
    have hfull0 := integral_Ico_eq_E_of_subset hfeas hS0 hC0
    norm_num [exampleInstance] at hI01 hsum12 hI03 hfull0
    have hR_lb : 45 - 20 * sched.C 1 ≤ R := by
      dsimp only [R]; linarith only [hI01, hsum12, hp2_12, hI03, hfull0,
        hs 0 (3 / 2) (sched.C 1) (by norm_num) (by linarith only [hC1_lb]),
        hs 0 (sched.C 1) (5 / 2) (by linarith only [hC1_lb]) h1lt.le,
        hs 0 (5 / 2) 3 (by norm_num) (by norm_num)]
    rcases le_or_gt (sched.C 0) (5 / 2) with h0le | h0gt
    · linarith only [hR_lb, hz (a := 5 / 2) (b := 3) (Or.inr h0le), hC0_lb, hC2_lb]
    · have hR_ub := (hrel.integral_Ico_le (j := 0) (by norm_num [exampleInstance]) h0gt.le).2
      have hsum_tail := hfeas.sum_integral_Ico_le (a := 5 / 2) (b := sched.C 2)
        (by linarith only [hC2_lb])
      rw [Fin.sum_univ_three, integral_Ico_eq_E_of_subset hfeas hS2 le_rfl] at hsum_tail
      have hp1_tail := (hrel.integral_Ico_le (j := 1) (a := 5 / 2) (b := sched.C 2)
        (by norm_num [exampleInstance]) (by linarith only [hC2_lb])).1
      norm_num [exampleInstance] at hR_ub hsum_tail
      have hR_C0 : R ≤ 30 * (sched.C 0 - 5 / 2) := by
        dsimp only [R]
        linarith only [hR_ub, hs (5 / 2) (sched.C 0) 3 h0gt.le hC0,
          hz (a := sched.C 0) (b := 3) (Or.inr le_rfl)]
      have hR_C2 : R + 45 ≤ 50 * (sched.C 2 - 5 / 2) := by
        dsimp only [R]; linarith only [hsum_tail, hp1_tail,
          hs (5 / 2) 3 (sched.C 2) (by norm_num) (by linarith only [hC2_lb]),
          hz (a := 3) (b := sched.C 2) (Or.inr hC0)]
      linarith only [hR_lb, hR_C0, hR_C2, hC1_lb]

/-- `exampleInstance` admits an optimal MILP assignment achieving objective `163 / 6` for every
`M ≥ exampleInstance.bigMBound`. -/
theorem exists_exampleInstance_milpOptimal {M : ℝ} (hM : exampleInstance.bigMBound ≤ M) :
    ∃ vars : MILPAssignment 3,
      exampleInstance.IsMILPOptimal M vars ∧ exampleInstance.milpObjective vars = 163 / 6 := by
  have hw := exampleInstance_isWellFormed
  have hr0 : ∀ j : Fin 3, 0 ≤ exampleInstance.r j := fun j ↦ by
    fin_cases j <;> norm_num [exampleInstance]
  obtain ⟨vars, hopt⟩ := (exampleInstance.exists_isMILPOptimal_iff_exists_isOptimalSchedule
    hw hr0 hM).mpr ⟨exampleSchedule, exampleSchedule_isOptimal⟩
  have hsched := hopt.isOptimalSchedule hw hr0 hM
  exact ⟨vars, hopt, hsched.2.symm.trans (by
    rw [← exampleSchedule_objective]
    exact le_antisymm (hsched.1.2 exampleSchedule exampleSchedule_isOptimal.1)
      (exampleSchedule_isOptimal.2 hopt.1.toSchedule hsched.1.1))⟩

end ExampleBenchmark

end Papers.arxiv_2311_16177
