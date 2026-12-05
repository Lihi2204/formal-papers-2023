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

public import PaperLib.Computability.Complexity.ThreeSAT
public import Papers.arxiv_2301_03382.SchedulingModels

import Mathlib.Algebra.BigOperators.Fin

/-!
# Combinatorial Feasibility Complexity and Karp Reduction from 3-SAT

This module formalizes the combinatorial intractability of combined upper- and lower-bound
workplace presence constraints via polynomial-size Karp reductions from Boolean CNF satisfiability
and canonical 3-SAT (`Computability.ThreeSATInstance`, `Computability.threeSATLanguage`) under
standard Lean axioms, for Mansoor Davoodi, Ana Batista, Abhishek Senapati, and Justin M. Calabrese,
*Personnel Scheduling and Testing Strategy during Pandemics: The case of COVID-19*
(`arXiv:2301.03382v1`).

## Main declarations

- **CNF semantics on canonical `Computability.ThreeSATLiteral`**:
  - `Papers.arxiv_2301_03382.BoolClause`, `Papers.arxiv_2301_03382.CnfFormula`,
    `Papers.arxiv_2301_03382.litEval`, `Papers.arxiv_2301_03382.BoolClause.Satisfied`,
    `Papers.arxiv_2301_03382.CnfFormula.Satisfied`,
    `Papers.arxiv_2301_03382.CnfFormula.IsSatisfiable`.
- **Literal-to-employee encoding and CNF scheduling reduction**:
  - `Papers.arxiv_2301_03382.posLitEmp`, `Papers.arxiv_2301_03382.negLitEmp`,
    `Papers.arxiv_2301_03382.litToEmployee`, `Papers.arxiv_2301_03382.litToEmployee_injective`,
    `Papers.arxiv_2301_03382.cnfSchedulingProblem`,
    `Papers.arxiv_2301_03382.cnfSchedulingProblem_tasks_length`,
    `Papers.arxiv_2301_03382.cnfSchedulingProblem_rooms_length`,
    `Papers.arxiv_2301_03382.valuationToSchedule`,
    `Papers.arxiv_2301_03382.isModel2Feasible_valuationToSchedule`,
    `Papers.arxiv_2301_03382.cnfFormula_isSatisfiable_iff_model2FeasibleSet_nonempty`,
    `Papers.arxiv_2301_03382.cnfFormula_isSatisfiable_iff_model1FeasibleSet_nonempty`.
- **Canonical `Computability.ThreeSATInstance` bridge and Karp reduction**:
  - `Papers.arxiv_2301_03382.threeSATClauseToClause`,
    `Papers.arxiv_2301_03382.threeSATToCnf`,
    `Papers.arxiv_2301_03382.threeSATToCnf_isSatisfiable_iff`,
    `Papers.arxiv_2301_03382.threeSATSchedulingProblem`,
    `Papers.arxiv_2301_03382.threeSATSchedulingProblem_tasks_length`,
    `Papers.arxiv_2301_03382.threeSATSchedulingProblem_rooms_length`,
    `Papers.arxiv_2301_03382.threeSATInstance_isSatisfiable_iff_model2FeasibleSet_nonempty`,
    `Papers.arxiv_2301_03382.threeSATInstance_isSatisfiable_iff_model1FeasibleSet_nonempty`.
- **Concrete satisfiable and unsatisfiable witnesses**:
  - `Papers.arxiv_2301_03382.satWitnessThreeSAT_feasibleSets_nonempty`,
    `Papers.arxiv_2301_03382.unsatWitnessThreeSAT_feasibleSets_eq_empty`,
    `Papers.arxiv_2301_03382.sat3CnfExample`,
    `Papers.arxiv_2301_03382.sat3CnfExample_feasibleSets_nonempty`,
    `Papers.arxiv_2301_03382.unsat2CnfExample`,
    `Papers.arxiv_2301_03382.unsat2CnfExample_feasibleSets_eq_empty`.

## Source correspondence

- `template.tex`:
  - Subsection 3.2, intractability of combined lower/upper bound feasibility (line 414):
    `BoolClause`, `CnfFormula`, `cnfSchedulingProblem`,
    `cnfFormula_isSatisfiable_iff_model2FeasibleSet_nonempty`,
    `cnfFormula_isSatisfiable_iff_model1FeasibleSet_nonempty`,
    `threeSATSchedulingProblem`,
    `threeSATInstance_isSatisfiable_iff_model2FeasibleSet_nonempty`,
    `threeSATInstance_isSatisfiable_iff_model1FeasibleSet_nonempty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_03382

/-- Disjunctive Boolean clause over `v` variables as a list of canonical 3-SAT literals. -/
abbrev BoolClause (v : ℕ) : Type := List (Computability.ThreeSATLiteral v)

/-- Propositional formula in conjunctive normal form (CNF) over `v` variables. -/
abbrev CnfFormula (v : ℕ) : Type := List (BoolClause v)

section CnfSemantics
variable {v : ℕ}

/-- Truth value of a canonical literal `l : Computability.ThreeSATLiteral v` under variable
assignment `val : Fin v → Bool`. -/
def litEval (l : Computability.ThreeSATLiteral v) (val : Fin v → Bool) : Bool :=
  val l.1 == l.2

/-- Definitional expansion of `litEval`. -/
theorem litEval_def (l : Computability.ThreeSATLiteral v) (val : Fin v → Bool) :
    litEval l val = (val l.1 == l.2) := by unfold litEval; rfl

@[simp, grind =] theorem litEval_eq_true_iff {l : Computability.ThreeSATLiteral v}
    {val : Fin v → Bool} : litEval l val = true ↔ val l.1 = l.2 := beq_iff_eq

@[simp, grind =] theorem litEval_eq_false_iff {l : Computability.ThreeSATLiteral v}
    {val : Fin v → Bool} : litEval l val = false ↔ val l.1 ≠ l.2 := beq_eq_false_iff_ne

/-- Satisfaction of a disjunctive clause `C` by Boolean assignment `val`. -/
def BoolClause.Satisfied (C : BoolClause v) (val : Fin v → Bool) : Prop :=
  ∃ l ∈ C, litEval l val = true

/-- Definitional expansion of `BoolClause.Satisfied`. -/
theorem BoolClause.satisfied_def (C : BoolClause v) (val : Fin v → Bool) :
    BoolClause.Satisfied C val = ∃ l ∈ C, litEval l val = true := by
  unfold BoolClause.Satisfied; rfl

@[simp, grind =] theorem BoolClause.satisfied_iff {C : BoolClause v} {val : Fin v → Bool} :
    BoolClause.Satisfied C val ↔ ∃ l ∈ C, litEval l val = true := Iff.rfl

/-- An empty Boolean clause is never satisfied. -/
theorem BoolClause.not_satisfied_nil (val : Fin v → Bool) :
    ¬ BoolClause.Satisfied ([] : BoolClause v) val := by simp [BoolClause.satisfied_iff]

/-- Satisfaction of `l :: C` reduces to `l` evaluating to `true` or `C` being satisfied. -/
theorem BoolClause.satisfied_cons (l : Computability.ThreeSATLiteral v) (C : BoolClause v)
    (val : Fin v → Bool) :
    BoolClause.Satisfied (l :: C) val ↔ (litEval l val = true ∨ BoolClause.Satisfied C val) := by
  simp only [BoolClause.satisfied_iff, List.mem_cons, exists_eq_or_imp, litEval_eq_true_iff]

/-- Satisfaction of a CNF formula `F` by Boolean assignment `val`. -/
def CnfFormula.Satisfied (F : CnfFormula v) (val : Fin v → Bool) : Prop :=
  ∀ C ∈ F, BoolClause.Satisfied C val

/-- Definitional expansion of `CnfFormula.Satisfied`. -/
theorem CnfFormula.satisfied_def (F : CnfFormula v) (val : Fin v → Bool) :
    CnfFormula.Satisfied F val = ∀ C ∈ F, BoolClause.Satisfied C val := by
  unfold CnfFormula.Satisfied; rfl

@[simp, grind =] theorem CnfFormula.satisfied_iff {F : CnfFormula v} {val : Fin v → Bool} :
    CnfFormula.Satisfied F val ↔ ∀ C ∈ F, BoolClause.Satisfied C val := Iff.rfl

/-- An empty CNF formula is satisfied by every Boolean assignment. -/
theorem CnfFormula.satisfied_nil (val : Fin v → Bool) :
    CnfFormula.Satisfied ([] : CnfFormula v) val := by simp [CnfFormula.satisfied_iff]

/-- Satisfaction of `C :: F` reduces to `C` and `F` both being satisfied. -/
theorem CnfFormula.satisfied_cons (C : BoolClause v) (F : CnfFormula v)
    (val : Fin v → Bool) :
    CnfFormula.Satisfied (C :: F) val ↔
      (BoolClause.Satisfied C val ∧ CnfFormula.Satisfied F val) := by
  simp only [CnfFormula.satisfied_iff, List.mem_cons, forall_eq_or_imp]

/-- Existential satisfiability of a CNF formula `F` over `v` Boolean variables. -/
def CnfFormula.IsSatisfiable (F : CnfFormula v) : Prop :=
  ∃ val : Fin v → Bool, CnfFormula.Satisfied F val

/-- Definitional expansion of `CnfFormula.IsSatisfiable`. -/
theorem CnfFormula.isSatisfiable_def (F : CnfFormula v) :
    CnfFormula.IsSatisfiable F = ∃ val : Fin v → Bool, CnfFormula.Satisfied F val := by
  unfold CnfFormula.IsSatisfiable; rfl

@[simp, grind =] theorem CnfFormula.isSatisfiable_iff {F : CnfFormula v} :
    CnfFormula.IsSatisfiable F ↔ ∃ val : Fin v → Bool, CnfFormula.Satisfied F val := Iff.rfl

/-- Employee index `2 * i` encoding the positive literal `(i, true)` in `Fin (2 * v)`. -/
def posLitEmp (i : Fin v) : Fin (2 * v) := ⟨2 * i.1, by omega⟩

/-- Definitional expansion of `posLitEmp`. -/
theorem posLitEmp_def (i : Fin v) : posLitEmp i = ⟨2 * i.1, by omega⟩ := by
  unfold posLitEmp; rfl

@[simp, grind =] theorem posLitEmp_val (i : Fin v) : (posLitEmp i).1 = 2 * i.1 := by
  rw [posLitEmp_def]

/-- Employee index `2 * i + 1` encoding the negated literal `(i, false)` in `Fin (2 * v)`. -/
def negLitEmp (i : Fin v) : Fin (2 * v) := ⟨2 * i.1 + 1, by omega⟩

/-- Definitional expansion of `negLitEmp`. -/
theorem negLitEmp_def (i : Fin v) : negLitEmp i = ⟨2 * i.1 + 1, by omega⟩ := by
  unfold negLitEmp; rfl

@[simp, grind =] theorem negLitEmp_val (i : Fin v) : (negLitEmp i).1 = 2 * i.1 + 1 := by
  rw [negLitEmp_def]

/-- Positive and negative literal employees are always distinct by parity. -/
theorem posLitEmp_ne_negLitEmp (i j : Fin v) : posLitEmp i ≠ negLitEmp j := fun h ↦ by
  have hv := congr_arg Fin.val h; simp only [posLitEmp_val, negLitEmp_val] at hv; omega

/-- Encoding of a canonical literal `l : Computability.ThreeSATLiteral v` as an employee index
in `Fin (2 * v)`. -/
def litToEmployee (l : Computability.ThreeSATLiteral v) : Fin (2 * v) :=
  if l.2 then posLitEmp l.1 else negLitEmp l.1

/-- Definitional expansion of `litToEmployee`. -/
theorem litToEmployee_def (l : Computability.ThreeSATLiteral v) :
    litToEmployee l = if l.2 then posLitEmp l.1 else negLitEmp l.1 := by
  unfold litToEmployee; rfl

@[simp, grind =] theorem litToEmployee_pos (i : Fin v) :
    litToEmployee (i, true) = posLitEmp i := by rw [litToEmployee_def]; rfl

@[simp, grind =] theorem litToEmployee_neg (i : Fin v) :
    litToEmployee (i, false) = negLitEmp i := by rw [litToEmployee_def]; rfl

/-- Literal-to-employee encoding `litToEmployee` is injective. -/
theorem litToEmployee_injective : Function.Injective (litToEmployee (v := v)) := by
  intro l₁ l₂ h
  have hv := congr_arg Fin.val h
  simp only [litToEmployee_def] at hv
  cases hp₁ : l₁.2 <;> cases hp₂ : l₂.2 <;>
    simp only [hp₁, hp₂, Bool.false_eq_true, ↓reduceIte, posLitEmp_val, negLitEmp_val] at hv <;>
    first | exact Prod.ext (Fin.ext (by omega)) (hp₁.trans hp₂.symm) | omega

/-- Polynomial-size single-day `SchedulingProblem 1 (2 * v)` encoding CNF formula `F`:
`v` complementarity task requirements (`minPresent = 1` on `{posLitEmp i, negLitEmp i}`),
`v` complementarity room limits (`maxPresent = 1` on `{posLitEmp i, negLitEmp i}`),
`F.length` clause task requirements (`minPresent = 1` on the encoded literals of each clause),
and `minDays = 0`. -/
def cnfSchedulingProblem (G : WorkplaceGraph (2 * v)) (q0 : Fin (2 * v) → ℝ)
    (F : CnfFormula v) : SchedulingProblem 1 (2 * v) :=
  SchedulingProblem.ofDailyConstraints G q0
    (List.ofFn (fun i : Fin v ↦ (⟨{posLitEmp i, negLitEmp i}, 1⟩ : TaskRequirement (2 * v))) ++
      F.map (fun C ↦ (⟨(C.map litToEmployee).toFinset, 1⟩ : TaskRequirement (2 * v))))
    (List.ofFn (fun i : Fin v ↦ (⟨{posLitEmp i, negLitEmp i}, 1⟩ : RoomLimit (2 * v))))

/-- Definitional expansion of `cnfSchedulingProblem`. -/
theorem cnfSchedulingProblem_def (G : WorkplaceGraph (2 * v)) (q0 : Fin (2 * v) → ℝ)
    (F : CnfFormula v) :
    cnfSchedulingProblem G q0 F = SchedulingProblem.ofDailyConstraints G q0
      (List.ofFn (fun i : Fin v ↦ (⟨{posLitEmp i, negLitEmp i}, 1⟩ : TaskRequirement (2 * v))) ++
        F.map (fun C ↦ (⟨(C.map litToEmployee).toFinset, 1⟩ : TaskRequirement (2 * v))))
      (List.ofFn (fun i : Fin v ↦ (⟨{posLitEmp i, negLitEmp i}, 1⟩ : RoomLimit (2 * v)))) := by
  unfold cnfSchedulingProblem; rfl

@[simp, grind =] theorem cnfSchedulingProblem_graph (G : WorkplaceGraph (2 * v))
    (q0 : Fin (2 * v) → ℝ) (F : CnfFormula v) : (cnfSchedulingProblem G q0 F).graph = G := by
  rw [cnfSchedulingProblem_def, SchedulingProblem.ofDailyConstraints_graph]

@[simp, grind =] theorem cnfSchedulingProblem_initRisk (G : WorkplaceGraph (2 * v))
    (q0 : Fin (2 * v) → ℝ) (F : CnfFormula v) : (cnfSchedulingProblem G q0 F).initRisk = q0 := by
  rw [cnfSchedulingProblem_def, SchedulingProblem.ofDailyConstraints_initRisk]

@[simp, grind =] theorem cnfSchedulingProblem_minDays (G : WorkplaceGraph (2 * v))
    (q0 : Fin (2 * v) → ℝ) (F : CnfFormula v) : (cnfSchedulingProblem G q0 F).minDays = 0 := by
  rw [cnfSchedulingProblem_def, SchedulingProblem.ofDailyConstraints_minDays]

/-- Linear task-constraint count `(cnfSchedulingProblem G q0 F).tasks.length = v + F.length`. -/
@[simp, grind =] theorem cnfSchedulingProblem_tasks_length (G : WorkplaceGraph (2 * v))
    (q0 : Fin (2 * v) → ℝ) (F : CnfFormula v) :
    (cnfSchedulingProblem G q0 F).tasks.length = v + F.length := by
  rw [cnfSchedulingProblem_def, SchedulingProblem.ofDailyConstraints_tasks,
    List.length_append, List.length_ofFn, List.length_map]

/-- Linear room-constraint count `(cnfSchedulingProblem G q0 F).rooms.length = v`. -/
@[simp, grind =] theorem cnfSchedulingProblem_rooms_length (G : WorkplaceGraph (2 * v))
    (q0 : Fin (2 * v) → ℝ) (F : CnfFormula v) :
    (cnfSchedulingProblem G q0 F).rooms.length = v := by
  rw [cnfSchedulingProblem_def, SchedulingProblem.ofDailyConstraints_rooms, List.length_ofFn]

/-- Canonical single-day binary presence schedule induced by `val : Fin v → Bool`, placing
`posLitEmp i` on-site when `val i = true` and `negLitEmp i` on-site when `val i = false`. -/
def valuationToSchedule (val : Fin v → Bool) : Fin 1 → Fin (2 * v) → ℝ :=
  boolScheduleToReal fun _ e ↦
    if e.1 % 2 = 0 then val ⟨e.1 / 2, by omega⟩ else !(val ⟨e.1 / 2, by omega⟩)

/-- Definitional expansion of `valuationToSchedule`. -/
theorem valuationToSchedule_def (val : Fin v → Bool) :
    valuationToSchedule val = boolScheduleToReal fun _ e ↦
      if e.1 % 2 = 0 then val ⟨e.1 / 2, by omega⟩ else !(val ⟨e.1 / 2, by omega⟩) := by
  unfold valuationToSchedule; rfl

/-- `valuationToSchedule val` is always a binary schedule. -/
theorem isBinarySchedule_valuationToSchedule (val : Fin v → Bool) :
    IsBinarySchedule (valuationToSchedule val) :=
  isBinarySchedule_boolScheduleToReal _

@[simp, grind =] theorem valuationToSchedule_posLitEmp (val : Fin v → Bool) (d : Fin 1)
    (i : Fin v) : valuationToSchedule val d (posLitEmp i) = if val i then 1 else 0 := by
  rw [valuationToSchedule_def, boolScheduleToReal_apply]
  have hmod : (posLitEmp i).1 % 2 = 0 := by simp only [posLitEmp_val]; omega
  have hdiv : (⟨(posLitEmp i).1 / 2, by omega⟩ : Fin v) = i := by
    ext; simp only [posLitEmp_val]; omega
  simp only [hmod, ↓reduceIte, hdiv]

@[simp, grind =] theorem valuationToSchedule_negLitEmp (val : Fin v → Bool) (d : Fin 1)
    (i : Fin v) : valuationToSchedule val d (negLitEmp i) = if val i then 0 else 1 := by
  rw [valuationToSchedule_def, boolScheduleToReal_apply]
  have hmod : (negLitEmp i).1 % 2 ≠ 0 := by simp only [negLitEmp_val]; omega
  have hdiv : (⟨(negLitEmp i).1 / 2, by omega⟩ : Fin v) = i := by
    ext; simp only [negLitEmp_val]; omega
  simp only [hmod, ↓reduceIte, hdiv]; cases val i <;> rfl

/-- Under `valuationToSchedule val`, the on-site indicator of `litToEmployee l` equals `1` if and
only if `l` evaluates to `true`. -/
theorem valuationToSchedule_litToEmployee (val : Fin v → Bool) (d : Fin 1)
    (l : Computability.ThreeSATLiteral v) :
    valuationToSchedule val d (litToEmployee l) = if litEval l val then 1 else 0 := by
  rw [litToEmployee_def, litEval_def]
  cases hp : l.2 <;> simp only [↓reduceIte, Bool.false_eq_true]
  · rw [valuationToSchedule_negLitEmp]; cases val l.1 <;> rfl
  · rw [valuationToSchedule_posLitEmp]; cases val l.1 <;> rfl

/-- Any satisfying Boolean assignment `val` for `F` induces a Model 2 feasible schedule
`valuationToSchedule val` for `cnfSchedulingProblem G q0 F`. -/
theorem isModel2Feasible_valuationToSchedule (G : WorkplaceGraph (2 * v)) (q0 : Fin (2 * v) → ℝ)
    {F : CnfFormula v} {val : Fin v → Bool} (hsat : F.Satisfied val) :
    IsModel2Feasible (cnfSchedulingProblem G q0 F) (valuationToSchedule val) := by
  have hx_bin := isBinarySchedule_valuationToSchedule val
  have hpair_sum : ∀ (d : Fin 1) (i : Fin v),
      ∑ e ∈ ({posLitEmp i, negLitEmp i} : Finset (Fin (2 * v))), valuationToSchedule val d e = 1 :=
    fun d i ↦ by
      rw [Finset.sum_pair (posLitEmp_ne_negLitEmp i i), valuationToSchedule_posLitEmp,
        valuationToSchedule_negLitEmp]; cases val i <;> norm_num
  rw [isModel2Feasible_iff, SchedulingProblem.isFeasiblePresence_iff, cnfSchedulingProblem_def,
    SchedulingProblem.ofDailyConstraints_tasks, SchedulingProblem.ofDailyConstraints_rooms,
    SchedulingProblem.ofDailyConstraints_minDays]
  refine ⟨hx_bin, fun req hreq ↦ meetsTaskRequirement_iff.mpr fun d ↦ ?_,
    fun lim hlim ↦ meetsRoomLimit_iff.mpr fun d ↦ ?_, hx_bin.meetsMinPresence_zero⟩
  · rw [List.mem_append, List.mem_ofFn, List.mem_map] at hreq
    rcases hreq with ⟨i, rfl⟩ | ⟨C, hC_mem, rfl⟩
    · simp only [Nat.cast_one, hpair_sum d i, le_rfl]
    · obtain ⟨l, hl_mem, hl_eval⟩ := BoolClause.satisfied_iff.mp (hsat C hC_mem)
      have hl_fin : litToEmployee l ∈ (C.map litToEmployee).toFinset :=
        List.mem_toFinset.mpr (List.mem_map_of_mem hl_mem)
      have hl_one : valuationToSchedule val d (litToEmployee l) = 1 := by
        rw [valuationToSchedule_litToEmployee, hl_eval]; simp
      simp only [Nat.cast_one]
      exact hl_one ▸ Finset.single_le_sum (fun e _ ↦ hx_bin.nonneg d e) hl_fin
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hlim; simp only [Nat.cast_one, hpair_sum d i, le_rfl]

/-- **Karp reduction from CNF-SAT to Model 2 constraint feasibility**: a CNF formula `F` is
satisfiable if and only if `model2FeasibleSet (cnfSchedulingProblem G q0 F)` is nonempty. -/
theorem cnfFormula_isSatisfiable_iff_model2FeasibleSet_nonempty (G : WorkplaceGraph (2 * v))
    (q0 : Fin (2 * v) → ℝ) (F : CnfFormula v) :
    F.IsSatisfiable ↔ (model2FeasibleSet (cnfSchedulingProblem G q0 F)).Nonempty := by
  refine ⟨fun ⟨val, hsat⟩ ↦ ⟨valuationToSchedule val,
    mem_model2FeasibleSet.mpr (isModel2Feasible_valuationToSchedule G q0 hsat)⟩, ?_⟩
  rintro ⟨x, hx_mem⟩; classical
  rw [mem_model2FeasibleSet, isModel2Feasible_iff, SchedulingProblem.isFeasiblePresence_iff,
    cnfSchedulingProblem_def, SchedulingProblem.ofDailyConstraints_tasks,
    SchedulingProblem.ofDailyConstraints_rooms] at hx_mem
  obtain ⟨hx_bin, htasks, hrooms, -⟩ := hx_mem
  have hcomp : ∀ i : Fin v, x 0 (posLitEmp i) + x 0 (negLitEmp i) = 1 := fun i ↦ by
    have htask := meetsTaskRequirement_iff.mp (htasks ⟨{posLitEmp i, negLitEmp i}, 1⟩
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))) 0
    have hroom := meetsRoomLimit_iff.mp
      (hrooms ⟨{posLitEmp i, negLitEmp i}, 1⟩ (List.mem_ofFn.mpr ⟨i, rfl⟩)) 0
    simp only [Finset.sum_pair (posLitEmp_ne_negLitEmp i i), Nat.cast_one] at htask hroom; linarith
  refine ⟨fun i ↦ decide (x 0 (posLitEmp i) = 1),
    CnfFormula.satisfied_iff.mpr fun C hC ↦ BoolClause.satisfied_iff.mpr ?_⟩
  have hclause := meetsTaskRequirement_iff.mp (htasks ⟨(C.map litToEmployee).toFinset, 1⟩
    (List.mem_append_right _ (List.mem_map_of_mem hC))) 0
  simp only [Nat.cast_one] at hclause
  have hex_emp : ∃ e ∈ (C.map litToEmployee).toFinset, x 0 e = 1 := by
    by_contra hnone; push Not at hnone
    have hzero : ∑ e ∈ (C.map litToEmployee).toFinset, x 0 e = 0 :=
      Finset.sum_eq_zero fun e he ↦ (hx_bin 0 e).resolve_right (hnone e he)
    linarith
  obtain ⟨e, he_mem, he_one⟩ := hex_emp
  obtain ⟨l, hl_mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he_mem)
  refine ⟨l, hl_mem, litEval_eq_true_iff.mpr ?_⟩; rw [litToEmployee_def] at he_one
  cases hp : l.2
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at he_one
    exact decide_eq_false (by linarith [hcomp l.1])
  · simp only [hp, ↓reduceIte] at he_one; exact decide_eq_true he_one

/-- **Karp reduction from CNF-SAT to Model 1 constraint feasibility**: for any testing capacity
vector `testCap`, `F` is satisfiable if and only if
`model1FeasibleSet (cnfSchedulingProblem G q0 F) testCap` is nonempty. -/
theorem cnfFormula_isSatisfiable_iff_model1FeasibleSet_nonempty (G : WorkplaceGraph (2 * v))
    (q0 : Fin (2 * v) → ℝ) (F : CnfFormula v) (testCap : Fin (2 * v) → ℕ) :
    F.IsSatisfiable ↔ (model1FeasibleSet (cnfSchedulingProblem G q0 F) testCap).Nonempty :=
  (cnfFormula_isSatisfiable_iff_model2FeasibleSet_nonempty G q0 F).trans
    (model1FeasibleSet_nonempty_iff _ testCap).symm

end CnfSemantics

/-! ### Canonical `Computability.ThreeSATInstance` bridge and Karp reduction -/

/-- Convert a canonical 3-SAT clause `c : Computability.ThreeSATClause v` into a 3-literal
`BoolClause v`. -/
def threeSATClauseToClause {v : ℕ} (c : Computability.ThreeSATClause v) : BoolClause v :=
  [c.1, c.2.1, c.2.2]

/-- Definitional expansion of `threeSATClauseToClause`. -/
theorem threeSATClauseToClause_def {v : ℕ} (c : Computability.ThreeSATClause v) :
    threeSATClauseToClause c = [c.1, c.2.1, c.2.2] := by
  unfold threeSATClauseToClause; rfl

/-- Clause satisfaction of `threeSATClauseToClause c` agrees with
`Computability.ThreeSATClause.Satisfies`. -/
theorem threeSATClauseToClause_satisfied_iff {v : ℕ}
    {c : Computability.ThreeSATClause v} {val : Fin v → Bool} :
    (threeSATClauseToClause c).Satisfied val ↔ c.Satisfies val := by
  rw [threeSATClauseToClause_def, BoolClause.satisfied_cons, BoolClause.satisfied_cons,
    BoolClause.satisfied_cons, BoolClause.satisfied_iff, Computability.ThreeSATClause.satisfies_iff]
  simp

/-- Convert a canonical `Computability.ThreeSATInstance` into a `CnfFormula Φ.numVars`. -/
def threeSATToCnf (Φ : Computability.ThreeSATInstance) : CnfFormula Φ.numVars :=
  Φ.clauses.map threeSATClauseToClause

/-- Definitional expansion of `threeSATToCnf`. -/
theorem threeSATToCnf_def (Φ : Computability.ThreeSATInstance) :
    threeSATToCnf Φ = Φ.clauses.map threeSATClauseToClause := by
  unfold threeSATToCnf; rfl

@[simp, grind =] theorem threeSATToCnf_length (Φ : Computability.ThreeSATInstance) :
    (threeSATToCnf Φ).length = Φ.clauses.length := by
  rw [threeSATToCnf_def, List.length_map]

/-- Formula satisfaction of `threeSATToCnf Φ` agrees with `Computability.ThreeSATClause.Satisfies`
across all clauses of `Φ`. -/
theorem threeSATToCnf_satisfied_iff (Φ : Computability.ThreeSATInstance)
    (val : Fin Φ.numVars → Bool) :
    (threeSATToCnf Φ).Satisfied val ↔ ∀ c ∈ Φ.clauses, c.Satisfies val := by
  rw [threeSATToCnf_def, CnfFormula.satisfied_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    threeSATClauseToClause_satisfied_iff]

/-- Satisfiability of `threeSATToCnf Φ` is equivalent to `Φ.IsSatisfiable`. -/
theorem threeSATToCnf_isSatisfiable_iff (Φ : Computability.ThreeSATInstance) :
    (threeSATToCnf Φ).IsSatisfiable ↔ Φ.IsSatisfiable := by
  rw [CnfFormula.isSatisfiable_iff, Computability.ThreeSATInstance.isSatisfiable_iff]
  simp only [threeSATToCnf_satisfied_iff]

/-- Polynomial-size single-day `SchedulingProblem 1 (2 * Φ.numVars)` reducing canonical
`Φ : Computability.ThreeSATInstance` to combined lower- and upper-bound staffing feasibility. -/
def threeSATSchedulingProblem (Φ : Computability.ThreeSATInstance)
    (G : WorkplaceGraph (2 * Φ.numVars)) (q0 : Fin (2 * Φ.numVars) → ℝ) :
    SchedulingProblem 1 (2 * Φ.numVars) :=
  cnfSchedulingProblem G q0 (threeSATToCnf Φ)

/-- Definitional expansion of `threeSATSchedulingProblem`. -/
theorem threeSATSchedulingProblem_def (Φ : Computability.ThreeSATInstance)
    (G : WorkplaceGraph (2 * Φ.numVars)) (q0 : Fin (2 * Φ.numVars) → ℝ) :
    threeSATSchedulingProblem Φ G q0 = cnfSchedulingProblem G q0 (threeSATToCnf Φ) := by
  unfold threeSATSchedulingProblem; rfl

@[simp, grind =] theorem threeSATSchedulingProblem_graph (Φ : Computability.ThreeSATInstance)
    (G : WorkplaceGraph (2 * Φ.numVars)) (q0 : Fin (2 * Φ.numVars) → ℝ) :
    (threeSATSchedulingProblem Φ G q0).graph = G := by
  rw [threeSATSchedulingProblem_def, cnfSchedulingProblem_graph]

@[simp, grind =] theorem threeSATSchedulingProblem_initRisk (Φ : Computability.ThreeSATInstance)
    (G : WorkplaceGraph (2 * Φ.numVars)) (q0 : Fin (2 * Φ.numVars) → ℝ) :
    (threeSATSchedulingProblem Φ G q0).initRisk = q0 := by
  rw [threeSATSchedulingProblem_def, cnfSchedulingProblem_initRisk]

@[simp, grind =] theorem threeSATSchedulingProblem_minDays (Φ : Computability.ThreeSATInstance)
    (G : WorkplaceGraph (2 * Φ.numVars)) (q0 : Fin (2 * Φ.numVars) → ℝ) :
    (threeSATSchedulingProblem Φ G q0).minDays = 0 := by
  rw [threeSATSchedulingProblem_def, cnfSchedulingProblem_minDays]

/-- Linear task-constraint count
`(threeSATSchedulingProblem Φ G q0).tasks.length = Φ.numVars + Φ.clauses.length`. -/
@[simp, grind =] theorem threeSATSchedulingProblem_tasks_length
    (Φ : Computability.ThreeSATInstance) (G : WorkplaceGraph (2 * Φ.numVars))
    (q0 : Fin (2 * Φ.numVars) → ℝ) :
    (threeSATSchedulingProblem Φ G q0).tasks.length = Φ.numVars + Φ.clauses.length := by
  rw [threeSATSchedulingProblem_def, cnfSchedulingProblem_tasks_length, threeSATToCnf_length]

/-- Linear room-constraint count `(threeSATSchedulingProblem Φ G q0).rooms.length = Φ.numVars`. -/
@[simp, grind =] theorem threeSATSchedulingProblem_rooms_length
    (Φ : Computability.ThreeSATInstance) (G : WorkplaceGraph (2 * Φ.numVars))
    (q0 : Fin (2 * Φ.numVars) → ℝ) :
    (threeSATSchedulingProblem Φ G q0).rooms.length = Φ.numVars := by
  rw [threeSATSchedulingProblem_def, cnfSchedulingProblem_rooms_length]

/-- **Karp reduction from canonical 3-SAT (`Computability.threeSATLanguage`) to Model 2
constraint feasibility**: `Φ ∈ Computability.threeSATLanguage` if and only if
`model2FeasibleSet (threeSATSchedulingProblem Φ G q0)` is nonempty. -/
theorem threeSATInstance_isSatisfiable_iff_model2FeasibleSet_nonempty
    (Φ : Computability.ThreeSATInstance) (G : WorkplaceGraph (2 * Φ.numVars))
    (q0 : Fin (2 * Φ.numVars) → ℝ) :
    Φ ∈ Computability.threeSATLanguage ↔
      (model2FeasibleSet (threeSATSchedulingProblem Φ G q0)).Nonempty := by
  rw [Computability.mem_threeSATLanguage_iff, ← threeSATToCnf_isSatisfiable_iff,
    threeSATSchedulingProblem_def, cnfFormula_isSatisfiable_iff_model2FeasibleSet_nonempty]

/-- **Karp reduction from canonical 3-SAT (`Computability.threeSATLanguage`) to Model 1
constraint feasibility**: for any testing capacity `testCap`, `Φ ∈ Computability.threeSATLanguage`
if and only if `model1FeasibleSet (threeSATSchedulingProblem Φ G q0) testCap` is nonempty. -/
theorem threeSATInstance_isSatisfiable_iff_model1FeasibleSet_nonempty
    (Φ : Computability.ThreeSATInstance) (G : WorkplaceGraph (2 * Φ.numVars))
    (q0 : Fin (2 * Φ.numVars) → ℝ) (testCap : Fin (2 * Φ.numVars) → ℕ) :
    Φ ∈ Computability.threeSATLanguage ↔
      (model1FeasibleSet (threeSATSchedulingProblem Φ G q0) testCap).Nonempty := by
  rw [Computability.mem_threeSATLanguage_iff, ← threeSATToCnf_isSatisfiable_iff,
    threeSATSchedulingProblem_def, cnfFormula_isSatisfiable_iff_model1FeasibleSet_nonempty]

/-! ### Concrete satisfiable and unsatisfiable witnesses -/

/-- Canonical satisfiable 3-SAT witness `Computability.satWitnessThreeSAT` induces nonempty
Model 2 and Model 1 feasible sets. -/
theorem satWitnessThreeSAT_feasibleSets_nonempty
    (G : WorkplaceGraph (2 * Computability.satWitnessThreeSAT.numVars))
    (q0 : Fin (2 * Computability.satWitnessThreeSAT.numVars) → ℝ)
    (testCap : Fin (2 * Computability.satWitnessThreeSAT.numVars) → ℕ) :
    (model2FeasibleSet
        (threeSATSchedulingProblem Computability.satWitnessThreeSAT G q0)).Nonempty ∧
      (model1FeasibleSet
        (threeSATSchedulingProblem Computability.satWitnessThreeSAT G q0) testCap).Nonempty :=
  ⟨(threeSATInstance_isSatisfiable_iff_model2FeasibleSet_nonempty
      Computability.satWitnessThreeSAT G q0).mp Computability.satWitnessThreeSAT_mem,
    (threeSATInstance_isSatisfiable_iff_model1FeasibleSet_nonempty
      Computability.satWitnessThreeSAT G q0 testCap).mp Computability.satWitnessThreeSAT_mem⟩

/-- Canonical unsatisfiable 3-SAT witness `Computability.unsatWitnessThreeSAT` induces empty
Model 2 and Model 1 feasible sets. -/
theorem unsatWitnessThreeSAT_feasibleSets_eq_empty
    (G : WorkplaceGraph (2 * Computability.unsatWitnessThreeSAT.numVars))
    (q0 : Fin (2 * Computability.unsatWitnessThreeSAT.numVars) → ℝ)
    (testCap : Fin (2 * Computability.unsatWitnessThreeSAT.numVars) → ℕ) :
    model2FeasibleSet
        (threeSATSchedulingProblem Computability.unsatWitnessThreeSAT G q0) = ∅ ∧
      model1FeasibleSet
        (threeSATSchedulingProblem Computability.unsatWitnessThreeSAT G q0) testCap = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    ← threeSATInstance_isSatisfiable_iff_model2FeasibleSet_nonempty,
    ← threeSATInstance_isSatisfiable_iff_model1FeasibleSet_nonempty]
  exact ⟨Computability.unsatWitnessThreeSAT_not_mem, Computability.unsatWitnessThreeSAT_not_mem⟩

/-- Concrete satisfiable 3-CNF benchmark on 3 variables with 4 width-3 clauses. -/
def sat3CnfExample : CnfFormula 3 :=
  [[(0, true), (1, true), (2, true)], [(0, false), (1, true), (2, false)],
   [(0, true), (1, false), (2, true)], [(0, false), (1, false), (2, true)]]

/-- Definitional expansion of `sat3CnfExample`. -/
theorem sat3CnfExample_def :
    sat3CnfExample =
      [[(0, true), (1, true), (2, true)], [(0, false), (1, true), (2, false)],
       [(0, true), (1, false), (2, true)], [(0, false), (1, false), (2, true)]] := by
  unfold sat3CnfExample; rfl

/-- `sat3CnfExample` is satisfiable (witnessed by `![true, true, true]`). -/
theorem sat3CnfExample_isSatisfiable : sat3CnfExample.IsSatisfiable :=
  ⟨![true, true, true], by
    simp only [sat3CnfExample_def, CnfFormula.satisfied_iff, BoolClause.satisfied_iff,
      litEval_eq_true_iff, Prod.exists, exists_eq_right']
    decide⟩

/-- The single-day scheduling problem encoding `sat3CnfExample` has nonempty Model 2 and Model 1
feasible sets for any workplace graph `G`, initial risk `q0`, and testing capacity `testCap`. -/
theorem sat3CnfExample_feasibleSets_nonempty (G : WorkplaceGraph 6) (q0 : Fin 6 → ℝ)
    (testCap : Fin 6 → ℕ) :
    (model2FeasibleSet (cnfSchedulingProblem G q0 sat3CnfExample)).Nonempty ∧
      (model1FeasibleSet (cnfSchedulingProblem G q0 sat3CnfExample) testCap).Nonempty :=
  ⟨(cnfFormula_isSatisfiable_iff_model2FeasibleSet_nonempty G q0 sat3CnfExample).mp
      sat3CnfExample_isSatisfiable,
    (cnfFormula_isSatisfiable_iff_model1FeasibleSet_nonempty G q0 sat3CnfExample testCap).mp
      sat3CnfExample_isSatisfiable⟩

/-- Concrete unsatisfiable 2-CNF benchmark on 2 variables containing all four 2-clauses. -/
def unsat2CnfExample : CnfFormula 2 :=
  [[(0, true), (1, true)], [(0, true), (1, false)],
   [(0, false), (1, true)], [(0, false), (1, false)]]

/-- Definitional expansion of `unsat2CnfExample`. -/
theorem unsat2CnfExample_def :
    unsat2CnfExample =
      [[(0, true), (1, true)], [(0, true), (1, false)],
       [(0, false), (1, true)], [(0, false), (1, false)]] := by
  unfold unsat2CnfExample; rfl

/-- `unsat2CnfExample` is unsatisfiable. -/
theorem unsat2CnfExample_not_isSatisfiable : ¬ unsat2CnfExample.IsSatisfiable := by
  rintro ⟨val, hsat⟩
  simp only [unsat2CnfExample_def, CnfFormula.satisfied_cons, CnfFormula.satisfied_nil,
    BoolClause.satisfied_cons, BoolClause.not_satisfied_nil, litEval_eq_true_iff,
    or_false, and_true] at hsat
  cases h0 : val 0 <;> cases h1 : val 1 <;> simp_all

/-- Both Model 2 and Model 1 feasible sets for `cnfSchedulingProblem G q0 unsat2CnfExample` are
empty, demonstrating infeasibility under combined lower- and upper-bound staffing constraints. -/
theorem unsat2CnfExample_feasibleSets_eq_empty (G : WorkplaceGraph 4) (q0 : Fin 4 → ℝ)
    (testCap : Fin 4 → ℕ) :
    model2FeasibleSet (cnfSchedulingProblem G q0 unsat2CnfExample) = ∅ ∧
      model1FeasibleSet (cnfSchedulingProblem G q0 unsat2CnfExample) testCap = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    ← cnfFormula_isSatisfiable_iff_model2FeasibleSet_nonempty,
    ← cnfFormula_isSatisfiable_iff_model1FeasibleSet_nonempty]
  exact ⟨unsat2CnfExample_not_isSatisfiable, unsat2CnfExample_not_isSatisfiable⟩

end Papers.arxiv_2301_03382
