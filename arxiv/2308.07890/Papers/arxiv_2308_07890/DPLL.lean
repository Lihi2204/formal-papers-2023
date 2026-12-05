module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiqi Zhao, Ziyan An, Meiyi Ma, Taylor
   Johnson, "EduSAT: A Pedagogical Tool for Theory and Applications of Boolean Satisfiability",
   arXiv:2308.07890, https://arxiv.org/abs/2308.07890. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.DPLL
public import CslibFrontier.Logics.Propositional.CNF.Restrict
public import CslibFrontier.Logics.Propositional.CNF.UnitPropagation
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Boolean Logic Trees, DPLL Heuristics, and Naive Backtracking

Formalizes the SAT definitions, Boolean logic tree representations, DPLL heuristics (early
termination, unit clauses, pure literals), single-solution and multiple-solution completeness,
and equivalence with naive recursive backtracking from Sections 2, 2.1, and 3.1.1
(`main.tex:74, 77, 93-97`) of `arXiv:2308.07890`.

All CNF formulas use the canonical `Cslib.Logic.PL.CNF` carrier and reuse
`Cslib.Algorithms.Lean.DPLL`, `Cslib.Logic.PL.CNF.restrict`, and
`Cslib.Logic.PL.CNF.unitPropagate` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2308_07890.BoolExpr`: Boolean logic trees (`const`, `var`, `not`, `and`, `or`)
  with negation normal form (`BoolExpr.IsNNF`, `BoolExpr.toNNF`) and exact CNF translation
  (`BoolExpr.toCNF`).
* `Papers.arxiv_2308_07890.IsPureLiteral`, `Papers.arxiv_2308_07890.findPureLiteral?`: pure
  literal predicate and finder on `Cslib.Logic.PL.CNF`.
* `Papers.arxiv_2308_07890.edusatDPLL`: DPLL solver combining early termination, unit
  propagation, pure literal elimination, and recursive branching.
* `Papers.arxiv_2308_07890.naiveBacktrackAll`, `Papers.arxiv_2308_07890.dpllAllModels`:
  exhaustive naive backtracking and DPLL all-solutions enumerators on a declared variable list.

## Main results

* `Papers.arxiv_2308_07890.BoolExpr.eval_toNNF`, `Papers.arxiv_2308_07890.BoolExpr.eval_toCNF`:
  exact semantic preservation of NNF and CNF conversions on Boolean logic trees.
* `Papers.arxiv_2308_07890.earlyTermination_sat`,
  `Papers.arxiv_2308_07890.earlyTermination_unsat`: soundness of early termination.
* `Papers.arxiv_2308_07890.satisfiable_restrict_of_isPureLiteral`: pure literal elimination
  preserves satisfiability; `Papers.arxiv_2308_07890.pureLiteral_may_drop_model` shows that
  committing a pure literal without backtracking can drop additional models.
* `Papers.arxiv_2308_07890.edusatDPLL_sound`,
  `Papers.arxiv_2308_07890.edusatDPLL_isSome_iff`: soundness and completeness of EduSAT's DPLL
  solver with all three heuristics, agreeing with `Cslib.Algorithms.Lean.DPLL.solve`
  (`edusatDPLL_isSome_iff_cslibDPLL`).
* `Papers.arxiv_2308_07890.dpllAllModels_complete`,
  `Papers.arxiv_2308_07890.naiveBacktrackAll_complete`,
  `Papers.arxiv_2308_07890.dpllAllModels_equiv_naiveBacktrackAll`: exact completeness and
  cross-check agreement of multiple-solution enumeration between DPLL and naive backtracking.
-/

public section

namespace Papers.arxiv_2308_07890

open Cslib.Logic.PL Cslib.Logic.PL.CNF

/-! ### Boolean logic trees, NNF, and exact CNF conversion -/

/-- A Boolean logic tree built from constants, variables, negation, conjunction, and disjunction
(`main.tex:74, 93`). -/
inductive BoolExpr (V : Type*) : Type _
  /-- A Boolean constant (`true` or `false`). -/
  | const (b : Bool)
  /-- A propositional variable. -/
  | var (v : V)
  /-- Logical negation (`¬`). -/
  | not (e : BoolExpr V)
  /-- Logical conjunction (`∧`). -/
  | and (e₁ e₂ : BoolExpr V)
  /-- Logical disjunction (`∨`). -/
  | or (e₁ e₂ : BoolExpr V)
  deriving DecidableEq, Repr

namespace BoolExpr

variable {V : Type*}

/-- Evaluate a Boolean logic tree under a variable assignment `σ : V → Bool`. -/
def eval (σ : V → Bool) : BoolExpr V → Bool
  | .const b => b
  | .var v => σ v
  | .not e => !e.eval σ
  | .and e₁ e₂ => e₁.eval σ && e₂.eval σ
  | .or e₁ e₂ => e₁.eval σ || e₂.eval σ

/-- Evaluating a constant tree returns the constant. -/
@[simp] theorem eval_const (σ : V → Bool) (b : Bool) : (const b).eval σ = b := by
  simp [eval]

/-- Evaluating a variable tree reads the assignment. -/
@[simp] theorem eval_var (σ : V → Bool) (v : V) : (var v).eval σ = σ v := by
  simp [eval]

/-- Evaluating a negated tree negates the sub-tree value. -/
@[simp] theorem eval_not (σ : V → Bool) (e : BoolExpr V) : (not e).eval σ = !e.eval σ := by
  simp [eval]

/-- Evaluating a conjunction takes the Boolean `&&` of sub-tree values. -/
@[simp] theorem eval_and (σ : V → Bool) (e₁ e₂ : BoolExpr V) :
    (and e₁ e₂).eval σ = (e₁.eval σ && e₂.eval σ) := by
  simp [eval]

/-- Evaluating a disjunction takes the Boolean `||` of sub-tree values. -/
@[simp] theorem eval_or (σ : V → Bool) (e₁ e₂ : BoolExpr V) :
    (or e₁ e₂).eval σ = (e₁.eval σ || e₂.eval σ) := by
  simp [eval]

/-- A Boolean logic tree is satisfiable if there exists an assignment evaluating it to `true`
(`main.tex:74`). -/
def Satisfiable (e : BoolExpr V) : Prop :=
  ∃ σ : V → Bool, e.eval σ = true

/-- All variable occurrences in a Boolean logic tree. -/
def vars : BoolExpr V → List V
  | .const _ => []
  | .var v => [v]
  | .not e => e.vars
  | .and e₁ e₂ => e₁.vars ++ e₂.vars
  | .or e₁ e₂ => e₁.vars ++ e₂.vars

/-- Constants contain no variables. -/
@[simp] theorem vars_const (b : Bool) : (const b : BoolExpr V).vars = [] := by
  simp [vars]

/-- A variable leaf contains only that variable. -/
@[simp] theorem vars_var (v : V) : (var v).vars = [v] := by
  simp [vars]

/-- Negation preserves the variable list. -/
@[simp] theorem vars_not (e : BoolExpr V) : (not e).vars = e.vars := by
  simp [vars]

/-- Conjunction concatenates the variable lists of its children. -/
@[simp] theorem vars_and (e₁ e₂ : BoolExpr V) : (and e₁ e₂).vars = e₁.vars ++ e₂.vars := by
  simp [vars]

/-- Disjunction concatenates the variable lists of its children. -/
@[simp] theorem vars_or (e₁ e₂ : BoolExpr V) : (or e₁ e₂).vars = e₁.vars ++ e₂.vars := by
  simp [vars]

/-- Evaluation of a Boolean logic tree depends only on the variables occurring in it. -/
theorem eval_congr {e : BoolExpr V} {σ τ : V → Bool} (h : ∀ v ∈ e.vars, σ v = τ v) :
    e.eval σ = e.eval τ := by
  induction e with
  | const b => rfl
  | var v => exact h v (by simp)
  | not e ih =>
    simp only [eval_not]
    rw [ih fun v hv => h v hv]
  | and e₁ e₂ ih₁ ih₂ =>
    simp only [eval_and]
    rw [ih₁ fun v hv => h v (List.mem_append_left _ hv),
      ih₂ fun v hv => h v (List.mem_append_right _ hv)]
  | or e₁ e₂ ih₁ ih₂ =>
    simp only [eval_or]
    rw [ih₁ fun v hv => h v (List.mem_append_left _ hv),
      ih₂ fun v hv => h v (List.mem_append_right _ hv)]

/-- A Boolean logic tree is in negation normal form (NNF) if negation appears only directly over
variables (`main.tex:77`). -/
inductive IsNNF : BoolExpr V → Prop
  /-- Boolean constants are in NNF. -/
  | const (b : Bool) : IsNNF (.const b)
  /-- Positive variables are in NNF. -/
  | var (v : V) : IsNNF (.var v)
  /-- Negated variables are in NNF. -/
  | not_var (v : V) : IsNNF (.not (.var v))
  /-- Conjunctions of NNF trees are in NNF. -/
  | and {e₁ e₂ : BoolExpr V} (h₁ : IsNNF e₁) (h₂ : IsNNF e₂) : IsNNF (.and e₁ e₂)
  /-- Disjunctions of NNF trees are in NNF. -/
  | or {e₁ e₂ : BoolExpr V} (h₁ : IsNNF e₁) (h₂ : IsNNF e₂) : IsNNF (.or e₁ e₂)

/-- Push negations down to variables via De Morgan's laws to produce an NNF logic tree. When
`neg = true`, the resulting tree represents `¬ e`. -/
def toNNF (neg : Bool) : BoolExpr V → BoolExpr V
  | .const b => .const (if neg then !b else b)
  | .var v => if neg then .not (.var v) else .var v
  | .not e => e.toNNF (!neg)
  | .and e₁ e₂ =>
    if neg then .or (e₁.toNNF true) (e₂.toNNF true)
    else .and (e₁.toNNF false) (e₂.toNNF false)
  | .or e₁ e₂ =>
    if neg then .and (e₁.toNNF true) (e₂.toNNF true)
    else .or (e₁.toNNF false) (e₂.toNNF false)

/-- `toNNF` always produces a formula in negation normal form. -/
theorem isNNF_toNNF (e : BoolExpr V) (neg : Bool) : (e.toNNF neg).IsNNF := by
  induction e generalizing neg with
  | const b => exact .const _
  | var v =>
    cases neg
    · exact .var v
    · exact .not_var v
  | not e ih => exact ih (!neg)
  | and e₁ e₂ ih₁ ih₂ =>
    cases neg
    · exact .and (ih₁ false) (ih₂ false)
    · exact .or (ih₁ true) (ih₂ true)
  | or e₁ e₂ ih₁ ih₂ =>
    cases neg
    · exact .or (ih₁ false) (ih₂ false)
    · exact .and (ih₁ true) (ih₂ true)

/-- `toNNF` preserves Boolean evaluation (negated when `neg = true`). -/
theorem eval_toNNF (σ : V → Bool) (e : BoolExpr V) (neg : Bool) :
    (e.toNNF neg).eval σ = (if neg then !e.eval σ else e.eval σ) := by
  induction e generalizing neg with
  | const b => cases neg <;> simp [toNNF]
  | var v => cases neg <;> simp [toNNF]
  | not e ih =>
    simp only [toNNF, eval_not]
    rw [ih (!neg)]
    cases neg <;> simp
  | and e₁ e₂ ih₁ ih₂ =>
    cases neg <;> simp [toNNF, ih₁, ih₂]
  | or e₁ e₂ ih₁ ih₂ =>
    cases neg <;> simp [toNNF, ih₁, ih₂]

/-- Disjunction of two CNF formulas by distributing clauses pairwise. -/
def cnfOr (φ₁ φ₂ : CNF V) : CNF V :=
  φ₁.flatMap fun c₁ => φ₂.map fun c₂ => c₁ ++ c₂

/-- Distributing clauses computes logical disjunction of two CNF formulas. -/
theorem eval_cnfOr (σ : V → Bool) (φ₁ φ₂ : CNF V) :
    (cnfOr φ₁ φ₂).eval σ = (φ₁.eval σ || φ₂.eval σ) := by
  rw [Bool.eq_iff_iff]
  simp only [cnfOr, CNF.eval_eq_true_iff, Bool.or_eq_true, List.mem_flatMap, List.mem_map]
  constructor
  · intro h
    by_cases h₁ : ∀ c ∈ φ₁, c.eval σ = true
    · exact Or.inl h₁
    · push Not at h₁
      obtain ⟨c₁, hc₁, hne₁⟩ := h₁
      refine Or.inr fun c₂ hc₂ => ?_
      have hc := h (c₁ ++ c₂) ⟨c₁, hc₁, c₂, hc₂, rfl⟩
      rw [Clause.eval_eq_true_iff] at hc ⊢
      obtain ⟨l, hl, hσ⟩ := hc
      rcases List.mem_append.mp hl with hl₁ | hl₂
      · exfalso
        exact hne₁ ((Clause.eval_eq_true_iff σ c₁).mpr ⟨l, hl₁, hσ⟩)
      · exact ⟨l, hl₂, hσ⟩
  · rintro (h₁ | h₂) c ⟨c₁, hc₁, c₂, hc₂, rfl⟩
    · obtain ⟨l, hl, hσ⟩ := (Clause.eval_eq_true_iff σ c₁).mp (h₁ c₁ hc₁)
      exact (Clause.eval_eq_true_iff σ (c₁ ++ c₂)).mpr ⟨l, List.mem_append_left _ hl, hσ⟩
    · obtain ⟨l, hl, hσ⟩ := (Clause.eval_eq_true_iff σ c₂).mp (h₂ c₂ hc₂)
      exact (Clause.eval_eq_true_iff σ (c₁ ++ c₂)).mpr ⟨l, List.mem_append_right _ hl, hσ⟩

/-- Helper for exact CNF conversion of a Boolean logic tree (negated when `neg = true`). -/
def toCNFAux (neg : Bool) : BoolExpr V → CNF V
  | .const b => if (if neg then !b else b) then [] else [[]]
  | .var v => [[(v, !neg)]]
  | .not e => e.toCNFAux (!neg)
  | .and e₁ e₂ =>
    if neg then cnfOr (e₁.toCNFAux true) (e₂.toCNFAux true)
    else e₁.toCNFAux false ++ e₂.toCNFAux false
  | .or e₁ e₂ =>
    if neg then e₁.toCNFAux true ++ e₂.toCNFAux true
    else cnfOr (e₁.toCNFAux false) (e₂.toCNFAux false)

/-- Exact conversion from a Boolean logic tree to an equivalent `Cslib.Logic.PL.CNF` formula
without introducing auxiliary variables. -/
def toCNF (e : BoolExpr V) : CNF V :=
  e.toCNFAux false

private theorem eval_toCNFAux (σ : V → Bool) (e : BoolExpr V) (neg : Bool) :
    (e.toCNFAux neg).eval σ = (if neg then !e.eval σ else e.eval σ) := by
  induction e generalizing neg with
  | const b =>
    cases neg <;> cases b <;> simp [toCNFAux, CNF.eval, Clause.eval]
  | var v =>
    cases neg <;> simp [toCNFAux, CNF.eval, Clause.eval, Literal.eval]
  | not e ih =>
    simp only [toCNFAux, eval_not]
    rw [ih (!neg)]
    cases neg <;> simp
  | and e₁ e₂ ih₁ ih₂ =>
    cases neg
    · simp only [toCNFAux, Bool.false_eq_true, ↓reduceIte, eval_and]
      rw [CNF.eval_append, ih₁ false, ih₂ false]
      simp
    · simp only [toCNFAux, ↓reduceIte, eval_and]
      rw [eval_cnfOr, ih₁ true, ih₂ true]
      simp
  | or e₁ e₂ ih₁ ih₂ =>
    cases neg
    · simp only [toCNFAux, Bool.false_eq_true, ↓reduceIte, eval_or]
      rw [eval_cnfOr, ih₁ false, ih₂ false]
      simp
    · simp only [toCNFAux, ↓reduceIte, eval_or]
      rw [CNF.eval_append, ih₁ true, ih₂ true]
      simp

/-- Exact semantic equivalence between a Boolean logic tree and its CNF translation
(`main.tex:95`). -/
@[simp] theorem eval_toCNF (σ : V → Bool) (e : BoolExpr V) :
    e.toCNF.eval σ = e.eval σ := by
  simpa [toCNF] using eval_toCNFAux σ e false

/-- A Boolean logic tree is satisfiable iff its CNF translation is satisfiable. -/
theorem satisfiable_toCNF_iff (e : BoolExpr V) :
    e.toCNF.Satisfiable ↔ e.Satisfiable := by
  simp only [CNF.Satisfiable, BoolExpr.Satisfiable, eval_toCNF]

private theorem mem_vars_cnfOr {φ₁ φ₂ : CNF V} {v : V} (hv : v ∈ (cnfOr φ₁ φ₂).vars) :
    v ∈ φ₁.vars ∨ v ∈ φ₂.vars := by
  obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
  simp only [cnfOr, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hc
  rcases List.mem_append.mp hb with h₁ | h₂
  · exact Or.inl (CNF.mem_vars.mpr ⟨c₁, hc₁, b, h₁⟩)
  · exact Or.inr (CNF.mem_vars.mpr ⟨c₂, hc₂, b, h₂⟩)

private theorem mem_vars_append {φ₁ φ₂ : CNF V} {v : V} (hv : v ∈ (φ₁ ++ φ₂).vars) :
    v ∈ φ₁.vars ∨ v ∈ φ₂.vars := by
  obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
  rcases List.mem_append.mp hc with h₁ | h₂
  · exact Or.inl (CNF.mem_vars.mpr ⟨c, h₁, b, hb⟩)
  · exact Or.inr (CNF.mem_vars.mpr ⟨c, h₂, b, hb⟩)

private theorem mem_vars_toCNFAux {e : BoolExpr V} {neg : Bool} {v : V}
    (hv : v ∈ (e.toCNFAux neg).vars) : v ∈ e.vars := by
  induction e generalizing neg with
  | const b =>
    cases neg <;> cases b <;> simp [toCNFAux, CNF.vars] at hv
  | var u =>
    simp [toCNFAux, CNF.vars] at hv
    simp [hv]
  | not e ih => exact ih hv
  | and e₁ e₂ ih₁ ih₂ =>
    cases neg
    · simp only [toCNFAux, Bool.false_eq_true, ↓reduceIte] at hv
      rcases mem_vars_append hv with h₁ | h₂
      · exact List.mem_append_left _ (ih₁ h₁)
      · exact List.mem_append_right _ (ih₂ h₂)
    · simp only [toCNFAux, ↓reduceIte] at hv
      rcases mem_vars_cnfOr hv with h₁ | h₂
      · exact List.mem_append_left _ (ih₁ h₁)
      · exact List.mem_append_right _ (ih₂ h₂)
  | or e₁ e₂ ih₁ ih₂ =>
    cases neg
    · simp only [toCNFAux, Bool.false_eq_true, ↓reduceIte] at hv
      rcases mem_vars_cnfOr hv with h₁ | h₂
      · exact List.mem_append_left _ (ih₁ h₁)
      · exact List.mem_append_right _ (ih₂ h₂)
    · simp only [toCNFAux, ↓reduceIte] at hv
      rcases mem_vars_append hv with h₁ | h₂
      · exact List.mem_append_left _ (ih₁ h₁)
      · exact List.mem_append_right _ (ih₂ h₂)

/-- Every variable appearing in `e.toCNF` occurs in the original logic tree `e`. -/
theorem mem_vars_of_mem_toCNF_vars {e : BoolExpr V} {v : V} (hv : v ∈ e.toCNF.vars) :
    v ∈ e.vars :=
  mem_vars_toCNFAux hv

end BoolExpr

/-! ### Upstream LRAT-certified DPLL solver -/

/-- Canonical upstream DPLL solver returning a model or an LRAT refutation certificate. -/
public abbrev dpllSolve (φ : CNF ℕ) : Cslib.Algorithms.Lean.DPLL.Result :=
  Cslib.Algorithms.Lean.DPLL.solve φ

/-- Any model returned by `dpllSolve` satisfies `φ`. -/
theorem dpllSolve_sat {φ : CNF ℕ} {σ : ℕ → Bool} (h : dpllSolve φ = .sat σ) :
    φ.eval σ = true :=
  Cslib.Algorithms.Lean.DPLL.solve_sat h

/-- Any certificate returned by `dpllSolve` passes the LRAT refutation checker. -/
theorem dpllSolve_unsat {φ : CNF ℕ} {cert : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (h : dpllSolve φ = .unsat cert) : φ.checkLRAT cert = true :=
  Cslib.Algorithms.Lean.DPLL.solve_unsat h

/-- `dpllSolve` decides CNF satisfiability. -/
theorem isSat_dpllSolve_iff (φ : CNF ℕ) : (dpllSolve φ).isSat = true ↔ φ.Satisfiable :=
  Cslib.Algorithms.Lean.DPLL.isSat_solve_iff φ

/-! ### EduSAT's three DPLL heuristics (`main.tex:77`) -/

section Heuristics

variable {V : Type*}

/-- **Early termination (satisfied case)** (`main.tex:77`): once every clause has been satisfied
(leaving the empty CNF `[]`), every assignment is a model. -/
theorem earlyTermination_sat {φ : CNF V} (h : φ = []) (σ : V → Bool) :
    φ.eval σ = true := by
  subst h
  rfl

/-- **Early termination (falsified case)** (`main.tex:77`): once any clause becomes empty
(`[] ∈ φ`), no assignment can satisfy `φ`. -/
theorem earlyTermination_unsat {φ : CNF V} (h : [] ∈ φ) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  have hnil := (CNF.eval_eq_true_iff σ φ).mp hσ [] h
  simp at hnil

/-- **Unit clause heuristic** (`main.tex:77`): restricting on a unit clause literal preserves
satisfiability. -/
theorem unitClause_satisfiable_iff [DecidableEq V] {φ : CNF V} {l : Literal V}
    (h : φ.findUnit? = some l) : (φ.restrict l.1 l.2).Satisfiable ↔ φ.Satisfiable :=
  CNF.satisfiable_restrict_of_mem_singleton (CNF.mem_of_findUnit?_eq_some h)

/-- **Unit clause exact model preservation**: every satisfying assignment of `φ` must satisfy any
unit clause `[l] ∈ φ` and the restricted formula `φ.restrict l.1 l.2`. -/
theorem unitClause_eval_iff [DecidableEq V] {φ : CNF V} {l : Literal V}
    (h : φ.findUnit? = some l) (σ : V → Bool) :
    φ.eval σ = true ↔ σ l.1 = l.2 ∧ (φ.restrict l.1 l.2).eval σ = true :=
  CNF.eval_restrict_of_mem_singleton (CNF.mem_of_findUnit?_eq_some h) σ

/-- A literal `l` is **pure** in `φ` (`main.tex:77`) if `l` occurs in some clause of `φ` and its
negation `l.negate` occurs in no clause of `φ`. -/
def IsPureLiteral (φ : CNF V) (l : Literal V) : Prop :=
  (∃ c ∈ φ, l ∈ c) ∧ ∀ c ∈ φ, l.negate ∉ c

/-- Every pure literal's variable occurs in `φ`. -/
theorem mem_vars_of_isPureLiteral {φ : CNF V} {l : Literal V} (h : IsPureLiteral φ l) :
    l.1 ∈ φ.vars := by
  obtain ⟨⟨c, hc, hl⟩, _⟩ := h
  exact CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩

/-- **Pure literal heuristic** (`main.tex:77`): assigning a pure literal to its occurring polarity
preserves satisfiability. -/
theorem satisfiable_restrict_of_isPureLiteral [DecidableEq V] {φ : CNF V} {l : Literal V}
    (h : IsPureLiteral φ l) : (φ.restrict l.1 l.2).Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨Function.update σ l.1 l.2, by rwa [← CNF.eval_restrict]⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    rw [CNF.eval_restrict, CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨m, hm, hσm⟩ := (Clause.eval_eq_true_iff σ c).mp ((CNF.eval_eq_true_iff σ φ).mp hσ c hc)
    rw [Clause.eval_eq_true_iff]
    refine ⟨m, hm, ?_⟩
    by_cases hmv : m.1 = l.1
    · have hmb : m.2 = l.2 := by
        by_contra hne
        have hneg : m = l.negate := by
          obtain ⟨v₁, b₁⟩ := m
          obtain ⟨v₂, b₂⟩ := l
          simp only [Std.Sat.Literal.negate] at hmv hne ⊢
          cases b₁ <;> cases b₂ <;> simp_all
        exact h.2 c hc (hneg ▸ hm)
      rw [hmv, Function.update_self, hmb]
    · rw [Function.update_of_ne hmv, hσm]

/-- Executable finder for a pure literal in `φ`. -/
def findPureLiteral? [DecidableEq V] (φ : CNF V) : Option (Literal V) :=
  φ.flatten.find? fun l => !φ.any fun c => c.contains l.negate

/-- Any literal returned by `findPureLiteral?` is genuinely pure in `φ`. -/
theorem isPureLiteral_of_findPureLiteral?_eq_some [DecidableEq V] {φ : CNF V} {l : Literal V}
    (h : findPureLiteral? φ = some l) : IsPureLiteral φ l := by
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc, hl⟩ := List.mem_flatten.mp hmem
    exact ⟨c, hc, hl⟩
  · intro c hc hneg
    simp only [Bool.not_eq_true', List.any_eq_false, List.contains_iff_mem] at hpred
    exact hpred c hc hneg

/-- Sharpness of the pure-literal rule for multiple-solution queries (`main.tex:77, 95`):
committing a pure literal preserves satisfiability but can omit other valid models. -/
theorem pureLiteral_may_drop_model :
    let φ : CNF ℕ := [[(0, true), (1, true)]]
    IsPureLiteral φ (0, true) ∧
      ∃ σ : ℕ → Bool, φ.eval σ = true ∧ σ 0 ≠ true := by
  refine ⟨⟨⟨[(0, true), (1, true)], by simp, by simp⟩, ?_⟩,
    fun v => v == 1, by decide, by decide⟩
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  decide

end Heuristics

/-! ### EduSAT DPLL solver (all three heuristics) and soundness/completeness -/

section EduSATDPLL

variable {V : Type*} [DecidableEq V]

private theorem eval_const_of_numVars_eq_zero {φ : CNF V} (h : φ.numVars = 0) (σ τ : V → Bool) :
    φ.eval σ = φ.eval τ := by
  apply CNF.eval_congr
  intro v hv
  have hcard : φ.vars.toFinset.card = 0 := h
  have hemp : φ.vars.toFinset = ∅ := Finset.card_eq_zero.mp hcard
  exact absurd (List.mem_toFinset.mpr hv) (by simp [hemp])

/-- Fuel-bounded recursive core of EduSAT's DPLL solver with early termination, unit clause
propagation, pure literal elimination, and recursive branching (`main.tex:77`). -/
def edusatDPLLAux : ℕ → CNF V → Option (V → Bool)
  | 0, φ => if φ.eval (fun _ => false) then some (fun _ => false) else none
  | fuel + 1, φ =>
    if φ = [] then some (fun _ => false)
    else if [] ∈ φ then none
    else match φ.findUnit? with
      | some l =>
        (edusatDPLLAux fuel (φ.restrict l.1 l.2)).map fun σ => Function.update σ l.1 l.2
      | none =>
        match findPureLiteral? φ with
        | some l =>
          (edusatDPLLAux fuel (φ.restrict l.1 l.2)).map fun σ => Function.update σ l.1 l.2
        | none =>
          match φ.vars.head? with
          | none => if φ.eval (fun _ => false) then some (fun _ => false) else none
          | some v =>
            match (edusatDPLLAux fuel (φ.restrict v true)).map
                fun σ => Function.update σ v true with
            | some σ => some σ
            | none =>
              (edusatDPLLAux fuel (φ.restrict v false)).map fun σ => Function.update σ v false

/-- EduSAT's DPLL solver combining early termination, unit clauses, and pure literals
(`main.tex:77`). -/
def edusatDPLL (φ : CNF V) : Option (V → Bool) :=
  edusatDPLLAux φ.numVars φ

private theorem edusatDPLLAux_sound :
    ∀ (fuel : ℕ) (φ : CNF V) (σ : V → Bool),
      edusatDPLLAux fuel φ = some σ → φ.eval σ = true
  | 0, φ, σ, h => by
    simp only [edusatDPLLAux] at h
    split at h
    · rename_i hev
      cases h
      exact hev
    · cases h
  | fuel + 1, φ, σ, h => by
    simp only [edusatDPLLAux] at h
    by_cases hnil : φ = []
    · simp only [hnil, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact earlyTermination_sat hnil _
    · by_cases hmem : [] ∈ φ
      · simp only [hnil, hmem, ↓reduceIte, reduceCtorEq] at h
      · simp only [hnil, hmem, ↓reduceIte] at h
        cases hu : φ.findUnit? with
        | some l =>
          rw [hu] at h
          obtain ⟨τ, hτ, rfl⟩ := Option.map_eq_some_iff.mp h
          have hsat := edusatDPLLAux_sound fuel (φ.restrict l.1 l.2) τ hτ
          rwa [CNF.eval_restrict] at hsat
        | none =>
          rw [hu] at h
          cases hp : findPureLiteral? φ with
          | some l =>
            rw [hp] at h
            obtain ⟨τ, hτ, rfl⟩ := Option.map_eq_some_iff.mp h
            have hsat := edusatDPLLAux_sound fuel (φ.restrict l.1 l.2) τ hτ
            rwa [CNF.eval_restrict] at hsat
          | none =>
            rw [hp] at h
            cases hv : φ.vars.head? with
            | none =>
              simp only [hv] at h
              by_cases hev : φ.eval (fun _ => false) = true
              · simp only [hev, ↓reduceIte, Option.some.injEq] at h
                subst h
                exact hev
              · simp only [hev, ↓reduceIte, reduceCtorEq] at h
            | some v =>
              rw [hv] at h
              simp only [] at h
              cases ht : (edusatDPLLAux fuel (φ.restrict v true)).map
                  (fun τ => Function.update τ v true) with
              | some τ =>
                rw [ht] at h
                cases h
                obtain ⟨ρ, hρ, rfl⟩ := Option.map_eq_some_iff.mp ht
                have hsat := edusatDPLLAux_sound fuel (φ.restrict v true) ρ hρ
                rwa [CNF.eval_restrict] at hsat
              | none =>
                rw [ht] at h
                obtain ⟨ρ, hρ, rfl⟩ := Option.map_eq_some_iff.mp h
                have hsat := edusatDPLLAux_sound fuel (φ.restrict v false) ρ hρ
                rwa [CNF.eval_restrict] at hsat

private theorem edusatDPLLAux_complete :
    ∀ (fuel : ℕ) (φ : CNF V),
      φ.numVars ≤ fuel → φ.Satisfiable → (edusatDPLLAux fuel φ).isSome
  | 0, φ, hle, ⟨σ, hσ⟩ => by
    have hzero : φ.numVars = 0 := Nat.eq_zero_of_le_zero hle
    have hfalse : φ.eval (fun _ => false) = true := by
      rw [eval_const_of_numVars_eq_zero hzero (fun _ => false) σ, hσ]
    simp [edusatDPLLAux, hfalse]
  | fuel + 1, φ, hle, hsat => by
    simp only [edusatDPLLAux]
    by_cases hnil : φ = []
    · simp [hnil]
    · by_cases hmem : [] ∈ φ
      · exact absurd hsat (earlyTermination_unsat hmem)
      · simp only [hnil, hmem, ↓reduceIte]
        cases hu : φ.findUnit? with
        | some l =>
          have hlt : (φ.restrict l.1 l.2).numVars < φ.numVars :=
            CNF.numVars_restrict_lt (CNF.mem_vars_of_findUnit?_eq_some hu)
          have hsat' : (φ.restrict l.1 l.2).Satisfiable :=
            (unitClause_satisfiable_iff hu).mpr hsat
          have ih := edusatDPLLAux_complete fuel (φ.restrict l.1 l.2) (by omega) hsat'
          simpa using ih
        | none =>
          cases hp : findPureLiteral? φ with
          | some l =>
            have hpure := isPureLiteral_of_findPureLiteral?_eq_some hp
            have hlt : (φ.restrict l.1 l.2).numVars < φ.numVars :=
              CNF.numVars_restrict_lt (mem_vars_of_isPureLiteral hpure)
            have hsat' : (φ.restrict l.1 l.2).Satisfiable :=
              (satisfiable_restrict_of_isPureLiteral hpure).mpr hsat
            have ih := edusatDPLLAux_complete fuel (φ.restrict l.1 l.2) (by omega) hsat'
            simpa using ih
          | none =>
            cases hv : φ.vars.head? with
            | none =>
              obtain ⟨σ, hσ⟩ := hsat
              have hv_nil : φ.vars = [] := List.head?_eq_none_iff.mp hv
              have hfalse : φ.eval (fun _ => false) = true := by
                rw [CNF.eval_congr (σ := fun _ => false) (τ := σ) (by simp [hv_nil]), hσ]
              simp [hfalse]
            | some v =>
              have hvmem : v ∈ φ.vars := List.mem_of_head? hv
              have hlt_t : (φ.restrict v true).numVars < φ.numVars :=
                CNF.numVars_restrict_lt hvmem
              have hlt_f : (φ.restrict v false).numVars < φ.numVars :=
                CNF.numVars_restrict_lt hvmem
              simp only []
              cases ht : (edusatDPLLAux fuel (φ.restrict v true)).map
                  (fun τ => Function.update τ v true) with
              | some _ => rfl
              | none =>
                have hnot_t : ¬ (φ.restrict v true).Satisfiable := by
                  intro hst
                  have ih := edusatDPLLAux_complete fuel (φ.restrict v true) (by omega) hst
                  simp [Option.map_eq_none_iff.mp ht] at ih
                obtain ⟨σ, hσ⟩ := hsat
                have hsf : (φ.restrict v false).Satisfiable := by
                  cases hσv : σ v
                  · refine ⟨σ, ?_⟩
                    rwa [CNF.eval_restrict_of_eq hσv]
                  · exfalso
                    exact hnot_t ⟨σ, by rwa [CNF.eval_restrict_of_eq hσv]⟩
                have ih := edusatDPLLAux_complete fuel (φ.restrict v false) (by omega) hsf
                simpa using ih

/-- **Soundness of EduSAT's DPLL solver** (`main.tex:77, 97`): every assignment returned by
`edusatDPLL` satisfies the formula. -/
theorem edusatDPLL_sound {φ : CNF V} {σ : V → Bool} (h : edusatDPLL φ = some σ) :
    φ.eval σ = true :=
  edusatDPLLAux_sound φ.numVars φ σ h

/-- **Soundness and completeness of EduSAT's DPLL solver** (`main.tex:77, 97`): `edusatDPLL` finds
a model iff `φ` is satisfiable. -/
theorem edusatDPLL_isSome_iff (φ : CNF V) :
    (edusatDPLL φ).isSome ↔ φ.Satisfiable := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp h
    exact ⟨σ, edusatDPLL_sound hσ⟩
  · exact edusatDPLLAux_complete φ.numVars φ le_rfl

/-- Direct evaluation soundness on Boolean logic trees (`main.tex:95`): every assignment found by
running `edusatDPLL` on `e.toCNF` directly satisfies the original logic tree `e`. -/
theorem edusatDPLL_toCNF_sound {e : BoolExpr V} {σ : V → Bool}
    (h : edusatDPLL e.toCNF = some σ) : e.eval σ = true := by
  have hcnf := edusatDPLL_sound h
  rwa [BoolExpr.eval_toCNF] at hcnf

/-- `edusatDPLL` on `e.toCNF` decides satisfiability of the Boolean logic tree `e`. -/
theorem edusatDPLL_toCNF_isSome_iff (e : BoolExpr V) :
    (edusatDPLL e.toCNF).isSome ↔ e.Satisfiable :=
  (edusatDPLL_isSome_iff e.toCNF).trans e.satisfiable_toCNF_iff

/-- Exact agreement between `edusatDPLL` (with pure-literal elimination) and the upstream
LRAT-certified solver `Cslib.Algorithms.Lean.DPLL.solve`. -/
theorem edusatDPLL_isSome_iff_cslibDPLL (φ : CNF ℕ) :
    (edusatDPLL φ).isSome ↔ (dpllSolve φ).isSat = true :=
  (edusatDPLL_isSome_iff φ).trans (isSat_dpllSolve_iff φ).symm

end EduSATDPLL

/-! ### Naive recursive backtracking and all-solutions DPLL cross-check (`main.tex:93, 95`) -/

section AllSolutions

variable {V : Type*}

/-- Two assignments agree on a list of variables `vs`. -/
def AgreesOn (vs : List V) (σ τ : V → Bool) : Prop :=
  ∀ v ∈ vs, σ v = τ v

/-- Apply an `AgreesOn` relation to a variable in `vs`. -/
theorem AgreesOn.apply {vs : List V} {σ τ : V → Bool} (h : AgreesOn vs σ τ) {v : V}
    (hv : v ∈ vs) : σ v = τ v :=
  h v hv

variable [DecidableEq V]

/-- Enumerate all Boolean assignments over `vs` (defaulting to `false` outside `vs`). -/
def allAssignments : List V → List (V → Bool)
  | [] => [fun _ => false]
  | v :: vs =>
    let rest := allAssignments vs
    rest.map (fun σ => Function.update σ v true) ++ rest.map (fun σ => Function.update σ v false)

private theorem exists_agreesOn_allAssignments (vs : List V) (σ : V → Bool) :
    ∃ τ ∈ allAssignments vs, AgreesOn vs τ σ := by
  induction vs with
  | nil => exact ⟨fun _ => false, by simp [allAssignments], fun _ h => by cases h⟩
  | cons v vs ih =>
    obtain ⟨τ, hτ, hag⟩ := ih
    cases hσv : σ v
    · refine ⟨Function.update τ v false, ?_, ?_⟩
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · simp [hσv]
        · by_cases huv : u = v
          · subst huv; simp [hσv]
          · rw [Function.update_of_ne huv]; exact hag u hu'
    · refine ⟨Function.update τ v true, ?_, ?_⟩
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · simp [hσv]
        · by_cases huv : u = v
          · subst huv; simp [hσv]
          · rw [Function.update_of_ne huv]; exact hag u hu'

/-- Naive tabular / recursive backtracking solver returning all models over `vs`
(`main.tex:93, 95`). -/
def naiveBacktrackAll (vs : List V) (φ : CNF V) : List (V → Bool) :=
  (allAssignments vs).filter fun σ => φ.eval σ

/-- Every assignment returned by `naiveBacktrackAll` satisfies `φ`. -/
theorem naiveBacktrackAll_sound {vs : List V} {φ : CNF V} {τ : V → Bool}
    (hτ : τ ∈ naiveBacktrackAll vs φ) : φ.eval τ = true :=
  (List.mem_filter.mp hτ).2

/-- Completeness of naive recursive backtracking for multiple-solution queries (`main.tex:95`):
every model of `φ` agrees on `vs` with a model in `naiveBacktrackAll vs φ`. -/
theorem naiveBacktrackAll_complete {vs : List V} {φ : CNF V}
    (hvars : ∀ v ∈ φ.vars, v ∈ vs) (σ : V → Bool) :
    (∃ τ ∈ naiveBacktrackAll vs φ, AgreesOn vs τ σ) ↔ φ.eval σ = true := by
  constructor
  · rintro ⟨τ, hτ, hag⟩
    have hsat := naiveBacktrackAll_sound hτ
    rwa [CNF.eval_congr fun v hv => hag v (hvars v hv)] at hsat
  · intro hσ
    obtain ⟨τ, hτ, hag⟩ := exists_agreesOn_allAssignments vs σ
    refine ⟨τ, List.mem_filter.mpr ⟨hτ, ?_⟩, hag⟩
    rw [CNF.eval_congr fun v hv => hag v (hvars v hv), hσ]

/-- Fuel-bounded recursive core of all-solutions DPLL with early termination and unit propagation
(`main.tex:77, 95`). -/
def dpllAllModelsAux : ℕ → List V → CNF V → List (V → Bool)
  | 0, vs, φ => naiveBacktrackAll vs φ
  | fuel + 1, vs, φ =>
    if φ = [] then allAssignments vs
    else if [] ∈ φ then []
    else match φ.findUnit? with
      | some l =>
        (dpllAllModelsAux fuel (vs.erase l.1) (φ.restrict l.1 l.2)).map
          fun σ => Function.update σ l.1 l.2
      | none =>
        match vs with
        | [] => if φ.eval (fun _ => false) then [fun _ => false] else []
        | v :: rest =>
          (dpllAllModelsAux fuel rest (φ.restrict v true)).map
            (fun σ => Function.update σ v true) ++
          (dpllAllModelsAux fuel rest (φ.restrict v false)).map
            (fun σ => Function.update σ v false)

/-- DPLL all-solutions enumerator using early termination and unit propagation (`main.tex:95`). -/
def dpllAllModels (vs : List V) (φ : CNF V) : List (V → Bool) :=
  dpllAllModelsAux vs.length vs φ

private theorem dpllAllModelsAux_sound :
    ∀ (fuel : ℕ) (vs : List V) (φ : CNF V) (τ : V → Bool),
      τ ∈ dpllAllModelsAux fuel vs φ → φ.eval τ = true
  | 0, vs, φ, τ, h => naiveBacktrackAll_sound h
  | fuel + 1, vs, φ, τ, h => by
    simp only [dpllAllModelsAux] at h
    by_cases hnil : φ = []
    · exact earlyTermination_sat hnil τ
    · by_cases hmem : [] ∈ φ
      · simp only [hnil, hmem, ↓reduceIte, List.not_mem_nil] at h
      · simp only [hnil, hmem, ↓reduceIte] at h
        cases hu : φ.findUnit? with
        | some l =>
          rw [hu] at h
          obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp h
          have hsat := dpllAllModelsAux_sound fuel (vs.erase l.1) (φ.restrict l.1 l.2) ρ hρ
          rwa [CNF.eval_restrict] at hsat
        | none =>
          rw [hu] at h
          cases vs with
          | nil =>
            simp only at h
            by_cases hev : φ.eval (fun _ => false) = true
            · simp only [hev, ↓reduceIte, List.mem_singleton] at h
              subst h
              exact hev
            · simp only [hev, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at h
          | cons v rest =>
            rcases List.mem_append.mp h with h₁ | h₂
            · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp h₁
              have hsat := dpllAllModelsAux_sound fuel rest (φ.restrict v true) ρ hρ
              rwa [CNF.eval_restrict] at hsat
            · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp h₂
              have hsat := dpllAllModelsAux_sound fuel rest (φ.restrict v false) ρ hρ
              rwa [CNF.eval_restrict] at hsat

private theorem dpllAllModelsAux_complete :
    ∀ (fuel : ℕ) (vs : List V) (φ : CNF V),
      vs.Nodup → vs.length ≤ fuel → (∀ v ∈ φ.vars, v ∈ vs) →
      ∀ σ : V → Bool, φ.eval σ = true →
        ∃ τ ∈ dpllAllModelsAux fuel vs φ, AgreesOn vs τ σ
  | 0, vs, φ, _, _, hvars, σ, hσ =>
    (naiveBacktrackAll_complete hvars σ).mpr hσ
  | fuel + 1, vs, φ, hnd, hle, hvars, σ, hσ => by
    simp only [dpllAllModelsAux]
    by_cases hnil : φ = []
    · simp only [hnil, ↓reduceIte]
      exact exists_agreesOn_allAssignments vs σ
    · by_cases hmem : [] ∈ φ
      · exact absurd ⟨σ, hσ⟩ (earlyTermination_unsat hmem)
      · simp only [hnil, hmem, ↓reduceIte]
        cases hu : φ.findUnit? with
        | some l =>
          have hl_mem : l.1 ∈ vs := hvars l.1 (CNF.mem_vars_of_findUnit?_eq_some hu)
          have hlen : (vs.erase l.1).length ≤ fuel := by
            rw [List.length_erase_of_mem hl_mem]
            omega
          have hvars' : ∀ u ∈ (φ.restrict l.1 l.2).vars, u ∈ vs.erase l.1 := by
            intro u hu'
            have hsub := CNF.vars_restrict_subset (φ := φ) (v := l.1) (b := l.2)
              (List.mem_toFinset.mpr hu')
            obtain ⟨hne, hmem_u⟩ := Finset.mem_erase.mp hsub
            exact (List.mem_erase_of_ne hne).mpr (hvars u (List.mem_toFinset.mp hmem_u))
          obtain ⟨hσl, hσ'⟩ := (unitClause_eval_iff hu σ).mp hσ
          obtain ⟨ρ, hρ, hag⟩ :=
            dpllAllModelsAux_complete fuel (vs.erase l.1) (φ.restrict l.1 l.2)
              (hnd.erase l.1) hlen hvars' σ hσ'
          refine ⟨Function.update ρ l.1 l.2, List.mem_map.mpr ⟨ρ, hρ, rfl⟩, fun u hu => ?_⟩
          by_cases hul : u = l.1
          · subst hul; simp [hσl]
          · rw [Function.update_of_ne hul]
            exact hag u ((List.mem_erase_of_ne hul).mpr hu)
        | none =>
          cases vs with
          | nil =>
            have hfalse : φ.eval (fun _ => false) = true := by
              rw [CNF.eval_congr (σ := fun _ => false) (τ := σ)
                (fun v hv => absurd (hvars v hv) List.not_mem_nil), hσ]
            exact ⟨fun _ => false, by simp [hfalse], fun _ h => by cases h⟩
          | cons v rest =>
            obtain ⟨hv_not_rest, hnd_rest⟩ := List.nodup_cons.mp hnd
            have hlen : rest.length ≤ fuel := by
              simp only [List.length_cons] at hle
              omega
            have hvars_rest : ∀ b u, u ∈ (φ.restrict v b).vars → u ∈ rest := by
              intro b u hu'
              have hsub := CNF.vars_restrict_subset (φ := φ) (v := v) (b := b)
                (List.mem_toFinset.mpr hu')
              obtain ⟨hne, hmem_u⟩ := Finset.mem_erase.mp hsub
              rcases List.mem_cons.mp (hvars u (List.mem_toFinset.mp hmem_u)) with rfl | hrest
              · exact absurd rfl hne
              · exact hrest
            cases hσv : σ v
            · have hσ' : (φ.restrict v false).eval σ = true := by
                rwa [CNF.eval_restrict_of_eq hσv]
              obtain ⟨ρ, hρ, hag⟩ :=
                dpllAllModelsAux_complete fuel rest (φ.restrict v false)
                  hnd_rest hlen (hvars_rest false) σ hσ'
              refine ⟨Function.update ρ v false,
                List.mem_append_right _ (List.mem_map.mpr ⟨ρ, hρ, rfl⟩), fun u hu => ?_⟩
              rcases List.mem_cons.mp hu with rfl | hu'
              · simp [hσv]
              · have huv : u ≠ v := fun heq => hv_not_rest (heq ▸ hu')
                rw [Function.update_of_ne huv]
                exact hag u hu'
            · have hσ' : (φ.restrict v true).eval σ = true := by
                rwa [CNF.eval_restrict_of_eq hσv]
              obtain ⟨ρ, hρ, hag⟩ :=
                dpllAllModelsAux_complete fuel rest (φ.restrict v true)
                  hnd_rest hlen (hvars_rest true) σ hσ'
              refine ⟨Function.update ρ v true,
                List.mem_append_left _ (List.mem_map.mpr ⟨ρ, hρ, rfl⟩), fun u hu => ?_⟩
              rcases List.mem_cons.mp hu with rfl | hu'
              · simp [hσv]
              · have huv : u ≠ v := fun heq => hv_not_rest (heq ▸ hu')
                rw [Function.update_of_ne huv]
                exact hag u hu'

/-- Every model returned by `dpllAllModels` satisfies `φ`. -/
theorem dpllAllModels_sound {vs : List V} {φ : CNF V} {τ : V → Bool}
    (hτ : τ ∈ dpllAllModels vs φ) : φ.eval τ = true :=
  dpllAllModelsAux_sound vs.length vs φ τ hτ

/-- **Completeness of DPLL all-solutions enumeration** (`main.tex:95`): for any duplicate-free
variable list `vs` covering `φ.vars`, an assignment `σ` satisfies `φ` iff `dpllAllModels vs φ`
contains a model agreeing with `σ` on `vs`. -/
theorem dpllAllModels_complete {vs : List V} {φ : CNF V}
    (hnd : vs.Nodup) (hvars : ∀ v ∈ φ.vars, v ∈ vs) (σ : V → Bool) :
    (∃ τ ∈ dpllAllModels vs φ, AgreesOn vs τ σ) ↔ φ.eval σ = true := by
  constructor
  · rintro ⟨τ, hτ, hag⟩
    have hsat := dpllAllModels_sound hτ
    rwa [CNF.eval_congr fun v hv => hag v (hvars v hv)] at hsat
  · exact dpllAllModelsAux_complete vs.length vs φ hnd le_rfl hvars σ

/-- **Exact cross-check equivalence between DPLL and naive recursive backtracking** (`main.tex:95`):
both solvers produce the exact same set of solutions projected onto `vs`. -/
theorem dpllAllModels_equiv_naiveBacktrackAll {vs : List V} {φ : CNF V}
    (hnd : vs.Nodup) (hvars : ∀ v ∈ φ.vars, v ∈ vs) (σ : V → Bool) :
    (∃ τ ∈ dpllAllModels vs φ, AgreesOn vs τ σ) ↔
      (∃ τ ∈ naiveBacktrackAll vs φ, AgreesOn vs τ σ) :=
  (dpllAllModels_complete hnd hvars σ).trans (naiveBacktrackAll_complete hvars σ).symm

/-- Non-degenerate joint-hypothesis witness showing that `dpllAllModels_complete`,
`edusatDPLL_toCNF_isSome_iff`, and `BoolExpr.isNNF_toNNF` are inhabited on a non-trivial
3-variable formula with unit and pure-literal steps. -/
theorem dpll_nonvacuity_witness :
    let e : BoolExpr ℕ :=
      .and (.or (.var 0) (.not (.var 1))) (.and (.var 1) (.or (.var 2) (.var 0)))
    let φ : CNF ℕ := e.toCNF
    (e.toNNF false).IsNNF ∧
      IsPureLiteral φ (2, true) ∧
      φ.Satisfiable ∧
      (edusatDPLL φ).isSome ∧
      ([0, 1, 2] : List ℕ).Nodup ∧
      (∀ v ∈ φ.vars, v ∈ ([0, 1, 2] : List ℕ)) := by
  refine ⟨BoolExpr.isNNF_toNNF _ false, ?_, ?_, ?_, by decide, ?_⟩
  · refine ⟨⟨[(2, true), (0, true)], ?_, by simp⟩, ?_⟩
    · simp [BoolExpr.toCNF, BoolExpr.toCNFAux, BoolExpr.cnfOr]
    · intro c hc
      have hmem : c = [(0, true), (1, false)] ∨ c = [(1, true)] ∨ c = [(2, true), (0, true)] := by
        simpa [BoolExpr.toCNF, BoolExpr.toCNFAux, BoolExpr.cnfOr] using hc
      rcases hmem with rfl | rfl | rfl <;> decide
  · refine ⟨fun _ => true, ?_⟩
    rw [BoolExpr.eval_toCNF]
    simp
  · rw [edusatDPLL_isSome_iff]
    refine ⟨fun _ => true, ?_⟩
    rw [BoolExpr.eval_toCNF]
    simp
  · intro v hv
    have hv' := BoolExpr.mem_vars_of_mem_toCNF_vars hv
    simp only [BoolExpr.vars_and, BoolExpr.vars_or, BoolExpr.vars_not, BoolExpr.vars_var,
      List.mem_append, List.mem_singleton] at hv'
    rcases hv' with (rfl | rfl) | (rfl | rfl | rfl) <;> simp

end AllSolutions

end Papers.arxiv_2308_07890
