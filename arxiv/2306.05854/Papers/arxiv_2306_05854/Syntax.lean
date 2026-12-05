module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amalee Wilson, Andres Noetzli, Andrew
   Reynolds, Byron Cook, Cesare Tinelli, Clark Barrett, "Partitioning Strategies for Distributed
   SMT Solving", arXiv:2306.05854, https://arxiv.org/abs/2306.05854. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.ModelTheory.Semantics

/-!
# Many-Sorted First-Order Logic Modulo Theories and Boolean Abstraction

This module formalizes the many-sorted first-order logic setting of Section 2 (`Preliminaries`,
`main.tex:451-470`) of *Partitioning Strategies for Distributed SMT Solving* (`arXiv:2306.05854`),
together with:

* Signatures `MSSignature` containing a distinguished Boolean sort (`none`), terms `MSTerm`,
  formulas `MSFormula`, atoms `IsAtom` (terms of sort `Bool` containing no proper subterms of
  sort `Bool`), and interpretations `MSInterp` / theories `MSTheory` ($\mathcal{T} = (\Sigma,
  \mathbf{I})$).
* Semantic notions modulo a theory: `Satisfies`, `Satisfiable`, `Unsatisfiable`, `Valid`,
  `Entails`, `Equiv`, and `Equisatisfiable`.
* Direct Boolean-abstraction integration with `Cslib.Logic.PL.Literal`, `Cslib.Logic.PL.Term`
  (cubes), `Cslib.Logic.PL.Clause`, `Cslib.Logic.PL.CNF`, and `Cslib.Logic.PL.DNF`.
* Signature extensions (`MSSignature.addInternal`) with decidable AST-level filtering of internal
  solver symbols (`main.tex:678`).
* Faithful embedding of Mathlib's `FirstOrder.Language` (`Mathlib.ModelTheory`) into `MSSignature`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_05854

open Cslib.Logic.PL

universe u v w r v'

/-- A many-sorted first-order signature with a distinguished built-in Boolean sort (`none` in
`Option Sorts`, corresponding to `Bool` in `main.tex:465`). -/
structure MSSignature where
  /-- The non-Boolean sorts of the signature. -/
  Sorts : Type u
  /-- Function symbols (when the return sort is `some s`) and predicate/Boolean-valued symbols
  (when the return sort is `none`), indexed by input sort profile and return sort. -/
  Funcs : List (Option Sorts) → Option Sorts → Type v

/-- Well-sorted many-sorted first-order terms over signature `S`, free variables `V`, bound
variable sort context `Γ`, and sort `s` (`none` denotes the Boolean sort). -/
inductive MSTerm (S : MSSignature.{u, v}) (V : Option S.Sorts → Type w) :
    List (Option S.Sorts) → Option S.Sorts → Type (max u v w)
  /-- A free variable of sort `s`. -/
  | fvar {Γ : List (Option S.Sorts)} {s : Option S.Sorts} (x : V s) : MSTerm S V Γ s
  /-- A bound variable at de Bruijn index `i` in context `Γ` with sort `s = Γ.get i`. -/
  | bvar {Γ : List (Option S.Sorts)} {s : Option S.Sorts}
      (i : Fin Γ.length) (hs : Γ.get i = s) : MSTerm S V Γ s
  /-- Application of a function or predicate symbol `f` to well-sorted argument terms. -/
  | func {Γ : List (Option S.Sorts)} {args : List (Option S.Sorts)} {ret : Option S.Sorts}
      (f : S.Funcs args ret)
      (ts : ∀ i : Fin args.length, MSTerm S V Γ (args.get i)) : MSTerm S V Γ ret
  /-- Equality between two terms of the same sort `s`. -/
  | eq {Γ : List (Option S.Sorts)} {s : Option S.Sorts}
      (t₁ t₂ : MSTerm S V Γ s) : MSTerm S V Γ none
  /-- Truth constant `⊤` of sort `Bool`. -/
  | verum {Γ : List (Option S.Sorts)} : MSTerm S V Γ none
  /-- Falsity constant `⊥` of sort `Bool`. -/
  | falsum {Γ : List (Option S.Sorts)} : MSTerm S V Γ none
  /-- Boolean negation. -/
  | not {Γ : List (Option S.Sorts)} (φ : MSTerm S V Γ none) : MSTerm S V Γ none
  /-- Boolean conjunction. -/
  | and {Γ : List (Option S.Sorts)} (φ ψ : MSTerm S V Γ none) : MSTerm S V Γ none
  /-- Boolean disjunction. -/
  | or {Γ : List (Option S.Sorts)} (φ ψ : MSTerm S V Γ none) : MSTerm S V Γ none
  /-- Boolean implication. -/
  | imp {Γ : List (Option S.Sorts)} (φ ψ : MSTerm S V Γ none) : MSTerm S V Γ none
  /-- Universal quantification over sort `s`. -/
  | all {Γ : List (Option S.Sorts)} (s : Option S.Sorts)
      (φ : MSTerm S V (s :: Γ) none) : MSTerm S V Γ none
  /-- Existential quantification over sort `s`. -/
  | ex {Γ : List (Option S.Sorts)} (s : Option S.Sorts)
      (φ : MSTerm S V (s :: Γ) none) : MSTerm S V Γ none

/-- A formula is a term of sort `Bool` (`none`) with empty bound-variable context
(`main.tex:468`). -/
abbrev MSFormula (S : MSSignature.{u, v}) (V : Option S.Sorts → Type w) :
    Type (max u v w) :=
  MSTerm S V [] none

namespace MSTerm

variable {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}

/-- Predicate stating that a term has non-Boolean sort and contains no subterms of sort `Bool`. -/
def NoBoolTerm :
    ∀ {Γ : List (Option S.Sorts)} {s : Option S.Sorts}, MSTerm S V Γ s → Prop
  | _, s, .fvar _ => s.isSome = true
  | _, s, .bvar _ _ => s.isSome = true
  | _, s, .func _ ts => s.isSome = true ∧ ∀ i, NoBoolTerm (ts i)
  | _, _, .eq _ _ => False
  | _, _, .verum => False
  | _, _, .falsum => False
  | _, _, .not _ => False
  | _, _, .and _ _ => False
  | _, _, .or _ _ => False
  | _, _, .imp _ _ => False
  | _, _, .all _ _ => False
  | _, _, .ex _ _ => False

/-- An *atom* is a term of sort `Bool` containing no proper subterms of sort `Bool`
(`main.tex:467`). -/
def IsAtom :
    ∀ {Γ : List (Option S.Sorts)} {s : Option S.Sorts}, MSTerm S V Γ s → Prop
  | _, s, .fvar _ => s = none
  | _, s, .bvar _ _ => s = none
  | _, s, .func _ ts => s = none ∧ ∀ i, NoBoolTerm (ts i)
  | _, _, .eq (s := s') t₁ t₂ => s'.isSome = true ∧ NoBoolTerm t₁ ∧ NoBoolTerm t₂
  | _, _, .verum => True
  | _, _, .falsum => True
  | _, _, .not _ => False
  | _, _, .and _ _ => False
  | _, _, .or _ _ => False
  | _, _, .imp _ _ => False
  | _, _, .all _ _ => False
  | _, _, .ex _ _ => False

@[simp] theorem noBoolTerm_fvar {Γ : List (Option S.Sorts)} {s : S.Sorts} (x : V (some s)) :
    NoBoolTerm (.fvar (Γ := Γ) x) := by
  simp [NoBoolTerm]

theorem noBoolTerm_func_iff {Γ : List (Option S.Sorts)} {args : List (Option S.Sorts)}
    {s : S.Sorts} (f : S.Funcs args (some s))
    (ts : ∀ i : Fin args.length, MSTerm S V Γ (args.get i)) :
    NoBoolTerm (.func f ts) ↔ ∀ i, NoBoolTerm (ts i) := by
  simp [NoBoolTerm]

@[simp] theorem isAtom_fvar {Γ : List (Option S.Sorts)} (x : V none) :
    IsAtom (.fvar (Γ := Γ) x) := by
  simp [IsAtom]

@[simp] theorem isAtom_verum {Γ : List (Option S.Sorts)} :
    IsAtom (.verum (S := S) (V := V) (Γ := Γ)) := by
  simp [IsAtom]

@[simp] theorem isAtom_falsum {Γ : List (Option S.Sorts)} :
    IsAtom (.falsum (S := S) (V := V) (Γ := Γ)) := by
  simp [IsAtom]

@[simp] theorem not_isAtom_not {Γ : List (Option S.Sorts)} (φ : MSTerm S V Γ none) :
    ¬ IsAtom φ.not := by
  simp [IsAtom]

@[simp] theorem not_isAtom_and {Γ : List (Option S.Sorts)} (φ ψ : MSTerm S V Γ none) :
    ¬ IsAtom (φ.and ψ) := by
  simp [IsAtom]

@[simp] theorem not_isAtom_or {Γ : List (Option S.Sorts)} (φ ψ : MSTerm S V Γ none) :
    ¬ IsAtom (φ.or ψ) := by
  simp [IsAtom]

@[simp] theorem not_isAtom_imp {Γ : List (Option S.Sorts)} (φ ψ : MSTerm S V Γ none) :
    ¬ IsAtom (φ.imp ψ) := by
  simp [IsAtom]

@[simp] theorem not_isAtom_all {Γ : List (Option S.Sorts)} (s : Option S.Sorts)
    (φ : MSTerm S V (s :: Γ) none) : ¬ IsAtom (.all s φ) := by
  simp [IsAtom]

@[simp] theorem not_isAtom_ex {Γ : List (Option S.Sorts)} (s : Option S.Sorts)
    (φ : MSTerm S V (s :: Γ) none) : ¬ IsAtom (.ex s φ) := by
  simp [IsAtom]

theorem isAtom_func_iff {Γ : List (Option S.Sorts)} {args : List (Option S.Sorts)}
    (f : S.Funcs args none) (ts : ∀ i : Fin args.length, MSTerm S V Γ (args.get i)) :
    IsAtom (.func f ts) ↔ ∀ i, NoBoolTerm (ts i) := by
  simp [IsAtom]

theorem isAtom_eq_iff {Γ : List (Option S.Sorts)} {s : S.Sorts}
    (t₁ t₂ : MSTerm S V Γ (some s)) :
    IsAtom (.eq t₁ t₂) ↔ NoBoolTerm t₁ ∧ NoBoolTerm t₂ := by
  simp [IsAtom]

@[simp] theorem not_isAtom_eq_bool {Γ : List (Option S.Sorts)}
    (φ ψ : MSTerm S V Γ none) : ¬ IsAtom (.eq φ ψ) := by
  simp [IsAtom]

end MSTerm

/-- A bundled many-sorted atomic formula (`main.tex:467`). -/
@[ext] structure MSAtom (S : MSSignature.{u, v}) (V : Option S.Sorts → Type w) where
  /-- The underlying formula of sort `Bool`. -/
  formula : MSFormula S V
  /-- Proof that `formula` contains no proper subterms of sort `Bool`. -/
  isAtom : formula.IsAtom

/-- A literal over many-sorted atoms, reusing `Cslib.Logic.PL.Literal` (`main.tex:467`). -/
abbrev MSLiteral (S : MSSignature.{u, v}) (V : Option S.Sorts → Type w) :=
  Cslib.Logic.PL.Literal (MSAtom S V)

/-- A cube (conjunction of literals) over many-sorted atoms, reusing `Cslib.Logic.PL.Term`
(`main.tex:467`). -/
abbrev MSCube (S : MSSignature.{u, v}) (V : Option S.Sorts → Type w) :=
  Cslib.Logic.PL.Term (MSAtom S V)

/-- A clause (disjunction of literals) over many-sorted atoms, reusing `Cslib.Logic.PL.Clause`
(`main.tex:484`). -/
abbrev MSClause (S : MSSignature.{u, v}) (V : Option S.Sorts → Type w) :=
  Cslib.Logic.PL.Clause (MSAtom S V)

/-- Conjunction of a list of formulas, with empty conjunction `⊤`. -/
def conjFormulas {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w} :
    List (MSFormula S V) → MSFormula S V :=
  List.foldr MSTerm.and MSTerm.verum

/-- Disjunction of a list of formulas, with empty disjunction `⊥`. -/
def disjFormulas {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w} :
    List (MSFormula S V) → MSFormula S V :=
  List.foldr MSTerm.or MSTerm.falsum

@[simp] theorem conjFormulas_nil {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w} :
    conjFormulas ([] : List (MSFormula S V)) = .verum := by
  rfl

@[simp] theorem conjFormulas_cons {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
    (φ : MSFormula S V) (φs : List (MSFormula S V)) :
    conjFormulas (φ :: φs) = φ.and (conjFormulas φs) := by
  rfl

@[simp] theorem disjFormulas_nil {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w} :
    disjFormulas ([] : List (MSFormula S V)) = .falsum := by
  rfl

@[simp] theorem disjFormulas_cons {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
    (φ : MSFormula S V) (φs : List (MSFormula S V)) :
    disjFormulas (φ :: φs) = φ.or (disjFormulas φs) := by
  rfl

/-- Syntactic conversion of a literal (`(a, true)` or `(a, false)`) to a formula (`a` or `¬a`). -/
def litToFormula {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
    (l : MSLiteral S V) : MSFormula S V :=
  if l.2 then l.1.formula else l.1.formula.not

@[simp] theorem litToFormula_true {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
    (a : MSAtom S V) : litToFormula (a, true) = a.formula := by
  rfl

@[simp] theorem litToFormula_false {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
    (a : MSAtom S V) : litToFormula (a, false) = a.formula.not := by
  rfl

/-- Syntactic conversion of a cube (list of literals) to a conjunction formula (`main.tex:467`). -/
def cubeToFormula {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
    (c : MSCube S V) : MSFormula S V :=
  conjFormulas (c.map litToFormula)

@[simp] theorem cubeToFormula_nil {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w} :
    cubeToFormula ([] : MSCube S V) = .verum := by
  rfl

@[simp] theorem cubeToFormula_cons {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
    (l : MSLiteral S V) (c : MSCube S V) :
    cubeToFormula (l :: c) = (litToFormula l).and (cubeToFormula c) := by
  rfl

/-- Syntactic conversion of a clause (list of literals) to a disjunction formula
(`main.tex:484`). -/
def clauseToFormula {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
    (c : MSClause S V) : MSFormula S V :=
  disjFormulas (c.map litToFormula)

/-- Syntactic conversion of a CNF over atoms to a formula. -/
def cnfToFormula {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
    (φ : Cslib.Logic.PL.CNF (MSAtom S V)) : MSFormula S V :=
  conjFormulas (φ.map clauseToFormula)

/-- Syntactic conversion of a DNF over atoms to a formula. -/
def dnfToFormula {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
    (φ : Cslib.Logic.PL.DNF (MSAtom S V)) : MSFormula S V :=
  disjFormulas (φ.map cubeToFormula)

/-- The semantic domain assigned to each sort given a family of non-Boolean domains `dom`:
the Boolean sort `none` is interpreted as `ULift Bool`. -/
@[expose] def sortDomain {Sorts : Type u} (dom : Sorts → Type r) :
    Option Sorts → Type r
  | none => ULift.{r} Bool
  | some s => dom s

/-- A many-sorted `S`-interpretation assigning nonempty carriers to all sorts, functions to all
signature symbols, and values to all free variables (`main.tex:464`). -/
structure MSInterp (S : MSSignature.{u, v}) (V : Option S.Sorts → Type w) where
  /-- Carrier type for each non-Boolean sort. -/
  domain : S.Sorts → Type r
  /-- Nonemptiness of every non-Boolean sort domain. -/
  nonempty : ∀ s, Nonempty (domain s)
  /-- Interpretation of each function/predicate symbol. -/
  interpFunc : ∀ {args : List (Option S.Sorts)} {ret : Option S.Sorts},
    S.Funcs args ret →
    (∀ i : Fin args.length, sortDomain domain (args.get i)) →
    sortDomain domain ret
  /-- Valuation of free variables. -/
  varVal : ∀ {s : Option S.Sorts}, V s → sortDomain domain s

/-- Every sort domain (including the Boolean sort) of an `MSInterp` is nonempty. -/
theorem MSInterp.sortDomain_nonempty {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
    (I : MSInterp.{u, v, w, r} S V) (s : Option S.Sorts) :
    Nonempty (sortDomain I.domain s) := by
  cases s with
  | none => exact ⟨ULift.up false⟩
  | some s => exact I.nonempty s

/-- A many-sorted theory `T = (S, I)` consisting of a signature `S` and a class `models` of
`S`-interpretations (`main.tex:464`). -/
structure MSTheory (S : MSSignature.{u, v}) (V : Option S.Sorts → Type w) where
  /-- The class `𝐈` of interpretations belonging to the theory. -/
  models : Set (MSInterp.{u, v, w, r} S V)

/-- Bound-variable valuation for a context `Γ` over sort domains `dom`. -/
abbrev BoundEnv {Sorts : Type u} (dom : Sorts → Type r) (Γ : List (Option Sorts)) : Type r :=
  ∀ i : Fin Γ.length, sortDomain dom (Γ.get i)

/-- Empty bound-variable environment for context `[]`. -/
@[expose] def BoundEnv.empty {Sorts : Type u} {dom : Sorts → Type r} : BoundEnv dom [] :=
  fun i => Fin.elim0 i

/-- Prepend a bound-variable value `d` of sort `s` to a bound-variable environment. -/
@[expose] def BoundEnv.cons {Sorts : Type u} {dom : Sorts → Type r}
    {Γ : List (Option Sorts)} {s : Option Sorts}
    (d : sortDomain dom s) (env : BoundEnv dom Γ) : BoundEnv dom (s :: Γ) :=
  fun i => Fin.cases (motive := fun j => sortDomain dom ((s :: Γ).get j)) d env i

/-- Tarskian evaluation of a well-sorted term `t` in interpretation `I` under bound environment
`env`. -/
noncomputable def evalTerm {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
    (I : MSInterp.{u, v, w, r} S V) :
    ∀ {Γ : List (Option S.Sorts)} {s : Option S.Sorts},
      BoundEnv I.domain Γ → MSTerm S V Γ s → sortDomain I.domain s
  | _, _, _, .fvar x => I.varVal x
  | _, _, env, .bvar i hs => hs ▸ env i
  | _, _, env, .func f ts => I.interpFunc f (fun i => evalTerm I env (ts i))
  | _, _, env, .eq t₁ t₂ => by
      classical
      exact ULift.up (decide (evalTerm I env t₁ = evalTerm I env t₂))
  | _, _, _, .verum => ULift.up true
  | _, _, _, .falsum => ULift.up false
  | _, _, env, .not φ => ULift.up (!(evalTerm I env φ).down)
  | _, _, env, .and φ ψ => ULift.up ((evalTerm I env φ).down && (evalTerm I env ψ).down)
  | _, _, env, .or φ ψ => ULift.up ((evalTerm I env φ).down || (evalTerm I env ψ).down)
  | _, _, env, .imp φ ψ => ULift.up (!(evalTerm I env φ).down || (evalTerm I env ψ).down)
  | _, _, env, .all s φ => by
      classical
      exact ULift.up
        (decide (∀ d : sortDomain I.domain s, (evalTerm I (BoundEnv.cons d env) φ).down = true))
  | _, _, env, .ex s φ => by
      classical
      exact ULift.up
        (decide (∃ d : sortDomain I.domain s, (evalTerm I (BoundEnv.cons d env) φ).down = true))

/-- Boolean truth value of a formula `φ` in interpretation `I`. -/
noncomputable def evalFormula {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
    (I : MSInterp.{u, v, w, r} S V) (φ : MSFormula S V) : Bool :=
  (evalTerm I BoundEnv.empty φ).down

/-- Satisfaction relation `I ⊨ φ` (`main.tex:469`). -/
def Satisfies {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
    (I : MSInterp.{u, v, w, r} S V) (φ : MSFormula S V) : Prop :=
  evalFormula I φ = true

section Semantics

variable {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
variable {I : MSInterp.{u, v, w, r} S V}

@[simp] theorem evalTerm_fvar {Γ : List (Option S.Sorts)} {s : Option S.Sorts}
    (env : BoundEnv I.domain Γ) (x : V s) :
    evalTerm I env (.fvar x) = I.varVal x := by
  rfl

@[simp] theorem evalTerm_func {Γ : List (Option S.Sorts)} {args : List (Option S.Sorts)}
    {ret : Option S.Sorts} (env : BoundEnv I.domain Γ) (f : S.Funcs args ret)
    (ts : ∀ i : Fin args.length, MSTerm S V Γ (args.get i)) :
    evalTerm I env (.func f ts) = I.interpFunc f (fun i => evalTerm I env (ts i)) := by
  rfl

@[simp] theorem satisfies_verum : Satisfies I (.verum : MSFormula S V) := by
  rfl

@[simp] theorem not_satisfies_falsum : ¬ Satisfies I (.falsum : MSFormula S V) := by
  simp [Satisfies, evalFormula, evalTerm]

@[simp] theorem satisfies_not {φ : MSFormula S V} :
    Satisfies I φ.not ↔ ¬ Satisfies I φ := by
  simp [Satisfies, evalFormula, evalTerm]

@[simp] theorem satisfies_and {φ ψ : MSFormula S V} :
    Satisfies I (φ.and ψ) ↔ Satisfies I φ ∧ Satisfies I ψ := by
  simp [Satisfies, evalFormula, evalTerm]

@[simp] theorem satisfies_or {φ ψ : MSFormula S V} :
    Satisfies I (φ.or ψ) ↔ Satisfies I φ ∨ Satisfies I ψ := by
  simp [Satisfies, evalFormula, evalTerm]

@[simp] theorem satisfies_imp {φ ψ : MSFormula S V} :
    Satisfies I (φ.imp ψ) ↔ (Satisfies I φ → Satisfies I ψ) := by
  simp only [Satisfies, evalFormula, evalTerm, Bool.or_eq_true, Bool.not_eq_true']
  cases (evalTerm I BoundEnv.empty φ).down <;> simp

@[simp] theorem satisfies_fvar {x : V none} :
    Satisfies I (.fvar x) ↔ (I.varVal x).down = true := by
  rfl

@[simp] theorem satisfies_func {args : List (Option S.Sorts)} (f : S.Funcs args none)
    (ts : ∀ i : Fin args.length, MSTerm S V [] (args.get i)) :
    Satisfies I (.func f ts) ↔
      (I.interpFunc f (fun i => evalTerm I BoundEnv.empty (ts i))).down = true := by
  rfl

@[simp] theorem satisfies_eq {s : Option S.Sorts} {t₁ t₂ : MSTerm S V [] s} :
    Satisfies I (.eq t₁ t₂) ↔
      evalTerm I BoundEnv.empty t₁ = evalTerm I BoundEnv.empty t₂ := by
  classical
  simp [Satisfies, evalFormula, evalTerm]

theorem satisfies_all {s : Option S.Sorts} {φ : MSTerm S V [s] none} :
    Satisfies I (.all s φ) ↔
      ∀ d : sortDomain I.domain s,
        (evalTerm I (BoundEnv.cons d BoundEnv.empty) φ).down = true := by
  classical
  simp [Satisfies, evalFormula, evalTerm]

theorem satisfies_ex {s : Option S.Sorts} {φ : MSTerm S V [s] none} :
    Satisfies I (.ex s φ) ↔
      ∃ d : sortDomain I.domain s,
        (evalTerm I (BoundEnv.cons d BoundEnv.empty) φ).down = true := by
  classical
  simp [Satisfies, evalFormula, evalTerm]

theorem satisfies_conjFormulas {φs : List (MSFormula S V)} :
    Satisfies I (conjFormulas φs) ↔ ∀ φ ∈ φs, Satisfies I φ := by
  induction φs with
  | nil => simp
  | cons φ φs ih => simp [ih]

theorem satisfies_disjFormulas {φs : List (MSFormula S V)} :
    Satisfies I (disjFormulas φs) ↔ ∃ φ ∈ φs, Satisfies I φ := by
  induction φs with
  | nil => simp
  | cons φ φs ih => simp [ih]

/-- Boolean abstraction valuation induced by a `Σ`-interpretation `I` on atoms (`main.tex:483`). -/
noncomputable def boolAbstraction (I : MSInterp.{u, v, w, r} S V) (a : MSAtom S V) : Bool :=
  evalFormula I a.formula

theorem boolAbstraction_eq_true_iff {a : MSAtom S V} :
    boolAbstraction I a = true ↔ Satisfies I a.formula := by
  rfl

theorem satisfies_litToFormula {l : MSLiteral S V} :
    Satisfies I (litToFormula l) ↔ Literal.eval (boolAbstraction I) l = true := by
  rcases l with ⟨a, b⟩
  cases b
  · simp [litToFormula, Literal.eval, boolAbstraction, Satisfies, evalFormula, evalTerm]
  · simp [litToFormula, Literal.eval, boolAbstraction, Satisfies]

theorem satisfies_cubeToFormula {c : MSCube S V} :
    Satisfies I (cubeToFormula c) ↔ Term.eval (boolAbstraction I) c = true := by
  rw [cubeToFormula, satisfies_conjFormulas, Term.eval_eq_true_iff]
  constructor
  · intro h l hl
    have hsat : Satisfies I (litToFormula l) := h (litToFormula l) (List.mem_map_of_mem hl)
    have hev := (satisfies_litToFormula (I := I)).mp hsat
    exact (Literal.eval_eq_true_iff (boolAbstraction I) l).mp hev
  · intro h φ hφ
    rcases List.mem_map.mp hφ with ⟨l, hl, rfl⟩
    exact (satisfies_litToFormula (I := I)).mpr
      ((Literal.eval_eq_true_iff (boolAbstraction I) l).mpr (h l hl))

theorem satisfies_clauseToFormula {c : MSClause S V} :
    Satisfies I (clauseToFormula c) ↔ Clause.eval (boolAbstraction I) c = true := by
  rw [clauseToFormula, satisfies_disjFormulas, Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨φ, hφ, hsat⟩
    rcases List.mem_map.mp hφ with ⟨l, hl, rfl⟩
    exact ⟨l, hl, (Literal.eval_eq_true_iff (boolAbstraction I) l).mp
      ((satisfies_litToFormula (I := I)).mp hsat)⟩
  · rintro ⟨l, hl, hval⟩
    exact ⟨litToFormula l, List.mem_map_of_mem hl,
      (satisfies_litToFormula (I := I)).mpr
        ((Literal.eval_eq_true_iff (boolAbstraction I) l).mpr hval)⟩

/-- Negating a cube formula agrees with evaluating its De Morgan negated clause via
`Cslib.Logic.PL.Term.eval_negate`. -/
theorem satisfies_not_cubeToFormula {c : MSCube S V} :
    Satisfies I (cubeToFormula c).not ↔
      Satisfies I (clauseToFormula c.negate) := by
  rw [satisfies_not, satisfies_cubeToFormula, satisfies_clauseToFormula, Term.eval_negate]
  cases Term.eval (boolAbstraction I) c <;> simp

theorem satisfies_cnfToFormula {φ : Cslib.Logic.PL.CNF (MSAtom S V)} :
    Satisfies I (cnfToFormula φ) ↔ CNF.eval (boolAbstraction I) φ = true := by
  rw [cnfToFormula, satisfies_conjFormulas, CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    exact (satisfies_clauseToFormula (I := I)).mp (h _ (List.mem_map_of_mem hc))
  · intro h ψ hψ
    rcases List.mem_map.mp hψ with ⟨c, hc, rfl⟩
    exact (satisfies_clauseToFormula (I := I)).mpr (h c hc)

theorem satisfies_dnfToFormula {φ : Cslib.Logic.PL.DNF (MSAtom S V)} :
    Satisfies I (dnfToFormula φ) ↔ DNF.eval (boolAbstraction I) φ = true := by
  rw [dnfToFormula, satisfies_disjFormulas, DNF.eval_eq_true_iff]
  constructor
  · rintro ⟨ψ, hψ, hsat⟩
    rcases List.mem_map.mp hψ with ⟨c, hc, rfl⟩
    exact ⟨c, hc, (satisfies_cubeToFormula (I := I)).mp hsat⟩
  · rintro ⟨c, hc, hev⟩
    exact ⟨cubeToFormula c, List.mem_map_of_mem hc,
      (satisfies_cubeToFormula (I := I)).mpr hev⟩

end Semantics

section TheoryRelations

variable {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
variable (T : MSTheory.{u, v, w, r} S V)

/-- A formula is satisfiable modulo `T` if some interpretation in `T.models` satisfies it
(`main.tex:469`). -/
def Satisfiable (φ : MSFormula S V) : Prop :=
  ∃ I ∈ T.models, Satisfies I φ

/-- A formula is unsatisfiable modulo `T` if no interpretation in `T.models` satisfies it
(`main.tex:469`). -/
def Unsatisfiable (φ : MSFormula S V) : Prop :=
  ∀ I ∈ T.models, ¬ Satisfies I φ

/-- A formula is valid modulo `T` if its negation is unsatisfiable (`main.tex:470`). -/
def Valid (φ : MSFormula S V) : Prop :=
  Unsatisfiable T φ.not

/-- Entailment modulo `T`: every `T`-model of `φ` satisfies `ψ` (`main.tex:466`). -/
def Entails (φ ψ : MSFormula S V) : Prop :=
  ∀ I ∈ T.models, Satisfies I φ → Satisfies I ψ

/-- Equivalence modulo `T` (`main.tex:467`). -/
def Equiv (φ ψ : MSFormula S V) : Prop :=
  ∀ I ∈ T.models, Satisfies I φ ↔ Satisfies I ψ

/-- Equisatisfiability modulo `T` (`main.tex:497`). -/
def Equisatisfiable (φ ψ : MSFormula S V) : Prop :=
  Satisfiable T φ ↔ Satisfiable T ψ

theorem satisfiable_iff {φ : MSFormula S V} :
    Satisfiable T φ ↔ ∃ I ∈ T.models, Satisfies I φ := by
  rfl

theorem unsatisfiable_iff {φ : MSFormula S V} :
    Unsatisfiable T φ ↔ ∀ I ∈ T.models, ¬ Satisfies I φ := by
  rfl

theorem entails_iff {φ ψ : MSFormula S V} :
    Entails T φ ψ ↔ ∀ I ∈ T.models, Satisfies I φ → Satisfies I ψ := by
  rfl

theorem equiv_iff {φ ψ : MSFormula S V} :
    Equiv T φ ψ ↔ ∀ I ∈ T.models, Satisfies I φ ↔ Satisfies I ψ := by
  rfl

theorem equisatisfiable_iff {φ ψ : MSFormula S V} :
    Equisatisfiable T φ ψ ↔ (Satisfiable T φ ↔ Satisfiable T ψ) := by
  rfl

theorem unsatisfiable_iff_not_satisfiable {φ : MSFormula S V} :
    Unsatisfiable T φ ↔ ¬ Satisfiable T φ := by
  simp [Unsatisfiable, Satisfiable]

theorem valid_iff {φ : MSFormula S V} :
    Valid T φ ↔ ∀ I ∈ T.models, Satisfies I φ := by
  simp [Valid, Unsatisfiable]

theorem equiv_refl (φ : MSFormula S V) : Equiv T φ φ := by
  intro _ _
  rfl

theorem equiv_symm {φ ψ : MSFormula S V} (h : Equiv T φ ψ) : Equiv T ψ φ :=
  fun I hI => (h I hI).symm

theorem equiv_trans {φ ψ χ : MSFormula S V} (h₁ : Equiv T φ ψ) (h₂ : Equiv T ψ χ) :
    Equiv T φ χ :=
  fun I hI => (h₁ I hI).trans (h₂ I hI)

theorem equiv_imp_equisatisfiable {φ ψ : MSFormula S V} (h : Equiv T φ ψ) :
    Equisatisfiable T φ ψ := by
  constructor <;> rintro ⟨I, hI, hsat⟩
  · exact ⟨I, hI, (h I hI).mp hsat⟩
  · exact ⟨I, hI, (h I hI).mpr hsat⟩

theorem equisatisfiable_unsatisfiable_iff {φ ψ : MSFormula S V} (h : Equisatisfiable T φ ψ) :
    Unsatisfiable T φ ↔ Unsatisfiable T ψ := by
  rw [unsatisfiable_iff_not_satisfiable, unsatisfiable_iff_not_satisfiable]
  exact not_congr h

/-- Adding a `T`-valid lemma or conflict clause preserves equivalence modulo `T`
(`main.tex:484-485`). -/
theorem and_valid_equiv {φ lem : MSFormula S V} (hlem : Valid T lem) :
    Equiv T (φ.and lem) φ := by
  intro I hI
  rw [satisfies_and]
  exact ⟨And.left, fun h => ⟨h, (valid_iff T).mp hlem I hI⟩⟩

/-- Adding a list of `T`-valid lemmas preserves equivalence modulo `T` (`main.tex:485`). -/
theorem and_valid_list_equiv {φ : MSFormula S V} {lems : List (MSFormula S V)}
    (hlems : ∀ lem ∈ lems, Valid T lem) :
    Equiv T (φ.and (conjFormulas lems)) φ := by
  intro I hI
  rw [satisfies_and, satisfies_conjFormulas]
  exact ⟨And.left, fun h => ⟨h, fun lem hmem => (valid_iff T).mp (hlems lem hmem) I hI⟩⟩

end TheoryRelations

/-! ### Signature Extensions and Filtering of Internal Solver Symbols (`main.tex:678`) -/

section SignatureExtension

/-- Extending a signature `S` with internal solver function/predicate symbols `IntFuncs`
(such as fresh Skolems or internal definitions, `main.tex:678`). -/
abbrev MSSignature.addInternal (S : MSSignature.{u, v})
    (IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v') :
    MSSignature.{u, max v v'} where
  Sorts := S.Sorts
  Funcs args ret := S.Funcs args ret ⊕ IntFuncs args ret

/-- Embed a term of the original signature `S` into the extended solver signature
`S.addInternal IntFuncs`. -/
def embedTerm {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w} :
    ∀ {Γ : List (Option S.Sorts)} {s : Option S.Sorts},
      MSTerm S V Γ s → MSTerm (S.addInternal IntFuncs) V Γ s
  | _, _, .fvar x => MSTerm.fvar x
  | _, _, .bvar i hs => MSTerm.bvar i hs
  | _, _, .func f ts => MSTerm.func (Sum.inl f) (fun i => embedTerm (ts i))
  | _, _, .eq t₁ t₂ => MSTerm.eq (embedTerm t₁) (embedTerm t₂)
  | _, _, .verum => MSTerm.verum
  | _, _, .falsum => MSTerm.falsum
  | _, _, .not φ => MSTerm.not (embedTerm φ)
  | _, _, .and φ ψ => MSTerm.and (embedTerm φ) (embedTerm ψ)
  | _, _, .or φ ψ => MSTerm.or (embedTerm φ) (embedTerm ψ)
  | _, _, .imp φ ψ => MSTerm.imp (embedTerm φ) (embedTerm ψ)
  | _, _, .all s φ => MSTerm.all s (embedTerm φ)
  | _, _, .ex s φ => MSTerm.ex s (embedTerm φ)

/-- Predicate stating that an extended-signature term uses only symbols from the original
signature `S` (no internal solver symbols, `main.tex:678`). -/
def UsesOnlyOriginal {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w} :
    ∀ {Γ : List (Option S.Sorts)} {s : Option S.Sorts},
      MSTerm (S.addInternal IntFuncs) V Γ s → Prop
  | _, _, .fvar _ => True
  | _, _, .bvar _ _ => True
  | _, _, .func (Sum.inl _) ts => ∀ i, UsesOnlyOriginal (ts i)
  | _, _, .func (Sum.inr _) _ => False
  | _, _, .eq t₁ t₂ => UsesOnlyOriginal t₁ ∧ UsesOnlyOriginal t₂
  | _, _, .verum => True
  | _, _, .falsum => True
  | _, _, .not φ => UsesOnlyOriginal φ
  | _, _, .and φ ψ => UsesOnlyOriginal φ ∧ UsesOnlyOriginal ψ
  | _, _, .or φ ψ => UsesOnlyOriginal φ ∧ UsesOnlyOriginal ψ
  | _, _, .imp φ ψ => UsesOnlyOriginal φ ∧ UsesOnlyOriginal ψ
  | _, _, .all _ φ => UsesOnlyOriginal φ
  | _, _, .ex _ φ => UsesOnlyOriginal φ

/-- Sequence a finite dependent family of `Option` values into an `Option` of a family. -/
private def optionPi : ∀ {n : ℕ} {α : Fin n → Type*},
    (∀ i : Fin n, Option (α i)) → Option (∀ i : Fin n, α i)
  | 0, _, _ => some (fun i => Fin.elim0 i)
  | k + 1, α, f =>
      match optionPi (α := fun i : Fin k => α i.castSucc) (fun i => f i.castSucc),
          f (Fin.last k) with
      | some prev, some last => some (Fin.snoc (α := α) prev last)
      | _, _ => none

private theorem optionPi_eq_some {n : ℕ} {α : Fin n → Type*}
    {f : ∀ i : Fin n, Option (α i)} {g : ∀ i : Fin n, α i}
    (h : optionPi f = some g) : ∀ i : Fin n, f i = some (g i) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
      simp only [optionPi] at h
      cases hprev : optionPi (α := fun i : Fin k => α i.castSucc) (fun i => f i.castSucc) with
      | none => rw [hprev] at h; cases h
      | some prev =>
          rw [hprev] at h
          cases hlast : f (Fin.last k) with
          | none => rw [hlast] at h; cases h
          | some last =>
              rw [hlast] at h
              simp only [Option.some.injEq] at h
              subst h
              intro i
              refine Fin.lastCases ?_ ?_ i
              · simpa [Fin.snoc_last] using hlast
              · intro j
                simpa [Fin.snoc_castSucc] using ih hprev j

private theorem optionPi_some {n : ℕ} {α : Fin n → Type*} (g : ∀ i : Fin n, α i) :
    optionPi (fun i => some (g i)) = some g := by
  induction n with
  | zero =>
      simp only [optionPi, Option.some.injEq]
      funext i
      exact Fin.elim0 i
  | succ k ih =>
      simp only [optionPi, ih (fun i => g i.castSucc), Option.some.injEq]
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc_last]
      · intro j; simp [Fin.snoc_castSucc]

private theorem optionPi_none_of_mem {n : ℕ} {α : Fin n → Type*}
    {f : ∀ i : Fin n, Option (α i)} (i : Fin n) (hi : f i = none) :
    optionPi f = none := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      simp only [optionPi]
      refine Fin.lastCases ?_ ?_ i hi
      · intro hlast
        cases optionPi (α := fun j : Fin k => α j.castSucc) (fun j => f j.castSucc) <;>
          simp [hlast]
      · intro j hj
        rw [ih j hj]

/-- Computably attempt to restrict a term of `S.addInternal IntFuncs` back to the original
signature `S`, returning `none` if any internal solver symbol appears (`main.tex:678`). -/
def tryRestrictTerm {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w} :
    ∀ {Γ : List (Option S.Sorts)} {s : Option S.Sorts},
      MSTerm (S.addInternal IntFuncs) V Γ s → Option (MSTerm S V Γ s)
  | _, _, .fvar x => some (MSTerm.fvar x)
  | _, _, .bvar i hs => some (MSTerm.bvar i hs)
  | _, _, .func (Sum.inl f) ts =>
      (optionPi (fun i => tryRestrictTerm (ts i))).map (MSTerm.func f)
  | _, _, .func (Sum.inr _) _ => none
  | _, _, .eq t₁ t₂ =>
      match tryRestrictTerm t₁, tryRestrictTerm t₂ with
      | some u₁, some u₂ => some (MSTerm.eq u₁ u₂)
      | _, _ => none
  | _, _, .verum => some MSTerm.verum
  | _, _, .falsum => some MSTerm.falsum
  | _, _, .not φ => (tryRestrictTerm φ).map MSTerm.not
  | _, _, .and φ ψ =>
      match tryRestrictTerm φ, tryRestrictTerm ψ with
      | some u₁, some u₂ => some (MSTerm.and u₁ u₂)
      | _, _ => none
  | _, _, .or φ ψ =>
      match tryRestrictTerm φ, tryRestrictTerm ψ with
      | some u₁, some u₂ => some (MSTerm.or u₁ u₂)
      | _, _ => none
  | _, _, .imp φ ψ =>
      match tryRestrictTerm φ, tryRestrictTerm ψ with
      | some u₁, some u₂ => some (MSTerm.imp u₁ u₂)
      | _, _ => none
  | _, _, .all s φ => (tryRestrictTerm φ).map (fun u => MSTerm.all s u)
  | _, _, .ex s φ => (tryRestrictTerm φ).map (fun u => MSTerm.ex s u)

theorem usesOnlyOriginal_embedTerm {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w} {Γ : List (Option S.Sorts)} {s : Option S.Sorts}
    (t : MSTerm S V Γ s) : UsesOnlyOriginal (embedTerm (IntFuncs := IntFuncs) t) := by
  induction t with
  | fvar _ => simp [embedTerm, UsesOnlyOriginal]
  | bvar _ _ => simp [embedTerm, UsesOnlyOriginal]
  | func f ts ih =>
      simp only [embedTerm, UsesOnlyOriginal]
      exact fun i => ih i
  | eq t₁ t₂ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | verum => simp [embedTerm, UsesOnlyOriginal]
  | falsum => simp [embedTerm, UsesOnlyOriginal]
  | not φ ih => exact ih
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | or φ ψ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | imp φ ψ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | all s φ ih => exact ih
  | ex s φ ih => exact ih

theorem noBoolTerm_of_embed {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w} {Γ : List (Option S.Sorts)} {s : Option S.Sorts}
    {t : MSTerm S V Γ s}
    (h : MSTerm.NoBoolTerm (embedTerm (IntFuncs := IntFuncs) t)) :
    MSTerm.NoBoolTerm t := by
  induction t with
  | fvar _ => exact h
  | bvar _ _ => exact h
  | func f ts ih => exact ⟨h.1, fun i => ih i (h.2 i)⟩
  | eq _ _ => exact h
  | verum => exact h
  | falsum => exact h
  | not _ => exact h
  | and _ _ => exact h
  | or _ _ => exact h
  | imp _ _ => exact h
  | all _ _ => exact h
  | ex _ _ => exact h

theorem isAtom_of_embed {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w} {Γ : List (Option S.Sorts)} {s : Option S.Sorts}
    {φ : MSTerm S V Γ s}
    (h : MSTerm.IsAtom (embedTerm (IntFuncs := IntFuncs) φ)) :
    MSTerm.IsAtom φ := by
  cases φ with
  | fvar _ => exact h
  | bvar _ _ => exact h
  | func f ts => exact ⟨h.1, fun i => noBoolTerm_of_embed (h.2 i)⟩
  | eq t₁ t₂ => exact ⟨h.1, noBoolTerm_of_embed h.2.1, noBoolTerm_of_embed h.2.2⟩
  | verum => exact h
  | falsum => exact h
  | not _ => exact h
  | and _ _ => exact h
  | or _ _ => exact h
  | imp _ _ => exact h
  | all _ _ => exact h
  | ex _ _ => exact h

theorem noBoolTerm_embedTerm {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w} {Γ : List (Option S.Sorts)} {s : Option S.Sorts}
    {t : MSTerm S V Γ s} (h : MSTerm.NoBoolTerm t) :
    MSTerm.NoBoolTerm (embedTerm (IntFuncs := IntFuncs) t) := by
  induction t with
  | fvar _ => exact h
  | bvar _ _ => exact h
  | func f ts ih => exact ⟨h.1, fun i => ih i (h.2 i)⟩
  | eq _ _ => exact h
  | verum => exact h
  | falsum => exact h
  | not _ => exact h
  | and _ _ => exact h
  | or _ _ => exact h
  | imp _ _ => exact h
  | all _ _ => exact h
  | ex _ _ => exact h

theorem isAtom_embedTerm {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w} {Γ : List (Option S.Sorts)} {s : Option S.Sorts}
    {φ : MSTerm S V Γ s} (h : MSTerm.IsAtom φ) :
    MSTerm.IsAtom (embedTerm (IntFuncs := IntFuncs) φ) := by
  cases φ with
  | fvar _ => exact h
  | bvar _ _ => exact h
  | func f ts => exact ⟨h.1, fun i => noBoolTerm_embedTerm (h.2 i)⟩
  | eq t₁ t₂ => exact ⟨h.1, noBoolTerm_embedTerm h.2.1, noBoolTerm_embedTerm h.2.2⟩
  | verum => exact h
  | falsum => exact h
  | not _ => exact h
  | and _ _ => exact h
  | or _ _ => exact h
  | imp _ _ => exact h
  | all _ _ => exact h
  | ex _ _ => exact h

/-- Embed an original-signature atom into `S.addInternal IntFuncs`. -/
def embedAtom {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w} (a : MSAtom S V) : MSAtom (S.addInternal IntFuncs) V where
  formula := embedTerm a.formula
  isAtom := isAtom_embedTerm a.isAtom

/-- Restricting an embedded original-signature term always recovers the original term
(`main.tex:678`). -/
theorem tryRestrictTerm_embedTerm {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w} {Γ : List (Option S.Sorts)} {s : Option S.Sorts}
    (t : MSTerm S V Γ s) :
    tryRestrictTerm (embedTerm (IntFuncs := IntFuncs) t) = some t := by
  induction t with
  | fvar _ => rfl
  | bvar _ _ => rfl
  | func f ts ih =>
      simp only [embedTerm, tryRestrictTerm, ih, optionPi_some, Option.map_some]
  | eq t₁ t₂ ih₁ ih₂ => simp only [embedTerm, tryRestrictTerm, ih₁, ih₂]
  | verum => rfl
  | falsum => rfl
  | not φ ih => simp only [embedTerm, tryRestrictTerm, ih, Option.map_some]
  | and φ ψ ih₁ ih₂ => simp only [embedTerm, tryRestrictTerm, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp only [embedTerm, tryRestrictTerm, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp only [embedTerm, tryRestrictTerm, ih₁, ih₂]
  | all s φ ih => simp only [embedTerm, tryRestrictTerm, ih, Option.map_some]
  | ex s φ ih => simp only [embedTerm, tryRestrictTerm, ih, Option.map_some]

/-- Applying an internal solver symbol always causes `tryRestrictTerm` to return `none`. -/
@[simp] theorem tryRestrictTerm_func_inr {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w} {Γ : List (Option S.Sorts)}
    {args : List (Option S.Sorts)} {ret : Option S.Sorts}
    (f : IntFuncs args ret)
    (ts : ∀ i : Fin args.length, MSTerm (S.addInternal IntFuncs) V Γ (args.get i)) :
    tryRestrictTerm (S := S) (IntFuncs := IntFuncs) (MSTerm.func (Sum.inr f) ts) = none := by
  rfl

/-- If any argument of an original-signature symbol fails restriction, the whole application
fails restriction. -/
theorem tryRestrictTerm_func_inl_none_of_arg {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w} {Γ : List (Option S.Sorts)}
    {args : List (Option S.Sorts)} {ret : Option S.Sorts}
    (f : S.Funcs args ret)
    (ts : ∀ i : Fin args.length, MSTerm (S.addInternal IntFuncs) V Γ (args.get i))
    (i : Fin args.length) (hi : tryRestrictTerm (ts i) = none) :
    tryRestrictTerm (S := S) (IntFuncs := IntFuncs) (MSTerm.func (Sum.inl f) ts) = none := by
  have hpi : optionPi (fun j => tryRestrictTerm (ts j)) = none :=
    optionPi_none_of_mem (f := fun j => tryRestrictTerm (ts j)) i hi
  simp only [tryRestrictTerm, hpi, Option.map_none]

/-- Restrict an extended-signature interpretation back to the original signature `S`. -/
abbrev MSInterp.reduct {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w}
    (I : MSInterp.{u, max v v', w, r} (S.addInternal IntFuncs) V) :
    MSInterp.{u, v, w, r} S V where
  domain := I.domain
  nonempty := I.nonempty
  interpFunc f xs := I.interpFunc (Sum.inl f) xs
  varVal x := I.varVal x

theorem evalTerm_embedTerm {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w}
    (I : MSInterp.{u, max v v', w, r} (S.addInternal IntFuncs) V)
    {Γ : List (Option S.Sorts)} {s : Option S.Sorts}
    (env : BoundEnv I.domain Γ) (t : MSTerm S V Γ s) :
    evalTerm I env (embedTerm (IntFuncs := IntFuncs) t) = evalTerm I.reduct env t := by
  induction t with
  | fvar _ => rfl
  | bvar _ _ => rfl
  | func f ts ih =>
      simp only [embedTerm, evalTerm]
      congr 1
      funext i
      exact ih i env
  | eq t₁ t₂ ih₁ ih₂ =>
      simp only [embedTerm, evalTerm]
      rw [ih₁ env, ih₂ env]
  | verum => rfl
  | falsum => rfl
  | not φ ih =>
      simp only [embedTerm, evalTerm]
      rw [ih env]
  | and φ ψ ih₁ ih₂ =>
      simp only [embedTerm, evalTerm]
      rw [ih₁ env, ih₂ env]
  | or φ ψ ih₁ ih₂ =>
      simp only [embedTerm, evalTerm]
      rw [ih₁ env, ih₂ env]
  | imp φ ψ ih₁ ih₂ =>
      simp only [embedTerm, evalTerm]
      rw [ih₁ env, ih₂ env]
  | all s φ ih =>
      simp only [embedTerm, evalTerm]
      congr 2
      exact propext
        ⟨fun h d => by rw [← ih (BoundEnv.cons d env)]; exact h d,
         fun h d => by rw [ih (BoundEnv.cons d env)]; exact h d⟩
  | ex s φ ih =>
      simp only [embedTerm, evalTerm]
      congr 2
      exact propext
        ⟨fun ⟨d, hd⟩ => ⟨d, by rw [← ih (BoundEnv.cons d env)]; exact hd⟩,
         fun ⟨d, hd⟩ => ⟨d, by rw [ih (BoundEnv.cons d env)]; exact hd⟩⟩

/-- Embedding a formula from `S` into `S.addInternal IntFuncs` preserves satisfaction under the
reduct interpretation (`main.tex:678`). -/
theorem satisfies_embedFormula {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w}
    (I : MSInterp.{u, max v v', w, r} (S.addInternal IntFuncs) V)
    (φ : MSFormula S V) :
    Satisfies I (embedTerm (IntFuncs := IntFuncs) φ) ↔ Satisfies I.reduct φ := by
  simp only [Satisfies, evalFormula, evalTerm_embedTerm]

/-- Whenever `tryRestrictTerm` succeeds with `some u`, `u` embeds back to the original term `t`. -/
theorem embedTerm_of_tryRestrictTerm {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w} :
    ∀ {Γ : List (Option S.Sorts)} {s : Option S.Sorts}
      (t : MSTerm (S.addInternal IntFuncs) V Γ s) (u : MSTerm S V Γ s),
      tryRestrictTerm t = some u → embedTerm u = t
  | _, _, .fvar x, u, h => by
      simp only [tryRestrictTerm, Option.some.injEq] at h
      subst h; rfl
  | _, _, .bvar i hs, u, h => by
      simp only [tryRestrictTerm, Option.some.injEq] at h
      subst h; rfl
  | _, _, .func (Sum.inr _) _, _, h => by simp [tryRestrictTerm] at h
  | _, _, .func (Sum.inl f₀) ts, u, h => by
      simp only [tryRestrictTerm, Option.map_eq_some_iff] at h
      rcases h with ⟨ts', hpi, rfl⟩
      simp only [embedTerm]
      congr 1
      funext i
      exact embedTerm_of_tryRestrictTerm (ts i) (ts' i) (optionPi_eq_some hpi i)
  | _, _, .eq t₁ t₂, u, h => by
      simp only [tryRestrictTerm] at h
      cases h₁ : tryRestrictTerm t₁ with
      | none => rw [h₁] at h; cases h
      | some u₁ =>
          rw [h₁] at h
          cases h₂ : tryRestrictTerm t₂ with
          | none => rw [h₂] at h; cases h
          | some u₂ =>
              rw [h₂] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [embedTerm,
                embedTerm_of_tryRestrictTerm t₁ u₁ h₁,
                embedTerm_of_tryRestrictTerm t₂ u₂ h₂]
  | _, _, .verum, u, h => by
      simp only [tryRestrictTerm, Option.some.injEq] at h; subst h; rfl
  | _, _, .falsum, u, h => by
      simp only [tryRestrictTerm, Option.some.injEq] at h; subst h; rfl
  | _, _, .not φ, u, h => by
      simp only [tryRestrictTerm, Option.map_eq_some_iff] at h
      rcases h with ⟨u', hu', rfl⟩
      simp only [embedTerm, embedTerm_of_tryRestrictTerm φ u' hu']
  | _, _, .and φ ψ, u, h => by
      simp only [tryRestrictTerm] at h
      cases h₁ : tryRestrictTerm φ with
      | none => rw [h₁] at h; cases h
      | some u₁ =>
          rw [h₁] at h
          cases h₂ : tryRestrictTerm ψ with
          | none => rw [h₂] at h; cases h
          | some u₂ =>
              rw [h₂] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [embedTerm,
                embedTerm_of_tryRestrictTerm φ u₁ h₁,
                embedTerm_of_tryRestrictTerm ψ u₂ h₂]
  | _, _, .or φ ψ, u, h => by
      simp only [tryRestrictTerm] at h
      cases h₁ : tryRestrictTerm φ with
      | none => rw [h₁] at h; cases h
      | some u₁ =>
          rw [h₁] at h
          cases h₂ : tryRestrictTerm ψ with
          | none => rw [h₂] at h; cases h
          | some u₂ =>
              rw [h₂] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [embedTerm,
                embedTerm_of_tryRestrictTerm φ u₁ h₁,
                embedTerm_of_tryRestrictTerm ψ u₂ h₂]
  | _, _, .imp φ ψ, u, h => by
      simp only [tryRestrictTerm] at h
      cases h₁ : tryRestrictTerm φ with
      | none => rw [h₁] at h; cases h
      | some u₁ =>
          rw [h₁] at h
          cases h₂ : tryRestrictTerm ψ with
          | none => rw [h₂] at h; cases h
          | some u₂ =>
              rw [h₂] at h
              simp only [Option.some.injEq] at h
              subst h
              simp only [embedTerm,
                embedTerm_of_tryRestrictTerm φ u₁ h₁,
                embedTerm_of_tryRestrictTerm ψ u₂ h₂]
  | _, _, .all s φ, u, h => by
      simp only [tryRestrictTerm, Option.map_eq_some_iff] at h
      rcases h with ⟨u', hu', rfl⟩
      simp only [embedTerm, embedTerm_of_tryRestrictTerm φ u' hu']
  | _, _, .ex s φ, u, h => by
      simp only [tryRestrictTerm, Option.map_eq_some_iff] at h
      rcases h with ⟨u', hu', rfl⟩
      simp only [embedTerm, embedTerm_of_tryRestrictTerm φ u' hu']

/-- Restrict an extended-signature atom to an original-signature atom if it uses no internal
solver symbols (`main.tex:678`). -/
def tryRestrictAtom {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w}
    (a : MSAtom (S.addInternal IntFuncs) V) : Option (MSAtom S V) :=
  match h : tryRestrictTerm a.formula with
  | none => none
  | some f =>
      some ⟨f, isAtom_of_embed (IntFuncs := IntFuncs)
        (by rw [embedTerm_of_tryRestrictTerm a.formula f h]; exact a.isAtom)⟩

/-- Filtering a list of extended-signature atoms removes every atom containing internal solver
symbols and returns well-typed original-signature atoms (`main.tex:678`). -/
def filterOriginalAtoms {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w}
    (atoms : List (MSAtom (S.addInternal IntFuncs) V)) : List (MSAtom S V) :=
  atoms.filterMap tryRestrictAtom

theorem tryRestrictAtom_eq_some {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w}
    {a : MSAtom (S.addInternal IntFuncs) V} {a₀ : MSAtom S V}
    (hres : tryRestrictAtom a = some a₀) :
    embedTerm (IntFuncs := IntFuncs) a₀.formula = a.formula ∧
      UsesOnlyOriginal a.formula := by
  unfold tryRestrictAtom at hres
  split at hres
  · cases hres
  · rename_i f hf
    simp only [Option.some.injEq] at hres
    subst hres
    have hemb : embedTerm (IntFuncs := IntFuncs) f = a.formula :=
      embedTerm_of_tryRestrictTerm a.formula f hf
    exact ⟨hemb, hemb ▸ usesOnlyOriginal_embedTerm f⟩

/-- Restricting an embedded original-signature atom recovers that atom (`main.tex:678`). -/
@[simp] theorem tryRestrictAtom_embedAtom {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w} (a : MSAtom S V) :
    tryRestrictAtom (S := S) (IntFuncs := IntFuncs) (embedAtom a) = some a := by
  unfold tryRestrictAtom
  split
  · rename_i hnone
    rw [embedAtom, tryRestrictTerm_embedTerm] at hnone
    cases hnone
  · rename_i f hf
    rw [embedAtom, tryRestrictTerm_embedTerm] at hf
    simp only [Option.some.injEq] at hf
    subst hf
    rfl

/-- If an atom's underlying formula fails `tryRestrictTerm`, then `tryRestrictAtom` returns
`none`. -/
theorem tryRestrictAtom_eq_none_of_term_eq_none {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w} {a : MSAtom (S.addInternal IntFuncs) V}
    (h : tryRestrictTerm a.formula = none) :
    tryRestrictAtom a = none := by
  unfold tryRestrictAtom
  split
  · rfl
  · rename_i f hf
    rw [h] at hf
    cases hf

theorem mem_filterOriginalAtoms_usesOnlyOriginal {S : MSSignature.{u, v}}
    {IntFuncs : List (Option S.Sorts) → Option S.Sorts → Type v'}
    {V : Option S.Sorts → Type w}
    {atoms : List (MSAtom (S.addInternal IntFuncs) V)} {a₀ : MSAtom S V}
    (hmem : a₀ ∈ filterOriginalAtoms atoms) :
    ∃ a ∈ atoms, embedTerm a₀.formula = a.formula ∧ UsesOnlyOriginal a.formula := by
  rw [filterOriginalAtoms, List.mem_filterMap] at hmem
  rcases hmem with ⟨a, ha, hres⟩
  exact ⟨a, ha, tryRestrictAtom_eq_some hres⟩

end SignatureExtension

/-! ### Faithful Embedding of Mathlib `FirstOrder.Language` -/

section FirstOrderBridge

/-- Function and predicate symbols obtained from a single-sorted Mathlib `FirstOrder.Language`. -/
inductive FOFunc (L : FirstOrder.Language.{u, v}) :
    List (Option PUnit.{1}) → Option PUnit.{1} → Type (max u v)
  /-- An `n`-ary function symbol of `L`. -/
  | fn {n : ℕ} (f : L.Functions n) :
      FOFunc L (List.replicate n (some PUnit.unit)) (some PUnit.unit)
  /-- An `n`-ary relation symbol of `L`, viewed as a `Bool`-sorted predicate symbol. -/
  | rel {n : ℕ} (R : L.Relations n) :
      FOFunc L (List.replicate n (some PUnit.unit)) none

/-- Many-sorted signature corresponding to a single-sorted Mathlib `FirstOrder.Language`. -/
abbrev ofFirstOrderLanguage (L : FirstOrder.Language.{u, v}) :
    MSSignature.{0, max u v} where
  Sorts := PUnit
  Funcs := FOFunc L

/-- Free-variable family for a single-sorted language: variables live in the single domain sort
`some PUnit.unit`, with no Boolean free variables. -/
@[expose] def ofFOVar (α : Type w) : Option PUnit → Type w
  | none => PEmpty
  | some _ => α

private theorem replicate_get_eq {n : ℕ} (i : Fin (List.replicate n (some PUnit.unit)).length) :
    (List.replicate n (some PUnit.unit)).get i = some PUnit.unit := by
  simp [List.get_eq_getElem]

/-- Helper converting a Mathlib term over `α ⊕ Fin n` (de Bruijn levels) to a many-sorted term
in context `List.replicate n (some PUnit.unit)` (de Bruijn indices). -/
private def foTermToMSTerm {L : FirstOrder.Language.{u, v}} {α : Type w} {n : ℕ} :
    L.Term (α ⊕ Fin n) →
      MSTerm (ofFirstOrderLanguage L) (ofFOVar α)
        (List.replicate n (some PUnit.unit)) (some PUnit.unit)
  | .var (Sum.inl a) =>
      MSTerm.fvar (S := ofFirstOrderLanguage L) (V := ofFOVar α) (s := some PUnit.unit) a
  | .var (Sum.inr i) =>
      let idx : Fin (List.replicate n (some PUnit.unit)).length :=
        ⟨n - 1 - i.1, by rw [List.length_replicate]; omega⟩
      MSTerm.bvar idx (replicate_get_eq idx)
  | .func f ts =>
      MSTerm.func (.fn f) (fun i =>
        cast (congrArg (MSTerm (ofFirstOrderLanguage L) (ofFOVar α) _) (replicate_get_eq i).symm)
          (foTermToMSTerm (ts (i.cast List.length_replicate))))

/-- Embed any Mathlib `FirstOrder.Language.BoundedFormula` into our many-sorted `MSTerm`. -/
def ofFOBoundedFormula {L : FirstOrder.Language.{u, v}} {α : Type w} :
    ∀ {n : ℕ}, L.BoundedFormula α n →
      MSTerm (ofFirstOrderLanguage L) (ofFOVar α) (List.replicate n (some PUnit.unit)) none
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .eq (foTermToMSTerm t₁) (foTermToMSTerm t₂)
  | _, .rel R ts =>
      .func (.rel R) (fun i =>
        cast (congrArg (MSTerm (ofFirstOrderLanguage L) (ofFOVar α) _) (replicate_get_eq i).symm)
          (foTermToMSTerm (ts (i.cast List.length_replicate))))
  | _, .imp φ ψ => .imp (ofFOBoundedFormula φ) (ofFOBoundedFormula ψ)
  | _, .all φ => .all (some PUnit.unit) (ofFOBoundedFormula φ)

/-- Embed a Mathlib `FirstOrder.Language.Formula` into `MSFormula`. -/
def ofFOFormula {L : FirstOrder.Language.{u, v}} {α : Type w} (φ : L.Formula α) :
    MSFormula (ofFirstOrderLanguage L) (ofFOVar α) :=
  ofFOBoundedFormula φ

private theorem noBoolTerm_cast {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
    {Γ : List (Option S.Sorts)} {s₁ s₂ : Option S.Sorts} (h : s₁ = s₂)
    {t : MSTerm S V Γ s₁} (ht : t.NoBoolTerm) :
    (cast (congrArg (MSTerm S V Γ) h) t).NoBoolTerm := by
  cases h
  exact ht

private theorem noBoolTerm_foTermToMSTerm {L : FirstOrder.Language.{u, v}} {α : Type w} {n : ℕ}
    (t : L.Term (α ⊕ Fin n)) :
    MSTerm.NoBoolTerm (foTermToMSTerm t) := by
  induction t with
  | var x =>
      cases x with
      | inl a => simp [foTermToMSTerm, MSTerm.NoBoolTerm]
      | inr i => simp [foTermToMSTerm, MSTerm.NoBoolTerm]
  | func f ts ih =>
      simp only [foTermToMSTerm, MSTerm.NoBoolTerm]
      refine ⟨rfl, fun i => ?_⟩
      exact noBoolTerm_cast (replicate_get_eq i).symm (ih (i.cast List.length_replicate))

/-- Every Mathlib atomic formula (`FirstOrder.Language.BoundedFormula.IsAtomic`) embeds as a
many-sorted atom (`MSTerm.IsAtom`). -/
theorem isAtom_ofFOBoundedFormula {L : FirstOrder.Language.{u, v}} {α : Type w} {n : ℕ}
    {φ : L.BoundedFormula α n} (h : φ.IsAtomic) :
    MSTerm.IsAtom (ofFOBoundedFormula φ) := by
  cases h with
  | equal t₁ t₂ =>
      exact ⟨rfl, noBoolTerm_foTermToMSTerm t₁, noBoolTerm_foTermToMSTerm t₂⟩
  | rel R ts =>
      simp only [MSTerm.IsAtom]
      refine ⟨rfl, fun i => ?_⟩
      exact noBoolTerm_cast (replicate_get_eq i).symm
        (noBoolTerm_foTermToMSTerm (ts (i.cast List.length_replicate)))

/-- Interpret a Mathlib `FirstOrder.Language.Structure M` with valuation `v : α → M` as a
many-sorted `MSInterp`. -/
noncomputable def ofFOStructure {L : FirstOrder.Language.{u, v}} {α : Type w}
    (M : Type r) [Nonempty M] [L.Structure M] (v : α → M) :
    MSInterp.{0, max u v, w, r} (ofFirstOrderLanguage L) (ofFOVar α) where
  domain _ := M
  nonempty _ := inferInstance
  interpFunc := fun {args} {ret} f xs =>
    match f with
    | .fn f₀ =>
        FirstOrder.Language.Structure.funMap (M := M) f₀
          (fun i =>
            cast (congrArg (sortDomain (fun _ : PUnit => M))
              (replicate_get_eq (i.cast List.length_replicate.symm)))
              (xs (i.cast List.length_replicate.symm)))
    | .rel R₀ => by
        classical
        exact ULift.up (decide (FirstOrder.Language.Structure.RelMap (M := M) R₀
          (fun i =>
            cast (congrArg (sortDomain (fun _ : PUnit => M))
              (replicate_get_eq (i.cast List.length_replicate.symm)))
              (xs (i.cast List.length_replicate.symm)))))
  varVal := fun {s} x =>
    match s, x with
    | none, x => PEmpty.elim x
    | some _, x => v x

private theorem ofFOStructure_interpFunc_fn {L : FirstOrder.Language.{u, v}} {α : Type w}
    (M : Type r) [Nonempty M] [L.Structure M] (v : α → M) {l : ℕ} (f₀ : L.Functions l)
    (xs : ∀ i : Fin (List.replicate l (some PUnit.unit)).length,
      sortDomain (ofFOStructure (L := L) (α := α) M v).domain
        ((List.replicate l (some PUnit.unit)).get i)) :
    (ofFOStructure (L := L) (α := α) M v).interpFunc (.fn f₀) xs =
      FirstOrder.Language.Structure.funMap (M := M) f₀
        (fun i =>
          cast (congrArg (sortDomain (ofFOStructure (L := L) (α := α) M v).domain)
            (replicate_get_eq (i.cast List.length_replicate.symm)))
            (xs (i.cast List.length_replicate.symm))) := by
  rfl

private theorem ofFOStructure_interpFunc_rel {L : FirstOrder.Language.{u, v}} {α : Type w}
    (M : Type r) [Nonempty M] [L.Structure M] (v : α → M) {l : ℕ} (R₀ : L.Relations l)
    (xs : ∀ i : Fin (List.replicate l (some PUnit.unit)).length,
      sortDomain (ofFOStructure (L := L) (α := α) M v).domain
        ((List.replicate l (some PUnit.unit)).get i)) :
    ((ofFOStructure (L := L) (α := α) M v).interpFunc (.rel R₀) xs).down = true ↔
      FirstOrder.Language.Structure.RelMap (M := M) R₀
        (fun i =>
          cast (congrArg (sortDomain (ofFOStructure (L := L) (α := α) M v).domain)
            (replicate_get_eq (i.cast List.length_replicate.symm)))
            (xs (i.cast List.length_replicate.symm))) := by
  classical
  simp [ofFOStructure]

private def foBoundEnv {L : FirstOrder.Language.{u, v}} {α : Type w}
    (M : Type r) [Nonempty M] [L.Structure M] (v : α → M)
    {n : ℕ} (xs : Fin n → M) :
    BoundEnv (ofFOStructure (L := L) (α := α) M v).domain
      (List.replicate n (some PUnit.unit)) :=
  fun i =>
    cast (congrArg (sortDomain (ofFOStructure (L := L) (α := α) M v).domain)
      (replicate_get_eq i).symm)
      (xs ⟨n - 1 - i.1, by have h := (i.cast List.length_replicate).2; omega⟩)

private theorem foBoundEnv_cons {L : FirstOrder.Language.{u, v}} {α : Type w}
    (M : Type r) [Nonempty M] [L.Structure M] (v : α → M)
    {n : ℕ} (xs : Fin n → M) (d : M) :
    BoundEnv.cons (dom := (ofFOStructure (L := L) (α := α) M v).domain)
      (s := some PUnit.unit) d (foBoundEnv (L := L) (α := α) M v xs) =
      foBoundEnv (L := L) (α := α) M v (Fin.snoc xs d) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · have hsnoc : Fin.snoc (α := fun _ => M) xs d (⟨n + 1 - 1 - 0, by omega⟩ : Fin (n + 1)) = d := by
      have hfin : (⟨n + 1 - 1 - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := by
        apply Fin.ext; simp
      rw [hfin, Fin.snoc_last]
    change d = cast _ (Fin.snoc (α := fun _ => M) xs d (⟨n + 1 - 1 - 0, by omega⟩ : Fin (n + 1)))
    rw [hsnoc]
    rfl
  · intro j
    have hj : j.1 < n := (j.cast List.length_replicate).2
    have hsnoc : Fin.snoc (α := fun _ => M) xs d
        (⟨n + 1 - 1 - (j.1 + 1), by omega⟩ : Fin (n + 1)) =
        xs ⟨n - 1 - j.1, by omega⟩ := by
      have hfin : (⟨n + 1 - 1 - (j.1 + 1), by omega⟩ : Fin (n + 1)) =
          Fin.castSucc ⟨n - 1 - j.1, by omega⟩ := by
        apply Fin.ext; simp; omega
      rw [hfin, Fin.snoc_castSucc]
    change cast _ (xs ⟨n - 1 - j.1, by omega⟩) =
      cast _ (Fin.snoc (α := fun _ => M) xs d (⟨n + 1 - 1 - (j.1 + 1), by omega⟩ : Fin (n + 1)))
    rw [hsnoc]

private theorem fin_cast_symm {a b : ℕ} (h : a = b) (i : Fin b) :
    (i.cast h.symm).cast h = i := by
  ext
  rfl

private theorem evalTerm_cast {S : MSSignature.{u, v}} {V : Option S.Sorts → Type w}
    (I : MSInterp.{u, v, w, r} S V) {Γ : List (Option S.Sorts)}
    {s₁ s₂ : Option S.Sorts} (h : s₁ = s₂) (env : BoundEnv I.domain Γ) (t : MSTerm S V Γ s₁) :
    evalTerm I env (cast (congrArg (MSTerm S V Γ) h) t) =
      cast (congrArg (sortDomain I.domain) h) (evalTerm I env t) := by
  cases h
  rfl

private theorem cast_cast_rfl {α β : Type r} (h₁ : α = β) (h₂ : β = α) (x : α) :
    cast h₂ (cast h₁ x) = x := by
  cases h₁
  rfl

private theorem evalTerm_foTermToMSTerm {L : FirstOrder.Language.{u, v}} {α : Type w}
    (M : Type r) [Nonempty M] [L.Structure M] (v : α → M)
    {n : ℕ} (xs : Fin n → M) (t : L.Term (α ⊕ Fin n)) :
    evalTerm (ofFOStructure M v) (foBoundEnv (L := L) (α := α) M v xs) (foTermToMSTerm t) =
      t.realize (Sum.elim v xs) := by
  induction t with
  | var x =>
      cases x with
      | inl a => rfl
      | inr i =>
          simp only [foTermToMSTerm, evalTerm, foBoundEnv, FirstOrder.Language.Term.realize,
            Sum.elim_inr]
          have heq : ∀ (s : Option PUnit) (hs : s = some PUnit.unit)
              (x : sortDomain (ofFOStructure (L := L) (α := α) M v).domain (some PUnit.unit)),
              hs ▸ cast (congrArg (sortDomain (ofFOStructure M v).domain) hs.symm) x = x := by
            intro s hs x
            cases hs
            rfl
          refine (heq _ (replicate_get_eq _) _).trans ?_
          congr 1
          apply Fin.ext
          dsimp
          omega
  | func f ts ih =>
      simp only [foTermToMSTerm, evalTerm, FirstOrder.Language.Term.realize]
      rw [ofFOStructure_interpFunc_fn]
      congr 1
      funext i
      rw [fin_cast_symm, evalTerm_cast (ofFOStructure M v)
        (replicate_get_eq (i.cast List.length_replicate.symm)).symm
        (foBoundEnv (L := L) (α := α) M v xs) (foTermToMSTerm (ts i))]
      exact (cast_cast_rfl _ _ _).trans (ih i)

/-- Realization of a Mathlib `FirstOrder.Language.BoundedFormula` agrees exactly with Tarskian
evaluation of its embedding `ofFOBoundedFormula`. -/
private theorem evalTerm_ofFOBoundedFormula {L : FirstOrder.Language.{u, v}} {α : Type w}
    (M : Type r) [Nonempty M] [L.Structure M] (v : α → M)
    {n : ℕ} (xs : Fin n → M) (φ : L.BoundedFormula α n) :
    (evalTerm (ofFOStructure M v) (foBoundEnv (L := L) (α := α) M v xs)
      (ofFOBoundedFormula φ)).down = true ↔ φ.Realize v xs := by
  induction φ with
  | falsum => simp [ofFOBoundedFormula, evalTerm, FirstOrder.Language.BoundedFormula.Realize]
  | equal t₁ t₂ =>
      classical
      simp only [ofFOBoundedFormula, evalTerm, decide_eq_true_eq,
        FirstOrder.Language.BoundedFormula.Realize]
      rw [evalTerm_foTermToMSTerm, evalTerm_foTermToMSTerm]
      exact Iff.rfl
  | rel R ts =>
      simp only [ofFOBoundedFormula, evalTerm, FirstOrder.Language.BoundedFormula.Realize]
      rw [ofFOStructure_interpFunc_rel]
      refine iff_of_eq (congrArg (FirstOrder.Language.Structure.RelMap R) (funext fun i => ?_))
      rw [fin_cast_symm, evalTerm_cast (ofFOStructure M v)
        (replicate_get_eq (i.cast List.length_replicate.symm)).symm
        (foBoundEnv (L := L) (α := α) M v xs)]
      exact (cast_cast_rfl _ _ _).trans (evalTerm_foTermToMSTerm M v xs (ts i))
  | imp φ₁ φ₂ ih₁ ih₂ =>
      simp only [ofFOBoundedFormula, evalTerm, Bool.or_eq_true, Bool.not_eq_true',
        FirstOrder.Language.BoundedFormula.realize_imp]
      rw [← ih₁ xs, ← ih₂ xs]
      cases (evalTerm (ofFOStructure M v) (foBoundEnv (L := L) (α := α) M v xs)
        (ofFOBoundedFormula φ₁)).down <;> simp
  | all φ ih =>
      classical
      simp only [ofFOBoundedFormula, evalTerm, decide_eq_true_eq,
        FirstOrder.Language.BoundedFormula.realize_all]
      constructor
      · intro h d
        have hd := h d
        rw [foBoundEnv_cons (L := L) (α := α) M v xs d] at hd
        exact (ih (Fin.snoc xs d)).mp hd
      · intro h d
        rw [foBoundEnv_cons (L := L) (α := α) M v xs d]
        exact (ih (Fin.snoc xs d)).mpr (h d)

/-- Satisfaction of an embedded Mathlib `FirstOrder.Language.Formula` agrees with
`FirstOrder.Language.Formula.Realize`. -/
theorem satisfies_ofFOFormula {L : FirstOrder.Language.{u, v}} {α : Type w}
    (M : Type r) [Nonempty M] [L.Structure M] (v : α → M) (φ : L.Formula α) :
    Satisfies (ofFOStructure M v) (ofFOFormula φ) ↔ φ.Realize v := by
  have h0 : foBoundEnv (L := L) (α := α) M v (Fin.elim0 : Fin 0 → M) = BoundEnv.empty := by
    funext i; exact Fin.elim0 i
  have heq : evalTerm (ofFOStructure M v) BoundEnv.empty (ofFOBoundedFormula φ) =
      evalTerm (ofFOStructure M v) (foBoundEnv (L := L) (α := α) M v Fin.elim0)
        (ofFOBoundedFormula φ) := by
    rw [h0]
  simp only [Satisfies, evalFormula, ofFOFormula, heq]
  exact evalTerm_ofFOBoundedFormula M v Fin.elim0 φ

/-- Many-sorted theory induced by a Mathlib `FirstOrder.Language.Theory T` (models are
interpretations coming from nonempty `T`-models `M : Type r`). -/
def ofFOTheory {L : FirstOrder.Language.{u, v}} (T : L.Theory) :
    MSTheory.{0, max u v, 0, r} (ofFirstOrderLanguage L) (ofFOVar Empty) where
  models := { I | ∃ (M : Type r) (_ : Nonempty M) (_ : L.Structure M),
    T.Model M ∧ I = ofFOStructure M Empty.elim }

/-- Satisfiability in `ofFOTheory T` of an embedded sentence `φ : L.Sentence` is equivalent to
the existence of a nonempty `L`-structure `M : Type r` modeling both `T` and `φ`. -/
theorem satisfiable_ofFOTheory_iff {L : FirstOrder.Language.{u, v}} (T : L.Theory)
    (φ : L.Sentence) :
    Satisfiable (ofFOTheory.{u, v, r} T) (ofFOFormula φ) ↔
      ∃ (M : Type r) (_ : Nonempty M) (_ : L.Structure M), T.Model M ∧ M ⊨ φ := by
  constructor
  · rintro ⟨I, ⟨M, hne, hstr, hmod, rfl⟩, hsat⟩
    refine ⟨M, hne, hstr, hmod, ?_⟩
    have h := (satisfies_ofFOFormula M Empty.elim φ).mp hsat
    have hdef : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
    rwa [hdef] at h
  · rintro ⟨M, hne, hstr, hmod, hsat⟩
    refine ⟨ofFOStructure M Empty.elim, ⟨M, hne, hstr, hmod, rfl⟩, ?_⟩
    have hdef : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
    exact (satisfies_ofFOFormula M Empty.elim φ).mpr (hdef ▸ hsat)

end FirstOrderBridge

end Papers.arxiv_2306_05854
