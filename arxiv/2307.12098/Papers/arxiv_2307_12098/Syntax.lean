module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Rebola-Pardo, "Even shorter proofs
   without new variables", arXiv:2307.12098, https://arxiv.org/abs/2307.12098. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.ClauseSet.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Preliminaries: Atoms, Non-Tautological Clauses, Cubes, and Atomic Substitutions

This module formalizes Section 2 (`sec:prelim`) of Adrián Rebola-Pardo,
*Even shorter proofs without new variables* (`arXiv:2307.12098`, `main.tex:219-329`),
reusing `Cslib.Logic.PL.Literal`, `Cslib.Logic.PL.ClauseSet`, and `Cslib.Logic.PL.CNF`.

## Main definitions

* `Papers.arxiv_2307_12098.Atom`: propositional atoms (literals, `⊤`, `⊥`) with complementation.
* `Papers.arxiv_2307_12098.Clause`: finite non-tautological sets of literals.
* `Papers.arxiv_2307_12098.Cube`: finite consistent sets of literals, with involutive
  complementation `Clause.comp` / `Cube.comp`.
* `Papers.arxiv_2307_12098.CNFFormula`: finite sets of non-tautological clauses, with bridges
  to `Cslib.Logic.PL.ClauseSet` and `Cslib.Logic.PL.CNF`.
* `Papers.arxiv_2307_12098.AtomicSubst`: finite-support, complement-preserving maps on atoms
  fixing `⊤`, together with composition, model application `applySubst`, and the cube
  correspondence `Cube.toSubst` (`Q^\star`).
* `Papers.arxiv_2307_12098.AtomicSubst.Trivializes`, `Clause.reduct`, `CNFFormula.reduct`:
  trivialization and reducts of clauses and CNF formulas.

## Main results

* `Papers.arxiv_2307_12098.trivializes_iff_forall_sat` (Lemma 1(i), `itm:reduct:trivial`).
* `Papers.arxiv_2307_12098.sat_applySubst_clause_iff` (Lemma 1(ii), `itm:reduct:clause`).
* `Papers.arxiv_2307_12098.sat_applySubst_cnf_iff` (Lemma 1(iii), `itm:reduct:cnf`).
* `Papers.arxiv_2307_12098.cubeToSubst_bijective`: bijection between cubes and constant-valued
  atomic substitutions (`main.tex:322-328`).
-/

public section

namespace Papers.arxiv_2307_12098

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Literals and Atoms -/

/-- A propositional *atom* over variable type `V` is either a literal `l`, or one of the
propositional constants `⊤` (`top`) or `⊥` (`bot`). -/
inductive Atom (V : Type*) where
  /-- A propositional literal `(v, b)`. -/
  | lit (l : Literal V)
  /-- The constant true `⊤`. -/
  | top
  /-- The constant false `⊥`. -/
  | bot
  deriving DecidableEq

namespace Atom

/-- Complementation on atoms, extending `Std.Sat.Literal.negate` with `⊤̄ = ⊥` and `⊥̄ = ⊤`. -/
@[expose] def comp : Atom V → Atom V
  | .lit l => .lit (Std.Sat.Literal.negate l)
  | .top => .bot
  | .bot => .top

@[simp] theorem comp_lit (l : Literal V) : comp (.lit l) = .lit (Std.Sat.Literal.negate l) := rfl

@[simp] theorem comp_top : comp (.top : Atom V) = .bot := rfl

@[simp] theorem comp_bot : comp (.bot : Atom V) = .top := rfl

/-- Complementation on atoms is involutive. -/
@[simp] theorem comp_comp (a : Atom V) : a.comp.comp = a := by
  cases a with
  | lit l => simp [comp]
  | top => rfl
  | bot => rfl

/-- No atom is equal to its own complement. -/
theorem comp_ne_self (a : Atom V) : a.comp ≠ a := by
  cases a with
  | lit l =>
    rcases l with ⟨v, b⟩
    cases b <;> simp [comp, Std.Sat.Literal.negate]
  | top => simp [comp]
  | bot => simp [comp]

/-- Complementation on atoms is injective. -/
theorem comp_injective : Function.Injective (comp : Atom V → Atom V) :=
  Function.LeftInverse.injective comp_comp

/-- `a.comp = b` if and only if `a = b.comp`. -/
theorem comp_eq_iff {a b : Atom V} : a.comp = b ↔ a = b.comp :=
  ⟨fun h => by rw [← h, comp_comp], fun h => by rw [h, comp_comp]⟩

/-- Evaluate an atom under a truth assignment `I : V → Bool`. -/
@[expose] def eval (I : V → Bool) : Atom V → Bool
  | .lit l => Literal.eval I l
  | .top => true
  | .bot => false

@[simp] theorem eval_lit (I : V → Bool) (l : Literal V) : eval I (.lit l) = Literal.eval I l := rfl

@[simp] theorem eval_top (I : V → Bool) : eval I .top = true := rfl

@[simp] theorem eval_bot (I : V → Bool) : eval I .bot = false := rfl

/-- Evaluating the complement of an atom negates its truth value. -/
@[simp] theorem eval_comp (I : V → Bool) (a : Atom V) : eval I a.comp = !eval I a := by
  cases a with
  | lit l => simp [comp, eval]
  | top => rfl
  | bot => rfl

/-- A model `I` satisfies an atom `a` when `a.eval I = true`. -/
@[expose] def Sat (a : Atom V) (I : V → Bool) : Prop := a.eval I = true

/-- Every truth assignment `I : V → Bool` corresponds bijectively to a total map
`M : Atom V → Bool` satisfying `M ⊤ = true` and `M ā = !(M a)` (`main.tex:239-240`). -/
def modelEquiv :
    (V → Bool) ≃ { M : Atom V → Bool // M .top = true ∧ ∀ a, M a.comp = !M a } where
  toFun I := ⟨fun a => a.eval I, rfl, fun a => eval_comp I a⟩
  invFun M v := M.1 (.lit (v, true))
  left_inv I := by
    funext v
    simp [eval, Literal.eval]
  right_inv M := by
    apply Subtype.ext
    funext a
    cases a with
    | top => exact M.2.1.symm
    | bot =>
      have h := M.2.2 .top
      simp only [comp_top, M.2.1, Bool.not_true] at h
      exact h.symm
    | lit l =>
      rcases l with ⟨v, b⟩
      cases b
      · have h := M.2.2 (.lit (v, true))
        simpa [eval, Literal.eval, comp, Std.Sat.Literal.negate] using h.symm
      · simp [eval, Literal.eval]

end Atom

/-! ### Non-Tautological Clauses and Consistent Cubes -/

/-- A *clause* is a finite set of literals containing no complementary pair
(non-tautological, `main.tex:223-229`). -/
@[ext]
structure Clause (V : Type*) where
  /-- The underlying finite set of literals. -/
  lits : Finset (Literal V)
  /-- The clause contains no complementary pair of literals. -/
  notTaut : ∀ l ∈ lits, Std.Sat.Literal.negate l ∉ lits

/-- A *cube* is a finite set of literals containing no complementary pair
(satisfiable / consistent, `main.tex:225-229`). -/
@[ext]
structure Cube (V : Type*) where
  /-- The underlying finite set of literals. -/
  lits : Finset (Literal V)
  /-- The cube contains no complementary pair of literals. -/
  consistent : ∀ l ∈ lits, Std.Sat.Literal.negate l ∉ lits

instance instDecidableEqClause [DecidableEq V] : DecidableEq (Clause V) :=
  fun C D => decidable_of_iff (C.lits = D.lits) ⟨Clause.ext, congrArg Clause.lits⟩

instance instDecidableEqCube [DecidableEq V] : DecidableEq (Cube V) :=
  fun Q R => decidable_of_iff (Q.lits = R.lits) ⟨Cube.ext, congrArg Cube.lits⟩

instance instMembershipClause : Membership (Literal V) (Clause V) :=
  ⟨fun C l => l ∈ C.lits⟩

instance instMembershipCube : Membership (Literal V) (Cube V) :=
  ⟨fun Q l => l ∈ Q.lits⟩

instance instDecidableMemClause [DecidableEq V] (l : Literal V) (C : Clause V) :
    Decidable (l ∈ C) :=
  inferInstanceAs (Decidable (l ∈ C.lits))

instance instDecidableMemCube [DecidableEq V] (l : Literal V) (Q : Cube V) :
    Decidable (l ∈ Q) :=
  inferInstanceAs (Decidable (l ∈ Q.lits))

instance instHasSubsetClause : HasSubset (Clause V) :=
  ⟨fun C D => C.lits ⊆ D.lits⟩

instance instHasSubsetCube : HasSubset (Cube V) :=
  ⟨fun Q R => Q.lits ⊆ R.lits⟩

instance instEmptyCollectionClause : EmptyCollection (Clause V) :=
  ⟨⟨∅, by simp⟩⟩

instance instEmptyCollectionCube : EmptyCollection (Cube V) :=
  ⟨⟨∅, by simp⟩⟩

instance instInhabitedClause : Inhabited (Clause V) := ⟨∅⟩

instance instInhabitedCube : Inhabited (Cube V) := ⟨∅⟩

namespace Clause

theorem mem_iff {C : Clause V} {l : Literal V} : l ∈ C ↔ l ∈ C.lits := Iff.rfl

@[simp] theorem subset_iff {C D : Clause V} : C ⊆ D ↔ C.lits ⊆ D.lits := Iff.rfl

@[simp] theorem empty_lits : (∅ : Clause V).lits = ∅ := rfl

@[simp] theorem notMem_empty (l : Literal V) : l ∉ (∅ : Clause V) := Finset.notMem_empty l

/-- The singleton clause `[l]`. -/
@[expose] def singleton (l : Literal V) : Clause V where
  lits := {l}
  notTaut := by
    intro m hm hneg
    rw [Finset.mem_singleton] at hm hneg
    subst hm
    rcases m with ⟨v, b⟩
    cases b <;> simp [Std.Sat.Literal.negate] at hneg

@[simp] theorem lits_singleton (l : Literal V) : (singleton l).lits = {l} := rfl

@[simp] theorem mem_singleton {l m : Literal V} : m ∈ singleton l ↔ m = l := Finset.mem_singleton

/-- A clause `C` is satisfied by a model `I` iff at least one literal of `C` holds under `I`. -/
@[expose] def Sat (C : Clause V) (I : V → Bool) : Prop :=
  ∃ l ∈ C.lits, Literal.eval I l = true

instance instDecidableSat (C : Clause V) (I : V → Bool) : Decidable (C.Sat I) :=
  inferInstanceAs (Decidable (∃ l ∈ C.lits, Literal.eval I l = true))

@[simp] theorem not_sat_empty (I : V → Bool) : ¬ (∅ : Clause V).Sat I := by
  simp [Sat]

theorem sat_singleton_iff (l : Literal V) (I : V → Bool) :
    (singleton l).Sat I ↔ Literal.eval I l = true := by
  simp [Sat, singleton]

/-- Subsumption preserves satisfaction: if `C ⊆ D` and `I ⊨ C`, then `I ⊨ D`. -/
theorem Sat.mono {C D : Clause V} {I : V → Bool} (hCD : C ⊆ D) (hC : C.Sat I) : D.Sat I := by
  obtain ⟨l, hl, hI⟩ := hC
  exact ⟨l, hCD hl, hI⟩

/-- The complement cube `C̄ = ⟨l̄ | l ∈ C⟩` of a clause `C` (`main.tex:231`). -/
@[expose] def comp [DecidableEq V] (C : Clause V) : Cube V where
  lits := C.lits.image Std.Sat.Literal.negate
  consistent := by
    intro l hl hneg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hneg
    rw [negate_negate] at hba
    exact C.notTaut b hb (hba.symm ▸ ha)

/-- Membership in `C.comp` corresponds to negated membership in `C`. -/
@[simp] theorem mem_comp [DecidableEq V] {C : Clause V} {l : Literal V} :
    l ∈ C.comp ↔ Std.Sat.Literal.negate l ∈ C := by
  change l ∈ C.comp.lits ↔ Std.Sat.Literal.negate l ∈ C.lits
  simp only [comp, Finset.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    simpa using hm
  · intro h
    exact ⟨Std.Sat.Literal.negate l, h, negate_negate l⟩

/-- Remove a literal from a clause. -/
@[expose] def erase [DecidableEq V] (C : Clause V) (l : Literal V) : Clause V where
  lits := C.lits.erase l
  notTaut := fun m hm hneg =>
    C.notTaut m (Finset.mem_of_mem_erase hm) (Finset.mem_of_mem_erase hneg)

@[simp] theorem lits_erase [DecidableEq V] (C : Clause V) (l : Literal V) :
    (C.erase l).lits = C.lits.erase l := rfl

@[simp] theorem mem_erase [DecidableEq V] {C : Clause V} {l m : Literal V} :
    m ∈ C.erase l ↔ m ≠ l ∧ m ∈ C := Finset.mem_erase

/-- Insert a literal `l` into a clause `C` when `l̄ ∉ C`. -/
@[expose] def insert [DecidableEq V] (l : Literal V) (C : Clause V)
    (h : Std.Sat.Literal.negate l ∉ C) : Clause V where
  lits := Insert.insert l C.lits
  notTaut := by
    intro m hm hneg
    rcases Finset.mem_insert.mp hm with rfl | hmC
    · rcases Finset.mem_insert.mp hneg with hself | hnegC
      · exact Atom.comp_ne_self (.lit m) (congrArg Atom.lit hself)
      · exact h hnegC
    · rcases Finset.mem_insert.mp hneg with hmeq | hnegC
      · have : Std.Sat.Literal.negate l = m := by rw [← hmeq, negate_negate]
        exact h (this ▸ hmC)
      · exact C.notTaut m hmC hnegC

@[simp] theorem lits_insert [DecidableEq V] (l : Literal V) (C : Clause V)
    (h : Std.Sat.Literal.negate l ∉ C) :
    (C.insert l h).lits = Insert.insert l C.lits := rfl

@[simp] theorem mem_insert [DecidableEq V] {l m : Literal V} {C : Clause V}
    {h : Std.Sat.Literal.negate l ∉ C} :
    m ∈ C.insert l h ↔ m = l ∨ m ∈ C := Finset.mem_insert

/-- Two clauses are *compatible* if their union contains no complementary literals (i.e. their
disjunction is non-tautological). -/
@[expose] def Compatible (C D : Clause V) : Prop :=
  ∀ l ∈ C, Std.Sat.Literal.negate l ∉ D

instance instDecidableCompatible [DecidableEq V] (C D : Clause V) :
    Decidable (C.Compatible D) :=
  inferInstanceAs (Decidable (∀ l ∈ C.lits, Std.Sat.Literal.negate l ∉ D.lits))

theorem Compatible.symm {C D : Clause V} (h : C.Compatible D) : D.Compatible C := by
  intro l hl hneg
  exact h (Std.Sat.Literal.negate l) hneg (by simpa using hl)

theorem compatible_self (C : Clause V) : C.Compatible C := C.notTaut

theorem compatible_empty_left (C : Clause V) : (∅ : Clause V).Compatible C := by
  intro l hl; exact (notMem_empty l hl).elim

theorem compatible_empty_right (C : Clause V) : C.Compatible ∅ := by
  intro l _ h; exact notMem_empty _ h

/-- The disjunction `C ∨ D` of two compatible clauses. -/
@[expose] def union [DecidableEq V] (C D : Clause V) (h : C.Compatible D) : Clause V where
  lits := C.lits ∪ D.lits
  notTaut := by
    intro l hl hneg
    rcases Finset.mem_union.mp hl with hlC | hlD <;>
      rcases Finset.mem_union.mp hneg with hnC | hnD
    · exact C.notTaut l hlC hnC
    · exact h l hlC hnD
    · exact h.symm l hlD hnC
    · exact D.notTaut l hlD hnD

@[simp] theorem lits_union [DecidableEq V] (C D : Clause V) (h : C.Compatible D) :
    (C.union D h).lits = C.lits ∪ D.lits := rfl

@[simp] theorem mem_union [DecidableEq V] {C D : Clause V} {h : C.Compatible D} {l : Literal V} :
    l ∈ C.union D h ↔ l ∈ C ∨ l ∈ D := Finset.mem_union

theorem subset_union_left [DecidableEq V] (C D : Clause V) (h : C.Compatible D) :
    C ⊆ C.union D h := Finset.subset_union_left

theorem subset_union_right [DecidableEq V] (C D : Clause V) (h : C.Compatible D) :
    D ⊆ C.union D h := Finset.subset_union_right

theorem sat_union_iff [DecidableEq V] (C D : Clause V) (h : C.Compatible D) (I : V → Bool) :
    (C.union D h).Sat I ↔ C.Sat I ∨ D.Sat I := by
  simp only [Sat, lits_union, Finset.mem_union]
  constructor
  · rintro ⟨l, hl | hl, hI⟩
    · exact Or.inl ⟨l, hl, hI⟩
    · exact Or.inr ⟨l, hl, hI⟩
  · rintro (⟨l, hl, hI⟩ | ⟨l, hl, hI⟩)
    · exact ⟨l, Or.inl hl, hI⟩
    · exact ⟨l, Or.inr hl, hI⟩

/-- Every non-tautological clause is falsifiable by some model (`main.tex:315-316`). -/
theorem exists_not_sat (C : Clause V) : ∃ I : V → Bool, ¬ C.Sat I := by
  classical
  refine ⟨fun v => decide ((v, false) ∈ C), ?_⟩
  rintro ⟨⟨v, b⟩, hl, hI⟩
  rw [Literal.eval_eq_true_iff] at hI
  cases b
  · simp only [decide_eq_false_iff_not] at hI
    exact hI hl
  · simp only [decide_eq_true_eq] at hI
    exact C.notTaut (v, true) hl hI

end Clause

namespace Cube

theorem mem_iff {Q : Cube V} {l : Literal V} : l ∈ Q ↔ l ∈ Q.lits := Iff.rfl

@[simp] theorem subset_iff {Q R : Cube V} : Q ⊆ R ↔ Q.lits ⊆ R.lits := Iff.rfl

@[simp] theorem empty_lits : (∅ : Cube V).lits = ∅ := rfl

/-- The singleton cube `⟨l⟩`. -/
@[expose] def singleton (l : Literal V) : Cube V where
  lits := {l}
  consistent := (Clause.singleton l).notTaut

@[simp] theorem lits_singleton (l : Literal V) : (singleton l).lits = {l} := rfl

@[simp] theorem mem_singleton {l m : Literal V} : m ∈ singleton l ↔ m = l := Finset.mem_singleton

/-- A cube `Q` is satisfied by a model `I` iff every literal of `Q` holds under `I`. -/
@[expose] def Sat (Q : Cube V) (I : V → Bool) : Prop :=
  ∀ l ∈ Q.lits, Literal.eval I l = true

instance instDecidableSat (Q : Cube V) (I : V → Bool) : Decidable (Q.Sat I) :=
  inferInstanceAs (Decidable (∀ l ∈ Q.lits, Literal.eval I l = true))

@[simp] theorem sat_empty (I : V → Bool) : (∅ : Cube V).Sat I := by
  simp [Sat]

theorem sat_singleton_iff (l : Literal V) (I : V → Bool) :
    (singleton l).Sat I ↔ Literal.eval I l = true := by
  simp [Sat, singleton]

/-- The complement clause `Q̄ = [l̄ | l ∈ Q]` of a cube `Q` (`main.tex:232`). -/
@[expose] def comp [DecidableEq V] (Q : Cube V) : Clause V where
  lits := Q.lits.image Std.Sat.Literal.negate
  notTaut := by
    intro l hl hneg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hneg
    rw [negate_negate] at hba
    exact Q.consistent b hb (hba.symm ▸ ha)

@[simp] theorem mem_comp [DecidableEq V] {Q : Cube V} {l : Literal V} :
    l ∈ Q.comp ↔ Std.Sat.Literal.negate l ∈ Q := by
  simp only [Clause.mem_iff, Cube.mem_iff, comp, Finset.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    simpa using hm
  · intro h
    exact ⟨Std.Sat.Literal.negate l, h, negate_negate l⟩

/-- Complementation `Clause.comp` and `Cube.comp` are mutual inverses. -/
@[simp] theorem comp_comp [DecidableEq V] (Q : Cube V) : Q.comp.comp = Q := by
  ext l
  change l ∈ Q.comp.comp ↔ l ∈ Q
  rw [Clause.mem_comp, mem_comp, negate_negate]

/-- A model satisfies `Q̄` iff it does not satisfy `Q`. -/
theorem sat_comp_iff [DecidableEq V] (Q : Cube V) (I : V → Bool) :
    Q.comp.Sat I ↔ ¬ Q.Sat I := by
  simp only [Clause.Sat, Cube.Sat, comp, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, hI⟩ hQ
    rw [Literal.eval_negate, hQ l hl] at hI
    simp at hI
  · intro hQ
    push Not at hQ
    obtain ⟨l, hl, hI⟩ := hQ
    refine ⟨Std.Sat.Literal.negate l, ⟨l, hl, rfl⟩, ?_⟩
    rw [Literal.eval_negate]
    cases hlI : Literal.eval I l
    · rfl
    · exact (hI hlI).elim

/-- A cube `Q` entails a clause `C` (`Q ⊨ C`) iff every model satisfying `Q` satisfies `C`. -/
@[expose] def EntailsClause (Q : Cube V) (C : Clause V) : Prop :=
  ∀ I : V → Bool, Q.Sat I → C.Sat I

/-- Every consistent cube is satisfiable. -/
theorem exists_sat (Q : Cube V) : ∃ I : V → Bool, Q.Sat I := by
  classical
  refine ⟨fun v => decide ((v, true) ∈ Q), fun ⟨v, b⟩ hl => ?_⟩
  rw [Literal.eval_eq_true_iff]
  cases b
  · simp only [decide_eq_false_iff_not]
    intro ht
    exact Q.consistent (v, true) ht hl
  · exact decide_eq_true hl

/-- Characterization of cube-to-clause entailment: `Q ⊨ C` iff `Q` and `C` share a literal
(`main.tex:413`). -/
theorem entailsClause_iff_exists_mem (Q : Cube V) (C : Clause V) :
    Q.EntailsClause C ↔ ∃ l, l ∈ Q ∧ l ∈ C := by
  constructor
  · intro h
    by_contra hdisj
    push Not at hdisj
    classical
    let I : V → Bool := fun v => decide ((v, true) ∈ Q ∨ (v, false) ∈ C)
    have hQ : Q.Sat I := by
      rintro ⟨v, b⟩ hl
      rw [Literal.eval_eq_true_iff]
      cases b
      · simp only [I, decide_eq_false_iff_not, not_or]
        exact ⟨fun ht => Q.consistent (v, true) ht hl, hdisj (v, false) hl⟩
      · exact decide_eq_true (Or.inl hl)
    obtain ⟨⟨v, b⟩, hlC, hI⟩ := h I hQ
    rw [Literal.eval_eq_true_iff] at hI
    cases b
    · simp only [I, decide_eq_false_iff_not, not_or] at hI
      exact hI.2 hlC
    · simp only [I, decide_eq_true_eq] at hI
      rcases hI with hQtrue | hCfalse
      · exact hdisj (v, true) hQtrue hlC
      · exact C.notTaut (v, true) hlC hCfalse
  · rintro ⟨l, hlQ, hlC⟩ I hQI
    exact ⟨l, hlC, hQI l hlQ⟩

instance instDecidableEntailsClause [DecidableEq V] (Q : Cube V) (C : Clause V) :
    Decidable (Q.EntailsClause C) :=
  decidable_of_iff (∃ l ∈ Q.lits, l ∈ C.lits)
    ((exists_congr fun _ => Iff.rfl).trans (entailsClause_iff_exists_mem Q C).symm)

end Cube

namespace Clause

@[simp] theorem comp_comp [DecidableEq V] (C : Clause V) : C.comp.comp = C := by
  ext l
  change l ∈ C.comp.comp ↔ l ∈ C
  rw [Cube.mem_comp, mem_comp, negate_negate]

/-- A model satisfies `C̄` iff it falsifies `C`. -/
theorem sat_comp_iff [DecidableEq V] (C : Clause V) (I : V → Bool) :
    C.comp.Sat I ↔ ¬ C.Sat I := by
  have h := Cube.sat_comp_iff C.comp I
  rw [Clause.comp_comp] at h
  exact (not_iff_comm.mp h.symm).symm

/-- `C` and `D` are compatible iff `C̄ ⊭ D` (equivalently `C ∪ D` is non-tautological). -/
theorem compatible_iff_not_entails [DecidableEq V] (C D : Clause V) :
    C.Compatible D ↔ ¬ C.comp.EntailsClause D := by
  rw [Cube.entailsClause_iff_exists_mem]
  simp only [Compatible, mem_comp, not_exists, not_and]
  constructor
  · intro h l hl hD
    exact h (Std.Sat.Literal.negate l) hl (by simpa using hD)
  · intro h l hl hD
    exact h (Std.Sat.Literal.negate l) (by simpa using hl) hD

/-- `C̄ ⊨ D` iff `C` and `D` are not compatible (i.e. `C ∨ D` is a tautology). -/
theorem comp_entails_iff_not_compatible [DecidableEq V] (C D : Clause V) :
    C.comp.EntailsClause D ↔ ¬ C.Compatible D := by
  rw [compatible_iff_not_entails, Classical.not_not]

end Clause

/-! ### CNF Formulas and Semantics -/

/-- A *CNF formula* is a finite set of non-tautological clauses (`main.tex:234`). -/
abbrev CNFFormula (V : Type*) : Type _ := Finset (Clause V)

namespace CNFFormula

/-- Satisfaction of a CNF formula by a model `I : V → Bool` (`main.tex:244`). -/
@[expose] def Sat (F : CNFFormula V) (I : V → Bool) : Prop :=
  ∀ C ∈ F, C.Sat I

instance instDecidableSat (F : CNFFormula V) (I : V → Bool) : Decidable (F.Sat I) :=
  inferInstanceAs (Decidable (∀ C ∈ F, C.Sat I))

@[simp] theorem sat_empty (I : V → Bool) : (∅ : CNFFormula V).Sat I := by
  simp [Sat]

theorem sat_insert_iff [DecidableEq V] (C : Clause V) (F : CNFFormula V) (I : V → Bool) :
    (insert C F).Sat I ↔ C.Sat I ∧ F.Sat I := by
  simp [Sat]

theorem sat_union_iff [DecidableEq V] (F G : CNFFormula V) (I : V → Bool) :
    (F ∪ G).Sat I ↔ F.Sat I ∧ G.Sat I := by
  simp only [Sat, Finset.mem_union]
  exact ⟨fun h => ⟨fun C hC => h C (Or.inl hC), fun C hC => h C (Or.inr hC)⟩,
    fun ⟨hF, hG⟩ C hC => hC.elim (hF C) (hG C)⟩

theorem Sat.mono {F G : CNFFormula V} {I : V → Bool} (hFG : F ⊆ G) (hG : G.Sat I) : F.Sat I :=
  fun C hC => hG C (hFG hC)

/-- A CNF formula is *satisfiable* if it admits at least one model (`main.tex:246`). -/
@[expose] def Satisfiable (F : CNFFormula V) : Prop :=
  ∃ I : V → Bool, F.Sat I

/-- If the empty clause belongs to `F`, then `F` is unsatisfiable. -/
theorem not_satisfiable_of_empty_mem {F : CNFFormula V} (h : (∅ : Clause V) ∈ F) :
    ¬ F.Satisfiable :=
  fun ⟨I, hI⟩ => Clause.not_sat_empty I (hI ∅ h)

/-- Entailment `F ⊨ C` of a clause by a CNF formula. -/
@[expose] def EntailsClause (F : CNFFormula V) (C : Clause V) : Prop :=
  ∀ I : V → Bool, F.Sat I → C.Sat I

/-- Entailment `F ⊨ G` between CNF formulas. -/
@[expose] def Entails (F G : CNFFormula V) : Prop :=
  ∀ I : V → Bool, F.Sat I → G.Sat I

/-- Logical equivalence `F ≡ G` between CNF formulas. -/
@[expose] def Equiv (F G : CNFFormula V) : Prop :=
  ∀ I : V → Bool, F.Sat I ↔ G.Sat I

/-- Satisfiability-entailment `F ⊨_sat G`: if `F` is satisfiable, then `G` is satisfiable
(`main.tex:247-248`). -/
@[expose] def SatEntails (F G : CNFFormula V) : Prop :=
  F.Satisfiable → G.Satisfiable

/-- Satisfiability-equivalence `F ≡_sat G`: `F` is satisfiable iff `G` is satisfiable
(`main.tex:248-250`). -/
@[expose] def SatEquiv (F G : CNFFormula V) : Prop :=
  F.Satisfiable ↔ G.Satisfiable

theorem satEntails_refl (F : CNFFormula V) : F.SatEntails F := id

theorem satEntails_trans {F G H : CNFFormula V} (h1 : F.SatEntails G) (h2 : G.SatEntails H) :
    F.SatEntails H := fun h => h2 (h1 h)

theorem satEntails_of_subset {F G : CNFFormula V} (h : G ⊆ F) : F.SatEntails G :=
  fun ⟨I, hI⟩ => ⟨I, hI.mono h⟩

theorem satEquiv_iff_satEntails (F G : CNFFormula V) :
    F.SatEquiv G ↔ F.SatEntails G ∧ G.SatEntails F := iff_iff_implies_and_implies

/-- Bridge to upstream `Cslib.Logic.PL.ClauseSet`. -/
@[expose] def toClauseSet [DecidableEq V] (F : CNFFormula V) : ClauseSet V :=
  F.image Clause.lits

/-- Satisfaction of `F : CNFFormula V` agrees identically with `Cslib.Logic.PL.ClauseSet.Sat`. -/
theorem sat_toClauseSet_iff [DecidableEq V] (F : CNFFormula V) (I : V → Bool) :
    F.toClauseSet.Sat I ↔ F.Sat I := by
  simp only [ClauseSet.Sat, toClauseSet, Finset.mem_image, Sat, Clause.Sat,
    Literal.eval_eq_true_iff]
  constructor
  · intro h C hC
    exact h C.lits ⟨C, hC, rfl⟩
  · rintro h _ ⟨C, hC, rfl⟩
    exact h C hC

/-- Bridge to upstream list-based `Cslib.Logic.PL.CNF`. -/
noncomputable def toCNF [DecidableEq V] (F : CNFFormula V) : CNF V :=
  F.toClauseSet.toCNF

/-- Membership characterization for `CNFFormula.toCNF`. -/
theorem mem_toCNF_iff [DecidableEq V] {F : CNFFormula V} {c : Cslib.Logic.PL.Clause V} :
    c ∈ F.toCNF ↔ ∃ E ∈ F, c = E.lits.toList := by
  simp only [toCNF, ClauseSet.toCNF, toClauseSet, List.mem_map, Finset.mem_toList,
    Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨E, hE, rfl⟩, rfl⟩
    exact ⟨E, hE, rfl⟩
  · rintro ⟨E, hE, rfl⟩
    exact ⟨E.lits, ⟨E, hE, rfl⟩, rfl⟩

/-- Satisfaction of `F : CNFFormula V` agrees with `Cslib.Logic.PL.CNF.eval`. -/
theorem eval_toCNF_eq_true_iff [DecidableEq V] (F : CNFFormula V) (I : V → Bool) :
    F.toCNF.eval I = true ↔ F.Sat I := by
  rw [toCNF, ClauseSet.eval_toCNF_eq_true_iff, sat_toClauseSet_iff]

/-- Satisfiability of `F : CNFFormula V` agrees with `Cslib.Logic.PL.CNF.Satisfiable`. -/
theorem satisfiable_toCNF_iff [DecidableEq V] (F : CNFFormula V) :
    F.toCNF.Satisfiable ↔ F.Satisfiable :=
  exists_congr fun I => eval_toCNF_eq_true_iff F I

end CNFFormula

/-! ### Atomic Substitutions -/

/-- An *atomic substitution* `σ` is a total map from atoms to atoms satisfying:
1. `σ(⊤) = ⊤`,
2. `σ(l̄) = σ(l)̄` for all atoms `l`,
3. `σ(l) ≠ l` for only finitely many atoms `l` (`main.tex:252-258`). -/
@[ext]
structure AtomicSubst (V : Type*) where
  /-- The underlying map on atoms. -/
  toFun : Atom V → Atom V
  /-- `σ(⊤) = ⊤`. -/
  map_top : toFun .top = .top
  /-- `σ(ā) = σ(a)̄` for every atom `a`. -/
  map_comp : ∀ a, toFun a.comp = (toFun a).comp
  /-- Only finitely many atoms are moved by `σ`. -/
  finite_support : { a : Atom V | toFun a ≠ a }.Finite

instance instFunLikeAtomicSubst : FunLike (AtomicSubst V) (Atom V) (Atom V) where
  coe := AtomicSubst.toFun
  coe_injective _ _ h := AtomicSubst.ext h

namespace AtomicSubst

@[simp] theorem toFun_eq_coe (σ : AtomicSubst V) : σ.toFun = σ := rfl

@[simp] theorem coe_mk (f : Atom V → Atom V) (ht hc hf) (a : Atom V) :
    (⟨f, ht, hc, hf⟩ : AtomicSubst V) a = f a := rfl

@[simp] theorem map_top' (σ : AtomicSubst V) : σ .top = .top := σ.map_top

@[simp] theorem map_comp' (σ : AtomicSubst V) (a : Atom V) : σ a.comp = (σ a).comp :=
  σ.map_comp a

@[simp] theorem map_bot (σ : AtomicSubst V) : σ .bot = .bot := by
  have h := σ.map_comp' .top
  simpa [σ.map_top'] using h

/-- The identity atomic substitution (`main.tex:845, 952`). -/
@[expose] def id : AtomicSubst V where
  toFun a := a
  map_top := rfl
  map_comp _ := rfl
  finite_support := by simp

@[simp] theorem id_apply (a : Atom V) : (AtomicSubst.id : AtomicSubst V) a = a := rfl

/-- Composition of atomic substitutions: `(σ ∘ τ)(a) = σ(τ(a))` (`main.tex:261`). -/
@[expose] def comp (σ τ : AtomicSubst V) : AtomicSubst V where
  toFun a := σ (τ a)
  map_top := by rw [τ.map_top', σ.map_top']
  map_comp a := by rw [τ.map_comp', σ.map_comp']
  finite_support := by
    refine (τ.finite_support.union σ.finite_support).subset ?_
    intro a ha
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff, toFun_eq_coe] at h
    exact ha (by rw [h.1, h.2])

@[simp] theorem comp_apply (σ τ : AtomicSubst V) (a : Atom V) : (σ.comp τ) a = σ (τ a) := rfl

@[simp] theorem id_comp (σ : AtomicSubst V) : AtomicSubst.id.comp σ = σ := by
  ext a; rfl

@[simp] theorem comp_id (σ : AtomicSubst V) : σ.comp AtomicSubst.id = σ := by
  ext a; rfl

theorem comp_assoc (σ τ ρ : AtomicSubst V) : (σ.comp τ).comp ρ = σ.comp (τ.comp ρ) := by
  ext a; rfl

/-- Composition of a model `I` with an atomic substitution `σ`: `(I ∘ σ)(a) = I(σ(a))`
(`main.tex:262`). -/
@[expose] def applyModel (I : V → Bool) (σ : AtomicSubst V) : V → Bool :=
  fun v => (σ (.lit (v, true))).eval I

/-- Key evaluation identity: `a.eval (applyModel I σ) = (σ a).eval I` for all atoms `a`. -/
@[simp] theorem eval_applyModel (I : V → Bool) (σ : AtomicSubst V) (a : Atom V) :
    a.eval (applyModel I σ) = (σ a).eval I := by
  cases a with
  | top => simp
  | bot => simp
  | lit l =>
    rcases l with ⟨v, b⟩
    cases b
    · have h := σ.map_comp' (.lit (v, true))
      simp only [Atom.comp_lit, Std.Sat.Literal.negate, Bool.not_true] at h
      change (applyModel I σ v == false) = (σ (.lit (v, false))).eval I
      rw [show (applyModel I σ v == false) = !(applyModel I σ v) by cases applyModel I σ v <;> rfl]
      rw [applyModel, h, Atom.eval_comp]
    · simp [applyModel, Literal.eval]

/-- Evaluating a literal under `applyModel I σ`. -/
theorem eval_lit_applyModel (I : V → Bool) (σ : AtomicSubst V) (l : Literal V) :
    Literal.eval (applyModel I σ) l = (σ (.lit l)).eval I :=
  eval_applyModel I σ (.lit l)

@[simp] theorem applyModel_id (I : V → Bool) : applyModel I AtomicSubst.id = I := by
  funext v
  simp [applyModel, Literal.eval]

/-- Associativity of model-substitution composition: `(I ∘ σ) ∘ τ = I ∘ (σ ∘ τ)`. -/
theorem applyModel_comp (I : V → Bool) (σ τ : AtomicSubst V) :
    applyModel (applyModel I σ) τ = applyModel I (σ.comp τ) := by
  funext v
  simp [applyModel]

/-- Construct an atomic substitution from a finite mapping of variables to atoms
(`main.tex:269-271`). Variables outside the map's keys are mapped to themselves. -/
@[expose] def ofFinmap (m : V → Atom V)
    (hfin : { v : V | m v ≠ .lit (v, true) }.Finite) : AtomicSubst V where
  toFun
    | .top => .top
    | .bot => .bot
    | .lit (v, true) => m v
    | .lit (v, false) => (m v).comp
  map_top := rfl
  map_comp a := by
    cases a with
    | top => rfl
    | bot => rfl
    | lit l =>
      rcases l with ⟨v, b⟩
      cases b <;> simp [Std.Sat.Literal.negate]
  finite_support := by
    refine ((hfin.image (fun v => Atom.lit (v, true))).union
      (hfin.image (fun v => Atom.lit (v, false)))).subset ?_
    intro a ha
    cases a with
    | top => exact (ha rfl).elim
    | bot => exact (ha rfl).elim
    | lit l =>
      rcases l with ⟨v, b⟩
      cases b
      · refine Or.inr ⟨v, ?_, rfl⟩
        intro heq
        exact ha (by simp [heq, Std.Sat.Literal.negate])
      · exact Or.inl ⟨v, ha, rfl⟩

/-- Construct an atomic substitution from a finite list of `(variable, atom)` bindings
(first match wins; unmentioned variables map to themselves). -/
@[expose] def ofList [DecidableEq V] (bindings : List (V × Atom V)) : AtomicSubst V :=
  ofFinmap (fun v => (bindings.lookup v).getD (.lit (v, true))) <| by
    refine (bindings.map Prod.fst).finite_toSet.subset ?_
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv
    by_contra hnot
    have hnone : ∀ l : List (V × Atom V), v ∉ l.map Prod.fst → l.lookup v = none := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons p ps ih =>
        rcases p with ⟨k, a⟩
        intro hmem
        have hne : (v == k) = false := by
          simp only [beq_eq_false_iff_ne]
          intro hvp
          exact hmem (by simp [hvp])
        simp only [List.lookup, hne]
        exact ih fun h => hmem (by simp [h])
    exact hv (by rw [hnone bindings hnot]; rfl)

@[simp] theorem ofList_lit_true [DecidableEq V] (bindings : List (V × Atom V)) (v : V) :
    ofList bindings (.lit (v, true)) = (bindings.lookup v).getD (.lit (v, true)) := rfl

@[simp] theorem ofList_lit_false [DecidableEq V] (bindings : List (V × Atom V)) (v : V) :
    ofList bindings (.lit (v, false)) = ((bindings.lookup v).getD (.lit (v, true))).comp := rfl

end AtomicSubst

/-! ### Cube-to-Substitution Correspondence (`Q^\star`, `main.tex:322-328`) -/

namespace Cube

/-- The atomic substitution `Q^\star` associated to a cube `Q`: maps `l ∈ Q` to `⊤`,
`l̄ ∈ Q` to `⊥`, and all other literals to themselves (`main.tex:322-328`). -/
@[expose] def toSubst [DecidableEq V] (Q : Cube V) : AtomicSubst V where
  toFun
    | .top => .top
    | .bot => .bot
    | .lit l =>
      if l ∈ Q then .top
      else if Std.Sat.Literal.negate l ∈ Q then .bot
      else .lit l
  map_top := rfl
  map_comp a := by
    cases a with
    | top => rfl
    | bot => rfl
    | lit l =>
      simp only [Atom.comp_lit, negate_negate]
      by_cases hl : l ∈ Q
      · have hnl : Std.Sat.Literal.negate l ∉ Q := Q.consistent l hl
        simp [hl, hnl]
      · by_cases hnl : Std.Sat.Literal.negate l ∈ Q
        · simp [hl, hnl]
        · simp [hl, hnl]
  finite_support := by
    refine ((Q.lits.image Atom.lit ∪ Q.comp.lits.image Atom.lit).finite_toSet).subset ?_
    intro a ha
    cases a with
    | top => exact (ha rfl).elim
    | bot => exact (ha rfl).elim
    | lit l =>
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe]
      by_cases hl : l ∈ Q
      · exact Or.inl ⟨l, hl, rfl⟩
      · by_cases hnl : Std.Sat.Literal.negate l ∈ Q
        · refine Or.inr ⟨l, ?_, rfl⟩
          change l ∈ Q.comp
          rw [Cube.mem_comp]
          exact hnl
        · exact (ha (by simp [hl, hnl])).elim

theorem toSubst_lit_of_mem [DecidableEq V] {Q : Cube V} {l : Literal V} (hl : l ∈ Q) :
    Q.toSubst (.lit l) = .top := by
  change (if l ∈ Q then Atom.top
    else if Std.Sat.Literal.negate l ∈ Q then Atom.bot else Atom.lit l) = Atom.top
  rw [ite_eq_left hl]

theorem toSubst_lit_of_neg_mem [DecidableEq V] {Q : Cube V} {l : Literal V}
    (hnl : Std.Sat.Literal.negate l ∈ Q) :
    Q.toSubst (.lit l) = .bot := by
  have hl : l ∉ Q := fun h => Q.consistent l h hnl
  change (if l ∈ Q then Atom.top
    else if Std.Sat.Literal.negate l ∈ Q then Atom.bot else Atom.lit l) = Atom.bot
  rw [ite_eq_right hl, ite_eq_left hnl]

theorem toSubst_lit_of_not_mem [DecidableEq V] {Q : Cube V} {l : Literal V}
    (hl : l ∉ Q) (hnl : Std.Sat.Literal.negate l ∉ Q) :
    Q.toSubst (.lit l) = .lit l := by
  change (if l ∈ Q then Atom.top
    else if Std.Sat.Literal.negate l ∈ Q then Atom.bot else Atom.lit l) = Atom.lit l
  rw [ite_eq_right hl, ite_eq_right hnl]

/-- `Q^\star` fixes `l` to `⊤` iff `l ∈ Q`. -/
theorem toSubst_eq_top_iff [DecidableEq V] (Q : Cube V) (l : Literal V) :
    Q.toSubst (.lit l) = .top ↔ l ∈ Q := by
  by_cases hl : l ∈ Q
  · simp [toSubst_lit_of_mem hl, hl]
  · by_cases hnl : Std.Sat.Literal.negate l ∈ Q
    · simp [toSubst_lit_of_neg_mem hnl, hl]
    · simp [toSubst_lit_of_not_mem hl hnl, hl]

/-- `Q^\star` fixes `l` to `⊥` iff `l̄ ∈ Q`. -/
theorem toSubst_eq_bot_iff [DecidableEq V] (Q : Cube V) (l : Literal V) :
    Q.toSubst (.lit l) = .bot ↔ Std.Sat.Literal.negate l ∈ Q := by
  have h := toSubst_eq_top_iff Q (Std.Sat.Literal.negate l)
  rw [← Atom.comp_lit, AtomicSubst.map_comp', Atom.comp_eq_iff, Atom.comp_top] at h
  exact h

/-- `Q^\star` only maps literals to themselves or constants `{⊤, ⊥}`. -/
theorem toSubst_isConst [DecidableEq V] (Q : Cube V) (a : Atom V) :
    Q.toSubst a = a ∨ Q.toSubst a = .top ∨ Q.toSubst a = .bot := by
  cases a with
  | top => exact Or.inl rfl
  | bot => exact Or.inl rfl
  | lit l =>
    by_cases hl : l ∈ Q
    · exact Or.inr (Or.inl (toSubst_lit_of_mem hl))
    · by_cases hnl : Std.Sat.Literal.negate l ∈ Q
      · exact Or.inr (Or.inr (toSubst_lit_of_neg_mem hnl))
      · exact Or.inl (toSubst_lit_of_not_mem hl hnl)

/-- Predicate on atomic substitutions that map every atom either to itself or to a constant
`⊤` or `⊥` (`main.tex:322`). -/
@[expose] def IsConstSubst (σ : AtomicSubst V) : Prop :=
  ∀ a : Atom V, σ a = a ∨ σ a = .top ∨ σ a = .bot

/-- Bijection between cubes and constant-valued atomic substitutions (`main.tex:322-328`). -/
theorem toSubst_bijective [DecidableEq V] :
    Function.Bijective (fun Q : Cube V => (⟨Q.toSubst, Q.toSubst_isConst⟩ :
      { σ : AtomicSubst V // IsConstSubst σ })) := by
  constructor
  · intro Q R h
    have hsub : Q.toSubst = R.toSubst := congrArg Subtype.val h
    ext l
    change l ∈ Q ↔ l ∈ R
    rw [← toSubst_eq_top_iff Q l, ← toSubst_eq_top_iff R l, hsub]
  · rintro ⟨σ, hσ⟩
    have hfin : { l : Literal V | σ (.lit l) = .top }.Finite := by
      refine (σ.finite_support.preimage (fun _ _ _ _ h => Atom.lit.inj h)).subset ?_
      intro l hl
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, AtomicSubst.toFun_eq_coe] at hl ⊢
      rw [hl]
      simp
    refine ⟨⟨hfin.toFinset, ?_⟩, ?_⟩
    · intro l hl hneg
      rw [Set.Finite.mem_toFinset] at hl hneg
      have h1 := σ.map_comp' (.lit l)
      rw [Atom.comp_lit, hneg, hl, Atom.comp_top] at h1
      cases h1
    · apply Subtype.ext
      ext a
      change ({ lits := hfin.toFinset, consistent := _ } : Cube V).toSubst a = σ a
      cases a with
      | top => simp
      | bot => simp
      | lit l =>
        let Q : Cube V := ⟨hfin.toFinset, by
          intro x hx hnx
          rw [Set.Finite.mem_toFinset] at hx hnx
          have h1 := σ.map_comp' (.lit x)
          rw [Atom.comp_lit, hnx, hx, Atom.comp_top] at h1
          cases h1⟩
        change Q.toSubst (.lit l) = σ (.lit l)
        rcases hσ (.lit l) with hid | htop | hbot
        · have hl : l ∉ Q := by
            change l ∉ hfin.toFinset
            rw [Set.Finite.mem_toFinset]
            simp [hid]
          have hnl : Std.Sat.Literal.negate l ∉ Q := by
            change Std.Sat.Literal.negate l ∉ hfin.toFinset
            rw [Set.Finite.mem_toFinset]
            have h1 := σ.map_comp' (.lit l)
            rw [Atom.comp_lit, hid, Atom.comp_lit] at h1
            simp [h1]
          exact (toSubst_lit_of_not_mem hl hnl).trans hid.symm
        · have hl : l ∈ Q := by
            change l ∈ hfin.toFinset
            rw [Set.Finite.mem_toFinset]; exact htop
          exact (toSubst_lit_of_mem hl).trans htop.symm
        · have hnl : Std.Sat.Literal.negate l ∈ Q := by
            change Std.Sat.Literal.negate l ∈ hfin.toFinset
            rw [Set.Finite.mem_toFinset]
            have h1 := σ.map_comp' (.lit l)
            rw [Atom.comp_lit, hbot, Atom.comp_bot] at h1
            exact h1
          exact (toSubst_lit_of_neg_mem hnl).trans hbot.symm

end Cube

/-! ### Trivialization and Reducts (`main.tex:273-320`) -/

namespace AtomicSubst

/-- An atomic substitution `σ` *trivializes* a clause `C` if either:
(a) some literal `l ∈ C` has `σ(l) = ⊤`, or
(b) some two literals `l, k ∈ C` have `σ(l) = σ(k)̄` (`main.tex:274-279`). -/
@[expose] def Trivializes (σ : AtomicSubst V) (C : Clause V) : Prop :=
  (∃ l ∈ C, σ (.lit l) = .top) ∨ (∃ l ∈ C, ∃ k ∈ C, σ (.lit l) = (σ (.lit k)).comp)

instance instDecidableTrivializes [DecidableEq V] (σ : AtomicSubst V) (C : Clause V) :
    Decidable (σ.Trivializes C) :=
  inferInstanceAs (Decidable
    ((∃ l ∈ C.lits, σ (.lit l) = .top) ∨
      (∃ l ∈ C.lits, ∃ k ∈ C.lits, σ (.lit l) = (σ (.lit k)).comp)))

/-- No atomic substitution trivializes the empty clause. -/
@[simp] theorem not_trivializes_empty (σ : AtomicSubst V) : ¬ σ.Trivializes ∅ := by
  rintro (⟨l, hl, _⟩ | ⟨l, hl, _⟩) <;> exact Clause.notMem_empty l hl

/-- The identity atomic substitution never trivializes any (non-tautological) clause. -/
@[simp] theorem not_trivializes_id (C : Clause V) :
    ¬ (AtomicSubst.id : AtomicSubst V).Trivializes C := by
  rintro (⟨l, _, htop⟩ | ⟨l, hl, k, hk, hcomp⟩)
  · simp at htop
  · simp only [id_apply, Atom.comp_lit, Atom.lit.injEq] at hcomp
    subst hcomp
    exact C.notTaut k hk hl

/-- `Q^\star` trivializes `C` iff `Q ⊨ C` (`main.tex:413-416`). -/
theorem trivializes_cubeToSubst_iff [DecidableEq V] (Q : Cube V) (C : Clause V) :
    Q.toSubst.Trivializes C ↔ Q.EntailsClause C := by
  rw [Cube.entailsClause_iff_exists_mem]
  constructor
  · rintro (⟨l, hl, htop⟩ | ⟨l, hl, k, hk, hcomp⟩)
    · exact ⟨l, (Q.toSubst_eq_top_iff l).mp htop, hl⟩
    · rcases Q.toSubst_isConst (.lit k) with hk_id | hk_top | hk_bot
      · rcases Q.toSubst_isConst (.lit l) with hl_id | hl_top | hl_bot
        · rw [hl_id, hk_id, Atom.comp_lit] at hcomp
          have hlk : l = Std.Sat.Literal.negate k := Atom.lit.inj hcomp
          exact (C.notTaut k hk (hlk ▸ hl)).elim
        · exact ⟨l, (Q.toSubst_eq_top_iff l).mp hl_top, hl⟩
        · rw [hl_bot, hk_id, Atom.comp_lit] at hcomp
          cases hcomp
      · exact ⟨k, (Q.toSubst_eq_top_iff k).mp hk_top, hk⟩
      · rw [hk_bot, Atom.comp_bot] at hcomp
        exact ⟨l, (Q.toSubst_eq_top_iff l).mp hcomp, hl⟩
  · rintro ⟨l, hlQ, hlC⟩
    exact Or.inl ⟨l, hlC, Q.toSubst_lit_of_mem hlQ⟩

end AtomicSubst

namespace Clause

/-- Extract a literal from an atom when it is neither `⊤` nor `⊥`. -/
private def atomToLit? : Atom V → Option (Literal V)
  | .lit l => some l
  | .top => none
  | .bot => none

/-- The *reduct* `C|_σ` of a clause `C` by an atomic substitution `σ` that does not trivialize `C`
(`main.tex:285`). -/
@[expose] def reduct [DecidableEq V] (C : Clause V) (σ : AtomicSubst V)
    (h : ¬ σ.Trivializes C) : Clause V where
  lits := C.lits.biUnion fun l =>
    match σ (.lit l) with
    | .lit m => {m}
    | .top => ∅
    | .bot => ∅
  notTaut := by
    intro m hm hneg
    rw [Finset.mem_biUnion] at hm hneg
    obtain ⟨l₁, hl₁, hm₁⟩ := hm
    obtain ⟨l₂, hl₂, hm₂⟩ := hneg
    cases hσ₁ : σ (.lit l₁) with
    | top => simp [hσ₁] at hm₁
    | bot => simp [hσ₁] at hm₁
    | lit a =>
      rw [hσ₁, Finset.mem_singleton] at hm₁
      subst hm₁
      cases hσ₂ : σ (.lit l₂) with
      | top => simp [hσ₂] at hm₂
      | bot => simp [hσ₂] at hm₂
      | lit b =>
        rw [hσ₂, Finset.mem_singleton] at hm₂
        refine h (Or.inr ⟨l₁, hl₁, l₂, hl₂, ?_⟩)
        rw [hσ₁, hσ₂, Atom.comp_lit, ← hm₂, negate_negate]

/-- Characterization of literals belonging to `C|_σ`. -/
theorem mem_reduct_iff [DecidableEq V] {C : Clause V} {σ : AtomicSubst V}
    (h : ¬ σ.Trivializes C) {m : Literal V} :
    m ∈ C.reduct σ h ↔ ∃ l ∈ C, σ (.lit l) = .lit m := by
  simp only [mem_iff, reduct, Finset.mem_biUnion]
  constructor
  · rintro ⟨l, hl, hm⟩
    cases hσ : σ (.lit l) with
    | top => simp [hσ] at hm
    | bot => simp [hσ] at hm
    | lit a =>
      rw [hσ, Finset.mem_singleton] at hm
      exact ⟨l, hl, by rw [hσ, hm]⟩
  · rintro ⟨l, hl, hσ⟩
    exact ⟨l, hl, by simp [hσ]⟩

/-- The reduct of the empty clause is always the empty clause (`main.tex:766`). -/
@[simp] theorem reduct_empty [DecidableEq V] (σ : AtomicSubst V) :
    (∅ : Clause V).reduct σ (σ.not_trivializes_empty) = ∅ := by
  ext m
  change m ∈ (∅ : Clause V).reduct σ _ ↔ m ∈ (∅ : Clause V)
  rw [mem_reduct_iff]
  simp

/-- The reduct under the identity substitution is the clause itself. -/
@[simp] theorem reduct_id [DecidableEq V] (C : Clause V) :
    C.reduct AtomicSubst.id (AtomicSubst.not_trivializes_id C) = C := by
  ext m
  change m ∈ C.reduct AtomicSubst.id _ ↔ m ∈ C
  rw [mem_reduct_iff]
  simp

/-- Reduct of a clause under `C̄^\star` removes literals of `C` (`main.tex:414`). -/
theorem mem_reduct_comp_toSubst_iff [DecidableEq V] {C D : Clause V}
    (h : ¬ C.comp.toSubst.Trivializes D) {m : Literal V} :
    m ∈ D.reduct C.comp.toSubst h ↔ m ∈ D ∧ m ∉ C := by
  rw [mem_reduct_iff]
  constructor
  · rintro ⟨l, hlD, hσ⟩
    have hnot : l ∉ C.comp := fun hc => by
      rw [C.comp.toSubst_lit_of_mem hc] at hσ; cases hσ
    have hnegnot : Std.Sat.Literal.negate l ∉ C.comp := fun hc => by
      rw [C.comp.toSubst_lit_of_neg_mem hc] at hσ; cases hσ
    rw [C.comp.toSubst_lit_of_not_mem hnot hnegnot] at hσ
    obtain rfl := Atom.lit.inj hσ
    refine ⟨hlD, fun hmC => hnegnot ?_⟩
    rw [Clause.mem_comp, negate_negate]
    exact hmC
  · rintro ⟨hmD, hmC⟩
    have hmComp : m ∉ C.comp := fun hc =>
      h (Or.inl ⟨m, hmD, C.comp.toSubst_lit_of_mem hc⟩)
    have hnmComp : Std.Sat.Literal.negate m ∉ C.comp := by
      intro hmem
      rw [Clause.mem_comp, negate_negate] at hmem
      exact hmC hmem
    exact ⟨m, hmD, C.comp.toSubst_lit_of_not_mem hmComp hnmComp⟩

/-- Reduct of a clause under a singleton cube `⟨l⟩^\star` removes `l̄` when `l ∉ D`. -/
theorem reduct_singleton_cube [DecidableEq V] {l : Literal V} {D : Clause V}
    (h : ¬ (Cube.singleton l).toSubst.Trivializes D) :
    D.reduct (Cube.singleton l).toSubst h = D.erase (Std.Sat.Literal.negate l) := by
  have hlD : l ∉ D := fun hmem =>
    h (Or.inl ⟨l, hmem, Cube.toSubst_lit_of_mem (Cube.mem_singleton.mpr rfl)⟩)
  ext m
  change m ∈ D.reduct (Cube.singleton l).toSubst h ↔ m ∈ D.erase (Std.Sat.Literal.negate l)
  rw [mem_reduct_iff, mem_erase]
  constructor
  · rintro ⟨k, hkD, hσ⟩
    have hkl : k ≠ l := fun heq => hlD (heq ▸ hkD)
    have hknl : k ≠ Std.Sat.Literal.negate l := by
      intro heq
      have hneg : Std.Sat.Literal.negate k ∈ Cube.singleton l := by
        simp [heq]
      rw [Cube.toSubst_lit_of_neg_mem hneg] at hσ
      cases hσ
    have hnot : k ∉ Cube.singleton l := by simpa using hkl
    have hnegnot : Std.Sat.Literal.negate k ∉ Cube.singleton l := by
      simp only [Cube.mem_singleton]
      intro heq
      exact hknl (by rw [← heq, negate_negate])
    rw [Cube.toSubst_lit_of_not_mem hnot hnegnot] at hσ
    obtain rfl := Atom.lit.inj hσ
    exact ⟨hknl, hkD⟩
  · rintro ⟨hmne, hmD⟩
    have hnot : m ∉ Cube.singleton l := by
      simp only [Cube.mem_singleton]
      exact fun heq => hlD (heq ▸ hmD)
    have hnegnot : Std.Sat.Literal.negate m ∉ Cube.singleton l := by
      simp only [Cube.mem_singleton]
      intro heq
      exact hmne (by rw [← heq, negate_negate])
    exact ⟨m, hmD, Cube.toSubst_lit_of_not_mem hnot hnegnot⟩

/-- Optional reduct `C.reduct? σ`: `none` when `σ` trivializes `C`, `some (C.reduct σ h)`
otherwise. -/
@[expose] def reduct? [DecidableEq V] (C : Clause V) (σ : AtomicSubst V) : Option (Clause V) :=
  if h : σ.Trivializes C then none else some (C.reduct σ h)

end Clause

namespace CNFFormula

/-- The *reduct* `F|_σ = { C|_σ | C ∈ F and σ does not trivialize C }` of a CNF formula
(`main.tex:286`). -/
@[expose] def reduct [DecidableEq V] (F : CNFFormula V) (σ : AtomicSubst V) : CNFFormula V :=
  F.biUnion fun C =>
    if h : σ.Trivializes C then ∅ else {C.reduct σ h}

/-- Membership in `F|_σ`. -/
theorem mem_reduct_iff [DecidableEq V] {F : CNFFormula V} {σ : AtomicSubst V} {E : Clause V} :
    E ∈ F.reduct σ ↔ ∃ C ∈ F, ∃ h : ¬ σ.Trivializes C, C.reduct σ h = E := by
  simp only [reduct, Finset.mem_biUnion]
  constructor
  · rintro ⟨C, hC, hE⟩
    by_cases htriv : σ.Trivializes C
    · simp [htriv] at hE
    · simp only [htriv, ↓reduceDIte, Finset.mem_singleton] at hE
      exact ⟨C, hC, htriv, hE.symm⟩
  · rintro ⟨C, hC, hnt, rfl⟩
    exact ⟨C, hC, by simp [hnt]⟩

end CNFFormula

/-! ### Lemma 1 (`lem:reduct`, `main.tex:289-320`) -/

/-- **Lemma 1(ii)** (`itm:reduct:clause`, `main.tex:297-300`):
If `σ` does not trivialize `C`, then `I ∘ σ ⊨ C` iff `I ⊨ C|_σ` for all models `I`. -/
theorem sat_applySubst_clause_iff [DecidableEq V] (C : Clause V) (σ : AtomicSubst V)
    (h : ¬ σ.Trivializes C) (I : V → Bool) :
    C.Sat (AtomicSubst.applyModel I σ) ↔ (C.reduct σ h).Sat I := by
  constructor
  · rintro ⟨l, hl, hI⟩
    rw [AtomicSubst.eval_lit_applyModel] at hI
    cases hσ : σ (.lit l) with
    | top => exact (h (Or.inl ⟨l, hl, hσ⟩)).elim
    | bot => rw [hσ] at hI; simp at hI
    | lit m =>
      rw [hσ] at hI
      exact ⟨m, (Clause.mem_reduct_iff h).mpr ⟨l, hl, hσ⟩, hI⟩
  · rintro ⟨m, hm, hI⟩
    obtain ⟨l, hl, hσ⟩ := (Clause.mem_reduct_iff h).mp hm
    refine ⟨l, hl, ?_⟩
    rw [AtomicSubst.eval_lit_applyModel, hσ]
    exact hI

/-- **Lemma 1(i)** (`itm:reduct:trivial`, `main.tex:294-296`):
`σ` trivializes `C` iff `I ∘ σ ⊨ C` for all models `I`. -/
theorem trivializes_iff_forall_sat (C : Clause V) (σ : AtomicSubst V) :
    σ.Trivializes C ↔ ∀ I : V → Bool, C.Sat (AtomicSubst.applyModel I σ) := by
  classical
  constructor
  · rintro (⟨l, hl, htop⟩ | ⟨l, hl, k, hk, hcomp⟩) I
    · refine ⟨l, hl, ?_⟩
      rw [AtomicSubst.eval_lit_applyModel, htop]
      rfl
    · cases hval : (σ (.lit k)).eval I
      · refine ⟨l, hl, ?_⟩
        rw [AtomicSubst.eval_lit_applyModel, hcomp, Atom.eval_comp, hval]
        rfl
      · refine ⟨k, hk, ?_⟩
        rw [AtomicSubst.eval_lit_applyModel, hval]
  · intro hall
    by_contra hnt
    obtain ⟨I, hI⟩ := (C.reduct σ hnt).exists_not_sat
    exact hI ((sat_applySubst_clause_iff C σ hnt I).mp (hall I))

/-- **Lemma 1(iii)** (`itm:reduct:cnf`, `main.tex:301-303`):
`I ∘ σ ⊨ F` iff `I ⊨ F|_σ` for all models `I`. -/
theorem sat_applySubst_cnf_iff [DecidableEq V] (F : CNFFormula V) (σ : AtomicSubst V)
    (I : V → Bool) :
    F.Sat (AtomicSubst.applyModel I σ) ↔ (F.reduct σ).Sat I := by
  constructor
  · intro hF E hE
    obtain ⟨C, hC, hnt, rfl⟩ := CNFFormula.mem_reduct_iff.mp hE
    exact (sat_applySubst_clause_iff C σ hnt I).mp (hF C hC)
  · intro hF C hC
    by_cases htriv : σ.Trivializes C
    · exact (trivializes_iff_forall_sat C σ).mp htriv I
    · exact (sat_applySubst_clause_iff C σ htriv I).mpr
        (hF _ (CNFFormula.mem_reduct_iff.mpr ⟨C, hC, htriv, rfl⟩))

end Papers.arxiv_2307_12098
