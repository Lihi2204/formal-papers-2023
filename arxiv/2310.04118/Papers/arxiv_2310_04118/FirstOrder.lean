module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2310_04118.Semiring

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.PNat.Interval

/-!
# Relational Databases, Positive First-Order Logic (`FO⁺`), and Conjunctive Queries

This module formalizes the relational database setting and query languages from Sections 2–6 and
Appendices A–C of `arXiv:2310.04118`:

- `ConstSym`, `Vocab`, `Database` (`Finsupp`-backed `K`-relations over `ℕ+`), `Database.size`,
  `Database.maxVal`, `Database.boolDb`, `Database.ofBoolDb`, single-tuple updates `DbUpdate`.
- `FOAtom`, `FOFormula` (`FO⁺`), `FOEqFormula` (`FO⁺_=`), safety, free/all variables,
  provenance semiring semantics `evalFormula` and `evalEqFormula`, and the `db.maxVal` support
  bound theorem.
- Queries: `FOQuery`, `FOEqQuery`, `CQ` (prenex conjunctive queries), `CQNotIneq`, `IsBinary`,
  `IsFO2` (`FO^∧_2`), `IsSimpleFO2` (`simple-FO^∧_2`), `IsHierFO2` (`h-FO^∧_2`).
- Structural properties of CQs: `CQ.IsAcyclic` (existence of a join tree), `CQ.IsFreeConnex`,
  `CQ.IsQHierarchical`, `CQ.split`, `CQ.IsSelfJoinFree`, `CQ.IsConstantDisjoint`,
  `CQ.IsAtomConsistent`, `CQ.atomicReduce`.
-/

namespace Papers.arxiv_2310_04118

public section

/-- First-order variables, canonically ordered by `<` on `ℕ`. -/
public abbrev Var := ℕ

/-- Constant symbols in a relational vocabulary: the distinguished symbol `1` together with named
constant symbols `c : C`. -/
public inductive ConstSym (C : Type*) where
  | one : ConstSym C
  | sym (c : C) : ConstSym C
  deriving DecidableEq, Repr

/-- A relational vocabulary over relation symbols `R` (with fixed global arity `arity : R → ℕ`)
and constant symbols `ConstSym C`. -/
public structure Vocab {R : Type*} (arity : R → ℕ) (C : Type*) [DecidableEq R] [DecidableEq C] where
  /-- Finite set of relation symbols in the vocabulary. -/
  rels : Finset R
  /-- Finite set of constant symbols in the vocabulary. -/
  consts : Finset (ConstSym C)
  /-- The distinguished constant symbol `1` always belongs to the vocabulary. -/
  one_mem : ConstSym.one ∈ consts

namespace Vocab

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C]

/-- Extend a vocabulary `Voc` by a fresh output relation symbol `H`. -/
@[expose] public def extend (Voc : Vocab arity C) (H : R) : Vocab arity C where
  rels := insert H Voc.rels
  consts := Voc.consts
  one_mem := Voc.one_mem

end Vocab

/-- A `K`-database over vocabulary `Voc`: assigns a `ℕ+` value to every constant symbol (with
`1 ↦ 1`) and a finitely-supported `K`-relation `(Fin (arity r) → ℕ+) →₀ K` to every relation
symbol. -/
@[ext]
public structure Database (K : Type*) [Zero K] {R C : Type*} {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] (Voc : Vocab arity C) where
  /-- Value in `ℕ+` assigned to each constant symbol in `Voc`. -/
  constVal : ∀ c : ConstSym C, c ∈ Voc.consts → ℕ+
  /-- The distinguished constant symbol `1` always maps to `1`. -/
  constVal_one : constVal .one Voc.one_mem = 1
  /-- Finitely supported `K`-relation assigned to each relation symbol in `Voc`. -/
  relVal : ∀ (r : R), r ∈ Voc.rels → (Fin (arity r) → ℕ+) →₀ K

namespace Database

variable {K R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-- Sparse encoding size `‖db‖` of a database `db` (`appendix-upper-lower-bounds-enum-defs.tex`). -/
@[expose] public def size [Zero K] (db : Database K Voc) : ℕ :=
  (Voc.rels.attach.sum fun r => (arity r.1 + 1) * (db.relVal r.1 r.2).support.card) +
    Voc.consts.card

/-- Upper bound `maxVal db : ℕ+` exceeding all constant interpretations and all active-domain
values appearing in nonzero tuples of `db`. -/
@[expose] public def maxVal [Zero K] (db : Database K Voc) : ℕ+ :=
  let constMax : ℕ+ := Voc.consts.attach.sup' ⟨⟨.one, Voc.one_mem⟩, Finset.mem_attach _ _⟩
    fun c => db.constVal c.1 c.2
  let relMax : ℕ+ := Voc.rels.attach.fold max 1 fun r =>
    (db.relVal r.1 r.2).support.fold max 1 fun t =>
      (Finset.univ : Finset (Fin (arity r.1))).fold max 1 fun i => t i
  max constMax relMax

public theorem constVal_le_maxVal [Zero K] (db : Database K Voc) (c : ConstSym C)
    (hc : c ∈ Voc.consts) : db.constVal c hc ≤ db.maxVal := by
  refine le_trans ?_ (le_max_left _ _)
  exact Finset.le_sup' (f := fun c : {x // x ∈ Voc.consts} => db.constVal c.1 c.2)
    (Finset.mem_attach _ ⟨c, hc⟩)

private theorem le_fold_max {α : Type*} (s : Finset α) (b : ℕ+) (f : α → ℕ+) {a : α}
    (ha : a ∈ s) : f a ≤ s.fold max b f := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd ha (Finset.notMem_empty _)
  | insert x s hx ih =>
    rw [Finset.fold_insert hx]
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact le_max_left _ _
    · exact le_trans (ih has) (le_max_right _ _)

public theorem tuple_le_maxVal [Zero K] (db : Database K Voc) {r : R} (hr : r ∈ Voc.rels)
    {t : Fin (arity r) → ℕ+} (ht : db.relVal r hr t ≠ 0) (i : Fin (arity r)) :
    t i ≤ db.maxVal := by
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_fold_max Voc.rels.attach 1 _ (Finset.mem_attach _ ⟨r, hr⟩))
  refine le_trans ?_ (le_fold_max (db.relVal r hr).support 1 _ (Finsupp.mem_support_iff.mpr ht))
  exact le_fold_max Finset.univ 1 t (Finset.mem_univ i)

/-- Extend a database `db` over `Voc` by assigning relation `relH` to a fresh symbol `H`. -/
@[expose] public def extend [Zero K] (db : Database K Voc) (H : R) (_hH : H ∉ Voc.rels)
    (relH : (Fin (arity H) → ℕ+) →₀ K) : Database K (Voc.extend H) where
  constVal := db.constVal
  constVal_one := db.constVal_one
  relVal r hr :=
    if hEq : r = H then
      hEq ▸ relH
    else
      db.relVal r (Finset.mem_of_mem_insert_of_ne hr hEq)

/-- Boolean support database `Bool(db)` obtained from a `K`-database `db`. -/
@[expose] public noncomputable def boolDb [Zero K] (db : Database K Voc) :
    Database BoolSemiring Voc where
  constVal := db.constVal
  constVal_one := db.constVal_one
  relVal r hr :=
    (db.relVal r hr).mapRange BoolSemiring.ofSemiring
      (BoolSemiring.ofSemiring_eq_zero_iff (0 : K) |>.mpr rfl)

/-- `K`-version of a Boolean database, mapping `true ↦ 1` and `false ↦ 0`. -/
@[expose] public noncomputable def ofBoolDb (K : Type*) [Zero K] [One K]
    (db : Database BoolSemiring Voc) : Database K Voc where
  constVal := db.constVal
  constVal_one := db.constVal_one
  relVal r hr :=
    (db.relVal r hr).mapRange (BoolSemiring.toSemiring K) (BoolSemiring.toSemiring_zero K)

public theorem boolDb_relVal_apply [Zero K] (db : Database K Voc) {r : R} (hr : r ∈ Voc.rels)
    (t : Fin (arity r) → ℕ+) :
    db.boolDb.relVal r hr t = BoolSemiring.ofSemiring (db.relVal r hr t) := rfl

public theorem ofBoolDb_relVal_apply (K : Type*) [Zero K] [One K]
    (db : Database BoolSemiring Voc) {r : R} (hr : r ∈ Voc.rels) (t : Fin (arity r) → ℕ+) :
    (db.ofBoolDb K).relVal r hr t = BoolSemiring.toSemiring K (db.relVal r hr t) := rfl

public theorem size_boolDb [Zero K] (db : Database K Voc) : db.boolDb.size = db.size := by
  classical
  simp only [size, add_left_inj]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  congr 1
  ext t
  simp [boolDb, Finsupp.mem_support_iff, BoolSemiring.ofSemiring_eq_zero_iff]

public theorem size_ofBoolDb (K : Type*) [Zero K] [One K] [NeZero (1 : K)]
    (db : Database BoolSemiring Voc) : (db.ofBoolDb K).size = db.size := by
  classical
  simp only [size, add_left_inj]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  congr 1
  ext t
  simp only [ofBoolDb, Finsupp.mem_support_iff, Finsupp.mapRange_apply]
  rcases BoolSemiring.eq_zero_or_eq_one (db.relVal r.1 r.2 t) with h | h <;>
    simp [h, one_ne_zero]

/-- Single-tuple update (insertion or deletion) to a `K`-database over `Voc`. -/
public inductive Update (K : Type*) (Voc : Vocab arity C) where
  | insert (r : R) (hr : r ∈ Voc.rels) (t : Fin (arity r) → ℕ+) (k : K) : Update K Voc
  | delete (r : R) (hr : r ∈ Voc.rels) (t : Fin (arity r) → ℕ+) : Update K Voc

/-- Apply a single-tuple update `u` to `db`, returning `db + u`. -/
@[expose] public noncomputable def applyUpdate [AddZeroClass K] (db : Database K Voc)
    (u : Update K Voc) : Database K Voc := by
  classical
  exact match u with
  | .insert r₀ hr₀ t₀ k =>
    { constVal := db.constVal
      constVal_one := db.constVal_one
      relVal r hr :=
        if hEq : r = r₀ then
          hEq ▸ ((db.relVal r₀ hr₀) + Finsupp.single t₀ k)
        else db.relVal r hr }
  | .delete r₀ hr₀ t₀ =>
    { constVal := db.constVal
      constVal_one := db.constVal_one
      relVal r hr :=
        if hEq : r = r₀ then
          hEq ▸ ((db.relVal r₀ hr₀).erase t₀)
        else db.relVal r hr }

/-- Active-domain bound: every data value in every nonzero tuple of `db` is at most `M`. -/
@[expose] public def ActiveDomainBounded [Zero K] (M : ℕ+) (db : Database K Voc) : Prop :=
  ∀ (r : R) (hr : r ∈ Voc.rels) (t : Fin (arity r) → ℕ+),
    db.relVal r hr t ≠ 0 → ∀ i : Fin (arity r), t i ≤ M

/-- An update `u` is bounded by `M` if every data value in its tuple is at most `M`. -/
@[expose] public def Update.Bounded (M : ℕ+) : Update K Voc → Prop
  | .insert _ _ t _ => ∀ i, t i ≤ M
  | .delete _ _ t => ∀ i, t i ≤ M

end Database

/-- Positive first-order (`FO⁺`) formulas over relation arities `arity : R → ℕ` and constant symbols
`ConstSym C`. -/
public inductive FOFormula {R : Type*} (arity : R → ℕ) (C : Type*) where
  | rel (r : R) (args : Fin (arity r) → Var) : FOFormula arity C
  | le (x : Var) (c : ConstSym C) : FOFormula arity C
  | and (φ₁ φ₂ : FOFormula arity C) : FOFormula arity C
  | or (φ₁ φ₂ : FOFormula arity C) : FOFormula arity C
  | ex (y : Var) (φ : FOFormula arity C) : FOFormula arity C

/-- Positive first-order formulas with equality (`FO⁺_=`). -/
public inductive FOEqFormula {R : Type*} (arity : R → ℕ) (C : Type*) where
  | rel (r : R) (args : Fin (arity r) → Var) : FOEqFormula arity C
  | le (x : Var) (c : ConstSym C) : FOEqFormula arity C
  | eq (x y : Var) : FOEqFormula arity C
  | and (φ₁ φ₂ : FOEqFormula arity C) : FOEqFormula arity C
  | or (φ₁ φ₂ : FOEqFormula arity C) : FOEqFormula arity C
  | ex (y : Var) (φ : FOEqFormula arity C) : FOEqFormula arity C

namespace FOFormula

variable {R C : Type*} {arity : R → ℕ}

/-- Free variables of an `FO⁺` formula. -/
@[expose] public def freeVars : FOFormula arity C → Finset Var
  | .rel _ args => Finset.univ.image args
  | .le x _ => {x}
  | .and φ₁ φ₂ => φ₁.freeVars ∪ φ₂.freeVars
  | .or φ₁ φ₂ => φ₁.freeVars ∪ φ₂.freeVars
  | .ex y φ => φ.freeVars.erase y

/-- All variables (free or bound) occurring in an `FO⁺` formula. -/
@[expose] public def allVars : FOFormula arity C → Finset Var
  | .rel _ args => Finset.univ.image args
  | .le x _ => {x}
  | .and φ₁ φ₂ => φ₁.allVars ∪ φ₂.allVars
  | .or φ₁ φ₂ => φ₁.allVars ∪ φ₂.allVars
  | .ex y φ => insert y φ.allVars

/-- Embed an `FO⁺` formula into `FO⁺_=`. -/
@[expose] public def toEq : FOFormula arity C → FOEqFormula arity C
  | .rel r args => .rel r args
  | .le x c => .le x c
  | .and φ₁ φ₂ => .and φ₁.toEq φ₂.toEq
  | .or φ₁ φ₂ => .or φ₁.toEq φ₂.toEq
  | .ex y φ => .ex y φ.toEq

/-- Safety: in every disjunction `φ₁ ∨ φ₂`, `freeVars φ₁ = freeVars φ₂`. -/
@[expose] public def IsSafe : FOFormula arity C → Prop
  | .rel _ _ => True
  | .le _ _ => True
  | .and φ₁ φ₂ => φ₁.IsSafe ∧ φ₂.IsSafe
  | .or φ₁ φ₂ => φ₁.IsSafe ∧ φ₂.IsSafe ∧ φ₁.freeVars = φ₂.freeVars
  | .ex _ φ => φ.IsSafe

/-- All relation and constant symbols in `φ` belong to vocabulary `Voc`. -/
@[expose] public def OverVoc [DecidableEq R] [DecidableEq C] (Voc : Vocab arity C) :
    FOFormula arity C → Prop
  | .rel r _ => r ∈ Voc.rels
  | .le _ c => c ∈ Voc.consts
  | .and φ₁ φ₂ => φ₁.OverVoc Voc ∧ φ₂.OverVoc Voc
  | .or φ₁ φ₂ => φ₁.OverVoc Voc ∧ φ₂.OverVoc Voc
  | .ex _ φ => φ.OverVoc Voc

/-- Every relational atom occurring in `φ` has arity at most 2. -/
@[expose] public def IsBinary : FOFormula arity C → Prop
  | .rel r _ => arity r ≤ 2
  | .le _ _ => True
  | .and φ₁ φ₂ => φ₁.IsBinary ∧ φ₂.IsBinary
  | .or φ₁ φ₂ => φ₁.IsBinary ∧ φ₂.IsBinary
  | .ex _ φ => φ.IsBinary

/-- `FO^∧`: conjunctive `FO⁺` formulas (no disjunction). -/
@[expose] public def IsConj : FOFormula arity C → Prop
  | .rel _ _ => True
  | .le _ _ => True
  | .and φ₁ φ₂ => φ₁.IsConj ∧ φ₂.IsConj
  | .or _ _ => False
  | .ex _ φ => φ.IsConj

public theorem IsConj.isSafe {φ : FOFormula arity C} (h : φ.IsConj) : φ.IsSafe := by
  induction φ with
  | rel _ _ => trivial
  | le _ _ => trivial
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ => exact False.elim h
  | ex _ _ ih => exact ih h

/-- `FO^∧_2`: binary conjunctive formulas using at most 2 variables in total (free or bound). -/
@[expose] public def IsFO2 (φ : FOFormula arity C) : Prop :=
  φ.IsConj ∧ φ.IsBinary ∧ φ.allVars.card ≤ 2

/-- `simple-FO^∧_2` (`def:simple-fo`): generated by binary atoms, `∃ y. φ`, and equal-free-var
conjunctions `φ₁ ∧ φ₂` (`freeVars φ₁ = freeVars φ₂`), using at most 2 variables in total. -/
public inductive IsSimpleFO2Core : FOFormula arity C → Prop where
  | rel {r : R} {args : Fin (arity r) → Var} (hb : arity r ≤ 2) :
      IsSimpleFO2Core (.rel r args)
  | le (x : Var) (c : ConstSym C) : IsSimpleFO2Core (.le x c)
  | ex {y : Var} {φ : FOFormula arity C} (h : IsSimpleFO2Core φ) : IsSimpleFO2Core (.ex y φ)
  | and {φ₁ φ₂ : FOFormula arity C} (h₁ : IsSimpleFO2Core φ₁) (h₂ : IsSimpleFO2Core φ₂)
      (heq : φ₁.freeVars = φ₂.freeVars) : IsSimpleFO2Core (.and φ₁ φ₂)

/-- `simple-FO^∧_2` (`def:simple-fo`): `IsSimpleFO2Core` and `allVars.card ≤ 2`. -/
@[expose] public def IsSimpleFO2 (φ : FOFormula arity C) : Prop :=
  IsSimpleFO2Core φ ∧ φ.allVars.card ≤ 2

/-- Conjunction of a nonempty list of `FO⁺` formulas. -/
@[expose] public def bigAnd : List (FOFormula arity C) → FOFormula arity C
  | [] => .le 0 .one
  | [φ] => φ
  | φ :: ψ :: rest => .and φ (bigAnd (ψ :: rest))

/-- `h-FO^∧_2` (`def:foTwoH`): hierarchical conjunctions of `simple-FO^∧_2` formulas using at most
2 variables in total. -/
@[expose] public def IsHierFO2 (φ : FOFormula arity C) : Prop :=
  ∃ fs : List (FOFormula arity C), fs ≠ [] ∧ φ = bigAnd fs ∧
    (∀ f ∈ fs, IsSimpleFO2 f) ∧ φ.allVars.card ≤ 2 ∧
    ∀ x y : Var, x ∈ φ.freeVars → y ∈ φ.freeVars →
      (∀ f ∈ fs, x ∈ f.freeVars → y ∈ f.freeVars) ∨
      (∀ f ∈ fs, y ∈ f.freeVars → x ∈ f.freeVars) ∨
      (∀ f ∈ fs, ¬ (x ∈ f.freeVars ∧ y ∈ f.freeVars))

/-- Provenance semiring semantics `⌈φ⌉_db(ν)` of an `FO⁺` formula (`sections-preliminaries.tex`). -/
@[expose] public noncomputable def eval {K : Type*} [CommSemiring K] [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (db : Database K Voc) :
    FOFormula arity C → (Var → ℕ+) → K
  | .rel r args, ν =>
    if hr : r ∈ Voc.rels then db.relVal r hr (ν ∘ args) else 0
  | .le x c, ν =>
    if hc : c ∈ Voc.consts then (if ν x ≤ db.constVal c hc then 1 else 0) else 0
  | .and φ₁ φ₂, ν => eval db φ₁ ν * eval db φ₂ ν
  | .or φ₁ φ₂, ν => eval db φ₁ ν + eval db φ₂ ν
  | .ex y φ, ν =>
    if y ∈ φ.freeVars then
      ∑ᶠ d : ℕ+, eval db φ (Function.update ν y d)
    else
      eval db φ ν

public theorem eval_congr {K : Type*} [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) {φ : FOFormula arity C} {ν₁ ν₂ : Var → ℕ+}
    (h : ∀ x ∈ φ.freeVars, ν₁ x = ν₂ x) :
    eval db φ ν₁ = eval db φ ν₂ := by
  induction φ generalizing ν₁ ν₂ with
  | rel r args =>
    simp only [eval]
    split_ifs with hr
    · congr 1
      ext i
      exact h (args i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · rfl
  | le x c =>
    simp only [eval]
    rw [h x (Finset.mem_singleton_self x)]
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [eval]
    rw [ih₁ (fun x hx => h x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx => h x (Finset.mem_union_right _ hx))]
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [eval]
    rw [ih₁ (fun x hx => h x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx => h x (Finset.mem_union_right _ hx))]
  | ex y φ ih =>
    simp only [eval]
    split_ifs with hy
    · refine finsum_congr fun d => ih fun x hx => ?_
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [Function.update_of_ne hxy]
        exact h x (Finset.mem_erase.mpr ⟨hxy, hx⟩)
    · refine ih fun x hx => h x (Finset.mem_erase.mpr ⟨fun hxy => hy (hxy ▸ hx), hx⟩)

/-- Every safe `FO⁺` formula over `Voc` has support bounded coordinate-wise by `db.maxVal`. -/
public theorem eval_eq_zero_of_gt_maxVal {K : Type*} [CommSemiring K] [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (db : Database K Voc) {φ : FOFormula arity C}
    (hsafe : φ.IsSafe) {ν : Var → ℕ+} {x : Var} (hx : x ∈ φ.freeVars) (hgt : db.maxVal < ν x) :
    eval db φ ν = 0 := by
  induction φ generalizing ν x with
  | rel r args =>
    simp only [eval]
    split_ifs with hr
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      by_contra hne
      have hle := db.tuple_le_maxVal hr hne i
      exact not_lt_of_ge hle hgt
    · rfl
  | le y c =>
    have rfl' : x = y := Finset.mem_singleton.mp hx
    subst rfl'
    simp only [eval]
    split_ifs with hc hle
    · exact absurd (lt_of_le_of_lt hle (lt_of_le_of_lt (db.constVal_le_maxVal c hc) hgt))
        (lt_irrefl _)
    · rfl
    · rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [eval]
    rcases Finset.mem_union.mp hx with h₁ | h₂
    · rw [ih₁ hsafe.1 h₁ hgt, zero_mul]
    · rw [ih₂ hsafe.2 h₂ hgt, mul_zero]
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [eval]
    have hx₁ : x ∈ φ₁.freeVars := by
      rcases Finset.mem_union.mp hx with h | h
      · exact h
      · exact hsafe.2.2 ▸ h
    have hx₂ : x ∈ φ₂.freeVars := hsafe.2.2 ▸ hx₁
    rw [ih₁ hsafe.1 hx₁ hgt, ih₂ hsafe.2.1 hx₂ hgt, add_zero]
  | ex y φ ih =>
    simp only [eval]
    have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
    have hxφ : x ∈ φ.freeVars := (Finset.mem_erase.mp hx).2
    split_ifs with hy
    · have hzero : ∀ d : ℕ+, eval db φ (Function.update ν y d) = 0 := fun d =>
        ih hsafe hxφ (by simpa [Function.update_of_ne hxy] using hgt)
      simp [hzero]
    · exact ih hsafe hxφ hgt

/-- Existential quantification in a safe `FO⁺` formula reduces to an explicit finite sum over
`Fin db.maxVal`. -/
public theorem eval_ex_eq_sum {K : Type*} [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) {y : Var} {φ : FOFormula arity C}
    (hsafe : φ.IsSafe) (hy : y ∈ φ.freeVars) (ν : Var → ℕ+) :
    eval db (.ex y φ) ν =
      ∑ d : Fin db.maxVal, eval db φ (Function.update ν y ⟨d.val + 1, Nat.succ_pos _⟩) := by
  simp only [eval, hy, ↓reduceIte]
  let f : Fin db.maxVal → ℕ+ := fun d => ⟨d.val + 1, Nat.succ_pos _⟩
  have hsupp : Function.support (fun d : ℕ+ => eval db φ (Function.update ν y d)) ⊆
      ((Finset.univ.image f : Finset ℕ+) : Set ℕ+) := by
    intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    have hle : d ≤ db.maxVal := by
      by_contra hgt
      push Not at hgt
      exact hd (eval_eq_zero_of_gt_maxVal db hsafe hy (by simpa using hgt))
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ?_)
    have hlt : d.val - 1 < (db.maxVal : ℕ) := by
      have hpos := d.pos; have hle' : (d : ℕ) ≤ db.maxVal := hle; omega
    refine ⟨⟨d.val - 1, hlt⟩, Finset.mem_univ _, ?_⟩
    apply PNat.eq
    have hpos := d.pos
    change d.val - 1 + 1 = d.val
    omega
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image]
  intro a _ b _ heq
  apply Fin.ext
  have := congrArg PNat.val heq
  dsimp [f] at this
  omega

/-- Semantic equivalence of two `FO⁺` formulas over vocabulary `Voc` and semiring `K`. -/
@[expose] public def Equiv (K : Type*) [CommSemiring K] [DecidableEq R] [DecidableEq C]
    (Voc : Vocab arity C) (φ₁ φ₂ : FOFormula arity C) : Prop :=
  φ₁.freeVars = φ₂.freeVars ∧
    ∀ (db : Database K Voc) (ν : Var → ℕ+), eval db φ₁ ν = eval db φ₂ ν

/-- Existential quantification over a list of variables. -/
@[expose] public def exList : List Var → FOFormula arity C → FOFormula arity C
  | [], φ => φ
  | y :: ys, φ => .ex y (exList ys φ)

public theorem exList_freeVars (ys : List Var) (φ : FOFormula arity C) :
    (exList ys φ).freeVars = φ.freeVars \ ys.toFinset := by
  induction ys with
  | nil => simp [exList]
  | cons y ys ih =>
    simp only [exList, freeVars, ih, List.toFinset_cons]
    ext v
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset, not_or]
    tauto

public theorem exList_isSafe {ys : List Var} {φ : FOFormula arity C} (h : φ.IsSafe) :
    (exList ys φ).IsSafe := by
  induction ys with
  | nil => exact h
  | cons _ _ ih => exact ih

/-- Substitution of a variable `a ↦ b` inside an `FO⁺` formula (for renaming). -/
@[expose] public def renameVar (f : Var → Var) : FOFormula arity C → FOFormula arity C
  | .rel r args => .rel r (f ∘ args)
  | .le x c => .le (f x) c
  | .and φ₁ φ₂ => .and (φ₁.renameVar f) (φ₂.renameVar f)
  | .or φ₁ φ₂ => .or (φ₁.renameVar f) (φ₂.renameVar f)
  | .ex y φ => .ex (f y) (φ.renameVar f)

public theorem eval_renameVar_of_bijective {K : Type*} [CommSemiring K] [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (db : Database K Voc) {f : Var → Var}
    (hf : Function.Bijective f) (φ : FOFormula arity C) (ν : Var → ℕ+) :
    eval db (φ.renameVar f) ν = eval db φ (ν ∘ f) := by
  induction φ generalizing ν with
  | rel r args =>
    simp only [renameVar, eval]
    split_ifs <;> rfl
  | le x c => simp [renameVar, eval]
  | and φ₁ φ₂ ih₁ ih₂ => simp [renameVar, eval, ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ => simp [renameVar, eval, ih₁, ih₂]
  | ex y φ ih =>
    have hfv : ∀ ψ : FOFormula arity C, (ψ.renameVar f).freeVars = ψ.freeVars.image f := by
      intro ψ
      induction ψ with
      | rel _ args =>
        ext v; simp [renameVar, freeVars, Function.comp_apply]
      | le x _ => simp [renameVar, freeVars]
      | and _ _ h₁ h₂ => simp [renameVar, freeVars, Finset.image_union, h₁, h₂]
      | or _ _ h₁ h₂ => simp [renameVar, freeVars, Finset.image_union, h₁, h₂]
      | ex z _ hz =>
        simp only [renameVar, freeVars, hz]
        ext v
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, w, hw, rfl⟩
          exact ⟨w, ⟨fun h => hne (congrArg f h), hw⟩, rfl⟩
        · rintro ⟨w, ⟨hne, hw⟩, rfl⟩
          exact ⟨fun h => hne (hf.1 h), w, hw, rfl⟩
    simp only [renameVar, eval, hfv]
    have hmem : f y ∈ φ.freeVars.image f ↔ y ∈ φ.freeVars := by
      simp [hf.1.eq_iff]
    simp only [hmem]
    split_ifs with hy
    · refine finsum_congr fun d => ?_
      rw [ih]
      have hupd : Function.update ν (f y) d ∘ f = Function.update (ν ∘ f) y d := by
        ext v
        by_cases hvy : v = y
        · subst hvy; simp
        · simp [Function.update_of_ne hvy, Function.update_of_ne (fun h => hvy (hf.1 h))]
      rw [hupd]
    · exact ih ν

end FOFormula

namespace FOEqFormula

variable {R C : Type*} {arity : R → ℕ}

/-- Free variables of an `FO⁺_=` formula. -/
@[expose] public def freeVars : FOEqFormula arity C → Finset Var
  | .rel _ args => Finset.univ.image args
  | .le x _ => {x}
  | .eq x y => {x, y}
  | .and φ₁ φ₂ => φ₁.freeVars ∪ φ₂.freeVars
  | .or φ₁ φ₂ => φ₁.freeVars ∪ φ₂.freeVars
  | .ex y φ => φ.freeVars.erase y

/-- Safety of an `FO⁺_=` formula. -/
@[expose] public def IsSafe : FOEqFormula arity C → Prop
  | .rel _ _ => True
  | .le _ _ => True
  | .eq _ _ => True
  | .and φ₁ φ₂ => φ₁.IsSafe ∧ φ₂.IsSafe
  | .or φ₁ φ₂ => φ₁.IsSafe ∧ φ₂.IsSafe ∧ φ₁.freeVars = φ₂.freeVars
  | .ex _ φ => φ.IsSafe

/-- Conjunctive `FO^∧_=` formulas (no disjunction). -/
@[expose] public def IsConj : FOEqFormula arity C → Prop
  | .rel _ _ => True
  | .le _ _ => True
  | .eq _ _ => True
  | .and φ₁ φ₂ => φ₁.IsConj ∧ φ₂.IsConj
  | .or _ _ => False
  | .ex _ φ => φ.IsConj

/-- Provenance semiring semantics of an `FO⁺_=` formula. -/
@[expose] public noncomputable def eval {K : Type*} [CommSemiring K] [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (db : Database K Voc) :
    FOEqFormula arity C → (Var → ℕ+) → K
  | .rel r args, ν =>
    if hr : r ∈ Voc.rels then db.relVal r hr (ν ∘ args) else 0
  | .le x c, ν =>
    if hc : c ∈ Voc.consts then (if ν x ≤ db.constVal c hc then 1 else 0) else 0
  | .eq x y, ν => if ν x = ν y then 1 else 0
  | .and φ₁ φ₂, ν => eval db φ₁ ν * eval db φ₂ ν
  | .or φ₁ φ₂, ν => eval db φ₁ ν + eval db φ₂ ν
  | .ex y φ, ν =>
    if y ∈ φ.freeVars then
      ∑ᶠ d : ℕ+, eval db φ (Function.update ν y d)
    else
      eval db φ ν

public theorem eval_toEq {K : Type*} [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (φ : FOFormula arity C) (ν : Var → ℕ+) :
    eval db φ.toEq ν = φ.eval db ν := by
  have hfv : ∀ ψ : FOFormula arity C, ψ.toEq.freeVars = ψ.freeVars := by
    intro ψ
    induction ψ with
    | rel _ _ => rfl
    | le _ _ => rfl
    | and _ _ h₁ h₂ => simp [FOFormula.toEq, freeVars, FOFormula.freeVars, h₁, h₂]
    | or _ _ h₁ h₂ => simp [FOFormula.toEq, freeVars, FOFormula.freeVars, h₁, h₂]
    | ex _ _ h => simp [FOFormula.toEq, freeVars, FOFormula.freeVars, h]
  induction φ generalizing ν with
  | rel _ _ => rfl
  | le _ _ => rfl
  | and _ _ ih₁ ih₂ => simp [FOFormula.toEq, eval, FOFormula.eval, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [FOFormula.toEq, eval, FOFormula.eval, ih₁, ih₂]
  | ex y φ ih =>
    simp only [FOFormula.toEq, eval, FOFormula.eval, hfv]
    split_ifs
    · exact finsum_congr fun d => ih _
    · exact ih ν

end FOEqFormula

/-- Tuple consistency `d ⊨ x` (`sections-preliminaries.tex`): repeated head variables must receive
equal data values. -/
public abbrev TupleMatchesVars {k : ℕ} (d : Fin k → ℕ+) (x : Fin k → Var) : Prop :=
  ∀ i j : Fin k, x i = x j → d i = d j

/-- Valuation induced by a matching tuple `d ⊨ x` (mapping variables outside `x` to `1`). -/
@[expose] public noncomputable def valuationOfTuple {k : ℕ} (x : Fin k → Var) (d : Fin k → ℕ+) :
    Var → ℕ+ :=
  fun v => @dite _ (∃ i : Fin k, x i = v) (Classical.propDecidable _) (fun h => d h.choose)
    (fun _ => 1)

public theorem valuationOfTuple_apply {k : ℕ} {x : Fin k → Var} {d : Fin k → ℕ+}
    (hm : TupleMatchesVars d x) (i : Fin k) :
    valuationOfTuple x d (x i) = d i := by
  classical
  have hex : ∃ j : Fin k, x j = x i := ⟨i, rfl⟩
  simp only [valuationOfTuple, hex, ↓reduceDIte]
  exact hm hex.choose i hex.choose_spec

/-- An `FO⁺` query `H(x) ← φ` over vocabulary `Voc`. -/
public structure FOQuery {R : Type*} (arity : R → ℕ) (C : Type*) [DecidableEq R] [DecidableEq C]
    (Voc : Vocab arity C) where
  /-- Fresh head relation symbol `H`. -/
  head : R
  /-- `H` does not occur in `Voc`. -/
  head_not_mem : head ∉ Voc.rels
  /-- Head variable tuple `x` of length `arity head`. -/
  headVars : Fin (arity head) → Var
  /-- Body formula `φ` in `FO⁺`. -/
  body : FOFormula arity C
  /-- `φ` is safe. -/
  safe : body.IsSafe
  /-- `φ` uses only symbols from `Voc`. -/
  overVoc : body.OverVoc Voc
  /-- The variables in `headVars` are exactly the free variables of `body`. -/
  headVars_eq_freeVars : Finset.univ.image headVars = body.freeVars

namespace FOQuery

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-- Extended vocabulary `σ(Q) = σ ∪ {H}`. -/
@[expose] public def extVoc (Q : FOQuery arity C Voc) : Vocab arity C :=
  Voc.extend Q.head

/-- A query is binary if its head and every relational atom in its body have arity at most 2. -/
@[expose] public def IsBinary (Q : FOQuery arity C Voc) : Prop :=
  arity Q.head ≤ 2 ∧ Q.body.IsBinary

/-- `Q` is an `FO^∧_2` query. -/
@[expose] public def IsFO2 (Q : FOQuery arity C Voc) : Prop :=
  Q.IsBinary ∧ Q.body.IsFO2

/-- `Q` is an `h-FO^∧_2` query. -/
@[expose] public def IsHierFO2 (Q : FOQuery arity C Voc) : Prop :=
  Q.IsBinary ∧ Q.body.IsHierFO2

/-- Evaluate the output `K`-relation `⟦Q⟧_db(H)` of an `FO⁺` query `Q` on `db`. -/
@[expose] public noncomputable def evalHead {K : Type*} [CommSemiring K]
    (Q : FOQuery arity C Voc) (db : Database K Voc) : (Fin (arity Q.head) → ℕ+) →₀ K := by
  classical
  exact Finsupp.onFinset
    (Fintype.piFinset fun _ : Fin (arity Q.head) =>
      (Finset.univ : Finset (Fin db.maxVal)).image (fun d => (⟨d.val + 1, Nat.succ_pos _⟩ : ℕ+)))
    (fun d => if TupleMatchesVars d Q.headVars then
      Q.body.eval db (valuationOfTuple Q.headVars d) else 0)
    (by
      intro d hd
      simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hd
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_image.mpr ?_
      have hle : d i ≤ db.maxVal := by
        by_contra hgt
        push Not at hgt
        have hfv : Q.headVars i ∈ Q.body.freeVars := by
          rw [← Q.headVars_eq_freeVars]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        have hval : valuationOfTuple Q.headVars d (Q.headVars i) = d i :=
          valuationOfTuple_apply hd.1 i
        exact hd.2 (FOFormula.eval_eq_zero_of_gt_maxVal db Q.safe hfv (hval ▸ hgt))
      have hlt : (d i).val - 1 < (db.maxVal : ℕ) := by
        have hpos := (d i).pos; have hle' : ((d i) : ℕ) ≤ db.maxVal := hle; omega
      refine ⟨⟨(d i).val - 1, hlt⟩, Finset.mem_univ _, ?_⟩
      apply PNat.eq
      have hpos := (d i).pos
      change (d i).val - 1 + 1 = (d i).val
      omega)

public theorem evalHead_apply {K : Type*} [CommSemiring K] (Q : FOQuery arity C Voc)
    (db : Database K Voc) (d : Fin (arity Q.head) → ℕ+) :
    Q.evalHead db d =
      if TupleMatchesVars d Q.headVars then
        Q.body.eval db (valuationOfTuple Q.headVars d)
      else 0 := by
  classical
  simp only [evalHead, Finsupp.onFinset_apply]

/-- Full database evaluation `⟦Q⟧_db` over `Q.extVoc`. -/
@[expose] public noncomputable def eval {K : Type*} [CommSemiring K] (Q : FOQuery arity C Voc)
    (db : Database K Voc) : Database K Q.extVoc :=
  db.extend Q.head Q.head_not_mem (Q.evalHead db)

/-- Answer set `Answer(Q, db)` of nonzero output tuples with their annotations. -/
@[expose] public noncomputable def answerSet {K : Type*} [CommSemiring K]
    (Q : FOQuery arity C Voc) (db : Database K Voc) :
    Finset ((Fin (arity Q.head) → ℕ+) × K) := by
  classical
  exact (Q.evalHead db).support.attach.image fun d => (d.1, Q.evalHead db d.1)

/-- Semantic equivalence of two `FO⁺` queries with the same head symbol. -/
@[expose] public def Equiv (K : Type*) [CommSemiring K] {Q₁ Q₂ : FOQuery arity C Voc}
    (_hhead : Q₁.head = Q₂.head) : Prop :=
  ∀ (db : Database K Voc) (d : Fin (arity Q₁.head) → ℕ+),
    Q₁.evalHead db d = Q₂.evalHead db (_hhead ▸ d)

end FOQuery

/-- An `FO⁺_=` query `H(x) ← φ` over vocabulary `Voc`. -/
public structure FOEqQuery {R : Type*} (arity : R → ℕ) (C : Type*) [DecidableEq R] [DecidableEq C]
    (Voc : Vocab arity C) where
  /-- Fresh head relation symbol `H`. -/
  head : R
  /-- `H` does not occur in `Voc`. -/
  head_not_mem : head ∉ Voc.rels
  /-- Head variable tuple `x`. -/
  headVars : Fin (arity head) → Var
  /-- Body formula `φ` in `FO⁺_=`. -/
  body : FOEqFormula arity C
  /-- `φ` is safe. -/
  safe : body.IsSafe
  /-- The variables in `headVars` are exactly the free variables of `body`. -/
  headVars_eq_freeVars : Finset.univ.image headVars = body.freeVars

/-- An atomic formula in a conjunctive query: either a relational atom `R(args)` or a comparison
atom `x ≤ c`. -/
public inductive CQAtom {R : Type*} (arity : R → ℕ) (C : Type*) where
  | rel (r : R) (args : Fin (arity r) → Var) : CQAtom arity C
  | le (x : Var) (c : ConstSym C) : CQAtom arity C

namespace CQAtom

variable {R C : Type*} {arity : R → ℕ}

/-- Convert a `CQAtom` to an `FOFormula`. -/
@[expose] public def toFormula : CQAtom arity C → FOFormula arity C
  | .rel r args => .rel r args
  | .le x c => .le x c

/-- Variables occurring in a `CQAtom`. -/
@[expose] public def vars : CQAtom arity C → Finset Var
  | .rel _ args => Finset.univ.image args
  | .le x _ => {x}

/-- Whether a `CQAtom` is relational (as opposed to an inequality `x ≤ c`). -/
@[expose] public def isRel : CQAtom arity C → Bool
  | .rel _ _ => true
  | .le _ _ => false

/-- Whether a `CQAtom` is over vocabulary `Voc`. -/
@[expose] public def OverVoc [DecidableEq R] [DecidableEq C] (Voc : Vocab arity C) :
    CQAtom arity C → Prop
  | .rel r _ => r ∈ Voc.rels
  | .le _ c => c ∈ Voc.consts

/-- Whether a `CQAtom` has arity at most 2. -/
@[expose] public def IsBinary : CQAtom arity C → Prop
  | .rel r _ => arity r ≤ 2
  | .le _ _ => True

/-- Evaluate a single `CQAtom` on `db` and `ν`. -/
@[expose] public def eval {K : Type*} [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (a : CQAtom arity C) (ν : Var → ℕ+) : K :=
  match a with
  | .rel r args => if hr : r ∈ Voc.rels then db.relVal r hr (ν ∘ args) else 0
  | .le x c => if hc : c ∈ Voc.consts then (if ν x ≤ db.constVal c hc then 1 else 0) else 0

end CQAtom

/-- A conjunctive query (CQ) in prenex normal form `H(x) ← ∃ y. a₁ ∧ ⋯ ∧ aₙ` over vocabulary `Voc`.
We require `atoms ≠ []` (nonempty body) or allow `atoms = []` with `headVars` empty. -/
public structure CQ {R : Type*} (arity : R → ℕ) (C : Type*) [DecidableEq R] [DecidableEq C]
    (Voc : Vocab arity C) where
  /-- Fresh output relation symbol `H`. -/
  head : R
  /-- `H` does not occur in `Voc`. -/
  head_not_mem : head ∉ Voc.rels
  /-- Head variable tuple `x`. -/
  headVars : Fin (arity head) → Var
  /-- Existentially quantified variables `y`. -/
  boundVars : List Var
  /-- Atoms `a₁, ..., aₙ` in the body. -/
  atoms : List (CQAtom arity C)
  /-- Nonempty body (every CQ in the paper has `a₁ ∧ ⋯ ∧ aₙ` with `n ≥ 1`). -/
  atoms_nonempty : atoms ≠ []
  /-- Every atom uses only symbols from `Voc`. -/
  atoms_overVoc : ∀ a ∈ atoms, a.OverVoc Voc
  /-- Bound variables are disjoint from head variables; free body vars equal `headVars`. -/
  headVars_eq_free :
    Finset.univ.image headVars =
      (atoms.foldr (fun a s => a.vars ∪ s) ∅) \ boundVars.toFinset

namespace CQ

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-- Conjunction of a nonempty list of `CQAtom`s as an `FOFormula`. -/
@[expose] public def atomsFormula : List (CQAtom arity C) → FOFormula arity C
  | [] => .le 0 .one
  | [a] => a.toFormula
  | a :: b :: rest => .and a.toFormula (atomsFormula (b :: rest))

omit [DecidableEq R] [DecidableEq C] in
public theorem atomsFormula_freeVars {as : List (CQAtom arity C)} (hne : as ≠ []) :
    (atomsFormula as).freeVars = as.foldr (fun a s => a.vars ∪ s) ∅ := by
  induction as with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases a <;> simp [atomsFormula, CQAtom.toFormula, FOFormula.freeVars, CQAtom.vars]
    | cons b bs =>
      have ih' := ih (List.cons_ne_nil b bs)
      simp only [atomsFormula, FOFormula.freeVars, ih', List.foldr_cons]
      cases a <;> simp [CQAtom.toFormula, FOFormula.freeVars, CQAtom.vars]

omit [DecidableEq R] [DecidableEq C] in
public theorem atomsFormula_isConj (as : List (CQAtom arity C)) : (atomsFormula as).IsConj := by
  induction as with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => cases a <;> trivial
    | cons b bs => exact ⟨by cases a <;> trivial, ih⟩

public theorem atomsFormula_overVoc {as : List (CQAtom arity C)} (hne : as ≠ [])
    (hov : ∀ a ∈ as, a.OverVoc Voc) : (atomsFormula as).OverVoc Voc := by
  induction as with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      have ha := hov a (by simp)
      cases a <;> exact ha
    | cons b bs =>
      refine ⟨?_, ih (List.cons_ne_nil b bs) (fun x hx => hov x (List.mem_cons_of_mem a hx))⟩
      have ha := hov a (by simp)
      cases a <;> exact ha

/-- Body formula `∃ y. a₁ ∧ ⋯ ∧ aₙ` of a CQ as an `FOFormula`. -/
@[expose] public def bodyFormula (Q : CQ arity C Voc) : FOFormula arity C :=
  FOFormula.exList Q.boundVars (atomsFormula Q.atoms)

/-- Convert a `CQ` into an `FOQuery`. -/
@[expose] public def toFOQuery (Q : CQ arity C Voc) : FOQuery arity C Voc where
  head := Q.head
  head_not_mem := Q.head_not_mem
  headVars := Q.headVars
  body := Q.bodyFormula
  safe := FOFormula.exList_isSafe (atomsFormula_isConj Q.atoms).isSafe
  overVoc := by
    have h := atomsFormula_overVoc Q.atoms_nonempty Q.atoms_overVoc
    have hex : ∀ ys : List Var, (FOFormula.exList ys (atomsFormula Q.atoms)).OverVoc Voc := by
      intro ys
      induction ys with
      | nil => exact h
      | cons _ _ ih => exact ih
    exact hex Q.boundVars
  headVars_eq_freeVars := by
    rw [bodyFormula, FOFormula.exList_freeVars, atomsFormula_freeVars Q.atoms_nonempty,
      Q.headVars_eq_free]

/-- A CQ is binary if its head and every body atom have arity at most 2. -/
@[expose] public def IsBinary (Q : CQ arity C Voc) : Prop :=
  arity Q.head ≤ 2 ∧ ∀ a ∈ Q.atoms, a.IsBinary

/-- `CQNotIneq`: a CQ whose body contains only relational atoms (no inequalities). -/
@[expose] public def HasNoIneq (Q : CQ arity C Voc) : Prop :=
  ∀ a ∈ Q.atoms, a.isRel = true

/-- All variables occurring in the body of `Q`. -/
@[expose] public def bodyVars (Q : CQ arity C Voc) : Finset Var :=
  Q.atoms.foldr (fun a s => a.vars ∪ s) ∅

/-- Free variables of `Q` (the variables appearing in the head). -/
@[expose] public def freeVars (Q : CQ arity C Voc) : Finset Var :=
  Finset.univ.image Q.headVars

/-- Set of indices of relational atoms in `Q` mentioning variable `x`. -/
@[expose] public def relAtomIndices (Q : CQ arity C Voc) (x : Var) : Finset (Fin Q.atoms.length) :=
  Finset.univ.filter fun i => (Q.atoms[i]).isRel = true ∧ x ∈ (Q.atoms[i]).vars

/-- Set of indices of all atoms (relational or inequality) in `Q` mentioning variable `x`. -/
@[expose] public def allAtomIndices (Q : CQ arity C Voc) (x : Var) : Finset (Fin Q.atoms.length) :=
  Finset.univ.filter fun i => x ∈ (Q.atoms[i]).vars

/-- A join tree for an indexed family of variable sets `bags : Fin n → Finset Var` is a tree `T`
on `Fin n` satisfying the running intersection (connectedness) property: for every variable `z`,
the subgraph of `T` induced by `{i | z ∈ bags i}` is connected (or empty). -/
@[expose] public def IsJoinTree {n : ℕ} (bags : Fin n → Finset Var) (T : SimpleGraph (Fin n)) :
    Prop :=
  T.IsTree ∧ ∀ z : Var, ∀ i j : Fin n, z ∈ bags i → z ∈ bags j →
    ∃ p : T.Walk i j, ∀ u ∈ p.support, z ∈ bags u

/-- A CQ `Q` is *acyclic* if its body atoms admit a join tree
(`sections-free-connex-matlang.tex`). -/
@[expose] public def IsAcyclic (Q : CQ arity C Voc) : Prop :=
  ∃ T : SimpleGraph (Fin Q.atoms.length),
    IsJoinTree (fun i => (Q.atoms[i]).vars) T

/-- Variable bags of `Q` extended by the head atom `H(x)` at the extra index `Q.atoms.length`. -/
@[expose] public def headExtBags (Q : CQ arity C Voc) : Fin (Q.atoms.length + 1) → Finset Var :=
  Fin.snoc (fun i : Fin Q.atoms.length => (Q.atoms[i]).vars) Q.freeVars

/-- A CQ `Q` is *free-connex* if `Q` is acyclic and the query obtained by adding the head atom
`H(x)` to its body is also acyclic (`sections-free-connex-matlang.tex`). -/
@[expose] public def IsFreeConnex (Q : CQ arity C Voc) : Prop :=
  Q.IsAcyclic ∧ ∃ T' : SimpleGraph (Fin (Q.atoms.length + 1)), IsJoinTree Q.headExtBags T'

/-- A CQ `Q` is *q-hierarchical* (`sections-q-hierarchical-matlang.tex`) if for all variables
`x, y`: (1) `atoms(x)` and `atoms(y)` (relational atoms only) are comparable or disjoint, and
(2) if `x ∈ free(Q)` and `atoms(x) ⊂ atoms(y)` then `y ∈ free(Q)`. -/
@[expose] public def IsQHierarchical (Q : CQ arity C Voc) : Prop :=
  (∀ x y : Var,
    Q.relAtomIndices x ⊆ Q.relAtomIndices y ∨
    Q.relAtomIndices y ⊆ Q.relAtomIndices x ∨
    Disjoint (Q.relAtomIndices x) (Q.relAtomIndices y)) ∧
  (∀ x y : Var, x ∈ Q.freeVars → Q.relAtomIndices x ⊂ Q.relAtomIndices y → y ∈ Q.freeVars)

/-- All-atom q-hierarchicality (treating both relational and inequality atoms uniformly in
`atoms(x)` — used for the sharp characterization of guarded query plans and `h-FO^∧_2`). -/
@[expose] public def IsAllAtomQHierarchical (Q : CQ arity C Voc) : Prop :=
  (∀ x y : Var,
    Q.allAtomIndices x ⊆ Q.allAtomIndices y ∨
    Q.allAtomIndices y ⊆ Q.allAtomIndices x ∨
    Disjoint (Q.allAtomIndices x) (Q.allAtomIndices y)) ∧
  (∀ x y : Var, x ∈ Q.freeVars → Q.allAtomIndices x ⊂ Q.allAtomIndices y → y ∈ Q.freeVars)

/-- List of relation symbols occurring in the body of `Q`. -/
@[expose] public def relSymbols (Q : CQ arity C Voc) : List R :=
  Q.atoms.filterMap fun a => match a with | .rel r _ => some r | .le _ _ => none

/-- A CQ is self-join-free if no relation symbol occurs twice in its body. -/
@[expose] public def IsSelfJoinFree (Q : CQ arity C Voc) : Prop :=
  Q.relSymbols.Nodup

/-- A variable `x` is *covered* in `Q` if some relational atom of `Q` mentions `x`. -/
@[expose] public def IsCoveredVar (Q : CQ arity C Voc) (x : Var) : Prop :=
  ∃ a ∈ Q.atoms, a.isRel = true ∧ x ∈ a.vars

/-- `Q` is *constant-disjoint* (`def:constant-disjoint`):
(1) no covered inequality `x ≤ c` has `c = 1`, and
(2) whenever `x ≤ c` is covered and `y ≤ d` is uncovered with `c = d`, `y` is not free in `Q`. -/
@[expose] public def IsConstantDisjoint (Q : CQ arity C Voc) : Prop :=
  (∀ x c, CQAtom.le x c ∈ Q.atoms → Q.IsCoveredVar x → c ≠ .one) ∧
  (∀ x c y d, CQAtom.le x c ∈ Q.atoms → Q.IsCoveredVar x →
    CQAtom.le y d ∈ Q.atoms → ¬ Q.IsCoveredVar y → c = d → y ∉ Q.freeVars)

/-- A database `db` is *atomically consistent* with `Q` (`def:atom-consistent`) if for every
relational atom `α = R(x)` in `Q` and every nonzero tuple `a` of `R^db` matching `x`, `a`
satisfies all inequality atoms covered by `α`. -/
@[expose] public def IsAtomConsistent {K : Type*} [Zero K] (Q : CQ arity C Voc)
    (db : Database K Voc) : Prop :=
  ∀ r (args : Fin (arity r) → Var) (hr : r ∈ Voc.rels),
    CQAtom.rel r args ∈ Q.atoms →
    ∀ (d : Fin (arity r) → ℕ+), db.relVal r hr d ≠ 0 → TupleMatchesVars d args →
    ∀ (i : Fin (arity r)) (c : ConstSym C) (hc : c ∈ Voc.consts),
      CQAtom.le (args i) c ∈ Q.atoms → d i ≤ db.constVal c hc

/-- Atomic reduction of a database `db` with respect to `Q`: retains only tuples satisfying every
covered inequality of every `R`-atom in `Q` that they match. -/
@[expose] public noncomputable def atomicReduce {K : Type*} [Zero K] (Q : CQ arity C Voc)
    (db : Database K Voc) : Database K Voc where
  constVal := db.constVal
  constVal_one := db.constVal_one
  relVal r hr := by
    classical
    exact Finsupp.onFinset (db.relVal r hr).support
      (fun d =>
        if ∀ (args : Fin (arity r) → Var), CQAtom.rel r args ∈ Q.atoms →
            TupleMatchesVars d args →
            ∀ (i : Fin (arity r)) (c : ConstSym C) (hc : c ∈ Voc.consts),
              CQAtom.le (args i) c ∈ Q.atoms → d i ≤ db.constVal c hc
        then db.relVal r hr d else 0)
      (by
        intro d hd
        simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hd
        exact Finsupp.mem_support_iff.mpr hd.2)

end CQ

/-! ## Public Semantic API Lemmas -/

section FirstOrderAPI

variable {K R C : Type*} {arity : R → ℕ}

public theorem Vocab.extend_eq [DecidableEq R] [DecidableEq C] (Voc : Vocab arity C) (H : R) :
    Voc.extend H = { rels := insert H Voc.rels, consts := Voc.consts, one_mem := Voc.one_mem } :=
  rfl

public theorem Database.size_eq [Zero K] [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (db : Database K Voc) :
    db.size =
      (Voc.rels.attach.sum fun r => (arity r.1 + 1) * (db.relVal r.1 r.2).support.card) +
        Voc.consts.card := rfl

public theorem Database.maxVal_eq [Zero K] [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (db : Database K Voc) :
    db.maxVal =
      max (Voc.consts.attach.sup' ⟨⟨.one, Voc.one_mem⟩, Finset.mem_attach _ _⟩
            fun c => db.constVal c.1 c.2)
          (Voc.rels.attach.fold max 1 fun r =>
            (db.relVal r.1 r.2).support.fold max 1 fun t =>
              (Finset.univ : Finset (Fin (arity r.1))).fold max 1 fun i => t i) := rfl

public theorem Database.extend_eq [Zero K] [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (db : Database K Voc) (H : R) (hH : H ∉ Voc.rels) (relH : (Fin (arity H) → ℕ+) →₀ K) :
    db.extend H hH relH =
      { constVal := db.constVal
        constVal_one := db.constVal_one
        relVal := fun r hr =>
          if hEq : r = H then hEq ▸ relH
          else db.relVal r (Finset.mem_of_mem_insert_of_ne hr hEq) } := rfl

public theorem Database.applyUpdate_eq [AddZeroClass K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (u : Database.Update K Voc) :
    db.applyUpdate u = by
      classical
      exact match u with
      | .insert r₀ hr₀ t₀ k =>
        { constVal := db.constVal
          constVal_one := db.constVal_one
          relVal := fun r hr =>
            if hEq : r = r₀ then hEq ▸ ((db.relVal r₀ hr₀) + Finsupp.single t₀ k)
            else db.relVal r hr }
      | .delete r₀ hr₀ t₀ =>
        { constVal := db.constVal
          constVal_one := db.constVal_one
          relVal := fun r hr =>
            if hEq : r = r₀ then hEq ▸ ((db.relVal r₀ hr₀).erase t₀)
            else db.relVal r hr } := rfl

@[simp] public theorem FOFormula.freeVars_rel (r : R) (args : Fin (arity r) → Var) :
    (FOFormula.rel r args : FOFormula arity C).freeVars = Finset.univ.image args := rfl
@[simp] public theorem FOFormula.freeVars_le (x : Var) (c : ConstSym C) :
    (FOFormula.le x c : FOFormula arity C).freeVars = {x} := rfl
@[simp] public theorem FOFormula.freeVars_and (φ₁ φ₂ : FOFormula arity C) :
    (FOFormula.and φ₁ φ₂).freeVars = φ₁.freeVars ∪ φ₂.freeVars := rfl
@[simp] public theorem FOFormula.freeVars_or (φ₁ φ₂ : FOFormula arity C) :
    (FOFormula.or φ₁ φ₂).freeVars = φ₁.freeVars ∪ φ₂.freeVars := rfl
@[simp] public theorem FOFormula.freeVars_ex (y : Var) (φ : FOFormula arity C) :
    (FOFormula.ex y φ).freeVars = φ.freeVars.erase y := rfl

@[simp] public theorem FOFormula.allVars_rel (r : R) (args : Fin (arity r) → Var) :
    (FOFormula.rel r args : FOFormula arity C).allVars = Finset.univ.image args := rfl
@[simp] public theorem FOFormula.allVars_le (x : Var) (c : ConstSym C) :
    (FOFormula.le x c : FOFormula arity C).allVars = {x} := rfl
@[simp] public theorem FOFormula.allVars_and (φ₁ φ₂ : FOFormula arity C) :
    (FOFormula.and φ₁ φ₂).allVars = φ₁.allVars ∪ φ₂.allVars := rfl
@[simp] public theorem FOFormula.allVars_or (φ₁ φ₂ : FOFormula arity C) :
    (FOFormula.or φ₁ φ₂).allVars = φ₁.allVars ∪ φ₂.allVars := rfl
@[simp] public theorem FOFormula.allVars_ex (y : Var) (φ : FOFormula arity C) :
    (FOFormula.ex y φ).allVars = insert y φ.allVars := rfl

@[simp] public theorem FOFormula.IsSafe_rel (r : R) (args : Fin (arity r) → Var) :
    (FOFormula.rel r args : FOFormula arity C).IsSafe = True := rfl
@[simp] public theorem FOFormula.IsSafe_le (x : Var) (c : ConstSym C) :
    (FOFormula.le x c : FOFormula arity C).IsSafe = True := rfl
@[simp] public theorem FOFormula.IsSafe_and (φ₁ φ₂ : FOFormula arity C) :
    (FOFormula.and φ₁ φ₂).IsSafe = (φ₁.IsSafe ∧ φ₂.IsSafe) := rfl
@[simp] public theorem FOFormula.IsSafe_or (φ₁ φ₂ : FOFormula arity C) :
    (FOFormula.or φ₁ φ₂).IsSafe = (φ₁.IsSafe ∧ φ₂.IsSafe ∧ φ₁.freeVars = φ₂.freeVars) := rfl
@[simp] public theorem FOFormula.IsSafe_ex (y : Var) (φ : FOFormula arity C) :
    (FOFormula.ex y φ).IsSafe = φ.IsSafe := rfl

@[simp] public theorem FOFormula.OverVoc_rel [DecidableEq R] [DecidableEq C] (Voc : Vocab arity C)
    (r : R) (args : Fin (arity r) → Var) :
    (FOFormula.rel r args).OverVoc Voc = (r ∈ Voc.rels) := rfl
@[simp] public theorem FOFormula.OverVoc_le [DecidableEq R] [DecidableEq C] (Voc : Vocab arity C)
    (x : Var) (c : ConstSym C) :
    (FOFormula.le x c).OverVoc Voc = (c ∈ Voc.consts) := rfl
@[simp] public theorem FOFormula.OverVoc_and [DecidableEq R] [DecidableEq C] (Voc : Vocab arity C)
    (φ₁ φ₂ : FOFormula arity C) :
    (FOFormula.and φ₁ φ₂).OverVoc Voc = (φ₁.OverVoc Voc ∧ φ₂.OverVoc Voc) := rfl
@[simp] public theorem FOFormula.OverVoc_or [DecidableEq R] [DecidableEq C] (Voc : Vocab arity C)
    (φ₁ φ₂ : FOFormula arity C) :
    (FOFormula.or φ₁ φ₂).OverVoc Voc = (φ₁.OverVoc Voc ∧ φ₂.OverVoc Voc) := rfl
@[simp] public theorem FOFormula.OverVoc_ex [DecidableEq R] [DecidableEq C] (Voc : Vocab arity C)
    (y : Var) (φ : FOFormula arity C) :
    (FOFormula.ex y φ).OverVoc Voc = φ.OverVoc Voc := rfl

@[simp] public theorem FOFormula.bigAnd_nil :
    (FOFormula.bigAnd ([] : List (FOFormula arity C))) = .le 0 .one := rfl
@[simp] public theorem FOFormula.bigAnd_singleton (φ : FOFormula arity C) :
    FOFormula.bigAnd [φ] = φ := rfl
@[simp] public theorem FOFormula.bigAnd_cons_cons (φ ψ : FOFormula arity C)
    (rest : List (FOFormula arity C)) :
    FOFormula.bigAnd (φ :: ψ :: rest) = .and φ (FOFormula.bigAnd (ψ :: rest)) := rfl

@[simp] public theorem FOFormula.eval_rel [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (r : R) (args : Fin (arity r) → Var)
    (ν : Var → ℕ+) :
    FOFormula.eval db (.rel r args) ν =
      if hr : r ∈ Voc.rels then db.relVal r hr (ν ∘ args) else 0 := rfl
@[simp] public theorem FOFormula.eval_le [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (x : Var) (c : ConstSym C) (ν : Var → ℕ+) :
    FOFormula.eval db (.le x c) ν =
      if hc : c ∈ Voc.consts then (if ν x ≤ db.constVal c hc then 1 else 0) else 0 := rfl
@[simp] public theorem FOFormula.eval_and [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (φ₁ φ₂ : FOFormula arity C) (ν : Var → ℕ+) :
    FOFormula.eval db (.and φ₁ φ₂) ν = FOFormula.eval db φ₁ ν * FOFormula.eval db φ₂ ν := rfl
@[simp] public theorem FOFormula.eval_or [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (φ₁ φ₂ : FOFormula arity C) (ν : Var → ℕ+) :
    FOFormula.eval db (.or φ₁ φ₂) ν = FOFormula.eval db φ₁ ν + FOFormula.eval db φ₂ ν := rfl
@[simp] public theorem FOFormula.eval_ex [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (y : Var) (φ : FOFormula arity C) (ν : Var → ℕ+) :
    FOFormula.eval db (.ex y φ) ν =
      if y ∈ φ.freeVars then ∑ᶠ d : ℕ+, FOFormula.eval db φ (Function.update ν y d)
      else FOFormula.eval db φ ν := rfl

@[simp] public theorem FOFormula.exList_nil (φ : FOFormula arity C) :
    FOFormula.exList [] φ = φ := rfl
@[simp] public theorem FOFormula.exList_cons (y : Var) (ys : List Var) (φ : FOFormula arity C) :
    FOFormula.exList (y :: ys) φ = .ex y (FOFormula.exList ys φ) := rfl

@[simp] public theorem FOFormula.renameVar_rel (f : Var → Var) (r : R)
    (args : Fin (arity r) → Var) :
    (FOFormula.rel r args : FOFormula arity C).renameVar f = .rel r (f ∘ args) := rfl
@[simp] public theorem FOFormula.renameVar_le (f : Var → Var) (x : Var) (c : ConstSym C) :
    (FOFormula.le x c : FOFormula arity C).renameVar f = .le (f x) c := rfl
@[simp] public theorem FOFormula.renameVar_and (f : Var → Var) (φ₁ φ₂ : FOFormula arity C) :
    (FOFormula.and φ₁ φ₂).renameVar f = .and (φ₁.renameVar f) (φ₂.renameVar f) := rfl
@[simp] public theorem FOFormula.renameVar_or (f : Var → Var) (φ₁ φ₂ : FOFormula arity C) :
    (FOFormula.or φ₁ φ₂).renameVar f = .or (φ₁.renameVar f) (φ₂.renameVar f) := rfl
@[simp] public theorem FOFormula.renameVar_ex (f : Var → Var) (y : Var) (φ : FOFormula arity C) :
    (FOFormula.ex y φ).renameVar f = .ex (f y) (φ.renameVar f) := rfl

@[simp] public theorem FOEqFormula.freeVars_rel (r : R) (args : Fin (arity r) → Var) :
    (FOEqFormula.rel r args : FOEqFormula arity C).freeVars = Finset.univ.image args := rfl
@[simp] public theorem FOEqFormula.freeVars_le (x : Var) (c : ConstSym C) :
    (FOEqFormula.le x c : FOEqFormula arity C).freeVars = {x} := rfl
@[simp] public theorem FOEqFormula.freeVars_eq (x y : Var) :
    (FOEqFormula.eq x y : FOEqFormula arity C).freeVars = {x, y} := rfl
@[simp] public theorem FOEqFormula.freeVars_and (φ₁ φ₂ : FOEqFormula arity C) :
    (FOEqFormula.and φ₁ φ₂).freeVars = φ₁.freeVars ∪ φ₂.freeVars := rfl
@[simp] public theorem FOEqFormula.freeVars_or (φ₁ φ₂ : FOEqFormula arity C) :
    (FOEqFormula.or φ₁ φ₂).freeVars = φ₁.freeVars ∪ φ₂.freeVars := rfl
@[simp] public theorem FOEqFormula.freeVars_ex (y : Var) (φ : FOEqFormula arity C) :
    (FOEqFormula.ex y φ).freeVars = φ.freeVars.erase y := rfl

@[simp] public theorem FOEqFormula.eval_rel [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (r : R) (args : Fin (arity r) → Var)
    (ν : Var → ℕ+) :
    FOEqFormula.eval db (.rel r args) ν =
      if hr : r ∈ Voc.rels then db.relVal r hr (ν ∘ args) else 0 := rfl
@[simp] public theorem FOEqFormula.eval_le [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (x : Var) (c : ConstSym C) (ν : Var → ℕ+) :
    FOEqFormula.eval db (.le x c) ν =
      if hc : c ∈ Voc.consts then (if ν x ≤ db.constVal c hc then 1 else 0) else 0 := rfl
@[simp] public theorem FOEqFormula.eval_eq [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (x y : Var) (ν : Var → ℕ+) :
    FOEqFormula.eval db (.eq x y) ν = if ν x = ν y then 1 else 0 := rfl
@[simp] public theorem FOEqFormula.eval_and [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (φ₁ φ₂ : FOEqFormula arity C) (ν : Var → ℕ+) :
    FOEqFormula.eval db (.and φ₁ φ₂) ν = FOEqFormula.eval db φ₁ ν * FOEqFormula.eval db φ₂ ν := rfl
@[simp] public theorem FOEqFormula.eval_or [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (φ₁ φ₂ : FOEqFormula arity C) (ν : Var → ℕ+) :
    FOEqFormula.eval db (.or φ₁ φ₂) ν = FOEqFormula.eval db φ₁ ν + FOEqFormula.eval db φ₂ ν := rfl
@[simp] public theorem FOEqFormula.eval_ex [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (y : Var) (φ : FOEqFormula arity C)
    (ν : Var → ℕ+) :
    FOEqFormula.eval db (.ex y φ) ν =
      if y ∈ φ.freeVars then ∑ᶠ d : ℕ+, FOEqFormula.eval db φ (Function.update ν y d)
      else FOEqFormula.eval db φ ν := rfl

public theorem valuationOfTuple_eq {k : ℕ} (x : Fin k → Var) (d : Fin k → ℕ+) (v : Var) :
    valuationOfTuple x d v =
      @dite _ (∃ i : Fin k, x i = v) (Classical.propDecidable _) (fun h => d h.choose)
        (fun _ => 1) := rfl

public theorem FOQuery.extVoc_eq [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : FOQuery arity C Voc) : Q.extVoc = Voc.extend Q.head := rfl

public theorem FOQuery.eval_eq [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (Q : FOQuery arity C Voc) (db : Database K Voc) :
    Q.eval db = db.extend Q.head Q.head_not_mem (Q.evalHead db) := rfl

public theorem CQAtom.toFormula_eq (a : CQAtom arity C) :
    a.toFormula = match a with | .rel r args => .rel r args | .le x c => .le x c := by
  cases a <;> rfl
public theorem CQAtom.vars_eq (a : CQAtom arity C) :
    a.vars = match a with | .rel _ args => Finset.univ.image args | .le x _ => {x} := by
  cases a <;> rfl
public theorem CQAtom.isRel_eq (a : CQAtom arity C) :
    a.isRel = match a with | .rel _ _ => true | .le _ _ => false := by
  cases a <;> rfl
public theorem CQAtom.OverVoc_eq [DecidableEq R] [DecidableEq C] (Voc : Vocab arity C)
    (a : CQAtom arity C) :
    a.OverVoc Voc = match a with | .rel r _ => r ∈ Voc.rels | .le _ c => c ∈ Voc.consts := by
  cases a <;> rfl
public theorem CQAtom.IsBinary_eq (a : CQAtom arity C) :
    a.IsBinary = match a with | .rel r _ => arity r ≤ 2 | .le _ _ => True := by
  cases a <;> rfl
public theorem CQAtom.eval_eq [CommSemiring K] [DecidableEq R] [DecidableEq C]
    {Voc : Vocab arity C} (db : Database K Voc) (a : CQAtom arity C) (ν : Var → ℕ+) :
    a.eval db ν = match a with
      | .rel r args => if hr : r ∈ Voc.rels then db.relVal r hr (ν ∘ args) else 0
      | .le x c => if hc : c ∈ Voc.consts then (if ν x ≤ db.constVal c hc then 1 else 0) else 0 :=
  rfl

@[simp] public theorem CQ.atomsFormula_nil :
    (CQ.atomsFormula ([] : List (CQAtom arity C))) = .le 0 .one := rfl
@[simp] public theorem CQ.atomsFormula_singleton (a : CQAtom arity C) :
    CQ.atomsFormula [a] = a.toFormula := rfl
@[simp] public theorem CQ.atomsFormula_cons_cons (a b : CQAtom arity C)
    (rest : List (CQAtom arity C)) :
    CQ.atomsFormula (a :: b :: rest) = .and a.toFormula (CQ.atomsFormula (b :: rest)) := rfl

public theorem CQ.bodyFormula_eq [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) :
    Q.bodyFormula = FOFormula.exList Q.boundVars (CQ.atomsFormula Q.atoms) := rfl
public theorem CQ.toFOQuery_eq [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) :
    Q.toFOQuery.head = Q.head ∧ Q.toFOQuery.headVars = Q.headVars ∧
      Q.toFOQuery.body = Q.bodyFormula := ⟨rfl, rfl, rfl⟩
public theorem CQ.toFOQuery_head [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) : Q.toFOQuery.head = Q.head := rfl
public theorem CQ.toFOQuery_headVars [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) : Q.toFOQuery.headVars = Q.headVars := rfl
public theorem CQ.toFOQuery_body [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) : Q.toFOQuery.body = Q.bodyFormula := rfl
public theorem CQ.bodyVars_eq [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) : Q.bodyVars = Q.atoms.foldr (fun a s => a.vars ∪ s) ∅ := rfl
public theorem CQ.freeVars_eq [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) : Q.freeVars = Finset.univ.image Q.headVars := rfl
public theorem CQ.relAtomIndices_eq [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) (x : Var) :
    Q.relAtomIndices x =
      Finset.univ.filter fun i => (Q.atoms[i]).isRel = true ∧ x ∈ (Q.atoms[i]).vars := rfl
public theorem CQ.allAtomIndices_eq [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) (x : Var) :
    Q.allAtomIndices x = Finset.univ.filter fun i => x ∈ (Q.atoms[i]).vars := rfl
public theorem CQ.headExtBags_eq [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) :
    Q.headExtBags = Fin.snoc (fun i : Fin Q.atoms.length => (Q.atoms[i]).vars) Q.freeVars := rfl
public theorem CQ.relSymbols_eq [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) :
    Q.relSymbols =
      Q.atoms.filterMap fun a => match a with | .rel r _ => some r | .le _ _ => none := rfl
public theorem CQ.IsSelfJoinFree_eq [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) : Q.IsSelfJoinFree = Q.relSymbols.Nodup := rfl
public theorem CQ.IsQHierarchical_eq [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) :
    Q.IsQHierarchical =
      ((∀ x y : Var, Q.relAtomIndices x ⊆ Q.relAtomIndices y ∨
        Q.relAtomIndices y ⊆ Q.relAtomIndices x ∨
        Disjoint (Q.relAtomIndices x) (Q.relAtomIndices y)) ∧
      (∀ x y : Var, x ∈ Q.freeVars → Q.relAtomIndices x ⊂ Q.relAtomIndices y → y ∈ Q.freeVars)) :=
  rfl
public theorem CQ.atomicReduce_eq [Zero K] [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
    (Q : CQ arity C Voc) (db : Database K Voc) (r : R) (hr : r ∈ Voc.rels)
    (d : Fin (arity r) → ℕ+) :
    (Q.atomicReduce db).relVal r hr d = by
      classical
      exact if ∀ (args : Fin (arity r) → Var), CQAtom.rel r args ∈ Q.atoms →
          TupleMatchesVars d args →
          ∀ (i : Fin (arity r)) (c : ConstSym C) (hc : c ∈ Voc.consts),
            CQAtom.le (args i) c ∈ Q.atoms → d i ≤ db.constVal c hc
      then db.relVal r hr d else 0 := by
  classical
  simp only [CQ.atomicReduce, Finsupp.onFinset_apply]

end FirstOrderAPI

end

end Papers.arxiv_2310_04118
