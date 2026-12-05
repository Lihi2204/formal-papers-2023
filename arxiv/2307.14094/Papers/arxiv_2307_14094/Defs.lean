module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayuka Matsumi, Naoki Nishida, Misaki
   Kojima, Donghoon Shin, "On Singleton Self-Loop Removal for Termination of LCTRSs with
   Bit-Vector Arithmetic", arXiv:2307.14094, https://arxiv.org/abs/2307.14094. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Set.Lattice.Indexed
public import Papers.arxiv_2307_14094.Theory

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Tactic.Common

/-!
# Core Definitions for Bit-Vector LCTRSs and the DP Framework

This module defines the many-sorted terms, constrained rewrite rules, one-step reduction relation,
and dependency pair (DP) framework for BV-LCTRSs following Sections 2 and 3 of Ayuka Matsumi,
Naoki Nishida, Misaki Kojima, and Donghoon Shin, *On Singleton Self-Loop Removal for Termination
of LCTRSs with Bit-Vector Arithmetic* (`arXiv:2307.14094`), building on Kop–Nishida (2013) and
Fuhs–Kop–Nishida (2017).

## Main definitions

- `SortExpr`, `BVSignature`, `Term`, `MarkedTerm`, `Subst`: many-sorted LCTRS signatures, terms,
  marked dependency-pair terms (of the fresh sort `dpsort`), and well-sorted substitutions.
- `Rule`, `LCTRS`, `Step`, `MarkedStep`, `LCTRS.Terminating`: constrained rewrite rules, LCTRS
  rewriting (user rules plus calculation rules in arbitrary contexts), and termination via
  `Cslib`'s `Relation.Terminating`.
- `DP`, `dpSet`, `ChainStep`, `HasInfiniteChain`, `ChainFree`, `DPProcessor`, `depGraph`,
  `IsDGApprox`, `IsCyclicSCC`, `procDG`: dependency pairs, chains, processors, dependency graphs
  (via Mathlib's `Digraph`), and the dependency graph processor.
-/

public section

namespace Papers.arxiv_2307_14094

universe u v w

/-! ### Many-Sorted Signatures, Terms, Substitutions, and LCTRS Rewriting -/

/-- Sorts of a BV-LCTRS: theory sorts (`bool`, `bv w`) together with arbitrary user sorts. -/
inductive SortExpr (UserSort : Type u) : Type u where
  /-- A theory sort (`bool` or `bv w`). -/
  | theory (s : TheorySort) : SortExpr UserSort
  /-- A user-defined (non-theory) sort. -/
  | user (u : UserSort) : SortExpr UserSort
  deriving DecidableEq

/-- A many-sorted BV-LCTRS signature `Σ = Σ_terms ⊎ Σ_theory` (with disjoint term and theory
symbols). -/
structure BVSignature (UserSort : Type u) : Type (max u v w + 1) where
  /-- Optional extra theory symbols beyond core Boolean + BV arithmetic. -/
  ext : ExtraTheory.{v}
  /-- The type of term (non-theory) function symbols `Σ_terms`. -/
  TermSym : Type w
  /-- The arity of each term function symbol. -/
  arity : TermSym → ℕ
  /-- The argument sorts of each term function symbol. -/
  argSort : (f : TermSym) → Fin (arity f) → SortExpr UserSort
  /-- The return sort of each term function symbol. -/
  retSort : TermSym → SortExpr UserSort

/-- Well-sorted terms `T(Σ, V)` over a BV-LCTRS signature `Sig` and sort-indexed variables `Var`. -/
inductive Term {UserSort : Type u} (Sig : BVSignature.{u, v, w} UserSort)
    (Var : SortExpr UserSort → Type w) : SortExpr UserSort → Type (max u v w) where
  /-- A variable of sort `s`. -/
  | var {s : SortExpr UserSort} (x : Var s) : Term Sig Var s
  /-- Application of a theory symbol `f ∈ Σ_theory`. -/
  | theory (f : TheorySym Sig.ext)
      (args : (j : Fin f.arity) → Term Sig Var (.theory (f.argSort j))) :
      Term Sig Var (.theory f.retSort)
  /-- Application of a term symbol `f ∈ Σ_terms`. -/
  | func (f : Sig.TermSym)
      (args : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j)) :
      Term Sig Var (Sig.retSort f)

/-- A well-sorted substitution mapping each variable of sort `s` to a term of sort `s`. -/
abbrev Subst {UserSort : Type u} (Sig : BVSignature.{u, v, w} UserSort)
    (Var : SortExpr UserSort → Type w) : Type (max u v w) :=
  ∀ s : SortExpr UserSort, Var s → Term Sig Var s

/-- The theory-variable projection of a sort-indexed variable family `Var`. -/
abbrev TheoryVar {UserSort : Type u} (Var : SortExpr UserSort → Type w) : TheorySort → Type w :=
  fun s => Var (.theory s)

namespace Term

variable {UserSort : Type u} {Sig : BVSignature.{u, v, w} UserSort}
  {Var : SortExpr UserSort → Type w}

/-- A constant value term `v : s` (`v ∈ Val`). -/
def val (s : TheorySort) (c : TheoryVal s) : Term Sig Var (.theory s) :=
  .theory (.val s c) (fun j => Fin.elim0 j)

/-- Predicate asserting that a term is a semantic value constant in `Val`. -/
inductive IsValue : {s : SortExpr UserSort} → Term Sig Var s → Prop where
  /-- Every value constant `Term.val s c` is a value. -/
  | mk (s : TheorySort) (c : TheoryVal s) : IsValue (Term.val s c)

/-- Embed a pure theory term into `Term`. -/
def ofTheory : {s : TheorySort} → TheoryTerm Sig.ext (TheoryVar Var) s → Term Sig Var (.theory s)
  | _, .var x => .var x
  | _, .app f args => .theory f fun j => ofTheory (args j)

/-- Set of sorted variables `Var(t)` occurring in a term `t`. -/
def vars : {s : SortExpr UserSort} → Term Sig Var s → Set (Σ s, Var s)
  | s, .var x => {⟨s, x⟩}
  | _, .theory _ args => ⋃ j, (args j).vars
  | _, .func _ args => ⋃ j, (args j).vars

/-- Apply a substitution `γ` to a term `t`. -/
def subst (γ : Subst Sig Var) : {s : SortExpr UserSort} → Term Sig Var s → Term Sig Var s
  | s, .var x => γ s x
  | _, .theory f args => .theory f fun j => (args j).subst γ
  | _, .func f args => .func f fun j => (args j).subst γ

/-- The identity substitution `x ↦ x`. -/
def idSubst : Subst Sig Var := fun _ x => .var x

/-- Reflexive subterm relation: `Subterm u t` holds when `u` occurs as a subterm of `t`. -/
inductive Subterm :
    {s₁ s₂ : SortExpr UserSort} → Term Sig Var s₁ → Term Sig Var s₂ → Prop where
  /-- Every term is a subterm of itself. -/
  | refl {s : SortExpr UserSort} (t : Term Sig Var s) : Subterm t t
  /-- A subterm of an argument of a theory application is a subterm of the application. -/
  | theory {s₁ : SortExpr UserSort} {t : Term Sig Var s₁} (f : TheorySym Sig.ext)
      (args : (j : Fin f.arity) → Term Sig Var (.theory (f.argSort j)))
      (j : Fin f.arity) (h : Subterm t (args j)) :
      Subterm t (.theory f args)
  /-- A subterm of an argument of a term-symbol application is a subterm of the application. -/
  | func {s₁ : SortExpr UserSort} {t : Term Sig Var s₁} (f : Sig.TermSym)
      (args : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j))
      (j : Fin (Sig.arity f)) (h : Subterm t (args j)) :
      Subterm t (.func f args)

/-- Structural size of a term (number of variable and function nodes). -/
def size : {s : SortExpr UserSort} → Term Sig Var s → ℕ
  | _, .var _ => 1
  | _, .theory _ args => 1 + Finset.univ.sum fun j => (args j).size
  | _, .func _ args => 1 + Finset.univ.sum fun j => (args j).size

/-- Number of non-value theory symbol occurrences in a term (used to prove termination of
calculation steps). -/
def nonValTheoryCount : {s : SortExpr UserSort} → Term Sig Var s → ℕ
  | _, .var _ => 0
  | _, .theory f args =>
    (match f with | .val _ _ => 0 | _ => 1) + Finset.univ.sum fun j => (args j).nonValTheoryCount
  | _, .func _ args => Finset.univ.sum fun j => (args j).nonValTheoryCount

/-- Embedding of a theory variable into `Term`. -/
@[simp]
theorem ofTheory_var {s : TheorySort} (x : TheoryVar Var s) :
    Term.ofTheory (Sig := Sig) (TheoryTerm.var x) = Term.var x := by rfl

/-- Embedding of a theory application into `Term`. -/
@[simp]
theorem ofTheory_app (f : TheorySym Sig.ext)
    (args : (j : Fin f.arity) → TheoryTerm Sig.ext (TheoryVar Var) (f.argSort j)) :
    Term.ofTheory (Sig := Sig) (TheoryTerm.app f args) =
      Term.theory f fun j => Term.ofTheory (args j) := by rfl

private theorem ofTheory_inj_sigma :
    ∀ {s₁ s₂ : TheorySort}
      {a : TheoryTerm Sig.ext (TheoryVar Var) s₁}
      {b : TheoryTerm Sig.ext (TheoryVar Var) s₂},
      (⟨.theory s₁, Term.ofTheory (Sig := Sig) a⟩ : Σ s, Term Sig Var s) =
        ⟨.theory s₂, Term.ofTheory b⟩ →
      (⟨s₁, a⟩ : Σ s, TheoryTerm Sig.ext (TheoryVar Var) s) = ⟨s₂, b⟩
  | _, _, .var x, .var y, h => by
    simp only [ofTheory_var] at h
    rcases h with ⟨⟩
    rfl
  | _, _, .var _, .app _ _, h => by
    simp only [ofTheory_var, ofTheory_app] at h
    cases h
  | _, _, .app _ _, .var _, h => by
    simp only [ofTheory_var, ofTheory_app] at h
    cases h
  | _, _, .app f args, .app g gargs, h => by
    simp only [ofTheory_app] at h
    have hfg : f = g := by
      have hf := congrArg (fun p : Σ s, Term Sig Var s =>
        match p with | ⟨_, .theory f' _⟩ => some f' | _ => none) h
      exact Option.some.inj hf
    subst hfg
    have hfun : (fun j => Term.ofTheory (Sig := Sig) (args j)) =
        (fun j => Term.ofTheory (Sig := Sig) (gargs j)) := by
      have ht := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      injection ht
    have hargs : args = gargs := by
      funext k
      have hk := ofTheory_inj_sigma (a := args k) (b := gargs k)
        (congrArg (fun t => (⟨_, t⟩ : Σ s, Term Sig Var s)) (congrFun hfun k))
      exact eq_of_heq (Sigma.mk.inj_iff.mp hk).2
    subst hargs
    rfl

/-- Injectivity of `Term.ofTheory`. -/
theorem ofTheory_inj {s : TheorySort} {a b : TheoryTerm Sig.ext (TheoryVar Var) s}
    (h : Term.ofTheory (Sig := Sig) a = Term.ofTheory b) : a = b := by
  have hs := ofTheory_inj_sigma (congrArg (fun t => (⟨.theory s, t⟩ : Σ s', Term Sig Var s')) h)
  exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2

@[simp]
theorem ofTheory_val (s : TheorySort) (c : TheoryVal s) :
    Term.ofTheory (Sig := Sig) (Var := Var) (TheoryTerm.val s c) = Term.val s c := by
  rw [TheoryTerm.val_eq_app]
  simp only [ofTheory, Term.val]
  congr 1
  funext j
  exact Fin.elim0 j

@[simp]
theorem subst_val (γ : Subst Sig Var) (s : TheorySort) (c : TheoryVal s) :
    (Term.val s c).subst γ = Term.val s c := by
  simp only [Term.val, subst]
  congr 1
  funext j
  exact Fin.elim0 j

@[simp]
theorem subst_var (γ : Subst Sig Var) {s : SortExpr UserSort} (x : Var s) :
    (Term.var x).subst γ = γ s x := by rfl

@[simp]
theorem subst_theory (γ : Subst Sig Var) (f : TheorySym Sig.ext)
    (args : (j : Fin f.arity) → Term Sig Var (.theory (f.argSort j))) :
    (Term.theory f args).subst γ = Term.theory f (fun j => (args j).subst γ) := by rfl

@[simp]
theorem subst_func (γ : Subst Sig Var) (f : Sig.TermSym)
    (args : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j)) :
    (Term.func f args).subst γ = Term.func f (fun j => (args j).subst γ) := by rfl

@[simp]
theorem vars_var {s : SortExpr UserSort} (x : Var s) :
    (Term.var (Sig := Sig) x).vars = {⟨s, x⟩} := by rfl

@[simp]
theorem vars_theory (f : TheorySym Sig.ext)
    (args : (j : Fin f.arity) → Term Sig Var (.theory (f.argSort j))) :
    (Term.theory f args).vars = ⋃ j, (args j).vars := by rfl

@[simp]
theorem vars_func (f : Sig.TermSym)
    (args : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j)) :
    (Term.func f args).vars = ⋃ j, (args j).vars := by rfl

@[simp]
theorem vars_val (s : TheorySort) (c : TheoryVal s) :
    (Term.val (Sig := Sig) (Var := Var) s c).vars = ∅ := by
  simp [Term.val]

/-- Injectivity of `Term.val` in the semantic value. -/
theorem val_inj {s : TheorySort} {c₁ c₂ : TheoryVal s}
    (h : Term.val (Sig := Sig) (Var := Var) s c₁ = Term.val s c₂) : c₁ = c₂ := by
  unfold Term.val at h
  injection h with hf _
  have hval := TheorySym.val.inj hf
  exact eq_of_heq hval.2

/-- Every value term of theory sort `s` equals `Term.val s c` for some `c : TheoryVal s`. -/
theorem isValue_theory_iff {s : TheorySort} {t : Term Sig Var (.theory s)} :
    t.IsValue ↔ ∃ c : TheoryVal s, t = Term.val s c := by
  constructor
  · intro h
    cases h with
    | mk _ c => exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact .mk s c

/-- Variables of `Term.ofTheory tt` are the lifted images of `tt.vars`. -/
theorem vars_ofTheory {s : TheorySort} (tt : TheoryTerm Sig.ext (TheoryVar Var) s) :
    (Term.ofTheory (Sig := Sig) tt).vars =
      (fun p : Σ ts, TheoryVar Var ts => (⟨.theory p.1, p.2⟩ : Σ s', Var s')) '' tt.vars := by
  induction tt with
  | var x =>
    ext p
    simp [ofTheory]
  | app f args ih =>
    ext p
    simp only [ofTheory, vars, TheoryTerm.vars_app, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨j, hp⟩
      rw [ih j] at hp
      rcases hp with ⟨q, hq, rfl⟩
      exact ⟨q, ⟨j, hq⟩, rfl⟩
    · rintro ⟨q, ⟨j, hq⟩, rfl⟩
      exact ⟨j, by rw [ih j]; exact ⟨q, hq, rfl⟩⟩

/-- Substitution congruence: if two substitutions agree on `t.vars`, they produce equal terms. -/
theorem subst_congr {s : SortExpr UserSort} (t : Term Sig Var s) {γ₁ γ₂ : Subst Sig Var}
    (h : ∀ p ∈ t.vars, γ₁ p.1 p.2 = γ₂ p.1 p.2) :
    t.subst γ₁ = t.subst γ₂ := by
  induction t with
  | var x => exact h ⟨_, x⟩ rfl
  | theory f args ih =>
    simp only [subst_theory]
    congr 1
    funext j
    exact ih j fun p hp => h p (Set.mem_iUnion.mpr ⟨j, hp⟩)
  | func f args ih =>
    simp only [subst_func]
    congr 1
    funext j
    exact ih j fun p hp => h p (Set.mem_iUnion.mpr ⟨j, hp⟩)

/-- Substituting a value-producing substitution into a theory term yields a ground theory term
whose evaluation matches `tt.eval σ`. -/
theorem ofTheory_subst_of_valuation {s : TheorySort}
    (tt : TheoryTerm Sig.ext (TheoryVar Var) s) (γ : Subst Sig Var)
    (σ : Valuation (TheoryVar Var))
    (h : ∀ ts (x : TheoryVar Var ts), ⟨ts, x⟩ ∈ tt.vars → γ (.theory ts) x = .val ts (σ ts x)) :
    (Term.ofTheory tt).subst γ =
      Term.ofTheory (tt.subst fun ts x => .val ts (σ ts x)) := by
  induction tt with
  | var x =>
    simp only [ofTheory, subst_var, TheoryTerm.subst_var, ofTheory_val]
    exact h _ x (by simp)
  | app f args ih =>
    simp only [ofTheory, subst_theory, TheoryTerm.subst_app]
    congr 1
    funext j
    exact ih j fun ts x hx => h ts x (by rw [TheoryTerm.vars_app]; exact Set.mem_iUnion.mpr ⟨j, hx⟩)

/-- Subterms have variables contained in the parent term's variables. -/
theorem Subterm.vars_subset {s₁ s₂ : SortExpr UserSort} {u : Term Sig Var s₁}
    {t : Term Sig Var s₂} (h : Subterm u t) : u.vars ⊆ t.vars := by
  induction h with
  | refl _ => exact Set.Subset.rfl
  | theory _ args j _ ih => exact ih.trans (Set.subset_iUnion (fun i => (args i).vars) j)
  | func _ args j _ ih => exact ih.trans (Set.subset_iUnion (fun i => (args i).vars) j)

/-- A term `t` satisfies `t.subst idSubst = t`. -/
@[simp]
theorem subst_idSubst {s : SortExpr UserSort} (t : Term Sig Var s) :
    t.subst idSubst = t := by
  induction t with
  | var _ => rfl
  | theory f args ih =>
    simp only [subst_theory]
    congr 1; funext j; exact ih j
  | func f args ih =>
    simp only [subst_func]
    congr 1; funext j; exact ih j

/-- Substituting into a subterm yields a subterm of the substituted term. -/
theorem Subterm.subst {s₁ s₂ : SortExpr UserSort} {u : Term Sig Var s₁}
    {t : Term Sig Var s₂} (h : Subterm u t) (γ : Subst Sig Var) :
    Subterm (u.subst γ) (t.subst γ) := by
  induction h with
  | refl _ => exact .refl _
  | theory f args j _ ih => exact .theory f (fun k => (args k).subst γ) j ih
  | func f args j _ ih => exact .func f (fun k => (args k).subst γ) j ih

/-- Transitivity of the subterm relation. -/
theorem Subterm.trans {s₁ s₂ s₃ : SortExpr UserSort} {t₁ : Term Sig Var s₁}
    {t₂ : Term Sig Var s₂} {t₃ : Term Sig Var s₃}
    (h₁ : Subterm t₁ t₂) (h₂ : Subterm t₂ t₃) : Subterm t₁ t₃ := by
  induction h₂ with
  | refl _ => exact h₁
  | theory f args j _ ih => exact .theory f args j (ih h₁)
  | func f args j _ ih => exact .func f args j (ih h₁)

end Term

/-- Marked term `f#(t₁, ..., tₙ)` of the fresh dependency-pair sort `dpsort` (Section 3 of
`arXiv:2307.14094`). Because `dpsort` does not appear as an argument sort of any symbol in `Σ`,
every well-sorted marked term has a single marked symbol at its root with unmarked arguments. -/
structure MarkedTerm {UserSort : Type u} (Sig : BVSignature.{u, v, w} UserSort)
    (Var : SortExpr UserSort → Type w) : Type (max u v w) where
  /-- The underlying defined symbol `f` (represented in marked form as `f#`). -/
  sym : Sig.TermSym
  /-- The unmarked argument terms `(t₁, ..., tₙ)`. -/
  args : (j : Fin (Sig.arity sym)) → Term Sig Var (Sig.argSort sym j)

namespace MarkedTerm

variable {UserSort : Type u} {Sig : BVSignature.{u, v, w} UserSort}
  {Var : SortExpr UserSort → Type w}

/-- Unmark a marked term `f#(t₁, ..., tₙ)` to `f(t₁, ..., tₙ)`. -/
def unmark (m : MarkedTerm Sig Var) : Term Sig Var (Sig.retSort m.sym) :=
  .func m.sym m.args

/-- Apply a substitution `γ` to all arguments of a marked term. -/
@[expose] def subst (γ : Subst Sig Var) (m : MarkedTerm Sig Var) : MarkedTerm Sig Var :=
  ⟨m.sym, fun j => (m.args j).subst γ⟩

/-- Set of sorted variables occurring in a marked term. -/
def vars (m : MarkedTerm Sig Var) : Set (Σ s, Var s) :=
  ⋃ j, (m.args j).vars

/-- Equation lemma unfolding `m.unmark` into `Term.func m.sym m.args`. -/
theorem unmark_eq (m : MarkedTerm Sig Var) : m.unmark = Term.func m.sym m.args := by rfl

@[simp]
theorem unmark_mk (f : Sig.TermSym)
    (args : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j)) :
    (MarkedTerm.mk f args).unmark = Term.func f args := by rfl

@[simp]
theorem vars_mk (f : Sig.TermSym)
    (args : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j)) :
    (MarkedTerm.mk f args).vars = ⋃ j, (args j).vars := by rfl

/-- Substituting into a constructed marked term substitutes into each argument. -/
theorem subst_mk (γ : Subst Sig Var) (f : Sig.TermSym)
    (args : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j)) :
    (MarkedTerm.mk f args).subst γ = ⟨f, fun j => (args j).subst γ⟩ := by rfl

@[simp]
theorem subst_sym (γ : Subst Sig Var) (m : MarkedTerm Sig Var) :
    (m.subst γ).sym = m.sym := by rfl

@[simp]
theorem subst_args (γ : Subst Sig Var) (m : MarkedTerm Sig Var) (j : Fin (Sig.arity m.sym)) :
    (m.subst γ).args j = (m.args j).subst γ := by rfl

@[simp]
theorem unmark_subst (γ : Subst Sig Var) (m : MarkedTerm Sig Var) :
    (m.subst γ).unmark = m.unmark.subst γ := by rfl

@[simp]
theorem vars_unmark (m : MarkedTerm Sig Var) : m.unmark.vars = m.vars := by rfl

end MarkedTerm

/-- A substitution `γ` satisfies a Boolean theory constraint `φ` iff `γ` maps every variable
occurring in `φ` to a semantic value in `Val` under which `φ` evaluates to `true`. -/
def Subst.Satisfies {UserSort : Type u} {Sig : BVSignature.{u, v, w} UserSort}
    {Var : SortExpr UserSort → Type w} (γ : Subst Sig Var)
    (φ : TheoryTerm Sig.ext (TheoryVar Var) .bool) : Prop :=
  ∃ σ : Valuation (TheoryVar Var),
    (∀ ts (x : TheoryVar Var ts), ⟨ts, x⟩ ∈ φ.vars → γ (.theory ts) x = .val ts (σ ts x)) ∧
    φ.eval σ = true

/-- Characterization of `Subst.Satisfies`. -/
theorem Subst.satisfies_iff {UserSort : Type u} {Sig : BVSignature.{u, v, w} UserSort}
    {Var : SortExpr UserSort → Type w} {γ : Subst Sig Var}
    {φ : TheoryTerm Sig.ext (TheoryVar Var) .bool} :
    γ.Satisfies φ ↔
      ∃ σ : Valuation (TheoryVar Var),
        (∀ ts (x : TheoryVar Var ts), ⟨ts, x⟩ ∈ φ.vars → γ (.theory ts) x = .val ts (σ ts x)) ∧
        φ.eval σ = true := by rfl

/-- A constrained rewrite rule `f(l₁, ..., lₖ) → r [φ]` of an LCTRS. Following Kop–Nishida
(2013), the left-hand side is rooted by a non-theory term symbol `f ∈ Σ_terms`, and every extra
variable in `Var(r) \ Var(l)` has a theory sort. -/
structure Rule {UserSort : Type u} (Sig : BVSignature.{u, v, w} UserSort)
    (Var : SortExpr UserSort → Type w) : Type (max u v w) where
  /-- Root term symbol `f ∈ Σ_terms` of the left-hand side. -/
  lhsRoot : Sig.TermSym
  /-- Argument terms of the left-hand side. -/
  lhsArgs : (j : Fin (Sig.arity lhsRoot)) → Term Sig Var (Sig.argSort lhsRoot j)
  /-- Right-hand side term `r` of matching sort. -/
  rhs : Term Sig Var (Sig.retSort lhsRoot)
  /-- Logical constraint `φ : bool`. -/
  constraint : TheoryTerm Sig.ext (TheoryVar Var) .bool
  /-- Every extra right-hand side variable `x ∈ Var(r) \ Var(l)` has a theory sort. -/
  rhs_extra_theory : ∀ p ∈ rhs.vars, p ∉ (Term.func lhsRoot lhsArgs).vars →
    ∃ ts, p.1 = .theory ts

namespace Rule

variable {UserSort : Type u} {Sig : BVSignature.{u, v, w} UserSort}
  {Var : SortExpr UserSort → Type w}

/-- The left-hand side term `f(l₁, ..., lₖ)` of a rule. -/
def lhs (ρ : Rule Sig Var) : Term Sig Var (Sig.retSort ρ.lhsRoot) :=
  .func ρ.lhsRoot ρ.lhsArgs

/-- Equation lemma for `Rule.lhs`. -/
theorem lhs_eq (ρ : Rule Sig Var) : ρ.lhs = .func ρ.lhsRoot ρ.lhsArgs := by rfl

/-- A substitution `γ` respects a rule `ρ = (l → r [φ])` iff `γ` maps every logical variable
in `Var(φ) ∪ (Var(r) \ Var(l))` to a value in `Val` and `⟦φγ⟧ = ⊤`. -/
def Respects (ρ : Rule Sig Var) (γ : Subst Sig Var) : Prop :=
  γ.Satisfies ρ.constraint ∧
    ∀ p ∈ ρ.rhs.vars, p ∉ ρ.lhs.vars → (γ p.1 p.2).IsValue

/-- Characterization of `Rule.Respects`. -/
theorem respects_iff (ρ : Rule Sig Var) (γ : Subst Sig Var) :
    ρ.Respects γ ↔
      γ.Satisfies ρ.constraint ∧
        ∀ p ∈ ρ.rhs.vars, p ∉ ρ.lhs.vars → (γ p.1 p.2).IsValue := by rfl

end Rule

/-- A logically constrained term rewrite system with bit-vector arithmetic (BV-LCTRS), given by
its set of constrained user rewrite rules (calculation rules `R_calc` are built into `Step`). -/
structure LCTRS {UserSort : Type u} (Sig : BVSignature.{u, v, w} UserSort)
    (Var : SortExpr UserSort → Type w) : Type (max u v w) where
  /-- The set of constrained user rewrite rules. -/
  rules : Set (Rule Sig Var)

/-- One-step LCTRS reduction `s →_R t` combining user rule steps (`rule`), calculation steps
(`calc`) for non-value theory symbols applied to values, and closure under contexts
(`congTheory`, `congFunc`). -/
inductive Step {UserSort : Type u} {Sig : BVSignature.{u, v, w} UserSort}
    {Var : SortExpr UserSort → Type w} (R : LCTRS Sig Var) :
    {s : SortExpr UserSort} → Term Sig Var s → Term Sig Var s → Prop where
  /-- Root application of a constrained user rule `ρ ∈ R` respected by `γ`. -/
  | rule {ρ : Rule Sig Var} (hρ : ρ ∈ R.rules) (γ : Subst Sig Var)
      (hresp : ρ.Respects γ) :
      Step R (ρ.lhs.subst γ) (ρ.rhs.subst γ)
  /-- Root calculation rule `f(v₁, ..., vₖ) → ⟦f(v₁, ..., vₖ)⟧` for non-value `f ∈ Σ_theory`. -/
  | evalCalc (f : TheorySym Sig.ext) (hf : ¬ f.IsVal)
      (vals : (j : Fin f.arity) → TheoryVal (f.argSort j)) :
      Step R (.theory f (fun j => .val (f.argSort j) (vals j)))
             (.val f.retSort (f.eval vals))
  /-- Reduction inside an argument of a theory symbol application. -/
  | congTheory (f : TheorySym Sig.ext)
      (args : (j : Fin f.arity) → Term Sig Var (.theory (f.argSort j)))
      (idx : Fin f.arity) {t' : Term Sig Var (.theory (f.argSort idx))}
      (hstep : Step R (args idx) t') :
      Step R (.theory f args) (.theory f (Function.update args idx t'))
  /-- Reduction inside an argument of a term symbol application. -/
  | congFunc (f : Sig.TermSym)
      (args : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j))
      (idx : Fin (Sig.arity f)) {t' : Term Sig Var (Sig.argSort f idx)}
      (hstep : Step R (args idx) t') :
      Step R (.func f args) (.func f (Function.update args idx t'))

/-- One-step reduction below the marked root symbol of a marked term `f#(t₁, ..., tₙ)`. -/
inductive MarkedStep {UserSort : Type u} {Sig : BVSignature.{u, v, w} UserSort}
    {Var : SortExpr UserSort → Type w} (R : LCTRS Sig Var) :
    MarkedTerm Sig Var → MarkedTerm Sig Var → Prop where
  /-- Reduce argument `idx` of `f#(args)` by one `Step R`. -/
  | arg (f : Sig.TermSym)
      (args : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j))
      (idx : Fin (Sig.arity f)) {t' : Term Sig Var (Sig.argSort f idx)}
      (hstep : Step R (args idx) t') :
      MarkedStep R ⟨f, args⟩ ⟨f, Function.update args idx t'⟩

/-- An LCTRS `R` is terminating iff `→_R` is terminating (strongly normalizing / no infinite
reduction sequence) at every sort, using `Cslib`'s `Relation.Terminating`. -/
def LCTRS.Terminating {UserSort : Type u} {Sig : BVSignature.{u, v, w} UserSort}
    {Var : SortExpr UserSort → Type w} (R : LCTRS Sig Var) : Prop :=
  ∀ s : SortExpr UserSort, Relation.Terminating (Step R (s := s))

/-- Characterization of `LCTRS.Terminating`. -/
theorem LCTRS.terminating_iff {UserSort : Type u} {Sig : BVSignature.{u, v, w} UserSort}
    {Var : SortExpr UserSort → Type w} (R : LCTRS Sig Var) :
    R.Terminating ↔ ∀ s : SortExpr UserSort, Relation.Terminating (Step R (s := s)) := by rfl

/-! ### Semantic Preservation for Ground Theory Terms -/

section GroundTheory

variable {UserSort : Type u} {Sig : BVSignature.{u, v, w} UserSort}
  {Var : SortExpr UserSort → Type w} {R : LCTRS Sig Var}

/-- Optional root theory symbol of a term (`some f` for `.theory f args`, `none` otherwise). -/
def Term.headTheory? : {s : SortExpr UserSort} → Term Sig Var s → Option (TheorySym Sig.ext)
  | _, .theory f _ => some f
  | _, _ => none

/-- Optional root term symbol of a term (`some f` for `.func f args`, `none` otherwise). -/
def Term.headFunc? : {s : SortExpr UserSort} → Term Sig Var s → Option Sig.TermSym
  | _, .func f _ => some f
  | _, _ => none

@[simp]
theorem Term.headTheory?_cast {s₁ s₂ : SortExpr UserSort} (hs : s₁ = s₂) (t : Term Sig Var s₁) :
    (hs ▸ t).headTheory? = t.headTheory? := by
  subst hs; rfl

@[simp]
theorem Term.headFunc?_cast {s₁ s₂ : SortExpr UserSort} (hs : s₁ = s₂) (t : Term Sig Var s₁) :
    (hs ▸ t).headFunc? = t.headFunc? := by
  subst hs; rfl

@[simp]
theorem Term.headFunc?_func (f : Sig.TermSym)
    (args : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j)) :
    (Term.func f args).headFunc? = some f := by rfl

@[simp]
theorem Term.headFunc?_theory (f : TheorySym Sig.ext)
    (args : (j : Fin f.arity) → Term Sig Var (.theory (f.argSort j))) :
    (Term.theory f args).headFunc? = none := by rfl

@[simp]
theorem Term.headFunc?_var {s : SortExpr UserSort} (x : Var s) :
    (Term.var (Sig := Sig) x).headFunc? = none := by rfl

/-- Any `Step R` starting at a theory-headed term `.theory f args` must be either `evalCalc` or
`congTheory` on `f`. -/
theorem step_theory_inv {f : TheorySym Sig.ext}
    {args : (j : Fin f.arity) → Term Sig Var (.theory (f.argSort j))}
    {t' : Term Sig Var (.theory f.retSort)}
    (hstep : Step R (.theory f args) t') :
    (¬ f.IsVal ∧ ∃ vals : (j : Fin f.arity) → TheoryVal (f.argSort j),
      args = (fun j => .val (f.argSort j) (vals j)) ∧ t' = .val f.retSort (f.eval vals)) ∨
    (∃ (idx : Fin f.arity) (u' : Term Sig Var (.theory (f.argSort idx))),
      Step R (args idx) u' ∧ t' = .theory f (Function.update args idx u')) := by
  suffices ∀ {s₀ : SortExpr UserSort} {u v : Term Sig Var s₀}, Step R u v →
      ∀ (f : TheorySym Sig.ext) (args : (j : Fin f.arity) → Term Sig Var (.theory (f.argSort j)))
        (hs : s₀ = .theory f.retSort),
        hs ▸ u = .theory f args →
        (¬ f.IsVal ∧ ∃ vals : (j : Fin f.arity) → TheoryVal (f.argSort j),
          args = (fun j => .val (f.argSort j) (vals j)) ∧
          hs ▸ v = .val f.retSort (f.eval vals)) ∨
        (∃ (idx : Fin f.arity) (u' : Term Sig Var (.theory (f.argSort idx))),
          Step R (args idx) u' ∧ hs ▸ v = .theory f (Function.update args idx u')) by
    exact this hstep f args rfl rfl
  intro s₀ u v hst
  cases hst with
  | rule hρ γ hresp =>
    intro f args hs heq
    have h := congrArg Term.headTheory? heq
    rw [Term.headTheory?_cast] at h
    unfold Rule.lhs at h
    simp [Term.headTheory?] at h
  | evalCalc g hg vals =>
    intro f args hs heq
    have h := congrArg Term.headTheory? heq
    rw [Term.headTheory?_cast] at h
    simp only [Term.headTheory?] at h
    have hgf : g = f := Option.some.inj h
    subst hgf
    injection heq with _ hargsEq
    exact Or.inl ⟨hg, vals, hargsEq.symm, rfl⟩
  | congTheory g gargs idx harg =>
    intro f args hs heq
    have h := congrArg Term.headTheory? heq
    rw [Term.headTheory?_cast] at h
    simp only [Term.headTheory?] at h
    have hgf : g = f := Option.some.inj h
    subst hgf
    injection heq with _ hargsEq
    subst hargsEq
    exact Or.inr ⟨idx, _, harg, rfl⟩
  | congFunc g gargs idx harg =>
    intro f args hs heq
    have h := congrArg Term.headTheory? heq
    rw [Term.headTheory?_cast] at h
    simp [Term.headTheory?] at h

/-- Any `Step R` starting at a term-symbol application `.func f args` is either a root rule step
using a rule with `lhsRoot = f` or a `congFunc` step on one argument. -/
theorem step_func_inv {f : Sig.TermSym}
    {args : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j)}
    {t' : Term Sig Var (Sig.retSort f)}
    (hstep : Step R (.func f args) t') :
    (∃ (ρ : Rule Sig Var) (_ : ρ ∈ R.rules) (hroot : ρ.lhsRoot = f) (γ : Subst Sig Var),
      ρ.Respects γ ∧
      (congrArg Sig.retSort hroot ▸ ρ.lhs.subst γ) = .func f args ∧
      (congrArg Sig.retSort hroot ▸ ρ.rhs.subst γ) = t') ∨
    (∃ (idx : Fin (Sig.arity f)) (u' : Term Sig Var (Sig.argSort f idx)),
      Step R (args idx) u' ∧ t' = .func f (Function.update args idx u')) := by
  suffices ∀ {s₀ : SortExpr UserSort} {u v : Term Sig Var s₀}, Step R u v →
      ∀ (f : Sig.TermSym) (args : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j))
        (hs : s₀ = Sig.retSort f),
        hs ▸ u = .func f args →
        (∃ (ρ : Rule Sig Var) (_ : ρ ∈ R.rules) (hroot : ρ.lhsRoot = f) (γ : Subst Sig Var),
          ρ.Respects γ ∧
          (congrArg Sig.retSort hroot ▸ ρ.lhs.subst γ) = .func f args ∧
          (congrArg Sig.retSort hroot ▸ ρ.rhs.subst γ) = hs ▸ v) ∨
        (∃ (idx : Fin (Sig.arity f)) (u' : Term Sig Var (Sig.argSort f idx)),
          Step R (args idx) u' ∧ hs ▸ v = .func f (Function.update args idx u')) by
    exact this hstep f args rfl rfl
  intro s₀ u v hst
  cases hst with
  | rule hρ γ hresp =>
    rename_i ρ
    intro f args hs heq
    have h := congrArg Term.headFunc? heq
    rw [Term.headFunc?_cast] at h
    unfold Rule.lhs at h
    simp only [Term.subst_func, Term.headFunc?] at h
    have hroot : ρ.lhsRoot = f := Option.some.inj h
    subst hroot
    exact Or.inl ⟨ρ, hρ, rfl, γ, hresp, heq, rfl⟩
  | evalCalc _ _ _ =>
    intro f args hs heq
    have h := congrArg Term.headFunc? heq
    rw [Term.headFunc?_cast] at h
    simp [Term.headFunc?] at h
  | congTheory _ _ _ _ =>
    intro f args hs heq
    have h := congrArg Term.headFunc? heq
    rw [Term.headFunc?_cast] at h
    simp [Term.headFunc?] at h
  | congFunc g gargs idx harg =>
    intro f args hs heq
    have h := congrArg Term.headFunc? heq
    rw [Term.headFunc?_cast] at h
    simp only [Term.headFunc?] at h
    have hgf : g = f := Option.some.inj h
    subst hgf
    injection heq with _ hargsEq
    subst hargsEq
    exact Or.inr ⟨idx, _, harg, rfl⟩

/-- Subterm inversion for a theory application: either `v` equals the whole term or lies in one
of the arguments. -/
theorem subterm_theory_inv {s₁ : SortExpr UserSort} {v : Term Sig Var s₁}
    {f : TheorySym Sig.ext}
    {args : (j : Fin f.arity) → Term Sig Var (.theory (f.argSort j))}
    (hsub : Term.Subterm v (.theory f args)) :
    (∃ hs : s₁ = .theory f.retSort, hs ▸ v = .theory f args) ∨
    (∃ j : Fin f.arity, Term.Subterm v (args j)) := by
  suffices ∀ {s₂ : SortExpr UserSort} {t : Term Sig Var s₂}, Term.Subterm v t →
      ∀ (f : TheorySym Sig.ext)
        (args : (j : Fin f.arity) → Term Sig Var (.theory (f.argSort j)))
        (hs : s₂ = .theory f.retSort),
        hs ▸ t = .theory f args →
        (∃ hs' : s₁ = .theory f.retSort, hs' ▸ v = .theory f args) ∨
        (∃ j : Fin f.arity, Term.Subterm v (args j)) by
    exact this hsub f args rfl rfl
  intro s₂ t hst
  cases hst with
  | refl _ =>
    intro f args hs heq
    exact Or.inl ⟨hs, heq⟩
  | theory g gargs j hsub' =>
    intro f args hs heq
    have h := congrArg Term.headTheory? heq
    rw [Term.headTheory?_cast] at h
    simp only [Term.headTheory?] at h
    have hgf : g = f := Option.some.inj h
    subst hgf
    injection heq with _ hargsEq
    subst hargsEq
    exact Or.inr ⟨j, hsub'⟩
  | func _ _ _ _ =>
    intro f args hs heq
    have h := congrArg Term.headTheory? heq
    rw [Term.headTheory?_cast] at h
    simp [Term.headTheory?] at h

/-- Subterm inversion for a term-symbol application: either `v` equals the whole term or lies in
one of the arguments. -/
theorem subterm_func_inv {s₁ : SortExpr UserSort} {v : Term Sig Var s₁}
    {f : Sig.TermSym}
    {args : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j)}
    (hsub : Term.Subterm v (.func f args)) :
    (∃ hs : s₁ = Sig.retSort f, hs ▸ v = .func f args) ∨
    (∃ j : Fin (Sig.arity f), Term.Subterm v (args j)) := by
  suffices ∀ {s₂ : SortExpr UserSort} {t : Term Sig Var s₂}, Term.Subterm v t →
      ∀ (f : Sig.TermSym)
        (args : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j))
        (hs : s₂ = Sig.retSort f),
        hs ▸ t = .func f args →
        (∃ hs' : s₁ = Sig.retSort f, hs' ▸ v = .func f args) ∨
        (∃ j : Fin (Sig.arity f), Term.Subterm v (args j)) by
    exact this hsub f args rfl rfl
  intro s₂ t hst
  cases hst with
  | refl _ =>
    intro f args hs heq
    exact Or.inl ⟨hs, heq⟩
  | theory _ _ _ _ =>
    intro f args hs heq
    have h := congrArg Term.headFunc? heq
    rw [Term.headFunc?_cast] at h
    simp [Term.headFunc?] at h
  | func g gargs j hsub' =>
    intro f args hs heq
    have h := congrArg Term.headFunc? heq
    rw [Term.headFunc?_cast] at h
    simp only [Term.headFunc?] at h
    have hgf : g = f := Option.some.inj h
    subst hgf
    injection heq with _ hargsEq
    subst hargsEq
    exact Or.inr ⟨j, hsub'⟩

/-- Value terms are normal forms with respect to `Step R`. -/
theorem not_step_val (s : TheorySort) (c : TheoryVal s) (t : Term Sig Var (.theory s)) :
    ¬ Step R (.val s c) t := by
  intro h
  rcases step_theory_inv h with ⟨hf, _, _, _⟩ | ⟨idx, _, _, _⟩
  · exact hf (TheorySym.isVal_val s c)
  · exact Fin.elim0 idx

/-- Value terms satisfy `Cslib`'s `Relation.Normal (Step R)`. -/
theorem normal_val (s : TheorySort) (c : TheoryVal s) :
    Relation.Normal (Step R) (.val s c) := by
  rintro ⟨t, hstep⟩
  exact not_step_val s c t hstep

/-- Variables are normal forms with respect to `Step R`. -/
theorem not_step_var {s : SortExpr UserSort} (x : Var s) (t : Term Sig Var s) :
    ¬ Step R (.var x) t := by
  intro h
  generalize heq : Term.var (Sig := Sig) (Var := Var) x = u at h
  cases h with
  | rule _ _ _ =>
    unfold Rule.lhs at heq
    simp only [Term.subst_func] at heq
    cases heq
  | evalCalc _ _ _ => cases heq
  | congTheory _ _ _ _ => cases heq
  | congFunc _ _ _ _ => cases heq

/-- Variables satisfy `Cslib`'s `Relation.Normal (Step R)`. -/
theorem normal_var {s : SortExpr UserSort} (x : Var s) :
    Relation.Normal (Step R) (.var x) := by
  rintro ⟨t, hstep⟩
  exact not_step_var x t hstep

/-- A theory term whose embedding equals `Term.val s c` must itself be `TheoryTerm.val s c`. -/
theorem ofTheory_eq_val_inv {s : TheorySort} {tt : TheoryTerm Sig.ext (TheoryVar Var) s}
    {c : TheoryVal s} (h : Term.ofTheory (Sig := Sig) tt = Term.val s c) :
    tt = TheoryTerm.val s c := by
  cases tt with
  | var _ => cases h
  | app k kargs =>
    have hk0 := congrArg Term.headTheory? h
    simp only [Term.ofTheory, Term.val, Term.headTheory?] at hk0
    cases k with
    | val s' c' =>
      have hk := Option.some.inj hk0
      have hval := TheorySym.val.inj hk
      have hc : c' = c := eq_of_heq hval.2
      subst hc
      rw [TheoryTerm.val_eq_app]
      congr 1
      funext m
      exact Fin.elim0 m
    | bnot | band | bor | bimp | biff | bvAdd _ | bvSub _ | bvMul _ | bvNeg _
    | bvEq _ | bvUlt _ | bvUle _ | bvUge _ | bvSlt _ | bvSle _ | bvSge _ | extra _ =>
      cases Option.some.inj hk0

/-- Helper: rewriting one argument of a ground theory term preserves its value and keeps it a
ground theory term. -/
theorem step_ofTheory_closed {s : TheorySort} {tt : TheoryTerm Sig.ext (TheoryVar Var) s}
    (hclosed : tt.vars = ∅) {t' : Term Sig Var (.theory s)}
    (hstep : Step R (Term.ofTheory tt) t') :
    ∃ tt' : TheoryTerm Sig.ext (TheoryVar Var) s,
      t' = Term.ofTheory tt' ∧ tt'.vars = ∅ ∧
      ∀ σ : Valuation (TheoryVar Var), tt'.eval σ = tt.eval σ := by
  induction tt with
  | var x =>
    exfalso
    have : (⟨_, x⟩ : Σ ts, TheoryVar Var ts) ∈ (TheoryTerm.var (Ext := Sig.ext) x).vars := by
      simp
    rw [hclosed] at this
    exact this
  | app f args ih =>
    rcases step_theory_inv hstep with ⟨_, vals, hargsEq, rfl⟩ | ⟨idx, u', harg, rfl⟩
    · have hargs : ∀ j, args j = .val (f.argSort j) (vals j) :=
        fun j => ofTheory_eq_val_inv (congrFun hargsEq j)
      refine ⟨.val f.retSort (f.eval vals), ?_, by simp, ?_⟩
      · exact (Term.ofTheory_val f.retSort (f.eval vals)).symm
      · intro σ
        simp only [TheoryTerm.eval_val, TheoryTerm.eval_app]
        congr 1
        funext j
        rw [hargs j, TheoryTerm.eval_val]
    · have hidx_closed : (args idx).vars = ∅ := by
        ext p
        constructor
        · intro hp
          have : p ∈ (TheoryTerm.app f args).vars := by
            rw [TheoryTerm.vars_app]; exact Set.mem_iUnion.mpr ⟨idx, hp⟩
          rw [hclosed] at this
          exact this
        · intro hp; exact False.elim hp
      obtain ⟨tt', htt', hclosed', heval'⟩ := ih idx hidx_closed harg
      let args' : (j : Fin f.arity) → TheoryTerm Sig.ext (TheoryVar Var) (f.argSort j) :=
        Function.update args idx tt'
      refine ⟨.app f args', ?_, ?_, ?_⟩
      · simp only [Term.ofTheory]
        congr 1
        funext j
        by_cases hj : j = idx
        · subst hj
          simp [args', htt']
        · simp [args', Function.update_of_ne hj]
      · ext p
        simp only [TheoryTerm.vars_app, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false,
          not_exists]
        intro j hp
        by_cases hj : j = idx
        · subst hj
          simp only [args', Function.update_self] at hp
          rw [hclosed'] at hp
          exact hp
        · simp only [args', Function.update_of_ne hj] at hp
          have : p ∈ (TheoryTerm.app f args).vars := by
            rw [TheoryTerm.vars_app]; exact Set.mem_iUnion.mpr ⟨j, hp⟩
          rw [hclosed] at this
          exact this
      · intro σ
        simp only [TheoryTerm.eval_app]
        congr 1
        funext j
        by_cases hj : j = idx
        · subst hj
          simp only [args', Function.update_self]
          exact heval' σ
        · simp [args', Function.update_of_ne hj]

/-- Multi-step reduction from a ground theory term preserves its ground theory structure and
semantic value. -/
theorem reflTransGen_step_ofTheory_closed {s : TheorySort}
    {tt : TheoryTerm Sig.ext (TheoryVar Var) s} (hclosed : tt.vars = ∅)
    {t' : Term Sig Var (.theory s)}
    (hsteps : Relation.ReflTransGen (Step R) (Term.ofTheory tt) t') :
    ∃ tt' : TheoryTerm Sig.ext (TheoryVar Var) s,
      t' = Term.ofTheory tt' ∧ tt'.vars = ∅ ∧
      ∀ σ : Valuation (TheoryVar Var), tt'.eval σ = tt.eval σ := by
  induction hsteps with
  | refl => exact ⟨tt, rfl, hclosed, fun _ => rfl⟩
  | tail _ hstep ih =>
    obtain ⟨tt₁, rfl, hcl₁, hev₁⟩ := ih
    obtain ⟨tt₂, rfl, hcl₂, hev₂⟩ := step_ofTheory_closed hcl₁ hstep
    exact ⟨tt₂, rfl, hcl₂, fun σ => (hev₂ σ).trans (hev₁ σ)⟩

/-- If a ground theory term reduces to a value constant `Term.val s c`, then `c` equals its
semantic evaluation under every valuation. -/
theorem eval_eq_of_reflTransGen_val {s : TheorySort}
    {tt : TheoryTerm Sig.ext (TheoryVar Var) s} (hclosed : tt.vars = ∅)
    {c : TheoryVal s}
    (hsteps : Relation.ReflTransGen (Step R) (Term.ofTheory tt) (.val s c))
    (σ : Valuation (TheoryVar Var)) :
    tt.eval σ = c := by
  obtain ⟨tt', htt', _, hev⟩ := reflTransGen_step_ofTheory_closed hclosed hsteps
  rw [← hev σ]
  cases tt' with
  | var x => cases htt'
  | app f args =>
    cases f with
    | val s' c' =>
      simp only [Term.ofTheory, Term.val] at htt'
      injection htt' with hf _
      have hval := TheorySym.val.inj hf
      have hc : c = c' := eq_of_heq hval.2
      rw [TheoryTerm.eval_app, TheorySym.eval_val, hc]
    | bnot | band | bor | bimp | biff | bvAdd _ | bvSub _ | bvMul _ | bvNeg _
    | bvEq _ | bvUlt _ | bvUle _ | bvUge _ | bvSlt _ | bvSle _ | bvSge _ | extra _ =>
      simp only [Term.ofTheory, Term.val] at htt'
      cases htt'

/-- Every ground theory term reduces via calculation steps to its semantic value. -/
theorem reflTransGen_ofTheory_eval {s : TheorySort}
    (tt : TheoryTerm Sig.ext (TheoryVar Var) s) (hclosed : tt.vars = ∅)
    (σ : Valuation (TheoryVar Var)) :
    Relation.ReflTransGen (Step R) (Term.ofTheory tt) (.val s (tt.eval σ)) := by
  induction tt with
  | var x =>
    exfalso
    have : (⟨_, x⟩ : Σ ts, TheoryVar Var ts) ∈ (TheoryTerm.var (Ext := Sig.ext) x).vars := by
      simp
    rw [hclosed] at this
    exact this
  | app f args ih =>
    have hargs : ∀ j : Fin f.arity,
        Relation.ReflTransGen (Step R) (Term.ofTheory (args j))
          (.val (f.argSort j) ((args j).eval σ)) := by
      intro j
      apply ih j
      ext p
      constructor
      · intro hp
        have : p ∈ (TheoryTerm.app f args).vars := by
          rw [TheoryTerm.vars_app]; exact Set.mem_iUnion.mpr ⟨j, hp⟩
        rw [hclosed] at this; exact this
      · intro hp; exact False.elim hp
    have hcong : ∀ (k : ℕ) (hk : k ≤ f.arity),
        Relation.ReflTransGen (Step R)
          (.theory f (fun j => Term.ofTheory (args j)))
          (.theory f (fun j =>
            if j.val < k then .val (f.argSort j) ((args j).eval σ)
            else Term.ofTheory (args j))) := by
      intro k
      induction k with
      | zero =>
        intro _; simp only [Nat.not_lt_zero, ↓reduceIte]; exact .refl
      | succ k ihk =>
        intro hk
        have hprev := ihk (Nat.le_of_succ_le hk)
        let idx : Fin f.arity := ⟨k, hk⟩
        have hstep_idx :
            Relation.ReflTransGen (Step R)
              (.theory f (fun j =>
                if j.val < k then .val (f.argSort j) ((args j).eval σ)
                else Term.ofTheory (args j)))
              (.theory f (fun j =>
                if j.val < k + 1 then .val (f.argSort j) ((args j).eval σ)
                else Term.ofTheory (args j))) := by
          let base : (j : Fin f.arity) → Term Sig Var (.theory (f.argSort j)) :=
            fun j => if j.val < k then .val (f.argSort j) ((args j).eval σ)
                     else Term.ofTheory (args j)
          have hlift : ∀ {u v : Term Sig Var (.theory (f.argSort idx))},
              Relation.ReflTransGen (Step R) u v →
              Relation.ReflTransGen (Step R)
                (.theory f (Function.update base idx u))
                (.theory f (Function.update base idx v)) := by
            intro u v huv
            induction huv with
            | refl => exact .refl
            | tail _ hstep ihu =>
              refine ihu.tail ?_
              have := Step.congTheory (R := R) f (Function.update base idx _) idx
                (by simpa only [Function.update_self] using hstep)
              simpa only [Function.update_idem] using this
          have h0 : Function.update base idx (Term.ofTheory (args idx)) = base := by
            funext j
            by_cases hj : j = idx
            · subst hj; simp [base, idx]
            · simp [Function.update_of_ne hj]
          have h1 : Function.update base idx (.val (f.argSort idx) ((args idx).eval σ)) =
              fun j => if j.val < k + 1 then .val (f.argSort j) ((args j).eval σ)
                       else Term.ofTheory (args j) := by
            funext j
            by_cases hj : j = idx
            · subst hj; simp [idx]
            · simp only [Function.update_of_ne hj, base]
              have hne : j.val ≠ k := fun h => hj (Fin.ext h)
              by_cases hlt : j.val < k
              · have hlt' : j.val < k + 1 := Nat.lt_succ_of_lt hlt
                simp [hlt, hlt']
              · have hlt' : ¬ j.val < k + 1 := by omega
                simp [hlt, hlt']
          change Relation.ReflTransGen (Step R) (.theory f base) _
          rw [← h0, ← h1]
          exact hlift (hargs idx)
        exact hprev.trans hstep_idx
    have hall := hcong f.arity (le_refl _)
    have heq : (fun j : Fin f.arity =>
        if j.val < f.arity then .val (f.argSort j) ((args j).eval σ)
        else Term.ofTheory (args j)) =
        (fun j : Fin f.arity => .val (f.argSort j) ((args j).eval σ)) := by
      funext j; simp [j.isLt]
    rw [heq] at hall
    cases f with
    | val s' c =>
      have hfin : (fun j : Fin (TheorySym.val (Ext := Sig.ext) s' c).arity =>
          Term.ofTheory (Sig := Sig) (Var := Var) (args j)) = (fun j => Fin.elim0 j) := by
        funext j; exact Fin.elim0 j
      rw [TheoryTerm.eval_app, TheorySym.eval_val]
      simp only [Term.ofTheory, Term.val, hfin]
      exact .refl
    | bnot | band | bor | bimp | biff | bvAdd _ | bvSub _ | bvMul _ | bvNeg _
    | bvEq _ | bvUlt _ | bvUle _ | bvUge _ | bvSlt _ | bvSle _ | bvSge _ | extra _ =>
      rw [TheoryTerm.eval_app]
      exact hall.tail (Step.evalCalc _ (by simp) (fun j => (args j).eval σ))

end GroundTheory

/-! ### Dependency Pairs, Chains, Processors, and Dependency Graphs -/

section DPDefs

variable {UserSort : Type u} {Sig : BVSignature.{u, v, w} UserSort}
  {Var : SortExpr UserSort → Type w}

/-- A term function symbol `f ∈ Σ_terms` is a *defined symbol* of `R` (`f ∈ D_R`) iff it occurs
at the root of the left-hand side of some rule in `R`. -/
def IsDefined (R : LCTRS Sig Var) (f : Sig.TermSym) : Prop :=
  ∃ ρ ∈ R.rules, ρ.lhsRoot = f

/-- A dependency pair `s# → t# [φ]` (Section 3 of `arXiv:2307.14094`). -/
structure DP (Sig : BVSignature.{u, v, w} UserSort)
    (Var : SortExpr UserSort → Type w) : Type (max u v w) where
  /-- Marked left-hand side `s#`. -/
  lhs : MarkedTerm Sig Var
  /-- Marked right-hand side `t#`. -/
  rhs : MarkedTerm Sig Var
  /-- Logical constraint `φ : bool`. -/
  constraint : TheoryTerm Sig.ext (TheoryVar Var) .bool

/-- A substitution `γ` *respects* a dependency pair `dp = (s# → t# [φ])` iff
`Ran(γ |_{Var(φ) ∪ (Var(t) \ Var(s))}) ⊆ Val` and `⟦φγ⟧ = ⊤` (Section 3, line 314). -/
def DP.Respects (dp : DP Sig Var) (γ : Subst Sig Var) : Prop :=
  γ.Satisfies dp.constraint ∧
    ∀ p ∈ dp.rhs.vars, p ∉ dp.lhs.vars → (γ p.1 p.2).IsValue

/-- The set `DP(R)` of dependency pairs of an LCTRS `R`: all `l# → t# [φ]` where
`(l → r [φ]) ∈ R`, `t` is a subterm of `r`, and `root(t) ∈ D_R` (Section 3, line 310). -/
def dpSet (R : LCTRS Sig Var) : Set (DP Sig Var) :=
  { dp | ∃ ρ ∈ R.rules,
      dp.lhs = ⟨ρ.lhsRoot, ρ.lhsArgs⟩ ∧
      dp.constraint = ρ.constraint ∧
      IsDefined R dp.rhs.sym ∧
      Term.Subterm dp.rhs.unmark ρ.rhs }

/-- A 2-step dependency chain `dp₁, dp₂`: there exist substitutions `γ₁, γ₂` respecting
`dp₁, dp₂` respectively such that `dp₁.rhs γ₁ →_R^* dp₂.lhs γ₂`. -/
def ChainStep (R : LCTRS Sig Var) (dp₁ dp₂ : DP Sig Var) : Prop :=
  ∃ γ₁ γ₂ : Subst Sig Var,
    dp₁.Respects γ₁ ∧ dp₂.Respects γ₂ ∧
    Relation.ReflTransGen (MarkedStep R) (dp₁.rhs.subst γ₁) (dp₂.lhs.subst γ₂)

/-- Existence of an infinite `P`-chain (Section 3, lines 313–314). -/
def HasInfiniteChain (R : LCTRS Sig Var) (P : Set (DP Sig Var)) : Prop :=
  ∃ (ρ : ℕ → DP Sig Var) (γ : ℕ → Subst Sig Var),
    (∀ k, ρ k ∈ P) ∧
    (∀ k, (ρ k).Respects (γ k)) ∧
    (∀ k, Relation.ReflTransGen (MarkedStep R)
      ((ρ k).rhs.subst (γ k)) ((ρ (k + 1)).lhs.subst (γ (k + 1))))

/-- A DP problem `(P, R)` is *chain-free* iff there is no infinite `P`-chain (Section 3,
line 322). -/
def ChainFree (R : LCTRS Sig Var) (P : Set (DP Sig Var)) : Prop :=
  ¬ HasInfiniteChain R P

/-- A DP processor maps a DP problem `P` to a set of subproblems `Proc(P)` (Section 3,
line 328). -/
abbrev DPProcessor (Sig : BVSignature.{u, v, w} UserSort)
    (Var : SortExpr UserSort → Type w) :=
  Set (DP Sig Var) → Set (Set (DP Sig Var))

/-- A DP processor `Proc` is *sound* for `R` iff for every DP problem `P`, `P` is chain-free
whenever every subproblem `Q ∈ Proc(P)` is chain-free (Section 3, line 329). -/
def DPProcessor.IsSound (R : LCTRS Sig Var) (Proc : DPProcessor Sig Var) : Prop :=
  ∀ P : Set (DP Sig Var), (∀ Q ∈ Proc P, ChainFree R Q) → ChainFree R P

/-- The dependency graph `DG(P)` of a DP problem `P`, represented as a Mathlib `Digraph` on
the subtype `P` (Section 3, line 337). -/
def depGraph (R : LCTRS Sig Var) (P : Set (DP Sig Var)) : Digraph P where
  Adj u v := ChainStep R u.1 v.1

/-- A directed graph `G` on `P` is a *DG approximation* of `P` iff `DG(P) ≤ G`, i.e., `G`
contains every edge of `DG(P)` (Section 3, line 338). -/
def IsDGApprox (R : LCTRS Sig Var) (P : Set (DP Sig Var)) (G : Digraph P) : Prop :=
  depGraph R P ≤ G

/-- A subset `S` of vertices of a directed graph `G` is a *cyclic (non-trivial) strongly
connected component* iff it is the mutual-reachability equivalence class of some vertex lying
on a directed cycle. -/
def IsCyclicSCC {V : Type*} (G : Digraph V) (S : Set V) : Prop :=
  ∃ u : V, Relation.TransGen G.Adj u u ∧
    S = {v | Relation.ReflTransGen G.Adj u v ∧ Relation.ReflTransGen G.Adj v u}

/-- The dependency graph processor `Proc_DG` induced by a family of DG approximations `approx`:
maps each DP problem `P` to the set of node sets of cyclic SCCs in `approx P` (Section 3,
lines 355–361). -/
def procDG (approx : (P : Set (DP Sig Var)) → Digraph P) : DPProcessor Sig Var :=
  fun P => { Q | ∃ S : Set P, IsCyclicSCC (approx P) S ∧ Q = Subtype.val '' S }

/-- Every step of `MarkedStep R` preserves the marked root symbol `sym`. -/
theorem reflTransGen_markedStep_sym {R : LCTRS Sig Var} {m₁ m₂ : MarkedTerm Sig Var}
    (h : Relation.ReflTransGen (MarkedStep R) m₁ m₂) : m₁.sym = m₂.sym := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    cases hstep
    exact ih

/-- Multi-step reduction on marked terms with the same root symbol `f` is equivalent to
componentwise multi-step reduction on each argument. -/
theorem reflTransGen_markedStep_iff {R : LCTRS Sig Var} (f : Sig.TermSym)
    (args₁ args₂ : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j)) :
    Relation.ReflTransGen (MarkedStep R) ⟨f, args₁⟩ ⟨f, args₂⟩ ↔
      ∀ j, Relation.ReflTransGen (Step R) (args₁ j) (args₂ j) := by
  constructor
  · intro h
    suffices ∀ m₁ m₂ : MarkedTerm Sig Var,
        Relation.ReflTransGen (MarkedStep R) m₁ m₂ →
        ∀ (g : Sig.TermSym) (a₁ a₂ : (j : Fin (Sig.arity g)) → Term Sig Var (Sig.argSort g j)),
          m₁ = ⟨g, a₁⟩ → m₂ = ⟨g, a₂⟩ →
          ∀ j, Relation.ReflTransGen (Step R) (a₁ j) (a₂ j) by
      exact this ⟨f, args₁⟩ ⟨f, args₂⟩ h f args₁ args₂ rfl rfl
    intro m₁ m₂ hm
    induction hm with
    | refl =>
      intro g a₁ a₂ h1 h2 j
      rw [h1] at h2
      injection h2 with _ ha
      rw [ha]
    | tail hab hbc ih =>
      intro g a₁ a₂ h1 h2 j
      cases hbc with
      | arg g' mid idx hstep =>
        injection h2 with hg ha
        subst hg
        have ha' := eq_of_heq ha
        subst ha'
        have ihj := ih g' a₁ mid h1 rfl j
        by_cases hj : j = idx
        · subst hj
          simp only [Function.update_self]
          exact ihj.tail hstep
        · simpa only [Function.update_of_ne hj] using ihj
  · intro hall
    have hstep : ∀ (k : ℕ) (hk : k ≤ Sig.arity f),
        Relation.ReflTransGen (MarkedStep R)
          ⟨f, args₁⟩
          ⟨f, fun j => if j.val < k then args₂ j else args₁ j⟩ := by
      intro k
      induction k with
      | zero =>
        intro _; simp only [Nat.not_lt_zero, ↓reduceIte]; exact .refl
      | succ k ihk =>
        intro hk
        have hprev := ihk (Nat.le_of_succ_le hk)
        let idx : Fin (Sig.arity f) := ⟨k, hk⟩
        let base : (j : Fin (Sig.arity f)) → Term Sig Var (Sig.argSort f j) :=
          fun j => if j.val < k then args₂ j else args₁ j
        have hlift : ∀ {u v : Term Sig Var (Sig.argSort f idx)},
            Relation.ReflTransGen (Step R) u v →
            Relation.ReflTransGen (MarkedStep R)
              ⟨f, Function.update base idx u⟩
              ⟨f, Function.update base idx v⟩ := by
          intro u v huv
          induction huv with
          | refl => exact .refl
          | tail _ hst ihu =>
            refine ihu.tail ?_
            have := MarkedStep.arg (R := R) f (Function.update base idx _) idx
              (by simpa only [Function.update_self] using hst)
            simpa only [Function.update_idem] using this
        have h0 : Function.update base idx (args₁ idx) = base := by
          funext j
          by_cases hj : j = idx
          · subst hj; simp [base, idx]
          · simp [Function.update_of_ne hj]
        have h1 : Function.update base idx (args₂ idx) =
            fun j => if j.val < k + 1 then args₂ j else args₁ j := by
          funext j
          by_cases hj : j = idx
          · subst hj; simp [idx]
          · simp only [Function.update_of_ne hj, base]
            have hne : j.val ≠ k := fun h => hj (Fin.ext h)
            by_cases hlt : j.val < k
            · have hlt' : j.val < k + 1 := Nat.lt_succ_of_lt hlt
              simp [hlt, hlt']
            · have hlt' : ¬ j.val < k + 1 := by omega
              simp [hlt, hlt']
        refine hprev.trans ?_
        change Relation.ReflTransGen (MarkedStep R) ⟨f, base⟩ _
        rw [← h0, ← h1]
        exact hlift (hall idx)
    have hfin := hstep (Sig.arity f) (le_refl _)
    have heq : (fun j : Fin (Sig.arity f) => if j.val < Sig.arity f then args₂ j else args₁ j) =
        args₂ := by
      funext j; simp [j.isLt]
    simpa only [heq] using hfin

/-- Characterization of `IsDefined`. -/
theorem isDefined_iff (R : LCTRS Sig Var) (f : Sig.TermSym) :
    IsDefined R f ↔ ∃ ρ ∈ R.rules, ρ.lhsRoot = f := by rfl

/-- Characterization of `DP.Respects`. -/
theorem DP.respects_iff (dp : DP Sig Var) (γ : Subst Sig Var) :
    dp.Respects γ ↔
      γ.Satisfies dp.constraint ∧
        ∀ p ∈ dp.rhs.vars, p ∉ dp.lhs.vars → (γ p.1 p.2).IsValue := by rfl

/-- Characterization of membership in `dpSet R`. -/
theorem mem_dpSet_iff (R : LCTRS Sig Var) (dp : DP Sig Var) :
    dp ∈ dpSet R ↔
      ∃ ρ ∈ R.rules,
        dp.lhs = ⟨ρ.lhsRoot, ρ.lhsArgs⟩ ∧
        dp.constraint = ρ.constraint ∧
        IsDefined R dp.rhs.sym ∧
        Term.Subterm dp.rhs.unmark ρ.rhs := by rfl

/-- Characterization of `ChainStep`. -/
theorem chainStep_iff (R : LCTRS Sig Var) (dp₁ dp₂ : DP Sig Var) :
    ChainStep R dp₁ dp₂ ↔
      ∃ γ₁ γ₂ : Subst Sig Var,
        dp₁.Respects γ₁ ∧ dp₂.Respects γ₂ ∧
        Relation.ReflTransGen (MarkedStep R) (dp₁.rhs.subst γ₁) (dp₂.lhs.subst γ₂) := by rfl

/-- Characterization of `HasInfiniteChain`. -/
theorem hasInfiniteChain_iff (R : LCTRS Sig Var) (P : Set (DP Sig Var)) :
    HasInfiniteChain R P ↔
      ∃ (ρ : ℕ → DP Sig Var) (γ : ℕ → Subst Sig Var),
        (∀ k, ρ k ∈ P) ∧
        (∀ k, (ρ k).Respects (γ k)) ∧
        (∀ k, Relation.ReflTransGen (MarkedStep R)
          ((ρ k).rhs.subst (γ k)) ((ρ (k + 1)).lhs.subst (γ (k + 1)))) := by rfl

/-- Characterization of `ChainFree`. -/
theorem chainFree_iff (R : LCTRS Sig Var) (P : Set (DP Sig Var)) :
    ChainFree R P ↔ ¬ HasInfiniteChain R P := by rfl

/-- Characterization of `DPProcessor.IsSound`. -/
theorem DPProcessor.isSound_iff (R : LCTRS Sig Var) (Proc : DPProcessor Sig Var) :
    Proc.IsSound R ↔ ∀ P : Set (DP Sig Var), (∀ Q ∈ Proc P, ChainFree R Q) → ChainFree R P := by
  rfl

/-- Characterization of adjacency in `depGraph R P`. -/
theorem depGraph_adj_iff (R : LCTRS Sig Var) (P : Set (DP Sig Var)) (u v : P) :
    (depGraph R P).Adj u v ↔ ChainStep R u.1 v.1 := by rfl

/-- Characterization of `IsDGApprox`. -/
theorem isDGApprox_iff (R : LCTRS Sig Var) (P : Set (DP Sig Var)) (G : Digraph P) :
    IsDGApprox R P G ↔ ∀ u v : P, ChainStep R u.1 v.1 → G.Adj u v := by rfl

/-- Characterization of `IsCyclicSCC`. -/
theorem isCyclicSCC_iff {V : Type*} (G : Digraph V) (S : Set V) :
    IsCyclicSCC G S ↔
      ∃ u : V, Relation.TransGen G.Adj u u ∧
        S = {v | Relation.ReflTransGen G.Adj u v ∧ Relation.ReflTransGen G.Adj v u} := by rfl

/-- Characterization of membership in `procDG approx P`. -/
theorem mem_procDG_iff (approx : (P : Set (DP Sig Var)) → Digraph P)
    (P Q : Set (DP Sig Var)) :
    Q ∈ procDG approx P ↔
      ∃ S : Set P, IsCyclicSCC (approx P) S ∧ Q = Subtype.val '' S := by rfl

/-- The empty DP problem `∅` is trivially chain-free. -/
theorem chainFree_empty (R : LCTRS Sig Var) : ChainFree R ∅ := by
  rintro ⟨ρ, _, hmem, _, _⟩
  exact hmem 0

/-- Monotonicity of chain-freeness under inclusion of DP problems. -/
theorem ChainFree.mono {R : LCTRS Sig Var} {P Q : Set (DP Sig Var)}
    (hQ : ChainFree R Q) (hPQ : P ⊆ Q) : ChainFree R P := by
  rintro ⟨ρ, γ, hmem, hresp, hsteps⟩
  exact hQ ⟨ρ, γ, fun k => hPQ (hmem k), hresp, hsteps⟩

end DPDefs

end Papers.arxiv_2307_14094

end
