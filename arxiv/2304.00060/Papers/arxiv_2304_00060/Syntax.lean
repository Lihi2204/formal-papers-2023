module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harald Ruess, Natarajan Shankar,
   "Evidential Transactions with Cyberlogic", arXiv:2304.00060,
   https://arxiv.org/abs/2304.00060. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.Operators
public import Mathlib.Data.Set.Image

/-!
# Multi-Sorted First-Order Cyberlogic Syntax

This module formalizes the multi-sorted first-order syntax of Cyberlogic from Chapter 2 of
Harald Ruess and Natarajan Shankar, *Evidential Transactions with Cyberlogic* (`arXiv:2304.00060`,
`main.tex:409-500`).

## Main definitions

- `Papers.arxiv_2304_00060.Signature`: multi-sorted first-order signature with a distinguished
  sort `principalSort` representing `Principal`, sorted constants, function symbols, and relation
  symbols.
- `Papers.arxiv_2304_00060.Var`, `Papers.arxiv_2304_00060.Term`: well-scoped de Bruijn
  variables and multi-sorted terms.
- `Papers.arxiv_2304_00060.Formula`, `Papers.arxiv_2304_00060.Sentence`: Cyberlogic formulas
  extending intuitionistic first-order logic with the attestation modality `K ▷ φ`
  (`Formula.attest`) and the multi-principal knowledge modality `KB_Q(φ)` (`Formula.know`).
- `Papers.arxiv_2304_00060.Formula.rename`, `Papers.arxiv_2304_00060.Formula.subst`,
  `Papers.arxiv_2304_00060.Formula.subst0`, `Papers.arxiv_2304_00060.Formula.size`:
  capture-avoiding renaming, substitution, and structural size.

## Main results

- `Term.rename_comp`, `Term.subst_comp`, `Term.subst0_shift`: substitution algebra on terms.
- `Formula.rename_comp`, `Formula.subst_comp`, `Formula.subst0_shift`: substitution algebra on
  formulas.
- `Formula.size_subst`, `Formula.size_subst0`: term substitution preserves formula size.
-/

public section

namespace Papers.arxiv_2304_00060

universe u

/-- A multi-sorted first-order Cyberlogic signature (`main.tex:411-417`) containing a distinguished
sort `principalSort` (`Principal`), sorted constant symbols, function symbols, and relation
symbols. -/
structure Signature where
  /-- The type of sort identifiers in the signature. -/
  SortId : Type u
  /-- The distinguished sort `Principal` of attesting and knowing authorities. -/
  principalSort : SortId
  /-- Sorted constant symbols. -/
  Const : SortId → Type u
  /-- Sorted function symbols indexed by arity, argument sorts, and return sort. -/
  Func : (n : ℕ) → (Fin n → SortId) → SortId → Type u
  /-- Sorted relation symbols indexed by arity and argument sorts. -/
  Rel : (n : ℕ) → (Fin n → SortId) → Type u

/-- Well-scoped de Bruijn variable of sort `s` in typing context `ctx`. -/
inductive Var {SortId : Type u} : List SortId → SortId → Type u where
  /-- The most recently bound variable. -/
  | zero {s : SortId} {ctx : List SortId} : Var (s :: ctx) s
  /-- Shift an existing variable past one binder. -/
  | succ {s s' : SortId} {ctx : List SortId} : Var ctx s → Var (s' :: ctx) s

/-- A sort-preserving variable renaming from context `ctx` to context `ctx'`. -/
@[ext]
structure Renaming {SortId : Type u} (ctx ctx' : List SortId) : Type u where
  /-- Underlying sort-preserving map on de Bruijn variables. -/
  toFun : ∀ {s : SortId}, Var ctx s → Var ctx' s

namespace Renaming

variable {SortId : Type u}

/-- The identity renaming on a typing context. -/
@[expose]
def id {ctx : List SortId} : Renaming ctx ctx :=
  ⟨fun v ↦ v⟩

/-- Composition of renamings (`ρ₂` applied after `ρ₁`). -/
@[expose]
def comp {ctx₁ ctx₂ ctx₃ : List SortId} (ρ₂ : Renaming ctx₂ ctx₃) (ρ₁ : Renaming ctx₁ ctx₂) :
    Renaming ctx₁ ctx₃ :=
  ⟨fun v ↦ ρ₂.toFun (ρ₁.toFun v)⟩

/-- Weakening renaming that shifts every variable past one newly bound variable of sort `s`. -/
@[expose]
def shift (s : SortId) {ctx : List SortId} : Renaming ctx (s :: ctx) :=
  ⟨fun v ↦ .succ v⟩

/-- Lift a renaming under a binder of sort `s`. -/
@[expose]
def lift (s : SortId) {ctx ctx' : List SortId} (ρ : Renaming ctx ctx') :
    Renaming (s :: ctx) (s :: ctx') :=
  ⟨fun {_} v ↦ match v with
    | .zero => .zero
    | .succ v => .succ (ρ.toFun v)⟩

@[simp]
theorem id_toFun {ctx : List SortId} {s : SortId} (v : Var ctx s) :
    (Renaming.id (ctx := ctx)).toFun v = v := rfl

@[simp]
theorem comp_toFun {ctx₁ ctx₂ ctx₃ : List SortId} (ρ₂ : Renaming ctx₂ ctx₃)
    (ρ₁ : Renaming ctx₁ ctx₂) {s : SortId} (v : Var ctx₁ s) :
    (Renaming.comp ρ₂ ρ₁).toFun v = ρ₂.toFun (ρ₁.toFun v) := rfl

@[simp]
theorem shift_toFun {ctx : List SortId} {s s' : SortId} (v : Var ctx s') :
    (Renaming.shift s).toFun v = .succ v := rfl

@[simp]
theorem lift_toFun_zero {ctx ctx' : List SortId} (s : SortId) (ρ : Renaming ctx ctx') :
    (Renaming.lift s ρ).toFun (.zero : Var (s :: ctx) s) = .zero := rfl

@[simp]
theorem lift_toFun_succ {ctx ctx' : List SortId} (s s' : SortId) (ρ : Renaming ctx ctx')
    (v : Var ctx s') :
    (Renaming.lift s ρ).toFun (.succ v) = .succ (ρ.toFun v) := rfl

/-- Lifting the identity renaming yields the identity renaming. -/
@[simp]
theorem lift_id {ctx : List SortId} (s : SortId) :
    Renaming.lift s (Renaming.id (ctx := ctx)) = Renaming.id := by
  ext s' v
  cases v <;> simp

/-- Lifting distributes over renaming composition. -/
theorem lift_comp {ctx₁ ctx₂ ctx₃ : List SortId} (s : SortId)
    (ρ₂ : Renaming ctx₂ ctx₃) (ρ₁ : Renaming ctx₁ ctx₂) :
    Renaming.lift s (Renaming.comp ρ₂ ρ₁) =
      Renaming.comp (Renaming.lift s ρ₂) (Renaming.lift s ρ₁) := by
  ext s' v
  cases v <;> simp

end Renaming

/-- Well-sorted Cyberlogic terms over signature `sig` in variable context `ctx`
(`main.tex:414-417`). -/
inductive Term (sig : Signature.{u}) (ctx : List sig.SortId) : sig.SortId → Type u where
  /-- A sorted logical variable. -/
  | var {s : sig.SortId} : Var ctx s → Term sig ctx s
  /-- A sorted constant symbol. -/
  | const {s : sig.SortId} : sig.Const s → Term sig ctx s
  /-- Application of a sorted function symbol to well-sorted argument terms. -/
  | func {n : ℕ} {args : Fin n → sig.SortId} {ret : sig.SortId}
      (f : sig.Func n args ret) (ts : ∀ i : Fin n, Term sig ctx (args i)) : Term sig ctx ret

/-- A term of the distinguished sort `Principal`. -/
abbrev PrincipalTerm (sig : Signature.{u}) (ctx : List sig.SortId) : Type u :=
  Term sig ctx sig.principalSort

/-- A sort-preserving simultaneous substitution mapping variables in `ctx` to terms in `ctx'`. -/
@[ext]
structure Subst (sig : Signature.{u}) (ctx ctx' : List sig.SortId) : Type u where
  /-- Underlying sort-preserving assignment of terms to variables. -/
  toFun : ∀ {s : sig.SortId}, Var ctx s → Term sig ctx' s

namespace Term

variable {sig : Signature.{u}}

/-- Apply a renaming to all free variables of a term. -/
@[expose]
def rename {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx') :
    ∀ {s : sig.SortId}, Term sig ctx s → Term sig ctx' s
  | _, .var v => .var (ρ.toFun v)
  | _, .const c => .const c
  | _, .func f ts => .func f (fun i ↦ Term.rename ρ (ts i))

/-- Shift all free variables in a term past one newly bound variable of sort `s`. -/
@[expose]
def shift (s : sig.SortId) {ctx : List sig.SortId} {s' : sig.SortId} (t : Term sig ctx s') :
    Term sig (s :: ctx) s' :=
  Term.rename (Renaming.shift s) t

@[simp]
theorem rename_var {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx') {s : sig.SortId}
    (v : Var ctx s) :
    Term.rename ρ (.var v : Term sig ctx s) = .var (ρ.toFun v) := rfl

@[simp]
theorem rename_const {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx') {s : sig.SortId}
    (c : sig.Const s) :
    Term.rename ρ (.const c : Term sig ctx s) = .const c := rfl

@[simp]
theorem rename_func {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx')
    {n : ℕ} {args : Fin n → sig.SortId} {ret : sig.SortId}
    (f : sig.Func n args ret) (ts : ∀ i : Fin n, Term sig ctx (args i)) :
    Term.rename ρ (.func f ts) = .func f (fun i ↦ Term.rename ρ (ts i)) := rfl

@[simp]
theorem shift_var {ctx : List sig.SortId} (s s' : sig.SortId) (v : Var ctx s') :
    Term.shift (sig := sig) s (.var v) = .var (.succ v) := rfl

@[simp]
theorem shift_const {ctx : List sig.SortId} (s s' : sig.SortId) (c : sig.Const s') :
    Term.shift (sig := sig) (ctx := ctx) s (.const c) = .const c := rfl

@[simp]
theorem shift_func {ctx : List sig.SortId} (s : sig.SortId)
    {n : ℕ} {args : Fin n → sig.SortId} {ret : sig.SortId}
    (f : sig.Func n args ret) (ts : ∀ i : Fin n, Term sig ctx (args i)) :
    Term.shift (sig := sig) s (.func f ts) = .func f (fun i ↦ Term.shift s (ts i)) := rfl

/-- Renaming with the identity renaming leaves a term unchanged. -/
@[simp]
theorem rename_id {ctx : List sig.SortId} {s : sig.SortId} (t : Term sig ctx s) :
    Term.rename Renaming.id t = t := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | func f ts ih =>
    simp only [rename_func]
    congr 1
    funext i
    exact ih i

/-- Renaming a term is functorial under renaming composition. -/
theorem rename_comp {ctx₁ ctx₂ ctx₃ : List sig.SortId}
    (ρ₂ : Renaming ctx₂ ctx₃) (ρ₁ : Renaming ctx₁ ctx₂)
    {s : sig.SortId} (t : Term sig ctx₁ s) :
    Term.rename ρ₂ (Term.rename ρ₁ t) = Term.rename (Renaming.comp ρ₂ ρ₁) t := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | func f ts ih =>
    simp only [rename_func]
    congr 1
    funext i
    exact ih i

/-- Apply a simultaneous substitution to a term. -/
@[expose]
def subst {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx') :
    ∀ {s : sig.SortId}, Term sig ctx s → Term sig ctx' s
  | _, .var v => σ.toFun v
  | _, .const c => .const c
  | _, .func f ts => .func f (fun i ↦ Term.subst σ (ts i))

@[simp]
theorem subst_var {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx') {s : sig.SortId}
    (v : Var ctx s) :
    Term.subst σ (.var v : Term sig ctx s) = σ.toFun v := rfl

@[simp]
theorem subst_const {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx') {s : sig.SortId}
    (c : sig.Const s) :
    Term.subst σ (.const c : Term sig ctx s) = .const c := rfl

@[simp]
theorem subst_func {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx')
    {n : ℕ} {args : Fin n → sig.SortId} {ret : sig.SortId}
    (f : sig.Func n args ret) (ts : ∀ i : Fin n, Term sig ctx (args i)) :
    Term.subst σ (.func f ts) = .func f (fun i ↦ Term.subst σ (ts i)) := rfl

end Term

namespace Subst

variable {sig : Signature.{u}}

/-- The identity substitution mapping every variable to itself. -/
@[expose]
def id {ctx : List sig.SortId} : Subst sig ctx ctx :=
  ⟨fun v ↦ .var v⟩

/-- Embed a renaming as a variable-to-variable substitution. -/
@[expose]
def ofRenaming {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx') : Subst sig ctx ctx' :=
  ⟨fun v ↦ .var (ρ.toFun v)⟩

/-- Composition of substitutions (`σ₂` applied after `σ₁`). -/
@[expose]
def comp {ctx₁ ctx₂ ctx₃ : List sig.SortId}
    (σ₂ : Subst sig ctx₂ ctx₃) (σ₁ : Subst sig ctx₁ ctx₂) : Subst sig ctx₁ ctx₃ :=
  ⟨fun v ↦ Term.subst σ₂ (σ₁.toFun v)⟩

/-- Lift a substitution under a binder of sort `s`. -/
@[expose]
def lift (s : sig.SortId) {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx') :
    Subst sig (s :: ctx) (s :: ctx') :=
  ⟨fun {_} v ↦ match v with
    | .zero => .var .zero
    | .succ v => Term.shift s (σ.toFun v)⟩

/-- Substitute term `t` for the most recently bound variable `Var.zero`, shifting all other
variables down by one. -/
@[expose]
def single {ctx : List sig.SortId} {s : sig.SortId} (t : Term sig ctx s) :
    Subst sig (s :: ctx) ctx :=
  ⟨fun {_} v ↦ match v with
    | .zero => t
    | .succ v => .var v⟩

@[simp]
theorem id_toFun {ctx : List sig.SortId} {s : sig.SortId} (v : Var ctx s) :
    (Subst.id (sig := sig) (ctx := ctx)).toFun v = .var v := rfl

@[simp]
theorem ofRenaming_toFun {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx')
    {s : sig.SortId} (v : Var ctx s) :
    (Subst.ofRenaming (sig := sig) ρ).toFun v = .var (ρ.toFun v) := rfl

@[simp]
theorem comp_toFun {ctx₁ ctx₂ ctx₃ : List sig.SortId}
    (σ₂ : Subst sig ctx₂ ctx₃) (σ₁ : Subst sig ctx₁ ctx₂)
    {s : sig.SortId} (v : Var ctx₁ s) :
    (Subst.comp σ₂ σ₁).toFun v = Term.subst σ₂ (σ₁.toFun v) := rfl

@[simp]
theorem lift_toFun_zero {ctx ctx' : List sig.SortId} (s : sig.SortId) (σ : Subst sig ctx ctx') :
    (Subst.lift s σ).toFun (.zero : Var (s :: ctx) s) = .var .zero := rfl

@[simp]
theorem lift_toFun_succ {ctx ctx' : List sig.SortId} (s s' : sig.SortId) (σ : Subst sig ctx ctx')
    (v : Var ctx s') :
    (Subst.lift s σ).toFun (.succ v) = Term.shift s (σ.toFun v) := rfl

@[simp]
theorem single_toFun_zero {ctx : List sig.SortId} {s : sig.SortId} (t : Term sig ctx s) :
    (Subst.single t).toFun (.zero : Var (s :: ctx) s) = t := rfl

@[simp]
theorem single_toFun_succ {ctx : List sig.SortId} {s s' : sig.SortId} (t : Term sig ctx s)
    (v : Var ctx s') :
    (Subst.single t).toFun (.succ v) = .var v := rfl

/-- Lifting the identity substitution yields the identity substitution. -/
@[simp]
theorem lift_id {ctx : List sig.SortId} (s : sig.SortId) :
    Subst.lift s (Subst.id (sig := sig) (ctx := ctx)) = Subst.id := by
  ext s' v
  cases v <;> simp [Term.shift]

/-- Lifting commutes with embedding a renaming as a substitution. -/
theorem lift_ofRenaming {ctx ctx' : List sig.SortId} (s : sig.SortId)
    (ρ : Renaming ctx ctx') :
    Subst.lift s (Subst.ofRenaming (sig := sig) ρ) =
      Subst.ofRenaming (Renaming.lift s ρ) := by
  ext s' v
  cases v <;> simp [Term.shift]

end Subst

namespace Term

variable {sig : Signature.{u}}

/-- Substituting with the identity substitution leaves a term unchanged. -/
@[simp]
theorem subst_id {ctx : List sig.SortId} {s : sig.SortId} (t : Term sig ctx s) :
    Term.subst Subst.id t = t := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | func f ts ih =>
    simp only [subst_func]
    congr 1
    funext i
    exact ih i

/-- Substituting with `Subst.ofRenaming ρ` agrees with `Term.rename ρ`. -/
theorem subst_ofRenaming {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx')
    {s : sig.SortId} (t : Term sig ctx s) :
    Term.subst (Subst.ofRenaming ρ) t = Term.rename ρ t := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | func f ts ih =>
    simp only [subst_func, rename_func]
    congr 1
    funext i
    exact ih i

/-- Substituting after renaming composes the renaming into the substitution. -/
theorem subst_rename {ctx₁ ctx₂ ctx₃ : List sig.SortId}
    (σ : Subst sig ctx₂ ctx₃) (ρ : Renaming ctx₁ ctx₂)
    {s : sig.SortId} (t : Term sig ctx₁ s) :
    Term.subst σ (Term.rename ρ t) = Term.subst ⟨fun v ↦ σ.toFun (ρ.toFun v)⟩ t := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | func f ts ih =>
    simp only [rename_func, subst_func]
    congr 1
    funext i
    exact ih i

/-- Renaming after substituting maps the renaming pointwise over the substitution. -/
theorem rename_subst {ctx₁ ctx₂ ctx₃ : List sig.SortId}
    (ρ : Renaming ctx₂ ctx₃) (σ : Subst sig ctx₁ ctx₂)
    {s : sig.SortId} (t : Term sig ctx₁ s) :
    Term.rename ρ (Term.subst σ t) = Term.subst ⟨fun v ↦ Term.rename ρ (σ.toFun v)⟩ t := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | func f ts ih =>
    simp only [subst_func, rename_func]
    congr 1
    funext i
    exact ih i

/-- Term substitution is associative under substitution composition. -/
theorem subst_comp {ctx₁ ctx₂ ctx₃ : List sig.SortId}
    (σ₂ : Subst sig ctx₂ ctx₃) (σ₁ : Subst sig ctx₁ ctx₂)
    {s : sig.SortId} (t : Term sig ctx₁ s) :
    Term.subst σ₂ (Term.subst σ₁ t) = Term.subst (Subst.comp σ₂ σ₁) t := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | func f ts ih =>
    simp only [subst_func]
    congr 1
    funext i
    exact ih i

/-- Substitute term `u` for the outermost bound variable `Var.zero` in term `t`. -/
@[expose]
def subst0 {ctx : List sig.SortId} {s s' : sig.SortId}
    (t : Term sig (s :: ctx) s') (u : Term sig ctx s) : Term sig ctx s' :=
  Term.subst (Subst.single u) t

/-- Substituting any term for a freshly shifted variable cancels the shift. -/
@[simp]
theorem subst0_shift {ctx : List sig.SortId} {s s' : sig.SortId}
    (t : Term sig ctx s') (u : Term sig ctx s) :
    Term.subst0 (Term.shift s t) u = t := by
  simp only [subst0, shift, subst_rename]
  have h : (⟨fun v ↦ (Subst.single u).toFun ((Renaming.shift s).toFun v)⟩ : Subst sig ctx ctx) =
      Subst.id := by
    ext s'' v
    simp
  rw [h, Term.subst_id]

/-- Interaction of `Subst.lift` with `Subst.comp`. -/
theorem lift_comp_subst {ctx₁ ctx₂ ctx₃ : List sig.SortId} (s : sig.SortId)
    (σ₂ : Subst sig ctx₂ ctx₃) (σ₁ : Subst sig ctx₁ ctx₂) :
    Subst.lift s (Subst.comp σ₂ σ₁) = Subst.comp (Subst.lift s σ₂) (Subst.lift s σ₁) := by
  ext s' v
  cases v with
  | zero => simp
  | succ v =>
    simp only [Subst.lift_toFun_succ, Subst.comp_toFun, shift]
    rw [subst_rename, rename_subst]
    rfl

/-- Substituting after `Subst.lift` commutes with single-variable instantiation `subst0`. -/
theorem subst_subst0 {ctx ctx' : List sig.SortId} {s s' : sig.SortId}
    (σ : Subst sig ctx ctx') (t : Term sig (s :: ctx) s') (u : Term sig ctx s) :
    Term.subst σ (Term.subst0 t u) =
      Term.subst0 (Term.subst (Subst.lift s σ) t) (Term.subst σ u) := by
  simp only [subst0, subst_comp]
  congr 1
  ext s'' v
  cases v with
  | zero => simp
  | succ v =>
    simp only [Subst.comp_toFun, Subst.single_toFun_succ, Subst.lift_toFun_succ, subst_var, shift,
      subst_rename]
    have h : (⟨fun w ↦ (Subst.single (Term.subst σ u)).toFun ((Renaming.shift s).toFun w)⟩ :
        Subst sig ctx' ctx') = Subst.id := by
      ext s''' w
      simp
    rw [h, Term.subst_id]

end Term

/-- Multi-sorted first-order Cyberlogic formulas (`main.tex:417-420, 495-499`), extending
intuitionistic first-order logic with the attestation modality `k ▷ φ` (`attest`) and the
multi-principal knowledge modality `KB_Q(φ)` (`know`). -/
inductive Formula (sig : Signature.{u}) : List sig.SortId → Type u where
  /-- Truth `⊤`. -/
  | top {ctx : List sig.SortId} : Formula sig ctx
  /-- Falsum `⊥`. -/
  | bot {ctx : List sig.SortId} : Formula sig ctx
  /-- Atomic relation `r(t₁, …, tₙ)`. -/
  | rel {ctx : List sig.SortId} {n : ℕ} {args : Fin n → sig.SortId}
      (r : sig.Rel n args) (ts : ∀ i : Fin n, Term sig ctx (args i)) : Formula sig ctx
  /-- Attestation modality `k ▷ φ` ("principal `k` attests to `φ`"). -/
  | attest {ctx : List sig.SortId} (k : PrincipalTerm sig ctx) (φ : Formula sig ctx) :
      Formula sig ctx
  /-- Joint knowledge modality `KB_Q(φ)` ("principals in `Q` jointly know `φ`"; `Q = ∅` is common
  knowledge). -/
  | know {ctx : List sig.SortId} (Q : Set (PrincipalTerm sig ctx)) (φ : Formula sig ctx) :
      Formula sig ctx
  /-- Conjunction `φ ∧ ψ`. -/
  | and {ctx : List sig.SortId} (φ ψ : Formula sig ctx) : Formula sig ctx
  /-- Disjunction `φ ∨ ψ`. -/
  | or {ctx : List sig.SortId} (φ ψ : Formula sig ctx) : Formula sig ctx
  /-- Implication `φ ⇒ ψ`. -/
  | imp {ctx : List sig.SortId} (φ ψ : Formula sig ctx) : Formula sig ctx
  /-- Universal quantification `(∀ x : s) φ`. -/
  | all {ctx : List sig.SortId} (s : sig.SortId) (φ : Formula sig (s :: ctx)) : Formula sig ctx
  /-- Existential quantification `(∃ x : s) φ`. -/
  | ex {ctx : List sig.SortId} (s : sig.SortId) (φ : Formula sig (s :: ctx)) : Formula sig ctx

/-- A closed Cyberlogic formula (sentence, `main.tex:422`). -/
abbrev Sentence (sig : Signature.{u}) : Type u :=
  Formula sig []

namespace Formula

variable {sig : Signature.{u}}

/-- Logical negation `¬ φ`, defined as `φ ⇒ ⊥` (`main.tex:419`). -/
@[expose]
def neg {ctx : List sig.SortId} (φ : Formula sig ctx) : Formula sig ctx :=
  .imp φ .bot

/-- Logical bi-implication `φ ⇔ ψ`, defined as `(φ ⇒ ψ) ∧ (ψ ⇒ φ)` (`main.tex:419`). -/
@[expose]
def iff {ctx : List sig.SortId} (φ ψ : Formula sig ctx) : Formula sig ctx :=
  .and (.imp φ ψ) (.imp ψ φ)

instance instTopFormula {ctx : List sig.SortId} : Top (Formula sig ctx) := ⟨.top⟩
instance instBotFormula {ctx : List sig.SortId} : Bot (Formula sig ctx) := ⟨.bot⟩
instance instHasAndFormula {ctx : List sig.SortId} : Cslib.Logic.HasAnd (Formula sig ctx) := ⟨.and⟩
instance instHasOrFormula {ctx : List sig.SortId} : Cslib.Logic.HasOr (Formula sig ctx) := ⟨.or⟩
instance instHasImpFormula {ctx : List sig.SortId} : Cslib.Logic.HasImp (Formula sig ctx) := ⟨.imp⟩
instance instHasIffFormula {ctx : List sig.SortId} : Cslib.Logic.HasIff (Formula sig ctx) := ⟨.iff⟩
instance instHasNotFormula {ctx : List sig.SortId} : Cslib.Logic.HasNot (Formula sig ctx) := ⟨.neg⟩

/-- Predicate identifying atomic formulas (`⊤`, `⊥`, or `r(t₁, …, tₙ)`, `main.tex:417`). -/
inductive IsAtomic {ctx : List sig.SortId} : Formula sig ctx → Prop where
  | top : IsAtomic .top
  | bot : IsAtomic .bot
  | rel {n : ℕ} {args : Fin n → sig.SortId} (r : sig.Rel n args)
      (ts : ∀ i : Fin n, Term sig ctx (args i)) : IsAtomic (.rel r ts)

/-- Structural logical size of a formula, counting connectives, quantifiers, and modalities
(invariant under term substitution, used as the primary induction measure for cut elimination). -/
@[expose]
def size : ∀ {ctx : List sig.SortId}, Formula sig ctx → ℕ
  | _, .top => 1
  | _, .bot => 1
  | _, .rel _ _ => 1
  | _, .attest _ φ => φ.size + 1
  | _, .know _ φ => φ.size + 1
  | _, .and φ ψ => φ.size + ψ.size + 1
  | _, .or φ ψ => φ.size + ψ.size + 1
  | _, .imp φ ψ => φ.size + ψ.size + 1
  | _, .all _ φ => φ.size + 1
  | _, .ex _ φ => φ.size + 1

/-- Every formula has strictly positive structural size. -/
theorem size_pos {ctx : List sig.SortId} (φ : Formula sig ctx) : 0 < φ.size := by
  cases φ <;> simp [size]

@[simp] theorem size_top {ctx : List sig.SortId} :
    (Formula.top (sig := sig) (ctx := ctx)).size = 1 := rfl
@[simp] theorem size_bot {ctx : List sig.SortId} :
    (Formula.bot (sig := sig) (ctx := ctx)).size = 1 := rfl
@[simp] theorem size_rel {ctx : List sig.SortId} {n : ℕ} {args : Fin n → sig.SortId}
    (r : sig.Rel n args) (ts : ∀ i : Fin n, Term sig ctx (args i)) :
    (Formula.rel r ts).size = 1 := rfl
@[simp] theorem size_attest {ctx : List sig.SortId} (k : PrincipalTerm sig ctx)
    (φ : Formula sig ctx) : (Formula.attest k φ).size = φ.size + 1 := rfl
@[simp] theorem size_know {ctx : List sig.SortId} (Q : Set (PrincipalTerm sig ctx))
    (φ : Formula sig ctx) : (Formula.know Q φ).size = φ.size + 1 := rfl
@[simp] theorem size_and {ctx : List sig.SortId} (φ ψ : Formula sig ctx) :
    (Formula.and φ ψ).size = φ.size + ψ.size + 1 := rfl
@[simp] theorem size_or {ctx : List sig.SortId} (φ ψ : Formula sig ctx) :
    (Formula.or φ ψ).size = φ.size + ψ.size + 1 := rfl
@[simp] theorem size_imp {ctx : List sig.SortId} (φ ψ : Formula sig ctx) :
    (Formula.imp φ ψ).size = φ.size + ψ.size + 1 := rfl
@[simp] theorem size_all {ctx : List sig.SortId} (s : sig.SortId) (φ : Formula sig (s :: ctx)) :
    (Formula.all s φ).size = φ.size + 1 := rfl
@[simp] theorem size_ex {ctx : List sig.SortId} (s : sig.SortId) (φ : Formula sig (s :: ctx)) :
    (Formula.ex s φ).size = φ.size + 1 := rfl

/-- Apply a renaming to all free variables of a formula. -/
@[expose]
def rename : ∀ {ctx ctx' : List sig.SortId}, Renaming ctx ctx' → Formula sig ctx → Formula sig ctx'
  | _, _, _, .top => .top
  | _, _, _, .bot => .bot
  | _, _, ρ, .rel r ts => .rel r (fun i ↦ Term.rename ρ (ts i))
  | _, _, ρ, .attest k φ => .attest (Term.rename ρ k) (Formula.rename ρ φ)
  | _, _, ρ, .know Q φ => .know (Term.rename ρ '' Q) (Formula.rename ρ φ)
  | _, _, ρ, .and φ ψ => .and (Formula.rename ρ φ) (Formula.rename ρ ψ)
  | _, _, ρ, .or φ ψ => .or (Formula.rename ρ φ) (Formula.rename ρ ψ)
  | _, _, ρ, .imp φ ψ => .imp (Formula.rename ρ φ) (Formula.rename ρ ψ)
  | _, _, ρ, .all s φ => .all s (Formula.rename (Renaming.lift s ρ) φ)
  | _, _, ρ, .ex s φ => .ex s (Formula.rename (Renaming.lift s ρ) φ)

/-- Shift all free variables in a formula past one newly bound variable of sort `s`. -/
@[expose]
def shift (s : sig.SortId) {ctx : List sig.SortId} (φ : Formula sig ctx) :
    Formula sig (s :: ctx) :=
  Formula.rename (Renaming.shift s) φ

/-- Apply a capture-avoiding simultaneous substitution to a formula (`main.tex:423-424`). -/
@[expose]
def subst : ∀ {ctx ctx' : List sig.SortId}, Subst sig ctx ctx' → Formula sig ctx → Formula sig ctx'
  | _, _, _, .top => .top
  | _, _, _, .bot => .bot
  | _, _, σ, .rel r ts => .rel r (fun i ↦ Term.subst σ (ts i))
  | _, _, σ, .attest k φ => .attest (Term.subst σ k) (Formula.subst σ φ)
  | _, _, σ, .know Q φ => .know (Term.subst σ '' Q) (Formula.subst σ φ)
  | _, _, σ, .and φ ψ => .and (Formula.subst σ φ) (Formula.subst σ ψ)
  | _, _, σ, .or φ ψ => .or (Formula.subst σ φ) (Formula.subst σ ψ)
  | _, _, σ, .imp φ ψ => .imp (Formula.subst σ φ) (Formula.subst σ ψ)
  | _, _, σ, .all s φ => .all s (Formula.subst (Subst.lift s σ) φ)
  | _, _, σ, .ex s φ => .ex s (Formula.subst (Subst.lift s σ) φ)

/-- Substitute term `t` for the outermost bound variable `Var.zero` in formula `φ`. -/
@[expose]
def subst0 {ctx : List sig.SortId} {s : sig.SortId}
    (φ : Formula sig (s :: ctx)) (t : Term sig ctx s) : Formula sig ctx :=
  Formula.subst (Subst.single t) φ

@[simp]
theorem size_rename {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx') (φ : Formula sig ctx) :
    (Formula.rename ρ φ).size = φ.size := by
  induction φ generalizing ctx' with
  | top | bot | rel _ _ => rfl
  | attest _ _ ih | know _ _ ih | all _ _ ih | ex _ _ ih =>
    simp only [rename, size, ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [rename, size, ih₁, ih₂]

@[simp]
theorem size_shift {ctx : List sig.SortId} (s : sig.SortId) (φ : Formula sig ctx) :
    (Formula.shift s φ).size = φ.size :=
  size_rename (Renaming.shift s) φ

/-- Term substitution preserves the structural logical size of a formula. -/
@[simp]
theorem size_subst {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx') (φ : Formula sig ctx) :
    (Formula.subst σ φ).size = φ.size := by
  induction φ generalizing ctx' with
  | top | bot | rel _ _ => rfl
  | attest _ _ ih | know _ _ ih | all _ _ ih | ex _ _ ih =>
    simp only [subst, size, ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [subst, size, ih₁, ih₂]

@[simp]
theorem size_subst0 {ctx : List sig.SortId} {s : sig.SortId}
    (φ : Formula sig (s :: ctx)) (t : Term sig ctx s) :
    (Formula.subst0 φ t).size = φ.size :=
  size_subst (Subst.single t) φ

@[simp]
theorem rename_id {ctx : List sig.SortId} (φ : Formula sig ctx) :
    Formula.rename Renaming.id φ = φ := by
  induction φ with
  | top | bot => rfl
  | rel r ts =>
    simp only [rename]
    congr 1
    funext i
    exact Term.rename_id (ts i)
  | attest k φ ih =>
    simp only [rename, Term.rename_id, ih]
  | know Q φ ih =>
    simp only [rename, ih]
    congr 1
    ext x
    simp only [Set.mem_image, Term.rename_id, exists_eq_right]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [rename, ih₁, ih₂]
  | all s φ ih =>
    simp only [rename, Renaming.lift_id, ih]
  | ex s φ ih =>
    simp only [rename, Renaming.lift_id, ih]

/-- Formula renaming is functorial under renaming composition. -/
theorem rename_comp {ctx₁ ctx₂ ctx₃ : List sig.SortId}
    (ρ₂ : Renaming ctx₂ ctx₃) (ρ₁ : Renaming ctx₁ ctx₂) (φ : Formula sig ctx₁) :
    Formula.rename ρ₂ (Formula.rename ρ₁ φ) = Formula.rename (Renaming.comp ρ₂ ρ₁) φ := by
  induction φ generalizing ctx₂ ctx₃ with
  | top | bot => rfl
  | rel r ts =>
    simp only [rename]
    congr 1
    funext i
    exact Term.rename_comp ρ₂ ρ₁ (ts i)
  | attest k φ ih =>
    simp only [rename, Term.rename_comp, ih]
  | know Q φ ih =>
    simp only [rename, ih, Set.image_image]
    congr 1
    ext x
    simp only [Set.mem_image, Term.rename_comp]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [rename, ih₁, ih₂]
  | all s φ ih =>
    simp only [rename, ih, Renaming.lift_comp]
  | ex s φ ih =>
    simp only [rename, ih, Renaming.lift_comp]

@[simp]
theorem subst_id {ctx : List sig.SortId} (φ : Formula sig ctx) :
    Formula.subst Subst.id φ = φ := by
  induction φ with
  | top | bot => rfl
  | rel r ts =>
    simp only [subst]
    congr 1
    funext i
    exact Term.subst_id (ts i)
  | attest k φ ih =>
    simp only [subst, Term.subst_id, ih]
  | know Q φ ih =>
    simp only [subst, ih]
    congr 1
    ext x
    simp only [Set.mem_image, Term.subst_id, exists_eq_right]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [subst, ih₁, ih₂]
  | all s φ ih =>
    simp only [subst, Subst.lift_id, ih]
  | ex s φ ih =>
    simp only [subst, Subst.lift_id, ih]

/-- Substituting with `Subst.ofRenaming ρ` agrees with `Formula.rename ρ`. -/
theorem subst_ofRenaming {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx')
    (φ : Formula sig ctx) :
    Formula.subst (Subst.ofRenaming ρ) φ = Formula.rename ρ φ := by
  induction φ generalizing ctx' with
  | top | bot => rfl
  | rel r ts =>
    simp only [subst, rename]
    congr 1
    funext i
    exact Term.subst_ofRenaming ρ (ts i)
  | attest k φ ih =>
    simp only [subst, rename, Term.subst_ofRenaming, ih]
  | know Q φ ih =>
    simp only [subst, rename, ih]
    congr 1
    ext x
    simp only [Set.mem_image, Term.subst_ofRenaming]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [subst, rename, ih₁, ih₂]
  | all s φ ih =>
    simp only [subst, rename, Subst.lift_ofRenaming, ih]
  | ex s φ ih =>
    simp only [subst, rename, Subst.lift_ofRenaming, ih]

/-- Formula substitution is associative under substitution composition. -/
theorem subst_comp {ctx₁ ctx₂ ctx₃ : List sig.SortId}
    (σ₂ : Subst sig ctx₂ ctx₃) (σ₁ : Subst sig ctx₁ ctx₂) (φ : Formula sig ctx₁) :
    Formula.subst σ₂ (Formula.subst σ₁ φ) = Formula.subst (Subst.comp σ₂ σ₁) φ := by
  induction φ generalizing ctx₂ ctx₃ with
  | top | bot => rfl
  | rel r ts =>
    simp only [subst]
    congr 1
    funext i
    exact Term.subst_comp σ₂ σ₁ (ts i)
  | attest k φ ih =>
    simp only [subst, Term.subst_comp, ih]
  | know Q φ ih =>
    simp only [subst, ih, Set.image_image]
    congr 1
    ext x
    simp only [Set.mem_image, Term.subst_comp]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [subst, ih₁, ih₂]
  | all s φ ih =>
    simp only [subst, ih, Term.lift_comp_subst]
  | ex s φ ih =>
    simp only [subst, ih, Term.lift_comp_subst]

/-- Substituting any term for a freshly shifted variable in a formula cancels the shift. -/
@[simp]
theorem subst0_shift {ctx : List sig.SortId} {s : sig.SortId}
    (φ : Formula sig ctx) (t : Term sig ctx s) :
    Formula.subst0 (Formula.shift s φ) t = φ := by
  simp only [subst0, shift, ← subst_ofRenaming, subst_comp]
  have hcomp :
      Subst.comp (Subst.single t) (Subst.ofRenaming (Renaming.shift s)) = Subst.id := by
    ext s' v
    simp
  rw [hcomp, subst_id]

/-- Substituting under `Subst.lift` commutes with shifting a formula. -/
theorem subst_lift_shift {ctx ctx' : List sig.SortId} (s : sig.SortId)
    (σ : Subst sig ctx ctx') (φ : Formula sig ctx) :
    Formula.subst (Subst.lift s σ) (Formula.shift s φ) =
      Formula.shift s (Formula.subst σ φ) := by
  simp only [shift, ← subst_ofRenaming, subst_comp]
  congr 1
  ext s' v
  simp only [Subst.comp_toFun, Subst.ofRenaming_toFun, Renaming.shift_toFun, Subst.lift_toFun_succ,
    Term.shift, Term.subst_var, Term.subst_ofRenaming]

/-- Simultaneous substitution commutes with single-variable instantiation `subst0`. -/
theorem subst_subst0 {ctx ctx' : List sig.SortId} {s : sig.SortId}
    (σ : Subst sig ctx ctx') (φ : Formula sig (s :: ctx)) (t : Term sig ctx s) :
    Formula.subst σ (Formula.subst0 φ t) =
      Formula.subst0 (Formula.subst (Subst.lift s σ) φ) (Term.subst σ t) := by
  simp only [subst0, subst_comp]
  congr 1
  ext s' v
  cases v with
  | zero => simp
  | succ v =>
    simp only [Subst.comp_toFun, Subst.single_toFun_succ, Subst.lift_toFun_succ, Term.subst_var,
      Term.shift, Term.subst_rename]
    have h : (⟨fun w ↦ (Subst.single (Term.subst σ t)).toFun ((Renaming.shift s).toFun w)⟩ :
        Subst sig ctx' ctx') = Subst.id := by
      ext s'' w
      simp
    rw [h, Term.subst_id]

@[simp]
theorem subst_neg {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx') (φ : Formula sig ctx) :
    Formula.subst σ φ.neg = (Formula.subst σ φ).neg := rfl

@[simp]
theorem subst_iff {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx')
    (φ ψ : Formula sig ctx) :
    Formula.subst σ (φ.iff ψ) = (Formula.subst σ φ).iff (Formula.subst σ ψ) := rfl

@[simp] theorem rename_top {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx') :
    Formula.rename (sig := sig) ρ .top = .top := rfl
@[simp] theorem rename_bot {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx') :
    Formula.rename (sig := sig) ρ .bot = .bot := rfl
@[simp] theorem rename_rel {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx')
    {n : ℕ} {args : Fin n → sig.SortId} (r : sig.Rel n args)
    (ts : ∀ i : Fin n, Term sig ctx (args i)) :
    Formula.rename ρ (.rel r ts) = .rel r (fun i ↦ Term.rename ρ (ts i)) := rfl
@[simp] theorem rename_attest {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx')
    (k : PrincipalTerm sig ctx) (φ : Formula sig ctx) :
    Formula.rename ρ (.attest k φ) = .attest (Term.rename ρ k) (Formula.rename ρ φ) := rfl
@[simp] theorem rename_know {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx')
    (Q : Set (PrincipalTerm sig ctx)) (φ : Formula sig ctx) :
    Formula.rename ρ (.know Q φ) = .know (Term.rename ρ '' Q) (Formula.rename ρ φ) := rfl
@[simp] theorem rename_and {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx')
    (φ ψ : Formula sig ctx) :
    Formula.rename ρ (.and φ ψ) = .and (Formula.rename ρ φ) (Formula.rename ρ ψ) := rfl
@[simp] theorem rename_or {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx')
    (φ ψ : Formula sig ctx) :
    Formula.rename ρ (.or φ ψ) = .or (Formula.rename ρ φ) (Formula.rename ρ ψ) := rfl
@[simp] theorem rename_imp {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx')
    (φ ψ : Formula sig ctx) :
    Formula.rename ρ (.imp φ ψ) = .imp (Formula.rename ρ φ) (Formula.rename ρ ψ) := rfl
@[simp] theorem rename_all {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx')
    (s : sig.SortId) (φ : Formula sig (s :: ctx)) :
    Formula.rename ρ (.all s φ) = .all s (Formula.rename (Renaming.lift s ρ) φ) := rfl
@[simp] theorem rename_ex {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx')
    (s : sig.SortId) (φ : Formula sig (s :: ctx)) :
    Formula.rename ρ (.ex s φ) = .ex s (Formula.rename (Renaming.lift s ρ) φ) := rfl

@[simp] theorem shift_top {ctx : List sig.SortId} (s : sig.SortId) :
    Formula.shift (sig := sig) (ctx := ctx) s .top = .top := rfl
@[simp] theorem shift_bot {ctx : List sig.SortId} (s : sig.SortId) :
    Formula.shift (sig := sig) (ctx := ctx) s .bot = .bot := rfl
@[simp] theorem shift_rel {ctx : List sig.SortId} (s : sig.SortId)
    {n : ℕ} {args : Fin n → sig.SortId} (r : sig.Rel n args)
    (ts : ∀ i : Fin n, Term sig ctx (args i)) :
    Formula.shift s (.rel r ts) = .rel r (fun i ↦ Term.shift s (ts i)) := rfl
@[simp] theorem shift_attest {ctx : List sig.SortId} (s : sig.SortId)
    (k : PrincipalTerm sig ctx) (φ : Formula sig ctx) :
    Formula.shift s (.attest k φ) = .attest (Term.shift s k) (Formula.shift s φ) := rfl
@[simp] theorem shift_know {ctx : List sig.SortId} (s : sig.SortId)
    (Q : Set (PrincipalTerm sig ctx)) (φ : Formula sig ctx) :
    Formula.shift s (.know Q φ) = .know (Term.shift s '' Q) (Formula.shift s φ) := rfl
@[simp] theorem shift_and {ctx : List sig.SortId} (s : sig.SortId)
    (φ ψ : Formula sig ctx) :
    Formula.shift s (.and φ ψ) = .and (Formula.shift s φ) (Formula.shift s ψ) := rfl
@[simp] theorem shift_or {ctx : List sig.SortId} (s : sig.SortId)
    (φ ψ : Formula sig ctx) :
    Formula.shift s (.or φ ψ) = .or (Formula.shift s φ) (Formula.shift s ψ) := rfl
@[simp] theorem shift_imp {ctx : List sig.SortId} (s : sig.SortId)
    (φ ψ : Formula sig ctx) :
    Formula.shift s (.imp φ ψ) = .imp (Formula.shift s φ) (Formula.shift s ψ) := rfl
@[simp] theorem shift_all {ctx : List sig.SortId} (s s' : sig.SortId)
    (φ : Formula sig (s' :: ctx)) :
    Formula.shift s (.all s' φ) =
      .all s' (Formula.rename (Renaming.lift s' (Renaming.shift s)) φ) := rfl
@[simp] theorem shift_ex {ctx : List sig.SortId} (s s' : sig.SortId)
    (φ : Formula sig (s' :: ctx)) :
    Formula.shift s (.ex s' φ) =
      .ex s' (Formula.rename (Renaming.lift s' (Renaming.shift s)) φ) := rfl

@[simp] theorem subst_top {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx') :
    Formula.subst σ .top = .top := rfl
@[simp] theorem subst_bot {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx') :
    Formula.subst σ .bot = .bot := rfl
@[simp] theorem subst_rel {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx')
    {n : ℕ} {args : Fin n → sig.SortId} (r : sig.Rel n args)
    (ts : ∀ i : Fin n, Term sig ctx (args i)) :
    Formula.subst σ (.rel r ts) = .rel r (fun i ↦ Term.subst σ (ts i)) := rfl
@[simp] theorem subst_attest {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx')
    (k : PrincipalTerm sig ctx) (φ : Formula sig ctx) :
    Formula.subst σ (.attest k φ) = .attest (Term.subst σ k) (Formula.subst σ φ) := rfl
@[simp] theorem subst_know {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx')
    (Q : Set (PrincipalTerm sig ctx)) (φ : Formula sig ctx) :
    Formula.subst σ (.know Q φ) = .know (Term.subst σ '' Q) (Formula.subst σ φ) := rfl
@[simp] theorem subst_and {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx')
    (φ ψ : Formula sig ctx) :
    Formula.subst σ (.and φ ψ) = .and (Formula.subst σ φ) (Formula.subst σ ψ) := rfl
@[simp] theorem subst_or {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx')
    (φ ψ : Formula sig ctx) :
    Formula.subst σ (.or φ ψ) = .or (Formula.subst σ φ) (Formula.subst σ ψ) := rfl
@[simp] theorem subst_imp {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx')
    (φ ψ : Formula sig ctx) :
    Formula.subst σ (.imp φ ψ) = .imp (Formula.subst σ φ) (Formula.subst σ ψ) := rfl
@[simp] theorem subst_all {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx')
    (s : sig.SortId) (φ : Formula sig (s :: ctx)) :
    Formula.subst σ (.all s φ) = .all s (Formula.subst (Subst.lift s σ) φ) := rfl
@[simp] theorem subst_ex {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx')
    (s : sig.SortId) (φ : Formula sig (s :: ctx)) :
    Formula.subst σ (.ex s φ) = .ex s (Formula.subst (Subst.lift s σ) φ) := rfl

@[simp] theorem subst0_rel {ctx : List sig.SortId} {s : sig.SortId}
    {n : ℕ} {args : Fin n → sig.SortId} (r : sig.Rel n args)
    (ts : ∀ i : Fin n, Term sig (s :: ctx) (args i)) (t : Term sig ctx s) :
    Formula.subst0 (.rel r ts) t = .rel r (fun i ↦ Term.subst (Subst.single t) (ts i)) := rfl
@[simp] theorem subst0_attest {ctx : List sig.SortId} {s : sig.SortId}
    (k : PrincipalTerm sig (s :: ctx)) (φ : Formula sig (s :: ctx)) (t : Term sig ctx s) :
    Formula.subst0 (.attest k φ) t =
      .attest (Term.subst (Subst.single t) k) (Formula.subst0 φ t) := rfl
@[simp] theorem subst0_and {ctx : List sig.SortId} {s : sig.SortId}
    (φ ψ : Formula sig (s :: ctx)) (t : Term sig ctx s) :
    Formula.subst0 (.and φ ψ) t = .and (Formula.subst0 φ t) (Formula.subst0 ψ t) := rfl
@[simp] theorem subst0_or {ctx : List sig.SortId} {s : sig.SortId}
    (φ ψ : Formula sig (s :: ctx)) (t : Term sig ctx s) :
    Formula.subst0 (.or φ ψ) t = .or (Formula.subst0 φ t) (Formula.subst0 ψ t) := rfl
@[simp] theorem subst0_imp {ctx : List sig.SortId} {s : sig.SortId}
    (φ ψ : Formula sig (s :: ctx)) (t : Term sig ctx s) :
    Formula.subst0 (.imp φ ψ) t = .imp (Formula.subst0 φ t) (Formula.subst0 ψ t) := rfl
@[simp] theorem subst0_neg {ctx : List sig.SortId} {s : sig.SortId}
    (φ : Formula sig (s :: ctx)) (t : Term sig ctx s) :
    Formula.subst0 φ.neg t = (Formula.subst0 φ t).neg := rfl

/-- Substituting a single term commutes with lifting over another binder. -/
theorem subst0_rename_lift_shift {ctx : List sig.SortId} {s : sig.SortId}
    (φ : Formula sig (s :: ctx)) :
    Formula.subst0 (Formula.rename (Renaming.lift s (Renaming.shift s)) φ) (.var .zero) = φ := by
  have hcomp :
      Subst.comp (Subst.single (.var .zero : Term sig (s :: ctx) s))
        (Subst.ofRenaming (Renaming.lift s (Renaming.shift s))) = Subst.id := by
    ext _ v; cases v <;> simp
  change Formula.subst (Subst.single (.var .zero))
    (Formula.rename (Renaming.lift s (Renaming.shift s)) φ) = φ
  rw [← Formula.subst_ofRenaming, Formula.subst_comp, hcomp, Formula.subst_id]

end Formula

end Papers.arxiv_2304_00060
