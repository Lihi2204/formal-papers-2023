module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teppei Saito, Nao Hirokawa, "Generalizing
   Weighted Path Orders", arXiv:2307.13973, https://arxiv.org/abs/2307.13973. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Data.List.Lex
public import Mathlib.ModelTheory.LanguageMap
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax
public import Mathlib.Order.Defs.Unbundled

import TauCeti.ModelTheory.Term.Substitution

/-!
# Core Definitions for Generalized Weighted Path Orders

This module defines the fundamental term-rewriting carriers, ordered algebras, precedences,
order pairs, reduction triples, weighted path orders (`WPO`), semantic path orders (`SPO`),
monotonic semantic path orders (`MSPO`), and generalized weighted path orders (`GWPO`) from
Teppei Saito and Nao Hirokawa, *Generalizing Weighted Path Orders* (`arXiv:2307.13973`).

Signatures, terms, substitutions, algebras, and term evaluation reuse Mathlib's
`FirstOrder.Language`, `FirstOrder.Language.Term`, `FirstOrder.Language.Structure`,
`FirstOrder.Language.Term.subst`, and `FirstOrder.Language.Term.realize`, and termination reuses
Cslib's `Relation.Terminating`.

## Main definitions

- `FuncSym`, `NonVarTerm`: function symbols with arities and non-variable terms
  `T(F, V) \ V`, together with root marking `NonVarTerm.markRoot` into `L.sum L`.
- `ClosedUnderContexts`, `ClosedUnderSubst`, `IsRewritePreorder`, `IsRewriteOrder`,
  `IsReductionOrder`, `IsSimplificationOrder`, `RewriteStep`, `IsTerminatingTRS`,
  `IsSimplyTerminating`.
- `LexFin`, `LexExt`: lexicographic extension on tuples and lists of arbitrary length.
- `OrderedAlgebra`, `Precedence`, `WPO` (`def:wpo`).
- `OrderPair`, `IsReductionTriple`, `SPO` (`def:spo`), `MSPO`.
- `wpoOrderPair`, `gwpoOrderPair`, `GWPO` (`def:gwpo`).
-/

public section

namespace Papers.arxiv_2307_13973

open FirstOrder FirstOrder.Language

universe u v w z

/-! ### Signatures and Non-Variable Terms -/

/-- A function symbol of a first-order signature `L` paired with its arity. -/
abbrev FuncSym (L : Language.{u, v}) : Type u :=
  Σ n : ℕ, L.Functions n

/-- A non-variable term `f(s₁, ..., sₘ) ∈ T(F, V) \ V`. -/
structure NonVarTerm (L : Language.{u, v}) (V : Type w) : Type (max u w) where
  /-- Arity of the root function symbol. -/
  arity : ℕ
  /-- Root function symbol. -/
  root : L.Functions arity
  /-- Immediate argument tuple. -/
  args : Fin arity → L.Term V

namespace NonVarTerm

variable {L : Language.{u, v}} {V : Type w}

/-- Embed a non-variable term into `L.Term V`. -/
@[expose]
def toTerm (s : NonVarTerm L V) : L.Term V :=
  Term.func s.root s.args

/-- The root function symbol (paired with its arity) of a non-variable term. -/
@[expose]
def rootSym (s : NonVarTerm L V) : FuncSym L :=
  ⟨s.arity, s.root⟩

/-- Apply a substitution `σ : V → L.Term V` to a non-variable term. -/
@[expose]
def subst (s : NonVarTerm L V) (σ : V → L.Term V) : NonVarTerm L V :=
  ⟨s.arity, s.root, fun i ↦ (s.args i).subst σ⟩

/-- Mark the root symbol of `f(t₁, ..., tₙ)` as `f♯(t₁, ..., tₙ)` in `L.sum L`. -/
@[expose]
def markRoot (s : NonVarTerm L V) : (L.sum L).Term V :=
  Term.func (Sum.inr s.root) (fun i ↦ LHom.sumInl.onTerm (s.args i))

@[simp]
theorem toTerm_mk {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    (NonVarTerm.mk n f ts).toTerm = Term.func f ts :=
  rfl

@[simp]
theorem rootSym_mk {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    (NonVarTerm.mk n f ts).rootSym = ⟨n, f⟩ :=
  rfl

@[simp]
theorem markRoot_mk {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    (NonVarTerm.mk n f ts).markRoot =
      Term.func (Sum.inr f) (fun i ↦ LHom.sumInl.onTerm (ts i)) :=
  rfl

@[simp]
theorem toTerm_subst (s : NonVarTerm L V) (σ : V → L.Term V) :
    (s.subst σ).toTerm = s.toTerm.subst σ :=
  rfl

@[simp]
theorem rootSym_subst (s : NonVarTerm L V) (σ : V → L.Term V) :
    (s.subst σ).rootSym = s.rootSym :=
  rfl

theorem toTerm_ne_var (s : NonVarTerm L V) (x : V) : s.toTerm ≠ Term.var x := by
  intro h
  cases h

theorem toTerm_injective : Function.Injective (@toTerm L V) := by
  rintro ⟨m, f, ss⟩ ⟨n, g, ts⟩ h
  simp only [toTerm, Term.func.injEq] at h
  rcases h with ⟨rfl, hfg, hst⟩
  have hf : f = g := eq_of_heq hfg
  have hs : ss = ts := eq_of_heq hst
  subst hf
  subst hs
  rfl

/-- Applying a substitution commutes with root marking via `LHom.sumInl`. -/
theorem markRoot_subst (s : NonVarTerm L V) (σ : V → L.Term V) :
    (s.subst σ).markRoot = s.markRoot.subst (fun x ↦ LHom.sumInl.onTerm (σ x)) := by
  cases s with
  | mk n f ts =>
    simp only [subst, markRoot, Term.subst]
    congr 1
    funext i
    exact LHom.onTerm_subst LHom.sumInl (ts i) σ

/-- Equivalence between `NonVarTerm L V` and the subtype `{ t : L.Term V // ∀ x, t ≠ var x }`. -/
def subtypeEquiv : NonVarTerm L V ≃ { t : L.Term V // ∀ x, t ≠ Term.var x } where
  toFun s := ⟨s.toTerm, s.toTerm_ne_var⟩
  invFun t :=
    match h : t.val with
    | Term.var x => False.elim (t.property x h)
    | Term.func f ts => ⟨_, f, ts⟩
  left_inv s := by
    cases s
    rfl
  right_inv t := by
    rcases t with ⟨t, ht⟩
    cases t with
    | var x => exact False.elim (ht x rfl)
    | func f ts => rfl

end NonVarTerm

/-! ### Term Rewriting Systems and Orders -/

section TermOrders

variable {L : Language.{u, v}} {V : Type w}

/-- Closure of a binary relation on terms under one-step function contexts. -/
@[expose]
def ClosedUnderContexts (r : L.Term V → L.Term V → Prop) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (ss ts : Fin n → L.Term V) (i : Fin n),
    (∀ j, j ≠ i → ss j = ts j) → r (ss i) (ts i) → r (Term.func f ss) (Term.func f ts)

/-- Closure of a binary relation on terms under arbitrary substitutions (stability). -/
@[expose]
def ClosedUnderSubst (r : L.Term V → L.Term V → Prop) : Prop :=
  ∀ {s t : L.Term V} (σ : V → L.Term V), r s t → r (s.subst σ) (t.subst σ)

/-- A rewrite preorder is a preorder on terms closed under contexts and substitutions. -/
@[expose]
def IsRewritePreorder (r : L.Term V → L.Term V → Prop) : Prop :=
  IsPreorder (L.Term V) r ∧ ClosedUnderContexts r ∧ ClosedUnderSubst r

/-- A rewrite order is a strict order on terms closed under contexts and substitutions. -/
@[expose]
def IsRewriteOrder (r : L.Term V → L.Term V → Prop) : Prop :=
  IsStrictOrder (L.Term V) r ∧ ClosedUnderContexts r ∧ ClosedUnderSubst r

/-- A reduction order is a well-founded rewrite order. -/
@[expose]
def IsReductionOrder (r : L.Term V → L.Term V → Prop) : Prop :=
  IsRewriteOrder r ∧ Relation.Terminating r

/-- `IsProperSubterm s t` holds when `t` is a proper subterm of `s`. -/
inductive IsProperSubterm : L.Term V → L.Term V → Prop
  | arg {n : ℕ} (f : L.Functions n) (ss : Fin n → L.Term V) (i : Fin n) :
      IsProperSubterm (Term.func f ss) (ss i)
  | step {n : ℕ} (f : L.Functions n) (ss : Fin n → L.Term V) (i : Fin n) {t : L.Term V} :
      IsProperSubterm (ss i) t → IsProperSubterm (Term.func f ss) t

/-- The subterm property: every term is related to all of its proper subterms. -/
@[expose]
def HasSubtermProperty (r : L.Term V → L.Term V → Prop) : Prop :=
  ∀ ⦃s t : L.Term V⦄, IsProperSubterm s t → r s t

/-- A simplification order is a rewrite order with the subterm property. -/
@[expose]
def IsSimplificationOrder (r : L.Term V → L.Term V → Prop) : Prop :=
  IsRewriteOrder r ∧ HasSubtermProperty r

/-- Single rewrite step `s →_R t` induced by a term rewrite system `R`. -/
inductive RewriteStep (R : L.Term V → L.Term V → Prop) : L.Term V → L.Term V → Prop
  | rule {l r : L.Term V} (σ : V → L.Term V) : R l r → RewriteStep R (l.subst σ) (r.subst σ)
  | context {n : ℕ} (f : L.Functions n) (ss ts : Fin n → L.Term V) (i : Fin n) :
      (∀ j, j ≠ i → ss j = ts j) → RewriteStep R (ss i) (ts i) →
      RewriteStep R (Term.func f ss) (Term.func f ts)

/-- A term rewrite system `R` is terminating if its rewrite step relation is terminating. -/
@[expose]
def IsTerminatingTRS (R : L.Term V → L.Term V → Prop) : Prop :=
  Relation.Terminating (RewriteStep R)

/-- A term rewrite system `R` is simply terminating if it is contained in a simplification order. -/
@[expose]
def IsSimplyTerminating (R : L.Term V → L.Term V → Prop) : Prop :=
  ∃ gt : L.Term V → L.Term V → Prop, IsSimplificationOrder gt ∧ ∀ s t, R s t → gt s t

end TermOrders

/-! ### Lexicographic Extension -/

/-- Lexicographic extension of a strict relation `r` to lists of arbitrary length:
`(s₁, ..., sₘ) >^lex (t₁, ..., tₙ)` holds when `ys` precedes `xs` in `List.Lex (swap r)`. -/
@[expose]
def LexExt {α : Type u} (r : α → α → Prop) (xs ys : List α) : Prop :=
  List.Lex (Function.swap r) ys xs

@[simp]
theorem lexExt_nil_left {α : Type u} {r : α → α → Prop} (ys : List α) :
    ¬ LexExt r [] ys := by
  intro h
  cases h

theorem lexExt_cons_nil {α : Type u} {r : α → α → Prop} (a : α) (as : List α) :
    LexExt r (a :: as) [] :=
  List.Lex.nil

theorem lexExt_cons_rel {α : Type u} {r : α → α → Prop} {a b : α} (as bs : List α)
    (h : r a b) : LexExt r (a :: as) (b :: bs) :=
  List.Lex.rel h

theorem lexExt_cons_eq {α : Type u} {r : α → α → Prop} (a : α) {as bs : List α}
    (h : LexExt r as bs) : LexExt r (a :: as) (a :: bs) :=
  List.Lex.cons h

theorem lexExt_cons_cons_iff {α : Type u} {r : α → α → Prop} {a b : α} {as bs : List α} :
    LexExt r (a :: as) (b :: bs) ↔ r a b ∨ (a = b ∧ LexExt r as bs) := by
  constructor
  · intro h
    cases h with
    | rel hrel => exact Or.inl hrel
    | cons htail => exact Or.inr ⟨rfl, htail⟩
  · rintro (hrel | ⟨rfl, htail⟩)
    · exact List.Lex.rel hrel
    · exact List.Lex.cons htail

/-- Explicit index characterization of lexicographic comparison on `Fin`-indexed tuples. -/
abbrev LexFin {α : Type u} (r : α → α → Prop) {m n : ℕ}
    (ss : Fin m → α) (ts : Fin n → α) : Prop :=
  (∃ (k : ℕ) (hkm : k < m) (hkn : k < n),
    (∀ (j : ℕ) (hj : j < k),
      ss ⟨j, Nat.lt_trans hj hkm⟩ = ts ⟨j, Nat.lt_trans hj hkn⟩) ∧
    r (ss ⟨k, hkm⟩) (ts ⟨k, hkn⟩)) ∨
  ∃ hnm : n < m, ∀ j : Fin n, ss ⟨j.val, Nat.lt_trans j.isLt hnm⟩ = ts j

/-! ### Ordered Algebras and Precedences -/

/-- An ordered `L`-algebra `A = (M, {f_A}, >)` consisting of a first-order `L`-structure on `M`
equipped with a strict order `gt` on `M`. -/
structure OrderedAlgebra (L : Language.{u, v}) (M : Type w) where
  /-- Underlying `L`-structure interpreting every function symbol of `L`. -/
  toStructure : L.Structure M
  /-- Strict order `>` on the carrier `M`. -/
  gt : M → M → Prop
  /-- Irreflexivity of `>`. -/
  gt_irrefl : ∀ a, ¬ gt a a
  /-- Transitivity of `>`. -/
  gt_trans : ∀ {a b c}, gt a b → gt b c → gt a c

namespace OrderedAlgebra

variable {L : Language.{u, v}} {M : Type w} {V : Type z}

/-- Reflexive closure `≥` of the strict order `>` on the carrier of `A`. -/
@[expose]
def ge (A : OrderedAlgebra L M) (a b : M) : Prop :=
  A.gt a b ∨ a = b

/-- Interpretation of a function symbol in the ordered algebra `A`. -/
@[expose]
def funInterp (A : OrderedAlgebra L M) {n : ℕ} (f : L.Functions n) (a : Fin n → M) : M :=
  @Structure.funMap L M A.toStructure n f a

/-- Evaluation `[α]_A(t)` of a term `t` under variable assignment `α : V → M`. -/
@[expose]
def eval (A : OrderedAlgebra L M) (α : V → M) (t : L.Term V) : M :=
  @Term.realize L M A.toStructure V α t

/-- Strict term comparison `s >_A t`: `[α]_A(s) > [α]_A(t)` for all assignments `α`. -/
@[expose]
def algGt (A : OrderedAlgebra L M) (s t : L.Term V) : Prop :=
  ∀ α : V → M, A.gt (A.eval α s) (A.eval α t)

/-- Weak term comparison `s ≥_A t`: `[α]_A(s) ≥ [α]_A(t)` for all assignments `α`. -/
@[expose]
def algGe (A : OrderedAlgebra L M) (s t : L.Term V) : Prop :=
  ∀ α : V → M, A.ge (A.eval α s) (A.eval α t)

theorem algGt_iff (A : OrderedAlgebra L M) (s t : L.Term V) :
    A.algGt s t ↔ ∀ α : V → M, A.gt (A.eval α s) (A.eval α t) :=
  Iff.rfl

theorem algGe_iff (A : OrderedAlgebra L M) (s t : L.Term V) :
    A.algGe s t ↔ ∀ α : V → M, A.ge (A.eval α s) (A.eval α t) :=
  Iff.rfl

/-- An ordered algebra is simple if `f_A(a₁, ..., aₙ) ≥ aᵢ` for all `f`, `a`, and `i`. -/
@[expose]
def IsSimple (A : OrderedAlgebra L M) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → M) (i : Fin n), A.ge (A.funInterp f a) (a i)

/-- An ordered algebra is weakly monotone if increasing one argument preserves `≥`. -/
@[expose]
def IsWeaklyMonotone (A : OrderedAlgebra L M) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (a b : Fin n → M) (i : Fin n),
    (∀ j, j ≠ i → a j = b j) → A.gt (a i) (b i) → A.ge (A.funInterp f a) (A.funInterp f b)

/-- A simple monotone algebra is both simple and weakly monotone. -/
@[expose]
def IsSimpleMonotone (A : OrderedAlgebra L M) : Prop :=
  A.IsSimple ∧ A.IsWeaklyMonotone

/-- An ordered algebra is well-founded if its strict order `>` is terminating. -/
@[expose]
def IsWellFounded (A : OrderedAlgebra L M) : Prop :=
  Relation.Terminating A.gt

/-- Pull back an ordered `L'`-algebra along a language morphism `φ : L →ᴸ L'`. -/
@[expose]
def reduct {L' : Language.{u, v}} (φ : L →ᴸ L') (A : OrderedAlgebra L' M) :
    OrderedAlgebra L M where
  toStructure := @LHom.reduct L L' φ M A.toStructure
  gt := A.gt
  gt_irrefl := A.gt_irrefl
  gt_trans := A.gt_trans

@[simp]
theorem eval_var (A : OrderedAlgebra L M) (α : V → M) (x : V) :
    A.eval α (Term.var x) = α x :=
  rfl

@[simp]
theorem eval_func (A : OrderedAlgebra L M) (α : V → M) {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term V) :
    A.eval α (Term.func f ts) = A.funInterp f (fun i ↦ A.eval α (ts i)) :=
  rfl

@[simp]
theorem eval_subst (A : OrderedAlgebra L M) (α : V → M) (t : L.Term V) (σ : V → L.Term V) :
    A.eval α (t.subst σ) = A.eval (fun x ↦ A.eval α (σ x)) t := by
  let _ : L.Structure M := A.toStructure
  exact Term.realize_subst

theorem ge_refl (A : OrderedAlgebra L M) (a : M) : A.ge a a :=
  Or.inr rfl

theorem ge_of_gt (A : OrderedAlgebra L M) {a b : M} (h : A.gt a b) : A.ge a b :=
  Or.inl h

theorem ge_trans (A : OrderedAlgebra L M) {a b c : M} (hab : A.ge a b) (hbc : A.ge b c) :
    A.ge a c := by
  rcases hab with hab | rfl
  · rcases hbc with hbc | rfl
    · exact Or.inl (A.gt_trans hab hbc)
    · exact Or.inl hab
  · exact hbc

theorem gt_of_ge_of_gt (A : OrderedAlgebra L M) {a b c : M} (hab : A.ge a b) (hbc : A.gt b c) :
    A.gt a c := by
  rcases hab with hab | rfl
  · exact A.gt_trans hab hbc
  · exact hbc

theorem gt_of_gt_of_ge (A : OrderedAlgebra L M) {a b c : M} (hab : A.gt a b) (hbc : A.ge b c) :
    A.gt a c := by
  rcases hbc with hbc | rfl
  · exact A.gt_trans hab hbc
  · exact hab

theorem algGe_refl (A : OrderedAlgebra L M) (t : L.Term V) : A.algGe t t :=
  fun _ ↦ A.ge_refl _

theorem algGe_of_algGt (A : OrderedAlgebra L M) {s t : L.Term V} (h : A.algGt s t) : A.algGe s t :=
  fun α ↦ A.ge_of_gt (h α)

theorem algGe_trans (A : OrderedAlgebra L M) {s t u : L.Term V}
    (hst : A.algGe s t) (htu : A.algGe t u) : A.algGe s u :=
  fun α ↦ A.ge_trans (hst α) (htu α)

theorem algGt_trans (A : OrderedAlgebra L M) {s t u : L.Term V}
    (hst : A.algGt s t) (htu : A.algGt t u) : A.algGt s u :=
  fun α ↦ A.gt_trans (hst α) (htu α)

theorem algGt_of_algGe_of_algGt (A : OrderedAlgebra L M) {s t u : L.Term V}
    (hst : A.algGe s t) (htu : A.algGt t u) : A.algGt s u :=
  fun α ↦ A.gt_of_ge_of_gt (hst α) (htu α)

theorem algGt_of_algGt_of_algGe (A : OrderedAlgebra L M) {s t u : L.Term V}
    (hst : A.algGt s t) (htu : A.algGe t u) : A.algGt s u :=
  fun α ↦ A.gt_of_gt_of_ge (hst α) (htu α)

theorem algGt_irrefl (A : OrderedAlgebra L M) [Nonempty M] (t : L.Term V) : ¬ A.algGt t t := by
  intro h
  obtain ⟨m⟩ := ‹Nonempty M›
  exact A.gt_irrefl _ (h (fun _ ↦ m))

theorem eval_reduct {L' : Language.{u, v}} (φ : L →ᴸ L') (A : OrderedAlgebra L' M)
    (α : V → M) (t : L.Term V) :
    (A.reduct φ).eval α t = A.eval α (φ.onTerm t) := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [eval_func, LHom.onTerm]
    change A.funInterp (φ.onFunction f) (fun i ↦ (A.reduct φ).eval α (ts i)) =
      A.funInterp (φ.onFunction f) (fun i ↦ A.eval α (φ.onTerm (ts i)))
    congr 1
    funext i
    exact ih i

end OrderedAlgebra

/-- A precedence on a signature `L`: a quasi-order `succsim` on function symbols. -/
structure Precedence (L : Language.{u, v}) where
  /-- Quasi-order `f ≽ g` on function symbols. -/
  ge : FuncSym L → FuncSym L → Prop
  /-- Reflexivity of `≽`. -/
  ge_refl : ∀ f, ge f f
  /-- Transitivity of `≽`. -/
  ge_trans : ∀ {f g h}, ge f g → ge g h → ge f h

namespace Precedence

variable {L : Language.{u, v}}

/-- Strict part `f ≻ g` of a precedence: `f ≽ g ∧ ¬(g ≽ f)`. -/
@[expose]
def gt (prec : Precedence L) (f g : FuncSym L) : Prop :=
  prec.ge f g ∧ ¬ prec.ge g f

theorem gt_irrefl (prec : Precedence L) (f : FuncSym L) : ¬ prec.gt f f :=
  fun h ↦ h.2 h.1

theorem gt_trans (prec : Precedence L) {f g h : FuncSym L}
    (hfg : prec.gt f g) (hgh : prec.gt g h) : prec.gt f h :=
  ⟨prec.ge_trans hfg.1 hgh.1, fun hhf ↦ hgh.2 (prec.ge_trans hhf hfg.1)⟩

theorem gt_of_ge_of_gt (prec : Precedence L) {f g h : FuncSym L}
    (hfg : prec.ge f g) (hgh : prec.gt g h) : prec.gt f h :=
  ⟨prec.ge_trans hfg hgh.1, fun hhf ↦ hgh.2 (prec.ge_trans hhf hfg)⟩

theorem gt_of_gt_of_ge (prec : Precedence L) {f g h : FuncSym L}
    (hfg : prec.gt f g) (hgh : prec.ge g h) : prec.gt f h :=
  ⟨prec.ge_trans hfg.1 hgh, fun hhf ↦ hfg.2 (prec.ge_trans hgh hhf)⟩

end Precedence

/-! ### Weighted Path Orders (`def:wpo`) -/

/-- Weighted path order `>_{wpo}` induced by an ordered algebra `A` and precedence `prec`
(Definition 1 / `def:wpo` in `arXiv:2307.13973`, following Yamada–Kusano–Sakabe 2015). -/
inductive WPO {L : Language.{u, v}} {M : Type w} {V : Type z}
    (A : OrderedAlgebra L M) (prec : Precedence L) : L.Term V → L.Term V → Prop
  | alg {s t : L.Term V} : A.algGt s t → WPO A prec s t
  | subterm_eq {m : ℕ} {f : L.Functions m} {ss : Fin m → L.Term V} (i : Fin m) :
      A.algGe (Term.func f ss) (ss i) → WPO A prec (Term.func f ss) (ss i)
  | subterm_gt {m : ℕ} {f : L.Functions m} {ss : Fin m → L.Term V} {t : L.Term V} (i : Fin m) :
      A.algGe (Term.func f ss) t → WPO A prec (ss i) t → WPO A prec (Term.func f ss) t
  | prec_gt {m n : ℕ} {f : L.Functions m} {ss : Fin m → L.Term V}
      {g : L.Functions n} {ts : Fin n → L.Term V} :
      A.algGe (Term.func f ss) (Term.func g ts) →
      (∀ j, WPO A prec (Term.func f ss) (ts j)) →
      prec.gt ⟨m, f⟩ ⟨n, g⟩ →
      WPO A prec (Term.func f ss) (Term.func g ts)
  | prec_ge_lex_lt {m n : ℕ} {f : L.Functions m} {ss : Fin m → L.Term V}
      {g : L.Functions n} {ts : Fin n → L.Term V} (k : ℕ) (hkm : k < m) (hkn : k < n) :
      A.algGe (Term.func f ss) (Term.func g ts) →
      (∀ j, WPO A prec (Term.func f ss) (ts j)) →
      prec.ge ⟨m, f⟩ ⟨n, g⟩ →
      (∀ (j : ℕ) (hj : j < k),
        ss ⟨j, Nat.lt_trans hj hkm⟩ = ts ⟨j, Nat.lt_trans hj hkn⟩) →
      WPO A prec (ss ⟨k, hkm⟩) (ts ⟨k, hkn⟩) →
      WPO A prec (Term.func f ss) (Term.func g ts)
  | prec_ge_lex_prefix {m n : ℕ} {f : L.Functions m} {ss : Fin m → L.Term V}
      {g : L.Functions n} {ts : Fin n → L.Term V} (hnm : n < m) :
      A.algGe (Term.func f ss) (Term.func g ts) →
      (∀ j, WPO A prec (Term.func f ss) (ts j)) →
      prec.ge ⟨m, f⟩ ⟨n, g⟩ →
      (∀ j : Fin n, ss ⟨j.val, Nat.lt_trans j.isLt hnm⟩ = ts j) →
      WPO A prec (Term.func f ss) (Term.func g ts)

/-- Reflexive closure `≥_{wpo}` of the weighted path order `>_{wpo}`. -/
def WPOGe {L : Language.{u, v}} {M : Type w} {V : Type z}
    (A : OrderedAlgebra L M) (prec : Precedence L) (s t : L.Term V) : Prop :=
  WPO A prec s t ∨ s = t

/-- Clause 2a of `def:wpo` combined into a single constructor using
`ss i = t ∨ WPO A prec (ss i) t`. -/
theorem WPO.subterm {L : Language.{u, v}} {M : Type w} {V : Type z}
    {A : OrderedAlgebra L M} {prec : Precedence L}
    {m : ℕ} {f : L.Functions m} {ss : Fin m → L.Term V} {t : L.Term V} (i : Fin m)
    (hge : A.algGe (Term.func f ss) t) (hi : ss i = t ∨ WPO A prec (ss i) t) :
    WPO A prec (Term.func f ss) t := by
  rcases hi with rfl | hgt
  · exact WPO.subterm_eq i hge
  · exact WPO.subterm_gt i hge hgt

/-- Clause 2b(ii) of `def:wpo` combined into a single constructor using `LexFin`. -/
theorem WPO.prec_ge_lex {L : Language.{u, v}} {M : Type w} {V : Type z}
    {A : OrderedAlgebra L M} {prec : Precedence L}
    {m n : ℕ} {f : L.Functions m} {ss : Fin m → L.Term V}
    {g : L.Functions n} {ts : Fin n → L.Term V}
    (hge : A.algGe (Term.func f ss) (Term.func g ts))
    (hsub : ∀ j, WPO A prec (Term.func f ss) (ts j))
    (hprec : prec.ge ⟨m, f⟩ ⟨n, g⟩) (hlex : LexFin (WPO A prec) ss ts) :
    WPO A prec (Term.func f ss) (Term.func g ts) := by
  rcases hlex with ⟨k, hkm, hkn, heq, hrel⟩ | ⟨hnm, heq⟩
  · exact WPO.prec_ge_lex_lt k hkm hkn hge hsub hprec heq hrel
  · exact WPO.prec_ge_lex_prefix hnm hge hsub hprec heq

/-! ### Order Pairs, Semantic Path Orders, Reduction Triples, and MSPOs -/

/-- An order pair `(≳, >)` consists of a quasi-order `ge` and a strict order `gt` satisfying
`ge · gt · ge ⊆ gt`. -/
structure OrderPair (α : Type u) where
  /-- Weak quasi-order component. -/
  ge : α → α → Prop
  /-- Strict order component. -/
  gt : α → α → Prop
  /-- Reflexivity of `ge`. -/
  ge_refl : ∀ a, ge a a
  /-- Transitivity of `ge`. -/
  ge_trans : ∀ {a b c}, ge a b → ge b c → ge a c
  /-- Irreflexivity of `gt`. -/
  gt_irrefl : ∀ a, ¬ gt a a
  /-- Transitivity of `gt`. -/
  gt_trans : ∀ {a b c}, gt a b → gt b c → gt a c
  /-- Compatibility `ge · gt · ge ⊆ gt`. -/
  compat : ∀ {a b c d}, ge a b → gt b c → ge c d → gt a d

namespace OrderPair

variable {α : Type u}

@[ext]
theorem ext {p q : OrderPair α} (hge : p.ge = q.ge) (hgt : p.gt = q.gt) : p = q := by
  cases p
  cases q
  simp only at hge hgt
  subst hge
  subst hgt
  rfl

theorem compat_left (p : OrderPair α) {a b c : α} (hab : p.ge a b) (hbc : p.gt b c) : p.gt a c :=
  p.compat hab hbc (p.ge_refl c)

theorem compat_right (p : OrderPair α) {a b c : α} (hab : p.gt a b) (hbc : p.ge b c) : p.gt a c :=
  p.compat (p.ge_refl a) hab hbc

/-- Stability of an order pair on non-variable terms under substitutions. -/
@[expose]
def IsStable {L : Language.{u, v}} {V : Type w} (p : OrderPair (NonVarTerm L V)) : Prop :=
  (∀ s t (σ : V → L.Term V), p.ge s t → p.ge (s.subst σ) (t.subst σ)) ∧
  (∀ s t (σ : V → L.Term V), p.gt s t → p.gt (s.subst σ) (t.subst σ))

/-- Well-foundedness of the strict component of an order pair. -/
@[expose]
def IsWellFounded (p : OrderPair α) : Prop :=
  Relation.Terminating p.gt

end OrderPair

/-- Semantic path order `>_{spo}` induced by an order pair `p = (⊐∼, ⊐)` on non-variable terms
(Definition 4 / `def:spo` in `arXiv:2307.13973`). -/
inductive SPO {L : Language.{u, v}} {V : Type w}
    (p : OrderPair (NonVarTerm L V)) : L.Term V → L.Term V → Prop
  | subterm_eq {m : ℕ} {f : L.Functions m} {ss : Fin m → L.Term V} (i : Fin m) :
      SPO p (Term.func f ss) (ss i)
  | subterm_gt {m : ℕ} {f : L.Functions m} {ss : Fin m → L.Term V} {t : L.Term V} (i : Fin m) :
      SPO p (ss i) t → SPO p (Term.func f ss) t
  | gt {m n : ℕ} {f : L.Functions m} {ss : Fin m → L.Term V}
      {g : L.Functions n} {ts : Fin n → L.Term V} :
      (∀ j, SPO p (Term.func f ss) (ts j)) →
      p.gt ⟨m, f, ss⟩ ⟨n, g, ts⟩ →
      SPO p (Term.func f ss) (Term.func g ts)
  | ge_lex_lt {m n : ℕ} {f : L.Functions m} {ss : Fin m → L.Term V}
      {g : L.Functions n} {ts : Fin n → L.Term V} (k : ℕ) (hkm : k < m) (hkn : k < n) :
      (∀ j, SPO p (Term.func f ss) (ts j)) →
      p.ge ⟨m, f, ss⟩ ⟨n, g, ts⟩ →
      (∀ (j : ℕ) (hj : j < k),
        ss ⟨j, Nat.lt_trans hj hkm⟩ = ts ⟨j, Nat.lt_trans hj hkn⟩) →
      SPO p (ss ⟨k, hkm⟩) (ts ⟨k, hkn⟩) →
      SPO p (Term.func f ss) (Term.func g ts)
  | ge_lex_prefix {m n : ℕ} {f : L.Functions m} {ss : Fin m → L.Term V}
      {g : L.Functions n} {ts : Fin n → L.Term V} (hnm : n < m) :
      (∀ j, SPO p (Term.func f ss) (ts j)) →
      p.ge ⟨m, f, ss⟩ ⟨n, g, ts⟩ →
      (∀ j : Fin n, ss ⟨j.val, Nat.lt_trans j.isLt hnm⟩ = ts j) →
      SPO p (Term.func f ss) (Term.func g ts)

/-- Reflexive closure `≥_{spo}` of the semantic path order `>_{spo}`. -/
def SPOGe {L : Language.{u, v}} {V : Type w}
    (p : OrderPair (NonVarTerm L V)) (s t : L.Term V) : Prop :=
  SPO p s t ∨ s = t

/-- Clause 1 of `def:spo` combined into a single constructor using `ss i = t ∨ SPO p (ss i) t`. -/
theorem SPO.subterm {L : Language.{u, v}} {V : Type w} {p : OrderPair (NonVarTerm L V)}
    {m : ℕ} {f : L.Functions m} {ss : Fin m → L.Term V} {t : L.Term V} (i : Fin m)
    (hi : ss i = t ∨ SPO p (ss i) t) :
    SPO p (Term.func f ss) t := by
  rcases hi with rfl | hgt
  · exact SPO.subterm_eq i
  · exact SPO.subterm_gt i hgt

/-- Clause 2b of `def:spo` combined into a single constructor using `LexFin`. -/
theorem SPO.ge_lex {L : Language.{u, v}} {V : Type w} {p : OrderPair (NonVarTerm L V)}
    {m n : ℕ} {f : L.Functions m} {ss : Fin m → L.Term V}
    {g : L.Functions n} {ts : Fin n → L.Term V}
    (hsub : ∀ j, SPO p (Term.func f ss) (ts j))
    (hge : p.ge ⟨m, f, ss⟩ ⟨n, g, ts⟩) (hlex : LexFin (SPO p) ss ts) :
    SPO p (Term.func f ss) (Term.func g ts) := by
  rcases hlex with ⟨k, hkm, hkn, heq, hrel⟩ | ⟨hnm, heq⟩
  · exact SPO.ge_lex_lt k hkm hkn hsub hge heq hrel
  · exact SPO.ge_lex_prefix hnm hsub hge heq

/-- Harmony property between a term preorder `le` and the weak relation `p.ge` of an order pair. -/
@[expose]
def HasHarmony {L : Language.{u, v}} {V : Type w}
    (le : L.Term V → L.Term V → Prop) (p : OrderPair (NonVarTerm L V)) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (ss ts : Fin n → L.Term V) (i : Fin n),
    (∀ j, j ≠ i → ss j = ts j) → le (ss i) (ts i) → p.ge ⟨n, f, ss⟩ ⟨n, f, ts⟩

/-- A reduction triple `(≳, ⊐∼, ⊐)` (Borralleras 2003, Definition 4.1.19; Definition 5 in
`arXiv:2307.13973`). -/
@[expose]
def IsReductionTriple {L : Language.{u, v}} {V : Type w}
    (le : L.Term V → L.Term V → Prop) (p : OrderPair (NonVarTerm L V)) : Prop :=
  IsRewritePreorder le ∧ p.IsStable ∧ p.IsWellFounded ∧ HasHarmony le p

/-- Monotonic semantic path order `>_{mspo}`: `s ≳ t ∧ s >_{spo} t` (Definition 6 in
`arXiv:2307.13973`). -/
@[expose]
def MSPO {L : Language.{u, v}} {V : Type w}
    (le : L.Term V → L.Term V → Prop) (p : OrderPair (NonVarTerm L V))
    (s t : L.Term V) : Prop :=
  le s t ∧ SPO p s t

/-! ### Order Pairs from Algebras: WPO Simulation and GWPO -/

section AlgebraOrderPairs

variable {L : Language.{u, v}} {M : Type w} {V : Type z}

/-- Weak relation `s ⊐∼ t` constructed from an ordered algebra `A` and precedence `prec` in
Section 3 of `arXiv:2307.13973`. -/
def wpoPairGe (A : OrderedAlgebra L M) (prec : Precedence L)
    (s t : NonVarTerm L V) : Prop :=
  A.algGt s.toTerm t.toTerm ∨ (A.algGe s.toTerm t.toTerm ∧ prec.ge s.rootSym t.rootSym)

/-- Strict relation `s ⊐ t` constructed from an ordered algebra `A` and precedence `prec` in
Section 3 of `arXiv:2307.13973`. -/
def wpoPairGt (A : OrderedAlgebra L M) (prec : Precedence L)
    (s t : NonVarTerm L V) : Prop :=
  A.algGt s.toTerm t.toTerm ∨ (A.algGe s.toTerm t.toTerm ∧ prec.gt s.rootSym t.rootSym)

theorem wpoPairGe_iff (A : OrderedAlgebra L M) (prec : Precedence L) (s t : NonVarTerm L V) :
    wpoPairGe A prec s t ↔
      A.algGt s.toTerm t.toTerm ∨ (A.algGe s.toTerm t.toTerm ∧ prec.ge s.rootSym t.rootSym) :=
  Iff.rfl

theorem wpoPairGt_iff (A : OrderedAlgebra L M) (prec : Precedence L) (s t : NonVarTerm L V) :
    wpoPairGt A prec s t ↔
      A.algGt s.toTerm t.toTerm ∨ (A.algGe s.toTerm t.toTerm ∧ prec.gt s.rootSym t.rootSym) :=
  Iff.rfl

/-- Order pair `(⊐∼, ⊐)` constructed from an ordered `L`-algebra `A` (with nonempty carrier)
and precedence `prec` (Section 3 of `arXiv:2307.13973`). -/
def wpoOrderPair (A : OrderedAlgebra L M) [Nonempty M] (prec : Precedence L) :
    OrderPair (NonVarTerm L V) where
  ge := wpoPairGe A prec
  gt := wpoPairGt A prec
  ge_refl s := Or.inr ⟨A.algGe_refl s.toTerm, prec.ge_refl s.rootSym⟩
  ge_trans {s t u} hst htu := by
    rcases hst with hst | ⟨hst, hfg⟩
    · rcases htu with htu | ⟨htu, _⟩
      · exact Or.inl (A.algGt_trans hst htu)
      · exact Or.inl (A.algGt_of_algGt_of_algGe hst htu)
    · rcases htu with htu | ⟨htu, hgh⟩
      · exact Or.inl (A.algGt_of_algGe_of_algGt hst htu)
      · exact Or.inr ⟨A.algGe_trans hst htu, prec.ge_trans hfg hgh⟩
  gt_irrefl s hs := by
    rcases hs with hs | ⟨_, hff⟩
    · exact A.algGt_irrefl s.toTerm hs
    · exact prec.gt_irrefl s.rootSym hff
  gt_trans {s t u} hst htu := by
    rcases hst with hst | ⟨hst, hfg⟩
    · rcases htu with htu | ⟨htu, _⟩
      · exact Or.inl (A.algGt_trans hst htu)
      · exact Or.inl (A.algGt_of_algGt_of_algGe hst htu)
    · rcases htu with htu | ⟨htu, hgh⟩
      · exact Or.inl (A.algGt_of_algGe_of_algGt hst htu)
      · exact Or.inr ⟨A.algGe_trans hst htu, prec.gt_trans hfg hgh⟩
  compat {a b c d} hab hbc hcd := by
    have hac : wpoPairGt A prec a c := by
      rcases hab with hab | ⟨hab, hfg⟩
      · rcases hbc with hbc | ⟨hbc, _⟩
        · exact Or.inl (A.algGt_trans hab hbc)
        · exact Or.inl (A.algGt_of_algGt_of_algGe hab hbc)
      · rcases hbc with hbc | ⟨hbc, hgh⟩
        · exact Or.inl (A.algGt_of_algGe_of_algGt hab hbc)
        · exact Or.inr ⟨A.algGe_trans hab hbc, prec.gt_of_ge_of_gt hfg hgh⟩
    rcases hac with hac | ⟨hac, hfg⟩
    · rcases hcd with hcd | ⟨hcd, _⟩
      · exact Or.inl (A.algGt_trans hac hcd)
      · exact Or.inl (A.algGt_of_algGt_of_algGe hac hcd)
    · rcases hcd with hcd | ⟨hcd, hgh⟩
      · exact Or.inl (A.algGt_of_algGe_of_algGt hac hcd)
      · exact Or.inr ⟨A.algGe_trans hac hcd, prec.gt_of_gt_of_ge hfg hgh⟩

@[simp]
theorem wpoOrderPair_ge (A : OrderedAlgebra L M) [Nonempty M] (prec : Precedence L)
    (s t : NonVarTerm L V) :
    (wpoOrderPair A prec).ge s t = wpoPairGe A prec s t := by
  rfl

@[simp]
theorem wpoOrderPair_gt (A : OrderedAlgebra L M) [Nonempty M] (prec : Precedence L)
    (s t : NonVarTerm L V) :
    (wpoOrderPair A prec).gt s t = wpoPairGt A prec s t := by
  rfl

/-- Weak relation `s ⊐∼ t` constructed from a marked `(L.sum L)`-algebra `A` and precedence `prec`
in Section 4 of `arXiv:2307.13973`. -/
def gwpoPairGe (A : OrderedAlgebra (L.sum L) M) (prec : Precedence L)
    (s t : NonVarTerm L V) : Prop :=
  A.algGt s.markRoot t.markRoot ∨ (A.algGe s.markRoot t.markRoot ∧ prec.ge s.rootSym t.rootSym)

/-- Strict relation `s ⊐ t` constructed from a marked `(L.sum L)`-algebra `A` and precedence `prec`
in Section 4 of `arXiv:2307.13973`. -/
def gwpoPairGt (A : OrderedAlgebra (L.sum L) M) (prec : Precedence L)
    (s t : NonVarTerm L V) : Prop :=
  A.algGt s.markRoot t.markRoot ∨ (A.algGe s.markRoot t.markRoot ∧ prec.gt s.rootSym t.rootSym)

theorem gwpoPairGe_iff (A : OrderedAlgebra (L.sum L) M) (prec : Precedence L)
    (s t : NonVarTerm L V) :
    gwpoPairGe A prec s t ↔
      A.algGt s.markRoot t.markRoot ∨
        (A.algGe s.markRoot t.markRoot ∧ prec.ge s.rootSym t.rootSym) :=
  Iff.rfl

theorem gwpoPairGt_iff (A : OrderedAlgebra (L.sum L) M) (prec : Precedence L)
    (s t : NonVarTerm L V) :
    gwpoPairGt A prec s t ↔
      A.algGt s.markRoot t.markRoot ∨
        (A.algGe s.markRoot t.markRoot ∧ prec.gt s.rootSym t.rootSym) :=
  Iff.rfl

/-- Order pair `(⊐∼, ⊐)` on non-variable `L`-terms constructed from an ordered `(L.sum L)`-algebra
`A` (with nonempty carrier) and precedence `prec` (Section 4 of `arXiv:2307.13973`). -/
def gwpoOrderPair (A : OrderedAlgebra (L.sum L) M) [Nonempty M] (prec : Precedence L) :
    OrderPair (NonVarTerm L V) where
  ge := gwpoPairGe A prec
  gt := gwpoPairGt A prec
  ge_refl s := Or.inr ⟨A.algGe_refl s.markRoot, prec.ge_refl s.rootSym⟩
  ge_trans {s t u} hst htu := by
    rcases hst with hst | ⟨hst, hfg⟩
    · rcases htu with htu | ⟨htu, _⟩
      · exact Or.inl (A.algGt_trans hst htu)
      · exact Or.inl (A.algGt_of_algGt_of_algGe hst htu)
    · rcases htu with htu | ⟨htu, hgh⟩
      · exact Or.inl (A.algGt_of_algGe_of_algGt hst htu)
      · exact Or.inr ⟨A.algGe_trans hst htu, prec.ge_trans hfg hgh⟩
  gt_irrefl s hs := by
    rcases hs with hs | ⟨_, hff⟩
    · exact A.algGt_irrefl s.markRoot hs
    · exact prec.gt_irrefl s.rootSym hff
  gt_trans {s t u} hst htu := by
    rcases hst with hst | ⟨hst, hfg⟩
    · rcases htu with htu | ⟨htu, _⟩
      · exact Or.inl (A.algGt_trans hst htu)
      · exact Or.inl (A.algGt_of_algGt_of_algGe hst htu)
    · rcases htu with htu | ⟨htu, hgh⟩
      · exact Or.inl (A.algGt_of_algGe_of_algGt hst htu)
      · exact Or.inr ⟨A.algGe_trans hst htu, prec.gt_trans hfg hgh⟩
  compat {a b c d} hab hbc hcd := by
    have hac : gwpoPairGt A prec a c := by
      rcases hab with hab | ⟨hab, hfg⟩
      · rcases hbc with hbc | ⟨hbc, _⟩
        · exact Or.inl (A.algGt_trans hab hbc)
        · exact Or.inl (A.algGt_of_algGt_of_algGe hab hbc)
      · rcases hbc with hbc | ⟨hbc, hgh⟩
        · exact Or.inl (A.algGt_of_algGe_of_algGt hab hbc)
        · exact Or.inr ⟨A.algGe_trans hab hbc, prec.gt_of_ge_of_gt hfg hgh⟩
    rcases hac with hac | ⟨hac, hfg⟩
    · rcases hcd with hcd | ⟨hcd, _⟩
      · exact Or.inl (A.algGt_trans hac hcd)
      · exact Or.inl (A.algGt_of_algGt_of_algGe hac hcd)
    · rcases hcd with hcd | ⟨hcd, hgh⟩
      · exact Or.inl (A.algGt_of_algGe_of_algGt hac hcd)
      · exact Or.inr ⟨A.algGe_trans hac hcd, prec.gt_of_gt_of_ge hfg hgh⟩

@[simp]
theorem gwpoOrderPair_ge (A : OrderedAlgebra (L.sum L) M) [Nonempty M] (prec : Precedence L)
    (s t : NonVarTerm L V) :
    (gwpoOrderPair A prec).ge s t = gwpoPairGe A prec s t := by
  rfl

@[simp]
theorem gwpoOrderPair_gt (A : OrderedAlgebra (L.sum L) M) [Nonempty M] (prec : Precedence L)
    (s t : NonVarTerm L V) :
    (gwpoOrderPair A prec).gt s t = gwpoPairGt A prec s t := by
  rfl

/-- Restriction `≳` of `≥_A` to unmarked `L`-terms `T(F, V)` (Section 4 of `arXiv:2307.13973`). -/
@[expose]
def gwpoWeak (A : OrderedAlgebra (L.sum L) M) (s t : L.Term V) : Prop :=
  (A.reduct LHom.sumInl).algGe s t

theorem gwpoWeak_iff (A : OrderedAlgebra (L.sum L) M) (s t : L.Term V) :
    gwpoWeak A s t ↔ (A.reduct LHom.sumInl).algGe s t :=
  Iff.rfl

/-- Generalized weighted path order `>_{gwpo}` induced from an ordered `(L.sum L)`-algebra `A`
and precedence `prec` (Definition 14 / `def:gwpo` in `arXiv:2307.13973`). -/
@[expose]
def GWPO (A : OrderedAlgebra (L.sum L) M) [Nonempty M] (prec : Precedence L) :
    L.Term V → L.Term V → Prop :=
  MSPO (gwpoWeak A) (gwpoOrderPair A prec)

/-- Characterization of `GWPO` as `gwpoWeak A s t ∧ SPO (gwpoOrderPair A prec) s t`. -/
theorem gwpo_iff (A : OrderedAlgebra (L.sum L) M) [Nonempty M] (prec : Precedence L)
    (s t : L.Term V) :
    GWPO A prec s t ↔ gwpoWeak A s t ∧ SPO (gwpoOrderPair A prec) s t :=
  Iff.rfl

end AlgebraOrderPairs

end Papers.arxiv_2307_13973
