module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liye Guo, Deivid Vale, "Analyzing Innermost
   Runtime Complexity Through Tuple Interpretations", arXiv:2303.13256,
   https://arxiv.org/abs/2303.13256, DOI: https://doi.org/10.4204/EPTCS.376.5. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.RelatesInSteps
public import Cslib.Foundations.Relation.Termination
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Finite.Basic
public import PaperLib.Computability.TermRewriting.CostSizeProduct
public import PaperLib.Computability.TermRewriting.DerivationHeight

/-!
# Preliminaries and Cost-Size Products for Innermost Term Rewriting (`arXiv:2303.13256`, §2–§3.1)

This module formalizes Section 2 (*Preliminaries*, `main.tex:709–956`) and the abstract
cost-size product definitions of Section 3.1 (`def:cs-tuples`, `def:natural-prod-order`, and
`lemma:natural-prod-is-wf`, `main.tex:977–1036`) of Liye Guo and Deivid Vale, *"Analyzing
Innermost Runtime Complexity Through Tuple Interpretations"* (`arXiv:2303.13256`, EPTCS 376,
pp. 34–48, 2023), under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2303.13256».SimpleType`, `Papers.«arxiv-2303.13256».SyntaxSignature`:
  first-order curried simple types `ι₁ ⇒ ⋯ ⇒ ιₘ ⇒ κ` over a sort set `B` and syntax
  signatures `(B, F, ar)`.
* `Papers.«arxiv-2303.13256».PreTerm`, `Papers.«arxiv-2303.13256».PreTerm.HasType`,
  `Papers.«arxiv-2303.13256».Term`: untyped pre-terms, the typing judgment `s : σ`, and
  intrinsically typed terms `T(F, X)` with proved equivalence `Term.equivTypedPreTerm`.
* `Papers.«arxiv-2303.13256».Subst`, `Papers.«arxiv-2303.13256».Term.subst`,
  `Papers.«arxiv-2303.13256».IsSubterm`, `Papers.«arxiv-2303.13256».IsProperSubterm`,
  `Papers.«arxiv-2303.13256».Term.size`: finite-domain type-preserving substitutions,
  subterm/proper-subterm relations, and absolute term size `|s|`.
* `Papers.«arxiv-2303.13256».RewriteRule`, `Papers.«arxiv-2303.13256».TRS`,
  `Papers.«arxiv-2303.13256».FullStep`, `Papers.«arxiv-2303.13256».InnermostStep`:
  rewrite rules `ℓ → r`, term rewriting systems, full rewriting `→_R`, innermost rewriting
  `→_R^i`, constructors vs. defined symbols, data terms, and basic terms `T_b(F)`.
* `Papers.«arxiv-2303.13256».dc`, `Papers.«arxiv-2303.13256».idc`,
  `Papers.«arxiv-2303.13256».rc`, `Papers.«arxiv-2303.13256».irc`: full and innermost
  derivational and runtime complexity functions valued in `ℕ∞`.
* `Papers.«arxiv-2303.13256».CostSizeProduct`,
  `Papers.«arxiv-2303.13256».costSizeProductExtendedWellFoundedSet`: cost-size products
  (`def:cs-tuples`, `def:natural-prod-order`) and Lemma 1 (`lemma:natural-prod-is-wf`)
  recalled 1:1 from `PaperLib.Computability.TermRewriting.CostSizeProduct`.
-/

public section

namespace Papers.arxiv_2303_13256

open PaperLib

universe u v w

/-! ### Ordered sets, monotonic functions, and cost-size products (§2 & §3.1) -/

/-- A nonempty quasi-ordered set `(A, ⊒)` (`main.tex:930–933`), recalled from
`PaperLib.TermRewriting.QuasiOrderedSet`. -/
abbrev QuasiOrderedSet (α : Type u) : Type u :=
  PaperLib.TermRewriting.QuasiOrderedSet α

/-- A quasi-ordered set `(A, ⊒)` with a minimum element (`main.tex:1041–1042`), recalled from
`PaperLib.TermRewriting.QuasiOrderedSetWithMin`. -/
abbrev QuasiOrderedSetWithMin (α : Type u) : Type u :=
  PaperLib.TermRewriting.QuasiOrderedSetWithMin α

/-- An extended well-founded set `(A, >, ≥)` (`main.tex:934–943`), recalled from
`PaperLib.TermRewriting.ExtendedWellFoundedSet`. -/
abbrev ExtendedWellFoundedSet (α : Type u) : Type u :=
  PaperLib.TermRewriting.ExtendedWellFoundedSet α

/-- Space `A ⟹ B` of weakly monotonic functions between quasi-ordered sets (`main.tex:945–952`),
recalled from `PaperLib.TermRewriting.WeaklyMonotonicFun`. -/
abbrev WeaklyMonotonicFun {α : Type u} {β : Type v}
    (A : QuasiOrderedSet α) (B : QuasiOrderedSet β) : Type (max u v) :=
  PaperLib.TermRewriting.WeaklyMonotonicFun A B

/-- Strong monotonicity of a unary function between extended well-founded sets
(`main.tex:953–955`), recalled from `PaperLib.TermRewriting.IsStronglyMonotonic`. -/
abbrev IsStronglyMonotonic {α : Type u} {β : Type v}
    (A : ExtendedWellFoundedSet α) (B : ExtendedWellFoundedSet β) (f : α → β) : Prop :=
  PaperLib.TermRewriting.IsStronglyMonotonic A B f

/-- Strong monotonicity of a binary function in both arguments (`main.tex:1353–1367`), recalled
from `PaperLib.TermRewriting.IsStronglyMonotonic₂`. -/
abbrev IsStronglyMonotonic₂ {α : Type u} {β : Type v} {γ : Type w}
    (A : ExtendedWellFoundedSet α) (B : ExtendedWellFoundedSet β)
    (C : ExtendedWellFoundedSet γ) (F : α → β → γ) : Prop :=
  PaperLib.TermRewriting.IsStronglyMonotonic₂ A B C F

/-- Definition 1 (`def:cs-tuples`, `main.tex:977–985`): the cost-size product `C × S` of an
extended well-founded cost set `C` and a quasi-ordered size set `S`, recalled from
`PaperLib.TermRewriting.CostSizeProduct`. -/
abbrev CostSizeProduct {α : Type u} {β : Type v}
    (C : ExtendedWellFoundedSet α) (S : QuasiOrderedSet β) : Type (max u v) :=
  PaperLib.TermRewriting.CostSizeProduct C S

/-- Definition 2(i) (`def:natural-prod-order`, `main.tex:1006`): strict product order `p ≻ q` on
a cost-size product (`p.cost > q.cost` and `p.size ⊒ q.size`). -/
abbrev costSizeGt {α : Type u} {β : Type v}
    (C : ExtendedWellFoundedSet α) (S : QuasiOrderedSet β)
    (p q : CostSizeProduct C S) : Prop :=
  PaperLib.TermRewriting.CostSizeProduct.gt C S p q

/-- Definition 2(ii) (`def:natural-prod-order`, `main.tex:1007`): weak product order `p ≽ q` on
a cost-size product (`p.cost ≥ q.cost` and `p.size ⊒ q.size`). -/
abbrev costSizeGe {α : Type u} {β : Type v}
    (C : ExtendedWellFoundedSet α) (S : QuasiOrderedSet β)
    (p q : CostSizeProduct C S) : Prop :=
  PaperLib.TermRewriting.CostSizeProduct.ge C S p q

/-- Lemma 1 (`lemma:natural-prod-is-wf`, `main.tex:1012–1015`): for any extended well-founded
cost set `C` and quasi-ordered size set `S`, `(C × S, ≻, ≽)` is an extended well-founded set. -/
@[expose]
def costSizeProductExtendedWellFoundedSet {α : Type u} {β : Type v}
    (C : ExtendedWellFoundedSet α) (S : QuasiOrderedSet β) :
    ExtendedWellFoundedSet (CostSizeProduct C S) :=
  PaperLib.TermRewriting.CostSizeProduct.extendedWellFoundedSet C S

/-- Statement form of Lemma 1 (`lemma:natural-prod-is-wf`, `main.tex:1012–1015`): the strict
product relation `costSizeGt C S` (`≻`) is transitive, terminating, and compatible with the
quasi-order `costSizeGe C S` (`≽`). -/
theorem costSizeProduct_is_wellFounded {α : Type u} {β : Type v}
    (C : ExtendedWellFoundedSet α) (S : QuasiOrderedSet β) :
    Relation.Terminating (costSizeGt C S) ∧
      (∀ p : CostSizeProduct C S, costSizeGe C S p p) ∧
      (∀ {p q r : CostSizeProduct C S},
        costSizeGe C S p q → costSizeGe C S q r → costSizeGe C S p r) ∧
      (∀ {p q r : CostSizeProduct C S},
        costSizeGt C S p q → costSizeGt C S q r → costSizeGt C S p r) ∧
      (∀ {p q : CostSizeProduct C S}, costSizeGt C S p q → costSizeGe C S p q) ∧
      (∀ {p q r : CostSizeProduct C S},
        costSizeGt C S p q → costSizeGe C S q r → costSizeGt C S p r) := by
  let W := costSizeProductExtendedWellFoundedSet C S
  exact ⟨W.gt_terminating, W.ge_refl, W.ge_trans, W.gt_trans, W.ge_of_gt, W.gt_of_gt_of_ge⟩

/-! ### Simple first-order curried types and syntax signatures (`main.tex:713–739`) -/

/-- The set `T_B` of simple first-order curried types `ι₁ ⇒ ⋯ ⇒ ιₘ ⇒ κ` over a sort type `B`,
generated by `T_B ::= B | B ⇒ T_B` (`main.tex:715–725`). -/
inductive SimpleType (B : Type u) : Type u
  /-- Base sort `ι ∈ B`. -/
  | base (s : B) : SimpleType B
  /-- First-order curried function type `ι ⇒ τ` with domain sort `ι ∈ B`. -/
  | arrow (dom : B) (cod : SimpleType B) : SimpleType B
  deriving DecidableEq

namespace SimpleType

variable {B : Type u}

/-- List of argument sorts `[ι₁, …, ιₘ]` of `σ = ι₁ ⇒ ⋯ ⇒ ιₘ ⇒ κ`. -/
abbrev argSorts : SimpleType B → List B
  | .base _ => []
  | .arrow ι τ => ι :: τ.argSorts

theorem argSorts_base (κ : B) : (SimpleType.base κ).argSorts = [] :=
  rfl

theorem argSorts_arrow (ι : B) (τ : SimpleType B) :
    (SimpleType.arrow ι τ).argSorts = ι :: τ.argSorts :=
  rfl

/-- Target output sort `κ` of `σ = ι₁ ⇒ ⋯ ⇒ ιₘ ⇒ κ`. -/
abbrev targetSort : SimpleType B → B
  | .base κ => κ
  | .arrow _ τ => τ.targetSort

theorem targetSort_base (κ : B) : (SimpleType.base κ).targetSort = κ :=
  rfl

@[simp]
theorem targetSort_arrow (ι : B) (τ : SimpleType B) :
    (SimpleType.arrow ι τ).targetSort = τ.targetSort :=
  rfl

/-- Arity (number of curried sort arguments `m`) of `σ = ι₁ ⇒ ⋯ ⇒ ιₘ ⇒ κ`. -/
abbrev arityLen (σ : SimpleType B) : ℕ :=
  σ.argSorts.length

@[simp]
theorem arityLen_base (κ : B) : (SimpleType.base κ).arityLen = 0 :=
  rfl

@[simp]
theorem arityLen_arrow (ι : B) (τ : SimpleType B) :
    (SimpleType.arrow ι τ).arityLen = τ.arityLen + 1 :=
  rfl

/-- Reconstruct `ι₁ ⇒ ⋯ ⇒ ιₘ ⇒ κ` from `[ι₁, …, ιₘ]` and `κ`. -/
@[expose]
def ofArgs : List B → B → SimpleType B
  | [], κ => .base κ
  | ι :: rest, κ => .arrow ι (ofArgs rest κ)

@[simp]
theorem ofArgs_argSorts_targetSort (σ : SimpleType B) :
    ofArgs σ.argSorts σ.targetSort = σ := by
  induction σ with
  | base _ => rfl
  | arrow ι τ ih => simp [ofArgs, ih]

end SimpleType

/-- A syntax signature `(B, F, ar)` assigning a simple type `ar(f) ∈ T_B` to each symbol
`f ∈ F` (`main.tex:727–733`). -/
structure SyntaxSignature (B : Type u) (F : Type v) : Type (max u v) where
  /-- Type assignment `ar : F → T_B`. -/
  arity : F → SimpleType B

/-! ### Pre-terms, typing judgment, and typed terms (`main.tex:741–758`) -/

/-- Untyped applicative pre-terms `𝕋 ::= F | X | (𝕋 𝕋)` over symbols `F` and sort-indexed
disjoint variable sets `V : B → Type w` (`main.tex:741`). -/
inductive PreTerm (B : Type u) (F : Type v) (V : B → Type w) : Type (max u v w)
  /-- Function symbol `f ∈ F`. -/
  | sym (f : F) : PreTerm B F V
  /-- Variable `x ∈ X_ι` of sort `ι`. -/
  | var (ι : B) (x : V ι) : PreTerm B F V
  /-- Curried application `(s t)`. -/
  | app (s t : PreTerm B F V) : PreTerm B F V

namespace PreTerm

variable {B : Type u} {F : Type v} {V : B → Type w}

/-- Typing relation `p : σ` on pre-terms (`main.tex:743–753`). -/
inductive HasType (sig : SyntaxSignature B F) : PreTerm B F V → SimpleType B → Prop
  /-- Rule (i): `f : σ` if `ar(f) = σ`. -/
  | sym (f : F) : HasType sig (.sym f) (sig.arity f)
  /-- Rule (ii): `x : ι` if `x ∈ X_ι`. -/
  | var {ι : B} (x : V ι) : HasType sig (.var ι x) (.base ι)
  /-- Rule (iii): `(s t) : τ` if `s : ι ⇒ τ` and `t : ι`. -/
  | app {ι : B} {τ : SimpleType B} {s t : PreTerm B F V} :
      HasType sig s (.arrow ι τ) → HasType sig t (.base ι) → HasType sig (.app s t) τ

/-- Uniqueness of types for pre-terms under a syntax signature `(B, F, ar)`. -/
theorem HasType.unique {sig : SyntaxSignature B F} {p : PreTerm B F V} {σ₁ σ₂ : SimpleType B}
    (h₁ : p.HasType sig σ₁) (h₂ : p.HasType sig σ₂) :
    σ₁ = σ₂ := by
  induction h₁ generalizing σ₂ with
  | sym _ =>
    cases h₂
    rfl
  | var _ =>
    cases h₂
    rfl
  | app _ _ ihs iht =>
    cases h₂ with
    | app hs₂ _ =>
      have hEq := ihs hs₂
      injection hEq

end PreTerm

/-- Well-typed curried first-order terms `T(F, X)` of type `σ ∈ T_B` (`main.tex:743–758`). -/
inductive Term {B : Type u} {F : Type v}
    (sig : SyntaxSignature B F) (V : B → Type w) : SimpleType B → Type (max u v w)
  /-- Typed symbol `f : ar(f)`. -/
  | sym (f : F) : Term sig V (sig.arity f)
  /-- Typed variable `x : ι` for `x ∈ X_ι`. -/
  | var {ι : B} (x : V ι) : Term sig V (.base ι)
  /-- Left-associative curried application `(s t) : τ` for `s : ι ⇒ τ` and `t : ι`. -/
  | app {ι : B} {τ : SimpleType B}
      (s : Term sig V (.arrow ι τ)) (t : Term sig V (.base ι)) : Term sig V τ

namespace Term

variable {B : Type u} {F : Type v} {V : B → Type w} {sig : SyntaxSignature B F}

/-- Underlying pre-term of a well-typed term. -/
@[expose]
def toPreTerm : ∀ {σ : SimpleType B}, Term sig V σ → PreTerm B F V
  | _, .sym f => .sym f
  | _, .var (ι := ι) x => .var ι x
  | _, .app s t => .app s.toPreTerm t.toPreTerm

@[simp]
theorem toPreTerm_sym (f : F) :
    (Term.sym f : Term sig V _).toPreTerm = .sym f :=
  rfl

@[simp]
theorem toPreTerm_var {ι : B} (x : V ι) :
    (Term.var x : Term sig V (.base ι)).toPreTerm = .var ι x :=
  rfl

@[simp]
theorem toPreTerm_app {ι : B} {τ : SimpleType B}
    (s : Term sig V (.arrow ι τ)) (t : Term sig V (.base ι)) :
    (Term.app s t).toPreTerm = .app s.toPreTerm t.toPreTerm :=
  rfl

/-- Every well-typed `Term sig V σ` satisfies `PreTerm.HasType sig · σ`. -/
theorem toPreTerm_hasType {σ : SimpleType B} (s : Term sig V σ) :
    s.toPreTerm.HasType sig σ := by
  induction s with
  | sym f => exact .sym f
  | var x => exact .var x
  | app _ _ ihs iht => exact .app ihs iht

/-- Reconstruct a `Term sig V σ` from a pre-term carrying `p.HasType sig σ`. -/
@[expose]
noncomputable def ofTypedPreTerm : ∀ (p : PreTerm B F V) {σ : SimpleType B},
    p.HasType sig σ → Term sig V σ
  | .sym f, σ, hp =>
    (show sig.arity f = σ by cases hp; rfl) ▸ .sym f
  | .var ι x, σ, hp =>
    (show SimpleType.base ι = σ by cases hp; rfl) ▸ .var x
  | .app s t, σ, hp =>
    let hex : ∃ ι : B, s.HasType sig (.arrow ι σ) ∧ t.HasType sig (.base ι) := by
      cases hp with
      | app hs ht => exact ⟨_, hs, ht⟩
    .app (ofTypedPreTerm s (Classical.choose_spec hex).1)
      (ofTypedPreTerm t (Classical.choose_spec hex).2)

private theorem toPreTerm_eq_rec {σ₁ σ₂ : SimpleType B} (h : σ₁ = σ₂) (s : Term sig V σ₁) :
    (h ▸ s).toPreTerm = s.toPreTerm := by
  cases h
  rfl

@[simp]
theorem toPreTerm_ofTypedPreTerm (p : PreTerm B F V) {σ : SimpleType B}
    (hp : p.HasType sig σ) :
    (ofTypedPreTerm p hp).toPreTerm = p := by
  induction p generalizing σ with
  | sym _ =>
    rw [ofTypedPreTerm, toPreTerm_eq_rec]
    rfl
  | var _ _ =>
    rw [ofTypedPreTerm, toPreTerm_eq_rec]
    rfl
  | app _ _ ihs iht =>
    rw [ofTypedPreTerm]
    dsimp [toPreTerm]
    rw [ihs, iht]

private theorem ofTypedPreTerm_toPreTerm_aux {σ : SimpleType B} (s : Term sig V σ) :
    ∀ (hp : s.toPreTerm.HasType sig σ), ofTypedPreTerm s.toPreTerm hp = s := by
  induction s with
  | sym _ =>
    intro hp
    dsimp [toPreTerm] at hp ⊢
    rw [ofTypedPreTerm]
  | var _ =>
    intro hp
    dsimp [toPreTerm] at hp ⊢
    rw [ofTypedPreTerm]
  | @app _ τ u v ihu ihv =>
    intro hp
    have haux : ∀ (κ : B) (hu' : u.toPreTerm.HasType sig (.arrow κ τ))
        (hv' : v.toPreTerm.HasType sig (.base κ)),
        Term.app (ofTypedPreTerm u.toPreTerm hu') (ofTypedPreTerm v.toPreTerm hv') =
          Term.app u v := by
      intro κ hu' hv'
      have hty := hu'.unique u.toPreTerm_hasType
      injection hty with hκ _
      subst hκ
      rw [ihu, ihv]
    dsimp [toPreTerm] at hp ⊢
    rw [ofTypedPreTerm]
    exact haux _ _ _

@[simp]
theorem ofTypedPreTerm_toPreTerm {σ : SimpleType B} (s : Term sig V σ) :
    ofTypedPreTerm s.toPreTerm s.toPreTerm_hasType = s :=
  ofTypedPreTerm_toPreTerm_aux s s.toPreTerm_hasType

/-- `Term.toPreTerm` is injective at every fixed type `σ`. -/
theorem toPreTerm_injective {σ : SimpleType B} :
    Function.Injective (toPreTerm (sig := sig) (V := V) (σ := σ)) := by
  intro s₁ s₂ hEq
  have h : ∀ (p₁ p₂ : PreTerm B F V) (hp₁ : p₁.HasType sig σ) (hp₂ : p₂.HasType sig σ),
      p₁ = p₂ → ofTypedPreTerm p₁ hp₁ = ofTypedPreTerm p₂ hp₂ := by
    rintro p _ _ _ rfl
    rfl
  have h12 := h s₁.toPreTerm s₂.toPreTerm s₁.toPreTerm_hasType s₂.toPreTerm_hasType hEq
  rwa [ofTypedPreTerm_toPreTerm, ofTypedPreTerm_toPreTerm] at h12

/-- Canonical equivalence between `Term sig V σ` and pre-terms typing to `σ`
(`main.tex:743–753`). -/
@[expose]
noncomputable def equivTypedPreTerm (σ : SimpleType B) :
    Term sig V σ ≃ { p : PreTerm B F V // p.HasType sig σ } where
  toFun s := ⟨s.toPreTerm, s.toPreTerm_hasType⟩
  invFun p := ofTypedPreTerm p.1 p.2
  left_inv s := ofTypedPreTerm_toPreTerm s
  right_inv p := Subtype.ext (toPreTerm_ofTypedPreTerm p.1 p.2)

@[simp]
theorem equivTypedPreTerm_apply (σ : SimpleType B) (s : Term sig V σ) :
    (equivTypedPreTerm (sig := sig) (V := V) σ s).1 = s.toPreTerm :=
  rfl

@[simp]
theorem equivTypedPreTerm_symm_apply (σ : SimpleType B)
    (p : { p : PreTerm B F V // p.HasType sig σ }) :
    (equivTypedPreTerm (sig := sig) (V := V) σ).symm p = ofTypedPreTerm p.1 p.2 :=
  rfl

/-- Set `vars(s)` of sort-tagged variables occurring in `s` (`main.tex:759–760`). -/
@[expose]
def vars : ∀ {σ : SimpleType B}, Term sig V σ → Set (Σ ι : B, V ι)
  | _, .sym _ => ∅
  | _, .var x => {⟨_, x⟩}
  | _, .app s t => s.vars ∪ t.vars

@[simp]
theorem vars_sym (f : F) : (Term.sym f : Term sig V _).vars = ∅ :=
  rfl

@[simp]
theorem vars_var {ι : B} (x : V ι) : (Term.var x : Term sig V (.base ι)).vars = {⟨ι, x⟩} :=
  rfl

@[simp]
theorem vars_app {ι : B} {τ : SimpleType B}
    (s : Term sig V (.arrow ι τ)) (t : Term sig V (.base ι)) :
    (Term.app s t).vars = s.vars ∪ t.vars :=
  rfl

/-- Every term contains only finitely many variables. -/
theorem vars_finite {σ : SimpleType B} (s : Term sig V σ) : s.vars.Finite := by
  induction s with
  | sym _ => exact Set.finite_empty
  | var _ => exact Set.finite_singleton _
  | app _ _ ihs iht => exact ihs.union iht

/-- A term `s` is ground if `vars(s) = ∅` (`main.tex:762`). -/
@[expose]
def IsGround {σ : SimpleType B} (s : Term sig V σ) : Prop :=
  s.vars = ∅

theorem isGround_iff {σ : SimpleType B} {s : Term sig V σ} :
    s.IsGround ↔ s.vars = ∅ :=
  Iff.rfl

/-- Head function symbol `f ∈ F` of `s` when `s = f s₁ … sₖ`, or `none` when `s` is a variable
(`main.tex:764–767`). -/
@[expose]
def headSymbol? : ∀ {σ : SimpleType B}, Term sig V σ → Option F
  | _, .sym f => some f
  | _, .var _ => none
  | _, .app s _ => s.headSymbol?

@[simp]
theorem headSymbol?_sym (f : F) : (Term.sym f : Term sig V _).headSymbol? = some f :=
  rfl

@[simp]
theorem headSymbol?_var {ι : B} (x : V ι) :
    (Term.var x : Term sig V (.base ι)).headSymbol? = none :=
  rfl

@[simp]
theorem headSymbol?_app {ι : B} {τ : SimpleType B}
    (s : Term sig V (.arrow ι τ)) (t : Term sig V (.base ι)) :
    (Term.app s t).headSymbol? = s.headSymbol? :=
  rfl

/-- Every term of arrow type `ι ⇒ τ` is headed by a function symbol `f ∈ F`. -/
theorem headSymbol?_isSome_of_arrow {ι : B} {τ : SimpleType B}
    (s : Term sig V (.arrow ι τ)) :
    s.headSymbol?.isSome := by
  generalize hσ : SimpleType.arrow ι τ = σ at s
  induction s generalizing ι τ with
  | sym _ => rfl
  | var _ => cases hσ
  | app u _ ihu => exact ihu rfl

/-- Absolute size `|s|` of a term `s` (`main.tex:906–910`): `1` on symbols and variables, and
`|s₁| + |s₂|` on applications `s₁ s₂`. -/
@[expose]
def size : ∀ {σ : SimpleType B}, Term sig V σ → ℕ
  | _, .sym _ => 1
  | _, .var _ => 1
  | _, .app s t => s.size + t.size

@[simp]
theorem size_sym (f : F) : (Term.sym f : Term sig V _).size = 1 :=
  rfl

@[simp]
theorem size_var {ι : B} (x : V ι) : (Term.var x : Term sig V (.base ι)).size = 1 :=
  rfl

@[simp]
theorem size_app {ι : B} {τ : SimpleType B}
    (s : Term sig V (.arrow ι τ)) (t : Term sig V (.base ι)) :
    (Term.app s t).size = s.size + t.size :=
  rfl

/-- Every term has positive absolute size `1 ≤ |s|`. -/
theorem one_le_size {σ : SimpleType B} (s : Term sig V σ) : 1 ≤ s.size := by
  induction s with
  | sym _ => exact le_rfl
  | var _ => exact le_rfl
  | app _ _ ihs _ =>
    dsimp [size]
    omega

end Term

/-! ### Subterms, proper subterms, and substitutions (`main.tex:769–787`) -/

section SubtermsAndSubst

variable {B : Type u} {F : Type v} {V : B → Type w} {sig : SyntaxSignature B F}

/-- Subterm relation `IsSubterm u s` (`s ⊵ u` in `main.tex:769–773`): `u` is a subterm of `s`. -/
inductive IsSubterm :
    ∀ {τ σ : SimpleType B}, Term sig V τ → Term sig V σ → Prop
  /-- Every term is a subterm of itself. -/
  | refl {σ : SimpleType B} (s : Term sig V σ) : IsSubterm s s
  /-- Subterms of the function part `s` are subterms of `s t`. -/
  | app_left {ι : B} {τ ρ : SimpleType B} {u : Term sig V ρ}
      {s : Term sig V (.arrow ι τ)} (t : Term sig V (.base ι)) :
      IsSubterm u s → IsSubterm u (.app s t)
  /-- Subterms of the argument `t` are subterms of `s t`. -/
  | app_right {ι : B} {τ ρ : SimpleType B} {u : Term sig V ρ}
      (s : Term sig V (.arrow ι τ)) {t : Term sig V (.base ι)} :
      IsSubterm u t → IsSubterm u (.app s t)

/-- Transitivity of `IsSubterm`. -/
theorem IsSubterm.trans {ρ τ σ : SimpleType B}
    {u : Term sig V ρ} {v : Term sig V τ} {w : Term sig V σ}
    (h₁ : IsSubterm u v) (h₂ : IsSubterm v w) :
    IsSubterm u w := by
  induction h₂ with
  | refl => exact h₁
  | app_left t _ ih => exact .app_left t (ih h₁)
  | app_right s _ ih => exact .app_right s (ih h₁)

/-- Every subterm has absolute size at most that of the enclosing term. -/
theorem IsSubterm.size_le {τ σ : SimpleType B} {u : Term sig V τ} {s : Term sig V σ}
    (h : IsSubterm u s) :
    u.size ≤ s.size := by
  induction h with
  | refl => exact le_rfl
  | app_left t _ ih =>
    dsimp [Term.size]
    omega
  | app_right s _ ih =>
    dsimp [Term.size]
    omega

/-- Proper subterm relation `IsProperSubterm u s` (`s ⊳ u` in `main.tex:775–776`): `u` occurs
inside the left or right child of an application in `s`. -/
inductive IsProperSubterm :
    ∀ {τ σ : SimpleType B}, Term sig V τ → Term sig V σ → Prop
  /-- Any subterm of `s` is a proper subterm of `s t`. -/
  | app_left {ι : B} {τ ρ : SimpleType B} {u : Term sig V ρ}
      {s : Term sig V (.arrow ι τ)} (t : Term sig V (.base ι)) :
      IsSubterm u s → IsProperSubterm u (.app s t)
  /-- Any subterm of `t` is a proper subterm of `s t`. -/
  | app_right {ι : B} {τ ρ : SimpleType B} {u : Term sig V ρ}
      (s : Term sig V (.arrow ι τ)) {t : Term sig V (.base ι)} :
      IsSubterm u t → IsProperSubterm u (.app s t)

/-- Every proper subterm is a subterm. -/
theorem IsProperSubterm.isSubterm {τ σ : SimpleType B} {u : Term sig V τ} {s : Term sig V σ}
    (h : IsProperSubterm u s) :
    IsSubterm u s := by
  cases h with
  | app_left t hs => exact .app_left t hs
  | app_right s ht => exact .app_right s ht

/-- A subterm of a proper subterm is a proper subterm. -/
theorem IsSubterm.trans_proper {ρ τ σ : SimpleType B}
    {u : Term sig V ρ} {v : Term sig V τ} {w : Term sig V σ}
    (h₁ : IsSubterm u v) (h₂ : IsProperSubterm v w) :
    IsProperSubterm u w := by
  cases h₂ with
  | app_left t hv => exact .app_left t (h₁.trans hv)
  | app_right s hv => exact .app_right s (h₁.trans hv)

/-- Every proper subterm has strictly smaller absolute size `|u| < |s|`. -/
theorem IsProperSubterm.size_lt {τ σ : SimpleType B} {u : Term sig V τ} {s : Term sig V σ}
    (h : IsProperSubterm u s) :
    u.size < s.size := by
  cases h with
  | app_left t hs =>
    have h₁ := hs.size_le
    have h₂ := t.one_le_size
    dsimp [Term.size]
    omega
  | app_right s ht =>
    have h₁ := ht.size_le
    have h₂ := s.one_le_size
    dsimp [Term.size]
    omega

/-- At any common type `σ`, `IsProperSubterm u s` holds if and only if `IsSubterm u s` and
`u ≠ s` (`main.tex:775–776`). -/
theorem isProperSubterm_iff_isSubterm_and_ne {σ : SimpleType B} {u s : Term sig V σ} :
    IsProperSubterm u s ↔ IsSubterm u s ∧ u ≠ s := by
  refine ⟨fun h ↦ ⟨h.isSubterm, fun hEq ↦ (hEq ▸ h.size_lt).false⟩, fun ⟨hsub, hne⟩ ↦ ?_⟩
  cases hsub with
  | refl => exact False.elim (hne rfl)
  | app_left t hs => exact .app_left t hs
  | app_right s' ht => exact .app_right s' ht

/-- If `⟨ι, x⟩ ∈ s.vars`, then `.var x` is a subterm of `s`. -/
theorem isSubterm_var_of_mem_vars {σ : SimpleType B} {s : Term sig V σ} {ι : B} {x : V ι}
    (hx : (⟨ι, x⟩ : Σ κ, V κ) ∈ s.vars) :
    IsSubterm (.var x) s := by
  induction s with
  | sym _ => cases hx
  | var y =>
    simp only [Term.vars, Set.mem_singleton_iff] at hx
    cases hx
    exact .refl (.var x)
  | app u v ihu ihv =>
    rcases hx with hu | hv
    · exact .app_left v (ihu hu)
    · exact .app_right u (ihv hv)

/-- If `s` has a head function symbol `f ∈ F`, then every variable `x ∈ vars(s)` occurs as a
proper subterm of `s`. -/
theorem isProperSubterm_var_of_headSymbol_isSome {σ : SimpleType B} {s : Term sig V σ}
    (hhead : s.headSymbol?.isSome) {ι : B} {x : V ι}
    (hx : (⟨ι, x⟩ : Σ κ, V κ) ∈ s.vars) :
    IsProperSubterm (.var x) s := by
  cases s with
  | sym _ => cases hx
  | var _ => simp [Term.headSymbol?] at hhead
  | app u v =>
    rcases hx with hu | hv
    · exact .app_left v (isSubterm_var_of_mem_vars hu)
    · exact .app_right u (isSubterm_var_of_mem_vars hv)

/-- A type-preserving substitution `γ` from variables to terms with finite domain
`dom(γ) = {x ∈ X | γ(x) ≠ x}` (`main.tex:778–779`). -/
@[ext]
structure Subst (sig : SyntaxSignature B F) (V : B → Type w) : Type (max u v w) where
  /-- Variable-to-term mapping preserving sorts. -/
  toFun : ∀ {ι : B}, V ι → Term sig V (.base ι)
  /-- Finiteness of `dom(γ) = {x ∈ X | γ(x) ≠ x}`. -/
  finite_dom : { v : Σ ι : B, V ι | toFun v.2 ≠ .var v.2 }.Finite

namespace Subst

/-- Domain `dom(γ) = {x ∈ X | γ(x) ≠ x}` of a substitution `γ` (`main.tex:779`). -/
@[expose]
def dom (γ : Subst sig V) : Set (Σ ι : B, V ι) :=
  { v | γ.toFun v.2 ≠ .var v.2 }

@[simp]
theorem mem_dom_iff {γ : Subst sig V} {v : Σ ι : B, V ι} :
    v ∈ γ.dom ↔ γ.toFun v.2 ≠ .var v.2 :=
  Iff.rfl

/-- Identity substitution `x ↦ x`. -/
@[expose]
def id : Subst sig V where
  toFun x := .var x
  finite_dom := by simp

@[simp]
theorem id_toFun {ι : B} (x : V ι) :
    (id (sig := sig) (V := V)).toFun x = .var x :=
  rfl

/-- Restrict a substitution `γ` (or arbitrary map `g`) to a finite variable set `S`, sending
variables outside `S` to themselves. -/
noncomputable def ofFiniteMap (S : Set (Σ ι : B, V ι)) (hS : S.Finite)
    (g : ∀ {ι : B}, V ι → Term sig V (.base ι)) :
    Subst sig V where
  toFun {ι} x :=
    by
      classical
      exact if (⟨ι, x⟩ : Σ κ, V κ) ∈ S then g x else .var x
  finite_dom := by
    refine hS.subset fun ⟨ι, x⟩ hx ↦ ?_
    dsimp at hx
    by_contra hnot
    simp [hnot] at hx

@[simp]
theorem ofFiniteMap_apply_mem (S : Set (Σ ι : B, V ι)) (hS : S.Finite)
    (g : ∀ {ι : B}, V ι → Term sig V (.base ι)) {ι : B} {x : V ι}
    (hx : (⟨ι, x⟩ : Σ κ, V κ) ∈ S) :
    (ofFiniteMap S hS g).toFun x = g x := by
  simp [ofFiniteMap, hx]

@[simp]
theorem ofFiniteMap_apply_notMem (S : Set (Σ ι : B, V ι)) (hS : S.Finite)
    (g : ∀ {ι : B}, V ι → Term sig V (.base ι)) {ι : B} {x : V ι}
    (hx : (⟨ι, x⟩ : Σ κ, V κ) ∉ S) :
    (ofFiniteMap S hS g).toFun x = .var x := by
  simp [ofFiniteMap, hx]

end Subst

/-- Homomorphic extension `sγ` of a substitution `γ` to terms (`main.tex:781–786`). -/
@[expose]
def Term.subst (γ : Subst sig V) : ∀ {σ : SimpleType B}, Term sig V σ → Term sig V σ
  | _, .sym f => .sym f
  | _, .var x => γ.toFun x
  | _, .app s t => .app (s.subst γ) (t.subst γ)

@[simp]
theorem Term.subst_sym (γ : Subst sig V) (f : F) :
    (Term.sym f : Term sig V _).subst γ = .sym f :=
  rfl

@[simp]
theorem Term.subst_var (γ : Subst sig V) {ι : B} (x : V ι) :
    (Term.var x : Term sig V (.base ι)).subst γ = γ.toFun x :=
  rfl

@[simp]
theorem Term.subst_app (γ : Subst sig V) {ι : B} {τ : SimpleType B}
    (s : Term sig V (.arrow ι τ)) (t : Term sig V (.base ι)) :
    (Term.app s t).subst γ = .app (s.subst γ) (t.subst γ) :=
  rfl

@[simp]
theorem Term.subst_id {σ : SimpleType B} (s : Term sig V σ) :
    s.subst Subst.id = s := by
  induction s with
  | sym _ => rfl
  | var _ => rfl
  | app _ _ ihs iht => simp [Term.subst, ihs, iht]

/-- `s.subst γ` depends only on the action of `γ` on `s.vars`. -/
theorem Term.subst_congr {σ : SimpleType B} (s : Term sig V σ) {γ₁ γ₂ : Subst sig V}
    (h : ∀ {ι : B} (x : V ι), (⟨ι, x⟩ : Σ κ, V κ) ∈ s.vars → γ₁.toFun x = γ₂.toFun x) :
    s.subst γ₁ = s.subst γ₂ := by
  induction s with
  | sym _ => rfl
  | var x => exact h x (Set.mem_singleton _)
  | app u v ihu ihv =>
    simp [Term.subst, ihu fun x hx ↦ h x (Or.inl hx), ihv fun x hx ↦ h x (Or.inr hx)]

/-- Variables of `s.subst γ` lie in `⋃ v ∈ s.vars, (γ v).vars`. -/
theorem Term.vars_subst_subset {σ : SimpleType B} (s : Term sig V σ) (γ : Subst sig V) :
    (s.subst γ).vars ⊆ ⋃ v ∈ s.vars, (γ.toFun v.2).vars := by
  induction s with
  | sym _ => simp [Term.subst, Term.vars]
  | var x =>
    intro w hw
    exact Set.mem_iUnion₂.mpr ⟨⟨_, x⟩, Set.mem_singleton _, hw⟩
  | app u v ihu ihv =>
    intro w hw
    rcases hw with hu | hv
    · obtain ⟨z, hz, hwz⟩ := Set.mem_iUnion₂.mp (ihu hu)
      exact Set.mem_iUnion₂.mpr ⟨z, Or.inl hz, hwz⟩
    · obtain ⟨z, hz, hwz⟩ := Set.mem_iUnion₂.mp (ihv hv)
      exact Set.mem_iUnion₂.mpr ⟨z, Or.inr hz, hwz⟩

/-- Subterms are preserved under substitution. -/
theorem IsSubterm.subst {τ σ : SimpleType B} {u : Term sig V τ} {s : Term sig V σ}
    (h : IsSubterm u s) (γ : Subst sig V) :
    IsSubterm (u.subst γ) (s.subst γ) := by
  induction h with
  | refl => exact .refl _
  | app_left t _ ih => exact .app_left (t.subst γ) ih
  | app_right s' _ ih => exact .app_right (s'.subst γ) ih

/-- Proper subterms are preserved under substitution. -/
theorem IsProperSubterm.subst {τ σ : SimpleType B} {u : Term sig V τ} {s : Term sig V σ}
    (h : IsProperSubterm u s) (γ : Subst sig V) :
    IsProperSubterm (u.subst γ) (s.subst γ) := by
  cases h with
  | app_left t hs => exact .app_left (t.subst γ) (hs.subst γ)
  | app_right s' ht => exact .app_right (s'.subst γ) (ht.subst γ)

end SubtermsAndSubst

/-! ### Rewrite rules, TRSs, full & innermost rewriting, and basic terms (`main.tex:788–886`) -/

section Rewriting

variable {B : Type u} {F : Type v} {V : B → Type w} {sig : SyntaxSignature B F}

/-- A family of type-preserving term relations `→` is monotonic if application preserves `→`
in both the function and argument positions (`main.tex:788–792`). -/
@[expose]
def IsMonotonicRel
    (Rel : ∀ {σ : SimpleType B}, Term sig V σ → Term sig V σ → Prop) : Prop :=
  (∀ {ι : B} {τ : SimpleType B} {s s' : Term sig V (.arrow ι τ)} (t : Term sig V (.base ι)),
    Rel s s' → Rel (.app s t) (.app s' t)) ∧
  (∀ {ι : B} {τ : SimpleType B} (s : Term sig V (.arrow ι τ)) {t t' : Term sig V (.base ι)},
    Rel t t' → Rel (.app s t) (.app s t'))

theorem isMonotonicRel_iff
    {Rel : ∀ {σ : SimpleType B}, Term sig V σ → Term sig V σ → Prop} :
    IsMonotonicRel @Rel ↔
      (∀ {ι : B} {τ : SimpleType B} {s s' : Term sig V (.arrow ι τ)} (t : Term sig V (.base ι)),
        Rel s s' → Rel (.app s t) (.app s' t)) ∧
      (∀ {ι : B} {τ : SimpleType B} (s : Term sig V (.arrow ι τ)) {t t' : Term sig V (.base ι)},
        Rel t t' → Rel (.app s t) (.app s t')) :=
  Iff.rfl

theorem IsMonotonicRel.app_left
    {Rel : ∀ {σ : SimpleType B}, Term sig V σ → Term sig V σ → Prop}
    (hmono : IsMonotonicRel @Rel) {ι : B} {τ : SimpleType B}
    {s s' : Term sig V (.arrow ι τ)} (t : Term sig V (.base ι)) (h : Rel s s') :
    Rel (.app s t) (.app s' t) :=
  hmono.1 t h

theorem IsMonotonicRel.app_right
    {Rel : ∀ {σ : SimpleType B}, Term sig V σ → Term sig V σ → Prop}
    (hmono : IsMonotonicRel @Rel) {ι : B} {τ : SimpleType B}
    (s : Term sig V (.arrow ι τ)) {t t' : Term sig V (.base ι)} (h : Rel t t') :
    Rel (.app s t) (.app s t') :=
  hmono.2 s h

/-- A rewrite rule `ℓ → r` (`main.tex:794–798`): a pair of terms of the same type `ty` such
that `ℓ` has a head symbol `headSym ∈ F` (`ℓ = f ℓ₁ … ℓₖ`) and `vars(r) ⊆ vars(ℓ)`. -/
structure RewriteRule (sig : SyntaxSignature B F) (V : B → Type w) : Type (max u v w) where
  /-- Common simple type of `lhs` and `rhs`. -/
  ty : SimpleType B
  /-- Left-hand side `ℓ = f ℓ₁ … ℓₖ`. -/
  lhs : Term sig V ty
  /-- Right-hand side `r`. -/
  rhs : Term sig V ty
  /-- Defined head symbol `f ∈ F` of `ℓ`. -/
  headSym : F
  /-- Proof that `headSym` is the head symbol of `lhs`. -/
  lhs_head : lhs.headSymbol? = some headSym
  /-- Variable containment `vars(r) ⊆ vars(ℓ)`. -/
  vars_rhs_subset : rhs.vars ⊆ lhs.vars

/-- A term rewriting system (TRS) `R` is a set of rewrite rules (`main.tex:799–800`). -/
abbrev TRS (sig : SyntaxSignature B F) (V : B → Type w) : Type (max u v w) :=
  Set (RewriteRule sig V)

/-- Full rewrite relation `→_R` (`main.tex:801–805`): the smallest monotonic relation on terms
containing `ℓγ →_R rγ` for all rules `ℓ → r ∈ R` and substitutions `γ`. -/
inductive FullStep (R : TRS sig V) :
    ∀ {σ : SimpleType B}, Term sig V σ → Term sig V σ → Prop
  /-- Root contraction `ℓγ →_R rγ` for `ℓ → r ∈ R`. -/
  | root (ρ : RewriteRule sig V) (hρ : ρ ∈ R) (γ : Subst sig V) :
      FullStep R (ρ.lhs.subst γ) (ρ.rhs.subst γ)
  /-- Left application congruence `s →_R s' ⟹ s t →_R s' t`. -/
  | app_left {ι : B} {τ : SimpleType B}
      {s s' : Term sig V (.arrow ι τ)} (t : Term sig V (.base ι)) :
      FullStep R s s' → FullStep R (.app s t) (.app s' t)
  /-- Right application congruence `t →_R t' ⟹ s t →_R s t'`. -/
  | app_right {ι : B} {τ : SimpleType B}
      (s : Term sig V (.arrow ι τ)) {t t' : Term sig V (.base ι)} :
      FullStep R t t' → FullStep R (.app s t) (.app s t')

/-- `FullStep R` is monotonic (`main.tex:801–805`). -/
theorem fullStep_isMonotonicRel (R : TRS sig V) :
    IsMonotonicRel (fun {σ} ↦ FullStep R (σ := σ)) := by
  refine ⟨?_, ?_⟩
  · intro _ _ _ _ t h
    exact .app_left t h
  · intro _ _ s _ _ h
    exact .app_right s h

/-- Minimality of `FullStep R`: any monotonic relation closed under rule instances contains
`FullStep R`. -/
theorem fullStep_minimal {R : TRS sig V}
    {Rel : ∀ {σ : SimpleType B}, Term sig V σ → Term sig V σ → Prop}
    (hmono : IsMonotonicRel @Rel)
    (hroot : ∀ (ρ : RewriteRule sig V), ρ ∈ R → ∀ γ : Subst sig V,
      Rel (ρ.lhs.subst γ) (ρ.rhs.subst γ))
    {σ : SimpleType B} {s t : Term sig V σ} (h : FullStep R s t) :
    Rel s t := by
  induction h with
  | root ρ hρ γ => exact hroot ρ hρ γ
  | app_left t _ ih => exact hmono.1 t ih
  | app_right s _ ih => exact hmono.2 s ih

/-- A term `s` is a redex of `R` if `s = ℓγ` for some rule `ℓ → r ∈ R` and substitution `γ`
(`main.tex:806`). -/
@[expose]
def IsRedex (R : TRS sig V) {σ : SimpleType B} (s : Term sig V σ) : Prop :=
  ∃ ρ ∈ R, ∃ (h : ρ.ty = σ) (γ : Subst sig V), h ▸ (ρ.lhs.subst γ) = s

/-- A term `s` is in `R`-normal form if none of its subterms is a redex (`main.tex:807–808`). -/
@[expose]
def IsNormalForm (R : TRS sig V) {σ : SimpleType B} (s : Term sig V σ) : Prop :=
  ∀ {τ : SimpleType B} (u : Term sig V τ), IsSubterm u s → ¬ IsRedex R u

/-- Every subterm of a normal-form term is in normal form. -/
theorem IsNormalForm.of_isSubterm {R : TRS sig V} {τ σ : SimpleType B}
    {u : Term sig V τ} {s : Term sig V σ}
    (h : IsNormalForm R s) (hsub : IsSubterm u s) :
    IsNormalForm R u :=
  fun w hw ↦ h w (hw.trans hsub)

/-- A term `s` is in `R`-normal form (`IsNormalForm R s`) if and only if it has no outgoing
`FullStep R` step (`Relation.Normal (FullStep R) s`). -/
theorem isNormalForm_iff_normal_fullStep {R : TRS sig V} {σ : SimpleType B}
    (s : Term sig V σ) :
    IsNormalForm R s ↔ Relation.Normal (FullStep R) s := by
  refine ⟨?_, fun hnorm ↦ ?_⟩
  · rintro hnf ⟨t, hstep⟩
    induction hstep with
    | root ρ hρ γ =>
      exact hnf (ρ.lhs.subst γ) (.refl _) ⟨ρ, hρ, rfl, γ, rfl⟩
    | app_left v _ ih =>
      exact ih (hnf.of_isSubterm (.app_left v (.refl _)))
    | app_right u _ ih =>
      exact ih (hnf.of_isSubterm (.app_right u (.refl _)))
  · intro τ u hsub
    induction hsub with
    | refl =>
      rintro ⟨⟨ty, lhs, rhs, headSym, lhs_head, vars_sub⟩, hρ, rfl, γ, rfl⟩
      exact hnorm ⟨rhs.subst γ, .root ⟨ty, lhs, rhs, headSym, lhs_head, vars_sub⟩ hρ γ⟩
    | app_left v _ ih =>
      exact fun hred ↦ ih (fun ⟨w, hw⟩ ↦ hnorm ⟨.app w v, .app_left v hw⟩) hred
    | app_right u' _ ih =>
      exact fun hred ↦ ih (fun ⟨w, hw⟩ ↦ hnorm ⟨.app u' w, .app_right u' hw⟩) hred

/-- Set `R_f` of rules in `R` defining `f ∈ F` (`main.tex:811–812`). -/
@[expose]
def rulesDefining (R : TRS sig V) (f : F) : Set (RewriteRule sig V) :=
  { ρ ∈ R | ρ.headSym = f }

/-- A symbol `f ∈ F` is a defined symbol (`f ∈ D`) if `R_f ≠ ∅` (`main.tex:813–815`). -/
@[expose]
def IsDefinedSymbol (R : TRS sig V) (f : F) : Prop :=
  (rulesDefining R f).Nonempty

/-- A symbol `f ∈ F` is a constructor (`f ∈ C`) if `R_f = ∅` (`main.tex:815–816`). -/
@[expose]
def IsConstructor (R : TRS sig V) (f : F) : Prop :=
  rulesDefining R f = ∅

/-- Characterization of `IsConstructor`: `f` is a constructor of `R` iff no rule in `R` has
`headSym = f`. -/
theorem isConstructor_iff {R : TRS sig V} {f : F} :
    IsConstructor R f ↔ ∀ ρ ∈ R, ρ.headSym ≠ f := by
  rw [IsConstructor, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h ρ hρ hEq ↦ h ρ ⟨hρ, hEq⟩, fun h ρ ⟨hρ, hEq⟩ ↦ h ρ hρ hEq⟩

/-- A defined symbol is never a constructor. -/
theorem not_isConstructor_of_isDefinedSymbol {R : TRS sig V} {f : F}
    (hf : IsDefinedSymbol R f) :
    ¬ IsConstructor R f := by
  obtain ⟨ρ, hρ, hEq⟩ := hf
  rw [isConstructor_iff]
  exact fun h ↦ h ρ hρ hEq

/-- Set `D` of defined symbols of `R`. -/
@[expose]
def definedSymbols (R : TRS sig V) : Set F :=
  { f | IsDefinedSymbol R f }

@[simp]
theorem mem_definedSymbols_iff {R : TRS sig V} {f : F} :
    f ∈ definedSymbols R ↔ IsDefinedSymbol R f :=
  Iff.rfl

/-- Set `C` of constructors of `R`. -/
@[expose]
def constructors (R : TRS sig V) : Set F :=
  { f | IsConstructor R f }

@[simp]
theorem mem_constructors_iff {R : TRS sig V} {f : F} :
    f ∈ constructors R ↔ IsConstructor R f :=
  Iff.rfl

/-- Partition `F = D ⊎ C` of the signature into defined symbols and constructors
(`main.tex:817–818`, `1951–1952`). -/
theorem definedSymbols_union_constructors (R : TRS sig V) :
    definedSymbols R ∪ constructors R = Set.univ ∧
      Disjoint (definedSymbols R) (constructors R) := by
  refine ⟨Set.eq_univ_of_forall fun f ↦ ?_, Set.disjoint_left.mpr fun f hdf hcf ↦ ?_⟩
  · by_cases h : (rulesDefining R f).Nonempty
    · exact Or.inl h
    · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp h)
  · obtain ⟨ρ, hρ⟩ := hdf
    change rulesDefining R f = ∅ at hcf
    rw [hcf] at hρ
    exact hρ

/-- Auxiliary predicate for curried constructor application spines `c d₁ … dₖ` where `c ∈ C`
and every argument `dᵢ` (of base sort) is a constructor data term. -/
inductive IsConstructorSpine (R : TRS sig V) :
    ∀ {σ : SimpleType B}, Term sig V σ → Prop
  /-- A constructor symbol `c ∈ C`. -/
  | sym {c : F} (hc : IsConstructor R c) : IsConstructorSpine R (.sym c)
  /-- Application of a constructor spine to a base-sort constructor data term. -/
  | app {ι : B} {τ : SimpleType B}
      {s : Term sig V (.arrow ι τ)} {d : Term sig V (.base ι)} :
      IsConstructorSpine R s → IsConstructorSpine R d → IsConstructorSpine R (.app s d)

/-- Auxiliary predicate for curried basic-term application spines `f d₁ … dₘ` where `f ∈ D` is
a defined symbol and every argument `dᵢ` is a data term. -/
inductive IsDefinedSpine (R : TRS sig V) :
    ∀ {σ : SimpleType B}, Term sig V σ → Prop
  /-- A defined symbol `f ∈ D`. -/
  | sym {f : F} (hf : IsDefinedSymbol R f) : IsDefinedSpine R (.sym f)
  /-- Application of a defined-symbol spine to a base-sort data term. -/
  | app {ι : B} {τ : SimpleType B}
      {s : Term sig V (.arrow ι τ)} {d : Term sig V (.base ι)} :
      IsDefinedSpine R s → IsConstructorSpine R d → IsDefinedSpine R (.app s d)

/-- A data term (`main.tex:819–822`): a base-sort term `c d₁ … dₖ` built solely from
constructors `c ∈ C`. -/
@[expose]
def IsDataTerm (R : TRS sig V) {ι : B} (d : Term sig V (.base ι)) : Prop :=
  IsConstructorSpine R d

/-- A basic term (`main.tex:823–828`, `T_b(F)`): a term of sort `ι ∈ B` of the form
`f d₁ … dₘ` where `f ∈ D` is a defined symbol and `d₁, …, dₘ` are data terms. -/
@[expose]
def IsBasicTerm (R : TRS sig V) {ι : B} (s : Term sig V (.base ι)) : Prop :=
  IsDefinedSpine R s

/-- Head symbol of any `Term.subst γ` preserves `headSymbol?` whenever `s` already has a head
symbol. -/
theorem headSymbol?_subst_of_eq_some {σ : SimpleType B} {s : Term sig V σ} {f : F}
    (hs : s.headSymbol? = some f) (γ : Subst sig V) :
    (s.subst γ).headSymbol? = some f := by
  induction s with
  | sym g =>
    simpa [Term.subst, Term.headSymbol?] using hs
  | var _ => simp [Term.headSymbol?] at hs
  | app u _ ih => exact ih hs

/-- Every constructor spine has a constructor as its head symbol. -/
theorem IsConstructorSpine.exists_head_constructor {R : TRS sig V} {σ : SimpleType B}
    {s : Term sig V σ} (hs : IsConstructorSpine R s) :
    ∃ c : F, IsConstructor R c ∧ s.headSymbol? = some c := by
  induction hs with
  | @sym c hc => exact ⟨c, hc, rfl⟩
  | app _ _ ih => exact ih

/-- Every subterm of a constructor spine is a constructor spine. -/
theorem IsConstructorSpine.of_isSubterm {R : TRS sig V} {τ σ : SimpleType B}
    {u : Term sig V τ} {s : Term sig V σ}
    (hs : IsConstructorSpine R s) (hsub : IsSubterm u s) :
    IsConstructorSpine R u := by
  induction hsub with
  | refl => exact hs
  | app_left _ _ ih =>
    cases hs with
    | app hs₁ _ => exact ih hs₁
  | app_right _ _ ih =>
    cases hs with
    | app _ hd => exact ih hd

/-- Every constructor spine (and in particular every data term) is ground (`vars = ∅`). -/
theorem IsConstructorSpine.isGround {R : TRS sig V} {σ : SimpleType B}
    {s : Term sig V σ} (hs : IsConstructorSpine R s) :
    s.IsGround := by
  induction hs with
  | sym _ => rfl
  | app _ _ ih₁ ih₂ =>
    dsimp [Term.IsGround, Term.vars] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂, Set.empty_union]

/-- Every basic spine (and in particular every basic term) is ground (`vars = ∅`). -/
theorem IsDefinedSpine.isGround {R : TRS sig V} {σ : SimpleType B}
    {s : Term sig V σ} (hs : IsDefinedSpine R s) :
    s.IsGround := by
  induction hs with
  | sym _ => rfl
  | app _ hd ih =>
    have hd_g := hd.isGround
    dsimp [Term.IsGround, Term.vars] at ih hd_g ⊢
    rw [ih, hd_g, Set.empty_union]

/-- Every constructor spine (and in particular every data term) is in `R`-normal form. -/
theorem IsConstructorSpine.isNormalForm {R : TRS sig V} {σ : SimpleType B}
    {s : Term sig V σ} (hs : IsConstructorSpine R s) :
    IsNormalForm R s := by
  intro τ u hsub ⟨ρ, hρ, hty, γ, hEq⟩
  subst hty
  subst hEq
  have hu : IsConstructorSpine R (ρ.lhs.subst γ) := hs.of_isSubterm hsub
  obtain ⟨c, hc, hhead⟩ := hu.exists_head_constructor
  have hhead' := headSymbol?_subst_of_eq_some ρ.lhs_head γ
  rw [hhead'] at hhead
  injection hhead with hEqc
  subst hEqc
  have hmem : ρ ∈ rulesDefining R ρ.headSym := ⟨hρ, rfl⟩
  rw [IsConstructor] at hc
  rw [hc] at hmem
  exact hmem

/-- Innermost rewrite relation `→_R^i` (`main.tex:873–882`): only redexes whose proper subterms
are all in `R`-normal form may be contracted. -/
inductive InnermostStep (R : TRS sig V) :
    ∀ {σ : SimpleType B}, Term sig V σ → Term sig V σ → Prop
  /-- Rule (i): `ℓγ →_R^i rγ` if `ℓ → r ∈ R` and all proper subterms of `ℓγ` are in normal
  form. -/
  | root (ρ : RewriteRule sig V) (hρ : ρ ∈ R) (γ : Subst sig V)
      (hnf : ∀ {τ : SimpleType B} (u : Term sig V τ),
        IsProperSubterm u (ρ.lhs.subst γ) → IsNormalForm R u) :
      InnermostStep R (ρ.lhs.subst γ) (ρ.rhs.subst γ)
  /-- Rule (ii): `s t →_R^i s' t` if `s →_R^i s'`. -/
  | app_left {ι : B} {τ : SimpleType B}
      {s s' : Term sig V (.arrow ι τ)} (t : Term sig V (.base ι)) :
      InnermostStep R s s' → InnermostStep R (.app s t) (.app s' t)
  /-- Rule (iii): `s t →_R^i s t'` if `t →_R^i t'`. -/
  | app_right {ι : B} {τ : SimpleType B}
      (s : Term sig V (.arrow ι τ)) {t t' : Term sig V (.base ι)} :
      InnermostStep R t t' → InnermostStep R (.app s t) (.app s t')

/-- Every innermost rewrite step is a full rewrite step (`→_R^i ⊆ →_R`). -/
theorem InnermostStep.toFullStep {R : TRS sig V} {σ : SimpleType B}
    {s t : Term sig V σ} (h : InnermostStep R s t) :
    FullStep R s t := by
  induction h with
  | root ρ hρ γ _ => exact .root ρ hρ γ
  | app_left t _ ih => exact .app_left t ih
  | app_right s _ ih => exact .app_right s ih

/-- Every non-normal-form term admits an innermost rewrite step (by selecting a minimal redex
subterm). -/
theorem exists_innermostStep_of_not_isNormalForm {R : TRS sig V} {σ : SimpleType B}
    (s : Term sig V σ) (h : ¬ IsNormalForm R s) :
    ∃ t : Term sig V σ, InnermostStep R s t := by
  induction s with
  | sym f =>
    -- Every proper subterm of `.sym f` is vacuous, so `.sym f` itself must be a redex
    have hred : IsRedex R (.sym f) := by
      by_contra hnot
      apply h
      intro τ u hsub
      cases hsub with
      | refl => exact hnot
    obtain ⟨⟨ty, lhs, rhs, headSym, lhs_head, vars_sub⟩, hρ, hty, γ, hEq⟩ := hred
    dsimp at hty hEq
    subst hty
    have hEq' : lhs.subst γ = .sym f := by
      simpa using hEq
    rw [← hEq']
    refine ⟨rhs.subst γ,
      .root ⟨sig.arity f, lhs, rhs, headSym, lhs_head, vars_sub⟩ hρ γ fun u hu ↦ ?_⟩
    dsimp at hu
    rw [hEq'] at hu
    cases hu
  | var x =>
    exfalso
    apply h
    intro τ u hsub ⟨⟨ty, lhs, rhs, headSym, lhs_head, _⟩, _, hty, γ, hEq⟩
    cases hsub with
    | refl =>
      dsimp at hty hEq
      subst hty
      have hEq' : lhs.subst γ = .var x := by
        simpa using hEq
      have hhead := headSymbol?_subst_of_eq_some lhs_head γ
      rw [hEq'] at hhead
      simp [Term.headSymbol?] at hhead
  | app u v ihu ihv =>
    by_cases hu : IsNormalForm R u
    · by_cases hv : IsNormalForm R v
      · have hred : IsRedex R (.app u v) := by
          by_contra hnot
          apply h
          intro τ w hsub
          cases hsub with
          | refl => exact hnot
          | app_left _ hsub' => exact hu w hsub'
          | app_right _ hsub' => exact hv w hsub'
        obtain ⟨⟨ty, lhs, rhs, headSym, lhs_head, vars_sub⟩, hρ, hty, γ, hEq⟩ := hred
        dsimp at hty hEq
        subst hty
        have hEq' : lhs.subst γ = .app u v := by
          simpa using hEq
        rw [← hEq']
        refine ⟨rhs.subst γ,
          .root ⟨_, lhs, rhs, headSym, lhs_head, vars_sub⟩ hρ γ fun w hw ↦ ?_⟩
        dsimp at hw
        rw [hEq'] at hw
        cases hw with
        | app_left _ hw' => exact hu.of_isSubterm hw'
        | app_right _ hw' => exact hv.of_isSubterm hw'
      · obtain ⟨v', hv'⟩ := ihv hv
        exact ⟨.app u v', .app_right u hv'⟩
    · obtain ⟨u', hu'⟩ := ihu hu
      exact ⟨.app u' v, .app_left v hu'⟩

/-- Normal forms of `InnermostStep R` coincide with `IsNormalForm R` and `FullStep R` normal
forms. -/
theorem normal_innermostStep_iff_isNormalForm {R : TRS sig V} {σ : SimpleType B}
    (s : Term sig V σ) :
    Relation.Normal (InnermostStep R) s ↔ IsNormalForm R s := by
  refine ⟨fun hnorm ↦ ?_, fun hnf ⟨t, hstep⟩ ↦
    (isNormalForm_iff_normal_fullStep s).mp hnf ⟨t, hstep.toFullStep⟩⟩
  by_contra hnot
  obtain ⟨t, ht⟩ := exists_innermostStep_of_not_isNormalForm s hnot
  exact hnorm ⟨t, ht⟩

/-! ### Derivation height and the four complexity functions (`main.tex:889–926`) -/

/-- Sigma-bundled well-typed term `T(F, X) = ⨆_{σ ∈ T_B} Term sig V σ`. -/
abbrev PackedTerm (sig : SyntaxSignature B F) (V : B → Type w) : Type (max u v w) :=
  Σ σ : SimpleType B, Term sig V σ

/-- Absolute size `|s|` on `PackedTerm sig V`. -/
@[expose]
def PackedTerm.size (p : PackedTerm sig V) : ℕ :=
  p.2.size

/-- Lift a type-preserving step relation on `Term sig V` to `PackedTerm sig V`. -/
inductive PackedStep
    (step : ∀ {σ : SimpleType B}, Term sig V σ → Term sig V σ → Prop) :
    PackedTerm sig V → PackedTerm sig V → Prop
  /-- Lift a step at type `σ`. -/
  | mk {σ : SimpleType B} {s t : Term sig V σ} (h : step s t) :
      PackedStep step ⟨σ, s⟩ ⟨σ, t⟩

/-- Set `T_b(F)` of all basic terms embedded in `PackedTerm sig V` (`main.tex:823–828`). -/
@[expose]
def basicTermSet (R : TRS sig V) : Set (PackedTerm sig V) :=
  { p | ∃ (ι : B) (h : p.1 = .base ι), IsBasicTerm R (h ▸ p.2) }

@[simp]
theorem mem_basicTermSet_base {R : TRS sig V} {ι : B} {s : Term sig V (.base ι)} :
    (⟨.base ι, s⟩ : PackedTerm sig V) ∈ basicTermSet R ↔ IsBasicTerm R s := by
  refine ⟨fun ⟨κ, hEq, hb⟩ ↦ ?_, fun hb ↦ ⟨ι, rfl, hb⟩⟩
  injection hEq with hικ
  subst hικ
  exact hb

/-- Derivation height `dh(s, →)` of a typed term `s : Term sig V σ` (`main.tex:894–905`),
recalled from `PaperLib.TermRewriting.derivationHeight`. -/
noncomputable abbrev termDerivationHeight
    (step : ∀ {τ : SimpleType B}, Term sig V τ → Term sig V τ → Prop)
    {σ : SimpleType B} (s : Term sig V σ) : ℕ∞ :=
  PaperLib.TermRewriting.derivationHeight (fun a b : Term sig V σ ↦ step a b) s

/-- Packed steps preserve the simple type index and correspond 1-to-1 with typed steps. -/
theorem relatesInSteps_packedStep_iff
    {step : ∀ {τ : SimpleType B}, Term sig V τ → Term sig V τ → Prop}
    {σ : SimpleType B} {s : Term sig V σ} {q : PackedTerm sig V} {n : ℕ} :
    Relation.RelatesInSteps (PackedStep @step) ⟨σ, s⟩ q n ↔
      ∃ (h : q.1 = σ), Relation.RelatesInSteps (@step σ) s (h ▸ q.2) n := by
  refine ⟨fun hrel ↦ ?_, fun ⟨hEq, hrel⟩ ↦ ?_⟩
  · induction hrel with
    | refl => exact ⟨rfl, .refl s⟩
    | tail t' t'' m _ hstep ih =>
      obtain ⟨hEq', iht'⟩ := ih
      cases hstep with
      | @mk τ u v huv =>
        dsimp at hEq'
        subst hEq'
        exact ⟨rfl, .tail s u v m iht' huv⟩
  · rcases q with ⟨τ, t⟩
    dsimp at hEq hrel
    cases hEq
    exact hrel.map (fun u ↦ (⟨σ, u⟩ : PackedTerm sig V)) fun _ _ h ↦ PackedStep.mk h

/-- Derivation height on `PackedTerm` equals typed `termDerivationHeight`. -/
theorem derivationHeight_packedStep_eq
    (step : ∀ {τ : SimpleType B}, Term sig V τ → Term sig V τ → Prop)
    {σ : SimpleType B} (s : Term sig V σ) :
    PaperLib.TermRewriting.derivationHeight (PackedStep @step) ⟨σ, s⟩ =
      termDerivationHeight @step s := by
  apply le_antisymm
  · rw [PaperLib.TermRewriting.derivationHeight_le_iff]
    intro n q hrel
    obtain ⟨hEq, hsteps⟩ := relatesInSteps_packedStep_iff.mp hrel
    exact PaperLib.TermRewriting.le_derivationHeight_of_relatesInSteps hsteps
  · rw [PaperLib.TermRewriting.derivationHeight_le_iff]
    intro n t hsteps
    exact PaperLib.TermRewriting.le_derivationHeight_of_relatesInSteps
      ((relatesInSteps_packedStep_iff (q := ⟨σ, t⟩)).mpr ⟨rfl, hsteps⟩)

/-- Full derivational complexity `dc_R(n) = comp(n, →_R, T(F, X))` (`main.tex:924`). -/
@[expose]
noncomputable def dc (R : TRS sig V) (n : ℕ) : ℕ∞ :=
  PaperLib.TermRewriting.complexity PackedTerm.size (PackedStep (FullStep R)) Set.univ n

/-- Innermost derivational complexity `idc_R(n) = comp(n, →_R^i, T(F, X))` (`main.tex:925`). -/
@[expose]
noncomputable def idc (R : TRS sig V) (n : ℕ) : ℕ∞ :=
  PaperLib.TermRewriting.complexity PackedTerm.size (PackedStep (InnermostStep R)) Set.univ n

/-- Full runtime complexity `rc_R(n) = comp(n, →_R, T_b(F))` (`main.tex:924`). -/
@[expose]
noncomputable def rc (R : TRS sig V) (n : ℕ) : ℕ∞ :=
  PaperLib.TermRewriting.complexity PackedTerm.size (PackedStep (FullStep R)) (basicTermSet R) n

/-- Innermost runtime complexity `irc_R(n) = comp(n, →_R^i, T_b(F))` (`main.tex:925`). -/
@[expose]
noncomputable def irc (R : TRS sig V) (n : ℕ) : ℕ∞ :=
  PaperLib.TermRewriting.complexity PackedTerm.size
    (PackedStep (InnermostStep R)) (basicTermSet R) n

/-- Upper-bound characterization of `dc R n`: `dc R n ≤ k` iff every term `s` with `|s| ≤ n`
satisfies `termDerivationHeight (FullStep R) s ≤ k`. -/
theorem dc_le_iff {R : TRS sig V} {n : ℕ} {k : ℕ∞} :
    dc R n ≤ k ↔
      ∀ {σ : SimpleType B} (s : Term sig V σ),
        s.size ≤ n → termDerivationHeight (FullStep R) s ≤ k := by
  rw [dc, PaperLib.TermRewriting.complexity_le_iff]
  refine ⟨fun h σ s hsz ↦ ?_, fun h p _ hsz ↦ ?_⟩
  · simpa [derivationHeight_packedStep_eq] using h ⟨σ, s⟩ (Set.mem_univ _) hsz
  · rcases p with ⟨σ, s⟩
    simpa [derivationHeight_packedStep_eq] using h s hsz

/-- For `n = 0`, `dc R 0 = 0` since every term satisfies `1 ≤ |s|`. -/
@[simp]
theorem dc_zero (R : TRS sig V) : dc R 0 = 0 :=
  PaperLib.TermRewriting.complexity_eq_zero_of_forall_lt_size fun p _ ↦ p.2.one_le_size

/-- Upper-bound characterization of `idc R n`: `idc R n ≤ k` iff every term `s` with `|s| ≤ n`
satisfies `termDerivationHeight (InnermostStep R) s ≤ k`. -/
theorem idc_le_iff {R : TRS sig V} {n : ℕ} {k : ℕ∞} :
    idc R n ≤ k ↔
      ∀ {σ : SimpleType B} (s : Term sig V σ),
        s.size ≤ n → termDerivationHeight (InnermostStep R) s ≤ k := by
  rw [idc, PaperLib.TermRewriting.complexity_le_iff]
  refine ⟨fun h σ s hsz ↦ ?_, fun h p _ hsz ↦ ?_⟩
  · simpa [derivationHeight_packedStep_eq] using h ⟨σ, s⟩ (Set.mem_univ _) hsz
  · rcases p with ⟨σ, s⟩
    simpa [derivationHeight_packedStep_eq] using h s hsz

/-- For `n = 0`, `idc R 0 = 0` since every term satisfies `1 ≤ |s|`. -/
@[simp]
theorem idc_zero (R : TRS sig V) : idc R 0 = 0 :=
  PaperLib.TermRewriting.complexity_eq_zero_of_forall_lt_size fun p _ ↦ p.2.one_le_size

/-- Upper-bound characterization of `rc R n`: `rc R n ≤ k` iff every basic term `s` of base
sort `ι` with `|s| ≤ n` satisfies `termDerivationHeight (FullStep R) s ≤ k`. -/
theorem rc_le_iff {R : TRS sig V} {n : ℕ} {k : ℕ∞} :
    rc R n ≤ k ↔
      ∀ {ι : B} (s : Term sig V (.base ι)),
        IsBasicTerm R s → s.size ≤ n → termDerivationHeight (FullStep R) s ≤ k := by
  rw [rc, PaperLib.TermRewriting.complexity_le_iff]
  refine ⟨fun h ι s hbs hsz ↦ ?_, fun h p hp hsz ↦ ?_⟩
  · simpa [derivationHeight_packedStep_eq] using
      h ⟨.base ι, s⟩ (mem_basicTermSet_base.mpr hbs) hsz
  · rcases p with ⟨σ, s⟩
    obtain ⟨ι, hσ, hbs⟩ := hp
    dsimp at hσ hbs
    subst hσ
    simpa [derivationHeight_packedStep_eq] using h s hbs hsz

/-- For `n = 0`, `rc R 0 = 0` since every term satisfies `1 ≤ |s|`. -/
@[simp]
theorem rc_zero (R : TRS sig V) : rc R 0 = 0 :=
  PaperLib.TermRewriting.complexity_eq_zero_of_forall_lt_size fun p _ ↦ p.2.one_le_size

/-- Upper-bound characterization of `irc R n`: `irc R n ≤ k` iff every basic term `s` of base
sort `ι` with `|s| ≤ n` satisfies `termDerivationHeight (InnermostStep R) s ≤ k`. -/
theorem irc_le_iff {R : TRS sig V} {n : ℕ} {k : ℕ∞} :
    irc R n ≤ k ↔
      ∀ {ι : B} (s : Term sig V (.base ι)),
        IsBasicTerm R s → s.size ≤ n → termDerivationHeight (InnermostStep R) s ≤ k := by
  rw [irc, PaperLib.TermRewriting.complexity_le_iff]
  refine ⟨fun h ι s hbs hsz ↦ ?_, fun h p hp hsz ↦ ?_⟩
  · simpa [derivationHeight_packedStep_eq] using
      h ⟨.base ι, s⟩ (mem_basicTermSet_base.mpr hbs) hsz
  · rcases p with ⟨σ, s⟩
    obtain ⟨ι, hσ, hbs⟩ := hp
    dsimp at hσ hbs
    subst hσ
    simpa [derivationHeight_packedStep_eq] using h s hbs hsz

/-- For `n = 0`, `irc R 0 = 0` since every term satisfies `1 ≤ |s|`. -/
@[simp]
theorem irc_zero (R : TRS sig V) : irc R 0 = 0 :=
  PaperLib.TermRewriting.complexity_eq_zero_of_forall_lt_size fun p _ ↦ p.2.one_le_size

/-- Four-way dominance hierarchy `irc_R(n) ≤ idc_R(n) ≤ dc_R(n)` and `irc_R(n) ≤ rc_R(n) ≤ dc_R(n)`
between the four complexity measures (`main.tex:921–926`). -/
theorem irc_le_idc_and_rc (R : TRS sig V) (n : ℕ) :
    irc R n ≤ idc R n ∧ irc R n ≤ rc R n ∧ idc R n ≤ dc R n ∧ rc R n ≤ dc R n := by
  have hrel : ∀ p q : PackedTerm sig V,
      PackedStep (InnermostStep R) p q → PackedStep (FullStep R) p q := by
    intro _ _ h
    cases h with
    | mk hs => exact .mk hs.toFullStep
  exact ⟨PaperLib.TermRewriting.complexity_mono_set _ (Set.subset_univ _) n,
    PaperLib.TermRewriting.complexity_mono_rel hrel _ n,
    PaperLib.TermRewriting.complexity_mono_rel hrel _ n,
    PaperLib.TermRewriting.complexity_mono_set _ (Set.subset_univ _) n⟩

end Rewriting

end Papers.arxiv_2303_13256
