module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Defining Logical Systems via Algebraic Constraints on Proofs", arXiv:2301.02125v1,
   https://arxiv.org/abs/2301.02125v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2301_02125.ConstraintSystems
public import Papers.arxiv_2301_02125.FirstOrderG3c

import Mathlib.Tactic.FinCases

/-!
# Fusion Languages and First-Order Definability of Frame Semantics

Formalization of fusion first-order languages, first-order definability of model-theoretic frame
semantics, and the symbolic characterization of normal modal logic $K$ from Section 5.1 of
Alexander V. Gheorghiu and David J. Pym, *Defining Logical Systems via Algebraic Constraints on
Proofs* (`arXiv:2301.02125v1`):
1. Fusion languages (`FusionFunc`, `FusionRel`, `fusionLang`) combining a first-order frame
   language with a propositional alphabet, closed-term embeddings of object-logic formulas and
   contexts (`PropExpr.toFusionTerm`, `PropContext.toFusionTerm`), and satisfaction meta-atoms
   (`satAtom`, `realize_satAtom_term_iff`, `realize_satAtom_iff`).
2. First-order definability of a frame semantics (`DefinesSemantics`) via classical semantic
   consequence `MetaConsequence` in the fusion language.
3. Symbolic satisfaction theory for basic modal logic $K$ (`ModalFrameRel`, `modalFrameLang`,
   `modalFusionLang`, `modalKTheory`, `modalKTheoryFull`, `PropContext.IsEmptyFree`), its
   soundness and completeness with respect to Kripke semantics
   (`modalKTheoryFull_defines_modalKSemantics`, `modalKTheory_defines_modalKSemantics_emptyFree`),
   and the counterexample `modalKTheory_not_defines_modalKSemantics` refuting `DefinesSemantics`
   for `modalKTheory` without `modalKEmptyAx`.

## Main declarations

- Fusion language and semantic definability: `FusionFunc`, `FusionRel`, `fusionLang`,
  `instCountableFusionFunc`, `instCountableFusionRel`, `PropExpr.toFusionTerm`,
  `PropContext.toFusionTerm`, `satAtom`, `realize_satAtom_term_iff`, `realize_satAtom_iff`,
  `DefinesSemantics`.
- First-order definition of modal logic $K$: `ModalFrameRel`, `modalFrameLang`, `modalFusionLang`,
  `modalKAndFwd`, `modalKAndBwd`, `modalKOrFwd`, `modalKOrBwd`, `modalKNegFwd`, `modalKNegBwd`,
  `modalKBoxFwd`, `modalKBoxBwd`, `modalKCommaFwd`, `modalKCommaBwd`, `modalKSemiFwd`,
  `modalKSemiBwd`, `modalKEmptyAx`, `modalKTheory`, `modalKTheoryFull`, `PropContext.IsEmptyFree`,
  `modalKTheoryFull_sentences`, `modalKTheoryFull_defines_modalKSemantics`,
  `modalKTheory_defines_modalKSemantics_emptyFree`, `modalKTheory_not_defines_modalKSemantics`.

## Source correspondence

- `main.tex` (Section 5.1, ,
  ): `FusionFunc`, `FusionRel`, `fusionLang`, `PropExpr.toFusionTerm`,
  `PropContext.toFusionTerm`, `satAtom`, `DefinesSemantics`.
- `main.tex` (Section 5.1, ,
  ): `ModalFrameRel`, `modalFrameLang`, `modalFusionLang`,
  `modalKTheory`, `modalKTheoryFull`, `modalKTheoryFull_defines_modalKSemantics`,
  `modalKTheory_defines_modalKSemantics_emptyFree`, `modalKTheory_not_defines_modalKSemantics`.

## Formalization notes

- **Empty-context unit clause in $\Omega_{\mathfrak{K}}$ (`arXiv:2301.02125v1`, Section 5.1,
  Example , lines 1042–1070)**: The 12-clause theory
  `modalKTheory` omits a clause for the nullary data-constructor `∅`, so `(x : p) ▷ (x : ∅)` is
  not a `MetaConsequence` of `modalKTheory` even though `p ⊩_K ∅` holds
  (`modalKTheory_not_defines_modalKSemantics`); adjoining `modalKEmptyAx` (`∀ w, (w : ∅)`) in
  `modalKTheoryFull` restores `DefinesSemantics` across all contexts.
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

universe u v w u₁ u₂ u₃ u'

open FirstOrder FirstOrder.Language

/-! ### Fusion Language and Semantics Definability -/

section FusionLanguage

/-- Function symbols of the fusion language `F ⊗ P`, combining frame functions, object atoms as
constants, object operators, and context data constructors. -/
inductive FusionFunc (F : FirstOrder.Language.{u, v}) (P : PropAlphabet.{u₁, u₂, u₃}) :
    ℕ → Type (max u u₁ u₂ u₃)
  /-- Frame function symbol from `F`. -/
  | frameFunc {n : ℕ} (f : F.Functions n) : FusionFunc F P n
  /-- Propositional atom from `P` embedded as a constant symbol. -/
  | atom (p : P.Atoms) : FusionFunc F P 0
  /-- Propositional operator from `P` with its arity. -/
  | op (o : P.Ops) : FusionFunc F P (P.opArity o)
  /-- Propositional data constructor from `P` with its arity. -/
  | ctor (c : P.Ctors) : FusionFunc F P (P.ctorArity c)

/-- Relation symbols of the fusion language `F ⊗ P`: frame relations plus binary satisfaction
`:` (`sat`). -/
inductive FusionRel (F : FirstOrder.Language.{u, v}) : ℕ → Type v
  /-- Frame relation symbol from `F`. -/
  | frameRel {n : ℕ} (R : F.Relations n) : FusionRel F n
  /-- Binary satisfaction relation symbol `:` written `(w : c)`. -/
  | sat : FusionRel F 2

/-- The fusion first-order language `F ⊗ P` of frame language `F` and propositional alphabet `P`. -/
@[reducible] def fusionLang (F : FirstOrder.Language.{u, v}) (P : PropAlphabet.{u₁, u₂, u₃}) :
    FirstOrder.Language.{max u u₁ u₂ u₃, v} where
  Functions := FusionFunc F P
  Relations := FusionRel F

/-- Countability of function symbols of `fusionLang F P` when `F` has countable functions and
`P` is standard. -/
instance instCountableFusionFunc (F : FirstOrder.Language.{u, v}) (P : PropAlphabet.{u₁, u₂, u₃})
    [Countable (Σ n, F.Functions n)] [P.IsStandard] :
    Countable (Σ n, (fusionLang F P).Functions n) := by
  let enc : (Σ n, (fusionLang F P).Functions n) →
      (Σ n, F.Functions n) ⊕ P.Atoms ⊕ P.Ops ⊕ P.Ctors := fun ⟨_, f⟩ ↦
    match f with
    | .frameFunc g => .inl ⟨_, g⟩
    | .atom p => .inr (.inl p)
    | .op o => .inr (.inr (.inl o))
    | .ctor c => .inr (.inr (.inr c))
  refine Function.Injective.countable (f := enc) ?_
  rintro ⟨_, f₁⟩ ⟨_, f₂⟩ h
  cases f₁ <;> cases f₂ <;> simp only [enc, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl

/-- Countability of relation symbols of `fusionLang F P` when `F` has countable relations. -/
instance instCountableFusionRel (F : FirstOrder.Language.{u, v}) (P : PropAlphabet.{u₁, u₂, u₃})
    [Countable (Σ n, F.Relations n)] : Countable (Σ n, (fusionLang F P).Relations n) := by
  let enc : (Σ n, (fusionLang F P).Relations n) → Option (Σ n, F.Relations n) := fun ⟨_, R⟩ ↦
    match R with
    | .frameRel r => some ⟨_, r⟩
    | .sat => none
  refine Function.Injective.countable (f := enc) ?_
  rintro ⟨_, r₁⟩ ⟨_, r₂⟩ h
  cases r₁ <;> cases r₂ <;> simp only [enc, Option.some.injEq, reduceCtorEq] at h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rfl

/-- Embeds a propositional formula over `P` as a closed term in `fusionLang F P`. -/
def PropExpr.toFusionTerm {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}}
    {α : Type*} : PropExpr P → (fusionLang F P).Term α
  | .atom p => .func (FusionFunc.atom p) Fin.elim0
  | .op o args => .func (FusionFunc.op o) fun i ↦ (args i).toFusionTerm

@[simp] theorem PropExpr.toFusionTerm_atom {F : FirstOrder.Language.{u, v}}
    {P : PropAlphabet.{u₁, u₂, u₃}} {α : Type*} (p : P.Atoms) :
    (PropExpr.atom p : PropExpr P).toFusionTerm (F := F) (α := α) =
      .func (FusionFunc.atom p) Fin.elim0 := rfl

@[simp] theorem PropExpr.toFusionTerm_op {F : FirstOrder.Language.{u, v}}
    {P : PropAlphabet.{u₁, u₂, u₃}} {α : Type*} (o : P.Ops)
    (args : Fin (P.opArity o) → PropExpr P) :
    (PropExpr.op o args).toFusionTerm (F := F) (α := α) =
      .func (FusionFunc.op o) fun i ↦ (args i).toFusionTerm := rfl

/-- Embeds a propositional context over `P` as a closed term in `fusionLang F P`. -/
def PropContext.toFusionTerm {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}}
    {α : Type*} : PropContext P → (fusionLang F P).Term α
  | .form φ => φ.toFusionTerm
  | .ctor c args => .func (FusionFunc.ctor c) fun i ↦ (args i).toFusionTerm

@[simp] theorem PropContext.toFusionTerm_form {F : FirstOrder.Language.{u, v}}
    {P : PropAlphabet.{u₁, u₂, u₃}} {α : Type*} (φ : PropExpr P) :
    (PropContext.form φ).toFusionTerm (F := F) (α := α) = φ.toFusionTerm := rfl

@[simp] theorem PropContext.toFusionTerm_ctor {F : FirstOrder.Language.{u, v}}
    {P : PropAlphabet.{u₁, u₂, u₃}} {α : Type*} (c : P.Ctors)
    (args : Fin (P.ctorArity c) → PropContext P) :
    (PropContext.ctor c args).toFusionTerm (F := F) (α := α) =
      .func (FusionFunc.ctor c) fun i ↦ (args i).toFusionTerm := rfl

/-- Propositional formula terms contain no meta-variables. -/
@[simp] theorem termVars_propExpr_toFusionTerm {F : FirstOrder.Language.{u, v}}
    {P : PropAlphabet.{u₁, u₂, u₃}} {α : Type*} (φ : PropExpr P) :
    termVars (L := fusionLang F P) (φ.toFusionTerm (F := F) (α := α)) = ∅ := by
  induction φ with
  | atom p => simp
  | op o args ih => simp [ih]

/-- Propositional context terms contain no meta-variables. -/
@[simp] theorem termVars_propContext_toFusionTerm {F : FirstOrder.Language.{u, v}}
    {P : PropAlphabet.{u₁, u₂, u₃}} {α : Type*} (Γ : PropContext P) :
    termVars (L := fusionLang F P) (Γ.toFusionTerm (F := F) (α := α)) = ∅ := by
  induction Γ with
  | form φ => exact termVars_propExpr_toFusionTerm φ
  | ctor c args ih => simp [ih]

/-- Closed formula terms are invariant under variable relabeling. -/
@[simp] theorem propExpr_toFusionTerm_relabel {F : FirstOrder.Language.{u, v}}
    {P : PropAlphabet.{u₁, u₂, u₃}} {α β : Type*} (f : α → β) (φ : PropExpr P) :
    (φ.toFusionTerm (F := F)).relabel f = φ.toFusionTerm := by
  induction φ with
  | atom p =>
      simp only [PropExpr.toFusionTerm_atom, Term.relabel]
      congr 1; exact funext fun i ↦ Fin.elim0 i
  | op o args ih =>
      simp only [PropExpr.toFusionTerm_op, Term.relabel]
      congr 1; exact funext ih

/-- Closed context terms are invariant under variable relabeling. -/
@[simp] theorem propContext_toFusionTerm_relabel {F : FirstOrder.Language.{u, v}}
    {P : PropAlphabet.{u₁, u₂, u₃}} {α β : Type*} (f : α → β) (Γ : PropContext P) :
    (Γ.toFusionTerm (F := F)).relabel f = Γ.toFusionTerm := by
  induction Γ with
  | form φ => exact propExpr_toFusionTerm_relabel f φ
  | ctor c args ih =>
      simp only [PropContext.toFusionTerm_ctor, Term.relabel]
      congr 1; exact funext ih

/-- Atomic satisfaction meta-formula `(w : c)` in `fusionLang F P`. -/
def satAtom {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w}
    (w c : (fusionLang F P).Term V) : MetaFormula (fusionLang F P) V :=
  .atom (L := fusionLang F P) FusionRel.sat ![w.relabel Sum.inl, c.relabel Sum.inl]

theorem satAtom_def {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w}
    (w c : (fusionLang F P).Term V) :
    satAtom (F := F) (P := P) w c =
      .atom (L := fusionLang F P) FusionRel.sat ![w.relabel Sum.inl, c.relabel Sum.inl] := rfl

/-- Free variables of `satAtom w c`. -/
@[simp] theorem freeVars_satAtom {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}}
    {V : Type w} (w c : (fusionLang F P).Term V) :
    (satAtom (F := F) (P := P) w c).freeVars = termVars w ∪ termVars c := by
  ext z; simp [satAtom, Fin.exists_fin_two]

/-- Tarskian realization of a general satisfaction atom `satAtom w c`. -/
@[simp] theorem realize_satAtom_term_iff {F : FirstOrder.Language.{u, v}}
    {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w} {M : Type*} [(fusionLang F P).Structure M]
    (v : V → M) (w c : (fusionLang F P).Term V) :
    (satAtom (F := F) (P := P) w c).Realize v Fin.elim0 ↔
      Structure.RelMap (L := fusionLang F P) FusionRel.sat ![w.realize v, c.realize v] := by
  change Structure.RelMap (L := fusionLang F P) FusionRel.sat _ ↔ _
  refine iff_of_eq (congrArg _ ?_)
  ext i; fin_cases i <;> simp [Term.realize_relabel]

/-- Tarskian realization of a world-context satisfaction atom `satAtom (.var x) Γ.toFusionTerm`. -/
theorem realize_satAtom_iff {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}}
    {V : Type w} {M : Type*} [(fusionLang F P).Structure M] (v : V → M) (x : V)
    (Γ : PropContext P) :
    (satAtom (F := F) (.var x) Γ.toFusionTerm).Realize v Fin.elim0 ↔
      Structure.RelMap (L := fusionLang F P) FusionRel.sat
        ![v x, (Γ.toFusionTerm (F := F)).realize v] := by
  simp

/-- A finite multiset of first-order sentences `Ω` in `fusionLang F P` defines a frame semantics
`sem` when `Ω, (x : Γ) ⊩ (x : Δ)` holds if and only if `Γ ⊩_{sem} Δ`. -/
def DefinesSemantics {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}}
    {V : Type w} {τ : FrameType}
    (Ω : Multiset (MetaFormula (fusionLang F P) V))
    (sem : FrameSemantics.{u₁, u₂, u₃, u'} τ P) : Prop :=
  (∀ φ ∈ Ω, φ.IsSentence) ∧
    ∀ (x : V) (Γ Δ : PropContext P),
      MetaConsequence (Ω + {satAtom (.var x) Γ.toFusionTerm})
        {satAtom (.var x) Δ.toFusionTerm} ↔ sem.Valid Γ Δ

end FusionLanguage

/-! ### First-Order Definition of Modal Logic $K$ -/

section ModalKDefinition

/-- Single binary accessibility relation symbol `R` for Kripke frames. -/
inductive ModalFrameRel : ℕ → Type
  /-- Binary accessibility relation `R`. -/
  | acc : ModalFrameRel 2

/-- Frame language for normal modal logic $K$ with no function symbols and binary relation `R`. -/
def modalFrameLang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations := ModalFrameRel

/-- Countability of function symbols of `modalFrameLang`. -/
instance instCountableModalFrameFunc : Countable (Σ n, modalFrameLang.Functions n) :=
  ⟨⟨fun ⟨_, e⟩ ↦ Empty.elim e, fun ⟨_, e⟩ ↦ Empty.elim e⟩⟩

/-- Countability of relation symbols of `modalFrameLang`. -/
instance instCountableModalFrameRel : Countable (Σ n, modalFrameLang.Relations n) := by
  refine Function.Injective.countable (f := fun (_ : Σ n, modalFrameLang.Relations n) ↦ (0 : ℕ)) ?_
  rintro ⟨_, r₁⟩ ⟨_, r₂⟩ _
  cases r₁; cases r₂; rfl

/-- The fusion language for basic modal logic $K$ over propositional atoms `A`. -/
abbrev modalFusionLang (A : Type u) : FirstOrder.Language.{u, 0} :=
  fusionLang modalFrameLang (basicModalAlphabet A)

/-- Bounded satisfaction atom `(w : c)` inside `BoundedMetaFormula (modalFusionLang A) V k`. -/
abbrev modalSatB {A : Type u} {V : Type w} {k : ℕ}
    (w c : (modalFusionLang A).Term (V ⊕ Fin k)) : BoundedMetaFormula (modalFusionLang A) V k :=
  .atom (L := modalFusionLang A) FusionRel.sat ![w, c]

theorem modalSatB_def {A : Type u} {V : Type w} {k : ℕ}
    (w c : (modalFusionLang A).Term (V ⊕ Fin k)) :
    modalSatB w c = .atom (L := modalFusionLang A) FusionRel.sat ![w, c] := rfl

/-- Bounded accessibility atom `w R u` inside `BoundedMetaFormula (modalFusionLang A) V k`. -/
abbrev modalAccB {A : Type u} {V : Type w} {k : ℕ}
    (w u : (modalFusionLang A).Term (V ⊕ Fin k)) : BoundedMetaFormula (modalFusionLang A) V k :=
  .atom (L := modalFusionLang A) (FusionRel.frameRel ModalFrameRel.acc) ![w, u]

/-- Bound variable `i : Fin k` as a `(modalFusionLang A)`-term. -/
abbrev modalBVar {A : Type u} {V : Type w} {k : ℕ} (i : Fin k) :
    (modalFusionLang A).Term (V ⊕ Fin k) := .var (.inr i)

theorem modalBVar_def {A : Type u} {V : Type w} {k : ℕ} (i : Fin k) :
    modalBVar (A := A) (V := V) i = .var (.inr i) := rfl

/-- Operator term constructor in `modalFusionLang A`. -/
abbrev modalOpTerm {A : Type u} {V : Type w} {k : ℕ} (o : BasicModalOp)
    (ts : Fin ((basicModalAlphabet A).opArity o) → (modalFusionLang A).Term (V ⊕ Fin k)) :
    (modalFusionLang A).Term (V ⊕ Fin k) :=
  .func (L := modalFusionLang A) (FusionFunc.op o) ts

theorem modalOpTerm_def {A : Type u} {V : Type w} {k : ℕ} (o : BasicModalOp)
    (ts : Fin ((basicModalAlphabet A).opArity o) → (modalFusionLang A).Term (V ⊕ Fin k)) :
    modalOpTerm o ts = .func (L := modalFusionLang A) (FusionFunc.op o) ts := rfl

/-- Context constructor term in `modalFusionLang A`. -/
abbrev modalCtorTerm {A : Type u} {V : Type w} {k : ℕ} (c : BasicModalCtor)
    (ts : Fin ((basicModalAlphabet A).ctorArity c) → (modalFusionLang A).Term (V ⊕ Fin k)) :
    (modalFusionLang A).Term (V ⊕ Fin k) :=
  .func (L := modalFusionLang A) (FusionFunc.ctor c) ts

/-- Forward conjunction clause `∀ w φ ψ, (w : φ ∧ ψ) ⇒ (w : φ) ∧ (w : ψ)`. -/
def modalKAndFwd (A : Type u) (V : Type w) : MetaFormula (modalFusionLang A) V :=
  .all (.all (.all (.imp
    (modalSatB (modalBVar 0) (modalOpTerm .and ![modalBVar 1, modalBVar 2]))
    (.and (modalSatB (modalBVar 0) (modalBVar 1)) (modalSatB (modalBVar 0) (modalBVar 2))))))

/-- Backward conjunction clause `∀ w φ ψ, (w : φ) ∧ (w : ψ) ⇒ (w : φ ∧ ψ)`. -/
def modalKAndBwd (A : Type u) (V : Type w) : MetaFormula (modalFusionLang A) V :=
  .all (.all (.all (.imp
    (.and (modalSatB (modalBVar 0) (modalBVar 1)) (modalSatB (modalBVar 0) (modalBVar 2)))
    (modalSatB (modalBVar 0) (modalOpTerm .and ![modalBVar 1, modalBVar 2])))))

/-- Forward disjunction clause `∀ w φ ψ, (w : φ ∨ ψ) ⇒ (w : φ) ∨ (w : ψ)`. -/
def modalKOrFwd (A : Type u) (V : Type w) : MetaFormula (modalFusionLang A) V :=
  .all (.all (.all (.imp
    (modalSatB (modalBVar 0) (modalOpTerm .or ![modalBVar 1, modalBVar 2]))
    (.or (modalSatB (modalBVar 0) (modalBVar 1)) (modalSatB (modalBVar 0) (modalBVar 2))))))

/-- Backward disjunction clause `∀ w φ ψ, (w : φ) ∨ (w : ψ) ⇒ (w : φ ∨ ψ)`. -/
def modalKOrBwd (A : Type u) (V : Type w) : MetaFormula (modalFusionLang A) V :=
  .all (.all (.all (.imp
    (.or (modalSatB (modalBVar 0) (modalBVar 1)) (modalSatB (modalBVar 0) (modalBVar 2)))
    (modalSatB (modalBVar 0) (modalOpTerm .or ![modalBVar 1, modalBVar 2])))))

/-- Forward negation clause `∀ w φ, (w : ¬ φ) ⇒ ((w : φ) ⇒ ⊥)`. -/
def modalKNegFwd (A : Type u) (V : Type w) : MetaFormula (modalFusionLang A) V :=
  .all (.all (.imp
    (modalSatB (modalBVar 0) (modalOpTerm .neg ![modalBVar 1]))
    (.imp (modalSatB (modalBVar 0) (modalBVar 1)) .bot)))

/-- Backward negation clause `∀ w φ, ((w : φ) ⇒ ⊥) ⇒ (w : ¬ φ)`. -/
def modalKNegBwd (A : Type u) (V : Type w) : MetaFormula (modalFusionLang A) V :=
  .all (.all (.imp
    (.imp (modalSatB (modalBVar 0) (modalBVar 1)) .bot)
    (modalSatB (modalBVar 0) (modalOpTerm .neg ![modalBVar 1]))))

/-- Forward necessity clause `∀ w φ, (w : □ φ) ⇒ ∀ u, (w R u ⇒ (u : φ))`. -/
def modalKBoxFwd (A : Type u) (V : Type w) : MetaFormula (modalFusionLang A) V :=
  .all (.all (.imp
    (modalSatB (modalBVar 0) (modalOpTerm .box ![modalBVar 1]))
    (.all (.imp (modalAccB (modalBVar 0) (modalBVar 2))
      (modalSatB (modalBVar 2) (modalBVar 1))))))

/-- Backward necessity clause `∀ w φ, (∀ u, w R u ⇒ (u : φ)) ⇒ (w : □ φ)`. -/
def modalKBoxBwd (A : Type u) (V : Type w) : MetaFormula (modalFusionLang A) V :=
  .all (.all (.imp
    (.all (.imp (modalAccB (modalBVar 0) (modalBVar 2))
      (modalSatB (modalBVar 2) (modalBVar 1))))
    (modalSatB (modalBVar 0) (modalOpTerm .box ![modalBVar 1]))))

/-- Forward comma clause `∀ w Γ Δ, (w : Γ , Δ) ⇒ (w : Γ) ∧ (w : Δ)`. -/
def modalKCommaFwd (A : Type u) (V : Type w) : MetaFormula (modalFusionLang A) V :=
  .all (.all (.all (.imp
    (modalSatB (modalBVar 0) (modalCtorTerm .comma ![modalBVar 1, modalBVar 2]))
    (.and (modalSatB (modalBVar 0) (modalBVar 1)) (modalSatB (modalBVar 0) (modalBVar 2))))))

/-- Backward comma clause `∀ w Γ Δ, (w : Γ) ∧ (w : Δ) ⇒ (w : Γ , Δ)`. -/
def modalKCommaBwd (A : Type u) (V : Type w) : MetaFormula (modalFusionLang A) V :=
  .all (.all (.all (.imp
    (.and (modalSatB (modalBVar 0) (modalBVar 1)) (modalSatB (modalBVar 0) (modalBVar 2)))
    (modalSatB (modalBVar 0) (modalCtorTerm .comma ![modalBVar 1, modalBVar 2])))))

/-- Forward semicolon clause `∀ w Γ Δ, (w : Γ ; Δ) ⇒ (w : Γ) ∨ (w : Δ)`. -/
def modalKSemiFwd (A : Type u) (V : Type w) : MetaFormula (modalFusionLang A) V :=
  .all (.all (.all (.imp
    (modalSatB (modalBVar 0) (modalCtorTerm .semi ![modalBVar 1, modalBVar 2]))
    (.or (modalSatB (modalBVar 0) (modalBVar 1)) (modalSatB (modalBVar 0) (modalBVar 2))))))

/-- Backward semicolon clause `∀ w Γ Δ, (w : Γ) ∨ (w : Δ) ⇒ (w : Γ ; Δ)`. -/
def modalKSemiBwd (A : Type u) (V : Type w) : MetaFormula (modalFusionLang A) V :=
  .all (.all (.all (.imp
    (.or (modalSatB (modalBVar 0) (modalBVar 1)) (modalSatB (modalBVar 0) (modalBVar 2)))
    (modalSatB (modalBVar 0) (modalCtorTerm .semi ![modalBVar 1, modalBVar 2])))))

/-- Empty-context validity clause `∀ w, (w : ∅)` matching `modalContextSat` on `modalEmpty`. -/
def modalKEmptyAx (A : Type u) (V : Type w) : MetaFormula (modalFusionLang A) V :=
  .all (modalSatB (modalBVar 0) (modalCtorTerm .empty Fin.elim0))

/-- Finite first-order theory `Ω_K` for modal logic $K$ (universal closures of the four connective
clauses and the two context-constructor clauses `,`, `;`). -/
def modalKTheory (A : Type u) (V : Type w) : Multiset (MetaFormula (modalFusionLang A) V) :=
  { modalKAndFwd A V, modalKAndBwd A V, modalKOrFwd A V, modalKOrBwd A V,
    modalKNegFwd A V, modalKNegBwd A V, modalKBoxFwd A V, modalKBoxBwd A V,
    modalKCommaFwd A V, modalKCommaBwd A V, modalKSemiFwd A V, modalKSemiBwd A V }

/-- Full finite first-order theory for modal logic $K$, extending `modalKTheory` with the unit
clause `∀ w, (w : ∅)`. -/
def modalKTheoryFull (A : Type u) (V : Type w) : Multiset (MetaFormula (modalFusionLang A) V) :=
  modalKTheory A V + {modalKEmptyAx A V}

/-- Membership characterization for `modalKTheory`. -/
theorem mem_modalKTheory_iff {A : Type u} {V : Type w}
    {φ : MetaFormula (modalFusionLang A) V} :
    φ ∈ modalKTheory A V ↔
      φ = modalKAndFwd A V ∨ φ = modalKAndBwd A V ∨ φ = modalKOrFwd A V ∨ φ = modalKOrBwd A V ∨
      φ = modalKNegFwd A V ∨ φ = modalKNegBwd A V ∨ φ = modalKBoxFwd A V ∨ φ = modalKBoxBwd A V ∨
      φ = modalKCommaFwd A V ∨ φ = modalKCommaBwd A V ∨ φ = modalKSemiFwd A V ∨
      φ = modalKSemiBwd A V := by
  simp [modalKTheory]

/-- Predicate stating that a basic modal context does not contain the empty context constructor
`∅`. -/
def PropContext.IsEmptyFree {A : Type u} : PropContext (basicModalAlphabet A) → Prop
  | .form _ => True
  | .ctor .empty _ => False
  | .ctor .comma args =>
      (args ⟨0, Nat.zero_lt_two⟩).IsEmptyFree ∧ (args ⟨1, Nat.one_lt_two⟩).IsEmptyFree
  | .ctor .semi args =>
      (args ⟨0, Nat.zero_lt_two⟩).IsEmptyFree ∧ (args ⟨1, Nat.one_lt_two⟩).IsEmptyFree

/-- Free inductive carrier combining Kripke worlds with symbolic basic modal terms. -/
private inductive ModalCarrier (W : Type w) (A : Type u) : Type (max u w)
  | world (w : W)
  | atom (p : A)
  | op (o : BasicModalOp) (args : Fin ((basicModalAlphabet A).opArity o) → ModalCarrier W A)
  | ctor (c : BasicModalCtor) (args : Fin ((basicModalAlphabet A).ctorArity c) → ModalCarrier W A)

private def carrierAcc {A : Type u}
    (M' : PreModel.{u, 0, 0, w} [2] (basicModalAlphabet A))
    (x y : ModalCarrier M'.frame.World A) : Prop :=
  ∃ w u : M'.frame.World, x = .world w ∧ y = .world u ∧ modalAcc M' w u

private def carrierSatAux {A : Type u}
    (M' : PreModel.{u, 0, 0, w} [2] (basicModalAlphabet A)) :
    ModalCarrier M'.frame.World A → ModalCarrier M'.frame.World A → Prop
  | .world _, _ => False
  | .atom p, x => ∃ w, x = .world w ∧ w ∈ M'.assign p
  | .op .and args, x =>
      carrierSatAux M' (args ⟨0, Nat.zero_lt_two⟩) x ∧
        carrierSatAux M' (args ⟨1, Nat.one_lt_two⟩) x
  | .op .or args, x =>
      carrierSatAux M' (args ⟨0, Nat.zero_lt_two⟩) x ∨
        carrierSatAux M' (args ⟨1, Nat.one_lt_two⟩) x
  | .op .neg args, x => ¬ carrierSatAux M' (args ⟨0, Nat.zero_lt_one⟩) x
  | .op .box args, x =>
      ∀ y, carrierAcc M' x y → carrierSatAux M' (args ⟨0, Nat.zero_lt_one⟩) y
  | .ctor .empty _, _ => True
  | .ctor .comma args, x =>
      carrierSatAux M' (args ⟨0, Nat.zero_lt_two⟩) x ∧
        carrierSatAux M' (args ⟨1, Nat.one_lt_two⟩) x
  | .ctor .semi args, x =>
      carrierSatAux M' (args ⟨0, Nat.zero_lt_two⟩) x ∨
        carrierSatAux M' (args ⟨1, Nat.one_lt_two⟩) x

@[instance_reducible]
private def modalCarrierStructure {A : Type u}
    (M' : PreModel.{u, 0, 0, w} [2] (basicModalAlphabet A)) :
    (modalFusionLang A).Structure (ModalCarrier M'.frame.World A) where
  funMap {_} f ts :=
    match f with
    | FusionFunc.frameFunc e => Empty.elim e
    | FusionFunc.atom p => .atom p
    | FusionFunc.op o => .op o ts
    | FusionFunc.ctor c => .ctor c ts
  RelMap {_} R ts :=
    match R with
    | FusionRel.frameRel .acc => carrierAcc M' (ts ⟨0, Nat.zero_lt_two⟩) (ts ⟨1, Nat.one_lt_two⟩)
    | FusionRel.sat => carrierSatAux M' (ts ⟨1, Nat.one_lt_two⟩) (ts ⟨0, Nat.zero_lt_two⟩)

private theorem modalCarrier_realize_expr {A : Type u} {V : Type w}
    (M' : PreModel.{u, 0, 0, max u w} [2] (basicModalAlphabet A))
    (v : V → ModalCarrier M'.frame.World A) (w : M'.frame.World)
    (φ : PropExpr (basicModalAlphabet A)) :
    carrierSatAux M'
        (@Term.realize (modalFusionLang A) (ModalCarrier M'.frame.World A)
          (modalCarrierStructure M') V v (φ.toFusionTerm (F := modalFrameLang))) (.world w) ↔
      modalExprSat M' w φ := by
  induction φ generalizing w with
  | atom p =>
      change (∃ w', ModalCarrier.world w = .world w' ∧ w' ∈ M'.assign p) ↔ w ∈ M'.assign p
      simp
  | op o args ih =>
      cases o with
      | and => exact and_congr (ih ⟨0, Nat.zero_lt_two⟩ w) (ih ⟨1, Nat.one_lt_two⟩ w)
      | or => exact or_congr (ih ⟨0, Nat.zero_lt_two⟩ w) (ih ⟨1, Nat.one_lt_two⟩ w)
      | neg => exact not_congr (ih ⟨0, Nat.zero_lt_one⟩ w)
      | box =>
          constructor
          · intro h u hu
            exact (ih ⟨0, Nat.zero_lt_one⟩ u).mp (h (.world u) ⟨w, u, rfl, rfl, hu⟩)
          · rintro h y ⟨w', u, hw, rfl, hu⟩
            cases hw
            exact (ih ⟨0, Nat.zero_lt_one⟩ u).mpr (h u hu)

private theorem modalCarrier_realize_context {A : Type u} {V : Type w}
    (M' : PreModel.{u, 0, 0, max u w} [2] (basicModalAlphabet A))
    (v : V → ModalCarrier M'.frame.World A) (w : M'.frame.World)
    (Γ : PropContext (basicModalAlphabet A)) :
    carrierSatAux M'
        (@Term.realize (modalFusionLang A) (ModalCarrier M'.frame.World A)
          (modalCarrierStructure M') V v (Γ.toFusionTerm (F := modalFrameLang))) (.world w) ↔
      modalContextSat M' w Γ := by
  induction Γ with
  | form φ => exact modalCarrier_realize_expr M' v w φ
  | ctor c args ih =>
      cases c with
      | empty => exact Iff.rfl
      | comma => exact and_congr (ih ⟨0, Nat.zero_lt_two⟩) (ih ⟨1, Nat.one_lt_two⟩)
      | semi => exact or_congr (ih ⟨0, Nat.zero_lt_two⟩) (ih ⟨1, Nat.one_lt_two⟩)

private theorem modalCarrier_realizes_theoryFull {A : Type u} {V : Type w}
    (M' : PreModel.{u, 0, 0, max u w} [2] (basicModalAlphabet A))
    (v : V → ModalCarrier M'.frame.World A) :
    ∀ φ ∈ modalKTheoryFull A V,
      @BoundedMetaFormula.Realize (modalFusionLang A) V (ModalCarrier M'.frame.World A)
        (modalCarrierStructure M') v 0 Fin.elim0 φ := by
  let _ : (modalFusionLang A).Structure (ModalCarrier M'.frame.World A) :=
    modalCarrierStructure M'
  intro φ hφ
  simp only [modalKTheoryFull, Multiset.mem_add, mem_modalKTheory_iff,
    Multiset.mem_singleton] at hφ
  rcases hφ with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl
  · intro a b c h; exact h
  · intro a b c h; exact h
  · intro a b c h; exact h
  · intro a b c h; exact h
  · intro a b h; exact h
  · intro a b h; exact h
  · intro a b h u hu; exact h u hu
  · intro a b h u hu; exact h u hu
  · intro a b c h; exact h
  · intro a b c h; exact h
  · intro a b c h; exact h
  · intro a b c h; exact h
  · intro a; trivial

/-- Every formula in `modalKTheoryFull A V` is a closed first-order sentence. -/
theorem modalKTheoryFull_sentences {A : Type u} {V : Type w} :
    ∀ φ ∈ modalKTheoryFull A V, φ.IsSentence := by
  intro φ hφ
  rw [BoundedMetaFormula.isSentence_iff]
  simp only [modalKTheoryFull, Multiset.mem_add, mem_modalKTheory_iff,
    Multiset.mem_singleton] at hφ
  rcases hφ with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl
  all_goals
    ext x
    simp [modalKAndFwd, modalKAndBwd, modalKOrFwd, modalKOrBwd, modalKNegFwd, modalKNegBwd,
      modalKBoxFwd, modalKBoxBwd, modalKCommaFwd, modalKCommaBwd, modalKSemiFwd, modalKSemiBwd,
      modalKEmptyAx, modalSatB, modalAccB, modalBVar, modalOpTerm, modalCtorTerm,
      Fin.forall_fin_two]

/-- Extracts a Kripke `[2]`-pre-model over `basicModalAlphabet A` from any `(modalFusionLang A)`-
structure `M`. -/
private def extractModalPreModel {A : Type u} {M : Type w} [(modalFusionLang A).Structure M] :
    PreModel.{u, 0, 0, w} [2] (basicModalAlphabet A) where
  frame :=
    { World := M
      rel := fun ⟨0, _⟩ ↦
        { f | Structure.RelMap (L := modalFusionLang A)
          (FusionRel.frameRel ModalFrameRel.acc) f } }
  assign p :=
    { w | Structure.RelMap (L := modalFusionLang A) FusionRel.sat
      ![w, Structure.funMap (L := modalFusionLang A) (FusionFunc.atom p) Fin.elim0] }

private theorem realize_modalSatB {A : Type u} {V : Type w} {M : Type*}
    [(modalFusionLang A).Structure M] {k : ℕ} (v : V → M) (xs : Fin k → M)
    (t₁ t₂ : (modalFusionLang A).Term (V ⊕ Fin k)) :
    (modalSatB t₁ t₂).Realize v xs ↔
      Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  simp only [modalSatB, BoundedMetaFormula.realize_atom]
  refine iff_of_eq (congrArg _ ?_)
  ext i; fin_cases i <;> rfl

private theorem realize_modalAccB {A : Type u} {V : Type w} {M : Type*}
    [(modalFusionLang A).Structure M] {k : ℕ} (v : V → M) (xs : Fin k → M)
    (t₁ t₂ : (modalFusionLang A).Term (V ⊕ Fin k)) :
    (modalAccB t₁ t₂).Realize v xs ↔
      Structure.RelMap (L := modalFusionLang A) (FusionRel.frameRel ModalFrameRel.acc)
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  simp only [modalAccB, BoundedMetaFormula.realize_atom]
  refine iff_of_eq (congrArg _ ?_)
  ext i; fin_cases i <;> rfl

private theorem realize_op_and {A : Type u} {V : Type w} {M : Type*}
    [(modalFusionLang A).Structure M] {k : ℕ} (v : V → M) (xs : Fin k → M)
    (t₁ t₂ : (modalFusionLang A).Term (V ⊕ Fin k)) :
    (modalOpTerm (A := A) .and ![t₁, t₂]).realize (Sum.elim v xs) =
      Structure.funMap (L := modalFusionLang A) (FusionFunc.op (P := basicModalAlphabet A) .and)
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  dsimp only [modalOpTerm, Term.realize]; congr 1; ext i; fin_cases i <;> rfl

private theorem realize_op_or {A : Type u} {V : Type w} {M : Type*}
    [(modalFusionLang A).Structure M] {k : ℕ} (v : V → M) (xs : Fin k → M)
    (t₁ t₂ : (modalFusionLang A).Term (V ⊕ Fin k)) :
    (modalOpTerm (A := A) .or ![t₁, t₂]).realize (Sum.elim v xs) =
      Structure.funMap (L := modalFusionLang A) (FusionFunc.op (P := basicModalAlphabet A) .or)
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  dsimp only [modalOpTerm, Term.realize]; congr 1; ext i; fin_cases i <;> rfl

private theorem realize_op_neg {A : Type u} {V : Type w} {M : Type*}
    [(modalFusionLang A).Structure M] {k : ℕ} (v : V → M) (xs : Fin k → M)
    (t₁ : (modalFusionLang A).Term (V ⊕ Fin k)) :
    (modalOpTerm (A := A) .neg ![t₁]).realize (Sum.elim v xs) =
      Structure.funMap (L := modalFusionLang A) (FusionFunc.op (P := basicModalAlphabet A) .neg)
        ![t₁.realize (Sum.elim v xs)] := by
  dsimp only [modalOpTerm, Term.realize]; congr 1; ext i; fin_cases i; rfl

private theorem realize_op_box {A : Type u} {V : Type w} {M : Type*}
    [(modalFusionLang A).Structure M] {k : ℕ} (v : V → M) (xs : Fin k → M)
    (t₁ : (modalFusionLang A).Term (V ⊕ Fin k)) :
    (modalOpTerm (A := A) .box ![t₁]).realize (Sum.elim v xs) =
      Structure.funMap (L := modalFusionLang A) (FusionFunc.op (P := basicModalAlphabet A) .box)
        ![t₁.realize (Sum.elim v xs)] := by
  dsimp only [modalOpTerm, Term.realize]; congr 1; ext i; fin_cases i; rfl

private theorem realize_ctor_comma {A : Type u} {V : Type w} {M : Type*}
    [(modalFusionLang A).Structure M] {k : ℕ} (v : V → M) (xs : Fin k → M)
    (t₁ t₂ : (modalFusionLang A).Term (V ⊕ Fin k)) :
    (modalCtorTerm (A := A) .comma ![t₁, t₂]).realize (Sum.elim v xs) =
      Structure.funMap (L := modalFusionLang A)
        (FusionFunc.ctor (P := basicModalAlphabet A) .comma)
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  dsimp only [modalCtorTerm, Term.realize]; congr 1; ext i; fin_cases i <;> rfl

private theorem realize_ctor_semi {A : Type u} {V : Type w} {M : Type*}
    [(modalFusionLang A).Structure M] {k : ℕ} (v : V → M) (xs : Fin k → M)
    (t₁ t₂ : (modalFusionLang A).Term (V ⊕ Fin k)) :
    (modalCtorTerm (A := A) .semi ![t₁, t₂]).realize (Sum.elim v xs) =
      Structure.funMap (L := modalFusionLang A)
        (FusionFunc.ctor (P := basicModalAlphabet A) .semi)
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  dsimp only [modalCtorTerm, Term.realize]; congr 1; ext i; fin_cases i <;> rfl

private theorem realize_ctor_empty {A : Type u} {V : Type w} {M : Type*}
    [(modalFusionLang A).Structure M] {k : ℕ} (v : V → M) (xs : Fin k → M) :
    (modalCtorTerm (A := A) .empty Fin.elim0).realize (Sum.elim v xs) =
      Structure.funMap (L := modalFusionLang A)
        (FusionFunc.ctor (P := basicModalAlphabet A) .empty) Fin.elim0 := by
  dsimp only [modalCtorTerm, Term.realize]; congr 1; exact funext fun i ↦ Fin.elim0 i

private theorem snoc1_0 {α : Type*} (a : α) :
    Fin.snoc (α := fun _ ↦ α) Fin.elim0 a 0 = a := rfl
private theorem snoc2_0 {α : Type*} (a b : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) Fin.elim0 a) b 0 = a := rfl
private theorem snoc2_1 {α : Type*} (a b : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) Fin.elim0 a) b 1 = b := rfl
private theorem snoc3_0 {α : Type*} (a b c : α) :
    Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) Fin.elim0 a) b) c 0 = a := rfl
private theorem snoc3_1 {α : Type*} (a b c : α) :
    Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) Fin.elim0 a) b) c 1 = b := rfl
private theorem snoc3_2 {α : Type*} (a b c : α) :
    Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) Fin.elim0 a) b) c 2 = c := rfl

private theorem extractModal_expr_iff {A : Type u} {V : Type w} {M : Type (max u w)}
    [(modalFusionLang A).Structure M] (v : V → M)
    (hΩ : ∀ φ ∈ modalKTheory A V, φ.Realize v Fin.elim0)
    (w : M) (φ : PropExpr (basicModalAlphabet A)) :
    Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![w, (φ.toFusionTerm (F := modalFrameLang)).realize v] ↔
      modalExprSat (extractModalPreModel (A := A) (M := M)) w φ := by
  have hAndF := hΩ (modalKAndFwd A V) (mem_modalKTheory_iff.mpr (Or.inl rfl))
  have hAndB := hΩ (modalKAndBwd A V) (mem_modalKTheory_iff.mpr (Or.inr (Or.inl rfl)))
  have hOrF := hΩ (modalKOrFwd A V) (mem_modalKTheory_iff.mpr (by simp))
  have hOrB := hΩ (modalKOrBwd A V) (mem_modalKTheory_iff.mpr (by simp))
  have hNegF := hΩ (modalKNegFwd A V) (mem_modalKTheory_iff.mpr (by simp))
  have hNegB := hΩ (modalKNegBwd A V) (mem_modalKTheory_iff.mpr (by simp))
  have hBoxF := hΩ (modalKBoxFwd A V) (mem_modalKTheory_iff.mpr (by simp))
  have hBoxB := hΩ (modalKBoxBwd A V) (mem_modalKTheory_iff.mpr (by simp))
  simp only [modalKAndFwd, modalKAndBwd, modalKOrFwd, modalKOrBwd, modalKNegFwd, modalKNegBwd,
    modalKBoxFwd, modalKBoxBwd, BoundedMetaFormula.realize_all,
    BoundedMetaFormula.realize_imp, BoundedMetaFormula.realize_and, BoundedMetaFormula.realize_or,
    BoundedMetaFormula.realize_bot, imp_false, realize_modalSatB, realize_modalAccB,
    realize_op_and, realize_op_or, realize_op_neg, realize_op_box, modalBVar, Term.realize_var,
    Sum.elim_inr, snoc2_0, snoc2_1, snoc3_0, snoc3_1, snoc3_2]
    at hAndF hAndB hOrF hOrB hNegF hNegB hBoxF hBoxB
  induction φ generalizing w with
  | atom p =>
      have he : (fun i : Fin 0 ↦ (Fin.elim0 i : (modalFusionLang A).Term V).realize v) =
          Fin.elim0 := funext fun i ↦ Fin.elim0 i
      change Structure.RelMap (L := modalFusionLang A) FusionRel.sat
          ![w, Structure.funMap (L := modalFusionLang A) (FusionFunc.atom p)
            (fun i : Fin 0 ↦ (Fin.elim0 i : (modalFusionLang A).Term V).realize v)] ↔
        Structure.RelMap (L := modalFusionLang A) FusionRel.sat
          ![w, Structure.funMap (L := modalFusionLang A) (FusionFunc.atom p) Fin.elim0]
      rw [he]
  | op o args ih =>
      cases o with
      | and =>
          have hargs : (fun i ↦ ((args i).toFusionTerm (F := modalFrameLang)).realize v) =
              ![((args ⟨0, Nat.zero_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v,
                ((args ⟨1, Nat.one_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v] := by
            ext i; fin_cases i <;> rfl
          have hstep := Iff.intro
            (hAndF w (((args ⟨0, Nat.zero_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v)
              (((args ⟨1, Nat.one_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v))
            (hAndB w (((args ⟨0, Nat.zero_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v)
              (((args ⟨1, Nat.one_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v))
          change Structure.RelMap (L := modalFusionLang A) FusionRel.sat
              ![w, Structure.funMap (L := modalFusionLang A)
                (FusionFunc.op (P := basicModalAlphabet A) .and)
                (fun i ↦ ((args i).toFusionTerm (F := modalFrameLang)).realize v)] ↔
            modalExprSat (extractModalPreModel (A := A) (M := M)) w (args ⟨0, Nat.zero_lt_two⟩) ∧
              modalExprSat (extractModalPreModel (A := A) (M := M)) w (args ⟨1, Nat.one_lt_two⟩)
          rw [hargs]
          exact hstep.trans (and_congr (ih ⟨0, Nat.zero_lt_two⟩ w) (ih ⟨1, Nat.one_lt_two⟩ w))
      | or =>
          have hargs : (fun i ↦ ((args i).toFusionTerm (F := modalFrameLang)).realize v) =
              ![((args ⟨0, Nat.zero_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v,
                ((args ⟨1, Nat.one_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v] := by
            ext i; fin_cases i <;> rfl
          have hstep := Iff.intro
            (hOrF w (((args ⟨0, Nat.zero_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v)
              (((args ⟨1, Nat.one_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v))
            (hOrB w (((args ⟨0, Nat.zero_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v)
              (((args ⟨1, Nat.one_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v))
          change Structure.RelMap (L := modalFusionLang A) FusionRel.sat
              ![w, Structure.funMap (L := modalFusionLang A)
                (FusionFunc.op (P := basicModalAlphabet A) .or)
                (fun i ↦ ((args i).toFusionTerm (F := modalFrameLang)).realize v)] ↔
            modalExprSat (extractModalPreModel (A := A) (M := M)) w (args ⟨0, Nat.zero_lt_two⟩) ∨
              modalExprSat (extractModalPreModel (A := A) (M := M)) w (args ⟨1, Nat.one_lt_two⟩)
          rw [hargs]
          exact hstep.trans (or_congr (ih ⟨0, Nat.zero_lt_two⟩ w) (ih ⟨1, Nat.one_lt_two⟩ w))
      | neg =>
          have hargs : (fun i ↦ ((args i).toFusionTerm (F := modalFrameLang)).realize v) =
              ![((args ⟨0, Nat.zero_lt_one⟩).toFusionTerm (F := modalFrameLang)).realize v] := by
            ext i; fin_cases i; rfl
          have hstep := Iff.intro
            (hNegF w (((args ⟨0, Nat.zero_lt_one⟩).toFusionTerm (F := modalFrameLang)).realize v))
            (hNegB w (((args ⟨0, Nat.zero_lt_one⟩).toFusionTerm (F := modalFrameLang)).realize v))
          change Structure.RelMap (L := modalFusionLang A) FusionRel.sat
              ![w, Structure.funMap (L := modalFusionLang A)
                (FusionFunc.op (P := basicModalAlphabet A) .neg)
                (fun i ↦ ((args i).toFusionTerm (F := modalFrameLang)).realize v)] ↔
            ¬ modalExprSat (extractModalPreModel (A := A) (M := M)) w (args ⟨0, Nat.zero_lt_one⟩)
          rw [hargs]
          exact hstep.trans (not_congr (ih ⟨0, Nat.zero_lt_one⟩ w))
      | box =>
          have hargs : (fun i ↦ ((args i).toFusionTerm (F := modalFrameLang)).realize v) =
              ![((args ⟨0, Nat.zero_lt_one⟩).toFusionTerm (F := modalFrameLang)).realize v] := by
            ext i; fin_cases i; rfl
          have hstep := Iff.intro
            (hBoxF w (((args ⟨0, Nat.zero_lt_one⟩).toFusionTerm (F := modalFrameLang)).realize v))
            (hBoxB w (((args ⟨0, Nat.zero_lt_one⟩).toFusionTerm (F := modalFrameLang)).realize v))
          have hacc : ∀ u : M,
              Structure.RelMap (L := modalFusionLang A)
                (FusionRel.frameRel ModalFrameRel.acc) ![w, u] ↔
              modalAcc (extractModalPreModel (A := A) (M := M)) w u := fun u ↦ by
            refine iff_of_eq (congrArg _ ?_)
            ext i; fin_cases i <;> rfl
          change Structure.RelMap (L := modalFusionLang A) FusionRel.sat
              ![w, Structure.funMap (L := modalFusionLang A)
                (FusionFunc.op (P := basicModalAlphabet A) .box)
                (fun i ↦ ((args i).toFusionTerm (F := modalFrameLang)).realize v)] ↔
            ∀ u, modalAcc (extractModalPreModel (A := A) (M := M)) w u →
              modalExprSat (extractModalPreModel (A := A) (M := M)) u (args ⟨0, Nat.zero_lt_one⟩)
          rw [hargs]
          exact hstep.trans (forall_congr' fun u ↦ imp_congr (hacc u) (ih ⟨0, Nat.zero_lt_one⟩ u))

private theorem extractModal_context_iff_gen {A : Type u} {V : Type w} {M : Type (max u w)}
    [(modalFusionLang A).Structure M] (v : V → M)
    (hΩ : ∀ φ ∈ modalKTheory A V, φ.Realize v Fin.elim0)
    (w : M) {Γ : PropContext (basicModalAlphabet A)}
    (hEmp : Γ.IsEmptyFree ∨
      Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![w, Structure.funMap (L := modalFusionLang A)
          (FusionFunc.ctor (P := basicModalAlphabet A) BasicModalCtor.empty) Fin.elim0]) :
    Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![w, (Γ.toFusionTerm (F := modalFrameLang)).realize v] ↔
      modalContextSat (extractModalPreModel (A := A) (M := M)) w Γ := by
  have hCommaF := hΩ (modalKCommaFwd A V) (mem_modalKTheory_iff.mpr (by simp))
  have hCommaB := hΩ (modalKCommaBwd A V) (mem_modalKTheory_iff.mpr (by simp))
  have hSemiF := hΩ (modalKSemiFwd A V) (mem_modalKTheory_iff.mpr (by simp))
  have hSemiB := hΩ (modalKSemiBwd A V) (mem_modalKTheory_iff.mpr (by simp))
  simp only [modalKCommaFwd, modalKCommaBwd, modalKSemiFwd, modalKSemiBwd,
    BoundedMetaFormula.realize_all, BoundedMetaFormula.realize_imp,
    BoundedMetaFormula.realize_and, BoundedMetaFormula.realize_or, realize_modalSatB,
    realize_ctor_comma, realize_ctor_semi, modalBVar, Term.realize_var, Sum.elim_inr,
    snoc3_0, snoc3_1, snoc3_2]
    at hCommaF hCommaB hSemiF hSemiB
  induction Γ with
  | form φ => exact extractModal_expr_iff v hΩ w φ
  | ctor c args ih =>
      cases c with
      | empty =>
          have hsatE : Structure.RelMap (L := modalFusionLang A) FusionRel.sat
              ![w, Structure.funMap (L := modalFusionLang A)
                (FusionFunc.ctor (P := basicModalAlphabet A) BasicModalCtor.empty) Fin.elim0] :=
            hEmp.elim False.elim id
          have he : (fun i ↦ ((args i).toFusionTerm (F := modalFrameLang)).realize v) =
              Fin.elim0 := funext fun i ↦ Fin.elim0 i
          change Structure.RelMap (L := modalFusionLang A) FusionRel.sat
              ![w, Structure.funMap (L := modalFusionLang A)
                (FusionFunc.ctor (P := basicModalAlphabet A) .empty)
                (fun i ↦ ((args i).toFusionTerm (F := modalFrameLang)).realize v)] ↔ True
          rw [he]
          exact ⟨fun _ ↦ trivial, fun _ ↦ hsatE⟩
      | comma =>
          have hargs : (fun i ↦ ((args i).toFusionTerm (F := modalFrameLang)).realize v) =
              ![((args ⟨0, Nat.zero_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v,
                ((args ⟨1, Nat.one_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v] := by
            ext i; fin_cases i <;> rfl
          have hstep := Iff.intro
            (hCommaF w (((args ⟨0, Nat.zero_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v)
              (((args ⟨1, Nat.one_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v))
            (hCommaB w (((args ⟨0, Nat.zero_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v)
              (((args ⟨1, Nat.one_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v))
          have h0 := ih ⟨0, Nat.zero_lt_two⟩ (hEmp.imp And.left id)
          have h1 := ih ⟨1, Nat.one_lt_two⟩ (hEmp.imp And.right id)
          change Structure.RelMap (L := modalFusionLang A) FusionRel.sat
              ![w, Structure.funMap (L := modalFusionLang A)
                (FusionFunc.ctor (P := basicModalAlphabet A) .comma)
                (fun i ↦ ((args i).toFusionTerm (F := modalFrameLang)).realize v)] ↔
            modalContextSat (extractModalPreModel (A := A) (M := M)) w (args ⟨0, Nat.zero_lt_two⟩) ∧
              modalContextSat (extractModalPreModel (A := A) (M := M)) w (args ⟨1, Nat.one_lt_two⟩)
          rw [hargs]
          exact hstep.trans (and_congr h0 h1)
      | semi =>
          have hargs : (fun i ↦ ((args i).toFusionTerm (F := modalFrameLang)).realize v) =
              ![((args ⟨0, Nat.zero_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v,
                ((args ⟨1, Nat.one_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v] := by
            ext i; fin_cases i <;> rfl
          have hstep := Iff.intro
            (hSemiF w (((args ⟨0, Nat.zero_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v)
              (((args ⟨1, Nat.one_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v))
            (hSemiB w (((args ⟨0, Nat.zero_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v)
              (((args ⟨1, Nat.one_lt_two⟩).toFusionTerm (F := modalFrameLang)).realize v))
          have h0 := ih ⟨0, Nat.zero_lt_two⟩ (hEmp.imp And.left id)
          have h1 := ih ⟨1, Nat.one_lt_two⟩ (hEmp.imp And.right id)
          change Structure.RelMap (L := modalFusionLang A) FusionRel.sat
              ![w, Structure.funMap (L := modalFusionLang A)
                (FusionFunc.ctor (P := basicModalAlphabet A) .semi)
                (fun i ↦ ((args i).toFusionTerm (F := modalFrameLang)).realize v)] ↔
            modalContextSat (extractModalPreModel (A := A) (M := M)) w (args ⟨0, Nat.zero_lt_two⟩) ∨
              modalContextSat (extractModalPreModel (A := A) (M := M)) w (args ⟨1, Nat.one_lt_two⟩)
          rw [hargs]
          exact hstep.trans (or_congr h0 h1)

/-- The full modal theory `modalKTheoryFull A V` defines the Kripke semantics `modalKSemantics A`
in both directions (soundness and completeness). -/
theorem modalKTheoryFull_defines_modalKSemantics (A : Type u) (V : Type w) :
    DefinesSemantics (modalKTheoryFull A V) (modalKSemantics.{u, max u w} A) := by
  refine ⟨modalKTheoryFull_sentences, fun x Γ Δ ↦ ⟨fun hmc M' _ w hΓ ↦ ?_, fun hval ↦ ?_⟩⟩
  · let M := ModalCarrier M'.frame.World A
    let _ : Nonempty M := ⟨.world w⟩
    let _ : (modalFusionLang A).Structure M := modalCarrierStructure M'
    let v : V → M := fun _ ↦ .world w
    have hsat : ∀ φ ∈ modalKTheoryFull A V + {satAtom (.var x) Γ.toFusionTerm},
        φ.Realize v Fin.elim0 := by
      intro φ hφ
      rcases Multiset.mem_add.mp hφ with hΩ | h1
      · exact modalCarrier_realizes_theoryFull M' v φ hΩ
      · rw [Multiset.mem_singleton] at h1; subst h1
        rw [realize_satAtom_iff]
        exact (modalCarrier_realize_context M' v w Γ).mpr hΓ
    rcases (metaConsequence_def _ _).mp hmc M v hsat with ⟨ψ, hψ, hψ_sat⟩
    rw [Multiset.mem_singleton] at hψ; subst hψ
    rw [realize_satAtom_iff] at hψ_sat
    exact (modalCarrier_realize_context M' v w Δ).mp hψ_sat
  · rw [metaConsequence_def]
    intro M _ _ v hsat
    have hΩ : ∀ φ ∈ modalKTheory A V, φ.Realize v Fin.elim0 := fun φ hφ ↦
      hsat φ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hφ))))
    have hEmp : Structure.RelMap (L := modalFusionLang A) FusionRel.sat
        ![v x, Structure.funMap (L := modalFusionLang A)
          (FusionFunc.ctor (P := basicModalAlphabet A) BasicModalCtor.empty) Fin.elim0] := by
      have h := hsat (modalKEmptyAx A V)
        (Multiset.mem_add.mpr
          (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))))
      have h' : (modalSatB (modalBVar 0) (modalCtorTerm .empty Fin.elim0)).Realize
          v (Fin.snoc Fin.elim0 (v x)) :=
        (BoundedMetaFormula.realize_all _ _ _).mp h (v x)
      rw [realize_modalSatB] at h'
      simpa [realize_ctor_empty, modalBVar, snoc1_0] using h'
    have hΓ := hsat (satAtom (.var x) Γ.toFusionTerm)
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
    rw [realize_satAtom_iff] at hΓ
    have hΓ' := (extractModal_context_iff_gen v hΩ (v x) (Or.inr hEmp)).mp hΓ
    have hΔ' := hval (extractModalPreModel (A := A) (M := M)) (Set.mem_univ _) (v x) hΓ'
    refine ⟨satAtom (.var x) Δ.toFusionTerm, Multiset.mem_singleton_self _, ?_⟩
    rw [realize_satAtom_iff]
    exact (extractModal_context_iff_gen v hΩ (v x) (Or.inr hEmp)).mpr hΔ'

/-- On empty-free modal contexts, `modalKTheory A V` (without the unit axiom `∀ w, (w : ∅)`)
already defines `modalKSemantics A`. -/
theorem modalKTheory_defines_modalKSemantics_emptyFree (A : Type u) (V : Type w) (x : V)
    {Γ Δ : PropContext (basicModalAlphabet A)} (hΓ : Γ.IsEmptyFree) (hΔ : Δ.IsEmptyFree) :
    MetaConsequence (modalKTheory A V + {satAtom (.var x) Γ.toFusionTerm})
        {satAtom (.var x) Δ.toFusionTerm} ↔
      (modalKSemantics.{u, max u w} A).Valid Γ Δ := by
  constructor
  · intro hmc
    refine ((modalKTheoryFull_defines_modalKSemantics A V).2 x Γ Δ).mp ?_
    rw [metaConsequence_def] at hmc ⊢
    intro M _ _ v hv
    exact hmc M v fun φ hφ ↦ hv φ (by
      rcases Multiset.mem_add.mp hφ with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h1)))
      · exact Multiset.mem_add.mpr (Or.inr h2))
  · intro hval
    rw [metaConsequence_def]
    intro M _ _ v hsat
    have hΩ : ∀ φ ∈ modalKTheory A V, φ.Realize v Fin.elim0 := fun φ hφ ↦
      hsat φ (Multiset.mem_add.mpr (Or.inl hφ))
    have hΓs := hsat (satAtom (.var x) Γ.toFusionTerm)
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))
    rw [realize_satAtom_iff] at hΓs
    have hΓ' := (extractModal_context_iff_gen v hΩ (v x) (Or.inl hΓ)).mp hΓs
    have hΔ' := hval (extractModalPreModel (A := A) (M := M)) (Set.mem_univ _) (v x) hΓ'
    refine ⟨satAtom (.var x) Δ.toFusionTerm, Multiset.mem_singleton_self _, ?_⟩
    rw [realize_satAtom_iff]
    exact (extractModal_context_iff_gen v hΩ (v x) (Or.inl hΔ)).mpr hΔ'

private def emptyFalseSatAux {W : Type w} {A : Type u} :
    ModalCarrier W A → ModalCarrier W A → Prop
  | .world _, _ => False
  | .atom _, x => ∃ w, x = .world w
  | .op .and args, x =>
      emptyFalseSatAux (args ⟨0, Nat.zero_lt_two⟩) x ∧
        emptyFalseSatAux (args ⟨1, Nat.one_lt_two⟩) x
  | .op .or args, x =>
      emptyFalseSatAux (args ⟨0, Nat.zero_lt_two⟩) x ∨
        emptyFalseSatAux (args ⟨1, Nat.one_lt_two⟩) x
  | .op .neg args, x => ¬ emptyFalseSatAux (args ⟨0, Nat.zero_lt_one⟩) x
  | .op .box _, _ => True
  | .ctor .empty _, _ => False
  | .ctor .comma args, x =>
      emptyFalseSatAux (args ⟨0, Nat.zero_lt_two⟩) x ∧
        emptyFalseSatAux (args ⟨1, Nat.one_lt_two⟩) x
  | .ctor .semi args, x =>
      emptyFalseSatAux (args ⟨0, Nat.zero_lt_two⟩) x ∨
        emptyFalseSatAux (args ⟨1, Nat.one_lt_two⟩) x

@[instance_reducible]
private def emptyFalseCarrierStructure (W : Type w) (A : Type u) :
    (modalFusionLang A).Structure (ModalCarrier W A) where
  funMap {_} f ts :=
    match f with
    | FusionFunc.frameFunc e => Empty.elim e
    | FusionFunc.atom p => .atom p
    | FusionFunc.op o => .op o ts
    | FusionFunc.ctor c => .ctor c ts
  RelMap {_} R ts :=
    match R with
    | FusionRel.frameRel .acc => False
    | FusionRel.sat => emptyFalseSatAux (ts ⟨1, Nat.one_lt_two⟩) (ts ⟨0, Nat.zero_lt_two⟩)

/-- Without the unit clause `modalKEmptyAx` (`∀ w, (w : ∅)`), the 12-sentence theory
`modalKTheory A V` does not define `modalKSemantics A`: `p ⊩_K ∅` holds in every Kripke pre-model,
whereas `modalKTheory A V, (x : p) ⊬ (x : ∅)` when `(w : ∅)` is interpreted as `False`. -/
theorem modalKTheory_not_defines_modalKSemantics (A : Type u) (V : Type w)
    [Nonempty A] [Nonempty V] :
    ¬ DefinesSemantics (modalKTheory A V) (modalKSemantics.{u, u'} A) := by
  intro hdef
  obtain ⟨p₀⟩ := ‹Nonempty A›
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hval : (modalKSemantics.{u, u'} A).Valid (.form (.atom p₀)) modalEmpty :=
    fun _ _ _ _ ↦ trivial
  have hmc := (hdef.2 x₀ (.form (.atom p₀)) modalEmpty).mpr hval
  let W := ULift.{max u w} Unit
  let M := ModalCarrier W A
  let w₀ : W := ⟨()⟩
  let _ : Nonempty M := ⟨.world w₀⟩
  let _ : (modalFusionLang A).Structure M := emptyFalseCarrierStructure W A
  let v : V → M := fun _ ↦ .world w₀
  have hsat : ∀ φ ∈ modalKTheory A V +
      {satAtom (F := modalFrameLang) (.var x₀)
        (PropContext.form (P := basicModalAlphabet A) (.atom p₀)).toFusionTerm},
      φ.Realize v Fin.elim0 := by
    intro φ hφ
    rcases Multiset.mem_add.mp hφ with hΩ | h1
    · rw [mem_modalKTheory_iff] at hΩ
      rcases hΩ with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · intro a b c h; exact h
      · intro a b c h; exact h
      · intro a b c h; exact h
      · intro a b c h; exact h
      · intro a b h; exact h
      · intro a b h; exact h
      · intro a b _ _ hu; exact False.elim hu
      · intro a b _; trivial
      · intro a b c h; exact h
      · intro a b c h; exact h
      · intro a b c h; exact h
      · intro a b c h; exact h
    · rw [Multiset.mem_singleton] at h1; subst h1
      rw [realize_satAtom_iff]
      exact ⟨w₀, rfl⟩
  rcases (metaConsequence_def _ _).mp hmc M v hsat with ⟨ψ, hψ, hψ_sat⟩
  rw [Multiset.mem_singleton] at hψ; subst hψ
  rw [realize_satAtom_iff] at hψ_sat
  exact hψ_sat

end ModalKDefinition

end Papers.arxiv_2301_02125
