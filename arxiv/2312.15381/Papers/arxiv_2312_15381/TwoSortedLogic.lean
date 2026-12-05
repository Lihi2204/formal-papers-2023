module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łyczak, "Classical Mereology is
   Axiomatizable Using Primitive Fusion in Two Sorted Logic", arXiv:2312.15381,
   https://arxiv.org/abs/2312.15381. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.MultiSorted.ModelCompleteness

import Mathlib.Tactic.FinCases

/-!
# Two-Sorted Logic Framework for Classical Mereology

This module formalizes the two-sorted first-order logical framework of Marcin Łyczak,
*Classical Mereology is Axiomatizable Using Primitive Fusion in Two-Sorted Logic*
(`arXiv:2312.15381`, Section 1), built directly on `FirstOrder.MSLanguage`:

- The two sorts `MereologySort.ind` (individuals $x, y, z, \dots$) and `MereologySort.plur`
  (pluralities $xx, yy, zz, \dots$).
- The shared two-sorted language `mereologyLang` with relation symbols for plural membership
  $\prec$ (`isOneOf`), mereological fusion $F_{zz} x$ (`fusion`), inclusive parthood $P xy$
  (`part`), proper parthood $PP xy$ (`properPart`), overlap $O xy$ (`overlap`), minimal upper
  bound $\mathrm{Mub}_{zz} x$ (`mub`), and function symbols for singleton $\mathsf{I} y$ (`sing`),
  union $yy \cup zz$ (`union`), intersection $yy \cap zz$ (`inter`), and components
  $\mathsf{U} zz$ (`comp`), together with the sublanguages `fusionLang`, `partLang`, and
  `properPartLang` and their canonical language inclusions.
- The syntactic unrestricted comprehension schema `comprehensionSentence` and the plural
  background theory `pluralLogicTheory` (including the defining axioms for $\mathsf{I}$, $\cup$,
  and $\cap$ and the syntactic formulas for $\preccurlyeq$ and $\approx$).
- The semantic predicate `IsPluralModel` for `mereologyLang`-structures modeling
  `pluralLogicTheory`, together with the plural algebra API (`Subplur`, `PlurEq`, and union
  congruence lemmas).

## Main declarations

- `Papers.arxiv_2312_15381.MereologySort`: the two sorts `ind` and `plur`.
- `Papers.arxiv_2312_15381.mereologyLang`, `Papers.arxiv_2312_15381.fusionLang`,
  `Papers.arxiv_2312_15381.partLang`, `Papers.arxiv_2312_15381.properPartLang`, and canonical
  inclusions `Papers.arxiv_2312_15381.fusionLangHom`, `Papers.arxiv_2312_15381.partLangHom`,
  `Papers.arxiv_2312_15381.properPartLangHom`.
- `Papers.arxiv_2312_15381.comprehensionSentence`, `Papers.arxiv_2312_15381.singDefSentence`,
  `Papers.arxiv_2312_15381.unionDefSentence`, `Papers.arxiv_2312_15381.interDefSentence`,
  `Papers.arxiv_2312_15381.pluralLogicTheory`: syntactic unrestricted comprehension schema and
  plural operations in `FirstOrder.MSLanguage`.
- `Papers.arxiv_2312_15381.IsPluralModel`, `Papers.arxiv_2312_15381.Subplur`,
  `Papers.arxiv_2312_15381.PlurEq`: semantic plural models and subplurality/coextensionality
  calculus.

## Source correspondence

Corresponds to `main.tex`, Section 1:
- Two sorts (individuals and pluralities) and membership predicate $\prec$:
  `Papers.arxiv_2312_15381.MereologySort`, `Papers.arxiv_2312_15381.MereologyRel.isOneOf`,
  `Papers.arxiv_2312_15381.IsPluralModel`.
- Unrestricted comprehension schema: `Papers.arxiv_2312_15381.comprehensionSentence`,
  `Papers.arxiv_2312_15381.pluralLogicTheory`,
  `Papers.arxiv_2312_15381.IsPluralModel.comprehension`.
- Instantiations `\label{I}` ($\mathsf{I}$), `\label{cup}` ($\cup$), `\label{cap}` ($\cap$),
  `\label{are}` ($\preccurlyeq$), `\label{=}` ($\approx$):
  `Papers.arxiv_2312_15381.singDefSentence`, `Papers.arxiv_2312_15381.unionDefSentence`,
  `Papers.arxiv_2312_15381.interDefSentence`, `Papers.arxiv_2312_15381.subplurFormula`,
  `Papers.arxiv_2312_15381.plurEqFormula`, `Papers.arxiv_2312_15381.Subplur`,
  `Papers.arxiv_2312_15381.PlurEq`.
-/

@[expose] public section

namespace Papers.arxiv_2312_15381

universe u

open FirstOrder FirstOrder.MSLanguage
open scoped FirstOrder.MSLanguage

/-! ### 1. The Two Sorts and Dependent Tuple Helpers -/

/-- The two sorts of plural mereological logic: individuals (`ind`) and pluralities (`plur`). -/
inductive MereologySort : Type
  /-- First sort: individuals $x, y, z, \dots$. -/
  | ind
  /-- Second sort: pluralities $xx, yy, zz, \dots$. -/
  | plur
  deriving DecidableEq, Repr

namespace MereologySort

/-- `MereologySort` is finite with two elements. -/
instance instFintype : Fintype MereologySort where
  elems := {.ind, .plur}
  complete := fun s ↦ by cases s <;> simp

/-- `MereologySort` has two distinct sorts (`ind ≠ plur`). -/
instance instNontrivial : Nontrivial MereologySort :=
  ⟨⟨.ind, .plur, by decide⟩⟩

/-- Canonical sort-indexed carrier family associating `X` to `ind` and `P` to `plur`. -/
@[simp] def carrier (X : Type u) (P : Type u) : MereologySort → Type u
  | .ind => X
  | .plur => P

/-- Definitional unfolding of `MereologySort.carrier`. -/
lemma carrier_def (X : Type u) (P : Type u) (s : MereologySort) :
    carrier X P s = match s with | .ind => X | .plur => P := by
  cases s <;> rfl

end MereologySort

/-- Unary sort profile `Fin 1 → MereologySort` with sole entry `s`. -/
def sig1 (s : MereologySort) : Fin 1 → MereologySort
  | ⟨0, _⟩ => s

/-- Binary sort profile `Fin 2 → MereologySort` with entries `(s₁, s₂)`. -/
def sig2 (s₁ s₂ : MereologySort) : Fin 2 → MereologySort
  | ⟨0, _⟩ => s₁
  | ⟨1, _⟩ => s₂

/-- Dependent unary tuple over `sig1 s`. -/
def tup1 {F : MereologySort → Type*} {s : MereologySort} (a : F s) :
    ∀ i : Fin 1, F (sig1 s i)
  | ⟨0, _⟩ => a

/-- Dependent binary tuple over `sig2 s₁ s₂`. -/
def tup2 {F : MereologySort → Type*} {s₁ s₂ : MereologySort} (a : F s₁) (b : F s₂) :
    ∀ i : Fin 2, F (sig2 s₁ s₂ i)
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-- Applying a sort-indexed map pointwise to `tup1 a` equals `tup1 (f s a)`. -/
lemma map_tup1 {F G : MereologySort → Type*} (f : ∀ s, F s → G s) {s : MereologySort} (a : F s) :
    (fun i : Fin 1 ↦ f (sig1 s i) (tup1 a i)) = tup1 (f s a) := by
  funext i; fin_cases i; rfl

/-- Applying a sort-indexed map pointwise to `tup2 a b` equals `tup2 (f s₁ a) (f s₂ b)`. -/
lemma map_tup2 {F G : MereologySort → Type*} (f : ∀ s, F s → G s) {s₁ s₂ : MereologySort}
    (a : F s₁) (b : F s₂) :
    (fun i : Fin 2 ↦ f (sig2 s₁ s₂ i) (tup2 a b i)) = tup2 (f s₁ a) (f s₂ b) := by
  funext i; fin_cases i <;> rfl

/-! ### 2. Multi-Sorted Languages for Mereology -/

/-- Function symbols of the full two-sorted mereological language:
- `sing` ($\mathsf{I}$): individual to singleton plurality,
- `union` ($\cup$) and `inter` ($\cap$): binary operations on pluralities,
- `comp` ($\mathsf{U}$): unary operation sending a plurality $zz$ to its plurality of components. -/
inductive MereologyFunc : (n : ℕ) → (Fin n → MereologySort) → MereologySort → Type
  /-- Singleton plurality term constructor $\mathsf{I} y$. -/
  | sing : MereologyFunc 1 (sig1 .ind) .plur
  /-- Union of two pluralities $yy \cup zz$. -/
  | union : MereologyFunc 2 (sig2 .plur .plur) .plur
  /-- Intersection of two pluralities $yy \cap zz$. -/
  | inter : MereologyFunc 2 (sig2 .plur .plur) .plur
  /-- Components-of function symbol $\mathsf{U} zz$. -/
  | comp : MereologyFunc 1 (sig1 .plur) .plur

/-- Relation symbols of the full two-sorted mereological language:
- `isOneOf` ($\prec$): individual $x$ is one of plurality $zz$,
- `fusion` ($F$): individual $x$ is a mereological fusion of plurality $zz$ ($F_{zz} x$),
- `part` ($P$): inclusive parthood ($P xy$),
- `properPart` ($PP$): proper parthood ($PP xy$),
- `overlap` ($O$): overlap ($O xy$),
- `mub` ($\mathrm{Mub}$): minimal upper bound ($\mathrm{Mub}_{zz} x$). -/
inductive MereologyRel : (n : ℕ) → (Fin n → MereologySort) → Type
  /-- Plural membership $x \prec zz$. -/
  | isOneOf : MereologyRel 2 (sig2 .ind .plur)
  /-- Mereological fusion $F_{zz} x$ (arguments `(zz, x)`). -/
  | fusion : MereologyRel 2 (sig2 .plur .ind)
  /-- Inclusive parthood $P x y$. -/
  | part : MereologyRel 2 (sig2 .ind .ind)
  /-- Proper parthood $PP x y$. -/
  | properPart : MereologyRel 2 (sig2 .ind .ind)
  /-- Mereological overlap $O x y$. -/
  | overlap : MereologyRel 2 (sig2 .ind .ind)
  /-- Minimal upper bound $\mathrm{Mub}_{zz} x$ (arguments `(zz, x)`). -/
  | mub : MereologyRel 2 (sig2 .plur .ind)

/-- The full two-sorted language `mereologyLang` containing plural logic symbols (`≺`, `I`, `∪`,
`∩`), the components symbol `U`, and the mereological predicates `F`, `P`, `PP`, `O`, `Mub`. -/
def mereologyLang : MSLanguage.{0, 0, 0} MereologySort where
  Functions := MereologyFunc
  Relations := MereologyRel

/-- Definitional unfolding of `mereologyLang`. -/
lemma mereologyLang_def :
    mereologyLang = ⟨MereologyFunc, MereologyRel⟩ := rfl

/-- Function symbols of the pure two-sorted plural base language (no mereological primitives). -/
inductive PluralFunc : (n : ℕ) → (Fin n → MereologySort) → MereologySort → Type
  /-- Singleton plurality term constructor $\mathsf{I} y$. -/
  | sing : PluralFunc 1 (sig1 .ind) .plur
  /-- Union of two pluralities $yy \cup zz$. -/
  | union : PluralFunc 2 (sig2 .plur .plur) .plur
  /-- Intersection of two pluralities $yy \cap zz$. -/
  | inter : PluralFunc 2 (sig2 .plur .plur) .plur

/-- Relation symbols of the fusion-primitive language: $\prec$ and $F$. -/
inductive FusionRel : (n : ℕ) → (Fin n → MereologySort) → Type
  /-- Plural membership $x \prec zz$. -/
  | isOneOf : FusionRel 2 (sig2 .ind .plur)
  /-- Primitive mereological fusion $F_{zz} x$. -/
  | fusion : FusionRel 2 (sig2 .plur .ind)

/-- The two-sorted language of $\mathsf{GEM}^{\mathsf{pl}}_F$ with primitive fusion $F$ and
components function symbol $\mathsf{U}$. -/
def fusionLang : MSLanguage.{0, 0, 0} MereologySort where
  Functions := MereologyFunc
  Relations := FusionRel

/-- Definitional unfolding of `fusionLang`. -/
lemma fusionLang_def : fusionLang = ⟨MereologyFunc, FusionRel⟩ := rfl

/-- Relation symbols of the inclusive-part-primitive language: $\prec$ and $P$. -/
inductive PartRel : (n : ℕ) → (Fin n → MereologySort) → Type
  /-- Plural membership $x \prec zz$. -/
  | isOneOf : PartRel 2 (sig2 .ind .plur)
  /-- Primitive inclusive parthood $P x y$. -/
  | part : PartRel 2 (sig2 .ind .ind)

/-- The two-sorted language of $\mathsf{GEM}^{\mathsf{pl}}_P$ with primitive parthood $P$. -/
def partLang : MSLanguage.{0, 0, 0} MereologySort where
  Functions := PluralFunc
  Relations := PartRel

/-- Definitional unfolding of `partLang`. -/
lemma partLang_def : partLang = ⟨PluralFunc, PartRel⟩ := rfl

/-- Relation symbols of the proper-part-primitive language: $\prec$ and $PP$. -/
inductive ProperPartRel : (n : ℕ) → (Fin n → MereologySort) → Type
  /-- Plural membership $x \prec zz$. -/
  | isOneOf : ProperPartRel 2 (sig2 .ind .plur)
  /-- Primitive proper parthood $PP x y$. -/
  | properPart : ProperPartRel 2 (sig2 .ind .ind)

/-- The two-sorted language with primitive proper parthood $PP$. -/
def properPartLang : MSLanguage.{0, 0, 0} MereologySort where
  Functions := PluralFunc
  Relations := ProperPartRel

/-- Definitional unfolding of `properPartLang`. -/
lemma properPartLang_def : properPartLang = ⟨PluralFunc, ProperPartRel⟩ := rfl

/-- Canonical inclusion morphism from `fusionLang` into `mereologyLang`. -/
def fusionLangHom : fusionLang →ᴸ mereologyLang where
  onFunction f := f
  onRelation
    | .isOneOf => .isOneOf
    | .fusion => .fusion

private lemma fusionRel_subsingleton {n : ℕ} {σ : Fin n → MereologySort}
    (r₁ r₂ : FusionRel n σ) : r₁ = r₂ := by
  cases r₁ with
  | isOneOf =>
    have h : ∀ {σ'} (r : FusionRel 2 σ') (hσ : σ' = sig2 .ind .plur),
        hσ ▸ r = FusionRel.isOneOf := by
      rintro _ r hσ
      cases r with
      | isOneOf => rfl
      | fusion =>
        have := congrFun hσ ⟨0, by decide⟩
        simp [sig2] at this
    exact (h r₂ rfl).symm
  | fusion =>
    have h : ∀ {σ'} (r : FusionRel 2 σ') (hσ : σ' = sig2 .plur .ind),
        hσ ▸ r = FusionRel.fusion := by
      rintro _ r hσ
      cases r with
      | fusion => rfl
      | isOneOf =>
        have := congrFun hσ ⟨0, by decide⟩
        simp [sig2] at this
    exact (h r₂ rfl).symm

/-- `fusionLangHom` is injective on all function and relation symbols. -/
theorem isInjective_fusionLangHom : fusionLangHom.IsInjective :=
  ⟨fun {_ _ _} _ _ h ↦ h, fun {_ _} r₁ r₂ _ ↦ fusionRel_subsingleton r₁ r₂⟩

/-- Canonical embedding of `PluralFunc` into `MereologyFunc`. -/
def pluralFuncToMereology :
    ∀ {n : ℕ} {σ : Fin n → MereologySort} {s : MereologySort},
      PluralFunc n σ s → MereologyFunc n σ s
  | _, _, _, .sing => .sing
  | _, _, _, .union => .union
  | _, _, _, .inter => .inter

/-- Canonical inclusion morphism from `partLang` into `mereologyLang`. -/
def partLangHom : partLang →ᴸ mereologyLang where
  onFunction := pluralFuncToMereology
  onRelation
    | .isOneOf => .isOneOf
    | .part => .part

private lemma partRel_subsingleton {n : ℕ} {σ : Fin n → MereologySort}
    (r₁ r₂ : PartRel n σ) : r₁ = r₂ := by
  cases r₁ with
  | isOneOf =>
    have h : ∀ {σ'} (r : PartRel 2 σ') (hσ : σ' = sig2 .ind .plur),
        hσ ▸ r = PartRel.isOneOf := by
      rintro _ r hσ
      cases r with
      | isOneOf => rfl
      | part =>
        have := congrFun hσ ⟨1, by decide⟩
        simp [sig2] at this
    exact (h r₂ rfl).symm
  | part =>
    have h : ∀ {σ'} (r : PartRel 2 σ') (hσ : σ' = sig2 .ind .ind),
        hσ ▸ r = PartRel.part := by
      rintro _ r hσ
      cases r with
      | part => rfl
      | isOneOf =>
        have := congrFun hσ ⟨1, by decide⟩
        simp [sig2] at this
    exact (h r₂ rfl).symm

/-- `partLangHom` is injective on all function and relation symbols. -/
theorem isInjective_partLangHom : partLangHom.IsInjective := by
  refine ⟨fun {_ _ _} f₁ f₂ h ↦ ?_, fun {_ _} r₁ r₂ _ ↦ partRel_subsingleton r₁ r₂⟩
  cases f₁ <;> cases f₂ <;> first | rfl | cases h

/-- Canonical inclusion morphism from `properPartLang` into `mereologyLang`. -/
def properPartLangHom : properPartLang →ᴸ mereologyLang where
  onFunction := pluralFuncToMereology
  onRelation
    | .isOneOf => .isOneOf
    | .properPart => .properPart

private lemma properPartRel_subsingleton {n : ℕ} {σ : Fin n → MereologySort}
    (r₁ r₂ : ProperPartRel n σ) : r₁ = r₂ := by
  cases r₁ with
  | isOneOf =>
    have h : ∀ {σ'} (r : ProperPartRel 2 σ') (hσ : σ' = sig2 .ind .plur),
        hσ ▸ r = ProperPartRel.isOneOf := by
      rintro _ r hσ
      cases r with
      | isOneOf => rfl
      | properPart =>
        have := congrFun hσ ⟨1, by decide⟩
        simp [sig2] at this
    exact (h r₂ rfl).symm
  | properPart =>
    have h : ∀ {σ'} (r : ProperPartRel 2 σ') (hσ : σ' = sig2 .ind .ind),
        hσ ▸ r = ProperPartRel.properPart := by
      rintro _ r hσ
      cases r with
      | properPart => rfl
      | isOneOf =>
        have := congrFun hσ ⟨1, by decide⟩
        simp [sig2] at this
    exact (h r₂ rfl).symm

/-- `properPartLangHom` is injective on all function and relation symbols. -/
theorem isInjective_properPartLangHom : properPartLangHom.IsInjective := by
  refine ⟨fun {_ _ _} f₁ f₂ h ↦ ?_, fun {_ _} r₁ r₂ _ ↦ properPartRel_subsingleton r₁ r₂⟩
  cases f₁ <;> cases f₂ <;> first | rfl | cases h

/-! ### 3. Syntactic Term and Formula Constructors in `mereologyLang` -/

section SyntaxHelpers

variable {α : MereologySort → Type*} {Γ : List MereologySort}

/-- Bound variable term of sort `s` in `mereologyLang`. -/
abbrev bvarTerm {s : MereologySort} (v : BVar Γ s) :
    mereologyLang.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s :=
  MSTerm.var (.inr v)

/-- Free variable term of sort `s` in `mereologyLang`. -/
abbrev fvarTerm {s : MereologySort} (a : α s) :
    mereologyLang.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s :=
  MSTerm.var (.inl a)

/-- Syntactic singleton plurality term $\mathsf{I}(t)$. -/
def singTerm (t : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .ind) :
    mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur :=
  MSTerm.func .sing (tup1 t)

/-- Syntactic union plurality term $t_1 \cup t_2$. -/
def unionTerm (t₁ t₂ : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur) :
    mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur :=
  MSTerm.func .union (tup2 t₁ t₂)

/-- Syntactic intersection plurality term $t_1 \cap t_2$. -/
def interTerm (t₁ t₂ : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur) :
    mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur :=
  MSTerm.func .inter (tup2 t₁ t₂)

/-- Syntactic components-of plurality term $\mathsf{U}(t)$. -/
def compTerm (t : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur) :
    mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur :=
  MSTerm.func .comp (tup1 t)

/-- Atomic membership formula $x \prec zz$. -/
def isOneOfFormula (x : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .ind)
    (zz : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur) :
    mereologyLang.MSBoundedFormula α Γ :=
  MSBoundedFormula.rel .isOneOf (tup2 x zz)

/-- Atomic fusion formula $F_{zz} x$. -/
def fusionFormula (zz : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur)
    (x : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .ind) :
    mereologyLang.MSBoundedFormula α Γ :=
  MSBoundedFormula.rel .fusion (tup2 zz x)

/-- Atomic inclusive-parthood formula $P x y$. -/
def partFormula (x y : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .ind) :
    mereologyLang.MSBoundedFormula α Γ :=
  MSBoundedFormula.rel .part (tup2 x y)

/-- Atomic proper-parthood formula $PP x y$. -/
def properPartFormula (x y : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .ind) :
    mereologyLang.MSBoundedFormula α Γ :=
  MSBoundedFormula.rel .properPart (tup2 x y)

/-- Atomic overlap formula $O x y$. -/
def overlapFormula (x y : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .ind) :
    mereologyLang.MSBoundedFormula α Γ :=
  MSBoundedFormula.rel .overlap (tup2 x y)

/-- Atomic minimal-upper-bound formula $\mathrm{Mub}_{zz} x$. -/
def mubFormula (zz : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur)
    (x : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .ind) :
    mereologyLang.MSBoundedFormula α Γ :=
  MSBoundedFormula.rel .mub (tup2 zz x)

/-- Weakening a term by pushing one bound variable onto the front of `Γ`. -/
def shiftTerm {s₀ s : MereologySort}
    (t : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar (s₀ :: Γ) r) s :=
  t.relabel (fun _ ↦ Sum.map id BVar.succ)

/-- Realization of `shiftTerm` under `BVar.cons`. -/
@[simp] lemma realize_shiftTerm {M : MereologySort → Type*} [mereologyLang.MSStructure M]
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s} {s₀ s : MereologySort} (a : M s₀)
    (t : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    (shiftTerm (s₀ := s₀) t).realize (fun r ↦ Sum.elim (v r) (@BVar.cons _ M s₀ Γ a xs r)) =
      t.realize (fun r ↦ Sum.elim (v r) (@xs r)) := by
  simp only [shiftTerm, MSTerm.realize_relabel]
  congr 1
  funext r x
  cases x <;> rfl

/-- Syntactic subplurality formula $xx \preccurlyeq yy \leftrightarrow \forall z (z \prec xx \to
z \prec yy)$ (`\label{are}`). -/
def subplurFormula (xx yy : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur) :
    mereologyLang.MSBoundedFormula α Γ :=
  MSBoundedFormula.all .ind
    (isOneOfFormula (bvarTerm .zero) (shiftTerm xx) ⟹
      isOneOfFormula (bvarTerm .zero) (shiftTerm yy))

/-- Syntactic plurality coextensionality formula $xx \approx yy \leftrightarrow
xx \preccurlyeq yy \land yy \preccurlyeq xx$ (`\label{=}`). -/
def plurEqFormula (xx yy : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur) :
    mereologyLang.MSBoundedFormula α Γ :=
  subplurFormula xx yy ⊓ subplurFormula yy xx

/-- Bound-variable renaming that inserts a new binder of sort `s₁` immediately behind the head
binder of sort `s₀`. -/
def insertSecondBVar {s₀ s₁ : MereologySort} {Γ : List MereologySort} :
    ∀ ⦃s : MereologySort⦄, BVar (s₀ :: Γ) s → BVar (s₀ :: s₁ :: Γ) s
  | _, .zero => .zero
  | _, .succ w => .succ (.succ w)

/-- Universal closure of a bounded formula with empty free variables over its context `Γ`. -/
def closeAll : ∀ {Γ : List MereologySort},
    mereologyLang.MSBoundedFormula (fun _ ↦ Empty) Γ → mereologyLang.MSSentence
  | [], φ => φ
  | s :: _, φ => closeAll (MSBoundedFormula.all s φ)

/-- Syntactic unrestricted comprehension instance for a formula `φ` with parameter context `Γ` and
distinguished individual variable `BVar.zero`:
$\forall \bar{p}, \exists yy, \forall x, (x \prec yy \leftrightarrow \varphi(x, \bar{p}))$. -/
def comprehensionSentence {Γ : List MereologySort}
    (φ : mereologyLang.MSBoundedFormula (fun _ ↦ Empty) (.ind :: Γ)) :
    mereologyLang.MSSentence :=
  let φShifted : mereologyLang.MSBoundedFormula (fun _ ↦ Empty) (.ind :: .plur :: Γ) :=
    φ.renameBound (insertSecondBVar (s₀ := .ind) (s₁ := .plur))
  closeAll (MSBoundedFormula.ex .plur
    (MSBoundedFormula.all .ind
      (isOneOfFormula (bvarTerm .zero) (bvarTerm (.succ .zero)) ⇔ φShifted)))

/-- The syntactic axiom defining the singleton term constructor `\label{I}`:
$\forall y, \forall x, (x \prec \mathsf{I} y \leftrightarrow x = y)$. -/
def singDefSentence : mereologyLang.MSSentence :=
  MSBoundedFormula.all .ind (MSBoundedFormula.all .ind
    (isOneOfFormula (bvarTerm .zero) (singTerm (bvarTerm (.succ .zero))) ⇔
      MSBoundedFormula.equal (bvarTerm .zero) (bvarTerm (.succ .zero))))

/-- The syntactic axiom defining binary plurality union `\label{cup}`:
$\forall yy, \forall zz, \forall x,
(x \prec yy \cup zz \leftrightarrow x \prec yy \lor x \prec zz)$. -/
def unionDefSentence : mereologyLang.MSSentence :=
  MSBoundedFormula.all .plur (MSBoundedFormula.all .plur (MSBoundedFormula.all .ind
    (isOneOfFormula (bvarTerm .zero)
      (unionTerm (bvarTerm (.succ (.succ .zero))) (bvarTerm (.succ .zero))) ⇔
      (isOneOfFormula (bvarTerm .zero) (bvarTerm (.succ (.succ .zero))) ⊔
        isOneOfFormula (bvarTerm .zero) (bvarTerm (.succ .zero))))))

/-- The syntactic axiom defining binary plurality intersection `\label{cap}`:
$\forall yy, \forall zz, \forall x,
(x \prec yy \cap zz \leftrightarrow x \prec yy \land x \prec zz)$. -/
def interDefSentence : mereologyLang.MSSentence :=
  MSBoundedFormula.all .plur (MSBoundedFormula.all .plur (MSBoundedFormula.all .ind
    (isOneOfFormula (bvarTerm .zero)
      (interTerm (bvarTerm (.succ (.succ .zero))) (bvarTerm (.succ .zero))) ⇔
      (isOneOfFormula (bvarTerm .zero) (bvarTerm (.succ (.succ .zero))) ⊓
        isOneOfFormula (bvarTerm .zero) (bvarTerm (.succ .zero))))))

/-- The syntactic theory of the two-sorted plural background logic: all instances of unrestricted
comprehension together with the defining axioms for $\mathsf{I}$, $\cup$, and $\cap$. -/
def pluralLogicTheory : mereologyLang.MSTheory :=
  { τ | (∃ (Γ : List MereologySort)
          (φ : mereologyLang.MSBoundedFormula (fun _ ↦ Empty) (.ind :: Γ)),
          τ = comprehensionSentence φ) ∨
        τ = singDefSentence ∨ τ = unionDefSentence ∨ τ = interDefSentence }

/-- Definitional unfolding of `pluralLogicTheory`. -/
lemma pluralLogicTheory_def :
    pluralLogicTheory =
      { τ | (∃ (Γ : List MereologySort)
              (φ : mereologyLang.MSBoundedFormula (fun _ ↦ Empty) (.ind :: Γ)),
              τ = comprehensionSentence φ) ∨
            τ = singDefSentence ∨ τ = unionDefSentence ∨ τ = interDefSentence } := rfl

/-- Every comprehension sentence belongs to `pluralLogicTheory`. -/
@[simp] lemma comprehensionSentence_mem_pluralLogicTheory {Γ : List MereologySort}
    (φ : mereologyLang.MSBoundedFormula (fun _ ↦ Empty) (.ind :: Γ)) :
    comprehensionSentence φ ∈ pluralLogicTheory :=
  Or.inl ⟨Γ, φ, rfl⟩

/-- `singDefSentence` belongs to `pluralLogicTheory`. -/
@[simp] lemma singDefSentence_mem_pluralLogicTheory :
    singDefSentence ∈ pluralLogicTheory :=
  Or.inr (Or.inl rfl)

/-- `unionDefSentence` belongs to `pluralLogicTheory`. -/
@[simp] lemma unionDefSentence_mem_pluralLogicTheory :
    unionDefSentence ∈ pluralLogicTheory :=
  Or.inr (Or.inr (Or.inl rfl))

/-- `interDefSentence` belongs to `pluralLogicTheory`. -/
@[simp] lemma interDefSentence_mem_pluralLogicTheory :
    interDefSentence ∈ pluralLogicTheory :=
  Or.inr (Or.inr (Or.inr rfl))

end SyntaxHelpers

/-! ### 4. Semantic Realization Helpers for `mereologyLang` -/

section RealizeHelpers

/-- Helper for evaluating `isOneOf` in a `mereologyLang`-structure. -/
abbrev relIsOneOf (M : MereologySort → Type*) [mereologyLang.MSStructure M]
    (x : M .ind) (zz : M .plur) : Prop :=
  tup2 x zz ∈ MSStructure.relMap (L := mereologyLang) MereologyRel.isOneOf

/-- Helper for evaluating `fusion` in a `mereologyLang`-structure. -/
abbrev relFusion (M : MereologySort → Type*) [mereologyLang.MSStructure M]
    (zz : M .plur) (x : M .ind) : Prop :=
  tup2 zz x ∈ MSStructure.relMap (L := mereologyLang) MereologyRel.fusion

/-- Helper for evaluating `part` in a `mereologyLang`-structure. -/
abbrev relPart (M : MereologySort → Type*) [mereologyLang.MSStructure M]
    (x y : M .ind) : Prop :=
  tup2 x y ∈ MSStructure.relMap (L := mereologyLang) MereologyRel.part

/-- Helper for evaluating `properPart` in a `mereologyLang`-structure. -/
abbrev relProperPart (M : MereologySort → Type*) [mereologyLang.MSStructure M]
    (x y : M .ind) : Prop :=
  tup2 x y ∈ MSStructure.relMap (L := mereologyLang) MereologyRel.properPart

/-- Helper for evaluating `overlap` in a `mereologyLang`-structure. -/
abbrev relOverlap (M : MereologySort → Type*) [mereologyLang.MSStructure M]
    (x y : M .ind) : Prop :=
  tup2 x y ∈ MSStructure.relMap (L := mereologyLang) MereologyRel.overlap

/-- Helper for evaluating `mub` in a `mereologyLang`-structure. -/
abbrev relMub (M : MereologySort → Type*) [mereologyLang.MSStructure M]
    (zz : M .plur) (x : M .ind) : Prop :=
  tup2 zz x ∈ MSStructure.relMap (L := mereologyLang) MereologyRel.mub

/-- Helper for evaluating `sing` ($\mathsf{I}$) in a `mereologyLang`-structure. -/
abbrev funSing (M : MereologySort → Type*) [mereologyLang.MSStructure M] (x : M .ind) : M .plur :=
  MSStructure.funMap (L := mereologyLang) MereologyFunc.sing (tup1 x)

/-- Helper for evaluating `union` ($\cup$) in a `mereologyLang`-structure. -/
abbrev funUnion (M : MereologySort → Type*) [mereologyLang.MSStructure M]
    (yy zz : M .plur) : M .plur :=
  MSStructure.funMap (L := mereologyLang) MereologyFunc.union (tup2 yy zz)

/-- Helper for evaluating `inter` ($\cap$) in a `mereologyLang`-structure. -/
abbrev funInter (M : MereologySort → Type*) [mereologyLang.MSStructure M]
    (yy zz : M .plur) : M .plur :=
  MSStructure.funMap (L := mereologyLang) MereologyFunc.inter (tup2 yy zz)

/-- Helper for evaluating `comp` ($\mathsf{U}$) in a `mereologyLang`-structure. -/
abbrev funComp (M : MereologySort → Type*) [mereologyLang.MSStructure M]
    (zz : M .plur) : M .plur :=
  MSStructure.funMap (L := mereologyLang) MereologyFunc.comp (tup1 zz)

variable {M : MereologySort → Type*} [mereologyLang.MSStructure M]

/-- Realization of `singTerm`. -/
@[simp] lemma realize_singTerm {α : MereologySort → Type*} {Γ : List MereologySort}
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (t : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .ind) :
    (singTerm t).realize (fun r ↦ Sum.elim (v r) (@xs r)) =
      funSing M (t.realize (fun r ↦ Sum.elim (v r) (@xs r))) := by
  change MSStructure.funMap (L := mereologyLang) MereologyFunc.sing
      (fun i ↦ (tup1 t i).realize (fun r ↦ Sum.elim (v r) (@xs r))) = _
  rw [map_tup1 (fun _ u ↦ u.realize (fun r ↦ Sum.elim (v r) (@xs r))) t]

/-- Realization of `unionTerm`. -/
@[simp] lemma realize_unionTerm {α : MereologySort → Type*} {Γ : List MereologySort}
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (t₁ t₂ : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur) :
    (unionTerm t₁ t₂).realize (fun r ↦ Sum.elim (v r) (@xs r)) =
      funUnion M (t₁.realize (fun r ↦ Sum.elim (v r) (@xs r)))
        (t₂.realize (fun r ↦ Sum.elim (v r) (@xs r))) := by
  change MSStructure.funMap (L := mereologyLang) MereologyFunc.union
      (fun i ↦ (tup2 t₁ t₂ i).realize (fun r ↦ Sum.elim (v r) (@xs r))) = _
  rw [map_tup2 (fun _ u ↦ u.realize (fun r ↦ Sum.elim (v r) (@xs r))) t₁ t₂]

/-- Realization of `interTerm`. -/
@[simp] lemma realize_interTerm {α : MereologySort → Type*} {Γ : List MereologySort}
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (t₁ t₂ : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur) :
    (interTerm t₁ t₂).realize (fun r ↦ Sum.elim (v r) (@xs r)) =
      funInter M (t₁.realize (fun r ↦ Sum.elim (v r) (@xs r)))
        (t₂.realize (fun r ↦ Sum.elim (v r) (@xs r))) := by
  change MSStructure.funMap (L := mereologyLang) MereologyFunc.inter
      (fun i ↦ (tup2 t₁ t₂ i).realize (fun r ↦ Sum.elim (v r) (@xs r))) = _
  rw [map_tup2 (fun _ u ↦ u.realize (fun r ↦ Sum.elim (v r) (@xs r))) t₁ t₂]

/-- Realization of `compTerm`. -/
@[simp] lemma realize_compTerm {α : MereologySort → Type*} {Γ : List MereologySort}
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (t : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur) :
    (compTerm t).realize (fun r ↦ Sum.elim (v r) (@xs r)) =
      funComp M (t.realize (fun r ↦ Sum.elim (v r) (@xs r))) := by
  change MSStructure.funMap (L := mereologyLang) MereologyFunc.comp
      (fun i ↦ (tup1 t i).realize (fun r ↦ Sum.elim (v r) (@xs r))) = _
  rw [map_tup1 (fun _ u ↦ u.realize (fun r ↦ Sum.elim (v r) (@xs r))) t]

/-- Realization of `isOneOfFormula`. -/
@[simp] lemma realize_isOneOfFormula {α : MereologySort → Type*} {Γ : List MereologySort}
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (x : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .ind)
    (zz : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur) :
    (isOneOfFormula x zz).Realize v xs ↔
      relIsOneOf M (x.realize (fun r ↦ Sum.elim (v r) (@xs r)))
        (zz.realize (fun r ↦ Sum.elim (v r) (@xs r))) := by
  change ((fun i ↦ (tup2 x zz i).realize (fun r ↦ Sum.elim (v r) (@xs r))) ∈
      MSStructure.relMap (L := mereologyLang) MereologyRel.isOneOf) ↔ _
  rw [map_tup2 (fun _ u ↦ u.realize (fun r ↦ Sum.elim (v r) (@xs r))) x zz]

/-- Realization of `fusionFormula`. -/
@[simp] lemma realize_fusionFormula {α : MereologySort → Type*} {Γ : List MereologySort}
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (zz : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur)
    (x : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .ind) :
    (fusionFormula zz x).Realize v xs ↔
      relFusion M (zz.realize (fun r ↦ Sum.elim (v r) (@xs r)))
        (x.realize (fun r ↦ Sum.elim (v r) (@xs r))) := by
  change ((fun i ↦ (tup2 zz x i).realize (fun r ↦ Sum.elim (v r) (@xs r))) ∈
      MSStructure.relMap (L := mereologyLang) MereologyRel.fusion) ↔ _
  rw [map_tup2 (fun _ u ↦ u.realize (fun r ↦ Sum.elim (v r) (@xs r))) zz x]

/-- Realization of `partFormula`. -/
@[simp] lemma realize_partFormula {α : MereologySort → Type*} {Γ : List MereologySort}
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (x y : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .ind) :
    (partFormula x y).Realize v xs ↔
      relPart M (x.realize (fun r ↦ Sum.elim (v r) (@xs r)))
        (y.realize (fun r ↦ Sum.elim (v r) (@xs r))) := by
  change ((fun i ↦ (tup2 x y i).realize (fun r ↦ Sum.elim (v r) (@xs r))) ∈
      MSStructure.relMap (L := mereologyLang) MereologyRel.part) ↔ _
  rw [map_tup2 (fun _ u ↦ u.realize (fun r ↦ Sum.elim (v r) (@xs r))) x y]

/-- Realization of `properPartFormula`. -/
@[simp] lemma realize_properPartFormula {α : MereologySort → Type*} {Γ : List MereologySort}
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (x y : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .ind) :
    (properPartFormula x y).Realize v xs ↔
      relProperPart M (x.realize (fun r ↦ Sum.elim (v r) (@xs r)))
        (y.realize (fun r ↦ Sum.elim (v r) (@xs r))) := by
  change ((fun i ↦ (tup2 x y i).realize (fun r ↦ Sum.elim (v r) (@xs r))) ∈
      MSStructure.relMap (L := mereologyLang) MereologyRel.properPart) ↔ _
  rw [map_tup2 (fun _ u ↦ u.realize (fun r ↦ Sum.elim (v r) (@xs r))) x y]

/-- Realization of `overlapFormula`. -/
@[simp] lemma realize_overlapFormula {α : MereologySort → Type*} {Γ : List MereologySort}
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (x y : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .ind) :
    (overlapFormula x y).Realize v xs ↔
      relOverlap M (x.realize (fun r ↦ Sum.elim (v r) (@xs r)))
        (y.realize (fun r ↦ Sum.elim (v r) (@xs r))) := by
  change ((fun i ↦ (tup2 x y i).realize (fun r ↦ Sum.elim (v r) (@xs r))) ∈
      MSStructure.relMap (L := mereologyLang) MereologyRel.overlap) ↔ _
  rw [map_tup2 (fun _ u ↦ u.realize (fun r ↦ Sum.elim (v r) (@xs r))) x y]

/-- Realization of `mubFormula`. -/
@[simp] lemma realize_mubFormula {α : MereologySort → Type*} {Γ : List MereologySort}
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (zz : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur)
    (x : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .ind) :
    (mubFormula zz x).Realize v xs ↔
      relMub M (zz.realize (fun r ↦ Sum.elim (v r) (@xs r)))
        (x.realize (fun r ↦ Sum.elim (v r) (@xs r))) := by
  change ((fun i ↦ (tup2 zz x i).realize (fun r ↦ Sum.elim (v r) (@xs r))) ∈
      MSStructure.relMap (L := mereologyLang) MereologyRel.mub) ↔ _
  rw [map_tup2 (fun _ u ↦ u.realize (fun r ↦ Sum.elim (v r) (@xs r))) zz x]

/-- Realization of `subplurFormula` (`\label{are}`). -/
@[simp] lemma realize_subplurFormula {α : MereologySort → Type*} {Γ : List MereologySort}
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (xx yy : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur) :
    (subplurFormula xx yy).Realize v xs ↔
      ∀ z : M .ind,
        relIsOneOf M z (xx.realize (fun r ↦ Sum.elim (v r) (@xs r))) →
          relIsOneOf M z (yy.realize (fun r ↦ Sum.elim (v r) (@xs r))) := by
  simp [subplurFormula]

/-- Realization of `plurEqFormula` (`\label{=}`). -/
@[simp] lemma realize_plurEqFormula {α : MereologySort → Type*} {Γ : List MereologySort}
    {v : ∀ s, α s → M s} {xs : ∀ ⦃s⦄, BVar Γ s → M s}
    (xx yy : mereologyLang.MSTerm (fun r ↦ α r ⊕ BVar Γ r) .plur) :
    (plurEqFormula xx yy).Realize v xs ↔
      (∀ z : M .ind,
        relIsOneOf M z (xx.realize (fun r ↦ Sum.elim (v r) (@xs r))) →
          relIsOneOf M z (yy.realize (fun r ↦ Sum.elim (v r) (@xs r)))) ∧
      (∀ z : M .ind,
        relIsOneOf M z (yy.realize (fun r ↦ Sum.elim (v r) (@xs r))) →
          relIsOneOf M z (xx.realize (fun r ↦ Sum.elim (v r) (@xs r)))) := by
  simp [plurEqFormula]

/-- Characterization of satisfying `singDefSentence` (`\label{I}`). -/
lemma realize_singDefSentence_iff :
    M ⊨ singDefSentence ↔ ∀ y x : M .ind, relIsOneOf M x (funSing M y) ↔ x = y := by
  simp [singDefSentence, MSSentence.realize_iff]

/-- Characterization of satisfying `unionDefSentence` (`\label{cup}`). -/
lemma realize_unionDefSentence_iff :
    M ⊨ unionDefSentence ↔
      ∀ yy zz : M .plur, ∀ x : M .ind,
        relIsOneOf M x (funUnion M yy zz) ↔ relIsOneOf M x yy ∨ relIsOneOf M x zz := by
  simp [unionDefSentence, MSSentence.realize_iff]

/-- Characterization of satisfying `interDefSentence` (`\label{cap}`). -/
lemma realize_interDefSentence_iff :
    M ⊨ interDefSentence ↔
      ∀ yy zz : M .plur, ∀ x : M .ind,
        relIsOneOf M x (funInter M yy zz) ↔ relIsOneOf M x yy ∧ relIsOneOf M x zz := by
  simp [interDefSentence, MSSentence.realize_iff]

/-- General realization characterization of `closeAll`. -/
lemma realize_closeAll_iff {Γ : List MereologySort}
    (φ : mereologyLang.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    M ⊨ closeAll φ ↔ ∀ xs : ∀ ⦃s⦄, BVar Γ s → M s, φ.Realize (fun _ ↦ Empty.elim) xs := by
  induction Γ with
  | nil =>
    change φ.Realize (fun _ ↦ Empty.elim) BVar.elimNil ↔ _
    exact ⟨fun h xs ↦ BVar.eq_elimNil xs ▸ h, fun h ↦ h BVar.elimNil⟩
  | cons s Γ ih =>
    change M ⊨ closeAll (MSBoundedFormula.all s φ) ↔ _
    rw [ih]
    constructor
    · intro h xs
      have hcons : xs = BVar.cons (xs .zero) (fun ⦃t⦄ v ↦ xs (.succ v)) := by
        funext t v; cases v <;> rfl
      rw [hcons]
      exact (MSBoundedFormula.realize_all.mp (h (fun ⦃t⦄ v ↦ xs (.succ v)))) (xs .zero)
    · intro h xs
      rw [MSBoundedFormula.realize_all]
      intro a
      exact h (BVar.cons a xs)

/-- Realization of `comprehensionSentence φ`: for every parameter assignment `xs`, there exists a
plurality `yy : M .plur` whose members are precisely those `x : M .ind` satisfying `φ(x, xs)`. -/
lemma realize_comprehensionSentence_iff {Γ : List MereologySort}
    (φ : mereologyLang.MSBoundedFormula (fun _ ↦ Empty) (.ind :: Γ)) :
    M ⊨ comprehensionSentence φ ↔
      ∀ xs : ∀ ⦃s⦄, BVar Γ s → M s,
        ∃ yy : M .plur, ∀ x : M .ind,
          relIsOneOf M x yy ↔ φ.Realize (fun _ ↦ Empty.elim) (BVar.cons x xs) := by
  unfold comprehensionSentence
  rw [realize_closeAll_iff]
  refine forall_congr' fun xs ↦ ?_
  simp only [MSBoundedFormula.realize_ex, MSBoundedFormula.realize_all,
    MSBoundedFormula.realize_iff, realize_isOneOfFormula, MSTerm.realize_var, Sum.elim_inr,
    BVar.cons_zero, BVar.cons_succ, MSBoundedFormula.realize_renameBound]
  refine exists_congr fun yy ↦ forall_congr' fun x ↦ iff_congr Iff.rfl ?_
  have hfn : (fun ⦃s⦄ (v : BVar (.ind :: Γ) s) ↦
      BVar.cons x (BVar.cons yy xs)
        (insertSecondBVar (s₀ := .ind) (s₁ := .plur) v)) = BVar.cons x xs := by
    funext s v
    cases v <;> rfl
  rw [hfn]

end RealizeHelpers

/-! ### 5. Semantic Subplurality, Coextensionality, and Plural Models -/

section PluralRelations

/-- Semantic subplurality relation $xx \preccurlyeq yy$ (`\label{are}`). -/
def Subplur (M : MereologySort → Type*) [mereologyLang.MSStructure M] (xx yy : M .plur) : Prop :=
  ∀ z : M .ind, relIsOneOf M z xx → relIsOneOf M z yy

/-- Semantic coextensionality relation $xx \approx yy$ (`\label{=}`). -/
def PlurEq (M : MereologySort → Type*) [mereologyLang.MSStructure M] (xx yy : M .plur) : Prop :=
  Subplur M xx yy ∧ Subplur M yy xx

variable {M : MereologySort → Type*} [mereologyLang.MSStructure M]

/-- Definitional unfolding of `Subplur`. -/
lemma subplur_def (xx yy : M .plur) :
    Subplur M xx yy = ∀ z : M .ind, relIsOneOf M z xx → relIsOneOf M z yy := rfl

/-- Characterization of `Subplur`. -/
@[grind =] lemma subplur_iff (xx yy : M .plur) :
    Subplur M xx yy ↔ ∀ z : M .ind, relIsOneOf M z xx → relIsOneOf M z yy := Iff.rfl

/-- Definitional unfolding of `PlurEq`. -/
lemma plurEq_def (xx yy : M .plur) :
    PlurEq M xx yy = (Subplur M xx yy ∧ Subplur M yy xx) := rfl

/-- Pointwise membership characterization of `PlurEq`. -/
@[grind =] lemma plurEq_iff (xx yy : M .plur) :
    PlurEq M xx yy ↔ ∀ z : M .ind, relIsOneOf M z xx ↔ relIsOneOf M z yy := by
  constructor
  · intro ⟨h₁, h₂⟩ z; exact ⟨h₁ z, h₂ z⟩
  · intro h; exact ⟨fun z hz ↦ (h z).mp hz, fun z hz ↦ (h z).mpr hz⟩

/-- Subplurality-conjunction characterization of `PlurEq`. -/
lemma plurEq_iff_subplur (xx yy : M .plur) :
    PlurEq M xx yy ↔
      (∀ z : M .ind, relIsOneOf M z xx → relIsOneOf M z yy) ∧
      (∀ z : M .ind, relIsOneOf M z yy → relIsOneOf M z xx) := Iff.rfl

/-- Reflexivity of `PlurEq`. -/
lemma plurEq_refl (xx : M .plur) : PlurEq M xx xx :=
  (plurEq_iff xx xx).mpr fun _ ↦ Iff.rfl

/-- Symmetry of `PlurEq`. -/
lemma plurEq_symm {xx yy : M .plur} (h : PlurEq M xx yy) : PlurEq M yy xx :=
  ⟨h.2, h.1⟩

/-- Transitivity of `PlurEq`. -/
lemma plurEq_trans {xx yy zz : M .plur} (h₁ : PlurEq M xx yy) (h₂ : PlurEq M yy zz) :
    PlurEq M xx zz :=
  ⟨fun z hz ↦ h₂.1 z (h₁.1 z hz), fun z hz ↦ h₁.2 z (h₂.2 z hz)⟩

end PluralRelations

/-- A semantic two-sorted plural model is a `mereologyLang`-structure modeling `pluralLogicTheory`
(unrestricted comprehension for all `mereologyLang`-formulas plus the defining axioms for
$\mathsf{I}$, $\cup$, and $\cap$). -/
class IsPluralModel (M : MereologySort → Type*) [mereologyLang.MSStructure M] : Prop where
  /-- `M` models `pluralLogicTheory`. -/
  models_pluralLogic : M ⊨ pluralLogicTheory

namespace IsPluralModel

variable {M : MereologySort → Type*} [mereologyLang.MSStructure M] [IsPluralModel M]

/-- Membership characterization for the singleton term $\mathsf{I} y$ (`\label{I}`). -/
@[simp, grind =] lemma mem_sing_iff (x y : M .ind) :
    relIsOneOf M x (funSing M y) ↔ x = y :=
  realize_singDefSentence_iff.mp
    (IsPluralModel.models_pluralLogic _ singDefSentence_mem_pluralLogicTheory) y x

/-- Membership characterization for binary plurality union $yy \cup zz$ (`\label{cup}`). -/
@[simp, grind =] lemma mem_union_iff (x : M .ind) (yy zz : M .plur) :
    relIsOneOf M x (funUnion M yy zz) ↔ relIsOneOf M x yy ∨ relIsOneOf M x zz :=
  realize_unionDefSentence_iff.mp
    (IsPluralModel.models_pluralLogic _ unionDefSentence_mem_pluralLogicTheory) yy zz x

/-- Membership characterization for binary plurality intersection $yy \cap zz$ (`\label{cap}`). -/
@[simp, grind =] lemma mem_inter_iff (x : M .ind) (yy zz : M .plur) :
    relIsOneOf M x (funInter M yy zz) ↔ relIsOneOf M x yy ∧ relIsOneOf M x zz :=
  realize_interDefSentence_iff.mp
    (IsPluralModel.models_pluralLogic _ interDefSentence_mem_pluralLogicTheory) yy zz x

/-- Commutativity of plurality union up to `≈`. -/
lemma plurEq_union_comm (xx yy : M .plur) :
    PlurEq M (funUnion M xx yy) (funUnion M yy xx) := by
  rw [plurEq_iff]; intro z
  simp only [mem_union_iff]
  exact or_comm

/-- Idempotence of plurality union up to `≈`: $xx \cup xx \approx xx$. -/
lemma plurEq_union_self (xx : M .plur) :
    PlurEq M (funUnion M xx xx) xx := by
  rw [plurEq_iff]; intro z
  simp only [mem_union_iff, or_self]

/-- Associativity of plurality union up to `≈`. -/
lemma plurEq_union_assoc (xx yy zz : M .plur) :
    PlurEq M (funUnion M (funUnion M xx yy) zz)
      (funUnion M xx (funUnion M yy zz)) := by
  rw [plurEq_iff]; intro z
  simp only [mem_union_iff]
  exact or_assoc

/-- Absorption of a member into a plurality via union: if $x \prec aa$, then
$aa \approx \mathsf{I} x \cup aa$. -/
lemma plurEq_sing_union_of_mem {x : M .ind} {aa : M .plur} (hx : relIsOneOf M x aa) :
    PlurEq M aa (funUnion M (funSing M x) aa) := by
  rw [plurEq_iff]; intro z
  simp only [mem_union_iff, mem_sing_iff]
  exact ⟨Or.inr, fun h ↦ h.elim (fun hzx ↦ hzx ▸ hx) id⟩

/-- Absorption of a subplurality into a union: if $xx \preccurlyeq yy$, then
$yy \approx xx \cup yy$. -/
lemma plurEq_union_of_subplur {xx yy : M .plur} (h : Subplur M xx yy) :
    PlurEq M yy (funUnion M xx yy) := by
  rw [plurEq_iff]; intro z
  simp only [mem_union_iff]
  exact ⟨Or.inr, fun hz ↦ hz.elim (h z) id⟩

/-- Unrestricted syntactic comprehension in any `IsPluralModel`. -/
lemma comprehension {Γ : List MereologySort}
    (φ : mereologyLang.MSBoundedFormula (fun _ ↦ Empty) (.ind :: Γ))
    (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    ∃ yy : M .plur, ∀ x : M .ind,
      relIsOneOf M x yy ↔ φ.Realize (fun _ ↦ Empty.elim) (BVar.cons x xs) :=
  (realize_comprehensionSentence_iff φ).mp
    (IsPluralModel.models_pluralLogic _ (comprehensionSentence_mem_pluralLogicTheory φ)) xs

end IsPluralModel

end Papers.arxiv_2312_15381
