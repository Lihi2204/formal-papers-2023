module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berger, Dominic P. Mulligan, "A
   modest proposal: explicit support for foundational pluralism", arXiv:2302.10137,
   https://arxiv.org/abs/2302.10137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10137.Terms
public import Papers.arxiv_2302_10137.Taint
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.SDiff

/-!
# Contexts, Taint-Labeled Natural Deduction, and Core Metatheory

This module formalizes contexts, context validity, and the ternary Natural Deduction relation
`Γ ⊢ φ : ℓ` of Section 2.2 (Figure 2, `main.tex:553-950`) of Martin Berger and Dominic P. Mulligan,
*"A modest proposal: explicit support for foundational pluralism"* (`arXiv:2302.10137`).

## Formalization Note on Figure 2

As formally witnessed in `Papers.arxiv_2302_10137.SourceNotes`, four inference rules of Figure 2
(`fig.core.natural.deduction.rules`, `main.tex:575-854`) require minor standard side-conditions for
well-typedness (`main.tex:859`) and logical consistency:
1. `(Nlcong)` (`main.tex:636-643`) and `(NallI)` (`main.tex:825-832`) require `⊢ τ : ⋆`.
2. `(NexI)` (`main.tex:834-839`) requires `⊢ r : τ` (matching `(NallE)` and `(Nsubst)`).
3. `(NexE)` (`main.tex:841-850`) requires `y:τ ∉ fv(ψ)` in addition to `y:τ ∉ fv(Γ) ∪ fv(φ)`.

This module defines the repaired Natural Deduction relation `ND` (parameterized by an optional
well-formed foundational axiom predicate `extraAx`, specialized to `CoreND` when `extraAx` is
empty) and proves every metatheory lemma of Section 2.2.

## Main definitions

* `Papers.arxiv_2302_10137.Context`, `Context.Valid`, `Context.fv`, `Context.typeSubst`,
  `Context.subst`: finite formula contexts and operations (`main.tex:553-569`).
* `Papers.arxiv_2302_10137.WellFormedAx`: well-formedness condition for additional foundational
  axioms.
* `Papers.arxiv_2302_10137.ND` and `CoreND`: taint-labeled Natural Deduction relation
  `Γ ⊢ φ : ℓ`.

## Main results

* `Context.valid_empty`, `Context.valid_union`: `lemm.context.validity.basic.properties`
  (`main.tex:556-565`).
* `Context.valid_typeSubst`:
  `lemm.context.validity.preserved.by.term.type-variable.substitution` (`main.tex:570-573`).
* `ND.wellTyped`, `CoreND.wellTyped`: if `Γ ⊢ φ : ℓ`, then `⊢ φ : Prop` (`main.tex:859-861`).
* `ND.context_valid`, `CoreND.context_valid`: if `Γ ⊢ φ : ℓ`, then `⊢ Γ valid`
  (`main.tex:863-865`).
* `ND.label_mem`, `CoreND.label_mem`: if `Γ ⊢ φ : ℓ`, then `ℓ ∈ ℒ` (`main.tex:867-869`).
* `ND.weaken`: context weakening (`main.tex:871-873`).
* `ND.taint_equiv`: taint-label equivalence invariance (`main.tex:935-937`).
* `ND.cut_same`, `ND.cut_join`, `CoreND.cut_join`: taint-aware Cut rules (`main.tex:942-949`).
* `ND.conjI_join`, `ND.disjE_join`, `ND.funExt`: derived rules (`main.tex:905-931`, `1106-1112`).
-/

public section

namespace Papers.arxiv_2302_10137

universe u

/-- A context `Γ` is a finite set of terms (`main.tex:553`). -/
abbrev Context : Type := Finset Term

namespace Context

/-- A context `Γ` is valid whenever `⊢ φ : Prop` for every `φ ∈ Γ` (`main.tex:554`). -/
def Valid (Γ : Context) : Prop :=
  ∀ φ ∈ Γ, HasType φ .prop

/-- Free term variables `fv(Γ) = ⋃ { fv(φ) | φ ∈ Γ }` of a context (`main.tex:567`). -/
def fv (Γ : Context) : Finset TermVar :=
  Γ.biUnion Term.fv

/-- Pointwise type-variable substitution `Γ[β := τ] = { φ[β := τ] | φ ∈ Γ }`
(`main.tex:568`). -/
def typeSubst (Γ : Context) (β : ℕ) (τ : PreType) : Context :=
  Γ.image (fun φ => φ.typeSubst β τ)

/-- Pointwise capture-avoiding term substitution `Γ[x:τ := r] = { φ[x:τ := r] | φ ∈ Γ }`
(`main.tex:661`). -/
def subst (Γ : Context) (v : TermVar) (r : Term) : Context :=
  Γ.image (fun φ => φ.subst v r)

/-- `lemm.context.validity.basic.properties` part 1 (`main.tex:561`): `⊢ {} valid`. -/
theorem valid_empty : Valid ∅ := by
  intro φ hφ
  cases hφ

/-- `lemm.context.validity.basic.properties` part 2 (`main.tex:563`):
if `⊢ Γ valid` and `⊢ Γ' valid`, then `⊢ Γ ∪ Γ' valid`. -/
theorem valid_union {Γ Γ' : Context} (h₁ : Valid Γ) (h₂ : Valid Γ') : Valid (Γ ∪ Γ') := by
  intro φ hφ
  rcases Finset.mem_union.mp hφ with h | h
  · exact h₁ φ h
  · exact h₂ φ h

/-- Validity of a singleton context `{φ}` from `⊢ φ : Prop`. -/
theorem valid_singleton {φ : Term} (hφ : HasType φ .prop) : Valid {φ} := by
  intro ψ hψ
  rw [Finset.mem_singleton.mp hψ]
  exact hφ

/-- Validity is inherited by subcontexts. -/
theorem valid_subset {Γ Γ' : Context} (hsub : Γ ⊆ Γ') (hΓ' : Valid Γ') : Valid Γ :=
  fun φ hφ => hΓ' φ (hsub hφ)

/-- Every formula in a valid context has type `Prop`. -/
theorem hasType_of_mem {Γ : Context} {φ : Term} (hΓ : Valid Γ) (hφ : φ ∈ Γ) :
    HasType φ .prop :=
  hΓ φ hφ

/-- Extracting `⊢ φ : Prop` from `⊢ (Γ ∪ {φ}) valid`. -/
theorem hasType_of_valid_union_singleton {Γ : Context} {φ : Term}
    (h : Valid (Γ ∪ {φ})) : HasType φ .prop :=
  h φ (Finset.mem_union_right _ (Finset.mem_singleton_self φ))

/-- Extracting `⊢ Γ valid` from `⊢ (Γ ∪ {φ}) valid`. -/
theorem valid_of_valid_union_singleton {Γ : Context} {φ : Term}
    (h : Valid (Γ ∪ {φ})) : Valid Γ :=
  valid_subset Finset.subset_union_left h

/-- `lemm.context.validity.preserved.by.term.type-variable.substitution` (`main.tex:570-573`):
if `⊢ Γ valid` and `⊢ τ : ⋆`, then `⊢ Γ[β := τ] valid`. -/
theorem valid_typeSubst {Γ : Context} {β : ℕ} {τ : PreType}
    (hΓ : Valid Γ) (hτ : HasKind τ .star) : Valid (typeSubst Γ β τ) := by
  intro ψ hψ
  rcases Finset.mem_image.mp hψ with ⟨φ, hφ, rfl⟩
  have h := HasType.typeSubst (hΓ φ hφ) hτ (β := β)
  simpa using h

/-- Context validity is preserved by pointwise capture-avoiding term substitution. -/
theorem valid_subst {Γ : Context} {x : ℕ} {τ : PreType} {r : Term}
    (hΓ : Valid Γ) (hr : HasType r τ) : Valid (subst Γ ⟨x, τ⟩ r) := by
  intro ψ hψ
  rcases Finset.mem_image.mp hψ with ⟨φ, hφ, rfl⟩
  exact HasType.subst (hΓ φ hφ) hr

@[simp]
theorem fv_empty : fv ∅ = ∅ := by
  simp [fv]

@[simp]
theorem fv_union (Γ Γ' : Context) : fv (Γ ∪ Γ') = fv Γ ∪ fv Γ' := by
  ext v
  simp only [fv, Finset.mem_biUnion, Finset.mem_union]
  exact ⟨fun ⟨φ, hφ, hv⟩ => hφ.elim (fun h => Or.inl ⟨φ, h, hv⟩) (fun h => Or.inr ⟨φ, h, hv⟩),
    fun h => h.elim (fun ⟨φ, hφ, hv⟩ => ⟨φ, Or.inl hφ, hv⟩) (fun ⟨φ, hφ, hv⟩ => ⟨φ, Or.inr hφ, hv⟩)⟩

@[simp]
theorem fv_singleton (φ : Term) : fv {φ} = φ.fv := by
  simp [fv]

@[simp]
theorem fv_insert (φ : Term) (Γ : Context) : fv (insert φ Γ) = φ.fv ∪ fv Γ := by
  simp [fv]

theorem mem_fv_of_mem {Γ : Context} {φ : Term} {v : TermVar} (hφ : φ ∈ Γ) (hv : v ∈ φ.fv) :
    v ∈ fv Γ :=
  Finset.mem_biUnion.mpr ⟨φ, hφ, hv⟩

theorem mem_subst_of_mem {Γ : Context} {φ : Term} {v : TermVar} {r : Term} (hφ : φ ∈ Γ) :
    φ.subst v r ∈ subst Γ v r :=
  Finset.mem_image.mpr ⟨φ, hφ, rfl⟩

theorem mem_typeSubst_of_mem {Γ : Context} {φ : Term} {β : ℕ} {τ : PreType} (hφ : φ ∈ Γ) :
    φ.typeSubst β τ ∈ typeSubst Γ β τ :=
  Finset.mem_image.mpr ⟨φ, hφ, rfl⟩

@[simp]
theorem subst_empty (v : TermVar) (r : Term) : subst ∅ v r = ∅ := by
  simp [subst]

@[simp]
theorem subst_union (Γ Γ' : Context) (v : TermVar) (r : Term) :
    subst (Γ ∪ Γ') v r = subst Γ v r ∪ subst Γ' v r := by
  simp [subst, Finset.image_union]

@[simp]
theorem subst_singleton (φ : Term) (v : TermVar) (r : Term) :
    subst {φ} v r = {φ.subst v r} := by
  simp [subst]

@[simp]
theorem subst_insert (φ : Term) (Γ : Context) (v : TermVar) (r : Term) :
    subst (insert φ Γ) v r = insert (φ.subst v r) (subst Γ v r) := by
  simp [subst]

@[simp]
theorem typeSubst_empty (β : ℕ) (τ : PreType) : typeSubst ∅ β τ = ∅ := by
  simp [typeSubst]

@[simp]
theorem typeSubst_union (Γ Γ' : Context) (β : ℕ) (τ : PreType) :
    typeSubst (Γ ∪ Γ') β τ = typeSubst Γ β τ ∪ typeSubst Γ' β τ := by
  simp [typeSubst, Finset.image_union]

@[simp]
theorem typeSubst_singleton (φ : Term) (β : ℕ) (τ : PreType) :
    typeSubst {φ} β τ = {φ.typeSubst β τ} := by
  simp [typeSubst]

@[simp]
theorem typeSubst_insert (φ : Term) (Γ : Context) (β : ℕ) (τ : PreType) :
    typeSubst (insert φ Γ) β τ = insert (φ.typeSubst β τ) (typeSubst Γ β τ) := by
  simp [typeSubst]

end Context

/-- Well-formedness condition for additional foundational axioms injected into Natural Deduction:
every axiom instance has a valid context, a well-typed formula of type `Prop`, and a taint-label
in `ℒ`. -/
def WellFormedAx {α : Type u} (A : TaintAlgebra α) (extraAx : Context → Term → α → Prop) : Prop :=
  ∀ Γ φ ℓ, extraAx Γ φ ℓ → Context.Valid Γ ∧ HasType φ .prop ∧ ℓ ∈ A.carrier

/-- Introduction characterization of `WellFormedAx`. -/
theorem wellFormedAx_iff {α : Type u} {A : TaintAlgebra α}
    {extraAx : Context → Term → α → Prop} :
    WellFormedAx A extraAx ↔
      ∀ Γ φ ℓ, extraAx Γ φ ℓ → Context.Valid Γ ∧ HasType φ .prop ∧ ℓ ∈ A.carrier :=
  Iff.rfl

/-- The empty foundational axiom set, yielding the core logic of Figure 2 (`main.tex:575-854`). -/
def CoreAx {α : Type u} : Context → Term → α → Prop := fun _ _ _ => False

/-- No judgment belongs to the empty foundational axiom set `CoreAx`. -/
theorem not_coreAx {α : Type u} {Γ : Context} {φ : Term} {ℓ : α} : ¬ CoreAx Γ φ ℓ :=
  fun h => h

/-- The empty axiom set `CoreAx` is trivially well-formed. -/
theorem wellFormedAx_core {α : Type u} (A : TaintAlgebra α) : WellFormedAx A CoreAx := by
  intro _ _ _ h
  exact False.elim h

/-- Taint-labeled Natural Deduction `Γ ⊢ φ : ℓ` (`fig.core.natural.deduction.rules`,
`main.tex:575-854`), repaired with `⊢ τ : ⋆` in `(Nlcong)`/`(NallI)`, `⊢ r : τ` in `(NexI)`, and
`y:τ ∉ fv(ψ)` in `(NexE)`, and parameterized by a taint algebra `A`, extra taint equations
`extraEq`, and optional foundational axioms `extraAx`. -/
inductive ND {α : Type u} (A : TaintAlgebra α)
    (extraEq : α → α → Prop := fun _ _ => False)
    (extraAx : Context → Term → α → Prop := CoreAx) :
    Context → Term → α → Prop
  | init {Γ : Context} {φ : Term} :
      Context.Valid Γ → φ ∈ Γ → ND A extraEq extraAx Γ φ A.base
  | trueI {Γ : Context} :
      Context.Valid Γ → ND A extraEq extraAx Γ Term.top A.base
  | falseE {Γ : Context} {φ : Term} {ℓ : α} :
      ND A extraEq extraAx Γ Term.bot ℓ → HasType φ .prop → ND A extraEq extraAx Γ φ ℓ
  | lift {Γ : Context} {φ : Term} {ℓ ℓ' : α} :
      ND A extraEq extraAx Γ φ ℓ → TaintLe A extraEq ℓ ℓ' → ND A extraEq extraAx Γ φ ℓ'
  | refl {Γ : Context} {r : Term} {τ : PreType} :
      Context.Valid Γ → HasType r τ → ND A extraEq extraAx Γ (Term.eq τ r r) A.base
  | sym {Γ : Context} {r s : Term} {τ : PreType} {ℓ : α} :
      ND A extraEq extraAx Γ (Term.eq τ r s) ℓ → ND A extraEq extraAx Γ (Term.eq τ s r) ℓ
  | trans {Γ : Context} {r s t : Term} {τ : PreType} {ℓ : α} :
      ND A extraEq extraAx Γ (Term.eq τ r s) ℓ →
      ND A extraEq extraAx Γ (Term.eq τ s t) ℓ →
      ND A extraEq extraAx Γ (Term.eq τ r t) ℓ
  | lamCong {Γ : Context} {r s : Term} {x : ℕ} {τ τ' : PreType} {ℓ : α} :
      ND A extraEq extraAx Γ (Term.eq τ' r s) ℓ →
      HasKind τ .star →
      ⟨x, τ⟩ ∉ Context.fv Γ →
      ND A extraEq extraAx Γ (Term.eq (τ.arrow τ') (Term.lam x τ r) (Term.lam x τ s)) ℓ
  | appCong {Γ : Context} {f g r s : Term} {τ τ' : PreType} {ℓ : α} :
      ND A extraEq extraAx Γ (Term.eq (τ.arrow τ') f g) ℓ →
      ND A extraEq extraAx Γ (Term.eq τ r s) ℓ →
      HasType (Term.app f r) τ' →
      ND A extraEq extraAx Γ (Term.eq τ' (Term.app f r) (Term.app g s)) ℓ
  | subst {Γ : Context} {φ r : Term} {x : ℕ} {τ : PreType} {ℓ : α} :
      ND A extraEq extraAx Γ φ ℓ →
      HasType r τ →
      ND A extraEq extraAx (Context.subst Γ ⟨x, τ⟩ r) (φ.subst ⟨x, τ⟩ r) ℓ
  | beta {Γ : Context} {r s : Term} {x : ℕ} {τ τ' : PreType} :
      Context.Valid Γ →
      HasType (Term.lam x τ r) (τ.arrow τ') →
      HasType s τ →
      ND A extraEq extraAx Γ
        (Term.eq τ' (Term.app (Term.lam x τ r) s) (r.subst ⟨x, τ⟩ s)) A.base
  | tySubst {Γ : Context} {φ : Term} {β : ℕ} {τ : PreType} {ℓ : α} :
      ND A extraEq extraAx Γ φ ℓ →
      HasKind τ .star →
      ND A extraEq extraAx (Context.typeSubst Γ β τ) (φ.typeSubst β τ) ℓ
  | eta {Γ : Context} {f : Term} {x : ℕ} {τ τ' : PreType} :
      Context.Valid Γ →
      HasType (Term.lam x τ (Term.app f (Term.var x τ))) (τ.arrow τ') →
      ⟨x, τ⟩ ∉ f.fv →
      ND A extraEq extraAx Γ
        (Term.eq (τ.arrow τ') (Term.lam x τ (Term.app f (Term.var x τ))) f) A.base
  | negI {Γ : Context} {φ : Term} {ℓ : α} :
      ND A extraEq extraAx (Γ ∪ {φ}) Term.bot ℓ → ND A extraEq extraAx Γ φ.not ℓ
  | negE {Γ : Context} {φ : Term} {ℓ : α} :
      ND A extraEq extraAx Γ φ ℓ → ND A extraEq extraAx Γ φ.not ℓ →
      ND A extraEq extraAx Γ Term.bot ℓ
  | iffE1 {Γ : Context} {φ ψ : Term} {ℓ : α} :
      ND A extraEq extraAx Γ (φ.iff ψ) ℓ → ND A extraEq extraAx Γ φ ℓ →
      ND A extraEq extraAx Γ ψ ℓ
  | wk {Γ : Context} {φ ψ : Term} {ℓ : α} :
      ND A extraEq extraAx Γ φ ℓ → HasType ψ .prop → ND A extraEq extraAx (Γ ∪ {ψ}) φ ℓ
  | iffE2 {Γ : Context} {φ ψ : Term} {ℓ : α} :
      ND A extraEq extraAx Γ (φ.iff ψ) ℓ → ND A extraEq extraAx Γ ψ ℓ →
      ND A extraEq extraAx Γ φ ℓ
  | iffI {Γ : Context} {φ ψ : Term} {ℓ : α} :
      ND A extraEq extraAx (Γ ∪ {ψ}) φ ℓ →
      ND A extraEq extraAx (Γ ∪ {φ}) ψ ℓ →
      ND A extraEq extraAx Γ (φ.iff ψ) ℓ
  | conjI {Γ : Context} {φ ψ : Term} {ℓ : α} :
      ND A extraEq extraAx Γ φ ℓ → ND A extraEq extraAx Γ ψ ℓ →
      ND A extraEq extraAx Γ (φ.and ψ) ℓ
  | conjE1 {Γ : Context} {φ ψ : Term} {ℓ : α} :
      ND A extraEq extraAx Γ (φ.and ψ) ℓ → ND A extraEq extraAx Γ φ ℓ
  | conjE2 {Γ : Context} {φ ψ : Term} {ℓ : α} :
      ND A extraEq extraAx Γ (φ.and ψ) ℓ → ND A extraEq extraAx Γ ψ ℓ
  | disjI1 {Γ : Context} {φ ψ : Term} {ℓ : α} :
      ND A extraEq extraAx Γ φ ℓ → HasType ψ .prop → ND A extraEq extraAx Γ (φ.or ψ) ℓ
  | disjE {Γ : Context} {φ ψ ξ : Term} {ℓ : α} :
      ND A extraEq extraAx Γ (φ.or ψ) ℓ →
      ND A extraEq extraAx (Γ ∪ {φ}) ξ ℓ →
      ND A extraEq extraAx (Γ ∪ {ψ}) ξ ℓ →
      ND A extraEq extraAx Γ ξ ℓ
  | disjI2 {Γ : Context} {φ ψ : Term} {ℓ : α} :
      ND A extraEq extraAx Γ ψ ℓ → HasType φ .prop → ND A extraEq extraAx Γ (φ.or ψ) ℓ
  | impI {Γ : Context} {φ ψ : Term} {ℓ : α} :
      ND A extraEq extraAx (Γ ∪ {φ}) ψ ℓ → ND A extraEq extraAx Γ (φ.imp ψ) ℓ
  | impE {Γ : Context} {φ ψ : Term} {ℓ : α} :
      ND A extraEq extraAx Γ (φ.imp ψ) ℓ → ND A extraEq extraAx Γ φ ℓ →
      ND A extraEq extraAx Γ ψ ℓ
  | allE {Γ : Context} {φ r : Term} {x : ℕ} {τ : PreType} {ℓ : α} :
      ND A extraEq extraAx Γ (Term.all x τ φ) ℓ →
      HasType r τ →
      ND A extraEq extraAx Γ (φ.subst ⟨x, τ⟩ r) ℓ
  | allI {Γ : Context} {φ : Term} {x : ℕ} {τ : PreType} {ℓ : α} :
      ND A extraEq extraAx Γ φ ℓ →
      HasKind τ .star →
      ⟨x, τ⟩ ∉ Context.fv Γ →
      ND A extraEq extraAx Γ (Term.all x τ φ) ℓ
  | exI {Γ : Context} {φ r : Term} {x : ℕ} {τ : PreType} {ℓ : α} :
      ND A extraEq extraAx Γ (φ.subst ⟨x, τ⟩ r) ℓ →
      HasType r τ →
      ND A extraEq extraAx Γ (Term.ex x τ φ) ℓ
  | exE {Γ : Context} {φ ψ : Term} {x y : ℕ} {τ : PreType} {ℓ : α} :
      ND A extraEq extraAx Γ (Term.ex x τ φ) ℓ →
      ND A extraEq extraAx (Γ ∪ {φ.subst ⟨x, τ⟩ (Term.var y τ)}) ψ ℓ →
      ⟨y, τ⟩ ∉ Context.fv Γ ∪ φ.fv ∪ ψ.fv →
      ND A extraEq extraAx Γ ψ ℓ
  | ax {Γ : Context} {φ : Term} {ℓ : α} :
      extraAx Γ φ ℓ → ND A extraEq extraAx Γ φ ℓ

/-- Core Natural Deduction (Figure 2 with no extra foundational axioms). -/
abbrev CoreND {α : Type u} (A : TaintAlgebra α)
    (extraEq : α → α → Prop := fun _ _ => False) : Context → Term → α → Prop :=
  ND A extraEq CoreAx

namespace ND

variable {α : Type u} {A : TaintAlgebra α} {extraEq : α → α → Prop}
  {extraAx : Context → Term → α → Prop}

/-- Combined metatheory invariant: every derivable judgment `Γ ⊢ φ : ℓ` has valid context `Γ`,
formula `⊢ φ : Prop`, and taint-label `ℓ ∈ ℒ`. -/
theorem invariant (hwf : WellFormedAx A extraAx) {Γ : Context} {φ : Term} {ℓ : α}
    (h : ND A extraEq extraAx Γ φ ℓ) :
    Context.Valid Γ ∧ HasType φ .prop ∧ ℓ ∈ A.carrier := by
  induction h with
  | init hΓ hmem => exact ⟨hΓ, hΓ _ hmem, A.base_mem⟩
  | trueI hΓ => exact ⟨hΓ, HasType.top, A.base_mem⟩
  | falseE _ hφ ih => exact ⟨ih.1, hφ, ih.2.2⟩
  | lift _ hle ih => exact ⟨ih.1, ih.2.1, hle.mem_right⟩
  | refl hΓ hr => exact ⟨hΓ, HasType.eq hr hr, A.base_mem⟩
  | sym _ ih =>
    obtain ⟨hr, hs, _⟩ := HasType.eq_inv ih.2.1
    exact ⟨ih.1, HasType.eq hs hr, ih.2.2⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨hr, _, _⟩ := HasType.eq_inv ih₁.2.1
    obtain ⟨_, ht, _⟩ := HasType.eq_inv ih₂.2.1
    exact ⟨ih₁.1, HasType.eq hr ht, ih₁.2.2⟩
  | lamCong _ hτ _ ih =>
    obtain ⟨hr, hs, _⟩ := HasType.eq_inv ih.2.1
    exact ⟨ih.1, HasType.eq (HasType.lam hr hτ) (HasType.lam hs hτ), ih.2.2⟩
  | appCong _ _ hfr ih₁ ih₂ =>
    obtain ⟨_, hg, _⟩ := HasType.eq_inv ih₁.2.1
    obtain ⟨_, hs, _⟩ := HasType.eq_inv ih₂.2.1
    exact ⟨ih₁.1, HasType.eq hfr (HasType.app hg hs), ih₁.2.2⟩
  | subst _ hr ih =>
    exact ⟨Context.valid_subst ih.1 hr, HasType.subst ih.2.1 hr, ih.2.2⟩
  | beta hΓ hlam hs =>
    obtain ⟨_, heq, hr, _⟩ := HasType.lam_inv hlam
    cases (PreType.arrow_inj heq).2
    exact ⟨hΓ, HasType.eq (HasType.app hlam hs) (HasType.subst hr hs), A.base_mem⟩
  | @tySubst _ φ₀ β₀ τ₀ _ _ hτ ih =>
    have hφ : HasType (φ₀.typeSubst β₀ τ₀) .prop := by
      simpa using HasType.typeSubst ih.2.1 hτ (β := β₀)
    exact ⟨Context.valid_typeSubst ih.1 hτ, hφ, ih.2.2⟩
  | eta hΓ hlam _ =>
    obtain ⟨_, heq, happ, _⟩ := HasType.lam_inv hlam
    cases (PreType.arrow_inj heq).2
    obtain ⟨_, hf, hx⟩ := HasType.app_inv happ
    obtain ⟨hx_eq, _⟩ := HasType.var_inv hx
    subst hx_eq
    exact ⟨hΓ, HasType.eq hlam hf, A.base_mem⟩
  | negI _ ih =>
    exact ⟨Context.valid_of_valid_union_singleton ih.1,
      HasType.not (Context.hasType_of_valid_union_singleton ih.1), ih.2.2⟩
  | negE _ _ ih _ => exact ⟨ih.1, HasType.bot, ih.2.2⟩
  | iffE1 _ _ ih₁ _ => exact ⟨ih₁.1, (HasType.iff_inv ih₁.2.1).2, ih₁.2.2⟩
  | wk _ hψ ih => exact ⟨Context.valid_union ih.1 (Context.valid_singleton hψ), ih.2.1, ih.2.2⟩
  | iffE2 _ _ ih₁ _ => exact ⟨ih₁.1, (HasType.iff_inv ih₁.2.1).1, ih₁.2.2⟩
  | iffI _ _ ih₁ ih₂ =>
    exact ⟨Context.valid_of_valid_union_singleton ih₁.1,
      HasType.iff ih₁.2.1 ih₂.2.1, ih₁.2.2⟩
  | conjI _ _ ih₁ ih₂ => exact ⟨ih₁.1, HasType.and ih₁.2.1 ih₂.2.1, ih₁.2.2⟩
  | conjE1 _ ih => exact ⟨ih.1, (HasType.and_inv ih.2.1).1, ih.2.2⟩
  | conjE2 _ ih => exact ⟨ih.1, (HasType.and_inv ih.2.1).2, ih.2.2⟩
  | disjI1 _ hψ ih => exact ⟨ih.1, HasType.or ih.2.1 hψ, ih.2.2⟩
  | disjE _ _ _ ih₁ ih₂ _ => exact ⟨ih₁.1, ih₂.2.1, ih₁.2.2⟩
  | disjI2 _ hφ ih => exact ⟨ih.1, HasType.or hφ ih.2.1, ih.2.2⟩
  | impI _ ih =>
    exact ⟨Context.valid_of_valid_union_singleton ih.1,
      HasType.imp (Context.hasType_of_valid_union_singleton ih.1) ih.2.1, ih.2.2⟩
  | impE _ _ ih₁ _ => exact ⟨ih₁.1, (HasType.imp_inv ih₁.2.1).2, ih₁.2.2⟩
  | allE _ hr ih =>
    exact ⟨ih.1, HasType.subst (HasType.all_inv ih.2.1).1 hr, ih.2.2⟩
  | allI _ hτ _ ih => exact ⟨ih.1, HasType.all ih.2.1 hτ, ih.2.2⟩
  | exI _ hr ih =>
    exact ⟨ih.1, HasType.ex (HasType.of_subst ih.2.1 hr) hr.implies_kinding, ih.2.2⟩
  | exE _ _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2.1, ih₁.2.2⟩
  | ax hax => exact hwf _ _ _ hax

/-- Lemma (`main.tex:859-861`): if `Γ ⊢ φ : ℓ`, then `⊢ φ : Prop`. -/
theorem wellTyped (hwf : WellFormedAx A extraAx) {Γ : Context} {φ : Term} {ℓ : α}
    (h : ND A extraEq extraAx Γ φ ℓ) : HasType φ .prop :=
  (invariant hwf h).2.1

/-- Lemma (`main.tex:863-865`): if `Γ ⊢ φ : ℓ`, then `⊢ Γ valid`. -/
theorem context_valid (hwf : WellFormedAx A extraAx) {Γ : Context} {φ : Term} {ℓ : α}
    (h : ND A extraEq extraAx Γ φ ℓ) : Context.Valid Γ :=
  (invariant hwf h).1

/-- Lemma (`main.tex:867-869`): if `Γ ⊢ φ : ℓ`, then `ℓ ∈ ℒ`. -/
theorem label_mem (hwf : WellFormedAx A extraAx) {Γ : Context} {φ : Term} {ℓ : α}
    (h : ND A extraEq extraAx Γ φ ℓ) : ℓ ∈ A.carrier :=
  (invariant hwf h).2.2

/-- Lemma (`main.tex:871-873`): if `Γ ⊢ φ : ℓ` and `Γ ⊆ Γ'` and `⊢ Γ' valid`, then
`Γ' ⊢ φ : ℓ`. -/
theorem weaken {Γ Γ' : Context} {φ : Term} {ℓ : α}
    (h : ND A extraEq extraAx Γ φ ℓ) (hsub : Γ ⊆ Γ') (hΓ' : Context.Valid Γ') :
    ND A extraEq extraAx Γ' φ ℓ := by
  have haux : ∀ Δ : Context, Context.Valid Δ → ND A extraEq extraAx (Γ ∪ Δ) φ ℓ := by
    intro Δ
    induction Δ using Finset.induction_on with
    | empty =>
      intro _
      simpa using h
    | @insert ψ Δ _ ih =>
      intro hΔ
      have hψ : HasType ψ .prop := hΔ ψ (Finset.mem_insert_self ψ Δ)
      have hΔ' : Context.Valid Δ := fun χ hχ => hΔ χ (Finset.mem_insert_of_mem hχ)
      have hstep := ND.wk (ih hΔ') hψ
      have heq : Γ ∪ insert ψ Δ = (Γ ∪ Δ) ∪ {ψ} := by
        ext χ
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rwa [heq]
  have hdiff : Γ ∪ (Γ' \ Γ) = Γ' := Finset.union_sdiff_of_subset hsub
  rw [← hdiff]
  exact haux (Γ' \ Γ) (Context.valid_subset Finset.sdiff_subset hΓ')

/-- Lemma (`main.tex:935-937`): if `Γ ⊢ φ : ℓ` and `⊢ ℓ ≡ ℓ'`, then `Γ ⊢ φ : ℓ'`. -/
theorem taint_equiv {Γ : Context} {φ : Term} {ℓ ℓ' : α}
    (h : ND A extraEq extraAx Γ φ ℓ) (heq : TaintEquiv A extraEq ℓ ℓ') :
    ND A extraEq extraAx Γ φ ℓ' :=
  ND.lift h (TaintLe.of_equiv heq)

/-- Lemma (`main.tex:942-949`, part 1 — Cut with shared taint-label):
if `Γ ⊢ φ : ℓ` and `Γ ∪ {φ} ⊢ ψ : ℓ`, then `Γ ⊢ ψ : ℓ`. -/
theorem cut_same {Γ : Context} {φ ψ : Term} {ℓ : α}
    (hφ : ND A extraEq extraAx Γ φ ℓ) (hψ : ND A extraEq extraAx (Γ ∪ {φ}) ψ ℓ) :
    ND A extraEq extraAx Γ ψ ℓ :=
  ND.impE (ND.impI hψ) hφ

/-- Lemma (`main.tex:942-949`, part 2 — Cut with join of taint-labels):
if `Γ ⊢ φ : ℓ` and `Γ ∪ {φ} ⊢ ψ : ℓ'`, then `Γ ⊢ ψ : ℓ ⊔ ℓ'`. -/
theorem cut_join (hwf : WellFormedAx A extraAx) {Γ : Context} {φ ψ : Term} {ℓ ℓ' : α}
    (hφ : ND A extraEq extraAx Γ φ ℓ) (hψ : ND A extraEq extraAx (Γ ∪ {φ}) ψ ℓ') :
    ND A extraEq extraAx Γ ψ (A.join ℓ ℓ') :=
  have hℓ := label_mem hwf hφ
  have hℓ' := label_mem hwf hψ
  cut_same (ND.lift hφ (TaintLe.le_join_left hℓ hℓ')) (ND.lift hψ (TaintLe.le_join_right hℓ hℓ'))

/-- Monotonicity of `ND` under strengthening taint equations and foundational axioms. -/
theorem mono {extraEq₁ extraEq₂ : α → α → Prop} {extraAx₁ extraAx₂ : Context → Term → α → Prop}
    (heq : ∀ x y, extraEq₁ x y → extraEq₂ x y)
    (hax : ∀ Γ φ ℓ, extraAx₁ Γ φ ℓ → extraAx₂ Γ φ ℓ)
    {Γ : Context} {φ : Term} {ℓ : α}
    (h : ND A extraEq₁ extraAx₁ Γ φ ℓ) : ND A extraEq₂ extraAx₂ Γ φ ℓ := by
  induction h with
  | init hΓ hmem => exact .init hΓ hmem
  | trueI hΓ => exact .trueI hΓ
  | falseE _ hφ ih => exact .falseE ih hφ
  | lift _ hle ih => exact .lift ih (TaintLe.mono heq hle)
  | refl hΓ hr => exact .refl hΓ hr
  | sym _ ih => exact .sym ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | lamCong _ hτ hfv ih => exact .lamCong ih hτ hfv
  | appCong _ _ hfr ih₁ ih₂ => exact .appCong ih₁ ih₂ hfr
  | subst _ hr ih => exact .subst ih hr
  | beta hΓ hlam hs => exact .beta hΓ hlam hs
  | tySubst _ hτ ih => exact .tySubst ih hτ
  | eta hΓ hlam hfv => exact .eta hΓ hlam hfv
  | negI _ ih => exact .negI ih
  | negE _ _ ih₁ ih₂ => exact .negE ih₁ ih₂
  | iffE1 _ _ ih₁ ih₂ => exact .iffE1 ih₁ ih₂
  | wk _ hψ ih => exact .wk ih hψ
  | iffE2 _ _ ih₁ ih₂ => exact .iffE2 ih₁ ih₂
  | iffI _ _ ih₁ ih₂ => exact .iffI ih₁ ih₂
  | conjI _ _ ih₁ ih₂ => exact .conjI ih₁ ih₂
  | conjE1 _ ih => exact .conjE1 ih
  | conjE2 _ ih => exact .conjE2 ih
  | disjI1 _ hψ ih => exact .disjI1 ih hψ
  | disjE _ _ _ ih₁ ih₂ ih₃ => exact .disjE ih₁ ih₂ ih₃
  | disjI2 _ hφ ih => exact .disjI2 ih hφ
  | impI _ ih => exact .impI ih
  | impE _ _ ih₁ ih₂ => exact .impE ih₁ ih₂
  | allE _ hr ih => exact .allE ih hr
  | allI _ hτ hfv ih => exact .allI ih hτ hfv
  | exI _ hr ih => exact .exI ih hr
  | exE _ _ hfv ih₁ ih₂ => exact .exE ih₁ ih₂ hfv
  | ax ha => exact .ax (hax _ _ _ ha)

/-! ### Derived rules from Sections 2.2 and 3 -/

/-- Derived join-labeled conjunction introduction (`main.tex:905-911`). -/
theorem conjI_join (hwf : WellFormedAx A extraAx) {Γ : Context} {φ ψ : Term} {ℓ ℓ' : α}
    (hφ : ND A extraEq extraAx Γ φ ℓ) (hψ : ND A extraEq extraAx Γ ψ ℓ') :
    ND A extraEq extraAx Γ (φ.and ψ) (A.join ℓ ℓ') :=
  have hℓ := label_mem hwf hφ
  have hℓ' := label_mem hwf hψ
  ND.conjI (ND.lift hφ (TaintLe.le_join_left hℓ hℓ')) (ND.lift hψ (TaintLe.le_join_right hℓ hℓ'))

/-- Derived join-labeled disjunction elimination (`main.tex:921-931`, with `ℓ''` in the
conclusion). -/
theorem disjE_join (hwf : WellFormedAx A extraAx) {Γ : Context} {φ ψ ξ : Term} {ℓ ℓ' ℓ'' : α}
    (hd : ND A extraEq extraAx Γ (φ.or ψ) ℓ)
    (h₁ : ND A extraEq extraAx (Γ ∪ {φ}) ξ ℓ')
    (h₂ : ND A extraEq extraAx (Γ ∪ {ψ}) ξ ℓ'') :
    ND A extraEq extraAx Γ ξ (A.join (A.join ℓ ℓ') ℓ'') := by
  have hℓ := label_mem hwf hd
  have hℓ' := label_mem hwf h₁
  have hℓ'' := label_mem hwf h₂
  have hℓℓ' := A.join_mem hℓ hℓ'
  refine ND.disjE
    (ND.lift hd (TaintLe.trans (TaintLe.le_join_left hℓ hℓ') (TaintLe.le_join_left hℓℓ' hℓ'')))
    (ND.lift h₁ (TaintLe.trans (TaintLe.le_join_right hℓ hℓ') (TaintLe.le_join_left hℓℓ' hℓ'')))
    (ND.lift h₂ (TaintLe.le_join_right hℓℓ' hℓ''))

/-- Derived function extensionality rule (`main.tex:1106-1112`, with freshness `x:τ ∉ fv(f), fv(g)`
required by `(Neta)`). -/
theorem funExt (hwf : WellFormedAx A extraAx) {Γ : Context} {f g : Term} {x : ℕ}
    {τ τ' : PreType} {ℓ : α}
    (h : ND A extraEq extraAx Γ
      (Term.eq τ' (Term.app f (Term.var x τ)) (Term.app g (Term.var x τ))) ℓ)
    (hΓfv : ⟨x, τ⟩ ∉ Context.fv Γ) (hfv : ⟨x, τ⟩ ∉ f.fv) (hgv : ⟨x, τ⟩ ∉ g.fv) :
    ND A extraEq extraAx Γ (Term.eq (τ.arrow τ') f g) ℓ := by
  have hinv := invariant hwf h
  have hΓ := hinv.1
  have hℓ := hinv.2.2
  obtain ⟨hfx, hgx, _⟩ := HasType.eq_inv hinv.2.1
  obtain ⟨_, _, hx⟩ := HasType.app_inv hfx
  obtain ⟨_, hτ⟩ := HasType.var_inv hx
  have hlamf : HasType (Term.lam x τ (Term.app f (Term.var x τ))) (τ.arrow τ') :=
    HasType.lam hfx hτ
  have hlamg : HasType (Term.lam x τ (Term.app g (Term.var x τ))) (τ.arrow τ') :=
    HasType.lam hgx hτ
  have hcong : ND A extraEq extraAx Γ
      (Term.eq (τ.arrow τ')
        (Term.lam x τ (Term.app f (Term.var x τ)))
        (Term.lam x τ (Term.app g (Term.var x τ)))) ℓ :=
    ND.lamCong h hτ hΓfv
  have hetaf : ND A extraEq extraAx Γ
      (Term.eq (τ.arrow τ') f (Term.lam x τ (Term.app f (Term.var x τ)))) ℓ :=
    ND.sym (ND.lift (ND.eta hΓ hlamf hfv) (TaintLe.base_le hℓ))
  have hetag : ND A extraEq extraAx Γ
      (Term.eq (τ.arrow τ') (Term.lam x τ (Term.app g (Term.var x τ))) g) ℓ :=
    ND.lift (ND.eta hΓ hlamg hgv) (TaintLe.base_le hℓ)
  exact ND.trans hetaf (ND.trans hcong hetag)

/-- Derived set extensionality rule (`main.tex:1116-1122`): since sets are predicates into `Prop`
and `⟷` coincides with `=` at `Prop`, pointwise bi-implication yields set equality. -/
theorem setExt (hwf : WellFormedAx A extraAx) {Γ : Context} {S T : Term} {x : ℕ}
    {τ : PreType} {ℓ : α}
    (h : ND A extraEq extraAx Γ
      ((Term.app S (Term.var x τ)).iff (Term.app T (Term.var x τ))) ℓ)
    (hΓfv : ⟨x, τ⟩ ∉ Context.fv Γ) (hSfv : ⟨x, τ⟩ ∉ S.fv) (hTfv : ⟨x, τ⟩ ∉ T.fv) :
    ND A extraEq extraAx Γ (Term.eq (τ.arrow .prop) S T) ℓ :=
  funExt hwf (Term.iff_eq_eq _ _ ▸ h) hΓfv hSfv hTfv

end ND

namespace CoreND

variable {α : Type u} {A : TaintAlgebra α} {extraEq : α → α → Prop}

/-- Lemma (`main.tex:859-861`) specialized to core Natural Deduction:
if `Γ ⊢ φ : ℓ`, then `⊢ φ : Prop`. -/
theorem wellTyped {Γ : Context} {φ : Term} {ℓ : α} (h : CoreND A extraEq Γ φ ℓ) :
    HasType φ .prop :=
  ND.wellTyped (wellFormedAx_core A) h

/-- Lemma (`main.tex:863-865`) specialized to core Natural Deduction:
if `Γ ⊢ φ : ℓ`, then `⊢ Γ valid`. -/
theorem context_valid {Γ : Context} {φ : Term} {ℓ : α} (h : CoreND A extraEq Γ φ ℓ) :
    Context.Valid Γ :=
  ND.context_valid (wellFormedAx_core A) h

/-- Lemma (`main.tex:867-869`) specialized to core Natural Deduction:
if `Γ ⊢ φ : ℓ`, then `ℓ ∈ ℒ`. -/
theorem label_mem {Γ : Context} {φ : Term} {ℓ : α} (h : CoreND A extraEq Γ φ ℓ) :
    ℓ ∈ A.carrier :=
  ND.label_mem (wellFormedAx_core A) h

/-- Lemma (`main.tex:947`) specialized to core Natural Deduction:
if `Γ ⊢ φ : ℓ` and `Γ ∪ {φ} ⊢ ψ : ℓ'`, then `Γ ⊢ ψ : ℓ ⊔ ℓ'`. -/
theorem cut_join {Γ : Context} {φ ψ : Term} {ℓ ℓ' : α}
    (hφ : CoreND A extraEq Γ φ ℓ) (hψ : CoreND A extraEq (Γ ∪ {φ}) ψ ℓ') :
    CoreND A extraEq Γ ψ (A.join ℓ ℓ') :=
  ND.cut_join (wellFormedAx_core A) hφ hψ

end CoreND

end Papers.arxiv_2302_10137

end
