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

public import Papers.arxiv_2302_10137.Foundations
import Cslib.Foundations.Data.HasFresh
import Mathlib.Data.Finset.Image
import Mathlib.Logic.Function.Basic

/-!
# Standard Higher-Order Logic Semantics for Pluralistic HOL

This module defines standard set-theoretic HOL semantics for the syntax of `arXiv:2302.10137`
inside Lean's type/proposition hierarchy (`Prop` for `Prop`, `Bool` for `Bool`, function spaces
`A → B` for `τ₁ → τ₂`, and arbitrary inhabited types for type variables), together with the
coincidence, term-substitution, type-variable-substitution, and logical-connective equations used
to establish soundness and consistency in `Papers.arxiv_2302_10137.Soundness`.

## Main definitions

* `Papers.arxiv_2302_10137.SemType`: inhabited semantic domain in `Type`.
* `Papers.arxiv_2302_10137.interpTy`: interpretation of pre-types into `SemType`.
* `Papers.arxiv_2302_10137.HOLModel`: standard HOL interpretation of type variables and
  constants respecting all logical connectives, quantifiers, equality, and `Bool` operations.
* `Papers.arxiv_2302_10137.evalTerm` and `evalFormula`: denotational semantics of terms and
  formulae.

## Main results

* `interpTy_subst`: type-variable substitution commutes with semantic type interpretation.
* `evalTerm_congr_env`, `evalFormula_congr_env`: coincidence lemmas on free term variables.
* `evalTerm_subst`, `evalFormula_subst`: semantic substitution lemma for terms and formulae.
* `evalFormula_typeSubst`: semantic substitution lemma for type-variable instantiation.
-/

public section

namespace Papers.arxiv_2302_10137

/-- An inhabited semantic type domain in `Type 0`. -/
structure SemType : Type 1 where
  /-- Underlying carrier type. -/
  carrier : Type
  /-- Default inhabitant witnessing non-emptiness. -/
  default : carrier

namespace SemType

/-- Semantic domain for `Prop`. -/
@[expose] def prop : SemType := ⟨Prop, True⟩

/-- Semantic domain for `Bool`. -/
@[expose] def bool : SemType := ⟨Bool, false⟩

/-- Trivial inhabited semantic domain for uninterpreted base types. -/
@[expose] def unit : SemType := ⟨PUnit, .unit⟩

/-- Function-space semantic domain `A → B`. -/
@[expose] def arrow (A B : SemType) : SemType :=
  ⟨A.carrier → B.carrier, fun _ => B.default⟩

end SemType

/-- Transport a semantic value across an equality of `SemType`s. -/
def castSem {A B : SemType} (h : A = B) (x : A.carrier) : B.carrier :=
  h ▸ x

@[simp]
theorem castSem_rfl {A : SemType} (x : A.carrier) : castSem rfl x = x := by rfl

theorem castSem_trans {A B C : SemType} (h₁ : A = B) (h₂ : B = C) (x : A.carrier) :
    castSem h₂ (castSem h₁ x) = castSem (h₁.trans h₂) x := by
  cases h₁; cases h₂; rfl

theorem castSem_symm_cancel {A B : SemType} (h : A = B) (x : A.carrier) :
    castSem h.symm (castSem h x) = x := by
  cases h; rfl

theorem castSem_cancel_symm {A B : SemType} (h : A = B) (y : B.carrier) :
    castSem h (castSem h.symm y) = y := by
  cases h; rfl

theorem castSem_arrow {A₁ B₁ A₂ B₂ : SemType} (h₁ : A₁ = B₁) (h₂ : A₂ = B₂)
    (f : A₁.carrier → A₂.carrier) (a : A₁.carrier) :
    castSem (congrArg₂ SemType.arrow h₁ h₂) f (castSem h₁ a) = castSem h₂ (f a) := by
  cases h₁; cases h₂; rfl

theorem castSem_eq_iff {A B : SemType} (h : A = B) (x y : A.carrier) :
    castSem h x = castSem h y ↔ x = y := by
  cases h; rfl

theorem castSem_irrel {A B : SemType} (h₁ h₂ : A = B) (x : A.carrier) :
    castSem h₁ x = castSem h₂ x := by
  rfl

/-- Interpretation of pre-types under a type-variable valuation `ρ : ℕ → SemType`. -/
@[expose] def interpTy (ρ : ℕ → SemType) : PreType → SemType
  | .var α => ρ α
  | .former .star .prop => SemType.prop
  | .former .star .bool => SemType.bool
  | .app (.app (.former (.arrow (.arrow .star)) .arr) τ₁) τ₂ =>
      SemType.arrow (interpTy ρ τ₁) (interpTy ρ τ₂)
  | _ => SemType.unit

@[simp] theorem interpTy_prop (ρ : ℕ → SemType) : interpTy ρ PreType.prop = SemType.prop := by rfl
@[simp] theorem interpTy_bool (ρ : ℕ → SemType) : interpTy ρ PreType.bool = SemType.bool := by rfl
@[simp] theorem interpTy_arrow (ρ : ℕ → SemType) (τ₁ τ₂ : PreType) :
    interpTy ρ (τ₁.arrow τ₂) = SemType.arrow (interpTy ρ τ₁) (interpTy ρ τ₂) := by rfl

private theorem castSem_arrow_eq {A₁ B₁ A₂ B₂ : SemType}
    (h : SemType.arrow A₁ A₂ = SemType.arrow B₁ B₂)
    (h₁ : A₁ = B₁) (h₂ : A₂ = B₂) (f : A₁.carrier → A₂.carrier) (a : A₁.carrier) :
    castSem h f (castSem h₁ a) = castSem h₂ (f a) := by
  cases h₁; cases h₂; rfl

private theorem castSem_interpTy_arrow {ρ₁ ρ₂ : ℕ → SemType} {σ₁ σ₂ τ₁ τ₂ : PreType}
    (h : interpTy ρ₁ (σ₁.arrow τ₁) = interpTy ρ₂ (σ₂.arrow τ₂))
    (hσ : interpTy ρ₁ σ₁ = interpTy ρ₂ σ₂) (hτ : interpTy ρ₁ τ₁ = interpTy ρ₂ τ₂)
    (f : (interpTy ρ₁ (σ₁.arrow τ₁)).carrier) (a : (interpTy ρ₁ σ₁).carrier) :
    castSem h f (castSem hσ a) = castSem hτ (f a) :=
  castSem_arrow_eq h hσ hτ f a

private theorem castSem_interpTy_arrow_apply {ρ₁ ρ₂ : ℕ → SemType} {σ₁ σ₂ τ₁ τ₂ : PreType}
    (h : interpTy ρ₁ (σ₁.arrow τ₁) = interpTy ρ₂ (σ₂.arrow τ₂))
    (hσ : interpTy ρ₁ σ₁ = interpTy ρ₂ σ₂) (hτ : interpTy ρ₁ τ₁ = interpTy ρ₂ τ₂)
    (f : (interpTy ρ₁ (σ₁.arrow τ₁)).carrier) (b : (interpTy ρ₂ σ₂).carrier) :
    castSem h f b = castSem hτ (f (castSem hσ.symm b)) := by
  have := castSem_interpTy_arrow h hσ hτ f (castSem hσ.symm b)
  rwa [castSem_cancel_symm] at this

/-- Type-variable substitution on well-kinded types commutes with semantic interpretation. -/
theorem interpTy_subst (ρ : ℕ → SemType) {τ τ' : PreType} {β : ℕ} (hτ : HasKind τ .star) :
    interpTy ρ (τ.subst β τ') = interpTy (Function.update ρ β (interpTy ρ τ')) τ := by
  cases hτ with
  | var α =>
    simp only [PreType.subst_var]
    by_cases hαβ : α = β
    · subst hαβ; simp [interpTy]
    · simp [interpTy, hαβ]
  | former _ F =>
    cases F <;> simp [PreType.subst_former, interpTy]
  | @app σ₁ σ₂ _ hσ₁ hσ₂ =>
    cases hσ₁ with
    | former _ F =>
      cases F <;> simp [PreType.subst_app, PreType.subst_former, interpTy]
    | @app σ₀ σ₁' _ hσ₀ hσ₁' =>
      cases hσ₀ with
      | former _ F =>
        cases F with
        | arr =>
          have ih₁ := interpTy_subst ρ (β := β) (τ' := τ') hσ₁'
          have ih₂ := interpTy_subst ρ (β := β) (τ' := τ') hσ₂
          have hsub : (((PreType.former (.arrow (.arrow .star)) .arr).app σ₁').app σ₂).subst
              β τ' = (σ₁'.subst β τ').arrow (σ₂.subst β τ') :=
            PreType.subst_arrow σ₁' σ₂ β τ'
          rw [hsub, interpTy_arrow, ih₁, ih₂]
          rfl
        | user _ _ => simp [PreType.subst_app, PreType.subst_former, interpTy]
      | app _ _ =>
        simp only [PreType.subst_app, interpTy]

/-- A standard HOL semantic model: a type-variable assignment `tyVal` together with an
interpretation `constVal` of constants agreeing with standard logic and `Bool` on all built-in
logical and Boolean constants. -/
structure HOLModel : Type 1 where
  /-- Assignment of inhabited semantic domains to type variables. -/
  tyVal : ℕ → SemType
  /-- Interpretation of each constant `c : τ`. -/
  constVal : (c : ConstName) → (τ : PreType) → (interpTy tyVal τ).carrier
  /-- Standard interpretation of `⊤ : Prop`. -/
  top_eq : constVal .top .prop = True
  /-- Standard interpretation of `⊥ : Prop`. -/
  bot_eq : constVal .bot .prop = False
  /-- Standard interpretation of `¬ : Prop → Prop`. -/
  not_eq : constVal .not (PreType.prop.arrow .prop) = Not
  /-- Standard interpretation of `∧ : Prop → Prop → Prop`. -/
  and_eq : constVal .and (PreType.prop.arrow (PreType.prop.arrow .prop)) = And
  /-- Standard interpretation of `∨ : Prop → Prop → Prop`. -/
  or_eq : constVal .or (PreType.prop.arrow (PreType.prop.arrow .prop)) = Or
  /-- Standard interpretation of `⟶ : Prop → Prop → Prop`. -/
  imp_eq : constVal .imp (PreType.prop.arrow (PreType.prop.arrow .prop)) = fun P Q => P → Q
  /-- Standard interpretation of `= : τ → τ → Prop`. -/
  eq_eq : ∀ τ, HasKind τ .star →
    constVal .eq (τ.arrow (τ.arrow .prop)) = fun x y => x = y
  /-- Standard interpretation of `∀ : (τ → Prop) → Prop`. -/
  all_eq : ∀ τ, HasKind τ .star →
    constVal .all ((τ.arrow .prop).arrow .prop) = fun P => ∀ x, P x
  /-- Standard interpretation of `∃ : (τ → Prop) → Prop`. -/
  ex_eq : ∀ τ, HasKind τ .star →
    constVal .ex ((τ.arrow .prop).arrow .prop) = fun P => ∃ x, P x
  /-- Standard interpretation of `true : Bool`. -/
  btrue_eq : constVal .btrue .bool = true
  /-- Standard interpretation of `false : Bool`. -/
  bfalse_eq : constVal .bfalse .bool = false
  /-- Standard interpretation of `ite : Bool → τ → τ → τ`. -/
  ite_eq : ∀ τ, HasKind τ .star →
    constVal .ite (PreType.bool.arrow (τ.arrow (τ.arrow τ))) =
      fun b t f => cond b t f

/-- Helper transporting `M.constVal c σ₁` across a syntactic equality `σ₁ = σ₂`. -/
private theorem castSem_constVal_eq {M : HOLModel} {c : ConstName} {σ₁ σ₂ : PreType}
    {A : SemType} (hσ : σ₁ = σ₂) (hA : interpTy M.tyVal σ₁ = A) :
    castSem hA (M.constVal c σ₁) = castSem (hσ ▸ hA) (M.constVal c σ₂) := by
  subst hσ; rfl

/-- Canonical standard constant interpretation for any type-variable assignment `ρ`. -/
def stdConstVal (ρ : ℕ → SemType) (c : ConstName) (τ : PreType) : (interpTy ρ τ).carrier :=
  match c, τ with
  | .top, .former .star .prop => True
  | .bot, .former .star .prop => False
  | .not, .app (.app (.former (.arrow (.arrow .star)) .arr)
      (.former .star .prop)) (.former .star .prop) => Not
  | .and, .app (.app (.former (.arrow (.arrow .star)) .arr)
      (.former .star .prop))
      (.app (.app (.former (.arrow (.arrow .star)) .arr)
        (.former .star .prop)) (.former .star .prop)) => And
  | .or, .app (.app (.former (.arrow (.arrow .star)) .arr)
      (.former .star .prop))
      (.app (.app (.former (.arrow (.arrow .star)) .arr)
        (.former .star .prop)) (.former .star .prop)) => Or
  | .imp, .app (.app (.former (.arrow (.arrow .star)) .arr)
      (.former .star .prop))
      (.app (.app (.former (.arrow (.arrow .star)) .arr)
        (.former .star .prop)) (.former .star .prop)) => fun P Q => P → Q
  | .eq, .app (.app (.former (.arrow (.arrow .star)) .arr) σ₁)
      (.app (.app (.former (.arrow (.arrow .star)) .arr) σ₂) (.former .star .prop)) =>
      if h : σ₁ = σ₂ then
        fun x y => castSem (congrArg (interpTy ρ) h) x = y
      else fun _ _ => True
  | .all, .app (.app (.former (.arrow (.arrow .star)) .arr)
      (.app (.app (.former (.arrow (.arrow .star)) .arr) σ) (.former .star .prop)))
      (.former .star .prop) => fun (P : (interpTy ρ σ).carrier → Prop) => ∀ x, P x
  | .ex, .app (.app (.former (.arrow (.arrow .star)) .arr)
      (.app (.app (.former (.arrow (.arrow .star)) .arr) σ) (.former .star .prop)))
      (.former .star .prop) => fun (P : (interpTy ρ σ).carrier → Prop) => ∃ x, P x
  | .btrue, .former .star .bool => true
  | .bfalse, .former .star .bool => false
  | .ite, .app (.app (.former (.arrow (.arrow .star)) .arr) (.former .star .bool))
      (.app (.app (.former (.arrow (.arrow .star)) .arr) σ₁)
        (.app (.app (.former (.arrow (.arrow .star)) .arr) σ₂) σ₃)) =>
      if h₁ : σ₁ = σ₃ then
        if h₂ : σ₂ = σ₃ then
          fun b t f => cond b (castSem (congrArg (interpTy ρ) h₁) t)
            (castSem (congrArg (interpTy ρ) h₂) f)
        else fun _ _ _ => (interpTy ρ σ₃).default
      else fun _ _ _ => (interpTy ρ σ₃).default
  | _, τ => (interpTy ρ τ).default

private theorem stdConstVal_eq (ρ : ℕ → SemType) (τ : PreType) :
    stdConstVal ρ .eq (τ.arrow (τ.arrow .prop)) = fun x y => x = y := by
  change (if h : τ = τ then fun x y => castSem (congrArg (interpTy ρ) h) x = y
    else fun _ _ => True) = fun x y => x = y
  simp only [dite_true, castSem_rfl]

private theorem stdConstVal_ite (ρ : ℕ → SemType) (τ : PreType) :
    stdConstVal ρ .ite (PreType.bool.arrow (τ.arrow (τ.arrow τ))) =
      fun b t f => cond b t f := by
  change (if h₁ : τ = τ then
      if h₂ : τ = τ then
        fun b t f => cond b (castSem (congrArg (interpTy ρ) h₁) t)
          (castSem (congrArg (interpTy ρ) h₂) f)
      else fun _ _ _ => (interpTy ρ τ).default
    else fun _ _ _ => (interpTy ρ τ).default) = fun b t f => cond b t f
  simp only [dite_true, castSem_rfl]

/-- The canonical standard HOL model assigning `SemType.unit` to every type variable. -/
def HOLModel.std : HOLModel where
  tyVal := fun _ => SemType.unit
  constVal := stdConstVal (fun _ => SemType.unit)
  top_eq := rfl
  bot_eq := rfl
  not_eq := rfl
  and_eq := rfl
  or_eq := rfl
  imp_eq := rfl
  eq_eq := fun τ _ => stdConstVal_eq (fun _ => SemType.unit) τ
  all_eq := fun _ _ => rfl
  ex_eq := fun _ _ => rfl
  btrue_eq := rfl
  bfalse_eq := rfl
  ite_eq := fun τ _ => stdConstVal_ite (fun _ => SemType.unit) τ

/-- Pull back a `HOLModel` along a type-variable substitution `[β := τ']`. -/
noncomputable def HOLModel.pullback (M : HOLModel) (β : ℕ) (τ' : PreType)
    (hτ' : HasKind τ' .star) : HOLModel := by
  classical
  let ρ' : ℕ → SemType := Function.update M.tyVal β (interpTy M.tyVal τ')
  refine
    { tyVal := ρ'
      constVal := fun c σ =>
        if hσ : HasKind σ .star then
          castSem (interpTy_subst M.tyVal (β := β) (τ' := τ') hσ)
            (M.constVal c (σ.subst β τ'))
        else (interpTy ρ' σ).default
      top_eq := ?_
      bot_eq := ?_
      not_eq := ?_
      and_eq := ?_
      or_eq := ?_
      imp_eq := ?_
      eq_eq := ?_
      all_eq := ?_
      ex_eq := ?_
      btrue_eq := ?_
      bfalse_eq := ?_
      ite_eq := ?_ }
  · simp only [HasKind.prop, ↓reduceDIte]
    rw [castSem_constVal_eq (PreType.subst_prop β τ')]
    exact M.top_eq
  · simp only [HasKind.prop, ↓reduceDIte]
    rw [castSem_constVal_eq (PreType.subst_prop β τ')]
    exact M.bot_eq
  · have hty : HasKind (PreType.prop.arrow .prop) .star :=
      HasKind.arrow HasKind.prop HasKind.prop
    have hsub : (PreType.prop.arrow .prop).subst β τ' = PreType.prop.arrow .prop := by
      simp
    simp only [hty, ↓reduceDIte]
    rw [castSem_constVal_eq hsub]
    exact M.not_eq
  · have hty : HasKind (PreType.prop.arrow (PreType.prop.arrow .prop)) .star :=
      HasKind.arrow HasKind.prop (HasKind.arrow HasKind.prop HasKind.prop)
    have hsub : (PreType.prop.arrow (PreType.prop.arrow .prop)).subst β τ' =
        PreType.prop.arrow (PreType.prop.arrow .prop) := by simp
    simp only [hty, ↓reduceDIte]
    rw [castSem_constVal_eq hsub]
    exact M.and_eq
  · have hty : HasKind (PreType.prop.arrow (PreType.prop.arrow .prop)) .star :=
      HasKind.arrow HasKind.prop (HasKind.arrow HasKind.prop HasKind.prop)
    have hsub : (PreType.prop.arrow (PreType.prop.arrow .prop)).subst β τ' =
        PreType.prop.arrow (PreType.prop.arrow .prop) := by simp
    simp only [hty, ↓reduceDIte]
    rw [castSem_constVal_eq hsub]
    exact M.or_eq
  · have hty : HasKind (PreType.prop.arrow (PreType.prop.arrow .prop)) .star :=
      HasKind.arrow HasKind.prop (HasKind.arrow HasKind.prop HasKind.prop)
    have hsub : (PreType.prop.arrow (PreType.prop.arrow .prop)).subst β τ' =
        PreType.prop.arrow (PreType.prop.arrow .prop) := by simp
    simp only [hty, ↓reduceDIte]
    rw [castSem_constVal_eq hsub]
    exact M.imp_eq
  · intro τ hτ
    have hty : HasKind (τ.arrow (τ.arrow .prop)) .star :=
      HasKind.arrow hτ (HasKind.arrow hτ HasKind.prop)
    have hσ : (τ.arrow (τ.arrow .prop)).subst β τ' =
        (τ.subst β τ').arrow ((τ.subst β τ').arrow .prop) := by simp
    simp only [hty, ↓reduceDIte]
    rw [castSem_constVal_eq hσ]
    have hτs : HasKind (τ.subst β τ') .star := HasKind.subst hτ hτ'
    have heq := M.eq_eq (τ.subst β τ') hτs
    have hsub := interpTy_subst M.tyVal (β := β) (τ' := τ') hτ
    have hprop : interpTy M.tyVal .prop = interpTy ρ' .prop := rfl
    have hinner : interpTy M.tyVal ((τ.subst β τ').arrow .prop) = interpTy ρ' (τ.arrow .prop) :=
      congrArg₂ SemType.arrow hsub hprop
    funext x y
    rw [castSem_interpTy_arrow_apply _ hsub hinner,
      castSem_interpTy_arrow_apply _ hsub hprop, heq]
    exact propext (castSem_eq_iff hsub.symm x y)
  · intro τ hτ
    have hty : HasKind ((τ.arrow .prop).arrow .prop) .star :=
      HasKind.arrow (HasKind.arrow hτ HasKind.prop) HasKind.prop
    have hσ : ((τ.arrow .prop).arrow .prop).subst β τ' =
        ((τ.subst β τ').arrow .prop).arrow .prop := by simp
    simp only [hty, ↓reduceDIte]
    rw [castSem_constVal_eq hσ]
    have hτs : HasKind (τ.subst β τ') .star := HasKind.subst hτ hτ'
    have hall := M.all_eq (τ.subst β τ') hτs
    have hsub := interpTy_subst M.tyVal (β := β) (τ' := τ') hτ
    have hprop : interpTy M.tyVal .prop = interpTy ρ' .prop := rfl
    have hfn : interpTy M.tyVal ((τ.subst β τ').arrow .prop) = interpTy ρ' (τ.arrow .prop) :=
      congrArg₂ SemType.arrow hsub hprop
    funext P
    rw [castSem_interpTy_arrow_apply _ hfn hprop, hall]
    change (∀ a, castSem hfn.symm P a) = (∀ x, P x)
    refine propext ⟨fun h x => ?_, fun h a => ?_⟩
    · have hx := h (castSem hsub.symm x)
      rw [castSem_interpTy_arrow_apply _ hsub.symm hprop.symm, castSem_cancel_symm] at hx
      exact hx
    · rw [castSem_interpTy_arrow_apply _ hsub.symm hprop.symm]
      exact h (castSem hsub a)
  · intro τ hτ
    have hty : HasKind ((τ.arrow .prop).arrow .prop) .star :=
      HasKind.arrow (HasKind.arrow hτ HasKind.prop) HasKind.prop
    have hσ : ((τ.arrow .prop).arrow .prop).subst β τ' =
        ((τ.subst β τ').arrow .prop).arrow .prop := by simp
    simp only [hty, ↓reduceDIte]
    rw [castSem_constVal_eq hσ]
    have hτs : HasKind (τ.subst β τ') .star := HasKind.subst hτ hτ'
    have hex := M.ex_eq (τ.subst β τ') hτs
    have hsub := interpTy_subst M.tyVal (β := β) (τ' := τ') hτ
    have hprop : interpTy M.tyVal .prop = interpTy ρ' .prop := rfl
    have hfn : interpTy M.tyVal ((τ.subst β τ').arrow .prop) = interpTy ρ' (τ.arrow .prop) :=
      congrArg₂ SemType.arrow hsub hprop
    funext P
    rw [castSem_interpTy_arrow_apply _ hfn hprop, hex]
    change (∃ a, castSem hfn.symm P a) = (∃ x, P x)
    refine propext ⟨fun ⟨a, ha⟩ => ?_, fun ⟨x, hx⟩ => ?_⟩
    · refine ⟨castSem hsub a, ?_⟩
      rw [castSem_interpTy_arrow_apply _ hsub.symm hprop.symm] at ha
      exact ha
    · refine ⟨castSem hsub.symm x, ?_⟩
      rw [castSem_interpTy_arrow_apply _ hsub.symm hprop.symm, castSem_cancel_symm]
      exact hx
  · simp only [HasKind.bool, ↓reduceDIte]
    rw [castSem_constVal_eq (PreType.subst_bool β τ')]
    exact M.btrue_eq
  · simp only [HasKind.bool, ↓reduceDIte]
    rw [castSem_constVal_eq (PreType.subst_bool β τ')]
    exact M.bfalse_eq
  · intro τ hτ
    have hty : HasKind (PreType.bool.arrow (τ.arrow (τ.arrow τ))) .star :=
      HasKind.arrow HasKind.bool (HasKind.arrow hτ (HasKind.arrow hτ hτ))
    have hσ : (PreType.bool.arrow (τ.arrow (τ.arrow τ))).subst β τ' =
        PreType.bool.arrow ((τ.subst β τ').arrow ((τ.subst β τ').arrow (τ.subst β τ'))) := by simp
    simp only [hty, ↓reduceDIte]
    rw [castSem_constVal_eq hσ]
    have hτs : HasKind (τ.subst β τ') .star := HasKind.subst hτ hτ'
    have hite := M.ite_eq (τ.subst β τ') hτs
    have hsub := interpTy_subst M.tyVal (β := β) (τ' := τ') hτ
    have hbool : interpTy M.tyVal .bool = interpTy ρ' .bool := rfl
    have h1 : interpTy M.tyVal ((τ.subst β τ').arrow ((τ.subst β τ').arrow (τ.subst β τ'))) =
        interpTy ρ' (τ.arrow (τ.arrow τ)) :=
      congrArg₂ SemType.arrow hsub (congrArg₂ SemType.arrow hsub hsub)
    have h2 : interpTy M.tyVal ((τ.subst β τ').arrow (τ.subst β τ')) = interpTy ρ' (τ.arrow τ) :=
      congrArg₂ SemType.arrow hsub hsub
    funext b t f
    rw [castSem_interpTy_arrow_apply _ hbool h1,
      castSem_interpTy_arrow_apply _ hsub h2,
      castSem_interpTy_arrow_apply _ hsub hsub, hite]
    cases b
    · exact castSem_cancel_symm hsub f
    · exact castSem_cancel_symm hsub t

/-- Variable assignment into a `HOLModel`. -/
abbrev SemEnv (M : HOLModel) : Type := (v : TermVar) → (interpTy M.tyVal v.ty).carrier

/-- Pointwise update of a semantic variable environment at variable `v`. -/
def updateEnv {M : HOLModel} (env : SemEnv M) (v : TermVar)
    (x : (interpTy M.tyVal v.ty).carrier) : SemEnv M :=
  fun w => if h : w = v then castSem (congrArg (interpTy M.tyVal) (congrArg TermVar.ty h.symm)) x
    else env w

@[simp]
theorem updateEnv_self {M : HOLModel} (env : SemEnv M) (v : TermVar)
    (x : (interpTy M.tyVal v.ty).carrier) : updateEnv env v x v = x := by
  simp [updateEnv]

@[simp]
theorem updateEnv_ne {M : HOLModel} (env : SemEnv M) {v w : TermVar} (h : w ≠ v)
    (x : (interpTy M.tyVal v.ty).carrier) : updateEnv env v x w = env w := by
  simp [updateEnv, h]

/-- Pull back a variable environment `env` for `M` to `M.pullback β τ' hτ'`. -/
noncomputable def pullbackEnv {M : HOLModel} (env : SemEnv M) (β : ℕ) (τ' : PreType)
    (hτ' : HasKind τ' .star) : SemEnv (M.pullback β τ' hτ') := by
  classical
  intro v
  exact if hv : HasKind v.ty .star then
    castSem ((congrArg (interpTy M.tyVal) (TermVar.typeSubst_ty v β τ')).trans
      (interpTy_subst M.tyVal (β := β) (τ' := τ') hv)) (env (v.typeSubst β τ'))
  else (interpTy (M.pullback β τ' hτ').tyVal v.ty).default

private theorem interpTy_subst_pullback (M : HOLModel) {τ τ' : PreType} {β : ℕ}
    (hτ : HasKind τ .star) (hτ' : HasKind τ' .star) :
    interpTy M.tyVal (τ.subst β τ') = interpTy (M.pullback β τ' hτ').tyVal τ :=
  interpTy_subst M.tyVal hτ

private theorem pullback_constVal (M : HOLModel) (c : ConstName) {τ τ' : PreType} {β : ℕ}
    (hτ : HasKind τ .star) (hτ' : HasKind τ' .star) :
    (M.pullback β τ' hτ').constVal c τ =
      castSem (interpTy_subst_pullback M hτ hτ') (M.constVal c (τ.subst β τ')) := by
  classical
  change (if h : HasKind τ .star then
      castSem (interpTy_subst M.tyVal (β := β) (τ' := τ') h) (M.constVal c (τ.subst β τ'))
    else _) = _
  simp only [hτ, ↓reduceDIte]
  rfl

private theorem pullbackEnv_of_hasKind {M : HOLModel} (env : SemEnv M) {β : ℕ} {τ' : PreType}
    (hτ' : HasKind τ' .star) {v : TermVar} (hv : HasKind v.ty .star) :
    pullbackEnv env β τ' hτ' v =
      castSem ((congrArg (interpTy M.tyVal) (TermVar.typeSubst_ty v β τ')).trans
        (interpTy_subst_pullback M hv hτ')) (env (v.typeSubst β τ')) := by
  classical
  change (if h : HasKind v.ty .star then
      castSem ((congrArg (interpTy M.tyVal) (TermVar.typeSubst_ty v β τ')).trans
        (interpTy_subst M.tyVal (β := β) (τ' := τ') h)) (env (v.typeSubst β τ'))
    else _) = _
  simp only [hv, ↓reduceDIte]
  rfl

/-- Computable type inference for locally closed pre-terms. -/
def inferClosedType? : PreTerm → Option PreType
  | .bvar _ => none
  | .fvar v => some v.ty
  | .const _ τ => some τ
  | .app r _ =>
    match inferClosedType? r with
    | some (.app (.app (.former (.arrow (.arrow .star)) .arr) _) τ') => some τ'
    | _ => none
  | .lam τ body =>
    let z := Cslib.HasFresh.fresh (body.fv.image TermVar.name)
    match inferClosedType? (body.openRec 0 (.fvar ⟨z, τ⟩)) with
    | some τ' => some (τ.arrow τ')
    | none => none
termination_by t => t.depthSize
decreasing_by
  · simp
  · simp

private theorem inferClosedType?_of_hasTypeRaw_aux :
    ∀ n : ℕ, ∀ {t : PreTerm} {τ : PreType},
      t.depthSize ≤ n → HasTypeRaw t τ → inferClosedType? t = some τ
  | 0, t, _, hsz, _ => by cases t <;> simp at hsz
  | n + 1, t, τ, hsz, ht => by
    cases ht with
    | var _ => simp [inferClosedType?]
    | const _ => simp [inferClosedType?]
    | @app r s σ τ' hr _ =>
      simp only [PreTerm.depthSize_app] at hsz
      have ihr := inferClosedType?_of_hasTypeRaw_aux n (by omega) hr
      rw [inferClosedType?, ihr]
      rfl
    | @lam σ τ' body L hσ hbody =>
      simp only [PreTerm.depthSize_lam] at hsz
      rw [inferClosedType?]
      set z := Cslib.HasFresh.fresh (body.fv.image TermVar.name)
      obtain ⟨w, hw⟩ := Cslib.HasFresh.fresh_exists (L ∪ body.fv.image TermVar.name)
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hw
      have hw_not_fv : ⟨w, σ⟩ ∉ body.fv := fun h => hw.2 ⟨w, σ⟩ h rfl
      have hbody_w := hbody w hw.1
      have hopen_eq : (body.openRec 0 (.fvar ⟨w, σ⟩)).subst ⟨w, σ⟩ (.fvar ⟨z, σ⟩) =
          body.openRec 0 (.fvar ⟨z, σ⟩) := by
        rw [PreTerm.openRec_subst_comm (PreTerm.isLC_fvar ⟨z, σ⟩)]
        simp [PreTerm.subst_of_notMem_fv hw_not_fv]
      have hbody_z : HasTypeRaw (body.openRec 0 (.fvar ⟨z, σ⟩)) τ' := by
        rw [← hopen_eq]
        exact HasTypeRaw.subst hbody_w (HasTypeRaw.var hσ) (PreTerm.isLC_fvar _)
      have hsz' : (body.openRec 0 (.fvar ⟨z, σ⟩)).depthSize ≤ n := by
        rw [PreTerm.depthSize_openRec_fvar]; omega
      rw [inferClosedType?_of_hasTypeRaw_aux n hsz' hbody_z]

theorem inferClosedType?_of_hasTypeRaw {t : PreTerm} {τ : PreType} (ht : HasTypeRaw t τ) :
    inferClosedType? t = some τ :=
  inferClosedType?_of_hasTypeRaw_aux t.depthSize (Nat.le_refl _) ht

/-- Denotational evaluation of a locally closed pre-term at expected type `τ` in `M`. -/
def evalPreTerm (M : HOLModel) (env : SemEnv M) (t : PreTerm) (τ : PreType) :
    (interpTy M.tyVal τ).carrier :=
  match t with
  | .bvar _ => (interpTy M.tyVal τ).default
  | .fvar v =>
    if h : v.ty = τ then castSem (congrArg (interpTy M.tyVal) h) (env v)
    else (interpTy M.tyVal τ).default
  | .const c σ =>
    if h : σ = τ then castSem (congrArg (interpTy M.tyVal) h) (M.constVal c σ)
    else (interpTy M.tyVal τ).default
  | .app r s =>
    let σ := (inferClosedType? s).getD .prop
    (evalPreTerm M env r (σ.arrow τ)) (evalPreTerm M env s σ)
  | .lam σ body =>
    match τ with
    | .app (.app (.former (.arrow (.arrow .star)) .arr) σ₁) τ' =>
      if h : σ = σ₁ then
        fun x =>
          let z := Cslib.HasFresh.fresh (body.fv.image TermVar.name)
          evalPreTerm M
            (updateEnv env ⟨z, σ⟩ (castSem (congrArg (interpTy M.tyVal) h.symm) x))
            (body.openRec 0 (.fvar ⟨z, σ⟩)) τ'
      else (interpTy M.tyVal _).default
    | _ => (interpTy M.tyVal _).default
termination_by t.depthSize
decreasing_by
  · simp
  · simp
  · simp

private theorem evalPreTerm_app_eq (M : HOLModel) (env : SemEnv M) {r s : PreTerm} {σ τ : PreType}
    (hinf : inferClosedType? s = some σ) :
    evalPreTerm M env (.app r s) τ = (evalPreTerm M env r (σ.arrow τ)) (evalPreTerm M env s σ) := by
  conv_lhs => unfold evalPreTerm
  generalize h : (inferClosedType? s).getD PreType.prop = σ'
  have hσ : σ' = σ := by rw [← h, hinf]; rfl
  subst hσ
  rfl

private theorem evalPreTerm_lam_arrow (M : HOLModel) (env : SemEnv M)
    (σ τ' : PreType) (body : PreTerm) :
    evalPreTerm M env (.lam σ body) (σ.arrow τ') =
      fun (x : (interpTy M.tyVal σ).carrier) =>
        evalPreTerm M
          (updateEnv env ⟨Cslib.HasFresh.fresh (body.fv.image TermVar.name), σ⟩ x)
          (body.openRec 0 (.fvar ⟨Cslib.HasFresh.fresh (body.fv.image TermVar.name), σ⟩)) τ' := by
  change evalPreTerm M env (.lam σ body)
    (.app (.app (.former (.arrow (.arrow .star)) .arr) σ) τ') = _
  conv_lhs => unfold evalPreTerm
  simp only [↓reduceDIte, castSem_rfl]
  rfl

private theorem evalPreTerm_congr_env_aux :
    ∀ n : ℕ, ∀ {M : HOLModel} {env₁ env₂ : SemEnv M} {t : PreTerm} {τ : PreType},
      t.depthSize ≤ n →
      (∀ v ∈ t.fv, env₁ v = env₂ v) →
      evalPreTerm M env₁ t τ = evalPreTerm M env₂ t τ
  | 0, _, _, _, t, _, hsz, _ => by cases t <;> simp at hsz
  | n + 1, M, env₁, env₂, t, τ, hsz, hfv => by
    cases t with
    | bvar _ => simp [evalPreTerm]
    | fvar v => rw [evalPreTerm, evalPreTerm, hfv v (by simp)]
    | const _ _ => simp [evalPreTerm]
    | app r s =>
      simp only [PreTerm.depthSize_app] at hsz
      rw [evalPreTerm, evalPreTerm]
      have ihr := evalPreTerm_congr_env_aux n (M := M) (env₁ := env₁) (env₂ := env₂)
        (t := r) (τ := ((inferClosedType? s).getD .prop).arrow τ) (by omega)
        (fun v hv => hfv v (by rw [PreTerm.fv_app]; exact Finset.mem_union_left _ hv))
      have ihs := evalPreTerm_congr_env_aux n (M := M) (env₁ := env₁) (env₂ := env₂)
        (t := s) (τ := (inferClosedType? s).getD .prop) (by omega)
        (fun v hv => hfv v (by rw [PreTerm.fv_app]; exact Finset.mem_union_right _ hv))
      rw [ihr, ihs]
    | lam σ body =>
      simp only [PreTerm.depthSize_lam] at hsz
      cases τ with
      | var _ => simp [evalPreTerm]
      | former _ _ => simp [evalPreTerm]
      | app τ₁ τ₂ =>
        cases τ₁ with
        | var _ => simp [evalPreTerm]
        | former _ _ => simp [evalPreTerm]
        | app τ₀ σ₁ =>
          cases τ₀ with
          | var _ => simp [evalPreTerm]
          | app _ _ => simp [evalPreTerm]
          | former κ F =>
            cases F with
            | prop => simp [evalPreTerm]
            | bool => simp [evalPreTerm]
            | set => simp [evalPreTerm]
            | user _ _ => simp [evalPreTerm]
            | arr =>
              by_cases h : σ = σ₁
              · subst h
                change evalPreTerm M env₁ (.lam σ body) (σ.arrow τ₂) =
                  evalPreTerm M env₂ (.lam σ body) (σ.arrow τ₂)
                rw [evalPreTerm_lam_arrow, evalPreTerm_lam_arrow]
                funext x
                set z := Cslib.HasFresh.fresh (body.fv.image TermVar.name)
                have hsz' : (body.openRec 0 (.fvar ⟨z, σ⟩)).depthSize ≤ n := by
                  rw [PreTerm.depthSize_openRec_fvar]; omega
                refine evalPreTerm_congr_env_aux n hsz' (fun v hv => ?_)
                by_cases hvz : v = ⟨z, σ⟩
                · subst hvz; simp
                · simp only [updateEnv_ne _ hvz]
                  have hv_body : v ∈ body.fv := by
                    have hsub := PreTerm.fv_openRec_subset body (.fvar ⟨z, σ⟩) 0 hv
                    simp only [PreTerm.fv_fvar, Finset.mem_union, Finset.mem_singleton] at hsub
                    exact hsub.resolve_right hvz
                  exact hfv v (by rw [PreTerm.fv_lam]; exact hv_body)
              · simp [evalPreTerm, h]

/-- Coincidence lemma: `evalPreTerm` depends only on `env` restricted to `t.fv`. -/
theorem evalPreTerm_congr_env {M : HOLModel} {env₁ env₂ : SemEnv M} {t : PreTerm} {τ : PreType}
    (hfv : ∀ v ∈ t.fv, env₁ v = env₂ v) :
    evalPreTerm M env₁ t τ = evalPreTerm M env₂ t τ :=
  evalPreTerm_congr_env_aux t.depthSize (Nat.le_refl _) hfv

private theorem hasTypeRaw_open_any {σ τ' : PreType} {body : PreTerm} {L : Finset ℕ}
    (hσ : HasKind σ .star)
    (hbody : ∀ x ∉ L, HasTypeRaw (body.openRec 0 (.fvar ⟨x, σ⟩)) τ') (z : ℕ) :
    HasTypeRaw (body.openRec 0 (.fvar ⟨z, σ⟩)) τ' := by
  obtain ⟨w, hw⟩ := Cslib.HasFresh.fresh_exists (L ∪ body.fv.image TermVar.name)
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hw
  have hw_not_fv : ⟨w, σ⟩ ∉ body.fv := fun h => hw.2 ⟨w, σ⟩ h rfl
  have hopen_eq : (body.openRec 0 (.fvar ⟨w, σ⟩)).subst ⟨w, σ⟩ (.fvar ⟨z, σ⟩) =
      body.openRec 0 (.fvar ⟨z, σ⟩) := by
    rw [PreTerm.openRec_subst_comm (PreTerm.isLC_fvar ⟨z, σ⟩)]
    simp [PreTerm.subst_of_notMem_fv hw_not_fv]
  rw [← hopen_eq]
  exact HasTypeRaw.subst (hbody w hw.1) (HasTypeRaw.var hσ) (PreTerm.isLC_fvar _)

private theorem evalPreTerm_rename_aux :
    ∀ n : ℕ, ∀ {M : HOLModel} {env : SemEnv M} {t : PreTerm} {τ σ : PreType} {x y : ℕ},
      t.depthSize ≤ n →
      HasTypeRaw t τ →
      HasKind σ .star →
      evalPreTerm M env (t.subst ⟨x, σ⟩ (.fvar ⟨y, σ⟩)) τ =
        evalPreTerm M (updateEnv env ⟨x, σ⟩ (env ⟨y, σ⟩)) t τ
  | 0, _, _, t, _, _, _, _, hsz, _, _ => by cases t <;> simp at hsz
  | n + 1, M, env, t, τ, σ, x, y, hsz, ht, hσ => by
    cases ht with
    | @var w hw =>
      rw [PreTerm.subst_fvar]
      by_cases hwx : w = ⟨x, σ⟩
      · subst hwx; simp [evalPreTerm]
      · simp [evalPreTerm, hwx]
    | const _ => simp [evalPreTerm]
    | @app r₁ r₂ ρ τ' hr₁ hr₂ =>
      simp only [PreTerm.depthSize_app] at hsz
      have hinf₁ : inferClosedType? (r₂.subst ⟨x, σ⟩ (.fvar ⟨y, σ⟩)) = some ρ :=
        inferClosedType?_of_hasTypeRaw
          (HasTypeRaw.subst hr₂ (HasTypeRaw.var hσ) (PreTerm.isLC_fvar _))
      have hinf₂ : inferClosedType? r₂ = some ρ := inferClosedType?_of_hasTypeRaw hr₂
      rw [PreTerm.subst_app, evalPreTerm_app_eq M env hinf₁,
        evalPreTerm_app_eq M (updateEnv env ⟨x, σ⟩ (env ⟨y, σ⟩)) hinf₂,
        evalPreTerm_rename_aux n (by omega) hr₁ hσ,
        evalPreTerm_rename_aux n (by omega) hr₂ hσ]
    | @lam ρ τ' body L hρ hbody =>
      simp only [PreTerm.depthSize_lam] at hsz
      rw [PreTerm.subst_lam, evalPreTerm_lam_arrow, evalPreTerm_lam_arrow]
      funext a
      set z₁ := Cslib.HasFresh.fresh ((body.subst ⟨x, σ⟩ (.fvar ⟨y, σ⟩)).fv.image TermVar.name)
      set z₂ := Cslib.HasFresh.fresh (body.fv.image TermVar.name)
      obtain ⟨u, hu⟩ := Cslib.HasFresh.fresh_exists
        (body.fv.image TermVar.name ∪ {x, y, z₁, z₂})
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
        not_or, not_exists, not_and] at hu
      have hu_body : ⟨u, ρ⟩ ∉ body.fv := fun h => hu.1 ⟨u, ρ⟩ h rfl
      have hux : (⟨u, ρ⟩ : TermVar) ≠ ⟨x, σ⟩ := fun h => hu.2.1 (congrArg TermVar.name h)
      have huy : (⟨u, ρ⟩ : TermVar) ≠ ⟨y, σ⟩ := fun h => hu.2.2.1 (congrArg TermVar.name h)
      have hz₁_not : ⟨z₁, ρ⟩ ∉ (body.subst ⟨x, σ⟩ (.fvar ⟨y, σ⟩)).fv := by
        have h := Cslib.HasFresh.fresh_notMem
          ((body.subst ⟨x, σ⟩ (.fvar ⟨y, σ⟩)).fv.image TermVar.name)
        simp only [Finset.mem_image, not_exists, not_and] at h
        exact fun hmem => h ⟨z₁, ρ⟩ hmem rfl
      have hz₂_not : ⟨z₂, ρ⟩ ∉ body.fv := by
        have h := Cslib.HasFresh.fresh_notMem (body.fv.image TermVar.name)
        simp only [Finset.mem_image, not_exists, not_and] at h
        exact fun hmem => h ⟨z₂, ρ⟩ hmem rfl
      have hu_sub_not : ⟨u, ρ⟩ ∉ (body.subst ⟨x, σ⟩ (.fvar ⟨y, σ⟩)).fv := by
        intro hmem
        have hsub := PreTerm.fv_subst_subset body (.fvar ⟨y, σ⟩) ⟨x, σ⟩ hmem
        simp only [PreTerm.fv_fvar, Finset.mem_union, Finset.mem_erase,
          Finset.mem_singleton] at hsub
        rcases hsub with ⟨_, hb⟩ | hyu
        · exact hu_body hb
        · exact huy hyu
      have hty_u : HasTypeRaw (body.openRec 0 (.fvar ⟨u, ρ⟩)) τ' := hasTypeRaw_open_any hρ hbody u
      have hcomm_u : (body.openRec 0 (.fvar ⟨u, ρ⟩)).subst ⟨x, σ⟩ (.fvar ⟨y, σ⟩) =
          (body.subst ⟨x, σ⟩ (.fvar ⟨y, σ⟩)).openRec 0 (.fvar ⟨u, ρ⟩) := by
        rw [PreTerm.openRec_subst_comm (PreTerm.isLC_fvar ⟨y, σ⟩)]
        simp [hux]
      have hty_sub_u :
          HasTypeRaw ((body.subst ⟨x, σ⟩ (.fvar ⟨y, σ⟩)).openRec 0 (.fvar ⟨u, ρ⟩)) τ' :=
        hcomm_u ▸ HasTypeRaw.subst hty_u (HasTypeRaw.var hσ) (PreTerm.isLC_fvar _)
      have hsz_u : (body.openRec 0 (.fvar ⟨u, ρ⟩)).depthSize ≤ n := by
        rw [PreTerm.depthSize_openRec_fvar]; omega
      have hsz_sub_u :
          ((body.subst ⟨x, σ⟩ (.fvar ⟨y, σ⟩)).openRec 0 (.fvar ⟨u, ρ⟩)).depthSize ≤ n := by
        rw [PreTerm.depthSize_openRec_fvar, PreTerm.depthSize_subst_fvar]; omega
      have hren1 : ((body.subst ⟨x, σ⟩ (.fvar ⟨y, σ⟩)).openRec 0 (.fvar ⟨u, ρ⟩)).subst
          ⟨u, ρ⟩ (.fvar ⟨z₁, ρ⟩) =
          (body.subst ⟨x, σ⟩ (.fvar ⟨y, σ⟩)).openRec 0 (.fvar ⟨z₁, ρ⟩) := by
        rw [PreTerm.openRec_subst_comm (PreTerm.isLC_fvar ⟨z₁, ρ⟩)]
        simp [PreTerm.subst_of_notMem_fv hu_sub_not]
      have hren2 : (body.openRec 0 (.fvar ⟨u, ρ⟩)).subst ⟨u, ρ⟩ (.fvar ⟨z₂, ρ⟩) =
          body.openRec 0 (.fvar ⟨z₂, ρ⟩) := by
        rw [PreTerm.openRec_subst_comm (PreTerm.isLC_fvar ⟨z₂, ρ⟩)]
        simp [PreTerm.subst_of_notMem_fv hu_body]
      calc
        evalPreTerm M (updateEnv env ⟨z₁, ρ⟩ a)
            ((body.subst ⟨x, σ⟩ (.fvar ⟨y, σ⟩)).openRec 0 (.fvar ⟨z₁, ρ⟩)) τ'
          = evalPreTerm M (updateEnv (updateEnv env ⟨z₁, ρ⟩ a) ⟨u, ρ⟩ a)
              ((body.subst ⟨x, σ⟩ (.fvar ⟨y, σ⟩)).openRec 0 (.fvar ⟨u, ρ⟩)) τ' := by
              rw [← hren1, evalPreTerm_rename_aux n hsz_sub_u hty_sub_u hρ, updateEnv_self]
        _ = evalPreTerm M (updateEnv env ⟨u, ρ⟩ a)
              ((body.subst ⟨x, σ⟩ (.fvar ⟨y, σ⟩)).openRec 0 (.fvar ⟨u, ρ⟩)) τ' := by
              refine evalPreTerm_congr_env (fun v hv => ?_)
              by_cases hvu : v = ⟨u, ρ⟩
              · subst hvu; simp
              · simp only [updateEnv_ne _ hvu]
                have hv_sub : v ∈ (body.subst ⟨x, σ⟩ (.fvar ⟨y, σ⟩)).fv := by
                  have hsub := PreTerm.fv_openRec_subset _ (.fvar ⟨u, ρ⟩) 0 hv
                  simp only [PreTerm.fv_fvar, Finset.mem_union, Finset.mem_singleton] at hsub
                  exact hsub.resolve_right hvu
                have hvz₁ : v ≠ ⟨z₁, ρ⟩ := fun heq => hz₁_not (heq ▸ hv_sub)
                simp [hvz₁]
        _ = evalPreTerm M (updateEnv (updateEnv env ⟨u, ρ⟩ a) ⟨x, σ⟩ (env ⟨y, σ⟩))
              (body.openRec 0 (.fvar ⟨u, ρ⟩)) τ' := by
              rw [← hcomm_u, evalPreTerm_rename_aux n hsz_u hty_u hσ, updateEnv_ne _ huy.symm]
        _ = evalPreTerm M
              (updateEnv (updateEnv (updateEnv env ⟨x, σ⟩ (env ⟨y, σ⟩)) ⟨z₂, ρ⟩ a) ⟨u, ρ⟩ a)
              (body.openRec 0 (.fvar ⟨u, ρ⟩)) τ' := by
              refine evalPreTerm_congr_env (fun v hv => ?_)
              by_cases hvu : v = ⟨u, ρ⟩
              · subst hvu; simp [hux]
              · simp only [updateEnv_ne _ hvu]
                have hv_body : v ∈ body.fv := by
                  have hsub := PreTerm.fv_openRec_subset body (.fvar ⟨u, ρ⟩) 0 hv
                  simp only [PreTerm.fv_fvar, Finset.mem_union, Finset.mem_singleton] at hsub
                  exact hsub.resolve_right hvu
                have hvz₂ : v ≠ ⟨z₂, ρ⟩ := fun heq => hz₂_not (heq ▸ hv_body)
                by_cases hvx : v = ⟨x, σ⟩
                · subst hvx; simp [hvz₂]
                · simp [hvu, hvx, hvz₂]
        _ = evalPreTerm M (updateEnv (updateEnv env ⟨x, σ⟩ (env ⟨y, σ⟩)) ⟨z₂, ρ⟩ a)
              (body.openRec 0 (.fvar ⟨z₂, ρ⟩)) τ' := by
              rw [← hren2, evalPreTerm_rename_aux n hsz_u hty_u hρ, updateEnv_self]

/-- Opening with any fresh variable yields the same denotation as opening with the canonical
fresh variable. -/
theorem evalPreTerm_open_alpha {M : HOLModel} {env : SemEnv M} {σ τ' : PreType} {body : PreTerm}
    {L : Finset ℕ} (hσ : HasKind σ .star)
    (hbody : ∀ x ∉ L, HasTypeRaw (body.openRec 0 (.fvar ⟨x, σ⟩)) τ')
    {z₁ z₂ : ℕ} (hz₁ : ⟨z₁, σ⟩ ∉ body.fv) (hz₂ : ⟨z₂, σ⟩ ∉ body.fv)
    (a : (interpTy M.tyVal σ).carrier) :
    evalPreTerm M (updateEnv env ⟨z₁, σ⟩ a) (body.openRec 0 (.fvar ⟨z₁, σ⟩)) τ' =
      evalPreTerm M (updateEnv env ⟨z₂, σ⟩ a) (body.openRec 0 (.fvar ⟨z₂, σ⟩)) τ' := by
  have hty₁ : HasTypeRaw (body.openRec 0 (.fvar ⟨z₁, σ⟩)) τ' := hasTypeRaw_open_any hσ hbody z₁
  have hren : (body.openRec 0 (.fvar ⟨z₁, σ⟩)).subst ⟨z₁, σ⟩ (.fvar ⟨z₂, σ⟩) =
      body.openRec 0 (.fvar ⟨z₂, σ⟩) := by
    rw [PreTerm.openRec_subst_comm (PreTerm.isLC_fvar ⟨z₂, σ⟩)]
    simp [PreTerm.subst_of_notMem_fv hz₁]
  rw [← hren, evalPreTerm_rename_aux _ (Nat.le_refl _) hty₁ hσ, updateEnv_self]
  refine evalPreTerm_congr_env (fun v hv => ?_)
  by_cases hvz₁ : v = ⟨z₁, σ⟩
  · subst hvz₁; simp
  · simp only [updateEnv_ne _ hvz₁]
    have hv_body : v ∈ body.fv := by
      have hsub := PreTerm.fv_openRec_subset body (.fvar ⟨z₁, σ⟩) 0 hv
      simp only [PreTerm.fv_fvar, Finset.mem_union, Finset.mem_singleton] at hsub
      exact hsub.resolve_right hvz₁
    have hvz₂ : v ≠ ⟨z₂, σ⟩ := fun heq => hz₂ (heq ▸ hv_body)
    simp [hvz₂]

private theorem evalPreTerm_subst_aux :
    ∀ n : ℕ, ∀ {M : HOLModel} {env : SemEnv M} {t s : PreTerm} {τ : PreType} {v : TermVar},
      t.depthSize ≤ n →
      HasTypeRaw t τ →
      HasTypeRaw s v.ty →
      s.IsLC →
      evalPreTerm M env (t.subst v s) τ =
        evalPreTerm M (updateEnv env v (evalPreTerm M env s v.ty)) t τ
  | 0, _, _, t, _, _, _, hsz, _, _, _ => by cases t <;> simp at hsz
  | n + 1, M, env, t, s, τ, v, hsz, ht, hs, hslc => by
    cases ht with
    | @var w hw =>
      rw [PreTerm.subst_fvar]
      by_cases hwv : w = v
      · subst hwv; simp [evalPreTerm]
      · simp [evalPreTerm, hwv]
    | const _ => simp [evalPreTerm]
    | @app r₁ r₂ σ τ' hr₁ hr₂ =>
      simp only [PreTerm.depthSize_app] at hsz
      have hinf₁ : inferClosedType? (r₂.subst v s) = some σ :=
        inferClosedType?_of_hasTypeRaw (HasTypeRaw.subst hr₂ hs hslc)
      have hinf₂ : inferClosedType? r₂ = some σ := inferClosedType?_of_hasTypeRaw hr₂
      rw [PreTerm.subst_app, evalPreTerm_app_eq M env hinf₁,
        evalPreTerm_app_eq M (updateEnv env v (evalPreTerm M env s v.ty)) hinf₂,
        evalPreTerm_subst_aux n (by omega) hr₁ hs hslc,
        evalPreTerm_subst_aux n (by omega) hr₂ hs hslc]
    | @lam σ τ' body L hσ hbody =>
      simp only [PreTerm.depthSize_lam] at hsz
      rw [PreTerm.subst_lam, evalPreTerm_lam_arrow, evalPreTerm_lam_arrow]
      funext a
      set z₁ := Cslib.HasFresh.fresh ((body.subst v s).fv.image TermVar.name)
      set z₂ := Cslib.HasFresh.fresh (body.fv.image TermVar.name)
      obtain ⟨w, hw⟩ := Cslib.HasFresh.fresh_exists
        (L ∪ body.fv.image TermVar.name ∪ s.fv.image TermVar.name ∪ {v.name})
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, not_or, not_exists,
        not_and] at hw
      have hw_body : ⟨w, σ⟩ ∉ body.fv := fun h => hw.1.1.2 ⟨w, σ⟩ h rfl
      have hw_s : ⟨w, σ⟩ ∉ s.fv := fun h => hw.1.2 ⟨w, σ⟩ h rfl
      have hwv : (⟨w, σ⟩ : TermVar) ≠ v := fun h => hw.2 (congrArg TermVar.name h)
      have hz₁_not : ⟨z₁, σ⟩ ∉ (body.subst v s).fv := by
        have h := Cslib.HasFresh.fresh_notMem ((body.subst v s).fv.image TermVar.name)
        simp only [Finset.mem_image, not_exists, not_and] at h
        exact fun hmem => h ⟨z₁, σ⟩ hmem rfl
      have hz₂_not : ⟨z₂, σ⟩ ∉ body.fv := by
        have h := Cslib.HasFresh.fresh_notMem (body.fv.image TermVar.name)
        simp only [Finset.mem_image, not_exists, not_and] at h
        exact fun hmem => h ⟨z₂, σ⟩ hmem rfl
      have hw_sub_not : ⟨w, σ⟩ ∉ (body.subst v s).fv := by
        intro hmem
        have hsub := PreTerm.fv_subst_subset body s v hmem
        simp only [Finset.mem_union, Finset.mem_erase] at hsub
        rcases hsub with ⟨_, hb⟩ | hs'
        · exact hw_body hb
        · exact hw_s hs'
      have hbody_sub : ∀ x ∉ L ∪ {v.name},
          HasTypeRaw ((body.subst v s).openRec 0 (.fvar ⟨x, σ⟩)) τ' := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
        have hne : (⟨x, σ⟩ : TermVar) ≠ v := fun h => hx.2 (congrArg TermVar.name h)
        have hcomm : (body.openRec 0 (.fvar ⟨x, σ⟩)).subst v s =
            (body.subst v s).openRec 0 (.fvar ⟨x, σ⟩) := by
          rw [PreTerm.openRec_subst_comm hslc]; simp [hne]
        rw [← hcomm]
        exact HasTypeRaw.subst (hbody x hx.1) hs hslc
      rw [evalPreTerm_open_alpha hσ hbody_sub hz₁_not hw_sub_not a,
        evalPreTerm_open_alpha hσ hbody hz₂_not hw_body a]
      have hcomm : (body.openRec 0 (.fvar ⟨w, σ⟩)).subst v s =
          (body.subst v s).openRec 0 (.fvar ⟨w, σ⟩) := by
        rw [PreTerm.openRec_subst_comm hslc]; simp [hwv]
      have hsz_w : (body.openRec 0 (.fvar ⟨w, σ⟩)).depthSize ≤ n := by
        rw [PreTerm.depthSize_openRec_fvar]; omega
      rw [← hcomm, evalPreTerm_subst_aux n hsz_w (hbody w hw.1.1.1) hs hslc]
      have hs_eq : evalPreTerm M (updateEnv env ⟨w, σ⟩ a) s v.ty = evalPreTerm M env s v.ty :=
        evalPreTerm_congr_env (fun z hz =>
          updateEnv_ne env (fun (heq : z = ⟨w, σ⟩) => hw_s (heq ▸ hz)) a)
      rw [hs_eq]
      refine evalPreTerm_congr_env (fun z _ => ?_)
      by_cases hzv : z = v
      · subst hzv; simp [hwv.symm]
      · by_cases hzw : z = ⟨w, σ⟩
        · subst hzw; simp [hzv]
        · simp [hzv, hzw]

private theorem castSem_evalPreTerm_eq {M : HOLModel} {env : SemEnv M} {t : PreTerm}
    {σ₁ σ₂ : PreType} {A : SemType} (hσ : σ₁ = σ₂) (hA : A = interpTy M.tyVal σ₁)
    (x : A.carrier) :
    (evalPreTerm M env t σ₁ = castSem hA x) ↔
      (evalPreTerm M env t σ₂ = castSem (hσ ▸ hA) x) := by
  subst hσ; rfl

private theorem evalPreTerm_typeSubst_aux :
    ∀ n : ℕ, ∀ {M : HOLModel} {env : SemEnv M} {t : PreTerm} {τ τ' : PreType} {β : ℕ},
      t.depthSize ≤ n →
      HasTypeRaw t τ →
      (hτ' : HasKind τ' .star) →
      (hτ : HasKind τ .star) →
      evalPreTerm M env (t.typeSubst β τ') (τ.subst β τ') =
        castSem (interpTy_subst_pullback M (β := β) hτ hτ').symm
          (evalPreTerm (M.pullback β τ' hτ') (pullbackEnv env β τ' hτ') t τ)
  | 0, _, _, t, _, _, _, hsz, _, _, _ => by cases t <;> simp at hsz
  | n + 1, M, env, t, τ, τ', β, hsz, ht, hτ', hτ => by
    cases ht with
    | @var v hv =>
      rw [PreTerm.typeSubst_fvar, evalPreTerm, evalPreTerm]
      simp only [dite_true, castSem_rfl, TermVar.typeSubst_ty]
      rw [pullbackEnv_of_hasKind env hτ' hv, castSem_trans]
    | @const c _ hσ =>
      rw [PreTerm.typeSubst_const, evalPreTerm, evalPreTerm]
      simp only [dite_true, castSem_rfl]
      rw [pullback_constVal M c hσ hτ', castSem_symm_cancel]
    | @app r s σ _ hr hs =>
      simp only [PreTerm.depthSize_app] at hsz
      have hσ : HasKind σ .star := hs.implies_kinding
      have hsr : HasKind (σ.arrow τ) .star := HasKind.arrow hσ hτ
      have hinf₁ : inferClosedType? (s.typeSubst β τ') = some (σ.subst β τ') :=
        inferClosedType?_of_hasTypeRaw (hs.typeSubst hτ')
      have hinf₂ : inferClosedType? s = some σ := inferClosedType?_of_hasTypeRaw hs
      rw [PreTerm.typeSubst_app, evalPreTerm_app_eq M env hinf₁,
        evalPreTerm_app_eq (M.pullback β τ' hτ') (pullbackEnv env β τ' hτ') hinf₂]
      have ihr := evalPreTerm_typeSubst_aux n (M := M) (env := env) (β := β) (by omega) hr hτ' hsr
      have ihs := evalPreTerm_typeSubst_aux n (M := M) (env := env) (β := β) (by omega) hs hτ' hσ
      rw [castSem_evalPreTerm_eq (PreType.subst_arrow σ τ β τ')] at ihr
      rw [ihr, ihs]
      have hsub_σ := interpTy_subst_pullback M (β := β) hσ hτ'
      have hsub_τ := interpTy_subst_pullback M (β := β) hτ hτ'
      exact castSem_interpTy_arrow _ hsub_σ.symm hsub_τ.symm _ _
    | @lam σ τ₁ body L hσ hbody =>
      simp only [PreTerm.depthSize_lam] at hsz
      have hτ₁ : HasKind τ₁ .star := (HasKind.arrow_inv hτ).2.2
      have hsub_σ := interpTy_subst_pullback M (β := β) hσ hτ'
      have hsub_τ₁ := interpTy_subst_pullback M (β := β) hτ₁ hτ'
      rw [PreTerm.typeSubst_lam,
        castSem_evalPreTerm_eq (PreType.subst_arrow σ τ₁ β τ')]
      funext a
      rw [castSem_interpTy_arrow_apply _ hsub_σ.symm hsub_τ₁.symm,
        evalPreTerm_lam_arrow, evalPreTerm_lam_arrow]
      dsimp only
      set z₁ := Cslib.HasFresh.fresh ((body.typeSubst β τ').fv.image TermVar.name)
      set z₂ := Cslib.HasFresh.fresh (body.fv.image TermVar.name)
      obtain ⟨w, hw⟩ := Cslib.HasFresh.fresh_exists
        (L ∪ body.fv.image TermVar.name ∪ (body.typeSubst β τ').fv.image TermVar.name)
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hw
      have hwL : w ∉ L := hw.1.1
      have hw_body : ⟨w, σ⟩ ∉ body.fv := fun h => hw.1.2 ⟨w, σ⟩ h rfl
      have hw_sub : ⟨w, σ.subst β τ'⟩ ∉ (body.typeSubst β τ').fv := fun h =>
        hw.2 ⟨w, σ.subst β τ'⟩ h rfl
      have hz₁_not : ⟨z₁, σ.subst β τ'⟩ ∉ (body.typeSubst β τ').fv := by
        have h := Cslib.HasFresh.fresh_notMem ((body.typeSubst β τ').fv.image TermVar.name)
        simp only [Finset.mem_image, not_exists, not_and] at h
        exact fun hmem => h ⟨z₁, σ.subst β τ'⟩ hmem rfl
      have hz₂_not : ⟨z₂, σ⟩ ∉ body.fv := by
        have h := Cslib.HasFresh.fresh_notMem (body.fv.image TermVar.name)
        simp only [Finset.mem_image, not_exists, not_and] at h
        exact fun hmem => h ⟨z₂, σ⟩ hmem rfl
      have hbody_sub : ∀ x ∉ L,
          HasTypeRaw ((body.typeSubst β τ').openRec 0 (.fvar ⟨x, σ.subst β τ'⟩))
            (τ₁.subst β τ') := by
        intro x hx
        have hcomm := PreTerm.openRec_typeSubst_comm body (.fvar ⟨x, σ⟩) 0 β τ'
        have hvar : (PreTerm.fvar ⟨x, σ⟩).typeSubst β τ' = .fvar ⟨x, σ.subst β τ'⟩ := by
          rw [PreTerm.typeSubst_fvar]; exact congrArg PreTerm.fvar (by ext <;> simp)
        rw [hvar] at hcomm
        rw [← hcomm]
        exact (hbody x hx).typeSubst hτ'
      rw [evalPreTerm_open_alpha (HasKind.subst hσ hτ') hbody_sub hz₁_not hw_sub a,
        evalPreTerm_open_alpha hσ hbody hz₂_not hw_body (castSem hsub_σ a)]
      have hcomm : (body.openRec 0 (.fvar ⟨w, σ⟩)).typeSubst β τ' =
          (body.typeSubst β τ').openRec 0 (.fvar ⟨w, σ.subst β τ'⟩) := by
        have hc := PreTerm.openRec_typeSubst_comm body (.fvar ⟨w, σ⟩) 0 β τ'
        have hvar : (PreTerm.fvar ⟨w, σ⟩).typeSubst β τ' = .fvar ⟨w, σ.subst β τ'⟩ := by
          rw [PreTerm.typeSubst_fvar]; exact congrArg PreTerm.fvar (by ext <;> simp)
        rwa [hvar] at hc
      have hsz_w : (body.openRec 0 (.fvar ⟨w, σ⟩)).depthSize ≤ n := by
        rw [PreTerm.depthSize_openRec_fvar]; omega
      rw [← hcomm, evalPreTerm_typeSubst_aux n hsz_w (hbody w hwL) hτ' hτ₁]
      congr 1
      refine evalPreTerm_congr_env (fun v hv => ?_)
      by_cases hvw : v = ⟨w, σ⟩
      · subst hvw
        have hvsub : (TermVar.mk w σ).typeSubst β τ' = ⟨w, σ.subst β τ'⟩ := by
          ext <;> simp
        rw [updateEnv_self, pullbackEnv_of_hasKind _ hτ' hσ]
        have hupd : updateEnv env ⟨w, σ.subst β τ'⟩ a ((TermVar.mk w σ).typeSubst β τ') =
            castSem (congrArg (interpTy M.tyVal) (TermVar.typeSubst_ty ⟨w, σ⟩ β τ').symm) a := by
          simp [updateEnv, hvsub]
        rw [hupd, castSem_trans]
      · have hv_body : v ∈ body.fv := by
          have hsub := PreTerm.fv_openRec_subset body (.fvar ⟨w, σ⟩) 0 hv
          simp only [PreTerm.fv_fvar, Finset.mem_union, Finset.mem_singleton] at hsub
          exact hsub.resolve_right hvw
        have hv_ne_name : v.name ≠ w := fun heq => hw.1.2 v hv_body heq
        have hv_sub_ne : v.typeSubst β τ' ≠ ⟨w, σ.subst β τ'⟩ := fun heq =>
          hv_ne_name (by simpa using congrArg TermVar.name heq)
        simp only [updateEnv_ne _ hvw, pullbackEnv, updateEnv_ne _ hv_sub_ne]

/-- Denotational semantics of a `Term` at expected pre-type `τ` in `M`. -/
def evalTerm (M : HOLModel) (env : SemEnv M) (r : Term) (τ : PreType) :
    (interpTy M.tyVal τ).carrier :=
  evalPreTerm M env r.raw τ

/-- Semantic truth of a formula `φ` (evaluated at `Prop`). -/
def evalFormula (M : HOLModel) (env : SemEnv M) (φ : Term) : Prop :=
  evalTerm M env φ PreType.prop

/-! ### Semantic equations for `evalTerm` and `evalFormula` -/

theorem evalTerm_congr_env {M : HOLModel} {env₁ env₂ : SemEnv M} {r : Term} {τ : PreType}
    (hfv : ∀ v ∈ r.fv, env₁ v = env₂ v) :
    evalTerm M env₁ r τ = evalTerm M env₂ r τ :=
  evalPreTerm_congr_env (fun v hv => hfv v (by rwa [← Term.raw_fv]))

theorem evalFormula_congr_env {M : HOLModel} {env₁ env₂ : SemEnv M} {φ : Term}
    (hfv : ∀ v ∈ φ.fv, env₁ v = env₂ v) :
    evalFormula M env₁ φ = evalFormula M env₂ φ :=
  evalTerm_congr_env hfv

theorem evalTerm_var (M : HOLModel) (env : SemEnv M) (x : ℕ) (τ : PreType) :
    evalTerm M env (Term.var x τ) τ = env ⟨x, τ⟩ := by
  simp [evalTerm, Term.raw_var, evalPreTerm]

theorem evalTerm_const (M : HOLModel) (env : SemEnv M) (c : ConstName) (τ : PreType) :
    evalTerm M env (Term.const c τ) τ = M.constVal c τ := by
  simp [evalTerm, Term.raw_const, evalPreTerm]

theorem evalTerm_app (M : HOLModel) (env : SemEnv M) {r s : Term} {σ τ : PreType}
    (hs : HasType s σ) :
    evalTerm M env (Term.app r s) τ = (evalTerm M env r (σ.arrow τ)) (evalTerm M env s σ) := by
  rw [evalTerm, Term.raw_app, evalPreTerm_app_eq M env (inferClosedType?_of_hasTypeRaw hs)]
  rfl

theorem evalFormula_app (M : HOLModel) (env : SemEnv M) {r s : Term} {σ : PreType}
    (hs : HasType s σ) :
    evalFormula M env (Term.app r s) = (evalTerm M env r (σ.arrow .prop)) (evalTerm M env s σ) :=
  evalTerm_app M env hs

theorem evalTerm_lam (M : HOLModel) (env : SemEnv M) {x : ℕ} {σ τ' : PreType} {r : Term}
    (hr : HasType r τ') (hσ : HasKind σ .star) :
    evalTerm M env (Term.lam x σ r) (σ.arrow τ') =
      fun a => evalTerm M (updateEnv env ⟨x, σ⟩ a) r τ' := by
  rw [evalTerm, Term.raw_lam, evalPreTerm_lam_arrow]
  funext a
  set z := Cslib.HasFresh.fresh ((r.raw.closeRec 0 ⟨x, σ⟩).fv.image TermVar.name)
  have hz_not : ⟨z, σ⟩ ∉ (r.raw.closeRec 0 ⟨x, σ⟩).fv := by
    have h := Cslib.HasFresh.fresh_notMem ((r.raw.closeRec 0 ⟨x, σ⟩).fv.image TermVar.name)
    simp only [Finset.mem_image, not_exists, not_and] at h
    exact fun hmem => h ⟨z, σ⟩ hmem rfl
  have hx_not : ⟨x, σ⟩ ∉ (r.raw.closeRec 0 ⟨x, σ⟩).fv := by
    rw [PreTerm.fv_closeRec]
    exact Finset.notMem_erase _ _
  have hbody : ∀ w ∉ (∅ : Finset ℕ),
      HasTypeRaw ((r.raw.closeRec 0 ⟨x, σ⟩).openRec 0 (.fvar ⟨w, σ⟩)) τ' := by
    intro w _
    rw [r.openRec_closeRec_eq_subst]
    exact HasTypeRaw.subst hr (HasTypeRaw.var hσ) (PreTerm.isLC_fvar _)
  rw [evalPreTerm_open_alpha hσ hbody hz_not hx_not a]
  rw [r.openRec_closeRec_eq_subst, PreTerm.subst_id]
  rfl

theorem evalTerm_subst (M : HOLModel) (env : SemEnv M) {r s : Term} {τ σ : PreType} {x : ℕ}
    (hr : HasType r τ) (hs : HasType s σ) :
    evalTerm M env (r.subst ⟨x, σ⟩ s) τ =
      evalTerm M (updateEnv env ⟨x, σ⟩ (evalTerm M env s σ)) r τ := by
  rw [evalTerm, Term.raw_subst]
  exact evalPreTerm_subst_aux (v := ⟨x, σ⟩) r.raw.depthSize (Nat.le_refl _) hr hs s.lc

theorem evalFormula_subst (M : HOLModel) (env : SemEnv M) {φ s : Term} {σ : PreType} {x : ℕ}
    (hφ : HasType φ .prop) (hs : HasType s σ) :
    evalFormula M env (φ.subst ⟨x, σ⟩ s) =
      evalFormula M (updateEnv env ⟨x, σ⟩ (evalTerm M env s σ)) φ :=
  evalTerm_subst M env hφ hs

theorem evalFormula_typeSubst (M : HOLModel) (env : SemEnv M) {φ : Term} {τ' : PreType} {β : ℕ}
    (hφ : HasType φ .prop) (hτ' : HasKind τ' .star) :
    evalFormula M env (φ.typeSubst β τ') =
      evalFormula (M.pullback β τ' hτ') (pullbackEnv env β τ' hτ') φ := by
  have h := evalPreTerm_typeSubst_aux φ.raw.depthSize (Nat.le_refl _) (M := M) (env := env)
    (β := β) hφ hτ' HasKind.prop
  rw [castSem_evalPreTerm_eq (PreType.subst_prop β τ')] at h
  rw [evalFormula, evalTerm, Term.raw_typeSubst, evalFormula, evalTerm]
  exact h

theorem evalFormula_top (M : HOLModel) (env : SemEnv M) : evalFormula M env Term.top = True := by
  change evalTerm M env (Term.const .top .prop) .prop = True
  rw [evalTerm_const, M.top_eq]

theorem evalFormula_bot (M : HOLModel) (env : SemEnv M) : evalFormula M env Term.bot = False := by
  change evalTerm M env (Term.const .bot .prop) .prop = False
  rw [evalTerm_const, M.bot_eq]

theorem evalFormula_not (M : HOLModel) (env : SemEnv M) {φ : Term} (hφ : HasType φ .prop) :
    evalFormula M env φ.not = ¬ evalFormula M env φ := by
  change evalTerm M env (Term.app (Term.const .not (PreType.prop.arrow .prop)) φ) .prop = _
  rw [evalTerm_app M env hφ, evalTerm_const, M.not_eq]
  rfl

theorem evalFormula_and (M : HOLModel) (env : SemEnv M) {φ ψ : Term}
    (hφ : HasType φ .prop) (hψ : HasType ψ .prop) :
    evalFormula M env (φ.and ψ) = (evalFormula M env φ ∧ evalFormula M env ψ) := by
  change evalTerm M env
    (Term.app (Term.app (Term.const .and (PreType.prop.arrow (PreType.prop.arrow .prop))) φ) ψ)
    .prop = _
  rw [evalTerm_app M env hψ, evalTerm_app M env hφ, evalTerm_const, M.and_eq]
  rfl

theorem evalFormula_or (M : HOLModel) (env : SemEnv M) {φ ψ : Term}
    (hφ : HasType φ .prop) (hψ : HasType ψ .prop) :
    evalFormula M env (φ.or ψ) = (evalFormula M env φ ∨ evalFormula M env ψ) := by
  change evalTerm M env
    (Term.app (Term.app (Term.const .or (PreType.prop.arrow (PreType.prop.arrow .prop))) φ) ψ)
    .prop = _
  rw [evalTerm_app M env hψ, evalTerm_app M env hφ, evalTerm_const, M.or_eq]
  rfl

theorem evalFormula_imp (M : HOLModel) (env : SemEnv M) {φ ψ : Term}
    (hφ : HasType φ .prop) (hψ : HasType ψ .prop) :
    evalFormula M env (φ.imp ψ) = (evalFormula M env φ → evalFormula M env ψ) := by
  change evalTerm M env
    (Term.app (Term.app (Term.const .imp (PreType.prop.arrow (PreType.prop.arrow .prop))) φ) ψ)
    .prop = _
  rw [evalTerm_app M env hψ, evalTerm_app M env hφ, evalTerm_const, M.imp_eq]
  rfl

theorem evalFormula_eq (M : HOLModel) (env : SemEnv M) {τ : PreType} {r s : Term}
    (hr : HasType r τ) (hs : HasType s τ) :
    evalFormula M env (Term.eq τ r s) = (evalTerm M env r τ = evalTerm M env s τ) := by
  change evalTerm M env
    (Term.app (Term.app (Term.const .eq (τ.arrow (τ.arrow .prop))) r) s) .prop = _
  rw [evalTerm_app M env hs, evalTerm_app M env hr, evalTerm_const, M.eq_eq τ hr.implies_kinding]

theorem evalFormula_iff (M : HOLModel) (env : SemEnv M) {φ ψ : Term}
    (hφ : HasType φ .prop) (hψ : HasType ψ .prop) :
    evalFormula M env (φ.iff ψ) = (evalFormula M env φ = evalFormula M env ψ) :=
  evalFormula_eq M env hφ hψ

theorem evalFormula_all (M : HOLModel) (env : SemEnv M) {x : ℕ} {τ : PreType} {φ : Term}
    (hφ : HasType φ .prop) (hτ : HasKind τ .star) :
    evalFormula M env (Term.all x τ φ) =
      ∀ a : (interpTy M.tyVal τ).carrier, evalFormula M (updateEnv env ⟨x, τ⟩ a) φ := by
  change evalTerm M env
    (Term.app (Term.const .all ((τ.arrow .prop).arrow .prop)) (Term.lam x τ φ)) .prop = _
  rw [evalTerm_app M env (HasType.lam hφ hτ), evalTerm_const, M.all_eq τ hτ,
    evalTerm_lam M env hφ hτ]
  rfl

theorem evalFormula_ex (M : HOLModel) (env : SemEnv M) {x : ℕ} {τ : PreType} {φ : Term}
    (hφ : HasType φ .prop) (hτ : HasKind τ .star) :
    evalFormula M env (Term.ex x τ φ) =
      ∃ a : (interpTy M.tyVal τ).carrier, evalFormula M (updateEnv env ⟨x, τ⟩ a) φ := by
  change evalTerm M env
    (Term.app (Term.const .ex ((τ.arrow .prop).arrow .prop)) (Term.lam x τ φ)) .prop = _
  rw [evalTerm_app M env (HasType.lam hφ hτ), evalTerm_const, M.ex_eq τ hτ,
    evalTerm_lam M env hφ hτ]
  rfl

theorem evalTerm_btrue (M : HOLModel) (env : SemEnv M) :
    evalTerm M env Term.btrue .bool = true := by
  change evalTerm M env (Term.const .btrue .bool) .bool = true
  rw [evalTerm_const, M.btrue_eq]

theorem evalTerm_bfalse (M : HOLModel) (env : SemEnv M) :
    evalTerm M env Term.bfalse .bool = false := by
  change evalTerm M env (Term.const .bfalse .bool) .bool = false
  rw [evalTerm_const, M.bfalse_eq]

theorem evalTerm_ite (M : HOLModel) (env : SemEnv M) {τ : PreType} {b t f : Term}
    (hb : HasType b .bool) (ht : HasType t τ) (hf : HasType f τ) :
    evalTerm M env (Term.ite τ b t f) τ =
      cond (evalTerm M env b .bool) (evalTerm M env t τ) (evalTerm M env f τ) := by
  change evalTerm M env
    (Term.app (Term.app (Term.app
      (Term.const .ite (PreType.bool.arrow (τ.arrow (τ.arrow τ)))) b) t) f) τ = _
  rw [evalTerm_app M env hf, evalTerm_app M env ht, evalTerm_app M env hb,
    evalTerm_const, M.ite_eq τ ht.implies_kinding]

theorem evalFormula_choiceFormula (M : HOLModel) (env : SemEnv M)
    {x y f : ℕ} {τ₁ τ₂ : PreType} {P : Term} (hP : HasType P (τ₁.arrow (τ₂.arrow .prop))) :
    evalFormula M env (choiceFormula x y f τ₁ τ₂ P) =
      ((∀ a : (interpTy M.tyVal τ₁).carrier,
          evalFormula M (updateEnv env ⟨x, τ₁⟩ a)
            (Term.ex y τ₂ (Term.app (Term.app P (Term.var x τ₁)) (Term.var y τ₂)))) →
        ∃ g : (interpTy M.tyVal (τ₁.arrow τ₂)).carrier,
          evalFormula M (updateEnv env ⟨f, τ₁.arrow τ₂⟩ g)
            (Term.all x τ₁ (Term.app (Term.app P (Term.var x τ₁))
              (Term.app (Term.var f (τ₁.arrow τ₂)) (Term.var x τ₁))))) := by
  have hkP := hP.implies_kinding
  have hτ₁ : HasKind τ₁ .star := (HasKind.arrow_inv hkP).2.1
  have hτ₂ : HasKind τ₂ .star := (HasKind.arrow_inv (HasKind.arrow_inv hkP).2.2).2.1
  have hτ₁₂ : HasKind (τ₁.arrow τ₂) .star := HasKind.arrow hτ₁ hτ₂
  have hPxy : HasType (Term.app (Term.app P (Term.var x τ₁)) (Term.var y τ₂)) .prop :=
    HasType.app (HasType.app hP (HasType.var hτ₁)) (HasType.var hτ₂)
  have hPxfx : HasType
      (Term.app (Term.app P (Term.var x τ₁))
        (Term.app (Term.var f (τ₁.arrow τ₂)) (Term.var x τ₁))) .prop :=
    HasType.app (HasType.app hP (HasType.var hτ₁))
      (HasType.app (HasType.var hτ₁₂) (HasType.var hτ₁))
  change evalFormula M env
    (Term.imp (Term.all x τ₁ (Term.ex y τ₂ (Term.app (Term.app P (Term.var x τ₁)) (Term.var y τ₂))))
      (Term.ex f (τ₁.arrow τ₂) (Term.all x τ₁
        (Term.app (Term.app P (Term.var x τ₁))
          (Term.app (Term.var f (τ₁.arrow τ₂)) (Term.var x τ₁)))))) = _
  rw [evalFormula_imp M env (HasType.all (HasType.ex hPxy hτ₂) hτ₁)
      (HasType.ex (HasType.all hPxfx hτ₁) hτ₁₂),
    evalFormula_all M env (HasType.ex hPxy hτ₂) hτ₁,
    evalFormula_ex M env (HasType.all hPxfx hτ₁) hτ₁₂]

end Papers.arxiv_2302_10137

end
