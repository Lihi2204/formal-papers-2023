module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin E. Bidlingmaier, "An Evaluation
   Algorithm for Datalog with Equality", arXiv:2302.05792, https://arxiv.org/abs/2302.05792.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic
public import Papers.arxiv_2302_05792.Defs

/-!
# Application 2: STLC Type Inference in PHL / RHL

Formalization of Section 4.2 (`main.tex:624-711`) from Martin E. Bidlingmaier,
*An Evaluation Algorithm for Datalog with Equality* (`arXiv:2302.05792`), bridging directly to
`Cslib.LambdaCalculus.LocallyNameless.Stlc.{Ty,Typing}`:

* Exact RHL encoding of the PHL type-inference theory (`main.tex:656-696`), both in its literal
  `main.tex:665` form and in its repaired form.
* Counterexample theorem `literal_line665_collapses_fun_types` (with non-vacuity witness
  `literal_line665_nonvacuous`): the literal `main.tex:665` typo
  `σ = Dom(κ) ∧ τ = Dom(κ) ⟹ κ = Fun(σ, τ)` forces `σ = τ` for every function type `Fun(σ, τ)`,
  contradicting `main.tex:654`.
* Full analysis of the repaired theory (`σ = Dom(κ) ∧ τ = Cod(κ) ⟹ κ = Fun(σ, τ)`): domain/codomain
  characterization, `Fun` injectivity, joined-injectivity clash detection via `⊥()`, unique
  constructor entries when `¬ ⊥()`, application typing axioms, Step 3 recursive type-tree extraction
  `extractTy` into `Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty`, soundness with respect to
  `Stlc.Typing`, principality (`extractTy_principal`), the worked `x y` example (`main.tex:654`),
  and the occurs-check impossibility theorem for self-application `x x` (`main.tex:706-709`).

## Main definitions

* `Papers.arxiv_2302_05792.tyInfSig`, `typeInferTheoryLiteral665`, `typeInferTheory`:
  STLC type-inference RHL signature and theories.
* `Papers.arxiv_2302_05792.AppExpr`, `funChild`, `extractTy`, `substTy`: application-variable
  STLC fragments and recursive type-tree extraction into `Stlc.Ty`.
* `Papers.arxiv_2302_05792.xyInput`, `xyModel`, `selfAppModel`: worked `x y` and self-application
  `x x` models.

## Main results

* `literal_line665_collapses_fun_types`, `literal_line665_nonvacuous`,
  `typeInferTheory_admits_distinct_fun_types`.
* `dom_cod_defined_iff_fun`, `fun_injective`, `bot_inhabited_of_fun_eq_list`,
  `typeInfer_unique_ctor_of_not_bot`, `app_axioms_imply_fun_typing`, `tmTy_exists_unique`.
* `extractTy_typing_sound`, `extractTy_principal`, `xyModel_stronglyFree`, `xy_example_typing`.
* `stlc_ty_ne_arrow_left`, `self_app_cycle_no_finite_stlc_type`.
-/

public section

namespace Papers.arxiv_2302_05792

open Cslib.LambdaCalculus.LocallyNameless
open Cslib.LambdaCalculus.LocallyNameless.Stlc

/-- Sorts for the PHL/RHL type inference theory (`main.tex:657`): terms (`Tm`) and types (`Ty`). -/
inductive TyInfSort : Type
  /-- Sort of program terms (`Tm`). -/
  | tm
  /-- Sort of types (`Ty`). -/
  | ty
  deriving DecidableEq

/-- Relations for the flattened PHL/RHL type inference theory (`main.tex:658-694`). -/
inductive TyInfRel : Type
  /-- Graph of `Fun : Ty × Ty → Ty`: `(σ, τ, κ)` means `κ = Fun(σ, τ)`. -/
  | funTy
  /-- Graph of `List : Ty → Ty`: `(α, κ)` means `κ = List(α)`. -/
  | listTy
  /-- Graph of `Dom : Ty → Ty`: `(κ, σ)` means `Dom(κ) = σ`. -/
  | dom
  /-- Graph of `Cod : Ty → Ty`: `(κ, τ)` means `Cod(κ) = τ`. -/
  | cod
  /-- Graph of `ListElem : Ty → Ty`: inverse projection for `List` (`main.tex:660`). -/
  | listElem
  /-- Graph of `TmTy : Tm → Ty`: `(t, τ)` means `TmTy(t) = τ`. -/
  | tmTy
  /-- Graph of `App : Tm × Tm → Tm`: `(t₀, t₁, t₂)` means `t₂ = App(t₀, t₁)`. -/
  | app
  /-- Nullary error predicate `⊥()` detecting joined-injectivity clashes (`main.tex:670`). -/
  | bot
  deriving DecidableEq

/-- RHL signature for STLC type inference (`main.tex:657-694`). -/
abbrev tyInfSig : RHLSignature.{0, 0} where
  Sorts := TyInfSort
  Rels := TyInfRel
  arity
    | .funTy => [.ty, .ty, .ty]
    | .listTy => [.ty, .ty]
    | .dom => [.ty, .ty]
    | .cod => [.ty, .ty]
    | .listElem => [.ty, .ty]
    | .tmTy => [.tm, .ty]
    | .app => [.tm, .tm, .tm]
    | .bot => []

/-- Tuple constructor for `Fun(σ, τ, κ)`. -/
@[expose]
def funTuple {M : RHLStructure.{0, 0, 0} tyInfSig}
    (σ τ κ : M.carrier .ty) : Tuple tyInfSig M.carrier .funTy :=
  fun i ↦ match i with | ⟨0, _⟩ => σ | ⟨1, _⟩ => τ | ⟨2, _⟩ => κ

/-- Tuple constructor for `List(α, κ)`. -/
@[expose]
def listTuple {M : RHLStructure.{0, 0, 0} tyInfSig}
    (α κ : M.carrier .ty) : Tuple tyInfSig M.carrier .listTy :=
  fun i ↦ match i with | ⟨0, _⟩ => α | ⟨1, _⟩ => κ

/-- Tuple constructor for `Dom(κ, σ)`. -/
@[expose]
def domTuple {M : RHLStructure.{0, 0, 0} tyInfSig}
    (κ σ : M.carrier .ty) : Tuple tyInfSig M.carrier .dom :=
  fun i ↦ match i with | ⟨0, _⟩ => κ | ⟨1, _⟩ => σ

/-- Tuple constructor for `Cod(κ, τ)`. -/
@[expose]
def codTuple {M : RHLStructure.{0, 0, 0} tyInfSig}
    (κ τ : M.carrier .ty) : Tuple tyInfSig M.carrier .cod :=
  fun i ↦ match i with | ⟨0, _⟩ => κ | ⟨1, _⟩ => τ

/-- Tuple constructor for `ListElem(κ, α)`. -/
@[expose]
def listElemTuple {M : RHLStructure.{0, 0, 0} tyInfSig}
    (κ α : M.carrier .ty) : Tuple tyInfSig M.carrier .listElem :=
  fun i ↦ match i with | ⟨0, _⟩ => κ | ⟨1, _⟩ => α

/-- Tuple constructor for `TmTy(t, τ)`. -/
@[expose]
def tmTyTuple {M : RHLStructure.{0, 0, 0} tyInfSig}
    (t : M.carrier .tm) (τ : M.carrier .ty) : Tuple tyInfSig M.carrier .tmTy :=
  fun i ↦ match i with | ⟨0, _⟩ => t | ⟨1, _⟩ => τ

/-- Tuple constructor for `App(t₀, t₁, t₂)`. -/
@[expose]
def appTuple {M : RHLStructure.{0, 0, 0} tyInfSig}
    (t₀ t₁ t₂ : M.carrier .tm) : Tuple tyInfSig M.carrier .app :=
  fun i ↦ match i with | ⟨0, _⟩ => t₀ | ⟨1, _⟩ => t₁ | ⟨2, _⟩ => t₂

/-- Unique nullary tuple for `⊥()`. -/
@[expose]
def botTuple {M : RHLStructure.{0, 0, 0} tyInfSig} : Tuple tyInfSig M.carrier .bot :=
  fun i ↦ Fin.elim0 i

/-- Functionality of `Fun`: `Fun(σ, τ, κ₁) ∧ Fun(σ, τ, κ₂) ⟹ κ₁ = κ₂`. -/
abbrev tyInfFunFunc : RHLSequent tyInfSig where
  nPrem := 4
  premSort _ := .ty
  premise :=
    [.rel .funTy (fun i ↦ match i.1 with
        | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl),
     .rel .funTy (fun i ↦ match i.1 with
        | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion := [.eq (.inl ⟨2, by decide⟩) (.inl ⟨3, by decide⟩) rfl]

/-- Functionality of `List`: `List(α, κ₁) ∧ List(α, κ₂) ⟹ κ₁ = κ₂`. -/
abbrev tyInfListFunc : RHLSequent tyInfSig where
  nPrem := 3
  premSort _ := .ty
  premise :=
    [.rel .listTy (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl),
     .rel .listTy (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion := [.eq (.inl ⟨1, by decide⟩) (.inl ⟨2, by decide⟩) rfl]

/-- Functionality of `Dom`: `Dom(κ, σ₁) ∧ Dom(κ, σ₂) ⟹ σ₁ = σ₂`. -/
abbrev tyInfDomFunc : RHLSequent tyInfSig where
  nPrem := 3
  premSort _ := .ty
  premise :=
    [.rel .dom (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl),
     .rel .dom (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion := [.eq (.inl ⟨1, by decide⟩) (.inl ⟨2, by decide⟩) rfl]

/-- Functionality of `Cod`: `Cod(κ, τ₁) ∧ Cod(κ, τ₂) ⟹ τ₁ = τ₂`. -/
abbrev tyInfCodFunc : RHLSequent tyInfSig where
  nPrem := 3
  premSort _ := .ty
  premise :=
    [.rel .cod (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl),
     .rel .cod (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion := [.eq (.inl ⟨1, by decide⟩) (.inl ⟨2, by decide⟩) rfl]

/-- Functionality of `ListElem`: `ListElem(κ, α₁) ∧ ListElem(κ, α₂) ⟹ α₁ = α₂`. -/
abbrev tyInfListElemFunc : RHLSequent tyInfSig where
  nPrem := 3
  premSort _ := .ty
  premise :=
    [.rel .listElem (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl),
     .rel .listElem (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion := [.eq (.inl ⟨1, by decide⟩) (.inl ⟨2, by decide⟩) rfl]

/-- Functionality of `TmTy`: `TmTy(t, τ₁) ∧ TmTy(t, τ₂) ⟹ τ₁ = τ₂`. -/
abbrev tyInfTmTyFunc : RHLSequent tyInfSig where
  nPrem := 3
  premSort i := if i.1 = 0 then .tm else .ty
  premise :=
    [.rel .tmTy (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl),
     .rel .tmTy (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion := [.eq (.inl ⟨1, by decide⟩) (.inl ⟨2, by decide⟩) rfl]

/-- Functionality of `App`: `App(t₀, t₁, r₁) ∧ App(t₀, t₁, r₂) ⟹ r₁ = r₂`. -/
abbrev tyInfAppFunc : RHLSequent tyInfSig where
  nPrem := 4
  premSort _ := .tm
  premise :=
    [.rel .app (fun i ↦ match i.1 with
        | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl),
     .rel .app (fun i ↦ match i.1 with
        | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion := [.eq (.inl ⟨2, by decide⟩) (.inl ⟨3, by decide⟩) rfl]

/-- `Dom(κ)↓ ⟹ Cod(κ)↓` (`main.tex:663`). -/
abbrev tyInfDomImpliesCod : RHLSequent tyInfSig where
  nPrem := 2
  premSort _ := .ty
  premise :=
    [.rel .dom (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 1
  extSort _ := .ty
  conclusion :=
    [.rel .cod (fun i ↦ if i.1 = 0 then .inl ⟨0, by decide⟩ else .inr ⟨0, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]

/-- `Cod(κ)↓ ⟹ Dom(κ)↓` (`main.tex:663`). -/
abbrev tyInfCodImpliesDom : RHLSequent tyInfSig where
  nPrem := 2
  premSort _ := .ty
  premise :=
    [.rel .cod (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 1
  extSort _ := .ty
  conclusion :=
    [.rel .dom (fun i ↦ if i.1 = 0 then .inl ⟨0, by decide⟩ else .inr ⟨0, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]

/-- Literal `main.tex:665` sequent (contains a typo in the paper):
`σ = Dom(κ) ∧ τ = Dom(κ) ⟹ κ = Fun(σ, τ)` (repeats `Dom` instead of `Cod`). -/
abbrev tyInfInvLiteral665 : RHLSequent tyInfSig where
  nPrem := 3
  premSort _ := .ty
  premise :=
    [.rel .dom (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl),
     .rel .dom (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion :=
    [.rel .funTy (fun i ↦ match i.1 with
        | 0 => .inl ⟨1, by decide⟩ | 1 => .inl ⟨2, by decide⟩ | _ => .inl ⟨0, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl)]

/-- Repaired inverse sequent for `Fun` (`main.tex:665` repaired):
`σ = Dom(κ) ∧ τ = Cod(κ) ⟹ κ = Fun(σ, τ)`. -/
abbrev tyInfInvRepaired : RHLSequent tyInfSig where
  nPrem := 3
  premSort _ := .ty
  premise :=
    [.rel .dom (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl),
     .rel .cod (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion :=
    [.rel .funTy (fun i ↦ match i.1 with
        | 0 => .inl ⟨1, by decide⟩ | 1 => .inl ⟨2, by decide⟩ | _ => .inl ⟨0, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl)]

/-- `κ = Fun(σ, τ) ⟹ Dom(κ) = σ ∧ Cod(κ) = τ` (`main.tex:666`). -/
abbrev tyInfFunImpliesDomCod : RHLSequent tyInfSig where
  nPrem := 3
  premSort _ := .ty
  premise :=
    [.rel .funTy (fun i ↦ match i.1 with
        | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion :=
    [.rel .dom (fun i ↦ if i.1 = 0 then .inl ⟨2, by decide⟩ else .inl ⟨0, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl),
     .rel .cod (fun i ↦ if i.1 = 0 then .inl ⟨2, by decide⟩ else .inl ⟨1, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]

/-- Inverse axiom `κ = List(α) ⟹ ListElem(κ) = α` (`main.tex:660`). -/
abbrev tyInfListImpliesElem : RHLSequent tyInfSig where
  nPrem := 2
  premSort _ := .ty
  premise :=
    [.rel .listTy (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion :=
    [.rel .listElem (fun i ↦ if i.1 = 0 then .inl ⟨1, by decide⟩ else .inl ⟨0, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]

/-- Inverse axiom `α = ListElem(κ) ⟹ κ = List(α)` (`main.tex:660`). -/
abbrev tyInfElemImpliesList : RHLSequent tyInfSig where
  nPrem := 2
  premSort _ := .ty
  premise :=
    [.rel .listElem (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion :=
    [.rel .listTy (fun i ↦ if i.1 = 0 then .inl ⟨1, by decide⟩ else .inl ⟨0, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]

/-- Joined-injectivity clash rule `Fun(σ, τ) ≡ List(α) ⟹ ⊥()` (`main.tex:672`). -/
abbrev tyInfFunListDisjoint : RHLSequent tyInfSig where
  nPrem := 4
  premSort _ := .ty
  premise :=
    [.rel .funTy (fun i ↦ match i.1 with
        | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨3, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl),
     .rel .listTy (fun i ↦ if i.1 = 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion := [.rel .bot Fin.elim0 (fun i ↦ Fin.elim0 i)]

/-- Totality of `TmTy`: `t : Tm ⟹ TmTy(t)↓` (`main.tex:678`). -/
abbrev tyInfTmTyTotal : RHLSequent tyInfSig where
  nPrem := 1
  premSort _ := .tm
  premise := [.sort ⟨0, by decide⟩]
  nExt := 1
  extSort _ := .ty
  conclusion :=
    [.rel .tmTy (fun i ↦ if i.1 = 0 then .inl ⟨0, by decide⟩ else .inr ⟨0, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]

/-- Application axiom 1 (`main.tex:685`):
`App(t₀, t₁, t₂) ∧ TmTy(t₀, κ) ∧ Fun(σ, τ, κ) ⟹ TmTy(t₁, σ)`. -/
abbrev tyInfAppAx1 : RHLSequent tyInfSig where
  nPrem := 6
  premSort i := if i.1 < 3 then .tm else .ty
  premise :=
    [.rel .app (fun i ↦ match i.1 with
        | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl),
     .rel .tmTy (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl),
     .rel .funTy (fun i ↦ match i.1 with
        | 0 => ⟨4, by decide⟩ | 1 => ⟨5, by decide⟩ | _ => ⟨3, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion :=
    [.rel .tmTy (fun i ↦ if i.1 = 0 then .inl ⟨1, by decide⟩ else .inl ⟨4, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]

/-- Application axiom 2 (`main.tex:688`):
`App(t₀, t₁, t₂) ∧ TmTy(t₁, σ) ⟹ ∃ κ, TmTy(t₀, κ) ∧ Dom(κ, σ)`. -/
abbrev tyInfAppAx2 : RHLSequent tyInfSig where
  nPrem := 4
  premSort i := if i.1 < 3 then .tm else .ty
  premise :=
    [.rel .app (fun i ↦ match i.1 with
        | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl),
     .rel .tmTy (fun i ↦ if i.1 = 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 1
  extSort _ := .ty
  conclusion :=
    [.rel .tmTy (fun i ↦ if i.1 = 0 then .inl ⟨0, by decide⟩ else .inr ⟨0, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl),
     .rel .dom (fun i ↦ if i.1 = 0 then .inr ⟨0, by decide⟩ else .inl ⟨3, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]

/-- Application axiom 3 (`main.tex:690`):
`App(t₀, t₁, t₂) ∧ TmTy(t₀, κ) ∧ Fun(σ, τ, κ) ⟹ TmTy(t₂, τ)`. -/
abbrev tyInfAppAx3 : RHLSequent tyInfSig where
  nPrem := 6
  premSort i := if i.1 < 3 then .tm else .ty
  premise :=
    [.rel .app (fun i ↦ match i.1 with
        | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl),
     .rel .tmTy (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl),
     .rel .funTy (fun i ↦ match i.1 with
        | 0 => ⟨4, by decide⟩ | 1 => ⟨5, by decide⟩ | _ => ⟨3, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion :=
    [.rel .tmTy (fun i ↦ if i.1 = 0 then .inl ⟨2, by decide⟩ else .inl ⟨5, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]

/-- Application axiom 4 (`main.tex:693`):
`App(t₀, t₁, t₂) ∧ TmTy(t₂, τ) ⟹ ∃ κ, TmTy(t₀, κ) ∧ Cod(κ, τ)`. -/
abbrev tyInfAppAx4 : RHLSequent tyInfSig where
  nPrem := 4
  premSort i := if i.1 < 3 then .tm else .ty
  premise :=
    [.rel .app (fun i ↦ match i.1 with
        | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl),
     .rel .tmTy (fun i ↦ if i.1 = 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 1
  extSort _ := .ty
  conclusion :=
    [.rel .tmTy (fun i ↦ if i.1 = 0 then .inl ⟨0, by decide⟩ else .inr ⟨0, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl),
     .rel .cod (fun i ↦ if i.1 = 0 then .inr ⟨0, by decide⟩ else .inl ⟨3, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]

/-- The literal `main.tex:662-694` type-inference RHL theory (with the unedited typo on
`main.tex:665`: `σ = Dom(κ) ∧ τ = Dom(κ) ⟹ κ = Fun(σ, τ)`). -/
abbrev typeInferTheoryLiteral665 : List (RHLSequent tyInfSig) :=
  [tyInfFunFunc, tyInfListFunc, tyInfDomFunc, tyInfCodFunc, tyInfListElemFunc,
   tyInfTmTyFunc, tyInfAppFunc, tyInfDomImpliesCod, tyInfCodImpliesDom,
   tyInfInvLiteral665, tyInfFunImpliesDomCod, tyInfListImpliesElem, tyInfElemImpliesList,
   tyInfFunListDisjoint, tyInfTmTyTotal, tyInfAppAx1, tyInfAppAx2, tyInfAppAx3, tyInfAppAx4]

/-- The repaired STLC type-inference RHL theory (`main.tex:662-694`, with `main.tex:665` repaired
to `σ = Dom(κ) ∧ τ = Cod(κ) ⟹ κ = Fun(σ, τ)`). -/
abbrev typeInferTheory : List (RHLSequent tyInfSig) :=
  [tyInfFunFunc, tyInfListFunc, tyInfDomFunc, tyInfCodFunc, tyInfListElemFunc,
   tyInfTmTyFunc, tyInfAppFunc, tyInfDomImpliesCod, tyInfCodImpliesDom,
   tyInfInvRepaired, tyInfFunImpliesDomCod, tyInfListImpliesElem, tyInfElemImpliesList,
   tyInfFunListDisjoint, tyInfTmTyTotal, tyInfAppAx1, tyInfAppAx2, tyInfAppAx3, tyInfAppAx4]

/-! #### Semantic characterizations of the type-inference axioms -/

private theorem satisfiesFormula_pair_iff {α : Type*} {varSort : α → tyInfSig.Sorts}
    (M : RHLStructure.{0, 0, 0} tyInfSig) (ρ : ∀ v : α, M.carrier (varSort v))
    (a₁ a₂ : RHLAtom tyInfSig varSort) :
    SatisfiesFormula M ρ [a₁, a₂] ↔ SatisfiesAtom M ρ a₁ ∧ SatisfiesAtom M ρ a₂ := by
  rw [satisfiesFormula_cons, satisfiesFormula_cons]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, satisfiesFormula_nil M ρ⟩⟩

private theorem tyInfArity_getElem_eq {r : TyInfRel} (hr : tyInfSig.arity r = [.ty, .ty])
    (i : Fin (tyInfSig.arity r).length) : TyInfSort.ty = (tyInfSig.arity r)[i] := by
  cases r <;> first
    | exact absurd hr (by decide)
    | (rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)

private theorem satisfies_tyBinFunc_iff (M : RHLStructure.{0, 0, 0} tyInfSig)
    (r : TyInfRel) (hr : tyInfSig.arity r = [.ty, .ty])
    (mkTup : M.carrier .ty → M.carrier .ty → Tuple tyInfSig M.carrier r)
    (hmk : ∀ x y i, mkTup x y i =
      castSort (tyInfArity_getElem_eq hr i) (if i.1 = 0 then x else y)) :
    SatisfiesSequent M {
      nPrem := 3
      nExt := 0
      premSort := fun _ ↦ .ty
      extSort := Fin.elim0
      premise := [
        .rel r (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
          (tyInfArity_getElem_eq hr),
        .rel r (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
          (tyInfArity_getElem_eq hr)]
      conclusion := [.eq (.inl ⟨1, by decide⟩) (.inl ⟨2, by decide⟩) rfl] } ↔
      ∀ x y₁ y₂, mkTup x y₁ ∈ M.interp r → mkTup x y₂ ∈ M.interp r → y₁ = y₂ := by
  rw [satisfiesSequent_iff]
  constructor
  · intro h x y₁ y₂ hp1 hp2
    let ρ : Fin 3 → M.carrier .ty := fun i ↦ match i.1 with | 0 => x | 1 => y₁ | _ => y₂
    obtain ⟨_, hconc⟩ := h ρ ((satisfiesFormula_pair_iff M ρ _ _).mpr ⟨by
      rw [satisfiesAtom_rel]; convert hp1 using 1; funext i; rw [hmk]
      by_cases hi : i.1 = 0 <;> simp [hi, ρ], by
      rw [satisfiesAtom_rel]; convert hp2 using 1; funext i; rw [hmk]
      by_cases hi : i.1 = 0 <;> simp [hi, ρ]⟩)
    exact (satisfiesAtom_eq _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hconc _ List.mem_cons_self)
  · intro h ρ hprem
    dsimp only at ρ
    obtain ⟨hp1, hp2⟩ := (satisfiesFormula_pair_iff M ρ _ _).mp hprem
    rw [satisfiesAtom_rel] at hp1 hp2
    refine ⟨fun w ↦ Fin.elim0 w, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    refine (satisfiesAtom_eq _ _ _ _ _).mpr (h (ρ ⟨0, by simp⟩) (ρ ⟨1, by simp⟩)
      (ρ ⟨2, by simp⟩) ?_ ?_)
    · convert hp1 using 1; funext i; rw [hmk]; by_cases hi : i.1 = 0 <;> simp [hi]
    · convert hp2 using 1; funext i; rw [hmk]; by_cases hi : i.1 = 0 <;> simp [hi]

private theorem satisfies_tyBinToFun_iff (M : RHLStructure.{0, 0, 0} tyInfSig)
    (r₂ : TyInfRel) (hr₂ : tyInfSig.arity r₂ = [.ty, .ty])
    (mkTup₂ : M.carrier .ty → M.carrier .ty → Tuple tyInfSig M.carrier r₂)
    (hmk : ∀ x y i, mkTup₂ x y i =
      castSort (tyInfArity_getElem_eq hr₂ i) (if i.1 = 0 then x else y)) :
    SatisfiesSequent M {
      nPrem := 3
      nExt := 0
      premSort := fun _ ↦ .ty
      extSort := Fin.elim0
      premise := [
        .rel .dom (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
          (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl),
        .rel r₂ (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
          (tyInfArity_getElem_eq hr₂)]
      conclusion := [
        .rel .funTy (fun i ↦ match i.1 with
            | 0 => .inl ⟨1, by decide⟩ | 1 => .inl ⟨2, by decide⟩ | _ => .inl ⟨0, by decide⟩)
          (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl)] } ↔
      ∀ κ σ τ, domTuple κ σ ∈ M.interp .dom → mkTup₂ κ τ ∈ M.interp r₂ →
        funTuple σ τ κ ∈ M.interp .funTy := by
  rw [satisfiesSequent_iff]
  constructor
  · intro h κ σ τ hp1 hp2
    let ρ : Fin 3 → M.carrier .ty := fun i ↦ match i.1 with | 0 => κ | 1 => σ | _ => τ
    obtain ⟨_, hconc⟩ := h ρ ((satisfiesFormula_pair_iff M ρ _ _).mpr ⟨by
      rw [satisfiesAtom_rel]; convert hp1 using 1; funext i; rcases i with ⟨k, hk⟩
      match k with | 0 => rfl | 1 => rfl, by
      rw [satisfiesAtom_rel]; convert hp2 using 1; funext i; rw [hmk]
      by_cases hi : i.1 = 0 <;> simp [hi, ρ]⟩)
    have hf := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hconc _ List.mem_cons_self)
    convert hf using 1; funext i; rcases i with ⟨k, hk⟩
    match k with | 0 => rfl | 1 => rfl | 2 => rfl
  · intro h ρ hprem
    dsimp only at ρ
    obtain ⟨hp1, hp2⟩ := (satisfiesFormula_pair_iff M ρ _ _).mp hprem
    rw [satisfiesAtom_rel] at hp1 hp2
    have hf := h (ρ ⟨0, by simp⟩) (ρ ⟨1, by simp⟩) (ρ ⟨2, by simp⟩)
      (by convert hp1 using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)
      (by convert hp2 using 1; funext i; rw [hmk]; by_cases hi : i.1 = 0 <;> simp [hi])
    refine ⟨fun w ↦ Fin.elim0 w, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    rw [satisfiesAtom_rel]; convert hf using 1
    funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl

private theorem satisfies_domFunc_iff (M : RHLStructure.{0, 0, 0} tyInfSig) :
    SatisfiesSequent M tyInfDomFunc ↔
      ∀ κ σ₁ σ₂, domTuple κ σ₁ ∈ M.interp .dom → domTuple κ σ₂ ∈ M.interp .dom → σ₁ = σ₂ :=
  satisfies_tyBinFunc_iff M .dom rfl domTuple (fun _ _ i ↦ by
    rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)

private theorem satisfies_codFunc_iff (M : RHLStructure.{0, 0, 0} tyInfSig) :
    SatisfiesSequent M tyInfCodFunc ↔
      ∀ κ τ₁ τ₂, codTuple κ τ₁ ∈ M.interp .cod → codTuple κ τ₂ ∈ M.interp .cod → τ₁ = τ₂ :=
  satisfies_tyBinFunc_iff M .cod rfl codTuple (fun _ _ i ↦ by
    rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)

private theorem satisfies_listElemFunc_iff (M : RHLStructure.{0, 0, 0} tyInfSig) :
    SatisfiesSequent M tyInfListElemFunc ↔
      ∀ κ α₁ α₂, listElemTuple κ α₁ ∈ M.interp .listElem →
        listElemTuple κ α₂ ∈ M.interp .listElem → α₁ = α₂ :=
  satisfies_tyBinFunc_iff M .listElem rfl listElemTuple (fun _ _ i ↦ by
    rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)

private theorem satisfies_tmTyFunc_iff (M : RHLStructure.{0, 0, 0} tyInfSig) :
    SatisfiesSequent M tyInfTmTyFunc ↔
      ∀ t τ₁ τ₂, tmTyTuple t τ₁ ∈ M.interp .tmTy → tmTyTuple t τ₂ ∈ M.interp .tmTy → τ₁ = τ₂ := by
  rw [satisfiesSequent_iff]
  constructor
  · intro h t τ₁ τ₂ h1 h2
    let ρ : (v : Fin 3) → M.carrier (tyInfTmTyFunc.premSort v) := fun v ↦
      match v with | ⟨0, _⟩ => t | ⟨1, _⟩ => τ₁ | ⟨2, _⟩ => τ₂
    have hprem : SatisfiesFormula M ρ tyInfTmTyFunc.premise :=
      (satisfiesFormula_pair_iff M ρ _ _).mpr ⟨by
        rw [satisfiesAtom_rel]; convert h1 using 1
        funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl, by
        rw [satisfiesAtom_rel]; convert h2 using 1
        funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl⟩
    obtain ⟨_, hconc⟩ := h ρ hprem
    exact (satisfiesAtom_eq _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hconc _ List.mem_cons_self)
  · intro h ρ hprem
    obtain ⟨h1, h2⟩ := (satisfiesFormula_pair_iff M ρ _ _).mp hprem
    rw [satisfiesAtom_rel] at h1 h2
    refine ⟨fun w ↦ Fin.elim0 w, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    exact (satisfiesAtom_eq _ _ _ _ _).mpr (h (ρ ⟨0, by decide⟩) (ρ ⟨1, by decide⟩)
      (ρ ⟨2, by decide⟩)
      (by convert h1 using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)
      (by convert h2 using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl))

private theorem satisfies_funImpliesDomCod_iff (M : RHLStructure.{0, 0, 0} tyInfSig) :
    SatisfiesSequent M tyInfFunImpliesDomCod ↔
      ∀ σ τ κ, funTuple σ τ κ ∈ M.interp .funTy →
        domTuple κ σ ∈ M.interp .dom ∧ codTuple κ τ ∈ M.interp .cod := by
  rw [satisfiesSequent_iff]
  constructor
  · intro h σ τ κ hf
    let ρ : Fin 3 → M.carrier .ty := fun i ↦ match i.1 with | 0 => σ | 1 => τ | _ => κ
    have hprem : SatisfiesFormula M ρ tyInfFunImpliesDomCod.premise := by
      rw [satisfiesFormula_iff]; intro a ha; rcases List.mem_singleton.mp ha with rfl
      rw [satisfiesAtom_rel]; convert hf using 1
      funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl
    obtain ⟨_, hconc⟩ := h ρ hprem
    obtain ⟨hd, hc⟩ := (satisfiesFormula_pair_iff M _ _ _).mp hconc
    rw [satisfiesAtom_rel] at hd hc
    refine ⟨?_, ?_⟩
    · convert hd using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
    · convert hc using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
  · intro h ρ hprem
    have hf := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self)
    obtain ⟨hd, hc⟩ := h (ρ ⟨0, by decide⟩) (ρ ⟨1, by decide⟩) (ρ ⟨2, by decide⟩)
      (by convert hf using 1; funext i; rcases i with ⟨k, hk⟩
          match k with | 0 => rfl | 1 => rfl | 2 => rfl)
    refine ⟨fun w ↦ Fin.elim0 w, (satisfiesFormula_pair_iff M _ _ _).mpr ⟨?_, ?_⟩⟩
    · rw [satisfiesAtom_rel]; convert hd using 1
      funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
    · rw [satisfiesAtom_rel]; convert hc using 1
      funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl

private theorem satisfies_invLiteral665_iff (M : RHLStructure.{0, 0, 0} tyInfSig) :
    SatisfiesSequent M tyInfInvLiteral665 ↔
      ∀ κ σ τ, domTuple κ σ ∈ M.interp .dom → domTuple κ τ ∈ M.interp .dom →
        funTuple σ τ κ ∈ M.interp .funTy :=
  satisfies_tyBinToFun_iff M .dom rfl domTuple (fun _ _ i ↦ by
    rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)

private theorem satisfies_invRepaired_iff (M : RHLStructure.{0, 0, 0} tyInfSig) :
    SatisfiesSequent M tyInfInvRepaired ↔
      ∀ κ σ τ, domTuple κ σ ∈ M.interp .dom → codTuple κ τ ∈ M.interp .cod →
        funTuple σ τ κ ∈ M.interp .funTy :=
  satisfies_tyBinToFun_iff M .cod rfl codTuple (fun _ _ i ↦ by
    rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)

/-- Counterexample / collapse theorem for the literal `main.tex:665` typo:
in every model of `typeInferTheoryLiteral665` (where `main.tex:665` reads
`σ = Dom(κ) ∧ τ = Dom(κ) ⟹ κ = Fun(σ, τ)` instead of `τ = Cod(κ)`), every function type
`Fun(σ, τ, κ)` is forced to satisfy `σ = τ` — contradicting the worked example `T₀ = Fun(T₁, T₂)`
with distinct `T₁ ≠ T₂` at `main.tex:654`. -/
theorem literal_line665_collapses_fun_types (M : RHLStructure.{0, 0, 0} tyInfSig)
    (hM : SatisfiesTheory M typeInferTheoryLiteral665) (σ τ κ : M.carrier .ty)
    (hfun : funTuple σ τ κ ∈ M.interp .funTy) : σ = τ := by
  have hM' := (satisfiesTheory_iff _ _).mp hM
  have hCodFunc := (satisfies_codFunc_iff M).mp
    (hM' tyInfCodFunc (by simp [typeInferTheoryLiteral665]))
  have hInv := (satisfies_invLiteral665_iff M).mp
    (hM' tyInfInvLiteral665 (by simp [typeInferTheoryLiteral665]))
  have hFunDC := (satisfies_funImpliesDomCod_iff M).mp
    (hM' tyInfFunImpliesDomCod (by simp [typeInferTheoryLiteral665]))
  obtain ⟨hdom, hcod_τ⟩ := hFunDC σ τ κ hfun
  have hfun_σσ : funTuple σ σ κ ∈ M.interp .funTy := hInv κ σ σ hdom hdom
  have hcod_σ : codTuple κ σ ∈ M.interp .cod := (hFunDC σ σ κ hfun_σσ).2
  exact hCodFunc κ σ τ hcod_σ hcod_τ

/-- Non-vacuity of `literal_line665_collapses_fun_types`: `typeInferTheoryLiteral665` admits a
concrete inhabited model with a function type and `¬ ⊥()` (so the collapse theorem is not
vacuous). -/
theorem literal_line665_nonvacuous :
    ∃ (M : RHLStructure.{0, 0, 0} tyInfSig) (σ τ κ : M.carrier .ty),
      SatisfiesTheory M typeInferTheoryLiteral665 ∧
      funTuple σ τ κ ∈ M.interp .funTy ∧ botTuple ∉ M.interp .bot := by
  let M : RHLStructure.{0, 0, 0} tyInfSig :=
    { carrier := fun _ ↦ Bool
      interp
        | .funTy => { t | t ⟨0, by decide⟩ = true ∧ t ⟨1, by decide⟩ = true ∧
            t ⟨2, by decide⟩ = true }
        | .dom => { t | t ⟨0, by decide⟩ = true ∧ t ⟨1, by decide⟩ = true }
        | .cod => { t | t ⟨0, by decide⟩ = true ∧ t ⟨1, by decide⟩ = true }
        | .tmTy => { t | t ⟨1, by decide⟩ = true }
        | _ => ∅ }
  refine ⟨M, true, true, true, (satisfiesTheory_iff _ _).mpr ?_, ⟨rfl, rfl, rfl⟩, id⟩
  intro seq hseq
  rw [satisfiesSequent_iff]
  intro ρ hprem
  simp only [typeInferTheoryLiteral665, List.mem_cons, List.not_mem_nil, or_false] at hseq
  rcases hseq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 := ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self)
    have h2 := ((satisfiesFormula_iff _ _ _).mp hprem _
      (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [satisfiesAtom_rel] at h1 h2
    exact ⟨fun w ↦ Fin.elim0 w, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ by
      rcases List.mem_singleton.mp ha with rfl
      exact (satisfiesAtom_eq _ _ _ _ _).mpr (h1.2.2.trans h2.2.2.symm)⟩
  · exact False.elim ((satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self))
  · have h1 := ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self)
    have h2 := ((satisfiesFormula_iff _ _ _).mp hprem _
      (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [satisfiesAtom_rel] at h1 h2
    exact ⟨fun w ↦ Fin.elim0 w, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ by
      rcases List.mem_singleton.mp ha with rfl
      exact (satisfiesAtom_eq _ _ _ _ _).mpr (h1.2.trans h2.2.symm)⟩
  · have h1 := ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self)
    have h2 := ((satisfiesFormula_iff _ _ _).mp hprem _
      (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [satisfiesAtom_rel] at h1 h2
    exact ⟨fun w ↦ Fin.elim0 w, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ by
      rcases List.mem_singleton.mp ha with rfl
      exact (satisfiesAtom_eq _ _ _ _ _).mpr (h1.2.trans h2.2.symm)⟩
  · exact False.elim ((satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self))
  · have h1 := ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self)
    have h2 := ((satisfiesFormula_iff _ _ _).mp hprem _
      (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [satisfiesAtom_rel] at h1 h2
    exact ⟨fun w ↦ Fin.elim0 w, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ by
      rcases List.mem_singleton.mp ha with rfl
      exact (satisfiesAtom_eq _ _ _ _ _).mpr (h1.trans h2.symm)⟩
  · exact False.elim ((satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self))
  · have h1 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self)
    exact ⟨fun _ ↦ true, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ by
      rcases List.mem_singleton.mp ha with rfl; rw [satisfiesAtom_rel]; exact ⟨h1.1, rfl⟩⟩
  · have h1 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self)
    exact ⟨fun _ ↦ true, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ by
      rcases List.mem_singleton.mp ha with rfl; rw [satisfiesAtom_rel]; exact ⟨h1.1, rfl⟩⟩
  · have h1 := ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self)
    have h2 := ((satisfiesFormula_iff _ _ _).mp hprem _
      (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [satisfiesAtom_rel] at h1 h2
    exact ⟨fun w ↦ Fin.elim0 w, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ by
      rcases List.mem_singleton.mp ha with rfl
      rw [satisfiesAtom_rel]; exact ⟨h1.2, h2.2, h1.1⟩⟩
  · have h1 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self)
    exact ⟨fun w ↦ Fin.elim0 w, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ by
      simp only [tyInfFunImpliesDomCod, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> (rw [satisfiesAtom_rel]; refine ⟨h1.2.2, ?_⟩)
      · exact h1.1
      · exact h1.2.1⟩
  · exact False.elim ((satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self))
  · exact False.elim ((satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self))
  · exact False.elim ((satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · exact ⟨fun _ ↦ true, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ by
      rcases List.mem_singleton.mp ha with rfl; rw [satisfiesAtom_rel]; rfl⟩
  · exact False.elim ((satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self))
  · exact False.elim ((satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self))
  · exact False.elim ((satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self))
  · exact False.elim ((satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self))

/-! #### Core theorems for the repaired `typeInferTheory` (`main.tex:660-709`) -/

/-- Domain/codomain characterization (`main.tex:668`): in any model of the repaired
`typeInferTheory`, `Dom(κ)↓`, `Cod(κ)↓`, and `∃ σ τ, Fun(σ, τ, κ)` are all equivalent. -/
theorem dom_cod_defined_iff_fun (M : RHLStructure.{0, 0, 0} tyInfSig)
    (hM : SatisfiesTheory M typeInferTheory) (κ : M.carrier .ty) :
    ((∃ σ, domTuple κ σ ∈ M.interp .dom) ↔ (∃ σ τ, funTuple σ τ κ ∈ M.interp .funTy)) ∧
    ((∃ τ, codTuple κ τ ∈ M.interp .cod) ↔ (∃ σ τ, funTuple σ τ κ ∈ M.interp .funTy)) := by
  have hM' := (satisfiesTheory_iff _ _).mp hM
  have hInv := (satisfies_invRepaired_iff M).mp
    (hM' tyInfInvRepaired (by simp [typeInferTheory]))
  have hFunDC := (satisfies_funImpliesDomCod_iff M).mp
    (hM' tyInfFunImpliesDomCod (by simp [typeInferTheory]))
  have hDomCod : ∀ σ, domTuple κ σ ∈ M.interp .dom → ∃ τ, codTuple κ τ ∈ M.interp .cod := by
    intro σ hd
    have hseq := (satisfiesSequent_iff _ _).mp
      (hM' tyInfDomImpliesCod (by simp [typeInferTheory]))
    let ρ : Fin 2 → M.carrier .ty := fun i ↦ if i.1 = 0 then κ else σ
    have hprem : SatisfiesFormula M ρ tyInfDomImpliesCod.premise := by
      rw [satisfiesFormula_iff]; intro a ha; rcases List.mem_singleton.mp ha with rfl
      rw [satisfiesAtom_rel]; convert hd using 1
      funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
    obtain ⟨τ, hconc⟩ := hseq ρ hprem
    have hc := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hconc _ List.mem_cons_self)
    refine ⟨τ ⟨0, by decide⟩, ?_⟩
    convert hc using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
  have hCodDom : ∀ τ, codTuple κ τ ∈ M.interp .cod → ∃ σ, domTuple κ σ ∈ M.interp .dom := by
    intro τ hc
    have hseq := (satisfiesSequent_iff _ _).mp
      (hM' tyInfCodImpliesDom (by simp [typeInferTheory]))
    let ρ : Fin 2 → M.carrier .ty := fun i ↦ if i.1 = 0 then κ else τ
    have hprem : SatisfiesFormula M ρ tyInfCodImpliesDom.premise := by
      rw [satisfiesFormula_iff]; intro a ha; rcases List.mem_singleton.mp ha with rfl
      rw [satisfiesAtom_rel]; convert hc using 1
      funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
    obtain ⟨σ, hconc⟩ := hseq ρ hprem
    have hd := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hconc _ List.mem_cons_self)
    refine ⟨σ ⟨0, by decide⟩, ?_⟩
    convert hd using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨σ, hd⟩; obtain ⟨τ, hc⟩ := hDomCod σ hd; exact ⟨σ, τ, hInv κ σ τ hd hc⟩
  · rintro ⟨σ, τ, hf⟩; exact ⟨σ, (hFunDC σ τ κ hf).1⟩
  · rintro ⟨τ, hc⟩; obtain ⟨σ, hd⟩ := hCodDom τ hc; exact ⟨σ, τ, hInv κ σ τ hd hc⟩
  · rintro ⟨σ, τ, hf⟩; exact ⟨τ, (hFunDC σ τ κ hf).2⟩

/-- Injectivity of `Fun` (`main.tex:660, 668`): in any model of `typeInferTheory`, `Fun` uniquely
determines both domain and codomain types from its output type identifier. -/
theorem fun_injective (M : RHLStructure.{0, 0, 0} tyInfSig)
    (hM : SatisfiesTheory M typeInferTheory) (σ₁ τ₁ σ₂ τ₂ κ : M.carrier .ty)
    (h1 : funTuple σ₁ τ₁ κ ∈ M.interp .funTy) (h2 : funTuple σ₂ τ₂ κ ∈ M.interp .funTy) :
    σ₁ = σ₂ ∧ τ₁ = τ₂ := by
  have hM' := (satisfiesTheory_iff _ _).mp hM
  have hDomFunc := (satisfies_domFunc_iff M).mp (hM' tyInfDomFunc (by simp [typeInferTheory]))
  have hCodFunc := (satisfies_codFunc_iff M).mp (hM' tyInfCodFunc (by simp [typeInferTheory]))
  have hFunDC := (satisfies_funImpliesDomCod_iff M).mp
    (hM' tyInfFunImpliesDomCod (by simp [typeInferTheory]))
  obtain ⟨hd1, hc1⟩ := hFunDC σ₁ τ₁ κ h1
  obtain ⟨hd2, hc2⟩ := hFunDC σ₂ τ₂ κ h2
  exact ⟨hDomFunc κ σ₁ σ₂ hd1 hd2, hCodFunc κ τ₁ τ₂ hc1 hc2⟩

/-- Joined-injectivity clash detection (`main.tex:670-675`): if a type identifier is both a `Fun`
type and a `List` type, then the error predicate `⊥()` is inhabited. -/
theorem bot_inhabited_of_fun_eq_list (M : RHLStructure.{0, 0, 0} tyInfSig)
    (hM : SatisfiesTheory M typeInferTheory) (σ τ α κ : M.carrier .ty)
    (hf : funTuple σ τ κ ∈ M.interp .funTy) (hl : listTuple α κ ∈ M.interp .listTy) :
    botTuple ∈ M.interp .bot := by
  have hseq := (satisfiesSequent_iff _ _).mp
    ((satisfiesTheory_iff _ _).mp hM tyInfFunListDisjoint (by simp [typeInferTheory]))
  let ρ : Fin 4 → M.carrier .ty := fun i ↦
    match i.1 with | 0 => σ | 1 => τ | 2 => α | _ => κ
  have hprem : SatisfiesFormula M ρ tyInfFunListDisjoint.premise := by
    rw [satisfiesFormula_iff]; intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [satisfiesAtom_rel]; convert hf using 1
      funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl
    · rw [satisfiesAtom_rel]; convert hl using 1
      funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
  obtain ⟨_, hconc⟩ := hseq ρ hprem
  have hb := (satisfiesAtom_rel _ _ _ _ _).mp
    ((satisfiesFormula_iff _ _ _).mp hconc _ List.mem_cons_self)
  convert hb using 1; funext i; exact Fin.elim0 i

/-- Unique constructor entry when `⊥()` is empty (`main.tex:707`): in any model of
`typeInferTheory` with `¬ ⊥()`, every type identifier `κ` has at most one type constructor (`Fun`
or `List`) and a unique argument tuple for that constructor. -/
theorem typeInfer_unique_ctor_of_not_bot (M : RHLStructure.{0, 0, 0} tyInfSig)
    (hM : SatisfiesTheory M typeInferTheory) (hnotBot : botTuple ∉ M.interp .bot)
    (κ : M.carrier .ty) :
    (∀ σ₁ τ₁ σ₂ τ₂, funTuple σ₁ τ₁ κ ∈ M.interp .funTy →
      funTuple σ₂ τ₂ κ ∈ M.interp .funTy → σ₁ = σ₂ ∧ τ₁ = τ₂) ∧
    (∀ α₁ α₂, listTuple α₁ κ ∈ M.interp .listTy →
      listTuple α₂ κ ∈ M.interp .listTy → α₁ = α₂) ∧
    ¬ ((∃ σ τ, funTuple σ τ κ ∈ M.interp .funTy) ∧ (∃ α, listTuple α κ ∈ M.interp .listTy)) := by
  have hM' := (satisfiesTheory_iff _ _).mp hM
  refine ⟨fun σ₁ τ₁ σ₂ τ₂ h1 h2 ↦ fun_injective M hM σ₁ τ₁ σ₂ τ₂ κ h1 h2, ?_, ?_⟩
  · intro α₁ α₂ h1 h2
    have hElemFunc := (satisfies_listElemFunc_iff M).mp
      (hM' tyInfListElemFunc (by simp [typeInferTheory]))
    have hL2E := (satisfiesSequent_iff _ _).mp
      (hM' tyInfListImpliesElem (by simp [typeInferTheory]))
    have getElem : ∀ α, listTuple α κ ∈ M.interp .listTy →
        listElemTuple κ α ∈ M.interp .listElem := fun α hl ↦ by
      let ρ : Fin 2 → M.carrier .ty := fun i ↦ if i.1 = 0 then α else κ
      have hprem : SatisfiesFormula M ρ tyInfListImpliesElem.premise := by
        rw [satisfiesFormula_iff]; intro a ha; rcases List.mem_singleton.mp ha with rfl
        rw [satisfiesAtom_rel]; convert hl using 1
        funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
      obtain ⟨_, hconc⟩ := hL2E ρ hprem
      have he := (satisfiesAtom_rel _ _ _ _ _).mp
        ((satisfiesFormula_iff _ _ _).mp hconc _ List.mem_cons_self)
      convert he using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
    exact hElemFunc κ α₁ α₂ (getElem α₁ h1) (getElem α₂ h2)
  · rintro ⟨⟨σ, τ, hf⟩, ⟨α, hl⟩⟩
    exact hnotBot (bot_inhabited_of_fun_eq_list M hM σ τ α κ hf hl)

/-- Soundness of the application axioms (`main.tex:684-696`): in any model of `typeInferTheory`,
whenever `App(t₀, t₁, t₂)` holds and `t₀, t₁, t₂` have types `κ, σ, τ` respectively, `κ` is the
function type `Fun(σ, τ)`. -/
theorem app_axioms_imply_fun_typing (M : RHLStructure.{0, 0, 0} tyInfSig)
    (hM : SatisfiesTheory M typeInferTheory) (t₀ t₁ t₂ : M.carrier .tm) (κ σ τ : M.carrier .ty)
    (happ : appTuple t₀ t₁ t₂ ∈ M.interp .app)
    (ht0 : tmTyTuple t₀ κ ∈ M.interp .tmTy) (ht1 : tmTyTuple t₁ σ ∈ M.interp .tmTy)
    (ht2 : tmTyTuple t₂ τ ∈ M.interp .tmTy) :
    funTuple σ τ κ ∈ M.interp .funTy := by
  have hM' := (satisfiesTheory_iff _ _).mp hM
  have hTmTyFunc := (satisfies_tmTyFunc_iff M).mp (hM' tyInfTmTyFunc (by simp [typeInferTheory]))
  have hInv := (satisfies_invRepaired_iff M).mp
    (hM' tyInfInvRepaired (by simp [typeInferTheory]))
  have hAx2 := (satisfiesSequent_iff _ _).mp (hM' tyInfAppAx2 (by simp [typeInferTheory]))
  have hAx4 := (satisfiesSequent_iff _ _).mp (hM' tyInfAppAx4 (by simp [typeInferTheory]))
  have hdom : domTuple κ σ ∈ M.interp .dom := by
    let ρ : (v : Fin 4) → M.carrier (tyInfAppAx2.premSort v) := fun v ↦
      match v with | ⟨0, _⟩ => t₀ | ⟨1, _⟩ => t₁ | ⟨2, _⟩ => t₂ | ⟨3, _⟩ => σ
    have hprem : SatisfiesFormula M ρ tyInfAppAx2.premise := by
      rw [satisfiesFormula_iff]; intro a ha
      simp only [tyInfAppAx2, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [satisfiesAtom_rel]; convert happ using 1
        funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl
      · rw [satisfiesAtom_rel]; convert ht1 using 1
        funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
    obtain ⟨ext, hconc⟩ := hAx2 ρ hprem
    have hc0 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hconc _ List.mem_cons_self)
    have hc1 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hconc _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hκ : ext ⟨0, by decide⟩ = κ := hTmTyFunc t₀ (ext ⟨0, by decide⟩) κ
      (by convert hc0 using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)
      ht0
    rw [← hκ]
    convert hc1 using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
  have hcod : codTuple κ τ ∈ M.interp .cod := by
    let ρ : (v : Fin 4) → M.carrier (tyInfAppAx4.premSort v) := fun v ↦
      match v with | ⟨0, _⟩ => t₀ | ⟨1, _⟩ => t₁ | ⟨2, _⟩ => t₂ | ⟨3, _⟩ => τ
    have hprem : SatisfiesFormula M ρ tyInfAppAx4.premise := by
      rw [satisfiesFormula_iff]; intro a ha
      simp only [tyInfAppAx4, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [satisfiesAtom_rel]; convert happ using 1
        funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl | 2 => rfl
      · rw [satisfiesAtom_rel]; convert ht2 using 1
        funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
    obtain ⟨ext, hconc⟩ := hAx4 ρ hprem
    have hc0 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hconc _ List.mem_cons_self)
    have hc1 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hconc _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hκ : ext ⟨0, by decide⟩ = κ := hTmTyFunc t₀ (ext ⟨0, by decide⟩) κ
      (by convert hc0 using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)
      ht0
    rw [← hκ]
    convert hc1 using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
  exact hInv κ σ τ hdom hcod

/-- Every term in a model of `typeInferTheory` has a unique assigned type (`main.tex:677-679`). -/
theorem tmTy_exists_unique (M : RHLStructure.{0, 0, 0} tyInfSig)
    (hM : SatisfiesTheory M typeInferTheory) (t : M.carrier .tm) :
    ∃! τ : M.carrier .ty, tmTyTuple t τ ∈ M.interp .tmTy := by
  have hM' := (satisfiesTheory_iff _ _).mp hM
  have hTot := (satisfiesSequent_iff _ _).mp (hM' tyInfTmTyTotal (by simp [typeInferTheory]))
  have hFunc := (satisfies_tmTyFunc_iff M).mp (hM' tyInfTmTyFunc (by simp [typeInferTheory]))
  let ρ : Fin 1 → M.carrier .tm := fun _ ↦ t
  have hprem : SatisfiesFormula M ρ tyInfTmTyTotal.premise := by
    rw [satisfiesFormula_iff]; intro a ha; rcases List.mem_singleton.mp ha with rfl
    rw [satisfiesAtom_sort]; trivial
  obtain ⟨ext, hconc⟩ := hTot ρ hprem
  have ht := (satisfiesAtom_rel _ _ _ _ _).mp
    ((satisfiesFormula_iff _ _ _).mp hconc _ List.mem_cons_self)
  refine ⟨ext ⟨0, by decide⟩, ?_, fun τ' hτ' ↦ hFunc t τ' (ext ⟨0, by decide⟩) hτ' ?_⟩
  · convert ht using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
  · convert ht using 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl

/-! #### Extraction to `Cslib.LambdaCalculus.LocallyNameless.Stlc` (`main.tex:628-655, 706-709`) -/

/-- Application-variable STLC program fragments (`main.tex:638-654, 681-709`). -/
inductive AppExpr (Var : Type) : Type
  /-- A free variable. -/
  | var : Var → AppExpr Var
  /-- Function application `t₀ t₁`. -/
  | app : AppExpr Var → AppExpr Var → AppExpr Var
  deriving DecidableEq

/-- Canonical embedding of an `AppExpr` into `Cslib.LambdaCalculus.LocallyNameless.Untyped.Term`. -/
@[expose]
def AppExpr.toCslibTerm {Var : Type} :
    AppExpr Var → Cslib.LambdaCalculus.LocallyNameless.Untyped.Term Var
  | .var x => .fvar x
  | .app t₀ t₁ => .app t₀.toCslibTerm t₁.toCslibTerm

/-- Subexpression relation on `AppExpr` (`main.tex:701-702`). -/
inductive AppExpr.Subexpr {Var : Type} : AppExpr Var → AppExpr Var → Prop
  /-- Every expression is a subexpression of itself. -/
  | refl (e : AppExpr Var) : Subexpr e e
  /-- Subexpression of the function part of an application. -/
  | app_left {e₀ e₁ s : AppExpr Var} : Subexpr s e₀ → Subexpr s (.app e₀ e₁)
  /-- Subexpression of the argument part of an application. -/
  | app_right {e₀ e₁ s : AppExpr Var} : Subexpr s e₁ → Subexpr s (.app e₀ e₁)

/-- Direct type-constructor child relation: `c` is a domain or codomain component of `p`. -/
def funChild (M : RHLStructure.{0, 0, 0} tyInfSig) (c p : M.carrier .ty) : Prop :=
  ∃ other, funTuple c other p ∈ M.interp .funTy ∨ funTuple other c p ∈ M.interp .funTy

/-- Step 3 recursive type-tree extraction (`main.tex:708-709`): given an acyclic model `M` of
`typeInferTheory`, expand each type identifier `κ` recursively into its maximal
`Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty` syntax tree. -/
noncomputable def extractTy (M : RHLStructure.{0, 0, 0} tyInfSig)
    (hwf : WellFounded (funChild M)) : M.carrier .ty → Stlc.Ty (M.carrier .ty) :=
  hwf.fix fun κ rec ↦ by
    classical
    exact if h : ∃ σ τ, funTuple σ τ κ ∈ M.interp .funTy then
      let σ := h.choose
      let τ := h.choose_spec.choose
      have hfun : funTuple σ τ κ ∈ M.interp .funTy := h.choose_spec.choose_spec
      Stlc.Ty.arrow (rec σ ⟨τ, .inl hfun⟩) (rec τ ⟨σ, .inr hfun⟩)
    else
      Stlc.Ty.base κ

/-- Unfolding equation for `extractTy` on a function type `Fun(σ, τ, κ)`. -/
theorem extractTy_fun (M : RHLStructure.{0, 0, 0} tyInfSig)
    (hM : SatisfiesTheory M typeInferTheory) (hwf : WellFounded (funChild M))
    {σ τ κ : M.carrier .ty} (hfun : funTuple σ τ κ ∈ M.interp .funTy) :
    extractTy M hwf κ = Stlc.Ty.arrow (extractTy M hwf σ) (extractTy M hwf τ) := by
  unfold extractTy
  rw [WellFounded.fix_eq]
  have hex : ∃ σ' τ', funTuple σ' τ' κ ∈ M.interp .funTy := ⟨σ, τ, hfun⟩
  simp only [hex, ↓reduceDIte]
  have huniq := fun_injective M hM hex.choose hex.choose_spec.choose σ τ κ
    hex.choose_spec.choose_spec hfun
  rcases huniq with ⟨hσ, hτ⟩
  congr 1
  · exact congrArg (extractTy M hwf) hσ
  · exact congrArg (extractTy M hwf) hτ

/-- Unfolding equation for `extractTy` on an unconstrained (base) type identifier `κ`. -/
theorem extractTy_base (M : RHLStructure.{0, 0, 0} tyInfSig)
    (hwf : WellFounded (funChild M)) {κ : M.carrier .ty}
    (hno : ¬ ∃ σ τ, funTuple σ τ κ ∈ M.interp .funTy) :
    extractTy M hwf κ = Stlc.Ty.base κ := by
  unfold extractTy
  rw [WellFounded.fix_eq (C := fun _ ↦ Stlc.Ty (M.carrier .ty))]
  simp only [hno, ↓reduceDIte]

/-- Type-variable substitution on `Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty`. -/
@[expose]
def substTy {B₁ B₂ : Type*} (θ : B₁ → Stlc.Ty B₂) : Stlc.Ty B₁ → Stlc.Ty B₂
  | .base b => θ b
  | .arrow σ τ => .arrow (substTy θ σ) (substTy θ τ)

/-- Soundness of Step 3 type extraction with respect to `Cslib` STLC typing
(`main.tex:631-637, 706-709`): for any acyclic model `M` of `typeInferTheory` encoding an
`AppExpr` fragment `e` into `M.carrier .tm`, the extracted types yield a valid
`Cslib.LambdaCalculus.LocallyNameless.Stlc.Typing` derivation for `e.toCslibTerm`. -/
theorem extractTy_typing_sound {Var : Type}
    (M : RHLStructure.{0, 0, 0} tyInfSig) (hM : SatisfiesTheory M typeInferTheory)
    (hwf : WellFounded (funChild M)) (enc : AppExpr Var → M.carrier .tm)
    (e : AppExpr Var)
    (henc : ∀ e₀ e₁, AppExpr.Subexpr (.app e₀ e₁) e →
      appTuple (enc e₀) (enc e₁) (enc (.app e₀ e₁)) ∈ M.interp .app)
    (Γ : Context Var (Stlc.Ty (M.carrier .ty))) (hok : Γ✓)
    (hctx : ∀ (x : Var) (τ : M.carrier .ty), AppExpr.Subexpr (.var x) e →
      tmTyTuple (enc (.var x)) τ ∈ M.interp .tmTy → ⟨x, extractTy M hwf τ⟩ ∈ Γ)
    (τ : M.carrier .ty) (ht : tmTyTuple (enc e) τ ∈ M.interp .tmTy) :
    Stlc.Typing Γ e.toCslibTerm (extractTy M hwf τ) := by
  induction e generalizing τ with
  | var x =>
    exact Stlc.Typing.var hok (hctx x τ (.refl (.var x)) ht)
  | app e₀ e₁ ih₀ ih₁ =>
    obtain ⟨κ₀, hκ₀, _⟩ := tmTy_exists_unique M hM (enc e₀)
    obtain ⟨κ₁, hκ₁, _⟩ := tmTy_exists_unique M hM (enc e₁)
    have hfun : funTuple κ₁ τ κ₀ ∈ M.interp .funTy :=
      app_axioms_imply_fun_typing M hM (enc e₀) (enc e₁) (enc (.app e₀ e₁)) κ₀ κ₁ τ
        (henc e₀ e₁ (.refl (.app e₀ e₁))) hκ₀ hκ₁ ht
    have h0 := ih₀
      (fun a b hab ↦ henc a b (.app_left hab))
      (fun x τ' hx ↦ hctx x τ' (.app_left hx))
      κ₀ hκ₀
    have h1 := ih₁
      (fun a b hab ↦ henc a b (.app_right hab))
      (fun x τ' hx ↦ hctx x τ' (.app_right hx))
      κ₁ hκ₁
    rw [extractTy_fun M hM hwf hfun] at h0
    exact Stlc.Typing.app h0 h1

/-- Principality / most general substitution (`main.tex:653`): for any acyclic model `M` of
`typeInferTheory` and any homomorphism `h : M → N` into a semantic STLC type model (with
`N.carrier .ty = Ty B` and `Fun(σ, τ, κ) → κ = σ ⤳ τ`), the type assignment `h.toFun .ty`
factors through `extractTy` via the type substitution `θ := h.toFun .ty`. -/
theorem extractTy_principal {B : Type}
    (M N : RHLStructure.{0, 0, 0} tyInfSig) (hM : SatisfiesTheory M typeInferTheory)
    (hwf : WellFounded (funChild M)) (h : RHLHom M N)
    (hNty : N.carrier .ty = Stlc.Ty B)
    (hNfun : ∀ σ τ κ : N.carrier .ty, funTuple σ τ κ ∈ N.interp .funTy →
      (hNty ▸ κ) = Stlc.Ty.arrow (hNty ▸ σ) (hNty ▸ τ))
    (κ : M.carrier .ty) :
    substTy (fun b ↦ hNty ▸ h.toFun .ty b) (extractTy M hwf κ) = hNty ▸ h.toFun .ty κ := by
  refine hwf.induction
    (C := fun κ ↦ substTy (fun b ↦ hNty ▸ h.toFun .ty b) (extractTy M hwf κ) =
      hNty ▸ h.toFun .ty κ) κ fun κ ih ↦ ?_
  by_cases hex : ∃ σ τ, funTuple σ τ κ ∈ M.interp .funTy
  · obtain ⟨σ, τ, hfun⟩ := hex
    rw [extractTy_fun M hM hwf hfun, substTy, ih σ ⟨τ, .inl hfun⟩, ih τ ⟨σ, .inr hfun⟩]
    have hmap := h.map_rel .funTy (funTuple σ τ κ) hfun
    have hmap' : funTuple (h.toFun .ty σ) (h.toFun .ty τ) (h.toFun .ty κ) ∈ N.interp .funTy := by
      convert hmap using 1; funext i; rcases i with ⟨k, hk⟩
      match k with | 0 => rfl | 1 => rfl | 2 => rfl
    exact (hNfun _ _ _ hmap').symm
  · rw [extractTy_base M hwf hex, substTy]

/-! #### Single-application models: worked `x y` example (`main.tex:654`) & self-app `x x` -/

/-- Generic single-application model over `Fin n` with one application `App(a, b, c)` and
corresponding function type `Fun(b, c, a)`, `Dom(a, b)`, `Cod(a, c)`, `TmTy = eq`, `⊥ = ∅`. -/
abbrev singleAppModel (n : ℕ) (a b c : Fin n) : RHLStructure.{0, 0, 0} tyInfSig where
  carrier
    | .tm => Fin n
    | .ty => Fin n
  interp
    | .funTy => { t | t ⟨0, by decide⟩ = b ∧ t ⟨1, by decide⟩ = c ∧ t ⟨2, by decide⟩ = a }
    | .dom => { t | t ⟨0, by decide⟩ = a ∧ t ⟨1, by decide⟩ = b }
    | .cod => { t | t ⟨0, by decide⟩ = a ∧ t ⟨1, by decide⟩ = c }
    | .tmTy => { t | t ⟨0, by decide⟩ = t ⟨1, by decide⟩ }
    | .app => { t | t ⟨0, by decide⟩ = a ∧ t ⟨1, by decide⟩ = b ∧ t ⟨2, by decide⟩ = c }
    | .listTy => ∅
    | .listElem => ∅
    | .bot => ∅

private theorem singleAppModel_satisfies_typeInferTheory (n : ℕ) (a b c : Fin n) :
    SatisfiesTheory (singleAppModel n a b c) typeInferTheory := by
  rw [satisfiesTheory_iff]
  intro seq hseq
  simp only [typeInferTheory, List.mem_cons, List.not_mem_nil, or_false] at hseq
  rcases hseq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [satisfiesSequent_iff]; intro ρ hprem
    have h1 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self)
    have h2 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine ⟨fun w ↦ Fin.elim0 w, (satisfiesFormula_iff _ _ _).mpr fun atom ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    exact (satisfiesAtom_eq _ _ _ _ _).mpr (h1.2.2.trans h2.2.2.symm)
  · rw [satisfiesSequent_iff]; intro ρ hprem
    exact False.elim ((satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self))
  · exact (satisfies_domFunc_iff (singleAppModel n a b c)).mpr fun _ _ _ h1 h2 ↦
      h1.2.trans h2.2.symm
  · exact (satisfies_codFunc_iff (singleAppModel n a b c)).mpr fun _ _ _ h1 h2 ↦
      h1.2.trans h2.2.symm
  · exact (satisfies_listElemFunc_iff (singleAppModel n a b c)).mpr fun _ _ _ h1 _ ↦
      False.elim h1
  · exact (satisfies_tmTyFunc_iff (singleAppModel n a b c)).mpr fun _ _ _ h1 h2 ↦
      h1.symm.trans h2
  · rw [satisfiesSequent_iff]; intro ρ hprem
    have h1 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self)
    have h2 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine ⟨fun w ↦ Fin.elim0 w, (satisfiesFormula_iff _ _ _).mpr fun atom ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    exact (satisfiesAtom_eq _ _ _ _ _).mpr (h1.2.2.trans h2.2.2.symm)
  · rw [satisfiesSequent_iff]; intro ρ hprem
    have hp := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self)
    refine ⟨fun _ ↦ c, (satisfiesFormula_iff _ _ _).mpr fun atom ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl; rw [satisfiesAtom_rel]; exact ⟨hp.1, rfl⟩
  · rw [satisfiesSequent_iff]; intro ρ hprem
    have hp := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self)
    refine ⟨fun _ ↦ b, (satisfiesFormula_iff _ _ _).mpr fun atom ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl; rw [satisfiesAtom_rel]; exact ⟨hp.1, rfl⟩
  · exact (satisfies_invRepaired_iff (singleAppModel n a b c)).mpr fun _ _ _ hd hc ↦
      ⟨hd.2, hc.2, hd.1⟩
  · exact (satisfies_funImpliesDomCod_iff (singleAppModel n a b c)).mpr fun _ _ _ hf ↦
      ⟨⟨hf.2.2, hf.1⟩, ⟨hf.2.2, hf.2.1⟩⟩
  · rw [satisfiesSequent_iff]; intro ρ hprem
    exact False.elim ((satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self))
  · rw [satisfiesSequent_iff]; intro ρ hprem
    exact False.elim ((satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self))
  · rw [satisfiesSequent_iff]; intro ρ hprem
    exact False.elim ((satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · rw [satisfiesSequent_iff]; intro ρ _
    refine ⟨fun _ ↦ ρ ⟨0, by decide⟩, (satisfiesFormula_iff _ _ _).mpr fun atom ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl; rw [satisfiesAtom_rel]; rfl
  · rw [satisfiesSequent_iff]; intro ρ hprem
    have h0 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self)
    have h2 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    refine ⟨fun w ↦ Fin.elim0 w, (satisfiesFormula_iff _ _ _).mpr fun atom ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl; rw [satisfiesAtom_rel]
    exact h0.2.1.trans h2.1.symm
  · rw [satisfiesSequent_iff]; intro ρ hprem
    have h0 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self)
    have h1 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine ⟨fun _ ↦ a, (satisfiesFormula_iff _ _ _).mpr fun atom ha ↦ ?_⟩
    simp only [tyInfAppAx2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [satisfiesAtom_rel]; exact h0.1
    · rw [satisfiesAtom_rel]; exact ⟨rfl, h1.symm.trans h0.2.1⟩
  · rw [satisfiesSequent_iff]; intro ρ hprem
    have h0 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self)
    have h2 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    refine ⟨fun w ↦ Fin.elim0 w, (satisfiesFormula_iff _ _ _).mpr fun atom ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl; rw [satisfiesAtom_rel]
    exact h0.2.2.trans h2.2.1.symm
  · rw [satisfiesSequent_iff]; intro ρ hprem
    have h0 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ List.mem_cons_self)
    have h1 := (satisfiesAtom_rel _ _ _ _ _).mp
      ((satisfiesFormula_iff _ _ _).mp hprem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine ⟨fun _ ↦ a, (satisfiesFormula_iff _ _ _).mpr fun atom ha ↦ ?_⟩
    simp only [tyInfAppAx4, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [satisfiesAtom_rel]; exact h0.1
    · rw [satisfiesAtom_rel]; exact ⟨rfl, h1.symm.trans h0.2.2⟩

/-- Input relational structure for the program fragment `x y` (`main.tex:654`): three term
identifiers `0 = x`, `1 = y`, `2 = x y` with `App(0, 1, 2)` and initially no type identifiers. -/
abbrev xyInput : RHLStructure.{0, 0, 0} tyInfSig where
  carrier
    | .tm => Fin 3
    | .ty => Empty
  interp
    | .app => { t | t ⟨0, by decide⟩ = (0 : Fin 3) ∧ t ⟨1, by decide⟩ = (1 : Fin 3) ∧
        t ⟨2, by decide⟩ = (2 : Fin 3) }
    | _ => ∅

/-- Free model of `typeInferTheory` over `xyInput` (`main.tex:654`): three distinct type
identifiers `0 = T₀`, `1 = T₁`, `2 = T₂` with `T₀ = Fun(T₁, T₂)`, `TmTy(x) = T₀`, `TmTy(y) = T₁`,
`TmTy(x y) = T₂`, and `⊥ = ∅`. -/
abbrev xyModel : RHLStructure.{0, 0, 0} tyInfSig := singleAppModel 3 0 1 2

/-- Canonical inclusion homomorphism `xyInput → xyModel`. -/
@[expose]
def xyHom : RHLHom xyInput xyModel where
  toFun
    | .tm => id
    | .ty => Empty.elim
  map_rel r t ht := by cases r <;> first | exact False.elim ht | exact ht

/-- `xyModel` satisfies the repaired `typeInferTheory`, is `¬ ⊥()`, and realizes `Fun(T₁, T₂, T₀)`
with `T₁ ≠ T₂` (`main.tex:654`), proving the repaired theory fixes the `main.tex:665` collapse. -/
theorem typeInferTheory_admits_distinct_fun_types :
    SatisfiesTheory xyModel typeInferTheory ∧
    funTuple (M := xyModel) 1 2 0 ∈ xyModel.interp .funTy ∧
    (1 : Fin 3) ≠ 2 ∧ botTuple (M := xyModel) ∉ xyModel.interp .bot :=
  ⟨singleAppModel_satisfies_typeInferTheory 3 0 1 2, ⟨rfl, rfl, rfl⟩, by decide, id⟩

/-- `xyModel` is the strongly free model of `typeInferTheory` over `xyInput` (`main.tex:654`). -/
theorem xyModel_stronglyFree :
    IsStronglyFree.{0, 0, 0, 0, 0} typeInferTheory xyInput xyModel xyHom := by
  rw [isStronglyFree_iff]
  refine ⟨singleAppModel_satisfies_typeInferTheory 3 0 1 2, fun N hN h ↦ ?_⟩
  obtain ⟨τ0, hτ0, hτ0_u⟩ := tmTy_exists_unique N hN (h.toFun .tm 0)
  obtain ⟨τ1, hτ1, hτ1_u⟩ := tmTy_exists_unique N hN (h.toFun .tm 1)
  obtain ⟨τ2, hτ2, hτ2_u⟩ := tmTy_exists_unique N hN (h.toFun .tm 2)
  have happN : appTuple (h.toFun .tm 0) (h.toFun .tm 1) (h.toFun .tm 2) ∈ N.interp .app := by
    have hm := h.map_rel .app (appTuple (M := xyInput) 0 1 2) ⟨rfl, rfl, rfl⟩
    convert hm using 1; funext i; rcases i with ⟨k, hk⟩
    match k with | 0 => rfl | 1 => rfl | 2 => rfl
  have hfunN : funTuple τ1 τ2 τ0 ∈ N.interp .funTy :=
    app_axioms_imply_fun_typing N hN _ _ _ τ0 τ1 τ2 happN hτ0 hτ1 hτ2
  have hFunDC := (satisfies_funImpliesDomCod_iff N).mp
    ((satisfiesTheory_iff _ _).mp hN tyInfFunImpliesDomCod (by simp [typeInferTheory]))
  obtain ⟨hdomN, hcodN⟩ := hFunDC τ1 τ2 τ0 hfunN
  let toTy : Fin 3 → N.carrier .ty
    | ⟨0, _⟩ => τ0
    | ⟨1, _⟩ => τ1
    | ⟨2, _⟩ => τ2
  let f : RHLHom xyModel N :=
    { toFun := fun s ↦ match s with | .tm => h.toFun .tm | .ty => toTy
      map_rel := fun r t ht ↦ by
        cases r with
        | funTy =>
          rcases ht with ⟨h0, h1, h2⟩
          convert hfunN using 1; funext i; rcases i with ⟨k, hk⟩
          match k with
          | 0 => change toTy (t ⟨0, _⟩) = τ1; rw [h0]
          | 1 => change toTy (t ⟨1, _⟩) = τ2; rw [h1]
          | 2 => change toTy (t ⟨2, _⟩) = τ0; rw [h2]
        | dom =>
          rcases ht with ⟨h0, h1⟩
          convert hdomN using 1; funext i; rcases i with ⟨k, hk⟩
          match k with
          | 0 => change toTy (t ⟨0, _⟩) = τ0; rw [h0]
          | 1 => change toTy (t ⟨1, _⟩) = τ1; rw [h1]
        | cod =>
          rcases ht with ⟨h0, h1⟩
          convert hcodN using 1; funext i; rcases i with ⟨k, hk⟩
          match k with
          | 0 => change toTy (t ⟨0, _⟩) = τ0; rw [h0]
          | 1 => change toTy (t ⟨1, _⟩) = τ2; rw [h1]
        | tmTy =>
          have h01 : t ⟨0, by decide⟩ = t ⟨1, by decide⟩ := ht
          rcases h0 : t ⟨0, by decide⟩ with ⟨k, hk⟩
          match k with
          | 0 =>
            have h1 : t ⟨1, by decide⟩ = (⟨0, hk⟩ : Fin 3) := h01.symm.trans h0
            convert hτ0 using 1; funext i; rcases i with ⟨m, hm⟩
            match m with
            | 0 => change h.toFun .tm (t ⟨0, _⟩) = h.toFun .tm 0; rw [h0]; rfl
            | 1 => change toTy (t ⟨1, _⟩) = τ0; rw [h1]
          | 1 =>
            have h1 : t ⟨1, by decide⟩ = (⟨1, hk⟩ : Fin 3) := h01.symm.trans h0
            convert hτ1 using 1; funext i; rcases i with ⟨m, hm⟩
            match m with
            | 0 => change h.toFun .tm (t ⟨0, _⟩) = h.toFun .tm 1; rw [h0]; rfl
            | 1 => change toTy (t ⟨1, _⟩) = τ1; rw [h1]
          | 2 =>
            have h1 : t ⟨1, by decide⟩ = (⟨2, hk⟩ : Fin 3) := h01.symm.trans h0
            convert hτ2 using 1; funext i; rcases i with ⟨m, hm⟩
            match m with
            | 0 => change h.toFun .tm (t ⟨0, _⟩) = h.toFun .tm 2; rw [h0]; rfl
            | 1 => change toTy (t ⟨1, _⟩) = τ2; rw [h1]
        | app =>
          rcases ht with ⟨h0, h1, h2⟩
          convert happN using 1; funext i; rcases i with ⟨k, hk⟩
          match k with
          | 0 => change h.toFun .tm (t ⟨0, _⟩) = h.toFun .tm 0; rw [h0]
          | 1 => change h.toFun .tm (t ⟨1, _⟩) = h.toFun .tm 1; rw [h1]
          | 2 => change h.toFun .tm (t ⟨2, _⟩) = h.toFun .tm 2; rw [h2]
        | listTy => exact False.elim ht
        | listElem => exact False.elim ht
        | bot => exact False.elim ht }
  refine ⟨f, ?_, ?_⟩
  · ext s x
    cases s with
    | tm => rfl
    | ty => exact Empty.elim x
  · intro g hg
    ext s x
    cases s with
    | tm => exact congrArg (fun k ↦ k.toFun .tm x) hg
    | ty =>
      have htm : ∀ i : Fin 3, g.toFun .tm i = h.toFun .tm i := fun i ↦
        congrArg (fun k ↦ k.toFun .tm i) hg
      have hgt : ∀ i : Fin 3, tmTyTuple (h.toFun .tm i) (g.toFun .ty i) ∈ N.interp .tmTy :=
        fun i ↦ by
          have hm := g.map_rel .tmTy (tmTyTuple (M := xyModel) i i) rfl
          convert hm using 1; funext j; rcases j with ⟨k, hk⟩
          match k with
          | 0 => exact (htm i).symm
          | 1 => rfl
      rcases x with ⟨k, hk⟩
      match k with
      | 0 => exact hτ0_u _ (hgt 0)
      | 1 => exact hτ1_u _ (hgt 1)
      | 2 => exact hτ2_u _ (hgt 2)

/-- Worked `x y` example (`main.tex:654`): `xyModel` is acyclic, Step 3 extracts the exact
substitution `[T₀ ↦ T₁ ⤳ T₂, T₁ ↦ T₁, T₂ ↦ T₂]`, and yields a `Cslib` STLC typing derivation for
`x y`. -/
theorem xy_example_typing :
    ∃ hwf : WellFounded (funChild xyModel),
      extractTy xyModel hwf 0 = Stlc.Ty.arrow (.base 1) (.base 2) ∧
      extractTy xyModel hwf 1 = .base 1 ∧
      extractTy xyModel hwf 2 = .base 2 ∧
      Stlc.Typing ([⟨(0 : Fin 2), extractTy xyModel hwf 0⟩,
        ⟨(1 : Fin 2), extractTy xyModel hwf 1⟩] : Context (Fin 2) (Stlc.Ty (Fin 3)))
        (AppExpr.app (.var 0) (.var 1)).toCslibTerm (extractTy xyModel hwf 2) := by
  have hwf : WellFounded (funChild xyModel) := by
    have hsub : Subrelation (funChild xyModel)
        (InvImage (· < ·) (fun x : Fin 3 ↦ if x = 0 then 1 else 0)) := by
      intro c p ⟨other, h⟩
      rcases h with ⟨h0, _, h2⟩ | ⟨_, h1, h2⟩
      · change (if c = 0 then 1 else 0) < (if p = 0 then 1 else 0)
        dsimp only [funTuple] at h0 h2; rw [h0, h2]; decide
      · change (if c = 0 then 1 else 0) < (if p = 0 then 1 else 0)
        dsimp only [funTuple] at h1 h2; rw [h1, h2]; decide
    exact Subrelation.wf hsub (InvImage.wf _ Nat.lt_wfRel.wf)
  have h1 : extractTy xyModel hwf 1 = .base 1 :=
    extractTy_base xyModel hwf (by
      rintro ⟨_, _, _, _, h⟩; change (1 : Fin 3) = 0 at h; exact absurd h (by decide))
  have h2 : extractTy xyModel hwf 2 = .base 2 :=
    extractTy_base xyModel hwf (by
      rintro ⟨_, _, _, _, h⟩; change (2 : Fin 3) = 0 at h; exact absurd h (by decide))
  have h0 : extractTy xyModel hwf 0 = Stlc.Ty.arrow (.base 1) (.base 2) := by
    rw [extractTy_fun xyModel (singleAppModel_satisfies_typeInferTheory 3 0 1 2) hwf
      ⟨rfl, rfl, rfl⟩, h1, h2]
  have hok : ([⟨(0 : Fin 2), extractTy xyModel hwf 0⟩,
      ⟨(1 : Fin 2), extractTy xyModel hwf 1⟩] : Context (Fin 2) (Stlc.Ty (Fin 3)))✓ := by
    change List.NodupKeys [⟨(0 : Fin 2), extractTy xyModel hwf 0⟩,
      ⟨(1 : Fin 2), extractTy xyModel hwf 1⟩]
    rw [List.nodupKeys_cons]
    exact ⟨by simp, List.nodupKeys_singleton _⟩
  refine ⟨hwf, h0, h1, h2, ?_⟩
  let enc : AppExpr (Fin 2) → Fin 3
    | .var ⟨0, _⟩ => 0
    | .var ⟨1, _⟩ => 1
    | .app _ _ => 2
  refine extractTy_typing_sound xyModel (singleAppModel_satisfies_typeInferTheory 3 0 1 2)
    hwf enc (.app (.var 0) (.var 1)) ?_ _ hok ?_ 2 rfl
  · intro e₀ e₁ hsub
    cases hsub with
    | refl => exact ⟨rfl, rfl, rfl⟩
    | app_left hsub' => cases hsub'
    | app_right hsub' => cases hsub'
  · intro x τ _ htm
    have hτ : enc (.var x) = τ := htm
    subst hτ
    fin_cases x
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self

/-! #### Occurs-check / cyclic type impossibility (`main.tex:653, 706-709`) -/

/-- No finite `Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty` satisfies the recursive equation
`τ = τ ⤳ ρ`. -/
theorem stlc_ty_ne_arrow_left {Base : Type*} (τ ρ : Stlc.Ty Base) :
    τ ≠ Stlc.Ty.arrow τ ρ := by
  induction τ generalizing ρ with
  | base b => intro h; cases h
  | arrow _ _ _ _ => intro h; cases h

/-- Concrete model for self-application `x x` (`main.tex:706-709`): terms `0 = x`, `1 = x x`
and types `0 = T₀`, `1 = T₁` with `App(0, 0, 1)`, `TmTy(0, 0)`, `TmTy(1, 1)`, `Fun(0, 1, 0)`,
`Dom(0, 0)`, `Cod(0, 1)`, and `⊥ = ∅`. -/
abbrev selfAppModel : RHLStructure.{0, 0, 0} tyInfSig := singleAppModel 2 0 0 1

private theorem nodupKeys_eq_of_mem {α β : Type*} (l : List ((_ : α) × β)) (hl : l.NodupKeys)
    {x : α} {v₁ v₂ : β} (h1 : ⟨x, v₁⟩ ∈ l) (h2 : ⟨x, v₂⟩ ∈ l) : v₁ = v₂ := by
  induction l with
  | nil => cases h1
  | cons hd tl ih =>
    rw [List.nodupKeys_cons] at hl
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
    · cases h2'; rfl
    · exact False.elim (hl.1 (List.mem_keys.mpr ⟨v₂, h2'⟩))
    · have hx : hd.1 = x := (Sigma.ext_iff.mp h2').1.symm
      exact False.elim (hl.1 (hx ▸ List.mem_keys.mpr ⟨v₁, h1'⟩))
    · exact ih hl.2 h1' h2'

/-- Occurs-check necessity (`main.tex:653, 706-709`): for self-application `x x`, `selfAppModel`
satisfies the repaired `typeInferTheory` with `⊥ = ∅` (so Step 3 does not report a constructor
clash), yet contains the cyclic equation `T₀ = Fun(T₀, T₁)`, so:
1. `funChild selfAppModel` is not well-founded (recursive syntax-tree expansion diverges), and
2. no finite `Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty` assignment or `Stlc.Typing` derivation
   can type `x x`. -/
theorem self_app_cycle_no_finite_stlc_type :
    SatisfiesTheory selfAppModel typeInferTheory ∧
    botTuple (M := selfAppModel) ∉ selfAppModel.interp .bot ∧
    funTuple (M := selfAppModel) 0 1 0 ∈ selfAppModel.interp .funTy ∧
    ¬ WellFounded (funChild selfAppModel) ∧
    (∀ (Base : Type) (φ : Fin 2 → Stlc.Ty Base),
      ¬ (∀ σ τ κ, funTuple (M := selfAppModel) σ τ κ ∈ selfAppModel.interp .funTy →
          φ κ = Stlc.Ty.arrow (φ σ) (φ τ))) ∧
    (∀ (Var Base : Type) (Γ : Context Var (Stlc.Ty Base)) (x : Var)
      (ρ : Stlc.Ty Base), ¬ Stlc.Typing Γ (AppExpr.app (.var x) (.var x)).toCslibTerm ρ) := by
  refine ⟨singleAppModel_satisfies_typeInferTheory 2 0 0 1, id, ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro hwf
    exact (WellFounded.irrefl hwf).irrefl (0 : Fin 2) ⟨1, .inl ⟨rfl, rfl, rfl⟩⟩
  · intro Base φ hφ
    exact stlc_ty_ne_arrow_left (φ 0) (φ 1) (hφ 0 1 0 ⟨rfl, rfl, rfl⟩)
  · intro Var Base Γ x ρ hder
    cases hder with
    | app hfun harg =>
      cases hfun with
      | var hok hmem1 =>
        cases harg with
        | var _ hmem2 =>
          have hσ := nodupKeys_eq_of_mem Γ hok hmem2 hmem1
          exact stlc_ty_ne_arrow_left _ ρ hσ

end Papers.arxiv_2302_05792

end
