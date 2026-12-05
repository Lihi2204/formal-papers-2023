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

public import Papers.arxiv_2301_02125.RelationalCalculusCompleteness
public import Papers.arxiv_2301_02125.IntuitionisticLJPlus

import Mathlib.Tactic.FinCases

/-!
# Intuitionistic Relational Semantics, Tractable Definability, Soundness, and World-Independence

Model-theoretic frame semantics of intuitionistic propositional logic (IPL), its tractable theory
$\Omega_{\mathrm{IPL}}$ in the fusion language, the symbolic refutation of *tertium non datur*,
soundness of $\mathrm{LJ}^+$ and $\mathrm{LJ}$, world-independence of $\Omega_{\mathrm{IPL}}$, and
comparison with transitive Kripke preorder models from Sections 6.3–6.4 of Alexander V. Gheorghiu
and David J. Pym, *Defining Logical Systems via Algebraic Constraints on Proofs*
(`arXiv:2301.02125v1`).

## Main declarations

- Alphabet and context embeddings: `IPLBotOp`, `IPLBotCtor`, `iplBotAlphabet`, `iplBotAnd`,
  `iplBotOr`, `iplBotImp`, `iplBot`, `iplBotTop`, `iplBotComma`, `iplBotSemi`, `embIPLToBot`,
  `embIPLLeftCtx`, `embIPLRightCtx`.
- Intuitionistic semantics and Kripke preorder comparison: `IsIntuitionisticFrame`, `iplExprSat`,
  `iplContextSat`, `IsIntuitionisticModel`, `IsIntuitionisticModel.pers_context`, `iplSatRel`,
  `iplFrameSemantics`, `iplOrigExprSat`, `iplOrigExprSat_iff_emb`, `IPLSequentValid`,
  `iplSequentValid_iff_valid_emb`, `IsKripkeIntuitionisticModel`,
  `IsKripkeIntuitionisticModel.to_isIntuitionisticModel`, `atomPers_not_allPers_without_trans`.
- Symbolic theory $\Omega_{\mathrm{IPL}}$ and tractable definability: `iplFusionLang`,
  `iplAccAtom`, `iplSatCtx`, `iplSatForm`, `iplTheory`, `iplTheory_sentences`,
  `iplTheory_isTractableTheory`, `iplTheory_defines_iplFrameSemantics`,
  `iplFrameSemantics_isTractableSemantics`, `iplFrameSemantics_valid_iff_relationalCalculus`.
- Excluded middle, soundness, and world-independence: `lem_reduction_iff_meta`,
  `lem_reduction_iff_g3c`, `lem_invalid_iplFrameSemantics`, `lem_unprovable_meta`,
  `lem_unprovable_g3c`, `LJPlusProves.sound_ipl`, `LJProves.sound_ipl`, `ljProves_sound_ipl_form`,
  `AreWorldIndependent`, `IsWorldLabelledFormula`, `iplTheory_worldIndependence`,
  `iplTheory_worldIndependence_g3c`, `worldIndependence_counterexample_quantified`,
  `worldIndependence_counterexample_nonWorldAtom`.

## Source correspondence

- `main.tex` (Section 6.3, ,
  , ): `iplBotAlphabet`, `IsIntuitionisticFrame`,
  `iplExprSat`, `iplContextSat`, `IsIntuitionisticModel`, `iplFrameSemantics`, `iplTheory`,
  `iplTheory_isTractableTheory`, `iplTheory_defines_iplFrameSemantics`, `lem_reduction_iff_meta`,
  `lem_unprovable_g3c`.
- `main.tex` (Section 6.4, , Soundness
  Theorem, , , and Kripke preorder discussion):
  `LJPlusProves.sound_ipl`, `LJProves.sound_ipl`, `iplFrameSemantics_valid_iff_relationalCalculus`,
  `AreWorldIndependent`, `IsWorldLabelledFormula`, `iplTheory_worldIndependence`,
  `IsKripkeIntuitionisticModel.to_isIntuitionisticModel`, `atomPers_not_allPers_without_trans`.

## Formalization notes

- **World-labelled meta-formula condition in World-independence (`arXiv:2301.02125v1`, Section 6.4,
  Definition of World-independence and Proposition , lines
  2031–2053)**: Disjointness of free world-variables alone does not imply semantic splitting for
  arbitrary fusion meta-formulae such as the closed sentence $\forall x\, y,\, x R y$ or ill-sorted
  $(p : p)$ (`worldIndependence_counterexample_quantified`,
  `worldIndependence_counterexample_nonWorldAtom`); `iplTheory_worldIndependence` and
  `iplTheory_worldIndependence_g3c` state the intended restriction `IsWorldLabelledFormula`.
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

universe u v w u'
open FirstOrder FirstOrder.Language

/-! ### Intuitionistic Alphabet with Primitive Falsum and Context Embeddings -/

section IPLBotAlphabet
/-- Logical operators `{∧, ∨, →, ⊥}` of the intuitionistic alphabet with primitive falsum. -/
inductive IPLBotOp : Type | and | or | imp | bot deriving DecidableEq
/-- Data constructors `{,, ;}` of the intuitionistic alphabet with primitive falsum. -/
inductive IPLBotCtor : Type | comma | semi deriving DecidableEq
/-- Finiteness of `IPLBotOp`. -/
instance : Finite IPLBotOp :=
  Finite.of_equiv (Fin 4) ⟨![.and, .or, .imp, .bot],
    fun | .and => 0 | .or => 1 | .imp => 2 | .bot => 3,
    fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl, fun x ↦ by cases x <;> rfl⟩
/-- Finiteness of `IPLBotCtor`. -/
instance : Finite IPLBotCtor :=
  Finite.of_equiv (Fin 2) ⟨![.comma, .semi], fun | .comma => 0 | .semi => 1,
    fun | ⟨0, _⟩ | ⟨1, _⟩ => rfl, fun x ↦ by cases x <;> rfl⟩
/-- Intuitionistic propositional alphabet `⟨A, {∧, ∨, →, ⊥}, {,, ;}⟩` with primitive falsum. -/
def iplBotAlphabet (A : Type u) : PropAlphabet.{u, 0, 0} where
  Atoms := A
  Ops := IPLBotOp
  opArity | .and | .or | .imp => 2 | .bot => 0
  Ctors := IPLBotCtor
  ctorArity | .comma | .semi => 2
/-- Standardness of `iplBotAlphabet A` whenever `A` is countable. -/
instance (A : Type u) [Countable A] : (iplBotAlphabet A).IsStandard :=
  ⟨‹Countable A›, inferInstanceAs (Finite IPLBotOp), inferInstanceAs (Finite IPLBotCtor)⟩

variable {A : Type u}
/-- Intuitionistic conjunction `φ ∧ ψ` over `iplBotAlphabet A`. -/
def iplBotAnd (φ ψ : PropExpr (iplBotAlphabet A)) : PropExpr (iplBotAlphabet A) :=
  .op .and fun i ↦ if i.val = 0 then φ else ψ
/-- Intuitionistic disjunction `φ ∨ ψ` over `iplBotAlphabet A`. -/
def iplBotOr (φ ψ : PropExpr (iplBotAlphabet A)) : PropExpr (iplBotAlphabet A) :=
  .op .or fun i ↦ if i.val = 0 then φ else ψ
/-- Intuitionistic implication `φ → ψ` over `iplBotAlphabet A`. -/
def iplBotImp (φ ψ : PropExpr (iplBotAlphabet A)) : PropExpr (iplBotAlphabet A) :=
  .op .imp fun i ↦ if i.val = 0 then φ else ψ
/-- Primitive falsum `⊥` over `iplBotAlphabet A`. -/
def iplBot : PropExpr (iplBotAlphabet A) := .op .bot Fin.elim0
/-- Defined verum `⊤ := ⊥ → ⊥` over `iplBotAlphabet A`. -/
def iplBotTop : PropExpr (iplBotAlphabet A) := iplBotImp iplBot iplBot
/-- Conjunctive context constructor `Γ , Δ` over `iplBotAlphabet A`. -/
def iplBotComma (Γ Δ : PropContext (iplBotAlphabet A)) : PropContext (iplBotAlphabet A) :=
  .ctor .comma fun i ↦ if i.val = 0 then Γ else Δ
/-- Disjunctive context constructor `Γ ; Δ` over `iplBotAlphabet A`. -/
def iplBotSemi (Γ Δ : PropContext (iplBotAlphabet A)) : PropContext (iplBotAlphabet A) :=
  .ctor .semi fun i ↦ if i.val = 0 then Γ else Δ
private theorem bot_fin2_inj {α : Type*} {a₁ b₁ a₂ b₂ : α}
    (h : (fun i : Fin 2 ↦ if i.val = 0 then a₁ else b₁) =
         (fun i : Fin 2 ↦ if i.val = 0 then a₂ else b₂)) : a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨congrFun h ⟨0, Nat.zero_lt_two⟩, congrFun h ⟨1, Nat.one_lt_two⟩⟩
/-- Injectivity of `iplBotAnd`. -/
@[simp] theorem iplBotAnd_inj {φ₁ ψ₁ φ₂ ψ₂ : PropExpr (iplBotAlphabet A)} :
    iplBotAnd φ₁ ψ₁ = iplBotAnd φ₂ ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ :=
  ⟨fun h ↦ by injection h with _ ha; exact bot_fin2_inj ha, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
/-- Injectivity of `iplBotOr`. -/
@[simp] theorem iplBotOr_inj {φ₁ ψ₁ φ₂ ψ₂ : PropExpr (iplBotAlphabet A)} :
    iplBotOr φ₁ ψ₁ = iplBotOr φ₂ ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ :=
  ⟨fun h ↦ by injection h with _ ha; exact bot_fin2_inj ha, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
/-- Injectivity of `iplBotImp`. -/
@[simp] theorem iplBotImp_inj {φ₁ ψ₁ φ₂ ψ₂ : PropExpr (iplBotAlphabet A)} :
    iplBotImp φ₁ ψ₁ = iplBotImp φ₂ ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ :=
  ⟨fun h ↦ by injection h with _ ha; exact bot_fin2_inj ha, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
/-- Injectivity of `iplBotComma`. -/
@[simp] theorem iplBotComma_inj {Γ₁ Δ₁ Γ₂ Δ₂ : PropContext (iplBotAlphabet A)} :
    iplBotComma Γ₁ Δ₁ = iplBotComma Γ₂ Δ₂ ↔ Γ₁ = Γ₂ ∧ Δ₁ = Δ₂ :=
  ⟨fun h ↦ by injection h with _ ha; exact bot_fin2_inj ha, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
/-- Injectivity of `iplBotSemi`. -/
@[simp] theorem iplBotSemi_inj {Γ₁ Δ₁ Γ₂ Δ₂ : PropContext (iplBotAlphabet A)} :
    iplBotSemi Γ₁ Δ₁ = iplBotSemi Γ₂ Δ₂ ↔ Γ₁ = Γ₂ ∧ Δ₁ = Δ₂ :=
  ⟨fun h ↦ by injection h with _ ha; exact bot_fin2_inj ha, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
/-- Translates formulas over `iplAlphabet A` into `iplBotAlphabet A` (`¬ φ ↦ φ → ⊥`). -/
def embIPLToBot : PropExpr (iplAlphabet A) → PropExpr (iplBotAlphabet A)
  | .atom p => .atom p
  | .op .and args =>
      iplBotAnd (embIPLToBot (args ⟨0, Nat.zero_lt_two⟩)) (embIPLToBot (args ⟨1, Nat.one_lt_two⟩))
  | .op .or args =>
      iplBotOr (embIPLToBot (args ⟨0, Nat.zero_lt_two⟩)) (embIPLToBot (args ⟨1, Nat.one_lt_two⟩))
  | .op .imp args =>
      iplBotImp (embIPLToBot (args ⟨0, Nat.zero_lt_two⟩)) (embIPLToBot (args ⟨1, Nat.one_lt_two⟩))
  | .op .neg args => iplBotImp (embIPLToBot (args ⟨0, Nat.zero_lt_one⟩)) iplBot
/-- Parameterized context translation from `iplAlphabet A` into `iplBotAlphabet A` (`∅ ↦ u`). -/
def embIPLCtxWith (u : PropExpr (iplBotAlphabet A)) :
    PropContext (iplAlphabet A) → PropContext (iplBotAlphabet A)
  | .form φ => .form (embIPLToBot φ)
  | .ctor .empty _ => .form u
  | .ctor .comma args => iplBotComma (embIPLCtxWith u (args ⟨0, Nat.zero_lt_two⟩))
      (embIPLCtxWith u (args ⟨1, Nat.one_lt_two⟩))
  | .ctor .semi args => iplBotSemi (embIPLCtxWith u (args ⟨0, Nat.zero_lt_two⟩))
      (embIPLCtxWith u (args ⟨1, Nat.one_lt_two⟩))
/-- Antecedent context translation from `iplAlphabet A` into `iplBotAlphabet A` (`∅ ↦ ⊤`). -/
def embIPLLeftCtx : PropContext (iplAlphabet A) → PropContext (iplBotAlphabet A) :=
  embIPLCtxWith iplBotTop
/-- Succedent context translation from `iplAlphabet A` into `iplBotAlphabet A` (`∅ ↦ ⊥`). -/
def embIPLRightCtx : PropContext (iplAlphabet A) → PropContext (iplBotAlphabet A) :=
  embIPLCtxWith iplBot

section EmbSimp
variable (φ ψ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A))
/-- Atomic step for `embIPLToBot`. -/
@[simp] theorem embIPLToBot_atom (p : A) : embIPLToBot (.atom p) = .atom p := rfl
/-- Conjunction step for `embIPLToBot`. -/
@[simp] theorem embIPLToBot_and :
    embIPLToBot (iplAnd φ ψ) = iplBotAnd (embIPLToBot φ) (embIPLToBot ψ) := rfl
/-- Disjunction step for `embIPLToBot`. -/
@[simp] theorem embIPLToBot_or :
    embIPLToBot (iplOr φ ψ) = iplBotOr (embIPLToBot φ) (embIPLToBot ψ) := rfl
/-- Implication step for `embIPLToBot`. -/
@[simp] theorem embIPLToBot_imp :
    embIPLToBot (iplImp φ ψ) = iplBotImp (embIPLToBot φ) (embIPLToBot ψ) := rfl
/-- Negation step for `embIPLToBot`. -/
@[simp] theorem embIPLToBot_neg : embIPLToBot (iplNeg φ) = iplBotImp (embIPLToBot φ) iplBot := rfl
/-- Formula step for `embIPLLeftCtx`. -/
@[simp] theorem embIPLLeftCtx_form : embIPLLeftCtx (.form φ) = .form (embIPLToBot φ) := rfl
/-- Empty-context step for `embIPLLeftCtx`. -/
@[simp] theorem embIPLLeftCtx_empty : embIPLLeftCtx (iplEmpty (A := A)) = .form iplBotTop := rfl
/-- Comma step for `embIPLLeftCtx`. -/
@[simp] theorem embIPLLeftCtx_comma :
    embIPLLeftCtx (iplComma Γ Δ) = iplBotComma (embIPLLeftCtx Γ) (embIPLLeftCtx Δ) := rfl
/-- Semicolon step for `embIPLLeftCtx`. -/
@[simp] theorem embIPLLeftCtx_semi :
    embIPLLeftCtx (iplSemi Γ Δ) = iplBotSemi (embIPLLeftCtx Γ) (embIPLLeftCtx Δ) := rfl
/-- Formula step for `embIPLRightCtx`. -/
@[simp] theorem embIPLRightCtx_form : embIPLRightCtx (.form φ) = .form (embIPLToBot φ) := rfl
/-- Empty-context step for `embIPLRightCtx`. -/
@[simp] theorem embIPLRightCtx_empty : embIPLRightCtx (iplEmpty (A := A)) = .form iplBot := rfl
/-- Comma step for `embIPLRightCtx`. -/
@[simp] theorem embIPLRightCtx_comma :
    embIPLRightCtx (iplComma Γ Δ) = iplBotComma (embIPLRightCtx Γ) (embIPLRightCtx Δ) := rfl
/-- Semicolon step for `embIPLRightCtx`. -/
@[simp] theorem embIPLRightCtx_semi :
    embIPLRightCtx (iplSemi Γ Δ) = iplBotSemi (embIPLRightCtx Γ) (embIPLRightCtx Δ) := rfl
end EmbSimp
end IPLBotAlphabet

/-! ### Intuitionistic Frames, Models, Satisfaction, and Kripke Preorder Comparison -/

section IntuitionisticSemantics
/-- An intuitionistic frame is a binary relational `[2]`-frame whose relation `R` is reflexive. -/
def IsIntuitionisticFrame (F : TypeFrame.{u'} [2]) : Prop :=
  ∀ w : F.World, (fun _ ↦ w) ∈ F.rel ⟨0, by decide⟩
/-- Reflexivity of `M.frame` coincides with reflexivity of `modalAcc M`. -/
theorem isIntuitionisticFrame_iff_modalAcc_refl {P : PropAlphabet.{u, v, w}}
    (M : PreModel.{u, v, w, u'} [2] P) :
    IsIntuitionisticFrame M.frame ↔ ∀ w : M.frame.World, modalAcc M w w := by
  refine forall_congr' fun w ↦ ?_
  have h : (fun _ : Fin 2 ↦ w) = (fun i : Fin 2 ↦ if i.val = 0 then w else w) :=
    funext fun _ ↦ (ite_self w).symm
  change (fun _ : Fin 2 ↦ w) ∈ M.frame.rel ⟨0, by decide⟩ ↔
    (fun i : Fin 2 ↦ if i.val = 0 then w else w) ∈ M.frame.rel ⟨0, by decide⟩
  rw [h]

variable {A : Type u}
/-- Intuitionistic satisfaction of formulas over `iplBotAlphabet A` at world `w` of `M`. -/
def iplExprSat (M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A))
    (w : M.frame.World) : PropExpr (iplBotAlphabet A) → Prop
  | .atom p => w ∈ M.assign p
  | .op .and args =>
      iplExprSat M w (args ⟨0, Nat.zero_lt_two⟩) ∧ iplExprSat M w (args ⟨1, Nat.one_lt_two⟩)
  | .op .or args =>
      iplExprSat M w (args ⟨0, Nat.zero_lt_two⟩) ∨ iplExprSat M w (args ⟨1, Nat.one_lt_two⟩)
  | .op .imp args => ∀ u, modalAcc M w u →
      iplExprSat M u (args ⟨0, Nat.zero_lt_two⟩) → iplExprSat M u (args ⟨1, Nat.one_lt_two⟩)
  | .op .bot _ => False
/-- Intuitionistic satisfaction of contexts over `iplBotAlphabet A`. -/
def iplContextSat (M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A))
    (w : M.frame.World) : PropContext (iplBotAlphabet A) → Prop
  | .form φ => iplExprSat M w φ
  | .ctor .comma args =>
      iplContextSat M w (args ⟨0, Nat.zero_lt_two⟩) ∧ iplContextSat M w (args ⟨1, Nat.one_lt_two⟩)
  | .ctor .semi args =>
      iplContextSat M w (args ⟨0, Nat.zero_lt_two⟩) ∨ iplContextSat M w (args ⟨1, Nat.one_lt_two⟩)

section SatSimp
variable (M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)) (w : M.frame.World)
/-- Atomic satisfaction clause for `iplExprSat`. -/
@[simp] theorem iplExprSat_atom (p : A) : iplExprSat M w (.atom p) ↔ w ∈ M.assign p := Iff.rfl
/-- Conjunction satisfaction clause for `iplExprSat`. -/
@[simp] theorem iplExprSat_and (φ ψ : PropExpr (iplBotAlphabet A)) :
    iplExprSat M w (iplBotAnd φ ψ) ↔ iplExprSat M w φ ∧ iplExprSat M w ψ := Iff.rfl
/-- Disjunction satisfaction clause for `iplExprSat`. -/
@[simp] theorem iplExprSat_or (φ ψ : PropExpr (iplBotAlphabet A)) :
    iplExprSat M w (iplBotOr φ ψ) ↔ iplExprSat M w φ ∨ iplExprSat M w ψ := Iff.rfl
/-- Implication satisfaction clause for `iplExprSat`. -/
@[simp] theorem iplExprSat_imp (φ ψ : PropExpr (iplBotAlphabet A)) :
    iplExprSat M w (iplBotImp φ ψ) ↔
      ∀ u, modalAcc M w u → iplExprSat M u φ → iplExprSat M u ψ := Iff.rfl
/-- Falsum satisfaction clause for `iplExprSat`. -/
@[simp] theorem iplExprSat_bot : iplExprSat M w iplBot ↔ False := Iff.rfl
/-- Verum `⊤ = ⊥ → ⊥` holds at every world of every `[2]`-pre-model. -/
@[simp] theorem iplExprSat_top : iplExprSat M w iplBotTop ↔ True :=
  ⟨fun _ ↦ trivial, fun _ _ _ h ↦ h⟩
/-- Formula clause for `iplContextSat`. -/
@[simp] theorem iplContextSat_form (φ : PropExpr (iplBotAlphabet A)) :
    iplContextSat M w (.form φ) ↔ iplExprSat M w φ := Iff.rfl
/-- Comma clause for `iplContextSat`. -/
@[simp] theorem iplContextSat_comma (Γ Δ : PropContext (iplBotAlphabet A)) :
    iplContextSat M w (iplBotComma Γ Δ) ↔ iplContextSat M w Γ ∧ iplContextSat M w Δ := Iff.rfl
/-- Semicolon clause for `iplContextSat`. -/
@[simp] theorem iplContextSat_semi (Γ Δ : PropContext (iplBotAlphabet A)) :
    iplContextSat M w (iplBotSemi Γ Δ) ↔ iplContextSat M w Γ ∨ iplContextSat M w Δ := Iff.rfl
end SatSimp

/-- An intuitionistic model is a `[2]`-pre-model over `iplBotAlphabet A` with reflexive `R` and
formula persistence across `R`. -/
def IsIntuitionisticModel (M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)) : Prop :=
  (∀ w : M.frame.World, modalAcc M w w) ∧
    ∀ (w v : M.frame.World) (φ : PropExpr (iplBotAlphabet A)),
      modalAcc M w v → iplExprSat M w φ → iplExprSat M v φ
/-- Every intuitionistic model has a reflexive accessibility relation. -/
theorem IsIntuitionisticModel.refl {M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)}
    (hM : IsIntuitionisticModel M) (w : M.frame.World) : modalAcc M w w := hM.1 w
/-- The underlying frame of any intuitionistic model is an intuitionistic frame. -/
theorem IsIntuitionisticModel.isIntuitionisticFrame
    {M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)}
    (hM : IsIntuitionisticModel M) : IsIntuitionisticFrame M.frame :=
  (isIntuitionisticFrame_iff_modalAcc_refl M).mpr hM.1
/-- Formula persistence in an intuitionistic model. -/
theorem IsIntuitionisticModel.pers {M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)}
    (hM : IsIntuitionisticModel M) {w v : M.frame.World} {φ : PropExpr (iplBotAlphabet A)}
    (hwv : modalAcc M w v) (hsat : iplExprSat M w φ) : iplExprSat M v φ := hM.2 w v φ hwv hsat
/-- Context persistence in an intuitionistic model. -/
theorem IsIntuitionisticModel.pers_context {M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)}
    (hM : IsIntuitionisticModel M) {w v : M.frame.World}
    (Γ : PropContext (iplBotAlphabet A)) (hwv : modalAcc M w v)
    (hsat : iplContextSat M w Γ) : iplContextSat M v Γ := by
  induction Γ with
  | form φ => exact hM.pers hwv hsat
  | ctor c _ ih =>
      cases c with
      | comma => exact ⟨ih ⟨0, Nat.zero_lt_two⟩ hsat.1, ih ⟨1, Nat.one_lt_two⟩ hsat.2⟩
      | semi => exact hsat.imp (ih ⟨0, Nat.zero_lt_two⟩) (ih ⟨1, Nat.one_lt_two⟩)
/-- Packaged `[2]`-satisfaction relation for `iplBotAlphabet A`. -/
def iplSatRel (A : Type u) : SatisfactionRel.{u, 0, 0, u'} [2] (iplBotAlphabet A) :=
  ⟨fun M Γ ↦ {w | iplContextSat M w Γ}, fun _ _ _ ↦ Iff.rfl⟩
/-- Evaluation of `iplSatRel` unfolds to `iplContextSat`. -/
@[simp] theorem iplSatRel_sat (M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A))
    (w : M.frame.World) (Γ : PropContext (iplBotAlphabet A)) :
    w ∈ (iplSatRel A).sat M Γ ↔ iplContextSat M w Γ := Iff.rfl
/-- Model-theoretic frame semantics `⟨K, ⊩⟩` for IPL over `iplBotAlphabet A`. -/
def iplFrameSemantics (A : Type u) : FrameSemantics.{u, 0, 0, u'} [2] (iplBotAlphabet A) :=
  ⟨{ M | IsIntuitionisticModel M }, iplSatRel A⟩
/-- Characterization of semantic validity in `iplFrameSemantics A`. -/
theorem iplFrameSemantics_valid_iff (Γ Δ : PropContext (iplBotAlphabet A)) :
    (iplFrameSemantics.{u, u'} A).Valid Γ Δ ↔
      ∀ M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A),
        IsIntuitionisticModel M → ∀ w : M.frame.World, iplContextSat M w Γ → iplContextSat M w Δ :=
  Iff.rfl
/-- Direct intuitionistic satisfaction for formulas over `iplAlphabet A`. -/
def iplOrigExprSat (M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A))
    (w : M.frame.World) : PropExpr (iplAlphabet A) → Prop
  | .atom p => w ∈ M.assign p
  | .op .and args =>
      iplOrigExprSat M w (args ⟨0, Nat.zero_lt_two⟩) ∧
        iplOrigExprSat M w (args ⟨1, Nat.one_lt_two⟩)
  | .op .or args =>
      iplOrigExprSat M w (args ⟨0, Nat.zero_lt_two⟩) ∨
        iplOrigExprSat M w (args ⟨1, Nat.one_lt_two⟩)
  | .op .imp args => ∀ u, modalAcc M w u →
      iplOrigExprSat M u (args ⟨0, Nat.zero_lt_two⟩) →
      iplOrigExprSat M u (args ⟨1, Nat.one_lt_two⟩)
  | .op .neg args => ∀ u, modalAcc M w u → ¬ iplOrigExprSat M u (args ⟨0, Nat.zero_lt_one⟩)

section OrigSatSimp
variable (M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)) (w : M.frame.World)
/-- Atomic clause for `iplOrigExprSat`. -/
@[simp] theorem iplOrigExprSat_atom (p : A) : iplOrigExprSat M w (.atom p) ↔ w ∈ M.assign p :=
  Iff.rfl
/-- Conjunction clause for `iplOrigExprSat`. -/
@[simp] theorem iplOrigExprSat_and (φ ψ : PropExpr (iplAlphabet A)) :
    iplOrigExprSat M w (iplAnd φ ψ) ↔ iplOrigExprSat M w φ ∧ iplOrigExprSat M w ψ := Iff.rfl
/-- Disjunction clause for `iplOrigExprSat`. -/
@[simp] theorem iplOrigExprSat_or (φ ψ : PropExpr (iplAlphabet A)) :
    iplOrigExprSat M w (iplOr φ ψ) ↔ iplOrigExprSat M w φ ∨ iplOrigExprSat M w ψ := Iff.rfl
/-- Implication clause for `iplOrigExprSat`. -/
@[simp] theorem iplOrigExprSat_imp (φ ψ : PropExpr (iplAlphabet A)) :
    iplOrigExprSat M w (iplImp φ ψ) ↔
      ∀ u, modalAcc M w u → iplOrigExprSat M u φ → iplOrigExprSat M u ψ := Iff.rfl
/-- Negation clause for `iplOrigExprSat`. -/
@[simp] theorem iplOrigExprSat_neg (φ : PropExpr (iplAlphabet A)) :
    iplOrigExprSat M w (iplNeg φ) ↔ ∀ u, modalAcc M w u → ¬ iplOrigExprSat M u φ := Iff.rfl
/-- Direct satisfaction `iplOrigExprSat` agrees with `iplExprSat` under `embIPLToBot`. -/
theorem iplOrigExprSat_iff_emb (φ : PropExpr (iplAlphabet A)) :
    iplOrigExprSat M w φ ↔ iplExprSat M w (embIPLToBot φ) := by
  induction φ generalizing w with
  | atom _ => exact Iff.rfl
  | op o _ ih =>
      cases o with
      | and => exact and_congr (ih ⟨0, Nat.zero_lt_two⟩ w) (ih ⟨1, Nat.one_lt_two⟩ w)
      | or => exact or_congr (ih ⟨0, Nat.zero_lt_two⟩ w) (ih ⟨1, Nat.one_lt_two⟩ w)
      | imp => exact forall_congr' fun u ↦ imp_congr_right fun _ ↦
          imp_congr (ih ⟨0, Nat.zero_lt_two⟩ u) (ih ⟨1, Nat.one_lt_two⟩ u)
      | neg => exact forall_congr' fun u ↦ imp_congr_right fun _ ↦
          not_congr (ih ⟨0, Nat.zero_lt_one⟩ u)
end OrigSatSimp

/-- Persistence of `iplOrigExprSat` in any intuitionistic model. -/
theorem IsIntuitionisticModel.pers_origExpr {M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)}
    (hM : IsIntuitionisticModel M) {w v : M.frame.World} {φ : PropExpr (iplAlphabet A)}
    (hwv : modalAcc M w v) (hsat : iplOrigExprSat M w φ) : iplOrigExprSat M v φ :=
  (iplOrigExprSat_iff_emb M v φ).mpr (hM.pers hwv ((iplOrigExprSat_iff_emb M w φ).mp hsat))
/-- Validity of a sequent `Γ ▷ Δ` over `iplAlphabet A` across all intuitionistic models. -/
def IPLSequentValid (Γ Δ : PropContext (iplAlphabet A)) : Prop :=
  ∀ M ∈ (iplFrameSemantics.{u, u'} A).models, ∀ w : M.frame.World,
    (∀ φ ∈ iplContextFormulas Γ, iplOrigExprSat M w φ) →
      ∃ ψ ∈ iplContextFormulas Δ, iplOrigExprSat M w ψ
/-- Definitional expansion of `IPLSequentValid`. -/
theorem iplSequentValid_def (Γ Δ : PropContext (iplAlphabet A)) :
    IPLSequentValid.{u, u'} Γ Δ ↔
      ∀ M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A),
        IsIntuitionisticModel M → ∀ w : M.frame.World,
          (∀ φ ∈ iplContextFormulas Γ, iplOrigExprSat M w φ) →
            ∃ ψ ∈ iplContextFormulas Δ, iplOrigExprSat M w ψ := Iff.rfl
/-- Conjunctive satisfaction of `iplContextFormulas Γ` agrees with `embIPLLeftCtx Γ`. -/
theorem iplLeftCtx_sat_iff (M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)) (w : M.frame.World)
    {Γ : PropContext (iplAlphabet A)} (hΓ : IsCommaContext Γ) :
    (∀ φ ∈ iplContextFormulas Γ, iplOrigExprSat M w φ) ↔ iplContextSat M w (embIPLLeftCtx Γ) := by
  induction hΓ with
  | form _ => simp [iplOrigExprSat_iff_emb]
  | empty => simp
  | comma _ _ ih₁ ih₂ =>
      simp only [iplContextFormulas_comma, List.mem_append, embIPLLeftCtx_comma,
        iplContextSat_comma, ← ih₁, ← ih₂]
      exact ⟨fun h ↦ ⟨fun φ hφ ↦ h φ (Or.inl hφ), fun φ hφ ↦ h φ (Or.inr hφ)⟩,
        fun ⟨h₁, h₂⟩ φ hφ ↦ hφ.elim (h₁ φ) (h₂ φ)⟩
/-- Disjunctive satisfaction of `iplContextFormulas Δ` agrees with `embIPLRightCtx Δ`. -/
theorem iplRightCtx_sat_iff (M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)) (w : M.frame.World)
    {Δ : PropContext (iplAlphabet A)} (hΔ : IsSemiContext Δ) :
    (∃ ψ ∈ iplContextFormulas Δ, iplOrigExprSat M w ψ) ↔ iplContextSat M w (embIPLRightCtx Δ) := by
  induction hΔ with
  | form _ => simp [iplOrigExprSat_iff_emb]
  | empty => simp
  | semi _ _ ih₁ ih₂ =>
      simp only [iplContextFormulas_semi, List.mem_append, embIPLRightCtx_semi,
        iplContextSat_semi, ← ih₁, ← ih₂]
      exact ⟨fun ⟨ψ, hψ, hs⟩ ↦ hψ.elim (fun h₁ ↦ Or.inl ⟨ψ, h₁, hs⟩) (fun h₂ ↦ Or.inr ⟨ψ, h₂, hs⟩),
        fun h ↦ h.elim (fun ⟨ψ, h₁, hs⟩ ↦ ⟨ψ, Or.inl h₁, hs⟩)
          (fun ⟨ψ, h₂, hs⟩ ↦ ⟨ψ, Or.inr h₂, hs⟩)⟩
/-- `IPLSequentValid` coincides with validity in `iplFrameSemantics A` under context embeddings. -/
theorem iplSequentValid_iff_valid_emb {Γ Δ : PropContext (iplAlphabet A)}
    (hΓ : IsCommaContext Γ) (hΔ : IsSemiContext Δ) :
    IPLSequentValid.{u, u'} Γ Δ ↔
      (iplFrameSemantics.{u, u'} A).Valid (embIPLLeftCtx Γ) (embIPLRightCtx Δ) :=
  forall_congr' fun M ↦ imp_congr_right fun _ ↦ forall_congr' fun w ↦
    imp_congr (iplLeftCtx_sat_iff M w hΓ) (iplRightCtx_sat_iff M w hΔ)

/-- Classical Kripke intuitionistic model over a preorder frame with atomic persistence. -/
def IsKripkeIntuitionisticModel (M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)) : Prop :=
  (∀ w : M.frame.World, modalAcc M w w) ∧
    (∀ w u v : M.frame.World, modalAcc M w u → modalAcc M u v → modalAcc M w v) ∧
    ∀ (w v : M.frame.World) (p : A), modalAcc M w v → w ∈ M.assign p → v ∈ M.assign p
/-- Every transitive Kripke intuitionistic model with atomic persistence is an intuitionistic model
in `iplFrameSemantics`. -/
theorem IsKripkeIntuitionisticModel.to_isIntuitionisticModel
    {M : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)}
    (hK : IsKripkeIntuitionisticModel M) : IsIntuitionisticModel M := by
  refine ⟨hK.1, fun w v φ ↦ ?_⟩
  induction φ generalizing w v with
  | atom p => exact fun hwv hsat ↦ hK.2.2 w v p hwv hsat
  | op o _ ih =>
      cases o with
      | and =>
          exact fun hwv h ↦
            ⟨ih ⟨0, Nat.zero_lt_two⟩ w v hwv h.1, ih ⟨1, Nat.one_lt_two⟩ w v hwv h.2⟩
      | or =>
          exact fun hwv h ↦
            h.imp (ih ⟨0, Nat.zero_lt_two⟩ w v hwv) (ih ⟨1, Nat.one_lt_two⟩ w v hwv)
      | imp => exact fun hwv hsat u hvu hφ ↦ hsat u (hK.2.1 w v u hwv hvu) hφ
      | bot => exact fun _ hsat ↦ False.elim hsat

@[reducible]
private def boolPreModel (A : Type u) (r : Bool → Bool → Prop) (val : Bool → Prop) :
    PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A) where
  frame :=
    { World := ULift.{u'} Bool
      rel := fun ⟨0, _⟩ ↦ { f | r (f ⟨0, Nat.zero_lt_two⟩).down (f ⟨1, Nat.one_lt_two⟩).down } }
  assign _ := { w | val w.down }
private theorem boolPreModel_isIntuitionisticModel (A : Type u) (r : Bool → Bool → Prop)
    (val : Bool → Prop) (hrefl : ∀ b, r b b) (htrans : ∀ a b c, r a b → r b c → r a c)
    (hpers : ∀ a b, r a b → val a → val b) :
    IsIntuitionisticModel (boolPreModel.{u, u'} A r val) :=
  IsKripkeIntuitionisticModel.to_isIntuitionisticModel
    ⟨fun w ↦ hrefl w.down, fun _ _ _ ↦ htrans _ _ _, fun _ _ _ ↦ hpers _ _⟩
private theorem constBoolPreModel_isIntuitionisticModel (A : Type u) (b : Prop) :
    IsIntuitionisticModel (boolPreModel.{u, u'} A (fun _ _ ↦ True) (fun _ ↦ b)) :=
  boolPreModel_isIntuitionisticModel A _ _ (fun _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial)
    (fun _ _ _ h ↦ h)
private def nonTransAtomPersPreModel (p : A) : PreModel.{u, 0, 0, 0} [2] (iplBotAlphabet A) where
  frame :=
    { World := Fin 3
      rel := fun ⟨0, _⟩ ↦ { f | (f ⟨0, Nat.zero_lt_two⟩).val ≤ (f ⟨1, Nat.one_lt_two⟩).val ∧
        (f ⟨1, Nat.one_lt_two⟩).val ≤ (f ⟨0, Nat.zero_lt_two⟩).val + 1 } }
  assign a := { w : Fin 3 | a = p ∧ w = 2 }
/-- Without transitivity of `R`, reflexivity and atomic persistence do not imply persistence of
`p → q` (`0 ⊩ p → q` and `0 R 1`, yet `1 ⊭ p → q`). -/
theorem atomPers_not_allPers_without_trans {p q : A} (hpq : p ≠ q) :
    ∃ M : PreModel.{u, 0, 0, 0} [2] (iplBotAlphabet A),
      (∀ w : M.frame.World, modalAcc M w w) ∧
      (∀ (w v : M.frame.World) (a : A), modalAcc M w v → w ∈ M.assign a → v ∈ M.assign a) ∧
      ∃ w v : M.frame.World, modalAcc M w v ∧
        iplExprSat M w (iplBotImp (.atom p) (.atom q)) ∧
        ¬ iplExprSat M v (iplBotImp (.atom p) (.atom q)) := by
  refine ⟨nonTransAtomPersPreModel p, ?_, ?_, (0 : Fin 3), (1 : Fin 3), ?_, ?_, ?_⟩
  · intro w; change w.val ≤ w.val ∧ w.val ≤ w.val + 1; omega
  · rintro w v a ⟨hwv, _⟩ ⟨rfl, rfl⟩
    refine ⟨rfl, Fin.ext ?_⟩; have hv : v.val < 3 := v.isLt; change 2 ≤ v.val at hwv; omega
  · change (0 : Nat) ≤ 1 ∧ (1 : Nat) ≤ 0 + 1; omega
  · rintro u ⟨_, hu⟩ ⟨_, rfl⟩; change (2 : Nat) ≤ 0 + 1 at hu; omega
  · intro h1
    have h12 : modalAcc (nonTransAtomPersPreModel p) (1 : Fin 3) (2 : Fin 3) := by
      change (1 : Nat) ≤ 2 ∧ (2 : Nat) ≤ 1 + 1; omega
    exact hpq (h1 (2 : Fin 3) h12 ⟨rfl, rfl⟩).1.symm
end IntuitionisticSemantics

/-! ### Symbolic Theory of Intuitionistic Satisfaction and Tractable Definability -/

section IPLTheory
/-- Fusion first-order language `modalFrameLang ⊗ iplBotAlphabet A`. -/
abbrev iplFusionLang (A : Type u) : FirstOrder.Language.{u, 0} :=
  fusionLang modalFrameLang (iplBotAlphabet A)

variable {A : Type u} {V : Type w}
/-- Free accessibility meta-atom `x R y` in `iplFusionLang A`. -/
def iplAccAtom (x y : V) : MetaFormula (iplFusionLang A) V :=
  .atom (L := iplFusionLang A) (FusionRel.frameRel ModalFrameRel.acc)
    ![.var (.inl x), .var (.inl y)]
/-- Free context-satisfaction meta-atom `(x : Γ)` in `iplFusionLang A`. -/
def iplSatCtx (x : V) (Γ : PropContext (iplBotAlphabet A)) : MetaFormula (iplFusionLang A) V :=
  satAtom (F := modalFrameLang) (P := iplBotAlphabet A) (.var x)
    (Γ.toFusionTerm (F := modalFrameLang))
/-- Free formula-satisfaction meta-atom `(x : φ)` in `iplFusionLang A`. -/
def iplSatForm (x : V) (φ : PropExpr (iplBotAlphabet A)) : MetaFormula (iplFusionLang A) V :=
  iplSatCtx x (.form φ)
/-- Tarskian realization of `iplAccAtom x y`. -/
@[simp] theorem realize_iplAccAtom {M : Type*} [(iplFusionLang A).Structure M] (v : V → M)
    (x y : V) : (iplAccAtom (A := A) x y).Realize v Fin.elim0 ↔
      Structure.RelMap (L := iplFusionLang A) (FusionRel.frameRel ModalFrameRel.acc)
        ![v x, v y] := by
  simp only [iplAccAtom, BoundedMetaFormula.realize_atom]
  refine iff_of_eq (congrArg _ ?_); ext i; fin_cases i <;> rfl
/-- Tarskian realization of `iplSatCtx x Γ`. -/
@[simp] theorem realize_iplSatCtx {M : Type*} [(iplFusionLang A).Structure M] (v : V → M) (x : V)
    (Γ : PropContext (iplBotAlphabet A)) : (iplSatCtx x Γ).Realize v Fin.elim0 ↔
      Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![v x, (Γ.toFusionTerm (F := modalFrameLang)).realize v] := realize_satAtom_iff v x Γ
/-- Tarskian realization of `iplSatForm x φ`. -/
@[simp] theorem realize_iplSatForm {M : Type*} [(iplFusionLang A).Structure M] (v : V → M) (x : V)
    (φ : PropExpr (iplBotAlphabet A)) : (iplSatForm x φ).Realize v Fin.elim0 ↔
      Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![v x, (φ.toFusionTerm (F := modalFrameLang)).realize v] :=
  realize_satAtom_iff v x (.form φ)
/-- Free variables of `iplAccAtom x y`. -/
@[simp] theorem freeVars_iplAccAtom (x y : V) : (iplAccAtom (A := A) x y).freeVars = {x, y} := by
  ext z; simp [iplAccAtom, Fin.exists_fin_two]
/-- Free variables of `satAtom (.var x) t` when `t` is closed (`termVars t = ∅`). -/
theorem freeVars_satAtom_closed (x : V) {t : (iplFusionLang A).Term V} (ht : termVars t = ∅) :
    (satAtom (F := modalFrameLang) (P := iplBotAlphabet A) (.var x) t).freeVars = {x} := by
  simp [ht]
/-- Free variables of `iplSatCtx x Γ`. -/
@[simp] theorem freeVars_iplSatCtx (x : V) (Γ : PropContext (iplBotAlphabet A)) :
    (iplSatCtx x Γ).freeVars = {x} :=
  freeVars_satAtom_closed x (termVars_propContext_toFusionTerm Γ)
/-- Free variables of `iplSatForm x φ`. -/
@[simp] theorem freeVars_iplSatForm (x : V) (φ : PropExpr (iplBotAlphabet A)) :
    (iplSatForm x φ).freeVars = {x} := freeVars_iplSatCtx x (.form φ)
/-- Bounded satisfaction atom `(w : c)` inside `BoundedMetaFormula (iplFusionLang A) V k`. -/
abbrev iplSatB {k : ℕ} (w c : (iplFusionLang A).Term (V ⊕ Fin k)) :
    BoundedMetaFormula (iplFusionLang A) V k := .atom (L := iplFusionLang A) FusionRel.sat ![w, c]
/-- Bounded accessibility atom `w R u` inside `BoundedMetaFormula (iplFusionLang A) V k`. -/
abbrev iplAccB {k : ℕ} (w u : (iplFusionLang A).Term (V ⊕ Fin k)) :
    BoundedMetaFormula (iplFusionLang A) V k :=
  .atom (L := iplFusionLang A) (FusionRel.frameRel ModalFrameRel.acc) ![w, u]
/-- Bound variable `i : Fin k` as an `(iplFusionLang A)`-term. -/
abbrev iplBVar {k : ℕ} (i : Fin k) : (iplFusionLang A).Term (V ⊕ Fin k) := .var (.inr i)
/-- Operator term constructor in `iplFusionLang A`. -/
abbrev iplOpTerm {k : ℕ} (o : IPLBotOp)
    (ts : Fin ((iplBotAlphabet A).opArity o) → (iplFusionLang A).Term (V ⊕ Fin k)) :
    (iplFusionLang A).Term (V ⊕ Fin k) := .func (L := iplFusionLang A) (FusionFunc.op o) ts
/-- Context constructor term in `iplFusionLang A`. -/
abbrev iplCtorTerm {k : ℕ} (c : IPLBotCtor)
    (ts : Fin ((iplBotAlphabet A).ctorArity c) → (iplFusionLang A).Term (V ⊕ Fin k)) :
    (iplFusionLang A).Term (V ⊕ Fin k) := .func (L := iplFusionLang A) (FusionFunc.ctor c) ts

/-- Forward conjunction clause `∀ w φ ψ, (w : φ ∧ ψ) ⇒ (w : φ) ∧ (w : ψ)`. -/
def iplAndFwd (A : Type u) (V : Type w) : MetaFormula (iplFusionLang A) V :=
  .all (.all (.all (.imp (iplSatB (iplBVar 0) (iplOpTerm .and ![iplBVar 1, iplBVar 2]))
    (.and (iplSatB (iplBVar 0) (iplBVar 1)) (iplSatB (iplBVar 0) (iplBVar 2))))))
/-- Backward conjunction clause `∀ w φ ψ, (w : φ) ∧ (w : ψ) ⇒ (w : φ ∧ ψ)`. -/
def iplAndBwd (A : Type u) (V : Type w) : MetaFormula (iplFusionLang A) V :=
  .all (.all (.all (.imp (.and (iplSatB (iplBVar 0) (iplBVar 1)) (iplSatB (iplBVar 0) (iplBVar 2)))
    (iplSatB (iplBVar 0) (iplOpTerm .and ![iplBVar 1, iplBVar 2])))))
/-- Forward disjunction clause `∀ w φ ψ, (w : φ ∨ ψ) ⇒ (w : φ) ∨ (w : ψ)`. -/
def iplOrFwd (A : Type u) (V : Type w) : MetaFormula (iplFusionLang A) V :=
  .all (.all (.all (.imp (iplSatB (iplBVar 0) (iplOpTerm .or ![iplBVar 1, iplBVar 2]))
    (.or (iplSatB (iplBVar 0) (iplBVar 1)) (iplSatB (iplBVar 0) (iplBVar 2))))))
/-- Backward disjunction clause `∀ w φ ψ, (w : φ) ∨ (w : ψ) ⇒ (w : φ ∨ ψ)`. -/
def iplOrBwd (A : Type u) (V : Type w) : MetaFormula (iplFusionLang A) V :=
  .all (.all (.all (.imp (.or (iplSatB (iplBVar 0) (iplBVar 1)) (iplSatB (iplBVar 0) (iplBVar 2)))
    (iplSatB (iplBVar 0) (iplOpTerm .or ![iplBVar 1, iplBVar 2])))))
/-- Forward falsum clause `∀ w, (w : ⊥) ⇒ ⊥`. -/
def iplBotFwd (A : Type u) (V : Type w) : MetaFormula (iplFusionLang A) V :=
  .all (.imp (iplSatB (iplBVar 0) (iplOpTerm .bot Fin.elim0)) .bot)
/-- Backward falsum clause `∀ w, ⊥ ⇒ (w : ⊥)`. -/
def iplBotBwd (A : Type u) (V : Type w) : MetaFormula (iplFusionLang A) V :=
  .all (.imp .bot (iplSatB (iplBVar 0) (iplOpTerm .bot Fin.elim0)))
/-- Forward implication clause `∀ x φ ψ, (x : φ → ψ) ⇒ ∀ y, (x R y ∧ (y : φ) ⇒ (y : ψ))`. -/
def iplImpFwd (A : Type u) (V : Type w) : MetaFormula (iplFusionLang A) V :=
  .all (.all (.all (.imp (iplSatB (iplBVar 0) (iplOpTerm .imp ![iplBVar 1, iplBVar 2]))
    (.all (.imp (.and (iplAccB (iplBVar 0) (iplBVar 3)) (iplSatB (iplBVar 3) (iplBVar 1)))
      (iplSatB (iplBVar 3) (iplBVar 2)))))))
/-- Backward implication clause `∀ x φ ψ, (∀ y, x R y ∧ (y : φ) ⇒ (y : ψ)) ⇒ (x : φ → ψ)`. -/
def iplImpBwd (A : Type u) (V : Type w) : MetaFormula (iplFusionLang A) V :=
  .all (.all (.all (.imp
    (.all (.imp (.and (iplAccB (iplBVar 0) (iplBVar 3)) (iplSatB (iplBVar 3) (iplBVar 1)))
      (iplSatB (iplBVar 3) (iplBVar 2))))
    (iplSatB (iplBVar 0) (iplOpTerm .imp ![iplBVar 1, iplBVar 2])))))
/-- Forward comma clause `∀ w Γ Δ, (w : Γ , Δ) ⇒ (w : Γ) ∧ (w : Δ)`. -/
def iplCommaFwd (A : Type u) (V : Type w) : MetaFormula (iplFusionLang A) V :=
  .all (.all (.all (.imp (iplSatB (iplBVar 0) (iplCtorTerm .comma ![iplBVar 1, iplBVar 2]))
    (.and (iplSatB (iplBVar 0) (iplBVar 1)) (iplSatB (iplBVar 0) (iplBVar 2))))))
/-- Backward comma clause `∀ w Γ Δ, (w : Γ) ∧ (w : Δ) ⇒ (w : Γ , Δ)`. -/
def iplCommaBwd (A : Type u) (V : Type w) : MetaFormula (iplFusionLang A) V :=
  .all (.all (.all (.imp (.and (iplSatB (iplBVar 0) (iplBVar 1)) (iplSatB (iplBVar 0) (iplBVar 2)))
    (iplSatB (iplBVar 0) (iplCtorTerm .comma ![iplBVar 1, iplBVar 2])))))
/-- Forward semicolon clause `∀ w Γ Δ, (w : Γ ; Δ) ⇒ (w : Γ) ∨ (w : Δ)`. -/
def iplSemiFwd (A : Type u) (V : Type w) : MetaFormula (iplFusionLang A) V :=
  .all (.all (.all (.imp (iplSatB (iplBVar 0) (iplCtorTerm .semi ![iplBVar 1, iplBVar 2]))
    (.or (iplSatB (iplBVar 0) (iplBVar 1)) (iplSatB (iplBVar 0) (iplBVar 2))))))
/-- Backward semicolon clause `∀ w Γ Δ, (w : Γ) ∨ (w : Δ) ⇒ (w : Γ ; Δ)`. -/
def iplSemiBwd (A : Type u) (V : Type w) : MetaFormula (iplFusionLang A) V :=
  .all (.all (.all (.imp (.or (iplSatB (iplBVar 0) (iplBVar 1)) (iplSatB (iplBVar 0) (iplBVar 2)))
    (iplSatB (iplBVar 0) (iplCtorTerm .semi ![iplBVar 1, iplBVar 2])))))
/-- Reflexivity sentence `∀ x, x R x` of `Ω_IPL`. -/
def iplReflAx (A : Type u) (V : Type w) : MetaFormula (iplFusionLang A) V :=
  .all (iplAccB (iplBVar 0) (iplBVar 0))
/-- Persistence sentence `∀ x y, x R y ⇒ ∀ z, (x : z) ⇒ (y : z)` of `Ω_IPL`. -/
def iplPersAx (A : Type u) (V : Type w) : MetaFormula (iplFusionLang A) V :=
  .all (.all (.imp (iplAccB (iplBVar 0) (iplBVar 1))
    (.all (.imp (iplSatB (iplBVar 0) (iplBVar 2)) (iplSatB (iplBVar 1) (iplBVar 2))))))
/-- Finite tractable first-order theory `Ω_IPL` defining intuitionistic frame semantics. -/
def iplTheory (A : Type u) (V : Type w) : Multiset (MetaFormula (iplFusionLang A) V) :=
  { iplAndFwd A V, iplAndBwd A V, iplOrFwd A V, iplOrBwd A V, iplBotFwd A V, iplBotBwd A V,
    iplImpFwd A V, iplImpBwd A V, iplCommaFwd A V, iplCommaBwd A V, iplSemiFwd A V,
    iplSemiBwd A V, iplReflAx A V, iplPersAx A V }
/-- Membership characterization for `iplTheory A V`. -/
theorem mem_iplTheory_iff {φ : MetaFormula (iplFusionLang A) V} :
    φ ∈ iplTheory A V ↔
      φ = iplAndFwd A V ∨ φ = iplAndBwd A V ∨ φ = iplOrFwd A V ∨ φ = iplOrBwd A V ∨
      φ = iplBotFwd A V ∨ φ = iplBotBwd A V ∨ φ = iplImpFwd A V ∨ φ = iplImpBwd A V ∨
      φ = iplCommaFwd A V ∨ φ = iplCommaBwd A V ∨ φ = iplSemiFwd A V ∨ φ = iplSemiBwd A V ∨
      φ = iplReflAx A V ∨ φ = iplPersAx A V := by simp [iplTheory]
/-- Every formula in `iplTheory A V` is a closed first-order sentence. -/
theorem iplTheory_sentences : ∀ φ ∈ iplTheory A V, φ.IsSentence := by
  intro φ hφ; rw [BoundedMetaFormula.isSentence_iff, mem_iplTheory_iff] at *
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    ext x; simp [iplBotAlphabet, iplAndFwd, iplAndBwd, iplOrFwd,
      iplOrBwd, iplBotFwd, iplBotBwd, iplImpFwd, iplImpBwd, iplCommaFwd, iplCommaBwd, iplSemiFwd,
      iplSemiBwd, iplReflAx, iplPersAx, iplSatB, iplAccB, iplBVar, iplOpTerm, iplCtorTerm,
      Fin.forall_fin_two]
/-- The symbolic theory `iplTheory A V` (`Ω_IPL`) is a tractable theory. -/
theorem iplTheory_isTractableTheory : IsTractableTheory (iplTheory A V) := by
  intro φ hφ; refine ⟨?_, iplTheory_sentences φ hφ⟩; rw [mem_iplTheory_iff] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl ⟨trivial, by simp, ⟨trivial, trivial⟩, by simp⟩
    | exact Or.inl ⟨⟨trivial, trivial⟩, by simp, trivial, by simp⟩
    | exact Or.inr ⟨trivial, by simp, ⟨trivial, trivial⟩, by simp⟩
    | exact Or.inl ⟨trivial, by simp, trivial, by simp⟩
    | exact Or.inl ⟨trivial, by simp, ⟨⟨trivial, trivial⟩, trivial⟩, by simp⟩
    | exact Or.inr ⟨⟨⟨trivial, trivial⟩, trivial⟩, by simp, trivial, by simp⟩
    | exact ⟨trivial, rfl⟩

private inductive IPLCarrier (W : Type u') (A : Type u) : Type (max u u')
  | world (u : W) | expr (φ : PropExpr (iplBotAlphabet A))
private def IPLCarrier.toWorld {W : Type u'} (w₀ : W) : IPLCarrier W A → W
  | .world u => u | .expr _ => w₀
private def IPLCarrier.toExpr {W : Type u'} : IPLCarrier W A → PropExpr (iplBotAlphabet A)
  | .world _ => iplBot | .expr φ => φ
@[instance_reducible]
private def iplCarrierStructure (M' : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A))
    (w₀ : M'.frame.World) : (iplFusionLang A).Structure (IPLCarrier M'.frame.World A) where
  funMap {_} f ts := match f with
    | FusionFunc.frameFunc e => Empty.elim e
    | FusionFunc.atom p => .expr (.atom p)
    | FusionFunc.op IPLBotOp.and =>
        .expr (iplBotAnd (ts ⟨0, Nat.zero_lt_two⟩).toExpr (ts ⟨1, Nat.one_lt_two⟩).toExpr)
    | FusionFunc.op IPLBotOp.or =>
        .expr (iplBotOr (ts ⟨0, Nat.zero_lt_two⟩).toExpr (ts ⟨1, Nat.one_lt_two⟩).toExpr)
    | FusionFunc.op IPLBotOp.imp =>
        .expr (iplBotImp (ts ⟨0, Nat.zero_lt_two⟩).toExpr (ts ⟨1, Nat.one_lt_two⟩).toExpr)
    | FusionFunc.op IPLBotOp.bot => .expr iplBot
    | FusionFunc.ctor IPLBotCtor.comma =>
        .expr (iplBotAnd (ts ⟨0, Nat.zero_lt_two⟩).toExpr (ts ⟨1, Nat.one_lt_two⟩).toExpr)
    | FusionFunc.ctor IPLBotCtor.semi =>
        .expr (iplBotOr (ts ⟨0, Nat.zero_lt_two⟩).toExpr (ts ⟨1, Nat.one_lt_two⟩).toExpr)
  RelMap {_} R ts := match R with
    | FusionRel.frameRel .acc =>
        modalAcc M' ((ts ⟨0, Nat.zero_lt_two⟩).toWorld w₀) ((ts ⟨1, Nat.one_lt_two⟩).toWorld w₀)
    | FusionRel.sat =>
        iplExprSat M' ((ts ⟨0, Nat.zero_lt_two⟩).toWorld w₀) (ts ⟨1, Nat.one_lt_two⟩).toExpr

private def closedTermToBotExpr : (iplFusionLang A).Term V → PropExpr (iplBotAlphabet A)
  | .var _ => iplBot
  | .func (FusionFunc.frameFunc e) _ => Empty.elim e
  | .func (FusionFunc.atom p) _ => .atom p
  | .func (FusionFunc.op IPLBotOp.and) ts => iplBotAnd
      (closedTermToBotExpr (ts ⟨0, Nat.zero_lt_two⟩))
      (closedTermToBotExpr (ts ⟨1, Nat.one_lt_two⟩))
  | .func (FusionFunc.op IPLBotOp.or) ts => iplBotOr
      (closedTermToBotExpr (ts ⟨0, Nat.zero_lt_two⟩))
      (closedTermToBotExpr (ts ⟨1, Nat.one_lt_two⟩))
  | .func (FusionFunc.op IPLBotOp.imp) ts => iplBotImp
      (closedTermToBotExpr (ts ⟨0, Nat.zero_lt_two⟩))
      (closedTermToBotExpr (ts ⟨1, Nat.one_lt_two⟩))
  | .func (FusionFunc.op IPLBotOp.bot) _ => iplBot
  | .func (FusionFunc.ctor IPLBotCtor.comma) ts => iplBotAnd
      (closedTermToBotExpr (ts ⟨0, Nat.zero_lt_two⟩))
      (closedTermToBotExpr (ts ⟨1, Nat.one_lt_two⟩))
  | .func (FusionFunc.ctor IPLBotCtor.semi) ts => iplBotOr
      (closedTermToBotExpr (ts ⟨0, Nat.zero_lt_two⟩))
      (closedTermToBotExpr (ts ⟨1, Nat.one_lt_two⟩))
private theorem closedTermToBotExpr_propExpr (V : Type w) (φ : PropExpr (iplBotAlphabet A)) :
    closedTermToBotExpr (φ.toFusionTerm (F := modalFrameLang) (α := V)) = φ := by
  induction φ with
  | atom _ => rfl
  | op o _ ih =>
      rw [PropExpr.toFusionTerm_op]
      cases o <;> simp only [closedTermToBotExpr, iplBot, ih]
      · exact congrArg (PropExpr.op (P := iplBotAlphabet A) .and)
          (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
      · exact congrArg (PropExpr.op (P := iplBotAlphabet A) .or)
          (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
      · exact congrArg (PropExpr.op (P := iplBotAlphabet A) .imp)
          (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
      · exact congrArg (PropExpr.op (P := iplBotAlphabet A) .bot) (funext fun i ↦ Fin.elim0 i)
private theorem iplExprSat_closedTermToBotExpr_context (V : Type w)
    (M' : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)) (w : M'.frame.World)
    (Γ : PropContext (iplBotAlphabet A)) :
    iplExprSat M' w (closedTermToBotExpr (Γ.toFusionTerm (F := modalFrameLang) (α := V))) ↔
      iplContextSat M' w Γ := by
  induction Γ with
  | form φ => rw [PropContext.toFusionTerm_form, closedTermToBotExpr_propExpr]; exact Iff.rfl
  | ctor c _ ih =>
      cases c with
      | comma => exact and_congr (ih ⟨0, Nat.zero_lt_two⟩) (ih ⟨1, Nat.one_lt_two⟩)
      | semi => exact or_congr (ih ⟨0, Nat.zero_lt_two⟩) (ih ⟨1, Nat.one_lt_two⟩)
private theorem termVars_sub_empty {n : ℕ} {f : (iplFusionLang A).Functions n}
    {ts : Fin n → (iplFusionLang A).Term V} (ht : termVars (Term.func f ts) = ∅) (i : Fin n) :
    termVars (ts i) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have hm : x ∈ termVars (Term.func f ts) := Set.mem_iUnion.mpr ⟨i, hx⟩; rw [ht] at hm; exact hm
private theorem iplCarrier_realize_closedTerm (M' : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A))
    (w₀ : M'.frame.World) (v : V → IPLCarrier M'.frame.World A) {t : (iplFusionLang A).Term V}
    (ht : termVars t = ∅) :
    @Term.realize (iplFusionLang A) (IPLCarrier M'.frame.World A)
      (iplCarrierStructure M' w₀) V v t = .expr (closedTermToBotExpr t) := by
  let _ : (iplFusionLang A).Structure (IPLCarrier M'.frame.World A) := iplCarrierStructure M' w₀
  induction t with
  | var x =>
      have hx : x ∈ termVars (Term.var (L := iplFusionLang A) x) := Set.mem_singleton x
      rw [ht] at hx; exact False.elim hx
  | func f ts ih =>
      cases f with
      | frameFunc e => exact Empty.elim e
      | atom _ => rfl
      | op o => cases o <;> simp only [Term.realize_func, closedTermToBotExpr,
          ih _ (termVars_sub_empty ht _)] <;> rfl
      | ctor c => cases c <;> simp only [Term.realize_func, closedTermToBotExpr,
          ih _ (termVars_sub_empty ht _)] <;> rfl

section RealizeBounded
variable {M : Type*} [(iplFusionLang A).Structure M] {k : ℕ} (v : V → M) (xs : Fin k → M)
  (t₁ t₂ : (iplFusionLang A).Term (V ⊕ Fin k))
private theorem realize_iplSatB : (iplSatB t₁ t₂).Realize v xs ↔ Structure.RelMap
    (L := iplFusionLang A) FusionRel.sat ![t₁.realize (Sum.elim v xs),
      t₂.realize (Sum.elim v xs)] := by
  simp only [iplSatB, BoundedMetaFormula.realize_atom]
  refine iff_of_eq (congrArg _ ?_); ext i; fin_cases i <;> rfl
private theorem realize_iplAccB : (iplAccB t₁ t₂).Realize v xs ↔ Structure.RelMap
    (L := iplFusionLang A) (FusionRel.frameRel .acc) ![t₁.realize (Sum.elim v xs),
      t₂.realize (Sum.elim v xs)] := by
  simp only [iplAccB, BoundedMetaFormula.realize_atom]
  refine iff_of_eq (congrArg _ ?_); ext i; fin_cases i <;> rfl
private theorem realize_iplOp_and : (iplOpTerm (A := A) .and ![t₁, t₂]).realize (Sum.elim v xs) =
    Structure.funMap (L := iplFusionLang A) (FusionFunc.op (P := iplBotAlphabet A) .and)
      ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  dsimp only [iplOpTerm, Term.realize]; congr 1; ext i; fin_cases i <;> rfl
private theorem realize_iplOp_or : (iplOpTerm (A := A) .or ![t₁, t₂]).realize (Sum.elim v xs) =
    Structure.funMap (L := iplFusionLang A) (FusionFunc.op (P := iplBotAlphabet A) .or)
      ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  dsimp only [iplOpTerm, Term.realize]; congr 1; ext i; fin_cases i <;> rfl
private theorem realize_iplOp_imp : (iplOpTerm (A := A) .imp ![t₁, t₂]).realize (Sum.elim v xs) =
    Structure.funMap (L := iplFusionLang A) (FusionFunc.op (P := iplBotAlphabet A) .imp)
      ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  dsimp only [iplOpTerm, Term.realize]; congr 1; ext i; fin_cases i <;> rfl
private theorem realize_iplOp_bot :
    (iplOpTerm (A := A) .bot Fin.elim0).realize (Sum.elim v xs) = Structure.funMap
      (L := iplFusionLang A) (FusionFunc.op (P := iplBotAlphabet A) .bot) Fin.elim0 := by
  dsimp only [iplOpTerm, Term.realize]; congr 1; exact funext fun i ↦ Fin.elim0 i
private theorem realize_iplCtor_comma :
    (iplCtorTerm (A := A) .comma ![t₁, t₂]).realize (Sum.elim v xs) = Structure.funMap
      (L := iplFusionLang A) (FusionFunc.ctor (P := iplBotAlphabet A) .comma)
      ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  dsimp only [iplCtorTerm, Term.realize]; congr 1; ext i; fin_cases i <;> rfl
private theorem realize_iplCtor_semi :
    (iplCtorTerm (A := A) .semi ![t₁, t₂]).realize (Sum.elim v xs) = Structure.funMap
      (L := iplFusionLang A) (FusionFunc.ctor (P := iplBotAlphabet A) .semi)
      ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  dsimp only [iplCtorTerm, Term.realize]; congr 1; ext i; fin_cases i <;> rfl
end RealizeBounded

section SnocHelpers
variable {α : Type*} (a b c d : α)
private abbrev snoc1 := Fin.snoc (α := fun _ ↦ α) Fin.elim0 a
private abbrev snoc2 := Fin.snoc (α := fun _ ↦ α) (snoc1 a) b
private abbrev snoc3 := Fin.snoc (α := fun _ ↦ α) (snoc2 a b) c
private abbrev snoc4 := Fin.snoc (α := fun _ ↦ α) (snoc3 a b c) d
private theorem iplSnoc1_0 : snoc1 a 0 = a := rfl
private theorem iplSnoc2_0 : snoc2 a b 0 = a := rfl
private theorem iplSnoc2_1 : snoc2 a b 1 = b := rfl
private theorem iplSnoc3_0 : snoc3 a b c 0 = a := rfl
private theorem iplSnoc3_1 : snoc3 a b c 1 = b := rfl
private theorem iplSnoc3_2 : snoc3 a b c 2 = c := rfl
private theorem iplSnoc4_0 : snoc4 a b c d 0 = a := rfl
private theorem iplSnoc4_1 : snoc4 a b c d 1 = b := rfl
private theorem iplSnoc4_2 : snoc4 a b c d 2 = c := rfl
private theorem iplSnoc4_3 : snoc4 a b c d 3 = d := rfl
end SnocHelpers

private theorem iplCarrier_realizes_theory {M' : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)}
    (hM' : IsIntuitionisticModel M') (w₀ : M'.frame.World)
    (v : V → IPLCarrier M'.frame.World A) :
    ∀ φ ∈ iplTheory A V,
      @BoundedMetaFormula.Realize (iplFusionLang A) V (IPLCarrier M'.frame.World A)
        (iplCarrierStructure M' w₀) v 0 Fin.elim0 φ := by
  let _ : (iplFusionLang A).Structure (IPLCarrier M'.frame.World A) := iplCarrierStructure M' w₀
  intro φ hφ; rw [mem_iplTheory_iff] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [iplAndFwd, iplAndBwd, iplOrFwd, iplOrBwd, iplBotFwd, iplBotBwd, iplImpFwd,
      iplImpBwd, iplCommaFwd, iplCommaBwd, iplSemiFwd, iplSemiBwd, iplReflAx, iplPersAx,
      BoundedMetaFormula.realize_all, BoundedMetaFormula.realize_imp,
      BoundedMetaFormula.realize_and, BoundedMetaFormula.realize_or, BoundedMetaFormula.realize_bot,
      realize_iplSatB, realize_iplAccB, realize_iplOp_and, realize_iplOp_or, realize_iplOp_imp,
      realize_iplOp_bot, realize_iplCtor_comma, realize_iplCtor_semi, iplBVar, Term.realize_var,
      Sum.elim_inr, iplSnoc1_0, iplSnoc2_0, iplSnoc2_1, iplSnoc3_0, iplSnoc3_1, iplSnoc3_2,
      iplSnoc4_0, iplSnoc4_1, iplSnoc4_2, iplSnoc4_3]
    try exact fun _ _ _ h ↦ h
  · exact fun _ h ↦ h
  · exact fun _ h ↦ False.elim h
  · exact fun _ _ _ h d ⟨had, hdb⟩ ↦ h (d.toWorld w₀) had hdb
  · exact fun _ _ _ h u hau hub ↦ h (.world u) ⟨hau, hub⟩
  · exact fun a ↦ hM'.refl (a.toWorld w₀)
  · exact fun _ _ hab _ hac ↦ hM'.pers hab hac

@[reducible]
private def extractIPLPreModel {M : Type u'} [(iplFusionLang A).Structure M] :
    PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A) where
  frame :=
    { World := M
      rel := fun ⟨0, _⟩ ↦
        { f | Structure.RelMap (L := iplFusionLang A) (FusionRel.frameRel ModalFrameRel.acc) f } }
  assign p :=
    { w | Structure.RelMap (L := iplFusionLang A) FusionRel.sat
      ![w, Structure.funMap (L := iplFusionLang A) (FusionFunc.atom p) Fin.elim0] }
private theorem extractIPL_modalAcc_iff {M : Type u'} [(iplFusionLang A).Structure M] (w u : M) :
    Structure.RelMap (L := iplFusionLang A) (FusionRel.frameRel ModalFrameRel.acc) ![w, u] ↔
      modalAcc (extractIPLPreModel (A := A) (M := M)) w u :=
  iff_of_eq (congrArg _ (by ext i; fin_cases i <;> rfl))
private theorem fin2_eq_vec {α : Type*} (f : Fin 2 → α) :
    f = ![f ⟨0, Nat.zero_lt_two⟩, f ⟨1, Nat.one_lt_two⟩] := by ext i; fin_cases i <;> rfl

private theorem extractIPL_closedTerm_iff {M : Type u'} [(iplFusionLang A).Structure M]
    (v : V → M) (hΩ : ∀ φ ∈ iplTheory A V, φ.Realize v Fin.elim0)
    (w : M) {t : (iplFusionLang A).Term V} (ht : termVars t = ∅) :
    Structure.RelMap (L := iplFusionLang A) FusionRel.sat ![w, t.realize v] ↔
      iplExprSat (extractIPLPreModel (A := A) (M := M)) w (closedTermToBotExpr t) := by
  have hAndF := hΩ (iplAndFwd A V) (by simp [iplTheory])
  have hAndB := hΩ (iplAndBwd A V) (by simp [iplTheory])
  have hOrF := hΩ (iplOrFwd A V) (by simp [iplTheory])
  have hOrB := hΩ (iplOrBwd A V) (by simp [iplTheory])
  have hBotF := hΩ (iplBotFwd A V) (by simp [iplTheory])
  have hBotB := hΩ (iplBotBwd A V) (by simp [iplTheory])
  have hImpF := hΩ (iplImpFwd A V) (by simp [iplTheory])
  have hImpB := hΩ (iplImpBwd A V) (by simp [iplTheory])
  have hCommaF := hΩ (iplCommaFwd A V) (by simp [iplTheory])
  have hCommaB := hΩ (iplCommaBwd A V) (by simp [iplTheory])
  have hSemiF := hΩ (iplSemiFwd A V) (by simp [iplTheory])
  have hSemiB := hΩ (iplSemiBwd A V) (by simp [iplTheory])
  simp only [iplAndFwd, iplAndBwd, iplOrFwd, iplOrBwd, iplBotFwd, iplBotBwd, iplImpFwd, iplImpBwd,
    iplCommaFwd, iplCommaBwd, iplSemiFwd, iplSemiBwd, BoundedMetaFormula.realize_all,
    BoundedMetaFormula.realize_imp, BoundedMetaFormula.realize_and, BoundedMetaFormula.realize_or,
    BoundedMetaFormula.realize_bot, realize_iplSatB, realize_iplAccB, realize_iplOp_and,
    realize_iplOp_or, realize_iplOp_imp, realize_iplOp_bot, realize_iplCtor_comma,
    realize_iplCtor_semi, iplBVar, Term.realize_var, Sum.elim_inr, iplSnoc1_0, iplSnoc3_0,
    iplSnoc3_1, iplSnoc3_2, iplSnoc4_0, iplSnoc4_1, iplSnoc4_2, iplSnoc4_3]
    at hAndF hAndB hOrF hOrB hBotF hBotB hImpF hImpB hCommaF hCommaB hSemiF hSemiB
  induction t generalizing w with
  | var x =>
      have hx : x ∈ termVars (Term.var (L := iplFusionLang A) x) := Set.mem_singleton x
      rw [ht] at hx; exact False.elim hx
  | func f ts ih =>
      cases f with
      | frameFunc e => exact Empty.elim e
      | atom _ =>
          have he : (fun i : Fin 0 ↦ (ts i).realize v) = Fin.elim0 := funext fun i ↦ Fin.elim0 i
          simp only [Term.realize_func, he, closedTermToBotExpr]; rfl
      | op o =>
          cases o with
          | and =>
              let a := (ts ⟨0, Nat.zero_lt_two⟩).realize v
              let b := (ts ⟨1, Nat.one_lt_two⟩).realize v
              have hargs : (fun i ↦ (ts i).realize v) = ![a, b] := fin2_eq_vec _
              simpa only [Term.realize_func, hargs, Iff.intro (hAndF w a b) (hAndB w a b),
                closedTermToBotExpr, iplExprSat_and] using
                and_congr (ih ⟨0, Nat.zero_lt_two⟩ w (termVars_sub_empty ht _))
                  (ih ⟨1, Nat.one_lt_two⟩ w (termVars_sub_empty ht _))
          | or =>
              let a := (ts ⟨0, Nat.zero_lt_two⟩).realize v
              let b := (ts ⟨1, Nat.one_lt_two⟩).realize v
              have hargs : (fun i ↦ (ts i).realize v) = ![a, b] := fin2_eq_vec _
              simpa only [Term.realize_func, hargs, Iff.intro (hOrF w a b) (hOrB w a b),
                closedTermToBotExpr, iplExprSat_or] using
                or_congr (ih ⟨0, Nat.zero_lt_two⟩ w (termVars_sub_empty ht _))
                  (ih ⟨1, Nat.one_lt_two⟩ w (termVars_sub_empty ht _))
          | imp =>
              let a := (ts ⟨0, Nat.zero_lt_two⟩).realize v
              let b := (ts ⟨1, Nat.one_lt_two⟩).realize v
              have hargs : (fun i ↦ (ts i).realize v) = ![a, b] := fin2_eq_vec _
              simp only [Term.realize_func, hargs, Iff.intro (hImpF w a b) (hImpB w a b),
                closedTermToBotExpr]
              refine forall_congr' fun u ↦ ?_; rw [and_imp]
              exact imp_congr (extractIPL_modalAcc_iff w u)
                (imp_congr (ih ⟨0, Nat.zero_lt_two⟩ u (termVars_sub_empty ht _))
                  (ih ⟨1, Nat.one_lt_two⟩ u (termVars_sub_empty ht _)))
          | bot =>
              have he : (fun i ↦ (ts i).realize v) = Fin.elim0 := funext fun i ↦ Fin.elim0 i
              simpa only [Term.realize_func, he, closedTermToBotExpr, iplExprSat_bot] using
                Iff.intro (hBotF w) (hBotB w)
      | ctor c =>
          cases c with
          | comma =>
              let a := (ts ⟨0, Nat.zero_lt_two⟩).realize v
              let b := (ts ⟨1, Nat.one_lt_two⟩).realize v
              have hargs : (fun i ↦ (ts i).realize v) = ![a, b] := fin2_eq_vec _
              simpa only [Term.realize_func, hargs, Iff.intro (hCommaF w a b) (hCommaB w a b),
                closedTermToBotExpr, iplExprSat_and] using
                and_congr (ih ⟨0, Nat.zero_lt_two⟩ w (termVars_sub_empty ht _))
                  (ih ⟨1, Nat.one_lt_two⟩ w (termVars_sub_empty ht _))
          | semi =>
              let a := (ts ⟨0, Nat.zero_lt_two⟩).realize v
              let b := (ts ⟨1, Nat.one_lt_two⟩).realize v
              have hargs : (fun i ↦ (ts i).realize v) = ![a, b] := fin2_eq_vec _
              simpa only [Term.realize_func, hargs, Iff.intro (hSemiF w a b) (hSemiB w a b),
                closedTermToBotExpr, iplExprSat_or] using
                or_congr (ih ⟨0, Nat.zero_lt_two⟩ w (termVars_sub_empty ht _))
                  (ih ⟨1, Nat.one_lt_two⟩ w (termVars_sub_empty ht _))

private theorem extractIPL_expr_iff {M : Type u'} [(iplFusionLang A).Structure M] (v : V → M)
    (hΩ : ∀ φ ∈ iplTheory A V, φ.Realize v Fin.elim0) (w : M) (φ : PropExpr (iplBotAlphabet A)) :
    Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![w, (φ.toFusionTerm (F := modalFrameLang)).realize v] ↔
      iplExprSat (extractIPLPreModel (A := A) (M := M)) w φ := by
  have h := extractIPL_closedTerm_iff v hΩ w (termVars_propExpr_toFusionTerm (α := V) φ)
  rwa [closedTermToBotExpr_propExpr V φ] at h
private theorem extractIPL_context_iff {M : Type u'} [(iplFusionLang A).Structure M] (v : V → M)
    (hΩ : ∀ φ ∈ iplTheory A V, φ.Realize v Fin.elim0) (w : M)
    (Γ : PropContext (iplBotAlphabet A)) :
    Structure.RelMap (L := iplFusionLang A) FusionRel.sat
        ![w, (Γ.toFusionTerm (F := modalFrameLang)).realize v] ↔
      iplContextSat (extractIPLPreModel (A := A) (M := M)) w Γ :=
  (extractIPL_closedTerm_iff v hΩ w (termVars_propContext_toFusionTerm (α := V) Γ)).trans
    (iplExprSat_closedTermToBotExpr_context V (extractIPLPreModel (A := A) (M := M)) w Γ)
private theorem extractIPL_isIntuitionisticModel {M : Type u'} [(iplFusionLang A).Structure M]
    (v : V → M) (hΩ : ∀ φ ∈ iplTheory A V, φ.Realize v Fin.elim0) :
    IsIntuitionisticModel (extractIPLPreModel (A := A) (M := M)) := by
  have hRefl := hΩ (iplReflAx A V) (by simp [iplTheory])
  have hPers := hΩ (iplPersAx A V) (by simp [iplTheory])
  simp only [iplReflAx, iplPersAx, BoundedMetaFormula.realize_all, BoundedMetaFormula.realize_imp,
    realize_iplAccB, realize_iplSatB, iplBVar, Term.realize_var, Sum.elim_inr, iplSnoc1_0,
    iplSnoc2_0, iplSnoc2_1, iplSnoc3_0, iplSnoc3_1, iplSnoc3_2] at hRefl hPers
  exact ⟨fun w ↦ (extractIPL_modalAcc_iff w w).mp (hRefl w), fun w u φ hwu hsat ↦
    (extractIPL_expr_iff v hΩ u φ).mp (hPers w u ((extractIPL_modalAcc_iff w u).mpr hwu)
      ((φ.toFusionTerm (F := modalFrameLang)).realize v)
      ((extractIPL_expr_iff v hΩ w φ).mpr hsat))⟩

/-- The symbolic theory `iplTheory A V` (`Ω_IPL`) defines `iplFrameSemantics A`. -/
theorem iplTheory_defines_iplFrameSemantics (A : Type u) (V : Type w) :
    DefinesSemantics (iplTheory A V) (iplFrameSemantics.{u, max u w} A) := by
  refine ⟨iplTheory_sentences, fun x Γ Δ ↦ ⟨fun hmc M' hM' w hΓ ↦ ?_, fun hval M _ _ v hsat ↦ ?_⟩⟩
  · let M := IPLCarrier M'.frame.World A
    let _ : Nonempty M := ⟨.world w⟩
    let _ : (iplFusionLang A).Structure M := iplCarrierStructure M' w
    let v : V → M := fun _ ↦ .world w
    have hsat : ∀ φ ∈ iplTheory A V + {satAtom (.var x) Γ.toFusionTerm},
        φ.Realize v Fin.elim0 := fun φ hφ ↦
      (Multiset.mem_add.mp hφ).elim (iplCarrier_realizes_theory hM' w v φ) fun h1 ↦ by
        rw [Multiset.mem_singleton.mp h1, realize_satAtom_iff,
          iplCarrier_realize_closedTerm M' w v (termVars_propContext_toFusionTerm Γ)]
        exact (iplExprSat_closedTermToBotExpr_context V M' w Γ).mpr hΓ
    rcases (metaConsequence_def _ _).mp hmc M v hsat with ⟨ψ, hψ, hψ_sat⟩
    rw [Multiset.mem_singleton.mp hψ, realize_satAtom_iff,
      iplCarrier_realize_closedTerm M' w v (termVars_propContext_toFusionTerm Δ)] at hψ_sat
    exact (iplExprSat_closedTermToBotExpr_context V M' w Δ).mp hψ_sat
  · have hΩ : ∀ φ ∈ iplTheory A V, φ.Realize v Fin.elim0 := fun φ hφ ↦
      hsat φ (Multiset.mem_add.mpr (Or.inl hφ))
    have hΓ := (realize_satAtom_iff v x Γ).mp
      (hsat _ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))))
    have hΔ' := hval (extractIPLPreModel (A := A) (M := M))
      (extractIPL_isIntuitionisticModel v hΩ) (v x) ((extractIPL_context_iff v hΩ (v x) Γ).mp hΓ)
    exact ⟨satAtom (.var x) Δ.toFusionTerm, Multiset.mem_singleton_self _,
      (realize_satAtom_iff v x Δ).mpr ((extractIPL_context_iff v hΩ (v x) Δ).mpr hΔ')⟩
/-- `iplFrameSemantics A` is a tractable semantics, witnessed by `iplTheory A V`. -/
theorem iplFrameSemantics_isTractableSemantics (A : Type u) (V : Type w) :
    IsTractableSemantics (F := modalFrameLang) V (iplFrameSemantics.{u, max u w} A) :=
  ⟨iplTheory A V, iplTheory_isTractableTheory, iplTheory_defines_iplFrameSemantics A V⟩
/-- Soundness and completeness of `R(Ω_IPL)` for `iplFrameSemantics A`. -/
theorem iplFrameSemantics_valid_iff_relationalCalculus [Countable A] [Countable V] [Infinite V]
    (x : V) (Γ Δ : PropContext (iplBotAlphabet A)) :
    (iplFrameSemantics.{u, max u w} A).Valid Γ Δ ↔
      RelationalCalculusProves (iplTheory A V) {iplSatCtx x Γ} {iplSatCtx x Δ} :=
  relationalCalculus_sound_complete iplTheory_isTractableTheory
    (iplTheory_defines_iplFrameSemantics A V) x Γ Δ
end IPLTheory

/-! ### Failure of Excluded Middle and Soundness of Intuitionistic Sequent Calculi -/

section ExcludedMiddleAndSoundness
variable {A : Type u} {V : Type w}
/-- Symbolic reduction equivalence for *tertium non datur* (`u ≠ w`). -/
theorem lem_reduction_iff_meta {u₀ w₀ : V} (huw : u₀ ≠ w₀) (φ : PropExpr (iplBotAlphabet A)) :
    MetaConsequence (iplTheory A V + {iplAccAtom w₀ u₀, iplSatForm u₀ φ})
        {iplSatForm w₀ φ, .bot} ↔
      MetaConsequence (iplTheory A V) {iplSatForm w₀ (iplBotOr φ (iplBotImp φ iplBot))} := by
  classical
  constructor
  · intro hL M _ _ val hΩ
    refine ⟨iplSatForm w₀ (iplBotOr φ (iplBotImp φ iplBot)), Multiset.mem_singleton_self _, ?_⟩
    rw [realize_iplSatForm, extractIPL_expr_iff val hΩ, iplExprSat_or, iplExprSat_imp]
    by_cases hφw : iplExprSat (extractIPLPreModel (A := A) (M := M)) (val w₀) φ
    · exact Or.inl hφw
    · refine Or.inr fun a hwa hφa ↦ ?_
      let val' : V → M := Function.update val u₀ a
      have hΩ' : ∀ χ ∈ iplTheory A V, χ.Realize val' Fin.elim0 := fun χ hχ ↦
        (BoundedMetaFormula.realize_congr_freeVars χ
          (fun z hz ↦ by have hs : χ.freeVars = ∅ := iplTheory_sentences χ hχ; rw [hs] at hz
                         exact False.elim hz) Fin.elim0).mpr (hΩ χ hχ)
      have hprem : ∀ χ ∈ iplTheory A V + {iplAccAtom w₀ u₀, iplSatForm u₀ φ},
          χ.Realize val' Fin.elim0 := fun χ hχ ↦ by
        rcases Multiset.mem_add.mp hχ with h1 | h2
        · exact hΩ' χ h1
        · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2
          rcases h2 with rfl | rfl
          · rw [realize_iplAccAtom, extractIPL_modalAcc_iff]
            simpa only [val', Function.update_of_ne huw.symm, Function.update_self] using hwa
          · rw [realize_iplSatForm, extractIPL_expr_iff val' hΩ']
            simpa only [val', Function.update_self] using hφa
      rcases (metaConsequence_def _ _).mp hL M val' hprem with ⟨ψ, hψ, hψ_sat⟩
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hψ
      rcases hψ with rfl | rfl
      · rw [realize_iplSatForm, extractIPL_expr_iff val' hΩ'] at hψ_sat
        simp only [val', Function.update_of_ne huw.symm] at hψ_sat; exact hφw hψ_sat
      · exact hψ_sat
  · intro hR M _ _ val hsat
    have hΩ : ∀ χ ∈ iplTheory A V, χ.Realize val Fin.elim0 := fun χ hχ ↦
      hsat χ (Multiset.mem_add.mpr (Or.inl hχ))
    rcases (metaConsequence_def _ _).mp hR M val hΩ with ⟨ψ, hψ, hψ_sat⟩
    rw [Multiset.mem_singleton.mp hψ, realize_iplSatForm, extractIPL_expr_iff val hΩ,
      iplExprSat_or, iplExprSat_imp] at hψ_sat
    rcases hψ_sat with hφw | himp
    · exact ⟨iplSatForm w₀ φ, by simp,
        (realize_iplSatForm val w₀ φ).mpr ((extractIPL_expr_iff val hΩ (val w₀) φ).mpr hφw)⟩
    · have hacc := (extractIPL_modalAcc_iff (val w₀) (val u₀)).mp
        ((realize_iplAccAtom val w₀ u₀).mp
          (hsat (iplAccAtom w₀ u₀) (Multiset.mem_add.mpr (Or.inr (by simp)))))
      have hφu := (extractIPL_expr_iff val hΩ (val u₀) φ).mp
        ((realize_iplSatForm val u₀ φ).mp
          (hsat (iplSatForm u₀ φ) (Multiset.mem_add.mpr (Or.inr (by simp)))))
      exact False.elim (himp (val u₀) hacc hφu)
/-- Syntactic `G3c` counterpart of `lem_reduction_iff_meta` for `u ≠ w`. -/
theorem lem_reduction_iff_g3c [Countable A] [Countable V] [Infinite V] {u₀ w₀ : V} (huw : u₀ ≠ w₀)
    (φ : PropExpr (iplBotAlphabet A)) :
    G3cProves (iplTheory A V + {iplAccAtom w₀ u₀, iplSatForm u₀ φ}) {iplSatForm w₀ φ, .bot} ↔
      G3cProves (iplTheory A V) {iplSatForm w₀ (iplBotOr φ (iplBotImp φ iplBot))} := by
  rw [g3cProves_iff_metaConsequence, g3cProves_iff_metaConsequence]
  exact lem_reduction_iff_meta huw φ
/-- Excluded middle `p ∨ (p → ⊥)` is invalid in `iplFrameSemantics A`. -/
theorem lem_invalid_iplFrameSemantics (p : A) :
    ¬ (iplFrameSemantics.{u, u'} A).Valid (.form iplBotTop)
        (.form (iplBotOr (.atom p) (iplBotImp (.atom p) iplBot))) := by
  intro hval
  let K := boolPreModel.{u, u'} A (fun a b ↦ a = true → b = true) (· = true)
  have hK := boolPreModel_isIntuitionisticModel.{u, u'} A
    (fun a b ↦ a = true → b = true) (· = true)
    (fun _ ↦ id) (fun _ _ _ h₁ h₂ hw ↦ h₂ (h₁ hw)) (fun _ _ hwv hw ↦ hwv hw)
  rcases hval K hK (ULift.up false) (fun _ _ h ↦ h) with hp | hn
  · exact Bool.false_ne_true hp
  · exact hn (ULift.up true) (fun _ ↦ rfl) rfl
/-- The reduced meta-sequent `Ω_IPL, w R u, (u : p) ▷ (w : p), ⊥` (`u ≠ w`) is invalid. -/
theorem lem_unprovable_meta {u₀ w₀ : V} (huw : u₀ ≠ w₀) (p : A) :
    ¬ MetaConsequence (iplTheory A V + {iplAccAtom w₀ u₀, iplSatForm u₀ (.atom p)})
        {iplSatForm w₀ (.atom p), .bot} := by
  rw [lem_reduction_iff_meta huw (.atom p)]; intro hmc
  have hmc' : MetaConsequence
      (iplTheory A V + {satAtom (.var w₀) ((.form iplBotTop : PropContext _).toFusionTerm)})
      {satAtom (.var w₀)
        ((.form (iplBotOr (.atom p) (iplBotImp (.atom p) iplBot)) : PropContext _).toFusionTerm)} :=
    fun M _ _ val hsat ↦ hmc M val fun χ hχ ↦ hsat χ (Multiset.mem_add.mpr (Or.inl hχ))
  exact lem_invalid_iplFrameSemantics.{u, max u w} p
    (((iplTheory_defines_iplFrameSemantics A V).2 w₀ _ _).mp hmc')
/-- The reduced meta-sequent `Ω_IPL, w R u, (u : p) ▷ (w : p), ⊥` (`u ≠ w`) is unprovable in
`G3c`. -/
theorem lem_unprovable_g3c {u₀ w₀ : V} (huw : u₀ ≠ w₀) (p : A) :
    ¬ G3cProves (iplTheory A V + {iplAccAtom w₀ u₀, iplSatForm u₀ (.atom p)})
        {iplSatForm w₀ (.atom p), .bot} := fun h ↦ lem_unprovable_meta huw p h.sound
/-- Soundness of `LJ⁺` with respect to `iplFrameSemantics`. -/
theorem LJPlusProves.sound_ipl {Γ Δ : PropContext (iplAlphabet A)}
    (h : LJPlusProves Γ Δ) : IPLSequentValid.{u, u'} Γ Δ := by
  intro M hM w
  induction h generalizing w with
  | ax φ _ _ =>
      exact fun hΓ ↦ ⟨φ, List.mem_append_right _ (List.mem_singleton_self φ),
        hΓ φ (List.mem_cons_self ..)⟩
  | wL _ _ ih => exact fun hΓ ↦ ih w fun χ hχ ↦ hΓ χ (List.mem_cons_of_mem _ hχ)
  | wR _ _ ih => exact fun hΓ ↦ let ⟨ψ, hψ, hs⟩ := ih w hΓ; ⟨ψ, List.mem_append_left _ hψ, hs⟩
  | cL _ _ ih =>
      exact fun hΓ ↦ ih w fun χ hχ ↦ hΓ χ
        ((List.mem_cons.mp hχ).elim (· ▸ List.mem_cons_self ..) id)
  | exch hΓe hΔe _ ih =>
      exact fun hΓ ↦
        let ⟨ψ, hψ, hs⟩ := ih w fun χ hχ ↦ hΓ χ (hΓe.formulas_perm.mem_iff.mpr hχ)
        ⟨ψ, hΔe.formulas_perm.mem_iff.mpr hψ, hs⟩
  | @negL φ _ _ _ ih =>
      intro hΓ; rcases ih w (fun χ hχ ↦ hΓ χ (List.mem_cons_of_mem _ hχ)) with ⟨ψ, hψ, hs⟩
      exact (List.mem_append.mp hψ).elim (⟨ψ, ·, hs⟩) fun hφ ↦ False.elim
        (hΓ (iplNeg φ) (List.mem_cons_self ..) w (hM.refl w) (List.mem_singleton.mp hφ ▸ hs))
  | @negR φ _ _ _ ih =>
      refine fun hΓ ↦ ⟨iplNeg φ, List.mem_append_right _ (List.mem_singleton_self _),
        fun u hwu hφu ↦ ?_⟩
      rcases ih u (fun χ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hφu)
        (fun h ↦ hM.pers_origExpr hwu (hΓ χ h))) with ⟨_, hmem, _⟩
      exact List.not_mem_nil hmem
  | @andL φ ψ _ _ _ ih =>
      intro hΓ; have hand := hΓ (iplAnd φ ψ) (List.mem_cons_self ..)
      exact ih w fun χ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hand.1) fun h2 ↦
        (List.mem_cons.mp h2).elim (· ▸ hand.2) (fun h4 ↦ hΓ χ (List.mem_cons_of_mem _ h4))
  | @andR φ ψ _ _ _ _ ih₁ ih₂ =>
      intro hΓ; rcases ih₁ w hΓ with ⟨ξ₁, hξ₁, hs₁⟩
      exact (List.mem_append.mp hξ₁).elim (⟨ξ₁, List.mem_append_left _ ·, hs₁⟩) fun hφ ↦
        let ⟨ξ₂, hξ₂, hs₂⟩ := ih₂ w hΓ
        (List.mem_append.mp hξ₂).elim (⟨ξ₂, List.mem_append_left _ ·, hs₂⟩) fun hψ ↦
          ⟨iplAnd φ ψ, List.mem_append_right _ (List.mem_singleton_self _),
            ⟨List.mem_singleton.mp hφ ▸ hs₁, List.mem_singleton.mp hψ ▸ hs₂⟩⟩
  | @orL φ ψ _ _ _ _ ih₁ ih₂ =>
      intro hΓ; exact (hΓ (iplOr φ ψ) (List.mem_cons_self ..)).elim
        (fun hφ ↦ ih₁ w fun χ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hφ)
          (fun h ↦ hΓ χ (List.mem_cons_of_mem _ h)))
        (fun hψ ↦ ih₂ w fun χ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hψ)
          (fun h ↦ hΓ χ (List.mem_cons_of_mem _ h)))
  | @orR φ ψ _ _ _ ih =>
      intro hΓ; rcases ih w hΓ with ⟨ξ, hξ, hs⟩
      exact (List.mem_cons.mp hξ).elim (fun hφ ↦ ⟨iplOr φ ψ, List.mem_cons_self ..,
          Or.inl (hφ ▸ hs)⟩) fun hrest ↦ (List.mem_cons.mp hrest).elim
        (fun hψ ↦ ⟨iplOr φ ψ, List.mem_cons_self .., Or.inr (hψ ▸ hs)⟩)
        (fun hΔ₀ ↦ ⟨ξ, List.mem_cons_of_mem _ hΔ₀, hs⟩)
  | @impL φ ψ Γ₀ _ _ _ ih₁ ih₂ =>
      intro hΓ; have hΓ₀ : ∀ χ ∈ iplContextFormulas Γ₀, iplOrigExprSat M w χ :=
        fun χ hχ ↦ hΓ χ (List.mem_cons_of_mem _ hχ)
      rcases ih₁ w hΓ₀ with ⟨ξ, hξ, hs⟩
      exact (List.mem_append.mp hξ).elim (⟨ξ, ·, hs⟩) fun hφ ↦
        have hψw := hΓ (iplImp φ ψ) (List.mem_cons_self ..) w (hM.refl w)
          (List.mem_singleton.mp hφ ▸ hs)
        ih₂ w fun χ hχ ↦ (List.mem_cons.mp hχ).elim (· ▸ hψw) (hΓ₀ χ)
  | @impR φ ψ _ _ _ ih =>
      refine fun hΓ ↦ ⟨iplImp φ ψ, List.mem_cons_self .., fun u hwu hφu ↦ ?_⟩
      rcases ih u (fun χ hχ ↦ (List.mem_append.mp hχ).elim (fun h ↦ hM.pers_origExpr hwu (hΓ χ h))
        (fun h ↦ List.mem_singleton.mp h ▸ hφu)) with ⟨ξ, hξ, hs⟩
      exact List.mem_singleton.mp hξ ▸ hs
/-- Soundness of Gentzen's `LJ` with respect to `iplFrameSemantics`. -/
theorem LJProves.sound_ipl {Γ Δ : PropContext (iplAlphabet A)} (h : LJProves Γ Δ) :
    IPLSequentValid.{u, u'} Γ Δ := (ljProves_to_ljPlusProves h).sound_ipl
/-- Single-formula specialization of `LJ` soundness: `Γ ⊢_LJ φ` implies `Γ ⊩_IPL φ`. -/
theorem ljProves_sound_ipl_form {Γ : PropContext (iplAlphabet A)} {φ : PropExpr (iplAlphabet A)}
    (h : LJProves Γ (.form φ)) : IPLSequentValid.{u, u'} Γ (.form φ) := h.sound_ipl
/-- Frame-semantic soundness of `LJ⁺` under `embIPLLeftCtx` and `embIPLRightCtx`. -/
theorem LJPlusProves.sound_iplFrameSemantics {Γ Δ : PropContext (iplAlphabet A)}
    (hΓ : IsCommaContext Γ) (hΔ : IsSemiContext Δ) (h : LJPlusProves Γ Δ) :
    (iplFrameSemantics.{u, u'} A).Valid (embIPLLeftCtx Γ) (embIPLRightCtx Δ) :=
  (iplSequentValid_iff_valid_emb hΓ hΔ).mp h.sound_ipl
/-- Frame-semantic soundness of `LJ` under `embIPLLeftCtx` and `embIPLRightCtx`. -/
theorem LJProves.sound_iplFrameSemantics {Γ Δ : PropContext (iplAlphabet A)}
    (hΓ : IsCommaContext Γ) (h : LJProves Γ Δ) :
    (iplFrameSemantics.{u, u'} A).Valid (embIPLLeftCtx Γ) (embIPLRightCtx Δ) :=
  (iplSequentValid_iff_valid_emb hΓ h.isLJSuccedent.isSemiContext).mp h.sound_ipl
end ExcludedMiddleAndSoundness

/-! ### World-Independence and Sharpness Counterexamples -/

section WorldIndependence
/-- Two meta-sequents `(Γ₁, Δ₁)` and `(Γ₂, Δ₂)` are world-independent when their free-variable sets
are disjoint. -/
def AreWorldIndependent {L : FirstOrder.Language.{u, v}} {V : Type w}
    (Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (MetaFormula L V)) : Prop :=
  Disjoint (sequentFreeVars Γ₁ Δ₁) (sequentFreeVars Γ₂ Δ₂)
/-- Definitional expansion of `AreWorldIndependent`. -/
theorem areWorldIndependent_def {L : FirstOrder.Language.{u, v}} {V : Type w}
    (Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (MetaFormula L V)) :
    AreWorldIndependent Γ₁ Δ₁ Γ₂ Δ₂ ↔
      Disjoint (sequentFreeVars Γ₁ Δ₁) (sequentFreeVars Γ₂ Δ₂) := Iff.rfl

variable {A : Type u} {V : Type w}
/-- Quantifier-free world-labelled meta-formulas over `iplFusionLang A`: propositional combinations
of `⊥`, `x R y`, and `(x : t)` with `termVars t = ∅`. -/
inductive IsWorldLabelledFormula : MetaFormula (iplFusionLang A) V → Prop
  | bot : IsWorldLabelledFormula .bot
  | acc (x y : V) : IsWorldLabelledFormula (iplAccAtom x y)
  | sat (x : V) (t : (iplFusionLang A).Term V) (ht : termVars t = ∅) :
      IsWorldLabelledFormula (satAtom (F := modalFrameLang) (.var x) t)
  | and {φ ψ} : IsWorldLabelledFormula φ → IsWorldLabelledFormula ψ →
      IsWorldLabelledFormula (.and φ ψ)
  | or {φ ψ} : IsWorldLabelledFormula φ → IsWorldLabelledFormula ψ →
      IsWorldLabelledFormula (.or φ ψ)
  | imp {φ ψ} : IsWorldLabelledFormula φ → IsWorldLabelledFormula ψ →
      IsWorldLabelledFormula (.imp φ ψ)
/-- Every context-satisfaction atom `(x : Γ)` is world-labelled. -/
@[simp] theorem isWorldLabelledFormula_iplSatCtx (x : V) (Γ : PropContext (iplBotAlphabet A)) :
    IsWorldLabelledFormula (iplSatCtx x Γ) := .sat x _ (termVars_propContext_toFusionTerm Γ)
/-- Every formula-satisfaction atom `(x : φ)` is world-labelled. -/
@[simp] theorem isWorldLabelledFormula_iplSatForm (x : V) (φ : PropExpr (iplBotAlphabet A)) :
    IsWorldLabelledFormula (iplSatForm x φ) := isWorldLabelledFormula_iplSatCtx x (.form φ)

@[reducible]
private def disjointUnionPreModel (K₁ K₂ : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)) :
    PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A) where
  frame :=
    { World := K₁.frame.World ⊕ K₂.frame.World
      rel := fun ⟨0, _⟩ ↦ { f | match f ⟨0, Nat.zero_lt_two⟩, f ⟨1, Nat.one_lt_two⟩ with
        | .inl w₁, .inl u₁ => modalAcc K₁ w₁ u₁
        | .inr w₂, .inr u₂ => modalAcc K₂ w₂ u₂ | _, _ => False } }
  assign p := { s | match s with | .inl w₁ => w₁ ∈ K₁.assign p | .inr w₂ => w₂ ∈ K₂.assign p }
private theorem pMorphism_iplExprSat_iff (K L : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A))
    (emb : K.frame.World → L.frame.World) (hatom : ∀ w p, emb w ∈ L.assign p ↔ w ∈ K.assign p)
    (hacc : ∀ w s, modalAcc L (emb w) s ↔ ∃ u, s = emb u ∧ modalAcc K w u)
    (w : K.frame.World) (φ : PropExpr (iplBotAlphabet A)) :
    iplExprSat L (emb w) φ ↔ iplExprSat K w φ := by
  induction φ generalizing w with
  | atom p => exact hatom w p
  | op o _ ih =>
      cases o with
      | and => exact and_congr (ih ⟨0, Nat.zero_lt_two⟩ w) (ih ⟨1, Nat.one_lt_two⟩ w)
      | or => exact or_congr (ih ⟨0, Nat.zero_lt_two⟩ w) (ih ⟨1, Nat.one_lt_two⟩ w)
      | imp =>
          refine ⟨fun h u hu hφ ↦ (ih ⟨1, Nat.one_lt_two⟩ u).mp
              (h (emb u) ((hacc w (emb u)).mpr ⟨u, rfl, hu⟩)
                ((ih ⟨0, Nat.zero_lt_two⟩ u).mpr hφ)), fun h s hs hφ ↦ ?_⟩
          rcases (hacc w s).mp hs with ⟨u, rfl, hu⟩
          exact (ih ⟨1, Nat.one_lt_two⟩ u).mpr (h u hu ((ih ⟨0, Nat.zero_lt_two⟩ u).mp hφ))
      | bot => exact Iff.rfl
private theorem disjointUnion_modalAcc_inl (K₁ K₂ : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A))
    (w₁ : K₁.frame.World) : ∀ s, modalAcc (disjointUnionPreModel K₁ K₂) (.inl w₁) s ↔
      ∃ u₁, s = .inl u₁ ∧ modalAcc K₁ w₁ u₁
  | .inl u₁ => ⟨fun h ↦ ⟨u₁, rfl, h⟩, fun ⟨_, heq, h⟩ ↦ Sum.inl.inj heq ▸ h⟩
  | .inr _ => ⟨False.elim, fun ⟨_, heq, _⟩ ↦ by cases heq⟩
private theorem disjointUnion_modalAcc_inr (K₁ K₂ : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A))
    (w₂ : K₂.frame.World) : ∀ s, modalAcc (disjointUnionPreModel K₁ K₂) (.inr w₂) s ↔
      ∃ u₂, s = .inr u₂ ∧ modalAcc K₂ w₂ u₂
  | .inl _ => ⟨False.elim, fun ⟨_, heq, _⟩ ↦ by cases heq⟩
  | .inr u₂ => ⟨fun h ↦ ⟨u₂, rfl, h⟩, fun ⟨_, heq, h⟩ ↦ Sum.inr.inj heq ▸ h⟩
private theorem disjointUnion_isIntuitionisticModel
    {K₁ K₂ : PreModel.{u, 0, 0, u'} [2] (iplBotAlphabet A)}
    (h₁ : IsIntuitionisticModel K₁) (h₂ : IsIntuitionisticModel K₂) :
    IsIntuitionisticModel (disjointUnionPreModel K₁ K₂) := by
  have inlSat := pMorphism_iplExprSat_iff K₁ (disjointUnionPreModel K₁ K₂) Sum.inl
    (fun _ _ ↦ Iff.rfl) (disjointUnion_modalAcc_inl K₁ K₂)
  have inrSat := pMorphism_iplExprSat_iff K₂ (disjointUnionPreModel K₁ K₂) Sum.inr
    (fun _ _ ↦ Iff.rfl) (disjointUnion_modalAcc_inr K₁ K₂)
  refine ⟨fun | .inl w₁ => h₁.refl w₁ | .inr w₂ => h₂.refl w₂, fun s₁ s₂ φ hs hsat ↦ ?_⟩
  cases s₁ with
  | inl w₁ =>
      rcases (disjointUnion_modalAcc_inl K₁ K₂ w₁ s₂).mp hs with ⟨u₁, rfl, hu₁⟩
      exact (inlSat u₁ φ).mpr (h₁.pers hu₁ ((inlSat w₁ φ).mp hsat))
  | inr w₂ =>
      rcases (disjointUnion_modalAcc_inr K₁ K₂ w₂ s₂).mp hs with ⟨u₂, rfl, hu₂⟩
      exact (inrSat u₂ φ).mpr (h₂.pers hu₂ ((inrSat w₂ φ).mp hsat))
private theorem worldLabelled_realize_emb_iff {N : Type (max u w)} [(iplFusionLang A).Structure N]
    {L : PreModel.{u, 0, 0, max u w} [2] (iplBotAlphabet A)}
    (vN : V → N) (hΩ : ∀ χ ∈ iplTheory A V, χ.Realize vN Fin.elim0) (emb : N → L.frame.World)
    (hacc : ∀ a b : N, modalAcc L (emb a) (emb b) ↔
      modalAcc (extractIPLPreModel (A := A) (M := N)) a b)
    (hsatE : ∀ (a : N) (ψ : PropExpr (iplBotAlphabet A)),
      iplExprSat L (emb a) ψ ↔ iplExprSat (extractIPLPreModel (A := A) (M := N)) a ψ)
    (w₀ : L.frame.World) (v : V → IPLCarrier L.frame.World A)
    {φ : MetaFormula (iplFusionLang A) V} (hφ : IsWorldLabelledFormula φ)
    (hv : ∀ z ∈ φ.freeVars, v z = .world (emb (vN z))) :
    @BoundedMetaFormula.Realize (iplFusionLang A) V (IPLCarrier L.frame.World A)
        (iplCarrierStructure L w₀) v 0 Fin.elim0 φ ↔ φ.Realize vN Fin.elim0 := by
  let _ : (iplFusionLang A).Structure (IPLCarrier L.frame.World A) := iplCarrierStructure L w₀
  induction hφ with
  | bot => exact Iff.rfl
  | acc x y =>
      rw [realize_iplAccAtom, realize_iplAccAtom, hv x (by simp), hv y (by simp)]
      exact (hacc (vN x) (vN y)).trans (extractIPL_modalAcc_iff (vN x) (vN y)).symm
  | sat x t ht =>
      have hx := hv x (by rw [freeVars_satAtom_closed x ht]; exact Set.mem_singleton x)
      rw [realize_satAtom_term_iff, realize_satAtom_term_iff, Term.realize_var, Term.realize_var,
        hx, iplCarrier_realize_closedTerm L w₀ v ht, extractIPL_closedTerm_iff vN hΩ (vN x) ht]
      exact hsatE (vN x) (closedTermToBotExpr t)
  | and _ _ ih₁ ih₂ =>
      exact and_congr (ih₁ fun z hz ↦ hv z (Or.inl hz)) (ih₂ fun z hz ↦ hv z (Or.inr hz))
  | or _ _ ih₁ ih₂ =>
      exact or_congr (ih₁ fun z hz ↦ hv z (Or.inl hz)) (ih₂ fun z hz ↦ hv z (Or.inr hz))
  | imp _ _ ih₁ ih₂ =>
      exact imp_congr (ih₁ fun z hz ↦ hv z (Or.inl hz)) (ih₂ fun z hz ↦ hv z (Or.inr hz))

/-- World-independence of `Ω_IPL`: if `(Γ₁, Δ₁)` and `(Γ₂, Δ₂)` consist of world-labelled
meta-formulas with disjoint free world-variables and `Ω_IPL, Γ₁, Γ₂ ⊩ Δ₁, Δ₂`, then either
`Ω_IPL, Γ₁ ⊩ Δ₁` or `Ω_IPL, Γ₂ ⊩ Δ₂`. -/
theorem iplTheory_worldIndependence {Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (MetaFormula (iplFusionLang A) V)}
    (hΓ₁ : ∀ φ ∈ Γ₁, IsWorldLabelledFormula φ) (hΔ₁ : ∀ φ ∈ Δ₁, IsWorldLabelledFormula φ)
    (hΓ₂ : ∀ φ ∈ Γ₂, IsWorldLabelledFormula φ) (hΔ₂ : ∀ φ ∈ Δ₂, IsWorldLabelledFormula φ)
    (hind : AreWorldIndependent Γ₁ Δ₁ Γ₂ Δ₂)
    (hmc : MetaConsequence (iplTheory A V + Γ₁ + Γ₂) (Δ₁ + Δ₂)) :
    MetaConsequence (iplTheory A V + Γ₁) Δ₁ ∨ MetaConsequence (iplTheory A V + Γ₂) Δ₂ := by
  classical
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hn₁, hn₂⟩
  rw [metaConsequence_def] at hn₁ hn₂; push Not at hn₁ hn₂
  rcases hn₁ with ⟨M₁, hne₁, inst₁, v₁, hsat₁, href₁⟩
  rcases hn₂ with ⟨M₂, _, inst₂, v₂, hsat₂, href₂⟩
  have hΩ₁ : ∀ χ ∈ iplTheory A V, χ.Realize v₁ Fin.elim0 :=
    fun χ hχ ↦ hsat₁ χ (Multiset.mem_add.mpr (Or.inl hχ))
  have hΩ₂ : ∀ χ ∈ iplTheory A V, χ.Realize v₂ Fin.elim0 :=
    fun χ hχ ↦ hsat₂ χ (Multiset.mem_add.mpr (Or.inl hχ))
  let K₁ := extractIPLPreModel (A := A) (M := M₁)
  let K₂ := extractIPLPreModel (A := A) (M := M₂)
  let K₁₂ := disjointUnionPreModel K₁ K₂
  have hK₁₂ := disjointUnion_isIntuitionisticModel
    (extractIPL_isIntuitionisticModel v₁ hΩ₁) (extractIPL_isIntuitionisticModel v₂ hΩ₂)
  let w₀ : K₁₂.frame.World := .inl (Classical.arbitrary M₁)
  let M : Type (max u w) := IPLCarrier K₁₂.frame.World A
  let _ : Nonempty M := ⟨.world w₀⟩
  let _ : (iplFusionLang A).Structure M := iplCarrierStructure K₁₂ w₀
  let v : V → M := fun z ↦
    if z ∈ sequentFreeVars Γ₁ Δ₁ then .world (.inl (v₁ z)) else .world (.inr (v₂ z))
  have tr₁ : ∀ {φ}, IsWorldLabelledFormula φ → φ.freeVars ⊆ sequentFreeVars Γ₁ Δ₁ →
      (φ.Realize v Fin.elim0 ↔ φ.Realize v₁ Fin.elim0) := fun hφ hsub ↦
    worldLabelled_realize_emb_iff v₁ hΩ₁ Sum.inl (fun _ _ ↦ Iff.rfl)
      (pMorphism_iplExprSat_iff K₁ K₁₂ Sum.inl (fun _ _ ↦ Iff.rfl)
        (disjointUnion_modalAcc_inl K₁ K₂)) w₀ v hφ fun z hz ↦ by
      dsimp only [v]; split_ifs with hm
      · rfl
      · exact absurd (hsub hz) hm
  have tr₂ : ∀ {φ}, IsWorldLabelledFormula φ → φ.freeVars ⊆ sequentFreeVars Γ₂ Δ₂ →
      (φ.Realize v Fin.elim0 ↔ φ.Realize v₂ Fin.elim0) := fun hφ hsub ↦
    worldLabelled_realize_emb_iff v₂ hΩ₂ Sum.inr (fun _ _ ↦ Iff.rfl)
      (pMorphism_iplExprSat_iff K₂ K₁₂ Sum.inr (fun _ _ ↦ Iff.rfl)
        (disjointUnion_modalAcc_inr K₁ K₂)) w₀ v hφ fun z hz ↦ by
      dsimp only [v]; split_ifs with hm
      · exact absurd hm (Set.disjoint_right.mp hind (hsub hz))
      · rfl
  have hsat : ∀ χ ∈ iplTheory A V + Γ₁ + Γ₂, χ.Realize v Fin.elim0 := fun χ hχ ↦ by
    rcases Multiset.mem_add.mp hχ with h1 | h2
    · exact (Multiset.mem_add.mp h1).elim (iplCarrier_realizes_theory hK₁₂ w₀ v χ) fun hp₁ ↦
        (tr₁ (hΓ₁ χ hp₁) fun z hz ↦ Or.inl ⟨χ, hp₁, hz⟩).mpr
          (hsat₁ χ (Multiset.mem_add.mpr (Or.inr hp₁)))
    · exact (tr₂ (hΓ₂ χ h2) fun z hz ↦ Or.inl ⟨χ, h2, hz⟩).mpr
        (hsat₂ χ (Multiset.mem_add.mpr (Or.inr h2)))
  rcases (metaConsequence_def _ _).mp hmc M v hsat with ⟨ψ, hψ, hψ_sat⟩
  exact (Multiset.mem_add.mp hψ).elim
    (fun hs₁ ↦ href₁ ψ hs₁ ((tr₁ (hΔ₁ ψ hs₁) fun z hz ↦ Or.inr ⟨ψ, hs₁, hz⟩).mp hψ_sat))
    (fun hs₂ ↦ href₂ ψ hs₂ ((tr₂ (hΔ₂ ψ hs₂) fun z hz ↦ Or.inr ⟨ψ, hs₂, hz⟩).mp hψ_sat))
/-- Syntactic `G3c` corollary of world-independence over countable atom and world-variable types. -/
theorem iplTheory_worldIndependence_g3c [Countable A] [Countable V] [Infinite V]
    {Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (MetaFormula (iplFusionLang A) V)}
    (hΓ₁ : ∀ φ ∈ Γ₁, IsWorldLabelledFormula φ) (hΔ₁ : ∀ φ ∈ Δ₁, IsWorldLabelledFormula φ)
    (hΓ₂ : ∀ φ ∈ Γ₂, IsWorldLabelledFormula φ) (hΔ₂ : ∀ φ ∈ Δ₂, IsWorldLabelledFormula φ)
    (hind : AreWorldIndependent Γ₁ Δ₁ Γ₂ Δ₂)
    (hp : G3cProves (iplTheory A V + Γ₁ + Γ₂) (Δ₁ + Δ₂)) :
    G3cProves (iplTheory A V + Γ₁) Δ₁ ∨ G3cProves (iplTheory A V + Γ₂) Δ₂ := by
  rw [g3cProves_iff_metaConsequence, g3cProves_iff_metaConsequence]
  exact iplTheory_worldIndependence hΓ₁ hΔ₁ hΓ₂ hΔ₂ hind hp.sound

/-- Closed universal accessibility sentence `∀ x y, x R y` in `iplFusionLang A`. -/
def univAccSentence (A : Type u) (V : Type w) : MetaFormula (iplFusionLang A) V :=
  .all (.all (iplAccB (iplBVar 0) (iplBVar 1)))
/-- Ill-sorted closed satisfaction atom `(p : p)` in `iplFusionLang A`. -/
abbrev selfSatAtom (V : Type w) (p : A) : MetaFormula (iplFusionLang A) V :=
  satAtom (F := modalFrameLang) ((PropExpr.atom (P := iplBotAlphabet A) p).toFusionTerm)
    ((PropExpr.atom (P := iplBotAlphabet A) p).toFusionTerm)
private theorem not_metaConsequence_of_iplModel
    {K : PreModel.{u, 0, 0, max u w} [2] (iplBotAlphabet A)}
    (hK : IsIntuitionisticModel K) (w₀ : K.frame.World) (val : V → IPLCarrier K.frame.World A)
    {Γ Δ : Multiset (MetaFormula (iplFusionLang A) V)}
    (hΓ : ∀ χ ∈ Γ, @BoundedMetaFormula.Realize (iplFusionLang A) V (IPLCarrier K.frame.World A)
      (iplCarrierStructure K w₀) val 0 Fin.elim0 χ)
    (hΔ : ∀ ψ ∈ Δ, ¬ @BoundedMetaFormula.Realize (iplFusionLang A) V (IPLCarrier K.frame.World A)
      (iplCarrierStructure K w₀) val 0 Fin.elim0 ψ) :
    ¬ MetaConsequence (iplTheory A V + Γ) Δ := by
  intro hmc
  let M : Type (max u w) := IPLCarrier K.frame.World A
  let _ : Nonempty M := ⟨.world w₀⟩
  let _ : (iplFusionLang A).Structure M := iplCarrierStructure K w₀
  have hsat : ∀ χ ∈ iplTheory A V + Γ, χ.Realize val Fin.elim0 := fun χ hχ ↦
    (Multiset.mem_add.mp hχ).elim (iplCarrier_realizes_theory hK w₀ val χ) (hΓ χ)
  rcases (metaConsequence_def _ _).mp hmc M val hsat with ⟨ψ, hψ, hψ_sat⟩
  exact hΔ ψ hψ hψ_sat
private theorem carrier_sat_atom_iff (K : PreModel.{u, 0, 0, max u w} [2] (iplBotAlphabet A))
    (w₀ : K.frame.World) (val : V → IPLCarrier K.frame.World A)
    (t : (iplFusionLang A).Term V) (p : A) :
    @BoundedMetaFormula.Realize (iplFusionLang A) V (IPLCarrier K.frame.World A)
        (iplCarrierStructure K w₀) val 0 Fin.elim0
        (satAtom (F := modalFrameLang) t ((PropExpr.atom p).toFusionTerm)) ↔
      (@Term.realize (iplFusionLang A) (IPLCarrier K.frame.World A)
        (iplCarrierStructure K w₀) V val t).toWorld w₀ ∈ K.assign p := by
  let _ : (iplFusionLang A).Structure (IPLCarrier K.frame.World A) := iplCarrierStructure K w₀
  rw [realize_satAtom_term_iff,
    iplCarrier_realize_closedTerm K w₀ val (termVars_propExpr_toFusionTerm _),
    closedTermToBotExpr_propExpr]
  exact Iff.rfl

/-- Sharpness of `IsWorldLabelledFormula` against quantified frame sentences (`∀ x y, x R y`). -/
theorem worldIndependence_counterexample_quantified (p : A) {u₀ v₀ : V} (huv : u₀ ≠ v₀) :
    AreWorldIndependent ({univAccSentence A V} : Multiset _) 0
        {iplSatForm u₀ (.atom p)} {iplSatForm v₀ (.atom p)} ∧
      MetaConsequence (iplTheory A V + {univAccSentence A V} + {iplSatForm u₀ (.atom p)})
        (0 + {iplSatForm v₀ (.atom p)}) ∧
      ¬ MetaConsequence (iplTheory A V + {univAccSentence A V}) 0 ∧
      ¬ MetaConsequence (iplTheory A V + {iplSatForm u₀ (.atom p)}) {iplSatForm v₀ (.atom p)} := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [areWorldIndependent_def]
    have h₁ : sequentFreeVars ({univAccSentence A V} : Multiset _) 0 = ∅ := by
      ext z; simp [univAccSentence, iplAccB, iplBVar, Fin.exists_fin_two]
    rw [h₁]; exact Set.empty_disjoint _
  · intro M _ _ val hsat
    have hΩ : ∀ χ ∈ iplTheory A V, χ.Realize val Fin.elim0 := fun χ hχ ↦
      hsat χ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hχ))))
    have hall := hsat (univAccSentence A V) (Multiset.mem_add.mpr
      (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))))
    simp only [univAccSentence, BoundedMetaFormula.realize_all, realize_iplAccB, iplBVar,
      Term.realize_var, Sum.elim_inr, iplSnoc2_0, iplSnoc2_1] at hall
    have hacc := (extractIPL_modalAcc_iff (val u₀) (val v₀)).mp (hall (val u₀) (val v₀))
    have hpu := (extractIPL_expr_iff val hΩ (val u₀) (.atom p)).mp
      ((realize_iplSatForm val u₀ (.atom p)).mp
        (hsat _ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))))
    exact ⟨iplSatForm v₀ (.atom p), by simp, (realize_iplSatForm val v₀ (.atom p)).mpr
      ((extractIPL_expr_iff val hΩ (val v₀) (.atom p)).mpr
        ((extractIPL_isIntuitionisticModel val hΩ).pers hacc hpu))⟩
  · refine not_metaConsequence_of_iplModel
      (constBoolPreModel_isIntuitionisticModel.{u, max u w} A False) (ULift.up true)
      (fun _ ↦ .world (ULift.up true)) ?_ (fun _ hψ ↦ absurd hψ (Multiset.notMem_zero _))
    intro χ hχ; rw [Multiset.mem_singleton.mp hχ]
    let K := boolPreModel.{u, max u w} A (fun _ _ ↦ True) (fun _ ↦ False)
    let _ : (iplFusionLang A).Structure (IPLCarrier K.frame.World A) :=
      iplCarrierStructure K (ULift.up true)
    simp only [univAccSentence, BoundedMetaFormula.realize_all, realize_iplAccB]
    intro _ _; trivial
  · let K := boolPreModel.{u, max u w} A (· = ·) (· = true)
    have hK := boolPreModel_isIntuitionisticModel.{u, max u w} A (· = ·) (· = true) (fun _ ↦ rfl)
      (fun _ _ _ h₁ h₂ ↦ h₁.trans h₂) (fun _ _ h hw ↦ h ▸ hw)
    let val : V → IPLCarrier K.frame.World A :=
      fun z ↦ if z = u₀ then .world (ULift.up true) else .world (ULift.up false)
    refine not_metaConsequence_of_iplModel hK (ULift.up true) val ?_ ?_
    · intro χ hχ; rw [Multiset.mem_singleton.mp hχ]
      refine (carrier_sat_atom_iff K (ULift.up true) val (.var u₀) p).mpr ?_
      simp [val, IPLCarrier.toWorld, K]
    · intro ψ hψ hψ_sat; rw [Multiset.mem_singleton.mp hψ] at hψ_sat
      have hf := (carrier_sat_atom_iff K (ULift.up true) val (.var v₀) p).mp hψ_sat
      simp [val, huv.symm, IPLCarrier.toWorld, K] at hf

/-- Sharpness of `IsWorldLabelledFormula` against ill-sorted closed satisfaction atoms `(p : p)`. -/
theorem worldIndependence_counterexample_nonWorldAtom (V : Type w) (p : A) :
    AreWorldIndependent ({selfSatAtom V p} : Multiset _) 0 0 {selfSatAtom V p} ∧
      MetaConsequence (iplTheory A V + {selfSatAtom V p} + 0) (0 + {selfSatAtom V p}) ∧
      ¬ MetaConsequence (iplTheory A V + {selfSatAtom V p}) 0 ∧
      ¬ MetaConsequence (iplTheory A V + 0) {selfSatAtom V p} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [areWorldIndependent_def]
    have hθ : (selfSatAtom V p).freeVars = ∅ := by simp [selfSatAtom]
    have h₁ : sequentFreeVars ({selfSatAtom V p} : Multiset _) 0 = ∅ := by ext z; simp [hθ]
    rw [h₁]; exact Set.empty_disjoint _
  · exact fun _ _ _ val hsat ↦ ⟨selfSatAtom V p, by simp,
      hsat _ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr (by simp)))))⟩
  · let K := boolPreModel.{u, max u w} A (fun _ _ ↦ True) (fun _ ↦ True)
    refine not_metaConsequence_of_iplModel
      (constBoolPreModel_isIntuitionisticModel.{u, max u w} A True) (ULift.up true)
      (fun _ ↦ .world (ULift.up true)) ?_ (fun _ hψ ↦ absurd hψ (Multiset.notMem_zero _))
    intro χ hχ; rw [Multiset.mem_singleton.mp hχ]
    exact (carrier_sat_atom_iff K (ULift.up true) (fun _ ↦ .world (ULift.up true))
      ((PropExpr.atom p).toFusionTerm) p).mpr trivial
  · let K := boolPreModel.{u, max u w} A (fun _ _ ↦ True) (fun _ ↦ False)
    refine not_metaConsequence_of_iplModel
      (constBoolPreModel_isIntuitionisticModel.{u, max u w} A False) (ULift.up true)
      (fun _ ↦ .world (ULift.up true)) (fun _ hχ ↦ absurd hχ (Multiset.notMem_zero _)) ?_
    intro ψ hψ hψ_sat; rw [Multiset.mem_singleton.mp hψ] at hψ_sat
    exact (carrier_sat_atom_iff K (ULift.up true) (fun _ ↦ .world (ULift.up true))
      ((PropExpr.atom p).toFusionTerm) p).mp hψ_sat
end WorldIndependence

end Papers.arxiv_2301_02125
