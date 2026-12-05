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

public import Mathlib.Order.BooleanAlgebra.Defs
public import Papers.arxiv_2301_02125.IntuitionisticLJPlus

/-!
# Intuitionistic Propositional Logic via Boolean Algebraic Constraints (`LK ⊕ B`)

Formalization of Boolean expressions, enriched `J`-data, the choice ergo `σ`, the
Boolean-algebra constraint system `LK ⊕ B`, and its global soundness and completeness with
respect to Gentzen's single-conclusion calculus `LJ` from Section 6.1 of Gheorghiu and Pym,
*Defining Logical Systems via Algebraic Constraints on Proofs* (`arXiv:2301.02125v1`).

## Main declarations

- Boolean expressions, enriched `J`-contexts, and the choice ergo `σ`: `IPLBoolExpr`,
  `IPLBoolEq`, `evalIPLBoolEq`, `EnrichedIPLDatum`, `EnrichedIPLSequent`,
  `EnrichedIPLContextEquiv`, `choiceErgoContext`, `choiceErgo`, `exampleBooleanInfusion`,
  `choiceErgo_exampleBooleanInfusion`, `EnrichedIPLDatum.allTrue`, `enrichedEquiv_lift_allTrue`.
- Constraint system `LK ⊕ B` and global soundness/completeness for `LJ`: `LKBoolRule`,
  `lkBoolCalculus`, `lkBool_isSoundFor_lj`, `lkBool_isCompleteFor_lj`,
  `lkBool_proves_iff_ljProves`.
- Counterexample witnesses for Section 6.1 discrepancies: `lkBool_not_lj_multiSuccedent`,
  `LKBoolLitNegLRule`, `lkBool_uninherited_negL_unsound`.

## Source correspondence

- `main.tex` (, Example 6.3
  , Figure 9 , Example 6.6, Proposition 6.7):
  `IPLBoolExpr`, `IPLBoolEq`, `EnrichedIPLDatum`, `choiceErgo`, `exampleBooleanInfusion`,
  `choiceErgo_exampleBooleanInfusion`, `lkBoolCalculus`, `lkBool_isSoundFor_lj`,
  `lkBool_isCompleteFor_lj`, `lkBool_proves_iff_ljProves`.

## Formalization Notes

- In Section 6.1 (Figure 9  and Proposition 6.7), `LK ⊕ B` proves
  multi-formula succedents such as `∅ ▷ (p → q) ; (q → p)` outside the single-succedent domain of
  `LJ` (`lkBool_not_lj_multiSuccedent`), so the global equivalence with `LJ` holds on `LJ`
  succedents (`IsLJSuccedent Δ`) and requires inheriting the principal Boolean label in `¬_L^B`
  and `→_L^B` (`lkBool_uninherited_negL_unsound`), as well as `;` rather than `,` in succedents
  of `w_R^B`, `¬_L^B`, and `→_L^B`.
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

universe u v

/-! ### Boolean Expressions, Enriched `J`-Data, and Choice Ergo -/

/-- Boolean algebra expressions over variable type `X`. -/
inductive IPLBoolExpr (X : Type v) : Type v where
  | var (x : X)
  | zero
  | one
  | add (e₁ e₂ : IPLBoolExpr X)
  | mul (e₁ e₂ : IPLBoolExpr X)
  | compl (e : IPLBoolExpr X)
  deriving DecidableEq

/-- Evaluate a Boolean expression in an arbitrary `BooleanAlgebra B` under `I : X → B`. -/
def IPLBoolExpr.eval {X : Type v} {B : Type*} [BooleanAlgebra B] (I : X → B) :
    IPLBoolExpr X → B
  | .var x => I x
  | .zero => ⊥
  | .one => ⊤
  | .add e₁ e₂ => e₁.eval I ⊔ e₂.eval I
  | .mul e₁ e₂ => e₁.eval I ⊓ e₂.eval I
  | .compl e => (e.eval I)ᶜ

@[simp, grind =] theorem IPLBoolExpr.eval_var {X : Type v} {B : Type*} [BooleanAlgebra B]
    (I : X → B) (x : X) : (IPLBoolExpr.var x).eval I = I x := rfl
@[simp, grind =] theorem IPLBoolExpr.eval_zero {X : Type v} {B : Type*} [BooleanAlgebra B]
    (I : X → B) : (IPLBoolExpr.zero : IPLBoolExpr X).eval I = ⊥ := rfl
@[simp, grind =] theorem IPLBoolExpr.eval_one {X : Type v} {B : Type*} [BooleanAlgebra B]
    (I : X → B) : (IPLBoolExpr.one : IPLBoolExpr X).eval I = ⊤ := rfl
@[simp, grind =] theorem IPLBoolExpr.eval_add {X : Type v} {B : Type*} [BooleanAlgebra B]
    (I : X → B) (e₁ e₂ : IPLBoolExpr X) :
    (IPLBoolExpr.add e₁ e₂).eval I = e₁.eval I ⊔ e₂.eval I := rfl
@[simp, grind =] theorem IPLBoolExpr.eval_mul {X : Type v} {B : Type*} [BooleanAlgebra B]
    (I : X → B) (e₁ e₂ : IPLBoolExpr X) :
    (IPLBoolExpr.mul e₁ e₂).eval I = e₁.eval I ⊓ e₂.eval I := rfl
@[simp, grind =] theorem IPLBoolExpr.eval_compl {X : Type v} {B : Type*} [BooleanAlgebra B]
    (I : X → B) (e : IPLBoolExpr X) : (IPLBoolExpr.compl e).eval I = (e.eval I)ᶜ := rfl

/-- Boolean equality constraint `e₁ = e₂` over `IPLBoolExpr X`. -/
abbrev IPLBoolEq (X : Type v) : Type v := IPLBoolExpr X × IPLBoolExpr X

/-- Truth of a Boolean equality constraint in `Bool` under assignment `I : X → Bool`. -/
def evalIPLBoolEq {X : Type v} (I : X → Bool) (c : IPLBoolEq X) : Prop :=
  c.1.eval I = c.2.eval I

@[simp, grind =] theorem evalIPLBoolEq_def {X : Type v} (I : X → Bool)
    (e₁ e₂ : IPLBoolExpr X) :
    evalIPLBoolEq I (e₁, e₂) ↔ e₁.eval I = e₂.eval I := Iff.rfl

/-- Boolean-enriched `J`-contexts built from labelled formulas `φ · e`, `,`, `;`, and `∅`. -/
inductive EnrichedIPLDatum (A : Type u) (X : Type v) : Type (max u v) where
  | form (φ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X)
  | empty
  | comma (Γ Δ : EnrichedIPLDatum A X)
  | semi (Γ Δ : EnrichedIPLDatum A X)

/-- Enriched `J`-sequent `Γ ▷ Δ` with Boolean labels on formulas. -/
abbrev EnrichedIPLSequent (A : Type u) (X : Type v) : Type (max u v) :=
  EnrichedIPLDatum A X × EnrichedIPLDatum A X

/-- Multiply every formula label in an enriched `J`-datum by Boolean expression `e`. -/
def EnrichedIPLDatum.scale {A : Type u} {X : Type v} (e : IPLBoolExpr X) :
    EnrichedIPLDatum A X → EnrichedIPLDatum A X
  | .form φ e' => .form φ (.mul e' e)
  | .empty => .empty
  | .comma Γ Δ => .comma (Γ.scale e) (Δ.scale e)
  | .semi Γ Δ => .semi (Γ.scale e) (Δ.scale e)

/-- Embed an unlabelled `J`-context into `EnrichedIPLDatum A X` by labelling every formula with
a uniform Boolean expression `e`. -/
def enrichContextWith {A : Type u} {X : Type v} (e : IPLBoolExpr X) :
    PropContext (iplAlphabet A) → EnrichedIPLDatum A X
  | .form φ => .form φ e
  | .ctor .empty _ => .empty
  | .ctor .comma args =>
      .comma (enrichContextWith e (args ⟨0, Nat.zero_lt_two⟩))
        (enrichContextWith e (args ⟨1, Nat.one_lt_two⟩))
  | .ctor .semi args =>
      .semi (enrichContextWith e (args ⟨0, Nat.zero_lt_two⟩))
        (enrichContextWith e (args ⟨1, Nat.one_lt_two⟩))

@[simp] theorem enrichContextWith_form {A : Type u} {X : Type v} (e : IPLBoolExpr X)
    (φ : PropExpr (iplAlphabet A)) : enrichContextWith e (.form φ) = .form φ e := rfl
@[simp] theorem enrichContextWith_empty {A : Type u} {X : Type v} (e : IPLBoolExpr X) :
    enrichContextWith e (iplEmpty (A := A)) = .empty := rfl
@[simp] theorem enrichContextWith_comma {A : Type u} {X : Type v} (e : IPLBoolExpr X)
    (Γ Δ : PropContext (iplAlphabet A)) :
    enrichContextWith e (iplComma Γ Δ) =
      .comma (enrichContextWith e Γ) (enrichContextWith e Δ) := rfl
@[simp] theorem enrichContextWith_semi {A : Type u} {X : Type v} (e : IPLBoolExpr X)
    (Γ Δ : PropContext (iplAlphabet A)) :
    enrichContextWith e (iplSemi Γ Δ) =
      .semi (enrichContextWith e Γ) (enrichContextWith e Δ) := rfl

/-- Coherent equivalence on enriched `J`-data (commutative monoid laws for `,` and `;` with unit
`∅`). -/
inductive EnrichedIPLContextEquiv {A : Type u} {X : Type v} :
    EnrichedIPLDatum A X → EnrichedIPLDatum A X → Prop where
  | refl (Γ : EnrichedIPLDatum A X) : EnrichedIPLContextEquiv Γ Γ
  | symm {Γ Δ : EnrichedIPLDatum A X} :
      EnrichedIPLContextEquiv Γ Δ → EnrichedIPLContextEquiv Δ Γ
  | trans {Γ Δ Θ : EnrichedIPLDatum A X} :
      EnrichedIPLContextEquiv Γ Δ → EnrichedIPLContextEquiv Δ Θ → EnrichedIPLContextEquiv Γ Θ
  | comma_congr {Γ₁ Γ₂ Δ₁ Δ₂ : EnrichedIPLDatum A X} :
      EnrichedIPLContextEquiv Γ₁ Γ₂ → EnrichedIPLContextEquiv Δ₁ Δ₂ →
        EnrichedIPLContextEquiv (.comma Γ₁ Δ₁) (.comma Γ₂ Δ₂)
  | semi_congr {Γ₁ Γ₂ Δ₁ Δ₂ : EnrichedIPLDatum A X} :
      EnrichedIPLContextEquiv Γ₁ Γ₂ → EnrichedIPLContextEquiv Δ₁ Δ₂ →
        EnrichedIPLContextEquiv (.semi Γ₁ Δ₁) (.semi Γ₂ Δ₂)
  | comma_assoc (Γ Δ Θ : EnrichedIPLDatum A X) :
      EnrichedIPLContextEquiv (.comma (.comma Γ Δ) Θ) (.comma Γ (.comma Δ Θ))
  | comma_comm (Γ Δ : EnrichedIPLDatum A X) :
      EnrichedIPLContextEquiv (.comma Γ Δ) (.comma Δ Γ)
  | comma_empty_left (Γ : EnrichedIPLDatum A X) :
      EnrichedIPLContextEquiv (.comma .empty Γ) Γ
  | comma_empty_right (Γ : EnrichedIPLDatum A X) :
      EnrichedIPLContextEquiv (.comma Γ .empty) Γ
  | semi_assoc (Γ Δ Θ : EnrichedIPLDatum A X) :
      EnrichedIPLContextEquiv (.semi (.semi Γ Δ) Θ) (.semi Γ (.semi Δ Θ))
  | semi_comm (Γ Δ : EnrichedIPLDatum A X) :
      EnrichedIPLContextEquiv (.semi Γ Δ) (.semi Δ Γ)
  | semi_empty_left (Γ : EnrichedIPLDatum A X) :
      EnrichedIPLContextEquiv (.semi .empty Γ) Γ
  | semi_empty_right (Γ : EnrichedIPLDatum A X) :
      EnrichedIPLContextEquiv (.semi Γ .empty) Γ

/-- Choice ergo `σ_I` on enriched `J`-data: keeps formulas whose Boolean label evaluates to `1`
and replaces formulas whose label evaluates to `0` by `∅`, acting pointwise on `,` and `;`. -/
def choiceErgoContext {A : Type u} {X : Type v} (I : X → Bool) :
    EnrichedIPLDatum A X → PropContext (iplAlphabet A)
  | .form φ e => if e.eval I then .form φ else iplEmpty
  | .empty => iplEmpty
  | .comma Γ Δ => iplComma (choiceErgoContext I Γ) (choiceErgoContext I Δ)
  | .semi Γ Δ => iplSemi (choiceErgoContext I Γ) (choiceErgoContext I Δ)

/-- Choice ergo `σ_I` on enriched `J`-sequents: `σ_I(Γ ▷ Δ) = σ_I(Γ) ▷ σ_I(Δ)`. -/
def choiceErgo {A : Type u} {X : Type v} :
    Ergo (X → Bool) (EnrichedIPLSequent A X) (PropSequent (iplAlphabet A)) :=
  fun I s => (choiceErgoContext I s.1, choiceErgoContext I s.2)

@[simp, grind =] theorem choiceErgo_apply {A : Type u} {X : Type v} (I : X → Bool)
    (Γ Δ : EnrichedIPLDatum A X) :
    choiceErgo I (Γ, Δ) = (choiceErgoContext I Γ, choiceErgoContext I Δ) := rfl

@[simp, grind =] theorem choiceErgoContext_form {A : Type u} {X : Type v} (I : X → Bool)
    (φ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) :
    choiceErgoContext I (.form φ e) = if e.eval I then .form φ else iplEmpty := rfl

@[simp, grind =] theorem choiceErgoContext_empty {A : Type u} {X : Type v} (I : X → Bool) :
    choiceErgoContext I (.empty : EnrichedIPLDatum A X) = iplEmpty := rfl

@[simp, grind =] theorem choiceErgoContext_comma {A : Type u} {X : Type v} (I : X → Bool)
    (Γ Δ : EnrichedIPLDatum A X) :
    choiceErgoContext I (.comma Γ Δ) = iplComma (choiceErgoContext I Γ) (choiceErgoContext I Δ) :=
  rfl

@[simp, grind =] theorem choiceErgoContext_semi {A : Type u} {X : Type v} (I : X → Bool)
    (Γ Δ : EnrichedIPLDatum A X) :
    choiceErgoContext I (.semi Γ Δ) = iplSemi (choiceErgoContext I Γ) (choiceErgoContext I Δ) :=
  rfl

theorem choiceErgoContext_form_true {A : Type u} {X : Type v} {I : X → Bool}
    {e : IPLBoolExpr X} (he : e.eval I = true) (φ : PropExpr (iplAlphabet A)) :
    choiceErgoContext I (.form φ e) = .form φ := by
  simp [he]

theorem choiceErgoContext_form_false {A : Type u} {X : Type v} {I : X → Bool}
    {e : IPLBoolExpr X} (he : e.eval I = false) (φ : PropExpr (iplAlphabet A)) :
    choiceErgoContext I (.form φ e) = iplEmpty := by
  simp [he]

/-- Under `I(e) = true`, scaling by `e` leaves `choiceErgoContext I` unchanged. -/
theorem choiceErgoContext_scale_true {A : Type u} {X : Type v} {I : X → Bool}
    {e : IPLBoolExpr X} (he : e.eval I = true) (Γ : EnrichedIPLDatum A X) :
    choiceErgoContext I (Γ.scale e) = choiceErgoContext I Γ := by
  induction Γ with
  | form φ e' => simp [EnrichedIPLDatum.scale, choiceErgoContext, he]
  | empty => rfl
  | comma _ _ ih₁ ih₂ => simp [EnrichedIPLDatum.scale, choiceErgoContext, ih₁, ih₂]
  | semi _ _ ih₁ ih₂ => simp [EnrichedIPLDatum.scale, choiceErgoContext, ih₁, ih₂]

/-- Under `I(e) = false`, scaling by `e` collapses `choiceErgoContext I` to an empty-equivalent
context. -/
theorem choiceErgoContext_scale_false_equiv {A : Type u} {X : Type v} {I : X → Bool}
    {e : IPLBoolExpr X} (he : e.eval I = false) (Γ : EnrichedIPLDatum A X) :
    IPLContextEquiv (choiceErgoContext I (Γ.scale e)) iplEmpty := by
  induction Γ with
  | form φ e' =>
      have hm : (IPLBoolExpr.mul e' e).eval I = false := by simp [he]
      simp only [EnrichedIPLDatum.scale, choiceErgoContext, hm, Bool.false_eq_true, ↓reduceIte]
      exact .refl _
  | empty => exact .refl _
  | comma _ _ ih₁ ih₂ => exact .trans (.comma_congr ih₁ ih₂) (.comma_empty_left iplEmpty)
  | semi _ _ ih₁ ih₂ => exact .trans (.semi_congr ih₁ ih₂) (.semi_empty_left iplEmpty)

/-- Choice ergo preserves coherent context equivalence. -/
theorem choiceErgoContext_equiv {A : Type u} {X : Type v} (I : X → Bool)
    {Γ Δ : EnrichedIPLDatum A X} (h : EnrichedIPLContextEquiv Γ Δ) :
    IPLContextEquiv (choiceErgoContext I Γ) (choiceErgoContext I Δ) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | comma_congr _ _ ih₁ ih₂ => exact .comma_congr ih₁ ih₂
  | semi_congr _ _ ih₁ ih₂ => exact .semi_congr ih₁ ih₂
  | comma_assoc => exact .comma_assoc _ _ _
  | comma_comm => exact .comma_comm _ _
  | comma_empty_left => exact .comma_empty_left _
  | comma_empty_right => exact .comma_empty_right _
  | semi_assoc => exact .semi_assoc _ _ _
  | semi_comm => exact .semi_comm _ _
  | semi_empty_left => exact .semi_empty_left _
  | semi_empty_right => exact .semi_empty_right _

private theorem fin2_eq_bool {α : Type*} (f : Fin 2 → α) :
    f = (fun i => if i.val = 0 then f ⟨0, Nat.zero_lt_two⟩ else f ⟨1, Nat.one_lt_two⟩) :=
  funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- Applying `choiceErgoContext I` to `enrichContextWith .one Γ` recovers `Γ` identically. -/
@[simp] theorem choiceErgoContext_enrichContextWith_one {A : Type u} {X : Type v} (I : X → Bool)
    (Γ : PropContext (iplAlphabet A)) :
    choiceErgoContext I (enrichContextWith .one Γ) = Γ := by
  induction Γ with
  | form φ => simp [enrichContextWith]
  | ctor c args ih =>
      cases c with
      | empty =>
          have hargs : args = Fin.elim0 := funext fun i => Fin.elim0 i
          rw [hargs]; rfl
      | comma =>
          have heq : PropContext.ctor (P := iplAlphabet A) IPLCtor.comma args =
              iplComma (args ⟨0, Nat.zero_lt_two⟩) (args ⟨1, Nat.one_lt_two⟩) :=
            congrArg (PropContext.ctor (P := iplAlphabet A) IPLCtor.comma) (fin2_eq_bool args)
          rw [heq]; simp [ih]
      | semi =>
          have heq : PropContext.ctor (P := iplAlphabet A) IPLCtor.semi args =
              iplSemi (args ⟨0, Nat.zero_lt_two⟩) (args ⟨1, Nat.one_lt_two⟩) :=
            congrArg (PropContext.ctor (P := iplAlphabet A) IPLCtor.semi) (fin2_eq_bool args)
          rw [heq]; simp [ih]

/-- Enriching with a uniform expression preserves coherent context equivalence. -/
theorem enrichContextWith_equiv {A : Type u} {X : Type v} (e : IPLBoolExpr X)
    {Γ Δ : PropContext (iplAlphabet A)} (h : IPLContextEquiv Γ Δ) :
    EnrichedIPLContextEquiv (enrichContextWith e Γ) (enrichContextWith e Δ) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | comma_congr _ _ ih₁ ih₂ => exact .comma_congr ih₁ ih₂
  | semi_congr _ _ ih₁ ih₂ => exact .semi_congr ih₁ ih₂
  | comma_assoc => exact .comma_assoc _ _ _
  | comma_comm => exact .comma_comm _ _
  | comma_empty_left => exact .comma_empty_left _
  | comma_empty_right => exact .comma_empty_right _
  | semi_assoc => exact .semi_assoc _ _ _
  | semi_comm => exact .semi_comm _ _
  | semi_empty_left => exact .semi_empty_left _
  | semi_empty_right => exact .semi_empty_right _

/-- Predicate stating that every formula label in an enriched `J`-datum evaluates to `true` under
`I`. -/
def EnrichedIPLDatum.allTrue {A : Type u} {X : Type v} (I : X → Bool) :
    EnrichedIPLDatum A X → Prop
  | .form _ e => e.eval I = true
  | .empty => True
  | .comma Γ Δ => Γ.allTrue I ∧ Δ.allTrue I
  | .semi Γ Δ => Γ.allTrue I ∧ Δ.allTrue I

/-- Uniformly labelling a context by an expression evaluating to `true` satisfies `allTrue`. -/
theorem enrichContextWith_allTrue {A : Type u} {X : Type v} (I : X → Bool)
    {e : IPLBoolExpr X} (he : e.eval I = true) (Γ : PropContext (iplAlphabet A)) :
    (enrichContextWith e Γ).allTrue I := by
  induction Γ with
  | form => exact he
  | ctor c args ih =>
      cases c with
      | empty => trivial
      | comma | semi => exact ⟨ih _, ih _⟩

/-- Inversion of `allTrue` on a datum whose choice-ergo image is a single formula. -/
theorem allTrue_form_inv {A : Type u} {X : Type v} {I : X → Bool}
    {Γe : EnrichedIPLDatum A X} {φ : PropExpr (iplAlphabet A)}
    (ht : Γe.allTrue I) (he : choiceErgoContext I Γe = .form φ) :
    ∃ e : IPLBoolExpr X, e.eval I = true ∧ Γe = .form φ e := by
  cases Γe with
  | form ψ e =>
      have he' : e.eval I = true := ht
      simp only [choiceErgoContext, he', ↓reduceIte, PropContext.form.injEq] at he
      exact ⟨e, he', he ▸ rfl⟩
  | empty | comma _ _ | semi _ _ => cases he

/-- Inversion of `allTrue` on a datum whose choice-ergo image is `∅`. -/
theorem allTrue_empty_inv {A : Type u} {X : Type v} {I : X → Bool}
    {Γe : EnrichedIPLDatum A X} (ht : Γe.allTrue I) (he : choiceErgoContext I Γe = iplEmpty) :
    Γe = .empty := by
  cases Γe with
  | form ψ e =>
      have he' : e.eval I = true := ht
      simp only [choiceErgoContext, he', ↓reduceIte] at he
      cases he
  | empty => rfl
  | comma _ _ | semi _ _ => cases he

/-- Inversion of `allTrue` on a datum whose choice-ergo image is `Γ₁ , Γ₂`. -/
theorem allTrue_comma_inv {A : Type u} {X : Type v} {I : X → Bool}
    {Γe : EnrichedIPLDatum A X} {Γ₁ Γ₂ : PropContext (iplAlphabet A)}
    (ht : Γe.allTrue I) (he : choiceErgoContext I Γe = iplComma Γ₁ Γ₂) :
    ∃ Γ₁e Γ₂e : EnrichedIPLDatum A X, Γ₁e.allTrue I ∧ Γ₂e.allTrue I ∧
      choiceErgoContext I Γ₁e = Γ₁ ∧ choiceErgoContext I Γ₂e = Γ₂ ∧ Γe = .comma Γ₁e Γ₂e := by
  cases Γe with
  | form ψ e =>
      have he' : e.eval I = true := ht
      simp only [choiceErgoContext, he', ↓reduceIte] at he; cases he
  | empty | semi _ _ => cases he
  | comma Γ₁e Γ₂e =>
      rcases iplComma_inj.mp he with ⟨h1, h2⟩
      exact ⟨Γ₁e, Γ₂e, ht.1, ht.2, h1, h2, rfl⟩

/-- Inversion of `allTrue` on a datum whose choice-ergo image is `Γ₁ ; Γ₂`. -/
theorem allTrue_semi_inv {A : Type u} {X : Type v} {I : X → Bool}
    {Γe : EnrichedIPLDatum A X} {Γ₁ Γ₂ : PropContext (iplAlphabet A)}
    (ht : Γe.allTrue I) (he : choiceErgoContext I Γe = iplSemi Γ₁ Γ₂) :
    ∃ Γ₁e Γ₂e : EnrichedIPLDatum A X, Γ₁e.allTrue I ∧ Γ₂e.allTrue I ∧
      choiceErgoContext I Γ₁e = Γ₁ ∧ choiceErgoContext I Γ₂e = Γ₂ ∧ Γe = .semi Γ₁e Γ₂e := by
  cases Γe with
  | form ψ e =>
      have he' : e.eval I = true := ht
      simp only [choiceErgoContext, he', ↓reduceIte] at he; cases he
  | empty | comma _ _ => cases he
  | semi Γ₁e Γ₂e =>
      rcases iplSemi_inj.mp he with ⟨h1, h2⟩
      exact ⟨Γ₁e, Γ₂e, ht.1, ht.2, h1, h2, rfl⟩

/-- Lifting coherent context equivalence `IPLContextEquiv` along `choiceErgoContext I` for
`allTrue` enriched data. -/
theorem enrichedEquiv_lift_allTrue {A : Type u} {X : Type v} (I : X → Bool)
    {Γ Δ : PropContext (iplAlphabet A)} (h : IPLContextEquiv Γ Δ) :
    (∀ Γe : EnrichedIPLDatum A X, Γe.allTrue I → choiceErgoContext I Γe = Γ →
      ∃ Δe : EnrichedIPLDatum A X, Δe.allTrue I ∧ choiceErgoContext I Δe = Δ ∧
        EnrichedIPLContextEquiv Γe Δe) ∧
    (∀ Δe : EnrichedIPLDatum A X, Δe.allTrue I → choiceErgoContext I Δe = Δ →
      ∃ Γe : EnrichedIPLDatum A X, Γe.allTrue I ∧ choiceErgoContext I Γe = Γ ∧
        EnrichedIPLContextEquiv Δe Γe) := by
  induction h with
  | refl =>
      exact ⟨fun Γe ht he => ⟨Γe, ht, he, .refl _⟩, fun Δe ht he => ⟨Δe, ht, he, .refl _⟩⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ =>
      refine ⟨fun Γe ht he => ?_, fun Θe ht he => ?_⟩
      · rcases ih₁.1 Γe ht he with ⟨Δe, hdt, hde, h1⟩
        rcases ih₂.1 Δe hdt hde with ⟨Θe, htt, hte, h2⟩
        exact ⟨Θe, htt, hte, .trans h1 h2⟩
      · rcases ih₂.2 Θe ht he with ⟨Δe, hdt, hde, h2⟩
        rcases ih₁.2 Δe hdt hde with ⟨Γe, hgt, hge, h1⟩
        exact ⟨Γe, hgt, hge, .trans h2 h1⟩
  | comma_congr _ _ ih₁ ih₂ =>
      refine ⟨fun Γe ht he => ?_, fun Δe ht he => ?_⟩
      · rcases allTrue_comma_inv ht he with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
        rcases ih₁.1 a hat hae with ⟨a', ha't, ha'e, h1⟩
        rcases ih₂.1 b hbt hbe with ⟨b', hb't, hb'e, h2⟩
        exact ⟨.comma a' b', ⟨ha't, hb't⟩, by simp [choiceErgoContext, ha'e, hb'e],
          .comma_congr h1 h2⟩
      · rcases allTrue_comma_inv ht he with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
        rcases ih₁.2 a hat hae with ⟨a', ha't, ha'e, h1⟩
        rcases ih₂.2 b hbt hbe with ⟨b', hb't, hb'e, h2⟩
        exact ⟨.comma a' b', ⟨ha't, hb't⟩, by simp [choiceErgoContext, ha'e, hb'e],
          .comma_congr h1 h2⟩
  | semi_congr _ _ ih₁ ih₂ =>
      refine ⟨fun Γe ht he => ?_, fun Δe ht he => ?_⟩
      · rcases allTrue_semi_inv ht he with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
        rcases ih₁.1 a hat hae with ⟨a', ha't, ha'e, h1⟩
        rcases ih₂.1 b hbt hbe with ⟨b', hb't, hb'e, h2⟩
        exact ⟨.semi a' b', ⟨ha't, hb't⟩, by simp [choiceErgoContext, ha'e, hb'e],
          .semi_congr h1 h2⟩
      · rcases allTrue_semi_inv ht he with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
        rcases ih₁.2 a hat hae with ⟨a', ha't, ha'e, h1⟩
        rcases ih₂.2 b hbt hbe with ⟨b', hb't, hb'e, h2⟩
        exact ⟨.semi a' b', ⟨ha't, hb't⟩, by simp [choiceErgoContext, ha'e, hb'e],
          .semi_congr h1 h2⟩
  | comma_assoc =>
      refine ⟨fun Γe ht he => ?_, fun Δe ht he => ?_⟩
      · rcases allTrue_comma_inv ht he with ⟨ab, c, habt, hct, habe, hce, rfl⟩
        rcases allTrue_comma_inv habt habe with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
        exact ⟨.comma a (.comma b c), ⟨hat, hbt, hct⟩,
          by simp [choiceErgoContext, hae, hbe, hce], .comma_assoc a b c⟩
      · rcases allTrue_comma_inv ht he with ⟨a, bc, hat, hbct, hae, hbce, rfl⟩
        rcases allTrue_comma_inv hbct hbce with ⟨b, c, hbt, hct, hbe, hce, rfl⟩
        exact ⟨.comma (.comma a b) c, ⟨⟨hat, hbt⟩, hct⟩,
          by simp [choiceErgoContext, hae, hbe, hce], .symm (.comma_assoc a b c)⟩
  | comma_comm =>
      refine ⟨fun Γe ht he => ?_, fun Δe ht he => ?_⟩
      · rcases allTrue_comma_inv ht he with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
        exact ⟨.comma b a, ⟨hbt, hat⟩, by simp [choiceErgoContext, hae, hbe], .comma_comm a b⟩
      · rcases allTrue_comma_inv ht he with ⟨b, a, hbt, hat, hbe, hae, rfl⟩
        exact ⟨.comma a b, ⟨hat, hbt⟩, by simp [choiceErgoContext, hae, hbe], .comma_comm b a⟩
  | comma_empty_left =>
      refine ⟨fun Γe ht he => ?_, fun Δe ht he => ?_⟩
      · rcases allTrue_comma_inv ht he with ⟨e₀, a, he₀t, hat, he₀e, hae, rfl⟩
        have heq := allTrue_empty_inv he₀t he₀e; subst heq
        exact ⟨a, hat, hae, .comma_empty_left a⟩
      · exact ⟨.comma .empty Δe, ⟨trivial, ht⟩, by simp [choiceErgoContext, he],
          .symm (.comma_empty_left Δe)⟩
  | comma_empty_right =>
      refine ⟨fun Γe ht he => ?_, fun Δe ht he => ?_⟩
      · rcases allTrue_comma_inv ht he with ⟨a, e₀, hat, he₀t, hae, he₀e, rfl⟩
        have heq := allTrue_empty_inv he₀t he₀e; subst heq
        exact ⟨a, hat, hae, .comma_empty_right a⟩
      · exact ⟨.comma Δe .empty, ⟨ht, trivial⟩, by simp [choiceErgoContext, he],
          .symm (.comma_empty_right Δe)⟩
  | semi_assoc =>
      refine ⟨fun Γe ht he => ?_, fun Δe ht he => ?_⟩
      · rcases allTrue_semi_inv ht he with ⟨ab, c, habt, hct, habe, hce, rfl⟩
        rcases allTrue_semi_inv habt habe with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
        exact ⟨.semi a (.semi b c), ⟨hat, hbt, hct⟩,
          by simp [choiceErgoContext, hae, hbe, hce], .semi_assoc a b c⟩
      · rcases allTrue_semi_inv ht he with ⟨a, bc, hat, hbct, hae, hbce, rfl⟩
        rcases allTrue_semi_inv hbct hbce with ⟨b, c, hbt, hct, hbe, hce, rfl⟩
        exact ⟨.semi (.semi a b) c, ⟨⟨hat, hbt⟩, hct⟩,
          by simp [choiceErgoContext, hae, hbe, hce], .symm (.semi_assoc a b c)⟩
  | semi_comm =>
      refine ⟨fun Γe ht he => ?_, fun Δe ht he => ?_⟩
      · rcases allTrue_semi_inv ht he with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
        exact ⟨.semi b a, ⟨hbt, hat⟩, by simp [choiceErgoContext, hae, hbe], .semi_comm a b⟩
      · rcases allTrue_semi_inv ht he with ⟨b, a, hbt, hat, hbe, hae, rfl⟩
        exact ⟨.semi a b, ⟨hat, hbt⟩, by simp [choiceErgoContext, hae, hbe], .semi_comm b a⟩
  | semi_empty_left =>
      refine ⟨fun Γe ht he => ?_, fun Δe ht he => ?_⟩
      · rcases allTrue_semi_inv ht he with ⟨e₀, a, he₀t, hat, he₀e, hae, rfl⟩
        have heq := allTrue_empty_inv he₀t he₀e; subst heq
        exact ⟨a, hat, hae, .semi_empty_left a⟩
      · exact ⟨.semi .empty Δe, ⟨trivial, ht⟩, by simp [choiceErgoContext, he],
          .symm (.semi_empty_left Δe)⟩
  | semi_empty_right =>
      refine ⟨fun Γe ht he => ?_, fun Δe ht he => ?_⟩
      · rcases allTrue_semi_inv ht he with ⟨a, e₀, hat, he₀t, hae, he₀e, rfl⟩
        have heq := allTrue_empty_inv he₀t he₀e; subst heq
        exact ⟨a, hat, hae, .semi_empty_right a⟩
      · exact ⟨.semi Δe .empty, ⟨ht, trivial⟩, by simp [choiceErgoContext, he],
          .symm (.semi_empty_right Δe)⟩

/-- Example enriched sequent `(Γ · 1) , (φ · x) ▷ (Δ · x̄) ; (ψ · x)`. -/
def exampleBooleanInfusion {A : Type u} {X : Type v}
    (Γ Δ : PropContext (iplAlphabet A)) (φ ψ : PropExpr (iplAlphabet A)) (x : X) :
    EnrichedIPLSequent A X :=
  (.comma (enrichContextWith .one Γ) (.form φ (.var x)),
   .semi ((enrichContextWith .one Δ).scale (.compl (.var x))) (.form ψ (.var x)))

/-- Under an assignment with `I(x) = 1`, the choice ergo maps `exampleBooleanInfusion` to a
sequent coherently equivalent to `Γ , φ ▷ ψ`. -/
theorem choiceErgo_exampleBooleanInfusion {A : Type u} {X : Type v}
    (Γ Δ : PropContext (iplAlphabet A)) (φ ψ : PropExpr (iplAlphabet A)) (x : X)
    (I : X → Bool) (hx : I x = true) :
    let s := choiceErgo I (exampleBooleanInfusion Γ Δ φ ψ x)
    s.1 = iplComma Γ (.form φ) ∧ IPLContextEquiv s.2 (.form ψ) := by
  refine ⟨?_, ?_⟩
  · simp [exampleBooleanInfusion, choiceErgo, choiceErgoContext, hx]
  · have hfalse : (IPLBoolExpr.compl (.var x)).eval I = false := by simp [hx]
    have hΔ : IPLContextEquiv
        (choiceErgoContext I ((enrichContextWith .one Δ).scale (.compl (.var x)))) iplEmpty :=
      choiceErgoContext_scale_false_equiv hfalse (enrichContextWith .one Δ)
    simp only [exampleBooleanInfusion, choiceErgo, choiceErgoContext, IPLBoolExpr.eval_var, hx,
      ↓reduceIte]
    exact .trans (.semi_congr hΔ (.refl _)) (.semi_empty_left (.form ψ))

/-! ### Multiple-Conclusion Boolean Constraint System `LK ⊕ B` (Section 6.1) -/

/-- Constraint rules of the Boolean constraint system `LK ⊕ B` with principal Boolean label
inheritance across operational rules and `;` in succedents. -/
inductive LKBoolRule (A : Type u) (X : Type v) :
    ConstraintRule (EnrichedIPLSequent A X) (IPLBoolEq X) where
  | wL (φ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKBoolRule A X (.comma (.form φ e) Γ, Δ) [.inl (Γ, Δ)]
  | wR (φ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKBoolRule A X (Γ, .semi Δ (.form φ e)) [.inl (Γ, Δ)]
  | cL (φ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKBoolRule A X (.comma (.form φ e) Γ, Δ)
        [.inl (.comma (.form φ e) (.comma (.form φ e) Γ), Δ)]
  | cR (φ : PropExpr (iplAlphabet A)) (e x : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKBoolRule A X (Γ, .semi Δ (.form φ e))
        [.inl (Γ, .semi (.semi Δ (.form φ (.mul e x))) (.form φ (.mul e (.compl x))))]
  | exch (Γ Γ' Δ Δ' : EnrichedIPLDatum A X)
      (hΓ : EnrichedIPLContextEquiv Γ Γ') (hΔ : EnrichedIPLContextEquiv Δ Δ') :
      LKBoolRule A X (Γ, Δ) [.inl (Γ', Δ')]
  | ax (φ : PropExpr (iplAlphabet A)) (e₁ e₂ : IPLBoolExpr X) :
      LKBoolRule A X (.form φ e₁, .form φ e₂) [.inr (e₁, .one), .inr (e₂, .one)]
  | negL (φ : PropExpr (iplAlphabet A)) (e x : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKBoolRule A X (.comma (.form (iplNeg φ) e) Γ, Δ)
        [.inl (Γ, .semi (Δ.scale (.compl x)) (.form φ (.mul e x)))]
  | negR (φ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKBoolRule A X (Γ, .semi Δ (.form (iplNeg φ) e)) [.inl (.comma (.form φ e) Γ, Δ)]
  | andR (φ ψ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKBoolRule A X (Γ, .semi Δ (.form (iplAnd φ ψ) e))
        [.inl (Γ, .semi (.form φ e) Δ), .inl (Γ, .semi (.form ψ e) Δ)]
  | andL1 (φ ψ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKBoolRule A X (.comma (.form (iplAnd φ ψ) e) Γ, Δ) [.inl (.comma (.form φ e) Γ, Δ)]
  | andL2 (φ ψ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKBoolRule A X (.comma (.form (iplAnd φ ψ) e) Γ, Δ) [.inl (.comma (.form ψ e) Γ, Δ)]
  | orL (φ ψ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKBoolRule A X (.comma (.form (iplOr φ ψ) e) Γ, Δ)
        [.inl (.comma (.form φ e) Γ, Δ), .inl (.comma (.form ψ e) Γ, Δ)]
  | orR1 (φ ψ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKBoolRule A X (Γ, .semi Δ (.form (iplOr φ ψ) e)) [.inl (Γ, .semi Δ (.form φ e))]
  | orR2 (φ ψ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKBoolRule A X (Γ, .semi Δ (.form (iplOr φ ψ) e)) [.inl (Γ, .semi Δ (.form ψ e))]
  | impR (φ ψ : PropExpr (iplAlphabet A)) (e : IPLBoolExpr X) (Γ Δ : EnrichedIPLDatum A X) :
      LKBoolRule A X (Γ, .semi Δ (.form (iplImp φ ψ) e))
        [.inl (.comma (.form φ e) Γ, .semi Δ (.form ψ e))]
  | impL (φ ψ : PropExpr (iplAlphabet A)) (e x : IPLBoolExpr X)
      (Γ₁ Γ₂ Δ₁ Δ₂ : EnrichedIPLDatum A X) :
      LKBoolRule A X (.comma (.form (iplImp φ ψ) e) (.comma Γ₁ Γ₂), .semi Δ₁ Δ₂)
        [.inl (Γ₁, .semi (Δ₁.scale (.compl x)) (.form φ (.mul e x))),
         .inl (.comma (.form ψ e) Γ₂, Δ₂)]

/-- The constraint calculus `LK ⊕ B` as a `ConstraintCalculus`. -/
def lkBoolCalculus (A : Type u) (X : Type v) :
    ConstraintCalculus (EnrichedIPLSequent A X) (IPLBoolEq X) :=
  {LKBoolRule A X}

private theorem redTree_single_inl {S C : Type*} {ps : List (ReductionTree S C ⊕ C)} {p : S}
    (hm : ps.map (Sum.map ReductionTree.root id) = [.inl p]) :
    ∃ t₁, ps = [.inl t₁] ∧ t₁.root = p := by
  rcases ps with _ | ⟨p₁, _ | _⟩
  · cases hm
  · cases p₁ with
    | inl t₁ => injection hm with h1; injection h1 with h1'; exact ⟨t₁, rfl, h1'⟩
    | inr _ => cases hm
  · injection hm with _ h2; cases h2

private theorem redTree_pair_inl {S C : Type*} {ps : List (ReductionTree S C ⊕ C)} {p₁ p₂ : S}
    (hm : ps.map (Sum.map ReductionTree.root id) = [.inl p₁, .inl p₂]) :
    ∃ t₁ t₂, ps = [.inl t₁, .inl t₂] ∧ t₁.root = p₁ ∧ t₂.root = p₂ := by
  rcases ps with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · cases hm
  · injection hm with _ h2; cases h2
  · cases a with
    | inr _ => cases hm
    | inl t₁ =>
        cases b with
        | inr _ => injection hm with _ h2; cases h2
        | inl t₂ =>
            injection hm with h1 h2; injection h1 with h1'
            injection h2 with h21; injection h21 with h21'
            exact ⟨t₁, t₂, rfl, h1', h21'⟩
  · injection hm with _ h2; injection h2 with _ h3; cases h3

private theorem redTree_pair_inr {S C : Type*} {ps : List (ReductionTree S C ⊕ C)} {c₁ c₂ : C}
    (hm : ps.map (Sum.map ReductionTree.root id) = [.inr c₁, .inr c₂]) :
    ps = [.inr c₁, .inr c₂] := by
  rcases ps with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · cases hm
  · injection hm with _ h2; cases h2
  · cases a with
    | inl _ => cases hm
    | inr x₁ =>
        cases b with
        | inl _ => injection hm with _ h2; cases h2
        | inr x₂ =>
            injection hm with h1 h2; injection h1 with h1'
            injection h2 with h21; injection h21 with h21'
            subst h1'; subst h21'; rfl
  · injection hm with _ h2; injection h2 with _ h3; cases h3

private theorem lkBool_sound_aux {A : Type u} {X : Type v} (I : X → Bool) :
    ∀ t : ReductionTree (EnrichedIPLSequent A X) (IPLBoolEq X),
      IsConstraintReduction (lkBoolCalculus A X) t →
      (∀ c ∈ t.sideConditions, evalIPLBoolEq I c) →
      ∀ Δ₀ : PropContext (iplAlphabet A),
        IsLJSuccedent Δ₀ → IPLContextEquiv (choiceErgoContext I t.root.2) Δ₀ →
        LJProves (choiceErgoContext I t.root.1) Δ₀ := by
  intro t ht
  induction ht with
  | @node s ps r hr happ _ ih =>
      rw [lkBoolCalculus, Set.mem_singleton_iff] at hr; subst hr
      intro hsc Δ₀ hΔ₀ hΔe
      simp only [ReductionTree.root_node] at hΔe ⊢
      have h1 {p : EnrichedIPLSequent A X}
          (hm : ps.map (Sum.map ReductionTree.root id) = [.inl p]) :
          ∀ Δ', IsLJSuccedent Δ' → IPLContextEquiv (choiceErgoContext I p.2) Δ' →
            LJProves (choiceErgoContext I p.1) Δ' := by
        rcases redTree_single_inl hm with ⟨t₁, rfl, hr₁⟩
        have ht₁ := ih t₁ (List.mem_singleton.mpr rfl) fun c hc =>
          hsc c (ReductionTree.mem_sideConditions_of_subtree (List.mem_singleton.mpr rfl) hc)
        rw [hr₁] at ht₁; exact ht₁
      have h2 {p₁ p₂ : EnrichedIPLSequent A X}
          (hm : ps.map (Sum.map ReductionTree.root id) = [.inl p₁, .inl p₂]) :
          (∀ Δ', IsLJSuccedent Δ' → IPLContextEquiv (choiceErgoContext I p₁.2) Δ' →
            LJProves (choiceErgoContext I p₁.1) Δ') ∧
          (∀ Δ', IsLJSuccedent Δ' → IPLContextEquiv (choiceErgoContext I p₂.2) Δ' →
            LJProves (choiceErgoContext I p₂.1) Δ') := by
        rcases redTree_pair_inl hm with ⟨t₁, t₂, rfl, hr₁, hr₂⟩
        have ht₁ := ih t₁ (List.mem_cons_self ..) fun c hc =>
          hsc c (ReductionTree.mem_sideConditions_of_subtree (List.mem_cons_self ..) hc)
        have ht₂ := ih t₂ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)) fun c hc =>
          hsc c (ReductionTree.mem_sideConditions_of_subtree
            (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)) hc)
        rw [hr₁] at ht₁; rw [hr₂] at ht₂; exact ⟨ht₁, ht₂⟩
      have hlen_le : ∀ {Δ : PropContext (iplAlphabet A)},
          IPLContextEquiv Δ Δ₀ → (iplContextFormulas Δ).length ≤ 1 := by
        intro Δ he
        rw [he.formulas_perm.length_eq]
        rcases hΔ₀ with ⟨φ, rfl⟩ | rfl <;> simp
      have hequiv_zero_of_semi :
          ∀ {Δ₁ : PropContext (iplAlphabet A)} {φ : PropExpr (iplAlphabet A)},
          IPLContextEquiv (iplSemi Δ₁ (.form φ)) Δ₀ →
          IPLContextEquiv Δ₁ iplEmpty ∧ Δ₀ = .form φ := by
        intro Δ₁ φ he
        have hp := he.formulas_perm
        have hlen := hp.length_eq
        simp only [iplContextFormulas_semi, iplContextFormulas_form, List.length_append,
          List.length_singleton] at hlen
        rcases hΔ₀ with ⟨ψ, rfl⟩ | rfl
        · simp only [iplContextFormulas_form, List.length_singleton] at hlen
          have hnil : iplContextFormulas Δ₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp only [iplContextFormulas_semi, iplContextFormulas_form, hnil, List.nil_append,
            List.perm_singleton] at hp
          injection hp with hφψ; subst hφψ
          exact ⟨IPLContextEquiv.of_formulas_nil hnil, rfl⟩
        · simp at hlen
      generalize hm : ps.map (Sum.map ReductionTree.root id) = qs at happ
      cases happ with
      | wL φ e Γ Δ =>
          have hsub := h1 hm Δ₀ hΔ₀ hΔe
          cases he : e.eval I with
          | false =>
              simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte]
              exact .exch hΔ₀ (.comma_empty_left _) (.refl _) hsub
          | true =>
              simp only [choiceErgoContext, he, ↓reduceIte]
              exact .wL φ hΔ₀ hsub
      | wR φ e Γ Δ =>
          cases he : e.eval I with
          | false =>
              simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte] at hΔe
              exact h1 hm Δ₀ hΔ₀ (.trans (.symm (.semi_empty_right _)) hΔe)
          | true =>
              simp only [choiceErgoContext, he, ↓reduceIte] at hΔe
              rcases hequiv_zero_of_semi hΔe with ⟨hΔnil, rfl⟩
              exact (h1 hm iplEmpty isLJSuccedent_empty hΔnil).weaken_empty_succedent
                (isLJSuccedent_form φ)
      | cL φ e Γ Δ =>
          have hsub := h1 hm Δ₀ hΔ₀ hΔe
          cases he : e.eval I with
          | false =>
              simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
              exact .exch hΔ₀ (.symm (.comma_empty_left _)) (.refl _) hsub
          | true =>
              simp only [choiceErgoContext, he, ↓reduceIte] at hsub ⊢
              exact .cL φ hΔ₀ hsub
      | cR φ e x Γ Δ =>
          refine h1 hm Δ₀ hΔ₀ ?_
          cases hx : x.eval I <;> cases he : e.eval I <;>
            simp only [choiceErgoContext, IPLBoolExpr.eval_mul, IPLBoolExpr.eval_compl, hx, he]
              at hΔe ⊢
          · exact .trans (.semi_congr (.semi_empty_right _) (.refl _))
              (.trans (.semi_empty_right _) (.trans (.symm (.semi_empty_right _)) hΔe))
          · exact .trans (.semi_congr (.semi_empty_right _) (.refl _)) hΔe
          · exact .trans (.semi_congr (.semi_empty_right _) (.refl _))
              (.trans (.semi_empty_right _) (.trans (.symm (.semi_empty_right _)) hΔe))
          · exact .trans (.semi_empty_right _) hΔe
      | exch Γ Γ' Δ Δ' hΓe' hΔe' =>
          exact .exch hΔ₀ (choiceErgoContext_equiv I hΓe') (.refl _)
            (h1 hm Δ₀ hΔ₀ (.trans (.symm (choiceErgoContext_equiv I hΔe')) hΔe))
      | ax φ e₁ e₂ =>
          have hps := redTree_pair_inr hm
          subst hps
          have he₁ : e₁.eval I = true :=
            hsc (e₁, .one) (ReductionTree.mem_sideConditions_of_inr (List.mem_cons_self ..))
          have he₂ : e₂.eval I = true :=
            hsc (e₂, .one) (ReductionTree.mem_sideConditions_of_inr
              (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
          simp only [choiceErgoContext, he₁, he₂, ↓reduceIte] at hΔe ⊢
          exact .exch hΔ₀ (.refl _) (.symm hΔe) (.ax φ)
      | negL φ e x Γ Δ =>
          cases he : e.eval I with
          | false =>
              simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte]
              cases hx : x.eval I with
              | false =>
                  have hxbar : (IPLBoolExpr.compl x).eval I = true := by simp [hx]
                  have hprem := h1 hm Δ₀ hΔ₀ (by
                    simp only [choiceErgoContext, IPLBoolExpr.eval_mul, he, hx,
                      choiceErgoContext_scale_true hxbar]
                    exact .trans (.semi_empty_right _) hΔe)
                  exact .exch hΔ₀ (.comma_empty_left _) (.refl _) hprem
              | true =>
                  have hxbar : (IPLBoolExpr.compl x).eval I = false := by simp [hx]
                  have hprem := h1 hm iplEmpty isLJSuccedent_empty (by
                    simp only [choiceErgoContext, IPLBoolExpr.eval_mul, he, hx]
                    exact .trans (.semi_empty_right _)
                      (choiceErgoContext_scale_false_equiv hxbar Δ))
                  exact .exch hΔ₀ (.comma_empty_left _) (.refl _)
                    (hprem.weaken_empty_succedent hΔ₀)
          | true =>
              simp only [choiceErgoContext, he, ↓reduceIte]
              cases hx : x.eval I with
              | false =>
                  have hxbar : (IPLBoolExpr.compl x).eval I = true := by simp [hx]
                  have hprem := h1 hm Δ₀ hΔ₀ (by
                    simp only [choiceErgoContext, IPLBoolExpr.eval_mul, he, hx,
                      choiceErgoContext_scale_true hxbar]
                    exact .trans (.semi_empty_right _) hΔe)
                  exact .wL (iplNeg φ) hΔ₀ hprem
              | true =>
                  have hxbar : (IPLBoolExpr.compl x).eval I = false := by simp [hx]
                  have hprem := h1 hm (.form φ) (isLJSuccedent_form φ) (by
                    simp only [choiceErgoContext, IPLBoolExpr.eval_mul, he, hx]
                    exact .trans (.semi_congr
                      (choiceErgoContext_scale_false_equiv hxbar Δ) (.refl _))
                      (.semi_empty_left _))
                  exact (LJProves.negL φ hprem).weaken_empty_succedent hΔ₀
      | negR φ e Γ Δ =>
          cases he : e.eval I with
          | false =>
              simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte] at hΔe
              have hprem := h1 hm Δ₀ hΔ₀ (.trans (.symm (.semi_empty_right _)) hΔe)
              simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte] at hprem
              exact .exch hΔ₀ (.symm (.comma_empty_left _)) (.refl _) hprem
          | true =>
              simp only [choiceErgoContext, he, ↓reduceIte] at hΔe
              rcases hequiv_zero_of_semi hΔe with ⟨hΔnil, rfl⟩
              have hprem := h1 hm iplEmpty isLJSuccedent_empty hΔnil
              simp only [choiceErgoContext, he, ↓reduceIte] at hprem
              exact .negR φ hprem
      | andR φ ψ e Γ Δ =>
          cases he : e.eval I with
          | false =>
              simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte] at hΔe
              exact (h2 hm).1 Δ₀ hΔ₀ (by
                simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte]
                exact .trans (.semi_empty_left _) (.trans (.symm (.semi_empty_right _)) hΔe))
          | true =>
              simp only [choiceErgoContext, he, ↓reduceIte] at hΔe
              rcases hequiv_zero_of_semi hΔe with ⟨hΔnil, rfl⟩
              have h1p := (h2 hm).1 (.form φ) (isLJSuccedent_form φ) (by
                simp only [choiceErgoContext, he, ↓reduceIte]
                exact .trans (.semi_congr (.refl _) hΔnil) (.semi_empty_right _))
              have h2p := (h2 hm).2 (.form ψ) (isLJSuccedent_form ψ) (by
                simp only [choiceErgoContext, he, ↓reduceIte]
                exact .trans (.semi_congr (.refl _) hΔnil) (.semi_empty_right _))
              exact .andR h1p h2p
      | andL1 φ ψ e Γ Δ =>
          have hprem := h1 hm Δ₀ hΔ₀ hΔe
          cases he : e.eval I with
          | false =>
              simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte] at hprem ⊢
              exact hprem
          | true =>
              simp only [choiceErgoContext, he, ↓reduceIte] at hprem ⊢
              exact .andL1 φ ψ hΔ₀ hprem
      | andL2 φ ψ e Γ Δ =>
          have hprem := h1 hm Δ₀ hΔ₀ hΔe
          cases he : e.eval I with
          | false =>
              simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte] at hprem ⊢
              exact hprem
          | true =>
              simp only [choiceErgoContext, he, ↓reduceIte] at hprem ⊢
              exact .andL2 φ ψ hΔ₀ hprem
      | orL φ ψ e Γ Δ =>
          have h1p := (h2 hm).1 Δ₀ hΔ₀ hΔe
          have h2p := (h2 hm).2 Δ₀ hΔ₀ hΔe
          cases he : e.eval I with
          | false =>
              simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte] at h1p ⊢
              exact h1p
          | true =>
              simp only [choiceErgoContext, he, ↓reduceIte] at h1p h2p ⊢
              exact .orL φ ψ hΔ₀ h1p h2p
      | orR1 φ ψ e Γ Δ =>
          cases he : e.eval I with
          | false =>
              simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte] at hΔe
              exact h1 hm Δ₀ hΔ₀ (by
                simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte]; exact hΔe)
          | true =>
              simp only [choiceErgoContext, he, ↓reduceIte] at hΔe
              rcases hequiv_zero_of_semi hΔe with ⟨hΔnil, rfl⟩
              exact .orR1 φ ψ (h1 hm (.form φ) (isLJSuccedent_form φ) (by
                simp only [choiceErgoContext, he, ↓reduceIte]
                exact .trans (.semi_congr hΔnil (.refl _)) (.semi_empty_left _)))
      | orR2 φ ψ e Γ Δ =>
          cases he : e.eval I with
          | false =>
              simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte] at hΔe
              exact h1 hm Δ₀ hΔ₀ (by
                simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte]; exact hΔe)
          | true =>
              simp only [choiceErgoContext, he, ↓reduceIte] at hΔe
              rcases hequiv_zero_of_semi hΔe with ⟨hΔnil, rfl⟩
              exact .orR2 φ ψ (h1 hm (.form ψ) (isLJSuccedent_form ψ) (by
                simp only [choiceErgoContext, he, ↓reduceIte]
                exact .trans (.semi_congr hΔnil (.refl _)) (.semi_empty_left _)))
      | impR φ ψ e Γ Δ =>
          cases he : e.eval I with
          | false =>
              simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte] at hΔe
              have hprem := h1 hm Δ₀ hΔ₀ (by
                simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte]; exact hΔe)
              simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte] at hprem
              exact .exch hΔ₀ (.symm (.comma_empty_left _)) (.refl _) hprem
          | true =>
              simp only [choiceErgoContext, he, ↓reduceIte] at hΔe
              rcases hequiv_zero_of_semi hΔe with ⟨hΔnil, rfl⟩
              have hprem := h1 hm (.form ψ) (isLJSuccedent_form ψ) (by
                simp only [choiceErgoContext, he, ↓reduceIte]
                exact .trans (.semi_congr hΔnil (.refl _)) (.semi_empty_left _))
              simp only [choiceErgoContext, he, ↓reduceIte] at hprem
              exact .impR φ ψ hprem
      | impL φ ψ e x Γ₁ Γ₂ Δ₁ Δ₂ =>
          have hlen12 := hlen_le hΔe
          simp only [choiceErgoContext, iplContextFormulas_semi, List.length_append] at hlen12
          have hsplit : (IPLContextEquiv (choiceErgoContext I Δ₁) Δ₀ ∧
              IPLContextEquiv (choiceErgoContext I Δ₂) iplEmpty) ∨
            (IPLContextEquiv (choiceErgoContext I Δ₁) iplEmpty ∧
              IPLContextEquiv (choiceErgoContext I Δ₂) Δ₀) := by
            by_cases h10 : (iplContextFormulas (choiceErgoContext I Δ₁)).length = 0
            · have hnil1 := IPLContextEquiv.of_formulas_nil (List.eq_nil_of_length_eq_zero h10)
              exact Or.inr ⟨hnil1, .trans (.symm (.semi_empty_left _))
                (.trans (.semi_congr (.symm hnil1) (.refl _)) hΔe)⟩
            · have h20 : (iplContextFormulas (choiceErgoContext I Δ₂)).length = 0 := by omega
              have hnil2 := IPLContextEquiv.of_formulas_nil (List.eq_nil_of_length_eq_zero h20)
              exact Or.inl ⟨.trans (.symm (.semi_empty_right _))
                (.trans (.semi_congr (.refl _) (.symm hnil2)) hΔe), hnil2⟩
          have h2_of_Δ₂ : ∀ Δ₂', IsLJSuccedent Δ₂' →
              IPLContextEquiv (choiceErgoContext I Δ₂) Δ₂' →
              LJProves (choiceErgoContext I (.comma (.form ψ e) Γ₂)) Δ₂' := (h2 hm).2
          have h_left_or_right :
              (LJProves (choiceErgoContext I Γ₁) Δ₀ ∧
                ∃ Δ₂', IsLJSuccedent Δ₂' ∧ IPLContextEquiv (choiceErgoContext I Δ₂) Δ₂') ∨
              (LJProves (choiceErgoContext I Γ₁) iplEmpty ∧
                ∃ Δ₂', IsLJSuccedent Δ₂' ∧ IPLContextEquiv (choiceErgoContext I Δ₂) Δ₂') ∨
              (e.eval I = true ∧ LJProves (choiceErgoContext I Γ₁) (.form φ) ∧
                LJProves (iplComma (.form ψ) (choiceErgoContext I Γ₂)) Δ₀) := by
            rcases hsplit with ⟨hΔ₁eq, hΔ₂nil⟩ | ⟨hΔ₁nil, hΔ₂eq⟩
            · cases hx : x.eval I with
              | false =>
                  have hxbar : (IPLBoolExpr.compl x).eval I = true := by simp [hx]
                  have hm0 : (IPLBoolExpr.mul e x).eval I = false := by simp [hx]
                  have h1p := (h2 hm).1 Δ₀ hΔ₀ (by
                    simp only [choiceErgoContext, hm0, Bool.false_eq_true, ↓reduceIte,
                      choiceErgoContext_scale_true hxbar]
                    exact .trans (.semi_empty_right _) hΔ₁eq)
                  exact Or.inl ⟨h1p, iplEmpty, isLJSuccedent_empty, hΔ₂nil⟩
              | true =>
                  have hxbar : (IPLBoolExpr.compl x).eval I = false := by simp [hx]
                  cases he : e.eval I with
                  | false =>
                      have h1p := (h2 hm).1 iplEmpty isLJSuccedent_empty (by
                        simp only [choiceErgoContext, IPLBoolExpr.eval_mul, he, hx]
                        exact .trans (.semi_empty_right _)
                          (choiceErgoContext_scale_false_equiv hxbar Δ₁))
                      exact Or.inr (Or.inl ⟨h1p, iplEmpty, isLJSuccedent_empty, hΔ₂nil⟩)
                  | true =>
                      have h1p := (h2 hm).1 (.form φ) (isLJSuccedent_form φ) (by
                        simp only [choiceErgoContext, IPLBoolExpr.eval_mul, he, hx]
                        exact .trans (.semi_congr
                          (choiceErgoContext_scale_false_equiv hxbar Δ₁) (.refl _))
                          (.semi_empty_left _))
                      have h2p := h2_of_Δ₂ iplEmpty isLJSuccedent_empty hΔ₂nil
                      simp only [choiceErgoContext, he, ↓reduceIte] at h2p
                      exact Or.inr (Or.inr ⟨rfl, h1p, h2p.weaken_empty_succedent hΔ₀⟩)
            · cases hx : x.eval I with
              | false =>
                  have hxbar : (IPLBoolExpr.compl x).eval I = true := by simp [hx]
                  have hm0 : (IPLBoolExpr.mul e x).eval I = false := by simp [hx]
                  have h1p := (h2 hm).1 iplEmpty isLJSuccedent_empty (by
                    simp only [choiceErgoContext, hm0, Bool.false_eq_true, ↓reduceIte,
                      choiceErgoContext_scale_true hxbar]
                    exact .trans (.semi_empty_right _) hΔ₁nil)
                  exact Or.inr (Or.inl ⟨h1p, Δ₀, hΔ₀, hΔ₂eq⟩)
              | true =>
                  have hxbar : (IPLBoolExpr.compl x).eval I = false := by simp [hx]
                  cases he : e.eval I with
                  | false =>
                      have h1p := (h2 hm).1 iplEmpty isLJSuccedent_empty (by
                        simp only [choiceErgoContext, IPLBoolExpr.eval_mul, he, hx]
                        exact .trans (.semi_empty_right _)
                          (choiceErgoContext_scale_false_equiv hxbar Δ₁))
                      exact Or.inr (Or.inl ⟨h1p, Δ₀, hΔ₀, hΔ₂eq⟩)
                  | true =>
                      have h1p := (h2 hm).1 (.form φ) (isLJSuccedent_form φ) (by
                        simp only [choiceErgoContext, IPLBoolExpr.eval_mul, he, hx]
                        exact .trans (.semi_congr
                          (choiceErgoContext_scale_false_equiv hxbar Δ₁) (.refl _))
                          (.semi_empty_left _))
                      have h2p := h2_of_Δ₂ Δ₀ hΔ₀ hΔ₂eq
                      simp only [choiceErgoContext, he, ↓reduceIte] at h2p
                      exact Or.inr (Or.inr ⟨rfl, h1p, h2p⟩)
          rcases h_left_or_right with ⟨h1p, Δ₂', hΔ₂', hΔ₂eq⟩ | ⟨h1p, Δ₂', hΔ₂', hΔ₂eq⟩ |
            ⟨he, h1p, h2p⟩
          · have h2p := h2_of_Δ₂ Δ₂' hΔ₂' hΔ₂eq
            have hΓ₂c : ∃ Γ₂', IsCommaContext Γ₂' ∧
                IPLContextEquiv (choiceErgoContext I Γ₂) Γ₂' := by
              rcases h2p.exists_isCommaContext_equiv with ⟨Γc, hΓc, hec⟩
              exact (IPLContextEquiv.comma_components_equiv_isCommaContext hΓc hec).2
            have h12 : LJProves (iplComma (choiceErgoContext I Γ₁) (choiceErgoContext I Γ₂)) Δ₀ :=
              .exch hΔ₀ (.comma_comm _ _) (.refl _) (h1p.weaken_left_of_equiv_comma hΓ₂c)
            cases he : e.eval I with
            | false =>
                simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte]
                exact .exch hΔ₀ (.comma_empty_left _) (.refl _) h12
            | true =>
                simp only [choiceErgoContext, he, ↓reduceIte]
                exact .wL (iplImp φ ψ) hΔ₀ h12
          · have h2p := h2_of_Δ₂ Δ₂' hΔ₂' hΔ₂eq
            have hΓ₂c : ∃ Γ₂', IsCommaContext Γ₂' ∧
                IPLContextEquiv (choiceErgoContext I Γ₂) Γ₂' := by
              rcases h2p.exists_isCommaContext_equiv with ⟨Γc, hΓc, hec⟩
              exact (IPLContextEquiv.comma_components_equiv_isCommaContext hΓc hec).2
            have h12 : LJProves (iplComma (choiceErgoContext I Γ₁) (choiceErgoContext I Γ₂)) Δ₀ :=
              (LJProves.exch isLJSuccedent_empty (.comma_comm _ _) (.refl _)
                (h1p.weaken_left_of_equiv_comma hΓ₂c)).weaken_empty_succedent hΔ₀
            cases he : e.eval I with
            | false =>
                simp only [choiceErgoContext, he, Bool.false_eq_true, ↓reduceIte]
                exact .exch hΔ₀ (.comma_empty_left _) (.refl _) h12
            | true =>
                simp only [choiceErgoContext, he, ↓reduceIte]
                exact .wL (iplImp φ ψ) hΔ₀ h12
          · simp only [choiceErgoContext, he, ↓reduceIte]
            exact .impL φ ψ hΔ₀ h1p h2p

/-- Global soundness of `LK ⊕ B` under the choice ergo `σ` on all `LJ` sequents (succedents with
at most one formula). -/
theorem lkBool_isSoundFor_lj {A : Type u} {X : Type v}
    {Γ Δ : PropContext (iplAlphabet A)} (hΔ : IsLJSuccedent Δ)
    (hp : ConstraintProves (lkBoolCalculus A X) evalIPLBoolEq choiceErgo (Γ, Δ)) :
    LJProves Γ Δ := by
  rcases hp with ⟨t, ht, I, hsc, hroot⟩
  have h1 : choiceErgoContext I t.root.1 = Γ := congrArg Prod.fst hroot
  have h2 : choiceErgoContext I t.root.2 = Δ := congrArg Prod.snd hroot
  rw [← h1]
  exact lkBool_sound_aux I t ht hsc Δ hΔ (h2 ▸ .refl Δ)

private theorem isConstraintReduction_step1 {S C : Type*} {R : ConstraintCalculus S C}
    {r : ConstraintRule S C} (hr : r ∈ R) {s p₁ : S} (happ : r s [.inl p₁]) {evalC : C → Prop}
    (h₁ : ∃ t₁ : ReductionTree S C, IsConstraintReduction R t₁ ∧ t₁.root = p₁ ∧
      ∀ c ∈ t₁.sideConditions, evalC c) :
    ∃ t : ReductionTree S C, IsConstraintReduction R t ∧ t.root = s ∧
      ∀ c ∈ t.sideConditions, evalC c := by
  rcases h₁ with ⟨t₁, ht₁, hr₁, hc₁⟩
  refine ⟨.node s [.inl t₁], .node r hr ?_ ?_, rfl, ?_⟩
  · simpa only [List.map_cons, List.map_nil, Sum.map_inl, hr₁] using happ
  · intro t ht; rcases List.mem_singleton.mp ht with h; injection h with heq; subst heq; exact ht₁
  · intro c hc
    simp only [ReductionTree.sideConditions_node, List.flatMap_cons, List.flatMap_nil,
      Sum.elim_inl, List.append_nil] at hc
    exact hc₁ c hc

private theorem isConstraintReduction_step2 {S C : Type*} {R : ConstraintCalculus S C}
    {r : ConstraintRule S C} (hr : r ∈ R) {s p₁ p₂ : S} (happ : r s [.inl p₁, .inl p₂])
    {evalC : C → Prop}
    (h₁ : ∃ t₁ : ReductionTree S C, IsConstraintReduction R t₁ ∧ t₁.root = p₁ ∧
      ∀ c ∈ t₁.sideConditions, evalC c)
    (h₂ : ∃ t₂ : ReductionTree S C, IsConstraintReduction R t₂ ∧ t₂.root = p₂ ∧
      ∀ c ∈ t₂.sideConditions, evalC c) :
    ∃ t : ReductionTree S C, IsConstraintReduction R t ∧ t.root = s ∧
      ∀ c ∈ t.sideConditions, evalC c := by
  rcases h₁ with ⟨t₁, ht₁, hr₁, hc₁⟩
  rcases h₂ with ⟨t₂, ht₂, hr₂, hc₂⟩
  refine ⟨.node s [.inl t₁, .inl t₂], .node r hr ?_ ?_, rfl, ?_⟩
  · simpa only [List.map_cons, List.map_nil, Sum.map_inl, hr₁, hr₂] using happ
  · intro t ht
    rcases List.mem_cons.mp ht with h | h'
    · injection h with heq; subst heq; exact ht₁
    · rcases List.mem_singleton.mp h' with h; injection h with heq; subst heq; exact ht₂
  · intro c hc
    simp only [ReductionTree.sideConditions_node, List.flatMap_cons, List.flatMap_nil,
      Sum.elim_inl, List.append_nil, List.mem_append] at hc
    rcases hc with h | h
    · exact hc₁ c h
    · exact hc₂ c h

private theorem lkBool_complete_allTrue {A : Type u} {X : Type v} (I₀ : X → Bool)
    {Γ Δ : PropContext (iplAlphabet A)} (h : LJProves Γ Δ) :
    ∀ Γe Δe : EnrichedIPLDatum A X, Γe.allTrue I₀ → Δe.allTrue I₀ →
      choiceErgoContext I₀ Γe = Γ → choiceErgoContext I₀ Δe = Δ →
      ∃ t : ReductionTree (EnrichedIPLSequent A X) (IPLBoolEq X),
        IsConstraintReduction (lkBoolCalculus A X) t ∧
        t.root = (Γe, Δe) ∧
        ∀ c ∈ t.sideConditions, evalIPLBoolEq I₀ c := by
  have hm : LKBoolRule A X ∈ lkBoolCalculus A X := Set.mem_singleton _
  induction h with
  | ax φ =>
      intro Γe Δe hgt hdt hge hde
      rcases allTrue_form_inv hgt hge with ⟨e₁, he₁, rfl⟩
      rcases allTrue_form_inv hdt hde with ⟨e₂, he₂, rfl⟩
      refine ⟨.node (.form φ e₁, .form φ e₂) [.inr (e₁, .one), .inr (e₂, .one)],
        .node (LKBoolRule A X) hm (.ax φ e₁ e₂) (fun _ h => by simp at h), rfl, ?_⟩
      intro c hc
      simp only [ReductionTree.sideConditions_node, List.flatMap_cons, List.flatMap_nil,
        Sum.elim_inr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl
      · exact he₁
      · exact he₂
  | wL φ _ _ ih =>
      intro Γe Δe hgt hdt hge hde
      rcases allTrue_comma_inv hgt hge with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
      rcases allTrue_form_inv hat hae with ⟨e, _, rfl⟩
      exact isConstraintReduction_step1 hm (.wL φ e b Δe) (ih b Δe hbt hdt hbe hde)
  | wR φ _ ih =>
      intro Γe Δe hgt hdt hge hde
      rcases allTrue_form_inv hdt hde with ⟨e, _, rfl⟩
      exact isConstraintReduction_step1 hm (.exch _ _ _ _ (.refl _) (.symm (.semi_empty_left _)))
        (isConstraintReduction_step1 hm (.wR φ e Γe .empty) (ih Γe .empty hgt trivial hge rfl))
  | cL φ _ _ ih =>
      intro Γe Δe hgt hdt hge hde
      rcases allTrue_comma_inv hgt hge with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
      rcases allTrue_form_inv hat hae with ⟨e, he, rfl⟩
      exact isConstraintReduction_step1 hm (.cL φ e b Δe)
        (ih (.comma (.form φ e) (.comma (.form φ e) b)) Δe ⟨he, he, hbt⟩ hdt
          (by simp [choiceErgoContext, he, hbe]) hde)
  | exch _ hΓe hΔe _ ih =>
      intro Γe Δe hgt hdt hge hde
      rcases (enrichedEquiv_lift_allTrue I₀ hΓe).1 Γe hgt hge with ⟨Γe', hgt', hge', heΓ⟩
      rcases (enrichedEquiv_lift_allTrue I₀ hΔe).1 Δe hdt hde with ⟨Δe', hdt', hde', heΔ⟩
      exact isConstraintReduction_step1 hm (.exch _ _ _ _ heΓ heΔ) (ih Γe' Δe' hgt' hdt' hge' hde')
  | andR _ _ ih₁ ih₂ =>
      intro Γe Δe hgt hdt hge hde
      rcases allTrue_form_inv hdt hde with ⟨e, he, rfl⟩
      exact isConstraintReduction_step1 hm (.exch _ _ _ _ (.refl _) (.symm (.semi_empty_left _)))
        (isConstraintReduction_step2 hm (.andR _ _ e Γe .empty)
          (isConstraintReduction_step1 hm (.exch _ _ _ _ (.refl _) (.semi_empty_right _))
            (ih₁ Γe (.form _ e) hgt he hge (by simp [choiceErgoContext, he])))
          (isConstraintReduction_step1 hm (.exch _ _ _ _ (.refl _) (.semi_empty_right _))
            (ih₂ Γe (.form _ e) hgt he hge (by simp [choiceErgoContext, he]))))
  | andL1 φ ψ _ _ ih =>
      intro Γe Δe hgt hdt hge hde
      rcases allTrue_comma_inv hgt hge with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
      rcases allTrue_form_inv hat hae with ⟨e, he, rfl⟩
      exact isConstraintReduction_step1 hm (.andL1 φ ψ e b Δe)
        (ih (.comma (.form φ e) b) Δe ⟨he, hbt⟩ hdt (by simp [choiceErgoContext, he, hbe]) hde)
  | andL2 φ ψ _ _ ih =>
      intro Γe Δe hgt hdt hge hde
      rcases allTrue_comma_inv hgt hge with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
      rcases allTrue_form_inv hat hae with ⟨e, he, rfl⟩
      exact isConstraintReduction_step1 hm (.andL2 φ ψ e b Δe)
        (ih (.comma (.form ψ e) b) Δe ⟨he, hbt⟩ hdt (by simp [choiceErgoContext, he, hbe]) hde)
  | negR φ _ ih =>
      intro Γe Δe hgt hdt hge hde
      rcases allTrue_form_inv hdt hde with ⟨e, he, rfl⟩
      exact isConstraintReduction_step1 hm (.exch _ _ _ _ (.refl _) (.symm (.semi_empty_left _)))
        (isConstraintReduction_step1 hm (.negR φ e Γe .empty)
          (ih (.comma (.form φ e) Γe) .empty ⟨he, hgt⟩ trivial
            (by simp [choiceErgoContext, he, hge]) rfl))
  | orL φ ψ _ _ _ ih₁ ih₂ =>
      intro Γe Δe hgt hdt hge hde
      rcases allTrue_comma_inv hgt hge with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
      rcases allTrue_form_inv hat hae with ⟨e, he, rfl⟩
      exact isConstraintReduction_step2 hm (.orL φ ψ e b Δe)
        (ih₁ (.comma (.form φ e) b) Δe ⟨he, hbt⟩ hdt (by simp [choiceErgoContext, he, hbe]) hde)
        (ih₂ (.comma (.form ψ e) b) Δe ⟨he, hbt⟩ hdt (by simp [choiceErgoContext, he, hbe]) hde)
  | orR1 φ ψ _ ih =>
      intro Γe Δe hgt hdt hge hde
      rcases allTrue_form_inv hdt hde with ⟨e, he, rfl⟩
      exact isConstraintReduction_step1 hm (.exch _ _ _ _ (.refl _) (.symm (.semi_empty_left _)))
        (isConstraintReduction_step1 hm (.orR1 φ ψ e Γe .empty)
          (isConstraintReduction_step1 hm (.exch _ _ _ _ (.refl _) (.semi_empty_left _))
            (ih Γe (.form φ e) hgt he hge (by simp [choiceErgoContext, he]))))
  | orR2 φ ψ _ ih =>
      intro Γe Δe hgt hdt hge hde
      rcases allTrue_form_inv hdt hde with ⟨e, he, rfl⟩
      exact isConstraintReduction_step1 hm (.exch _ _ _ _ (.refl _) (.symm (.semi_empty_left _)))
        (isConstraintReduction_step1 hm (.orR2 φ ψ e Γe .empty)
          (isConstraintReduction_step1 hm (.exch _ _ _ _ (.refl _) (.semi_empty_left _))
            (ih Γe (.form ψ e) hgt he hge (by simp [choiceErgoContext, he]))))
  | negL φ _ ih =>
      intro Γe Δe hgt hdt hge hde
      rcases allTrue_comma_inv hgt hge with ⟨a, b, hat, hbt, hae, hbe, rfl⟩
      rcases allTrue_form_inv hat hae with ⟨e, he, rfl⟩
      have hemt := allTrue_empty_inv hdt hde; subst hemt
      have hmul : (IPLBoolExpr.mul e .one).eval I₀ = true := by simp [he]
      exact isConstraintReduction_step1 hm (.negL φ e .one b .empty)
        (isConstraintReduction_step1 hm (.exch _ _ _ _ (.refl _) (.semi_empty_left _))
          (ih b (.form φ (.mul e .one)) hbt hmul hbe (by simp [choiceErgoContext, hmul])))
  | impR φ ψ _ ih =>
      intro Γe Δe hgt hdt hge hde
      rcases allTrue_form_inv hdt hde with ⟨e, he, rfl⟩
      exact isConstraintReduction_step1 hm (.exch _ _ _ _ (.refl _) (.symm (.semi_empty_left _)))
        (isConstraintReduction_step1 hm (.impR φ ψ e Γe .empty)
          (isConstraintReduction_step1 hm (.exch _ _ _ _ (.refl _) (.semi_empty_left _))
            (ih (.comma (.form φ e) Γe) (.form ψ e) ⟨he, hgt⟩ he
              (by simp [choiceErgoContext, he, hge]) (by simp [choiceErgoContext, he]))))
  | impL φ ψ _ _ _ ih₁ ih₂ =>
      intro Γe Δe hgt hdt hge hde
      rcases allTrue_comma_inv hgt hge with ⟨a, bc, hat, hbct, hae, hbce, rfl⟩
      rcases allTrue_form_inv hat hae with ⟨e, he, rfl⟩
      rcases allTrue_comma_inv hbct hbce with ⟨b, c, hbt, hct, hbe, hce, rfl⟩
      have hmul : (IPLBoolExpr.mul e .one).eval I₀ = true := by simp [he]
      exact isConstraintReduction_step1 hm (.exch _ _ _ _ (.refl _) (.symm (.semi_empty_left _)))
        (isConstraintReduction_step2 hm (.impL φ ψ e .one b c .empty Δe)
          (isConstraintReduction_step1 hm (.exch _ _ _ _ (.refl _) (.semi_empty_left _))
            (ih₁ b (.form φ (.mul e .one)) hbt hmul hbe (by simp [choiceErgoContext, hmul])))
          (ih₂ (.comma (.form ψ e) c) Δe ⟨he, hct⟩ hdt
            (by simp [choiceErgoContext, he, hce]) hde))

/-- Global completeness of `LK ⊕ B` under the choice ergo `σ` for `LJ`: every `LJ`-provable
sequent is provable in `LK ⊕ B`. -/
theorem lkBool_isCompleteFor_lj {A : Type u} {X : Type v}
    {Γ Δ : PropContext (iplAlphabet A)} (h : LJProves Γ Δ) :
    ConstraintProves (lkBoolCalculus A X) evalIPLBoolEq choiceErgo (Γ, Δ) := by
  let I₀ : X → Bool := fun _ => true
  rcases lkBool_complete_allTrue I₀ h (enrichContextWith .one Γ) (enrichContextWith .one Δ)
      (enrichContextWith_allTrue I₀ rfl Γ) (enrichContextWith_allTrue I₀ rfl Δ)
      (choiceErgoContext_enrichContextWith_one I₀ Γ)
      (choiceErgoContext_enrichContextWith_one I₀ Δ) with ⟨t, ht, hroot, hsc⟩
  exact ⟨t, ht, I₀, hsc, by
    rw [hroot, choiceErgo_apply, choiceErgoContext_enrichContextWith_one,
      choiceErgoContext_enrichContextWith_one]⟩

/-- On all `LJ` sequents (succedents with at most one formula), provability in `LK ⊕ B` under
the choice ergo `σ` coincides with `LJ`-provability. -/
theorem lkBool_proves_iff_ljProves {A : Type u} {X : Type v}
    {Γ Δ : PropContext (iplAlphabet A)} (hΔ : IsLJSuccedent Δ) :
    ConstraintProves (lkBoolCalculus A X) evalIPLBoolEq choiceErgo (Γ, Δ) ↔ LJProves Γ Δ :=
  ⟨lkBool_isSoundFor_lj hΔ, lkBool_isCompleteFor_lj⟩

/-! ### Source-Discrepancy Counterexample Witnesses (Section 6.1) -/

/-- `LK ⊕ B` proves the multi-conclusion sequent `∅ ▷ (p → q) ; (q → p)`, which lies outside the
single-succedent domain of `LJ`. -/
theorem lkBool_not_lj_multiSuccedent (A : Type u) (X : Type v) (p q : A) :
    let φ : PropExpr (iplAlphabet A) := iplImp (.atom p) (.atom q)
    let ψ : PropExpr (iplAlphabet A) := iplImp (.atom q) (.atom p)
    ConstraintProves (lkBoolCalculus A X) evalIPLBoolEq choiceErgo
      (iplEmpty, iplSemi (.form φ) (.form ψ)) ∧
    ¬ LJProves iplEmpty (iplSemi (.form φ) (.form ψ)) := by
  intro φ ψ
  have hm : LKBoolRule A X ∈ lkBoolCalculus A X := Set.mem_singleton _
  let I₀ : X → Bool := fun _ => true
  have hnotlj : ¬ LJProves iplEmpty (iplSemi (.form φ) (.form ψ)) := by
    intro hp
    have hsucc := hp.isLJSuccedent
    rcases hsucc with ⟨_, h⟩ | h <;> cases h
  refine ⟨?_, hnotlj⟩
  let s7 : EnrichedIPLSequent A X := (.form (.atom p) .one, .form (.atom p) .one)
  have ht7 : ∃ t : ReductionTree (EnrichedIPLSequent A X) (IPLBoolEq X),
      IsConstraintReduction (lkBoolCalculus A X) t ∧ t.root = s7 ∧
      ∀ c ∈ t.sideConditions, evalIPLBoolEq I₀ c := by
    refine ⟨.node s7 [.inr (.one, .one), .inr (.one, .one)],
      .node (LKBoolRule A X) hm (.ax (.atom p) .one .one) (fun _ h => by simp at h), rfl, ?_⟩
    intro c hc
    simp only [ReductionTree.sideConditions_node, List.flatMap_cons, List.flatMap_nil,
      Sum.elim_inr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, or_self] at hc
    subst hc; rfl
  have ht6 := isConstraintReduction_step1 hm (.exch _ _ _ _ (.comma_empty_right _) (.refl _)) ht7
  have ht5 := isConstraintReduction_step1 hm (.wL (.atom q) .one _ _) ht6
  have ht4 := isConstraintReduction_step1 hm (.exch _ _ _ _
    (.trans (.symm (.comma_assoc _ _ _))
      (.trans (.comma_congr (.comma_comm _ _) (.refl _)) (.comma_assoc _ _ _))) (.refl _)) ht5
  have ht3 := isConstraintReduction_step1 hm (.wR (.atom q) .one _ _) ht4
  have ht2 := isConstraintReduction_step1 hm (.impR (.atom p) (.atom q) .one _ _) ht3
  have ht1 := isConstraintReduction_step1 hm (.exch _ _ _ _ (.refl _) (.semi_comm _ _)) ht2
  have ht0 := isConstraintReduction_step1 hm (.impR (.atom q) (.atom p) .one _ _) ht1
  rcases ht0 with ⟨t, ht, hroot, hsc⟩
  exact ⟨t, ht, I₀, hsc, by rw [hroot]; rfl⟩

/-- Uninherited-label variant of `LK ⊕ B`'s `¬_L` rule in which the premise carries `φ · x`
rather than `φ · (e · x)`. -/
inductive LKBoolLitNegLRule (A : Type u) (X : Type v) :
    ConstraintRule (EnrichedIPLSequent A X) (IPLBoolEq X) where
  | base {s ps} : LKBoolRule A X s ps → LKBoolLitNegLRule A X s ps
  | negL_uninherited (φ : PropExpr (iplAlphabet A)) (e x : IPLBoolExpr X)
      (Γ Δ : EnrichedIPLDatum A X) :
      LKBoolLitNegLRule A X (.comma (.form (iplNeg φ) e) Γ, Δ)
        [.inl (Γ, .semi (Δ.scale (.compl x)) (.form φ x))]

private def ljFormHold {A : Type u} (v : A → Prop) : PropExpr (iplAlphabet A) → Prop
  | .atom a => v a
  | .op .and args =>
      ljFormHold v (args ⟨0, Nat.zero_lt_two⟩) ∧ ljFormHold v (args ⟨1, Nat.one_lt_two⟩)
  | .op .or args =>
      ljFormHold v (args ⟨0, Nat.zero_lt_two⟩) ∨ ljFormHold v (args ⟨1, Nat.one_lt_two⟩)
  | .op .imp args =>
      ljFormHold v (args ⟨0, Nat.zero_lt_two⟩) → ljFormHold v (args ⟨1, Nat.one_lt_two⟩)
  | .op .neg args => ¬ ljFormHold v (args ⟨0, Nat.zero_lt_one⟩)

private def ljCtxHoldL {A : Type u} (v : A → Prop) : PropContext (iplAlphabet A) → Prop
  | .form φ => ljFormHold v φ
  | .ctor .empty _ => True
  | .ctor .comma args | .ctor .semi args =>
      ljCtxHoldL v (args ⟨0, Nat.zero_lt_two⟩) ∧ ljCtxHoldL v (args ⟨1, Nat.one_lt_two⟩)

private def ljCtxHoldR {A : Type u} (v : A → Prop) : PropContext (iplAlphabet A) → Prop
  | .form φ => ljFormHold v φ
  | .ctor .empty _ => False
  | .ctor .comma args | .ctor .semi args =>
      ljCtxHoldR v (args ⟨0, Nat.zero_lt_two⟩) ∨ ljCtxHoldR v (args ⟨1, Nat.one_lt_two⟩)

private theorem ljCtxHoldL_equiv {A : Type u} (v : A → Prop)
    {Γ Δ : PropContext (iplAlphabet A)} (h : IPLContextEquiv Γ Δ) :
    ljCtxHoldL v Γ ↔ ljCtxHoldL v Δ := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comma_congr _ _ ih₁ ih₂ | semi_congr _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | comma_assoc _ _ _ | semi_assoc _ _ _ => exact and_assoc
  | comma_comm _ _ | semi_comm _ _ => exact and_comm
  | comma_empty_left _ | semi_empty_left _ => exact iff_of_eq (true_and _)
  | comma_empty_right _ | semi_empty_right _ => exact iff_of_eq (and_true _)

private theorem ljCtxHoldR_equiv {A : Type u} (v : A → Prop)
    {Γ Δ : PropContext (iplAlphabet A)} (h : IPLContextEquiv Γ Δ) :
    ljCtxHoldR v Γ ↔ ljCtxHoldR v Δ := by
  induction h with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comma_congr _ _ ih₁ ih₂ | semi_congr _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | comma_assoc _ _ _ | semi_assoc _ _ _ => exact or_assoc
  | comma_comm _ _ | semi_comm _ _ => exact or_comm
  | comma_empty_left _ | semi_empty_left _ => exact iff_of_eq (false_or _)
  | comma_empty_right _ | semi_empty_right _ => exact iff_of_eq (or_false _)

private theorem ljProves_prop_sound {A : Type u} (v : A → Prop)
    {Γ Δ : PropContext (iplAlphabet A)} (h : LJProves Γ Δ) :
    ljCtxHoldL v Γ → ljCtxHoldR v Δ := by
  induction h with
  | ax _ => exact id
  | wL _ _ _ ih => exact fun ⟨_, hΓ⟩ => ih hΓ
  | wR _ _ ih => exact fun hΓ => False.elim (ih hΓ)
  | cL _ _ _ ih => exact fun ⟨hφ, hΓ⟩ => ih ⟨hφ, hφ, hΓ⟩
  | exch _ hΓe hΔe _ ih =>
      exact fun hΓ => (ljCtxHoldR_equiv v hΔe).mpr (ih ((ljCtxHoldL_equiv v hΓe).mp hΓ))
  | andR _ _ ih₁ ih₂ => exact fun hΓ => ⟨ih₁ hΓ, ih₂ hΓ⟩
  | andL1 _ _ _ _ ih => exact fun ⟨⟨hφ, _⟩, hΓ⟩ => ih ⟨hφ, hΓ⟩
  | andL2 _ _ _ _ ih => exact fun ⟨⟨_, hψ⟩, hΓ⟩ => ih ⟨hψ, hΓ⟩
  | negR _ _ ih => exact fun hΓ hφ => ih ⟨hφ, hΓ⟩
  | orL _ _ _ _ _ ih₁ ih₂ =>
      rintro ⟨hφ | hψ, hΓ⟩
      · exact ih₁ ⟨hφ, hΓ⟩
      · exact ih₂ ⟨hψ, hΓ⟩
  | orR1 _ _ _ ih => exact fun hΓ => Or.inl (ih hΓ)
  | orR2 _ _ _ ih => exact fun hΓ => Or.inr (ih hΓ)
  | negL _ _ ih => exact fun ⟨hn, hΓ⟩ => hn (ih hΓ)
  | impR _ _ _ ih => exact fun hΓ hφ => ih ⟨hφ, hΓ⟩
  | impL _ _ _ _ _ ih₁ ih₂ => exact fun ⟨himp, hΓ₁, hΓ₂⟩ => ih₂ ⟨himp (ih₁ hΓ₁), hΓ₂⟩

/-- If `¬_L^B` does not inherit the principal label `e` onto `φ` (writing `φ · x` instead of
`φ · (e · x)`), then from `¬p · 0 , p · 1 ▷ q · 1` an inactive principal formula `¬p · 0` fires
`¬_L^B` with `x = 1` and proves `∅ , p ▷ q` under the choice ergo even when `p ≠ q` makes
`∅ , p ▷ q` unprovable in `LJ`. -/
theorem lkBool_uninherited_negL_unsound {A : Type u} (X : Type v) {p q : A} (hpq : p ≠ q) :
    ConstraintProves ({LKBoolLitNegLRule A X} :
      ConstraintCalculus (EnrichedIPLSequent A X) (IPLBoolEq X)) evalIPLBoolEq choiceErgo
      (iplComma iplEmpty (.form (.atom p)), .form (.atom q)) ∧
      ¬ LJProves (iplComma iplEmpty (.form (.atom p))) (.form (.atom q)) := by
  refine ⟨?_, fun hlj => hpq.symm (ljProves_prop_sound (· = p) hlj ⟨trivial, rfl⟩)⟩
  let R : ConstraintCalculus (EnrichedIPLSequent A X) (IPLBoolEq X) := {LKBoolLitNegLRule A X}
  have hm : LKBoolLitNegLRule A X ∈ R := Set.mem_singleton _
  let I₀ : X → Bool := fun _ => true
  let s3 : EnrichedIPLSequent A X := (.form (.atom p) .one, .form (.atom p) .one)
  have ht3 : ∃ t : ReductionTree (EnrichedIPLSequent A X) (IPLBoolEq X),
      IsConstraintReduction R t ∧ t.root = s3 ∧ ∀ c ∈ t.sideConditions, evalIPLBoolEq I₀ c := by
    refine ⟨.node s3 [.inr (.one, .one), .inr (.one, .one)],
      .node (LKBoolLitNegLRule A X) hm (.base (.ax (.atom p) .one .one))
        (fun _ h => by simp at h), rfl, ?_⟩
    intro c hc
    simp only [ReductionTree.sideConditions_node, List.flatMap_cons, List.flatMap_nil,
      Sum.elim_inr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, or_self] at hc
    subst hc; rfl
  have ht2 := isConstraintReduction_step1 hm
    (.base (.wR (.atom q) (.mul .one (.compl .one)) (.form (.atom p) .one) (.form (.atom p) .one)))
    ht3
  have ht1 := isConstraintReduction_step1 hm (.base (.exch _ _ _ _ (.refl _) (.semi_comm _ _))) ht2
  have ht0 := isConstraintReduction_step1 hm
    (.negL_uninherited (.atom p) .zero .one (.form (.atom p) .one) (.form (.atom q) .one)) ht1
  rcases ht0 with ⟨t, ht, hroot, hsc⟩
  exact ⟨t, ht, I₀, hsc, by rw [hroot]; rfl⟩

end Papers.arxiv_2301_02125
