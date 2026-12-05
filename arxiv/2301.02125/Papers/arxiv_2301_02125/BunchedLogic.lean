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

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Order.BooleanAlgebra.Basic

import Mathlib.Data.Finsupp.Basic

/-!
# Bunched Implications, Boolean Constraints, and Annotated Bunches

This module formalizes the syntax, sequent calculus, resource-monoid semantics, and Boolean
annotation infrastructure from Section 2 of Gheorghiu and Pym,
*"Defining Logical Systems via Algebraic Constraints on Proofs"* (`arXiv:2301.02125v1`):

1. Boolean algebra expressions (`BoolExpr`) and quantifier-free Boolean constraint formulae
   (`BoolConstraint`), evaluated both in an arbitrary `BooleanAlgebra B` and in `Bool`.
2. Formulae (`BIFormula`), bunches (`Bunch`), one-hole bunch contexts (`BunchCtx`), and coherent
   equivalence (`BunchEquiv`) for the Logic of Bunched Implications (BI).
3. The BI sequent calculus `LBI` (`LBIDeriv`, `LBIProves`), resource-monoid Kripke semantics over
   an arbitrary `AddCommMonoid M` (`formDenote`, `bunchDenote`), soundness (`LBIDeriv.sound`), and
   the succeeding and failing multiplicative distribution branches of Example 2.1.
4. Boolean-annotated bunches (`AnnBunch`), annotated one-hole contexts (`AnnBunchCtx`), valuation
   and variable-renaming operations, and constraint-guarded coherent equivalence (`AnnCondEquiv`,
   `AnnCondEquiv.sound`).

## Main declarations

- `Papers.arxiv_2301_02125.BoolExpr`, `Papers.arxiv_2301_02125.BoolExpr.eval`,
  `Papers.arxiv_2301_02125.BoolExpr.evalBool`
- `Papers.arxiv_2301_02125.BoolConstraint`, `Papers.arxiv_2301_02125.BoolConstraint.Holds`,
  `Papers.arxiv_2301_02125.BoolConstraint.evalBool`,
  `Papers.arxiv_2301_02125.BoolConstraint.conj`
- `Papers.arxiv_2301_02125.BIFormula`, `Papers.arxiv_2301_02125.Bunch`,
  `Papers.arxiv_2301_02125.BunchCtx`, `Papers.arxiv_2301_02125.BunchEquiv`,
  `Papers.arxiv_2301_02125.BunchEquiv.equivalence`,
  `Papers.arxiv_2301_02125.BunchCtx.fill_congr`
- `Papers.arxiv_2301_02125.LBIDeriv`, `Papers.arxiv_2301_02125.LBIProves`,
  `Papers.arxiv_2301_02125.formDenote`, `Papers.arxiv_2301_02125.bunchDenote`,
  `Papers.arxiv_2301_02125.LBIDeriv.sound`
- `Papers.arxiv_2301_02125.exampleLBI_succeeds`,
  `Papers.arxiv_2301_02125.exampleLBI_fails_left`,
  `Papers.arxiv_2301_02125.exampleLBI_fails_right`
- `Papers.arxiv_2301_02125.AnnBunch`, `Papers.arxiv_2301_02125.AnnBunchCtx`,
  `Papers.arxiv_2301_02125.AnnCondEquiv`, `Papers.arxiv_2301_02125.AnnCondEquiv.sound`,
  `Papers.arxiv_2301_02125.boolAlgebra_add_comm_typo_refuted`

## Source correspondence

Anchored to `main.tex` (, lines 117–278 and
372–380):
- BI formulae, bunches, sub-bunch contexts, and coherent equivalence: lines 119–141.
- Sequent calculus `LBI`: Figure 1 (, lines 144–205).
- Multiplicative distribution example in `LBI`: Example 2.1 (,
  lines 223–246).
- Boolean algebra presentation and expressions: lines 252–268.
- Annotated bunches `Γ · V` and bunch valuations `ν_I`: lines 269–278 and 372–380.

## Formalization Notes

- In the inline Boolean algebra axiom table (`main.tex`, line 255), commutativity of `+` is
  typeset as `a + b = b + c` instead of `a + b = b + a`, which collapses every nontrivial Boolean
  algebra (`boolAlgebra_add_comm_typo_refuted`); we use Mathlib's `BooleanAlgebra` typeclass.
  Figure 2 notation discrepancies for `LBI_B` are documented and separated in
  `Papers.arxiv_2301_02125.BunchedRDvBC`.
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

/-! ### Boolean Expressions and Quantifier-Free Constraints -/

/-- Boolean algebra term language over variables in `X`. -/
inductive BoolExpr (X : Type*) : Type _
  | var (x : X)
  | zero
  | one
  | add (e₁ e₂ : BoolExpr X)
  | mul (e₁ e₂ : BoolExpr X)
  | compl (e : BoolExpr X)
  deriving DecidableEq

namespace BoolExpr

variable {X : Type*}

/-- Evaluate a `BoolExpr X` in an arbitrary `BooleanAlgebra B` under an assignment `I : X → B`. -/
def eval {B : Type*} [BooleanAlgebra B] (I : X → B) : BoolExpr X → B
  | .var x => I x
  | .zero => ⊥
  | .one => ⊤
  | .add e₁ e₂ => eval I e₁ ⊔ eval I e₂
  | .mul e₁ e₂ => eval I e₁ ⊓ eval I e₂
  | .compl e => (eval I e)ᶜ

@[simp, grind =] theorem eval_var {B : Type*} [BooleanAlgebra B] (I : X → B) (x : X) :
    eval I (.var x) = I x := rfl
@[simp, grind =] theorem eval_zero {B : Type*} [BooleanAlgebra B] (I : X → B) :
    eval I .zero = ⊥ := rfl
@[simp, grind =] theorem eval_one {B : Type*} [BooleanAlgebra B] (I : X → B) :
    eval I .one = ⊤ := rfl
@[simp, grind =] theorem eval_add {B : Type*} [BooleanAlgebra B] (I : X → B) (e₁ e₂ : BoolExpr X) :
    eval I (.add e₁ e₂) = eval I e₁ ⊔ eval I e₂ := rfl
@[simp, grind =] theorem eval_mul {B : Type*} [BooleanAlgebra B] (I : X → B) (e₁ e₂ : BoolExpr X) :
    eval I (.mul e₁ e₂) = eval I e₁ ⊓ eval I e₂ := rfl
@[simp, grind =] theorem eval_compl {B : Type*} [BooleanAlgebra B] (I : X → B) (e : BoolExpr X) :
    eval I (.compl e) = (eval I e)ᶜ := rfl

/-- Evaluate a `BoolExpr X` in the two-element Boolean algebra `Bool`. -/
def evalBool (I : X → Bool) : BoolExpr X → Bool := eval I

/-- Definitional expansion of `BoolExpr.evalBool`. -/
theorem evalBool_def (I : X → Bool) (e : BoolExpr X) : evalBool I e = eval I e := rfl

@[simp, grind =] theorem evalBool_var (I : X → Bool) (x : X) : evalBool I (.var x) = I x := rfl
@[simp, grind =] theorem evalBool_zero (I : X → Bool) : evalBool I .zero = false := rfl
@[simp, grind =] theorem evalBool_one (I : X → Bool) : evalBool I .one = true := rfl
@[simp, grind =] theorem evalBool_add (I : X → Bool) (e₁ e₂ : BoolExpr X) :
    evalBool I (.add e₁ e₂) = (evalBool I e₁ || evalBool I e₂) := rfl
@[simp, grind =] theorem evalBool_mul (I : X → Bool) (e₁ e₂ : BoolExpr X) :
    evalBool I (.mul e₁ e₂) = (evalBool I e₁ && evalBool I e₂) := rfl
@[simp, grind =] theorem evalBool_compl (I : X → Bool) (e : BoolExpr X) :
    evalBool I (.compl e) = !(evalBool I e) := rfl

/-- Multiplication of Boolean expressions simplifying syntactic multiplicative units `.one`. -/
def smartMul : BoolExpr X → BoolExpr X → BoolExpr X
  | .one, e₂ => e₂
  | e₁, .one => e₁
  | e₁, e₂ => .mul e₁ e₂

/-- `smartMul` agrees with infimum in any `BooleanAlgebra B`. -/
@[simp, grind =] theorem eval_smartMul {B : Type*} [BooleanAlgebra B] (I : X → B)
    (e₁ e₂ : BoolExpr X) : eval I (smartMul e₁ e₂) = eval I e₁ ⊓ eval I e₂ := by
  cases e₁ <;> cases e₂ <;> simp [smartMul]

/-- `smartMul` agrees with `Bool` conjunction under `evalBool`. -/
@[simp, grind =] theorem evalBool_smartMul (I : X → Bool) (e₁ e₂ : BoolExpr X) :
    evalBool I (smartMul e₁ e₂) = (evalBool I e₁ && evalBool I e₂) := by
  cases e₁ <;> cases e₂ <;> simp [smartMul]

/-- Left multiplicative unit for `smartMul`. -/
theorem one_smartMul (e : BoolExpr X) : smartMul .one e = e := rfl

/-- Rename variables in a `BoolExpr X` along `f : X → Y`. -/
def rename {Y : Type*} (f : X → Y) : BoolExpr X → BoolExpr Y
  | .var x => .var (f x) | .zero => .zero | .one => .one
  | .add e₁ e₂ => .add (e₁.rename f) (e₂.rename f)
  | .mul e₁ e₂ => .mul (e₁.rename f) (e₂.rename f) | .compl e => .compl (e.rename f)

@[simp, grind =] theorem rename_var {Y : Type*} (f : X → Y) (x : X) :
    (.var x : BoolExpr X).rename f = .var (f x) := rfl
@[simp, grind =] theorem rename_zero {Y : Type*} (f : X → Y) :
    (.zero : BoolExpr X).rename f = .zero := rfl
@[simp, grind =] theorem rename_one {Y : Type*} (f : X → Y) :
    (.one : BoolExpr X).rename f = .one := rfl

/-- `Bool`-evaluation after variable renaming equals precomposition with `f`. -/
@[simp, grind =] theorem evalBool_rename {Y : Type*} (f : X → Y) (I : Y → Bool) (e : BoolExpr X) :
    (e.rename f).evalBool I = e.evalBool (I ∘ f) := by
  induction e <;> simp [rename, *]

/-- Variable renaming commutes with `smartMul`. -/
@[simp, grind =] theorem rename_smartMul {Y : Type*} (f : X → Y) (e₁ e₂ : BoolExpr X) :
    (e₁.smartMul e₂).rename f = (e₁.rename f).smartMul (e₂.rename f) := by
  cases e₁ <;> cases e₂ <;> rfl

end BoolExpr

/-- Quantifier-free Boolean constraint formulae over `BoolExpr X`. -/
inductive BoolConstraint (X : Type*) : Type _
  | eq (e₁ e₂ : BoolExpr X)
  | top | bot
  | and (c₁ c₂ : BoolConstraint X)
  | or (c₁ c₂ : BoolConstraint X)
  | not (c : BoolConstraint X)
  deriving DecidableEq

namespace BoolConstraint

variable {X : Type*}

/-- Satisfaction of a `BoolConstraint X` in any `BooleanAlgebra B` under `I : X → B`. -/
def Holds {B : Type*} [BooleanAlgebra B] (I : X → B) : BoolConstraint X → Prop
  | .eq e₁ e₂ => e₁.eval I = e₂.eval I
  | .top => True | .bot => False
  | .and c₁ c₂ => Holds I c₁ ∧ Holds I c₂
  | .or c₁ c₂ => Holds I c₁ ∨ Holds I c₂
  | .not c => ¬ Holds I c

@[simp, grind =] theorem holds_eq {B : Type*} [BooleanAlgebra B] (I : X → B)
    (e₁ e₂ : BoolExpr X) : Holds I (.eq e₁ e₂) ↔ e₁.eval I = e₂.eval I := Iff.rfl
@[simp, grind =] theorem holds_top {B : Type*} [BooleanAlgebra B] (I : X → B) :
    Holds I .top ↔ True := Iff.rfl
@[simp, grind =] theorem holds_bot {B : Type*} [BooleanAlgebra B] (I : X → B) :
    Holds I .bot ↔ False := Iff.rfl
@[simp, grind =] theorem holds_and {B : Type*} [BooleanAlgebra B] (I : X → B)
    (c₁ c₂ : BoolConstraint X) : Holds I (.and c₁ c₂) ↔ Holds I c₁ ∧ Holds I c₂ := Iff.rfl
@[simp, grind =] theorem holds_or {B : Type*} [BooleanAlgebra B] (I : X → B)
    (c₁ c₂ : BoolConstraint X) : Holds I (.or c₁ c₂) ↔ Holds I c₁ ∨ Holds I c₂ := Iff.rfl
@[simp, grind =] theorem holds_not {B : Type*} [BooleanAlgebra B] (I : X → B)
    (c : BoolConstraint X) : Holds I (.not c) ↔ ¬ Holds I c := Iff.rfl

/-- Decidable `Bool`-valued evaluator for `BoolConstraint X` under `I : X → Bool`. -/
def evalBool (I : X → Bool) : BoolConstraint X → Bool
  | .eq e₁ e₂ => e₁.evalBool I == e₂.evalBool I
  | .top => true | .bot => false
  | .and c₁ c₂ => evalBool I c₁ && evalBool I c₂
  | .or c₁ c₂ => evalBool I c₁ || evalBool I c₂
  | .not c => !(evalBool I c)

/-- `evalBool I c = true` iff `c.Holds I` in the two-element Boolean algebra `Bool`. -/
@[simp, grind =] theorem evalBool_eq_true_iff (I : X → Bool) (c : BoolConstraint X) :
    evalBool I c = true ↔ Holds I c := by
  induction c with
  | eq _ _ => simp [evalBool, BoolExpr.evalBool_def]
  | top | bot => simp [evalBool]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [evalBool, ih₁, ih₂]
  | not c ih => cases hc : evalBool I c <;> simp_all [evalBool]

/-- Conjoin a list of `BoolConstraint X` into a single `BoolConstraint X`. -/
def conj : List (BoolConstraint X) → BoolConstraint X
  | [] => .top
  | c :: cs => .and c (conj cs)

/-- A conjoined list of constraints holds iff every member constraint holds. -/
@[simp, grind =] theorem holds_conj {B : Type*} [BooleanAlgebra B] (I : X → B)
    (cs : List (BoolConstraint X)) : Holds I (conj cs) ↔ ∀ c ∈ cs, Holds I c := by
  induction cs <;> simp [conj, *]

/-- Rename variables in a `BoolConstraint X` along `f : X → Y`. -/
def rename {Y : Type*} (f : X → Y) : BoolConstraint X → BoolConstraint Y
  | .eq e₁ e₂ => .eq (e₁.rename f) (e₂.rename f) | .top => .top | .bot => .bot
  | .and c₁ c₂ => .and (c₁.rename f) (c₂.rename f)
  | .or c₁ c₂ => .or (c₁.rename f) (c₂.rename f) | .not c => .not (c.rename f)

@[simp, grind =] theorem rename_eq {Y : Type*} (f : X → Y) (e₁ e₂ : BoolExpr X) :
    (BoolConstraint.eq e₁ e₂).rename f = .eq (e₁.rename f) (e₂.rename f) := rfl

/-- Satisfaction of a renamed constraint under `I : Y → Bool` equals satisfaction under `I ∘ f`. -/
@[simp, grind =] theorem holds_rename {Y : Type*} (f : X → Y) (I : Y → Bool)
    (c : BoolConstraint X) : (c.rename f).Holds I ↔ c.Holds (I ∘ f) := by
  induction c with
  | eq _ _ => simp only [rename, Holds, ← BoolExpr.evalBool_def, BoolExpr.evalBool_rename]
  | top | bot => simp [rename, Holds]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [rename, Holds, ih₁, ih₂]
  | not _ ih => simp [rename, Holds, ih]

end BoolConstraint

/-! ### BI Syntax, Bunches, Contexts, and Coherent Equivalence -/

/-- Formulae of the Logic of Bunched Implications (BI) over atomic propositions in `A`. -/
inductive BIFormula (A : Type*) : Type _
  | atom (p : A) | top | bot | mtop
  | and (φ ψ : BIFormula A) | or (φ ψ : BIFormula A) | imp (φ ψ : BIFormula A)
  | sep (φ ψ : BIFormula A) | wand (φ ψ : BIFormula A)
  deriving DecidableEq

/-- Bunches of BI-formulae with additive `;` (`add`, `aunit`) and multiplicative `,` (`mul`,
`munit`) context-formers. -/
inductive Bunch (A : Type*) : Type _
  | form (φ : BIFormula A) | aunit | munit | add (Γ₁ Γ₂ : Bunch A) | mul (Γ₁ Γ₂ : Bunch A)
  deriving DecidableEq

/-- Number of top-level multiplicative components of a `Bunch A`. -/
def Bunch.mulWidth {A : Type*} : Bunch A → ℕ
  | .mul Γ₁ Γ₂ => Γ₁.mulWidth + Γ₂.mulWidth | _ => 1

@[simp, grind =] theorem Bunch.mulWidth_form {A : Type*} (φ : BIFormula A) :
    (Bunch.form φ).mulWidth = 1 := rfl
@[simp, grind =] theorem Bunch.mulWidth_aunit {A : Type*} : (Bunch.aunit : Bunch A).mulWidth = 1 :=
  rfl
@[simp, grind =] theorem Bunch.mulWidth_munit {A : Type*} : (Bunch.munit : Bunch A).mulWidth = 1 :=
  rfl
@[simp, grind =] theorem Bunch.mulWidth_add {A : Type*} (Γ₁ Γ₂ : Bunch A) :
    (Bunch.add Γ₁ Γ₂).mulWidth = 1 := rfl
@[simp, grind =] theorem Bunch.mulWidth_mul {A : Type*} (Γ₁ Γ₂ : Bunch A) :
    (Bunch.mul Γ₁ Γ₂).mulWidth = Γ₁.mulWidth + Γ₂.mulWidth := rfl

/-- One-hole contexts in `Bunch A`, representing sub-bunch occurrences `Γ(Δ)`. -/
inductive BunchCtx (A : Type*) : Type _
  | hole
  | addL (C : BunchCtx A) (Γ : Bunch A) | addR (Γ : Bunch A) (C : BunchCtx A)
  | mulL (C : BunchCtx A) (Γ : Bunch A) | mulR (Γ : Bunch A) (C : BunchCtx A)
  deriving DecidableEq

namespace BunchCtx

variable {A : Type*}

/-- Substitute `Δ` into the hole of a one-hole bunch context `C`. -/
def fill : BunchCtx A → Bunch A → Bunch A
  | .hole, Δ => Δ
  | .addL C Γ, Δ => .add (fill C Δ) Γ | .addR Γ C, Δ => .add Γ (fill C Δ)
  | .mulL C Γ, Δ => .mul (fill C Δ) Γ | .mulR Γ C, Δ => .mul Γ (fill C Δ)

/-- Compose two one-hole bunch contexts `C₁[C₂[□]]`. -/
def comp : BunchCtx A → BunchCtx A → BunchCtx A
  | .hole, C₂ => C₂
  | .addL C₁ Γ, C₂ => .addL (comp C₁ C₂) Γ | .addR Γ C₁, C₂ => .addR Γ (comp C₁ C₂)
  | .mulL C₁ Γ, C₂ => .mulL (comp C₁ C₂) Γ | .mulR Γ C₁, C₂ => .mulR Γ (comp C₁ C₂)

/-- Filling a composed bunch context equals nested context filling. -/
@[simp, grind =] theorem fill_comp (C₁ C₂ : BunchCtx A) (Δ : Bunch A) :
    (comp C₁ C₂).fill Δ = C₁.fill (C₂.fill Δ) := by
  induction C₁ <;> simp [fill, comp, *]

end BunchCtx

/-- Coherent equivalence `Γ ≡ Γ'` on bunches: the smallest congruence satisfying commutative monoid
laws for `(add, aunit)` and `(mul, munit)`. -/
inductive BunchEquiv {A : Type*} : Bunch A → Bunch A → Prop
  | refl (Γ : Bunch A) : BunchEquiv Γ Γ
  | symm {Γ₁ Γ₂ : Bunch A} : BunchEquiv Γ₁ Γ₂ → BunchEquiv Γ₂ Γ₁
  | trans {Γ₁ Γ₂ Γ₃ : Bunch A} : BunchEquiv Γ₁ Γ₂ → BunchEquiv Γ₂ Γ₃ → BunchEquiv Γ₁ Γ₃
  | add_assoc (Γ₁ Γ₂ Γ₃ : Bunch A) : BunchEquiv (.add (.add Γ₁ Γ₂) Γ₃) (.add Γ₁ (.add Γ₂ Γ₃))
  | add_comm (Γ₁ Γ₂ : Bunch A) : BunchEquiv (.add Γ₁ Γ₂) (.add Γ₂ Γ₁)
  | add_aunit (Γ : Bunch A) : BunchEquiv (.add Γ .aunit) Γ
  | mul_assoc (Γ₁ Γ₂ Γ₃ : Bunch A) : BunchEquiv (.mul (.mul Γ₁ Γ₂) Γ₃) (.mul Γ₁ (.mul Γ₂ Γ₃))
  | mul_comm (Γ₁ Γ₂ : Bunch A) : BunchEquiv (.mul Γ₁ Γ₂) (.mul Γ₂ Γ₁)
  | mul_munit (Γ : Bunch A) : BunchEquiv (.mul Γ .munit) Γ
  | add_congr {Γ₁ Γ₁' Γ₂ Γ₂' : Bunch A} :
      BunchEquiv Γ₁ Γ₁' → BunchEquiv Γ₂ Γ₂' → BunchEquiv (.add Γ₁ Γ₂) (.add Γ₁' Γ₂')
  | mul_congr {Γ₁ Γ₁' Γ₂ Γ₂' : Bunch A} :
      BunchEquiv Γ₁ Γ₁' → BunchEquiv Γ₂ Γ₂' → BunchEquiv (.mul Γ₁ Γ₂) (.mul Γ₁' Γ₂')

namespace BunchEquiv

variable {A : Type*}

/-- Coherent equivalence `BunchEquiv` is an equivalence relation on `Bunch A`. -/
theorem equivalence : Equivalence (@BunchEquiv A) where
  refl := refl; symm := symm; trans := trans

/-- Left additive unit law `∅_+ ; Γ ≡ Γ`. -/
theorem aunit_add (Γ : Bunch A) : BunchEquiv (.add .aunit Γ) Γ :=
  trans (add_comm .aunit Γ) (add_aunit Γ)
/-- Left multiplicative unit law `∅_× , Γ ≡ Γ`. -/
theorem munit_mul (Γ : Bunch A) : BunchEquiv (.mul .munit Γ) Γ :=
  trans (mul_comm .munit Γ) (mul_munit Γ)
/-- Congruence in the left argument of additive bunch combination `;`. -/
theorem add_congr_left {Γ₁ Γ₁' : Bunch A} (Γ₂ : Bunch A) (h : BunchEquiv Γ₁ Γ₁') :
    BunchEquiv (.add Γ₁ Γ₂) (.add Γ₁' Γ₂) := add_congr h (refl Γ₂)
/-- Congruence in the right argument of additive bunch combination `;`. -/
theorem add_congr_right (Γ₁ : Bunch A) {Γ₂ Γ₂' : Bunch A} (h : BunchEquiv Γ₂ Γ₂') :
    BunchEquiv (.add Γ₁ Γ₂) (.add Γ₁ Γ₂') := add_congr (refl Γ₁) h
/-- Congruence in the left argument of multiplicative bunch combination `,`. -/
theorem mul_congr_left {Γ₁ Γ₁' : Bunch A} (Γ₂ : Bunch A) (h : BunchEquiv Γ₁ Γ₁') :
    BunchEquiv (.mul Γ₁ Γ₂) (.mul Γ₁' Γ₂) := mul_congr h (refl Γ₂)
/-- Congruence in the right argument of multiplicative bunch combination `,`. -/
theorem mul_congr_right (Γ₁ : Bunch A) {Γ₂ Γ₂' : Bunch A} (h : BunchEquiv Γ₂ Γ₂') :
    BunchEquiv (.mul Γ₁ Γ₂) (.mul Γ₁ Γ₂') := mul_congr (refl Γ₁) h

end BunchEquiv

/-- Coherence: `BunchEquiv` is preserved by filling any one-hole bunch context `C`. -/
theorem BunchCtx.fill_congr {A : Type*} (C : BunchCtx A) {Δ₁ Δ₂ : Bunch A}
    (h : BunchEquiv Δ₁ Δ₂) : BunchEquiv (C.fill Δ₁) (C.fill Δ₂) := by
  induction C with
  | hole => exact h
  | addL _ Γ ih => exact .add_congr_left Γ ih | addR Γ _ ih => exact .add_congr_right Γ ih
  | mulL _ Γ ih => exact .mul_congr_left Γ ih | mulR Γ _ ih => exact .mul_congr_right Γ ih

/-! ### Sequent Calculus `LBI` and Resource-Monoid Soundness -/

/-- Proof trees of the BI sequent calculus `LBI`. -/
inductive LBIDeriv {A : Type*} : Bunch A → BIFormula A → Type _
  | taut (φ : BIFormula A) : LBIDeriv (.form φ) φ
  | botL (C : BunchCtx A) (φ : BIFormula A) : LBIDeriv (C.fill (.form .bot)) φ
  | mtopR : LBIDeriv .munit .mtop
  | topR : LBIDeriv .aunit .top
  | wandL (C : BunchCtx A) {Δ Δ' : Bunch A} {φ ψ χ : BIFormula A} :
      LBIDeriv Δ' φ → LBIDeriv (C.fill (.mul Δ (.form ψ))) χ →
      LBIDeriv (C.fill (.mul (.mul Δ Δ') (.form (.wand φ ψ)))) χ
  | wandR {Δ : Bunch A} {φ ψ : BIFormula A} :
      LBIDeriv (.mul Δ (.form φ)) ψ → LBIDeriv Δ (.wand φ ψ)
  | sepL (C : BunchCtx A) {φ ψ χ : BIFormula A} :
      LBIDeriv (C.fill (.mul (.form φ) (.form ψ))) χ → LBIDeriv (C.fill (.form (.sep φ ψ))) χ
  | sepR {Δ Δ' : Bunch A} {φ ψ : BIFormula A} :
      LBIDeriv Δ φ → LBIDeriv Δ' ψ → LBIDeriv (.mul Δ Δ') (.sep φ ψ)
  | mtopL (C : BunchCtx A) {χ : BIFormula A} :
      LBIDeriv (C.fill .munit) χ → LBIDeriv (C.fill (.form .mtop)) χ
  | andL (C : BunchCtx A) {φ ψ χ : BIFormula A} :
      LBIDeriv (C.fill (.add (.form φ) (.form ψ))) χ → LBIDeriv (C.fill (.form (.and φ ψ))) χ
  | andR {Δ : Bunch A} {φ ψ : BIFormula A} :
      LBIDeriv Δ φ → LBIDeriv Δ ψ → LBIDeriv Δ (.and φ ψ)
  | topL (C : BunchCtx A) {χ : BIFormula A} :
      LBIDeriv (C.fill .aunit) χ → LBIDeriv (C.fill (.form .top)) χ
  | orL (C : BunchCtx A) {φ ψ χ : BIFormula A} :
      LBIDeriv (C.fill (.form φ)) χ → LBIDeriv (C.fill (.form ψ)) χ →
      LBIDeriv (C.fill (.form (.or φ ψ))) χ
  | orR1 {Δ : Bunch A} {φ ψ : BIFormula A} : LBIDeriv Δ φ → LBIDeriv Δ (.or φ ψ)
  | orR2 {Δ : Bunch A} {φ ψ : BIFormula A} : LBIDeriv Δ ψ → LBIDeriv Δ (.or φ ψ)
  | impL (C : BunchCtx A) {Δ : Bunch A} {φ ψ χ : BIFormula A} :
      LBIDeriv Δ φ → LBIDeriv (C.fill (.add Δ (.form ψ))) χ →
      LBIDeriv (C.fill (.add Δ (.form (.imp φ ψ)))) χ
  | impR {Δ : Bunch A} {φ ψ : BIFormula A} :
      LBIDeriv (.add Δ (.form φ)) ψ → LBIDeriv Δ (.imp φ ψ)
  | weak (C : BunchCtx A) {Δ₁ Δ₂ : Bunch A} {χ : BIFormula A} :
      LBIDeriv (C.fill Δ₁) χ → LBIDeriv (C.fill (.add Δ₁ Δ₂)) χ
  | exch {Δ Δ' : Bunch A} {χ : BIFormula A} :
      BunchEquiv Δ Δ' → LBIDeriv Δ χ → LBIDeriv Δ' χ
  | cont (C : BunchCtx A) {Δ : Bunch A} {χ : BIFormula A} :
      LBIDeriv (C.fill (.add Δ Δ)) χ → LBIDeriv (C.fill Δ) χ

/-- Sequent consequence `Γ ⊢ φ` in `LBI`, defined as non-emptiness of `LBIDeriv Γ φ`. -/
def LBIProves {A : Type*} (Γ : Bunch A) (φ : BIFormula A) : Prop := Nonempty (LBIDeriv Γ φ)
/-- Definitional expansion of `LBIProves`. -/
theorem LBIProves_def {A : Type*} (Γ : Bunch A) (φ : BIFormula A) :
    LBIProves Γ φ = Nonempty (LBIDeriv Γ φ) := rfl
/-- Characterization of `LBIProves` via existence of an `LBIDeriv` proof tree. -/
@[simp, grind =] theorem lbiProves_iff {A : Type*} (Γ : Bunch A) (φ : BIFormula A) :
    LBIProves Γ φ ↔ Nonempty (LBIDeriv Γ φ) := Iff.rfl

/-- Resource-monoid denotation of BI formulae as subsets of an additive commutative monoid `M`. -/
def formDenote {A M : Type*} [AddCommMonoid M] (v : A → Set M) : BIFormula A → Set M
  | .atom p => v p | .top => Set.univ | .bot => ∅ | .mtop => {0}
  | .and φ ψ => formDenote v φ ∩ formDenote v ψ | .or φ ψ => formDenote v φ ∪ formDenote v ψ
  | .imp φ ψ => {m | m ∈ formDenote v φ → m ∈ formDenote v ψ}
  | .sep φ ψ => {m | ∃ m₁ ∈ formDenote v φ, ∃ m₂ ∈ formDenote v ψ, m₁ + m₂ = m}
  | .wand φ ψ => {m | ∀ n ∈ formDenote v φ, m + n ∈ formDenote v ψ}

/-- Resource-monoid denotation of bunches as subsets of an additive commutative monoid `M`. -/
def bunchDenote {A M : Type*} [AddCommMonoid M] (v : A → Set M) : Bunch A → Set M
  | .form φ => formDenote v φ | .aunit => Set.univ | .munit => {0}
  | .add Γ₁ Γ₂ => bunchDenote v Γ₁ ∩ bunchDenote v Γ₂
  | .mul Γ₁ Γ₂ => {m | ∃ m₁ ∈ bunchDenote v Γ₁, ∃ m₂ ∈ bunchDenote v Γ₂, m₁ + m₂ = m}

private lemma bunchDenote_fill_mono {A M : Type*} [AddCommMonoid M] (v : A → Set M)
    (C : BunchCtx A) {Δ₁ Δ₂ : Bunch A} (h : bunchDenote v Δ₁ ⊆ bunchDenote v Δ₂) :
    bunchDenote v (C.fill Δ₁) ⊆ bunchDenote v (C.fill Δ₂) := by
  induction C with
  | hole => exact h
  | addL _ Γ ih => exact Set.inter_subset_inter_left _ ih
  | addR Γ _ ih => exact Set.inter_subset_inter_right _ ih
  | mulL _ Γ ih => rintro m ⟨m₁, hm₁, m₂, hm₂, rfl⟩; exact ⟨m₁, ih hm₁, m₂, hm₂, rfl⟩
  | mulR Γ _ ih => rintro m ⟨m₁, hm₁, m₂, hm₂, rfl⟩; exact ⟨m₁, hm₁, m₂, ih hm₂, rfl⟩

private lemma bunchDenote_fill_empty {A M : Type*} [AddCommMonoid M] (v : A → Set M)
    (C : BunchCtx A) {Δ : Bunch A} (h : bunchDenote v Δ = ∅) :
    bunchDenote v (C.fill Δ) = ∅ := by
  induction C with
  | hole => exact h
  | addL _ _ ih | addR _ _ ih => simp [BunchCtx.fill, bunchDenote, ih]
  | mulL _ _ ih | mulR _ _ ih => ext m; simp [BunchCtx.fill, bunchDenote, ih]

private lemma bunchDenote_fill_union {A M : Type*} [AddCommMonoid M] (v : A → Set M)
    (C : BunchCtx A) (φ ψ : BIFormula A) :
    bunchDenote v (C.fill (.form (.or φ ψ))) ⊆
      bunchDenote v (C.fill (.form φ)) ∪ bunchDenote v (C.fill (.form ψ)) := by
  induction C with
  | hole => exact Set.Subset.rfl
  | addL _ _ ih =>
      intro m ⟨hm, hΓ⟩
      rcases ih hm with h | h <;> [exact Or.inl ⟨h, hΓ⟩; exact Or.inr ⟨h, hΓ⟩]
  | addR _ _ ih =>
      intro m ⟨hΓ, hm⟩
      rcases ih hm with h | h <;> [exact Or.inl ⟨hΓ, h⟩; exact Or.inr ⟨hΓ, h⟩]
  | mulL _ _ ih =>
      rintro m ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      rcases ih hm₁ with h | h <;>
        [exact Or.inl ⟨m₁, h, m₂, hm₂, rfl⟩; exact Or.inr ⟨m₁, h, m₂, hm₂, rfl⟩]
  | mulR _ _ ih =>
      rintro m ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      rcases ih hm₂ with h | h <;>
        [exact Or.inl ⟨m₁, hm₁, m₂, h, rfl⟩; exact Or.inr ⟨m₁, hm₁, m₂, h, rfl⟩]

/-- Coherent equivalence preserves resource-monoid denotation over any `AddCommMonoid M`. -/
theorem BunchEquiv.denote {A M : Type*} [AddCommMonoid M] (v : A → Set M) {Γ₁ Γ₂ : Bunch A}
    (h : BunchEquiv Γ₁ Γ₂) : bunchDenote v Γ₁ = bunchDenote v Γ₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_assoc _ _ _ => exact Set.inter_assoc _ _ _
  | add_comm _ _ => exact Set.inter_comm _ _
  | add_aunit _ => simp [bunchDenote]
  | mul_assoc _ _ _ =>
      ext m; constructor
      · rintro ⟨_, ⟨m₁, hm₁, m₂, hm₂, rfl⟩, m₃, hm₃, rfl⟩
        exact ⟨m₁, hm₁, m₂ + m₃, ⟨m₂, hm₂, m₃, hm₃, rfl⟩, (_root_.add_assoc _ _ _).symm⟩
      · rintro ⟨m₁, hm₁, _, ⟨m₂, hm₂, m₃, hm₃, rfl⟩, rfl⟩
        exact ⟨m₁ + m₂, ⟨m₁, hm₁, m₂, hm₂, rfl⟩, m₃, hm₃, _root_.add_assoc _ _ _⟩
  | mul_comm _ _ =>
      ext m; constructor <;> rintro ⟨m₁, hm₁, m₂, hm₂, rfl⟩ <;>
        exact ⟨m₂, hm₂, m₁, hm₁, _root_.add_comm _ _⟩
  | mul_munit _ =>
      ext m; constructor
      · rintro ⟨m₁, hm₁, m₂, hm₂, rfl⟩
        rcases Set.mem_singleton_iff.mp hm₂ with rfl; simpa using hm₁
      · intro hm; exact ⟨m, hm, 0, Set.mem_singleton 0, add_zero m⟩
  | add_congr _ _ ih₁ ih₂ | mul_congr _ _ ih₁ ih₂ => simp [bunchDenote, ih₁, ih₂]

/-- Soundness of `LBI` with respect to resource-monoid semantics over any `AddCommMonoid M`. -/
theorem LBIDeriv.sound {A M : Type*} [AddCommMonoid M] (v : A → Set M) {Γ : Bunch A}
    {φ : BIFormula A} (D : LBIDeriv Γ φ) : bunchDenote v Γ ⊆ formDenote v φ := by
  induction D with
  | taut _ | mtopR | topR => exact Set.Subset.rfl
  | botL C _ => rw [bunchDenote_fill_empty v C rfl]; exact Set.empty_subset _
  | @wandL C _ _ _ _ _ _ _ ih₁ ih₂ =>
      refine Set.Subset.trans (bunchDenote_fill_mono v C ?_) ih₂
      rintro m ⟨_, ⟨d, hd, d', hd', rfl⟩, w, hw, rfl⟩
      refine ⟨d, hd, w + d', hw d' (ih₁ hd'), ?_⟩; rw [_root_.add_assoc, _root_.add_comm d' w]
  | wandR _ ih => intro m hm n hn; exact ih ⟨m, hm, n, hn, rfl⟩
  | sepL C _ ih | mtopL C _ ih | andL C _ ih | topL C _ ih =>
      exact Set.Subset.trans (bunchDenote_fill_mono v C (by intro _ h; exact h)) ih
  | sepR _ _ ih₁ ih₂ => rintro m ⟨m₁, hm₁, m₂, hm₂, rfl⟩; exact ⟨m₁, ih₁ hm₁, m₂, ih₂ hm₂, rfl⟩
  | andR _ _ ih₁ ih₂ => intro m hm; exact ⟨ih₁ hm, ih₂ hm⟩
  | orL C _ _ ih₁ ih₂ =>
      exact Set.Subset.trans (bunchDenote_fill_union v C _ _) (Set.union_subset ih₁ ih₂)
  | orR1 _ ih => exact Set.Subset.trans ih Set.subset_union_left
  | orR2 _ ih => exact Set.Subset.trans ih Set.subset_union_right
  | impL C _ _ ih₁ ih₂ =>
      refine Set.Subset.trans (bunchDenote_fill_mono v C ?_) ih₂
      intro m ⟨hm₁, hm₂⟩; exact ⟨hm₁, hm₂ (ih₁ hm₁)⟩
  | impR _ ih => intro m hm hφ; exact ih ⟨hm, hφ⟩
  | weak C _ ih => exact Set.Subset.trans (bunchDenote_fill_mono v C Set.inter_subset_left) ih
  | exch h _ ih => rw [← BunchEquiv.denote v h]; exact ih
  | cont C _ ih =>
      refine Set.Subset.trans (bunchDenote_fill_mono v C ?_) ih; intro m hm; exact ⟨hm, hm⟩

/-! ### Multiplicative Distribution Branches -/

/-- Explicit `LBI` derivation of `p , (q , r) ▷ p * (q * r)` under the succeeding distribution. -/
def exampleLBI_succeeds {A : Type*} (p q r : A) :
    LBIDeriv (.mul (.form (.atom p)) (.mul (.form (.atom q)) (.form (.atom r))))
      (.sep (.atom p) (.sep (.atom q) (.atom r))) :=
  .sepR (.taut (.atom p)) (.sepR (.taut (.atom q)) (.taut (.atom r)))

/-- Definitional expansion of `exampleLBI_succeeds`. -/
theorem exampleLBI_succeeds_def {A : Type*} (p q r : A) :
    exampleLBI_succeeds p q r =
      .sepR (.taut (.atom p)) (.sepR (.taut (.atom q)) (.taut (.atom r))) := rfl

/-- Unprovability in `LBI` of the mis-distributed left subgoal `p , q ▷ p`. -/
theorem exampleLBI_fails_left {A : Type*} (p q : A) :
    ¬ LBIProves (.mul (.form (.atom p)) (.form (.atom q))) (.atom p) := by
  rintro ⟨D⟩
  let v : A → Set (A →₀ ℕ) := fun a => {Finsupp.single a 1}
  have hs := D.sound v
  have hmem : Finsupp.single p 1 + Finsupp.single q 1 ∈
      bunchDenote v (.mul (.form (.atom p)) (.form (.atom q))) :=
    ⟨Finsupp.single p 1, Set.mem_singleton _, Finsupp.single q 1, Set.mem_singleton _, rfl⟩
  have heq : Finsupp.single p 1 + Finsupp.single q 1 = Finsupp.single p 1 :=
    Set.mem_singleton_iff.mp (hs hmem)
  have hval := congrArg (fun f : A →₀ ℕ => f q) heq
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hval; omega

/-- Unprovability in `LBI` of the mis-distributed right subgoal `r ▷ q * r`. -/
theorem exampleLBI_fails_right {A : Type*} (q r : A) :
    ¬ LBIProves (.form (.atom r)) (.sep (.atom q) (.atom r)) := by
  rintro ⟨D⟩
  let v : A → Set (A →₀ ℕ) := fun a => {Finsupp.single a 1}
  have hs := D.sound v
  have hmem : Finsupp.single r 1 ∈ bunchDenote v (.form (.atom r)) := Set.mem_singleton _
  rcases hs hmem with ⟨m₁, hm₁, m₂, hm₂, heq⟩
  rcases Set.mem_singleton_iff.mp hm₁ with rfl; rcases Set.mem_singleton_iff.mp hm₂ with rfl
  have hval := congrArg (fun f : A →₀ ℕ => f q) heq
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hval; omega

/-! ### Annotated Bunches, Contexts, Valuations, and Guarded Equivalence -/

/-- Annotated bunches carrying Boolean labels on top-level multiplicative components. -/
inductive AnnBunch (A X : Type*) : Type _
  | form (φ : BIFormula A) (e : BoolExpr X)
  | aunit (e : BoolExpr X) | munit (e : BoolExpr X)
  | add (Δ₁ Δ₂ : AnnBunch A X) (e : BoolExpr X) | mul (Δ₁ Δ₂ : AnnBunch A X)
  deriving DecidableEq

/-- Annotate every component of a `Bunch A` with the Boolean constant `1`. -/
def Bunch.annotateOne {A X : Type*} : Bunch A → AnnBunch A X
  | .form φ => .form φ .one | .aunit => .aunit .one | .munit => .munit .one
  | .add Γ₁ Γ₂ => .add Γ₁.annotateOne Γ₂.annotateOne .one
  | .mul Γ₁ Γ₂ => .mul Γ₁.annotateOne Γ₂.annotateOne

@[simp, grind =] theorem Bunch.annotateOne_form {A X : Type*} (φ : BIFormula A) :
    (Bunch.form φ).annotateOne (X := X) = .form φ .one := rfl
@[simp, grind =] theorem Bunch.annotateOne_aunit {A X : Type*} :
    (Bunch.aunit : Bunch A).annotateOne (X := X) = .aunit .one := rfl
@[simp, grind =] theorem Bunch.annotateOne_munit {A X : Type*} :
    (Bunch.munit : Bunch A).annotateOne (X := X) = .munit .one := rfl
@[simp, grind =] theorem Bunch.annotateOne_add {A X : Type*} (Γ₁ Γ₂ : Bunch A) :
    (Bunch.add Γ₁ Γ₂).annotateOne (X := X) = .add Γ₁.annotateOne Γ₂.annotateOne .one := rfl
@[simp, grind =] theorem Bunch.annotateOne_mul {A X : Type*} (Γ₁ Γ₂ : Bunch A) :
    (Bunch.mul Γ₁ Γ₂).annotateOne (X := X) = .mul Γ₁.annotateOne Γ₂.annotateOne := rfl

namespace AnnBunch

variable {A X : Type*}

/-- Apply `f` to every top-level multiplicative label in an annotated bunch `Δ`. -/
def mulLabel (Δ : AnnBunch A X) (f : BoolExpr X → BoolExpr X) : AnnBunch A X :=
  match Δ with
  | .form φ e => .form φ (f e) | .aunit e => .aunit (f e) | .munit e => .munit (f e)
  | .add Δ₁ Δ₂ e => .add Δ₁ Δ₂ (f e) | .mul Δ₁ Δ₂ => .mul (mulLabel Δ₁ f) (mulLabel Δ₂ f)

/-- Number of top-level multiplicative components in an annotated bunch. -/
def mulWidth : AnnBunch A X → ℕ
  | .mul Δ₁ Δ₂ => Δ₁.mulWidth + Δ₂.mulWidth | _ => 1

@[simp, grind =] theorem mulWidth_form (φ) (e) : (form φ e : AnnBunch A X).mulWidth = 1 := rfl
@[simp, grind =] theorem mulWidth_aunit (e) : (aunit e : AnnBunch A X).mulWidth = 1 := rfl
@[simp, grind =] theorem mulWidth_munit (e) : (munit e : AnnBunch A X).mulWidth = 1 := rfl
@[simp, grind =] theorem mulWidth_add (Δ₁ Δ₂) (e) : (add Δ₁ Δ₂ e : AnnBunch A X).mulWidth = 1 := rfl
@[simp, grind =] theorem mulWidth_mul (Δ₁ Δ₂ : AnnBunch A X) :
    (mul Δ₁ Δ₂).mulWidth = Δ₁.mulWidth + Δ₂.mulWidth := rfl

/-- Annotating `Γ` with `1` preserves the number of top-level multiplicative components. -/
@[simp, grind =] theorem mulWidth_annotateOne_eq (Γ : Bunch A) :
    (Γ.annotateOne : AnnBunch A X).mulWidth = Γ.mulWidth := by induction Γ <;> simp [*]

/-- `mulWidth` of `Γ.annotateOne` is independent of the Boolean variable type. -/
theorem mulWidth_annotateOne {Y : Type*} (Γ : Bunch A) :
    (Γ.annotateOne : AnnBunch A X).mulWidth = (Γ.annotateOne : AnnBunch A Y).mulWidth := by simp

/-- Multiply top-level multiplicative labels in `Δ` by a list of Boolean expressions. -/
def mulWithExprs : AnnBunch A X → List (BoolExpr X) → AnnBunch A X
  | .mul Δ₁ Δ₂, es =>
      .mul (mulWithExprs Δ₁ (es.take Δ₁.mulWidth)) (mulWithExprs Δ₂ (es.drop Δ₁.mulWidth))
  | Δ, e :: _ => Δ.mulLabel (fun e₀ => e₀.smartMul e)
  | Δ, [] => Δ

@[simp, grind =] theorem mulWithExprs_mul (Δ₁ Δ₂ : AnnBunch A X) (es : List (BoolExpr X)) :
    (mul Δ₁ Δ₂).mulWithExprs es =
      .mul (Δ₁.mulWithExprs (es.take Δ₁.mulWidth)) (Δ₂.mulWithExprs (es.drop Δ₁.mulWidth)) := rfl
@[simp, grind =] theorem mulWithExprs_form_cons (φ) (e e') (es) :
    (form φ e : AnnBunch A X).mulWithExprs (e' :: es) = .form φ (e.smartMul e') := rfl
@[simp, grind =] theorem mulWithExprs_aunit_cons (e e') (es) :
    (aunit e : AnnBunch A X).mulWithExprs (e' :: es) = .aunit (e.smartMul e') := rfl
@[simp, grind =] theorem mulWithExprs_munit_nil (e) :
    (munit e : AnnBunch A X).mulWithExprs [] = .munit e := rfl
@[simp, grind =] theorem mulWithExprs_munit_cons (e e') (es) :
    (munit e : AnnBunch A X).mulWithExprs (e' :: es) = .munit (e.smartMul e') := rfl
@[simp, grind =] theorem mulWithExprs_add_cons (Δ₁ Δ₂) (e e') (es) :
    (add Δ₁ Δ₂ e : AnnBunch A X).mulWithExprs (e' :: es) = .add Δ₁ Δ₂ (e.smartMul e') := rfl

/-- Multiply top-level multiplicative labels in `Δ` by variables `V` (`Δ · V`). -/
def mulPos (Δ : AnnBunch A X) (V : List X) : AnnBunch A X := Δ.mulWithExprs (V.map .var)
/-- Definitional expansion of `AnnBunch.mulPos`. -/
theorem mulPos_def (Δ : AnnBunch A X) (V : List X) : Δ.mulPos V = Δ.mulWithExprs (V.map .var) := rfl

/-- Multiply top-level multiplicative labels in `Δ` by complemented variables `V̄` (`Δ · V̄`). -/
def mulNeg (Δ : AnnBunch A X) (V : List X) : AnnBunch A X :=
  Δ.mulWithExprs (V.map (fun x => .compl (.var x)))
/-- Definitional expansion of `AnnBunch.mulNeg`. -/
theorem mulNeg_def (Δ : AnnBunch A X) (V : List X) :
    Δ.mulNeg V = Δ.mulWithExprs (V.map (fun x => .compl (.var x))) := rfl

/-- Constraints forcing every top-level multiplicative label in `Δ` to `0`. -/
def allZero : AnnBunch A X → List (BoolConstraint X)
  | .form _ e | .aunit e | .munit e | .add _ _ e => [.eq e .zero]
  | .mul Δ₁ Δ₂ => allZero Δ₁ ++ allZero Δ₂

@[simp, grind =] theorem allZero_form (φ) (e) : (form φ e : AnnBunch A X).allZero = [.eq e .zero] :=
  rfl
@[simp, grind =] theorem allZero_aunit (e) : (aunit e : AnnBunch A X).allZero = [.eq e .zero] := rfl
@[simp, grind =] theorem allZero_munit (e) : (munit e : AnnBunch A X).allZero = [.eq e .zero] := rfl
@[simp, grind =] theorem allZero_add (Δ₁ Δ₂) (e) :
    (add Δ₁ Δ₂ e : AnnBunch A X).allZero = [.eq e .zero] := rfl
@[simp, grind =] theorem allZero_mul (Δ₁ Δ₂ : AnnBunch A X) :
    (mul Δ₁ Δ₂).allZero = Δ₁.allZero ++ Δ₂.allZero := rfl

/-- Valuation `ν_I` on annotated bunches (`some Γ` when retained, `none` when deleted). -/
def eval (I : X → Bool) : AnnBunch A X → Option (Bunch A)
  | .form φ e => if e.evalBool I then some (.form φ) else none
  | .aunit e => if e.evalBool I then some .aunit else none
  | .munit e => if e.evalBool I then some .munit else none
  | .add Δ₁ Δ₂ e =>
      if e.evalBool I then some (.add ((eval I Δ₁).getD .munit) ((eval I Δ₂).getD .munit))
      else none
  | .mul Δ₁ Δ₂ =>
      match eval I Δ₁, eval I Δ₂ with
      | some g₁, some g₂ => some (.mul g₁ g₂)
      | some g₁, none => some g₁ | none, some g₂ => some g₂ | none, none => none

/-- Totalized bunch valuation `(Δ.eval I).getD .munit` producing an unannotated `Bunch A`. -/
def evalBunch (I : X → Bool) (Δ : AnnBunch A X) : Bunch A := (Δ.eval I).getD .munit
/-- Definitional expansion of `AnnBunch.evalBunch`. -/
theorem evalBunch_def (I : X → Bool) (Δ : AnnBunch A X) :
    Δ.evalBunch I = (Δ.eval I).getD .munit := rfl

@[simp, grind =] theorem eval_form (I : X → Bool) (φ : BIFormula A) (e : BoolExpr X) :
    (form φ e).eval I = if e.evalBool I then some (.form φ) else none := rfl
@[simp, grind =] theorem eval_aunit (I : X → Bool) (e : BoolExpr X) :
    (aunit e : AnnBunch A X).eval I = if e.evalBool I then some .aunit else none := rfl
@[simp, grind =] theorem eval_munit (I : X → Bool) (e : BoolExpr X) :
    (munit e : AnnBunch A X).eval I = if e.evalBool I then some .munit else none := rfl
@[simp, grind =] theorem eval_add (I : X → Bool) (Δ₁ Δ₂ : AnnBunch A X) (e : BoolExpr X) :
    (add Δ₁ Δ₂ e).eval I =
      if e.evalBool I then some (.add ((Δ₁.eval I).getD .munit) ((Δ₂.eval I).getD .munit))
      else none := rfl
@[simp, grind =] theorem eval_mul (I : X → Bool) (Δ₁ Δ₂ : AnnBunch A X) :
    (mul Δ₁ Δ₂).eval I =
      match Δ₁.eval I, Δ₂.eval I with
      | some g₁, some g₂ => some (.mul g₁ g₂)
      | some g₁, none => some g₁ | none, some g₂ => some g₂ | none, none => none := rfl

/-- Evaluating `Γ.annotateOne` under any assignment `I` yields `some Γ`. -/
@[simp, grind =] theorem eval_annotateOne (I : X → Bool) (Γ : Bunch A) :
    Γ.annotateOne.eval I = some Γ := by induction Γ <;> simp [*]
/-- Totalized evaluation of `Γ.annotateOne` under any assignment `I` yields `Γ`. -/
@[simp, grind =] theorem evalBunch_annotateOne (I : X → Bool) (Γ : Bunch A) :
    Γ.annotateOne.evalBunch I = Γ := by simp [evalBunch]

/-- Every constraint in `Δ.allZero` holds under `I` iff `Δ` evaluates to `none`. -/
theorem allZero_holds_iff (I : X → Bool) (Δ : AnnBunch A X) :
    (∀ c ∈ Δ.allZero, c.Holds I) ↔ Δ.eval I = none := by
  induction Δ with
  | mul Δ₁ Δ₂ ih₁ ih₂ =>
      simp only [allZero_mul, List.mem_append, eval_mul]; constructor
      · intro h
        rw [ih₁.mp (fun c hc => h c (Or.inl hc)), ih₂.mp (fun c hc => h c (Or.inr hc))]
      · intro h
        cases h₁ : Δ₁.eval I <;> cases h₂ : Δ₂.eval I <;> simp [h₁, h₂] at h
        rintro c (hc | hc) <;> [exact ih₁.mpr h₁ c hc; exact ih₂.mpr h₂ c hc]
  | form _ e | aunit e | munit e | add _ _ e =>
      cases hb : e.eval I <;> simp [BoolExpr.evalBool_def, hb]

/-- `evalBunch` preserves multiplicative bunch combination up to `BunchEquiv`. -/
theorem evalBunch_mul_equiv (I : X → Bool) (Δ₁ Δ₂ : AnnBunch A X) :
    BunchEquiv ((AnnBunch.mul Δ₁ Δ₂).evalBunch I)
      (Bunch.mul (Δ₁.evalBunch I) (Δ₂.evalBunch I)) := by
  simp only [evalBunch, eval_mul]
  cases eval I Δ₁ <;> cases eval I Δ₂ <;>
    [exact .symm (.mul_munit .munit); exact .symm (.munit_mul _);
     exact .symm (.mul_munit _); exact .refl _]

/-- Multiplying `Δ` by expressions that all evaluate to a constant `b` either retains `Δ.eval I`
or deletes `Δ` completely. -/
theorem eval_mulWithExprs_const (I : X → Bool) (Δ : AnnBunch A X) (es : List (BoolExpr X))
    (b : Bool) (hlen : es.length = Δ.mulWidth) (hb : ∀ e ∈ es, e.evalBool I = b) :
    (Δ.mulWithExprs es).eval I = if b then Δ.eval I else none := by
  induction Δ generalizing es with
  | mul Δ₁ Δ₂ ih₁ ih₂ =>
      simp only [mulWidth_mul] at hlen
      have ih₁' := ih₁ (es.take Δ₁.mulWidth) (by simp; omega)
        (fun e he => hb e (List.mem_of_mem_take he))
      have ih₂' := ih₂ (es.drop Δ₁.mulWidth) (by simp; omega)
        (fun e he => hb e (List.mem_of_mem_drop he))
      cases b <;> simp [ih₁', ih₂']
  | form _ _ | aunit _ | munit _ | add _ _ _ =>
      rcases es with _ | ⟨e', _⟩
      · simp at hlen
      · have he' : e'.evalBool I = b := hb e' List.mem_cons_self
        cases b <;> simp [he']

private lemma mul_eval_if_split {A : Type*} (b₁ b₂ : Bool) (g : Bunch A) :
    BunchEquiv (.mul ((if b₂ && b₁ then some g else none).getD .munit)
      ((if b₂ && !b₁ then some g else none).getD .munit))
      ((if b₂ then some g else none).getD .munit) := by
  cases b₁ <;> cases b₂ <;> simp only [Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
    ite_true, ite_false, Option.getD_none, Option.getD_some, Bool.false_eq_true] <;>
    [exact .mul_munit .munit; exact .munit_mul g; exact .mul_munit .munit; exact .mul_munit g]

private lemma eval_mulWithExprs_split (I : X → Bool) (Δ : AnnBunch A X) (es : List (BoolExpr X))
    (hlen : es.length = Δ.mulWidth) :
    BunchEquiv (.mul ((Δ.mulWithExprs es).evalBunch I)
      ((Δ.mulWithExprs (es.map .compl)).evalBunch I)) (Δ.evalBunch I) := by
  induction Δ generalizing es with
  | mul Δ₁ Δ₂ ih₁ ih₂ =>
      simp only [mulWidth_mul] at hlen; simp only [mulWithExprs_mul]
      refine .trans (.mul_congr (evalBunch_mul_equiv I _ _) (evalBunch_mul_equiv I _ _)) ?_
      have hswap : ∀ a b c d : Bunch A,
          BunchEquiv (.mul (.mul a b) (.mul c d)) (.mul (.mul a c) (.mul b d)) := fun a b c d =>
        .trans (.mul_assoc _ _ _) (.trans (.mul_congr_right _ (.trans (.symm (.mul_assoc _ _ _))
          (.trans (.mul_congr_left _ (.mul_comm _ _)) (.mul_assoc _ _ _))))
          (.symm (.mul_assoc _ _ _)))
      rw [← List.map_take, ← List.map_drop]
      refine .trans (hswap _ _ _ _) (.trans (.mul_congr ?_ ?_)
        (.symm (evalBunch_mul_equiv I Δ₁ Δ₂)))
      · exact ih₁ (es.take Δ₁.mulWidth) (by simp; omega)
      · exact ih₂ (es.drop Δ₁.mulWidth) (by simp; omega)
  | form φ e =>
      rcases es with _ | ⟨e', _⟩; · simp at hlen
      · simpa [evalBunch] using mul_eval_if_split (e'.evalBool I) (e.evalBool I) (.form φ)
  | aunit e =>
      rcases es with _ | ⟨e', _⟩; · simp at hlen
      · simpa [evalBunch] using mul_eval_if_split (e'.evalBool I) (e.evalBool I) .aunit
  | munit e =>
      rcases es with _ | ⟨e', _⟩; · simp at hlen
      · simpa [evalBunch] using mul_eval_if_split (e'.evalBool I) (e.evalBool I) .munit
  | add Δ₁ Δ₂ e =>
      rcases es with _ | ⟨e', _⟩; · simp at hlen
      · simpa [evalBunch] using
          mul_eval_if_split (e'.evalBool I) (e.evalBool I) (.add (Δ₁.evalBunch I) (Δ₂.evalBunch I))

/-- Splitting an annotated bunch via `mulPos V` and `mulNeg V` recovers `Δ` modulo `BunchEquiv`. -/
theorem evalBunch_mulPos_mulNeg_equiv (I : X → Bool) (Δ : AnnBunch A X) (V : List X)
    (hV : V.length = Δ.mulWidth) :
    BunchEquiv (.mul ((Δ.mulPos V).evalBunch I) ((Δ.mulNeg V).evalBunch I)) (Δ.evalBunch I) := by
  simpa [mulPos, mulNeg, List.map_map, Function.comp_def] using
    eval_mulWithExprs_split I Δ (V.map .var) (by simpa using hV)

/-- Rename Boolean variables in an `AnnBunch A X` along `f : X → Y`. -/
def rename {Y : Type*} (f : X → Y) : AnnBunch A X → AnnBunch A Y
  | .form φ e => .form φ (e.rename f)
  | .aunit e => .aunit (e.rename f) | .munit e => .munit (e.rename f)
  | .add Δ₁ Δ₂ e => .add (Δ₁.rename f) (Δ₂.rename f) (e.rename f)
  | .mul Δ₁ Δ₂ => .mul (Δ₁.rename f) (Δ₂.rename f)

/-- Variable renaming leaves constant-`1` annotations `Γ.annotateOne` unchanged. -/
@[simp, grind =] theorem rename_annotateOne {Y : Type*} (f : X → Y) (Γ : Bunch A) :
    (Γ.annotateOne : AnnBunch A X).rename f = Γ.annotateOne := by induction Γ <;> simp [rename, *]
/-- Variable renaming preserves `mulWidth`. -/
@[simp, grind =] theorem mulWidth_rename {Y : Type*} (f : X → Y) (Δ : AnnBunch A X) :
    (Δ.rename f).mulWidth = Δ.mulWidth := by induction Δ <;> simp [rename, *]

/-- Variable renaming commutes with `mulWithExprs`. -/
theorem rename_mulWithExprs {Y : Type*} (f : X → Y) (Δ : AnnBunch A X) (es : List (BoolExpr X)) :
    (Δ.mulWithExprs es).rename f =
      (Δ.rename f).mulWithExprs (es.map (BoolExpr.rename f)) := by
  induction Δ generalizing es with
  | mul _ _ ih₁ ih₂ =>
      simp only [mulWithExprs_mul, rename, mulWidth_rename]
      rw [← List.map_take, ← List.map_drop, ih₁, ih₂]
  | form _ _ | aunit _ | munit _ | add _ _ _ =>
      cases es with
      | nil => rfl
      | cons e _ =>
          first | exact congrArg (AnnBunch.form _) (BoolExpr.rename_smartMul f _ e)
                | exact congrArg AnnBunch.aunit (BoolExpr.rename_smartMul f _ e)
                | exact congrArg AnnBunch.munit (BoolExpr.rename_smartMul f _ e)
                | exact congrArg (AnnBunch.add _ _) (BoolExpr.rename_smartMul f _ e)

/-- Variable renaming commutes with `mulPos`. -/
theorem rename_mulPos {Y : Type*} (f : X → Y) (Δ : AnnBunch A X) (V : List X) :
    (Δ.mulPos V).rename f = (Δ.rename f).mulPos (V.map f) := by
  simp [mulPos, rename_mulWithExprs, List.map_map, Function.comp_def]
/-- Variable renaming commutes with `mulNeg`. -/
theorem rename_mulNeg {Y : Type*} (f : X → Y) (Δ : AnnBunch A X) (V : List X) :
    (Δ.mulNeg V).rename f = (Δ.rename f).mulNeg (V.map f) := by
  simp [mulNeg, rename_mulWithExprs, List.map_map, Function.comp_def, BoolExpr.rename]
/-- Variable renaming commutes with `allZero`. -/
theorem allZero_rename {Y : Type*} (f : X → Y) (Δ : AnnBunch A X) :
    (Δ.rename f).allZero = Δ.allZero.map (BoolConstraint.rename f) := by
  induction Δ <;> simp [rename, *]

end AnnBunch

/-- One-hole contexts in `AnnBunch A X`. -/
inductive AnnBunchCtx (A X : Type*) : Type _
  | hole
  | addL (C : AnnBunchCtx A X) (Δ : AnnBunch A X) (e : BoolExpr X)
  | addR (Δ : AnnBunch A X) (C : AnnBunchCtx A X) (e : BoolExpr X)
  | mulL (C : AnnBunchCtx A X) (Δ : AnnBunch A X)
  | mulR (Δ : AnnBunch A X) (C : AnnBunchCtx A X)
  deriving DecidableEq

namespace AnnBunchCtx

variable {A X : Type*}

/-- Fill the hole of an annotated bunch context `C` with `Ξ`. -/
def fill : AnnBunchCtx A X → AnnBunch A X → AnnBunch A X
  | .hole, Ξ => Ξ
  | .addL C Δ e, Ξ => .add (fill C Ξ) Δ e | .addR Δ C e, Ξ => .add Δ (fill C Ξ) e
  | .mulL C Δ, Ξ => .mul (fill C Ξ) Δ | .mulR Δ C, Ξ => .mul Δ (fill C Ξ)

@[simp, grind =] theorem fill_hole (Ξ : AnnBunch A X) : (hole : AnnBunchCtx A X).fill Ξ = Ξ := rfl
@[simp, grind =] theorem fill_addL (C : AnnBunchCtx A X) (Δ Ξ) (e) :
    (addL C Δ e).fill Ξ = .add (C.fill Ξ) Δ e := rfl
@[simp, grind =] theorem fill_addR (Δ) (C : AnnBunchCtx A X) (Ξ) (e) :
    (addR Δ C e).fill Ξ = .add Δ (C.fill Ξ) e := rfl
@[simp, grind =] theorem fill_mulL (C : AnnBunchCtx A X) (Δ Ξ) :
    (mulL C Δ).fill Ξ = .mul (C.fill Ξ) Δ := rfl
@[simp, grind =] theorem fill_mulR (Δ) (C : AnnBunchCtx A X) (Ξ) :
    (mulR Δ C).fill Ξ = .mul Δ (C.fill Ξ) := rfl

/-- Compose two annotated bunch contexts `C₁[C₂[□]]`. -/
def comp : AnnBunchCtx A X → AnnBunchCtx A X → AnnBunchCtx A X
  | .hole, C₂ => C₂
  | .addL C₁ Δ e, C₂ => .addL (comp C₁ C₂) Δ e | .addR Δ C₁ e, C₂ => .addR Δ (comp C₁ C₂) e
  | .mulL C₁ Δ, C₂ => .mulL (comp C₁ C₂) Δ | .mulR Δ C₁, C₂ => .mulR Δ (comp C₁ C₂)

/-- Filling a composed annotated bunch context equals nested context filling. -/
@[simp, grind =] theorem fill_comp (C₁ C₂ : AnnBunchCtx A X) (Ξ : AnnBunch A X) :
    (comp C₁ C₂).fill Ξ = C₁.fill (C₂.fill Ξ) := by induction C₁ <;> simp [comp, *]

/-- Constraints ensuring all enclosing additive nodes on the path to the hole evaluate to `1`. -/
def activeConstraints : AnnBunchCtx A X → List (BoolConstraint X)
  | .hole => []
  | .addL C _ e | .addR _ C e => .eq e .one :: activeConstraints C
  | .mulL C _ | .mulR _ C => activeConstraints C

/-- Constraints forcing `C` to be multiplicative-only with hole condition `c` and `0` on
multiplicative siblings. -/
def mulHoleConstraints (c : BoolConstraint X) : AnnBunchCtx A X → List (BoolConstraint X)
  | .hole => [c] | .addL _ _ _ | .addR _ _ _ => [.bot]
  | .mulL C Δ => mulHoleConstraints c C ++ Δ.allZero
  | .mulR Δ C => Δ.allZero ++ mulHoleConstraints c C

@[simp, grind =] theorem mulHoleConstraints_hole (c) :
    (hole : AnnBunchCtx A X).mulHoleConstraints c = [c] := rfl
@[simp, grind =] theorem mulHoleConstraints_mulL (c) (C : AnnBunchCtx A X) (Δ) :
    (mulL C Δ).mulHoleConstraints c = C.mulHoleConstraints c ++ Δ.allZero := rfl
@[simp, grind =] theorem mulHoleConstraints_mulR (c) (Δ) (C : AnnBunchCtx A X) :
    (mulR Δ C).mulHoleConstraints c = Δ.allZero ++ C.mulHoleConstraints c := rfl
@[simp, grind =] theorem mulHoleConstraints_addL (c) (C : AnnBunchCtx A X) (Δ) (e) :
    (addL C Δ e).mulHoleConstraints c = [.bot] := rfl
@[simp, grind =] theorem mulHoleConstraints_addR (c) (Δ) (C : AnnBunchCtx A X) (e) :
    (addR Δ C e).mulHoleConstraints c = [.bot] := rfl

/-- Satisfaction of `.eq e .one` implies `e.evalBool I = true`. -/
theorem evalBool_of_eq_one {I : X → Bool} {e : BoolExpr X}
    (h : BoolConstraint.Holds I (.eq e .one)) : e.evalBool I = true := by
  simpa [BoolExpr.evalBool_def] using h

/-- Satisfaction of `C.mulHoleConstraints (.eq e .one)` implies `e.evalBool I = true`. -/
theorem mulHole_eq_one_of_mem {C : AnnBunchCtx A X} {e : BoolExpr X} {I : X → Bool}
    (hc : ∀ c ∈ C.mulHoleConstraints (.eq e .one), c.Holds I) : e.evalBool I = true := by
  induction C with
  | hole => exact evalBool_of_eq_one (hc (.eq e .one) (by simp))
  | mulL C _ ih | mulR _ C ih => exact ih (fun c h => hc c (by simp [h]))
  | addL _ _ _ | addR _ _ _ => exact False.elim (hc .bot (by simp))

/-- Under `mulHoleConstraints`, filling `C` with `Ξ` evaluates directly to `Ξ`'s valuation. -/
theorem eval_mulHole_fill_eq (I : X → Bool) (C : AnnBunchCtx A X) {Ξ : AnnBunch A X}
    {e : BoolExpr X} {g : Bunch A} (he : Ξ.eval I = some g)
    (hc : ∀ c ∈ C.mulHoleConstraints (.eq e .one), c.Holds I) :
    (C.fill Ξ).eval I = some g := by
  induction C with
  | hole => exact he
  | mulL C Δ ih =>
      simp only [mulHoleConstraints_mulL, List.mem_append] at hc
      have hC := ih (fun c h => hc c (Or.inl h))
      have hΔ := (AnnBunch.allZero_holds_iff I Δ).mp (fun c h => hc c (Or.inr h))
      simp [hC, hΔ]
  | mulR Δ C ih =>
      simp only [mulHoleConstraints_mulR, List.mem_append] at hc
      have hΔ := (AnnBunch.allZero_holds_iff I Δ).mp (fun c h => hc c (Or.inl h))
      have hC := ih (fun c h => hc c (Or.inr h))
      simp [hC, hΔ]
  | addL _ _ _ | addR _ _ _ => exact False.elim (hc .bot (by simp))

/-- Convenience wrapper for `eval_mulHole_fill_eq` deriving `e.evalBool I = true` from `hc`. -/
theorem eval_mulHole_fill_of_constraints (I : X → Bool) (C : AnnBunchCtx A X) {Ξ : AnnBunch A X}
    {e : BoolExpr X} {g : Bunch A} (hc : ∀ c ∈ C.mulHoleConstraints (.eq e .one), c.Holds I)
    (hξ : e.evalBool I = true → Ξ.eval I = some g) : (C.fill Ξ).eval I = some g :=
  eval_mulHole_fill_eq I C (hξ (mulHole_eq_one_of_mem hc)) hc

/-- Evaluate an annotated bunch context under `I : X → Bool` to an unannotated `BunchCtx A`. -/
def evalCtx (I : X → Bool) : AnnBunchCtx A X → BunchCtx A
  | .hole => .hole
  | .addL C Δ _ => .addL (evalCtx I C) (Δ.evalBunch I)
  | .addR Δ C _ => .addR (Δ.evalBunch I) (evalCtx I C)
  | .mulL C Δ => match Δ.eval I with | some g => .mulL (evalCtx I C) g | none => evalCtx I C
  | .mulR Δ C => match Δ.eval I with | some g => .mulR g (evalCtx I C) | none => evalCtx I C

/-- Active constraints of a composed context concatenate active constraints of both components. -/
@[simp, grind =] theorem activeConstraints_comp (C₁ C₂ : AnnBunchCtx A X) :
    (C₁.comp C₂).activeConstraints = C₁.activeConstraints ++ C₂.activeConstraints := by
  induction C₁ <;> simp [comp, activeConstraints, *]

/-- Evaluating a composed annotated context commutes with `BunchCtx.comp`. -/
@[simp, grind =] theorem evalCtx_comp (I : X → Bool) (C₁ C₂ : AnnBunchCtx A X) :
    (C₁.comp C₂).evalCtx I = (C₁.evalCtx I).comp (C₂.evalCtx I) := by
  induction C₁ with
  | hole => rfl
  | addL _ _ _ ih | addR _ _ _ ih => simp [comp, evalCtx, BunchCtx.comp, ih]
  | mulL _ Δ ih | mulR Δ _ ih =>
      simp only [comp, evalCtx]; cases Δ.eval I <;> simp [BunchCtx.comp, ih]

/-- When `C.activeConstraints` hold and `Ξ` evaluates to `some g₀`, `C.fill Ξ` evaluates to
`some ((C.evalCtx I).fill g₀)`. -/
theorem eval_fill (I : X → Bool) (C : AnnBunchCtx A X) {Ξ : AnnBunch A X} {g₀ : Bunch A}
    (hc : ∀ c ∈ C.activeConstraints, c.Holds I) (hξ : Ξ.eval I = some g₀) :
    (C.fill Ξ).eval I = some ((C.evalCtx I).fill g₀) := by
  induction C with
  | hole => exact hξ
  | addL C Δ e ih | addR Δ C e ih =>
      simp only [activeConstraints, List.mem_cons] at hc
      have he := evalBool_of_eq_one (hc (.eq e .one) (Or.inl rfl))
      simp [he, AnnBunch.evalBunch, ih (fun c h => hc c (Or.inr h)), evalCtx, BunchCtx.fill]
  | mulL C Δ ih | mulR Δ C ih =>
      simp only [fill, AnnBunch.eval, ih hc, evalCtx]; cases Δ.eval I <;> simp [BunchCtx.fill]

/-- Totalized bunch evaluation of `C.fill Ξ` when `C.activeConstraints` hold and `Ξ` is active. -/
theorem evalBunch_fill (I : X → Bool) (C : AnnBunchCtx A X) {Ξ : AnnBunch A X} {g₀ : Bunch A}
    (hc : ∀ c ∈ C.activeConstraints, c.Holds I) (hξ : Ξ.eval I = some g₀) :
    (C.fill Ξ).evalBunch I = (C.evalCtx I).fill g₀ := by
  simp [AnnBunch.evalBunch, eval_fill I C hc hξ]

/-- Congruence of `evalBunch` under filling an active annotated context `C`. -/
theorem evalBunch_fill_equiv (I : X → Bool) (C : AnnBunchCtx A X) (Ξ₁ Ξ₂ : AnnBunch A X)
    (hc : ∀ c ∈ C.activeConstraints, c.Holds I)
    (h : BunchEquiv (Ξ₁.evalBunch I) (Ξ₂.evalBunch I)) :
    BunchEquiv ((C.fill Ξ₁).evalBunch I) ((C.fill Ξ₂).evalBunch I) := by
  induction C with
  | hole => exact h
  | addL C Δ e ih =>
      simp only [activeConstraints, List.mem_cons] at hc
      have he := evalBool_of_eq_one (hc (.eq e .one) (Or.inl rfl))
      simp only [fill, AnnBunch.evalBunch, AnnBunch.eval, he]
      exact .add_congr_left _ (ih (fun c h' => hc c (Or.inr h')))
  | addR Δ C e ih =>
      simp only [activeConstraints, List.mem_cons] at hc
      have he := evalBool_of_eq_one (hc (.eq e .one) (Or.inl rfl))
      simp only [fill, AnnBunch.evalBunch, AnnBunch.eval, he]
      exact .add_congr_right _ (ih (fun c h' => hc c (Or.inr h')))
  | mulL C Δ ih =>
      exact .trans (AnnBunch.evalBunch_mul_equiv I _ _)
        (.trans (.mul_congr_left _ (ih hc)) (.symm (AnnBunch.evalBunch_mul_equiv I _ _)))
  | mulR Δ C ih =>
      exact .trans (AnnBunch.evalBunch_mul_equiv I _ _)
        (.trans (.mul_congr_right _ (ih hc)) (.symm (AnnBunch.evalBunch_mul_equiv I _ _)))

/-- General compatibility of `evalBunch` with `fill` up to `BunchEquiv` whether `Ξ` is retained or
deleted. -/
theorem evalBunch_fill_general (I : X → Bool) (C : AnnBunchCtx A X) (Ξ : AnnBunch A X)
    (hc : ∀ c ∈ C.activeConstraints, c.Holds I) :
    BunchEquiv ((C.fill Ξ).evalBunch I) ((C.evalCtx I).fill (Ξ.evalBunch I)) := by
  cases h : Ξ.eval I with
  | some g => rw [C.evalBunch_fill I hc h]; simp [AnnBunch.evalBunch, h, BunchEquiv.refl]
  | none =>
      have hm : (AnnBunch.munit .one : AnnBunch A X).eval I = some .munit := by simp
      have heq : BunchEquiv (Ξ.evalBunch I) ((AnnBunch.munit .one : AnnBunch A X).evalBunch I) := by
        simp [AnnBunch.evalBunch, h, hm, BunchEquiv.refl]
      refine .trans (C.evalBunch_fill_equiv I Ξ (.munit .one) hc heq) ?_
      rw [C.evalBunch_fill I hc hm]; simp [AnnBunch.evalBunch, h, BunchEquiv.refl]

/-- Lift an unannotated `BunchCtx A` to `AnnBunchCtx A X` by annotating side bunches with `1`. -/
def ofBunchCtx : BunchCtx A → AnnBunchCtx A X
  | .hole => .hole
  | .addL C Γ => .addL (ofBunchCtx C) Γ.annotateOne .one
  | .addR Γ C => .addR Γ.annotateOne (ofBunchCtx C) .one
  | .mulL C Γ => .mulL (ofBunchCtx C) Γ.annotateOne
  | .mulR Γ C => .mulR Γ.annotateOne (ofBunchCtx C)

/-- Filling `ofBunchCtx C` with `Γ.annotateOne` equals `(C.fill Γ).annotateOne`. -/
@[simp, grind =] theorem fill_ofBunchCtx (C : BunchCtx A) (Γ : Bunch A) :
    (ofBunchCtx C : AnnBunchCtx A X).fill Γ.annotateOne = (C.fill Γ).annotateOne := by
  induction C <;> simp [ofBunchCtx, BunchCtx.fill, *]

/-- Every active constraint of `ofBunchCtx C` is `.eq .one .one` and holds under any `I`. -/
theorem activeConstraints_ofBunchCtx (I : X → Bool) (C : BunchCtx A) :
    ∀ c ∈ (ofBunchCtx C : AnnBunchCtx A X).activeConstraints, c.Holds I := by
  induction C with
  | hole => simp [ofBunchCtx, activeConstraints]
  | addL _ _ ih | addR _ _ ih =>
      simp only [ofBunchCtx, activeConstraints, List.mem_cons]
      rintro c (rfl | hc) <;> [simp; exact ih _ hc]
  | mulL _ _ ih | mulR _ _ ih => exact ih

/-- Rename Boolean variables in an `AnnBunchCtx A X` along `f : X → Y`. -/
def rename {Y : Type*} (f : X → Y) : AnnBunchCtx A X → AnnBunchCtx A Y
  | .hole => .hole
  | .addL C Δ e => .addL (C.rename f) (Δ.rename f) (e.rename f)
  | .addR Δ C e => .addR (Δ.rename f) (C.rename f) (e.rename f)
  | .mulL C Δ => .mulL (C.rename f) (Δ.rename f)
  | .mulR Δ C => .mulR (Δ.rename f) (C.rename f)

/-- Variable renaming commutes with context filling. -/
theorem fill_rename {Y : Type*} (f : X → Y) (C : AnnBunchCtx A X) (Ξ : AnnBunch A X) :
    (C.fill Ξ).rename f = (C.rename f).fill (Ξ.rename f) := by
  induction C <;> simp [AnnBunch.rename, rename, *]

/-- Variable renaming commutes with `activeConstraints`. -/
theorem activeConstraints_rename {Y : Type*} (f : X → Y) (C : AnnBunchCtx A X) :
    (C.rename f).activeConstraints = C.activeConstraints.map (BoolConstraint.rename f) := by
  induction C <;> simp [rename, activeConstraints, *]

/-- Variable renaming commutes with `mulHoleConstraints`. -/
theorem mulHoleConstraints_rename {Y : Type*} (f : X → Y) (C : AnnBunchCtx A X)
    (c₀ : BoolConstraint X) :
    (C.rename f).mulHoleConstraints (c₀.rename f) =
      (C.mulHoleConstraints c₀).map (BoolConstraint.rename f) := by
  induction C <;> simp [rename, BoolConstraint.rename, AnnBunch.allZero_rename, *]

end AnnBunchCtx

/-- Constraint-guarded coherent equivalence on Boolean-annotated bunches. -/
inductive AnnCondEquiv {A X : Type*} :
    List (BoolConstraint X) → AnnBunch A X → AnnBunch A X → Prop
  | refl (Δ : AnnBunch A X) : AnnCondEquiv [] Δ Δ
  | symm {cs : List (BoolConstraint X)} {Δ₁ Δ₂ : AnnBunch A X} :
      AnnCondEquiv cs Δ₁ Δ₂ → AnnCondEquiv cs Δ₂ Δ₁
  | trans {cs₁ cs₂ : List (BoolConstraint X)} {Δ₁ Δ₂ Δ₃ : AnnBunch A X} :
      AnnCondEquiv cs₁ Δ₁ Δ₂ → AnnCondEquiv cs₂ Δ₂ Δ₃ → AnnCondEquiv (cs₁ ++ cs₂) Δ₁ Δ₃
  | add_assoc (Δ₁ Δ₂ Δ₃ : AnnBunch A X) :
      AnnCondEquiv [] (.add (.add Δ₁ Δ₂ .one) Δ₃ .one) (.add Δ₁ (.add Δ₂ Δ₃ .one) .one)
  | add_comm (Δ₁ Δ₂ : AnnBunch A X) (e : BoolExpr X) :
      AnnCondEquiv [] (.add Δ₁ Δ₂ e) (.add Δ₂ Δ₁ e)
  | add_aunit (Δ : AnnBunch A X) : AnnCondEquiv [] (.add Δ (.aunit .one) .one) Δ
  | mul_assoc (Δ₁ Δ₂ Δ₃ : AnnBunch A X) :
      AnnCondEquiv [] (.mul (.mul Δ₁ Δ₂) Δ₃) (.mul Δ₁ (.mul Δ₂ Δ₃))
  | mul_comm (Δ₁ Δ₂ : AnnBunch A X) : AnnCondEquiv [] (.mul Δ₁ Δ₂) (.mul Δ₂ Δ₁)
  | mul_munit (Δ : AnnBunch A X) (e : BoolExpr X) : AnnCondEquiv [] (.mul Δ (.munit e)) Δ
  | drop_zero_right (Δ Z : AnnBunch A X) : AnnCondEquiv Z.allZero (.mul Δ Z) Δ
  | set_one_form (φ : BIFormula A) (e : BoolExpr X) :
      AnnCondEquiv [.eq e .one] (.form φ e) (.form φ .one)
  | set_one_aunit (e : BoolExpr X) : AnnCondEquiv [.eq e .one] (.aunit e) (.aunit .one)
  | set_one_munit (e : BoolExpr X) : AnnCondEquiv [.eq e .one] (.munit e) (.munit .one)
  | set_one_add (Δ₁ Δ₂ : AnnBunch A X) (e : BoolExpr X) :
      AnnCondEquiv [.eq e .one] (.add Δ₁ Δ₂ e) (.add Δ₁ Δ₂ .one)
  | add_congr {cs₁ cs₂ : List (BoolConstraint X)} {Δ₁ Δ₁' Δ₂ Δ₂' : AnnBunch A X}
      {e : BoolExpr X} :
      AnnCondEquiv cs₁ Δ₁ Δ₁' → AnnCondEquiv cs₂ Δ₂ Δ₂' →
      AnnCondEquiv (cs₁ ++ cs₂) (.add Δ₁ Δ₂ e) (.add Δ₁' Δ₂' e)
  | mul_congr {cs₁ cs₂ : List (BoolConstraint X)} {Δ₁ Δ₁' Δ₂ Δ₂' : AnnBunch A X} :
      AnnCondEquiv cs₁ Δ₁ Δ₁' → AnnCondEquiv cs₂ Δ₂ Δ₂' →
      AnnCondEquiv (cs₁ ++ cs₂) (.mul Δ₁ Δ₂) (.mul Δ₁' Δ₂')

/-- Soundness of constraint-guarded equivalence: whenever every constraint in `cs` holds under `I`,
evaluating `Δ₁` and `Δ₂` yields coherently equivalent bunches. -/
theorem AnnCondEquiv.sound {A X : Type*} {cs : List (BoolConstraint X)} {Δ₁ Δ₂ : AnnBunch A X}
    (h : AnnCondEquiv cs Δ₁ Δ₂) (I : X → Bool) (hI : ∀ c ∈ cs, c.Holds I) :
    BunchEquiv (Δ₁.evalBunch I) (Δ₂.evalBunch I) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm (ih hI)
  | trans _ _ ih₁ ih₂ =>
      exact .trans (ih₁ (fun c h => hI c (List.mem_append_left _ h)))
        (ih₂ (fun c h => hI c (List.mem_append_right _ h)))
  | add_assoc _ _ _ => simp [AnnBunch.evalBunch, BunchEquiv.add_assoc]
  | add_comm _ _ e =>
      simp only [AnnBunch.evalBunch, AnnBunch.eval]
      cases e.evalBool I <;> [exact .refl _; exact .add_comm _ _]
  | add_aunit _ => simp [AnnBunch.evalBunch, BunchEquiv.add_aunit]
  | mul_assoc _ _ _ =>
      refine .trans (AnnBunch.evalBunch_mul_equiv I _ _)
        (.trans (.mul_congr_left _ (AnnBunch.evalBunch_mul_equiv I _ _))
        (.trans (.mul_assoc _ _ _) (.trans (.mul_congr_right _
          (.symm (AnnBunch.evalBunch_mul_equiv I _ _)))
          (.symm (AnnBunch.evalBunch_mul_equiv I _ _)))))
  | mul_comm Δ₁ Δ₂ =>
      refine .trans (AnnBunch.evalBunch_mul_equiv I _ _)
        (.trans (.mul_comm (Δ₁.evalBunch I) (Δ₂.evalBunch I))
          (.symm (AnnBunch.evalBunch_mul_equiv I _ _)))
  | mul_munit Δ e =>
      simp only [AnnBunch.evalBunch, AnnBunch.eval]
      cases e.evalBool I <;> cases Δ.eval I <;> simp [BunchEquiv.refl, BunchEquiv.mul_munit]
  | drop_zero_right Δ Z =>
      have hZ : Z.eval I = none := (AnnBunch.allZero_holds_iff I Z).mp hI
      simp only [AnnBunch.evalBunch, AnnBunch.eval, hZ]
      cases Δ.eval I <;> exact .refl _
  | set_one_form _ e | set_one_aunit e | set_one_munit e | set_one_add _ _ e =>
      have he := AnnBunchCtx.evalBool_of_eq_one (hI (.eq e .one) (by simp))
      simp [AnnBunch.evalBunch, he, BunchEquiv.refl]
  | @add_congr _ _ _ _ _ _ e _ _ ih₁ ih₂ =>
      have h₁ := ih₁ (fun c h => hI c (List.mem_append_left _ h))
      have h₂ := ih₂ (fun c h => hI c (List.mem_append_right _ h))
      simp only [AnnBunch.evalBunch, AnnBunch.eval]
      cases e.evalBool I <;> [exact .refl _; exact .add_congr h₁ h₂]
  | mul_congr _ _ ih₁ ih₂ =>
      have h₁ := ih₁ (fun c h => hI c (List.mem_append_left _ h))
      have h₂ := ih₂ (fun c h => hI c (List.mem_append_right _ h))
      exact .trans (AnnBunch.evalBunch_mul_equiv I _ _)
        (.trans (.mul_congr h₁ h₂) (.symm (AnnBunch.evalBunch_mul_equiv I _ _)))

/-- `AnnCondEquiv` is preserved by filling any annotated one-hole context `C`. -/
theorem AnnCondEquiv.fill_congr {A X : Type*} {cs : List (BoolConstraint X)}
    {Δ₁ Δ₂ : AnnBunch A X} (C : AnnBunchCtx A X) (h : AnnCondEquiv cs Δ₁ Δ₂) :
    AnnCondEquiv cs (C.fill Δ₁) (C.fill Δ₂) := by
  induction C with
  | hole => exact h
  | addL _ Δ e ih => simpa using (List.append_nil cs ▸ .add_congr (e := e) ih (.refl Δ))
  | addR Δ _ e ih => simpa using (List.nil_append cs ▸ .add_congr (e := e) (.refl Δ) ih)
  | mulL _ Δ ih => simpa using (List.append_nil cs ▸ .mul_congr ih (.refl Δ))
  | mulR Δ _ ih => simpa using (List.nil_append cs ▸ .mul_congr (.refl Δ) ih)

/-- Lift an unannotated `BunchEquiv Γ₁ Γ₂` to a constraint-free `AnnCondEquiv` on `annotateOne`. -/
theorem AnnCondEquiv.ofBunchEquiv {A X : Type*} {Γ₁ Γ₂ : Bunch A} (h : BunchEquiv Γ₁ Γ₂) :
    AnnCondEquiv [] (Γ₁.annotateOne : AnnBunch A X) Γ₂.annotateOne := by
  induction h with
  | refl => exact .refl _ | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => simpa using .trans ih₁ ih₂
  | add_assoc _ _ _ => exact .add_assoc _ _ _ | add_comm _ _ => exact .add_comm _ _ _
  | add_aunit _ => exact .add_aunit _ | mul_assoc _ _ _ => exact .mul_assoc _ _ _
  | mul_comm _ _ => exact AnnCondEquiv.mul_comm _ _ | mul_munit _ => exact .mul_munit _ _
  | add_congr _ _ ih₁ ih₂ => simpa using .add_congr ih₁ ih₂
  | mul_congr _ _ ih₁ ih₂ => simpa using .mul_congr ih₁ ih₂

/-- Variable renaming preserves `AnnCondEquiv` along `BoolConstraint.rename f`. -/
theorem AnnCondEquiv.rename {A X Y : Type*} (f : X → Y) {cs : List (BoolConstraint X)}
    {Δ₁ Δ₂ : AnnBunch A X} (h : AnnCondEquiv cs Δ₁ Δ₂) :
    AnnCondEquiv (cs.map (BoolConstraint.rename f)) (Δ₁.rename f) (Δ₂.rename f) := by
  induction h with
  | refl => exact .refl _ | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => simpa [List.map_append] using .trans ih₁ ih₂
  | add_assoc _ _ _ => exact .add_assoc _ _ _ | add_comm _ _ _ => exact .add_comm _ _ _
  | add_aunit _ => exact .add_aunit _ | mul_assoc _ _ _ => exact .mul_assoc _ _ _
  | mul_comm Δ₁ Δ₂ => exact AnnCondEquiv.mul_comm (Δ₁.rename f) (Δ₂.rename f)
  | mul_munit _ _ => exact .mul_munit _ _
  | drop_zero_right Δ Z =>
      simpa [AnnBunch.allZero_rename, AnnBunch.rename] using
        AnnCondEquiv.drop_zero_right (Δ.rename f) (Z.rename f)
  | set_one_form _ _ => exact .set_one_form _ _ | set_one_aunit _ => exact .set_one_aunit _
  | set_one_munit _ => exact .set_one_munit _ | set_one_add _ _ _ => exact .set_one_add _ _ _
  | add_congr _ _ ih₁ ih₂ => simpa [List.map_append, AnnBunch.rename] using .add_congr ih₁ ih₂
  | mul_congr _ _ ih₁ ih₂ => simpa [List.map_append, AnnBunch.rename] using .mul_congr ih₁ ih₂

/-- In every nontrivial `BooleanAlgebra B` (in particular `Bool`), the literal equation
`∀ a b c : B, a ⊔ b = b ⊔ c` fails because `a = ⊥, b = ⊥, c = ⊤` forces `⊥ = ⊤`. -/
theorem boolAlgebra_add_comm_typo_refuted (B : Type*) [BooleanAlgebra B] [Nontrivial B] :
    ¬ (∀ a b c : B, a ⊔ b = b ⊔ c) := by
  intro h
  have hbt : (⊥ : B) = ⊤ := by simpa using h ⊥ ⊥ ⊤
  exact bot_ne_top hbt

end Papers.arxiv_2301_02125
