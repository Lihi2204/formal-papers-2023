module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno da Ré, Damian Szmuc, Emmanuel Chemla,
   Paul Égré, "On three-valued presentations of classical logic", arXiv:2312.16035,
   https://arxiv.org/abs/2312.16035, DOI: https://doi.org/10.1017/S1755020323000114. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.ThreeValued
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Constant-Expressive Three-Valued **LK**, Uniqueness of Strong Kleene, and `ss ∩ tt` Impossibility

Formalization of the constant-expressive results in Section 4.1:
- `ConstPropositionalFormula`, `evalConstScheme`, and `constSchemeEntails` for all five
  intersective mixed consequence relations (`ss`, `tt`, `st`, `ts`, `ss ∩ tt`) with truth constants
  for all three values of `KleeneThreeChain`.
- Connective-by-connective **LK** uniqueness under both `st` and `ts` (`negOp_eq_inv`,
  `conjOp_eq_inf`, `disjOp_eq_sup`), yielding `strongKleeneScheme` as the unique constant-expressive
  **LK** scheme (`hasConstLKRules_iff_eq_strongKleeneScheme`, `natCard_hasConstLKRules_eq_one`),
  sharply contrasting with the 528 constant-free classical `st` schemes (e.g.
  `not_hasConstLKRules_weakKleeneScheme`), plus failure of Cut on `strongKleeneScheme` under `st`
  in the constant-expressive language (`not_constSchemeEntails_st_trans_strongKleeneScheme`).
- Atomic overlap for `constSchemeEntails .ssInterTt`, failure of constant-expressive negation **LK**
  rules (`not_hasConstNegLKRules_ssInterTt`), and impossibility of any Boolean-normal unary operator
  being Gentzen-regular in the general `\label{def:regconn}` sense under `ss ∩ tt`
  (`not_constNegGentzenRegular_of_isBooleanNormal`).

## Main declarations

All declarations live in `Papers.arxiv_2312_16035`:

- `ConstPropositionalFormula`, `ConstPropositionalFormula.IsAtomic`, `evalConstScheme`,
  `constSchemeEntails`.
- `HasConstNegLKRules`, `HasConstConjLKRules`, `HasConstDisjLKRules`, `HasConstLKRules`.
- `hasConstLKRules_strongKleeneScheme`, `negOp_eq_inv_of_hasConstNegLKRules`,
  `conjOp_eq_inf_of_hasConstConjLKRules`, `disjOp_eq_sup_of_hasConstDisjLKRules`,
  `eq_strongKleeneScheme_of_hasConstLKRules`, `hasConstLKRules_iff_eq_strongKleeneScheme`,
  `natCard_hasConstLKRules_eq_one`, `not_hasConstLKRules_weakKleeneScheme`,
  `not_constSchemeEntails_st_trans_strongKleeneScheme`.
- `constSchemeEntails_ssInterTt_atomicOverlap`, `not_hasConstNegLKRules_ssInterTt`,
  `not_constNegGentzenRegular_of_isBooleanNormal`.

## Source correspondence

`revised_version.tex`:
- Section 4.1 (`\label{sec:gr}`, L695–L707, L717): `ConstPropositionalFormula`,
  `HasConstNegLKRules`, `HasConstConjLKRules`, `HasConstDisjLKRules`, `HasConstLKRules`,
  `negOp_eq_inv_of_hasConstNegLKRules`, `conjOp_eq_inf_of_hasConstConjLKRules`,
  `disjOp_eq_sup_of_hasConstDisjLKRules`, `hasConstLKRules_iff_eq_strongKleeneScheme`,
  `natCard_hasConstLKRules_eq_one`, `not_hasConstLKRules_weakKleeneScheme`,
  `constSchemeEntails_ssInterTt_atomicOverlap`, `not_hasConstNegLKRules_ssInterTt`,
  `not_constNegGentzenRegular_of_isBooleanNormal`.
- Section 4.2 (`\label{sect:philosophical}`, L732):
  `not_constSchemeEntails_st_trans_strongKleeneScheme`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2312_16035

open PaperLib PaperLib.ThreeValuedLogic

/-- Constant-expressive propositional formulas over `P` with truth constants for all three
values of `KleeneThreeChain`. -/
inductive ConstPropositionalFormula (P : Type u) : Type u
  /-- Atomic proposition `p`. -/
  | atom : P → ConstPropositionalFormula P
  /-- Truth constant for `.bot`, `.mid`, or `.top`. -/
  | const : KleeneThreeChain → ConstPropositionalFormula P
  /-- Negation `¬φ`. -/
  | neg : ConstPropositionalFormula P → ConstPropositionalFormula P
  /-- Conjunction `φ ∧ ψ`. -/
  | conj : ConstPropositionalFormula P → ConstPropositionalFormula P → ConstPropositionalFormula P
  /-- Disjunction `φ ∨ ψ`. -/
  | disj : ConstPropositionalFormula P → ConstPropositionalFormula P → ConstPropositionalFormula P
  deriving DecidableEq

namespace ConstPropositionalFormula

section Basic
variable {P : Type*}

instance instInhabited : Inhabited (ConstPropositionalFormula P) := ⟨.const .bot⟩

/-- Predicate asserting that a constant-expressive formula is an atomic proposition. -/
def IsAtomic (φ : ConstPropositionalFormula P) : Prop := ∃ p : P, φ = .atom p

instance instDecidablePredIsAtomic : DecidablePred (IsAtomic (P := P))
  | .atom p => isTrue ⟨p, rfl⟩
  | .const _ => isFalse fun ⟨_, h⟩ ↦ by cases h
  | .neg _ => isFalse fun ⟨_, h⟩ ↦ by cases h
  | .conj _ _ => isFalse fun ⟨_, h⟩ ↦ by cases h
  | .disj _ _ => isFalse fun ⟨_, h⟩ ↦ by cases h

/-- Definitional characterization of `ConstPropositionalFormula.IsAtomic`. -/
@[simp, grind =] theorem isAtomic_iff (φ : ConstPropositionalFormula P) :
    φ.IsAtomic ↔ ∃ p : P, φ = .atom p := Iff.rfl

/-- Atomic formulas satisfy `IsAtomic`. -/
theorem isAtomic_atom (p : P) : IsAtomic (.atom p) := ⟨p, rfl⟩

end Basic

end ConstPropositionalFormula

section ConstSemantics
variable {P : Type u}

/-- Valuation of a `ConstPropositionalFormula P` under scheme `X` and `v : P → KleeneThreeChain`. -/
def evalConstScheme (X : ThreeValuedScheme) (v : P → KleeneThreeChain) :
    ConstPropositionalFormula P → KleeneThreeChain
  | .atom p => v p
  | .const c => c
  | .neg φ => X.negOp (evalConstScheme X v φ)
  | .conj φ ψ => X.conjOp (evalConstScheme X v φ) (evalConstScheme X v ψ)
  | .disj φ ψ => X.disjOp (evalConstScheme X v φ) (evalConstScheme X v ψ)

/-- Definitional unfolding of `evalConstScheme`. -/
theorem evalConstScheme_def (X : ThreeValuedScheme) (v : P → KleeneThreeChain)
    (φ : ConstPropositionalFormula P) :
    evalConstScheme X v φ = match φ with
      | .atom p => v p
      | .const c => c
      | .neg φ => X.negOp (evalConstScheme X v φ)
      | .conj φ ψ => X.conjOp (evalConstScheme X v φ) (evalConstScheme X v ψ)
      | .disj φ ψ => X.disjOp (evalConstScheme X v φ) (evalConstScheme X v ψ) := by
  cases φ <;> rfl

@[simp, grind =] lemma evalConstScheme_atom (X : ThreeValuedScheme) (v : P → KleeneThreeChain)
    (p : P) : evalConstScheme X v (.atom p) = v p := rfl
@[simp, grind =] lemma evalConstScheme_const (X : ThreeValuedScheme) (v : P → KleeneThreeChain)
    (c : KleeneThreeChain) : evalConstScheme X v (.const c) = c := rfl
@[simp, grind =] lemma evalConstScheme_neg (X : ThreeValuedScheme) (v : P → KleeneThreeChain)
    (φ : ConstPropositionalFormula P) :
    evalConstScheme X v (.neg φ) = X.negOp (evalConstScheme X v φ) := rfl
@[simp, grind =] lemma evalConstScheme_conj (X : ThreeValuedScheme) (v : P → KleeneThreeChain)
    (φ ψ : ConstPropositionalFormula P) :
    evalConstScheme X v (.conj φ ψ) =
      X.conjOp (evalConstScheme X v φ) (evalConstScheme X v ψ) := rfl
@[simp, grind =] lemma evalConstScheme_disj (X : ThreeValuedScheme) (v : P → KleeneThreeChain)
    (φ ψ : ConstPropositionalFormula P) :
    evalConstScheme X v (.disj φ ψ) =
      X.disjOp (evalConstScheme X v φ) (evalConstScheme X v ψ) := rfl

/-- Three-valued semantic consequence over constant-expressive formulas
`ConstPropositionalFormula P`. -/
def constSchemeEntails (kind : ThreeValuedConsequence) (X : ThreeValuedScheme)
    (Γ Δ : Set (ConstPropositionalFormula P)) : Prop :=
  match kind with
  | .ss => ∀ v, (∀ φ ∈ Γ, evalConstScheme X v φ = .top) →
      ∃ ψ ∈ Δ, evalConstScheme X v ψ = .top
  | .tt => ∀ v, (∀ φ ∈ Γ, (evalConstScheme X v φ).IsDesignated) →
      ∃ ψ ∈ Δ, (evalConstScheme X v ψ).IsDesignated
  | .st => ∀ v, (∀ φ ∈ Γ, evalConstScheme X v φ = .top) →
      ∃ ψ ∈ Δ, (evalConstScheme X v ψ).IsDesignated
  | .ts => ∀ v, (∀ φ ∈ Γ, (evalConstScheme X v φ).IsDesignated) →
      ∃ ψ ∈ Δ, evalConstScheme X v ψ = .top
  | .ssInterTt => ∀ v,
      ((∀ φ ∈ Γ, evalConstScheme X v φ = .top) →
        ∃ ψ ∈ Δ, evalConstScheme X v ψ = .top) ∧
      ((∀ φ ∈ Γ, (evalConstScheme X v φ).IsDesignated) →
        ∃ ψ ∈ Δ, (evalConstScheme X v ψ).IsDesignated)

/-- Definitional unfolding of `constSchemeEntails`. -/
theorem constSchemeEntails_def (kind : ThreeValuedConsequence) (X : ThreeValuedScheme)
    (Γ Δ : Set (ConstPropositionalFormula P)) :
    constSchemeEntails kind X Γ Δ = match kind with
      | .ss => ∀ v, (∀ φ ∈ Γ, evalConstScheme X v φ = .top) →
          ∃ ψ ∈ Δ, evalConstScheme X v ψ = .top
      | .tt => ∀ v, (∀ φ ∈ Γ, (evalConstScheme X v φ).IsDesignated) →
          ∃ ψ ∈ Δ, (evalConstScheme X v ψ).IsDesignated
      | .st => ∀ v, (∀ φ ∈ Γ, evalConstScheme X v φ = .top) →
          ∃ ψ ∈ Δ, (evalConstScheme X v ψ).IsDesignated
      | .ts => ∀ v, (∀ φ ∈ Γ, (evalConstScheme X v φ).IsDesignated) →
          ∃ ψ ∈ Δ, evalConstScheme X v ψ = .top
      | .ssInterTt => ∀ v,
          ((∀ φ ∈ Γ, evalConstScheme X v φ = .top) →
            ∃ ψ ∈ Δ, evalConstScheme X v ψ = .top) ∧
          ((∀ φ ∈ Γ, (evalConstScheme X v φ).IsDesignated) →
            ∃ ψ ∈ Δ, (evalConstScheme X v ψ).IsDesignated) := rfl

section ConstEntailsIff
variable (X : ThreeValuedScheme) (Γ Δ : Set (ConstPropositionalFormula P))
@[simp, grind =] theorem constSchemeEntails_ss_iff : constSchemeEntails .ss X Γ Δ ↔
    ∀ v, (∀ φ ∈ Γ, evalConstScheme X v φ = .top) →
      ∃ ψ ∈ Δ, evalConstScheme X v ψ = .top := Iff.rfl
@[simp, grind =] theorem constSchemeEntails_tt_iff : constSchemeEntails .tt X Γ Δ ↔
    ∀ v, (∀ φ ∈ Γ, (evalConstScheme X v φ).IsDesignated) →
      ∃ ψ ∈ Δ, (evalConstScheme X v ψ).IsDesignated := Iff.rfl
@[simp, grind =] theorem constSchemeEntails_st_iff : constSchemeEntails .st X Γ Δ ↔
    ∀ v, (∀ φ ∈ Γ, evalConstScheme X v φ = .top) →
      ∃ ψ ∈ Δ, (evalConstScheme X v ψ).IsDesignated := Iff.rfl
@[simp, grind =] theorem constSchemeEntails_ts_iff : constSchemeEntails .ts X Γ Δ ↔
    ∀ v, (∀ φ ∈ Γ, (evalConstScheme X v φ).IsDesignated) →
      ∃ ψ ∈ Δ, evalConstScheme X v ψ = .top := Iff.rfl
@[simp, grind =] theorem constSchemeEntails_ssInterTt_iff :
    constSchemeEntails .ssInterTt X Γ Δ ↔ ∀ v,
      ((∀ φ ∈ Γ, evalConstScheme X v φ = .top) → ∃ ψ ∈ Δ, evalConstScheme X v ψ = .top) ∧
      ((∀ φ ∈ Γ, (evalConstScheme X v φ).IsDesignated) →
        ∃ ψ ∈ Δ, (evalConstScheme X v ψ).IsDesignated) := Iff.rfl
end ConstEntailsIff

/-- Bidirectional constant-expressive **LK** rules for negation alone. -/
def HasConstNegLKRules (kind : ThreeValuedConsequence) (P : Type u)
    (X : ThreeValuedScheme) : Prop :=
  ∀ (Γ Δ : Set (ConstPropositionalFormula P)) (φ : ConstPropositionalFormula P),
    (constSchemeEntails kind X (insert (.neg φ) Γ) Δ ↔
      constSchemeEntails kind X Γ (insert φ Δ)) ∧
    (constSchemeEntails kind X Γ (insert (.neg φ) Δ) ↔
      constSchemeEntails kind X (insert φ Γ) Δ)

/-- Definitional characterization of `HasConstNegLKRules`. -/
@[simp, grind =] theorem hasConstNegLKRules_iff (kind : ThreeValuedConsequence) (P : Type u)
    (X : ThreeValuedScheme) :
    HasConstNegLKRules kind P X ↔
      ∀ (Γ Δ : Set (ConstPropositionalFormula P)) (φ : ConstPropositionalFormula P),
        (constSchemeEntails kind X (insert (.neg φ) Γ) Δ ↔
          constSchemeEntails kind X Γ (insert φ Δ)) ∧
        (constSchemeEntails kind X Γ (insert (.neg φ) Δ) ↔
          constSchemeEntails kind X (insert φ Γ) Δ) := Iff.rfl

/-- Bidirectional constant-expressive **LK** rules for conjunction alone. -/
def HasConstConjLKRules (kind : ThreeValuedConsequence) (P : Type u)
    (X : ThreeValuedScheme) : Prop :=
  ∀ (Γ Δ : Set (ConstPropositionalFormula P)) (φ ψ : ConstPropositionalFormula P),
    (constSchemeEntails kind X (insert (.conj φ ψ) Γ) Δ ↔
      constSchemeEntails kind X (insert φ (insert ψ Γ)) Δ) ∧
    (constSchemeEntails kind X Γ (insert (.conj φ ψ) Δ) ↔
      constSchemeEntails kind X Γ (insert φ Δ) ∧ constSchemeEntails kind X Γ (insert ψ Δ))

/-- Definitional characterization of `HasConstConjLKRules`. -/
@[simp, grind =] theorem hasConstConjLKRules_iff (kind : ThreeValuedConsequence) (P : Type u)
    (X : ThreeValuedScheme) :
    HasConstConjLKRules kind P X ↔
      ∀ (Γ Δ : Set (ConstPropositionalFormula P)) (φ ψ : ConstPropositionalFormula P),
        (constSchemeEntails kind X (insert (.conj φ ψ) Γ) Δ ↔
          constSchemeEntails kind X (insert φ (insert ψ Γ)) Δ) ∧
        (constSchemeEntails kind X Γ (insert (.conj φ ψ) Δ) ↔
          constSchemeEntails kind X Γ (insert φ Δ) ∧ constSchemeEntails kind X Γ (insert ψ Δ)) :=
  Iff.rfl

/-- Bidirectional constant-expressive **LK** rules for disjunction alone. -/
def HasConstDisjLKRules (kind : ThreeValuedConsequence) (P : Type u)
    (X : ThreeValuedScheme) : Prop :=
  ∀ (Γ Δ : Set (ConstPropositionalFormula P)) (φ ψ : ConstPropositionalFormula P),
    (constSchemeEntails kind X (insert (.disj φ ψ) Γ) Δ ↔
      constSchemeEntails kind X (insert φ Γ) Δ ∧ constSchemeEntails kind X (insert ψ Γ) Δ) ∧
    (constSchemeEntails kind X Γ (insert (.disj φ ψ) Δ) ↔
      constSchemeEntails kind X Γ (insert φ (insert ψ Δ)))

/-- Definitional characterization of `HasConstDisjLKRules`. -/
@[simp, grind =] theorem hasConstDisjLKRules_iff (kind : ThreeValuedConsequence) (P : Type u)
    (X : ThreeValuedScheme) :
    HasConstDisjLKRules kind P X ↔
      ∀ (Γ Δ : Set (ConstPropositionalFormula P)) (φ ψ : ConstPropositionalFormula P),
        (constSchemeEntails kind X (insert (.disj φ ψ) Γ) Δ ↔
          constSchemeEntails kind X (insert φ Γ) Δ ∧ constSchemeEntails kind X (insert ψ Γ) Δ) ∧
        (constSchemeEntails kind X Γ (insert (.disj φ ψ) Δ) ↔
          constSchemeEntails kind X Γ (insert φ (insert ψ Δ))) := Iff.rfl

/-- Bidirectional **LK** rules for constant-expressive formulas under
`constSchemeEntails kind X`. -/
def HasConstLKRules (kind : ThreeValuedConsequence) (P : Type u)
    (X : ThreeValuedScheme) : Prop :=
  ∀ (Γ Δ : Set (ConstPropositionalFormula P)) (φ ψ : ConstPropositionalFormula P),
    (constSchemeEntails kind X (insert (.neg φ) Γ) Δ ↔
      constSchemeEntails kind X Γ (insert φ Δ)) ∧
    (constSchemeEntails kind X Γ (insert (.neg φ) Δ) ↔
      constSchemeEntails kind X (insert φ Γ) Δ) ∧
    (constSchemeEntails kind X (insert (.conj φ ψ) Γ) Δ ↔
      constSchemeEntails kind X (insert φ (insert ψ Γ)) Δ) ∧
    (constSchemeEntails kind X Γ (insert (.conj φ ψ) Δ) ↔
      constSchemeEntails kind X Γ (insert φ Δ) ∧ constSchemeEntails kind X Γ (insert ψ Δ)) ∧
    (constSchemeEntails kind X (insert (.disj φ ψ) Γ) Δ ↔
      constSchemeEntails kind X (insert φ Γ) Δ ∧ constSchemeEntails kind X (insert ψ Γ) Δ) ∧
    (constSchemeEntails kind X Γ (insert (.disj φ ψ) Δ) ↔
      constSchemeEntails kind X Γ (insert φ (insert ψ Δ)))

/-- Definitional characterization of `HasConstLKRules`. -/
@[simp, grind =] theorem hasConstLKRules_iff (kind : ThreeValuedConsequence) (P : Type u)
    (X : ThreeValuedScheme) :
    HasConstLKRules kind P X ↔
      ∀ (Γ Δ : Set (ConstPropositionalFormula P)) (φ ψ : ConstPropositionalFormula P),
        (constSchemeEntails kind X (insert (.neg φ) Γ) Δ ↔
          constSchemeEntails kind X Γ (insert φ Δ)) ∧
        (constSchemeEntails kind X Γ (insert (.neg φ) Δ) ↔
          constSchemeEntails kind X (insert φ Γ) Δ) ∧
        (constSchemeEntails kind X (insert (.conj φ ψ) Γ) Δ ↔
          constSchemeEntails kind X (insert φ (insert ψ Γ)) Δ) ∧
        (constSchemeEntails kind X Γ (insert (.conj φ ψ) Δ) ↔
          constSchemeEntails kind X Γ (insert φ Δ) ∧ constSchemeEntails kind X Γ (insert ψ Δ)) ∧
        (constSchemeEntails kind X (insert (.disj φ ψ) Γ) Δ ↔
          constSchemeEntails kind X (insert φ Γ) Δ ∧ constSchemeEntails kind X (insert ψ Γ) Δ) ∧
        (constSchemeEntails kind X Γ (insert (.disj φ ψ) Δ) ↔
          constSchemeEntails kind X Γ (insert φ (insert ψ Δ))) := Iff.rfl

/-- `HasConstLKRules` extracts `HasConstNegLKRules`. -/
theorem HasConstLKRules.neg {kind : ThreeValuedConsequence} {P : Type u} {X : ThreeValuedScheme}
    (h : HasConstLKRules kind P X) : HasConstNegLKRules kind P X := fun Γ Δ φ ↦
  ⟨(h Γ Δ φ φ).1, (h Γ Δ φ φ).2.1⟩

/-- `HasConstLKRules` extracts `HasConstConjLKRules`. -/
theorem HasConstLKRules.conj {kind : ThreeValuedConsequence} {P : Type u} {X : ThreeValuedScheme}
    (h : HasConstLKRules kind P X) : HasConstConjLKRules kind P X := fun Γ Δ φ ψ ↦
  ⟨(h Γ Δ φ ψ).2.2.1, (h Γ Δ φ ψ).2.2.2.1⟩

/-- `HasConstLKRules` extracts `HasConstDisjLKRules`. -/
theorem HasConstLKRules.disj {kind : ThreeValuedConsequence} {P : Type u} {X : ThreeValuedScheme}
    (h : HasConstLKRules kind P X) : HasConstDisjLKRules kind P X := fun Γ Δ φ ψ ↦
  ⟨(h Γ Δ φ ψ).2.2.2.2.1, (h Γ Δ φ ψ).2.2.2.2.2⟩

end ConstSemantics

section ConstantExpressiveLK
variable {P : Type u}

private lemma strongKleene_lk_of_pred (Qprem Qconcl : KleeneThreeChain → Prop)
    (hnegL : ∀ x, Qprem (KleeneThreeChain.inv x) ↔ ¬Qconcl x)
    (hnegR : ∀ x, Qconcl (KleeneThreeChain.inv x) ↔ ¬Qprem x)
    (hconjL : ∀ x y, Qprem (x ⊓ y) ↔ Qprem x ∧ Qprem y)
    (hconjR : ∀ x y, Qconcl (x ⊓ y) ↔ Qconcl x ∧ Qconcl y)
    (hdisjL : ∀ x y, Qprem (x ⊔ y) ↔ Qprem x ∨ Qprem y)
    (hdisjR : ∀ x y, Qconcl (x ⊔ y) ↔ Qconcl x ∨ Qconcl y)
    (Γ Δ : Set (ConstPropositionalFormula P)) (φ ψ : ConstPropositionalFormula P) :
    let E (A B : Set (ConstPropositionalFormula P)) : Prop :=
      ∀ v, (∀ χ ∈ A, Qprem (evalConstScheme strongKleeneScheme v χ)) →
        ∃ χ ∈ B, Qconcl (evalConstScheme strongKleeneScheme v χ)
    (E (insert (.neg φ) Γ) Δ ↔ E Γ (insert φ Δ)) ∧
    (E Γ (insert (.neg φ) Δ) ↔ E (insert φ Γ) Δ) ∧
    (E (insert (.conj φ ψ) Γ) Δ ↔ E (insert φ (insert ψ Γ)) Δ) ∧
    (E Γ (insert (.conj φ ψ) Δ) ↔ E Γ (insert φ Δ) ∧ E Γ (insert ψ Δ)) ∧
    (E (insert (.disj φ ψ) Γ) Δ ↔ E (insert φ Γ) Δ ∧ E (insert ψ Γ) Δ) ∧
    (E Γ (insert (.disj φ ψ) Δ) ↔ E Γ (insert φ (insert ψ Δ))) := by
  intro E
  simp only [E, Set.mem_insert_iff, forall_eq_or_imp, exists_eq_or_imp, evalConstScheme_neg,
    evalConstScheme_conj, evalConstScheme_disj, strongKleeneScheme_negOp,
    strongKleeneScheme_conjOp, strongKleeneScheme_disjOp, hnegL, hnegR, hconjL, hconjR,
    hdisjL, hdisjR]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun h v hv ↦ ?_, fun h v ⟨hnq, hv⟩ ↦ (h v hv).elim (fun hq ↦ absurd hq hnq) id⟩
    by_cases hq : Qconcl (evalConstScheme strongKleeneScheme v φ)
    · exact Or.inl hq
    · exact Or.inr (h v ⟨hq, hv⟩)
  · refine ⟨fun h v ⟨hp, hv⟩ ↦ (h v hv).elim (fun hnp ↦ absurd hp hnp) id, fun h v hv ↦ ?_⟩
    by_cases hp : Qprem (evalConstScheme strongKleeneScheme v φ)
    · exact Or.inr (h v ⟨hp, hv⟩)
    · exact Or.inl hp
  · exact ⟨fun h v ⟨h1, h2, hv⟩ ↦ h v ⟨⟨h1, h2⟩, hv⟩,
      fun h v ⟨⟨h1, h2⟩, hv⟩ ↦ h v ⟨h1, h2, hv⟩⟩
  · exact ⟨fun h ↦ ⟨fun v hv ↦ (h v hv).elim (fun ⟨h1, _⟩ ↦ Or.inl h1) Or.inr,
        fun v hv ↦ (h v hv).elim (fun ⟨_, h2⟩ ↦ Or.inl h2) Or.inr⟩,
      fun ⟨h1, h2⟩ v hv ↦ (h1 v hv).elim
        (fun ha ↦ (h2 v hv).elim (fun hb ↦ Or.inl ⟨ha, hb⟩) Or.inr) Or.inr⟩
  · exact ⟨fun h ↦ ⟨fun v ⟨hφ, hv⟩ ↦ h v ⟨Or.inl hφ, hv⟩,
        fun v ⟨hψ, hv⟩ ↦ h v ⟨Or.inr hψ, hv⟩⟩,
      fun ⟨h1, h2⟩ v ⟨hd, hv⟩ ↦ hd.elim (fun ha ↦ h1 v ⟨ha, hv⟩) (fun hb ↦ h2 v ⟨hb, hv⟩)⟩
  · simp only [or_assoc]

/-- `strongKleeneScheme` satisfies all six constant-expressive **LK** rules under both `.st` and
`.ts` for every atom type `P`. -/
theorem hasConstLKRules_strongKleeneScheme {kind : ThreeValuedConsequence}
    (hk : kind = .st ∨ kind = .ts) (P : Type u) :
    HasConstLKRules kind P strongKleeneScheme := by
  intro Γ Δ φ ψ
  rcases hk with rfl | rfl
  · exact strongKleene_lk_of_pred (· = .top) KleeneThreeChain.IsDesignated
      (fun x ↦ by cases x <;> decide) (fun x ↦ by cases x <;> decide)
      (fun x y ↦ by cases x <;> cases y <;> decide)
      (fun x y ↦ by cases x <;> cases y <;> decide)
      (fun x y ↦ by cases x <;> cases y <;> decide)
      (fun x y ↦ by cases x <;> cases y <;> decide) Γ Δ φ ψ
  · exact strongKleene_lk_of_pred KleeneThreeChain.IsDesignated (· = .top)
      (fun x ↦ by cases x <;> decide) (fun x ↦ by cases x <;> decide)
      (fun x y ↦ by cases x <;> cases y <;> decide)
      (fun x y ↦ by cases x <;> cases y <;> decide)
      (fun x y ↦ by cases x <;> cases y <;> decide)
      (fun x y ↦ by cases x <;> cases y <;> decide) Γ Δ φ ψ

private def noAtoms : ConstPropositionalFormula P → Prop
  | .atom _ => False
  | .const _ => True
  | .neg φ => noAtoms φ
  | .conj φ ψ | .disj φ ψ => noAtoms φ ∧ noAtoms ψ

private lemma evalConstScheme_noAtoms (X : ThreeValuedScheme) (v : P → KleeneThreeChain)
    {φ : ConstPropositionalFormula P} (h : noAtoms φ) :
    evalConstScheme X v φ = evalConstScheme X (fun _ ↦ .bot) φ := by
  induction φ with
  | atom _ => exact False.elim h
  | const _ => rfl
  | neg _ ih => simp [evalConstScheme_neg, ih h]
  | conj _ _ ih1 ih2 => simp [evalConstScheme_conj, ih1 h.1, ih2 h.2]
  | disj _ _ ih1 ih2 => simp [evalConstScheme_disj, ih1 h.1, ih2 h.2]

private lemma constSchemeEntails_st_empty_singleton {X : ThreeValuedScheme}
    {φ : ConstPropositionalFormula P} (hφ : noAtoms φ) :
    constSchemeEntails .st X ∅ (insert φ ∅) ↔
      (evalConstScheme X (fun _ ↦ .bot) φ).IsDesignated := by
  rw [constSchemeEntails_st_iff]; constructor
  · intro h; obtain ⟨ψ, hψ, hdes⟩ := h (fun _ ↦ .bot) (fun _ hm ↦ False.elim hm)
    rcases Set.mem_insert_iff.mp hψ with rfl | hm
    · exact hdes
    · exact False.elim hm
  · intro hdes v _; exact ⟨φ, Set.mem_insert _ _, (evalConstScheme_noAtoms X v hφ).symm ▸ hdes⟩

private lemma constSchemeEntails_st_singleton_empty {X : ThreeValuedScheme}
    {φ : ConstPropositionalFormula P} (hφ : noAtoms φ) :
    constSchemeEntails .st X (insert φ ∅) ∅ ↔ evalConstScheme X (fun _ ↦ .bot) φ ≠ .top := by
  rw [constSchemeEntails_st_iff]; constructor
  · intro h htop
    obtain ⟨_, hmem, _⟩ := h (fun _ ↦ .bot) fun χ hχ ↦ by
      rcases Set.mem_insert_iff.mp hχ with rfl | hm
      · exact htop
      · exact False.elim hm
    exact hmem
  · intro hnt v hv
    exact absurd ((evalConstScheme_noAtoms X v hφ) ▸ hv φ (Set.mem_insert _ _)) hnt

private lemma constSchemeEntails_ts_empty_singleton {X : ThreeValuedScheme}
    {φ : ConstPropositionalFormula P} (hφ : noAtoms φ) :
    constSchemeEntails .ts X ∅ (insert φ ∅) ↔ evalConstScheme X (fun _ ↦ .bot) φ = .top := by
  rw [constSchemeEntails_ts_iff]; constructor
  · intro h; obtain ⟨ψ, hψ, htop⟩ := h (fun _ ↦ .bot) (fun _ hm ↦ False.elim hm)
    rcases Set.mem_insert_iff.mp hψ with rfl | hm
    · exact htop
    · exact False.elim hm
  · intro htop v _; exact ⟨φ, Set.mem_insert _ _, (evalConstScheme_noAtoms X v hφ).symm ▸ htop⟩

private lemma constSchemeEntails_ts_singleton_empty {X : ThreeValuedScheme}
    {φ : ConstPropositionalFormula P} (hφ : noAtoms φ) :
    constSchemeEntails .ts X (insert φ ∅) ∅ ↔
      ¬(evalConstScheme X (fun _ ↦ .bot) φ).IsDesignated := by
  rw [constSchemeEntails_ts_iff]; constructor
  · intro h hdes
    obtain ⟨_, hmem, _⟩ := h (fun _ ↦ .bot) fun χ hχ ↦ by
      rcases Set.mem_insert_iff.mp hχ with rfl | hm
      · exact hdes
      · exact False.elim hm
    exact hmem
  · intro hnd v hv
    exact absurd ((evalConstScheme_noAtoms X v hφ) ▸ hv φ (Set.mem_insert _ _)) hnd

private lemma neg_eq_inv_of_st {y x : KleeneThreeChain}
    (h2 : y.IsDesignated ↔ x ≠ .top) (h1 : y ≠ .top ↔ x.IsDesignated) :
    y = KleeneThreeChain.inv x := by
  cases y <;> cases x <;> exact (by revert h1 h2; decide)

private lemma neg_eq_inv_of_ts {y x : KleeneThreeChain}
    (h2 : y = .top ↔ ¬x.IsDesignated) (h1 : ¬y.IsDesignated ↔ x = .top) :
    y = KleeneThreeChain.inv x := by
  cases y <;> cases x <;> exact (by revert h1 h2; decide)

/-- Under `.st` or `.ts`, any scheme obeying constant-expressive negation **LK** rules uses Strong
Kleene negation `KleeneThreeChain.inv`. -/
theorem negOp_eq_inv_of_hasConstNegLKRules {kind : ThreeValuedConsequence}
    (hk : kind = .st ∨ kind = .ts) {X : ThreeValuedScheme}
    (hneg : HasConstNegLKRules kind P X) : X.negOp = KleeneThreeChain.inv := by
  funext x
  have hLK := hneg ∅ ∅ (.const x)
  rcases hk with rfl | rfl
  · have h2 := hLK.2
    have h1 := hLK.1
    rw [constSchemeEntails_st_empty_singleton (φ := .neg (.const x)) trivial,
      constSchemeEntails_st_singleton_empty (φ := .const x) trivial] at h2
    rw [constSchemeEntails_st_singleton_empty (φ := .neg (.const x)) trivial,
      constSchemeEntails_st_empty_singleton (φ := .const x) trivial] at h1
    exact neg_eq_inv_of_st h2 h1
  · have h2 := hLK.2
    have h1 := hLK.1
    rw [constSchemeEntails_ts_empty_singleton (φ := .neg (.const x)) trivial,
      constSchemeEntails_ts_singleton_empty (φ := .const x) trivial] at h2
    rw [constSchemeEntails_ts_singleton_empty (φ := .neg (.const x)) trivial,
      constSchemeEntails_ts_empty_singleton (φ := .const x) trivial] at h1
    exact neg_eq_inv_of_ts h2 h1

private lemma constSchemeEntails_pair_empty_iff (P : Type u) {kind : ThreeValuedConsequence}
    (hk : kind = .st ∨ kind = .ts) (X : ThreeValuedScheme) (x y : KleeneThreeChain) :
    constSchemeEntails (P := P) kind X (insert (.const x) (insert (.const y) ∅)) ∅ ↔
      match kind with
      | .st => ¬(x = .top ∧ y = .top)
      | .ts => ¬(x.IsDesignated ∧ y.IsDesignated)
      | _ => True := by
  rcases hk with rfl | rfl
  · rw [constSchemeEntails_st_iff]; constructor
    · intro hp ⟨hx, hy⟩
      obtain ⟨_, hm, _⟩ := hp (fun _ ↦ .bot) fun χ hχ ↦ by
        rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
        · exact hx
        · rcases Set.mem_insert_iff.mp hχ' with rfl | hm
          · exact hy
          · exact False.elim hm
      exact hm
    · intro hn v hv
      exact absurd ⟨hv (.const x) (Set.mem_insert _ _),
        hv (.const y) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ hn
  · rw [constSchemeEntails_ts_iff]; constructor
    · intro hp ⟨hx, hy⟩
      obtain ⟨_, hm, _⟩ := hp (fun _ ↦ .bot) fun χ hχ ↦ by
        rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
        · exact hx
        · rcases Set.mem_insert_iff.mp hχ' with rfl | hm
          · exact hy
          · exact False.elim hm
      exact hm
    · intro hn v hv
      exact absurd ⟨hv (.const x) (Set.mem_insert _ _),
        hv (.const y) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩ hn

private lemma conj_eq_inf_of_st {z x y : KleeneThreeChain}
    (h2 : z.IsDesignated ↔ x.IsDesignated ∧ y.IsDesignated)
    (h1 : z ≠ .top ↔ ¬(x = .top ∧ y = .top)) : z = x ⊓ y := by
  cases z <;> cases x <;> cases y <;> exact (by revert h1 h2; decide)

private lemma conj_eq_inf_of_ts {z x y : KleeneThreeChain}
    (h2 : z = .top ↔ x = .top ∧ y = .top)
    (h1 : ¬z.IsDesignated ↔ ¬(x.IsDesignated ∧ y.IsDesignated)) : z = x ⊓ y := by
  cases z <;> cases x <;> cases y <;> exact (by revert h1 h2; decide)

/-- Under `.st` or `.ts`, any scheme obeying constant-expressive conjunction **LK** rules uses
Strong Kleene conjunction `(· ⊓ ·)`. -/
theorem conjOp_eq_inf_of_hasConstConjLKRules {kind : ThreeValuedConsequence}
    (hk : kind = .st ∨ kind = .ts) {X : ThreeValuedScheme}
    (hconj : HasConstConjLKRules kind P X) : X.conjOp = (· ⊓ ·) := by
  funext x y
  have hLK := hconj ∅ ∅ (.const x) (.const y)
  have hφ : noAtoms (.conj (.const x) (.const y) : ConstPropositionalFormula P) :=
    ⟨trivial, trivial⟩
  rcases hk with rfl | rfl
  · have h2 := hLK.2
    have h1 := hLK.1
    rw [constSchemeEntails_st_empty_singleton hφ,
      constSchemeEntails_st_empty_singleton (φ := .const x) trivial,
      constSchemeEntails_st_empty_singleton (φ := .const y) trivial] at h2
    rw [constSchemeEntails_st_singleton_empty hφ,
      constSchemeEntails_pair_empty_iff P (Or.inl rfl)] at h1
    exact conj_eq_inf_of_st h2 h1
  · have h2 := hLK.2
    have h1 := hLK.1
    rw [constSchemeEntails_ts_empty_singleton hφ,
      constSchemeEntails_ts_empty_singleton (φ := .const x) trivial,
      constSchemeEntails_ts_empty_singleton (φ := .const y) trivial] at h2
    rw [constSchemeEntails_ts_singleton_empty hφ,
      constSchemeEntails_pair_empty_iff P (Or.inr rfl)] at h1
    exact conj_eq_inf_of_ts h2 h1

private lemma constSchemeEntails_empty_pair_iff (P : Type u) {kind : ThreeValuedConsequence}
    (hk : kind = .st ∨ kind = .ts) (X : ThreeValuedScheme) (x y : KleeneThreeChain) :
    constSchemeEntails (P := P) kind X ∅ (insert (.const x) (insert (.const y) ∅)) ↔
      match kind with
      | .st => x.IsDesignated ∨ y.IsDesignated
      | .ts => x = .top ∨ y = .top
      | _ => True := by
  rcases hk with rfl | rfl
  · rw [constSchemeEntails_st_iff]; constructor
    · intro hp
      obtain ⟨ψ, hψ, hdes⟩ := hp (fun _ ↦ .bot) fun _ hm ↦ False.elim hm
      rcases Set.mem_insert_iff.mp hψ with rfl | hψ'
      · exact Or.inl hdes
      · rcases Set.mem_insert_iff.mp hψ' with rfl | hm
        · exact Or.inr hdes
        · exact False.elim hm
    · intro hd v _
      exact hd.elim (fun hx ↦ ⟨.const x, Set.mem_insert _ _, hx⟩)
        (fun hy ↦ ⟨.const y, Set.mem_insert_of_mem _ (Set.mem_insert _ _), hy⟩)
  · rw [constSchemeEntails_ts_iff]; constructor
    · intro hp
      obtain ⟨ψ, hψ, htop⟩ := hp (fun _ ↦ .bot) fun _ hm ↦ False.elim hm
      rcases Set.mem_insert_iff.mp hψ with rfl | hψ'
      · exact Or.inl htop
      · rcases Set.mem_insert_iff.mp hψ' with rfl | hm
        · exact Or.inr htop
        · exact False.elim hm
    · intro hd v _
      exact hd.elim (fun hx ↦ ⟨.const x, Set.mem_insert _ _, hx⟩)
        (fun hy ↦ ⟨.const y, Set.mem_insert_of_mem _ (Set.mem_insert _ _), hy⟩)

private lemma disj_eq_sup_of_st {z x y : KleeneThreeChain}
    (h2 : z.IsDesignated ↔ x.IsDesignated ∨ y.IsDesignated)
    (h1 : z ≠ .top ↔ x ≠ .top ∧ y ≠ .top) : z = x ⊔ y := by
  cases z <;> cases x <;> cases y <;> exact (by revert h1 h2; decide)

private lemma disj_eq_sup_of_ts {z x y : KleeneThreeChain}
    (h2 : z = .top ↔ x = .top ∨ y = .top)
    (h1 : ¬z.IsDesignated ↔ ¬x.IsDesignated ∧ ¬y.IsDesignated) : z = x ⊔ y := by
  cases z <;> cases x <;> cases y <;> exact (by revert h1 h2; decide)

/-- Under `.st` or `.ts`, any scheme obeying constant-expressive disjunction **LK** rules uses
Strong Kleene disjunction `(· ⊔ ·)`. -/
theorem disjOp_eq_sup_of_hasConstDisjLKRules {kind : ThreeValuedConsequence}
    (hk : kind = .st ∨ kind = .ts) {X : ThreeValuedScheme}
    (hdisj : HasConstDisjLKRules kind P X) : X.disjOp = (· ⊔ ·) := by
  funext x y
  have hLK := hdisj ∅ ∅ (.const x) (.const y)
  have hφ : noAtoms (.disj (.const x) (.const y) : ConstPropositionalFormula P) :=
    ⟨trivial, trivial⟩
  rcases hk with rfl | rfl
  · have h2 := hLK.2
    have h1 := hLK.1
    rw [constSchemeEntails_st_empty_singleton hφ,
      constSchemeEntails_empty_pair_iff P (Or.inl rfl)] at h2
    rw [constSchemeEntails_st_singleton_empty hφ,
      constSchemeEntails_st_singleton_empty (φ := .const x) trivial,
      constSchemeEntails_st_singleton_empty (φ := .const y) trivial] at h1
    exact disj_eq_sup_of_st h2 h1
  · have h2 := hLK.2
    have h1 := hLK.1
    rw [constSchemeEntails_ts_empty_singleton hφ,
      constSchemeEntails_empty_pair_iff P (Or.inr rfl)] at h2
    rw [constSchemeEntails_ts_singleton_empty hφ,
      constSchemeEntails_ts_singleton_empty (φ := .const x) trivial,
      constSchemeEntails_ts_singleton_empty (φ := .const y) trivial] at h1
    exact disj_eq_sup_of_ts h2 h1

/-- Under either `.st` or `.ts`, `strongKleeneScheme` is the UNIQUE scheme satisfying all six
constant-expressive **LK** rules (for any atom type `P`, even `Empty`). -/
theorem eq_strongKleeneScheme_of_hasConstLKRules {kind : ThreeValuedConsequence}
    (hk : kind = .st ∨ kind = .ts) {P : Type u} {X : ThreeValuedScheme}
    (hX : HasConstLKRules kind P X) : X = strongKleeneScheme :=
  ThreeValuedScheme.ext
    (negOp_eq_inv_of_hasConstNegLKRules hk hX.neg)
    (conjOp_eq_inf_of_hasConstConjLKRules hk hX.conj)
    (disjOp_eq_sup_of_hasConstDisjLKRules hk hX.disj)

/-- Exact characterization of constant-expressive **LK** regularity under `.st` or `.ts`:
a scheme satisfies `HasConstLKRules` if and only if it equals `strongKleeneScheme`. -/
theorem hasConstLKRules_iff_eq_strongKleeneScheme {kind : ThreeValuedConsequence}
    (hk : kind = .st ∨ kind = .ts) (P : Type u) (X : ThreeValuedScheme) :
    HasConstLKRules kind P X ↔ X = strongKleeneScheme :=
  ⟨eq_strongKleeneScheme_of_hasConstLKRules hk,
   fun h ↦ h ▸ hasConstLKRules_strongKleeneScheme hk P⟩

/-- Under either `.st` or `.ts`, the cardinality of the set of constant-expressive **LK**-regular
schemes is `1` (sharply contrasting with the 528 classical schemes in the constant-free
language under `.st`). -/
theorem natCard_hasConstLKRules_eq_one {kind : ThreeValuedConsequence}
    (hk : kind = .st ∨ kind = .ts) (P : Type u) :
    Nat.card {X : ThreeValuedScheme | HasConstLKRules kind P X} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b ↦ ?_⟩, ⟨⟨strongKleeneScheme, hasConstLKRules_strongKleeneScheme hk P⟩⟩⟩
  ext1
  rw [(hasConstLKRules_iff_eq_strongKleeneScheme hk P a.1).mp a.2,
    (hasConstLKRules_iff_eq_strongKleeneScheme hk P b.1).mp b.2]

/-- Weak Kleene fails constant-expressive **LK** regularity under `.st` and `.ts` for every atom
type `P`. -/
theorem not_hasConstLKRules_weakKleeneScheme {kind : ThreeValuedConsequence}
    (hk : kind = .st ∨ kind = .ts) (P : Type u) :
    ¬HasConstLKRules kind P weakKleeneScheme := by
  intro h
  have heq := eq_strongKleeneScheme_of_hasConstLKRules hk h
  have hval := congrArg (fun X ↦ X.conjOp .bot .mid) heq
  simp only [weakKleeneScheme_conjOp, strongKleeneScheme_conjOp, weakKleeneConj_mid_right] at hval
  cases hval

/-- Even on `strongKleeneScheme`, mixed consequence `st` fails transitivity (Cut) once truth
constants are present: `∅ ⊨^{st} {.const .mid}` and `{.const .mid} ⊨^{st} ∅` hold, yet
`∅ ⊨^{st} ∅` fails. -/
theorem not_constSchemeEntails_st_trans_strongKleeneScheme (P : Type u) :
    constSchemeEntails .st strongKleeneScheme
        (∅ : Set (ConstPropositionalFormula P)) {.const .mid} ∧
      constSchemeEntails .st strongKleeneScheme
        {.const .mid} (∅ : Set (ConstPropositionalFormula P)) ∧
      ¬constSchemeEntails .st strongKleeneScheme
        (∅ : Set (ConstPropositionalFormula P)) ∅ := by
  simp only [constSchemeEntails_st_iff]
  refine ⟨fun _ _ ↦ ⟨.const .mid, Set.mem_singleton _, KleeneThreeChain.isDesignated_mid⟩, ?_, ?_⟩
  · intro _ hv; cases hv (.const .mid) (Set.mem_singleton _)
  · intro h
    obtain ⟨_, hm, _⟩ := h (fun _ ↦ .bot) fun _ hm ↦ False.elim hm
    exact hm

/-! #### `ssInterTt` Atomic Overlap and Negation Failure -/

/-- Under `constSchemeEntails .ssInterTt X`, atomic overlap holds on all atomic sequents for
every scheme `X`. -/
theorem constSchemeEntails_ssInterTt_atomicOverlap (X : ThreeValuedScheme)
    {Γ Δ : Set (ConstPropositionalFormula P)}
    (hΓ : ∀ φ ∈ Γ, φ.IsAtomic) (hΔ : ∀ ψ ∈ Δ, ψ.IsAtomic) :
    constSchemeEntails .ssInterTt X Γ Δ ↔ (Γ ∩ Δ).Nonempty := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφΓ, hφΔ⟩ v ↦
    ⟨fun hv ↦ ⟨φ, hφΔ, hv φ hφΓ⟩, fun hv ↦ ⟨φ, hφΔ, hv φ hφΓ⟩⟩⟩
  let v : P → KleeneThreeChain := fun p ↦ if .atom p ∈ Γ then .top else .bot
  obtain ⟨ψ, hψΔ, htop⟩ := ((constSchemeEntails_ssInterTt_iff X Γ Δ).mp h v).1 fun φ hφ ↦ by
    obtain ⟨p, rfl⟩ := hΓ φ hφ; simp [v, hφ]
  obtain ⟨q, rfl⟩ := hΔ ψ hψΔ
  refine ⟨.atom q, ?_, hψΔ⟩
  by_contra hnq
  simp [v, hnq] at htop

private lemma ssInterTt_const_empty_singleton (P : Type u)
    {X : ThreeValuedScheme} {c : KleeneThreeChain} :
    constSchemeEntails (P := P) .ssInterTt X ∅ {.const c} ↔ c = .top := by
  rw [constSchemeEntails_ssInterTt_iff]; constructor
  · intro h; obtain ⟨ψ, hψ, htop⟩ := (h (fun _ ↦ .bot)).1 fun _ hm ↦ False.elim hm
    rcases Set.mem_singleton_iff.mp hψ with rfl; exact htop
  · intro hc v; subst hc
    exact ⟨fun _ ↦ ⟨.const .top, Set.mem_singleton _, rfl⟩,
      fun _ ↦ ⟨.const .top, Set.mem_singleton _, KleeneThreeChain.isDesignated_top⟩⟩

private lemma ssInterTt_const_singleton_empty (P : Type u)
    {X : ThreeValuedScheme} {c : KleeneThreeChain} :
    constSchemeEntails (P := P) .ssInterTt X {.const c} ∅ ↔ c = .bot := by
  rw [constSchemeEntails_ssInterTt_iff]; constructor
  · intro h
    cases hc : c with
    | bot => rfl
    | mid =>
      obtain ⟨_, hm, _⟩ := (h (fun _ ↦ .bot)).2 fun χ hχ ↦
        (Set.mem_singleton_iff.mp hχ) ▸ (hc ▸ KleeneThreeChain.isDesignated_mid)
      exact False.elim hm
    | top =>
      obtain ⟨_, hm, _⟩ := (h (fun _ ↦ .bot)).1 fun χ hχ ↦ (Set.mem_singleton_iff.mp hχ) ▸ hc
      exact False.elim hm
  · intro hc v; subst hc
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · cases hv (.const .bot) (Set.mem_singleton _)
    · exact absurd (hv (.const .bot) (Set.mem_singleton _)) KleeneThreeChain.not_isDesignated_bot

private lemma insert_empty_eq_singleton {α : Type*} (a : α) : insert a (∅ : Set α) = {a} := by
  ext x; simp

/-- Every valuation scheme fails constant-expressive negation **LK** rules under `ss ∩ tt`. -/
theorem not_hasConstNegLKRules_ssInterTt (P : Type u) (X : ThreeValuedScheme) :
    ¬HasConstNegLKRules .ssInterTt P X := by
  intro h
  have h0 := h ∅ ∅ (.const .mid)
  rw [insert_empty_eq_singleton, insert_empty_eq_singleton] at h0
  cases hmid : X.negOp .mid with
  | bot =>
    have hL : constSchemeEntails (P := P) .ssInterTt X {.neg (.const .mid)} ∅ := by
      rw [constSchemeEntails_ssInterTt_iff]; intro v
      exact ⟨fun hv ↦ by
          have h1 := hv (.neg (.const .mid)) (Set.mem_singleton _)
          simp [hmid] at h1,
        fun hv ↦ by
          have h1 := hv (.neg (.const .mid)) (Set.mem_singleton _)
          simp only [evalConstScheme_neg, evalConstScheme_const, hmid] at h1
          exact absurd h1 KleeneThreeChain.not_isDesignated_bot⟩
    have hR := h0.1.mp hL
    rw [ssInterTt_const_empty_singleton P] at hR; cases hR
  | top =>
    have hL : constSchemeEntails (P := P) .ssInterTt X ∅ {.neg (.const .mid)} := by
      rw [constSchemeEntails_ssInterTt_iff]; intro v
      exact ⟨fun _ ↦ ⟨.neg (.const .mid), Set.mem_singleton _, by simp [hmid]⟩,
        fun _ ↦ ⟨.neg (.const .mid), Set.mem_singleton _, by simp [hmid]⟩⟩
    have hR := h0.2.mp hL
    rw [ssInterTt_const_singleton_empty P] at hR; cases hR
  | mid =>
    have h1 := (h ∅ {.const .mid} (.const .mid)).1
    rw [insert_empty_eq_singleton, Set.insert_eq_of_mem (Set.mem_singleton _)] at h1
    have hL : constSchemeEntails (P := P) .ssInterTt X {.neg (.const .mid)} {.const .mid} := by
      rw [constSchemeEntails_ssInterTt_iff]; intro v
      exact ⟨fun hv ↦ by
          have h2 := hv (.neg (.const .mid)) (Set.mem_singleton _)
          simp [hmid] at h2,
        fun _ ↦ ⟨.const .mid, Set.mem_singleton _, KleeneThreeChain.isDesignated_mid⟩⟩
    have hR := h1.mp hL
    rw [ssInterTt_const_empty_singleton P] at hR; cases hR

private lemma fin1_image_empty {α : Type*} (F : Fin 1 → α) {s : Finset (Fin 1)}
    (hs : (0 : Fin 1) ∉ s) : F '' (s : Set (Fin 1)) = ∅ := by
  ext x; simp only [Set.mem_image, Finset.mem_coe, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro i hi; rw [Fin.fin_one_eq_zero i] at hi; exact absurd hi hs

private lemma fin1_image_mem {α : Type*} (F : Fin 1 → α) {s : Finset (Fin 1)}
    (hs : (0 : Fin 1) ∈ s) : F '' (s : Set (Fin 1)) = {F 0} := by
  ext x; simp only [Set.mem_image, Finset.mem_coe, Set.mem_singleton_iff]
  exact ⟨fun ⟨i, _, e⟩ ↦ by rw [Fin.fin_one_eq_zero i] at e; exact e.symm,
    fun e ↦ ⟨0, hs, e.symm⟩⟩

/-- Even under arbitrary premise/conclusion rule sets `(Bp, Bc)`, no Boolean-normal unary operator
is Gentzen-regular under `constSchemeEntails .ssInterTt`. -/
theorem not_constNegGentzenRegular_of_isBooleanNormal {X : ThreeValuedScheme}
    (hbn : KleeneThreeChain.IsBooleanNormalUnary X.negOp (!·)) :
    ¬∃ Bp Bc : Set (Finset (Fin 1) × Finset (Fin 1)),
      ∀ (Γ Δ : Set (ConstPropositionalFormula P))
        (F : Fin 1 → ConstPropositionalFormula P),
        (constSchemeEntails .ssInterTt X (insert (.neg (F 0)) Γ) Δ ↔
          ∀ p ∈ Bp, constSchemeEntails .ssInterTt X
            (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ)) ∧
        (constSchemeEntails .ssInterTt X Γ (insert (.neg (F 0)) Δ) ↔
          ∀ p ∈ Bc, constSchemeEntails .ssInterTt X
            (Γ ∪ F '' (p.1 : Set _)) ((F '' (p.2 : Set _)) ∪ Δ)) := by
  have hbn_pair := (KleeneThreeChain.isBooleanNormalUnary_iff X.negOp (!·)).mp hbn
  have hn_top : X.negOp .top = .bot := by simpa using hbn_pair true
  have hn_bot : X.negOp .bot = .top := by simpa using hbn_pair false
  rintro ⟨Bp, Bc, hr⟩
  have hBp_mem2 : ∀ p ∈ Bp, (0 : Fin 1) ∈ p.2 := fun p hp ↦ by
    by_contra h02
    have hL : constSchemeEntails (P := P) .ssInterTt X (insert (.neg (.const .top)) ∅) ∅ := by
      rw [constSchemeEntails_ssInterTt_iff]; intro v
      exact ⟨fun hv ↦ by
          have h := hv (.neg (.const .top)) (Set.mem_insert _ _)
          simp [hn_top] at h,
        fun hv ↦ absurd (by simpa [hn_top] using hv (.neg (.const .top)) (Set.mem_insert _ _))
          KleeneThreeChain.not_isDesignated_bot⟩
    have hR := ((hr ∅ ∅ (fun _ ↦ .const .top)).1.mp hL) p hp
    rw [Set.empty_union, Set.union_empty, fin1_image_empty _ h02] at hR
    by_cases h01 : (0 : Fin 1) ∈ p.1
    · rw [fin1_image_mem _ h01, ssInterTt_const_singleton_empty P] at hR; cases hR
    · rw [fin1_image_empty _ h01, constSchemeEntails_ssInterTt_iff] at hR
      obtain ⟨_, hm, _⟩ := (hR (fun _ ↦ .bot)).1 fun _ hm ↦ False.elim hm; exact hm
  have hex_p0 : ∃ p₀ ∈ Bp, (0 : Fin 1) ∉ p₀.1 ∧ (0 : Fin 1) ∈ p₀.2 := by
    have hnL : ¬constSchemeEntails (P := P) .ssInterTt X (insert (.neg (.const .bot)) ∅) ∅ := by
      intro h
      obtain ⟨_, hm, _⟩ := ((constSchemeEntails_ssInterTt_iff _ _ _).mp h (fun _ ↦ .bot)).1
        fun χ hχ ↦ by
          rcases Set.mem_insert_iff.mp hχ with rfl | hm
          · simp [hn_bot]
          · exact False.elim hm
      exact hm
    have hnR : ¬∀ p ∈ Bp, constSchemeEntails (P := P) .ssInterTt X
        (∅ ∪ (fun _ : Fin 1 ↦ .const .bot) '' (p.1 : Set (Fin 1)))
        (((fun _ : Fin 1 ↦ .const .bot) '' (p.2 : Set (Fin 1))) ∪ ∅) :=
      fun hall ↦ hnL ((hr ∅ ∅ (fun _ ↦ .const .bot)).1.mpr hall)
    push Not at hnR
    obtain ⟨p₀, hp₀, hf⟩ := hnR
    refine ⟨p₀, hp₀, ?_, hBp_mem2 p₀ hp₀⟩
    intro h01
    rw [Set.empty_union, Set.union_empty, fin1_image_mem _ h01,
      fin1_image_mem _ (hBp_mem2 p₀ hp₀)] at hf
    exact hf fun _ ↦
      ⟨fun hv ↦ ⟨.const .bot, Set.mem_singleton _, hv _ (Set.mem_singleton _)⟩,
       fun hv ↦ ⟨.const .bot, Set.mem_singleton _, hv _ (Set.mem_singleton _)⟩⟩
  obtain ⟨p₀, hp₀, hp01, hp02⟩ := hex_p0
  cases hmid : X.negOp .mid with
  | bot =>
    have hL : constSchemeEntails (P := P) .ssInterTt X (insert (.neg (.const .mid)) ∅) ∅ := by
      rw [constSchemeEntails_ssInterTt_iff]; intro v
      exact ⟨fun hv ↦ by
          have h := hv (.neg (.const .mid)) (Set.mem_insert _ _)
          simp [hmid] at h,
        fun hv ↦ absurd (by simpa [hmid] using hv (.neg (.const .mid)) (Set.mem_insert _ _))
          KleeneThreeChain.not_isDesignated_bot⟩
    have hR := ((hr ∅ ∅ (fun _ ↦ .const .mid)).1.mp hL) p₀ hp₀
    rw [Set.empty_union, Set.union_empty, fin1_image_empty _ hp01, fin1_image_mem _ hp02,
      ssInterTt_const_empty_singleton P] at hR
    cases hR
  | mid =>
    have hL : constSchemeEntails (P := P) .ssInterTt X
        (insert (.neg (.const .mid)) ∅) {.const .mid} := by
      rw [constSchemeEntails_ssInterTt_iff]; intro v
      exact ⟨fun hv ↦ by
          have h := hv (.neg (.const .mid)) (Set.mem_insert _ _)
          simp [hmid] at h,
        fun _ ↦ ⟨.const .mid, Set.mem_singleton _, KleeneThreeChain.isDesignated_mid⟩⟩
    have hR := ((hr ∅ {.const .mid} (fun _ ↦ .const .mid)).1.mp hL) p₀ hp₀
    rw [Set.empty_union, fin1_image_empty _ hp01, fin1_image_mem _ hp02] at hR
    have heq : ({.const .mid} : Set (ConstPropositionalFormula P)) ∪ {.const .mid} =
        {.const .mid} := Set.union_self _
    rw [heq, ssInterTt_const_empty_singleton P] at hR; cases hR
  | top =>
    have hBc_mem1 : ∀ q ∈ Bc, (0 : Fin 1) ∈ q.1 := fun q hq ↦ by
      by_contra h01
      have hL : constSchemeEntails (P := P) .ssInterTt X ∅ (insert (.neg (.const .bot)) ∅) := by
        rw [constSchemeEntails_ssInterTt_iff]; intro v
        exact ⟨fun _ ↦ ⟨.neg (.const .bot), Set.mem_insert _ _, by simp [hn_bot]⟩,
          fun _ ↦ ⟨.neg (.const .bot), Set.mem_insert _ _, by simp [hn_bot]⟩⟩
      have hR := ((hr ∅ ∅ (fun _ ↦ .const .bot)).2.mp hL) q hq
      rw [Set.empty_union, Set.union_empty, fin1_image_empty _ h01] at hR
      by_cases h02 : (0 : Fin 1) ∈ q.2
      · rw [fin1_image_mem _ h02, ssInterTt_const_empty_singleton P] at hR; cases hR
      · rw [fin1_image_empty _ h02, constSchemeEntails_ssInterTt_iff] at hR
        obtain ⟨_, hm, _⟩ := (hR (fun _ ↦ .bot)).1 fun _ hm ↦ False.elim hm; exact hm
    have hex_q0 : ∃ q₀ ∈ Bc, (0 : Fin 1) ∈ q₀.1 ∧ (0 : Fin 1) ∉ q₀.2 := by
      have hnL :
          ¬constSchemeEntails (P := P) .ssInterTt X ∅ (insert (.neg (.const .top)) ∅) := by
        intro h
        obtain ⟨ψ, hψ, htop⟩ := ((constSchemeEntails_ssInterTt_iff _ _ _).mp h (fun _ ↦ .bot)).1
          fun _ hm ↦ False.elim hm
        rcases Set.mem_insert_iff.mp hψ with rfl | hm
        · simp [hn_top] at htop
        · exact False.elim hm
      have hnR : ¬∀ q ∈ Bc, constSchemeEntails (P := P) .ssInterTt X
          (∅ ∪ (fun _ : Fin 1 ↦ .const .top) '' (q.1 : Set (Fin 1)))
          (((fun _ : Fin 1 ↦ .const .top) '' (q.2 : Set (Fin 1))) ∪ ∅) :=
        fun hall ↦ hnL ((hr ∅ ∅ (fun _ ↦ .const .top)).2.mpr hall)
      push Not at hnR
      obtain ⟨q₀, hq₀, hf⟩ := hnR
      refine ⟨q₀, hq₀, hBc_mem1 q₀ hq₀, ?_⟩
      intro h02
      rw [Set.empty_union, Set.union_empty, fin1_image_mem _ (hBc_mem1 q₀ hq₀),
        fin1_image_mem _ h02] at hf
      exact hf fun _ ↦
        ⟨fun hv ↦ ⟨.const .top, Set.mem_singleton _, hv _ (Set.mem_singleton _)⟩,
         fun hv ↦ ⟨.const .top, Set.mem_singleton _, hv _ (Set.mem_singleton _)⟩⟩
    obtain ⟨q₀, hq₀, hq01, hq02⟩ := hex_q0
    have hL : constSchemeEntails (P := P) .ssInterTt X ∅ (insert (.neg (.const .mid)) ∅) := by
      rw [constSchemeEntails_ssInterTt_iff]; intro v
      exact ⟨fun _ ↦ ⟨.neg (.const .mid), Set.mem_insert _ _, by simp [hmid]⟩,
        fun _ ↦ ⟨.neg (.const .mid), Set.mem_insert _ _, by simp [hmid]⟩⟩
    have hR := ((hr ∅ ∅ (fun _ ↦ .const .mid)).2.mp hL) q₀ hq₀
    rw [Set.empty_union, Set.union_empty, fin1_image_mem _ hq01, fin1_image_empty _ hq02,
      ssInterTt_const_singleton_empty P] at hR
    cases hR

end ConstantExpressiveLK

end Papers.arxiv_2312_16035
