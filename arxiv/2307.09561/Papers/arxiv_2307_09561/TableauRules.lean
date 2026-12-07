module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ineke van der Berg, Andrea De Domenico,
   Giuseppe Greco, Krishna B. Manoorkar, Alessandra Palmigiano, Mattia Panettiere,
   "Non-distributive description logic", arXiv:2307.09561 (v3), https://arxiv.org/abs/2307.09561v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09561.SyntaxSemantics
import Mathlib.Data.Finset.Card

/-!
# Tableaux Calculus for $\mathrm{LE}$-$\mathcal{ALC}$ ABox Consistency: Rules and Saturation

Object and feature individual terms, clashes, the 18 non-branching tableau expansion rules,
saturation, and saturation-closure lemmas for $\mathrm{LE}$-$\mathcal{ALC}$ ABox consistency.

## Main declarations

- `NonClassObj`, `TableauObj`, `TableauObj.orig`, `TableauObj.classObj`, `TableauObj.diaBlack`,
  `TableauObj.dia`, `TableauObj.dia_classObj`: object names generated during tableau expansion,
  satisfying $\Diamond_{R_\Diamond} a_C = a_{\langle R_\Diamond \rangle C}$.
- `NonClassFeat`, `TableauFeat`, `TableauFeat.orig`, `TableauFeat.classFeat`,
  `TableauFeat.boxBlack`, `TableauFeat.box`, `TableauFeat.box_classFeat`: feature names generated
  during tableau expansion, satisfying $\Box_{R_\Box} x_C = x_{[R_\Box] C}$.
- `TableauABox`, `embedABox`, `HasClash`, `TableauRuleApplies`, `TableauStep`,
  `TableauExpansion`, `IsSaturated`, `IsCompleteTableau`: tableau states, clashes, single-step
  and multi-step expansions, and saturation.

## Source correspondence

- `samplepaper.tex` (`arXiv:2307.09561v3`), Section 4 (lines 353–548).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09561

open Order NonClassical

section TableauIndividuals

/-- Object individual names strictly outside the classifying-object family `a_C`, formed from
initial object names `OBJ` via `♦_{rBox}` and `◇_{rDia}` (without `◇_{rDia} a_C`, which is
identified with `a_{⟨rDia⟩ C}`). -/
inductive NonClassObj (OBJ RBox RDia ConceptName : Type*) : Type _
  | orig : OBJ → NonClassObj OBJ RBox RDia ConceptName
  | diaBlackClass : RBox → LEConcept RBox RDia ConceptName →
      NonClassObj OBJ RBox RDia ConceptName
  | diaBlack : RBox → NonClassObj OBJ RBox RDia ConceptName →
      NonClassObj OBJ RBox RDia ConceptName
  | dia : RDia → NonClassObj OBJ RBox RDia ConceptName →
      NonClassObj OBJ RBox RDia ConceptName
  deriving DecidableEq, Repr

/-- Object constants of the $\mathrm{LE}$-$\mathcal{ALC}$ tableau calculus: classifying objects
`a_C` (`.inl C`) together with `NonClassObj` terms (`.inr b`). -/
abbrev TableauObj (OBJ RBox RDia ConceptName : Type*) : Type _ :=
  LEConcept RBox RDia ConceptName ⊕ NonClassObj OBJ RBox RDia ConceptName

namespace TableauObj

variable {OBJ RBox RDia ConceptName : Type*}

/-- Embed an initial object name `a : OBJ` into `TableauObj`. -/
@[expose] def orig (a : OBJ) : TableauObj OBJ RBox RDia ConceptName := .inr (.orig a)

/-- Classifying object `a_C` associated with an $\mathrm{LE}$-$\mathcal{ALC}$ concept `C`. -/
@[expose] def classObj (C : LEConcept RBox RDia ConceptName) :
    TableauObj OBJ RBox RDia ConceptName := .inl C

/-- Adjoint object constructor `♦_r b` for `r : RBox`. -/
@[expose] def diaBlack (r : RBox) :
    TableauObj OBJ RBox RDia ConceptName → TableauObj OBJ RBox RDia ConceptName
  | .inl C => .inr (.diaBlackClass r C)
  | .inr b => .inr (.diaBlack r b)

/-- Adjoint object constructor `◇_r b` for `r : RDia`, identifying `◇_r a_C` with `a_{⟨r⟩ C}`.
-/
@[expose] def dia (r : RDia) :
    TableauObj OBJ RBox RDia ConceptName → TableauObj OBJ RBox RDia ConceptName
  | .inl C => .inl (.dia r C)
  | .inr b => .inr (.dia r b)

/-- Definitional identification `◇_r a_C = a_{⟨r⟩ C}`. -/
@[simp] theorem dia_classObj (r : RDia) (C : LEConcept RBox RDia ConceptName) :
    (classObj C : TableauObj OBJ RBox RDia ConceptName).dia r = classObj (.dia r C) := rfl

@[simp] theorem orig_inj {a₁ a₂ : OBJ} :
    (orig a₁ : TableauObj OBJ RBox RDia ConceptName) = orig a₂ ↔ a₁ = a₂ := by
  simp [orig]

@[simp] theorem classObj_inj {C₁ C₂ : LEConcept RBox RDia ConceptName} :
    (classObj C₁ : TableauObj OBJ RBox RDia ConceptName) = classObj C₂ ↔ C₁ = C₂ := by
  simp [classObj]

@[simp] theorem diaBlack_inj {r₁ r₂ : RBox} {b₁ b₂ : TableauObj OBJ RBox RDia ConceptName} :
    b₁.diaBlack r₁ = b₂.diaBlack r₂ ↔ r₁ = r₂ ∧ b₁ = b₂ := by
  rcases b₁ with C₁ | b₁ <;> rcases b₂ with C₂ | b₂ <;> simp [diaBlack]

@[simp] theorem dia_inj {r₁ r₂ : RDia} {b₁ b₂ : TableauObj OBJ RBox RDia ConceptName} :
    b₁.dia r₁ = b₂.dia r₂ ↔ r₁ = r₂ ∧ b₁ = b₂ := by
  rcases b₁ with C₁ | b₁ <;> rcases b₂ with C₂ | b₂ <;> simp [dia]

@[simp] theorem orig_ne_classObj (a : OBJ) (C : LEConcept RBox RDia ConceptName) :
    (orig a : TableauObj OBJ RBox RDia ConceptName) ≠ classObj C := by
  rintro ⟨⟩

@[simp] theorem classObj_ne_orig (C : LEConcept RBox RDia ConceptName) (a : OBJ) :
    (classObj C : TableauObj OBJ RBox RDia ConceptName) ≠ orig a := by
  rintro ⟨⟩

@[simp] theorem orig_ne_diaBlack (a : OBJ) (r : RBox)
    (b : TableauObj OBJ RBox RDia ConceptName) : orig a ≠ b.diaBlack r := by
  rcases b with C | b <;> rintro ⟨⟩

@[simp] theorem diaBlack_ne_orig (r : RBox) (b : TableauObj OBJ RBox RDia ConceptName)
    (a : OBJ) : b.diaBlack r ≠ orig a := by
  rcases b with C | b <;> rintro ⟨⟩

@[simp] theorem orig_ne_dia (a : OBJ) (r : RDia)
    (b : TableauObj OBJ RBox RDia ConceptName) : orig a ≠ b.dia r := by
  rcases b with C | b <;> rintro ⟨⟩

@[simp] theorem dia_ne_orig (r : RDia) (b : TableauObj OBJ RBox RDia ConceptName)
    (a : OBJ) : b.dia r ≠ orig a := by
  rcases b with C | b <;> rintro ⟨⟩

@[simp] theorem classObj_ne_diaBlack (C : LEConcept RBox RDia ConceptName) (r : RBox)
    (b : TableauObj OBJ RBox RDia ConceptName) : classObj C ≠ b.diaBlack r := by
  rcases b with C' | b <;> rintro ⟨⟩

@[simp] theorem diaBlack_ne_classObj (r : RBox) (b : TableauObj OBJ RBox RDia ConceptName)
    (C : LEConcept RBox RDia ConceptName) : b.diaBlack r ≠ classObj C := by
  rcases b with C' | b <;> rintro ⟨⟩

@[simp] theorem diaBlack_ne_dia (r₁ : RBox) (b₁ : TableauObj OBJ RBox RDia ConceptName)
    (r₂ : RDia) (b₂ : TableauObj OBJ RBox RDia ConceptName) : b₁.diaBlack r₁ ≠ b₂.dia r₂ := by
  rcases b₁ with C₁ | b₁ <;> rcases b₂ with C₂ | b₂ <;> rintro ⟨⟩

@[simp] theorem dia_ne_diaBlack (r₂ : RDia) (b₂ : TableauObj OBJ RBox RDia ConceptName)
    (r₁ : RBox) (b₁ : TableauObj OBJ RBox RDia ConceptName) : b₂.dia r₂ ≠ b₁.diaBlack r₁ := by
  rcases b₁ with C₁ | b₁ <;> rcases b₂ with C₂ | b₂ <;> rintro ⟨⟩

/-- Extract the underlying concept if `b` is a classifying object `a_C`, or `none` otherwise. -/
@[expose] def asClassObj? :
    TableauObj OBJ RBox RDia ConceptName → Option (LEConcept RBox RDia ConceptName)
  | .inl C => some C
  | .inr _ => none

@[simp] theorem asClassObj?_eq_some_iff (b : TableauObj OBJ RBox RDia ConceptName)
    (C : LEConcept RBox RDia ConceptName) : b.asClassObj? = some C ↔ b = classObj C := by
  rcases b with C' | b <;> simp [asClassObj?, classObj]

/-- Decompose `b` as `◇_r b₀` if possible, or `none` otherwise. -/
@[expose] def unDia? :
    TableauObj OBJ RBox RDia ConceptName →
      Option (RDia × TableauObj OBJ RBox RDia ConceptName)
  | .inl (.dia r C) => some (r, .inl C)
  | .inl _ => none
  | .inr (.dia r b) => some (r, .inr b)
  | .inr _ => none

@[simp] theorem unDia?_eq_some_iff (b b₀ : TableauObj OBJ RBox RDia ConceptName) (r : RDia) :
    b.unDia? = some (r, b₀) ↔ b = b₀.dia r := by
  rcases b with C | b <;> rcases b₀ with C₀ | b₀
  · cases C <;> simp [unDia?, dia]
  · cases C <;> simp [unDia?, dia]
  · cases b <;> simp [unDia?, dia]
  · cases b <;> simp [unDia?, dia]

@[simp] theorem unDia?_orig (a : OBJ) :
    (orig a : TableauObj OBJ RBox RDia ConceptName).unDia? = none := rfl
@[simp] theorem unDia?_classObj_atom (D : ConceptName) :
    (classObj (.atom D) : TableauObj OBJ RBox RDia ConceptName).unDia? = none := rfl
@[simp] theorem unDia?_classObj_and (C₁ C₂ : LEConcept RBox RDia ConceptName) :
    (classObj (C₁.and C₂) : TableauObj OBJ RBox RDia ConceptName).unDia? = none := rfl
@[simp] theorem unDia?_classObj_or (C₁ C₂ : LEConcept RBox RDia ConceptName) :
    (classObj (C₁.or C₂) : TableauObj OBJ RBox RDia ConceptName).unDia? = none := rfl
@[simp] theorem unDia?_classObj_box (r : RBox) (C : LEConcept RBox RDia ConceptName) :
    (classObj (C.box r) : TableauObj OBJ RBox RDia ConceptName).unDia? = none := rfl
@[simp] theorem unDia?_classObj_dia (r : RDia) (C : LEConcept RBox RDia ConceptName) :
    (classObj (C.dia r) : TableauObj OBJ RBox RDia ConceptName).unDia? = some (r, classObj C) := rfl
@[simp] theorem unDia?_diaBlack (r : RBox) (b : TableauObj OBJ RBox RDia ConceptName) :
    (b.diaBlack r).unDia? = none := by cases b <;> rfl
@[simp] theorem unDia?_dia (r : RDia) (b : TableauObj OBJ RBox RDia ConceptName) :
    (b.dia r).unDia? = some (r, b) := by
  cases b with | inl _ => rfl | inr _ => rfl

/-- Decompose `b` as `♦_r b₀` if possible, or `none` otherwise. -/
@[expose] def unDiaBlack? :
    TableauObj OBJ RBox RDia ConceptName →
      Option (RBox × TableauObj OBJ RBox RDia ConceptName)
  | .inr (.diaBlackClass r C) => some (r, .inl C)
  | .inr (.diaBlack r b) => some (r, .inr b)
  | _ => none

@[simp] theorem unDiaBlack?_eq_some_iff (b b₀ : TableauObj OBJ RBox RDia ConceptName) (r : RBox) :
    b.unDiaBlack? = some (r, b₀) ↔ b = b₀.diaBlack r := by
  rcases b with C | b <;> rcases b₀ with C₀ | b₀
  · simp [unDiaBlack?, diaBlack]
  · simp [unDiaBlack?, diaBlack]
  · cases b <;> simp [unDiaBlack?, diaBlack]
  · cases b <;> simp [unDiaBlack?, diaBlack]

end TableauObj

/-- Feature individual names strictly outside the classifying-feature family `x_C`, formed from
initial feature names `FEAT` via `■_{rDia}` and `□_{rBox}` (without `□_{rBox} x_C`, which is
identified with `x_{[rBox] C}`). -/
inductive NonClassFeat (FEAT RBox RDia ConceptName : Type*) : Type _
  | orig : FEAT → NonClassFeat FEAT RBox RDia ConceptName
  | boxBlackClass : RDia → LEConcept RBox RDia ConceptName →
      NonClassFeat FEAT RBox RDia ConceptName
  | boxBlack : RDia → NonClassFeat FEAT RBox RDia ConceptName →
      NonClassFeat FEAT RBox RDia ConceptName
  | box : RBox → NonClassFeat FEAT RBox RDia ConceptName →
      NonClassFeat FEAT RBox RDia ConceptName
  deriving DecidableEq, Repr

/-- Feature constants of the $\mathrm{LE}$-$\mathcal{ALC}$ tableau calculus: classifying features
`x_C` (`.inl C`) together with `NonClassFeat` terms (`.inr y`). -/
abbrev TableauFeat (FEAT RBox RDia ConceptName : Type*) : Type _ :=
  LEConcept RBox RDia ConceptName ⊕ NonClassFeat FEAT RBox RDia ConceptName

namespace TableauFeat

variable {FEAT RBox RDia ConceptName : Type*}

/-- Embed an initial feature name `y : FEAT` into `TableauFeat`. -/
@[expose] def orig (y : FEAT) : TableauFeat FEAT RBox RDia ConceptName := .inr (.orig y)

/-- Classifying feature `x_C` associated with an $\mathrm{LE}$-$\mathcal{ALC}$ concept `C`. -/
@[expose] def classFeat (C : LEConcept RBox RDia ConceptName) :
    TableauFeat FEAT RBox RDia ConceptName := .inl C

/-- Adjoint feature constructor `■_r y` for `r : RDia`. -/
@[expose] def boxBlack (r : RDia) :
    TableauFeat FEAT RBox RDia ConceptName → TableauFeat FEAT RBox RDia ConceptName
  | .inl C => .inr (.boxBlackClass r C)
  | .inr y => .inr (.boxBlack r y)

/-- Adjoint feature constructor `□_r y` for `r : RBox`, identifying `□_r x_C` with `x_{[r] C}`.
-/
@[expose] def box (r : RBox) :
    TableauFeat FEAT RBox RDia ConceptName → TableauFeat FEAT RBox RDia ConceptName
  | .inl C => .inl (.box r C)
  | .inr y => .inr (.box r y)

/-- Definitional identification `□_r x_C = x_{[r] C}`. -/
@[simp] theorem box_classFeat (r : RBox) (C : LEConcept RBox RDia ConceptName) :
    (classFeat C : TableauFeat FEAT RBox RDia ConceptName).box r = classFeat (.box r C) := rfl

@[simp] theorem orig_inj {y₁ y₂ : FEAT} :
    (orig y₁ : TableauFeat FEAT RBox RDia ConceptName) = orig y₂ ↔ y₁ = y₂ := by
  simp [orig]

@[simp] theorem classFeat_inj {C₁ C₂ : LEConcept RBox RDia ConceptName} :
    (classFeat C₁ : TableauFeat FEAT RBox RDia ConceptName) = classFeat C₂ ↔ C₁ = C₂ := by
  simp [classFeat]

@[simp] theorem boxBlack_inj {r₁ r₂ : RDia} {y₁ y₂ : TableauFeat FEAT RBox RDia ConceptName} :
    y₁.boxBlack r₁ = y₂.boxBlack r₂ ↔ r₁ = r₂ ∧ y₁ = y₂ := by
  rcases y₁ with C₁ | y₁ <;> rcases y₂ with C₂ | y₂ <;> simp [boxBlack]

@[simp] theorem box_inj {r₁ r₂ : RBox} {y₁ y₂ : TableauFeat FEAT RBox RDia ConceptName} :
    y₁.box r₁ = y₂.box r₂ ↔ r₁ = r₂ ∧ y₁ = y₂ := by
  rcases y₁ with C₁ | y₁ <;> rcases y₂ with C₂ | y₂ <;> simp [box]

@[simp] theorem orig_ne_classFeat (y : FEAT) (C : LEConcept RBox RDia ConceptName) :
    (orig y : TableauFeat FEAT RBox RDia ConceptName) ≠ classFeat C := by
  rintro ⟨⟩

@[simp] theorem classFeat_ne_orig (C : LEConcept RBox RDia ConceptName) (y : FEAT) :
    (classFeat C : TableauFeat FEAT RBox RDia ConceptName) ≠ orig y := by
  rintro ⟨⟩

@[simp] theorem orig_ne_boxBlack (y : FEAT) (r : RDia)
    (y₀ : TableauFeat FEAT RBox RDia ConceptName) : orig y ≠ y₀.boxBlack r := by
  rcases y₀ with C | y₀ <;> rintro ⟨⟩

@[simp] theorem boxBlack_ne_orig (r : RDia) (y₀ : TableauFeat FEAT RBox RDia ConceptName)
    (y : FEAT) : y₀.boxBlack r ≠ orig y := by
  rcases y₀ with C | y₀ <;> rintro ⟨⟩

@[simp] theorem orig_ne_box (y : FEAT) (r : RBox)
    (y₀ : TableauFeat FEAT RBox RDia ConceptName) : orig y ≠ y₀.box r := by
  rcases y₀ with C | y₀ <;> rintro ⟨⟩

@[simp] theorem box_ne_orig (r : RBox) (y₀ : TableauFeat FEAT RBox RDia ConceptName)
    (y : FEAT) : y₀.box r ≠ orig y := by
  rcases y₀ with C | y₀ <;> rintro ⟨⟩

@[simp] theorem classFeat_ne_boxBlack (C : LEConcept RBox RDia ConceptName) (r : RDia)
    (y₀ : TableauFeat FEAT RBox RDia ConceptName) : classFeat C ≠ y₀.boxBlack r := by
  rcases y₀ with C' | y₀ <;> rintro ⟨⟩

@[simp] theorem boxBlack_ne_classFeat (r : RDia) (y₀ : TableauFeat FEAT RBox RDia ConceptName)
    (C : LEConcept RBox RDia ConceptName) : y₀.boxBlack r ≠ classFeat C := by
  rcases y₀ with C' | y₀ <;> rintro ⟨⟩

@[simp] theorem boxBlack_ne_box (r₁ : RDia) (y₁ : TableauFeat FEAT RBox RDia ConceptName)
    (r₂ : RBox) (y₂ : TableauFeat FEAT RBox RDia ConceptName) :
    y₁.boxBlack r₁ ≠ y₂.box r₂ := by
  rcases y₁ with C₁ | y₁ <;> rcases y₂ with C₂ | y₂ <;> rintro ⟨⟩

@[simp] theorem box_ne_boxBlack (r₂ : RBox) (y₂ : TableauFeat FEAT RBox RDia ConceptName)
    (r₁ : RDia) (y₁ : TableauFeat FEAT RBox RDia ConceptName) :
    y₂.box r₂ ≠ y₁.boxBlack r₁ := by
  rcases y₁ with C₁ | y₁ <;> rcases y₂ with C₂ | y₂ <;> rintro ⟨⟩

/-- Extract the underlying concept if `y` is a classifying feature `x_C`, or `none` otherwise. -/
@[expose] def asClassFeat? :
    TableauFeat FEAT RBox RDia ConceptName → Option (LEConcept RBox RDia ConceptName)
  | .inl C => some C
  | .inr _ => none

@[simp] theorem asClassFeat?_eq_some_iff (y : TableauFeat FEAT RBox RDia ConceptName)
    (C : LEConcept RBox RDia ConceptName) : y.asClassFeat? = some C ↔ y = classFeat C := by
  rcases y with C' | y <;> simp [asClassFeat?, classFeat]

/-- Decompose `y` as `□_r y₀` if possible, or `none` otherwise. -/
@[expose] def unBox? :
    TableauFeat FEAT RBox RDia ConceptName →
      Option (RBox × TableauFeat FEAT RBox RDia ConceptName)
  | .inl (.box r C) => some (r, .inl C)
  | .inl _ => none
  | .inr (.box r y) => some (r, .inr y)
  | .inr _ => none

@[simp] theorem unBox?_eq_some_iff (y y₀ : TableauFeat FEAT RBox RDia ConceptName) (r : RBox) :
    y.unBox? = some (r, y₀) ↔ y = y₀.box r := by
  rcases y with C | y <;> rcases y₀ with C₀ | y₀
  · cases C <;> simp [unBox?, box]
  · cases C <;> simp [unBox?, box]
  · cases y <;> simp [unBox?, box]
  · cases y <;> simp [unBox?, box]

@[simp] theorem unBox?_orig (y : FEAT) :
    (orig y : TableauFeat FEAT RBox RDia ConceptName).unBox? = none := rfl
@[simp] theorem unBox?_classFeat_atom (D : ConceptName) :
    (classFeat (.atom D) : TableauFeat FEAT RBox RDia ConceptName).unBox? = none := rfl
@[simp] theorem unBox?_classFeat_and (C₁ C₂ : LEConcept RBox RDia ConceptName) :
    (classFeat (C₁.and C₂) : TableauFeat FEAT RBox RDia ConceptName).unBox? = none := rfl
@[simp] theorem unBox?_classFeat_or (C₁ C₂ : LEConcept RBox RDia ConceptName) :
    (classFeat (C₁.or C₂) : TableauFeat FEAT RBox RDia ConceptName).unBox? = none := rfl
@[simp] theorem unBox?_classFeat_dia (r : RDia) (C : LEConcept RBox RDia ConceptName) :
    (classFeat (C.dia r) : TableauFeat FEAT RBox RDia ConceptName).unBox? = none := rfl
@[simp] theorem unBox?_classFeat_box (r : RBox) (C : LEConcept RBox RDia ConceptName) :
    (classFeat (C.box r) : TableauFeat FEAT RBox RDia ConceptName).unBox? =
      some (r, classFeat C) := rfl
@[simp] theorem unBox?_boxBlack (r : RDia) (y : TableauFeat FEAT RBox RDia ConceptName) :
    (y.boxBlack r).unBox? = none := by cases y <;> rfl
@[simp] theorem unBox?_box (r : RBox) (y : TableauFeat FEAT RBox RDia ConceptName) :
    (y.box r).unBox? = some (r, y) := by
  cases y with | inl _ => rfl | inr _ => rfl

/-- Decompose `y` as `■_r y₀` if possible, or `none` otherwise. -/
@[expose] def unBoxBlack? :
    TableauFeat FEAT RBox RDia ConceptName →
      Option (RDia × TableauFeat FEAT RBox RDia ConceptName)
  | .inr (.boxBlackClass r C) => some (r, .inl C)
  | .inr (.boxBlack r y) => some (r, .inr y)
  | _ => none

@[simp] theorem unBoxBlack?_eq_some_iff (y y₀ : TableauFeat FEAT RBox RDia ConceptName) (r : RDia) :
    y.unBoxBlack? = some (r, y₀) ↔ y = y₀.boxBlack r := by
  rcases y with C | y <;> rcases y₀ with C₀ | y₀
  · simp [unBoxBlack?, boxBlack]
  · simp [unBoxBlack?, boxBlack]
  · cases y <;> simp [unBoxBlack?, boxBlack]
  · cases y <;> simp [unBoxBlack?, boxBlack]

end TableauFeat

end TableauIndividuals

section TableauABoxesAndRules

universe u₁ u₂ u₃ u₄ u₅ w₁ w₂ w₃ w₄

variable {OBJ : Type u₁} {FEAT : Type u₂} {RBox : Type u₃} {RDia : Type u₄}
  {ConceptName : Type u₅}

/-- ABox over tableau object and feature constants. -/
abbrev TableauABox (OBJ FEAT RBox RDia ConceptName : Type*) :=
  LEABox (TableauObj OBJ RBox RDia ConceptName) (TableauFeat FEAT RBox RDia ConceptName)
    RBox RDia ConceptName

/-- Embed a relational term over `OBJ, FEAT` into a relational term over tableau constants. -/
@[expose] def embedRelTerm : LERelTerm OBJ FEAT RBox RDia →
    LERelTerm (TableauObj OBJ RBox RDia ConceptName) (TableauFeat FEAT RBox RDia ConceptName)
      RBox RDia
  | .boxRel a r x => .boxRel (.orig a) r (.orig x)
  | .diaRel x r a => .diaRel (.orig x) r (.orig a)
  | .incRel a x => .incRel (.orig a) (.orig x)

@[simp] theorem embedRelTerm_boxRel (a : OBJ) (r : RBox) (x : FEAT) :
    (embedRelTerm (.boxRel a r x) :
      LERelTerm (TableauObj OBJ RBox RDia ConceptName) (TableauFeat FEAT RBox RDia ConceptName)
        RBox RDia) = .boxRel (.orig a) r (.orig x) := rfl

@[simp] theorem embedRelTerm_diaRel (x : FEAT) (r : RDia) (a : OBJ) :
    (embedRelTerm (.diaRel x r a) :
      LERelTerm (TableauObj OBJ RBox RDia ConceptName) (TableauFeat FEAT RBox RDia ConceptName)
        RBox RDia) = .diaRel (.orig x) r (.orig a) := rfl

@[simp] theorem embedRelTerm_incRel (a : OBJ) (x : FEAT) :
    (embedRelTerm (.incRel a x) :
      LERelTerm (TableauObj OBJ RBox RDia ConceptName) (TableauFeat FEAT RBox RDia ConceptName)
        RBox RDia) = .incRel (.orig a) (.orig x) := rfl

/-- Embed a positive assertion over `OBJ, FEAT` into a positive assertion over tableau constants.
-/
@[expose] def embedPosAssertion : LEPosAssertion OBJ FEAT RBox RDia ConceptName →
    LEPosAssertion (TableauObj OBJ RBox RDia ConceptName)
      (TableauFeat FEAT RBox RDia ConceptName) RBox RDia ConceptName
  | .rel β => .rel (embedRelTerm β)
  | .objMem a C => .objMem (.orig a) C
  | .featMem x C => .featMem (.orig x) C

@[simp] theorem embedPosAssertion_rel (β : LERelTerm OBJ FEAT RBox RDia) :
    (embedPosAssertion (.rel β) :
      LEPosAssertion (TableauObj OBJ RBox RDia ConceptName)
        (TableauFeat FEAT RBox RDia ConceptName) RBox RDia ConceptName) =
      .rel (embedRelTerm β) := rfl

@[simp] theorem embedPosAssertion_objMem (a : OBJ) (C : LEConcept RBox RDia ConceptName) :
    (embedPosAssertion (.objMem a C) :
      LEPosAssertion (TableauObj OBJ RBox RDia ConceptName)
        (TableauFeat FEAT RBox RDia ConceptName) RBox RDia ConceptName) =
      .objMem (.orig a) C := rfl

@[simp] theorem embedPosAssertion_featMem (x : FEAT) (C : LEConcept RBox RDia ConceptName) :
    (embedPosAssertion (.featMem x C) :
      LEPosAssertion (TableauObj OBJ RBox RDia ConceptName)
        (TableauFeat FEAT RBox RDia ConceptName) RBox RDia ConceptName) =
      .featMem (.orig x) C := rfl

/-- Embed an assertion over `OBJ, FEAT` into an assertion over tableau constants. -/
@[expose] def embedAssertion : LEAssertion OBJ FEAT RBox RDia ConceptName →
    LEAssertion (TableauObj OBJ RBox RDia ConceptName)
      (TableauFeat FEAT RBox RDia ConceptName) RBox RDia ConceptName
  | .pos α => .pos (embedPosAssertion α)
  | .neg α => .neg (embedPosAssertion α)

@[simp] theorem embedAssertion_pos (α : LEPosAssertion OBJ FEAT RBox RDia ConceptName) :
    (embedAssertion (.pos α) :
      LEAssertion (TableauObj OBJ RBox RDia ConceptName)
        (TableauFeat FEAT RBox RDia ConceptName) RBox RDia ConceptName) =
      .pos (embedPosAssertion α) := rfl

@[simp] theorem embedAssertion_neg (α : LEPosAssertion OBJ FEAT RBox RDia ConceptName) :
    (embedAssertion (.neg α) :
      LEAssertion (TableauObj OBJ RBox RDia ConceptName)
        (TableauFeat FEAT RBox RDia ConceptName) RBox RDia ConceptName) =
      .neg (embedPosAssertion α) := rfl

/-- Embed an initial ABox `A` over `OBJ, FEAT` into `TableauABox`. -/
@[expose] def embedABox [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox] [DecidableEq RDia]
    [DecidableEq ConceptName] (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    TableauABox OBJ FEAT RBox RDia ConceptName :=
  A.image embedAssertion

@[simp] theorem mem_embedABox_iff [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox]
    [DecidableEq RDia] [DecidableEq ConceptName]
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {ψ : LEAssertion (TableauObj OBJ RBox RDia ConceptName)
      (TableauFeat FEAT RBox RDia ConceptName) RBox RDia ConceptName} :
    ψ ∈ embedABox A ↔ ∃ φ ∈ A, embedAssertion φ = ψ := Finset.mem_image

@[simp] theorem embedABox_empty [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox]
    [DecidableEq RDia] [DecidableEq ConceptName] :
    embedABox (∅ : LEABox OBJ FEAT RBox RDia ConceptName) = ∅ := by
  simp [embedABox]

@[simp] theorem embedABox_insert [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox]
    [DecidableEq RDia] [DecidableEq ConceptName]
    (φ : LEAssertion OBJ FEAT RBox RDia ConceptName)
    (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    embedABox (insert φ A) = insert (embedAssertion φ) (embedABox A) := by
  simp [embedABox, Finset.image_insert]

theorem embedABox_singleton [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox]
    [DecidableEq RDia] [DecidableEq ConceptName]
    (φ : LEAssertion OBJ FEAT RBox RDia ConceptName) :
    embedABox ({φ} : LEABox OBJ FEAT RBox RDia ConceptName) = {embedAssertion φ} := by
  simp [embedABox]

/-- Embedding an ABox preserves its set of occurring concepts. -/
@[simp] theorem occurringConcepts_embedABox [DecidableEq OBJ] [DecidableEq FEAT]
    [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName]
    (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    (embedABox A).occurringConcepts = A.occurringConcepts := by
  ext C
  simp only [LEABox.mem_occurringConcepts_iff, mem_embedABox_iff]
  constructor
  · rintro ⟨C₀, hC₀, ⟨b, ψ, hψ, hEq⟩ | ⟨y, ψ, hψ, hEq⟩ | ⟨b, ψ, hψ, hEq⟩ | ⟨y, ψ, hψ, hEq⟩⟩
    · rcases ψ with (⟨_⟩ | ⟨a, C₁⟩ | ⟨_, _⟩) | (⟨_⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> cases hEq
      exact ⟨C₀, hC₀, .inl ⟨a, hψ⟩⟩
    · rcases ψ with (⟨_⟩ | ⟨_, _⟩ | ⟨x, C₁⟩) | (⟨_⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> cases hEq
      exact ⟨C₀, hC₀, .inr (.inl ⟨x, hψ⟩)⟩
    · rcases ψ with (⟨_⟩ | ⟨_, _⟩ | ⟨_, _⟩) | (⟨_⟩ | ⟨a, C₁⟩ | ⟨_, _⟩) <;> cases hEq
      exact ⟨C₀, hC₀, .inr (.inr (.inl ⟨a, hψ⟩))⟩
    · rcases ψ with (⟨_⟩ | ⟨_, _⟩ | ⟨_, _⟩) | (⟨_⟩ | ⟨_, _⟩ | ⟨x, C₁⟩) <;> cases hEq
      exact ⟨C₀, hC₀, .inr (.inr (.inr ⟨x, hψ⟩))⟩
  · rintro ⟨C₀, hC₀, ⟨a, hψ⟩ | ⟨x, hψ⟩ | ⟨a, hψ⟩ | ⟨x, hψ⟩⟩
    · exact ⟨C₀, hC₀, .inl ⟨.orig a, _, hψ, rfl⟩⟩
    · exact ⟨C₀, hC₀, .inr (.inl ⟨.orig x, _, hψ, rfl⟩)⟩
    · exact ⟨C₀, hC₀, .inr (.inr (.inl ⟨.orig a, _, hψ, rfl⟩))⟩
    · exact ⟨C₀, hC₀, .inr (.inr (.inr ⟨.orig x, _, hψ, rfl⟩))⟩

/-- An ABox contains a *clash* iff it contains both `β` and `¬ β` for some relational term `β`.
-/
@[expose] def HasClash (A : LEABox OBJ FEAT RBox RDia ConceptName) : Prop :=
  ∃ β : LERelTerm OBJ FEAT RBox RDia,
    LEAssertion.pos (.rel β) ∈ A ∧ LEAssertion.neg (.rel β) ∈ A

@[simp] theorem hasClash_iff (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    HasClash A ↔ ∃ β : LERelTerm OBJ FEAT RBox RDia,
      LEAssertion.pos (.rel β) ∈ A ∧ LEAssertion.neg (.rel β) ∈ A := Iff.rfl

/-- Auxiliary predicate checking whether a positive relational assertion in `A` is contradicted
by its negation in `A`. -/
@[expose] def hasClashPred (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    LEAssertion OBJ FEAT RBox RDia ConceptName → Prop
  | .pos (.rel β) => LEAssertion.neg (.rel β) ∈ A
  | _ => False

instance instDecidableHasClashPred [DecidableEq OBJ] [DecidableEq FEAT]
    [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName]
    (A : LEABox OBJ FEAT RBox RDia ConceptName)
    (φ : LEAssertion OBJ FEAT RBox RDia ConceptName) :
    Decidable (hasClashPred A φ) := by
  rcases φ with (⟨β⟩ | ⟨_, _⟩ | ⟨_, _⟩) | (⟨_⟩ | ⟨_, _⟩ | ⟨_, _⟩)
  · exact inferInstanceAs (Decidable (LEAssertion.neg (.rel β) ∈ A))
  all_goals exact instDecidableFalse

instance instDecidableHasClash [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox]
    [DecidableEq RDia] [DecidableEq ConceptName] (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    Decidable (HasClash A) :=
  decidable_of_iff (∃ φ ∈ A, hasClashPred A φ)
    ⟨by
      rintro ⟨φ, hφ, h⟩
      rcases φ with (⟨β⟩ | ⟨_, _⟩ | ⟨_, _⟩) | (⟨_⟩ | ⟨_, _⟩ | ⟨_, _⟩)
      · exact ⟨β, hφ, h⟩
      all_goals exact False.elim h,
     fun ⟨β, hp, hn⟩ ↦ ⟨.pos (.rel β), hp, hn⟩⟩

/-- No consistent ABox can contain a clash. -/
theorem not_hasClash_of_isConsistentABox (A : LEABox OBJ FEAT RBox RDia ConceptName)
    (h : IsConsistentABox A) : ¬ HasClash A := by
  rintro ⟨β, hp, hn⟩
  obtain ⟨I, hI⟩ := h
  exact absurd (hI _ hp) (hI _ hn)

/-- Embedding an ABox preserves and reflects clashes. -/
theorem hasClash_embedABox_iff [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox]
    [DecidableEq RDia] [DecidableEq ConceptName] (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    HasClash (embedABox A) ↔ HasClash A := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, hp, hn⟩
    obtain ⟨φ₁, hφ₁, h1⟩ := mem_embedABox_iff.1 hp
    obtain ⟨φ₂, hφ₂, h2⟩ := mem_embedABox_iff.1 hn
    rcases φ₁ with (⟨β₁⟩ | ⟨_, _⟩ | ⟨_, _⟩) | (⟨_⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;>
      simp only [embedAssertion, embedPosAssertion, LEAssertion.pos.injEq,
        LEPosAssertion.rel.injEq, reduceCtorEq] at h1
    rcases φ₂ with (⟨_⟩ | ⟨_, _⟩ | ⟨_, _⟩) | (⟨β₂⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;>
      simp only [embedAssertion, embedPosAssertion, LEAssertion.neg.injEq,
        LEPosAssertion.rel.injEq, reduceCtorEq] at h2
    have hβ : β₁ = β₂ := by
      subst h1
      cases β₁ <;> cases β₂ <;> simp only [embedRelTerm, LERelTerm.boxRel.injEq,
        LERelTerm.diaRel.injEq, LERelTerm.incRel.injEq, TableauObj.orig_inj,
        TableauFeat.orig_inj, reduceCtorEq] at h2
      · rcases h2 with ⟨rfl, rfl, rfl⟩; rfl
      · rcases h2 with ⟨rfl, rfl, rfl⟩; rfl
      · rcases h2 with ⟨rfl, rfl⟩; rfl
    exact ⟨β₁, hφ₁, hβ ▸ hφ₂⟩
  · rintro ⟨β, hp, hn⟩
    exact ⟨embedRelTerm β, mem_embedABox_iff.2 ⟨.pos (.rel β), hp, rfl⟩,
      mem_embedABox_iff.2 ⟨.neg (.rel β), hn, rfl⟩⟩

private lemma eval_mk_indVal
    (I : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    {OBJ' : Type w₃} {FEAT' : Type w₄} (oVal : OBJ' → I.Obj) (fVal : FEAT' → I.Feat)
    (C : LEConcept RBox RDia ConceptName) :
    C.eval ⟨I.Obj, I.Feat, I.frame, oVal, fVal, I.conceptVal⟩ = C.eval I := by
  induction C <;> simp [*]

/-- Every consistent ABox over `OBJ, FEAT` embeds into a consistent `TableauABox`. -/
theorem isConsistentABox_embedABox_of [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox]
    [DecidableEq RDia] [DecidableEq ConceptName] {A : LEABox OBJ FEAT RBox RDia ConceptName}
    (h : IsConsistentABox A) : IsConsistentABox (embedABox A) := by
  classical
  obtain ⟨I, hI⟩ := h
  by_cases hne : Nonempty I.Obj ∧ Nonempty I.Feat
  · let o₀ := Classical.choice hne.1
    let f₀ := Classical.choice hne.2
    let objV : TableauObj OBJ RBox RDia ConceptName → I.Obj
      | .inr (.orig a) => I.objVal a
      | .inl _ | .inr (.diaBlackClass _ _) | .inr (.diaBlack _ _) | .inr (.dia _ _) => o₀
    let featV : TableauFeat FEAT RBox RDia ConceptName → I.Feat
      | .inr (.orig y) => I.featVal y
      | .inl _ | .inr (.boxBlackClass _ _) | .inr (.boxBlack _ _) | .inr (.box _ _) => f₀
    have hob : ∀ a, objV (.orig a) = I.objVal a := fun _ ↦ rfl
    have hft : ∀ y, featV (.orig y) = I.featVal y := fun _ ↦ rfl
    let I' : LEInterpretation (TableauObj OBJ RBox RDia ConceptName)
        (TableauFeat FEAT RBox RDia ConceptName) RBox RDia ConceptName :=
      ⟨I.Obj, I.Feat, I.frame, objV, featV, I.conceptVal⟩
    refine ⟨I', ?_⟩
    intro ψ hψ
    obtain ⟨φ, hφ, rfl⟩ := mem_embedABox_iff.1 hψ
    have hsat := hI φ hφ
    rcases φ with (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩) | (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩)
    · cases β <;>
        simpa [I', embedAssertion, embedPosAssertion, embedRelTerm, hob, hft] using hsat
    · simpa [I', embedAssertion, embedPosAssertion, hob, eval_mk_indVal] using hsat
    · simpa [I', embedAssertion, embedPosAssertion, hft, eval_mk_indVal] using hsat
    · cases β <;>
        simpa [I', embedAssertion, embedPosAssertion, embedRelTerm, hob, hft] using hsat
    · simpa [I', embedAssertion, embedPosAssertion, hob, eval_mk_indVal] using hsat
    · simpa [I', embedAssertion, embedPosAssertion, hft, eval_mk_indVal] using hsat
  · let r : ULift.{max u₁ u₂ u₃ u₄ u₅, 0} PUnit.{1} →
        ULift.{max u₁ u₂ u₃ u₄ u₅, 0} PUnit.{1} → Prop := fun _ _ ↦ True
    have h1 : ∀ x, lowerPolar r {x} = Set.univ := fun _ ↦ by ext; simp [r]
    have h2 : ∀ a, upperPolar r {a} = Set.univ := fun _ ↦ by ext; simp [r]
    have hunivE : Order.IsExtent r Set.univ := by rw [← h1 ⟨()⟩]; exact Order.isExtent_lowerPolar
    have hunivI : Order.IsIntent r Set.univ := by rw [← h2 ⟨()⟩]; exact Order.isIntent_upperPolar
    let uFrame : EnrichedConceptFrame (ULift PUnit) (ULift PUnit) RBox RDia :=
      { I := r, rBox := fun _ ↦ r, rDia := fun _ ↦ r
        compatBox := fun _ ↦ ⟨fun x ↦ by rw [h1 x]; exact hunivE,
          fun a ↦ by rw [h2 a]; exact hunivI⟩
        compatDia := fun _ ↦ ⟨fun a ↦ by rw [h1 a]; exact hunivI,
          fun x ↦ by rw [h2 x]; exact hunivE⟩ }
    have huE : ∀ c : uFrame.ComplexAlgebra, c.extent = Set.univ := fun c ↦ by
      ext ⟨⟨⟩⟩; rw [← c.lowerPolar_intent, mem_lowerPolar_iff_forall]; simp [uFrame, r]
    have huI : ∀ c : uFrame.ComplexAlgebra, c.intent = Set.univ := fun c ↦ by
      ext ⟨⟨⟩⟩; rw [← c.upperPolar_extent, mem_upperPolar_iff_forall]; simp [uFrame, r]
    refine ⟨⟨ULift PUnit, ULift PUnit, uFrame, fun _ ↦ ⟨()⟩, fun _ ↦ ⟨()⟩, fun _ ↦ ⊤⟩, ?_⟩
    intro ψ hψ
    obtain ⟨φ, hφ, rfl⟩ := mem_embedABox_iff.1 hψ
    have hsat := hI φ hφ
    rcases not_and_or.1 hne with hno | hnf
    · have ho : IsEmpty I.Obj := not_nonempty_iff.1 hno
      have hcI : ∀ c : I.frame.ComplexAlgebra, c.intent = Set.univ := fun c ↦ by
        ext x; rw [← c.upperPolar_extent, mem_upperPolar_iff_forall]
        simp only [Set.mem_univ, iff_true]
        intro a _
        exact ho.elim a
      rcases φ with (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩) | (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩)
      · cases β with
        | boxRel a _ _ | diaRel _ _ a | incRel a _ => exact ho.elim (I.objVal a)
      · exact ho.elim (I.objVal a)
      · simp [embedAssertion, embedPosAssertion, huI]
      · cases β with
        | boxRel a _ _ | diaRel _ _ a | incRel a _ => exact ho.elim (I.objVal a)
      · exact ho.elim (I.objVal a)
      · exfalso; apply hsat; simp only [LEInterpretation.satisfiesPosAssertion_featMem, hcI]
        exact Set.mem_univ _
    · have hf : IsEmpty I.Feat := not_nonempty_iff.1 hnf
      have hcE : ∀ c : I.frame.ComplexAlgebra, c.extent = Set.univ := fun c ↦ by
        ext a; rw [← c.lowerPolar_intent, mem_lowerPolar_iff_forall]
        simp only [Set.mem_univ, iff_true]
        intro x _
        exact hf.elim x
      rcases φ with (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩) | (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩)
      · cases β with
        | boxRel _ _ x | diaRel x _ _ | incRel _ x => exact hf.elim (I.featVal x)
      · simp [embedAssertion, embedPosAssertion, huE]
      · exact hf.elim (I.featVal x)
      · cases β with
        | boxRel _ _ x | diaRel x _ _ | incRel _ x => exact hf.elim (I.featVal x)
      · exfalso; apply hsat; simp only [LEInterpretation.satisfiesPosAssertion_objMem, hcE]
        exact Set.mem_univ _
      · exact hf.elim (I.featVal x)

section ExpansionRules

variable [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox] [DecidableEq RDia]
  [DecidableEq ConceptName]

/-- Inductive specification of the 18 non-branching expansion rules of the
$\mathrm{LE}$-$\mathcal{ALC}$ tableaux calculus: `TableauRuleApplies A added` holds when `A`
satisfies the premises of one of the 18 rules and `added` is the finite set of assertions
introduced by that rule. -/
inductive TableauRuleApplies (A : TableauABox OBJ FEAT RBox RDia ConceptName) :
    TableauABox OBJ FEAT RBox RDia ConceptName → Prop
  | create (C : LEConcept RBox RDia ConceptName) :
      C ∈ A.occurringConcepts →
      TableauRuleApplies A
        {.pos (.objMem (.classObj C) C), .pos (.featMem (.classFeat C) C)}
  | basicI (b : TableauObj OBJ RBox RDia ConceptName)
      (y : TableauFeat FEAT RBox RDia ConceptName) (C : LEConcept RBox RDia ConceptName) :
      .pos (.objMem b C) ∈ A → .pos (.featMem y C) ∈ A →
      TableauRuleApplies A {.pos (.rel (.incRel b y))}
  | andObj (b : TableauObj OBJ RBox RDia ConceptName)
      (C₁ C₂ : LEConcept RBox RDia ConceptName) :
      .pos (.objMem b (.and C₁ C₂)) ∈ A →
      TableauRuleApplies A {.pos (.objMem b C₁), .pos (.objMem b C₂)}
  | orFeat (y : TableauFeat FEAT RBox RDia ConceptName)
      (C₁ C₂ : LEConcept RBox RDia ConceptName) :
      .pos (.featMem y (.or C₁ C₂)) ∈ A →
      TableauRuleApplies A {.pos (.featMem y C₁), .pos (.featMem y C₂)}
  | compatBoxFeat (b : TableauObj OBJ RBox RDia ConceptName) (r : RBox)
      (y : TableauFeat FEAT RBox RDia ConceptName) :
      .pos (.rel (.incRel b (y.box r))) ∈ A →
      TableauRuleApplies A {.pos (.rel (.boxRel b r y))}
  | compatDiaFeat (b : TableauObj OBJ RBox RDia ConceptName) (r : RDia)
      (y : TableauFeat FEAT RBox RDia ConceptName) :
      .pos (.rel (.incRel b (y.boxBlack r))) ∈ A →
      TableauRuleApplies A {.pos (.rel (.diaRel y r b))}
  | boxRule (b : TableauObj OBJ RBox RDia ConceptName) (r : RBox)
      (C : LEConcept RBox RDia ConceptName) (y : TableauFeat FEAT RBox RDia ConceptName) :
      .pos (.objMem b (.box r C)) ∈ A → .pos (.featMem y C) ∈ A →
      TableauRuleApplies A {.pos (.rel (.boxRel b r y))}
  | diaRule (y : TableauFeat FEAT RBox RDia ConceptName) (r : RDia)
      (C : LEConcept RBox RDia ConceptName) (b : TableauObj OBJ RBox RDia ConceptName) :
      .pos (.featMem y (.dia r C)) ∈ A → .pos (.objMem b C) ∈ A →
      TableauRuleApplies A {.pos (.rel (.diaRel y r b))}
  | compatDiaObj (r : RDia) (b : TableauObj OBJ RBox RDia ConceptName)
      (y : TableauFeat FEAT RBox RDia ConceptName) :
      .pos (.rel (.incRel (b.dia r) y)) ∈ A →
      TableauRuleApplies A {.pos (.rel (.diaRel y r b))}
  | compatBoxObj (r : RBox) (b : TableauObj OBJ RBox RDia ConceptName)
      (y : TableauFeat FEAT RBox RDia ConceptName) :
      .pos (.rel (.incRel (b.diaBlack r) y)) ∈ A →
      TableauRuleApplies A {.pos (.rel (.boxRel b r y))}
  | andObjInv (b : TableauObj OBJ RBox RDia ConceptName)
      (C₁ C₂ : LEConcept RBox RDia ConceptName) :
      .pos (.objMem b C₁) ∈ A → .pos (.objMem b C₂) ∈ A →
      C₁.and C₂ ∈ A.occurringConcepts →
      TableauRuleApplies A {.pos (.objMem b (.and C₁ C₂))}
  | orFeatInv (y : TableauFeat FEAT RBox RDia ConceptName)
      (C₁ C₂ : LEConcept RBox RDia ConceptName) :
      .pos (.featMem y C₁) ∈ A → .pos (.featMem y C₂) ∈ A →
      C₁.or C₂ ∈ A.occurringConcepts →
      TableauRuleApplies A {.pos (.featMem y (.or C₁ C₂))}
  | adjBox (b : TableauObj OBJ RBox RDia ConceptName) (r : RBox)
      (y : TableauFeat FEAT RBox RDia ConceptName) :
      .pos (.rel (.boxRel b r y)) ∈ A →
      TableauRuleApplies A
        {.pos (.rel (.incRel (b.diaBlack r) y)), .pos (.rel (.incRel b (y.box r)))}
  | adjDia (y : TableauFeat FEAT RBox RDia ConceptName) (r : RDia)
      (b : TableauObj OBJ RBox RDia ConceptName) :
      .pos (.rel (.diaRel y r b)) ∈ A →
      TableauRuleApplies A
        {.pos (.rel (.incRel (b.dia r) y)), .pos (.rel (.incRel b (y.boxBlack r)))}
  | negObj (b : TableauObj OBJ RBox RDia ConceptName) (C : LEConcept RBox RDia ConceptName) :
      .neg (.objMem b C) ∈ A →
      TableauRuleApplies A {.neg (.rel (.incRel b (.classFeat C)))}
  | negFeat (y : TableauFeat FEAT RBox RDia ConceptName) (C : LEConcept RBox RDia ConceptName) :
      .neg (.featMem y C) ∈ A →
      TableauRuleApplies A {.neg (.rel (.incRel (.classObj C) y))}
  | appendFeat (b : TableauObj OBJ RBox RDia ConceptName) (C : LEConcept RBox RDia ConceptName) :
      .pos (.rel (.incRel b (.classFeat C))) ∈ A →
      TableauRuleApplies A {.pos (.objMem b C)}
  | appendObj (C : LEConcept RBox RDia ConceptName) (y : TableauFeat FEAT RBox RDia ConceptName) :
      .pos (.rel (.incRel (.classObj C) y)) ∈ A →
      TableauRuleApplies A {.pos (.featMem y C)}

/-- Single expansion step `A ⟶ A'`: `A'` is obtained by adjoining `added` for an applicable rule.
-/
@[expose] def TableauStep (A A' : TableauABox OBJ FEAT RBox RDia ConceptName) : Prop :=
  ∃ added, TableauRuleApplies A added ∧ A' = A ∪ added

/-- Multi-step tableau expansion `A ⟶* A'`. -/
abbrev TableauExpansion :=
  @Relation.ReflTransGen (TableauABox OBJ FEAT RBox RDia ConceptName) TableauStep

theorem TableauStep.subset {A A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (h : TableauStep A A') : A ⊆ A' := by
  obtain ⟨added, _, rfl⟩ := h
  exact Finset.subset_union_left

theorem TableauExpansion.subset {A A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (h : TableauExpansion A A') : A ⊆ A' := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | tail _ hstep ih => exact ih.trans hstep.subset

/-- Single rule application as a one-step tableau expansion. -/
theorem tableauExpansion_step {A added : TableauABox OBJ FEAT RBox RDia ConceptName}
    (h : TableauRuleApplies A added) : TableauExpansion A (A ∪ added) :=
  Relation.ReflTransGen.single ⟨added, h, rfl⟩

theorem TableauRuleApplies.mono {A A' added : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hsub : A ⊆ A') (hrule : TableauRuleApplies A added) : TableauRuleApplies A' added := by
  cases hrule with
  | create C hC => exact .create C (LEABox.occurringConcepts_mono hsub hC)
  | basicI b y C h1 h2 => exact .basicI b y C (hsub h1) (hsub h2)
  | andObj b C₁ C₂ h => exact .andObj b C₁ C₂ (hsub h)
  | orFeat y C₁ C₂ h => exact .orFeat y C₁ C₂ (hsub h)
  | compatBoxFeat b r y h => exact .compatBoxFeat b r y (hsub h)
  | compatDiaFeat b r y h => exact .compatDiaFeat b r y (hsub h)
  | boxRule b r C y h1 h2 => exact .boxRule b r C y (hsub h1) (hsub h2)
  | diaRule y r C b h1 h2 => exact .diaRule y r C b (hsub h1) (hsub h2)
  | compatDiaObj r b y h => exact .compatDiaObj r b y (hsub h)
  | compatBoxObj r b y h => exact .compatBoxObj r b y (hsub h)
  | andObjInv b C₁ C₂ h1 h2 h3 =>
    exact .andObjInv b C₁ C₂ (hsub h1) (hsub h2) (LEABox.occurringConcepts_mono hsub h3)
  | orFeatInv y C₁ C₂ h1 h2 h3 =>
    exact .orFeatInv y C₁ C₂ (hsub h1) (hsub h2) (LEABox.occurringConcepts_mono hsub h3)
  | adjBox b r y h => exact .adjBox b r y (hsub h)
  | adjDia y r b h => exact .adjDia y r b (hsub h)
  | negObj b C h => exact .negObj b C (hsub h)
  | negFeat y C h => exact .negFeat y C (hsub h)
  | appendFeat b C h => exact .appendFeat b C (hsub h)
  | appendObj C y h => exact .appendObj C y (hsub h)

/-- A `TableauABox` `A` is *saturated* iff no expansion rule adds any new assertion to `A`. -/
@[expose] def IsSaturated (A : TableauABox OBJ FEAT RBox RDia ConceptName) : Prop :=
  ∀ added, TableauRuleApplies A added → added ⊆ A

/-- Characterization of `IsSaturated`. -/
theorem isSaturated_iff (A : TableauABox OBJ FEAT RBox RDia ConceptName) :
    IsSaturated A ↔ ∀ added, TableauRuleApplies A added → added ⊆ A := Iff.rfl

/-- Any tableau expansion from `A₀` is contained in every saturated superset of `A₀`. -/
theorem tableauExpansion_subset_of_isSaturated
    {A₀ A' S : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hexp : TableauExpansion A₀ A') (hsub : A₀ ⊆ S) (hsat : IsSaturated S) : A' ⊆ S := by
  induction hexp with
  | refl => exact hsub
  | tail _ hstep ih =>
    obtain ⟨added, hrule, rfl⟩ := hstep
    exact Finset.union_subset ih (hsat added (hrule.mono ih))

/-- A `TableauABox` `A` is *complete* iff it is saturated and clash-free. -/
@[expose] def IsCompleteTableau (A : TableauABox OBJ FEAT RBox RDia ConceptName) : Prop :=
  IsSaturated A ∧ ¬ HasClash A

/-- Characterization of `IsCompleteTableau`. -/
theorem isCompleteTableau_iff (A : TableauABox OBJ FEAT RBox RDia ConceptName) :
    IsCompleteTableau A ↔ IsSaturated A ∧ ¬ HasClash A := Iff.rfl

section SaturationClosure

variable {A : TableauABox OBJ FEAT RBox RDia ConceptName}

theorem IsSaturated.mem_of_rule (hsat : IsSaturated A)
    {added : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hrule : TableauRuleApplies A added) : added ⊆ A := hsat added hrule

theorem IsSaturated.create_mem (hsat : IsSaturated A) {C : LEConcept RBox RDia ConceptName}
    (hC : C ∈ A.occurringConcepts) :
    LEAssertion.pos (.objMem (.classObj C) C) ∈ A ∧
      LEAssertion.pos (.featMem (.classFeat C) C) ∈ A := by
  have hsub := hsat _ (.create C hC)
  exact ⟨hsub (by simp), hsub (by simp)⟩

theorem IsSaturated.basicI_mem (hsat : IsSaturated A)
    {b : TableauObj OBJ RBox RDia ConceptName} {y : TableauFeat FEAT RBox RDia ConceptName}
    {C : LEConcept RBox RDia ConceptName}
    (hb : LEAssertion.pos (.objMem b C) ∈ A) (hy : LEAssertion.pos (.featMem y C) ∈ A) :
    LEAssertion.pos (.rel (.incRel b y)) ∈ A :=
  hsat _ (.basicI b y C hb hy) (by simp)

theorem IsSaturated.andObj_mem (hsat : IsSaturated A)
    {b : TableauObj OBJ RBox RDia ConceptName} {C₁ C₂ : LEConcept RBox RDia ConceptName}
    (h : LEAssertion.pos (.objMem b (.and C₁ C₂)) ∈ A) :
    LEAssertion.pos (.objMem b C₁) ∈ A ∧ LEAssertion.pos (.objMem b C₂) ∈ A := by
  have hsub := hsat _ (.andObj b C₁ C₂ h)
  exact ⟨hsub (by simp), hsub (by simp)⟩

theorem IsSaturated.orFeat_mem (hsat : IsSaturated A)
    {y : TableauFeat FEAT RBox RDia ConceptName} {C₁ C₂ : LEConcept RBox RDia ConceptName}
    (h : LEAssertion.pos (.featMem y (.or C₁ C₂)) ∈ A) :
    LEAssertion.pos (.featMem y C₁) ∈ A ∧ LEAssertion.pos (.featMem y C₂) ∈ A := by
  have hsub := hsat _ (.orFeat y C₁ C₂ h)
  exact ⟨hsub (by simp), hsub (by simp)⟩

theorem IsSaturated.compatBoxFeat_mem (hsat : IsSaturated A)
    {b : TableauObj OBJ RBox RDia ConceptName} {r : RBox}
    {y : TableauFeat FEAT RBox RDia ConceptName}
    (h : LEAssertion.pos (.rel (.incRel b (y.box r))) ∈ A) :
    LEAssertion.pos (.rel (.boxRel b r y)) ∈ A :=
  hsat _ (.compatBoxFeat b r y h) (by simp)

theorem IsSaturated.compatDiaFeat_mem (hsat : IsSaturated A)
    {b : TableauObj OBJ RBox RDia ConceptName} {r : RDia}
    {y : TableauFeat FEAT RBox RDia ConceptName}
    (h : LEAssertion.pos (.rel (.incRel b (y.boxBlack r))) ∈ A) :
    LEAssertion.pos (.rel (.diaRel y r b)) ∈ A :=
  hsat _ (.compatDiaFeat b r y h) (by simp)

theorem IsSaturated.boxRule_mem (hsat : IsSaturated A)
    {b : TableauObj OBJ RBox RDia ConceptName} {r : RBox}
    {C : LEConcept RBox RDia ConceptName} {y : TableauFeat FEAT RBox RDia ConceptName}
    (hb : LEAssertion.pos (.objMem b (.box r C)) ∈ A)
    (hy : LEAssertion.pos (.featMem y C) ∈ A) :
    LEAssertion.pos (.rel (.boxRel b r y)) ∈ A :=
  hsat _ (.boxRule b r C y hb hy) (by simp)

theorem IsSaturated.diaRule_mem (hsat : IsSaturated A)
    {y : TableauFeat FEAT RBox RDia ConceptName} {r : RDia}
    {C : LEConcept RBox RDia ConceptName} {b : TableauObj OBJ RBox RDia ConceptName}
    (hy : LEAssertion.pos (.featMem y (.dia r C)) ∈ A)
    (hb : LEAssertion.pos (.objMem b C) ∈ A) :
    LEAssertion.pos (.rel (.diaRel y r b)) ∈ A :=
  hsat _ (.diaRule y r C b hy hb) (by simp)

theorem IsSaturated.compatDiaObj_mem (hsat : IsSaturated A)
    {r : RDia} {b : TableauObj OBJ RBox RDia ConceptName}
    {y : TableauFeat FEAT RBox RDia ConceptName}
    (h : LEAssertion.pos (.rel (.incRel (b.dia r) y)) ∈ A) :
    LEAssertion.pos (.rel (.diaRel y r b)) ∈ A :=
  hsat _ (.compatDiaObj r b y h) (by simp)

theorem IsSaturated.compatBoxObj_mem (hsat : IsSaturated A)
    {r : RBox} {b : TableauObj OBJ RBox RDia ConceptName}
    {y : TableauFeat FEAT RBox RDia ConceptName}
    (h : LEAssertion.pos (.rel (.incRel (b.diaBlack r) y)) ∈ A) :
    LEAssertion.pos (.rel (.boxRel b r y)) ∈ A :=
  hsat _ (.compatBoxObj r b y h) (by simp)

theorem IsSaturated.andObjInv_mem (hsat : IsSaturated A)
    {b : TableauObj OBJ RBox RDia ConceptName} {C₁ C₂ : LEConcept RBox RDia ConceptName}
    (h1 : LEAssertion.pos (.objMem b C₁) ∈ A) (h2 : LEAssertion.pos (.objMem b C₂) ∈ A)
    (hocc : C₁.and C₂ ∈ A.occurringConcepts) :
    LEAssertion.pos (.objMem b (.and C₁ C₂)) ∈ A :=
  hsat _ (.andObjInv b C₁ C₂ h1 h2 hocc) (by simp)

theorem IsSaturated.orFeatInv_mem (hsat : IsSaturated A)
    {y : TableauFeat FEAT RBox RDia ConceptName} {C₁ C₂ : LEConcept RBox RDia ConceptName}
    (h1 : LEAssertion.pos (.featMem y C₁) ∈ A) (h2 : LEAssertion.pos (.featMem y C₂) ∈ A)
    (hocc : C₁.or C₂ ∈ A.occurringConcepts) :
    LEAssertion.pos (.featMem y (.or C₁ C₂)) ∈ A :=
  hsat _ (.orFeatInv y C₁ C₂ h1 h2 hocc) (by simp)

theorem IsSaturated.adjBox_mem (hsat : IsSaturated A)
    {b : TableauObj OBJ RBox RDia ConceptName} {r : RBox}
    {y : TableauFeat FEAT RBox RDia ConceptName}
    (h : LEAssertion.pos (.rel (.boxRel b r y)) ∈ A) :
    LEAssertion.pos (.rel (.incRel (b.diaBlack r) y)) ∈ A ∧
      LEAssertion.pos (.rel (.incRel b (y.box r))) ∈ A := by
  have hsub := hsat _ (.adjBox b r y h)
  exact ⟨hsub (by simp), hsub (by simp)⟩

theorem IsSaturated.adjDia_mem (hsat : IsSaturated A)
    {y : TableauFeat FEAT RBox RDia ConceptName} {r : RDia}
    {b : TableauObj OBJ RBox RDia ConceptName}
    (h : LEAssertion.pos (.rel (.diaRel y r b)) ∈ A) :
    LEAssertion.pos (.rel (.incRel (b.dia r) y)) ∈ A ∧
      LEAssertion.pos (.rel (.incRel b (y.boxBlack r))) ∈ A := by
  have hsub := hsat _ (.adjDia y r b h)
  exact ⟨hsub (by simp), hsub (by simp)⟩

theorem IsSaturated.negObj_mem (hsat : IsSaturated A)
    {b : TableauObj OBJ RBox RDia ConceptName} {C : LEConcept RBox RDia ConceptName}
    (h : LEAssertion.neg (.objMem b C) ∈ A) :
    LEAssertion.neg (.rel (.incRel b (.classFeat C))) ∈ A :=
  hsat _ (.negObj b C h) (by simp)

theorem IsSaturated.negFeat_mem (hsat : IsSaturated A)
    {y : TableauFeat FEAT RBox RDia ConceptName} {C : LEConcept RBox RDia ConceptName}
    (h : LEAssertion.neg (.featMem y C) ∈ A) :
    LEAssertion.neg (.rel (.incRel (.classObj C) y)) ∈ A :=
  hsat _ (.negFeat y C h) (by simp)

theorem IsSaturated.appendFeat_mem (hsat : IsSaturated A)
    {b : TableauObj OBJ RBox RDia ConceptName} {C : LEConcept RBox RDia ConceptName}
    (h : LEAssertion.pos (.rel (.incRel b (.classFeat C))) ∈ A) :
    LEAssertion.pos (.objMem b C) ∈ A :=
  hsat _ (.appendFeat b C h) (by simp)

theorem IsSaturated.appendObj_mem (hsat : IsSaturated A)
    {C : LEConcept RBox RDia ConceptName} {y : TableauFeat FEAT RBox RDia ConceptName}
    (h : LEAssertion.pos (.rel (.incRel (.classObj C) y)) ∈ A) :
    LEAssertion.pos (.featMem y C) ∈ A :=
  hsat _ (.appendObj C y h) (by simp)

/-- In a saturated ABox, contradictory concept assertions `b : C` and `¬ (b : C)` induce a
relational clash. -/
theorem IsSaturated.hasClash_of_objMem_neg (hsat : IsSaturated A)
    {b : TableauObj OBJ RBox RDia ConceptName} {C : LEConcept RBox RDia ConceptName}
    (hp : LEAssertion.pos (.objMem b C) ∈ A)
    (hn : LEAssertion.neg (.objMem b C) ∈ A) : HasClash A := by
  have hC : C ∈ A.occurringConcepts :=
    LEABox.mem_occurringConcepts_iff.2 ⟨C, C.self_mem_subformulas, .inl ⟨b, hp⟩⟩
  exact ⟨.incRel b (.classFeat C), hsat.basicI_mem hp (hsat.create_mem hC).2,
    hsat.negObj_mem hn⟩

/-- In a saturated ABox, contradictory feature assertions `y :: C` and `¬ (y :: C)` induce a
relational clash. -/
theorem IsSaturated.hasClash_of_featMem_neg (hsat : IsSaturated A)
    {y : TableauFeat FEAT RBox RDia ConceptName} {C : LEConcept RBox RDia ConceptName}
    (hp : LEAssertion.pos (.featMem y C) ∈ A)
    (hn : LEAssertion.neg (.featMem y C) ∈ A) : HasClash A := by
  have hC : C ∈ A.occurringConcepts :=
    LEABox.mem_occurringConcepts_iff.2 ⟨C, C.self_mem_subformulas, .inr (.inl ⟨y, hp⟩)⟩
  exact ⟨.incRel (.classObj C) y, hsat.basicI_mem (hsat.create_mem hC).1 hp,
    hsat.negFeat_mem hn⟩

end SaturationClosure

end ExpansionRules

end TableauABoxesAndRules

end Papers.arxiv_2307_09561
