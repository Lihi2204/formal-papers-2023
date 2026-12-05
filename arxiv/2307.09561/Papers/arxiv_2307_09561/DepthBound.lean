module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ineke van der Berg, Andrea De Domenico,
   Giuseppe Greco, Krishna B. Manoorkar, Alessandra Palmigiano, Mattia Panettiere,
   "Non-distributive description logic", arXiv:2307.09561 (v1), https://arxiv.org/abs/2307.09561v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09561.TableauRules
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int

/-!
# Concept and Individual Depths and Explicit Finite Tableau Universes

Defines $\Box$- and $\Diamond$-depths for $\mathrm{LE}$-$\mathcal{ALC}$ concepts, tableau object and
feature constants, and finite ABoxes, and constructs explicit finite universes of concepts, object
constants, feature constants, and assertions bounding every reachable tableau expansion.

## Main declarations

- `LEConcept.boxDepth`, `LEConcept.diaDepth`, `TableauObj.boxDepth`, `TableauObj.diaDepth`,
  `TableauFeat.boxDepth`, `TableauFeat.diaDepth`, `LEABox.boxDepth`, `LEABox.diaDepth`: box and
  diamond depths for concepts, tableau constants, and ABoxes.
- `LEConcept.rBoxes`, `LEConcept.rDias`, `LEABox.occurringRBoxes`, `LEABox.occurringRDias`:
  finite role sets occurring in concepts and ABoxes.
- `conceptUniverse`, `objUniverse`, `featUniverse`, `tableauUniverse`: explicit finite universes
  closed under the bounded depth invariants of tableau expansion.

## Source correspondence

- `samplepaper.tex` (`arXiv:2307.09561v1`), Section 4.1:
  Definitions 1–3 (`\label{def:concept depth}`, and ABox depths,
  lines 671–704 and 808–810).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09561

section Depths

variable {OBJ FEAT RBox RDia ConceptName : Type*}

namespace LEConcept

/-- The $\Box$-depth `□_D(C)` of an $\mathrm{LE}$-$\mathcal{ALC}$ concept `C`. -/
@[expose] def boxDepth : LEConcept RBox RDia ConceptName → ℕ
  | .atom _ => 0
  | .dia _ C => C.boxDepth
  | .box _ C => C.boxDepth + 1
  | .or C₁ C₂ => min C₁.boxDepth C₂.boxDepth
  | .and C₁ C₂ => max C₁.boxDepth C₂.boxDepth

/-- The $\Diamond$-depth `◇_D(C)` of an $\mathrm{LE}$-$\mathcal{ALC}$ concept `C`. -/
@[expose] def diaDepth : LEConcept RBox RDia ConceptName → ℕ
  | .atom _ => 0
  | .dia _ C => C.diaDepth + 1
  | .box _ C => C.diaDepth
  | .or C₁ C₂ => max C₁.diaDepth C₂.diaDepth
  | .and C₁ C₂ => min C₁.diaDepth C₂.diaDepth

@[simp] theorem boxDepth_atom (D : ConceptName) :
    (LEConcept.atom D : LEConcept RBox RDia ConceptName).boxDepth = 0 := rfl
@[simp] theorem boxDepth_dia (r : RDia) (C : LEConcept RBox RDia ConceptName) :
    (C.dia r).boxDepth = C.boxDepth := rfl
@[simp] theorem boxDepth_box (r : RBox) (C : LEConcept RBox RDia ConceptName) :
    (C.box r).boxDepth = C.boxDepth + 1 := rfl
@[simp] theorem boxDepth_or (C₁ C₂ : LEConcept RBox RDia ConceptName) :
    (C₁.or C₂).boxDepth = min C₁.boxDepth C₂.boxDepth := rfl
@[simp] theorem boxDepth_and (C₁ C₂ : LEConcept RBox RDia ConceptName) :
    (C₁.and C₂).boxDepth = max C₁.boxDepth C₂.boxDepth := rfl

@[simp] theorem diaDepth_atom (D : ConceptName) :
    (LEConcept.atom D : LEConcept RBox RDia ConceptName).diaDepth = 0 := rfl
@[simp] theorem diaDepth_dia (r : RDia) (C : LEConcept RBox RDia ConceptName) :
    (C.dia r).diaDepth = C.diaDepth + 1 := rfl
@[simp] theorem diaDepth_box (r : RBox) (C : LEConcept RBox RDia ConceptName) :
    (C.box r).diaDepth = C.diaDepth := rfl
@[simp] theorem diaDepth_or (C₁ C₂ : LEConcept RBox RDia ConceptName) :
    (C₁.or C₂).diaDepth = max C₁.diaDepth C₂.diaDepth := rfl
@[simp] theorem diaDepth_and (C₁ C₂ : LEConcept RBox RDia ConceptName) :
    (C₁.and C₂).diaDepth = min C₁.diaDepth C₂.diaDepth := rfl

end LEConcept

namespace NonClassObj

/-- The $\Box$-depth of a non-classifying tableau object constant. -/
@[expose] def boxDepth : NonClassObj OBJ RBox RDia ConceptName → ℤ
  | .orig _ => 0
  | .diaBlackClass _ _ => 1
  | .diaBlack _ b => b.boxDepth + 1
  | .dia _ b => b.boxDepth

/-- The $\Diamond$-depth of a non-classifying tableau object constant. -/
@[expose] def diaDepth : NonClassObj OBJ RBox RDia ConceptName → ℤ
  | .orig _ => 0
  | .diaBlackClass _ C => -(C.diaDepth : ℤ)
  | .diaBlack _ b => b.diaDepth
  | .dia _ b => b.diaDepth - 1

end NonClassObj

namespace TableauObj

/-- The $\Box$-depth `□_D(b)` of a tableau object constant `b`. -/
@[expose] def boxDepth : TableauObj OBJ RBox RDia ConceptName → ℤ
  | .inl _ => 0
  | .inr b => b.boxDepth

/-- The $\Diamond$-depth `◇_D(b)` of a tableau object constant `b`. -/
@[expose] def diaDepth : TableauObj OBJ RBox RDia ConceptName → ℤ
  | .inl C => -(C.diaDepth : ℤ)
  | .inr b => b.diaDepth

@[simp] theorem boxDepth_orig (a : OBJ) :
    (orig a : TableauObj OBJ RBox RDia ConceptName).boxDepth = 0 := rfl
@[simp] theorem boxDepth_classObj (C : LEConcept RBox RDia ConceptName) :
    (classObj C : TableauObj OBJ RBox RDia ConceptName).boxDepth = 0 := rfl
@[simp] theorem boxDepth_diaBlack (r : RBox) (b : TableauObj OBJ RBox RDia ConceptName) :
    (b.diaBlack r).boxDepth = b.boxDepth + 1 := by
  cases b <;> rfl
@[simp] theorem boxDepth_dia (r : RDia) (b : TableauObj OBJ RBox RDia ConceptName) :
    (b.dia r).boxDepth = b.boxDepth := by
  cases b <;> rfl

@[simp] theorem diaDepth_orig (a : OBJ) :
    (orig a : TableauObj OBJ RBox RDia ConceptName).diaDepth = 0 := rfl
@[simp] theorem diaDepth_classObj (C : LEConcept RBox RDia ConceptName) :
    (classObj C : TableauObj OBJ RBox RDia ConceptName).diaDepth = -(C.diaDepth : ℤ) := rfl
@[simp] theorem diaDepth_diaBlack (r : RBox) (b : TableauObj OBJ RBox RDia ConceptName) :
    (b.diaBlack r).diaDepth = b.diaDepth := by
  cases b <;> rfl
@[simp] theorem diaDepth_dia (r : RDia) (b : TableauObj OBJ RBox RDia ConceptName) :
    (b.dia r).diaDepth = b.diaDepth - 1 := by
  cases b with
  | inl C =>
    change -(↑(C.dia r).diaDepth : ℤ) = -(C.diaDepth : ℤ) - 1
    simp only [LEConcept.diaDepth_dia]
    omega
  | inr b => rfl

/-- Every tableau object constant has non-negative $\Box$-depth. -/
theorem boxDepth_nonneg (b : TableauObj OBJ RBox RDia ConceptName) : 0 ≤ b.boxDepth := by
  rcases b with _ | b
  · exact le_rfl
  · induction b with
    | orig _ => exact le_rfl
    | diaBlackClass _ _ => exact zero_le_one
    | diaBlack _ _ ih => exact add_nonneg ih zero_le_one
    | dia _ _ ih => exact ih

/-- Every tableau object constant has non-positive $\Diamond$-depth. -/
theorem diaDepth_nonpos (b : TableauObj OBJ RBox RDia ConceptName) : b.diaDepth ≤ 0 := by
  rcases b with C | b
  · change -(C.diaDepth : ℤ) ≤ 0; omega
  · induction b with
    | orig _ => exact le_rfl
    | diaBlackClass _ C => change -(C.diaDepth : ℤ) ≤ 0; omega
    | diaBlack _ _ ih => exact ih
    | dia _ _ ih => exact sub_nonpos.2 (ih.trans zero_le_one)

end TableauObj

namespace NonClassFeat

/-- The $\Box$-depth of a non-classifying tableau feature constant. -/
@[expose] def boxDepth : NonClassFeat FEAT RBox RDia ConceptName → ℤ
  | .orig _ => 0
  | .boxBlackClass _ C => -(C.boxDepth : ℤ)
  | .boxBlack _ y => y.boxDepth
  | .box _ y => y.boxDepth - 1

/-- The $\Diamond$-depth of a non-classifying tableau feature constant. -/
@[expose] def diaDepth : NonClassFeat FEAT RBox RDia ConceptName → ℤ
  | .orig _ => 0
  | .boxBlackClass _ _ => 1
  | .boxBlack _ y => y.diaDepth + 1
  | .box _ y => y.diaDepth

end NonClassFeat

namespace TableauFeat

/-- The $\Box$-depth `□_D(y)` of a tableau feature constant `y`. -/
@[expose] def boxDepth : TableauFeat FEAT RBox RDia ConceptName → ℤ
  | .inl C => -(C.boxDepth : ℤ)
  | .inr y => y.boxDepth

/-- The $\Diamond$-depth `◇_D(y)` of a tableau feature constant `y`. -/
@[expose] def diaDepth : TableauFeat FEAT RBox RDia ConceptName → ℤ
  | .inl _ => 0
  | .inr y => y.diaDepth

@[simp] theorem boxDepth_orig (y : FEAT) :
    (orig y : TableauFeat FEAT RBox RDia ConceptName).boxDepth = 0 := rfl
@[simp] theorem boxDepth_classFeat (C : LEConcept RBox RDia ConceptName) :
    (classFeat C : TableauFeat FEAT RBox RDia ConceptName).boxDepth = -(C.boxDepth : ℤ) := rfl
@[simp] theorem boxDepth_boxBlack (r : RDia) (y : TableauFeat FEAT RBox RDia ConceptName) :
    (y.boxBlack r).boxDepth = y.boxDepth := by
  cases y <;> rfl
@[simp] theorem boxDepth_box (r : RBox) (y : TableauFeat FEAT RBox RDia ConceptName) :
    (y.box r).boxDepth = y.boxDepth - 1 := by
  cases y with
  | inl C =>
    change -(↑(C.box r).boxDepth : ℤ) = -(C.boxDepth : ℤ) - 1
    simp only [LEConcept.boxDepth_box]
    omega
  | inr y => rfl

@[simp] theorem diaDepth_orig (y : FEAT) :
    (orig y : TableauFeat FEAT RBox RDia ConceptName).diaDepth = 0 := rfl
@[simp] theorem diaDepth_classFeat (C : LEConcept RBox RDia ConceptName) :
    (classFeat C : TableauFeat FEAT RBox RDia ConceptName).diaDepth = 0 := rfl
@[simp] theorem diaDepth_boxBlack (r : RDia) (y : TableauFeat FEAT RBox RDia ConceptName) :
    (y.boxBlack r).diaDepth = y.diaDepth + 1 := by
  cases y <;> rfl
@[simp] theorem diaDepth_box (r : RBox) (y : TableauFeat FEAT RBox RDia ConceptName) :
    (y.box r).diaDepth = y.diaDepth := by
  cases y <;> rfl

/-- Every tableau feature constant has non-positive $\Box$-depth. -/
theorem boxDepth_nonpos (y : TableauFeat FEAT RBox RDia ConceptName) : y.boxDepth ≤ 0 := by
  rcases y with C | y
  · change -(C.boxDepth : ℤ) ≤ 0; omega
  · induction y with
    | orig _ => exact le_rfl
    | boxBlackClass _ C => change -(C.boxDepth : ℤ) ≤ 0; omega
    | boxBlack _ _ ih => exact ih
    | box _ _ ih => exact sub_nonpos.2 (ih.trans zero_le_one)

/-- Every tableau feature constant has non-negative $\Diamond$-depth. -/
theorem diaDepth_nonneg (y : TableauFeat FEAT RBox RDia ConceptName) : 0 ≤ y.diaDepth := by
  rcases y with _ | y
  · exact le_rfl
  · induction y with
    | orig _ => exact le_rfl
    | boxBlackClass _ _ => exact zero_le_one
    | boxBlack _ _ ih => exact add_nonneg ih zero_le_one
    | box _ _ ih => exact ih

end TableauFeat

section ABoxDepths

variable [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName]

/-- The $\Box$-depth `□_D(A)` of an ABox `A` is the maximum $\Box$-depth among concepts occurring
in `A` (`0` when no concept occurs in `A`). -/
def LEABox.boxDepth (A : LEABox OBJ FEAT RBox RDia ConceptName) : ℕ :=
  A.occurringConcepts.sup LEConcept.boxDepth

/-- The $\Diamond$-depth `◇_D(A)` of an ABox `A` is the maximum $\Diamond$-depth among concepts
occurring in `A` (`0` when no concept occurs in `A`). -/
def LEABox.diaDepth (A : LEABox OBJ FEAT RBox RDia ConceptName) : ℕ :=
  A.occurringConcepts.sup LEConcept.diaDepth

theorem LEConcept.boxDepth_le_abox {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {C : LEConcept RBox RDia ConceptName} (h : C ∈ A.occurringConcepts) :
    C.boxDepth ≤ A.boxDepth :=
  Finset.le_sup (f := LEConcept.boxDepth) h

theorem LEConcept.diaDepth_le_abox {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {C : LEConcept RBox RDia ConceptName} (h : C ∈ A.occurringConcepts) :
    C.diaDepth ≤ A.diaDepth :=
  Finset.le_sup (f := LEConcept.diaDepth) h

end ABoxDepths

end Depths

section ConceptRoleOccurrences

variable {OBJ FEAT RBox RDia ConceptName : Type*}

/-- Finite set of box role names appearing in an $\mathrm{LE}$-$\mathcal{ALC}$ concept. -/
@[expose] def LEConcept.rBoxes [DecidableEq RBox] :
    LEConcept RBox RDia ConceptName → Finset RBox
  | .atom _ => ∅
  | .and C₁ C₂ | .or C₁ C₂ => C₁.rBoxes ∪ C₂.rBoxes
  | .dia _ C => C.rBoxes
  | .box r C => insert r C.rBoxes

/-- Finite set of diamond role names appearing in an $\mathrm{LE}$-$\mathcal{ALC}$ concept. -/
@[expose] def LEConcept.rDias [DecidableEq RDia] :
    LEConcept RBox RDia ConceptName → Finset RDia
  | .atom _ => ∅
  | .and C₁ C₂ | .or C₁ C₂ => C₁.rDias ∪ C₂.rDias
  | .dia r C => insert r C.rDias
  | .box _ C => C.rDias

@[simp] theorem LEConcept.rBoxes_atom [DecidableEq RBox] (D : ConceptName) :
    (LEConcept.atom D : LEConcept RBox RDia ConceptName).rBoxes = ∅ := rfl
@[simp] theorem LEConcept.rBoxes_and [DecidableEq RBox]
    (C₁ C₂ : LEConcept RBox RDia ConceptName) :
    (C₁.and C₂).rBoxes = C₁.rBoxes ∪ C₂.rBoxes := rfl
@[simp] theorem LEConcept.rBoxes_or [DecidableEq RBox]
    (C₁ C₂ : LEConcept RBox RDia ConceptName) :
    (C₁.or C₂).rBoxes = C₁.rBoxes ∪ C₂.rBoxes := rfl
@[simp] theorem LEConcept.rBoxes_dia [DecidableEq RBox]
    (r : RDia) (C : LEConcept RBox RDia ConceptName) :
    (C.dia r).rBoxes = C.rBoxes := rfl
@[simp] theorem LEConcept.rBoxes_box [DecidableEq RBox]
    (r : RBox) (C : LEConcept RBox RDia ConceptName) :
    (C.box r).rBoxes = insert r C.rBoxes := rfl

@[simp] theorem LEConcept.rDias_atom [DecidableEq RDia] (D : ConceptName) :
    (LEConcept.atom D : LEConcept RBox RDia ConceptName).rDias = ∅ := rfl
@[simp] theorem LEConcept.rDias_and [DecidableEq RDia]
    (C₁ C₂ : LEConcept RBox RDia ConceptName) :
    (C₁.and C₂).rDias = C₁.rDias ∪ C₂.rDias := rfl
@[simp] theorem LEConcept.rDias_or [DecidableEq RDia]
    (C₁ C₂ : LEConcept RBox RDia ConceptName) :
    (C₁.or C₂).rDias = C₁.rDias ∪ C₂.rDias := rfl
@[simp] theorem LEConcept.rDias_dia [DecidableEq RDia]
    (r : RDia) (C : LEConcept RBox RDia ConceptName) :
    (C.dia r).rDias = insert r C.rDias := rfl
@[simp] theorem LEConcept.rDias_box [DecidableEq RDia]
    (r : RBox) (C : LEConcept RBox RDia ConceptName) :
    (C.box r).rDias = C.rDias := rfl

theorem LEConcept.rBoxes_subset_of_mem_subformulas
    [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName]
    {C' C : LEConcept RBox RDia ConceptName} (h : C' ∈ C.subformulas) :
    C'.rBoxes ⊆ C.rBoxes := by
  induction C with
  | atom _ => rw [mem_subformulas_atom] at h; subst h; exact Finset.Subset.rfl
  | and C₁ C₂ ih₁ ih₂ | or C₁ C₂ ih₁ ih₂ =>
    simp only [mem_subformulas_and, mem_subformulas_or] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ih₁ h).trans Finset.subset_union_left
    · exact (ih₂ h).trans Finset.subset_union_right
  | dia r C₁ ih =>
    rcases (mem_subformulas_dia _ _ _).1 h with rfl | h
    · exact Finset.Subset.rfl
    · exact ih h
  | box r C₁ ih =>
    rcases (mem_subformulas_box _ _ _).1 h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans (Finset.subset_insert _ _)

theorem LEConcept.rDias_subset_of_mem_subformulas
    [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName]
    {C' C : LEConcept RBox RDia ConceptName} (h : C' ∈ C.subformulas) :
    C'.rDias ⊆ C.rDias := by
  induction C with
  | atom _ => rw [mem_subformulas_atom] at h; subst h; exact Finset.Subset.rfl
  | and C₁ C₂ ih₁ ih₂ | or C₁ C₂ ih₁ ih₂ =>
    simp only [mem_subformulas_and, mem_subformulas_or] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ih₁ h).trans Finset.subset_union_left
    · exact (ih₂ h).trans Finset.subset_union_right
  | dia r C₁ ih =>
    rcases (mem_subformulas_dia _ _ _).1 h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans (Finset.subset_insert _ _)
  | box r C₁ ih =>
    rcases (mem_subformulas_box _ _ _).1 h with rfl | h
    · exact Finset.Subset.rfl
    · exact ih h

end ConceptRoleOccurrences

section ABoxRoleOccurrences

variable {OBJ FEAT RBox RDia ConceptName : Type*}

/-- Box role names appearing in an ABox assertion. -/
@[expose] def LEAssertion.rBoxes [DecidableEq RBox] :
    LEAssertion OBJ FEAT RBox RDia ConceptName → Finset RBox
  | .pos (.rel (.boxRel _ r _)) | .neg (.rel (.boxRel _ r _)) => {r}
  | .pos (.rel (.diaRel _ _ _)) | .neg (.rel (.diaRel _ _ _))
  | .pos (.rel (.incRel _ _)) | .neg (.rel (.incRel _ _)) => ∅
  | .pos (.objMem _ C) | .pos (.featMem _ C)
  | .neg (.objMem _ C) | .neg (.featMem _ C) => C.rBoxes

@[simp] theorem LEAssertion.rBoxes_pos_boxRel [DecidableEq RBox] (a : OBJ) (r : RBox) (x : FEAT) :
    (LEAssertion.pos (.rel (.boxRel a r x)) :
      LEAssertion OBJ FEAT RBox RDia ConceptName).rBoxes = {r} := rfl
@[simp] theorem LEAssertion.rBoxes_pos_diaRel [DecidableEq RBox] (x : FEAT) (r : RDia) (a : OBJ) :
    (LEAssertion.pos (.rel (.diaRel x r a)) :
      LEAssertion OBJ FEAT RBox RDia ConceptName).rBoxes = ∅ := rfl
@[simp] theorem LEAssertion.rBoxes_pos_incRel [DecidableEq RBox] (a : OBJ) (x : FEAT) :
    (LEAssertion.pos (.rel (.incRel a x)) :
      LEAssertion OBJ FEAT RBox RDia ConceptName).rBoxes = ∅ := rfl
@[simp] theorem LEAssertion.rBoxes_pos_objMem [DecidableEq RBox] (a : OBJ)
    (C : LEConcept RBox RDia ConceptName) :
    (LEAssertion.pos (.objMem a C) :
      LEAssertion OBJ FEAT RBox RDia ConceptName).rBoxes = C.rBoxes := rfl
@[simp] theorem LEAssertion.rBoxes_pos_featMem [DecidableEq RBox] (x : FEAT)
    (C : LEConcept RBox RDia ConceptName) :
    (LEAssertion.pos (.featMem x C) :
      LEAssertion OBJ FEAT RBox RDia ConceptName).rBoxes = C.rBoxes := rfl
@[simp] theorem LEAssertion.rBoxes_neg [DecidableEq RBox]
    (α : LEPosAssertion OBJ FEAT RBox RDia ConceptName) :
    (LEAssertion.neg α).rBoxes = (LEAssertion.pos α).rBoxes := by
  cases α with | rel β => cases β <;> rfl | objMem _ _ | featMem _ _ => rfl

/-- Diamond role names appearing in an ABox assertion. -/
@[expose] def LEAssertion.rDias [DecidableEq RDia] :
    LEAssertion OBJ FEAT RBox RDia ConceptName → Finset RDia
  | .pos (.rel (.diaRel _ r _)) | .neg (.rel (.diaRel _ r _)) => {r}
  | .pos (.rel (.boxRel _ _ _)) | .neg (.rel (.boxRel _ _ _))
  | .pos (.rel (.incRel _ _)) | .neg (.rel (.incRel _ _)) => ∅
  | .pos (.objMem _ C) | .pos (.featMem _ C)
  | .neg (.objMem _ C) | .neg (.featMem _ C) => C.rDias

@[simp] theorem LEAssertion.rDias_pos_boxRel [DecidableEq RDia] (a : OBJ) (r : RBox) (x : FEAT) :
    (LEAssertion.pos (.rel (.boxRel a r x)) :
      LEAssertion OBJ FEAT RBox RDia ConceptName).rDias = ∅ := rfl
@[simp] theorem LEAssertion.rDias_pos_diaRel [DecidableEq RDia] (x : FEAT) (r : RDia) (a : OBJ) :
    (LEAssertion.pos (.rel (.diaRel x r a)) :
      LEAssertion OBJ FEAT RBox RDia ConceptName).rDias = {r} := rfl
@[simp] theorem LEAssertion.rDias_pos_incRel [DecidableEq RDia] (a : OBJ) (x : FEAT) :
    (LEAssertion.pos (.rel (.incRel a x)) :
      LEAssertion OBJ FEAT RBox RDia ConceptName).rDias = ∅ := rfl
@[simp] theorem LEAssertion.rDias_pos_objMem [DecidableEq RDia] (a : OBJ)
    (C : LEConcept RBox RDia ConceptName) :
    (LEAssertion.pos (.objMem a C) :
      LEAssertion OBJ FEAT RBox RDia ConceptName).rDias = C.rDias := rfl
@[simp] theorem LEAssertion.rDias_pos_featMem [DecidableEq RDia] (x : FEAT)
    (C : LEConcept RBox RDia ConceptName) :
    (LEAssertion.pos (.featMem x C) :
      LEAssertion OBJ FEAT RBox RDia ConceptName).rDias = C.rDias := rfl
@[simp] theorem LEAssertion.rDias_neg [DecidableEq RDia]
    (α : LEPosAssertion OBJ FEAT RBox RDia ConceptName) :
    (LEAssertion.neg α).rDias = (LEAssertion.pos α).rDias := by
  cases α with | rel β => cases β <;> rfl | objMem _ _ | featMem _ _ => rfl

/-- Box role names occurring anywhere in an ABox `A`. -/
def LEABox.occurringRBoxes [DecidableEq RBox]
    (A : LEABox OBJ FEAT RBox RDia ConceptName) : Finset RBox :=
  A.biUnion LEAssertion.rBoxes

/-- Diamond role names occurring anywhere in an ABox `A`. -/
def LEABox.occurringRDias [DecidableEq RDia]
    (A : LEABox OBJ FEAT RBox RDia ConceptName) : Finset RDia :=
  A.biUnion LEAssertion.rDias

@[simp] theorem LEABox.mem_occurringRBoxes_iff [DecidableEq RBox]
    {A : LEABox OBJ FEAT RBox RDia ConceptName} {r : RBox} :
    r ∈ A.occurringRBoxes ↔ ∃ φ ∈ A, r ∈ φ.rBoxes := Finset.mem_biUnion

@[simp] theorem LEABox.mem_occurringRDias_iff [DecidableEq RDia]
    {A : LEABox OBJ FEAT RBox RDia ConceptName} {r : RDia} :
    r ∈ A.occurringRDias ↔ ∃ φ ∈ A, r ∈ φ.rDias := Finset.mem_biUnion

end ABoxRoleOccurrences

section OpCountHelpers

variable {OBJ FEAT RBox RDia ConceptName : Type*}

private def TableauObj.opCount : TableauObj OBJ RBox RDia ConceptName → ℕ
  | .inl _ => 0
  | .inr (.orig _) => 0
  | .inr (.diaBlackClass _ _) => 1
  | .inr (.diaBlack _ b) => TableauObj.opCount (.inr b) + 1
  | .inr (.dia _ b) => TableauObj.opCount (.inr b) + 1

private lemma TableauObj.orig_eq (a : OBJ) :
    (TableauObj.orig a : TableauObj OBJ RBox RDia ConceptName) = .inr (.orig a) := rfl

private lemma TableauObj.classObj_eq (C : LEConcept RBox RDia ConceptName) :
    (TableauObj.classObj C : TableauObj OBJ RBox RDia ConceptName) = .inl C := rfl

private lemma TableauObj.diaBlack_classObj_eq (r : RBox) (C : LEConcept RBox RDia ConceptName) :
    (TableauObj.diaBlack r (.inl C) : TableauObj OBJ RBox RDia ConceptName) =
      .inr (.diaBlackClass r C) := rfl

private lemma TableauObj.diaBlack_inr_eq (r : RBox) (b : NonClassObj OBJ RBox RDia ConceptName) :
    (TableauObj.diaBlack r (.inr b) : TableauObj OBJ RBox RDia ConceptName) =
      .inr (.diaBlack r b) := rfl

private lemma TableauObj.dia_inr_eq (r : RDia) (b : NonClassObj OBJ RBox RDia ConceptName) :
    (TableauObj.dia r (.inr b) : TableauObj OBJ RBox RDia ConceptName) =
      .inr (.dia r b) := rfl

private lemma TableauObj.opCount_orig (a : OBJ) :
    (TableauObj.orig a : TableauObj OBJ RBox RDia ConceptName).opCount = 0 := by
  simp only [TableauObj.orig_eq, TableauObj.opCount]

private lemma TableauObj.opCount_classObj (C : LEConcept RBox RDia ConceptName) :
    (TableauObj.classObj C : TableauObj OBJ RBox RDia ConceptName).opCount = 0 := by
  simp only [TableauObj.classObj_eq, TableauObj.opCount]

private lemma TableauObj.opCount_diaBlack (r : RBox)
    (b : TableauObj OBJ RBox RDia ConceptName) : (b.diaBlack r).opCount = b.opCount + 1 := by
  rcases b with C | b <;>
    simp only [TableauObj.diaBlack_classObj_eq, TableauObj.diaBlack_inr_eq, TableauObj.opCount]

private lemma TableauObj.opCount_dia_inr (r : RDia)
    (b : NonClassObj OBJ RBox RDia ConceptName) :
    (TableauObj.dia r (.inr b)).opCount = (TableauObj.opCount (.inr b)) + 1 := by
  simp only [TableauObj.dia_inr_eq, TableauObj.opCount]

private lemma TableauObj.opCount_le_depth_diff (b : TableauObj OBJ RBox RDia ConceptName) :
    (b.opCount : ℤ) ≤ b.boxDepth - b.diaDepth := by
  rcases b with C | b
  · simp only [TableauObj.opCount, TableauObj.boxDepth, TableauObj.diaDepth]
    omega
  · induction b with
    | orig _ =>
      simp only [TableauObj.opCount, TableauObj.boxDepth, TableauObj.diaDepth,
        NonClassObj.boxDepth, NonClassObj.diaDepth]
      omega
    | diaBlackClass _ C =>
      simp only [TableauObj.opCount, TableauObj.boxDepth, TableauObj.diaDepth,
        NonClassObj.boxDepth, NonClassObj.diaDepth]
      omega
    | diaBlack _ _ ih | dia _ _ ih =>
      simp only [TableauObj.boxDepth, TableauObj.diaDepth, NonClassObj.boxDepth,
        NonClassObj.diaDepth, TableauObj.opCount] at ih ⊢
      omega

private def TableauFeat.opCount : TableauFeat FEAT RBox RDia ConceptName → ℕ
  | .inl _ => 0
  | .inr (.orig _) => 0
  | .inr (.boxBlackClass _ _) => 1
  | .inr (.boxBlack _ y) => TableauFeat.opCount (.inr y) + 1
  | .inr (.box _ y) => TableauFeat.opCount (.inr y) + 1

private lemma TableauFeat.orig_eq (x : FEAT) :
    (TableauFeat.orig x : TableauFeat FEAT RBox RDia ConceptName) = .inr (.orig x) := rfl

private lemma TableauFeat.classFeat_eq (C : LEConcept RBox RDia ConceptName) :
    (TableauFeat.classFeat C : TableauFeat FEAT RBox RDia ConceptName) = .inl C := rfl

private lemma TableauFeat.boxBlack_classFeat_eq (r : RDia) (C : LEConcept RBox RDia ConceptName) :
    (TableauFeat.boxBlack r (.inl C) : TableauFeat FEAT RBox RDia ConceptName) =
      .inr (.boxBlackClass r C) := rfl

private lemma TableauFeat.boxBlack_inr_eq (r : RDia) (y : NonClassFeat FEAT RBox RDia ConceptName) :
    (TableauFeat.boxBlack r (.inr y) : TableauFeat FEAT RBox RDia ConceptName) =
      .inr (.boxBlack r y) := rfl

private lemma TableauFeat.box_inr_eq (r : RBox) (y : NonClassFeat FEAT RBox RDia ConceptName) :
    (TableauFeat.box r (.inr y) : TableauFeat FEAT RBox RDia ConceptName) =
      .inr (.box r y) := rfl

private lemma TableauFeat.opCount_orig (x : FEAT) :
    (TableauFeat.orig x : TableauFeat FEAT RBox RDia ConceptName).opCount = 0 := by
  simp only [TableauFeat.orig_eq, TableauFeat.opCount]

private lemma TableauFeat.opCount_classFeat (C : LEConcept RBox RDia ConceptName) :
    (TableauFeat.classFeat C : TableauFeat FEAT RBox RDia ConceptName).opCount = 0 := by
  simp only [TableauFeat.classFeat_eq, TableauFeat.opCount]

private lemma TableauFeat.opCount_boxBlack (r : RDia)
    (y : TableauFeat FEAT RBox RDia ConceptName) : (y.boxBlack r).opCount = y.opCount + 1 := by
  rcases y with C | y <;>
    simp only [TableauFeat.boxBlack_classFeat_eq, TableauFeat.boxBlack_inr_eq, TableauFeat.opCount]

private lemma TableauFeat.opCount_box_inr (r : RBox)
    (y : NonClassFeat FEAT RBox RDia ConceptName) :
    (TableauFeat.box r (.inr y)).opCount = (TableauFeat.opCount (.inr y)) + 1 := by
  simp only [TableauFeat.box_inr_eq, TableauFeat.opCount]

private lemma TableauFeat.opCount_le_depth_diff (y : TableauFeat FEAT RBox RDia ConceptName) :
    (y.opCount : ℤ) ≤ y.diaDepth - y.boxDepth := by
  rcases y with C | y
  · simp only [TableauFeat.opCount, TableauFeat.boxDepth, TableauFeat.diaDepth]
    omega
  · induction y with
    | orig _ =>
      simp only [TableauFeat.opCount, TableauFeat.boxDepth, TableauFeat.diaDepth,
        NonClassFeat.boxDepth, NonClassFeat.diaDepth]
      omega
    | boxBlackClass _ C =>
      simp only [TableauFeat.opCount, TableauFeat.boxDepth, TableauFeat.diaDepth,
        NonClassFeat.boxDepth, NonClassFeat.diaDepth]
      omega
    | boxBlack _ _ ih | box _ _ ih =>
      simp only [TableauFeat.boxDepth, TableauFeat.diaDepth, NonClassFeat.boxDepth,
        NonClassFeat.diaDepth, TableauFeat.opCount] at ih ⊢
      omega

end OpCountHelpers

section FiniteEnclosure

variable {OBJ FEAT RBox RDia ConceptName : Type*}
  [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName]

private lemma iterate_subset_self {α : Type*} {f : Finset α → Finset α}
    (hf : ∀ S, S ⊆ f S) (S : Finset α) (k : ℕ) : S ⊆ f^[k] S := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hf _)

private lemma iterate_mono_steps {α : Type*} {f : Finset α → Finset α}
    (hf : ∀ S, S ⊆ f S) (S : Finset α) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    f^[k₁] S ⊆ f^[k₂] S := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact iterate_subset_self hf _ d

/-- One step of closing a concept set under `[r] C` (within `A.boxDepth + 1`) and `⟨r⟩ C`
(within `A.diaDepth + 1`) over role names occurring in `A`. -/
noncomputable def conceptStep (A : LEABox OBJ FEAT RBox RDia ConceptName)
    (S : Finset (LEConcept RBox RDia ConceptName)) :
    Finset (LEConcept RBox RDia ConceptName) := by
  classical
  exact S ∪ ((S ×ˢ A.occurringRBoxes).image fun p ↦ p.1.box p.2).filter
        (fun C ↦ C.boxDepth ≤ A.boxDepth + 1)
    ∪ ((S ×ˢ A.occurringRDias).image fun p ↦ p.1.dia p.2).filter
        (fun C ↦ C.diaDepth ≤ A.diaDepth + 1)

/-- Explicit finite set of concepts reachable during tableau expansion of `A`. -/
noncomputable def conceptUniverse (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    Finset (LEConcept RBox RDia ConceptName) :=
  (conceptStep A)^[A.boxDepth + A.diaDepth + 2] A.occurringConcepts

private lemma subset_conceptStep (A : LEABox OBJ FEAT RBox RDia ConceptName)
    (S : Finset (LEConcept RBox RDia ConceptName)) : S ⊆ conceptStep A S := by
  classical
  exact Finset.subset_union_left.trans Finset.subset_union_left

private lemma occurringConcepts_roles_sub {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {C : LEConcept RBox RDia ConceptName} (hC : C ∈ A.occurringConcepts) :
    (∀ r ∈ C.rBoxes, ∃ φ ∈ A, r ∈ φ.rBoxes) ∧ (∀ r ∈ C.rDias, ∃ φ ∈ A, r ∈ φ.rDias) := by
  rw [LEABox.mem_occurringConcepts_iff] at hC
  obtain ⟨C₀, hsub, ⟨a, hm⟩ | ⟨x, hm⟩ | ⟨a, hm⟩ | ⟨x, hm⟩⟩ := hC
  · exact ⟨fun r hr ↦ ⟨_, hm, LEConcept.rBoxes_subset_of_mem_subformulas hsub hr⟩,
      fun r hr ↦ ⟨_, hm, LEConcept.rDias_subset_of_mem_subformulas hsub hr⟩⟩
  · exact ⟨fun r hr ↦ ⟨_, hm, LEConcept.rBoxes_subset_of_mem_subformulas hsub hr⟩,
      fun r hr ↦ ⟨_, hm, LEConcept.rDias_subset_of_mem_subformulas hsub hr⟩⟩
  · exact ⟨fun r hr ↦ ⟨_, hm, LEConcept.rBoxes_subset_of_mem_subformulas hsub hr⟩,
      fun r hr ↦ ⟨_, hm, LEConcept.rDias_subset_of_mem_subformulas hsub hr⟩⟩
  · exact ⟨fun r hr ↦ ⟨_, hm, LEConcept.rBoxes_subset_of_mem_subformulas hsub hr⟩,
      fun r hr ↦ ⟨_, hm, LEConcept.rDias_subset_of_mem_subformulas hsub hr⟩⟩

private lemma mem_iterate_conceptStep_inv (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    ∀ k C, C ∈ (conceptStep A)^[k] A.occurringConcepts →
      (C.boxDepth ≤ A.boxDepth + 1 ∧ C.diaDepth ≤ A.diaDepth + 1) ∧
      ((∀ r ∈ C.rBoxes, ∃ φ ∈ A, r ∈ φ.rBoxes) ∧
        (∀ r ∈ C.rDias, ∃ φ ∈ A, r ∈ φ.rDias)) ∧
      (∀ C', C' ∈ C.subformulas → C' ∈ (conceptStep A)^[k] A.occurringConcepts) ∧
      C ∈ (conceptStep A)^[C.boxDepth + C.diaDepth] A.occurringConcepts
  | 0, C, hC => by
    dsimp only [Nat.iterate] at hC ⊢
    refine ⟨⟨Nat.le_succ_of_le (LEConcept.boxDepth_le_abox hC),
        Nat.le_succ_of_le (LEConcept.diaDepth_le_abox hC)⟩,
      occurringConcepts_roles_sub hC, fun C' hC' ↦ ?_,
      iterate_subset_self (subset_conceptStep A) _ _ hC⟩
    rw [LEABox.mem_occurringConcepts_iff] at hC ⊢
    obtain ⟨C₀, hsub, hmem⟩ := hC
    exact ⟨C₀, LEConcept.mem_subformulas_trans hC' hsub, hmem⟩
  | k + 1, C, hC => by
    rw [Function.iterate_succ_apply'] at hC
    simp only [conceptStep, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_product] at hC
    rcases hC with (hC | ⟨⟨⟨C₀, r⟩, ⟨hC₀, hr⟩, rfl⟩, hbd⟩) |
        ⟨⟨⟨C₀, r⟩, ⟨hC₀, hr⟩, rfl⟩, hdd⟩
    · obtain ⟨hd, hrl, hsub, hself⟩ := mem_iterate_conceptStep_inv A k C hC
      refine ⟨hd, hrl, fun C' hC' ↦ ?_, hself⟩
      rw [Function.iterate_succ_apply']
      exact subset_conceptStep A _ (hsub C' hC')
    · obtain ⟨hd, hrl, hsub, hself⟩ := mem_iterate_conceptStep_inv A k C₀ hC₀
      refine ⟨⟨hbd, hd.2⟩, ⟨?_, hrl.2⟩, fun C' hC' ↦ ?_, ?_⟩
      · intro r' hr'
        simp only [LEConcept.rBoxes, Finset.mem_insert] at hr'
        rcases hr' with rfl | hr'
        · exact LEABox.mem_occurringRBoxes_iff.1 hr
        · exact hrl.1 r' hr'
      · rw [Function.iterate_succ_apply']
        rcases (LEConcept.mem_subformulas_box C' r C₀).1 hC' with rfl | hC'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨Finset.mem_image.2
              ⟨(C₀, r), Finset.mem_product.2 ⟨hC₀, hr⟩, rfl⟩, hbd⟩))
        · exact subset_conceptStep A _ (hsub C' hC')
      · simp only [LEConcept.boxDepth_box, LEConcept.diaDepth_box]
        have hstep : C₀.box r ∈ conceptStep A ((conceptStep A)^[C₀.boxDepth + C₀.diaDepth]
            A.occurringConcepts) :=
          Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨Finset.mem_image.2
              ⟨(C₀, r), Finset.mem_product.2 ⟨hself, hr⟩, rfl⟩, hbd⟩))
        have heq : C₀.boxDepth + 1 + C₀.diaDepth = C₀.boxDepth + C₀.diaDepth + 1 := by omega
        rw [heq, Function.iterate_succ_apply']
        exact hstep
    · obtain ⟨hd, hrl, hsub, hself⟩ := mem_iterate_conceptStep_inv A k C₀ hC₀
      refine ⟨⟨hd.1, hdd⟩, ⟨hrl.1, ?_⟩, fun C' hC' ↦ ?_, ?_⟩
      · intro r' hr'
        simp only [LEConcept.rDias, Finset.mem_insert] at hr'
        rcases hr' with rfl | hr'
        · exact LEABox.mem_occurringRDias_iff.1 hr
        · exact hrl.2 r' hr'
      · rw [Function.iterate_succ_apply']
        rcases (LEConcept.mem_subformulas_dia C' r C₀).1 hC' with rfl | hC'
        · exact Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨Finset.mem_image.2
              ⟨(C₀, r), Finset.mem_product.2 ⟨hC₀, hr⟩, rfl⟩, hdd⟩)
        · exact subset_conceptStep A _ (hsub C' hC')
      · simp only [LEConcept.boxDepth_dia, LEConcept.diaDepth_dia]
        have hstep : C₀.dia r ∈ conceptStep A ((conceptStep A)^[C₀.boxDepth + C₀.diaDepth]
            A.occurringConcepts) :=
          Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨Finset.mem_image.2
              ⟨(C₀, r), Finset.mem_product.2 ⟨hself, hr⟩, rfl⟩, hdd⟩)
        have heq : C₀.boxDepth + (C₀.diaDepth + 1) = C₀.boxDepth + C₀.diaDepth + 1 := by omega
        rw [heq, Function.iterate_succ_apply']
        exact hstep

/-- Every concept occurring in `A` belongs to `conceptUniverse A`. -/
theorem occurringConcepts_subset_conceptUniverse
    (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    A.occurringConcepts ⊆ conceptUniverse A :=
  iterate_subset_self (subset_conceptStep A) _ _

/-- `conceptUniverse A` is closed under taking subformulas. -/
theorem mem_conceptUniverse_of_mem_subformulas
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {C C' : LEConcept RBox RDia ConceptName} (hC : C ∈ conceptUniverse A)
    (hC' : C' ∈ C.subformulas) : C' ∈ conceptUniverse A :=
  (mem_iterate_conceptStep_inv A _ C hC).2.2.1 C' hC'

/-- Every concept in `conceptUniverse A` has `boxDepth ≤ A.boxDepth + 1`. -/
theorem boxDepth_le_of_mem_conceptUniverse {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {C : LEConcept RBox RDia ConceptName} (hC : C ∈ conceptUniverse A) :
    C.boxDepth ≤ A.boxDepth + 1 :=
  (mem_iterate_conceptStep_inv A _ C hC).1.1

/-- Every concept in `conceptUniverse A` has `diaDepth ≤ A.diaDepth + 1`. -/
theorem diaDepth_le_of_mem_conceptUniverse {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {C : LEConcept RBox RDia ConceptName} (hC : C ∈ conceptUniverse A) :
    C.diaDepth ≤ A.diaDepth + 1 :=
  (mem_iterate_conceptStep_inv A _ C hC).1.2

/-- Every box role in a concept of `conceptUniverse A` occurs in `A`. -/
theorem rBoxes_subset_of_mem_conceptUniverse
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {C : LEConcept RBox RDia ConceptName} (hC : C ∈ conceptUniverse A) :
    C.rBoxes ⊆ A.occurringRBoxes := fun r hr ↦
  LEABox.mem_occurringRBoxes_iff.2 ((mem_iterate_conceptStep_inv A _ C hC).2.1.1 r hr)

/-- Every diamond role in a concept of `conceptUniverse A` occurs in `A`. -/
theorem rDias_subset_of_mem_conceptUniverse
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {C : LEConcept RBox RDia ConceptName} (hC : C ∈ conceptUniverse A) :
    C.rDias ⊆ A.occurringRDias := fun r hr ↦
  LEABox.mem_occurringRDias_iff.2 ((mem_iterate_conceptStep_inv A _ C hC).2.1.2 r hr)

/-- Closure of `conceptUniverse A` under `box r` within the `A.boxDepth + 1` bound. -/
theorem mem_conceptUniverse_box
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {C : LEConcept RBox RDia ConceptName} {r : RBox}
    (hC : C ∈ conceptUniverse A) (hr : ∃ φ ∈ A, r ∈ φ.rBoxes)
    (hbd : C.boxDepth + 1 ≤ A.boxDepth + 1) : C.box r ∈ conceptUniverse A := by
  obtain ⟨hd, _, _, hself⟩ := mem_iterate_conceptStep_inv A _ C hC
  classical
  have hr' : r ∈ A.occurringRBoxes := LEABox.mem_occurringRBoxes_iff.2 hr
  have hstep : C.box r ∈ (conceptStep A)^[C.boxDepth + C.diaDepth + 1] A.occurringConcepts := by
    rw [Function.iterate_succ_apply']
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(C, r), Finset.mem_product.2 ⟨hself, hr'⟩, rfl⟩,
        hbd⟩))
  unfold conceptUniverse
  exact iterate_mono_steps (subset_conceptStep A) A.occurringConcepts
    (k₁ := C.boxDepth + C.diaDepth + 1) (by have := hd.2; omega) hstep

/-- Closure of `conceptUniverse A` under `dia r` within the `A.diaDepth + 1` bound. -/
theorem mem_conceptUniverse_dia
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {C : LEConcept RBox RDia ConceptName} {r : RDia}
    (hC : C ∈ conceptUniverse A) (hr : ∃ φ ∈ A, r ∈ φ.rDias)
    (hdd : C.diaDepth + 1 ≤ A.diaDepth + 1) : C.dia r ∈ conceptUniverse A := by
  obtain ⟨hd, _, _, hself⟩ := mem_iterate_conceptStep_inv A _ C hC
  classical
  have hr' : r ∈ A.occurringRDias := LEABox.mem_occurringRDias_iff.2 hr
  have hstep : C.dia r ∈ (conceptStep A)^[C.boxDepth + C.diaDepth + 1] A.occurringConcepts := by
    rw [Function.iterate_succ_apply']
    exact Finset.mem_union_right _
      (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(C, r), Finset.mem_product.2 ⟨hself, hr'⟩, rfl⟩,
        hdd⟩)
  unfold conceptUniverse
  exact iterate_mono_steps (subset_conceptStep A) A.occurringConcepts
    (k₁ := C.boxDepth + C.diaDepth + 1) (by have := hd.1; omega) hstep

/-- Base object constants for `A`: initial objects in `A` and classifying objects for
`conceptUniverse A`. -/
noncomputable def objBase (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    Finset (TableauObj OBJ RBox RDia ConceptName) := by
  classical
  exact A.occurringObjs.image TableauObj.orig ∪ (conceptUniverse A).image TableauObj.classObj

/-- One step of closing an object set under `♦_r` and `◇_r` within `A`'s depth bounds. -/
noncomputable def objStep (A : LEABox OBJ FEAT RBox RDia ConceptName)
    (S : Finset (TableauObj OBJ RBox RDia ConceptName)) :
    Finset (TableauObj OBJ RBox RDia ConceptName) := by
  classical
  exact S ∪ ((S ×ˢ A.occurringRBoxes).image fun p ↦ p.1.diaBlack p.2).filter
        (fun b ↦ b.boxDepth ≤ (A.boxDepth : ℤ) + 1)
    ∪ ((S ×ˢ A.occurringRDias).image fun p ↦ p.1.dia p.2).filter
        (fun b ↦ -(A.diaDepth : ℤ) - 1 ≤ b.diaDepth)

/-- Explicit finite set of object constants reachable during tableau expansion of `A`. -/
noncomputable def objUniverse (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    Finset (TableauObj OBJ RBox RDia ConceptName) :=
  (objStep A)^[A.boxDepth + A.diaDepth + 2] (objBase A)

private lemma subset_objStep (A : LEABox OBJ FEAT RBox RDia ConceptName)
    (S : Finset (TableauObj OBJ RBox RDia ConceptName)) : S ⊆ objStep A S := by
  classical
  exact Finset.subset_union_left.trans Finset.subset_union_left

private lemma mem_iterate_objStep_inv (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    ∀ k b, b ∈ (objStep A)^[k] (objBase A) →
      (b.boxDepth ≤ (A.boxDepth : ℤ) + 1 ∧ -(A.diaDepth : ℤ) - 1 ≤ b.diaDepth) ∧
      b ∈ (objStep A)^[b.opCount] (objBase A) ∧
      (∀ C, b = TableauObj.classObj C → C ∈ conceptUniverse A)
  | 0, b, hb => by
    classical
    simp only [Nat.iterate, objBase, Finset.mem_union, Finset.mem_image] at hb
    rcases hb with ⟨a, ha, rfl⟩ | ⟨C, hC, rfl⟩
    · refine ⟨⟨by simp; omega, by simp⟩, ?_,
        fun C h ↦ absurd h (TableauObj.orig_ne_classObj _ _)⟩
      simp only [TableauObj.opCount_orig, Nat.iterate]
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨a, ha, rfl⟩)
    · have hd := diaDepth_le_of_mem_conceptUniverse hC
      refine ⟨⟨by simp; omega, by simp; omega⟩, ?_, fun C' h ↦ ?_⟩
      · simp only [TableauObj.opCount_classObj, Nat.iterate]
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨C, hC, rfl⟩)
      · rw [TableauObj.classObj_inj.1 h.symm]; exact hC
  | k + 1, b, hb => by
    classical
    rw [Function.iterate_succ_apply'] at hb
    simp only [objStep, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_product] at hb
    rcases hb with (hb | ⟨⟨⟨b₀, r⟩, ⟨hb₀, hr⟩, rfl⟩, hbd⟩) | ⟨⟨⟨b₀, r⟩, ⟨hb₀, hr⟩, rfl⟩, hdd⟩
    · exact mem_iterate_objStep_inv A k b hb
    · obtain ⟨hd, hself, _⟩ := mem_iterate_objStep_inv A k b₀ hb₀
      refine ⟨⟨hbd, by simpa using hd.2⟩, ?_, fun C h ↦
        absurd h (TableauObj.diaBlack_ne_classObj _ _ _)⟩
      rw [TableauObj.opCount_diaBlack, Function.iterate_succ_apply']
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_image.2
          ⟨(b₀, r), Finset.mem_product.2 ⟨hself, hr⟩, rfl⟩, hbd⟩))
    · obtain ⟨hd, hself, hcls⟩ := mem_iterate_objStep_inv A k b₀ hb₀
      refine ⟨⟨by simpa using hd.1, hdd⟩, ?_, fun C h ↦ ?_⟩
      · rcases b₀ with C₀ | b₀
        · have hC₀ : C₀ ∈ conceptUniverse A := hcls C₀ rfl
          have hdia : C₀.dia r ∈ conceptUniverse A := by
            refine mem_conceptUniverse_dia hC₀ (LEABox.mem_occurringRDias_iff.1 hr) ?_
            change -(A.diaDepth : ℤ) - 1 ≤ ((TableauObj.classObj C₀).dia r).diaDepth at hdd
            simp only [TableauObj.dia_classObj, TableauObj.diaDepth_classObj,
              LEConcept.diaDepth_dia] at hdd
            omega
          change (TableauObj.classObj C₀).dia r ∈
            (objStep A)^[((TableauObj.classObj C₀).dia r).opCount] (objBase A)
          rw [TableauObj.dia_classObj]
          simp only [TableauObj.opCount_classObj, Nat.iterate]
          exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hdia, rfl⟩)
        · let b' : TableauObj OBJ RBox RDia ConceptName := .inr b₀
          rw [TableauObj.opCount_dia_inr, Function.iterate_succ_apply']
          exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨(b', r), Finset.mem_product.2 ⟨hself, hr⟩, rfl⟩, hdd⟩)
      · rcases b₀ with C₀ | b₀
        · change (TableauObj.classObj C₀).dia r = TableauObj.classObj C at h
          rw [TableauObj.dia_classObj, TableauObj.classObj_inj] at h
          subst h
          have hC₀ : C₀ ∈ conceptUniverse A := hcls C₀ rfl
          refine mem_conceptUniverse_dia hC₀ (LEABox.mem_occurringRDias_iff.1 hr) ?_
          change -(A.diaDepth : ℤ) - 1 ≤ ((TableauObj.classObj C₀).dia r).diaDepth at hdd
          simp only [TableauObj.dia_classObj, TableauObj.diaDepth_classObj,
            LEConcept.diaDepth_dia] at hdd
          omega
        · exact False.elim (by cases h)

theorem orig_mem_objUniverse_of_mem_occurringObjs
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {a : OBJ} (ha : ∃ φ ∈ A, a ∈ φ.objs) : TableauObj.orig a ∈ objUniverse A := by
  classical
  have ha' : a ∈ A.occurringObjs := LEABox.mem_occurringObjs_iff.2 ha
  exact iterate_subset_self (subset_objStep A) (objBase A) _
    (Finset.mem_union_left _ (Finset.mem_image.2 ⟨a, ha', rfl⟩))

theorem classObj_mem_objUniverse {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {C : LEConcept RBox RDia ConceptName} (hC : C ∈ conceptUniverse A) :
    TableauObj.classObj C ∈ objUniverse A := by
  classical
  exact iterate_subset_self (subset_objStep A) (objBase A) _
    (Finset.mem_union_right _ (Finset.mem_image.2 ⟨C, hC, rfl⟩))

theorem classObj_mem_objUniverse_iff {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {C : LEConcept RBox RDia ConceptName} :
    TableauObj.classObj C ∈ objUniverse A ↔ C ∈ conceptUniverse A :=
  ⟨fun h ↦ (mem_iterate_objStep_inv A _ _ h).2.2 C rfl, classObj_mem_objUniverse⟩

theorem boxDepth_le_of_mem_objUniverse {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {b : TableauObj OBJ RBox RDia ConceptName} (hb : b ∈ objUniverse A) :
    b.boxDepth ≤ (A.boxDepth : ℤ) + 1 :=
  (mem_iterate_objStep_inv A _ b hb).1.1

theorem diaDepth_ge_of_mem_objUniverse {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {b : TableauObj OBJ RBox RDia ConceptName} (hb : b ∈ objUniverse A) :
    -(A.diaDepth : ℤ) - 1 ≤ b.diaDepth :=
  (mem_iterate_objStep_inv A _ b hb).1.2

theorem mem_objUniverse_diaBlack
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {b : TableauObj OBJ RBox RDia ConceptName} {r : RBox}
    (hb : b ∈ objUniverse A) (hr : ∃ φ ∈ A, r ∈ φ.rBoxes)
    (hbd : (b.diaBlack r).boxDepth ≤ (A.boxDepth : ℤ) + 1) :
    b.diaBlack r ∈ objUniverse A := by
  obtain ⟨hd, hself, _⟩ := mem_iterate_objStep_inv A _ b hb
  classical
  have hr' : r ∈ A.occurringRBoxes := LEABox.mem_occurringRBoxes_iff.2 hr
  have hop : (b.diaBlack r).opCount ≤ A.boxDepth + A.diaDepth + 2 := by
    have := (b.diaBlack r).opCount_le_depth_diff
    simp only [TableauObj.diaDepth_diaBlack] at this
    omega
  rw [TableauObj.opCount_diaBlack] at hop
  have hstep : b.diaBlack r ∈ (objStep A)^[b.opCount + 1] (objBase A) := by
    rw [Function.iterate_succ_apply']
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(b, r), Finset.mem_product.2 ⟨hself, hr'⟩, rfl⟩,
        hbd⟩))
  exact iterate_mono_steps (subset_objStep A) (objBase A) hop hstep

theorem mem_objUniverse_dia
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {b : TableauObj OBJ RBox RDia ConceptName} {r : RDia}
    (hb : b ∈ objUniverse A) (hr : ∃ φ ∈ A, r ∈ φ.rDias)
    (hdd : -(A.diaDepth : ℤ) - 1 ≤ (b.dia r).diaDepth) :
    b.dia r ∈ objUniverse A := by
  obtain ⟨hd, hself, hcls⟩ := mem_iterate_objStep_inv A _ b hb
  classical
  have hr' : r ∈ A.occurringRDias := LEABox.mem_occurringRDias_iff.2 hr
  rcases b with C₀ | b₀
  · change (TableauObj.classObj C₀).dia r ∈ objUniverse A
    rw [TableauObj.dia_classObj]
    refine classObj_mem_objUniverse (mem_conceptUniverse_dia (hcls C₀ rfl) hr ?_)
    change -(A.diaDepth : ℤ) - 1 ≤ ((TableauObj.classObj C₀).dia r).diaDepth at hdd
    simp only [TableauObj.dia_classObj, TableauObj.diaDepth_classObj,
      LEConcept.diaDepth_dia] at hdd
    omega
  · have hop : (TableauObj.dia r (.inr b₀)).opCount ≤ A.boxDepth + A.diaDepth + 2 := by
      have := (TableauObj.dia r (.inr b₀)).opCount_le_depth_diff
      simp only [TableauObj.boxDepth_dia] at this
      omega
    rw [TableauObj.opCount_dia_inr] at hop
    have hstep : TableauObj.dia r (.inr b₀) ∈
        (objStep A)^[(TableauObj.opCount (.inr b₀)) + 1] (objBase A) := by
      rw [Function.iterate_succ_apply']
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_image.2
        ⟨(Sum.inr b₀, r), Finset.mem_product.2 ⟨hself, hr'⟩, rfl⟩, hdd⟩)
    exact iterate_mono_steps (subset_objStep A) (objBase A) hop hstep

private lemma of_diaBlack_mem_iterate_objStep (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    ∀ k b r, k ≤ A.boxDepth + A.diaDepth + 2 →
      b.diaBlack r ∈ (objStep A)^[k] (objBase A) →
        b ∈ objUniverse A ∧ (∃ φ ∈ A, r ∈ φ.rBoxes)
  | 0, b, r, _, h => by
    classical
    simp only [Nat.iterate, objBase, Finset.mem_union, Finset.mem_image] at h
    rcases h with ⟨a, _, ha⟩ | ⟨C, _, hC⟩
    · exact False.elim (TableauObj.orig_ne_diaBlack _ _ _ ha)
    · exact False.elim (TableauObj.classObj_ne_diaBlack _ _ _ hC)
  | k + 1, b, r, hk, h => by
    classical
    rw [Function.iterate_succ_apply'] at h
    simp only [objStep, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_product] at h
    rcases h with (h | ⟨⟨⟨b₀, r₀⟩, ⟨hb₀, hr₀⟩, heq⟩, _⟩) | ⟨⟨⟨b₀, r₀⟩, _, heq⟩, _⟩
    · exact of_diaBlack_mem_iterate_objStep A k b r (Nat.le_of_succ_le hk) h
    · obtain ⟨rfl, rfl⟩ := TableauObj.diaBlack_inj.1 heq
      exact ⟨iterate_mono_steps (subset_objStep A) (objBase A) (Nat.le_of_succ_le hk) hb₀,
        LEABox.mem_occurringRBoxes_iff.1 hr₀⟩
    · exact False.elim (TableauObj.dia_ne_diaBlack _ _ _ _ heq)

theorem of_diaBlack_mem_objUniverse
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {b : TableauObj OBJ RBox RDia ConceptName} {r : RBox}
    (h : b.diaBlack r ∈ objUniverse A) : b ∈ objUniverse A ∧ r ∈ A.occurringRBoxes := by
  have res := of_diaBlack_mem_iterate_objStep A _ b r le_rfl h
  exact ⟨res.1, LEABox.mem_occurringRBoxes_iff.2 res.2⟩

private lemma of_dia_mem_iterate_objStep (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    ∀ k b r, k ≤ A.boxDepth + A.diaDepth + 2 →
      b.dia r ∈ (objStep A)^[k] (objBase A) →
        b ∈ objUniverse A ∧ (∃ φ ∈ A, r ∈ φ.rDias)
  | 0, b, r, _, h => by
    classical
    simp only [Nat.iterate, objBase, Finset.mem_union, Finset.mem_image] at h
    rcases h with ⟨a, _, ha⟩ | ⟨C, hC, hEq⟩
    · exact False.elim (TableauObj.orig_ne_dia _ _ _ ha)
    · rcases b with C₀ | b₀
      · change TableauObj.classObj C = (TableauObj.classObj C₀).dia r at hEq
        rw [TableauObj.dia_classObj, TableauObj.classObj_inj] at hEq
        subst hEq
        exact ⟨classObj_mem_objUniverse (mem_conceptUniverse_of_mem_subformulas hC (by simp)),
          LEABox.mem_occurringRDias_iff.1 (rDias_subset_of_mem_conceptUniverse hC (by simp))⟩
      · exact False.elim (by cases hEq)
  | k + 1, b, r, hk, h => by
    classical
    rw [Function.iterate_succ_apply'] at h
    simp only [objStep, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_product] at h
    rcases h with (h | ⟨⟨⟨b₀, r₀⟩, _, heq⟩, _⟩) | ⟨⟨⟨b₀, r₀⟩, ⟨hb₀, hr₀⟩, heq⟩, _⟩
    · exact of_dia_mem_iterate_objStep A k b r (Nat.le_of_succ_le hk) h
    · exact False.elim (TableauObj.diaBlack_ne_dia _ _ _ _ heq)
    · obtain ⟨rfl, rfl⟩ := TableauObj.dia_inj.1 heq
      exact ⟨iterate_mono_steps (subset_objStep A) (objBase A) (Nat.le_of_succ_le hk) hb₀,
        LEABox.mem_occurringRDias_iff.1 hr₀⟩

theorem of_dia_mem_objUniverse
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {b : TableauObj OBJ RBox RDia ConceptName} {r : RDia}
    (h : b.dia r ∈ objUniverse A) : b ∈ objUniverse A ∧ r ∈ A.occurringRDias := by
  have res := of_dia_mem_iterate_objStep A _ b r le_rfl h
  exact ⟨res.1, LEABox.mem_occurringRDias_iff.2 res.2⟩

/-- Base feature constants for `A`: initial features in `A` and classifying features for
`conceptUniverse A`. -/
noncomputable def featBase (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    Finset (TableauFeat FEAT RBox RDia ConceptName) := by
  classical
  exact A.occurringFeats.image TableauFeat.orig ∪ (conceptUniverse A).image TableauFeat.classFeat

/-- One step of closing a feature set under `■_r` and `□_r` within `A`'s depth bounds. -/
noncomputable def featStep (A : LEABox OBJ FEAT RBox RDia ConceptName)
    (S : Finset (TableauFeat FEAT RBox RDia ConceptName)) :
    Finset (TableauFeat FEAT RBox RDia ConceptName) := by
  classical
  exact S ∪ ((S ×ˢ A.occurringRDias).image fun p ↦ p.1.boxBlack p.2).filter
        (fun y ↦ y.diaDepth ≤ (A.diaDepth : ℤ) + 1)
    ∪ ((S ×ˢ A.occurringRBoxes).image fun p ↦ p.1.box p.2).filter
        (fun y ↦ -(A.boxDepth : ℤ) - 1 ≤ y.boxDepth)

/-- Explicit finite set of feature constants reachable during tableau expansion of `A`. -/
noncomputable def featUniverse (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    Finset (TableauFeat FEAT RBox RDia ConceptName) :=
  (featStep A)^[A.boxDepth + A.diaDepth + 2] (featBase A)

private lemma subset_featStep (A : LEABox OBJ FEAT RBox RDia ConceptName)
    (S : Finset (TableauFeat FEAT RBox RDia ConceptName)) : S ⊆ featStep A S := by
  classical
  exact Finset.subset_union_left.trans Finset.subset_union_left

private lemma mem_iterate_featStep_inv (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    ∀ k y, y ∈ (featStep A)^[k] (featBase A) →
      (-(A.boxDepth : ℤ) - 1 ≤ y.boxDepth ∧ y.diaDepth ≤ (A.diaDepth : ℤ) + 1) ∧
      y ∈ (featStep A)^[y.opCount] (featBase A) ∧
      (∀ C, y = TableauFeat.classFeat C → C ∈ conceptUniverse A)
  | 0, y, hy => by
    classical
    simp only [Nat.iterate, featBase, Finset.mem_union, Finset.mem_image] at hy
    rcases hy with ⟨x, hx, rfl⟩ | ⟨C, hC, rfl⟩
    · refine ⟨⟨by simp, by simp; omega⟩, ?_,
        fun C h ↦ absurd h (TableauFeat.orig_ne_classFeat _ _)⟩
      simp only [TableauFeat.opCount_orig, Nat.iterate]
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, hx, rfl⟩)
    · have hd := boxDepth_le_of_mem_conceptUniverse hC
      refine ⟨⟨by simp; omega, by simp; omega⟩, ?_, fun C' h ↦ ?_⟩
      · simp only [TableauFeat.opCount_classFeat, Nat.iterate]
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨C, hC, rfl⟩)
      · rw [TableauFeat.classFeat_inj.1 h.symm]; exact hC
  | k + 1, y, hy => by
    classical
    rw [Function.iterate_succ_apply'] at hy
    simp only [featStep, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_product] at hy
    rcases hy with (hy | ⟨⟨⟨y₀, r⟩, ⟨hy₀, hr⟩, rfl⟩, hdd⟩) | ⟨⟨⟨y₀, r⟩, ⟨hy₀, hr⟩, rfl⟩, hbd⟩
    · exact mem_iterate_featStep_inv A k y hy
    · obtain ⟨hd, hself, _⟩ := mem_iterate_featStep_inv A k y₀ hy₀
      refine ⟨⟨by simpa using hd.1, hdd⟩, ?_, fun C h ↦
        absurd h (TableauFeat.boxBlack_ne_classFeat _ _ _)⟩
      rw [TableauFeat.opCount_boxBlack, Function.iterate_succ_apply']
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_image.2
          ⟨(y₀, r), Finset.mem_product.2 ⟨hself, hr⟩, rfl⟩, hdd⟩))
    · obtain ⟨hd, hself, hcls⟩ := mem_iterate_featStep_inv A k y₀ hy₀
      refine ⟨⟨hbd, by simpa using hd.2⟩, ?_, fun C h ↦ ?_⟩
      · rcases y₀ with C₀ | y₀
        · have hC₀ : C₀ ∈ conceptUniverse A := hcls C₀ rfl
          have hbox : C₀.box r ∈ conceptUniverse A := by
            refine mem_conceptUniverse_box hC₀ (LEABox.mem_occurringRBoxes_iff.1 hr) ?_
            change -(A.boxDepth : ℤ) - 1 ≤ ((TableauFeat.classFeat C₀).box r).boxDepth at hbd
            simp only [TableauFeat.box_classFeat, TableauFeat.boxDepth_classFeat,
              LEConcept.boxDepth_box] at hbd
            omega
          change (TableauFeat.classFeat C₀).box r ∈
            (featStep A)^[((TableauFeat.classFeat C₀).box r).opCount] (featBase A)
          rw [TableauFeat.box_classFeat]
          simp only [TableauFeat.opCount_classFeat, Nat.iterate]
          exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hbox, rfl⟩)
        · let y' : TableauFeat FEAT RBox RDia ConceptName := .inr y₀
          rw [TableauFeat.opCount_box_inr, Function.iterate_succ_apply']
          exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_image.2
            ⟨(y', r), Finset.mem_product.2 ⟨hself, hr⟩, rfl⟩, hbd⟩)
      · rcases y₀ with C₀ | y₀
        · change (TableauFeat.classFeat C₀).box r = TableauFeat.classFeat C at h
          rw [TableauFeat.box_classFeat, TableauFeat.classFeat_inj] at h
          subst h
          have hC₀ : C₀ ∈ conceptUniverse A := hcls C₀ rfl
          refine mem_conceptUniverse_box hC₀ (LEABox.mem_occurringRBoxes_iff.1 hr) ?_
          change -(A.boxDepth : ℤ) - 1 ≤ ((TableauFeat.classFeat C₀).box r).boxDepth at hbd
          simp only [TableauFeat.box_classFeat, TableauFeat.boxDepth_classFeat,
            LEConcept.boxDepth_box] at hbd
          omega
        · exact False.elim (by cases h)

theorem orig_mem_featUniverse_of_mem_occurringFeats
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {x : FEAT} (hx : ∃ φ ∈ A, x ∈ φ.feats) : TableauFeat.orig x ∈ featUniverse A := by
  classical
  have hx' : x ∈ A.occurringFeats := LEABox.mem_occurringFeats_iff.2 hx
  exact iterate_subset_self (subset_featStep A) (featBase A) _
    (Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, hx', rfl⟩))

theorem classFeat_mem_featUniverse {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {C : LEConcept RBox RDia ConceptName} (hC : C ∈ conceptUniverse A) :
    TableauFeat.classFeat C ∈ featUniverse A := by
  classical
  exact iterate_subset_self (subset_featStep A) (featBase A) _
    (Finset.mem_union_right _ (Finset.mem_image.2 ⟨C, hC, rfl⟩))

theorem classFeat_mem_featUniverse_iff {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {C : LEConcept RBox RDia ConceptName} :
    TableauFeat.classFeat C ∈ featUniverse A ↔ C ∈ conceptUniverse A :=
  ⟨fun h ↦ (mem_iterate_featStep_inv A _ _ h).2.2 C rfl, classFeat_mem_featUniverse⟩

theorem boxDepth_ge_of_mem_featUniverse {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {y : TableauFeat FEAT RBox RDia ConceptName} (hy : y ∈ featUniverse A) :
    -(A.boxDepth : ℤ) - 1 ≤ y.boxDepth :=
  (mem_iterate_featStep_inv A _ y hy).1.1

theorem diaDepth_le_of_mem_featUniverse {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {y : TableauFeat FEAT RBox RDia ConceptName} (hy : y ∈ featUniverse A) :
    y.diaDepth ≤ (A.diaDepth : ℤ) + 1 :=
  (mem_iterate_featStep_inv A _ y hy).1.2

theorem mem_featUniverse_boxBlack
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {y : TableauFeat FEAT RBox RDia ConceptName} {r : RDia}
    (hy : y ∈ featUniverse A) (hr : ∃ φ ∈ A, r ∈ φ.rDias)
    (hdd : (y.boxBlack r).diaDepth ≤ (A.diaDepth : ℤ) + 1) :
    y.boxBlack r ∈ featUniverse A := by
  obtain ⟨hd, hself, _⟩ := mem_iterate_featStep_inv A _ y hy
  classical
  have hr' : r ∈ A.occurringRDias := LEABox.mem_occurringRDias_iff.2 hr
  have hop : (y.boxBlack r).opCount ≤ A.boxDepth + A.diaDepth + 2 := by
    have := (y.boxBlack r).opCount_le_depth_diff
    simp only [TableauFeat.boxDepth_boxBlack] at this
    omega
  rw [TableauFeat.opCount_boxBlack] at hop
  have hstep : y.boxBlack r ∈ (featStep A)^[y.opCount + 1] (featBase A) := by
    rw [Function.iterate_succ_apply']
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(y, r), Finset.mem_product.2 ⟨hself, hr'⟩, rfl⟩,
        hdd⟩))
  exact iterate_mono_steps (subset_featStep A) (featBase A) hop hstep

theorem mem_featUniverse_box
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {y : TableauFeat FEAT RBox RDia ConceptName} {r : RBox}
    (hy : y ∈ featUniverse A) (hr : ∃ φ ∈ A, r ∈ φ.rBoxes)
    (hbd : -(A.boxDepth : ℤ) - 1 ≤ (y.box r).boxDepth) :
    y.box r ∈ featUniverse A := by
  obtain ⟨hd, hself, hcls⟩ := mem_iterate_featStep_inv A _ y hy
  classical
  have hr' : r ∈ A.occurringRBoxes := LEABox.mem_occurringRBoxes_iff.2 hr
  rcases y with C₀ | y₀
  · change (TableauFeat.classFeat C₀).box r ∈ featUniverse A
    rw [TableauFeat.box_classFeat]
    refine classFeat_mem_featUniverse (mem_conceptUniverse_box (hcls C₀ rfl) hr ?_)
    change -(A.boxDepth : ℤ) - 1 ≤ ((TableauFeat.classFeat C₀).box r).boxDepth at hbd
    simp only [TableauFeat.box_classFeat, TableauFeat.boxDepth_classFeat,
      LEConcept.boxDepth_box] at hbd
    omega
  · have hop : (TableauFeat.box r (.inr y₀)).opCount ≤ A.boxDepth + A.diaDepth + 2 := by
      have := (TableauFeat.box r (.inr y₀)).opCount_le_depth_diff
      simp only [TableauFeat.diaDepth_box] at this
      omega
    rw [TableauFeat.opCount_box_inr] at hop
    have hstep : TableauFeat.box r (.inr y₀) ∈
        (featStep A)^[(TableauFeat.opCount (.inr y₀)) + 1] (featBase A) := by
      rw [Function.iterate_succ_apply']
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_image.2
        ⟨(Sum.inr y₀, r), Finset.mem_product.2 ⟨hself, hr'⟩, rfl⟩, hbd⟩)
    exact iterate_mono_steps (subset_featStep A) (featBase A) hop hstep

private lemma of_boxBlack_mem_iterate_featStep (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    ∀ k y r, k ≤ A.boxDepth + A.diaDepth + 2 →
      y.boxBlack r ∈ (featStep A)^[k] (featBase A) →
        y ∈ featUniverse A ∧ (∃ φ ∈ A, r ∈ φ.rDias)
  | 0, y, r, _, h => by
    classical
    simp only [Nat.iterate, featBase, Finset.mem_union, Finset.mem_image] at h
    rcases h with ⟨x, _, hx⟩ | ⟨C, _, hC⟩
    · exact False.elim (TableauFeat.orig_ne_boxBlack _ _ _ hx)
    · exact False.elim (TableauFeat.classFeat_ne_boxBlack _ _ _ hC)
  | k + 1, y, r, hk, h => by
    classical
    rw [Function.iterate_succ_apply'] at h
    simp only [featStep, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_product] at h
    rcases h with (h | ⟨⟨⟨y₀, r₀⟩, ⟨hy₀, hr₀⟩, heq⟩, _⟩) | ⟨⟨⟨y₀, r₀⟩, _, heq⟩, _⟩
    · exact of_boxBlack_mem_iterate_featStep A k y r (Nat.le_of_succ_le hk) h
    · obtain ⟨rfl, rfl⟩ := TableauFeat.boxBlack_inj.1 heq
      exact ⟨iterate_mono_steps (subset_featStep A) (featBase A) (Nat.le_of_succ_le hk) hy₀,
        LEABox.mem_occurringRDias_iff.1 hr₀⟩
    · exact False.elim (TableauFeat.box_ne_boxBlack _ _ _ _ heq)

theorem of_boxBlack_mem_featUniverse
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {y : TableauFeat FEAT RBox RDia ConceptName} {r : RDia}
    (h : y.boxBlack r ∈ featUniverse A) : y ∈ featUniverse A ∧ r ∈ A.occurringRDias := by
  have res := of_boxBlack_mem_iterate_featStep A _ y r le_rfl h
  exact ⟨res.1, LEABox.mem_occurringRDias_iff.2 res.2⟩

private lemma of_box_mem_iterate_featStep (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    ∀ k y r, k ≤ A.boxDepth + A.diaDepth + 2 →
      y.box r ∈ (featStep A)^[k] (featBase A) →
        y ∈ featUniverse A ∧ (∃ φ ∈ A, r ∈ φ.rBoxes)
  | 0, y, r, _, h => by
    classical
    simp only [Nat.iterate, featBase, Finset.mem_union, Finset.mem_image] at h
    rcases h with ⟨x, _, hx⟩ | ⟨C, hC, hEq⟩
    · exact False.elim (TableauFeat.orig_ne_box _ _ _ hx)
    · rcases y with C₀ | y₀
      · change TableauFeat.classFeat C = (TableauFeat.classFeat C₀).box r at hEq
        rw [TableauFeat.box_classFeat, TableauFeat.classFeat_inj] at hEq
        subst hEq
        exact ⟨classFeat_mem_featUniverse (mem_conceptUniverse_of_mem_subformulas hC (by simp)),
          LEABox.mem_occurringRBoxes_iff.1 (rBoxes_subset_of_mem_conceptUniverse hC (by simp))⟩
      · exact False.elim (by cases hEq)
  | k + 1, y, r, hk, h => by
    classical
    rw [Function.iterate_succ_apply'] at h
    simp only [featStep, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_product] at h
    rcases h with (h | ⟨⟨⟨y₀, r₀⟩, _, heq⟩, _⟩) | ⟨⟨⟨y₀, r₀⟩, ⟨hy₀, hr₀⟩, heq⟩, _⟩
    · exact of_box_mem_iterate_featStep A k y r (Nat.le_of_succ_le hk) h
    · exact False.elim (TableauFeat.boxBlack_ne_box _ _ _ _ heq)
    · obtain ⟨rfl, rfl⟩ := TableauFeat.box_inj.1 heq
      exact ⟨iterate_mono_steps (subset_featStep A) (featBase A) (Nat.le_of_succ_le hk) hy₀,
        LEABox.mem_occurringRBoxes_iff.1 hr₀⟩

theorem of_box_mem_featUniverse
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {y : TableauFeat FEAT RBox RDia ConceptName} {r : RBox}
    (h : y.box r ∈ featUniverse A) : y ∈ featUniverse A ∧ r ∈ A.occurringRBoxes := by
  have res := of_box_mem_iterate_featStep A _ y r le_rfl h
  exact ⟨res.1, LEABox.mem_occurringRBoxes_iff.2 res.2⟩

/-- Finite set of tableau relational terms built from `objUniverse A`, `featUniverse A`, and
roles occurring in `A`. -/
noncomputable def relTermUniverse (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    Finset (LERelTerm (TableauObj OBJ RBox RDia ConceptName)
      (TableauFeat FEAT RBox RDia ConceptName) RBox RDia) := by
  classical
  exact ((objUniverse A) ×ˢ (A.occurringRBoxes ×ˢ (featUniverse A))).image
      (fun p ↦ .boxRel p.1 p.2.1 p.2.2) ∪
    ((featUniverse A) ×ˢ (A.occurringRDias ×ˢ (objUniverse A))).image
      (fun p ↦ .diaRel p.1 p.2.1 p.2.2) ∪
    ((objUniverse A) ×ˢ (featUniverse A)).image (fun p ↦ .incRel p.1 p.2)

/-- Finite set of positive tableau assertions built over `objUniverse A`, `featUniverse A`, and
`conceptUniverse A`. -/
noncomputable def posAssertionUniverse (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    Finset (LEPosAssertion (TableauObj OBJ RBox RDia ConceptName)
      (TableauFeat FEAT RBox RDia ConceptName) RBox RDia ConceptName) := by
  classical
  exact (relTermUniverse A).image .rel ∪
    ((objUniverse A) ×ˢ (conceptUniverse A)).image (fun p ↦ .objMem p.1 p.2) ∪
    ((featUniverse A) ×ˢ (conceptUniverse A)).image (fun p ↦ .featMem p.1 p.2)

/-- Explicit finite universe of all tableau assertions reachable from `embedABox A`. -/
noncomputable def tableauUniverse (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    TableauABox OBJ FEAT RBox RDia ConceptName := by
  classical
  exact (posAssertionUniverse A).image .pos ∪ (posAssertionUniverse A).image .neg

/-- Specification of membership in `tableauUniverse A`. -/
@[expose] def AssertionInUniverse (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    LEAssertion (TableauObj OBJ RBox RDia ConceptName)
      (TableauFeat FEAT RBox RDia ConceptName) RBox RDia ConceptName → Prop
  | .pos (.rel (.boxRel b r y)) | .neg (.rel (.boxRel b r y)) =>
      b ∈ objUniverse A ∧ (∃ φ ∈ A, r ∈ φ.rBoxes) ∧ y ∈ featUniverse A
  | .pos (.rel (.diaRel y r b)) | .neg (.rel (.diaRel y r b)) =>
      y ∈ featUniverse A ∧ (∃ φ ∈ A, r ∈ φ.rDias) ∧ b ∈ objUniverse A
  | .pos (.rel (.incRel b y)) | .neg (.rel (.incRel b y)) =>
      b ∈ objUniverse A ∧ y ∈ featUniverse A
  | .pos (.objMem b C) | .neg (.objMem b C) => b ∈ objUniverse A ∧ C ∈ conceptUniverse A
  | .pos (.featMem y C) | .neg (.featMem y C) => y ∈ featUniverse A ∧ C ∈ conceptUniverse A

@[simp] theorem assertionInUniverse_pos_boxRel {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {b : TableauObj OBJ RBox RDia ConceptName} {r : RBox}
    {y : TableauFeat FEAT RBox RDia ConceptName} :
    AssertionInUniverse A (.pos (.rel (.boxRel b r y))) ↔
      b ∈ objUniverse A ∧ (∃ φ ∈ A, r ∈ φ.rBoxes) ∧ y ∈ featUniverse A := Iff.rfl
@[simp] theorem assertionInUniverse_pos_diaRel {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {y : TableauFeat FEAT RBox RDia ConceptName} {r : RDia}
    {b : TableauObj OBJ RBox RDia ConceptName} :
    AssertionInUniverse A (.pos (.rel (.diaRel y r b))) ↔
      y ∈ featUniverse A ∧ (∃ φ ∈ A, r ∈ φ.rDias) ∧ b ∈ objUniverse A := Iff.rfl
@[simp] theorem assertionInUniverse_pos_incRel {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {b : TableauObj OBJ RBox RDia ConceptName}
    {y : TableauFeat FEAT RBox RDia ConceptName} :
    AssertionInUniverse A (.pos (.rel (.incRel b y))) ↔
      b ∈ objUniverse A ∧ y ∈ featUniverse A := Iff.rfl
@[simp] theorem assertionInUniverse_pos_objMem {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {b : TableauObj OBJ RBox RDia ConceptName} {C : LEConcept RBox RDia ConceptName} :
    AssertionInUniverse A (.pos (.objMem b C)) ↔
      b ∈ objUniverse A ∧ C ∈ conceptUniverse A := Iff.rfl
@[simp] theorem assertionInUniverse_pos_featMem {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {y : TableauFeat FEAT RBox RDia ConceptName} {C : LEConcept RBox RDia ConceptName} :
    AssertionInUniverse A (.pos (.featMem y C)) ↔
      y ∈ featUniverse A ∧ C ∈ conceptUniverse A := Iff.rfl
@[simp] theorem assertionInUniverse_neg {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {α : LEPosAssertion (TableauObj OBJ RBox RDia ConceptName)
      (TableauFeat FEAT RBox RDia ConceptName) RBox RDia ConceptName} :
    AssertionInUniverse A (.neg α) ↔ AssertionInUniverse A (.pos α) := by
  cases α with | rel β => cases β <;> rfl | objMem _ _ | featMem _ _ => rfl

private lemma mem_relTermUniverse_iff {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {β : LERelTerm (TableauObj OBJ RBox RDia ConceptName)
      (TableauFeat FEAT RBox RDia ConceptName) RBox RDia} :
    β ∈ relTermUniverse A ↔ match β with
      | .boxRel b r y => b ∈ objUniverse A ∧ (∃ φ ∈ A, r ∈ φ.rBoxes) ∧ y ∈ featUniverse A
      | .diaRel y r b => y ∈ featUniverse A ∧ (∃ φ ∈ A, r ∈ φ.rDias) ∧ b ∈ objUniverse A
      | .incRel b y => b ∈ objUniverse A ∧ y ∈ featUniverse A := by
  cases β with
  | boxRel b r y =>
    rcases b with _ | _ <;>
      simp [relTermUniverse, Finset.mem_union, Finset.mem_image, Finset.mem_product, and_assoc]
  | diaRel y r b =>
    rcases y with _ | _ <;>
      simp [relTermUniverse, Finset.mem_union, Finset.mem_image, Finset.mem_product, and_assoc]
  | incRel b y =>
    rcases b with _ | _ <;>
      simp [relTermUniverse, Finset.mem_union, Finset.mem_image, Finset.mem_product, and_assoc]

private lemma mem_posAssertionUniverse_iff {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {α : LEPosAssertion (TableauObj OBJ RBox RDia ConceptName)
      (TableauFeat FEAT RBox RDia ConceptName) RBox RDia ConceptName} :
    α ∈ posAssertionUniverse A ↔ match α with
      | .rel β => β ∈ relTermUniverse A
      | .objMem b C => b ∈ objUniverse A ∧ C ∈ conceptUniverse A
      | .featMem y C => y ∈ featUniverse A ∧ C ∈ conceptUniverse A := by
  cases α with
  | rel β => simp [posAssertionUniverse]
  | objMem b C =>
    rcases b with _ | _ <;>
      simp [posAssertionUniverse, Finset.mem_union, Finset.mem_image, Finset.mem_product]
  | featMem y C =>
    rcases y with _ | _ <;>
      simp [posAssertionUniverse, Finset.mem_union, Finset.mem_image, Finset.mem_product]

theorem mem_tableauUniverse_iff {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {ψ : LEAssertion (TableauObj OBJ RBox RDia ConceptName)
      (TableauFeat FEAT RBox RDia ConceptName) RBox RDia ConceptName} :
    ψ ∈ tableauUniverse A ↔ AssertionInUniverse A ψ := by
  rcases ψ with (⟨β⟩ | ⟨b, C⟩ | ⟨y, C⟩) | (⟨β⟩ | ⟨b, C⟩ | ⟨y, C⟩) <;>
    first
    | (cases β <;>
        simp [tableauUniverse, AssertionInUniverse, mem_posAssertionUniverse_iff,
          mem_relTermUniverse_iff])
    | simp [tableauUniverse, AssertionInUniverse, mem_posAssertionUniverse_iff]

theorem occurringConcepts_subset_of_subset_tableauUniverse
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName} (hsub : A' ⊆ tableauUniverse A) :
    A'.occurringConcepts ⊆ conceptUniverse A := by
  intro C hC
  rw [LEABox.mem_occurringConcepts_iff] at hC
  obtain ⟨C₀, hsubC, ⟨b, hm⟩ | ⟨y, hm⟩ | ⟨b, hm⟩ | ⟨y, hm⟩⟩ := hC <;>
    exact mem_conceptUniverse_of_mem_subformulas (mem_tableauUniverse_iff.1 (hsub hm)).2 hsubC

end FiniteEnclosure

end Papers.arxiv_2307_09561
