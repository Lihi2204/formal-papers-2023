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

public import Papers.arxiv_2307_09561.Prerequisites.Logic.NonClassical.EnrichedFormalContext
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card

/-!
# Non-Distributive Description Logic $\mathrm{LE}$-$\mathcal{ALC}$: Syntax and Semantics

Syntax and enriched formal context semantics for $\mathrm{LE}$-$\mathcal{ALC}$: concepts,
subformulas, TBox axioms, relational terms, ABox assertions, knowledge bases, occurrence sets,
satisfaction, consistency, non-distributivity witnesses, and well-founded unravelling of acyclic
TBoxes with ABox substitution.

## Main declarations

- `LEConcept`, `LEConcept.subformulas`, `LEConcept.self_mem_subformulas`,
  `LEConcept.mem_subformulas_iff`, `LEConcept.mem_subformulas_trans`
- `LETBoxAxiom`, `LETBox`, `LERelTerm`, `LEPosAssertion`, `LEAssertion`, `LEABox`,
  `LEKnowledgeBase`, `LEABox.occurringConcepts`, `LEABox.occurringObjs`, `LEABox.occurringFeats`
- `LEInterpretation`, `LEConcept.eval`, `LEInterpretation.SatisfiesTBoxAxiom`,
  `LEInterpretation.SatisfiesRelTerm`, `LEInterpretation.SatisfiesPosAssertion`,
  `LEInterpretation.SatisfiesAssertion`, `LEInterpretation.SatisfiesABox`,
  `LEInterpretation.SatisfiesTBox`, `LEInterpretation.IsModel`, `IsConsistentKB`,
  `IsConsistentABox`, `IsConsistentTBox`, `diamondInterpretation`,
  `diamondInterpretation_not_distrib`, `isConsistentABox_nonDistribWitness`
- `LEConceptDef`, `LEIsAcyclicTBox`, `LEIsCompletelyUnravelledTBox`, `leUnravelConcept`,
  `leUnravelTBox`, `leUnravelABox`, `leIsCompletelyUnravelledTBox_unravelTBox`,
  `isConsistentKB_iff_isConsistentABox_unravelABox`

## Source correspondence

- `samplepaper.tex` (`arXiv:2307.09561v3`), Section 2.2 (lines 138–279), Section 3 (lines 280–351),
  Section 4 opening (lines 353–369), and closing Remark 1 on acyclic TBoxes (lines 1160–1162).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09561

open Order NonClassical

universe u₁ u₂ u₃ u₄ u₅ w₁ w₂

section ConceptsAndSyntax

/-- Concept descriptions of $\mathrm{LE}$-$\mathcal{ALC}$ over box roles `RBox`, diamond roles
`RDia`, and atomic concept names `ConceptName`. -/
inductive LEConcept (RBox RDia ConceptName : Type*) : Type _
  | atom : ConceptName → LEConcept RBox RDia ConceptName
  | and : LEConcept RBox RDia ConceptName → LEConcept RBox RDia ConceptName →
      LEConcept RBox RDia ConceptName
  | or : LEConcept RBox RDia ConceptName → LEConcept RBox RDia ConceptName →
      LEConcept RBox RDia ConceptName
  | dia : RDia → LEConcept RBox RDia ConceptName → LEConcept RBox RDia ConceptName
  | box : RBox → LEConcept RBox RDia ConceptName → LEConcept RBox RDia ConceptName
  deriving DecidableEq, Repr

namespace LEConcept
variable {RBox : Type u₃} {RDia : Type u₄} {ConceptName : Type u₅}
  [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName]

/-- Finite set `sub(C)` of subformulas of an $\mathrm{LE}$-$\mathcal{ALC}$ concept `C`. -/
def subformulas : LEConcept RBox RDia ConceptName → Finset (LEConcept RBox RDia ConceptName)
  | .atom D => {.atom D}
  | .and C₁ C₂ => insert (.and C₁ C₂) (C₁.subformulas ∪ C₂.subformulas)
  | .or C₁ C₂ => insert (.or C₁ C₂) (C₁.subformulas ∪ C₂.subformulas)
  | .dia r C₁ => insert (.dia r C₁) C₁.subformulas
  | .box r C₁ => insert (.box r C₁) C₁.subformulas

@[simp] theorem mem_subformulas_atom (C' : LEConcept RBox RDia ConceptName) (D : ConceptName) :
    C' ∈ (LEConcept.atom D : LEConcept RBox RDia ConceptName).subformulas ↔ C' = .atom D := by
  simp [subformulas]
@[simp] theorem mem_subformulas_and (C' C₁ C₂ : LEConcept RBox RDia ConceptName) :
    C' ∈ (C₁.and C₂).subformulas ↔
      C' = C₁.and C₂ ∨ C' ∈ C₁.subformulas ∨ C' ∈ C₂.subformulas := by simp [subformulas]
@[simp] theorem mem_subformulas_or (C' C₁ C₂ : LEConcept RBox RDia ConceptName) :
    C' ∈ (C₁.or C₂).subformulas ↔
      C' = C₁.or C₂ ∨ C' ∈ C₁.subformulas ∨ C' ∈ C₂.subformulas := by simp [subformulas]
@[simp] theorem mem_subformulas_dia (C' : LEConcept RBox RDia ConceptName) (r : RDia)
    (C₁ : LEConcept RBox RDia ConceptName) :
    C' ∈ (C₁.dia r).subformulas ↔ C' = C₁.dia r ∨ C' ∈ C₁.subformulas := by simp [subformulas]
@[simp] theorem mem_subformulas_box (C' : LEConcept RBox RDia ConceptName) (r : RBox)
    (C₁ : LEConcept RBox RDia ConceptName) :
    C' ∈ (C₁.box r).subformulas ↔ C' = C₁.box r ∨ C' ∈ C₁.subformulas := by simp [subformulas]
/-- Structural characterization of membership in `C.subformulas`. -/
theorem mem_subformulas_iff (C' C : LEConcept RBox RDia ConceptName) :
    C' ∈ C.subformulas ↔ match C with
      | .atom D => C' = .atom D
      | .and C₁ C₂ => C' = C₁.and C₂ ∨ C' ∈ C₁.subformulas ∨ C' ∈ C₂.subformulas
      | .or C₁ C₂ => C' = C₁.or C₂ ∨ C' ∈ C₁.subformulas ∨ C' ∈ C₂.subformulas
      | .dia r C₁ => C' = C₁.dia r ∨ C' ∈ C₁.subformulas
      | .box r C₁ => C' = C₁.box r ∨ C' ∈ C₁.subformulas := by cases C <;> simp
/-- Every concept belongs to its own subformula set. -/
@[simp] theorem self_mem_subformulas (C : LEConcept RBox RDia ConceptName) :
    C ∈ C.subformulas := by cases C <;> simp
/-- Subformula membership is transitive. -/
theorem mem_subformulas_trans {C₁ C₂ C₃ : LEConcept RBox RDia ConceptName}
    (h₁₂ : C₁ ∈ C₂.subformulas) (h₂₃ : C₂ ∈ C₃.subformulas) : C₁ ∈ C₃.subformulas := by
  induction C₃ with
  | atom D => rw [mem_subformulas_atom] at h₂₃; exact h₂₃ ▸ h₁₂
  | and A B ihA ihB =>
    rcases (mem_subformulas_and C₂ A B).1 h₂₃ with rfl | h | h
    exacts [h₁₂, (mem_subformulas_and C₁ A B).2 (.inr (.inl (ihA h))),
      (mem_subformulas_and C₁ A B).2 (.inr (.inr (ihB h)))]
  | or A B ihA ihB =>
    rcases (mem_subformulas_or C₂ A B).1 h₂₃ with rfl | h | h
    exacts [h₁₂, (mem_subformulas_or C₁ A B).2 (.inr (.inl (ihA h))),
      (mem_subformulas_or C₁ A B).2 (.inr (.inr (ihB h)))]
  | dia r A ihA =>
    rcases (mem_subformulas_dia C₂ r A).1 h₂₃ with rfl | h
    exacts [h₁₂, (mem_subformulas_dia C₁ r A).2 (.inr (ihA h))]
  | box r A ihA =>
    rcases (mem_subformulas_box C₂ r A).1 h₂₃ with rfl | h
    exacts [h₁₂, (mem_subformulas_box C₁ r A).2 (.inr (ihA h))]
end LEConcept

/-- An $\mathrm{LE}$-$\mathcal{ALC}$ TBox axiom $C_1 \equiv C_2$. -/
@[ext] structure LETBoxAxiom (RBox RDia ConceptName : Type*) : Type _ where
  /-- Left-hand side $\mathrm{LE}$-$\mathcal{ALC}$ concept `C₁`. -/
  lhs : LEConcept RBox RDia ConceptName
  /-- Right-hand side $\mathrm{LE}$-$\mathcal{ALC}$ concept `C₂`. -/
  rhs : LEConcept RBox RDia ConceptName
  deriving DecidableEq, Repr
/-- An $\mathrm{LE}$-$\mathcal{ALC}$ TBox is a finite set of TBox axioms $C_1 \equiv C_2$. -/
abbrev LETBox (RBox RDia ConceptName : Type*) := Finset (LETBoxAxiom RBox RDia ConceptName)
/-- Relational terms in $\mathrm{LE}$-$\mathcal{ALC}$: `a R_□ x`, `x R_◇ a`, and `a I x`. -/
inductive LERelTerm (OBJ FEAT RBox RDia : Type*) : Type _
  | boxRel : OBJ → RBox → FEAT → LERelTerm OBJ FEAT RBox RDia
  | diaRel : FEAT → RDia → OBJ → LERelTerm OBJ FEAT RBox RDia
  | incRel : OBJ → FEAT → LERelTerm OBJ FEAT RBox RDia
  deriving DecidableEq, Repr
/-- Positive ABox assertions in $\mathrm{LE}$-$\mathcal{ALC}$: relational terms, `a : C`, and
`x :: C`. -/
inductive LEPosAssertion (OBJ FEAT RBox RDia ConceptName : Type*) : Type _
  | rel : LERelTerm OBJ FEAT RBox RDia → LEPosAssertion OBJ FEAT RBox RDia ConceptName
  | objMem : OBJ → LEConcept RBox RDia ConceptName →
      LEPosAssertion OBJ FEAT RBox RDia ConceptName
  | featMem : FEAT → LEConcept RBox RDia ConceptName →
      LEPosAssertion OBJ FEAT RBox RDia ConceptName
  deriving DecidableEq, Repr
/-- ABox assertions in $\mathrm{LE}$-$\mathcal{ALC}$: positive `α` and negated `¬ α`. -/
inductive LEAssertion (OBJ FEAT RBox RDia ConceptName : Type*) : Type _
  | pos : LEPosAssertion OBJ FEAT RBox RDia ConceptName →
      LEAssertion OBJ FEAT RBox RDia ConceptName
  | neg : LEPosAssertion OBJ FEAT RBox RDia ConceptName →
      LEAssertion OBJ FEAT RBox RDia ConceptName
  deriving DecidableEq, Repr
/-- An $\mathrm{LE}$-$\mathcal{ALC}$ ABox is a finite set of ABox assertions. -/
abbrev LEABox (OBJ FEAT RBox RDia ConceptName : Type*) :=
  Finset (LEAssertion OBJ FEAT RBox RDia ConceptName)
/-- An $\mathrm{LE}$-$\mathcal{ALC}$ knowledge base $(\mathcal{A}, \mathcal{T})$. -/
@[ext] structure LEKnowledgeBase (OBJ FEAT RBox RDia ConceptName : Type*) : Type _ where
  /-- ABox component $\mathcal{A}$. -/
  abox : LEABox OBJ FEAT RBox RDia ConceptName
  /-- TBox component $\mathcal{T}$. -/
  tbox : LETBox RBox RDia ConceptName
  deriving DecidableEq
end ConceptsAndSyntax

section Occurrences
variable {OBJ : Type u₁} {FEAT : Type u₂} {RBox : Type u₃} {RDia : Type u₄}
  {ConceptName : Type u₅}

section ConceptOccurrences
variable [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName]

/-- Subformulas of the concept appearing in an ABox assertion (or `∅` for relational terms). -/
@[expose] def LEAssertion.concepts :
    LEAssertion OBJ FEAT RBox RDia ConceptName → Finset (LEConcept RBox RDia ConceptName)
  | .pos (.objMem _ C) | .pos (.featMem _ C)
  | .neg (.objMem _ C) | .neg (.featMem _ C) => C.subformulas
  | .pos (.rel _) | .neg (.rel _) => ∅
@[simp] theorem LEAssertion.concepts_pos_rel (β : LERelTerm OBJ FEAT RBox RDia) :
    (LEAssertion.pos (.rel β) : LEAssertion OBJ FEAT RBox RDia ConceptName).concepts = ∅ := rfl
@[simp] theorem LEAssertion.concepts_pos_objMem (a : OBJ) (C : LEConcept RBox RDia ConceptName) :
    (LEAssertion.pos (.objMem a C) : LEAssertion OBJ FEAT RBox RDia ConceptName).concepts =
      C.subformulas := rfl
@[simp] theorem LEAssertion.concepts_pos_featMem (x : FEAT) (C : LEConcept RBox RDia ConceptName) :
    (LEAssertion.pos (.featMem x C) : LEAssertion OBJ FEAT RBox RDia ConceptName).concepts =
      C.subformulas := rfl
@[simp] theorem LEAssertion.concepts_neg (α : LEPosAssertion OBJ FEAT RBox RDia ConceptName) :
    (LEAssertion.neg α).concepts = (LEAssertion.pos α).concepts := by cases α <;> rfl

/-- The finite set of concepts occurring in an ABox `A`. -/
@[expose] def LEABox.occurringConcepts (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    Finset (LEConcept RBox RDia ConceptName) := A.biUnion LEAssertion.concepts
/-- A concept `C'` occurs in `A` iff `C' ∈ sub(C)` for some `C` such that `a : C`, `x :: C`,
`¬ (a : C)`, or `¬ (x :: C)` belongs to `A`. -/
@[simp] theorem LEABox.mem_occurringConcepts_iff
    {A : LEABox OBJ FEAT RBox RDia ConceptName} {C' : LEConcept RBox RDia ConceptName} :
    C' ∈ A.occurringConcepts ↔
      ∃ C : LEConcept RBox RDia ConceptName, C' ∈ C.subformulas ∧
        ((∃ a : OBJ, LEAssertion.pos (.objMem a C) ∈ A) ∨
         (∃ x : FEAT, LEAssertion.pos (.featMem x C) ∈ A) ∨
         (∃ a : OBJ, LEAssertion.neg (.objMem a C) ∈ A) ∨
         (∃ x : FEAT, LEAssertion.neg (.featMem x C) ∈ A)) := by
  rw [occurringConcepts, Finset.mem_biUnion]
  refine ⟨fun ⟨φ, hφ, hC'⟩ ↦ ?_, fun ⟨C, hC', h⟩ ↦ ?_⟩
  · rcases φ with (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩) | (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩)
    exacts [absurd hC' (Finset.notMem_empty _), ⟨C, hC', .inl ⟨a, hφ⟩⟩,
      ⟨C, hC', .inr (.inl ⟨x, hφ⟩)⟩, absurd hC' (Finset.notMem_empty _),
      ⟨C, hC', .inr (.inr (.inl ⟨a, hφ⟩))⟩, ⟨C, hC', .inr (.inr (.inr ⟨x, hφ⟩))⟩]
  · rcases h with ⟨a, hφ⟩ | ⟨x, hφ⟩ | ⟨a, hφ⟩ | ⟨x, hφ⟩ <;> exact ⟨_, hφ, by simp [hC']⟩
theorem LEABox.occurringConcepts_mono {A A' : LEABox OBJ FEAT RBox RDia ConceptName}
    (h : A ⊆ A') : A.occurringConcepts ⊆ A'.occurringConcepts :=
  Finset.biUnion_subset_biUnion_of_subset_left LEAssertion.concepts h
end ConceptOccurrences

namespace LEAssertion
/-- Object individual names appearing in an ABox assertion. -/
@[expose] def objs : LEAssertion OBJ FEAT RBox RDia ConceptName → Finset OBJ
  | .pos (.rel (.boxRel a _ _)) | .pos (.rel (.diaRel _ _ a)) | .pos (.rel (.incRel a _))
  | .neg (.rel (.boxRel a _ _)) | .neg (.rel (.diaRel _ _ a)) | .neg (.rel (.incRel a _))
  | .pos (.objMem a _) | .neg (.objMem a _) => {a}
  | .pos (.featMem _ _) | .neg (.featMem _ _) => ∅
@[simp] theorem objs_pos_boxRel (a : OBJ) (r : RBox) (x : FEAT) :
    (pos (.rel (.boxRel a r x)) : LEAssertion OBJ FEAT RBox RDia ConceptName).objs = {a} := rfl
@[simp] theorem objs_pos_diaRel (x : FEAT) (r : RDia) (a : OBJ) :
    (pos (.rel (.diaRel x r a)) : LEAssertion OBJ FEAT RBox RDia ConceptName).objs = {a} := rfl
@[simp] theorem objs_pos_incRel (a : OBJ) (x : FEAT) :
    (pos (.rel (.incRel a x)) : LEAssertion OBJ FEAT RBox RDia ConceptName).objs = {a} := rfl
@[simp] theorem objs_pos_objMem (a : OBJ) (C : LEConcept RBox RDia ConceptName) :
    (pos (.objMem a C) : LEAssertion OBJ FEAT RBox RDia ConceptName).objs = {a} := rfl
@[simp] theorem objs_pos_featMem (x : FEAT) (C : LEConcept RBox RDia ConceptName) :
    (pos (.featMem x C) : LEAssertion OBJ FEAT RBox RDia ConceptName).objs = ∅ := rfl
@[simp] theorem objs_neg (α : LEPosAssertion OBJ FEAT RBox RDia ConceptName) :
    (neg α).objs = (pos α).objs := by
  cases α with | rel β => cases β <;> rfl | objMem _ _ | featMem _ _ => rfl

/-- Feature individual names appearing in an ABox assertion. -/
@[expose] def feats : LEAssertion OBJ FEAT RBox RDia ConceptName → Finset FEAT
  | .pos (.rel (.boxRel _ _ x)) | .pos (.rel (.diaRel x _ _)) | .pos (.rel (.incRel _ x))
  | .neg (.rel (.boxRel _ _ x)) | .neg (.rel (.diaRel x _ _)) | .neg (.rel (.incRel _ x))
  | .pos (.featMem x _) | .neg (.featMem x _) => {x}
  | .pos (.objMem _ _) | .neg (.objMem _ _) => ∅
@[simp] theorem feats_pos_boxRel (a : OBJ) (r : RBox) (x : FEAT) :
    (pos (.rel (.boxRel a r x)) : LEAssertion OBJ FEAT RBox RDia ConceptName).feats = {x} := rfl
@[simp] theorem feats_pos_diaRel (x : FEAT) (r : RDia) (a : OBJ) :
    (pos (.rel (.diaRel x r a)) : LEAssertion OBJ FEAT RBox RDia ConceptName).feats = {x} := rfl
@[simp] theorem feats_pos_incRel (a : OBJ) (x : FEAT) :
    (pos (.rel (.incRel a x)) : LEAssertion OBJ FEAT RBox RDia ConceptName).feats = {x} := rfl
@[simp] theorem feats_pos_objMem (a : OBJ) (C : LEConcept RBox RDia ConceptName) :
    (pos (.objMem a C) : LEAssertion OBJ FEAT RBox RDia ConceptName).feats = ∅ := rfl
@[simp] theorem feats_pos_featMem (x : FEAT) (C : LEConcept RBox RDia ConceptName) :
    (pos (.featMem x C) : LEAssertion OBJ FEAT RBox RDia ConceptName).feats = {x} := rfl
@[simp] theorem feats_neg (α : LEPosAssertion OBJ FEAT RBox RDia ConceptName) :
    (neg α).feats = (pos α).feats := by
  cases α with | rel β => cases β <;> rfl | objMem _ _ | featMem _ _ => rfl
end LEAssertion

/-- The finite set of object constants occurring in an ABox `A`. -/
@[expose] def LEABox.occurringObjs [DecidableEq OBJ]
    (A : LEABox OBJ FEAT RBox RDia ConceptName) : Finset OBJ := A.biUnion LEAssertion.objs
@[simp] theorem LEABox.mem_occurringObjs_iff [DecidableEq OBJ]
    {A : LEABox OBJ FEAT RBox RDia ConceptName} {b : OBJ} :
    b ∈ A.occurringObjs ↔ ∃ φ ∈ A, b ∈ φ.objs := Finset.mem_biUnion
theorem LEABox.occurringObjs_mono [DecidableEq OBJ]
    {A A' : LEABox OBJ FEAT RBox RDia ConceptName} (h : A ⊆ A') :
    A.occurringObjs ⊆ A'.occurringObjs :=
  Finset.biUnion_subset_biUnion_of_subset_left LEAssertion.objs h
/-- The finite set of feature constants occurring in an ABox `A`. -/
@[expose] def LEABox.occurringFeats [DecidableEq FEAT]
    (A : LEABox OBJ FEAT RBox RDia ConceptName) : Finset FEAT := A.biUnion LEAssertion.feats
@[simp] theorem LEABox.mem_occurringFeats_iff [DecidableEq FEAT]
    {A : LEABox OBJ FEAT RBox RDia ConceptName} {y : FEAT} :
    y ∈ A.occurringFeats ↔ ∃ φ ∈ A, y ∈ φ.feats := Finset.mem_biUnion
theorem LEABox.occurringFeats_mono [DecidableEq FEAT]
    {A A' : LEABox OBJ FEAT RBox RDia ConceptName} (h : A ⊆ A') :
    A.occurringFeats ⊆ A'.occurringFeats :=
  Finset.biUnion_subset_biUnion_of_subset_left LEAssertion.feats h
end Occurrences

section Semantics

/-- An interpretation `I` for $\mathrm{LE}$-$\mathcal{ALC}$ consists of an enriched formal
context `(Obj, Feat, frame)` together with interpretations of object names, feature names, and
atomic concepts in `frame.ComplexAlgebra`. -/
structure LEInterpretation (OBJ : Type u₁) (FEAT : Type u₂)
    (RBox : Type u₃) (RDia : Type u₄) (ConceptName : Type u₅) :
    Type (max u₁ u₂ u₃ u₄ u₅ (w₁ + 1) (w₂ + 1)) where
  /-- Domain of objects `A`. -/
  Obj : Type w₁
  /-- Domain of features `X`. -/
  Feat : Type w₂
  /-- Underlying enriched formal context `(A, X, I, R_□, R_◇)`. -/
  frame : EnrichedConceptFrame Obj Feat RBox RDia
  /-- Interpretation `a^I ∈ A` of object individual names. -/
  objVal : OBJ → Obj
  /-- Interpretation `x^I ∈ X` of feature individual names. -/
  featVal : FEAT → Feat
  /-- Interpretation `D^I ∈ 𝔽^+` of atomic concept names. -/
  conceptVal : ConceptName → frame.ComplexAlgebra

variable {OBJ : Type u₁} {FEAT : Type u₂} {RBox : Type u₃} {RDia : Type u₄}
  {ConceptName : Type u₅}

/-- Evaluation `C.eval I` of an $\mathrm{LE}$-$\mathcal{ALC}$ concept `C` in
`I.frame.ComplexAlgebra`. -/
@[expose] def LEConcept.eval
    (I : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName) :
    LEConcept RBox RDia ConceptName → I.frame.ComplexAlgebra
  | .atom D => I.conceptVal D
  | .and C₁ C₂ => C₁.eval I ⊓ C₂.eval I
  | .or C₁ C₂ => C₁.eval I ⊔ C₂.eval I
  | .dia r C₁ => I.frame.dia r (C₁.eval I)
  | .box r C₁ => I.frame.box r (C₁.eval I)
namespace LEConcept
variable (I : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
@[simp] theorem eval_atom (D : ConceptName) :
    (LEConcept.atom D : LEConcept RBox RDia ConceptName).eval I = I.conceptVal D := rfl
@[simp] theorem eval_and (C₁ C₂ : LEConcept RBox RDia ConceptName) :
    (C₁.and C₂).eval I = C₁.eval I ⊓ C₂.eval I := rfl
@[simp] theorem eval_or (C₁ C₂ : LEConcept RBox RDia ConceptName) :
    (C₁.or C₂).eval I = C₁.eval I ⊔ C₂.eval I := rfl
@[simp] theorem eval_dia (r : RDia) (C₁ : LEConcept RBox RDia ConceptName) :
    (C₁.dia r).eval I = I.frame.dia r (C₁.eval I) := rfl
@[simp] theorem eval_box (r : RBox) (C₁ : LEConcept RBox RDia ConceptName) :
    (C₁.box r).eval I = I.frame.box r (C₁.eval I) := rfl
end LEConcept

namespace LEInterpretation
variable (I : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)

/-- Replace the atomic concept valuation of `I` while preserving its frame and individual maps. -/
@[reducible, expose] def withConceptVal (cVal : ConceptName → I.frame.ComplexAlgebra) :
    LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName :=
  ⟨I.Obj, I.Feat, I.frame, I.objVal, I.featVal, cVal⟩
/-- Satisfaction of a TBox axiom `C₁ ≡ C₂` in `I`: `C₁.eval I = C₂.eval I`. -/
@[expose] def SatisfiesTBoxAxiom (ax : LETBoxAxiom RBox RDia ConceptName) : Prop :=
  ax.lhs.eval I = ax.rhs.eval I
@[simp] theorem satisfiesTBoxAxiom_iff (C₁ C₂ : LEConcept RBox RDia ConceptName) :
    I.SatisfiesTBoxAxiom ⟨C₁, C₂⟩ ↔ C₁.eval I = C₂.eval I := Iff.rfl
theorem satisfiesTBoxAxiom_iff_extent_eq (ax : LETBoxAxiom RBox RDia ConceptName) :
    I.SatisfiesTBoxAxiom ax ↔ (ax.lhs.eval I).extent = (ax.rhs.eval I).extent := by
  cases ax; exact Concept.extent_injective.eq_iff.symm
theorem satisfiesTBoxAxiom_iff_intent_eq (ax : LETBoxAxiom RBox RDia ConceptName) :
    I.SatisfiesTBoxAxiom ax ↔ (ax.rhs.eval I).intent = (ax.lhs.eval I).intent := by
  cases ax; exact (Concept.intent_injective.eq_iff.trans eq_comm).symm
/-- Satisfaction of a relational term in `I`. -/
@[expose] def SatisfiesRelTerm : LERelTerm OBJ FEAT RBox RDia → Prop
  | .boxRel a r x => I.frame.rBox r (I.objVal a) (I.featVal x)
  | .diaRel x r a => I.frame.rDia r (I.featVal x) (I.objVal a)
  | .incRel a x => I.frame.I (I.objVal a) (I.featVal x)
@[simp] theorem satisfiesRelTerm_boxRel (a : OBJ) (r : RBox) (x : FEAT) :
    I.SatisfiesRelTerm (.boxRel a r x) ↔ I.frame.rBox r (I.objVal a) (I.featVal x) := Iff.rfl
@[simp] theorem satisfiesRelTerm_diaRel (x : FEAT) (r : RDia) (a : OBJ) :
    I.SatisfiesRelTerm (.diaRel x r a) ↔ I.frame.rDia r (I.featVal x) (I.objVal a) := Iff.rfl
@[simp] theorem satisfiesRelTerm_incRel (a : OBJ) (x : FEAT) :
    I.SatisfiesRelTerm (.incRel a x) ↔ I.frame.I (I.objVal a) (I.featVal x) := Iff.rfl
/-- Satisfaction of a positive ABox assertion in `I`. -/
@[expose] def SatisfiesPosAssertion : LEPosAssertion OBJ FEAT RBox RDia ConceptName → Prop
  | .rel β => I.SatisfiesRelTerm β
  | .objMem a C => I.objVal a ∈ (C.eval I).extent
  | .featMem x C => I.featVal x ∈ (C.eval I).intent
@[simp] theorem satisfiesPosAssertion_rel (β : LERelTerm OBJ FEAT RBox RDia) :
    I.SatisfiesPosAssertion (.rel β) ↔ I.SatisfiesRelTerm β := Iff.rfl
@[simp] theorem satisfiesPosAssertion_objMem (a : OBJ) (C : LEConcept RBox RDia ConceptName) :
    I.SatisfiesPosAssertion (.objMem a C) ↔ I.objVal a ∈ (C.eval I).extent := Iff.rfl
@[simp] theorem satisfiesPosAssertion_featMem (x : FEAT) (C : LEConcept RBox RDia ConceptName) :
    I.SatisfiesPosAssertion (.featMem x C) ↔ I.featVal x ∈ (C.eval I).intent := Iff.rfl
/-- Satisfaction of an ABox assertion in `I`. -/
@[expose] def SatisfiesAssertion : LEAssertion OBJ FEAT RBox RDia ConceptName → Prop
  | .pos α => I.SatisfiesPosAssertion α
  | .neg α => ¬ I.SatisfiesPosAssertion α
@[simp] theorem satisfiesAssertion_pos (α : LEPosAssertion OBJ FEAT RBox RDia ConceptName) :
    I.SatisfiesAssertion (.pos α) ↔ I.SatisfiesPosAssertion α := Iff.rfl
@[simp] theorem satisfiesAssertion_neg (α : LEPosAssertion OBJ FEAT RBox RDia ConceptName) :
    I.SatisfiesAssertion (.neg α) ↔ ¬ I.SatisfiesPosAssertion α := Iff.rfl
/-- Satisfaction of an ABox `A` in `I`. -/
@[expose] def SatisfiesABox (A : LEABox OBJ FEAT RBox RDia ConceptName) : Prop :=
  ∀ φ ∈ A, I.SatisfiesAssertion φ
@[simp] theorem satisfiesABox_iff (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    I.SatisfiesABox A ↔ ∀ φ ∈ A, I.SatisfiesAssertion φ := Iff.rfl
theorem satisfiesABox_empty :
    I.SatisfiesABox (∅ : LEABox OBJ FEAT RBox RDia ConceptName) := by simp
theorem satisfiesABox_mono {A A' : LEABox OBJ FEAT RBox RDia ConceptName}
    (h : A ⊆ A') (hA' : I.SatisfiesABox A') : I.SatisfiesABox A := fun φ hφ ↦ hA' φ (h hφ)
/-- Satisfaction of a TBox `T` in `I`. -/
@[expose] def SatisfiesTBox (T : LETBox RBox RDia ConceptName) : Prop :=
  ∀ ax ∈ T, I.SatisfiesTBoxAxiom ax
@[simp] theorem satisfiesTBox_iff (T : LETBox RBox RDia ConceptName) :
    I.SatisfiesTBox T ↔ ∀ ax ∈ T, I.SatisfiesTBoxAxiom ax := Iff.rfl
theorem satisfiesTBox_empty :
    I.SatisfiesTBox (∅ : LETBox RBox RDia ConceptName) := by simp
theorem satisfiesTBox_mono {T T' : LETBox RBox RDia ConceptName}
    (h : T ⊆ T') (hT' : I.SatisfiesTBox T') : I.SatisfiesTBox T := fun ax hax ↦ hT' ax (h hax)
/-- `I` is a model of a knowledge base `kb = (A, T)` iff `I` satisfies both `A` and `T`. -/
@[expose] def IsModel (kb : LEKnowledgeBase OBJ FEAT RBox RDia ConceptName) : Prop :=
  I.SatisfiesABox kb.abox ∧ I.SatisfiesTBox kb.tbox
theorem isModel_iff (kb : LEKnowledgeBase OBJ FEAT RBox RDia ConceptName) :
    I.IsModel kb ↔ I.SatisfiesABox kb.abox ∧ I.SatisfiesTBox kb.tbox := by
  cases kb; rfl
end LEInterpretation

section Consistency

/-- A knowledge base `kb = (A, T)` is consistent iff it has an $\mathrm{LE}$-$\mathcal{ALC}$
model. -/
@[expose] def IsConsistentKB (kb : LEKnowledgeBase OBJ FEAT RBox RDia ConceptName) : Prop :=
  ∃ I : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, max u₁ u₂ u₃ u₄ u₅, max u₁ u₂ u₃ u₄ u₅}
    OBJ FEAT RBox RDia ConceptName, I.IsModel kb
@[simp] theorem isConsistentKB_iff (kb : LEKnowledgeBase OBJ FEAT RBox RDia ConceptName) :
    IsConsistentKB kb ↔
      ∃ I : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, max u₁ u₂ u₃ u₄ u₅, max u₁ u₂ u₃ u₄ u₅}
        OBJ FEAT RBox RDia ConceptName, I.IsModel kb := by
  cases kb; rfl
/-- An ABox `A` is consistent iff it is satisfied by some $\mathrm{LE}$-$\mathcal{ALC}$
interpretation. -/
@[expose] def IsConsistentABox (A : LEABox OBJ FEAT RBox RDia ConceptName) : Prop :=
  ∃ I : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, max u₁ u₂ u₃ u₄ u₅, max u₁ u₂ u₃ u₄ u₅}
    OBJ FEAT RBox RDia ConceptName, I.SatisfiesABox A
@[simp] theorem isConsistentABox_iff (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    IsConsistentABox A ↔
      ∃ I : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, max u₁ u₂ u₃ u₄ u₅, max u₁ u₂ u₃ u₄ u₅}
        OBJ FEAT RBox RDia ConceptName, I.SatisfiesABox A := Iff.rfl
/-- A TBox `T` is consistent iff it is satisfied by some $\mathrm{LE}$-$\mathcal{ALC}$
interpretation. -/
@[expose] def IsConsistentTBox (T : LETBox RBox RDia ConceptName) : Prop :=
  ∃ I : LEInterpretation.{0, 0, u₃, u₄, u₅, max u₃ u₄ u₅, max u₃ u₄ u₅}
    PUnit PUnit RBox RDia ConceptName, I.SatisfiesTBox T
@[simp] theorem isConsistentTBox_iff (T : LETBox RBox RDia ConceptName) :
    IsConsistentTBox T ↔
      ∃ I : LEInterpretation.{0, 0, u₃, u₄, u₅, max u₃ u₄ u₅, max u₃ u₄ u₅}
        PUnit PUnit RBox RDia ConceptName, I.SatisfiesTBox T := Iff.rfl
theorem isConsistentABox_mono {A A' : LEABox OBJ FEAT RBox RDia ConceptName}
    (h : A ⊆ A') (hA' : IsConsistentABox A') : IsConsistentABox A :=
  let ⟨I, hI⟩ := hA'; ⟨I, I.satisfiesABox_mono h hI⟩
theorem isConsistentTBox_mono {T T' : LETBox RBox RDia ConceptName}
    (h : T ⊆ T') (hT' : IsConsistentTBox T') : IsConsistentTBox T :=
  let ⟨I, hI⟩ := hT'; ⟨I, I.satisfiesTBox_mono h hI⟩
/-- An ABox `A` is consistent iff the knowledge base `(A, ∅)` is consistent. -/
theorem isConsistentABox_iff_isConsistentKB_empty
    (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    IsConsistentABox A ↔
      IsConsistentKB (⟨A, ∅⟩ : LEKnowledgeBase OBJ FEAT RBox RDia ConceptName) := by
  simp [LEInterpretation.isModel_iff]
/-- Every `LETBox` is satisfiable in a 1-object, 1-feature full-incidence enriched formal context
whose complex concept algebra is a subsingleton (`⊤ = ⊥`), across arbitrary carrier universes. -/
private lemma exists_trivial_frame_model {A : Type u₁} {X : Type u₂}
    (T : LETBox RBox RDia ConceptName) :
    ∃ I : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} A X RBox RDia ConceptName,
      I.SatisfiesTBox T := by
  let r : ULift.{w₁, 0} PUnit.{1} → ULift.{w₂, 0} PUnit.{1} → Prop := fun _ _ ↦ True
  let rD : ULift.{w₂, 0} PUnit.{1} → ULift.{w₁, 0} PUnit.{1} → Prop := fun _ _ ↦ True
  have h1 : ∀ x, lowerPolar r {x} = Set.univ := fun _ ↦ by ext; simp [r]
  have h2 : ∀ a, upperPolar r {a} = Set.univ := fun _ ↦ by ext; simp [r]
  have h3 : ∀ a, lowerPolar rD {a} = Set.univ := fun _ ↦ by ext; simp [rD]
  have h4 : ∀ x, upperPolar rD {x} = Set.univ := fun _ ↦ by ext; simp [rD]
  have hunivE : Order.IsExtent r Set.univ := by rw [← h1 ⟨()⟩]; exact Order.isExtent_lowerPolar
  have hunivI : Order.IsIntent r Set.univ := by rw [← h2 ⟨()⟩]; exact Order.isIntent_upperPolar
  let uFrame : EnrichedConceptFrame (ULift.{w₁, 0} PUnit) (ULift.{w₂, 0} PUnit) RBox RDia :=
    { I := r, rBox := fun _ ↦ r, rDia := fun _ ↦ rD
      compatBox := fun _ ↦ ⟨fun x ↦ by rw [h1 x]; exact hunivE,
        fun a ↦ by rw [h2 a]; exact hunivI⟩
      compatDia := fun _ ↦ ⟨fun a ↦ by rw [h3 a]; exact hunivI,
        fun x ↦ by rw [h4 x]; exact hunivE⟩ }
  have hc : ∀ c : uFrame.ComplexAlgebra, c.extent = Set.univ := fun c ↦ by
    ext ⟨⟨⟩⟩; rw [← c.lowerPolar_intent, mem_lowerPolar_iff_forall]; simp [uFrame, r]
  have hsub : Subsingleton uFrame.ComplexAlgebra :=
    ⟨fun c₁ c₂ ↦ Concept.ext ((hc c₁).trans (hc c₂).symm)⟩
  exact ⟨⟨ULift PUnit, ULift PUnit, uFrame, fun _ ↦ ⟨()⟩, fun _ ↦ ⟨()⟩, fun _ ↦ ⊤⟩,
    fun _ _ ↦ Subsingleton.elim _ _⟩

/-- A TBox `T` is consistent iff the knowledge base `(∅, T)` is consistent. -/
theorem isConsistentTBox_iff_isConsistentKB_empty
    (T : LETBox RBox RDia ConceptName) :
    IsConsistentTBox T ↔
      IsConsistentKB (⟨∅, T⟩ : LEKnowledgeBase OBJ FEAT RBox RDia ConceptName) :=
  ⟨fun _ ↦ let ⟨I, hI⟩ := exists_trivial_frame_model T; ⟨I, ⟨by simp, hI⟩⟩,
   fun _ ↦ exists_trivial_frame_model T⟩

end Consistency

section NonDistributiveWitness

/-- Non-distributive enriched formal context over `Fin 3` objects/features and `Bool` modal role
indices, sharing the incidence relation of `EnrichedConceptFrame.diamondContext`. -/
@[expose] noncomputable def diamondFrame : EnrichedConceptFrame (Fin 3) (Fin 3) Bool Bool where
  I := EnrichedConceptFrame.diamondContext.I
  rBox _ := EnrichedConceptFrame.diamondContext.rBox ()
  rDia _ := EnrichedConceptFrame.diamondContext.rDia ()
  compatBox _ := EnrichedConceptFrame.diamondContext.compatBox ()
  compatDia _ := EnrichedConceptFrame.diamondContext.compatDia ()

/-- Non-distributive $\mathrm{LE}$-$\mathcal{ALC}$ interpretation built on
`diamondFrame` (`EnrichedConceptFrame.diamondContext`). -/
@[expose] noncomputable def diamondInterpretation :
    LEInterpretation (Fin 3) (Fin 3) Bool Bool (Fin 3) where
  Obj := Fin 3; Feat := Fin 3; frame := diamondFrame
  objVal := id; featVal := id
  conceptVal
    | 0 => EnrichedConceptFrame.diamondContext_not_distrib.choose
    | 1 => EnrichedConceptFrame.diamondContext_not_distrib.choose_spec.choose
    | 2 => EnrichedConceptFrame.diamondContext_not_distrib.choose_spec.choose_spec.choose

/-- The complex concept algebra of `diamondInterpretation` violates lattice distributivity:
`C₀ ∧ (C₁ ∨ C₂) ≠ (C₀ ∧ C₁) ∨ (C₀ ∧ C₂)`. -/
theorem diamondInterpretation_not_distrib :
    let C₀ : LEConcept Bool Bool (Fin 3) := .atom 0
    let C₁ : LEConcept Bool Bool (Fin 3) := .atom 1
    let C₂ : LEConcept Bool Bool (Fin 3) := .atom 2
    (C₀.and (C₁.or C₂)).eval diamondInterpretation ≠
      ((C₀.and C₁).or (C₀.and C₂)).eval diamondInterpretation :=
  EnrichedConceptFrame.diamondContext_not_distrib.choose_spec.choose_spec.choose_spec

/-- There exists an object `a : Fin 3` such that the ABox
`{a : C₀ ∧ (C₁ ∨ C₂), ¬ (a : (C₀ ∧ C₁) ∨ (C₀ ∧ C₂))}`, which is classically unsatisfiable under
distributivity, is consistent in $\mathrm{LE}$-$\mathcal{ALC}$. -/
theorem isConsistentABox_nonDistribWitness :
    let C₀ : LEConcept Bool Bool (Fin 3) := .atom 0
    let C₁ : LEConcept Bool Bool (Fin 3) := .atom 1
    let C₂ : LEConcept Bool Bool (Fin 3) := .atom 2
    ∃ a : Fin 3, IsConsistentABox ({
      LEAssertion.pos (.objMem a (C₀.and (C₁.or C₂))),
      LEAssertion.neg (.objMem a ((C₀.and C₁).or (C₀.and C₂)))
    } : LEABox (Fin 3) (Fin 3) Bool Bool (Fin 3)) := by
  let c₀ := EnrichedConceptFrame.diamondContext_not_distrib.choose
  let c₁ := EnrichedConceptFrame.diamondContext_not_distrib.choose_spec.choose
  let c₂ := EnrichedConceptFrame.diamondContext_not_distrib.choose_spec.choose_spec.choose
  have hne : c₀ ⊓ (c₁ ⊔ c₂) ≠ (c₀ ⊓ c₁) ⊔ (c₀ ⊓ c₂) := diamondInterpretation_not_distrib
  have hle : (c₀ ⊓ c₁) ⊔ (c₀ ⊓ c₂) ≤ c₀ ⊓ (c₁ ⊔ c₂) :=
    sup_le (inf_le_inf_left c₀ le_sup_left) (inf_le_inf_left c₀ le_sup_right)
  have hsub : ((c₀ ⊓ c₁) ⊔ (c₀ ⊓ c₂)).extent ⊆ (c₀ ⊓ (c₁ ⊔ c₂)).extent :=
    Set.inter_eq_left.mp (Concept.extent_inf _ _ ▸ congrArg Concept.extent (inf_eq_left.mpr hle))
  have hnotsub : ¬ (c₀ ⊓ (c₁ ⊔ c₂)).extent ⊆ ((c₀ ⊓ c₁) ⊔ (c₀ ⊓ c₂)).extent := fun h ↦
    hne (Concept.extent_injective (Set.Subset.antisymm h hsub))
  obtain ⟨a, ha1, ha2⟩ := Set.not_subset.mp hnotsub
  refine ⟨a, diamondInterpretation, fun φ hφ ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hφ
  rcases hφ with rfl | rfl
  · exact ha1
  · exact ha2
end NonDistributiveWitness

end Semantics

/-! ### Acyclic and completely unravelled TBoxes, unravelling, and ABox substitution -/

section AcyclicAndUnravelledTBoxes

/-- An $\mathrm{LE}$-$\mathcal{ALC}$ concept definition `A ≡ C` where `A` is an atomic concept
name. -/
@[ext] structure LEConceptDef (RBox RDia ConceptName : Type*) : Type _ where
  /-- Atomic concept name `A` on the left-hand side. -/
  lhs : ConceptName
  /-- Concept description `C` on the right-hand side. -/
  rhs : LEConcept RBox RDia ConceptName
  deriving DecidableEq, Repr
/-- Convert a concept definition `A ≡ C` into a TBox axiom `.atom A ≡ C`. -/
def LEConceptDef.toTBoxAxiom {RBox RDia ConceptName : Type*}
    (d : LEConceptDef RBox RDia ConceptName) : LETBoxAxiom RBox RDia ConceptName :=
  ⟨.atom d.lhs, d.rhs⟩
/-- A finite set of $\mathrm{LE}$-$\mathcal{ALC}$ concept definitions. -/
abbrev LETBoxOfDefs (RBox RDia ConceptName : Type*) :=
  Finset (LEConceptDef RBox RDia ConceptName)
/-- Convert a finite set of concept definitions into an $\mathrm{LE}$-$\mathcal{ALC}$ TBox. -/
def LETBoxOfDefs.toTBox {RBox RDia ConceptName : Type*}
    [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName]
    (T : LETBoxOfDefs RBox RDia ConceptName) : LETBox RBox RDia ConceptName :=
  T.image LEConceptDef.toTBoxAxiom

namespace LEConcept
variable {RBox : Type u₃} {RDia : Type u₄} {ConceptName : Type u₅}

/-- `C.Mentions B` holds when atomic concept `B` occurs in `C`. -/
@[expose] def Mentions : LEConcept RBox RDia ConceptName → ConceptName → Prop
  | .atom A, B => A = B
  | .and C₁ C₂, B | .or C₁ C₂, B => C₁.Mentions B ∨ C₂.Mentions B
  | .dia _ C₁, B | .box _ C₁, B => C₁.Mentions B
@[simp] theorem mentions_atom (A B : ConceptName) :
    (LEConcept.atom A : LEConcept RBox RDia ConceptName).Mentions B ↔ A = B := Iff.rfl
@[simp] theorem mentions_and (C₁ C₂ : LEConcept RBox RDia ConceptName) (B : ConceptName) :
    (C₁.and C₂).Mentions B ↔ C₁.Mentions B ∨ C₂.Mentions B := Iff.rfl
@[simp] theorem mentions_or (C₁ C₂ : LEConcept RBox RDia ConceptName) (B : ConceptName) :
    (C₁.or C₂).Mentions B ↔ C₁.Mentions B ∨ C₂.Mentions B := Iff.rfl
@[simp] theorem mentions_dia (r : RDia) (C₁ : LEConcept RBox RDia ConceptName)
    (B : ConceptName) : (C₁.dia r).Mentions B ↔ C₁.Mentions B := Iff.rfl
@[simp] theorem mentions_box (r : RBox) (C₁ : LEConcept RBox RDia ConceptName)
    (B : ConceptName) : (C₁.box r).Mentions B ↔ C₁.Mentions B := Iff.rfl
instance instDecidableMentions [DecidableEq ConceptName]
    (C : LEConcept RBox RDia ConceptName) (B : ConceptName) : Decidable (C.Mentions B) :=
  match C with
  | .atom A => inferInstanceAs (Decidable (A = B))
  | .and C₁ C₂ | .or C₁ C₂ =>
      @instDecidableOr _ _ (instDecidableMentions C₁ B) (instDecidableMentions C₂ B)
  | .dia _ C₁ | .box _ C₁ => instDecidableMentions C₁ B

/-- Simultaneous substitution of concepts for atomic concept names in `LEConcept`. -/
@[expose] def subst (σ : ConceptName → LEConcept RBox RDia ConceptName) :
    LEConcept RBox RDia ConceptName → LEConcept RBox RDia ConceptName
  | .atom A => σ A
  | .and C₁ C₂ => .and (C₁.subst σ) (C₂.subst σ)
  | .or C₁ C₂ => .or (C₁.subst σ) (C₂.subst σ)
  | .dia r C₁ => .dia r (C₁.subst σ)
  | .box r C₁ => .box r (C₁.subst σ)
@[simp] theorem subst_atom (σ : ConceptName → LEConcept RBox RDia ConceptName)
    (A : ConceptName) :
    (LEConcept.atom A : LEConcept RBox RDia ConceptName).subst σ = σ A := rfl
@[simp] theorem subst_and (σ : ConceptName → LEConcept RBox RDia ConceptName)
    (C₁ C₂ : LEConcept RBox RDia ConceptName) :
    (C₁.and C₂).subst σ = (C₁.subst σ).and (C₂.subst σ) := rfl
@[simp] theorem subst_or (σ : ConceptName → LEConcept RBox RDia ConceptName)
    (C₁ C₂ : LEConcept RBox RDia ConceptName) :
    (C₁.or C₂).subst σ = (C₁.subst σ).or (C₂.subst σ) := rfl
@[simp] theorem subst_dia (σ : ConceptName → LEConcept RBox RDia ConceptName)
    (r : RDia) (C₁ : LEConcept RBox RDia ConceptName) :
    (C₁.dia r).subst σ = (C₁.subst σ).dia r := rfl
@[simp] theorem subst_box (σ : ConceptName → LEConcept RBox RDia ConceptName)
    (r : RBox) (C₁ : LEConcept RBox RDia ConceptName) :
    (C₁.box r).subst σ = (C₁.subst σ).box r := rfl
@[simp] theorem subst_id (C : LEConcept RBox RDia ConceptName) : C.subst .atom = C := by
  induction C <;> simp [*]

theorem eval_subst {OBJ : Type u₁} {FEAT : Type u₂}
    (I : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (σ : ConceptName → LEConcept RBox RDia ConceptName) (C : LEConcept RBox RDia ConceptName) :
    (C.subst σ).eval I = C.eval (I.withConceptVal fun A ↦ (σ A).eval I) := by
  induction C with
  | atom A => simp only [subst_atom, eval_atom (I.withConceptVal _)]
  | and _ _ ih₁ ih₂ => simp only [subst_and, eval_and, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp only [subst_or, eval_or, ih₁, ih₂]
  | dia _ _ ih => simp only [subst_dia, eval_dia, ih]
  | box _ _ ih => simp only [subst_box, eval_box, ih]

theorem eval_eq_of_forall_mentions {OBJ : Type u₁} {FEAT : Type u₂}
    (I : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (cVal₁ cVal₂ : ConceptName → I.frame.ComplexAlgebra)
    (C : LEConcept RBox RDia ConceptName)
    (hagree : ∀ A : ConceptName, C.Mentions A → cVal₁ A = cVal₂ A) :
    C.eval (I.withConceptVal cVal₁) = C.eval (I.withConceptVal cVal₂) := by
  induction C with
  | atom A => exact hagree A rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    simp only [eval_and (I.withConceptVal _), eval_or (I.withConceptVal _)]
    rw [ih₁ fun _ h ↦ hagree _ (.inl h), ih₂ fun _ h ↦ hagree _ (.inr h)]
  | dia _ _ ih | box _ _ ih =>
    simp [eval_dia (I.withConceptVal _), eval_box (I.withConceptVal _), ih hagree]

/-- Dependency-guarded concept substitution used inside well-founded unravelling recursion. -/
def substDep (P : ConceptName → Prop) (σ : ∀ A, P A → LEConcept RBox RDia ConceptName) :
    ∀ C : LEConcept RBox RDia ConceptName, (∀ A, C.Mentions A → P A) →
      LEConcept RBox RDia ConceptName
  | .atom A, hA => σ A (hA A rfl)
  | .and C₁ C₂, hC =>
    .and (C₁.substDep P σ fun A h ↦ hC A (.inl h))
         (C₂.substDep P σ fun A h ↦ hC A (.inr h))
  | .or C₁ C₂, hC =>
    .or (C₁.substDep P σ fun A h ↦ hC A (.inl h))
        (C₂.substDep P σ fun A h ↦ hC A (.inr h))
  | .dia r C₁, hC => .dia r (C₁.substDep P σ fun A h ↦ hC A h)
  | .box r C₁, hC => .box r (C₁.substDep P σ fun A h ↦ hC A h)

private lemma substDep_eq (P : ConceptName → Prop)
    (σ : ConceptName → LEConcept RBox RDia ConceptName) (C : LEConcept RBox RDia ConceptName) :
    ∀ hC : ∀ A, C.Mentions A → P A, C.substDep P (fun A _ ↦ σ A) hC = C.subst σ := by
  induction C with
  | atom _ => intro _; rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    intro hC; simp only [substDep, subst_and, subst_or]; rw [ih₁ _, ih₂ _]
  | dia _ _ ih | box _ _ ih =>
    intro hC; simp only [substDep, subst_dia, subst_box]; rw [ih _]
end LEConcept

variable {OBJ : Type u₁} {FEAT : Type u₂} {RBox : Type u₃} {RDia : Type u₄}
  {ConceptName : Type u₅}

/-- Concept substitution on ABox assertions. -/
def LEAssertion.substConcepts (σ : ConceptName → LEConcept RBox RDia ConceptName) :
    LEAssertion OBJ FEAT RBox RDia ConceptName → LEAssertion OBJ FEAT RBox RDia ConceptName
  | .pos (.rel β) => .pos (.rel β)
  | .pos (.objMem a C) => .pos (.objMem a (C.subst σ))
  | .pos (.featMem x C) => .pos (.featMem x (C.subst σ))
  | .neg (.rel β) => .neg (.rel β)
  | .neg (.objMem a C) => .neg (.objMem a (C.subst σ))
  | .neg (.featMem x C) => .neg (.featMem x (C.subst σ))

section ABoxSubst
variable [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox] [DecidableEq RDia]
  [DecidableEq ConceptName]

/-- Simultaneous substitution of concepts for atomic concept names across an entire ABox `A`. -/
def LEABox.substConcepts (σ : ConceptName → LEConcept RBox RDia ConceptName)
    (A : LEABox OBJ FEAT RBox RDia ConceptName) : LEABox OBJ FEAT RBox RDia ConceptName :=
  A.image (LEAssertion.substConcepts σ)
@[simp] theorem LEABox.mem_substConcepts_iff {σ : ConceptName → LEConcept RBox RDia ConceptName}
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {ψ : LEAssertion OBJ FEAT RBox RDia ConceptName} :
    ψ ∈ A.substConcepts σ ↔ ∃ φ ∈ A, φ.substConcepts σ = ψ := Finset.mem_image
/-- Substituting concepts in an ABox `A` is semantically equivalent to pulling back the atomic
concept valuation along `σ`. -/
theorem LEInterpretation.satisfiesABox_substConcepts_iff
    (I : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (σ : ConceptName → LEConcept RBox RDia ConceptName)
    (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    I.SatisfiesABox (A.substConcepts σ) ↔
      (I.withConceptVal fun B ↦ (σ B).eval I).SatisfiesABox A := by
  have hassert : ∀ φ : LEAssertion OBJ FEAT RBox RDia ConceptName,
      I.SatisfiesAssertion (φ.substConcepts σ) ↔
        (I.withConceptVal fun B ↦ (σ B).eval I).SatisfiesAssertion φ := fun φ ↦ by
    rcases φ with (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩) | (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩) <;>
      first | (cases β <;> rfl) | simp [LEAssertion.substConcepts, LEConcept.eval_subst]
  simp only [SatisfiesABox, LEABox.mem_substConcepts_iff]
  exact ⟨fun h φ hφ ↦ (hassert φ).1 (h (φ.substConcepts σ) ⟨φ, hφ, rfl⟩),
    by rintro h ψ ⟨φ, hφ, rfl⟩; exact (hassert φ).2 (h φ hφ)⟩
end ABoxSubst

section TBoxAcyclicity

/-- `A` directly uses `B` in `T` iff there is a concept definition `A ≡ C` in `T` such that `B`
occurs in `C`. -/
@[expose] def LEDirectlyUses (T : LETBoxOfDefs RBox RDia ConceptName) (A B : ConceptName) : Prop :=
  ∃ d ∈ T, d.lhs = A ∧ d.rhs.Mentions B
@[simp] theorem leDirectlyUses_iff (T : LETBoxOfDefs RBox RDia ConceptName) (A B : ConceptName) :
    LEDirectlyUses T A B ↔ ∃ d ∈ T, d.lhs = A ∧ d.rhs.Mentions B := Iff.rfl
/-- `A` uses `B` in `T` (`Relation.TransGen (LEDirectlyUses T) A B`). -/
@[expose] def LEUses (T : LETBoxOfDefs RBox RDia ConceptName) (A B : ConceptName) : Prop :=
  Relation.TransGen (LEDirectlyUses T) A B
@[simp] theorem leUses_iff (T : LETBoxOfDefs RBox RDia ConceptName) (A B : ConceptName) :
    LEUses T A B ↔ Relation.TransGen (LEDirectlyUses T) A B := Iff.rfl

/-- A finite set `T` of concept definitions is an *acyclic* $\mathrm{LE}$-$\mathcal{ALC}$ TBox
if no atomic concept uses itself and no atomic concept occurs on the left-hand side of two
distinct definitions in `T`. -/
@[expose] def LEIsAcyclicTBox (T : LETBoxOfDefs RBox RDia ConceptName) : Prop :=
  (∀ A : ConceptName, ¬ LEUses T A A) ∧ (∀ d₁ ∈ T, ∀ d₂ ∈ T, d₁.lhs = d₂.lhs → d₁ = d₂)
theorem leIsAcyclicTBox_iff (T : LETBoxOfDefs RBox RDia ConceptName) :
    LEIsAcyclicTBox T ↔
      (∀ A : ConceptName, ¬ LEUses T A A) ∧
        (∀ d₁ ∈ T, ∀ d₂ ∈ T, d₁.lhs = d₂.lhs → d₁ = d₂) := Iff.rfl
/-- A finite set `T` of concept definitions is a *completely unravelled*
$\mathrm{LE}$-$\mathcal{ALC}$ TBox if it is acyclic and no left-hand side concept of `T` occurs
on the right-hand side of any definition in `T`. -/
@[expose] def LEIsCompletelyUnravelledTBox (T : LETBoxOfDefs RBox RDia ConceptName) : Prop :=
  LEIsAcyclicTBox T ∧ ∀ d₁ ∈ T, ∀ d₂ ∈ T, ¬ d₂.rhs.Mentions d₁.lhs
theorem leIsCompletelyUnravelledTBox_iff (T : LETBoxOfDefs RBox RDia ConceptName) :
    LEIsCompletelyUnravelledTBox T ↔
      LEIsAcyclicTBox T ∧ ∀ d₁ ∈ T, ∀ d₂ ∈ T, ¬ d₂.rhs.Mentions d₁.lhs := Iff.rfl
theorem LEIsCompletelyUnravelledTBox.leIsAcyclicTBox {T : LETBoxOfDefs RBox RDia ConceptName}
    (h : LEIsCompletelyUnravelledTBox T) : LEIsAcyclicTBox T := h.1
theorem leIsCompletelyUnravelledTBox_iff_ne (T : LETBoxOfDefs RBox RDia ConceptName) :
    LEIsCompletelyUnravelledTBox T ↔
      LEIsAcyclicTBox T ∧ ∀ d₁ ∈ T, ∀ d₂ ∈ T, d₁ ≠ d₂ → ¬ d₂.rhs.Mentions d₁.lhs := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun d₁ hd₁ d₂ hd₂ _ ↦ h2 d₁ hd₁ d₂ hd₂⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun d₁ hd₁ d₂ hd₂ hm ↦ ?_⟩⟩
  by_cases heq : d₁ = d₂
  · subst heq; exact h1.1 d₁.lhs (Relation.TransGen.single ⟨d₁, hd₁, rfl, hm⟩)
  · exact h2 d₁ hd₁ d₂ hd₂ heq hm

private lemma exists_lhs_eq_of_leUses {T : LETBoxOfDefs RBox RDia ConceptName} {A B : ConceptName}
    (h : LEUses T A B) : ∃ d ∈ T, d.lhs = A := by
  induction h with
  | single hdir => obtain ⟨d, hdT, rfl, _⟩ := hdir; exact ⟨d, hdT, rfl⟩
  | tail _ _ ih => exact ih
theorem leIsAcyclicTBox_of_no_lhs_in_rhs (T : LETBoxOfDefs RBox RDia ConceptName)
    (huniq : ∀ d₁ ∈ T, ∀ d₂ ∈ T, d₁.lhs = d₂.lhs → d₁ = d₂)
    (hno : ∀ d₁ ∈ T, ∀ d₂ ∈ T, ¬ d₂.rhs.Mentions d₁.lhs) : LEIsAcyclicTBox T := by
  refine ⟨fun A huse ↦ ?_, huniq⟩
  obtain ⟨d₁, hd₁T, rfl⟩ := exists_lhs_eq_of_leUses huse
  cases huse <;> (rename_i hdir; obtain ⟨d₂, hd₂T, _, hm⟩ := hdir; exact hno d₁ hd₁T d₂ hd₂T hm)

/-- Reverse direct-dependency relation `LEDirectDep T B A` meaning `A` directly uses `B` in `T`.
-/
def LEDirectDep (T : LETBoxOfDefs RBox RDia ConceptName) (B A : ConceptName) : Prop :=
  LEDirectlyUses T A B
private lemma acc_leDirectDep_aux [DecidableEq ConceptName]
    (T : LETBoxOfDefs RBox RDia ConceptName) (hNoCycle : ∀ x : ConceptName, ¬ LEUses T x x) :
    ∀ (k : ℕ) (visited : Finset ConceptName), visited ⊆ T.image LEConceptDef.lhs →
      (T.image LEConceptDef.lhs).card - visited.card ≤ k →
      ∀ A : ConceptName, (∀ x ∈ visited, LEUses T x A) → Acc (LEDirectDep T) A
  | k, visited, hsub, hk, A, hreach => by
    refine Acc.intro A fun B hAB ↦ ?_; obtain ⟨d, hdT, rfl, hment⟩ := hAB
    have hnotmem : d.lhs ∉ visited := fun hm ↦ hNoCycle d.lhs (hreach d.lhs hm)
    have hsub' : insert d.lhs visited ⊆ T.image LEConceptDef.lhs :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_image_of_mem _ hdT, hsub⟩
    have hcard_le : (insert d.lhs visited).card ≤ (T.image LEConceptDef.lhs).card :=
      Finset.card_le_card hsub'
    have hcard_eq : (insert d.lhs visited).card = visited.card + 1 :=
      Finset.card_insert_of_notMem hnotmem
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact acc_leDirectDep_aux T hNoCycle k' (insert d.lhs visited) hsub' (by omega) B
      fun x hx ↦ (Finset.mem_insert.mp hx).elim
        (fun h ↦ h ▸ Relation.TransGen.single ⟨d, hdT, rfl, hment⟩)
        (fun h ↦ Relation.TransGen.tail (hreach x h) ⟨d, hdT, rfl, hment⟩)
/-- For any acyclic $\mathrm{LE}$-$\mathcal{ALC}$ TBox `T`, the dependency relation
`LEDirectDep T` is well-founded. -/
theorem wellFounded_leDirectDep (T : LETBoxOfDefs RBox RDia ConceptName)
    (hT : LEIsAcyclicTBox T) : WellFounded (LEDirectDep T) := by
  classical
  exact ⟨fun A ↦ acc_leDirectDep_aux T hT.1 (T.image LEConceptDef.lhs).card ∅
    (Finset.empty_subset _) (by simp) A (by simp)⟩

/-- Extract the unique element of a subsingleton multiset, or `none` if empty. -/
def subsingletonMultisetHead? {α : Type*} (m : Multiset α)
    (hm : ∀ x ∈ m, ∀ y ∈ m, x = y) : Option α :=
  Quotient.hrecOn (motive := fun m : Multiset α ↦ (∀ x ∈ m, ∀ y ∈ m, x = y) → Option α) m
    (fun l _ ↦ l.head?) (fun l₁ l₂ hp ↦
      Function.hfunext (congrArg (fun m : Multiset α ↦ ∀ x ∈ m, ∀ y ∈ m, x = y)
        (Quotient.sound hp)) fun hm₁ _ _ ↦ heq_of_eq (by
          cases l₁ with
          | nil => rw [← hp.nil_eq]
          | cons x t₁ =>
            have hx2 : x ∈ l₂ := hp.mem_iff.1 List.mem_cons_self
            cases l₂ with | nil => simp at hx2 | cons y t₂ =>
              simp [hm₁ x List.mem_cons_self y (hp.mem_iff.2 List.mem_cons_self)])) hm
private lemma subsingletonMultisetHead?_eq_some {α : Type*} {m : Multiset α}
    (hm : ∀ x ∈ m, ∀ y ∈ m, x = y) {d : α} (hd : d ∈ m) :
    subsingletonMultisetHead? m hm = some d := by
  refine Quotient.inductionOn m (motive := fun m : Multiset α ↦
    ∀ (hm : ∀ x ∈ m, ∀ y ∈ m, x = y), d ∈ m → subsingletonMultisetHead? m hm = some d)
    (fun l hm' hl ↦ ?_) hm hd
  cases l with | nil => simp at hl | cons x _ => exact congrArg some (hm' x List.mem_cons_self d hl)
private lemma subsingletonMultisetHead?_eq_none {α : Type*} {m : Multiset α}
    (hm : ∀ x ∈ m, ∀ y ∈ m, x = y) (hempty : ∀ d, d ∉ m) :
    subsingletonMultisetHead? m hm = none := by
  refine Quotient.inductionOn m (motive := fun m : Multiset α ↦
    ∀ (hm : ∀ x ∈ m, ∀ y ∈ m, x = y), (∀ d, d ∉ m) → subsingletonMultisetHead? m hm = none)
    (fun l hm' hl ↦ ?_) hm hempty
  cases l with | nil => rfl | cons x _ => exact absurd List.mem_cons_self (hl x)

/-- Look up the unique concept definition with left-hand side `A` in `T`. -/
def findConceptDef? [DecidableEq ConceptName] (T : LETBoxOfDefs RBox RDia ConceptName)
    (huniq : ∀ d₁ ∈ T, ∀ d₂ ∈ T, d₁.lhs = d₂.lhs → d₁ = d₂) (A : ConceptName) :
    Option (LEConceptDef RBox RDia ConceptName) :=
  subsingletonMultisetHead? (T.filter fun d ↦ d.lhs = A).val fun d₁ hd₁ d₂ hd₂ ↦
    huniq d₁ (Finset.mem_filter.mp hd₁).1 d₂ (Finset.mem_filter.mp hd₂).1
      ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm)
private lemma findConceptDef?_eq_some [DecidableEq ConceptName]
    (T : LETBoxOfDefs RBox RDia ConceptName)
    (huniq : ∀ d₁ ∈ T, ∀ d₂ ∈ T, d₁.lhs = d₂.lhs → d₁ = d₂)
    {A : ConceptName} {d : LEConceptDef RBox RDia ConceptName}
    (hdT : d ∈ T) (hdA : d.lhs = A) : findConceptDef? T huniq A = some d :=
  subsingletonMultisetHead?_eq_some _ (Finset.mem_filter.mpr ⟨hdT, hdA⟩)
theorem findConceptDef?_eq_some_iff [DecidableEq ConceptName]
    (T : LETBoxOfDefs RBox RDia ConceptName)
    (huniq : ∀ d₁ ∈ T, ∀ d₂ ∈ T, d₁.lhs = d₂.lhs → d₁ = d₂)
    (A : ConceptName) (d : LEConceptDef RBox RDia ConceptName) :
    findConceptDef? T huniq A = some d ↔ d ∈ T ∧ d.lhs = A := by
  constructor
  · intro h
    by_cases hex : ∃ d' ∈ T, d'.lhs = A
    · obtain ⟨d', hd'T, hd'A⟩ := hex
      have hs := findConceptDef?_eq_some T huniq hd'T hd'A
      rw [h] at hs; cases hs; exact ⟨hd'T, hd'A⟩
    · have hn : findConceptDef? T huniq A = none :=
        subsingletonMultisetHead?_eq_none _ fun x hx ↦
          hex ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
      rw [h] at hn; cases hn
  · rintro ⟨hdT, hdA⟩; exact findConceptDef?_eq_some T huniq hdT hdA
theorem findConceptDef?_eq_none_iff [DecidableEq ConceptName]
    (T : LETBoxOfDefs RBox RDia ConceptName)
    (huniq : ∀ d₁ ∈ T, ∀ d₂ ∈ T, d₁.lhs = d₂.lhs → d₁ = d₂) (A : ConceptName) :
    findConceptDef? T huniq A = none ↔ ∀ d ∈ T, d.lhs ≠ A := by
  refine ⟨fun h d hdT hdA ↦ ?_, fun h ↦ subsingletonMultisetHead?_eq_none _ fun d hd ↦
    h d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2⟩
  have hs := findConceptDef?_eq_some T huniq hdT hdA; rw [h] at hs; cases hs

/-- Well-founded complete expansion of an atomic concept `A` along an acyclic TBox `T`. -/
def leExpandAtom [DecidableEq ConceptName] (T : LETBoxOfDefs RBox RDia ConceptName)
    (hT : LEIsAcyclicTBox T) (A : ConceptName) : LEConcept RBox RDia ConceptName :=
  (wellFounded_leDirectDep T hT).fix (fun A ih ↦
    match hfind : findConceptDef? T hT.2 A with
    | none => LEConcept.atom A
    | some d => d.rhs.substDep (fun B ↦ LEDirectDep T B A) ih fun _ hB ↦
        ⟨d, ((findConceptDef?_eq_some_iff T hT.2 A d).1 hfind).1,
          ((findConceptDef?_eq_some_iff T hT.2 A d).1 hfind).2, hB⟩) A
/-- Recursive unfolding equation for `leExpandAtom`. -/
theorem leExpandAtom_eq [DecidableEq ConceptName] (T : LETBoxOfDefs RBox RDia ConceptName)
    (hT : LEIsAcyclicTBox T) (A : ConceptName) :
    leExpandAtom T hT A = match findConceptDef? T hT.2 A with
      | none => .atom A
      | some d => d.rhs.subst (leExpandAtom T hT) := by
  rw [leExpandAtom, WellFounded.fix_eq]; split
  · rename_i h; conv_rhs => rw [h]
  · rename_i d h; conv_rhs => rw [h]
    exact LEConcept.substDep_eq (fun B ↦ LEDirectDep T B A) (leExpandAtom T hT) _ _
/-- Complete unravelling of an $\mathrm{LE}$-$\mathcal{ALC}$ concept `C` along an acyclic TBox `T`.
-/
def leUnravelConcept [DecidableEq ConceptName] (T : LETBoxOfDefs RBox RDia ConceptName)
    (hT : LEIsAcyclicTBox T) (C : LEConcept RBox RDia ConceptName) :
    LEConcept RBox RDia ConceptName := C.subst (leExpandAtom T hT)
/-- Complete unravelling of an acyclic $\mathrm{LE}$-$\mathcal{ALC}$ TBox `T`. -/
def leUnravelTBox [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName]
    (T : LETBoxOfDefs RBox RDia ConceptName) (hT : LEIsAcyclicTBox T) :
    LETBoxOfDefs RBox RDia ConceptName := T.image fun d ↦ ⟨d.lhs, leUnravelConcept T hT d.rhs⟩
/-- Complete unravelling of an $\mathrm{LE}$-$\mathcal{ALC}$ ABox `A` with respect to an acyclic
TBox `T` by substituting every atomic concept with its complete TBox expansion. -/
def leUnravelABox [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox]
    [DecidableEq RDia] [DecidableEq ConceptName]
    (T : LETBoxOfDefs RBox RDia ConceptName) (hT : LEIsAcyclicTBox T)
    (A : LEABox OBJ FEAT RBox RDia ConceptName) : LEABox OBJ FEAT RBox RDia ConceptName :=
  A.substConcepts (leExpandAtom T hT)

private lemma subst_not_mentions (σ : ConceptName → LEConcept RBox RDia ConceptName)
    (C : LEConcept RBox RDia ConceptName) (A : ConceptName)
    (hσ : ∀ B : ConceptName, C.Mentions B → ¬ (σ B).Mentions A) :
    ¬ (C.subst σ).Mentions A := by
  induction C with
  | atom B => exact hσ B rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    simp only [LEConcept.subst_and, LEConcept.subst_or, LEConcept.mentions_and,
      LEConcept.mentions_or, not_or]
    exact ⟨ih₁ fun _ h ↦ hσ _ (.inl h), ih₂ fun _ h ↦ hσ _ (.inr h)⟩
  | dia _ _ ih | box _ _ ih => simp [ih hσ]
/-- No left-hand side concept of `T` is mentioned in `leExpandAtom T hT A`. -/
theorem leExpandAtom_not_mentions_lhs [DecidableEq ConceptName]
    (T : LETBoxOfDefs RBox RDia ConceptName) (hT : LEIsAcyclicTBox T) (A : ConceptName) :
    ∀ d ∈ T, ¬ (leExpandAtom T hT A).Mentions d.lhs := by
  refine @WellFounded.induction ConceptName (LEDirectDep T) (wellFounded_leDirectDep T hT)
    (fun A ↦ ∀ d ∈ T, ¬ (leExpandAtom T hT A).Mentions d.lhs) A fun A ih d hdT ↦ ?_
  rw [leExpandAtom_eq]; split
  · rename_i h; simp only [LEConcept.mentions_atom]; rintro rfl
    exact (findConceptDef?_eq_none_iff T hT.2 d.lhs).1 h d hdT rfl
  · rename_i d₀ h; obtain ⟨hd₀T, hd₀l⟩ := (findConceptDef?_eq_some_iff T hT.2 A d₀).1 h
    exact subst_not_mentions _ d₀.rhs d.lhs fun B hB ↦ ih B ⟨d₀, hd₀T, hd₀l, hB⟩ d hdT
/-- No left-hand side concept of `T` is mentioned in `leUnravelConcept T hT C`. -/
theorem leUnravelConcept_not_mentions_lhs [DecidableEq ConceptName]
    (T : LETBoxOfDefs RBox RDia ConceptName) (hT : LEIsAcyclicTBox T)
    (C : LEConcept RBox RDia ConceptName) :
    ∀ d ∈ T, ¬ (leUnravelConcept T hT C).Mentions d.lhs :=
  fun d hdT ↦ subst_not_mentions _ C d.lhs fun B _ ↦ leExpandAtom_not_mentions_lhs T hT B d hdT
/-- Unravelling any acyclic $\mathrm{LE}$-$\mathcal{ALC}$ TBox `T` yields a completely unravelled
TBox. -/
theorem leIsCompletelyUnravelledTBox_unravelTBox
    [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName]
    (T : LETBoxOfDefs RBox RDia ConceptName) (hT : LEIsAcyclicTBox T) :
    LEIsCompletelyUnravelledTBox (leUnravelTBox T hT) := by
  have huniq : ∀ d₁ ∈ leUnravelTBox T hT, ∀ d₂ ∈ leUnravelTBox T hT,
      d₁.lhs = d₂.lhs → d₁ = d₂ := by
    intro d₁ hd₁ d₂ hd₂ hlhs
    obtain ⟨d₁', hd₁'T, rfl⟩ := Finset.mem_image.mp hd₁
    obtain ⟨d₂', hd₂'T, rfl⟩ := Finset.mem_image.mp hd₂
    obtain rfl : d₁' = d₂' := hT.2 d₁' hd₁'T d₂' hd₂'T hlhs; rfl
  have hno : ∀ d₁ ∈ leUnravelTBox T hT, ∀ d₂ ∈ leUnravelTBox T hT,
      ¬ d₂.rhs.Mentions d₁.lhs := by
    intro d₁ hd₁ d₂ hd₂
    obtain ⟨d₁', hd₁'T, rfl⟩ := Finset.mem_image.mp hd₁
    obtain ⟨d₂', _, rfl⟩ := Finset.mem_image.mp hd₂
    exact leUnravelConcept_not_mentions_lhs T hT d₂'.rhs d₁' hd₁'T
  exact ⟨leIsAcyclicTBox_of_no_lhs_in_rhs _ huniq hno, hno⟩
end TBoxAcyclicity

section UnravellingSemantics
variable [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName]

private lemma eval_leExpandAtom_of_satisfies
    (I : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (T : LETBoxOfDefs RBox RDia ConceptName) (hT : LEIsAcyclicTBox T)
    (hI : I.SatisfiesTBox T.toTBox) (A : ConceptName) :
    (leExpandAtom T hT A).eval I = I.conceptVal A := by
  refine @WellFounded.induction ConceptName (LEDirectDep T) (wellFounded_leDirectDep T hT)
    (fun A ↦ (leExpandAtom T hT A).eval I = I.conceptVal A) A fun A ih ↦ ?_
  rw [leExpandAtom_eq]; split
  · rfl
  · rename_i d h; obtain ⟨hdT, hdl⟩ := (findConceptDef?_eq_some_iff T hT.2 A d).1 h
    rw [LEConcept.eval_subst, LEConcept.eval_eq_of_forall_mentions I _ _ d.rhs
      fun B hB ↦ ih B ⟨d, hdT, hdl, hB⟩, ← hdl]
    exact (hI d.toTBoxAxiom (Finset.mem_image_of_mem _ hdT)).symm

/-- In any model of an acyclic TBox `T`, every concept evaluates to the same formal concept as its
complete unravelling. -/
theorem leUnravelConcept_eval_eq_of_satisfies
    {I : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName}
    {T : LETBoxOfDefs RBox RDia ConceptName}
    (hT : LEIsAcyclicTBox T) (hI : I.SatisfiesTBox T.toTBox)
    (C : LEConcept RBox RDia ConceptName) :
    (leUnravelConcept T hT C).eval I = C.eval I := by
  rw [leUnravelConcept, LEConcept.eval_subst]
  exact LEConcept.eval_eq_of_forall_mentions I _ _ C
    fun A _ ↦ eval_leExpandAtom_of_satisfies I T hT hI A

/-- Semantic equivalence of an acyclic TBox `T` and its complete unravelling `leUnravelTBox T hT`.
-/
theorem satisfiesTBox_unravelTBox_iff
    (I : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (T : LETBoxOfDefs RBox RDia ConceptName) (hT : LEIsAcyclicTBox T) :
    I.SatisfiesTBox (leUnravelTBox T hT).toTBox ↔ I.SatisfiesTBox T.toTBox := by
  refine ⟨fun hU ax hax ↦ ?_, fun hI ax hax ↦ ?_⟩
  · obtain ⟨d, hdT, rfl⟩ := Finset.mem_image.mp hax
    have hatom : ∀ A : ConceptName, (leExpandAtom T hT A).eval I = I.conceptVal A := fun A ↦ by
      rw [leExpandAtom_eq]; split
      · rfl
      · rename_i d₀ h; obtain ⟨hd₀T, hd₀l⟩ := (findConceptDef?_eq_some_iff T hT.2 A d₀).1 h
        rw [← hd₀l]
        exact (hU _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hd₀T))).symm
    have hdU : I.conceptVal d.lhs = (leUnravelConcept T hT d.rhs).eval I :=
      hU _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hdT))
    rw [LEConceptDef.toTBoxAxiom, LEInterpretation.satisfiesTBoxAxiom_iff, LEConcept.eval_atom,
      hdU, leUnravelConcept, LEConcept.eval_subst]
    exact LEConcept.eval_eq_of_forall_mentions I _ _ d.rhs fun A _ ↦ hatom A
  · obtain ⟨d', hd'U, rfl⟩ := Finset.mem_image.mp hax
    obtain ⟨d, hdT, rfl⟩ := Finset.mem_image.mp hd'U
    have hdI : I.conceptVal d.lhs = d.rhs.eval I :=
      hI d.toTBoxAxiom (Finset.mem_image_of_mem _ hdT)
    rw [LEConceptDef.toTBoxAxiom, LEInterpretation.satisfiesTBoxAxiom_iff, LEConcept.eval_atom, hdI]
    exact (leUnravelConcept_eval_eq_of_satisfies hT hI d.rhs).symm

/-- Canonical model expansion of `I` along an acyclic TBox `T`, interpreting each atomic concept
`A` as `(leExpandAtom T hT A).eval I`. -/
def LEInterpretation.expandWithTBox
    (I : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (T : LETBoxOfDefs RBox RDia ConceptName) (hT : LEIsAcyclicTBox T) :
    LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName :=
  I.withConceptVal fun A ↦ (leExpandAtom T hT A).eval I

/-- For any interpretation `I` and acyclic TBox `T`, `I.expandWithTBox T hT` satisfies `T`. -/
theorem satisfiesTBox_expandWithTBox
    (I : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (T : LETBoxOfDefs RBox RDia ConceptName) (hT : LEIsAcyclicTBox T) :
    (I.expandWithTBox T hT).SatisfiesTBox T.toTBox := by
  rw [← satisfiesTBox_unravelTBox_iff (I.expandWithTBox T hT) T hT]
  intro ax hax
  obtain ⟨d', hd'U, rfl⟩ := Finset.mem_image.mp hax
  obtain ⟨d, hdT, rfl⟩ := Finset.mem_image.mp hd'U
  change (leExpandAtom T hT d.lhs).eval I =
    (leUnravelConcept T hT d.rhs).eval (I.expandWithTBox T hT)
  have hexp : leExpandAtom T hT d.lhs = leUnravelConcept T hT d.rhs := by
    rw [leExpandAtom_eq, findConceptDef?_eq_some T hT.2 hdT rfl]; rfl
  rw [hexp]
  refine LEConcept.eval_eq_of_forall_mentions I _ _ (leUnravelConcept T hT d.rhs) fun A hA ↦ ?_
  rw [leExpandAtom_eq]; split
  · rfl
  · rename_i d₀ h; obtain ⟨hd₀T, hd₀l⟩ := (findConceptDef?_eq_some_iff T hT.2 A d₀).1 h
    exact False.elim (leUnravelConcept_not_mentions_lhs T hT d.rhs d₀ hd₀T (hd₀l ▸ hA))

/-- `I.expandWithTBox T hT` is a model of `(A, T)` iff `I` satisfies the unravelled ABox
`leUnravelABox T hT A`. -/
theorem isModel_expandWithTBox_iff [DecidableEq OBJ] [DecidableEq FEAT]
    (I : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (A : LEABox OBJ FEAT RBox RDia ConceptName)
    (T : LETBoxOfDefs RBox RDia ConceptName) (hT : LEIsAcyclicTBox T) :
    (I.expandWithTBox T hT).IsModel ⟨A, T.toTBox⟩ ↔ I.SatisfiesABox (leUnravelABox T hT A) := by
  rw [LEInterpretation.isModel_iff, leUnravelABox, LEInterpretation.satisfiesABox_substConcepts_iff]
  exact ⟨fun ⟨hA, _⟩ ↦ hA, fun hA ↦ ⟨hA, satisfiesTBox_expandWithTBox I T hT⟩⟩

/-- Reduction of knowledge base consistency with an acyclic TBox `T` to ABox consistency via
TBox unravelling and ABox substitution: `(A, T)` is consistent iff `leUnravelABox T hT A` is
consistent. -/
theorem isConsistentKB_iff_isConsistentABox_unravelABox [DecidableEq OBJ] [DecidableEq FEAT]
    (A : LEABox OBJ FEAT RBox RDia ConceptName)
    (T : LETBoxOfDefs RBox RDia ConceptName) (hT : LEIsAcyclicTBox T) :
    IsConsistentKB ⟨A, T.toTBox⟩ ↔ IsConsistentABox (leUnravelABox T hT A) := by
  refine ⟨fun ⟨I, hA, hT_sat⟩ ↦ ⟨I, ?_⟩, fun ⟨I, hA⟩ ↦ ?_⟩
  · rw [leUnravelABox, LEInterpretation.satisfiesABox_substConcepts_iff]
    intro φ hφ
    have hconcept : ∀ C : LEConcept RBox RDia ConceptName,
        C.eval (I.withConceptVal fun B ↦ (leExpandAtom T hT B).eval I) = C.eval I := by
      intro C; rw [← LEConcept.eval_subst]; exact leUnravelConcept_eval_eq_of_satisfies hT hT_sat C
    rcases φ with (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩) | (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩) <;>
      first | (cases β <;> exact hA _ hφ) | simpa [hconcept] using hA _ hφ
  · exact ⟨I.expandWithTBox T hT, (isModel_expandWithTBox_iff I A T hT).2 hA⟩

/-- Consistency of `(A, T)` is invariant under replacing `T` with its complete unravelling
`leUnravelTBox T hT`. -/
theorem isConsistentKB_iff_isConsistentKB_unravelTBox
    (A : LEABox OBJ FEAT RBox RDia ConceptName)
    (T : LETBoxOfDefs RBox RDia ConceptName) (hT : LEIsAcyclicTBox T) :
    IsConsistentKB ⟨A, T.toTBox⟩ ↔ IsConsistentKB ⟨A, (leUnravelTBox T hT).toTBox⟩ := by
  simp only [isConsistentKB_iff, LEInterpretation.isModel_iff]
  exact exists_congr fun I ↦ and_congr_right fun _ ↦ (satisfiesTBox_unravelTBox_iff I T hT).symm
end UnravellingSemantics

end AcyclicAndUnravelledTBoxes

end Papers.arxiv_2307_09561
