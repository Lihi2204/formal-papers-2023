module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico M. Vitale, "Completion under strong
   homotopy cokernels", arXiv:2310.00279, https://arxiv.org/abs/2310.00279, DOI:
   https://doi.org/10.70930/tac/p06rr0xs. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Exact.HomotopyTorsion.HomotopyKernel
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Categories with Nullhomotopies and Their Strict 2-Category

This module formalizes the first part of Section 2 of *Completion under strong homotopy cokernels*
(Enrico M. Vitale, `arXiv:2310.00279`) under standard Lean axioms:

- the initial-object nullhomotopy structure `ofIsInitial` / `ofInitial` ($\Theta_\emptyset$);
- bridge aliases identifying `Arrow.nullhomotopyStructure` ($\Theta_\Delta$) with the canonical
  pre-pointed adjoint triple `Arrow.adjunctionTriple` and its precoradical/preradical isomorphisms;
- the 2-cell nullhomotopy structures `ofBicategoryZero` and `ofBicategoryToZero` on a strict
  2-category with zero morphisms, together with their specializations `ofBicategoryZeroObject` and
  `ofBicategoryToZeroObject` for a strict 2-category with a zero object;
- morphisms `NullhomotopyFunctor` and 2-morphisms `NullhomotopyNatTrans` between categories with
  nullhomotopies, automatic 2-cell invertibility from underlying natural isomorphisms
  (`NullhomotopyNatTrans.invOfNatIso`, `NullhomotopyNatTrans.isIso_iff_isIso_toNatTrans`), and the
  strict 2-category `NullhomotopyCat`.

## Main declarations

- `Papers.arxiv_2310_00279.ofIsInitial`, `ofIsInitialMk`, `ofInitial`, `ofInitialMk`
- `Papers.arxiv_2310_00279.arrowNullhomotopyStructure`, `arrowAdjunctionTriple`,
  `arrowNullhomotopyStructureIsoPrecoradical`, `arrowNullhomotopyStructureIsoPreradical`
- `Papers.arxiv_2310_00279.ofBicategoryZero`, `ofBicategoryZeroMk`, `ofBicategoryZeroEquiv`,
  `ofBicategoryToZero`, `ofBicategoryToZeroMk`, `ofBicategoryToZeroEquiv`,
  `ofBicategoryZeroObject`, `ofBicategoryToZeroObject`
- `Papers.arxiv_2310_00279.NullhomotopyFunctor`, `NullhomotopyFunctor.id`,
  `NullhomotopyFunctor.comp`
- `Papers.arxiv_2310_00279.NullhomotopyNatTrans`, `NullhomotopyNatTrans.vId`,
  `NullhomotopyNatTrans.vcomp`, `NullhomotopyNatTrans.whiskerLeft`,
  `NullhomotopyNatTrans.whiskerRight`, `NullhomotopyNatTrans.invOfNatIso`,
  `NullhomotopyNatTrans.isIso_of_isIso_toNatTrans`,
  `NullhomotopyNatTrans.isIso_iff_isIso_toNatTrans`
- `Papers.arxiv_2310_00279.NullhomotopyCat`, `NullhomotopyCat.instBicategory`,
  `NullhomotopyCat.instStrictBicategory`, `NullhomotopyCat.instCategory`

## Source correspondence

Corresponds to `main.tex` (`\label{SecCatNull}`, `arXiv:2310.00279`):
- `\label{DefNullHom}` -> `CategoryTheory.NullhomotopyStructure`
- `\label{ExNullHom}` (1) -> `ofIsInitial`, `ofIsInitialMk`, `ofInitial`, `ofInitialMk`
- `\label{ExNullHom}` (2) -> `arrowNullhomotopyStructure`, `arrowAdjunctionTriple`,
  `arrowNullhomotopyStructureIsoPrecoradical`, `arrowNullhomotopyStructureIsoPreradical`
- `\label{ExNullHom}` (3) -> `ofBicategoryZero`, `ofBicategoryToZero`,
  `ofBicategoryZeroObject`, `ofBicategoryToZeroObject`
- `\label{DefFunctNullHom}` -> `NullhomotopyFunctor`, `NullhomotopyNatTrans`
- `\label{Rem2Cat}` -> `NullhomotopyCat`, `NullhomotopyCat.instBicategory`,
  `NullhomotopyCat.instStrictBicategory`, `NullhomotopyNatTrans.invOfNatIso`,
  `NullhomotopyNatTrans.isIso_iff_isIso_toNatTrans`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_00279

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

/-! ## Initial-object nullhomotopy structure -/

section Initial
universe v u
variable {A : Type u} [Category.{v} A]

/-- The nullhomotopy structure associated to an initial object witness `hI : IsInitial I`:
nullhomotopies on `g : B ⟶ C` are morphisms `φ : B ⟶ I` satisfying `φ ≫ hI.to C = g`, with
two-sided whiskering sending `φ` to `f ≫ φ`. -/
@[implicit_reducible]
def ofIsInitial {I : A} (hI : IsInitial I) : NullhomotopyStructure.{v} A where
  hom {B C} g := { φ : B ⟶ I // φ ≫ hI.to C = g }
  whisker {_ _ C D} {_} f φ h :=
    ⟨f ≫ φ.1, by
      rw [Category.assoc, hI.hom_ext (hI.to D) (hI.to C ≫ h),
        ← Category.assoc φ.1 (hI.to C) h, φ.2]⟩
  whisker_id φ := (Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).2 (Category.id_comp φ.1)
  whisker_comp f' f φ h h' :=
    (Subtype.heq_iff_coe_eq (fun _ ↦ by simp only [Category.assoc])).2 (Category.assoc f' f φ.1)

/-- Construct a nullhomotopy in `ofIsInitial hI` from `φ : B ⟶ I` with `φ ≫ hI.to C = g`. -/
def ofIsInitialMk {I : A} (hI : IsInitial I) {B C : A} {g : B ⟶ C} (φ : B ⟶ I)
    (hφ : φ ≫ hI.to C = g) : (ofIsInitial hI).hom g := ⟨φ, hφ⟩

@[simp] lemma ofIsInitialMk_val {I : A} (hI : IsInitial I) {B C : A} {g : B ⟶ C} (φ : B ⟶ I)
    (hφ : φ ≫ hI.to C = g) : (ofIsInitialMk hI φ hφ).1 = φ := rfl
lemma ofIsInitial_hom_eq {I : A} (hI : IsInitial I) {B C : A} {g : B ⟶ C}
    (φ : (ofIsInitial hI).hom g) : φ.1 ≫ hI.to C = g := φ.2
@[ext] lemma ofIsInitial_hom_ext {I : A} (hI : IsInitial I) {B C : A} {g : B ⟶ C}
    {φ ψ : (ofIsInitial hI).hom g} (h : φ.1 = ψ.1) : φ = ψ := Subtype.ext h
@[simp] lemma ofIsInitial_congr_val {I : A} (hI : IsInitial I) {B C : A} {g₁ g₂ : B ⟶ C}
    (e : g₁ = g₂) (φ : (ofIsInitial hI).hom g₁) : ((ofIsInitial hI).congr e φ).1 = φ.1 := by
  subst e; rfl
@[simp] lemma ofIsInitial_whisker_val {I : A} (hI : IsInitial I) {W B C D : A} {g : B ⟶ C}
    (f : W ⟶ B) (φ : (ofIsInitial hI).hom g) (h : C ⟶ D) :
    ((ofIsInitial hI).whisker f φ h).1 = f ≫ φ.1 := rfl
@[simp] lemma ofIsInitial_whiskerLeft_val {I : A} (hI : IsInitial I) {W B C : A} {g : B ⟶ C}
    (f : W ⟶ B) (φ : (ofIsInitial hI).hom g) :
    ((ofIsInitial hI).whiskerLeft f φ).1 = f ≫ φ.1 := by
  simp [NullhomotopyStructure.whiskerLeft_def]
@[simp] lemma ofIsInitial_whiskerRight_val {I : A} (hI : IsInitial I) {B C D : A} {g : B ⟶ C}
    (φ : (ofIsInitial hI).hom g) (h : C ⟶ D) :
    ((ofIsInitial hI).whiskerRight φ h).1 = φ.1 := by
  simp [NullhomotopyStructure.whiskerRight_def]

/-- The initial-object nullhomotopy structure on a category `A` equipped with `[HasInitial A]`. -/
@[implicit_reducible]
noncomputable def ofInitial (A : Type u) [Category.{v} A] [HasInitial A] :
    NullhomotopyStructure.{v} A := ofIsInitial initialIsInitial

lemma ofInitial_def (A : Type u) [Category.{v} A] [HasInitial A] :
    ofInitial A = ofIsInitial initialIsInitial := rfl

/-- Construct a nullhomotopy in `ofInitial A` from `φ : B ⟶ ⊥_ A` with `φ ≫ initial.to C = g`. -/
noncomputable def ofInitialMk [HasInitial A] {B C : A} {g : B ⟶ C} (φ : B ⟶ ⊥_ A)
    (hφ : φ ≫ initial.to C = g) : (ofInitial A).hom g := ⟨φ, hφ⟩

@[simp] lemma ofInitialMk_val [HasInitial A] {B C : A} {g : B ⟶ C} (φ : B ⟶ ⊥_ A)
    (hφ : φ ≫ initial.to C = g) : (ofInitialMk φ hφ).1 = φ := rfl
lemma ofInitial_hom_eq [HasInitial A] {B C : A} {g : B ⟶ C}
    (φ : (ofInitial A).hom g) : φ.1 ≫ initial.to C = g := φ.2
@[ext] lemma ofInitial_hom_ext [HasInitial A] {B C : A} {g : B ⟶ C}
    {φ ψ : (ofInitial A).hom g} (h : φ.1 = ψ.1) : φ = ψ := Subtype.ext h
@[simp] lemma ofInitial_congr_val [HasInitial A] {B C : A} {g₁ g₂ : B ⟶ C} (e : g₁ = g₂)
    (φ : (ofInitial A).hom g₁) : ((ofInitial A).congr e φ).1 = φ.1 := by subst e; rfl
@[simp] lemma ofInitial_whisker_val [HasInitial A] {W B C D : A} {g : B ⟶ C}
    (f : W ⟶ B) (φ : (ofInitial A).hom g) (h : C ⟶ D) :
    ((ofInitial A).whisker f φ h).1 = f ≫ φ.1 := rfl
@[simp] lemma ofInitial_whiskerLeft_val [HasInitial A] {W B C : A} {g : B ⟶ C}
    (f : W ⟶ B) (φ : (ofInitial A).hom g) :
    ((ofInitial A).whiskerLeft f φ).1 = f ≫ φ.1 :=
  ofIsInitial_whiskerLeft_val initialIsInitial f φ
@[simp] lemma ofInitial_whiskerRight_val [HasInitial A] {B C D : A} {g : B ⟶ C}
    (φ : (ofInitial A).hom g) (h : C ⟶ D) :
    ((ofInitial A).whiskerRight φ h).1 = φ.1 :=
  ofIsInitial_whiskerRight_val initialIsInitial φ h
end Initial

/-! ## Arrow-category nullhomotopy structure and adjoint triple bridge -/

section ArrowBridge
universe v u
variable (A : Type u) [Category.{v} A]

/-- The diagonal-filler nullhomotopy structure on `Arrow A`, re-exported from
`CategoryTheory.Arrow.nullhomotopyStructure`. -/
abbrev arrowNullhomotopyStructure : NullhomotopyStructure.{v} (Arrow A) :=
  Arrow.nullhomotopyStructure A

/-- The pre-pointed adjoint triple `Arrow.rightFunc ⊣ Arrow.idFunc A ⊣ Arrow.leftFunc` on
`Arrow A`, re-exported from `CategoryTheory.Arrow.adjunctionTriple`. -/
abbrev arrowAdjunctionTriple :
    Adjunction.Triple (Arrow.rightFunc : Arrow A ⥤ A) (Arrow.idFunc A) Arrow.leftFunc :=
  Arrow.adjunctionTriple A

/-- Identification of `Arrow.nullhomotopyStructure A` with the precoradical nullhomotopy
structure induced by the adjunction `Arrow.rightFunc ⊣ Arrow.idFunc A`. -/
def arrowNullhomotopyStructureIsoPrecoradical :
    Arrow.nullhomotopyStructure A ≅
      NullhomotopyStructure.ofPrecoradical (Arrow.adjunctionTriple A).adj₁.unit :=
  Arrow.nullhomotopyStructureIsoPrecoradical A

/-- Identification of `Arrow.nullhomotopyStructure A` with the preradical nullhomotopy
structure induced by the adjunction `Arrow.idFunc A ⊣ Arrow.leftFunc`. -/
def arrowNullhomotopyStructureIsoPreradical :
    Arrow.nullhomotopyStructure A ≅
      NullhomotopyStructure.ofPreradical (Arrow.adjunctionTriple A).adj₂.counit :=
  Arrow.nullhomotopyStructureIsoPreradical A
end ArrowBridge

/-! ## 2-categorical nullhomotopy structures with zero morphisms or zero object -/

section BicategoryZero
universe w v u
open Bicategory

private lemma heq_eqToHom_comp_eqToHom {B : Type u} [Bicategory.{w, v} B]
    {X Y : B} {f₁ f₂ g₁ g₂ : X ⟶ Y} (hf : f₂ = f₁) (hg : g₁ = g₂) (α : f₁ ⟶ g₁) :
    HEq (eqToHom hf ≫ α ≫ eqToHom hg) α := by subst hf hg; simp

private lemma strict_whisker_comp_heq {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
    {V W X Y Z U : B} {a b : X ⟶ Y} (f' : V ⟶ W) (f : W ⟶ X) (α : a ⟶ b) (h : Y ⟶ Z)
    (h' : Z ⟶ U) {p₁ p₂ : V ⟶ U}
    (hp₁ : p₁ = ((f' ≫ f) ≫ a) ≫ h ≫ h') (hp₂ : ((f' ≫ f) ≫ b) ≫ h ≫ h' = p₂)
    {q₁ q₂ : V ⟶ U} {r₁ r₂ : W ⟶ Z}
    (hr₁ : r₁ = (f ≫ a) ≫ h) (hr₂ : (f ≫ b) ≫ h = r₂)
    (hq₁ : q₁ = (f' ≫ r₁) ≫ h') (hq₂ : (f' ≫ r₂) ≫ h' = q₂) :
    HEq (eqToHom hp₁ ≫ (((f' ≫ f) ◁ α) ▷ (h ≫ h')) ≫ eqToHom hp₂)
      (eqToHom hq₁ ≫ ((f' ◁ (eqToHom hr₁ ≫ ((f ◁ α) ▷ h) ≫ eqToHom hr₂)) ▷ h') ≫
        eqToHom hq₂) := by
  have hL : (f' ≫ f) ◁ α =
      eqToHom (Bicategory.Strict.assoc f' f a) ≫ f' ◁ (f ◁ α) ≫
        eqToHom (Bicategory.Strict.assoc f' f b).symm := by
    simp [Bicategory.comp_whiskerLeft, Bicategory.Strict.associator_eqToIso]
  have hR : ∀ {u v : V ⟶ Y} (η : u ⟶ v),
      η ▷ (h ≫ h') = eqToHom (Bicategory.Strict.assoc u h h').symm ≫ (η ▷ h) ▷ h' ≫
        eqToHom (Bicategory.Strict.assoc v h h') := fun η ↦ by
    simp [Bicategory.whiskerRight_comp, Bicategory.Strict.associator_eqToIso]
  have hA : f' ◁ ((f ◁ α) ▷ h) =
      eqToHom (Bicategory.Strict.assoc f' (f ≫ a) h).symm ≫ (f' ◁ (f ◁ α)) ▷ h ≫
        eqToHom (Bicategory.Strict.assoc f' (f ≫ b) h) := by
    simp [Bicategory.whisker_assoc, Bicategory.Strict.associator_eqToIso]
  rw [hL]
  simp only [Bicategory.comp_whiskerRight, hR, hA, Bicategory.whiskerLeft_comp,
    Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans]
  exact (heq_eqToHom_comp_eqToHom _ _ _).trans (heq_eqToHom_comp_eqToHom _ _ _).symm

/-- The nullhomotopy structure on a strict 2-category `B` with zero morphisms whose nullhomotopies
on `g : X ⟶ Y` are the 2-cells `(0 : X ⟶ Y) ⟶ g`. -/
@[implicit_reducible]
def ofBicategoryZero (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B]
    [HasZeroMorphisms B] : NullhomotopyStructure.{w} B where
  hom {X Y} g := ((0 : X ⟶ Y) ⟶ g)
  whisker {W X Y Z} {g} f α h :=
    eqToHom (by simp : (0 : W ⟶ Z) = (f ≫ (0 : X ⟶ Y)) ≫ h) ≫
      ((f ◁ α) ▷ h) ≫ eqToHom (Category.assoc f g h)
  whisker_id {X Y} {g} α := by
    simp only [Bicategory.whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso,
      Bicategory.id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    exact heq_eqToHom_comp_eqToHom _ _ α
  whisker_comp f' f α h h' := by
    exact strict_whisker_comp_heq f' f α h h' _ _ _ _ _ _

/-- Construct a nullhomotopy in `ofBicategoryZero B` from a 2-cell `α : (0 : X ⟶ Y) ⟶ g`. -/
def ofBicategoryZeroMk {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
    [HasZeroMorphisms B] {X Y : B} {g : X ⟶ Y} (α : (0 : X ⟶ Y) ⟶ g) :
    (ofBicategoryZero B).hom g := α

/-- Equivalence identifying `(ofBicategoryZero B).hom g` with the type of 2-cells `0 ⟶ g`. -/
def ofBicategoryZeroEquiv {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
    [HasZeroMorphisms B] {X Y : B} (g : X ⟶ Y) :
    (ofBicategoryZero B).hom g ≃ ((0 : X ⟶ Y) ⟶ g) := Equiv.refl _

@[simp] lemma ofBicategoryZero_whisker {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
    [HasZeroMorphisms B] {W X Y Z : B} {g : X ⟶ Y} (f : W ⟶ X)
    (α : (ofBicategoryZero B).hom g) (h : Y ⟶ Z) :
    (ofBicategoryZero B).whisker f α h =
      eqToHom (by simp : (0 : W ⟶ Z) = (f ≫ (0 : X ⟶ Y)) ≫ h) ≫
        ((f ◁ α) ▷ h) ≫ eqToHom (Category.assoc f g h) := rfl

@[simp] lemma ofBicategoryZero_congr {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
    [HasZeroMorphisms B] {X Y : B} {g₁ g₂ : X ⟶ Y} (e : g₁ = g₂)
    (α : (ofBicategoryZero B).hom g₁) :
    (ofBicategoryZero B).congr e α = α ≫ eqToHom e := by subst e; simp

/-- The dual nullhomotopy structure on a strict 2-category `B` with zero morphisms whose
nullhomotopies on `g : X ⟶ Y` are the 2-cells `g ⟶ (0 : X ⟶ Y)`. -/
@[implicit_reducible]
def ofBicategoryToZero (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B]
    [HasZeroMorphisms B] : NullhomotopyStructure.{w} B where
  hom {X Y} g := (g ⟶ (0 : X ⟶ Y))
  whisker {W X Y Z} {g} f α h :=
    eqToHom (Category.assoc f g h).symm ≫ ((f ◁ α) ▷ h) ≫
      eqToHom (by simp : (f ≫ (0 : X ⟶ Y)) ≫ h = (0 : W ⟶ Z))
  whisker_id {X Y} {g} α := by
    simp only [Bicategory.whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso,
      Bicategory.id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    exact heq_eqToHom_comp_eqToHom _ _ α
  whisker_comp f' f α h h' := by
    exact strict_whisker_comp_heq f' f α h h' _ _ _ _ _ _

/-- Construct a nullhomotopy in `ofBicategoryToZero B` from a 2-cell `α : g ⟶ (0 : X ⟶ Y)`. -/
def ofBicategoryToZeroMk {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
    [HasZeroMorphisms B] {X Y : B} {g : X ⟶ Y} (α : g ⟶ (0 : X ⟶ Y)) :
    (ofBicategoryToZero B).hom g := α

/-- Equivalence identifying `(ofBicategoryToZero B).hom g` with the type of 2-cells `g ⟶ 0`. -/
def ofBicategoryToZeroEquiv {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
    [HasZeroMorphisms B] {X Y : B} (g : X ⟶ Y) :
    (ofBicategoryToZero B).hom g ≃ (g ⟶ (0 : X ⟶ Y)) := Equiv.refl _

@[simp] lemma ofBicategoryToZero_whisker {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
    [HasZeroMorphisms B] {W X Y Z : B} {g : X ⟶ Y} (f : W ⟶ X)
    (α : (ofBicategoryToZero B).hom g) (h : Y ⟶ Z) :
    (ofBicategoryToZero B).whisker f α h =
      eqToHom (Category.assoc f g h).symm ≫ ((f ◁ α) ▷ h) ≫
        eqToHom (by simp : (f ≫ (0 : X ⟶ Y)) ≫ h = (0 : W ⟶ Z)) := rfl

@[simp] lemma ofBicategoryToZero_congr {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
    [HasZeroMorphisms B] {X Y : B} {g₁ g₂ : X ⟶ Y} (e : g₁ = g₂)
    (α : (ofBicategoryToZero B).hom g₁) :
    (ofBicategoryToZero B).congr e α = eqToHom e.symm ≫ α := by subst e; simp

/-- The nullhomotopy structure of 2-cells with domain the zero arrow on a strict 2-category `B`
whose underlying category has a zero object. -/
@[implicit_reducible]
noncomputable def ofBicategoryZeroObject (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B]
    [HasZeroObject B] : NullhomotopyStructure.{w} B :=
  @ofBicategoryZero B _ _ HasZeroObject.zeroMorphismsOfZeroObject

/-- The nullhomotopy structure of 2-cells with codomain the zero arrow on a strict 2-category `B`
whose underlying category has a zero object. -/
@[implicit_reducible]
noncomputable def ofBicategoryToZeroObject (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B]
    [HasZeroObject B] : NullhomotopyStructure.{w} B :=
  @ofBicategoryToZero B _ _ HasZeroObject.zeroMorphismsOfZeroObject

lemma ofBicategoryZeroObject_def (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B]
    [HasZeroObject B] :
    ofBicategoryZeroObject B =
      @ofBicategoryZero B _ _ HasZeroObject.zeroMorphismsOfZeroObject := rfl

lemma ofBicategoryToZeroObject_def (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B]
    [HasZeroObject B] :
    ofBicategoryToZeroObject B =
      @ofBicategoryToZero B _ _ HasZeroObject.zeroMorphismsOfZeroObject := rfl
end BicategoryZero

/-! ## Morphisms and 2-morphisms between categories with nullhomotopies -/

section FunctorsAndNatTrans
universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

/-- A morphism `(A, Θ₁) → (B, Θ₂)` of categories with nullhomotopies consists of a functor
`toFunctor : A ⥤ B` together with maps `Θ₁.hom g → Θ₂.hom (toFunctor.map g)` compatible with
two-sided whiskering. -/
structure NullhomotopyFunctor {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (Θ₁ : NullhomotopyStructure.{w₁} A) (Θ₂ : NullhomotopyStructure.{w₂} B) :
    Type (max u₁ v₁ w₁ u₂ v₂ w₂) where
  /-- Underlying functor `A ⥤ B`. -/
  toFunctor : A ⥤ B
  /-- Action on nullhomotopies over morphisms `g : X ⟶ Y` in `A`. -/
  mapNullhomotopy {X Y : A} {g : X ⟶ Y} : Θ₁.hom g → Θ₂.hom (toFunctor.map g)
  /-- Compatibility with two-sided whiskering. -/
  map_whisker {W X Y Z : A} {g : X ⟶ Y} (f : W ⟶ X) (φ : Θ₁.hom g) (h : Y ⟶ Z) :
      mapNullhomotopy (Θ₁.whisker f φ h) =
        Θ₂.congr (by simp)
          (Θ₂.whisker (toFunctor.map f) (mapNullhomotopy φ) (toFunctor.map h)) := by cat_disch

namespace NullhomotopyFunctor
attribute [simp] map_whisker

lemma map_congr {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    (F : NullhomotopyFunctor Θ₁ Θ₂) {X Y : A} {g₁ g₂ : X ⟶ Y} (e : g₁ = g₂) (φ : Θ₁.hom g₁) :
    F.mapNullhomotopy (Θ₁.congr e φ) =
      Θ₂.congr (congrArg F.toFunctor.map e) (F.mapNullhomotopy φ) := by subst e; rfl

private lemma whisker_congr_left_eq {B : Type u₂} [Category.{v₂} B]
    (Θ : NullhomotopyStructure.{w₂} B) {W X Y Z : B} {g : X ⟶ Y}
    {f₁ f₂ : W ⟶ X} (hf : f₁ = f₂) (φ : Θ.hom g) (h : Y ⟶ Z) :
    Θ.whisker f₁ φ h = Θ.congr (by rw [hf]) (Θ.whisker f₂ φ h) := by subst hf; rfl

private lemma whisker_congr_right_eq {B : Type u₂} [Category.{v₂} B]
    (Θ : NullhomotopyStructure.{w₂} B) {W X Y Z : B} {g : X ⟶ Y}
    (f : W ⟶ X) (φ : Θ.hom g) {h₁ h₂ : Y ⟶ Z} (hh : h₁ = h₂) :
    Θ.whisker f φ h₁ = Θ.congr (by rw [hh]) (Θ.whisker f φ h₂) := by subst hh; rfl

@[simp] lemma map_whiskerLeft {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    (F : NullhomotopyFunctor Θ₁ Θ₂) {W X Y : A} {g : X ⟶ Y} (f : W ⟶ X) (φ : Θ₁.hom g) :
    F.mapNullhomotopy (Θ₁.whiskerLeft f φ) =
      Θ₂.congr (F.toFunctor.map_comp f g).symm
        (Θ₂.whiskerLeft (F.toFunctor.map f) (F.mapNullhomotopy φ)) := by
  rw [NullhomotopyStructure.whiskerLeft_def, F.map_congr, F.map_whisker,
    whisker_congr_right_eq Θ₂ (F.toFunctor.map f) (F.mapNullhomotopy φ) (F.toFunctor.map_id Y)]
  simp [NullhomotopyStructure.whiskerLeft_def]

@[simp] lemma map_whiskerRight {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    (F : NullhomotopyFunctor Θ₁ Θ₂) {X Y Z : A} {g : X ⟶ Y} (φ : Θ₁.hom g) (h : Y ⟶ Z) :
    F.mapNullhomotopy (Θ₁.whiskerRight φ h) =
      Θ₂.congr (F.toFunctor.map_comp g h).symm
        (Θ₂.whiskerRight (F.mapNullhomotopy φ) (F.toFunctor.map h)) := by
  rw [NullhomotopyStructure.whiskerRight_def, F.map_congr, F.map_whisker,
    whisker_congr_left_eq Θ₂ (F.toFunctor.map_id X) (F.mapNullhomotopy φ) (F.toFunctor.map h)]
  simp [NullhomotopyStructure.whiskerRight_def]

lemma ext_of_toFunctor_eq {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    {F G : NullhomotopyFunctor Θ₁ Θ₂} (hF : F.toFunctor = G.toFunctor)
    (hMap : ∀ ⦃X Y : A⦄ (g : X ⟶ Y) (φ : Θ₁.hom g),
      HEq (F.mapNullhomotopy φ) (G.mapNullhomotopy φ)) : F = G := by
  cases F with | mk toF mapF hwF =>
  cases G with | mk toG mapG hwG =>
  dsimp at hF; subst hF
  have hFun : @mapF = @mapG := by funext X Y g φ; exact eq_of_heq (hMap g φ)
  subst hFun; rfl

/-- Identity morphism on `(A, Θ)`. -/
@[simps] def id {A : Type u₁} [Category.{v₁} A] (Θ : NullhomotopyStructure.{w₁} A) :
    NullhomotopyFunctor Θ Θ where
  toFunctor := 𝟭 A
  mapNullhomotopy φ := φ
  map_whisker _ _ _ := rfl

/-- Composition of morphisms `(A, Θ₁) → (B, Θ₂) → (C, Θ₃)`. -/
@[simps] def comp {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {C : Type u₃} [Category.{v₃} C]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    {Θ₃ : NullhomotopyStructure.{w₃} C}
    (F : NullhomotopyFunctor Θ₁ Θ₂) (G : NullhomotopyFunctor Θ₂ Θ₃) :
    NullhomotopyFunctor Θ₁ Θ₃ where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  mapNullhomotopy φ := G.mapNullhomotopy (F.mapNullhomotopy φ)
  map_whisker f φ h := by
    dsimp only [Functor.comp_map]
    rw [F.map_whisker, G.map_congr, G.map_whisker, NullhomotopyStructure.congr_congr]

@[simp] lemma id_comp {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    (F : NullhomotopyFunctor Θ₁ Θ₂) : (id Θ₁).comp F = F := rfl
@[simp] lemma comp_id {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    (F : NullhomotopyFunctor Θ₁ Θ₂) : F.comp (id Θ₂) = F := rfl
@[simp] lemma comp_assoc {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {C : Type u₃} [Category.{v₃} C] {D : Type*} [Category D]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    {Θ₃ : NullhomotopyStructure.{w₃} C} {Θ₄ : NullhomotopyStructure D}
    (F : NullhomotopyFunctor Θ₁ Θ₂) (G : NullhomotopyFunctor Θ₂ Θ₃)
    (H : NullhomotopyFunctor Θ₃ Θ₄) : (F.comp G).comp H = F.comp (G.comp H) := rfl
end NullhomotopyFunctor

/-- A 2-morphism `α : F ⟹ G` between morphisms `(A, Θ₁) → (B, Θ₂)` is a natural transformation
`toNatTrans : F.toFunctor ⟶ G.toFunctor` commuting with nullhomotopies via whiskering. -/
structure NullhomotopyNatTrans {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}
    (F G : NullhomotopyFunctor Θ₁ Θ₂) : Type (max u₁ v₂) where
  /-- Underlying natural transformation `F.toFunctor ⟶ G.toFunctor`. -/
  toNatTrans : F.toFunctor ⟶ G.toFunctor
  /-- Compatibility `α_X ∘ G(φ) = F(φ) ∘ α_Y` for every nullhomotopy `φ : Θ₁.hom g`. -/
  naturality_nullhomotopy {X Y : A} {g : X ⟶ Y} (φ : Θ₁.hom g) :
      Θ₂.whiskerLeft (toNatTrans.app X) (G.mapNullhomotopy φ) =
        Θ₂.congr (toNatTrans.naturality g)
          (Θ₂.whiskerRight (F.mapNullhomotopy φ) (toNatTrans.app Y)) := by cat_disch

namespace NullhomotopyNatTrans
section CategoryOps
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
variable {Θ₁ : NullhomotopyStructure.{w₁} A} {Θ₂ : NullhomotopyStructure.{w₂} B}

@[ext] lemma ext {F G : NullhomotopyFunctor Θ₁ Θ₂} {α β : NullhomotopyNatTrans F G}
    (h : α.toNatTrans = β.toNatTrans) : α = β := by cases α; cases β; cases h; rfl

lemma whiskerRight_eq_whiskerLeft {F G : NullhomotopyFunctor Θ₁ Θ₂}
    (α : NullhomotopyNatTrans F G) {X Y : A} {g : X ⟶ Y} (φ : Θ₁.hom g) :
    Θ₂.whiskerRight (F.mapNullhomotopy φ) (α.toNatTrans.app Y) =
      Θ₂.congr (α.toNatTrans.naturality g).symm
        (Θ₂.whiskerLeft (α.toNatTrans.app X) (G.mapNullhomotopy φ)) := by
  rw [α.naturality_nullhomotopy φ, NullhomotopyStructure.congr_congr,
    NullhomotopyStructure.congr_rfl]

private lemma whiskerLeft_congr_left_eq {B : Type u₂} [Category.{v₂} B]
    (Θ : NullhomotopyStructure.{w₂} B) {W X Y : B} {g : X ⟶ Y}
    {f₁ f₂ : W ⟶ X} (hf : f₁ = f₂) (φ : Θ.hom g) :
    Θ.whiskerLeft f₁ φ = Θ.congr (by rw [hf]) (Θ.whiskerLeft f₂ φ) := by subst hf; rfl

private lemma whiskerRight_congr_right_eq {B : Type u₂} [Category.{v₂} B]
    (Θ : NullhomotopyStructure.{w₂} B) {X Y Z : B} {g : X ⟶ Y}
    (φ : Θ.hom g) {h₁ h₂ : Y ⟶ Z} (hh : h₁ = h₂) :
    Θ.whiskerRight φ h₁ = Θ.congr (by rw [hh]) (Θ.whiskerRight φ h₂) := by subst hh; rfl

private lemma whiskerLeft_cancel_left {B : Type u₂} [Category.{v₂} B]
    (Θ : NullhomotopyStructure.{w₂} B) {X Y Z : B} {e' : Y ⟶ X} {e : X ⟶ Y}
    (h : e' ≫ e = 𝟙 Y) {g : Y ⟶ Z} (φ : Θ.hom g) :
    Θ.whiskerLeft e' (Θ.whiskerLeft e φ) =
      Θ.congr (by rw [← Category.assoc, h, Category.id_comp]) φ := by
  calc
    Θ.whiskerLeft e' (Θ.whiskerLeft e φ)
      = Θ.congr (Category.assoc e' e g) (Θ.whiskerLeft (e' ≫ e) φ) :=
          (Θ.congr_whiskerLeft_comp e' e φ (Category.assoc e' e g)).symm
    _ = Θ.congr (by rw [← Category.assoc, h, Category.id_comp])
          (Θ.congr (Category.id_comp g) (Θ.whiskerLeft (𝟙 Y) φ)) := by
          rw [whiskerLeft_congr_left_eq Θ h φ, NullhomotopyStructure.congr_congr,
            NullhomotopyStructure.congr_congr]
    _ = Θ.congr (by rw [← Category.assoc, h, Category.id_comp]) φ := by
          rw [Θ.congr_whiskerLeft_id φ (Category.id_comp g)]

private lemma whiskerRight_cancel_right {B : Type u₂} [Category.{v₂} B]
    (Θ : NullhomotopyStructure.{w₂} B) {X Y Z : B} {g : X ⟶ Y}
    (φ : Θ.hom g) {e : Y ⟶ Z} {e' : Z ⟶ Y} (h : e ≫ e' = 𝟙 Y) :
    Θ.whiskerRight (Θ.whiskerRight φ e) e' =
      Θ.congr (by rw [Category.assoc, h, Category.comp_id]) φ := by
  calc
    Θ.whiskerRight (Θ.whiskerRight φ e) e'
      = Θ.congr (Category.assoc g e e').symm (Θ.whiskerRight φ (e ≫ e')) :=
          (Θ.congr_whiskerRight_comp φ e e' (Category.assoc g e e').symm).symm
    _ = Θ.congr (by rw [Category.assoc, h, Category.comp_id])
          (Θ.congr (Category.comp_id g) (Θ.whiskerRight φ (𝟙 Y))) := by
          rw [whiskerRight_congr_right_eq Θ φ h, NullhomotopyStructure.congr_congr,
            NullhomotopyStructure.congr_congr]
    _ = Θ.congr (by rw [Category.assoc, h, Category.comp_id]) φ := by
          rw [Θ.congr_whiskerRight_id φ (Category.comp_id g)]

/-- Identity 2-morphism on a `NullhomotopyFunctor`. -/
@[simps] def vId (F : NullhomotopyFunctor Θ₁ Θ₂) : NullhomotopyNatTrans F F where
  toNatTrans := 𝟙 F.toFunctor
  naturality_nullhomotopy {X Y g} φ := by
    have hL : Θ₂.whiskerLeft (NatTrans.app (𝟙 F.toFunctor) X) (F.mapNullhomotopy φ) =
        Θ₂.congr (Category.id_comp (F.toFunctor.map g)).symm (F.mapNullhomotopy φ) :=
      (Θ₂.congr_eq_iff (Category.id_comp (F.toFunctor.map g))).1
        (Θ₂.congr_whiskerLeft_id (F.mapNullhomotopy φ) (Category.id_comp (F.toFunctor.map g)))
    have hR : Θ₂.whiskerRight (F.mapNullhomotopy φ) (NatTrans.app (𝟙 F.toFunctor) Y) =
        Θ₂.congr (Category.comp_id (F.toFunctor.map g)).symm (F.mapNullhomotopy φ) :=
      (Θ₂.congr_eq_iff (Category.comp_id (F.toFunctor.map g))).1
        (Θ₂.congr_whiskerRight_id (F.mapNullhomotopy φ) (Category.comp_id (F.toFunctor.map g)))
    rw [hL, hR, NullhomotopyStructure.congr_congr]

/-- Vertical composition of `NullhomotopyNatTrans`. -/
@[simps] def vcomp {F G H : NullhomotopyFunctor Θ₁ Θ₂}
    (α : NullhomotopyNatTrans F G) (β : NullhomotopyNatTrans G H) :
    NullhomotopyNatTrans F H where
  toNatTrans := α.toNatTrans ≫ β.toNatTrans
  naturality_nullhomotopy {X Y g} φ := by
    have h1 :
        Θ₂.whiskerLeft ((α.toNatTrans ≫ β.toNatTrans).app X) (H.mapNullhomotopy φ) =
          Θ₂.congr (Category.assoc _ _ _).symm
            (Θ₂.whiskerLeft (α.toNatTrans.app X)
              (Θ₂.whiskerLeft (β.toNatTrans.app X) (H.mapNullhomotopy φ))) :=
      (Θ₂.congr_eq_iff (Category.assoc _ _ _)).1
        (Θ₂.congr_whiskerLeft_comp (α.toNatTrans.app X) (β.toNatTrans.app X)
          (H.mapNullhomotopy φ) (Category.assoc _ _ _))
    have h2 :
        Θ₂.whiskerLeft (α.toNatTrans.app X)
            (Θ₂.whiskerRight (G.mapNullhomotopy φ) (β.toNatTrans.app Y)) =
          Θ₂.congr (Category.assoc _ _ _)
            (Θ₂.whiskerRight (Θ₂.whiskerLeft (α.toNatTrans.app X) (G.mapNullhomotopy φ))
              (β.toNatTrans.app Y)) :=
      (Θ₂.congr_whiskerRight_whiskerLeft (α.toNatTrans.app X) (G.mapNullhomotopy φ)
        (β.toNatTrans.app Y) (Category.assoc _ _ _)).symm
    have h3 :
        Θ₂.whiskerRight (Θ₂.whiskerRight (F.mapNullhomotopy φ) (α.toNatTrans.app Y))
            (β.toNatTrans.app Y) =
          Θ₂.congr (Category.assoc _ _ _).symm
            (Θ₂.whiskerRight (F.mapNullhomotopy φ) ((α.toNatTrans ≫ β.toNatTrans).app Y)) :=
      (Θ₂.congr_whiskerRight_comp (F.mapNullhomotopy φ) (α.toNatTrans.app Y)
        (β.toNatTrans.app Y) (Category.assoc _ _ _).symm).symm
    rw [h1, β.naturality_nullhomotopy φ, NullhomotopyStructure.whiskerLeft_congr, h2,
      NullhomotopyStructure.congr_congr, NullhomotopyStructure.congr_congr,
      α.naturality_nullhomotopy φ, NullhomotopyStructure.whiskerRight_congr,
      NullhomotopyStructure.congr_congr, h3, NullhomotopyStructure.congr_congr]

/-- Category structure on `NullhomotopyFunctor Θ₁ Θ₂` with morphisms given by
`NullhomotopyNatTrans`. -/
instance instCategoryFunctor : Category.{max u₁ v₂} (NullhomotopyFunctor Θ₁ Θ₂) where
  Hom := NullhomotopyNatTrans
  id := vId
  comp := vcomp
  id_comp _ := ext (Category.id_comp _)
  comp_id _ := ext (Category.comp_id _)
  assoc _ _ _ := ext (Category.assoc _ _ _)

@[ext] lemma hom_ext {F G : NullhomotopyFunctor Θ₁ Θ₂} {α β : F ⟶ G}
    (h : ∀ X : A, α.toNatTrans.app X = β.toNatTrans.app X) : α = β :=
  ext (NatTrans.ext (funext h))
@[simp] lemma id_toNatTrans (F : NullhomotopyFunctor Θ₁ Θ₂) :
    (𝟙 F : F ⟶ F).toNatTrans = 𝟙 F.toFunctor := rfl
@[simp] lemma comp_toNatTrans {F G H : NullhomotopyFunctor Θ₁ Θ₂} (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).toNatTrans = α.toNatTrans ≫ β.toNatTrans := rfl

/-- Left horizontal whiskering of a 2-morphism by a `NullhomotopyFunctor`. -/
@[simps] def whiskerLeft {C : Type u₃} [Category.{v₃} C] {Θ₃ : NullhomotopyStructure.{w₃} C}
    (F : NullhomotopyFunctor Θ₁ Θ₂) {G H : NullhomotopyFunctor Θ₂ Θ₃} (η : G ⟶ H) :
    F.comp G ⟶ F.comp H where
  toNatTrans := Functor.whiskerLeft F.toFunctor η.toNatTrans
  naturality_nullhomotopy {X Y g} φ := by
    simpa [NullhomotopyFunctor.comp] using η.naturality_nullhomotopy (F.mapNullhomotopy φ)

/-- Right horizontal whiskering of a 2-morphism by a `NullhomotopyFunctor`. -/
@[simps] def whiskerRight {C : Type u₃} [Category.{v₃} C] {Θ₃ : NullhomotopyStructure.{w₃} C}
    {F G : NullhomotopyFunctor Θ₁ Θ₂} (η : F ⟶ G) (H : NullhomotopyFunctor Θ₂ Θ₃) :
    F.comp H ⟶ G.comp H where
  toNatTrans := Functor.whiskerRight η.toNatTrans H.toFunctor
  naturality_nullhomotopy {X Y g} φ := by
    have hnat := congrArg H.mapNullhomotopy (η.naturality_nullhomotopy φ)
    rw [H.map_whiskerLeft, H.map_congr, H.map_whiskerRight, NullhomotopyStructure.congr_congr]
      at hnat
    have h1 := (Θ₃.congr_eq_iff (H.toFunctor.map_comp _ _).symm).1 hnat
    rw [NullhomotopyStructure.congr_congr] at h1; exact h1

/-- If a 2-morphism `α : F ⟶ G` is invertible as a natural transformation, its inverse natural
transformation automatically commutes with nullhomotopies. -/
noncomputable def invOfNatIso {F G : NullhomotopyFunctor Θ₁ Θ₂} (α : F ⟶ G)
    [IsIso α.toNatTrans] : G ⟶ F where
  toNatTrans := inv α.toNatTrans
  naturality_nullhomotopy {X Y g} φ := by
    let uX : G.toFunctor.obj X ⟶ F.toFunctor.obj X := (inv α.toNatTrans).app X
    let uY : G.toFunctor.obj Y ⟶ F.toFunctor.obj Y := (inv α.toNatTrans).app Y
    have huX : uX ≫ α.toNatTrans.app X = 𝟙 (G.toFunctor.obj X) :=
      congrArg (fun τ : G.toFunctor ⟶ G.toFunctor ↦ τ.app X) (IsIso.inv_hom_id α.toNatTrans)
    have huY : α.toNatTrans.app Y ≫ uY = 𝟙 (F.toFunctor.obj Y) :=
      congrArg (fun τ : F.toFunctor ⟶ F.toFunctor ↦ τ.app Y) (IsIso.hom_inv_id α.toNatTrans)
    have h1 := congrArg (fun ψ ↦ Θ₂.whisker uX ψ uY) (α.naturality_nullhomotopy φ)
    have hsw :
        Θ₂.whiskerRight (Θ₂.whiskerLeft (α.toNatTrans.app X) (G.mapNullhomotopy φ)) uY =
          Θ₂.congr (Category.assoc _ _ _).symm
            (Θ₂.whiskerLeft (α.toNatTrans.app X) (Θ₂.whiskerRight (G.mapNullhomotopy φ) uY)) :=
      (Θ₂.congr_eq_iff (Category.assoc _ _ _)).1
        (Θ₂.congr_whiskerRight_whiskerLeft (α.toNatTrans.app X) (G.mapNullhomotopy φ) uY
          (Category.assoc _ _ _))
    have hL :
        Θ₂.whisker uX (Θ₂.whiskerLeft (α.toNatTrans.app X) (G.mapNullhomotopy φ)) uY =
          Θ₂.congr (by simp only [← Category.assoc]; rw [huX, Category.id_comp])
            (Θ₂.whiskerRight (G.mapNullhomotopy φ) uY) := by
      rw [Θ₂.whisker_eq_whiskerLeft_whiskerRight, hsw, NullhomotopyStructure.whiskerLeft_congr,
        whiskerLeft_cancel_left Θ₂ huX, NullhomotopyStructure.congr_congr]
    have hR :
        Θ₂.whisker uX
            (Θ₂.congr (α.toNatTrans.naturality g)
              (Θ₂.whiskerRight (F.mapNullhomotopy φ) (α.toNatTrans.app Y))) uY =
          Θ₂.congr (by
              simp only [← Category.assoc]; rw [huX, Category.id_comp]
              exact ((inv α.toNatTrans).naturality g).symm)
            (Θ₂.whiskerLeft uX (F.mapNullhomotopy φ)) := by
      rw [NullhomotopyStructure.whisker_congr, Θ₂.whisker_eq_whiskerLeft_whiskerRight,
        whiskerRight_cancel_right Θ₂ (F.mapNullhomotopy φ) huY,
        NullhomotopyStructure.whiskerLeft_congr, NullhomotopyStructure.congr_congr]
    rw [hL, hR] at h1
    have h1' : Θ₂.whiskerRight (G.mapNullhomotopy φ) uY =
        Θ₂.congr ((inv α.toNatTrans).naturality g).symm
          (Θ₂.whiskerLeft uX (F.mapNullhomotopy φ)) := by
      simpa [NullhomotopyStructure.congr_congr] using (Θ₂.congr_eq_iff _).1 h1
    exact ((Θ₂.congr_eq_iff ((inv α.toNatTrans).naturality g)).2 h1').symm

@[simp] lemma invOfNatIso_toNatTrans {F G : NullhomotopyFunctor Θ₁ Θ₂} (α : F ⟶ G)
    [IsIso α.toNatTrans] : (invOfNatIso α).toNatTrans = inv α.toNatTrans := rfl

/-- Any 2-morphism `α : F ⟶ G` whose underlying natural transformation is an isomorphism is
invertible as a 2-morphism. -/
theorem isIso_of_isIso_toNatTrans {F G : NullhomotopyFunctor Θ₁ Θ₂} (α : F ⟶ G)
    [IsIso α.toNatTrans] : IsIso α :=
  ⟨⟨invOfNatIso α, ext (IsIso.hom_inv_id α.toNatTrans), ext (IsIso.inv_hom_id α.toNatTrans)⟩⟩

/-- A 2-morphism `α : F ⟶ G` is invertible if and only if its underlying natural transformation
is an isomorphism. -/
theorem isIso_iff_isIso_toNatTrans {F G : NullhomotopyFunctor Θ₁ Θ₂} (α : F ⟶ G) :
    IsIso α ↔ IsIso α.toNatTrans := by
  refine ⟨fun h ↦ ?_, fun h ↦ isIso_of_isIso_toNatTrans α⟩
  exact ⟨⟨(inv α).toNatTrans, congrArg toNatTrans (IsIso.hom_inv_id α),
    congrArg toNatTrans (IsIso.inv_hom_id α)⟩⟩
end CategoryOps
end NullhomotopyNatTrans

/-! ## The strict 2-category `NullhomotopyCat` -/

/-- Bundled object of the strict 2-category of categories equipped with a structure of
nullhomotopies. -/
structure NullhomotopyCat.{w, v, u} : Type (max (u + 1) (v + 1) (w + 1)) where
  /-- Underlying category carrier. -/
  carrier : Type u
  /-- Categorical structure on the carrier. -/
  [category : Category.{v} carrier]
  /-- Nullhomotopy structure on the carrier. -/
  struct : NullhomotopyStructure.{w} carrier

namespace NullhomotopyCat
universe w v u
attribute [instance] category

/-- Coercion of a bundled category with nullhomotopies to its underlying carrier type. -/
instance instCoeSort : CoeSort NullhomotopyCat.{w, v, u} (Type u) := ⟨NullhomotopyCat.carrier⟩

/-- Constructor for objects of `NullhomotopyCat`. -/
def of {A : Type u} [Category.{v} A] (Θ : NullhomotopyStructure.{w} A) :
    NullhomotopyCat.{w, v, u} := ⟨A, Θ⟩

/-- `CategoryStruct` on `NullhomotopyCat` given by `NullhomotopyFunctor` and functor composition.
-/
instance instCategoryStruct : CategoryStruct.{max u v w} NullhomotopyCat.{w, v, u} where
  Hom C₁ C₂ := NullhomotopyFunctor C₁.struct C₂.struct
  id C := NullhomotopyFunctor.id C.struct
  comp F G := F.comp G

@[simp] lemma id_toFunctor (C : NullhomotopyCat.{w, v, u}) :
    (𝟙 C : C ⟶ C).toFunctor = 𝟭 C := rfl
@[simp] lemma comp_toFunctor {C₁ C₂ C₃ : NullhomotopyCat.{w, v, u}} (F : C₁ ⟶ C₂) (G : C₂ ⟶ C₃) :
    (F ≫ G).toFunctor = F.toFunctor ⋙ G.toFunctor := rfl

/-- Hom-category structure on morphisms in `NullhomotopyCat`. -/
instance instHomCategory (C₁ C₂ : NullhomotopyCat.{w, v, u}) :
    Category.{max u v} (C₁ ⟶ C₂) := NullhomotopyNatTrans.instCategoryFunctor

@[simp] lemma hom_id_toNatTrans {C₁ C₂ : NullhomotopyCat.{w, v, u}} (F : C₁ ⟶ C₂) :
    (𝟙 F : F ⟶ F).toNatTrans = 𝟙 F.toFunctor := rfl
@[simp] lemma hom_comp_toNatTrans {C₁ C₂ : NullhomotopyCat.{w, v, u}} {F G H : C₁ ⟶ C₂}
    (α : F ⟶ G) (β : G ⟶ H) : (α ≫ β).toNatTrans = α.toNatTrans ≫ β.toNatTrans := rfl

/-- Strict 2-category (`Bicategory`) structure on `NullhomotopyCat.{w, v, u}`. -/
instance instBicategory : Bicategory.{max u v, max u v w} NullhomotopyCat.{w, v, u} where
  homCategory := instHomCategory
  whiskerLeft {_ _ _} F {_ _} η := NullhomotopyNatTrans.whiskerLeft F η
  whiskerRight {_ _ _ _ _} η H := NullhomotopyNatTrans.whiskerRight η H
  associator F G H :=
    { hom := ⟨(Functor.associator F.toFunctor G.toFunctor H.toFunctor).hom,
        fun φ ↦ (NullhomotopyNatTrans.vId (F.comp (G.comp H))).naturality_nullhomotopy φ⟩
      inv := ⟨(Functor.associator F.toFunctor G.toFunctor H.toFunctor).inv,
        fun φ ↦ (NullhomotopyNatTrans.vId (F.comp (G.comp H))).naturality_nullhomotopy φ⟩
      hom_inv_id := NullhomotopyNatTrans.hom_ext fun _ ↦ Category.id_comp _
      inv_hom_id := NullhomotopyNatTrans.hom_ext fun _ ↦ Category.id_comp _ }
  leftUnitor F :=
    { hom := ⟨(Functor.leftUnitor F.toFunctor).hom,
        fun φ ↦ (NullhomotopyNatTrans.vId F).naturality_nullhomotopy φ⟩
      inv := ⟨(Functor.leftUnitor F.toFunctor).inv,
        fun φ ↦ (NullhomotopyNatTrans.vId F).naturality_nullhomotopy φ⟩
      hom_inv_id := NullhomotopyNatTrans.hom_ext fun _ ↦ Category.id_comp _
      inv_hom_id := NullhomotopyNatTrans.hom_ext fun _ ↦ Category.id_comp _ }
  rightUnitor F :=
    { hom := ⟨(Functor.rightUnitor F.toFunctor).hom,
        fun φ ↦ (NullhomotopyNatTrans.vId F).naturality_nullhomotopy φ⟩
      inv := ⟨(Functor.rightUnitor F.toFunctor).inv,
        fun φ ↦ (NullhomotopyNatTrans.vId F).naturality_nullhomotopy φ⟩
      hom_inv_id := NullhomotopyNatTrans.hom_ext fun _ ↦ Category.id_comp _
      inv_hom_id := NullhomotopyNatTrans.hom_ext fun _ ↦ Category.id_comp _ }
  whiskerLeft_id := by intros; exact NullhomotopyNatTrans.hom_ext fun _ ↦ rfl
  whiskerLeft_comp := by intros; exact NullhomotopyNatTrans.hom_ext fun _ ↦ rfl
  id_whiskerLeft := by
    intro _ _ _ _ η
    exact NullhomotopyNatTrans.hom_ext fun X ↦ by
      change η.toNatTrans.app X = 𝟙 _ ≫ η.toNatTrans.app X ≫ 𝟙 _; simp
  comp_whiskerLeft := by
    intro _ _ _ _ f g _ _ η
    exact NullhomotopyNatTrans.hom_ext fun X ↦ by
      change η.toNatTrans.app (g.toFunctor.obj (f.toFunctor.obj X)) =
        𝟙 _ ≫ η.toNatTrans.app (g.toFunctor.obj (f.toFunctor.obj X)) ≫ 𝟙 _; simp
  id_whiskerRight := by
    intro _ _ _ _ _; exact NullhomotopyNatTrans.hom_ext fun _ ↦ CategoryTheory.Functor.map_id _ _
  comp_whiskerRight := by
    intro _ _ _ _ _ _ _ _ _
    exact NullhomotopyNatTrans.hom_ext fun _ ↦ CategoryTheory.Functor.map_comp _ _ _
  whiskerRight_id := by
    intro _ _ _ _ η
    exact NullhomotopyNatTrans.hom_ext fun X ↦ by
      change η.toNatTrans.app X = 𝟙 _ ≫ η.toNatTrans.app X ≫ 𝟙 _; simp
  whiskerRight_comp := by
    intro _ _ _ _ _ _ η g h
    exact NullhomotopyNatTrans.hom_ext fun X ↦ by
      change h.toFunctor.map (g.toFunctor.map (η.toNatTrans.app X)) =
        𝟙 _ ≫ h.toFunctor.map (g.toFunctor.map (η.toNatTrans.app X)) ≫ 𝟙 _; simp
  whisker_assoc := by
    intro _ _ _ _ f _ _ η h
    exact NullhomotopyNatTrans.hom_ext fun X ↦ by
      change h.toFunctor.map (η.toNatTrans.app (f.toFunctor.obj X)) =
        𝟙 _ ≫ h.toFunctor.map (η.toNatTrans.app (f.toFunctor.obj X)) ≫ 𝟙 _; simp
  whisker_exchange := by
    intro _ _ _ _ _ _ _ _ θ
    exact NullhomotopyNatTrans.hom_ext fun _ ↦ by dsimp; exact (θ.toNatTrans.naturality _).symm
  pentagon := by intros; exact NullhomotopyNatTrans.hom_ext fun _ ↦ by dsimp; simp
  triangle := by intros; exact NullhomotopyNatTrans.hom_ext fun _ ↦ by dsimp; simp

/-- `NullhomotopyCat` is a strict 2-category (`Bicategory.Strict`). -/
instance instStrictBicategory : Bicategory.Strict NullhomotopyCat.{w, v, u} where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := Iso.ext <| NullhomotopyNatTrans.hom_ext fun _ ↦ rfl
  rightUnitor_eqToIso _ := Iso.ext <| NullhomotopyNatTrans.hom_ext fun _ ↦ rfl
  associator_eqToIso _ _ _ := Iso.ext <| NullhomotopyNatTrans.hom_ext fun _ ↦ rfl

/-- Underlying 1-category of `NullhomotopyCat`. -/
instance instCategory : Category.{max u v w} NullhomotopyCat.{w, v, u} :=
  StrictBicategory.category NullhomotopyCat.{w, v, u}
end NullhomotopyCat
end FunctorsAndNatTrans
end Papers.arxiv_2310_00279
