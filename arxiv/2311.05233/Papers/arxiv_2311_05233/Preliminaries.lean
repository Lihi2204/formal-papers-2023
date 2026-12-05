module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Manuel Fernández Vilaboa, Ramón
   González Rodríguez, Brais Ramos Pérez, Ana Belén Rodríguez Raposo, "Modules over invertible
   1-cocycles", arXiv:2311.05233, https://arxiv.org/abs/2311.05233, DOI:
   https://doi.org/10.55730/1300-0098.3504. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monoidal.Convolution
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Bimon_
public import Mathlib.CategoryTheory.Monoidal.CommComon_
public import Mathlib.CategoryTheory.Monoidal.Hopf_
public import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Preliminaries for Modules over Invertible 1-Cocycles

Braided monoidal Hopf-algebra, comonoid morphism, module, and module-algebra preliminaries for
`arXiv:2311.05233` (Section 1 and Section 2 auxiliary results).

## Main declarations
- `tensorμInv`, `mul_comul_eq_tensorμInv`, `braiding_sq_eq_id_of_isCommComonObj`: braided
  monoidal helpers, including `(β_ H H).hom ≫ (β_ H H).hom = 𝟙 (H ⊗ H)` for cocommutative Hopf
  objects.
- `isComonHom_tensorHom`, `isComonHom_whiskerLeft`, `isComonHom_whiskerRight`,
  `isComonHom_associator_hom`, `isComonHom_leftUnitor_hom`, `isComonHom_rightUnitor_hom`,
  `antipode_isComonHom_of_isCommComonObj`, `comul_isComonHom_of_isCommComonObj`,
  `braiding_isComonHom_of_isCommComonObj`: comonoid morphism lemmas.
- `trivialModObj`, `trivialModAction`, `tensorModObj`, `isModHom_tensorHom`,
  `isModHom_associator_hom`, `isModHom_leftUnitor_hom`, `isModHom_rightUnitor_hom`,
  `isModHom_braiding`: monoidal module category constructions.
- `IsModuleAlgebra`, `isModuleAlgebra_trivial`, `hopfObjOfComonIso`: left module-algebras and
  transport of Hopf structures along a coalgebra isomorphism.

## Source correspondence
- `main.tex` Section 1 (`Preliminaries`, lines 151–293) and
  Section 2 background constructions (`remH`, `1-th`).

## Formalization Notes
None.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2311_05233

open CategoryTheory MonoidalCategory BraidedCategory
open scoped MonObj ComonObj HopfObj

section MonoidalHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

private def middleAct {L M₁ M₂ N₁ N₂ R : C} (f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂) :
    (L ⊗ M₁) ⊗ (M₂ ⊗ R) ⟶ (L ⊗ N₁) ⊗ (N₂ ⊗ R) :=
  (α_ L M₁ (M₂ ⊗ R)).hom ≫ (L ◁ (α_ M₁ M₂ R).inv) ≫ (L ◁ f ▷ R) ≫
    (L ◁ (α_ N₁ N₂ R).hom) ≫ (α_ L N₁ (N₂ ⊗ R)).inv

@[reassoc]
private lemma middleAct_comp {L M₁ M₂ P₁ P₂ N₁ N₂ R : C}
    (f : M₁ ⊗ M₂ ⟶ P₁ ⊗ P₂) (g : P₁ ⊗ P₂ ⟶ N₁ ⊗ N₂) :
    middleAct (L := L) (R := R) f ≫ middleAct g = middleAct (f ≫ g) := by
  dsimp only [middleAct]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hc : L ◁ (α_ P₁ P₂ R).hom ≫ L ◁ (α_ P₁ P₂ R).inv = 𝟙 _ := by
    rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
  rw [reassoc_of% hc]
  have hm : (L ◁ f ▷ R) ≫ (L ◁ g ▷ R) = L ◁ (f ≫ g) ▷ R := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight]
  rw [reassoc_of% hm]

private lemma middleAct_id (L M₁ M₂ R : C) :
    middleAct (L := L) (R := R) (𝟙 (M₁ ⊗ M₂)) = 𝟙 ((L ⊗ M₁) ⊗ (M₂ ⊗ R)) := by
  dsimp only [middleAct]
  monoidal

private lemma middleAct_whiskerRight {L M₁ M₂ N₁ R : C} (f₁ : M₁ ⟶ N₁) :
    middleAct (L := L) (R := R) (f₁ ▷ M₂) = (L ◁ f₁) ▷ (M₂ ⊗ R) := by
  dsimp only [middleAct]
  have h1 : (α_ M₁ M₂ R).inv ≫ (f₁ ▷ M₂) ▷ R ≫ (α_ N₁ M₂ R).hom = f₁ ▷ (M₂ ⊗ R) := by
    rw [Iso.inv_comp_eq, associator_naturality_left]
  have h2 : L ◁ (α_ M₁ M₂ R).inv ≫ L ◁ (f₁ ▷ M₂) ▷ R ≫ L ◁ (α_ N₁ M₂ R).hom =
      L ◁ (f₁ ▷ (M₂ ⊗ R)) := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, h1]
  rw [reassoc_of% h2, ← associator_naturality_middle_assoc, Iso.hom_inv_id, Category.comp_id]

private lemma middleAct_whiskerLeft {L M₁ M₂ N₂ R : C} (f₂ : M₂ ⟶ N₂) :
    middleAct (L := L) (R := R) (M₁ ◁ f₂) = (L ⊗ M₁) ◁ (f₂ ▷ R) := by
  dsimp only [middleAct]
  have h1 : (α_ M₁ M₂ R).inv ≫ (M₁ ◁ f₂) ▷ R ≫ (α_ M₁ N₂ R).hom = M₁ ◁ (f₂ ▷ R) := by
    rw [Iso.inv_comp_eq, associator_naturality_middle]
  have h2 : L ◁ (α_ M₁ M₂ R).inv ≫ L ◁ (M₁ ◁ f₂) ▷ R ≫ L ◁ (α_ M₁ N₂ R).hom =
      L ◁ (M₁ ◁ (f₂ ▷ R)) := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, h1]
  rw [reassoc_of% h2, associator_inv_naturality_right, Iso.hom_inv_id_assoc]

private lemma middleAct_tensorHom {L M₁ M₂ N₁ N₂ R : C}
    (f₁ : M₁ ⟶ N₁) (f₂ : M₂ ⟶ N₂) :
    middleAct (L := L) (R := R) (f₁ ⊗ₘ f₂) = (L ◁ f₁) ⊗ₘ (f₂ ▷ R) := by
  rw [tensorHom_def, ← middleAct_comp, middleAct_whiskerRight, middleAct_whiskerLeft,
    ← tensorHom_def]

private lemma whisker_six_b_gen {A B C₁ C₂ C₁' C₂' D E : C} (b : C₁ ⊗ C₂ ⟶ C₁' ⊗ C₂') :
    (A ◁ (B ◁ b ▷ D) ▷ E) =
      (α_ A (B ⊗ ((C₁ ⊗ C₂) ⊗ D)) E).inv ≫
        ((α_ A B ((C₁ ⊗ C₂) ⊗ D)).inv ▷ E) ≫
          (α_ (A ⊗ B) ((C₁ ⊗ C₂) ⊗ D) E).hom ≫
            ((A ⊗ B) ◁ (α_ (C₁ ⊗ C₂) D E).hom) ≫
              ((A ⊗ B) ◁ (b ▷ (D ⊗ E))) ≫
                ((A ⊗ B) ◁ (α_ (C₁' ⊗ C₂') D E).inv) ≫
                  (α_ (A ⊗ B) ((C₁' ⊗ C₂') ⊗ D) E).inv ≫
                    ((α_ A B ((C₁' ⊗ C₂') ⊗ D)).hom ▷ E) ≫
                      (α_ A (B ⊗ ((C₁' ⊗ C₂') ⊗ D)) E).hom := by
  have h1 : (A ◁ (B ◁ b ▷ D) ▷ E) =
      (α_ A (B ⊗ ((C₁ ⊗ C₂) ⊗ D)) E).inv ≫ ((A ◁ (B ◁ b ▷ D)) ▷ E) ≫
        (α_ A (B ⊗ ((C₁' ⊗ C₂') ⊗ D)) E).hom := by
    rw [Iso.eq_inv_comp, associator_naturality_middle]
  have h2 : (A ◁ (B ◁ b ▷ D)) =
      (α_ A B ((C₁ ⊗ C₂) ⊗ D)).inv ≫ ((A ⊗ B) ◁ (b ▷ D)) ≫
        (α_ A B ((C₁' ⊗ C₂') ⊗ D)).hom := by
    rw [Iso.eq_inv_comp, associator_naturality_right]
  have h3 : (((A ⊗ B) ◁ (b ▷ D)) ▷ E) =
      (α_ (A ⊗ B) ((C₁ ⊗ C₂) ⊗ D) E).hom ≫ ((A ⊗ B) ◁ ((b ▷ D) ▷ E)) ≫
        (α_ (A ⊗ B) ((C₁' ⊗ C₂') ⊗ D) E).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, associator_naturality_middle]
  have h4 : ((b ▷ D) ▷ E) =
      (α_ (C₁ ⊗ C₂) D E).hom ≫ (b ▷ (D ⊗ E)) ≫ (α_ (C₁' ⊗ C₂') D E).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, associator_naturality_left]
  rw [h1, h2]
  simp only [comp_whiskerRight, Category.assoc]
  rw [h3, h4]
  simp only [whiskerLeft_comp, Category.assoc]

private lemma middleAct_middleAct {A B C₁ C₂ C₁' C₂' D E : C} (b : C₁ ⊗ C₂ ⟶ C₁' ⊗ C₂') :
    ((α_ A B C₁).hom ⊗ₘ (α_ C₂ D E).inv) ≫ middleAct (middleAct b) ≫
        ((α_ A B C₁').inv ⊗ₘ (α_ C₂' D E).hom) =
      (α_ ((A ⊗ B) ⊗ C₁) C₂ (D ⊗ E)).inv ≫ ((α_ (A ⊗ B) C₁ C₂).hom ▷ (D ⊗ E)) ≫
        ((𝟙 (A ⊗ B) ⊗ₘ b) ⊗ₘ 𝟙 (D ⊗ E)) ≫
        ((α_ (A ⊗ B) C₁' C₂').inv ▷ (D ⊗ E)) ≫ (α_ ((A ⊗ B) ⊗ C₁') C₂' (D ⊗ E)).hom := by
  have hb : ((A ⊗ B) ◁ (b ▷ (D ⊗ E))) =
      (α_ (A ⊗ B) (C₁ ⊗ C₂) (D ⊗ E)).inv ≫
        ((𝟙 (A ⊗ B) ⊗ₘ b) ⊗ₘ 𝟙 (D ⊗ E)) ≫
        (α_ (A ⊗ B) (C₁' ⊗ C₂') (D ⊗ E)).hom := by
    rw [tensorHom_id, id_tensorHom, Iso.eq_inv_comp, associator_naturality_middle]
  have hL :
      ((α_ A B C₁).hom ⊗ₘ (α_ C₂ D E).inv) ≫
        (α_ A (B ⊗ C₁) ((C₂ ⊗ D) ⊗ E)).hom ≫
        A ◁ (α_ (B ⊗ C₁) (C₂ ⊗ D) E).inv ≫
        A ◁ (α_ B C₁ (C₂ ⊗ D)).hom ▷ E ≫
        A ◁ (B ◁ (α_ C₁ C₂ D).inv) ▷ E ≫
        (α_ A (B ⊗ ((C₁ ⊗ C₂) ⊗ D)) E).inv ≫
        (α_ A B ((C₁ ⊗ C₂) ⊗ D)).inv ▷ E ≫
        (α_ (A ⊗ B) ((C₁ ⊗ C₂) ⊗ D) E).hom ≫
        (A ⊗ B) ◁ (α_ (C₁ ⊗ C₂) D E).hom ≫
        (α_ (A ⊗ B) (C₁ ⊗ C₂) (D ⊗ E)).inv =
      (α_ ((A ⊗ B) ⊗ C₁) C₂ (D ⊗ E)).inv ≫ ((α_ (A ⊗ B) C₁ C₂).hom ▷ (D ⊗ E)) := by
    monoidal
  have hR :
      (α_ (A ⊗ B) (C₁' ⊗ C₂') (D ⊗ E)).hom ≫
        (A ⊗ B) ◁ (α_ (C₁' ⊗ C₂') D E).inv ≫
        (α_ (A ⊗ B) ((C₁' ⊗ C₂') ⊗ D) E).inv ≫
        (α_ A B ((C₁' ⊗ C₂') ⊗ D)).hom ▷ E ≫
        (α_ A (B ⊗ ((C₁' ⊗ C₂') ⊗ D)) E).hom ≫
        A ◁ (B ◁ (α_ C₁' C₂' D).hom) ▷ E ≫
        A ◁ (α_ B C₁' (C₂' ⊗ D)).inv ▷ E ≫
        A ◁ (α_ (B ⊗ C₁') (C₂' ⊗ D) E).hom ≫
        (α_ A (B ⊗ C₁') ((C₂' ⊗ D) ⊗ E)).inv ≫
        ((α_ A B C₁').inv ⊗ₘ (α_ C₂' D E).hom) =
      ((α_ (A ⊗ B) C₁' C₂').inv ▷ (D ⊗ E)) ≫ (α_ ((A ⊗ B) ⊗ C₁') C₂' (D ⊗ E)).hom := by
    monoidal
  dsimp only [middleAct]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, whisker_six_b_gen b, hb]
  rw [← reassoc_of% hL]
  slice_lhs 12 21 => rw [hR]

private lemma middleBridge_natural {X X' M Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((f ▷ M) ⊗ₘ (M ◁ g)) ≫ (α_ (X' ⊗ M) M Y').inv ≫ ((α_ X' M M).hom ▷ Y') =
      (α_ (X ⊗ M) M Y).inv ≫ ((α_ X M M).hom ▷ Y) ≫ ((f ⊗ₘ 𝟙 (M ⊗ M)) ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, tensorHom_def, whiskerLeft_id, Category.comp_id]
  have hL :
      ((f ▷ M) ▷ (M ⊗ Y)) ≫ (α_ (X' ⊗ M) M Y).inv ≫ ((α_ X' M M).hom ▷ Y) =
        (α_ (X ⊗ M) M Y).inv ≫ ((α_ X M M).hom ▷ Y) ≫ ((f ▷ (M ⊗ M)) ▷ Y) := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, associator_naturality_left,
      comp_whiskerRight]
  have hR :
      ((X' ⊗ M) ◁ (M ◁ g)) ≫ (α_ (X' ⊗ M) M Y').inv ≫ ((α_ X' M M).hom ▷ Y') =
        (α_ (X' ⊗ M) M Y).inv ≫ ((α_ X' M M).hom ▷ Y) ≫ ((X' ⊗ (M ⊗ M)) ◁ g) := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange]
  simp only [Category.assoc]
  rw [hR, reassoc_of% hL, ← tensorHom_def]

private lemma middleBridge_inv_natural {X X' M Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((f ⊗ₘ 𝟙 (M ⊗ M)) ⊗ₘ g) ≫ ((α_ X' M M).inv ▷ Y') ≫ (α_ (X' ⊗ M) M Y').hom =
      ((α_ X M M).inv ▷ Y) ≫ (α_ (X ⊗ M) M Y).hom ≫ ((f ▷ M) ⊗ₘ (M ◁ g)) := by
  have h := middleBridge_natural (M := M) f g
  have hiL :
      ((α_ X M M).inv ▷ Y) ≫ (α_ (X ⊗ M) M Y).hom ≫
        (α_ (X ⊗ M) M Y).inv ≫ ((α_ X M M).hom ▷ Y) = 𝟙 ((X ⊗ (M ⊗ M)) ⊗ Y) := by
    monoidal
  have hiR :
      (α_ (X' ⊗ M) M Y').inv ≫ ((α_ X' M M).hom ▷ Y') ≫
        ((α_ X' M M).inv ▷ Y') ≫ (α_ (X' ⊗ M) M Y').hom = 𝟙 _ := by
    monoidal
  calc
    ((f ⊗ₘ 𝟙 (M ⊗ M)) ⊗ₘ g) ≫ ((α_ X' M M).inv ▷ Y') ≫ (α_ (X' ⊗ M) M Y').hom =
      𝟙 _ ≫ ((f ⊗ₘ 𝟙 (M ⊗ M)) ⊗ₘ g) ≫ ((α_ X' M M).inv ▷ Y') ≫ (α_ (X' ⊗ M) M Y').hom :=
        (Category.id_comp _).symm
    _ = ((α_ X M M).inv ▷ Y) ≫ (α_ (X ⊗ M) M Y).hom ≫
          ((α_ (X ⊗ M) M Y).inv ≫ ((α_ X M M).hom ▷ Y) ≫ ((f ⊗ₘ 𝟙 (M ⊗ M)) ⊗ₘ g)) ≫
          ((α_ X' M M).inv ▷ Y') ≫ (α_ (X' ⊗ M) M Y').hom := by
        simp only [← hiL, Category.assoc]
    _ = ((α_ X M M).inv ▷ Y) ≫ (α_ (X ⊗ M) M Y).hom ≫
          ((f ▷ M) ⊗ₘ (M ◁ g)) ≫
          ((α_ (X' ⊗ M) M Y').inv ≫ ((α_ X' M M).hom ▷ Y') ≫
            ((α_ X' M M).inv ▷ Y') ≫ (α_ (X' ⊗ M) M Y').hom) := by
        rw [← h]; simp only [Category.assoc]
    _ = ((α_ X M M).inv ▷ Y) ≫ (α_ (X ⊗ M) M Y).hom ≫ ((f ▷ M) ⊗ₘ (M ◁ g)) := by
        rw [hiR, Category.comp_id]

private lemma unitor_conj_middle {X₁ X₂ Y₁ Y₂ : C} (b : X₁ ⊗ X₂ ⟶ Y₁ ⊗ Y₂) :
    ((λ_ X₁).inv ⊗ₘ (ρ_ X₂).inv) ≫
      (α_ (𝟙_ C ⊗ X₁) X₂ (𝟙_ C)).inv ≫ ((α_ (𝟙_ C) X₁ X₂).hom ▷ 𝟙_ C) ≫
      ((𝟙 (𝟙_ C) ⊗ₘ b) ⊗ₘ 𝟙 (𝟙_ C)) ≫
      ((α_ (𝟙_ C) Y₁ Y₂).inv ▷ 𝟙_ C) ≫ (α_ (𝟙_ C ⊗ Y₁) Y₂ (𝟙_ C)).hom ≫
      ((λ_ Y₁).hom ⊗ₘ (ρ_ Y₂).hom) = b := by
  have hr :
      ((α_ (𝟙_ C) Y₁ Y₂).inv ▷ 𝟙_ C) ≫ (α_ (𝟙_ C ⊗ Y₁) Y₂ (𝟙_ C)).hom ≫
        ((λ_ Y₁).hom ⊗ₘ (ρ_ Y₂).hom) =
      (ρ_ (𝟙_ C ⊗ (Y₁ ⊗ Y₂))).hom ≫ (λ_ (Y₁ ⊗ Y₂)).hom := by
    monoidal
  have h1 :
      ((𝟙 (𝟙_ C) ⊗ₘ b) ⊗ₘ 𝟙 (𝟙_ C)) ≫
        ((α_ (𝟙_ C) Y₁ Y₂).inv ▷ 𝟙_ C) ≫ (α_ (𝟙_ C ⊗ Y₁) Y₂ (𝟙_ C)).hom ≫
        ((λ_ Y₁).hom ⊗ₘ (ρ_ Y₂).hom) =
      ((𝟙_ C ◁ b) ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C ⊗ (Y₁ ⊗ Y₂))).hom ≫ (λ_ (Y₁ ⊗ Y₂)).hom := by
    rw [id_tensorHom, tensorHom_id]; simp only [hr]
  have hnat :
      ((𝟙_ C ◁ b) ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C ⊗ (Y₁ ⊗ Y₂))).hom ≫ (λ_ (Y₁ ⊗ Y₂)).hom =
        (ρ_ (𝟙_ C ⊗ (X₁ ⊗ X₂))).hom ≫ (λ_ (X₁ ⊗ X₂)).hom ≫ b := by
    rw [rightUnitor_naturality_assoc, leftUnitor_naturality]
  have hL :
      ((λ_ X₁).inv ⊗ₘ (ρ_ X₂).inv) ≫
        (α_ (𝟙_ C ⊗ X₁) X₂ (𝟙_ C)).inv ≫ ((α_ (𝟙_ C) X₁ X₂).hom ▷ 𝟙_ C) ≫
        (ρ_ (𝟙_ C ⊗ (X₁ ⊗ X₂))).hom ≫ (λ_ (X₁ ⊗ X₂)).hom = 𝟙 (X₁ ⊗ X₂) := by
    monoidal
  slice_lhs 4 7 => rw [h1]
  slice_lhs 4 6 => rw [hnat]
  slice_lhs 1 5 => rw [hL]
  rw [Category.id_comp]

end MonoidalHelpers

section BraidedHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Variant of `tensorμ` using the inverse braiding `(β_ Y₁ X₂).inv` instead of `(β_ X₂ Y₁).hom`. -/
def tensorμInv (X₁ X₂ Y₁ Y₂ : C) : (X₁ ⊗ X₂) ⊗ Y₁ ⊗ Y₂ ⟶ (X₁ ⊗ Y₁) ⊗ X₂ ⊗ Y₂ :=
  (α_ X₁ X₂ (Y₁ ⊗ Y₂)).hom ≫
    (X₁ ◁ (α_ X₂ Y₁ Y₂).inv) ≫
      (X₁ ◁ (β_ Y₁ X₂).inv ▷ Y₂) ≫
        (X₁ ◁ (α_ Y₁ X₂ Y₂).hom) ≫ (α_ X₁ Y₁ (X₂ ⊗ Y₂)).inv

/-- Compatibility between `tensorμInv` and the braiding. -/
@[reassoc]
lemma tensorμInv_comp_braiding (X₁ X₂ Y₁ Y₂ : C) :
    tensorμInv X₂ X₁ Y₂ Y₁ ≫ (β_ (X₂ ⊗ Y₂) (X₁ ⊗ Y₁)).hom =
      ((β_ X₂ X₁).hom ⊗ₘ (β_ Y₂ Y₁).hom) ≫ tensorμ X₁ X₂ Y₁ Y₂ := by
  dsimp only [tensorμInv, tensorμ]
  rw [braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [braiding_tensor_right_hom]
  have hc1 : X₂ ◁ (α_ Y₂ X₁ Y₁).hom ≫ X₂ ◁ (α_ Y₂ X₁ Y₁).inv = 𝟙 _ := by
    rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
  have hc2 : X₂ ◁ (β_ Y₂ X₁).inv ▷ Y₁ ≫ X₂ ◁ (β_ Y₂ X₁).hom ▷ Y₁ = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]
  have hc3 : X₂ ◁ (α_ X₁ Y₂ Y₁).inv ≫ X₂ ◁ (α_ X₁ Y₂ Y₁).hom = 𝟙 _ := by
    rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hc1, reassoc_of% hc2, reassoc_of% hc3, braiding_tensor_right_hom]
  rw [tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ X₂ ◁ X₁ ◁ (β_ Y₂ Y₁).hom ⊗≫ (β_ X₂ X₁).hom ▷ Y₁ ▷ Y₂ ⊗≫
          X₁ ◁ (β_ X₂ Y₁).hom ▷ Y₂ ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by
        monoidal

/-- In a cocommutative bimonoid, `μ[H] ≫ Δ[H]` also factors through `tensorμInv`. -/
@[reassoc]
lemma mul_comul_eq_tensorμInv (H : C) [BimonObj H] [IsCommComonObj H] :
    μ[H] ≫ Δ[H] = (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμInv H H H H ≫ (μ[H] ⊗ₘ μ[H]) := by
  have hc : Δ[H] ≫ (β_ H H).inv = Δ[H] := by
    rw [Iso.comp_inv_eq, IsCommComonObj.comul_comm]
  have h1 : tensorμ H H H H ≫ (β_ (H ⊗ H) (H ⊗ H)).inv =
      ((β_ H H).inv ⊗ₘ (β_ H H).inv) ≫ tensorμInv H H H H := by
    rw [Iso.comp_inv_eq, Category.assoc, tensorμInv_comp_braiding,
      tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
  calc
    μ[H] ≫ Δ[H] = μ[H] ≫ Δ[H] ≫ (β_ H H).inv := by rw [hc]
    _ = (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫ (μ[H] ⊗ₘ μ[H]) ≫ (β_ H H).inv := by
        rw [← BimonObj.mul_comul_assoc]
    _ = (Δ[H] ⊗ₘ Δ[H]) ≫ (tensorμ H H H H ≫ (β_ (H ⊗ H) (H ⊗ H)).inv) ≫ (μ[H] ⊗ₘ μ[H]) := by
        simp only [BraidedCategory.braiding_inv_naturality, Category.assoc]
    _ = (Δ[H] ⊗ₘ Δ[H]) ≫ (((β_ H H).inv ⊗ₘ (β_ H H).inv) ≫ tensorμInv H H H H) ≫
          (μ[H] ⊗ₘ μ[H]) := by
        rw [h1]
    _ = ((Δ[H] ≫ (β_ H H).inv) ⊗ₘ (Δ[H] ≫ (β_ H H).inv)) ≫ tensorμInv H H H H ≫
          (μ[H] ⊗ₘ μ[H]) := by
        rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, Category.assoc]
    _ = (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμInv H H H H ≫ (μ[H] ⊗ₘ μ[H]) := by rw [hc]

private def phiHopf (H : C) [HopfObj H] : H ⊗ H ⟶ H ⊗ H :=
  (Δ[H] ⊗ₘ Δ[H]) ≫ ((𝒮[H] ▷ H) ⊗ₘ (H ◁ 𝒮[H])) ≫
    middleAct (μ[H] ≫ Δ[H]) ≫ (μ[H] ⊗ₘ μ[H])

private lemma phiHopf_eq_of_mul_comul (H : C) [HopfObj H] (b : H ⊗ H ⟶ H ⊗ H)
    (hb : μ[H] ≫ Δ[H] = (Δ[H] ⊗ₘ Δ[H]) ≫ middleAct b ≫ (μ[H] ⊗ₘ μ[H])) :
    phiHopf H = b := by
  have hLcomp :
      Δ[H] ≫ (𝒮[H] ▷ H) ≫ (H ◁ Δ[H]) =
        Δ[H] ≫ (Δ[H] ▷ H) ≫ ((𝒮[H] ▷ H) ▷ H) ≫ (α_ H H H).hom := by
    rw [← whisker_exchange, ComonObj.comul_assoc_assoc, ← associator_naturality_left]
  have hRcomp :
      Δ[H] ≫ (H ◁ 𝒮[H]) ≫ (Δ[H] ▷ H) =
        Δ[H] ≫ (H ◁ Δ[H]) ≫ (H ◁ (H ◁ 𝒮[H])) ≫ (α_ H H H).inv := by
    rw [whisker_exchange, ComonObj.comul_assoc_flip_assoc, ← associator_inv_naturality_right]
  have hLmul :
      (H ◁ μ[H]) ≫ μ[H] = (α_ H H H).inv ≫ (μ[H] ▷ H) ≫ μ[H] := by
    rw [Iso.eq_inv_comp, MonObj.mul_assoc]
  have hRmul :
      (μ[H] ▷ H) ≫ μ[H] = (α_ H H H).hom ≫ (H ◁ μ[H]) ≫ μ[H] :=
    MonObj.mul_assoc H
  have hphi :
      phiHopf H =
        ((Δ[H] ≫ (Δ[H] ▷ H) ≫ ((𝒮[H] ▷ H) ▷ H)) ⊗ₘ
          (Δ[H] ≫ (H ◁ Δ[H]) ≫ (H ◁ (H ◁ 𝒮[H])))) ≫
          ((α_ H H H).hom ⊗ₘ (α_ H H H).inv) ≫
          middleAct (middleAct b) ≫
          ((α_ H H H).inv ⊗ₘ (α_ H H H).hom) ≫
          (((μ[H] ▷ H) ≫ μ[H]) ⊗ₘ ((H ◁ μ[H]) ≫ μ[H])) := by
    dsimp only [phiHopf]
    rw [hb, ← middleAct_comp, ← middleAct_comp, middleAct_tensorHom, middleAct_tensorHom]
    have hfront :
        (Δ[H] ⊗ₘ Δ[H]) ≫ ((𝒮[H] ▷ H) ⊗ₘ (H ◁ 𝒮[H])) ≫ ((H ◁ Δ[H]) ⊗ₘ (Δ[H] ▷ H)) =
          ((Δ[H] ≫ (Δ[H] ▷ H) ≫ ((𝒮[H] ▷ H) ▷ H)) ⊗ₘ
            (Δ[H] ≫ (H ◁ Δ[H]) ≫ (H ◁ (H ◁ 𝒮[H])))) ≫
            ((α_ H H H).hom ⊗ₘ (α_ H H H).inv) := by
      simp only [← Category.assoc, tensorHom_comp_tensorHom]
      simp only [Category.assoc, hLcomp, hRcomp]
    have hback :
        ((H ◁ μ[H]) ⊗ₘ (μ[H] ▷ H)) ≫ (μ[H] ⊗ₘ μ[H]) =
          ((α_ H H H).inv ⊗ₘ (α_ H H H).hom) ≫
            (((μ[H] ▷ H) ≫ μ[H]) ⊗ₘ ((H ◁ μ[H]) ≫ μ[H])) := by
      calc
        ((H ◁ μ[H]) ⊗ₘ (μ[H] ▷ H)) ≫ (μ[H] ⊗ₘ μ[H]) =
            ((H ◁ μ[H]) ≫ μ[H]) ⊗ₘ ((μ[H] ▷ H) ≫ μ[H]) :=
          tensorHom_comp_tensorHom _ _ _ _
        _ = ((α_ H H H).inv ≫ (μ[H] ▷ H) ≫ μ[H]) ⊗ₘ
              ((α_ H H H).hom ≫ (H ◁ μ[H]) ≫ μ[H]) :=
          congr (congrArg (· ⊗ₘ ·) hLmul) hRmul
        _ = ((α_ H H H).inv ⊗ₘ (α_ H H H).hom) ≫
              (((μ[H] ▷ H) ≫ μ[H]) ⊗ₘ ((H ◁ μ[H]) ≫ μ[H])) := by
          simp only [← Category.assoc, tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    slice_lhs 1 3 => rw [hfront]
    slice_lhs 4 5 => rw [hback]
  have hmidF :
      (α_ ((H ⊗ H) ⊗ H) H (H ⊗ H)).inv ≫ ((α_ (H ⊗ H) H H).hom ▷ (H ⊗ H)) ≫
        ((μ[H] ⊗ₘ 𝟙 (H ⊗ H)) ⊗ₘ μ[H]) =
      ((μ[H] ▷ H) ⊗ₘ (H ◁ μ[H])) ≫
        (α_ (H ⊗ H) H H).inv ≫ ((α_ H H H).hom ▷ H) := by
    simpa [tensorHom_id, id_tensorHom] using
      (middleBridge_natural (M := H) μ[H] μ[H]).symm
  have hmidB :
      ((α_ (H ⊗ H) H H).inv ▷ (H ⊗ H)) ≫ (α_ ((H ⊗ H) ⊗ H) H (H ⊗ H)).hom ≫
        ((μ[H] ▷ H) ⊗ₘ (H ◁ μ[H])) =
      ((μ[H] ⊗ₘ 𝟙 (H ⊗ H)) ⊗ₘ μ[H]) ≫
        ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom := by
    simpa [tensorHom_id, id_tensorHom] using
      (middleBridge_inv_natural (M := H) μ[H] μ[H]).symm
  have hswap :
      ((𝟙 (H ⊗ H) ⊗ₘ b) ⊗ₘ 𝟙 (H ⊗ H)) ≫ ((μ[H] ⊗ₘ 𝟙 (H ⊗ H)) ⊗ₘ μ[H]) =
        ((μ[H] ⊗ₘ 𝟙 (H ⊗ H)) ⊗ₘ μ[H]) ≫ ((𝟙 H ⊗ₘ b) ⊗ₘ 𝟙 H) := by
    simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  have hcancelL :
      Δ[H] ≫ (Δ[H] ▷ H) ≫ ((𝒮[H] ▷ H) ▷ H) ≫ (μ[H] ▷ H) =
        (λ_ H).inv ≫ (η[H] ▷ H) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, HopfObj.antipode_left, comp_whiskerRight,
      ComonObj.counit_comul_assoc]
  have hcancelR :
      Δ[H] ≫ (H ◁ Δ[H]) ≫ (H ◁ (H ◁ 𝒮[H])) ≫ (H ◁ μ[H]) =
        (ρ_ H).inv ≫ (H ◁ η[H]) := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, HopfObj.antipode_right, whiskerLeft_comp,
      ComonObj.comul_counit_assoc]
  have hunitMiddle :
      ((λ_ H).inv ⊗ₘ (ρ_ H).inv) ≫ ((η[H] ▷ H) ⊗ₘ (H ◁ η[H])) ≫
        (α_ (H ⊗ H) H H).inv ≫ ((α_ H H H).hom ▷ H) ≫
        ((𝟙 H ⊗ₘ b) ⊗ₘ 𝟙 H) ≫
        ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom ≫
        (μ[H] ⊗ₘ μ[H]) = b := by
    have hF1 :
        ((η[H] ▷ H) ⊗ₘ (H ◁ η[H])) ≫ (α_ (H ⊗ H) H H).inv ≫ ((α_ H H H).hom ▷ H) =
          (α_ (𝟙_ C ⊗ H) H (𝟙_ C)).inv ≫ ((α_ (𝟙_ C) H H).hom ▷ 𝟙_ C) ≫
            ((η[H] ⊗ₘ 𝟙 (H ⊗ H)) ⊗ₘ η[H]) :=
      middleBridge_natural (M := H) η[H] η[H]
    have hF2 :
        ((η[H] ⊗ₘ 𝟙 (H ⊗ H)) ⊗ₘ η[H]) ≫ ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom =
          ((α_ (𝟙_ C) H H).inv ▷ 𝟙_ C) ≫ (α_ (𝟙_ C ⊗ H) H (𝟙_ C)).hom ≫
            ((η[H] ▷ H) ⊗ₘ (H ◁ η[H])) :=
      middleBridge_inv_natural (M := H) η[H] η[H]
    have hcomm :
        ((η[H] ⊗ₘ 𝟙 (H ⊗ H)) ⊗ₘ η[H]) ≫ ((𝟙 H ⊗ₘ b) ⊗ₘ 𝟙 H) =
          ((𝟙 (𝟙_ C) ⊗ₘ b) ⊗ₘ 𝟙 (𝟙_ C)) ≫ ((η[H] ⊗ₘ 𝟙 (H ⊗ H)) ⊗ₘ η[H]) := by
      simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    have hmul :
        ((η[H] ▷ H) ⊗ₘ (H ◁ η[H])) ≫ (μ[H] ⊗ₘ μ[H]) = (λ_ H).hom ⊗ₘ (ρ_ H).hom := by
      rw [tensorHom_comp_tensorHom, MonObj.one_mul, MonObj.mul_one]
    calc
      ((λ_ H).inv ⊗ₘ (ρ_ H).inv) ≫ ((η[H] ▷ H) ⊗ₘ (H ◁ η[H])) ≫
          (α_ (H ⊗ H) H H).inv ≫ ((α_ H H H).hom ▷ H) ≫
          ((𝟙 H ⊗ₘ b) ⊗ₘ 𝟙 H) ≫
          ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom ≫
          (μ[H] ⊗ₘ μ[H]) =
        ((λ_ H).inv ⊗ₘ (ρ_ H).inv) ≫
          (((η[H] ▷ H) ⊗ₘ (H ◁ η[H])) ≫ (α_ (H ⊗ H) H H).inv ≫ ((α_ H H H).hom ▷ H)) ≫
          ((𝟙 H ⊗ₘ b) ⊗ₘ 𝟙 H) ≫
          (((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom) ≫
          (μ[H] ⊗ₘ μ[H]) := by
        simp only [Category.assoc]
      _ = ((λ_ H).inv ⊗ₘ (ρ_ H).inv) ≫
            (α_ (𝟙_ C ⊗ H) H (𝟙_ C)).inv ≫ ((α_ (𝟙_ C) H H).hom ▷ 𝟙_ C) ≫
            (((η[H] ⊗ₘ 𝟙 (H ⊗ H)) ⊗ₘ η[H]) ≫ ((𝟙 H ⊗ₘ b) ⊗ₘ 𝟙 H)) ≫
            ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom ≫
            (μ[H] ⊗ₘ μ[H]) := by
        rw [hF1]; simp only [Category.assoc]
      _ = ((λ_ H).inv ⊗ₘ (ρ_ H).inv) ≫
            (α_ (𝟙_ C ⊗ H) H (𝟙_ C)).inv ≫ ((α_ (𝟙_ C) H H).hom ▷ 𝟙_ C) ≫
            ((𝟙 (𝟙_ C) ⊗ₘ b) ⊗ₘ 𝟙 (𝟙_ C)) ≫
            (((η[H] ⊗ₘ 𝟙 (H ⊗ H)) ⊗ₘ η[H]) ≫ ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom) ≫
            (μ[H] ⊗ₘ μ[H]) := by
        rw [hcomm]; simp only [Category.assoc]
      _ = ((λ_ H).inv ⊗ₘ (ρ_ H).inv) ≫
            (α_ (𝟙_ C ⊗ H) H (𝟙_ C)).inv ≫ ((α_ (𝟙_ C) H H).hom ▷ 𝟙_ C) ≫
            ((𝟙 (𝟙_ C) ⊗ₘ b) ⊗ₘ 𝟙 (𝟙_ C)) ≫
            ((α_ (𝟙_ C) H H).inv ▷ 𝟙_ C) ≫ (α_ (𝟙_ C ⊗ H) H (𝟙_ C)).hom ≫
            (((η[H] ▷ H) ⊗ₘ (H ◁ η[H])) ≫ (μ[H] ⊗ₘ μ[H])) := by
        rw [hF2]; simp only [Category.assoc]
      _ = b := by
        rw [hmul]; exact unitor_conj_middle b
  let fL : H ⟶ (H ⊗ H) ⊗ H := Δ[H] ≫ (Δ[H] ▷ H) ≫ ((𝒮[H] ▷ H) ▷ H)
  let fR : H ⟶ H ⊗ (H ⊗ H) := Δ[H] ≫ (H ◁ Δ[H]) ≫ (H ◁ (H ◁ 𝒮[H]))
  calc
    phiHopf H =
        (fL ⊗ₘ fR) ≫
          (((α_ H H H).hom ⊗ₘ (α_ H H H).inv) ≫ middleAct (middleAct b) ≫
            ((α_ H H H).inv ⊗ₘ (α_ H H H).hom)) ≫
          ((μ[H] ▷ H) ⊗ₘ (H ◁ μ[H])) ≫ (μ[H] ⊗ₘ μ[H]) := by
      dsimp only [fL, fR]
      rw [hphi, ← tensorHom_comp_tensorHom (μ[H] ▷ H) (H ◁ μ[H]) μ[H] μ[H]]
      simp only [Category.assoc]
    _ = (fL ⊗ₘ fR) ≫
          (α_ ((H ⊗ H) ⊗ H) H (H ⊗ H)).inv ≫ ((α_ (H ⊗ H) H H).hom ▷ (H ⊗ H)) ≫
          ((𝟙 (H ⊗ H) ⊗ₘ b) ⊗ₘ 𝟙 (H ⊗ H)) ≫
          (((α_ (H ⊗ H) H H).inv ▷ (H ⊗ H)) ≫ (α_ ((H ⊗ H) ⊗ H) H (H ⊗ H)).hom ≫
            ((μ[H] ▷ H) ⊗ₘ (H ◁ μ[H]))) ≫ (μ[H] ⊗ₘ μ[H]) := by
      rw [middleAct_middleAct b]; simp only [Category.assoc]
    _ = (fL ⊗ₘ fR) ≫
          (α_ ((H ⊗ H) ⊗ H) H (H ⊗ H)).inv ≫ ((α_ (H ⊗ H) H H).hom ▷ (H ⊗ H)) ≫
          (((𝟙 (H ⊗ H) ⊗ₘ b) ⊗ₘ 𝟙 (H ⊗ H)) ≫ ((μ[H] ⊗ₘ 𝟙 (H ⊗ H)) ⊗ₘ μ[H])) ≫
          ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom ≫ (μ[H] ⊗ₘ μ[H]) := by
      rw [hmidB]; simp only [Category.assoc]
    _ = (fL ⊗ₘ fR) ≫
          ((α_ ((H ⊗ H) ⊗ H) H (H ⊗ H)).inv ≫ ((α_ (H ⊗ H) H H).hom ▷ (H ⊗ H)) ≫
            ((μ[H] ⊗ₘ 𝟙 (H ⊗ H)) ⊗ₘ μ[H])) ≫
          ((𝟙 H ⊗ₘ b) ⊗ₘ 𝟙 H) ≫
          ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom ≫ (μ[H] ⊗ₘ μ[H]) := by
      rw [hswap]; simp only [Category.assoc]
    _ = ((fL ⊗ₘ fR) ≫ ((μ[H] ▷ H) ⊗ₘ (H ◁ μ[H]))) ≫
          (α_ (H ⊗ H) H H).inv ≫ ((α_ H H H).hom ▷ H) ≫
          ((𝟙 H ⊗ₘ b) ⊗ₘ 𝟙 H) ≫
          ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom ≫ (μ[H] ⊗ₘ μ[H]) := by
      rw [hmidF]; simp only [Category.assoc]
    _ = (((λ_ H).inv ⊗ₘ (ρ_ H).inv) ≫ ((η[H] ▷ H) ⊗ₘ (H ◁ η[H]))) ≫
          (α_ (H ⊗ H) H H).inv ≫ ((α_ H H H).hom ▷ H) ≫
          ((𝟙 H ⊗ₘ b) ⊗ₘ 𝟙 H) ≫
          ((α_ H H H).inv ▷ H) ≫ (α_ (H ⊗ H) H H).hom ≫ (μ[H] ⊗ₘ μ[H]) := by
      congr 1
      dsimp only [fL, fR]
      simp only [tensorHom_comp_tensorHom, Category.assoc]
      rw [hcancelL, hcancelR]
    _ = b := by
      simp only [Category.assoc]; exact hunitMiddle

/-- In any braided monoidal category, the braiding on a cocommutative Hopf object is
involutive: `(β_ H H).hom ≫ (β_ H H).hom = 𝟙 (H ⊗ H)`. -/
@[reassoc]
lemma braiding_sq_eq_id_of_isCommComonObj (H : C) [HopfObj H] [IsCommComonObj H] :
    (β_ H H).hom ≫ (β_ H H).hom = 𝟙 (H ⊗ H) := by
  have h1 : phiHopf H = (β_ H H).hom := by
    apply phiHopf_eq_of_mul_comul
    dsimp only [tensorμ, middleAct]
    exact BimonObj.mul_comul H
  have h2 : phiHopf H = (β_ H H).inv := by
    apply phiHopf_eq_of_mul_comul
    dsimp only [tensorμInv, middleAct]
    exact mul_comul_eq_tensorμInv H
  have h3 : (β_ H H).hom = (β_ H H).inv := h1.symm.trans h2
  calc
    (β_ H H).hom ≫ (β_ H H).hom = (β_ H H).inv ≫ (β_ H H).hom := by rw [← h3]
    _ = 𝟙 (H ⊗ H) := Iso.inv_hom_id _

/-- For a cocommutative Hopf object `H`, `(β_ H H).hom = (β_ H H).inv`. -/
lemma braiding_hom_eq_inv_of_isCommComonObj (H : C) [HopfObj H] [IsCommComonObj H] :
    (β_ H H).hom = (β_ H H).inv := by
  rw [← Category.id_comp (β_ H H).inv, ← braiding_sq_eq_id_of_isCommComonObj H, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

section ComonMorphisms

/-- The tensor product of two comonoid morphisms is a comonoid morphism. -/
lemma isComonHom_tensorHom {X₁ X₂ Y₁ Y₂ : C} [ComonObj X₁] [ComonObj X₂] [ComonObj Y₁] [ComonObj Y₂]
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) [IsComonHom f] [IsComonHom g] : IsComonHom (f ⊗ₘ g) where
  hom_counit := by
    rw [Comon.tensorObj_counit, Comon.tensorObj_counit, ← Category.assoc,
      tensorHom_comp_tensorHom, IsComonHom.hom_counit, IsComonHom.hom_counit]
  hom_comul := by
    rw [Comon.tensorObj_comul, Comon.tensorObj_comul, ← Category.assoc,
      tensorHom_comp_tensorHom, IsComonHom.hom_comul, IsComonHom.hom_comul,
      ← tensorHom_comp_tensorHom_assoc, Category.assoc, tensorμ_natural]

/-- Left whiskering of a comonoid morphism is a comonoid morphism. -/
lemma isComonHom_whiskerLeft (X : C) [ComonObj X] {Y Z : C} [ComonObj Y] [ComonObj Z]
    (f : Y ⟶ Z) [IsComonHom f] : IsComonHom (X ◁ f) := by
  simpa only [← id_tensorHom] using isComonHom_tensorHom (𝟙 X) f

/-- Right whiskering of a comonoid morphism is a comonoid morphism. -/
lemma isComonHom_whiskerRight {X Y : C} [ComonObj X] [ComonObj Y] (f : X ⟶ Y) [IsComonHom f]
    (Z : C) [ComonObj Z] : IsComonHom (f ▷ Z) := by
  simpa only [← tensorHom_id] using isComonHom_tensorHom f (𝟙 Z)

/-- The associator `(α_ X Y Z).hom` is a comonoid morphism. -/
lemma isComonHom_associator_hom (X Y Z : C) [ComonObj X] [ComonObj Y] [ComonObj Z] :
    IsComonHom (α_ X Y Z).hom where
  hom_counit := by
    simp only [Comon.tensorObj_counit]
    have hL : (ε[X] ⊗ₘ ((ε[Y] ⊗ₘ ε[Z]) ≫ (λ_ (𝟙_ C)).hom)) =
        (ε[X] ⊗ₘ (ε[Y] ⊗ₘ ε[Z])) ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).hom) := by
      rw [← Category.comp_id ε[X], ← tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom]
    have hR : (((ε[X] ⊗ₘ ε[Y]) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ ε[Z]) =
        ((ε[X] ⊗ₘ ε[Y]) ⊗ₘ ε[Z]) ≫ ((λ_ (𝟙_ C)).hom ▷ 𝟙_ C) := by
      rw [← Category.comp_id ε[Z], ← tensorHom_comp_tensorHom, Category.comp_id, tensorHom_id]
    rw [hL, hR, Category.assoc, Category.assoc, ← associator_naturality_assoc]
    congr 1
    monoidal
  hom_comul := by
    simp only [Comon.tensorObj_comul]
    calc
      (α_ X Y Z).hom ≫ (Δ[X] ⊗ₘ ((Δ[Y] ⊗ₘ Δ[Z]) ≫ tensorμ Y Y Z Z)) ≫
          tensorμ X X (Y ⊗ Z) (Y ⊗ Z) =
        (α_ X Y Z).hom ≫ ((Δ[X] ⊗ₘ (Δ[Y] ⊗ₘ Δ[Z])) ≫ (X ⊗ X) ◁ tensorμ Y Y Z Z) ≫
          tensorμ X X (Y ⊗ Z) (Y ⊗ Z) := by
          rw [← Category.comp_id Δ[X], ← tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom]
      _ = ((Δ[X] ⊗ₘ Δ[Y]) ⊗ₘ Δ[Z]) ≫ (α_ (X ⊗ X) (Y ⊗ Y) (Z ⊗ Z)).hom ≫
            ((X ⊗ X) ◁ tensorμ Y Y Z Z) ≫ tensorμ X X (Y ⊗ Z) (Y ⊗ Z) := by
          simp only [Category.assoc, associator_naturality_assoc]
      _ = ((Δ[X] ⊗ₘ Δ[Y]) ⊗ₘ Δ[Z]) ≫ (tensorμ X X Y Y ▷ (Z ⊗ Z)) ≫
            tensorμ (X ⊗ Y) (X ⊗ Y) Z Z ≫ ((α_ X Y Z).hom ⊗ₘ (α_ X Y Z).hom) := by
          rw [← tensor_associativity]
      _ = (((Δ[X] ⊗ₘ Δ[Y]) ≫ tensorμ X X Y Y) ⊗ₘ Δ[Z]) ≫
            tensorμ (X ⊗ Y) (X ⊗ Y) Z Z ≫ ((α_ X Y Z).hom ⊗ₘ (α_ X Y Z).hom) := by
          rw [← tensorHom_id (tensorμ X X Y Y) (Z ⊗ Z), ← Category.comp_id Δ[Z],
            ← tensorHom_comp_tensorHom_assoc, Category.comp_id]
      _ = ((((Δ[X] ⊗ₘ Δ[Y]) ≫ tensorμ X X Y Y) ⊗ₘ Δ[Z]) ≫
            tensorμ (X ⊗ Y) (X ⊗ Y) Z Z) ≫ ((α_ X Y Z).hom ⊗ₘ (α_ X Y Z).hom) := by
          rw [← Category.assoc]

/-- The inverse associator `(α_ X Y Z).inv` is a comonoid morphism. -/
lemma isComonHom_associator_inv (X Y Z : C) [ComonObj X] [ComonObj Y] [ComonObj Z] :
    IsComonHom (α_ X Y Z).inv :=
  have := isComonHom_associator_hom X Y Z
  inferInstance

/-- The left unitor `(λ_ X).hom` is a comonoid morphism. -/
lemma isComonHom_leftUnitor_hom (X : C) [ComonObj X] :
    let := ComonObj.instTensorUnit C
    IsComonHom (λ_ X).hom :=
  let := ComonObj.instTensorUnit C
  { hom_counit := by
      simp only [Comon.tensorObj_counit, ComonObj.instTensorUnit_counit, id_tensorHom,
        leftUnitor_naturality]
    hom_comul := by
      rw [Comon.tensorObj_comul, ComonObj.instTensorUnit_comul, tensorHom_def', Category.assoc,
        Category.assoc, ← tensor_left_unitality, leftUnitor_naturality] }

/-- The inverse left unitor `(λ_ X).inv` is a comonoid morphism. -/
lemma isComonHom_leftUnitor_inv (X : C) [ComonObj X] :
    let := ComonObj.instTensorUnit C
    IsComonHom (λ_ X).inv :=
  let := ComonObj.instTensorUnit C
  have := isComonHom_leftUnitor_hom X
  inferInstance

/-- The right unitor `(ρ_ X).hom` is a comonoid morphism. -/
lemma isComonHom_rightUnitor_hom (X : C) [ComonObj X] :
    let := ComonObj.instTensorUnit C
    IsComonHom (ρ_ X).hom :=
  let := ComonObj.instTensorUnit C
  { hom_counit := by
      simp only [Comon.tensorObj_counit, ComonObj.instTensorUnit_counit, tensorHom_id,
        unitors_equal, rightUnitor_naturality]
    hom_comul := by
      rw [Comon.tensorObj_comul, ComonObj.instTensorUnit_comul, tensorHom_def, Category.assoc,
        Category.assoc, ← tensor_right_unitality, rightUnitor_naturality] }

/-- The inverse right unitor `(ρ_ X).inv` is a comonoid morphism. -/
lemma isComonHom_rightUnitor_inv (X : C) [ComonObj X] :
    let := ComonObj.instTensorUnit C
    IsComonHom (ρ_ X).inv :=
  let := ComonObj.instTensorUnit C
  have := isComonHom_rightUnitor_hom X
  inferInstance

/-- Multiplication of a bimonoid object is a comonoid morphism. -/
lemma isComonHom_mul (H : C) [BimonObj H] : IsComonHom μ[H] where
  hom_counit := by rw [Bimon.mul_counit, Comon.tensorObj_counit]
  hom_comul := by rw [BimonObj.mul_comul, Comon.tensorObj_comul, Category.assoc]

/-- Unit of a bimonoid object is a comonoid morphism. -/
lemma isComonHom_one (H : C) [BimonObj H] :
    let := ComonObj.instTensorUnit C
    IsComonHom η[H] :=
  let := ComonObj.instTensorUnit C
  { hom_counit := BimonObj.one_counit H
    hom_comul := by rw [Bimon.one_comul]; rfl }

/-- The antipode of a cocommutative Hopf object is a comonoid morphism. -/
lemma antipode_isComonHom_of_isCommComonObj (H : C) [HopfObj H] [IsCommComonObj H] :
    IsComonHom 𝒮[H] where
  hom_counit := HopfObj.antipode_counit H
  hom_comul := by
    rw [HopfObj.antipode_comul, IsCommComonObj.comul_comm_assoc]

/-- The comultiplication of a cocommutative comonoid object is a comonoid morphism. -/
lemma comul_isComonHom_of_isCommComonObj (H : C) [ComonObj H] [IsCommComonObj H] :
    IsComonHom Δ[H] where
  hom_counit := by
    rw [Comon.tensorObj_counit, ← Category.assoc]
    calc
      (Δ[H] ≫ (ε[H] ⊗ₘ ε[H])) ≫ (λ_ (𝟙_ C)).hom =
          (Δ[H] ≫ (ε[H] ▷ H) ≫ (𝟙_ C ◁ ε[H])) ≫ (λ_ (𝟙_ C)).hom := by rw [tensorHom_def]
      _ = ((λ_ H).inv ≫ (𝟙_ C ◁ ε[H])) ≫ (λ_ (𝟙_ C)).hom := by
          rw [ComonObj.counit_comul_assoc]
      _ = ε[H] := by rw [Category.assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  hom_comul := by
    rw [Comon.tensorObj_comul]
    have h4 :
        Δ[H] ≫ (Δ[H] ⊗ₘ Δ[H]) ≫ (α_ H H (H ⊗ H)).hom ≫ (H ◁ (α_ H H H).inv) =
          Δ[H] ≫ (H ◁ Δ[H]) ≫ (H ◁ (Δ[H] ▷ H)) := by
      calc
        Δ[H] ≫ (Δ[H] ⊗ₘ Δ[H]) ≫ (α_ H H (H ⊗ H)).hom ≫ (H ◁ (α_ H H H).inv) =
            (Δ[H] ≫ (Δ[H] ▷ H)) ≫ ((H ⊗ H) ◁ Δ[H]) ≫ (α_ H H (H ⊗ H)).hom ≫
              (H ◁ (α_ H H H).inv) := by
          rw [tensorHom_def]; simp only [Category.assoc]
        _ = (Δ[H] ≫ (Δ[H] ▷ H)) ≫ (α_ H H H).hom ≫ (H ◁ (H ◁ Δ[H])) ≫
              (H ◁ (α_ H H H).inv) := by
          rw [associator_naturality_right_assoc]
        _ = (Δ[H] ≫ (H ◁ Δ[H])) ≫ (H ◁ (H ◁ Δ[H])) ≫ (H ◁ (α_ H H H).inv) := by
          rw [Category.assoc, ← ComonObj.comul_assoc_assoc, Category.assoc]
        _ = Δ[H] ≫ (H ◁ Δ[H]) ≫ (H ◁ (Δ[H] ▷ H)) := by
          simp only [Category.assoc]
          rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← ComonObj.comul_assoc_flip, whiskerLeft_comp]
    have hc : (H ◁ (Δ[H] ▷ H)) ≫ (H ◁ (β_ H H).hom ▷ H) = H ◁ (Δ[H] ▷ H) := by
      rw [← whiskerLeft_comp, ← comp_whiskerRight, IsCommComonObj.comul_comm]
    dsimp only [tensorμ]
    calc
      Δ[H] ≫ (Δ[H] ⊗ₘ Δ[H]) ≫
          (α_ H H (H ⊗ H)).hom ≫ (H ◁ (α_ H H H).inv) ≫ (H ◁ (β_ H H).hom ▷ H) ≫
            (H ◁ (α_ H H H).hom) ≫ (α_ H H (H ⊗ H)).inv =
        ((Δ[H] ≫ (Δ[H] ⊗ₘ Δ[H]) ≫ (α_ H H (H ⊗ H)).hom ≫ (H ◁ (α_ H H H).inv)) ≫
            (H ◁ (β_ H H).hom ▷ H)) ≫ (H ◁ (α_ H H H).hom) ≫ (α_ H H (H ⊗ H)).inv := by
        simp only [Category.assoc]
      _ = (Δ[H] ≫ (H ◁ Δ[H]) ≫ (H ◁ (Δ[H] ▷ H)) ≫ (H ◁ (β_ H H).hom ▷ H)) ≫
            (H ◁ (α_ H H H).hom) ≫ (α_ H H (H ⊗ H)).inv := by
        rw [h4]; simp only [Category.assoc]
      _ = (Δ[H] ≫ (H ◁ Δ[H]) ≫ (H ◁ (Δ[H] ▷ H))) ≫
            (H ◁ (α_ H H H).hom) ≫ (α_ H H (H ⊗ H)).inv := by
        rw [hc]
      _ = (Δ[H] ≫ (Δ[H] ⊗ₘ Δ[H]) ≫ (α_ H H (H ⊗ H)).hom ≫ (H ◁ (α_ H H H).inv)) ≫
            (H ◁ (α_ H H H).hom) ≫ (α_ H H (H ⊗ H)).inv := by
        rw [← h4]
      _ = Δ[H] ≫ (Δ[H] ⊗ₘ Δ[H]) := by
        simp only [Category.assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
          Category.id_comp, Iso.hom_inv_id, Category.comp_id]

/-- The braiding `(β_ H H).hom` of a cocommutative Hopf object is a comonoid morphism. -/
lemma braiding_isComonHom_of_isCommComonObj (H : C) [HopfObj H] [IsCommComonObj H] :
    IsComonHom (β_ H H).hom where
  hom_counit := by
    rw [Comon.tensorObj_counit, ← BraidedCategory.braiding_naturality_assoc]
    have h1 : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
      rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
    rw [h1, Category.id_comp]
  hom_comul := by
    rw [Comon.tensorObj_comul, ← BraidedCategory.braiding_naturality_assoc]
    have hinv : tensorμ H H H H = tensorμInv H H H H := by
      have hb := braiding_hom_eq_inv_of_isCommComonObj H
      dsimp only [tensorμ, tensorμInv]
      rw [hb]
    have hT : tensorμ H H H H ≫ (β_ (H ⊗ H) (H ⊗ H)).hom =
        ((β_ H H).hom ⊗ₘ (β_ H H).hom) ≫ tensorμ H H H H := by
      simpa only [← hinv] using tensorμInv_comp_braiding H H H H
    have hTT : tensorμ H H H H ≫ tensorμ H H H H = 𝟙 ((H ⊗ H) ⊗ (H ⊗ H)) := by
      have : tensorμ H H H H = middleAct (β_ H H).hom := rfl
      rw [this, middleAct_comp, braiding_sq_eq_id_of_isCommComonObj H, middleAct_id]
    have hBT : (β_ (H ⊗ H) (H ⊗ H)).hom ≫ tensorμ H H H H =
        tensorμ H H H H ≫ ((β_ H H).hom ⊗ₘ (β_ H H).hom) := by
      have h2 : tensorμ H H H H ≫ tensorμ H H H H ≫ (β_ (H ⊗ H) (H ⊗ H)).hom =
          tensorμ H H H H ≫ ((β_ H H).hom ⊗ₘ (β_ H H).hom) ≫ tensorμ H H H H := by
        rw [hT]
      rw [← Category.assoc, hTT, Category.id_comp] at h2
      calc
        (β_ (H ⊗ H) (H ⊗ H)).hom ≫ tensorμ H H H H =
            (tensorμ H H H H ≫ ((β_ H H).hom ⊗ₘ (β_ H H).hom) ≫ tensorμ H H H H) ≫
              tensorμ H H H H := by rw [h2]
        _ = tensorμ H H H H ≫ ((β_ H H).hom ⊗ₘ (β_ H H).hom) := by
            simp only [Category.assoc, hTT, Category.comp_id]
    rw [hBT, ← Category.assoc]

end ComonMorphisms

end BraidedHelpers

section ModuleHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Trivial `H`-module structure on the monoidal unit `𝟙_ C` via the counit `ε[H]`. -/
@[instance_reducible]
def trivialModObj (H : C) [BimonObj H] : ModObj H (𝟙_ C) where
  smul := (ρ_ H).hom ≫ ε[H]
  one_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionObj,
      selfLeftAction_actionUnitIso]
    rw [rightUnitor_naturality_assoc, BimonObj.one_counit]
    monoidal
  mul_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionObj, selfLeftAction_actionAssocIso]
    rw [rightUnitor_naturality_assoc, Bimon.mul_counit, tensorHom_def']
    have hr :
        (α_ H H (𝟙_ C)).hom ≫ H ◁ ((ρ_ H).hom ≫ ε[H]) ≫ (ρ_ H).hom ≫ ε[H] =
          (ρ_ (H ⊗ H)).hom ≫ H ◁ ε[H] ≫ ε[H] ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
      have hp : (ρ_ H).hom ≫ ε[H] = ε[H] ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
        rw [← rightUnitor_naturality, unitors_equal]
      have ha : (α_ H H (𝟙_ C)).hom ≫ H ◁ (ρ_ H).hom = (ρ_ (H ⊗ H)).hom := by
        monoidal
      rw [whiskerLeft_comp_assoc, ← Category.assoc (α_ H H (𝟙_ C)).hom, ha, hp]
    simp only [Category.assoc]
    rw [hr]

/-- Action formula for `trivialModObj`. -/
lemma trivialModObj_smul (H : C) [BimonObj H] :
    @ModObj.smul C _ _ C _ _ H _ (𝟙_ C) (trivialModObj H) = (ρ_ H).hom ≫ ε[H] := rfl

/-- Trivial `A`-action on any object `M` via `ε[A] ▷ M ≫ (λ_ M).hom`. -/
@[instance_reducible]
def trivialModAction (A M : C) [BimonObj A] : ModObj A M where
  smul := ε[A] ▷ M ≫ (λ_ M).hom
  one_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionObj,
      selfLeftAction_actionUnitIso]
    rw [← comp_whiskerRight_assoc, BimonObj.one_counit, id_whiskerRight, Category.id_comp]
  mul_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionObj, selfLeftAction_actionAssocIso]
    rw [← comp_whiskerRight_assoc, Bimon.mul_counit]
    have ha :
        (α_ A A M).hom ≫ A ◁ (ε[A] ▷ M ≫ (λ_ M).hom) =
          ((A ◁ ε[A]) ▷ M) ≫ (ρ_ A).hom ▷ M := by
      rw [whiskerLeft_comp, ← associator_naturality_middle_assoc, triangle]
    have hR : ((ε[A] ⊗ₘ ε[A]) ≫ (λ_ (𝟙_ C)).hom) ▷ M ≫ (λ_ M).hom =
        ((A ◁ ε[A]) ≫ (ρ_ A).hom) ▷ M ≫ ε[A] ▷ M ≫ (λ_ M).hom := by
      rw [tensorHom_def', unitors_equal]
      simp only [comp_whiskerRight, Category.assoc]
      rw [← comp_whiskerRight_assoc (ε[A] ▷ 𝟙_ C) (ρ_ (𝟙_ C)).hom M, rightUnitor_naturality,
        comp_whiskerRight_assoc]
    rw [hR, comp_whiskerRight_assoc, ← Category.assoc (α_ A A M).hom, ha, Category.assoc]

/-- Action formula for `trivialModAction`. -/
lemma trivialModAction_smul (A M : C) [BimonObj A] :
    @ModObj.smul C _ _ C _ _ A _ M (trivialModAction A M) = ε[A] ▷ M ≫ (λ_ M).hom := rfl

/-- Tensor product of two left `H`-modules over a bimonoid `H` via `Δ[H]` and `tensorμ`. -/
@[instance_reducible]
def tensorModObj (H M P : C) [BimonObj H] [ModObj H M] [ModObj H P] : ModObj H (M ⊗ P) where
  smul := Δ[H] ▷ (M ⊗ P) ≫ tensorμ H H M P ≫ (γ[H, M] ⊗ₘ γ[H, P])
  one_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionObj,
      selfLeftAction_actionUnitIso]
    rw [← comp_whiskerRight_assoc, Bimon.one_comul, comp_whiskerRight_assoc]
    have hn : ((η[H] ⊗ₘ η[H]) ▷ (M ⊗ P)) ≫ tensorμ H H M P =
        tensorμ (𝟙_ C) (𝟙_ C) M P ≫ (η[H] ▷ M ⊗ₘ η[H] ▷ P) :=
      tensorμ_natural_left η[H] η[H] M P
    rw [reassoc_of% hn, tensorHom_comp_tensorHom, ModObj.one_smul_self, ModObj.one_smul_self,
      ← tensor_left_unitality]
  mul_smul := by
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionObj, selfLeftAction_actionAssocIso]
    have hmul :
        μ[H] ▷ (M ⊗ P) ≫ Δ[H] ▷ (M ⊗ P) =
          ((Δ[H] ⊗ₘ Δ[H]) ▷ (M ⊗ P)) ≫ (tensorμ H H H H ▷ (M ⊗ P)) ≫
            ((μ[H] ⊗ₘ μ[H]) ▷ (M ⊗ P)) := by
      rw [← comp_whiskerRight, BimonObj.mul_comul, comp_whiskerRight, comp_whiskerRight]
    rw [← Category.assoc, hmul]
    simp only [Category.assoc]
    rw [tensorμ_natural_left_assoc, tensorHom_comp_tensorHom, ModObj.mul_smul_self,
      ModObj.mul_smul_self]
    have hsplit :
        (((α_ H H M).hom ≫ H ◁ γ[H, M] ≫ γ[H, M]) ⊗ₘ
            ((α_ H H P).hom ≫ H ◁ γ[H, P] ≫ γ[H, P])) =
          ((α_ H H M).hom ⊗ₘ (α_ H H P).hom) ≫
            ((H ◁ γ[H, M]) ⊗ₘ (H ◁ γ[H, P])) ≫ (γ[H, M] ⊗ₘ γ[H, P]) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    rw [hsplit, tensor_associativity_assoc, ← tensorμ_natural_right_assoc]
    have h1 : (Δ[H] ⊗ₘ Δ[H]) ▷ (M ⊗ P) =
        (Δ[H] ▷ H ▷ (M ⊗ P)) ≫ ((H ⊗ H) ◁ Δ[H]) ▷ (M ⊗ P) := by
      rw [tensorHom_def, comp_whiskerRight]
    have h2 :
        ((H ⊗ H) ◁ Δ[H]) ▷ (M ⊗ P) ≫ (α_ (H ⊗ H) (H ⊗ H) (M ⊗ P)).hom =
          (α_ (H ⊗ H) H (M ⊗ P)).hom ≫ ((H ⊗ H) ◁ (Δ[H] ▷ (M ⊗ P))) :=
      associator_naturality_middle _ _ _
    have hw :
        (Δ[H] ▷ (H ⊗ (M ⊗ P))) ≫
            ((H ⊗ H) ◁ (Δ[H] ▷ (M ⊗ P) ≫ tensorμ H H M P ≫ (γ[H, M] ⊗ₘ γ[H, P]))) =
          (H ◁ (Δ[H] ▷ (M ⊗ P) ≫ tensorμ H H M P ≫ (γ[H, M] ⊗ₘ γ[H, P]))) ≫
            Δ[H] ▷ (M ⊗ P) :=
      (whisker_exchange Δ[H]
        (Δ[H] ▷ (M ⊗ P) ≫ tensorμ H H M P ≫ (γ[H, M] ⊗ₘ γ[H, P]))).symm
    rw [h1, Category.assoc, reassoc_of% h2]
    slice_lhs 1 2 => rw [associator_naturality_left]
    simp only [Category.assoc, ← whiskerLeft_comp]
    congr 1
    simp only [whiskerLeft_comp, Category.assoc] at hw ⊢
    rw [reassoc_of% hw]

/-- Action formula for `tensorModObj`. -/
lemma tensorModObj_smul (H M P : C) [BimonObj H] [ModObj H M] [ModObj H P] :
    @ModObj.smul C _ _ C _ _ H _ (M ⊗ P) (tensorModObj H M P) =
      Δ[H] ▷ (M ⊗ P) ≫ tensorμ H H M P ≫ (γ[H, M] ⊗ₘ γ[H, P]) := rfl

/-- Tensor product of two left `H`-module morphisms is a left `H`-module morphism. -/
lemma isModHom_tensorHom {H M₁ M₂ N₁ N₂ : C} [BimonObj H]
    [ModObj H M₁] [ModObj H M₂] [ModObj H N₁] [ModObj H N₂]
    (f : M₁ ⟶ N₁) (g : M₂ ⟶ N₂) [IsModHom H f] [IsModHom H g] :
    let := tensorModObj H M₁ M₂
    let := tensorModObj H N₁ N₂
    IsModHom H (f ⊗ₘ g) :=
  let := tensorModObj H M₁ M₂
  let := tensorModObj H N₁ N₂
  { smul_hom := by
      simp only [selfLeftAction_actionHomRight, selfLeftAction_actionObj, tensorModObj_smul]
      have hf : γ[H, M₁] ≫ f = H ◁ f ≫ γ[H, N₁] := by
        have h := IsModHom.smul_hom (A := H) (f := f)
        simp only [selfLeftAction_actionHomRight] at h
        exact h
      have hg : γ[H, M₂] ≫ g = H ◁ g ≫ γ[H, N₂] := by
        have h := IsModHom.smul_hom (A := H) (f := g)
        simp only [selfLeftAction_actionHomRight] at h
        exact h
      rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom, hf, hg,
        ← tensorHom_comp_tensorHom, ← tensorμ_natural_right_assoc, ← whisker_exchange_assoc] }

/-- The associator `(α_ M N P).hom` is a left `H`-module morphism. -/
lemma isModHom_associator_hom (H M N P : C) [BimonObj H]
    [ModObj H M] [ModObj H N] [ModObj H P] :
    let := tensorModObj H M N
    let := tensorModObj H (M ⊗ N) P
    let := tensorModObj H N P
    let := tensorModObj H M (N ⊗ P)
    IsModHom H (α_ M N P).hom :=
  let := tensorModObj H M N
  let := tensorModObj H (M ⊗ N) P
  let := tensorModObj H N P
  let := tensorModObj H M (N ⊗ P)
  { smul_hom := by
      simp only [selfLeftAction_actionHomRight, selfLeftAction_actionObj, tensorModObj_smul]
      have hL :
          ((Δ[H] ▷ (M ⊗ N) ≫ tensorμ H H M N ≫ (γ[H, M] ⊗ₘ γ[H, N])) ⊗ₘ γ[H, P]) =
            (Δ[H] ▷ (M ⊗ N) ▷ (H ⊗ P)) ≫ (tensorμ H H M N ▷ (H ⊗ P)) ≫
              ((γ[H, M] ⊗ₘ γ[H, N]) ⊗ₘ γ[H, P]) := by
        symm
        simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
      have hR :
          (γ[H, M] ⊗ₘ (Δ[H] ▷ (N ⊗ P) ≫ tensorμ H H N P ≫ (γ[H, N] ⊗ₘ γ[H, P]))) =
            ((H ⊗ M) ◁ (Δ[H] ▷ (N ⊗ P))) ≫ ((H ⊗ M) ◁ tensorμ H H N P) ≫
              (γ[H, M] ⊗ₘ (γ[H, N] ⊗ₘ γ[H, P])) := by
        symm
        simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      have hnL :
          tensorμ H H (M ⊗ N) P ≫ (Δ[H] ▷ (M ⊗ N) ▷ (H ⊗ P)) =
            ((Δ[H] ⊗ₘ 𝟙 H) ▷ ((M ⊗ N) ⊗ P)) ≫ tensorμ (H ⊗ H) H (M ⊗ N) P := by
        simpa [tensorHom_id] using (tensorμ_natural_left Δ[H] (𝟙 H) (M ⊗ N) P).symm
      have hnR :
          ((𝟙 H ⊗ₘ Δ[H]) ▷ (M ⊗ (N ⊗ P))) ≫ tensorμ H (H ⊗ H) M (N ⊗ P) =
            tensorμ H H M (N ⊗ P) ≫ ((H ⊗ M) ◁ (Δ[H] ▷ (N ⊗ P))) := by
        simpa [id_tensorHom] using tensorμ_natural_left (𝟙 H) Δ[H] M (N ⊗ P)
      have hassoc :
          ((γ[H, M] ⊗ₘ γ[H, N]) ⊗ₘ γ[H, P]) ≫ (α_ M N P).hom =
            (α_ (H ⊗ M) (H ⊗ N) (H ⊗ P)).hom ≫ (γ[H, M] ⊗ₘ (γ[H, N] ⊗ₘ γ[H, P])) := by
        simpa only [MonoidalLeftActionStruct.actionObj] using
          associator_naturality γ[H, M] γ[H, N] γ[H, P]
      rw [hL, hR]
      simp only [Category.assoc]
      rw [reassoc_of% hnL]
      slice_lhs 5 6 => rw [hassoc]
      slice_lhs 3 5 => rw [associator_monoidal H H H M N P]
      simp only [Category.assoc]
      rw [tensorHom_id Δ[H] H, ← comp_whiskerRight_assoc, ComonObj.comul_assoc_flip]
      simp only [comp_whiskerRight, Category.assoc]
      slice_lhs 3 4 =>
        rw [← tensorHom_id (α_ H H H).inv ((M ⊗ N) ⊗ P), tensorHom_comp_tensorHom,
          Iso.inv_hom_id, Category.id_comp, id_tensorHom]
      simp only [Category.assoc]
      have hmn₁ :
          (H ◁ Δ[H]) ▷ ((M ⊗ N) ⊗ P) ≫ (H ⊗ (H ⊗ H)) ◁ (α_ M N P).hom =
            ((H ⊗ H) ◁ (α_ M N P).hom) ≫ (H ◁ Δ[H]) ▷ (M ⊗ (N ⊗ P)) :=
        (whisker_exchange (H ◁ Δ[H]) (α_ M N P).hom).symm
      have hmn₂ :
          Δ[H] ▷ ((M ⊗ N) ⊗ P) ≫ ((H ⊗ H) ◁ (α_ M N P).hom) =
            H ◁ (α_ M N P).hom ≫ Δ[H] ▷ (M ⊗ (N ⊗ P)) :=
        (whisker_exchange Δ[H] (α_ M N P).hom).symm
      rw [reassoc_of% hmn₁, reassoc_of% hmn₂, ← id_tensorHom H Δ[H], reassoc_of% hnR] }

/-- The inverse associator `(α_ M N P).inv` is a left `H`-module morphism. -/
lemma isModHom_associator_inv (H M N P : C) [BimonObj H]
    [ModObj H M] [ModObj H N] [ModObj H P] :
    let := tensorModObj H M N
    let := tensorModObj H (M ⊗ N) P
    let := tensorModObj H N P
    let := tensorModObj H M (N ⊗ P)
    IsModHom H (α_ M N P).inv :=
  let := tensorModObj H M N
  let := tensorModObj H (M ⊗ N) P
  let := tensorModObj H N P
  let := tensorModObj H M (N ⊗ P)
  have := isModHom_associator_hom H M N P
  inferInstance

/-- The left unitor `(λ_ M).hom` is a left `H`-module morphism. -/
lemma isModHom_leftUnitor_hom (H M : C) [BimonObj H] [ModObj H M] :
    let := trivialModObj H
    let := tensorModObj H (𝟙_ C) M
    IsModHom H (λ_ M).hom :=
  let := trivialModObj H
  let := tensorModObj H (𝟙_ C) M
  { smul_hom := by
      simp only [selfLeftAction_actionHomRight, selfLeftAction_actionObj, tensorModObj_smul,
        trivialModObj_smul]
      have h1 : (((ρ_ H).hom ≫ ε[H]) ⊗ₘ γ[H, M]) ≫ (λ_ M).hom =
          ((ρ_ H).hom ▷ (H ⊗ M)) ≫ (ε[H] ▷ (H ⊗ M)) ≫ (λ_ (H ⊗ M)).hom ≫ γ[H, M] := by
        simpa only [MonoidalLeftActionStruct.actionObj] using by
          rw [tensorHom_def, comp_whiskerRight_assoc, Category.assoc, Category.assoc,
            leftUnitor_naturality]
      have h2 : tensorμ H H (𝟙_ C) M ≫ ((ρ_ H).hom ▷ (H ⊗ M)) =
          ((H ⊗ H) ◁ (λ_ M).hom) ≫ (α_ H H M).hom := by
        dsimp only [tensorμ]
        rw [braiding_tensorUnit_right]
        monoidal
      have h3 :
          ((H ⊗ H) ◁ (λ_ M).hom) ≫ (α_ H H M).hom ≫ (ε[H] ▷ (H ⊗ M)) ≫ (λ_ (H ⊗ M)).hom =
            ((H ⊗ H) ◁ (λ_ M).hom) ≫ ((ε[H] ▷ H) ▷ M) ≫ ((λ_ H).hom ▷ M) := by
        congr 1
        rw [← associator_naturality_left_assoc]
        congr 1
        monoidal
      rw [Category.assoc, Category.assoc, h1]
      slice_lhs 2 3 => rw [h2]
      simp only [Category.assoc]
      rw [reassoc_of% h3, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc, ComonObj.counit_comul, Iso.inv_hom_id, id_whiskerRight,
        Category.id_comp] }

/-- The inverse left unitor `(λ_ M).inv` is a left `H`-module morphism. -/
lemma isModHom_leftUnitor_inv (H M : C) [BimonObj H] [ModObj H M] :
    let := trivialModObj H
    let := tensorModObj H (𝟙_ C) M
    IsModHom H (λ_ M).inv :=
  let := trivialModObj H
  let := tensorModObj H (𝟙_ C) M
  have := isModHom_leftUnitor_hom H M
  inferInstance

/-- The right unitor `(ρ_ M).hom` is a left `H`-module morphism. -/
lemma isModHom_rightUnitor_hom (H M : C) [BimonObj H] [ModObj H M] :
    let := trivialModObj H
    let := tensorModObj H M (𝟙_ C)
    IsModHom H (ρ_ M).hom :=
  let := trivialModObj H
  let := tensorModObj H M (𝟙_ C)
  { smul_hom := by
      simp only [selfLeftAction_actionHomRight, selfLeftAction_actionObj, tensorModObj_smul,
        trivialModObj_smul]
      have h1 : (γ[H, M] ⊗ₘ ((ρ_ H).hom ≫ ε[H])) ≫ (ρ_ M).hom =
          ((H ⊗ M) ◁ (ρ_ H).hom) ≫ ((H ⊗ M) ◁ ε[H]) ≫ (ρ_ (H ⊗ M)).hom ≫ γ[H, M] := by
        simpa only [MonoidalLeftActionStruct.actionObj] using by
          rw [tensorHom_def', whiskerLeft_comp_assoc, Category.assoc, Category.assoc,
            rightUnitor_naturality]
      have hn :
          ((𝟙 H ⊗ₘ ε[H]) ▷ (M ⊗ 𝟙_ C)) ≫ tensorμ H (𝟙_ C) M (𝟙_ C) =
            tensorμ H H M (𝟙_ C) ≫ ((H ⊗ M) ◁ (ε[H] ▷ 𝟙_ C)) := by
        simpa [id_tensorHom_id, tensorHom_id, id_tensorHom] using
          tensorμ_natural (𝟙 H) ε[H] (𝟙 M) (𝟙 (𝟙_ C))
      have h2 :
          ((H ⊗ M) ◁ ε[H]) =
            ((H ⊗ M) ◁ (ρ_ H).inv) ≫ ((H ⊗ M) ◁ (ε[H] ▷ 𝟙_ C)) ≫
              ((H ⊗ M) ◁ (ρ_ (𝟙_ C)).hom) := by
        rw [← whiskerLeft_comp, ← whiskerLeft_comp]
        congr 1
        rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
      have h3 :
          tensorμ H (𝟙_ C) M (𝟙_ C) ≫ ((H ⊗ M) ◁ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ (H ⊗ M)).hom =
            ((H ⊗ 𝟙_ C) ◁ (ρ_ M).hom) ≫ (ρ_ H).hom ▷ M := by
        dsimp only [tensorμ]
        rw [braiding_tensorUnit_left]
        monoidal
      rw [Category.assoc, Category.assoc, h1, h2]
      slice_lhs 3 4 =>
        rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
      rw [Category.id_comp]
      slice_lhs 2 3 => rw [← hn]
      simp only [Category.assoc]
      rw [← comp_whiskerRight_assoc, id_tensorHom, ComonObj.comul_counit,
        reassoc_of% h3, whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
        id_whiskerRight, Category.id_comp] }

/-- The inverse right unitor `(ρ_ M).inv` is a left `H`-module morphism. -/
lemma isModHom_rightUnitor_inv (H M : C) [BimonObj H] [ModObj H M] :
    let := trivialModObj H
    let := tensorModObj H M (𝟙_ C)
    IsModHom H (ρ_ M).inv :=
  let := trivialModObj H
  let := tensorModObj H M (𝟙_ C)
  have := isModHom_rightUnitor_hom H M
  inferInstance

/-- In a symmetric monoidal category, the braiding on tensor products of modules over a
cocommutative bimonoid is a left module morphism. -/
lemma isModHom_braiding {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [SymmetricCategory C] (H M P : C) [BimonObj H] [IsCommComonObj H] [ModObj H M] [ModObj H P] :
    let := tensorModObj H M P
    let := tensorModObj H P M
    IsModHom H (β_ M P).hom :=
  let := tensorModObj H M P
  let := tensorModObj H P M
  { smul_hom := by
      simp only [selfLeftAction_actionHomRight, selfLeftAction_actionObj, tensorModObj_smul]
      have ht : tensorμ H H M P ≫ (β_ (H ⊗ M) (H ⊗ P)).hom =
          ((β_ H H).hom ⊗ₘ (β_ M P).hom) ≫ tensorμ H H P M := by
        have hinv : tensorμInv H H M P = tensorμ H H M P := by
          dsimp only [tensorμInv, tensorμ]
          rw [SymmetricCategory.braiding_swap_eq_inv_braiding M H]
        simpa only [hinv] using tensorμInv_comp_braiding H H P M
      rw [Category.assoc, Category.assoc, BraidedCategory.braiding_naturality, reassoc_of% ht,
        tensorHom_def_assoc, ← comp_whiskerRight_assoc, IsCommComonObj.comul_comm,
        ← whisker_exchange_assoc] }

/-- Left `D`-module algebra condition: `B` is a monoid object and a left `D`-module whose unit
`η[B]` and multiplication `μ[B]` are left `D`-module morphisms. -/
structure IsModuleAlgebra (D B : C) [BimonObj D] [MonObj B] [ModObj D B] : Prop where
  /-- Compatibility of the action with the unit `η[B]`. -/
  smul_one : (D ◁ η[B]) ≫ γ[D, B] = (ρ_ D).hom ≫ ε[D] ≫ η[B]
  /-- Compatibility of the action with the multiplication `μ[B]`. -/
  smul_mul : (D ◁ μ[B]) ≫ γ[D, B] =
    Δ[D] ▷ (B ⊗ B) ≫ tensorμ D D B B ≫ (γ[D, B] ⊗ₘ γ[D, B]) ≫ μ[B]

/-- Any bimonoid `A` with the trivial left action `ε[A] ▷ A ≫ (λ_ A).hom` is a left
`A`-module algebra. -/
lemma isModuleAlgebra_trivial (A : C) [BimonObj A] :
    let := trivialModAction A A
    IsModuleAlgebra A A :=
  let := trivialModAction A A
  { smul_one := by
      rw [trivialModAction_smul, whisker_exchange_assoc, leftUnitor_naturality]
      monoidal
    smul_mul := by
      rw [trivialModAction_smul, whisker_exchange_assoc, leftUnitor_naturality,
        ← tensorHom_comp_tensorHom (ε[A] ▷ A) (ε[A] ▷ A), Category.assoc,
        ← tensorμ_natural_left_assoc ε[A] ε[A] A A, ← comp_whiskerRight_assoc]
      have hc : Δ[A] ≫ (ε[A] ⊗ₘ ε[A]) = ε[A] ≫ (λ_ (𝟙_ C)).inv := by
        rw [tensorHom_def, ComonObj.counit_comul_assoc, leftUnitor_inv_naturality]
      rw [hc, comp_whiskerRight_assoc, ← tensor_left_unitality_assoc] }

/-- Transport a `HopfObj` structure along a coalgebra isomorphism `π : A ≅ H`, keeping the given
`ComonObj H` structure unchanged. -/
@[instance_reducible]
def hopfObjOfComonIso {A H : C} [HopfObj A] [ComonObj H] (π : A ≅ H) [IsComonHom π.hom] :
    HopfObj H where
  one := η[A] ≫ π.hom
  mul := (π.inv ⊗ₘ π.inv) ≫ μ[A] ≫ π.hom
  one_mul := by
    rw [comp_whiskerRight_assoc, ← tensorHom_id π.hom H, tensorHom_comp_tensorHom_assoc,
      Iso.hom_inv_id, Category.id_comp, id_tensorHom, ← whisker_exchange_assoc,
      MonObj.one_mul_assoc, leftUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  mul_one := by
    rw [whiskerLeft_comp_assoc, ← id_tensorHom H π.hom, tensorHom_comp_tensorHom_assoc,
      Iso.hom_inv_id, Category.id_comp, tensorHom_id, whisker_exchange_assoc,
      MonObj.mul_one_assoc, rightUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  mul_assoc := by
    have hL :
        (((π.inv ⊗ₘ π.inv) ≫ μ[A] ≫ π.hom) ▷ H) ≫ (π.inv ⊗ₘ π.inv) ≫ μ[A] ≫ π.hom =
          ((π.inv ⊗ₘ π.inv) ⊗ₘ π.inv) ≫ ((μ[A] ▷ A) ≫ μ[A]) ≫ π.hom := by
      calc
        (((π.inv ⊗ₘ π.inv) ≫ μ[A] ≫ π.hom) ▷ H) ≫ (π.inv ⊗ₘ π.inv) ≫ μ[A] ≫ π.hom =
          ((π.inv ⊗ₘ π.inv) ▷ H) ≫ (μ[A] ▷ H) ≫ (π.hom ▷ H) ≫
            (π.inv ⊗ₘ π.inv) ≫ μ[A] ≫ π.hom := by
          simp only [comp_whiskerRight, Category.assoc]
        _ = ((π.inv ⊗ₘ π.inv) ▷ H) ≫ (μ[A] ▷ H) ≫ (A ◁ π.inv) ≫ μ[A] ≫ π.hom := by
          rw [← tensorHom_id π.hom H, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
            Category.id_comp, id_tensorHom]
        _ = ((π.inv ⊗ₘ π.inv) ▷ H) ≫ ((A ⊗ A) ◁ π.inv) ≫ (μ[A] ▷ A) ≫ μ[A] ≫ π.hom := by
          rw [← whisker_exchange_assoc]
        _ = ((π.inv ⊗ₘ π.inv) ⊗ₘ π.inv) ≫ ((μ[A] ▷ A) ≫ μ[A]) ≫ π.hom := by
          rw [← tensorHom_def_assoc, Category.assoc]
    have hR :
        (α_ H H H).hom ≫ (H ◁ ((π.inv ⊗ₘ π.inv) ≫ μ[A] ≫ π.hom)) ≫
            (π.inv ⊗ₘ π.inv) ≫ μ[A] ≫ π.hom =
          ((π.inv ⊗ₘ π.inv) ⊗ₘ π.inv) ≫ ((α_ A A A).hom ≫ (A ◁ μ[A]) ≫ μ[A]) ≫ π.hom := by
      calc
        (α_ H H H).hom ≫ (H ◁ ((π.inv ⊗ₘ π.inv) ≫ μ[A] ≫ π.hom)) ≫
            (π.inv ⊗ₘ π.inv) ≫ μ[A] ≫ π.hom =
          (α_ H H H).hom ≫ (H ◁ (π.inv ⊗ₘ π.inv)) ≫ (H ◁ μ[A]) ≫ (H ◁ π.hom) ≫
            (π.inv ⊗ₘ π.inv) ≫ μ[A] ≫ π.hom := by
          simp only [whiskerLeft_comp, Category.assoc]
        _ = (α_ H H H).hom ≫ (H ◁ (π.inv ⊗ₘ π.inv)) ≫ (H ◁ μ[A]) ≫
            (π.inv ▷ A) ≫ μ[A] ≫ π.hom := by
          rw [← id_tensorHom H π.hom, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
            Category.id_comp, tensorHom_id]
        _ = (α_ H H H).hom ≫ (H ◁ (π.inv ⊗ₘ π.inv)) ≫ (π.inv ▷ (A ⊗ A)) ≫
            (A ◁ μ[A]) ≫ μ[A] ≫ π.hom := by
          rw [whisker_exchange_assoc]
        _ = (α_ H H H).hom ≫ (π.inv ⊗ₘ (π.inv ⊗ₘ π.inv)) ≫ (A ◁ μ[A]) ≫ μ[A] ≫ π.hom := by
          rw [← tensorHom_def'_assoc]
        _ = ((π.inv ⊗ₘ π.inv) ⊗ₘ π.inv) ≫ ((α_ A A A).hom ≫ (A ◁ μ[A]) ≫ μ[A]) ≫ π.hom := by
          rw [← associator_naturality_assoc]; simp only [Category.assoc]
    rw [hL, hR, MonObj.mul_assoc]
  mul_comul := by
    have hback :
        ((π.inv ⊗ₘ π.inv) ⊗ₘ (π.inv ⊗ₘ π.inv)) ≫ ((μ[A] ≫ π.hom) ⊗ₘ (μ[A] ≫ π.hom)) =
          ((π.inv ⊗ₘ π.inv) ≫ μ[A] ≫ π.hom) ⊗ₘ ((π.inv ⊗ₘ π.inv) ≫ μ[A] ≫ π.hom) := by
      simp only [tensorHom_comp_tensorHom]
    calc
      ((π.inv ⊗ₘ π.inv) ≫ μ[A] ≫ π.hom) ≫ Δ[H] =
        (π.inv ⊗ₘ π.inv) ≫ (μ[A] ≫ Δ[A]) ≫ (π.hom ⊗ₘ π.hom) := by
          simp only [Category.assoc, IsComonHom.hom_comul]
      _ = ((π.inv ⊗ₘ π.inv) ≫ (Δ[A] ⊗ₘ Δ[A])) ≫ tensorμ A A A A ≫
            ((μ[A] ⊗ₘ μ[A]) ≫ (π.hom ⊗ₘ π.hom)) := by
          rw [BimonObj.mul_comul]; simp only [Category.assoc]
      _ = (Δ[H] ⊗ₘ Δ[H]) ≫ ((π.inv ⊗ₘ π.inv) ⊗ₘ (π.inv ⊗ₘ π.inv)) ≫
            tensorμ A A A A ≫ ((μ[A] ≫ π.hom) ⊗ₘ (μ[A] ≫ π.hom)) := by
          rw [tensorHom_comp_tensorHom, IsComonHom.hom_comul (f := π.inv),
            ← tensorHom_comp_tensorHom, tensorHom_comp_tensorHom (μ[A]) (μ[A]) π.hom π.hom]
          simp only [Category.assoc]
      _ = (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫
            (((π.inv ⊗ₘ π.inv) ⊗ₘ (π.inv ⊗ₘ π.inv)) ≫
              ((μ[A] ≫ π.hom) ⊗ₘ (μ[A] ≫ π.hom))) := by
          rw [tensorμ_natural_assoc]
      _ = (Δ[H] ⊗ₘ Δ[H]) ≫ tensorμ H H H H ≫
            (((π.inv ⊗ₘ π.inv) ≫ μ[A] ≫ π.hom) ⊗ₘ ((π.inv ⊗ₘ π.inv) ≫ μ[A] ≫ π.hom)) := by
          rw [hback]
  one_comul := by
    change (η[A] ≫ π.hom) ≫ Δ[H] = (λ_ (𝟙_ C)).inv ≫ ((η[A] ≫ π.hom) ⊗ₘ (η[A] ≫ π.hom))
    rw [Category.assoc, IsComonHom.hom_comul, Bimon.one_comul_assoc, tensorHom_comp_tensorHom]
  mul_counit := by
    dsimp only [Comon.tensorObj_counit]
    rw [Category.assoc, Category.assoc, IsComonHom.hom_counit, Bimon.mul_counit,
      ← Category.assoc, tensorHom_comp_tensorHom, IsComonHom.hom_counit]
  one_counit := by
    rw [Category.assoc, IsComonHom.hom_counit, BimonObj.one_counit]
  antipode := π.inv ≫ 𝒮[A] ≫ π.hom
  antipode_left := by
    rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, ← tensorHom_id π.hom H,
      tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Category.id_comp, id_tensorHom,
      ← whisker_exchange_assoc, ← tensorHom_def_assoc, ← IsComonHom.hom_comul_assoc (f := π.inv),
      HopfObj.antipode_left_assoc, ← Category.assoc, IsComonHom.hom_counit]
  antipode_right := by
    rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, ← id_tensorHom H π.hom,
      tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Category.id_comp, tensorHom_id,
      whisker_exchange_assoc, ← tensorHom_def'_assoc, ← IsComonHom.hom_comul_assoc (f := π.inv),
      HopfObj.antipode_right_assoc, ← Category.assoc, IsComonHom.hom_counit]

/-- Unit formula for `hopfObjOfComonIso`. -/
lemma hopfObjOfComonIso_one {A H : C} [HopfObj A] [ComonObj H] (π : A ≅ H) [IsComonHom π.hom] :
    (hopfObjOfComonIso π).one = η[A] ≫ π.hom := rfl

/-- Multiplication formula for `hopfObjOfComonIso`. -/
lemma hopfObjOfComonIso_mul {A H : C} [HopfObj A] [ComonObj H] (π : A ≅ H) [IsComonHom π.hom] :
    (hopfObjOfComonIso π).mul = (π.inv ⊗ₘ π.inv) ≫ μ[A] ≫ π.hom := rfl

/-- Antipode formula for `hopfObjOfComonIso`. -/
lemma hopfObjOfComonIso_antipode {A H : C} [HopfObj A] [ComonObj H] (π : A ≅ H)
    [IsComonHom π.hom] :
    (hopfObjOfComonIso π).antipode = π.inv ≫ 𝒮[A] ≫ π.hom := rfl

/-- `π.hom` is a monoid morphism into `hopfObjOfComonIso π`. -/
lemma hopfObjOfComonIso_isMonHom {A H : C} [HopfObj A] [ComonObj H] (π : A ≅ H)
    [IsComonHom π.hom] :
    let := (hopfObjOfComonIso π).toMonObj
    IsMonHom π.hom :=
  let := (hopfObjOfComonIso π).toMonObj
  { one_hom := by rw [hopfObjOfComonIso_one]
    mul_hom := by
      rw [hopfObjOfComonIso_mul, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, id_tensorHom_id,
        Category.id_comp] }

end ModuleHelpers

end Papers.arxiv_2311_05233
