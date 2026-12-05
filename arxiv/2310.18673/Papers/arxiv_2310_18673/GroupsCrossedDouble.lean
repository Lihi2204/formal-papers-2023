/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Orendain, Ruben Maldonado,
   "Internalizations of decorated bicategories via $\pi_2$-indexings", arXiv:2310.18673,
   https://arxiv.org/abs/2310.18673, DOI: https://doi.org/10.1007/s10485-024-09774-z. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_18673/README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2310_18673.CrossedProduct
public import Papers.arxiv_2310_18673.IndexingExamples

/-!
# Category of Morphisms and Forward Group Crossed-Product Double Categories

Formalizes the category of morphisms `D₁` of a strict double category, strict category
isomorphisms, and the forward group crossed-product double category example from Section 5 of
Orendain–Maldonado-Herrera, *Internalizations of
decorated bicategories via $\pi_2$-indexings* (`arXiv:2310.18673`):

1. **Category of morphisms `D₁` and strict category isomorphisms**:
   `DoubleMorObj`, `DoubleMorHom`, `instCategoryDoubleMorObj`, and `StrictFunctorIso` construct
   the category of morphisms `D₁` of any strict double category `D` and strict isomorphisms
   between categories.
2. **Forward group crossed product `2Ω A ⋊_Φ Ω G`**:
   For a group `G`, commutative group `A`, and action `φ : G →* MulAut A` corresponding to
   `Φ := (abelianGroupPiTwoIndexingEquiv G A).symm φ`, proves that every square has equal left
   and right vertical boundaries (`crossedGroupSq_left_eq_right`), classifies squares bijectively
   by `crossedGroupSq` and `crossedGroupSqEquiv`, derives the subdivision
   (`crossedGroupSq_eq_vComp`), horizontal composition (`crossedGroupSq_hComp`), and vertical
   composition (`crossedGroupSq_vComp`) formulas, and establishes the strict category isomorphism
   `crossedGroupMorCatIsoSemidirect` between the category of morphisms of `2Ω A ⋊_Φ Ω G` and
   `SingleObj (A ⋊[φ] G)`.

## Source correspondence

Formalizes Section 5, Example `\label{ex:groupsdoublecat}` (`main.tex`, lines 2818–3010) of
`arXiv:2310.18673`, under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_18673

open CategoryTheory Bicategory StrictDoubleCategory

universe w v₁ v₂ u u₁ u₂

section CategoryOfMorphisms

/-- Objects of the category of morphisms `D₁` of a strict double category `D`: bundled
horizontal proarrows `M : Pro src tgt`. -/
structure DoubleMorObj (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] :
    Type (max u v₂) where
  /-- Source object of the horizontal proarrow. -/
  src : D
  /-- Target object of the horizontal proarrow. -/
  tgt : D
  /-- Underlying horizontal proarrow `src ↛ tgt`. -/
  pro : Pro src tgt

/-- Extensionality for `DoubleMorObj`. -/
@[ext]
theorem DoubleMorObj.ext {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {X Y : DoubleMorObj D} (hsrc : X.src = Y.src) (htgt : X.tgt = Y.tgt)
    (hpro : HEq X.pro Y.pro) : X = Y := by
  cases X; cases Y; cases hsrc; cases htgt; cases hpro; rfl

/-- Morphisms in the category of morphisms `D₁` of a strict double category `D`: squares from
`X.pro` to `Y.pro` along vertical morphisms `left` and `right`. -/
structure DoubleMorHom {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    (X Y : DoubleMorObj D) : Type (max v₁ w) where
  /-- Left vertical boundary morphism `X.src ⟶ Y.src`. -/
  left : X.src ⟶ Y.src
  /-- Right vertical boundary morphism `X.tgt ⟶ Y.tgt`. -/
  right : X.tgt ⟶ Y.tgt
  /-- Underlying square with top `X.pro`, sides `left`, `right`, and bottom `Y.pro`. -/
  sq : Sq X.pro left right Y.pro

/-- Extensionality for `DoubleMorHom`. -/
@[ext]
theorem DoubleMorHom.ext {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {X Y : DoubleMorObj D} {α β : DoubleMorHom X Y}
    (hl : α.left = β.left) (hr : α.right = β.right) (hsq : HEq α.sq β.sq) :
    α = β := by
  cases α; cases β; cases hl; cases hr; cases hsq; rfl

/-- Category structure on the category of morphisms `D₁` (`DoubleMorObj D`) of a strict double
category `D`, with vertical identity squares and vertical square composition. -/
@[implicit_reducible]
instance instCategoryDoubleMorObj {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] :
    Category.{max v₁ w} (DoubleMorObj D) where
  Hom := DoubleMorHom
  id X := ⟨𝟙 X.src, 𝟙 X.tgt, vIdSq X.pro⟩
  comp α β := ⟨α.left ≫ β.left, α.right ≫ β.right, vCompSq α.sq β.sq⟩
  id_comp α := DoubleMorHom.ext (Category.id_comp α.left) (Category.id_comp α.right)
    (vIdSq_vCompSq α.sq)
  comp_id α := DoubleMorHom.ext (Category.comp_id α.left) (Category.comp_id α.right)
    (vCompSq_vIdSq α.sq)
  assoc α β γ := DoubleMorHom.ext (Category.assoc α.left β.left γ.left)
    (Category.assoc α.right β.right γ.right) (vCompSq_assoc α.sq β.sq γ.sq)

@[simp]
lemma DoubleMorHom.id_left {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    (X : DoubleMorObj D) : (𝟙 X : X ⟶ X).left = 𝟙 X.src := rfl

@[simp]
lemma DoubleMorHom.id_right {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    (X : DoubleMorObj D) : (𝟙 X : X ⟶ X).right = 𝟙 X.tgt := rfl

@[simp]
lemma DoubleMorHom.id_sq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    (X : DoubleMorObj D) : (𝟙 X : X ⟶ X).sq = vIdSq X.pro := rfl

@[simp]
lemma DoubleMorHom.comp_left {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {X Y Z : DoubleMorObj D} (α : X ⟶ Y) (β : Y ⟶ Z) :
    (α ≫ β).left = α.left ≫ β.left := rfl

@[simp]
lemma DoubleMorHom.comp_right {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {X Y Z : DoubleMorObj D} (α : X ⟶ Y) (β : Y ⟶ Z) :
    (α ≫ β).right = α.right ≫ β.right := rfl

@[simp]
lemma DoubleMorHom.comp_sq {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {X Y Z : DoubleMorObj D} (α : X ⟶ Y) (β : Y ⟶ Z) :
    (α ≫ β).sq = vCompSq α.sq β.sq := rfl

/-- Strict isomorphism between two categories, consisting of mutually inverse functors whose
composites equal the identity functors strictly. -/
structure StrictFunctorIso (C : Type u₁) [Category.{v₁} C]
    (D : Type u₂) [Category.{v₂} D] where
  /-- Forward functor `C ⥤ D`. -/
  toFunctor : C ⥤ D
  /-- Inverse functor `D ⥤ C`. -/
  invFunctor : D ⥤ C
  /-- Left inverse identity `toFunctor ⋙ invFunctor = 𝟭 C`. -/
  left_inv : toFunctor ⋙ invFunctor = 𝟭 C
  /-- Right inverse identity `invFunctor ⋙ toFunctor = 𝟭 D`. -/
  right_inv : invFunctor ⋙ toFunctor = 𝟭 D

end CategoryOfMorphisms

section ForwardGroupCrossedProduct

variable {G : Type u₁} [Group G] {A : Type u₂} [CommGroup A]

private lemma oneCellToCrossed_piTwo_eq {φ : G →* MulAut A} (a : A) :
    (oneCellToCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
        ((abelianGroupPiTwoIndexingEquiv G A).symm φ)).map
      (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨a⟩) =
    (grothendieckToCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
        ((abelianGroupPiTwoIndexingEquiv G A).symm φ)).map
      (PiTwoGrothendieck.mkHom (Φ := (abelianGroupPiTwoIndexingEquiv G A).symm φ)
        (a := SingleObj.star G) (b := SingleObj.star G) (𝟙 (SingleObj.star G)) ⟨a⟩) := by
  have hs := Functor.congr_hom
    (piTwoUnionToOneCell_comp_oneCellToCrossed (V := SingleObj G) (B := TwoSingleObj A)
      (Equiv.refl Unit) ((abelianGroupPiTwoIndexingEquiv G A).symm φ))
    (⟨rfl, ⟨a⟩⟩ :
      (⟨SingleObj.star G⟩ : PiTwoUnion (SingleObj G) (TwoSingleObj A) (Equiv.refl Unit)) ⟶
        ⟨SingleObj.star G⟩)
  simpa only [Functor.comp_map, piTwoUnionToOneCell_map_rfl,
    piTwoUnionToGrothendieck_map, eqToHom_refl, Category.id_comp, Category.comp_id] using hs

/-- Canonical square in `2Ω A ⋊_Φ Ω G` parameterized by `(g, a) ∈ G × A`, with vertical
boundaries `g` and `g` and underlying Grothendieck morphism `mkHom g ⟨a⟩`. -/
def crossedGroupSq {φ : G →* MulAut A} (g : G) (a : A) :
    CrossedProduct.SqCell (V := SingleObj G) (B := TwoSingleObj A)
      (e := Equiv.refl Unit) (Φ := (abelianGroupPiTwoIndexingEquiv G A).symm φ)
      (a := CrossedProduct.mk (SingleObj.star G)) (b := CrossedProduct.mk (SingleObj.star G))
      (a' := CrossedProduct.mk (SingleObj.star G)) (b' := CrossedProduct.mk (SingleObj.star G))
      () (g : SingleObj.star G ⟶ SingleObj.star G)
      (g : SingleObj.star G ⟶ SingleObj.star G) () where
  val := (grothendieckToCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
      ((abelianGroupPiTwoIndexingEquiv G A).symm φ)).map
    (PiTwoGrothendieck.mkHom (Φ := (abelianGroupPiTwoIndexingEquiv G A).symm φ)
      (a := SingleObj.star G) (b := SingleObj.star G) g ⟨a⟩)
  hL := by simp
  hR := by simp

@[simp]
lemma crossedGroupSq_val {φ : G →* MulAut A} (g : G) (a : A) :
    (crossedGroupSq (φ := φ) g a).val =
      (grothendieckToCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
          ((abelianGroupPiTwoIndexingEquiv G A).symm φ)).map
        (PiTwoGrothendieck.mkHom (Φ := (abelianGroupPiTwoIndexingEquiv G A).symm φ)
          (a := SingleObj.star G) (b := SingleObj.star G) g ⟨a⟩) := by
  rfl

/-- Subdivision of a square `(g, a)` in `2Ω A ⋊_Φ Ω G` as the vertical composite of the
horizontal identity square `U_g` followed by the globular 2-cell `a`.
-/
theorem crossedGroupSq_eq_vComp {φ : G →* MulAut A} (g : G) (a : A) :
    castSq (D := CrossedProduct (SingleObj G) (TwoSingleObj A) (Equiv.refl Unit)
        ((abelianGroupPiTwoIndexingEquiv G A).symm φ))
      rfl
      (Category.comp_id (X := SingleObj.star G) (Y := SingleObj.star G)
        (g : SingleObj.star G ⟶ SingleObj.star G))
      (Category.comp_id (X := SingleObj.star G) (Y := SingleObj.star G)
        (g : SingleObj.star G ⟶ SingleObj.star G))
      rfl
      (CrossedProduct.vCompCell
        (CrossedProduct.ofHId (V := SingleObj G) (B := TwoSingleObj A) (e := Equiv.refl Unit)
          (Φ := (abelianGroupPiTwoIndexingEquiv G A).symm φ)
          (a := CrossedProduct.mk (SingleObj.star G))
          (a' := CrossedProduct.mk (SingleObj.star G))
          (g : SingleObj.star G ⟶ SingleObj.star G))
        (CrossedProduct.ofGlobular2Cell (V := SingleObj G) (B := TwoSingleObj A)
          (e := Equiv.refl Unit)
          (Φ := (abelianGroupPiTwoIndexingEquiv G A).symm φ)
          (a := CrossedProduct.mk (SingleObj.star G))
          (b := CrossedProduct.mk (SingleObj.star G)) (M' := ()) a)) =
    crossedGroupSq (φ := φ) g a := by
  refine (castSq_eq_iff_heq _ _ _ _ _ _).mpr ?_
  refine CrossedProduct.sqCell_heq rfl
    (Category.comp_id (X := SingleObj.star G) (Y := SingleObj.star G)
      (g : SingleObj.star G ⟶ SingleObj.star G))
    (Category.comp_id (X := SingleObj.star G) (Y := SingleObj.star G)
      (g : SingleObj.star G ⟶ SingleObj.star G))
    rfl (heq_of_eq ?_)
  rw [CrossedProduct.vCompCell_val, CrossedProduct.ofHId_val, CrossedProduct.ofGlobular2Cell_val,
    crossedGroupSq_val]
  change (grothendieckToCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
      ((abelianGroupPiTwoIndexingEquiv G A).symm φ)).map
      (PiTwoGrothendieck.mkHom (a := SingleObj.star G) (b := SingleObj.star G)
        (g : SingleObj.star G ⟶ SingleObj.star G) 1) ≫
    (oneCellToCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
      ((abelianGroupPiTwoIndexingEquiv G A).symm φ)).map
      (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨a⟩) = _
  rw [oneCellToCrossed_piTwo_eq, ← Functor.map_comp, ← PiTwoGrothendieck.mkHom_eq_unit_comp]

/-- Every square in `2Ω A ⋊_Φ Ω G` has equal left and right vertical boundaries. -/
theorem crossedGroupSq_left_eq_right {φ : G →* MulAut A}
    {a b a' b' : CrossedProduct (SingleObj G) (TwoSingleObj A) (Equiv.refl Unit)
      ((abelianGroupPiTwoIndexingEquiv G A).symm φ)}
    {M : Pro a b}
    {u : a.as ⟶ a'.as} {v : b.as ⟶ b'.as}
    {M' : Pro a' b'}
    (α : CrossedProduct.SqCell (V := SingleObj G) (B := TwoSingleObj A)
      (e := Equiv.refl Unit) (Φ := (abelianGroupPiTwoIndexingEquiv G A).symm φ) M u v M') :
    u = v := by
  classical
  rcases a with ⟨⟨⟩⟩; rcases b with ⟨⟨⟩⟩; rcases a' with ⟨⟨⟩⟩; rcases b' with ⟨⟨⟩⟩
  by_cases hP : ∃ ψ : (⟨(), (), M⟩ : OneCell (TwoSingleObj A)) ⟶ ⟨(), (), M'⟩,
      (oneCellToCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
        ((abelianGroupPiTwoIndexingEquiv G A).symm φ)).map ψ = α.val
  · rcases hP with ⟨ψ, hψ⟩
    have hu : (u : SingleObj.star G ⟶ SingleObj.star G) = 𝟙 (SingleObj.star G) := by
      have hL := α.hL
      rw [← hψ, crossedSquareCatFrameHom_oneCell] at hL
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hL
      exact hL.symm
    have hv : (v : SingleObj.star G ⟶ SingleObj.star G) = 𝟙 (SingleObj.star G) := by
      have hR := α.hR
      rw [← hψ, crossedSquareCatFrameHom_oneCell] at hR
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hR
      exact hR.symm
    exact hu.trans hv.symm
  · obtain ⟨_, _, huv, _, _, _⟩ := CrossedProduct.exists_canon_of_not_oneCell α hP
    exact eq_of_heq huv

private lemma crossedGroupSq_injective {φ : G →* MulAut A} (g : G) :
    Function.Injective (crossedGroupSq (φ := φ) g) := by
  intro a₁ a₂ h
  have hval : (crossedGroupSq (φ := φ) g a₁).val = (crossedGroupSq (φ := φ) g a₂).val :=
    congrArg CrossedProduct.SqCell.val h
  simp only [crossedGroupSq_val] at hval
  have hmk := (grothendieckToCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit)
    ((abelianGroupPiTwoIndexingEquiv G A).symm φ)).map_injective hval
  exact congrArg (fun k ↦ k.fiber.val) hmk

private lemma crossedGroupSq_surjective {φ : G →* MulAut A} (g : G) :
    Function.Surjective (crossedGroupSq (φ := φ) g) := by
  classical
  intro α
  let Φ := (abelianGroupPiTwoIndexingEquiv G A).symm φ
  by_cases hP : ∃ ψ : (⟨(), (), ()⟩ : OneCell (TwoSingleObj A)) ⟶ ⟨(), (), ()⟩,
      (oneCellToCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit) Φ).map ψ =
        α.val
  · rcases hP with ⟨ψ, hψ⟩
    have hg : (g : SingleObj.star G ⟶ SingleObj.star G) = 𝟙 (SingleObj.star G) := by
      have hL := α.hL
      rw [← hψ, crossedSquareCatFrameHom_oneCell] at hL
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hL
      exact hL.symm
    refine ⟨ψ.hom, ?_⟩
    apply CrossedProduct.SqCell.ext
    rw [crossedGroupSq_val, ← hψ]
    have hψ' : ψ = piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨ψ.hom⟩ := by ext; rfl
    calc (grothendieckToCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit) Φ).map
          (PiTwoGrothendieck.mkHom (Φ := Φ)
            (a := SingleObj.star G) (b := SingleObj.star G) g ⟨ψ.hom⟩)
        = (grothendieckToCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit) Φ).map
            (PiTwoGrothendieck.mkHom (Φ := Φ)
              (a := SingleObj.star G) (b := SingleObj.star G)
              (𝟙 (SingleObj.star G)) ⟨ψ.hom⟩) := by
            rw [hg]
      _ = (oneCellToCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit) Φ).map
            (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨ψ.hom⟩) :=
          (oneCellToCrossed_piTwo_eq ψ.hom).symm
      _ = (oneCellToCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit) Φ).map
            ψ :=
          congrArg _ hψ'.symm
  · obtain ⟨_, _, _, φUp, φDown, hαcanon⟩ := CrossedProduct.exists_canon_of_not_oneCell α hP
    have hα := eq_of_heq hαcanon
    refine ⟨φ g φUp.hom * φDown.hom, ?_⟩
    apply CrossedProduct.SqCell.ext
    rw [crossedGroupSq_val, hα]
    have hup : φUp = piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨φUp.hom⟩ := by ext; rfl
    have hdn : φDown = piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨φDown.hom⟩ := by ext; rfl
    rw [hup, hdn, oneCellToCrossed_piTwo_eq, oneCellToCrossed_piTwo_eq,
      ← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [PiTwoGrothendieck.comp_eq, PiTwoGrothendieck.comp_eq]
    simp only [abelianGroupPiTwoIndexingEquiv_symm_apply_map, twoSingleObjPiTwoEquiv_apply,
      twoSingleObjPiTwoEquiv_symm_apply, map_one, mul_one, Category.id_comp, Category.comp_id]
    congr 1
    apply PiTwo.ext
    exact mul_comm (φ g φUp.hom) φDown.hom

private lemma crossedGroupSq_bijective {φ : G →* MulAut A} (g : G) :
    Function.Bijective (crossedGroupSq (φ := φ) g) :=
  ⟨crossedGroupSq_injective g, crossedGroupSq_surjective g⟩

/-- Bijection identifying squares in `2Ω A ⋊_Φ Ω G` with vertical boundaries `g, g` with
elements of `A`. -/
noncomputable def crossedGroupSqEquiv {φ : G →* MulAut A} (g : G) :
    A ≃ CrossedProduct.SqCell (V := SingleObj G) (B := TwoSingleObj A)
      (e := Equiv.refl Unit) (Φ := (abelianGroupPiTwoIndexingEquiv G A).symm φ)
      (a := CrossedProduct.mk (SingleObj.star G)) (b := CrossedProduct.mk (SingleObj.star G))
      (a' := CrossedProduct.mk (SingleObj.star G)) (b' := CrossedProduct.mk (SingleObj.star G))
      () (g : SingleObj.star G ⟶ SingleObj.star G)
      (g : SingleObj.star G ⟶ SingleObj.star G) () :=
  Equiv.ofBijective (crossedGroupSq (φ := φ) g) (crossedGroupSq_bijective g)

@[simp]
lemma crossedGroupSqEquiv_apply {φ : G →* MulAut A} (g : G) (a : A) :
    crossedGroupSqEquiv (φ := φ) g a = crossedGroupSq (φ := φ) g a :=
  Equiv.ofBijective_apply (crossedGroupSq (φ := φ) g) (crossedGroupSq_bijective g) a

@[simp]
lemma crossedGroupSqEquiv_symm_crossedGroupSq {φ : G →* MulAut A} (g : G) (a : A) :
    (crossedGroupSqEquiv (φ := φ) g).symm (crossedGroupSq (φ := φ) g a) = a :=
  (crossedGroupSqEquiv (φ := φ) g).symm_apply_apply a

/-- Horizontal composition in `2Ω A ⋊_Φ Ω G`: `(g, a) ⋆_h (g, b) = (g, a * b)`. -/
theorem crossedGroupSq_hComp {φ : G →* MulAut A} (g : G) (a b : A) :
    CrossedProduct.hCompCell (crossedGroupSq (φ := φ) g a) (crossedGroupSq (φ := φ) g b) =
      crossedGroupSq (φ := φ) g (a * b) := by
  let Φ := (abelianGroupPiTwoIndexingEquiv G A).symm φ
  have hcanon : ∀ x : A, (crossedGroupSq (φ := φ) g x).val =
      (oneCellToCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit) Φ).map
          (𝟙 (⟨(), (), ()⟩ : OneCell (TwoSingleObj A))) ≫
        (grothendieckToCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit) Φ).map
          (PiTwoGrothendieck.mkHom (a := SingleObj.star G) (b := SingleObj.star G) g 1) ≫
        (oneCellToCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit) Φ).map
          (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨x⟩) := by
    intro x
    rw [crossedGroupSq_val, PiTwoGrothendieck.mkHom_eq_unit_comp, Functor.map_comp,
      ← oneCellToCrossed_piTwo_eq, CategoryTheory.Functor.map_id, Category.id_comp]
  apply CrossedProduct.SqCell.ext
  rw [CrossedProduct.hCompCell_val_of_canon (crossedGroupSq (φ := φ) g a)
      (crossedGroupSq (φ := φ) g b) (𝟙 _) (piTwoToTwoCell ⟨a⟩) (𝟙 _) (piTwoToTwoCell ⟨b⟩)
      (hcanon a) (hcanon b), CrossedProduct.hCompCanon_def, hcanon (a * b)]
  have htop : CrossedProduct.hCompTwoCell (𝟙 (⟨(), (), ()⟩ : OneCell (TwoSingleObj A)))
        (𝟙 (⟨(), (), ()⟩ : OneCell (TwoSingleObj A))) ≫
      CrossedProduct.unitMulHom (B := TwoSingleObj A) () =
      𝟙 (⟨(), (), ()⟩ : OneCell (TwoSingleObj A)) := by
    rw [CrossedProduct.hCompTwoCell_id, Category.id_comp]
    ext
    simp
    rfl
  have hbot : CrossedProduct.unitMulInv (B := TwoSingleObj A) () ≫
      CrossedProduct.hCompTwoCell
        (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨a⟩)
        (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨b⟩) =
      piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨a * b⟩ := by
    ext
    simp only [TwoCellHom.comp_hom, eqToHom_refl, CrossedProduct.unitMulInv_hom,
      TwoCellHom.transport_rfl, CrossedProduct.hCompTwoCell_hom, piTwoToTwoCell_hom,
      whiskerRight_id, id_whiskerLeft, unitors_equal, unitors_inv_equal, Category.assoc,
      Iso.inv_hom_id_assoc, Category.id_comp]
    change (1 : A) * (a * (b * (1 : A))) = a * b
    rw [mul_one, one_mul]
  change (oneCellToCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit) Φ).map
      (CrossedProduct.hCompTwoCell (𝟙 (⟨(), (), ()⟩ : OneCell (TwoSingleObj A)))
        (𝟙 (⟨(), (), ()⟩ : OneCell (TwoSingleObj A))) ≫
        CrossedProduct.unitMulHom (B := TwoSingleObj A) ()) ≫ _ ≫
    (oneCellToCrossed (V := SingleObj G) (B := TwoSingleObj A) (Equiv.refl Unit) Φ).map
      (CrossedProduct.unitMulInv (B := TwoSingleObj A) () ≫
        CrossedProduct.hCompTwoCell
          (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨a⟩)
          (piTwoToTwoCell (B := TwoSingleObj A) (a := ()) ⟨b⟩)) = _
  rw [htop, hbot]

/-- Vertical composition in `2Ω A ⋊_Φ Ω G`: `(g, a) ⋆_v (h, b) = (h * g, φ h a * b)`
where `h * g = g ≫ h` in `SingleObj G`. -/
theorem crossedGroupSq_vComp {φ : G →* MulAut A} (g h : G) (a b : A) :
    CrossedProduct.vCompCell (crossedGroupSq (φ := φ) g a) (crossedGroupSq (φ := φ) h b) =
      crossedGroupSq (φ := φ) (h * g) (φ h a * b) := by
  apply CrossedProduct.SqCell.ext
  rw [CrossedProduct.vCompCell_val, crossedGroupSq_val, crossedGroupSq_val, crossedGroupSq_val,
    ← Functor.map_comp, PiTwoGrothendieck.comp_eq]
  congr 2
  apply PiTwo.ext
  change b * φ h a = φ h a * b
  exact mul_comm b (φ h a)

/-- Strict isomorphism between the category of morphisms `(2Ω A ⋊_Φ Ω G)₁` and the delooping
groupoid `SingleObj (A ⋊[φ] G)` of the semidirect product `A ⋊[φ] G`. -/
noncomputable def crossedGroupMorCatIsoSemidirect (φ : G →* MulAut A) :
    StrictFunctorIso
      (DoubleMorObj (CrossedProduct (SingleObj G) (TwoSingleObj A) (Equiv.refl Unit)
        ((abelianGroupPiTwoIndexingEquiv G A).symm φ)))
      (SingleObj (A ⋊[φ] G)) := by
  let Φ := (abelianGroupPiTwoIndexingEquiv G A).symm φ
  let D := CrossedProduct (SingleObj G) (TwoSingleObj A) (Equiv.refl Unit) Φ
  let a₀ : D := CrossedProduct.mk (SingleObj.star G)
  let X₀ : DoubleMorObj D := ⟨a₀, a₀, hId a₀⟩
  let mor : ∀ {X Y : DoubleMorObj D}, G → (X.src ⟶ Y.src) := fun g ↦ g
  let morR : ∀ {X Y : DoubleMorObj D}, G → (X.tgt ⟶ Y.tgt) := fun g ↦ g
  let toG : ∀ {X Y : DoubleMorObj D}, (X.src ⟶ Y.src) → G := fun f ↦ f
  have hobj : ∀ X : DoubleMorObj D, X = X₀ := by
    rintro ⟨⟨xs⟩, ⟨xt⟩, xp⟩
    have hxs : xs = SingleObj.star G := Unit.ext xs (SingleObj.star G)
    have hxt : xt = SingleObj.star G := Unit.ext xt (SingleObj.star G)
    subst hxs hxt
    have hxp : xp = hId a₀ := Unit.ext xp (hId a₀)
    exact DoubleMorObj.ext rfl rfl (heq_of_eq hxp)
  let mkCell : ∀ (g : G) (a : A),
      Sq X₀.pro (mor (X := X₀) (Y := X₀) g) (morR (X := X₀) (Y := X₀) g) X₀.pro := fun g a ↦
    castSq (D := D) rfl rfl rfl rfl (crossedGroupSq (φ := φ) g a)
  let extract : ∀ {X Y : DoubleMorObj D}, (X ⟶ Y) → A := fun {X Y} α ↦
    (crossedGroupSqEquiv (φ := φ) (toG α.left)).symm
      (castSq (D := D) rfl rfl (crossedGroupSq_left_eq_right (φ := φ) α.sq).symm rfl α.sq)
  have hextract_spec : ∀ {X Y : DoubleMorObj D} (α : X ⟶ Y),
      HEq α.sq (crossedGroupSq (φ := φ) (toG α.left) (extract α)) := by
    intro X Y α
    have hlr : α.left = α.right := crossedGroupSq_left_eq_right (φ := φ) α.sq
    let sq' : CrossedProduct.SqCell (V := SingleObj G) (B := TwoSingleObj A)
        (e := Equiv.refl Unit) (Φ := Φ)
        (a := CrossedProduct.mk (SingleObj.star G))
        (b := CrossedProduct.mk (SingleObj.star G))
        (a' := CrossedProduct.mk (SingleObj.star G))
        (b' := CrossedProduct.mk (SingleObj.star G))
        () (toG α.left) (toG α.left) () :=
      castSq (D := D) rfl rfl hlr.symm rfl α.sq
    have h1 : crossedGroupSq (φ := φ) (toG α.left) (extract α) = sq' :=
      (crossedGroupSqEquiv (φ := φ) (toG α.left)).apply_symm_apply sq'
    rw [h1]
    exact (castSq_heq rfl rfl hlr.symm rfl α.sq).symm
  have hextract_eq : ∀ (g : G) (a : A),
      extract (X := X₀) (Y := X₀) ⟨mor g, morR g, mkCell g a⟩ = a := by
    intro g a
    have h1 : HEq (⟨mor g, morR g, mkCell g a⟩ : X₀ ⟶ X₀).sq
        (crossedGroupSq (φ := φ) g (extract (X := X₀) (Y := X₀) ⟨mor g, morR g, mkCell g a⟩)) :=
      hextract_spec ⟨mor g, morR g, mkCell g a⟩
    have h2 : HEq (⟨mor g, morR g, mkCell g a⟩ : X₀ ⟶ X₀).sq (crossedGroupSq (φ := φ) g a) :=
      castSq_heq rfl rfl rfl rfl _
    exact crossedGroupSq_injective g (eq_of_heq (h1.symm.trans h2))
  let toF : DoubleMorObj D ⥤ SingleObj (A ⋊[φ] G) :=
    { obj := fun _ ↦ SingleObj.star (A ⋊[φ] G)
      map := fun {X Y} α ↦ (⟨extract α, toG α.left⟩ : A ⋊[φ] G)
      map_id := fun X ↦ by
        have hX : X = X₀ := hobj X
        subst hX
        have hid : vIdSq X₀.pro = mkCell (1 : G) (1 : A) := by
          refine Eq.symm ((castSq_eq_iff_heq _ _ _ _ _ _).mpr ?_)
          refine heq_of_eq (CrossedProduct.SqCell.ext ?_)
          change (crossedGroupSq (φ := φ) (1 : G) (1 : A)).val =
            (CrossedProduct.vIdCell (V := SingleObj G) (B := TwoSingleObj A)
              (e := Equiv.refl Unit) (Φ := Φ) (a := a₀) (b := a₀) ()).val
          rw [CrossedProduct.vIdCell_val, crossedGroupSq_val]
          change (grothendieckToCrossed (V := SingleObj G) (B := TwoSingleObj A)
            (Equiv.refl Unit) Φ).map (PiTwoGrothendieck.mkHom (a := SingleObj.star G)
              (b := SingleObj.star G) (𝟙 (SingleObj.star G)) 1) = 𝟙 _
          rw [← PiTwoGrothendieck.id_eq, CategoryTheory.Functor.map_id]
        have heq : (𝟙 X₀ : X₀ ⟶ X₀) = ⟨mor (1 : G), morR (1 : G), mkCell (1 : G) (1 : A)⟩ :=
          DoubleMorHom.ext (SingleObj.id_as_one G a₀.as) (SingleObj.id_as_one G a₀.as)
            (heq_of_eq hid)
        change (⟨extract (𝟙 X₀), toG (𝟙 X₀ : X₀ ⟶ X₀).left⟩ : A ⋊[φ] G) = 1
        rw [heq, hextract_eq]
        rfl
      map_comp := fun {X Y Z} α β ↦ by
        have hX : X = X₀ := hobj X
        have hY : Y = X₀ := hobj Y
        have hZ : Z = X₀ := hobj Z
        subst hX hY hZ
        have hlrα : α.left = α.right := crossedGroupSq_left_eq_right (φ := φ) α.sq
        have hlrβ : β.left = β.right := crossedGroupSq_left_eq_right (φ := φ) β.sq
        have hα := hextract_spec α
        have hβ := hextract_spec β
        have hcm : α.left ≫ β.left = mor (toG β.left * toG α.left) :=
          SingleObj.comp_as_mul G (x := a₀.as) (y := a₀.as) (z := a₀.as) α.left β.left
        have hcmR : α.right ≫ β.right = morR (toG β.left * toG α.left) := by
          rw [← hlrα, ← hlrβ]; exact hcm
        have hv : HEq (α ≫ β).sq (mkCell (toG β.left * toG α.left)
            (φ (toG β.left) (extract α) * extract β)) := by
          change HEq (vCompSq α.sq β.sq) (castSq (D := D) rfl rfl rfl rfl _)
          refine HEq.trans ?_ (castSq_heq rfl rfl rfl rfl _).symm
          rw [← crossedGroupSq_vComp]
          exact vCompSq_heq rfl rfl rfl rfl hlrα.symm rfl hlrβ.symm hα hβ
        have hcomp : (α ≫ β) = ⟨mor (toG β.left * toG α.left), morR (toG β.left * toG α.left),
            mkCell (toG β.left * toG α.left) (φ (toG β.left) (extract α) * extract β)⟩ :=
          DoubleMorHom.ext hcm hcmR hv
        let morSem : (A ⋊[φ] G) →
            (SingleObj.star (A ⋊[φ] G) ⟶ SingleObj.star (A ⋊[φ] G)) := fun x ↦ x
        have hmul : morSem ⟨extract α, toG α.left⟩ ≫ morSem ⟨extract β, toG β.left⟩ =
            (⟨extract β, toG β.left⟩ : A ⋊[φ] G) *
              (⟨extract α, toG α.left⟩ : A ⋊[φ] G) :=
          SingleObj.comp_as_mul (A ⋊[φ] G)
            (morSem ⟨extract α, toG α.left⟩) (morSem ⟨extract β, toG β.left⟩)
        change (⟨extract (α ≫ β), toG (α ≫ β).left⟩ : A ⋊[φ] G) = _
        rw [hcomp, hextract_eq, hmul]
        ext
        · change φ (toG β.left) (extract α) * extract β =
            extract β * φ (toG β.left) (extract α)
          exact mul_comm _ _
        · exact hcm }
  let invF : SingleObj (A ⋊[φ] G) ⥤ DoubleMorObj D :=
    { obj := fun _ ↦ X₀
      map := fun x ↦ ⟨mor x.right, morR x.right, mkCell x.right x.left⟩
      map_id := fun _ ↦ by
        refine DoubleMorHom.ext (SingleObj.id_as_one G a₀.as).symm
          (SingleObj.id_as_one G a₀.as).symm ?_
        refine (castSq_heq rfl rfl rfl rfl _).trans ?_
        refine heq_of_eq (CrossedProduct.SqCell.ext ?_)
        change (crossedGroupSq (φ := φ) (1 : G) (1 : A)).val =
          (CrossedProduct.vIdCell (V := SingleObj G) (B := TwoSingleObj A)
            (e := Equiv.refl Unit) (Φ := Φ) (a := a₀) (b := a₀) ()).val
        rw [crossedGroupSq_val, CrossedProduct.vIdCell_val]
        change (grothendieckToCrossed (V := SingleObj G) (B := TwoSingleObj A)
          (Equiv.refl Unit) Φ).map (PiTwoGrothendieck.mkHom (a := SingleObj.star G)
            (b := SingleObj.star G) (𝟙 (SingleObj.star G)) 1) = 𝟙 _
        rw [← PiTwoGrothendieck.id_eq, CategoryTheory.Functor.map_id]
      map_comp := fun x y ↦ by
        refine DoubleMorHom.ext rfl rfl ?_
        change HEq (mkCell (y.right * x.right) (y.left * φ y.right x.left))
          (vCompSq (mkCell x.right x.left) (mkCell y.right y.left))
        refine (castSq_heq rfl rfl rfl rfl _).trans ?_
        refine HEq.trans ?_
          (vCompSq_heq rfl rfl rfl rfl rfl rfl rfl
            (castSq_heq rfl rfl rfl rfl _).symm (castSq_heq rfl rfl rfl rfl _).symm)
        refine heq_of_eq ?_
        change crossedGroupSq (φ := φ) (y.right * x.right) (y.left * φ y.right x.left) =
          CrossedProduct.vCompCell
            (crossedGroupSq (φ := φ) x.right x.left)
            (crossedGroupSq (φ := φ) y.right y.left)
        rw [crossedGroupSq_vComp, mul_comm y.left] }
  refine ⟨toF, invF, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext (fun X ↦ (hobj X).symm) (fun X Y α ↦ ?_)
    have hX : X = X₀ := hobj X
    have hY : Y = X₀ := hobj Y
    subst hX hY
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have hlr : α.left = α.right := crossedGroupSq_left_eq_right (φ := φ) α.sq
    refine DoubleMorHom.ext rfl hlr ?_
    change HEq (mkCell (toG α.left) (extract α)) α.sq
    exact (castSq_heq rfl rfl rfl rfl _).trans (hextract_spec α).symm
  · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ x ↦ ?_)
    change (⟨extract ⟨mor x.right, morR x.right, mkCell x.right x.left⟩,
      x.right⟩ : A ⋊[φ] G) = 𝟙 _ ≫ x ≫ 𝟙 _
    rw [hextract_eq, Category.id_comp, Category.comp_id]
    rfl

end ForwardGroupCrossedProduct

end Papers.arxiv_2310_18673
