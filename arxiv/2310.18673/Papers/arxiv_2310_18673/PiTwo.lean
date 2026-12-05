/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.CategoryTheory.HigherDimensional.DoubleCategory
public import Mathlib.Algebra.Category.MonCat.Basic

import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.GroupTheory.EckmannHilton
import TauCeti.CategoryTheory.Monoidal.Scalar

/-!
# Second Homotopy Monoids `π₂` and `π₂`-Indexings

This module develops the commutative monoid `π₂` of endo-2-cells on identity 1-morphisms in
bicategories and strict double categories, together with `π₂`-indexings and `π₂`-opindexings on
decorated bicategories.

## Main declarations

- `PiTwo`, `PiTwo.instCommMonoid`, `PiTwo.hMul`, `PiTwo.hMul_eq_mul`: commutative monoid of
  endo-2-morphisms on `𝟙 a` in a bicategory `B`, with equality of horizontal and vertical
  multiplications.
- `DoublePiTwo`, `DoublePiTwo.instCommMonoid`, `DoublePiTwo.hMul`, `DoublePiTwo.hMul_eq_mul`,
  `doublePiTwoEquivHorPiTwo`: doubly-globular squares at `a` in a strict double category `D`,
  Eckmann–Hilton coincidence of horizontal and vertical composition, and the canonical
  multiplicative isomorphism with `PiTwo (HorBicat D) (HorBicat.mk a)`.
- `PiTwoIndexing`, `PiTwoIndexing.toFunctor`, `piTwoIndexingEquivFunctor`,
  `PiTwoIndexing.ofIsoFunctor`: `π₂`-indexings on decorated bicategories `(V, B)` along an object
  bijection `e : V ≃ B`, their equivalence with functors `V ⥤ CommMonCat.{w}` equal on objects
  to `a ↦ CommMonCat.of (PiTwo B (e a))`, and construction from functors equipped with pointwise
  multiplicative equivalences.
- `PiTwoOpindexing`: `π₂`-opindexings as `π₂`-indexings on `(Vᵒᵖ, B)`, together with
  contravariant functoriality API lemmas.

## Source correspondence

Formalization of preliminaries and `π₂`-indexings from Juan Orendain and José Rubén
Maldonado-Herrera, *Internalizations of decorated bicategories via $\pi_2$-indexings*
(`main.tex`, `arXiv:2310.18673`):

- Subsection `\label{ss:Doubelcats}`: `PiTwo`, `DoublePiTwo`, `DoublePiTwo.hMul_eq_mul`,
  `doublePiTwoEquivHorPiTwo`.
- Definition `\label{def:opindexing}` (Subsection `\label{ss:endindexings}`):
  `PiTwoIndexing`, `PiTwoIndexing.toFunctor`, `piTwoIndexingEquivFunctor`,
  `PiTwoIndexing.ofIsoFunctor`, `PiTwoOpindexing`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_18673

open CategoryTheory

universe w v v₁ v₂ u u₁ u₂

section PiTwo

open scoped Bicategory

/-- The commutative monoid `π₂(B, a)` of endo-2-morphisms `(𝟙 a : a ⟶ a) ⟶ 𝟙 a` on the identity
1-morphism of an object `a` in a bicategory `B`. -/
@[ext]
structure PiTwo (B : Type u) [Bicategory.{w, v} B] (a : B) : Type w where
  /-- The underlying endo-2-morphism `(𝟙 a : a ⟶ a) ⟶ 𝟙 a`. -/
  val : (𝟙 a : a ⟶ a) ⟶ 𝟙 a

namespace PiTwo

variable {B : Type u} [Bicategory.{w, v} B] {a : B}

/-- Vertical 2-cell composition and identity give `PiTwo B a` a commutative monoid structure,
with commutativity obtained from scalar commutativity in `EndMonoidal a`. -/
instance instCommMonoid : CommMonoid (PiTwo B a) where
  one := ⟨𝟙 (𝟙 a)⟩
  mul x y := ⟨x.val ≫ y.val⟩
  one_mul x := by ext; exact Category.id_comp x.val
  mul_one x := by ext; exact Category.comp_id x.val
  mul_assoc x y z := by ext; exact Category.assoc x.val y.val z.val
  mul_comm x y := by
    ext
    exact TauCeti.scalar_comm (C := EndMonoidal a) x.val y.val

/-- Default element `1` of `PiTwo B a`. -/
instance instInhabited : Inhabited (PiTwo B a) := ⟨1⟩

/-- Definitional characterization of `1 : PiTwo B a`. -/
lemma one_def : (1 : PiTwo B a) = ⟨𝟙 (𝟙 a)⟩ := rfl

/-- Definitional characterization of multiplication on `PiTwo B a`. -/
lemma mul_def (x y : PiTwo B a) : x * y = ⟨x.val ≫ y.val⟩ := rfl

@[simp, grind =]
lemma val_one : (1 : PiTwo B a).val = 𝟙 (𝟙 a) := rfl

@[simp, grind =]
lemma val_mul (x y : PiTwo B a) : (x * y).val = x.val ≫ y.val := rfl

@[simp, grind =]
lemma mk_val (x : PiTwo B a) : mk x.val = x := rfl

/-- The underlying 2-cell projection `PiTwo.val` is injective. -/
theorem val_injective :
    Function.Injective (val : PiTwo B a → ((𝟙 a : a ⟶ a) ⟶ 𝟙 a)) :=
  fun _ _ h ↦ PiTwo.ext h

/-- Horizontal multiplication on `PiTwo B a` defined by whiskering and left-unitor
conjugation. -/
def hMul (x y : PiTwo B a) : PiTwo B a :=
  ⟨(λ_ (𝟙 a)).inv ≫ (x.val ▷ 𝟙 a) ≫ (𝟙 a ◁ y.val) ≫ (λ_ (𝟙 a)).hom⟩

/-- Definitional characterization of `PiTwo.hMul`. -/
lemma hMul_def (x y : PiTwo B a) :
    hMul x y = ⟨(λ_ (𝟙 a)).inv ≫ (x.val ▷ 𝟙 a) ≫ (𝟙 a ◁ y.val) ≫ (λ_ (𝟙 a)).hom⟩ := rfl

@[simp, grind =]
lemma val_hMul (x y : PiTwo B a) :
    (hMul x y).val = (λ_ (𝟙 a)).inv ≫ (x.val ▷ 𝟙 a) ≫ (𝟙 a ◁ y.val) ≫ (λ_ (𝟙 a)).hom :=
  rfl

/-- Horizontal multiplication on `PiTwo B a` agrees with vertical multiplication. -/
theorem hMul_eq_mul (x y : PiTwo B a) : hMul x y = x * y := by
  ext
  simp only [val_hMul, val_mul, Bicategory.whiskerRight_id, Bicategory.id_whiskerLeft,
    Bicategory.unitors_equal, Bicategory.unitors_inv_equal, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end PiTwo

end PiTwo

section DoublePiTwo

/-- The commutative monoid `π₂(D, a)` of doubly-globular squares in a strict double category `D`,
whose top and bottom boundaries are `StrictDoubleCategory.hId a` and whose left and right
boundaries are `𝟙 a`. -/
@[ext]
structure DoublePiTwo (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] (a : D) : Type w where
  /-- The underlying doubly-globular square at `a`. -/
  val : StrictDoubleCategory.Sq (StrictDoubleCategory.hId a) (𝟙 a) (𝟙 a)
    (StrictDoubleCategory.hId a)

namespace DoublePiTwo

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a : D}

/-- Horizontal multiplication on `DoublePiTwo D a` given by horizontal composition of squares
transported along the strict horizontal unit identity `hId a ⊙ hId a = hId a`. -/
def hMul (x y : DoublePiTwo D a) : DoublePiTwo D a :=
  ⟨StrictDoubleCategory.castSq (StrictDoubleCategory.hId_hComp _) rfl rfl
    (StrictDoubleCategory.hId_hComp _) (StrictDoubleCategory.hCompSq x.val y.val)⟩

/-- Definitional characterization of `DoublePiTwo.hMul`. -/
lemma hMul_def (x y : DoublePiTwo D a) :
    hMul x y = ⟨StrictDoubleCategory.castSq (StrictDoubleCategory.hId_hComp _) rfl rfl
      (StrictDoubleCategory.hId_hComp _) (StrictDoubleCategory.hCompSq x.val y.val)⟩ :=
  rfl

@[simp, grind =]
lemma val_hMul (x y : DoublePiTwo D a) :
    (hMul x y).val = StrictDoubleCategory.castSq (StrictDoubleCategory.hId_hComp _) rfl rfl
      (StrictDoubleCategory.hId_hComp _) (StrictDoubleCategory.hCompSq x.val y.val) :=
  rfl

private lemma isUnital_hMul :
    EckmannHilton.IsUnital (hMul (D := D) (a := a))
      ⟨StrictDoubleCategory.vIdSq (StrictDoubleCategory.hId a)⟩ where
  left_id x := by
    ext
    rw [val_hMul]
    exact eq_of_heq
      ((StrictDoubleCategory.castSq_heq _ _ _ _ _).trans
        (StrictDoubleCategory.vIdSq_hCompSq_globular x.val))
  right_id x := by
    ext
    rw [val_hMul]
    exact eq_of_heq
      ((StrictDoubleCategory.castSq_heq _ _ _ _ _).trans
        (StrictDoubleCategory.hCompSq_vIdSq_globular x.val))

private lemma isUnital_vMul :
    EckmannHilton.IsUnital
      (fun x y : DoublePiTwo D a ↦ ⟨StrictDoubleCategory.vCompGlobular x.val y.val⟩)
      ⟨StrictDoubleCategory.vIdSq (StrictDoubleCategory.hId a)⟩ where
  left_id x := by
    ext
    exact eq_of_heq
      ((StrictDoubleCategory.vCompGlobular_heq _ _).trans
        (StrictDoubleCategory.vIdSq_vCompSq x.val))
  right_id x := by
    ext
    exact eq_of_heq
      ((StrictDoubleCategory.vCompGlobular_heq _ _).trans
        (StrictDoubleCategory.vCompSq_vIdSq x.val))

private lemma hMul_vMul_distrib (x y z w : DoublePiTwo D a) :
    hMul ⟨StrictDoubleCategory.vCompGlobular x.val y.val⟩
        ⟨StrictDoubleCategory.vCompGlobular z.val w.val⟩ =
      ⟨StrictDoubleCategory.vCompGlobular (hMul x z).val (hMul y w).val⟩ := by
  ext
  refine eq_of_heq ?_
  have hL1 := StrictDoubleCategory.castSq_heq (StrictDoubleCategory.hId_hComp _) rfl rfl
    (StrictDoubleCategory.hId_hComp _)
    (StrictDoubleCategory.hCompSq (StrictDoubleCategory.vCompGlobular x.val y.val)
      (StrictDoubleCategory.vCompGlobular z.val w.val))
  have hL2 := StrictDoubleCategory.hCompSq_heq (D := D) rfl rfl rfl rfl
    (Category.id_comp (𝟙 a)).symm (Category.id_comp (𝟙 a)).symm (Category.id_comp (𝟙 a)).symm
    (StrictDoubleCategory.vCompGlobular_heq x.val y.val)
    (StrictDoubleCategory.vCompGlobular_heq z.val w.val)
  have hMid := heq_of_eq (StrictDoubleCategory.interchange x.val y.val z.val w.val)
  have hR1 := StrictDoubleCategory.vCompSq_heq (D := D)
    (StrictDoubleCategory.hId_hComp (StrictDoubleCategory.hId a))
    (StrictDoubleCategory.hId_hComp (StrictDoubleCategory.hId a))
    (StrictDoubleCategory.hId_hComp (StrictDoubleCategory.hId a))
    rfl rfl rfl rfl
    (StrictDoubleCategory.castSq_heq (StrictDoubleCategory.hId_hComp _) rfl rfl
      (StrictDoubleCategory.hId_hComp _) (StrictDoubleCategory.hCompSq x.val z.val)).symm
    (StrictDoubleCategory.castSq_heq (StrictDoubleCategory.hId_hComp _) rfl rfl
      (StrictDoubleCategory.hId_hComp _) (StrictDoubleCategory.hCompSq y.val w.val)).symm
  have hR2 := (StrictDoubleCategory.vCompGlobular_heq (hMul x z).val (hMul y w).val).symm
  exact hL1.trans (hL2.trans (hMid.trans (hR1.trans hR2)))

/-- Vertical globular composition and vertical identity on `hId a` equip `DoublePiTwo D a` with
a commutative monoid structure via the Eckmann–Hilton argument. -/
instance instCommMonoid : CommMonoid (DoublePiTwo D a) where
  one := ⟨StrictDoubleCategory.vIdSq (StrictDoubleCategory.hId a)⟩
  mul x y := ⟨StrictDoubleCategory.vCompGlobular x.val y.val⟩
  one_mul x := by exact isUnital_vMul.left_id x
  mul_one x := by exact isUnital_vMul.right_id x
  mul_assoc x y z := by
    ext
    exact @Category.assoc (StrictDoubleCategory.Pro a a) _ _ _ _ _ x.val y.val z.val
  mul_comm x y := by
    exact (EckmannHilton.mul_comm isUnital_hMul isUnital_vMul hMul_vMul_distrib).comm x y

/-- Default element `1` of `DoublePiTwo D a`. -/
instance instInhabited : Inhabited (DoublePiTwo D a) := ⟨1⟩

/-- Definitional characterization of `1 : DoublePiTwo D a`. -/
lemma one_def :
    (1 : DoublePiTwo D a) = ⟨StrictDoubleCategory.vIdSq (StrictDoubleCategory.hId a)⟩ :=
  rfl

/-- Definitional characterization of multiplication on `DoublePiTwo D a`. -/
lemma mul_def (x y : DoublePiTwo D a) :
    x * y = ⟨StrictDoubleCategory.vCompGlobular x.val y.val⟩ :=
  rfl

@[simp, grind =]
lemma val_one :
    (1 : DoublePiTwo D a).val = StrictDoubleCategory.vIdSq (StrictDoubleCategory.hId a) :=
  rfl

@[simp, grind =]
lemma val_mul (x y : DoublePiTwo D a) :
    (x * y).val = StrictDoubleCategory.vCompGlobular x.val y.val :=
  rfl

@[simp, grind =]
lemma mk_val (x : DoublePiTwo D a) : mk x.val = x := rfl

/-- The underlying square projection `DoublePiTwo.val` is injective. -/
theorem val_injective :
    Function.Injective (val : DoublePiTwo D a →
      StrictDoubleCategory.Sq (StrictDoubleCategory.hId a) (𝟙 a) (𝟙 a)
        (StrictDoubleCategory.hId a)) :=
  fun _ _ h ↦ DoublePiTwo.ext h

/-- Horizontal and vertical multiplication on `DoublePiTwo D a` coincide by the Eckmann–Hilton
argument and middle-four interchange. -/
theorem hMul_eq_mul (x y : DoublePiTwo D a) : hMul x y = x * y :=
  congrFun (congrFun (EckmannHilton.mul isUnital_hMul isUnital_vMul hMul_vMul_distrib) x) y

end DoublePiTwo

/-- Canonical multiplicative isomorphism `DoublePiTwo D a ≃* PiTwo (HorBicat D) (HorBicat.mk a)`
identifying doubly-globular squares in `D` with endo-2-cells on `𝟙 (HorBicat.mk a)` in its
horizontal strict bicategory `HorBicat D`. -/
def doublePiTwoEquivHorPiTwo {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a : D} :
    DoublePiTwo D a ≃* PiTwo (HorBicat D) (HorBicat.mk a) where
  toFun x := ⟨x.val⟩
  invFun y := ⟨y.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
lemma doublePiTwoEquivHorPiTwo_apply {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a : D}
    (x : DoublePiTwo D a) : doublePiTwoEquivHorPiTwo x = ⟨x.val⟩ := rfl

@[simp, grind =]
lemma doublePiTwoEquivHorPiTwo_symm_apply {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a : D} (y : PiTwo (HorBicat D) (HorBicat.mk a)) :
    doublePiTwoEquivHorPiTwo.symm y = ⟨y.val⟩ := rfl

/-- `doublePiTwoEquivHorPiTwo` intertwines horizontal multiplications as well as vertical ones. -/
theorem doublePiTwoEquivHorPiTwo_hMul {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a : D}
    (x y : DoublePiTwo D a) :
    doublePiTwoEquivHorPiTwo (DoublePiTwo.hMul x y) =
      PiTwo.hMul (doublePiTwoEquivHorPiTwo x) (doublePiTwoEquivHorPiTwo y) := by
  rw [DoublePiTwo.hMul_eq_mul, PiTwo.hMul_eq_mul, map_mul]

end DoublePiTwo

section PiTwoIndexing

/-- A `π₂`-indexing on a decorated bicategory `(V, B)` with object bijection `e : V ≃ B` is a
functorial assignment of monoid homomorphisms `PiTwo B (e a) →* PiTwo B (e b)` to morphisms
`f : a ⟶ b` in `V`. -/
@[ext]
structure PiTwoIndexing (V : Type u₁) [Category.{v₁} V] (B : Type u₂) [Bicategory.{w, v₂} B]
    (e : V ≃ B) : Type (max u₁ v₁ w) where
  /-- The monoid homomorphism `PiTwo B (e a) →* PiTwo B (e b)` induced by `f : a ⟶ b`. -/
  map {a b : V} (f : a ⟶ b) : PiTwo B (e a) →* PiTwo B (e b)
  /-- Identity morphisms in `V` act as the identity monoid homomorphism. -/
  map_id (a : V) : map (𝟙 a) = MonoidHom.id _
  /-- Composition in `V` corresponds to composition of monoid homomorphisms. -/
  map_comp {a b c : V} (f : a ⟶ b) (g : b ⟶ c) :
    map (f ≫ g) = (map g).comp (map f)

namespace PiTwoIndexing

variable {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B] {e : V ≃ B}

/-- View a `PiTwoIndexing V B e` as a functor `V ⥤ CommMonCat.{w}` sending `a` to
`CommMonCat.of (PiTwo B (e a))` and `f` to `CommMonCat.ofHom (Φ.map f)`. -/
def toFunctor (Φ : PiTwoIndexing V B e) : V ⥤ CommMonCat.{w} where
  obj a := CommMonCat.of (PiTwo B (e a))
  map f := CommMonCat.ofHom (Φ.map f)
  map_id a := by simp [Φ.map_id]
  map_comp f g := by simp [Φ.map_comp]

@[simp, grind =]
lemma toFunctor_obj (Φ : PiTwoIndexing V B e) (a : V) :
    Φ.toFunctor.obj a = CommMonCat.of (PiTwo B (e a)) := rfl

@[simp, grind =]
lemma toFunctor_map (Φ : PiTwoIndexing V B e) {a b : V} (f : a ⟶ b) :
    Φ.toFunctor.map f = CommMonCat.ofHom (Φ.map f) := rfl

/-- Construct a `PiTwoIndexing` from a functor `Φ : V ⥤ CommMonCat.{w}` equipped with
pointwise multiplicative equivalences `iso a : (Φ.obj a : Type w) ≃* PiTwo B (e a)`. -/
def ofIsoFunctor (Φ : V ⥤ CommMonCat.{w})
    (iso : ∀ a, (Φ.obj a : Type w) ≃* PiTwo B (e a)) : PiTwoIndexing V B e where
  map {a b} f := (iso b).toMonoidHom.comp ((Φ.map f).hom.comp (iso a).symm.toMonoidHom)
  map_id a := by
    ext x
    simp
  map_comp {a b c} f g := by
    ext x
    simp

/-- Definitional characterization of `(ofIsoFunctor Φ iso).map f`. -/
lemma ofIsoFunctor_map_def (Φ : V ⥤ CommMonCat.{w})
    (iso : ∀ a, (Φ.obj a : Type w) ≃* PiTwo B (e a)) {a b : V} (f : a ⟶ b) :
    (ofIsoFunctor Φ iso).map f =
      (iso b).toMonoidHom.comp ((Φ.map f).hom.comp (iso a).symm.toMonoidHom) :=
  rfl

@[simp, grind =]
lemma ofIsoFunctor_map_apply (Φ : V ⥤ CommMonCat.{w})
    (iso : ∀ a, (Φ.obj a : Type w) ≃* PiTwo B (e a)) {a b : V} (f : a ⟶ b)
    (x : PiTwo B (e a)) :
    (ofIsoFunctor Φ iso).map f x = iso b (Φ.map f ((iso a).symm x)) :=
  rfl

/-- A `PiTwoIndexing` constructed via `ofIsoFunctor` has `toFunctor` naturally isomorphic to the
input functor `Φ`. -/
def ofIsoFunctorNatIso (Φ : V ⥤ CommMonCat.{w})
    (iso : ∀ a, (Φ.obj a : Type w) ≃* PiTwo B (e a)) :
    (ofIsoFunctor Φ iso).toFunctor ≅ Φ :=
  NatIso.ofComponents
    (fun a ↦
      eqToIso (PiTwoIndexing.toFunctor_obj _ a) ≪≫
        { hom := ConcreteCategory.ofHom (C := CommMonCat) (iso a).symm.toMonoidHom
          inv := ConcreteCategory.ofHom (C := CommMonCat) (iso a).toMonoidHom
          hom_inv_id := by apply CommMonCat.hom_ext; ext x; simp
          inv_hom_id := by apply CommMonCat.hom_ext; ext x; simp })
    fun {a b} f ↦ by
      apply CommMonCat.hom_ext
      change ((iso b).symm.toMonoidHom.comp ((ofIsoFunctor Φ iso).map f)) =
        (Φ.map f).hom.comp (iso a).symm.toMonoidHom
      ext x
      simp [ofIsoFunctor_map_def]

end PiTwoIndexing

/-- Canonical equivalence identifying `PiTwoIndexing V B e` with functors `V ⥤ CommMonCat.{w}`
whose object map equals `a ↦ CommMonCat.of (PiTwo B (e a))`. -/
def piTwoIndexingEquivFunctor {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
    {e : V ≃ B} :
    PiTwoIndexing V B e ≃
      { Φ : V ⥤ CommMonCat.{w} // ∀ a, Φ.obj a = CommMonCat.of (PiTwo B (e a)) } where
  toFun Φ := ⟨Φ.toFunctor, fun _ ↦ rfl⟩
  invFun Φ :=
    { map := fun {a b} f ↦ (eqToHom (Φ.2 a).symm ≫ Φ.1.map f ≫ eqToHom (Φ.2 b)).hom
      map_id := fun a ↦ by simp
      map_comp := fun {a b c} f g ↦ by
        rw [← CommMonCat.hom_comp]
        congr 1
        simp }
  left_inv Φ := by
    refine PiTwoIndexing.ext (funext fun a ↦ funext fun b ↦ funext fun f ↦ ?_)
    change (eqToHom rfl ≫ CommMonCat.ofHom (Φ.map f) ≫ eqToHom rfl).hom = Φ.map f
    simp
  right_inv Φ := by
    ext : 1
    exact CategoryTheory.Functor.ext (fun a ↦ (Φ.2 a).symm) fun a b f ↦ by simp

@[simp, grind =]
lemma piTwoIndexingEquivFunctor_apply {V : Type u₁} [Category.{v₁} V] {B : Type u₂}
    [Bicategory.{w, v₂} B] {e : V ≃ B} (Φ : PiTwoIndexing V B e) :
    piTwoIndexingEquivFunctor Φ = ⟨Φ.toFunctor, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
lemma piTwoIndexingEquivFunctor_symm_apply_map {V : Type u₁} [Category.{v₁} V] {B : Type u₂}
    [Bicategory.{w, v₂} B] {e : V ≃ B}
    (Φ : { Φ : V ⥤ CommMonCat.{w} // ∀ a, Φ.obj a = CommMonCat.of (PiTwo B (e a)) })
    {a b : V} (f : a ⟶ b) :
    (piTwoIndexingEquivFunctor.symm Φ).map f =
      (eqToHom (Φ.2 a).symm ≫ Φ.1.map f ≫ eqToHom (Φ.2 b)).hom :=
  rfl

/-- `PiTwoIndexing.toFunctor` is injective. -/
theorem PiTwoIndexing.toFunctor_injective {V : Type u₁} [Category.{v₁} V] {B : Type u₂}
    [Bicategory.{w, v₂} B] {e : V ≃ B} :
    Function.Injective (PiTwoIndexing.toFunctor (V := V) (B := B) (e := e)) :=
  fun _ _ h ↦ piTwoIndexingEquivFunctor.injective (Subtype.ext h)

/-- A `π₂`-opindexing on a decorated bicategory `(V, B)` with object bijection `e : V ≃ B` is a
`π₂`-indexing on `(Vᵒᵖ, B)` along `a ↦ e a.unop`. -/
abbrev PiTwoOpindexing (V : Type u₁) [Category.{v₁} V] (B : Type u₂) [Bicategory.{w, v₂} B]
    (e : V ≃ B) : Type (max u₁ v₁ w) :=
  PiTwoIndexing Vᵒᵖ B (Opposite.equivToOpposite.symm.trans e)

namespace PiTwoOpindexing

variable {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B] {e : V ≃ B}

/-- Contravariant action of a morphism `f : a ⟶ b` in `V` under a `PiTwoOpindexing`, returning
a monoid homomorphism `PiTwo B (e b) →* PiTwo B (e a)`. -/
def mapOp (Φ : PiTwoOpindexing V B e) {a b : V} (f : a ⟶ b) :
    PiTwo B (e b) →* PiTwo B (e a) :=
  Φ.map f.op

/-- Under a `PiTwoOpindexing`, the opposite of an identity morphism acts as the identity monoid
homomorphism. -/
theorem map_op_id (Φ : PiTwoOpindexing V B e) (a : V) :
    Φ.map (𝟙 a).op = MonoidHom.id (PiTwo B (e a)) := by
  rw [op_id, Φ.map_id]
  rfl

/-- Under a `PiTwoOpindexing`, morphism composition acts contravariantly. -/
theorem map_op_comp (Φ : PiTwoOpindexing V B e) {a b c : V} (f : a ⟶ b) (g : b ⟶ c) :
    Φ.map (f ≫ g).op = (Φ.map f.op).comp (Φ.map g.op) := by
  rw [op_comp, Φ.map_comp]

@[simp, grind =]
lemma mapOp_id (Φ : PiTwoOpindexing V B e) (a : V) :
    Φ.mapOp (𝟙 a) = MonoidHom.id (PiTwo B (e a)) :=
  MonoidHom.ext fun x ↦ DFunLike.congr_fun (Φ.map_op_id a) x

/-- Contravariant composition law for `PiTwoOpindexing.mapOp`. -/
theorem mapOp_comp (Φ : PiTwoOpindexing V B e) {a b c : V} (f : a ⟶ b) (g : b ⟶ c) :
    Φ.mapOp (f ≫ g) = (Φ.mapOp f).comp (Φ.mapOp g) :=
  MonoidHom.ext fun x ↦ DFunLike.congr_fun (Φ.map_op_comp f g) x

/-- Evaluating the underlying functor of a `PiTwoOpindexing` at `Opposite.op a` recovers
`CommMonCat.of (PiTwo B (e a))`. -/
theorem toFunctor_obj_op (Φ : PiTwoOpindexing V B e) (a : V) :
    Φ.toFunctor.obj (Opposite.op a) = CommMonCat.of (PiTwo B (e a)) :=
  rfl

/-- Construct a `PiTwoOpindexing` from a contravariant functor `Φ : Vᵒᵖ ⥤ CommMonCat.{w}`
equipped with multiplicative equivalences `(Φ.obj (Opposite.op a) : Type w) ≃* PiTwo B (e a)`
for every `a : V`. -/
def ofIsoFunctor (Φ : Vᵒᵖ ⥤ CommMonCat.{w})
    (iso : ∀ a : V, (Φ.obj (Opposite.op a) : Type w) ≃* PiTwo B (e a)) :
    PiTwoOpindexing V B e :=
  PiTwoIndexing.ofIsoFunctor Φ (fun a ↦ iso a.unop)

/-- Definitional characterization of `(PiTwoOpindexing.ofIsoFunctor Φ iso).map f`. -/
lemma ofIsoFunctor_map_def (Φ : Vᵒᵖ ⥤ CommMonCat.{w})
    (iso : ∀ a : V, (Φ.obj (Opposite.op a) : Type w) ≃* PiTwo B (e a))
    {a b : Vᵒᵖ} (f : a ⟶ b) :
    (ofIsoFunctor Φ iso).map f =
      (iso b.unop).toMonoidHom.comp ((Φ.map f).hom.comp (iso a.unop).symm.toMonoidHom) :=
  rfl

/-- Pointwise evaluation of `(PiTwoOpindexing.ofIsoFunctor Φ iso).map f`. -/
lemma ofIsoFunctor_map_apply (Φ : Vᵒᵖ ⥤ CommMonCat.{w})
    (iso : ∀ a : V, (Φ.obj (Opposite.op a) : Type w) ≃* PiTwo B (e a))
    {a b : Vᵒᵖ} (f : a ⟶ b) (x : PiTwo B (e a.unop)) :
    (ofIsoFunctor Φ iso).map f x = iso b.unop (Φ.map f ((iso a.unop).symm x)) :=
  rfl

@[simp, grind =]
lemma ofIsoFunctor_mapOp_apply (Φ : Vᵒᵖ ⥤ CommMonCat.{w})
    (iso : ∀ a : V, (Φ.obj (Opposite.op a) : Type w) ≃* PiTwo B (e a))
    {a b : V} (f : a ⟶ b) (x : PiTwo B (e b)) :
    (ofIsoFunctor Φ iso).mapOp f x = iso a (Φ.map f.op ((iso b).symm x)) :=
  rfl

/-- Equivalence identifying `PiTwoOpindexing V B e` with contravariant functors
`Vᵒᵖ ⥤ CommMonCat.{w}` sending `Opposite.op a` to `CommMonCat.of (PiTwo B (e a))`. -/
def equivFunctor :
    PiTwoOpindexing V B e ≃
      { Φ : Vᵒᵖ ⥤ CommMonCat.{w} //
        ∀ a : V, Φ.obj (Opposite.op a) = CommMonCat.of (PiTwo B (e a)) } :=
  piTwoIndexingEquivFunctor.trans
    { toFun := fun ⟨Φ, h⟩ ↦ ⟨Φ, fun a ↦ h (Opposite.op a)⟩
      invFun := fun ⟨Φ, h⟩ ↦ ⟨Φ, fun a ↦ h a.unop⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

@[simp, grind =]
lemma equivFunctor_apply (Φ : PiTwoOpindexing V B e) :
    equivFunctor Φ = ⟨Φ.toFunctor, fun _ ↦ rfl⟩ :=
  rfl

@[simp, grind =]
lemma equivFunctor_symm_apply_map
    (Φ : { Φ : Vᵒᵖ ⥤ CommMonCat.{w} //
      ∀ a : V, Φ.obj (Opposite.op a) = CommMonCat.of (PiTwo B (e a)) })
    {a b : Vᵒᵖ} (f : a ⟶ b) :
    (equivFunctor.symm Φ).map f =
      (eqToHom (Φ.2 a.unop).symm ≫ Φ.1.map f ≫ eqToHom (Φ.2 b.unop)).hom :=
  rfl

end PiTwoOpindexing

end PiTwoIndexing

end Papers.arxiv_2310_18673
