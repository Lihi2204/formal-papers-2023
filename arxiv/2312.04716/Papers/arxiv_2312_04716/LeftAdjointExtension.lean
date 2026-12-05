module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo J. Dubuc, "From Yoneda to Topoi
   morphisms", arXiv:2312.04716 (v1), https://arxiv.org/abs/2312.04716v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Papers.arxiv_2312_04716.CocontinuousExtension
public import Papers.arxiv_2312_04716.ToposPrelims

import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Yoneda IV–V: Left Adjoint Extensions, Flatness, and Topos Morphisms

Formalization of Sections 6–7, the Section 8
observation `TOP[X, Y] = ELA[Y, X]ᵒᵖ`, and Section 9 equation `\label{prepreyoneda6}` of
Eduardo J. Dubuc, *From Yoneda to Topoi morphisms*, `arXiv:2312.04716v1`:

1. **The category `LA[X, Y]` (Definition 6.1)**: `LeftAdjointFunctor X Y`,
   its category structure `LeftAdjointFunctor.instCategory` with morphisms given by natural
   transformations between left adjoints, and conjugation `LeftAdjointFunctor.homEquivRight`
   correspondence with contravariant natural transformations between right adjoints.
2. **Right adjoint `h_p` for the cocontinuous extension (Definition 6.2)**:
   for `p : C ⥤ Z`, the functor `hp p : Z ⥤ (Cᵒᵖ ⥤ Type u)` sending `z ↦ [p(-), z]` and the
   adjunction `cocontExtAdj p : cocontExt p ⊣ hp p`.
3. **Yoneda IV (Lemma 6.3)**: the equivalence of categories
   `yonedaIV : (C ⥤ Z) ≌ LeftAdjointFunctor (Cᵒᵖ ⥤ Type u) Z` between functors `C ⥤ Z` and left
   adjoint functors `(Cᵒᵖ ⥤ Type u) ⥤ Z` when `Z` has `u`-small colimits.
4. **Flatness and Yoneda V (Section 7, Lemma 7.1)**: flat functors
   `IsFlatFunctor` / `FlatFunctor C Z`, exact left adjoints `IsExactLeftAdjoint` /
   `ExactLeftAdjoint X Y`, invariance of flatness under natural isomorphism
   `isFlatFunctor_of_natIso`, and the restricted equivalence
   `yonedaV : FlatFunctor C Z ≌ ExactLeftAdjoint (Cᵒᵖ ⥤ Type u) Z`.
5. **Topos morphisms and `TOP[X, Y] = ELA[Y, X]ᵒᵖ` (Section 8 Observation & Eq.
   `\label{prepreyoneda6}`)**: the explicit category isomorphism
   `toposMorphismEquivELAOpp : ToposMorphism X Y ≌ (ExactLeftAdjoint Y X)ᵒᵖ` and the resulting
   equivalence `yonedaV_topos : (FlatFunctor C Z)ᵒᵖ ≌ ToposMorphism Z (Cᵒᵖ ⥤ Type u)`.

## Main declarations

* `Papers.arxiv_2312_04716.LeftAdjointFunctor`,
  `Papers.arxiv_2312_04716.LeftAdjointFunctor.instCategory`,
  `Papers.arxiv_2312_04716.LeftAdjointFunctor.hom_ext`,
  `Papers.arxiv_2312_04716.LeftAdjointFunctor.homEquivRight`.
* `Papers.arxiv_2312_04716.hp`,
  `Papers.arxiv_2312_04716.cocontExtAdj`.
* `Papers.arxiv_2312_04716.laExtFunctor`,
  `Papers.arxiv_2312_04716.laYonedaPrecomp`,
  `Papers.arxiv_2312_04716.yonedaIV`.
* `Papers.arxiv_2312_04716.IsFlatFunctor`,
  `Papers.arxiv_2312_04716.FlatFunctor`,
  `Papers.arxiv_2312_04716.IsExactLeftAdjoint`,
  `Papers.arxiv_2312_04716.ExactLeftAdjoint`,
  `Papers.arxiv_2312_04716.isFlatFunctor_of_natIso`,
  `Papers.arxiv_2312_04716.elaExtFunctor`,
  `Papers.arxiv_2312_04716.elaYonedaPrecomp`,
  `Papers.arxiv_2312_04716.yonedaV`.
* `Papers.arxiv_2312_04716.toposMorphismToELAOpp`,
  `Papers.arxiv_2312_04716.elaOppToToposMorphism`,
  `Papers.arxiv_2312_04716.toposMorphismEquivELAOpp`,
  `Papers.arxiv_2312_04716.flatToToposMorphism`,
  `Papers.arxiv_2312_04716.toposMorphismYonedaPrecomp`,
  `Papers.arxiv_2312_04716.yonedaV_topos`.

## Source correspondence

* `main.tex` (`arXiv:2312.04716v1`):
  - Section `\ref{sec_yoneda4}`, Definition `\label{leftadjoint}`: `LeftAdjointFunctor`,
    `LeftAdjointFunctor.instCategory`, `LeftAdjointFunctor.homEquivRight`.
  - Section `\ref{sec_yoneda4}`, Definition `\label{def_hp}` and adjunction `\widetilde{p} ⊣ h_p`:
    `hp`, `cocontExtAdj`.
  - Section `\ref{sec_yoneda4}`, Lemma `\label{yoneda4}` (Yoneda IV): `laExtFunctor`,
    `laYonedaPrecomp`, `yonedaIV`.
  - Section `\ref{sec_yoneda5}`, Lemma `\label{yoneda5}` (Yoneda V): `IsFlatFunctor`,
    `FlatFunctor`, `IsExactLeftAdjoint`, `ExactLeftAdjoint`, `elaExtFunctor`, `elaYonedaPrecomp`,
    `yonedaV`.
  - Section `\ref{top_prelim}`, Observation (`TOP[X, Y] = ELA[Y, X]ᵒᵖ`): `toposMorphismToELAOpp`,
    `elaOppToToposMorphism`, `toposMorphismEquivELAOpp`.
  - Section `\ref{sec_yoneda6}`, Equation `\label{prepreyoneda6}`: `flatToToposMorphism`,
    `toposMorphismYonedaPrecomp`, `yonedaV_topos`.

## Formalization Notes

None.
-/

public section

universe u v u' u₁ u₂ v₁ v₂

namespace Papers.arxiv_2312_04716

open CategoryTheory CategoryTheory.Limits Opposite

/-! ## 1. The category `LA[X, Y]` of left adjoint functors -/

section LeftAdjointCategory

/-- **Definition 6.1.** An object of `LA[X, Y]` is a triple
`(left, right, adj)` consisting of functors `left : X ⥤ Y`, `right : Y ⥤ X`, and an adjunction
`adj : left ⊣ right`. -/
structure LeftAdjointFunctor (X : Type u₁) [Category.{v₁} X] (Y : Type u₂) [Category.{v₂} Y] where
  /-- The left adjoint functor `u^* : X ⥤ Y`. -/
  left : X ⥤ Y
  /-- The right adjoint functor `u_* : Y ⥤ X`. -/
  right : Y ⥤ X
  /-- The adjunction `u^* ⊣ u_*`. -/
  adj : left ⊣ right

namespace LeftAdjointFunctor

/-- The category `LA[X, Y]` of left adjoint functors from `X` to `Y`, where a morphism `u ⟶ v` is
a natural transformation `u.left ⟶ v.left` and composition is vertical composition. -/
instance instCategory (X : Type u₁) [Category.{v₁} X] (Y : Type u₂) [Category.{v₂} Y] :
    Category (LeftAdjointFunctor X Y) where
  Hom u v := u.left ⟶ v.left
  id u := 𝟙 u.left
  comp α β := α ≫ β

/-- Extensionality for morphisms in `LeftAdjointFunctor X Y`. -/
@[ext]
lemma hom_ext {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    {u v : LeftAdjointFunctor X Y} {α β : u ⟶ v} (h : ∀ x : X, α.app x = β.app x) :
    α = β :=
  NatTrans.ext (funext h)

/-- Construct an isomorphism in `LeftAdjointFunctor X Y` from a natural isomorphism between the
underlying left adjoint functors. -/
def isoMk {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    {u v : LeftAdjointFunctor X Y} (e : u.left ≅ v.left) : u ≅ v where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- Forward component of `LeftAdjointFunctor.isoMk`. -/
@[simp]
lemma isoMk_hom {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    {u v : LeftAdjointFunctor X Y} (e : u.left ≅ v.left) :
    (isoMk e).hom = e.hom := by
  rfl

/-- Inverse component of `LeftAdjointFunctor.isoMk`. -/
@[simp]
lemma isoMk_inv {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    {u v : LeftAdjointFunctor X Y} (e : u.left ≅ v.left) :
    (isoMk e).inv = e.inv := by
  rfl

/-- Via conjugation of adjunctions, morphisms `u ⟶ v` in `LeftAdjointFunctor X Y` correspond
bijectively and contravariantly to natural transformations `v.right ⟶ u.right`. -/
def homEquivRight {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    (u v : LeftAdjointFunctor X Y) :
    (u ⟶ v) ≃ (v.right ⟶ u.right) :=
  conjugateEquiv v.adj u.adj

/-- Definitional characterization of `LeftAdjointFunctor.homEquivRight`. -/
lemma homEquivRight_def {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    (u v : LeftAdjointFunctor X Y) :
    homEquivRight u v = conjugateEquiv v.adj u.adj := by
  rfl

/-- Conjugation sends the identity morphism in `LeftAdjointFunctor X Y` to `𝟙 u.right`. -/
@[simp]
lemma homEquivRight_id {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    (u : LeftAdjointFunctor X Y) :
    homEquivRight u u (𝟙 u) = 𝟙 u.right :=
  conjugateEquiv_id u.adj

/-- Conjugation is contravariant with respect to composition in `LeftAdjointFunctor X Y`. -/
lemma homEquivRight_comp {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    {u v w : LeftAdjointFunctor X Y} (α : u ⟶ v) (β : v ⟶ w) :
    homEquivRight u w (α ≫ β) = homEquivRight v w β ≫ homEquivRight u v α :=
  (conjugateEquiv_comp w.adj v.adj u.adj β α).symm

/-- Every object of `LeftAdjointFunctor X Y` has a cocontinuous left adjoint component. -/
theorem preservesColimits_left {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    (u : LeftAdjointFunctor X Y) :
    PreservesColimitsOfSize.{u, v} u.left :=
  u.adj.leftAdjoint_preservesColimits

end LeftAdjointFunctor

end LeftAdjointCategory

/-! ## 2. The right adjoint `h_p` and the adjunction `cocontExt p ⊣ hp p` -/

section RightAdjointHp

variable {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{u} Z]

/-- **Definition 6.2.** For a functor `p : C ⥤ Z`, the functor
`hp p : Z ⥤ (Cᵒᵖ ⥤ Type u)` sends `z : Z` to the presheaf `X ↦ (p.obj X.unop ⟶ z)`
(`unopFunctor (pZ p z)`) and `g : z₁ ⟶ z₂` to post-composition `pZMap p g`. -/
@[expose]
def hp (p : C ⥤ Z) : Z ⥤ (Cᵒᵖ ⥤ Type u) where
  obj z := unopFunctor (pZ p z)
  map g := pZMap p g
  map_id z := pZMap_id p z
  map_comp g h := pZMap_comp p g h

/-- Object action of `hp p` in terms of `unopFunctor (pZ p z)`. -/
lemma hp_obj (p : C ⥤ Z) (z : Z) :
    (hp p).obj z = unopFunctor (pZ p z) := by
  rfl

/-- Morphism action of `hp p`. -/
@[simp]
lemma hp_map (p : C ⥤ Z) {z₁ z₂ : Z} (g : z₁ ⟶ z₂) :
    (hp p).map g = pZMap p g := by
  rfl

/-- Evaluation of `(hp p).obj z` on `X : Cᵒᵖ`. -/
@[simp]
lemma hp_obj_obj (p : C ⥤ Z) (z : Z) (X : Cᵒᵖ) :
    ((hp p).obj z).obj X = (p.obj X.unop ⟶ z) := by
  rfl

/-- Functorial action of `(hp p).obj z` on morphisms `f : X ⟶ Y` in `Cᵒᵖ`, applied to
`g : p.obj X.unop ⟶ z`. -/
@[simp]
lemma hp_obj_map (p : C ⥤ Z) (z : Z) {X Y : Cᵒᵖ} (f : X ⟶ Y) (g : p.obj X.unop ⟶ z) :
    ((hp p).obj z).map f g = p.map f.unop ≫ g := by
  rfl

/-- **Adjunction `cocontExt p ⊣ hp p` (Section 6).** When `Z` has `u`-small colimits, the
cocontinuous extension `cocontExt p : (Cᵒᵖ ⥤ Type u) ⥤ Z` is left adjoint to `hp p`. -/
noncomputable def cocontExtAdj [HasColimitsOfSize.{u, u} Z] (p : C ⥤ Z) :
    cocontExt p ⊣ hp p :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun H z => cocontExtHomEquiv p H z
      homEquiv_naturality_left_symm := fun {H₁ H₂ z} α θ => by
        let θ' : H₂ ⟶ unopFunctor (pZ p z) := θ
        apply (cocontExtHomEquiv p H₁ z).injective
        change (cocontExtHomEquiv p H₁ z) ((cocontExtHomEquiv p H₁ z).symm (α ≫ θ')) =
          (cocontExtHomEquiv p H₁ z) ((cocontExt p).map α ≫ (cocontExtHomEquiv p H₂ z).symm θ')
        rw [Equiv.apply_symm_apply, cocontExtHomEquiv_naturality_left, Equiv.apply_symm_apply]
      homEquiv_naturality_right := fun {H z₁ z₂} g f =>
        cocontExtHomEquiv_naturality_right p H f g }

/-- The hom-set bijection of `cocontExtAdj p` agrees with `cocontExtHomEquiv p` on components. -/
@[simp]
lemma cocontExtAdj_homEquiv_apply_app_apply [HasColimitsOfSize.{u, u} Z] (p : C ⥤ Z)
    (H : Cᵒᵖ ⥤ Type u) (z : Z) (g : (cocontExt p).obj H ⟶ z) (X : Cᵒᵖ) (x : H.obj X) :
    (((cocontExtAdj p).homEquiv H z g).app X) x =
      cocontExt_ι p H (op (H.elementsMk X x)) ≫ g := by
  simp only [cocontExtAdj, Adjunction.mkOfHomEquiv_homEquiv]
  exact cocontExtHomEquiv_apply_app_apply p H z g X x

end RightAdjointHp

/-! ## 3. Lemma 6.3 (Yoneda IV) -/

section YonedaIV

/-- Precomposition with `yoneda` as a functor
`LeftAdjointFunctor (Cᵒᵖ ⥤ Type u) Z ⥤ (C ⥤ Z)`. -/
@[expose]
def laYonedaPrecomp {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z] :
    LeftAdjointFunctor (Cᵒᵖ ⥤ Type u) Z ⥤ (C ⥤ Z) where
  obj u := yoneda ⋙ u.left
  map α := Functor.whiskerLeft yoneda α

/-- Object action of `laYonedaPrecomp`. -/
@[simp]
lemma laYonedaPrecomp_obj {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z]
    (u : LeftAdjointFunctor (Cᵒᵖ ⥤ Type u) Z) :
    laYonedaPrecomp.obj u = yoneda ⋙ u.left := by
  rfl

/-- Morphism action of `laYonedaPrecomp`. -/
@[simp]
lemma laYonedaPrecomp_map {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z]
    {u v : LeftAdjointFunctor (Cᵒᵖ ⥤ Type u) Z} (α : u ⟶ v) :
    laYonedaPrecomp.map α = Functor.whiskerLeft yoneda α := by
  rfl

section YonedaIVCocomplete

variable {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{u} Z]
  [HasColimitsOfSize.{u, u} Z]

/-- The cocontinuous extension functor `(C ⥤ Z) ⥤ LeftAdjointFunctor (Cᵒᵖ ⥤ Type u) Z` sending
`p` to `(cocontExt p, hp p, cocontExtAdj p)` and `α` to `cocontExtMap α`. -/
@[expose]
noncomputable def laExtFunctor : (C ⥤ Z) ⥤ LeftAdjointFunctor (Cᵒᵖ ⥤ Type u) Z where
  obj p := ⟨cocontExt p, hp p, cocontExtAdj p⟩
  map α := cocontExtMap α
  map_id p := congrArg (fun f => f.hom) (cocontExtFunctor.map_id p)
  map_comp α β := congrArg (fun f => f.hom) (cocontExtFunctor.map_comp α β)

/-- The left adjoint component of `laExtFunctor.obj p` is `cocontExt p`. -/
@[simp]
lemma laExtFunctor_obj_left (p : C ⥤ Z) :
    (laExtFunctor.obj p).left = cocontExt p := by
  rfl

/-- The right adjoint component of `laExtFunctor.obj p` is `hp p`. -/
@[simp]
lemma laExtFunctor_obj_right (p : C ⥤ Z) :
    (laExtFunctor.obj p).right = hp p := by
  rfl

/-- The adjunction component of `laExtFunctor.obj p` is `cocontExtAdj p`. -/
@[simp]
lemma laExtFunctor_obj_adj (p : C ⥤ Z) :
    (laExtFunctor.obj p).adj = cocontExtAdj p := by
  rfl

/-- Morphism action of `laExtFunctor`. -/
@[simp]
lemma laExtFunctor_map {p q : C ⥤ Z} (α : p ⟶ q) :
    laExtFunctor.map α = cocontExtMap α := by
  rfl

private def laToCont (u : LeftAdjointFunctor (Cᵒᵖ ⥤ Type u) Z) : ContFunctor C Z :=
  ⟨u.left, u.adj.leftAdjoint_preservesColimits⟩

/-- **Lemma 6.3 (Yoneda IV).** When `Z` has `u`-small colimits, the cocontinuous
extension `laExtFunctor` and Yoneda precomposition `laYonedaPrecomp` form an equivalence of
categories `(C ⥤ Z) ≌ LeftAdjointFunctor (Cᵒᵖ ⥤ Type u) Z`. -/
noncomputable def yonedaIV : (C ⥤ Z) ≌ LeftAdjointFunctor (Cᵒᵖ ⥤ Type u) Z where
  functor := laExtFunctor
  inverse := laYonedaPrecomp
  unitIso := NatIso.ofComponents cocontExtCompYonedaIso
    (fun α => cocontExtCompYonedaIso_naturality α)
  counitIso := NatIso.ofComponents
    (fun u => LeftAdjointFunctor.isoMk
      ((ObjectProperty.ι _).mapIso (yonedaIII.counitIso.app (laToCont u))))
    (fun {u v} β =>
      congrArg (fun f => f.hom)
        (yonedaIII.counitIso.hom.naturality (X := laToCont u) (Y := laToCont v)
          (ObjectProperty.homMk β)))
  functor_unitIso_comp p :=
    congrArg (fun f => f.hom) (yonedaIII.functor_unitIso_comp p)

/-- The forward functor of `yonedaIV` is `laExtFunctor`. -/
@[simp]
lemma yonedaIV_functor :
    (yonedaIV (C := C) (Z := Z)).functor = laExtFunctor := by
  rfl

/-- The inverse functor of `yonedaIV` is `laYonedaPrecomp`. -/
@[simp]
lemma yonedaIV_inverse :
    (yonedaIV (C := C) (Z := Z)).inverse = laYonedaPrecomp := by
  rfl

/-- The unit isomorphism of `yonedaIV` agrees componentwise with `cocontExtCompYonedaIso`. -/
lemma yonedaIV_unitIso_hom_app_app (p : C ⥤ Z) (X : C) :
    ((yonedaIV (C := C) (Z := Z)).unitIso.hom.app p).app X =
      (cocontExtCompYonedaIso p).hom.app X ≫
        eqToHom (by simp [yonedaIV_functor, yonedaIV_inverse]) := by
  change (cocontExtCompYonedaIso p).hom.app X =
    (cocontExtCompYonedaIso p).hom.app X ≫ 𝟙 _
  exact (Category.comp_id _).symm

end YonedaIVCocomplete

end YonedaIV

/-! ## 4. Flatness and Lemma 7.1 (Yoneda V) -/

section YonedaV

/-- **Section 7 (Flatness).** A functor `p : C ⥤ Z` into a cocomplete category is flat if its
cocontinuous extension `cocontExt p : (Cᵒᵖ ⥤ Type u) ⥤ Z` preserves finite limits. -/
@[expose]
def IsFlatFunctor {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z]
    [HasColimitsOfSize.{u, u} Z] (p : C ⥤ Z) : Prop :=
  PreservesFiniteLimits (cocontExt p)

/-- Characterization of `IsFlatFunctor`. -/
@[simp]
lemma isFlatFunctor_iff {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z]
    [HasColimitsOfSize.{u, u} Z] (p : C ⥤ Z) :
    IsFlatFunctor p ↔ PreservesFiniteLimits (cocontExt p) :=
  Iff.rfl

/-- The full subcategory `Flat[C, Z]` of `C ⥤ Z` consisting of flat functors. -/
abbrev FlatFunctor (C : Type u) [SmallCategory C] (Z : Type u') [Category.{v} Z]
    [HasColimitsOfSize.{u, u} Z] :=
  ObjectProperty.FullSubcategory (IsFlatFunctor (C := C) (Z := Z))

/-- The cocontinuous extension of any object of `FlatFunctor C Z` preserves finite limits. -/
instance instPreservesFiniteLimitsCocontExtFlatObj {C : Type u} [SmallCategory C] {Z : Type u'}
    [Category.{v} Z] [HasColimitsOfSize.{u, u} Z] (p : FlatFunctor C Z) :
    PreservesFiniteLimits (cocontExt p.obj) :=
  p.property

/-- **Section 7 (Exact left adjoints).** An object `u` of `LA[X, Y]` is an exact left adjoint if
its left adjoint component `u.left` preserves finite limits. -/
@[expose]
def IsExactLeftAdjoint {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    (u : LeftAdjointFunctor X Y) : Prop :=
  PreservesFiniteLimits u.left

/-- Characterization of `IsExactLeftAdjoint`. -/
@[simp]
lemma isExactLeftAdjoint_iff {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    (u : LeftAdjointFunctor X Y) :
    IsExactLeftAdjoint u ↔ PreservesFiniteLimits u.left :=
  Iff.rfl

/-- The full subcategory `ELA[X, Y]` of `LA[X, Y]` consisting of exact left adjoint functors. -/
abbrev ExactLeftAdjoint (X : Type u₁) [Category.{v₁} X] (Y : Type u₂) [Category.{v₂} Y] :=
  ObjectProperty.FullSubcategory (IsExactLeftAdjoint (X := X) (Y := Y))

/-- The left adjoint component of any object of `ExactLeftAdjoint X Y` preserves finite limits. -/
instance instPreservesFiniteLimitsExactLeftAdjointObj {X : Type u₁} [Category.{v₁} X]
    {Y : Type u₂} [Category.{v₂} Y] (u : ExactLeftAdjoint X Y) :
    PreservesFiniteLimits u.obj.left :=
  u.property

/-- Flatness is invariant under natural isomorphism `p ≅ q`. -/
lemma isFlatFunctor_of_natIso {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z]
    [HasColimitsOfSize.{u, u} Z] {p q : C ⥤ Z} (e : p ≅ q) (hp : IsFlatFunctor p) :
    IsFlatFunctor q := by
  have : PreservesFiniteLimits (cocontExt p) := hp
  let iso : cocontExt p ≅ cocontExt q :=
    (ObjectProperty.ι _).mapIso (cocontExtFunctor.mapIso e)
  exact Limits.preservesFiniteLimits_of_natIso iso

/-- Precomposition with `yoneda` restricts to a functor
`ExactLeftAdjoint (Cᵒᵖ ⥤ Type u) Z ⥤ FlatFunctor C Z`. -/
@[expose]
noncomputable def elaYonedaPrecomp {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z]
    [HasColimitsOfSize.{u, u} Z] :
    ExactLeftAdjoint (Cᵒᵖ ⥤ Type u) Z ⥤ FlatFunctor C Z where
  obj u :=
    ⟨laYonedaPrecomp.obj u.obj, by
      have : PreservesFiniteLimits u.obj.left := u.property
      let uCont : ContFunctor C Z := ⟨u.obj.left, u.obj.adj.leftAdjoint_preservesColimits⟩
      let iso : u.obj.left ≅ cocontExt (yoneda ⋙ u.obj.left) :=
        (ObjectProperty.ι _).mapIso (yonedaIII.counitIso.app uCont).symm
      exact Limits.preservesFiniteLimits_of_natIso iso⟩
  map α := ObjectProperty.homMk (laYonedaPrecomp.map α.hom)

/-- Underlying functor of `elaYonedaPrecomp.obj u`. -/
@[simp]
lemma elaYonedaPrecomp_obj_obj {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z]
    [HasColimitsOfSize.{u, u} Z] (u : ExactLeftAdjoint (Cᵒᵖ ⥤ Type u) Z) :
    (elaYonedaPrecomp.obj u).obj = yoneda ⋙ u.obj.left := by
  rfl

/-- Underlying natural transformation of `elaYonedaPrecomp.map α`. -/
@[simp]
lemma elaYonedaPrecomp_map_hom {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{v} Z]
    [HasColimitsOfSize.{u, u} Z] {u v : ExactLeftAdjoint (Cᵒᵖ ⥤ Type u) Z} (α : u ⟶ v) :
    (elaYonedaPrecomp.map α).hom = Functor.whiskerLeft yoneda α.hom := by
  rfl

section YonedaVSameUniverse

variable {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{u} Z]
  [HasColimitsOfSize.{u, u} Z]

/-- The cocontinuous extension functor restricts to a functor
`FlatFunctor C Z ⥤ ExactLeftAdjoint (Cᵒᵖ ⥤ Type u) Z`. -/
@[expose]
noncomputable def elaExtFunctor :
    FlatFunctor C Z ⥤ ExactLeftAdjoint (Cᵒᵖ ⥤ Type u) Z where
  obj p := ⟨laExtFunctor.obj p.obj, p.property⟩
  map α := ObjectProperty.homMk (laExtFunctor.map α.hom)
  map_id p := by
    apply ObjectProperty.hom_ext
    exact laExtFunctor.map_id p.obj
  map_comp α β := by
    apply ObjectProperty.hom_ext
    exact laExtFunctor.map_comp α.hom β.hom

/-- Underlying `LeftAdjointFunctor` of `elaExtFunctor.obj p`. -/
@[simp]
lemma elaExtFunctor_obj_obj (p : FlatFunctor C Z) :
    (elaExtFunctor.obj p).obj = laExtFunctor.obj p.obj := by
  rfl

/-- Underlying morphism of `elaExtFunctor.map α`. -/
@[simp]
lemma elaExtFunctor_map_hom {p q : FlatFunctor C Z} (α : p ⟶ q) :
    (elaExtFunctor.map α).hom = cocontExtMap α.hom := by
  rfl

/-- **Lemma 7.1 (Yoneda V).** Restricting Yoneda IV to the full subcategories of
flat functors and exact left adjoints yields an equivalence of categories
`FlatFunctor C Z ≌ ExactLeftAdjoint (Cᵒᵖ ⥤ Type u) Z`. -/
noncomputable def yonedaV : FlatFunctor C Z ≌ ExactLeftAdjoint (Cᵒᵖ ⥤ Type u) Z where
  functor := elaExtFunctor
  inverse := elaYonedaPrecomp
  unitIso := NatIso.ofComponents
    (fun p => ObjectProperty.isoMk _ (yonedaIV.unitIso.app p.obj))
    (fun α => by
      apply ObjectProperty.hom_ext
      exact yonedaIV.unitIso.hom.naturality α.hom)
  counitIso := NatIso.ofComponents
    (fun u => ObjectProperty.isoMk _ (yonedaIV.counitIso.app u.obj))
    (fun α => by
      apply ObjectProperty.hom_ext
      exact yonedaIV.counitIso.hom.naturality α.hom)
  functor_unitIso_comp p := by
    apply ObjectProperty.hom_ext
    exact yonedaIV.functor_unitIso_comp p.obj

/-- The forward functor of `yonedaV` is `elaExtFunctor`. -/
@[simp]
lemma yonedaV_functor :
    (yonedaV (C := C) (Z := Z)).functor = elaExtFunctor := by
  rfl

/-- The inverse functor of `yonedaV` is `elaYonedaPrecomp`. -/
@[simp]
lemma yonedaV_inverse :
    (yonedaV (C := C) (Z := Z)).inverse = elaYonedaPrecomp := by
  rfl

end YonedaVSameUniverse

end YonedaV

/-! ## 5. Section 8 observation `TOP[X, Y] = ELA[Y, X]ᵒᵖ` and Eq.  -/

section ToposELAOpp

variable {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]

/-- **Section 8 Observation (forward functor).** Sends a topos morphism `u : ToposMorphism X Y` to
the exact left adjoint `(u^*, u_*, adj)` in `(ExactLeftAdjoint Y X)ᵒᵖ`, and acts on morphisms via
adjunction conjugation `ToposMorphism.homEquivInvImage`. -/
@[expose]
def toposMorphismToELAOpp : ToposMorphism X Y ⥤ (ExactLeftAdjoint Y X)ᵒᵖ where
  obj u := op ⟨⟨u.invImage, u.dirImage, u.adj⟩, u.exact⟩
  map {u v} α := Quiver.Hom.op (ObjectProperty.homMk (ToposMorphism.homEquivInvImage u v α))
  map_id u := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    exact ToposMorphism.homEquivInvImage_id u
  map_comp α β := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    exact ToposMorphism.homEquivInvImage_comp α β

/-- Object action of `toposMorphismToELAOpp`. -/
@[simp]
lemma toposMorphismToELAOpp_obj (u : ToposMorphism X Y) :
    toposMorphismToELAOpp.obj u = op ⟨⟨u.invImage, u.dirImage, u.adj⟩, u.exact⟩ := by
  rfl

/-- Morphism action of `toposMorphismToELAOpp`. -/
@[simp]
lemma toposMorphismToELAOpp_map {u v : ToposMorphism X Y} (α : u ⟶ v) :
    toposMorphismToELAOpp.map α =
      Quiver.Hom.op (ObjectProperty.homMk (ToposMorphism.homEquivInvImage u v α)) := by
  rfl

/-- **Section 8 Observation (inverse functor).** Sends an object of `(ExactLeftAdjoint Y X)ᵒᵖ` to
the corresponding `ToposMorphism X Y`, acting on morphisms via `LeftAdjointFunctor.homEquivRight`.
-/
@[expose]
def elaOppToToposMorphism : (ExactLeftAdjoint Y X)ᵒᵖ ⥤ ToposMorphism X Y where
  obj u := ⟨u.unop.obj.left, u.unop.obj.right, u.unop.obj.adj, u.unop.property⟩
  map {u v} α := LeftAdjointFunctor.homEquivRight v.unop.obj u.unop.obj α.unop.hom
  map_id u := LeftAdjointFunctor.homEquivRight_id u.unop.obj
  map_comp α β :=
    LeftAdjointFunctor.homEquivRight_comp β.unop.hom α.unop.hom

/-- Object action of `elaOppToToposMorphism`. -/
@[simp]
lemma elaOppToToposMorphism_obj (u : (ExactLeftAdjoint Y X)ᵒᵖ) :
    elaOppToToposMorphism.obj u =
      ⟨u.unop.obj.left, u.unop.obj.right, u.unop.obj.adj, u.unop.property⟩ := by
  rfl

/-- Morphism action of `elaOppToToposMorphism`. -/
@[simp]
lemma elaOppToToposMorphism_map {u v : (ExactLeftAdjoint Y X)ᵒᵖ} (α : u ⟶ v) :
    elaOppToToposMorphism.map α =
      LeftAdjointFunctor.homEquivRight v.unop.obj u.unop.obj α.unop.hom := by
  rfl

/-- **Section 8 Observation (`TOP[X, Y] = ELA[Y, X]ᵒᵖ`).** Explicit isomorphism of categories
between `ToposMorphism X Y` and `(ExactLeftAdjoint Y X)ᵒᵖ`, with `Iso.refl` on objects. -/
def toposMorphismEquivELAOpp : ToposMorphism X Y ≌ (ExactLeftAdjoint Y X)ᵒᵖ where
  functor := toposMorphismToELAOpp
  inverse := elaOppToToposMorphism
  unitIso := NatIso.ofComponents (fun u => Iso.refl u) fun {u v} α => by
    dsimp [toposMorphismToELAOpp, elaOppToToposMorphism]
    rw [LeftAdjointFunctor.homEquivRight_def, ToposMorphism.homEquivInvImage_def,
      Category.comp_id, Category.id_comp]
    exact (Equiv.apply_symm_apply (conjugateEquiv u.adj v.adj) α).symm
  counitIso := NatIso.ofComponents (fun u => Iso.refl u) fun {u v} α => by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    dsimp [toposMorphismToELAOpp, elaOppToToposMorphism]
    rw [LeftAdjointFunctor.homEquivRight_def, ToposMorphism.homEquivInvImage_def,
      Category.comp_id, Category.id_comp]
    exact Equiv.symm_apply_apply (conjugateEquiv u.unop.obj.adj v.unop.obj.adj) α.unop.hom
  functor_unitIso_comp u := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    change 𝟙 _ ≫ ToposMorphism.homEquivInvImage u u (𝟙 u) = 𝟙 _
    rw [Category.id_comp]
    exact ToposMorphism.homEquivInvImage_id u

/-- The forward functor of `toposMorphismEquivELAOpp` is `toposMorphismToELAOpp`. -/
@[simp]
lemma toposMorphismEquivELAOpp_functor :
    (toposMorphismEquivELAOpp (X := X) (Y := Y)).functor = toposMorphismToELAOpp := by
  rfl

/-- The inverse functor of `toposMorphismEquivELAOpp` is `elaOppToToposMorphism`. -/
@[simp]
lemma toposMorphismEquivELAOpp_inverse :
    (toposMorphismEquivELAOpp (X := X) (Y := Y)).inverse = elaOppToToposMorphism := by
  rfl

end ToposELAOpp

section YonedaVTopos

variable {C : Type u} [SmallCategory C] {Z : Type u'} [Category.{u} Z]
  [HasColimitsOfSize.{u, u} Z]

/-- **Section 9, Eq.  (forward functor).** Sends `op p` in
`(FlatFunctor C Z)ᵒᵖ` to the geometric morphism `(cocontExt p, hp p, cocontExtAdj p, p.property)`
in `ToposMorphism Z (Cᵒᵖ ⥤ Type u)`. -/
@[expose]
noncomputable def flatToToposMorphism :
    (FlatFunctor C Z)ᵒᵖ ⥤ ToposMorphism Z (Cᵒᵖ ⥤ Type u) :=
  elaExtFunctor.op ⋙ elaOppToToposMorphism

/-- Inverse image functor of `flatToToposMorphism.obj p`. -/
@[simp]
lemma flatToToposMorphism_obj_invImage (p : (FlatFunctor C Z)ᵒᵖ) :
    (flatToToposMorphism.obj p).invImage = cocontExt p.unop.obj := by
  rfl

/-- Direct image functor of `flatToToposMorphism.obj p`. -/
@[simp]
lemma flatToToposMorphism_obj_dirImage (p : (FlatFunctor C Z)ᵒᵖ) :
    (flatToToposMorphism.obj p).dirImage = hp p.unop.obj := by
  rfl

/-- Adjunction of `flatToToposMorphism.obj p`. -/
@[simp]
lemma flatToToposMorphism_obj_adj (p : (FlatFunctor C Z)ᵒᵖ) :
    (flatToToposMorphism.obj p).adj = cocontExtAdj p.unop.obj := by
  rfl

/-- Morphism action of `flatToToposMorphism` via adjunction conjugation. -/
@[simp]
lemma flatToToposMorphism_map {p q : (FlatFunctor C Z)ᵒᵖ} (α : p ⟶ q) :
    flatToToposMorphism.map α =
      conjugateEquiv (cocontExtAdj p.unop.obj) (cocontExtAdj q.unop.obj)
        (cocontExtMap α.unop.hom) := by
  rfl

/-- **Section 9, Eq.  (inverse functor).** Precomposes the inverse image
functor of a topos morphism `Z ⟶ (Cᵒᵖ ⥤ Type u)` with `yoneda`. -/
@[expose]
noncomputable def toposMorphismYonedaPrecomp :
    ToposMorphism Z (Cᵒᵖ ⥤ Type u) ⥤ (FlatFunctor C Z)ᵒᵖ :=
  toposMorphismToELAOpp ⋙ elaYonedaPrecomp.op

/-- Underlying flat functor of `toposMorphismYonedaPrecomp.obj u`. -/
@[simp]
lemma toposMorphismYonedaPrecomp_obj_unop_obj (u : ToposMorphism Z (Cᵒᵖ ⥤ Type u)) :
    (toposMorphismYonedaPrecomp.obj u).unop.obj = yoneda ⋙ u.invImage := by
  rfl

/-- Underlying natural transformation of `toposMorphismYonedaPrecomp.map α`. -/
@[simp]
lemma toposMorphismYonedaPrecomp_map_unop_hom {u v : ToposMorphism Z (Cᵒᵖ ⥤ Type u)} (α : u ⟶ v) :
    (toposMorphismYonedaPrecomp.map α).unop.hom =
      Functor.whiskerLeft yoneda (ToposMorphism.homEquivInvImage u v α) := by
  rfl

/-- **Section 9, Eq. .** Equivalence of categories
`(FlatFunctor C Z)ᵒᵖ ≌ ToposMorphism Z (Cᵒᵖ ⥤ Type u)` obtained by combining Yoneda V with
`TOP[Z, Ens^{Cᵒᵖ}] = ELA[Ens^{Cᵒᵖ}, Z]ᵒᵖ`. -/
noncomputable def yonedaV_topos :
    (FlatFunctor C Z)ᵒᵖ ≌ ToposMorphism Z (Cᵒᵖ ⥤ Type u) :=
  yonedaV.op.trans toposMorphismEquivELAOpp.symm

/-- The forward functor of `yonedaV_topos` is `flatToToposMorphism`. -/
@[simp]
lemma yonedaV_topos_functor :
    (yonedaV_topos (C := C) (Z := Z)).functor = flatToToposMorphism := by
  rfl

/-- The inverse functor of `yonedaV_topos` is `toposMorphismYonedaPrecomp`. -/
@[simp]
lemma yonedaV_topos_inverse :
    (yonedaV_topos (C := C) (Z := Z)).inverse = toposMorphismYonedaPrecomp := by
  rfl

end YonedaVTopos

end Papers.arxiv_2312_04716
