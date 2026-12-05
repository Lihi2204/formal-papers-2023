/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.SingleObj
public import Papers.arxiv_2310_18673.PiTwo

/-!
# Grothendieck Construction and Pushout Categories for `π₂`-Indexings

Builds the delooping functor `singleObjFunctor`, the Grothendieck categories `PiTwoGrothendieck Φ`
and `PiTwoOpGrothendieck Ψ` with their sliding laws, and the pushout categories
`CrossedSquareCat e Φ` and `OpCrossedSquareCat e Ψ` (Section 4 of Orendain–Maldonado-Herrera,
`arXiv:2310.18673`).

## Main declarations

- `singleObjFunctor`, `PiTwoGrothendieck`, `piTwoGrothendieckUnit`,
  `piTwoGrothendieck_slide_down`, `PiTwoOpGrothendieck`, `piTwoOpGrothendieckUnit`,
  `piTwoOpGrothendieck_slide_up`
- `PiTwoUnion`, `PiTwoUnionHom`, `piTwoUnionToGrothendieck`, `OneCell`, `TwoCellHom`,
  `piTwoUnionToOneCell`
- `CrossedPushoutQuiver`, `CrossedSquareCat`, `CrossedSquareCat.pushoutLift`,
  `crossedSquareCat_isPushout`, `OpCrossedSquareCat`, `OpCrossedSquareCat.pushoutLift`,
  `opCrossedSquareCat_isPushout`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_18673

open CategoryTheory

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

section DeloopingAndGrothendieck
/-- Delooping functor `CommMonCat.{w} ⥤ Cat.{w, 0}` sending `M` to `Cat.of (SingleObj M)`. -/
@[implicit_reducible, simps] def singleObjFunctor : CommMonCat.{w} ⥤ Cat.{w, 0} where
  obj M := Cat.of (SingleObj M); map {M N} f := (SingleObj.mapHom M N f.hom).toCatHom
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl
/-- `singleObjFunctor` is full. -/
instance singleObjFunctor_full : singleObjFunctor.{w}.Full where
  map_surjective {M N} F := ⟨CommMonCat.ofHom ((SingleObj.mapHom M N).symm F.toFunctor),
    Cat.Hom.ext ((SingleObj.mapHom M N).apply_symm_apply F.toFunctor)⟩
/-- `singleObjFunctor` is faithful. -/
instance singleObjFunctor_faithful : singleObjFunctor.{w}.Faithful where
  map_injective {M N _ _} h :=
    CommMonCat.hom_ext ((SingleObj.mapHom M N).injective (congrArg Cat.Hom.toFunctor h))
variable {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B] {e : V ≃ B}
/-- The Grothendieck category `∫_{B*} Φ` associated to a `π₂`-indexing `Φ : PiTwoIndexing V B e`. -/
abbrev PiTwoGrothendieck (Φ : PiTwoIndexing V B e) := Grothendieck (Φ.toFunctor ⋙ singleObjFunctor)
namespace PiTwoGrothendieck
variable {Φ : PiTwoIndexing V B e}
/-- Construct a morphism `⟨a, ()⟩ ⟶ ⟨b, ()⟩` in `PiTwoGrothendieck Φ`. -/
def mkHom {a b : V} (f : a ⟶ b) (φ : PiTwo B (e b)) :
    (⟨a, ()⟩ : PiTwoGrothendieck Φ) ⟶ ⟨b, ()⟩ := ⟨f, φ⟩
@[simp, grind =] lemma mkHom_base {a b : V} (f : a ⟶ b) (φ : PiTwo B (e b)) :
    (mkHom (Φ := Φ) f φ).base = f := rfl
@[simp, grind =] lemma mkHom_fiber {a b : V} (f : a ⟶ b) (φ : PiTwo B (e b)) :
    (mkHom (Φ := Φ) f φ).fiber = φ := rfl
/-- The identity morphism on `⟨a, ()⟩` in `PiTwoGrothendieck Φ` is `mkHom (𝟙 a) 1`. -/
theorem id_eq (a : V) : 𝟙 (⟨a, ()⟩ : PiTwoGrothendieck Φ) = mkHom (𝟙 a) 1 := by
  refine Grothendieck.ext _ _ rfl ?_
  simp only [Grothendieck.id_base, Grothendieck.id_fiber, mkHom_base, mkHom_fiber, eqToHom_refl,
    Category.id_comp]; exact SingleObj.id_as_one (M := PiTwo B (e a)) ()
/-- Composition in `PiTwoGrothendieck Φ`. -/
theorem comp_eq {a b c : V} (f : a ⟶ b) (φ : PiTwo B (e b)) (g : b ⟶ c) (ψ : PiTwo B (e c)) :
    mkHom (Φ := Φ) f φ ≫ mkHom g ψ = mkHom (f ≫ g) (ψ * Φ.map g φ) := by
  refine Grothendieck.ext _ _ rfl ?_
  simp only [Grothendieck.comp_base, Grothendieck.comp_fiber, mkHom_base, mkHom_fiber,
    Functor.comp_obj, Functor.comp_map, PiTwoIndexing.toFunctor_obj, PiTwoIndexing.toFunctor_map,
    singleObjFunctor_obj, singleObjFunctor_map, Cat.of_α, Functor.toCatHom_toFunctor, eqToHom_refl]
  dsimp only [SingleObj.mapHom, CommMonCat.hom_ofHom]
  change 𝟙 (SingleObj.star (PiTwo B (e c))) ≫ 𝟙 (SingleObj.star (PiTwo B (e c))) ≫
    (Φ.map g φ : SingleObj.star (PiTwo B (e c)) ⟶ SingleObj.star (PiTwo B (e c))) ≫ ψ =
    (ψ * Φ.map g φ : SingleObj.star (PiTwo B (e c)) ⟶ SingleObj.star (PiTwo B (e c)))
  rw [Category.id_comp, Category.id_comp, SingleObj.comp_as_mul]
/-- Factor `mkHom f φ` as `mkHom f 1 ≫ mkHom (𝟙 b) φ` in `PiTwoGrothendieck Φ`. -/
theorem mkHom_eq_unit_comp {a b : V} (f : a ⟶ b) (φ : PiTwo B (e b)) :
    mkHom (Φ := Φ) f φ = mkHom f 1 ≫ mkHom (𝟙 b) φ := by
  rw [comp_eq, Category.comp_id, Φ.map_id, MonoidHom.id_apply, mul_one]
end PiTwoGrothendieck
/-- The unit embedding `V ⥤ PiTwoGrothendieck Φ` sending `a` to `⟨a, ()⟩` and `f` to `mkHom f 1`. -/
@[simps] def piTwoGrothendieckUnit (Φ : PiTwoIndexing V B e) : V ⥤ PiTwoGrothendieck Φ where
  obj a := ⟨a, ()⟩; map f := PiTwoGrothendieck.mkHom f 1
  map_id a := (PiTwoGrothendieck.id_eq (Φ := Φ) a).symm
  map_comp f g := by rw [PiTwoGrothendieck.comp_eq, map_one, one_mul]
/-- `piTwoGrothendieckUnit Φ` is faithful. -/
instance piTwoGrothendieckUnit_faithful (Φ : PiTwoIndexing V B e) :
    (piTwoGrothendieckUnit Φ).Faithful where map_injective h := congrArg Grothendieck.Hom.base h
/-- The forgetful projection from `PiTwoGrothendieck Φ` to `V` is a left inverse to
`piTwoGrothendieckUnit Φ`. -/
theorem piTwoGrothendieckUnit_comp_forget (Φ : PiTwoIndexing V B e) :
    piTwoGrothendieckUnit Φ ⋙ Grothendieck.forget _ = 𝟭 V := rfl
/-- Sliding-down relation in `PiTwoGrothendieck Φ`. -/
theorem piTwoGrothendieck_slide_down {Φ : PiTwoIndexing V B e} {a b : V}
    (f : a ⟶ b) (φ : PiTwo B (e a)) :
    PiTwoGrothendieck.mkHom (Φ := Φ) (𝟙 a) φ ≫ PiTwoGrothendieck.mkHom f 1 =
      PiTwoGrothendieck.mkHom f 1 ≫ PiTwoGrothendieck.mkHom (𝟙 b) (Φ.map f φ) := by
  rw [PiTwoGrothendieck.comp_eq, PiTwoGrothendieck.comp_eq, Category.id_comp, Category.comp_id,
    one_mul, Φ.map_id, MonoidHom.id_apply, mul_one]
/-- The dual Grothendieck category `(∫_{B*ᵒᵖ} Ψ)ᵒᵖ` associated to a `π₂`-opindexing `Ψ`. -/
abbrev PiTwoOpGrothendieck (Ψ : PiTwoOpindexing V B e) :=
  (Grothendieck (Ψ.toFunctor ⋙ singleObjFunctor))ᵒᵖ
namespace PiTwoOpGrothendieck
variable {Ψ : PiTwoOpindexing V B e}
/-- Canonical object `Opposite.op ⟨Opposite.op a, ()⟩` in `PiTwoOpGrothendieck Ψ`. -/
@[implicit_reducible] def mk (a : V) : PiTwoOpGrothendieck Ψ := Opposite.op ⟨Opposite.op a, ()⟩
/-- Construct a morphism `mk a ⟶ mk b` in `PiTwoOpGrothendieck Ψ` from `f : a ⟶ b` and `φ`. -/
def mkHom {a b : V} (f : a ⟶ b) (φ : PiTwo B (e a)) : (mk a : PiTwoOpGrothendieck Ψ) ⟶ mk b :=
  (PiTwoGrothendieck.mkHom (Φ := Ψ) f.op φ).op
@[simp, grind =] lemma mkHom_unop {a b : V} (f : a ⟶ b) (φ : PiTwo B (e a)) :
    (mkHom (Ψ := Ψ) f φ).unop = PiTwoGrothendieck.mkHom (Φ := Ψ) f.op φ := rfl
/-- The identity morphism on `mk a` in `PiTwoOpGrothendieck Ψ` is `mkHom (𝟙 a) 1`. -/
theorem id_eq (a : V) : 𝟙 (mk a : PiTwoOpGrothendieck Ψ) = mkHom (𝟙 a) 1 :=
  Quiver.Hom.unop_inj (PiTwoGrothendieck.id_eq (Φ := Ψ) (Opposite.op a))
/-- Composition in `PiTwoOpGrothendieck Ψ`. -/
theorem comp_eq {a b c : V} (f : a ⟶ b) (φ : PiTwo B (e a)) (g : b ⟶ c) (ψ : PiTwo B (e b)) :
    mkHom (Ψ := Ψ) f φ ≫ mkHom g ψ = mkHom (f ≫ g) (φ * Ψ.mapOp f ψ) :=
  Quiver.Hom.unop_inj (PiTwoGrothendieck.comp_eq (Φ := Ψ) g.op ψ f.op φ)
/-- Factor `mkHom f φ` as `mkHom (𝟙 a) φ ≫ mkHom f 1` in `PiTwoOpGrothendieck Ψ`. -/
theorem mkHom_eq_comp_unit {a b : V} (f : a ⟶ b) (φ : PiTwo B (e a)) :
    mkHom (Ψ := Ψ) f φ = mkHom (𝟙 a) φ ≫ mkHom f 1 := by
  rw [comp_eq, Category.id_comp, PiTwoOpindexing.mapOp_id, MonoidHom.id_apply, mul_one]
end PiTwoOpGrothendieck
/-- The unit embedding `V ⥤ PiTwoOpGrothendieck Ψ`. -/
@[simps] def piTwoOpGrothendieckUnit (Ψ : PiTwoOpindexing V B e) : V ⥤ PiTwoOpGrothendieck Ψ where
  obj a := PiTwoOpGrothendieck.mk a; map f := PiTwoOpGrothendieck.mkHom f 1
  map_id a := (PiTwoOpGrothendieck.id_eq (Ψ := Ψ) a).symm
  map_comp f g := by rw [PiTwoOpGrothendieck.comp_eq, map_one, one_mul]
/-- `piTwoOpGrothendieckUnit Ψ` is faithful. -/
instance piTwoOpGrothendieckUnit_faithful (Ψ : PiTwoOpindexing V B e) :
    (piTwoOpGrothendieckUnit Ψ).Faithful where
  map_injective h := Quiver.Hom.op_inj (congrArg (fun k ↦ k.unop.base) h)
/-- Sliding-up relation in `PiTwoOpGrothendieck Ψ`. -/
theorem piTwoOpGrothendieck_slide_up {Ψ : PiTwoOpindexing V B e} {a b : V}
    (f : a ⟶ b) (φ : PiTwo B (e b)) :
    PiTwoOpGrothendieck.mkHom (Ψ := Ψ) f 1 ≫ PiTwoOpGrothendieck.mkHom (𝟙 b) φ =
      PiTwoOpGrothendieck.mkHom (𝟙 a) (Ψ.mapOp f φ) ≫ PiTwoOpGrothendieck.mkHom f 1 := by
  rw [PiTwoOpGrothendieck.comp_eq, PiTwoOpGrothendieck.comp_eq, Category.comp_id,
    Category.id_comp, one_mul, PiTwoOpindexing.mapOp_id, MonoidHom.id_apply, mul_one]
end DeloopingAndGrothendieck

section PiTwoUnionAndOneCell
/-- Object wrapper for the disjoint union category `⊔_{b} π₂(B, b)` indexed by `V`. -/
@[ext, nolint unusedArguments]
structure PiTwoUnion (V : Type u₁) (B : Type u₂) [Bicategory.{w, v₂} B] (e : V ≃ B) : Type u₁
    where
  /-- Underlying object in `V`. -/
  as : V
/-- Morphisms in `PiTwoUnion V B e` exist only between equal objects. -/
structure PiTwoUnionHom {V : Type u₁} {B : Type u₂} [Bicategory.{w, v₂} B] {e : V ≃ B}
    (a b : PiTwoUnion V B e) : Type w where
  /-- Proof that the endpoints in `V` coincide. -/
  h : a.as = b.as
  /-- Element of `PiTwo B (e b.as)`. -/
  val : PiTwo B (e b.as)
/-- Extensionality for `PiTwoUnionHom`. -/
theorem PiTwoUnionHom.ext_mk {V : Type u₁} {B : Type u₂} [Bicategory.{w, v₂} B] {e : V ≃ B}
    {a b : PiTwoUnion V B e} {f g : PiTwoUnionHom a b} (hval : f.val = g.val) : f = g := by
  cases f; cases g; simp only [PiTwoUnionHom.mk.injEq]; exact hval

namespace PiTwoUnion
variable {V : Type u₁} {B : Type u₂} [Bicategory.{w, v₂} B] {e : V ≃ B}
/-- Category structure on the disjoint union `PiTwoUnion V B e`. -/
instance instCategory : Category.{w} (PiTwoUnion V B e) where
  Hom := PiTwoUnionHom
  id a := ⟨rfl, 1⟩
  comp f g := ⟨f.h.trans g.h, (g.h ▸ f.val) * g.val⟩
  id_comp {a b} f := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases f with ⟨hf, fv⟩
    dsimp only at hf fv; subst hf; exact PiTwoUnionHom.ext_mk (one_mul fv)
  comp_id {a b} f := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases f with ⟨hf, fv⟩
    dsimp only at hf fv; subst hf; exact PiTwoUnionHom.ext_mk (mul_one fv)
  assoc {a b c d} f g k := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩; rcases d with ⟨d⟩
    rcases f with ⟨hf, fv⟩; rcases g with ⟨hg, gv⟩; rcases k with ⟨hk, kv⟩
    dsimp only at hf hg hk fv gv kv; subst hf hg hk; exact PiTwoUnionHom.ext_mk (mul_assoc fv gv kv)
@[ext] theorem hom_ext {a b : PiTwoUnion V B e} {f g : a ⟶ b} (hval : f.val = g.val) : f = g :=
  PiTwoUnionHom.ext_mk hval
@[simp, grind =] lemma id_val (a : PiTwoUnion V B e) : (𝟙 a : a ⟶ a).val = 1 := rfl
@[simp, grind =] lemma comp_val {a b c : PiTwoUnion V B e} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).val = (g.h ▸ f.val) * g.val := rfl
end PiTwoUnion

section
variable {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B] {e : V ≃ B}
/-- Faithful inclusion functor `⊔_{b} π₂(B, b) ⥤ ∫_{B*} Φ`. -/
@[implicit_reducible, simps] def piTwoUnionToGrothendieck (Φ : PiTwoIndexing V B e) :
    PiTwoUnion V B e ⥤ PiTwoGrothendieck Φ where
  obj a := ⟨a.as, ()⟩; map f := PiTwoGrothendieck.mkHom (eqToHom f.h) f.val
  map_id a := (PiTwoGrothendieck.id_eq a.as).symm
  map_comp {a b c} f g := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    rcases f with ⟨hf, fv⟩; rcases g with ⟨hg, gv⟩; dsimp only at hf hg fv gv; subst hf hg
    rw [PiTwoGrothendieck.comp_eq, eqToHom_refl, Category.comp_id, Φ.map_id,
      MonoidHom.id_apply, mul_comm gv fv]; rfl
/-- `piTwoUnionToGrothendieck Φ` is faithful. -/
instance piTwoUnionToGrothendieck_faithful (Φ : PiTwoIndexing V B e) :
    (piTwoUnionToGrothendieck Φ).Faithful where
  map_injective h := by
    have hv := congrArg Grothendieck.Hom.fiber h
    dsimp [piTwoUnionToGrothendieck] at hv; exact PiTwoUnion.hom_ext hv
/-- Faithful inclusion functor `⊔_{b} π₂(B, b) ⥤ (∫_{B*ᵒᵖ} Ψ)ᵒᵖ`. -/
@[implicit_reducible, simps] def piTwoUnionToOpGrothendieck (Ψ : PiTwoOpindexing V B e) :
    PiTwoUnion V B e ⥤ PiTwoOpGrothendieck Ψ where
  obj a := PiTwoOpGrothendieck.mk a.as
  map f := PiTwoOpGrothendieck.mkHom (eqToHom f.h) (f.h.symm ▸ f.val)
  map_id a := (PiTwoOpGrothendieck.id_eq (Ψ := Ψ) a.as).symm
  map_comp {a b c} f g := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    rcases f with ⟨hf, fv⟩; rcases g with ⟨hg, gv⟩; dsimp only at hf hg fv gv; subst hf hg
    rw [PiTwoOpGrothendieck.comp_eq, eqToHom_refl, Category.id_comp, PiTwoOpindexing.mapOp_id,
      MonoidHom.id_apply]; rfl
/-- `piTwoUnionToOpGrothendieck Ψ` is faithful. -/
instance piTwoUnionToOpGrothendieck_faithful (Ψ : PiTwoOpindexing V B e) :
    (piTwoUnionToOpGrothendieck Ψ).Faithful where
  map_injective {a b f g} h := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases f with ⟨hf, fv⟩; rcases g with ⟨hg, gv⟩
    dsimp only at hf hg fv gv; subst hf
    have hv := congrArg (fun k ↦ k.unop.fiber) h
    dsimp [piTwoUnionToOpGrothendieck] at hv; exact PiTwoUnion.hom_ext hv
end
/-- Bundled 1-cell of a bicategory `B`, forming the objects of the category `B₁`. -/
structure OneCell (B : Type u₂) [Bicategory.{w, v₂} B] : Type (max u₂ v₂) where
  /-- Source 0-cell in `B`. -/
  src : B
  /-- Target 0-cell in `B`. -/
  tgt : B
  /-- Underlying 1-morphism `src ⟶ tgt` in `B`. -/
  hom : src ⟶ tgt
@[ext] theorem OneCell.ext {B : Type u₂} [Bicategory.{w, v₂} B] {M₁ M₂ : OneCell B}
    (hsrc : M₁.src = M₂.src) (htgt : M₁.tgt = M₂.tgt) (hhom : HEq M₁.hom M₂.hom) : M₁ = M₂ := by
  cases M₁; cases M₂; cases hsrc; cases htgt; cases hhom; rfl
/-- Morphisms in `OneCell B` (`B₁`): 2-cells in `B` between 1-cells with equal endpoints. -/
structure TwoCellHom {B : Type u₂} [Bicategory.{w, v₂} B] (M₁ M₂ : OneCell B) : Type w where
  /-- Proof that the source 0-cells agree. -/
  hsrc : M₁.src = M₂.src
  /-- Proof that the target 0-cells agree. -/
  htgt : M₁.tgt = M₂.tgt
  /-- Underlying 2-morphism in `B` after transporting `M₁.hom` along `hsrc` and `htgt`. -/
  hom : (hsrc ▸ htgt ▸ M₁.hom) ⟶ M₂.hom
/-- Extensionality for `TwoCellHom`. -/
theorem TwoCellHom.ext_mk {B : Type u₂} [Bicategory.{w, v₂} B] {M₁ M₂ : OneCell B}
    {φ ψ : TwoCellHom M₁ M₂} (h : φ.hom = ψ.hom) : φ = ψ := by
  cases φ; cases ψ; simp only [TwoCellHom.mk.injEq]; exact h
namespace TwoCellHom
variable {B : Type u₂} [Bicategory.{w, v₂} B]
/-- Transport compatibility for iterated endpoint rewrites in `OneCell B`. -/
lemma cast_trans {a₁ a₂ a₃ b₁ b₂ b₃ : B} (ha₁ : a₁ = a₂) (hb₁ : b₁ = b₂)
    (ha₂ : a₂ = a₃) (hb₂ : b₂ = b₃) (f : a₁ ⟶ b₁) :
    (ha₁.trans ha₂) ▸ (hb₁.trans hb₂) ▸ f = ha₂ ▸ hb₂ ▸ (ha₁ ▸ hb₁ ▸ f) := by
  subst ha₁ hb₁ ha₂ hb₂; rfl
/-- Transport a 2-morphism `η : f ⟶ g` along equalities of both 0-cell endpoints. -/
def transport {a₁ a₂ b₁ b₂ : B} (ha : a₁ = a₂) (hb : b₁ = b₂) {f g : a₁ ⟶ b₁}
    (η : f ⟶ g) : (ha ▸ hb ▸ f) ⟶ (ha ▸ hb ▸ g) := by subst ha hb; exact η
@[simp, grind =] lemma transport_rfl {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    transport (rfl : a = a) (rfl : b = b) η = η := rfl
/-- Vertical category structure `B₁` on `OneCell B` with `TwoCellHom` as morphisms. -/
instance instCategoryOneCell : Category.{w} (OneCell B) where
  Hom := TwoCellHom; id M := ⟨rfl, rfl, 𝟙 M.hom⟩
  comp {M₁ M₂ M₃} φ ψ := ⟨φ.hsrc.trans ψ.hsrc, φ.htgt.trans ψ.htgt,
    eqToHom (cast_trans φ.hsrc φ.htgt ψ.hsrc ψ.htgt M₁.hom) ≫ transport ψ.hsrc ψ.htgt φ.hom ≫ ψ.hom⟩
  id_comp {M₁ M₂} φ := by
    rcases M₁ with ⟨s₁, t₁, f₁⟩; rcases M₂ with ⟨s₂, t₂, f₂⟩; rcases φ with ⟨hs, ht, φ⟩
    dsimp only at hs ht φ; subst hs ht; exact TwoCellHom.ext_mk (by simp)
  comp_id {M₁ M₂} φ := by
    rcases M₁ with ⟨s₁, t₁, f₁⟩; rcases M₂ with ⟨s₂, t₂, f₂⟩; rcases φ with ⟨hs, ht, φ⟩
    dsimp only at hs ht φ; subst hs ht; exact TwoCellHom.ext_mk (by simp)
  assoc {M₁ M₂ M₃ M₄} φ ψ χ := by
    rcases M₁ with ⟨s₁, t₁, f₁⟩; rcases M₂ with ⟨s₂, t₂, f₂⟩; rcases M₃ with ⟨s₃, t₃, f₃⟩
    rcases M₄ with ⟨s₄, t₄, f₄⟩; rcases φ with ⟨hs₁, ht₁, φ⟩; rcases ψ with ⟨hs₂, ht₂, ψ⟩
    rcases χ with ⟨hs₃, ht₃, χ⟩; dsimp only at hs₁ ht₁ hs₂ ht₂ hs₃ ht₃ φ ψ χ
    subst hs₁ ht₁ hs₂ ht₂ hs₃ ht₃; exact TwoCellHom.ext_mk (by simp)
@[ext] theorem hom_ext {M₁ M₂ : OneCell B} {φ ψ : M₁ ⟶ M₂} (h : φ.hom = ψ.hom) : φ = ψ :=
  TwoCellHom.ext_mk h
@[simp, grind =] lemma id_hom (M : OneCell B) : (𝟙 M : M ⟶ M).hom = 𝟙 M.hom := rfl
@[simp, grind =] lemma comp_hom {M₁ M₂ M₃ : OneCell B} (φ : M₁ ⟶ M₂) (ψ : M₂ ⟶ M₃) :
    (φ ≫ ψ).hom = eqToHom (cast_trans φ.hsrc φ.htgt ψ.hsrc ψ.htgt M₁.hom) ≫
      transport ψ.hsrc ψ.htgt φ.hom ≫ ψ.hom := rfl
/-- Construct a `TwoCellHom` between parallel 1-cells in `B`. -/
def ofHom {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    (⟨a, b, f⟩ : OneCell B) ⟶ ⟨a, b, g⟩ := TwoCellHom.mk rfl rfl η
@[simp, grind =] lemma ofHom_hom {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : (ofHom η).hom = η := rfl
@[simp] lemma ofHom_id {a b : B} (f : a ⟶ b) : ofHom (𝟙 f) = 𝟙 (⟨a, b, f⟩ : OneCell B) := rfl
@[simp] lemma ofHom_comp {a b : B} {f g h : a ⟶ b} (η₁ : f ⟶ g) (η₂ : g ⟶ h) :
    ofHom η₁ ≫ ofHom η₂ = ofHom (η₁ ≫ η₂) := by ext; simp
end TwoCellHom
/-- View `θ : PiTwo B a` as an endomorphism of `⟨a, a, 𝟙 a⟩` in `OneCell B`. -/
def piTwoToTwoCell {B : Type u₂} [Bicategory.{w, v₂} B] {a : B} (θ : PiTwo B a) :
    (⟨a, a, 𝟙 a⟩ : OneCell B) ⟶ ⟨a, a, 𝟙 a⟩ := TwoCellHom.ofHom θ.val
@[simp, grind =] lemma piTwoToTwoCell_hom {B : Type u₂} [Bicategory.{w, v₂} B] {a : B}
    (θ : PiTwo B a) : (piTwoToTwoCell θ).hom = θ.val := rfl
@[simp] lemma piTwoToTwoCell_one {B : Type u₂} [Bicategory.{w, v₂} B] (a : B) :
    piTwoToTwoCell (1 : PiTwo B a) = 𝟙 _ := by ext; simp [PiTwo.val_one]
@[simp] lemma piTwoToTwoCell_mul {B : Type u₂} [Bicategory.{w, v₂} B] {a : B} (θ₁ θ₂ : PiTwo B a) :
    piTwoToTwoCell (θ₁ * θ₂) = piTwoToTwoCell θ₁ ≫ piTwoToTwoCell θ₂ := by
  ext; simp [PiTwo.val_mul]
/-- `piTwoToTwoCell` is injective. -/
theorem piTwoToTwoCell_injective {B : Type u₂} [Bicategory.{w, v₂} B] {a : B} :
    Function.Injective (piTwoToTwoCell (B := B) (a := a)) := fun θ₁ θ₂ h ↦ by
  apply PiTwo.val_injective
  have hh : (piTwoToTwoCell θ₁).hom = (piTwoToTwoCell θ₂).hom := by rw [h]
  simpa using hh
/-- Full and faithful embedding `PiTwoUnion V B e ⥤ OneCell B`. -/
@[implicit_reducible, simps] def piTwoUnionToOneCell {V : Type u₁} {B : Type u₂}
    [Bicategory.{w, v₂} B] (e : V ≃ B) : PiTwoUnion V B e ⥤ OneCell B where
  obj a := ⟨e a.as, e a.as, 𝟙 (e a.as)⟩
  map {a b} f := TwoCellHom.mk (congrArg e f.h) (congrArg e f.h)
    (eqToHom (by cases a; cases b; cases f.h; rfl) ≫ f.val.val)
  map_id a := by ext; simp [PiTwo.val_one]
  map_comp {a b c} f g := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    rcases f with ⟨hf, fv⟩; rcases g with ⟨hg, gv⟩; dsimp only at hf hg fv gv; subst hf hg
    ext; simp [PiTwo.val_mul]
@[simp] lemma piTwoUnionToOneCell_map_rfl {V : Type u₁} {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) (a : V) (θ : PiTwo B (e a)) :
    (piTwoUnionToOneCell e).map (⟨rfl, θ⟩ : (⟨a⟩ : PiTwoUnion V B e) ⟶ ⟨a⟩) =
      piTwoToTwoCell θ := TwoCellHom.hom_ext (Category.id_comp _)
/-- Source equality component of `(piTwoUnionToOneCell e).map u`. -/
lemma piTwoUnionToOneCell_map_hsrc {V : Type u₁} {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) {a b : PiTwoUnion V B e} (u : a ⟶ b) :
    ((piTwoUnionToOneCell e).map u).hsrc = congrArg e u.h := rfl
/-- Target equality component of `(piTwoUnionToOneCell e).map u`. -/
lemma piTwoUnionToOneCell_map_htgt {V : Type u₁} {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) {a b : PiTwoUnion V B e} (u : a ⟶ b) :
    ((piTwoUnionToOneCell e).map u).htgt = congrArg e u.h := rfl
/-- `piTwoUnionToOneCell e` is injective on objects. -/
theorem piTwoUnionToOneCell_obj_injective {V : Type u₁} {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) : Function.Injective (piTwoUnionToOneCell e).obj := fun _ _ h ↦ by
  ext; exact e.injective (congrArg OneCell.src h)
/-- `piTwoUnionToOneCell e` is full. -/
instance piTwoUnionToOneCell_full {V : Type u₁} {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) : (piTwoUnionToOneCell e).Full where
  map_surjective {a b} φ := by
    have h : a.as = b.as := e.injective φ.hsrc
    refine ⟨⟨h, ⟨eqToHom (by cases a; cases b; cases h; rfl) ≫ φ.hom⟩⟩, ?_⟩
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; dsimp only at h; subst h
    dsimp only [piTwoUnionToOneCell] at φ ⊢
    ext; rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
/-- `piTwoUnionToOneCell e` is faithful. -/
instance piTwoUnionToOneCell_faithful {V : Type u₁} {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) : (piTwoUnionToOneCell e).Faithful where
  map_injective {a b f g} h := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases f with ⟨hf, fv⟩; rcases g with ⟨hg, gv⟩
    dsimp only at hf hg fv gv; subst hf
    have hh : ((piTwoUnionToOneCell e).map ⟨rfl, fv⟩).hom =
        ((piTwoUnionToOneCell e).map ⟨hg, gv⟩).hom := by rw [h]
    dsimp [piTwoUnionToOneCell] at hh; simp only [Category.id_comp] at hh
    exact PiTwoUnion.hom_ext (PiTwo.val_injective hh)
/-- Left-source frame functor `OneCell B ⥤ V` sending `M` to `e.symm M.src`. -/
@[simps] def oneCellSrcFunctor {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) : OneCell B ⥤ V where
  obj M := e.symm M.src; map φ := eqToHom (congrArg e.symm φ.hsrc)
  map_id _ := by simp
  map_comp _ _ := by simp
/-- Right-target frame functor `OneCell B ⥤ V` sending `M` to `e.symm M.tgt`. -/
@[simps] def oneCellTgtFunctor {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) : OneCell B ⥤ V where
  obj M := e.symm M.tgt; map φ := eqToHom (congrArg e.symm φ.htgt)
  map_id _ := by simp
  map_comp _ _ := by simp
end PiTwoUnionAndOneCell

section SpanPushout
/-- Vertex wrapper for the pushout quiver of `piTwoUnionToOneCell e` and `uG`. -/
@[ext, nolint unusedArguments]
structure CrossedSpanQuiver {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) {G : Type u₃} [Category.{v₃} G] (uG : PiTwoUnion V B e ⥤ G) (gBase : G → V) :
    Type (max u₂ v₂) where
  /-- Underlying 1-cell of `B`. -/
  as : OneCell B
/-- Generating arrows of `CrossedSpanQuiver`, coming from `OneCell B` and `G`. -/
inductive CrossedSpanHom {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) {G : Type u₃} [Category.{v₃} G] (uG : PiTwoUnion V B e ⥤ G) (gBase : G → V) :
    CrossedSpanQuiver e uG gBase → CrossedSpanQuiver e uG gBase → Type (max u₂ v₂ u₃ v₃ w)
  | ofOneCell {M₁ M₂ : OneCell B} (φ : M₁ ⟶ M₂) : CrossedSpanHom e uG gBase ⟨M₁⟩ ⟨M₂⟩
  | ofLeg {X Y : G} (f : X ⟶ Y) :
      CrossedSpanHom e uG gBase ⟨⟨e (gBase X), e (gBase X), 𝟙 (e (gBase X))⟩⟩
        ⟨⟨e (gBase Y), e (gBase Y), 𝟙 (e (gBase Y))⟩⟩
/-- Quiver structure on `CrossedSpanQuiver e uG gBase`. -/
instance instQuiverCrossedSpanQuiver {V : Type u₁} [Category.{v₁} V] {B : Type u₂}
    [Bicategory.{w, v₂} B] (e : V ≃ B) {G : Type u₃} [Category.{v₃} G]
    (uG : PiTwoUnion V B e ⥤ G) (gBase : G → V) : Quiver (CrossedSpanQuiver e uG gBase) where
  Hom := CrossedSpanHom e uG gBase
/-- View a `TwoCellHom` as an arrow in `CrossedSpanQuiver`. -/
abbrev crossedSpanArrowOneCell {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) {G : Type u₃} [Category.{v₃} G] (uG : PiTwoUnion V B e ⥤ G) (gBase : G → V)
    {M₁ M₂ : OneCell B} (φ : M₁ ⟶ M₂) : (⟨M₁⟩ : CrossedSpanQuiver e uG gBase) ⟶ ⟨M₂⟩ :=
  CrossedSpanHom.ofOneCell φ
/-- View a morphism in `G` as an arrow in `CrossedSpanQuiver`. -/
abbrev crossedSpanArrowLeg {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) {G : Type u₃} [Category.{v₃} G] (uG : PiTwoUnion V B e ⥤ G) (gBase : G → V)
    {X Y : G} (f : X ⟶ Y) :
    (⟨⟨e (gBase X), e (gBase X), 𝟙 (e (gBase X))⟩⟩ : CrossedSpanQuiver e uG gBase) ⟶
      ⟨⟨e (gBase Y), e (gBase Y), 𝟙 (e (gBase Y))⟩⟩ := CrossedSpanHom.ofLeg f
/-- Congruence generators on `Paths (CrossedSpanQuiver e uG gBase)`. -/
inductive CrossedSpanRel {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) {G : Type u₃} [Category.{v₃} G] (uG : PiTwoUnion V B e ⥤ G) (gBase : G → V)
    (hgBase : ∀ a : PiTwoUnion V B e, gBase (uG.obj a) = a.as) :
    HomRel (Paths (CrossedSpanQuiver e uG gBase))
  | oneCell_id (M : OneCell B) : CrossedSpanRel e uG gBase hgBase
      ((Paths.of (CrossedSpanQuiver e uG gBase)).map (crossedSpanArrowOneCell e uG gBase (𝟙 M)))
      (𝟙 ((Paths.of (CrossedSpanQuiver e uG gBase)).obj ⟨M⟩))
  | oneCell_comp {M₁ M₂ M₃ : OneCell B} (φ : M₁ ⟶ M₂) (ψ : M₂ ⟶ M₃) :
      CrossedSpanRel e uG gBase hgBase
        ((Paths.of (CrossedSpanQuiver e uG gBase)).map
          (crossedSpanArrowOneCell e uG gBase (φ ≫ ψ)))
        ((Paths.of (CrossedSpanQuiver e uG gBase)).map (crossedSpanArrowOneCell e uG gBase φ) ≫
          (Paths.of (CrossedSpanQuiver e uG gBase)).map (crossedSpanArrowOneCell e uG gBase ψ))
  | leg_id (X : G) : CrossedSpanRel e uG gBase hgBase
      ((Paths.of (CrossedSpanQuiver e uG gBase)).map (crossedSpanArrowLeg e uG gBase (𝟙 X)))
      (𝟙 ((Paths.of (CrossedSpanQuiver e uG gBase)).obj
        ⟨⟨e (gBase X), e (gBase X), 𝟙 (e (gBase X))⟩⟩))
  | leg_comp {X Y Z : G} (f : X ⟶ Y) (g : Y ⟶ Z) : CrossedSpanRel e uG gBase hgBase
      ((Paths.of (CrossedSpanQuiver e uG gBase)).map (crossedSpanArrowLeg e uG gBase (f ≫ g)))
      ((Paths.of (CrossedSpanQuiver e uG gBase)).map (crossedSpanArrowLeg e uG gBase f) ≫
        (Paths.of (CrossedSpanQuiver e uG gBase)).map (crossedSpanArrowLeg e uG gBase g))
  | glue {a b : PiTwoUnion V B e} (u : a ⟶ b) : CrossedSpanRel e uG gBase hgBase
      ((Paths.of (CrossedSpanQuiver e uG gBase)).map
        (crossedSpanArrowOneCell e uG gBase ((piTwoUnionToOneCell e).map u)))
      (eqToHom (by dsimp [piTwoUnionToOneCell]; rw [hgBase]) ≫
        (Paths.of (CrossedSpanQuiver e uG gBase)).map (crossedSpanArrowLeg e uG gBase (uG.map u)) ≫
        eqToHom (by dsimp [piTwoUnionToOneCell]; rw [hgBase]))
/-- Generic pushout category `G ⊔_{PiTwoUnion} OneCell B` built as a quotient of paths. -/
abbrev CrossedSpanCat {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) {G : Type u₃} [Category.{v₃} G] (uG : PiTwoUnion V B e ⥤ G) (gBase : G → V)
    (hgBase : ∀ a : PiTwoUnion V B e, gBase (uG.obj a) = a.as) : Type (max u₂ v₂) :=
  CategoryTheory.Quotient (CrossedSpanRel e uG gBase hgBase)

namespace CrossedSpanCat
section
variable {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
  (e : V ≃ B) {G : Type u₃} [Category.{v₃} G] (uG : PiTwoUnion V B e ⥤ G)
  (gBase : G → V) (hgBase : ∀ a : PiTwoUnion V B e, gBase (uG.obj a) = a.as)
/-- Canonical inclusion `OneCell B ⥤ CrossedSpanCat e uG gBase hgBase`. -/
@[implicit_reducible] def inl : OneCell B ⥤ CrossedSpanCat e uG gBase hgBase where
  obj M := CategoryTheory.Quotient.mk ((Paths.of (CrossedSpanQuiver e uG gBase)).obj ⟨M⟩)
  map φ := Quot.mk _
    ((Paths.of (CrossedSpanQuiver e uG gBase)).map (crossedSpanArrowOneCell e uG gBase φ))
  map_id M := CategoryTheory.Quotient.sound _ (CrossedSpanRel.oneCell_id M)
  map_comp φ ψ := CategoryTheory.Quotient.sound _ (CrossedSpanRel.oneCell_comp φ ψ)
/-- Canonical inclusion `G ⥤ CrossedSpanCat e uG gBase hgBase`. -/
@[implicit_reducible] def inr : G ⥤ CrossedSpanCat e uG gBase hgBase where
  obj X := CategoryTheory.Quotient.mk ((Paths.of (CrossedSpanQuiver e uG gBase)).obj
    ⟨⟨e (gBase X), e (gBase X), 𝟙 (e (gBase X))⟩⟩)
  map f := Quot.mk _
    ((Paths.of (CrossedSpanQuiver e uG gBase)).map (crossedSpanArrowLeg e uG gBase f))
  map_id X := CategoryTheory.Quotient.sound _ (CrossedSpanRel.leg_id X)
  map_comp f g := CategoryTheory.Quotient.sound _ (CrossedSpanRel.leg_comp f g)
/-- Commutativity of the pushout square for `CrossedSpanCat`. -/
theorem comm : piTwoUnionToOneCell e ⋙ inl e uG gBase hgBase = uG ⋙ inr e uG gBase hgBase := by
  refine CategoryTheory.Functor.ext (fun a ↦ by dsimp [inl, inr, piTwoUnionToOneCell]; rw [hgBase])
    fun a b u ↦ ?_
  have hs := CategoryTheory.Quotient.sound (CrossedSpanRel e uG gBase hgBase)
    (CrossedSpanRel.glue u)
  dsimp only [Functor.comp_map, inl, inr]; simp only [Functor.map_comp, eqToHom_map] at hs; exact hs
end

section Lift
variable {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
  {e : V ≃ B} {G : Type u₃} [Category.{v₃} G] {uG : PiTwoUnion V B e ⥤ G}
  {gBase : G → V} {hgBase : ∀ a : PiTwoUnion V B e, gBase (uG.obj a) = a.as}
  {D : Type*} [Category* D]
omit [Category.{v₁} V] in
/-- Object equality along `PiTwoUnion V B e` for `CrossedSpanCat.lift`. -/
lemma objEqOfComm (hgObj : ∀ X : G, uG.obj ⟨gBase X⟩ = X)
    {F₁ : OneCell B ⥤ D} {F₂ : G ⥤ D} (h : piTwoUnionToOneCell e ⋙ F₁ = uG ⋙ F₂) (X : G) :
    F₁.obj ⟨e (gBase X), e (gBase X), 𝟙 (e (gBase X))⟩ = F₂.obj X :=
  (Functor.congr_obj h ⟨gBase X⟩).trans (congrArg F₂.obj (hgObj X))
/-- Action on generating arrows of `CrossedSpanQuiver`. -/
def liftMap (hgObj : ∀ X : G, uG.obj ⟨gBase X⟩ = X)
    (F₁ : OneCell B ⥤ D) (F₂ : G ⥤ D) (h : piTwoUnionToOneCell e ⋙ F₁ = uG ⋙ F₂) :
    ∀ {M₁ M₂ : CrossedSpanQuiver e uG gBase}, (M₁ ⟶ M₂) → (F₁.obj M₁.as ⟶ F₁.obj M₂.as)
  | _, _, .ofOneCell φ => F₁.map φ
  | _, _, .ofLeg (X := X) (Y := Y) f =>
      eqToHom (objEqOfComm hgObj h X) ≫ F₂.map f ≫ eqToHom (objEqOfComm hgObj h Y).symm
@[simp] lemma liftMap_ofOneCell (hgObj : ∀ X : G, uG.obj ⟨gBase X⟩ = X)
    (F₁ : OneCell B ⥤ D) (F₂ : G ⥤ D) (h : piTwoUnionToOneCell e ⋙ F₁ = uG ⋙ F₂)
    {M₁ M₂ : OneCell B} (φ : M₁ ⟶ M₂) :
    liftMap hgObj F₁ F₂ h (crossedSpanArrowOneCell e uG gBase φ) = F₁.map φ := rfl
@[simp] lemma liftMap_ofLeg (hgObj : ∀ X : G, uG.obj ⟨gBase X⟩ = X)
    (F₁ : OneCell B ⥤ D) (F₂ : G ⥤ D) (h : piTwoUnionToOneCell e ⋙ F₁ = uG ⋙ F₂)
    {X Y : G} (f : X ⟶ Y) : liftMap hgObj F₁ F₂ h (crossedSpanArrowLeg e uG gBase f) =
      eqToHom (objEqOfComm hgObj h X) ≫ F₂.map f ≫ eqToHom (objEqOfComm hgObj h Y).symm := rfl
/-- Prefunctor on `CrossedSpanQuiver` induced by compatible functors `F₁` and `F₂`. -/
@[implicit_reducible, simps] def liftPrefunctor (hgObj : ∀ X : G, uG.obj ⟨gBase X⟩ = X)
    (F₁ : OneCell B ⥤ D) (F₂ : G ⥤ D) (h : piTwoUnionToOneCell e ⋙ F₁ = uG ⋙ F₂) :
    CrossedSpanQuiver e uG gBase ⥤q D where
  obj M := F₁.obj M.as; map arr := liftMap hgObj F₁ F₂ h arr
private lemma pathsLift_toPath (p : CrossedSpanQuiver e uG gBase ⥤q D)
    {X Y : CrossedSpanQuiver e uG gBase} (f : X ⟶ Y) :
    (Paths.lift p).map ((Paths.of (CrossedSpanQuiver e uG gBase)).map f) = p.map f :=
  Paths.lift_toPath p f
private lemma lift_eqToHom (hgObj : ∀ X : G, uG.obj ⟨gBase X⟩ = X)
    (F₁ : OneCell B ⥤ D) (F₂ : G ⥤ D) (h : piTwoUnionToOneCell e ⋙ F₁ = uG ⋙ F₂)
    {X Y : Paths (CrossedSpanQuiver e uG gBase)} (p : X = Y) :
    (Paths.lift (liftPrefunctor hgObj F₁ F₂ h)).map (eqToHom p) =
      eqToHom (congrArg (fun (Z : CrossedSpanQuiver e uG gBase) ↦ F₁.obj Z.as) p) := by
  subst p; rw [eqToHom_refl, CategoryTheory.Functor.map_id, eqToHom_refl]; rfl
lemma eqToHom_sandwich {A B C E F G : D}
    (p₁ : A = B) (p₂ : B = C) (f : C ⟶ E) (p₃ : E = F) (p₄ : F = G) :
    eqToHom p₁ ≫ (eqToHom p₂ ≫ f ≫ eqToHom p₃) ≫ eqToHom p₄ =
      eqToHom (p₁.trans p₂) ≫ f ≫ eqToHom (p₃.trans p₄) := by subst p₁ p₂ p₃ p₄; simp
/-- Universal functor `CrossedSpanCat e uG gBase hgBase ⥤ D`. -/
def lift (hgObj : ∀ X : G, uG.obj ⟨gBase X⟩ = X)
    (F₁ : OneCell B ⥤ D) (F₂ : G ⥤ D) (h : piTwoUnionToOneCell e ⋙ F₁ = uG ⋙ F₂) :
    CrossedSpanCat e uG gBase hgBase ⥤ D :=
  CategoryTheory.Quotient.lift (CrossedSpanRel e uG gBase hgBase)
    (Paths.lift (liftPrefunctor hgObj F₁ F₂ h)) <| by
    intro X Y p₁ p₂ rel; cases rel with
    | oneCell_id M => rw [pathsLift_toPath, liftPrefunctor_map, liftMap_ofOneCell, F₁.map_id]; rfl
    | oneCell_comp φ ψ =>
      rw [Functor.map_comp, pathsLift_toPath, pathsLift_toPath, pathsLift_toPath,
        liftPrefunctor_map, liftPrefunctor_map, liftPrefunctor_map,
        liftMap_ofOneCell, liftMap_ofOneCell, liftMap_ofOneCell, F₁.map_comp]; rfl
    | leg_id X => rw [pathsLift_toPath, liftPrefunctor_map, liftMap_ofLeg, F₂.map_id]; simp; rfl
    | leg_comp f g =>
      rw [Functor.map_comp, pathsLift_toPath, pathsLift_toPath, pathsLift_toPath,
        liftPrefunctor_map, liftPrefunctor_map, liftPrefunctor_map,
        liftMap_ofLeg, liftMap_ofLeg, liftMap_ofLeg, F₂.map_comp]
      simp only [Paths.lift, Paths.of, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    | glue u =>
      rw [Functor.map_comp, Functor.map_comp, lift_eqToHom, lift_eqToHom, pathsLift_toPath,
        pathsLift_toPath, liftPrefunctor_map, liftPrefunctor_map, liftMap_ofOneCell, liftMap_ofLeg]
      have h' := Functor.congr_hom h u; simp only [Functor.comp_map] at h'
      dsimp only [Paths.lift, Paths.of, liftPrefunctor, piTwoUnionToOneCell] at h' ⊢
      rw [h']; exact (eqToHom_sandwich (D := D) _ _ _ _ _).symm
/-- Left leg compatibility of `CrossedSpanCat.lift`. -/
theorem inl_comp_lift (hgObj : ∀ X : G, uG.obj ⟨gBase X⟩ = X)
    (F₁ : OneCell B ⥤ D) (F₂ : G ⥤ D) (h : piTwoUnionToOneCell e ⋙ F₁ = uG ⋙ F₂) :
    inl e uG gBase hgBase ⋙ lift hgObj F₁ F₂ h = F₁ := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun M₁ M₂ φ ↦ ?_
  change (Paths.lift (liftPrefunctor hgObj F₁ F₂ h)).map
    ((Paths.of (CrossedSpanQuiver e uG gBase)).map (crossedSpanArrowOneCell e uG gBase φ)) =
    eqToHom _ ≫ F₁.map φ ≫ eqToHom _
  rw [pathsLift_toPath, liftPrefunctor_map, liftMap_ofOneCell]
  change F₁.map φ = eqToHom (rfl : F₁.obj M₁ = F₁.obj M₁) ≫ F₁.map φ ≫
    eqToHom (rfl : F₁.obj M₂ = F₁.obj M₂); simp
/-- Right leg compatibility of `CrossedSpanCat.lift`. -/
theorem inr_comp_lift (hgObj : ∀ X : G, uG.obj ⟨gBase X⟩ = X)
    (F₁ : OneCell B ⥤ D) (F₂ : G ⥤ D) (h : piTwoUnionToOneCell e ⋙ F₁ = uG ⋙ F₂) :
    inr e uG gBase hgBase ⋙ lift hgObj F₁ F₂ h = F₂ := by
  refine CategoryTheory.Functor.ext (fun X ↦ objEqOfComm hgObj h X) fun X Y f ↦ ?_
  change (Paths.lift (liftPrefunctor hgObj F₁ F₂ h)).map
    ((Paths.of (CrossedSpanQuiver e uG gBase)).map (crossedSpanArrowLeg e uG gBase f)) =
    eqToHom _ ≫ F₂.map f ≫ eqToHom _
  rw [pathsLift_toPath, liftPrefunctor_map, liftMap_ofLeg]; rfl
/-- Uniqueness of the universal functor out of `CrossedSpanCat`. -/
theorem lift_unique (hgObj : ∀ X : G, uG.obj ⟨gBase X⟩ = X)
    (F₁ : OneCell B ⥤ D) (F₂ : G ⥤ D) (h : piTwoUnionToOneCell e ⋙ F₁ = uG ⋙ F₂)
    (K : CrossedSpanCat e uG gBase hgBase ⥤ D)
    (h₁ : inl e uG gBase hgBase ⋙ K = F₁) (h₂ : inr e uG gBase hgBase ⋙ K = F₂) :
    K = lift hgObj F₁ F₂ h := by
  apply CategoryTheory.Quotient.lift_unique'
  refine Paths.ext_functor (funext fun (x : Paths (CrossedSpanQuiver e uG gBase)) ↦
    Functor.congr_obj h₁ (x : CrossedSpanQuiver e uG gBase).as) fun M₁ M₂ arr ↦ ?_
  cases arr with
  | ofOneCell φ =>
    have hk := Functor.congr_hom h₁ φ; simp only [Functor.comp_map] at hk
    change K.map ((inl e uG gBase hgBase).map φ) = _; rw [hk]
    change eqToHom _ ≫ F₁.map φ ≫ eqToHom _ = eqToHom _ ≫
      (Paths.lift (liftPrefunctor hgObj F₁ F₂ h)).map
        ((Paths.of (CrossedSpanQuiver e uG gBase)).map (crossedSpanArrowOneCell e uG gBase φ)) ≫
      eqToHom _
    rw [pathsLift_toPath, liftPrefunctor_map, liftMap_ofOneCell]; rfl
  | ofLeg f =>
    have hk := Functor.congr_hom h₂ f; simp only [Functor.comp_map] at hk
    change K.map ((inr e uG gBase hgBase).map f) = _; rw [hk]
    change eqToHom _ ≫ F₂.map f ≫ eqToHom _ = eqToHom _ ≫
      (Paths.lift (liftPrefunctor hgObj F₁ F₂ h)).map
        ((Paths.of (CrossedSpanQuiver e uG gBase)).map (crossedSpanArrowLeg e uG gBase f)) ≫
      eqToHom _
    rw [pathsLift_toPath, liftPrefunctor_map, liftMap_ofLeg]
    exact (eqToHom_sandwich (D := D) _ _ _ _ _).symm
/-- Extensionality for functors out of `CrossedSpanCat`. -/
theorem functor_ext (hgObj : ∀ X : G, uG.obj ⟨gBase X⟩ = X)
    {K₁ K₂ : CrossedSpanCat e uG gBase hgBase ⥤ D}
    (h₁ : inl e uG gBase hgBase ⋙ K₁ = inl e uG gBase hgBase ⋙ K₂)
    (h₂ : inr e uG gBase hgBase ⋙ K₁ = inr e uG gBase hgBase ⋙ K₂) : K₁ = K₂ := by
  have hcomm : piTwoUnionToOneCell e ⋙ (inl e uG gBase hgBase ⋙ K₂) =
      uG ⋙ (inr e uG gBase hgBase ⋙ K₂) := by rw [← Functor.assoc, ← Functor.assoc, comm]
  exact (lift_unique hgObj _ _ hcomm K₁ h₁ h₂).trans (lift_unique hgObj _ _ hcomm K₂ rfl rfl).symm
end Lift
end CrossedSpanCat
private lemma crossedSpanCat_isPushout {V : Type w} [Category.{w} V] {B : Type w}
    [Bicategory.{w, w} B] (e : V ≃ B) {G : Type w} [Category.{w} G]
    (uG : PiTwoUnion V B e ⥤ G) (gBase : G → V)
    (hgBase : ∀ a : PiTwoUnion V B e, gBase (uG.obj a) = a.as)
    (hgObj : ∀ X : G, uG.obj ⟨gBase X⟩ = X) :
    IsPushout (piTwoUnionToOneCell e).toCatHom uG.toCatHom
      (CrossedSpanCat.inl e uG gBase hgBase).toCatHom
      (CrossedSpanCat.inr e uG gBase hgBase).toCatHom := by
  refine IsPushout.of_isColimit'
    ⟨congrArg Functor.toCatHom (CrossedSpanCat.comm e uG gBase hgBase)⟩
    (Limits.PushoutCocone.IsColimit.mk _
      (fun s ↦ (CrossedSpanCat.lift hgObj s.inl.toFunctor s.inr.toFunctor
        (congrArg Cat.Hom.toFunctor s.condition)).toCatHom)
      (fun s ↦ Cat.Hom.ext (CrossedSpanCat.inl_comp_lift hgObj _ _ _))
      (fun s ↦ Cat.Hom.ext (CrossedSpanCat.inr_comp_lift hgObj _ _ _))
      (fun s m hm₁ hm₂ ↦ Cat.Hom.ext (CrossedSpanCat.lift_unique hgObj _ _ _ m.toFunctor
        (congrArg Cat.Hom.toFunctor hm₁) (congrArg Cat.Hom.toFunctor hm₂))))
end SpanPushout

section CrossedAndOpCrossedSquares
/-- Every object of `PiTwoGrothendieck Φ` is in the image of `piTwoUnionToGrothendieck Φ`. -/
lemma grothendieck_obj_eq {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
    {e : V ≃ B} {Φ : PiTwoIndexing V B e} (X : PiTwoGrothendieck Φ) :
    (piTwoUnionToGrothendieck Φ).obj ⟨X.base⟩ = X := by
  rcases X with ⟨b, u⟩; cases Unit.ext () u; rfl
/-- Every object of `PiTwoOpGrothendieck Ψ` is in the image of `piTwoUnionToOpGrothendieck Ψ`. -/
lemma opGrothendieck_obj_eq {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
    {e : V ≃ B} {Ψ : PiTwoOpindexing V B e} (X : PiTwoOpGrothendieck Ψ) :
    (piTwoUnionToOpGrothendieck Ψ).obj ⟨X.unop.base.unop⟩ = X := by
  rcases X with ⟨⟨⟨b⟩, u⟩⟩; cases Unit.ext () u; rfl
/-- Vertex quiver for the pushout category `CrossedSquareCat e Φ`. -/
abbrev CrossedPushoutQuiver {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) (Φ : PiTwoIndexing V B e) : Type (max u₂ v₂) :=
  CrossedSpanQuiver e (piTwoUnionToGrothendieck Φ) Grothendieck.base
/-- The genuine pushout category `∫_{B*} Φ ⊔_π B₁`. -/
abbrev CrossedSquareCat {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) (Φ : PiTwoIndexing V B e) : Type (max u₂ v₂) :=
  CrossedSpanCat e (piTwoUnionToGrothendieck Φ) Grothendieck.base (fun _ ↦ rfl)
/-- The dual pushout category `(∫_{B*ᵒᵖ} Ψ)ᵒᵖ ⊔_π B₁`. -/
abbrev OpCrossedSquareCat {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
    (e : V ≃ B) (Ψ : PiTwoOpindexing V B e) : Type (max u₂ v₂) :=
  CrossedSpanCat e (piTwoUnionToOpGrothendieck Ψ) (fun X ↦ X.unop.base.unop) (fun _ ↦ rfl)

section
variable {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B]
  (e : V ≃ B) (Φ : PiTwoIndexing V B e) (Ψ : PiTwoOpindexing V B e)
/-- Canonical functor `B₁ ⥤ CrossedSquareCat e Φ`. -/
abbrev oneCellToCrossed : OneCell B ⥤ CrossedSquareCat e Φ :=
  CrossedSpanCat.inl e (piTwoUnionToGrothendieck Φ) Grothendieck.base (fun _ ↦ rfl)
/-- Canonical functor `∫_{B*} Φ ⥤ CrossedSquareCat e Φ`. -/
abbrev grothendieckToCrossed : PiTwoGrothendieck Φ ⥤ CrossedSquareCat e Φ :=
  CrossedSpanCat.inr e (piTwoUnionToGrothendieck Φ) Grothendieck.base (fun _ ↦ rfl)
/-- Commutativity of the pushout square for `CrossedSquareCat e Φ`. -/
theorem piTwoUnionToOneCell_comp_oneCellToCrossed :
    piTwoUnionToOneCell e ⋙ oneCellToCrossed e Φ =
      piTwoUnionToGrothendieck Φ ⋙ grothendieckToCrossed e Φ :=
  CrossedSpanCat.comm e (piTwoUnionToGrothendieck Φ) Grothendieck.base (fun _ ↦ rfl)
/-- Universal functor `CrossedSquareCat e Φ ⥤ D`. -/
def CrossedSquareCat.pushoutLift {D : Type*} [Category* D]
    (F₁ : OneCell B ⥤ D) (F₂ : PiTwoGrothendieck Φ ⥤ D)
    (h : piTwoUnionToOneCell e ⋙ F₁ = piTwoUnionToGrothendieck Φ ⋙ F₂) :
    CrossedSquareCat e Φ ⥤ D := CrossedSpanCat.lift (fun X ↦ grothendieck_obj_eq X) F₁ F₂ h
/-- Left leg compatibility of `CrossedSquareCat.pushoutLift`. -/
@[simp] theorem CrossedSquareCat.oneCellToCrossed_comp_pushoutLift {D : Type*} [Category* D]
    (F₁ : OneCell B ⥤ D) (F₂ : PiTwoGrothendieck Φ ⥤ D)
    (h : piTwoUnionToOneCell e ⋙ F₁ = piTwoUnionToGrothendieck Φ ⋙ F₂) :
    oneCellToCrossed e Φ ⋙ CrossedSquareCat.pushoutLift e Φ F₁ F₂ h = F₁ :=
  CrossedSpanCat.inl_comp_lift _ _ _ _
/-- Right leg compatibility of `CrossedSquareCat.pushoutLift`. -/
@[simp] theorem CrossedSquareCat.grothendieckToCrossed_comp_pushoutLift {D : Type*} [Category* D]
    (F₁ : OneCell B ⥤ D) (F₂ : PiTwoGrothendieck Φ ⥤ D)
    (h : piTwoUnionToOneCell e ⋙ F₁ = piTwoUnionToGrothendieck Φ ⋙ F₂) :
    grothendieckToCrossed e Φ ⋙ CrossedSquareCat.pushoutLift e Φ F₁ F₂ h = F₂ :=
  CrossedSpanCat.inr_comp_lift _ _ _ _
/-- Canonical functor `B₁ ⥤ OpCrossedSquareCat e Ψ`. -/
abbrev oneCellToOpCrossed : OneCell B ⥤ OpCrossedSquareCat e Ψ :=
  CrossedSpanCat.inl e (piTwoUnionToOpGrothendieck Ψ) (fun X ↦ X.unop.base.unop) (fun _ ↦ rfl)
/-- Canonical functor `(∫_{B*ᵒᵖ} Ψ)ᵒᵖ ⥤ OpCrossedSquareCat e Ψ`. -/
abbrev opGrothendieckToOpCrossed : PiTwoOpGrothendieck Ψ ⥤ OpCrossedSquareCat e Ψ :=
  CrossedSpanCat.inr e (piTwoUnionToOpGrothendieck Ψ) (fun X ↦ X.unop.base.unop) (fun _ ↦ rfl)
/-- Commutativity of the pushout square for `OpCrossedSquareCat e Ψ`. -/
theorem piTwoUnionToOneCell_comp_oneCellToOpCrossed :
    piTwoUnionToOneCell e ⋙ oneCellToOpCrossed e Ψ =
      piTwoUnionToOpGrothendieck Ψ ⋙ opGrothendieckToOpCrossed e Ψ :=
  CrossedSpanCat.comm e (piTwoUnionToOpGrothendieck Ψ) (fun X ↦ X.unop.base.unop) (fun _ ↦ rfl)
/-- Universal functor `OpCrossedSquareCat e Ψ ⥤ D`. -/
def OpCrossedSquareCat.pushoutLift {D : Type*} [Category* D]
    (F₁ : OneCell B ⥤ D) (F₂ : PiTwoOpGrothendieck Ψ ⥤ D)
    (h : piTwoUnionToOneCell e ⋙ F₁ = piTwoUnionToOpGrothendieck Ψ ⋙ F₂) :
    OpCrossedSquareCat e Ψ ⥤ D := CrossedSpanCat.lift (fun X ↦ opGrothendieck_obj_eq X) F₁ F₂ h
/-- Left leg compatibility of `OpCrossedSquareCat.pushoutLift`. -/
@[simp] theorem OpCrossedSquareCat.oneCellToOpCrossed_comp_pushoutLift {D : Type*} [Category* D]
    (F₁ : OneCell B ⥤ D) (F₂ : PiTwoOpGrothendieck Ψ ⥤ D)
    (h : piTwoUnionToOneCell e ⋙ F₁ = piTwoUnionToOpGrothendieck Ψ ⋙ F₂) :
    oneCellToOpCrossed e Ψ ⋙ OpCrossedSquareCat.pushoutLift e Ψ F₁ F₂ h = F₁ :=
  CrossedSpanCat.inl_comp_lift _ _ _ _
/-- Right leg compatibility of `OpCrossedSquareCat.pushoutLift`. -/
@[simp] theorem OpCrossedSquareCat.opGrothendieckToOpCrossed_comp_pushoutLift {D : Type*}
    [Category* D] (F₁ : OneCell B ⥤ D) (F₂ : PiTwoOpGrothendieck Ψ ⥤ D)
    (h : piTwoUnionToOneCell e ⋙ F₁ = piTwoUnionToOpGrothendieck Ψ ⋙ F₂) :
    opGrothendieckToOpCrossed e Ψ ⋙ OpCrossedSquareCat.pushoutLift e Ψ F₁ F₂ h = F₂ :=
  CrossedSpanCat.inr_comp_lift _ _ _ _
end

/-- `CrossedSquareCat e Φ` is a pushout in `Cat.{w, w}`. -/
theorem crossedSquareCat_isPushout {V : Type w} [Category.{w} V] {B : Type w}
    [Bicategory.{w, w} B] (e : V ≃ B) (Φ : PiTwoIndexing V B e) :
    IsPushout (piTwoUnionToOneCell e).toCatHom (piTwoUnionToGrothendieck Φ).toCatHom
      (oneCellToCrossed e Φ).toCatHom (grothendieckToCrossed e Φ).toCatHom :=
  crossedSpanCat_isPushout e (piTwoUnionToGrothendieck Φ) Grothendieck.base (fun _ ↦ rfl)
    (fun X ↦ grothendieck_obj_eq X)
/-- Canonical isomorphism `Cat.of (CrossedSquareCat e Φ) ≅ Limits.pushout ...`. -/
noncomputable def crossedSquareCatIsoPushout {V : Type w} [Category.{w} V] {B : Type w}
    [Bicategory.{w, w} B] (e : V ≃ B) (Φ : PiTwoIndexing V B e) :
    Cat.of (CrossedSquareCat e Φ) ≅
      Limits.pushout (piTwoUnionToOneCell e).toCatHom (piTwoUnionToGrothendieck Φ).toCatHom :=
  (crossedSquareCat_isPushout e Φ).isoPushout
/-- `OpCrossedSquareCat e Ψ` is a pushout in `Cat.{w, w}`. -/
theorem opCrossedSquareCat_isPushout {V : Type w} [Category.{w} V] {B : Type w}
    [Bicategory.{w, w} B] (e : V ≃ B) (Ψ : PiTwoOpindexing V B e) :
    IsPushout (piTwoUnionToOneCell e).toCatHom (piTwoUnionToOpGrothendieck Ψ).toCatHom
      (oneCellToOpCrossed e Ψ).toCatHom (opGrothendieckToOpCrossed e Ψ).toCatHom :=
  crossedSpanCat_isPushout e (piTwoUnionToOpGrothendieck Ψ)
    (fun X ↦ X.unop.base.unop) (fun _ ↦ rfl) (fun X ↦ opGrothendieck_obj_eq X)
/-- Canonical isomorphism `Cat.of (OpCrossedSquareCat e Ψ) ≅ Limits.pushout ...`. -/
noncomputable def opCrossedSquareCatIsoPushout {V : Type w} [Category.{w} V] {B : Type w}
    [Bicategory.{w, w} B] (e : V ≃ B) (Ψ : PiTwoOpindexing V B e) :
    Cat.of (OpCrossedSquareCat e Ψ) ≅
      Limits.pushout (piTwoUnionToOneCell e).toCatHom (piTwoUnionToOpGrothendieck Ψ).toCatHom :=
  (opCrossedSquareCat_isPushout e Ψ).isoPushout
end CrossedAndOpCrossedSquares

end Papers.arxiv_2310_18673
