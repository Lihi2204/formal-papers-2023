/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2310_18673.PushoutGrothendieck

import Mathlib.CategoryTheory.Endomorphism

/-!
# Normal-Form Categories for Pushouts of `π₂`-Indexings

Builds the generic normal-form category `CrossedNormalBase`, its specializations
`CrossedNormalCat e Φ` and `OpCrossedNormalCat e Ψ`, their explicit isomorphisms with
`CrossedSquareCat e Φ` and `OpCrossedSquareCat e Ψ`, faithfulness, frame extractors, and
canonical morphism decompositions (Section 4 of Orendain–Maldonado-Herrera, `arXiv:2310.18673`).

## Main declarations

- `CrossedNormalPreHom`, `CrossedNormalBaseRel`, `CrossedNormalBase`,
  `CrossedNormalBase.cToNormal`, `CrossedNormalBase.gToNormal`, `CrossedNormalBase.lift`,
  `CrossedNormalBase.functor_ext`, `CrossedNormalBase.functor_ext_op`
- `fwdEndEquiv`, `CrossedNormalCat`, `crossedToNormal`, `normalToCrossed`,
  `crossedToNormal_comp_normalToCrossed`, `normalToCrossed_comp_crossedToNormal`,
  `crossedSquareCatToOneCellOption`, `crossedSquareCatFrameHom`,
  `oneCellToCrossed_exists_of_leftFrame`, `crossedSquareCat_cases`
- `bwdEndEquiv`, `OpCrossedNormalBase`, `OpCrossedNormalCat`, `opCrossedToNormal`,
  `normalToOpCrossed`, `opCrossedToNormal_comp_normalToOpCrossed`,
  `normalToOpCrossed_comp_opCrossedToNormal`, `opCrossedSquareCat_cases`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_18673

open CategoryTheory

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

section CrossedNormalBase

/-- Pre-morphisms in the generic normal-form category. -/
abbrev CrossedNormalPreHom {V : Type u₁} [Category.{v₁} V] {C : Type u₂} [Category.{w} C]
    (cObj : V → C) (M₁ M₂ : C) : Type (max u₁ v₁ w) :=
  (M₁ ⟶ M₂) ⊕ Σ (a b : V), (M₁ ⟶ cObj a) × (a ⟶ b) × (cObj b ⟶ M₂)

/-- Generating relation on `CrossedNormalPreHom cObj M₁ M₂`. -/
inductive CrossedNormalBaseRel {V : Type u₁} [Category.{v₁} V] {C : Type u₂} [Category.{w} C]
    (Φ : V ⥤ CommMonCat.{w}) (cObj : V → C)
    (endEquiv : ∀ a : V, (Φ.obj a : Type w) ≃* End (cObj a)) (M₁ M₂ : C) :
    CrossedNormalPreHom cObj M₁ M₂ → CrossedNormalPreHom cObj M₁ M₂ → Prop
  | inl_comp (a : V) (φUp : M₁ ⟶ cObj a) (φDown : cObj a ⟶ M₂) :
      CrossedNormalBaseRel Φ cObj endEquiv M₁ M₂
        (.inl (φUp ≫ φDown)) (.inr ⟨a, a, φUp, 𝟙 a, φDown⟩)
  | slide (a b : V) (φUp : M₁ ⟶ cObj a) (θ : Φ.obj a) (f : a ⟶ b) (φDown : cObj b ⟶ M₂) :
      CrossedNormalBaseRel Φ cObj endEquiv M₁ M₂
        (.inr ⟨a, b, φUp ≫ (endEquiv a θ).asHom, f, φDown⟩)
        (.inr ⟨a, b, φUp, f, (endEquiv b (Φ.map f θ)).asHom ≫ φDown⟩)

/-- Generic normal-form category parameterizing both `CrossedNormalCat` and (via opposite)
`OpCrossedNormalCat`. -/
@[ext, nolint unusedArguments]
structure CrossedNormalBase {V : Type u₁} [Category.{v₁} V] {C : Type u₂} [Category.{w} C]
    (Φ : V ⥤ CommMonCat.{w}) (cObj : V → C)
    (endEquiv : ∀ a : V, (Φ.obj a : Type w) ≃* End (cObj a)) : Type u₂ where
  /-- Underlying object of `C`. -/
  as : C

namespace CrossedNormalBase
section Core
variable {V : Type u₁} [Category.{v₁} V] {C : Type u₂} [Category.{w} C]
  {Φ : V ⥤ CommMonCat.{w}} {cObj : V → C}
  {endEquiv : ∀ a : V, (Φ.obj a : Type w) ≃* End (cObj a)}
private lemma symm_toEnd (a : V) (θ : Φ.obj a) :
    (endEquiv a).symm (End.of (endEquiv a θ).asHom) = θ := (endEquiv a).symm_apply_apply θ
private lemma end_symm_hom (a : V) (φ : cObj a ⟶ cObj a) :
    (endEquiv a ((endEquiv a).symm (End.of φ))).asHom = φ := by rw [MulEquiv.apply_symm_apply]
private lemma end_mul_hom (a : V) (θ₁ θ₂ : Φ.obj a) :
    (endEquiv a (θ₁ * θ₂)).asHom = (endEquiv a θ₁).asHom ≫ (endEquiv a θ₂).asHom := by
  rw [mul_comm θ₁ θ₂, map_mul, End.mul_asHom]
/-- Canonical object `⟨a, ()⟩` in `Grothendieck (Φ ⋙ singleObjFunctor)`. -/
abbrev grothMk (Φ : V ⥤ CommMonCat.{w}) (a : V) : Grothendieck (Φ ⋙ singleObjFunctor) := ⟨a, ()⟩
/-- Construct a morphism `grothMk Φ a ⟶ grothMk Φ b` in `Grothendieck (Φ ⋙ singleObjFunctor)`. -/
abbrev grothHom {Φ : V ⥤ CommMonCat.{w}} {a b : V} (f : a ⟶ b) (φ : Φ.obj b) :
    grothMk Φ a ⟶ grothMk Φ b := ⟨f, φ⟩
/-- Identity in `Grothendieck (Φ ⋙ singleObjFunctor)` written with `grothHom`. -/
lemma groth_id_mk (a : V) : grothHom (Φ := Φ) (𝟙 a) 1 = 𝟙 (grothMk Φ a) := by
  refine Grothendieck.ext _ _ rfl ?_
  simp only [grothHom, grothMk, Grothendieck.id_base, Grothendieck.id_fiber, eqToHom_refl,
    Functor.comp_map, singleObjFunctor_map, Functor.toCatHom_toFunctor]
  dsimp only [SingleObj.mapHom]
  change 𝟙 (SingleObj.star (Φ.obj a)) ≫ ((1 : (Φ.obj a : Type w)) :
    SingleObj.star (Φ.obj a) ⟶ SingleObj.star (Φ.obj a)) = 𝟙 (SingleObj.star (Φ.obj a))
  rw [Category.id_comp, SingleObj.id_as_one]
/-- Composition in `Grothendieck (Φ ⋙ singleObjFunctor)` written with `grothHom`. -/
lemma groth_comp_mk {a b c : V} (f : a ⟶ b) (φ : Φ.obj b) (g : b ⟶ c) (ψ : Φ.obj c) :
    grothHom (Φ := Φ) f φ ≫ grothHom g ψ = grothHom (f ≫ g) (Φ.map g φ * ψ) := by
  refine Grothendieck.ext _ _ rfl ?_
  simp only [grothHom, grothMk, Grothendieck.comp_base, Grothendieck.comp_fiber, Functor.comp_obj,
    Functor.comp_map, singleObjFunctor_obj, singleObjFunctor_map, Cat.of_α,
    Functor.toCatHom_toFunctor, eqToHom_refl]; dsimp only [SingleObj.mapHom]
  change 𝟙 (SingleObj.star (Φ.obj c)) ≫ 𝟙 (SingleObj.star (Φ.obj c)) ≫
    ((Φ.map g) φ : SingleObj.star (Φ.obj c) ⟶ SingleObj.star (Φ.obj c)) ≫ ψ =
    (Φ.map g φ * ψ : SingleObj.star (Φ.obj c) ⟶ SingleObj.star (Φ.obj c))
  rw [Category.id_comp, Category.id_comp, SingleObj.comp_as_mul, mul_comm]

section WithFact
variable [hEq : Fact (∀ {a b : V}, (cObj a ⟶ cObj b) → a = b)]
/-- Composition of pre-morphisms in `CrossedNormalBase`. -/
def compPre {M₁ M₂ M₃ : CrossedNormalBase Φ cObj endEquiv} :
    CrossedNormalPreHom cObj M₁.as M₂.as → CrossedNormalPreHom cObj M₂.as M₃.as →
      CrossedNormalPreHom cObj M₁.as M₃.as
  | .inl φ, .inl ψ => .inl (φ ≫ ψ)
  | .inl φ, .inr ⟨a, b, ψUp, f, ψDown⟩ => .inr ⟨a, b, φ ≫ ψUp, f, ψDown⟩
  | .inr ⟨a, b, φUp, f, φDown⟩, .inl ψ => .inr ⟨a, b, φUp, f, φDown ≫ ψ⟩
  | .inr ⟨a, b, φUp, f, φDown⟩, .inr ⟨c, d, ψUp, g, ψDown⟩ =>
      let hbc : b = c := hEq.out (φDown ≫ ψUp)
      let θ : Φ.obj c := (endEquiv c).symm (End.of (eqToHom (by rw [hbc]) ≫ φDown ≫ ψUp))
      .inr ⟨a, d, φUp, f ≫ eqToHom hbc ≫ g, (endEquiv d (Φ.map g θ)).asHom ≫ ψDown⟩
/-- Simplified form of `compPre` when middle endpoints coincide. -/
lemma compPre_inr_inr_subst {M₁ M₂ M₃ : CrossedNormalBase Φ cObj endEquiv}
    {a b d : V} (φUp : M₁.as ⟶ cObj a) (f : a ⟶ b) (φDown : cObj b ⟶ M₂.as)
    (ψUp : M₂.as ⟶ cObj b) (g : b ⟶ d) (ψDown : cObj d ⟶ M₃.as)
    {θ : Φ.obj b} (hθ : φDown ≫ ψUp = (endEquiv b θ).asHom) :
    compPre (M₁ := M₁) (M₂ := M₂) (M₃ := M₃)
        (.inr ⟨a, b, φUp, f, φDown⟩) (.inr ⟨b, d, ψUp, g, ψDown⟩) =
      .inr ⟨a, d, φUp, f ≫ g, (endEquiv d (Φ.map g θ)).asHom ≫ ψDown⟩ := by
  dsimp [compPre]; simp only [Category.id_comp, hθ, symm_toEnd]
/-- `compPre` respects `CrossedNormalBaseRel` on the left. -/
lemma compPre_respects_left {M₁ M₂ M₃ : CrossedNormalBase Φ cObj endEquiv}
    {x₁ x₂ : CrossedNormalPreHom cObj M₁.as M₂.as}
    (h : CrossedNormalBaseRel Φ cObj endEquiv M₁.as M₂.as x₁ x₂)
    (y : CrossedNormalPreHom cObj M₂.as M₃.as) :
    Quot.mk (CrossedNormalBaseRel Φ cObj endEquiv M₁.as M₃.as) (compPre (M₁ := M₁) x₁ y) =
      Quot.mk (CrossedNormalBaseRel Φ cObj endEquiv M₁.as M₃.as) (compPre (M₁ := M₁) x₂ y) := by
  cases h with
  | inl_comp a φUp φDown =>
    rcases y with ψ | ⟨b, c, ψUp, g, ψDown⟩
    · dsimp [compPre]; rw [Category.assoc]; exact Quot.sound (.inl_comp a φUp (φDown ≫ ψ))
    · have hbc : a = b := hEq.out (φDown ≫ ψUp); subst hbc
      set θ := (endEquiv a).symm (End.of (φDown ≫ ψUp))
      have hθ : φDown ≫ ψUp = (endEquiv a θ).asHom := (end_symm_hom a _).symm
      rw [compPre_inr_inr_subst φUp (𝟙 a) φDown ψUp g ψDown hθ]
      dsimp [compPre]; rw [Category.assoc, hθ, Category.id_comp]
      exact Quot.sound (.slide a c φUp θ g ψDown)
  | slide a b φUp θ f φDown =>
    rcases y with ψ | ⟨c, d, ψUp, g, ψDown⟩
    · dsimp [compPre]; rw [Category.assoc]; exact Quot.sound (.slide a b φUp θ f (φDown ≫ ψ))
    · have hbc : b = c := hEq.out (φDown ≫ ψUp); subst hbc
      set η := (endEquiv b).symm (End.of (φDown ≫ ψUp))
      have hη : φDown ≫ ψUp = (endEquiv b η).asHom := (end_symm_hom b _).symm
      have hmid : ((endEquiv b (Φ.map f θ)).asHom ≫ φDown) ≫ ψUp =
          (endEquiv b (Φ.map f θ * η)).asHom := by rw [Category.assoc, hη, end_mul_hom]
      rw [compPre_inr_inr_subst (φUp ≫ (endEquiv a θ).asHom) f φDown ψUp g ψDown hη,
        compPre_inr_inr_subst φUp f ((endEquiv b (Φ.map f θ)).asHom ≫ φDown) ψUp g ψDown hmid,
        show Φ.map g (Φ.map f θ * η) = Φ.map (f ≫ g) θ * Φ.map g η by simp [map_mul, Φ.map_comp],
        end_mul_hom, Category.assoc]
      exact Quot.sound (.slide a d φUp θ (f ≫ g) ((endEquiv d (Φ.map g η)).asHom ≫ ψDown))
/-- `compPre` respects `CrossedNormalBaseRel` on the right. -/
lemma compPre_respects_right {M₁ M₂ M₃ : CrossedNormalBase Φ cObj endEquiv}
    (x : CrossedNormalPreHom cObj M₁.as M₂.as) {y₁ y₂ : CrossedNormalPreHom cObj M₂.as M₃.as}
    (h : CrossedNormalBaseRel Φ cObj endEquiv M₂.as M₃.as y₁ y₂) :
    Quot.mk (CrossedNormalBaseRel Φ cObj endEquiv M₁.as M₃.as) (compPre (M₁ := M₁) x y₁) =
      Quot.mk (CrossedNormalBaseRel Φ cObj endEquiv M₁.as M₃.as) (compPre (M₁ := M₁) x y₂) := by
  cases h with
  | inl_comp b ψUp ψDown =>
    rcases x with φ | ⟨a, c, φUp, f, φDown⟩
    · dsimp [compPre]; rw [← Category.assoc]; exact Quot.sound (.inl_comp b (φ ≫ ψUp) ψDown)
    · have hcb : c = b := hEq.out (φDown ≫ ψUp); subst hcb
      set η := (endEquiv c).symm (End.of (φDown ≫ ψUp))
      have hη : φDown ≫ ψUp = (endEquiv c η).asHom := (end_symm_hom c _).symm
      rw [compPre_inr_inr_subst φUp f φDown ψUp (𝟙 c) ψDown hη]
      dsimp [compPre]; simp [← Category.assoc, hη]
  | slide b c ψUp θ g ψDown =>
    rcases x with φ | ⟨a, d, φUp, f, φDown⟩
    · dsimp [compPre]; rw [← Category.assoc]; exact Quot.sound (.slide b c (φ ≫ ψUp) θ g ψDown)
    · have hdb : d = b := hEq.out (φDown ≫ ψUp); subst hdb
      set η := (endEquiv d).symm (End.of (φDown ≫ ψUp))
      have hη : φDown ≫ ψUp = (endEquiv d η).asHom := (end_symm_hom d _).symm
      have hmid : φDown ≫ (ψUp ≫ (endEquiv d θ).asHom) = (endEquiv d (η * θ)).asHom := by
        rw [← Category.assoc, hη, end_mul_hom]
      rw [compPre_inr_inr_subst φUp f φDown (ψUp ≫ (endEquiv d θ).asHom) g ψDown hmid,
        compPre_inr_inr_subst φUp f φDown ψUp g ((endEquiv c (Φ.map g θ)).asHom ≫ ψDown) hη,
        MonoidHom.map_mul, end_mul_hom, Category.assoc]
/-- Associativity of `compPre` on pre-morphisms. -/
lemma compPre_assoc {M₁ M₂ M₃ M₄ : CrossedNormalBase Φ cObj endEquiv}
    (x : CrossedNormalPreHom cObj M₁.as M₂.as) (y : CrossedNormalPreHom cObj M₂.as M₃.as)
    (z : CrossedNormalPreHom cObj M₃.as M₄.as) :
    compPre (M₁ := M₁) (compPre (M₁ := M₁) x y) z =
      compPre (M₁ := M₁) x (compPre (M₁ := M₂) y z) := by
  rcases x with φ | ⟨a, b, φUp, f, φDown⟩ <;> rcases y with ψ | ⟨c, d, ψUp, g, ψDown⟩ <;>
    rcases z with χ | ⟨p, q, χUp, h, χDown⟩
  · simp [compPre, Category.assoc]
  · simp [compPre, Category.assoc]
  · rfl
  · rfl
  · simp [compPre, Category.assoc]
  · have hbp : b = p := hEq.out ((φDown ≫ ψ) ≫ χUp); subst hbp
    dsimp [compPre]; simp [Category.assoc]
  · have hbc : b = c := hEq.out (φDown ≫ ψUp); subst hbc; dsimp [compPre]; rw [Category.assoc]
  · have hbc : b = c := hEq.out (φDown ≫ ψUp); have hdp : d = p := hEq.out (ψDown ≫ χUp)
    subst hbc hdp; set θ₁ := (endEquiv b).symm (End.of (φDown ≫ ψUp))
    set θ₂ := (endEquiv d).symm (End.of (ψDown ≫ χUp))
    have hθ₁ : φDown ≫ ψUp = (endEquiv b θ₁).asHom := (end_symm_hom b _).symm
    have hθ₂ : ψDown ≫ χUp = (endEquiv d θ₂).asHom := (end_symm_hom d _).symm
    have hmid : ((endEquiv d (Φ.map g θ₁)).asHom ≫ ψDown) ≫ χUp =
        (endEquiv d (Φ.map g θ₁ * θ₂)).asHom := by rw [Category.assoc, hθ₂, end_mul_hom]
    rw [compPre_inr_inr_subst φUp f φDown ψUp g ψDown hθ₁,
      compPre_inr_inr_subst φUp (f ≫ g) ((endEquiv d (Φ.map g θ₁)).asHom ≫ ψDown) χUp h χDown hmid,
      compPre_inr_inr_subst ψUp g ψDown χUp h χDown hθ₂, compPre_inr_inr_subst φUp f φDown ψUp
        (g ≫ h) ((endEquiv q (Φ.map h θ₂)).asHom ≫ χDown) hθ₁, Category.assoc,
      show Φ.map h (Φ.map g θ₁ * θ₂) = Φ.map (g ≫ h) θ₁ * Φ.map h θ₂ by simp [map_mul, Φ.map_comp],
      end_mul_hom, Category.assoc]
/-- Category structure on `CrossedNormalBase`. -/
@[implicit_reducible]
instance instCategory : Category.{max u₁ v₁ w} (CrossedNormalBase Φ cObj endEquiv) where
  Hom M₁ M₂ := Quot (CrossedNormalBaseRel Φ cObj endEquiv M₁.as M₂.as)
  id M := Quot.mk _ (.inl (𝟙 M.as))
  comp {M₁ M₂ M₃} f g := Quot.liftOn f (fun x ↦ Quot.liftOn g
      (fun y ↦ Quot.mk _ (compPre (M₁ := M₁) x y)) fun _ _ h ↦ compPre_respects_right x h)
    fun _ _ h ↦ Quot.inductionOn g fun y ↦ compPre_respects_left h y
  id_comp f := Quot.inductionOn f fun x ↦ by
    rcases x with φ | ⟨a, b, φUp, f, φDown⟩ <;> exact congrArg (Quot.mk _) (by simp [compPre])
  comp_id f := Quot.inductionOn f fun x ↦ by
    rcases x with φ | ⟨a, b, φUp, f, φDown⟩ <;> exact congrArg (Quot.mk _) (by simp [compPre])
  assoc f g h := Quot.inductionOn f fun x ↦ Quot.inductionOn g fun y ↦
    Quot.inductionOn h fun z ↦ congrArg (Quot.mk _) (compPre_assoc x y z)
/-- Wrap a `CrossedNormalPreHom` into a morphism of `CrossedNormalBase`. -/
abbrev homMk {M₁ M₂ : CrossedNormalBase Φ cObj endEquiv}
    (x : CrossedNormalPreHom cObj M₁.as M₂.as) : M₁ ⟶ M₂ :=
  Quot.mk (CrossedNormalBaseRel Φ cObj endEquiv M₁.as M₂.as) x
@[simp] lemma comp_mk {M₁ M₂ M₃ : CrossedNormalBase Φ cObj endEquiv}
    (x : CrossedNormalPreHom cObj M₁.as M₂.as) (y : CrossedNormalPreHom cObj M₂.as M₃.as) :
    homMk x ≫ homMk y = homMk (M₁ := M₁) (M₂ := M₃) (compPre (M₁ := M₁) x y) := rfl
/-- Inclusion functor `C ⥤ CrossedNormalBase`. -/
@[implicit_reducible] def cToNormal : C ⥤ CrossedNormalBase Φ cObj endEquiv where
  obj M := ⟨M⟩; map φ := homMk (.inl φ); map_id _ := rfl; map_comp _ _ := rfl
/-- Extract the fiber element of a morphism `grothMk Φ a ⟶ grothMk Φ b`. -/
def grothFiber {a b : V} (f : grothMk Φ a ⟶ grothMk Φ b) : Φ.obj b := f.fiber
/-- Fiber formula for composition in `Grothendieck (Φ ⋙ singleObjFunctor)`. -/
lemma groth_comp_fiber {a b c : V}
    (f : grothMk Φ a ⟶ grothMk Φ b) (g : grothMk Φ b ⟶ grothMk Φ c) :
    grothFiber (f ≫ g) = Φ.map g.base (grothFiber f) * grothFiber g := by
  simp only [grothFiber, Grothendieck.comp_fiber, Functor.comp_obj, Functor.comp_map,
    singleObjFunctor_obj, singleObjFunctor_map, Cat.of_α, Functor.toCatHom_toFunctor,
    eqToHom_refl, SingleObj.mapHom, Equiv.coe_fn_mk]
  change 𝟙 (SingleObj.star (Φ.obj c)) ≫ ((Φ.map g.base) (grothFiber f) :
    SingleObj.star (Φ.obj c) ⟶ SingleObj.star (Φ.obj c)) ≫
    (grothFiber g : SingleObj.star (Φ.obj c) ⟶ SingleObj.star (Φ.obj c)) = _
  rw [Category.id_comp, SingleObj.comp_as_mul, mul_comm (grothFiber g)]; rfl
/-- Factor a morphism in `Grothendieck (Φ ⋙ singleObjFunctor)` through the unit embedding. -/
lemma groth_eq_unit_comp {a b : V} (f : grothMk Φ a ⟶ grothMk Φ b) :
    grothHom (Φ := Φ) f.base 1 ≫ grothHom (𝟙 b) (grothFiber f) = f := by
  rw [groth_comp_mk]; refine Grothendieck.ext _ _ (Category.comp_id f.base) ?_
  simp only [grothHom, eqToHom_refl, Φ.map_id]; simp; rfl
/-- Inclusion functor `Grothendieck (Φ ⋙ singleObjFunctor) ⥤ CrossedNormalBase`. -/
@[implicit_reducible]
def gToNormal : Grothendieck (Φ ⋙ singleObjFunctor) ⥤ CrossedNormalBase Φ cObj endEquiv where
  obj X := ⟨cObj X.base⟩
  map {X Y} f := homMk (.inr ⟨X.base, Y.base, 𝟙 _, f.base, (endEquiv Y.base f.fiber).asHom⟩)
  map_id X := by
    dsimp only [Grothendieck.id_base]
    have hf : (𝟙 X : X ⟶ X).fiber = (1 : Φ.obj X.base) := by
      simp only [Grothendieck.id_fiber, eqToHom_refl]
      exact SingleObj.id_as_one (M := (Φ.obj X.base : Type w)) ()
    rw [hf]; simp only [map_one]
    have hs : homMk (M₁ := (⟨cObj X.base⟩ : CrossedNormalBase Φ cObj endEquiv))
        (M₂ := ⟨cObj X.base⟩) (.inr ⟨X.base, X.base, 𝟙 _, 𝟙 X.base, 𝟙 _⟩) =
        homMk (M₁ := ⟨cObj X.base⟩) (M₂ := ⟨cObj X.base⟩)
          (.inl (𝟙 (cObj X.base) ≫ 𝟙 (cObj X.base))) :=
      (Quot.sound (.inl_comp X.base (𝟙 (cObj X.base)) (𝟙 (cObj X.base)))).symm
    rw [Category.id_comp] at hs; exact hs
  map_comp {X Y Z} f g := by
    rcases X with ⟨a, u⟩; rcases Y with ⟨b, v⟩; rcases Z with ⟨c, w⟩
    cases Unit.ext () u; cases Unit.ext () v; cases Unit.ext () w
    dsimp only [Grothendieck.comp_base]
    change homMk (M₁ := (⟨cObj a⟩ : CrossedNormalBase Φ cObj endEquiv)) (M₂ := ⟨cObj c⟩)
        (.inr ⟨a, c, 𝟙 (cObj a), f.base ≫ g.base, (endEquiv c (grothFiber (f ≫ g))).asHom⟩) =
      homMk (M₁ := (⟨cObj a⟩ : CrossedNormalBase Φ cObj endEquiv)) (M₂ := ⟨cObj b⟩)
        (.inr ⟨a, b, 𝟙 (cObj a), f.base, (endEquiv b (grothFiber f)).asHom⟩) ≫
      homMk (M₁ := (⟨cObj b⟩ : CrossedNormalBase Φ cObj endEquiv)) (M₂ := ⟨cObj c⟩)
        (.inr ⟨b, c, 𝟙 (cObj b), g.base, (endEquiv c (grothFiber g)).asHom⟩)
    rw [groth_comp_fiber f g, end_mul_hom, comp_mk, compPre_inr_inr_subst (M₁ := ⟨cObj a⟩)
      (M₂ := ⟨cObj b⟩) (M₃ := ⟨cObj c⟩) (𝟙 (cObj a)) f.base (endEquiv b (grothFiber f)).asHom
      (𝟙 (cObj b)) g.base (endEquiv c (grothFiber g)).asHom (Category.comp_id _)]
private lemma homMk_inr_factor {M₁ M₂ : CrossedNormalBase Φ cObj endEquiv}
    {a b : V} (φUp : M₁.as ⟶ cObj a) (g : a ⟶ b) (φDown : cObj b ⟶ M₂.as) :
    homMk (.inr ⟨a, b, φUp, g, φDown⟩) =
      cToNormal.map φUp ≫ gToNormal.map (grothHom (Φ := Φ) g 1) ≫ cToNormal.map φDown := by
  dsimp [cToNormal, gToNormal]
  change homMk (.inr ⟨a, b, φUp, g, φDown⟩) = homMk (.inl φUp) ≫
    homMk (.inr ⟨a, b, 𝟙 _, g, (endEquiv b 1).asHom⟩) ≫ homMk (.inl φDown)
  rw [comp_mk, comp_mk]
  change homMk (.inr ⟨a, b, φUp, g, φDown⟩) =
    homMk (.inr ⟨a, b, φUp ≫ 𝟙 _, g, (endEquiv b 1).asHom ≫ φDown⟩)
  rw [show (endEquiv b 1).asHom = 𝟙 _ by rw [map_one]; rfl]; simp
/-- Universal functor out of `CrossedNormalBase` to a target category `D`. -/
def lift {D : Type*} [Category* D]
    (inlD : C ⥤ D) (inrD : Grothendieck (Φ ⋙ singleObjFunctor) ⥤ D)
    (hObj : ∀ a : V, inlD.obj (cObj a) = inrD.obj (grothMk Φ a))
    (hEnd : ∀ (a : V) (θ : Φ.obj a), inlD.map (endEquiv a θ).asHom =
      eqToHom (hObj a) ≫ inrD.map (grothHom (Φ := Φ) (𝟙 a) θ) ≫ eqToHom (hObj a).symm) :
    CrossedNormalBase Φ cObj endEquiv ⥤ D where
  obj M := inlD.obj M.as
  map {M₁ M₂} f := Quot.liftOn f (fun x ↦ match x with
      | .inl φ => inlD.map φ
      | .inr ⟨a, b, φUp, g, φDown⟩ => inlD.map φUp ≫ eqToHom (hObj a) ≫
          inrD.map (grothHom (Φ := Φ) g 1) ≫ eqToHom (hObj b).symm ≫ inlD.map φDown)
    fun x₁ x₂ h ↦ by
      cases h with
      | inl_comp a φUp φDown => simp only [Functor.map_comp, groth_id_mk, inrD.map_id,
          Category.id_comp, eqToHom_trans_assoc, eqToHom_refl]
      | slide a b φUp θ g φDown =>
        simp only [Functor.map_comp, Category.assoc]; rw [hEnd a θ, hEnd b (Φ.map g θ)]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        have hslide : grothHom (Φ := Φ) (𝟙 a) θ ≫ grothHom g 1 =
            grothHom g 1 ≫ grothHom (𝟙 b) (Φ.map g θ) := by rw [groth_comp_mk, groth_comp_mk]; simp
        rw [← Category.assoc (inrD.map (grothHom (Φ := Φ) (𝟙 a) θ)), ← inrD.map_comp, hslide,
          inrD.map_comp, Category.assoc]
  map_id M := inlD.map_id M.as
  map_comp {M₁ M₂ M₃} f g := Quot.inductionOn f fun x ↦ Quot.inductionOn g fun y ↦ by
    change Quot.liftOn (homMk x ≫ homMk y) _ _ =
      (Quot.liftOn (homMk x : M₁ ⟶ M₂) _ _) ≫ (Quot.liftOn (homMk y : M₂ ⟶ M₃) _ _)
    rcases x with φ | ⟨a, b, φUp, f', φDown⟩ <;> rcases y with ψ | ⟨c, d, ψUp, g', ψDown⟩
    · rw [comp_mk]; simp [Quot.liftOn, compPre]
    · rw [comp_mk]; simp [Quot.liftOn, compPre, Category.assoc]
    · rw [comp_mk]; simp [Quot.liftOn, compPre, Category.assoc]
    · have hbc : b = c := hEq.out (φDown ≫ ψUp); subst hbc
      set θ := (endEquiv b).symm (End.of (φDown ≫ ψUp))
      have hθ : φDown ≫ ψUp = (endEquiv b θ).asHom := (end_symm_hom b _).symm
      rw [comp_mk, compPre_inr_inr_subst φUp f' φDown ψUp g' ψDown hθ]; dsimp only [Quot.liftOn]
      simp only [Functor.map_comp, Category.assoc]; rw [hEnd d (Φ.map g' θ)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hmid : grothHom (Φ := Φ) f' 1 ≫ grothHom (𝟙 b) θ ≫ grothHom g' 1 =
          grothHom (f' ≫ g') 1 ≫ grothHom (𝟙 d) (Φ.map g' θ) := by
        rw [groth_comp_mk, groth_comp_mk, groth_comp_mk]; simp
      have hmidD : inrD.map (grothHom (Φ := Φ) f' 1) ≫ eqToHom (hObj b).symm ≫
          (inlD.map φDown ≫ inlD.map ψUp) ≫ eqToHom (hObj b) ≫ inrD.map (grothHom g' 1) =
          inrD.map (grothHom (f' ≫ g') 1) ≫ inrD.map (grothHom (𝟙 d) (Φ.map g' θ)) := by
        rw [← inlD.map_comp, hθ, hEnd b θ]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← inrD.map_comp, ← inrD.map_comp, hmid, inrD.map_comp]
      simp only [← Category.assoc] at hmidD ⊢
      have hmidD' := congrArg (fun k ↦ inlD.map φUp ≫ eqToHom (hObj a) ≫ k ≫
        eqToHom (hObj d).symm ≫ inlD.map ψDown) hmidD
      simpa only [Category.assoc] using hmidD'.symm
/-- Left leg compatibility of `CrossedNormalBase.lift`. -/
lemma cToNormal_comp_lift {D : Type*} [Category* D]
    (inlD : C ⥤ D) (inrD : Grothendieck (Φ ⋙ singleObjFunctor) ⥤ D)
    (hObj : ∀ a : V, inlD.obj (cObj a) = inrD.obj (grothMk Φ a))
    (hEnd : ∀ (a : V) (θ : Φ.obj a), inlD.map (endEquiv a θ).asHom =
      eqToHom (hObj a) ≫ inrD.map (grothHom (Φ := Φ) (𝟙 a) θ) ≫ eqToHom (hObj a).symm) :
    (cToNormal : C ⥤ CrossedNormalBase Φ cObj endEquiv) ⋙ lift inlD inrD hObj hEnd = inlD := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun M₁ M₂ φ ↦ ?_
  dsimp only [Functor.comp_map, cToNormal, lift, Quot.liftOn]
  change inlD.map φ = eqToHom (rfl : inlD.obj M₁ = inlD.obj M₁) ≫ inlD.map φ ≫
    eqToHom (rfl : inlD.obj M₂ = inlD.obj M₂); simp
/-- Right leg compatibility of `CrossedNormalBase.lift`. -/
lemma gToNormal_comp_lift {D : Type*} [Category* D]
    (inlD : C ⥤ D) (inrD : Grothendieck (Φ ⋙ singleObjFunctor) ⥤ D)
    (hObj : ∀ a : V, inlD.obj (cObj a) = inrD.obj (grothMk Φ a))
    (hEnd : ∀ (a : V) (θ : Φ.obj a), inlD.map (endEquiv a θ).asHom =
      eqToHom (hObj a) ≫ inrD.map (grothHom (Φ := Φ) (𝟙 a) θ) ≫ eqToHom (hObj a).symm) :
    (gToNormal : Grothendieck (Φ ⋙ singleObjFunctor) ⥤ CrossedNormalBase Φ cObj endEquiv) ⋙
      lift inlD inrD hObj hEnd = inrD := by
  refine CategoryTheory.Functor.ext
    (fun X ↦ by rcases X with ⟨b, u⟩; cases Unit.ext () u; exact hObj b) fun X Y f ↦ ?_
  rcases X with ⟨a, u⟩; rcases Y with ⟨b, v⟩; cases Unit.ext () u; cases Unit.ext () v
  change inlD.map (𝟙 (cObj a)) ≫ eqToHom (hObj a) ≫ inrD.map (grothHom (Φ := Φ) f.base 1) ≫
    eqToHom (hObj b).symm ≫ inlD.map (endEquiv b (grothFiber f)).asHom =
    eqToHom (hObj a) ≫ inrD.map f ≫ eqToHom (hObj b).symm
  rw [inlD.map_id, Category.id_comp, hEnd b (grothFiber f)]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (inrD.map (grothHom f.base 1)), ← inrD.map_comp, groth_eq_unit_comp f]
/-- Extensionality for functors out of `CrossedNormalBase`. -/
theorem functor_ext {D : Type*} [Category* D] {K₁ K₂ : CrossedNormalBase Φ cObj endEquiv ⥤ D}
    (hL : (cToNormal : C ⥤ CrossedNormalBase Φ cObj endEquiv) ⋙ K₁ = cToNormal ⋙ K₂)
    (hR : (gToNormal : Grothendieck (Φ ⋙ singleObjFunctor) ⥤
        CrossedNormalBase Φ cObj endEquiv) ⋙ K₁ = gToNormal ⋙ K₂) : K₁ = K₂ := by
  refine CategoryTheory.Functor.ext (fun M ↦ Functor.congr_obj hL M.as) fun M₁ M₂ f ↦ ?_
  rcases M₁ with ⟨M₁⟩; rcases M₂ with ⟨M₂⟩; refine Quot.inductionOn f fun x ↦ ?_
  rcases x with φ | ⟨a, b, φUp, g, φDown⟩
  · exact Functor.congr_hom hL φ
  · change K₁.map (homMk (.inr ⟨a, b, φUp, g, φDown⟩)) =
      eqToHom _ ≫ K₂.map (homMk (.inr ⟨a, b, φUp, g, φDown⟩)) ≫ eqToHom _
    rw [homMk_inr_factor, K₁.map_comp, K₁.map_comp, K₂.map_comp, K₂.map_comp]
    have hUp := Functor.congr_hom hL φUp; have hMid := Functor.congr_hom hR (grothHom (Φ := Φ) g 1)
    have hDown := Functor.congr_hom hL φDown
    dsimp only [Functor.comp_map] at hUp hMid hDown; rw [hUp, hMid, hDown]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
/-- Extensionality for functors out of `(CrossedNormalBase Φ cObj endEquiv)ᵒᵖ`. -/
theorem functor_ext_op {D : Type*} [Category* D]
    {K₁ K₂ : (CrossedNormalBase Φ cObj endEquiv)ᵒᵖ ⥤ D}
    (hL : (cToNormal : C ⥤ CrossedNormalBase Φ cObj endEquiv).op ⋙ K₁ = cToNormal.op ⋙ K₂)
    (hR : (gToNormal : Grothendieck (Φ ⋙ singleObjFunctor) ⥤
        CrossedNormalBase Φ cObj endEquiv).op ⋙ K₁ = gToNormal.op ⋙ K₂) : K₁ = K₂ := by
  refine CategoryTheory.Functor.ext (fun M ↦ Functor.congr_obj hL ⟨M.unop.as⟩) fun M₁ M₂ f ↦ ?_
  rcases M₁ with ⟨⟨M₁⟩⟩; rcases M₂ with ⟨⟨M₂⟩⟩; rcases f with ⟨f⟩
  refine Quot.inductionOn f fun x ↦ ?_
  rcases x with φ | ⟨a, b, φUp, g, φDown⟩
  · exact Functor.congr_hom hL φ.op
  · have hfac : (homMk (.inr ⟨a, b, φUp, g, φDown⟩) : (⟨M₂⟩ : CrossedNormalBase Φ cObj endEquiv) ⟶
        ⟨M₁⟩).op = (cToNormal.map φDown).op ≫ (gToNormal.map (grothHom (Φ := Φ) g 1)).op ≫
        (cToNormal.map φUp).op := by rw [← op_comp, ← op_comp, homMk_inr_factor, Category.assoc]
    change K₁.map (homMk (.inr ⟨a, b, φUp, g, φDown⟩) :
        (⟨M₂⟩ : CrossedNormalBase Φ cObj endEquiv) ⟶ ⟨M₁⟩).op =
      eqToHom _ ≫ K₂.map (homMk (.inr ⟨a, b, φUp, g, φDown⟩) :
        (⟨M₂⟩ : CrossedNormalBase Φ cObj endEquiv) ⟶ ⟨M₁⟩).op ≫ eqToHom _
    rw [hfac, K₁.map_comp, K₁.map_comp, K₂.map_comp, K₂.map_comp]
    have hDown := Functor.congr_hom hL φDown.op
    have hMid := Functor.congr_hom hR (grothHom (Φ := Φ) g 1).op
    have hUp := Functor.congr_hom hL φUp.op
    dsimp only [Functor.comp_map, Functor.op_map] at hDown hMid hUp
    simp only [Quiver.Hom.unop_op] at hDown hMid hUp; rw [hDown, hMid, hUp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
/-- Recover the morphism in `C` from a `CrossedNormalPreHom` when its `V`-leg is `𝟙`. -/
noncomputable def preToCOption {M₁ M₂ : CrossedNormalBase Φ cObj endEquiv} :
    CrossedNormalPreHom cObj M₁.as M₂.as → Option (M₁.as ⟶ M₂.as)
  | .inl φ => some φ
  | .inr ⟨a, b, φUp, f, φDown⟩ => by
      classical
      exact if h : ∃ hab : a = b, hab ▸ f = 𝟙 b then
        some (φUp ≫ eqToHom (congrArg cObj h.1) ≫ φDown) else none
omit hEq in
/-- Compatibility of `preToCOption` with `CrossedNormalBaseRel`. -/
lemma preToCOption_respects {M₁ M₂ : CrossedNormalBase Φ cObj endEquiv}
    {x₁ x₂ : CrossedNormalPreHom cObj M₁.as M₂.as}
    (h : CrossedNormalBaseRel Φ cObj endEquiv M₁.as M₂.as x₁ x₂) :
    preToCOption (M₁ := M₁) x₁ = preToCOption (M₁ := M₁) x₂ := by
  classical
  cases h with
  | inl_comp a φUp φDown => simp [preToCOption]
  | slide a b φUp θ f φDown =>
    by_cases hex : ∃ hab : a = b, hab ▸ f = 𝟙 b
    · obtain ⟨rfl, rfl⟩ := hex; simp [preToCOption, Category.assoc]
    · simp [preToCOption, hex]
/-- Recover the morphism in `C` from a morphism in `CrossedNormalBase` when its `V`-leg is `𝟙`. -/
noncomputable def toCOption {M₁ M₂ : CrossedNormalBase Φ cObj endEquiv}
    (f : M₁ ⟶ M₂) : Option (M₁.as ⟶ M₂.as) :=
  Quot.liftOn f (preToCOption (M₁ := M₁)) fun _ _ h ↦ preToCOption_respects h
/-- `cToNormal` is faithful. -/
instance cToNormal_faithful : (cToNormal : C ⥤ CrossedNormalBase Φ cObj endEquiv).Faithful where
  map_injective {M₁ M₂ _ _} h := by
    have hopt := congrArg (toCOption (M₁ := ⟨M₁⟩) (M₂ := ⟨M₂⟩)) h
    dsimp [toCOption, cToNormal, Quot.liftOn, preToCOption] at hopt; exact Option.some.inj hopt
private noncomputable def normalToGrothendieckHom {a b : V}
    (endEquiv : ∀ a : V, (Φ.obj a : Type w) ≃* End (cObj a))
    (hEq : Fact (∀ {a b : V}, (cObj a ⟶ cObj b) → a = b)) :
    CrossedNormalPreHom cObj (cObj a) (cObj b) → (grothMk Φ a ⟶ grothMk Φ b)
  | .inl φ => let hab : a = b := hEq.out φ
      grothHom (eqToHom hab) ((endEquiv b).symm (End.of (eqToHom (by rw [hab]) ≫ φ)))
  | .inr ⟨c, d, φUp, f, φDown⟩ =>
      let hac : a = c := hEq.out φUp; let hbd : b = d := (hEq.out φDown).symm
      grothHom (eqToHom hac) ((endEquiv c).symm (End.of (eqToHom (by rw [hac]) ≫ φUp))) ≫
        grothHom f 1 ≫
        grothHom (eqToHom hbd.symm) ((endEquiv b).symm (End.of (eqToHom (by rw [hbd]) ≫ φDown)))
private lemma normalToGrothendieckHom_respects {a b : V}
    {x₁ x₂ : CrossedNormalPreHom cObj (cObj a) (cObj b)}
    (h : CrossedNormalBaseRel Φ cObj endEquiv (cObj a) (cObj b) x₁ x₂) :
    normalToGrothendieckHom endEquiv hEq x₁ = normalToGrothendieckHom endEquiv hEq x₂ := by
  cases h with
  | inl_comp c φUp φDown =>
    have hac : a = c := hEq.out φUp; have hcb : c = b := hEq.out φDown; subst hac hcb
    dsimp [normalToGrothendieckHom]; simp only [Category.id_comp]
    rw [groth_id_mk, Category.id_comp, groth_comp_mk]
    simp only [Category.comp_id, CategoryTheory.Functor.map_id, CommMonCat.hom_id,
      MonoidHom.id_apply]
    have hmul : φUp ≫ φDown =
        (endEquiv a ((endEquiv a).symm (End.of φUp) * (endEquiv a).symm (End.of φDown))).asHom := by
      rw [end_mul_hom, end_symm_hom, end_symm_hom]
    rw [hmul, symm_toEnd]
  | slide c d φUp θ f φDown =>
    have hac : a = c := hEq.out φUp; have hbd : b = d := (hEq.out φDown).symm; subst hac hbd
    dsimp [normalToGrothendieckHom]; simp only [Category.id_comp]
    have hL : (endEquiv a).symm (End.of (φUp ≫ (endEquiv a θ).asHom)) =
        (endEquiv a).symm (End.of φUp) * θ := by
      rw [show φUp ≫ (endEquiv a θ).asHom = (endEquiv a ((endEquiv a).symm (End.of φUp) * θ)).asHom
        by rw [end_mul_hom, end_symm_hom], symm_toEnd]
    have hR : (endEquiv b).symm (End.of ((endEquiv b (Φ.map f θ)).asHom ≫ φDown)) =
        Φ.map f θ * (endEquiv b).symm (End.of φDown) := by
      rw [show (endEquiv b (Φ.map f θ)).asHom ≫ φDown =
        (endEquiv b (Φ.map f θ * (endEquiv b).symm (End.of φDown))).asHom
        by rw [end_mul_hom, end_symm_hom], symm_toEnd]
    rw [hL, hR]; simp only [groth_comp_mk, Category.id_comp, Category.comp_id, map_mul, map_one,
      one_mul, Φ.map_id]; congr 1; ac_rfl
/-- `gToNormal` is faithful. -/
instance gToNormal_faithful :
    (gToNormal : Grothendieck (Φ ⋙ singleObjFunctor) ⥤
      CrossedNormalBase Φ cObj endEquiv).Faithful :=
  { map_injective := fun {X Y f g} h ↦ by
      rcases X with ⟨a, u⟩; rcases Y with ⟨b, v⟩; cases Unit.ext () u; cases Unit.ext () v
      dsimp only [gToNormal] at h
      have hret := congrArg (Quot.lift (normalToGrothendieckHom endEquiv hEq)
        fun _ _ r ↦ normalToGrothendieckHom_respects r) h
      dsimp [normalToGrothendieckHom, Quot.liftOn] at hret
      simp only [Category.id_comp, Category.comp_id, groth_comp_mk, map_one, one_mul,
        Φ.map_id] at hret
      have h1 : (endEquiv a).symm (End.of (𝟙 (cObj a))) = 1 := by
        have hone : (endEquiv a 1).asHom = 𝟙 (cObj a) := by rw [map_one]; rfl
        rw [← hone, symm_toEnd]
      simp only [h1, map_one, one_mul] at hret
      change grothHom f.base ((endEquiv b).symm (End.of (endEquiv b (grothFiber f)).asHom)) =
        grothHom g.base ((endEquiv b).symm (End.of (endEquiv b (grothFiber g)).asHom)) at hret
      rw [symm_toEnd, symm_toEnd] at hret; exact hret }
end WithFact
end Core
end CrossedNormalBase
end CrossedNormalBase

section NormalSpecializations
variable {V : Type u₁} [Category.{v₁} V] {B : Type u₂} [Bicategory.{w, v₂} B] (e : V ≃ B)
private lemma endEquiv_comm_slide {C : Type*} [Category.{w} C] (Φ : V ⥤ CommMonCat.{w})
    (cObj : V → C) (endEquiv : ∀ a : V, (Φ.obj a : Type w) ≃* End (cObj a))
    [Fact (∀ {a b : V}, (cObj a ⟶ cObj b) → a = b)] (a : V) (θ : Φ.obj a) (f : cObj a ⟶ cObj a)
    (hf : f = (endEquiv a θ).asHom) :
    (CrossedNormalBase.homMk (.inl f) :
      (⟨cObj a⟩ : CrossedNormalBase Φ cObj endEquiv) ⟶ ⟨cObj a⟩) =
      CrossedNormalBase.homMk (.inr ⟨a, a, 𝟙 _, 𝟙 a, (endEquiv a θ).asHom⟩) := by
  subst hf
  calc (CrossedNormalBase.homMk (.inl (endEquiv a θ).asHom) :
        (⟨cObj a⟩ : CrossedNormalBase Φ cObj endEquiv) ⟶ _)
      = CrossedNormalBase.homMk (.inl ((endEquiv a θ).asHom ≫ 𝟙 _)) := by rw [Category.comp_id]
    _ = CrossedNormalBase.homMk (.inr ⟨a, a, 𝟙 _ ≫ (endEquiv a θ).asHom, 𝟙 a, 𝟙 _⟩) := by
        rw [Category.id_comp]; exact Quot.sound (CrossedNormalBaseRel.inl_comp _ _ _)
    _ = CrossedNormalBase.homMk (.inr ⟨a, a, 𝟙 _, 𝟙 a,
          (endEquiv a (Φ.map (𝟙 a) θ)).asHom ≫ 𝟙 _⟩) :=
        Quot.sound (CrossedNormalBaseRel.slide (Φ := Φ) (endEquiv := endEquiv)
          a a (𝟙 _) θ (𝟙 a) (𝟙 _))
    _ = _ := by simp only [CategoryTheory.Functor.map_id, Category.comp_id]; rfl
/-- Multiplicative equivalence `PiTwo B (e a) ≃* End ⟨e a, e a, 𝟙 (e a)⟩`. -/
noncomputable def fwdEndEquiv (Φ : PiTwoIndexing V B e) (a : V) :
    (Φ.toFunctor.obj a : Type w) ≃* End (⟨e a, e a, 𝟙 (e a)⟩ : OneCell B) where
  toFun θ := End.of (piTwoToTwoCell θ)
  invFun φ := ((piTwoUnionToOneCell e).preimage φ.asHom).val
  left_inv θ := by
    have hp : (piTwoUnionToOneCell e).preimage (piTwoToTwoCell (θ : PiTwo B (e a))) = ⟨rfl, θ⟩ := by
      apply (piTwoUnionToOneCell e).map_injective; rw [Functor.map_preimage]; ext; simp; rfl
    change ((piTwoUnionToOneCell e).preimage (piTwoToTwoCell θ)).val = θ; rw [hp]
  right_inv φ := by
    apply End.ext
    have h1 : piTwoToTwoCell ((piTwoUnionToOneCell e).preimage φ.asHom).val =
        (piTwoUnionToOneCell e).map ((piTwoUnionToOneCell e).preimage φ.asHom) := by
      rcases (piTwoUnionToOneCell e).preimage φ.asHom with ⟨hu, θ⟩; ext; simp
    change piTwoToTwoCell ((piTwoUnionToOneCell e).preimage φ.asHom).val = φ.asHom
    rw [h1, Functor.map_preimage]
  map_mul' θ₁ θ₂ := by apply End.ext; rw [mul_comm θ₁ θ₂]; exact piTwoToTwoCell_mul θ₂ θ₁
/-- Underlying `TwoCellHom` of `fwdEndEquiv e Φ a θ`. -/
lemma fwdEndEquiv_asHom (Φ : PiTwoIndexing V B e) (a : V) (θ : Φ.toFunctor.obj a) :
    (fwdEndEquiv e Φ a θ).asHom = piTwoToTwoCell θ := rfl
/-- Explicit normal-form category `CrossedNormalCat e Φ` isomorphic to `CrossedSquareCat e Φ`. -/
abbrev CrossedNormalCat (Φ : PiTwoIndexing V B e) : Type (max u₂ v₂) :=
  CrossedNormalBase Φ.toFunctor (fun a ↦ (⟨e a, e a, 𝟙 (e a)⟩ : OneCell B)) (fwdEndEquiv e Φ)
/-- Endpoint injectivity fact for `CrossedNormalCat e Φ`. -/
instance instFactFwdHEq :
    Fact (∀ {a b : V}, ((⟨e a, e a, 𝟙 (e a)⟩ : OneCell B) ⟶ ⟨e b, e b, 𝟙 (e b)⟩) → a = b) :=
  ⟨fun φ ↦ e.injective φ.hsrc⟩
/-- Canonical functor `CrossedSquareCat e Φ ⥤ CrossedNormalCat e Φ`. -/
noncomputable def crossedToNormal (Φ : PiTwoIndexing V B e) :
    CrossedSquareCat e Φ ⥤ CrossedNormalCat e Φ :=
  CrossedSquareCat.pushoutLift e Φ CrossedNormalBase.cToNormal CrossedNormalBase.gToNormal <| by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b u ↦ ?_
    rcases u with ⟨hu, θ⟩; rcases a with ⟨a⟩; rcases b with ⟨b⟩; dsimp only at hu θ; subst hu
    dsimp only [Functor.comp_obj, Functor.comp_map, CrossedNormalBase.cToNormal,
      CrossedNormalBase.gToNormal]
    rw [piTwoUnionToGrothendieck_map, PiTwoGrothendieck.mkHom_base, PiTwoGrothendieck.mkHom_fiber]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, piTwoUnionToOneCell_map_rfl]
    exact endEquiv_comm_slide Φ.toFunctor _ (fwdEndEquiv e Φ) a θ _ rfl
/-- Canonical inverse functor `CrossedNormalCat e Φ ⥤ CrossedSquareCat e Φ`. -/
noncomputable def normalToCrossed (Φ : PiTwoIndexing V B e) :
    CrossedNormalCat e Φ ⥤ CrossedSquareCat e Φ :=
  CrossedNormalBase.lift (oneCellToCrossed e Φ) (grothendieckToCrossed e Φ) (fun _ ↦ rfl) fun a θ ↦
    by
      have hs := Functor.congr_hom (piTwoUnionToOneCell_comp_oneCellToCrossed e Φ)
        (⟨rfl, θ⟩ : (⟨a⟩ : PiTwoUnion V B e) ⟶ ⟨a⟩)
      have hmap : (piTwoUnionToOneCell e).map (⟨rfl, θ⟩ : (⟨a⟩ : PiTwoUnion V B e) ⟶ ⟨a⟩) =
          (fwdEndEquiv e Φ a θ).asHom := by
        rw [fwdEndEquiv_asHom]; exact piTwoUnionToOneCell_map_rfl e a θ
      change (oneCellToCrossed e Φ).map (fwdEndEquiv e Φ a θ).asHom = eqToHom rfl ≫
        (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom (𝟙 a) θ) ≫ eqToHom rfl
      simpa [hmap] using hs
/-- Left inverse identity `crossedToNormal e Φ ⋙ normalToCrossed e Φ = 𝟭 _`. -/
theorem crossedToNormal_comp_normalToCrossed (Φ : PiTwoIndexing V B e) :
    crossedToNormal e Φ ⋙ normalToCrossed e Φ = 𝟭 (CrossedSquareCat e Φ) := by
  apply CrossedSpanCat.functor_ext (fun X ↦ grothendieck_obj_eq X)
  · rw [← Functor.assoc, show crossedToNormal e Φ = CrossedSquareCat.pushoutLift _ _ _ _ _ from rfl,
      CrossedSquareCat.oneCellToCrossed_comp_pushoutLift]
    exact CrossedNormalBase.cToNormal_comp_lift _ _ _ _
  · rw [← Functor.assoc, show crossedToNormal e Φ = CrossedSquareCat.pushoutLift _ _ _ _ _ from rfl,
      CrossedSquareCat.grothendieckToCrossed_comp_pushoutLift]
    exact CrossedNormalBase.gToNormal_comp_lift _ _ _ _
/-- Right inverse identity `normalToCrossed e Φ ⋙ crossedToNormal e Φ = 𝟭 _`. -/
theorem normalToCrossed_comp_crossedToNormal (Φ : PiTwoIndexing V B e) :
    normalToCrossed e Φ ⋙ crossedToNormal e Φ = 𝟭 (CrossedNormalCat e Φ) := by
  apply CrossedNormalBase.functor_ext
  · rw [← Functor.assoc, show normalToCrossed e Φ = CrossedNormalBase.lift _ _ _ _ from rfl,
      CrossedNormalBase.cToNormal_comp_lift,
      show crossedToNormal e Φ = CrossedSquareCat.pushoutLift _ _ _ _ _ from rfl,
      CrossedSquareCat.oneCellToCrossed_comp_pushoutLift]; rfl
  · rw [← Functor.assoc, show normalToCrossed e Φ = CrossedNormalBase.lift _ _ _ _ from rfl,
      CrossedNormalBase.gToNormal_comp_lift,
      show crossedToNormal e Φ = CrossedSquareCat.pushoutLift _ _ _ _ _ from rfl,
      CrossedSquareCat.grothendieckToCrossed_comp_pushoutLift]; rfl
/-- `oneCellToCrossed e Φ` is faithful. -/
instance oneCellToCrossed_faithful (Φ : PiTwoIndexing V B e) : (oneCellToCrossed e Φ).Faithful := by
  have hc : oneCellToCrossed e Φ ⋙ crossedToNormal e Φ = CrossedNormalBase.cToNormal :=
    CrossedSquareCat.oneCellToCrossed_comp_pushoutLift _ _ _ _ _
  have : (oneCellToCrossed e Φ ⋙ crossedToNormal e Φ).Faithful := by rw [hc]; infer_instance
  exact Functor.Faithful.of_comp (oneCellToCrossed e Φ) (crossedToNormal e Φ)
/-- `grothendieckToCrossed e Φ` is faithful. -/
instance grothendieckToCrossed_faithful (Φ : PiTwoIndexing V B e) :
    (grothendieckToCrossed e Φ).Faithful := by
  have hc : grothendieckToCrossed e Φ ⋙ crossedToNormal e Φ = CrossedNormalBase.gToNormal :=
    CrossedSquareCat.grothendieckToCrossed_comp_pushoutLift _ _ _ _ _
  have : (grothendieckToCrossed e Φ ⋙ crossedToNormal e Φ).Faithful := by rw [hc]; infer_instance
  exact Functor.Faithful.of_comp (grothendieckToCrossed e Φ) (crossedToNormal e Φ)
/-- Extract the underlying `TwoCellHom` from a morphism in `CrossedSquareCat e Φ`. -/
noncomputable def crossedSquareCatToOneCellOption {Φ : PiTwoIndexing V B e}
    {M₁ M₂ : CrossedSquareCat e Φ} (α : M₁ ⟶ M₂) : Option (M₁.as.as ⟶ M₂.as.as) :=
  CrossedNormalBase.toCOption ((crossedToNormal e Φ).map α)
/-- Compatibility of `oneCellSrcFunctor` with `piTwoUnion`. -/
lemma piTwoUnion_src_comm (Φ : PiTwoIndexing V B e) :
    piTwoUnionToOneCell e ⋙ oneCellSrcFunctor e =
      piTwoUnionToGrothendieck Φ ⋙ Grothendieck.forget _ := by
  refine CategoryTheory.Functor.ext (fun a ↦ e.symm_apply_apply a.as) fun a b u ↦ ?_
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases u with ⟨hu, _⟩; dsimp only at hu; subst hu
  simp only [Functor.comp_map, oneCellSrcFunctor_map,
    piTwoUnionToGrothendieck_map, Grothendieck.forget_map, PiTwoGrothendieck.mkHom_base]
  change eqToHom (rfl : e.symm (e a) = e.symm (e a)) =
    eqToHom (e.symm_apply_apply a) ≫ eqToHom rfl ≫ eqToHom (e.symm_apply_apply a).symm; simp
/-- Compatibility of `oneCellTgtFunctor` with `piTwoUnion`. -/
lemma piTwoUnion_tgt_comm (Φ : PiTwoIndexing V B e) :
    piTwoUnionToOneCell e ⋙ oneCellTgtFunctor e =
      piTwoUnionToGrothendieck Φ ⋙ Grothendieck.forget _ := by
  refine CategoryTheory.Functor.ext (fun a ↦ e.symm_apply_apply a.as) fun a b u ↦ ?_
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases u with ⟨hu, _⟩; dsimp only at hu; subst hu
  simp only [Functor.comp_map, oneCellTgtFunctor_map,
    piTwoUnionToGrothendieck_map, Grothendieck.forget_map, PiTwoGrothendieck.mkHom_base]
  change eqToHom (rfl : e.symm (e a) = e.symm (e a)) =
    eqToHom (e.symm_apply_apply a) ≫ eqToHom rfl ≫ eqToHom (e.symm_apply_apply a).symm; simp
/-- Left-source frame functor `L : CrossedSquareCat e Φ ⥤ V`. -/
def crossedSquareCatLeftFrame (Φ : PiTwoIndexing V B e) : CrossedSquareCat e Φ ⥤ V :=
  CrossedSquareCat.pushoutLift e Φ (oneCellSrcFunctor e) (Grothendieck.forget _)
    (piTwoUnion_src_comm e Φ)
/-- Right-target frame functor `R : CrossedSquareCat e Φ ⥤ V`. -/
def crossedSquareCatRightFrame (Φ : PiTwoIndexing V B e) : CrossedSquareCat e Φ ⥤ V :=
  CrossedSquareCat.pushoutLift e Φ (oneCellTgtFunctor e) (Grothendieck.forget _)
    (piTwoUnion_tgt_comm e Φ)
/-- Pair of left and right frame morphisms in `V` for any morphism in `CrossedSquareCat e Φ`. -/
def crossedSquareCatFrameHom {Φ : PiTwoIndexing V B e} {M₁ M₂ : CrossedSquareCat e Φ}
    (α : M₁ ⟶ M₂) :
    (e.symm M₁.as.as.src ⟶ e.symm M₂.as.as.src) ×
      (e.symm M₁.as.as.tgt ⟶ e.symm M₂.as.as.tgt) :=
  ((crossedSquareCatLeftFrame e Φ).map α, (crossedSquareCatRightFrame e Φ).map α)
private lemma functor_congr_heq {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (h : F = G) {X Y : C} (f : X ⟶ Y) : HEq (F.map f) (G.map f) := by subst h; rfl
@[simp] lemma crossedSquareCatFrameHom_oneCell {Φ : PiTwoIndexing V B e} {M₁ M₂ : OneCell B}
    (φ : M₁ ⟶ M₂) : crossedSquareCatFrameHom e ((oneCellToCrossed e Φ).map φ) =
      (eqToHom (congrArg e.symm φ.hsrc), eqToHom (congrArg e.symm φ.htgt)) := by
  have hL := CrossedSpanCat.inl_comp_lift (hgBase := fun _ ↦ rfl) (fun X ↦ grothendieck_obj_eq X)
    (oneCellSrcFunctor e) (Grothendieck.forget _) (piTwoUnion_src_comm e Φ)
  have hR := CrossedSpanCat.inl_comp_lift (hgBase := fun _ ↦ rfl) (fun X ↦ grothendieck_obj_eq X)
    (oneCellTgtFunctor e) (Grothendieck.forget _) (piTwoUnion_tgt_comm e Φ)
  ext; exacts [eq_of_heq (functor_congr_heq hL φ), eq_of_heq (functor_congr_heq hR φ)]
@[simp] lemma crossedSquareCatFrameHom_grothendieck {Φ : PiTwoIndexing V B e}
    {X Y : PiTwoGrothendieck Φ} (f : X ⟶ Y) :
    crossedSquareCatFrameHom e ((grothendieckToCrossed e Φ).map f) =
      (eqToHom (e.symm_apply_apply X.base) ≫ f.base ≫ eqToHom (e.symm_apply_apply Y.base).symm,
        eqToHom (e.symm_apply_apply X.base) ≫ f.base ≫
          eqToHom (e.symm_apply_apply Y.base).symm) := by
  have hL := CrossedSpanCat.inr_comp_lift (hgBase := fun _ ↦ rfl) (fun X ↦ grothendieck_obj_eq X)
    (oneCellSrcFunctor e) (Grothendieck.forget _) (piTwoUnion_src_comm e Φ)
  have hR := CrossedSpanCat.inr_comp_lift (hgBase := fun _ ↦ rfl) (fun X ↦ grothendieck_obj_eq X)
    (oneCellTgtFunctor e) (Grothendieck.forget _) (piTwoUnion_tgt_comm e Φ)
  ext; exacts [Functor.congr_hom hL f, Functor.congr_hom hR f]
/-- `oneCellToCrossed e Φ` is injective on objects. -/
theorem oneCellToCrossed_obj_injective (Φ : PiTwoIndexing V B e) :
    Function.Injective (oneCellToCrossed e Φ).obj := fun _ _ h ↦ congrArg (fun k ↦ k.as.as) h
private lemma normalToCrossed_crossedToNormal_hom {Φ : PiTwoIndexing V B e}
    {M₁ M₂ : CrossedSquareCat e Φ} (α : M₁ ⟶ M₂) :
    (normalToCrossed e Φ).map ((crossedToNormal e Φ).map α) = α := by
  rcases M₁ with ⟨⟨M₁⟩⟩; rcases M₂ with ⟨⟨M₂⟩⟩
  have h := Functor.congr_hom (crossedToNormal_comp_normalToCrossed e Φ) α
  change (normalToCrossed e Φ).map ((crossedToNormal e Φ).map α) =
    eqToHom (rfl : _ = _) ≫ α ≫ eqToHom (rfl : _ = _) at h; simpa using h
private lemma eqToHom_mid_eq_id {C : Type*} [Category* C] {X Y Z : C}
    (p : X = Y) (q : Y = Z) (r : X = Z) {f : Y ⟶ Y}
    (h : eqToHom p ≫ f ≫ eqToHom q = eqToHom r) : f = 𝟙 Y := by subst p q; simpa using h
/-- Every morphism in `CrossedSquareCat e Φ` with trivial left frame lies in the image of
`oneCellToCrossed e Φ`. -/
theorem oneCellToCrossed_exists_of_leftFrame {Φ : PiTwoIndexing V B e} {M₁ M₂ : OneCell B}
    (α : (oneCellToCrossed e Φ).obj M₁ ⟶ (oneCellToCrossed e Φ).obj M₂) (hsrc : M₁.src = M₂.src)
    (hL : (crossedSquareCatFrameHom e α).1 = eqToHom (congrArg e.symm hsrc)) :
    ∃ φ : M₁ ⟶ M₂, (oneCellToCrossed e Φ).map φ = α := by
  obtain ⟨x, hx⟩ := Quot.exists_rep
    (show (⟨M₁⟩ : CrossedNormalCat e Φ) ⟶ ⟨M₂⟩ from (crossedToNormal e Φ).map α)
  have hα : (normalToCrossed e Φ).map (Quot.mk _ x) = α := by
    rw [hx]; exact normalToCrossed_crossedToNormal_hom e α
  rcases x with φ | ⟨a, b, φUp, f, φDown⟩
  · exact ⟨φ, hα⟩
  · have hab : a = b := e.injective (φUp.hsrc.symm.trans (hsrc.trans φDown.hsrc.symm)); subst hab
    change (oneCellToCrossed e Φ).map φUp ≫ (grothendieckToCrossed e Φ).map
      (PiTwoGrothendieck.mkHom f 1) ≫ (oneCellToCrossed e Φ).map φDown = α at hα
    have hL' : (crossedSquareCatFrameHom e ((oneCellToCrossed e Φ).map φUp ≫
        (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom f 1) ≫
        (oneCellToCrossed e Φ).map φDown)).1 = eqToHom (congrArg e.symm hsrc) := by
      rw [hα]; exact hL
    dsimp only [crossedSquareCatFrameHom] at hL'; simp only [Functor.map_comp] at hL'
    change (crossedSquareCatFrameHom e ((oneCellToCrossed e Φ).map φUp)).1 ≫
      (crossedSquareCatFrameHom e ((grothendieckToCrossed e Φ).map
        (PiTwoGrothendieck.mkHom f 1))).1 ≫ (crossedSquareCatFrameHom e
          ((oneCellToCrossed e Φ).map φDown)).1 = eqToHom (congrArg e.symm hsrc) at hL'
    simp only [crossedSquareCatFrameHom_oneCell, crossedSquareCatFrameHom_grothendieck,
      PiTwoGrothendieck.mkHom_base] at hL'
    change eqToHom (congrArg e.symm φUp.hsrc) ≫ (eqToHom (e.symm_apply_apply a) ≫ f ≫
      eqToHom (e.symm_apply_apply a).symm) ≫ eqToHom (congrArg e.symm φDown.hsrc) =
      eqToHom (congrArg e.symm hsrc) at hL'
    rw [CrossedSpanCat.eqToHom_sandwich] at hL'
    have hf : f = 𝟙 a := eqToHom_mid_eq_id _ _ _ hL'
    subst hf; refine ⟨φUp ≫ φDown, ?_⟩
    rw [← hα, ← PiTwoGrothendieck.id_eq, CategoryTheory.Functor.map_id]
    change (oneCellToCrossed e Φ).map (φUp ≫ φDown) = (oneCellToCrossed e Φ).map φUp ≫
      𝟙 ((oneCellToCrossed e Φ).obj ⟨e a, e a, 𝟙 (e a)⟩) ≫ (oneCellToCrossed e Φ).map φDown; simp
/-- Canonical decomposition theorem for `CrossedSquareCat e Φ`. -/
theorem crossedSquareCat_cases {Φ : PiTwoIndexing V B e} {M₁ M₂ : CrossedSquareCat e Φ}
    (α : M₁ ⟶ M₂) :
    (∃ φ : M₁.as.as ⟶ M₂.as.as, (oneCellToCrossed e Φ).map φ = α) ∨
      ∃ (a b : V) (φUp : M₁.as.as ⟶ ⟨e a, e a, 𝟙 (e a)⟩) (f : a ⟶ b)
        (φDown : ⟨e b, e b, 𝟙 (e b)⟩ ⟶ M₂.as.as), α = (oneCellToCrossed e Φ).map φUp ≫
          (grothendieckToCrossed e Φ).map (PiTwoGrothendieck.mkHom f 1) ≫
          (oneCellToCrossed e Φ).map φDown := by
  rcases M₁ with ⟨⟨M₁⟩⟩; rcases M₂ with ⟨⟨M₂⟩⟩
  obtain ⟨x, hx⟩ := Quot.exists_rep
    (show (⟨M₁⟩ : CrossedNormalCat e Φ) ⟶ ⟨M₂⟩ from (crossedToNormal e Φ).map α)
  have hα : (normalToCrossed e Φ).map (Quot.mk _ x) = α := by
    rw [hx]; exact normalToCrossed_crossedToNormal_hom e α
  rcases x with φ | ⟨a, b, φUp, f, φDown⟩
  · exact Or.inl ⟨φ, hα⟩
  · exact Or.inr ⟨a, b, φUp, f, φDown, hα.symm⟩
/-- Multiplicative equivalence `PiTwo B (e a.unop) ≃* End (Opposite.op ⟨e a.unop, ...⟩)`. -/
noncomputable def bwdEndEquiv (Ψ : PiTwoOpindexing V B e) (a : Vᵒᵖ) :
    (Ψ.toFunctor.obj a : Type w) ≃*
      End (Opposite.op (⟨e a.unop, e a.unop, 𝟙 (e a.unop)⟩ : OneCell B)) where
  toFun θ := End.of (piTwoToTwoCell θ).op
  invFun φ :=
    let ψ : (piTwoUnionToOneCell e).obj ⟨a.unop⟩ ⟶ (piTwoUnionToOneCell e).obj ⟨a.unop⟩ :=
      φ.asHom.unop
    ((piTwoUnionToOneCell e).preimage ψ).val
  left_inv θ := by
    have hp : (piTwoUnionToOneCell e).preimage (piTwoToTwoCell (θ : PiTwo B (e a.unop))) =
        ⟨rfl, θ⟩ := by
      apply (piTwoUnionToOneCell e).map_injective; rw [Functor.map_preimage]; ext; simp; rfl
    change ((piTwoUnionToOneCell e).preimage (piTwoToTwoCell θ)).val = θ; rw [hp]
  right_inv φ := by
    apply End.ext
    let ψ : (piTwoUnionToOneCell e).obj ⟨a.unop⟩ ⟶ (piTwoUnionToOneCell e).obj ⟨a.unop⟩ :=
      φ.asHom.unop
    have h1 : piTwoToTwoCell ((piTwoUnionToOneCell e).preimage ψ).val =
        (piTwoUnionToOneCell e).map ((piTwoUnionToOneCell e).preimage ψ) := by
      rcases (piTwoUnionToOneCell e).preimage ψ with ⟨hu, θ⟩; ext; simp
    change (piTwoToTwoCell ((piTwoUnionToOneCell e).preimage ψ).val).op = φ.asHom
    rw [h1, Functor.map_preimage]; rfl
  map_mul' θ₁ θ₂ := by
    apply End.ext; rw [End.mul_asHom]
    change (piTwoToTwoCell (θ₁ * θ₂ : PiTwo B (e a.unop))).op =
      (piTwoToTwoCell (θ₂ : PiTwo B (e a.unop))).op ≫
        (piTwoToTwoCell (θ₁ : PiTwo B (e a.unop))).op
    rw [← op_comp]; exact congrArg Quiver.Hom.op (piTwoToTwoCell_mul (θ₁ := θ₁) (θ₂ := θ₂))
/-- Underlying `TwoCellHom` opposite of `bwdEndEquiv e Ψ a θ`. -/
lemma bwdEndEquiv_asHom (Ψ : PiTwoOpindexing V B e) (a : Vᵒᵖ) (θ : Ψ.toFunctor.obj a) :
    (bwdEndEquiv e Ψ a θ).asHom = (piTwoToTwoCell θ).op := rfl
omit [Category.{v₁} V] in
/-- Endpoint equality extractor for `OpCrossedNormalCat`. -/
lemma bwd_hEq {a b : Vᵒᵖ} (φ : Opposite.op (⟨e a.unop, e a.unop, 𝟙 (e a.unop)⟩ : OneCell B) ⟶
    Opposite.op ⟨e b.unop, e b.unop, 𝟙 (e b.unop)⟩) : a = b :=
  Opposite.unop_injective (e.injective φ.unop.hsrc).symm
/-- Dual normal-form base category before taking `.op`. -/
abbrev OpCrossedNormalBase (Ψ : PiTwoOpindexing V B e) : Type (max u₂ v₂) :=
  CrossedNormalBase Ψ.toFunctor
    (fun a ↦ Opposite.op (⟨e a.unop, e a.unop, 𝟙 (e a.unop)⟩ : OneCell B)) (bwdEndEquiv e Ψ)
/-- Dual explicit normal-form category `OpCrossedNormalCat e Ψ` isomorphic to
`OpCrossedSquareCat e Ψ`, sliding `PiTwo` cells up along `Ψ`. -/
abbrev OpCrossedNormalCat (Ψ : PiTwoOpindexing V B e) : Type (max u₂ v₂) :=
  (OpCrossedNormalBase e Ψ)ᵒᵖ
/-- Endpoint injectivity fact for `OpCrossedNormalBase e Ψ`. -/
instance instFactBwdHEq : Fact (∀ {a b : Vᵒᵖ}, (Opposite.op (⟨e a.unop, e a.unop,
    𝟙 (e a.unop)⟩ : OneCell B) ⟶ Opposite.op ⟨e b.unop, e b.unop, 𝟙 (e b.unop)⟩) → a = b) :=
  ⟨bwd_hEq e⟩
/-- Canonical functor `OneCell B ⥤ OpCrossedNormalCat e Ψ`. -/
noncomputable def oneCellToOpNormal (Ψ : PiTwoOpindexing V B e) :
    OneCell B ⥤ OpCrossedNormalCat e Ψ :=
  (CrossedNormalBase.cToNormal : (OneCell B)ᵒᵖ ⥤ _).rightOp
/-- Canonical functor `PiTwoOpGrothendieck Ψ ⥤ OpCrossedNormalCat e Ψ`. -/
noncomputable def opGrothendieckToOpNormal (Ψ : PiTwoOpindexing V B e) :
    PiTwoOpGrothendieck Ψ ⥤ OpCrossedNormalCat e Ψ :=
  (CrossedNormalBase.gToNormal : Grothendieck (Ψ.toFunctor ⋙ singleObjFunctor) ⥤ _).op
/-- Canonical functor `OpCrossedSquareCat e Ψ ⥤ OpCrossedNormalCat e Ψ`. -/
noncomputable def opCrossedToNormal (Ψ : PiTwoOpindexing V B e) :
    OpCrossedSquareCat e Ψ ⥤ OpCrossedNormalCat e Ψ :=
  OpCrossedSquareCat.pushoutLift e Ψ (oneCellToOpNormal e Ψ) (opGrothendieckToOpNormal e Ψ) <| by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b u ↦ ?_
    rcases u with ⟨hu, θ⟩; rcases a with ⟨a⟩; rcases b with ⟨b⟩; dsimp only at hu θ; subst hu
    have h1 : (oneCellToOpNormal e Ψ).map
          ((piTwoUnionToOneCell e).map (⟨rfl, θ⟩ : (⟨a⟩ : PiTwoUnion V B e) ⟶ ⟨a⟩)) =
        (opGrothendieckToOpNormal e Ψ).map
          ((piTwoUnionToOpGrothendieck Ψ).map (⟨rfl, θ⟩ : (⟨a⟩ : PiTwoUnion V B e) ⟶ ⟨a⟩)) := by
      apply Quiver.Hom.unop_inj
      dsimp only [oneCellToOpNormal, opGrothendieckToOpNormal, Functor.rightOp_map, Functor.op_map,
        CrossedNormalBase.cToNormal, CrossedNormalBase.gToNormal]
      rw [piTwoUnionToOneCell_map_rfl, piTwoUnionToOpGrothendieck_map,
        PiTwoOpGrothendieck.mkHom_unop]
      simp only [eqToHom_refl, op_id]
      change CrossedNormalBase.homMk (.inl (piTwoToTwoCell θ).op) =
        (CrossedNormalBase.homMk (M₁ := (⟨Opposite.op (⟨e a, e a, 𝟙 (e a)⟩ : OneCell B)⟩ :
          OpCrossedNormalBase e Ψ)) (M₂ := ⟨Opposite.op (⟨e a, e a, 𝟙 (e a)⟩ : OneCell B)⟩)
          (.inr ⟨Opposite.op a, Opposite.op a, 𝟙 _, 𝟙 (Opposite.op a),
            (bwdEndEquiv e Ψ (Opposite.op a) θ).asHom⟩))
      exact endEquiv_comm_slide Ψ.toFunctor _ (bwdEndEquiv e Ψ) (Opposite.op a) θ _ rfl
    change (oneCellToOpNormal e Ψ).map ((piTwoUnionToOneCell e).map ⟨rfl, θ⟩) =
      eqToHom (rfl : _ = _) ≫ (opGrothendieckToOpNormal e Ψ).map
        ((piTwoUnionToOpGrothendieck Ψ).map ⟨rfl, θ⟩) ≫ eqToHom (rfl : _ = _)
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h1
/-- Compatibility identity for `normalToOpCrossed`. -/
lemma opCrossed_hEnd (Ψ : PiTwoOpindexing V B e) (a : Vᵒᵖ) (θ : Ψ.toFunctor.obj a) :
    (oneCellToOpCrossed e Ψ).op.map (bwdEndEquiv e Ψ a θ).asHom =
      eqToHom (rfl : (oneCellToOpCrossed e Ψ).op.obj
        (Opposite.op (⟨e a.unop, e a.unop, 𝟙 (e a.unop)⟩ : OneCell B)) =
        (opGrothendieckToOpCrossed e Ψ).rightOp.obj (CrossedNormalBase.grothMk _ a)) ≫
      (opGrothendieckToOpCrossed e Ψ).rightOp.map (CrossedNormalBase.grothHom (𝟙 a) θ) ≫
      eqToHom (rfl : (opGrothendieckToOpCrossed e Ψ).rightOp.obj (CrossedNormalBase.grothMk _ a) =
        (oneCellToOpCrossed e Ψ).op.obj
          (Opposite.op (⟨e a.unop, e a.unop, 𝟙 (e a.unop)⟩ : OneCell B))) := by
  have hs := Functor.congr_hom (piTwoUnionToOneCell_comp_oneCellToOpCrossed e Ψ)
    (⟨rfl, θ⟩ : (⟨a.unop⟩ : PiTwoUnion V B e) ⟶ ⟨a.unop⟩)
  have hmap : ((piTwoUnionToOneCell e).map (⟨rfl, θ⟩ :
      (⟨a.unop⟩ : PiTwoUnion V B e) ⟶ ⟨a.unop⟩)).op = (bwdEndEquiv e Ψ a θ).asHom := by
    apply Quiver.Hom.unop_inj; rw [bwdEndEquiv_asHom]; exact piTwoUnionToOneCell_map_rfl e a.unop θ
  have hs' := congrArg Quiver.Hom.op hs; simp only [Functor.comp_map, op_comp, eqToHom_op] at hs'
  change (oneCellToOpCrossed e Ψ).op.map ((piTwoUnionToOneCell e).map
      (⟨rfl, θ⟩ : (⟨a.unop⟩ : PiTwoUnion V B e) ⟶ ⟨a.unop⟩)).op = eqToHom rfl ≫
    (opGrothendieckToOpCrossed e Ψ).rightOp.map (CrossedNormalBase.grothHom (𝟙 a) θ) ≫
    eqToHom rfl at hs'
  rw [hmap] at hs'; exact hs'
/-- Canonical inverse functor `OpCrossedNormalCat e Ψ ⥤ OpCrossedSquareCat e Ψ`. -/
noncomputable def normalToOpCrossed (Ψ : PiTwoOpindexing V B e) :
    OpCrossedNormalCat e Ψ ⥤ OpCrossedSquareCat e Ψ :=
  (CrossedNormalBase.lift (oneCellToOpCrossed e Ψ).op (opGrothendieckToOpCrossed e Ψ).rightOp
    (fun _ ↦ rfl) (opCrossed_hEnd e Ψ)).leftOp
/-- Left inverse identity `opCrossedToNormal e Ψ ⋙ normalToOpCrossed e Ψ = 𝟭 _`. -/
theorem opCrossedToNormal_comp_normalToOpCrossed (Ψ : PiTwoOpindexing V B e) :
    opCrossedToNormal e Ψ ⋙ normalToOpCrossed e Ψ = 𝟭 (OpCrossedSquareCat e Ψ) := by
  apply CrossedSpanCat.functor_ext (fun X ↦ opGrothendieck_obj_eq X)
  · have h1 : oneCellToOpCrossed e Ψ ⋙ opCrossedToNormal e Ψ = oneCellToOpNormal e Ψ :=
      OpCrossedSquareCat.oneCellToOpCrossed_comp_pushoutLift _ _ _ _ _
    have hL := CrossedNormalBase.cToNormal_comp_lift (oneCellToOpCrossed e Ψ).op
      (opGrothendieckToOpCrossed e Ψ).rightOp (fun _ ↦ rfl) (opCrossed_hEnd e Ψ)
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun M₁ M₂ φ ↦ ?_
    have h1' : (oneCellToOpCrossed e Ψ ⋙ opCrossedToNormal e Ψ).map φ =
        (oneCellToOpNormal e Ψ).map φ := eq_of_heq (functor_congr_heq h1 φ)
    change (normalToOpCrossed e Ψ).map ((oneCellToOpCrossed e Ψ ⋙ opCrossedToNormal e Ψ).map φ) =
      eqToHom (rfl : _ = _) ≫ (oneCellToOpCrossed e Ψ).map φ ≫ eqToHom (rfl : _ = _)
    rw [h1']; exact congrArg Quiver.Hom.unop (Functor.congr_hom hL φ.op)
  · have h2 : opGrothendieckToOpCrossed e Ψ ⋙ opCrossedToNormal e Ψ =
        opGrothendieckToOpNormal e Ψ :=
      OpCrossedSquareCat.opGrothendieckToOpCrossed_comp_pushoutLift _ _ _ _ _
    have hR := CrossedNormalBase.gToNormal_comp_lift (oneCellToOpCrossed e Ψ).op
      (opGrothendieckToOpCrossed e Ψ).rightOp (fun _ ↦ rfl) (opCrossed_hEnd e Ψ)
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
    have h2' : (opGrothendieckToOpCrossed e Ψ ⋙ opCrossedToNormal e Ψ).map f =
        (opGrothendieckToOpNormal e Ψ).map f := eq_of_heq (functor_congr_heq h2 f)
    change (normalToOpCrossed e Ψ).map
      ((opGrothendieckToOpCrossed e Ψ ⋙ opCrossedToNormal e Ψ).map f) =
      eqToHom (rfl : _ = _) ≫ (opGrothendieckToOpCrossed e Ψ).map f ≫ eqToHom (rfl : _ = _)
    rw [h2']; rcases X with ⟨⟨⟨a⟩, u⟩⟩; rcases Y with ⟨⟨⟨b⟩, v⟩⟩
    cases Unit.ext () u; cases Unit.ext () v
    exact congrArg Quiver.Hom.unop (Functor.congr_hom hR f.unop)
private lemma heq_eqToHom_sandwich {C : Type*} [Category* C] {X₁ X₂ Y₁ Y₂ : C}
    {p₁ : X₁ = X₂} {p₂ : Y₂ = Y₁} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} (h : HEq f g) :
    f = eqToHom p₁ ≫ g ≫ eqToHom p₂ := by subst p₁ p₂; simpa using eq_of_heq h
/-- Right inverse identity `normalToOpCrossed e Ψ ⋙ opCrossedToNormal e Ψ = 𝟭 _`. -/
theorem normalToOpCrossed_comp_opCrossedToNormal (Ψ : PiTwoOpindexing V B e) :
    normalToOpCrossed e Ψ ⋙ opCrossedToNormal e Ψ = 𝟭 (OpCrossedNormalCat e Ψ) := by
  apply CrossedNormalBase.functor_ext_op
  · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ φ ↦ ?_
    have h1 : (normalToOpCrossed e Ψ).map
        ((CrossedNormalBase.cToNormal : (OneCell B)ᵒᵖ ⥤ _).op.map φ) =
        (oneCellToOpCrossed e Ψ).map φ.unop.unop :=
      congrArg Quiver.Hom.unop (eq_of_heq (functor_congr_heq
        (CrossedNormalBase.cToNormal_comp_lift _ _ _ (opCrossed_hEnd e Ψ)) φ.unop))
    have h2 : oneCellToOpCrossed e Ψ ⋙ opCrossedToNormal e Ψ = oneCellToOpNormal e Ψ :=
      OpCrossedSquareCat.oneCellToOpCrossed_comp_pushoutLift _ _ _ _ _
    have h2' : (opCrossedToNormal e Ψ).map ((oneCellToOpCrossed e Ψ).map φ.unop.unop) =
        (oneCellToOpNormal e Ψ).map φ.unop.unop := eq_of_heq (functor_congr_heq h2 φ.unop.unop)
    exact heq_eqToHom_sandwich (heq_of_eq ((congrArg (opCrossedToNormal e Ψ).map h1).trans h2'))
  · have h1 : (CrossedNormalBase.gToNormal :
          Grothendieck (Ψ.toFunctor ⋙ singleObjFunctor) ⥤ _).op ⋙ normalToOpCrossed e Ψ =
        opGrothendieckToOpCrossed e Ψ := by
      refine CategoryTheory.Functor.ext (fun X ↦ by rcases X with ⟨⟨_, _⟩⟩; rfl) fun X Y f ↦ ?_
      rcases X with ⟨⟨a, u⟩⟩; rcases Y with ⟨⟨b, v⟩⟩; cases Unit.ext () u; cases Unit.ext () v
      exact congrArg Quiver.Hom.unop (Functor.congr_hom (CrossedNormalBase.gToNormal_comp_lift _ _ _
        (opCrossed_hEnd e Ψ)) f.unop)
    have h2 : opGrothendieckToOpCrossed e Ψ ⋙ opCrossedToNormal e Ψ =
        opGrothendieckToOpNormal e Ψ :=
      OpCrossedSquareCat.opGrothendieckToOpCrossed_comp_pushoutLift _ _ _ _ _
    rw [← Functor.assoc, h1]; exact h2
/-- `oneCellToOpCrossed e Ψ` is faithful. -/
instance oneCellToOpCrossed_faithful (Ψ : PiTwoOpindexing V B e) :
    (oneCellToOpCrossed e Ψ).Faithful := by
  have hc : oneCellToOpCrossed e Ψ ⋙ opCrossedToNormal e Ψ = oneCellToOpNormal e Ψ :=
    OpCrossedSquareCat.oneCellToOpCrossed_comp_pushoutLift _ _ _ _ _
  have : (oneCellToOpCrossed e Ψ ⋙ opCrossedToNormal e Ψ).Faithful := by
    rw [hc]; dsimp only [oneCellToOpNormal]; infer_instance
  exact Functor.Faithful.of_comp (oneCellToOpCrossed e Ψ) (opCrossedToNormal e Ψ)
/-- `opGrothendieckToOpCrossed e Ψ` is faithful. -/
instance opGrothendieckToOpCrossed_faithful (Ψ : PiTwoOpindexing V B e) :
    (opGrothendieckToOpCrossed e Ψ).Faithful := by
  have hc : opGrothendieckToOpCrossed e Ψ ⋙ opCrossedToNormal e Ψ =
      opGrothendieckToOpNormal e Ψ :=
    OpCrossedSquareCat.opGrothendieckToOpCrossed_comp_pushoutLift _ _ _ _ _
  have : (opGrothendieckToOpCrossed e Ψ ⋙ opCrossedToNormal e Ψ).Faithful := by
    rw [hc]; dsimp only [opGrothendieckToOpNormal]; infer_instance
  exact Functor.Faithful.of_comp (opGrothendieckToOpCrossed e Ψ) (opCrossedToNormal e Ψ)
/-- `oneCellToOpCrossed e Ψ` is injective on objects. -/
theorem oneCellToOpCrossed_obj_injective (Ψ : PiTwoOpindexing V B e) :
    Function.Injective (oneCellToOpCrossed e Ψ).obj := fun _ _ h ↦ congrArg (fun k ↦ k.as.as) h
private lemma normalToOpCrossed_opCrossedToNormal_hom {Ψ : PiTwoOpindexing V B e}
    {M₁ M₂ : OpCrossedSquareCat e Ψ} (α : M₁ ⟶ M₂) :
    (normalToOpCrossed e Ψ).map ((opCrossedToNormal e Ψ).map α) = α := by
  rcases M₁ with ⟨⟨M₁⟩⟩; rcases M₂ with ⟨⟨M₂⟩⟩
  have h := Functor.congr_hom (opCrossedToNormal_comp_normalToOpCrossed e Ψ) α
  change (normalToOpCrossed e Ψ).map ((opCrossedToNormal e Ψ).map α) =
    eqToHom (rfl : _ = _) ≫ α ≫ eqToHom (rfl : _ = _) at h; simpa using h
/-- Canonical decomposition theorem for `OpCrossedSquareCat e Ψ`. -/
theorem opCrossedSquareCat_cases {Ψ : PiTwoOpindexing V B e} {M₁ M₂ : OpCrossedSquareCat e Ψ}
    (α : M₁ ⟶ M₂) :
    (∃ φ : M₁.as.as ⟶ M₂.as.as, (oneCellToOpCrossed e Ψ).map φ = α) ∨
      ∃ (a b : V) (φUp : M₁.as.as ⟶ ⟨e a, e a, 𝟙 (e a)⟩) (f : a ⟶ b)
        (φDown : ⟨e b, e b, 𝟙 (e b)⟩ ⟶ M₂.as.as), α = (oneCellToOpCrossed e Ψ).map φUp ≫
          (opGrothendieckToOpCrossed e Ψ).map (PiTwoOpGrothendieck.mkHom f 1) ≫
          (oneCellToOpCrossed e Ψ).map φDown := by
  rcases M₁ with ⟨⟨M₁⟩⟩; rcases M₂ with ⟨⟨M₂⟩⟩
  obtain ⟨x, hx⟩ := Quot.exists_rep (show (⟨Opposite.op M₂⟩ : OpCrossedNormalBase e Ψ) ⟶
    ⟨Opposite.op M₁⟩ from ((opCrossedToNormal e Ψ).map α).unop)
  have hα : (normalToOpCrossed e Ψ).map (Opposite.op (Quot.mk _ x)) = α := by
    have hq : Opposite.op (Quot.mk _ x) = (opCrossedToNormal e Ψ).map α := Quiver.Hom.unop_inj hx
    have hret := normalToOpCrossed_opCrossedToNormal_hom e α; rw [← hq] at hret; exact hret
  rcases x with φ | ⟨b, a, φDown, g, φUp⟩
  · exact Or.inl ⟨φ.unop, hα⟩
  · exact Or.inr ⟨a.unop, b.unop, φUp.unop, g.unop, φDown.unop, hα.symm⟩
end NormalSpecializations
end Papers.arxiv_2310_18673
