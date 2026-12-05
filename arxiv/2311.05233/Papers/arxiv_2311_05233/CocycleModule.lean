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

public import Papers.arxiv_2311_05233.InvertibleCocycle

/-!
# Left Modules over Invertible 1-Cocycles

Formalizes Section 2 of `arXiv:2311.05233` on left modules over an invertible 1-cocycle in a
braided monoidal category `C`:
- the category `CocycleMod c` of left modules over an invertible 1-cocycle `c`;
- reconstruction formulas relating the `A`-actions on `N` and `M`;
- examples: the self module `(H, A, φ_H, μ_H, μ_A, π)`, the trivial module on `𝟙_ C`, and the
  embedding functor `I_H : Mod C H.X ⥤ CocycleMod (hopfToIC H)`;
- restriction-of-scalars functors `M_{(f, g)} : CocycleMod c₂ ⥤ CocycleMod c₁`, compatibility
  with `Mod.comap` and `I_H`, and the categorical equivalences induced by invertible 1-cocycle
  isomorphisms (in particular `(π, id_H)`).

## Main declarations
- `CocycleMod`, `CocycleModHom`: left modules over `c : InvertibleCocycle C` and their category.
- `CocycleMod.smulAN_eq`, `CocycleMod.smulAM_eq`: reconstruction formulas for `φ_N` and `φ_M`.
- `CocycleMod.self`, `CocycleMod.trivial`, `modToCocycleModFunctor`: canonical examples and `I_H`.
- `cocycleModRestrictionFunctor`, `hopfRestrictionNatIso`, `hopfRestriction_comp`,
  `cocycleModRestrictionEquiv`, `cocycleModToBraceICEquiv`: restriction of scalars and induced
  categorical equivalences.

## Source correspondence
- `main.tex` Section 2, lines 578–703 (`def-pi-module`, `p-v`,
  `eq-gamma`, `fg-g`, `req-g1`, `req-g2`, `exmod1`, `modfg`, and the inline diagram and
  isomorphism remarks).

## Formalization Notes
None.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2311_05233

open CategoryTheory MonoidalCategory BraidedCategory
open scoped MonObj ComonObj HopfObj

section Definitions

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- A left module over an invertible 1-cocycle `c` consists of objects `M` and `N`, a compatible
pair of left `c.A`- and `c.H`-actions on `M`, a left `c.A`-action on `N`, and an isomorphism
`gamma : N ≅ M` intertwining the actions via `c.pi`. -/
structure CocycleMod (c : InvertibleCocycle C) where
  /-- Primary carrier object `M`. -/
  M : C
  /-- Secondary carrier object `N`. -/
  N : C
  /-- Left `c.A`-module structure on `M`. -/
  modAM :
    let := c.hopfA.toMonObj
    ModObj c.A M
  /-- Left `c.H`-module structure on `M`. -/
  modHM :
    let := c.hopfH.toMonObj
    ModObj c.H M
  /-- Action compatibility between `modAM`, `modHM`, and the cocycle action `c.smul`. -/
  compat_smul :
    let := c.hopfA.toMonObj
    let := c.hopfH.toMonObj
    let := modAM
    let := modHM
    (c.A ◁ γ[c.H, M]) ≫ γ[c.A, M] =
      c.comulA ▷ (c.H ⊗ M) ≫ tensorμ c.A c.A c.H M ≫ (c.smul ⊗ₘ γ[c.A, M]) ≫ γ[c.H, M]
  /-- Left `c.A`-module structure on `N`. -/
  modAN :
    let := c.hopfA.toMonObj
    ModObj c.A N
  /-- Underlying isomorphism `γ : N ≅ M` in `C`. -/
  gamma : N ≅ M
  /-- Compatibility of `gamma` with `modAN`, `modAM`, and `modHM`. -/
  gamma_compat :
    let := c.hopfA.toMonObj
    let := c.hopfH.toMonObj
    let := modAM
    let := modHM
    let := modAN
    γ[c.A, N] ≫ gamma.hom =
      (c.comulA ⊗ₘ gamma.hom) ≫ (α_ c.A c.A M).hom ≫ (c.pi.hom ⊗ₘ γ[c.A, M]) ≫ γ[c.H, M]

namespace CocycleMod

variable {c : InvertibleCocycle C}

/-- Left `c.A`-action morphism `c.A ⊗ X.M ⟶ X.M`. -/
def smulAM (X : CocycleMod c) : c.A ⊗ X.M ⟶ X.M :=
  @ModObj.smul C _ _ C _ _ c.A c.hopfA.toMonObj X.M X.modAM

/-- Definitional unfolding of `CocycleMod.smulAM`. -/
lemma smulAM_def (X : CocycleMod c) :
    X.smulAM = @ModObj.smul C _ _ C _ _ c.A c.hopfA.toMonObj X.M X.modAM := rfl

/-- Left `c.H`-action morphism `c.H ⊗ X.M ⟶ X.M`. -/
def smulHM (X : CocycleMod c) : c.H ⊗ X.M ⟶ X.M :=
  @ModObj.smul C _ _ C _ _ c.H c.hopfH.toMonObj X.M X.modHM

/-- Definitional unfolding of `CocycleMod.smulHM`. -/
lemma smulHM_def (X : CocycleMod c) :
    X.smulHM = @ModObj.smul C _ _ C _ _ c.H c.hopfH.toMonObj X.M X.modHM := rfl

/-- Left `c.A`-action morphism `c.A ⊗ X.N ⟶ X.N`. -/
def smulAN (X : CocycleMod c) : c.A ⊗ X.N ⟶ X.N :=
  @ModObj.smul C _ _ C _ _ c.A c.hopfA.toMonObj X.N X.modAN

/-- Definitional unfolding of `CocycleMod.smulAN`. -/
lemma smulAN_def (X : CocycleMod c) :
    X.smulAN = @ModObj.smul C _ _ C _ _ c.A c.hopfA.toMonObj X.N X.modAN := rfl

/-- Unit axiom for `X.smulAM`. -/
@[reassoc]
lemma one_smulAM (X : CocycleMod c) : (c.oneA ▷ X.M) ≫ X.smulAM = (λ_ X.M).hom :=
  let := c.hopfA.toMonObj
  let := X.modAM
  ModObj.one_smul_self c.A X.M

/-- Associativity axiom for `X.smulAM`. -/
@[reassoc]
lemma mul_smulAM (X : CocycleMod c) :
    (c.mulA ▷ X.M) ≫ X.smulAM = (α_ c.A c.A X.M).hom ≫ (c.A ◁ X.smulAM) ≫ X.smulAM :=
  let := c.hopfA.toMonObj
  let := X.modAM
  ModObj.mul_smul_self c.A X.M

/-- Unit axiom for `X.smulHM`. -/
@[reassoc]
lemma one_smulHM (X : CocycleMod c) : (c.oneH ▷ X.M) ≫ X.smulHM = (λ_ X.M).hom :=
  let := c.hopfH.toMonObj
  let := X.modHM
  ModObj.one_smul_self c.H X.M

/-- Associativity axiom for `X.smulHM`. -/
@[reassoc]
lemma mul_smulHM (X : CocycleMod c) :
    (c.mulH ▷ X.M) ≫ X.smulHM = (α_ c.H c.H X.M).hom ≫ (c.H ◁ X.smulHM) ≫ X.smulHM :=
  let := c.hopfH.toMonObj
  let := X.modHM
  ModObj.mul_smul_self c.H X.M

/-- Unit axiom for `X.smulAN`. -/
@[reassoc]
lemma one_smulAN (X : CocycleMod c) : (c.oneA ▷ X.N) ≫ X.smulAN = (λ_ X.N).hom :=
  let := c.hopfA.toMonObj
  let := X.modAN
  ModObj.one_smul_self c.A X.N

/-- Associativity axiom for `X.smulAN`. -/
@[reassoc]
lemma mul_smulAN (X : CocycleMod c) :
    (c.mulA ▷ X.N) ≫ X.smulAN = (α_ c.A c.A X.N).hom ≫ (c.A ◁ X.smulAN) ≫ X.smulAN :=
  let := c.hopfA.toMonObj
  let := X.modAN
  ModObj.mul_smul_self c.A X.N

/-- Action compatibility restated in terms of `X.smulAM` and `X.smulHM`. -/
@[reassoc]
lemma compat_smul_eq (X : CocycleMod c) :
    (c.A ◁ X.smulHM) ≫ X.smulAM =
      c.comulA ▷ (c.H ⊗ X.M) ≫ tensorμ c.A c.A c.H X.M ≫ (c.smul ⊗ₘ X.smulAM) ≫ X.smulHM :=
  X.compat_smul

/-- Compatibility of `X.gamma` restated in terms of `X.smulAN`, `X.smulAM`, and `X.smulHM`. -/
@[reassoc]
lemma gamma_compat_eq (X : CocycleMod c) :
    X.smulAN ≫ X.gamma.hom =
      (c.comulA ⊗ₘ X.gamma.hom) ≫ (α_ c.A c.A X.M).hom ≫ (c.pi.hom ⊗ₘ X.smulAM) ≫ X.smulHM :=
  X.gamma_compat

end CocycleMod

/-- A morphism of left modules over an invertible 1-cocycle `c` is a pair `(h, l)` of module
morphisms intertwining `X.gamma` and `Y.gamma`. -/
@[ext]
structure CocycleModHom {c : InvertibleCocycle C} (X Y : CocycleMod c) where
  /-- Morphism `X.M ⟶ Y.M` on primary carriers. -/
  h : X.M ⟶ Y.M
  /-- Morphism `X.N ⟶ Y.N` on secondary carriers. -/
  l : X.N ⟶ Y.N
  /-- `h` is a left `c.A`-module morphism. -/
  isModHomA_h :
    let := c.hopfA.toMonObj
    let := X.modAM
    let := Y.modAM
    IsModHom c.A h
  /-- `h` is a left `c.H`-module morphism. -/
  isModHomH_h :
    let := c.hopfH.toMonObj
    let := X.modHM
    let := Y.modHM
    IsModHom c.H h
  /-- `l` is a left `c.A`-module morphism. -/
  isModHomA_l :
    let := c.hopfA.toMonObj
    let := X.modAN
    let := Y.modAN
    IsModHom c.A l
  /-- Compatibility with the underlying isomorphisms: `X.gamma.hom ≫ h = l ≫ Y.gamma.hom`. -/
  hom_gamma : X.gamma.hom ≫ h = l ≫ Y.gamma.hom

namespace CocycleModHom

/-- Identity morphism on a left module over an invertible 1-cocycle. -/
def id {c : InvertibleCocycle C} (X : CocycleMod c) : CocycleModHom X X where
  h := 𝟙 X.M
  l := 𝟙 X.N
  isModHomA_h := let := c.hopfA.toMonObj; let := X.modAM; inferInstance
  isModHomH_h := let := c.hopfH.toMonObj; let := X.modHM; inferInstance
  isModHomA_l := let := c.hopfA.toMonObj; let := X.modAN; inferInstance
  hom_gamma := by rw [Category.comp_id, Category.id_comp]

/-- Composition of morphisms of left modules over an invertible 1-cocycle. -/
def comp {c : InvertibleCocycle C} {X Y Z : CocycleMod c}
    (u : CocycleModHom X Y) (v : CocycleModHom Y Z) : CocycleModHom X Z where
  h := u.h ≫ v.h
  l := u.l ≫ v.l
  isModHomA_h :=
    let := c.hopfA.toMonObj; let := X.modAM; let := Y.modAM; let := Z.modAM
    have := u.isModHomA_h; have := v.isModHomA_h; inferInstance
  isModHomH_h :=
    let := c.hopfH.toMonObj; let := X.modHM; let := Y.modHM; let := Z.modHM
    have := u.isModHomH_h; have := v.isModHomH_h; inferInstance
  isModHomA_l :=
    let := c.hopfA.toMonObj; let := X.modAN; let := Y.modAN; let := Z.modAN
    have := u.isModHomA_l; have := v.isModHomA_l; inferInstance
  hom_gamma := by rw [← Category.assoc, u.hom_gamma, Category.assoc, v.hom_gamma, Category.assoc]

end CocycleModHom

/-- Category of left modules over an invertible 1-cocycle `c`. -/
instance {c : InvertibleCocycle C} : Category (CocycleMod c) where
  Hom := CocycleModHom
  id := CocycleModHom.id
  comp := CocycleModHom.comp
  id_comp u := by ext <;> exact Category.id_comp _
  comp_id u := by ext <;> exact Category.comp_id _
  assoc u v w := by ext <;> exact Category.assoc _ _ _

namespace CocycleModHom

variable {c : InvertibleCocycle C}

/-- Extensionality for morphisms in `CocycleMod c`. -/
@[ext]
lemma hom_ext {X Y : CocycleMod c} {u v : X ⟶ Y} (hh : u.h = v.h) (hl : u.l = v.l) : u = v :=
  CocycleModHom.ext hh hl

@[simp]
lemma id_h (X : CocycleMod c) : (𝟙 X : X ⟶ X).h = 𝟙 X.M := rfl

@[simp]
lemma id_l (X : CocycleMod c) : (𝟙 X : X ⟶ X).l = 𝟙 X.N := rfl

@[simp]
lemma comp_h {X Y Z : CocycleMod c} (u : X ⟶ Y) (v : Y ⟶ Z) : (u ≫ v).h = u.h ≫ v.h := rfl

@[simp]
lemma comp_l {X Y Z : CocycleMod c} (u : X ⟶ Y) (v : Y ⟶ Z) : (u ≫ v).l = u.l ≫ v.l := rfl

/-- Equivariance of `u.h` for the left `c.A`-actions. -/
@[reassoc]
lemma h_smulAM {X Y : CocycleMod c} (u : X ⟶ Y) :
    X.smulAM ≫ u.h = (c.A ◁ u.h) ≫ Y.smulAM :=
  let := c.hopfA.toMonObj
  let := X.modAM
  let := Y.modAM
  have := u.isModHomA_h
  IsModHom.smul_hom

/-- Equivariance of `u.h` for the left `c.H`-actions. -/
@[reassoc]
lemma h_smulHM {X Y : CocycleMod c} (u : X ⟶ Y) :
    X.smulHM ≫ u.h = (c.H ◁ u.h) ≫ Y.smulHM :=
  let := c.hopfH.toMonObj
  let := X.modHM
  let := Y.modHM
  have := u.isModHomH_h
  IsModHom.smul_hom

/-- Equivariance of `u.l` for the left `c.A`-actions on `N`. -/
@[reassoc]
lemma l_smulAN {X Y : CocycleMod c} (u : X ⟶ Y) :
    X.smulAN ≫ u.l = (c.A ◁ u.l) ≫ Y.smulAN :=
  let := c.hopfA.toMonObj
  let := X.modAN
  let := Y.modAN
  have := u.isModHomA_l
  IsModHom.smul_hom

/-- Compatibility of a morphism with `gamma`, with reassoc form. -/
@[reassoc]
lemma hom_gamma_eq {X Y : CocycleMod c} (u : X ⟶ Y) :
    X.gamma.hom ≫ u.h = u.l ≫ Y.gamma.hom :=
  u.hom_gamma

/-- The secondary component `u.l` of a morphism `u : X ⟶ Y` is uniquely determined by `u.h`. -/
lemma l_eq {X Y : CocycleMod c} (u : X ⟶ Y) :
    u.l = X.gamma.hom ≫ u.h ≫ Y.gamma.inv := by
  rw [← Category.assoc, u.hom_gamma, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Extensionality for morphisms in `CocycleMod c` using only the primary component `h`. -/
lemma hom_ext_h {X Y : CocycleMod c} {u v : X ⟶ Y} (hh : u.h = v.h) : u = v :=
  hom_ext hh (by rw [u.l_eq, v.l_eq, hh])

end CocycleModHom

end Definitions

section Reconstruction

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

namespace CocycleMod

variable {c : InvertibleCocycle C}

/-- Reconstruction of the `c.A`-action on `X.N` from the `c.A`- and `c.H`-actions on `X.M`. -/
theorem smulAN_eq (X : CocycleMod c) :
    X.smulAN =
      (c.comulA ⊗ₘ X.gamma.hom) ≫ (α_ c.A c.A X.M).hom ≫
        (c.pi.hom ⊗ₘ X.smulAM) ≫ X.smulHM ≫ X.gamma.inv := by
  rw [← Category.comp_id X.smulAN, ← X.gamma.hom_inv_id, ← Category.assoc, X.gamma_compat_eq]
  simp only [Category.assoc]

/-- Reconstruction of the `c.A`-action on `X.M` from the `c.A`-action on `X.N`, the `c.H`-action
on `X.M`, and the antipode of `c.H`. -/
theorem smulAM_eq (X : CocycleMod c) :
    X.smulAM =
      (c.comulA ⊗ₘ X.gamma.inv) ≫ (α_ c.A c.A X.N).hom ≫
        ((c.pi.hom ≫ c.antipodeH) ⊗ₘ (X.smulAN ≫ X.gamma.hom)) ≫ X.smulHM := by
  let := c.hopfA.toComonObj
  let := c.hopfH.toComonObj
  have := c.isComonHom_pi
  have htr {X₁ X₂ Y₁ Y₂ Y₃ : C} (f : X₁ ⟶ X₂) (g₁ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₃) :
      f ⊗ₘ (g₁ ≫ g₂) = (X₁ ◁ g₁) ≫ (f ⊗ₘ g₂) := by
    conv_lhs =>
      rw [← Category.id_comp f, ← tensorHom_comp_tensorHom (𝟙 X₁) g₁ f g₂, id_tensorHom]
  have htl {X₁ X₂ Y₁ Y₂ Y₃ : C} (f : X₁ ⟶ X₂) (g₁ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₃) :
      f ⊗ₘ (g₁ ≫ g₂) = (f ⊗ₘ g₁) ≫ (X₂ ◁ g₂) := by
    conv_lhs =>
      rw [← Category.comp_id f, ← tensorHom_comp_tensorHom f g₁ (𝟙 X₂) g₂, id_tensorHom]
  have hsplit :
      ((c.pi.hom ≫ c.antipodeH) ⊗ₘ
          ((c.comulA ⊗ₘ X.gamma.hom) ≫ (α_ c.A c.A X.M).hom ≫
            (c.pi.hom ⊗ₘ X.smulAM) ≫ X.smulHM)) =
        (c.A ◁ (c.comulA ⊗ₘ X.gamma.hom)) ≫ (c.A ◁ (α_ c.A c.A X.M).hom) ≫
          ((c.pi.hom ≫ c.antipodeH) ⊗ₘ (c.pi.hom ▷ (c.A ⊗ X.M))) ≫
          (c.H ◁ (c.H ◁ X.smulAM)) ≫ (c.H ◁ X.smulHM) := by
    have hs :
        ((c.pi.hom ≫ c.antipodeH) ⊗ₘ (c.pi.hom ⊗ₘ X.smulAM)) =
          ((c.pi.hom ≫ c.antipodeH) ⊗ₘ (c.pi.hom ▷ (c.A ⊗ X.M))) ≫
            (c.H ◁ (c.H ◁ X.smulAM)) := by
      conv_lhs =>
        rw [tensorHom_def c.pi.hom X.smulAM, ← Category.comp_id (c.pi.hom ≫ c.antipodeH),
          ← tensorHom_comp_tensorHom (c.pi.hom ≫ c.antipodeH) (c.pi.hom ▷ (c.A ⊗ X.M)) (𝟙 c.H),
          id_tensorHom]
    calc
      ((c.pi.hom ≫ c.antipodeH) ⊗ₘ
          ((c.comulA ⊗ₘ X.gamma.hom) ≫ (α_ c.A c.A X.M).hom ≫
            (c.pi.hom ⊗ₘ X.smulAM) ≫ X.smulHM)) =
        (c.A ◁ (c.comulA ⊗ₘ X.gamma.hom)) ≫
          ((c.pi.hom ≫ c.antipodeH) ⊗ₘ
            ((α_ c.A c.A X.M).hom ≫ (c.pi.hom ⊗ₘ X.smulAM) ≫ X.smulHM)) := by
        rw [htr]
      _ = (c.A ◁ (c.comulA ⊗ₘ X.gamma.hom)) ≫ (c.A ◁ (α_ c.A c.A X.M).hom) ≫
            ((c.pi.hom ≫ c.antipodeH) ⊗ₘ ((c.pi.hom ⊗ₘ X.smulAM) ≫ X.smulHM)) := by
        rw [htr]
      _ = (c.A ◁ (c.comulA ⊗ₘ X.gamma.hom)) ≫ (c.A ◁ (α_ c.A c.A X.M).hom) ≫
            ((c.pi.hom ≫ c.antipodeH) ⊗ₘ (c.pi.hom ⊗ₘ X.smulAM)) ≫ (c.H ◁ X.smulHM) := by
        rw [htl]
      _ = (c.A ◁ (c.comulA ⊗ₘ X.gamma.hom)) ≫ (c.A ◁ (α_ c.A c.A X.M).hom) ≫
            ((c.pi.hom ≫ c.antipodeH) ⊗ₘ (c.pi.hom ▷ (c.A ⊗ X.M))) ≫
            (c.H ◁ (c.H ◁ X.smulAM)) ≫ (c.H ◁ X.smulHM) := by
        rw [hs]; simp only [Category.assoc]
  have hgamma :
      (c.comulA ⊗ₘ X.gamma.inv) ≫ (α_ c.A c.A X.N).hom ≫
          (c.A ◁ (c.comulA ⊗ₘ X.gamma.hom)) =
        c.comulA ▷ X.M ≫ (α_ c.A c.A X.M).hom ≫ (c.A ◁ (c.comulA ▷ X.M)) := by
    have hc1 :
        ((c.A ⊗ c.A) ◁ X.gamma.inv) ≫ (α_ c.A c.A X.N).hom =
          (α_ c.A c.A X.M).hom ≫ (c.A ◁ (c.A ◁ X.gamma.inv)) := by
      rw [associator_naturality_right]
    have hc2 :
        (c.A ◁ X.gamma.inv) ≫ (c.comulA ⊗ₘ X.gamma.hom) = c.comulA ▷ X.M := by
      rw [tensorHom_def', ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
        Category.id_comp]
    rw [tensorHom_def, Category.assoc, reassoc_of% hc1, ← whiskerLeft_comp, hc2]
  have hmul :
      (c.H ◁ (c.H ◁ X.smulAM)) ≫ (c.H ◁ X.smulHM) ≫ X.smulHM =
        (α_ c.H c.H (c.A ⊗ X.M)).inv ≫ (c.mulH ▷ (c.A ⊗ X.M)) ≫
          (c.H ◁ X.smulAM) ≫ X.smulHM := by
    have hm : (c.H ◁ X.smulHM) ≫ X.smulHM = (α_ c.H c.H X.M).inv ≫ (c.mulH ▷ X.M) ≫ X.smulHM := by
      rw [Iso.eq_inv_comp, X.mul_smulHM]
    rw [hm, ← Category.assoc (c.H ◁ (c.H ◁ X.smulAM)), associator_inv_naturality_right,
      Category.assoc, whisker_exchange_assoc]
  have hpi :
      ((c.pi.hom ≫ c.antipodeH) ⊗ₘ (c.pi.hom ▷ (c.A ⊗ X.M))) ≫ (α_ c.H c.H (c.A ⊗ X.M)).inv =
        (α_ c.A c.A (c.A ⊗ X.M)).inv ≫
          (((c.pi.hom ≫ c.antipodeH) ⊗ₘ c.pi.hom) ▷ (c.A ⊗ X.M)) := by
    rw [← tensorHom_id, associator_inv_naturality, tensorHom_id]
  have hcom :
      (α_ c.A c.A X.M).hom ≫ (c.A ◁ (c.comulA ▷ X.M)) ≫
          (c.A ◁ (α_ c.A c.A X.M).hom) ≫ (α_ c.A c.A (c.A ⊗ X.M)).inv =
        (((c.A ◁ c.comulA) ≫ (α_ c.A c.A c.A).inv) ▷ X.M) ≫ (α_ (c.A ⊗ c.A) c.A X.M).hom := by
    have ha1 :
        (α_ c.A c.A X.M).hom ≫ (c.A ◁ (c.comulA ▷ X.M)) =
          ((c.A ◁ c.comulA) ▷ X.M) ≫ (α_ c.A (c.A ⊗ c.A) X.M).hom := by
      rw [associator_naturality_middle]
    have ha2 :
        (α_ c.A (c.A ⊗ c.A) X.M).hom ≫ (c.A ◁ (α_ c.A c.A X.M).hom) ≫
            (α_ c.A c.A (c.A ⊗ X.M)).inv =
          ((α_ c.A c.A c.A).inv ▷ X.M) ≫ (α_ (c.A ⊗ c.A) c.A X.M).hom := by
      monoidal
    rw [reassoc_of% ha1, ha2, ← comp_whiskerRight_assoc]
  have hant :
      c.comulA ≫ ((c.pi.hom ≫ c.antipodeH) ⊗ₘ c.pi.hom) ≫ c.mulH =
        c.counitA ≫ c.oneH := by
    let := c.hopfH
    have hp : ((c.pi.hom ≫ c.antipodeH) ⊗ₘ c.pi.hom) =
        (c.pi.hom ⊗ₘ c.pi.hom) ≫ (c.antipodeH ▷ c.H) := by
      rw [← Category.comp_id c.pi.hom, ← tensorHom_comp_tensorHom, Category.comp_id, tensorHom_id]
    rw [hp, ← Category.assoc c.comulA, ← IsComonHom.hom_comul_assoc (f := c.pi.hom),
      Category.assoc, Category.assoc, HopfObj.antipode_left, ← Category.assoc,
      IsComonHom.hom_counit]
  have hfin :
      c.comulA ▷ X.M ≫ (((c.A ◁ c.comulA) ≫ (α_ c.A c.A c.A).inv) ▷ X.M) ≫
          (α_ (c.A ⊗ c.A) c.A X.M).hom ≫
          ((((c.pi.hom ≫ c.antipodeH) ⊗ₘ c.pi.hom) ▷ (c.A ⊗ X.M))) ≫
          (c.mulH ▷ (c.A ⊗ X.M)) ≫ (c.H ◁ X.smulAM) ≫ X.smulHM =
        X.smulAM := by
    have hco :
        c.comulA ▷ X.M ≫ (((c.A ◁ c.comulA) ≫ (α_ c.A c.A c.A).inv) ▷ X.M) =
          (c.comulA ≫ (c.comulA ▷ c.A)) ▷ X.M := by
      rw [← comp_whiskerRight, ComonObj.comul_assoc_flip]
    have ha :
        (α_ (c.A ⊗ c.A) c.A X.M).hom ≫
            (((c.pi.hom ≫ c.antipodeH) ⊗ₘ c.pi.hom) ▷ (c.A ⊗ X.M)) ≫
            (c.mulH ▷ (c.A ⊗ X.M)) =
          (((((c.pi.hom ≫ c.antipodeH) ⊗ₘ c.pi.hom) ≫ c.mulH) ▷ c.A) ▷ X.M) ≫
            (α_ c.H c.A X.M).hom := by
      rw [← comp_whiskerRight, associator_naturality_left]
    have hc :
        (c.comulA ≫ (c.comulA ▷ c.A)) ▷ X.M ≫
            (((((c.pi.hom ≫ c.antipodeH) ⊗ₘ c.pi.hom) ≫ c.mulH) ▷ c.A) ▷ X.M) =
          ((λ_ c.A).inv ≫ (c.oneH ▷ c.A)) ▷ X.M := by
      rw [← comp_whiskerRight]
      congr 1
      rw [Category.assoc c.comulA, ← comp_whiskerRight, hant, comp_whiskerRight,
        ComonObj.counit_comul_assoc]
    have hmon :
        ((λ_ c.A).inv ▷ X.M) ≫ ((c.oneH ▷ c.A) ▷ X.M) ≫ (α_ c.H c.A X.M).hom ≫
            (c.H ◁ X.smulAM) ≫ X.smulHM =
          X.smulAM := by
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, X.one_smulHM,
        leftUnitor_naturality]
      have hl : ((λ_ c.A).inv ▷ X.M) ≫ (α_ (𝟙_ C) c.A X.M).hom ≫ (λ_ (c.A ⊗ X.M)).hom =
          𝟙 (c.A ⊗ X.M) := by
        monoidal
      rw [reassoc_of% hl]
    rw [← Category.assoc (c.comulA ▷ X.M), hco, reassoc_of% ha, reassoc_of% hc,
      comp_whiskerRight_assoc, hmon]
  rw [X.gamma_compat_eq, hsplit]
  simp only [Category.assoc]
  rw [reassoc_of% hgamma, hmul, reassoc_of% hpi]
  slice_rhs 2 5 => rw [hcom]
  simp only [Category.assoc]
  exact hfin.symm

end CocycleMod

end Reconstruction

section Examples

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

namespace CocycleMod

/-- Self module `(c.H, c.A, φ_H, μ_H, μ_A, π)` associated to an invertible 1-cocycle `c`. -/
def self (c : InvertibleCocycle C) : CocycleMod c where
  M := c.H
  N := c.A
  modAM := c.modH
  modHM := let := c.hopfH.toMonObj; ModObj.regular c.H
  compat_smul := by
    let := c.hopfA.toBimonObj
    let := c.hopfH.toMonObj
    let := c.modH
    simpa only [ModObj.smul_eq_mul, InvertibleCocycle.smul_def] using c.isModAlg.smul_mul
  modAN := let := c.hopfA.toMonObj; ModObj.regular c.A
  gamma := c.pi
  gamma_compat := by
    let := c.hopfA.toMonObj
    let := c.hopfH.toMonObj
    let := c.modH
    simpa only [ModObj.smul_eq_mul, InvertibleCocycle.smul_def] using c.cocycle_eq_smul

@[simp]
lemma self_M (c : InvertibleCocycle C) : (CocycleMod.self c).M = c.H := rfl

@[simp]
lemma self_N (c : InvertibleCocycle C) : (CocycleMod.self c).N = c.A := rfl

@[simp]
lemma self_gamma (c : InvertibleCocycle C) : (CocycleMod.self c).gamma = c.pi := rfl

@[simp]
lemma self_smulAM (c : InvertibleCocycle C) : (CocycleMod.self c).smulAM = c.smul := rfl

@[simp]
lemma self_smulHM (c : InvertibleCocycle C) : (CocycleMod.self c).smulHM = c.mulH := rfl

@[simp]
lemma self_smulAN (c : InvertibleCocycle C) : (CocycleMod.self c).smulAN = c.mulA := rfl

/-- Trivial module `(𝟙_ C, 𝟙_ C, ε_A, ε_H, ε_A, id_{𝟙_ C})` over an invertible 1-cocycle `c`. -/
def trivial (c : InvertibleCocycle C) : CocycleMod c where
  M := 𝟙_ C
  N := 𝟙_ C
  modAM := let := c.hopfA.toBimonObj; trivialModObj c.A
  modHM := let := c.hopfH.toBimonObj; trivialModObj c.H
  compat_smul := by
    let := c.hopfA.toBimonObj
    let := c.hopfH.toBimonObj
    change (c.A ◁ ((ρ_ c.H).hom ≫ c.counitH)) ≫ (ρ_ c.A).hom ≫ c.counitA =
      c.comulA ▷ (c.H ⊗ 𝟙_ C) ≫ tensorμ c.A c.A c.H (𝟙_ C) ≫
        (c.smul ⊗ₘ ((ρ_ c.A).hom ≫ c.counitA)) ≫ (ρ_ c.H).hom ≫ c.counitH
    have hL :
        (c.A ◁ ((ρ_ c.H).hom ≫ c.counitH)) ≫ (ρ_ c.A).hom ≫ c.counitA =
          (c.counitA ⊗ₘ (c.counitH ▷ 𝟙_ C)) ≫ (𝟙_ C ◁ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).hom := by
      rw [← rightUnitor_naturality c.counitH, ← rightUnitor_naturality c.counitA,
        whiskerLeft_comp_assoc, whisker_exchange_assoc, ← tensorHom_def'_assoc]
    have hR1 :
        (c.smul ⊗ₘ ((ρ_ c.A).hom ≫ c.counitA)) ≫ (ρ_ c.H).hom ≫ c.counitH =
          ((c.counitA ⊗ₘ c.counitH) ⊗ₘ (c.counitA ▷ 𝟙_ C)) ≫
            ((λ_ (𝟙_ C)).hom ⊗ₘ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).hom := by
      calc (c.smul ⊗ₘ ((ρ_ c.A).hom ≫ c.counitA)) ≫ (ρ_ c.H).hom ≫ c.counitH
          = (c.smul ⊗ₘ (c.counitA ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom)) ≫
              (c.counitH ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom) := by
            rw [← rightUnitor_naturality c.counitA, ← rightUnitor_naturality c.counitH]
        _ = ((c.smul ≫ c.counitH) ⊗ₘ ((c.counitA ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom) ≫ 𝟙 (𝟙_ C))) ≫
              (ρ_ (𝟙_ C)).hom := by
            rw [← Category.assoc, ← tensorHom_id c.counitH (𝟙_ C), tensorHom_comp_tensorHom]
        _ = ((c.counitA ⊗ₘ c.counitH) ⊗ₘ (c.counitA ▷ 𝟙_ C)) ≫
              ((λ_ (𝟙_ C)).hom ⊗ₘ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).hom := by
            rw [c.counit_smul, Category.comp_id, ← tensorHom_comp_tensorHom_assoc]
    have hnat :
        tensorμ c.A c.A c.H (𝟙_ C) ≫ ((c.counitA ⊗ₘ c.counitH) ⊗ₘ (c.counitA ▷ 𝟙_ C)) =
          ((c.counitA ⊗ₘ c.counitA) ⊗ₘ (c.counitH ▷ 𝟙_ C)) ≫
            tensorμ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) := by
      simpa only [id_tensorHom_id, tensorHom_id] using
        (tensorμ_natural c.counitA c.counitA c.counitH (𝟙 (𝟙_ C))).symm
    have hcom :
        c.comulA ▷ (c.H ⊗ 𝟙_ C) ≫ ((c.counitA ⊗ₘ c.counitA) ⊗ₘ (c.counitH ▷ 𝟙_ C)) =
          (c.counitA ⊗ₘ (c.counitH ▷ 𝟙_ C)) ≫ ((λ_ (𝟙_ C)).inv ▷ (𝟙_ C ⊗ 𝟙_ C)) := by
      have hc : c.comulA ≫ (c.counitA ⊗ₘ c.counitA) = c.counitA ≫ (λ_ (𝟙_ C)).inv := by
        rw [tensorHom_def, ComonObj.counit_comul_assoc, leftUnitor_inv_naturality]
      calc c.comulA ▷ (c.H ⊗ 𝟙_ C) ≫ ((c.counitA ⊗ₘ c.counitA) ⊗ₘ (c.counitH ▷ 𝟙_ C))
          = (c.comulA ≫ (c.counitA ⊗ₘ c.counitA)) ⊗ₘ (𝟙 (c.H ⊗ 𝟙_ C) ≫ c.counitH ▷ 𝟙_ C) := by
            rw [← tensorHom_id c.comulA (c.H ⊗ 𝟙_ C), tensorHom_comp_tensorHom]
        _ = (c.counitA ≫ (λ_ (𝟙_ C)).inv) ⊗ₘ ((c.counitH ▷ 𝟙_ C) ≫ 𝟙 (𝟙_ C ⊗ 𝟙_ C)) := by
            rw [hc, Category.id_comp, Category.comp_id]
        _ = (c.counitA ⊗ₘ (c.counitH ▷ 𝟙_ C)) ≫ ((λ_ (𝟙_ C)).inv ▷ (𝟙_ C ⊗ 𝟙_ C)) := by
            rw [← tensorHom_comp_tensorHom c.counitA (c.counitH ▷ 𝟙_ C) (λ_ (𝟙_ C)).inv,
              tensorHom_id]
    have hmon :
        ((λ_ (𝟙_ C)).inv ▷ (𝟙_ C ⊗ 𝟙_ C)) ≫ tensorμ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) ≫
            ((λ_ (𝟙_ C)).hom ⊗ₘ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).hom =
          (𝟙_ C ◁ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).hom := by
      dsimp only [tensorμ]
      rw [braiding_tensorUnit_left]
      monoidal
    rw [hL, hR1, ← Category.assoc (tensorμ c.A c.A c.H (𝟙_ C)), hnat]
    simp only [← Category.assoc]
    rw [hcom]
    simp only [Category.assoc, hmon]
  modAN := let := c.hopfA.toBimonObj; trivialModObj c.A
  gamma := Iso.refl (𝟙_ C)
  gamma_compat := by
    let := c.hopfA.toBimonObj
    let := c.hopfH.toBimonObj
    have := c.isComonHom_pi
    change ((ρ_ c.A).hom ≫ c.counitA) ≫ 𝟙 (𝟙_ C) =
      (c.comulA ⊗ₘ 𝟙 (𝟙_ C)) ≫ (α_ c.A c.A (𝟙_ C)).hom ≫
        (c.pi.hom ⊗ₘ ((ρ_ c.A).hom ≫ c.counitA)) ≫ (ρ_ c.H).hom ≫ c.counitH
    rw [Category.comp_id, ← rightUnitor_naturality c.counitH,
      ← rightUnitor_naturality c.counitA]
    have hsplit :
        (c.pi.hom ⊗ₘ ((c.counitA ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom)) ≫
            ((c.counitH ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom) =
          (c.counitA ▷ (c.A ⊗ 𝟙_ C)) ≫ (𝟙_ C ◁ (c.counitA ▷ 𝟙_ C)) ≫
            (𝟙_ C ◁ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).hom := by
      calc (c.pi.hom ⊗ₘ ((c.counitA ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom)) ≫
              ((c.counitH ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom)
          = ((c.pi.hom ≫ c.counitH) ⊗ₘ (((c.counitA ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom) ≫ 𝟙 (𝟙_ C))) ≫
              (ρ_ (𝟙_ C)).hom := by
            rw [← Category.assoc, ← tensorHom_id c.counitH (𝟙_ C), tensorHom_comp_tensorHom]
        _ = (c.counitA ⊗ₘ ((c.counitA ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom)) ≫ (ρ_ (𝟙_ C)).hom := by
            rw [IsComonHom.hom_counit, Category.comp_id]
        _ = (c.counitA ▷ (c.A ⊗ 𝟙_ C)) ≫ (𝟙_ C ◁ (c.counitA ▷ 𝟙_ C)) ≫
              (𝟙_ C ◁ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).hom := by
            rw [tensorHom_def, Category.assoc, whiskerLeft_comp_assoc]
    have hc :
        (c.comulA ⊗ₘ 𝟙 (𝟙_ C)) ≫ (α_ c.A c.A (𝟙_ C)).hom ≫ (c.counitA ▷ (c.A ⊗ 𝟙_ C)) =
          ((λ_ c.A).inv ▷ 𝟙_ C) ≫ (α_ (𝟙_ C) c.A (𝟙_ C)).hom := by
      rw [tensorHom_id, ← associator_naturality_left, ← comp_whiskerRight_assoc,
        ComonObj.counit_comul]
    have hm :
        ((λ_ c.A).inv ▷ 𝟙_ C) ≫ (α_ (𝟙_ C) c.A (𝟙_ C)).hom ≫ (𝟙_ C ◁ (c.counitA ▷ 𝟙_ C)) ≫
            (𝟙_ C ◁ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).hom =
          (c.counitA ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom := by
      rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        ← leftUnitor_inv_naturality, comp_whiskerRight_assoc]
      congr 1
      monoidal
    rw [hsplit]
    slice_rhs 1 3 => rw [hc]
    simp only [Category.assoc]
    exact hm.symm

@[simp]
lemma trivial_M (c : InvertibleCocycle C) : (CocycleMod.trivial c).M = 𝟙_ C := rfl

@[simp]
lemma trivial_N (c : InvertibleCocycle C) : (CocycleMod.trivial c).N = 𝟙_ C := rfl

@[simp]
lemma trivial_gamma (c : InvertibleCocycle C) : (CocycleMod.trivial c).gamma = Iso.refl (𝟙_ C) :=
  rfl

@[simp]
lemma trivial_smulAM (c : InvertibleCocycle C) :
    (CocycleMod.trivial c).smulAM = (ρ_ c.A).hom ≫ c.counitA := rfl

@[simp]
lemma trivial_smulHM (c : InvertibleCocycle C) :
    (CocycleMod.trivial c).smulHM = (ρ_ c.H).hom ≫ c.counitH := rfl

@[simp]
lemma trivial_smulAN (c : InvertibleCocycle C) :
    (CocycleMod.trivial c).smulAN = (ρ_ c.A).hom ≫ c.counitA := rfl

end CocycleMod

/-- Object part of the embedding functor `I_H : Mod C H.X ⥤ CocycleMod (hopfToIC H)`. -/
def modToCocycleModObj (H : Hopf C) (X : Mod C H.X) : CocycleMod (hopfToIC H) where
  M := X.X
  N := X.X
  modAM := X.mod
  modHM := let := H.hopf.toBimonObj; trivialModAction H.X X.X
  compat_smul := by
    let := H.hopf.toBimonObj
    change (H.X ◁ (ε[H.X] ▷ X.X ≫ (λ_ X.X).hom)) ≫ γ[H.X,X.X] =
      Δ[H.X] ▷ (H.X ⊗ X.X) ≫ tensorμ H.X H.X H.X X.X ≫
        ((ε[H.X] ▷ H.X ≫ (λ_ H.X).hom) ⊗ₘ γ[H.X,X.X]) ≫ ε[H.X] ▷ X.X ≫ (λ_ X.X).hom
    have hsplit :
        ((ε[H.X] ▷ H.X ≫ (λ_ H.X).hom) ⊗ₘ γ[H.X,X.X]) ≫ ε[H.X] ▷ X.X =
          ((ε[H.X] ⊗ₘ ε[H.X]) ⊗ₘ 𝟙 (H.X ⊗ X.X)) ≫
            ((λ_ (𝟙_ C)).hom ⊗ₘ γ[H.X,X.X]) := by
      calc ((ε[H.X] ▷ H.X ≫ (λ_ H.X).hom) ⊗ₘ γ[H.X,X.X]) ≫ ε[H.X] ▷ X.X
          = ((ε[H.X] ▷ H.X ≫ (λ_ H.X).hom) ≫ ε[H.X]) ⊗ₘ (γ[H.X,X.X] ≫ 𝟙 X.X) := by
            rw [← tensorHom_id ε[H.X] X.X, tensorHom_comp_tensorHom]
        _ = ((ε[H.X] ⊗ₘ ε[H.X]) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ (𝟙 (H.X ⊗ X.X) ≫ γ[H.X,X.X]) := by
            rw [Category.assoc, ← leftUnitor_naturality ε[H.X], ← tensorHom_def_assoc,
              Category.comp_id, Category.id_comp]
        _ = ((ε[H.X] ⊗ₘ ε[H.X]) ⊗ₘ 𝟙 (H.X ⊗ X.X)) ≫
              ((λ_ (𝟙_ C)).hom ⊗ₘ γ[H.X,X.X]) := by
            rw [tensorHom_comp_tensorHom (ε[H.X] ⊗ₘ ε[H.X]) (𝟙 (H.X ⊗ X.X))
              (λ_ (𝟙_ C)).hom γ[H.X,X.X]]
    have hnat :
        tensorμ H.X H.X H.X X.X ≫ ((ε[H.X] ⊗ₘ ε[H.X]) ⊗ₘ 𝟙 (H.X ⊗ X.X)) =
          ((ε[H.X] ▷ H.X) ⊗ₘ (ε[H.X] ▷ X.X)) ≫ tensorμ (𝟙_ C) H.X (𝟙_ C) X.X := by
      have hn := (tensorμ_natural ε[H.X] (𝟙 H.X) ε[H.X] (𝟙 X.X)).symm
      rw [id_tensorHom_id, tensorHom_id ε[H.X] H.X, tensorHom_id ε[H.X] X.X] at hn
      exact hn
    have hcom :
        Δ[H.X] ▷ (H.X ⊗ X.X) ≫ ((ε[H.X] ▷ H.X) ⊗ₘ (ε[H.X] ▷ X.X)) =
          (H.X ◁ (ε[H.X] ▷ X.X)) ≫ ((λ_ H.X).inv ▷ (𝟙_ C ⊗ X.X)) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, ComonObj.counit_comul, Category.id_comp,
        tensorHom_def']
    have hmon :
        ((λ_ H.X).inv ▷ (𝟙_ C ⊗ X.X)) ≫ tensorμ (𝟙_ C) H.X (𝟙_ C) X.X ≫
            ((λ_ (𝟙_ C)).hom ⊗ₘ γ[H.X,X.X]) ≫ (λ_ X.X).hom =
          (H.X ◁ (λ_ X.X).hom) ≫ γ[H.X,X.X] := by
      have hm1 :
          ((λ_ H.X).inv ▷ (𝟙_ C ⊗ X.X)) ≫ tensorμ (𝟙_ C) H.X (𝟙_ C) X.X ≫
              ((λ_ (𝟙_ C)).hom ▷ (H.X ⊗ X.X)) ≫ (λ_ (H.X ⊗ X.X)).hom =
            (H.X ◁ (λ_ X.X).hom) := by
        dsimp only [tensorμ]
        rw [braiding_tensorUnit_right]
        monoidal
      have hm2 :
          ((λ_ (𝟙_ C)).hom ⊗ₘ γ[H.X,X.X]) ≫ (λ_ X.X).hom =
            ((λ_ (𝟙_ C)).hom ▷ (H.X ⊗ X.X)) ≫ (λ_ (H.X ⊗ X.X)).hom ≫ γ[H.X,X.X] := by
        dsimp only [MonoidalLeftActionStruct.actionObj]
        rw [tensorHom_def, Category.assoc, leftUnitor_naturality]
      rw [hm2, reassoc_of% hm1]
    calc
      (H.X ◁ (ε[H.X] ▷ X.X ≫ (λ_ X.X).hom)) ≫ γ[H.X,X.X] =
        (H.X ◁ (ε[H.X] ▷ X.X)) ≫ (H.X ◁ (λ_ X.X).hom) ≫ γ[H.X,X.X] := by
        rw [whiskerLeft_comp_assoc]
      _ = (H.X ◁ (ε[H.X] ▷ X.X)) ≫ ((λ_ H.X).inv ▷ (𝟙_ C ⊗ X.X)) ≫
            tensorμ (𝟙_ C) H.X (𝟙_ C) X.X ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ γ[H.X,X.X]) ≫
            (λ_ X.X).hom := by
        rw [hmon]
      _ = Δ[H.X] ▷ (H.X ⊗ X.X) ≫ ((ε[H.X] ▷ H.X) ⊗ₘ (ε[H.X] ▷ X.X)) ≫
            tensorμ (𝟙_ C) H.X (𝟙_ C) X.X ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ γ[H.X,X.X]) ≫
            (λ_ X.X).hom := by
        rw [← Category.assoc ((H.X ◁ (ε[H.X] ▷ X.X))), ← hcom, Category.assoc]
      _ = Δ[H.X] ▷ (H.X ⊗ X.X) ≫ tensorμ H.X H.X H.X X.X ≫
            ((ε[H.X] ⊗ₘ ε[H.X]) ⊗ₘ 𝟙 (H.X ⊗ X.X)) ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ γ[H.X,X.X]) ≫
            (λ_ X.X).hom := by
        rw [← Category.assoc ((ε[H.X] ▷ H.X) ⊗ₘ (ε[H.X] ▷ X.X)), ← hnat, Category.assoc]
      _ = Δ[H.X] ▷ (H.X ⊗ X.X) ≫ tensorμ H.X H.X H.X X.X ≫
            ((ε[H.X] ▷ H.X ≫ (λ_ H.X).hom) ⊗ₘ γ[H.X,X.X]) ≫ ε[H.X] ▷ X.X ≫ (λ_ X.X).hom := by
        rw [← Category.assoc (((ε[H.X] ⊗ₘ ε[H.X]) ⊗ₘ 𝟙 (H.X ⊗ X.X))), ← hsplit, Category.assoc]
  modAN := X.mod
  gamma := Iso.refl X.X
  gamma_compat := by
    let := H.hopf.toBimonObj
    let g : H.X ⊗ X.X ⟶ X.X := γ[H.X,X.X]
    change g ≫ 𝟙 X.X =
      (Δ[H.X] ⊗ₘ 𝟙 X.X) ≫ (α_ H.X H.X X.X).hom ≫ (𝟙 H.X ⊗ₘ g) ≫
        ε[H.X] ▷ X.X ≫ (λ_ X.X).hom
    rw [Category.comp_id, tensorHom_id, id_tensorHom,
      whisker_exchange_assoc ε[H.X] g, ← associator_naturality_left_assoc,
      ← comp_whiskerRight_assoc, ComonObj.counit_comul, leftUnitor_naturality]
    have hl : ((λ_ H.X).inv ▷ X.X) ≫ (α_ (𝟙_ C) H.X X.X).hom ≫ (λ_ (H.X ⊗ X.X)).hom =
        𝟙 (H.X ⊗ X.X) := by
      monoidal
    rw [reassoc_of% hl]

/-- Canonical embedding functor `I_H : Mod C H.X ⥤ CocycleMod (hopfToIC H)` sending `(M, φ_M)`
to `(M, M, φ_M, ε_H ⊗ M, φ_M, id_M)` and `f` to `(f, f)`. -/
def modToCocycleModFunctor (H : Hopf C) : Mod C H.X ⥤ CocycleMod (hopfToIC H) where
  obj := modToCocycleModObj H
  map {X Y} f :=
    let := H.hopf.toBimonObj
    { h := f.hom
      l := f.hom
      isModHomA_h := f.isModHom
      isModHomH_h := @IsModHom.mk C _ _ C _ _ (hopfToIC H).H (hopfToIC H).hopfH.toMonObj
        X.X Y.X (modToCocycleModObj H X).modHM (modToCocycleModObj H Y).modHM f.hom (by
        change (ε[H.X] ▷ X.X ≫ (λ_ X.X).hom) ≫ f.hom =
          H.X ◁ f.hom ≫ ε[H.X] ▷ Y.X ≫ (λ_ Y.X).hom
        rw [Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc])
      isModHomA_l := f.isModHom
      hom_gamma := by
        change 𝟙 X.X ≫ f.hom = f.hom ≫ 𝟙 Y.X
        rw [Category.id_comp, Category.comp_id] }
  map_id X := by ext <;> rfl
  map_comp f g := by ext <;> rfl

@[simp]
lemma modToCocycleModFunctor_obj_M (H : Hopf C) (X : Mod C H.X) :
    ((modToCocycleModFunctor H).obj X).M = X.X := rfl

@[simp]
lemma modToCocycleModFunctor_obj_N (H : Hopf C) (X : Mod C H.X) :
    ((modToCocycleModFunctor H).obj X).N = X.X := rfl

@[simp]
lemma modToCocycleModFunctor_obj_gamma (H : Hopf C) (X : Mod C H.X) :
    ((modToCocycleModFunctor H).obj X).gamma = Iso.refl X.X := rfl

@[simp]
lemma modToCocycleModFunctor_obj_smulAM (H : Hopf C) (X : Mod C H.X) :
    ((modToCocycleModFunctor H).obj X).smulAM = γ[H.X, X.X] := rfl

@[simp]
lemma modToCocycleModFunctor_obj_smulHM (H : Hopf C) (X : Mod C H.X) :
    ((modToCocycleModFunctor H).obj X).smulHM =
      (let := H.hopf.toComonObj; ε[H.X] ▷ X.X ≫ (λ_ X.X).hom) := rfl

@[simp]
lemma modToCocycleModFunctor_obj_smulAN (H : Hopf C) (X : Mod C H.X) :
    ((modToCocycleModFunctor H).obj X).smulAN = γ[H.X, X.X] := rfl

@[simp]
lemma modToCocycleModFunctor_map_h (H : Hopf C) {X Y : Mod C H.X} (f : X ⟶ Y) :
    ((modToCocycleModFunctor H).map f).h = f.hom := rfl

@[simp]
lemma modToCocycleModFunctor_map_l (H : Hopf C) {X Y : Mod C H.X} (f : X ⟶ Y) :
    ((modToCocycleModFunctor H).map f).l = f.hom := rfl

end Examples

section Restriction

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Object part of the restriction-of-scalars functor `M_{(f, g)}` along a morphism
`u : c₁ ⟶ c₂` of invertible 1-cocycles. -/
def cocycleModRestrictionObj {c₁ c₂ : InvertibleCocycle C} (u : c₁ ⟶ c₂)
    (X : CocycleMod c₂) : CocycleMod c₁ where
  M := X.M
  N := X.N
  modAM :=
    let := c₁.hopfA.toMonObj
    let := c₂.hopfA.toMonObj
    let := X.modAM
    have := u.isBimonHom_f.toIsMonHom
    Mod.scalarRestriction u.f X.M
  modHM :=
    let := c₁.hopfH.toMonObj
    let := c₂.hopfH.toMonObj
    let := X.modHM
    have := u.isBimonHom_g.toIsMonHom
    Mod.scalarRestriction u.g X.M
  compat_smul := by
    let := c₁.hopfA.toBimonObj
    let := c₂.hopfA.toBimonObj
    let := c₁.hopfH.toBimonObj
    let := c₂.hopfH.toBimonObj
    have hf := u.isBimonHom_f
    have hg := u.isBimonHom_g
    change (c₁.A ◁ (u.g ▷ X.M ≫ X.smulHM)) ≫ u.f ▷ X.M ≫ X.smulAM =
      c₁.comulA ▷ (c₁.H ⊗ X.M) ≫ tensorμ c₁.A c₁.A c₁.H X.M ≫
        (c₁.smul ⊗ₘ (u.f ▷ X.M ≫ X.smulAM)) ≫ u.g ▷ X.M ≫ X.smulHM
    calc
      (c₁.A ◁ (u.g ▷ X.M ≫ X.smulHM)) ≫ u.f ▷ X.M ≫ X.smulAM =
        (c₁.A ◁ u.g ▷ X.M) ≫ (u.f ▷ (c₂.H ⊗ X.M)) ≫ (c₂.A ◁ X.smulHM) ≫ X.smulAM := by
        rw [whiskerLeft_comp_assoc, whisker_exchange_assoc]
      _ = (u.f ⊗ₘ (u.g ▷ X.M)) ≫ c₂.comulA ▷ (c₂.H ⊗ X.M) ≫
            tensorμ c₂.A c₂.A c₂.H X.M ≫ (c₂.smul ⊗ₘ X.smulAM) ≫ X.smulHM := by
        rw [← tensorHom_def'_assoc, X.compat_smul_eq]
      _ = ((u.f ≫ c₂.comulA) ▷ (c₁.H ⊗ X.M)) ≫ ((c₂.A ⊗ c₂.A) ◁ (u.g ▷ X.M)) ≫
            tensorμ c₂.A c₂.A c₂.H X.M ≫ (c₂.smul ⊗ₘ X.smulAM) ≫ X.smulHM := by
        rw [tensorHom_def, Category.assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc]
      _ = c₁.comulA ▷ (c₁.H ⊗ X.M) ≫ ((u.f ⊗ₘ u.f) ⊗ₘ (u.g ⊗ₘ 𝟙 X.M)) ≫
            tensorμ c₂.A c₂.A c₂.H X.M ≫ (c₂.smul ⊗ₘ X.smulAM) ≫ X.smulHM := by
        rw [hf.toIsComonHom.hom_comul, comp_whiskerRight_assoc, ← tensorHom_def_assoc,
          tensorHom_id]
      _ = c₁.comulA ▷ (c₁.H ⊗ X.M) ≫ tensorμ c₁.A c₁.A c₁.H X.M ≫
            (((u.f ⊗ₘ u.g) ≫ c₂.smul) ⊗ₘ (u.f ▷ X.M ≫ X.smulAM)) ≫ X.smulHM := by
        rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc, tensorHom_id]
      _ = c₁.comulA ▷ (c₁.H ⊗ X.M) ≫ tensorμ c₁.A c₁.A c₁.H X.M ≫
            (c₁.smul ⊗ₘ (u.f ▷ X.M ≫ X.smulAM)) ≫ u.g ▷ X.M ≫ X.smulHM := by
        rw [← u.hom_smul, ← Category.comp_id (u.f ▷ X.M ≫ X.smulAM),
          ← tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_id]
  modAN :=
    let := c₁.hopfA.toMonObj
    let := c₂.hopfA.toMonObj
    let := X.modAN
    have := u.isBimonHom_f.toIsMonHom
    Mod.scalarRestriction u.f X.N
  gamma := X.gamma
  gamma_compat := by
    let := c₁.hopfA.toBimonObj
    let := c₂.hopfA.toBimonObj
    have hf := u.isBimonHom_f
    change (u.f ▷ X.N ≫ X.smulAN) ≫ X.gamma.hom =
      (c₁.comulA ⊗ₘ X.gamma.hom) ≫ (α_ c₁.A c₁.A X.M).hom ≫
        (c₁.pi.hom ⊗ₘ (u.f ▷ X.M ≫ X.smulAM)) ≫ u.g ▷ X.M ≫ X.smulHM
    calc
      (u.f ▷ X.N ≫ X.smulAN) ≫ X.gamma.hom =
        (u.f ▷ X.N) ≫ (c₂.comulA ⊗ₘ X.gamma.hom) ≫ (α_ c₂.A c₂.A X.M).hom ≫
          (c₂.pi.hom ⊗ₘ X.smulAM) ≫ X.smulHM := by
        rw [Category.assoc, X.gamma_compat_eq]
      _ = (c₁.comulA ⊗ₘ X.gamma.hom) ≫ ((u.f ⊗ₘ u.f) ⊗ₘ 𝟙 X.M) ≫
            (α_ c₂.A c₂.A X.M).hom ≫ (c₂.pi.hom ⊗ₘ X.smulAM) ≫ X.smulHM := by
        have hcom : (u.f ▷ X.N) ≫ (c₂.comulA ⊗ₘ X.gamma.hom) =
            (c₁.comulA ⊗ₘ X.gamma.hom) ≫ ((u.f ⊗ₘ u.f) ⊗ₘ 𝟙 X.M) := by
          calc (u.f ▷ X.N) ≫ (c₂.comulA ⊗ₘ X.gamma.hom)
              = (u.f ≫ c₂.comulA) ⊗ₘ (𝟙 X.N ≫ X.gamma.hom) := by
                rw [← tensorHom_id, tensorHom_comp_tensorHom]
            _ = (c₁.comulA ≫ (u.f ⊗ₘ u.f)) ⊗ₘ (X.gamma.hom ≫ 𝟙 X.M) := by
                rw [hf.toIsComonHom.hom_comul, Category.id_comp, Category.comp_id]
            _ = (c₁.comulA ⊗ₘ X.gamma.hom) ≫ ((u.f ⊗ₘ u.f) ⊗ₘ 𝟙 X.M) := by
                rw [tensorHom_comp_tensorHom]
        rw [reassoc_of% hcom]
      _ = (c₁.comulA ⊗ₘ X.gamma.hom) ≫ (α_ c₁.A c₁.A X.M).hom ≫
            ((u.f ≫ c₂.pi.hom) ⊗ₘ (u.f ▷ X.M ≫ X.smulAM)) ≫ X.smulHM := by
        rw [associator_naturality_assoc, tensorHom_comp_tensorHom_assoc, tensorHom_id]
      _ = (c₁.comulA ⊗ₘ X.gamma.hom) ≫ (α_ c₁.A c₁.A X.M).hom ≫
            (c₁.pi.hom ⊗ₘ (u.f ▷ X.M ≫ X.smulAM)) ≫ u.g ▷ X.M ≫ X.smulHM := by
        have hpi : ((u.f ≫ c₂.pi.hom) ⊗ₘ (u.f ▷ X.M ≫ X.smulAM)) =
            (c₁.pi.hom ⊗ₘ (u.f ▷ X.M ≫ X.smulAM)) ≫ (u.g ▷ X.M) := by
          rw [u.hom_pi, ← tensorHom_id u.g X.M,
            tensorHom_comp_tensorHom c₁.pi.hom (u.f ▷ X.M ≫ X.smulAM) u.g (𝟙 X.M),
            Category.comp_id]
        rw [reassoc_of% hpi]

/-- Restriction-of-scalars functor `M_{(f, g)} : CocycleMod c₂ ⥤ CocycleMod c₁` induced by a
morphism `u : c₁ ⟶ c₂` of invertible 1-cocycles. -/
def cocycleModRestrictionFunctor {c₁ c₂ : InvertibleCocycle C} (u : c₁ ⟶ c₂) :
    CocycleMod c₂ ⥤ CocycleMod c₁ where
  obj := cocycleModRestrictionObj u
  map {X Y} φ :=
    let := c₁.hopfA.toMonObj
    let := c₂.hopfA.toMonObj
    let := c₁.hopfH.toMonObj
    let := c₂.hopfH.toMonObj
    have := u.isBimonHom_f.toIsMonHom
    have := u.isBimonHom_g.toIsMonHom
    { h := φ.h
      l := φ.l
      isModHomA_h :=
        let := X.modAM; let := Y.modAM; have := φ.isModHomA_h
        Mod.scalarRestriction_hom u.f X.M Y.M φ.h
      isModHomH_h :=
        let := X.modHM; let := Y.modHM; have := φ.isModHomH_h
        Mod.scalarRestriction_hom u.g X.M Y.M φ.h
      isModHomA_l :=
        let := X.modAN; let := Y.modAN; have := φ.isModHomA_l
        Mod.scalarRestriction_hom u.f X.N Y.N φ.l
      hom_gamma := φ.hom_gamma }
  map_id X := by ext <;> rfl
  map_comp φ ψ := by ext <;> rfl

@[simp]
lemma cocycleModRestrictionFunctor_obj_M {c₁ c₂ : InvertibleCocycle C} (u : c₁ ⟶ c₂)
    (X : CocycleMod c₂) :
    ((cocycleModRestrictionFunctor u).obj X).M = X.M := rfl

@[simp]
lemma cocycleModRestrictionFunctor_obj_N {c₁ c₂ : InvertibleCocycle C} (u : c₁ ⟶ c₂)
    (X : CocycleMod c₂) :
    ((cocycleModRestrictionFunctor u).obj X).N = X.N := rfl

@[simp]
lemma cocycleModRestrictionFunctor_obj_gamma {c₁ c₂ : InvertibleCocycle C} (u : c₁ ⟶ c₂)
    (X : CocycleMod c₂) :
    ((cocycleModRestrictionFunctor u).obj X).gamma = X.gamma := rfl

@[simp]
lemma cocycleModRestrictionFunctor_obj_smulAM {c₁ c₂ : InvertibleCocycle C} (u : c₁ ⟶ c₂)
    (X : CocycleMod c₂) :
    ((cocycleModRestrictionFunctor u).obj X).smulAM = u.f ▷ X.M ≫ X.smulAM := rfl

@[simp]
lemma cocycleModRestrictionFunctor_obj_smulHM {c₁ c₂ : InvertibleCocycle C} (u : c₁ ⟶ c₂)
    (X : CocycleMod c₂) :
    ((cocycleModRestrictionFunctor u).obj X).smulHM = u.g ▷ X.M ≫ X.smulHM := rfl

@[simp]
lemma cocycleModRestrictionFunctor_obj_smulAN {c₁ c₂ : InvertibleCocycle C} (u : c₁ ⟶ c₂)
    (X : CocycleMod c₂) :
    ((cocycleModRestrictionFunctor u).obj X).smulAN = u.f ▷ X.N ≫ X.smulAN := rfl

@[simp]
lemma cocycleModRestrictionFunctor_map_h {c₁ c₂ : InvertibleCocycle C} (u : c₁ ⟶ c₂)
    {X Y : CocycleMod c₂} (φ : X ⟶ Y) :
    ((cocycleModRestrictionFunctor u).map φ).h = φ.h := rfl

@[simp]
lemma cocycleModRestrictionFunctor_map_l {c₁ c₂ : InvertibleCocycle C} (u : c₁ ⟶ c₂)
    {X Y : CocycleMod c₂} (φ : X ⟶ Y) :
    ((cocycleModRestrictionFunctor u).map φ).l = φ.l := rfl

/-- Natural isomorphism `M_f ⋙ I_H ≅ I_{H'} ⋙ M_{(f, f)}` for any Hopf algebra morphism
`f : H ⟶ H'`. -/
def hopfRestrictionNatIso {H H' : Hopf C} (f : H ⟶ H') :
    @Mod.comap C _ _ C _ _ H.X H'.X _ _ f.hom.hom.hom f.hom.hom.isMonHom_hom ⋙
        modToCocycleModFunctor H ≅
      modToCocycleModFunctor H' ⋙ cocycleModRestrictionFunctor ((hopfToICFunctor C).map f) :=
  let := H.hopf.toBimonObj
  let := H'.hopf.toBimonObj
  have hcom : IsComonHom (f.hom.hom.hom : H.X ⟶ H'.X) :=
    { hom_counit := congrArg Mon.Hom.hom f.hom.isComonHom_hom.hom_counit
      hom_comul := congrArg Mon.Hom.hom f.hom.isComonHom_hom.hom_comul }
  have hact (φ : H.X ⟶ H'.X) (hc : φ ≫ ε[H'.X] = ε[H.X]) (M : C) :
      φ ▷ M ≫ ε[H'.X] ▷ M ≫ (λ_ M).hom = ε[H.X] ▷ M ≫ (λ_ M).hom := by
    rw [← comp_whiskerRight_assoc, hc]
  NatIso.ofComponents
    (fun X ↦
      let lhs := (@Mod.comap C _ _ C _ _ H.X H'.X _ _ f.hom.hom.hom
        f.hom.hom.isMonHom_hom ⋙ modToCocycleModFunctor H).obj X
      let rhs := (modToCocycleModFunctor H' ⋙
        cocycleModRestrictionFunctor ((hopfToICFunctor C).map f)).obj X
      { hom :=
          { h := (𝟙 X.X : lhs.M ⟶ rhs.M)
            l := (𝟙 X.X : lhs.N ⟶ rhs.N)
            isModHomA_h := @IsModHom.mk C _ _ C _ _ (hopfToIC H).A (hopfToIC H).hopfA.toMonObj
              lhs.M rhs.M lhs.modAM rhs.modAM _ (by
              change (f.hom.hom.hom ▷ X.X ≫ γ[H'.X,X.X]) ≫ 𝟙 X.X =
                H.X ◁ 𝟙 X.X ≫ f.hom.hom.hom ▷ X.X ≫ γ[H'.X,X.X]
              rw [whiskerLeft_id, Category.id_comp, Category.comp_id]
              rfl)
            isModHomH_h := @IsModHom.mk C _ _ C _ _ (hopfToIC H).H (hopfToIC H).hopfH.toMonObj
              lhs.M rhs.M lhs.modHM rhs.modHM _ (by
              change (ε[H.X] ▷ X.X ≫ (λ_ X.X).hom) ≫ 𝟙 X.X =
                H.X ◁ 𝟙 X.X ≫ f.hom.hom.hom ▷ X.X ≫ ε[H'.X] ▷ X.X ≫ (λ_ X.X).hom
              rw [whiskerLeft_id, Category.id_comp, Category.comp_id]
              exact (hact f.hom.hom.hom hcom.hom_counit X.X).symm)
            isModHomA_l := @IsModHom.mk C _ _ C _ _ (hopfToIC H).A (hopfToIC H).hopfA.toMonObj
              lhs.N rhs.N lhs.modAN rhs.modAN _ (by
              change (f.hom.hom.hom ▷ X.X ≫ γ[H'.X,X.X]) ≫ 𝟙 X.X =
                H.X ◁ 𝟙 X.X ≫ f.hom.hom.hom ▷ X.X ≫ γ[H'.X,X.X]
              rw [whiskerLeft_id, Category.id_comp, Category.comp_id]
              rfl)
            hom_gamma := by
              change 𝟙 X.X ≫ 𝟙 X.X = 𝟙 X.X ≫ 𝟙 X.X
              rfl }
        inv :=
          { h := (𝟙 X.X : rhs.M ⟶ lhs.M)
            l := (𝟙 X.X : rhs.N ⟶ lhs.N)
            isModHomA_h := @IsModHom.mk C _ _ C _ _ (hopfToIC H).A (hopfToIC H).hopfA.toMonObj
              rhs.M lhs.M rhs.modAM lhs.modAM _ (by
              change (f.hom.hom.hom ▷ X.X ≫ γ[H'.X,X.X]) ≫ 𝟙 X.X =
                H.X ◁ 𝟙 X.X ≫ f.hom.hom.hom ▷ X.X ≫ γ[H'.X,X.X]
              rw [whiskerLeft_id, Category.id_comp, Category.comp_id]
              rfl)
            isModHomH_h := @IsModHom.mk C _ _ C _ _ (hopfToIC H).H (hopfToIC H).hopfH.toMonObj
              rhs.M lhs.M rhs.modHM lhs.modHM _ (by
              change (f.hom.hom.hom ▷ X.X ≫ ε[H'.X] ▷ X.X ≫ (λ_ X.X).hom) ≫ 𝟙 X.X =
                H.X ◁ 𝟙 X.X ≫ ε[H.X] ▷ X.X ≫ (λ_ X.X).hom
              rw [whiskerLeft_id, Category.id_comp, Category.comp_id]
              exact hact f.hom.hom.hom hcom.hom_counit X.X)
            isModHomA_l := @IsModHom.mk C _ _ C _ _ (hopfToIC H).A (hopfToIC H).hopfA.toMonObj
              rhs.N lhs.N rhs.modAN lhs.modAN _ (by
              change (f.hom.hom.hom ▷ X.X ≫ γ[H'.X,X.X]) ≫ 𝟙 X.X =
                H.X ◁ 𝟙 X.X ≫ f.hom.hom.hom ▷ X.X ≫ γ[H'.X,X.X]
              rw [whiskerLeft_id, Category.id_comp, Category.comp_id]
              rfl)
            hom_gamma := by
              change 𝟙 X.X ≫ 𝟙 X.X = 𝟙 X.X ≫ 𝟙 X.X
              rfl }
        hom_inv_id := by ext <;> exact Category.id_comp _
        inv_hom_id := by ext <;> exact Category.id_comp _ })
    fun {X Y} φ ↦ by
      ext
      · change φ.hom ≫ 𝟙 Y.X = 𝟙 X.X ≫ φ.hom
        rw [Category.comp_id, Category.id_comp]
      · change φ.hom ≫ 𝟙 Y.X = 𝟙 X.X ≫ φ.hom
        rw [Category.comp_id, Category.id_comp]

@[simp]
lemma hopfRestrictionNatIso_hom_app_h {H H' : Hopf C} (f : H ⟶ H') (X : Mod C H'.X) :
    ((hopfRestrictionNatIso f).hom.app X).h = 𝟙 X.X := rfl

@[simp]
lemma hopfRestrictionNatIso_hom_app_l {H H' : Hopf C} (f : H ⟶ H') (X : Mod C H'.X) :
    ((hopfRestrictionNatIso f).hom.app X).l = 𝟙 X.X := rfl

@[simp]
lemma hopfRestrictionNatIso_inv_app_h {H H' : Hopf C} (f : H ⟶ H') (X : Mod C H'.X) :
    ((hopfRestrictionNatIso f).inv.app X).h = 𝟙 X.X := rfl

@[simp]
lemma hopfRestrictionNatIso_inv_app_l {H H' : Hopf C} (f : H ⟶ H') (X : Mod C H'.X) :
    ((hopfRestrictionNatIso f).inv.app X).l = 𝟙 X.X := rfl

private lemma cocycleMod_eq_of_smul {c : InvertibleCocycle C} {M N : C}
    (modAM₁ modAM₂ : let := c.hopfA.toMonObj; ModObj c.A M)
    (modHM₁ modHM₂ : let := c.hopfH.toMonObj; ModObj c.H M)
    (cs₁ :
      let := c.hopfA.toMonObj
      let := c.hopfH.toMonObj
      let := modAM₁
      let := modHM₁
      (c.A ◁ γ[c.H,M]) ≫ γ[c.A,M] =
        c.comulA ▷ (c.H ⊗ M) ≫ tensorμ c.A c.A c.H M ≫ (c.smul ⊗ₘ γ[c.A,M]) ≫ γ[c.H,M])
    (cs₂ :
      let := c.hopfA.toMonObj
      let := c.hopfH.toMonObj
      let := modAM₂
      let := modHM₂
      (c.A ◁ γ[c.H,M]) ≫ γ[c.A,M] =
        c.comulA ▷ (c.H ⊗ M) ≫ tensorμ c.A c.A c.H M ≫ (c.smul ⊗ₘ γ[c.A,M]) ≫ γ[c.H,M])
    (modAN₁ modAN₂ : let := c.hopfA.toMonObj; ModObj c.A N)
    (γ₁ γ₂ : N ≅ M)
    (gc₁ :
      let := c.hopfA.toMonObj
      let := c.hopfH.toMonObj
      let := modAM₁
      let := modHM₁
      let := modAN₁
      γ[c.A,N] ≫ γ₁.hom =
        (c.comulA ⊗ₘ γ₁.hom) ≫ (α_ c.A c.A M).hom ≫ (c.pi.hom ⊗ₘ γ[c.A,M]) ≫ γ[c.H,M])
    (gc₂ :
      let := c.hopfA.toMonObj
      let := c.hopfH.toMonObj
      let := modAM₂
      let := modHM₂
      let := modAN₂
      γ[c.A,N] ≫ γ₂.hom =
        (c.comulA ⊗ₘ γ₂.hom) ≫ (α_ c.A c.A M).hom ≫ (c.pi.hom ⊗ₘ γ[c.A,M]) ≫ γ[c.H,M])
    (hAM : modAM₁.smul = modAM₂.smul)
    (hHM : modHM₁.smul = modHM₂.smul)
    (hAN : modAN₁.smul = modAN₂.smul)
    (hγ : γ₁ = γ₂) :
    (⟨M, N, modAM₁, modHM₁, cs₁, modAN₁, γ₁, gc₁⟩ : CocycleMod c) =
      ⟨M, N, modAM₂, modHM₂, cs₂, modAN₂, γ₂, gc₂⟩ := by
  let := c.hopfA.toMonObj
  let := c.hopfH.toMonObj
  obtain rfl : modAM₁ = modAM₂ := ModObj.ext modAM₁ modAM₂ hAM
  obtain rfl : modHM₁ = modHM₂ := ModObj.ext modHM₁ modHM₂ hHM
  obtain rfl : modAN₁ = modAN₂ := ModObj.ext modAN₁ modAN₂ hAN
  subst hγ
  rfl

private lemma eqToHom_conj_h_of_heq {c : InvertibleCocycle C}
    {X₁ X₂ Y₁ Y₂ : CocycleMod c} (hX : X₁ = X₂) (hY : Y₂ = Y₁)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (hfg : f.h ≍ g.h) :
    f.h = (eqToHom hX ≫ g ≫ eqToHom hY).h := by
  subst hX
  subst hY
  simp [eq_of_heq hfg]

private lemma eqToHom_conj_l_of_heq {c : InvertibleCocycle C}
    {X₁ X₂ Y₁ Y₂ : CocycleMod c} (hX : X₁ = X₂) (hY : Y₂ = Y₁)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (hfg : f.l ≍ g.l) :
    f.l = (eqToHom hX ≫ g ≫ eqToHom hY).l := by
  subst hX
  subst hY
  simp [eq_of_heq hfg]

private lemma cocycleModRestrictionFunctor_id_obj (c : InvertibleCocycle C) (X : CocycleMod c) :
    (cocycleModRestrictionFunctor (𝟙 c)).obj X = (𝟭 (CocycleMod c)).obj X := by
  apply cocycleMod_eq_of_smul
  · change 𝟙 c.A ▷ X.M ≫ X.smulAM = X.smulAM
    rw [id_whiskerRight, Category.id_comp]
  · change 𝟙 c.H ▷ X.M ≫ X.smulHM = X.smulHM
    rw [id_whiskerRight, Category.id_comp]
  · change 𝟙 c.A ▷ X.N ≫ X.smulAN = X.smulAN
    rw [id_whiskerRight, Category.id_comp]
  · rfl

/-- Strict equality `M_{1_c} = id` on `CocycleMod c`. -/
theorem cocycleModRestrictionFunctor_id (c : InvertibleCocycle C) :
    cocycleModRestrictionFunctor (𝟙 c) = 𝟭 (CocycleMod c) := by
  refine CategoryTheory.Functor.ext (cocycleModRestrictionFunctor_id_obj c) (fun X Y φ ↦ ?_)
  ext
  · exact eqToHom_conj_h_of_heq _ _ _ _ HEq.rfl
  · exact eqToHom_conj_l_of_heq _ _ _ _ HEq.rfl

private lemma cocycleModRestrictionFunctor_comp_obj {c₁ c₂ c₃ : InvertibleCocycle C}
    (u : c₁ ⟶ c₂) (v : c₂ ⟶ c₃) (X : CocycleMod c₃) :
    (cocycleModRestrictionFunctor v ⋙ cocycleModRestrictionFunctor u).obj X =
      (cocycleModRestrictionFunctor (u ≫ v)).obj X := by
  apply cocycleMod_eq_of_smul
  · change u.f ▷ X.M ≫ v.f ▷ X.M ≫ X.smulAM = (u.f ≫ v.f) ▷ X.M ≫ X.smulAM
    rw [← Category.assoc, comp_whiskerRight]
  · change u.g ▷ X.M ≫ v.g ▷ X.M ≫ X.smulHM = (u.g ≫ v.g) ▷ X.M ≫ X.smulHM
    rw [← Category.assoc, comp_whiskerRight]
  · change u.f ▷ X.N ≫ v.f ▷ X.N ≫ X.smulAN = (u.f ≫ v.f) ▷ X.N ≫ X.smulAN
    rw [← Category.assoc, comp_whiskerRight]
  · rfl

/-- Strict functoriality `M_v ⋙ M_u = M_{u ≫ v}` for restriction of scalars. -/
theorem cocycleModRestrictionFunctor_comp {c₁ c₂ c₃ : InvertibleCocycle C}
    (u : c₁ ⟶ c₂) (v : c₂ ⟶ c₃) :
    cocycleModRestrictionFunctor v ⋙ cocycleModRestrictionFunctor u =
      cocycleModRestrictionFunctor (u ≫ v) := by
  refine CategoryTheory.Functor.ext (cocycleModRestrictionFunctor_comp_obj u v) (fun X Y φ ↦ ?_)
  ext
  · exact eqToHom_conj_h_of_heq _ _ _ _ HEq.rfl
  · exact eqToHom_conj_l_of_heq _ _ _ _ HEq.rfl

private lemma hopfRestriction_comp_obj {H H' : Hopf C} (f : H ⟶ H') (X : Mod C H'.X) :
    (@Mod.comap C _ _ C _ _ H.X H'.X _ _ f.hom.hom.hom f.hom.hom.isMonHom_hom ⋙
        modToCocycleModFunctor H).obj X =
      (modToCocycleModFunctor H' ⋙
        cocycleModRestrictionFunctor ((hopfToICFunctor C).map f)).obj X := by
  let := H.hopf.toBimonObj
  let := H'.hopf.toBimonObj
  have hcom : IsComonHom (f.hom.hom.hom : H.X ⟶ H'.X) :=
    { hom_counit := congrArg Mon.Hom.hom f.hom.isComonHom_hom.hom_counit
      hom_comul := congrArg Mon.Hom.hom f.hom.isComonHom_hom.hom_comul }
  have hact (φ : H.X ⟶ H'.X) (hc : φ ≫ ε[H'.X] = ε[H.X]) (M : C) :
      φ ▷ M ≫ ε[H'.X] ▷ M ≫ (λ_ M).hom = ε[H.X] ▷ M ≫ (λ_ M).hom := by
    rw [← comp_whiskerRight_assoc, hc]
  apply cocycleMod_eq_of_smul
  · rfl
  · exact (hact f.hom.hom.hom hcom.hom_counit X.X).symm
  · rfl
  · rfl

/-- Strict functorial commutativity `M_f ⋙ I_H = I_{H'} ⋙ M_{(f, f)}` for any Hopf algebra
morphism `f : H ⟶ H'`. -/
theorem hopfRestriction_comp {H H' : Hopf C} (f : H ⟶ H') :
    @Mod.comap C _ _ C _ _ H.X H'.X _ _ f.hom.hom.hom f.hom.hom.isMonHom_hom ⋙
        modToCocycleModFunctor H =
      modToCocycleModFunctor H' ⋙ cocycleModRestrictionFunctor ((hopfToICFunctor C).map f) := by
  refine CategoryTheory.Functor.ext (hopfRestriction_comp_obj f) (fun X Y φ ↦ ?_)
  ext
  · exact eqToHom_conj_h_of_heq _ _ _ _ HEq.rfl
  · exact eqToHom_conj_l_of_heq _ _ _ _ HEq.rfl

/-- Isomorphism `X ≅ M_v (M_u X)` via `(𝟙 X.M, 𝟙 X.N)` whenever `v ≫ u = 𝟙 c₂`. -/
def cocycleModRestrictionCompIso {c₁ c₂ : InvertibleCocycle C}
    (u : c₁ ⟶ c₂) (v : c₂ ⟶ c₁) (hv : v ≫ u = 𝟙 c₂) (X : CocycleMod c₂) :
    X ≅ (cocycleModRestrictionFunctor v).obj ((cocycleModRestrictionFunctor u).obj X) :=
  let hf : v.f ≫ u.f = 𝟙 c₂.A := congrArg InvertibleCocycleHom.f hv
  let hg : v.g ≫ u.g = 𝟙 c₂.H := congrArg InvertibleCocycleHom.g hv
  { hom :=
      { h := 𝟙 X.M
        l := 𝟙 X.N
        isModHomA_h :=
          let := c₂.hopfA.toMonObj
          let := X.modAM
          let := ((cocycleModRestrictionFunctor v).obj
            ((cocycleModRestrictionFunctor u).obj X)).modAM
          { smul_hom := by
              change X.smulAM ≫ 𝟙 X.M =
                c₂.A ◁ 𝟙 X.M ≫ v.f ▷ X.M ≫ u.f ▷ X.M ≫ X.smulAM
              rw [whiskerLeft_id, Category.id_comp, Category.comp_id,
                ← comp_whiskerRight_assoc, hf, id_whiskerRight, Category.id_comp] }
        isModHomH_h :=
          let := c₂.hopfH.toMonObj
          let := X.modHM
          let := ((cocycleModRestrictionFunctor v).obj
            ((cocycleModRestrictionFunctor u).obj X)).modHM
          { smul_hom := by
              change X.smulHM ≫ 𝟙 X.M =
                c₂.H ◁ 𝟙 X.M ≫ v.g ▷ X.M ≫ u.g ▷ X.M ≫ X.smulHM
              rw [whiskerLeft_id, Category.id_comp, Category.comp_id,
                ← comp_whiskerRight_assoc, hg, id_whiskerRight, Category.id_comp] }
        isModHomA_l :=
          let := c₂.hopfA.toMonObj
          let := X.modAN
          let := ((cocycleModRestrictionFunctor v).obj
            ((cocycleModRestrictionFunctor u).obj X)).modAN
          { smul_hom := by
              change X.smulAN ≫ 𝟙 X.N =
                c₂.A ◁ 𝟙 X.N ≫ v.f ▷ X.N ≫ u.f ▷ X.N ≫ X.smulAN
              rw [whiskerLeft_id, Category.id_comp, Category.comp_id,
                ← comp_whiskerRight_assoc, hf, id_whiskerRight, Category.id_comp] }
        hom_gamma := by
          change X.gamma.hom ≫ 𝟙 X.M = 𝟙 X.N ≫ X.gamma.hom
          rw [Category.comp_id, Category.id_comp] }
    inv :=
      { h := 𝟙 X.M
        l := 𝟙 X.N
        isModHomA_h :=
          let := c₂.hopfA.toMonObj
          let := X.modAM
          let := ((cocycleModRestrictionFunctor v).obj
            ((cocycleModRestrictionFunctor u).obj X)).modAM
          { smul_hom := by
              change (v.f ▷ X.M ≫ u.f ▷ X.M ≫ X.smulAM) ≫ 𝟙 X.M =
                c₂.A ◁ 𝟙 X.M ≫ X.smulAM
              rw [whiskerLeft_id, Category.id_comp, Category.comp_id,
                ← comp_whiskerRight_assoc, hf, id_whiskerRight, Category.id_comp] }
        isModHomH_h :=
          let := c₂.hopfH.toMonObj
          let := X.modHM
          let := ((cocycleModRestrictionFunctor v).obj
            ((cocycleModRestrictionFunctor u).obj X)).modHM
          { smul_hom := by
              change (v.g ▷ X.M ≫ u.g ▷ X.M ≫ X.smulHM) ≫ 𝟙 X.M =
                c₂.H ◁ 𝟙 X.M ≫ X.smulHM
              rw [whiskerLeft_id, Category.id_comp, Category.comp_id,
                ← comp_whiskerRight_assoc, hg, id_whiskerRight, Category.id_comp] }
        isModHomA_l :=
          let := c₂.hopfA.toMonObj
          let := X.modAN
          let := ((cocycleModRestrictionFunctor v).obj
            ((cocycleModRestrictionFunctor u).obj X)).modAN
          { smul_hom := by
              change (v.f ▷ X.N ≫ u.f ▷ X.N ≫ X.smulAN) ≫ 𝟙 X.N =
                c₂.A ◁ 𝟙 X.N ≫ X.smulAN
              rw [whiskerLeft_id, Category.id_comp, Category.comp_id,
                ← comp_whiskerRight_assoc, hf, id_whiskerRight, Category.id_comp] }
        hom_gamma := by
          change X.gamma.hom ≫ 𝟙 X.M = 𝟙 X.N ≫ X.gamma.hom
          rw [Category.comp_id, Category.id_comp] }
    hom_inv_id := by ext <;> exact Category.id_comp _
    inv_hom_id := by ext <;> exact Category.id_comp _ }

@[simp]
lemma cocycleModRestrictionCompIso_hom_h {c₁ c₂ : InvertibleCocycle C}
    (u : c₁ ⟶ c₂) (v : c₂ ⟶ c₁) (hv : v ≫ u = 𝟙 c₂) (X : CocycleMod c₂) :
    (cocycleModRestrictionCompIso u v hv X).hom.h = 𝟙 X.M := rfl

@[simp]
lemma cocycleModRestrictionCompIso_hom_l {c₁ c₂ : InvertibleCocycle C}
    (u : c₁ ⟶ c₂) (v : c₂ ⟶ c₁) (hv : v ≫ u = 𝟙 c₂) (X : CocycleMod c₂) :
    (cocycleModRestrictionCompIso u v hv X).hom.l = 𝟙 X.N := rfl

@[simp]
lemma cocycleModRestrictionCompIso_inv_h {c₁ c₂ : InvertibleCocycle C}
    (u : c₁ ⟶ c₂) (v : c₂ ⟶ c₁) (hv : v ≫ u = 𝟙 c₂) (X : CocycleMod c₂) :
    (cocycleModRestrictionCompIso u v hv X).inv.h = 𝟙 X.M := rfl

@[simp]
lemma cocycleModRestrictionCompIso_inv_l {c₁ c₂ : InvertibleCocycle C}
    (u : c₁ ⟶ c₂) (v : c₂ ⟶ c₁) (hv : v ≫ u = 𝟙 c₂) (X : CocycleMod c₂) :
    (cocycleModRestrictionCompIso u v hv X).inv.l = 𝟙 X.N := rfl

/-- Categorical equivalence `CocycleMod c₂ ≌ CocycleMod c₁` induced by an isomorphism
`e : c₁ ≅ c₂` in `InvertibleCocycle C`. -/
def cocycleModRestrictionEquiv {c₁ c₂ : InvertibleCocycle C} (e : c₁ ≅ c₂) :
    CocycleMod c₂ ≌ CocycleMod c₁ where
  functor := cocycleModRestrictionFunctor e.hom
  inverse := cocycleModRestrictionFunctor e.inv
  unitIso := NatIso.ofComponents (cocycleModRestrictionCompIso e.hom e.inv e.inv_hom_id)
    fun {X Y} φ ↦ by
      ext
      · change φ.h ≫ 𝟙 Y.M = 𝟙 X.M ≫ φ.h; rw [Category.comp_id, Category.id_comp]
      · change φ.l ≫ 𝟙 Y.N = 𝟙 X.N ≫ φ.l; rw [Category.comp_id, Category.id_comp]
  counitIso := (NatIso.ofComponents (cocycleModRestrictionCompIso e.inv e.hom e.hom_inv_id)
    fun {X Y} φ ↦ by
      ext
      · change φ.h ≫ 𝟙 Y.M = 𝟙 X.M ≫ φ.h; rw [Category.comp_id, Category.id_comp]
      · change φ.l ≫ 𝟙 Y.N = 𝟙 X.N ≫ φ.l; rw [Category.comp_id, Category.id_comp]).symm
  functor_unitIso_comp X := by
    ext
    · change 𝟙 X.M ≫ 𝟙 X.M = 𝟙 X.M; exact Category.id_comp _
    · change 𝟙 X.N ≫ 𝟙 X.N = 𝟙 X.N; exact Category.id_comp _

@[simp]
lemma cocycleModRestrictionEquiv_functor {c₁ c₂ : InvertibleCocycle C} (e : c₁ ≅ c₂) :
    (cocycleModRestrictionEquiv e).functor = cocycleModRestrictionFunctor e.hom := rfl

@[simp]
lemma cocycleModRestrictionEquiv_inverse {c₁ c₂ : InvertibleCocycle C} (e : c₁ ≅ c₂) :
    (cocycleModRestrictionEquiv e).inverse = cocycleModRestrictionFunctor e.inv := rfl

@[simp]
lemma cocycleModRestrictionEquiv_unitIso_hom_app_h {c₁ c₂ : InvertibleCocycle C} (e : c₁ ≅ c₂)
    (X : CocycleMod c₂) :
    ((cocycleModRestrictionEquiv e).unitIso.hom.app X).h = 𝟙 X.M := rfl

@[simp]
lemma cocycleModRestrictionEquiv_unitIso_hom_app_l {c₁ c₂ : InvertibleCocycle C} (e : c₁ ≅ c₂)
    (X : CocycleMod c₂) :
    ((cocycleModRestrictionEquiv e).unitIso.hom.app X).l = 𝟙 X.N := rfl

@[simp]
lemma cocycleModRestrictionEquiv_unitIso_inv_app_h {c₁ c₂ : InvertibleCocycle C} (e : c₁ ≅ c₂)
    (X : CocycleMod c₂) :
    ((cocycleModRestrictionEquiv e).unitIso.inv.app X).h = 𝟙 X.M := rfl

@[simp]
lemma cocycleModRestrictionEquiv_unitIso_inv_app_l {c₁ c₂ : InvertibleCocycle C} (e : c₁ ≅ c₂)
    (X : CocycleMod c₂) :
    ((cocycleModRestrictionEquiv e).unitIso.inv.app X).l = 𝟙 X.N := rfl

@[simp]
lemma cocycleModRestrictionEquiv_counitIso_hom_app_h {c₁ c₂ : InvertibleCocycle C} (e : c₁ ≅ c₂)
    (X : CocycleMod c₁) :
    ((cocycleModRestrictionEquiv e).counitIso.hom.app X).h = 𝟙 X.M := rfl

@[simp]
lemma cocycleModRestrictionEquiv_counitIso_hom_app_l {c₁ c₂ : InvertibleCocycle C} (e : c₁ ≅ c₂)
    (X : CocycleMod c₁) :
    ((cocycleModRestrictionEquiv e).counitIso.hom.app X).l = 𝟙 X.N := rfl

@[simp]
lemma cocycleModRestrictionEquiv_counitIso_inv_app_h {c₁ c₂ : InvertibleCocycle C} (e : c₁ ≅ c₂)
    (X : CocycleMod c₁) :
    ((cocycleModRestrictionEquiv e).counitIso.inv.app X).h = 𝟙 X.M := rfl

@[simp]
lemma cocycleModRestrictionEquiv_counitIso_inv_app_l {c₁ c₂ : InvertibleCocycle C} (e : c₁ ≅ c₂)
    (X : CocycleMod c₁) :
    ((cocycleModRestrictionEquiv e).counitIso.inv.app X).l = 𝟙 X.N := rfl

/-- Strict isomorphism-of-categories identity `M_{e.hom} ⋙ M_{e.inv} = 𝟭 _` for any
isomorphism `e : c₁ ≅ c₂` in `InvertibleCocycle C`. -/
theorem cocycleModRestrictionFunctor_comp_inv {c₁ c₂ : InvertibleCocycle C} (e : c₁ ≅ c₂) :
    cocycleModRestrictionFunctor e.hom ⋙ cocycleModRestrictionFunctor e.inv =
      𝟭 (CocycleMod c₂) := by
  rw [cocycleModRestrictionFunctor_comp, e.inv_hom_id, cocycleModRestrictionFunctor_id]

/-- Strict isomorphism-of-categories identity `M_{e.inv} ⋙ M_{e.hom} = 𝟭 _` for any
isomorphism `e : c₁ ≅ c₂` in `InvertibleCocycle C`. -/
theorem cocycleModRestrictionFunctor_inv_comp {c₁ c₂ : InvertibleCocycle C} (e : c₁ ≅ c₂) :
    cocycleModRestrictionFunctor e.inv ⋙ cocycleModRestrictionFunctor e.hom =
      𝟭 (CocycleMod c₁) := by
  rw [cocycleModRestrictionFunctor_comp, e.hom_inv_id, cocycleModRestrictionFunctor_id]

/-- Equivalence `CocycleMod (braceToIC c.toHopfBrace) ≌ CocycleMod c` induced by the canonical
isomorphism `(π, id_H) : c ≅ braceToIC c.toHopfBrace`. -/
def cocycleModToBraceICEquiv (c : InvertibleCocycle C) :
    CocycleMod (braceToIC c.toHopfBrace) ≌ CocycleMod c :=
  cocycleModRestrictionEquiv (icEquivToHopfBraceUnitIso c)

@[simp]
lemma cocycleModToBraceICEquiv_functor (c : InvertibleCocycle C) :
    (cocycleModToBraceICEquiv c).functor =
      cocycleModRestrictionFunctor (icEquivToHopfBraceUnitIso c).hom := rfl

@[simp]
lemma cocycleModToBraceICEquiv_inverse (c : InvertibleCocycle C) :
    (cocycleModToBraceICEquiv c).inverse =
      cocycleModRestrictionFunctor (icEquivToHopfBraceUnitIso c).inv := rfl

/-- Strict inverse identity `M_{(π, id_H)} ⋙ M_{(π⁻¹, id_H)} = 𝟭 _`. -/
theorem cocycleModToBraceIC_comp_inv (c : InvertibleCocycle C) :
    (cocycleModToBraceICEquiv c).functor ⋙ (cocycleModToBraceICEquiv c).inverse =
      𝟭 (CocycleMod (braceToIC c.toHopfBrace)) :=
  cocycleModRestrictionFunctor_comp_inv (icEquivToHopfBraceUnitIso c)

/-- Strict inverse identity `M_{(π⁻¹, id_H)} ⋙ M_{(π, id_H)} = 𝟭 _`. -/
theorem cocycleModToBraceIC_inv_comp (c : InvertibleCocycle C) :
    (cocycleModToBraceICEquiv c).inverse ⋙ (cocycleModToBraceICEquiv c).functor =
      𝟭 (CocycleMod c) :=
  cocycleModRestrictionFunctor_inv_comp (icEquivToHopfBraceUnitIso c)

end Restriction

end Papers.arxiv_2311_05233
