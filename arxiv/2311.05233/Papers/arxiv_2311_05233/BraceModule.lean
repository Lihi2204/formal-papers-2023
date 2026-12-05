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

public import Papers.arxiv_2311_05233.CocycleModule
public import Papers.arxiv_2311_05233.HopfBraceActions

/-!
# Left Modules over Hopf Braces

Formalizes Section 2 of `arXiv:2311.05233` on left modules over a Hopf brace `ℍ` in a braided
monoidal category `C`, their comparison with Zhu's condition, the induced left `H₂`-action `Γ_M`,
the symmetric monoidal structure in the cocommutative symmetric setting, and the equivalence
`CocycleMod c ≌ BraceMod c.toHopfBrace` (and `CocycleMod (braceToIC ℍ) ≌ BraceMod ℍ`).

## Main declarations
- `BraceMod`, `BraceModHom`: left `ℍ`-modules and their category.
- `BraceMod.self`, `BraceMod.trivial`, `modToTrivialBraceModFunctor`,
  `trivialBraceModToModFunctor`: canonical examples and `J`, `L` functors.
- `BraceMod.mod_compat_alt`, `BraceMod.gamma_compat_smul₁`, `BraceMod.smul₂_eq_gamma`,
  `BraceMod.gammaModObj`: alternative compatibility, `Γ_M`-compatibilities, and `H₂`-action.
- `BraceMod.IsZhuModule`, `BraceMod.isZhuModule_of_isCocomm`, `BraceMod.self_isZhuModule_iff`:
  comparison with Zhu's Hopf brace module condition.
- `braceModMonoidalCategory`, `braceModSymmetricCategory`: symmetric monoidal structure on
  `BraceMod ℍ` when `C` is symmetric and `ℍ` is cocommutative.
- `braceModToCocycleModFunctor`, `cocycleModToBraceModFunctor`, `cocycleModEquivBraceMod`,
  `braceToICModEquivBraceMod`: equivalences between `CocycleMod` and `BraceMod`.

## Source correspondence
- `main.tex` Section 2, lines 757–889 (`l-mod`, `mod-l1`, `ch`,
  `yo`, `GMH1`, `th-mon-cat21`, `pHpi`, `pHpi1`, `crpHpi`).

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

/-- A left module over a Hopf brace `ℍ` consists of an object `M` equipped with left
`ℍ.H₁`- and `ℍ.H₂`-module structures satisfying the Hopf brace module compatibility. -/
structure BraceMod (ℍ : HopfBrace C) where
  /-- Underlying carrier object in `C`. -/
  M : C
  /-- Left `ℍ.H₁`-module structure on `M`. -/
  mod₁ : let := ℍ.hopf₁.toMonObj; ModObj ℍ.X M
  /-- Left `ℍ.H₂`-module structure on `M`. -/
  mod₂ : let := ℍ.hopf₂.toMonObj; ModObj ℍ.X M
  /-- Hopf brace module compatibility between `mod₁` and `mod₂`. -/
  mod_compat :
    (ℍ.X ◁ @ModObj.smul C _ _ C _ _ ℍ.X ℍ.hopf₁.toMonObj M mod₁) ≫
        @ModObj.smul C _ _ C _ _ ℍ.X ℍ.hopf₂.toMonObj M mod₂ =
      ℍ.comul ▷ (ℍ.X ⊗ M) ≫ tensorμ ℍ.X ℍ.X ℍ.X M ≫
        (ℍ.mul₂ ⊗ₘ (ℍ.comul ▷ M ≫ (α_ ℍ.X ℍ.X M).hom ≫
          (ℍ.antipode₁ ⊗ₘ @ModObj.smul C _ _ C _ _ ℍ.X ℍ.hopf₂.toMonObj M mod₂) ≫
          @ModObj.smul C _ _ C _ _ ℍ.X ℍ.hopf₁.toMonObj M mod₁)) ≫
        @ModObj.smul C _ _ C _ _ ℍ.X ℍ.hopf₁.toMonObj M mod₁

namespace BraceMod

variable {ℍ : HopfBrace C}

/-- Left `ℍ.H₁`-action morphism `ℍ.X ⊗ X.M ⟶ X.M`. -/
def smul₁ (X : BraceMod ℍ) : ℍ.X ⊗ X.M ⟶ X.M :=
  @ModObj.smul C _ _ C _ _ ℍ.X ℍ.hopf₁.toMonObj X.M X.mod₁

/-- Definitional unfolding of `BraceMod.smul₁`. -/
lemma smul₁_def (X : BraceMod ℍ) :
    X.smul₁ = @ModObj.smul C _ _ C _ _ ℍ.X ℍ.hopf₁.toMonObj X.M X.mod₁ := rfl

/-- Left `ℍ.H₂`-action morphism `ℍ.X ⊗ X.M ⟶ X.M`. -/
def smul₂ (X : BraceMod ℍ) : ℍ.X ⊗ X.M ⟶ X.M :=
  @ModObj.smul C _ _ C _ _ ℍ.X ℍ.hopf₂.toMonObj X.M X.mod₂

/-- Definitional unfolding of `BraceMod.smul₂`. -/
lemma smul₂_def (X : BraceMod ℍ) :
    X.smul₂ = @ModObj.smul C _ _ C _ _ ℍ.X ℍ.hopf₂.toMonObj X.M X.mod₂ := rfl

/-- Unit axiom for `X.smul₁`. -/
@[reassoc] lemma one_smul₁ (X : BraceMod ℍ) : (ℍ.one₁ ▷ X.M) ≫ X.smul₁ = (λ_ X.M).hom :=
  let := ℍ.hopf₁.toMonObj; let := X.mod₁; ModObj.one_smul_self ℍ.X X.M

/-- Associativity axiom for `X.smul₁`. -/
@[reassoc] lemma mul_smul₁ (X : BraceMod ℍ) :
    (ℍ.mul₁ ▷ X.M) ≫ X.smul₁ = (α_ ℍ.X ℍ.X X.M).hom ≫ (ℍ.X ◁ X.smul₁) ≫ X.smul₁ :=
  let := ℍ.hopf₁.toMonObj; let := X.mod₁; ModObj.mul_smul_self ℍ.X X.M

/-- Unit axiom for `X.smul₂`. -/
@[reassoc] lemma one_smul₂ (X : BraceMod ℍ) : (ℍ.one₂ ▷ X.M) ≫ X.smul₂ = (λ_ X.M).hom :=
  let := ℍ.hopf₂.toMonObj; let := X.mod₂; ModObj.one_smul_self ℍ.X X.M

/-- Associativity axiom for `X.smul₂`. -/
@[reassoc] lemma mul_smul₂ (X : BraceMod ℍ) :
    (ℍ.mul₂ ▷ X.M) ≫ X.smul₂ = (α_ ℍ.X ℍ.X X.M).hom ≫ (ℍ.X ◁ X.smul₂) ≫ X.smul₂ :=
  let := ℍ.hopf₂.toMonObj; let := X.mod₂; ModObj.mul_smul_self ℍ.X X.M

/-- Induced left `ℍ.H₂`-action candidate `Γ_M = ψ_M^1 ∘ (λ_H^1 ⊗ ψ_M^2) ∘ (δ_H ⊗ M)`. -/
def gamma (X : BraceMod ℍ) : ℍ.X ⊗ X.M ⟶ X.M :=
  ℍ.comul ▷ X.M ≫ (α_ ℍ.X ℍ.X X.M).hom ≫ (ℍ.antipode₁ ⊗ₘ X.smul₂) ≫ X.smul₁

/-- Definitional unfolding of `BraceMod.gamma`. -/
lemma gamma_def (X : BraceMod ℍ) :
    X.gamma = ℍ.comul ▷ X.M ≫ (α_ ℍ.X ℍ.X X.M).hom ≫ (ℍ.antipode₁ ⊗ₘ X.smul₂) ≫ X.smul₁ :=
  rfl

/-- Hopf brace module compatibility restated in terms of `X.smul₁`, `X.smul₂`, and `X.gamma`. -/
@[reassoc] lemma mod_compat_eq (X : BraceMod ℍ) :
    (ℍ.X ◁ X.smul₁) ≫ X.smul₂ =
      ℍ.comul ▷ (ℍ.X ⊗ X.M) ≫ tensorμ ℍ.X ℍ.X ℍ.X X.M ≫ (ℍ.mul₂ ⊗ₘ X.gamma) ≫ X.smul₁ :=
  X.mod_compat

end BraceMod

/-- A morphism of left `ℍ`-modules is a morphism `hom : X.M ⟶ Y.M` in `C` that is both
left `ℍ.H₁`-linear and left `ℍ.H₂`-linear. -/
@[ext] structure BraceModHom {ℍ : HopfBrace C} (X Y : BraceMod ℍ) where
  /-- Underlying morphism `X.M ⟶ Y.M` in `C`. -/
  hom : X.M ⟶ Y.M
  /-- `hom` is a left `ℍ.H₁`-module morphism. -/
  isModHom₁ : let := ℍ.hopf₁.toMonObj; let := X.mod₁; let := Y.mod₁; IsModHom ℍ.X hom
  /-- `hom` is a left `ℍ.H₂`-module morphism. -/
  isModHom₂ : let := ℍ.hopf₂.toMonObj; let := X.mod₂; let := Y.mod₂; IsModHom ℍ.X hom

namespace BraceModHom

/-- Identity morphism on a left `ℍ`-module. -/
def id {ℍ : HopfBrace C} (X : BraceMod ℍ) : BraceModHom X X where
  hom := 𝟙 X.M
  isModHom₁ := let := ℍ.hopf₁.toMonObj; let := X.mod₁; inferInstance
  isModHom₂ := let := ℍ.hopf₂.toMonObj; let := X.mod₂; inferInstance

/-- Composition of left `ℍ`-module morphisms. -/
def comp {ℍ : HopfBrace C} {X Y Z : BraceMod ℍ}
    (f : BraceModHom X Y) (g : BraceModHom Y Z) : BraceModHom X Z where
  hom := f.hom ≫ g.hom
  isModHom₁ := let := ℍ.hopf₁.toMonObj; let := X.mod₁; let := Y.mod₁; let := Z.mod₁
    have := f.isModHom₁; have := g.isModHom₁; inferInstance
  isModHom₂ := let := ℍ.hopf₂.toMonObj; let := X.mod₂; let := Y.mod₂; let := Z.mod₂
    have := f.isModHom₂; have := g.isModHom₂; inferInstance

end BraceModHom

/-- Category of left modules over a Hopf brace `ℍ`. -/
instance {ℍ : HopfBrace C} : Category (BraceMod ℍ) where
  Hom := BraceModHom; id := BraceModHom.id; comp := BraceModHom.comp
  id_comp f := by ext; exact Category.id_comp _
  comp_id f := by ext; exact Category.comp_id _
  assoc f g h := by ext; exact Category.assoc _ _ _

namespace BraceModHom

variable {ℍ : HopfBrace C}

/-- Extensionality for morphisms in `BraceMod ℍ`. -/
@[ext] lemma hom_ext {X Y : BraceMod ℍ} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  BraceModHom.ext h

@[simp] lemma id_hom' (X : BraceMod ℍ) : (𝟙 X : X ⟶ X).hom = 𝟙 X.M := rfl

@[simp]
lemma comp_hom' {X Y Z : BraceMod ℍ} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Equivariance of `f.hom` for the left `ℍ.H₁`-actions. -/
@[reassoc] lemma hom_smul₁ {X Y : BraceMod ℍ} (f : X ⟶ Y) :
    X.smul₁ ≫ f.hom = (ℍ.X ◁ f.hom) ≫ Y.smul₁ :=
  let := ℍ.hopf₁.toMonObj; let := X.mod₁; let := Y.mod₁; have := f.isModHom₁; IsModHom.smul_hom

/-- Equivariance of `f.hom` for the left `ℍ.H₂`-actions. -/
@[reassoc] lemma hom_smul₂ {X Y : BraceMod ℍ} (f : X ⟶ Y) :
    X.smul₂ ≫ f.hom = (ℍ.X ◁ f.hom) ≫ Y.smul₂ :=
  let := ℍ.hopf₂.toMonObj; let := X.mod₂; let := Y.mod₂; have := f.isModHom₂; IsModHom.smul_hom

/-- Every morphism `f : X ⟶ Y` in `BraceMod ℍ` intertwines the induced actions `Γ_M`. -/
@[reassoc] lemma hom_gamma {X Y : BraceMod ℍ} (f : X ⟶ Y) :
    X.gamma ≫ f.hom = (ℍ.X ◁ f.hom) ≫ Y.gamma := by
  dsimp only [BraceMod.gamma]; simp only [Category.assoc, f.hom_smul₁]
  have h1 : (ℍ.antipode₁ ⊗ₘ X.smul₂) ≫ (ℍ.X ◁ f.hom) =
      (ℍ.X ◁ (ℍ.X ◁ f.hom)) ≫ (ℍ.antipode₁ ⊗ₘ Y.smul₂) := by
    conv_lhs => rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, f.hom_smul₂,
      ← Category.id_comp ℍ.antipode₁, ← tensorHom_comp_tensorHom, id_tensorHom]
  rw [← Category.assoc (ℍ.antipode₁ ⊗ₘ X.smul₂), h1, Category.assoc,
    ← associator_naturality_right_assoc, whisker_exchange_assoc]

end BraceModHom

end Definitions

section Examples

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

namespace BraceMod

private lemma trivial_gamma_aux (ℍ : HopfBrace C) :
    ℍ.comul ▷ 𝟙_ C ≫ (α_ ℍ.X ℍ.X (𝟙_ C)).hom ≫
        (ℍ.antipode₁ ⊗ₘ ((ρ_ ℍ.X).hom ≫ ℍ.counit)) ≫ (ρ_ ℍ.X).hom ≫ ℍ.counit =
      (ρ_ ℍ.X).hom ≫ ℍ.counit := by
  let := ℍ.hopf₁
  have h1 : (ℍ.antipode₁ ⊗ₘ ((ρ_ ℍ.X).hom ≫ ℍ.counit)) ≫ (ρ_ ℍ.X).hom ≫ ℍ.counit =
      (ℍ.X ◁ ((ρ_ ℍ.X).hom ≫ ℍ.counit)) ≫ (ρ_ ℍ.X).hom ≫ ℍ.counit := by
    rw [tensorHom_def', Category.assoc, rightUnitor_naturality_assoc, HopfObj.antipode_counit]
  have h2 : (α_ ℍ.X ℍ.X (𝟙_ C)).hom ≫ (ℍ.X ◁ (ρ_ ℍ.X).hom) = (ρ_ (ℍ.X ⊗ ℍ.X)).hom := by monoidal
  rw [h1, whiskerLeft_comp, Category.assoc, reassoc_of% h2,
    rightUnitor_naturality_assoc, ComonObj.comul_counit_assoc, Iso.inv_hom_id_assoc]

/-- Self left `ℍ`-module `(ℍ.X, μ₁, μ₂)` associated to a Hopf brace `ℍ`. -/
def self (ℍ : HopfBrace C) : BraceMod ℍ where
  M := ℍ.X
  mod₁ := let := ℍ.hopf₁.toMonObj; ModObj.regular ℍ.X
  mod₂ := let := ℍ.hopf₂.toMonObj; ModObj.regular ℍ.X
  mod_compat := ℍ.brace_compat

@[simp] lemma self_M (ℍ : HopfBrace C) : (BraceMod.self ℍ).M = ℍ.X := rfl
@[simp] lemma self_smul₁ (ℍ : HopfBrace C) : (BraceMod.self ℍ).smul₁ = ℍ.mul₁ := rfl
@[simp] lemma self_smul₂ (ℍ : HopfBrace C) : (BraceMod.self ℍ).smul₂ = ℍ.mul₂ := rfl
@[simp] lemma self_gamma (ℍ : HopfBrace C) : (BraceMod.self ℍ).gamma = ℍ.gamma := rfl

/-- Trivial left `ℍ`-module `(𝟙_ C, ε_H, ε_H)` associated to a Hopf brace `ℍ`. -/
def trivial (ℍ : HopfBrace C) : BraceMod ℍ where
  M := 𝟙_ C
  mod₁ := let := ℍ.hopf₁.toBimonObj; trivialModObj ℍ.X
  mod₂ := let := ℍ.hopf₂.toBimonObj; trivialModObj ℍ.X
  mod_compat := by
    let := ℍ.hopf₁.toBimonObj; let := ComonObj.instTensorUnit C
    have hm2c : ℍ.mul₂ ≫ ℍ.counit = (ℍ.counit ⊗ₘ ℍ.counit) ≫ (λ_ (𝟙_ C)).hom := by
      let := ℍ.hopf₂.toBimonObj; simpa only [ℍ.counit₂_eq] using Bimon.mul_counit ℍ.X
    change (ℍ.X ◁ ((ρ_ ℍ.X).hom ≫ ℍ.counit)) ≫ (ρ_ ℍ.X).hom ≫
        @ComonObj.counit C _ _ ℍ.X ℍ.hopf₂.toComonObj = ℍ.comul ▷ (ℍ.X ⊗ 𝟙_ C) ≫
      tensorμ ℍ.X ℍ.X ℍ.X (𝟙_ C) ≫ (ℍ.mul₂ ⊗ₘ (ℍ.comul ▷ 𝟙_ C ≫ (α_ ℍ.X ℍ.X (𝟙_ C)).hom ≫
        (ℍ.antipode₁ ⊗ₘ ((ρ_ ℍ.X).hom ≫ @ComonObj.counit C _ _ ℍ.X ℍ.hopf₂.toComonObj)) ≫
        (ρ_ ℍ.X).hom ≫ ℍ.counit)) ≫ (ρ_ ℍ.X).hom ≫ ℍ.counit
    rw [ℍ.counit₂_eq, trivial_gamma_aux ℍ]
    have hL : (ℍ.X ◁ ((ρ_ ℍ.X).hom ≫ ℍ.counit)) ≫ (ρ_ ℍ.X).hom ≫ ℍ.counit =
        (ℍ.counit ⊗ₘ (ℍ.counit ▷ 𝟙_ C)) ≫ (𝟙_ C ◁ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).hom := by
      rw [← rightUnitor_naturality ℍ.counit, whiskerLeft_comp_assoc, whisker_exchange_assoc,
        ← tensorHom_def'_assoc]
    have hR1 : (ℍ.mul₂ ⊗ₘ ((ρ_ ℍ.X).hom ≫ ℍ.counit)) ≫ (ρ_ ℍ.X).hom ≫ ℍ.counit =
        ((ℍ.counit ⊗ₘ ℍ.counit) ⊗ₘ (ℍ.counit ▷ 𝟙_ C)) ≫
          ((λ_ (𝟙_ C)).hom ⊗ₘ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).hom := by
      rw [← rightUnitor_naturality ℍ.counit, ← Category.assoc (ℍ.mul₂ ⊗ₘ _),
        ← tensorHom_id ℍ.counit (𝟙_ C), tensorHom_comp_tensorHom, hm2c, Category.comp_id,
        ← tensorHom_comp_tensorHom_assoc]
    have hnat : tensorμ ℍ.X ℍ.X ℍ.X (𝟙_ C) ≫ ((ℍ.counit ⊗ₘ ℍ.counit) ⊗ₘ (ℍ.counit ▷ 𝟙_ C)) =
        ((ℍ.counit ⊗ₘ ℍ.counit) ⊗ₘ (ℍ.counit ▷ 𝟙_ C)) ≫ tensorμ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) := by
      simpa only [id_tensorHom_id, tensorHom_id] using
        (tensorμ_natural ℍ.counit ℍ.counit ℍ.counit (𝟙 (𝟙_ C))).symm
    have hcom : ℍ.comul ▷ (ℍ.X ⊗ 𝟙_ C) ≫ ((ℍ.counit ⊗ₘ ℍ.counit) ⊗ₘ (ℍ.counit ▷ 𝟙_ C)) =
        (ℍ.counit ⊗ₘ (ℍ.counit ▷ 𝟙_ C)) ≫ ((λ_ (𝟙_ C)).inv ▷ (𝟙_ C ⊗ 𝟙_ C)) := by
      have hc : ℍ.comul ≫ (ℍ.counit ⊗ₘ ℍ.counit) = ℍ.counit ≫ (λ_ (𝟙_ C)).inv := by
        rw [tensorHom_def, ComonObj.counit_comul_assoc, leftUnitor_inv_naturality]
      rw [← tensorHom_id, tensorHom_comp_tensorHom, hc, Category.id_comp,
        ← Category.comp_id (_ ▷ _), ← tensorHom_comp_tensorHom, tensorHom_id, Category.comp_id]
    have hmon : ((λ_ (𝟙_ C)).inv ▷ (𝟙_ C ⊗ 𝟙_ C)) ≫ tensorμ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) ≫
          ((λ_ (𝟙_ C)).hom ⊗ₘ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).hom =
        (𝟙_ C ◁ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).hom := by
      dsimp only [tensorμ]; rw [braiding_tensorUnit_left]; monoidal
    rw [hL, hR1, ← Category.assoc (tensorμ ℍ.X ℍ.X ℍ.X (𝟙_ C)), hnat]
    simp only [← Category.assoc]; rw [hcom]; simp only [Category.assoc, hmon]

@[simp] lemma trivial_M (ℍ : HopfBrace C) : (BraceMod.trivial ℍ).M = 𝟙_ C := rfl
@[simp] lemma trivial_smul₁ (ℍ : HopfBrace C) :
    (BraceMod.trivial ℍ).smul₁ = (ρ_ ℍ.X).hom ≫ ℍ.counit := rfl
@[simp] lemma trivial_smul₂ (ℍ : HopfBrace C) :
    (BraceMod.trivial ℍ).smul₂ = (ρ_ ℍ.X).hom ≫ ℍ.counit := by
  rw [smul₂_def]; exact congrArg ((ρ_ ℍ.X).hom ≫ ·) ℍ.counit₂_eq

/-- On the trivial left `ℍ`-module, `Γ_{𝟙_ C}` coincides with the counit action. -/
@[simp] lemma trivial_gamma (ℍ : HopfBrace C) :
    (BraceMod.trivial ℍ).gamma = (ρ_ ℍ.X).hom ≫ ℍ.counit := by
  rw [BraceMod.gamma_def, trivial_smul₁, trivial_smul₂]; exact trivial_gamma_aux ℍ

end BraceMod

/-- Functor `J : Mod C H.X ⥤ BraceMod (trivialBrace H)` sending `(M, ψ_M)` to `(M, ψ_M, ψ_M)`. -/
def modToTrivialBraceModFunctor (H : Hopf C) : Mod C H.X ⥤ BraceMod (trivialBrace H) where
  obj X := let := H.hopf; let := X.mod
    { M := X.X, mod₁ := X.mod, mod₂ := X.mod
      mod_compat := by
        change (H.X ◁ γ[H.X, X.X]) ≫ γ[H.X, X.X] = Δ[H.X] ▷ (H.X ⊗ X.X) ≫
          tensorμ H.X H.X H.X X.X ≫ (μ[H.X] ⊗ₘ (Δ[H.X] ▷ X.X ≫ (α_ H.X H.X X.X).hom ≫
            (𝒮[H.X] ⊗ₘ γ[H.X, X.X]) ≫ γ[H.X, X.X])) ≫ γ[H.X, X.X]
        have hg : Δ[H.X] ▷ X.X ≫ (α_ H.X H.X X.X).hom ≫ (𝒮[H.X] ⊗ₘ γ[H.X, X.X]) ≫
            γ[H.X, X.X] = ε[H.X] ▷ X.X ≫ (λ_ X.X).hom := by
          rw [tensorHom_def, Category.assoc, ModObj.mul_smul_self_flip,
            associator_inv_naturality_left_assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
            ← comp_whiskerRight_assoc, Category.assoc Δ[H.X], HopfObj.antipode_left,
            comp_whiskerRight_assoc, ModObj.one_smul_self]
        have hnat : tensorμ H.X H.X H.X X.X ≫ ((𝟙 H.X ⊗ₘ 𝟙 H.X) ⊗ₘ (ε[H.X] ⊗ₘ 𝟙 X.X)) =
            ((𝟙 H.X ⊗ₘ ε[H.X]) ⊗ₘ (𝟙 H.X ⊗ₘ 𝟙 X.X)) ≫ tensorμ H.X (𝟙_ C) H.X X.X := by
          simpa using (tensorμ_natural (𝟙 H.X) ε[H.X] (𝟙 H.X) (𝟙 X.X)).symm
        have hunitor : (ρ_ H.X).inv ▷ (H.X ⊗ X.X) ≫ tensorμ H.X (𝟙_ C) H.X X.X ≫
              ((H.X ⊗ H.X) ◁ (λ_ X.X).hom) = (α_ H.X H.X X.X).inv := by
          dsimp only [tensorμ]; rw [braiding_tensorUnit_left]; monoidal
        rw [hg, ← Category.id_comp μ[H.X], ← tensorHom_comp_tensorHom, ← tensorHom_id ε[H.X] X.X,
          ← id_tensorHom_id H.X H.X]
        simp only [Category.assoc]; rw [reassoc_of% hnat, id_tensorHom_id, tensorHom_id,
          id_tensorHom, ← comp_whiskerRight_assoc, ComonObj.comul_counit, tensorHom_def']
        simp only [Category.assoc]; slice_rhs 1 3 => exact hunitor
        simp only [Category.assoc]; rw [ModObj.mul_smul_self, Iso.inv_hom_id_assoc] }
  map f := { hom := f.hom, isModHom₁ := f.isModHom, isModHom₂ := f.isModHom }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[simp] lemma modToTrivialBraceModFunctor_obj_M (H : Hopf C) (X : Mod C H.X) :
    ((modToTrivialBraceModFunctor H).obj X).M = X.X := rfl
@[simp] lemma modToTrivialBraceModFunctor_obj_smul₁ (H : Hopf C) (X : Mod C H.X) :
    ((modToTrivialBraceModFunctor H).obj X).smul₁ =
      (let := H.hopf.toMonObj; γ[H.X, X.X]) := rfl
@[simp] lemma modToTrivialBraceModFunctor_obj_smul₂ (H : Hopf C) (X : Mod C H.X) :
    ((modToTrivialBraceModFunctor H).obj X).smul₂ =
      (let := H.hopf.toMonObj; γ[H.X, X.X]) := rfl
@[simp] lemma modToTrivialBraceModFunctor_map_hom (H : Hopf C) {X Y : Mod C H.X} (f : X ⟶ Y) :
    ((modToTrivialBraceModFunctor H).map f).hom = f.hom := rfl

/-- Forgetful functor `L : BraceMod (trivialBrace H) ⥤ Mod C H.X` keeping the `H`-action. -/
def trivialBraceModToModFunctor (H : Hopf C) : BraceMod (trivialBrace H) ⥤ Mod C H.X where
  obj X := let := H.hopf.toMonObj; { X := X.M, mod := X.mod₁ }
  map f := let := H.hopf.toMonObj; { hom := f.hom, isModHom := f.isModHom₁ }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[simp] lemma trivialBraceModToModFunctor_obj_X (H : Hopf C) (X : BraceMod (trivialBrace H)) :
    ((trivialBraceModToModFunctor H).obj X).X = X.M := rfl
@[simp] lemma trivialBraceModToModFunctor_map_hom (H : Hopf C)
    {X Y : BraceMod (trivialBrace H)} (f : X ⟶ Y) :
    ((trivialBraceModToModFunctor H).map f).hom = f.hom := rfl

/-- Strict functorial identity `J ⋙ L = id` (`L ∘ J = id`) on `Mod C H.X`. -/
theorem trivialBraceModToMod_comp_modToTrivialBraceMod (H : Hopf C) :
    modToTrivialBraceModFunctor H ⋙ trivialBraceModToModFunctor H = 𝟭 (Mod C H.X) :=
  rfl

end Examples

section ModuleIdentities

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

private lemma tensorHom_comp_right {W X Y Z₁ Z₂ : C} (f : W ⟶ X) (g₁ : Y ⟶ Z₁) (g₂ : Z₁ ⟶ Z₂) :
    f ⊗ₘ (g₁ ≫ g₂) = (W ◁ g₁) ≫ (f ⊗ₘ g₂) := by
  rw [tensorHom_def', whiskerLeft_comp, Category.assoc, ← tensorHom_def']

private lemma tensorHom_comp_left {W₁ W₂ X Y Z : C} (f₁ : W₁ ⟶ W₂) (f₂ : W₂ ⟶ X) (g : Y ⟶ Z) :
    (f₁ ≫ f₂) ⊗ₘ g = (f₁ ▷ Y) ≫ (f₂ ⊗ₘ g) := by
  rw [tensorHom_def, comp_whiskerRight, Category.assoc, ← tensorHom_def]

private lemma whiskerLeft_whiskerRight_assoc {X Y Y' Z : C} (f : Y ⟶ Y') :
    (X ◁ f) ▷ Z = (α_ X Y Z).hom ≫ (X ◁ (f ▷ Z)) ≫ (α_ X Y' Z).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, associator_naturality_middle]

private lemma whiskerLeft_whiskerLeft_assoc {X Y Z Z' : C} (f : Z ⟶ Z') :
    X ◁ (Y ◁ f) = (α_ X Y Z).inv ≫ ((X ⊗ Y) ◁ f) ≫ (α_ X Y Z').hom := by
  rw [Iso.eq_inv_comp, associator_naturality_right]

private lemma whiskerRight_whiskerRight_assoc {X X' Y Z : C} (f : X ⟶ X') :
    (f ▷ Y) ▷ Z = (α_ X Y Z).hom ≫ (f ▷ (Y ⊗ Z)) ≫ (α_ X' Y Z).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, associator_naturality_left]

variable [BraidedCategory C]

private lemma tensorμ_inner_assoc_bridge_mod (A B C₁ D M : C) :
    ((α_ A B C₁).hom ▷ (D ⊗ M)) ≫ (α_ A (B ⊗ C₁) (D ⊗ M)).hom ≫
        (A ◁ tensorμ B C₁ D M) ≫ (α_ A (B ⊗ D) (C₁ ⊗ M)).inv =
      tensorμ (A ⊗ B) C₁ D M ≫ ((α_ A B D).hom ▷ (C₁ ⊗ M)) := by
  dsimp only [tensorμ]
  simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_whiskerLeft_assoc ((β_ C₁ D).hom ▷ M)]
  calc
    _ = 𝟙 _ ⊗≫ ((A ⊗ B) ◁ ((β_ C₁ D).hom ▷ M)) ⊗≫ ((α_ A B D).hom ▷ (C₁ ⊗ M)) := by monoidal
    _ = _ := by monoidal

private lemma comul_tensorμ_double_bridge_mod (X M : C) [ComonObj X] :
    Δ[X] ▷ (X ⊗ M) ≫ (α_ X X (X ⊗ M)).hom ≫ (X ◁ (Δ[X] ▷ (X ⊗ M))) ≫
        (X ◁ tensorμ X X X M) ≫ (α_ X (X ⊗ X) (X ⊗ M)).inv =
      Δ[X] ▷ (X ⊗ M) ≫ tensorμ X X X M ≫ ((Δ[X] ▷ X ≫ (α_ X X X).hom) ▷ (X ⊗ M)) := by
  have hnat : ((Δ[X] ▷ X) ▷ (X ⊗ M)) ≫ tensorμ (X ⊗ X) X X M =
      tensorμ X X X M ≫ ((Δ[X] ▷ X) ▷ (X ⊗ M)) := by
    simpa [tensorHom_id] using tensorμ_natural_left Δ[X] (𝟙 X) X M
  slice_lhs 2 3 => rw [← associator_naturality_middle]
  simp only [Category.assoc]; rw [← comp_whiskerRight_assoc, ComonObj.comul_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  slice_lhs 3 6 => rw [tensorμ_inner_assoc_bridge_mod]
  slice_lhs 2 3 => rw [hnat]
  simp only [Category.assoc, ← comp_whiskerRight]

private lemma tensorμ_assoc_braid_mod (A B C₁ D E : C) :
    ((α_ A B C₁).hom ▷ (D ⊗ E)) ≫ tensorμ A (B ⊗ C₁) D E ≫
        ((A ⊗ D) ◁ (α_ B C₁ E).hom) ≫ (α_ (A ⊗ D) B (C₁ ⊗ E)).inv =
      tensorμ (A ⊗ B) C₁ D E ≫
        (((α_ A B D).hom ≫ (A ◁ (β_ B D).hom) ≫ (α_ A D B).inv) ▷ (C₁ ⊗ E)) := by
  dsimp only [tensorμ]; rw [braiding_tensor_left_hom]
  simp only [comp_whiskerRight, Category.assoc, whiskerLeft_whiskerRight_assoc (β_ C₁ D).hom,
    whiskerRight_whiskerRight_assoc (β_ B D).hom]
  simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_whiskerLeft_assoc ((β_ C₁ D).hom ▷ E),
    whiskerLeft_whiskerRight_assoc (β_ B D).hom]
  calc _ = 𝟙 _ ⊗≫ ((A ⊗ B) ◁ ((β_ C₁ D).hom ▷ E)) ⊗≫
        ((A ◁ (β_ B D).hom) ▷ (C₁ ⊗ E)) ⊗≫ ((α_ A D B).inv ▷ (C₁ ⊗ E)) := by monoidal
    _ = _ := by monoidal

private lemma tensorμ_comul_right_eq_left_mod (X M : C) [ComonObj X] :
    Δ[X] ▷ (X ⊗ M) ≫ tensorμ X X X M ≫ ((X ⊗ X) ◁ (Δ[X] ▷ M ≫ (α_ X X M).hom)) ≫
        (α_ (X ⊗ X) X (X ⊗ M)).inv =
      Δ[X] ▷ (X ⊗ M) ≫ tensorμ X X X M ≫
        ((Δ[X] ▷ X ≫ (α_ X X X).hom ≫ (X ◁ (β_ X X).hom) ≫ (α_ X X X).inv) ▷ (X ⊗ M)) := by
  have hnatR : tensorμ X X X M ≫ ((X ⊗ X) ◁ (Δ[X] ▷ M)) =
      ((X ◁ Δ[X]) ▷ (X ⊗ M)) ≫ tensorμ X (X ⊗ X) X M := by
    simpa [id_tensorHom] using (tensorμ_natural_left (𝟙 X) Δ[X] X M).symm
  have hnatL : tensorμ X X X M ≫ ((Δ[X] ▷ X) ▷ (X ⊗ M)) =
      ((Δ[X] ▷ X) ▷ (X ⊗ M)) ≫ tensorμ (X ⊗ X) X X M := by
    simpa [tensorHom_id] using (tensorμ_natural_left Δ[X] (𝟙 X) X M).symm
  rw [whiskerLeft_comp]; slice_lhs 2 3 => rw [hnatR]
  simp only [Category.assoc]; rw [← comp_whiskerRight_assoc, ComonObj.comul_assoc]
  simp only [comp_whiskerRight, Category.assoc]; slice_lhs 3 6 => rw [tensorμ_assoc_braid_mod]
  rw [reassoc_of% hnatL.symm]; simp only [comp_whiskerRight]

private lemma tensorμ_whiskerRight_assoc_mod (A B C₁ C₂ D : C) :
    (tensorμ A B C₁ C₂ ▷ D) ≫ (α_ (A ⊗ C₁) (B ⊗ C₂) D).hom ≫
        ((A ⊗ C₁) ◁ (α_ B C₂ D).hom) =
      (α_ (A ⊗ B) (C₁ ⊗ C₂) D).hom ≫ ((A ⊗ B) ◁ (α_ C₁ C₂ D).hom) ≫
        tensorμ A B C₁ (C₂ ⊗ D) := by
  dsimp only [tensorμ]
  simp only [comp_whiskerRight, Category.assoc,
    whiskerLeft_whiskerRight_assoc ((β_ B C₁).hom ▷ C₂),
    whiskerRight_whiskerRight_assoc (β_ B C₁).hom, whiskerLeft_comp]
  calc _ = 𝟙 _ ⊗≫ (A ◁ ((β_ B C₁).hom ▷ (C₂ ⊗ D))) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by monoidal

private lemma comul_tensor_assoc_bridge_mod (ℍ : HopfBrace C) (M : C) :
    ((ℍ.comul ⊗ₘ ℍ.comul) ▷ M) ≫ (tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ▷ M) ≫
        (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) M).hom ≫ ((ℍ.X ⊗ ℍ.X) ◁ (α_ ℍ.X ℍ.X M).hom) =
      (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.comul ▷ (ℍ.X ⊗ M)) ≫
        ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.comul ▷ M ≫ (α_ ℍ.X ℍ.X M).hom)) ≫
        tensorμ ℍ.X ℍ.X ℍ.X (ℍ.X ⊗ M) := by
  have hassoc : ((ℍ.comul ⊗ₘ ℍ.comul) ▷ M) ≫ (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) M).hom ≫
      ((ℍ.X ⊗ ℍ.X) ◁ (α_ ℍ.X ℍ.X M).hom) = (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.comul ▷ (ℍ.X ⊗ M)) ≫
        ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.comul ▷ M ≫ (α_ ℍ.X ℍ.X M).hom)) := by
    rw [tensorHom_def, comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
      associator_naturality_left_assoc, ← whiskerLeft_comp]
  rw [tensorμ_whiskerRight_assoc_mod, reassoc_of% hassoc]

namespace BraceMod

variable {ℍ : HopfBrace C}

private lemma mul_smul₁_inv (X : BraceMod ℍ) :
    (ℍ.X ◁ X.smul₁) ≫ X.smul₁ = (α_ ℍ.X ℍ.X X.M).inv ≫ (ℍ.mul₁ ▷ X.M) ≫ X.smul₁ := by
  rw [Iso.eq_inv_comp, X.mul_smul₁]

/-- Reconstruction of the `ℍ.H₂`-action `X.smul₂` from `X.smul₁` and `X.gamma`. -/
@[reassoc] theorem smul₂_eq_gamma (X : BraceMod ℍ) :
    X.smul₂ = ℍ.comul ▷ X.M ≫ (α_ ℍ.X ℍ.X X.M).hom ≫ (ℍ.X ◁ X.gamma) ≫ X.smul₁ := by
  let := ℍ.hopf₁
  have h1 : (ℍ.X ◁ (ℍ.antipode₁ ⊗ₘ X.smul₂)) ≫ (ℍ.X ◁ X.smul₁) ≫ X.smul₁ =
      (ℍ.X ◁ (ℍ.antipode₁ ▷ (ℍ.X ⊗ X.M))) ≫ (α_ ℍ.X ℍ.X (ℍ.X ⊗ X.M)).inv ≫
        (ℍ.mul₁ ▷ (ℍ.X ⊗ X.M)) ≫ (ℍ.X ◁ X.smul₂) ≫ X.smul₁ := by
    rw [X.mul_smul₁_inv, tensorHom_def, whiskerLeft_comp]; simp only [Category.assoc]
    rw [associator_inv_naturality_right_assoc, ← whisker_exchange_assoc]
  have ha : (α_ ℍ.X (ℍ.X ⊗ ℍ.X) X.M).hom ≫ (ℍ.X ◁ (α_ ℍ.X ℍ.X X.M).hom) ≫
      (α_ ℍ.X ℍ.X (ℍ.X ⊗ X.M)).inv =
      ((α_ ℍ.X ℍ.X ℍ.X).inv ▷ X.M) ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X X.M).hom := by monoidal
  have h2 : (α_ ℍ.X ℍ.X X.M).hom ≫ (ℍ.X ◁ (ℍ.comul ▷ X.M)) ≫ (ℍ.X ◁ (α_ ℍ.X ℍ.X X.M).hom) ≫
        (ℍ.X ◁ (ℍ.antipode₁ ▷ (ℍ.X ⊗ X.M))) ≫ (α_ ℍ.X ℍ.X (ℍ.X ⊗ X.M)).inv =
      (((ℍ.X ◁ ℍ.comul) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv) ▷ X.M) ≫
        (α_ (ℍ.X ⊗ ℍ.X) ℍ.X X.M).hom ≫ ((ℍ.X ◁ ℍ.antipode₁) ▷ (ℍ.X ⊗ X.M)) := by
    rw [associator_inv_naturality_middle, ← associator_naturality_middle_assoc]
    slice_lhs 2 4 => rw [ha]
    simp only [Category.assoc, ← comp_whiskerRight_assoc]
  have hmon : ((λ_ ℍ.X).inv ▷ X.M) ≫ (α_ (𝟙_ C) ℍ.X X.M).hom ≫ (λ_ (ℍ.X ⊗ X.M)).hom =
      𝟙 (ℍ.X ⊗ X.M) := by monoidal
  symm; dsimp only [BraceMod.gamma]; simp only [whiskerLeft_comp, Category.assoc]; rw [h1]
  slice_lhs 2 6 => rw [h2]
  simp only [Category.assoc]
  rw [← Category.assoc (ℍ.comul ▷ X.M), ← comp_whiskerRight, ← ComonObj.comul_assoc_flip,
    comp_whiskerRight_assoc, associator_naturality_left_assoc]
  slice_lhs 3 5 => rw [← comp_whiskerRight, ← comp_whiskerRight, HopfObj.antipode_right]
  simp only [Category.assoc]; rw [← associator_naturality_left_assoc]
  slice_lhs 1 2 => rw [← comp_whiskerRight, comp_whiskerRight ℍ.counit ℍ.one₁ ℍ.X,
    ComonObj.counit_comul_assoc, comp_whiskerRight]
  simp only [Category.assoc]; rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    X.one_smul₁, leftUnitor_naturality, reassoc_of% hmon]

/-- Equivalence between the two forms of Hopf brace module compatibility. -/
theorem mod_compat_iff_alt (ℍ : HopfBrace C) {M : C}
    (mod₁ : let := ℍ.hopf₁.toMonObj; ModObj ℍ.X M)
    (mod₂ : let := ℍ.hopf₂.toMonObj; ModObj ℍ.X M) :
    let smul₁ : ℍ.X ⊗ M ⟶ M := @ModObj.smul C _ _ C _ _ ℍ.X ℍ.hopf₁.toMonObj M mod₁
    let smul₂ : ℍ.X ⊗ M ⟶ M := @ModObj.smul C _ _ C _ _ ℍ.X ℍ.hopf₂.toMonObj M mod₂
    let gam := ℍ.comul ▷ M ≫ (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.antipode₁ ⊗ₘ smul₂) ≫ smul₁
    (ℍ.X ◁ smul₁) ≫ smul₂ =
        ℍ.comul ▷ (ℍ.X ⊗ M) ≫ tensorμ ℍ.X ℍ.X ℍ.X M ≫ (ℍ.mul₂ ⊗ₘ gam) ≫ smul₁ ↔
      (ℍ.X ◁ smul₁) ≫ smul₂ =
        ℍ.comul ▷ (ℍ.X ⊗ M) ≫ tensorμ ℍ.X ℍ.X ℍ.X M ≫ (ℍ.gamma' ⊗ₘ smul₂) ≫ smul₁ := by
  let := ℍ.hopf₁.toComonObj
  let smul₁ : ℍ.X ⊗ M ⟶ M := @ModObj.smul C _ _ C _ _ ℍ.X ℍ.hopf₁.toMonObj M mod₁
  let smul₂ : ℍ.X ⊗ M ⟶ M := @ModObj.smul C _ _ C _ _ ℍ.X ℍ.hopf₂.toMonObj M mod₂
  have hm_inv : (ℍ.X ◁ smul₁) ≫ smul₁ = (α_ ℍ.X ℍ.X M).inv ≫ (ℍ.mul₁ ▷ M) ≫ smul₁ :=
    let := ℍ.hopf₁.toMonObj; let := mod₁; by rw [Iso.eq_inv_comp, ModObj.mul_smul_self ℍ.X M]
  have hm1 : (ℍ.mul₂ ⊗ₘ (ℍ.comul ▷ M ≫ (α_ ℍ.X ℍ.X M).hom ≫
        (ℍ.antipode₁ ⊗ₘ smul₂) ≫ smul₁)) ≫ smul₁ =
      ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.comul ▷ M ≫ (α_ ℍ.X ℍ.X M).hom)) ≫
        (α_ (ℍ.X ⊗ ℍ.X) ℍ.X (ℍ.X ⊗ M)).inv ≫
        (((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁) ⊗ₘ smul₂) ≫ smul₁ := by
    rw [tensorHom_comp_right, tensorHom_comp_right, tensorHom_comp_right,
      tensorHom_def ℍ.mul₂ smul₁]; simp only [Category.assoc, hm_inv]
    rw [tensorHom_def' ℍ.antipode₁ smul₂, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_left_assoc, associator_inv_naturality_middle_assoc,
      associator_inv_naturality_right_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      ← tensorHom_def', ← tensorHom_def'_assoc, ← whiskerLeft_comp_assoc]
  have hm2 : ((ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
          (α_ ℍ.X ℍ.X ℍ.X).inv) ▷ (ℍ.X ⊗ M)) ≫
        (((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁) ⊗ₘ smul₂) = (ℍ.gamma' ⊗ₘ smul₂) := by
    rw [← tensorHom_id _ (ℍ.X ⊗ M), tensorHom_comp_tensorHom, Category.id_comp]
    congr 1; simp only [Category.assoc]; exact (HopfBrace.gamma'_def ℍ).symm
  have hrhs : ℍ.comul ▷ (ℍ.X ⊗ M) ≫ tensorμ ℍ.X ℍ.X ℍ.X M ≫ (ℍ.mul₂ ⊗ₘ (ℍ.comul ▷ M ≫
        (α_ ℍ.X ℍ.X M).hom ≫ (ℍ.antipode₁ ⊗ₘ smul₂) ≫ smul₁)) ≫ smul₁ =
      ℍ.comul ▷ (ℍ.X ⊗ M) ≫ tensorμ ℍ.X ℍ.X ℍ.X M ≫ (ℍ.gamma' ⊗ₘ smul₂) ≫ smul₁ := by
    rw [hm1]; slice_lhs 1 4 => exact tensorμ_comul_right_eq_left_mod ℍ.X M
    simp only [Category.assoc]; rw [reassoc_of% hm2]
  dsimp only; rw [hrhs]

/-- Alternative Hopf brace module compatibility condition in terms of `ℍ.gamma'`. -/
lemma mod_compat_alt (X : BraceMod ℍ) :
    (ℍ.X ◁ X.smul₁) ≫ X.smul₂ =
      ℍ.comul ▷ (ℍ.X ⊗ X.M) ≫ tensorμ ℍ.X ℍ.X ℍ.X X.M ≫ (ℍ.gamma' ⊗ₘ X.smul₂) ≫ X.smul₁ :=
  (mod_compat_iff_alt ℍ X.mod₁ X.mod₂).mp X.mod_compat_eq

/-- Equivariance of `X.gamma` with respect to the first action `X.smul₁`. -/
@[reassoc] theorem gamma_compat_smul₁ (X : BraceMod ℍ) :
    (ℍ.X ◁ X.smul₁) ≫ X.gamma =
      ℍ.comul ▷ (ℍ.X ⊗ X.M) ≫ tensorμ ℍ.X ℍ.X ℍ.X X.M ≫ (ℍ.gamma ⊗ₘ X.gamma) ≫ X.smul₁ := by
  let := ℍ.hopf₁.toComonObj
  have h1 : (ℍ.X ◁ X.smul₁) ≫ ℍ.comul ▷ X.M ≫ (α_ ℍ.X ℍ.X X.M).hom =
      ℍ.comul ▷ (ℍ.X ⊗ X.M) ≫ (α_ ℍ.X ℍ.X (ℍ.X ⊗ X.M)).hom ≫ (ℍ.X ◁ (ℍ.X ◁ X.smul₁)) := by
    rw [whisker_exchange_assoc, associator_naturality_right]
  have h3 : (ℍ.antipode₁ ⊗ₘ (ℍ.comul ▷ (ℍ.X ⊗ X.M) ≫ tensorμ ℍ.X ℍ.X ℍ.X X.M ≫
        (ℍ.mul₂ ⊗ₘ X.gamma) ≫ X.smul₁)) ≫ X.smul₁ =
      (ℍ.X ◁ (ℍ.comul ▷ (ℍ.X ⊗ X.M))) ≫ (ℍ.X ◁ tensorμ ℍ.X ℍ.X ℍ.X X.M) ≫
        (α_ ℍ.X (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ X.M)).inv ≫
        (((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ⊗ₘ X.gamma) ≫ X.smul₁ := by
    rw [tensorHom_comp_right, tensorHom_comp_right, tensorHom_def' ℍ.antipode₁ (_ ≫ _),
      whiskerLeft_comp]; simp only [Category.assoc]
    rw [whisker_exchange_assoc ℍ.antipode₁ X.smul₁, X.mul_smul₁_inv,
      tensorHom_def ℍ.mul₂ X.gamma, whiskerLeft_comp, Category.assoc]
    slice_lhs 4 5 => rw [whisker_exchange]
    simp only [Category.assoc]; rw [associator_inv_naturality_right_assoc,
      associator_inv_naturality_left_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, ← tensorHom_def', ← tensorHom_def'_assoc,
      ← tensorHom_id (ℍ.antipode₁ ⊗ₘ ℍ.mul₂) (ℍ.X ⊗ X.M), tensorHom_comp_tensorHom_assoc,
      Category.id_comp]
  have h4 : ((ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom) ▷ (ℍ.X ⊗ X.M)) ≫
        (((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ⊗ₘ X.gamma) = ℍ.gamma ⊗ₘ X.gamma := by
    rw [← tensorHom_id _ (ℍ.X ⊗ X.M), tensorHom_comp_tensorHom, Category.id_comp]
    congr 1; simp only [Category.assoc]; exact (HopfBrace.gamma_def ℍ).symm
  conv_lhs => dsimp only [BraceMod.gamma]; rw [reassoc_of% h1]
  slice_lhs 3 4 => rw [← tensorHom_comp_right]
  rw [X.mod_compat_eq, h3]; slice_lhs 1 5 => exact comul_tensorμ_double_bridge_mod ℍ.X X.M
  simp only [Category.assoc]; rw [reassoc_of% h4]

private lemma smul₁_cancel_of_isComonHom (X : BraceMod ℍ) {A : C} (cA : ComonObj A)
    (f : A ⟶ ℍ.X) (hf : @IsComonHom _ _ _ _ _ cA ℍ.hopf₁.toComonObj f)
    {u v : A ⊗ X.M ⟶ X.M}
    (h : let := cA; Δ[A] ▷ X.M ≫ (α_ A A X.M).hom ≫ (f ⊗ₘ u) ≫ X.smul₁ =
        Δ[A] ▷ X.M ≫ (α_ A A X.M).hom ≫ (f ⊗ₘ v) ≫ X.smul₁) : u = v := by
  let := ℍ.hopf₁; let := cA; have := hf
  have hrec (w : A ⊗ X.M ⟶ X.M) :
      Δ[A] ▷ X.M ≫ (α_ A A X.M).hom ≫
          ((f ≫ ℍ.antipode₁) ⊗ₘ (Δ[A] ▷ X.M ≫ (α_ A A X.M).hom ≫ (f ⊗ₘ w) ≫ X.smul₁)) ≫
          X.smul₁ = w := by
    have ha : (α_ A (A ⊗ A) X.M).hom ≫ (A ◁ (α_ A A X.M).hom) ≫ (α_ A A (A ⊗ X.M)).inv =
        ((α_ A A A).inv ▷ X.M) ≫ (α_ (A ⊗ A) A X.M).hom := by monoidal
    have hmon : ((λ_ A).inv ▷ X.M) ≫ (α_ (𝟙_ C) A X.M).hom ≫ (λ_ (A ⊗ X.M)).hom =
        𝟙 (A ⊗ X.M) := by monoidal
    have hant : Δ[A] ≫ (A ◁ f) ≫ ((f ≫ ℍ.antipode₁) ▷ ℍ.X) ≫ ℍ.mul₁ = ε[A] ≫ ℍ.one₁ := by
      rw [← Category.assoc (A ◁ f), comp_whiskerRight, ← tensorHom_def'_assoc, Category.assoc,
        ← IsComonHom.hom_comul_assoc (f := f), HopfObj.antipode_left, ← Category.assoc,
        IsComonHom.hom_counit]
    rw [tensorHom_comp_right, tensorHom_comp_right, tensorHom_comp_right,
      tensorHom_def (f ≫ ℍ.antipode₁) X.smul₁]; simp only [Category.assoc]
    rw [X.mul_smul₁_inv, tensorHom_def f w, whiskerLeft_comp]; simp only [Category.assoc]
    slice_lhs 6 7 => rw [whisker_exchange]
    simp only [Category.assoc]; rw [associator_inv_naturality_right_assoc]
    slice_lhs 8 9 => rw [whisker_exchange]
    simp only [Category.assoc]; rw [associator_inv_naturality_left_assoc,
      associator_inv_naturality_middle_assoc, ← associator_naturality_middle_assoc]
    have hco : Δ[A] ▷ X.M ≫ ((A ◁ Δ[A]) ▷ X.M) ≫ ((α_ A A A).inv ▷ X.M) =
        (Δ[A] ≫ (Δ[A] ▷ A)) ▷ X.M := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, ComonObj.comul_assoc_flip]
    have ha_l : (α_ (A ⊗ A) A X.M).hom ≫ ((A ◁ f) ▷ (A ⊗ X.M)) ≫
          (((f ≫ ℍ.antipode₁) ▷ ℍ.X) ▷ (A ⊗ X.M)) ≫ (ℍ.mul₁ ▷ (A ⊗ X.M)) =
        (((A ◁ f ≫ ((f ≫ ℍ.antipode₁) ▷ ℍ.X) ≫ ℍ.mul₁) ▷ A) ▷ X.M) ≫ (α_ ℍ.X A X.M).hom := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, associator_naturality_left]
    have hc : ((Δ[A] ≫ (Δ[A] ▷ A)) ▷ X.M) ≫
          ((((A ◁ f ≫ ((f ≫ ℍ.antipode₁) ▷ ℍ.X) ≫ ℍ.mul₁) ▷ A) ▷ X.M)) =
        ((λ_ A).inv ▷ X.M) ≫ ((ℍ.one₁ ▷ A) ▷ X.M) := by
      rw [← comp_whiskerRight, Category.assoc Δ[A], ← comp_whiskerRight, hant,
        comp_whiskerRight ε[A] ℍ.one₁ A, ComonObj.counit_comul_assoc, comp_whiskerRight]
    slice_lhs 3 5 => rw [ha]
    simp only [Category.assoc]; rw [reassoc_of% hco, reassoc_of% ha_l, reassoc_of% hc,
      associator_naturality_left_assoc, ← whisker_exchange_assoc, X.one_smul₁,
      leftUnitor_naturality, reassoc_of% hmon]
  rw [← hrec u, h, hrec v]

/-- Left `H₂`-module structure `(M, Γ_M)` induced on any left `ℍ`-module `X`. -/
@[instance_reducible] def gammaModObj (X : BraceMod ℍ) :
    let := ℍ.hopf₂.toMonObj; ModObj ℍ.X X.M :=
  let := ℍ.hopf₂.toMonObj
  { smul := X.gamma
    one_smul := by
      simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionObj,
        selfLeftAction_actionUnitIso]
      change (ℍ.one₂ ▷ X.M) ≫ X.gamma = (λ_ X.M).hom
      have hc : ℍ.one₁ ≫ ℍ.comul = (λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁) :=
        let := ℍ.hopf₁.toBimonObj; Bimon.one_comul ℍ.X
      have h1 : ℍ.one₁ ≫ ℍ.antipode₁ = ℍ.one₁ := let := ℍ.hopf₁; HopfObj.one_antipode ℍ.X
      rw [BraceMod.gamma_def, ← ℍ.one₁_eq_one₂, ← comp_whiskerRight_assoc, hc,
        comp_whiskerRight_assoc, ← tensorHom_id (ℍ.one₁ ⊗ₘ ℍ.one₁) X.M,
        associator_naturality_assoc, tensorHom_comp_tensorHom_assoc, h1, ℍ.one₁_eq_one₂,
        tensorHom_id, X.one_smul₂, tensorHom_def', Category.assoc, ← ℍ.one₁_eq_one₂, X.one_smul₁]
      monoidal
    mul_smul := by
      simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
        selfLeftAction_actionObj, selfLeftAction_actionAssocIso]
      let := ℍ.hopf₁.toComonObj; have hm2c : IsComonHom ℍ.mul₂ := ℍ.isComonHom_mul₂
      apply smul₁_cancel_of_isComonHom X inferInstance ℍ.mul₂ hm2c
      have hL : Δ[ℍ.X ⊗ ℍ.X] ▷ X.M ≫ (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) X.M).hom ≫
            (ℍ.mul₂ ⊗ₘ ((ℍ.mul₂ ▷ X.M) ≫ X.gamma)) ≫ X.smul₁ = (ℍ.mul₂ ▷ X.M) ≫ X.smul₂ := by
        rw [tensorHom_def, whiskerLeft_comp]; simp only [Category.assoc]
        rw [← associator_naturality_left_assoc, ← associator_naturality_middle_assoc]
        slice_lhs 2 3 => rw [← comp_whiskerRight, ← tensorHom_def]
        simp only [Category.assoc]; rw [← comp_whiskerRight_assoc, ← hm2c.hom_comul,
          comp_whiskerRight_assoc, ← X.smul₂_eq_gamma]
      have hR : Δ[ℍ.X ⊗ ℍ.X] ▷ X.M ≫ (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) X.M).hom ≫
            (ℍ.mul₂ ⊗ₘ ((α_ ℍ.X ℍ.X X.M).hom ≫ (ℍ.X ◁ X.gamma) ≫ X.gamma)) ≫ X.smul₁ =
          (ℍ.mul₂ ▷ X.M) ≫ X.smul₂ := by
        have hnat : tensorμ ℍ.X ℍ.X ℍ.X (ℍ.X ⊗ X.M) ≫ ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.X ◁ X.gamma)) =
            ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.X ◁ X.gamma)) ≫ tensorμ ℍ.X ℍ.X ℍ.X X.M := by
          simpa [id_tensorHom, whiskerLeft_id] using
            (tensorμ_natural_right ℍ.X ℍ.X (𝟙 ℍ.X) X.gamma).symm
        let k : ℍ.X ⊗ X.M ⟶ ℍ.X ⊗ X.M := ℍ.comul ▷ X.M ≫ (α_ ℍ.X ℍ.X X.M).hom ≫ (ℍ.X ◁ X.gamma)
        rw [Comon.tensorObj_comul, comp_whiskerRight, Category.assoc, tensorHom_comp_right,
          tensorHom_comp_right]
        slice_lhs 1 4 => exact comul_tensor_assoc_bridge_mod ℍ X.M
        simp only [Category.assoc]; slice_lhs 4 5 => rw [hnat]
        simp only [Category.assoc]
        slice_lhs 3 4 => (rw [← whiskerLeft_comp, Category.assoc]; change (ℍ.X ⊗ ℍ.X) ◁ k)
        slice_lhs 2 3 => rw [← whisker_exchange ℍ.comul k]
        simp only [Category.assoc]
        have hk : k ≫ X.smul₁ = X.smul₂ := by simp only [k, Category.assoc, ← X.smul₂_eq_gamma]
        rw [← X.mod_compat_eq, ← Category.assoc (ℍ.X ◁ k), ← whiskerLeft_comp, hk, ← X.mul_smul₂]
      exact hL.trans hR.symm }

/-- Action formula for `BraceMod.gammaModObj`. -/
lemma gammaModObj_smul (X : BraceMod ℍ) :
    let := ℍ.hopf₂.toMonObj; @ModObj.smul C _ _ C _ _ ℍ.X _ X.M X.gammaModObj = X.gamma := rfl

end BraceMod

end ModuleIdentities

section ZhuCondition

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

namespace BraceMod

variable {ℍ : HopfBrace C}

/-- Zhu's additional compatibility condition for a left `ℍ`-module `X`. -/
def IsZhuModule (X : BraceMod ℍ) : Prop :=
  ℍ.comul ▷ X.M ≫ (α_ ℍ.X ℍ.X X.M).hom ≫ (ℍ.X ◁ (β_ ℍ.X X.M).hom) ≫
      (α_ ℍ.X X.M ℍ.X).inv ≫ (X.smul₂ ▷ ℍ.X) =
    ℍ.comul ▷ X.M ≫ (α_ ℍ.X ℍ.X X.M).hom ≫ (ℍ.comul ⊗ₘ X.gamma) ≫
      (α_ ℍ.X ℍ.X X.M).hom ≫ (ℍ.X ◁ (β_ ℍ.X X.M).hom) ≫ (α_ ℍ.X X.M ℍ.X).inv ≫ (X.smul₁ ▷ ℍ.X)

private lemma zhu_coassoc_aux (ℍ : HopfBrace C) (M : C) :
    ℍ.comul ▷ M ≫ ((ℍ.comul ▷ ℍ.X) ▷ M) =
      ((ℍ.comul ≫ (ℍ.X ◁ ℍ.comul)) ▷ M) ≫ ((α_ ℍ.X ℍ.X ℍ.X).inv ▷ M) := by
  let := ℍ.hopf₁.toComonObj
  rw [← comp_whiskerRight, ← comp_whiskerRight, ComonObj.comul_assoc]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, comp_whiskerRight]

private lemma zhu_lhs_rewrite (X : BraceMod ℍ) :
    ℍ.comul ▷ X.M ≫ (α_ ℍ.X ℍ.X X.M).hom ≫ (ℍ.X ◁ (β_ ℍ.X X.M).hom) ≫
        (α_ ℍ.X X.M ℍ.X).inv ≫ (X.smul₂ ▷ ℍ.X) =
      ((ℍ.comul ≫ (ℍ.X ◁ ℍ.comul)) ▷ X.M) ≫ (α_ ℍ.X (ℍ.X ⊗ ℍ.X) X.M).hom ≫
        (ℍ.X ◁ (α_ ℍ.X ℍ.X X.M).hom) ≫ (ℍ.X ◁ (ℍ.X ◁ (β_ ℍ.X X.M).hom)) ≫
        (ℍ.X ◁ (α_ ℍ.X X.M ℍ.X).inv) ≫ (α_ ℍ.X (ℍ.X ⊗ X.M) ℍ.X).inv ≫
        ((ℍ.X ◁ X.gamma) ▷ ℍ.X) ≫ (X.smul₁ ▷ ℍ.X) := by
  have hm1 : ((ℍ.X ⊗ ℍ.X) ◁ (β_ ℍ.X X.M).hom) = (α_ ℍ.X ℍ.X (ℍ.X ⊗ X.M)).hom ≫
      (ℍ.X ◁ (ℍ.X ◁ (β_ ℍ.X X.M).hom)) ≫ (α_ ℍ.X ℍ.X (X.M ⊗ ℍ.X)).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, associator_naturality_right]
  have hm : ((α_ ℍ.X ℍ.X ℍ.X).inv ▷ X.M) ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X X.M).hom ≫
        ((ℍ.X ⊗ ℍ.X) ◁ (β_ ℍ.X X.M).hom) ≫ (α_ (ℍ.X ⊗ ℍ.X) X.M ℍ.X).inv ≫
        ((α_ ℍ.X ℍ.X X.M).hom ▷ ℍ.X) =
      (α_ ℍ.X (ℍ.X ⊗ ℍ.X) X.M).hom ≫ (ℍ.X ◁ (α_ ℍ.X ℍ.X X.M).hom) ≫
        (ℍ.X ◁ (ℍ.X ◁ (β_ ℍ.X X.M).hom)) ≫ (ℍ.X ◁ (α_ ℍ.X X.M ℍ.X).inv) ≫
        (α_ ℍ.X (ℍ.X ⊗ X.M) ℍ.X).inv := by
    rw [hm1]; simp only [Category.assoc]
    calc _ = 𝟙 _ ⊗≫ (ℍ.X ◁ (ℍ.X ◁ (β_ ℍ.X X.M).hom)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by monoidal
  rw [X.smul₂_eq_gamma, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight]
  slice_lhs 4 5 => rw [← associator_inv_naturality_left]
  slice_lhs 3 4 => rw [whisker_exchange]
  slice_lhs 2 3 => rw [← associator_naturality_left]
  simp only [Category.assoc]; rw [← Category.assoc (ℍ.comul ▷ X.M), zhu_coassoc_aux]
  simp only [Category.assoc]; slice_lhs 2 6 => rw [hm]
  simp only [Category.assoc]

private lemma zhu_rhs_rewrite (X : BraceMod ℍ) :
    ℍ.comul ▷ X.M ≫ (α_ ℍ.X ℍ.X X.M).hom ≫ (ℍ.comul ⊗ₘ X.gamma) ≫
        (α_ ℍ.X ℍ.X X.M).hom ≫ (ℍ.X ◁ (β_ ℍ.X X.M).hom) ≫ (α_ ℍ.X X.M ℍ.X).inv ≫ (X.smul₁ ▷ ℍ.X) =
      ((ℍ.comul ≫ (ℍ.X ◁ (ℍ.comul ≫ (β_ ℍ.X ℍ.X).hom))) ▷ X.M) ≫
        (α_ ℍ.X (ℍ.X ⊗ ℍ.X) X.M).hom ≫ (ℍ.X ◁ (α_ ℍ.X ℍ.X X.M).hom) ≫
        (ℍ.X ◁ (ℍ.X ◁ (β_ ℍ.X X.M).hom)) ≫ (ℍ.X ◁ (α_ ℍ.X X.M ℍ.X).inv) ≫
        (α_ ℍ.X (ℍ.X ⊗ X.M) ℍ.X).inv ≫ ((ℍ.X ◁ X.gamma) ▷ ℍ.X) ≫ (X.smul₁ ▷ ℍ.X) := by
  have ha1 : ((α_ ℍ.X ℍ.X ℍ.X).inv ▷ X.M) ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X X.M).hom =
      (α_ ℍ.X (ℍ.X ⊗ ℍ.X) X.M).hom ≫ (ℍ.X ◁ (α_ ℍ.X ℍ.X X.M).hom) ≫
        (α_ ℍ.X ℍ.X (ℍ.X ⊗ X.M)).inv := by monoidal
  have ha : ((α_ ℍ.X ℍ.X ℍ.X).inv ▷ X.M) ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X X.M).hom ≫
        ((ℍ.X ⊗ ℍ.X) ◁ X.gamma) ≫ (α_ ℍ.X ℍ.X X.M).hom =
      (α_ ℍ.X (ℍ.X ⊗ ℍ.X) X.M).hom ≫ (ℍ.X ◁ (α_ ℍ.X ℍ.X X.M).hom) ≫
        (ℍ.X ◁ (ℍ.X ◁ X.gamma)) := by
    rw [reassoc_of% ha1]; slice_lhs 3 5 => rw [associator_naturality_right, Iso.inv_hom_id_assoc]
  have hb : (ℍ.X ◁ (ℍ.X ◁ X.gamma)) ≫ (ℍ.X ◁ (β_ ℍ.X X.M).hom) ≫ (α_ ℍ.X X.M ℍ.X).inv =
      (ℍ.X ◁ (β_ ℍ.X (ℍ.X ⊗ X.M)).hom) ≫ (α_ ℍ.X (ℍ.X ⊗ X.M) ℍ.X).inv ≫
        ((ℍ.X ◁ X.gamma) ▷ ℍ.X) := by
    rw [← whiskerLeft_comp_assoc, braiding_naturality_right, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_middle]
  have hhex : (α_ ℍ.X (ℍ.X ⊗ ℍ.X) X.M).hom ≫ (ℍ.X ◁ (α_ ℍ.X ℍ.X X.M).hom) ≫
        (ℍ.X ◁ (β_ ℍ.X (ℍ.X ⊗ X.M)).hom) =
      ((ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ▷ X.M) ≫ (α_ ℍ.X (ℍ.X ⊗ ℍ.X) X.M).hom ≫
        (ℍ.X ◁ (α_ ℍ.X ℍ.X X.M).hom) ≫ (ℍ.X ◁ (ℍ.X ◁ (β_ ℍ.X X.M).hom)) ≫
        (ℍ.X ◁ (α_ ℍ.X X.M ℍ.X).inv) := by
    rw [braiding_tensor_right_hom]; simp only [whiskerLeft_comp]
    rw [← whiskerLeft_comp_assoc ℍ.X (α_ ℍ.X ℍ.X X.M).hom (α_ ℍ.X ℍ.X X.M).inv,
      Iso.hom_inv_id, whiskerLeft_id, Category.id_comp, ← associator_naturality_middle_assoc]
  rw [tensorHom_def]; simp only [Category.assoc]
  slice_lhs 2 3 => rw [← associator_naturality_left]
  simp only [Category.assoc]; rw [← Category.assoc (ℍ.comul ▷ X.M), zhu_coassoc_aux]
  simp only [Category.assoc]; slice_lhs 2 5 => rw [ha]
  slice_lhs 4 6 => rw [hb]
  slice_lhs 2 4 => rw [hhex]
  simp only [← comp_whiskerRight_assoc, whiskerLeft_comp, Category.assoc]

/-- Every left `ℍ`-module satisfies Zhu's condition when `ℍ` is cocommutative. -/
theorem isZhuModule_of_isCocomm (hc : ℍ.IsCocomm) (X : BraceMod ℍ) : X.IsZhuModule := by
  dsimp only [IsZhuModule]; rw [zhu_lhs_rewrite, zhu_rhs_rewrite, (ℍ.isCocomm_iff).1 hc]

private lemma zhu_self_factor (ℍ : HopfBrace C) (g : ℍ.X ⟶ ℍ.X ⊗ ℍ.X) :
    ((ℍ.comul ≫ (ℍ.X ◁ g)) ▷ ℍ.X) ≫ (α_ ℍ.X (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫
        (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).hom) ≫ (ℍ.X ◁ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom)) ≫
        (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).inv) ≫ (α_ ℍ.X (ℍ.X ⊗ ℍ.X) ℍ.X).inv ≫
        ((ℍ.X ◁ ℍ.gamma) ▷ ℍ.X) ≫ (ℍ.mul₁ ▷ ℍ.X) =
      ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (g ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
          (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.gamma ▷ ℍ.X))) ≫
        (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.mul₁ ▷ ℍ.X) := by
  rw [comp_whiskerRight_assoc]; slice_lhs 2 3 => rw [associator_naturality_middle]
  simp only [whiskerLeft_comp, Category.assoc]
  slice_lhs 7 8 => rw [← associator_inv_naturality_middle]
  simp only [Category.assoc]

private lemma zhu_self_cancel (ℍ : HopfBrace C) {L R : ℍ.X ⊗ ℍ.X ⟶ ℍ.X ⊗ ℍ.X}
    (h : ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ L) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv ≫
          (ℍ.mul₁ ▷ ℍ.X) =
        ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ R) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv ≫
          (ℍ.mul₁ ▷ ℍ.X)) : L = R := by
  let := ℍ.hopf₁
  let Φ (K : ℍ.X ⊗ ℍ.X ⟶ ℍ.X ⊗ ℍ.X) : ℍ.X ⊗ ℍ.X ⟶ ℍ.X ⊗ ℍ.X :=
    ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ K) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.mul₁ ▷ ℍ.X)
  have hrec (K : ℍ.X ⊗ ℍ.X ⟶ ℍ.X ⊗ ℍ.X) :
      ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.antipode₁ ⊗ₘ Φ K) ≫
          (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.mul₁ ▷ ℍ.X) = K := by
    have ha2 : (α_ ℍ.X (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫ (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).hom) =
        ((α_ ℍ.X ℍ.X ℍ.X).inv ▷ ℍ.X) ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X).hom ≫
          (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).hom := by monoidal
    have hb4 : (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).inv) ≫ (α_ ℍ.X (ℍ.X ⊗ ℍ.X) ℍ.X).inv ≫
          ((α_ ℍ.X ℍ.X ℍ.X).inv ▷ ℍ.X) =
        (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).inv ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X).inv := by monoidal
    have hm : (ℍ.X ◁ ℍ.mul₁) ≫ ℍ.mul₁ = (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.mul₁ ▷ ℍ.X) ≫ ℍ.mul₁ := by
      rw [Iso.eq_inv_comp, ℍ.hopf₁.mul_assoc]
    have hback : (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).inv) ≫ (ℍ.X ◁ (ℍ.mul₁ ▷ ℍ.X)) ≫
          (ℍ.antipode₁ ▷ (ℍ.X ⊗ ℍ.X)) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.mul₁ ▷ ℍ.X) =
        (ℍ.antipode₁ ▷ (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X))) ≫ (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).inv ≫
          (α_ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X).inv ≫ ((ℍ.mul₁ ▷ ℍ.X) ▷ ℍ.X) ≫ (ℍ.mul₁ ▷ ℍ.X) := by
      slice_lhs 2 3 => rw [whisker_exchange]
      slice_lhs 1 2 => rw [whisker_exchange]
      simp only [Category.assoc]; slice_lhs 3 5 => rw [associator_inv_naturality_middle_assoc]
      slice_lhs 4 5 => rw [← comp_whiskerRight, hm, comp_whiskerRight, comp_whiskerRight]
      slice_lhs 2 4 => rw [hb4]
      simp only [Category.assoc]
    have hk_pass : (α_ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X).hom ≫ (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).hom ≫
          (ℍ.X ◁ (ℍ.X ◁ K)) ≫ (ℍ.antipode₁ ▷ (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X))) ≫
          (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).inv ≫ (α_ (ℍ.X ⊗ ℍ.X) ℍ.X ℍ.X).inv ≫
          ((ℍ.mul₁ ▷ ℍ.X) ▷ ℍ.X) =
        (((ℍ.antipode₁ ▷ ℍ.X) ▷ ℍ.X) ▷ ℍ.X) ≫ ((ℍ.mul₁ ▷ ℍ.X) ▷ ℍ.X) ≫
          (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ K) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv := by
      slice_lhs 3 4 => rw [whisker_exchange]
      slice_lhs 2 3 => rw [← associator_naturality_left]
      slice_lhs 1 2 => rw [← associator_naturality_left]
      simp only [Category.assoc]; congr 1
      rw [associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc,
        ← associator_inv_naturality_left, whisker_exchange_assoc,
        ← associator_naturality_left_assoc]
    have hin : (ℍ.comul ≫ (ℍ.comul ▷ ℍ.X)) ≫ ((ℍ.antipode₁ ▷ ℍ.X) ▷ ℍ.X) ≫ (ℍ.mul₁ ▷ ℍ.X) =
        (λ_ ℍ.X).inv ≫ (ℍ.one₁ ▷ ℍ.X) := by
      rw [Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, HopfObj.antipode_left,
        comp_whiskerRight, ComonObj.counit_comul_assoc]
    have hm1 : (λ_ ℍ.X).inv ▷ ℍ.X ≫ (α_ (𝟙_ C) ℍ.X ℍ.X).hom = (λ_ (ℍ.X ⊗ ℍ.X)).inv := by monoidal
    have hm2 : (α_ (𝟙_ C) ℍ.X ℍ.X).inv ≫ (λ_ ℍ.X).hom ▷ ℍ.X = (λ_ (ℍ.X ⊗ ℍ.X)).hom := by monoidal
    rw [tensorHom_def']; simp only [Φ, whiskerLeft_comp, Category.assoc]
    slice_lhs 2 3 => rw [← associator_naturality_middle]
    slice_lhs 3 4 => rw [ha2]
    slice_lhs 1 3 => rw [← comp_whiskerRight, ← comp_whiskerRight, ← ComonObj.comul_assoc_flip]
    slice_lhs 5 9 => rw [hback]
    slice_lhs 2 8 => rw [hk_pass]
    slice_lhs 1 3 =>
      tactic => simpa only [comp_whiskerRight, Category.assoc] using congrArg (· ▷ ℍ.X) hin
    simp only [Category.assoc]; rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, ℍ.hopf₁.one_mul,
      ← Category.assoc ((λ_ ℍ.X).inv ▷ ℍ.X), hm1, hm2, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]
  have hΦ : Φ L = Φ R := h; rw [← hrec L, hΦ, hrec R]

/-- Characterization of Zhu's module condition on the self module `(ℍ.X, μ₁, μ₂)`. -/
theorem self_isZhuModule_iff (ℍ : HopfBrace C) :
    (BraceMod.self ℍ).IsZhuModule ↔
      ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
          (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.gamma ▷ ℍ.X) =
        (ℍ.comul ≫ (β_ ℍ.X ℍ.X).hom) ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
          (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.gamma ▷ ℍ.X) := by
  dsimp only [IsZhuModule]; rw [zhu_lhs_rewrite (BraceMod.self ℍ), zhu_rhs_rewrite _]
  simp only [self_M, self_smul₁, self_gamma]
  rw [zhu_self_factor ℍ ℍ.comul, zhu_self_factor ℍ (ℍ.comul ≫ (β_ ℍ.X ℍ.X).hom)]
  exact ⟨zhu_self_cancel ℍ, fun h ↦ by rw [h]⟩

end BraceMod

end ZhuCondition

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]

@[instance_reducible] private def prodBraidedCategory : BraidedCategory (C × C) where
  braiding X Y :=
    { hom := ((β_ X.1 Y.1).hom, (β_ X.2 Y.2).hom), inv := ((β_ X.1 Y.1).inv, (β_ X.2 Y.2).inv)
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext <;> simp }
  braiding_naturality_right _ {_ _} _ := by
    ext <;> exact BraidedCategory.braiding_naturality_right _ _
  braiding_naturality_left _ _ := by ext <;> exact BraidedCategory.braiding_naturality_left _ _
  hexagon_forward _ _ _ := by ext <;> exact BraidedCategory.hexagon_forward _ _ _
  hexagon_reverse _ _ _ := by ext <;> exact BraidedCategory.hexagon_reverse _ _ _

@[instance_reducible] private def symmTensorLaxBraided :
    let := prodBraidedCategory (C := C); (tensor C).LaxBraided :=
  let := prodBraidedCategory (C := C)
  { braided := fun X Y ↦ by
      simp only [tensor_obj, prodMonoidal_tensorObj, tensor_μ]
      change tensorμ X.1 X.2 Y.1 Y.2 ≫ ((β_ X.1 Y.1).hom ⊗ₘ (β_ X.2 Y.2).hom) =
        (β_ (X.1 ⊗ X.2) (Y.1 ⊗ Y.2)).hom ≫ tensorμ Y.1 Y.2 X.1 X.2
      have hinv : tensorμ Y.1 X.1 Y.2 X.2 = tensorδ Y.1 Y.2 X.1 X.2 := by
        dsimp only [tensorμ, tensorδ]; rw [SymmetricCategory.braiding_swap_eq_inv_braiding]
      have h1 : tensorδ X.1 X.2 Y.1 Y.2 ≫ (β_ (X.1 ⊗ X.2) (Y.1 ⊗ Y.2)).hom =
          ((β_ X.1 Y.1).hom ⊗ₘ (β_ X.2 Y.2).hom) ≫ tensorδ Y.1 Y.2 X.1 X.2 := by
        have h0 := tensorμInv_comp_braiding Y.1 X.1 Y.2 X.2; rwa [hinv] at h0
      have h2 := congrArg (fun f ↦ tensorμ X.1 X.2 Y.1 Y.2 ≫ f ≫ tensorμ Y.1 Y.2 X.1 X.2) h1
      simpa only [Category.assoc, tensorμ_tensorδ_assoc, Category.id_comp, tensorδ_tensorμ,
        Category.comp_id] using h2.symm }

namespace BraceMod

variable {ℍ : HopfBrace C}

private lemma tensor_gamma_aux (hc : ℍ.IsCocomm) (X Y : BraceMod ℍ) :
    let m₁ := @tensorModObj C _ _ _ ℍ.X X.M Y.M ℍ.hopf₁.toBimonObj X.mod₁ Y.mod₁
    let m₂ := @tensorModObj C _ _ _ ℍ.X X.M Y.M ℍ.hopf₂.toBimonObj X.mod₂ Y.mod₂
    ℍ.comul ▷ (X.M ⊗ Y.M) ≫ (α_ ℍ.X ℍ.X (X.M ⊗ Y.M)).hom ≫
        (ℍ.antipode₁ ⊗ₘ m₂.smul) ≫ m₁.smul =
      ℍ.comul ▷ (X.M ⊗ Y.M) ≫ tensorμ ℍ.X ℍ.X X.M Y.M ≫ (X.gamma ⊗ₘ Y.gamma) := by
  let := ℍ.hopf₁; have : IsCommComonObj ℍ.X := hc
  have hs : IsComonHom ℍ.antipode₁ := antipode_isComonHom_of_isCommComonObj ℍ.X
  have hδ : IsComonHom ℍ.comul := comul_isComonHom_of_isCommComonObj ℍ.X
  have hcc : ℍ.comul ≫ (ℍ.comul ⊗ₘ ℍ.comul) =
      (ℍ.comul ≫ (ℍ.comul ⊗ₘ ℍ.comul)) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X := by
    simpa only [Comon.tensorObj_comul, Category.assoc] using hδ.hom_comul.symm
  dsimp only; rw [tensorModObj_smul, tensorModObj_smul, ℍ.comul₂_eq]
  change ℍ.comul ▷ (X.M ⊗ Y.M) ≫ (α_ ℍ.X ℍ.X (X.M ⊗ Y.M)).hom ≫ (ℍ.antipode₁ ⊗ₘ
      (ℍ.comul ▷ (X.M ⊗ Y.M) ≫ tensorμ ℍ.X ℍ.X X.M Y.M ≫ (X.smul₂ ⊗ₘ Y.smul₂))) ≫
      ℍ.comul ▷ (X.M ⊗ Y.M) ≫ tensorμ ℍ.X ℍ.X X.M Y.M ≫ (X.smul₁ ⊗ₘ Y.smul₁) =
    ℍ.comul ▷ (X.M ⊗ Y.M) ≫ tensorμ ℍ.X ℍ.X X.M Y.M ≫ (X.gamma ⊗ₘ Y.gamma)
  have hL_split : (ℍ.antipode₁ ⊗ₘ (ℍ.comul ▷ (X.M ⊗ Y.M) ≫ tensorμ ℍ.X ℍ.X X.M Y.M ≫
          (X.smul₂ ⊗ₘ Y.smul₂))) ≫ ℍ.comul ▷ (X.M ⊗ Y.M) ≫ tensorμ ℍ.X ℍ.X X.M Y.M ≫
        (X.smul₁ ⊗ₘ Y.smul₁) =
      (ℍ.X ◁ (ℍ.comul ▷ (X.M ⊗ Y.M))) ≫ (ℍ.X ◁ tensorμ ℍ.X ℍ.X X.M Y.M) ≫
        ℍ.comul ▷ ((ℍ.X ⊗ X.M) ⊗ (ℍ.X ⊗ Y.M)) ≫ tensorμ ℍ.X ℍ.X (ℍ.X ⊗ X.M) (ℍ.X ⊗ Y.M) ≫
        (((ℍ.antipode₁ ⊗ₘ X.smul₂) ≫ X.smul₁) ⊗ₘ ((ℍ.antipode₁ ⊗ₘ Y.smul₂) ≫ Y.smul₁)) := by
    rw [tensorHom_comp_right, tensorHom_comp_right,
      tensorHom_def' ℍ.antipode₁ (X.smul₂ ⊗ₘ Y.smul₂)]; simp only [Category.assoc]
    slice_lhs 3 5 => rw [← comp_whiskerRight, hs.hom_comul, comp_whiskerRight,
      whisker_exchange_assoc, ← tensorHom_def']
    simp only [Category.assoc]; rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom]
  have hL_front : ℍ.comul ▷ (X.M ⊗ Y.M) ≫ (α_ ℍ.X ℍ.X (X.M ⊗ Y.M)).hom ≫
        (ℍ.X ◁ (ℍ.comul ▷ (X.M ⊗ Y.M))) ≫ (ℍ.X ◁ tensorμ ℍ.X ℍ.X X.M Y.M) ≫
        ℍ.comul ▷ ((ℍ.X ⊗ X.M) ⊗ (ℍ.X ⊗ Y.M)) =
      ((ℍ.comul ≫ (ℍ.comul ⊗ₘ ℍ.comul)) ▷ (X.M ⊗ Y.M)) ≫
        (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) (X.M ⊗ Y.M)).hom ≫
        ((ℍ.X ⊗ ℍ.X) ◁ tensorμ ℍ.X ℍ.X X.M Y.M) := by
    slice_lhs 4 5 => rw [whisker_exchange]
    slice_lhs 2 3 => rw [← associator_naturality_middle]
    slice_lhs 3 4 => rw [← associator_naturality_left]
    simp only [Category.assoc]; rw [← Category.assoc (ℍ.comul ▷ _), ← comp_whiskerRight,
      ← Category.assoc _ ((ℍ.comul ▷ _) ▷ _), ← comp_whiskerRight, Category.assoc ℍ.comul,
      ← tensorHom_def']
  have hR_tail : tensorμ ℍ.X ℍ.X X.M Y.M ≫ (X.gamma ⊗ₘ Y.gamma) =
      ((ℍ.comul ⊗ₘ ℍ.comul) ▷ (X.M ⊗ Y.M)) ≫ tensorμ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) X.M Y.M ≫
        ((α_ ℍ.X ℍ.X X.M).hom ⊗ₘ (α_ ℍ.X ℍ.X Y.M).hom) ≫
        (((ℍ.antipode₁ ⊗ₘ X.smul₂) ≫ X.smul₁) ⊗ₘ ((ℍ.antipode₁ ⊗ₘ Y.smul₂) ≫ Y.smul₁)) := by
    dsimp only [BraceMod.gamma]
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, ← tensorμ_natural_left_assoc]
  rw [hL_split]; slice_lhs 1 5 => rw [hL_front]
  simp only [Category.assoc]; rw [hR_tail, ← Category.assoc (ℍ.comul ▷ _), ← comp_whiskerRight]
  slice_rhs 1 3 => rw [hcc, comp_whiskerRight, Category.assoc, tensor_associativity]
  simp only [Category.assoc]

private lemma tensor_mod_compat_aux (hc : ℍ.IsCocomm) (X Y : BraceMod ℍ) :
    let m₁ := @tensorModObj C _ _ _ ℍ.X X.M Y.M ℍ.hopf₁.toBimonObj X.mod₁ Y.mod₁
    let m₂ := @tensorModObj C _ _ _ ℍ.X X.M Y.M ℍ.hopf₂.toBimonObj X.mod₂ Y.mod₂
    (ℍ.X ◁ m₁.smul) ≫ m₂.smul =
      ℍ.comul ▷ (ℍ.X ⊗ (X.M ⊗ Y.M)) ≫ tensorμ ℍ.X ℍ.X ℍ.X (X.M ⊗ Y.M) ≫
        (ℍ.mul₂ ⊗ₘ (ℍ.comul ▷ (X.M ⊗ Y.M) ≫ (α_ ℍ.X ℍ.X (X.M ⊗ Y.M)).hom ≫
          (ℍ.antipode₁ ⊗ₘ m₂.smul) ≫ m₁.smul)) ≫ m₁.smul := by
  let := ℍ.hopf₁.toComonObj; have : IsCommComonObj ℍ.X := hc
  have hδ : IsComonHom ℍ.comul := comul_isComonHom_of_isCommComonObj ℍ.X
  have hm2 : IsComonHom ℍ.mul₂ := ℍ.isComonHom_mul₂
  let := prodBraidedCategory (C := C); let := symmTensorLaxBraided (C := C)
  have hmid := tensorμ_comp_μ_tensorHom_μ_comp_μ (tensor C)
    (ℍ.X, ℍ.X) (ℍ.X, ℍ.X) (ℍ.X, ℍ.X) (X.M, Y.M)
  simp only [tensor_obj, prodMonoidal_tensorObj, tensor_μ] at hmid
  change tensorμ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) (X.M ⊗ Y.M) ≫
      (tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ⊗ₘ tensorμ ℍ.X ℍ.X X.M Y.M) ≫
      tensorμ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ X.M) (ℍ.X ⊗ Y.M) =
    (tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ⊗ₘ tensorμ ℍ.X ℍ.X X.M Y.M) ≫
      tensorμ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ X.M) (ℍ.X ⊗ Y.M) ≫
      (tensorμ ℍ.X ℍ.X ℍ.X X.M ⊗ₘ tensorμ ℍ.X ℍ.X ℍ.X Y.M) at hmid
  have hgam := tensor_gamma_aux hc X Y
  dsimp only at hgam ⊢; rw [hgam, tensorModObj_smul, tensorModObj_smul, ℍ.comul₂_eq]
  change (ℍ.X ◁ (ℍ.comul ▷ (X.M ⊗ Y.M) ≫ tensorμ ℍ.X ℍ.X X.M Y.M ≫ (X.smul₁ ⊗ₘ Y.smul₁))) ≫
        ℍ.comul ▷ (X.M ⊗ Y.M) ≫ tensorμ ℍ.X ℍ.X X.M Y.M ≫ (X.smul₂ ⊗ₘ Y.smul₂) =
      ℍ.comul ▷ (ℍ.X ⊗ (X.M ⊗ Y.M)) ≫ tensorμ ℍ.X ℍ.X ℍ.X (X.M ⊗ Y.M) ≫
        (ℍ.mul₂ ⊗ₘ (ℍ.comul ▷ (X.M ⊗ Y.M) ≫ tensorμ ℍ.X ℍ.X X.M Y.M ≫ (X.gamma ⊗ₘ Y.gamma))) ≫
        ℍ.comul ▷ (X.M ⊗ Y.M) ≫ tensorμ ℍ.X ℍ.X X.M Y.M ≫ (X.smul₁ ⊗ₘ Y.smul₁)
  have hcc : ℍ.comul ≫ (ℍ.comul ⊗ₘ ℍ.comul) =
      (ℍ.comul ≫ (ℍ.comul ⊗ₘ ℍ.comul)) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X := by
    simpa only [Comon.tensorObj_comul, Category.assoc] using hδ.hom_comul.symm
  have hL : (ℍ.X ◁ (ℍ.comul ▷ (X.M ⊗ Y.M) ≫ tensorμ ℍ.X ℍ.X X.M Y.M ≫ (X.smul₁ ⊗ₘ Y.smul₁))) ≫
        ℍ.comul ▷ (X.M ⊗ Y.M) ≫ tensorμ ℍ.X ℍ.X X.M Y.M ≫ (X.smul₂ ⊗ₘ Y.smul₂) =
      ((ℍ.comul ≫ (ℍ.comul ⊗ₘ ℍ.comul)) ⊗ₘ (ℍ.comul ▷ (X.M ⊗ Y.M))) ≫
        (tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ⊗ₘ tensorμ ℍ.X ℍ.X X.M Y.M) ≫
        tensorμ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ X.M) (ℍ.X ⊗ Y.M) ≫
        (tensorμ ℍ.X ℍ.X ℍ.X X.M ⊗ₘ tensorμ ℍ.X ℍ.X ℍ.X Y.M) ≫
        (((ℍ.mul₂ ⊗ₘ X.gamma) ≫ X.smul₁) ⊗ₘ ((ℍ.mul₂ ⊗ₘ Y.gamma) ≫ Y.smul₁)) := by
    simp only [whiskerLeft_comp, Category.assoc]
    slice_lhs 1 4 => rw [whisker_exchange ℍ.comul (X.smul₁ ⊗ₘ Y.smul₁),
      whisker_exchange_assoc ℍ.comul (tensorμ ℍ.X ℍ.X X.M Y.M), ← tensorHom_def'_assoc]
    simp only [Category.assoc]; slice_lhs 3 4 => rw [tensorμ_natural_right]
    simp only [Category.assoc]; rw [tensorHom_comp_tensorHom, X.mod_compat_eq, Y.mod_compat_eq,
      ← tensorHom_comp_tensorHom (ℍ.comul ▷ _) (ℍ.comul ▷ _),
      ← tensorHom_comp_tensorHom (tensorμ _ _ _ _) (tensorμ _ _ _ _),
      ← tensorμ_natural_left_assoc ℍ.comul ℍ.comul (ℍ.X ⊗ X.M) (ℍ.X ⊗ Y.M)]
    slice_lhs 1 3 => rw [whisker_exchange (ℍ.comul ⊗ₘ ℍ.comul),
      ← tensorHom_id (ℍ.comul ⊗ₘ ℍ.comul), ← Category.assoc (ℍ.comul ⊗ₘ _),
      tensorHom_comp_tensorHom, Category.comp_id, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, hcc, ← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
  have hR : ℍ.comul ▷ (ℍ.X ⊗ (X.M ⊗ Y.M)) ≫ tensorμ ℍ.X ℍ.X ℍ.X (X.M ⊗ Y.M) ≫
        (ℍ.mul₂ ⊗ₘ (ℍ.comul ▷ (X.M ⊗ Y.M) ≫ tensorμ ℍ.X ℍ.X X.M Y.M ≫ (X.gamma ⊗ₘ Y.gamma))) ≫
        ℍ.comul ▷ (X.M ⊗ Y.M) ≫ tensorμ ℍ.X ℍ.X X.M Y.M ≫ (X.smul₁ ⊗ₘ Y.smul₁) =
      ((ℍ.comul ≫ (ℍ.comul ⊗ₘ ℍ.comul)) ⊗ₘ (ℍ.comul ▷ (X.M ⊗ Y.M))) ≫
        tensorμ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) (X.M ⊗ Y.M) ≫
        (tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ⊗ₘ tensorμ ℍ.X ℍ.X X.M Y.M) ≫
        tensorμ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ X.M) (ℍ.X ⊗ Y.M) ≫
        (((ℍ.mul₂ ⊗ₘ X.gamma) ≫ X.smul₁) ⊗ₘ ((ℍ.mul₂ ⊗ₘ Y.gamma) ≫ Y.smul₁)) := by
    have hn := (tensorμ_natural ℍ.comul ℍ.comul ℍ.comul (𝟙 (X.M ⊗ Y.M))).symm
    rw [tensorHom_id] at hn; rw [tensorHom_comp_right, tensorHom_comp_right]
    simp only [Category.assoc]
    slice_lhs 5 6 => rw [tensorHom_def ℍ.mul₂ (X.gamma ⊗ₘ Y.gamma), Category.assoc,
      whisker_exchange, ← comp_whiskerRight_assoc, hm2.hom_comul, Comon.tensorObj_comul,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc, ← tensorHom_def]
    simp only [Category.assoc]
    slice_lhs 2 5 => rw [whisker_exchange (ℍ.comul ⊗ₘ ℍ.comul),
      whisker_exchange_assoc (ℍ.comul ⊗ₘ ℍ.comul), ← tensorHom_def_assoc,
      ← Category.assoc (tensorμ _ _ _ _), hn, Category.assoc]
    simp only [Category.assoc]; slice_lhs 4 5 => rw [← tensorHom_def']
    simp only [Category.assoc]; rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom,
      ← Category.assoc (ℍ.comul ▷ _), ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [hL, hR, reassoc_of% hmid]

/-- Tensor product of two left `ℍ`-modules when `C` is symmetric and `ℍ` is cocommutative. -/
def tensorObj (hc : ℍ.IsCocomm) (X Y : BraceMod ℍ) : BraceMod ℍ where
  M := X.M ⊗ Y.M
  mod₁ := let := ℍ.hopf₁.toBimonObj; let := X.mod₁; let := Y.mod₁; tensorModObj ℍ.X X.M Y.M
  mod₂ := let := ℍ.hopf₂.toBimonObj; let := X.mod₂; let := Y.mod₂; tensorModObj ℍ.X X.M Y.M
  mod_compat := by exact tensor_mod_compat_aux hc X Y

end BraceMod

/-- Monoidal category structure on `BraceMod ℍ` when `C` is symmetric and `ℍ` is cocommutative,
with unit object `BraceMod.trivial ℍ`. -/
@[instance_reducible] def braceModMonoidalCategory (ℍ : HopfBrace C) (hc : ℍ.IsCocomm) :
    MonoidalCategory (BraceMod ℍ) where
  tensorObj X Y := BraceMod.tensorObj hc X Y
  whiskerLeft X {Y Z} f := ⟨X.M ◁ f.hom,
    (by let := ℍ.hopf₁.toBimonObj; let := X.mod₁; let := Y.mod₁; let := Z.mod₁
        have := f.isModHom₁; rw [← id_tensorHom]; exact isModHom_tensorHom (𝟙 X.M) f.hom),
    (by let := ℍ.hopf₂.toBimonObj; let := X.mod₂; let := Y.mod₂; let := Z.mod₂
        have := f.isModHom₂; rw [← id_tensorHom]; exact isModHom_tensorHom (𝟙 X.M) f.hom)⟩
  whiskerRight {X Y} f Z := ⟨f.hom ▷ Z.M,
    (by let := ℍ.hopf₁.toBimonObj; let := X.mod₁; let := Y.mod₁; let := Z.mod₁
        have := f.isModHom₁; rw [← tensorHom_id]; exact isModHom_tensorHom f.hom (𝟙 Z.M)),
    (by let := ℍ.hopf₂.toBimonObj; let := X.mod₂; let := Y.mod₂; let := Z.mod₂
        have := f.isModHom₂; rw [← tensorHom_id]; exact isModHom_tensorHom f.hom (𝟙 Z.M))⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨f.hom ⊗ₘ g.hom,
    (let := ℍ.hopf₁.toBimonObj; let := X₁.mod₁; let := Y₁.mod₁; let := X₂.mod₁; let := Y₂.mod₁
     have := f.isModHom₁; have := g.isModHom₁; isModHom_tensorHom f.hom g.hom),
    (let := ℍ.hopf₂.toBimonObj; let := X₁.mod₂; let := Y₁.mod₂; let := X₂.mod₂; let := Y₂.mod₂
     have := f.isModHom₂; have := g.isModHom₂; isModHom_tensorHom f.hom g.hom)⟩
  tensorUnit := BraceMod.trivial ℍ
  associator X Y Z :=
    { hom := ⟨(α_ X.M Y.M Z.M).hom,
        (let := ℍ.hopf₁.toBimonObj; let := X.mod₁; let := Y.mod₁; let := Z.mod₁
         isModHom_associator_hom ℍ.X X.M Y.M Z.M),
        (let := ℍ.hopf₂.toBimonObj; let := X.mod₂; let := Y.mod₂; let := Z.mod₂
         isModHom_associator_hom ℍ.X X.M Y.M Z.M)⟩
      inv := ⟨(α_ X.M Y.M Z.M).inv,
        (let := ℍ.hopf₁.toBimonObj; let := X.mod₁; let := Y.mod₁; let := Z.mod₁
         isModHom_associator_inv ℍ.X X.M Y.M Z.M),
        (let := ℍ.hopf₂.toBimonObj; let := X.mod₂; let := Y.mod₂; let := Z.mod₂
         isModHom_associator_inv ℍ.X X.M Y.M Z.M)⟩
      hom_inv_id := by ext; exact Iso.hom_inv_id _
      inv_hom_id := by ext; exact Iso.inv_hom_id _ }
  leftUnitor X :=
    { hom := ⟨(λ_ X.M).hom,
        (let := ℍ.hopf₁.toBimonObj; let := X.mod₁; isModHom_leftUnitor_hom _ _),
        (let := ℍ.hopf₂.toBimonObj; let := X.mod₂; isModHom_leftUnitor_hom _ _)⟩
      inv := ⟨(λ_ X.M).inv,
        (let := ℍ.hopf₁.toBimonObj; let := X.mod₁; isModHom_leftUnitor_inv _ _),
        (let := ℍ.hopf₂.toBimonObj; let := X.mod₂; isModHom_leftUnitor_inv _ _)⟩
      hom_inv_id := by ext; exact Iso.hom_inv_id _
      inv_hom_id := by ext; exact Iso.inv_hom_id _ }
  rightUnitor X :=
    { hom := ⟨(ρ_ X.M).hom,
        (let := ℍ.hopf₁.toBimonObj; let := X.mod₁; isModHom_rightUnitor_hom _ _),
        (let := ℍ.hopf₂.toBimonObj; let := X.mod₂; isModHom_rightUnitor_hom _ _)⟩
      inv := ⟨(ρ_ X.M).inv,
        (let := ℍ.hopf₁.toBimonObj; let := X.mod₁; isModHom_rightUnitor_inv _ _),
        (let := ℍ.hopf₂.toBimonObj; let := X.mod₂; isModHom_rightUnitor_inv _ _)⟩
      hom_inv_id := by ext; exact Iso.hom_inv_id _
      inv_hom_id := by ext; exact Iso.inv_hom_id _ }
  tensorHom_def _ _ := by ext; exact MonoidalCategory.tensorHom_def _ _
  id_tensorHom_id _ _ := by ext; exact MonoidalCategory.id_tensorHom_id _ _
  tensorHom_comp_tensorHom _ _ _ _ := by ext; exact tensorHom_comp_tensorHom _ _ _ _
  whiskerLeft_id _ _ := by ext; exact MonoidalCategory.whiskerLeft_id _ _
  id_whiskerRight _ _ := by ext; exact MonoidalCategory.id_whiskerRight _ _
  associator_naturality _ _ _ := by ext; exact MonoidalCategory.associator_naturality _ _ _
  leftUnitor_naturality _ := by ext; exact MonoidalCategory.leftUnitor_naturality _
  rightUnitor_naturality _ := by ext; exact MonoidalCategory.rightUnitor_naturality _
  pentagon _ _ _ _ := by ext; exact MonoidalCategory.pentagon _ _ _ _
  triangle X Y := by ext; exact MonoidalCategory.triangle X.M Y.M

/-- Symmetric monoidal category structure on `BraceMod ℍ` when `C` is symmetric and `ℍ` is
cocommutative. -/
@[instance_reducible] def braceModSymmetricCategory (ℍ : HopfBrace C) (hc : ℍ.IsCocomm) :
    let := braceModMonoidalCategory ℍ hc; SymmetricCategory (BraceMod ℍ) :=
  let := braceModMonoidalCategory ℍ hc
  { braiding := fun X Y ↦
      { hom := ⟨(β_ X.M Y.M).hom,
          (let := ℍ.hopf₁.toBimonObj; have : IsCommComonObj ℍ.X := hc
           let := X.mod₁; let := Y.mod₁; isModHom_braiding ℍ.X X.M Y.M),
          (let := ℍ.hopf₂.toBimonObj; have : IsCommComonObj ℍ.X := by rw [← ℍ.comon_eq]; exact hc
           let := X.mod₂; let := Y.mod₂; isModHom_braiding ℍ.X X.M Y.M)⟩
        inv := ⟨(β_ Y.M X.M).hom,
          (let := ℍ.hopf₁.toBimonObj; have : IsCommComonObj ℍ.X := hc
           let := Y.mod₁; let := X.mod₁; isModHom_braiding ℍ.X Y.M X.M),
          (let := ℍ.hopf₂.toBimonObj; have : IsCommComonObj ℍ.X := by rw [← ℍ.comon_eq]; exact hc
           let := Y.mod₂; let := X.mod₂; isModHom_braiding ℍ.X Y.M X.M)⟩
        hom_inv_id := by ext; exact SymmetricCategory.symmetry _ _
        inv_hom_id := by ext; exact SymmetricCategory.symmetry _ _ }
    braiding_naturality_right _ {_ _} _ := by ext; exact braiding_naturality_right _ _
    braiding_naturality_left _ _ := by ext; exact BraidedCategory.braiding_naturality_left _ _
    hexagon_forward _ _ _ := by ext; exact BraidedCategory.hexagon_forward _ _ _
    hexagon_reverse _ _ _ := by ext; exact BraidedCategory.hexagon_reverse _ _ _
    symmetry _ _ := by ext; exact SymmetricCategory.symmetry _ _ }

@[simp] lemma BraceMod.tensorObj_M {ℍ : HopfBrace C} (hc : ℍ.IsCocomm) (X Y : BraceMod ℍ) :
    (BraceMod.tensorObj hc X Y).M = X.M ⊗ Y.M := rfl
@[simp] lemma BraceMod.tensorObj_smul₁ {ℍ : HopfBrace C} (hc : ℍ.IsCocomm) (X Y : BraceMod ℍ) :
    (BraceMod.tensorObj hc X Y).smul₁ =
      ℍ.comul ▷ (X.M ⊗ Y.M) ≫ tensorμ ℍ.X ℍ.X X.M Y.M ≫ (X.smul₁ ⊗ₘ Y.smul₁) := rfl
@[simp] lemma BraceMod.tensorObj_smul₂ {ℍ : HopfBrace C} (hc : ℍ.IsCocomm) (X Y : BraceMod ℍ) :
    (BraceMod.tensorObj hc X Y).smul₂ =
      ℍ.comul ▷ (X.M ⊗ Y.M) ≫ tensorμ ℍ.X ℍ.X X.M Y.M ≫ (X.smul₂ ⊗ₘ Y.smul₂) := by
  change @ComonObj.comul C _ _ ℍ.X ℍ.hopf₂.toComonObj ▷ (X.M ⊗ Y.M) ≫
      tensorμ ℍ.X ℍ.X X.M Y.M ≫ (X.smul₂ ⊗ₘ Y.smul₂) = _
  rw [ℍ.comul₂_eq]
@[simp] lemma BraceMod.tensorObj_gamma {ℍ : HopfBrace C} (hc : ℍ.IsCocomm) (X Y : BraceMod ℍ) :
    (BraceMod.tensorObj hc X Y).gamma =
      ℍ.comul ▷ (X.M ⊗ Y.M) ≫ tensorμ ℍ.X ℍ.X X.M Y.M ≫ (X.gamma ⊗ₘ Y.gamma) :=
  BraceMod.tensor_gamma_aux hc X Y

end Monoidal

section Equivalence

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Embedding functor `G_ℍ : BraceMod ℍ ⥤ CocycleMod (braceToIC ℍ)` sending `(M, ψ₁, ψ₂)` to
`(M, M, Γ_M, ψ₁, ψ₂, id_M)` and `f` to `(f, f)`. -/
def braceModToCocycleModFunctor (ℍ : HopfBrace C) : BraceMod ℍ ⥤ CocycleMod (braceToIC ℍ) where
  obj X :=
    { M := X.M, N := X.M, modAM := X.gammaModObj, modHM := X.mod₁, modAN := X.mod₂
      gamma := Iso.refl X.M
      compat_smul := by
        let := ℍ.hopf₂.toComonObj
        change (ℍ.X ◁ X.smul₁) ≫ X.gamma = Δ[ℍ.X] ▷ (ℍ.X ⊗ X.M) ≫ tensorμ ℍ.X ℍ.X ℍ.X X.M ≫
          ((braceToIC ℍ).smul ⊗ₘ X.gamma) ≫ X.smul₁
        rw [ℍ.comul₂_eq, braceToIC_smul]; exact X.gamma_compat_smul₁
      gamma_compat := by
        let := ℍ.hopf₂.toComonObj
        change X.smul₂ ≫ (Iso.refl X.M).hom = (Δ[ℍ.X] ⊗ₘ (Iso.refl X.M).hom) ≫
          (α_ ℍ.X ℍ.X X.M).hom ≫ ((Iso.refl ℍ.X).hom ⊗ₘ X.gamma) ≫ X.smul₁
        simp only [Iso.refl_hom, Category.comp_id, ℍ.comul₂_eq, tensorHom_id, id_tensorHom]
        exact X.smul₂_eq_gamma }
  map {X Y} f :=
    { h := f.hom, l := f.hom
      isModHomA_h := @IsModHom.mk C _ _ C _ _ (braceToIC ℍ).A (braceToIC ℍ).hopfA.toMonObj
        X.M Y.M X.gammaModObj Y.gammaModObj f.hom f.hom_gamma
      isModHomH_h := f.isModHom₁, isModHomA_l := f.isModHom₂
      hom_gamma := by change (Iso.refl X.M).hom ≫ f.hom = f.hom ≫ (Iso.refl Y.M).hom; simp }
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

@[simp] lemma braceModToCocycleModFunctor_obj_M (ℍ : HopfBrace C) (X : BraceMod ℍ) :
    ((braceModToCocycleModFunctor ℍ).obj X).M = X.M := rfl
@[simp] lemma braceModToCocycleModFunctor_obj_N (ℍ : HopfBrace C) (X : BraceMod ℍ) :
    ((braceModToCocycleModFunctor ℍ).obj X).N = X.M := rfl
@[simp] lemma braceModToCocycleModFunctor_obj_gamma (ℍ : HopfBrace C) (X : BraceMod ℍ) :
    ((braceModToCocycleModFunctor ℍ).obj X).gamma = Iso.refl X.M := rfl
@[simp] lemma braceModToCocycleModFunctor_obj_smulAM (ℍ : HopfBrace C) (X : BraceMod ℍ) :
    ((braceModToCocycleModFunctor ℍ).obj X).smulAM = X.gamma := rfl
@[simp] lemma braceModToCocycleModFunctor_obj_smulHM (ℍ : HopfBrace C) (X : BraceMod ℍ) :
    ((braceModToCocycleModFunctor ℍ).obj X).smulHM = X.smul₁ := rfl
@[simp] lemma braceModToCocycleModFunctor_obj_smulAN (ℍ : HopfBrace C) (X : BraceMod ℍ) :
    ((braceModToCocycleModFunctor ℍ).obj X).smulAN = X.smul₂ := rfl
@[simp] lemma braceModToCocycleModFunctor_map_h (ℍ : HopfBrace C) {X Y : BraceMod ℍ} (f : X ⟶ Y) :
    ((braceModToCocycleModFunctor ℍ).map f).h = f.hom := rfl
@[simp] lemma braceModToCocycleModFunctor_map_l (ℍ : HopfBrace C) {X Y : BraceMod ℍ} (f : X ⟶ Y) :
    ((braceModToCocycleModFunctor ℍ).map f).l = f.hom := rfl

private lemma cocycleModToBraceMod_gamma_aux (c : InvertibleCocycle C) (X : CocycleMod c) :
    let smul₂ : c.H ⊗ X.M ⟶ X.M := (c.pi.inv ⊗ₘ X.gamma.inv) ≫ X.smulAN ≫ X.gamma.hom
    c.comulH ▷ X.M ≫ (α_ c.H c.H X.M).hom ≫ (c.antipodeH ⊗ₘ smul₂) ≫ X.smulHM =
      (c.pi.inv ▷ X.M) ≫ X.smulAM := by
  let := c.hopfA.toComonObj; let := c.hopfH.toComonObj; have := c.isComonHom_pi
  have h1 : (c.pi.inv ▷ X.M) ≫ (c.comulA ⊗ₘ X.gamma.inv) =
      c.comulH ▷ X.M ≫ ((c.pi.inv ⊗ₘ c.pi.inv) ⊗ₘ X.gamma.inv) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
      IsComonHom.hom_comul (f := c.pi.inv), tensorHom_comp_left]
  have h3 : (c.pi.inv ⊗ₘ (c.pi.inv ⊗ₘ X.gamma.inv)) ≫
        ((c.pi.hom ≫ c.antipodeH) ⊗ₘ (X.smulAN ≫ X.gamma.hom)) =
      (c.antipodeH ⊗ₘ ((c.pi.inv ⊗ₘ X.gamma.inv) ≫ X.smulAN ≫ X.gamma.hom)) := by
    rw [tensorHom_comp_tensorHom, Iso.inv_hom_id_assoc]
  dsimp only; symm
  rw [X.smulAM_eq, reassoc_of% h1, associator_naturality_assoc, reassoc_of% h3]

private lemma cocycleModToBraceMod_compat_aux (c : InvertibleCocycle C) (X : CocycleMod c) :
    let smul₂ : c.H ⊗ X.M ⟶ X.M := (c.pi.inv ⊗ₘ X.gamma.inv) ≫ X.smulAN ≫ X.gamma.hom
    (c.H ◁ X.smulHM) ≫ smul₂ =
      c.comulH ▷ (c.H ⊗ X.M) ≫ tensorμ c.H c.H c.H X.M ≫
        (c.hopfPi.mul ⊗ₘ ((c.pi.inv ▷ X.M) ≫ X.smulAM)) ≫ X.smulHM := by
  let := c.hopfA.toComonObj; let := c.hopfH.toComonObj; have := c.isComonHom_pi
  have hL_pre : (c.H ◁ X.smulHM) ≫ (c.pi.inv ⊗ₘ X.gamma.inv) ≫ X.smulAN ≫ X.gamma.hom =
      (c.pi.inv ▷ (c.H ⊗ X.M)) ≫ (c.A ◁ (c.pi.inv ▷ X.M)) ≫ (c.A ◁ (c.pi.hom ▷ X.M)) ≫
        c.comulA ▷ (c.H ⊗ X.M) ≫ (α_ c.A c.A (c.H ⊗ X.M)).hom ≫
        (c.A ◁ ((c.A ◁ X.smulHM) ≫ X.smulAM)) ≫ (c.pi.hom ▷ X.M) ≫ X.smulHM := by
    have h1 : (c.pi.inv ⊗ₘ X.gamma.inv) ≫ X.smulAN ≫ X.gamma.hom = (c.pi.inv ▷ X.M) ≫
        c.comulA ▷ X.M ≫ (α_ c.A c.A X.M).hom ≫ (c.pi.hom ⊗ₘ X.smulAM) ≫ X.smulHM := by
      rw [X.gamma_compat_eq, ← Category.assoc (c.pi.inv ⊗ₘ _), tensorHom_comp_tensorHom,
        Iso.inv_hom_id, tensorHom_id, comp_whiskerRight_assoc]
    have h2 : (c.A ◁ (c.pi.inv ▷ X.M)) ≫ (c.A ◁ (c.pi.hom ▷ X.M)) = 𝟙 _ := by
      rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]
    rw [h1, whisker_exchange_assoc, reassoc_of% h2, whisker_exchange_assoc,
      associator_naturality_right_assoc, tensorHom_def' c.pi.hom X.smulAM]
    simp only [whiskerLeft_comp, Category.assoc]
  have hR_pre : c.comulH ▷ (c.H ⊗ X.M) ≫ tensorμ c.H c.H c.H X.M ≫
        (c.hopfPi.mul ⊗ₘ ((c.pi.inv ▷ X.M) ≫ X.smulAM)) ≫ X.smulHM =
      (c.pi.inv ▷ (c.H ⊗ X.M)) ≫ (c.A ◁ (c.pi.inv ▷ X.M)) ≫ c.comulA ▷ (c.A ⊗ X.M) ≫
        tensorμ c.A c.A c.A X.M ≫ ((c.mulA ≫ c.pi.hom) ⊗ₘ X.smulAM) ≫ X.smulHM := by
    have hnat : tensorμ c.H c.H c.H X.M ≫ ((c.pi.inv ⊗ₘ c.pi.inv) ⊗ₘ (c.pi.inv ▷ X.M)) =
        ((c.pi.inv ⊗ₘ c.pi.inv) ⊗ₘ (c.pi.inv ▷ X.M)) ≫ tensorμ c.A c.A c.A X.M := by
      simpa only [tensorHom_id] using (tensorμ_natural c.pi.inv c.pi.inv c.pi.inv (𝟙 X.M)).symm
    have hcom : c.comulH ▷ (c.H ⊗ X.M) ≫ ((c.pi.inv ⊗ₘ c.pi.inv) ⊗ₘ (c.pi.inv ▷ X.M)) =
        (c.pi.inv ▷ (c.H ⊗ X.M)) ≫ (c.A ◁ (c.pi.inv ▷ X.M)) ≫ c.comulA ▷ (c.A ⊗ X.M) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, ← IsComonHom.hom_comul (f := c.pi.inv),
        Category.id_comp, ← Category.comp_id (c.pi.inv ▷ X.M), ← tensorHom_comp_tensorHom,
        tensorHom_id, Category.comp_id, tensorHom_def, Category.assoc]
    rw [c.hopfPi_mul, ← tensorHom_comp_tensorHom (c.pi.inv ⊗ₘ c.pi.inv) (c.pi.inv ▷ X.M)]
    simp only [Category.assoc]; rw [reassoc_of% hnat, reassoc_of% hcom]
  have hmid : (c.A ◁ (c.pi.hom ▷ X.M)) ≫ c.comulA ▷ (c.H ⊗ X.M) ≫
        (α_ c.A c.A (c.H ⊗ X.M)).hom ≫ (c.A ◁ ((c.A ◁ X.smulHM) ≫ X.smulAM)) ≫
        (c.pi.hom ▷ X.M) ≫ X.smulHM =
      c.comulA ▷ (c.A ⊗ X.M) ≫ tensorμ c.A c.A c.A X.M ≫
        ((c.mulA ≫ c.pi.hom) ⊗ₘ X.smulAM) ≫ X.smulHM := by
    have h1 : c.comulA ▷ (c.H ⊗ X.M) ≫ (α_ c.A c.A (c.H ⊗ X.M)).hom ≫
          (c.A ◁ (c.comulA ▷ (c.H ⊗ X.M))) ≫ (c.A ◁ tensorμ c.A c.A c.H X.M) =
        c.comulA ▷ (c.H ⊗ X.M) ≫ ((c.comulA ▷ c.A) ▷ (c.H ⊗ X.M)) ≫
          tensorμ (c.A ⊗ c.A) c.A c.H X.M ≫ ((α_ c.A c.A c.H).hom ▷ (c.A ⊗ X.M)) ≫
          (α_ c.A (c.A ⊗ c.H) (c.A ⊗ X.M)).hom := by
      have hbr : ((α_ c.A c.A c.A).hom ▷ (c.H ⊗ X.M)) ≫ (α_ c.A (c.A ⊗ c.A) (c.H ⊗ X.M)).hom ≫
            (c.A ◁ tensorμ c.A c.A c.H X.M) = tensorμ (c.A ⊗ c.A) c.A c.H X.M ≫
          ((α_ c.A c.A c.H).hom ▷ (c.A ⊗ X.M)) ≫ (α_ c.A (c.A ⊗ c.H) (c.A ⊗ X.M)).hom := by
        rw [← Category.assoc (tensorμ _ _ _ _), ← Iso.comp_inv_eq]
        simpa only [Category.assoc] using tensorμ_inner_assoc_bridge_mod c.A c.A c.A c.H X.M
      rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc, ComonObj.comul_assoc, comp_whiskerRight_assoc,
        comp_whiskerRight_assoc]; slice_lhs 3 5 => rw [hbr]
      rw [← Category.assoc _ ((Δ ▷ c.A) ▷ _), ← comp_whiskerRight]
    have hpi_push : (c.A ◁ (c.pi.hom ▷ X.M)) ≫ c.comulA ▷ (c.H ⊗ X.M) ≫
          ((c.comulA ▷ c.A) ▷ (c.H ⊗ X.M)) ≫ tensorμ (c.A ⊗ c.A) c.A c.H X.M =
        c.comulA ▷ (c.A ⊗ X.M) ≫ tensorμ c.A c.A c.A X.M ≫
          ((c.comulA ⊗ₘ c.pi.hom) ▷ (c.A ⊗ X.M)) := by
      have hnat1 : (((c.A ⊗ c.A) ⊗ c.A) ◁ (c.pi.hom ▷ X.M)) ≫ tensorμ (c.A ⊗ c.A) c.A c.H X.M =
          tensorμ (c.A ⊗ c.A) c.A c.A X.M ≫ (((c.A ⊗ c.A) ◁ c.pi.hom) ▷ (c.A ⊗ X.M)) := by
        simpa only [id_whiskerRight, id_tensorHom, tensorHom_id] using
          tensorμ_natural (𝟙 (c.A ⊗ c.A)) (𝟙 c.A) c.pi.hom (𝟙 X.M)
      have hnat2 : ((c.comulA ▷ c.A) ▷ (c.A ⊗ X.M)) ≫ tensorμ (c.A ⊗ c.A) c.A c.A X.M =
          tensorμ c.A c.A c.A X.M ≫ ((c.comulA ▷ c.A) ▷ (c.A ⊗ X.M)) := by
        simpa only [id_whiskerRight, tensorHom_id] using
          tensorμ_natural_left c.comulA (𝟙 c.A) c.A X.M
      rw [whisker_exchange_assoc, whisker_exchange_assoc, hnat1,
        ← Category.assoc ((c.comulA ▷ c.A) ▷ _), hnat2, Category.assoc, ← comp_whiskerRight,
        ← tensorHom_def]
    have hback : (α_ c.A (c.A ⊗ c.H) (c.A ⊗ X.M)).hom ≫ (c.A ◁ (c.smul ⊗ₘ X.smulAM)) ≫
          (c.A ◁ X.smulHM) ≫ (c.pi.hom ▷ X.M) ≫ X.smulHM =
        ((c.pi.hom ⊗ₘ c.smul) ▷ (c.A ⊗ X.M)) ≫ (c.mulH ▷ (c.A ⊗ X.M)) ≫
          (c.H ◁ X.smulAM) ≫ X.smulHM := by
      have hm : (c.H ◁ X.smulHM) ≫ X.smulHM = (α_ c.H c.H X.M).inv ≫ (c.mulH ▷ X.M) ≫
          X.smulHM := by rw [Iso.eq_inv_comp, X.mul_smulHM]
      rw [whisker_exchange_assoc c.pi.hom X.smulHM, hm,
        whisker_exchange_assoc c.pi.hom (c.smul ⊗ₘ X.smulAM), tensorHom_def c.smul X.smulAM,
        whiskerLeft_comp, Category.assoc]
      slice_lhs 4 6 => rw [associator_inv_naturality_right_assoc, whisker_exchange]
      simp only [Category.assoc]; rw [associator_inv_naturality_middle_assoc,
        associator_inv_naturality_left_assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
        ← tensorHom_def]
    rw [X.compat_smul_eq]; simp only [whiskerLeft_comp, Category.assoc]
    slice_lhs 2 5 => rw [h1]
    simp only [Category.assoc]; slice_lhs 1 4 => rw [hpi_push]
    simp only [Category.assoc]; slice_lhs 5 9 => rw [hback]
    slice_lhs 3 6 =>
      rw [← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, ← c.cocycle_eq_smul]
    simp only [Category.assoc, ← tensorHom_def_assoc]
  dsimp only; rw [hL_pre, hR_pre, hmid]

/-- Functor `H_{br}^π : CocycleMod c ⥤ BraceMod c.toHopfBrace` transporting the `c.A`-action
on `X.N` along `X.gamma` and `c.pi`. -/
def cocycleModToBraceModFunctor (c : InvertibleCocycle C) :
    CocycleMod c ⥤ BraceMod c.toHopfBrace where
  obj X :=
    { M := X.M, mod₁ := X.modHM
      mod₂ :=
        let := c.hopfA; let := c.hopfH.toComonObj; have := c.isComonHom_pi
        let := c.hopfPi.toMonObj; let := X.modAN; have := hopfObjOfComonIso_isMonHom c.pi
        ModObj.ofIso c.pi X.gamma
      mod_compat := by
        change (c.H ◁ X.smulHM) ≫ ((c.pi.inv ⊗ₘ X.gamma.inv) ≫ X.smulAN ≫ X.gamma.hom) =
          c.comulH ▷ (c.H ⊗ X.M) ≫ tensorμ c.H c.H c.H X.M ≫ (c.hopfPi.mul ⊗ₘ
            (c.comulH ▷ X.M ≫ (α_ c.H c.H X.M).hom ≫ (c.antipodeH ⊗ₘ
              ((c.pi.inv ⊗ₘ X.gamma.inv) ≫ X.smulAN ≫ X.gamma.hom)) ≫ X.smulHM)) ≫ X.smulHM
        rw [cocycleModToBraceMod_gamma_aux c X]; exact cocycleModToBraceMod_compat_aux c X }
  map {X Y} φ :=
    { hom := φ.h, isModHom₁ := φ.isModHomH_h
      isModHom₂ :=
        let := c.hopfA; let := c.hopfH.toComonObj; have := c.isComonHom_pi
        have := hopfObjOfComonIso_isMonHom c.pi
        @IsModHom.mk C _ _ C _ _ c.H c.hopfPi.toMonObj X.M Y.M
          (let := c.hopfPi.toMonObj; let := X.modAN; ModObj.ofIso c.pi X.gamma)
          (let := c.hopfPi.toMonObj; let := Y.modAN; ModObj.ofIso c.pi Y.gamma)
          φ.h (by
            change ((c.pi.inv ⊗ₘ X.gamma.inv) ≫ X.smulAN ≫ X.gamma.hom) ≫ φ.h =
              (c.H ◁ φ.h) ≫ (c.pi.inv ⊗ₘ Y.gamma.inv) ≫ Y.smulAN ≫ Y.gamma.hom
            have hl : X.gamma.inv ≫ φ.l = φ.h ≫ Y.gamma.inv := by rw [φ.l_eq, Iso.inv_hom_id_assoc]
            rw [Category.assoc, Category.assoc, φ.hom_gamma]; slice_lhs 2 3 => rw [φ.l_smulAN]
            rw [← Category.assoc (c.pi.inv ⊗ₘ _), ← id_tensorHom c.A φ.l]
            simp only [Category.assoc]; rw [← Category.assoc (c.pi.inv ⊗ₘ _),
              tensorHom_comp_tensorHom, Category.comp_id, hl, tensorHom_comp_right,
              Category.assoc]) }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[simp] lemma cocycleModToBraceModFunctor_obj_M (c : InvertibleCocycle C) (X : CocycleMod c) :
    ((cocycleModToBraceModFunctor c).obj X).M = X.M := rfl
@[simp] lemma cocycleModToBraceModFunctor_obj_smul₁ (c : InvertibleCocycle C) (X : CocycleMod c) :
    ((cocycleModToBraceModFunctor c).obj X).smul₁ = X.smulHM := rfl
@[simp] lemma cocycleModToBraceModFunctor_obj_smul₂ (c : InvertibleCocycle C) (X : CocycleMod c) :
    ((cocycleModToBraceModFunctor c).obj X).smul₂ =
      (c.pi.inv ⊗ₘ X.gamma.inv) ≫ X.smulAN ≫ X.gamma.hom := rfl
@[simp] lemma cocycleModToBraceModFunctor_map_hom (c : InvertibleCocycle C)
    {X Y : CocycleMod c} (φ : X ⟶ Y) :
    ((cocycleModToBraceModFunctor c).map φ).hom = φ.h := rfl

/-- Identification of the induced `Γ_M`-action on `(cocycleModToBraceModFunctor c).obj X`:
`Γ_M = (π⁻¹ ▷ M) ≫ φ_M`. -/
@[simp] theorem cocycleModToBraceMod_gamma (c : InvertibleCocycle C) (X : CocycleMod c) :
    ((cocycleModToBraceModFunctor c).obj X).gamma = (c.pi.inv ▷ X.M) ≫ X.smulAM :=
  cocycleModToBraceMod_gamma_aux c X

omit [BraidedCategory C] in
private lemma id_modHom (A : C) (mA : MonObj A) {M : C} (m₁ m₂ : ModObj A M)
    (h : @ModObj.smul C _ _ C _ _ A mA M m₁ = @ModObj.smul C _ _ C _ _ A mA M m₂) :
    @IsModHom C _ _ C _ _ A mA M M m₁ m₂ (𝟙 M) :=
  @IsModHom.mk C _ _ C _ _ A mA M M m₁ m₂ (𝟙 M) (by
    change @ModObj.smul C _ _ C _ _ A mA M m₁ ≫ 𝟙 M =
      A ◁ 𝟙 M ≫ @ModObj.smul C _ _ C _ _ A mA M m₂
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp, h])

/-- Equivalence `CocycleMod c ≌ BraceMod c.toHopfBrace` for any invertible 1-cocycle `c`. -/
def cocycleModEquivBraceMod (c : InvertibleCocycle C) :
    CocycleMod c ≌ BraceMod c.toHopfBrace where
  functor := cocycleModToBraceModFunctor c
  inverse := braceModToCocycleModFunctor c.toHopfBrace ⋙
    cocycleModRestrictionFunctor (icEquivToHopfBraceUnitIso c).hom
  unitIso := NatIso.ofComponents
    (fun X ↦
      let Y := (cocycleModToBraceModFunctor c ⋙ braceModToCocycleModFunctor c.toHopfBrace ⋙
        cocycleModRestrictionFunctor (icEquivToHopfBraceUnitIso c).hom).obj X
      let gm : c.H ⊗ X.M ⟶ X.M := ((cocycleModToBraceModFunctor c).obj X).gamma
      have hgm' : c.pi.hom ▷ X.M ≫ gm = X.smulAM := by
        dsimp only [gm]; rw [cocycleModToBraceMod_gamma, ← comp_whiskerRight_assoc,
          Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
      have hH₁ : @ModObj.smul C _ _ C _ _ c.H c.hopfH.toMonObj X.M X.modHM =
          @ModObj.smul C _ _ C _ _ c.H c.hopfH.toMonObj Y.M Y.modHM := by
        change X.smulHM = 𝟙 c.H ▷ X.M ≫ X.smulHM; simp
      have hpair : c.pi.hom ▷ X.M ≫ (c.pi.inv ⊗ₘ X.gamma.inv) = c.A ◁ X.gamma.inv := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Iso.hom_inv_id, Category.id_comp]
        rw [id_tensorHom]
      { hom :=
          { h := (𝟙 X.M : X.M ⟶ Y.M), l := (X.gamma.hom : X.N ⟶ Y.N)
            isModHomA_h := (by exact id_modHom c.A c.hopfA.toMonObj X.modAM Y.modAM hgm'.symm)
            isModHomH_h := (by exact id_modHom c.H c.hopfH.toMonObj X.modHM Y.modHM hH₁)
            isModHomA_l := @IsModHom.mk C _ _ C _ _ c.A c.hopfA.toMonObj X.N Y.N X.modAN Y.modAN _
              (by change X.smulAN ≫ X.gamma.hom = c.A ◁ X.gamma.hom ≫ c.pi.hom ▷ X.M ≫
                    (c.pi.inv ⊗ₘ X.gamma.inv) ≫ X.smulAN ≫ X.gamma.hom
                  rw [reassoc_of% hpair, ← Category.assoc (c.A ◁ X.gamma.hom), ← whiskerLeft_comp,
                    Iso.hom_inv_id, whiskerLeft_id, Category.id_comp])
            hom_gamma := by change X.gamma.hom ≫ 𝟙 _ = X.gamma.hom ≫ (Iso.refl _).hom; simp }
        inv :=
          { h := (𝟙 X.M : Y.M ⟶ X.M), l := (X.gamma.inv : Y.N ⟶ X.N)
            isModHomA_h := (by exact id_modHom c.A c.hopfA.toMonObj Y.modAM X.modAM hgm')
            isModHomH_h := (by exact id_modHom c.H c.hopfH.toMonObj Y.modHM X.modHM hH₁.symm)
            isModHomA_l := @IsModHom.mk C _ _ C _ _ c.A c.hopfA.toMonObj Y.N X.N Y.modAN X.modAN _
              (by change (c.pi.hom ▷ X.M ≫ (c.pi.inv ⊗ₘ X.gamma.inv) ≫ X.smulAN ≫
                      X.gamma.hom) ≫ X.gamma.inv = c.A ◁ X.gamma.inv ≫ X.smulAN
                  rw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id,
                    Category.comp_id, ← Category.assoc (c.pi.hom ▷ X.M), hpair])
            hom_gamma := by change (Iso.refl X.M).hom ≫ 𝟙 X.M = X.gamma.inv ≫ X.gamma.hom; simp }
        hom_inv_id := by ext <;> [exact Category.id_comp _; exact Iso.hom_inv_id _]
        inv_hom_id := by ext <;> [exact Category.id_comp _; exact Iso.inv_hom_id _] })
    (fun {X Y} φ ↦ CocycleModHom.hom_ext_h (by change φ.h ≫ 𝟙 Y.M = 𝟙 X.M ≫ φ.h; simp))
  counitIso := NatIso.ofComponents
    (fun Z ↦
      let W := ((braceModToCocycleModFunctor c.toHopfBrace ⋙
        cocycleModRestrictionFunctor (icEquivToHopfBraceUnitIso c).hom) ⋙
        cocycleModToBraceModFunctor c).obj Z
      let s₁ : c.H ⊗ Z.M ⟶ Z.M := Z.smul₁; let s₂ : c.H ⊗ Z.M ⟶ Z.M := Z.smul₂
      have hW1 : @ModObj.smul C _ _ C _ _ c.H c.hopfH.toMonObj W.M W.mod₁ = s₁ := by
        change 𝟙 c.H ▷ Z.M ≫ s₁ = s₁; simp
      have hW2 : @ModObj.smul C _ _ C _ _ c.H c.hopfPi.toMonObj W.M W.mod₂ = s₂ := by
        change (c.pi.inv ⊗ₘ (Iso.refl Z.M).inv) ≫ (c.pi.hom ▷ Z.M ≫ s₂) ≫ (Iso.refl Z.M).hom = s₂
        simp only [Iso.refl_hom, Iso.refl_inv, tensorHom_id, Category.comp_id, ← Category.assoc,
          ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
      { hom := ⟨𝟙 Z.M, (by exact id_modHom _ _ _ _ hW1), (by exact id_modHom _ _ _ _ hW2)⟩
        inv := ⟨𝟙 Z.M, (by exact id_modHom _ _ _ _ hW1.symm), (by exact id_modHom _ _ _ _ hW2.symm)⟩
        hom_inv_id := by ext; exact Category.id_comp _
        inv_hom_id := by ext; exact Category.id_comp _ })
    (fun {X Y} f ↦ by ext; change f.hom ≫ 𝟙 Y.M = 𝟙 X.M ≫ f.hom; simp)
  functor_unitIso_comp X := by ext; dsimp only; exact Category.id_comp _

/-- Restriction-of-scalars functor `BraceMod 𝔹 ⥤ BraceMod ℍ` along a Hopf brace morphism
`u : ℍ ⟶ 𝔹`. -/
def braceModRestrictionFunctor {ℍ 𝔹 : HopfBrace C} (u : ℍ ⟶ 𝔹) : BraceMod 𝔹 ⥤ BraceMod ℍ where
  obj X :=
    { M := X.M
      mod₁ := let := ℍ.hopf₁.toMonObj; let := 𝔹.hopf₁.toMonObj; let := X.mod₁
        have := u.isBimonHom₁.toIsMonHom; Mod.scalarRestriction u.hom X.M
      mod₂ := let := ℍ.hopf₂.toMonObj; let := 𝔹.hopf₂.toMonObj; let := X.mod₂
        have := u.isBimonHom₂.toIsMonHom; Mod.scalarRestriction u.hom X.M
      mod_compat := by
        let := ℍ.hopf₁.toComonObj; let := 𝔹.hopf₁.toComonObj
        have hcom := u.isBimonHom₁.toIsComonHom; have hmon := u.isBimonHom₂.toIsMonHom
        have hant := (HopfBraceHom.hom_antipode₁ u).symm
        change (ℍ.X ◁ (u.hom ▷ X.M ≫ X.smul₁)) ≫ u.hom ▷ X.M ≫ X.smul₂ =
          ℍ.comul ▷ (ℍ.X ⊗ X.M) ≫ tensorμ ℍ.X ℍ.X ℍ.X X.M ≫ (ℍ.mul₂ ⊗ₘ
            (ℍ.comul ▷ X.M ≫ (α_ ℍ.X ℍ.X X.M).hom ≫
              (ℍ.antipode₁ ⊗ₘ (u.hom ▷ X.M ≫ X.smul₂)) ≫ u.hom ▷ X.M ≫ X.smul₁)) ≫
            u.hom ▷ X.M ≫ X.smul₁
        have hgam : ℍ.comul ▷ X.M ≫ (α_ ℍ.X ℍ.X X.M).hom ≫
              (ℍ.antipode₁ ⊗ₘ (u.hom ▷ X.M ≫ X.smul₂)) ≫ u.hom ▷ X.M ≫ X.smul₁ =
            u.hom ▷ X.M ≫ X.gamma := by
          have hp : (ℍ.antipode₁ ⊗ₘ (u.hom ▷ X.M ≫ X.smul₂)) ≫ u.hom ▷ X.M =
              (u.hom ⊗ₘ (u.hom ▷ X.M)) ≫ (𝔹.antipode₁ ⊗ₘ X.smul₂) := by
            rw [← tensorHom_id u.hom X.M, tensorHom_comp_tensorHom, Category.comp_id, hant,
              ← tensorHom_comp_tensorHom]
          conv_lhs => rw [reassoc_of% hp, ← tensorHom_id u.hom X.M, ← associator_naturality_assoc,
            tensorHom_id, ← comp_whiskerRight_assoc, ← hcom.hom_comul, comp_whiskerRight_assoc]
          rfl
        rw [hgam, whiskerLeft_comp_assoc, whisker_exchange_assoc, ← tensorHom_def'_assoc,
          X.mod_compat_eq, tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc,
          hcom.hom_comul, comp_whiskerRight_assoc, whisker_exchange_assoc, ← tensorHom_def'_assoc,
          ← tensorHom_id u.hom X.M, tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc,
          tensorHom_id, ← hmon.mul_hom, ← Category.comp_id (u.hom ▷ X.M ≫ X.gamma),
          ← tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_id] }
  map {X Y} f :=
    { hom := f.hom
      isModHom₁ := let := ℍ.hopf₁.toMonObj; let := 𝔹.hopf₁.toMonObj; let := X.mod₁
        let := Y.mod₁; have := u.isBimonHom₁.toIsMonHom; have := f.isModHom₁
        Mod.scalarRestriction_hom u.hom X.M Y.M f.hom
      isModHom₂ := let := ℍ.hopf₂.toMonObj; let := 𝔹.hopf₂.toMonObj; let := X.mod₂
        let := Y.mod₂; have := u.isBimonHom₂.toIsMonHom; have := f.isModHom₂
        Mod.scalarRestriction_hom u.hom X.M Y.M f.hom }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Isomorphism `X ≅ M_v (M_u X)` in `BraceMod 𝔹` whenever `v ≫ u = 𝟙 𝔹`. -/
def braceModRestrictionCompIso {ℍ 𝔹 : HopfBrace C} (u : ℍ ⟶ 𝔹) (v : 𝔹 ⟶ ℍ)
    (hv : v ≫ u = 𝟙 𝔹) (X : BraceMod 𝔹) :
    X ≅ (braceModRestrictionFunctor v).obj ((braceModRestrictionFunctor u).obj X) :=
  let hvu : v.hom ≫ u.hom = 𝟙 𝔹.X := congrArg HopfBraceHom.hom hv
  let Y := (braceModRestrictionFunctor v).obj ((braceModRestrictionFunctor u).obj X)
  have h1 : X.smul₁ = @ModObj.smul C _ _ C _ _ 𝔹.X 𝔹.hopf₁.toMonObj Y.M Y.mod₁ := by
    change X.smul₁ = v.hom ▷ X.M ≫ u.hom ▷ X.M ≫ X.smul₁
    rw [← comp_whiskerRight_assoc, hvu, id_whiskerRight, Category.id_comp]
  have h2 : X.smul₂ = @ModObj.smul C _ _ C _ _ 𝔹.X 𝔹.hopf₂.toMonObj Y.M Y.mod₂ := by
    change X.smul₂ = v.hom ▷ X.M ≫ u.hom ▷ X.M ≫ X.smul₂
    rw [← comp_whiskerRight_assoc, hvu, id_whiskerRight, Category.id_comp]
  { hom := ⟨𝟙 X.M, (by exact id_modHom _ _ _ _ h1), (by exact id_modHom _ _ _ _ h2)⟩
    inv := ⟨𝟙 X.M, (by exact id_modHom _ _ _ _ h1.symm), (by exact id_modHom _ _ _ _ h2.symm)⟩
    hom_inv_id := by ext; exact Category.id_comp _
    inv_hom_id := by ext; exact Category.id_comp _ }

/-- Categorical equivalence `BraceMod 𝔹 ≌ BraceMod ℍ` induced by an isomorphism `e : ℍ ≅ 𝔹`. -/
def braceModRestrictionEquiv {ℍ 𝔹 : HopfBrace C} (e : ℍ ≅ 𝔹) : BraceMod 𝔹 ≌ BraceMod ℍ where
  functor := braceModRestrictionFunctor e.hom
  inverse := braceModRestrictionFunctor e.inv
  unitIso := NatIso.ofComponents (braceModRestrictionCompIso e.hom e.inv e.inv_hom_id)
    (fun {X Y} f ↦ by ext; change f.hom ≫ 𝟙 Y.M = 𝟙 X.M ≫ f.hom; simp)
  counitIso := (NatIso.ofComponents (braceModRestrictionCompIso e.inv e.hom e.hom_inv_id)
    (fun {X Y} f ↦ by ext; change f.hom ≫ 𝟙 Y.M = 𝟙 X.M ≫ f.hom; simp)).symm
  functor_unitIso_comp X := by ext; change 𝟙 X.M ≫ 𝟙 X.M = 𝟙 X.M; exact Category.id_comp _

/-- Categorical equivalence `CocycleMod (braceToIC ℍ) ≌ BraceMod ℍ` for any Hopf brace `ℍ`. -/
def braceToICModEquivBraceMod (ℍ : HopfBrace C) : CocycleMod (braceToIC ℍ) ≌ BraceMod ℍ :=
  (cocycleModEquivBraceMod (braceToIC ℍ)).trans
    (braceModRestrictionEquiv (braceToICCompICToBraceIso ℍ).symm)

end Equivalence

end Papers.arxiv_2311_05233
