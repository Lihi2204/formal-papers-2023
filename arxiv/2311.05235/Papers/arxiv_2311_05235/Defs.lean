module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Manuel Fernández Vilaboa, Ramón
   González Rodríguez, Brais Ramos Pérez, "Categorical isomorphisms for Hopf braces",
   arXiv:2311.05235 (v1), https://arxiv.org/abs/2311.05235v1, DOI:
   https://doi.org/10.15672/hujms.1511335. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Papers.arxiv_2311_05235.Basic

/-!
# Categorical Definitions of Hopf Braces and Brace Triples

This file defines Hopf braces (`HopfBrace C`) and brace triples (`BraceTriple C`) together with
their morphisms, categories, and full subcategories in a braided monoidal category `C`, formalizing
the categorical definitions of Sections 1 and 2 of `arXiv:2311.05235v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_05235.HopfBrace`, `Papers.arxiv_2311_05235.SHopfBrace`,
  `Papers.arxiv_2311_05235.CocHopfBrace`, `Papers.arxiv_2311_05235.CocHopfBraceFinite`
* `Papers.arxiv_2311_05235.BraceTriple`, `Papers.arxiv_2311_05235.CocBraceTriple`,
  `Papers.arxiv_2311_05235.BraceTripleFinite`, `Papers.arxiv_2311_05235.CocBraceTripleFinite`

## Source correspondence

* `main.tex` (`arXiv:2311.05235v1`):
  - Section 1, `\label{H-brace}` and Hopf brace categories: `HopfBrace`, `HopfBrace.Hom`,
    `CocHopfBrace`, `CocHopfBraceFinite`.
  - Section 2, `\label{sHbr}`: `BraceTriple`,
    `BraceTriple.Hom`, `CocBraceTriple`, `BraceTripleFinite`, `CocBraceTripleFinite`,
    `HopfBrace.isSHopfBrace`, `SHopfBrace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_05235

open CategoryTheory MonoidalCategory BraidedCategory
open MonObj ComonObj BimonObj HopfObj

universe v u

/-! ### Hopf braces and their full subcategories -/

/-- Given two Hopf algebra structures `h₁` and `h₂` on an object `X` in `C`, the brace action
morphism `Γ_{H₁} : X ⊗ X ⟶ X` given by `μ₁ ∘ (λ₁ ⊗ μ₂) ∘ (δ₁ ⊗ X)`. -/
def hopfBraceGamma {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]
    {X : C} (h₁ h₂ : HopfObj X) : X ⊗ X ⟶ X :=
  h₁.comul ▷ X ≫ (α_ X X X).hom ≫ (h₁.antipode ⊗ₘ h₂.mul) ≫ h₁.mul

/-- Unfolding lemma for `hopfBraceGamma`. -/
lemma hopfBraceGamma_def {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] {X : C} (h₁ h₂ : HopfObj X) :
    hopfBraceGamma h₁ h₂ =
      h₁.comul ▷ X ≫ (α_ X X X).hom ≫ (h₁.antipode ⊗ₘ h₂.mul) ≫ h₁.mul := by
  rfl

/-- A Hopf brace `ℍ = (H₁, H₂)` in a braided monoidal category `C`: an object `X : C` equipped
with two Hopf algebra structures `hopf₁` and `hopf₂` sharing the same underlying coalgebra and
satisfying the braided Hopf brace compatibility identity. -/
structure HopfBrace (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : Type (max u v) where
  /-- The underlying object in `C`. -/
  X : C
  /-- The first Hopf algebra structure `H₁ = (H, η₁, μ₁, ε, δ, λ₁)`. -/
  hopf₁ : HopfObj X
  /-- The second Hopf algebra structure `H₂ = (H, η₂, μ₂, ε, δ, λ₂)`. -/
  hopf₂ : HopfObj X
  /-- The two Hopf algebra structures share the exact same underlying coalgebra `(H, ε, δ)`. -/
  toComonObj_eq : hopf₁.toComonObj = hopf₂.toComonObj
  /-- The braided Hopf brace compatibility
  `μ₂ ∘ (H ⊗ μ₁) = μ₁ ∘ (μ₂ ⊗ Γ_{H₁}) ∘ tensorμ ∘ (δ ⊗ H ⊗ H)`. -/
  mul₂_mul₁ :
    X ◁ hopf₁.mul ≫ hopf₂.mul =
      hopf₁.comul ▷ (X ⊗ X) ≫ tensorμ X X X X ≫
        (hopf₂.mul ⊗ₘ hopfBraceGamma hopf₁ hopf₂) ≫ hopf₁.mul

namespace HopfBrace

section BasicAPI

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Extensionality for `HopfBrace C` when the underlying object and Hopf structures match. -/
theorem ext_of_heq {H B : HopfBrace C} (hX : H.X = B.X)
    (h₁ : H.hopf₁ ≍ B.hopf₁) (h₂ : H.hopf₂ ≍ B.hopf₂) : H = B := by
  cases H; cases B; cases hX; cases h₁; cases h₂; rfl

/-- The morphism `Γ_{H₁} : H.X ⊗ H.X ⟶ H.X` associated to a Hopf brace `H`. -/
def gamma (H : HopfBrace C) : H.X ⊗ H.X ⟶ H.X :=
  hopfBraceGamma H.hopf₁ H.hopf₂

/-- Unfolding lemma for `HopfBrace.gamma`. -/
lemma gamma_def (H : HopfBrace C) :
    H.gamma =
      H.hopf₁.comul ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
        (H.hopf₁.antipode ⊗ₘ H.hopf₂.mul) ≫ H.hopf₁.mul := by
  rfl

/-- `HopfBrace.gamma` agrees with `hopfBraceGamma H.hopf₁ H.hopf₂`. -/
@[simp]
lemma gamma_eq_hopfBraceGamma (H : HopfBrace C) :
    H.gamma = hopfBraceGamma H.hopf₁ H.hopf₂ := by
  rfl

/-- Both Hopf structures of `H : HopfBrace C` have the same counit. -/
@[simp]
lemma hopf₂_counit (H : HopfBrace C) : H.hopf₂.counit = H.hopf₁.counit :=
  congrArg (@ComonObj.counit C _ _ H.X) H.toComonObj_eq.symm

/-- Both Hopf structures of `H : HopfBrace C` have the same comultiplication. -/
@[simp]
lemma hopf₂_comul (H : HopfBrace C) : H.hopf₂.comul = H.hopf₁.comul :=
  congrArg (@ComonObj.comul C _ _ H.X) H.toComonObj_eq.symm

/-- Brace compatibility restated in terms of `H.gamma`. -/
@[reassoc]
lemma mul₂_mul₁_gamma (H : HopfBrace C) :
    H.X ◁ H.hopf₁.mul ≫ H.hopf₂.mul =
      H.hopf₁.comul ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X ≫
        (H.hopf₂.mul ⊗ₘ H.gamma) ≫ H.hopf₁.mul := by
  rw [gamma_eq_hopfBraceGamma]
  exact H.mul₂_mul₁

/-- A morphism of Hopf braces `f : H ⟶ B` is a morphism in `C` which is simultaneously a bialgebra
(Hopf algebra) morphism `H₁ ⟶ B₁` and `H₂ ⟶ B₂`. -/
@[ext]
structure Hom (H B : HopfBrace C) : Type v where
  /-- The underlying morphism in `C`. -/
  hom : H.X ⟶ B.X
  /-- `hom` is a Hopf algebra morphism `H₁ ⟶ B₁`. -/
  isBimonHom₁ :
    let _ : BimonObj H.X := H.hopf₁.toBimonObj
    let _ : BimonObj B.X := B.hopf₁.toBimonObj
    IsBimonHom hom
  /-- `hom` is a Hopf algebra morphism `H₂ ⟶ B₂`. -/
  isBimonHom₂ :
    let _ : BimonObj H.X := H.hopf₂.toBimonObj
    let _ : BimonObj B.X := B.hopf₂.toBimonObj
    IsBimonHom hom

/-- Category structure on `HopfBrace C` (`\sf{HBr}`). -/
instance instCategory : Category.{v} (HopfBrace C) where
  Hom := Hom
  id H :=
    { hom := 𝟙 H.X
      isBimonHom₁ := by
        let _ : BimonObj H.X := H.hopf₁.toBimonObj
        exact { toIsMonHom := inferInstance, toIsComonHom := inferInstance }
      isBimonHom₂ := by
        let _ : BimonObj H.X := H.hopf₂.toBimonObj
        exact { toIsMonHom := inferInstance, toIsComonHom := inferInstance } }
  comp {H B K} f g :=
    { hom := f.hom ≫ g.hom
      isBimonHom₁ := by
        let _ : BimonObj H.X := H.hopf₁.toBimonObj
        let _ : BimonObj B.X := B.hopf₁.toBimonObj
        let _ : BimonObj K.X := K.hopf₁.toBimonObj
        let _ : IsBimonHom f.hom := f.isBimonHom₁
        let _ : IsBimonHom g.hom := g.isBimonHom₁
        exact { toIsMonHom := inferInstance, toIsComonHom := inferInstance }
      isBimonHom₂ := by
        let _ : BimonObj H.X := H.hopf₂.toBimonObj
        let _ : BimonObj B.X := B.hopf₂.toBimonObj
        let _ : BimonObj K.X := K.hopf₂.toBimonObj
        let _ : IsBimonHom f.hom := f.isBimonHom₂
        let _ : IsBimonHom g.hom := g.isBimonHom₂
        exact { toIsMonHom := inferInstance, toIsComonHom := inferInstance } }

@[simp]
lemma id_hom (H : HopfBrace C) : (𝟙 H : H ⟶ H).hom = 𝟙 H.X := by rfl

@[simp, reassoc]
lemma comp_hom {H B K : HopfBrace C} (f : H ⟶ B) (g : B ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := by rfl

@[ext]
lemma hom_ext {H B : HopfBrace C} {f g : H ⟶ B} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- Underlying morphism of `eqToHom` in `HopfBrace C` when carriers match. -/
lemma eqToHom_hom {H B : HopfBrace C} (h : H = B) :
    (eqToHom h).hom = eqToHom (congrArg HopfBrace.X h) := by
  cases h; simp

/-- A Hopf brace `H` is cocommutative if its shared underlying coalgebra is cocommutative. -/
def isCocommutative (H : HopfBrace C) : Prop :=
  @IsCommComonObj C _ _ _ H.X H.hopf₁.toComonObj

@[simp]
lemma isCocommutative_iff (H : HopfBrace C) :
    H.isCocommutative ↔ @IsCommComonObj C _ _ _ H.X H.hopf₁.toComonObj := by rfl

/-- A Hopf brace `H` is an `s`-Hopf brace if `Γ_{H₁}` satisfies the braided cocommutativity-class
identity and both antipodes `λ₁`, `λ₂` are isomorphisms satisfying the two antipode compatibility
conditions. -/
structure IsSHopfBraceProp (H : HopfBrace C) : Prop where
  /-- Condition (i): `(Γ ⊗ H) ∘ (H ⊗ c) ∘ (δ ⊗ H) = (Γ ⊗ H) ∘ (H ⊗ c) ∘ ((c ∘ δ) ⊗ H)`. -/
  gamma_braiding_comul :
    H.hopf₁.comul ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ (β_ H.X H.X).hom ≫
        (α_ H.X H.X H.X).inv ≫ H.gamma ▷ H.X =
      (H.hopf₁.comul ≫ (β_ H.X H.X).hom) ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
        H.X ◁ (β_ H.X H.X).hom ≫ (α_ H.X H.X H.X).inv ≫ H.gamma ▷ H.X
  /-- `λ₁` is an isomorphism in `C`. -/
  isIso_antipode₁ : IsIso H.hopf₁.antipode
  /-- `λ₂` is an isomorphism in `C`. -/
  isIso_antipode₂ : IsIso H.hopf₂.antipode
  /-- Condition (ii.1): `μ₁ ∘ (H ⊗ Γ) ∘ ((δ ∘ λ₂) ⊗ H) = μ₁ ∘ (H ⊗ Γ) ∘ (((λ₂ ⊗ λ₂) ∘ δ) ⊗ H)`. -/
  mul₁_gamma_antipode₂_comul :
    (H.hopf₂.antipode ≫ H.hopf₁.comul) ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
        H.X ◁ H.gamma ≫ H.hopf₁.mul =
      (H.hopf₁.comul ≫ (H.hopf₂.antipode ⊗ₘ H.hopf₂.antipode)) ▷ H.X ≫
        (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ H.hopf₁.mul
  /-- Condition (ii.2): `Γ ∘ (λ₂ ⊗ H) ∘ δ = λ₁⁻¹ ∘ λ₂`. -/
  comul_whiskerRight_antipode₂_gamma :
    H.hopf₁.comul ≫ H.hopf₂.antipode ▷ H.X ≫ H.gamma =
      H.hopf₂.antipode ≫ @inv C _ H.X H.X H.hopf₁.antipode isIso_antipode₁

/-- Predicate selecting `s`-Hopf braces in `HopfBrace C`. -/
def isSHopfBrace (H : HopfBrace C) : Prop :=
  IsSHopfBraceProp H

@[simp]
lemma isSHopfBrace_iff (H : HopfBrace C) : H.isSHopfBrace ↔ IsSHopfBraceProp H := by rfl

/-- Predicate selecting finite cocommutative Hopf braces in `HopfBrace C`. -/
def isFiniteCocommutative (H : HopfBrace C) : Prop :=
  H.isCocommutative ∧ IsFiniteObj H.X

@[simp]
lemma isFiniteCocommutative_iff (H : HopfBrace C) :
    H.isFiniteCocommutative ↔ H.isCocommutative ∧ IsFiniteObj H.X := by rfl

end BasicAPI

/-- `ObjectProperty` for cocommutative Hopf braces. -/
def isCocommutativeProp (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : ObjectProperty (HopfBrace C) :=
  isCocommutative

/-- `ObjectProperty` for `s`-Hopf braces. -/
def isSHopfBraceObjProp (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : ObjectProperty (HopfBrace C) :=
  isSHopfBrace

/-- `ObjectProperty` for finite cocommutative Hopf braces. -/
def isFiniteCocommutativeProp (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : ObjectProperty (HopfBrace C) :=
  isFiniteCocommutative

section PropApply

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

@[simp]
lemma isCocommutativeProp_apply (H : HopfBrace C) :
    isCocommutativeProp C H ↔ H.isCocommutative := by rfl

@[simp]
lemma isSHopfBraceObjProp_apply (H : HopfBrace C) :
    isSHopfBraceObjProp C H ↔ H.isSHopfBrace := by rfl

@[simp]
lemma isFiniteCocommutativeProp_apply (H : HopfBrace C) :
    isFiniteCocommutativeProp C H ↔ H.isFiniteCocommutative := by rfl

end PropApply

end HopfBrace

/-- The full subcategory `\sf{cocHBr}` of cocommutative Hopf braces in `C`. -/
abbrev CocHopfBrace (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : Type (max u v) :=
  (HopfBrace.isCocommutativeProp C).FullSubcategory

/-- The full subcategory `\texttt{s}\sf{HBr}` of `s`-Hopf braces in `C`. -/
abbrev SHopfBrace (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : Type (max u v) :=
  (HopfBrace.isSHopfBraceObjProp C).FullSubcategory

/-- The full subcategory `\sf{cocHBr^f}` of finite cocommutative Hopf braces in `C`. -/
abbrev CocHopfBraceFinite (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : Type (max u v) :=
  (HopfBrace.isFiniteCocommutativeProp C).FullSubcategory

/-! ### Brace triples and their full subcategories -/

/-- A brace triple `(H, γ_H, T_H)` in a braided monoidal category `C`: a Hopf object `H` with
invertible antipode `λ_H`, a coalgebra morphism `gamma : X ⊗ X ⟶ X`, and an isomorphism
`braceAntipode : X ⟶ X` satisfying axioms (i)–(vi.5). -/
structure BraceTriple (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : Type (max u v) where
  /-- The underlying object in `C`. -/
  X : C
  /-- The underlying Hopf algebra structure `(H, η_H, μ_H, ε_H, δ_H, λ_H)`. -/
  hopf : HopfObj X
  /-- The action-like morphism `γ_H : H ⊗ H ⟶ H`. -/
  gamma : X ⊗ X ⟶ X
  /-- The automorphism `T_H : H ⟶ H` (which becomes the second antipode). -/
  braceAntipode : X ⟶ X
  /-- Standing assumption on `H`: the antipode `λ_H` is an isomorphism in `C`. -/
  isIso_antipode : IsIso hopf.antipode
  /-- Condition (i): `(γ ⊗ H) ∘ (H ⊗ c) ∘ (δ ⊗ H) = (γ ⊗ H) ∘ (H ⊗ c) ∘ ((c ∘ δ) ⊗ H)`. -/
  gamma_braiding_comul :
    hopf.comul ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ gamma ▷ X =
      (hopf.comul ≫ (β_ X X).hom) ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫
        (α_ X X X).inv ≫ gamma ▷ X
  /-- Condition (ii): `γ_H` is a coalgebra morphism (`(ii.1)` and `(ii.2)`). -/
  isComonHom_gamma :
    let _ : ComonObj X := hopf.toComonObj
    IsComonHom gamma
  /-- Condition (iii): `γ ∘ (H ⊗ μ) = μ ∘ (γ ⊗ γ) ∘ (H ⊗ c ⊗ H) ∘ (δ ⊗ H ⊗ H)`. -/
  gamma_mul :
    X ◁ hopf.mul ≫ gamma =
      hopf.comul ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ (gamma ⊗ₘ gamma) ≫ hopf.mul
  /-- Condition (iv): `γ ∘ (H ⊗ γ) = γ ∘ ((μ ∘ (H ⊗ γ) ∘ (δ ⊗ H)) ⊗ H)`. -/
  gamma_gamma :
    X ◁ gamma ≫ gamma =
      (α_ X X X).inv ≫
        (hopf.comul ▷ X ≫ (α_ X X X).hom ≫ X ◁ gamma ≫ hopf.mul) ▷ X ≫ gamma
  /-- Condition (v): `γ ∘ (η ⊗ H) = id_H`. -/
  one_gamma : hopf.one ▷ X ≫ gamma = (λ_ X).hom
  /-- Condition (vi): `T_H` is an isomorphism in `C`. -/
  isIso_braceAntipode : IsIso braceAntipode
  /-- Condition (vi.1): `δ ∘ T_H = c ∘ (T_H ⊗ T_H) ∘ δ`. -/
  braceAntipode_comul :
    braceAntipode ≫ hopf.comul =
      hopf.comul ≫ (braceAntipode ⊗ₘ braceAntipode) ≫ (β_ X X).hom
  /-- Condition (vi.2): `ε ∘ T_H = ε`. -/
  braceAntipode_counit : braceAntipode ≫ hopf.counit = hopf.counit
  /-- Condition (vi.3): `μ ∘ (H ⊗ γ) ∘ ((δ ∘ T_H) ⊗ H) = μ ∘ (H ⊗ γ) ∘ (((T_H ⊗ T_H) ∘ δ) ⊗ H)`. -/
  mul_gamma_braceAntipode_comul :
    (braceAntipode ≫ hopf.comul) ▷ X ≫ (α_ X X X).hom ≫ X ◁ gamma ≫ hopf.mul =
      (hopf.comul ≫ (braceAntipode ⊗ₘ braceAntipode)) ▷ X ≫
        (α_ X X X).hom ≫ X ◁ gamma ≫ hopf.mul
  /-- Condition (vi.4): `γ ∘ (H ⊗ T_H) ∘ δ = λ_H`. -/
  comul_whiskerLeft_braceAntipode_gamma :
    hopf.comul ≫ X ◁ braceAntipode ≫ gamma = hopf.antipode
  /-- Condition (vi.5): `γ ∘ (T_H ⊗ H) ∘ δ = λ_H⁻¹ ∘ T_H`. -/
  comul_whiskerRight_braceAntipode_gamma :
    hopf.comul ≫ braceAntipode ▷ X ≫ gamma =
      braceAntipode ≫ @inv C _ X X hopf.antipode isIso_antipode

namespace BraceTriple

section BasicAPI

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Extensionality for `BraceTriple C` when the underlying object and data fields match. -/
theorem ext_of_heq {H B : BraceTriple C} (hX : H.X = B.X) (hhopf : H.hopf ≍ B.hopf)
    (hγ : H.gamma ≍ B.gamma) (hT : H.braceAntipode ≍ B.braceAntipode) : H = B := by
  cases H; cases B; cases hX; cases hhopf; cases hγ; cases hT; rfl

/-- Condition (ii.1): `δ_H ∘ γ_H = (γ_H ⊗ γ_H) ∘ tensorμ ∘ (δ_H ⊗ δ_H)`. -/
@[reassoc]
theorem gamma_comul (H : BraceTriple C) :
    H.gamma ≫ H.hopf.comul =
      (H.hopf.comul ⊗ₘ H.hopf.comul) ≫ tensorμ H.X H.X H.X H.X ≫ (H.gamma ⊗ₘ H.gamma) := by
  let hC : ComonObj H.X := H.hopf.toComonObj
  have hγ : @IsComonHom C _ _ (H.X ⊗ H.X) H.X _ hC H.gamma := H.isComonHom_gamma
  have hc := @IsComonHom.hom_comul C _ _ (H.X ⊗ H.X) H.X _ hC H.gamma hγ
  rwa [@Comon.tensorObj_comul C _ _ _ H.X H.X hC hC, Category.assoc] at hc

/-- Condition (ii.2): `ε_H ∘ γ_H = (ε_H ⊗ ε_H) ≫ λ_`. -/
@[reassoc]
theorem gamma_counit (H : BraceTriple C) :
    H.gamma ≫ H.hopf.counit = (H.hopf.counit ⊗ₘ H.hopf.counit) ≫ (λ_ (𝟙_ C)).hom := by
  let hC : ComonObj H.X := H.hopf.toComonObj
  have hγ : @IsComonHom C _ _ (H.X ⊗ H.X) H.X _ hC H.gamma := H.isComonHom_gamma
  have hc := @IsComonHom.hom_counit C _ _ (H.X ⊗ H.X) H.X _ hC H.gamma hγ
  rwa [@Comon.tensorObj_counit C _ _ _ H.X H.X hC hC] at hc

/-- The modified multiplication `μ_H^{BT} := μ_H ∘ (H ⊗ γ_H) ∘ (δ_H ⊗ H)` associated to a brace
triple `H`. -/
def mulBT (H : BraceTriple C) : H.X ⊗ H.X ⟶ H.X :=
  H.hopf.comul ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ H.hopf.mul

/-- Unfolding lemma for `BraceTriple.mulBT`. -/
lemma mulBT_def (H : BraceTriple C) :
    H.mulBT = H.hopf.comul ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ H.hopf.mul := by
  rfl

/-- A morphism of brace triples `f : H ⟶ B` is a Hopf algebra morphism intertwining `gamma`. -/
@[ext]
structure Hom (H B : BraceTriple C) : Type v where
  /-- The underlying morphism in `C`. -/
  hom : H.X ⟶ B.X
  /-- `hom` is a Hopf algebra (bialgebra) morphism. -/
  isBimonHom :
    let _ : BimonObj H.X := H.hopf.toBimonObj
    let _ : BimonObj B.X := B.hopf.toBimonObj
    IsBimonHom hom
  /-- Compatibility with `gamma`: `γ_H ≫ f = (f ⊗ₘ f) ≫ γ_B`. -/
  gamma_hom : H.gamma ≫ hom = (hom ⊗ₘ hom) ≫ B.gamma

attribute [reassoc] Hom.gamma_hom

/-- Category structure on `BraceTriple C` (`\sf{BT}`). -/
instance instCategory : Category.{v} (BraceTriple C) where
  Hom := Hom
  id H :=
    { hom := 𝟙 H.X
      isBimonHom := by
        let _ : BimonObj H.X := H.hopf.toBimonObj
        exact { toIsMonHom := inferInstance, toIsComonHom := inferInstance }
      gamma_hom := by simp }
  comp {H B K} f g :=
    { hom := f.hom ≫ g.hom
      isBimonHom := by
        let _ : BimonObj H.X := H.hopf.toBimonObj
        let _ : BimonObj B.X := B.hopf.toBimonObj
        let _ : BimonObj K.X := K.hopf.toBimonObj
        let _ : IsBimonHom f.hom := f.isBimonHom
        let _ : IsBimonHom g.hom := g.isBimonHom
        exact { toIsMonHom := inferInstance, toIsComonHom := inferInstance }
      gamma_hom := by
        rw [← Category.assoc, f.gamma_hom, Category.assoc, g.gamma_hom,
          tensorHom_comp_tensorHom_assoc] }

@[simp]
lemma id_hom (H : BraceTriple C) : (𝟙 H : H ⟶ H).hom = 𝟙 H.X := by rfl

@[simp, reassoc]
lemma comp_hom {H B K : BraceTriple C} (f : H ⟶ B) (g : B ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := by rfl

@[ext]
lemma hom_ext {H B : BraceTriple C} {f g : H ⟶ B} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- Underlying morphism of `eqToHom` in `BraceTriple C`. -/
lemma eqToHom_hom {H B : BraceTriple C} (h : H = B) :
    (eqToHom h).hom = eqToHom (congrArg BraceTriple.X h) := by
  cases h; simp

/-- A brace triple `H` is cocommutative if its underlying Hopf algebra is cocommutative. -/
def isCocommutative (H : BraceTriple C) : Prop :=
  @IsCommComonObj C _ _ _ H.X H.hopf.toComonObj

@[simp]
lemma isCocommutative_iff (H : BraceTriple C) :
    H.isCocommutative ↔ @IsCommComonObj C _ _ _ H.X H.hopf.toComonObj := by rfl

/-- A brace triple `H` is finite if its underlying object `H.X` is finite (`HasLeftDual`). -/
def isFinite (H : BraceTriple C) : Prop :=
  IsFiniteObj H.X

@[simp]
lemma isFinite_iff (H : BraceTriple C) : H.isFinite ↔ IsFiniteObj H.X := by rfl

/-- Predicate selecting finite cocommutative brace triples. -/
def isFiniteCocommutative (H : BraceTriple C) : Prop :=
  H.isCocommutative ∧ H.isFinite

@[simp]
lemma isFiniteCocommutative_iff (H : BraceTriple C) :
    H.isFiniteCocommutative ↔ H.isCocommutative ∧ H.isFinite := by rfl

end BasicAPI

/-- `ObjectProperty` for cocommutative brace triples. -/
def isCocommutativeProp (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : ObjectProperty (BraceTriple C) :=
  isCocommutative

/-- `ObjectProperty` for finite brace triples. -/
def isFiniteProp (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : ObjectProperty (BraceTriple C) :=
  isFinite

/-- `ObjectProperty` for finite cocommutative brace triples. -/
def isFiniteCocommutativeProp (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : ObjectProperty (BraceTriple C) :=
  isFiniteCocommutative

section PropApply

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

@[simp]
lemma isCocommutativeProp_apply (H : BraceTriple C) :
    isCocommutativeProp C H ↔ H.isCocommutative := by rfl

@[simp]
lemma isFiniteProp_apply (H : BraceTriple C) :
    isFiniteProp C H ↔ H.isFinite := by rfl

@[simp]
lemma isFiniteCocommutativeProp_apply (H : BraceTriple C) :
    isFiniteCocommutativeProp C H ↔ H.isFiniteCocommutative := by rfl

end PropApply

end BraceTriple

/-- The full subcategory `\sf{cocBT}` of cocommutative brace triples in `C`. -/
abbrev CocBraceTriple (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : Type (max u v) :=
  (BraceTriple.isCocommutativeProp C).FullSubcategory

/-- The full subcategory `\sf{BT^f}` of finite brace triples in `C`. -/
abbrev BraceTripleFinite (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : Type (max u v) :=
  (BraceTriple.isFiniteProp C).FullSubcategory

/-- The full subcategory `\sf{cocBT^f}` of finite cocommutative brace triples in `C`. -/
abbrev CocBraceTripleFinite (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : Type (max u v) :=
  (BraceTriple.isFiniteCocommutativeProp C).FullSubcategory

end Papers.arxiv_2311_05235
