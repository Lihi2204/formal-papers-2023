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

public import Papers.arxiv_2311_05233.Preliminaries
import PaperLib.CategoryTheory.Monoidal.Convolution

/-!
# Hopf Braces in a Braided Monoidal Category

Formalizes Section 2 (Hopf brace definitions and core identities) of `arXiv:2311.05233`: Hopf
braces, their morphisms and category `HBr`, the trivial-brace functor `Hopf C ⥤ HopfBrace C`, the
unit coincidence `η₁ = η₂`, the reconstruction `μ₂` from `μ₁` and `Γ_{H₁}`, the antipode
compatibility (`agv1`), and the `Γ_{H₁}` left `H₂`-module structure on `H`.

## Main declarations
- `HopfBrace`, `HopfBraceHom`, `toHopfBraceFunctor`: Hopf braces, morphisms, and `H' : Hopf ⥤ HBr`.
- `HopfBrace.gamma`, `HopfBrace.gamma'`: left actions `Γ_{H₁}` and `Γ'_{H₁}`.
- `HopfBrace.one₁_eq_one₂`, `HopfBrace.gamma_comp_antipode₁`, `HopfBrace.mul₂_eq_gamma`:
  identities (`η₁ = η₂`, `agv1`, `eb2`).
- `HopfBrace.gammaModObj`: left `H₂`-module structure `(H, Γ_{H₁})`.

## Source correspondence
- `main.tex` Section 2, lines 342–400 (`H-brace`, `agv1`, `eb2`).

## Formalization Notes
None.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2311_05233

open CategoryTheory MonoidalCategory BraidedCategory
open scoped MonObj ComonObj HopfObj

section Definitions

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- A Hopf brace in a braided monoidal category `C`: two Hopf algebra structures `H₁` and `H₂`
on the same object `X` sharing a common coalgebra structure and satisfying the Hopf brace
compatibility condition. -/
structure HopfBrace where
  /-- Underlying object in `C`. -/
  X : C
  /-- First Hopf algebra structure `H₁`. -/
  hopf₁ : HopfObj X
  /-- Second Hopf algebra structure `H₂`. -/
  hopf₂ : HopfObj X
  /-- Common coalgebra structure shared by `H₁` and `H₂`. -/
  comon_eq : hopf₁.toComonObj = hopf₂.toComonObj
  /-- Hopf brace compatibility identity. -/
  brace_compat :
    let := hopf₁.toComonObj
    X ◁ hopf₁.mul ≫ hopf₂.mul =
      Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X ≫
        (hopf₂.mul ⊗ₘ
          (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ (hopf₁.antipode ⊗ₘ hopf₂.mul) ≫ hopf₁.mul)) ≫
        hopf₁.mul

variable {C}

namespace HopfBrace

/-- First Hopf algebra `H₁` of a Hopf brace `ℍ` as an object of `Hopf C`. -/
def H₁ (ℍ : HopfBrace C) : Hopf C :=
  let := ℍ.hopf₁
  ⟨ℍ.X⟩

/-- Second Hopf algebra `H₂` of a Hopf brace `ℍ` as an object of `Hopf C`. -/
def H₂ (ℍ : HopfBrace C) : Hopf C :=
  let := ℍ.hopf₂
  ⟨ℍ.X⟩

/-- Shared counit `ε_H` of a Hopf brace `ℍ`. -/
abbrev counit (ℍ : HopfBrace C) : ℍ.X ⟶ 𝟙_ C :=
  let := ℍ.hopf₁.toComonObj
  ε[ℍ.X]

/-- Shared comultiplication `δ_H` of a Hopf brace `ℍ`. -/
abbrev comul (ℍ : HopfBrace C) : ℍ.X ⟶ ℍ.X ⊗ ℍ.X :=
  let := ℍ.hopf₁.toComonObj
  Δ[ℍ.X]

/-- First unit `η₁ : 𝟙_ C ⟶ H` of a Hopf brace `ℍ`. -/
abbrev one₁ (ℍ : HopfBrace C) : 𝟙_ C ⟶ ℍ.X := ℍ.hopf₁.one

/-- First multiplication `μ₁ : H ⊗ H ⟶ H` of a Hopf brace `ℍ`. -/
abbrev mul₁ (ℍ : HopfBrace C) : ℍ.X ⊗ ℍ.X ⟶ ℍ.X := ℍ.hopf₁.mul

/-- First antipode `λ₁ : H ⟶ H` of a Hopf brace `ℍ`. -/
abbrev antipode₁ (ℍ : HopfBrace C) : ℍ.X ⟶ ℍ.X := ℍ.hopf₁.antipode

/-- Second unit `η₂ : 𝟙_ C ⟶ H` of a Hopf brace `ℍ`. -/
abbrev one₂ (ℍ : HopfBrace C) : 𝟙_ C ⟶ ℍ.X := ℍ.hopf₂.one

/-- Second multiplication `μ₂ : H ⊗ H ⟶ H` of a Hopf brace `ℍ`. -/
abbrev mul₂ (ℍ : HopfBrace C) : ℍ.X ⊗ ℍ.X ⟶ ℍ.X := ℍ.hopf₂.mul

/-- Second antipode `λ₂ : H ⟶ H` of a Hopf brace `ℍ`. -/
abbrev antipode₂ (ℍ : HopfBrace C) : ℍ.X ⟶ ℍ.X := ℍ.hopf₂.antipode

/-- Canonical left action `Γ_{H₁} = μ₁ ∘ (λ₁ ⊗ μ₂) ∘ (δ ⊗ H)`. -/
def gamma (ℍ : HopfBrace C) : ℍ.X ⊗ ℍ.X ⟶ ℍ.X :=
  ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁

/-- Definitional unfolding of `HopfBrace.gamma`. -/
lemma gamma_def (ℍ : HopfBrace C) :
    ℍ.gamma = ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁ := rfl

/-- Hopf brace compatibility restated in terms of `ℍ.gamma`. -/
lemma brace_compat_eq (ℍ : HopfBrace C) :
    ℍ.X ◁ ℍ.mul₁ ≫ ℍ.mul₂ =
      ℍ.comul ▷ (ℍ.X ⊗ ℍ.X) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.mul₂ ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁ :=
  ℍ.brace_compat

/-- Alternative left action `Γ'_{H₁} = μ₁ ∘ (μ₂ ⊗ λ₁) ∘ (H ⊗ c_{H,H}) ∘ (δ ⊗ H)`. -/
def gamma' (ℍ : HopfBrace C) : ℍ.X ⊗ ℍ.X ⟶ ℍ.X :=
  ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
    (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁

/-- Definitional unfolding of `HopfBrace.gamma'`. -/
lemma gamma'_def (ℍ : HopfBrace C) :
    ℍ.gamma' =
      ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
        (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁ := rfl

/-- Cocommutativity predicate on a Hopf brace `ℍ`. -/
def IsCocomm (ℍ : HopfBrace C) : Prop :=
  let := ℍ.hopf₁.toComonObj
  IsCommComonObj ℍ.X

/-- Unfolding lemma for `HopfBrace.IsCocomm`. -/
lemma isCocomm_iff (ℍ : HopfBrace C) :
    ℍ.IsCocomm ↔ ℍ.comul ≫ (β_ ℍ.X ℍ.X).hom = ℍ.comul :=
  ⟨fun h ↦ @IsCommComonObj.comul_comm C _ _ _ ℍ.X ℍ.hopf₁.toComonObj h,
    fun h ↦ let := ℍ.hopf₁.toComonObj; ⟨h⟩⟩

/-- Compatibility of the counit of `hopf₂` with the shared counit `ℍ.counit`. -/
lemma counit₂_eq (ℍ : HopfBrace C) :
    @ComonObj.counit C _ _ ℍ.X ℍ.hopf₂.toComonObj = ℍ.counit :=
  congrArg (@ComonObj.counit C _ _ ℍ.X) ℍ.comon_eq.symm

/-- Compatibility of the comultiplication of `hopf₂` with the shared comultiplication `ℍ.comul`. -/
lemma comul₂_eq (ℍ : HopfBrace C) :
    @ComonObj.comul C _ _ ℍ.X ℍ.hopf₂.toComonObj = ℍ.comul :=
  congrArg (@ComonObj.comul C _ _ ℍ.X) ℍ.comon_eq.symm

private lemma isComonHom_mul_congr {X : C} (c₁ : ComonObj X) [BimonObj X]
    (hc : c₁ = ‹BimonObj X›.toComonObj) :
    let := c₁
    IsComonHom μ[X] := by
  subst hc
  exact isComonHom_mul X

/-- The second multiplication `ℍ.mul₂` is a comonoid morphism for the shared coalgebra. -/
lemma isComonHom_mul₂ (ℍ : HopfBrace C) :
    let := ℍ.hopf₁.toComonObj
    IsComonHom ℍ.mul₂ :=
  let := ℍ.hopf₂.toBimonObj
  isComonHom_mul_congr ℍ.hopf₁.toComonObj ℍ.comon_eq

end HopfBrace

/-- A morphism of Hopf braces `ℍ ⟶ 𝔹` is a morphism `hom : ℍ.X ⟶ 𝔹.X` that is a bialgebra
(hence Hopf algebra) morphism with respect to both Hopf structures. -/
@[ext]
structure HopfBraceHom (ℍ 𝔹 : HopfBrace C) where
  /-- Underlying morphism in `C`. -/
  hom : ℍ.X ⟶ 𝔹.X
  /-- `hom` is a bialgebra morphism `ℍ.H₁ ⟶ 𝔹.H₁`. -/
  isBimonHom₁ :
    let := ℍ.hopf₁.toBimonObj
    let := 𝔹.hopf₁.toBimonObj
    IsBimonHom hom
  /-- `hom` is a bialgebra morphism `ℍ.H₂ ⟶ 𝔹.H₂`. -/
  isBimonHom₂ :
    let := ℍ.hopf₂.toBimonObj
    let := 𝔹.hopf₂.toBimonObj
    IsBimonHom hom

namespace HopfBraceHom

/-- Identity morphism on a Hopf brace `ℍ`. -/
def id (ℍ : HopfBrace C) : HopfBraceHom ℍ ℍ where
  hom := 𝟙 ℍ.X
  isBimonHom₁ := let := ℍ.hopf₁.toBimonObj; ⟨⟩
  isBimonHom₂ := let := ℍ.hopf₂.toBimonObj; ⟨⟩

/-- Composition of Hopf brace morphisms. -/
def comp {ℍ₁ ℍ₂ ℍ₃ : HopfBrace C} (f : HopfBraceHom ℍ₁ ℍ₂) (g : HopfBraceHom ℍ₂ ℍ₃) :
    HopfBraceHom ℍ₁ ℍ₃ where
  hom := f.hom ≫ g.hom
  isBimonHom₁ :=
    let := ℍ₁.hopf₁.toBimonObj
    let := ℍ₂.hopf₁.toBimonObj
    let := ℍ₃.hopf₁.toBimonObj
    have := f.isBimonHom₁
    have := g.isBimonHom₁
    ⟨⟩
  isBimonHom₂ :=
    let := ℍ₁.hopf₂.toBimonObj
    let := ℍ₂.hopf₂.toBimonObj
    let := ℍ₃.hopf₂.toBimonObj
    have := f.isBimonHom₂
    have := g.isBimonHom₂
    ⟨⟩

end HopfBraceHom

/-- Category `HBr` of Hopf braces in `C`. -/
instance : Category (HopfBrace C) where
  Hom := HopfBraceHom
  id := HopfBraceHom.id
  comp := HopfBraceHom.comp
  id_comp f := by ext; exact Category.id_comp f.hom
  comp_id f := by ext; exact Category.comp_id f.hom
  assoc f g h := by ext; exact Category.assoc f.hom g.hom h.hom

namespace HopfBraceHom

/-- Extensionality for morphisms in `HopfBrace C`. -/
@[ext]
lemma hom_ext {ℍ 𝔹 : HopfBrace C} {f g : ℍ ⟶ 𝔹} (h : f.hom = g.hom) : f = g :=
  HopfBraceHom.ext h

@[simp]
lemma id_hom' (ℍ : HopfBrace C) : (𝟙 ℍ : ℍ ⟶ ℍ).hom = 𝟙 ℍ.X := rfl

@[simp]
lemma comp_hom' {ℍ₁ ℍ₂ ℍ₃ : HopfBrace C} (f : ℍ₁ ⟶ ℍ₂) (g : ℍ₂ ⟶ ℍ₃) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- A Hopf brace morphism `f : ℍ ⟶ 𝔹` induces a morphism `ℍ.H₁ ⟶ 𝔹.H₁` in `Hopf C`. -/
def toHopfHom₁ {ℍ 𝔹 : HopfBrace C} (f : ℍ ⟶ 𝔹) : ℍ.H₁ ⟶ 𝔹.H₁ :=
  let := ℍ.hopf₁.toBimonObj
  let := 𝔹.hopf₁.toBimonObj
  have h1 := f.isBimonHom₁
  let := ℍ.H₁.toBimon.comon
  let := 𝔹.H₁.toBimon.comon
  InducedCategory.homMk
    (Comon.Hom.mk' (M := ℍ.H₁.toBimon) (N := 𝔹.H₁.toBimon)
      { hom := f.hom, isMonHom_hom := h1.toIsMonHom }
      (Mon.Hom.ext h1.toIsComonHom.hom_counit)
      (Mon.Hom.ext h1.toIsComonHom.hom_comul))

/-- A Hopf brace morphism `f : ℍ ⟶ 𝔹` induces a morphism `ℍ.H₂ ⟶ 𝔹.H₂` in `Hopf C`. -/
def toHopfHom₂ {ℍ 𝔹 : HopfBrace C} (f : ℍ ⟶ 𝔹) : ℍ.H₂ ⟶ 𝔹.H₂ :=
  let := ℍ.hopf₂.toBimonObj
  let := 𝔹.hopf₂.toBimonObj
  have h2 := f.isBimonHom₂
  let := ℍ.H₂.toBimon.comon
  let := 𝔹.H₂.toBimon.comon
  InducedCategory.homMk
    (Comon.Hom.mk' (M := ℍ.H₂.toBimon) (N := 𝔹.H₂.toBimon)
      { hom := f.hom, isMonHom_hom := h2.toIsMonHom }
      (Mon.Hom.ext h2.toIsComonHom.hom_counit)
      (Mon.Hom.ext h2.toIsComonHom.hom_comul))

/-- A Hopf brace morphism intertwines the antipodes `λ₁`. -/
lemma hom_antipode₁ {ℍ 𝔹 : HopfBrace C} (f : ℍ ⟶ 𝔹) :
    f.hom ≫ 𝔹.antipode₁ = ℍ.antipode₁ ≫ f.hom :=
  let := ℍ.hopf₁
  let := 𝔹.hopf₁
  have := f.isBimonHom₁
  HopfObj.hom_antipode f.hom

/-- A Hopf brace morphism intertwines the antipodes `λ₂`. -/
lemma hom_antipode₂ {ℍ 𝔹 : HopfBrace C} (f : ℍ ⟶ 𝔹) :
    f.hom ≫ 𝔹.antipode₂ = ℍ.antipode₂ ≫ f.hom :=
  let := ℍ.hopf₂
  let := 𝔹.hopf₂
  have := f.isBimonHom₂
  HopfObj.hom_antipode f.hom

/-- A Hopf brace morphism intertwines the left actions `Γ_{H₁}`. -/
@[reassoc]
lemma hom_gamma {ℍ 𝔹 : HopfBrace C} (f : ℍ ⟶ 𝔹) :
    (f.hom ⊗ₘ f.hom) ≫ 𝔹.gamma = ℍ.gamma ≫ f.hom := by
  let := ℍ.hopf₁.toBimonObj
  let := 𝔹.hopf₁.toBimonObj
  have h1 := f.isBimonHom₁
  have h2 := f.isBimonHom₂
  have hc : f.hom ≫ 𝔹.comul = ℍ.comul ≫ (f.hom ⊗ₘ f.hom) := h1.toIsComonHom.hom_comul
  have hm₁ : ℍ.mul₁ ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ 𝔹.mul₁ := h1.toIsMonHom.mul_hom
  have hm₂ : ℍ.mul₂ ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ 𝔹.mul₂ :=
    let := ℍ.hopf₂.toBimonObj
    let := 𝔹.hopf₂.toBimonObj
    h2.toIsMonHom.mul_hom
  dsimp only [HopfBrace.gamma]
  calc
    (f.hom ⊗ₘ f.hom) ≫ 𝔹.comul ▷ 𝔹.X ≫ (α_ 𝔹.X 𝔹.X 𝔹.X).hom ≫
        (𝔹.antipode₁ ⊗ₘ 𝔹.mul₂) ≫ 𝔹.mul₁ =
      (ℍ.X ◁ f.hom ≫ f.hom ▷ 𝔹.X) ≫ 𝔹.comul ▷ 𝔹.X ≫ (α_ 𝔹.X 𝔹.X 𝔹.X).hom ≫
        (𝔹.antipode₁ ⊗ₘ 𝔹.mul₂) ≫ 𝔹.mul₁ := by
      rw [tensorHom_def']
    _ = ℍ.X ◁ f.hom ≫ (ℍ.comul ▷ 𝔹.X ≫ (f.hom ⊗ₘ f.hom) ▷ 𝔹.X) ≫
          (α_ 𝔹.X 𝔹.X 𝔹.X).hom ≫ (𝔹.antipode₁ ⊗ₘ 𝔹.mul₂) ≫ 𝔹.mul₁ := by
      simp only [Category.assoc]
      rw [← comp_whiskerRight_assoc, hc, comp_whiskerRight_assoc]
    _ = ℍ.comul ▷ ℍ.X ≫ ((ℍ.X ⊗ ℍ.X) ◁ f.hom ≫ (f.hom ⊗ₘ f.hom) ▷ 𝔹.X) ≫
          (α_ 𝔹.X 𝔹.X 𝔹.X).hom ≫ (𝔹.antipode₁ ⊗ₘ 𝔹.mul₂) ≫ 𝔹.mul₁ := by
      simp only [Category.assoc, ← whisker_exchange_assoc]
    _ = ℍ.comul ▷ ℍ.X ≫ ((f.hom ⊗ₘ f.hom) ⊗ₘ f.hom) ≫ (α_ 𝔹.X 𝔹.X 𝔹.X).hom ≫
          (𝔹.antipode₁ ⊗ₘ 𝔹.mul₂) ≫ 𝔹.mul₁ := by
      rw [← tensorHom_def']
    _ = ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
          ((f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) ≫ (𝔹.antipode₁ ⊗ₘ 𝔹.mul₂)) ≫ 𝔹.mul₁ := by
      rw [associator_naturality_assoc]
      simp only [Category.assoc]
    _ = ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫
          (f.hom ⊗ₘ f.hom) ≫ 𝔹.mul₁ := by
      rw [tensorHom_comp_tensorHom, hom_antipode₁ f, ← hm₂,
        ← tensorHom_comp_tensorHom_assoc]
    _ = (ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ≫
          f.hom := by
      rw [← hm₁]; simp only [Category.assoc]

/-- A Hopf brace morphism intertwines the alternative left actions `Γ'_{H₁}`. -/
@[reassoc]
lemma hom_gamma' {ℍ 𝔹 : HopfBrace C} (f : ℍ ⟶ 𝔹) :
    (f.hom ⊗ₘ f.hom) ≫ 𝔹.gamma' = ℍ.gamma' ≫ f.hom := by
  let := ℍ.hopf₁.toBimonObj
  let := 𝔹.hopf₁.toBimonObj
  have h1 := f.isBimonHom₁
  have h2 := f.isBimonHom₂
  have hc : f.hom ≫ 𝔹.comul = ℍ.comul ≫ (f.hom ⊗ₘ f.hom) := h1.toIsComonHom.hom_comul
  have hm₁ : ℍ.mul₁ ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ 𝔹.mul₁ := h1.toIsMonHom.mul_hom
  have hm₂ : ℍ.mul₂ ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ 𝔹.mul₂ :=
    let := ℍ.hopf₂.toBimonObj
    let := 𝔹.hopf₂.toBimonObj
    h2.toIsMonHom.mul_hom
  have hb : (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) ≫ 𝔹.X ◁ (β_ 𝔹.X 𝔹.X).hom =
      ℍ.X ◁ (β_ ℍ.X ℍ.X).hom ≫ (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) := by
    calc
      (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) ≫ 𝔹.X ◁ (β_ 𝔹.X 𝔹.X).hom =
          (f.hom ⊗ₘ ((f.hom ⊗ₘ f.hom) ≫ (β_ 𝔹.X 𝔹.X).hom)) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      _ = (f.hom ⊗ₘ ((β_ ℍ.X ℍ.X).hom ≫ (f.hom ⊗ₘ f.hom))) := by
        rw [BraidedCategory.braiding_naturality]
      _ = ℍ.X ◁ (β_ ℍ.X ℍ.X).hom ≫ (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  dsimp only [HopfBrace.gamma']
  calc
    (f.hom ⊗ₘ f.hom) ≫ 𝔹.comul ▷ 𝔹.X ≫ (α_ 𝔹.X 𝔹.X 𝔹.X).hom ≫
        (𝔹.X ◁ (β_ 𝔹.X 𝔹.X).hom) ≫ (α_ 𝔹.X 𝔹.X 𝔹.X).inv ≫
        (𝔹.mul₂ ⊗ₘ 𝔹.antipode₁) ≫ 𝔹.mul₁ =
      (ℍ.X ◁ f.hom ≫ f.hom ▷ 𝔹.X) ≫ 𝔹.comul ▷ 𝔹.X ≫ (α_ 𝔹.X 𝔹.X 𝔹.X).hom ≫
        (𝔹.X ◁ (β_ 𝔹.X 𝔹.X).hom) ≫ (α_ 𝔹.X 𝔹.X 𝔹.X).inv ≫
        (𝔹.mul₂ ⊗ₘ 𝔹.antipode₁) ≫ 𝔹.mul₁ := by
      rw [tensorHom_def']
    _ = ℍ.comul ▷ ℍ.X ≫ ((f.hom ⊗ₘ f.hom) ⊗ₘ f.hom) ≫ (α_ 𝔹.X 𝔹.X 𝔹.X).hom ≫
          (𝔹.X ◁ (β_ 𝔹.X 𝔹.X).hom) ≫ (α_ 𝔹.X 𝔹.X 𝔹.X).inv ≫
          (𝔹.mul₂ ⊗ₘ 𝔹.antipode₁) ≫ 𝔹.mul₁ := by
      simp only [Category.assoc]
      rw [← comp_whiskerRight_assoc, hc, comp_whiskerRight_assoc, whisker_exchange_assoc,
        ← tensorHom_def'_assoc]
    _ = ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫
          ((f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) ≫ 𝔹.X ◁ (β_ 𝔹.X 𝔹.X).hom) ≫
          (α_ 𝔹.X 𝔹.X 𝔹.X).inv ≫ (𝔹.mul₂ ⊗ₘ 𝔹.antipode₁) ≫ 𝔹.mul₁ := by
      rw [associator_naturality_assoc]
      simp only [Category.assoc]
    _ = ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ ℍ.X ◁ (β_ ℍ.X ℍ.X).hom ≫
          ((f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) ≫ (α_ 𝔹.X 𝔹.X 𝔹.X).inv) ≫
          (𝔹.mul₂ ⊗ₘ 𝔹.antipode₁) ≫ 𝔹.mul₁ := by
      rw [hb]; simp only [Category.assoc]
    _ = ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ ℍ.X ◁ (β_ ℍ.X ℍ.X).hom ≫
          (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (((f.hom ⊗ₘ f.hom) ⊗ₘ f.hom) ≫
          (𝔹.mul₂ ⊗ₘ 𝔹.antipode₁)) ≫ 𝔹.mul₁ := by
      simp only [Category.assoc, associator_inv_naturality_assoc]
    _ = (ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ ℍ.X ◁ (β_ ℍ.X ℍ.X).hom ≫
          (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁) ≫ f.hom := by
      rw [tensorHom_comp_tensorHom, ← hm₂, hom_antipode₁ f, ← tensorHom_comp_tensorHom_assoc]
      simp only [Category.assoc, ← hm₁]

end HopfBraceHom

end Definitions

section TrivialHopfBrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- On a single Hopf algebra `H`, `Γ` reduces to the trivial action `ε[H] ▷ H ≫ (λ_ H).hom`. -/
private lemma gamma_self_eq_trivial (H : C) [HopfObj H] :
    Δ[H] ▷ H ≫ (α_ H H H).hom ≫ (𝒮[H] ⊗ₘ μ[H]) ≫ μ[H] = ε[H] ▷ H ≫ (λ_ H).hom := by
  calc
    Δ[H] ▷ H ≫ (α_ H H H).hom ≫ (𝒮[H] ⊗ₘ μ[H]) ≫ μ[H] =
      Δ[H] ▷ H ≫ (α_ H H H).hom ≫ (𝒮[H] ▷ (H ⊗ H)) ≫ (H ◁ μ[H]) ≫ μ[H] := by
        rw [tensorHom_def]; simp only [Category.assoc]
    _ = Δ[H] ▷ H ≫ (α_ H H H).hom ≫ (𝒮[H] ▷ (H ⊗ H)) ≫ (α_ H H H).inv ≫
          (μ[H] ▷ H) ≫ μ[H] := by
        rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]
    _ = Δ[H] ▷ H ≫ ((𝒮[H] ▷ H) ▷ H) ≫ (μ[H] ▷ H) ≫ μ[H] := by
        rw [associator_inv_naturality_left_assoc, Iso.hom_inv_id_assoc]
    _ = ((Δ[H] ≫ 𝒮[H] ▷ H ≫ μ[H]) ▷ H) ≫ μ[H] := by
        simp only [← comp_whiskerRight_assoc]
    _ = ε[H] ▷ H ≫ (λ_ H).hom := by
        rw [HopfObj.antipode_left, comp_whiskerRight_assoc, MonObj.one_mul]

/-- Trivial Hopf brace `ℍ_{triv}` associated to any Hopf object in `Hopf C`. -/
def trivialBrace (H : Hopf C) : HopfBrace C where
  X := H.X
  hopf₁ := H.hopf
  hopf₂ := H.hopf
  comon_eq := rfl
  brace_compat := by
    dsimp only
    rw [gamma_self_eq_trivial H.X]
    have hnat :
        tensorμ H.X H.X H.X H.X ≫ ((𝟙 H.X ⊗ₘ 𝟙 H.X) ⊗ₘ (ε[H.X] ⊗ₘ 𝟙 H.X)) =
          ((𝟙 H.X ⊗ₘ ε[H.X]) ⊗ₘ (𝟙 H.X ⊗ₘ 𝟙 H.X)) ≫ tensorμ H.X (𝟙_ C) H.X H.X := by
      simpa using (tensorμ_natural (𝟙 H.X) ε[H.X] (𝟙 H.X) (𝟙 H.X)).symm
    have hsplit :
        (μ[H.X] ⊗ₘ (ε[H.X] ▷ H.X ≫ (λ_ H.X).hom)) =
          ((𝟙 H.X ⊗ₘ 𝟙 H.X) ⊗ₘ (ε[H.X] ⊗ₘ 𝟙 H.X)) ≫ (μ[H.X] ⊗ₘ (λ_ H.X).hom) := by
      calc
        μ[H.X] ⊗ₘ (ε[H.X] ▷ H.X ≫ (λ_ H.X).hom) =
            ((𝟙 H.X ⊗ₘ 𝟙 H.X) ≫ μ[H.X]) ⊗ₘ ((ε[H.X] ⊗ₘ 𝟙 H.X) ≫ (λ_ H.X).hom) := by
          rw [id_tensorHom_id, Category.id_comp, tensorHom_id]
        _ = ((𝟙 H.X ⊗ₘ 𝟙 H.X) ⊗ₘ (ε[H.X] ⊗ₘ 𝟙 H.X)) ≫ (μ[H.X] ⊗ₘ (λ_ H.X).hom) :=
          (tensorHom_comp_tensorHom _ _ _ _).symm
    have hunitor :
        (ρ_ H.X).inv ▷ (H.X ⊗ H.X) ≫ tensorμ H.X (𝟙_ C) H.X H.X ≫
            ((H.X ⊗ H.X) ◁ (λ_ H.X).hom) =
          (α_ H.X H.X H.X).inv := by
      dsimp only [tensorμ]
      rw [braiding_tensorUnit_left]
      monoidal
    have hstep :
        (μ[H.X] ⊗ₘ (λ_ H.X).hom) =
          ((H.X ⊗ H.X) ◁ (λ_ H.X).hom) ≫ (μ[H.X] ▷ H.X) := by
      rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
        Category.comp_id]
    have hcounit :
        Δ[H.X] ▷ (H.X ⊗ H.X) ≫ ((𝟙 H.X ⊗ₘ ε[H.X]) ⊗ₘ (𝟙 H.X ⊗ₘ 𝟙 H.X)) =
          (ρ_ H.X).inv ▷ (H.X ⊗ H.X) := by
      rw [id_tensorHom_id, tensorHom_id, id_tensorHom, ← comp_whiskerRight,
        ComonObj.comul_counit]
    calc
      H.X ◁ μ[H.X] ≫ μ[H.X] =
          (α_ H.X H.X H.X).inv ≫ μ[H.X] ▷ H.X ≫ μ[H.X] := by
        rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]
      _ = (ρ_ H.X).inv ▷ (H.X ⊗ H.X) ≫ tensorμ H.X (𝟙_ C) H.X H.X ≫
            ((H.X ⊗ H.X) ◁ (λ_ H.X).hom) ≫ μ[H.X] ▷ H.X ≫ μ[H.X] := by
        rw [reassoc_of% hunitor]
      _ = Δ[H.X] ▷ (H.X ⊗ H.X) ≫ ((𝟙 H.X ⊗ₘ ε[H.X]) ⊗ₘ (𝟙 H.X ⊗ₘ 𝟙 H.X)) ≫
            tensorμ H.X (𝟙_ C) H.X H.X ≫ (μ[H.X] ⊗ₘ (λ_ H.X).hom) ≫ μ[H.X] := by
        rw [← reassoc_of% hstep, ← Category.assoc (Δ[H.X] ▷ (H.X ⊗ H.X)), hcounit]
      _ = Δ[H.X] ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X ≫
            (μ[H.X] ⊗ₘ (ε[H.X] ▷ H.X ≫ (λ_ H.X).hom)) ≫ μ[H.X] := by
        rw [← reassoc_of% hnat, hsplit]; simp only [Category.assoc]

end TrivialHopfBrace

section TrivialHopfBraceFunctor

/-- Functor `H' : Hopf C ⥤ HopfBrace C` sending a Hopf algebra `H` to its trivial Hopf brace. -/
def toHopfBraceFunctor (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C] :
    Hopf C ⥤ HopfBrace C where
  obj H := trivialBrace H
  map {H₁ H₂} f :=
    let := H₁.hopf.toBimonObj
    let := H₂.hopf.toBimonObj
    have hcom : IsComonHom (f.hom.hom.hom : H₁.X ⟶ H₂.X) :=
      { hom_counit := congrArg Mon.Hom.hom f.hom.isComonHom_hom.hom_counit
        hom_comul := congrArg Mon.Hom.hom f.hom.isComonHom_hom.hom_comul }
    have hmon : IsMonHom (f.hom.hom.hom : H₁.X ⟶ H₂.X) := f.hom.hom.isMonHom_hom
    have hb : IsBimonHom (f.hom.hom.hom : H₁.X ⟶ H₂.X) :=
      { toIsMonHom := hmon, toIsComonHom := hcom }
    { hom := f.hom.hom.hom
      isBimonHom₁ := hb
      isBimonHom₂ := hb }
  map_id H := by ext; rfl
  map_comp f g := by ext; rfl

@[simp]
lemma toHopfBraceFunctor_obj {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] (H : Hopf C) :
    (toHopfBraceFunctor C).obj H = trivialBrace H := rfl

@[simp]
lemma toHopfBraceFunctor_map_hom {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] {H₁ H₂ : Hopf C} (f : H₁ ⟶ H₂) :
    ((toHopfBraceFunctor C).map f).hom = f.hom.hom.hom := rfl

end TrivialHopfBraceFunctor

section Properties

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

omit [BraidedCategory C] in
/-- The counit `ε[X] : X ⟶ 𝟙_ C` of any comonoid object is a comonoid morphism. -/
lemma isComonHom_counit (X : C) [ComonObj X] :
    let := ComonObj.instTensorUnit C
    IsComonHom ε[X] :=
  let := ComonObj.instTensorUnit C
  { hom_counit := Category.comp_id ε[X]
    hom_comul := by
      change ε[X] ≫ (λ_ (𝟙_ C)).inv = Δ[X] ≫ (ε[X] ⊗ₘ ε[X])
      rw [tensorHom_def, ComonObj.counit_comul_assoc, leftUnitor_inv_naturality] }

private lemma isComonHom_one_congr {X : C} (c₁ : ComonObj X) [BimonObj X]
    (hc : c₁ = ‹BimonObj X›.toComonObj) :
    let := ComonObj.instTensorUnit C
    let := c₁
    IsComonHom η[X] := by
  subst hc
  exact isComonHom_one X

/-- Comultiplication of `X ⊗ Y` projected onto the first tensor copy of `X` and `Y` on the right. -/
lemma tensor_comul_proj_left (X Y : C) [ComonObj X] [ComonObj Y] :
    (Δ[X] ⊗ₘ Δ[Y]) ≫ tensorμ X X Y Y ≫ ((X ⊗ Y) ◁ ((X ◁ ε[Y]) ≫ (ρ_ X).hom)) =
      Δ[X] ▷ Y ≫ (α_ X X Y).hom ≫ (X ◁ (β_ X Y).hom) ≫ (α_ X Y X).inv := by
  have hnat :
      tensorμ X X Y Y ≫ ((X ⊗ Y) ◁ (X ◁ ε[Y])) =
        ((X ⊗ X) ◁ (Y ◁ ε[Y])) ≫ tensorμ X X Y (𝟙_ C) := by
    simpa [id_tensorHom_id, id_tensorHom] using
      (tensorμ_natural (𝟙 X) (𝟙 X) (𝟙 Y) ε[Y]).symm
  have hR : (α_ Y X (𝟙_ C)).hom ≫ (Y ◁ (ρ_ X).hom) = (ρ_ (Y ⊗ X)).hom := by
    monoidal
  have hL_unitor :
      ((X ⊗ X) ◁ (ρ_ Y).inv) ≫ (α_ X X (Y ⊗ 𝟙_ C)).hom ≫ (X ◁ (α_ X Y (𝟙_ C)).inv) ≫
          (X ◁ (ρ_ (X ⊗ Y)).hom) =
        (α_ X X Y).hom := by
    monoidal
  have hmid :
      ((X ⊗ X) ◁ (ρ_ Y).inv) ≫ tensorμ X X Y (𝟙_ C) ≫ ((X ⊗ Y) ◁ (ρ_ X).hom) =
        (α_ X X Y).hom ≫ (X ◁ (β_ X Y).hom) ≫ (α_ X Y X).inv := by
    dsimp only [tensorμ]
    calc
      ((X ⊗ X) ◁ (ρ_ Y).inv) ≫
          ((α_ X X (Y ⊗ 𝟙_ C)).hom ≫ (X ◁ (α_ X Y (𝟙_ C)).inv) ≫
            (X ◁ (β_ X Y).hom ▷ 𝟙_ C) ≫ (X ◁ (α_ Y X (𝟙_ C)).hom) ≫
            (α_ X Y (X ⊗ 𝟙_ C)).inv) ≫ ((X ⊗ Y) ◁ (ρ_ X).hom) =
        ((X ⊗ X) ◁ (ρ_ Y).inv) ≫ (α_ X X (Y ⊗ 𝟙_ C)).hom ≫ (X ◁ (α_ X Y (𝟙_ C)).inv) ≫
          (X ◁ ((β_ X Y).hom ▷ 𝟙_ C ≫ (α_ Y X (𝟙_ C)).hom ≫ (Y ◁ (ρ_ X).hom))) ≫
          (α_ X Y X).inv := by
        have ha : (α_ X Y (X ⊗ 𝟙_ C)).inv ≫ ((X ⊗ Y) ◁ (ρ_ X).hom) =
            (X ◁ (Y ◁ (ρ_ X).hom)) ≫ (α_ X Y X).inv := by monoidal
        simp only [Category.assoc, ha]
        slice_lhs 4 6 => rw [← whiskerLeft_comp, ← whiskerLeft_comp]
      _ = ((X ⊗ X) ◁ (ρ_ Y).inv) ≫ (α_ X X (Y ⊗ 𝟙_ C)).hom ≫ (X ◁ (α_ X Y (𝟙_ C)).inv) ≫
            (X ◁ ((ρ_ (X ⊗ Y)).hom ≫ (β_ X Y).hom)) ≫ (α_ X Y X).inv := by
        rw [hR, rightUnitor_naturality]
      _ = (α_ X X Y).hom ≫ (X ◁ (β_ X Y).hom) ≫ (α_ X Y X).inv := by
        rw [whiskerLeft_comp, Category.assoc]
        slice_lhs 1 4 => rw [hL_unitor]
        simp only [Category.assoc]
  have hL :
      (Δ[X] ⊗ₘ Δ[Y]) ≫ ((X ⊗ X) ◁ (Y ◁ ε[Y])) =
        Δ[X] ▷ Y ≫ ((X ⊗ X) ◁ (ρ_ Y).inv) := by
    rw [tensorHom_def, Category.assoc, ← whiskerLeft_comp, ComonObj.comul_counit]
  calc
    (Δ[X] ⊗ₘ Δ[Y]) ≫ tensorμ X X Y Y ≫ ((X ⊗ Y) ◁ ((X ◁ ε[Y]) ≫ (ρ_ X).hom)) =
      (Δ[X] ⊗ₘ Δ[Y]) ≫ (tensorμ X X Y Y ≫ ((X ⊗ Y) ◁ (X ◁ ε[Y]))) ≫
        ((X ⊗ Y) ◁ (ρ_ X).hom) := by
      rw [whiskerLeft_comp, Category.assoc]
    _ = ((Δ[X] ⊗ₘ Δ[Y]) ≫ ((X ⊗ X) ◁ (Y ◁ ε[Y]))) ≫ tensorμ X X Y (𝟙_ C) ≫
          ((X ⊗ Y) ◁ (ρ_ X).hom) := by
      rw [hnat]; simp only [Category.assoc]
    _ = Δ[X] ▷ Y ≫ ((X ⊗ X) ◁ (ρ_ Y).inv) ≫ tensorμ X X Y (𝟙_ C) ≫
          ((X ⊗ Y) ◁ (ρ_ X).hom) := by
      rw [hL, Category.assoc]
    _ = Δ[X] ▷ Y ≫ (α_ X X Y).hom ≫ (X ◁ (β_ X Y).hom) ≫ (α_ X Y X).inv := by
      rw [hmid]

/-- Comultiplication of `X ⊗ Y` projected onto `X` on the left tensor copy. -/
lemma tensor_comul_proj_right (X Y : C) [ComonObj X] [ComonObj Y] :
    (Δ[X] ⊗ₘ Δ[Y]) ≫ tensorμ X X Y Y ≫ (((X ◁ ε[Y]) ≫ (ρ_ X).hom) ▷ (X ⊗ Y)) =
      Δ[X] ▷ Y ≫ (α_ X X Y).hom := by
  have hnat :
      tensorμ X X Y Y ≫ ((X ◁ ε[Y]) ▷ (X ⊗ Y)) =
        ((X ⊗ X) ◁ (ε[Y] ▷ Y)) ≫ tensorμ X X (𝟙_ C) Y := by
    simpa [id_tensorHom_id, tensorHom_id, id_tensorHom] using
      (tensorμ_natural (𝟙 X) (𝟙 X) ε[Y] (𝟙 Y)).symm
  have hmid :
      ((X ⊗ X) ◁ (λ_ Y).inv) ≫ tensorμ X X (𝟙_ C) Y ≫ ((ρ_ X).hom ▷ (X ⊗ Y)) =
        (α_ X X Y).hom := by
    dsimp only [tensorμ]
    rw [braiding_tensorUnit_right]
    monoidal
  have hL : (Δ[X] ⊗ₘ Δ[Y]) ≫ ((X ⊗ X) ◁ (ε[Y] ▷ Y)) = Δ[X] ▷ Y ≫ ((X ⊗ X) ◁ (λ_ Y).inv) := by
    rw [tensorHom_def, Category.assoc, ← whiskerLeft_comp, ComonObj.counit_comul]
  rw [comp_whiskerRight]
  slice_lhs 2 3 => rw [hnat]
  simp only [Category.assoc]
  slice_lhs 1 2 => rw [hL]
  simp only [Category.assoc, hmid]

namespace HopfBrace

/-- The two units of a Hopf brace coincide: `η₁ = η₂`. -/
theorem one₁_eq_one₂ (ℍ : HopfBrace C) : ℍ.one₁ = ℍ.one₂ := by
  let := ComonObj.instTensorUnit C
  let := ℍ.hopf₂
  have h_mul_right_one₁ (x : 𝟙_ C ⟶ ℍ.X) :
      (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ ℍ.one₁) ≫ ℍ.mul₁ = x := by
    rw [tensorHom_def, Category.assoc, ℍ.hopf₁.mul_one, rightUnitor_naturality,
      unitors_inv_equal, Iso.inv_hom_id_assoc]
  have h_mul_left_one₁ (x : 𝟙_ C ⟶ ℍ.X) :
      (λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ x) ≫ ℍ.mul₁ = x := by
    rw [tensorHom_def', Category.assoc, ℍ.hopf₁.one_mul, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]
  have h_mul_right_one₂ (x : 𝟙_ C ⟶ ℍ.X) :
      (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ ℍ.one₂) ≫ ℍ.mul₂ = x := by
    rw [tensorHom_def, Category.assoc, ℍ.hopf₂.mul_one, rightUnitor_naturality,
      unitors_inv_equal, Iso.inv_hom_id_assoc]
  have hL :
      (λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₂ ⊗ₘ ℍ.one₁))) ≫
          (ℍ.X ◁ ℍ.mul₁) ≫ ℍ.mul₂ =
        ℍ.one₁ := by
    have hs :
        (ℍ.one₁ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₂ ⊗ₘ ℍ.one₁))) ≫ (ℍ.X ◁ ℍ.mul₁) =
          (ℍ.one₁ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₂ ⊗ₘ ℍ.one₁) ≫ ℍ.mul₁)) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.assoc]
    rw [reassoc_of% hs, h_mul_right_one₁, h_mul_right_one₂]
  have hR_gamma :
      (λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁) ≫ ℍ.gamma =
        (λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁) ≫ ℍ.mul₂ := by
    dsimp only [HopfBrace.gamma]
    have h1 :
        (ℍ.one₁ ⊗ₘ ℍ.one₁) ≫ ℍ.comul ▷ ℍ.X =
          ((ℍ.one₁ ≫ ℍ.comul) ⊗ₘ ℍ.one₁) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have h1' : ℍ.one₁ ≫ ℍ.comul = (λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁) := by
      let := ℍ.hopf₁.toBimonObj
      exact Bimon.one_comul ℍ.X
    have h2 :
        (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁)) ⊗ₘ ℍ.one₁) ≫
            (α_ ℍ.X ℍ.X ℍ.X).hom =
          (λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁))) := by
      have ha :
          (((λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁)) ⊗ₘ ℍ.one₁) =
            ((λ_ (𝟙_ C)).inv ⊗ₘ 𝟙 (𝟙_ C)) ≫ ((ℍ.one₁ ⊗ₘ ℍ.one₁) ⊗ₘ ℍ.one₁) := by
        rw [tensorHom_comp_tensorHom, Category.id_comp]
      have hb :
          (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ (ℍ.one₁ ⊗ₘ (ℍ.one₁ ⊗ₘ ℍ.one₁)) =
            (ℍ.one₁ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁))) := by
        rw [tensorHom_comp_tensorHom, Category.id_comp]
      have hc :
          (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ 𝟙 (𝟙_ C)) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom =
            (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) := by
        monoidal
      rw [ha, Category.assoc, associator_naturality]
      slice_lhs 1 3 => rw [hc]
      rw [Category.assoc, hb]
    have h3 :
        (ℍ.one₁ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁))) ≫ (ℍ.antipode₁ ⊗ₘ ℍ.mul₂) =
          ((ℍ.one₁ ≫ ℍ.antipode₁) ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁) ≫ ℍ.mul₂)) := by
      rw [tensorHom_comp_tensorHom, Category.assoc]
    have h4 : ℍ.one₁ ≫ ℍ.antipode₁ = ℍ.one₁ := by
      let := ℍ.hopf₁
      exact HopfObj.one_antipode ℍ.X
    rw [reassoc_of% h1, h1', reassoc_of% h2, reassoc_of% h3, h4]
    exact h_mul_left_one₁ ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁) ≫ ℍ.mul₂)
  have hR :
      (λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₂ ⊗ₘ ℍ.one₁))) ≫
          (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
            (ℍ.mul₂ ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁) =
        (λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁) ≫ ℍ.mul₂ := by
    have hc1 :
        (ℍ.one₁ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₂ ⊗ₘ ℍ.one₁))) ≫ ℍ.comul ▷ (ℍ.X ⊗ ℍ.X) =
          ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁)) ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₂ ⊗ₘ ℍ.one₁)) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
      congr 1
      let := ℍ.hopf₁.toBimonObj
      exact Bimon.one_comul ℍ.X
    have hc2 :
        (((λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁)) ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₂ ⊗ₘ ℍ.one₁))) ≫
            tensorμ ℍ.X ℍ.X ℍ.X ℍ.X =
          ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ tensorμ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) ≫
            ((ℍ.one₁ ⊗ₘ ℍ.one₂) ⊗ₘ (ℍ.one₁ ⊗ₘ ℍ.one₁)) := by
      rw [← tensorHom_comp_tensorHom_assoc, tensorμ_natural]
    have hc3 :
        (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
            tensorμ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) =
          (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv) := by
      dsimp only [tensorμ]
      rw [braiding_tensorUnit_left]
      monoidal
    have hc4 :
        ((ℍ.one₁ ⊗ₘ ℍ.one₂) ⊗ₘ (ℍ.one₁ ⊗ₘ ℍ.one₁)) ≫ (ℍ.mul₂ ⊗ₘ ℍ.gamma) =
          ((ℍ.one₁ ⊗ₘ ℍ.one₂) ≫ ℍ.mul₂) ⊗ₘ ((ℍ.one₁ ⊗ₘ ℍ.one₁) ≫ ℍ.gamma) :=
      tensorHom_comp_tensorHom _ _ _ _
    rw [reassoc_of% hc1, reassoc_of% hc2, reassoc_of% hc3, reassoc_of% hc4]
    have hc5 :
        ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
            (((ℍ.one₁ ⊗ₘ ℍ.one₂) ≫ ℍ.mul₂) ⊗ₘ ((ℍ.one₁ ⊗ₘ ℍ.one₁) ≫ ℍ.gamma)) =
          ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₂) ≫ ℍ.mul₂) ⊗ₘ
            ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁) ≫ ℍ.gamma) :=
      tensorHom_comp_tensorHom _ _ _ _
    rw [reassoc_of% hc5, h_mul_right_one₂, hR_gamma]
    exact h_mul_left_one₁ ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁) ≫ ℍ.mul₂)
  have hcompat_eq := congrArg
    (fun f ↦ (λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (ℍ.one₂ ⊗ₘ ℍ.one₁))) ≫ f)
    ℍ.brace_compat_eq
  rw [hL, hR] at hcompat_eq
  have hidem :
      Conv.ofHom (M := 𝟙_ C) (N := ℍ.X) ℍ.one₁ * Conv.ofHom ℍ.one₁ = Conv.ofHom ℍ.one₁ := by
    apply Conv.ext
    rw [Conv.asHom_mul_eq_tensorHom, Conv.asHom_ofHom]
    change (λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁) ≫ ℍ.mul₂ = ℍ.one₁
    exact hcompat_eq.symm
  have hcom : IsComonHom ℍ.one₁ :=
    let := ℍ.hopf₁.toBimonObj
    isComonHom_one_congr ℍ.hopf₂.toComonObj ℍ.comon_eq.symm
  have hunit : IsUnit (Conv.ofHom (M := 𝟙_ C) (N := ℍ.X) ℍ.one₁) := by
    have hu : IsUnit (Conv.ofHom (M := ℍ.X) (N := ℍ.X) (𝟙 ℍ.X)) :=
      (Conv.unitOfHopfObj ℍ.X).isUnit
    simpa [Conv.mapLeft_ofHom] using hu.map (Conv.mapLeft ℍ.one₁ ℍ.X)
  obtain ⟨u, hu⟩ := hunit
  have heq_u : u * u = u * 1 := by
    apply Units.ext
    simpa [hu] using hidem
  have heq1 : Conv.ofHom (M := 𝟙_ C) (N := ℍ.X) ℍ.one₁ = 1 := by
    rw [← hu, mul_left_cancel heq_u, Units.val_one]
  have h12 := congrArg Conv.asHom heq1
  rw [Conv.asHom_ofHom, Conv.asHom_one] at h12
  simpa using h12

/-- Compatibility of `Γ_{H₁}` with the antipode `λ₁` (`agv1`). -/
@[reassoc]
theorem gamma_comp_antipode₁ (ℍ : HopfBrace C) :
    (ℍ.X ◁ ℍ.antipode₁) ≫ ℍ.gamma =
      ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
        (α_ ℍ.X ℍ.X ℍ.X).inv ≫ ((ℍ.mul₂ ≫ ℍ.antipode₁) ▷ ℍ.X) ≫ ℍ.mul₁ := by
  let := ℍ.hopf₁
  let := ComonObj.instTensorUnit C
  have hm2c : IsComonHom ℍ.mul₂ := ℍ.isComonHom_mul₂
  let p₁ : ℍ.X ⊗ ℍ.X ⟶ ℍ.X := (ℍ.X ◁ ℍ.counit) ≫ (ρ_ ℍ.X).hom
  let w : (Conv (ℍ.X ⊗ ℍ.X) ℍ.X)ˣ :=
    Units.map (Conv.mapLeft ℍ.mul₂ ℍ.X) (Conv.unitOfHopfObj ℍ.X)
  have hw_val : (w : Conv (ℍ.X ⊗ ℍ.X) ℍ.X) = Conv.ofHom ℍ.mul₂ := by
    apply Conv.ext
    change Conv.asHom (Conv.mapLeft ℍ.mul₂ ℍ.X (Conv.unitOfHopfObj ℍ.X).val) = ℍ.mul₂
    rw [Conv.asHom_mapLeft]
    exact Category.comp_id _
  have hw_inv : ((w⁻¹ : (Conv (ℍ.X ⊗ ℍ.X) ℍ.X)ˣ) : Conv (ℍ.X ⊗ ℍ.X) ℍ.X) =
      Conv.ofHom (ℍ.mul₂ ≫ ℍ.antipode₁) := by
    apply Conv.ext
    change Conv.asHom (Conv.mapLeft ℍ.mul₂ ℍ.X (Conv.unitOfHopfObj ℍ.X).inv) =
      ℍ.mul₂ ≫ ℍ.antipode₁
    rw [Conv.asHom_mapLeft]
    rfl
  have hmul_eq :
      (w : Conv (ℍ.X ⊗ ℍ.X) ℍ.X) * Conv.ofHom ((ℍ.X ◁ ℍ.antipode₁) ≫ ℍ.gamma) =
        Conv.ofHom p₁ := by
    apply Conv.ext
    rw [hw_val, Conv.asHom_mul_eq_tensorHom, Conv.asHom_ofHom, Conv.asHom_ofHom,
      Conv.asHom_ofHom, Comon.tensorObj_comul]
    have hsplit :
        (ℍ.mul₂ ⊗ₘ ((ℍ.X ◁ ℍ.antipode₁) ≫ ℍ.gamma)) =
          ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.X ◁ ℍ.antipode₁)) ≫ (ℍ.mul₂ ⊗ₘ ℍ.gamma) := by
      calc
        (ℍ.mul₂ ⊗ₘ ((ℍ.X ◁ ℍ.antipode₁) ≫ ℍ.gamma)) =
            (𝟙 (ℍ.X ⊗ ℍ.X) ≫ ℍ.mul₂) ⊗ₘ ((ℍ.X ◁ ℍ.antipode₁) ≫ ℍ.gamma) := by
          rw [Category.id_comp]
        _ = ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.X ◁ ℍ.antipode₁)) ≫ (ℍ.mul₂ ⊗ₘ ℍ.gamma) := by
          rw [← tensorHom_comp_tensorHom, id_tensorHom]
    have hnat :
        ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.X ◁ ℍ.antipode₁)) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X =
          tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.X ◁ ℍ.antipode₁)) := by
      have h := tensorμ_natural_right ℍ.X ℍ.X (𝟙 ℍ.X) ℍ.antipode₁
      rw [id_tensorHom, whiskerLeft_id, id_tensorHom] at h
      exact h
    have hL :
        (ℍ.comul ⊗ₘ ℍ.comul) ≫ ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.X ◁ ℍ.antipode₁)) =
          (ℍ.X ◁ (ℍ.comul ≫ ℍ.X ◁ ℍ.antipode₁)) ≫ (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X)) := by
      rw [tensorHom_def', Category.assoc, ← whisker_exchange, ← whiskerLeft_comp_assoc]
    have hη : η[ℍ.X] = ℍ.one₂ := ℍ.one₁_eq_one₂
    rw [hsplit]
    slice_lhs 2 3 => rw [← hnat]
    slice_lhs 1 2 => rw [hL]
    simp only [Category.assoc]
    rw [← ℍ.brace_compat_eq, ← Category.assoc (ℍ.X ◁ _), ← whiskerLeft_comp, Category.assoc,
      HopfObj.antipode_right, whiskerLeft_comp, Category.assoc, hη, ℍ.hopf₂.mul_one]
  have hsol :
      Conv.ofHom ((ℍ.X ◁ ℍ.antipode₁) ≫ ℍ.gamma) =
        Conv.ofHom (ℍ.mul₂ ≫ ℍ.antipode₁) * Conv.ofHom p₁ := by
    calc
      Conv.ofHom ((ℍ.X ◁ ℍ.antipode₁) ≫ ℍ.gamma) =
          (↑w⁻¹ : Conv (ℍ.X ⊗ ℍ.X) ℍ.X) *
            ((w : Conv (ℍ.X ⊗ ℍ.X) ℍ.X) * Conv.ofHom ((ℍ.X ◁ ℍ.antipode₁) ≫ ℍ.gamma)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = Conv.ofHom (ℍ.mul₂ ≫ ℍ.antipode₁) * Conv.ofHom p₁ := by
        rw [hmul_eq, hw_inv]
  have hfinal := congrArg Conv.asHom hsol
  rw [Conv.asHom_ofHom, Conv.asHom_mul_eq_tensorHom, Conv.asHom_ofHom, Conv.asHom_ofHom,
    Comon.tensorObj_comul] at hfinal
  have hr :
      ((ℍ.mul₂ ≫ ℍ.antipode₁) ⊗ₘ p₁) =
        ((ℍ.X ⊗ ℍ.X) ◁ p₁) ≫ ((ℍ.mul₂ ≫ ℍ.antipode₁) ▷ ℍ.X) := by
    rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
  rw [hfinal, hr]
  slice_lhs 1 3 => exact tensor_comul_proj_left ℍ.X ℍ.X
  simp only [Category.assoc]

/-- Reconstruction of `μ₂` from `μ₁` and `Γ_{H₁}` (`eb2`). -/
@[reassoc]
theorem mul₂_eq_gamma (ℍ : HopfBrace C) :
    ℍ.mul₂ = ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gamma) ≫ ℍ.mul₁ := by
  have hunit : (λ_ ℍ.X).inv ≫ (ℍ.one₁ ▷ ℍ.X) ≫ ℍ.mul₁ = 𝟙 ℍ.X := by
    rw [ℍ.hopf₁.one_mul, Iso.inv_hom_id]
  have h1 :
      (ℍ.X ◁ ((λ_ ℍ.X).inv ≫ (ℍ.one₁ ▷ ℍ.X))) ≫ ℍ.comul ▷ (ℍ.X ⊗ ℍ.X) =
        ℍ.comul ▷ ℍ.X ≫ ((ℍ.X ⊗ ℍ.X) ◁ (λ_ ℍ.X).inv) ≫ ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.one₁ ▷ ℍ.X)) := by
    rw [whiskerLeft_comp]
    slice_lhs 2 3 => rw [whisker_exchange]
    slice_lhs 1 2 => rw [whisker_exchange]
    simp only [Category.assoc]
  have h2 :
      ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.one₁ ▷ ℍ.X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X =
        tensorμ ℍ.X ℍ.X (𝟙_ C) ℍ.X ≫ ((ℍ.X ◁ ℍ.one₁) ▷ (ℍ.X ⊗ ℍ.X)) := by
    have h := tensorμ_natural_right ℍ.X ℍ.X ℍ.one₁ (𝟙 ℍ.X)
    rw [tensorHom_id, whiskerLeft_id, tensorHom_id] at h
    exact h
  have h3 :
      ((ℍ.X ◁ ℍ.one₁) ▷ (ℍ.X ⊗ ℍ.X)) ≫ (ℍ.mul₂ ⊗ₘ ℍ.gamma) =
        ((ρ_ ℍ.X).hom ▷ (ℍ.X ⊗ ℍ.X)) ≫ (ℍ.X ◁ ℍ.gamma) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, ℍ.one₁_eq_one₂,
      ℍ.hopf₂.mul_one, tensorHom_def]
  have h4 :
      ((ℍ.X ⊗ ℍ.X) ◁ (λ_ ℍ.X).inv) ≫ tensorμ ℍ.X ℍ.X (𝟙_ C) ℍ.X ≫
          ((ρ_ ℍ.X).hom ▷ (ℍ.X ⊗ ℍ.X)) =
        (α_ ℍ.X ℍ.X ℍ.X).hom := by
    dsimp only [tensorμ]
    rw [braiding_tensorUnit_right]
    monoidal
  calc
    ℍ.mul₂ = (ℍ.X ◁ ((λ_ ℍ.X).inv ≫ (ℍ.one₁ ▷ ℍ.X))) ≫ (ℍ.X ◁ ℍ.mul₁) ≫ ℍ.mul₂ := by
      rw [← Category.assoc (ℍ.X ◁ _), ← whiskerLeft_comp, Category.assoc, hunit, whiskerLeft_id,
        Category.id_comp]
    _ = (ℍ.X ◁ ((λ_ ℍ.X).inv ≫ (ℍ.one₁ ▷ ℍ.X))) ≫ ℍ.comul ▷ (ℍ.X ⊗ ℍ.X) ≫
          tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.mul₂ ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁ := by
      rw [ℍ.brace_compat_eq]
    _ = ℍ.comul ▷ ℍ.X ≫ ((ℍ.X ⊗ ℍ.X) ◁ (λ_ ℍ.X).inv) ≫
          (((ℍ.X ⊗ ℍ.X) ◁ (ℍ.one₁ ▷ ℍ.X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X) ≫
          (ℍ.mul₂ ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁ := by
      rw [← Category.assoc _ (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X)), h1]; simp only [Category.assoc]
    _ = ℍ.comul ▷ ℍ.X ≫ (((ℍ.X ⊗ ℍ.X) ◁ (λ_ ℍ.X).inv) ≫ tensorμ ℍ.X ℍ.X (𝟙_ C) ℍ.X ≫
          ((ρ_ ℍ.X).hom ▷ (ℍ.X ⊗ ℍ.X))) ≫ (ℍ.X ◁ ℍ.gamma) ≫ ℍ.mul₁ := by
      rw [h2]; simp only [Category.assoc, reassoc_of% h3]
    _ = ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gamma) ≫ ℍ.mul₁ := by
      rw [h4]

private lemma tensorμ_whiskerRight_assoc (A B C₁ C₂ D : C) :
    (tensorμ A B C₁ C₂ ▷ D) ≫ (α_ (A ⊗ C₁) (B ⊗ C₂) D).hom ≫
        ((A ⊗ C₁) ◁ (α_ B C₂ D).hom) =
      (α_ (A ⊗ B) (C₁ ⊗ C₂) D).hom ≫ ((A ⊗ B) ◁ (α_ C₁ C₂ D).hom) ≫
        tensorμ A B C₁ (C₂ ⊗ D) := by
  have hmid :
      ((A ◁ ((β_ B C₁).hom ▷ C₂)) ▷ D) =
        (α_ A ((B ⊗ C₁) ⊗ C₂) D).hom ≫ (A ◁ (α_ (B ⊗ C₁) C₂ D).hom) ≫
          (A ◁ ((β_ B C₁).hom ▷ (C₂ ⊗ D))) ≫ (A ◁ (α_ (C₁ ⊗ B) C₂ D).inv) ≫
          (α_ A ((C₁ ⊗ B) ⊗ C₂) D).inv := by
    have h1 : (A ◁ ((β_ B C₁).hom ▷ C₂)) ▷ D =
        (α_ A ((B ⊗ C₁) ⊗ C₂) D).hom ≫ (A ◁ (((β_ B C₁).hom ▷ C₂) ▷ D)) ≫
          (α_ A ((C₁ ⊗ B) ⊗ C₂) D).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, associator_naturality_middle]
    have h2 : ((β_ B C₁).hom ▷ C₂) ▷ D =
        (α_ (B ⊗ C₁) C₂ D).hom ≫ ((β_ B C₁).hom ▷ (C₂ ⊗ D)) ≫
          (α_ (C₁ ⊗ B) C₂ D).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, associator_naturality_left]
    rw [h1, h2]
    simp only [whiskerLeft_comp, Category.assoc]
  have hL :
      ((α_ A B (C₁ ⊗ C₂)).hom ▷ D) ≫ ((A ◁ (α_ B C₁ C₂).inv) ▷ D) ≫
          (α_ A ((B ⊗ C₁) ⊗ C₂) D).hom ≫ (A ◁ (α_ (B ⊗ C₁) C₂ D).hom) =
        (α_ (A ⊗ B) (C₁ ⊗ C₂) D).hom ≫ ((A ⊗ B) ◁ (α_ C₁ C₂ D).hom) ≫
          (α_ A B (C₁ ⊗ (C₂ ⊗ D))).hom ≫ (A ◁ (α_ B C₁ (C₂ ⊗ D)).inv) := by
    monoidal
  have hR :
      (A ◁ (α_ (C₁ ⊗ B) C₂ D).inv) ≫ (α_ A ((C₁ ⊗ B) ⊗ C₂) D).inv ≫
          ((A ◁ (α_ C₁ B C₂).hom) ▷ D) ≫ ((α_ A C₁ (B ⊗ C₂)).inv ▷ D) ≫
          (α_ (A ⊗ C₁) (B ⊗ C₂) D).hom ≫ ((A ⊗ C₁) ◁ (α_ B C₂ D).hom) =
        (A ◁ (α_ C₁ B (C₂ ⊗ D)).hom) ≫ (α_ A C₁ (B ⊗ (C₂ ⊗ D))).inv := by
    monoidal
  dsimp only [tensorμ]
  simp only [comp_whiskerRight, Category.assoc, hmid]
  rw [← reassoc_of% hL]
  slice_lhs 6 11 => rw [hR]

private lemma comul_tensor_assoc_bridge (ℍ : HopfBrace C) :
    let := ℍ.hopf₁.toComonObj
    ((ℍ.comul ⊗ₘ ℍ.comul) ▷ ℍ.X) ≫ (tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ▷ ℍ.X) ≫
        (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫ ((ℍ.X ⊗ ℍ.X) ◁ (α_ ℍ.X ℍ.X ℍ.X).hom) =
      (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X)) ≫
        ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom)) ≫
        tensorμ ℍ.X ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X) := by
  let := ℍ.hopf₁.toComonObj
  have hassoc :
      ((ℍ.comul ⊗ₘ ℍ.comul) ▷ ℍ.X) ≫ (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫
          ((ℍ.X ⊗ ℍ.X) ◁ (α_ ℍ.X ℍ.X ℍ.X).hom) =
        (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X)) ≫
          ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom)) := by
    rw [tensorHom_def, comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
      associator_naturality_left_assoc, ← whiskerLeft_comp]
  rw [tensorμ_whiskerRight_assoc, reassoc_of% hassoc]

private lemma gamma_mul_smul (ℍ : HopfBrace C) :
    (ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.gamma =
      (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gamma) ≫ ℍ.gamma := by
  let := ℍ.hopf₁
  let := ComonObj.instTensorUnit C
  have hm2c : IsComonHom ℍ.mul₂ := ℍ.isComonHom_mul₂
  have hcounit : IsComonHom ℍ.counit := isComonHom_counit ℍ.X
  let π₁ : ℍ.X ⊗ ℍ.X ⟶ ℍ.X := (ℍ.X ◁ ℍ.counit) ≫ (ρ_ ℍ.X).hom
  have hπ1c : IsComonHom π₁ :=
    have : IsComonHom (ℍ.X ◁ ℍ.counit) := isComonHom_whiskerLeft ℍ.X ℍ.counit
    have : IsComonHom (ρ_ ℍ.X).hom := isComonHom_rightUnitor_hom ℍ.X
    inferInstance
  let f₀ : (ℍ.X ⊗ ℍ.X) ⊗ ℍ.X ⟶ ℍ.X :=
    ((ℍ.X ⊗ ℍ.X) ◁ ℍ.counit) ≫ (ρ_ (ℍ.X ⊗ ℍ.X)).hom ≫ ℍ.mul₂
  have hf₀_alt : f₀ = (ℍ.mul₂ ▷ ℍ.X) ≫ π₁ := by
    dsimp only [f₀, π₁]
    rw [← Category.assoc, ← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]
  have hf₀c : IsComonHom f₀ := by
    rw [hf₀_alt]
    have : IsComonHom (ℍ.mul₂ ▷ ℍ.X) := isComonHom_whiskerRight ℍ.mul₂ ℍ.X
    exact inferInstance
  let w : (Conv ((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X) ℍ.X)ˣ :=
    Units.map (Conv.mapLeft f₀ ℍ.X) (Conv.unitOfHopfObj ℍ.X)
  have hw_val : (w : Conv ((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X) ℍ.X) = Conv.ofHom f₀ := by
    apply Conv.ext
    change Conv.asHom (Conv.mapLeft f₀ ℍ.X (Conv.unitOfHopfObj ℍ.X).val) = f₀
    rw [Conv.asHom_mapLeft]
    exact Category.comp_id _
  have hL_conv :
      Conv.ofHom (M := (ℍ.X ⊗ ℍ.X) ⊗ ℍ.X) (N := ℍ.X) f₀ *
          Conv.ofHom ((ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.gamma) =
        Conv.ofHom ((ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.mul₂) := by
    have hm2x : IsComonHom (ℍ.mul₂ ▷ ℍ.X) := isComonHom_whiskerRight ℍ.mul₂ ℍ.X
    have hbase :
        Conv.ofHom (M := ℍ.X ⊗ ℍ.X) (N := ℍ.X) π₁ * Conv.ofHom ℍ.gamma =
          Conv.ofHom ℍ.mul₂ := by
      apply Conv.ext
      rw [Conv.asHom_mul_eq_tensorHom, Conv.asHom_ofHom, Conv.asHom_ofHom, Conv.asHom_ofHom,
        Comon.tensorObj_comul]
      have hs : (π₁ ⊗ₘ ℍ.gamma) = (π₁ ▷ (ℍ.X ⊗ ℍ.X)) ≫ (ℍ.X ◁ ℍ.gamma) := by
        rw [tensorHom_def]
      rw [hs]
      slice_lhs 1 3 => exact tensor_comul_proj_right ℍ.X ℍ.X
      simp only [Category.assoc]
      exact (ℍ.mul₂_eq_gamma).symm
    have hmap := congrArg (Conv.mapLeft (ℍ.mul₂ ▷ ℍ.X) ℍ.X) hbase
    rw [map_mul, Conv.mapLeft_ofHom, Conv.mapLeft_ofHom, Conv.mapLeft_ofHom, ← hf₀_alt]
      at hmap
    exact hmap
  have hR_conv :
      Conv.ofHom (M := (ℍ.X ⊗ ℍ.X) ⊗ ℍ.X) (N := ℍ.X) f₀ *
          Conv.ofHom ((α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gamma) ≫ ℍ.gamma) =
        Conv.ofHom ((ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.mul₂) := by
    apply Conv.ext
    rw [Conv.asHom_mul_eq_tensorHom, Conv.asHom_ofHom, Conv.asHom_ofHom, Conv.asHom_ofHom,
      Comon.tensorObj_comul]
    let p₀ : (ℍ.X ⊗ ℍ.X) ⊗ ℍ.X ⟶ ℍ.X ⊗ ℍ.X :=
      ((ℍ.X ⊗ ℍ.X) ◁ ℍ.counit) ≫ (ρ_ (ℍ.X ⊗ ℍ.X)).hom
    have hf₀_split : f₀ = p₀ ≫ ℍ.mul₂ := by
      dsimp only [f₀, p₀]; exact (Category.assoc _ _ _).symm
    have hprod :
        (f₀ ⊗ₘ ((α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gamma) ≫ ℍ.gamma)) =
          (p₀ ▷ ((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X)) ≫ (ℍ.mul₂ ▷ ((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X)) ≫
            (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).hom) ≫ (ℍ.X ◁ ((ℍ.X ◁ ℍ.gamma) ≫ ℍ.gamma)) := by
      rw [hf₀_split, tensorHom_def, comp_whiskerRight_assoc, whiskerLeft_comp]
    have hproj := tensor_comul_proj_right (ℍ.X ⊗ ℍ.X) ℍ.X
    have hcom_xx : Δ[ℍ.X ⊗ ℍ.X] = (ℍ.comul ⊗ₘ ℍ.comul) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X :=
      Comon.tensorObj_comul _ _
    have hnat_gamma :
        ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.X ◁ ℍ.gamma)) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X =
          tensorμ ℍ.X ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X) ≫ ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.X ◁ ℍ.gamma)) := by
      have h := tensorμ_natural_right ℍ.X ℍ.X (𝟙 ℍ.X) ℍ.gamma
      rw [id_tensorHom, whiskerLeft_id, id_tensorHom] at h
      exact h
    have hm2_move :
        ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.X ◁ ℍ.gamma)) ≫ (ℍ.mul₂ ⊗ₘ ℍ.gamma) =
          (ℍ.mul₂ ▷ (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X))) ≫ (ℍ.X ◁ (ℍ.X ◁ ℍ.gamma)) ≫ (ℍ.X ◁ ℍ.gamma) := by
      rw [tensorHom_def, ← whisker_exchange_assoc]
    have hm2_assoc :
        (ℍ.mul₂ ▷ ((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X)) ≫ (ℍ.X ◁ (α_ ℍ.X ℍ.X ℍ.X).hom) =
          ((ℍ.X ⊗ ℍ.X) ◁ (α_ ℍ.X ℍ.X ℍ.X).hom) ≫ (ℍ.mul₂ ▷ (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X))) :=
      (whisker_exchange ℍ.mul₂ (α_ ℍ.X ℍ.X ℍ.X).hom).symm
    let hstep : ℍ.X ⊗ ℍ.X ⟶ ℍ.X ⊗ ℍ.X :=
      ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gamma)
    have hstep_compat :
        (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X)) ≫ ((ℍ.X ⊗ ℍ.X) ◁ hstep) =
          (ℍ.X ◁ hstep) ≫ (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X)) :=
      (whisker_exchange ℍ.comul hstep).symm
    rw [hprod]
    slice_lhs 1 3 => exact hproj
    rw [hcom_xx, comp_whiskerRight]
    simp only [Category.assoc]
    slice_lhs 4 5 => rw [hm2_assoc]
    simp only [Category.assoc]
    rw [whiskerLeft_comp, Category.assoc]
    slice_lhs 5 7 => rw [← hm2_move]
    slice_lhs 1 4 => rw [comul_tensor_assoc_bridge ℍ]
    slice_lhs 4 5 => rw [← hnat_gamma]
    simp only [Category.assoc]
    have hgroup :
        ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom)) ≫
            ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.X ◁ ℍ.gamma)) =
          ((ℍ.X ⊗ ℍ.X) ◁ hstep) := by
      rw [← whiskerLeft_comp, Category.assoc]
    slice_lhs 3 4 => rw [hgroup]
    slice_lhs 2 3 => rw [hstep_compat]
    simp only [Category.assoc]
    rw [← ℍ.brace_compat_eq, ← Category.assoc (ℍ.X ◁ hstep), ← whiskerLeft_comp, Category.assoc]
    simp only [Category.assoc, ← ℍ.mul₂_eq_gamma, ← ℍ.hopf₂.mul_assoc]
  have heq_conv :
      Conv.ofHom (M := (ℍ.X ⊗ ℍ.X) ⊗ ℍ.X) (N := ℍ.X) ((ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.gamma) =
        Conv.ofHom ((α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gamma) ≫ ℍ.gamma) := by
    have h1 : (w : Conv ((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X) ℍ.X) *
          Conv.ofHom ((ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.gamma) =
        (w : Conv ((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X) ℍ.X) *
          Conv.ofHom ((α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gamma) ≫ ℍ.gamma) := by
      rw [hw_val, hL_conv, hR_conv]
    exact w.isUnit.mul_left_cancel h1
  have hfin := congrArg Conv.asHom heq_conv
  rw [Conv.asHom_ofHom, Conv.asHom_ofHom] at hfin
  exact hfin

/-- Left `H₂`-module structure on `ℍ.X` via `Γ_{H₁}`. -/
@[instance_reducible]
def gammaModObj (ℍ : HopfBrace C) :
    let := ℍ.hopf₂.toMonObj
    ModObj ℍ.X ℍ.X :=
  let := ℍ.hopf₂.toMonObj
  { smul := ℍ.gamma
    one_smul := by
      simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionObj,
        selfLeftAction_actionUnitIso]
      dsimp only [HopfBrace.gamma]
      have hη : η[ℍ.X] = ℍ.one₁ := ℍ.one₁_eq_one₂.symm
      rw [hη, ← comp_whiskerRight_assoc]
      have hc : ℍ.one₁ ≫ ℍ.comul = (λ_ (𝟙_ C)).inv ≫ (ℍ.one₁ ⊗ₘ ℍ.one₁) := by
        let := ℍ.hopf₁.toBimonObj
        exact Bimon.one_comul ℍ.X
      rw [hc, comp_whiskerRight_assoc]
      have ha :
          ((ℍ.one₁ ⊗ₘ ℍ.one₁) ▷ ℍ.X) ≫ (α_ ℍ.X ℍ.X ℍ.X).hom =
            (α_ (𝟙_ C) (𝟙_ C) ℍ.X).hom ≫ (ℍ.one₁ ⊗ₘ (ℍ.one₁ ⊗ₘ 𝟙 ℍ.X)) := by
        rw [← tensorHom_id, associator_naturality]
      have hb :
          (ℍ.one₁ ⊗ₘ (ℍ.one₁ ⊗ₘ 𝟙 ℍ.X)) ≫ (ℍ.antipode₁ ⊗ₘ ℍ.mul₂) =
            (ℍ.one₁ ⊗ₘ (λ_ ℍ.X).hom) := by
        have h1 : ℍ.one₁ ≫ ℍ.antipode₁ = ℍ.one₁ := by
          let := ℍ.hopf₁; exact HopfObj.one_antipode ℍ.X
        have h2 : (ℍ.one₁ ⊗ₘ 𝟙 ℍ.X) ≫ ℍ.mul₂ = (λ_ ℍ.X).hom := by
          rw [ℍ.one₁_eq_one₂, tensorHom_id, ℍ.hopf₂.one_mul]
        rw [tensorHom_comp_tensorHom, h1, h2]
      have hm : (ℍ.one₁ ⊗ₘ (λ_ ℍ.X).hom) ≫ ℍ.mul₁ = (𝟙_ C ◁ (λ_ ℍ.X).hom) ≫ (λ_ ℍ.X).hom := by
        rw [tensorHom_def', Category.assoc, ℍ.hopf₁.one_mul]
      rw [reassoc_of% ha, reassoc_of% hb, hm]
      monoidal
    mul_smul := by
      simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
        selfLeftAction_actionObj, selfLeftAction_actionAssocIso]
      exact gamma_mul_smul ℍ }

end HopfBrace

end Properties

end Papers.arxiv_2311_05233

