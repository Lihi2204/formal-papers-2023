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

public import Papers.arxiv_2311_05233.HopfBraceActions
import PaperLib.CategoryTheory.Monoidal.Convolution

/-!
# Invertible 1-Cocycles and Equivalence with Hopf Braces

Formalizes invertible 1-cocycles in a braided monoidal category, their morphisms, the canonical
embedding of Hopf algebras into invertible 1-cocycles, and the equivalence between the category of
invertible 1-cocycles and the category of Hopf braces from `arXiv:2311.05233`.

## Main declarations
- `InvertibleCocycle`, `InvertibleCocycleHom`: invertible 1-cocycles and their category `IC`.
- `InvertibleCocycle.one_comp_pi`: unit compatibility `η_A ≫ π = η_H`.
- `InvertibleCocycle.counit_smul`: counit compatibility `φ_H ≫ ε_H = ε_A ⊗ ε_H`.
- `hopfToICFunctor`: functor `H : Hopf C ⥤ InvertibleCocycle C`.
- `InvertibleCocycle.toHopfBrace`, `toHopfBrace_gamma_comp_pi`, `braceToICFunctor`,
  `icToBraceFunctor`, `icEquivHopfBrace`: the equivalence `IC ≌ HBr`.

## Source correspondence
- `main.tex` Section 2, lines 300–336 (`1-c`, `1-c2`, `1-c3`,
  `remH`) and lines 435–465 (`1-th`, `gamphi`).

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

/-- An invertible 1-cocycle in a braided monoidal category `C`: Hopf algebras `A` and `H` where
`H` is a left `A`-module algebra via `φ_H`, together with a coalgebra isomorphism `π : A ≅ H`
satisfying the 1-cocycle multiplication identity. -/
structure InvertibleCocycle where
  /-- Source Hopf algebra object `A`. -/
  A : C
  /-- Target Hopf algebra object `H`. -/
  H : C
  /-- Hopf algebra structure on `A`. -/
  hopfA : HopfObj A
  /-- Hopf algebra structure on `H`. -/
  hopfH : HopfObj H
  /-- Left `A`-module action `φ_H : A ⊗ H ⟶ H`. -/
  modH :
    let := hopfA.toMonObj
    ModObj A H
  /-- Left `A`-module algebra compatibility of `(H, φ_H)`. -/
  isModAlg :
    let := hopfA.toBimonObj
    let := hopfH.toMonObj
    let := modH
    IsModuleAlgebra A H
  /-- Coalgebra isomorphism `π : A ≅ H`. -/
  pi : A ≅ H
  /-- `π.hom` is a comonoid morphism `A ⟶ H`. -/
  isComonHom_pi :
    let := hopfA.toComonObj
    let := hopfH.toComonObj
    IsComonHom pi.hom
  /-- Invertible 1-cocycle multiplication compatibility identity. -/
  cocycle_eq :
    let := hopfA.toComonObj
    let := modH
    hopfA.mul ≫ pi.hom =
      (Δ[A] ⊗ₘ pi.hom) ≫ (α_ A A H).hom ≫ (pi.hom ⊗ₘ γ[A, H]) ≫ hopfH.mul

variable {C}

namespace InvertibleCocycle

/-- Construct an `InvertibleCocycle` from a morphism `π : A ⟶ H` equipped with `[IsIso π]`. -/
noncomputable def mkOfIsIso {A H : C} (hopfA : HopfObj A) (hopfH : HopfObj H)
    (modH : let := hopfA.toMonObj; ModObj A H)
    (isModAlg : let := hopfA.toBimonObj; let := hopfH.toMonObj; let := modH; IsModuleAlgebra A H)
    (pi : A ⟶ H) [IsIso pi]
    (isComonHom_pi : let := hopfA.toComonObj; let := hopfH.toComonObj; IsComonHom pi)
    (cocycle_eq :
      let := hopfA.toComonObj
      let := modH
      hopfA.mul ≫ pi = (Δ[A] ⊗ₘ pi) ≫ (α_ A A H).hom ≫ (pi ⊗ₘ γ[A,H]) ≫ hopfH.mul) :
    InvertibleCocycle C where
  A := A
  H := H
  hopfA := hopfA
  hopfH := hopfH
  modH := modH
  isModAlg := isModAlg
  pi := asIso pi
  isComonHom_pi := isComonHom_pi
  cocycle_eq := cocycle_eq

/-- Counit `ε_A : A ⟶ 𝟙_ C`. -/
abbrev counitA (c : InvertibleCocycle C) : c.A ⟶ 𝟙_ C :=
  let := c.hopfA.toComonObj
  ε[c.A]

/-- Comultiplication `δ_A : A ⟶ A ⊗ A`. -/
abbrev comulA (c : InvertibleCocycle C) : c.A ⟶ c.A ⊗ c.A :=
  let := c.hopfA.toComonObj
  Δ[c.A]

/-- Unit `η_A : 𝟙_ C ⟶ A`. -/
abbrev oneA (c : InvertibleCocycle C) : 𝟙_ C ⟶ c.A := c.hopfA.one

/-- Multiplication `μ_A : A ⊗ A ⟶ A`. -/
abbrev mulA (c : InvertibleCocycle C) : c.A ⊗ c.A ⟶ c.A := c.hopfA.mul

/-- Antipode `λ_A : A ⟶ A`. -/
abbrev antipodeA (c : InvertibleCocycle C) : c.A ⟶ c.A := c.hopfA.antipode

/-- Counit `ε_H : H ⟶ 𝟙_ C`. -/
abbrev counitH (c : InvertibleCocycle C) : c.H ⟶ 𝟙_ C :=
  let := c.hopfH.toComonObj
  ε[c.H]

/-- Comultiplication `δ_H : H ⟶ H ⊗ H`. -/
abbrev comulH (c : InvertibleCocycle C) : c.H ⟶ c.H ⊗ c.H :=
  let := c.hopfH.toComonObj
  Δ[c.H]

/-- Unit `η_H : 𝟙_ C ⟶ H`. -/
abbrev oneH (c : InvertibleCocycle C) : 𝟙_ C ⟶ c.H := c.hopfH.one

/-- Multiplication `μ_H : H ⊗ H ⟶ H`. -/
abbrev mulH (c : InvertibleCocycle C) : c.H ⊗ c.H ⟶ c.H := c.hopfH.mul

/-- Antipode `λ_H : H ⟶ H`. -/
abbrev antipodeH (c : InvertibleCocycle C) : c.H ⟶ c.H := c.hopfH.antipode

/-- Left `A`-module action `φ_H : A ⊗ H ⟶ H`. -/
def smul (c : InvertibleCocycle C) : c.A ⊗ c.H ⟶ c.H :=
  @ModObj.smul C _ _ C _ _ c.A c.hopfA.toMonObj c.H c.modH

/-- Definitional unfolding of `InvertibleCocycle.smul`. -/
lemma smul_def (c : InvertibleCocycle C) :
    c.smul = @ModObj.smul C _ _ C _ _ c.A c.hopfA.toMonObj c.H c.modH := rfl

/-- Cocycle multiplication equation restated in terms of `c.smul`. -/
lemma cocycle_eq_smul (c : InvertibleCocycle C) :
    c.mulA ≫ c.pi.hom =
      (c.comulA ⊗ₘ c.pi.hom) ≫ (α_ c.A c.A c.H).hom ≫ (c.pi.hom ⊗ₘ c.smul) ≫ c.mulH :=
  c.cocycle_eq

/-- Cocommutativity predicate on an invertible 1-cocycle `c` (meaning `c.H` is cocommutative). -/
def IsCocomm (c : InvertibleCocycle C) : Prop :=
  let := c.hopfH.toComonObj
  IsCommComonObj c.H

/-- Unfolding lemma for `InvertibleCocycle.IsCocomm`. -/
lemma isCocomm_iff (c : InvertibleCocycle C) :
    c.IsCocomm ↔ c.comulH ≫ (β_ c.H c.H).hom = c.comulH :=
  ⟨fun h ↦ @IsCommComonObj.comul_comm C _ _ _ c.H c.hopfH.toComonObj h,
    fun h ↦ let := c.hopfH.toComonObj; ⟨h⟩⟩

/-- Since `π : A ≅ H` is a coalgebra isomorphism, `A` is cocommutative iff `H` is. -/
lemma isCommComonObj_A_iff_H (c : InvertibleCocycle C) :
    (let := c.hopfA.toComonObj; IsCommComonObj c.A) ↔
      (let := c.hopfH.toComonObj; IsCommComonObj c.H) := by
  let := c.hopfA.toComonObj
  let := c.hopfH.toComonObj
  have := c.isComonHom_pi
  constructor
  · intro hA
    refine ⟨?_⟩
    have hcomm : c.comulA ≫ (β_ c.A c.A).hom = c.comulA :=
      @IsCommComonObj.comul_comm C _ _ _ c.A c.hopfA.toComonObj hA
    have hc : c.pi.inv ≫ (c.comulA ≫ (β_ c.A c.A).hom) ≫ (c.pi.hom ⊗ₘ c.pi.hom) =
        c.pi.inv ≫ c.comulA ≫ (c.pi.hom ⊗ₘ c.pi.hom) := by
      rw [hcomm]
    rw [Category.assoc, ← BraidedCategory.braiding_naturality,
      IsComonHom.hom_comul_assoc (f := c.pi.inv),
      IsComonHom.hom_comul_assoc (f := c.pi.inv)] at hc
    have hcom : c.comulH ≫ (c.pi.inv ⊗ₘ c.pi.inv) ≫ (c.pi.hom ⊗ₘ c.pi.hom) = c.comulH := by
      rw [tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id, Category.comp_id]
    have hbraid : (c.pi.inv ⊗ₘ c.pi.inv) ≫ (c.pi.hom ⊗ₘ c.pi.hom) ≫ (β_ c.H c.H).hom =
        (β_ c.H c.H).hom := by
      rw [← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id,
        Category.id_comp]
    rwa [hbraid, hcom] at hc
  · intro hH
    refine ⟨?_⟩
    have hcomm : c.comulH ≫ (β_ c.H c.H).hom = c.comulH :=
      @IsCommComonObj.comul_comm C _ _ _ c.H c.hopfH.toComonObj hH
    have hc : c.pi.hom ≫ (c.comulH ≫ (β_ c.H c.H).hom) ≫ (c.pi.inv ⊗ₘ c.pi.inv) =
        c.pi.hom ≫ c.comulH ≫ (c.pi.inv ⊗ₘ c.pi.inv) := by
      rw [hcomm]
    rw [Category.assoc, ← BraidedCategory.braiding_naturality,
      IsComonHom.hom_comul_assoc (f := c.pi.hom),
      IsComonHom.hom_comul_assoc (f := c.pi.hom)] at hc
    have hcom : c.comulA ≫ (c.pi.hom ⊗ₘ c.pi.hom) ≫ (c.pi.inv ⊗ₘ c.pi.inv) = c.comulA := by
      rw [tensorHom_comp_tensorHom, Iso.hom_inv_id, id_tensorHom_id, Category.comp_id]
    have hbraid : (c.pi.hom ⊗ₘ c.pi.hom) ≫ (c.pi.inv ⊗ₘ c.pi.inv) ≫ (β_ c.A c.A).hom =
        (β_ c.A c.A).hom := by
      rw [← Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, id_tensorHom_id,
        Category.id_comp]
    rwa [hbraid, hcom] at hc

/-- For a cocommutative invertible 1-cocycle, `c.A` is also cocommutative. -/
lemma isCommComonObj_A_of_isCocomm (c : InvertibleCocycle C) (hc : c.IsCocomm) :
    let := c.hopfA.toComonObj
    IsCommComonObj c.A :=
  (c.isCommComonObj_A_iff_H).mpr hc

/-- The coalgebra isomorphism `π : A ≅ H` of an invertible 1-cocycle preserves the unit:
`η_A ≫ π = η_H`. -/
@[reassoc]
theorem one_comp_pi (c : InvertibleCocycle C) : c.oneA ≫ c.pi.hom = c.oneH := by
  let := ComonObj.instTensorUnit C
  let := c.hopfA
  let := c.hopfH
  have := c.isComonHom_pi
  have hpiA : IsComonHom (c.oneA ≫ c.pi.hom) :=
    have : IsComonHom c.oneA := isComonHom_one c.A
    inferInstance
  have hL : (λ_ (𝟙_ C)).inv ≫ ((c.oneA ≫ c.pi.hom) ⊗ₘ (c.oneA ≫ c.pi.hom)) ≫ c.mulH =
      (λ_ (𝟙_ C)).inv ≫ (c.oneA ⊗ₘ c.oneA) ≫ c.mulA ≫ c.pi.hom := by
    let := c.hopfA.toComonObj
    have hmul :
        (c.oneA ⊗ₘ c.oneA) ≫ c.mulA ≫ c.pi.hom =
          (c.oneA ⊗ₘ c.oneA) ≫ (c.comulA ⊗ₘ c.pi.hom) ≫ (α_ c.A c.A c.H).hom ≫
            (c.pi.hom ⊗ₘ c.smul) ≫ c.mulH := by
      rw [c.cocycle_eq_smul]
    have hc1 :
        (c.oneA ⊗ₘ c.oneA) ≫ (c.comulA ⊗ₘ c.pi.hom) =
          ((λ_ (𝟙_ C)).inv ≫ (c.oneA ⊗ₘ c.oneA)) ⊗ₘ (c.oneA ≫ c.pi.hom) := by
      rw [tensorHom_comp_tensorHom, Bimon.one_comul]
    have ha :
        (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (c.oneA ⊗ₘ c.oneA)) ⊗ₘ (c.oneA ≫ c.pi.hom)) ≫
            (α_ c.A c.A c.H).hom =
          (λ_ (𝟙_ C)).inv ≫ (c.oneA ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (c.oneA ⊗ₘ (c.oneA ≫ c.pi.hom)))) := by
      have ha1 :
          (((λ_ (𝟙_ C)).inv ≫ (c.oneA ⊗ₘ c.oneA)) ⊗ₘ (c.oneA ≫ c.pi.hom)) =
            ((λ_ (𝟙_ C)).inv ⊗ₘ 𝟙 (𝟙_ C)) ≫ ((c.oneA ⊗ₘ c.oneA) ⊗ₘ (c.oneA ≫ c.pi.hom)) := by
        rw [tensorHom_comp_tensorHom, Category.id_comp]
      have ha2 :
          (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ (c.oneA ⊗ₘ (c.oneA ⊗ₘ (c.oneA ≫ c.pi.hom))) =
            (c.oneA ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (c.oneA ⊗ₘ (c.oneA ≫ c.pi.hom)))) := by
        rw [tensorHom_comp_tensorHom, Category.id_comp]
      have hc_mon :
          (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ 𝟙 (𝟙_ C)) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom =
            (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) := by
        monoidal
      rw [ha1, Category.assoc, associator_naturality]
      slice_lhs 1 3 => rw [hc_mon]
      rw [Category.assoc, ha2]
    have hsm :
        ((λ_ (𝟙_ C)).inv ≫ (c.oneA ⊗ₘ (c.oneA ≫ c.pi.hom))) ≫ c.smul = c.oneA ≫ c.pi.hom := by
      let := c.hopfA.toMonObj
      let := c.modH
      rw [c.smul_def, tensorHom_def', Category.assoc, Category.assoc, ModObj.one_smul_self,
        leftUnitor_naturality, Iso.inv_hom_id_assoc]
    have hfin :
        (λ_ (𝟙_ C)).inv ≫ (c.oneA ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (c.oneA ⊗ₘ (c.oneA ≫ c.pi.hom)))) ≫
            (c.pi.hom ⊗ₘ c.smul) =
          (λ_ (𝟙_ C)).inv ≫ ((c.oneA ≫ c.pi.hom) ⊗ₘ (c.oneA ≫ c.pi.hom)) := by
      rw [tensorHom_comp_tensorHom, hsm]
    rw [hmul, ← Category.assoc (c.oneA ⊗ₘ c.oneA), hc1, reassoc_of% ha, reassoc_of% hfin]
  have hL_id : (λ_ (𝟙_ C)).inv ≫ (c.oneA ⊗ₘ c.oneA) ≫ c.mulA ≫ c.pi.hom = c.oneA ≫ c.pi.hom := by
    let := c.hopfA.toMonObj
    rw [tensorHom_def'_assoc, MonObj.one_mul_assoc, leftUnitor_naturality_assoc,
      Iso.inv_hom_id_assoc]
  have hidem :
      Conv.ofHom (M := 𝟙_ C) (N := c.H) (c.oneA ≫ c.pi.hom) *
          Conv.ofHom (c.oneA ≫ c.pi.hom) =
        Conv.ofHom (c.oneA ≫ c.pi.hom) := by
    apply Conv.ext
    rw [Conv.asHom_mul_eq_tensorHom, Conv.asHom_ofHom]
    change (λ_ (𝟙_ C)).inv ≫ ((c.oneA ≫ c.pi.hom) ⊗ₘ (c.oneA ≫ c.pi.hom)) ≫ c.mulH =
      c.oneA ≫ c.pi.hom
    exact hL.trans hL_id
  have hunit : IsUnit (Conv.ofHom (M := 𝟙_ C) (N := c.H) (c.oneA ≫ c.pi.hom)) := by
    let := c.hopfH
    have hu : IsUnit (Conv.ofHom (M := c.H) (N := c.H) (𝟙 c.H)) :=
      (Conv.unitOfHopfObj c.H).isUnit
    simpa [Conv.mapLeft_ofHom] using hu.map (Conv.mapLeft (c.oneA ≫ c.pi.hom) c.H)
  obtain ⟨u, hu⟩ := hunit
  have heq_u : u * u = u * 1 := by
    apply Units.ext
    simpa [hu] using hidem
  have heq1 : Conv.ofHom (M := 𝟙_ C) (N := c.H) (c.oneA ≫ c.pi.hom) = 1 := by
    rw [← hu, mul_left_cancel heq_u, Units.val_one]
  have h12 := congrArg Conv.asHom heq1
  rw [Conv.asHom_ofHom, Conv.asHom_one] at h12
  simpa using h12

end InvertibleCocycle

/-- A morphism of invertible 1-cocycles `(f, g) : c₁ ⟶ c₂` consists of bialgebra (Hopf algebra)
morphisms `f : c₁.A ⟶ c₂.A` and `g : c₁.H ⟶ c₂.H` commuting with `π` and the module actions. -/
@[ext]
structure InvertibleCocycleHom (c₁ c₂ : InvertibleCocycle C) where
  /-- Hopf algebra morphism `c₁.A ⟶ c₂.A`. -/
  f : c₁.A ⟶ c₂.A
  /-- Hopf algebra morphism `c₁.H ⟶ c₂.H`. -/
  g : c₁.H ⟶ c₂.H
  /-- `f` is a bialgebra morphism `c₁.A ⟶ c₂.A`. -/
  isBimonHom_f :
    let := c₁.hopfA.toBimonObj
    let := c₂.hopfA.toBimonObj
    IsBimonHom f
  /-- `g` is a bialgebra morphism `c₁.H ⟶ c₂.H`. -/
  isBimonHom_g :
    let := c₁.hopfH.toBimonObj
    let := c₂.hopfH.toBimonObj
    IsBimonHom g
  /-- Compatibility with the cocycle isomorphisms: `f ≫ τ = π ≫ g`. -/
  hom_pi : f ≫ c₂.pi.hom = c₁.pi.hom ≫ g
  /-- Compatibility with the module actions: `φ₁ ≫ g = (f ⊗ₘ g) ≫ φ₂`. -/
  hom_smul : c₁.smul ≫ g = (f ⊗ₘ g) ≫ c₂.smul

namespace InvertibleCocycleHom

/-- Identity morphism on an invertible 1-cocycle `c`. -/
def id (c : InvertibleCocycle C) : InvertibleCocycleHom c c where
  f := 𝟙 c.A
  g := 𝟙 c.H
  isBimonHom_f := let := c.hopfA.toBimonObj; ⟨⟩
  isBimonHom_g := let := c.hopfH.toBimonObj; ⟨⟩
  hom_pi := by rw [Category.id_comp, Category.comp_id]
  hom_smul := by rw [id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- Composition of morphisms of invertible 1-cocycles. -/
def comp {c₁ c₂ c₃ : InvertibleCocycle C}
    (u : InvertibleCocycleHom c₁ c₂) (v : InvertibleCocycleHom c₂ c₃) :
    InvertibleCocycleHom c₁ c₃ where
  f := u.f ≫ v.f
  g := u.g ≫ v.g
  isBimonHom_f :=
    let := c₁.hopfA.toBimonObj
    let := c₂.hopfA.toBimonObj
    let := c₃.hopfA.toBimonObj
    have := u.isBimonHom_f
    have := v.isBimonHom_f
    ⟨⟩
  isBimonHom_g :=
    let := c₁.hopfH.toBimonObj
    let := c₂.hopfH.toBimonObj
    let := c₃.hopfH.toBimonObj
    have := u.isBimonHom_g
    have := v.isBimonHom_g
    ⟨⟩
  hom_pi := by rw [Category.assoc, v.hom_pi, reassoc_of% u.hom_pi]
  hom_smul := by
    rw [reassoc_of% u.hom_smul, v.hom_smul, ← tensorHom_comp_tensorHom_assoc]

end InvertibleCocycleHom

/-- Category `IC` of invertible 1-cocycles in `C`. -/
instance : Category (InvertibleCocycle C) where
  Hom := InvertibleCocycleHom
  id := InvertibleCocycleHom.id
  comp := InvertibleCocycleHom.comp
  id_comp u := by ext <;> exact Category.id_comp _
  comp_id u := by ext <;> exact Category.comp_id _
  assoc u v w := by ext <;> exact Category.assoc _ _ _

namespace InvertibleCocycleHom

/-- Extensionality for morphisms in `InvertibleCocycle C`. -/
@[ext]
lemma hom_ext {c₁ c₂ : InvertibleCocycle C} {u v : c₁ ⟶ c₂} (hf : u.f = v.f) (hg : u.g = v.g) :
    u = v :=
  InvertibleCocycleHom.ext hf hg

@[simp]
lemma id_f (c : InvertibleCocycle C) : (𝟙 c : c ⟶ c).f = 𝟙 c.A := rfl

@[simp]
lemma id_g (c : InvertibleCocycle C) : (𝟙 c : c ⟶ c).g = 𝟙 c.H := rfl

@[simp]
lemma comp_f {c₁ c₂ c₃ : InvertibleCocycle C} (u : c₁ ⟶ c₂) (v : c₂ ⟶ c₃) :
    (u ≫ v).f = u.f ≫ v.f := rfl

@[simp]
lemma comp_g {c₁ c₂ c₃ : InvertibleCocycle C} (u : c₁ ⟶ c₂) (v : c₂ ⟶ c₃) :
    (u ≫ v).g = u.g ≫ v.g := rfl

/-- Compatibility with the inverse cocycle isomorphisms: `π⁻¹ ≫ f = g ≫ τ⁻¹`. -/
@[reassoc]
lemma hom_pi_inv {c₁ c₂ : InvertibleCocycle C} (u : c₁ ⟶ c₂) :
    c₁.pi.inv ≫ u.f = u.g ≫ c₂.pi.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← u.hom_pi, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- A morphism of invertible 1-cocycles intertwines the antipodes on `A`. -/
lemma hom_antipodeA {c₁ c₂ : InvertibleCocycle C} (u : c₁ ⟶ c₂) :
    u.f ≫ c₂.antipodeA = c₁.antipodeA ≫ u.f :=
  let := c₁.hopfA
  let := c₂.hopfA
  have := u.isBimonHom_f
  HopfObj.hom_antipode u.f

/-- A morphism of invertible 1-cocycles intertwines the antipodes on `H`. -/
lemma hom_antipodeH {c₁ c₂ : InvertibleCocycle C} (u : c₁ ⟶ c₂) :
    u.g ≫ c₂.antipodeH = c₁.antipodeH ≫ u.g :=
  let := c₁.hopfH
  let := c₂.hopfH
  have := u.isBimonHom_g
  HopfObj.hom_antipode u.g

end InvertibleCocycleHom

end Definitions

section TrivialICFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Trivial invertible 1-cocycle `id_A : A ⟶ A` associated to any Hopf algebra `A : Hopf C`. -/
def hopfToIC (A : Hopf C) : InvertibleCocycle C where
  A := A.X
  H := A.X
  hopfA := A.hopf
  hopfH := A.hopf
  modH := let := A.hopf.toBimonObj; trivialModAction A.X A.X
  isModAlg := let := A.hopf.toBimonObj; isModuleAlgebra_trivial A.X
  pi := Iso.refl A.X
  isComonHom_pi := let := A.hopf.toComonObj; inferInstanceAs (IsComonHom (𝟙 A.X))
  cocycle_eq := by
    let := A.hopf.toBimonObj
    change μ[A.X] ≫ 𝟙 A.X =
      (Δ[A.X] ⊗ₘ 𝟙 A.X) ≫ (α_ A.X A.X A.X).hom ≫
        (𝟙 A.X ⊗ₘ (ε[A.X] ▷ A.X ≫ (λ_ A.X).hom)) ≫ μ[A.X]
    rw [Category.comp_id, tensorHom_id, id_tensorHom]
    calc
      μ[A.X] = (Δ[A.X] ≫ (A.X ◁ ε[A.X]) ≫ (ρ_ A.X).hom) ▷ A.X ≫ μ[A.X] := by
        rw [ComonObj.comul_counit_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
      _ = Δ[A.X] ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫
            (A.X ◁ (ε[A.X] ▷ A.X ≫ (λ_ A.X).hom)) ≫ μ[A.X] := by
        simp only [comp_whiskerRight, Category.assoc]
        congr 1
        rw [← triangle, ← Category.assoc, associator_naturality_middle_assoc]
        simp only [Category.assoc, ← whiskerLeft_comp]

/-- Action formula on `hopfToIC A` matches the trivial action `ε[A.X] ▷ A.X ≫ (λ_ A.X).hom`. -/
@[simp]
lemma hopfToIC_smul (A : Hopf C) :
    (hopfToIC A).smul = @ComonObj.counit C _ _ A.X A.hopf.toComonObj ▷ A.X ≫ (λ_ A.X).hom := rfl

end TrivialICFunctor

section HopfToICFunctor

/-- Functor `H : Hopf C ⥤ InvertibleCocycle C` sending a Hopf algebra `A` to `id_A : A ⟶ A` with
the trivial action `t_A = ε_A ⊗ A`. -/
def hopfToICFunctor (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C] :
    Hopf C ⥤ InvertibleCocycle C where
  obj A := hopfToIC A
  map {A B} f :=
    let := A.hopf.toBimonObj
    let := B.hopf.toBimonObj
    let φ : A.X ⟶ B.X := f.hom.hom.hom
    have hcom : IsComonHom φ :=
      { hom_counit := congrArg Mon.Hom.hom f.hom.isComonHom_hom.hom_counit
        hom_comul := congrArg Mon.Hom.hom f.hom.isComonHom_hom.hom_comul }
    have hmon : IsMonHom φ := f.hom.hom.isMonHom_hom
    have hb : IsBimonHom φ := { toIsMonHom := hmon, toIsComonHom := hcom }
    { f := φ
      g := φ
      isBimonHom_f := hb
      isBimonHom_g := hb
      hom_pi := by
        change φ ≫ (Iso.refl B.X).hom = (Iso.refl A.X).hom ≫ φ
        rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
      hom_smul := by
        change (ε[A.X] ▷ A.X ≫ (λ_ A.X).hom) ≫ φ =
          (φ ⊗ₘ φ) ≫ ε[B.X] ▷ B.X ≫ (λ_ B.X).hom
        rw [Category.assoc, tensorHom_def'_assoc, ← comp_whiskerRight_assoc, hcom.hom_counit,
          whisker_exchange_assoc, leftUnitor_naturality] }
  map_id A := by ext <;> rfl
  map_comp f g := by ext <;> rfl

@[simp]
lemma hopfToICFunctor_obj {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] (A : Hopf C) :
    (hopfToICFunctor C).obj A = hopfToIC A := rfl

@[simp]
lemma hopfToICFunctor_map_f {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] {A B : Hopf C} (f : A ⟶ B) :
    ((hopfToICFunctor C).map f).f = f.hom.hom.hom := rfl

@[simp]
lemma hopfToICFunctor_map_g {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] {A B : Hopf C} (f : A ⟶ B) :
    ((hopfToICFunctor C).map f).g = f.hom.hom.hom := rfl

end HopfToICFunctor

section EquivalenceWithHopfBrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Invertible 1-cocycle `id_H : H₂ ⟶ H₁` associated to a Hopf brace `ℍ`. -/
def braceToIC (ℍ : HopfBrace C) : InvertibleCocycle C where
  A := ℍ.X
  H := ℍ.X
  hopfA := ℍ.hopf₂
  hopfH := ℍ.hopf₁
  modH := ℍ.gammaModObj
  isModAlg := ℍ.isModuleAlgebra_gamma
  pi := Iso.refl ℍ.X
  isComonHom_pi :=
    @IsComonHom.mk C _ _ ℍ.X ℍ.X ℍ.hopf₂.toComonObj ℍ.hopf₁.toComonObj (Iso.refl ℍ.X).hom
      (by rw [Iso.refl_hom, Category.id_comp, ℍ.counit₂_eq])
      (by rw [Iso.refl_hom, Category.id_comp, id_tensorHom_id, Category.comp_id, ℍ.comul₂_eq])
  cocycle_eq := by
    change ℍ.mul₂ ≫ (Iso.refl ℍ.X).hom =
      (@ComonObj.comul C _ _ ℍ.X ℍ.hopf₂.toComonObj ⊗ₘ (Iso.refl ℍ.X).hom) ≫
        (α_ ℍ.X ℍ.X ℍ.X).hom ≫ ((Iso.refl ℍ.X).hom ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁
    rw [Iso.refl_hom, Category.comp_id, ℍ.comul₂_eq, tensorHom_id, id_tensorHom]
    exact ℍ.mul₂_eq_gamma

/-- Action formula on `braceToIC ℍ` equals `ℍ.gamma`. -/
@[simp]
lemma braceToIC_smul (ℍ : HopfBrace C) : (braceToIC ℍ).smul = ℍ.gamma := rfl

/-- Hopf structure `H_π` induced on `c.H` from `c.hopfA` along `c.pi`. -/
@[instance_reducible]
def InvertibleCocycle.hopfPi (c : InvertibleCocycle C) : HopfObj c.H :=
  let := c.hopfA
  let := c.hopfH.toComonObj
  have := c.isComonHom_pi
  hopfObjOfComonIso c.pi

/-- Multiplication formula on `c.hopfPi`. -/
lemma InvertibleCocycle.hopfPi_mul (c : InvertibleCocycle C) :
    c.hopfPi.mul = (c.pi.inv ⊗ₘ c.pi.inv) ≫ c.mulA ≫ c.pi.hom := rfl

/-- Unit formula on `c.hopfPi`. -/
lemma InvertibleCocycle.hopfPi_one (c : InvertibleCocycle C) :
    c.hopfPi.one = c.oneA ≫ c.pi.hom := rfl

/-- Antipode formula on `c.hopfPi`. -/
lemma InvertibleCocycle.hopfPi_antipode (c : InvertibleCocycle C) :
    c.hopfPi.antipode = c.pi.inv ≫ c.antipodeA ≫ c.pi.hom := rfl

/-- Candidate `Γ_H` action on `c.H` constructed from `c.hopfH` and `c.hopfPi`. -/
def InvertibleCocycle.gammaH (c : InvertibleCocycle C) : c.H ⊗ c.H ⟶ c.H :=
  c.comulH ▷ c.H ≫ (α_ c.H c.H c.H).hom ≫ (c.antipodeH ⊗ₘ c.hopfPi.mul) ≫ c.mulH

/-- Relation between `Γ_H` and `φ_H` for any invertible 1-cocycle: `φ_H = Γ_H ∘ (π ⊗ H)`. -/
@[reassoc]
theorem toHopfBrace_gamma_comp_pi (c : InvertibleCocycle C) :
    (c.pi.hom ▷ c.H) ≫ c.gammaH = c.smul := by
  let := c.hopfA.toComonObj
  let := c.hopfH.toComonObj
  have := c.isComonHom_pi
  have hc1 : (c.pi.hom ▷ c.H) ≫ c.comulH ▷ c.H =
      c.comulA ▷ c.H ≫ ((c.pi.hom ⊗ₘ c.pi.hom) ▷ c.H) := by
    rw [← comp_whiskerRight, IsComonHom.hom_comul, comp_whiskerRight]
  have hc2 :
      ((c.pi.hom ⊗ₘ c.pi.hom) ▷ c.H) ≫ (α_ c.H c.H c.H).hom =
        (α_ c.A c.A c.H).hom ≫ (c.pi.hom ⊗ₘ (c.pi.hom ⊗ₘ 𝟙 c.H)) := by
    rw [← tensorHom_id, associator_naturality]
  have hc3 :
      (c.pi.hom ⊗ₘ (c.pi.hom ⊗ₘ 𝟙 c.H)) ≫ (c.antipodeH ⊗ₘ c.hopfPi.mul) =
        ((c.pi.hom ≫ c.antipodeH) ⊗ₘ ((c.comulA ▷ c.H) ≫ (α_ c.A c.A c.H).hom ≫
          (c.pi.hom ⊗ₘ c.smul) ≫ c.mulH)) := by
    rw [tensorHom_comp_tensorHom]
    congr 1
    calc
      (c.pi.hom ⊗ₘ 𝟙 c.H) ≫ c.hopfPi.mul =
          (c.pi.hom ⊗ₘ 𝟙 c.H) ≫ (c.pi.inv ⊗ₘ c.pi.inv) ≫ c.mulA ≫ c.pi.hom := by
        rw [InvertibleCocycle.hopfPi_mul]
      _ = (𝟙 c.A ⊗ₘ c.pi.inv) ≫ c.mulA ≫ c.pi.hom := by
        rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Category.id_comp]
      _ = (𝟙 c.A ⊗ₘ c.pi.inv) ≫ (c.comulA ⊗ₘ c.pi.hom) ≫ (α_ c.A c.A c.H).hom ≫
            (c.pi.hom ⊗ₘ c.smul) ≫ c.mulH := by
        rw [c.cocycle_eq_smul]
      _ = (c.comulA ▷ c.H) ≫ (α_ c.A c.A c.H).hom ≫ (c.pi.hom ⊗ₘ c.smul) ≫ c.mulH := by
        rw [tensorHom_comp_tensorHom_assoc, Category.id_comp, Iso.inv_hom_id, tensorHom_id]
  have hsplit :
      ((c.pi.hom ≫ c.antipodeH) ⊗ₘ
          ((c.comulA ▷ c.H) ≫ (α_ c.A c.A c.H).hom ≫ (c.pi.hom ⊗ₘ c.smul) ≫ c.mulH)) =
        (c.A ◁ (c.comulA ▷ c.H)) ≫ (c.A ◁ (α_ c.A c.A c.H).hom) ≫
          (c.A ◁ (c.pi.hom ▷ (c.A ⊗ c.H))) ≫ (c.A ◁ (c.H ◁ c.smul)) ≫
          ((c.pi.hom ≫ c.antipodeH) ▷ (c.H ⊗ c.H)) ≫ (c.H ◁ c.mulH) := by
    have hs :
        ((c.pi.hom ≫ c.antipodeH) ⊗ₘ ((c.pi.hom ⊗ₘ c.smul) ≫ c.mulH)) =
          (c.A ◁ (c.pi.hom ▷ (c.A ⊗ c.H))) ≫ (c.A ◁ (c.H ◁ c.smul)) ≫
            ((c.pi.hom ≫ c.antipodeH) ▷ (c.H ⊗ c.H)) ≫ (c.H ◁ c.mulH) := by
      rw [tensorHom_def' (c.pi.hom ≫ c.antipodeH), whiskerLeft_comp, Category.assoc,
        ← whisker_exchange, tensorHom_def, whiskerLeft_comp, Category.assoc]
    calc
      ((c.pi.hom ≫ c.antipodeH) ⊗ₘ
          ((c.comulA ▷ c.H) ≫ (α_ c.A c.A c.H).hom ≫ (c.pi.hom ⊗ₘ c.smul) ≫ c.mulH)) =
        (𝟙 c.A ≫ (c.pi.hom ≫ c.antipodeH)) ⊗ₘ
          ((c.comulA ▷ c.H) ≫ (α_ c.A c.A c.H).hom ≫ ((c.pi.hom ⊗ₘ c.smul) ≫ c.mulH)) := by
        rw [Category.id_comp]
      _ = (c.A ◁ (c.comulA ▷ c.H)) ≫
            ((c.pi.hom ≫ c.antipodeH) ⊗ₘ ((α_ c.A c.A c.H).hom ≫
              ((c.pi.hom ⊗ₘ c.smul) ≫ c.mulH))) := by
        rw [← tensorHom_comp_tensorHom, id_tensorHom]
      _ = (c.A ◁ (c.comulA ▷ c.H)) ≫
            ((𝟙 c.A ≫ (c.pi.hom ≫ c.antipodeH)) ⊗ₘ ((α_ c.A c.A c.H).hom ≫
              ((c.pi.hom ⊗ₘ c.smul) ≫ c.mulH))) := by
        rw [Category.id_comp]
      _ = (c.A ◁ (c.comulA ▷ c.H)) ≫ (c.A ◁ (α_ c.A c.A c.H).hom) ≫
            ((c.pi.hom ≫ c.antipodeH) ⊗ₘ ((c.pi.hom ⊗ₘ c.smul) ≫ c.mulH)) := by
        rw [← tensorHom_comp_tensorHom, id_tensorHom]
      _ = (c.A ◁ (c.comulA ▷ c.H)) ≫ (c.A ◁ (α_ c.A c.A c.H).hom) ≫
            (c.A ◁ (c.pi.hom ▷ (c.A ⊗ c.H))) ≫ (c.A ◁ (c.H ◁ c.smul)) ≫
            ((c.pi.hom ≫ c.antipodeH) ▷ (c.H ⊗ c.H)) ≫ (c.H ◁ c.mulH) := by
        rw [hs]
  have hmul_assoc_h :
      ((c.pi.hom ≫ c.antipodeH) ▷ (c.H ⊗ c.H)) ≫ (c.H ◁ c.mulH) ≫ c.mulH =
        (α_ c.A c.H c.H).inv ≫ (((c.pi.hom ≫ c.antipodeH) ▷ c.H) ▷ c.H) ≫
          (c.mulH ▷ c.H) ≫ c.mulH := by
    let := c.hopfH.toMonObj
    have hm : c.H ◁ c.mulH ≫ c.mulH = (α_ c.H c.H c.H).inv ≫ c.mulH ▷ c.H ≫ c.mulH := by
      rw [Iso.eq_inv_comp, MonObj.mul_assoc]
    rw [hm, ← Category.assoc, associator_inv_naturality_left, Category.assoc]
  have hsmul_swap :
      (c.A ◁ (c.H ◁ c.smul)) ≫ (α_ c.A c.H c.H).inv ≫
          (((c.pi.hom ≫ c.antipodeH) ▷ c.H) ▷ c.H) ≫ (c.mulH ▷ c.H) =
        (α_ c.A c.H (c.A ⊗ c.H)).inv ≫
          ((((c.pi.hom ≫ c.antipodeH) ▷ c.H) ≫ c.mulH) ▷ (c.A ⊗ c.H)) ≫ (c.H ◁ c.smul) := by
    have ha :
        (c.A ◁ (c.H ◁ c.smul)) ≫ (α_ c.A c.H c.H).inv =
          (α_ c.A c.H (c.A ⊗ c.H)).inv ≫ ((c.A ⊗ c.H) ◁ c.smul) := by
      rw [associator_inv_naturality_right]
    have hx1 :
        ((c.A ⊗ c.H) ◁ c.smul) ≫ (((c.pi.hom ≫ c.antipodeH) ▷ c.H) ▷ c.H) =
          (((c.pi.hom ≫ c.antipodeH) ▷ c.H) ▷ (c.A ⊗ c.H)) ≫ ((c.H ⊗ c.H) ◁ c.smul) :=
      whisker_exchange ((c.pi.hom ≫ c.antipodeH) ▷ c.H) c.smul
    have hx2 :
        ((c.H ⊗ c.H) ◁ c.smul) ≫ (c.mulH ▷ c.H) =
          (c.mulH ▷ (c.A ⊗ c.H)) ≫ (c.H ◁ c.smul) :=
      whisker_exchange c.mulH c.smul
    rw [reassoc_of% ha, ← Category.assoc ((c.A ⊗ c.H) ◁ c.smul), hx1, Category.assoc, hx2,
      comp_whiskerRight_assoc]
  have hpi_push :
      (c.A ◁ (c.pi.hom ▷ (c.A ⊗ c.H))) ≫ (α_ c.A c.H (c.A ⊗ c.H)).inv =
        (α_ c.A c.A (c.A ⊗ c.H)).inv ≫ ((c.A ◁ c.pi.hom) ▷ (c.A ⊗ c.H)) := by
    rw [associator_inv_naturality_middle]
  have hcom_push :
      (α_ c.A c.A c.H).hom ≫ (c.A ◁ (c.comulA ▷ c.H)) ≫ (c.A ◁ (α_ c.A c.A c.H).hom) ≫
          (α_ c.A c.A (c.A ⊗ c.H)).inv =
        (((c.A ◁ c.comulA) ≫ (α_ c.A c.A c.A).inv) ▷ c.H) ≫ (α_ (c.A ⊗ c.A) c.A c.H).hom := by
    have ha1 :
        (α_ c.A c.A c.H).hom ≫ (c.A ◁ (c.comulA ▷ c.H)) =
          ((c.A ◁ c.comulA) ▷ c.H) ≫ (α_ c.A (c.A ⊗ c.A) c.H).hom := by
      rw [associator_naturality_middle]
    have ha2 :
        (α_ c.A (c.A ⊗ c.A) c.H).hom ≫ (c.A ◁ (α_ c.A c.A c.H).hom) ≫
            (α_ c.A c.A (c.A ⊗ c.H)).inv =
          ((α_ c.A c.A c.A).inv ▷ c.H) ≫ (α_ (c.A ⊗ c.A) c.A c.H).hom := by
      monoidal
    rw [reassoc_of% ha1, ha2, ← comp_whiskerRight_assoc]
  have hcoassoc :
      (c.comulA ▷ c.H) ≫ (((c.A ◁ c.comulA) ≫ (α_ c.A c.A c.A).inv) ▷ c.H) =
        ((c.comulA ≫ (c.comulA ▷ c.A)) ▷ c.H) := by
    rw [← comp_whiskerRight, ComonObj.comul_assoc_flip]
  have hantipode :
      c.comulA ≫ (c.A ◁ c.pi.hom) ≫ ((c.pi.hom ≫ c.antipodeH) ▷ c.H) ≫ c.mulH =
        c.counitA ≫ c.oneH := by
    let := c.hopfH
    have hpair : (c.A ◁ c.pi.hom) ≫ ((c.pi.hom ≫ c.antipodeH) ▷ c.H) =
        (c.pi.hom ⊗ₘ c.pi.hom) ≫ (c.antipodeH ▷ c.H) := by
      rw [comp_whiskerRight, ← tensorHom_def'_assoc]
    rw [← Category.assoc (c.A ◁ c.pi.hom), hpair, Category.assoc,
      ← IsComonHom.hom_comul_assoc (f := c.pi.hom), HopfObj.antipode_left,
      ← Category.assoc, IsComonHom.hom_counit]
  have hfin :
      ((c.comulA ≫ (c.comulA ▷ c.A)) ▷ c.H) ≫ (α_ (c.A ⊗ c.A) c.A c.H).hom ≫
          ((((c.A ◁ c.pi.hom) ≫ ((c.pi.hom ≫ c.antipodeH) ▷ c.H) ≫ c.mulH) ▷ (c.A ⊗ c.H))) ≫
          (c.H ◁ c.smul) ≫ c.mulH =
        c.smul := by
    have ha_l :
        (α_ (c.A ⊗ c.A) c.A c.H).hom ≫
            ((((c.A ◁ c.pi.hom) ≫ ((c.pi.hom ≫ c.antipodeH) ▷ c.H) ≫ c.mulH) ▷ (c.A ⊗ c.H))) =
          ((((((c.A ◁ c.pi.hom) ≫ ((c.pi.hom ≫ c.antipodeH) ▷ c.H) ≫ c.mulH)) ▷ c.A) ▷ c.H)) ≫
            (α_ c.H c.A c.H).hom := by
      rw [associator_naturality_left]
    have hpre :
        ((c.comulA ≫ (c.comulA ▷ c.A)) ▷ c.H) ≫
            ((((((c.A ◁ c.pi.hom) ≫ ((c.pi.hom ≫ c.antipodeH) ▷ c.H) ≫ c.mulH)) ▷ c.A) ▷ c.H)) =
          ((c.comulA ≫ (c.counitA ▷ c.A) ≫ (c.oneH ▷ c.A)) ▷ c.H) := by
      rw [← comp_whiskerRight]
      congr 1
      rw [Category.assoc c.comulA, ← comp_whiskerRight, hantipode, comp_whiskerRight]
    have hmon :
        ((c.comulA ≫ (c.counitA ▷ c.A) ≫ (c.oneH ▷ c.A)) ▷ c.H) ≫ (α_ c.H c.A c.H).hom ≫
            (c.H ◁ c.smul) ≫ c.mulH =
          c.smul := by
      let := c.hopfH.toMonObj
      rw [ComonObj.counit_comul_assoc, comp_whiskerRight_assoc,
        associator_naturality_left_assoc, ← whisker_exchange_assoc, MonObj.one_mul,
        leftUnitor_naturality]
      have hl : ((λ_ c.A).inv ▷ c.H) ≫ (α_ (𝟙_ C) c.A c.H).hom ≫ (λ_ (c.A ⊗ c.H)).hom =
          𝟙 (c.A ⊗ c.H) := by
        monoidal
      rw [reassoc_of% hl]
    rw [reassoc_of% ha_l, reassoc_of% hpre, hmon]
  dsimp only [InvertibleCocycle.gammaH]
  rw [← Category.assoc (c.pi.hom ▷ c.H), hc1, Category.assoc, reassoc_of% hc2,
    reassoc_of% hc3, hsplit]
  simp only [Category.assoc]
  rw [hmul_assoc_h, reassoc_of% hsmul_swap, reassoc_of% hpi_push]
  slice_lhs 2 5 => rw [hcom_push]
  simp only [Category.assoc]
  rw [← Category.assoc (c.comulA ▷ c.H), hcoassoc]
  rw [← comp_whiskerRight_assoc (c.A ◁ c.pi.hom)]
  exact hfin

/-- Express `Γ_H` in terms of `φ_H` and `π⁻¹`: `Γ_H = (π⁻¹ ▷ H) ≫ φ_H`. -/
@[reassoc]
lemma InvertibleCocycle.gammaH_eq (c : InvertibleCocycle C) :
    c.gammaH = (c.pi.inv ▷ c.H) ≫ c.smul := by
  rw [← toHopfBrace_gamma_comp_pi c, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp]

/-- Reconstruction of `μ_{H_π}` from `μ_H` and `Γ_H`. -/
@[reassoc]
lemma InvertibleCocycle.hopfPi_mul_eq_gammaH (c : InvertibleCocycle C) :
    c.hopfPi.mul = c.comulH ▷ c.H ≫ (α_ c.H c.H c.H).hom ≫ (c.H ◁ c.gammaH) ≫ c.mulH := by
  let := c.hopfA.toComonObj
  let := c.hopfH.toComonObj
  have := c.isComonHom_pi
  have hcomp : (c.pi.hom ⊗ₘ c.pi.hom) ≫ c.hopfPi.mul =
      (c.pi.hom ⊗ₘ c.pi.hom) ≫
        (c.comulH ▷ c.H ≫ (α_ c.H c.H c.H).hom ≫ (c.H ◁ c.gammaH) ≫ c.mulH) := by
    have hL : (c.pi.hom ⊗ₘ c.pi.hom) ≫ c.hopfPi.mul = c.mulA ≫ c.pi.hom := by
      rw [InvertibleCocycle.hopfPi_mul, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
        id_tensorHom_id, Category.id_comp]
    have hR : (c.pi.hom ⊗ₘ c.pi.hom) ≫
          c.comulH ▷ c.H ≫ (α_ c.H c.H c.H).hom ≫ (c.H ◁ c.gammaH) ≫ c.mulH =
        c.mulA ≫ c.pi.hom := by
      calc
        (c.pi.hom ⊗ₘ c.pi.hom) ≫
            c.comulH ▷ c.H ≫ (α_ c.H c.H c.H).hom ≫ (c.H ◁ c.gammaH) ≫ c.mulH =
          (c.A ◁ c.pi.hom) ≫ (c.pi.hom ▷ c.H) ≫
            c.comulH ▷ c.H ≫ (α_ c.H c.H c.H).hom ≫ (c.H ◁ c.gammaH) ≫ c.mulH := by
          rw [tensorHom_def', Category.assoc]
        _ = (c.A ◁ c.pi.hom) ≫ c.comulA ▷ c.H ≫ ((c.pi.hom ⊗ₘ c.pi.hom) ▷ c.H) ≫
              (α_ c.H c.H c.H).hom ≫ (c.H ◁ c.gammaH) ≫ c.mulH := by
          slice_lhs 2 3 => rw [← comp_whiskerRight, IsComonHom.hom_comul, comp_whiskerRight]
          simp only [Category.assoc]
        _ = (c.comulA ⊗ₘ c.pi.hom) ≫ (α_ c.A c.A c.H).hom ≫
              (c.pi.hom ⊗ₘ (c.pi.hom ⊗ₘ 𝟙 c.H)) ≫ (c.H ◁ c.gammaH) ≫ c.mulH := by
          rw [← tensorHom_def'_assoc, ← tensorHom_id, associator_naturality_assoc]
        _ = (c.comulA ⊗ₘ c.pi.hom) ≫ (α_ c.A c.A c.H).hom ≫
              (c.pi.hom ⊗ₘ c.smul) ≫ c.mulH := by
          congr 2
          rw [← id_tensorHom c.H c.gammaH, ← Category.assoc (c.pi.hom ⊗ₘ (c.pi.hom ⊗ₘ 𝟙 c.H)),
            tensorHom_comp_tensorHom, Category.comp_id, tensorHom_id,
            toHopfBrace_gamma_comp_pi c]
        _ = c.mulA ≫ c.pi.hom := c.cocycle_eq_smul.symm
    exact hL.trans hR.symm
  have hpre := congrArg (fun k ↦ (c.pi.inv ⊗ₘ c.pi.inv) ≫ k) hcomp
  simpa only [← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id,
    Category.id_comp] using hpre

/-- Multiplicative equivariance of `Γ_H`: `(H ◁ μ_H) ≫ Γ_H = ... ≫ (Γ_H ⊗ₘ Γ_H) ≫ μ_H`. -/
lemma InvertibleCocycle.gammaH_mul_smul (c : InvertibleCocycle C) :
    (c.H ◁ c.mulH) ≫ c.gammaH =
      c.comulH ▷ (c.H ⊗ c.H) ≫ tensorμ c.H c.H c.H c.H ≫ (c.gammaH ⊗ₘ c.gammaH) ≫ c.mulH := by
  let := c.hopfA.toComonObj
  let := c.hopfH.toComonObj
  have := c.isComonHom_pi
  have hsm :
      (c.A ◁ c.mulH) ≫ c.smul =
        c.comulA ▷ (c.H ⊗ c.H) ≫ tensorμ c.A c.A c.H c.H ≫ (c.smul ⊗ₘ c.smul) ≫ c.mulH := by
    let := c.hopfA.toBimonObj
    let := c.hopfH.toMonObj
    let := c.modH
    simpa only [InvertibleCocycle.smul_def] using c.isModAlg.smul_mul
  have hpre := congrArg (fun k ↦ (c.pi.inv ▷ (c.H ⊗ c.H)) ≫ k) hsm
  have hL : (c.pi.inv ▷ (c.H ⊗ c.H)) ≫ (c.A ◁ c.mulH) ≫ c.smul =
      (c.H ◁ c.mulH) ≫ c.gammaH := by
    rw [← whisker_exchange_assoc, InvertibleCocycle.gammaH_eq]
  have hR :
      (c.pi.inv ▷ (c.H ⊗ c.H)) ≫ c.comulA ▷ (c.H ⊗ c.H) ≫ tensorμ c.A c.A c.H c.H ≫
          (c.smul ⊗ₘ c.smul) ≫ c.mulH =
        c.comulH ▷ (c.H ⊗ c.H) ≫ tensorμ c.H c.H c.H c.H ≫ (c.gammaH ⊗ₘ c.gammaH) ≫ c.mulH := by
    rw [← comp_whiskerRight_assoc, IsComonHom.hom_comul (f := c.pi.inv), comp_whiskerRight_assoc,
      tensorμ_natural_left_assoc, tensorHom_comp_tensorHom_assoc,
      ← InvertibleCocycle.gammaH_eq]
  exact hL.symm.trans (hpre.trans hR)

/-- Counit compatibility of `Γ_H`: `Γ_H ≫ ε_H = (ε_H ⊗ₘ ε_H) ≫ (λ_ (𝟙_ C)).hom`. -/
@[reassoc]
lemma InvertibleCocycle.gammaH_counit (c : InvertibleCocycle C) :
    c.gammaH ≫ c.counitH = (c.counitH ⊗ₘ c.counitH) ≫ (λ_ (𝟙_ C)).hom := by
  let := c.hopfH
  let := ComonObj.instTensorUnit C
  have hc_pi : c.hopfPi.mul ≫ c.counitH = (c.counitH ⊗ₘ c.counitH) ≫ (λ_ (𝟙_ C)).hom := by
    let := c.hopfPi.toBimonObj
    exact Bimon.mul_counit c.H
  have hc_H : c.mulH ≫ c.counitH = (c.counitH ⊗ₘ c.counitH) ≫ (λ_ (𝟙_ C)).hom :=
    Bimon.mul_counit c.H
  have hs :
      (c.counitH ⊗ₘ ((c.counitH ⊗ₘ c.counitH) ≫ (λ_ (𝟙_ C)).hom)) =
        (c.counitH ⊗ₘ (c.counitH ⊗ₘ c.counitH)) ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).hom) := by
    rw [← Category.comp_id c.counitH, ← id_tensorHom (𝟙_ C) (λ_ (𝟙_ C)).hom,
      ← tensorHom_comp_tensorHom, Category.comp_id]
  have h2 :
      (c.antipodeH ⊗ₘ c.hopfPi.mul) ≫ (c.counitH ⊗ₘ c.counitH) =
        (c.counitH ⊗ₘ (c.counitH ⊗ₘ c.counitH)) ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).hom) := by
    rw [tensorHom_comp_tensorHom, HopfObj.antipode_counit, hc_pi, hs]
  have hsplit :
      ((c.counitH ⊗ₘ c.counitH) ⊗ₘ c.counitH) =
        ((c.counitH ▷ c.H) ▷ c.H) ≫ ((𝟙_ C ◁ c.counitH) ⊗ₘ c.counitH) := by
    calc
      ((c.counitH ⊗ₘ c.counitH) ⊗ₘ c.counitH) =
          (((c.counitH ▷ c.H) ≫ (𝟙_ C ◁ c.counitH)) ⊗ₘ (𝟙 c.H ≫ c.counitH)) := by
        rw [tensorHom_def c.counitH c.counitH, Category.id_comp]
      _ = ((c.counitH ▷ c.H) ▷ c.H) ≫ ((𝟙_ C ◁ c.counitH) ⊗ₘ c.counitH) := by
        rw [← tensorHom_comp_tensorHom, tensorHom_id]
  have ha :
      ((𝟙_ C ◁ c.counitH) ⊗ₘ c.counitH) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom =
        (α_ (𝟙_ C) c.H c.H).hom ≫ (𝟙_ C ◁ (c.counitH ⊗ₘ c.counitH)) := by
    simpa only [id_tensorHom] using associator_naturality (𝟙 (𝟙_ C)) c.counitH c.counitH
  have hm1 : ((λ_ c.H).inv ▷ c.H) ≫ (α_ (𝟙_ C) c.H c.H).hom = (λ_ (c.H ⊗ c.H)).inv := by
    monoidal
  have hm2 :
      (λ_ (𝟙_ C ⊗ 𝟙_ C)).inv ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).hom) ≫ (λ_ (𝟙_ C)).hom =
        (λ_ (𝟙_ C)).hom := by
    monoidal
  dsimp only [InvertibleCocycle.gammaH]
  simp only [Category.assoc]
  rw [hc_H, reassoc_of% h2, ← associator_naturality_assoc, hsplit]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, ComonObj.counit_comul, reassoc_of% ha, reassoc_of% hm1,
    ← leftUnitor_inv_naturality_assoc, hm2]

/-- Counit compatibility of `φ_H` for any invertible 1-cocycle: `φ_H ≫ ε_H = ε_A ⊗ ε_H`. -/
@[reassoc]
theorem InvertibleCocycle.counit_smul (c : InvertibleCocycle C) :
    c.smul ≫ c.counitH = (c.counitA ⊗ₘ c.counitH) ≫ (λ_ (𝟙_ C)).hom := by
  let := c.hopfA.toComonObj
  let := c.hopfH.toComonObj
  have := c.isComonHom_pi
  rw [← toHopfBrace_gamma_comp_pi c, Category.assoc, c.gammaH_counit, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, IsComonHom.hom_counit, Category.id_comp]

/-- The Hopf brace `ℍ_π = (H, H_π)` induced by an invertible 1-cocycle `π : A ≅ H`. -/
def InvertibleCocycle.toHopfBrace (c : InvertibleCocycle C) : HopfBrace C where
  X := c.H
  hopf₁ := c.hopfH
  hopf₂ := c.hopfPi
  comon_eq := rfl
  brace_compat := by
    let := c.hopfH.toComonObj
    change c.H ◁ c.mulH ≫ c.hopfPi.mul =
      c.comulH ▷ (c.H ⊗ c.H) ≫ tensorμ c.H c.H c.H c.H ≫ (c.hopfPi.mul ⊗ₘ c.gammaH) ≫ c.mulH
    have hm_swap :
        (c.H ◁ (c.gammaH ⊗ₘ c.gammaH)) ≫ (c.H ◁ c.mulH) ≫ c.mulH =
          (α_ c.H (c.H ⊗ c.H) (c.H ⊗ c.H)).inv ≫
            (((c.H ◁ c.gammaH) ≫ c.mulH) ⊗ₘ c.gammaH) ≫ c.mulH := by
      have ha : (c.H ◁ c.mulH) ≫ c.mulH =
          (α_ c.H c.H c.H).inv ≫ (c.mulH ▷ c.H) ≫ c.mulH := by
        rw [Iso.eq_inv_comp, c.hopfH.mul_assoc]
      have hmid :
          (c.H ◁ (c.gammaH ⊗ₘ c.gammaH)) ≫ (α_ c.H c.H c.H).inv =
            (α_ c.H (c.H ⊗ c.H) (c.H ⊗ c.H)).inv ≫ ((c.H ◁ c.gammaH) ▷ (c.H ⊗ c.H)) ≫
              ((c.H ⊗ c.H) ◁ c.gammaH) := by
        calc
          (c.H ◁ (c.gammaH ⊗ₘ c.gammaH)) ≫ (α_ c.H c.H c.H).inv =
            (c.H ◁ (c.gammaH ▷ (c.H ⊗ c.H))) ≫ (c.H ◁ (c.H ◁ c.gammaH)) ≫
              (α_ c.H c.H c.H).inv := by
            rw [tensorHom_def, whiskerLeft_comp, Category.assoc]
          _ = (c.H ◁ (c.gammaH ▷ (c.H ⊗ c.H))) ≫ (α_ c.H c.H (c.H ⊗ c.H)).inv ≫
                ((c.H ⊗ c.H) ◁ c.gammaH) := by
            rw [associator_inv_naturality_right]
          _ = (α_ c.H (c.H ⊗ c.H) (c.H ⊗ c.H)).inv ≫ ((c.H ◁ c.gammaH) ▷ (c.H ⊗ c.H)) ≫
                ((c.H ⊗ c.H) ◁ c.gammaH) := by
            rw [associator_inv_naturality_middle_assoc]
      have hprod :
          ((c.H ◁ c.gammaH) ▷ (c.H ⊗ c.H)) ≫ ((c.H ⊗ c.H) ◁ c.gammaH) ≫ (c.mulH ▷ c.H) =
            (((c.H ◁ c.gammaH) ≫ c.mulH) ⊗ₘ c.gammaH) := by
        rw [← whisker_exchange_assoc, ← comp_whiskerRight, ← tensorHom_def']
      rw [ha, reassoc_of% hmid, reassoc_of% hprod]
    have hrecomb :
        ((c.comulH ▷ c.H ≫ (α_ c.H c.H c.H).hom) ▷ (c.H ⊗ c.H)) ≫
            (((c.H ◁ c.gammaH) ≫ c.mulH) ⊗ₘ c.gammaH) =
          (c.hopfPi.mul ⊗ₘ c.gammaH) := by
      rw [← tensorHom_id _ (c.H ⊗ c.H), tensorHom_comp_tensorHom, Category.id_comp]
      congr 1
      simp only [Category.assoc]
      exact c.hopfPi_mul_eq_gammaH.symm
    calc
      c.H ◁ c.mulH ≫ c.hopfPi.mul =
        (c.H ◁ c.mulH) ≫ c.comulH ▷ c.H ≫ (α_ c.H c.H c.H).hom ≫
          (c.H ◁ c.gammaH) ≫ c.mulH := by rw [c.hopfPi_mul_eq_gammaH]
      _ = c.comulH ▷ (c.H ⊗ c.H) ≫ (α_ c.H c.H (c.H ⊗ c.H)).hom ≫
            (c.H ◁ ((c.H ◁ c.mulH) ≫ c.gammaH)) ≫ c.mulH := by
          rw [whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
      _ = c.comulH ▷ (c.H ⊗ c.H) ≫ (α_ c.H c.H (c.H ⊗ c.H)).hom ≫
            (c.H ◁ (c.comulH ▷ (c.H ⊗ c.H))) ≫ (c.H ◁ tensorμ c.H c.H c.H c.H) ≫
            (c.H ◁ (c.gammaH ⊗ₘ c.gammaH)) ≫ (c.H ◁ c.mulH) ≫ c.mulH := by
          rw [c.gammaH_mul_smul]
          simp only [whiskerLeft_comp, Category.assoc]
      _ = (c.comulH ▷ (c.H ⊗ c.H) ≫ (α_ c.H c.H (c.H ⊗ c.H)).hom ≫
            (c.H ◁ (c.comulH ▷ (c.H ⊗ c.H))) ≫ (c.H ◁ tensorμ c.H c.H c.H c.H) ≫
            (α_ c.H (c.H ⊗ c.H) (c.H ⊗ c.H)).inv) ≫
            (((c.H ◁ c.gammaH) ≫ c.mulH) ⊗ₘ c.gammaH) ≫ c.mulH := by
          rw [hm_swap]; simp only [Category.assoc]
      _ = c.comulH ▷ (c.H ⊗ c.H) ≫ tensorμ c.H c.H c.H c.H ≫
            (c.hopfPi.mul ⊗ₘ c.gammaH) ≫ c.mulH := by
          rw [comul_tensorμ_double_bridge c.H]
          simp only [Category.assoc]
          rw [reassoc_of% hrecomb]

@[simp]
lemma InvertibleCocycle.toHopfBrace_gamma (c : InvertibleCocycle C) :
    c.toHopfBrace.gamma = c.gammaH := rfl

@[simp]
lemma InvertibleCocycle.toHopfBrace_X (c : InvertibleCocycle C) : c.toHopfBrace.X = c.H := rfl

@[simp]
lemma InvertibleCocycle.toHopfBrace_hopf₁ (c : InvertibleCocycle C) :
    c.toHopfBrace.hopf₁ = c.hopfH := rfl

@[simp]
lemma InvertibleCocycle.toHopfBrace_hopf₂ (c : InvertibleCocycle C) :
    c.toHopfBrace.hopf₂ = c.hopfPi := rfl

end EquivalenceWithHopfBrace

section EquivalenceFunctors

/-- Functor `E : HopfBrace C ⥤ InvertibleCocycle C`. -/
def braceToICFunctor (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C] :
    HopfBrace C ⥤ InvertibleCocycle C where
  obj ℍ := braceToIC ℍ
  map {ℍ 𝔹} x :=
    { f := x.hom
      g := x.hom
      isBimonHom_f := x.isBimonHom₂
      isBimonHom_g := x.isBimonHom₁
      hom_pi := by
        change x.hom ≫ (Iso.refl 𝔹.X).hom = (Iso.refl ℍ.X).hom ≫ x.hom
        rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
      hom_smul := by
        change ℍ.gamma ≫ x.hom = (x.hom ⊗ₘ x.hom) ≫ 𝔹.gamma
        exact x.hom_gamma.symm }
  map_id ℍ := by ext <;> rfl
  map_comp x y := by ext <;> rfl

@[simp]
lemma braceToICFunctor_obj {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] (ℍ : HopfBrace C) :
    (braceToICFunctor C).obj ℍ = braceToIC ℍ := rfl

@[simp]
lemma braceToICFunctor_map_f {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] {ℍ 𝔹 : HopfBrace C} (x : ℍ ⟶ 𝔹) :
    ((braceToICFunctor C).map x).f = x.hom := rfl

@[simp]
lemma braceToICFunctor_map_g {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] {ℍ 𝔹 : HopfBrace C} (x : ℍ ⟶ 𝔹) :
    ((braceToICFunctor C).map x).g = x.hom := rfl

/-- Functor `Q : InvertibleCocycle C ⥤ HopfBrace C` sending `π : A ≅ H` to `ℍ_π = (H, H_π)` and
`(f, g)` to `g`. -/
def icToBraceFunctor (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C] :
    InvertibleCocycle C ⥤ HopfBrace C where
  obj c := c.toHopfBrace
  map {c₁ c₂} u :=
    have hg := u.isBimonHom_g
    have hf := u.isBimonHom_f
    @HopfBraceHom.mk C _ _ _ _ _ u.g
      (@IsBimonHom.mk C _ _ _ c₁.toHopfBrace.X c₂.toHopfBrace.X
        c₁.toHopfBrace.hopf₁.toBimonObj c₂.toHopfBrace.hopf₁.toBimonObj u.g
        hg.toIsMonHom hg.toIsComonHom)
      (@IsBimonHom.mk C _ _ _ c₁.toHopfBrace.X c₂.toHopfBrace.X
        c₁.toHopfBrace.hopf₂.toBimonObj c₂.toHopfBrace.hopf₂.toBimonObj u.g
        (@IsMonHom.mk C _ _ c₁.H c₂.H c₁.hopfPi.toMonObj c₂.hopfPi.toMonObj u.g
          (by
            change (c₁.oneA ≫ c₁.pi.hom) ≫ u.g = c₂.oneA ≫ c₂.pi.hom
            rw [Category.assoc, ← u.hom_pi, ← Category.assoc]
            congr 1
            let := c₁.hopfA.toBimonObj
            let := c₂.hopfA.toBimonObj
            exact hf.toIsMonHom.one_hom)
          (by
            change ((c₁.pi.inv ⊗ₘ c₁.pi.inv) ≫ c₁.mulA ≫ c₁.pi.hom) ≫ u.g =
              (u.g ⊗ₘ u.g) ≫ (c₂.pi.inv ⊗ₘ c₂.pi.inv) ≫ c₂.mulA ≫ c₂.pi.hom
            rw [Category.assoc, Category.assoc, ← u.hom_pi, ← Category.assoc c₁.mulA,
              let := c₁.hopfA.toBimonObj; let := c₂.hopfA.toBimonObj; hf.toIsMonHom.mul_hom,
              Category.assoc, ← Category.assoc (c₁.pi.inv ⊗ₘ c₁.pi.inv),
              tensorHom_comp_tensorHom, u.hom_pi_inv, ← tensorHom_comp_tensorHom_assoc]))
        (@IsComonHom.mk C _ _ c₁.H c₂.H c₁.hopfPi.toComonObj c₂.hopfPi.toComonObj u.g
          hg.toIsComonHom.hom_counit hg.toIsComonHom.hom_comul))
  map_id c := by ext; rfl
  map_comp u v := by ext; rfl

@[simp]
lemma icToBraceFunctor_obj {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] (c : InvertibleCocycle C) :
    (icToBraceFunctor C).obj c = c.toHopfBrace := rfl

@[simp]
lemma icToBraceFunctor_map_hom {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] {c₁ c₂ : InvertibleCocycle C} (u : c₁ ⟶ c₂) :
    ((icToBraceFunctor C).map u).hom = u.g := rfl

section
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Natural isomorphism `Q(E(ℍ)) ≅ ℍ` induced by `𝟙 ℍ.X`. -/
def braceToICCompICToBraceIso (ℍ : HopfBrace C) :
    (icToBraceFunctor C).obj ((braceToICFunctor C).obj ℍ) ≅ ℍ where
  hom :=
    let 𝔹 := (icToBraceFunctor C).obj ((braceToICFunctor C).obj ℍ)
    { hom := (𝟙 ℍ.X : 𝔹.X ⟶ ℍ.X)
      isBimonHom₁ :=
        @IsBimonHom.mk C _ _ _ 𝔹.X ℍ.X 𝔹.hopf₁.toBimonObj ℍ.hopf₁.toBimonObj (𝟙 ℍ.X)
          (@IsMonHom.mk C _ _ ℍ.X ℍ.X ℍ.hopf₁.toMonObj ℍ.hopf₁.toMonObj (𝟙 ℍ.X)
            (by change ℍ.one₁ ≫ 𝟙 ℍ.X = ℍ.one₁; rw [Category.comp_id])
            (by
              change ℍ.mul₁ ≫ 𝟙 ℍ.X = (𝟙 ℍ.X ⊗ₘ 𝟙 ℍ.X) ≫ ℍ.mul₁
              rw [id_tensorHom_id, Category.id_comp, Category.comp_id]))
          (@IsComonHom.mk C _ _ ℍ.X ℍ.X ℍ.hopf₁.toComonObj ℍ.hopf₁.toComonObj (𝟙 ℍ.X)
            (by change 𝟙 ℍ.X ≫ ℍ.counit = ℍ.counit; rw [Category.id_comp])
            (by
              change 𝟙 ℍ.X ≫ ℍ.comul = ℍ.comul ≫ (𝟙 ℍ.X ⊗ₘ 𝟙 ℍ.X)
              rw [Category.id_comp, id_tensorHom_id, Category.comp_id]))
      isBimonHom₂ :=
        @IsBimonHom.mk C _ _ _ 𝔹.X ℍ.X 𝔹.hopf₂.toBimonObj ℍ.hopf₂.toBimonObj (𝟙 ℍ.X)
          (@IsMonHom.mk C _ _ 𝔹.X ℍ.X 𝔹.hopf₂.toMonObj ℍ.hopf₂.toMonObj (𝟙 ℍ.X)
            (by
              change (ℍ.one₂ ≫ (Iso.refl ℍ.X).hom) ≫ 𝟙 ℍ.X = ℍ.one₂
              rw [Iso.refl_hom, Category.comp_id, Category.comp_id])
            (by
              change (((Iso.refl ℍ.X).inv ⊗ₘ (Iso.refl ℍ.X).inv) ≫ ℍ.mul₂ ≫
                (Iso.refl ℍ.X).hom) ≫ 𝟙 ℍ.X = (𝟙 ℍ.X ⊗ₘ 𝟙 ℍ.X) ≫ ℍ.mul₂
              simp only [Iso.refl_inv, Iso.refl_hom, id_tensorHom_id, Category.id_comp,
                Category.comp_id]))
          (@IsComonHom.mk C _ _ 𝔹.X ℍ.X 𝔹.hopf₂.toComonObj ℍ.hopf₂.toComonObj (𝟙 ℍ.X)
            (by
              change 𝟙 ℍ.X ≫ @ComonObj.counit C _ _ ℍ.X ℍ.hopf₂.toComonObj =
                @ComonObj.counit C _ _ ℍ.X ℍ.hopf₁.toComonObj
              rw [Category.id_comp, ℍ.counit₂_eq])
            (by
              change 𝟙 ℍ.X ≫ @ComonObj.comul C _ _ ℍ.X ℍ.hopf₂.toComonObj =
                @ComonObj.comul C _ _ ℍ.X ℍ.hopf₁.toComonObj ≫ (𝟙 ℍ.X ⊗ₘ 𝟙 ℍ.X)
              rw [Category.id_comp, id_tensorHom_id, Category.comp_id, ℍ.comul₂_eq])) }
  inv :=
    let 𝔹 := (icToBraceFunctor C).obj ((braceToICFunctor C).obj ℍ)
    { hom := (𝟙 ℍ.X : ℍ.X ⟶ 𝔹.X)
      isBimonHom₁ :=
        @IsBimonHom.mk C _ _ _ ℍ.X 𝔹.X ℍ.hopf₁.toBimonObj 𝔹.hopf₁.toBimonObj (𝟙 ℍ.X)
          (@IsMonHom.mk C _ _ ℍ.X ℍ.X ℍ.hopf₁.toMonObj ℍ.hopf₁.toMonObj (𝟙 ℍ.X)
            (by change ℍ.one₁ ≫ 𝟙 ℍ.X = ℍ.one₁; rw [Category.comp_id])
            (by
              change ℍ.mul₁ ≫ 𝟙 ℍ.X = (𝟙 ℍ.X ⊗ₘ 𝟙 ℍ.X) ≫ ℍ.mul₁
              rw [id_tensorHom_id, Category.id_comp, Category.comp_id]))
          (@IsComonHom.mk C _ _ ℍ.X ℍ.X ℍ.hopf₁.toComonObj ℍ.hopf₁.toComonObj (𝟙 ℍ.X)
            (by change 𝟙 ℍ.X ≫ ℍ.counit = ℍ.counit; rw [Category.id_comp])
            (by
              change 𝟙 ℍ.X ≫ ℍ.comul = ℍ.comul ≫ (𝟙 ℍ.X ⊗ₘ 𝟙 ℍ.X)
              rw [Category.id_comp, id_tensorHom_id, Category.comp_id]))
      isBimonHom₂ :=
        @IsBimonHom.mk C _ _ _ ℍ.X 𝔹.X ℍ.hopf₂.toBimonObj 𝔹.hopf₂.toBimonObj (𝟙 ℍ.X)
          (@IsMonHom.mk C _ _ ℍ.X 𝔹.X ℍ.hopf₂.toMonObj 𝔹.hopf₂.toMonObj (𝟙 ℍ.X)
            (by
              change ℍ.one₂ ≫ 𝟙 ℍ.X = ℍ.one₂ ≫ (Iso.refl ℍ.X).hom
              rw [Iso.refl_hom])
            (by
              change ℍ.mul₂ ≫ 𝟙 ℍ.X = (𝟙 ℍ.X ⊗ₘ 𝟙 ℍ.X) ≫
                ((Iso.refl ℍ.X).inv ⊗ₘ (Iso.refl ℍ.X).inv) ≫ ℍ.mul₂ ≫ (Iso.refl ℍ.X).hom
              simp only [Iso.refl_inv, Iso.refl_hom, id_tensorHom_id, Category.id_comp,
                Category.comp_id]))
          (@IsComonHom.mk C _ _ ℍ.X 𝔹.X ℍ.hopf₂.toComonObj 𝔹.hopf₂.toComonObj (𝟙 ℍ.X)
            (by
              change 𝟙 ℍ.X ≫ @ComonObj.counit C _ _ ℍ.X ℍ.hopf₁.toComonObj =
                @ComonObj.counit C _ _ ℍ.X ℍ.hopf₂.toComonObj
              rw [Category.id_comp, ℍ.counit₂_eq])
            (by
              change 𝟙 ℍ.X ≫ @ComonObj.comul C _ _ ℍ.X ℍ.hopf₁.toComonObj =
                @ComonObj.comul C _ _ ℍ.X ℍ.hopf₂.toComonObj ≫ (𝟙 ℍ.X ⊗ₘ 𝟙 ℍ.X)
              rw [Category.id_comp, id_tensorHom_id, Category.comp_id, ℍ.comul₂_eq])) }
  hom_inv_id := by ext; exact Category.id_comp _
  inv_hom_id := by ext; exact Category.id_comp _

/-- Canonical isomorphism `(π, id_H) : c ≅ E(Q(c))` in `InvertibleCocycle C`. -/
def icEquivToHopfBraceUnitIso (c : InvertibleCocycle C) :
    c ≅ (braceToICFunctor C).obj ((icToBraceFunctor C).obj c) where
  hom :=
    let d := (braceToICFunctor C).obj ((icToBraceFunctor C).obj c)
    { f := (c.pi.hom : c.A ⟶ d.A)
      g := (𝟙 c.H : c.H ⟶ d.H)
      isBimonHom_f :=
        @IsBimonHom.mk C _ _ _ c.A d.A c.hopfA.toBimonObj d.hopfA.toBimonObj c.pi.hom
          (let := c.hopfA
           let := c.hopfH.toComonObj
           have := c.isComonHom_pi
           hopfObjOfComonIso_isMonHom c.pi)
          c.isComonHom_pi
      isBimonHom_g :=
        @IsBimonHom.mk C _ _ _ c.H d.H c.hopfH.toBimonObj d.hopfH.toBimonObj (𝟙 c.H)
          (@IsMonHom.mk C _ _ c.H c.H c.hopfH.toMonObj c.hopfH.toMonObj (𝟙 c.H)
            (by change c.oneH ≫ 𝟙 c.H = c.oneH; rw [Category.comp_id])
            (by
              change c.mulH ≫ 𝟙 c.H = (𝟙 c.H ⊗ₘ 𝟙 c.H) ≫ c.mulH
              rw [id_tensorHom_id, Category.id_comp, Category.comp_id]))
          (@IsComonHom.mk C _ _ c.H c.H c.hopfH.toComonObj c.hopfH.toComonObj (𝟙 c.H)
            (by change 𝟙 c.H ≫ c.counitH = c.counitH; rw [Category.id_comp])
            (by
              change 𝟙 c.H ≫ c.comulH = c.comulH ≫ (𝟙 c.H ⊗ₘ 𝟙 c.H)
              rw [Category.id_comp, id_tensorHom_id, Category.comp_id]))
      hom_pi := by
        change c.pi.hom ≫ (Iso.refl c.H).hom = c.pi.hom ≫ 𝟙 c.H
        rw [Iso.refl_hom]
      hom_smul := by
        change c.smul ≫ 𝟙 c.H = (c.pi.hom ⊗ₘ 𝟙 c.H) ≫ c.gammaH
        rw [Category.comp_id, tensorHom_id, toHopfBrace_gamma_comp_pi] }
  inv :=
    let d := (braceToICFunctor C).obj ((icToBraceFunctor C).obj c)
    { f := (c.pi.inv : d.A ⟶ c.A)
      g := (𝟙 c.H : d.H ⟶ c.H)
      isBimonHom_f :=
        @IsBimonHom.mk C _ _ _ d.A c.A d.hopfA.toBimonObj c.hopfA.toBimonObj c.pi.inv
          (@IsMonHom.mk C _ _ d.A c.A d.hopfA.toMonObj c.hopfA.toMonObj c.pi.inv
            (by
              change (c.oneA ≫ c.pi.hom) ≫ c.pi.inv = c.oneA
              rw [Category.assoc, Iso.hom_inv_id, Category.comp_id])
            (by
              change ((c.pi.inv ⊗ₘ c.pi.inv) ≫ c.mulA ≫ c.pi.hom) ≫ c.pi.inv =
                (c.pi.inv ⊗ₘ c.pi.inv) ≫ c.mulA
              rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]))
          (let := c.hopfA.toComonObj
           let := c.hopfH.toComonObj
           have := c.isComonHom_pi
           @IsComonHom.mk C _ _ d.A c.A d.hopfA.toComonObj c.hopfA.toComonObj c.pi.inv
             (IsComonHom.hom_counit (f := c.pi.inv))
             (IsComonHom.hom_comul (f := c.pi.inv)))
      isBimonHom_g :=
        @IsBimonHom.mk C _ _ _ d.H c.H d.hopfH.toBimonObj c.hopfH.toBimonObj (𝟙 c.H)
          (@IsMonHom.mk C _ _ c.H c.H c.hopfH.toMonObj c.hopfH.toMonObj (𝟙 c.H)
            (by change c.oneH ≫ 𝟙 c.H = c.oneH; rw [Category.comp_id])
            (by
              change c.mulH ≫ 𝟙 c.H = (𝟙 c.H ⊗ₘ 𝟙 c.H) ≫ c.mulH
              rw [id_tensorHom_id, Category.id_comp, Category.comp_id]))
          (@IsComonHom.mk C _ _ c.H c.H c.hopfH.toComonObj c.hopfH.toComonObj (𝟙 c.H)
            (by change 𝟙 c.H ≫ c.counitH = c.counitH; rw [Category.id_comp])
            (by
              change 𝟙 c.H ≫ c.comulH = c.comulH ≫ (𝟙 c.H ⊗ₘ 𝟙 c.H)
              rw [Category.id_comp, id_tensorHom_id, Category.comp_id]))
      hom_pi := by
        change c.pi.inv ≫ c.pi.hom = (Iso.refl c.H).hom ≫ 𝟙 c.H
        rw [Iso.inv_hom_id, Iso.refl_hom, Category.id_comp]
      hom_smul := by
        change c.gammaH ≫ 𝟙 c.H = (c.pi.inv ⊗ₘ 𝟙 c.H) ≫ c.smul
        rw [Category.comp_id, tensorHom_id, InvertibleCocycle.gammaH_eq] }
  hom_inv_id := by ext <;> [exact c.pi.hom_inv_id; exact Category.id_comp _]
  inv_hom_id := by ext <;> [exact c.pi.inv_hom_id; exact Category.id_comp _]

end

/-- Categorical equivalence `IC ≌ HBr` between invertible 1-cocycles and Hopf braces. -/
def icEquivHopfBrace (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C] :
    InvertibleCocycle C ≌ HopfBrace C where
  functor := icToBraceFunctor C
  inverse := braceToICFunctor C
  unitIso :=
    NatIso.ofComponents icEquivToHopfBraceUnitIso fun {c₁ c₂} u ↦ by
      ext
      · change u.f ≫ c₂.pi.hom = c₁.pi.hom ≫ u.g
        exact u.hom_pi
      · change u.g ≫ 𝟙 c₂.H = 𝟙 c₁.H ≫ u.g
        rw [Category.comp_id, Category.id_comp]
  counitIso :=
    NatIso.ofComponents braceToICCompICToBraceIso fun {ℍ 𝔹} x ↦ by
      ext
      change x.hom ≫ 𝟙 𝔹.X = 𝟙 ℍ.X ≫ x.hom
      rw [Category.comp_id, Category.id_comp]
  functor_unitIso_comp c := by
    ext
    change 𝟙 c.H ≫ 𝟙 c.H = 𝟙 c.H
    exact Category.id_comp _

end EquivalenceFunctors

end Papers.arxiv_2311_05233
