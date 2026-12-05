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

public import PaperLib.CategoryTheory.Monoidal.EndomorphismAlgebra
public import PaperLib.CategoryTheory.Monoidal.Convolution
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

import TauCeti.CategoryTheory.Monoidal.Braided.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Braided Hopf Algebras, Module (Co)algebras, and Finite Objects

This file formalizes the braided monoidal foundations of Section 1 of `arXiv:2311.05235v1` on top
of Mathlib's `MonObj`, `ComonObj`, `BimonObj`, `HopfObj`, `ModObj`, `ExactPairing`, and
`HasLeftDual` in a general (not necessarily strict) braided monoidal category `C`, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2311_05235.isMonHom_antipode_of_isCommMonObj` and
  `Papers.arxiv_2311_05235.isComonHom_antipode_of_isCommComonObj`: antipodes of commutative or
  cocommutative Hopf objects are monoid or comonoid morphisms.
* `Papers.arxiv_2311_05235.coopHopfObj`: the coopposite Hopf object `X^{cop}` in
  `reverseBraiding C` when the antipode of `X` is an isomorphism.
* `Papers.arxiv_2311_05235.IsModAlgebra`, `Papers.arxiv_2311_05235.IsModCoalgebra`: left
  module algebras and left module coalgebras over a braided Hopf object.
* `Papers.arxiv_2311_05235.smul_one_of_smul_mul_of_isComonHom`: a comonoid morphism compatible
  with multiplication automatically respects the unit.
* `Papers.arxiv_2311_05235.braiding_comp_braiding_eq_id_of_isCommComonObj`: Schauenburg's
  identity `c_{H,H} ∘ c_{H,H} = id` for any cocommutative Hopf object in a braided category.
* `Papers.arxiv_2311_05235.IsFiniteObj`, `Papers.arxiv_2311_05235.FiniteObj`,
  `Papers.arxiv_2311_05235.braiding_whiskerRight_comp_coevaluation`: finite objects
  (`HasLeftDual`), the endomorphism algebra bridge, and the braiding-coevaluation identity.

## Source correspondence

* `main.tex` (`arXiv:2311.05235v1`), Section 1 (Preliminaries):
  - `\label{antipode}`, `\label{u-antip}`: Mathlib `HopfObj`
    and `coopHopfObj`.
  - `\label{mod-alg}`, `\label{mod-coalg}`: `IsModAlgebra`, `IsModCoalgebra`.
  - `\label{th.interest}` and Corollary: `smul_one_of_smul_mul_of_isComonHom`,
    `isModAlgebra_of_isModCoalgebra_of_isModHom`.
  - `\label{ccb}` (`\cite[Corollary 5]{Sch}`): `braiding_comp_braiding_eq_id_of_isCommComonObj`.
  - `\label{finite}` and `\label{finitebraid}`: `IsFiniteObj`, `FiniteObj`,
    `braiding_whiskerRight_comp_coevaluation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_05235

open CategoryTheory PaperLib.CategoryTheory MonoidalCategory BraidedCategory
open MonObj ComonObj BimonObj HopfObj ModObj

universe v u

section ExtHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-- Extensionality for `ComonObj X`. -/
theorem comonObj_ext {X : C} {c₁ c₂ : ComonObj X} (hε : c₁.counit = c₂.counit)
    (hΔ : c₁.comul = c₂.comul) : c₁ = c₂ := by
  cases c₁; cases c₂; cases hε; cases hΔ; rfl

/-- Extensionality for `MonObj X`. -/
theorem monObj_ext {X : C} {m₁ m₂ : MonObj X} (hη : m₁.one = m₂.one)
    (hμ : m₁.mul = m₂.mul) : m₁ = m₂ := by
  cases m₁; cases m₂; cases hη; cases hμ; rfl

/-- Extensionality for `BimonObj X` in a braided monoidal category. -/
theorem bimonObj_ext [BraidedCategory C] {X : C} {b₁ b₂ : BimonObj X}
    (hm : b₁.toMonObj = b₂.toMonObj) (hc : b₁.toComonObj = b₂.toComonObj) : b₁ = b₂ := by
  cases b₁; cases b₂; cases hm; cases hc; rfl

/-- Extensionality for `HopfObj X` in a braided monoidal category. -/
theorem hopfObj_ext [BraidedCategory C] {X : C} {h₁ h₂ : HopfObj X}
    (hb : h₁.toBimonObj = h₂.toBimonObj) (hS : h₁.antipode = h₂.antipode) : h₁ = h₂ := by
  cases h₁; cases h₂; cases hb; cases hS; rfl

end ExtHelpers

section AntipodeAndCoop

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- In a commutative Hopf object `X` in a braided monoidal category, the antipode `𝒮[X]` is a
monoid homomorphism. -/
theorem isMonHom_antipode_of_isCommMonObj (X : C) [HopfObj X] [IsCommMonObj X] :
    IsMonHom 𝒮[X] where
  one_hom := one_antipode X
  mul_hom := by
    rw [mul_antipode, IsCommMonObj.mul_comm]

/-- In a cocommutative Hopf object `X` in a braided monoidal category, the antipode `𝒮[X]` is a
comonoid homomorphism. -/
theorem isComonHom_antipode_of_isCommComonObj (X : C) [HopfObj X] [IsCommComonObj X] :
    IsComonHom 𝒮[X] where
  hom_counit := antipode_counit X
  hom_comul := by
    rw [antipode_comul, IsCommComonObj.comul_comm_assoc]

/-- The coopposite comonoid structure on a comonoid `X` in a braided monoidal category, with
comultiplication `Δ[X] ≫ (β_ X X).inv`. -/
@[expose, instance_reducible]
def coopComonObj (X : C) [ComonObj X] : ComonObj X where
  counit := ε[X]
  comul := Δ[X] ≫ (β_ X X).inv
  counit_comul := by
    rw [Category.assoc]
    slice_lhs 2 3 => rw [← braiding_inv_naturality_right]
    rw [braiding_inv_tensorUnit_left, ComonObj.comul_counit_assoc,
      Iso.inv_hom_id_assoc]
  comul_counit := by
    rw [Category.assoc]
    slice_lhs 2 3 => rw [← braiding_inv_naturality_left]
    rw [braiding_inv_tensorUnit_right, ComonObj.counit_comul_assoc,
      Iso.inv_hom_id_assoc]
  comul_assoc := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight]
    slice_lhs 2 3 => rw [← braiding_inv_naturality_left]
    slice_rhs 2 3 => rw [← braiding_inv_naturality_right]
    rw [Category.assoc, Category.assoc]
    slice_rhs 1 2 => rw [comul_assoc]
    simp only [Category.assoc, braiding_tensor_right_inv, braiding_tensor_left_inv]
    have hyb := @yang_baxter C _ _ (reverseBraiding C) X X X
    change (α_ X X X).inv ≫ (β_ X X).inv ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).inv ≫
        (α_ X X X).inv ≫ (β_ X X).inv ▷ X ≫ (α_ X X X).hom =
      X ◁ (β_ X X).inv ≫ (α_ X X X).inv ≫ (β_ X X).inv ▷ X ≫ (α_ X X X).hom ≫
        X ◁ (β_ X X).inv at hyb
    congr 3
    exact hyb.symm

/-- Definitional counit of `coopComonObj X`. -/
lemma coopComonObj_counit (X : C) [ComonObj X] : (coopComonObj X).counit = ε[X] := rfl

/-- Definitional comultiplication of `coopComonObj X`. -/
lemma coopComonObj_comul (X : C) [ComonObj X] :
    (coopComonObj X).comul = Δ[X] ≫ (β_ X X).inv := rfl

/-- In a braided monoidal category with reverse braiding `reverseBraiding C`, a bimonoid `X`
in `C` acquires a coopposite bimonoid structure `X^{cop}` with comultiplication
`Δ[X] ≫ (β_ X X).inv`. -/
@[expose, instance_reducible]
def coopBimonObj (X : C) [BimonObj X] :
    @BimonObj C _ _ (reverseBraiding C) X :=
  @BimonObj.mk C _ _ (reverseBraiding C) X
    ‹BimonObj X›.toMonObj
    (coopComonObj X)
    (by
      change μ[X] ≫ Δ[X] ≫ (β_ X X).inv =
        ((Δ[X] ≫ (β_ X X).inv) ⊗ₘ (Δ[X] ≫ (β_ X X).inv)) ≫
          (@tensorμ C _ _ (reverseBraiding C) X X X X) ≫ (μ[X] ⊗ₘ μ[X])
      have hcompat := BimonObj.mul_comul X
      have hr :
          (@tensorμ C _ _ (reverseBraiding C) X X X X) =
            tensorδ X X X X := rfl
      rw [hr]
      have hμc :
          (μ[X] ⊗ₘ μ[X]) ≫ (β_ X X).inv =
            (β_ (X ⊗ X) (X ⊗ X)).inv ≫ (μ[X] ⊗ₘ μ[X]) :=
        braiding_inv_naturality μ[X] μ[X]
      rw [← Category.assoc, hcompat, Category.assoc, Category.assoc, hμc]
      rw [← tensorHom_comp_tensorHom, Category.assoc]
      congr 1
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      have hβ :
          tensorμ X X X X ≫ (β_ (X ⊗ X) (X ⊗ X)).inv =
            ((β_ X X).inv ⊗ₘ (β_ X X).inv) ≫ tensorδ X X X X := by
        rw [Iso.comp_inv_eq]
        have heq :
            (β_ (X ⊗ X) (X ⊗ X)).hom =
              tensorμ X X X X ≫ ((β_ X X).hom ⊗ₘ (β_ X X).hom) ≫ tensorμ X X X X := by
          simp only [tensorμ, tensorHom_def, braiding_tensor_left_hom, braiding_tensor_right_hom]
          monoidal
        rw [heq]
        slice_rhs 2 3 => rw [tensorδ_tensorμ]
        rw [Category.id_comp, ← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id,
          tensorHom_id, id_whiskerRight, Category.id_comp]
      rw [hβ])
    (by
      change η[X] ≫ Δ[X] ≫ (β_ X X).inv =
        (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X])
      rw [Bimon.one_comul_assoc, braiding_inv_naturality, braiding_inv_tensorUnit_left]
      simp only [Category.assoc]
      monoidal)
    (by
      rw [@Comon.tensorObj_counit C _ _ (reverseBraiding C) X X
        (coopComonObj X) (coopComonObj X)]
      change μ[X] ≫ ε[X] = (ε[X] ⊗ₘ ε[X]) ≫ (λ_ (𝟙_ C)).hom
      exact Bimon.mul_counit X)
    (BimonObj.one_counit X)

/-- Left coopposite antipode identity `(Δ[X] ≫ (β_ X X).inv) ≫ (inv 𝒮[X]) ▷ X ≫ μ[X] =
ε[X] ≫ η[X]` when `𝒮[X]` is an isomorphism. -/
@[reassoc]
theorem coop_antipode_left (X : C) [HopfObj X] [IsIso 𝒮[X]] :
    (Δ[X] ≫ (β_ X X).inv) ≫ (inv 𝒮[X]) ▷ X ≫ μ[X] = ε[X] ≫ η[X] := by
  rw [← cancel_mono 𝒮[X]]
  simp only [Category.assoc, mul_antipode]
  slice_lhs 3 4 =>
    rw [tensorHom_def, ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  slice_lhs 3 4 =>
    rw [braiding_naturality_right]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, one_antipode]
  exact antipode_left X

/-- Right coopposite antipode identity `(Δ[X] ≫ (β_ X X).inv) ≫ X ◁ (inv 𝒮[X]) ≫ μ[X] =
ε[X] ≫ η[X]` when `𝒮[X]` is an isomorphism. -/
@[reassoc]
theorem coop_antipode_right (X : C) [HopfObj X] [IsIso 𝒮[X]] :
    (Δ[X] ≫ (β_ X X).inv) ≫ X ◁ (inv 𝒮[X]) ≫ μ[X] = ε[X] ≫ η[X] := by
  rw [← cancel_mono 𝒮[X]]
  simp only [Category.assoc, mul_antipode]
  slice_lhs 3 4 =>
    rw [tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
      whiskerLeft_id, Category.id_comp]
  slice_lhs 3 4 =>
    rw [braiding_naturality_left]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, one_antipode]
  exact antipode_right X

/-- In `reverseBraiding C`, a Hopf object `X` with invertible antipode `𝒮[X]` defines the
coopposite Hopf object `X^{cop}` with antipode `inv 𝒮[X]`. -/
@[expose, instance_reducible]
noncomputable def coopHopfObj (X : C) [HopfObj X] [IsIso 𝒮[X]] :
    @HopfObj C _ _ (reverseBraiding C) X :=
  @HopfObj.mk C _ _ (reverseBraiding C) X
    (coopBimonObj X)
    (inv 𝒮[X])
    (by
      change (Δ[X] ≫ (β_ X X).inv) ≫ (inv 𝒮[X]) ▷ X ≫ μ[X] = ε[X] ≫ η[X]
      exact coop_antipode_left X)
    (by
      change (Δ[X] ≫ (β_ X X).inv) ≫ X ◁ (inv 𝒮[X]) ≫ μ[X] = ε[X] ≫ η[X]
      exact coop_antipode_right X)

/-- Definitional antipode of `coopHopfObj X`. -/
lemma coopHopfObj_antipode (X : C) [HopfObj X] [IsIso 𝒮[X]] :
    (coopHopfObj X).antipode = inv 𝒮[X] := rfl

end AntipodeAndCoop

section ModuleAlgebras

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- A left `X`-module algebra `A` over a Hopf object `X` in a braided monoidal category `C`:
`A` is a monoid object and left `X`-module such that `η[A]` and `μ[A]` are left `X`-module
morphisms. -/
class IsModAlgebra (X A : C) [HopfObj X] [MonObj A] [ModObj X A] : Prop where
  smul_one : X ◁ η[A] ≫ γ[X,A] = (ρ_ X).hom ≫ ε[X] ≫ η[A]
  smul_mul :
    X ◁ μ[A] ≫ γ[X,A] =
      Δ[X] ▷ (A ⊗ A) ≫ tensorμ X X A A ≫ (γ[X,A] ⊗ₘ γ[X,A]) ≫ μ[A]

attribute [reassoc (attr := simp)] IsModAlgebra.smul_one IsModAlgebra.smul_mul

/-- A left `X`-module coalgebra `D` over a Hopf object `X` in a braided monoidal category `C`:
`D` is a comonoid object and left `X`-module such that `ε[D]` and `Δ[D]` are left `X`-module
morphisms. -/
class IsModCoalgebra (X D : C) [HopfObj X] [ComonObj D] [ModObj X D] : Prop where
  smul_counit : γ[X,D] ≫ ε[D] = (ε[X] ⊗ₘ ε[D]) ≫ (λ_ (𝟙_ C)).hom
  smul_comul :
    γ[X,D] ≫ Δ[D] = (Δ[X] ⊗ₘ Δ[D]) ≫ tensorμ X X D D ≫ (γ[X,D] ⊗ₘ γ[X,D])

attribute [reassoc (attr := simp)] IsModCoalgebra.smul_counit IsModCoalgebra.smul_comul

/-- A left `X`-module `D` is a left `X`-module coalgebra if and only if the action morphism
`γ[X,D] : X ⊗ D ⟶ D` is a comonoid morphism. -/
theorem isModCoalgebra_iff_isComonHom (X D : C) [HopfObj X] [ComonObj D] [ModObj X D] :
    IsModCoalgebra X D ↔ @IsComonHom C _ _ (X ⊗ D) D _ _ γ[X,D] where
  mp h :=
    { hom_counit := h.smul_counit
      hom_comul := by
        rw [Comon.tensorObj_comul, Category.assoc]
        exact h.smul_comul }
  mpr h :=
    { smul_counit := @IsComonHom.hom_counit C _ _ (X ⊗ D) D _ _ γ[X,D] h
      smul_comul := by
        have hc := @IsComonHom.hom_comul C _ _ (X ⊗ D) D _ _ γ[X,D] h
        rwa [Comon.tensorObj_comul, Category.assoc] at hc }

/-- If `X` is a bimonoid and `H` is a Hopf object in `C`, and `φ : X ⊗ H ⟶ H` is a comonoid
morphism satisfying the module-multiplication compatibility, then `φ` automatically respects the
unit `η[H]`. -/
theorem smul_one_of_smul_mul_of_isComonHom {X H : C} [BimonObj X] [HopfObj H] (φ : X ⊗ H ⟶ H)
    [IsComonHom φ]
    (hmul : X ◁ μ[H] ≫ φ = Δ[X] ▷ (H ⊗ H) ≫ tensorμ X X H H ≫ (φ ⊗ₘ φ) ≫ μ[H]) :
    X ◁ η[H] ≫ φ = (ρ_ X).hom ≫ ε[X] ≫ η[H] := by
  let ψ : X ⟶ H := (ρ_ X).inv ≫ X ◁ η[H] ≫ φ
  have hcomul_aux :
      (ρ_ X).inv ≫ (Δ[X] ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ tensorμ X X (𝟙_ C) (𝟙_ C) =
        Δ[X] ≫ ((ρ_ X).inv ⊗ₘ (ρ_ X).inv) := by
    rw [tensorHom_def, ← Category.assoc, ← rightUnitor_inv_naturality_assoc]
    simp only [Category.assoc]
    congr 1
    simp only [tensorμ, tensorHom_def, braiding_tensorUnit_right]
    monoidal
  have hψ : IsComonHom ψ := by
    refine ⟨?_, ?_⟩
    · simp only [ψ, Category.assoc, IsComonHom.hom_counit]
      change (ρ_ X).inv ≫ X ◁ η[H] ≫ (ε[X] ⊗ₘ ε[H]) ≫ (λ_ (𝟙_ C)).hom = ε[X]
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, BimonObj.one_counit,
        tensorHom_id, ← rightUnitor_inv_naturality_assoc]
      monoidal
    · simp only [ψ, Category.assoc, IsComonHom.hom_comul, Comon.tensorObj_comul]
      have h1 :
          X ◁ η[H] ≫ (Δ[X] ⊗ₘ Δ[H]) =
            (Δ[X] ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ ((X ⊗ X) ◁ (η[H] ⊗ₘ η[H])) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Bimon.one_comul]
        nth_rw 1 [← Category.comp_id Δ[X]]
        rw [← tensorHom_comp_tensorHom, id_tensorHom]
      slice_lhs 2 3 => rw [h1]
      simp only [Category.assoc]
      rw [tensorμ_natural_right_assoc]
      slice_lhs 1 3 => rw [hcomul_aux]
      simp only [Category.assoc, ← tensorHom_comp_tensorHom, ← id_tensorHom]
  have : IsComonHom ψ := hψ
  let u : Conv X H := Conv.ofHom ψ
  let w : Conv X H := Conv.mapLeft ψ H (Conv.ofHom 𝒮[H])
  have huw : u * w = 1 := by
    have hu : u = Conv.mapLeft ψ H (Conv.ofHom (𝟙 H)) := by
      ext; simp [u]
    rw [hu, ← map_mul]
    have hmul1 : Conv.ofHom (𝟙 H) * Conv.ofHom 𝒮[H] = (1 : Conv H H) := by
      ext; simp [Conv.asHom_mul, Conv.asHom_one]
    rw [hmul1, map_one]
  have huu : u * u = u := by
    ext
    simp only [u, Conv.asHom_mul, Conv.asHom_ofHom]
    rw [← tensorHom_def_assoc]
    have h2 :
        X ◁ η[H] ≫ (Δ[X] ⊗ₘ Δ[H]) =
          X ◁ ((λ_ (𝟙_ C)).inv ≫ (η[H] ⊗ₘ η[H])) ≫ Δ[X] ▷ (H ⊗ H) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Bimon.one_comul,
        tensorHom_def']
    have h1 :
        Δ[X] ≫ (ψ ⊗ₘ ψ) ≫ μ[H] =
          (ρ_ X).inv ≫ X ◁ ((λ_ (𝟙_ C)).inv ≫ (η[H] ⊗ₘ η[H])) ≫
            Δ[X] ▷ (H ⊗ H) ≫ tensorμ X X H H ≫ (φ ⊗ₘ φ) ≫ μ[H] := by
      rw [← IsComonHom.hom_comul_assoc]
      dsimp only [ψ]
      simp only [Category.assoc]
      rw [IsComonHom.hom_comul_assoc, Comon.tensorObj_comul]
      simp only [Category.assoc]
      slice_lhs 2 3 => rw [h2]
      simp only [Category.assoc]
    have hone_mul : (λ_ (𝟙_ C)).inv ≫ (η[H] ⊗ₘ η[H]) ≫ μ[H] = η[H] := by
      rw [tensorHom_def'_assoc, MonObj.one_mul, leftUnitor_naturality, Iso.inv_hom_id_assoc]
    rw [h1, ← hmul]
    slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp]
    rw [Category.assoc, hone_mul]
  have hu1 : u = 1 := by
    calc
      u = u * 1 := (_root_.mul_one u).symm
      _ = u * (u * w) := by rw [huw]
      _ = (u * u) * w := (mul_assoc u u w).symm
      _ = u * w := by rw [huu]
      _ = 1 := huw
  have has := congrArg Conv.asHom hu1
  simp only [u, ψ, Conv.asHom_ofHom, Conv.asHom_one] at has
  exact (Iso.inv_comp_eq _).mp has

/-- If `(H, φ)` is a left `X`-module coalgebra over a Hopf object `X` and `μ[H]` is compatible
with the `X`-action, then `(H, φ)` is a left `X`-module algebra. -/
theorem isModAlgebra_of_isModCoalgebra_of_isModHom (X H : C) [HopfObj X] [HopfObj H] [ModObj X H]
    [IsModCoalgebra X H]
    (hmul : X ◁ μ[H] ≫ γ[X,H] =
      Δ[X] ▷ (H ⊗ H) ≫ tensorμ X X H H ≫ (γ[X,H] ⊗ₘ γ[X,H]) ≫ μ[H]) :
    IsModAlgebra X H :=
  have hφ : @IsComonHom C _ _ (X ⊗ H) H _ _ γ[X,H] :=
    (isModCoalgebra_iff_isComonHom X H).mp inferInstance
  { smul_one := @smul_one_of_smul_mul_of_isComonHom C _ _ _ X H _ _ γ[X,H] hφ hmul
    smul_mul := hmul }

end ModuleAlgebras

section Schauenburg

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

@[reassoc]
private lemma associator_pull_tensor4 {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : C}
    (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (f₃ : A₃ ⟶ B₃) (f₄ : A₄ ⟶ B₄) :
    (α_ A₁ A₂ (A₃ ⊗ A₄)).hom ≫ A₁ ◁ (α_ A₂ A₃ A₄).inv ≫ (f₁ ⊗ₘ ((f₂ ⊗ₘ f₃) ⊗ₘ f₄)) =
      ((f₁ ⊗ₘ f₂) ⊗ₘ (f₃ ⊗ₘ f₄)) ≫
        (α_ B₁ B₂ (B₃ ⊗ B₄)).hom ≫ B₁ ◁ (α_ B₂ B₃ B₄).inv := by
  calc
    (α_ A₁ A₂ (A₃ ⊗ A₄)).hom ≫ A₁ ◁ (α_ A₂ A₃ A₄).inv ≫ (f₁ ⊗ₘ ((f₂ ⊗ₘ f₃) ⊗ₘ f₄)) =
      (α_ A₁ A₂ (A₃ ⊗ A₄)).hom ≫
        ((𝟙 A₁ ⊗ₘ (α_ A₂ A₃ A₄).inv) ≫ (f₁ ⊗ₘ ((f₂ ⊗ₘ f₃) ⊗ₘ f₄))) := by
      rw [id_tensorHom]
    _ = (α_ A₁ A₂ (A₃ ⊗ A₄)).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ (f₃ ⊗ₘ f₄))) ≫
        B₁ ◁ (α_ B₂ B₃ B₄).inv := by
      rw [tensorHom_comp_tensorHom, Category.id_comp, ← associator_inv_naturality]
      nth_rw 1 [← Category.comp_id f₁]
      rw [← tensorHom_comp_tensorHom, id_tensorHom]
    _ = _ := by rw [← associator_naturality_assoc]

private lemma associator_push_tensor4 {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : C}
    (g₁ : A₁ ⟶ B₁) (g₂ : A₂ ⟶ B₂) (g₃ : A₃ ⟶ B₃) (g₄ : A₄ ⟶ B₄) :
    (g₁ ⊗ₘ ((g₂ ⊗ₘ g₃) ⊗ₘ g₄)) ≫ B₁ ◁ (α_ B₂ B₃ B₄).hom ≫ (α_ B₁ B₂ (B₃ ⊗ B₄)).inv =
      (A₁ ◁ (α_ A₂ A₃ A₄).hom ≫ (α_ A₁ A₂ (A₃ ⊗ A₄)).inv) ≫
        ((g₁ ⊗ₘ g₂) ⊗ₘ (g₃ ⊗ₘ g₄)) := by
  rw [← cancel_epi ((α_ A₁ A₂ (A₃ ⊗ A₄)).hom ≫ A₁ ◁ (α_ A₂ A₃ A₄).inv)]
  simp only [Category.assoc]
  rw [associator_pull_tensor4_assoc]
  have h1 :
      (α_ A₁ A₂ (A₃ ⊗ A₄)).hom ≫ A₁ ◁ (α_ A₂ A₃ A₄).inv ≫
          A₁ ◁ (α_ A₂ A₃ A₄).hom ≫ (α_ A₁ A₂ (A₃ ⊗ A₄)).inv ≫ ((g₁ ⊗ₘ g₂) ⊗ₘ (g₃ ⊗ₘ g₄)) =
        ((g₁ ⊗ₘ g₂) ⊗ₘ (g₃ ⊗ₘ g₄)) := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
      Iso.hom_inv_id_assoc]
  have h2 :
      ((g₁ ⊗ₘ g₂) ⊗ₘ (g₃ ⊗ₘ g₄)) ≫ (α_ B₁ B₂ (B₃ ⊗ B₄)).hom ≫ B₁ ◁ (α_ B₂ B₃ B₄).inv ≫
          B₁ ◁ (α_ B₂ B₃ B₄).hom ≫ (α_ B₁ B₂ (B₃ ⊗ B₄)).inv =
        ((g₁ ⊗ₘ g₂) ⊗ₘ (g₃ ⊗ₘ g₄)) := by
    slice_lhs 3 4 => rw [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id]
    rw [whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  rw [h1, h2]

variable [BraidedCategory C]

/-- For any Hopf object `X` in a braided monoidal category, the braiding `(β_ X X).hom` factors
through `(Δ[X] ⊗ₘ Δ[X])`, antipodes `𝒮[X]`, and `(μ[X] ≫ Δ[X])`. This expression uses only the
monoid, comonoid, and antipode data of `X`, yielding Schauenburg's theorem upon passing to
`coopHopfObj X` in `reverseBraiding C`. -/
theorem braiding_eq_comul_antipode_mul_comul (X : C) [HopfObj X] :
    (β_ X X).hom =
      (Δ[X] ⊗ₘ Δ[X]) ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ (α_ X X X).inv ≫
        (𝒮[X] ⊗ₘ ((μ[X] ≫ Δ[X]) ⊗ₘ 𝒮[X])) ≫ X ◁ (α_ X X X).hom ≫
          (α_ X X (X ⊗ X)).inv ≫ (μ[X] ⊗ₘ μ[X]) := by
  have hcomp :
      μ[X] ≫ Δ[X] =
        (Δ[X] ⊗ₘ Δ[X]) ≫ tensorμ X X X X ≫ (μ[X] ⊗ₘ μ[X]) :=
    BimonObj.mul_comul X
  rw [hcomp]
  let φL : X ⟶ (X ⊗ X) ⊗ X := Δ[X] ≫ (Δ[X] ≫ 𝒮[X] ▷ X) ▷ X
  let φR : X ⟶ X ⊗ (X ⊗ X) := Δ[X] ≫ X ◁ (Δ[X] ≫ X ◁ 𝒮[X])
  let ψL : (X ⊗ X) ⊗ X ⟶ X := μ[X] ▷ X ≫ μ[X]
  let ψR : X ⊗ (X ⊗ X) ⟶ X := X ◁ μ[X] ≫ μ[X]
  have hstep :
      φL ⊗ₘ φR =
        (Δ[X] ⊗ₘ Δ[X]) ≫ ((𝒮[X] ⊗ₘ Δ[X]) ⊗ₘ (Δ[X] ⊗ₘ 𝒮[X])) ≫
          ((α_ X X X).inv ⊗ₘ (α_ X X X).hom) := by
    have hl : φL ≫ (α_ X X X).hom = Δ[X] ≫ (𝒮[X] ⊗ₘ Δ[X]) := by
      dsimp only [φL]
      rw [Category.assoc, comp_whiskerRight_assoc]
      slice_lhs 3 4 => rw [associator_naturality_left]
      rw [← ComonObj.comul_assoc_assoc, ← tensorHom_def']
    have hr : φR ≫ (α_ X X X).inv = Δ[X] ≫ (Δ[X] ⊗ₘ 𝒮[X]) := by
      dsimp only [φR]
      rw [Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc]
      slice_lhs 3 4 => rw [associator_inv_naturality_right]
      rw [ComonObj.comul_assoc_assoc, Iso.hom_inv_id_assoc, ← tensorHom_def]
    have hl' : φL = Δ[X] ≫ (𝒮[X] ⊗ₘ Δ[X]) ≫ (α_ X X X).inv := by
      rw [(Iso.eq_comp_inv _).mpr hl, Category.assoc]
    have hr' : φR = Δ[X] ≫ (Δ[X] ⊗ₘ 𝒮[X]) ≫ (α_ X X X).hom := by
      rw [(Iso.comp_inv_eq _).mp hr, Category.assoc]
    rw [hl', hr', ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
  have hOut :
      ψL ⊗ₘ ψR =
        ((α_ X X X).hom ⊗ₘ (α_ X X X).inv) ≫ ((X ◁ μ[X]) ⊗ₘ (μ[X] ▷ X)) ≫ (μ[X] ⊗ₘ μ[X]) := by
    have hL : (α_ X X X).hom ≫ (X ◁ μ[X] ≫ μ[X]) = ψL := (MonObj.mul_assoc X).symm
    have hR : (α_ X X X).inv ≫ (μ[X] ▷ X ≫ μ[X]) = ψR := by
      dsimp only [ψR]; rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]
    rw [← hL, ← hR, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  have hmid :
      (α_ X (X ⊗ X) ((X ⊗ X) ⊗ X)).hom ≫ X ◁ (α_ (X ⊗ X) (X ⊗ X) X).inv ≫
          (𝟙 X ⊗ₘ (tensorμ X X X X ⊗ₘ 𝟙 X)) ≫
          X ◁ (α_ (X ⊗ X) (X ⊗ X) X).hom ≫ (α_ X (X ⊗ X) ((X ⊗ X) ⊗ X)).inv =
        ((α_ X X X).inv ⊗ₘ (α_ X X X).hom) ≫ tensorμ (X ⊗ X) X X (X ⊗ X) ≫
          ((α_ X X X).hom ⊗ₘ (α_ X X X).inv) := by
    simp only [tensorμ, tensorHom_def]
    monoidal
  have hRHS :
      (Δ[X] ⊗ₘ Δ[X]) ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ (α_ X X X).inv ≫
          (𝒮[X] ⊗ₘ (((Δ[X] ⊗ₘ Δ[X]) ≫ tensorμ X X X X ≫ (μ[X] ⊗ₘ μ[X])) ⊗ₘ 𝒮[X])) ≫
          X ◁ (α_ X X X).hom ≫ (α_ X X (X ⊗ X)).inv ≫ (μ[X] ⊗ₘ μ[X]) =
        (φL ⊗ₘ φR) ≫ tensorμ (X ⊗ X) X X (X ⊗ X) ≫ (ψL ⊗ₘ ψR) := by
    have hfactor :
        (𝒮[X] ⊗ₘ (((Δ[X] ⊗ₘ Δ[X]) ≫ tensorμ X X X X ≫ (μ[X] ⊗ₘ μ[X])) ⊗ₘ 𝒮[X])) =
          (𝒮[X] ⊗ₘ ((Δ[X] ⊗ₘ Δ[X]) ⊗ₘ 𝒮[X])) ≫
            (𝟙 X ⊗ₘ (tensorμ X X X X ⊗ₘ 𝟙 X)) ≫
            (𝟙 X ⊗ₘ ((μ[X] ⊗ₘ μ[X]) ⊗ₘ 𝟙 X)) := by
      simp only [tensorHom_comp_tensorHom, Category.comp_id]
    rw [hfactor]
    simp only [Category.assoc]
    rw [hstep, hOut, Category.assoc, Category.assoc]
    congr 1
    rw [associator_pull_tensor4_assoc]
    congr 1
    slice_lhs 4 6 =>
      rw [associator_push_tensor4 (𝟙 X) μ[X] μ[X] (𝟙 X), id_tensorHom, tensorHom_id]
    simp only [← Category.assoc]
    congr 1
    simp only [Category.assoc]
    slice_lhs 1 5 => rw [hmid]
    simp only [Category.assoc]
  rw [hRHS]
  have hL_antipode : φL ≫ μ[X] ▷ X = (λ_ X).inv ≫ η[X] ▷ X := by
    dsimp only [φL]
    rw [Category.assoc, ← comp_whiskerRight, Category.assoc, HopfObj.antipode_left,
      comp_whiskerRight, ← Category.assoc, ComonObj.counit_comul]
  have hR_antipode : φR ≫ X ◁ μ[X] = (ρ_ X).inv ≫ X ◁ η[X] := by
    dsimp only [φR]
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Category.assoc,
      HopfObj.antipode_right, MonoidalCategory.whiskerLeft_comp, ← Category.assoc,
      ComonObj.comul_counit]
  have hsplit_out : ψL ⊗ₘ ψR = (μ[X] ▷ X ⊗ₘ X ◁ μ[X]) ≫ (μ[X] ⊗ₘ μ[X]) := by
    dsimp only [ψL, ψR]
    rw [← tensorHom_comp_tensorHom]
  rw [hsplit_out, ← Category.assoc (tensorμ _ _ _ _)]
  have hnat :
      tensorμ (X ⊗ X) X X (X ⊗ X) ≫ (μ[X] ▷ X ⊗ₘ X ◁ μ[X]) =
        (μ[X] ▷ X ⊗ₘ X ◁ μ[X]) ≫ tensorμ X X X X := by
    simpa only [tensorHom_id, id_tensorHom] using
      (tensorμ_natural μ[X] (𝟙 X) (𝟙 X) μ[X]).symm
  rw [hnat, ← Category.assoc (φL ⊗ₘ φR)]
  slice_rhs 1 2 =>
    rw [tensorHom_comp_tensorHom, hL_antipode, hR_antipode, ← tensorHom_comp_tensorHom]
  rw [Category.assoc, Category.assoc]
  have hnat_one :
      (η[X] ▷ X ⊗ₘ X ◁ η[X]) ≫ tensorμ X X X X =
        tensorμ (𝟙_ C) X X (𝟙_ C) ≫ (η[X] ▷ X ⊗ₘ X ◁ η[X]) := by
    simpa only [tensorHom_id, id_tensorHom] using tensorμ_natural η[X] (𝟙 X) (𝟙 X) η[X]
  rw [← Category.assoc _ (tensorμ X X X X), hnat_one, Category.assoc]
  slice_rhs 3 4 =>
    rw [tensorHom_comp_tensorHom, MonObj.one_mul, MonObj.mul_one]
  simp only [tensorμ, tensorHom_def, Category.assoc]
  monoidal

/-- Schauenburg's theorem: for any cocommutative Hopf object `H` in a braided monoidal category
`C`, the double braiding `(β_ H H).hom ≫ (β_ H H).hom` equals `𝟙 (H ⊗ H)`. -/
theorem braiding_comp_braiding_eq_id_of_isCommComonObj (H : C) [HopfObj H] [IsCommComonObj H] :
    (β_ H H).hom ≫ (β_ H H).hom = 𝟙 (H ⊗ H) := by
  have hS : 𝒮[H] ≫ 𝒮[H] = 𝟙 H := HopfObj.antipode_antipode_of_isCommComonObj H
  have : IsIso 𝒮[H] := ⟨⟨𝒮[H], hS, hS⟩⟩
  have hSinv : inv 𝒮[H] = 𝒮[H] := IsIso.inv_eq_of_hom_inv_id hS
  have hcop : Δ[H] ≫ (β_ H H).inv = Δ[H] :=
    (Iso.comp_inv_eq (β_ H H)).mpr (IsCommComonObj.comul_comm H).symm
  have h1 := braiding_eq_comul_antipode_mul_comul H
  have h2 := @braiding_eq_comul_antipode_mul_comul C _ _ (reverseBraiding C) H (coopHopfObj H)
  change (β_ H H).inv =
    ((coopComonObj H).comul ⊗ₘ (coopComonObj H).comul) ≫
      (α_ H H (H ⊗ H)).hom ≫ H ◁ (α_ H H H).inv ≫
      (inv 𝒮[H] ⊗ₘ ((μ[H] ≫ (coopComonObj H).comul) ⊗ₘ inv 𝒮[H])) ≫
      H ◁ (α_ H H H).hom ≫ (α_ H H (H ⊗ H)).inv ≫ (μ[H] ⊗ₘ μ[H]) at h2
  have hinv_eq : (β_ H H).inv = (β_ H H).hom := by
    rw [h2, coopComonObj_comul, hcop, hSinv, ← h1]
  calc
    (β_ H H).hom ≫ (β_ H H).hom = (β_ H H).hom ≫ (β_ H H).inv := by rw [← hinv_eq]
    _ = 𝟙 (H ⊗ H) := Iso.hom_inv_id (β_ H H)

/-- In a braided monoidal category, the braiding on a cocommutative Hopf object satisfies
`(β_ H H).hom = (β_ H H).inv`. -/
@[reassoc]
theorem braiding_hom_eq_inv_of_isCommComonObj (H : C) [HopfObj H] [IsCommComonObj H] :
    (β_ H H).hom = (β_ H H).inv := by
  rw [← Category.comp_id (β_ H H).hom, ← Iso.hom_inv_id (β_ H H), ← Category.assoc,
    braiding_comp_braiding_eq_id_of_isCommComonObj H, Category.id_comp]

end Schauenburg

section FiniteObjects

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-- An object `P` in `C` is finite if it admits a left dual `P^*` with an exact pairing
`ExactPairing P^* P` (equivalently a `C`-adjunction `P ⊗ - ⊣ P^* ⊗ -`). -/
def IsFiniteObj (P : C) : Prop := Nonempty (HasLeftDual P)

/-- Unfolding lemma for `IsFiniteObj`. -/
@[simp]
lemma isFiniteObj_iff (P : C) : IsFiniteObj P ↔ Nonempty (HasLeftDual P) := Iff.rfl

/-- Canonical `HasLeftDual P` extracted from `IsFiniteObj P`. -/
@[instance_reducible]
noncomputable def IsFiniteObj.hasLeftDual {P : C} (hP : IsFiniteObj P) : HasLeftDual P :=
  Classical.choice hP

/-- The `ObjectProperty` selecting finite objects in `C`. -/
def isFiniteObjProp (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] : ObjectProperty C :=
  IsFiniteObj

/-- Evaluation lemma for `isFiniteObjProp`. -/
@[simp]
lemma isFiniteObjProp_apply (P : C) : isFiniteObjProp C P ↔ IsFiniteObj P := Iff.rfl

/-- The full subcategory `C^f` of finite objects in `C`. -/
abbrev FiniteObj (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] : Type u :=
  (isFiniteObjProp C).FullSubcategory

/-- For any exact pairing `(P^*, P)` in `C`, `P^* ⊗ P` carries the canonical internal
endomorphism algebra structure `ExactPairing.endMonObj P^* P`. -/
abbrev finiteEndMonObj (D P : C) [ExactPairing D P] : MonObj (D ⊗ P) :=
  ExactPairing.endMonObj D P

/-- In a braided monoidal category `C`, for any exact pairing `(D, P)` (representing a finite
object `P` with dual `D = P^*`),
`(ρ_ P).inv ≫ P ◁ η_ D P ≫ (α_ P D P).inv ≫ (β_ P D).hom ▷ P ≫ (α_ D P P).hom =
  (λ_ P).inv ≫ η_ D P ▷ P ≫ (α_ D P P).hom ≫ D ◁ (β_ P P).inv`. -/
@[reassoc]
theorem braiding_whiskerRight_comp_coevaluation [BraidedCategory C] (D P : C) [ExactPairing D P] :
    (ρ_ P).inv ≫ P ◁ η_ D P ≫ (α_ P D P).inv ≫ (β_ P D).hom ▷ P ≫ (α_ D P P).hom =
      (λ_ P).inv ≫ η_ D P ▷ P ≫ (α_ D P P).hom ≫ D ◁ (β_ P P).inv := by
  have h1 :
      (α_ P D P).inv ≫ (β_ P D).hom ▷ P ≫ (α_ D P P).hom =
        (β_ P (D ⊗ P)).hom ≫ (α_ D P P).hom ≫ D ◁ (β_ P P).inv := by
    rw [braiding_tensor_right_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
  rw [h1, braiding_naturality_right_assoc, rightUnitor_inv_braiding_assoc]

/-- Left dual isomorphism `leftDualIso p₁ p₂` commutes with coevaluation:
`η₁ ≫ (leftDualIso p₁ p₂).hom ▷ P = η₂`. -/
@[reassoc (attr := simp)]
theorem coevaluation_comp_leftDualIso_hom {D₁ D₂ P : C}
    (p₁ : ExactPairing D₁ P) (p₂ : ExactPairing D₂ P) :
    @ExactPairing.coevaluation C _ _ D₁ P p₁ ≫ (leftDualIso p₁ p₂).hom ▷ P =
      @ExactPairing.coevaluation C _ _ D₂ P p₂ := by
  have h := @coevaluation_comp_leftAdjointMate C _ _ P P ⟨D₂⟩ ⟨D₁⟩ (𝟙 P)
  change @ExactPairing.coevaluation C _ _ D₁ P p₁ ≫ (leftDualIso p₁ p₂).hom ▷ P =
    @ExactPairing.coevaluation C _ _ D₂ P p₂ ≫ D₂ ◁ 𝟙 P at h
  rwa [whiskerLeft_id, Category.comp_id] at h

/-- Left dual isomorphism `leftDualIso p₁ p₂` commutes with evaluation:
`P ◁ (leftDualIso p₁ p₂).hom ≫ ε₂ = ε₁`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_leftDualIso_hom_comp_evaluation {D₁ D₂ P : C}
    (p₁ : ExactPairing D₁ P) (p₂ : ExactPairing D₂ P) :
    P ◁ (leftDualIso p₁ p₂).hom ≫ @ExactPairing.evaluation C _ _ D₂ P p₂ =
      @ExactPairing.evaluation C _ _ D₁ P p₁ := by
  have h := @leftAdjointMate_comp_evaluation C _ _ P P ⟨D₂⟩ ⟨D₁⟩ (𝟙 P)
  change P ◁ (leftDualIso p₁ p₂).hom ≫ @ExactPairing.evaluation C _ _ D₂ P p₂ =
    (𝟙 P) ▷ D₁ ≫ @ExactPairing.evaluation C _ _ D₁ P p₁ at h
  rwa [id_whiskerRight, Category.id_comp] at h

/-- Left whiskering by `(leftDualIso p₁ p₂).hom` on `D₁ ⊗ P` intertwines the internal
endomorphism algebra structures `ExactPairing.endMonObj D₁ P` and
`ExactPairing.endMonObj D₂ P`. -/
theorem isMonHom_leftDualIso_whiskerRight {D₁ D₂ P : C}
    (p₁ : ExactPairing D₁ P) (p₂ : ExactPairing D₂ P) :
    @IsMonHom C _ _ (D₁ ⊗ P) (D₂ ⊗ P)
      (@ExactPairing.endMonObj C _ _ D₁ P p₁)
      (@ExactPairing.endMonObj C _ _ D₂ P p₂)
      ((leftDualIso p₁ p₂).hom ▷ P) :=
  @IsMonHom.mk C _ _ (D₁ ⊗ P) (D₂ ⊗ P)
    (@ExactPairing.endMonObj C _ _ D₁ P p₁)
    (@ExactPairing.endMonObj C _ _ D₂ P p₂)
    ((leftDualIso p₁ p₂).hom ▷ P)
    (coevaluation_comp_leftDualIso_hom p₁ p₂)
    (by
      simp only [ExactPairing.endMonObj_mul, Category.assoc]
      rw [tensorHom_def, Category.assoc]
      slice_rhs 2 3 => rw [associator_inv_naturality_middle]
      slice_rhs 1 2 => rw [associator_inv_naturality_left]
      simp only [Category.assoc]
      congr 1
      simp only [← comp_whiskerRight]
      congr 1
      calc
        (α_ D₁ P D₁).hom ≫ D₁ ◁ @ExactPairing.evaluation C _ _ D₁ P p₁ ≫ (ρ_ D₁).hom ≫
            (leftDualIso p₁ p₂).hom =
          (α_ D₁ P D₁).hom ≫
            D₁ ◁ (P ◁ (leftDualIso p₁ p₂).hom ≫ @ExactPairing.evaluation C _ _ D₂ P p₂) ≫
            (leftDualIso p₁ p₂).hom ▷ 𝟙_ C ≫ (ρ_ D₂).hom := by
          rw [whiskerLeft_leftDualIso_hom_comp_evaluation p₁ p₂, ← rightUnitor_naturality]
        _ = (α_ D₁ P D₁).hom ≫
            (D₁ ◁ P ◁ (leftDualIso p₁ p₂).hom ≫ (leftDualIso p₁ p₂).hom ▷ (P ⊗ D₂)) ≫
            D₂ ◁ @ExactPairing.evaluation C _ _ D₂ P p₂ ≫ (ρ_ D₂).hom := by
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
          congr 2
          rw [← whisker_exchange_assoc]
        _ = _ := by
          rw [← tensorHom_def', ← id_tensorHom, ← Category.assoc, ← associator_naturality]
          simp only [tensorHom_def, whiskerLeft_id, Category.comp_id, Category.assoc])

end FiniteObjects

end Papers.arxiv_2311_05235
