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

public import Papers.arxiv_2311_05235.Defs

/-!
# Structural Identities for Braided Hopf Braces and `s`-Hopf Braces

This file formalizes the fundamental structural properties of Hopf braces and `s`-Hopf braces in a
general braided monoidal category `C` from Sections 1 and 2 of `arXiv:2311.05235v1`, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2311_05235.HopfBrace.one₁_eq_one₂`: both Hopf algebra structures in a Hopf brace
  share the same unit morphism.
* `Papers.arxiv_2311_05235.HopfBrace.mul₂_eq_mul₁_gamma`: recovery of the second multiplication
  `μ₂` from `μ₁` and `Γ_{H₁}`.
* `Papers.arxiv_2311_05235.HopfBrace.modObj`,
  `Papers.arxiv_2311_05235.HopfBrace.isModAlgebra`: left `H₂`-module algebra structure on
  `(H₁, Γ_{H₁})`.
* `Papers.arxiv_2311_05235.HopfBrace.gamma_whiskerLeft_antipode₁`: interaction of `Γ_{H₁}` with
  the first antipode `λ₁` on the right tensor factor.
* `Papers.arxiv_2311_05235.HopfBrace.comul_whiskerLeft_antipode₂_gamma`: recovery of `λ₁` from
  `Γ_{H₁}` and `λ₂`.
* `Papers.arxiv_2311_05235.HopfBrace.isComonHom_gamma_of_gamma_braiding_comul`,
  `Papers.arxiv_2311_05235.HopfBrace.isComonHom_gamma_of_isCocommutative`: `Γ_{H₁}` is a
  coalgebra morphism whenever condition `(i)` holds (in particular, whenever `H` is cocommutative).
* `Papers.arxiv_2311_05235.HopfBrace.isSHopfBrace_of_isCocommutative`,
  `Papers.arxiv_2311_05235.cocHopfBraceToSHopfBrace`: every cocommutative Hopf brace is an
  `s`-Hopf brace, inducing a full subcategory inclusion `CocHopfBrace C ⥤ SHopfBrace C`.

## Source correspondence

* `main.tex` (`arXiv:2311.05235v1`):
  - Section 1, L388–416 (`\eta_H^1 = \eta_H^2`, left `H_2`-module algebra
    `(H_1, \Gamma_{H_1})`, cocommutative coalgebra-morphism property of
    `\Gamma_{H_1}`, and Lemma `\label{GammaL2}`): `HopfBrace.one₁_eq_one₂`,
    `HopfBrace.gamma_whiskerLeft_antipode₁`, `HopfBrace.modObj`, `HopfBrace.isModAlgebra`,
    `HopfBrace.mul₂_eq_mul₁_gamma`, `HopfBrace.isComonHom_gamma_of_isCocommutative`,
    `HopfBrace.comul_whiskerLeft_antipode₂_gamma`.
  - Section 2, L510–532 and L621–628 (Remark `\label{remark cocom class GH1}`, Remark
    `\label{oldz22}`, Remark `\label{sHB-cocHB}`, and Lemma L621):
    `HopfBrace.gamma_braiding_comul_iff_inv`, `HopfBrace.isSHopfBrace_cocommutativityClass`,
    `HopfBrace.comul_whiskerRight_antipode₂_gamma_iff`,
    `HopfBrace.isComonHom_gamma_of_gamma_braiding_comul`,
    `HopfBrace.isSHopfBrace_of_isCocommutative`, `cocHopfBraceToSHopfBrace`,
    `cocHopfBraceToSHopfBrace_comp_ι`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_05235

open CategoryTheory MonoidalCategory BraidedCategory
open MonObj ComonObj BimonObj HopfObj ModObj

universe v u

section ComonConvHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

private lemma isComonHom_mul (M : C) [BimonObj M] : IsComonHom μ[M] where
  hom_counit := by
    rw [Comon.tensorObj_counit]
    exact Bimon.mul_counit M
  hom_comul := by
    rw [Comon.tensorObj_comul, Category.assoc]
    exact BimonObj.mul_comul M

private lemma isComonHom_whiskerLeft_counit_rightUnitor (A B : C) [ComonObj A] [ComonObj B] :
    IsComonHom (A ◁ ε[B] ≫ (ρ_ A).hom) where
  hom_counit := by
    rw [Category.assoc, ← rightUnitor_naturality, Comon.tensorObj_counit, tensorHom_def',
      Category.assoc]
    congr 1
    monoidal
  hom_comul := by
    rw [Category.assoc, ← rightUnitor_naturality, Comon.tensorObj_comul, Category.assoc]
    have hnat :
        tensorμ A A B B ≫ ((A ◁ ε[B]) ⊗ₘ (A ◁ ε[B])) =
          (A ⊗ A) ◁ (ε[B] ⊗ₘ ε[B]) ≫ tensorμ A A (𝟙_ C) (𝟙_ C) := by
      simpa only [id_tensorHom, whiskerLeft_id] using
        (tensorμ_natural (𝟙 A) (𝟙 A) ε[B] ε[B]).symm
    rw [← tensorHom_comp_tensorHom]
    slice_rhs 2 3 => rw [hnat]
    slice_rhs 1 2 => rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    have hεB : Δ[B] ≫ (ε[B] ⊗ₘ ε[B]) = ε[B] ≫ (λ_ (𝟙_ C)).inv := by
      rw [tensorHom_def, ComonObj.counit_comul_assoc, leftUnitor_inv_naturality]
    rw [hεB, ← tensorHom_def'_assoc]
    have hsplit :
        Δ[A] ⊗ₘ (ε[B] ≫ (λ_ (𝟙_ C)).inv) = (Δ[A] ⊗ₘ ε[B]) ≫ (A ⊗ A) ◁ (λ_ (𝟙_ C)).inv := by
      nth_rw 1 [← Category.comp_id Δ[A]]
      rw [← tensorHom_comp_tensorHom, id_tensorHom]
    rw [hsplit]
    simp only [Category.assoc]
    congr 1
    simp only [tensorμ, tensorHom_def, braiding_tensorUnit_right, Category.assoc]
    monoidal

@[reassoc]
private lemma tensorObj_comul_whiskerRight_projLeft (A B : C) [ComonObj A] [ComonObj B] :
    Δ[A ⊗ B] ≫ (A ◁ ε[B] ≫ (ρ_ A).hom) ▷ (A ⊗ B) =
      Δ[A] ▷ B ≫ (α_ A A B).hom := by
  rw [Comon.tensorObj_comul, comp_whiskerRight, Category.assoc]
  have hnat :
      tensorμ A A B B ≫ (A ◁ ε[B]) ▷ (A ⊗ B) =
        (A ⊗ A) ◁ (ε[B] ▷ B) ≫ tensorμ A A (𝟙_ C) B := by
    simpa only [id_tensorHom, tensorHom_id, id_whiskerRight, Category.id_comp] using
      (tensorμ_natural (𝟙 A) (𝟙 A) ε[B] (𝟙 B)).symm
  slice_lhs 2 3 => rw [hnat]
  rw [← Category.assoc (Δ[A] ⊗ₘ Δ[B]), ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, ComonObj.counit_comul, tensorHom_def]
  simp only [Category.assoc]
  congr 1
  simp only [tensorμ, braiding_tensorUnit_right, Category.assoc]
  monoidal

@[reassoc]
private lemma tensorObj_comul_whiskerLeft_projLeft (A B : C) [ComonObj A] [ComonObj B] :
    Δ[A ⊗ B] ≫ (A ⊗ B) ◁ (A ◁ ε[B] ≫ (ρ_ A).hom) =
      Δ[A] ▷ B ≫ (α_ A A B).hom ≫ A ◁ (β_ A B).hom ≫ (α_ A B A).inv := by
  rw [Comon.tensorObj_comul, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hnat :
      tensorμ A A B B ≫ (A ⊗ B) ◁ (A ◁ ε[B]) =
        (A ⊗ A) ◁ (B ◁ ε[B]) ≫ tensorμ A A B (𝟙_ C) := by
    simpa only [id_tensorHom, tensorHom_id, id_whiskerRight, Category.id_comp] using
      (tensorμ_natural (𝟙 A) (𝟙 A) (𝟙 B) ε[B]).symm
  slice_lhs 2 3 => rw [hnat]
  rw [← Category.assoc (Δ[A] ⊗ₘ Δ[B]), ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, ComonObj.comul_counit, tensorHom_def]
  simp only [Category.assoc]
  congr 1
  simp only [tensorμ, Category.assoc]
  monoidal

end ComonConvHelpers

namespace HopfBrace

section StructuralIdentities

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Action of `H.gamma` on the second unit `H.hopf₂.one` in the right tensor slot. -/
@[reassoc]
theorem gamma_one₂_eq_counit_one₁ (H : HopfBrace C) :
    H.X ◁ H.hopf₂.one ≫ H.gamma = (ρ_ H.X).hom ≫ H.hopf₁.counit ≫ H.hopf₁.one := by
  rw [H.gamma_def, whisker_exchange_assoc, associator_naturality_right_assoc]
  have h1 :
      H.X ◁ (H.X ◁ H.hopf₂.one) ≫ (H.hopf₁.antipode ⊗ₘ H.hopf₂.mul) =
        H.hopf₁.antipode ⊗ₘ (ρ_ H.X).hom := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      @MonObj.mul_one C _ _ H.X H.hopf₂.toMonObj]
  slice_lhs 3 4 => rw [h1]
  rw [tensorHom_def', ← Category.assoc (α_ H.X H.X (𝟙_ C)).hom]
  have hρ :
      H.hopf₁.comul ▷ 𝟙_ C ≫ (α_ H.X H.X (𝟙_ C)).hom ≫ H.X ◁ (ρ_ H.X).hom =
        (ρ_ H.X).hom ≫ H.hopf₁.comul := by
    rw [← rightUnitor_naturality]
    congr 1
    monoidal
  slice_lhs 1 3 => rw [hρ]
  rw [Category.assoc, Category.assoc, @HopfObj.antipode_left C _ _ _ H.X H.hopf₁]

/-- Both Hopf algebra structures in a Hopf brace share the exact same unit morphism. -/
theorem one₁_eq_one₂ (H : HopfBrace C) : H.hopf₁.one = H.hopf₂.one := by
  let _ : HopfObj H.X := H.hopf₁
  let _ : ComonObj (𝟙_ C) :=
    { counit := 𝟙 (𝟙_ C)
      comul := (λ_ (𝟙_ C)).inv
      counit_comul := by simp
      comul_counit := by monoidal
      comul_assoc := by monoidal }
  have hone_counit₂ : H.hopf₂.one ≫ ε[H.X] = 𝟙 (𝟙_ C) := by
    change H.hopf₂.one ≫ H.hopf₁.counit = 𝟙 (𝟙_ C)
    rw [← H.hopf₂_counit]
    exact @BimonObj.one_counit C _ _ _ H.X H.hopf₂.toBimonObj
  have hone_comul₂ : H.hopf₂.one ≫ Δ[H.X] = (λ_ (𝟙_ C)).inv ≫ (H.hopf₂.one ⊗ₘ H.hopf₂.one) := by
    change H.hopf₂.one ≫ H.hopf₁.comul = (λ_ (𝟙_ C)).inv ≫ (H.hopf₂.one ⊗ₘ H.hopf₂.one)
    rw [← H.hopf₂_comul]
    exact @Bimon.one_comul C _ _ _ H.X H.hopf₂.toBimonObj
  have hγ_one₂_one₂ :
      (H.hopf₂.one ⊗ₘ H.hopf₂.one) ≫ H.gamma = (λ_ (𝟙_ C)).hom ≫ η[H.X] := by
    rw [tensorHom_def_assoc, H.gamma_one₂_eq_counit_one₁, rightUnitor_naturality_assoc,
      ← Category.assoc H.hopf₂.one, hone_counit₂, Category.id_comp]
    congr 1
    monoidal
  have hmul₂_one₂_one₂ :
      (H.hopf₂.one ⊗ₘ H.hopf₂.one) ≫ H.hopf₂.mul = (λ_ (𝟙_ C)).hom ≫ H.hopf₂.one := by
    rw [tensorHom_def_assoc, @MonObj.mul_one C _ _ H.X H.hopf₂.toMonObj, rightUnitor_naturality]
    congr 1
    monoidal
  have hidem : (λ_ (𝟙_ C)).inv ≫ (H.hopf₂.one ⊗ₘ H.hopf₂.one) ≫ μ[H.X] = H.hopf₂.one := by
    have hbr := (H.hopf₂.one ⊗ₘ (H.hopf₂.one ⊗ₘ H.hopf₂.one)) ≫= H.mul₂_mul₁_gamma
    have hL :
        (H.hopf₂.one ⊗ₘ (H.hopf₂.one ⊗ₘ H.hopf₂.one)) ≫ H.X ◁ μ[H.X] ≫ H.hopf₂.mul =
          (λ_ (𝟙_ C ⊗ 𝟙_ C)).hom ≫ (H.hopf₂.one ⊗ₘ H.hopf₂.one) ≫ μ[H.X] := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_def'_assoc,
        @MonObj.one_mul C _ _ H.X H.hopf₂.toMonObj, leftUnitor_naturality]
    have hR :
        (H.hopf₂.one ⊗ₘ (H.hopf₂.one ⊗ₘ H.hopf₂.one)) ≫
            Δ[H.X] ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X ≫
            (H.hopf₂.mul ⊗ₘ H.gamma) ≫ μ[H.X] =
          (λ_ (𝟙_ C ⊗ 𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom ≫ H.hopf₂.one := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, hone_comul₂,
        tensorHom_def_assoc, comp_whiskerRight_assoc]
      slice_lhs 2 3 => rw [← tensorHom_def]
      slice_lhs 2 3 => rw [tensorμ_natural]
      simp only [Category.assoc]
      rw [tensorHom_comp_tensorHom_assoc, hmul₂_one₂_one₂, hγ_one₂_one₂,
        ← tensorHom_comp_tensorHom_assoc]
      have hmul₁_one₂_one₁ :
          (H.hopf₂.one ⊗ₘ η[H.X]) ≫ μ[H.X] = (ρ_ (𝟙_ C)).hom ≫ H.hopf₂.one := by
        rw [tensorHom_def_assoc, MonObj.mul_one, rightUnitor_naturality]
      rw [hmul₁_one₂_one₁]
      simp only [← Category.assoc]
      congr 1
      simp only [tensorμ, tensorHom_def, braiding_tensorUnit_left, Category.assoc]
      monoidal
    change (H.hopf₂.one ⊗ₘ (H.hopf₂.one ⊗ₘ H.hopf₂.one)) ≫ H.X ◁ μ[H.X] ≫ H.hopf₂.mul =
      (H.hopf₂.one ⊗ₘ (H.hopf₂.one ⊗ₘ H.hopf₂.one)) ≫
        Δ[H.X] ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X ≫ (H.hopf₂.mul ⊗ₘ H.gamma) ≫ μ[H.X] at hbr
    rw [hL, hR] at hbr
    have hbr' := (Iso.inv_comp_eq (λ_ (𝟙_ C ⊗ 𝟙_ C))).mpr hbr
    rw [Iso.inv_hom_id_assoc] at hbr'
    exact (Iso.inv_comp_eq (λ_ (𝟙_ C))).mpr hbr'
  have hComon : IsComonHom H.hopf₂.one :=
    { hom_counit := hone_counit₂
      hom_comul := hone_comul₂ }
  let u : Conv (𝟙_ C) H.X := Conv.ofHom H.hopf₂.one
  let w : Conv (𝟙_ C) H.X := Conv.mapLeft H.hopf₂.one H.X (Conv.ofHom 𝒮[H.X])
  have huw : u * w = 1 := by
    have hu : u = Conv.mapLeft H.hopf₂.one H.X (Conv.ofHom (𝟙 H.X)) := by
      ext; simp [u]
    rw [hu, ← map_mul]
    have hmul1 : Conv.ofHom (𝟙 H.X) * Conv.ofHom 𝒮[H.X] = (1 : Conv H.X H.X) :=
      (Conv.unitOfHopfObj H.X).val_inv
    rw [hmul1, map_one]
  have huu : u * u = u := by
    ext
    rw [Conv.asHom_mul_eq_tensorHom, Conv.asHom_ofHom]
    exact hidem
  have hu1 : u = 1 := by
    calc
      u = u * 1 := (_root_.mul_one u).symm
      _ = u * (u * w) := by rw [huw]
      _ = (u * u) * w := (_root_.mul_assoc u u w).symm
      _ = u * w := by rw [huu]
      _ = 1 := huw
  have has := congrArg Conv.asHom hu1
  change H.hopf₂.one = 𝟙 (𝟙_ C) ≫ H.hopf₁.one at has
  rw [Category.id_comp] at has
  exact has.symm

/-- Rewriting `H.hopf₂.one` to `H.hopf₁.one`. -/
theorem hopf₂_one (H : HopfBrace C) : H.hopf₂.one = H.hopf₁.one :=
  H.one₁_eq_one₂.symm

/-- Recovery of the second multiplication `H.hopf₂.mul` from `H.hopf₁` and `H.gamma`. -/
@[reassoc]
theorem mul₂_eq_mul₁_gamma (H : HopfBrace C) :
    H.hopf₂.mul =
      H.hopf₁.comul ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ H.hopf₁.mul := by
  let _ : HopfObj H.X := H.hopf₁
  change H.hopf₂.mul = Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ μ[H.X]
  rw [H.gamma_def]
  change H.hopf₂.mul =
    Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
      H.X ◁ (Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ (𝒮[H.X] ⊗ₘ H.hopf₂.mul) ≫ μ[H.X]) ≫ μ[H.X]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hcoassoc :
      Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ (Δ[H.X] ▷ H.X) ≫
          H.X ◁ (α_ H.X H.X H.X).hom =
        Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ Δ[H.X] ▷ (H.X ⊗ H.X) ≫
          (α_ H.X H.X (H.X ⊗ H.X)).hom := by
    slice_lhs 2 3 => rw [← associator_naturality_middle]
    slice_lhs 1 2 => rw [← comp_whiskerRight, ComonObj.comul_assoc]
    simp only [comp_whiskerRight, Category.assoc]
    slice_lhs 3 5 => rw [pentagon]
    slice_lhs 2 3 => rw [associator_naturality_left]
    simp only [Category.assoc]
  slice_rhs 1 4 => rw [hcoassoc]
  have hmul :
      (α_ H.X H.X (H.X ⊗ H.X)).hom ≫ H.X ◁ (𝒮[H.X] ⊗ₘ H.hopf₂.mul) ≫ H.X ◁ μ[H.X] ≫ μ[H.X] =
        ((H.X ◁ 𝒮[H.X]) ⊗ₘ H.hopf₂.mul) ≫ μ[H.X] ▷ H.X ≫ μ[H.X] := by
    rw [MonObj.mul_assoc_flip, ← id_tensorHom, associator_inv_naturality_assoc,
      Iso.hom_inv_id_assoc, id_tensorHom]
  simp only [Category.assoc]
  rw [hmul]
  have hant :
      Δ[H.X] ▷ (H.X ⊗ H.X) ≫ ((H.X ◁ 𝒮[H.X]) ⊗ₘ H.hopf₂.mul) ≫ μ[H.X] ▷ H.X =
        (ε[H.X] ≫ η[H.X]) ⊗ₘ H.hopf₂.mul := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, HopfObj.antipode_right]
  slice_rhs 3 5 => rw [hant]
  rw [tensorHom_def_assoc, comp_whiskerRight_assoc]
  slice_rhs 4 5 => rw [← whisker_exchange]
  rw [Category.assoc, MonObj.one_mul, ← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc, ComonObj.counit_comul]
  monoidal

/-- Left unit law for `H.gamma` with respect to `H.hopf₂.one`. -/
@[reassoc]
theorem one₂_gamma (H : HopfBrace C) :
    H.hopf₂.one ▷ H.X ≫ H.gamma = (λ_ H.X).hom := by
  rw [H.gamma_def, ← comp_whiskerRight_assoc, ← H.hopf₂_comul,
    @Bimon.one_comul C _ _ _ H.X H.hopf₂.toBimonObj, comp_whiskerRight_assoc]
  have h1 :
      (H.hopf₂.one ⊗ₘ H.hopf₂.one) ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
          (H.hopf₁.antipode ⊗ₘ H.hopf₂.mul) =
        (α_ (𝟙_ C) (𝟙_ C) H.X).hom ≫ (H.hopf₁.one ⊗ₘ (λ_ H.X).hom) := by
    rw [← tensorHom_id, associator_naturality_assoc, tensorHom_id, tensorHom_comp_tensorHom,
      @MonObj.one_mul C _ _ H.X H.hopf₂.toMonObj, H.hopf₂_one,
      @HopfObj.one_antipode C _ _ _ H.X H.hopf₁]
  slice_lhs 2 4 => rw [h1]
  rw [Category.assoc, tensorHom_def'_assoc, @MonObj.one_mul C _ _ H.X H.hopf₁.toMonObj]
  monoidal

/-- Left unit law for `H.gamma` with respect to `H.hopf₁.one`. -/
@[reassoc]
theorem one₁_gamma (H : HopfBrace C) :
    H.hopf₁.one ▷ H.X ≫ H.gamma = (λ_ H.X).hom := by
  rw [H.one₁_eq_one₂, H.one₂_gamma]

/-- Action of `H.gamma` on `H.hopf₁.one` in the right tensor slot. -/
@[reassoc]
theorem gamma_one₁ (H : HopfBrace C) :
    H.X ◁ H.hopf₁.one ≫ H.gamma = (ρ_ H.X).hom ≫ H.hopf₁.counit ≫ H.hopf₁.one := by
  conv_lhs => rw [H.one₁_eq_one₂]
  exact H.gamma_one₂_eq_counit_one₁

/-- Action of `H.gamma` on `H.hopf₂.one` in the right tensor slot, expressed via `H.hopf₂`. -/
@[reassoc]
theorem gamma_one₂ (H : HopfBrace C) :
    H.X ◁ H.hopf₂.one ≫ H.gamma = (ρ_ H.X).hom ≫ H.hopf₂.counit ≫ H.hopf₂.one := by
  rw [H.gamma_one₂_eq_counit_one₁, H.hopf₂_counit, H.hopf₂_one]

/-- Compatibility of `H.gamma` with the first multiplication `H.hopf₁.mul`. -/
@[reassoc]
theorem gamma_mul₁ (H : HopfBrace C) :
    H.X ◁ H.hopf₁.mul ≫ H.gamma =
      H.hopf₁.comul ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X ≫
        (H.gamma ⊗ₘ H.gamma) ≫ H.hopf₁.mul := by
  let _ : HopfObj H.X := H.hopf₁
  change H.X ◁ μ[H.X] ≫ H.gamma =
    Δ[H.X] ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X ≫ (H.gamma ⊗ₘ H.gamma) ≫ μ[H.X]
  nth_rw 1 [H.gamma_def]
  nth_rw 1 [H.gamma_def]
  change H.X ◁ μ[H.X] ≫ Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
      (𝒮[H.X] ⊗ₘ H.hopf₂.mul) ≫ μ[H.X] =
    Δ[H.X] ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X ≫
      ((Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ (𝒮[H.X] ⊗ₘ H.hopf₂.mul) ≫ μ[H.X]) ⊗ₘ H.gamma) ≫
      μ[H.X]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc]
  have h1 :
      H.X ◁ (H.X ◁ μ[H.X]) ≫ (𝒮[H.X] ⊗ₘ H.hopf₂.mul) =
        𝒮[H.X] ⊗ₘ (H.X ◁ μ[H.X] ≫ H.hopf₂.mul) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  slice_lhs 3 4 => rw [h1]
  rw [H.mul₂_mul₁_gamma]
  change Δ[H.X] ▷ (H.X ⊗ H.X) ≫ (α_ H.X H.X (H.X ⊗ H.X)).hom ≫
      (𝒮[H.X] ⊗ₘ (Δ[H.X] ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X ≫
        (H.hopf₂.mul ⊗ₘ H.gamma) ≫ μ[H.X])) ≫ μ[H.X] = _
  have hfactorL :
      (𝒮[H.X] ⊗ₘ (Δ[H.X] ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X ≫
          (H.hopf₂.mul ⊗ₘ H.gamma) ≫ μ[H.X])) ≫ μ[H.X] =
        H.X ◁ (Δ[H.X] ▷ (H.X ⊗ H.X)) ≫ H.X ◁ tensorμ H.X H.X H.X H.X ≫
          (α_ H.X (H.X ⊗ H.X) (H.X ⊗ H.X)).inv ≫
          (((𝒮[H.X] ⊗ₘ H.hopf₂.mul) ≫ μ[H.X]) ⊗ₘ H.gamma) ≫ μ[H.X] := by
    have hsplit :
        𝒮[H.X] ⊗ₘ (Δ[H.X] ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X ≫
            (H.hopf₂.mul ⊗ₘ H.gamma) ≫ μ[H.X]) =
          H.X ◁ (Δ[H.X] ▷ (H.X ⊗ H.X)) ≫ H.X ◁ tensorμ H.X H.X H.X H.X ≫
            (𝒮[H.X] ⊗ₘ (H.hopf₂.mul ⊗ₘ H.gamma)) ≫ H.X ◁ μ[H.X] := by
      simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    rw [hsplit, Category.assoc, Category.assoc, Category.assoc, MonObj.mul_assoc_flip,
      associator_inv_naturality_assoc]
    congr 3
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [hfactorL]
  have hfactorR :
      ((Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ (𝒮[H.X] ⊗ₘ H.hopf₂.mul) ≫ μ[H.X]) ⊗ₘ H.gamma) =
        (Δ[H.X] ▷ H.X) ▷ (H.X ⊗ H.X) ≫ (α_ H.X H.X H.X).hom ▷ (H.X ⊗ H.X) ≫
          (((𝒮[H.X] ⊗ₘ H.hopf₂.mul) ≫ μ[H.X]) ⊗ₘ H.gamma) := by
    nth_rw 1 [← Category.id_comp H.gamma, ← Category.id_comp H.gamma]
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, tensorHom_id, tensorHom_id]
  rw [hfactorR]
  have hnatR :
      tensorμ H.X H.X H.X H.X ≫ (Δ[H.X] ▷ H.X) ▷ (H.X ⊗ H.X) =
        (Δ[H.X] ▷ H.X) ▷ (H.X ⊗ H.X) ≫ tensorμ (H.X ⊗ H.X) H.X H.X H.X := by
    simpa only [tensorHom_id, id_tensorHom, id_whiskerRight, Category.id_comp] using
      (tensorμ_natural Δ[H.X] (𝟙 H.X) (𝟙 H.X) (𝟙 H.X)).symm
  slice_rhs 2 3 => rw [hnatR]
  slice_lhs 2 3 => rw [← associator_naturality_middle]
  slice_lhs 1 2 => rw [← comp_whiskerRight, ComonObj.comul_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  congr 2
  simp only [← Category.assoc]
  congr 2
  simp only [tensorμ, Category.assoc]
  monoidal

/-- Left `H.hopf₂.mul` module associativity law for `H.gamma`. -/
@[reassoc]
theorem mul₂_gamma (H : HopfBrace C) :
    H.hopf₂.mul ▷ H.X ≫ H.gamma =
      (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ H.gamma := by
  let _ : HopfObj H.X := H.hopf₁
  have hμ₂ : IsComonHom H.hopf₂.mul := by
    let hB₂ : BimonObj H.X := H.hopf₂.toBimonObj
    have hc : @IsComonHom C _ _ (H.X ⊗ H.X) H.X _ hB₂.toComonObj H.hopf₂.mul :=
      @isComonHom_mul C _ _ _ H.X hB₂
    exact H.toComonObj_eq.symm ▸ hc
  let π : (H.X ⊗ H.X) ⊗ H.X ⟶ H.X ⊗ H.X := (H.X ⊗ H.X) ◁ ε[H.X] ≫ (ρ_ (H.X ⊗ H.X)).hom
  have hπ : IsComonHom π := isComonHom_whiskerLeft_counit_rightUnitor (H.X ⊗ H.X) H.X
  let q : (H.X ⊗ H.X) ⊗ H.X ⟶ H.X := π ≫ H.hopf₂.mul
  have hq : IsComonHom q := inferInstance
  let v : (Conv ((H.X ⊗ H.X) ⊗ H.X) H.X)ˣ :=
    Units.map (Conv.mapLeft q H.X) (Conv.unitOfHopfObj H.X)
  have hv_val : (v : Conv ((H.X ⊗ H.X) ⊗ H.X) H.X) = Conv.ofHom q := by
    simp [v]
  have hq_mul :
      ∀ g : (H.X ⊗ H.X) ⊗ H.X ⟶ H.X,
        Conv.asHom ((v : Conv ((H.X ⊗ H.X) ⊗ H.X) H.X) * Conv.ofHom g) =
          Δ[H.X ⊗ H.X] ▷ H.X ≫ (α_ (H.X ⊗ H.X) (H.X ⊗ H.X) H.X).hom ≫
            (H.hopf₂.mul ⊗ₘ g) ≫ μ[H.X] := by
    intro g
    rw [hv_val, Conv.asHom_mul, Conv.asHom_ofHom, Conv.asHom_ofHom]
    dsimp only [q, π]
    rw [comp_whiskerRight, Category.assoc, tensorObj_comul_whiskerRight_projLeft_assoc,
      ← tensorHom_def_assoc]
  have hL :
      (v : Conv ((H.X ⊗ H.X) ⊗ H.X) H.X) * Conv.ofHom (H.hopf₂.mul ▷ H.X ≫ H.gamma) =
        Conv.ofHom (H.hopf₂.mul ▷ H.X ≫ H.hopf₂.mul) := by
    apply Conv.ext
    rw [hq_mul, Conv.asHom_ofHom]
    have h1 :
        (α_ (H.X ⊗ H.X) (H.X ⊗ H.X) H.X).hom ≫
            (H.hopf₂.mul ⊗ₘ (H.hopf₂.mul ▷ H.X ≫ H.gamma)) =
          (H.hopf₂.mul ⊗ₘ H.hopf₂.mul) ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma := by
      nth_rw 1 [← Category.comp_id H.hopf₂.mul]
      rw [← tensorHom_comp_tensorHom, id_tensorHom, ← tensorHom_id, ← associator_naturality_assoc,
        tensorHom_id]
    slice_lhs 2 3 => rw [h1]
    rw [Category.assoc, ← comp_whiskerRight_assoc, ← IsComonHom.hom_comul,
      comp_whiskerRight_assoc, Category.assoc]
    change H.hopf₂.mul ▷ H.X ≫
      (H.hopf₁.comul ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ H.hopf₁.mul) = _
    rw [← H.mul₂_eq_mul₁_gamma]
  have hR :
      (v : Conv ((H.X ⊗ H.X) ⊗ H.X) H.X) *
          Conv.ofHom ((α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ H.gamma) =
        Conv.ofHom ((α_ H.X H.X H.X).hom ≫ H.X ◁ H.hopf₂.mul ≫ H.hopf₂.mul) := by
    apply Conv.ext
    rw [hq_mul, Conv.asHom_ofHom, ← cancel_epi (α_ H.X H.X H.X).inv]
    simp only [Iso.inv_hom_id_assoc]
    have hRHS_expand :
        H.X ◁ H.hopf₂.mul ≫ H.hopf₂.mul =
          H.X ◁ (Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma) ≫
            Δ[H.X] ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X ≫
            (H.hopf₂.mul ⊗ₘ H.gamma) ≫ μ[H.X] := by
      nth_rw 1 [H.mul₂_eq_mul₁_gamma]
      change H.X ◁ (Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ H.hopf₁.mul) ≫
        H.hopf₂.mul = _
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [H.mul₂_mul₁_gamma]
    rw [hRHS_expand, MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc,
      MonoidalCategory.whiskerLeft_comp_assoc]
    have hnat :
        (H.X ⊗ H.X) ◁ (H.X ◁ H.gamma) ≫ tensorμ H.X H.X H.X H.X =
          tensorμ H.X H.X H.X (H.X ⊗ H.X) ≫ (H.X ⊗ H.X) ◁ (H.X ◁ H.gamma) := by
      simpa only [tensorHom_id, id_tensorHom, id_whiskerRight, whiskerLeft_id] using
        tensorμ_natural (𝟙 H.X) (𝟙 H.X) (𝟙 H.X) H.gamma
    slice_rhs 4 5 => rw [hnat]
    have hγ2 :
        (H.X ⊗ H.X) ◁ (H.X ◁ H.gamma) ≫ (H.hopf₂.mul ⊗ₘ H.gamma) =
          H.hopf₂.mul ⊗ₘ (H.X ◁ H.gamma ≫ H.gamma) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    slice_rhs 5 6 => rw [hγ2]
    have hpull :
        (H.hopf₂.mul ⊗ₘ ((α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ H.gamma)) =
          (H.X ⊗ H.X) ◁ (α_ H.X H.X H.X).hom ≫
            (H.hopf₂.mul ⊗ₘ (H.X ◁ H.gamma ≫ H.gamma)) := by
      nth_rw 1 [← Category.id_comp H.hopf₂.mul]
      rw [← tensorHom_comp_tensorHom, id_tensorHom]
    rw [hpull, Comon.tensorObj_comul, comp_whiskerRight]
    simp only [Category.assoc]
    have hhead :
        (α_ H.X H.X H.X).inv ≫ (Δ[H.X] ⊗ₘ Δ[H.X]) ▷ H.X =
          (Δ[H.X] ⊗ₘ (Δ[H.X] ▷ H.X)) ≫ (α_ (H.X ⊗ H.X) (H.X ⊗ H.X) H.X).inv := by
      rw [← tensorHom_id, ← associator_inv_naturality, tensorHom_id]
    slice_lhs 1 2 => rw [hhead]
    have hheadR :
        H.X ◁ (Δ[H.X] ▷ H.X) ≫ Δ[H.X] ▷ ((H.X ⊗ H.X) ⊗ H.X) =
          (Δ[H.X] ⊗ₘ (Δ[H.X] ▷ H.X)) := by
      rw [← tensorHom_def']
    slice_rhs 1 2 => rw [hheadR]
    simp only [Category.assoc]
    congr 1
    simp only [← Category.assoc]
    congr 1
    simp only [tensorμ, tensorHom_def, Category.assoc]
    monoidal
  have heq :
      (v : Conv ((H.X ⊗ H.X) ⊗ H.X) H.X) * Conv.ofHom (H.hopf₂.mul ▷ H.X ≫ H.gamma) =
        (v : Conv ((H.X ⊗ H.X) ⊗ H.X) H.X) *
          Conv.ofHom ((α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ H.gamma) := by
    rw [hL, hR, @MonObj.mul_assoc C _ _ H.X H.hopf₂.toMonObj]
  exact Conv.ofHom.injective (v.isUnit.mul_right_inj.mp heq)

/-- Left `H.hopf₂`-module structure on `H.X` with action `H.gamma`. -/
@[expose, instance_reducible]
def modObj (H : HopfBrace C) : @ModObj C _ _ C _ _ H.X H.hopf₂.toMonObj H.X :=
  let _ : MonObj H.X := H.hopf₂.toMonObj
  { smul := H.gamma
    one_smul := H.one₂_gamma
    mul_smul := H.mul₂_gamma }

/-- Action morphism of `HopfBrace.modObj`. -/
@[simp]
theorem modObj_smul (H : HopfBrace C) : H.modObj.smul = H.gamma :=
  rfl

/-- `(H.X, H.hopf₁, H.gamma)` is a left `H.hopf₂`-module algebra in `C`. -/
theorem isModAlgebra (H : HopfBrace C) :
    @IsModAlgebra C _ _ _ H.X H.X H.hopf₂ H.hopf₁.toMonObj H.modObj :=
  @IsModAlgebra.mk C _ _ _ H.X H.X H.hopf₂ H.hopf₁.toMonObj H.modObj
    (by
      change H.X ◁ H.hopf₁.one ≫ H.gamma = (ρ_ H.X).hom ≫ H.hopf₂.counit ≫ H.hopf₁.one
      rw [H.hopf₂_counit]
      exact H.gamma_one₁)
    (by
      change H.X ◁ H.hopf₁.mul ≫ H.gamma =
        H.hopf₂.comul ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X ≫
          (H.gamma ⊗ₘ H.gamma) ≫ H.hopf₁.mul
      rw [H.hopf₂_comul]
      exact H.gamma_mul₁)

/-- Expression for `H.gamma` precomposed with `H.X ◁ H.hopf₁.antipode`. -/
@[reassoc]
theorem gamma_whiskerLeft_antipode₁ (H : HopfBrace C) :
    H.X ◁ H.hopf₁.antipode ≫ H.gamma =
      H.hopf₁.comul ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ (β_ H.X H.X).hom ≫
        (α_ H.X H.X H.X).inv ≫ (H.hopf₂.mul ≫ H.hopf₁.antipode) ▷ H.X ≫ H.hopf₁.mul := by
  let _ : HopfObj H.X := H.hopf₁
  have hμ₂ : IsComonHom H.hopf₂.mul := by
    let hB₂ : BimonObj H.X := H.hopf₂.toBimonObj
    have hc : @IsComonHom C _ _ (H.X ⊗ H.X) H.X _ hB₂.toComonObj H.hopf₂.mul :=
      @isComonHom_mul C _ _ _ H.X hB₂
    exact H.toComonObj_eq.symm ▸ hc
  let p₁ : H.X ⊗ H.X ⟶ H.X := H.X ◁ ε[H.X] ≫ (ρ_ H.X).hom
  have hp₁ : IsComonHom p₁ := isComonHom_whiskerLeft_counit_rightUnitor H.X H.X
  let u : (Conv (H.X ⊗ H.X) H.X)ˣ :=
    Units.map (Conv.mapLeft p₁ H.X) (Conv.unitOfHopfObj H.X)
  let w : (Conv (H.X ⊗ H.X) H.X)ˣ :=
    Units.map (Conv.mapLeft H.hopf₂.mul H.X) (Conv.unitOfHopfObj H.X)
  have hγ_unit :
      Conv.ofHom H.gamma = ((u⁻¹ * w : (Conv (H.X ⊗ H.X) H.X)ˣ) : Conv (H.X ⊗ H.X) H.X) := by
    apply Conv.ext
    rw [Units.val_mul]
    have hu_inv : ((u⁻¹ : (Conv (H.X ⊗ H.X) H.X)ˣ) : Conv (H.X ⊗ H.X) H.X) =
        Conv.ofHom (p₁ ≫ 𝒮[H.X]) := by
      dsimp only [u]
      rw [← map_inv]
      simp
    have hw_val : (w : Conv (H.X ⊗ H.X) H.X) = Conv.ofHom H.hopf₂.mul := by
      simp [w]
    rw [hu_inv, hw_val, Conv.asHom_mul, Conv.asHom_ofHom, Conv.asHom_ofHom]
    dsimp only [p₁]
    rw [comp_whiskerRight, Category.assoc, tensorObj_comul_whiskerRight_projLeft_assoc,
      ← tensorHom_def_assoc]
    exact H.gamma_def
  have hright_inv :
      Conv.ofHom H.gamma * Conv.ofHom (H.X ◁ 𝒮[H.X] ≫ H.gamma) = 1 := by
    apply Conv.ext
    rw [Conv.asHom_mul_eq_tensorHom, Conv.asHom_ofHom, Conv.asHom_ofHom, Conv.asHom_one,
      Comon.tensorObj_comul, Comon.tensorObj_counit]
    have hpull :
        H.gamma ⊗ₘ (H.X ◁ 𝒮[H.X] ≫ H.gamma) =
          (H.X ⊗ H.X) ◁ (H.X ◁ 𝒮[H.X]) ≫ (H.gamma ⊗ₘ H.gamma) := by
      nth_rw 1 [← Category.id_comp H.gamma]
      rw [← tensorHom_comp_tensorHom, id_tensorHom]
    rw [Category.assoc, Category.assoc, hpull]
    have hnat :
        tensorμ H.X H.X H.X H.X ≫ (H.X ⊗ H.X) ◁ (H.X ◁ 𝒮[H.X]) =
          (H.X ⊗ H.X) ◁ (H.X ◁ 𝒮[H.X]) ≫ tensorμ H.X H.X H.X H.X := by
      simpa only [id_tensorHom, whiskerLeft_id, Category.id_comp] using
        (tensorμ_natural (𝟙 H.X) (𝟙 H.X) (𝟙 H.X) 𝒮[H.X]).symm
    slice_lhs 2 3 => rw [hnat]
    simp only [Category.assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_def'_assoc]
    change H.X ◁ (Δ[H.X] ≫ H.X ◁ 𝒮[H.X]) ≫
      (H.hopf₁.comul ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X ≫
        (H.gamma ⊗ₘ H.gamma) ≫ H.hopf₁.mul) = _
    rw [← H.gamma_mul₁, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
      @HopfObj.antipode_right C _ _ _ H.X H.hopf₁, MonoidalCategory.whiskerLeft_comp_assoc,
      H.gamma_one₁]
    rw [← rightUnitor_naturality_assoc, tensorHom_def', Category.assoc]
    congr 2
    monoidal
  have hleft_inv :
      ((w⁻¹ * u : (Conv (H.X ⊗ H.X) H.X)ˣ) : Conv (H.X ⊗ H.X) H.X) * Conv.ofHom H.gamma = 1 := by
    rw [hγ_unit, ← Units.val_mul, _root_.mul_assoc, ← _root_.mul_assoc u, mul_inv_cancel,
      _root_.one_mul, inv_mul_cancel, Units.val_one]
  have hinv_eq :
      Conv.ofHom (H.X ◁ 𝒮[H.X] ≫ H.gamma) =
        ((w⁻¹ * u : (Conv (H.X ⊗ H.X) H.X)ˣ) : Conv (H.X ⊗ H.X) H.X) :=
    (left_inv_eq_right_inv hleft_inv hright_inv).symm
  have has := congrArg Conv.asHom hinv_eq
  rw [Conv.asHom_ofHom, Units.val_mul] at has
  have hw_inv : ((w⁻¹ : (Conv (H.X ⊗ H.X) H.X)ˣ) : Conv (H.X ⊗ H.X) H.X) =
      Conv.ofHom (H.hopf₂.mul ≫ 𝒮[H.X]) := by
    dsimp only [w]
    rw [← map_inv]
    simp
  have hu_val : (u : Conv (H.X ⊗ H.X) H.X) = Conv.ofHom p₁ := by
    simp [u]
  rw [hw_inv, hu_val, Conv.asHom_mul, Conv.asHom_ofHom, Conv.asHom_ofHom,
    ← whisker_exchange_assoc, tensorObj_comul_whiskerLeft_projLeft_assoc] at has
  exact has

/-- Recovery of the first antipode `H.hopf₁.antipode` from `H.gamma` and `H.hopf₂.antipode`. -/
@[reassoc]
theorem comul_whiskerLeft_antipode₂_gamma (H : HopfBrace C) :
    H.hopf₁.comul ≫ H.X ◁ H.hopf₂.antipode ≫ H.gamma = H.hopf₁.antipode := by
  let _ : HopfObj H.X := H.hopf₁
  rw [H.gamma_def, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← ComonObj.comul_assoc_assoc]
  have h1 :
      H.X ◁ H.hopf₁.comul ≫ H.X ◁ (H.X ◁ H.hopf₂.antipode) ≫ (H.hopf₁.antipode ⊗ₘ H.hopf₂.mul) =
        H.hopf₁.antipode ⊗ₘ (H.hopf₂.comul ≫ H.X ◁ H.hopf₂.antipode ≫ H.hopf₂.mul) := by
    rw [H.hopf₂_comul, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, Category.id_comp]
  slice_lhs 2 4 => rw [h1]
  rw [@HopfObj.antipode_right C _ _ _ H.X H.hopf₂, H.hopf₂_counit, H.hopf₂_one]
  change Δ[H.X] ≫ (𝒮[H.X] ⊗ₘ (ε[H.X] ≫ η[H.X])) ≫ μ[H.X] = 𝒮[H.X]
  rw [tensorHom_def_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    MonObj.mul_one, ← whisker_exchange_assoc, ComonObj.comul_counit_assoc,
    rightUnitor_naturality, Iso.inv_hom_id_assoc]

end StructuralIdentities

section SHopfBraces

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-- In a symmetric monoidal category, the braided cocommutativity-class condition `(i)` for
`H.gamma` is equivalent to the corresponding identity written with `(β_ H.X H.X).inv`. -/
theorem gamma_braiding_comul_iff_inv [SymmetricCategory C] (H : HopfBrace C) :
    (H.hopf₁.comul ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ (β_ H.X H.X).hom ≫
          (α_ H.X H.X H.X).inv ≫ H.gamma ▷ H.X =
        (H.hopf₁.comul ≫ (β_ H.X H.X).hom) ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
          H.X ◁ (β_ H.X H.X).hom ≫ (α_ H.X H.X H.X).inv ≫ H.gamma ▷ H.X) ↔
      (H.hopf₁.comul ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ (β_ H.X H.X).inv ≫
          (α_ H.X H.X H.X).inv ≫ H.gamma ▷ H.X =
        (H.hopf₁.comul ≫ (β_ H.X H.X).inv) ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
          H.X ◁ (β_ H.X H.X).inv ≫ (α_ H.X H.X H.X).inv ≫ H.gamma ▷ H.X) := by
  simp only [SymmetricCategory.braiding_swap_eq_inv_braiding H.X H.X]

/-- In a symmetric monoidal category, for any `s`-Hopf brace `H`, the left `H.hopf₂`-module algebra
`(H.X, H.gamma)` lies in the cocommutativity class of `H.hopf₂` (expressed with
`(β_ H.X H.X).inv` and `H.hopf₂.comul`). -/
theorem isSHopfBrace_cocommutativityClass [SymmetricCategory C] (H : HopfBrace C)
    (hS : H.isSHopfBrace) :
    H.hopf₂.comul ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ (β_ H.X H.X).inv ≫
        (α_ H.X H.X H.X).inv ≫ H.gamma ▷ H.X =
      (H.hopf₂.comul ≫ (β_ H.X H.X).inv) ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
        H.X ◁ (β_ H.X H.X).inv ≫ (α_ H.X H.X H.X).inv ≫ H.gamma ▷ H.X := by
  rw [H.hopf₂_comul]
  exact (H.gamma_braiding_comul_iff_inv).mp (H.isSHopfBrace_iff.mp hS).gamma_braiding_comul

variable [BraidedCategory C]

/-- When both antipodes `H.hopf₁.antipode` and `H.hopf₂.antipode` are isomorphisms, the antipode
compatibility `Γ ∘ (λ₂ ⊗ H) ∘ δ = λ₁⁻¹ ∘ λ₂` is equivalent to
`Γ ∘ (H ⊗ λ₂⁻¹) ∘ c_{H,H}⁻¹ ∘ δ = λ₁⁻¹`. -/
theorem comul_whiskerRight_antipode₂_gamma_iff (H : HopfBrace C)
    [IsIso H.hopf₁.antipode] [IsIso H.hopf₂.antipode] :
    H.hopf₁.comul ≫ H.hopf₂.antipode ▷ H.X ≫ H.gamma =
        H.hopf₂.antipode ≫ inv H.hopf₁.antipode ↔
      H.hopf₁.comul ≫ (β_ H.X H.X).inv ≫ H.X ◁ inv H.hopf₂.antipode ≫ H.gamma =
        inv H.hopf₁.antipode := by
  have hant_comul :
      H.hopf₂.antipode ≫ H.hopf₁.comul =
        H.hopf₁.comul ≫ (β_ H.X H.X).hom ≫ (H.hopf₂.antipode ⊗ₘ H.hopf₂.antipode) := by
    rw [← H.hopf₂_comul]
    exact @HopfObj.antipode_comul C _ _ _ H.X H.hopf₂
  constructor
  · intro h
    have hinv_comul :
        inv H.hopf₂.antipode ≫ H.hopf₁.comul =
          H.hopf₁.comul ≫ (β_ H.X H.X).inv ≫
            (inv H.hopf₂.antipode ⊗ₘ inv H.hopf₂.antipode) := by
      rw [← cancel_epi H.hopf₂.antipode, IsIso.hom_inv_id_assoc]
      slice_rhs 1 2 => rw [hant_comul]
      simp only [Category.assoc]
      rw [← braiding_inv_naturality]
      slice_rhs 3 4 =>
        rw [tensorHom_comp_tensorHom, IsIso.hom_inv_id, tensorHom_id, id_whiskerRight]
      rw [Category.id_comp, Iso.hom_inv_id, Category.comp_id]
    calc
      H.hopf₁.comul ≫ (β_ H.X H.X).inv ≫ H.X ◁ inv H.hopf₂.antipode ≫ H.gamma =
        H.hopf₁.comul ≫ (β_ H.X H.X).inv ≫
          ((inv H.hopf₂.antipode ⊗ₘ inv H.hopf₂.antipode) ≫ H.hopf₂.antipode ▷ H.X) ≫
          H.gamma := by
        congr 2
        rw [← tensorHom_id, tensorHom_comp_tensorHom, IsIso.inv_hom_id, Category.comp_id,
          id_tensorHom]
      _ = inv H.hopf₂.antipode ≫ H.hopf₁.comul ≫ H.hopf₂.antipode ▷ H.X ≫ H.gamma := by
        simp only [← Category.assoc]
        congr 2
        simpa only [Category.assoc] using hinv_comul.symm
      _ = inv H.hopf₂.antipode ≫ H.hopf₂.antipode ≫ inv H.hopf₁.antipode := by rw [h]
      _ = inv H.hopf₁.antipode := IsIso.inv_hom_id_assoc H.hopf₂.antipode _
  · intro h
    calc
      H.hopf₁.comul ≫ H.hopf₂.antipode ▷ H.X ≫ H.gamma =
        H.hopf₁.comul ≫ (β_ H.X H.X).hom ≫ (H.hopf₂.antipode ⊗ₘ H.hopf₂.antipode) ≫
          (β_ H.X H.X).inv ≫ H.X ◁ inv H.hopf₂.antipode ≫ H.gamma := by
        congr 1
        slice_rhs 1 2 => rw [← braiding_naturality]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, IsIso.hom_inv_id,
          tensorHom_id]
      _ = H.hopf₂.antipode ≫
          (H.hopf₁.comul ≫ (β_ H.X H.X).inv ≫ H.X ◁ inv H.hopf₂.antipode ≫ H.gamma) := by
        simp only [← Category.assoc]
        congr 3
        simpa only [← Category.assoc] using hant_comul.symm
      _ = H.hopf₂.antipode ≫ inv H.hopf₁.antipode := by rw [h]

/-- Counit compatibility `ε_H ∘ Γ_{H₁} = ε_H ⊗ ε_H` for any Hopf brace `H`. -/
@[reassoc]
theorem gamma_counit (H : HopfBrace C) :
    H.gamma ≫ H.hopf₁.counit = (H.hopf₁.counit ⊗ₘ H.hopf₁.counit) ≫ (λ_ (𝟙_ C)).hom := by
  let _ : HopfObj H.X := H.hopf₁
  rw [H.gamma_def]
  simp only [Category.assoc]
  change Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ (𝒮[H.X] ⊗ₘ H.hopf₂.mul) ≫
    μ[H.X] ≫ ε[H.X] = (ε[H.X] ⊗ₘ ε[H.X]) ≫ (λ_ (𝟙_ C)).hom
  rw [Bimon.mul_counit, tensorHom_comp_tensorHom_assoc, HopfObj.antipode_counit]
  have hμ₂ε : H.hopf₂.mul ≫ ε[H.X] = (ε[H.X] ⊗ₘ ε[H.X]) ≫ (λ_ (𝟙_ C)).hom := by
    change H.hopf₂.mul ≫ H.hopf₁.counit = (H.hopf₁.counit ⊗ₘ H.hopf₁.counit) ≫ (λ_ (𝟙_ C)).hom
    rw [← H.hopf₂_counit]
    exact @Bimon.mul_counit C _ _ _ H.X H.hopf₂.toBimonObj
  rw [hμ₂ε]
  have h1 :
      (ε[H.X] ⊗ₘ ((ε[H.X] ⊗ₘ ε[H.X]) ≫ (λ_ (𝟙_ C)).hom)) =
        (ε[H.X] ⊗ₘ (ε[H.X] ⊗ₘ ε[H.X])) ≫ (𝟙_ C) ◁ (λ_ (𝟙_ C)).hom := by
    nth_rw 1 [← Category.comp_id ε[H.X]]
    rw [← tensorHom_comp_tensorHom, id_tensorHom]
  have hεΔ : Δ[H.X] ≫ (ε[H.X] ⊗ₘ ε[H.X]) = ε[H.X] ≫ (λ_ (𝟙_ C)).inv := by
    rw [tensorHom_def, ComonObj.counit_comul_assoc, leftUnitor_inv_naturality]
  rw [h1, Category.assoc, ← associator_naturality_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, hεΔ]
  have hsplit :
      (ε[H.X] ≫ (λ_ (𝟙_ C)).inv) ⊗ₘ ε[H.X] =
        (ε[H.X] ⊗ₘ ε[H.X]) ≫ (λ_ (𝟙_ C)).inv ▷ 𝟙_ C := by
    nth_rw 2 [← Category.comp_id ε[H.X]]
    rw [← tensorHom_comp_tensorHom, tensorHom_id]
  rw [hsplit, Category.assoc]
  congr 1
  monoidal

/-- If `H.gamma` satisfies the braided cocommutativity-class condition `(i)`, then `H.gamma` is a
coalgebra morphism on `H.hopf₁.toComonObj`. -/
theorem isComonHom_gamma_of_gamma_braiding_comul (H : HopfBrace C)
    (hγ :
      H.hopf₁.comul ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ (β_ H.X H.X).hom ≫
          (α_ H.X H.X H.X).inv ≫ H.gamma ▷ H.X =
        (H.hopf₁.comul ≫ (β_ H.X H.X).hom) ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
          H.X ◁ (β_ H.X H.X).hom ≫ (α_ H.X H.X H.X).inv ≫ H.gamma ▷ H.X) :
    let _ : ComonObj H.X := H.hopf₁.toComonObj
    IsComonHom H.gamma := by
  let _ : HopfObj H.X := H.hopf₁
  refine { hom_counit := ?_, hom_comul := ?_ }
  · rw [Comon.tensorObj_counit]
    exact H.gamma_counit
  · rw [Comon.tensorObj_comul, Category.assoc]
    let G_R : H.X ⊗ H.X ⟶ (H.X ⊗ H.X) ⊗ H.X :=
      Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ (β_ H.X H.X).hom ≫ (α_ H.X H.X H.X).inv
    let G_L : H.X ⊗ H.X ⟶ (H.X ⊗ H.X) ⊗ H.X :=
      (Δ[H.X] ≫ (β_ H.X H.X).hom) ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
        H.X ◁ (β_ H.X H.X).hom ≫ (α_ H.X H.X H.X).inv
    let tail : H.X ⊗ H.X ⊗ H.X ⟶ H.X := (𝒮[H.X] ⊗ₘ H.hopf₂.mul) ≫ μ[H.X]
    have hpull_tail :
        ∀ F : H.X ⊗ H.X ⟶ (H.X ⊗ H.X) ⊗ H.X,
          ((F ≫ H.gamma ▷ H.X) ⊗ₘ H.hopf₂.mul) ≫
              (α_ H.X H.X H.X).hom ≫ H.X ◁ (𝒮[H.X] ▷ H.X ≫ μ[H.X]) =
            F ▷ (H.X ⊗ H.X) ≫ (α_ (H.X ⊗ H.X) H.X (H.X ⊗ H.X)).hom ≫
              (H.gamma ⊗ₘ tail) := by
      intro F
      have hsplit :
          ((F ≫ H.gamma ▷ H.X) ⊗ₘ H.hopf₂.mul) =
            F ▷ (H.X ⊗ H.X) ≫ ((H.gamma ⊗ₘ 𝟙 H.X) ⊗ₘ H.hopf₂.mul) := by
        rw [← tensorHom_id F, tensorHom_comp_tensorHom, Category.id_comp, tensorHom_id]
      rw [hsplit, Category.assoc, associator_naturality_assoc]
      congr 2
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      congr 1
      dsimp only [tail]
      rw [← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
        Category.comp_id]
    have hStepR :
        (Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X ≫
            ((G_R ≫ H.gamma ▷ H.X) ⊗ₘ H.hopf₂.mul) ≫
            (α_ H.X H.X H.X).hom ≫ H.X ◁ (𝒮[H.X] ▷ H.X ≫ μ[H.X]) =
          (Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X ≫ (H.gamma ⊗ₘ H.gamma) := by
      rw [hpull_tail G_R]
      nth_rw 3 [H.gamma_def]
      change (Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X ≫ G_R ▷ (H.X ⊗ H.X) ≫
          (α_ (H.X ⊗ H.X) H.X (H.X ⊗ H.X)).hom ≫ (H.gamma ⊗ₘ tail) =
        (Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X ≫
          (H.gamma ⊗ₘ (Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ tail))
      have hsplitR :
          H.gamma ⊗ₘ (Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ tail) =
            (H.X ⊗ H.X) ◁ (Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom) ≫ (H.gamma ⊗ₘ tail) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc]
      rw [hsplitR]
      simp only [← Category.assoc]
      congr 1
      simp only [Category.assoc, G_R]
      have hnat1 :
          tensorμ H.X H.X H.X H.X ≫ (Δ[H.X] ▷ H.X) ▷ (H.X ⊗ H.X) =
            (Δ[H.X] ▷ H.X) ▷ (H.X ⊗ H.X) ≫ tensorμ (H.X ⊗ H.X) H.X H.X H.X := by
        simpa only [tensorHom_id, id_tensorHom, id_whiskerRight, Category.id_comp] using
          (tensorμ_natural Δ[H.X] (𝟙 H.X) (𝟙 H.X) (𝟙 H.X)).symm
      have hnat2 :
          tensorμ H.X H.X H.X H.X ≫ (H.X ⊗ H.X) ◁ (Δ[H.X] ▷ H.X) =
            (H.X ◁ Δ[H.X]) ▷ (H.X ⊗ H.X) ≫ tensorμ H.X (H.X ⊗ H.X) H.X H.X := by
        simpa only [tensorHom_id, id_tensorHom, id_whiskerRight, Category.id_comp] using
          (tensorμ_natural (𝟙 H.X) Δ[H.X] (𝟙 H.X) (𝟙 H.X)).symm
      simp only [comp_whiskerRight]
      slice_lhs 2 3 => rw [hnat1]
      rw [MonoidalCategory.whiskerLeft_comp]
      slice_rhs 2 3 => rw [hnat2]
      have hcoL :
          (Δ[H.X] ⊗ₘ Δ[H.X]) ≫ (Δ[H.X] ▷ H.X) ▷ (H.X ⊗ H.X) =
            ((Δ[H.X] ≫ H.X ◁ Δ[H.X] ≫ (α_ H.X H.X H.X).inv) ⊗ₘ Δ[H.X]) := by
        rw [← ComonObj.comul_assoc_flip, ← tensorHom_id, tensorHom_comp_tensorHom,
          Category.comp_id]
      have hcoR :
          (Δ[H.X] ⊗ₘ Δ[H.X]) ≫ (H.X ◁ Δ[H.X]) ▷ (H.X ⊗ H.X) =
            ((Δ[H.X] ≫ H.X ◁ Δ[H.X]) ⊗ₘ Δ[H.X]) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
      slice_lhs 1 2 => rw [hcoL]
      slice_rhs 1 2 => rw [hcoR]
      have hsplit_inv :
          ((Δ[H.X] ≫ H.X ◁ Δ[H.X] ≫ (α_ H.X H.X H.X).inv) ⊗ₘ Δ[H.X]) =
            ((Δ[H.X] ≫ H.X ◁ Δ[H.X]) ⊗ₘ Δ[H.X]) ≫ (α_ H.X H.X H.X).inv ▷ (H.X ⊗ H.X) := by
        rw [← Category.assoc Δ[H.X], ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
      rw [hsplit_inv]
      simp only [Category.assoc]
      congr 1
      simp only [tensorμ, braiding_tensor_left_hom, Category.assoc]
      monoidal
    have hStepL :
        H.gamma ≫ Δ[H.X] =
          (Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X ≫
            ((G_L ≫ H.gamma ▷ H.X) ⊗ₘ H.hopf₂.mul) ≫
            (α_ H.X H.X H.X).hom ≫ H.X ◁ (𝒮[H.X] ▷ H.X ≫ μ[H.X]) := by
      rw [hpull_tail G_L]
      nth_rw 1 [H.gamma_def]
      nth_rw 1 [H.gamma_def]
      simp only [Category.assoc]
      change Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ (𝒮[H.X] ⊗ₘ H.hopf₂.mul) ≫
          (μ[H.X] ≫ Δ[H.X]) =
        (Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X ≫ G_L ▷ (H.X ⊗ H.X) ≫
          (α_ (H.X ⊗ H.X) H.X (H.X ⊗ H.X)).hom ≫
          ((Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ tail) ⊗ₘ tail)
      rw [BimonObj.mul_comul, ← Category.assoc (𝒮[H.X] ⊗ₘ H.hopf₂.mul),
        tensorHom_comp_tensorHom, HopfObj.antipode_comul]
      have hμ₂Δ :
          H.hopf₂.mul ≫ Δ[H.X] =
            (Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X ≫ (H.hopf₂.mul ⊗ₘ H.hopf₂.mul) := by
        change H.hopf₂.mul ≫ H.hopf₁.comul =
          (H.hopf₁.comul ⊗ₘ H.hopf₁.comul) ≫ tensorμ H.X H.X H.X H.X ≫
            (H.hopf₂.mul ⊗ₘ H.hopf₂.mul)
        rw [← H.hopf₂_comul]
        exact @BimonObj.mul_comul C _ _ _ H.X H.hopf₂.toBimonObj
      rw [hμ₂Δ]
      have hnat_tail :
          ((𝒮[H.X] ⊗ₘ 𝒮[H.X]) ⊗ₘ (H.hopf₂.mul ⊗ₘ H.hopf₂.mul)) ≫
              tensorμ H.X H.X H.X H.X ≫ (μ[H.X] ⊗ₘ μ[H.X]) =
            tensorμ H.X H.X (H.X ⊗ H.X) (H.X ⊗ H.X) ≫ (tail ⊗ₘ tail) := by
        rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom]
      have hsplit_mid :
          ((Δ[H.X] ≫ (β_ H.X H.X).hom ≫ (𝒮[H.X] ⊗ₘ 𝒮[H.X])) ⊗ₘ
              ((Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X ≫
                (H.hopf₂.mul ⊗ₘ H.hopf₂.mul))) =
            ((Δ[H.X] ≫ (β_ H.X H.X).hom) ⊗ₘ
              ((Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X)) ≫
              ((𝒮[H.X] ⊗ₘ 𝒮[H.X]) ⊗ₘ (H.hopf₂.mul ⊗ₘ H.hopf₂.mul)) := by
        rw [tensorHom_comp_tensorHom]
        simp only [Category.assoc]
      rw [hsplit_mid, Category.assoc, hnat_tail]
      have hsplit_R :
          ((Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ tail) ⊗ₘ tail) =
            (Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom) ▷ (H.X ⊗ H.X ⊗ H.X) ≫ (tail ⊗ₘ tail) := by
        rw [← tensorHom_id (Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom), tensorHom_comp_tensorHom,
          Category.id_comp, Category.assoc]
      rw [hsplit_R]
      simp only [← Category.assoc]
      congr 1
      simp only [Category.assoc]
      let Δ₃ : H.X ⟶ (H.X ⊗ H.X) ⊗ (H.X ⊗ H.X) := Δ[H.X] ≫ (Δ[H.X] ⊗ₘ Δ[H.X])
      have hLHS_front :
          Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
              ((Δ[H.X] ≫ (β_ H.X H.X).hom) ⊗ₘ
                ((Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X)) =
            (Δ₃ ⊗ₘ Δ[H.X]) ≫ (α_ (H.X ⊗ H.X) (H.X ⊗ H.X) (H.X ⊗ H.X)).hom ≫
              ((β_ H.X H.X).hom ⊗ₘ tensorμ H.X H.X H.X H.X) := by
        have h1 :
            ((Δ[H.X] ≫ (β_ H.X H.X).hom) ⊗ₘ
                ((Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X)) =
              (Δ[H.X] ⊗ₘ (Δ[H.X] ⊗ₘ Δ[H.X])) ≫
                ((β_ H.X H.X).hom ⊗ₘ tensorμ H.X H.X H.X H.X) := by
          rw [tensorHom_comp_tensorHom]
        rw [h1, ← associator_naturality_assoc, ← tensorHom_id Δ[H.X],
          tensorHom_comp_tensorHom_assoc, Category.id_comp]
      slice_lhs 1 3 => rw [hLHS_front]
      dsimp only [G_L]
      simp only [comp_whiskerRight, Category.assoc]
      have hpush_Δ :
          (α_ (H.X ⊗ H.X) H.X (H.X ⊗ H.X)).hom ≫
              (Δ[H.X] ▷ H.X) ▷ (H.X ⊗ H.X ⊗ H.X) =
            ((Δ[H.X] ▷ H.X) ▷ H.X) ▷ (H.X ⊗ H.X) ≫
              (α_ ((H.X ⊗ H.X) ⊗ H.X) H.X (H.X ⊗ H.X)).hom :=
        (associator_naturality_left (Δ[H.X] ▷ H.X) H.X (H.X ⊗ H.X)).symm
      slice_rhs 8 9 => rw [hpush_Δ]
      have hpull_Δ_mid :
          (α_ H.X H.X H.X).hom ▷ (H.X ⊗ H.X) ≫
              (H.X ◁ (β_ H.X H.X).hom) ▷ (H.X ⊗ H.X) ≫
              (α_ H.X H.X H.X).inv ▷ (H.X ⊗ H.X) ≫
              ((Δ[H.X] ▷ H.X) ▷ H.X) ▷ (H.X ⊗ H.X) =
            ((Δ[H.X] ▷ H.X) ▷ H.X) ▷ (H.X ⊗ H.X) ≫
              (α_ (H.X ⊗ H.X) H.X H.X).hom ▷ (H.X ⊗ H.X) ≫
              ((H.X ⊗ H.X) ◁ (β_ H.X H.X).hom) ▷ (H.X ⊗ H.X) ≫
              (α_ (H.X ⊗ H.X) H.X H.X).inv ▷ (H.X ⊗ H.X) := by
        simp only [← comp_whiskerRight]
        congr 1
        rw [← associator_inv_naturality_left, whisker_exchange_assoc,
          ← associator_naturality_left_assoc]
      slice_rhs 5 8 => rw [hpull_Δ_mid]
      have hnat_all :
          tensorμ H.X H.X H.X H.X ≫
              ((Δ[H.X] ≫ (β_ H.X H.X).hom ≫ Δ[H.X] ▷ H.X) ▷ H.X) ▷ (H.X ⊗ H.X) =
            ((Δ[H.X] ≫ (β_ H.X H.X).hom ≫ Δ[H.X] ▷ H.X) ▷ H.X) ▷ (H.X ⊗ H.X) ≫
              tensorμ ((H.X ⊗ H.X) ⊗ H.X) H.X H.X H.X := by
        simpa only [tensorHom_id, id_tensorHom, id_whiskerRight, Category.id_comp] using
          (tensorμ_natural (Δ[H.X] ≫ (β_ H.X H.X).hom ≫ Δ[H.X] ▷ H.X)
            (𝟙 H.X) (𝟙 H.X) (𝟙 H.X)).symm
      slice_rhs 3 5 => simp only [← comp_whiskerRight]
      simp only [Category.assoc]
      conv_rhs => rw [← Category.assoc (tensorμ H.X H.X H.X H.X), hnat_all]
      have hΔ₃_eq :
          Δ[H.X] ≫ (Δ[H.X] ≫ (β_ H.X H.X).hom ≫ Δ[H.X] ▷ H.X) ▷ H.X =
            Δ₃ ≫ (α_ (H.X ⊗ H.X) H.X H.X).inv ≫ (α_ H.X H.X H.X).hom ▷ H.X ≫
              (β_ H.X (H.X ⊗ H.X)).hom ▷ H.X := by
        have hbr : (β_ H.X H.X).hom ≫ Δ[H.X] ▷ H.X = H.X ◁ Δ[H.X] ≫ (β_ H.X (H.X ⊗ H.X)).hom :=
          (braiding_naturality_right H.X Δ[H.X]).symm
        rw [hbr, ← Category.assoc Δ[H.X] (H.X ◁ Δ[H.X]), comp_whiskerRight]
        simp only [← Category.assoc]
        congr 1
        simp only [Category.assoc, Δ₃]
        rw [tensorHom_def']
        simp only [Category.assoc]
        slice_rhs 1 2 => rw [ComonObj.comul_assoc]
        slice_rhs 3 4 => rw [← associator_naturality_left]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← comp_whiskerRight_assoc, ← comp_whiskerRight]
        simp only [Category.assoc, ComonObj.comul_assoc]
      have hRHS_front :
          (Δ[H.X] ⊗ₘ Δ[H.X]) ≫
              ((Δ[H.X] ≫ (β_ H.X H.X).hom ≫ Δ[H.X] ▷ H.X) ▷ H.X) ▷ (H.X ⊗ H.X) =
            (Δ₃ ⊗ₘ Δ[H.X]) ≫
              (((α_ (H.X ⊗ H.X) H.X H.X).inv ≫ (α_ H.X H.X H.X).hom ▷ H.X ≫
                (β_ H.X (H.X ⊗ H.X)).hom ▷ H.X) ▷ (H.X ⊗ H.X)) := by
        calc
          (Δ[H.X] ⊗ₘ Δ[H.X]) ≫
              ((Δ[H.X] ≫ (β_ H.X H.X).hom ≫ Δ[H.X] ▷ H.X) ▷ H.X) ▷ (H.X ⊗ H.X) =
            (Δ[H.X] ≫ (Δ[H.X] ≫ (β_ H.X H.X).hom ≫ Δ[H.X] ▷ H.X) ▷ H.X) ⊗ₘ Δ[H.X] := by
            rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
          _ = (Δ₃ ≫ (α_ (H.X ⊗ H.X) H.X H.X).inv ≫ (α_ H.X H.X H.X).hom ▷ H.X ≫
                (β_ H.X (H.X ⊗ H.X)).hom ▷ H.X) ⊗ₘ Δ[H.X] := by
            rw [hΔ₃_eq]
          _ = (Δ₃ ⊗ₘ Δ[H.X]) ≫
                (((α_ (H.X ⊗ H.X) H.X H.X).inv ≫ (α_ H.X H.X H.X).hom ▷ H.X ≫
                  (β_ H.X (H.X ⊗ H.X)).hom ▷ H.X) ▷ (H.X ⊗ H.X)) := by
            simpa only [tensorHom_id, Category.comp_id] using
              (tensorHom_comp_tensorHom Δ₃ Δ[H.X]
                ((α_ (H.X ⊗ H.X) H.X H.X).inv ≫ (α_ H.X H.X H.X).hom ▷ H.X ≫
                  (β_ H.X (H.X ⊗ H.X)).hom ▷ H.X) (𝟙 (H.X ⊗ H.X))).symm
      simp only [Category.assoc]
      conv_rhs => rw [← Category.assoc (Δ[H.X] ⊗ₘ Δ[H.X]), hRHS_front]
      simp only [Category.assoc, comp_whiskerRight]
      congr 1
      let b : H.X ⊗ H.X ⟶ H.X ⊗ H.X := (β_ H.X H.X).hom
      let M := (H.X ⊗ H.X ⊗ H.X) ⊗ (H.X ⊗ H.X) ⊗ H.X
      let step1 : ((H.X ⊗ H.X) ⊗ H.X ⊗ H.X) ⊗ H.X ⊗ H.X ⟶ M :=
        (b ▷ (H.X ⊗ H.X)) ▷ (H.X ⊗ H.X) ≫
          ((α_ (H.X ⊗ H.X) H.X H.X).inv ≫ (α_ H.X H.X H.X).hom ▷ H.X) ▷ (H.X ⊗ H.X) ≫
          (α_ (H.X ⊗ H.X ⊗ H.X) H.X (H.X ⊗ H.X)).hom ≫
          (H.X ⊗ H.X ⊗ H.X) ◁ (α_ H.X H.X H.X).inv
      let m1 : M ⟶ M := (H.X ⊗ H.X ⊗ H.X) ◁ (b ▷ H.X)
      let m2 : M ⟶ M := (H.X ◁ b) ▷ ((H.X ⊗ H.X) ⊗ H.X)
      let step3 : M ⟶ (H.X ⊗ H.X ⊗ H.X) ⊗ H.X ⊗ H.X ⊗ H.X :=
        (α_ H.X H.X H.X).inv ▷ ((H.X ⊗ H.X) ⊗ H.X) ≫
          (α_ (H.X ⊗ H.X) H.X ((H.X ⊗ H.X) ⊗ H.X)).hom ≫
          (H.X ⊗ H.X) ◁ (α_ H.X (H.X ⊗ H.X) H.X).inv ≫
          (H.X ⊗ H.X) ◁ (α_ H.X H.X H.X).inv ▷ H.X ≫
          (H.X ⊗ H.X) ◁ (b ▷ H.X) ▷ H.X ≫
          (H.X ⊗ H.X) ◁ (α_ H.X H.X H.X).hom ▷ H.X ≫
          (H.X ⊗ H.X) ◁ (α_ H.X (H.X ⊗ H.X) H.X).hom ≫
          (α_ (H.X ⊗ H.X) H.X ((H.X ⊗ H.X) ⊗ H.X)).inv ≫
          (α_ H.X H.X H.X).hom ▷ ((H.X ⊗ H.X) ⊗ H.X) ≫
          (H.X ⊗ H.X ⊗ H.X) ◁ (α_ H.X H.X H.X).hom
      have hcomm : m1 ≫ m2 = m2 ≫ m1 :=
        whisker_exchange (H.X ◁ b) (b ▷ H.X)
      have hL :
          (α_ (H.X ⊗ H.X) (H.X ⊗ H.X) (H.X ⊗ H.X)).hom ≫
              (b ⊗ₘ tensorμ H.X H.X H.X H.X) ≫
              tensorμ H.X H.X (H.X ⊗ H.X) (H.X ⊗ H.X) =
            step1 ≫ m1 ≫ m2 ≫ step3 := by
        simp only [step1, m1, m2, step3, b, tensorμ, tensorHom_def, braiding_tensor_right_hom,
          Category.assoc]
        monoidal
      have hR :
          step1 ≫ m2 ≫ m1 ≫ step3 =
            (α_ (H.X ⊗ H.X) H.X H.X).inv ▷ (H.X ⊗ H.X) ≫
              (α_ H.X H.X H.X).hom ▷ H.X ▷ (H.X ⊗ H.X) ≫
              (β_ H.X (H.X ⊗ H.X)).hom ▷ H.X ▷ (H.X ⊗ H.X) ≫
              tensorμ ((H.X ⊗ H.X) ⊗ H.X) H.X H.X H.X ≫
              (α_ (H.X ⊗ H.X) H.X H.X).hom ▷ (H.X ⊗ H.X) ≫
              ((H.X ⊗ H.X) ◁ b) ▷ (H.X ⊗ H.X) ≫
              (α_ (H.X ⊗ H.X) H.X H.X).inv ▷ (H.X ⊗ H.X) ≫
              (α_ ((H.X ⊗ H.X) ⊗ H.X) H.X (H.X ⊗ H.X)).hom ≫
              (α_ H.X H.X H.X).hom ▷ (H.X ⊗ H.X ⊗ H.X) := by
        simp only [step1, m1, m2, step3, b, tensorμ, braiding_tensor_right_hom,
          Category.assoc]
        monoidal
      calc
        _ = step1 ≫ (m1 ≫ m2) ≫ step3 := by simpa only [Category.assoc] using hL
        _ = step1 ≫ (m2 ≫ m1) ≫ step3 := by rw [hcomm]
        _ = _ := by simpa only [Category.assoc] using hR
    rw [hStepL]
    have hγ' : G_R ≫ H.gamma ▷ H.X = G_L ≫ H.gamma ▷ H.X := by
      simpa only [G_R, G_L, Category.assoc] using hγ
    rw [← hγ']
    exact hStepR

/-- If a Hopf brace `H` is cocommutative, then `H.gamma` is a coalgebra morphism on
`H.hopf₁.toComonObj`. -/
theorem isComonHom_gamma_of_isCocommutative (H : HopfBrace C) (hcoc : H.isCocommutative) :
    let _ : ComonObj H.X := H.hopf₁.toComonObj
    IsComonHom H.gamma := by
  let _ : ComonObj H.X := H.hopf₁.toComonObj
  let _ : IsCommComonObj H.X := H.isCocommutative_iff.mp hcoc
  apply H.isComonHom_gamma_of_gamma_braiding_comul
  have hcomm : H.hopf₁.comul ≫ (β_ H.X H.X).hom = H.hopf₁.comul :=
    IsCommComonObj.comul_comm H.X
  rw [hcomm]

/-- If a Hopf brace `H` is cocommutative, then its second Hopf algebra structure `H.hopf₂` is also
cocommutative. -/
theorem isCommComonObj_hopf₂_of_isCocommutative (H : HopfBrace C) (hcoc : H.isCocommutative) :
    @IsCommComonObj C _ _ _ H.X H.hopf₂.toComonObj :=
  H.toComonObj_eq ▸ H.isCocommutative_iff.mp hcoc

/-- Every cocommutative Hopf brace in `C` is automatically an `s`-Hopf brace. -/
theorem isSHopfBrace_of_isCocommutative (H : HopfBrace C) (hcoc : H.isCocommutative) :
    H.isSHopfBrace := by
  rw [H.isSHopfBrace_iff]
  have hcoc₁ : @IsCommComonObj C _ _ _ H.X H.hopf₁.toComonObj :=
    H.isCocommutative_iff.mp hcoc
  have hcoc₂ : @IsCommComonObj C _ _ _ H.X H.hopf₂.toComonObj :=
    H.isCommComonObj_hopf₂_of_isCocommutative hcoc
  have hS₁ : H.hopf₁.antipode ≫ H.hopf₁.antipode = 𝟙 H.X :=
    @HopfObj.antipode_antipode_of_isCommComonObj C _ _ _ H.X H.hopf₁ hcoc₁
  have hS₂ : H.hopf₂.antipode ≫ H.hopf₂.antipode = 𝟙 H.X :=
    @HopfObj.antipode_antipode_of_isCommComonObj C _ _ _ H.X H.hopf₂ hcoc₂
  let hIso₁ : IsIso H.hopf₁.antipode := ⟨⟨H.hopf₁.antipode, hS₁, hS₁⟩⟩
  let hIso₂ : IsIso H.hopf₂.antipode := ⟨⟨H.hopf₂.antipode, hS₂, hS₂⟩⟩
  have hComonS₂ :
      H.hopf₂.antipode ≫ H.hopf₁.comul =
        H.hopf₁.comul ≫ (H.hopf₂.antipode ⊗ₘ H.hopf₂.antipode) := by
    rw [← H.hopf₂_comul]
    exact (@isComonHom_antipode_of_isCommComonObj C _ _ _ H.X H.hopf₂ hcoc₂).hom_comul
  refine
    { gamma_braiding_comul := ?_
      isIso_antipode₁ := hIso₁
      isIso_antipode₂ := hIso₂
      mul₁_gamma_antipode₂_comul := ?_
      comul_whiskerRight_antipode₂_gamma := ?_ }
  · have hcomm : H.hopf₁.comul ≫ (β_ H.X H.X).hom = H.hopf₁.comul :=
      @IsCommComonObj.comul_comm C _ _ _ H.X H.hopf₁.toComonObj hcoc₁
    rw [hcomm]
  · rw [hComonS₂]
  · have hinv₁ : @inv C _ H.X H.X H.hopf₁.antipode hIso₁ = H.hopf₁.antipode :=
      @IsIso.inv_eq_of_hom_inv_id C _ H.X H.X H.hopf₁.antipode hIso₁ H.hopf₁.antipode hS₁
    rw [hinv₁, H.gamma_def, ← comp_whiskerRight_assoc, hComonS₂, comp_whiskerRight_assoc]
    slice_lhs 1 2 => rw [ComonObj.comul_assoc_flip]
    have hmid :
        (α_ H.X H.X H.X).inv ≫ (H.hopf₂.antipode ⊗ₘ H.hopf₂.antipode) ▷ H.X ≫
            (α_ H.X H.X H.X).hom ≫ (H.hopf₁.antipode ⊗ₘ H.hopf₂.mul) =
          (H.hopf₂.antipode ≫ H.hopf₁.antipode) ⊗ₘ (H.hopf₂.antipode ▷ H.X ≫ H.hopf₂.mul) := by
      rw [← tensorHom_id (H.hopf₂.antipode ⊗ₘ H.hopf₂.antipode),
        ← associator_inv_naturality_assoc, Iso.inv_hom_id_assoc, tensorHom_id,
        tensorHom_comp_tensorHom]
    slice_lhs 3 6 => rw [hmid]
    have hleft :
        H.X ◁ H.hopf₁.comul ≫
            ((H.hopf₂.antipode ≫ H.hopf₁.antipode) ⊗ₘ
              (H.hopf₂.antipode ▷ H.X ≫ H.hopf₂.mul)) =
          (H.hopf₂.antipode ≫ H.hopf₁.antipode) ⊗ₘ
            (H.hopf₂.comul ≫ H.hopf₂.antipode ▷ H.X ≫ H.hopf₂.mul) := by
      rw [H.hopf₂_comul, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    slice_lhs 2 3 => rw [hleft]
    rw [@HopfObj.antipode_left C _ _ _ H.X H.hopf₂, H.hopf₂_counit, H.hopf₂_one,
      tensorHom_def_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      @MonObj.mul_one C _ _ H.X H.hopf₁.toMonObj, ← whisker_exchange_assoc,
      @ComonObj.comul_counit_assoc C _ _ H.X H.hopf₁.toComonObj,
      rightUnitor_naturality, Iso.inv_hom_id_assoc]

end SHopfBraces

end HopfBrace

/-- Full subcategory inclusion functor `\sf{cocHBr} ⥤ \texttt{s}\sf{HBr}` sending every
cocommutative Hopf brace to itself viewed as an `s`-Hopf brace. -/
def cocHopfBraceToSHopfBrace (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : CocHopfBrace C ⥤ SHopfBrace C :=
  ObjectProperty.ιOfLE fun H hcoc =>
    (HopfBrace.isSHopfBraceObjProp_apply H).mpr
      (H.isSHopfBrace_of_isCocommutative ((HopfBrace.isCocommutativeProp_apply H).mp hcoc))

/-- Object action of `cocHopfBraceToSHopfBrace C`. -/
@[simp]
theorem cocHopfBraceToSHopfBrace_obj {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] (H : CocHopfBrace C) :
    ((cocHopfBraceToSHopfBrace C).obj H).obj = H.obj := by
  rfl

/-- Morphism action of `cocHopfBraceToSHopfBrace C`. -/
@[simp]
theorem cocHopfBraceToSHopfBrace_map {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] {H B : CocHopfBrace C} (f : H ⟶ B) :
    ((cocHopfBraceToSHopfBrace C).map f).hom =
      eqToHom (cocHopfBraceToSHopfBrace_obj H) ≫ f.hom ≫
        eqToHom (cocHopfBraceToSHopfBrace_obj B).symm := by
  change f.hom = eqToHom rfl ≫ f.hom ≫ eqToHom rfl
  simp

/-- Composing `cocHopfBraceToSHopfBrace C` with the forgetful inclusion `SHopfBrace C ⥤ HopfBrace C`
recovers the canonical inclusion `CocHopfBrace C ⥤ HopfBrace C`. -/
@[simp]
theorem cocHopfBraceToSHopfBrace_comp_ι (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] :
    cocHopfBraceToSHopfBrace C ⋙ (HopfBrace.isSHopfBraceObjProp C).ι =
      (HopfBrace.isCocommutativeProp C).ι := by
  rfl

end Papers.arxiv_2311_05235
