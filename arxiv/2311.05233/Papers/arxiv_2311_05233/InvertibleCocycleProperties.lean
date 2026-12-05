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
import PaperLib.CategoryTheory.Monoidal.Convolution

/-!
# Properties and Alternative Characterization of Invertible 1-Cocycles

Formalizes the remaining Section 2 properties of invertible 1-cocycles in `arXiv:2311.05233`:
- the antipode action identity for `φ_H ∘ (A ⊗ (λ_H ∘ π))`;
- the alternative action `φ'_H` (`cocycleSmulAlt`) and its relation `φ'_H = Γ'_{H₁} ∘ (π ⊗ H)`;
- the `(H, φ'_H)` left `A`-module algebra structure and alternative cocycle equation `mu-pi-barphi`;
- the characterization Theorem `phi-bar-phi` and inverse recovery `cocycleSmulRecover`;
- coalgebra morphism properties of `φ_H` and `φ'_H` in the cocommutative case (`ic-c`, `ic-c1`),
  together with the trivial invertible 1-cocycle remarks (`hopfToIC_isComonHom_smul`,
  `hopfToIC_smulAlt`).

## Main declarations
- `InvertibleCocycle.smul_comp_antipode_comp_pi`: antipode action compatibility.
- `cocycleSmulAlt`, `InvertibleCocycle.gamma'H`, `InvertibleCocycle.smulAlt`,
  `InvertibleCocycle.toHopfBrace_gamma'_comp_pi`: alternative action and `gamphi1`.
- `InvertibleCocycle.smulAltModObj`, `InvertibleCocycle.isModuleAlgebra_smulAlt`,
  `InvertibleCocycle.cocycle_eq_smulAlt`: module-algebra structure and `mu-pi-barphi`.
- `cocycle_iff_smulAlt_isModuleAlgebra`: characterization Theorem `phi-bar-phi`.
- `cocycleSmulRecover`, `cocycleSmulRecover_cocycleSmulAlt`, `cocycleSmulAlt_cocycleSmulRecover`,
  `InvertibleCocycle.smul_eq_recover`, `cocycle_of_smulAlt_isModuleAlgebra`: recovery of `φ_H`
  from `φ'_H` and converse characterization.
- `InvertibleCocycle.isComonHom_smul`, `InvertibleCocycle.isComonHom_smulAlt`,
  `hopfToIC_isComonHom_smul`, `hopfToIC_smulAlt`: coalgebra-morphism and trivial-cocycle lemmas.

## Source correspondence
- `main.tex` Section 2, lines 468–573 (`phi-bar-phi`, `gamphi1`,
  `mu-pi-barphi`, `ic-c`, `ic-c1`).

## Formalization Notes
None.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2311_05233

open CategoryTheory MonoidalCategory BraidedCategory
open scoped MonObj ComonObj HopfObj

section Helpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

private lemma isModuleAlgebra_comap {A H B : C} [BimonObj A] [BimonObj H] [MonObj B]
    (f : A ⟶ H) [IsBimonHom f] [modH : ModObj H B] (hAlg : IsModuleAlgebra H B) :
    let := Mod.scalarRestriction f B
    IsModuleAlgebra A B :=
  let := Mod.scalarRestriction f B
  { smul_one := by
      change (A ◁ η[B]) ≫ (f ▷ B ≫ γ[H, B]) = (ρ_ A).hom ≫ ε[A] ≫ η[B]
      rw [← Category.assoc, whisker_exchange, Category.assoc, hAlg.smul_one,
        ← Category.assoc _ (ρ_ H).hom, rightUnitor_naturality, Category.assoc,
        IsComonHom.hom_counit_assoc]
    smul_mul := by
      change (A ◁ μ[B]) ≫ (f ▷ B ≫ γ[H, B]) =
        Δ[A] ▷ (B ⊗ B) ≫ tensorμ A A B B ≫
          ((f ▷ B ≫ γ[H, B]) ⊗ₘ (f ▷ B ≫ γ[H, B])) ≫ μ[B]
      rw [← Category.assoc, whisker_exchange, Category.assoc, hAlg.smul_mul,
        ← comp_whiskerRight_assoc, IsComonHom.hom_comul, comp_whiskerRight_assoc,
        tensorμ_natural_left_assoc, ← tensorHom_comp_tensorHom_assoc] }

private def braidStep (X Y H : C) : (X ⊗ Y) ⊗ H ⟶ (X ⊗ H) ⊗ Y :=
  (α_ X Y H).hom ≫ (X ◁ (β_ Y H).hom) ≫ (α_ X H Y).inv

private lemma braidStep_natural_left {X X' Y H : C} (f : X ⟶ X') :
    ((f ▷ Y) ▷ H) ≫ braidStep X' Y H = braidStep X Y H ≫ ((f ▷ H) ▷ Y) := by
  dsimp only [braidStep]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  simp only [Category.assoc, associator_inv_naturality_left]

private lemma braidStep_natural_middle {X Y Y' H : C} (g : Y ⟶ Y') :
    ((X ◁ g) ▷ H) ≫ braidStep X Y' H = braidStep X Y H ≫ ((X ⊗ H) ◁ g) := by
  dsimp only [braidStep]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    BraidedCategory.braiding_naturality_left, whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right]
  simp only [Category.assoc]

private lemma braidStep_tensor_middle (X Y Z H : C) :
    ((α_ X Y Z).inv ▷ H) ≫ braidStep (X ⊗ Y) Z H ≫ (braidStep X Y H ▷ Z) ≫
        (α_ (X ⊗ H) Y Z).hom =
      braidStep X (Y ⊗ Z) H := by
  have h1 : ((X ⊗ Y) ◁ (β_ Z H).hom) =
      (α_ X Y (Z ⊗ H)).hom ≫ (X ◁ (Y ◁ (β_ Z H).hom)) ≫ (α_ X Y (H ⊗ Z)).inv := by
    rw [← associator_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
  have h2 : ((X ◁ (β_ Y H).hom) ▷ Z) =
      (α_ X (Y ⊗ H) Z).hom ≫ (X ◁ ((β_ Y H).hom ▷ Z)) ≫ (α_ X (H ⊗ Y) Z).inv := by
    rw [← associator_naturality_middle_assoc, Iso.hom_inv_id, Category.comp_id]
  have hL : ((α_ X Y Z).inv ▷ H) ≫ (α_ (X ⊗ Y) Z H).hom ≫ (α_ X Y (Z ⊗ H)).hom =
      (α_ X (Y ⊗ Z) H).hom ≫ (X ◁ (α_ Y Z H).hom) := by monoidal
  have hM : (α_ X Y (H ⊗ Z)).inv ≫ (α_ (X ⊗ Y) H Z).inv ≫ ((α_ X Y H).hom ▷ Z) ≫
      (α_ X (Y ⊗ H) Z).hom = X ◁ (α_ Y H Z).inv := by monoidal
  have hR : (α_ X (H ⊗ Y) Z).inv ≫ ((α_ X H Y).inv ▷ Z) ≫ (α_ (X ⊗ H) Y Z).hom =
      (X ◁ (α_ H Y Z).hom) ≫ (α_ X H (Y ⊗ Z)).inv := by monoidal
  dsimp only [braidStep]
  simp only [comp_whiskerRight, Category.assoc, h1, h2]
  rw [reassoc_of% hL]
  slice_lhs 4 7 => rw [hM]
  slice_lhs 6 8 => rw [hR]
  rw [braiding_tensor_left_hom]
  simp only [whiskerLeft_comp, Category.assoc]

private lemma braidStep_left_assoc (X Y Z H : C) :
    ((α_ X Y Z).hom ▷ H) ≫ (α_ X (Y ⊗ Z) H).hom ≫ (X ◁ braidStep Y Z H) ≫
        (α_ X (Y ⊗ H) Z).inv =
      braidStep (X ⊗ Y) Z H ≫ ((α_ X Y H).hom ▷ Z) := by
  have h1 : (α_ X Y (Z ⊗ H)).hom ≫ (X ◁ (Y ◁ (β_ Z H).hom)) =
      ((X ⊗ Y) ◁ (β_ Z H).hom) ≫ (α_ X Y (H ⊗ Z)).hom :=
    (associator_naturality_right X Y (β_ Z H).hom).symm
  have hL : ((α_ X Y Z).hom ▷ H) ≫ (α_ X (Y ⊗ Z) H).hom ≫ (X ◁ (α_ Y Z H).hom) =
      (α_ (X ⊗ Y) Z H).hom ≫ (α_ X Y (Z ⊗ H)).hom := by monoidal
  have hR : (α_ X Y (H ⊗ Z)).hom ≫ (X ◁ (α_ Y H Z).inv) ≫ (α_ X (Y ⊗ H) Z).inv =
      (α_ (X ⊗ Y) H Z).inv ≫ ((α_ X Y H).hom ▷ Z) := by monoidal
  dsimp only [braidStep]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hL]
  slice_lhs 2 3 => rw [h1]
  simp only [Category.assoc]
  slice_lhs 3 5 => rw [hR]

private lemma tensor_braid_natural_left {A B H : C} (π : A ⟶ B) :
    ((π ⊗ₘ π) ▷ H) ≫ (α_ B B H).hom ≫ (B ◁ (β_ B H).hom) ≫ (α_ B H B).inv =
      (α_ A A H).hom ≫ (A ◁ (β_ A H).hom) ≫ (α_ A H A).inv ≫ ((π ▷ H) ⊗ₘ π) := by
  have h1 : ((π ⊗ₘ π) ▷ H) ≫ (α_ B B H).hom = (α_ A A H).hom ≫ (π ⊗ₘ (π ▷ H)) := by
    rw [← tensorHom_id, associator_naturality, tensorHom_id]
  have h2 : (π ⊗ₘ (π ▷ H)) ≫ (B ◁ (β_ B H).hom) = (A ◁ (β_ A H).hom) ≫ (π ⊗ₘ (H ◁ π)) := by
    rw [← id_tensorHom B, tensorHom_comp_tensorHom, Category.comp_id,
      BraidedCategory.braiding_naturality_left, ← id_tensorHom A, tensorHom_comp_tensorHom,
      Category.id_comp]
  have h3 : (π ⊗ₘ (H ◁ π)) ≫ (α_ B H B).inv = (α_ A H A).inv ≫ ((π ▷ H) ⊗ₘ π) := by
    rw [← id_tensorHom H π, ← tensorHom_id π H, associator_inv_naturality]
  rw [reassoc_of% h1, reassoc_of% h2]
  simp only [h3]

private lemma tensor_pi_comul_braid {A H : C} [ComonObj A] [ComonObj H] (π : A ⟶ H)
    [IsComonHom π] :
    (π ⊗ₘ π) ≫ Δ[H] ▷ H ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫ (α_ H H H).inv =
      (Δ[A] ⊗ₘ π) ≫ (α_ A A H).hom ≫ (A ◁ (β_ A H).hom) ≫ (α_ A H A).inv ≫
        ((π ▷ H) ⊗ₘ π) := by
  have hc : (π ⊗ₘ π) ≫ Δ[H] ▷ H = (Δ[A] ⊗ₘ π) ≫ ((π ⊗ₘ π) ▷ H) := by
    rw [← tensorHom_id Δ[H] H, tensorHom_comp_tensorHom, IsComonHom.hom_comul, Category.comp_id,
      ← tensorHom_id (π ⊗ₘ π) H, tensorHom_comp_tensorHom, Category.comp_id]
  rw [← Category.assoc (π ⊗ₘ π), hc, Category.assoc]
  slice_lhs 2 5 => rw [tensor_braid_natural_left π]

private lemma pi_whiskerRight_mul_of_cocycle {A H : C} [ComonObj A] [HopfObj H]
    (hopfA_mul : A ⊗ A ⟶ A) (φ : A ⊗ H ⟶ H) (π : A ≅ H)
    (h1c : hopfA_mul ≫ π.hom =
      (Δ[A] ⊗ₘ π.hom) ≫ (α_ A A H).hom ≫ (π.hom ⊗ₘ φ) ≫ μ[H]) :
    (π.hom ▷ H) ≫ ((π.inv ⊗ₘ π.inv) ≫ hopfA_mul ≫ π.hom) =
      Δ[A] ▷ H ≫ (α_ A A H).hom ≫ (π.hom ⊗ₘ φ) ≫ μ[H] := by
  calc
    (π.hom ▷ H) ≫ ((π.inv ⊗ₘ π.inv) ≫ hopfA_mul ≫ π.hom) =
        (𝟙 A ⊗ₘ π.inv) ≫ hopfA_mul ≫ π.hom := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Category.id_comp]
    _ = (𝟙 A ⊗ₘ π.inv) ≫ (Δ[A] ⊗ₘ π.hom) ≫ (α_ A A H).hom ≫ (π.hom ⊗ₘ φ) ≫ μ[H] := by
      rw [h1c]
    _ = Δ[A] ▷ H ≫ (α_ A A H).hom ≫ (π.hom ⊗ₘ φ) ≫ μ[H] := by
      rw [tensorHom_comp_tensorHom_assoc, Category.id_comp, Iso.inv_hom_id, tensorHom_id]

private def cocycleBraidPrefix (A H : C) [ComonObj A] : A ⊗ H ⟶ (A ⊗ (A ⊗ H)) ⊗ A :=
  Δ[A] ▷ H ≫ (α_ A A H).hom ≫ (Δ[A] ⊗ₘ (β_ A H).hom) ≫ (α_ A A (H ⊗ A)).hom ≫
    (A ◁ (α_ A H A).inv) ≫ (α_ A (A ⊗ H) A).inv

private lemma cocycleBraidPrefix_eq_braidStep (A H : C) [ComonObj A] :
    cocycleBraidPrefix A H =
      Δ[A] ▷ H ≫ braidStep A A H ≫ ((Δ[A] ▷ H) ▷ A) ≫ ((α_ A A H).hom ▷ A) := by
  dsimp only [cocycleBraidPrefix, braidStep]
  have h1 : (Δ[A] ⊗ₘ (β_ A H).hom) = (A ◁ (β_ A H).hom) ≫ (Δ[A] ▷ (H ⊗ A)) := by
    rw [tensorHom_def']
  have h2 :
      (Δ[A] ▷ (H ⊗ A)) ≫ (α_ A A (H ⊗ A)).hom ≫ (A ◁ (α_ A H A).inv) ≫
          (α_ A (A ⊗ H) A).inv =
        (α_ A H A).inv ≫ ((Δ[A] ▷ H) ▷ A) ≫ ((α_ A A H).hom ▷ A) := by
    have hm : (α_ (A ⊗ A) H A).inv ≫ ((α_ A A H).hom ▷ A) =
        (α_ A A (H ⊗ A)).hom ≫ (A ◁ (α_ A H A).inv) ≫ (α_ A (A ⊗ H) A).inv := by monoidal
    rw [← hm, ← associator_inv_naturality_left_assoc]
  rw [h1]; simp only [Category.assoc]; rw [h2]

private lemma cocycleBraidPrefix_counit_right (A H : C) [ComonObj A] :
    cocycleBraidPrefix A H ≫ ((A ⊗ (A ⊗ H)) ◁ ε[A]) =
      Δ[A] ▷ H ≫ (α_ A A H).hom ≫ (ρ_ (A ⊗ (A ⊗ H))).inv := by
  dsimp only [cocycleBraidPrefix]
  have h1 :
      (α_ A A (H ⊗ A)).hom ≫ (A ◁ (α_ A H A).inv) ≫ (α_ A (A ⊗ H) A).inv ≫
          ((A ⊗ (A ⊗ H)) ◁ ε[A]) =
        ((A ⊗ A) ◁ (H ◁ ε[A])) ≫ (α_ A A (H ⊗ 𝟙_ C)).hom ≫ (A ◁ (α_ A H (𝟙_ C)).inv) ≫
          (α_ A (A ⊗ H) (𝟙_ C)).inv := by
    rw [← associator_inv_naturality_right]
    slice_lhs 2 3 => rw [← whiskerLeft_comp, ← associator_inv_naturality_right, whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← associator_naturality_right_assoc]
  have h2 :
      (Δ[A] ⊗ₘ (β_ A H).hom) ≫ ((A ⊗ A) ◁ (H ◁ ε[A])) =
        (A ◁ (ε[A] ▷ H)) ≫ (A ◁ (λ_ H).hom) ≫ (A ◁ (ρ_ H).inv) ≫ (Δ[A] ▷ (H ⊗ 𝟙_ C)) := by
    have hb : (β_ A H).hom ≫ (H ◁ ε[A]) = (ε[A] ▷ H) ≫ (λ_ H).hom ≫ (ρ_ H).inv := by
      rw [← BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]
    rw [tensorHom_def', Category.assoc, ← whisker_exchange, ← whiskerLeft_comp_assoc, hb]
    simp only [whiskerLeft_comp, Category.assoc]
  have h3 :
      Δ[A] ▷ H ≫ (α_ A A H).hom ≫ (A ◁ (ε[A] ▷ H)) ≫ (A ◁ (λ_ H).hom) = 𝟙 (A ⊗ H) := by
    have hm : (ρ_ A).inv ▷ H ≫ (α_ A (𝟙_ C) H).hom ≫ (A ◁ (λ_ H).hom) = 𝟙 (A ⊗ H) := by monoidal
    rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ComonObj.comul_counit, hm]
  have h5 : ((A ⊗ A) ◁ (ρ_ H).inv) ≫ (α_ A A (H ⊗ 𝟙_ C)).hom ≫ (A ◁ (α_ A H (𝟙_ C)).inv) ≫
      (α_ A (A ⊗ H) (𝟙_ C)).inv = (α_ A A H).hom ≫ (ρ_ (A ⊗ (A ⊗ H))).inv := by monoidal
  simp only [Category.assoc]
  slice_lhs 4 7 => rw [h1]
  slice_lhs 3 4 => rw [h2]
  simp only [Category.assoc]
  slice_lhs 1 4 => rw [h3]
  rw [Category.id_comp]
  slice_lhs 1 2 => rw [whisker_exchange]
  simp only [Category.assoc, h5]

private lemma braidStep_right_comul (A H : C) [ComonObj A] :
    (Δ[A] ▷ H ≫ braidStep A A H) ≫ ((Δ[A] ▷ H ≫ braidStep A A H) ▷ A) ≫
        (α_ (A ⊗ H) A A).hom =
      (Δ[A] ▷ H ≫ braidStep A A H) ≫ ((A ⊗ H) ◁ Δ[A]) := by
  symm
  calc
    (Δ[A] ▷ H ≫ braidStep A A H) ≫ ((A ⊗ H) ◁ Δ[A]) =
        Δ[A] ▷ H ≫ ((A ◁ Δ[A]) ▷ H) ≫ braidStep A (A ⊗ A) H := by
      rw [Category.assoc, ← braidStep_natural_middle]
    _ = Δ[A] ▷ H ≫ ((Δ[A] ▷ A) ▷ H) ≫ ((α_ A A A).hom ▷ H) ≫ braidStep A (A ⊗ A) H := by
      rw [← comp_whiskerRight_assoc, ComonObj.comul_assoc]
      simp only [comp_whiskerRight, Category.assoc]
    _ = Δ[A] ▷ H ≫ ((Δ[A] ▷ A) ▷ H) ≫ braidStep (A ⊗ A) A H ≫
          (braidStep A A H ▷ A) ≫ (α_ (A ⊗ H) A A).hom := by
      rw [← braidStep_tensor_middle]
      simp only [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
    _ = (Δ[A] ▷ H ≫ braidStep A A H) ≫ ((Δ[A] ▷ H ≫ braidStep A A H) ▷ A) ≫
          (α_ (A ⊗ H) A A).hom := by
      rw [Category.assoc, reassoc_of% (braidStep_natural_left Δ[A]), comp_whiskerRight]
      simp only [Category.assoc]

private lemma cocycleBraidPrefix_tail_right_comul (A H : C) [ComonObj A] :
    Δ[A] ▷ H ≫ braidStep A A H ≫ (cocycleBraidPrefix A H ▷ A) =
      cocycleBraidPrefix A H ≫ ((A ⊗ (A ⊗ H)) ◁ Δ[A]) ≫ (α_ (A ⊗ (A ⊗ H)) A A).inv := by
  let f₂ : A ⊗ H ⟶ A ⊗ (A ⊗ H) := Δ[A] ▷ H ≫ (α_ A A H).hom
  have hf₂_nat : ((f₂ ▷ A) ▷ A) =
      (α_ (A ⊗ H) A A).hom ≫ (f₂ ▷ (A ⊗ A)) ≫ (α_ (A ⊗ (A ⊗ H)) A A).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, associator_naturality_left]
  calc
    Δ[A] ▷ H ≫ braidStep A A H ≫ (cocycleBraidPrefix A H ▷ A) =
        ((Δ[A] ▷ H ≫ braidStep A A H) ≫ ((Δ[A] ▷ H ≫ braidStep A A H) ▷ A) ≫
          (α_ (A ⊗ H) A A).hom) ≫ (f₂ ▷ (A ⊗ A)) ≫ (α_ (A ⊗ (A ⊗ H)) A A).inv := by
      rw [cocycleBraidPrefix_eq_braidStep]
      simp only [comp_whiskerRight, Category.assoc]
      rw [← comp_whiskerRight ((Δ[A] ▷ H) ▷ A), ← comp_whiskerRight (Δ[A] ▷ H),
        show (Δ[A] ▷ H ≫ (α_ A A H).hom) = f₂ from rfl, hf₂_nat]
    _ = (Δ[A] ▷ H ≫ braidStep A A H) ≫ (f₂ ▷ A) ≫ ((A ⊗ (A ⊗ H)) ◁ Δ[A]) ≫
          (α_ (A ⊗ (A ⊗ H)) A A).inv := by
      rw [braidStep_right_comul, Category.assoc, whisker_exchange_assoc]
    _ = cocycleBraidPrefix A H ≫ ((A ⊗ (A ⊗ H)) ◁ Δ[A]) ≫ (α_ (A ⊗ (A ⊗ H)) A A).inv := by
      rw [cocycleBraidPrefix_eq_braidStep]; simp only [f₂, comp_whiskerRight, Category.assoc]

private lemma cocycleBraidPrefix_right_comul (A H : C) [ComonObj A] :
    cocycleBraidPrefix A H ≫ ((A ◁ (Δ[A] ▷ H ≫ braidStep A A H)) ▷ A) ≫
        ((α_ A (A ⊗ H) A).inv ▷ A) ≫ (α_ (A ⊗ (A ⊗ H)) A A).hom =
      cocycleBraidPrefix A H ≫ ((A ⊗ (A ⊗ H)) ◁ Δ[A]) := by
  let f₂ : A ⊗ H ⟶ A ⊗ (A ⊗ H) := Δ[A] ▷ H ≫ (α_ A A H).hom
  have hL_inner :
      f₂ ≫ (A ◁ (Δ[A] ▷ H ≫ braidStep A A H)) ≫ (α_ A (A ⊗ H) A).inv =
        Δ[A] ▷ H ≫ ((Δ[A] ▷ A) ▷ H) ≫ braidStep (A ⊗ A) A H ≫ ((α_ A A H).hom ▷ A) := by
    have ha1 : (α_ A A H).hom ≫ (A ◁ (Δ[A] ▷ H)) =
        ((A ◁ Δ[A]) ▷ H) ≫ (α_ A (A ⊗ A) H).hom :=
      (associator_naturality_middle A Δ[A] H).symm
    dsimp only [f₂]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% ha1, ← comp_whiskerRight_assoc, ComonObj.comul_assoc]
    simp only [comp_whiskerRight, Category.assoc, braidStep_left_assoc]
  calc
    cocycleBraidPrefix A H ≫ ((A ◁ (Δ[A] ▷ H ≫ braidStep A A H)) ▷ A) ≫
          ((α_ A (A ⊗ H) A).inv ▷ A) ≫ (α_ (A ⊗ (A ⊗ H)) A A).hom =
        (Δ[A] ▷ H ≫ braidStep A A H) ≫
          ((f₂ ≫ (A ◁ (Δ[A] ▷ H ≫ braidStep A A H)) ≫ (α_ A (A ⊗ H) A).inv) ▷ A) ≫
          (α_ (A ⊗ (A ⊗ H)) A A).hom := by
      rw [cocycleBraidPrefix_eq_braidStep]; simp only [f₂, comp_whiskerRight, Category.assoc]
    _ = (Δ[A] ▷ H ≫ braidStep A A H) ≫ ((Δ[A] ▷ H) ▷ A) ≫ (((Δ[A] ▷ A) ▷ H) ▷ A) ≫
          (braidStep (A ⊗ A) A H ▷ A) ≫ (((α_ A A H).hom ▷ A) ▷ A) ≫
          (α_ (A ⊗ (A ⊗ H)) A A).hom := by
      rw [hL_inner]; simp only [comp_whiskerRight, Category.assoc]
    _ = (Δ[A] ▷ H ≫ braidStep A A H) ≫ ((Δ[A] ▷ H ≫ braidStep A A H) ▷ A) ≫
          (α_ (A ⊗ H) A A).hom ≫ (f₂ ▷ (A ⊗ A)) := by
      slice_lhs 4 5 => rw [← comp_whiskerRight, braidStep_natural_left, comp_whiskerRight]
      slice_lhs 3 4 => rw [← comp_whiskerRight]
      slice_lhs 4 5 => rw [← comp_whiskerRight, ← comp_whiskerRight]
      rw [associator_naturality_left]; simp only [f₂, comp_whiskerRight, Category.assoc]
    _ = (Δ[A] ▷ H ≫ braidStep A A H) ≫ ((A ⊗ H) ◁ Δ[A]) ≫ (f₂ ▷ (A ⊗ A)) := by
      slice_lhs 1 4 => rw [← Category.assoc (Δ[A] ▷ H), braidStep_right_comul]
      simp only [Category.assoc]
    _ = cocycleBraidPrefix A H ≫ ((A ⊗ (A ⊗ H)) ◁ Δ[A]) := by
      rw [whisker_exchange, cocycleBraidPrefix_eq_braidStep]
      simp only [f₂, comp_whiskerRight, Category.assoc]

private lemma cocycle_pair_cancel {A H : C} [ComonObj A] [HopfObj H] (π : A ⟶ H)
    [IsComonHom π] :
    (Δ[A] ≫ ((π ≫ 𝒮[H]) ⊗ₘ π) ≫ μ[H] = ε[A] ≫ η[H]) ∧
      (Δ[A] ≫ (π ⊗ₘ (π ≫ 𝒮[H])) ≫ μ[H] = ε[A] ≫ η[H]) := by
  constructor
  · calc
      Δ[A] ≫ ((π ≫ 𝒮[H]) ⊗ₘ π) ≫ μ[H] = (Δ[A] ≫ (π ⊗ₘ π)) ≫ (𝒮[H] ▷ H) ≫ μ[H] := by
        rw [Category.assoc Δ[A], ← tensorHom_id 𝒮[H] H, tensorHom_comp_tensorHom_assoc,
          Category.comp_id]
      _ = ε[A] ≫ η[H] := by
        rw [← IsComonHom.hom_comul, Category.assoc, HopfObj.antipode_left, ← Category.assoc,
          IsComonHom.hom_counit]
  · calc
      Δ[A] ≫ (π ⊗ₘ (π ≫ 𝒮[H])) ≫ μ[H] = (Δ[A] ≫ (π ⊗ₘ π)) ≫ (H ◁ 𝒮[H]) ≫ μ[H] := by
        rw [Category.assoc Δ[A], ← id_tensorHom H 𝒮[H], tensorHom_comp_tensorHom_assoc,
          Category.comp_id]
      _ = ε[A] ≫ η[H] := by
        rw [← IsComonHom.hom_comul, Category.assoc, HopfObj.antipode_right, ← Category.assoc,
          IsComonHom.hom_counit]

private def cocycleWrap {A H : C} [ComonObj A] [HopfObj H] (gL gR : A ⟶ H)
    (ψ : A ⊗ H ⟶ H) : A ⊗ H ⟶ H :=
  cocycleBraidPrefix A H ≫ ((gL ⊗ₘ ψ) ⊗ₘ gR) ≫ (μ[H] ▷ H) ≫ μ[H]

omit [BraidedCategory C] in
private lemma rightUnitor_inv_whisker_one_mul {X H : C} [MonObj H] (f : X ⟶ H) :
    (ρ_ X).inv ≫ (X ◁ η[H]) ≫ (f ▷ H) ≫ μ[H] = f := by
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, MonObj.mul_one,
    Iso.inv_hom_id, Category.comp_id]

omit [BraidedCategory C] in
private lemma five_mul_assoc_cancel_right {X₁ X₂ X₃ X₄ X₅ H : C} [MonObj H]
    (f₁ : X₁ ⟶ H) (f₂ : X₂ ⟶ H) (f₃ : X₃ ⟶ H) (f₄ : X₄ ⟶ H) (f₅ : X₅ ⟶ H) :
    ((f₁ ⊗ₘ (((f₂ ⊗ₘ f₃) ⊗ₘ f₄) ≫ (μ[H] ▷ H) ≫ μ[H])) ⊗ₘ f₅) ≫ (μ[H] ▷ H) ≫ μ[H] =
      ((α_ X₁ (X₂ ⊗ X₃) X₄).inv ▷ X₅) ≫ (α_ (X₁ ⊗ (X₂ ⊗ X₃)) X₄ X₅).hom ≫
        ((f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) ⊗ₘ (f₄ ⊗ₘ f₅)) ≫ (((H ◁ μ[H]) ≫ μ[H]) ⊗ₘ μ[H]) ≫ μ[H] := by
  have hH :
      ((H ◁ ((μ[H] ▷ H) ≫ μ[H])) ▷ H) ≫ (μ[H] ▷ H) ≫ μ[H] =
        ((α_ H (H ⊗ H) H).inv ▷ H) ≫ (α_ (H ⊗ (H ⊗ H)) H H).hom ≫
          (((H ◁ μ[H]) ≫ μ[H]) ⊗ₘ μ[H]) ≫ μ[H] := by
    have hm1 : (H ◁ μ[H]) ≫ μ[H] = (α_ H H H).inv ≫ (μ[H] ▷ H) ≫ μ[H] := by
      rw [Iso.eq_inv_comp, MonObj.mul_assoc]
    calc
      ((H ◁ ((μ[H] ▷ H) ≫ μ[H])) ▷ H) ≫ (μ[H] ▷ H) ≫ μ[H] =
          ((H ◁ (μ[H] ▷ H)) ▷ H) ≫ (((H ◁ μ[H]) ≫ μ[H]) ▷ H) ≫ μ[H] := by
        rw [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        slice_lhs 2 3 => rw [← comp_whiskerRight]
      _ = ((H ◁ (μ[H] ▷ H)) ▷ H) ≫ ((α_ H H H).inv ▷ H) ≫
            ((μ[H] ▷ H) ▷ H) ≫ (μ[H] ▷ H) ≫ μ[H] := by
        rw [hm1]; simp only [comp_whiskerRight, Category.assoc]
      _ = ((α_ H (H ⊗ H) H).inv ▷ H) ≫ ((((H ◁ μ[H]) ≫ μ[H]) ▷ H) ▷ H) ≫
            (α_ H H H).hom ≫ (H ◁ μ[H]) ≫ μ[H] := by
        rw [← comp_whiskerRight_assoc, associator_inv_naturality_middle, comp_whiskerRight_assoc]
        slice_lhs 4 5 => rw [MonObj.mul_assoc]
        slice_lhs 2 3 => rw [← comp_whiskerRight, ← comp_whiskerRight]
        simp only [Category.assoc]
      _ = ((α_ H (H ⊗ H) H).inv ▷ H) ≫ (α_ (H ⊗ (H ⊗ H)) H H).hom ≫
            (((H ◁ μ[H]) ≫ μ[H]) ⊗ₘ μ[H]) ≫ μ[H] := by
        slice_lhs 2 3 => rw [associator_naturality_left]
        simp only [Category.assoc]; rw [tensorHom_def, Category.assoc]
  have hL :
      ((f₁ ⊗ₘ (((f₂ ⊗ₘ f₃) ⊗ₘ f₄) ≫ (μ[H] ▷ H) ≫ μ[H])) ⊗ₘ f₅) =
        ((f₁ ⊗ₘ ((f₂ ⊗ₘ f₃) ⊗ₘ f₄)) ⊗ₘ f₅) ≫ ((H ◁ ((μ[H] ▷ H) ≫ μ[H])) ▷ H) := by
    symm
    rw [← tensorHom_id _ H, ← id_tensorHom H ((μ[H] ▷ H) ≫ μ[H]), tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.comp_id]
  have hR :
      ((α_ X₁ (X₂ ⊗ X₃) X₄).inv ▷ X₅) ≫ (α_ (X₁ ⊗ (X₂ ⊗ X₃)) X₄ X₅).hom ≫
          ((f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) ⊗ₘ (f₄ ⊗ₘ f₅)) =
        ((f₁ ⊗ₘ ((f₂ ⊗ₘ f₃) ⊗ₘ f₄)) ⊗ₘ f₅) ≫
          ((α_ H (H ⊗ H) H).inv ▷ H) ≫ (α_ (H ⊗ (H ⊗ H)) H H).hom := by
    have ha2 :
        ((α_ X₁ (X₂ ⊗ X₃) X₄).inv ▷ X₅) ≫ (((f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) ⊗ₘ f₄) ⊗ₘ f₅) =
          ((f₁ ⊗ₘ ((f₂ ⊗ₘ f₃) ⊗ₘ f₄)) ⊗ₘ f₅) ≫ ((α_ H (H ⊗ H) H).inv ▷ H) := by
      rw [← tensorHom_id _ X₅, tensorHom_comp_tensorHom, Category.id_comp,
        ← associator_inv_naturality, ← tensorHom_id (α_ H (H ⊗ H) H).inv H,
        tensorHom_comp_tensorHom, Category.comp_id]
    rw [← associator_naturality, reassoc_of% ha2]
  rw [hL, Category.assoc, hH]
  slice_lhs 1 3 => rw [← hR]
  simp only [Category.assoc]

private lemma cocycleWrap_cocycleWrap {A H : C} [ComonObj A] [HopfObj H]
    (gL₁ gR₁ gL₂ gR₂ : A ⟶ H) (ψ : A ⊗ H ⟶ H)
    (hL : Δ[A] ≫ (gL₁ ⊗ₘ gL₂) ≫ μ[H] = ε[A] ≫ η[H])
    (hR : Δ[A] ≫ (gR₂ ⊗ₘ gR₁) ≫ μ[H] = ε[A] ≫ η[H]) :
    cocycleWrap gL₁ gR₁ (cocycleWrap gL₂ gR₂ ψ) = ψ := by
  let p₁ : A ⊗ H ⟶ (A ⊗ H) ⊗ A := Δ[A] ▷ H ≫ braidStep A A H
  let f₂ : A ⊗ H ⟶ A ⊗ (A ⊗ H) := Δ[A] ▷ H ≫ (α_ A A H).hom
  have hsplit :
      ((gL₁ ⊗ₘ (cocycleBraidPrefix A H ≫ ((gL₂ ⊗ₘ ψ) ⊗ₘ gR₂) ≫ (μ[H] ▷ H) ≫ μ[H])) ⊗ₘ gR₁) =
        ((A ◁ p₁) ▷ A) ≫ ((A ◁ (f₂ ▷ A)) ▷ A) ≫
          ((gL₁ ⊗ₘ (((gL₂ ⊗ₘ ψ) ⊗ₘ gR₂) ≫ (μ[H] ▷ H) ≫ μ[H])) ⊗ₘ gR₁) := by
    have hpre : cocycleBraidPrefix A H = p₁ ≫ (f₂ ▷ A) := by
      rw [cocycleBraidPrefix_eq_braidStep]; simp only [p₁, f₂, comp_whiskerRight, Category.assoc]
    rw [hpre]; simp only [Category.assoc]; symm
    calc
      ((A ◁ p₁) ▷ A) ≫ ((A ◁ (f₂ ▷ A)) ▷ A) ≫
          ((gL₁ ⊗ₘ (((gL₂ ⊗ₘ ψ) ⊗ₘ gR₂) ≫ (μ[H] ▷ H) ≫ μ[H])) ⊗ₘ gR₁) =
        ((A ◁ p₁) ▷ A) ≫
          ((gL₁ ⊗ₘ ((f₂ ▷ A) ≫ (((gL₂ ⊗ₘ ψ) ⊗ₘ gR₂) ≫ (μ[H] ▷ H) ≫ μ[H]))) ⊗ₘ gR₁) := by
          congr 1
          rw [← id_tensorHom A (f₂ ▷ A), ← tensorHom_id _ A, tensorHom_comp_tensorHom,
            tensorHom_comp_tensorHom, Category.id_comp, Category.id_comp]
      _ = ((gL₁ ⊗ₘ (p₁ ≫ (f₂ ▷ A) ≫ ((gL₂ ⊗ₘ ψ) ⊗ₘ gR₂) ≫ (μ[H] ▷ H) ≫ μ[H])) ⊗ₘ gR₁) := by
          rw [← id_tensorHom A p₁, ← tensorHom_id _ A, tensorHom_comp_tensorHom,
            tensorHom_comp_tensorHom, Category.id_comp, Category.id_comp]
  have hf₂_assoc :
      ((A ◁ (f₂ ▷ A)) ▷ A) ≫ ((α_ A (A ⊗ (A ⊗ H)) A).inv ▷ A) ≫
          (α_ (A ⊗ (A ⊗ (A ⊗ H))) A A).hom =
        ((α_ A (A ⊗ H) A).inv ▷ A) ≫ (α_ (A ⊗ (A ⊗ H)) A A).hom ≫ ((A ◁ f₂) ▷ (A ⊗ A)) := by
    rw [← comp_whiskerRight_assoc, associator_inv_naturality_middle, comp_whiskerRight_assoc,
      associator_naturality_left]
  have hmid_split :
      ((gL₁ ⊗ₘ (gL₂ ⊗ₘ ψ)) ⊗ₘ (gR₂ ⊗ₘ gR₁)) ≫ (((H ◁ μ[H]) ≫ μ[H]) ⊗ₘ μ[H]) =
        ((A ⊗ (A ⊗ (A ⊗ H))) ◁ ((gR₂ ⊗ₘ gR₁) ≫ μ[H])) ≫
          (((gL₁ ⊗ₘ (gL₂ ⊗ₘ ψ)) ≫ (H ◁ μ[H]) ≫ μ[H]) ▷ H) := by
    rw [tensorHom_comp_tensorHom, ← tensorHom_id _ H, ← id_tensorHom (A ⊗ (A ⊗ (A ⊗ H))),
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  have hR_cancel :
      cocycleBraidPrefix A H ≫ ((A ⊗ (A ⊗ H)) ◁ Δ[A]) ≫ ((A ◁ f₂) ▷ (A ⊗ A)) ≫
          ((A ⊗ (A ⊗ (A ⊗ H))) ◁ ((gR₂ ⊗ₘ gR₁) ≫ μ[H])) =
        f₂ ≫ (A ◁ f₂) ≫ (ρ_ (A ⊗ (A ⊗ (A ⊗ H)))).inv ≫ ((A ⊗ (A ⊗ (A ⊗ H))) ◁ η[H]) := by
    rw [whisker_exchange_assoc (A ◁ f₂) Δ[A]]
    slice_lhs 3 4 => rw [← whiskerLeft_comp, hR]
    rw [whiskerLeft_comp _ ε[A] η[H], ← whisker_exchange_assoc,
      ← Category.assoc (cocycleBraidPrefix A H)]
    slice_lhs 1 2 => rw [cocycleBraidPrefix_counit_right]
    simp only [Category.assoc, f₂]
    rw [← rightUnitor_inv_naturality_assoc]
  have hL_assoc :
      f₂ ≫ (A ◁ f₂) ≫ (α_ A A (A ⊗ H)).inv =
        Δ[A] ▷ H ≫ (α_ A A H).hom ≫ (Δ[A] ▷ (A ⊗ H)) := by
    have ha1 : (α_ A A H).hom ≫ (A ◁ (Δ[A] ▷ H)) =
        ((A ◁ Δ[A]) ▷ H) ≫ (α_ A (A ⊗ A) H).hom :=
      (associator_naturality_middle A Δ[A] H).symm
    have hm : ((α_ A A A).hom ▷ H) ≫ (α_ A (A ⊗ A) H).hom ≫ (A ◁ (α_ A A H).hom) ≫
        (α_ A A (A ⊗ H)).inv = (α_ (A ⊗ A) A H).hom := by monoidal
    dsimp only [f₂]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% ha1, ← Category.assoc (Δ[A] ▷ H), ← comp_whiskerRight, ComonObj.comul_assoc]
    simp only [comp_whiskerRight, Category.assoc]
    slice_lhs 3 6 => rw [hm]
    rw [← associator_naturality_left]
  have hL_eval :
      ((gL₁ ⊗ₘ (gL₂ ⊗ₘ ψ)) ≫ (H ◁ μ[H]) ≫ μ[H]) =
        (α_ A A (A ⊗ H)).inv ≫ ((gL₁ ⊗ₘ gL₂) ⊗ₘ ψ) ≫ (μ[H] ▷ H) ≫ μ[H] := by
    have hm : (H ◁ μ[H]) ≫ μ[H] = (α_ H H H).inv ≫ (μ[H] ▷ H) ≫ μ[H] := by
      rw [Iso.eq_inv_comp, MonObj.mul_assoc]
    rw [hm, ← associator_inv_naturality_assoc]
  have hfin :
      (Δ[A] ▷ H ≫ (α_ A A H).hom ≫ (Δ[A] ▷ (A ⊗ H))) ≫
          ((gL₁ ⊗ₘ gL₂) ⊗ₘ ψ) ≫ (μ[H] ▷ H) ≫ μ[H] = ψ := by
    have hm : ((λ_ A).inv ▷ H) ≫ (α_ (𝟙_ C) A H).hom ≫ (λ_ (A ⊗ H)).hom = 𝟙 (A ⊗ H) := by
      monoidal
    calc
      (Δ[A] ▷ H ≫ (α_ A A H).hom ≫ (Δ[A] ▷ (A ⊗ H))) ≫
          ((gL₁ ⊗ₘ gL₂) ⊗ₘ ψ) ≫ (μ[H] ▷ H) ≫ μ[H] =
        Δ[A] ▷ H ≫ (α_ A A H).hom ≫ ((ε[A] ≫ η[H]) ⊗ₘ ψ) ≫ μ[H] := by
          simp only [Category.assoc]
          rw [← tensorHom_id _ (A ⊗ H), tensorHom_comp_tensorHom_assoc, Category.id_comp,
            ← tensorHom_id μ[H] H, tensorHom_comp_tensorHom_assoc, Category.comp_id,
            Category.assoc, hL]
      _ = Δ[A] ▷ H ≫ ((ε[A] ▷ A) ▷ H) ≫ (α_ (𝟙_ C) A H).hom ≫ (λ_ (A ⊗ H)).hom ≫ ψ := by
          rw [tensorHom_def, comp_whiskerRight_assoc]
          simp only [Category.assoc]
          rw [← whisker_exchange_assoc, MonObj.one_mul, ← leftUnitor_naturality,
            ← associator_naturality_left_assoc]
      _ = ψ := by
          rw [← comp_whiskerRight_assoc, ComonObj.counit_comul, reassoc_of% hm]
  dsimp only [cocycleWrap]
  rw [hsplit]; simp only [Category.assoc]
  rw [five_mul_assoc_cancel_right]
  rw [reassoc_of% hf₂_assoc]
  dsimp only [p₁]
  rw [reassoc_of% (cocycleBraidPrefix_right_comul A H)]
  rw [reassoc_of% hmid_split]
  rw [reassoc_of% hR_cancel]
  rw [rightUnitor_inv_whisker_one_mul _]
  rw [hL_eval, ← Category.assoc _ (α_ A A (A ⊗ H)).inv, ← Category.assoc f₂, hL_assoc]
  exact hfin

end Helpers

section AntipodeAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Antipode action compatibility for an invertible 1-cocycle:
`φ_H ∘ (A ⊗ (λ_H ∘ π))` expressed in terms of `μ_H`, `λ_H`, `φ_H`, and `π`. -/
@[reassoc]
theorem InvertibleCocycle.smul_comp_antipode_comp_pi (c : InvertibleCocycle C) :
    (c.A ◁ (c.pi.hom ≫ c.antipodeH)) ≫ c.smul =
      (c.comulA ⊗ₘ c.pi.hom) ≫ (α_ c.A c.A c.H).hom ≫ (c.A ◁ (β_ c.A c.H).hom) ≫
        (α_ c.A c.H c.A).inv ≫ ((c.comulA ▷ c.H) ▷ c.A) ≫ ((α_ c.A c.A c.H).hom ▷ c.A) ≫
        ((c.pi.hom ⊗ₘ c.smul) ⊗ₘ c.pi.hom) ≫ ((c.mulH ≫ c.antipodeH) ▷ c.H) ≫ c.mulH := by
  let := c.hopfA.toComonObj
  let := c.hopfH
  have := c.isComonHom_pi
  have hpi :
      (c.pi.hom ▷ c.H) ≫ c.hopfPi.mul =
        c.comulA ▷ c.H ≫ (α_ c.A c.A c.H).hom ≫ (c.pi.hom ⊗ₘ c.smul) ≫ c.mulH :=
    pi_whiskerRight_mul_of_cocycle c.mulA c.smul c.pi c.cocycle_eq_smul
  calc
    (c.A ◁ (c.pi.hom ≫ c.antipodeH)) ≫ c.smul =
        (c.A ◁ (c.pi.hom ≫ c.antipodeH)) ≫ (c.pi.hom ▷ c.H) ≫ c.gammaH := by
      rw [toHopfBrace_gamma_comp_pi]
    _ = (c.pi.hom ⊗ₘ c.pi.hom) ≫ (c.H ◁ c.antipodeH) ≫ c.gammaH := by
      rw [← Category.assoc, ← tensorHom_def']
      conv_rhs => rw [← id_tensorHom c.H c.antipodeH, tensorHom_comp_tensorHom_assoc,
        Category.comp_id]
    _ = (c.pi.hom ⊗ₘ c.pi.hom) ≫ c.comulH ▷ c.H ≫ (α_ c.H c.H c.H).hom ≫
          (c.H ◁ (β_ c.H c.H).hom) ≫ (α_ c.H c.H c.H).inv ≫
          ((c.hopfPi.mul ≫ c.antipodeH) ▷ c.H) ≫ c.mulH := by
      congr 1; exact c.toHopfBrace.gamma_comp_antipode₁
    _ = (c.comulA ⊗ₘ c.pi.hom) ≫ (α_ c.A c.A c.H).hom ≫ (c.A ◁ (β_ c.A c.H).hom) ≫
          (α_ c.A c.H c.A).inv ≫ ((c.pi.hom ▷ c.H) ⊗ₘ c.pi.hom) ≫
          ((c.hopfPi.mul ≫ c.antipodeH) ▷ c.H) ≫ c.mulH := by
      slice_lhs 1 5 => rw [tensor_pi_comul_braid c.pi.hom]
      simp only [Category.assoc]
    _ = (c.comulA ⊗ₘ c.pi.hom) ≫ (α_ c.A c.A c.H).hom ≫ (c.A ◁ (β_ c.A c.H).hom) ≫
          (α_ c.A c.H c.A).inv ≫ ((c.comulA ▷ c.H) ▷ c.A) ≫ ((α_ c.A c.A c.H).hom ▷ c.A) ≫
          ((c.pi.hom ⊗ₘ c.smul) ⊗ₘ c.pi.hom) ≫ ((c.mulH ≫ c.antipodeH) ▷ c.H) ≫ c.mulH := by
      have hsub :
          (((c.comulA ▷ c.H ≫ (α_ c.A c.A c.H).hom ≫ (c.pi.hom ⊗ₘ c.smul) ≫ c.mulH) ≫
              c.antipodeH) ⊗ₘ c.pi.hom) =
            ((c.comulA ▷ c.H) ▷ c.A) ≫ ((α_ c.A c.A c.H).hom ▷ c.A) ≫
              ((c.pi.hom ⊗ₘ c.smul) ⊗ₘ c.pi.hom) ≫ ((c.mulH ≫ c.antipodeH) ▷ c.H) := by
        symm
        rw [← tensorHom_id (c.comulA ▷ c.H) c.A, ← tensorHom_id (α_ c.A c.A c.H).hom c.A,
          ← tensorHom_id (c.mulH ≫ c.antipodeH) c.H, tensorHom_comp_tensorHom,
          tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.id_comp,
          Category.comp_id, Category.assoc, Category.assoc, Category.assoc]
      slice_lhs 5 6 =>
        rw [← tensorHom_id (c.hopfPi.mul ≫ c.antipodeH) c.H, tensorHom_comp_tensorHom,
          Category.comp_id, ← Category.assoc (c.pi.hom ▷ c.H), hpi, hsub]
      simp only [Category.assoc]

end AntipodeAction

section AlternativeAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Alternative left `A`-action `φ'_H` built from `π`, `φ`, and `λ_H ∘ π`. -/
def cocycleSmulAlt {A H : C} [ComonObj A] [HopfObj H] (π : A ⟶ H) (φ : A ⊗ H ⟶ H) :
    A ⊗ H ⟶ H :=
  Δ[A] ▷ H ≫ (α_ A A H).hom ≫ (Δ[A] ⊗ₘ (β_ A H).hom) ≫ (α_ A A (H ⊗ A)).hom ≫
    (A ◁ (α_ A H A).inv) ≫ (α_ A (A ⊗ H) A).inv ≫ ((π ⊗ₘ φ) ⊗ₘ (π ≫ 𝒮[H])) ≫
    (μ[H] ▷ H) ≫ μ[H]

/-- Definitional unfolding of `cocycleSmulAlt`. -/
lemma cocycleSmulAlt_def {A H : C} [ComonObj A] [HopfObj H] (π : A ⟶ H) (φ : A ⊗ H ⟶ H) :
    cocycleSmulAlt π φ =
      Δ[A] ▷ H ≫ (α_ A A H).hom ≫ (Δ[A] ⊗ₘ (β_ A H).hom) ≫ (α_ A A (H ⊗ A)).hom ≫
        (A ◁ (α_ A H A).inv) ≫ (α_ A (A ⊗ H) A).inv ≫ ((π ⊗ₘ φ) ⊗ₘ (π ≫ 𝒮[H])) ≫
        (μ[H] ▷ H) ≫ μ[H] := rfl

private lemma cocycleSmulAlt_eq_wrap {A H : C} [ComonObj A] [HopfObj H] (π : A ⟶ H)
    (φ : A ⊗ H ⟶ H) :
    cocycleSmulAlt π φ = cocycleWrap π (π ≫ 𝒮[H]) φ := by
  dsimp only [cocycleSmulAlt, cocycleWrap, cocycleBraidPrefix]
  simp only [Category.assoc]

/-- Alternative action `Γ'_{H₁}` on `c.H` associated to an invertible 1-cocycle `c`. -/
def InvertibleCocycle.gamma'H (c : InvertibleCocycle C) : c.H ⊗ c.H ⟶ c.H :=
  c.toHopfBrace.gamma'

/-- Definitional unfolding of `InvertibleCocycle.gamma'H`. -/
lemma InvertibleCocycle.gamma'H_def (c : InvertibleCocycle C) :
    c.gamma'H = c.comulH ▷ c.H ≫ (α_ c.H c.H c.H).hom ≫ (c.H ◁ (β_ c.H c.H).hom) ≫
      (α_ c.H c.H c.H).inv ≫ (c.hopfPi.mul ⊗ₘ c.antipodeH) ≫ c.mulH :=
  HopfBrace.gamma'_def c.toHopfBrace

@[simp]
lemma InvertibleCocycle.toHopfBrace_gamma' (c : InvertibleCocycle C) :
    c.toHopfBrace.gamma' = c.gamma'H := rfl

/-- Alternative left `A`-action `φ'_H : A ⊗ H ⟶ H` on an invertible 1-cocycle `c`. -/
def InvertibleCocycle.smulAlt (c : InvertibleCocycle C) : c.A ⊗ c.H ⟶ c.H :=
  let := c.hopfA.toComonObj
  let := c.hopfH
  cocycleSmulAlt c.pi.hom c.smul

/-- Definitional unfolding of `InvertibleCocycle.smulAlt`. -/
lemma InvertibleCocycle.smulAlt_def (c : InvertibleCocycle C) :
    c.smulAlt =
      c.comulA ▷ c.H ≫ (α_ c.A c.A c.H).hom ≫ (c.comulA ⊗ₘ (β_ c.A c.H).hom) ≫
        (α_ c.A c.A (c.H ⊗ c.A)).hom ≫ (c.A ◁ (α_ c.A c.H c.A).inv) ≫
        (α_ c.A (c.A ⊗ c.H) c.A).inv ≫ ((c.pi.hom ⊗ₘ c.smul) ⊗ₘ (c.pi.hom ≫ c.antipodeH)) ≫
        (c.mulH ▷ c.H) ≫ c.mulH := rfl

/-- Relation between `Γ'_{H₁}` and `φ'_H` for any invertible 1-cocycle:
`φ'_H = Γ'_{H₁} ∘ (π ⊗ H)`. -/
@[reassoc]
theorem InvertibleCocycle.toHopfBrace_gamma'_comp_pi (c : InvertibleCocycle C) :
    (c.pi.hom ▷ c.H) ≫ c.toHopfBrace.gamma' = c.smulAlt := by
  let := c.hopfA.toComonObj
  let := c.hopfH
  have := c.isComonHom_pi
  have hpi :
      (c.pi.hom ▷ c.H) ≫ c.hopfPi.mul =
        c.comulA ▷ c.H ≫ (α_ c.A c.A c.H).hom ≫ (c.pi.hom ⊗ₘ c.smul) ≫ c.mulH :=
    pi_whiskerRight_mul_of_cocycle c.mulA c.smul c.pi c.cocycle_eq_smul
  have htail :
      ((c.comulA ▷ c.H ≫ (α_ c.A c.A c.H).hom ≫ (c.pi.hom ⊗ₘ c.smul) ≫ c.mulH) ⊗ₘ
          (c.pi.hom ≫ c.antipodeH)) =
        ((c.comulA ▷ c.H) ▷ c.A) ≫ ((α_ c.A c.A c.H).hom ▷ c.A) ≫
          ((c.pi.hom ⊗ₘ c.smul) ⊗ₘ (c.pi.hom ≫ c.antipodeH)) ≫ (c.mulH ▷ c.H) := by
    simp only [← tensorHom_id _ c.A, ← tensorHom_id c.mulH c.H, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  have hs : c.smulAlt =
      cocycleBraidPrefix c.A c.H ≫ ((c.pi.hom ⊗ₘ c.smul) ⊗ₘ (c.pi.hom ≫ c.antipodeH)) ≫
        (c.mulH ▷ c.H) ≫ c.mulH :=
    cocycleSmulAlt_eq_wrap c.pi.hom c.smul
  rw [HopfBrace.gamma'_def]
  change (c.pi.hom ▷ c.H) ≫ c.comulH ▷ c.H ≫ (α_ c.H c.H c.H).hom ≫
      (c.H ◁ (β_ c.H c.H).hom) ≫ (α_ c.H c.H c.H).inv ≫
      (c.hopfPi.mul ⊗ₘ c.antipodeH) ≫ c.mulH = c.smulAlt
  rw [← comp_whiskerRight_assoc, IsComonHom.hom_comul, comp_whiskerRight_assoc]
  slice_lhs 2 5 => rw [tensor_braid_natural_left c.pi.hom]
  slice_lhs 5 6 => rw [tensorHom_comp_tensorHom, hpi, htail]
  rw [hs, cocycleBraidPrefix_eq_braidStep]
  dsimp only [braidStep]
  simp only [Category.assoc]

/-- Express `Γ'_H` in terms of `φ'_H` and `π⁻¹`: `Γ'_H = (π⁻¹ ▷ H) ≫ φ'_H`. -/
@[reassoc]
lemma InvertibleCocycle.gamma'H_eq (c : InvertibleCocycle C) :
    c.gamma'H = (c.pi.inv ▷ c.H) ≫ c.smulAlt := by
  have hg : (c.pi.hom ▷ c.H) ≫ c.gamma'H = c.smulAlt := c.toHopfBrace_gamma'_comp_pi
  rw [← hg, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

@[instance_reducible]
private def smulAltRestriction (c : InvertibleCocycle C) :
    let := c.hopfA.toMonObj
    ModObj c.A c.H :=
  let hpi_mon : @IsMonHom C _ _ c.A c.H c.hopfA.toMonObj c.hopfPi.toMonObj c.pi.hom :=
    let := c.hopfA; let := c.hopfH.toComonObj; have := c.isComonHom_pi
    hopfObjOfComonIso_isMonHom c.pi
  @Mod.scalarRestriction C _ _ C _ _ c.A c.H c.hopfA.toMonObj c.hopfPi.toMonObj
    c.pi.hom hpi_mon c.H c.toHopfBrace.gamma'ModObj

/-- Left `A`-module structure on `c.H` via the alternative action `c.smulAlt`. -/
@[instance_reducible]
def InvertibleCocycle.smulAltModObj (c : InvertibleCocycle C) :
    let := c.hopfA.toMonObj
    ModObj c.A c.H :=
  let := c.hopfA.toMonObj
  { smul := c.smulAlt
    one_smul := by
      let M := smulAltRestriction c
      have hM : @ModObj.smul C _ _ C _ _ c.A c.hopfA.toMonObj c.H M = c.smulAlt :=
        c.toHopfBrace_gamma'_comp_pi
      simpa only [selfLeftAction_actionHomLeft, selfLeftAction_actionObj,
        selfLeftAction_actionUnitIso, hM] using
        @ModObj.one_smul C _ _ C _ _ c.A c.hopfA.toMonObj c.H M
    mul_smul := by
      let M := smulAltRestriction c
      have hM : @ModObj.smul C _ _ C _ _ c.A c.hopfA.toMonObj c.H M = c.smulAlt :=
        c.toHopfBrace_gamma'_comp_pi
      simpa only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
        selfLeftAction_actionObj, selfLeftAction_actionAssocIso, hM] using
        @ModObj.mul_smul C _ _ C _ _ c.A c.hopfA.toMonObj c.H M }

/-- Action formula for `InvertibleCocycle.smulAltModObj`. -/
lemma InvertibleCocycle.smulAltModObj_smul (c : InvertibleCocycle C) :
    @ModObj.smul C _ _ C _ _ c.A c.hopfA.toMonObj c.H c.smulAltModObj = c.smulAlt := rfl

/-- For any invertible 1-cocycle `c`, `c.H` with the alternative action `c.smulAlt` is a left
`c.A`-module algebra. -/
theorem InvertibleCocycle.isModuleAlgebra_smulAlt (c : InvertibleCocycle C) :
    @IsModuleAlgebra C _ _ _ c.A c.H c.hopfA.toBimonObj c.hopfH.toMonObj c.smulAltModObj :=
  let hpi_mon : @IsMonHom C _ _ c.A c.H c.hopfA.toMonObj c.hopfPi.toMonObj c.pi.hom :=
    let := c.hopfA; let := c.hopfH.toComonObj; have := c.isComonHom_pi
    hopfObjOfComonIso_isMonHom c.pi
  let hpi_bi : @IsBimonHom C _ _ _ c.A c.H c.hopfA.toBimonObj c.hopfPi.toBimonObj c.pi.hom :=
    @IsBimonHom.mk C _ _ _ c.A c.H c.hopfA.toBimonObj c.hopfPi.toBimonObj c.pi.hom
      hpi_mon c.isComonHom_pi
  let M := smulAltRestriction c
  have hAlg : @IsModuleAlgebra C _ _ _ c.A c.H c.hopfA.toBimonObj c.hopfH.toMonObj M :=
    @isModuleAlgebra_comap C _ _ _ c.A c.H c.H c.hopfA.toBimonObj c.hopfPi.toBimonObj
      c.hopfH.toMonObj c.pi.hom hpi_bi c.toHopfBrace.gamma'ModObj
      c.toHopfBrace.isModuleAlgebra_gamma'
  have hM : @ModObj.smul C _ _ C _ _ c.A c.hopfA.toMonObj c.H M = c.smulAlt :=
    c.toHopfBrace_gamma'_comp_pi
  @IsModuleAlgebra.mk C _ _ _ c.A c.H c.hopfA.toBimonObj c.hopfH.toMonObj c.smulAltModObj
    (by
      have ho :=
        @IsModuleAlgebra.smul_one C _ _ _ c.A c.H c.hopfA.toBimonObj c.hopfH.toMonObj M hAlg
      simpa only [hM, c.smulAltModObj_smul] using ho)
    (by
      have hm :=
        @IsModuleAlgebra.smul_mul C _ _ _ c.A c.H c.hopfA.toBimonObj c.hopfH.toMonObj M hAlg
      simpa only [hM, c.smulAltModObj_smul] using hm)

/-- Alternative cocycle multiplication identity satisfied by `c.smulAlt`. -/
lemma InvertibleCocycle.cocycle_eq_smulAlt (c : InvertibleCocycle C) :
    c.mulA ≫ c.pi.hom =
      (c.comulA ⊗ₘ c.pi.hom) ≫ (α_ c.A c.A c.H).hom ≫ (c.A ◁ (β_ c.A c.H).hom) ≫
        (α_ c.A c.H c.A).inv ≫ (c.smulAlt ⊗ₘ c.pi.hom) ≫ c.mulH := by
  let := c.hopfA.toComonObj
  let := c.hopfH.toComonObj
  have := c.isComonHom_pi
  calc
    c.mulA ≫ c.pi.hom = (c.pi.hom ⊗ₘ c.pi.hom) ≫ c.hopfPi.mul := by
      rw [c.hopfPi_mul, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, id_tensorHom_id,
        Category.id_comp]
    _ = (c.pi.hom ⊗ₘ c.pi.hom) ≫ c.comulH ▷ c.H ≫ (α_ c.H c.H c.H).hom ≫
          (c.H ◁ (β_ c.H c.H).hom) ≫ (α_ c.H c.H c.H).inv ≫
          (c.gamma'H ▷ c.H) ≫ c.mulH := by
      rw [show c.hopfPi.mul = c.toHopfBrace.mul₂ from rfl, c.toHopfBrace.mul₂_eq_gamma',
        c.toHopfBrace_gamma']
      rfl
    _ = (c.comulA ⊗ₘ c.pi.hom) ≫ (α_ c.A c.A c.H).hom ≫ (c.A ◁ (β_ c.A c.H).hom) ≫
          (α_ c.A c.H c.A).inv ≫ ((c.pi.hom ▷ c.H) ⊗ₘ c.pi.hom) ≫
          (c.gamma'H ▷ c.H) ≫ c.mulH := by
      slice_lhs 1 5 => rw [tensor_pi_comul_braid c.pi.hom]
      simp only [Category.assoc]
    _ = (c.comulA ⊗ₘ c.pi.hom) ≫ (α_ c.A c.A c.H).hom ≫ (c.A ◁ (β_ c.A c.H).hom) ≫
          (α_ c.A c.H c.A).inv ≫ (c.smulAlt ⊗ₘ c.pi.hom) ≫ c.mulH := by
      have hg : (c.pi.hom ▷ c.H) ≫ c.gamma'H = c.smulAlt := c.toHopfBrace_gamma'_comp_pi
      slice_lhs 5 6 =>
        rw [← tensorHom_id c.gamma'H c.H, tensorHom_comp_tensorHom, Category.comp_id, hg]

end AlternativeAction

section CharacterizationAndRecovery

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Characterization of invertible 1-cocycles in terms of the alternative action `cocycleSmulAlt`
and the alternative cocycle multiplication equation. -/
theorem cocycle_iff_smulAlt_isModuleAlgebra {A H : C}
    (hopfA : HopfObj A) (hopfH : HopfObj H)
    (modH : let := hopfA.toMonObj; ModObj A H)
    (isModAlg :
      let := hopfA.toBimonObj
      let := hopfH.toMonObj
      let := modH
      IsModuleAlgebra A H)
    (π : A ≅ H)
    (hcom :
      let := hopfA.toComonObj
      let := hopfH.toComonObj
      IsComonHom π.hom) :
    (let := hopfA.toComonObj
     hopfA.mul ≫ π.hom =
       (Δ[A] ⊗ₘ π.hom) ≫ (α_ A A H).hom ≫ (π.hom ⊗ₘ modH.smul) ≫ hopfH.mul) ↔
      (∃ modH' : (let := hopfA.toMonObj; ModObj A H),
        modH'.smul =
          (let := hopfA.toComonObj; let := hopfH; cocycleSmulAlt π.hom modH.smul) ∧
        @IsModuleAlgebra C _ _ _ A H hopfA.toBimonObj hopfH.toMonObj modH' ∧
        (let := hopfA.toComonObj
         hopfA.mul ≫ π.hom =
           (Δ[A] ⊗ₘ π.hom) ≫ (α_ A A H).hom ≫ (A ◁ (β_ A H).hom) ≫
             (α_ A H A).inv ≫ (modH'.smul ⊗ₘ π.hom) ≫ hopfH.mul)) := by
  let := hopfA.toComonObj
  let := hopfH
  have := hcom
  constructor
  · intro h1c
    let c : InvertibleCocycle C :=
      { A := A, H := H, hopfA := hopfA, hopfH := hopfH, modH := modH, isModAlg := isModAlg,
        pi := π, isComonHom_pi := hcom, cocycle_eq := h1c }
    exact ⟨c.smulAltModObj, rfl, c.isModuleAlgebra_smulAlt, c.cocycle_eq_smulAlt⟩
  · rintro ⟨modH', hsm', _, hmu⟩
    dsimp only at hmu ⊢
    let φ : A ⊗ H ⟶ H := modH.smul
    have hsm'' : modH'.smul = cocycleSmulAlt π.hom φ := hsm'
    have hcancel := (cocycle_pair_cancel (A := A) (H := H) π.hom).1
    have hfront :
        (Δ[A] ⊗ₘ π.hom) ≫ (α_ A A H).hom ≫ (A ◁ (β_ A H).hom) ≫ (α_ A H A).inv =
          (A ◁ π.hom) ≫ (Δ[A] ▷ H ≫ braidStep A A H) := by
      rw [tensorHom_def', Category.assoc]; rfl
    have htail :
        ((cocycleSmulAlt π.hom φ) ⊗ₘ π.hom) ≫ μ[H] =
          (cocycleBraidPrefix A H ▷ A) ≫
            ((((π.hom ⊗ₘ φ) ⊗ₘ (π.hom ≫ 𝒮[H])) ≫ (μ[H] ▷ H) ≫ μ[H]) ⊗ₘ π.hom) ≫ μ[H] := by
      rw [cocycleSmulAlt_eq_wrap, cocycleWrap]
      symm
      rw [← tensorHom_id (cocycleBraidPrefix A H) A, tensorHom_comp_tensorHom_assoc,
        Category.id_comp]
    have hmul_reassoc :
        (α_ (A ⊗ (A ⊗ H)) A A).inv ≫
            ((((π.hom ⊗ₘ φ) ⊗ₘ (π.hom ≫ 𝒮[H])) ≫ (μ[H] ▷ H) ≫ μ[H]) ⊗ₘ π.hom) ≫ μ[H] =
          ((A ⊗ (A ⊗ H)) ◁ ((π.hom ≫ 𝒮[H]) ⊗ₘ π.hom)) ≫
            ((A ⊗ (A ⊗ H)) ◁ μ[H]) ≫ (((π.hom ⊗ₘ φ) ≫ μ[H]) ▷ H) ≫ μ[H] := by
      have hm_assoc : ((μ[H] ▷ H) ▷ H) ≫ (μ[H] ▷ H) ≫ μ[H] =
          (α_ (H ⊗ H) H H).hom ≫ ((H ⊗ H) ◁ μ[H]) ≫ (μ[H] ▷ H) ≫ μ[H] := by
        conv_lhs => rw [MonObj.mul_assoc]
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
      have hsplit1 :
          ((((π.hom ⊗ₘ φ) ⊗ₘ (π.hom ≫ 𝒮[H])) ≫ (μ[H] ▷ H) ≫ μ[H]) ⊗ₘ π.hom) =
            (((π.hom ⊗ₘ φ) ⊗ₘ (π.hom ≫ 𝒮[H])) ⊗ₘ π.hom) ≫ ((μ[H] ▷ H) ▷ H) ≫ (μ[H] ▷ H) := by
        symm
        rw [← tensorHom_id (μ[H] ▷ H) H, ← tensorHom_id μ[H] H,
          tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
          Category.comp_id, Category.comp_id, Category.assoc]
      have hnat1 :
          (α_ (A ⊗ (A ⊗ H)) A A).inv ≫ (((π.hom ⊗ₘ φ) ⊗ₘ (π.hom ≫ 𝒮[H])) ⊗ₘ π.hom) =
            ((π.hom ⊗ₘ φ) ⊗ₘ ((π.hom ≫ 𝒮[H]) ⊗ₘ π.hom)) ≫ (α_ (H ⊗ H) H H).inv := by
        rw [associator_inv_naturality]
      have hsplit2 :
          ((π.hom ⊗ₘ φ) ⊗ₘ ((π.hom ≫ 𝒮[H]) ⊗ₘ π.hom)) ≫ ((H ⊗ H) ◁ μ[H]) =
            ((A ⊗ (A ⊗ H)) ◁ ((π.hom ≫ 𝒮[H]) ⊗ₘ π.hom)) ≫ ((A ⊗ (A ⊗ H)) ◁ μ[H]) ≫
              ((π.hom ⊗ₘ φ) ▷ H) := by
        rw [← id_tensorHom (H ⊗ H) μ[H], tensorHom_comp_tensorHom, Category.comp_id,
          tensorHom_def' (π.hom ⊗ₘ φ), whiskerLeft_comp, Category.assoc]
      rw [hsplit1, ← Category.assoc _ _ μ[H]]
      slice_lhs 1 2 => rw [hnat1]
      simp only [Category.assoc]
      slice_lhs 3 5 => rw [hm_assoc]
      rw [Iso.inv_hom_id_assoc]
      slice_lhs 1 2 => rw [hsplit2]
      simp only [Category.assoc, ← comp_whiskerRight_assoc]
    rw [hmu, hsm'', htail]
    rw [reassoc_of% hfront]
    rw [reassoc_of% (cocycleBraidPrefix_tail_right_comul A H)]
    rw [hmul_reassoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc Δ[A],
      hcancel, whiskerLeft_comp_assoc, reassoc_of% (cocycleBraidPrefix_counit_right A H)]
    rw [rightUnitor_inv_whisker_one_mul _, ← Category.assoc (A ◁ π.hom), ← tensorHom_def']

/-- Recovery of `φ_H` from `φ'_H` using `λ_H ∘ π`, `φ'_H`, and `π`. -/
def cocycleSmulRecover {A H : C} [ComonObj A] [HopfObj H] (π : A ⟶ H) (φ' : A ⊗ H ⟶ H) :
    A ⊗ H ⟶ H :=
  Δ[A] ▷ H ≫ (α_ A A H).hom ≫ (Δ[A] ⊗ₘ (β_ A H).hom) ≫ (α_ A A (H ⊗ A)).hom ≫
    (A ◁ (α_ A H A).inv) ≫ (α_ A (A ⊗ H) A).inv ≫ (((π ≫ 𝒮[H]) ⊗ₘ φ') ⊗ₘ π) ≫
    (μ[H] ▷ H) ≫ μ[H]

/-- Definitional unfolding of `cocycleSmulRecover`. -/
lemma cocycleSmulRecover_def {A H : C} [ComonObj A] [HopfObj H] (π : A ⟶ H) (φ' : A ⊗ H ⟶ H) :
    cocycleSmulRecover π φ' =
      Δ[A] ▷ H ≫ (α_ A A H).hom ≫ (Δ[A] ⊗ₘ (β_ A H).hom) ≫ (α_ A A (H ⊗ A)).hom ≫
        (A ◁ (α_ A H A).inv) ≫ (α_ A (A ⊗ H) A).inv ≫ (((π ≫ 𝒮[H]) ⊗ₘ φ') ⊗ₘ π) ≫
        (μ[H] ▷ H) ≫ μ[H] := rfl

private lemma cocycleSmulRecover_eq_wrap {A H : C} [ComonObj A] [HopfObj H] (π : A ⟶ H)
    (φ' : A ⊗ H ⟶ H) :
    cocycleSmulRecover π φ' = cocycleWrap (π ≫ 𝒮[H]) π φ' := by
  dsimp only [cocycleSmulRecover, cocycleWrap, cocycleBraidPrefix]
  simp only [Category.assoc]

/-- Applying `cocycleSmulRecover` after `cocycleSmulAlt` recovers the original action `φ`. -/
lemma cocycleSmulRecover_cocycleSmulAlt {A H : C} [ComonObj A] [HopfObj H] (π : A ⟶ H)
    [IsComonHom π] (φ : A ⊗ H ⟶ H) :
    cocycleSmulRecover π (cocycleSmulAlt π φ) = φ := by
  have hc := (cocycle_pair_cancel (A := A) (H := H) π).1
  rw [cocycleSmulRecover_eq_wrap, cocycleSmulAlt_eq_wrap]
  exact cocycleWrap_cocycleWrap (π ≫ 𝒮[H]) π π (π ≫ 𝒮[H]) φ hc hc

/-- Applying `cocycleSmulAlt` after `cocycleSmulRecover` recovers the alternative action `φ'`. -/
lemma cocycleSmulAlt_cocycleSmulRecover {A H : C} [ComonObj A] [HopfObj H] (π : A ⟶ H)
    [IsComonHom π] (φ' : A ⊗ H ⟶ H) :
    cocycleSmulAlt π (cocycleSmulRecover π φ') = φ' := by
  have hc := (cocycle_pair_cancel (A := A) (H := H) π).2
  rw [cocycleSmulAlt_eq_wrap, cocycleSmulRecover_eq_wrap]
  exact cocycleWrap_cocycleWrap π (π ≫ 𝒮[H]) (π ≫ 𝒮[H]) π φ' hc hc

/-- For any invertible 1-cocycle `c`, `c.smul` is recovered from `c.smulAlt`. -/
lemma InvertibleCocycle.smul_eq_recover (c : InvertibleCocycle C) :
    let := c.hopfA.toComonObj
    let := c.hopfH
    cocycleSmulRecover c.pi.hom c.smulAlt = c.smul :=
  let := c.hopfA.toComonObj
  let := c.hopfH
  have := c.isComonHom_pi
  cocycleSmulRecover_cocycleSmulAlt c.pi.hom c.smul

section ConverseHelpers

private lemma tensorμ_assoc_braid (A B C₁ D E : C) :
    ((α_ A B C₁).hom ▷ (D ⊗ E)) ≫ tensorμ A (B ⊗ C₁) D E ≫
        ((A ⊗ D) ◁ (α_ B C₁ E).hom) ≫ (α_ (A ⊗ D) B (C₁ ⊗ E)).inv =
      tensorμ (A ⊗ B) C₁ D E ≫
        (((α_ A B D).hom ≫ (A ◁ (β_ B D).hom) ≫ (α_ A D B).inv) ▷ (C₁ ⊗ E)) := by
  have hm1 :
      (A ◁ ((B ◁ (β_ C₁ D).hom) ▷ E)) =
        (A ◁ (α_ B (C₁ ⊗ D) E).hom) ≫ (α_ A B ((C₁ ⊗ D) ⊗ E)).inv ≫
          ((A ⊗ B) ◁ ((β_ C₁ D).hom ▷ E)) ≫ (α_ A B ((D ⊗ C₁) ⊗ E)).hom ≫
          (A ◁ (α_ B (D ⊗ C₁) E).inv) := by
    have h1 : (B ◁ (β_ C₁ D).hom) ▷ E =
        (α_ B (C₁ ⊗ D) E).hom ≫ (B ◁ ((β_ C₁ D).hom ▷ E)) ≫ (α_ B (D ⊗ C₁) E).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, associator_naturality_middle]
    have h2 : A ◁ (B ◁ ((β_ C₁ D).hom ▷ E)) =
        (α_ A B ((C₁ ⊗ D) ⊗ E)).inv ≫ ((A ⊗ B) ◁ ((β_ C₁ D).hom ▷ E)) ≫
          (α_ A B ((D ⊗ C₁) ⊗ E)).hom := by
      rw [Iso.eq_inv_comp, associator_naturality_right]
    rw [h1]; simp only [whiskerLeft_comp, Category.assoc, h2]
  have hm2 :
      (A ◁ (((β_ B D).hom ▷ C₁) ▷ E)) =
        (A ◁ (α_ (B ⊗ D) C₁ E).hom) ≫ (α_ A (B ⊗ D) (C₁ ⊗ E)).inv ≫
          ((A ◁ (β_ B D).hom) ▷ (C₁ ⊗ E)) ≫ (α_ A (D ⊗ B) (C₁ ⊗ E)).hom ≫
          (A ◁ (α_ (D ⊗ B) C₁ E).inv) := by
    have h1 : ((β_ B D).hom ▷ C₁) ▷ E =
        (α_ (B ⊗ D) C₁ E).hom ≫ ((β_ B D).hom ▷ (C₁ ⊗ E)) ≫ (α_ (D ⊗ B) C₁ E).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, associator_naturality_left]
    have h2 : A ◁ ((β_ B D).hom ▷ (C₁ ⊗ E)) =
        (α_ A (B ⊗ D) (C₁ ⊗ E)).inv ≫ ((A ◁ (β_ B D).hom) ▷ (C₁ ⊗ E)) ≫
          (α_ A (D ⊗ B) (C₁ ⊗ E)).hom := by
      rw [Iso.eq_inv_comp, associator_naturality_middle]
    rw [h1]; simp only [whiskerLeft_comp, Category.assoc, h2]
  have hL :
      ((α_ A B C₁).hom ▷ (D ⊗ E)) ≫ (α_ A (B ⊗ C₁) (D ⊗ E)).hom ≫
          (A ◁ (α_ (B ⊗ C₁) D E).inv) ≫ (A ◁ ((α_ B C₁ D).hom ▷ E)) ≫
          (A ◁ (α_ B (C₁ ⊗ D) E).hom) ≫ (α_ A B ((C₁ ⊗ D) ⊗ E)).inv =
        (α_ (A ⊗ B) C₁ (D ⊗ E)).hom ≫ ((A ⊗ B) ◁ (α_ C₁ D E).inv) := by
    monoidal
  have hM :
      (α_ A B ((D ⊗ C₁) ⊗ E)).hom ≫ (A ◁ (α_ B (D ⊗ C₁) E).inv) ≫
          (A ◁ ((α_ B D C₁).inv ▷ E)) ≫ (A ◁ (α_ (B ⊗ D) C₁ E).hom) ≫
          (α_ A (B ⊗ D) (C₁ ⊗ E)).inv =
        ((A ⊗ B) ◁ (α_ D C₁ E).hom) ≫ (α_ (A ⊗ B) D (C₁ ⊗ E)).inv ≫
          ((α_ A B D).hom ▷ (C₁ ⊗ E)) := by
    monoidal
  have hR :
      (α_ A (D ⊗ B) (C₁ ⊗ E)).hom ≫ (A ◁ (α_ (D ⊗ B) C₁ E).inv) ≫
          (A ◁ ((α_ D B C₁).hom ▷ E)) ≫ (A ◁ (α_ D (B ⊗ C₁) E).hom) ≫
          (α_ A D ((B ⊗ C₁) ⊗ E)).inv ≫ ((A ⊗ D) ◁ (α_ B C₁ E).hom) ≫
          (α_ (A ⊗ D) B (C₁ ⊗ E)).inv =
        (α_ A D B).inv ▷ (C₁ ⊗ E) := by
    monoidal
  dsimp only [tensorμ]
  rw [braiding_tensor_left_hom]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, hm1, hm2]
  rw [reassoc_of% hL]
  slice_lhs 4 8 => rw [hM]
  slice_lhs 8 14 => rw [hR]

private lemma tensorμ_comul_right_eq_left (X : C) [ComonObj X] :
    Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ ((X ⊗ X) ◁ (Δ[X] ▷ X ≫ (α_ X X X).hom)) ≫
        (α_ (X ⊗ X) X (X ⊗ X)).inv =
      Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X ≫
        ((Δ[X] ▷ X ≫ (α_ X X X).hom ≫ (X ◁ (β_ X X).hom) ≫ (α_ X X X).inv) ▷ (X ⊗ X)) := by
  have hnatR :
      tensorμ X X X X ≫ ((X ⊗ X) ◁ (Δ[X] ▷ X)) =
        ((X ◁ Δ[X]) ▷ (X ⊗ X)) ≫ tensorμ X (X ⊗ X) X X := by
    have h := tensorμ_natural_left (𝟙 X) Δ[X] X X
    rw [id_tensorHom, id_whiskerRight, id_tensorHom] at h
    exact h.symm
  have hnatL :
      tensorμ X X X X ≫ ((Δ[X] ▷ X) ▷ (X ⊗ X)) =
        ((Δ[X] ▷ X) ▷ (X ⊗ X)) ≫ tensorμ (X ⊗ X) X X X := by
    have h := tensorμ_natural_left Δ[X] (𝟙 X) X X
    rw [tensorHom_id, id_whiskerRight, tensorHom_id] at h
    exact h.symm
  calc
    Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ ((X ⊗ X) ◁ (Δ[X] ▷ X ≫ (α_ X X X).hom)) ≫
        (α_ (X ⊗ X) X (X ⊗ X)).inv =
      Δ[X] ▷ (X ⊗ X) ≫ ((X ◁ Δ[X]) ▷ (X ⊗ X)) ≫ tensorμ X (X ⊗ X) X X ≫
        ((X ⊗ X) ◁ (α_ X X X).hom) ≫ (α_ (X ⊗ X) X (X ⊗ X)).inv := by
      rw [whiskerLeft_comp]; slice_lhs 2 3 => rw [hnatR]
      simp only [Category.assoc]
    _ = Δ[X] ▷ (X ⊗ X) ≫ ((Δ[X] ▷ X) ▷ (X ⊗ X)) ≫ ((α_ X X X).hom ▷ (X ⊗ X)) ≫
          tensorμ X (X ⊗ X) X X ≫ ((X ⊗ X) ◁ (α_ X X X).hom) ≫ (α_ (X ⊗ X) X (X ⊗ X)).inv := by
      rw [← comp_whiskerRight_assoc, ComonObj.comul_assoc]
      simp only [comp_whiskerRight, Category.assoc]
    _ = Δ[X] ▷ (X ⊗ X) ≫ ((Δ[X] ▷ X) ▷ (X ⊗ X)) ≫ tensorμ (X ⊗ X) X X X ≫
          (((α_ X X X).hom ≫ (X ◁ (β_ X X).hom) ≫ (α_ X X X).inv) ▷ (X ⊗ X)) := by
      slice_lhs 3 6 => rw [tensorμ_assoc_braid]
    _ = Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X ≫
          ((Δ[X] ▷ X ≫ (α_ X X X).hom ≫ (X ◁ (β_ X X).hom) ≫ (α_ X X X).inv) ▷ (X ⊗ X)) := by
      rw [reassoc_of% hnatL.symm]; simp only [comp_whiskerRight]

private lemma tensorμ_assoc_braid_right (A B C₁ D E : C) :
    ((α_ A B C₁).inv ▷ (D ⊗ E)) ≫ (α_ (A ⊗ B) C₁ (D ⊗ E)).hom ≫
        ((A ⊗ B) ◁ (β_ C₁ (D ⊗ E)).hom) ≫ (α_ (A ⊗ B) (D ⊗ E) C₁).inv ≫
        (tensorμ A B D E ▷ C₁) ≫ (α_ (A ⊗ D) (B ⊗ E) C₁).hom =
      tensorμ A (B ⊗ C₁) D E ≫
        ((A ⊗ D) ◁ ((α_ B C₁ E).hom ≫ (B ◁ (β_ C₁ E).hom) ≫ (α_ B E C₁).inv)) := by
  have hR_rew :
      tensorμ A (B ⊗ C₁) D E ≫ ((A ⊗ D) ◁ (α_ B C₁ E).hom) =
        ((α_ A B C₁).inv ▷ (D ⊗ E)) ≫ tensorμ (A ⊗ B) C₁ D E ≫
          (((α_ A B D).hom ≫ (A ◁ (β_ B D).hom) ≫ (α_ A D B).inv) ▷ (C₁ ⊗ E)) ≫
          (α_ (A ⊗ D) B (C₁ ⊗ E)).hom := by
    have h := tensorμ_assoc_braid A B C₁ D E
    calc
      tensorμ A (B ⊗ C₁) D E ≫ ((A ⊗ D) ◁ (α_ B C₁ E).hom) =
          ((α_ A B C₁).inv ▷ (D ⊗ E)) ≫
            (((α_ A B C₁).hom ▷ (D ⊗ E)) ≫ tensorμ A (B ⊗ C₁) D E ≫
              ((A ⊗ D) ◁ (α_ B C₁ E).hom) ≫ (α_ (A ⊗ D) B (C₁ ⊗ E)).inv) ≫
            (α_ (A ⊗ D) B (C₁ ⊗ E)).hom := by
        simp only [Category.assoc]
        rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
          Iso.inv_hom_id, Category.comp_id]
      _ = ((α_ A B C₁).inv ▷ (D ⊗ E)) ≫ tensorμ (A ⊗ B) C₁ D E ≫
            (((α_ A B D).hom ≫ (A ◁ (β_ B D).hom) ≫ (α_ A D B).inv) ▷ (C₁ ⊗ E)) ≫
            (α_ (A ⊗ D) B (C₁ ⊗ E)).hom := by
        rw [h]; simp only [Category.assoc]
  have hw_ex :
      (((α_ A B D).hom ≫ (A ◁ (β_ B D).hom) ≫ (α_ A D B).inv) ▷ (C₁ ⊗ E)) ≫
          (α_ (A ⊗ D) B (C₁ ⊗ E)).hom ≫ ((A ⊗ D) ◁ (B ◁ (β_ C₁ E).hom)) =
        (((A ⊗ B) ⊗ D) ◁ (β_ C₁ E).hom) ≫
          (((α_ A B D).hom ≫ (A ◁ (β_ B D).hom) ≫ (α_ A D B).inv) ▷ (E ⊗ C₁)) ≫
          (α_ (A ⊗ D) B (E ⊗ C₁)).hom := by
    rw [(associator_naturality_right (A ⊗ D) B (β_ C₁ E).hom).symm, ← whisker_exchange_assoc]
  have hRHS :
      tensorμ A (B ⊗ C₁) D E ≫
          ((A ⊗ D) ◁ ((α_ B C₁ E).hom ≫ (B ◁ (β_ C₁ E).hom) ≫ (α_ B E C₁).inv)) =
        ((α_ A B C₁).inv ▷ (D ⊗ E)) ≫
          (α_ (A ⊗ B) C₁ (D ⊗ E)).hom ≫ ((A ⊗ B) ◁ (α_ C₁ D E).inv) ≫
          ((A ⊗ B) ◁ ((β_ C₁ D).hom ▷ E)) ≫
          ((A ⊗ B) ◁ (α_ D C₁ E).hom) ≫ (α_ (A ⊗ B) D (C₁ ⊗ E)).inv ≫
          (((A ⊗ B) ⊗ D) ◁ (β_ C₁ E).hom) ≫
          ((α_ A B D).hom ▷ (E ⊗ C₁)) ≫ ((A ◁ (β_ B D).hom) ▷ (E ⊗ C₁)) ≫
          ((α_ A D B).inv ▷ (E ⊗ C₁)) ≫
          (α_ (A ⊗ D) B (E ⊗ C₁)).hom ≫ ((A ⊗ D) ◁ (α_ B E C₁).inv) := by
    simp only [whiskerLeft_comp, ← Category.assoc (tensorμ A (B ⊗ C₁) D E)]
    rw [hR_rew]; simp only [Category.assoc]
    rw [reassoc_of% hw_ex]; dsimp only [tensorμ]
    simp only [comp_whiskerRight, Category.assoc]
  have hm1 :
      ((A ⊗ B) ◁ (D ◁ (β_ C₁ E).hom)) =
        (α_ (A ⊗ B) D (C₁ ⊗ E)).inv ≫ (((A ⊗ B) ⊗ D) ◁ (β_ C₁ E).hom) ≫
          (α_ (A ⊗ B) D (E ⊗ C₁)).hom := by
    rw [Iso.eq_inv_comp, associator_naturality_right]
  have hm2 :
      ((A ◁ ((β_ B D).hom ▷ E)) ▷ C₁) =
        ((α_ A (B ⊗ D) E).inv ▷ C₁) ≫ (α_ (A ⊗ (B ⊗ D)) E C₁).hom ≫
          ((A ◁ (β_ B D).hom) ▷ (E ⊗ C₁)) ≫ (α_ (A ⊗ (D ⊗ B)) E C₁).inv ≫
          ((α_ A (D ⊗ B) E).hom ▷ C₁) := by
    have h1 : A ◁ ((β_ B D).hom ▷ E) =
        (α_ A (B ⊗ D) E).inv ≫ ((A ◁ (β_ B D).hom) ▷ E) ≫ (α_ A (D ⊗ B) E).hom := by
      rw [Iso.eq_inv_comp, associator_naturality_middle]
    have h2 : ((A ◁ (β_ B D).hom) ▷ E) ▷ C₁ =
        (α_ (A ⊗ (B ⊗ D)) E C₁).hom ≫ ((A ◁ (β_ B D).hom) ▷ (E ⊗ C₁)) ≫
          (α_ (A ⊗ (D ⊗ B)) E C₁).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, associator_naturality_left]
    rw [h1]; simp only [comp_whiskerRight, Category.assoc, h2]
  have hMid :
      (α_ (A ⊗ B) D (E ⊗ C₁)).hom ≫ ((A ⊗ B) ◁ (α_ D E C₁).inv) ≫
          (α_ (A ⊗ B) (D ⊗ E) C₁).inv ≫ ((α_ A B (D ⊗ E)).hom ▷ C₁) ≫
          ((A ◁ (α_ B D E).inv) ▷ C₁) ≫ ((α_ A (B ⊗ D) E).inv ▷ C₁) ≫
          (α_ (A ⊗ (B ⊗ D)) E C₁).hom =
        ((α_ A B D).hom ▷ (E ⊗ C₁)) := by monoidal
  have hTail :
      (α_ (A ⊗ (D ⊗ B)) E C₁).inv ≫ ((α_ A (D ⊗ B) E).hom ▷ C₁) ≫
          ((A ◁ (α_ D B E).hom) ▷ C₁) ≫ ((α_ A D (B ⊗ E)).inv ▷ C₁) ≫
          (α_ (A ⊗ D) (B ⊗ E) C₁).hom =
        ((α_ A D B).inv ▷ (E ⊗ C₁)) ≫ (α_ (A ⊗ D) B (E ⊗ C₁)).hom ≫
          ((A ⊗ D) ◁ (α_ B E C₁).inv) := by monoidal
  rw [hRHS, braiding_tensor_right_hom]
  dsimp only [tensorμ]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, hm1, hm2]
  slice_lhs 8 14 => rw [hMid]
  slice_lhs 10 14 => rw [hTail]

private lemma comul_gamma'_smul_bridge (X : C) [ComonObj X] :
    Δ[X] ▷ (X ⊗ X) ≫ (α_ X X (X ⊗ X)).hom ≫ (X ◁ (β_ X (X ⊗ X)).hom) ≫
        (α_ X (X ⊗ X) X).inv ≫ ((Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X) ▷ X) ≫
        (α_ (X ⊗ X) (X ⊗ X) X).hom =
      Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X ≫
        ((X ⊗ X) ◁ (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ (X ◁ (β_ X X).hom) ≫ (α_ X X X).inv)) := by
  have hnatR :
      tensorμ X X X X ≫ ((X ⊗ X) ◁ (Δ[X] ▷ X)) =
        ((X ◁ Δ[X]) ▷ (X ⊗ X)) ≫ tensorμ X (X ⊗ X) X X := by
    have h := tensorμ_natural_left (𝟙 X) Δ[X] X X
    rw [id_tensorHom, id_whiskerRight, id_tensorHom] at h
    exact h.symm
  calc
    Δ[X] ▷ (X ⊗ X) ≫ (α_ X X (X ⊗ X)).hom ≫ (X ◁ (β_ X (X ⊗ X)).hom) ≫
        (α_ X (X ⊗ X) X).inv ≫ ((Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X) ▷ X) ≫
        (α_ (X ⊗ X) (X ⊗ X) X).hom =
      Δ[X] ▷ (X ⊗ X) ≫ (α_ X X (X ⊗ X)).hom ≫ (X ◁ (β_ X (X ⊗ X)).hom) ≫
        (Δ[X] ▷ ((X ⊗ X) ⊗ X)) ≫ (α_ (X ⊗ X) (X ⊗ X) X).inv ≫
        (tensorμ X X X X ▷ X) ≫ (α_ (X ⊗ X) (X ⊗ X) X).hom := by
      rw [comp_whiskerRight]; simp only [Category.assoc, associator_inv_naturality_left_assoc]
    _ = Δ[X] ▷ (X ⊗ X) ≫ (α_ X X (X ⊗ X)).hom ≫ (Δ[X] ▷ (X ⊗ (X ⊗ X))) ≫
          ((X ⊗ X) ◁ (β_ X (X ⊗ X)).hom) ≫ (α_ (X ⊗ X) (X ⊗ X) X).inv ≫
          (tensorμ X X X X ▷ X) ≫ (α_ (X ⊗ X) (X ⊗ X) X).hom := by
      slice_lhs 3 4 => rw [whisker_exchange]
      simp only [Category.assoc]
    _ = Δ[X] ▷ (X ⊗ X) ≫ ((Δ[X] ▷ X) ▷ (X ⊗ X)) ≫ (α_ (X ⊗ X) X (X ⊗ X)).hom ≫
          ((X ⊗ X) ◁ (β_ X (X ⊗ X)).hom) ≫ (α_ (X ⊗ X) (X ⊗ X) X).inv ≫
          (tensorμ X X X X ▷ X) ≫ (α_ (X ⊗ X) (X ⊗ X) X).hom := by
      slice_lhs 2 3 => rw [← associator_naturality_left]
      simp only [Category.assoc]
    _ = Δ[X] ▷ (X ⊗ X) ≫ ((X ◁ Δ[X]) ▷ (X ⊗ X)) ≫ ((α_ X X X).inv ▷ (X ⊗ X)) ≫
          (α_ (X ⊗ X) X (X ⊗ X)).hom ≫ ((X ⊗ X) ◁ (β_ X (X ⊗ X)).hom) ≫
          (α_ (X ⊗ X) (X ⊗ X) X).inv ≫ (tensorμ X X X X ▷ X) ≫
          (α_ (X ⊗ X) (X ⊗ X) X).hom := by
      rw [← comp_whiskerRight_assoc, ComonObj.comul_assoc_flip]
      simp only [comp_whiskerRight, Category.assoc]
    _ = Δ[X] ▷ (X ⊗ X) ≫ ((X ◁ Δ[X]) ▷ (X ⊗ X)) ≫ tensorμ X (X ⊗ X) X X ≫
          ((X ⊗ X) ◁ ((α_ X X X).hom ≫ (X ◁ (β_ X X).hom) ≫ (α_ X X X).inv)) := by
      slice_lhs 3 8 => rw [tensorμ_assoc_braid_right]
    _ = Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X ≫
          ((X ⊗ X) ◁ (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ (X ◁ (β_ X X).hom) ≫ (α_ X X X).inv)) := by
      rw [reassoc_of% hnatR.symm, ← whiskerLeft_comp]

private lemma compat_rhs_eq_alt_raw {X : C} [HopfObj X] (m₂ : X ⊗ X ⟶ X) :
    let g := Δ[X] ▷ X ≫ (α_ X X X).hom ≫ (𝒮[X] ⊗ₘ m₂) ≫ μ[X]
    let g' := Δ[X] ▷ X ≫ (α_ X X X).hom ≫ (X ◁ (β_ X X).hom) ≫ (α_ X X X).inv ≫
      (m₂ ⊗ₘ 𝒮[X]) ≫ μ[X]
    Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ (m₂ ⊗ₘ g) ≫ μ[X] =
      Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ (g' ⊗ₘ m₂) ≫ μ[X] := by
  intro g g'
  have hm1 :
      ((m₂ ⊗ₘ g) ≫ μ[X]) =
        ((X ⊗ X) ◁ (Δ[X] ▷ X ≫ (α_ X X X).hom)) ≫ (α_ (X ⊗ X) X (X ⊗ X)).inv ≫
          ((((m₂ ⊗ₘ 𝒮[X]) ≫ μ[X]) ⊗ₘ m₂) ≫ μ[X]) := by
    have hsplit :
        m₂ ⊗ₘ g =
          ((X ⊗ X) ◁ (Δ[X] ▷ X ≫ (α_ X X X).hom)) ≫ (m₂ ▷ (X ⊗ (X ⊗ X))) ≫
            (X ◁ (𝒮[X] ▷ (X ⊗ X))) ≫ (X ◁ (X ◁ m₂)) ≫ (X ◁ μ[X]) := by
      calc
        m₂ ⊗ₘ g =
            (𝟙 (X ⊗ X) ≫ m₂) ⊗ₘ ((Δ[X] ▷ X ≫ (α_ X X X).hom) ≫ ((𝒮[X] ⊗ₘ m₂) ≫ μ[X])) := by
          simp only [g, Category.id_comp, Category.assoc]
        _ = ((X ⊗ X) ◁ (Δ[X] ▷ X ≫ (α_ X X X).hom)) ≫ (m₂ ⊗ₘ ((𝒮[X] ⊗ₘ m₂) ≫ μ[X])) := by
          rw [← tensorHom_comp_tensorHom, id_tensorHom]
        _ = ((X ⊗ X) ◁ (Δ[X] ▷ X ≫ (α_ X X X).hom)) ≫ (m₂ ▷ (X ⊗ (X ⊗ X))) ≫
              (X ◁ (𝒮[X] ▷ (X ⊗ X))) ≫ (X ◁ (X ◁ m₂)) ≫ (X ◁ μ[X]) := by
          rw [tensorHom_def, tensorHom_def]; simp only [whiskerLeft_comp, Category.assoc]
    have hma : (X ◁ μ[X]) ≫ μ[X] = (α_ X X X).inv ≫ (μ[X] ▷ X) ≫ μ[X] := by
      rw [Iso.eq_inv_comp, MonObj.mul_assoc]
    have ha1 : (X ◁ (X ◁ m₂)) ≫ (α_ X X X).inv =
        (α_ X X (X ⊗ X)).inv ≫ ((X ⊗ X) ◁ m₂) := by
      rw [associator_inv_naturality_right]
    have ha2 : (X ◁ (𝒮[X] ▷ (X ⊗ X))) ≫ (α_ X X (X ⊗ X)).inv =
        (α_ X X (X ⊗ X)).inv ≫ ((X ◁ 𝒮[X]) ▷ (X ⊗ X)) := by
      rw [associator_inv_naturality_middle]
    have ha3 : (m₂ ▷ (X ⊗ (X ⊗ X))) ≫ (α_ X X (X ⊗ X)).inv =
        (α_ (X ⊗ X) X (X ⊗ X)).inv ≫ ((m₂ ▷ X) ▷ (X ⊗ X)) := by
      rw [associator_inv_naturality_left]
    have hprod :
        ((m₂ ▷ X) ▷ (X ⊗ X)) ≫ ((X ◁ 𝒮[X]) ▷ (X ⊗ X)) ≫ ((X ⊗ X) ◁ m₂) ≫ (μ[X] ▷ X) =
          (((m₂ ⊗ₘ 𝒮[X]) ≫ μ[X]) ⊗ₘ m₂) := by
      rw [← comp_whiskerRight_assoc, ← tensorHom_def, ← tensorHom_def_assoc,
        ← tensorHom_id μ[X] X, tensorHom_comp_tensorHom, Category.comp_id]
    rw [hsplit]
    simp only [Category.assoc, hma]
    rw [reassoc_of% ha1, reassoc_of% ha2, reassoc_of% ha3]
    slice_lhs 3 6 => rw [hprod]
  have hm2 :
      ((Δ[X] ▷ X ≫ (α_ X X X).hom ≫ (X ◁ (β_ X X).hom) ≫ (α_ X X X).inv) ▷ (X ⊗ X)) ≫
          (((m₂ ⊗ₘ 𝒮[X]) ≫ μ[X]) ⊗ₘ m₂) =
        (g' ⊗ₘ m₂) := by
    rw [← tensorHom_id _ (X ⊗ X), tensorHom_comp_tensorHom, Category.id_comp]
    simp only [g', Category.assoc]
  rw [hm1]
  slice_lhs 1 4 => exact tensorμ_comul_right_eq_left X
  simp only [Category.assoc]
  rw [reassoc_of% hm2]

private lemma gamma'_eq_of_mul₂ {X : C} (hopf₁ : HopfObj X) (m₂ γ' : X ⊗ X ⟶ X)
    (hm₂ :
      let := hopf₁
      m₂ = Δ[X] ▷ X ≫ (α_ X X X).hom ≫ (X ◁ (β_ X X).hom) ≫
        (α_ X X X).inv ≫ (γ' ▷ X) ≫ μ[X]) :
    let := hopf₁
    γ' = Δ[X] ▷ X ≫ (α_ X X X).hom ≫ (X ◁ (β_ X X).hom) ≫ (α_ X X X).inv ≫
      (m₂ ⊗ₘ 𝒮[X]) ≫ μ[X] := by
  let := hopf₁
  let := ComonObj.instTensorUnit C
  let p₁ : X ⊗ X ⟶ X := (X ◁ ε[X]) ≫ (ρ_ X).hom
  have : IsComonHom ε[X] := isComonHom_counit X
  have : IsComonHom (X ◁ ε[X]) := isComonHom_whiskerLeft X ε[X]
  have : IsComonHom (ρ_ X).hom := isComonHom_rightUnitor_hom X
  have hp1c : IsComonHom p₁ := inferInstance
  let w : (Conv (X ⊗ X) X)ˣ := Units.map (Conv.mapLeft p₁ X) (Conv.unitOfHopfObj X)
  have hw_val : (w : Conv (X ⊗ X) X) = Conv.ofHom p₁ := by
    apply Conv.ext
    change Conv.asHom (Conv.mapLeft p₁ X (Conv.unitOfHopfObj X).val) = p₁
    rw [Conv.asHom_mapLeft]; exact Category.comp_id _
  have hw_inv : ((w⁻¹ : (Conv (X ⊗ X) X)ˣ) : Conv (X ⊗ X) X) = Conv.ofHom (p₁ ≫ 𝒮[X]) := by
    apply Conv.ext
    change Conv.asHom (Conv.mapLeft p₁ X (Conv.unitOfHopfObj X).inv) = p₁ ≫ 𝒮[X]
    rw [Conv.asHom_mapLeft]; rfl
  have hmul_p1 : Conv.ofHom γ' * Conv.ofHom p₁ = Conv.ofHom m₂ := by
    apply Conv.ext
    rw [Conv.asHom_mul_eq_tensorHom, Conv.asHom_ofHom, Conv.asHom_ofHom, Conv.asHom_ofHom,
      Comon.tensorObj_comul]
    have hs : γ' ⊗ₘ p₁ = ((X ⊗ X) ◁ p₁) ≫ (γ' ▷ X) := by
      rw [← id_tensorHom (X ⊗ X), ← tensorHom_id γ' X, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    rw [hs]
    slice_lhs 1 3 => exact tensor_comul_proj_left X X
    simp only [Category.assoc]; exact hm₂.symm
  have hsol : Conv.ofHom γ' = Conv.ofHom m₂ * Conv.ofHom (p₁ ≫ 𝒮[X]) := by
    calc
      Conv.ofHom γ' = (Conv.ofHom γ' * (w : Conv (X ⊗ X) X)) *
          ((w⁻¹ : (Conv (X ⊗ X) X)ˣ) : Conv (X ⊗ X) X) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = Conv.ofHom m₂ * Conv.ofHom (p₁ ≫ 𝒮[X]) := by rw [hw_val, hw_inv, hmul_p1]
  have hfin := congrArg Conv.asHom hsol
  rw [Conv.asHom_ofHom, Conv.asHom_mul_eq_tensorHom, Conv.asHom_ofHom, Conv.asHom_ofHom,
    Comon.tensorObj_comul] at hfin
  have hs : m₂ ⊗ₘ (p₁ ≫ 𝒮[X]) = ((X ⊗ X) ◁ p₁) ≫ (m₂ ⊗ₘ 𝒮[X]) := by
    conv_lhs => rw [← Category.id_comp m₂]
    rw [← tensorHom_comp_tensorHom, id_tensorHom]
  dsimp only
  rw [hfin, hs]
  slice_lhs 1 3 => exact tensor_comul_proj_left X X
  simp only [Category.assoc]

private def hopfBraceOfGamma' {X : C} (hopf₁ hopf₂ : HopfObj X)
    (hcom : hopf₁.toComonObj = hopf₂.toComonObj) (γ' : X ⊗ X ⟶ X)
    (hm₂ :
      let := hopf₁
      hopf₂.mul = Δ[X] ▷ X ≫ (α_ X X X).hom ≫ (X ◁ (β_ X X).hom) ≫
        (α_ X X X).inv ≫ (γ' ▷ X) ≫ μ[X])
    (hmul :
      let := hopf₁
      (X ◁ μ[X]) ≫ γ' = Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ (γ' ⊗ₘ γ') ≫ μ[X]) :
    HopfBrace C where
  X := X
  hopf₁ := hopf₁
  hopf₂ := hopf₂
  comon_eq := hcom
  brace_compat := by
    let := hopf₁
    have hγ'_eq := gamma'_eq_of_mul₂ hopf₁ hopf₂.mul γ' hm₂
    dsimp only at hγ'_eq
    have hcompat_alt :
        (X ◁ μ[X]) ≫ hopf₂.mul =
          Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ (γ' ⊗ₘ hopf₂.mul) ≫ μ[X] := by
      have h1 :
          (X ◁ μ[X]) ≫ Δ[X] ▷ X ≫ (α_ X X X).hom =
            Δ[X] ▷ (X ⊗ X) ≫ (α_ X X (X ⊗ X)).hom ≫ (X ◁ (X ◁ μ[X])) := by
        rw [whisker_exchange_assoc, associator_naturality_right]
      have h2 :
          (X ◁ (X ◁ μ[X])) ≫ (X ◁ (β_ X X).hom) ≫ (α_ X X X).inv =
            (X ◁ (β_ X (X ⊗ X)).hom) ≫ (α_ X (X ⊗ X) X).inv ≫ ((X ◁ μ[X]) ▷ X) := by
        rw [← whiskerLeft_comp_assoc, braiding_naturality_right, whiskerLeft_comp, Category.assoc,
          associator_inv_naturality_middle]
      have h3 :
          (((γ' ⊗ₘ γ') ≫ μ[X]) ▷ X) ≫ μ[X] =
            (α_ (X ⊗ X) (X ⊗ X) X).hom ≫ (γ' ⊗ₘ ((γ' ▷ X) ≫ μ[X])) ≫ μ[X] := by
        have hsub : (γ' ⊗ₘ (γ' ▷ X)) ≫ (X ◁ μ[X]) = γ' ⊗ₘ ((γ' ▷ X) ≫ μ[X]) := by
          rw [← id_tensorHom X μ[X], tensorHom_comp_tensorHom, Category.comp_id]
        rw [comp_whiskerRight, Category.assoc, MonObj.mul_assoc,
          ← tensorHom_id _ X, associator_naturality_assoc, tensorHom_id, reassoc_of% hsub]
      have h4 :
          ((X ⊗ X) ◁ (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ (X ◁ (β_ X X).hom) ≫ (α_ X X X).inv)) ≫
              (γ' ⊗ₘ ((γ' ▷ X) ≫ μ[X])) =
            γ' ⊗ₘ hopf₂.mul := by
        rw [← id_tensorHom (X ⊗ X), tensorHom_comp_tensorHom, Category.id_comp]
        congr 1; simp only [Category.assoc, ← hm₂]
      conv_lhs => rw [hm₂]
      rw [reassoc_of% h1]
      slice_lhs 3 5 => rw [h2]
      slice_lhs 5 6 => rw [← comp_whiskerRight, hmul]
      simp only [comp_whiskerRight, Category.assoc]
      slice_lhs 7 9 => rw [← comp_whiskerRight_assoc, h3]
      slice_lhs 1 7 => rw [← comp_whiskerRight_assoc]; exact comul_gamma'_smul_bridge X
      simp only [Category.assoc]
      rw [reassoc_of% h4]
    have hc := compat_rhs_eq_alt_raw hopf₂.mul
    dsimp only at hc
    rw [hcompat_alt, hγ'_eq, ← hc]

end ConverseHelpers

/-- Converse recovery characterization: starting from `(H, φ')` a left `A`-module algebra and a
coalgebra isomorphism `π : A ≅ H` satisfying the alternative cocycle equation, `cocycleSmulRecover`
constructs the left `A`-module algebra structure `(H, φ)` turning `π` into an invertible 1-cocycle
and recovering `φ'` via `cocycleSmulAlt`. -/
theorem cocycle_of_smulAlt_isModuleAlgebra {A H : C}
    (hopfA : HopfObj A) (hopfH : HopfObj H)
    (modH' : let := hopfA.toMonObj; ModObj A H)
    (isModAlg' :
      let := hopfA.toBimonObj
      let := hopfH.toMonObj
      let := modH'
      IsModuleAlgebra A H)
    (π : A ≅ H)
    (hcom :
      let := hopfA.toComonObj
      let := hopfH.toComonObj
      IsComonHom π.hom)
    (hmu :
      let := hopfA.toComonObj
      hopfA.mul ≫ π.hom =
        (Δ[A] ⊗ₘ π.hom) ≫ (α_ A A H).hom ≫ (A ◁ (β_ A H).hom) ≫
          (α_ A H A).inv ≫ (modH'.smul ⊗ₘ π.hom) ≫ hopfH.mul) :
    ∃ modH : (let := hopfA.toMonObj; ModObj A H),
      modH.smul =
        (let := hopfA.toComonObj; let := hopfH; cocycleSmulRecover π.hom modH'.smul) ∧
      @IsModuleAlgebra C _ _ _ A H hopfA.toBimonObj hopfH.toMonObj modH ∧
      (let := hopfA.toComonObj
       hopfA.mul ≫ π.hom =
         (Δ[A] ⊗ₘ π.hom) ≫ (α_ A A H).hom ≫ (π.hom ⊗ₘ modH.smul) ≫ hopfH.mul) ∧
      (let := hopfA.toComonObj
       let := hopfH
       cocycleSmulAlt π.hom modH.smul = modH'.smul) := by
  let := hopfA.toComonObj
  let := hopfH.toComonObj
  have := hcom
  let hopfPi : HopfObj H := hopfObjOfComonIso π
  let γ' : H ⊗ H ⟶ H := (π.inv ▷ H) ≫ modH'.smul
  have hγ'_pi : (π.hom ▷ H) ≫ γ' = modH'.smul := by
    rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  have hm₂ :
      let := hopfH
      hopfPi.mul = Δ[H] ▷ H ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫
        (α_ H H H).inv ≫ (γ' ▷ H) ≫ μ[H] := by
    have hcomp :
        (π.hom ⊗ₘ π.hom) ≫ hopfPi.mul =
          (π.hom ⊗ₘ π.hom) ≫ (Δ[H] ▷ H ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫
            (α_ H H H).inv ≫ (γ' ▷ H) ≫ hopfH.mul) := by
      have hL : (π.hom ⊗ₘ π.hom) ≫ hopfPi.mul = hopfA.mul ≫ π.hom := by
        rw [hopfObjOfComonIso_mul, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
          id_tensorHom_id, Category.id_comp]
      have hR :
          (π.hom ⊗ₘ π.hom) ≫ (Δ[H] ▷ H ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫
              (α_ H H H).inv ≫ (γ' ▷ H) ≫ hopfH.mul) =
            hopfA.mul ≫ π.hom := by
        calc
          (π.hom ⊗ₘ π.hom) ≫ (Δ[H] ▷ H ≫ (α_ H H H).hom ≫ (H ◁ (β_ H H).hom) ≫
              (α_ H H H).inv ≫ (γ' ▷ H) ≫ hopfH.mul) =
            (Δ[A] ⊗ₘ π.hom) ≫ (α_ A A H).hom ≫ (A ◁ (β_ A H).hom) ≫ (α_ A H A).inv ≫
              ((π.hom ▷ H) ⊗ₘ π.hom) ≫ (γ' ▷ H) ≫ hopfH.mul := by
            slice_lhs 1 5 => rw [tensor_pi_comul_braid π.hom]
            simp only [Category.assoc]
          _ = (Δ[A] ⊗ₘ π.hom) ≫ (α_ A A H).hom ≫ (A ◁ (β_ A H).hom) ≫ (α_ A H A).inv ≫
                (modH'.smul ⊗ₘ π.hom) ≫ hopfH.mul := by
            slice_lhs 5 6 =>
              rw [← tensorHom_id γ' H, tensorHom_comp_tensorHom, Category.comp_id, hγ'_pi]
          _ = hopfA.mul ≫ π.hom := hmu.symm
      exact hL.trans hR.symm
    have hpre := congrArg (fun k ↦ (π.inv ⊗ₘ π.inv) ≫ k) hcomp
    simpa only [← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id,
      Category.id_comp] using hpre
  have hmul :
      let := hopfH
      (H ◁ μ[H]) ≫ γ' = Δ[H] ▷ (H ⊗ H) ≫ tensorμ H H H H ≫ (γ' ⊗ₘ γ') ≫ μ[H] := by
    have hsm :
        (A ◁ hopfH.mul) ≫ modH'.smul =
          Δ[A] ▷ (H ⊗ H) ≫ tensorμ A A H H ≫ (modH'.smul ⊗ₘ modH'.smul) ≫ hopfH.mul :=
      let := hopfA.toBimonObj
      let := hopfH.toMonObj
      let := modH'
      isModAlg'.smul_mul
    have hpre := congrArg (fun k ↦ (π.inv ▷ (H ⊗ H)) ≫ k) hsm
    have hL : (π.inv ▷ (H ⊗ H)) ≫ (A ◁ hopfH.mul) ≫ modH'.smul = (H ◁ hopfH.mul) ≫ γ' := by
      rw [← whisker_exchange_assoc]
    have hR :
        (π.inv ▷ (H ⊗ H)) ≫ Δ[A] ▷ (H ⊗ H) ≫ tensorμ A A H H ≫
            (modH'.smul ⊗ₘ modH'.smul) ≫ hopfH.mul =
          Δ[H] ▷ (H ⊗ H) ≫ tensorμ H H H H ≫ (γ' ⊗ₘ γ') ≫ hopfH.mul := by
      rw [← comp_whiskerRight_assoc, IsComonHom.hom_comul (f := π.inv), comp_whiskerRight_assoc,
        tensorμ_natural_left_assoc, tensorHom_comp_tensorHom_assoc]
    exact hL.symm.trans (hpre.trans hR)
  let ℍ : HopfBrace C := hopfBraceOfGamma' hopfH hopfPi rfl γ' hm₂ hmul
  let hpi_mon : @IsMonHom C _ _ A H hopfA.toMonObj hopfPi.toMonObj π.hom :=
    let := hopfA
    let := hopfH.toComonObj
    have := hcom
    hopfObjOfComonIso_isMonHom π
  let hpi_bi : @IsBimonHom C _ _ _ A H hopfA.toBimonObj hopfPi.toBimonObj π.hom :=
    @IsBimonHom.mk C _ _ _ A H hopfA.toBimonObj hopfPi.toBimonObj π.hom hpi_mon hcom
  let M : @ModObj C _ _ C _ _ A hopfA.toMonObj H :=
    @Mod.scalarRestriction C _ _ C _ _ A H hopfA.toMonObj hopfPi.toMonObj
      π.hom hpi_mon H ℍ.gammaModObj
  have hM_alg : @IsModuleAlgebra C _ _ _ A H hopfA.toBimonObj hopfH.toMonObj M :=
    @isModuleAlgebra_comap C _ _ _ A H H hopfA.toBimonObj hopfPi.toBimonObj
      hopfH.toMonObj π.hom hpi_bi ℍ.gammaModObj ℍ.isModuleAlgebra_gamma
  have h1c_M :
      let := hopfA.toComonObj
      hopfA.mul ≫ π.hom =
        (Δ[A] ⊗ₘ π.hom) ≫ (α_ A A H).hom ≫ (π.hom ⊗ₘ M.smul) ≫ hopfH.mul := by
    let γH : H ⊗ H ⟶ H := ℍ.gamma
    have hmul_M : M.smul = (π.hom ▷ H) ≫ γH := rfl
    calc
      hopfA.mul ≫ π.hom = (π.hom ⊗ₘ π.hom) ≫ hopfPi.mul := by
        rw [hopfObjOfComonIso_mul, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
          id_tensorHom_id, Category.id_comp]
      _ = (π.hom ⊗ₘ π.hom) ≫ Δ[H] ▷ H ≫ (α_ H H H).hom ≫ (H ◁ γH) ≫ hopfH.mul := by
        rw [show hopfPi.mul = ℍ.mul₂ from rfl, ℍ.mul₂_eq_gamma]; rfl
      _ = (Δ[A] ⊗ₘ π.hom) ≫ (α_ A A H).hom ≫ (π.hom ⊗ₘ M.smul) ≫ hopfH.mul := by
        rw [tensorHom_def', Category.assoc]
        slice_lhs 2 3 => rw [← comp_whiskerRight, IsComonHom.hom_comul, comp_whiskerRight]
        simp only [Category.assoc]
        rw [← tensorHom_def'_assoc, ← tensorHom_id, associator_naturality_assoc]
        congr 2
        rw [← id_tensorHom H γH, ← Category.assoc (π.hom ⊗ₘ (π.hom ⊗ₘ 𝟙 H)),
          tensorHom_comp_tensorHom, Category.comp_id, tensorHom_id, hmul_M]
  let c : InvertibleCocycle C :=
    { A := A, H := H, hopfA := hopfA, hopfH := hopfH, modH := M, isModAlg := hM_alg,
      pi := π, isComonHom_pi := hcom, cocycle_eq := h1c_M }
  have hc_alt :
      let := hopfA.toComonObj
      let := hopfH
      cocycleSmulAlt π.hom M.smul = modH'.smul := by
    change c.smulAlt = modH'.smul
    rw [← c.toHopfBrace_gamma'_comp_pi]
    have hγ'_eq : ℍ.gamma' = γ' := by
      rw [HopfBrace.gamma'_def]
      exact (gamma'_eq_of_mul₂ hopfH hopfPi.mul γ' hm₂).symm
    change (π.hom ▷ H) ≫ ℍ.gamma' = modH'.smul
    rw [hγ'_eq]
    exact hγ'_pi
  have hrec : M.smul =
      (let := hopfA.toComonObj; let := hopfH; cocycleSmulRecover π.hom modH'.smul) := by
    let := hopfA.toComonObj; let := hopfH
    rw [← hc_alt, cocycleSmulRecover_cocycleSmulAlt]
  exact ⟨M, hrec, hM_alg, h1c_M, hc_alt⟩

end CharacterizationAndRecovery

section CocommutativeAndTrivial

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- For a cocommutative invertible 1-cocycle `c`, the action `c.smul` is a coalgebra morphism. -/
lemma InvertibleCocycle.isComonHom_smul (c : InvertibleCocycle C) (hc : c.IsCocomm) :
    let := c.hopfA.toComonObj
    let := c.hopfH.toComonObj
    IsComonHom c.smul := by
  let := c.hopfA.toComonObj; let := c.hopfH.toComonObj; have := c.isComonHom_pi
  have : IsComonHom (c.pi.hom ▷ c.H) := isComonHom_whiskerRight c.pi.hom c.H
  have : IsComonHom c.gammaH := by
    change let := c.toHopfBrace.hopf₁.toComonObj; IsComonHom c.toHopfBrace.gamma
    exact c.toHopfBrace.isComonHom_gamma hc
  rw [← toHopfBrace_gamma_comp_pi c]
  exact inferInstance

/-- For a cocommutative invertible 1-cocycle `c`, the alternative action `c.smulAlt` is a
coalgebra morphism. -/
lemma InvertibleCocycle.isComonHom_smulAlt (c : InvertibleCocycle C) (hc : c.IsCocomm) :
    let := c.hopfA.toComonObj
    let := c.hopfH.toComonObj
    IsComonHom c.smulAlt := by
  let := c.hopfA.toComonObj; let := c.hopfH.toComonObj; have := c.isComonHom_pi
  have : IsComonHom (c.pi.hom ▷ c.H) := isComonHom_whiskerRight c.pi.hom c.H
  have : IsComonHom c.gamma'H := by
    change let := c.toHopfBrace.hopf₁.toComonObj; IsComonHom c.toHopfBrace.gamma'
    exact c.toHopfBrace.isComonHom_gamma' hc
  have hcomp : IsComonHom ((c.pi.hom ▷ c.H) ≫ c.gamma'H) := inferInstance
  rw [← c.toHopfBrace_gamma'_comp_pi, c.toHopfBrace_gamma']
  exact hcomp

/-- The trivial action `(hopfToIC A).smul` associated to any Hopf algebra `A : Hopf C` is a
coalgebra morphism without requiring cocommutativity. -/
lemma hopfToIC_isComonHom_smul (A : Hopf C) :
    let := A.hopf.toComonObj
    IsComonHom (M := A.X ⊗ A.X) (N := A.X) (hopfToIC A).smul := by
  let := A.hopf.toComonObj; let := ComonObj.instTensorUnit C
  have : IsComonHom ε[A.X] := isComonHom_counit A.X
  have : IsComonHom (ε[A.X] ▷ A.X) := isComonHom_whiskerRight ε[A.X] A.X
  have : IsComonHom (λ_ A.X).hom := isComonHom_leftUnitor_hom A.X
  have h : IsComonHom ((ε[A.X] ▷ A.X) ≫ (λ_ A.X).hom) := inferInstance
  rw [hopfToIC_smul]; exact h

/-- The alternative action `(hopfToIC A).smulAlt` associated to any Hopf algebra `A : Hopf C`
equals the left adjoint action `μ_A ∘ (μ_A ⊗ λ_A) ∘ (A ⊗ c_{A,A}) ∘ (δ_A ⊗ A)`. -/
lemma hopfToIC_smulAlt (A : Hopf C) :
    let := A.hopf
    (hopfToIC A).smulAlt =
      Δ[A.X] ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ (A.X ◁ (β_ A.X A.X).hom) ≫
        (α_ A.X A.X A.X).inv ≫ (μ[A.X] ⊗ₘ 𝒮[A.X]) ≫ μ[A.X] := by
  let := A.hopf
  rw [← InvertibleCocycle.toHopfBrace_gamma'_comp_pi (hopfToIC A), HopfBrace.gamma'_def]
  change (𝟙 A.X ▷ A.X) ≫ (Δ[A.X] ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ (A.X ◁ (β_ A.X A.X).hom) ≫
      (α_ A.X A.X A.X).inv ≫ ((hopfToIC A).hopfPi.mul ⊗ₘ 𝒮[A.X]) ≫ μ[A.X]) = _
  rw [id_whiskerRight, Category.id_comp, InvertibleCocycle.hopfPi_mul]
  change Δ[A.X] ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ (A.X ◁ (β_ A.X A.X).hom) ≫
      (α_ A.X A.X A.X).inv ≫ (((𝟙 A.X ⊗ₘ 𝟙 A.X) ≫ μ[A.X] ≫ 𝟙 A.X) ⊗ₘ 𝒮[A.X]) ≫ μ[A.X] = _
  rw [id_tensorHom_id, Category.id_comp, Category.comp_id]

end CocommutativeAndTrivial

end Papers.arxiv_2311_05233
