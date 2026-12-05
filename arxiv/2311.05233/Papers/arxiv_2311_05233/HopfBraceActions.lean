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

public import Papers.arxiv_2311_05233.HopfBrace
import PaperLib.CategoryTheory.Monoidal.Convolution

/-!
# Module-Algebra Structures and Cocommutative Actions for Hopf Braces

Formalizes the remaining Section 2 Hopf brace properties of `arXiv:2311.05233`:
- `(H₁, Γ_{H₁})` as a left `H₂`-module algebra (`AGV` Lemma 1.8 / Remark 1.9);
- the alternative Hopf brace compatibility identity and reconstruction `iii-eq1` via `Γ'_{H₁}`;
- `(H₁, Γ'_{H₁})` as a left `H₂`-module algebra (`BRZ1` Theorem 6.4);
- cocommutative Remark `dphi`: `Γ_{H₁}` and `Γ'_{H₁}` are coalgebra morphisms when `ℍ` is
  cocommutative.

## Main declarations
- `HopfBrace.isModuleAlgebra_gamma`: `(H₁, Γ_{H₁})` is a left `H₂`-module algebra.
- `HopfBrace.compat_rhs_eq_alt`, `HopfBrace.brace_compat_alt`, `HopfBrace.mul₂_eq_gamma'`:
  alternative compatibility and reconstruction `iii-eq1`.
- `HopfBrace.gamma'_mul_smul`, `HopfBrace.gamma'ModObj`, `HopfBrace.isModuleAlgebra_gamma'`:
  `(H₁, Γ'_{H₁})` as a left `H₂`-module algebra.
- `HopfBrace.isComonHom_gamma`, `HopfBrace.isComonHom_gamma'`: cocommutative remark `dphi`.

## Source correspondence
- `main.tex` Section 2, lines 396–429 (`eb2`, `iii-eq1`, `dphi`).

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

private lemma conv_mul_right_cancel_of_isComonHom {M H : C} [ComonObj M] [HopfObj H]
    (f : M ⟶ H) [IsComonHom f] {g₁ g₂ : M ⟶ H}
    (h : Δ[M] ≫ (g₁ ⊗ₘ f) ≫ μ[H] = Δ[M] ≫ (g₂ ⊗ₘ f) ≫ μ[H]) : g₁ = g₂ := by
  let w : (Conv M H)ˣ := Units.map (Conv.mapLeft f H) (Conv.unitOfHopfObj H)
  have hw_val : (w : Conv M H) = Conv.ofHom f := by
    apply Conv.ext
    change Conv.asHom (Conv.mapLeft f H (Conv.unitOfHopfObj H).val) = f
    rw [Conv.asHom_mapLeft]
    exact Category.comp_id _
  have hmul : Conv.ofHom g₁ * (w : Conv M H) = Conv.ofHom g₂ * (w : Conv M H) := by
    rw [hw_val]
    apply Conv.ext
    simpa only [Conv.asHom_mul_eq_tensorHom, Conv.asHom_ofHom] using h
  have hg := congrArg Conv.asHom (w.isUnit.mul_right_cancel hmul)
  simpa only [Conv.asHom_ofHom] using hg

private lemma tensorμ_inner_assoc_bridge (A B C₁ D E : C) :
    ((α_ A B C₁).hom ▷ (D ⊗ E)) ≫ (α_ A (B ⊗ C₁) (D ⊗ E)).hom ≫
        (A ◁ tensorμ B C₁ D E) ≫ (α_ A (B ⊗ D) (C₁ ⊗ E)).inv =
      tensorμ (A ⊗ B) C₁ D E ≫ ((α_ A B D).hom ▷ (C₁ ⊗ E)) := by
  have hmid :
      (A ◁ (B ◁ ((β_ C₁ D).hom ▷ E))) =
        (α_ A B ((C₁ ⊗ D) ⊗ E)).inv ≫ ((A ⊗ B) ◁ ((β_ C₁ D).hom ▷ E)) ≫
          (α_ A B ((D ⊗ C₁) ⊗ E)).hom := by
    rw [Iso.eq_inv_comp, associator_naturality_right]
  have hL :
      ((α_ A B C₁).hom ▷ (D ⊗ E)) ≫ (α_ A (B ⊗ C₁) (D ⊗ E)).hom ≫
          (A ◁ (α_ B C₁ (D ⊗ E)).hom) ≫ (A ◁ (B ◁ (α_ C₁ D E).inv)) ≫
          (α_ A B ((C₁ ⊗ D) ⊗ E)).inv =
        (α_ (A ⊗ B) C₁ (D ⊗ E)).hom ≫ ((A ⊗ B) ◁ (α_ C₁ D E).inv) := by
    monoidal
  have hR :
      (α_ A B ((D ⊗ C₁) ⊗ E)).hom ≫ (A ◁ (B ◁ (α_ D C₁ E).hom)) ≫
          (A ◁ (α_ B D (C₁ ⊗ E)).inv) ≫ (α_ A (B ⊗ D) (C₁ ⊗ E)).inv =
        ((A ⊗ B) ◁ (α_ D C₁ E).hom) ≫ (α_ (A ⊗ B) D (C₁ ⊗ E)).inv ≫
          ((α_ A B D).hom ▷ (C₁ ⊗ E)) := by
    monoidal
  dsimp only [tensorμ]
  simp only [whiskerLeft_comp, Category.assoc, hmid]
  rw [reassoc_of% hL]
  slice_lhs 4 7 => rw [hR]

/-- Associativity-braiding bridge commuting `Δ[X]` past `tensorμ` on double tensor copies. -/
lemma comul_tensorμ_double_bridge (X : C) [ComonObj X] :
    Δ[X] ▷ (X ⊗ X) ≫ (α_ X X (X ⊗ X)).hom ≫ (X ◁ (Δ[X] ▷ (X ⊗ X))) ≫
        (X ◁ tensorμ X X X X) ≫ (α_ X (X ⊗ X) (X ⊗ X)).inv =
      Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ ((Δ[X] ▷ X ≫ (α_ X X X).hom) ▷ (X ⊗ X)) := by
  have hnat :
      ((Δ[X] ▷ X) ▷ (X ⊗ X)) ≫ tensorμ (X ⊗ X) X X X =
        tensorμ X X X X ≫ ((Δ[X] ▷ X) ▷ (X ⊗ X)) := by
    have h := tensorμ_natural_left Δ[X] (𝟙 X) X X
    rw [tensorHom_id, id_whiskerRight, tensorHom_id] at h
    exact h
  calc
    Δ[X] ▷ (X ⊗ X) ≫ (α_ X X (X ⊗ X)).hom ≫ (X ◁ (Δ[X] ▷ (X ⊗ X))) ≫
        (X ◁ tensorμ X X X X) ≫ (α_ X (X ⊗ X) (X ⊗ X)).inv =
      ((Δ[X] ≫ (X ◁ Δ[X])) ▷ (X ⊗ X)) ≫ (α_ X (X ⊗ X) (X ⊗ X)).hom ≫
        (X ◁ tensorμ X X X X) ≫ (α_ X (X ⊗ X) (X ⊗ X)).inv := by
      rw [comp_whiskerRight_assoc, associator_naturality_middle_assoc]
    _ = Δ[X] ▷ (X ⊗ X) ≫ ((Δ[X] ▷ X) ▷ (X ⊗ X)) ≫ ((α_ X X X).hom ▷ (X ⊗ X)) ≫
          (α_ X (X ⊗ X) (X ⊗ X)).hom ≫ (X ◁ tensorμ X X X X) ≫
          (α_ X (X ⊗ X) (X ⊗ X)).inv := by
      rw [ComonObj.comul_assoc]
      simp only [comp_whiskerRight, Category.assoc]
    _ = Δ[X] ▷ (X ⊗ X) ≫ ((Δ[X] ▷ X) ▷ (X ⊗ X)) ≫ tensorμ (X ⊗ X) X X X ≫
          ((α_ X X X).hom ▷ (X ⊗ X)) := by
      slice_lhs 3 6 => rw [tensorμ_inner_assoc_bridge]
    _ = Δ[X] ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ ((Δ[X] ▷ X ≫ (α_ X X X).hom) ▷ (X ⊗ X)) := by
      slice_lhs 2 3 => rw [hnat]
      rw [comp_whiskerRight, Category.assoc]

private lemma tensorμ_assoc_braid (A B C₁ D E : C) :
    ((α_ A B C₁).hom ▷ (D ⊗ E)) ≫ tensorμ A (B ⊗ C₁) D E ≫
        ((A ⊗ D) ◁ (α_ B C₁ E).hom) ≫ (α_ (A ⊗ D) B (C₁ ⊗ E)).inv =
      tensorμ (A ⊗ B) C₁ D E ≫
        (((α_ A B D).hom ≫ (A ◁ (β_ B D).hom) ≫ (α_ A D B).inv) ▷ (C₁ ⊗ E)) := by
  have hm1 :
      (A ◁ ((B ◁ (β_ C₁ D).hom) ▷ E)) =
        (A ◁ (α_ B (C₁ ⊗ D) E).hom) ≫
          (α_ A B ((C₁ ⊗ D) ⊗ E)).inv ≫
            ((A ⊗ B) ◁ ((β_ C₁ D).hom ▷ E)) ≫
              (α_ A B ((D ⊗ C₁) ⊗ E)).hom ≫
                (A ◁ (α_ B (D ⊗ C₁) E).inv) := by
    have h1 : (B ◁ (β_ C₁ D).hom) ▷ E =
        (α_ B (C₁ ⊗ D) E).hom ≫ (B ◁ ((β_ C₁ D).hom ▷ E)) ≫ (α_ B (D ⊗ C₁) E).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, associator_naturality_middle]
    have h2 : A ◁ (B ◁ ((β_ C₁ D).hom ▷ E)) =
        (α_ A B ((C₁ ⊗ D) ⊗ E)).inv ≫ ((A ⊗ B) ◁ ((β_ C₁ D).hom ▷ E)) ≫
          (α_ A B ((D ⊗ C₁) ⊗ E)).hom := by
      rw [Iso.eq_inv_comp, associator_naturality_right]
    rw [h1]
    simp only [whiskerLeft_comp, Category.assoc, h2]
  have hm2 :
      (A ◁ (((β_ B D).hom ▷ C₁) ▷ E)) =
        (A ◁ (α_ (B ⊗ D) C₁ E).hom) ≫
          (α_ A (B ⊗ D) (C₁ ⊗ E)).inv ≫
            ((A ◁ (β_ B D).hom) ▷ (C₁ ⊗ E)) ≫
              (α_ A (D ⊗ B) (C₁ ⊗ E)).hom ≫
                (A ◁ (α_ (D ⊗ B) C₁ E).inv) := by
    have h1 : ((β_ B D).hom ▷ C₁) ▷ E =
        (α_ (B ⊗ D) C₁ E).hom ≫ ((β_ B D).hom ▷ (C₁ ⊗ E)) ≫ (α_ (D ⊗ B) C₁ E).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, associator_naturality_left]
    have h2 : A ◁ ((β_ B D).hom ▷ (C₁ ⊗ E)) =
        (α_ A (B ⊗ D) (C₁ ⊗ E)).inv ≫ ((A ◁ (β_ B D).hom) ▷ (C₁ ⊗ E)) ≫
          (α_ A (D ⊗ B) (C₁ ⊗ E)).hom := by
      rw [Iso.eq_inv_comp, associator_naturality_middle]
    rw [h1]
    simp only [whiskerLeft_comp, Category.assoc, h2]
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
      rw [reassoc_of% hnatL.symm]
      simp only [comp_whiskerRight]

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
        rw [h]
        simp only [Category.assoc]
  have hw_ex :
      (((α_ A B D).hom ≫ (A ◁ (β_ B D).hom) ≫ (α_ A D B).inv) ▷ (C₁ ⊗ E)) ≫
          (α_ (A ⊗ D) B (C₁ ⊗ E)).hom ≫ ((A ⊗ D) ◁ (B ◁ (β_ C₁ E).hom)) =
        (((A ⊗ B) ⊗ D) ◁ (β_ C₁ E).hom) ≫
          (((α_ A B D).hom ≫ (A ◁ (β_ B D).hom) ≫ (α_ A D B).inv) ▷ (E ⊗ C₁)) ≫
          (α_ (A ⊗ D) B (E ⊗ C₁)).hom := by
    have ha :
        (α_ (A ⊗ D) B (C₁ ⊗ E)).hom ≫ ((A ⊗ D) ◁ (B ◁ (β_ C₁ E).hom)) =
          (((A ⊗ D) ⊗ B) ◁ (β_ C₁ E).hom) ≫ (α_ (A ⊗ D) B (E ⊗ C₁)).hom :=
      (associator_naturality_right (A ⊗ D) B (β_ C₁ E).hom).symm
    rw [ha, ← whisker_exchange_assoc]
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
    rw [hR_rew]
    simp only [Category.assoc]
    rw [reassoc_of% hw_ex]
    dsimp only [tensorμ]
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
    rw [h1]
    simp only [comp_whiskerRight, Category.assoc, h2]
  have hMid :
      (α_ (A ⊗ B) D (E ⊗ C₁)).hom ≫ ((A ⊗ B) ◁ (α_ D E C₁).inv) ≫
          (α_ (A ⊗ B) (D ⊗ E) C₁).inv ≫ ((α_ A B (D ⊗ E)).hom ▷ C₁) ≫
          ((A ◁ (α_ B D E).inv) ▷ C₁) ≫ ((α_ A (B ⊗ D) E).inv ▷ C₁) ≫
          (α_ (A ⊗ (B ⊗ D)) E C₁).hom =
        ((α_ A B D).hom ▷ (E ⊗ C₁)) := by
    monoidal
  have hTail :
      (α_ (A ⊗ (D ⊗ B)) E C₁).inv ≫ ((α_ A (D ⊗ B) E).hom ▷ C₁) ≫
          ((A ◁ (α_ D B E).hom) ▷ C₁) ≫ ((α_ A D (B ⊗ E)).inv ▷ C₁) ≫
          (α_ (A ⊗ D) (B ⊗ E) C₁).hom =
        ((α_ A D B).inv ▷ (E ⊗ C₁)) ≫ (α_ (A ⊗ D) B (E ⊗ C₁)).hom ≫
          ((A ⊗ D) ◁ (α_ B E C₁).inv) := by
    monoidal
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

private lemma tensorμ_proj_left_braid (A₁ A₂ B₁ B₂ C₁ : C) :
    (tensorμ A₁ A₂ B₁ B₂ ▷ C₁) ≫ (α_ (A₁ ⊗ B₁) (A₂ ⊗ B₂) C₁).hom ≫
        ((A₁ ⊗ B₁) ◁ (β_ (A₂ ⊗ B₂) C₁).hom) ≫ (α_ (A₁ ⊗ B₁) C₁ (A₂ ⊗ B₂)).inv ≫
        ((α_ A₁ B₁ C₁).hom ▷ (A₂ ⊗ B₂)) =
      (α_ (A₁ ⊗ A₂) (B₁ ⊗ B₂) C₁).hom ≫
        ((A₁ ⊗ A₂) ◁ ((α_ B₁ B₂ C₁).hom ≫ (B₁ ◁ (β_ B₂ C₁).hom) ≫ (α_ B₁ C₁ B₂).inv)) ≫
        tensorμ A₁ A₂ (B₁ ⊗ C₁) B₂ := by
  have hmL1 :
      (A₁ ◁ ((β_ A₂ B₁).hom ▷ B₂)) ▷ C₁ =
        ((α_ A₁ (A₂ ⊗ B₁) B₂).inv ▷ C₁) ≫ (α_ (A₁ ⊗ (A₂ ⊗ B₁)) B₂ C₁).hom ≫
          ((A₁ ◁ (β_ A₂ B₁).hom) ▷ (B₂ ⊗ C₁)) ≫ (α_ (A₁ ⊗ (B₁ ⊗ A₂)) B₂ C₁).inv ≫
          ((α_ A₁ (B₁ ⊗ A₂) B₂).hom ▷ C₁) := by
    have ha : A₁ ◁ ((β_ A₂ B₁).hom ▷ B₂) =
        (α_ A₁ (A₂ ⊗ B₁) B₂).inv ≫ ((A₁ ◁ (β_ A₂ B₁).hom) ▷ B₂) ≫
          (α_ A₁ (B₁ ⊗ A₂) B₂).hom := by
      rw [Iso.eq_inv_comp, associator_naturality_middle]
    have hb : ((A₁ ◁ (β_ A₂ B₁).hom) ▷ B₂) ▷ C₁ =
        (α_ (A₁ ⊗ (A₂ ⊗ B₁)) B₂ C₁).hom ≫ ((A₁ ◁ (β_ A₂ B₁).hom) ▷ (B₂ ⊗ C₁)) ≫
          (α_ (A₁ ⊗ (B₁ ⊗ A₂)) B₂ C₁).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, associator_naturality_left]
    rw [ha]
    simp only [comp_whiskerRight, Category.assoc, hb]
  have hmL2 :
      (A₁ ⊗ B₁) ◁ (A₂ ◁ (β_ B₂ C₁).hom) =
        (α_ (A₁ ⊗ B₁) A₂ (B₂ ⊗ C₁)).inv ≫ (((A₁ ⊗ B₁) ⊗ A₂) ◁ (β_ B₂ C₁).hom) ≫
          (α_ (A₁ ⊗ B₁) A₂ (C₁ ⊗ B₂)).hom := by
    rw [Iso.eq_inv_comp, associator_naturality_right]
  have hSwap :
      ((A₁ ◁ (β_ A₂ B₁).hom) ▷ (B₂ ⊗ C₁)) ≫ ((α_ A₁ B₁ A₂).inv ▷ (B₂ ⊗ C₁)) ≫
          (((A₁ ⊗ B₁) ⊗ A₂) ◁ (β_ B₂ C₁).hom) =
        ((α_ A₁ A₂ B₁).inv ▷ (B₂ ⊗ C₁)) ≫ (((A₁ ⊗ A₂) ⊗ B₁) ◁ (β_ B₂ C₁).hom) ≫
          ((α_ A₁ A₂ B₁).hom ▷ (C₁ ⊗ B₂)) ≫
          ((A₁ ◁ (β_ A₂ B₁).hom) ▷ (C₁ ⊗ B₂)) ≫ ((α_ A₁ B₁ A₂).inv ▷ (C₁ ⊗ B₂)) := by
    have h1 :
        ((A₁ ◁ (β_ A₂ B₁).hom) ▷ (B₂ ⊗ C₁)) ≫ ((α_ A₁ B₁ A₂).inv ▷ (B₂ ⊗ C₁)) =
          ((α_ A₁ A₂ B₁).inv ▷ (B₂ ⊗ C₁)) ≫
            (((α_ A₁ A₂ B₁).hom ≫ (A₁ ◁ (β_ A₂ B₁).hom) ≫ (α_ A₁ B₁ A₂).inv) ▷ (B₂ ⊗ C₁)) := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, ← Category.assoc, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp]
    have h2 :
        (((α_ A₁ A₂ B₁).hom ≫ (A₁ ◁ (β_ A₂ B₁).hom) ≫ (α_ A₁ B₁ A₂).inv) ▷ (B₂ ⊗ C₁)) ≫
            (((A₁ ⊗ B₁) ⊗ A₂) ◁ (β_ B₂ C₁).hom) =
          (((A₁ ⊗ A₂) ⊗ B₁) ◁ (β_ B₂ C₁).hom) ≫
            (((α_ A₁ A₂ B₁).hom ≫ (A₁ ◁ (β_ A₂ B₁).hom) ≫ (α_ A₁ B₁ A₂).inv) ▷ (C₁ ⊗ B₂)) := by
      rw [← whisker_exchange]
    rw [reassoc_of% h1, h2]
    simp only [comp_whiskerRight]
  have hmR0 :
      (A₁ ⊗ A₂) ◁ (B₁ ◁ (β_ B₂ C₁).hom) =
        (α_ (A₁ ⊗ A₂) B₁ (B₂ ⊗ C₁)).inv ≫ (((A₁ ⊗ A₂) ⊗ B₁) ◁ (β_ B₂ C₁).hom) ≫
          (α_ (A₁ ⊗ A₂) B₁ (C₁ ⊗ B₂)).hom := by
    rw [Iso.eq_inv_comp, associator_naturality_right]
  have hmR1 :
      A₁ ◁ (((β_ A₂ B₁).hom ▷ C₁) ▷ B₂) =
        (A₁ ◁ (α_ (A₂ ⊗ B₁) C₁ B₂).hom) ≫ (α_ A₁ (A₂ ⊗ B₁) (C₁ ⊗ B₂)).inv ≫
          ((A₁ ◁ (β_ A₂ B₁).hom) ▷ (C₁ ⊗ B₂)) ≫ (α_ A₁ (B₁ ⊗ A₂) (C₁ ⊗ B₂)).hom ≫
          (A₁ ◁ (α_ (B₁ ⊗ A₂) C₁ B₂).inv) := by
    have ha : ((β_ A₂ B₁).hom ▷ C₁) ▷ B₂ =
        (α_ (A₂ ⊗ B₁) C₁ B₂).hom ≫ ((β_ A₂ B₁).hom ▷ (C₁ ⊗ B₂)) ≫
          (α_ (B₁ ⊗ A₂) C₁ B₂).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, associator_naturality_left]
    have hb : A₁ ◁ ((β_ A₂ B₁).hom ▷ (C₁ ⊗ B₂)) =
        (α_ A₁ (A₂ ⊗ B₁) (C₁ ⊗ B₂)).inv ≫ ((A₁ ◁ (β_ A₂ B₁).hom) ▷ (C₁ ⊗ B₂)) ≫
          (α_ A₁ (B₁ ⊗ A₂) (C₁ ⊗ B₂)).hom := by
      rw [Iso.eq_inv_comp, associator_naturality_middle]
    rw [ha]
    simp only [whiskerLeft_comp, Category.assoc, hb]
  have hmR2 :
      A₁ ◁ ((B₁ ◁ (β_ A₂ C₁).hom) ▷ B₂) =
        (A₁ ◁ (α_ B₁ (A₂ ⊗ C₁) B₂).hom) ≫ (α_ A₁ B₁ ((A₂ ⊗ C₁) ⊗ B₂)).inv ≫
          ((A₁ ⊗ B₁) ◁ ((β_ A₂ C₁).hom ▷ B₂)) ≫ (α_ A₁ B₁ ((C₁ ⊗ A₂) ⊗ B₂)).hom ≫
          (A₁ ◁ (α_ B₁ (C₁ ⊗ A₂) B₂).inv) := by
    have ha : (B₁ ◁ (β_ A₂ C₁).hom) ▷ B₂ =
        (α_ B₁ (A₂ ⊗ C₁) B₂).hom ≫ (B₁ ◁ ((β_ A₂ C₁).hom ▷ B₂)) ≫
          (α_ B₁ (C₁ ⊗ A₂) B₂).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, associator_naturality_middle]
    have hb : A₁ ◁ (B₁ ◁ ((β_ A₂ C₁).hom ▷ B₂)) =
        (α_ A₁ B₁ ((A₂ ⊗ C₁) ⊗ B₂)).inv ≫ ((A₁ ⊗ B₁) ◁ ((β_ A₂ C₁).hom ▷ B₂)) ≫
          (α_ A₁ B₁ ((C₁ ⊗ A₂) ⊗ B₂)).hom := by
      rw [Iso.eq_inv_comp, associator_naturality_right]
    rw [ha]
    simp only [whiskerLeft_comp, Category.assoc, hb]
  have hSwapM :
      (α_ (A₁ ⊗ (B₁ ⊗ A₂)) B₂ C₁).inv ≫ ((α_ A₁ (B₁ ⊗ A₂) B₂).hom ▷ C₁) ≫
          ((A₁ ◁ (α_ B₁ A₂ B₂).hom) ▷ C₁) ≫ ((α_ A₁ B₁ (A₂ ⊗ B₂)).inv ▷ C₁) ≫
          (α_ (A₁ ⊗ B₁) (A₂ ⊗ B₂) C₁).hom ≫ ((A₁ ⊗ B₁) ◁ (α_ A₂ B₂ C₁).hom) ≫
          (α_ (A₁ ⊗ B₁) A₂ (B₂ ⊗ C₁)).inv =
        (α_ A₁ B₁ A₂).inv ▷ (B₂ ⊗ C₁) := by
    monoidal
  have hPre :
      ((α_ A₁ A₂ (B₁ ⊗ B₂)).hom ▷ C₁) ≫ ((A₁ ◁ (α_ A₂ B₁ B₂).inv) ▷ C₁) ≫
          ((α_ A₁ (A₂ ⊗ B₁) B₂).inv ▷ C₁) ≫ (α_ (A₁ ⊗ (A₂ ⊗ B₁)) B₂ C₁).hom ≫
          ((α_ A₁ A₂ B₁).inv ▷ (B₂ ⊗ C₁)) =
        (α_ (A₁ ⊗ A₂) (B₁ ⊗ B₂) C₁).hom ≫ ((A₁ ⊗ A₂) ◁ (α_ B₁ B₂ C₁).hom) ≫
          (α_ (A₁ ⊗ A₂) B₁ (B₂ ⊗ C₁)).inv := by
    monoidal
  have hMid1 :
      (α_ A₁ A₂ B₁).hom ▷ (C₁ ⊗ B₂) =
        (α_ (A₁ ⊗ A₂) B₁ (C₁ ⊗ B₂)).hom ≫ ((A₁ ⊗ A₂) ◁ (α_ B₁ C₁ B₂).inv) ≫
          (α_ A₁ A₂ ((B₁ ⊗ C₁) ⊗ B₂)).hom ≫ (A₁ ◁ (α_ A₂ (B₁ ⊗ C₁) B₂).inv) ≫
          (A₁ ◁ ((α_ A₂ B₁ C₁).inv ▷ B₂)) ≫ (A₁ ◁ (α_ (A₂ ⊗ B₁) C₁ B₂).hom) ≫
          (α_ A₁ (A₂ ⊗ B₁) (C₁ ⊗ B₂)).inv := by
    monoidal
  have hMid2 :
      ((α_ A₁ B₁ A₂).inv ▷ (C₁ ⊗ B₂)) ≫ (α_ (A₁ ⊗ B₁) A₂ (C₁ ⊗ B₂)).hom ≫
          ((A₁ ⊗ B₁) ◁ (α_ A₂ C₁ B₂).inv) =
        (α_ A₁ (B₁ ⊗ A₂) (C₁ ⊗ B₂)).hom ≫ (A₁ ◁ (α_ (B₁ ⊗ A₂) C₁ B₂).inv) ≫
          (A₁ ◁ ((α_ B₁ A₂ C₁).hom ▷ B₂)) ≫ (A₁ ◁ (α_ B₁ (A₂ ⊗ C₁) B₂).hom) ≫
          (α_ A₁ B₁ ((A₂ ⊗ C₁) ⊗ B₂)).inv := by
    monoidal
  have hSuf :
      ((A₁ ⊗ B₁) ◁ (α_ C₁ A₂ B₂).hom) ≫ (α_ (A₁ ⊗ B₁) C₁ (A₂ ⊗ B₂)).inv ≫
          ((α_ A₁ B₁ C₁).hom ▷ (A₂ ⊗ B₂)) =
        (α_ A₁ B₁ ((C₁ ⊗ A₂) ⊗ B₂)).hom ≫ (A₁ ◁ (α_ B₁ (C₁ ⊗ A₂) B₂).inv) ≫
          (A₁ ◁ ((α_ B₁ C₁ A₂).inv ▷ B₂)) ≫ (A₁ ◁ (α_ (B₁ ⊗ C₁) A₂ B₂).hom) ≫
          (α_ A₁ (B₁ ⊗ C₁) (A₂ ⊗ B₂)).inv := by
    monoidal
  dsimp only [tensorμ]
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, hmL1, hmL2, hmR0, hmR1, hmR2]
  slice_lhs 6 12 => rw [hSwapM]
  slice_lhs 5 7 => rw [hSwap]
  slice_lhs 1 5 => rw [hPre]
  slice_lhs 5 5 => rw [hMid1]
  slice_lhs 13 15 => rw [hMid2]
  slice_lhs 19 21 => rw [hSuf]

private lemma comul_tensor_proj_left_bridge (X : C) [ComonObj X] :
    Δ[X ⊗ X] ▷ X ≫ (α_ (X ⊗ X) (X ⊗ X) X).hom ≫
        ((X ⊗ X) ◁ (β_ (X ⊗ X) X).hom) ≫ (α_ (X ⊗ X) X (X ⊗ X)).inv ≫
        ((α_ X X X).hom ▷ (X ⊗ X)) =
      (α_ X X X).hom ≫ Δ[X] ▷ (X ⊗ X) ≫
        ((X ⊗ X) ◁ (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ (X ◁ (β_ X X).hom) ≫ (α_ X X X).inv)) ≫
        tensorμ X X (X ⊗ X) X := by
  have hL :
      ((Δ[X] ⊗ₘ Δ[X]) ▷ X) ≫ (α_ (X ⊗ X) (X ⊗ X) X).hom =
        (α_ X X X).hom ≫ Δ[X] ▷ (X ⊗ X) ≫ ((X ⊗ X) ◁ (Δ[X] ▷ X)) := by
    rw [tensorHom_def, comp_whiskerRight_assoc, associator_naturality_middle,
      ← associator_naturality_left_assoc]
  rw [Comon.tensorObj_comul, comp_whiskerRight, Category.assoc]
  slice_lhs 2 6 => exact tensorμ_proj_left_braid X X X X X
  rw [reassoc_of% hL, ← whiskerLeft_comp_assoc]

end Helpers

namespace HopfBrace

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Equivalence of the two right-hand expressions in the Hopf brace compatibility condition. -/
lemma compat_rhs_eq_alt (ℍ : HopfBrace C) :
    ℍ.comul ▷ (ℍ.X ⊗ ℍ.X) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.mul₂ ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁ =
      ℍ.comul ▷ (ℍ.X ⊗ ℍ.X) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
        (ℍ.gamma' ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁ := by
  let := ℍ.hopf₁.toComonObj
  have hm1 :
      ((ℍ.mul₂ ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁) =
        ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom)) ≫
          (α_ (ℍ.X ⊗ ℍ.X) ℍ.X (ℍ.X ⊗ ℍ.X)).inv ≫
          ((((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁) ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) := by
    have hsplit :
        ℍ.mul₂ ⊗ₘ ℍ.gamma =
          ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom)) ≫
            (ℍ.mul₂ ▷ (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X))) ≫
            (ℍ.X ◁ (ℍ.antipode₁ ▷ (ℍ.X ⊗ ℍ.X))) ≫
            (ℍ.X ◁ (ℍ.X ◁ ℍ.mul₂)) ≫ (ℍ.X ◁ ℍ.mul₁) := by
      calc
        ℍ.mul₂ ⊗ₘ ℍ.gamma =
            (𝟙 (ℍ.X ⊗ ℍ.X) ≫ ℍ.mul₂) ⊗ₘ
              ((ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom) ≫
                ((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁)) := by
          rw [HopfBrace.gamma_def, Category.id_comp, Category.assoc]
        _ = ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom)) ≫
              (ℍ.mul₂ ⊗ₘ ((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁)) := by
          rw [← tensorHom_comp_tensorHom, id_tensorHom]
        _ = ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom)) ≫
              (ℍ.mul₂ ▷ (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X))) ≫
              (ℍ.X ◁ (ℍ.antipode₁ ▷ (ℍ.X ⊗ ℍ.X))) ≫
              (ℍ.X ◁ (ℍ.X ◁ ℍ.mul₂)) ≫ (ℍ.X ◁ ℍ.mul₁) := by
          rw [tensorHom_def, tensorHom_def]
          simp only [whiskerLeft_comp, Category.assoc]
    have hma :
        (ℍ.X ◁ ℍ.mul₁) ≫ ℍ.mul₁ = (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.mul₁ ▷ ℍ.X) ≫ ℍ.mul₁ := by
      rw [Iso.eq_inv_comp, ℍ.hopf₁.mul_assoc]
    have ha1 :
        (ℍ.X ◁ (ℍ.X ◁ ℍ.mul₂)) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv =
          (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).inv ≫ ((ℍ.X ⊗ ℍ.X) ◁ ℍ.mul₂) := by
      rw [associator_inv_naturality_right]
    have ha2 :
        (ℍ.X ◁ (ℍ.antipode₁ ▷ (ℍ.X ⊗ ℍ.X))) ≫ (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).inv =
          (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).inv ≫ ((ℍ.X ◁ ℍ.antipode₁) ▷ (ℍ.X ⊗ ℍ.X)) := by
      rw [associator_inv_naturality_middle]
    have ha3 :
        (ℍ.mul₂ ▷ (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X))) ≫ (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).inv =
          (α_ (ℍ.X ⊗ ℍ.X) ℍ.X (ℍ.X ⊗ ℍ.X)).inv ≫ ((ℍ.mul₂ ▷ ℍ.X) ▷ (ℍ.X ⊗ ℍ.X)) := by
      rw [associator_inv_naturality_left]
    have hprod :
        ((ℍ.mul₂ ▷ ℍ.X) ▷ (ℍ.X ⊗ ℍ.X)) ≫ ((ℍ.X ◁ ℍ.antipode₁) ▷ (ℍ.X ⊗ ℍ.X)) ≫
            ((ℍ.X ⊗ ℍ.X) ◁ ℍ.mul₂) ≫ (ℍ.mul₁ ▷ ℍ.X) =
          (((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁) ⊗ₘ ℍ.mul₂) := by
      calc
        ((ℍ.mul₂ ▷ ℍ.X) ▷ (ℍ.X ⊗ ℍ.X)) ≫ ((ℍ.X ◁ ℍ.antipode₁) ▷ (ℍ.X ⊗ ℍ.X)) ≫
            ((ℍ.X ⊗ ℍ.X) ◁ ℍ.mul₂) ≫ (ℍ.mul₁ ▷ ℍ.X) =
          (((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ▷ (ℍ.X ⊗ ℍ.X)) ≫ ((ℍ.X ⊗ ℍ.X) ◁ ℍ.mul₂)) ≫
            (ℍ.mul₁ ▷ ℍ.X) := by
          rw [← comp_whiskerRight_assoc, ← tensorHom_def]; simp only [Category.assoc]
        _ = ((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ⊗ₘ ℍ.mul₂) ≫ (ℍ.mul₁ ▷ ℍ.X) := by
          rw [← tensorHom_def]
        _ = (((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁) ⊗ₘ ℍ.mul₂) := by
          rw [← tensorHom_id ℍ.mul₁ ℍ.X, tensorHom_comp_tensorHom, Category.comp_id]
    rw [hsplit]
    simp only [Category.assoc, hma]
    rw [reassoc_of% ha1, reassoc_of% ha2, reassoc_of% ha3]
    slice_lhs 3 6 => rw [hprod]
  have hm2 :
      ((Δ[ℍ.X] ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
            (α_ ℍ.X ℍ.X ℍ.X).inv) ▷ (ℍ.X ⊗ ℍ.X)) ≫
          (((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁) ⊗ₘ ℍ.mul₂) =
        (ℍ.gamma' ⊗ₘ ℍ.mul₂) := by
    rw [← tensorHom_id _ (ℍ.X ⊗ ℍ.X), tensorHom_comp_tensorHom, Category.id_comp]
    congr 1
    simp only [Category.assoc]
    exact (HopfBrace.gamma'_def ℍ).symm
  rw [hm1]
  slice_lhs 1 4 => exact tensorμ_comul_right_eq_left ℍ.X
  simp only [Category.assoc]
  rw [reassoc_of% hm2]

/-- Alternative form of the Hopf brace compatibility identity. -/
lemma brace_compat_alt (ℍ : HopfBrace C) :
    ℍ.X ◁ ℍ.mul₁ ≫ ℍ.mul₂ =
      ℍ.comul ▷ (ℍ.X ⊗ ℍ.X) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.gamma' ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁ :=
  ℍ.brace_compat_eq.trans ℍ.compat_rhs_eq_alt

/-- Reconstruction of the second multiplication `μ₂` from `μ₁` and `Γ'_{H₁}`. -/
@[reassoc]
theorem mul₂_eq_gamma' (ℍ : HopfBrace C) :
    ℍ.mul₂ =
      ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
        (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.gamma' ▷ ℍ.X) ≫ ℍ.mul₁ := by
  let := ℍ.hopf₁.toComonObj
  have hunit : (ρ_ ℍ.X).inv ≫ (ℍ.X ◁ ℍ.one₁) ≫ ℍ.mul₁ = 𝟙 ℍ.X := by
    rw [ℍ.hopf₁.mul_one, Iso.inv_hom_id]
  have h1 :
      (ℍ.X ◁ ((ρ_ ℍ.X).inv ≫ (ℍ.X ◁ ℍ.one₁))) ≫ ℍ.comul ▷ (ℍ.X ⊗ ℍ.X) =
        ℍ.comul ▷ ℍ.X ≫ ((ℍ.X ⊗ ℍ.X) ◁ (ρ_ ℍ.X).inv) ≫ ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.X ◁ ℍ.one₁)) := by
    rw [whiskerLeft_comp]
    slice_lhs 2 3 => rw [whisker_exchange]
    slice_lhs 1 2 => rw [whisker_exchange]
    simp only [Category.assoc]
  have h2 :
      ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.X ◁ ℍ.one₁)) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X =
        tensorμ ℍ.X ℍ.X ℍ.X (𝟙_ C) ≫ ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.X ◁ ℍ.one₁)) := by
    have h := tensorμ_natural_right ℍ.X ℍ.X (𝟙 ℍ.X) ℍ.one₁
    rw [id_tensorHom, whiskerLeft_id, id_tensorHom] at h
    exact h
  have h3 :
      ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.X ◁ ℍ.one₁)) ≫ (ℍ.gamma' ⊗ₘ ℍ.mul₂) =
        ((ℍ.X ⊗ ℍ.X) ◁ (ρ_ ℍ.X).hom) ≫ (ℍ.gamma' ▷ ℍ.X) := by
    rw [← id_tensorHom (ℍ.X ⊗ ℍ.X), tensorHom_comp_tensorHom, Category.id_comp, ℍ.one₁_eq_one₂,
      ℍ.hopf₂.mul_one, tensorHom_def']
  have h4 :
      ((ℍ.X ⊗ ℍ.X) ◁ (ρ_ ℍ.X).inv) ≫ tensorμ ℍ.X ℍ.X ℍ.X (𝟙_ C) ≫
          ((ℍ.X ⊗ ℍ.X) ◁ (ρ_ ℍ.X).hom) =
        (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv := by
    dsimp only [tensorμ]
    have ha : (α_ ℍ.X ℍ.X (ℍ.X ⊗ 𝟙_ C)).inv ≫ ((ℍ.X ⊗ ℍ.X) ◁ (ρ_ ℍ.X).hom) =
        (ℍ.X ◁ (ℍ.X ◁ (ρ_ ℍ.X).hom)) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv := by
      monoidal
    have hb : (α_ ℍ.X ℍ.X (𝟙_ C)).hom ≫ (ℍ.X ◁ (ρ_ ℍ.X).hom) = (ρ_ (ℍ.X ⊗ ℍ.X)).hom := by
      monoidal
    have hc : ((ℍ.X ⊗ ℍ.X) ◁ (ρ_ ℍ.X).inv) ≫ (α_ ℍ.X ℍ.X (ℍ.X ⊗ 𝟙_ C)).hom ≫
        (ℍ.X ◁ (α_ ℍ.X ℍ.X (𝟙_ C)).inv) ≫ (ℍ.X ◁ (ρ_ (ℍ.X ⊗ ℍ.X)).hom) =
        (α_ ℍ.X ℍ.X ℍ.X).hom := by
      monoidal
    simp only [Category.assoc, ha]
    slice_lhs 4 6 => rw [← whiskerLeft_comp, ← whiskerLeft_comp, hb, rightUnitor_naturality]
    rw [whiskerLeft_comp, Category.assoc]
    slice_lhs 1 4 => rw [hc]
    simp only [Category.assoc]
  calc
    ℍ.mul₂ = (ℍ.X ◁ ((ρ_ ℍ.X).inv ≫ (ℍ.X ◁ ℍ.one₁))) ≫ (ℍ.X ◁ ℍ.mul₁) ≫ ℍ.mul₂ := by
      rw [← Category.assoc (ℍ.X ◁ _), ← whiskerLeft_comp, Category.assoc, hunit, whiskerLeft_id,
        Category.id_comp]
    _ = (ℍ.X ◁ ((ρ_ ℍ.X).inv ≫ (ℍ.X ◁ ℍ.one₁))) ≫ ℍ.comul ▷ (ℍ.X ⊗ ℍ.X) ≫
          tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.gamma' ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁ := by
      rw [ℍ.brace_compat_alt]
    _ = ℍ.comul ▷ ℍ.X ≫ ((ℍ.X ⊗ ℍ.X) ◁ (ρ_ ℍ.X).inv) ≫
          (((ℍ.X ⊗ ℍ.X) ◁ (ℍ.X ◁ ℍ.one₁)) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X) ≫
          (ℍ.gamma' ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁ := by
      rw [← Category.assoc _ (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X)), h1]; simp only [Category.assoc]
    _ = ℍ.comul ▷ ℍ.X ≫ (((ℍ.X ⊗ ℍ.X) ◁ (ρ_ ℍ.X).inv) ≫ tensorμ ℍ.X ℍ.X ℍ.X (𝟙_ C) ≫
          ((ℍ.X ⊗ ℍ.X) ◁ (ρ_ ℍ.X).hom)) ≫ (ℍ.gamma' ▷ ℍ.X) ≫ ℍ.mul₁ := by
      rw [h2]; simp only [Category.assoc, reassoc_of% h3]
    _ = ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
          (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.gamma' ▷ ℍ.X) ≫ ℍ.mul₁ := by
      rw [h4]; simp only [Category.assoc]

/-- The first Hopf algebra `H₁` with left action `Γ_{H₁}` is a left `H₂`-module algebra. -/
theorem isModuleAlgebra_gamma (ℍ : HopfBrace C) :
    @IsModuleAlgebra C _ _ _ ℍ.X ℍ.X ℍ.hopf₂.toBimonObj ℍ.hopf₁.toMonObj ℍ.gammaModObj :=
  @IsModuleAlgebra.mk C _ _ _ ℍ.X ℍ.X ℍ.hopf₂.toBimonObj ℍ.hopf₁.toMonObj ℍ.gammaModObj
    (by
      let := ℍ.hopf₁
      change (ℍ.X ◁ ℍ.one₁) ≫ ℍ.gamma =
        (ρ_ ℍ.X).hom ≫ @ComonObj.counit C _ _ ℍ.X ℍ.hopf₂.toComonObj ≫ ℍ.one₁
      rw [ℍ.counit₂_eq, HopfBrace.gamma_def]
      have h1 :
          (ℍ.X ◁ ℍ.one₁) ≫ ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom =
            ℍ.comul ▷ 𝟙_ C ≫ (α_ ℍ.X ℍ.X (𝟙_ C)).hom ≫ (ℍ.X ◁ (ℍ.X ◁ ℍ.one₁)) := by
        rw [whisker_exchange_assoc, associator_naturality_right]
      have h2 :
          (ℍ.X ◁ (ℍ.X ◁ ℍ.one₁)) ≫ (ℍ.antipode₁ ⊗ₘ ℍ.mul₂) =
            (ℍ.antipode₁ ⊗ₘ ((ℍ.X ◁ ℍ.one₁) ≫ ℍ.mul₂)) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      have h3 : (ℍ.X ◁ ℍ.one₁) ≫ ℍ.mul₂ = (ρ_ ℍ.X).hom := by
        rw [ℍ.one₁_eq_one₂, ℍ.hopf₂.mul_one]
      have h4 : (ℍ.antipode₁ ⊗ₘ (ρ_ ℍ.X).hom) = (ℍ.X ◁ (ρ_ ℍ.X).hom) ≫ (ℍ.antipode₁ ▷ ℍ.X) := by
        rw [tensorHom_def']
      have h5 : (α_ ℍ.X ℍ.X (𝟙_ C)).hom ≫ (ℍ.X ◁ (ρ_ ℍ.X).hom) = (ρ_ (ℍ.X ⊗ ℍ.X)).hom := by
        monoidal
      rw [reassoc_of% h1, reassoc_of% h2, h3, reassoc_of% h4, ← Category.assoc (α_ ℍ.X ℍ.X _).hom,
        h5, rightUnitor_naturality_assoc, HopfObj.antipode_left])
    (by
      let := ℍ.hopf₁.toComonObj
      change (ℍ.X ◁ ℍ.mul₁) ≫ ℍ.gamma =
        @ComonObj.comul C _ _ ℍ.X ℍ.hopf₂.toComonObj ▷ (ℍ.X ⊗ ℍ.X) ≫
          tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.gamma ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁
      rw [ℍ.comul₂_eq]
      conv_lhs => rw [HopfBrace.gamma_def]
      have h1 :
          (ℍ.X ◁ ℍ.mul₁) ≫ ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom =
            ℍ.comul ▷ (ℍ.X ⊗ ℍ.X) ≫ (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).hom ≫ (ℍ.X ◁ (ℍ.X ◁ ℍ.mul₁)) := by
        rw [whisker_exchange_assoc, associator_naturality_right]
      have h2 :
          (ℍ.X ◁ (ℍ.X ◁ ℍ.mul₁)) ≫ (ℍ.antipode₁ ⊗ₘ ℍ.mul₂) =
            (ℍ.antipode₁ ⊗ₘ ((ℍ.X ◁ ℍ.mul₁) ≫ ℍ.mul₂)) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      have h3 :
          (ℍ.antipode₁ ⊗ₘ
              (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
                (ℍ.mul₂ ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁)) ≫ ℍ.mul₁ =
            (ℍ.X ◁ (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X))) ≫ (ℍ.X ◁ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X) ≫
              (α_ ℍ.X (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X)).inv ≫
              (((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁ := by
        have ha : (ℍ.X ◁ ℍ.mul₁) ≫ ℍ.mul₁ =
            (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.mul₁ ▷ ℍ.X) ≫ ℍ.mul₁ := by
          rw [Iso.eq_inv_comp, ℍ.hopf₁.mul_assoc]
        have hs :
            (ℍ.antipode₁ ⊗ₘ
                (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
                  (ℍ.mul₂ ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁)) =
              (ℍ.X ◁ (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X))) ≫ (ℍ.X ◁ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X) ≫
                (ℍ.X ◁ (ℍ.mul₂ ⊗ₘ ℍ.gamma)) ≫ (ℍ.antipode₁ ▷ (ℍ.X ⊗ ℍ.X)) ≫ (ℍ.X ◁ ℍ.mul₁) := by
          have hs2 :
              (ℍ.antipode₁ ⊗ₘ ((ℍ.mul₂ ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁)) =
                (ℍ.X ◁ (ℍ.mul₂ ⊗ₘ ℍ.gamma)) ≫ (ℍ.antipode₁ ▷ (ℍ.X ⊗ ℍ.X)) ≫ (ℍ.X ◁ ℍ.mul₁) := by
            rw [tensorHom_def' ℍ.antipode₁ ((ℍ.mul₂ ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁),
              whiskerLeft_comp, Category.assoc, ← whisker_exchange]
          calc
            (ℍ.antipode₁ ⊗ₘ
                (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
                  (ℍ.mul₂ ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁)) =
              (𝟙 ℍ.X ≫ ℍ.antipode₁) ⊗ₘ
                (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
                  (ℍ.mul₂ ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁) := by
                rw [Category.id_comp]
            _ = (ℍ.X ◁ (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X))) ≫
                  (ℍ.antipode₁ ⊗ₘ (tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.mul₂ ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁)) := by
                rw [← tensorHom_comp_tensorHom, id_tensorHom]
            _ = (ℍ.X ◁ (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X))) ≫
                  ((𝟙 ℍ.X ≫ ℍ.antipode₁) ⊗ₘ (tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
                    (ℍ.mul₂ ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁)) := by
                rw [Category.id_comp]
            _ = (ℍ.X ◁ (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X))) ≫ (ℍ.X ◁ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X) ≫
                  (ℍ.antipode₁ ⊗ₘ ((ℍ.mul₂ ⊗ₘ ℍ.gamma) ≫ ℍ.mul₁)) := by
                rw [← tensorHom_comp_tensorHom, id_tensorHom]
            _ = (ℍ.X ◁ (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X))) ≫ (ℍ.X ◁ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X) ≫
                  (ℍ.X ◁ (ℍ.mul₂ ⊗ₘ ℍ.gamma)) ≫ (ℍ.antipode₁ ▷ (ℍ.X ⊗ ℍ.X)) ≫ (ℍ.X ◁ ℍ.mul₁) := by
                rw [hs2]
        have hm_swap :
            (ℍ.X ◁ (ℍ.mul₂ ⊗ₘ ℍ.gamma)) ≫ (ℍ.antipode₁ ▷ (ℍ.X ⊗ ℍ.X)) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv =
              (α_ ℍ.X (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X)).inv ≫
                (((ℍ.X ◁ ℍ.mul₂) ≫ (ℍ.antipode₁ ▷ ℍ.X)) ⊗ₘ ℍ.gamma) := by
          calc
            (ℍ.X ◁ (ℍ.mul₂ ⊗ₘ ℍ.gamma)) ≫ (ℍ.antipode₁ ▷ (ℍ.X ⊗ ℍ.X)) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv =
              (ℍ.X ◁ (ℍ.mul₂ ▷ (ℍ.X ⊗ ℍ.X))) ≫ (ℍ.X ◁ (ℍ.X ◁ ℍ.gamma)) ≫
                (ℍ.antipode₁ ▷ (ℍ.X ⊗ ℍ.X)) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv := by
                rw [tensorHom_def, whiskerLeft_comp, Category.assoc]
            _ = (ℍ.X ◁ (ℍ.mul₂ ▷ (ℍ.X ⊗ ℍ.X))) ≫ (ℍ.antipode₁ ▷ (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X))) ≫
                  (ℍ.X ◁ (ℍ.X ◁ ℍ.gamma)) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv := by
                slice_lhs 2 3 => rw [whisker_exchange]
                simp only [Category.assoc]
            _ = (ℍ.X ◁ (ℍ.mul₂ ▷ (ℍ.X ⊗ ℍ.X))) ≫ (ℍ.antipode₁ ▷ (ℍ.X ⊗ (ℍ.X ⊗ ℍ.X))) ≫
                  (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).inv ≫ ((ℍ.X ⊗ ℍ.X) ◁ ℍ.gamma) := by
                rw [associator_inv_naturality_right]
            _ = (ℍ.X ◁ (ℍ.mul₂ ▷ (ℍ.X ⊗ ℍ.X))) ≫ (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).inv ≫
                  ((ℍ.antipode₁ ▷ ℍ.X) ▷ (ℍ.X ⊗ ℍ.X)) ≫ ((ℍ.X ⊗ ℍ.X) ◁ ℍ.gamma) := by
                slice_lhs 2 3 => rw [associator_inv_naturality_left]
                simp only [Category.assoc]
            _ = (α_ ℍ.X (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X)).inv ≫ ((ℍ.X ◁ ℍ.mul₂) ▷ (ℍ.X ⊗ ℍ.X)) ≫
                  ((ℍ.antipode₁ ▷ ℍ.X) ▷ (ℍ.X ⊗ ℍ.X)) ≫ ((ℍ.X ⊗ ℍ.X) ◁ ℍ.gamma) := by
                rw [associator_inv_naturality_middle_assoc]
            _ = (α_ ℍ.X (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X)).inv ≫
                  (((ℍ.X ◁ ℍ.mul₂) ≫ (ℍ.antipode₁ ▷ ℍ.X)) ⊗ₘ ℍ.gamma) := by
                rw [← comp_whiskerRight_assoc, ← tensorHom_def]
        rw [hs, Category.assoc, Category.assoc, Category.assoc, Category.assoc, ha,
          ← Category.assoc (ℍ.antipode₁ ▷ _), ← Category.assoc (ℍ.X ◁ (ℍ.mul₂ ⊗ₘ ℍ.gamma)),
          hm_swap, ← tensorHom_def']
        simp only [Category.assoc]
        rw [← Category.assoc ((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ⊗ₘ ℍ.gamma),
          ← tensorHom_id ℍ.mul₁ ℍ.X, tensorHom_comp_tensorHom, Category.comp_id]
      have h4 :
          ((Δ[ℍ.X] ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom) ▷ (ℍ.X ⊗ ℍ.X)) ≫
              (((ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ⊗ₘ ℍ.gamma) =
            ℍ.gamma ⊗ₘ ℍ.gamma := by
        rw [← tensorHom_id _ (ℍ.X ⊗ ℍ.X), tensorHom_comp_tensorHom, Category.id_comp]
        congr 1
        simp only [Category.assoc]
        exact (HopfBrace.gamma_def ℍ).symm
      rw [reassoc_of% h1, reassoc_of% h2, ℍ.brace_compat_eq, h3]
      slice_lhs 1 5 => exact comul_tensorμ_double_bridge ℍ.X
      simp only [Category.assoc]
      rw [reassoc_of% h4])

private lemma conv_gamma'_mul_proj (ℍ : HopfBrace C) :
    let := ℍ.hopf₁
    let := ComonObj.instTensorUnit C
    Conv.ofHom (M := ℍ.X ⊗ ℍ.X) (N := ℍ.X) ℍ.gamma' *
        Conv.ofHom ((ℍ.X ◁ ℍ.counit) ≫ (ρ_ ℍ.X).hom) =
      Conv.ofHom ℍ.mul₂ := by
  let := ℍ.hopf₁
  apply Conv.ext
  rw [Conv.asHom_mul_eq_tensorHom, Conv.asHom_ofHom, Conv.asHom_ofHom, Conv.asHom_ofHom,
    Comon.tensorObj_comul]
  have hs :
      (ℍ.gamma' ⊗ₘ ((ℍ.X ◁ ℍ.counit) ≫ (ρ_ ℍ.X).hom)) =
        ((ℍ.X ⊗ ℍ.X) ◁ ((ℍ.X ◁ ℍ.counit) ≫ (ρ_ ℍ.X).hom)) ≫ (ℍ.gamma' ▷ ℍ.X) := by
    rw [← id_tensorHom (ℍ.X ⊗ ℍ.X), ← tensorHom_id ℍ.gamma' ℍ.X, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  rw [hs]
  slice_lhs 1 3 => exact tensor_comul_proj_left ℍ.X ℍ.X
  simp only [Category.assoc]
  exact ℍ.mul₂_eq_gamma'.symm

/-- Associativity of the alternative action `Γ'_{H₁}` over `μ₂`. -/
lemma gamma'_mul_smul (ℍ : HopfBrace C) :
    (ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.gamma' =
      (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gamma') ≫ ℍ.gamma' := by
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
  have hL :
      Δ[(ℍ.X ⊗ ℍ.X) ⊗ ℍ.X] ≫ (((ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.gamma') ⊗ₘ f₀) ≫ ℍ.mul₁ =
        (ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.mul₂ := by
    have hm2x : IsComonHom (ℍ.mul₂ ▷ ℍ.X) := isComonHom_whiskerRight ℍ.mul₂ ℍ.X
    have hmap := congrArg (Conv.mapLeft (ℍ.mul₂ ▷ ℍ.X) ℍ.X) (conv_gamma'_mul_proj ℍ)
    rw [map_mul, Conv.mapLeft_ofHom, Conv.mapLeft_ofHom, Conv.mapLeft_ofHom, ← hf₀_alt] at hmap
    have hfin := congrArg Conv.asHom hmap
    simpa only [Conv.asHom_mul_eq_tensorHom, Conv.asHom_ofHom] using hfin
  have hR :
      Δ[(ℍ.X ⊗ ℍ.X) ⊗ ℍ.X] ≫
          (((α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gamma') ≫ ℍ.gamma') ⊗ₘ f₀) ≫ ℍ.mul₁ =
        (ℍ.mul₂ ▷ ℍ.X) ≫ ℍ.mul₂ := by
    let p₀ : (ℍ.X ⊗ ℍ.X) ⊗ ℍ.X ⟶ ℍ.X ⊗ ℍ.X :=
      ((ℍ.X ⊗ ℍ.X) ◁ ℍ.counit) ≫ (ρ_ (ℍ.X ⊗ ℍ.X)).hom
    have hf₀_split : f₀ = p₀ ≫ ℍ.mul₂ := (Category.assoc _ _ _).symm
    have hprod :
        (((α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gamma') ≫ ℍ.gamma') ⊗ₘ f₀) =
          (((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X) ◁ p₀) ≫ ((α_ ℍ.X ℍ.X ℍ.X).hom ▷ (ℍ.X ⊗ ℍ.X)) ≫
            ((ℍ.X ◁ ℍ.gamma') ▷ (ℍ.X ⊗ ℍ.X)) ≫ (ℍ.gamma' ⊗ₘ ℍ.mul₂) := by
      calc
        (((α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gamma') ≫ ℍ.gamma') ⊗ₘ f₀) =
            (𝟙 ((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X) ≫ ((α_ ℍ.X ℍ.X ℍ.X).hom ≫
              (ℍ.X ◁ ℍ.gamma') ≫ ℍ.gamma')) ⊗ₘ (p₀ ≫ ℍ.mul₂) := by
          rw [Category.id_comp, hf₀_split]
        _ = (((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X) ◁ p₀) ≫
              (((α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.gamma') ≫ ℍ.gamma') ⊗ₘ ℍ.mul₂) := by
          rw [← tensorHom_comp_tensorHom, id_tensorHom]
        _ = (((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X) ◁ p₀) ≫
              (((α_ ℍ.X ℍ.X ℍ.X).hom ≫ ((ℍ.X ◁ ℍ.gamma') ≫ ℍ.gamma')) ⊗ₘ
                (𝟙 (ℍ.X ⊗ ℍ.X) ≫ ℍ.mul₂)) := by
          rw [Category.id_comp]
        _ = (((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X) ◁ p₀) ≫ ((α_ ℍ.X ℍ.X ℍ.X).hom ▷ (ℍ.X ⊗ ℍ.X)) ≫
              (((ℍ.X ◁ ℍ.gamma') ≫ ℍ.gamma') ⊗ₘ ℍ.mul₂) := by
          rw [← tensorHom_comp_tensorHom, tensorHom_id]
        _ = (((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X) ◁ p₀) ≫ ((α_ ℍ.X ℍ.X ℍ.X).hom ▷ (ℍ.X ⊗ ℍ.X)) ≫
              (((ℍ.X ◁ ℍ.gamma') ≫ ℍ.gamma') ⊗ₘ (𝟙 (ℍ.X ⊗ ℍ.X) ≫ ℍ.mul₂)) := by
          rw [Category.id_comp]
        _ = (((ℍ.X ⊗ ℍ.X) ⊗ ℍ.X) ◁ p₀) ≫ ((α_ ℍ.X ℍ.X ℍ.X).hom ▷ (ℍ.X ⊗ ℍ.X)) ≫
              ((ℍ.X ◁ ℍ.gamma') ▷ (ℍ.X ⊗ ℍ.X)) ≫ (ℍ.gamma' ⊗ₘ ℍ.mul₂) := by
          rw [← tensorHom_comp_tensorHom, tensorHom_id]
    have hnat_gamma' :
        tensorμ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X) ℍ.X ≫ ((ℍ.X ◁ ℍ.gamma') ▷ (ℍ.X ⊗ ℍ.X)) =
          ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.gamma' ▷ ℍ.X)) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X := by
      have h := tensorμ_natural_right ℍ.X ℍ.X ℍ.gamma' (𝟙 ℍ.X)
      rw [tensorHom_id, whiskerLeft_id, tensorHom_id] at h
      exact h.symm
    let k : ℍ.X ⊗ ℍ.X ⟶ ℍ.X ⊗ ℍ.X :=
      ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
        (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.gamma' ▷ ℍ.X)
    have hk_compat :
        (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X)) ≫ ((ℍ.X ⊗ ℍ.X) ◁ k) =
          (ℍ.X ◁ k) ≫ (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X)) :=
      (whisker_exchange ℍ.comul k).symm
    have hgroup :
        ((ℍ.X ⊗ ℍ.X) ◁ (Δ[ℍ.X] ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
            (α_ ℍ.X ℍ.X ℍ.X).inv)) ≫ ((ℍ.X ⊗ ℍ.X) ◁ (ℍ.gamma' ▷ ℍ.X)) =
          (ℍ.X ⊗ ℍ.X) ◁ k := by
      rw [← whiskerLeft_comp]; simp only [Category.assoc, k]
    have hk_mul : k ≫ ℍ.mul₁ = ℍ.mul₂ := by
      simpa only [k, Category.assoc] using ℍ.mul₂_eq_gamma'.symm
    rw [Comon.tensorObj_comul, hprod]
    slice_lhs 1 3 => exact tensor_comul_proj_left (ℍ.X ⊗ ℍ.X) ℍ.X
    slice_lhs 1 5 => exact comul_tensor_proj_left_bridge ℍ.X
    simp only [Category.assoc]
    slice_lhs 4 5 => rw [hnat_gamma']
    simp only [Category.assoc]
    rw [reassoc_of% hgroup]
    slice_lhs 2 3 => rw [hk_compat]
    simp only [Category.assoc]
    rw [← ℍ.brace_compat_alt, ← Category.assoc (ℍ.X ◁ k), ← whiskerLeft_comp, hk_mul,
      ← ℍ.hopf₂.mul_assoc]
  exact conv_mul_right_cancel_of_isComonHom f₀ (hL.trans hR.symm)

/-- Alternative left `H₂`-module structure on `ℍ.X` via `Γ'_{H₁}`. -/
@[instance_reducible]
def gamma'ModObj (ℍ : HopfBrace C) :
    let := ℍ.hopf₂.toMonObj
    ModObj ℍ.X ℍ.X :=
  let := ℍ.hopf₂.toMonObj
  { smul := ℍ.gamma'
    one_smul := by
      simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionObj,
        selfLeftAction_actionUnitIso]
      rw [HopfBrace.gamma'_def]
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
          (ℍ.one₁ ⊗ₘ (ℍ.one₁ ⊗ₘ 𝟙 ℍ.X)) ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) =
            (𝟙_ C ◁ ((λ_ ℍ.X).hom ≫ (ρ_ ℍ.X).inv)) ≫ (ℍ.one₁ ⊗ₘ (ℍ.X ◁ ℍ.one₁)) := by
        rw [← id_tensorHom ℍ.X, tensorHom_comp_tensorHom, Category.comp_id,
          BraidedCategory.braiding_naturality, braiding_tensorUnit_left,
          ← id_tensorHom (𝟙_ C), tensorHom_comp_tensorHom, Category.id_comp, id_tensorHom]
      have hc2 :
          (ℍ.one₁ ⊗ₘ (ℍ.X ◁ ℍ.one₁)) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv =
            (α_ (𝟙_ C) ℍ.X (𝟙_ C)).inv ≫ ((ℍ.one₁ ⊗ₘ 𝟙 ℍ.X) ⊗ₘ ℍ.one₁) := by
        simpa [id_tensorHom, tensorHom_id] using
          associator_inv_naturality ℍ.one₁ (𝟙 ℍ.X) ℍ.one₁
      have hd :
          ((ℍ.one₁ ⊗ₘ 𝟙 ℍ.X) ⊗ₘ ℍ.one₁) ≫ (ℍ.mul₂ ⊗ₘ ℍ.antipode₁) =
            ((λ_ ℍ.X).hom ▷ 𝟙_ C) ≫ (ℍ.X ◁ ℍ.one₁) := by
        have h1 : ℍ.one₁ ≫ ℍ.antipode₁ = ℍ.one₁ := by
          let := ℍ.hopf₁; exact HopfObj.one_antipode ℍ.X
        have h2 : (ℍ.one₁ ⊗ₘ 𝟙 ℍ.X) ≫ ℍ.mul₂ = (λ_ ℍ.X).hom := by
          rw [ℍ.one₁_eq_one₂, tensorHom_id, ℍ.hopf₂.one_mul]
        rw [tensorHom_comp_tensorHom, h1, h2, tensorHom_def]
      have hmon :
          ((λ_ (𝟙_ C)).inv ▷ ℍ.X) ≫ (α_ (𝟙_ C) (𝟙_ C) ℍ.X).hom ≫
              (𝟙_ C ◁ ((λ_ ℍ.X).hom ≫ (ρ_ ℍ.X).inv)) ≫ (α_ (𝟙_ C) ℍ.X (𝟙_ C)).inv ≫
              ((λ_ ℍ.X).hom ▷ 𝟙_ C) ≫ (ρ_ ℍ.X).hom =
            (λ_ ℍ.X).hom := by
        monoidal
      rw [reassoc_of% ha, reassoc_of% hb, reassoc_of% hc2, reassoc_of% hd, ℍ.hopf₁.mul_one, hmon]
    mul_smul := by
      simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
        selfLeftAction_actionObj, selfLeftAction_actionAssocIso]
      exact gamma'_mul_smul ℍ }

/-- The first Hopf algebra `H₁` with action `Γ'_{H₁}` is a left `H₂`-module algebra. -/
theorem isModuleAlgebra_gamma' (ℍ : HopfBrace C) :
    @IsModuleAlgebra C _ _ _ ℍ.X ℍ.X ℍ.hopf₂.toBimonObj ℍ.hopf₁.toMonObj ℍ.gamma'ModObj :=
  @IsModuleAlgebra.mk C _ _ _ ℍ.X ℍ.X ℍ.hopf₂.toBimonObj ℍ.hopf₁.toMonObj ℍ.gamma'ModObj
    (by
      let := ℍ.hopf₁
      change (ℍ.X ◁ ℍ.one₁) ≫ ℍ.gamma' =
        (ρ_ ℍ.X).hom ≫ @ComonObj.counit C _ _ ℍ.X ℍ.hopf₂.toComonObj ≫ ℍ.one₁
      rw [ℍ.counit₂_eq, HopfBrace.gamma'_def]
      have h1 :
          (ℍ.X ◁ ℍ.one₁) ≫ ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom =
            ℍ.comul ▷ 𝟙_ C ≫ (α_ ℍ.X ℍ.X (𝟙_ C)).hom ≫ (ℍ.X ◁ (ℍ.X ◁ ℍ.one₁)) := by
        rw [whisker_exchange_assoc, associator_naturality_right]
      have h2 :
          (ℍ.X ◁ ℍ.one₁) ≫ (β_ ℍ.X ℍ.X).hom =
            (ρ_ ℍ.X).hom ≫ (λ_ ℍ.X).inv ≫ (ℍ.one₁ ▷ ℍ.X) := by
        rw [braiding_naturality_right, braiding_tensorUnit_right, Category.assoc]
      have h3 :
          (ℍ.X ◁ ((ρ_ ℍ.X).hom ≫ (λ_ ℍ.X).inv ≫ (ℍ.one₁ ▷ ℍ.X))) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv =
            (ℍ.X ◁ ((ρ_ ℍ.X).hom ≫ (λ_ ℍ.X).inv)) ≫ (α_ ℍ.X (𝟙_ C) ℍ.X).inv ≫
              ((ℍ.X ◁ ℍ.one₁) ▷ ℍ.X) := by
        simp only [whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle]
      have h4 :
          ((ℍ.X ◁ ℍ.one₁) ▷ ℍ.X) ≫ (ℍ.mul₂ ⊗ₘ ℍ.antipode₁) =
            (ρ_ ℍ.X).hom ▷ ℍ.X ≫ (ℍ.X ◁ ℍ.antipode₁) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, ℍ.one₁_eq_one₂,
          ℍ.hopf₂.mul_one, tensorHom_def]
      have h5 :
          (α_ ℍ.X ℍ.X (𝟙_ C)).hom ≫ (ℍ.X ◁ ((ρ_ ℍ.X).hom ≫ (λ_ ℍ.X).inv)) ≫
              (α_ ℍ.X (𝟙_ C) ℍ.X).inv ≫ ((ρ_ ℍ.X).hom ▷ ℍ.X) =
            (ρ_ (ℍ.X ⊗ ℍ.X)).hom := by
        monoidal
      rw [reassoc_of% h1]
      slice_lhs 3 4 => rw [← whiskerLeft_comp, h2]
      simp only [Category.assoc]
      rw [reassoc_of% h3, reassoc_of% h4]
      slice_lhs 2 5 => rw [h5]
      simp only [Category.assoc]
      rw [rightUnitor_naturality_assoc, HopfObj.antipode_right])
    (by
      let := ℍ.hopf₁.toComonObj
      change (ℍ.X ◁ ℍ.mul₁) ≫ ℍ.gamma' =
        @ComonObj.comul C _ _ ℍ.X ℍ.hopf₂.toComonObj ▷ (ℍ.X ⊗ ℍ.X) ≫
          tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫ (ℍ.gamma' ⊗ₘ ℍ.gamma') ≫ ℍ.mul₁
      rw [ℍ.comul₂_eq]
      have h1 :
          (ℍ.X ◁ ℍ.mul₁) ≫ ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom =
            ℍ.comul ▷ (ℍ.X ⊗ ℍ.X) ≫ (α_ ℍ.X ℍ.X (ℍ.X ⊗ ℍ.X)).hom ≫ (ℍ.X ◁ (ℍ.X ◁ ℍ.mul₁)) := by
        rw [whisker_exchange_assoc, associator_naturality_right]
      have h2 :
          (ℍ.X ◁ (ℍ.X ◁ ℍ.mul₁)) ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫ (α_ ℍ.X ℍ.X ℍ.X).inv =
            (ℍ.X ◁ (β_ ℍ.X (ℍ.X ⊗ ℍ.X)).hom) ≫ (α_ ℍ.X (ℍ.X ⊗ ℍ.X) ℍ.X).inv ≫
              ((ℍ.X ◁ ℍ.mul₁) ▷ ℍ.X) := by
        rw [← whiskerLeft_comp_assoc, braiding_naturality_right, whiskerLeft_comp, Category.assoc,
          associator_inv_naturality_middle]
      have h3 :
          ((ℍ.X ◁ ℍ.mul₁) ▷ ℍ.X) ≫ (ℍ.mul₂ ⊗ₘ ℍ.antipode₁) =
            (((ℍ.X ◁ ℍ.mul₁) ≫ ℍ.mul₂) ⊗ₘ ℍ.antipode₁) := by
        rw [← tensorHom_id _ ℍ.X, tensorHom_comp_tensorHom, Category.id_comp]
      have h4 :
          (((ℍ.comul ▷ (ℍ.X ⊗ ℍ.X) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X ≫
                (ℍ.gamma' ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁) ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁) =
            ((ℍ.comul ▷ (ℍ.X ⊗ ℍ.X) ≫ tensorμ ℍ.X ℍ.X ℍ.X ℍ.X) ▷ ℍ.X) ≫
              (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫
              (ℍ.gamma' ⊗ₘ ((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁)) ≫ ℍ.mul₁ := by
        rw [tensorHom_def, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight,
          comp_whiskerRight (ℍ.comul ▷ (ℍ.X ⊗ ℍ.X)) (tensorμ ℍ.X ℍ.X ℍ.X ℍ.X) ℍ.X]
        simp only [Category.assoc]
        congr 2
        calc
          ((ℍ.gamma' ⊗ₘ ℍ.mul₂) ▷ ℍ.X) ≫ (ℍ.mul₁ ▷ ℍ.X) ≫ (ℍ.X ◁ ℍ.antipode₁) ≫ ℍ.mul₁ =
            ((ℍ.gamma' ⊗ₘ ℍ.mul₂) ▷ ℍ.X) ≫ ((ℍ.X ⊗ ℍ.X) ◁ ℍ.antipode₁) ≫
              (ℍ.mul₁ ▷ ℍ.X) ≫ ℍ.mul₁ := by
            slice_lhs 2 3 => rw [← whisker_exchange]
            simp only [Category.assoc]
          _ = ((ℍ.gamma' ⊗ₘ ℍ.mul₂) ⊗ₘ ℍ.antipode₁) ≫
                (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ ℍ.mul₁) ≫ ℍ.mul₁ := by
            rw [← tensorHom_def_assoc, ℍ.hopf₁.mul_assoc]
          _ = (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫
                (ℍ.gamma' ⊗ₘ (ℍ.mul₂ ⊗ₘ ℍ.antipode₁)) ≫ (ℍ.X ◁ ℍ.mul₁) ≫ ℍ.mul₁ := by
            rw [associator_naturality_assoc]
          _ = (α_ (ℍ.X ⊗ ℍ.X) (ℍ.X ⊗ ℍ.X) ℍ.X).hom ≫
                (ℍ.gamma' ⊗ₘ ((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁)) ≫ ℍ.mul₁ := by
            have h := tensorHom_comp_tensorHom ℍ.gamma' (ℍ.mul₂ ⊗ₘ ℍ.antipode₁) (𝟙 ℍ.X) ℍ.mul₁
            rw [Category.comp_id, id_tensorHom] at h
            rw [← reassoc_of% h]
      have h5 :
          ((ℍ.X ⊗ ℍ.X) ◁ (Δ[ℍ.X] ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
              (α_ ℍ.X ℍ.X ℍ.X).inv)) ≫
              (ℍ.gamma' ⊗ₘ ((ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁)) =
            ℍ.gamma' ⊗ₘ ℍ.gamma' := by
        rw [← id_tensorHom (ℍ.X ⊗ ℍ.X), tensorHom_comp_tensorHom, Category.id_comp]
        congr 1
        simp only [Category.assoc]
        exact (HopfBrace.gamma'_def ℍ).symm
      conv_lhs => rw [HopfBrace.gamma'_def]
      rw [reassoc_of% h1]
      slice_lhs 3 5 => rw [h2]
      slice_lhs 5 6 => rw [h3]
      rw [ℍ.brace_compat_alt, h4]
      slice_lhs 1 6 => exact comul_gamma'_smul_bridge ℍ.X
      simp only [Category.assoc]
      rw [reassoc_of% h5])

/-- In a cocommutative Hopf brace `ℍ`, the action `Γ_{H₁}` is a coalgebra morphism. -/
lemma isComonHom_gamma (ℍ : HopfBrace C) (hc : ℍ.IsCocomm) :
    let := ℍ.hopf₁.toComonObj
    IsComonHom ℍ.gamma :=
  let := ℍ.hopf₁
  have : IsCommComonObj ℍ.X := hc
  have : IsComonHom ℍ.comul := comul_isComonHom_of_isCommComonObj ℍ.X
  have : IsComonHom (ℍ.comul ▷ ℍ.X) := isComonHom_whiskerRight ℍ.comul ℍ.X
  have : IsComonHom (α_ ℍ.X ℍ.X ℍ.X).hom := isComonHom_associator_hom ℍ.X ℍ.X ℍ.X
  have : IsComonHom ℍ.antipode₁ := antipode_isComonHom_of_isCommComonObj ℍ.X
  have : IsComonHom ℍ.mul₂ := ℍ.isComonHom_mul₂
  have : IsComonHom (ℍ.antipode₁ ⊗ₘ ℍ.mul₂) := isComonHom_tensorHom ℍ.antipode₁ ℍ.mul₂
  have : IsComonHom ℍ.mul₁ := isComonHom_mul ℍ.X
  inferInstanceAs
    (IsComonHom (ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.antipode₁ ⊗ₘ ℍ.mul₂) ≫ ℍ.mul₁))

/-- In a cocommutative Hopf brace `ℍ`, the alternative action `Γ'_{H₁}` is a coalgebra
morphism. -/
lemma isComonHom_gamma' (ℍ : HopfBrace C) (hc : ℍ.IsCocomm) :
    let := ℍ.hopf₁.toComonObj
    IsComonHom ℍ.gamma' :=
  let := ℍ.hopf₁
  have : IsCommComonObj ℍ.X := hc
  have : IsComonHom ℍ.comul := comul_isComonHom_of_isCommComonObj ℍ.X
  have : IsComonHom (ℍ.comul ▷ ℍ.X) := isComonHom_whiskerRight ℍ.comul ℍ.X
  have : IsComonHom (α_ ℍ.X ℍ.X ℍ.X).hom := isComonHom_associator_hom ℍ.X ℍ.X ℍ.X
  have : IsComonHom (β_ ℍ.X ℍ.X).hom := braiding_isComonHom_of_isCommComonObj ℍ.X
  have : IsComonHom (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) := isComonHom_whiskerLeft ℍ.X (β_ ℍ.X ℍ.X).hom
  have : IsComonHom (α_ ℍ.X ℍ.X ℍ.X).inv := isComonHom_associator_inv ℍ.X ℍ.X ℍ.X
  have : IsComonHom ℍ.antipode₁ := antipode_isComonHom_of_isCommComonObj ℍ.X
  have : IsComonHom ℍ.mul₂ := ℍ.isComonHom_mul₂
  have : IsComonHom (ℍ.mul₂ ⊗ₘ ℍ.antipode₁) := isComonHom_tensorHom ℍ.mul₂ ℍ.antipode₁
  have : IsComonHom ℍ.mul₁ := isComonHom_mul ℍ.X
  inferInstanceAs
    (IsComonHom (ℍ.comul ▷ ℍ.X ≫ (α_ ℍ.X ℍ.X ℍ.X).hom ≫ (ℍ.X ◁ (β_ ℍ.X ℍ.X).hom) ≫
      (α_ ℍ.X ℍ.X ℍ.X).inv ≫ (ℍ.mul₂ ⊗ₘ ℍ.antipode₁) ≫ ℍ.mul₁))

end

end HopfBrace

end Papers.arxiv_2311_05233
