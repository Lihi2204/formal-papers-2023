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
public import Papers.arxiv_2311_05233.InvertibleCocycleProperties

/-!
# Symmetric Monoidal Structure on Left Modules over a Cocommutative Invertible 1-Cocycle

Formalizes Theorem `th-mon-cat` of `arXiv:2311.05233` (Section 2d, lines 706–753): when the
ambient category `C` is symmetric monoidal and `c : InvertibleCocycle C` is cocommutative, the
category `CocycleMod c` of left modules over `c` carries a symmetric monoidal category structure
with tensor unit `CocycleMod.trivial c`.

## Main declarations
- `CocycleMod.tensorObj`, `CocycleMod.whiskerLeft`, `CocycleMod.whiskerRight`,
  `CocycleMod.tensorHom`, `CocycleMod.associator`, `CocycleMod.leftUnitor`,
  `CocycleMod.rightUnitor`, `CocycleMod.braiding`: monoidal and symmetric data on `CocycleMod c`.
- `cocycleModMonoidalCategory`, `cocycleModBraidedCategory`, `cocycleModSymmetricCategory`:
  symmetric monoidal category structures on `CocycleMod c` for cocommutative `c`.

## Source correspondence
- `main.tex` Section 2d, lines 706–753 (`th-mon-cat`).

## Formalization Notes
None.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2311_05233

open CategoryTheory MonoidalCategory BraidedCategory
open scoped MonObj ComonObj HopfObj

section Helpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

private lemma isModHom_whiskerLeft [BraidedCategory C] {H : C} [BimonObj H]
    (M : C) {N P : C} [ModObj H M] [ModObj H N] [ModObj H P] (f : N ⟶ P) [IsModHom H f] :
    let := tensorModObj H M N
    let := tensorModObj H M P
    IsModHom H (M ◁ f) :=
  let := tensorModObj H M N
  let := tensorModObj H M P
  { smul_hom := by
      have hs := (isModHom_tensorHom (H := H) (𝟙 M) f).smul_hom
      simpa only [id_tensorHom] using hs }

private lemma isModHom_whiskerRight [BraidedCategory C] {H : C} [BimonObj H]
    {M N : C} [ModObj H M] [ModObj H N] (f : M ⟶ N) [IsModHom H f] (P : C) [ModObj H P] :
    let := tensorModObj H M P
    let := tensorModObj H N P
    IsModHom H (f ▷ P) :=
  let := tensorModObj H M P
  let := tensorModObj H N P
  { smul_hom := by
      have hs := (isModHom_tensorHom (H := H) f (𝟙 P)).smul_hom
      simpa only [tensorHom_id] using hs }

private lemma tensorμ_braid_prod [SymmetricCategory C] (X₁ X₂ Y₁ Y₂ : C) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) =
      (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ := by
  dsimp only [tensorμ]
  rw [tensorHom_def, braiding_tensor_left_hom, braiding_tensor_right_hom,
    braiding_tensor_right_hom]
  calc
    _ = 𝟙 _ ⊗≫
          X₁ ◁ (β_ X₂ Y₁).hom ▷ Y₂ ⊗≫
          ((β_ X₁ Y₁).hom ▷ (X₂ ⊗ Y₂) ≫ (Y₁ ⊗ X₁) ◁ (β_ X₂ Y₂).hom) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫
          X₁ ◁ (β_ X₂ Y₁).hom ▷ Y₂ ⊗≫
          ((X₁ ⊗ Y₁) ◁ (β_ X₂ Y₂).hom ≫ (β_ X₁ Y₁).hom ▷ (Y₂ ⊗ X₂)) ⊗≫
          Y₁ ◁ (((β_ X₁ Y₂).hom ≫ (β_ Y₂ X₁).hom) ▷ X₂) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, SymmetricCategory.symmetry, id_whiskerRight, whiskerLeft_id]
        monoidal
    _ = _ := by
        rw [comp_whiskerRight, whiskerLeft_comp]
        monoidal

private lemma tensorμ_cube [SymmetricCategory C] (A₁ A₂ A₃ A₄ H₁ H₂ M₁ M₂ : C) :
    (tensorμ A₁ A₂ A₃ A₄ ▷ ((H₁ ⊗ H₂) ⊗ (M₁ ⊗ M₂))) ≫
        (((A₁ ⊗ A₃) ⊗ (A₂ ⊗ A₄)) ◁ tensorμ H₁ H₂ M₁ M₂) ≫
        tensorμ (A₁ ⊗ A₃) (A₂ ⊗ A₄) (H₁ ⊗ M₁) (H₂ ⊗ M₂) ≫
        (tensorμ A₁ A₃ H₁ M₁ ⊗ₘ tensorμ A₂ A₄ H₂ M₂) =
      tensorμ (A₁ ⊗ A₂) (A₃ ⊗ A₄) (H₁ ⊗ H₂) (M₁ ⊗ M₂) ≫
        (tensorμ A₁ A₂ H₁ H₂ ⊗ₘ tensorμ A₃ A₄ M₁ M₂) ≫
        tensorμ (A₁ ⊗ H₁) (A₂ ⊗ H₂) (A₃ ⊗ M₁) (A₄ ⊗ M₂) := by
  let instBr : BraidedCategory (C × C) :=
    { braiding := fun X Y ↦
        { hom := ((β_ X.1 Y.1).hom, (β_ X.2 Y.2).hom)
          inv := ((β_ X.1 Y.1).inv, (β_ X.2 Y.2).inv)
          hom_inv_id := Prod.ext (Iso.hom_inv_id _) (Iso.hom_inv_id _)
          inv_hom_id := Prod.ext (Iso.inv_hom_id _) (Iso.inv_hom_id _) }
      braiding_naturality_right := fun X _ _ f ↦
        Prod.ext (BraidedCategory.braiding_naturality_right X.1 f.1)
          (BraidedCategory.braiding_naturality_right X.2 f.2)
      braiding_naturality_left := fun f Z ↦
        Prod.ext (BraidedCategory.braiding_naturality_left f.1 Z.1)
          (BraidedCategory.braiding_naturality_left f.2 Z.2)
      hexagon_forward := fun X Y Z ↦
        Prod.ext (BraidedCategory.hexagon_forward X.1 Y.1 Z.1)
          (BraidedCategory.hexagon_forward X.2 Y.2 Z.2)
      hexagon_reverse := fun X Y Z ↦
        Prod.ext (BraidedCategory.hexagon_reverse X.1 Y.1 Z.1)
          (BraidedCategory.hexagon_reverse X.2 Y.2 Z.2) }
  let instLB : (tensor C).LaxBraided :=
    { braided := fun X Y ↦ tensorμ_braid_prod X.1 X.2 Y.1 Y.2 }
  have h := (tensorμ_comp_μ_tensorHom_μ_comp_μ (tensor C)
    (A₁, A₂) (A₃, A₄) (H₁, H₂) (M₁, M₂)).symm
  have hmap :
      (tensor C).map (tensorμ (A₁, A₂) (A₃, A₄) (H₁, H₂) (M₁, M₂)) =
        (tensorμ A₁ A₃ H₁ M₁ ⊗ₘ tensorμ A₂ A₄ H₂ M₂) := by
    dsimp only [tensorμ, tensor_obj, tensor_map, prodMonoidal_tensorObj,
      prodMonoidal_associator, prodMonoidal_whiskerLeft, prodMonoidal_whiskerRight, prod_comp]
    rfl
  simpa only [tensor_obj, tensor_μ, prodMonoidal_tensorObj, tensorHom_def, hmap,
    Category.assoc] using h

end Helpers

section MonoidalStructure

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]
variable {c : InvertibleCocycle C} (hc : c.IsCocomm)

/-- Tensor product of two left modules over a cocommutative invertible 1-cocycle `c`. -/
def CocycleMod.tensorObj (X Y : CocycleMod c) : CocycleMod c where
  M := X.M ⊗ Y.M
  N := X.N ⊗ Y.N
  modAM := let := c.hopfA.toBimonObj; let := X.modAM; let := Y.modAM; tensorModObj c.A X.M Y.M
  modHM := let := c.hopfH.toBimonObj; let := X.modHM; let := Y.modHM; tensorModObj c.H X.M Y.M
  compat_smul := by
    let := c.hopfA.toBimonObj
    let := c.hopfH.toBimonObj
    let := X.modAM
    let := Y.modAM
    let := X.modHM
    let := Y.modHM
    have hcA : IsCommComonObj c.A := c.isCommComonObj_A_of_isCocomm hc
    have hsm_com : IsComonHom c.smul := c.isComonHom_smul hc
    have hcom_com : IsComonHom c.comulA := comul_isComonHom_of_isCommComonObj c.A
    change (c.A ◁ (c.comulH ▷ (X.M ⊗ Y.M) ≫ tensorμ c.H c.H X.M Y.M ≫ (X.smulHM ⊗ₘ Y.smulHM))) ≫
        c.comulA ▷ (X.M ⊗ Y.M) ≫ tensorμ c.A c.A X.M Y.M ≫ (X.smulAM ⊗ₘ Y.smulAM) =
      c.comulA ▷ (c.H ⊗ (X.M ⊗ Y.M)) ≫ tensorμ c.A c.A c.H (X.M ⊗ Y.M) ≫
        (c.smul ⊗ₘ (c.comulA ▷ (X.M ⊗ Y.M) ≫ tensorμ c.A c.A X.M Y.M ≫ (X.smulAM ⊗ₘ Y.smulAM))) ≫
        c.comulH ▷ (X.M ⊗ Y.M) ≫ tensorμ c.H c.H X.M Y.M ≫ (X.smulHM ⊗ₘ Y.smulHM)
    have hLHS :
        (c.A ◁ (c.comulH ▷ (X.M ⊗ Y.M) ≫ tensorμ c.H c.H X.M Y.M ≫ (X.smulHM ⊗ₘ Y.smulHM))) ≫
            c.comulA ▷ (X.M ⊗ Y.M) ≫ tensorμ c.A c.A X.M Y.M ≫ (X.smulAM ⊗ₘ Y.smulAM) =
          ((c.comulA ≫ (c.comulA ⊗ₘ c.comulA)) ⊗ₘ (c.comulH ▷ (X.M ⊗ Y.M))) ≫
            (tensorμ c.A c.A c.A c.A ▷ ((c.H ⊗ c.H) ⊗ (X.M ⊗ Y.M))) ≫
            (((c.A ⊗ c.A) ⊗ (c.A ⊗ c.A)) ◁ tensorμ c.H c.H X.M Y.M) ≫
            tensorμ (c.A ⊗ c.A) (c.A ⊗ c.A) (c.H ⊗ X.M) (c.H ⊗ Y.M) ≫
            (tensorμ c.A c.A c.H X.M ⊗ₘ tensorμ c.A c.A c.H Y.M) ≫
            (((c.smul ⊗ₘ X.smulAM) ≫ X.smulHM) ⊗ₘ ((c.smul ⊗ₘ Y.smulAM) ≫ Y.smulHM)) := by
      have h1 :
          (c.A ◁ (c.comulH ▷ (X.M ⊗ Y.M) ≫ tensorμ c.H c.H X.M Y.M ≫
              (X.smulHM ⊗ₘ Y.smulHM))) ≫ c.comulA ▷ (X.M ⊗ Y.M) ≫
              tensorμ c.A c.A X.M Y.M ≫ (X.smulAM ⊗ₘ Y.smulAM) =
            (c.A ◁ (c.comulH ▷ (X.M ⊗ Y.M))) ≫ (c.A ◁ tensorμ c.H c.H X.M Y.M) ≫
              c.comulA ▷ ((c.H ⊗ X.M) ⊗ (c.H ⊗ Y.M)) ≫
              tensorμ c.A c.A (c.H ⊗ X.M) (c.H ⊗ Y.M) ≫
              (((c.A ◁ X.smulHM) ≫ X.smulAM) ⊗ₘ ((c.A ◁ Y.smulHM) ≫ Y.smulAM)) := by
        simp only [whiskerLeft_comp, Category.assoc]
        slice_lhs 3 4 => rw [whisker_exchange]
        simp only [Category.assoc]
        slice_lhs 4 5 => rw [tensorμ_natural_right]
        simp only [Category.assoc, tensorHom_comp_tensorHom]
      have h2 :
          (((c.A ◁ X.smulHM) ≫ X.smulAM) ⊗ₘ ((c.A ◁ Y.smulHM) ≫ Y.smulAM)) =
            ((c.comulA ▷ (c.H ⊗ X.M)) ⊗ₘ (c.comulA ▷ (c.H ⊗ Y.M))) ≫
              (tensorμ c.A c.A c.H X.M ⊗ₘ tensorμ c.A c.A c.H Y.M) ≫
              (((c.smul ⊗ₘ X.smulAM) ≫ X.smulHM) ⊗ₘ ((c.smul ⊗ₘ Y.smulAM) ≫ Y.smulHM)) := by
        rw [X.compat_smul_eq, Y.compat_smul_eq]
        simp only [← Category.assoc, tensorHom_comp_tensorHom]
      have h3 :
          tensorμ c.A c.A (c.H ⊗ X.M) (c.H ⊗ Y.M) ≫
              ((c.comulA ▷ (c.H ⊗ X.M)) ⊗ₘ (c.comulA ▷ (c.H ⊗ Y.M))) =
            ((c.comulA ⊗ₘ c.comulA) ▷ ((c.H ⊗ X.M) ⊗ (c.H ⊗ Y.M))) ≫
              tensorμ (c.A ⊗ c.A) (c.A ⊗ c.A) (c.H ⊗ X.M) (c.H ⊗ Y.M) :=
        (tensorμ_natural_left c.comulA c.comulA (c.H ⊗ X.M) (c.H ⊗ Y.M)).symm
      have h4 :
          (c.A ◁ (c.comulH ▷ (X.M ⊗ Y.M))) ≫ (c.A ◁ tensorμ c.H c.H X.M Y.M) ≫
              c.comulA ▷ ((c.H ⊗ X.M) ⊗ (c.H ⊗ Y.M)) ≫
              ((c.comulA ⊗ₘ c.comulA) ▷ ((c.H ⊗ X.M) ⊗ (c.H ⊗ Y.M))) =
            ((c.comulA ≫ (c.comulA ⊗ₘ c.comulA)) ⊗ₘ (c.comulH ▷ (X.M ⊗ Y.M))) ≫
              (((c.A ⊗ c.A) ⊗ (c.A ⊗ c.A)) ◁ tensorμ c.H c.H X.M Y.M) := by
        slice_lhs 2 3 => rw [whisker_exchange]
        slice_lhs 3 4 => rw [whisker_exchange]
        slice_lhs 1 2 => rw [← tensorHom_def']
        rw [← tensorHom_id (c.comulA ⊗ₘ c.comulA) ((c.H ⊗ c.H) ⊗ (X.M ⊗ Y.M)),
          tensorHom_comp_tensorHom, Category.comp_id]
      have h5 :
          ((c.comulA ≫ (c.comulA ⊗ₘ c.comulA)) ⊗ₘ (c.comulH ▷ (X.M ⊗ Y.M))) =
            ((c.comulA ≫ (c.comulA ⊗ₘ c.comulA)) ⊗ₘ (c.comulH ▷ (X.M ⊗ Y.M))) ≫
              (tensorμ c.A c.A c.A c.A ▷ ((c.H ⊗ c.H) ⊗ (X.M ⊗ Y.M))) := by
        have hcc : c.comulA ≫ (c.comulA ⊗ₘ c.comulA) ≫ tensorμ c.A c.A c.A c.A =
            c.comulA ≫ (c.comulA ⊗ₘ c.comulA) := by
          simpa [Comon.tensorObj_comul] using hcom_com.hom_comul
        rw [← tensorHom_id (tensorμ c.A c.A c.A c.A) _, tensorHom_comp_tensorHom,
          Category.comp_id, Category.assoc, hcc]
      rw [h1, h2]
      slice_lhs 4 5 => rw [h3]
      slice_lhs 1 4 => rw [h4]
      simp only [Category.assoc]
      rw [← reassoc_of% h5]
    have hRHS :
        c.comulA ▷ (c.H ⊗ (X.M ⊗ Y.M)) ≫ tensorμ c.A c.A c.H (X.M ⊗ Y.M) ≫
            (c.smul ⊗ₘ (c.comulA ▷ (X.M ⊗ Y.M) ≫ tensorμ c.A c.A X.M Y.M ≫
              (X.smulAM ⊗ₘ Y.smulAM))) ≫
            c.comulH ▷ (X.M ⊗ Y.M) ≫ tensorμ c.H c.H X.M Y.M ≫ (X.smulHM ⊗ₘ Y.smulHM) =
          ((c.comulA ≫ (c.comulA ⊗ₘ c.comulA)) ⊗ₘ (c.comulH ▷ (X.M ⊗ Y.M))) ≫
            tensorμ (c.A ⊗ c.A) (c.A ⊗ c.A) (c.H ⊗ c.H) (X.M ⊗ Y.M) ≫
            (tensorμ c.A c.A c.H c.H ⊗ₘ tensorμ c.A c.A X.M Y.M) ≫
            tensorμ (c.A ⊗ c.H) (c.A ⊗ c.H) (c.A ⊗ X.M) (c.A ⊗ Y.M) ≫
            (((c.smul ⊗ₘ X.smulAM) ≫ X.smulHM) ⊗ₘ ((c.smul ⊗ₘ Y.smulAM) ≫ Y.smulHM)) := by
      have h1 :
          (c.smul ⊗ₘ (c.comulA ▷ (X.M ⊗ Y.M) ≫ tensorμ c.A c.A X.M Y.M ≫
              (X.smulAM ⊗ₘ Y.smulAM))) ≫ c.comulH ▷ (X.M ⊗ Y.M) ≫
              tensorμ c.H c.H X.M Y.M ≫ (X.smulHM ⊗ₘ Y.smulHM) =
            ((c.A ⊗ c.H) ◁ (c.comulA ▷ (X.M ⊗ Y.M))) ≫
              ((c.A ⊗ c.H) ◁ tensorμ c.A c.A X.M Y.M) ≫
              (((c.comulA ⊗ₘ c.comulH) ≫ tensorμ c.A c.A c.H c.H) ▷
                ((c.A ⊗ X.M) ⊗ (c.A ⊗ Y.M))) ≫
              tensorμ (c.A ⊗ c.H) (c.A ⊗ c.H) (c.A ⊗ X.M) (c.A ⊗ Y.M) ≫
              (((c.smul ⊗ₘ X.smulAM) ≫ X.smulHM) ⊗ₘ ((c.smul ⊗ₘ Y.smulAM) ≫ Y.smulHM)) := by
        have hsplit :
            (c.smul ⊗ₘ (c.comulA ▷ (X.M ⊗ Y.M) ≫ tensorμ c.A c.A X.M Y.M ≫
                (X.smulAM ⊗ₘ Y.smulAM))) =
              ((c.A ⊗ c.H) ◁ (c.comulA ▷ (X.M ⊗ Y.M))) ≫
                ((c.A ⊗ c.H) ◁ tensorμ c.A c.A X.M Y.M) ≫
                (c.smul ⊗ₘ (X.smulAM ⊗ₘ Y.smulAM)) := by
          rw [← id_tensorHom (c.A ⊗ c.H), ← id_tensorHom (c.A ⊗ c.H), tensorHom_comp_tensorHom,
            tensorHom_comp_tensorHom, Category.id_comp, Category.id_comp]
        have hcom :
            (c.smul ⊗ₘ (X.smulAM ⊗ₘ Y.smulAM)) ≫ c.comulH ▷ (X.M ⊗ Y.M) =
              ((c.comulA ⊗ₘ c.comulH) ≫ tensorμ c.A c.A c.H c.H ≫ (c.smul ⊗ₘ c.smul)) ▷
                ((c.A ⊗ X.M) ⊗ (c.A ⊗ Y.M)) ≫
                ((c.H ⊗ c.H) ◁ (X.smulAM ⊗ₘ Y.smulAM)) := by
          rw [tensorHom_def, Category.assoc, whisker_exchange, ← comp_whiskerRight_assoc,
            hsm_com.hom_comul, Comon.tensorObj_comul, Category.assoc]
        have hnat :
            ((c.smul ⊗ₘ c.smul) ▷ ((c.A ⊗ X.M) ⊗ (c.A ⊗ Y.M))) ≫
                ((c.H ⊗ c.H) ◁ (X.smulAM ⊗ₘ Y.smulAM)) ≫ tensorμ c.H c.H X.M Y.M =
              tensorμ (c.A ⊗ c.H) (c.A ⊗ c.H) (c.A ⊗ X.M) (c.A ⊗ Y.M) ≫
                ((c.smul ⊗ₘ X.smulAM) ⊗ₘ (c.smul ⊗ₘ Y.smulAM)) := by
          rw [← Category.assoc, ← tensorHom_def, tensorμ_natural]
        rw [hsplit]
        simp only [Category.assoc]
        slice_lhs 3 4 => rw [hcom]
        simp only [comp_whiskerRight, Category.assoc]
        slice_lhs 5 7 => rw [hnat]
        simp only [Category.assoc, tensorHom_comp_tensorHom]
      have h2 :
          ((c.A ⊗ c.H) ◁ tensorμ c.A c.A X.M Y.M) ≫
              (((c.comulA ⊗ₘ c.comulH) ≫ tensorμ c.A c.A c.H c.H) ▷
                ((c.A ⊗ X.M) ⊗ (c.A ⊗ Y.M))) =
            ((c.comulA ⊗ₘ c.comulH) ▷ ((c.A ⊗ c.A) ⊗ (X.M ⊗ Y.M))) ≫
              (tensorμ c.A c.A c.H c.H ⊗ₘ tensorμ c.A c.A X.M Y.M) := by
        rw [comp_whiskerRight, whisker_exchange_assoc, whisker_exchange, ← tensorHom_def]
      have h3 :
          c.comulA ▷ (c.H ⊗ (X.M ⊗ Y.M)) ≫ tensorμ c.A c.A c.H (X.M ⊗ Y.M) ≫
              ((c.A ⊗ c.H) ◁ (c.comulA ▷ (X.M ⊗ Y.M))) ≫
              ((c.comulA ⊗ₘ c.comulH) ▷ ((c.A ⊗ c.A) ⊗ (X.M ⊗ Y.M))) =
            ((c.comulA ≫ (c.comulA ⊗ₘ c.comulA)) ⊗ₘ (c.comulH ▷ (X.M ⊗ Y.M))) ≫
              tensorμ (c.A ⊗ c.A) (c.A ⊗ c.A) (c.H ⊗ c.H) (X.M ⊗ Y.M) := by
        have hswap :
            ((c.A ⊗ c.H) ◁ (c.comulA ▷ (X.M ⊗ Y.M))) ≫
                ((c.comulA ⊗ₘ c.comulH) ▷ ((c.A ⊗ c.A) ⊗ (X.M ⊗ Y.M))) =
              ((c.comulA ⊗ₘ c.comulH) ⊗ₘ (c.comulA ▷ (X.M ⊗ Y.M))) := by
          rw [← tensorHom_def']
        have hnat :
            tensorμ c.A c.A c.H (X.M ⊗ Y.M) ≫
                ((c.comulA ⊗ₘ c.comulH) ⊗ₘ (c.comulA ▷ (X.M ⊗ Y.M))) =
              ((c.comulA ⊗ₘ c.comulA) ⊗ₘ (c.comulH ▷ (X.M ⊗ Y.M))) ≫
                tensorμ (c.A ⊗ c.A) (c.A ⊗ c.A) (c.H ⊗ c.H) (X.M ⊗ Y.M) := by
          simpa [tensorHom_id] using
            (tensorμ_natural c.comulA c.comulA c.comulH (𝟙 (X.M ⊗ Y.M))).symm
        slice_lhs 3 4 => rw [hswap]
        slice_lhs 2 3 => rw [hnat]
        rw [← Category.assoc, ← tensorHom_id c.comulA _, tensorHom_comp_tensorHom,
          Category.id_comp]
      rw [h1]
      slice_lhs 4 5 => rw [h2]
      slice_lhs 1 4 => rw [h3]
      simp only [Category.assoc]
    rw [hLHS, hRHS]
    congr 1
    exact (reassoc_of% (tensorμ_cube c.A c.A c.A c.A c.H c.H X.M Y.M)) _
  modAN := let := c.hopfA.toBimonObj; let := X.modAN; let := Y.modAN; tensorModObj c.A X.N Y.N
  gamma := X.gamma ⊗ᵢ Y.gamma
  gamma_compat := by
    let := c.hopfA.toBimonObj
    let := c.hopfH.toBimonObj
    let := X.modAM
    let := Y.modAM
    let := X.modHM
    let := Y.modHM
    let := X.modAN
    let := Y.modAN
    have := c.isComonHom_pi
    have hcA : IsCommComonObj c.A := c.isCommComonObj_A_of_isCocomm hc
    have hcom_com : IsComonHom c.comulA := comul_isComonHom_of_isCommComonObj c.A
    change (c.comulA ▷ (X.N ⊗ Y.N) ≫ tensorμ c.A c.A X.N Y.N ≫ (X.smulAN ⊗ₘ Y.smulAN)) ≫
        (X.gamma.hom ⊗ₘ Y.gamma.hom) =
      (c.comulA ⊗ₘ (X.gamma.hom ⊗ₘ Y.gamma.hom)) ≫ (α_ c.A c.A (X.M ⊗ Y.M)).hom ≫
        (c.pi.hom ⊗ₘ (c.comulA ▷ (X.M ⊗ Y.M) ≫ tensorμ c.A c.A X.M Y.M ≫
          (X.smulAM ⊗ₘ Y.smulAM))) ≫
        c.comulH ▷ (X.M ⊗ Y.M) ≫ tensorμ c.H c.H X.M Y.M ≫ (X.smulHM ⊗ₘ Y.smulHM)
    have hLHS :
        (c.comulA ▷ (X.N ⊗ Y.N) ≫ tensorμ c.A c.A X.N Y.N ≫ (X.smulAN ⊗ₘ Y.smulAN)) ≫
            (X.gamma.hom ⊗ₘ Y.gamma.hom) =
          (c.A ◁ (X.gamma.hom ⊗ₘ Y.gamma.hom)) ≫
            ((c.comulA ≫ (c.comulA ⊗ₘ c.comulA)) ▷ (X.M ⊗ Y.M)) ≫
            (tensorμ c.A c.A c.A c.A ▷ (X.M ⊗ Y.M)) ≫
            tensorμ (c.A ⊗ c.A) (c.A ⊗ c.A) X.M Y.M ≫
            ((α_ c.A c.A X.M).hom ⊗ₘ (α_ c.A c.A Y.M).hom) ≫
            (((c.pi.hom ⊗ₘ X.smulAM) ≫ X.smulHM) ⊗ₘ ((c.pi.hom ⊗ₘ Y.smulAM) ≫ Y.smulHM)) := by
      have h1 :
          (c.comulA ▷ (X.N ⊗ Y.N) ≫ tensorμ c.A c.A X.N Y.N ≫ (X.smulAN ⊗ₘ Y.smulAN)) ≫
              (X.gamma.hom ⊗ₘ Y.gamma.hom) =
            c.comulA ▷ (X.N ⊗ Y.N) ≫ tensorμ c.A c.A X.N Y.N ≫
              ((c.comulA ⊗ₘ X.gamma.hom) ⊗ₘ (c.comulA ⊗ₘ Y.gamma.hom)) ≫
              ((α_ c.A c.A X.M).hom ⊗ₘ (α_ c.A c.A Y.M).hom) ≫
              (((c.pi.hom ⊗ₘ X.smulAM) ≫ X.smulHM) ⊗ₘ ((c.pi.hom ⊗ₘ Y.smulAM) ≫ Y.smulHM)) := by
        simp only [Category.assoc, tensorHom_comp_tensorHom]
        rw [X.gamma_compat_eq, Y.gamma_compat_eq]
      have h2 :
          tensorμ c.A c.A X.N Y.N ≫ ((c.comulA ⊗ₘ X.gamma.hom) ⊗ₘ (c.comulA ⊗ₘ Y.gamma.hom)) =
            ((c.comulA ⊗ₘ c.comulA) ⊗ₘ (X.gamma.hom ⊗ₘ Y.gamma.hom)) ≫
              tensorμ (c.A ⊗ c.A) (c.A ⊗ c.A) X.M Y.M :=
        (tensorμ_natural c.comulA c.comulA X.gamma.hom Y.gamma.hom).symm
      have h3 :
          c.comulA ▷ (X.N ⊗ Y.N) ≫ ((c.comulA ⊗ₘ c.comulA) ⊗ₘ (X.gamma.hom ⊗ₘ Y.gamma.hom)) =
            (c.A ◁ (X.gamma.hom ⊗ₘ Y.gamma.hom)) ≫
              ((c.comulA ≫ (c.comulA ⊗ₘ c.comulA)) ▷ (X.M ⊗ Y.M)) := by
        calc
          c.comulA ▷ (X.N ⊗ Y.N) ≫ ((c.comulA ⊗ₘ c.comulA) ⊗ₘ (X.gamma.hom ⊗ₘ Y.gamma.hom)) =
              c.comulA ▷ (X.N ⊗ Y.N) ≫ ((c.A ⊗ c.A) ◁ (X.gamma.hom ⊗ₘ Y.gamma.hom)) ≫
                ((c.comulA ⊗ₘ c.comulA) ▷ (X.M ⊗ Y.M)) := by rw [tensorHom_def']
          _ = (c.A ◁ (X.gamma.hom ⊗ₘ Y.gamma.hom)) ≫ c.comulA ▷ (X.M ⊗ Y.M) ≫
                ((c.comulA ⊗ₘ c.comulA) ▷ (X.M ⊗ Y.M)) := by rw [whisker_exchange_assoc]
          _ = (c.A ◁ (X.gamma.hom ⊗ₘ Y.gamma.hom)) ≫
                ((c.comulA ≫ (c.comulA ⊗ₘ c.comulA)) ▷ (X.M ⊗ Y.M)) := by
              rw [← comp_whiskerRight]
      have h4 :
          ((c.comulA ≫ (c.comulA ⊗ₘ c.comulA)) ▷ (X.M ⊗ Y.M)) =
            ((c.comulA ≫ (c.comulA ⊗ₘ c.comulA)) ▷ (X.M ⊗ Y.M)) ≫
              (tensorμ c.A c.A c.A c.A ▷ (X.M ⊗ Y.M)) := by
        have hcc : c.comulA ≫ (c.comulA ⊗ₘ c.comulA) ≫ tensorμ c.A c.A c.A c.A =
            c.comulA ≫ (c.comulA ⊗ₘ c.comulA) := by
          simpa [Comon.tensorObj_comul] using hcom_com.hom_comul
        rw [← comp_whiskerRight, Category.assoc, hcc]
      rw [h1]
      slice_lhs 2 3 => rw [h2]
      slice_lhs 1 2 => rw [h3]
      simp only [Category.assoc]
      rw [← reassoc_of% h4]
    have hRHS :
        (c.comulA ⊗ₘ (X.gamma.hom ⊗ₘ Y.gamma.hom)) ≫ (α_ c.A c.A (X.M ⊗ Y.M)).hom ≫
            (c.pi.hom ⊗ₘ (c.comulA ▷ (X.M ⊗ Y.M) ≫ tensorμ c.A c.A X.M Y.M ≫
              (X.smulAM ⊗ₘ Y.smulAM))) ≫
            c.comulH ▷ (X.M ⊗ Y.M) ≫ tensorμ c.H c.H X.M Y.M ≫ (X.smulHM ⊗ₘ Y.smulHM) =
          (c.A ◁ (X.gamma.hom ⊗ₘ Y.gamma.hom)) ≫
            ((c.comulA ≫ (c.comulA ⊗ₘ c.comulA)) ▷ (X.M ⊗ Y.M)) ≫
            (α_ (c.A ⊗ c.A) (c.A ⊗ c.A) (X.M ⊗ Y.M)).hom ≫
            ((c.A ⊗ c.A) ◁ tensorμ c.A c.A X.M Y.M) ≫
            tensorμ c.A c.A (c.A ⊗ X.M) (c.A ⊗ Y.M) ≫
            (((c.pi.hom ⊗ₘ X.smulAM) ≫ X.smulHM) ⊗ₘ ((c.pi.hom ⊗ₘ Y.smulAM) ≫ Y.smulHM)) := by
      have h1 :
          (c.pi.hom ⊗ₘ (c.comulA ▷ (X.M ⊗ Y.M) ≫ tensorμ c.A c.A X.M Y.M ≫
              (X.smulAM ⊗ₘ Y.smulAM))) ≫
              c.comulH ▷ (X.M ⊗ Y.M) ≫ tensorμ c.H c.H X.M Y.M ≫ (X.smulHM ⊗ₘ Y.smulHM) =
            (c.A ◁ (c.comulA ▷ (X.M ⊗ Y.M))) ≫ (c.A ◁ tensorμ c.A c.A X.M Y.M) ≫
              c.comulA ▷ ((c.A ⊗ X.M) ⊗ (c.A ⊗ Y.M)) ≫
              tensorμ c.A c.A (c.A ⊗ X.M) (c.A ⊗ Y.M) ≫
              (((c.pi.hom ⊗ₘ X.smulAM) ≫ X.smulHM) ⊗ₘ ((c.pi.hom ⊗ₘ Y.smulAM) ≫ Y.smulHM)) := by
        have hs :
            (c.pi.hom ⊗ₘ (c.comulA ▷ (X.M ⊗ Y.M) ≫ tensorμ c.A c.A X.M Y.M ≫
                (X.smulAM ⊗ₘ Y.smulAM))) =
              (c.A ◁ (c.comulA ▷ (X.M ⊗ Y.M))) ≫ (c.A ◁ tensorμ c.A c.A X.M Y.M) ≫
                (c.pi.hom ⊗ₘ (X.smulAM ⊗ₘ Y.smulAM)) := by
          rw [← id_tensorHom c.A, ← id_tensorHom c.A, tensorHom_comp_tensorHom,
            tensorHom_comp_tensorHom, Category.id_comp, Category.id_comp]
        have hp :
            (c.pi.hom ⊗ₘ (X.smulAM ⊗ₘ Y.smulAM)) ≫ c.comulH ▷ (X.M ⊗ Y.M) ≫
                tensorμ c.H c.H X.M Y.M =
              c.comulA ▷ ((c.A ⊗ X.M) ⊗ (c.A ⊗ Y.M)) ≫
                tensorμ c.A c.A (c.A ⊗ X.M) (c.A ⊗ Y.M) ≫
                ((c.pi.hom ⊗ₘ X.smulAM) ⊗ₘ (c.pi.hom ⊗ₘ Y.smulAM)) := by
          rw [tensorHom_def, Category.assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
            IsComonHom.hom_comul, comp_whiskerRight_assoc, ← tensorHom_def_assoc, tensorμ_natural]
        rw [hs]
        simp only [Category.assoc]
        slice_lhs 3 5 => rw [hp]
        simp only [Category.assoc, tensorHom_comp_tensorHom]
      have h2 :
          (c.comulA ⊗ₘ (X.gamma.hom ⊗ₘ Y.gamma.hom)) ≫ (α_ c.A c.A (X.M ⊗ Y.M)).hom ≫
              (c.A ◁ (c.comulA ▷ (X.M ⊗ Y.M))) ≫ (c.A ◁ tensorμ c.A c.A X.M Y.M) ≫
              c.comulA ▷ ((c.A ⊗ X.M) ⊗ (c.A ⊗ Y.M)) =
            (c.A ◁ (X.gamma.hom ⊗ₘ Y.gamma.hom)) ≫
              ((c.comulA ≫ (c.comulA ⊗ₘ c.comulA)) ▷ (X.M ⊗ Y.M)) ≫
              (α_ (c.A ⊗ c.A) (c.A ⊗ c.A) (X.M ⊗ Y.M)).hom ≫
              ((c.A ⊗ c.A) ◁ tensorμ c.A c.A X.M Y.M) := by
        rw [tensorHom_def', Category.assoc]
        slice_lhs 5 6 => rw [whisker_exchange]
        slice_lhs 4 5 => rw [whisker_exchange]
        slice_lhs 3 4 => rw [← associator_naturality_left]
        slice_lhs 4 5 => rw [← associator_naturality_middle]
        slice_lhs 3 4 => rw [← comp_whiskerRight, ← tensorHom_def]
        slice_lhs 2 3 => rw [← comp_whiskerRight]
        simp only [Category.assoc]
      rw [h1]
      slice_lhs 1 5 => rw [h2]
      simp only [Category.assoc]
    rw [hLHS, hRHS]
    congr 2
    exact (reassoc_of% (tensor_associativity c.A c.A c.A c.A X.M Y.M)) _

@[simp]
lemma CocycleMod.tensorObj_M (X Y : CocycleMod c) :
    (CocycleMod.tensorObj hc X Y).M = X.M ⊗ Y.M := rfl

@[simp]
lemma CocycleMod.tensorObj_N (X Y : CocycleMod c) :
    (CocycleMod.tensorObj hc X Y).N = X.N ⊗ Y.N := rfl

@[simp]
lemma CocycleMod.tensorObj_gamma (X Y : CocycleMod c) :
    (CocycleMod.tensorObj hc X Y).gamma = X.gamma ⊗ᵢ Y.gamma := rfl

@[simp]
lemma CocycleMod.tensorObj_smulAM (X Y : CocycleMod c) :
    (CocycleMod.tensorObj hc X Y).smulAM =
      c.comulA ▷ (X.M ⊗ Y.M) ≫ tensorμ c.A c.A X.M Y.M ≫ (X.smulAM ⊗ₘ Y.smulAM) := rfl

@[simp]
lemma CocycleMod.tensorObj_smulHM (X Y : CocycleMod c) :
    (CocycleMod.tensorObj hc X Y).smulHM =
      c.comulH ▷ (X.M ⊗ Y.M) ≫ tensorμ c.H c.H X.M Y.M ≫ (X.smulHM ⊗ₘ Y.smulHM) := rfl

@[simp]
lemma CocycleMod.tensorObj_smulAN (X Y : CocycleMod c) :
    (CocycleMod.tensorObj hc X Y).smulAN =
      c.comulA ▷ (X.N ⊗ Y.N) ≫ tensorμ c.A c.A X.N Y.N ≫ (X.smulAN ⊗ₘ Y.smulAN) := rfl

/-- Left whiskering of morphisms in `CocycleMod c`. -/
def CocycleMod.whiskerLeft (X : CocycleMod c) {Y₁ Y₂ : CocycleMod c} (f : Y₁ ⟶ Y₂) :
    CocycleMod.tensorObj hc X Y₁ ⟶ CocycleMod.tensorObj hc X Y₂ where
  h := X.M ◁ f.h
  l := X.N ◁ f.l
  isModHomA_h := by
    let := c.hopfA.toBimonObj
    let := X.modAM; let := Y₁.modAM; let := Y₂.modAM; have := f.isModHomA_h
    exact isModHom_whiskerLeft X.M f.h
  isModHomH_h := by
    let := c.hopfH.toBimonObj
    let := X.modHM; let := Y₁.modHM; let := Y₂.modHM; have := f.isModHomH_h
    exact isModHom_whiskerLeft X.M f.h
  isModHomA_l := by
    let := c.hopfA.toBimonObj
    let := X.modAN; let := Y₁.modAN; let := Y₂.modAN; have := f.isModHomA_l
    exact isModHom_whiskerLeft X.N f.l
  hom_gamma := by
    change (X.gamma.hom ⊗ₘ Y₁.gamma.hom) ≫ (X.M ◁ f.h) =
      (X.N ◁ f.l) ≫ (X.gamma.hom ⊗ₘ Y₂.gamma.hom)
    rw [← id_tensorHom X.M, ← id_tensorHom X.N, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, f.hom_gamma]

@[simp]
lemma CocycleMod.whiskerLeft_h (X : CocycleMod c) {Y₁ Y₂ : CocycleMod c} (f : Y₁ ⟶ Y₂) :
    (CocycleMod.whiskerLeft hc X f).h = X.M ◁ f.h := rfl

@[simp]
lemma CocycleMod.whiskerLeft_l (X : CocycleMod c) {Y₁ Y₂ : CocycleMod c} (f : Y₁ ⟶ Y₂) :
    (CocycleMod.whiskerLeft hc X f).l = X.N ◁ f.l := rfl

/-- Right whiskering of morphisms in `CocycleMod c`. -/
def CocycleMod.whiskerRight {X₁ X₂ : CocycleMod c} (f : X₁ ⟶ X₂) (Y : CocycleMod c) :
    CocycleMod.tensorObj hc X₁ Y ⟶ CocycleMod.tensorObj hc X₂ Y where
  h := f.h ▷ Y.M
  l := f.l ▷ Y.N
  isModHomA_h := by
    let := c.hopfA.toBimonObj
    let := X₁.modAM; let := X₂.modAM; let := Y.modAM; have := f.isModHomA_h
    exact isModHom_whiskerRight f.h Y.M
  isModHomH_h := by
    let := c.hopfH.toBimonObj
    let := X₁.modHM; let := X₂.modHM; let := Y.modHM; have := f.isModHomH_h
    exact isModHom_whiskerRight f.h Y.M
  isModHomA_l := by
    let := c.hopfA.toBimonObj
    let := X₁.modAN; let := X₂.modAN; let := Y.modAN; have := f.isModHomA_l
    exact isModHom_whiskerRight f.l Y.N
  hom_gamma := by
    change (X₁.gamma.hom ⊗ₘ Y.gamma.hom) ≫ (f.h ▷ Y.M) =
      (f.l ▷ Y.N) ≫ (X₂.gamma.hom ⊗ₘ Y.gamma.hom)
    rw [← tensorHom_id _ Y.M, ← tensorHom_id _ Y.N, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, f.hom_gamma]

@[simp]
lemma CocycleMod.whiskerRight_h {X₁ X₂ : CocycleMod c} (f : X₁ ⟶ X₂) (Y : CocycleMod c) :
    (CocycleMod.whiskerRight hc f Y).h = f.h ▷ Y.M := rfl

@[simp]
lemma CocycleMod.whiskerRight_l {X₁ X₂ : CocycleMod c} (f : X₁ ⟶ X₂) (Y : CocycleMod c) :
    (CocycleMod.whiskerRight hc f Y).l = f.l ▷ Y.N := rfl

/-- Tensor product of morphisms in `CocycleMod c`. -/
def CocycleMod.tensorHom {X₁ Y₁ X₂ Y₂ : CocycleMod c} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    CocycleMod.tensorObj hc X₁ X₂ ⟶ CocycleMod.tensorObj hc Y₁ Y₂ where
  h := f.h ⊗ₘ g.h
  l := f.l ⊗ₘ g.l
  isModHomA_h :=
    let := c.hopfA.toBimonObj
    let := X₁.modAM; let := X₂.modAM; let := Y₁.modAM; let := Y₂.modAM
    have := f.isModHomA_h; have := g.isModHomA_h
    isModHom_tensorHom f.h g.h
  isModHomH_h :=
    let := c.hopfH.toBimonObj
    let := X₁.modHM; let := X₂.modHM; let := Y₁.modHM; let := Y₂.modHM
    have := f.isModHomH_h; have := g.isModHomH_h
    isModHom_tensorHom f.h g.h
  isModHomA_l :=
    let := c.hopfA.toBimonObj
    let := X₁.modAN; let := X₂.modAN; let := Y₁.modAN; let := Y₂.modAN
    have := f.isModHomA_l; have := g.isModHomA_l
    isModHom_tensorHom f.l g.l
  hom_gamma := by
    change (X₁.gamma.hom ⊗ₘ X₂.gamma.hom) ≫ (f.h ⊗ₘ g.h) =
      (f.l ⊗ₘ g.l) ≫ (Y₁.gamma.hom ⊗ₘ Y₂.gamma.hom)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, f.hom_gamma, g.hom_gamma]

@[simp]
lemma CocycleMod.tensorHom_h {X₁ Y₁ X₂ Y₂ : CocycleMod c} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (CocycleMod.tensorHom hc f g).h = f.h ⊗ₘ g.h := rfl

@[simp]
lemma CocycleMod.tensorHom_l {X₁ Y₁ X₂ Y₂ : CocycleMod c} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (CocycleMod.tensorHom hc f g).l = f.l ⊗ₘ g.l := rfl

/-- Associator isomorphism in `CocycleMod c`. -/
def CocycleMod.associator (X Y Z : CocycleMod c) :
    CocycleMod.tensorObj hc (CocycleMod.tensorObj hc X Y) Z ≅
      CocycleMod.tensorObj hc X (CocycleMod.tensorObj hc Y Z) where
  hom :=
    { h := (α_ X.M Y.M Z.M).hom
      l := (α_ X.N Y.N Z.N).hom
      isModHomA_h :=
        let := c.hopfA.toBimonObj
        let := X.modAM; let := Y.modAM; let := Z.modAM
        isModHom_associator_hom c.A X.M Y.M Z.M
      isModHomH_h :=
        let := c.hopfH.toBimonObj
        let := X.modHM; let := Y.modHM; let := Z.modHM
        isModHom_associator_hom c.H X.M Y.M Z.M
      isModHomA_l :=
        let := c.hopfA.toBimonObj
        let := X.modAN; let := Y.modAN; let := Z.modAN
        isModHom_associator_hom c.A X.N Y.N Z.N
      hom_gamma := by
        change ((X.gamma.hom ⊗ₘ Y.gamma.hom) ⊗ₘ Z.gamma.hom) ≫ (α_ X.M Y.M Z.M).hom =
          (α_ X.N Y.N Z.N).hom ≫ (X.gamma.hom ⊗ₘ (Y.gamma.hom ⊗ₘ Z.gamma.hom))
        exact associator_naturality X.gamma.hom Y.gamma.hom Z.gamma.hom }
  inv :=
    { h := (α_ X.M Y.M Z.M).inv
      l := (α_ X.N Y.N Z.N).inv
      isModHomA_h :=
        let := c.hopfA.toBimonObj
        let := X.modAM; let := Y.modAM; let := Z.modAM
        isModHom_associator_inv c.A X.M Y.M Z.M
      isModHomH_h :=
        let := c.hopfH.toBimonObj
        let := X.modHM; let := Y.modHM; let := Z.modHM
        isModHom_associator_inv c.H X.M Y.M Z.M
      isModHomA_l :=
        let := c.hopfA.toBimonObj
        let := X.modAN; let := Y.modAN; let := Z.modAN
        isModHom_associator_inv c.A X.N Y.N Z.N
      hom_gamma := by
        change (X.gamma.hom ⊗ₘ (Y.gamma.hom ⊗ₘ Z.gamma.hom)) ≫ (α_ X.M Y.M Z.M).inv =
          (α_ X.N Y.N Z.N).inv ≫ ((X.gamma.hom ⊗ₘ Y.gamma.hom) ⊗ₘ Z.gamma.hom)
        exact associator_inv_naturality X.gamma.hom Y.gamma.hom Z.gamma.hom }
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

@[simp]
lemma CocycleMod.associator_hom_h (X Y Z : CocycleMod c) :
    (CocycleMod.associator hc X Y Z).hom.h = (α_ X.M Y.M Z.M).hom := rfl

@[simp]
lemma CocycleMod.associator_hom_l (X Y Z : CocycleMod c) :
    (CocycleMod.associator hc X Y Z).hom.l = (α_ X.N Y.N Z.N).hom := rfl

@[simp]
lemma CocycleMod.associator_inv_h (X Y Z : CocycleMod c) :
    (CocycleMod.associator hc X Y Z).inv.h = (α_ X.M Y.M Z.M).inv := rfl

@[simp]
lemma CocycleMod.associator_inv_l (X Y Z : CocycleMod c) :
    (CocycleMod.associator hc X Y Z).inv.l = (α_ X.N Y.N Z.N).inv := rfl

/-- Left unitor isomorphism in `CocycleMod c` with tensor unit `CocycleMod.trivial c`. -/
def CocycleMod.leftUnitor (X : CocycleMod c) :
    CocycleMod.tensorObj hc (CocycleMod.trivial c) X ≅ X where
  hom :=
    { h := (λ_ X.M).hom
      l := (λ_ X.N).hom
      isModHomA_h :=
        let := c.hopfA.toBimonObj; let := X.modAM
        isModHom_leftUnitor_hom c.A X.M
      isModHomH_h :=
        let := c.hopfH.toBimonObj; let := X.modHM
        isModHom_leftUnitor_hom c.H X.M
      isModHomA_l :=
        let := c.hopfA.toBimonObj; let := X.modAN
        isModHom_leftUnitor_hom c.A X.N
      hom_gamma := by
        change (𝟙 (𝟙_ C) ⊗ₘ X.gamma.hom) ≫ (λ_ X.M).hom = (λ_ X.N).hom ≫ X.gamma.hom
        rw [id_tensorHom, leftUnitor_naturality] }
  inv :=
    { h := (λ_ X.M).inv
      l := (λ_ X.N).inv
      isModHomA_h :=
        let := c.hopfA.toBimonObj; let := X.modAM
        isModHom_leftUnitor_inv c.A X.M
      isModHomH_h :=
        let := c.hopfH.toBimonObj; let := X.modHM
        isModHom_leftUnitor_inv c.H X.M
      isModHomA_l :=
        let := c.hopfA.toBimonObj; let := X.modAN
        isModHom_leftUnitor_inv c.A X.N
      hom_gamma := by
        change X.gamma.hom ≫ (λ_ X.M).inv = (λ_ X.N).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ X.gamma.hom)
        rw [id_tensorHom, leftUnitor_inv_naturality] }
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

@[simp]
lemma CocycleMod.leftUnitor_hom_h (X : CocycleMod c) :
    (CocycleMod.leftUnitor hc X).hom.h = (λ_ X.M).hom := rfl

@[simp]
lemma CocycleMod.leftUnitor_hom_l (X : CocycleMod c) :
    (CocycleMod.leftUnitor hc X).hom.l = (λ_ X.N).hom := rfl

@[simp]
lemma CocycleMod.leftUnitor_inv_h (X : CocycleMod c) :
    (CocycleMod.leftUnitor hc X).inv.h = (λ_ X.M).inv := rfl

@[simp]
lemma CocycleMod.leftUnitor_inv_l (X : CocycleMod c) :
    (CocycleMod.leftUnitor hc X).inv.l = (λ_ X.N).inv := rfl

/-- Right unitor isomorphism in `CocycleMod c` with tensor unit `CocycleMod.trivial c`. -/
def CocycleMod.rightUnitor (X : CocycleMod c) :
    CocycleMod.tensorObj hc X (CocycleMod.trivial c) ≅ X where
  hom :=
    { h := (ρ_ X.M).hom
      l := (ρ_ X.N).hom
      isModHomA_h :=
        let := c.hopfA.toBimonObj; let := X.modAM
        isModHom_rightUnitor_hom c.A X.M
      isModHomH_h :=
        let := c.hopfH.toBimonObj; let := X.modHM
        isModHom_rightUnitor_hom c.H X.M
      isModHomA_l :=
        let := c.hopfA.toBimonObj; let := X.modAN
        isModHom_rightUnitor_hom c.A X.N
      hom_gamma := by
        change (X.gamma.hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ X.M).hom = (ρ_ X.N).hom ≫ X.gamma.hom
        rw [tensorHom_id, rightUnitor_naturality] }
  inv :=
    { h := (ρ_ X.M).inv
      l := (ρ_ X.N).inv
      isModHomA_h :=
        let := c.hopfA.toBimonObj; let := X.modAM
        isModHom_rightUnitor_inv c.A X.M
      isModHomH_h :=
        let := c.hopfH.toBimonObj; let := X.modHM
        isModHom_rightUnitor_inv c.H X.M
      isModHomA_l :=
        let := c.hopfA.toBimonObj; let := X.modAN
        isModHom_rightUnitor_inv c.A X.N
      hom_gamma := by
        change X.gamma.hom ≫ (ρ_ X.M).inv = (ρ_ X.N).inv ≫ (X.gamma.hom ⊗ₘ 𝟙 (𝟙_ C))
        rw [tensorHom_id, rightUnitor_inv_naturality] }
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

@[simp]
lemma CocycleMod.rightUnitor_hom_h (X : CocycleMod c) :
    (CocycleMod.rightUnitor hc X).hom.h = (ρ_ X.M).hom := rfl

@[simp]
lemma CocycleMod.rightUnitor_hom_l (X : CocycleMod c) :
    (CocycleMod.rightUnitor hc X).hom.l = (ρ_ X.N).hom := rfl

@[simp]
lemma CocycleMod.rightUnitor_inv_h (X : CocycleMod c) :
    (CocycleMod.rightUnitor hc X).inv.h = (ρ_ X.M).inv := rfl

@[simp]
lemma CocycleMod.rightUnitor_inv_l (X : CocycleMod c) :
    (CocycleMod.rightUnitor hc X).inv.l = (ρ_ X.N).inv := rfl

/-- Symmetric braiding isomorphism `((β_ X.M Y.M), (β_ X.N Y.N))` in `CocycleMod c`. -/
def CocycleMod.braiding (X Y : CocycleMod c) :
    CocycleMod.tensorObj hc X Y ≅ CocycleMod.tensorObj hc Y X where
  hom :=
    { h := (β_ X.M Y.M).hom
      l := (β_ X.N Y.N).hom
      isModHomA_h :=
        let := c.hopfA.toBimonObj
        let := X.modAM; let := Y.modAM
        have := c.isCommComonObj_A_of_isCocomm hc
        isModHom_braiding c.A X.M Y.M
      isModHomH_h :=
        let := c.hopfH.toBimonObj
        let := X.modHM; let := Y.modHM
        have : IsCommComonObj c.H := hc
        isModHom_braiding c.H X.M Y.M
      isModHomA_l :=
        let := c.hopfA.toBimonObj
        let := X.modAN; let := Y.modAN
        have := c.isCommComonObj_A_of_isCocomm hc
        isModHom_braiding c.A X.N Y.N
      hom_gamma := by
        change (X.gamma.hom ⊗ₘ Y.gamma.hom) ≫ (β_ X.M Y.M).hom =
          (β_ X.N Y.N).hom ≫ (Y.gamma.hom ⊗ₘ X.gamma.hom)
        exact BraidedCategory.braiding_naturality X.gamma.hom Y.gamma.hom }
  inv :=
    { h := (β_ X.M Y.M).inv
      l := (β_ X.N Y.N).inv
      isModHomA_h := by
        let := c.hopfA.toBimonObj
        let := X.modAM; let := Y.modAM
        have := c.isCommComonObj_A_of_isCocomm hc
        rw [← SymmetricCategory.braiding_swap_eq_inv_braiding]
        exact isModHom_braiding c.A Y.M X.M
      isModHomH_h := by
        let := c.hopfH.toBimonObj
        let := X.modHM; let := Y.modHM
        have : IsCommComonObj c.H := hc
        rw [← SymmetricCategory.braiding_swap_eq_inv_braiding]
        exact isModHom_braiding c.H Y.M X.M
      isModHomA_l := by
        let := c.hopfA.toBimonObj
        let := X.modAN; let := Y.modAN
        have := c.isCommComonObj_A_of_isCocomm hc
        rw [← SymmetricCategory.braiding_swap_eq_inv_braiding]
        exact isModHom_braiding c.A Y.N X.N
      hom_gamma := by
        change (Y.gamma.hom ⊗ₘ X.gamma.hom) ≫ (β_ X.M Y.M).inv =
          (β_ X.N Y.N).inv ≫ (X.gamma.hom ⊗ₘ Y.gamma.hom)
        exact BraidedCategory.braiding_inv_naturality Y.gamma.hom X.gamma.hom }
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

@[simp]
lemma CocycleMod.braiding_hom_h (X Y : CocycleMod c) :
    (CocycleMod.braiding hc X Y).hom.h = (β_ X.M Y.M).hom := rfl

@[simp]
lemma CocycleMod.braiding_hom_l (X Y : CocycleMod c) :
    (CocycleMod.braiding hc X Y).hom.l = (β_ X.N Y.N).hom := rfl

@[simp]
lemma CocycleMod.braiding_inv_h (X Y : CocycleMod c) :
    (CocycleMod.braiding hc X Y).inv.h = (β_ X.M Y.M).inv := rfl

@[simp]
lemma CocycleMod.braiding_inv_l (X Y : CocycleMod c) :
    (CocycleMod.braiding hc X Y).inv.l = (β_ X.N Y.N).inv := rfl

end MonoidalStructure

section MonoidalCategoryInstances

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]

/-- Monoidal category structure on `CocycleMod c` when `c` is cocommutative, with tensor unit
`CocycleMod.trivial c`. -/
@[instance_reducible]
def cocycleModMonoidalCategory (c : InvertibleCocycle C) (hc : c.IsCocomm) :
    MonoidalCategory (CocycleMod c) where
  tensorObj := CocycleMod.tensorObj hc
  whiskerLeft := CocycleMod.whiskerLeft hc
  whiskerRight := CocycleMod.whiskerRight hc
  tensorHom := CocycleMod.tensorHom hc
  tensorUnit := CocycleMod.trivial c
  associator := CocycleMod.associator hc
  leftUnitor := CocycleMod.leftUnitor hc
  rightUnitor := CocycleMod.rightUnitor hc
  tensorHom_def f g := by ext <;> exact MonoidalCategory.tensorHom_def _ _
  id_tensorHom_id X Y := by ext <;> exact MonoidalCategory.id_tensorHom_id _ _
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    ext <;> exact MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _
  whiskerLeft_id X Y := by ext <;> exact MonoidalCategory.whiskerLeft_id _ _
  id_whiskerRight X Y := by ext <;> exact MonoidalCategory.id_whiskerRight _ _
  associator_naturality f₁ f₂ f₃ := by ext <;> exact MonoidalCategory.associator_naturality _ _ _
  leftUnitor_naturality f := by ext <;> exact MonoidalCategory.leftUnitor_naturality _
  rightUnitor_naturality f := by ext <;> exact MonoidalCategory.rightUnitor_naturality _
  pentagon W X Y Z := by ext <;> exact MonoidalCategory.pentagon _ _ _ _
  triangle X Y := by ext <;> exact MonoidalCategory.triangle _ _

/-- Braided monoidal category structure on `CocycleMod c` when `c` is cocommutative, with braiding
given componentwise by `((β_ X.M Y.M), (β_ X.N Y.N))`. -/
@[instance_reducible]
def cocycleModBraidedCategory (c : InvertibleCocycle C) (hc : c.IsCocomm) :
    let := cocycleModMonoidalCategory c hc
    BraidedCategory (CocycleMod c) :=
  let := cocycleModMonoidalCategory c hc
  { braiding := CocycleMod.braiding hc
    braiding_naturality_right := fun X {_ _} f ↦ by
      ext <;> exact BraidedCategory.braiding_naturality_right _ _
    braiding_naturality_left := fun {_ _} f Z ↦ by
      ext <;> exact BraidedCategory.braiding_naturality_left _ _
    hexagon_forward X Y Z := by ext <;> exact BraidedCategory.hexagon_forward _ _ _
    hexagon_reverse X Y Z := by ext <;> exact BraidedCategory.hexagon_reverse _ _ _ }

/-- Symmetric monoidal category structure on `CocycleMod c` when `c` is cocommutative, with
tensor unit `CocycleMod.trivial c`. -/
@[instance_reducible]
def cocycleModSymmetricCategory (c : InvertibleCocycle C) (hc : c.IsCocomm) :
    let := cocycleModMonoidalCategory c hc
    SymmetricCategory (CocycleMod c) :=
  let := cocycleModMonoidalCategory c hc
  { toBraidedCategory := cocycleModBraidedCategory c hc
    symmetry X Y := by ext <;> exact SymmetricCategory.symmetry _ _ }

@[simp]
lemma cocycleModMonoidalCategory_tensorUnit (c : InvertibleCocycle C) (hc : c.IsCocomm) :
    @MonoidalCategoryStruct.tensorUnit (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct = CocycleMod.trivial c := rfl

@[simp]
lemma cocycleModMonoidalCategory_tensorObj_M (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X Y : CocycleMod c) :
    (@MonoidalCategoryStruct.tensorObj (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X Y).M = X.M ⊗ Y.M := rfl

@[simp]
lemma cocycleModMonoidalCategory_tensorObj_N (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X Y : CocycleMod c) :
    (@MonoidalCategoryStruct.tensorObj (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X Y).N = X.N ⊗ Y.N := rfl

@[simp]
lemma cocycleModMonoidalCategory_tensorObj_gamma (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X Y : CocycleMod c) :
    (@MonoidalCategoryStruct.tensorObj (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X Y).gamma =
      X.gamma ⊗ᵢ Y.gamma := rfl

@[simp]
lemma cocycleModMonoidalCategory_tensorObj_smulAM (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X Y : CocycleMod c) :
    (@MonoidalCategoryStruct.tensorObj (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X Y).smulAM =
      c.comulA ▷ (X.M ⊗ Y.M) ≫ tensorμ c.A c.A X.M Y.M ≫ (X.smulAM ⊗ₘ Y.smulAM) := rfl

@[simp]
lemma cocycleModMonoidalCategory_tensorObj_smulHM (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X Y : CocycleMod c) :
    (@MonoidalCategoryStruct.tensorObj (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X Y).smulHM =
      c.comulH ▷ (X.M ⊗ Y.M) ≫ tensorμ c.H c.H X.M Y.M ≫ (X.smulHM ⊗ₘ Y.smulHM) := rfl

@[simp]
lemma cocycleModMonoidalCategory_tensorObj_smulAN (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X Y : CocycleMod c) :
    (@MonoidalCategoryStruct.tensorObj (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X Y).smulAN =
      c.comulA ▷ (X.N ⊗ Y.N) ≫ tensorμ c.A c.A X.N Y.N ≫ (X.smulAN ⊗ₘ Y.smulAN) := rfl

@[simp]
lemma cocycleModMonoidalCategory_whiskerLeft_h (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X : CocycleMod c) {Y₁ Y₂ : CocycleMod c} (f : Y₁ ⟶ Y₂) :
    (@MonoidalCategoryStruct.whiskerLeft (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X Y₁ Y₂ f).h = X.M ◁ f.h := rfl

@[simp]
lemma cocycleModMonoidalCategory_whiskerLeft_l (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X : CocycleMod c) {Y₁ Y₂ : CocycleMod c} (f : Y₁ ⟶ Y₂) :
    (@MonoidalCategoryStruct.whiskerLeft (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X Y₁ Y₂ f).l = X.N ◁ f.l := rfl

@[simp]
lemma cocycleModMonoidalCategory_whiskerRight_h (c : InvertibleCocycle C) (hc : c.IsCocomm)
    {X₁ X₂ : CocycleMod c} (f : X₁ ⟶ X₂) (Y : CocycleMod c) :
    (@MonoidalCategoryStruct.whiskerRight (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X₁ X₂ f Y).h = f.h ▷ Y.M := rfl

@[simp]
lemma cocycleModMonoidalCategory_whiskerRight_l (c : InvertibleCocycle C) (hc : c.IsCocomm)
    {X₁ X₂ : CocycleMod c} (f : X₁ ⟶ X₂) (Y : CocycleMod c) :
    (@MonoidalCategoryStruct.whiskerRight (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X₁ X₂ f Y).l = f.l ▷ Y.N := rfl

@[simp]
lemma cocycleModMonoidalCategory_tensorHom_h (c : InvertibleCocycle C) (hc : c.IsCocomm)
    {X₁ Y₁ X₂ Y₂ : CocycleMod c} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (@MonoidalCategoryStruct.tensorHom (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X₁ Y₁ X₂ Y₂ f g).h =
      f.h ⊗ₘ g.h := rfl

@[simp]
lemma cocycleModMonoidalCategory_tensorHom_l (c : InvertibleCocycle C) (hc : c.IsCocomm)
    {X₁ Y₁ X₂ Y₂ : CocycleMod c} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (@MonoidalCategoryStruct.tensorHom (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X₁ Y₁ X₂ Y₂ f g).l =
      f.l ⊗ₘ g.l := rfl

@[simp]
lemma cocycleModMonoidalCategory_associator_hom_h (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X Y Z : CocycleMod c) :
    (@MonoidalCategoryStruct.associator (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X Y Z).hom.h =
      (α_ X.M Y.M Z.M).hom := rfl

@[simp]
lemma cocycleModMonoidalCategory_associator_hom_l (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X Y Z : CocycleMod c) :
    (@MonoidalCategoryStruct.associator (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X Y Z).hom.l =
      (α_ X.N Y.N Z.N).hom := rfl

@[simp]
lemma cocycleModMonoidalCategory_associator_inv_h (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X Y Z : CocycleMod c) :
    (@MonoidalCategoryStruct.associator (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X Y Z).inv.h =
      (α_ X.M Y.M Z.M).inv := rfl

@[simp]
lemma cocycleModMonoidalCategory_associator_inv_l (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X Y Z : CocycleMod c) :
    (@MonoidalCategoryStruct.associator (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X Y Z).inv.l =
      (α_ X.N Y.N Z.N).inv := rfl

@[simp]
lemma cocycleModMonoidalCategory_leftUnitor_hom_h (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X : CocycleMod c) :
    (@MonoidalCategoryStruct.leftUnitor (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X).hom.h =
      (λ_ X.M).hom := rfl

@[simp]
lemma cocycleModMonoidalCategory_leftUnitor_hom_l (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X : CocycleMod c) :
    (@MonoidalCategoryStruct.leftUnitor (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X).hom.l =
      (λ_ X.N).hom := rfl

@[simp]
lemma cocycleModMonoidalCategory_leftUnitor_inv_h (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X : CocycleMod c) :
    (@MonoidalCategoryStruct.leftUnitor (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X).inv.h =
      (λ_ X.M).inv := rfl

@[simp]
lemma cocycleModMonoidalCategory_leftUnitor_inv_l (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X : CocycleMod c) :
    (@MonoidalCategoryStruct.leftUnitor (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X).inv.l =
      (λ_ X.N).inv := rfl

@[simp]
lemma cocycleModMonoidalCategory_rightUnitor_hom_h (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X : CocycleMod c) :
    (@MonoidalCategoryStruct.rightUnitor (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X).hom.h =
      (ρ_ X.M).hom := rfl

@[simp]
lemma cocycleModMonoidalCategory_rightUnitor_hom_l (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X : CocycleMod c) :
    (@MonoidalCategoryStruct.rightUnitor (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X).hom.l =
      (ρ_ X.N).hom := rfl

@[simp]
lemma cocycleModMonoidalCategory_rightUnitor_inv_h (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X : CocycleMod c) :
    (@MonoidalCategoryStruct.rightUnitor (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X).inv.h =
      (ρ_ X.M).inv := rfl

@[simp]
lemma cocycleModMonoidalCategory_rightUnitor_inv_l (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X : CocycleMod c) :
    (@MonoidalCategoryStruct.rightUnitor (CocycleMod c) _
      (cocycleModMonoidalCategory c hc).toMonoidalCategoryStruct X).inv.l =
      (ρ_ X.N).inv := rfl

@[simp]
lemma cocycleModSymmetricCategory_toBraidedCategory (c : InvertibleCocycle C) (hc : c.IsCocomm) :
    (cocycleModSymmetricCategory c hc).toBraidedCategory =
      cocycleModBraidedCategory c hc := rfl

@[simp]
lemma cocycleModBraidedCategory_braiding_hom_h (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X Y : CocycleMod c) :
    (@BraidedCategory.braiding (CocycleMod c) _ (cocycleModMonoidalCategory c hc)
      (cocycleModBraidedCategory c hc) X Y).hom.h = (β_ X.M Y.M).hom := rfl

@[simp]
lemma cocycleModBraidedCategory_braiding_hom_l (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X Y : CocycleMod c) :
    (@BraidedCategory.braiding (CocycleMod c) _ (cocycleModMonoidalCategory c hc)
      (cocycleModBraidedCategory c hc) X Y).hom.l = (β_ X.N Y.N).hom := rfl

@[simp]
lemma cocycleModBraidedCategory_braiding_inv_h (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X Y : CocycleMod c) :
    (@BraidedCategory.braiding (CocycleMod c) _ (cocycleModMonoidalCategory c hc)
      (cocycleModBraidedCategory c hc) X Y).inv.h = (β_ X.M Y.M).inv := rfl

@[simp]
lemma cocycleModBraidedCategory_braiding_inv_l (c : InvertibleCocycle C) (hc : c.IsCocomm)
    (X Y : CocycleMod c) :
    (@BraidedCategory.braiding (CocycleMod c) _ (cocycleModMonoidalCategory c hc)
      (cocycleModBraidedCategory c hc) X Y).inv.l = (β_ X.N Y.N).inv := rfl

end MonoidalCategoryInstances

end Papers.arxiv_2311_05233
