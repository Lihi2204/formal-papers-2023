module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Virgo, "Unifilar Machines and the
   Adjoint Structure of Bayesian Filtering", arXiv:2305.02826 (v2),
   https://arxiv.org/abs/2305.02826, DOI: https://doi.org/10.4204/EPTCS.397.18. Original paper
   copyright (c) 2023 Nathaniel Virgo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2305_02826.FilteringAdjunction

/-!
# Bayesian Inference, Conjugate Priors, and Exchangeability

Formalization of Section 2.1 (lines 1979–2219) and Appendix A.4 (lines 3374–3548) of Nathaniel
Virgo, *Unifilar Machines and the Adjoint Structure of Bayesian Filtering* (`arXiv:2305.02826v2`),
under standard Lean axioms.

## Main declarations

* `Generator`, `UnifilarGenerator`, `combUnitInputEquivMealy`, `unifilarCombUnitInputEquivMealy`:
  stochastic and unifilar generators (`I = 𝟙_ C`) and terminal-input Mealy equivalences.
* `statModelComb`: i.i.d. statistical-model generator `f^\circ`.
* `exists_isBayesianInverse_unique`, `exists_isBayesianInverse_samp`, `bayesUpdateMap`,
  `isUpdateMap_bayesUpdateMap`, `bayesianFilter_statModelComb_step_eq_detLift`,
  `isBayesianInverse_samp_of_isUpdateMap_bayesianFilter`, `isGASEq_bayesUpdateMap_of_isUpdateMap`:
  universal Bayesian inverses and deterministic update maps `Bayes_f`.
* `IsConjugatePrior`, `exists_hom_bayesianFilter_statModelComb_iff`, `unifilarGeneratorOfPrior`:
  Jacobs' conjugate-prior equation and conjugate-prior generators.
* `sampGenerator`, `bayesianFilter_sampGenerator_step_eq_detLift`: nonparametric `Bayes_X`.
* `IsExchangeableGenerator`, `isExchangeable_statModelComb`, `isExchangeable_bayesianFilter`,
  `isExchangeable_bayesianFilter_statModelComb`, `isExchangeable_bayesianFilter_sampGenerator`,
  `isGASEq₂_twoStepBayes_swap`, `not_isExchangeableGenerator_toggleBool`: exchangeability.

## Source correspondence

* `act2023.tex` (`arXiv:2305.02826v2`, Section 2.1 and
  Appendix A.4):
  - Terminal-input generator equivalences (Section 2.1, line 1990): `Generator`,
    `UnifilarGenerator`, `combUnitInputEquivMealy`, `unifilarCombUnitInputEquivMealy`.
  - Statistical models as i.i.d. generators (Eq. `(22)`): `statModelComb`.
  - Bayesian updating `Bayes_f` (Eq. `(23)` `\label{bayes-for-f}`) and Appendix A.4
    (`\label{bayes-f-does-bayes}`, Eqs. `(39)`–`(42)`, including Eq. `(40)`
    `\label{bayesian-inverse-definition}` and Eq. `(41)`
    `\label{universal-bayesian-inverse-definition}`): `isBayesianInverse_iff_copy_fst`,
    `exists_isBayesianInverse_unique`, `isBayesianInverse_samp_iff`,
    `exists_isBayesianInverse_samp`, `bayesUpdateMap`,
    `bayesianFilter_statModelComb_step_eq_detLift`, `isUpdateMap_bayesUpdateMap`,
    `bayesianFilter_statModelComb_step_eq_of_isUpdateMap`,
    `samp_copy_statModel_eq_of_isUpdateMap`,
    `isBayesianInverse_samp_of_isUpdateMap_bayesianFilter`,
    `isGASEq_bayesUpdateMap_of_isUpdateMap`.
  - Conjugate priors (Eq. `(24)` `\label{jacobs-equation-per-se}`): `IsConjugatePrior`,
    `exists_hom_bayesianFilter_statModelComb_iff`, `unifilarGeneratorOfPrior`.
  - Nonparametric Bayesian updating `Bayes_X` (Eq. `(25)` `\label{bayes-for-X}`):
    `sampGenerator`, `bayesianFilter_sampGenerator_step_eq_detLift`,
    `bayesianFilter_sampGenerator_step_eq_of_isUpdateMap`.
  - Exchangeability (Eq. `(26)`, lines 2152–2216): `IsExchangeableGenerator`,
    `isExchangeable_statModelComb`, `isExchangeable_bayesianFilter`,
    `isExchangeable_bayesianFilter_statModelComb`,
    `isExchangeable_bayesianFilter_sampGenerator`,
    `isGASEq₂_twoStepUpdate_swap_of_isExchangeable`, `isGASEq₂_twoStepBayes_swap`.

## Formalization notes

* Section 2.1 (`act2023.tex:1990`): the text prints `\oc{Generator}(X) = \oc{Mealy}(1, X) \cong
  \oc{UnifilarMachine}(1, X)` where the intended right-hand side is `\oc{CombMachine}(1, X)`
  (in contrast to `\oc{UnifilarGenerator}(X) = \oc{UnifilarMealy}(1, X) \cong \oc{UnifilarComb}(1,
  X)` immediately following). We formalize the intended equivalence `combUnitInputEquivMealy`
  alongside `unifilarCombUnitInputEquivMealy` (see `Papers/arxiv_2305_02826/README.md`).
-/

@[expose] public section
universe v u
namespace Papers.arxiv_2305_02826
open CategoryTheory CategoryTheory.MarkovCategory MonoidalCategory CopyDiscardCategory ComonObj
open PaperLib.CategoryTheory.MarkovCategory
  BraidedCategory

section Helpers
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]
private lemma comonObj_tensor_comul_eq (X Y : C) :
    @ComonObj.comul C _ _ (X ⊗ Y) (Comon.instComonObjTensorObj X Y) =
      @ComonObj.comul C _ _ (X ⊗ Y) (CopyDiscardCategory.comonObj (X ⊗ Y)) := by
  rw [Comon.tensorObj_comul, copy_tensor]
private lemma det_mk {X Y : C} (f : X ⟶ Y) (h : f ≫ Δ[Y] = Δ[X] ≫ (f ⊗ₘ f)) :
    Deterministic f := ⟨by simp, h⟩
private lemma det_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Deterministic f) (hg : Deterministic g) : Deterministic (f ≫ g) :=
  det_mk (f ≫ g) <| by
    rw [Category.assoc, hg.copy_natural, ← Category.assoc, hf.copy_natural, Category.assoc,
      tensorHom_comp_tensorHom]
private lemma det_tensor {X₁ X₂ Y₁ Y₂ : C} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    (hf : Deterministic f) (hg : Deterministic g) : Deterministic (f ⊗ₘ g) :=
  det_mk (f ⊗ₘ g) <| by
    rw [copy_tensor X₁ X₂, copy_tensor Y₁ Y₂, ← Category.assoc,
      show (f ⊗ₘ g) ≫ (Δ[Y₁] ⊗ₘ Δ[Y₂]) = (Δ[X₁] ⊗ₘ Δ[X₂]) ≫ ((f ⊗ₘ f) ⊗ₘ (g ⊗ₘ g)) by
        rw [tensorHom_comp_tensorHom, hf.copy_natural, hg.copy_natural, ← tensorHom_comp_tensorHom],
      Category.assoc, tensorμ_natural, Category.assoc]
private lemma det_leftUnitor_hom (X : C) : Deterministic (λ_ X).hom :=
  det_mk (λ_ X).hom <| by
    rw [copy_tensor (𝟙_ C) X, copy_unit]
    have h1 : ((λ_ (𝟙_ C)).inv ⊗ₘ Δ[X]) ≫ tensorμ (𝟙_ C) (𝟙_ C) X X ≫
        ((λ_ X).hom ⊗ₘ (λ_ X).hom) = (𝟙_ C ◁ Δ[X]) ≫ (λ_ (X ⊗ X)).hom := by
      rw [show tensorμ (𝟙_ C) (𝟙_ C) X X ≫ ((λ_ X).hom ⊗ₘ (λ_ X).hom) =
          ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (X ⊗ X)) ≫ (λ_ (X ⊗ X)).hom by
        dsimp only [tensorμ]; rw [braiding_tensorUnit_left, tensorHom_def, tensorHom_id]; monoidal]
      slice_lhs 1 2 => rw [tensorHom_comp_tensorHom, Iso.inv_hom_id, Category.comp_id, id_tensorHom]
    rw [Category.assoc, h1, leftUnitor_naturality]
private lemma det_leftUnitor_inv (X : C) : Deterministic (λ_ X).inv :=
  det_mk (λ_ X).inv <| by
    simpa [Category.assoc, tensorHom_comp_tensorHom] using
      (congr_arg (fun m ↦ (λ_ X).inv ≫ m ≫ ((λ_ X).inv ⊗ₘ (λ_ X).inv))
        (det_leftUnitor_hom X).copy_natural).symm
private lemma tensorμ_self_sq (O : C) :
    tensorμ O O O O ≫ tensorμ O O O O = 𝟙 ((O ⊗ O) ⊗ (O ⊗ O)) := by
  dsimp only [tensorμ]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
  (slice_lhs 2 3 => rw [← whiskerLeft_comp]); simp only [whiskerLeft_comp, Category.assoc]
  (slice_lhs 4 5 => rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]); rw [Category.id_comp]
  slice_lhs 3 4 => rw [← whiskerLeft_comp, ← comp_whiskerRight, SymmetricCategory.symmetry,
    id_whiskerRight, whiskerLeft_id]
  rw [Category.id_comp]; (slice_lhs 2 3 => rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id])
  rw [Category.id_comp, Iso.hom_inv_id]
private lemma det_braiding_self (O : C) : Deterministic (β_ O O).hom :=
  det_mk (β_ O O).hom <| by
    rw [copy_tensor O O, ← braiding_naturality_assoc, Category.assoc]; congr 1
    simpa only [Category.assoc, reassoc_of% (tensorμ_self_sq O), tensorμ_self_sq O,
      Category.comp_id] using congr_arg (fun m ↦ tensorμ O O O O ≫ m ≫ tensorμ O O O O)
        (SymmetricCategory.tensorμ_braid_swap O O)
private lemma det_associator_hom (X Y Z : C) : Deterministic (α_ X Y Z).hom :=
  det_mk (α_ X Y Z).hom <| by
    have hL : Δ[X] ⊗ₘ ((Δ[Y] ⊗ₘ Δ[Z]) ≫ tensorμ Y Y Z Z) =
        (Δ[X] ⊗ₘ (Δ[Y] ⊗ₘ Δ[Z])) ≫ ((X ⊗ X) ◁ tensorμ Y Y Z Z) := by
      rw [← id_tensorHom (X ⊗ X), tensorHom_comp_tensorHom, Category.comp_id]
    have hR : ((Δ[X] ⊗ₘ Δ[Y]) ≫ tensorμ X X Y Y) ⊗ₘ Δ[Z] =
        ((Δ[X] ⊗ₘ Δ[Y]) ⊗ₘ Δ[Z]) ≫ (tensorμ X X Y Y ▷ (Z ⊗ Z)) := by
      rw [← tensorHom_id (tensorμ X X Y Y), tensorHom_comp_tensorHom, Category.comp_id]
    rw [copy_tensor X (Y ⊗ Z), copy_tensor Y Z, hL, copy_tensor (X ⊗ Y) Z, copy_tensor X Y, hR]
    simp only [Category.assoc]
    rw [← associator_naturality_assoc Δ[X] Δ[Y] Δ[Z], ← tensor_associativity X X Y Y Z Z]
private lemma discard_unit_tensor_leftUnitor {S O : C} (r : S ⟶ O) :
    (ε[𝟙_ C] ⊗ₘ r) ≫ (λ_ O).hom = (λ_ S).hom ≫ r := by
  rw [discard_unit, id_tensorHom, leftUnitor_naturality]
private lemma condSource_discard_unit_tensor {S O : C} (r : S ⟶ O) :
    condSource ((ε[𝟙_ C] ⊗ₘ r) ≫ (λ_ O).hom) =
      (λ_ S).hom ≫ condSource r ≫ (𝟙 O ⊗ₘ (𝟙 O ⊗ₘ (λ_ S).inv)) := by
  let _ := det_leftUnitor_hom S; rw [discard_unit_tensor_leftUnitor]
  simpa [id_tensorHom, ← whiskerLeft_comp, Category.assoc] using (congr_arg
    (fun m ↦ m ≫ (𝟙 O ⊗ₘ (𝟙 O ⊗ₘ (λ_ S).inv))) (deterministic_comp_condSource (λ_ S).hom r)).symm
private lemma condSource_comp_det {A X X' : C} (p : A ⟶ X) (k : X ⟶ X') [Deterministic k] :
    condSource (p ≫ k) = condSource p ≫ (k ⊗ₘ (k ⊗ₘ 𝟙 A)) := by
  rw [condSource_eq, condSource_eq, Category.assoc, Deterministic.copy_natural k]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← tensorHom_id (k ⊗ₘ k) A, associator_naturality]
private def seqSwapMid (X₁ W A : C) : X₁ ⊗ (W ⊗ (X₁ ⊗ A)) ⟶ ((X₁ ⊗ X₁) ⊗ W) ⊗ A :=
  (X₁ ◁ (α_ W X₁ A).inv) ≫ (X₁ ◁ ((β_ W X₁).hom ▷ A)) ≫ (α_ X₁ (X₁ ⊗ W) A).inv ≫
    ((α_ X₁ X₁ W).inv ▷ A)
private lemma seqSwapMid_naturality {X₁ W₁ W₂ A : C} (m : W₁ ⟶ W₂) :
    (X₁ ◁ (m ▷ (X₁ ⊗ A))) ≫ seqSwapMid X₁ W₂ A = seqSwapMid X₁ W₁ A ≫ (((X₁ ⊗ X₁) ◁ m) ▷ A) := by
  dsimp only [seqSwapMid]; simp only [Category.assoc]
  slice_lhs 1 2 => rw [← whiskerLeft_comp, associator_inv_naturality_left, whiskerLeft_comp]
  slice_lhs 2 3 => rw [← whiskerLeft_comp, ← comp_whiskerRight, braiding_naturality_left,
    comp_whiskerRight, whiskerLeft_comp]
  (slice_lhs 3 4 => rw [associator_inv_naturality_middle])
  slice_lhs 4 5 => rw [← comp_whiskerRight, associator_inv_naturality_right, comp_whiskerRight]
private lemma condSource_seq_pre_coherence (A X₁ : C) :
    (α_ X₁ (X₁ ⊗ X₁) (A ⊗ A)).hom ≫ (X₁ ◁ tensorμ X₁ X₁ A A) ≫ seqSwapMid X₁ (X₁ ⊗ A) A =
      (((X₁ ◁ (β_ X₁ X₁).hom) ≫ (α_ X₁ X₁ X₁).inv) ▷ (A ⊗ A)) ≫
        (α_ ((X₁ ⊗ X₁) ⊗ X₁) A A).inv ≫ ((α_ (X₁ ⊗ X₁) X₁ A).hom ▷ A) := by
  dsimp only [seqSwapMid, tensorμ]; rw [braiding_tensor_left_hom]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  slice_lhs 5 8 => rw [show (X₁ ◁ (X₁ ◁ (α_ A X₁ A).hom)) ≫ (X₁ ◁ (α_ X₁ A (X₁ ⊗ A)).inv) ≫
      (X₁ ◁ (α_ (X₁ ⊗ A) X₁ A).inv) ≫ (X₁ ◁ ((α_ X₁ A X₁).hom ▷ A)) =
      X₁ ◁ (α_ X₁ (A ⊗ X₁) A).inv by monoidal]
  slice_lhs 4 6 => rw [← whiskerLeft_comp_assoc, associator_inv_naturality_middle,
    ← whiskerLeft_comp, Category.assoc, ← comp_whiskerRight, ← whiskerLeft_comp,
    SymmetricCategory.symmetry, whiskerLeft_id, id_whiskerRight, Category.comp_id]
  slice_lhs 1 5 => rw [show (α_ X₁ (X₁ ⊗ X₁) (A ⊗ A)).hom ≫ (X₁ ◁ (α_ X₁ X₁ (A ⊗ A)).hom) ≫
      (X₁ ◁ (X₁ ◁ (α_ X₁ A A).inv)) ≫ (X₁ ◁ (α_ X₁ (X₁ ⊗ A) A).inv) ≫
        (X₁ ◁ ((α_ X₁ X₁ A).inv ▷ A)) =
      (α_ X₁ (X₁ ⊗ X₁) (A ⊗ A)).hom ≫ (X₁ ◁ (α_ (X₁ ⊗ X₁) A A).inv) by monoidal]
  (slice_lhs 2 3 => rw [← whiskerLeft_comp, ← associator_inv_naturality_left, whiskerLeft_comp])
  (slice_lhs 1 2 => rw [← associator_naturality_middle]); simp only [Category.assoc]; congr 1
  monoidal
private lemma condSource_seq_post_coherence (A X₁ X₂ : C) :
    seqSwapMid X₁ (X₂ ⊗ X₂) A ≫ (tensorμ X₁ X₁ X₂ X₂ ▷ A) ≫ (α_ (X₁ ⊗ X₂) (X₁ ⊗ X₂) A).hom ≫
        ((X₁ ⊗ X₂) ◁ (((β_ X₁ X₂).hom ▷ A) ≫ (α_ X₂ X₁ A).hom)) =
      (X₁ ◁ (α_ X₂ X₂ (X₁ ⊗ A)).hom) ≫ (α_ X₁ X₂ (X₂ ⊗ (X₁ ⊗ A))).inv := by
  dsimp only [seqSwapMid, tensorμ]; rw [braiding_tensor_left_hom]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  slice_lhs 6 10 => rw [show (X₁ ◁ ((α_ X₁ X₂ X₂).hom ▷ A)) ≫
      (α_ X₁ (X₁ ⊗ (X₂ ⊗ X₂)) A).inv ≫ ((α_ X₁ X₁ (X₂ ⊗ X₂)).inv ▷ A) ≫
        ((α_ X₁ X₁ (X₂ ⊗ X₂)).hom ▷ A) ≫ ((X₁ ◁ (α_ X₁ X₂ X₂).inv) ▷ A) =
      (α_ X₁ ((X₁ ⊗ X₂) ⊗ X₂) A).inv by monoidal]
  slice_lhs 5 7 => rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
    ← whiskerLeft_comp, ← comp_whiskerRight, SymmetricCategory.symmetry, id_whiskerRight,
    whiskerLeft_id, id_whiskerRight, Category.comp_id]
  slice_lhs 4 8 => rw [show (X₁ ◁ ((α_ X₂ X₁ X₂).inv ▷ A)) ≫
      (α_ X₁ ((X₂ ⊗ X₁) ⊗ X₂) A).inv ≫ ((X₁ ◁ (α_ X₂ X₁ X₂).hom) ▷ A) ≫
        ((α_ X₁ X₂ (X₁ ⊗ X₂)).inv ▷ A) ≫ (α_ (X₁ ⊗ X₂) (X₁ ⊗ X₂) A).hom =
      (X₁ ◁ (α_ X₂ (X₁ ⊗ X₂) A).hom) ≫ (α_ X₁ X₂ ((X₁ ⊗ X₂) ⊗ A)).inv by monoidal]
  (slice_lhs 3 4 => rw [← whiskerLeft_comp, associator_naturality_middle, whiskerLeft_comp])
  (slice_lhs 4 5 => rw [associator_inv_naturality_right])
  slice_lhs 5 6 => rw [← whiskerLeft_comp, ← comp_whiskerRight, SymmetricCategory.symmetry,
    id_whiskerRight, whiskerLeft_id]
  rw [Category.id_comp]; monoidal
private lemma condSource_seq {A X₁ X₂ : C} (p₁ : A ⟶ X₁) (q : X₁ ⊗ A ⟶ X₂) :
    condSource p₁ ≫ (𝟙 X₁ ⊗ₘ condSource q) ≫ (α_ X₁ X₂ (X₂ ⊗ (X₁ ⊗ A))).inv =
      condSource (condSource p₁ ≫ (𝟙 X₁ ⊗ₘ q)) ≫
        (𝟙 (X₁ ⊗ X₂) ⊗ₘ (((β_ X₁ X₂).hom ▷ A) ≫ (α_ X₂ X₁ A).hom)) := by
  have hL : condSource p₁ ≫ (𝟙 X₁ ⊗ₘ condSource q) =
      Δ[A] ≫ (A ◁ Δ[A]) ≫ ((p₁ ≫ Δ[X₁] ≫ (X₁ ◁ Δ[X₁])) ▷ (A ⊗ A)) ≫
        (α_ X₁ (X₁ ⊗ X₁) (A ⊗ A)).hom ≫ (X₁ ◁ tensorμ X₁ X₁ A A) ≫
          (X₁ ◁ ((q ≫ Δ[X₂]) ▷ (X₁ ⊗ A))) ≫ (X₁ ◁ (α_ X₂ X₂ (X₁ ⊗ A)).hom) := by
    rw [condSource_eq p₁, condSource_eq q, id_tensorHom, copy_tensor X₁ A]
    simp only [whiskerLeft_comp, Category.assoc]
    have ha : (α_ X₁ X₁ A).hom ≫ (X₁ ◁ (Δ[X₁] ⊗ₘ Δ[A])) =
        ((X₁ ◁ Δ[X₁]) ▷ A) ≫ ((X₁ ⊗ (X₁ ⊗ X₁)) ◁ Δ[A]) ≫ (α_ X₁ (X₁ ⊗ X₁) (A ⊗ A)).hom := by
      rw [tensorHom_def, whiskerLeft_comp, ← Category.assoc, ← associator_naturality_middle,
        Category.assoc, ← associator_naturality_right]
    rw [reassoc_of% ha, ← comp_whiskerRight_assoc, ← whisker_exchange_assoc]
    simp only [comp_whiskerRight, Category.assoc]
  have hR : condSource (condSource p₁ ≫ (𝟙 X₁ ⊗ₘ q)) =
      Δ[A] ≫ (A ◁ Δ[A]) ≫ ((p₁ ≫ Δ[X₁] ≫ (X₁ ◁ Δ[X₁])) ▷ (A ⊗ A)) ≫
        (((X₁ ◁ (β_ X₁ X₁).hom) ≫ (α_ X₁ X₁ X₁).inv) ▷ (A ⊗ A)) ≫
          (α_ ((X₁ ⊗ X₁) ⊗ X₁) A A).inv ≫ ((α_ (X₁ ⊗ X₁) X₁ A).hom ▷ A) ≫
            (((X₁ ⊗ X₁) ◁ (q ≫ Δ[X₂])) ▷ A) ≫ (tensorμ X₁ X₁ X₂ X₂ ▷ A) ≫
              (α_ (X₁ ⊗ X₂) (X₁ ⊗ X₂) A).hom := by
    rw [condSource_eq, condSource_eq p₁, id_tensorHom, copy_tensor X₁ X₂]
    have hq : (α_ X₁ X₁ A).hom ≫ (X₁ ◁ q) ≫ (Δ[X₁] ⊗ₘ Δ[X₂]) =
        ((Δ[X₁] ▷ X₁) ▷ A) ≫ (α_ (X₁ ⊗ X₁) X₁ A).hom ≫ ((X₁ ⊗ X₁) ◁ (q ≫ Δ[X₂])) := by
      rw [tensorHom_def, ← Category.assoc (X₁ ◁ q) (Δ[X₁] ▷ X₂), whisker_exchange,
        ← Category.assoc (α_ X₁ X₁ A).hom, ← associator_naturality_left_assoc, Category.assoc,
        Category.assoc, ← whiskerLeft_comp]
    have hx : p₁ ≫ Δ[X₁] ≫ (Δ[X₁] ▷ X₁) =
        (p₁ ≫ Δ[X₁] ≫ (X₁ ◁ Δ[X₁])) ≫ ((X₁ ◁ (β_ X₁ X₁).hom) ≫ (α_ X₁ X₁ X₁).inv) := by
      simp only [Category.assoc, ← whiskerLeft_comp_assoc, IsCommComonObj.comul_comm,
        comul_assoc_flip]
    simp only [Category.assoc]; rw [reassoc_of% hq]; simp only [comp_whiskerRight, Category.assoc]
    (slice_lhs 1 2 => rw [comul_assoc_flip])
    slice_lhs 3 6 => rw [show (α_ A A A).inv ≫ ((p₁ ▷ A) ▷ A) ≫ ((Δ[X₁] ▷ A) ▷ A) ≫
        (((Δ[X₁] ▷ X₁) ▷ A) ▷ A) =
      ((p₁ ≫ Δ[X₁] ≫ (Δ[X₁] ▷ X₁)) ▷ (A ⊗ A)) ≫ (α_ ((X₁ ⊗ X₁) ⊗ X₁) A A).inv by simp]
    (slice_lhs 3 3 => rw [hx]); simp only [comp_whiskerRight, Category.assoc]
  rw [← Category.assoc (condSource p₁), hL, hR, id_tensorHom]; simp only [Category.assoc]
  (slice_lhs 7 8 => rw [← condSource_seq_post_coherence A X₁ X₂])
  (slice_lhs 6 7 => rw [seqSwapMid_naturality (q ≫ Δ[X₂])])
  (slice_lhs 4 6 => rw [condSource_seq_pre_coherence A X₁]); simp only [Category.assoc]
private lemma isConditional_seq_of_det {A B X₁ X₂ Y : C} {f₁ : A ⟶ X₁ ⊗ B} {u₁ : X₁ ⊗ A ⟶ B}
    (hc₁ : IsConditional f₁ u₁) [Deterministic u₁] {f₂ : B ⟶ X₂ ⊗ Y} {u₂ : X₂ ⊗ B ⟶ Y}
    (hc₂ : IsConditional f₂ u₂) :
    IsConditional (f₁ ≫ (𝟙 X₁ ⊗ₘ f₂) ≫ (α_ X₁ X₂ Y).inv)
      (((β_ X₁ X₂).hom ▷ A) ≫ (α_ X₂ X₁ A).hom ≫ (𝟙 X₂ ⊗ₘ u₁) ≫ u₂) := by
  apply isConditional_of_condSource_comp
    (p := condSource (marginalFst f₁) ≫ (𝟙 X₁ ⊗ₘ (u₁ ≫ marginalFst f₂)))
  have h1 := (condSource_seq (marginalFst f₁) (u₁ ≫ marginalFst f₂)).symm
  simp only [id_tensorHom, whiskerLeft_comp] at h1 ⊢; rw [reassoc_of% h1]
  slice_lhs 3 5 => rw [← whiskerLeft_comp, ← associator_inv_naturality_right]
  rw [← Category.assoc (X₁ ◁ condSource (u₁ ≫ marginalFst f₂)), ← whiskerLeft_comp,
    whiskerLeft_comp X₂ (X₂ ◁ u₁) u₂, ← deterministic_comp_condSource_assoc u₁ (marginalFst f₂),
    hc₂.comp_whiskerLeft, whiskerLeft_comp, Category.assoc, hc₁.comp_whiskerLeft_assoc]
private lemma isConditional_comp_braiding_fst {A O Y : C} {g : A ⟶ (O ⊗ O) ⊗ Y}
    {u : (O ⊗ O) ⊗ A ⟶ Y} (hc : IsConditional g u) :
    IsConditional (g ≫ ((β_ O O).hom ▷ Y)) (((β_ O O).hom ▷ A) ≫ u) := by
  let b : O ⊗ O ⟶ O ⊗ O := (β_ O O).hom; let _ := det_braiding_self O
  have hbtens : (b ⊗ₘ 𝟙 A) ≫ (b ▷ A) = 𝟙 ((O ⊗ O) ⊗ A) := by
    rw [← tensorHom_id b, tensorHom_comp_tensorHom, SymmetricCategory.symmetry, Category.comp_id,
      id_tensorHom_id]
  rw [isConditional_def, marginalFst_comp_whiskerRight, condSource_comp_det _ b, Category.assoc,
    tensorHom_comp_tensorHom, Category.comp_id, ← Category.assoc (b ⊗ₘ 𝟙 A), hbtens,
    Category.id_comp, show b ⊗ₘ u = (𝟙 (O ⊗ O) ⊗ₘ u) ≫ (b ▷ Y) by
      rw [← tensorHom_id b, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id],
    ← Category.assoc, hc.eq]
private lemma exists_det_isConditional [StronglyRepresentableMarkovCategory C] {A X H : C}
    {g : A ⟶ X ⊗ distObj H} (hg : IsDeterministicGiven g) :
    ∃ u : X ⊗ A ⟶ distObj H, Deterministic u ∧ IsConditional g u := by
  have ⟨c, hc, _⟩ := hg; let u : X ⊗ A ⟶ distObj H := detLift (c ≫ samp H)
  have hc' : IsConditional (condSource (marginalFst g) ≫ (𝟙 X ⊗ₘ u)) u :=
    isConditional_of_condSource_comp rfl
  have heq : condSource (marginalFst g) ≫ (𝟙 X ⊗ₘ u) = g := by
    refine eq_of_isDeterministicGiven_comp_samp hc'.isDeterministicGiven_of_deterministic hg ?_
    simp only [u, id_tensorHom, ← whiskerLeft_comp, Category.assoc, detLift_samp]
    rw [whiskerLeft_comp, hc.comp_whiskerLeft_assoc]
  exact ⟨u, inferInstance, heq ▸ hc'⟩
end Helpers

/-! ### 1. Generators, unifilar generators, and terminal-input Mealy equivalences -/
section Generators
variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]
/-- A stochastic generator with output space `X` in a Markov category `C` (`I = 𝟙_ C`). -/
abbrev Generator (X : C) := CombMachine C (𝟙_ C) X
/-- A unifilar generator with output space `X` in a Markov category `C` (`I = 𝟙_ C`). -/
abbrev UnifilarGenerator (X : C) := UnifilarComb C (𝟙_ C) X
variable {C}
/-- The readout map of `M : Generator C X` equals `(λ_ M.state).inv ≫ marginalFst M.step`. -/
theorem Generator.readout_eq {X : C} (M : Generator C X) :
    M.readout = (λ_ M.state).inv ≫ marginalFst M.step := by
  rw [M.marginalFst_step, discard_unit_tensor_leftUnitor, Iso.inv_hom_id_assoc]
/-- Characterization of update maps `u₀ : X ⊗ (𝟙_ C ⊗ M.state) ⟶ M.state` of `M : Generator C X`. -/
theorem Generator.isUpdateMap_iff_condSource {X : C} (M : Generator C X)
    (u₀ : X ⊗ (𝟙_ C ⊗ M.state) ⟶ M.state) :
    M.IsUpdateMap u₀ ↔ M.step =
      (λ_ M.state).hom ≫ condSource M.readout ≫ (𝟙 X ⊗ₘ ((𝟙 X ⊗ₘ (λ_ M.state).inv) ≫ u₀)) := by
  rw [CombMachine.isUpdateMap_iff, condSource_discard_unit_tensor, eq_comm]
  simp only [id_tensorHom, whiskerLeft_comp, Category.assoc]
/-- Update-map criterion for `M : Generator C X` induced by `u : X ⊗ M.state ⟶ M.state`. -/
theorem Generator.isUpdateMap_leftUnitor_comp_iff {X : C} (M : Generator C X)
    (u : X ⊗ M.state ⟶ M.state) : M.IsUpdateMap ((𝟙 X ⊗ₘ (λ_ M.state).hom) ≫ u) ↔
      M.step = (λ_ M.state).hom ≫ condSource M.readout ≫ (𝟙 X ⊗ₘ u) := by
  rw [Generator.isUpdateMap_iff_condSource, ← Category.assoc (𝟙 X ⊗ₘ (λ_ M.state).inv),
    tensorHom_comp_tensorHom, Category.id_comp, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
/-- Canonical promotion functor `MealyMachine C (𝟙_ C) X ⥤ CombMachine C (𝟙_ C) X`. -/
@[simps, implicit_reducible]
def mealyUnitInputToComb {X : C} : MealyMachine C (𝟙_ C) X ⥤ CombMachine C (𝟙_ C) X where
  obj N := ⟨N.state, N.step, (λ_ N.state).inv ≫ marginalFst N.step, by
    rw [discard_unit_tensor_leftUnitor, Iso.hom_inv_id_assoc]⟩
  map f := ⟨f.hom, f.comm⟩
/-- Canonical equivalence `CombMachine C (𝟙_ C) X ≌ MealyMachine C (𝟙_ C) X` for terminal input. -/
@[simps! functor inverse]
def combUnitInputEquivMealy {X : C} : CombMachine C (𝟙_ C) X ≌ MealyMachine C (𝟙_ C) X where
  functor := combToMealy
  inverse := mealyUnitInputToComb
  unitIso := NatIso.ofComponents
    (fun M ↦ CombMachine.isoMk ⟨𝟙 M.state, 𝟙 M.state, Category.comp_id _, Category.comp_id _⟩
      (by change M.step ≫ (𝟙 X ⊗ₘ 𝟙 M.state) = (𝟙 (𝟙_ C) ⊗ₘ 𝟙 M.state) ≫ M.step; simp))
    (fun f ↦ by ext; change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom; simp)
  counitIso := NatIso.ofComponents
    (fun N ↦ MealyMachine.isoMk ⟨𝟙 N.state, 𝟙 N.state, Category.comp_id _, Category.comp_id _⟩
      (by change N.step ≫ (𝟙 X ⊗ₘ 𝟙 N.state) = (𝟙 (𝟙_ C) ⊗ₘ 𝟙 N.state) ≫ N.step; simp))
    (fun f ↦ by ext; change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom; simp)
  functor_unitIso_comp M := by ext; change 𝟙 M.state ≫ 𝟙 M.state = 𝟙 M.state; simp
/-- Canonical promotion functor `UnifilarMealy C (𝟙_ C) X ⥤ UnifilarComb C (𝟙_ C) X`. -/
@[simps, implicit_reducible]
def unifilarMealyUnitInputToComb {X : C} :
    UnifilarMealy C (𝟙_ C) X ⥤ UnifilarComb C (𝟙_ C) X where
  obj M := ⟨mealyUnitInputToComb.obj M.toMealy, M.isDeterministicGiven⟩
  map f := { hom := f.hom, comm := f.comm, det := f.det }
/-- Canonical equivalence `UnifilarComb C (𝟙_ C) X ≌ UnifilarMealy C (𝟙_ C) X` for terminal
input. -/
@[simps! functor inverse]
def unifilarCombUnitInputEquivMealy {X : C} :
    UnifilarComb C (𝟙_ C) X ≌ UnifilarMealy C (𝟙_ C) X where
  functor := unifilarCombToMealy
  inverse := unifilarMealyUnitInputToComb
  unitIso := NatIso.ofComponents
    (fun M ↦
      let e : M.state ≅ ((unifilarCombToMealy ⋙ unifilarMealyUnitInputToComb).obj M).state :=
        ⟨𝟙 M.state, 𝟙 M.state, Category.comp_id _, Category.comp_id _⟩
      let _ : Deterministic e.hom := inferInstanceAs (Deterministic (𝟙 M.state))
      UnifilarComb.isoMk e
        (by change M.step ≫ (𝟙 X ⊗ₘ 𝟙 M.state) = (𝟙 (𝟙_ C) ⊗ₘ 𝟙 M.state) ≫ M.step; simp))
    (fun f ↦ by ext; change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom; simp)
  counitIso := NatIso.ofComponents
    (fun N ↦
      let e : ((unifilarMealyUnitInputToComb ⋙ unifilarCombToMealy).obj N).state ≅ N.state :=
        ⟨𝟙 N.state, 𝟙 N.state, Category.comp_id _, Category.comp_id _⟩
      let _ : Deterministic e.hom := inferInstanceAs (Deterministic (𝟙 N.state))
      UnifilarMealy.isoMk e
        (by change N.step ≫ (𝟙 X ⊗ₘ 𝟙 N.state) = (𝟙 (𝟙_ C) ⊗ₘ 𝟙 N.state) ≫ N.step; simp))
    (fun f ↦ by ext; change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom; simp)
  functor_unitIso_comp M := by ext; change 𝟙 M.state ≫ 𝟙 M.state = 𝟙 M.state; simp
end Generators

/-! ### 2. Statistical models as i.i.d. generators (`f^\circ`) -/

section StatModel
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- The i.i.d. statistical-model generator `f^\circ : Generator C X` associated to `f : Θ ⟶ X`. -/
@[simps, implicit_reducible]
def statModelComb {Θ X : C} (f : Θ ⟶ X) : Generator C X where
  state := Θ
  step := (λ_ Θ).hom ≫ Δ[Θ] ≫ (f ⊗ₘ 𝟙 Θ)
  readout := f
  marginalFst_step := by
    rw [marginalFst_comp, marginalFst_comp_tensorHom, marginalFst_copy, Category.id_comp,
      discard_unit_tensor_leftUnitor]
end StatModel

/-! ### 3. `Bayes_f` and universal Bayesian inverses -/

section BayesianInversion
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- Characterization of `IsBayesianInverse p f b` with the observation wire in the first factor. -/
theorem isBayesianInverse_iff_copy_fst {Φ Θ X : C} (p : Φ ⟶ Θ) (f : Θ ⟶ X) (b : X ⊗ Φ ⟶ Θ) :
    IsBayesianInverse p f b ↔ p ≫ Δ[Θ] ≫ (f ⊗ₘ 𝟙 Θ) = condSource (p ≫ f) ≫ (𝟙 X ⊗ₘ b) := by
  rw [isBayesianInverse_iff, id_tensorHom, eq_comm, braiding_naturality_right,
    ← Category.assoc Δ[Θ], IsCommComonObj.comul_comm, tensorHom_id]
/-- Existence and `(p ≫ f)`-g.a.s. uniqueness of Bayesian inverses in `[HasConditionals C]`. -/
theorem exists_isBayesianInverse_unique [HasConditionals C] {Φ Θ X : C} (p : Φ ⟶ Θ) (f : Θ ⟶ X) :
    (∃ b : X ⊗ Φ ⟶ Θ, IsBayesianInverse p f b) ∧ ∀ {b₁ b₂ : X ⊗ Φ ⟶ Θ},
      IsBayesianInverse p f b₁ → IsBayesianInverse p f b₂ → IsGASEq₂ (p ≫ f) b₁ b₂ :=
  ⟨HasConditionals.exists_isBayesianInverse p f, fun h₁ h₂ ↦ h₁.isGASEq₂ h₂⟩
/-- Sampling `samp Θ` followed by `f : Θ ⟶ X` equals `distMap f ≫ samp X`. -/
theorem samp_comp_eq_distMap_samp [RepresentableMarkovCategory C] {Θ X : C} (f : Θ ⟶ X) :
    samp Θ ≫ f = distMap f ≫ samp X := (distMap_samp f).symm
/-- Characterization of a universal Bayesian inverse `IsBayesianInverse (samp Θ) f b`. -/
theorem isBayesianInverse_samp_iff [RepresentableMarkovCategory C] {Θ X : C} (f : Θ ⟶ X)
    (b : X ⊗ distObj Θ ⟶ Θ) : IsBayesianInverse (samp Θ) f b ↔
      samp Θ ≫ Δ[Θ] ≫ (f ⊗ₘ 𝟙 Θ) = condSource (distMap f ≫ samp X) ≫ (𝟙 X ⊗ₘ b) := by
  rw [isBayesianInverse_iff_copy_fst, ← distMap_samp f]
/-- Existence and `(distMap f ≫ samp X)`-g.a.s. uniqueness of universal Bayesian inverses. -/
theorem exists_isBayesianInverse_samp [RepresentableMarkovCategory C] [HasConditionals C]
    {Θ X : C} (f : Θ ⟶ X) : (∃ b : X ⊗ distObj Θ ⟶ Θ, IsBayesianInverse (samp Θ) f b) ∧
      ∀ {b₁ b₂ : X ⊗ distObj Θ ⟶ Θ}, IsBayesianInverse (samp Θ) f b₁ →
        IsBayesianInverse (samp Θ) f b₂ → IsGASEq₂ (distMap f ≫ samp X) b₁ b₂ :=
  ⟨HasConditionals.exists_isBayesianInverse (samp Θ) f, fun h₁ h₂ ↦ by
    rw [distMap_samp f]; exact h₁.isGASEq₂ h₂⟩
/-- The deterministic Bayesian update map `(𝟙 X ⊗ₘ (λ_ (distObj Θ)).hom) ≫ detLift b`. -/
def bayesUpdateMap [RepresentableMarkovCategory C] {Θ X : C} (b : X ⊗ distObj Θ ⟶ Θ) :
    X ⊗ (𝟙_ C ⊗ distObj Θ) ⟶ distObj Θ := (𝟙 X ⊗ₘ (λ_ (distObj Θ)).hom) ≫ detLift b
/-- Definitional formula for `bayesUpdateMap`. -/
theorem bayesUpdateMap_def [RepresentableMarkovCategory C] {Θ X : C} (b : X ⊗ distObj Θ ⟶ Θ) :
    bayesUpdateMap b = (𝟙 X ⊗ₘ (λ_ (distObj Θ)).hom) ≫ detLift b := rfl
/-- `bayesUpdateMap b` is genuinely deterministic for every `b : X ⊗ distObj Θ ⟶ Θ`. -/
instance instDeterministicBayesUpdateMap [RepresentableMarkovCategory C] {Θ X : C}
    (b : X ⊗ distObj Θ ⟶ Θ) : Deterministic (bayesUpdateMap b) :=
  det_comp (det_tensor inferInstance (det_leftUnitor_hom (distObj Θ))) inferInstance

variable [StronglyRepresentableMarkovCategory C]

/-- `(bayesianFilterComb.obj (statModelComb f)).step` factors via `distMap f ≫ samp X` and
`detLift b` for any universal Bayesian inverse `b` of `f`. -/
theorem bayesianFilter_statModelComb_step_eq_detLift {Θ X : C} {f : Θ ⟶ X}
    {b : X ⊗ distObj Θ ⟶ Θ} (hb : IsBayesianInverse (samp Θ) f b) :
    (bayesianFilterComb.obj (statModelComb f)).step =
      (λ_ (distObj Θ)).hom ≫ condSource (distMap f ≫ samp X) ≫ (𝟙 X ⊗ₘ detLift b) := by
  let _ := det_leftUnitor_hom (distObj Θ)
  refine eq_of_isDeterministicGiven_comp_samp (isDeterministicGiven_bayesianFilterStep _)
    (((isConditional_of_condSource_comp (c := detLift b) rfl).isDeterministicGiven_of_deterministic
      ).deterministic_comp (λ_ (distObj Θ)).hom) ?_
  change bayesianFilterStep (statModelComb f) ≫ (𝟙 X ⊗ₘ samp (statModelComb f).state) = _
  rw [bayesianFilterStep_comp_samp]; dsimp only [statModelComb_state, statModelComb_step]
  rw [id_tensorHom (𝟙_ C) (samp Θ), leftUnitor_naturality_assoc,
    (isBayesianInverse_samp_iff f b).1 hb]
  simp only [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, detLift_samp]
/-- `bayesUpdateMap b` is an update map of `(bayesianFilterComb.obj (statModelComb f)).toComb`. -/
theorem isUpdateMap_bayesUpdateMap {Θ X : C} {f : Θ ⟶ X} {b : X ⊗ distObj Θ ⟶ Θ}
    (hb : IsBayesianInverse (samp Θ) f b) :
    (bayesianFilterComb.obj (statModelComb f)).toComb.IsUpdateMap (bayesUpdateMap b) := by
  have hiff := Generator.isUpdateMap_leftUnitor_comp_iff
    (bayesianFilterComb.obj (statModelComb f)).toComb (detLift b)
  dsimp only [bayesianFilterComb_obj_toComb_state, statModelComb_state] at hiff ⊢
  rw [bayesUpdateMap_def, hiff]
  change (bayesianFilterComb.obj (statModelComb f)).step =
    (λ_ (distObj Θ)).hom ≫ condSource (bayesianFilterComb.obj (statModelComb f)).readout ≫
      (𝟙 X ⊗ₘ detLift b)
  rw [bayesianFilterComb_obj_readout_eq_distMap_samp, statModelComb_readout]
  exact bayesianFilter_statModelComb_step_eq_detLift hb
/-- Factorization of `(bayesianFilterComb.obj (statModelComb f)).step` through
`distMap f ≫ samp X` and any update map `bf`. -/
theorem bayesianFilter_statModelComb_step_eq_of_isUpdateMap {Θ X : C} {f : Θ ⟶ X}
    {bf : X ⊗ (𝟙_ C ⊗ distObj Θ) ⟶ distObj Θ}
    (hbf : (bayesianFilterComb.obj (statModelComb f)).toComb.IsUpdateMap bf) :
    (bayesianFilterComb.obj (statModelComb f)).step =
      (λ_ (distObj Θ)).hom ≫ condSource (distMap f ≫ samp X) ≫
        (𝟙 X ⊗ₘ ((𝟙 X ⊗ₘ (λ_ (distObj Θ)).inv) ≫ bf)) := by
  have h := (Generator.isUpdateMap_iff_condSource
    (bayesianFilterComb.obj (statModelComb f)).toComb bf).mp hbf
  dsimp only [bayesianFilterComb_obj_toComb_state, bayesianFilterComb_obj_toComb_readout,
    statModelComb_state, statModelComb_readout] at h
  rwa [← distMap_samp f] at h
/-- Postcomposing any update map `bf` of `(bayesianFilterComb.obj (statModelComb f)).toComb` with
`samp Θ` recovers `samp Θ ≫ Δ[Θ] ≫ (f ⊗ₘ 𝟙 Θ)` via `condSource (distMap f ≫ samp X)`. -/
theorem samp_copy_statModel_eq_of_isUpdateMap {Θ X : C} {f : Θ ⟶ X}
    {bf : X ⊗ (𝟙_ C ⊗ distObj Θ) ⟶ distObj Θ}
    (hbf : (bayesianFilterComb.obj (statModelComb f)).toComb.IsUpdateMap bf) :
    samp Θ ≫ Δ[Θ] ≫ (f ⊗ₘ 𝟙 Θ) = condSource (distMap f ≫ samp X) ≫
      (𝟙 X ⊗ₘ ((𝟙 X ⊗ₘ (λ_ (distObj Θ)).inv) ≫ bf ≫ samp Θ)) := by
  have hstep := congr_arg (fun m ↦ (λ_ (distObj Θ)).inv ≫ m ≫ (𝟙 X ⊗ₘ samp Θ))
    (bayesianFilter_statModelComb_step_eq_of_isUpdateMap hbf)
  have hL : (λ_ (distObj Θ)).inv ≫ (bayesianFilterComb.obj (statModelComb f)).step ≫
      (𝟙 X ⊗ₘ samp Θ) = samp Θ ≫ Δ[Θ] ≫ (f ⊗ₘ 𝟙 Θ) := by
    change (λ_ (distObj Θ)).inv ≫ bayesianFilterStep (statModelComb f) ≫
      (𝟙 X ⊗ₘ samp (statModelComb f).state) = _
    rw [bayesianFilterStep_comp_samp]; dsimp only [statModelComb_state, statModelComb_step]
    rw [id_tensorHom, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
  rw [hL] at hstep
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom,
    Category.id_comp] using hstep
/-- For every update map `bf` of `(bayesianFilterComb.obj (statModelComb f)).toComb`,
`(𝟙 X ⊗ₘ (λ_ (distObj Θ)).inv) ≫ bf ≫ samp Θ` is a universal Bayesian inverse of `f`. -/
theorem isBayesianInverse_samp_of_isUpdateMap_bayesianFilter {Θ X : C} {f : Θ ⟶ X}
    {bf : X ⊗ (𝟙_ C ⊗ distObj Θ) ⟶ distObj Θ}
    (hbf : (bayesianFilterComb.obj (statModelComb f)).toComb.IsUpdateMap bf) :
    IsBayesianInverse (samp Θ) f ((𝟙 X ⊗ₘ (λ_ (distObj Θ)).inv) ≫ bf ≫ samp Θ) :=
  (isBayesianInverse_samp_iff f _).mpr (samp_copy_statModel_eq_of_isUpdateMap hbf)
/-- Every update map `bf` of `(bayesianFilterComb.obj (statModelComb f)).toComb` is
`(distMap f ≫ samp X)`-generalised-almost-surely equal to
`(𝟙 X ⊗ₘ (λ_ (distObj Θ)).hom) ≫ detLift b`. -/
theorem isGASEq_bayesUpdateMap_of_isUpdateMap {Θ X : C} {f : Θ ⟶ X}
    {bf : X ⊗ (𝟙_ C ⊗ distObj Θ) ⟶ distObj Θ}
    (hbf : (bayesianFilterComb.obj (statModelComb f)).toComb.IsUpdateMap bf)
    {b : X ⊗ distObj Θ ⟶ Θ} (hb : IsBayesianInverse (samp Θ) f b) :
    IsGASEq (distMap f ≫ samp X) bf ((𝟙 X ⊗ₘ (λ_ (distObj Θ)).hom) ≫ detLift b) :=
  isGASEq_of_isUpdateMap_bayesianFilterComb (statModelComb f) hbf (isUpdateMap_bayesUpdateMap hb)
end BayesianInversion

/-! ### 4. Conjugate priors and Jacobs' equation -/

section ConjugatePriors
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- Jacobs' conjugate-prior equation for a statistical model `f : Θ ⟶ X`, prior map `ψ : S ⟶ Θ`,
and hyperparameter update `u : X ⊗ S ⟶ S`. -/
def IsConjugatePrior {Θ X S : C} (f : Θ ⟶ X) (ψ : S ⟶ Θ) (u : X ⊗ S ⟶ S) : Prop :=
  ψ ≫ Δ[Θ] ≫ (f ⊗ₘ 𝟙 Θ) = condSource (ψ ≫ f) ≫ (𝟙 X ⊗ₘ (u ≫ ψ))
/-- Definitional characterization of `IsConjugatePrior`. -/
theorem isConjugatePrior_def {Θ X S : C} (f : Θ ⟶ X) (ψ : S ⟶ Θ) (u : X ⊗ S ⟶ S) :
    IsConjugatePrior f ψ u = (ψ ≫ Δ[Θ] ≫ (f ⊗ₘ 𝟙 Θ) = condSource (ψ ≫ f) ≫ (𝟙 X ⊗ₘ (u ≫ ψ))) := rfl
/-- `IsConjugatePrior f ψ u` holds iff `u ≫ ψ` is a Bayesian inverse of `f` with respect to `ψ`. -/
theorem isConjugatePrior_iff_isBayesianInverse {Θ X S : C} (f : Θ ⟶ X) (ψ : S ⟶ Θ)
    (u : X ⊗ S ⟶ S) : IsConjugatePrior f ψ u ↔ IsBayesianInverse ψ f (u ≫ ψ) :=
  (isBayesianInverse_iff_copy_fst ψ f (u ≫ ψ)).symm
/-- `samp Θ` is a conjugate prior for `f` with deterministic hyperparameter update `detLift b`. -/
theorem isConjugatePrior_samp_detLift [RepresentableMarkovCategory C] {Θ X : C} {f : Θ ⟶ X}
    {b : X ⊗ distObj Θ ⟶ Θ} (hb : IsBayesianInverse (samp Θ) f b) :
    IsConjugatePrior f (samp Θ) (detLift b) := by
  rwa [isConjugatePrior_iff_isBayesianInverse, detLift_samp]
/-- Morphisms `forgetUnifilarComb.obj M ⟶ statModelComb f` characterized via `IsConjugatePrior`. -/
theorem exists_hom_statModelComb_iff {Θ X : C} (M : UnifilarGenerator C X) (f : Θ ⟶ X)
    {u₀ : X ⊗ (𝟙_ C ⊗ M.state) ⟶ M.state} (hu₀ : M.toComb.IsUpdateMap u₀) (ψ : M.state ⟶ Θ) :
    (∃ h : forgetUnifilarComb.obj M ⟶ statModelComb f, h.hom = ψ) ↔
      M.readout = ψ ≫ f ∧ IsConjugatePrior f ψ ((𝟙 X ⊗ₘ (λ_ M.state).inv) ≫ u₀) := by
  have hstep := (Generator.isUpdateMap_iff_condSource M.toComb u₀).mp hu₀; constructor
  · rintro ⟨h, hh⟩; have hh' : (h.hom : M.state ⟶ Θ) = ψ := hh
    have hread : M.toComb.readout = ψ ≫ f := hh' ▸ h.readout_eq_of_point (𝟙 (𝟙_ C))
    have hcomm : M.toComb.step ≫ (𝟙 X ⊗ₘ ψ) = (𝟙 (𝟙_ C) ⊗ₘ ψ) ≫ (statModelComb f).step :=
      hh' ▸ h.comm
    rw [hstep, hread, statModelComb_step, id_tensorHom (𝟙_ C) ψ, leftUnitor_naturality_assoc]
      at hcomm
    simp only [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp] at hcomm
    refine ⟨hread, ?_⟩; rw [isConjugatePrior_def, Category.assoc]
    exact ((cancel_epi (λ_ M.state).hom).mp hcomm).symm
  · rintro ⟨hread, hconj⟩; refine ⟨{ hom := ψ, comm := ?_ }, rfl⟩
    change M.toComb.step ≫ (𝟙 X ⊗ₘ ψ) = (𝟙 (𝟙_ C) ⊗ₘ ψ) ≫ (statModelComb f).step
    change M.toComb.readout = ψ ≫ f at hread
    rw [hstep, hread, statModelComb_step, id_tensorHom (𝟙_ C) ψ, leftUnitor_naturality_assoc,
      Category.assoc, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, ← hconj]
/-- `UnifilarGenerator C X` induced by prior `ψ : S ⟶ Θ` and `(ψ ≫ f)`-g.a.s. deterministic `u`. -/
@[simps! toComb_state toComb_readout, implicit_reducible]
def unifilarGeneratorOfPrior {Θ X S : C} (f : Θ ⟶ X) (ψ : S ⟶ Θ) (u : X ⊗ S ⟶ S)
    (hu_det : IsGASEq₂ (ψ ≫ f) (u ≫ Δ[S]) (Δ[X ⊗ S] ≫ (u ⊗ₘ u))) : UnifilarGenerator C X :=
  unifilarCombOfInterpretation (statModelComb f) ψ ((𝟙 X ⊗ₘ (λ_ S).hom) ≫ u) <| by
    have hcopy := (det_tensor (f := 𝟙 X) (g := (λ_ S).hom) inferInstance
      (det_leftUnitor_hom S)).copy_natural
    rw [comonObj_tensor_comul_eq X S] at hu_det
    rwa [Comon.tensorObj_comul, Comon.tensorObj_comul, ← copy_tensor (𝟙_ C) S,
      ← copy_tensor X (𝟙_ C ⊗ S), statModelComb_readout, ← tensorHom_comp_tensorHom,
      ← Category.assoc, ← hcopy, Category.assoc, Category.assoc (𝟙 X ⊗ₘ (λ_ S).hom) _ (u ⊗ₘ u),
      ← isGASEq₂_iff_isGASEq]
/-- `(𝟙 X ⊗ₘ (λ_ S).hom) ≫ u` is an update map of `unifilarGeneratorOfPrior f ψ u hu_det`. -/
theorem isUpdateMap_unifilarGeneratorOfPrior {Θ X S : C} (f : Θ ⟶ X) (ψ : S ⟶ Θ) (u : X ⊗ S ⟶ S)
    (hu_det : IsGASEq₂ (ψ ≫ f) (u ≫ Δ[S]) (Δ[X ⊗ S] ≫ (u ⊗ₘ u))) :
    (unifilarGeneratorOfPrior f ψ u hu_det).toComb.IsUpdateMap ((𝟙 X ⊗ₘ (λ_ S).hom) ≫ u) :=
  isUpdateMap_unifilarCombOfInterpretation (statModelComb f) ψ _ _

variable [StronglyRepresentableMarkovCategory C]

/-- Equivalence between `detLift ψ` underlying `M ⟶ bayesianFilterComb.obj (statModelComb f)`,
`ψ` underlying `forgetUnifilarComb.obj M ⟶ statModelComb f`, and `IsConjugatePrior`. -/
theorem exists_hom_bayesianFilter_statModelComb_iff {Θ X : C} (M : UnifilarGenerator C X)
    (f : Θ ⟶ X) {u₀ : X ⊗ (𝟙_ C ⊗ M.state) ⟶ M.state} (hu₀ : M.toComb.IsUpdateMap u₀)
    (ψ : M.state ⟶ Θ) :
    ((∃ g : M ⟶ bayesianFilterComb.obj (statModelComb f), g.hom = detLift ψ) ↔
        (∃ h : forgetUnifilarComb.obj M ⟶ statModelComb f, h.hom = ψ)) ∧
      ((∃ g : M ⟶ bayesianFilterComb.obj (statModelComb f), g.hom = detLift ψ) ↔
        M.readout = ψ ≫ f ∧ IsConjugatePrior f ψ ((𝟙 X ⊗ₘ (λ_ M.state).inv) ≫ u₀)) :=
  ⟨exists_hom_bayesianFilterComb_detLift_iff_forget M (statModelComb f) ψ,
    (exists_hom_bayesianFilterComb_detLift_iff_forget M (statModelComb f) ψ).trans
      (exists_hom_statModelComb_iff M f hu₀ ψ)⟩
/-- Under `M.readout = ψ ≫ f`, `detLift ψ` gives `M ⟶ B(f^\circ)` iff `IsConjugatePrior` holds. -/
theorem exists_hom_bayesianFilter_statModelComb_iff_of_readout_eq {Θ X : C}
    (M : UnifilarGenerator C X) (f : Θ ⟶ X) {u₀ : X ⊗ (𝟙_ C ⊗ M.state) ⟶ M.state}
    (hu₀ : M.toComb.IsUpdateMap u₀) (ψ : M.state ⟶ Θ) (hr : M.readout = ψ ≫ f) :
    (∃ g : M ⟶ bayesianFilterComb.obj (statModelComb f), g.hom = detLift ψ) ↔
      IsConjugatePrior f ψ ((𝟙 X ⊗ₘ (λ_ M.state).inv) ≫ u₀) := by
  rw [(exists_hom_bayesianFilter_statModelComb_iff M f hu₀ ψ).2, hr]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
/-- For `unifilarGeneratorOfPrior`, `detLift ψ` gives a morphism to `B(f^\circ)` iff
`IsConjugatePrior f ψ u`. -/
theorem exists_hom_bayesianFilter_unifilarGeneratorOfPrior_iff {Θ X S : C} (f : Θ ⟶ X)
    (ψ : S ⟶ Θ) (u : X ⊗ S ⟶ S) (hu_det : IsGASEq₂ (ψ ≫ f) (u ≫ Δ[S]) (Δ[X ⊗ S] ≫ (u ⊗ₘ u))) :
    (∃ g : unifilarGeneratorOfPrior f ψ u hu_det ⟶ bayesianFilterComb.obj (statModelComb f),
      g.hom = detLift ψ) ↔ IsConjugatePrior f ψ u := by
  have hiff := exists_hom_bayesianFilter_statModelComb_iff_of_readout_eq
    (unifilarGeneratorOfPrior f ψ u hu_det) f (isUpdateMap_unifilarGeneratorOfPrior f ψ u hu_det)
    ψ rfl
  change (∃ g : unifilarGeneratorOfPrior f ψ u hu_det ⟶ bayesianFilterComb.obj (statModelComb f),
      g.hom = detLift ψ) ↔
    IsConjugatePrior f ψ ((𝟙 X ⊗ₘ (λ_ (unifilarGeneratorOfPrior f ψ u hu_det).toComb.state).inv) ≫
      (𝟙 X ⊗ₘ (λ_ S).hom) ≫ u) at hiff
  dsimp only [unifilarGeneratorOfPrior_toComb_state] at hiff
  rw [hiff, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Iso.inv_hom_id,
    id_tensorHom_id, Category.id_comp]
end ConjugatePriors

/-! ### 5. Nonparametric Bayesian inference `Bayes_X` -/

section NonparametricBayes
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- The nonparametric sampling generator `(samp X)^\circ : Generator C X` on `distObj X`. -/
@[simps!, implicit_reducible]
def sampGenerator [RepresentableMarkovCategory C] (X : C) : Generator C X := statModelComb (samp X)

variable [StronglyRepresentableMarkovCategory C]

/-- The readout map of `bayesianFilterComb.obj (sampGenerator X)` is `samp (distObj X) ≫ samp X`. -/
@[simp] theorem bayesianFilter_sampGenerator_readout (X : C) :
    (bayesianFilterComb.obj (sampGenerator X)).readout = samp (distObj X) ≫ samp X := rfl
/-- `(bayesianFilterComb.obj (sampGenerator X)).step` factors via `samp (distObj X) ≫ samp X` and
`detLift b` for any universal Bayesian inverse `b` of `samp X`. -/
theorem bayesianFilter_sampGenerator_step_eq_detLift {X : C}
    {b : X ⊗ distObj (distObj X) ⟶ distObj X}
    (hb : IsBayesianInverse (samp (distObj X)) (samp X) b) :
    (bayesianFilterComb.obj (sampGenerator X)).step =
      (λ_ (distObj (distObj X))).hom ≫ condSource (samp (distObj X) ≫ samp X) ≫
        (𝟙 X ⊗ₘ detLift b) := by
  have h := bayesianFilter_statModelComb_step_eq_detLift hb; rwa [distMap_samp] at h
/-- Factorization of `(bayesianFilterComb.obj (sampGenerator X)).step` through
`samp (distObj X) ≫ samp X` and any update map `bx`. -/
theorem bayesianFilter_sampGenerator_step_eq_of_isUpdateMap {X : C}
    {bx : X ⊗ (𝟙_ C ⊗ distObj (distObj X)) ⟶ distObj (distObj X)}
    (hbx : (bayesianFilterComb.obj (sampGenerator X)).toComb.IsUpdateMap bx) :
    (bayesianFilterComb.obj (sampGenerator X)).step =
      (λ_ (distObj (distObj X))).hom ≫ condSource (samp (distObj X) ≫ samp X) ≫
        (𝟙 X ⊗ₘ ((𝟙 X ⊗ₘ (λ_ (distObj (distObj X))).inv) ≫ bx)) := by
  have h := bayesianFilter_statModelComb_step_eq_of_isUpdateMap hbx; rwa [distMap_samp] at h
/-- Any update map `bx` (`Bayes_X`) yields a universal Bayesian inverse of `samp X`. -/
theorem isBayesianInverse_sampGenerator_of_isUpdateMap {X : C}
    {bx : X ⊗ (𝟙_ C ⊗ distObj (distObj X)) ⟶ distObj (distObj X)}
    (hbx : (bayesianFilterComb.obj (sampGenerator X)).toComb.IsUpdateMap bx) :
    IsBayesianInverse (samp (distObj X)) (samp X)
      ((𝟙 X ⊗ₘ (λ_ (distObj (distObj X))).inv) ≫ bx ≫ samp (distObj X)) :=
  isBayesianInverse_samp_of_isUpdateMap_bayesianFilter hbx
/-- Every update map `bx` (`Bayes_X`) is `(samp (distObj X) ≫ samp X)`-g.a.s. equal to
`bayesUpdateMap b`. -/
theorem isGASEq_sampGenerator_of_isUpdateMap {X : C}
    {bx : X ⊗ (𝟙_ C ⊗ distObj (distObj X)) ⟶ distObj (distObj X)}
    (hbx : (bayesianFilterComb.obj (sampGenerator X)).toComb.IsUpdateMap bx)
    {b : X ⊗ distObj (distObj X) ⟶ distObj X}
    (hb : IsBayesianInverse (samp (distObj X)) (samp X) b) :
    IsGASEq (samp (distObj X) ≫ samp X) bx
      ((𝟙 X ⊗ₘ (λ_ (distObj (distObj X))).hom) ≫ detLift b) := by
  rw [← distMap_samp (samp X)]; exact isGASEq_bayesUpdateMap_of_isUpdateMap hbx hb
end NonparametricBayes

/-! ### 6. Exchangeability of generators and Bayesian reasoners -/

section Exchangeability
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- The unit-eliminated single-step morphism `M.state ⟶ O ⊗ M.state` of `M : Generator C O`. -/
def generatorStep {O : C} (M : Generator C O) : M.state ⟶ O ⊗ M.state := (λ_ M.state).inv ≫ M.step
/-- Definitional formula for `generatorStep`. -/
theorem generatorStep_def {O : C} (M : Generator C O) :
    generatorStep M = (λ_ M.state).inv ≫ M.step := rfl
@[simp] theorem generatorStep_statModelComb {Θ X : C} (f : Θ ⟶ X) :
    generatorStep (statModelComb f) = Δ[Θ] ≫ (f ⊗ₘ 𝟙 Θ) := by
  dsimp [generatorStep, statModelComb]; rw [Iso.inv_hom_id_assoc]
/-- The two-step joint emission-transition morphism `M.state ⟶ (O ⊗ O) ⊗ M.state`. -/
def generatorTwoStep {O : C} (M : Generator C O) : M.state ⟶ (O ⊗ O) ⊗ M.state :=
  generatorStep M ≫ (𝟙 O ⊗ₘ generatorStep M) ≫ (α_ O O M.state).inv
/-- Definitional formula for `generatorTwoStep`. -/
theorem generatorTwoStep_def {O : C} (M : Generator C O) :
    generatorTwoStep M = generatorStep M ≫ (𝟙 O ⊗ₘ generatorStep M) ≫ (α_ O O M.state).inv :=
  rfl
/-- A generator `M : Generator C O` is **exchangeable** if its two-step run is invariant under
swapping the two emitted `O` observations via `(β_ O O).hom ▷ M.state`. -/
def IsExchangeableGenerator {O : C} (M : Generator C O) : Prop :=
  generatorTwoStep M ≫ ((β_ O O).hom ▷ M.state) = generatorTwoStep M
/-- Definitional characterization of `IsExchangeableGenerator`. -/
theorem isExchangeableGenerator_def {O : C} (M : Generator C O) : IsExchangeableGenerator M =
    (generatorTwoStep M ≫ ((β_ O O).hom ▷ M.state) = generatorTwoStep M) := rfl
/-- Explicit coassociative formula for `generatorTwoStep (statModelComb f)`. -/
theorem generatorTwoStep_statModelComb {Θ X : C} (f : Θ ⟶ X) :
    generatorTwoStep (statModelComb f) = Δ[Θ] ≫ ((Δ[Θ] ≫ (f ⊗ₘ f)) ▷ Θ) := by
  rw [generatorTwoStep, generatorStep_statModelComb]; dsimp only [statModelComb_state]
  have h1 : (Δ[Θ] ≫ (f ⊗ₘ 𝟙 Θ)) ≫ (𝟙 X ⊗ₘ (Δ[Θ] ≫ (f ⊗ₘ 𝟙 Θ))) =
      Δ[Θ] ≫ (Θ ◁ Δ[Θ]) ≫ (f ⊗ₘ (f ⊗ₘ 𝟙 Θ)) := by
    rw [Category.assoc Δ[Θ] (f ⊗ₘ 𝟙 Θ), tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp, ← id_tensorHom Θ Δ[Θ], tensorHom_comp_tensorHom, Category.id_comp]
  rw [← Category.assoc, h1, Category.assoc, Category.assoc, associator_inv_naturality f f (𝟙 Θ),
    tensorHom_id, ← Category.assoc (Θ ◁ Δ[Θ]), ← Category.assoc Δ[Θ], ← comul_assoc_flip,
    Category.assoc, ← comp_whiskerRight]
/-- Every i.i.d. statistical-model generator `statModelComb f` (`f^\circ`) is exchangeable. -/
theorem isExchangeable_statModelComb {Θ X : C} (f : Θ ⟶ X) :
    IsExchangeableGenerator (statModelComb f) := by
  rw [isExchangeableGenerator_def, generatorTwoStep_statModelComb]; dsimp only [statModelComb_state]
  rw [Category.assoc, ← comp_whiskerRight, Category.assoc, braiding_naturality,
    IsCommComonObj.comul_comm_assoc]
/-- Every sampling generator `sampGenerator X` (`(samp X)^\circ`) is exchangeable. -/
theorem isExchangeable_sampGenerator [RepresentableMarkovCategory C] (X : C) :
    IsExchangeableGenerator (sampGenerator X) := isExchangeable_statModelComb (samp X)

section StronglyRepresentable
variable [StronglyRepresentableMarkovCategory C]

/-- Sampling the posterior of `generatorStep (bayesianFilterComb.obj K).toComb` equals sampling the
prior followed by `generatorStep K`. -/
@[reassoc] theorem generatorStep_bayesianFilter_comp_samp {O : C} (K : Generator C O) :
    generatorStep (bayesianFilterComb.obj K).toComb ≫ (𝟙 O ⊗ₘ samp K.state) =
      samp K.state ≫ generatorStep K := by
  rw [generatorStep, generatorStep, bayesianFilterComb_obj_toComb_step, Category.assoc,
    bayesianFilterStep_comp_samp, id_tensorHom]
  dsimp only [bayesianFilterComb_obj_toComb_state]; rw [← leftUnitor_inv_naturality_assoc]
/-- Sampling the posterior after two steps of `bayesianFilterComb.obj K` equals sampling the prior
followed by `generatorTwoStep K`. -/
@[reassoc] theorem generatorTwoStep_bayesianFilter_comp_samp {O : C} (K : Generator C O) :
    generatorTwoStep (bayesianFilterComb.obj K).toComb ≫ (𝟙 (O ⊗ O) ⊗ₘ samp K.state) =
      samp K.state ≫ generatorTwoStep K := by
  rw [generatorTwoStep, generatorTwoStep]; dsimp only [bayesianFilterComb_obj_toComb_state]
  rw [Category.assoc, Category.assoc, id_tensorHom (O ⊗ O) (samp K.state),
    ← associator_inv_naturality_right O O (samp K.state), ← id_tensorHom O (O ◁ samp K.state),
    ← Category.assoc (𝟙 O ⊗ₘ generatorStep (bayesianFilterComb.obj K).toComb),
    tensorHom_comp_tensorHom, Category.id_comp, ← id_tensorHom O (samp K.state),
    generatorStep_bayesianFilter_comp_samp, id_tensorHom O (samp K.state ≫ generatorStep K),
    whiskerLeft_comp, ← id_tensorHom O (samp K.state), ← id_tensorHom O (generatorStep K),
    ← Category.assoc (generatorStep (bayesianFilterComb.obj K).toComb),
    generatorStep_bayesianFilter_comp_samp_assoc, Category.assoc, Category.assoc]
/-- Two consecutive steps of `bayesianFilterComb.obj K` are deterministic given `O ⊗ O`. -/
theorem isDeterministicGiven_generatorTwoStep_bayesianFilter {O : C} (K : Generator C O) :
    IsDeterministicGiven (generatorTwoStep (bayesianFilterComb.obj K).toComb) := by
  let BK := (bayesianFilterComb.obj K).toComb; let _ := det_leftUnitor_inv BK.state
  obtain ⟨u, hu, hc⟩ := exists_det_isConditional
    ((isDeterministicGiven_bayesianFilterStep K).deterministic_comp (λ_ BK.state).inv)
  let _ : Deterministic u := hu
  let _ : Deterministic (((β_ O O).hom ▷ BK.state) ≫ (α_ O O BK.state).hom ≫ (𝟙 O ⊗ₘ u) ≫ u) := by
    have h1 : Deterministic ((β_ O O).hom ▷ BK.state) := by
      rw [← tensorHom_id]; exact det_tensor (det_braiding_self O) inferInstance
    exact det_comp h1 (det_comp (det_associator_hom O O BK.state)
      (det_comp (det_tensor inferInstance hu) hu))
  exact (isConditional_seq_of_det hc hc).isDeterministicGiven_of_deterministic
/-- If `K : Generator C O` is exchangeable, then `forgetUnifilarComb.obj (bayesianFilterComb.obj K)`
is also exchangeable. -/
theorem isExchangeable_bayesianFilter {O : C} {K : Generator C O}
    (hK : IsExchangeableGenerator K) :
    IsExchangeableGenerator (forgetUnifilarComb.obj (bayesianFilterComb.obj K)) := by
  change IsExchangeableGenerator (bayesianFilterComb.obj K).toComb
  let BK := (bayesianFilterComb.obj K).toComb
  have hg := isDeterministicGiven_generatorTwoStep_bayesianFilter K
  have ⟨u, hu, hc⟩ := exists_det_isConditional hg
  let _ : Deterministic (((β_ O O).hom ▷ BK.state) ≫ u) := by
    rw [← tensorHom_id]; exact det_comp (det_tensor (det_braiding_self O) inferInstance) hu
  refine eq_of_isDeterministicGiven_comp_samp
    ((isConditional_comp_braiding_fst hc).isDeterministicGiven_of_deterministic) hg ?_
  have hb : ((β_ O O).hom ▷ BK.state) ≫ (𝟙 (O ⊗ O) ⊗ₘ samp K.state) =
      (𝟙 (O ⊗ O) ⊗ₘ samp K.state) ≫ ((β_ O O).hom ▷ K.state) := by
    dsimp only [BK, bayesianFilterComb_obj_toComb_state]; rw [id_tensorHom, whisker_exchange]
  rw [Category.assoc, hb, generatorTwoStep_bayesianFilter_comp_samp_assoc, hK,
    generatorTwoStep_bayesianFilter_comp_samp]
/-- The Bayesian-filtered generator
`forgetUnifilarComb.obj (bayesianFilterComb.obj (statModelComb f))` is exchangeable for every
`f : Θ ⟶ X`. -/
theorem isExchangeable_bayesianFilter_statModelComb {Θ X : C} (f : Θ ⟶ X) :
    IsExchangeableGenerator (forgetUnifilarComb.obj (bayesianFilterComb.obj (statModelComb f))) :=
  isExchangeable_bayesianFilter (isExchangeable_statModelComb f)
/-- The nonparametric Bayesian-filtered generator
`forgetUnifilarComb.obj (bayesianFilterComb.obj (sampGenerator X))` is exchangeable. -/
theorem isExchangeable_bayesianFilter_sampGenerator (X : C) :
    IsExchangeableGenerator (forgetUnifilarComb.obj (bayesianFilterComb.obj (sampGenerator X))) :=
  isExchangeable_bayesianFilter (isExchangeable_sampGenerator X)
/-- Order-independence of two-step Bayesian posterior updates of an exchangeable generator up to
two-sample generalised-almost-sure equality. -/
theorem isGASEq₂_twoStepUpdate_swap_of_isExchangeable {O : C} {K : Generator C O}
    (hK : IsExchangeableGenerator K) {u : O ⊗ distObj K.state ⟶ distObj K.state} [Deterministic u]
    (hu : (bayesianFilterComb.obj K).toComb.IsUpdateMap
      ((𝟙 O ⊗ₘ (λ_ (distObj K.state)).hom) ≫ u)) :
    let BK := (bayesianFilterComb.obj K).toComb
    let u₂ := ((β_ O O).hom ▷ distObj K.state) ≫ (α_ O O (distObj K.state)).hom ≫ (𝟙 O ⊗ₘ u) ≫ u
    IsGASEq₂ (marginalFst (generatorTwoStep BK)) (((β_ O O).hom ▷ distObj K.state) ≫ u₂) u₂ := by
  intro BK u₂; have hiff := Generator.isUpdateMap_leftUnitor_comp_iff BK u
  dsimp only [BK, bayesianFilterComb_obj_toComb_state] at hiff
  have hc₁ : IsConditional (generatorStep BK) u :=
    isConditional_of_condSource_comp (p := BK.readout) (by
      rw [generatorStep]; dsimp only [BK, bayesianFilterComb_obj_toComb_state]
      rw [hiff.mp hu, Iso.inv_hom_id_assoc])
  have hcu₂ : IsConditional (generatorTwoStep BK) u₂ := isConditional_seq_of_det hc₁ hc₁
  have hex : generatorTwoStep BK ≫ ((β_ O O).hom ▷ BK.state) = generatorTwoStep BK :=
    isExchangeable_bayesianFilter hK
  have hswap := isConditional_comp_braiding_fst hcu₂; rw [hex] at hswap; exact hswap.isGASEq₂ hcu₂
/-- Updating a prior twice via `detLift b` is order-independent up to two-sample g.a.s. equality. -/
theorem isGASEq₂_twoStepBayes_swap {Θ X : C} {f : Θ ⟶ X} {b : X ⊗ distObj Θ ⟶ Θ}
    (hb : IsBayesianInverse (samp Θ) f b) :
    let BF := (bayesianFilterComb.obj (statModelComb f)).toComb
    let u₂ := ((β_ X X).hom ▷ distObj Θ) ≫ (α_ X X (distObj Θ)).hom ≫
      (𝟙 X ⊗ₘ detLift b) ≫ detLift b
    IsGASEq₂ (marginalFst (generatorTwoStep BF)) (((β_ X X).hom ▷ distObj Θ) ≫ u₂) u₂ :=
  isGASEq₂_twoStepUpdate_swap_of_isExchangeable (u := detLift b)
    (isExchangeable_statModelComb f) (isUpdateMap_bayesUpdateMap hb)
end StronglyRepresentable

/-- Sharpness witness: the deterministic bit-toggling generator on `Bool` in `Type 0` is **not**
exchangeable, since starting at `false` emits `(false, true)` rather than `(true, false)`. -/
theorem not_isExchangeableGenerator_toggleBool :
    let _ := markovCategoryOfCartesian (Type 0)
    ¬ IsExchangeableGenerator
      ({ state := Bool, step := TypeCat.ofHom (fun p : PUnit × Bool ↦ (p.2, !p.2)),
         readout := TypeCat.ofHom (fun b : Bool ↦ b),
         marginalFst_step := by
           let _ := markovCategoryOfCartesian (Type 0)
           rw [marginalFst_def]; ext ⟨⟨⟩, b⟩; rfl } :
        @Generator (Type 0) _ _ (markovCategoryOfCartesian (Type 0)) Bool) := by
  let _ := markovCategoryOfCartesian (Type 0); dsimp only; intro hex
  rw [isExchangeableGenerator_def] at hex
  have hev := congr_arg (fun k : Bool ⟶ (Bool × Bool) × Bool ↦ (k false).1) hex
  exact Bool.noConfusion (congr_arg Prod.fst hev)
end Exchangeability

end Papers.arxiv_2305_02826
