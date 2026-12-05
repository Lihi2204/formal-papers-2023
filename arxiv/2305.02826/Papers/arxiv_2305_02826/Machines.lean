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

public import PaperLib.CategoryTheory.Monoidal.MarkovCategory.Conditional

/-!
# Stochastic Mealy, Comb, and Unifilar Machines

Formalization of three-wire generalised almost-sure equality, machine categories, readout
compatibility, and update-map factorizations in Section 1.1, Section 2, and Appendix A.2 of
Nathaniel Virgo, *Unifilar Machines and the Adjoint Structure of Bayesian Filtering*
(`arXiv:2305.02826v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_02826.gasSource`, `IsGASEq`, `isGASEq_equivalence`, `isGASEq₂_iff_isGASEq`:
  three-wire generalised `p`-almost-sure equality and its specialization to `IsGASEq₂` at `𝟙_ C`.
* `Papers.arxiv_2305_02826.MealyMachine`, `MealyMachine.Hom`, `MealyMachine.isoMk`:
  stochastic Mealy machines, their morphisms, category structure, and isomorphism constructor.
* `Papers.arxiv_2305_02826.CombMachine`, `CombMachine.Hom`, `CombMachine.isoMk`,
  `combToMealy`: comb machines, their morphisms, and the fully faithful forgetful functor to
  Mealy machines.
* `CombMachine.Hom.discard_tensor_readout`, `CombMachine.Hom.gasSource_readout_eq`,
  `CombMachine.Hom.readout_eq`, `CombMachine.Hom.readout_eq_of_point`: readout-map compatibility
  for comb machine morphisms.
* `condSource_discard_tensor_eq_braiding_gasSource`, `CombMachine.IsUpdateMap`,
  `CombMachine.IsUpdateMap.step_eq`, `CombMachine.IsUpdateMap.step_eq_gasSource`,
  `CombMachine.exists_isUpdateMap`, `CombMachine.IsUpdateMap.isGASEq`: conditional update maps,
  readout-parameterized `gasSource` factorization, and generalised almost-sure uniqueness.
* `Papers.arxiv_2305_02826.UnifilarMealy`, `UnifilarMealy.Hom`, `UnifilarMealy.isoMk`,
  `forgetUnifilarMealy`: unifilar Mealy machines and faithful embedding into Mealy machines.
* `Papers.arxiv_2305_02826.UnifilarComb`, `UnifilarComb.Hom`, `UnifilarComb.isoMk`,
  `forgetUnifilarComb`, `unifilarCombToMealy`,
  `UnifilarComb.isConditionalDeterministic_of_isUpdateMap`, `UnifilarComb.isGASEq_of_isUpdateMap`:
  unifilar comb machines, faithful embedding into comb machines, fully faithful embedding into
  unifilar Mealy machines, and three-wire `M.readout`-g.a.s. determinism of update maps.

## Source correspondence

* `act2023.tex` (`arXiv:2305.02826v2`, Sections 1.1, 2, and
  Appendix A.2):
  - Definition 1.2 (`\label{generalised-almost-surely}`, Eq. `(3)`): `gasSource`, `IsGASEq`,
    `isGASEq_equivalence`, `isGASEq₂_iff_isGASEq`.
  - Definition 2.1 (`\oc{Mealy}(I,O)` and inline Mealy morphism condition): `MealyMachine`,
    `MealyMachine.Hom`, `MealyMachine.isoMk`.
  - Definition 2.2 (`\label{comb-machine-definition}`, Eq. `(7)` `\label{comb-condition}`, and
    2-comb schematic Eq. `(9)`): `CombMachine`, `CombMachine.Hom`, `CombMachine.isoMk`,
    `combToMealy`.
  - Appendix A.2 (`\label{morphisms-of-comb-machines}`, Eq. `(35)`):
    `CombMachine.Hom.discard_tensor_readout`, `CombMachine.Hom.gasSource_readout_eq`,
    `CombMachine.Hom.readout_eq`, `CombMachine.Hom.readout_eq_of_point`.
  - Eq. `(8)`: `condSource_discard_tensor_eq_braiding_gasSource`,
    `isGASEq₂_discard_tensor_iff_isGASEq`, `CombMachine.IsUpdateMap`, `CombMachine.isUpdateMap_iff`,
    `CombMachine.IsUpdateMap.step_eq`, `CombMachine.IsUpdateMap.step_eq_gasSource`,
    `CombMachine.exists_isUpdateMap`, `CombMachine.IsUpdateMap.isGASEq`,
    `CombMachine.IsUpdateMap.isGASEq₂`.
  - Definition 2.3: `UnifilarMealy`,
    `UnifilarMealy.Hom`, `UnifilarMealy.isoMk`, `forgetUnifilarMealy`.
  - Definition 2.4 (`\label{unifilar-comb-machine-definition}`, `act2023.tex:1063`): `UnifilarComb`,
    `UnifilarComb.Hom`, `UnifilarComb.isoMk`, `forgetUnifilarComb`, `unifilarCombToMealy`,
    `UnifilarComb.isConditionalDeterministic_of_isUpdateMap`, `UnifilarComb.isGASEq_of_isUpdateMap`.

## Formalization notes

* Appendix A.2 (`\label{morphisms-of-comb-machines}`, Eq. `(35)`): cancelling `ε[I]` from the
  unconditional identity `(ε[I] ⊗ₘ M.readout) ≫ (λ_ O).hom = (ε[I] ⊗ₘ (f.hom ≫ N.readout)) ≫
  (λ_ O).hom` to obtain `M.readout = f.hom ≫ N.readout` requires `[IsSplitEpi ε[I]]` (e.g. a point
  `𝟙_ C ⟶ I`), recorded in `Papers/arxiv_2305_02826/README.md` (`## Formalization Notes`) with
  sharpness counterexamples in `CartesianMoore.lean` and `DistTransducers.lean`.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2305_02826

open CategoryTheory CategoryTheory.MarkovCategory MonoidalCategory CopyDiscardCategory ComonObj
open PaperLib.CategoryTheory.MarkovCategory
  BraidedCategory

/-! ### 1. Three-wire generalised almost-sure equality -/

section GASEq

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- The three-wire generalised almost-sure equality source `A ⊗ B ⟶ X ⊗ (X ⊗ (B ⊗ A))`. -/
def gasSource {A X : C} (p : A ⟶ X) (B : C) : A ⊗ B ⟶ X ⊗ (X ⊗ (B ⊗ A)) :=
  ((Δ[A] ≫ ((p ≫ Δ[X]) ⊗ₘ 𝟙 A)) ⊗ₘ 𝟙 B) ≫ (α_ (X ⊗ X) A B).hom ≫
    (α_ X X (A ⊗ B)).hom ≫ (𝟙 X ⊗ₘ (𝟙 X ⊗ₘ (β_ A B).hom))

/-- Definitional formula for `gasSource`. -/
theorem gasSource_def {A X : C} (p : A ⟶ X) (B : C) :
    gasSource p B = ((Δ[A] ≫ ((p ≫ Δ[X]) ⊗ₘ 𝟙 A)) ⊗ₘ 𝟙 B) ≫ (α_ (X ⊗ X) A B).hom ≫
      (α_ X X (A ⊗ B)).hom ≫ (𝟙 X ⊗ₘ (𝟙 X ⊗ₘ (β_ A B).hom)) := rfl

private lemma condSource_eq_gasSource_unit {A X : C} (p : A ⟶ X) :
    condSource p = (ρ_ A).inv ≫ gasSource p (𝟙_ C) ≫ (X ◁ (X ◁ (λ_ A).hom)) := by
  rw [gasSource_def, condSource_def]; simp only [tensorHom_id, id_tensorHom, Category.assoc]
  slice_rhs 1 2 => rw [← rightUnitor_inv_naturality]
  simp only [Category.assoc]; congr 2; rw [braiding_tensorUnit_right]
  slice_rhs 4 5 => rw [show (X ◁ (X ◁ ((ρ_ A).hom ≫ (λ_ A).inv))) ≫ (X ◁ (X ◁ (λ_ A).hom)) =
    X ◁ (X ◁ (ρ_ A).hom) by simp [← whiskerLeft_comp]]
  monoidal

/-- Generalised `p`-almost-sure equality of `f g : X ⊗ (B ⊗ A) ⟶ Y` along `p : A ⟶ X`. -/
def IsGASEq {A B X Y : C} (p : A ⟶ X) (f g : X ⊗ (B ⊗ A) ⟶ Y) : Prop :=
  gasSource p B ≫ (𝟙 X ⊗ₘ f) = gasSource p B ≫ (𝟙 X ⊗ₘ g)

/-- Definitional characterization of `IsGASEq`. -/
theorem isGASEq_def {A B X Y : C} (p : A ⟶ X) (f g : X ⊗ (B ⊗ A) ⟶ Y) :
    IsGASEq p f g = (gasSource p B ≫ (𝟙 X ⊗ₘ f) = gasSource p B ≫ (𝟙 X ⊗ₘ g)) := rfl

@[simp, grind =]
theorem isGASEq_iff {A B X Y : C} (p : A ⟶ X) (f g : X ⊗ (B ⊗ A) ⟶ Y) :
    IsGASEq p f g ↔ gasSource p B ≫ (X ◁ f) = gasSource p B ≫ (X ◁ g) := by
  simp [isGASEq_def]

namespace IsGASEq

@[refl]
theorem refl {A B X Y : C} (p : A ⟶ X) (f : X ⊗ (B ⊗ A) ⟶ Y) : IsGASEq p f f := rfl

@[symm]
theorem symm {A B X Y : C} {p : A ⟶ X} {f g : X ⊗ (B ⊗ A) ⟶ Y}
    (h : IsGASEq p f g) : IsGASEq p g f := Eq.symm h

@[trans]
theorem trans {A B X Y : C} {p : A ⟶ X} {f g k : X ⊗ (B ⊗ A) ⟶ Y}
    (h₁ : IsGASEq p f g) (h₂ : IsGASEq p g k) : IsGASEq p f k := Eq.trans h₁ h₂

/-- Strict equality implies `IsGASEq`. -/
theorem of_eq {A B X Y : C} (p : A ⟶ X) {f g : X ⊗ (B ⊗ A) ⟶ Y} (h : f = g) :
    IsGASEq p f g := h ▸ rfl

/-- Post-composition preserves `IsGASEq`. -/
theorem comp {A B X Y Z : C} {p : A ⟶ X} {f g : X ⊗ (B ⊗ A) ⟶ Y}
    (hfg : IsGASEq p f g) (h : Y ⟶ Z) : IsGASEq p (f ≫ h) (g ≫ h) := by
  rw [isGASEq_iff] at hfg ⊢; simp only [whiskerLeft_comp, reassoc_of% hfg]

end IsGASEq

/-- `IsGASEq p` is an equivalence relation on `X ⊗ (B ⊗ A) ⟶ Y`. -/
theorem isGASEq_equivalence {A B X Y : C} (p : A ⟶ X) :
    _root_.Equivalence (IsGASEq (B := B) (Y := Y) p) :=
  ⟨IsGASEq.refl p, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- `IsGASEq₂ p` agrees with `IsGASEq p` at `B = 𝟙_ C` via `𝟙 X ⊗ₘ (λ_ A).hom`. -/
theorem isGASEq₂_iff_isGASEq {A X Y : C} (p : A ⟶ X) (f g : X ⊗ A ⟶ Y) :
    IsGASEq₂ p f g ↔ IsGASEq p ((𝟙 X ⊗ₘ (λ_ A).hom) ≫ f) ((𝟙 X ⊗ₘ (λ_ A).hom) ≫ g) := by
  rw [isGASEq₂_iff, isGASEq_iff, condSource_eq_gasSource_unit]
  simp only [id_tensorHom, whiskerLeft_comp, Category.assoc]
  exact ⟨fun h ↦ (cancel_epi (ρ_ A).inv).mp h, fun h ↦ by rw [h]⟩

end GASEq

/-! ### 2. Mealy machines -/

section Mealy

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]

/-- A stochastic Mealy machine in a monoidal category `C` with input `I` and output `O`. -/
structure MealyMachine (I O : C) where
  /-- The state space of the Mealy machine. -/
  state : C
  /-- The transition-output morphism `I ⊗ state ⟶ O ⊗ state`. -/
  step : I ⊗ state ⟶ O ⊗ state

namespace MealyMachine

variable {C}

/-- A morphism of Mealy machines `(S, α) ⟶ (T, β)` is a state-space morphism commuting with
the transition-output maps. -/
@[ext]
structure Hom {I O : C} (M N : MealyMachine C I O) where
  /-- The underlying state-space morphism. -/
  hom : M.state ⟶ N.state
  /-- Compatibility with the step morphisms. -/
  comm : M.step ≫ (𝟙 O ⊗ₘ hom) = (𝟙 I ⊗ₘ hom) ≫ N.step

/-- Category structure on stochastic Mealy machines. -/
instance {I O : C} : Category.{v} (MealyMachine C I O) where
  Hom M N := Hom M N
  id M := ⟨𝟙 M.state, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    simp only [id_tensorHom, whiskerLeft_comp]
    rw [← Category.assoc, ← id_tensorHom O, f.comm, Category.assoc, ← id_tensorHom O, g.comm,
      ← Category.assoc, id_tensorHom, id_tensorHom]⟩
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp

/-- Extensionality for morphisms of Mealy machines. -/
@[ext]
theorem hom_ext {I O : C} {M N : MealyMachine C I O} {f g : M ⟶ N} (h : f.hom = g.hom) :
    f = g :=
  Hom.ext h

@[simp]
theorem id_hom {I O : C} (M : MealyMachine C I O) : (𝟙 M : M ⟶ M).hom = 𝟙 M.state := rfl

@[simp]
theorem comp_hom {I O : C} {M N K : MealyMachine C I O} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Construct an isomorphism of Mealy machines from a state-space isomorphism commuting with
the step morphisms. -/
@[simps]
def isoMk {I O : C} {M N : MealyMachine C I O} (e : M.state ≅ N.state)
    (h : M.step ≫ (𝟙 O ⊗ₘ e.hom) = (𝟙 I ⊗ₘ e.hom) ≫ N.step) : M ≅ N where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    have h1 := congr_arg (fun m ↦ (I ◁ e.inv) ≫ m ≫ (O ◁ e.inv)) h
    simp only [id_tensorHom, Category.assoc] at h1 ⊢
    rw [← whiskerLeft_comp, e.hom_inv_id, whiskerLeft_id, Category.comp_id,
      ← whiskerLeft_comp_assoc, e.inv_hom_id, whiskerLeft_id, Category.id_comp] at h1
    exact h1.symm⟩
  hom_inv_id := by ext; exact e.hom_inv_id
  inv_hom_id := by ext; exact e.inv_hom_id

end MealyMachine

end Mealy

/-! ### 3. Comb machines, readout compatibility, and `gasSource` update factorization -/

section Comb

private lemma comonObj_tensor_comul_eq {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] (X Y : C) :
    @ComonObj.comul C _ _ (X ⊗ Y) (Comon.instComonObjTensorObj X Y) =
      @ComonObj.comul C _ _ (X ⊗ Y) (CopyDiscardCategory.comonObj (X ⊗ Y)) := by
  rw [Comon.tensorObj_comul, copy_tensor]

/-- Conditioning on `(ε[I] ⊗ₘ r) ≫ (λ_ O).hom` agrees with braiding `I ⊗ S ⟶ S ⊗ I` followed
by `gasSource r I`. -/
theorem condSource_discard_tensor_eq_braiding_gasSource {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [MarkovCategory.{v} C] {I S O : C} (r : S ⟶ O) :
    condSource ((ε[I] ⊗ₘ r) ≫ (λ_ O).hom) = (β_ I S).hom ≫ gasSource r I := by
  have hfac : (ε[I] ⊗ₘ r) ≫ (λ_ O).hom = (ε[I] ▷ S) ≫ (λ_ S).hom ≫ r := by
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality]
  have hcounit : Δ[I] ≫ (ε[I] ▷ I) = (λ_ I).inv :=
    (cancel_mono (λ_ I).hom).mp (by rw [ComonObj.counit_comul, Iso.inv_hom_id])
  have hcoh : ((λ_ I).inv ⊗ₘ 𝟙 (S ⊗ S)) ≫ tensorμ (𝟙_ C) I S S ≫ ((λ_ S).hom ▷ (I ⊗ S)) =
      (β_ I (S ⊗ S)).hom ≫ (α_ S S I).hom ≫ (S ◁ (β_ S I).hom) := by
    dsimp only [tensorμ]
    rw [braiding_tensor_right_hom, SymmetricCategory.braiding_swap_eq_inv_braiding S I,
      tensorHom_id]
    simp only [Category.assoc]
    slice_rhs 5 6 => rw [Iso.inv_hom_id]
    rw [Category.id_comp]
    slice_rhs 4 5 => rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
    rw [Category.comp_id]
    have hu1 : ((λ_ I).inv ▷ (S ⊗ S)) ≫ (α_ (𝟙_ C) I (S ⊗ S)).hom =
        (λ_ (I ⊗ (S ⊗ S))).inv := by monoidal
    have hu2 : (α_ (𝟙_ C) S (I ⊗ S)).inv ≫ ((λ_ S).hom ▷ (I ⊗ S)) =
        (λ_ (S ⊗ (I ⊗ S))).hom := by monoidal
    slice_lhs 1 2 => rw [hu1]
    slice_lhs 5 6 => rw [hu2]
    slice_lhs 2 4 => rw [← whiskerLeft_comp, ← whiskerLeft_comp]
    rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
  have hnat : (Δ[I] ⊗ₘ Δ[S]) ≫ tensorμ I I S S ≫ ((ε[I] ▷ S) ▷ (I ⊗ S)) =
      (𝟙 I ⊗ₘ Δ[S]) ≫ ((λ_ I).inv ⊗ₘ 𝟙 (S ⊗ S)) ≫ tensorμ (𝟙_ C) I S S := by
    have h1 : tensorμ I I S S ≫ ((ε[I] ▷ S) ▷ (I ⊗ S)) =
        ((ε[I] ▷ I) ⊗ₘ 𝟙 (S ⊗ S)) ≫ tensorμ (𝟙_ C) I S S := by
      have hn := tensorμ_natural ε[I] (𝟙 I) (𝟙 S) (𝟙 S)
      simpa only [id_whiskerRight, tensorHom_id] using hn.symm
    rw [h1, ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, hcounit,
      show ((λ_ I).inv ⊗ₘ Δ[S]) = (𝟙 I ⊗ₘ Δ[S]) ≫ ((λ_ I).inv ⊗ₘ 𝟙 (S ⊗ S)) by
        rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id],
      Category.assoc]
  have hfin : (Δ[S] ▷ I) ≫ (α_ S S I).hom ≫ (S ◁ (β_ S I).hom) ≫
      (((r ≫ Δ[O]) ▷ (I ⊗ S)) ≫ (α_ O O (I ⊗ S)).hom) =
      (Δ[S] ▷ I) ≫ (((r ≫ Δ[O]) ▷ S) ▷ I) ≫ (α_ (O ⊗ O) S I).hom ≫
        (α_ O O (S ⊗ I)).hom ≫ (O ◁ (O ◁ (β_ S I).hom)) := by
    simp only [← Category.assoc]
    have hex : (S ◁ (β_ S I).hom) ≫ ((r ≫ Δ[O]) ▷ (I ⊗ S)) =
        ((r ≫ Δ[O]) ▷ (S ⊗ I)) ≫ ((O ⊗ O) ◁ (β_ S I).hom) :=
      whisker_exchange (r ≫ Δ[O]) (β_ S I).hom
    have hassoc : (α_ S S I).hom ≫ ((r ≫ Δ[O]) ▷ (S ⊗ I)) =
        (((r ≫ Δ[O]) ▷ S) ▷ I) ≫ (α_ (O ⊗ O) S I).hom :=
      (associator_naturality_left (r ≫ Δ[O]) S I).symm
    simp only [Category.assoc]
    slice_lhs 3 4 => rw [hex]
    slice_lhs 2 3 => rw [hassoc]
    simp only [Category.assoc]
    congr 3
    monoidal
  rw [condSource_def, gasSource_def, hfac, ← comonObj_tensor_comul_eq, Comon.tensorObj_comul]
  simp only [tensorHom_id, id_tensorHom, comp_whiskerRight, Category.assoc]
  slice_lhs 1 3 => rw [hnat]
  slice_lhs 2 4 => rw [hcoh]
  simp only [id_tensorHom, Category.assoc]
  slice_lhs 1 2 => rw [braiding_naturality_right]
  have hrd : (r ▷ (I ⊗ S)) ≫ (Δ[O] ▷ (I ⊗ S)) = (r ≫ Δ[O]) ▷ (I ⊗ S) :=
    (comp_whiskerRight r Δ[O] (I ⊗ S)).symm
  slice_lhs 5 6 => rw [hrd]
  slice_lhs 2 6 => rw [hfin]
  simp only [comp_whiskerRight, Category.assoc]

/-- Equivalence between `IsGASEq₂` along `(ε[I] ⊗ₘ r) ≫ (λ_ O).hom` and parameterized `IsGASEq r`
at parameter `I`. -/
theorem isGASEq₂_discard_tensor_iff_isGASEq {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] {I S O Y : C} (r : S ⟶ O) (u₁ u₂ : O ⊗ (I ⊗ S) ⟶ Y) :
    IsGASEq₂ ((ε[I] ⊗ₘ r) ≫ (λ_ O).hom) u₁ u₂ ↔ IsGASEq r u₁ u₂ := by
  rw [isGASEq₂_iff, isGASEq_iff, condSource_discard_tensor_eq_braiding_gasSource, Category.assoc,
    Category.assoc]
  exact ⟨fun h ↦ (cancel_epi (β_ I S).hom).mp h, fun h ↦ by rw [h]⟩

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- A comb machine in a Markov category `C` with input `I` and output `O`: a transition-output
morphism `step : I ⊗ state ⟶ O ⊗ state` whose `O`-marginal factors through `readout : state ⟶ O`
independently of `I`. -/
structure CombMachine (I O : C) where
  /-- The state space of the comb machine. -/
  state : C
  /-- The transition-output morphism `I ⊗ state ⟶ O ⊗ state`. -/
  step : I ⊗ state ⟶ O ⊗ state
  /-- The readout map `state ⟶ O`. -/
  readout : state ⟶ O
  /-- Independence of the `O`-marginal from the input `I`. -/
  marginalFst_step : marginalFst step = (ε[I] ⊗ₘ readout) ≫ (λ_ O).hom

namespace CombMachine

variable {C}

/-- A morphism of comb machines is a state-space morphism commuting with the step morphisms. -/
@[ext]
structure Hom {I O : C} (M N : CombMachine C I O) where
  /-- The underlying state-space morphism. -/
  hom : M.state ⟶ N.state
  /-- Compatibility with the step morphisms. -/
  comm : M.step ≫ (𝟙 O ⊗ₘ hom) = (𝟙 I ⊗ₘ hom) ≫ N.step

/-- Category structure on comb machines. -/
instance {I O : C} : Category.{v} (CombMachine C I O) where
  Hom M N := Hom M N
  id M := ⟨𝟙 M.state, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    simp only [id_tensorHom, whiskerLeft_comp]
    rw [← Category.assoc, ← id_tensorHom O, f.comm, Category.assoc, ← id_tensorHom O, g.comm,
      ← Category.assoc, id_tensorHom, id_tensorHom]⟩
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp

/-- Extensionality for morphisms of comb machines. -/
@[ext]
theorem hom_ext {I O : C} {M N : CombMachine C I O} {f g : M ⟶ N} (h : f.hom = g.hom) :
    f = g :=
  Hom.ext h

@[simp]
theorem id_hom {I O : C} (M : CombMachine C I O) : (𝟙 M : M ⟶ M).hom = 𝟙 M.state := rfl

@[simp]
theorem comp_hom {I O : C} {M N K : CombMachine C I O} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Construct an isomorphism of comb machines from a state-space isomorphism commuting with
the step morphisms. -/
@[simps]
def isoMk {I O : C} {M N : CombMachine C I O} (e : M.state ≅ N.state)
    (h : M.step ≫ (𝟙 O ⊗ₘ e.hom) = (𝟙 I ⊗ₘ e.hom) ≫ N.step) : M ≅ N where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    have h1 := congr_arg (fun m ↦ (I ◁ e.inv) ≫ m ≫ (O ◁ e.inv)) h
    simp only [id_tensorHom, Category.assoc] at h1 ⊢
    rw [← whiskerLeft_comp, e.hom_inv_id, whiskerLeft_id, Category.comp_id,
      ← whiskerLeft_comp_assoc, e.inv_hom_id, whiskerLeft_id, Category.id_comp] at h1
    exact h1.symm⟩
  hom_inv_id := by ext; exact e.hom_inv_id
  inv_hom_id := by ext; exact e.inv_hom_id

namespace Hom

/-- Unconditional readout compatibility of a comb machine morphism after tensoring with `ε[I]`. -/
theorem discard_tensor_readout {I O : C} {M N : CombMachine C I O} (f : M ⟶ N) :
    (ε[I] ⊗ₘ M.readout) ≫ (λ_ O).hom = (ε[I] ⊗ₘ (f.hom ≫ N.readout)) ≫ (λ_ O).hom := by
  have hm := congr_arg marginalFst f.comm
  rw [marginalFst_comp_tensorHom, Category.comp_id, M.marginalFst_step,
    marginalFst_comp, N.marginalFst_step, ← Category.assoc, tensorHom_comp_tensorHom,
    discard_natural] at hm
  exact hm

/-- Unconditional equality of `gasSource` along `M.readout` and `f.hom ≫ N.readout` at parameter
`I`, valid for every input object `I` without split-epimorphism assumptions. -/
theorem gasSource_readout_eq {I O : C} {M N : CombMachine C I O} (f : M ⟶ N) :
    gasSource M.readout I = gasSource (f.hom ≫ N.readout) I := by
  apply (cancel_epi (β_ I M.state).hom).mp
  rw [← condSource_discard_tensor_eq_braiding_gasSource,
    ← condSource_discard_tensor_eq_braiding_gasSource, f.discard_tensor_readout]

/-- Given a point `i : 𝟙_ C ⟶ I` of the input space, every comb machine morphism commutes with
the readout maps: `M.readout = f.hom ≫ N.readout`. -/
theorem readout_eq_of_point {I O : C} {M N : CombMachine C I O} (f : M ⟶ N)
    (i : 𝟙_ C ⟶ I) : M.readout = f.hom ≫ N.readout := by
  have hred : ∀ r : M.state ⟶ O,
      (λ_ M.state).inv ≫ (i ▷ M.state) ≫ (ε[I] ⊗ₘ r) ≫ (λ_ O).hom = r := fun r ↦ by
    rw [← tensorHom_id]
    slice_lhs 2 3 => rw [tensorHom_comp_tensorHom, discard_natural, discard_unit, Category.id_comp]
    rw [id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [← hred M.readout, f.discard_tensor_readout, hred (f.hom ≫ N.readout)]

/-- When `ε[I]` is a split epimorphism, every comb machine morphism commutes with the readout
maps: `M.readout = f.hom ≫ N.readout`. -/
theorem readout_eq {I O : C} {M N : CombMachine C I O} (f : M ⟶ N) [IsSplitEpi ε[I]] :
    M.readout = f.hom ≫ N.readout :=
  f.readout_eq_of_point (section_ ε[I])

end Hom

/-! ### 4. Update maps -/

/-- `u : O ⊗ (I ⊗ M.state) ⟶ M.state` is an update map of the comb machine `M` if it is a
conditional of `M.step`. -/
def IsUpdateMap {I O : C} (M : CombMachine C I O) (u : O ⊗ (I ⊗ M.state) ⟶ M.state) : Prop :=
  IsConditional M.step u

/-- Definitional characterization of `CombMachine.IsUpdateMap`. -/
theorem isUpdateMap_def {I O : C} (M : CombMachine C I O)
    (u : O ⊗ (I ⊗ M.state) ⟶ M.state) :
    M.IsUpdateMap u = IsConditional M.step u := rfl

@[simp, grind =]
theorem isUpdateMap_iff {I O : C} (M : CombMachine C I O)
    (u : O ⊗ (I ⊗ M.state) ⟶ M.state) :
    M.IsUpdateMap u ↔
      condSource ((ε[I] ⊗ₘ M.readout) ≫ (λ_ O).hom) ≫ (O ◁ u) = M.step := by
  rw [isUpdateMap_def, isConditional_iff, M.marginalFst_step]

/-- Any update map `u` of `M` factors `M.step` through the readout map via `condSource`. -/
theorem IsUpdateMap.step_eq {I O : C} {M : CombMachine C I O}
    {u : O ⊗ (I ⊗ M.state) ⟶ M.state} (hu : M.IsUpdateMap u) :
    M.step = condSource ((ε[I] ⊗ₘ M.readout) ≫ (λ_ O).hom) ≫ (𝟙 O ⊗ₘ u) := by
  rw [id_tensorHom]
  exact ((isUpdateMap_iff M u).mp hu).symm

/-- Any update map `u` of `M` factors `M.step` through `gasSource M.readout I`. -/
theorem IsUpdateMap.step_eq_gasSource {I O : C} {M : CombMachine C I O}
    {u : O ⊗ (I ⊗ M.state) ⟶ M.state} (hu : M.IsUpdateMap u) :
    M.step = (β_ I M.state).hom ≫ gasSource M.readout I ≫ (𝟙 O ⊗ₘ u) := by
  rw [hu.step_eq, condSource_discard_tensor_eq_braiding_gasSource, Category.assoc]

/-- In a Markov category with conditionals, every comb machine admits an update map. -/
theorem exists_isUpdateMap [HasConditionals C] {I O : C} (M : CombMachine C I O) :
    ∃ u : O ⊗ (I ⊗ M.state) ⟶ M.state, M.IsUpdateMap u :=
  HasConditionals.exists_isConditional M.step

/-- Any two update maps of a comb machine `M` are `((ε[I] ⊗ₘ M.readout) ≫ (λ_ O).hom)`-g.a.s.
equal. -/
theorem IsUpdateMap.isGASEq₂ {I O : C} {M : CombMachine C I O}
    {u₁ u₂ : O ⊗ (I ⊗ M.state) ⟶ M.state} (h₁ : M.IsUpdateMap u₁) (h₂ : M.IsUpdateMap u₂) :
    IsGASEq₂ ((ε[I] ⊗ₘ M.readout) ≫ (λ_ O).hom) u₁ u₂ :=
  M.marginalFst_step ▸ IsConditional.isGASEq₂ h₁ h₂

/-- Any two update maps of a comb machine `M` are `M.readout`-generalised-almost-surely equal at
parameter `I` (`IsGASEq M.readout u₁ u₂`). -/
theorem IsUpdateMap.isGASEq {I O : C} {M : CombMachine C I O}
    {u₁ u₂ : O ⊗ (I ⊗ M.state) ⟶ M.state} (h₁ : M.IsUpdateMap u₁) (h₂ : M.IsUpdateMap u₂) :
    IsGASEq M.readout u₁ u₂ :=
  (isGASEq₂_discard_tensor_iff_isGASEq M.readout u₁ u₂).mp (h₁.isGASEq₂ h₂)

/-- A morphism `((ε[I] ⊗ₘ M.readout) ≫ (λ_ O).hom)`-g.a.s. equal to an update map of `M` is
also an update map of `M`. -/
theorem IsUpdateMap.of_isGASEq₂ {I O : C} {M : CombMachine C I O}
    {u₁ u₂ : O ⊗ (I ⊗ M.state) ⟶ M.state} (h₁ : M.IsUpdateMap u₁)
    (heq : IsGASEq₂ ((ε[I] ⊗ₘ M.readout) ≫ (λ_ O).hom) u₁ u₂) : M.IsUpdateMap u₂ :=
  IsConditional.of_isGASEq₂ h₁ (M.marginalFst_step ▸ heq)

/-- A morphism `M.readout`-g.a.s. equal (at parameter `I`) to an update map of `M` is also an
update map of `M`. -/
theorem IsUpdateMap.of_isGASEq {I O : C} {M : CombMachine C I O}
    {u₁ u₂ : O ⊗ (I ⊗ M.state) ⟶ M.state} (h₁ : M.IsUpdateMap u₁)
    (heq : IsGASEq M.readout u₁ u₂) : M.IsUpdateMap u₂ :=
  h₁.of_isGASEq₂ ((isGASEq₂_discard_tensor_iff_isGASEq M.readout u₁ u₂).mpr heq)

end CombMachine

/-- The forgetful functor from comb machines to Mealy machines, forgetting the readout map. -/
@[simps]
def combToMealy {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]
    {I O : C} : CombMachine C I O ⥤ MealyMachine C I O where
  obj M := ⟨M.state, M.step⟩
  map f := ⟨f.hom, f.comm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `combToMealy` is full. -/
instance {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]
    {I O : C} : (combToMealy (C := C) (I := I) (O := O)).Full where
  map_surjective f := ⟨⟨f.hom, f.comm⟩, rfl⟩

/-- `combToMealy` is faithful. -/
instance {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]
    {I O : C} : (combToMealy (C := C) (I := I) (O := O)).Faithful where
  map_injective h := by ext; exact congr_arg MealyMachine.Hom.hom h

end Comb

/-! ### 5. Unifilar Mealy and unifilar comb machines -/

section Unifilar

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- A unifilar Mealy machine in a Markov category `C` is a Mealy machine whose transition-output
morphism is deterministic given the output `O`. -/
structure UnifilarMealy (I O : C) where
  /-- The underlying Mealy machine. -/
  toMealy : MealyMachine C I O
  /-- The step morphism is deterministic given the output `O`. -/
  isDeterministicGiven : IsDeterministicGiven toMealy.step

namespace UnifilarMealy

variable {C}

/-- The state space of a unifilar Mealy machine. -/
abbrev state {I O : C} (M : UnifilarMealy C I O) : C := M.toMealy.state

/-- The transition-output morphism of a unifilar Mealy machine. -/
abbrev step {I O : C} (M : UnifilarMealy C I O) : I ⊗ M.state ⟶ O ⊗ M.state := M.toMealy.step

/-- A morphism of unifilar Mealy machines is a deterministic morphism of the underlying Mealy
machines. -/
@[ext]
structure Hom {I O : C} (M N : UnifilarMealy C I O) where
  /-- The underlying state-space morphism. -/
  hom : M.state ⟶ N.state
  /-- Compatibility with the step morphisms. -/
  comm : M.step ≫ (𝟙 O ⊗ₘ hom) = (𝟙 I ⊗ₘ hom) ≫ N.step
  /-- Determinism of the state-space morphism. -/
  [det : Deterministic hom]

attribute [local instance] Hom.det

/-- Category structure on unifilar Mealy machines. -/
instance {I O : C} : Category.{v} (UnifilarMealy C I O) where
  Hom M N := Hom M N
  id M := ⟨𝟙 M.state, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    simp only [id_tensorHom, whiskerLeft_comp]
    rw [← Category.assoc, ← id_tensorHom O, f.comm, Category.assoc, ← id_tensorHom O, g.comm,
      ← Category.assoc, id_tensorHom, id_tensorHom]⟩
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp

/-- Determinism of the underlying state-space morphism of a unifilar Mealy machine morphism. -/
instance {I O : C} {M N : UnifilarMealy C I O} (f : M ⟶ N) : Deterministic f.hom := f.det

/-- Extensionality for morphisms of unifilar Mealy machines. -/
@[ext]
theorem hom_ext {I O : C} {M N : UnifilarMealy C I O} {f g : M ⟶ N} (h : f.hom = g.hom) :
    f = g :=
  Hom.ext h

@[simp]
theorem id_hom {I O : C} (M : UnifilarMealy C I O) : (𝟙 M : M ⟶ M).hom = 𝟙 M.state := rfl

@[simp]
theorem comp_hom {I O : C} {M N K : UnifilarMealy C I O} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Construct an isomorphism of unifilar Mealy machines from a deterministic isomorphism of state
spaces commuting with the step morphisms. -/
@[simps]
def isoMk {I O : C} {M N : UnifilarMealy C I O} (e : M.state ≅ N.state) [Deterministic e.hom]
    (h : M.step ≫ (𝟙 O ⊗ₘ e.hom) = (𝟙 I ⊗ₘ e.hom) ≫ N.step) : M ≅ N where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    have h1 := congr_arg (fun m ↦ (I ◁ e.inv) ≫ m ≫ (O ◁ e.inv)) h
    simp only [id_tensorHom, Category.assoc] at h1 ⊢
    rw [← whiskerLeft_comp, e.hom_inv_id, whiskerLeft_id, Category.comp_id,
      ← whiskerLeft_comp_assoc, e.inv_hom_id, whiskerLeft_id, Category.id_comp] at h1
    exact h1.symm⟩
  hom_inv_id := by ext; exact e.hom_inv_id
  inv_hom_id := by ext; exact e.inv_hom_id

end UnifilarMealy

/-- The forgetful functor `F_Mealy : UnifilarMealy C I O ⥤ MealyMachine C I O`, forgetting
conditional determinism of the step morphism and determinism of morphisms. -/
@[simps]
def forgetUnifilarMealy {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] {I O : C} : UnifilarMealy C I O ⥤ MealyMachine C I O where
  obj M := ⟨M.state, M.step⟩
  map f := ⟨f.hom, f.comm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `forgetUnifilarMealy` is faithful. -/
instance {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]
    {I O : C} : (forgetUnifilarMealy (C := C) (I := I) (O := O)).Faithful where
  map_injective h := by ext; exact congr_arg MealyMachine.Hom.hom h

/-- A unifilar comb machine in a Markov category `C` is a comb machine whose transition-output
morphism is deterministic given the output `O`. -/
structure UnifilarComb (I O : C) where
  /-- The underlying comb machine. -/
  toComb : CombMachine C I O
  /-- The step morphism is deterministic given the output `O`. -/
  isDeterministicGiven : IsDeterministicGiven toComb.step

namespace UnifilarComb

variable {C}

/-- The state space of a unifilar comb machine. -/
abbrev state {I O : C} (M : UnifilarComb C I O) : C := M.toComb.state

/-- The transition-output morphism of a unifilar comb machine. -/
abbrev step {I O : C} (M : UnifilarComb C I O) : I ⊗ M.state ⟶ O ⊗ M.state := M.toComb.step

/-- The readout map of a unifilar comb machine. -/
abbrev readout {I O : C} (M : UnifilarComb C I O) : M.state ⟶ O := M.toComb.readout

/-- A morphism of unifilar comb machines is a deterministic morphism of the underlying comb
machines. -/
@[ext]
structure Hom {I O : C} (M N : UnifilarComb C I O) where
  /-- The underlying state-space morphism. -/
  hom : M.state ⟶ N.state
  /-- Compatibility with the step morphisms. -/
  comm : M.step ≫ (𝟙 O ⊗ₘ hom) = (𝟙 I ⊗ₘ hom) ≫ N.step
  /-- Determinism of the state-space morphism. -/
  [det : Deterministic hom]

attribute [local instance] Hom.det

/-- Category structure on unifilar comb machines. -/
instance {I O : C} : Category.{v} (UnifilarComb C I O) where
  Hom M N := Hom M N
  id M := ⟨𝟙 M.state, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    simp only [id_tensorHom, whiskerLeft_comp]
    rw [← Category.assoc, ← id_tensorHom O, f.comm, Category.assoc, ← id_tensorHom O, g.comm,
      ← Category.assoc, id_tensorHom, id_tensorHom]⟩
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp

/-- Determinism of the underlying state-space morphism of a unifilar comb machine morphism. -/
instance {I O : C} {M N : UnifilarComb C I O} (f : M ⟶ N) : Deterministic f.hom := f.det

/-- Extensionality for morphisms of unifilar comb machines. -/
@[ext]
theorem hom_ext {I O : C} {M N : UnifilarComb C I O} {f g : M ⟶ N} (h : f.hom = g.hom) :
    f = g :=
  Hom.ext h

@[simp]
theorem id_hom {I O : C} (M : UnifilarComb C I O) : (𝟙 M : M ⟶ M).hom = 𝟙 M.state := rfl

@[simp]
theorem comp_hom {I O : C} {M N K : UnifilarComb C I O} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Construct an isomorphism of unifilar comb machines from a deterministic isomorphism of state
spaces commuting with the step morphisms. -/
@[simps]
def isoMk {I O : C} {M N : UnifilarComb C I O} (e : M.state ≅ N.state) [Deterministic e.hom]
    (h : M.step ≫ (𝟙 O ⊗ₘ e.hom) = (𝟙 I ⊗ₘ e.hom) ≫ N.step) : M ≅ N where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    have h1 := congr_arg (fun m ↦ (I ◁ e.inv) ≫ m ≫ (O ◁ e.inv)) h
    simp only [id_tensorHom, Category.assoc] at h1 ⊢
    rw [← whiskerLeft_comp, e.hom_inv_id, whiskerLeft_id, Category.comp_id,
      ← whiskerLeft_comp_assoc, e.inv_hom_id, whiskerLeft_id, Category.id_comp] at h1
    exact h1.symm⟩
  hom_inv_id := by ext; exact e.hom_inv_id
  inv_hom_id := by ext; exact e.inv_hom_id

end UnifilarComb

/-- The forgetful functor `F : UnifilarComb C I O ⥤ CombMachine C I O`, forgetting conditional
determinism of the step morphism and determinism of morphisms. -/
@[simps]
def forgetUnifilarComb {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] {I O : C} : UnifilarComb C I O ⥤ CombMachine C I O where
  obj M := ⟨M.state, M.step, M.readout, M.toComb.marginalFst_step⟩
  map f := ⟨f.hom, f.comm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `forgetUnifilarComb` is faithful. -/
instance {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]
    {I O : C} : (forgetUnifilarComb (C := C) (I := I) (O := O)).Faithful where
  map_injective h := by ext; exact congr_arg CombMachine.Hom.hom h

/-- The forgetful functor from unifilar comb machines to unifilar Mealy machines, forgetting the
readout map. -/
@[simps]
def unifilarCombToMealy {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] {I O : C} : UnifilarComb C I O ⥤ UnifilarMealy C I O where
  obj M := ⟨⟨M.state, M.step⟩, M.isDeterministicGiven⟩
  map f := ⟨f.hom, f.comm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `unifilarCombToMealy` is full. -/
instance {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]
    {I O : C} : (unifilarCombToMealy (C := C) (I := I) (O := O)).Full where
  map_surjective f := ⟨{ hom := f.hom, comm := f.comm, det := f.det }, rfl⟩

/-- `unifilarCombToMealy` is faithful. -/
instance {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]
    {I O : C} : (unifilarCombToMealy (C := C) (I := I) (O := O)).Faithful where
  map_injective h := by ext; exact congr_arg UnifilarMealy.Hom.hom h

/-- The forgetful square from `UnifilarComb C I O` to `MealyMachine C I O` commutes on the nose. -/
theorem unifilarCombToMealy_comp_forgetUnifilarMealy {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [MarkovCategory.{v} C] {I O : C} :
    (unifilarCombToMealy (C := C) (I := I) (O := O)) ⋙ forgetUnifilarMealy =
      forgetUnifilarComb ⋙ combToMealy := rfl

/-- Any update map of a unifilar comb machine is conditionally deterministic for its step. -/
theorem UnifilarComb.isConditionalDeterministic_of_isUpdateMap {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [MarkovCategory.{v} C] {I O : C} (M : UnifilarComb C I O)
    {u : O ⊗ (I ⊗ M.state) ⟶ M.state} (hu : M.toComb.IsUpdateMap u) :
    IsConditionalDeterministic M.step u :=
  (isDeterministicGiven_iff_of_isConditional hu).mp M.isDeterministicGiven

/-- Any update map `u` of a unifilar comb machine `M` is `M.readout`-g.a.s. deterministic in the
three-wire sense (`act2023.tex:1063`). -/
theorem UnifilarComb.isGASEq_of_isUpdateMap {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [MarkovCategory.{v} C] {I O : C} (M : UnifilarComb C I O)
    {u : O ⊗ (I ⊗ M.state) ⟶ M.state} (hu : M.toComb.IsUpdateMap u) :
    IsGASEq M.readout (u ≫ Δ[M.state]) (Δ[O ⊗ (I ⊗ M.state)] ≫ (u ⊗ₘ u)) := by
  have hd := M.isConditionalDeterministic_of_isUpdateMap hu
  rw [isConditionalDeterministic_iff_isGASEq₂, M.toComb.marginalFst_step,
    isGASEq₂_discard_tensor_iff_isGASEq] at hd
  have hnest :
      @ComonObj.comul C _ _ (O ⊗ (I ⊗ M.state))
        (@Comon.instComonObjTensorObj C _ _ _ O (I ⊗ M.state)
          (CopyDiscardCategory.comonObj O) (CopyDiscardCategory.comonObj (I ⊗ M.state))) =
      @ComonObj.comul C _ _ (O ⊗ (I ⊗ M.state))
        (@Comon.instComonObjTensorObj C _ _ _ O (I ⊗ M.state)
          (CopyDiscardCategory.comonObj O) (Comon.instComonObjTensorObj I M.state)) := by
    rw [Comon.tensorObj_comul, Comon.tensorObj_comul, comonObj_tensor_comul_eq]
  change IsGASEq M.readout (u ≫ Δ[M.state])
    (@ComonObj.comul C _ _ (O ⊗ (I ⊗ M.state))
      (@Comon.instComonObjTensorObj C _ _ _ O (I ⊗ M.state)
        (CopyDiscardCategory.comonObj O) (CopyDiscardCategory.comonObj (I ⊗ M.state))) ≫
      (u ⊗ₘ u)) at hd
  rwa [hnest] at hd

/-- Unconditional readout compatibility of a unifilar comb machine morphism after tensoring with
`ε[I]`. -/
theorem UnifilarComb.Hom.discard_tensor_readout {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [MarkovCategory.{v} C] {I O : C} {M N : UnifilarComb C I O}
    (f : M ⟶ N) :
    (ε[I] ⊗ₘ M.readout) ≫ (λ_ O).hom = (ε[I] ⊗ₘ (f.hom ≫ N.readout)) ≫ (λ_ O).hom :=
  CombMachine.Hom.discard_tensor_readout (forgetUnifilarComb.map f)

/-- Given a point `i : 𝟙_ C ⟶ I`, every unifilar comb machine morphism commutes with the readout
maps. -/
theorem UnifilarComb.Hom.readout_eq_of_point {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [MarkovCategory.{v} C] {I O : C} {M N : UnifilarComb C I O}
    (f : M ⟶ N) (i : 𝟙_ C ⟶ I) : M.readout = f.hom ≫ N.readout :=
  CombMachine.Hom.readout_eq_of_point (forgetUnifilarComb.map f) i

/-- When `ε[I]` is a split epimorphism, every unifilar comb machine morphism commutes with the
readout maps. -/
theorem UnifilarComb.Hom.readout_eq {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] {I O : C} {M N : UnifilarComb C I O} (f : M ⟶ N)
    [IsSplitEpi ε[I]] : M.readout = f.hom ≫ N.readout :=
  CombMachine.Hom.readout_eq (forgetUnifilarComb.map f)

end Unifilar

end Papers.arxiv_2305_02826
