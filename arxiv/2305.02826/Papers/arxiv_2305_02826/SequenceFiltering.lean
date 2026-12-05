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
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-!
# Bayesian Filtering on Finite Input-Output Sequences

Formalization of Appendix A.3 (`\label{filtering-on-sequences}`, lines 2560–2695) of Nathaniel
Virgo, *Unifilar Machines and the Adjoint Structure of Bayesian Filtering* (`arXiv:2305.02826v2`),
under standard Lean axioms.

Given `K : CombMachine C I O` (or `MealyMachine C I O`) in a strongly representable Markov category
`C`, we define the `n`-step joint run `seqJointRun K n` (Eq. `(36)`) and the `n`-fold chained
update `chainedUpdate u n` (Eq. `(37)`). Supplying the full inductive string-diagram proof omitted
in Appendix A.3 (using conditional determinism at each stage), we prove that
`chainedUpdate u n ≫ samp K.state` is a conditional of `seqJointRun K n` and its deterministic lift
is `(marginalFst (seqJointRun K n))`-g.a.s. equal to `chainedUpdate u n` (Eq. `(38)`).

## Main declarations

* `seqComp`, `MealyMachine.seqStep`, `CombMachine.toMealy`, `seqJointRunMealy`, `seqJointRun`,
  `chainCond`, `chainedUpdate`: `n`-step sequential runs and chained updates (reusing iterated
  monoidal powers `TauCeti.tensorPow` from `TauCeti` rather than declaring them locally).
* `IsConditional.seqComp`, `IsConditionalDeterministic.seqComp`,
  `UnifilarMealy.isConditional_seqStep`, `UnifilarMealy.isConditionalDeterministic_seqStep`,
  `UnifilarMealy.isDeterministicGiven_seqStep`: general unifilar chained-conditional theorem.
* `bayesianFilterMealy_seqStep_comp_samp`, `bayesianFilterComb_seqStep_comp_samp`,
  `isConditional_seqJointRun_chainedUpdate_samp`, `isGASEq₂_detLift_chainedUpdate_samp`:
  Appendix A.3 sequence-filtering theorems (Eqs. `(36)`–`(38)`).

## Source correspondence

* `act2023.tex` (`arXiv:2305.02826v2`, Appendix A.3
  `\label{filtering-on-sequences}`, lines 2560–2695):
  - Eq. `(36)`: `seqJointRunMealy`, `seqJointRun`.
  - Eq. `(37)`: `chainCond`, `chainedUpdate`.
  - Eq. `(38)`: `isConditional_seqJointRunMealy_chainedUpdate_samp`,
    `isConditional_seqJointRun_chainedUpdate_samp`, `isGASEq₂_detLift_chainedUpdate_samp_mealy`,
    `isGASEq₂_detLift_chainedUpdate_samp`.

## Formalization notes

None.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2305_02826

open CategoryTheory CategoryTheory.MarkovCategory MonoidalCategory CopyDiscardCategory ComonObj
open PaperLib.CategoryTheory.MarkovCategory
  BraidedCategory TauCeti

/-! ### 1. Iterated monoidal powers, sequential runs, and chained updates -/

section Definitions
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

section BraidedDefs
variable [BraidedCategory C]

/-- Input reassociation-swap `(I₁ ⊗ I₂) ⊗ S ⟶ I₂ ⊗ (I₁ ⊗ S)` routing `I₁` to the inner stage. -/
def seqInSwap (I₁ I₂ S : C) : (I₁ ⊗ I₂) ⊗ S ⟶ I₂ ⊗ (I₁ ⊗ S) :=
  ((β_ I₁ I₂).hom ▷ S) ≫ (α_ I₂ I₁ S).hom
/-- Definitional formula for `seqInSwap`. -/
theorem seqInSwap_def (I₁ I₂ S : C) :
    seqInSwap I₁ I₂ S = ((β_ I₁ I₂).hom ▷ S) ≫ (α_ I₂ I₁ S).hom := rfl
/-- Middle swap `I₂ ⊗ (O₁ ⊗ T) ⟶ O₁ ⊗ (I₂ ⊗ T)` passing remaining input `I₂` past output `O₁`. -/
def seqMidSwap (I₂ O₁ T : C) : I₂ ⊗ (O₁ ⊗ T) ⟶ O₁ ⊗ (I₂ ⊗ T) :=
  (α_ I₂ O₁ T).inv ≫ ((β_ I₂ O₁).hom ▷ T) ≫ (α_ O₁ I₂ T).hom
/-- Definitional formula for `seqMidSwap`. -/
theorem seqMidSwap_def (I₂ O₁ T : C) :
    seqMidSwap I₂ O₁ T = (α_ I₂ O₁ T).inv ≫ ((β_ I₂ O₁).hom ▷ T) ≫ (α_ O₁ I₂ T).hom := rfl
/-- Two-stage sequential composition of `f₁ : I₁ ⊗ S ⟶ O₁ ⊗ T` and `f₂ : I₂ ⊗ T ⟶ O₂ ⊗ U`. -/
def seqComp {I₁ I₂ O₁ O₂ S T U : C} (f₁ : I₁ ⊗ S ⟶ O₁ ⊗ T) (f₂ : I₂ ⊗ T ⟶ O₂ ⊗ U) :
    (I₁ ⊗ I₂) ⊗ S ⟶ (O₁ ⊗ O₂) ⊗ U :=
  seqInSwap I₁ I₂ S ≫ (I₂ ◁ f₁) ≫ seqMidSwap I₂ O₁ T ≫ (O₁ ◁ f₂) ≫ (α_ O₁ O₂ U).inv
/-- Two-stage chained conditional `(O₁ ⊗ O₂) ⊗ ((I₁ ⊗ I₂) ⊗ S) ⟶ U` feeding `c₁` into `c₂`. -/
def chainCond {I₁ I₂ O₁ O₂ S T U : C} (c₁ : O₁ ⊗ (I₁ ⊗ S) ⟶ T) (c₂ : O₂ ⊗ (I₂ ⊗ T) ⟶ U) :
    (O₁ ⊗ O₂) ⊗ ((I₁ ⊗ I₂) ⊗ S) ⟶ U :=
  ((O₁ ⊗ O₂) ◁ seqInSwap I₁ I₂ S) ≫ ((β_ O₁ O₂).hom ▷ (I₂ ⊗ (I₁ ⊗ S))) ≫
    tensorμ O₂ O₁ I₂ (I₁ ⊗ S) ≫ (α_ O₂ I₂ (O₁ ⊗ (I₁ ⊗ S))).hom ≫ (O₂ ◁ (I₂ ◁ c₁)) ≫ c₂

/-- The `n`-step transition-output morphism `tensorPow I n ⊗ M.state ⟶ tensorPow O n ⊗ M.state`. -/
def MealyMachine.seqStep {I O : C} (M : MealyMachine C I O) :
    ∀ n : ℕ, tensorPow I n ⊗ M.state ⟶ tensorPow O n ⊗ M.state
  | 0 => 𝟙 (𝟙_ C ⊗ M.state)
  | n + 1 => seqComp M.step (M.seqStep n)
@[simp] theorem MealyMachine.seqStep_zero {I O : C} (M : MealyMachine C I O) :
    M.seqStep 0 = 𝟙 (𝟙_ C ⊗ M.state) := rfl
@[simp] theorem MealyMachine.seqStep_succ {I O : C} (M : MealyMachine C I O) (n : ℕ) :
    M.seqStep (n + 1) = seqComp M.step (M.seqStep n) := rfl

/-- Iterated `n`-step chained update `tensorPow O n ⊗ (tensorPow I n ⊗ S) ⟶ S` from `u`. -/
def chainedUpdate {I O S : C} (u : O ⊗ (I ⊗ S) ⟶ S) :
    ∀ n : ℕ, tensorPow O n ⊗ (tensorPow I n ⊗ S) ⟶ S
  | 0 => (λ_ (𝟙_ C ⊗ S)).hom ≫ (λ_ S).hom
  | n + 1 => chainCond u (chainedUpdate u n)
@[simp] theorem chainedUpdate_zero {I O S : C} (u : O ⊗ (I ⊗ S) ⟶ S) :
    chainedUpdate u 0 = (λ_ (𝟙_ C ⊗ S)).hom ≫ (λ_ S).hom := rfl
@[simp] theorem chainedUpdate_succ {I O S : C} (u : O ⊗ (I ⊗ S) ⟶ S) (n : ℕ) :
    chainedUpdate u (n + 1) = chainCond u (chainedUpdate u n) := rfl
end BraidedDefs

/-- Underlying Mealy machine of a comb machine `K`, abbreviating `combToMealy.obj K`. -/
abbrev CombMachine.toMealy [MarkovCategory.{v} C] {I O : C} (K : CombMachine C I O) :
    MealyMachine C I O := combToMealy.obj K
/-- The `n`-step joint hidden-state run of a Mealy machine `K` from prior `distObj K.state`. -/
def seqJointRunMealy [MarkovCategory.{v} C] [RepresentableMarkovCategory C] {I O : C}
    (K : MealyMachine C I O) (n : ℕ) : tensorPow I n ⊗ distObj K.state ⟶ tensorPow O n ⊗ K.state :=
  (𝟙 (tensorPow I n) ⊗ₘ samp K.state) ≫ K.seqStep n
/-- Definitional formula for `seqJointRunMealy`. -/
theorem seqJointRunMealy_def [MarkovCategory.{v} C] [RepresentableMarkovCategory C] {I O : C}
    (K : MealyMachine C I O) (n : ℕ) :
    seqJointRunMealy K n = (𝟙 (tensorPow I n) ⊗ₘ samp K.state) ≫ K.seqStep n := rfl
/-- The `n`-step joint hidden-state run of a comb machine `K` from prior `distObj K.state`. -/
def seqJointRun [MarkovCategory.{v} C] [RepresentableMarkovCategory C] {I O : C}
    (K : CombMachine C I O) (n : ℕ) : tensorPow I n ⊗ distObj K.state ⟶ tensorPow O n ⊗ K.state :=
  (𝟙 (tensorPow I n) ⊗ₘ samp K.state) ≫ K.toMealy.seqStep n
/-- Definitional formula for `seqJointRun`. -/
theorem seqJointRun_def [MarkovCategory.{v} C] [RepresentableMarkovCategory C] {I O : C}
    (K : CombMachine C I O) (n : ℕ) :
    seqJointRun K n = (𝟙 (tensorPow I n) ⊗ₘ samp K.state) ≫ K.toMealy.seqStep n := rfl
/-- `seqJointRun K n` coincides with `seqJointRunMealy K.toMealy n`. -/
theorem seqJointRun_eq_seqJointRunMealy [MarkovCategory.{v} C] [RepresentableMarkovCategory C]
    {I O : C} (K : CombMachine C I O) (n : ℕ) :
    seqJointRun K n = seqJointRunMealy K.toMealy n := rfl
end Definitions

/-! ### 2. Naturality of `seqComp` and `MealyMachine.seqStep` -/

section Naturality
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

private lemma seqInSwap_naturality {I₁ I₁' I₂ I₂' S S' : C} (a : I₁ ⟶ I₁') (b : I₂ ⟶ I₂')
    (c : S ⟶ S') :
    ((a ⊗ₘ b) ⊗ₘ c) ≫ seqInSwap I₁' I₂' S' = seqInSwap I₁ I₂ S ≫ (b ⊗ₘ (a ⊗ₘ c)) := by
  dsimp only [seqInSwap]; rw [tensorHom_def (a ⊗ₘ b) c]; simp only [Category.assoc]
  slice_lhs 2 3 => rw [whisker_exchange]
  slice_lhs 1 2 => rw [← comp_whiskerRight, braiding_naturality, comp_whiskerRight]
  slice_lhs 3 4 => rw [associator_naturality_right]
  slice_lhs 2 3 => rw [tensorHom_def b a, comp_whiskerRight, Category.assoc,
    associator_naturality_middle, ← Category.assoc, associator_naturality_left, Category.assoc]
  simp only [tensorHom_def, whiskerLeft_comp, Category.assoc]
private lemma seqMidSwap_naturality {I₂ I₂' O₁ O₁' T T' : C} (b : I₂ ⟶ I₂') (d : O₁ ⟶ O₁')
    (e : T ⟶ T') :
    (b ⊗ₘ (d ⊗ₘ e)) ≫ seqMidSwap I₂' O₁' T' = seqMidSwap I₂ O₁ T ≫ (d ⊗ₘ (b ⊗ₘ e)) := by
  have h1 : (b ⊗ₘ (d ⊗ₘ e)) ≫ (α_ I₂' O₁' T').inv = (α_ I₂ O₁ T).inv ≫ ((b ⊗ₘ d) ⊗ₘ e) := by
    rw [tensorHom_def b (d ⊗ₘ e), tensorHom_def d e, whiskerLeft_comp, Category.assoc,
      Category.assoc, associator_inv_naturality_right]
    slice_lhs 2 3 => rw [associator_inv_naturality_middle]
    slice_lhs 1 2 => rw [associator_inv_naturality_left]
    simp [tensorHom_def, comp_whiskerRight, Category.assoc]
  have hdef : ∀ X Y Z : C, seqMidSwap X Y Z = (α_ X Y Z).inv ≫ seqInSwap X Y Z := fun _ _ _ ↦ rfl
  rw [hdef, ← Category.assoc, h1, Category.assoc, seqInSwap_naturality, hdef, Category.assoc]

/-- Two-stage sequential composition intertwines state-space morphisms. -/
theorem seqComp_comm {I₁ I₂ O₁ O₂ S S' T T' U U' : C}
    {f₁ : I₁ ⊗ S ⟶ O₁ ⊗ T} {g₁ : I₁ ⊗ S' ⟶ O₁ ⊗ T'} {f₂ : I₂ ⊗ T ⟶ O₂ ⊗ U} {g₂ : I₂ ⊗ T' ⟶ O₂ ⊗ U'}
    {hS : S ⟶ S'} {hT : T ⟶ T'} {hU : U ⟶ U'}
    (h₁ : f₁ ≫ (𝟙 O₁ ⊗ₘ hT) = (𝟙 I₁ ⊗ₘ hS) ≫ g₁) (h₂ : f₂ ≫ (𝟙 O₂ ⊗ₘ hU) = (𝟙 I₂ ⊗ₘ hT) ≫ g₂) :
    seqComp f₁ f₂ ≫ (𝟙 (O₁ ⊗ O₂) ⊗ₘ hU) = (𝟙 (I₁ ⊗ I₂) ⊗ₘ hS) ≫ seqComp g₁ g₂ := by
  dsimp only [seqComp]; simp only [Category.assoc]
  slice_lhs 5 6 => rw [id_tensorHom, ← associator_inv_naturality_right]
  slice_lhs 4 5 => rw [← whiskerLeft_comp, ← id_tensorHom O₂, h₂, id_tensorHom, whiskerLeft_comp]
  slice_lhs 3 4 => rw [show seqMidSwap I₂ O₁ T ≫ (O₁ ◁ (I₂ ◁ hT)) =
      (I₂ ◁ (O₁ ◁ hT)) ≫ seqMidSwap I₂ O₁ T' by
    simpa [id_tensorHom] using (seqMidSwap_naturality (𝟙 I₂) (𝟙 O₁) hT).symm]
  slice_lhs 2 3 => rw [← whiskerLeft_comp, ← id_tensorHom O₁, h₁, id_tensorHom, whiskerLeft_comp]
  slice_lhs 1 2 => rw [show seqInSwap I₁ I₂ S ≫ (I₂ ◁ (I₁ ◁ hS)) =
      ((I₁ ⊗ I₂) ◁ hS) ≫ seqInSwap I₁ I₂ S' by
    simpa [id_tensorHom] using (seqInSwap_naturality (𝟙 I₁) (𝟙 I₂) hS).symm]
  simp [id_tensorHom, Category.assoc]

/-- Any morphism `f : M ⟶ N` of Mealy machines commutes with the `n`-step runs `seqStep n`. -/
theorem MealyMachine.Hom.seqStep_comm {I O : C} {M N : MealyMachine C I O} (f : M ⟶ N) :
    ∀ n : ℕ, M.seqStep n ≫ (𝟙 (tensorPow O n) ⊗ₘ f.hom) =
      (𝟙 (tensorPow I n) ⊗ₘ f.hom) ≫ N.seqStep n
  | 0 => by simp
  | n + 1 => seqComp_comm f.comm (f.seqStep_comm n)
end Naturality

/-! ### 3. Two-stage conditional and conditional-determinism theorems -/

section TwoStage
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

private lemma comonObj_tensor_comul_eq (X Y : C) :
    @ComonObj.comul C _ _ (X ⊗ Y) (Comon.instComonObjTensorObj X Y) =
      @ComonObj.comul C _ _ (X ⊗ Y) (CopyDiscardCategory.comonObj (X ⊗ Y)) := by
  rw [Comon.tensorObj_comul, copy_tensor]
private lemma nested_comul_right_eq (X Y Z : C) :
    @ComonObj.comul C _ _ (X ⊗ (Y ⊗ Z)) (@Comon.instComonObjTensorObj C _ _ _ X (Y ⊗ Z)
      (CopyDiscardCategory.comonObj X) (CopyDiscardCategory.comonObj (Y ⊗ Z))) =
    @ComonObj.comul C _ _ (X ⊗ (Y ⊗ Z)) (@Comon.instComonObjTensorObj C _ _ _ X (Y ⊗ Z)
      (CopyDiscardCategory.comonObj X) (Comon.instComonObjTensorObj Y Z)) := by
  rw [Comon.tensorObj_comul, Comon.tensorObj_comul, comonObj_tensor_comul_eq]
private lemma nested_comul_left_eq (X Y Z : C) :
    @ComonObj.comul C _ _ ((X ⊗ Y) ⊗ Z) (@Comon.instComonObjTensorObj C _ _ _ (X ⊗ Y) Z
      (CopyDiscardCategory.comonObj (X ⊗ Y)) (CopyDiscardCategory.comonObj Z)) =
    @ComonObj.comul C _ _ ((X ⊗ Y) ⊗ Z) (@Comon.instComonObjTensorObj C _ _ _ (X ⊗ Y) Z
      (Comon.instComonObjTensorObj X Y) (CopyDiscardCategory.comonObj Z)) := by
  rw [Comon.tensorObj_comul, Comon.tensorObj_comul, comonObj_tensor_comul_eq]
private lemma copy_tensor_comm (X Y : C) : Δ[X ⊗ Y] ≫ (β_ (X ⊗ Y) (X ⊗ Y)).hom = Δ[X ⊗ Y] := by
  rw [Comon.tensorObj_comul, Category.assoc, SymmetricCategory.tensorμ_braid_swap, ← Category.assoc,
    tensorHom_comp_tensorHom, IsCommComonObj.comul_comm, IsCommComonObj.comul_comm]
private lemma deterministic_of_eq_copy {A B : C} (k : B ⟶ A) (h : k ≫ Δ[A] = Δ[B] ≫ (k ⊗ₘ k)) :
    Deterministic k := ⟨by simp, h⟩
private lemma deterministic_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Deterministic f] [Deterministic g] : Deterministic (f ≫ g) where
  hom_counit := by
    rw [Category.assoc, Deterministic.discard_natural g, Deterministic.discard_natural f]
  hom_comul := by rw [Category.assoc, Deterministic.copy_natural g, ← Category.assoc,
    Deterministic.copy_natural f, Category.assoc, tensorHom_comp_tensorHom]
private lemma deterministic_tensor_comul {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    [Deterministic f] [Deterministic g] :
    (f ⊗ₘ g) ≫ Δ[Y₁ ⊗ Y₂] = Δ[X₁ ⊗ X₂] ≫ ((f ⊗ₘ g) ⊗ₘ (f ⊗ₘ g)) := by
  rw [Comon.tensorObj_comul, Comon.tensorObj_comul, ← Category.assoc,
    show (f ⊗ₘ g) ≫ (Δ[Y₁] ⊗ₘ Δ[Y₂]) = (Δ[X₁] ⊗ₘ Δ[X₂]) ≫ ((f ⊗ₘ f) ⊗ₘ (g ⊗ₘ g)) by
      rw [tensorHom_comp_tensorHom, Deterministic.copy_natural f, Deterministic.copy_natural g,
        ← tensorHom_comp_tensorHom], Category.assoc, tensorμ_natural, Category.assoc]
private lemma copy_associator_hom (X Y Z : C) :
    (α_ X Y Z).hom ≫ Δ[X ⊗ (Y ⊗ Z)] = Δ[(X ⊗ Y) ⊗ Z] ≫ ((α_ X Y Z).hom ⊗ₘ (α_ X Y Z).hom) := by
  rw [Comon.tensorObj_comul, Comon.tensorObj_comul, Comon.tensorObj_comul, Comon.tensorObj_comul,
    show (Δ[X] ⊗ₘ ((Δ[Y] ⊗ₘ Δ[Z]) ≫ tensorμ Y Y Z Z)) =
        (Δ[X] ⊗ₘ (Δ[Y] ⊗ₘ Δ[Z])) ≫ ((X ⊗ X) ◁ tensorμ Y Y Z Z) by
      nth_rw 1 [← Category.comp_id Δ[X]]; rw [← id_tensorHom, ← tensorHom_comp_tensorHom],
    show (((Δ[X] ⊗ₘ Δ[Y]) ≫ tensorμ X X Y Y) ⊗ₘ Δ[Z]) =
        ((Δ[X] ⊗ₘ Δ[Y]) ⊗ₘ Δ[Z]) ≫ (tensorμ X X Y Y ▷ (Z ⊗ Z)) by
      nth_rw 1 [← Category.comp_id Δ[Z]]; rw [← tensorHom_id, ← tensorHom_comp_tensorHom],
    ← Category.assoc, ← Category.assoc, ← associator_naturality]
  simp only [Category.assoc]; congr 1; exact (tensor_associativity X X Y Y Z Z).symm
private lemma copy_associator_inv (X Y Z : C) :
    (α_ X Y Z).inv ≫ Δ[(X ⊗ Y) ⊗ Z] = Δ[X ⊗ (Y ⊗ Z)] ≫ ((α_ X Y Z).inv ⊗ₘ (α_ X Y Z).inv) := by
  have h := congr_arg (fun m ↦ (α_ X Y Z).inv ≫ m ≫ ((α_ X Y Z).inv ⊗ₘ (α_ X Y Z).inv))
    (copy_associator_hom X Y Z)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id,
    id_tensorHom_id, Category.comp_id] at h; exact h.symm
private lemma copy_braiding_hom (X Y : C) :
    (β_ X Y).hom ≫ Δ[Y ⊗ X] = Δ[X ⊗ Y] ≫ ((β_ X Y).hom ⊗ₘ (β_ X Y).hom) := by
  rw [Comon.tensorObj_comul, Comon.tensorObj_comul, ← Category.assoc, ← braiding_naturality,
    Category.assoc, Category.assoc]; congr 1
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding Y X, tensorHom_def]
private lemma deterministic_braiding_hom (X Y : C) : Deterministic (β_ X Y).hom :=
  deterministic_of_eq_copy _ (by
    rw [← comonObj_tensor_comul_eq, ← comonObj_tensor_comul_eq]; exact copy_braiding_hom X Y)
private lemma deterministic_associator_inv (X Y Z : C) : Deterministic (α_ X Y Z).inv :=
  deterministic_of_eq_copy _ (by
    rw [← comonObj_tensor_comul_eq, ← comonObj_tensor_comul_eq, nested_comul_left_eq,
      nested_comul_right_eq]; exact copy_associator_inv X Y Z)
private lemma deterministic_seqInSwap (I₁ I₂ S : C) : Deterministic (seqInSwap I₁ I₂ S) := by
  refine deterministic_of_eq_copy (seqInSwap I₁ I₂ S) ?_
  rw [← comonObj_tensor_comul_eq, ← comonObj_tensor_comul_eq, nested_comul_right_eq,
    nested_comul_left_eq]; dsimp only [seqInSwap]
  let _ : Deterministic (β_ I₁ I₂).hom := deterministic_braiding_hom I₁ I₂
  rw [Category.assoc, copy_associator_hom, ← Category.assoc ((β_ I₁ I₂).hom ▷ S), ← tensorHom_id,
    ← nested_comul_left_eq, deterministic_tensor_comul (β_ I₁ I₂).hom (𝟙 S),
    nested_comul_left_eq, Category.assoc, tensorHom_comp_tensorHom]
private lemma deterministic_seqMidSwap (I₂ O₁ T : C) : Deterministic (seqMidSwap I₂ O₁ T) := by
  let _ := deterministic_associator_inv I₂ O₁ T; let _ := deterministic_seqInSwap I₂ O₁ T
  exact deterministic_comp (α_ I₂ O₁ T).inv (seqInSwap I₂ O₁ T)
private lemma deterministic_leftUnitor_hom (X : C) : Deterministic (λ_ X).hom := by
  refine deterministic_of_eq_copy (λ_ X).hom ?_
  rw [← comonObj_tensor_comul_eq, Comon.tensorObj_comul, copy_unit]
  have h1 : ((λ_ (𝟙_ C)).inv ⊗ₘ Δ[X]) ≫ tensorμ (𝟙_ C) (𝟙_ C) X X ≫ ((λ_ X).hom ⊗ₘ (λ_ X).hom) =
      (𝟙_ C ◁ Δ[X]) ≫ (λ_ (X ⊗ X)).hom := by
    rw [show tensorμ (𝟙_ C) (𝟙_ C) X X ≫ ((λ_ X).hom ⊗ₘ (λ_ X).hom) =
        ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (X ⊗ X)) ≫ (λ_ (X ⊗ X)).hom by
      dsimp only [tensorμ]; rw [braiding_tensorUnit_left, tensorHom_def, tensorHom_id]; monoidal]
    slice_lhs 1 2 => rw [tensorHom_comp_tensorHom, Iso.inv_hom_id, Category.comp_id, id_tensorHom]
  rw [Category.assoc, h1, leftUnitor_naturality]

/-! #### 3a. Whiskering the first stage on the left by `I₂` -/

private def whiskerStage {A O₁ T : C} (I₂ : C) (f₁ : A ⟶ O₁ ⊗ T) : I₂ ⊗ A ⟶ O₁ ⊗ (I₂ ⊗ T) :=
  (I₂ ◁ f₁) ≫ seqMidSwap I₂ O₁ T
private def whiskerCond {A O₁ T : C} (I₂ : C) (c₁ : O₁ ⊗ A ⟶ T) : O₁ ⊗ (I₂ ⊗ A) ⟶ I₂ ⊗ T :=
  seqMidSwap O₁ I₂ A ≫ (I₂ ◁ c₁)
private lemma marginalFst_whiskerStage {A O₁ T : C} (I₂ : C) (f₁ : A ⟶ O₁ ⊗ T) :
    marginalFst (whiskerStage I₂ f₁) = (ε[I₂] ⊗ₘ marginalFst f₁) ≫ (λ_ O₁).hom := by
  rw [marginalFst_def, marginalFst_def]; dsimp only [whiskerStage, seqMidSwap]
  rw [id_tensorHom O₁, id_tensorHom O₁, discard_tensor I₂ T]
  simp only [tensorHom_def, whiskerLeft_comp, Category.assoc]
  have htail : (α_ O₁ I₂ T).hom ≫ (O₁ ◁ (ε[I₂] ▷ T)) ≫ (O₁ ◁ (𝟙_ C ◁ ε[T])) ≫
      (O₁ ◁ (λ_ (𝟙_ C)).hom) ≫ (ρ_ O₁).hom =
      ((O₁ ◁ ε[I₂]) ▷ T) ≫ ((O₁ ⊗ 𝟙_ C) ◁ ε[T]) ≫ (ρ_ (O₁ ⊗ 𝟙_ C)).hom ≫ (ρ_ O₁).hom := by
    slice_lhs 1 2 => rw [← associator_naturality_middle]
    slice_lhs 2 3 => rw [← associator_naturality_right]
    simp only [Category.assoc]; congr 2; monoidal
  slice_lhs 4 8 => rw [htail]
  slice_lhs 3 4 => rw [← comp_whiskerRight, ← braiding_naturality_left, comp_whiskerRight]
  slice_lhs 4 5 => rw [← whisker_exchange]
  slice_lhs 2 4 => rw [show (α_ I₂ O₁ T).inv ≫ ((ε[I₂] ▷ O₁) ▷ T) ≫ ((𝟙_ C ⊗ O₁) ◁ ε[T]) =
      (ε[I₂] ▷ (O₁ ⊗ T)) ≫ (𝟙_ C ◁ (O₁ ◁ ε[T])) ≫ (α_ (𝟙_ C) O₁ (𝟙_ C)).inv by
    slice_lhs 1 2 => rw [← associator_inv_naturality_left]
    slice_lhs 2 3 => rw [← associator_inv_naturality_right]]
  slice_lhs 1 2 => rw [whisker_exchange]
  simp only [Category.assoc]
  slice_lhs 2 3 => rw [← whiskerLeft_comp]
  have hunit : ((β_ (𝟙_ C) O₁).hom ▷ 𝟙_ C) ≫ (ρ_ (O₁ ⊗ 𝟙_ C)).hom ≫ (ρ_ O₁).hom =
      (α_ (𝟙_ C) O₁ (𝟙_ C)).hom ≫ (𝟙_ C ◁ (ρ_ O₁).hom) ≫ (λ_ O₁).hom := by
    rw [braiding_tensorUnit_left]; monoidal
  slice_lhs 4 6 => rw [hunit]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp]
private lemma condSource_whiskerStage {I₂ A O₁ : C} (p₁ : A ⟶ O₁) :
    condSource ((ε[I₂] ⊗ₘ p₁) ≫ (λ_ O₁).hom) ≫ (O₁ ◁ seqMidSwap O₁ I₂ A) =
      (I₂ ◁ condSource p₁) ≫ seqMidSwap I₂ O₁ (O₁ ⊗ A) := by
  rw [condSource_discard_tensor_eq_braiding_gasSource, gasSource_def, condSource_def]
  simp only [tensorHom_id, id_tensorHom, whiskerLeft_comp, Category.assoc]
  slice_lhs 1 2 => rw [← braiding_naturality_right]
  rw [whiskerLeft_comp I₂ Δ[A]]; simp only [Category.assoc]; congr 2
  dsimp only [seqMidSwap]; simp only [braiding_tensor_right_hom]
  calc
    _ = 𝟙 _ ⊗≫ (((β_ I₂ O₁).hom ▷ O₁) ▷ A) ⊗≫ (O₁ ◁ ((β_ I₂ O₁).hom ▷ A)) ⊗≫
        (O₁ ◁ (O₁ ◁ ((β_ I₂ A).hom ≫ (β_ A I₂).hom))) ⊗≫
        (O₁ ◁ ((β_ O₁ I₂).hom ▷ A)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (((β_ I₂ O₁).hom ▷ O₁) ▷ A) ⊗≫
        (O₁ ◁ (((β_ I₂ O₁).hom ≫ (β_ O₁ I₂).hom) ▷ A)) ⊗≫ 𝟙 _ := by
      rw [SymmetricCategory.symmetry, whiskerLeft_id, whiskerLeft_id]; monoidal
    _ = _ := by rw [SymmetricCategory.symmetry, id_whiskerRight, whiskerLeft_id]; monoidal
private lemma isConditional_whiskerStage {A O₁ T : C} (I₂ : C) {f₁ : A ⟶ O₁ ⊗ T}
    {c₁ : O₁ ⊗ A ⟶ T} (hc₁ : IsConditional f₁ c₁) :
    IsConditional (whiskerStage I₂ f₁) (whiskerCond I₂ c₁) := by
  rw [isConditional_iff, marginalFst_whiskerStage]; dsimp only [whiskerCond, whiskerStage]
  rw [whiskerLeft_comp, ← Category.assoc, condSource_whiskerStage, Category.assoc]
  have hnat := (seqMidSwap_naturality (𝟙 I₂) (𝟙 O₁) c₁).symm; simp only [id_tensorHom] at hnat
  rw [hnat, ← Category.assoc, ← whiskerLeft_comp, hc₁.comp_whiskerLeft]
private lemma isConditionalDeterministic_whiskerStage {A O₁ T : C} (I₂ : C) {f₁ : A ⟶ O₁ ⊗ T}
    {c₁ : O₁ ⊗ A ⟶ T} (hd₁ : IsConditionalDeterministic f₁ c₁) :
    IsConditionalDeterministic (whiskerStage I₂ f₁) (whiskerCond I₂ c₁) := by
  let _ : Deterministic (seqMidSwap O₁ I₂ A) := deterministic_seqMidSwap O₁ I₂ A
  rw [isConditionalDeterministic_iff, marginalFst_whiskerStage, ← comonObj_tensor_comul_eq I₂ T,
    nested_comul_right_eq O₁ I₂ A]
  have hL : whiskerCond I₂ c₁ ≫ Δ[I₂ ⊗ T] =
      seqMidSwap O₁ I₂ A ≫ (Δ[I₂] ⊗ₘ (c₁ ≫ Δ[T])) ≫ tensorμ I₂ I₂ T T := by
    dsimp only [whiskerCond]; rw [Category.assoc, Comon.tensorObj_comul, ← Category.assoc (I₂ ◁ c₁),
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have hR : Δ[O₁ ⊗ (I₂ ⊗ A)] ≫ (whiskerCond I₂ c₁ ⊗ₘ whiskerCond I₂ c₁) =
      seqMidSwap O₁ I₂ A ≫ (Δ[I₂] ⊗ₘ (Δ[O₁ ⊗ A] ≫ (c₁ ⊗ₘ c₁))) ≫ tensorμ I₂ I₂ T T := by
    dsimp only [whiskerCond]
    have hsw : Δ[O₁ ⊗ (I₂ ⊗ A)] ≫ (seqMidSwap O₁ I₂ A ⊗ₘ seqMidSwap O₁ I₂ A) =
        seqMidSwap O₁ I₂ A ≫ Δ[I₂ ⊗ (O₁ ⊗ A)] := by
      rw [← nested_comul_right_eq O₁ I₂ A, ← nested_comul_right_eq I₂ O₁ A,
        comonObj_tensor_comul_eq O₁ (I₂ ⊗ A), comonObj_tensor_comul_eq I₂ (O₁ ⊗ A)]
      exact (Deterministic.copy_natural (seqMidSwap O₁ I₂ A)).symm
    rw [← tensorHom_comp_tensorHom, ← Category.assoc, hsw, Category.assoc, Comon.tensorObj_comul,
      Category.assoc, ← id_tensorHom, ← tensorμ_natural, ← Category.assoc (Δ[I₂] ⊗ₘ _),
      tensorHom_comp_tensorHom, id_tensorHom_id, Category.comp_id]
  have hstep : ∀ m : O₁ ⊗ A ⟶ T ⊗ T,
      condSource ((ε[I₂] ⊗ₘ marginalFst f₁) ≫ (λ_ O₁).hom) ≫
          (O₁ ◁ (seqMidSwap O₁ I₂ A ≫ (Δ[I₂] ⊗ₘ m) ≫ tensorμ I₂ I₂ T T)) =
        (Δ[I₂] ⊗ₘ (condSource (marginalFst f₁) ≫ (O₁ ◁ m))) ≫
          seqMidSwap (I₂ ⊗ I₂) O₁ (T ⊗ T) ≫ (O₁ ◁ tensorμ I₂ I₂ T T) := fun m ↦ by
    rw [whiskerLeft_comp, whiskerLeft_comp, ← Category.assoc, condSource_whiskerStage,
      Category.assoc, ← Category.assoc (seqMidSwap I₂ O₁ (O₁ ⊗ A))]
    have hnat := (seqMidSwap_naturality Δ[I₂] (𝟙 O₁) m).symm; simp only [id_tensorHom] at hnat
    rw [hnat, ← Category.assoc, ← id_tensorHom, ← Category.assoc (𝟙 I₂ ⊗ₘ _),
      tensorHom_comp_tensorHom, Category.id_comp, Category.assoc]
  rw [hL, hR, hstep, hstep, (isConditionalDeterministic_iff f₁ c₁).mp hd₁]

/-! #### 3b. Chaining two conditioned stages (`cloneShuffle` and `pureChain`) -/

private def cloneShuffle (X Y A : C) : ((X ⊗ X) ⊗ Y) ⊗ A ⟶ X ⊗ (Y ⊗ (X ⊗ A)) :=
  ((α_ X X Y).hom ▷ A) ≫ ((X ◁ (β_ X Y).hom) ▷ A) ≫ (α_ X (Y ⊗ X) A).hom ≫ (X ◁ (α_ Y X A).hom)
private lemma cloneShuffle_naturality {X Y₁ Y₂ A : C} (g : Y₁ ⟶ Y₂) :
    (((X ⊗ X) ◁ g) ▷ A) ≫ cloneShuffle X Y₂ A = cloneShuffle X Y₁ A ≫ (X ◁ (g ▷ (X ⊗ A))) := by
  dsimp only [cloneShuffle]; simp only [Category.assoc]
  slice_lhs 1 2 => rw [← comp_whiskerRight, associator_naturality_right, comp_whiskerRight]
  slice_lhs 2 3 => rw [← comp_whiskerRight, ← whiskerLeft_comp, braiding_naturality_right,
    whiskerLeft_comp, comp_whiskerRight]
  slice_lhs 3 4 => rw [associator_naturality_middle]
  slice_lhs 4 5 => rw [← whiskerLeft_comp, associator_naturality_left, whiskerLeft_comp]
private lemma cloneShuffle_source_eq {A X : C} (p : A ⟶ X) :
    Δ[A] ≫ ((condSource p ≫ (Δ[X] ▷ (X ⊗ A))) ▷ A) ≫ cloneShuffle X (X ⊗ A) A =
      condSource p ≫ (X ◁ Δ[X ⊗ A]) := by
  let q := p ≫ Δ[X] ≫ (X ◁ Δ[X])
  have hX : Δ[X] ≫ (Δ[X] ▷ X) = (Δ[X] ≫ (X ◁ Δ[X]) ≫ (X ◁ (β_ X X).hom)) ≫ (α_ X X X).inv := by
    rw [comul_assoc_flip, ← whiskerLeft_comp, IsCommComonObj.comul_comm, Category.assoc]
  have h1 : condSource p ≫ (Δ[X] ▷ (X ⊗ A)) =
      Δ[A] ≫ ((q ≫ (X ◁ (β_ X X).hom)) ▷ A) ≫ ((α_ X X X).inv ▷ A) ≫ (α_ (X ⊗ X) X A).hom := by
    rw [condSource_eq]; simp only [Category.assoc]; congr 1
    rw [← associator_naturality_left, ← comp_whiskerRight_assoc,
      show (p ≫ Δ[X]) ≫ (Δ[X] ▷ X) = (q ≫ (X ◁ (β_ X X).hom)) ≫ (α_ X X X).inv by
        rw [Category.assoc, hX]; simp only [q, Category.assoc], comp_whiskerRight, Category.assoc]
  have hR : Δ[A] ≫ ((p ≫ Δ[X]) ▷ A) ≫ (α_ X X A).hom ≫
      (X ◁ ((Δ[X] ⊗ₘ Δ[A]) ≫ tensorμ X X A A)) =
      Δ[A] ≫ (q ▷ A) ≫ ((X ⊗ (X ⊗ X)) ◁ Δ[A]) ≫ (α_ X (X ⊗ X) (A ⊗ A)).hom ≫
        (X ◁ tensorμ X X A A) := by
    dsimp only [q]; rw [whiskerLeft_comp]
    slice_lhs 3 4 => rw [show (α_ X X A).hom ≫ (X ◁ (Δ[X] ⊗ₘ Δ[A])) =
        ((X ◁ Δ[X]) ▷ A) ≫ ((X ⊗ (X ⊗ X)) ◁ Δ[A]) ≫ (α_ X (X ⊗ X) (A ⊗ A)).hom by
      rw [tensorHom_def, whiskerLeft_comp, ← Category.assoc, ← associator_naturality_middle,
        Category.assoc, ← associator_naturality_right]]
    simp only [comp_whiskerRight, Category.assoc]
  rw [h1, condSource_eq, Comon.tensorObj_comul,
    Category.assoc Δ[A] (((p ≫ Δ[X]) ▷ A) ≫ (α_ X X A).hom),
    Category.assoc ((p ≫ Δ[X]) ▷ A) (α_ X X A).hom, hR]
  dsimp only [q]; generalize p ≫ Δ[X] ≫ (X ◁ Δ[X]) = q0
  rw [comp_whiskerRight Δ[A], comp_whiskerRight ((q0 ≫ (X ◁ (β_ X X).hom)) ▷ A),
    comp_whiskerRight ((α_ X X X).inv ▷ A)]; simp only [Category.assoc]
  slice_lhs 1 2 => rw [comul_assoc_flip]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [← associator_inv_naturality_left]
  rw [comp_whiskerRight q0 (X ◁ (β_ X X).hom) (A ⊗ A)]; simp only [Category.assoc]
  slice_lhs 2 3 => rw [whisker_exchange]
  simp only [Category.assoc]; congr 1; congr 1; congr 1; dsimp only [cloneShuffle, tensorμ]
  simp only [braiding_tensor_right_hom]
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ ((((β_ X X).hom ≫ (β_ X X).hom) ▷ A) ▷ A)) ⊗≫
        (X ◁ ((X ◁ (β_ X A).hom) ▷ A)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [SymmetricCategory.symmetry, id_whiskerRight, id_whiskerRight, whiskerLeft_id]; monoidal
private lemma isGASEq₂_comp_copy_tensor {B X₁ Y Z : C} {p₁ : B ⟶ X₁} (q : X₁ ⊗ B ⟶ Z)
    {m₁ m₂ : X₁ ⊗ B ⟶ Y} (hm : condSource p₁ ≫ (X₁ ◁ m₁) = condSource p₁ ≫ (X₁ ◁ m₂)) :
    condSource p₁ ≫ (X₁ ◁ (Δ[X₁ ⊗ B] ≫ (q ⊗ₘ m₁))) =
      condSource p₁ ≫ (X₁ ◁ (Δ[X₁ ⊗ B] ≫ (q ⊗ₘ m₂))) := by
  have hstep : ∀ m : X₁ ⊗ B ⟶ Y, condSource p₁ ≫ (X₁ ◁ (Δ[X₁ ⊗ B] ≫ (q ⊗ₘ m))) =
      Δ[B] ≫ (((condSource p₁ ≫ (X₁ ◁ m)) ≫ (Δ[X₁] ▷ Y)) ▷ B) ≫ cloneShuffle X₁ Y B ≫
        (X₁ ◁ ((β_ Y (X₁ ⊗ B)).hom ≫ (q ▷ Y))) := fun m ↦ by
    have hcomm : Δ[X₁ ⊗ B] ≫ (q ⊗ₘ m) =
        Δ[X₁ ⊗ B] ≫ (m ▷ (X₁ ⊗ B)) ≫ (β_ Y (X₁ ⊗ B)).hom ≫ (q ▷ Y) := by
      rw [tensorHom_def']; nth_rw 1 [← copy_tensor_comm X₁ B]; rw [Category.assoc]
      slice_lhs 2 3 => rw [← braiding_naturality_left]
      simp only [Category.assoc]
    rw [hcomm, whiskerLeft_comp, whiskerLeft_comp, ← Category.assoc, ← cloneShuffle_source_eq p₁]
    simp only [Category.assoc]
    slice_lhs 3 4 => rw [← cloneShuffle_naturality m]
    slice_lhs 2 3 => rw [← comp_whiskerRight, Category.assoc, ← whisker_exchange, ← Category.assoc]
    simp only [Category.assoc]
  rw [hstep m₁, hstep m₂, hm]
private lemma condSource_chained {B X₁ X₂ : C} (p₁ : B ⟶ X₁) (r : X₁ ⊗ B ⟶ X₂) :
    condSource (condSource p₁ ≫ (X₁ ◁ r)) ≫ ((X₁ ⊗ X₂) ◁ seqInSwap X₁ X₂ B) =
      condSource p₁ ≫ (X₁ ◁ condSource r) ≫ (α_ X₁ X₂ (X₂ ⊗ (X₁ ⊗ B))).inv := by
  have hR : condSource p₁ ≫ (X₁ ◁ condSource r) ≫ (α_ X₁ X₂ (X₂ ⊗ (X₁ ⊗ B))).inv =
      Δ[B] ≫ ((condSource p₁ ≫ (X₁ ◁ r) ≫ (Δ[X₁] ⊗ₘ Δ[X₂])) ▷ B) ≫ cloneShuffle X₁ (X₂ ⊗ X₂) B ≫
        (X₁ ◁ (α_ X₂ X₂ (X₁ ⊗ B)).hom) ≫ (α_ X₁ X₂ (X₂ ⊗ (X₁ ⊗ B))).inv := by
    rw [condSource_eq r, ← comonObj_tensor_comul_eq X₁ B, whiskerLeft_comp, whiskerLeft_comp]
    simp only [Category.assoc]
    slice_lhs 1 2 => rw [← cloneShuffle_source_eq p₁]
    simp only [Category.assoc]
    slice_lhs 3 4 => rw [← cloneShuffle_naturality (r ≫ Δ[X₂])]
    slice_lhs 2 3 => rw [← comp_whiskerRight, Category.assoc, ← tensorHom_def,
      show (Δ[X₁] ⊗ₘ (r ≫ Δ[X₂])) = (X₁ ◁ r) ≫ (Δ[X₁] ⊗ₘ Δ[X₂]) by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]]
    simp only [Category.assoc]
  rw [hR, condSource_eq (condSource p₁ ≫ (X₁ ◁ r)), ← comonObj_tensor_comul_eq X₁ X₂,
    Comon.tensorObj_comul,
    show ((condSource p₁ ≫ (X₁ ◁ r)) ≫ (Δ[X₁] ⊗ₘ Δ[X₂]) ≫ tensorμ X₁ X₁ X₂ X₂) ▷ B =
        ((condSource p₁ ≫ (X₁ ◁ r) ≫ (Δ[X₁] ⊗ₘ Δ[X₂])) ▷ B) ≫ (tensorμ X₁ X₁ X₂ X₂ ▷ B) by
      simp [← comp_whiskerRight, Category.assoc]]
  simp only [Category.assoc]; congr 2; dsimp only [cloneShuffle, tensorμ, seqInSwap]
  simp only [tensor_whiskerLeft, braiding_tensor_right_hom]; monoidal
private def pureChain {B X₁ W X₂ U : C} (g₁ : B ⟶ X₁ ⊗ W) (g₂ : W ⟶ X₂ ⊗ U) : B ⟶ (X₁ ⊗ X₂) ⊗ U :=
  g₁ ≫ (X₁ ◁ g₂) ≫ (α_ X₁ X₂ U).inv
private def pureChainCond {B X₁ W X₂ U : C} (d₁ : X₁ ⊗ B ⟶ W) (d₂ : X₂ ⊗ W ⟶ U) :
    (X₁ ⊗ X₂) ⊗ B ⟶ U := seqInSwap X₁ X₂ B ≫ (X₂ ◁ d₁) ≫ d₂
private lemma marginalFst_pureChain {B X₁ W X₂ U : C} (g₁ : B ⟶ X₁ ⊗ W) (g₂ : W ⟶ X₂ ⊗ U) :
    marginalFst (pureChain g₁ g₂) = g₁ ≫ (X₁ ◁ marginalFst g₂) := by
  rw [marginalFst_def, marginalFst_def]; dsimp only [pureChain]
  simp only [id_tensorHom, Category.assoc]; congr 1
  slice_lhs 2 3 => rw [← associator_inv_naturality_right]
  rw [Category.assoc, whiskerLeft_comp,
    show (α_ X₁ X₂ (𝟙_ C)).inv ≫ (ρ_ (X₁ ⊗ X₂)).hom = X₁ ◁ (ρ_ X₂).hom by monoidal,
    ← whiskerLeft_comp, ← whiskerLeft_comp]
private lemma condSource_pureChain_step {B X₁ W X₂ U : C} {g₁ : B ⟶ X₁ ⊗ W} {d₁ : X₁ ⊗ B ⟶ W}
    (hg₁ : IsConditional g₁ d₁) (hd₁ : IsConditionalDeterministic g₁ d₁) (g₂ : W ⟶ X₂ ⊗ U) :
    condSource (marginalFst (pureChain g₁ g₂)) ≫ ((X₁ ⊗ X₂) ◁ (seqInSwap X₁ X₂ B ≫ (X₂ ◁ d₁))) =
      condSource (marginalFst g₁) ≫ (X₁ ◁ (d₁ ≫ condSource (marginalFst g₂))) ≫
        (α_ X₁ X₂ (X₂ ⊗ W)).inv := by
  rw [marginalFst_pureChain]; nth_rw 1 [← hg₁.comp_whiskerLeft]
  rw [Category.assoc, ← whiskerLeft_comp, whiskerLeft_comp (X₁ ⊗ X₂) (seqInSwap X₁ X₂ B),
    ← Category.assoc, condSource_chained (marginalFst g₁) (d₁ ≫ marginalFst g₂)]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [← associator_inv_naturality_right]
  have hinner : condSource (d₁ ≫ marginalFst g₂) ≫ (X₂ ◁ (X₂ ◁ d₁)) =
      (Δ[X₁ ⊗ B] ≫ (d₁ ⊗ₘ d₁)) ≫ ((marginalFst g₂ ≫ Δ[X₂]) ▷ W) ≫ (α_ X₂ X₂ W).hom := by
    rw [condSource_eq, ← comonObj_tensor_comul_eq X₁ B, Category.assoc, Category.assoc,
      ← associator_naturality_right, Category.assoc,
      ← Category.assoc ((d₁ ≫ marginalFst g₂ ≫ Δ[X₂]) ▷ (X₁ ⊗ B)) ((X₂ ⊗ X₂) ◁ d₁),
      ← tensorHom_def, ← Category.assoc (Δ[X₁ ⊗ B]),
      show Δ[X₁ ⊗ B] ≫ ((d₁ ≫ marginalFst g₂ ≫ Δ[X₂]) ⊗ₘ d₁) =
          (Δ[X₁ ⊗ B] ≫ (d₁ ⊗ₘ d₁)) ≫ ((marginalFst g₂ ≫ Δ[X₂]) ▷ W) by
        rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id],
      Category.assoc, Category.assoc]
  rw [← whiskerLeft_comp_assoc, hinner, condSource_eq (marginalFst g₂), ← Category.assoc d₁,
    whiskerLeft_comp X₁ (Δ[X₁ ⊗ B] ≫ (d₁ ⊗ₘ d₁)), whiskerLeft_comp X₁ (d₁ ≫ Δ[W])]
  simp only [Category.assoc]
  slice_lhs 1 2 => rw [← (isConditionalDeterministic_iff g₁ d₁).mp hd₁]
  simp only [Category.assoc]
private lemma isConditional_pureChain {B X₁ W X₂ U : C} {g₁ : B ⟶ X₁ ⊗ W} {d₁ : X₁ ⊗ B ⟶ W}
    {g₂ : W ⟶ X₂ ⊗ U} {d₂ : X₂ ⊗ W ⟶ U} (hg₁ : IsConditional g₁ d₁)
    (hd₁ : IsConditionalDeterministic g₁ d₁) (hg₂ : IsConditional g₂ d₂) :
    IsConditional (pureChain g₁ g₂) (pureChainCond d₁ d₂) := by
  rw [isConditional_iff]; dsimp only [pureChainCond]
  rw [← Category.assoc (seqInSwap X₁ X₂ B), whiskerLeft_comp (X₁ ⊗ X₂) _ d₂, ← Category.assoc,
    condSource_pureChain_step hg₁ hd₁ g₂]; dsimp only [pureChain]; simp only [Category.assoc]
  slice_lhs 3 4 => rw [← associator_inv_naturality_right]
  rw [← whiskerLeft_comp_assoc, Category.assoc, hg₂.comp_whiskerLeft, whiskerLeft_comp]
  simp only [Category.assoc, hg₁.comp_whiskerLeft_assoc]
private lemma isConditionalDeterministic_pureChain {B X₁ W X₂ U : C} {g₁ : B ⟶ X₁ ⊗ W}
    {d₁ : X₁ ⊗ B ⟶ W} {g₂ : W ⟶ X₂ ⊗ U} {d₂ : X₂ ⊗ W ⟶ U} (hg₁ : IsConditional g₁ d₁)
    (hd₁ : IsConditionalDeterministic g₁ d₁) (hd₂ : IsConditionalDeterministic g₂ d₂) :
    IsConditionalDeterministic (pureChain g₁ g₂) (pureChainCond d₁ d₂) := by
  let _ : Deterministic (seqInSwap X₁ X₂ B) := deterministic_seqInSwap X₁ X₂ B
  rw [isConditionalDeterministic_iff, nested_comul_left_eq X₁ X₂ B]; dsimp only [pureChainCond]
  rw [← Category.assoc (seqInSwap X₁ X₂ B)]
  let k : (X₁ ⊗ X₂) ⊗ B ⟶ X₂ ⊗ W := seqInSwap X₁ X₂ B ≫ (X₂ ◁ d₁)
  change condSource (marginalFst (pureChain g₁ g₂)) ≫ ((X₁ ⊗ X₂) ◁ ((k ≫ d₂) ≫ Δ[U])) =
    condSource (marginalFst (pureChain g₁ g₂)) ≫
      ((X₁ ⊗ X₂) ◁ (Δ[(X₁ ⊗ X₂) ⊗ B] ≫ ((k ≫ d₂) ⊗ₘ (k ≫ d₂))))
  have h1 : condSource (marginalFst (pureChain g₁ g₂)) ≫ ((X₁ ⊗ X₂) ◁ ((k ≫ d₂) ≫ Δ[U])) =
      condSource (marginalFst (pureChain g₁ g₂)) ≫ ((X₁ ⊗ X₂) ◁ (k ≫ Δ[X₂ ⊗ W] ≫ (d₂ ⊗ₘ d₂))) := by
    have hstep : ∀ m : X₂ ⊗ W ⟶ U ⊗ U,
        condSource (marginalFst (pureChain g₁ g₂)) ≫ ((X₁ ⊗ X₂) ◁ (k ≫ m)) =
          condSource (marginalFst g₁) ≫ (X₁ ◁ (d₁ ≫ (condSource (marginalFst g₂) ≫ (X₂ ◁ m)))) ≫
            (α_ X₁ X₂ (U ⊗ U)).inv := fun m ↦ by
      rw [whiskerLeft_comp, ← Category.assoc, condSource_pureChain_step hg₁ hd₁ g₂]
      simp only [Category.assoc]
      slice_lhs 3 4 => rw [← associator_inv_naturality_right]
      rw [← whiskerLeft_comp_assoc, Category.assoc]
    rw [Category.assoc k d₂ Δ[U], hstep (d₂ ≫ Δ[U]), hstep (Δ[X₂ ⊗ W] ≫ (d₂ ⊗ₘ d₂)),
      (isConditionalDeterministic_iff g₂ d₂).mp hd₂]
  have hk : condSource (marginalFst (pureChain g₁ g₂)) ≫ ((X₁ ⊗ X₂) ◁ (k ≫ Δ[X₂ ⊗ W])) =
      condSource (marginalFst (pureChain g₁ g₂)) ≫ ((X₁ ⊗ X₂) ◁ (Δ[(X₁ ⊗ X₂) ⊗ B] ≫ (k ⊗ₘ k))) := by
    have hkL : k ≫ Δ[X₂ ⊗ W] =
        seqInSwap X₁ X₂ B ≫ (Δ[X₂] ⊗ₘ (d₁ ≫ Δ[W])) ≫ tensorμ X₂ X₂ W W := by
      dsimp only [k]; rw [Category.assoc, Comon.tensorObj_comul, ← Category.assoc (X₂ ◁ d₁),
        ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    have hkR : Δ[(X₁ ⊗ X₂) ⊗ B] ≫ (k ⊗ₘ k) =
        seqInSwap X₁ X₂ B ≫ (Δ[X₂] ⊗ₘ (Δ[X₁ ⊗ B] ≫ (d₁ ⊗ₘ d₁))) ≫ tensorμ X₂ X₂ W W := by
      dsimp only [k]
      have hsw : Δ[(X₁ ⊗ X₂) ⊗ B] ≫ (seqInSwap X₁ X₂ B ⊗ₘ seqInSwap X₁ X₂ B) =
          seqInSwap X₁ X₂ B ≫ Δ[X₂ ⊗ (X₁ ⊗ B)] := by
        rw [← nested_comul_left_eq X₁ X₂ B, ← nested_comul_right_eq X₂ X₁ B,
          comonObj_tensor_comul_eq (X₁ ⊗ X₂) B, comonObj_tensor_comul_eq X₂ (X₁ ⊗ B)]
        exact (Deterministic.copy_natural (seqInSwap X₁ X₂ B)).symm
      rw [← tensorHom_comp_tensorHom, ← Category.assoc, hsw, Category.assoc, Comon.tensorObj_comul,
        Category.assoc, ← id_tensorHom, ← tensorμ_natural, ← Category.assoc (Δ[X₂] ⊗ₘ Δ[X₁ ⊗ B]),
        tensorHom_comp_tensorHom, id_tensorHom_id, Category.comp_id]
    have hmid : ∀ m : X₁ ⊗ B ⟶ W ⊗ W,
        condSource (marginalFst (pureChain g₁ g₂)) ≫
            ((X₁ ⊗ X₂) ◁ (seqInSwap X₁ X₂ B ≫ (Δ[X₂] ⊗ₘ m) ≫ tensorμ X₂ X₂ W W)) =
          (condSource (marginalFst g₁) ≫
            (X₁ ◁ (Δ[X₁ ⊗ B] ≫ ((d₁ ≫ marginalFst g₂ ≫ Δ[X₂] ≫ (X₂ ◁ Δ[X₂])) ⊗ₘ m)))) ≫
            (X₁ ◁ (α_ X₂ (X₂ ⊗ X₂) (W ⊗ W)).hom) ≫ (X₁ ◁ (X₂ ◁ tensorμ X₂ X₂ W W)) ≫
            (α_ X₁ X₂ ((X₂ ⊗ W) ⊗ (X₂ ⊗ W))).inv := fun m ↦ by
      rw [marginalFst_pureChain]; nth_rw 1 [← hg₁.comp_whiskerLeft]
      rw [Category.assoc, ← whiskerLeft_comp, whiskerLeft_comp (X₁ ⊗ X₂) (seqInSwap X₁ X₂ B),
        ← Category.assoc, condSource_chained (marginalFst g₁) (d₁ ≫ marginalFst g₂)]
      simp only [Category.assoc]
      slice_lhs 3 4 => rw [← associator_inv_naturality_right]
      have hc : condSource (d₁ ≫ marginalFst g₂) ≫ (X₂ ◁ (Δ[X₂] ⊗ₘ m)) =
          Δ[X₁ ⊗ B] ≫ ((d₁ ≫ marginalFst g₂ ≫ Δ[X₂] ≫ (X₂ ◁ Δ[X₂])) ⊗ₘ m) ≫
            (α_ X₂ (X₂ ⊗ X₂) (W ⊗ W)).hom := by
        rw [condSource_eq, ← comonObj_tensor_comul_eq X₁ B, Category.assoc, Category.assoc]
        congr 1; rw [tensorHom_def Δ[X₂] m, whiskerLeft_comp, ← associator_naturality_middle_assoc,
          ← comp_whiskerRight_assoc, ← associator_naturality_right, ← Category.assoc,
          ← tensorHom_def]; simp [Category.assoc]
      rw [← whiskerLeft_comp_assoc, whiskerLeft_comp X₂ (Δ[X₂] ⊗ₘ m),
        ← Category.assoc (condSource (d₁ ≫ marginalFst g₂)) (X₂ ◁ (Δ[X₂] ⊗ₘ m)), hc]
      simp [whiskerLeft_comp, Category.assoc]
    rw [hkL, hkR, hmid, hmid,
      isGASEq₂_comp_copy_tensor _ ((isConditionalDeterministic_iff g₁ d₁).mp hd₁)]
  refine h1.trans ?_
  rw [← Category.assoc k, whiskerLeft_comp _ (k ≫ Δ[X₂ ⊗ W]), ← Category.assoc, hk,
    Category.assoc, ← whiskerLeft_comp, Category.assoc, tensorHom_comp_tensorHom]

/-! #### 3c. Assembling `IsConditional.seqComp` and `IsConditionalDeterministic.seqComp` -/

private lemma chainCond_eq_seqInSwap_comp {I₁ I₂ O₁ O₂ S T U : C}
    (c₁ : O₁ ⊗ (I₁ ⊗ S) ⟶ T) (c₂ : O₂ ⊗ (I₂ ⊗ T) ⟶ U) :
    (𝟙 (O₁ ⊗ O₂) ⊗ₘ seqInSwap I₁ I₂ S) ≫ pureChainCond (whiskerCond I₂ c₁) c₂ =
      chainCond c₁ c₂ := by
  dsimp only [pureChainCond, whiskerCond, chainCond, seqInSwap, seqMidSwap, tensorμ]
  simp only [id_tensorHom, whiskerLeft_comp, Category.assoc]
  slice_rhs 4 9 => rw [show (O₂ ◁ (α_ I₂ O₁ (I₁ ⊗ S)).hom) ≫ (α_ O₂ I₂ (O₁ ⊗ (I₁ ⊗ S))).inv ≫
      (α_ O₂ I₂ (O₁ ⊗ (I₁ ⊗ S))).hom = O₂ ◁ (α_ I₂ O₁ (I₁ ⊗ S)).hom by simp]
  simp only [Category.assoc]
private lemma seqComp_eq_seqInSwap_comp {I₁ I₂ O₁ O₂ S T U : C}
    (f₁ : I₁ ⊗ S ⟶ O₁ ⊗ T) (f₂ : I₂ ⊗ T ⟶ O₂ ⊗ U) :
    seqInSwap I₁ I₂ S ≫ pureChain (whiskerStage I₂ f₁) f₂ = seqComp f₁ f₂ := by
  simp [pureChain, whiskerStage, seqComp, Category.assoc]

/-- Two-stage sequential conditional theorem: if `(f₁, c₁)` is conditionally deterministic and
`c₂` is a conditional of `f₂`, then `chainCond c₁ c₂` is a conditional of `seqComp f₁ f₂`. -/
theorem IsConditional.seqComp {I₁ I₂ O₁ O₂ S T U : C} {f₁ : I₁ ⊗ S ⟶ O₁ ⊗ T}
    {c₁ : O₁ ⊗ (I₁ ⊗ S) ⟶ T} {f₂ : I₂ ⊗ T ⟶ O₂ ⊗ U} {c₂ : O₂ ⊗ (I₂ ⊗ T) ⟶ U}
    (hc₁ : IsConditional f₁ c₁) (hd₁ : IsConditionalDeterministic f₁ c₁)
    (hc₂ : IsConditional f₂ c₂) : IsConditional (seqComp f₁ f₂) (chainCond c₁ c₂) := by
  let _ : Deterministic (seqInSwap I₁ I₂ S) := deterministic_seqInSwap I₁ I₂ S
  rw [← seqComp_eq_seqInSwap_comp, ← chainCond_eq_seqInSwap_comp]
  exact (isConditional_pureChain (isConditional_whiskerStage I₂ hc₁)
    (isConditionalDeterministic_whiskerStage I₂ hd₁) hc₂).deterministic_comp (seqInSwap I₁ I₂ S)

/-- Two-stage sequential conditional-determinism theorem for `seqComp` and `chainCond`. -/
theorem IsConditionalDeterministic.seqComp {I₁ I₂ O₁ O₂ S T U : C} {f₁ : I₁ ⊗ S ⟶ O₁ ⊗ T}
    {c₁ : O₁ ⊗ (I₁ ⊗ S) ⟶ T} {f₂ : I₂ ⊗ T ⟶ O₂ ⊗ U} {c₂ : O₂ ⊗ (I₂ ⊗ T) ⟶ U}
    (hc₁ : IsConditional f₁ c₁) (hd₁ : IsConditionalDeterministic f₁ c₁)
    (hc₂ : IsConditional f₂ c₂) (hd₂ : IsConditionalDeterministic f₂ c₂) :
    IsConditionalDeterministic (arxiv_2305_02826.seqComp f₁ f₂) (chainCond c₁ c₂) := by
  let _ : Deterministic (seqInSwap I₁ I₂ S) := deterministic_seqInSwap I₁ I₂ S
  have hcond := IsConditional.seqComp hc₁ hd₁ hc₂
  have hdet : IsDeterministicGiven (arxiv_2305_02826.seqComp f₁ f₂) := by
    rw [← seqComp_eq_seqInSwap_comp]
    exact IsDeterministicGiven.deterministic_comp ⟨pureChainCond (whiskerCond I₂ c₁) c₂,
      isConditional_pureChain (isConditional_whiskerStage I₂ hc₁)
        (isConditionalDeterministic_whiskerStage I₂ hd₁) hc₂,
      isConditionalDeterministic_pureChain (isConditional_whiskerStage I₂ hc₁)
        (isConditionalDeterministic_whiskerStage I₂ hd₁) hd₂⟩ (seqInSwap I₁ I₂ S)
  exact (isDeterministicGiven_iff_of_isConditional hcond).mp hdet
end TwoStage

/-! ### 4. General unifilar chained-conditional theorem -/

section UnifilarSequences
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

private lemma isConditional_and_det_seqStep {I O : C} (M : UnifilarMealy C I O)
    {u : O ⊗ (I ⊗ M.state) ⟶ M.state} (hu : IsConditional M.step u) :
    ∀ n : ℕ, IsConditional (M.toMealy.seqStep n) (chainedUpdate u n) ∧
      IsConditionalDeterministic (M.toMealy.seqStep n) (chainedUpdate u n)
  | 0 => by
      have hc0 : IsConditional (M.toMealy.seqStep 0) (chainedUpdate u 0) :=
        (isConditional_tensorUnit_left_iff _ _).mpr (by simp)
      have hd0 : IsDeterministicGiven (M.toMealy.seqStep 0) := by
        dsimp only [MealyMachine.seqStep_zero, tensorPow_zero]; rw [isDeterministicGiven_unit_iff,
          Category.id_comp]; exact deterministic_leftUnitor_hom M.state
      exact ⟨hc0, (isDeterministicGiven_iff_of_isConditional hc0).mp hd0⟩
  | n + 1 => by
      have hd := (isDeterministicGiven_iff_of_isConditional hu).mp M.isDeterministicGiven
      obtain ⟨ihc, ihd⟩ := isConditional_and_det_seqStep M hu n
      exact ⟨IsConditional.seqComp hu hd ihc, IsConditionalDeterministic.seqComp hu hd ihc ihd⟩

/-- For any unifilar Mealy machine `M` and conditional `u` of `M.step`, `chainedUpdate u n` is a
conditional of `M.toMealy.seqStep n`. -/
theorem UnifilarMealy.isConditional_seqStep {I O : C} (M : UnifilarMealy C I O)
    {u : O ⊗ (I ⊗ M.state) ⟶ M.state} (hu : IsConditional M.step u) (n : ℕ) :
    IsConditional (M.toMealy.seqStep n) (chainedUpdate u n) :=
  (isConditional_and_det_seqStep M hu n).1

/-- For any unifilar Mealy machine `M` and conditional `u` of `M.step`, `chainedUpdate u n` is
conditionally deterministic for `M.toMealy.seqStep n`. -/
theorem UnifilarMealy.isConditionalDeterministic_seqStep {I O : C} (M : UnifilarMealy C I O)
    {u : O ⊗ (I ⊗ M.state) ⟶ M.state} (hu : IsConditional M.step u) (n : ℕ) :
    IsConditionalDeterministic (M.toMealy.seqStep n) (chainedUpdate u n) :=
  (isConditional_and_det_seqStep M hu n).2

/-- The `n`-step run `M.toMealy.seqStep n` of a unifilar Mealy machine is deterministic given
`tensorPow O n`. -/
theorem UnifilarMealy.isDeterministicGiven_seqStep {I O : C} (M : UnifilarMealy C I O) (n : ℕ) :
    IsDeterministicGiven (M.toMealy.seqStep n) := by
  obtain ⟨u, hu, _⟩ := M.isDeterministicGiven
  exact ⟨chainedUpdate u n, M.isConditional_seqStep hu n,
    M.isConditionalDeterministic_seqStep hu n⟩

/-- For any unifilar comb machine `M` and update map `u` of `M.toComb`, `chainedUpdate u n` is a
conditional of `M.toComb.toMealy.seqStep n`. -/
theorem UnifilarComb.isConditional_seqStep {I O : C} (M : UnifilarComb C I O)
    {u : O ⊗ (I ⊗ M.state) ⟶ M.state} (hu : M.toComb.IsUpdateMap u) (n : ℕ) :
    IsConditional (M.toComb.toMealy.seqStep n) (chainedUpdate u n) :=
  (unifilarCombToMealy.obj M).isConditional_seqStep hu n

/-- For any unifilar comb machine `M` and update map `u` of `M.toComb`, `chainedUpdate u n` is
conditionally deterministic for `M.toComb.toMealy.seqStep n`. -/
theorem UnifilarComb.isConditionalDeterministic_seqStep {I O : C} (M : UnifilarComb C I O)
    {u : O ⊗ (I ⊗ M.state) ⟶ M.state} (hu : M.toComb.IsUpdateMap u) (n : ℕ) :
    IsConditionalDeterministic (M.toComb.toMealy.seqStep n) (chainedUpdate u n) :=
  (unifilarCombToMealy.obj M).isConditionalDeterministic_seqStep hu n

/-- The `n`-step run `M.toComb.toMealy.seqStep n` of a unifilar comb machine is deterministic given
`tensorPow O n`. -/
theorem UnifilarComb.isDeterministicGiven_seqStep {I O : C} (M : UnifilarComb C I O) (n : ℕ) :
    IsDeterministicGiven (M.toComb.toMealy.seqStep n) :=
  (unifilarCombToMealy.obj M).isDeterministicGiven_seqStep n
end UnifilarSequences

/-! ### 5. Bayesian filtering on finite sequences -/

section SequenceFiltering
variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]
  [StronglyRepresentableMarkovCategory C]

/-- Sampling the final belief state of `(bayesianFilterMealy.obj K).toMealy.seqStep n` recovers
`seqJointRunMealy K n`. -/
@[reassoc]
theorem bayesianFilterMealy_seqStep_comp_samp {I O : C} (K : MealyMachine C I O) (n : ℕ) :
    (bayesianFilterMealy.obj K).toMealy.seqStep n ≫ (𝟙 (tensorPow O n) ⊗ₘ samp K.state) =
      seqJointRunMealy K n := by
  have h := MealyMachine.Hom.seqStep_comm (forgetUnifilarMealyAdj.counit.app K) n
  rwa [forgetUnifilarMealyAdj_counit_app_hom] at h
/-- Sampling the final belief state of `(bayesianFilterComb.obj K).toComb.toMealy.seqStep n`
recovers `seqJointRun K n`. -/
@[reassoc]
theorem bayesianFilterComb_seqStep_comp_samp {I O : C} (K : CombMachine C I O) (n : ℕ) :
    (bayesianFilterComb.obj K).toComb.toMealy.seqStep n ≫ (𝟙 (tensorPow O n) ⊗ₘ samp K.state) =
      seqJointRun K n := bayesianFilterMealy_seqStep_comp_samp K.toMealy n

/-- The `n`-step run of `bayesianFilterMealy.obj K` equals `condDist (seqJointRunMealy K n)`. -/
theorem bayesianFilterMealy_seqStep_eq_condDist {I O : C} (K : MealyMachine C I O) (n : ℕ) :
    (bayesianFilterMealy.obj K).toMealy.seqStep n = condDist (seqJointRunMealy K n) :=
  condDist_unique _ ((bayesianFilterMealy.obj K).isDeterministicGiven_seqStep n)
    (bayesianFilterMealy_seqStep_comp_samp K n)
/-- The `n`-step run of `bayesianFilterComb.obj K` equals `condDist (seqJointRun K n)`. -/
theorem bayesianFilterComb_seqStep_eq_condDist {I O : C} (K : CombMachine C I O) (n : ℕ) :
    (bayesianFilterComb.obj K).toComb.toMealy.seqStep n = condDist (seqJointRun K n) :=
  bayesianFilterMealy_seqStep_eq_condDist K.toMealy n

/-- Output-sequence marginal of `(bayesianFilterMealy.obj K).toMealy.seqStep n`. -/
@[simp] theorem marginalFst_bayesianFilterMealy_seqStep {I O : C} (K : MealyMachine C I O) (n : ℕ) :
    marginalFst ((bayesianFilterMealy.obj K).toMealy.seqStep n) =
      marginalFst (seqJointRunMealy K n) := by
  rw [bayesianFilterMealy_seqStep_eq_condDist, marginalFst_condDist]
/-- Output-sequence marginal of `(bayesianFilterComb.obj K).toComb.toMealy.seqStep n`. -/
@[simp] theorem marginalFst_bayesianFilterComb_seqStep {I O : C} (K : CombMachine C I O) (n : ℕ) :
    marginalFst ((bayesianFilterComb.obj K).toComb.toMealy.seqStep n) =
      marginalFst (seqJointRun K n) := marginalFst_bayesianFilterMealy_seqStep K.toMealy n

/-- Mealy sequence-filtering conditional theorem: `chainedUpdate u n ≫ samp K.state` is a
conditional of `seqJointRunMealy K n`. -/
theorem isConditional_seqJointRunMealy_chainedUpdate_samp {I O : C} (K : MealyMachine C I O)
    {u : O ⊗ (I ⊗ distObj K.state) ⟶ distObj K.state}
    (hu : IsConditional (bayesianFilterMealy.obj K).step u) (n : ℕ) :
    IsConditional (seqJointRunMealy K n) (chainedUpdate u n ≫ samp K.state) := by
  rw [← bayesianFilterMealy_seqStep_comp_samp]
  exact ((bayesianFilterMealy.obj K).isConditional_seqStep hu n).comp_id_tensor (samp K.state)
/-- Comb sequence-filtering conditional theorem: `chainedUpdate u n ≫ samp K.state` is a
conditional of `seqJointRun K n`. -/
theorem isConditional_seqJointRun_chainedUpdate_samp {I O : C} (K : CombMachine C I O)
    {u : O ⊗ (I ⊗ distObj K.state) ⟶ distObj K.state}
    (hu : (bayesianFilterComb.obj K).toComb.IsUpdateMap u) (n : ℕ) :
    IsConditional (seqJointRun K n) (chainedUpdate u n ≫ samp K.state) :=
  isConditional_seqJointRunMealy_chainedUpdate_samp K.toMealy hu n

/-- `detLift (chainedUpdate u n ≫ samp K.state)` is a deterministic conditional of
`(bayesianFilterMealy.obj K).toMealy.seqStep n`. -/
theorem isConditional_bayesianFilterMealy_seqStep_detLift {I O : C} (K : MealyMachine C I O)
    {u : O ⊗ (I ⊗ distObj K.state) ⟶ distObj K.state}
    (hu : IsConditional (bayesianFilterMealy.obj K).step u) (n : ℕ) :
    IsConditional ((bayesianFilterMealy.obj K).toMealy.seqStep n)
      (detLift (chainedUpdate u n ≫ samp K.state)) := by
  let c := chainedUpdate u n ≫ samp K.state
  let g := condSource (marginalFst (seqJointRunMealy K n)) ≫ (𝟙 (tensorPow O n) ⊗ₘ detLift c)
  have hg_cond : IsConditional g (detLift c) := isConditional_of_condSource_comp rfl
  have hg_eq : g = (bayesianFilterMealy.obj K).toMealy.seqStep n := by
    refine eq_of_isDeterministicGiven_comp_samp hg_cond.isDeterministicGiven_of_deterministic
      ((bayesianFilterMealy.obj K).isDeterministicGiven_seqStep n) ?_
    dsimp only [g]; rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, detLift_samp,
      (isConditional_seqJointRunMealy_chainedUpdate_samp K hu n).eq,
      bayesianFilterMealy_seqStep_comp_samp]
  rwa [← hg_eq]

/-- Mealy sequence-filtering posterior uniqueness: `detLift (chainedUpdate u n ≫ samp K.state)` is
`(marginalFst (seqJointRunMealy K n))`-g.a.s. equal to `chainedUpdate u n`. -/
theorem isGASEq₂_detLift_chainedUpdate_samp_mealy {I O : C} (K : MealyMachine C I O)
    {u : O ⊗ (I ⊗ distObj K.state) ⟶ distObj K.state}
    (hu : IsConditional (bayesianFilterMealy.obj K).step u) (n : ℕ) :
    IsGASEq₂ (marginalFst (seqJointRunMealy K n))
      (detLift (chainedUpdate u n ≫ samp K.state)) (chainedUpdate u n) := by
  rw [← marginalFst_bayesianFilterMealy_seqStep]
  exact (isConditional_bayesianFilterMealy_seqStep_detLift K hu n).isGASEq₂
    ((bayesianFilterMealy.obj K).isConditional_seqStep hu n)
/-- Comb sequence-filtering posterior uniqueness: `detLift (chainedUpdate u n ≫ samp K.state)` is
`(marginalFst (seqJointRun K n))`-g.a.s. equal to `chainedUpdate u n`. -/
theorem isGASEq₂_detLift_chainedUpdate_samp {I O : C} (K : CombMachine C I O)
    {u : O ⊗ (I ⊗ distObj K.state) ⟶ distObj K.state}
    (hu : (bayesianFilterComb.obj K).toComb.IsUpdateMap u) (n : ℕ) :
    IsGASEq₂ (marginalFst (seqJointRun K n))
      (detLift (chainedUpdate u n ≫ samp K.state)) (chainedUpdate u n) :=
  isGASEq₂_detLift_chainedUpdate_samp_mealy K.toMealy hu n
end SequenceFiltering

end Papers.arxiv_2305_02826
