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

public import Papers.arxiv_2305_02826.Machines

/-!
# Moore Machines, Cartesian Coincidence, and Stochastic Separating Witnesses

Formalization of the Cartesian coincidence of Mealy, unifilar Mealy, comb, unifilar comb, and
deterministic Moore machines (Section 2 of Nathaniel Virgo, *Unifilar Machines and the Adjoint
Structure of Bayesian Filtering*, `arXiv:2305.02826v2`), together with non-degenerate separating
witnesses in `Stoch.{0}` and empty-input sharpness counterexamples in `Type 0`, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2305_02826.MooreMachine`, `MooreMachine.Hom`, `MooreMachine.isoMk`:
  deterministic Moore machines, their morphisms, category structure, and isomorphism constructor.
* `Papers.arxiv_2305_02826.mealyEquivUnifilarMealy`, `combEquivUnifilarComb`, `combEquivMoore`,
  `unifilarCombEquivMoore`: Cartesian equivalences between Mealy, unifilar Mealy, comb, unifilar
  comb, and Moore machines.
* `fairCopyUnifilarCombStoch`, `indepCoinsCombStoch`,
  `not_isDeterministicGiven_indepCoinsCombStoch`, `constTrueKeepStateUnifilarCombStoch`,
  `not_full_forgetUnifilarComb_stoch`: non-degenerate separating witnesses on `Stoch.{0}`.
* `emptyInputCombReadoutNe`, `isEmpty_combEquivMoore_empty_bool`,
  `isEmpty_unifilarCombEquivMoore_empty_bool`, `not_isSplitEpi_discard_empty`,
  `combEquivMoore_types_bool_roundtrip`: empty-input sharpness counterexamples and non-vacuity
  check on `Type 0`.

## Source correspondence

* `act2023.tex` (`arXiv:2305.02826v2`, Section 2 and Appendix A.2):
  - Moore machines (`act2023.tex`, Section 2, lines 818–830): `MooreMachine`, `MooreMachine.Hom`,
    `MooreMachine.isoMk`.
  - Cartesian coincidence (`act2023.tex`, Section 2, lines 1072–1075):
    `mealyEquivUnifilarMealy`, `combEquivUnifilarComb`, `combEquivMoore`,
    `unifilarCombEquivMoore`.
  - Sharpness of `[IsSplitEpi ε[I]]` in Appendix A.2 (`\label{morphisms-of-comb-machines}`,
    Eq. `(35)`): `emptyInputCombReadoutNe`, `isEmpty_combEquivMoore_empty_bool`,
    `isEmpty_unifilarCombEquivMoore_empty_bool`, `not_isSplitEpi_discard_empty`.

## Formalization notes

* Equivalence of comb machines with Moore machines (`combEquivMoore`), equivalence of unifilar
  comb machines with Moore machines (`unifilarCombEquivMoore`), and readout compatibility
  (`CombMachine.Hom.readout_eq`) require `[IsSplitEpi ε[I]]`, witnessed sharp by
  `emptyInputCombReadoutNe`, `isEmpty_combEquivMoore_empty_bool`, and
  `isEmpty_unifilarCombEquivMoore_empty_bool` when `I = Empty` (see
  `Papers/arxiv_2305_02826/README.md`, `## Formalization Notes`).
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2305_02826

open CategoryTheory CategoryTheory.MarkovCategory MonoidalCategory CopyDiscardCategory ComonObj
open PaperLib.CategoryTheory.MarkovCategory
  BraidedCategory

/-! ### 1. Moore machines and Cartesian coincidence -/

section Moore

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]

/-- A deterministic Moore machine in a monoidal category `C` with input `I` and output `O`. -/
structure MooreMachine (I O : C) where
  /-- The state space of the Moore machine. -/
  state : C
  /-- The readout map `state ⟶ O`. -/
  readout : state ⟶ O
  /-- The state update map `I ⊗ state ⟶ state`. -/
  update : I ⊗ state ⟶ state

namespace MooreMachine

variable {C}

/-- A morphism of Moore machines commutes with both the readout and state-update maps. -/
@[ext]
structure Hom {I O : C} (M N : MooreMachine C I O) where
  /-- The underlying state-space morphism. -/
  hom : M.state ⟶ N.state
  /-- Compatibility with the readout maps. -/
  readout_comm : M.readout = hom ≫ N.readout
  /-- Compatibility with the update maps. -/
  update_comm : M.update ≫ hom = (𝟙 I ⊗ₘ hom) ≫ N.update

/-- Category structure on Moore machines. -/
instance {I O : C} : Category.{v} (MooreMachine C I O) where
  Hom M N := Hom M N
  id M := ⟨𝟙 M.state, by simp, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [f.readout_comm, g.readout_comm, Category.assoc], by
    rw [← Category.assoc, f.update_comm, Category.assoc, g.update_comm, ← Category.assoc,
      tensorHom_comp_tensorHom, Category.id_comp]⟩
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp

/-- Extensionality for morphisms of Moore machines. -/
@[ext]
theorem hom_ext {I O : C} {M N : MooreMachine C I O} {f g : M ⟶ N} (h : f.hom = g.hom) :
    f = g :=
  Hom.ext h

@[simp]
theorem id_hom {I O : C} (M : MooreMachine C I O) : (𝟙 M : M ⟶ M).hom = 𝟙 M.state := rfl

@[simp]
theorem comp_hom {I O : C} {M N K : MooreMachine C I O} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Construct an isomorphism of Moore machines from a state-space isomorphism commuting with
readout and update maps. -/
@[simps]
def isoMk {I O : C} {M N : MooreMachine C I O} (e : M.state ≅ N.state)
    (hread : M.readout = e.hom ≫ N.readout)
    (hupd : M.update ≫ e.hom = (𝟙 I ⊗ₘ e.hom) ≫ N.update) : M ≅ N where
  hom := ⟨e.hom, hread, hupd⟩
  inv := ⟨e.inv, by rw [hread, Iso.inv_hom_id_assoc], by
    have h1 := congr_arg (fun m ↦ (𝟙 I ⊗ₘ e.inv) ≫ m ≫ e.inv) hupd
    rw [Category.assoc, e.hom_inv_id, Category.comp_id, ← Category.assoc, ← Category.assoc,
      tensorHom_comp_tensorHom, Category.id_comp, e.inv_hom_id, id_tensorHom_id,
      Category.id_comp] at h1
    exact h1.symm⟩
  hom_inv_id := by ext; exact e.hom_inv_id
  inv_hom_id := by ext; exact e.inv_hom_id

end MooreMachine

end Moore

section CartesianCoincidence

open CartesianMonoidalCategory

/-- In a braided Cartesian monoidal category, Mealy machines coincide with unifilar Mealy
machines. -/
def mealyEquivUnifilarMealy {C : Type u} [Category.{v} C] [CartesianMonoidalCategory.{v} C]
    [BraidedCategory C] {I O : C} :
    let _ := markovCategoryOfCartesian C
    MealyMachine C I O ≌ UnifilarMealy C I O := by
  dsimp only
  let _ := markovCategoryOfCartesian C
  exact
    { functor :=
        { obj := fun M ↦ ⟨M, isDeterministicGiven_of_cartesian C M.step⟩
          map := fun f ↦
            have := CartesianCopyDiscard.instDeterministic f.hom
            ⟨f.hom, f.comm⟩
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ rfl }
      inverse := forgetUnifilarMealy
      unitIso := NatIso.ofComponents (fun M ↦ MealyMachine.isoMk (Iso.refl M.state)
        (by change M.step ≫ (𝟙 O ⊗ₘ 𝟙 M.state) = (𝟙 I ⊗ₘ 𝟙 M.state) ≫ M.step; simp))
        (fun f ↦ by ext; change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom; simp)
      counitIso := NatIso.ofComponents (fun M ↦ UnifilarMealy.isoMk (Iso.refl M.state)
        (by change M.step ≫ (𝟙 O ⊗ₘ 𝟙 M.state) = (𝟙 I ⊗ₘ 𝟙 M.state) ≫ M.step; simp))
        (fun f ↦ by ext; change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom; simp)
      functor_unitIso_comp := fun M ↦ by ext; change 𝟙 M.state ≫ 𝟙 M.state = 𝟙 M.state; simp }

/-- In a braided Cartesian monoidal category, comb machines coincide with unifilar comb
machines. -/
def combEquivUnifilarComb {C : Type u} [Category.{v} C] [CartesianMonoidalCategory.{v} C]
    [BraidedCategory C] {I O : C} :
    let _ := markovCategoryOfCartesian C
    CombMachine C I O ≌ UnifilarComb C I O := by
  dsimp only
  let _ := markovCategoryOfCartesian C
  exact
    { functor :=
        { obj := fun M ↦ ⟨M, isDeterministicGiven_of_cartesian C M.step⟩
          map := fun f ↦
            have := CartesianCopyDiscard.instDeterministic f.hom
            ⟨f.hom, f.comm⟩
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ rfl }
      inverse := forgetUnifilarComb
      unitIso := NatIso.ofComponents (fun M ↦ CombMachine.isoMk (Iso.refl M.state)
        (by change M.step ≫ (𝟙 O ⊗ₘ 𝟙 M.state) = (𝟙 I ⊗ₘ 𝟙 M.state) ≫ M.step; simp))
        (fun f ↦ by ext; change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom; simp)
      counitIso := NatIso.ofComponents (fun M ↦ UnifilarComb.isoMk (Iso.refl M.state)
        (by change M.step ≫ (𝟙 O ⊗ₘ 𝟙 M.state) = (𝟙 I ⊗ₘ 𝟙 M.state) ≫ M.step; simp))
        (fun f ↦ by ext; change f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom; simp)
      functor_unitIso_comp := fun M ↦ by ext; change 𝟙 M.state ≫ 𝟙 M.state = 𝟙 M.state; simp }

/-- In a braided Cartesian monoidal category with split-epimorphic input discard `ε[I]`, comb
machines coincide with Moore machines. -/
noncomputable def combEquivMoore {C : Type u} [Category.{v} C] [CartesianMonoidalCategory.{v} C]
    [BraidedCategory C] {I O : C} :
    let _ := markovCategoryOfCartesian C
    [IsSplitEpi ε[I]] → CombMachine C I O ≌ MooreMachine C I O := by
  dsimp only
  let _ := markovCategoryOfCartesian C
  intro _
  refine
    { functor :=
        { obj := fun M ↦ ⟨M.state, M.readout, M.step ≫ snd O M.state⟩
          map := fun f ↦ ⟨f.hom, f.readout_eq, by
            rw [Category.assoc, ← tensorHom_snd (𝟙 O) f.hom, ← Category.assoc, f.comm,
              Category.assoc]⟩
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ rfl }
      inverse :=
        { obj := fun N ↦
            ⟨N.state, lift (snd I N.state ≫ N.readout) N.update, N.readout, by
              rw [marginalFst_def, id_tensorHom, counit_eq_toUnit,
                whiskerLeft_toUnit_comp_rightUnitor_hom, lift_fst, tensorHom_def, Category.assoc,
                leftUnitor_naturality, ← Category.assoc, counit_eq_toUnit,
                whiskerRight_toUnit_comp_leftUnitor_hom]⟩
          map := fun f ↦ ⟨f.hom, by
            dsimp only
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, tensorHom_fst, Category.comp_id, lift_fst, Category.assoc,
                lift_fst, ← Category.assoc, tensorHom_snd, Category.assoc, f.readout_comm]
            · rw [Category.assoc, tensorHom_snd, ← Category.assoc (lift _ _), lift_snd,
                Category.assoc, lift_snd, f.update_comm]⟩
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ rfl }
      unitIso := NatIso.ofComponents (fun M ↦ CombMachine.isoMk (Iso.refl M.state) (by
        change M.step ≫ (𝟙 O ⊗ₘ 𝟙 M.state) =
          (𝟙 I ⊗ₘ 𝟙 M.state) ≫ lift (snd I M.state ≫ M.readout) (M.step ≫ snd O M.state)
        simp only [id_tensorHom_id, Category.comp_id, Category.id_comp]
        apply CartesianMonoidalCategory.hom_ext
        · have hm := M.marginalFst_step
          rw [marginalFst_def, id_tensorHom, counit_eq_toUnit,
            whiskerLeft_toUnit_comp_rightUnitor_hom, tensorHom_def, Category.assoc,
            leftUnitor_naturality, ← Category.assoc, counit_eq_toUnit,
            whiskerRight_toUnit_comp_leftUnitor_hom] at hm
          rw [hm, lift_fst]
        · rw [lift_snd])) (fun _ ↦ by ext; simp)
      counitIso := NatIso.ofComponents (fun N ↦ MooreMachine.isoMk (Iso.refl N.state)
        (by simp) (by simp)) (fun _ ↦ by ext; simp)
      functor_unitIso_comp := fun _ ↦ by ext; simp }

/-- In a braided Cartesian monoidal category with split-epimorphic input discard `ε[I]`, unifilar
comb machines also coincide with Moore machines. -/
noncomputable def unifilarCombEquivMoore {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [BraidedCategory C] {I O : C} :
    let _ := markovCategoryOfCartesian C
    [IsSplitEpi ε[I]] → UnifilarComb C I O ≌ MooreMachine C I O := by
  dsimp only
  let _ := markovCategoryOfCartesian C
  intro _
  exact (combEquivUnifilarComb (C := C) (I := I) (O := O)).symm.trans combEquivMoore

end CartesianCoincidence

/-! ### 2. Separating witnesses on `Stoch.{0}` and sharpness on `Type 0` -/

section Witnesses

section StochWitnesses

open ProbabilityTheory MeasureTheory
open scoped SFinKer

private lemma comonObj_tensor_counit_eq {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] (X Y : C) :
    @ComonObj.counit C _ _ (X ⊗ Y) (Comon.instComonObjTensorObj X Y) =
      @ComonObj.counit C _ _ (X ⊗ Y) (CopyDiscardCategory.comonObj (X ⊗ Y)) := by
  rw [Comon.tensorObj_counit, discard_tensor]

private lemma deterministic_of_eq_copy {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] {X Y : C} (f : X ⟶ Y) (h : f ≫ Δ[Y] = Δ[X] ≫ (f ⊗ₘ f)) :
    Deterministic f := ⟨by simp, h⟩

private lemma deterministic_discard_leftUnitor {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [MarkovCategory.{v} C] (X Y : C) :
    Deterministic ((ε[X] ▷ Y) ≫ (λ_ Y).hom) := by
  apply deterministic_of_eq_copy
  have hl : (λ_ Y).hom ≫ Δ[Y] =
      ((λ_ (𝟙_ C)).inv ⊗ₘ Δ[Y]) ≫ tensorμ (𝟙_ C) (𝟙_ C) Y Y ≫ ((λ_ Y).hom ⊗ₘ (λ_ Y).hom) := by
    have h1 : (λ_ Y).hom ≫ Δ[Y] =
        @ComonObj.comul C _ _ (𝟙_ C ⊗ Y) (Comon.instComonObjTensorObj _ _) ≫
          ((λ_ Y).hom ⊗ₘ (λ_ Y).hom) := by
      rw [Comon.tensorObj_comul, copy_unit, Category.assoc,
        show tensorμ (𝟙_ C) (𝟙_ C) Y Y ≫ ((λ_ Y).hom ⊗ₘ (λ_ Y).hom) =
            ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (Y ⊗ Y)) ≫ (λ_ (Y ⊗ Y)).hom by
          dsimp only [tensorμ]
          rw [braiding_tensorUnit_left, tensorHom_def, tensorHom_id]; monoidal]
      slice_rhs 1 2 =>
        rw [tensorHom_comp_tensorHom, Iso.inv_hom_id, Category.comp_id, id_tensorHom]
      exact (leftUnitor_naturality Δ[Y]).symm
    rw [h1, Comon.tensorObj_comul, copy_unit, Category.assoc]
  have hd : ε[X] ≫ (λ_ (𝟙_ C)).inv = Δ[X] ≫ (ε[X] ⊗ₘ ε[X]) :=
    (counit_comul_hom ε[X]).symm
  rw [Category.assoc, hl, ← Category.assoc (ε[X] ▷ Y), ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.id_comp, hd, ← Category.comp_id Δ[Y],
    ← tensorHom_comp_tensorHom, ← id_tensorHom_id Y Y]
  slice_lhs 2 3 => rw [tensorμ_natural]
  slice_lhs 1 2 => rw [← copy_tensor]
  rw [Category.assoc, ← tensorHom_comp_tensorHom, tensorHom_id]

private lemma not_deterministic_discard_fairCoin :
    ¬ Deterministic (ε[boolStoch] ≫ fairCoinStoch) := by
  intro h
  have hcopy := Deterministic.copy_natural (ε[boolStoch] ≫ fairCoinStoch)
  have hL : fairCoinStoch ≫ (ε[boolStoch] ≫ fairCoinStoch) ≫ Δ[boolStoch] =
      fairCoinStoch ≫ Δ[boolStoch] := by
    slice_lhs 1 2 => rw [discard_natural, discard_unit]
    rw [Category.id_comp]
  have hR : fairCoinStoch ≫ Δ[boolStoch] ≫
      ((ε[boolStoch] ≫ fairCoinStoch) ⊗ₘ (ε[boolStoch] ≫ fairCoinStoch)) =
      indepCoinsStoch := by
    have hpair : (ε[boolStoch] ≫ fairCoinStoch) ⊗ₘ (ε[boolStoch] ≫ fairCoinStoch) =
        (ε[boolStoch] ⊗ₘ ε[boolStoch]) ≫ (fairCoinStoch ⊗ₘ fairCoinStoch) := by
      rw [tensorHom_comp_tensorHom]
    rw [hpair, ← Category.assoc Δ[boolStoch], tensorHom_def, ← Category.assoc Δ[boolStoch],
      counit_comul, Category.assoc, ← Category.assoc (λ_ boolStoch).inv,
      ← leftUnitor_inv_naturality, Category.assoc, ← Category.assoc fairCoinStoch,
      discard_natural, discard_unit, Category.id_comp]
    exact indepCoinsStoch_def.symm
  have heq : fairCoinStoch ≫ Δ[boolStoch] = indepCoinsStoch := by
    rw [← hL, hcopy, hR]
  exact not_isDeterministicGiven_indepCoinsStoch (heq ▸ isDeterministicGiven_fairCoin_copy)

/-- Nontrivial unifilar comb machine on `boolStoch` whose readout is a fair coin flip and whose
step produces a correlated pair `(b, b)` of fair coin flips. -/
noncomputable def fairCopyUnifilarCombStoch : UnifilarComb Stoch.{0} boolStoch boolStoch where
  toComb :=
    { state := boolStoch
      step := ε[boolStoch ⊗ boolStoch] ≫ fairCoinStoch ≫ Δ[boolStoch]
      readout := ε[boolStoch] ≫ fairCoinStoch
      marginalFst_step := by
        rw [marginalFst_comp, marginalFst_comp, marginalFst_copy, Category.comp_id,
          show (ε[boolStoch] ⊗ₘ (ε[boolStoch] ≫ fairCoinStoch)) ≫ (λ_ boolStoch).hom =
              (ε[boolStoch] ⊗ₘ ε[boolStoch]) ≫ (𝟙_ Stoch.{0} ◁ fairCoinStoch) ≫
                (λ_ boolStoch).hom by
            rw [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id],
          leftUnitor_naturality, ← Category.assoc, ← discard_tensor] }
  isDeterministicGiven :=
    isDeterministicGiven_fairCoin_copy.deterministic_comp ε[boolStoch ⊗ boolStoch]

/-- The readout map of `fairCopyUnifilarCombStoch` is genuinely non-deterministic. -/
theorem not_deterministic_fairCopyUnifilarCombStoch_readout :
    ¬ Deterministic fairCopyUnifilarCombStoch.readout :=
  not_deterministic_discard_fairCoin

/-- Comb machine on `boolStoch` whose step emits two independent fair coin flips
(`indepCoinsStoch`) regardless of input and state. -/
noncomputable def indepCoinsCombStoch : CombMachine Stoch.{0} boolStoch boolStoch where
  state := boolStoch
  step := ε[boolStoch ⊗ boolStoch] ≫ indepCoinsStoch
  readout := ε[boolStoch] ≫ fairCoinStoch
  marginalFst_step := by
    have hindep : indepCoinsStoch = (λ_ (𝟙_ Stoch.{0})).inv ≫ (fairCoinStoch ⊗ₘ fairCoinStoch) :=
      indepCoinsStoch_def
    rw [marginalFst_comp, hindep, marginalFst_comp_tensorHom, marginalFst_tensorUnit_left,
      discard_unit, Category.id_comp,
      show (ε[boolStoch] ⊗ₘ (ε[boolStoch] ≫ fairCoinStoch)) ≫ (λ_ boolStoch).hom =
          (ε[boolStoch] ⊗ₘ ε[boolStoch]) ≫ (𝟙_ Stoch.{0} ◁ fairCoinStoch) ≫
            (λ_ boolStoch).hom by
        rw [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id],
      leftUnitor_naturality, ← Category.assoc, ← discard_tensor]

/-- `indepCoinsCombStoch` is not unifilar: its step is not deterministic given the output. -/
theorem not_isDeterministicGiven_indepCoinsCombStoch :
    ¬ IsDeterministicGiven indepCoinsCombStoch.step := by
  intro h
  let κ : Kernel (𝟙_ Stoch.{0}).obj (boolStoch ⊗ boolStoch).obj :=
    Kernel.deterministic (fun _ : PUnit.{1} ↦ (true, true)) measurable_const
  have hκ : IsDeterministic κ := by
    dsimp only [κ]
    infer_instance
  let pt : 𝟙_ Stoch.{0} ⟶ boolStoch ⊗ boolStoch := ⟨⟨κ, inferInstance⟩, inferInstance⟩
  have hdet : Deterministic pt := by
    dsimp only [pt]
    infer_instance
  have hcomp : pt ≫ indepCoinsCombStoch.step = indepCoinsStoch := by
    change pt ≫ ε[boolStoch ⊗ boolStoch] ≫ indepCoinsStoch = indepCoinsStoch
    rw [← Category.assoc, discard_natural, discard_unit, Category.id_comp]
  exact not_isDeterministicGiven_indepCoinsStoch
    (hcomp ▸ @IsDeterministicGiven.deterministic_comp _ _ _ _ _ _ _ _ _ h pt hdet)

/-- Every morphism of the form `(ε[I] ≫ p) ⊗ₘ 𝟙 S` with constant output `p : 𝟙_ C ⟶ O` is
deterministic given `O`. -/
theorem isDeterministicGiven_const_tensor_id {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [MarkovCategory.{v} C] {I O S : C} (p : 𝟙_ C ⟶ O) :
    IsDeterministicGiven ((ε[I] ≫ p) ⊗ₘ 𝟙 S) := by
  let step : I ⊗ S ⟶ O ⊗ S := (ε[I] ≫ p) ⊗ₘ 𝟙 S
  let u1 : O ⊗ (I ⊗ S) ⟶ I ⊗ S := (ε[O] ▷ (I ⊗ S)) ≫ (λ_ (I ⊗ S)).hom
  let u2 : I ⊗ S ⟶ S := (ε[I] ▷ S) ≫ (λ_ S).hom
  let u : O ⊗ (I ⊗ S) ⟶ S := u1 ≫ u2
  have hm : marginalFst step = ε[I ⊗ S] ≫ p := by
    dsimp only [step]
    rw [marginalFst_def, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp,
      show ((ε[I] ≫ p) ⊗ₘ ε[S]) ≫ (ρ_ O).hom =
          (ε[I] ⊗ₘ ε[S]) ≫ (p ▷ 𝟙_ C) ≫ (ρ_ O).hom by
        rw [← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id],
      rightUnitor_naturality, ← Category.assoc, ← unitors_equal (C := C), ← discard_tensor]
    rw [comonObj_tensor_counit_eq]
  have hc : IsConditional step u := by
    rw [isConditional_iff, hm]
    have hcancel : (Δ[O] ▷ (I ⊗ S)) ≫ (α_ O O (I ⊗ S)).hom ≫
        (O ◁ (ε[O] ▷ (I ⊗ S))) ≫ (O ◁ (λ_ (I ⊗ S)).hom) = 𝟙 (O ⊗ (I ⊗ S)) := by
      slice_lhs 2 3 => rw [← associator_naturality_middle]
      slice_lhs 1 2 => rw [← comp_whiskerRight, comul_counit]
      slice_lhs 2 3 => rw [triangle]
      rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
    dsimp only [u, u1, u2]
    rw [condSource_eq, comp_whiskerRight, comp_whiskerRight]
    simp only [whiskerLeft_comp, Category.assoc]
    slice_lhs 4 7 => rw [hcancel]
    rw [Category.id_comp]
    slice_lhs 1 2 => rw [comonObj_tensor_counit_eq, counit_comul]
    slice_lhs 2 4 => rw [← whiskerLeft_comp, ← whisker_exchange]
    slice_lhs 1 2 => rw [← leftUnitor_inv_naturality]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight, ← tensorHom_id]
  have hu1 : Deterministic u1 := deterministic_discard_leftUnitor O (I ⊗ S)
  have hu2 : Deterministic u2 := deterministic_discard_leftUnitor I S
  have hdetu : Deterministic u := by
    apply deterministic_of_eq_copy
    rw [Category.assoc, hu2.copy_natural, ← Category.assoc, hu1.copy_natural, Category.assoc,
      tensorHom_comp_tensorHom]
  exact hc.isDeterministicGiven_of_deterministic

/-- A unifilar comb machine on `boolStoch` that outputs `true` via `diracTrueStoch` and preserves
its state identically. -/
noncomputable def constTrueKeepStateUnifilarCombStoch :
    UnifilarComb Stoch.{0} boolStoch boolStoch where
  toComb :=
    { state := boolStoch
      step := (ε[boolStoch] ≫ diracTrueStoch) ⊗ₘ 𝟙 boolStoch
      readout := ε[boolStoch] ≫ diracTrueStoch
      marginalFst_step := by
        rw [marginalFst_def, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp,
          show ((ε[boolStoch] ≫ diracTrueStoch) ⊗ₘ ε[boolStoch]) ≫ (ρ_ boolStoch).hom =
              (ε[boolStoch] ⊗ₘ ε[boolStoch]) ≫ (diracTrueStoch ▷ 𝟙_ Stoch.{0}) ≫
                (ρ_ boolStoch).hom by
            rw [← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id],
          rightUnitor_naturality,
          show (ε[boolStoch] ⊗ₘ (ε[boolStoch] ≫ diracTrueStoch)) ≫ (λ_ boolStoch).hom =
              (ε[boolStoch] ⊗ₘ ε[boolStoch]) ≫ (𝟙_ Stoch.{0} ◁ diracTrueStoch) ≫
                (λ_ boolStoch).hom by
            rw [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id],
          leftUnitor_naturality, unitors_equal] }
  isDeterministicGiven := isDeterministicGiven_const_tensor_id diracTrueStoch

/-- A non-deterministic comb machine endomorphism on `constTrueKeepStateUnifilarCombStoch`. -/
noncomputable def fairCoinEndoStoch :
    constTrueKeepStateUnifilarCombStoch.toComb ⟶ constTrueKeepStateUnifilarCombStoch.toComb where
  hom := ε[boolStoch] ≫ fairCoinStoch
  comm := by
    change ((ε[boolStoch] ≫ diracTrueStoch) ⊗ₘ 𝟙 boolStoch) ≫
        (𝟙 boolStoch ⊗ₘ (ε[boolStoch] ≫ fairCoinStoch)) =
      (𝟙 boolStoch ⊗ₘ (ε[boolStoch] ≫ fairCoinStoch)) ≫
        ((ε[boolStoch] ≫ diracTrueStoch) ⊗ₘ 𝟙 boolStoch)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
      Category.comp_id, Category.id_comp]

/-- `forgetUnifilarComb` is not full on `Stoch.{0}`, witnessed by `fairCoinEndoStoch`. -/
theorem not_full_forgetUnifilarComb_stoch :
    ¬ (forgetUnifilarComb (C := Stoch.{0}) (I := boolStoch) (O := boolStoch)).Full := by
  intro hfull
  obtain ⟨g, hg⟩ := hfull.map_surjective
    (X := constTrueKeepStateUnifilarCombStoch) (Y := constTrueKeepStateUnifilarCombStoch)
    fairCoinEndoStoch
  have hdet : Deterministic fairCoinEndoStoch.hom := by
    rw [← hg]
    exact g.det
  exact not_deterministic_discard_fairCoin hdet

end StochWitnesses

section EmptyInputCounterexample

private def emptyInputCombTrue :
    let _ := markovCategoryOfCartesian (Type 0)
    CombMachine (Type 0) Empty Bool :=
  let _ := markovCategoryOfCartesian (Type 0)
  { state := Bool
    step := TypeCat.ofHom (fun p : Empty ⊗ Bool ↦ p.1.elim)
    readout := TypeCat.ofHom (fun _ : Bool ↦ true)
    marginalFst_step := by ext ⟨e, _⟩; exact e.elim }

private def emptyInputCombFalse :
    let _ := markovCategoryOfCartesian (Type 0)
    CombMachine (Type 0) Empty Bool :=
  let _ := markovCategoryOfCartesian (Type 0)
  { state := Bool
    step := TypeCat.ofHom (fun p : Empty ⊗ Bool ↦ p.1.elim)
    readout := TypeCat.ofHom (fun _ : Bool ↦ false)
    marginalFst_step := by ext ⟨e, _⟩; exact e.elim }

/-- Without `[IsSplitEpi ε[I]]`, readout compatibility fails in `Type 0` for `I = Empty`. -/
theorem emptyInputCombReadoutNe :
    let _ := markovCategoryOfCartesian (Type 0)
    ∃ (M N : CombMachine (Type 0) Empty Bool) (f : M ⟶ N),
      M.readout ≠ f.hom ≫ N.readout := by
  dsimp only
  let _ := markovCategoryOfCartesian (Type 0)
  let f : emptyInputCombTrue ⟶ emptyInputCombFalse :=
    ⟨𝟙 Bool, by ext ⟨e, _⟩ <;> exact e.elim⟩
  refine ⟨emptyInputCombTrue, emptyInputCombFalse, f, fun h ↦ ?_⟩
  have hev := congr_arg (fun g : Bool ⟶ Bool ↦ g true) h
  change true = false at hev
  exact Bool.noConfusion hev

/-- Without `[IsSplitEpi ε[I]]`, `CombMachine (Type 0) Empty Bool` and
`MooreMachine (Type 0) Empty Bool` are not equivalent categories. -/
theorem isEmpty_combEquivMoore_empty_bool :
    let _ := markovCategoryOfCartesian (Type 0)
    IsEmpty (CombMachine (Type 0) Empty Bool ≌ MooreMachine (Type 0) Empty Bool) := by
  dsimp only
  let _ := markovCategoryOfCartesian (Type 0)
  refine ⟨fun E ↦ ?_⟩
  let mTrue : MooreMachine (Type 0) Empty Bool :=
    { state := PUnit
      readout := TypeCat.ofHom (fun _ : PUnit ↦ true)
      update := TypeCat.ofHom (fun p : Empty ⊗ PUnit ↦ p.1.elim) }
  let mFalse : MooreMachine (Type 0) Empty Bool :=
    { state := PUnit
      readout := TypeCat.ofHom (fun _ : PUnit ↦ false)
      update := TypeCat.ofHom (fun p : Empty ⊗ PUnit ↦ p.1.elim) }
  have hcomb : ∀ A B : CombMachine (Type 0) Empty Bool,
      Nonempty (A ⟶ B) ∨ Nonempty (B ⟶ A) := by
    intro A B
    by_cases hB : Nonempty B.state
    · obtain ⟨b⟩ := hB
      exact Or.inl ⟨⟨TypeCat.ofHom (fun _ : A.state ↦ b), by ext ⟨e, _⟩ <;> exact e.elim⟩⟩
    · exact Or.inr ⟨⟨TypeCat.ofHom (fun b : B.state ↦ (hB ⟨b⟩).elim),
        by ext ⟨e, _⟩ <;> exact e.elim⟩⟩
  rcases hcomb (E.inverse.obj mTrue) (E.inverse.obj mFalse) with ⟨⟨f⟩⟩ | ⟨⟨g⟩⟩
  · have hm : mTrue ⟶ mFalse :=
      (E.counitIso.app mTrue).inv ≫ E.functor.map f ≫ (E.counitIso.app mFalse).hom
    have hev := congr_arg (fun h : PUnit ⟶ Bool ↦ h PUnit.unit) hm.readout_comm
    change true = false at hev
    exact Bool.noConfusion hev
  · have hm : mFalse ⟶ mTrue :=
      (E.counitIso.app mFalse).inv ≫ E.functor.map g ≫ (E.counitIso.app mTrue).hom
    have hev := congr_arg (fun h : PUnit ⟶ Bool ↦ h PUnit.unit) hm.readout_comm
    change false = true at hev
    exact Bool.noConfusion hev

/-- Without `[IsSplitEpi ε[I]]`, `UnifilarComb (Type 0) Empty Bool` and
`MooreMachine (Type 0) Empty Bool` are not equivalent categories. -/
theorem isEmpty_unifilarCombEquivMoore_empty_bool :
    let _ := markovCategoryOfCartesian (Type 0)
    IsEmpty (UnifilarComb (Type 0) Empty Bool ≌ MooreMachine (Type 0) Empty Bool) := by
  dsimp only
  let _ := markovCategoryOfCartesian (Type 0)
  exact ⟨fun E ↦ isEmpty_combEquivMoore_empty_bool.false
    ((combEquivUnifilarComb (C := Type 0) (I := Empty) (O := Bool)).trans E)⟩

/-- In `Type 0`, `ε[Empty]` is not a split epimorphism. -/
theorem not_isSplitEpi_discard_empty :
    let _ := markovCategoryOfCartesian (Type 0)
    ¬ IsSplitEpi ε[(Empty : Type 0)] := by
  dsimp only
  let _ := markovCategoryOfCartesian (Type 0)
  intro _
  exact (section_ ε[(Empty : Type 0)] PUnit.unit).elim

/-- A point `i : 𝟙_ C ⟶ I` yields a splitting of `ε[I]`. -/
theorem isSplitEpi_discard_of_point {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] {I : C} (i : 𝟙_ C ⟶ I) : IsSplitEpi ε[I] :=
  ⟨⟨⟨i, by rw [eq_discard (𝟙_ C) (i ≫ ε[I]), discard_unit]⟩⟩⟩

/-- In `Type 0`, `ε[Bool]` is a split epimorphism, witnessing the non-vacuity of
`combEquivMoore` and `unifilarCombEquivMoore` on a nontrivial Boolean Moore machine. -/
theorem combEquivMoore_types_bool_roundtrip :
    let _ := markovCategoryOfCartesian (Type 0)
    let M : MooreMachine (Type 0) Bool Bool :=
      { state := Bool
        readout := TypeCat.ofHom (fun s : Bool ↦ !s)
        update := TypeCat.ofHom (fun p : Bool ⊗ Bool ↦ xor p.1 p.2) }
    have : IsSplitEpi ε[(Bool : Type 0)] :=
      isSplitEpi_discard_of_point (TypeCat.ofHom (fun _ : PUnit ↦ true))
    (combEquivMoore (C := Type 0) (I := Bool) (O := Bool)).functor.obj
        ((combEquivMoore (C := Type 0) (I := Bool) (O := Bool)).inverse.obj M) = M ∧
      Nonempty (MealyMachine (Type 0) Bool Bool ≌ UnifilarMealy (Type 0) Bool Bool) ∧
      Nonempty (CombMachine (Type 0) Bool Bool ≌ UnifilarComb (Type 0) Bool Bool) ∧
      Nonempty (UnifilarComb (Type 0) Bool Bool ≌ MooreMachine (Type 0) Bool Bool) := by
  let _ := markovCategoryOfCartesian (Type 0)
  let M : MooreMachine (Type 0) Bool Bool :=
    { state := Bool
      readout := TypeCat.ofHom (fun s : Bool ↦ !s)
      update := TypeCat.ofHom (fun p : Bool ⊗ Bool ↦ xor p.1 p.2) }
  have : IsSplitEpi ε[(Bool : Type 0)] :=
    isSplitEpi_discard_of_point (TypeCat.ofHom (fun _ : PUnit ↦ true))
  refine ⟨?_, ⟨mealyEquivUnifilarMealy⟩, ⟨combEquivUnifilarComb⟩, ⟨unifilarCombEquivMoore⟩⟩
  cases M
  rfl

end EmptyInputCounterexample

end Witnesses

end Papers.arxiv_2305_02826
