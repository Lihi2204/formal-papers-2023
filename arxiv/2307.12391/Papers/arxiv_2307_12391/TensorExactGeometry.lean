module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henning Krause, "An analogue of Stone duality via support", arXiv:2307.12391 (July 23, 2023;
J. Pure Appl. Algebra, 2024, https://doi.org/10.1016/j.jpaa.2024.107621),
https://arxiv.org/abs/2307.12391v1. Original paper copyright (c) 2023 Henning Krause, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Order.Frame.Regular
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RepresentationTheory.FDRep
public import Papers.arxiv_2307_12391.BoundedLatticesAndHochster
public import Papers.arxiv_2307_12391.TensorExactErratum

import PaperLib.CategoryTheory.Monoidal.ProjectiveIdeal
import PaperLib.RepresentationTheory.FDRep.Frobenius
import TauCeti.Algebra.Category.FGModuleCat.Finrank

/-!
# Tensor Exact Geometry and Modular Group Representation Instantiation

This module formalizes the repaired tensor exact geometry of Henning Krause, "An analogue of Stone
duality via support" (`arXiv:2307.12391v1`, Section 7, lines 736--786), together with a concrete
modular-representation instantiation on finite-dimensional representations `FDRep k G`.

In Section 7 of `arXiv:2307.12391v1`, a tensor exact category `(C, ⊗)` is a Quillen exact category
equipped with a monoidal structure (not necessarily symmetric) whose tensor product is exact in each
variable (`TauCeti.ExactStructure.IsMonoidal E`). As shown in
`Papers/arxiv_2307_12391/TensorExactErratum.lean`, omitting closure under direct summands (retracts)
invalidates both `⟨X⟩ ∨ ⟨Y⟩ = ⟨X ⊕ Y⟩` and the ideal-lattice identification. Requiring retract
closure (`IsExactThick`) restores all results of Section 7 without assuming any braiding or
symmetry on `(C, ⊗)`:

1. **Thick subcategories and radical thick tensor ideals** (`IsExactThick`, `IsExactThick.mk'`,
   `IsRadicalExactTensorIdeal`, `RadicalExactTensorIdeal`, `exactRadicalClosure`,
   `principalExactRadical`): standard retract-closed two-out-of-three subcategories, radical
   two-sided tensor ideals, and non-symmetric commutativity `P (A ⊗ B) ↔ P (B ⊗ A)` inside every
   radical thick tensor ideal.
2. **Non-symmetric tensor intersection formula** (`principalExactRadical_inf`): for any monoidal
   exact structure `E` (`[E.IsMonoidal]`) with no braiding or symmetry assumption, pulling back any
   radical thick tensor ideal along `tensorLeft Z` or `tensorRight Z` yields another radical thick
   tensor ideal, whence `principalExactRadical E X ⊓ principalExactRadical E Y =
   principalExactRadical E (X ⊗ Y)`.
3. **Distributive lattice `L(C, ⊗)`, ideal correspondence, coherent frame, and open support**
   (`TensorExactLattice`, `tensorExactClass`, `instDistribLatticeTensorExactLattice`,
   `instBoundedOrderTensorExactLattice`, `radicalExactTensorIdealOrderIsoIdeal`,
   `instFrameRadicalExactTensorIdeal`, `instIsCoherentFrameRadicalExactTensorIdeal`,
   `tensorExactSupport`, `radicalExactTensorIdealOrderIsoOpens`): `TensorExactLattice E` is a
   bounded distributive lattice whose ideal lattice and Hochster-dual open-set frame identify
   order-isomorphically with `RadicalExactTensorIdeal E`.
4. **Modular group representation instantiation (`FDRep k G` and `ModF2C2`)**: for every field `k`
   and monoid `G`, `(ExactStructure.abelian (FDRep k G)).IsMonoidal` holds
   (`instIsMonoidalAbelianFDRep`). On `ModF2C2 := FDRep.{0, 0} (ZMod 2) (Multiplicative (ZMod 2))`,
   the projective objects `projIdealF2C2` form a prime radical thick tensor ideal satisfying
   `⊥ < projRadicalIdealF2C2 < ⊤`, yielding `⊥ < tensorExactClass _ leftRegularF2C2 < ⊤` and
   nontriviality of both `PrimeIdealSpectrum` and `HochsterDual`.

## Main declarations

- `Papers.arxiv_2307_12391.IsExactThick`,
  `Papers.arxiv_2307_12391.IsExactThick.mk'`,
  `Papers.arxiv_2307_12391.IsRadicalExactTensorIdeal`,
  `Papers.arxiv_2307_12391.RadicalExactTensorIdeal`,
  `Papers.arxiv_2307_12391.exactRadicalClosure`,
  `Papers.arxiv_2307_12391.principalExactRadical`,
  `Papers.arxiv_2307_12391.prop_tensor_comm_of_isRadicalExactTensorIdeal`,
  `Papers.arxiv_2307_12391.principalExactRadical_inf`.
- `Papers.arxiv_2307_12391.tensorExactSetoid`,
  `Papers.arxiv_2307_12391.TensorExactLattice`,
  `Papers.arxiv_2307_12391.tensorExactClass`,
  `Papers.arxiv_2307_12391.instDistribLatticeTensorExactLattice`,
  `Papers.arxiv_2307_12391.instBoundedOrderTensorExactLattice`,
  `Papers.arxiv_2307_12391.radicalExactTensorIdealOrderIsoIdeal`,
  `Papers.arxiv_2307_12391.instFrameRadicalExactTensorIdeal`,
  `Papers.arxiv_2307_12391.instIsCoherentFrameRadicalExactTensorIdeal`,
  `Papers.arxiv_2307_12391.tensorExactSupport`,
  `Papers.arxiv_2307_12391.radicalExactTensorIdealOrderIsoOpens`.
- `Papers.arxiv_2307_12391.instIsMonoidalAbelianFDRep`,
  `Papers.arxiv_2307_12391.ModF2C2`,
  `Papers.arxiv_2307_12391.projIdealF2C2`,
  `Papers.arxiv_2307_12391.projective_or_projective_of_tensor_modF2C2`,
  `Papers.arxiv_2307_12391.isRadicalExactTensorIdeal_projIdealF2C2`,
  `Papers.arxiv_2307_12391.projRadicalIdealF2C2`,
  `Papers.arxiv_2307_12391.leftRegularF2C2`,
  `Papers.arxiv_2307_12391.bot_lt_projIdealF2C2`,
  `Papers.arxiv_2307_12391.projIdealF2C2_lt_top`,
  `Papers.arxiv_2307_12391.bot_lt_projRadicalIdealF2C2`,
  `Papers.arxiv_2307_12391.projRadicalIdealF2C2_lt_top`,
  `Papers.arxiv_2307_12391.bot_lt_tensorExactClass_leftRegularF2C2`,
  `Papers.arxiv_2307_12391.tensorExactClass_leftRegularF2C2_lt_top`,
  `Papers.arxiv_2307_12391.nontrivial_primeIdealSpectrum_modF2C2`,
  `Papers.arxiv_2307_12391.nontrivial_hochsterDual_modF2C2`.

## Source correspondence

From Henning Krause, "An analogue of Stone duality via support" (`arXiv:2307.12391v1`,
`main.tex`, Section 7, lines 736--786):
- `\section{Tensor exact geometry}` (lines 738--750): `IsExactThick`, `IsRadicalExactTensorIdeal`,
  `RadicalExactTensorIdeal`, `principalExactRadical`, `principalExactRadical_inf`,
  `TensorExactLattice`, `tensorExactClass`.
- Proposition (lines 751--756): `instDistribLatticeTensorExactLattice`,
  `instBoundedOrderTensorExactLattice`, `radicalExactTensorIdealOrderIsoIdeal`,
  `instFrameRadicalExactTensorIdeal`, `instIsCoherentFrameRadicalExactTensorIdeal`.
- Corollary (lines 762--765): `tensorExactSupport`, `radicalExactTensorIdealOrderIsoOpens`,
  `radicalExactTensorIdealOrderIsoOpens_apply`.
- Example (lines 768--786): `instIsMonoidalAbelianFDRep`, `ModF2C2`, `projIdealF2C2`,
  `isRadicalExactTensorIdeal_projIdealF2C2`, `bot_lt_projIdealF2C2`, `projIdealF2C2_lt_top`,
  `bot_lt_tensorExactClass_leftRegularF2C2`, `tensorExactClass_leftRegularF2C2_lt_top`,
  `nontrivial_primeIdealSpectrum_modF2C2`, `nontrivial_hochsterDual_modF2C2`.

## Formalization Notes

In Section 7 of `arXiv:2307.12391v1` (lines 744--747), a thick subcategory of an exact category is
stated as a full additive subcategory satisfying two-out-of-three on distinguished exact sequences,
omitting closure under direct summands (retracts). Requiring `P.IsStableUnderRetracts` in
`IsExactThick` (matching the standard Quillen--Bühler--Thomason definition) repairs the
counterexamples in `Papers/arxiv_2307_12391/TensorExactErratum.lean` without requiring symmetry of
the monoidal structure.
-/

@[expose] public section

namespace Papers.arxiv_2307_12391

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TauCeti TauCeti.ExactStructure
open scoped Papers.arxiv_2307_12391 TensorProduct ZeroObject

universe v u

/-! ### 1. Repaired thick subcategories of an exact category -/

section ExactThick

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- A **thick subcategory** of an exact category `(C, E)` (in the standard Quillen--Bühler--Thomason
sense) is an additive subcategory satisfying two-out-of-three on `E`-conflations that is also
closed under direct summands (retracts). -/
class IsExactThick (E : ExactStructure C) (P : ObjectProperty C) : Prop extends
    IsLiteralTwoOutOfThreeAdditive E P, P.IsStableUnderRetracts

/-- Characterization of `IsExactThick E P`. -/
@[simp, grind =]
theorem isExactThick_iff (E : ExactStructure C) (P : ObjectProperty C) :
    IsExactThick E P ↔ IsLiteralTwoOutOfThreeAdditive E P ∧ P.IsStableUnderRetracts :=
  ⟨fun h ↦ ⟨h.toIsLiteralTwoOutOfThreeAdditive, h.toIsStableUnderRetracts⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsLiteralTwoOutOfThreeAdditive := h₁, toIsStableUnderRetracts := h₂ }⟩

/-- Constructor for `IsExactThick E P` from `ContainsZero`, `IsStableUnderRetracts`, and the
two-out-of-three axioms on `E`-conflations: isomorphism closure follows from retract closure, and
binary-biproduct closure follows from extension closure on the split conflation `X ⟶ X ⊞ Y ⟶ Y`. -/
theorem IsExactThick.mk' {E : ExactStructure C} {P : ObjectProperty C}
    (hzero : P.ContainsZero) (hret : P.IsStableUnderRetracts)
    (hX₂ : ∀ {S : ShortComplex C}, E.Conflation S → P S.X₁ → P S.X₃ → P S.X₂)
    (hX₁ : ∀ {S : ShortComplex C}, E.Conflation S → P S.X₂ → P S.X₃ → P S.X₁)
    (hX₃ : ∀ {S : ShortComplex C}, E.Conflation S → P S.X₁ → P S.X₂ → P S.X₃) :
    IsExactThick E P :=
  { toContainsZero := hzero
    toIsClosedUnderIsomorphisms :=
      { of_iso := fun e h ↦ hret.of_retract e.symm.retract h }
    toIsStableUnderRetracts := hret
    prop_biprod := fun {X Y} hX hY ↦ hX₂ (E.conflation_biprodShortComplex X Y) hX hY
    prop_X₂ := hX₂
    prop_X₁ := hX₁
    prop_X₃ := hX₃ }

/-- A thick subcategory contains `X ⊞ Y` if and only if it contains both `X` and `Y`. -/
theorem prop_biprod_iff_of_isExactThick (E : ExactStructure C) (P : ObjectProperty C)
    [IsExactThick E P] (X Y : C) : P (X ⊞ Y) ↔ P X ∧ P Y :=
  ⟨fun h ↦ ⟨ObjectProperty.IsStableUnderRetracts.of_biprod_left P h,
      ObjectProperty.IsStableUnderRetracts.of_biprod_right P h⟩,
    fun ⟨hX, hY⟩ ↦ IsLiteralTwoOutOfThreeAdditive.prop_biprod (E := E) hX hY⟩

/-- The top object property is a thick subcategory for every exact structure `E`. -/
instance instIsExactThickTop (E : ExactStructure C) : IsExactThick E ⊤ where

/-- Binary intersections of thick subcategories are thick subcategories. -/
instance instIsExactThickInf (E : ExactStructure C) (P Q : ObjectProperty C)
    [IsExactThick E P] [IsExactThick E Q] : IsExactThick E (P ⊓ Q) :=
  IsExactThick.mk' ⟨0, isZero_zero C, P.prop_zero, Q.prop_zero⟩
    ⟨fun r ⟨hP, hQ⟩ ↦ ⟨P.prop_of_retract r hP, Q.prop_of_retract r hQ⟩⟩
    (fun hS ⟨hP₁, hQ₁⟩ ⟨hP₃, hQ₃⟩ ↦ ⟨IsLiteralTwoOutOfThreeAdditive.prop_X₂ (E := E) hS hP₁ hP₃,
      IsLiteralTwoOutOfThreeAdditive.prop_X₂ (E := E) hS hQ₁ hQ₃⟩)
    (fun hS ⟨hP₂, hQ₂⟩ ⟨hP₃, hQ₃⟩ ↦ ⟨IsLiteralTwoOutOfThreeAdditive.prop_X₁ (E := E) hS hP₂ hP₃,
      IsLiteralTwoOutOfThreeAdditive.prop_X₁ (E := E) hS hQ₂ hQ₃⟩)
    (fun hS ⟨hP₁, hQ₁⟩ ⟨hP₂, hQ₂⟩ ↦ ⟨IsLiteralTwoOutOfThreeAdditive.prop_X₃ (E := E) hS hP₁ hP₂,
      IsLiteralTwoOutOfThreeAdditive.prop_X₃ (E := E) hS hQ₁ hQ₂⟩)

/-- Arbitrary intersections of thick subcategories are thick subcategories. -/
instance instIsExactThickIInf (E : ExactStructure C) {ι : Sort*} (P : ι → ObjectProperty C)
    [∀ i, IsExactThick E (P i)] : IsExactThick E (⨅ i, P i) where

end ExactThick

/-! ### 2. Radical thick tensor ideals and non-symmetric tensor intersection -/

section RadicalExactTensorIdeal

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [MonoidalCategory C]

/-- A **radical thick tensor ideal** of a monoidal exact category `(C, E, ⊗)` is a thick
subcategory `P` that is a two-sided tensor ideal and satisfies `P (X ⊗ X) → P X` for all `X : C`. -/
class IsRadicalExactTensorIdeal (E : ExactStructure C) (P : ObjectProperty C) : Prop extends
    IsExactThick E P, P.IsTensorIdeal where
  /-- Radicality: if `X ⊗ X` lies in `P`, then `X` lies in `P`. -/
  of_tensor_self {X : C} : P (X ⊗ X) → P X

/-- Characterization of `IsRadicalExactTensorIdeal E P`. -/
@[simp, grind =]
theorem isRadicalExactTensorIdeal_iff (E : ExactStructure C) (P : ObjectProperty C) :
    IsRadicalExactTensorIdeal E P ↔
      IsExactThick E P ∧ P.IsTensorIdeal ∧ ∀ {X : C}, P (X ⊗ X) → P X :=
  ⟨fun h ↦ ⟨h.toIsExactThick, h.toIsTensorIdeal, fun hX ↦ h.of_tensor_self hX⟩,
    fun ⟨hT, hI, hR⟩ ↦ { toIsExactThick := hT, toIsTensorIdeal := hI, of_tensor_self := hR }⟩

/-- The top object property is a radical thick tensor ideal. -/
instance instIsRadicalExactTensorIdealTop (E : ExactStructure C) :
    IsRadicalExactTensorIdeal E ⊤ where
  of_tensor_self _ := trivial

/-- Binary intersections of radical thick tensor ideals are radical thick tensor ideals. -/
instance instIsRadicalExactTensorIdealInf (E : ExactStructure C) (P Q : ObjectProperty C)
    [IsRadicalExactTensorIdeal E P] [IsRadicalExactTensorIdeal E Q] :
    IsRadicalExactTensorIdeal E (P ⊓ Q) where
  toIsTensorIdeal :=
    { toIsLeftTensorIdeal := { prop_tensor := fun X _ _ ⟨hP, hQ⟩ ↦
        ⟨P.prop_tensor_left X hP, Q.prop_tensor_left X hQ⟩ }
      toIsRightTensorIdeal := { prop_tensor := fun _ Y ⟨hP, hQ⟩ _ ↦
        ⟨P.prop_tensor_right hP Y, Q.prop_tensor_right hQ Y⟩ } }
  of_tensor_self := fun ⟨hP, hQ⟩ ↦
    ⟨IsRadicalExactTensorIdeal.of_tensor_self (E := E) hP,
      IsRadicalExactTensorIdeal.of_tensor_self (E := E) hQ⟩

/-- Arbitrary intersections of radical thick tensor ideals are radical thick tensor ideals. -/
instance instIsRadicalExactTensorIdealIInf (E : ExactStructure C) {ι : Sort*}
    (P : ι → ObjectProperty C) [∀ i, IsRadicalExactTensorIdeal E (P i)] :
    IsRadicalExactTensorIdeal E (⨅ i, P i) where
  of_tensor_self h := by
    rw [iInf_apply, iInf_Prop_eq] at h ⊢
    exact fun i ↦ IsRadicalExactTensorIdeal.of_tensor_self (E := E) (h i)

/-- **Non-symmetric tensor commutativity inside radical tensor ideals**: without assuming any
braiding or symmetry on `C`, if `P` is a radical thick tensor ideal and `P (A ⊗ B)`, then
`P (B ⊗ A)` because `(B ⊗ A) ⊗ (B ⊗ A) ≅ B ⊗ ((A ⊗ B) ⊗ A)` lies in `P`. -/
theorem prop_tensor_comm_of_isRadicalExactTensorIdeal (E : ExactStructure C)
    (P : ObjectProperty C) [IsRadicalExactTensorIdeal E P] {A B : C} (h : P (A ⊗ B)) :
    P (B ⊗ A) := by
  let e : (B ⊗ A) ⊗ (B ⊗ A) ≅ B ⊗ ((A ⊗ B) ⊗ A) :=
    α_ B A (B ⊗ A) ≪≫ (tensorLeft B).mapIso (α_ A B A).symm
  exact IsRadicalExactTensorIdeal.of_tensor_self (E := E)
    (P.prop_of_iso e.symm (P.prop_tensor_left B (P.prop_tensor_right h A)))

/-- In any radical thick tensor ideal `P` (with no symmetry assumption on `C`), `P (A ⊗ B)` holds
if and only if `P (B ⊗ A)` holds. -/
theorem prop_tensor_comm_iff (E : ExactStructure C) (P : ObjectProperty C)
    [IsRadicalExactTensorIdeal E P] (A B : C) : P (A ⊗ B) ↔ P (B ⊗ A) :=
  ⟨prop_tensor_comm_of_isRadicalExactTensorIdeal E P,
    prop_tensor_comm_of_isRadicalExactTensorIdeal E P⟩

/-- For any monoidal exact structure `E` (not necessarily symmetric), pulling back a radical thick
tensor ideal `P` along `tensorLeft Z` produces a radical thick tensor ideal. -/
instance instIsRadicalExactTensorIdealInverseImageTensorLeft [MonoidalPreadditive C]
    (E : ExactStructure C) [E.IsMonoidal] (P : ObjectProperty C) [IsRadicalExactTensorIdeal E P]
    (Z : C) : IsRadicalExactTensorIdeal E (P.inverseImage (tensorLeft Z)) := by
  have hEx := ExactStructure.IsMonoidal.isConflationExact_tensorLeft (E := E) Z
  have hThick : IsExactThick E (P.inverseImage (tensorLeft Z)) :=
    IsExactThick.mk'
      ⟨0, isZero_zero C, P.prop_of_isZero ((tensorLeft Z).map_isZero (isZero_zero C))⟩
      ⟨fun r hY ↦ P.prop_of_retract (r.map (tensorLeft Z)) hY⟩
      (fun {S} hS h₁ h₃ ↦ IsLiteralTwoOutOfThreeAdditive.prop_X₂ (E := E) (P := P)
        (S := S.map (tensorLeft Z)) (hEx.map_conflation hS) h₁ h₃)
      (fun {S} hS h₂ h₃ ↦ IsLiteralTwoOutOfThreeAdditive.prop_X₁ (E := E) (P := P)
        (S := S.map (tensorLeft Z)) (hEx.map_conflation hS) h₂ h₃)
      (fun {S} hS h₁ h₂ ↦ IsLiteralTwoOutOfThreeAdditive.prop_X₃ (E := E) (P := P)
        (S := S.map (tensorLeft Z)) (hEx.map_conflation hS) h₁ h₂)
  exact
    { toIsExactThick := hThick
      toIsTensorIdeal :=
        { toIsLeftTensorIdeal :=
            { toTensorLE :=
                { prop_tensor := fun X Y _ hY ↦ by
                    change P (Z ⊗ (X ⊗ Y))
                    have hYZ := prop_tensor_comm_of_isRadicalExactTensorIdeal E P hY
                    exact prop_tensor_comm_of_isRadicalExactTensorIdeal E P
                      (P.prop_of_iso (α_ X Y Z).symm (P.prop_tensor_left X hYZ)) } }
          toIsRightTensorIdeal :=
            { toTensorLE :=
                { prop_tensor := fun X Y hX _ ↦
                    P.prop_of_iso (α_ Z X Y) (P.prop_tensor_right hX Y) } } }
      of_tensor_self := fun {W} hW ↦ by
        change P (Z ⊗ W)
        have h2 := prop_tensor_comm_of_isRadicalExactTensorIdeal E P
          (P.prop_of_iso (α_ Z W W).symm hW)
        exact IsRadicalExactTensorIdeal.of_tensor_self (E := E)
          (P.prop_of_iso (α_ Z W (Z ⊗ W)).symm (P.prop_tensor_left Z h2)) }

/-- For any monoidal exact structure `E` (not necessarily symmetric), pulling back a radical thick
tensor ideal `P` along `tensorRight Z` produces a radical thick tensor ideal. -/
instance instIsRadicalExactTensorIdealInverseImageTensorRight [MonoidalPreadditive C]
    (E : ExactStructure C) [E.IsMonoidal] (P : ObjectProperty C) [IsRadicalExactTensorIdeal E P]
    (Z : C) : IsRadicalExactTensorIdeal E (P.inverseImage (tensorRight Z)) := by
  have heq : P.inverseImage (tensorRight Z) = P.inverseImage (tensorLeft Z) := by
    ext W; exact prop_tensor_comm_iff E P W Z
  rw [heq]; infer_instance

/-- The **radical thick tensor closure** of an object property `S`, defined as the intersection of
all radical thick tensor ideals of `(C, E)` containing `S`. -/
def exactRadicalClosure (E : ExactStructure C) (S : ObjectProperty C) : ObjectProperty C :=
  ⨅ P : {P : ObjectProperty C // IsRadicalExactTensorIdeal E P ∧ S ≤ P}, P.1

/-- Definitional unfolding of `exactRadicalClosure`. -/
theorem exactRadicalClosure_def (E : ExactStructure C) (S : ObjectProperty C) :
    exactRadicalClosure E S =
      ⨅ P : {P : ObjectProperty C // IsRadicalExactTensorIdeal E P ∧ S ≤ P}, P.1 := rfl

@[simp, grind =]
theorem mem_exactRadicalClosure_iff (E : ExactStructure C) (S : ObjectProperty C) (Y : C) :
    exactRadicalClosure E S Y ↔
      ∀ P : ObjectProperty C, IsRadicalExactTensorIdeal E P → S ≤ P → P Y := by
  rw [exactRadicalClosure_def, iInf_apply, iInf_Prop_eq]
  exact ⟨fun h P hP hSP ↦ h ⟨P, hP, hSP⟩, fun h ⟨P, hP, hSP⟩ ↦ h P hP hSP⟩

/-- `exactRadicalClosure E S` is always a radical thick tensor ideal. -/
instance instIsRadicalExactTensorIdealClosure (E : ExactStructure C) (S : ObjectProperty C) :
    IsRadicalExactTensorIdeal E (exactRadicalClosure E S) := by
  let _ : ∀ P : {P : ObjectProperty C // IsRadicalExactTensorIdeal E P ∧ S ≤ P},
      IsRadicalExactTensorIdeal E P.1 := fun P ↦ P.2.1
  rw [exactRadicalClosure_def]; infer_instance

/-- Every object property `S` is contained in its `exactRadicalClosure`. -/
theorem le_exactRadicalClosure (E : ExactStructure C) (S : ObjectProperty C) :
    S ≤ exactRadicalClosure E S :=
  fun Y hSY ↦ (mem_exactRadicalClosure_iff E S Y).mpr fun _ _ hSP ↦ hSP Y hSY

@[simp, grind =]
theorem exactRadicalClosure_le_iff (E : ExactStructure C) {S P : ObjectProperty C}
    [hP : IsRadicalExactTensorIdeal E P] : exactRadicalClosure E S ≤ P ↔ S ≤ P :=
  ⟨(le_exactRadicalClosure E S).trans,
    fun hSP Y hY ↦ (mem_exactRadicalClosure_iff E S Y).mp hY P hP hSP⟩

/-- `exactRadicalClosure E` is monotone with respect to inclusion of object properties. -/
theorem exactRadicalClosure_mono (E : ExactStructure C) {S T : ObjectProperty C} (h : S ≤ T) :
    exactRadicalClosure E S ≤ exactRadicalClosure E T :=
  (exactRadicalClosure_le_iff E).mpr (h.trans (le_exactRadicalClosure E T))

@[simp]
theorem exactRadicalClosure_eq_self (E : ExactStructure C) (P : ObjectProperty C)
    [IsRadicalExactTensorIdeal E P] : exactRadicalClosure E P = P :=
  le_antisymm ((exactRadicalClosure_le_iff E).mpr le_rfl) (le_exactRadicalClosure E P)

/-- The **principal radical thick tensor ideal** `⟨X⟩` generated by an object `X : C`. -/
def principalExactRadical (E : ExactStructure C) (X : C) : ObjectProperty C :=
  exactRadicalClosure E (fun W ↦ W = X)

/-- Definitional unfolding of `principalExactRadical`. -/
theorem principalExactRadical_def (E : ExactStructure C) (X : C) :
    principalExactRadical E X = exactRadicalClosure E (fun W ↦ W = X) := rfl

@[simp, grind =]
theorem mem_principalExactRadical_iff (E : ExactStructure C) (X Y : C) :
    principalExactRadical E X Y ↔
      ∀ P : ObjectProperty C, IsRadicalExactTensorIdeal E P → P X → P Y := by
  rw [principalExactRadical_def, mem_exactRadicalClosure_iff]
  exact ⟨fun h P hP hPX ↦ h P hP fun _ hWX ↦ hWX ▸ hPX, fun h P hP hle ↦ h P hP (hle X rfl)⟩

/-- `principalExactRadical E X` is a radical thick tensor ideal. -/
instance instIsRadicalExactTensorIdealPrincipal (E : ExactStructure C) (X : C) :
    IsRadicalExactTensorIdeal E (principalExactRadical E X) := by
  rw [principalExactRadical_def]; infer_instance

/-- Every object `X` belongs to the principal radical thick tensor ideal `⟨X⟩` it generates. -/
theorem prop_principalExactRadical_self (E : ExactStructure C) (X : C) :
    principalExactRadical E X X :=
  (mem_principalExactRadical_iff E X X).mpr fun _ _ hPX ↦ hPX

@[simp, grind =]
theorem principalExactRadical_le_iff (E : ExactStructure C) {X : C} {P : ObjectProperty C}
    [IsRadicalExactTensorIdeal E P] : principalExactRadical E X ≤ P ↔ P X := by
  rw [principalExactRadical_def, exactRadicalClosure_le_iff]
  exact ⟨fun h ↦ h X rfl, fun hPX _ hWX ↦ hWX ▸ hPX⟩

/-- Isomorphic objects generate the same principal radical thick tensor ideal. -/
theorem principalExactRadical_of_iso (E : ExactStructure C) {X Y : C} (e : X ≅ Y) :
    principalExactRadical E X = principalExactRadical E Y :=
  le_antisymm
    ((principalExactRadical_le_iff E).mpr
      ((principalExactRadical E Y).prop_of_iso e.symm (prop_principalExactRadical_self E Y)))
    ((principalExactRadical_le_iff E).mpr
      ((principalExactRadical E X).prop_of_iso e (prop_principalExactRadical_self E X)))

@[simp, grind =]
theorem principalExactRadical_eq_top_iff (E : ExactStructure C) (X : C) :
    principalExactRadical E X = ⊤ ↔ principalExactRadical E X (𝟙_ C) :=
  ObjectProperty.eq_top_iff_mem_unit (principalExactRadical E X)

@[simp, grind =]
theorem principalExactRadical_unit (E : ExactStructure C) :
    principalExactRadical E (𝟙_ C) = ⊤ :=
  (principalExactRadical_eq_top_iff E (𝟙_ C)).mpr (prop_principalExactRadical_self E (𝟙_ C))

/-- **Join formula for principal radical thick tensor ideals**: with retract closure, the radical
thick tensor closure of `⟨X⟩ ⊔ ⟨Y⟩` equals `⟨X ⊞ Y⟩`. -/
theorem exactRadicalClosure_sup_principalExactRadical (E : ExactStructure C) (X Y : C) :
    exactRadicalClosure E (principalExactRadical E X ⊔ principalExactRadical E Y) =
      principalExactRadical E (X ⊞ Y) := by
  refine le_antisymm ?_ ?_
  · rw [exactRadicalClosure_le_iff, sup_le_iff, principalExactRadical_le_iff,
      principalExactRadical_le_iff,
      ← prop_biprod_iff_of_isExactThick E (principalExactRadical E (X ⊞ Y)) X Y]
    exact prop_principalExactRadical_self E (X ⊞ Y)
  · rw [principalExactRadical_le_iff,
      prop_biprod_iff_of_isExactThick E
        (exactRadicalClosure E (principalExactRadical E X ⊔ principalExactRadical E Y)) X Y]
    exact ⟨le_exactRadicalClosure E _ X (Or.inl (prop_principalExactRadical_self E X)),
      le_exactRadicalClosure E _ Y (Or.inr (prop_principalExactRadical_self E Y))⟩

/-- **Non-symmetric tensor intersection formula**: for any monoidal exact structure `E` (with no
symmetry or braiding assumption on `C`), `⟨X⟩ ⊓ ⟨Y⟩ = ⟨X ⊗ Y⟩`. -/
theorem principalExactRadical_inf [MonoidalPreadditive C] (E : ExactStructure C) [E.IsMonoidal]
    (X Y : C) :
    principalExactRadical E X ⊓ principalExactRadical E Y =
      principalExactRadical E (X ⊗ Y) := by
  refine le_antisymm ?_ ?_
  · rintro Z ⟨hZX, hZY⟩
    let P := principalExactRadical E (X ⊗ Y)
    have hX : (P.inverseImage (tensorRight Y)) X := prop_principalExactRadical_self E (X ⊗ Y)
    have hZY' : (P.inverseImage (tensorLeft Z)) Y := ((principalExactRadical_le_iff E).mpr hX) Z hZX
    have hZZ : P (Z ⊗ Z) := ((principalExactRadical_le_iff E).mpr hZY') Z hZY
    exact IsRadicalExactTensorIdeal.of_tensor_self (E := E) hZZ
  · rw [le_inf_iff, principalExactRadical_le_iff, principalExactRadical_le_iff]
    exact ⟨(principalExactRadical E X).prop_tensor_right (prop_principalExactRadical_self E X) Y,
      (principalExactRadical E Y).prop_tensor_left X (prop_principalExactRadical_self E Y)⟩

/-- Bundled **radical thick tensor ideal** of `(C, E)`. -/
structure RadicalExactTensorIdeal (E : ExactStructure C) where
  /-- The underlying object property on `C`. -/
  carrier : ObjectProperty C
  /-- Proof that `carrier` is a radical thick tensor ideal for `E`. -/
  isRadicalExactTensorIdeal : IsRadicalExactTensorIdeal E carrier

attribute [instance] RadicalExactTensorIdeal.isRadicalExactTensorIdeal

namespace RadicalExactTensorIdeal

variable {E : ExactStructure C}

/-- `SetLike` membership of objects of `C` in a `RadicalExactTensorIdeal E`. -/
instance instSetLike : SetLike (RadicalExactTensorIdeal E) C where
  coe I := {X : C | I.carrier X}
  coe_injective I J h := by cases I; cases J; congr 1; ext X; exact Set.ext_iff.mp h X

@[ext]
theorem ext {I J : RadicalExactTensorIdeal E} (h : ∀ X : C, X ∈ I ↔ X ∈ J) : I = J :=
  SetLike.ext h

@[simp, grind =]
theorem mem_carrier_iff (I : RadicalExactTensorIdeal E) (X : C) : I.carrier X ↔ X ∈ I := Iff.rfl

@[simp, grind =]
theorem mem_mk_iff (P : ObjectProperty C) (hP : IsRadicalExactTensorIdeal E P) (X : C) :
    X ∈ (⟨P, hP⟩ : RadicalExactTensorIdeal E) ↔ P X := Iff.rfl

/-- Complete lattice structure on `RadicalExactTensorIdeal E`, with intersections computed
pointwise and joins computed via `exactRadicalClosure E`. -/
instance instCompleteLattice : CompleteLattice (RadicalExactTensorIdeal E) where
  le I J := ∀ X : C, X ∈ I → X ∈ J
  lt I J := (∀ X : C, X ∈ I → X ∈ J) ∧ ¬ ∀ X : C, X ∈ J → X ∈ I
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ _ h := h₂ _ (h₁ _ h)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := ext fun X ↦ ⟨fun h ↦ h₁ X h, fun h ↦ h₂ X h⟩
  sup I J := ⟨exactRadicalClosure E (I.carrier ⊔ J.carrier),
    instIsRadicalExactTensorIdealClosure E _⟩
  le_sup_left I J X hX := le_exactRadicalClosure E (I.carrier ⊔ J.carrier) X (Or.inl hX)
  le_sup_right I J X hX := le_exactRadicalClosure E (I.carrier ⊔ J.carrier) X (Or.inr hX)
  sup_le _ _ K hIK hJK := by
    have : IsRadicalExactTensorIdeal E (fun X ↦ X ∈ K) := K.isRadicalExactTensorIdeal
    exact (exactRadicalClosure_le_iff E).mpr (sup_le (fun _ h ↦ hIK _ h) (fun _ h ↦ hJK _ h))
  inf I J := ⟨I.carrier ⊓ J.carrier,
    @instIsRadicalExactTensorIdealInf _ _ _ _ _ _ E I.carrier J.carrier
      I.isRadicalExactTensorIdeal J.isRadicalExactTensorIdeal⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ hIJ hIK _ h := ⟨hIJ _ h, hIK _ h⟩
  sSup S := ⟨exactRadicalClosure E (fun X ↦ ∃ I ∈ S, X ∈ I),
    instIsRadicalExactTensorIdealClosure E _⟩
  isLUB_sSup S :=
    { left := fun I hIS X hXI ↦ le_exactRadicalClosure E _ X ⟨I, hIS, hXI⟩
      right := fun J hSJ ↦ by
        have : IsRadicalExactTensorIdeal E (fun X ↦ X ∈ J) := J.isRadicalExactTensorIdeal
        exact (exactRadicalClosure_le_iff E).mpr fun _ ⟨_, hIS, hXI⟩ ↦ hSJ hIS _ hXI }
  sInf S :=
    ⟨⨅ I : S, I.1.carrier, by
      let _ : ∀ I : S, IsRadicalExactTensorIdeal E I.1.carrier := fun I ↦ I.1.2
      infer_instance⟩
  isGLB_sInf S :=
    { left := fun I hIS X hX ↦ by
        change (⨅ J : S, J.1.carrier) X at hX
        rw [iInf_apply, iInf_Prop_eq] at hX; exact hX ⟨I, hIS⟩
      right := fun _ hJS X hXJ ↦ by
        change (⨅ I : S, I.1.carrier) X
        rw [iInf_apply, iInf_Prop_eq]; exact fun I ↦ hJS I.2 _ hXJ }
  top := ⟨⊤, instIsRadicalExactTensorIdealTop E⟩
  le_top _ _ _ := trivial
  bot := ⟨exactRadicalClosure E ⊥, instIsRadicalExactTensorIdealClosure E ⊥⟩
  bot_le I := by
    have : IsRadicalExactTensorIdeal E (fun X ↦ X ∈ I) := I.isRadicalExactTensorIdeal
    exact (exactRadicalClosure_le_iff E).mpr bot_le

/-- The principal radical thick tensor ideal `⟨X⟩` as an element of `RadicalExactTensorIdeal E`. -/
def principal (E : ExactStructure C) (X : C) : RadicalExactTensorIdeal E :=
  ⟨principalExactRadical E X, instIsRadicalExactTensorIdealPrincipal E X⟩

/-- Definitional unfolding of `RadicalExactTensorIdeal.principal`. -/
theorem principal_def (E : ExactStructure C) (X : C) :
    (principal E X).carrier = principalExactRadical E X := rfl

@[simp, grind =]
theorem mem_principal_iff (X Y : C) : Y ∈ principal E X ↔ principalExactRadical E X Y := Iff.rfl

@[simp, grind =]
theorem carrier_le_carrier_iff {I J : RadicalExactTensorIdeal E} :
    I.carrier ≤ J.carrier ↔ I ≤ J := Iff.rfl

@[simp, grind =]
theorem carrier_top : (⊤ : RadicalExactTensorIdeal E).carrier = ⊤ := rfl

@[simp]
theorem mem_top (X : C) : X ∈ (⊤ : RadicalExactTensorIdeal E) := trivial

@[simp, grind =]
theorem carrier_inf (I J : RadicalExactTensorIdeal E) :
    (I ⊓ J).carrier = I.carrier ⊓ J.carrier := rfl

@[simp, grind =]
theorem mem_inf_iff (I J : RadicalExactTensorIdeal E) (X : C) :
    X ∈ I ⊓ J ↔ X ∈ I ∧ X ∈ J := Iff.rfl

@[simp, grind =]
theorem carrier_bot : (⊥ : RadicalExactTensorIdeal E).carrier = exactRadicalClosure E ⊥ := rfl

@[simp, grind =]
theorem carrier_sup (I J : RadicalExactTensorIdeal E) :
    (I ⊔ J).carrier = exactRadicalClosure E (I.carrier ⊔ J.carrier) := rfl

@[simp, grind =]
theorem principal_le_iff (X : C) (I : RadicalExactTensorIdeal E) :
    principal E X ≤ I ↔ X ∈ I := by
  rw [← carrier_le_carrier_iff, principal_def, principalExactRadical_le_iff, mem_carrier_iff]

@[simp, grind =]
theorem principal_zero : principal E (0 : C) = ⊥ :=
  le_antisymm ((principal_le_iff (0 : C) ⊥).mpr (⊥ : RadicalExactTensorIdeal E).carrier.prop_zero)
    bot_le

@[simp, grind =]
theorem principal_unit : principal E (𝟙_ C) = ⊤ :=
  ext fun X ↦ by
    rw [mem_principal_iff, principalExactRadical_unit]
    exact ⟨fun _ ↦ mem_top X, fun _ ↦ trivial⟩

@[simp, grind =]
theorem principal_biprod (X Y : C) :
    principal E (X ⊞ Y) = principal E X ⊔ principal E Y :=
  ext fun Z ↦ by
    rw [← mem_carrier_iff, ← mem_carrier_iff, carrier_sup, principal_def, principal_def,
      principal_def, exactRadicalClosure_sup_principalExactRadical]

@[simp, grind =]
theorem principal_tensor [MonoidalPreadditive C] [E.IsMonoidal] (X Y : C) :
    principal E (X ⊗ Y) = principal E X ⊓ principal E Y :=
  ext fun Z ↦ by
    rw [← mem_carrier_iff, ← mem_carrier_iff, carrier_inf, principal_def, principal_def,
      principal_def, principalExactRadical_inf]

end RadicalExactTensorIdeal

end RadicalExactTensorIdeal

/-! ### 3. The bounded distributive lattice `L(C, ⊗)`, ideal lattice, and Hochster support -/

section TensorExactLattice

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [MonoidalCategory C]

/-- Equivalence relation `X ≈ Y :↔ ⟨X⟩ = ⟨Y⟩` on objects of `C` identifying objects that generate
the same radical thick tensor ideal of `(C, E)`. -/
def tensorExactSetoid (E : ExactStructure C) : Setoid C where
  r X Y := principalExactRadical E X = principalExactRadical E Y
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Unfolding characterization of `tensorExactSetoid`. -/
theorem tensorExactSetoid_rel_iff (E : ExactStructure C) (X Y : C) :
    (tensorExactSetoid E).r X Y ↔ principalExactRadical E X = principalExactRadical E Y :=
  Iff.rfl

/-- The **tensor exact lattice** `L(C, ⊗)` of equivalence classes of objects of `C` having equal
principal radical thick tensor ideals for `E`. -/
def TensorExactLattice (E : ExactStructure C) : Type u :=
  Quotient (tensorExactSetoid E)

/-- The class `[X] ∈ L(C, ⊗)` of an object `X : C` in `TensorExactLattice E`. -/
def tensorExactClass (E : ExactStructure C) (X : C) : TensorExactLattice E :=
  Quotient.mk (tensorExactSetoid E) X

/-- Definitional unfolding of `tensorExactClass`. -/
theorem tensorExactClass_def (E : ExactStructure C) (X : C) :
    tensorExactClass E X = Quotient.mk (tensorExactSetoid E) X := rfl

/-- Induction principle on `TensorExactLattice E` keeping representatives in `tensorExactClass`
form. -/
theorem TensorExactLattice.ind {E : ExactStructure C} {P : TensorExactLattice E → Prop}
    (h : ∀ X : C, P (tensorExactClass E X)) (a : TensorExactLattice E) : P a :=
  Quotient.ind h a

@[simp, grind =]
theorem tensorExactClass_eq_iff {E : ExactStructure C} {X Y : C} :
    tensorExactClass E X = tensorExactClass E Y ↔
      principalExactRadical E X = principalExactRadical E Y :=
  Quotient.eq

/-- Isomorphic objects define equal classes in `TensorExactLattice E`. -/
theorem tensorExactClass_of_iso {E : ExactStructure C} {X Y : C} (e : X ≅ Y) :
    tensorExactClass E X = tensorExactClass E Y :=
  tensorExactClass_eq_iff.mpr (principalExactRadical_of_iso E e)

/-- The canonical injection `TensorExactLattice E → RadicalExactTensorIdeal E` sending `[X]` to
`⟨X⟩`. -/
def TensorExactLattice.toRadicalIdeal {E : ExactStructure C} :
    TensorExactLattice E → RadicalExactTensorIdeal E :=
  Quotient.lift (RadicalExactTensorIdeal.principal E) fun X Y (h : principalExactRadical E X = _) ↦
    RadicalExactTensorIdeal.ext fun Z ↦ by
      rw [RadicalExactTensorIdeal.mem_principal_iff, RadicalExactTensorIdeal.mem_principal_iff, h]

@[simp, grind =]
theorem TensorExactLattice.toRadicalIdeal_class (E : ExactStructure C) (X : C) :
    (tensorExactClass E X).toRadicalIdeal = RadicalExactTensorIdeal.principal E X := rfl

theorem TensorExactLattice.toRadicalIdeal_injective (E : ExactStructure C) :
    Function.Injective (TensorExactLattice.toRadicalIdeal (E := E)) := by
  refine TensorExactLattice.ind fun X ↦ TensorExactLattice.ind fun Y h ↦ ?_
  exact tensorExactClass_eq_iff.mpr (congrArg RadicalExactTensorIdeal.carrier h)

section MonoidalExact

variable [MonoidalPreadditive C] (E : ExactStructure C) [E.IsMonoidal]

/-- **Distributive lattice structure on `L(C, ⊗)`**: for any tensor exact category `(C, E, ⊗)`
(not necessarily symmetric), `TensorExactLattice E` is a distributive lattice with
`[X] ⊔ [Y] = [X ⊞ Y]` and `[X] ⊓ [Y] = [X ⊗ Y]`, where distributivity follows from
`X ⊗ (Y ⊞ Z) ≅ (X ⊗ Y) ⊞ (X ⊗ Z)` via additivity of `tensorLeft X`. -/
noncomputable instance instDistribLatticeTensorExactLattice :
    DistribLattice (TensorExactLattice E) :=
  let po : PartialOrder (TensorExactLattice E) :=
    PartialOrder.lift TensorExactLattice.toRadicalIdeal
      (TensorExactLattice.toRadicalIdeal_injective E)
  let lat : Lattice (TensorExactLattice E) :=
    { po with
      sup := Quotient.map₂ (fun X Y ↦ X ⊞ Y) fun X₁ X₂ hX Y₁ Y₂ hY ↦ by
        change principalExactRadical E (X₁ ⊞ Y₁) = principalExactRadical E (X₂ ⊞ Y₂)
        rw [← exactRadicalClosure_sup_principalExactRadical,
          ← exactRadicalClosure_sup_principalExactRadical]
        rw [show principalExactRadical E X₁ = principalExactRadical E X₂ from hX,
          show principalExactRadical E Y₁ = principalExactRadical E Y₂ from hY]
      le_sup_left := TensorExactLattice.ind fun X ↦ TensorExactLattice.ind fun Y ↦ by
        change RadicalExactTensorIdeal.principal E X ≤
          RadicalExactTensorIdeal.principal E (X ⊞ Y)
        rw [RadicalExactTensorIdeal.principal_biprod]; exact le_sup_left
      le_sup_right := TensorExactLattice.ind fun X ↦ TensorExactLattice.ind fun Y ↦ by
        change RadicalExactTensorIdeal.principal E Y ≤
          RadicalExactTensorIdeal.principal E (X ⊞ Y)
        rw [RadicalExactTensorIdeal.principal_biprod]; exact le_sup_right
      sup_le := TensorExactLattice.ind fun X ↦ TensorExactLattice.ind fun Y ↦
        TensorExactLattice.ind fun Z ha hb ↦ by
          change RadicalExactTensorIdeal.principal E (X ⊞ Y) ≤
            RadicalExactTensorIdeal.principal E Z
          rw [RadicalExactTensorIdeal.principal_biprod]; exact sup_le ha hb
      inf := Quotient.map₂ (fun X Y ↦ X ⊗ Y) fun X₁ X₂ hX Y₁ Y₂ hY ↦ by
        change principalExactRadical E (X₁ ⊗ Y₁) = principalExactRadical E (X₂ ⊗ Y₂)
        rw [← principalExactRadical_inf, ← principalExactRadical_inf]
        rw [show principalExactRadical E X₁ = principalExactRadical E X₂ from hX,
          show principalExactRadical E Y₁ = principalExactRadical E Y₂ from hY]
      inf_le_left := TensorExactLattice.ind fun X ↦ TensorExactLattice.ind fun Y ↦ by
        change RadicalExactTensorIdeal.principal E (X ⊗ Y) ≤
          RadicalExactTensorIdeal.principal E X
        rw [RadicalExactTensorIdeal.principal_tensor]; exact inf_le_left
      inf_le_right := TensorExactLattice.ind fun X ↦ TensorExactLattice.ind fun Y ↦ by
        change RadicalExactTensorIdeal.principal E (X ⊗ Y) ≤
          RadicalExactTensorIdeal.principal E Y
        rw [RadicalExactTensorIdeal.principal_tensor]; exact inf_le_right
      le_inf := TensorExactLattice.ind fun X ↦ TensorExactLattice.ind fun Y ↦
        TensorExactLattice.ind fun Z ha hb ↦ by
          change RadicalExactTensorIdeal.principal E X ≤
            RadicalExactTensorIdeal.principal E (Y ⊗ Z)
          rw [RadicalExactTensorIdeal.principal_tensor]; exact le_inf ha hb }
  @DistribLattice.ofInfSupLe (TensorExactLattice E) lat
    (TensorExactLattice.ind fun X ↦ TensorExactLattice.ind fun Y ↦
      TensorExactLattice.ind fun Z ↦ by
        have _ : PreservesBinaryBiproduct Y Z (tensorLeft X) :=
          preservesBinaryBiproduct_of_preservesBiproduct (tensorLeft X) Y Z
        exact (tensorExactClass_of_iso ((tensorLeft X).mapBiprod Y Z)).le)

/-- **Bounded order structure on `L(C, ⊗)`** with `⊥ = [0]` and `⊤ = [𝟙_ C]`. -/
noncomputable instance instBoundedOrderTensorExactLattice :
    BoundedOrder (TensorExactLattice E) where
  top := tensorExactClass E (𝟙_ C)
  le_top a := by
    change a.toRadicalIdeal ≤ (tensorExactClass E (𝟙_ C)).toRadicalIdeal
    rw [TensorExactLattice.toRadicalIdeal_class, RadicalExactTensorIdeal.principal_unit]
    exact le_top
  bot := tensorExactClass E (0 : C)
  bot_le a := by
    change (tensorExactClass E (0 : C)).toRadicalIdeal ≤ a.toRadicalIdeal
    rw [TensorExactLattice.toRadicalIdeal_class, RadicalExactTensorIdeal.principal_zero]
    exact bot_le

@[simp, grind =]
theorem tensorExactClass_le_iff {X Y : C} :
    tensorExactClass E X ≤ tensorExactClass E Y ↔
      principalExactRadical E X ≤ principalExactRadical E Y := by
  change RadicalExactTensorIdeal.principal E X ≤ RadicalExactTensorIdeal.principal E Y ↔ _
  rw [← RadicalExactTensorIdeal.carrier_le_carrier_iff]; rfl

@[simp, grind =]
theorem tensorExactClass_biprod (X Y : C) :
    tensorExactClass E (X ⊞ Y) = tensorExactClass E X ⊔ tensorExactClass E Y := rfl

@[simp, grind =]
theorem tensorExactClass_tensor (X Y : C) :
    tensorExactClass E (X ⊗ Y) = tensorExactClass E X ⊓ tensorExactClass E Y := rfl

@[simp, grind =]
theorem tensorExactClass_zero : tensorExactClass E (0 : C) = ⊥ := rfl

@[simp, grind =]
theorem tensorExactClass_unit : tensorExactClass E (𝟙_ C) = ⊤ := rfl

/-- For any order ideal `J : Order.Ideal (TensorExactLattice E)`, its preimage
`{X : C | [X] ∈ J}` is a radical thick tensor ideal of `(C, E)`. -/
theorem isRadicalExactTensorIdeal_preimage_tensorExactClass
    (J : Order.Ideal (TensorExactLattice E)) :
    IsRadicalExactTensorIdeal E (fun X : C ↦ tensorExactClass E X ∈ J) := by
  have hThick : IsExactThick E (fun X : C ↦ tensorExactClass E X ∈ J) :=
    IsExactThick.mk'
      ⟨0, isZero_zero C, by
        rw [tensorExactClass_zero]; exact J.bot_mem⟩
      ⟨fun {X Y} r hY ↦ J.lower ((tensorExactClass_le_iff E).mpr <|
        (principalExactRadical_le_iff E).mpr <|
          (principalExactRadical E Y).prop_of_retract r (prop_principalExactRadical_self E Y)) hY⟩
      (fun {S} hS h₁ h₃ ↦ by
        have h13 : tensorExactClass E (S.X₁ ⊞ S.X₃) ∈ J := by
          rw [tensorExactClass_biprod]; exact J.sup_mem h₁ h₃
        have hmem := (prop_biprod_iff_of_isExactThick E
          (principalExactRadical E (S.X₁ ⊞ S.X₃)) S.X₁ S.X₃).mp
          (prop_principalExactRadical_self E (S.X₁ ⊞ S.X₃))
        have h₂ := IsLiteralTwoOutOfThreeAdditive.prop_X₂ (E := E) hS hmem.1 hmem.2
        exact J.lower ((tensorExactClass_le_iff E).mpr ((principalExactRadical_le_iff E).mpr h₂))
          h13)
      (fun {S} hS h₂ h₃ ↦ by
        have h23 : tensorExactClass E (S.X₂ ⊞ S.X₃) ∈ J := by
          rw [tensorExactClass_biprod]; exact J.sup_mem h₂ h₃
        have hmem := (prop_biprod_iff_of_isExactThick E
          (principalExactRadical E (S.X₂ ⊞ S.X₃)) S.X₂ S.X₃).mp
          (prop_principalExactRadical_self E (S.X₂ ⊞ S.X₃))
        have h₁ := IsLiteralTwoOutOfThreeAdditive.prop_X₁ (E := E) hS hmem.1 hmem.2
        exact J.lower ((tensorExactClass_le_iff E).mpr ((principalExactRadical_le_iff E).mpr h₁))
          h23)
      (fun {S} hS h₁ h₂ ↦ by
        have h12 : tensorExactClass E (S.X₁ ⊞ S.X₂) ∈ J := by
          rw [tensorExactClass_biprod]; exact J.sup_mem h₁ h₂
        have hmem := (prop_biprod_iff_of_isExactThick E
          (principalExactRadical E (S.X₁ ⊞ S.X₂)) S.X₁ S.X₂).mp
          (prop_principalExactRadical_self E (S.X₁ ⊞ S.X₂))
        have h₃ := IsLiteralTwoOutOfThreeAdditive.prop_X₃ (E := E) hS hmem.1 hmem.2
        exact J.lower ((tensorExactClass_le_iff E).mpr ((principalExactRadical_le_iff E).mpr h₃))
          h12)
  exact
    { toIsExactThick := hThick
      toIsTensorIdeal :=
        { toIsLeftTensorIdeal :=
            { toTensorLE :=
                { prop_tensor := fun X Y _ hY ↦ by
                    rw [tensorExactClass_tensor]; exact J.lower inf_le_right hY } }
          toIsRightTensorIdeal :=
            { toTensorLE :=
                { prop_tensor := fun X Y hX _ ↦ by
                    rw [tensorExactClass_tensor]; exact J.lower inf_le_left hX } } }
      of_tensor_self := fun {X} hX ↦ by
        change tensorExactClass E (X ⊗ X) ∈ J at hX
        rwa [tensorExactClass_tensor, inf_idem] at hX }

/-- **Ideal-lattice identification for tensor exact categories**: for any tensor exact category
`(C, E, ⊗)` (not necessarily symmetric), `RadicalExactTensorIdeal E` is canonically
order-isomorphic to `Order.Ideal (TensorExactLattice E)`. -/
noncomputable def radicalExactTensorIdealOrderIsoIdeal :
    RadicalExactTensorIdeal E ≃o Order.Ideal (TensorExactLattice E) :=
  let f : RadicalExactTensorIdeal E →o Order.Ideal (TensorExactLattice E) :=
    { toFun := fun I ↦
        { carrier := {a : TensorExactLattice E | a.toRadicalIdeal ≤ I}
          lower' := fun b a hab hb ↦
            le_trans (show a.toRadicalIdeal ≤ b.toRadicalIdeal from hab) hb
          nonempty' := ⟨⊥, by
            change (tensorExactClass E (0 : C)).toRadicalIdeal ≤ I
            rw [TensorExactLattice.toRadicalIdeal_class, RadicalExactTensorIdeal.principal_zero]
            exact bot_le⟩
          directed' := TensorExactLattice.ind fun X ha ↦ TensorExactLattice.ind fun Y hb ↦
            ⟨tensorExactClass E (X ⊞ Y), by
              change (tensorExactClass E (X ⊞ Y)).toRadicalIdeal ≤ I
              rw [TensorExactLattice.toRadicalIdeal_class, RadicalExactTensorIdeal.principal_biprod]
              exact sup_le ha hb,
              by rw [tensorExactClass_biprod]; exact le_sup_left,
              by rw [tensorExactClass_biprod]; exact le_sup_right⟩ }
      monotone' := fun _ _ h _ ha ↦ le_trans ha h }
  let g : Order.Ideal (TensorExactLattice E) →o RadicalExactTensorIdeal E :=
    { toFun := fun J ↦
        ⟨fun X : C ↦ tensorExactClass E X ∈ J,
          isRadicalExactTensorIdeal_preimage_tensorExactClass E J⟩
      monotone' := fun _ _ h _ hX ↦ h hX }
  OrderIso.ofHomInv f g
    (OrderHom.ext (f.comp g) OrderHom.id (funext fun J ↦ SetLike.ext fun a ↦
      TensorExactLattice.ind (P := fun a ↦ a ∈ (f.comp g) J ↔ a ∈ OrderHom.id J) (fun X ↦ by
        change (tensorExactClass E X).toRadicalIdeal ≤
          (⟨fun Y : C ↦ tensorExactClass E Y ∈ J,
            isRadicalExactTensorIdeal_preimage_tensorExactClass E J⟩ :
            RadicalExactTensorIdeal E) ↔
          tensorExactClass E X ∈ J
        rw [TensorExactLattice.toRadicalIdeal_class, RadicalExactTensorIdeal.principal_le_iff]
        rfl) a))
    (OrderHom.ext (g.comp f) OrderHom.id (funext fun I ↦ RadicalExactTensorIdeal.ext fun X ↦ by
      change (tensorExactClass E X).toRadicalIdeal ≤ I ↔ X ∈ I
      rw [TensorExactLattice.toRadicalIdeal_class, RadicalExactTensorIdeal.principal_le_iff]))

/-- Definitional characterization of `radicalExactTensorIdealOrderIsoIdeal`. -/
theorem radicalExactTensorIdealOrderIsoIdeal_def (I : RadicalExactTensorIdeal E) :
    (radicalExactTensorIdealOrderIsoIdeal E I : Set (TensorExactLattice E)) =
      {a : TensorExactLattice E | a.toRadicalIdeal ≤ I} := rfl

@[simp, grind =]
theorem mem_radicalExactTensorIdealOrderIsoIdeal_class_iff (I : RadicalExactTensorIdeal E)
    (X : C) : tensorExactClass E X ∈ radicalExactTensorIdealOrderIsoIdeal E I ↔ X ∈ I := by
  change (tensorExactClass E X).toRadicalIdeal ≤ I ↔ X ∈ I
  rw [TensorExactLattice.toRadicalIdeal_class, RadicalExactTensorIdeal.principal_le_iff]

@[simp, grind =]
theorem mem_radicalExactTensorIdealOrderIsoIdeal_symm_iff
    (J : Order.Ideal (TensorExactLattice E)) (X : C) :
    X ∈ (radicalExactTensorIdealOrderIsoIdeal E).symm J ↔ tensorExactClass E X ∈ J := Iff.rfl

private theorem isCompactElement_of_orderIso {α β : Type*} [Preorder α] [Preorder β]
    (e : α ≃o β) {k : α} (hk : IsCompactElement (e k)) : IsCompactElement k := by
  intro D u hne hdir hlub hku
  have hlub' : IsLUB (e '' D) (e u) :=
    ⟨by rintro _ ⟨d, hd, rfl⟩; exact e.monotone (hlub.1 hd),
      fun b hb ↦ (e.le_symm_apply).mp (hlub.2 fun d hd ↦ (e.le_symm_apply).mpr (hb ⟨d, hd, rfl⟩))⟩
  have hdir' : DirectedOn (· ≤ ·) (e '' D) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
    exact ⟨e z, ⟨z, hz, rfl⟩, e.monotone hxz, e.monotone hyz⟩
  obtain ⟨_, ⟨d, hd, rfl⟩, hkd⟩ := hk (e '' D) (e u) (hne.image e) hdir' hlub' (e.monotone hku)
  exact ⟨d, hd, e.map_rel_iff.mp hkd⟩

/-- **Frame structure on `RadicalExactTensorIdeal E`**. -/
noncomputable instance instFrameRadicalExactTensorIdeal :
    Order.Frame (RadicalExactTensorIdeal E) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun I 𝒮 ↦ by
        let e := radicalExactTensorIdealOrderIsoIdeal E
        rw [← e.map_rel_iff, e.map_inf, e.map_sSup, inf_iSup_eq]
        refine iSup_le fun J ↦ ?_
        rw [inf_iSup_eq]
        exact iSup_le fun hJ ↦ by
          rw [← e.map_inf]
          exact e.monotone (le_biSup (fun M ↦ I ⊓ M) hJ) }

/-- **Coherent frame structure on `RadicalExactTensorIdeal E`**. -/
instance instIsCoherentFrameRadicalExactTensorIdeal :
    Order.IsCoherentFrame (RadicalExactTensorIdeal E) := by
  let e := radicalExactTensorIdealOrderIsoIdeal E
  refine
    { exists_isLUB := fun I ↦ ?_
      isCompactElement_top := isCompactElement_of_orderIso e
        (by rw [map_top]; exact Order.IsCoherentFrame.isCompactElement_top)
      isCompactElement_inf := fun a b ha hb ↦ isCompactElement_of_orderIso e
        (by
          rw [e.map_inf]
          exact Order.IsCoherentFrame.isCompactElement_inf
            (isCompactElement_of_orderIso e.symm (by simpa using ha))
            (isCompactElement_of_orderIso e.symm (by simpa using hb))) }
  obtain ⟨T, hTcomp, hTlub⟩ := IsCompactlyGenerated.exists_isLUB (e I)
  refine ⟨e.symm '' T, fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ isCompactElement_of_orderIso e
      (by simpa using hTcomp t ht),
    ⟨fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ (e.symm_apply_le).mpr (hTlub.1 ht),
      fun J hJ ↦ e.map_rel_iff.mp (hTlub.2 fun t ht ↦ (e.symm_apply_le).mp (hJ ⟨t, ht, rfl⟩))⟩⟩

/-- The **open support** `supp(X) ∈ Ω(Spc(L(C, ⊗))^\vee)` of an object `X : C` in the Hochster dual
of `TensorExactLattice E`. -/
noncomputable def tensorExactSupport (X : C) :
    TopologicalSpace.Opens (HochsterDual (TensorExactLattice E)) :=
  HochsterDual.suppOpensHom (TensorExactLattice E) (tensorExactClass E X)

/-- Definitional unfolding of `tensorExactSupport`. -/
theorem tensorExactSupport_def (X : C) :
    tensorExactSupport E X =
      HochsterDual.suppOpensHom (TensorExactLattice E) (tensorExactClass E X) := rfl

@[simp, grind =]
theorem mem_tensorExactSupport_iff
    (X : C) (P : HochsterDual (TensorExactLattice E)) :
    P ∈ tensorExactSupport E X ↔ tensorExactClass E X ∉ P.toPrime.toIdeal := Iff.rfl

/-- **Support classification of radical thick tensor ideals**: taking an ideal to the union of the
supports of its objects yields an order isomorphism between `RadicalExactTensorIdeal E` and
`Ω(Spc(L(C, ⊗))^\vee)`. -/
noncomputable def radicalExactTensorIdealOrderIsoOpens :
    RadicalExactTensorIdeal E ≃o
      TopologicalSpace.Opens (HochsterDual (TensorExactLattice E)) :=
  let L := TensorExactLattice E
  let hHomeo := hochsterDualHomeomorphJPrimeFilter L
  let eOpens : TopologicalSpace.Opens (Order.JPrimeFilter (Order.finiteSupTopology L)) ≃o
      TopologicalSpace.Opens (HochsterDual L) :=
    { toFun := fun U ↦ ⟨hHomeo ⁻¹' (U : Set _), U.isOpen.preimage hHomeo.continuous⟩
      invFun := fun V ↦ ⟨hHomeo.symm ⁻¹' (V : Set _), V.isOpen.preimage hHomeo.continuous_symm⟩
      left_inv := fun U ↦ by ext P; simp
      right_inv := fun V ↦ by ext Q; simp
      map_rel_iff' := fun {U₁ U₂} ↦
        ⟨fun h P hP ↦ by have := @h (hHomeo.symm P) (by simpa using hP); simpa using this,
          fun h _ hQ ↦ h hQ⟩ }
  ((radicalExactTensorIdealOrderIsoIdeal E).trans
    (Order.JIdeal.orderIsoIdealFiniteSup L).symm).trans
    ((Order.JIdeal.orderIsoOpens Order.isFiniteCover_finiteSupTopology).trans eOpens)

/-- Explicit support formula: every radical thick tensor ideal `I` maps to
`⨆ X ∈ I, tensorExactSupport E X`. -/
@[simp]
theorem radicalExactTensorIdealOrderIsoOpens_apply (I : RadicalExactTensorIdeal E) :
    radicalExactTensorIdealOrderIsoOpens E I =
      ⨆ (X : C) (_ : X ∈ I), tensorExactSupport E X := by
  ext Q
  simp only [SetLike.mem_coe, TopologicalSpace.Opens.mem_iSup, mem_tensorExactSupport_iff]
  change hochsterDualHomeomorphJPrimeFilter (TensorExactLattice E) Q ∈
      ((Order.JIdeal.orderIsoOpens Order.isFiniteCover_finiteSupTopology
        ((Order.JIdeal.orderIsoIdealFiniteSup (TensorExactLattice E)).symm
          (radicalExactTensorIdealOrderIsoIdeal E I)) : TopologicalSpace.Opens _) : Set _) ↔
    ∃ X : C, ∃ (_ : X ∈ I), tensorExactClass E X ∉ Q.toPrime.toIdeal
  rw [Order.JIdeal.coe_orderIsoOpens_apply, Order.JPrimeFilter.mem_openOfJIdeal]
  refine ⟨fun ⟨a, haI, haQ⟩ ↦ ?_, fun ⟨X, hXI, hXQ⟩ ↦ ⟨tensorExactClass E X, ?_, ?_⟩⟩
  · revert a; refine TensorExactLattice.ind fun X haI haQ ↦ ?_
    rw [Order.JIdeal.mem_orderIsoIdealFiniteSup_symm_iff,
      mem_radicalExactTensorIdealOrderIsoIdeal_class_iff] at haI
    rw [mem_hochsterDualHomeomorphJPrimeFilter_iff] at haQ
    exact ⟨X, haI, haQ⟩
  · rwa [Order.JIdeal.mem_orderIsoIdealFiniteSup_symm_iff,
      mem_radicalExactTensorIdealOrderIsoIdeal_class_iff]
  · rwa [mem_hochsterDualHomeomorphJPrimeFilter_iff]

end MonoidalExact

end TensorExactLattice

/-! ### 4. Modular group representation instantiation (`FDRep k G` and `ModF2C2`) -/

section ModularRepresentationExample

/-- For every field `k` and monoid `G` (across arbitrary universes `u, v`), the canonical abelian
exact structure on `FDRep.{u, v} k G` is a monoidal exact structure. -/
noncomputable scoped instance instIsMonoidalAbelianFDRep
    {k : Type u} {G : Type v} [Field k] [Monoid G] :
    (ExactStructure.abelian (FDRep.{u, v} k G)).IsMonoidal := by
  let _ : RigidCategory (FGModuleCat.{u} k) := BraidedCategory.rigidCategoryOfRightRigidCategory
  let U : FDRep.{u, v} k G ⥤ FGModuleCat.{u} k := Action.forget (FGModuleCat.{u} k) G
  have hU_ex := ExactStructure.isConflationExact_abelian U
  have hU_refl := ExactStructure.reflectsConflations_abelian_of_faithful U
  refine { isConflationExact_tensorLeft := fun X ↦ ⟨fun {S} hS ↦ ?_⟩
           isConflationExact_tensorRight := fun X ↦ ⟨fun {S} hS ↦ ?_⟩ }
  · have : (tensorLeft X.V).IsRightAdjoint := TauCeti.isRightAdjoint_tensorLeft X.V
    have : (tensorLeft X.V).IsLeftAdjoint := TauCeti.isLeftAdjoint_tensorLeft X.V
    apply hU_refl.reflects_conflation
    change (ExactStructure.abelian _).Conflation ((S.map U).map (tensorLeft X.V))
    exact (ExactStructure.isConflationExact_abelian (tensorLeft X.V)).map_conflation
      (hU_ex.map_conflation hS)
  · have : (tensorRight X.V).IsLeftAdjoint := TauCeti.isLeftAdjoint_tensorRight X.V
    have : (tensorRight X.V).IsRightAdjoint := TauCeti.isRightAdjoint_tensorRight X.V
    apply hU_refl.reflects_conflation
    change (ExactStructure.abelian _).Conflation ((S.map U).map (tensorRight X.V))
    exact (ExactStructure.isConflationExact_abelian (tensorRight X.V)).map_conflation
      (hU_ex.map_conflation hS)

/-- For any finite group `G` over any field `k`, the projective objects of `FDRep k G` form a thick
subcategory of `ExactStructure.abelian (FDRep k G)` because `FDRep k G` is Frobenius. -/
theorem isExactThick_projective_fdRep {k : Type u} {G : Type v} [Field k] [Group G] [Finite G] :
    IsExactThick (ExactStructure.abelian (FDRep.{u, v} k G)) (fun V ↦ Projective V) :=
  IsExactThick.mk'
    ⟨0, isZero_zero _, ⟨fun f _ _ ↦ ⟨0, by simp [(isZero_zero _).eq_of_src f 0]⟩⟩⟩
    ⟨fun r hY ↦ by let _ := hY; exact r.projective⟩
    (fun {S} hS h₁ h₃ ↦ by
      rw [ExactStructure.abelian_conflation] at hS
      let _ := h₁; let _ := h₃
      exact Projective.of_iso hS.splittingOfProjective.isoBinaryBiproduct.symm inferInstance)
    (fun {S} hS h₂ h₃ ↦ by
      rw [ExactStructure.abelian_conflation] at hS
      let _ := h₂; let _ := h₃; let sp := hS.splittingOfProjective
      exact Retract.projective ⟨S.f, sp.r, sp.f_r⟩)
    (fun {S} hS h₁ h₂ ↦ by
      rw [ExactStructure.abelian_conflation] at hS
      let _ := h₂; have _ : Injective S.X₁ := (FDRep.projective_iff_injective S.X₁).mp h₁
      let sp := hS.splittingOfInjective
      exact Retract.projective ⟨sp.s, S.g, sp.s_g⟩)

/-- For any group `G` over any field `k`, the projective objects of `FDRep k G` form a two-sided
tensor ideal by rigidity of `FDRep k G`. -/
theorem isTensorIdeal_projective_fdRep {k : Type u} {G : Type v} [Field k] [Group G] :
    ObjectProperty.IsTensorIdeal (C := FDRep.{u, v} k G) (fun V ↦ Projective V) where
  toIsLeftTensorIdeal :=
    { toTensorLE :=
        { prop_tensor := fun X P _ hP ↦ by
            let _ := hP; exact PaperLib.CategoryTheory.projective_tensorObj_left X P } }
  toIsRightTensorIdeal :=
    { toTensorLE :=
        { prop_tensor := fun P X hP _ ↦ by
            let _ := hP; exact PaperLib.CategoryTheory.projective_tensorObj_right P X } }

/-- The modular group representation category `mod 𝔽₂[C₂]` of finite-dimensional `𝔽₂`-linear
representations of `C₂ = Multiplicative (ZMod 2)`. -/
abbrev ModF2C2 : Type 1 := FDRep.{0, 0} (ZMod 2) (Multiplicative (ZMod 2))

/-- The object property of projective representations in `ModF2C2`. -/
def projIdealF2C2 : ObjectProperty ModF2C2 := fun V ↦ Projective V

/-- Definitional unfolding of `projIdealF2C2`. -/
theorem projIdealF2C2_def : projIdealF2C2 = fun V : ModF2C2 ↦ Projective V := rfl

@[simp, grind =]
theorem projIdealF2C2_iff (V : ModF2C2) : projIdealF2C2 V ↔ Projective V := Iff.rfl

private def genC2 : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)

private theorem genC2_mul_self : genC2 * genC2 = 1 := by
  change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd (0 : ZMod 2)
  congr 1

private theorem zmod_two_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by rw [one_smul]
    _ = ((1 : ZMod 2) + 1) • x := (add_smul _ _ _).symm
    _ = 0 := by rw [(by decide : (1 : ZMod 2) + 1 = 0), zero_smul]

private theorem zmod_two_neg_eq_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    -x = x := neg_eq_iff_add_eq_zero.mpr (zmod_two_add_self x)

private noncomputable def nilpOp (V : ModF2C2) : V →ₗ[ZMod 2] V := V.ρ genC2 - LinearMap.id

private theorem nilpOp_apply (V : ModF2C2) (x : V) : nilpOp V x = V.ρ genC2 x - x := rfl

private theorem nilpOp_comp_self (V : ModF2C2) (x : V) : nilpOp V (nilpOp V x) = 0 := by
  rw [nilpOp_apply, nilpOp_apply, map_sub]
  have hgg : V.ρ genC2 (V.ρ genC2 x) = x := by
    rw [← mul_apply_eq_comp, ← map_mul, genC2_mul_self, map_one, one_apply_eq_self]
  rw [hgg, show (x - V.ρ genC2 x) - (V.ρ genC2 x - x) =
    (x + x) - (V.ρ genC2 x + V.ρ genC2 x) by abel, zmod_two_add_self, zmod_two_add_self, sub_zero]

private theorem ker_nilpOp_le_range_of_projective {W : ModF2C2} (hW : Projective W) :
    LinearMap.ker (nilpOp W) ≤ LinearMap.range (nilpOp W) := by
  have _ : Injective W := (FDRep.projective_iff_injective W).mp hW
  intro x hx
  rw [LinearMap.mem_ker, nilpOp_apply, sub_eq_zero] at hx
  let swapLin : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    (LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap
  let ρSwap : Representation (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2 × ZMod 2) :=
    { toFun := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else swapLin
      map_one' := rfl
      map_mul' := fun a b ↦ by
        apply LinearMap.ext; rintro ⟨u, v⟩
        change (if Multiplicative.toAdd a + Multiplicative.toAdd b = 0 then (1 : _ →ₗ[_] _)
            else swapLin) (u, v) =
          (if Multiplicative.toAdd a = 0 then (1 : _ →ₗ[_] _) else swapLin)
            ((if Multiplicative.toAdd b = 0 then (1 : _ →ₗ[_] _) else swapLin) (u, v))
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd a) with ha | ha <;>
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd b) with hb | hb
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb, (by decide : (1 : ZMod 2) + 1 = 0), (by decide : (1 : ZMod 2) ≠ 0),
            swapLin] }
  let diagLin : ZMod 2 →ₗ[ZMod 2] ZMod 2 × ZMod 2 := LinearMap.prod LinearMap.id LinearMap.id
  let ι : (𝟙_ ModF2C2 : ModF2C2) ⟶ FDRep.of ρSwap :=
    { hom := FGModuleCat.ofHom diagLin
      comm := fun g ↦ by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro r
        change diagLin r = (if Multiplicative.toAdd g = 0 then (1 : _ →ₗ[_] _) else swapLin)
          (diagLin r)
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd g) with hg | hg <;>
          simp [hg, (by decide : (1 : ZMod 2) ≠ 0), swapLin, diagLin] }
  have hMonoMod : Mono ((forget₂ (FGModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).map ι.hom) :=
    (ModuleCat.mono_iff_injective _).mpr fun _ _ hr ↦ (Prod.ext_iff.mp hr).1
  have hMonoFG := (forget₂ (FGModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).mono_of_mono_map hMonoMod
  have _ : Mono ι :=
    (Action.forget (FGModuleCat (ZMod 2)) (Multiplicative (ZMod 2))).mono_of_mono_map hMonoFG
  let fx : (𝟙_ ModF2C2 : ModF2C2) ⟶ W :=
    { hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) W x)
      comm := fun g ↦ by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro r
        change r • x = W.ρ g (r • x); rw [map_smul]
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd g) with hg | hg
        · rw [show g = 1 from Multiplicative.toAdd.injective hg, map_one]; rfl
        · rw [show g = genC2 from Multiplicative.toAdd.injective hg, hx] }
  obtain ⟨h, hh⟩ := Injective.factors fx ι
  let y : W := h.hom.hom.hom ((1 : ZMod 2), (0 : ZMod 2))
  refine ⟨y, ?_⟩
  have h01 : h.hom.hom.hom ((0 : ZMod 2), (1 : ZMod 2)) = W.ρ genC2 y := by
    have hcomm := LinearMap.congr_fun (FDRep.hom_hom_hom_comm h genC2) (1, 0)
    change h.hom.hom.hom (ρSwap genC2 (1, 0)) = W.ρ genC2 y at hcomm
    have hswap : ρSwap genC2 (1, 0) = (0, 1) := by
      change (if (1 : ZMod 2) = 0 then (1 : _ →ₗ[_] _) else swapLin) (1, 0) = (0, 1)
      simp [(by decide : (1 : ZMod 2) ≠ 0), swapLin]
    rwa [hswap] at hcomm
  have h11 : h.hom.hom.hom ((1 : ZMod 2), (1 : ZMod 2)) = x := by
    have heval := congrArg (fun φ : (𝟙_ ModF2C2 : ModF2C2) ⟶ W ↦ φ.hom.hom.hom (1 : ZMod 2)) hh
    change h.hom.hom.hom (diagLin 1) = (1 : ZMod 2) • x at heval
    simpa [diagLin] using heval
  rw [nilpOp_apply, sub_eq_add_neg, zmod_two_neg_eq_self, add_comm, ← h01, ← map_add,
    show ((1 : ZMod 2), (0 : ZMod 2)) + (0, 1) = (1, 1) by ext <;> decide, h11]

private theorem projective_of_ker_nilpOp_le_range {V : ModF2C2}
    (hker : LinearMap.ker (nilpOp V) ≤ LinearMap.range (nilpOp V)) : Projective V := by
  let P : ModF2C2 := Projective.over V
  let p : P ⟶ V := Projective.π V
  let _ : Epi p.hom :=
    (Action.forget (FGModuleCat (ZMod 2)) (Multiplicative (ZMod 2))).map_epi p
  have hEpiMod : Epi ((forget₂ (FGModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).map p.hom) :=
    (forget₂ (FGModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).map_epi p.hom
  obtain ⟨σ₀, hσ₀⟩ := p.hom.hom.hom.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp hEpiMod))
  obtain ⟨τ, hτ⟩ := (nilpOp V).rangeRestrict.exists_rightInverse_of_surjective
    (nilpOp V).range_rangeRestrict
  have hτ_apply : ∀ w : LinearMap.range (nilpOp V), nilpOp V (τ w) = (w : V) := fun w ↦
    congrArg Subtype.val (LinearMap.congr_fun hτ w)
  let u : V →ₗ[ZMod 2] V := LinearMap.id - τ ∘ₗ (nilpOp V).rangeRestrict
  let u' : V →ₗ[ZMod 2] LinearMap.range (nilpOp V) :=
    u.codRestrict (LinearMap.range (nilpOp V)) fun x ↦ hker <| by
      rw [LinearMap.mem_ker]; change nilpOp V (x - τ ((nilpOp V).rangeRestrict x)) = 0
      rw [map_sub, hτ_apply]; exact sub_self _
  let sLin : V →ₗ[ZMod 2] P :=
    (σ₀ ∘ₗ τ) ∘ₗ (nilpOp V).rangeRestrict + nilpOp P ∘ₗ (σ₀ ∘ₗ τ) ∘ₗ u'
  have hp_sec : p.hom.hom.hom ∘ₗ sLin = LinearMap.id := by
    ext x
    simp only [sLin, LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.id_apply]
    have hpσ : ∀ z : V, p.hom.hom.hom (σ₀ z) = z := LinearMap.congr_fun hσ₀
    have hc := LinearMap.congr_fun (FDRep.hom_hom_hom_comm p genC2) (σ₀ (τ (u' x)))
    have hpD : p.hom.hom.hom (nilpOp P (σ₀ (τ (u' x)))) = nilpOp V (τ (u' x)) := by
      change p.hom.hom.hom (P.ρ genC2 (σ₀ (τ (u' x))) - σ₀ (τ (u' x))) =
        V.ρ genC2 (τ (u' x)) - τ (u' x)
      rw [map_sub]; simp only [LinearMap.comp_apply] at hc
      rw [hc, hpσ]
    rw [hpσ, hpD, hτ_apply]
    change τ ((nilpOp V).rangeRestrict x) + (x - τ ((nilpOp V).rangeRestrict x)) = x; abel
  have hs_comm_D : ∀ x : V, sLin (nilpOp V x) = nilpOp P (sLin x) := fun x ↦ by
    have hDD0 : (nilpOp V).rangeRestrict (nilpOp V x) = 0 := Subtype.ext (nilpOp_comp_self V x)
    have hu'D : u' (nilpOp V x) = (nilpOp V).rangeRestrict x := Subtype.ext <| by
      change nilpOp V x - τ ((nilpOp V).rangeRestrict (nilpOp V x)) = nilpOp V x
      rw [hDD0, map_zero, sub_zero]
    simp only [sLin, LinearMap.add_apply, LinearMap.comp_apply, hDD0, map_zero, zero_add, hu'D,
      map_add, nilpOp_comp_self, add_zero]
  let s : V ⟶ P :=
    { hom := FGModuleCat.ofHom sLin
      comm := fun g ↦ by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
        change sLin (V.ρ g x) = P.ρ g (sLin x)
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd g) with hg | hg
        · rw [show g = 1 from Multiplicative.toAdd.injective hg, map_one]; simp
        · rw [show g = genC2 from Multiplicative.toAdd.injective hg]
          have hD := hs_comm_D x
          rwa [nilpOp_apply, map_sub, nilpOp_apply, sub_left_inj] at hD }
  exact Retract.projective ⟨s, p, Action.Hom.ext (FGModuleCat.hom_ext hp_sec)⟩

/-- **Primality of the projective ideal in `ModF2C2`**: if `V ⊗ W` is projective in `ModF2C2`,
then either `V` is projective or `W` is projective. -/
theorem projective_or_projective_of_tensor_modF2C2 {V W : ModF2C2} (hVW : Projective (V ⊗ W)) :
    Projective V ∨ Projective W := by
  by_contra! hnot
  obtain ⟨v, hvK, hvR⟩ := Set.not_subset.mp (mt projective_of_ker_nilpOp_le_range hnot.1)
  obtain ⟨w, hwK, hwR⟩ := Set.not_subset.mp (mt projective_of_ker_nilpOp_le_range hnot.2)
  obtain ⟨φ, hφv, hφR⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hvR inferInstance
  obtain ⟨ψ, hψw, hψR⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hwR inferInstance
  have hφ_inv : ∀ x : V, φ (V.ρ genC2 x) = φ x := fun x ↦ sub_eq_zero.mp <| by
    rw [← map_sub, ← nilpOp_apply, ← Submodule.mem_bot (R := ZMod 2), ← hφR]
    exact ⟨nilpOp V x, ⟨x, rfl⟩, rfl⟩
  have hψ_inv : ∀ y : W, ψ (W.ρ genC2 y) = ψ y := fun y ↦ sub_eq_zero.mp <| by
    rw [← map_sub, ← nilpOp_apply, ← Submodule.mem_bot (R := ZMod 2), ← hψR]
    exact ⟨nilpOp W y, ⟨y, rfl⟩, rfl⟩
  let θ : (V ⊗ W : ModF2C2) →ₗ[ZMod 2] ZMod 2 :=
    (TensorProduct.lid (ZMod 2) (ZMod 2)).toLinearMap ∘ₗ TensorProduct.map φ ψ
  have hθ_tmul : ∀ (x : V) (y : W), θ (x ⊗ₜ[ZMod 2] y) = φ x * ψ y := fun x y ↦ by
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, smul_eq_mul]
  have hθ_inv_map : θ ∘ₗ (V ⊗ W : ModF2C2).ρ genC2 = θ := by
    rw [FDRep.tensor_ρ]
    refine TensorProduct.ext' fun (x : V) (y : W) ↦ ?_
    change θ ((V.ρ genC2 x) ⊗ₜ[ZMod 2] (W.ρ genC2 y)) = θ (x ⊗ₜ[ZMod 2] y)
    rw [hθ_tmul, hθ_tmul, hφ_inv, hψ_inv]
  have hv_fix : V.ρ genC2 v = v := by
    rw [SetLike.mem_coe, LinearMap.mem_ker, nilpOp_apply, sub_eq_zero] at hvK; exact hvK
  have hw_fix : W.ρ genC2 w = w := by
    rw [SetLike.mem_coe, LinearMap.mem_ker, nilpOp_apply, sub_eq_zero] at hwK; exact hwK
  have hvw_ker : (v ⊗ₜ[ZMod 2] w : (V ⊗ W : ModF2C2)) ∈ LinearMap.ker (nilpOp (V ⊗ W)) := by
    rw [LinearMap.mem_ker, nilpOp_apply, sub_eq_zero, FDRep.tensor_ρ]
    change (V.ρ genC2 v) ⊗ₜ[ZMod 2] (W.ρ genC2 w) = v ⊗ₜ[ZMod 2] w
    rw [hv_fix, hw_fix]
  obtain ⟨z, hz⟩ := ker_nilpOp_le_range_of_projective hVW hvw_ker
  have hθ0 : θ (v ⊗ₜ[ZMod 2] w) = 0 := by
    rw [← hz, nilpOp_apply, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hθ_inv_map z
  rw [hθ_tmul] at hθ0
  exact mul_ne_zero hφv hψw hθ0

/-- **`projIdealF2C2` is a radical thick tensor ideal** of `ExactStructure.abelian ModF2C2`. -/
theorem isRadicalExactTensorIdeal_projIdealF2C2 :
    IsRadicalExactTensorIdeal (ExactStructure.abelian ModF2C2) projIdealF2C2 where
  toIsExactThick := isExactThick_projective_fdRep
  toIsTensorIdeal := isTensorIdeal_projective_fdRep
  of_tensor_self h := (projective_or_projective_of_tensor_modF2C2 h).elim id id

/-- `projIdealF2C2` bundled in `RadicalExactTensorIdeal (ExactStructure.abelian ModF2C2)`. -/
def projRadicalIdealF2C2 : RadicalExactTensorIdeal (ExactStructure.abelian ModF2C2) :=
  ⟨projIdealF2C2, isRadicalExactTensorIdeal_projIdealF2C2⟩

/-- Definitional unfolding of `projRadicalIdealF2C2`. -/
theorem projRadicalIdealF2C2_def : projRadicalIdealF2C2.carrier = projIdealF2C2 := rfl

@[simp, grind =]
theorem mem_projRadicalIdealF2C2_iff (V : ModF2C2) :
    V ∈ projRadicalIdealF2C2 ↔ Projective V := Iff.rfl

/-- The bundled left regular representation `𝔽₂[C₂]` in `ModF2C2`. -/
noncomputable def leftRegularF2C2 : ModF2C2 :=
  FDRep.of (Representation.leftRegular (ZMod 2) (Multiplicative (ZMod 2)))

/-- Definitional unfolding of `leftRegularF2C2`. -/
theorem leftRegularF2C2_def :
    leftRegularF2C2 = FDRep.of (Representation.leftRegular (ZMod 2) (Multiplicative (ZMod 2))) :=
  rfl

private theorem isZero_iff_finrank_eq_zero_modF2C2 (V : ModF2C2) :
    IsZero V ↔ Module.finrank (ZMod 2) V = 0 :=
  ⟨fun hV ↦ ModuleCat.finrank_eq_zero_of_isZero
      ((Action.forget (FGModuleCat (ZMod 2)) (Multiplicative (ZMod 2)) ⋙
        forget₂ (FGModuleCat (ZMod 2)) (ModuleCat (ZMod 2))).map_isZero hV),
    fun h0 ↦ by
      have _ : Subsingleton V := Module.finrank_zero_iff.mp h0
      exact Limits.IsZero.of_iso (isZero_zero ModF2C2)
        { hom := 0, inv := 0
          hom_inv_id := Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun _ ↦
            Subsingleton.elim _ _
          inv_hom_id := (isZero_zero ModF2C2).eq_of_src _ _ }⟩

private theorem isRadicalExactTensorIdeal_isZero_modF2C2 :
    IsRadicalExactTensorIdeal (ExactStructure.abelian ModF2C2) (fun V : ModF2C2 ↦ IsZero V) := by
  have hfin : ∀ {S : ShortComplex ModF2C2}, S.ShortExact →
      Module.finrank (ZMod 2) S.X₂ =
        Module.finrank (ZMod 2) S.X₁ + Module.finrank (ZMod 2) S.X₃ := fun {S} hS ↦ by
    let F := Action.forget (FGModuleCat (ZMod 2)) (Multiplicative (ZMod 2)) ⋙
      forget₂ (FGModuleCat (ZMod 2)) (ModuleCat (ZMod 2))
    let _ : Module.Finite (ZMod 2) (S.map F).X₂ := inferInstanceAs (Module.Finite (ZMod 2) S.X₂)
    exact (hS.map_of_exact F).moduleCat_finrank_eq_add
  refine
    { toIsExactThick := IsExactThick.mk' ⟨0, isZero_zero _, isZero_zero _⟩
        ⟨fun r hY ↦
          { unique_to := fun X ↦ ⟨⟨0⟩, fun f ↦ by
              rw [← Category.id_comp f, ← r.retract, Category.assoc, hY.eq_of_tgt r.i 0]
              simp only [zero_comp]⟩
            unique_from := fun X ↦ ⟨⟨0⟩, fun f ↦ by
              rw [← Category.comp_id f, ← r.retract, ← Category.assoc, hY.eq_of_src r.r 0]
              simp only [comp_zero]⟩ }⟩
        (fun hS h₁ h₃ ↦ by
          rw [ExactStructure.abelian_conflation] at hS
          rw [isZero_iff_finrank_eq_zero_modF2C2] at h₁ h₃ ⊢; rw [hfin hS, h₁, h₃])
        (fun hS h₂ h₃ ↦ by
          rw [ExactStructure.abelian_conflation] at hS
          rw [isZero_iff_finrank_eq_zero_modF2C2] at h₂ h₃ ⊢; have := hfin hS; omega)
        (fun hS h₁ h₂ ↦ by
          rw [ExactStructure.abelian_conflation] at hS
          rw [isZero_iff_finrank_eq_zero_modF2C2] at h₁ h₂ ⊢; have := hfin hS; omega)
      toIsTensorIdeal :=
        { toIsLeftTensorIdeal :=
            { toTensorLE := { prop_tensor := fun X _ _ hY ↦ (tensorLeft X).map_isZero hY } }
          toIsRightTensorIdeal :=
            { toTensorLE := { prop_tensor := fun _ Y hX _ ↦ (tensorRight Y).map_isZero hX } } }
      of_tensor_self := fun {V} hVV ↦ by
        rw [isZero_iff_finrank_eq_zero_modF2C2] at hVV ⊢
        change Module.finrank (ZMod 2) (V ⊗[ZMod 2] V) = 0 at hVV
        rwa [Module.finrank_tensorProduct, mul_eq_zero, or_self] at hVV }

/-- The bottom radical thick tensor ideal of `ModF2C2` is strictly contained in
`projRadicalIdealF2C2`, witnessed by the nonzero projective object `leftRegularF2C2`. -/
theorem bot_lt_projRadicalIdealF2C2 :
    (⊥ : RadicalExactTensorIdeal (ExactStructure.abelian ModF2C2)) < projRadicalIdealF2C2 := by
  rw [lt_iff_le_not_ge]
  refine ⟨bot_le, fun hle ↦ ?_⟩
  let zIdeal : RadicalExactTensorIdeal (ExactStructure.abelian ModF2C2) :=
    ⟨fun V ↦ IsZero V, isRadicalExactTensorIdeal_isZero_modF2C2⟩
  have hzero : IsZero leftRegularF2C2 :=
    (bot_le (a := zIdeal)) leftRegularF2C2
      (hle _ (FDRep.projective_leftRegular : leftRegularF2C2 ∈ _))
  exact FDRep.not_isZero_leftRegular_zmod_two hzero

/-- `projRadicalIdealF2C2` is strictly contained in `⊤`, witnessed by `𝟙_ ModF2C2`. -/
theorem projRadicalIdealF2C2_lt_top :
    projRadicalIdealF2C2 < (⊤ : RadicalExactTensorIdeal (ExactStructure.abelian ModF2C2)) := by
  rw [lt_iff_le_not_ge]
  refine ⟨le_top, fun hle ↦ PaperLib.CategoryTheory.not_projective_unit_fdRep_zmod_two ?_⟩
  exact hle _ (RadicalExactTensorIdeal.mem_top (𝟙_ ModF2C2))

/-- Unbundled form of `bot_lt_projRadicalIdealF2C2`. -/
theorem bot_lt_projIdealF2C2 :
    (⊥ : RadicalExactTensorIdeal (ExactStructure.abelian ModF2C2)).carrier < projIdealF2C2 := by
  have hlt := bot_lt_projRadicalIdealF2C2
  rw [lt_iff_le_not_ge] at hlt ⊢
  exact ⟨fun _ h ↦ hlt.1 _ h, fun h ↦ hlt.2 fun _ hx ↦ h _ hx⟩

/-- Unbundled form of `projRadicalIdealF2C2_lt_top`. -/
theorem projIdealF2C2_lt_top : projIdealF2C2 < (⊤ : ObjectProperty ModF2C2) := by
  have hlt := projRadicalIdealF2C2_lt_top
  rw [lt_iff_le_not_ge] at hlt ⊢
  exact ⟨fun _ _ ↦ trivial, fun h ↦ hlt.2 fun _ _ ↦ h _ trivial⟩

/-- In `TensorExactLattice (ExactStructure.abelian ModF2C2)`, `⊥ < [leftRegularF2C2]`. -/
theorem bot_lt_tensorExactClass_leftRegularF2C2 :
    (⊥ : TensorExactLattice (ExactStructure.abelian ModF2C2)) <
      tensorExactClass (ExactStructure.abelian ModF2C2) leftRegularF2C2 := by
  rw [lt_iff_le_not_ge]
  refine ⟨bot_le, fun hle ↦ ?_⟩
  let zIdeal : RadicalExactTensorIdeal (ExactStructure.abelian ModF2C2) :=
    ⟨fun V ↦ IsZero V, isRadicalExactTensorIdeal_isZero_modF2C2⟩
  have hle' : RadicalExactTensorIdeal.principal (ExactStructure.abelian ModF2C2)
      leftRegularF2C2 ≤ RadicalExactTensorIdeal.principal (ExactStructure.abelian ModF2C2) 0 := by
    change (tensorExactClass _ leftRegularF2C2).toRadicalIdeal ≤
      (⊥ : TensorExactLattice (ExactStructure.abelian ModF2C2)).toRadicalIdeal at hle
    rw [TensorExactLattice.toRadicalIdeal_class] at hle
    exact hle
  exact FDRep.not_isZero_leftRegular_zmod_two
    ((RadicalExactTensorIdeal.principal_le_iff leftRegularF2C2 zIdeal).mp
      (hle'.trans ((RadicalExactTensorIdeal.principal_le_iff 0 zIdeal).mpr (isZero_zero _))))

/-- In `TensorExactLattice (ExactStructure.abelian ModF2C2)`, `[leftRegularF2C2] < ⊤`. -/
theorem tensorExactClass_leftRegularF2C2_lt_top :
    tensorExactClass (ExactStructure.abelian ModF2C2) leftRegularF2C2 <
      (⊤ : TensorExactLattice (ExactStructure.abelian ModF2C2)) := by
  rw [lt_iff_le_not_ge]
  refine ⟨le_top, fun hle ↦ ?_⟩
  have hproj_le : RadicalExactTensorIdeal.principal (ExactStructure.abelian ModF2C2)
      leftRegularF2C2 ≤ projRadicalIdealF2C2 :=
    (RadicalExactTensorIdeal.principal_le_iff _ _).mpr FDRep.projective_leftRegular
  have hle' : RadicalExactTensorIdeal.principal (ExactStructure.abelian ModF2C2) (𝟙_ ModF2C2) ≤
      RadicalExactTensorIdeal.principal (ExactStructure.abelian ModF2C2) leftRegularF2C2 := by
    change (⊤ : TensorExactLattice (ExactStructure.abelian ModF2C2)).toRadicalIdeal ≤
      (tensorExactClass _ leftRegularF2C2).toRadicalIdeal at hle
    rw [TensorExactLattice.toRadicalIdeal_class] at hle
    exact hle
  exact PaperLib.CategoryTheory.not_projective_unit_fdRep_zmod_two
    ((RadicalExactTensorIdeal.principal_le_iff _ _).mp (le_trans hle' hproj_le))

/-- Both `{IsZero}` and `projIdealF2C2` define distinct points in `PrimeIdealSpectrum
(TensorExactLattice (ExactStructure.abelian ModF2C2))`. -/
theorem nontrivial_primeIdealSpectrum_modF2C2 :
    Nontrivial (PrimeIdealSpectrum
      (TensorExactLattice (ExactStructure.abelian ModF2C2))) := by
  let E := ExactStructure.abelian ModF2C2
  let I_proj := radicalExactTensorIdealOrderIsoIdeal E projRadicalIdealF2C2
  have hProper_proj : Order.Ideal.IsProper I_proj :=
    ⟨fun h_univ ↦ PaperLib.CategoryTheory.not_projective_unit_fdRep_zmod_two <|
      (mem_radicalExactTensorIdealOrderIsoIdeal_class_iff E projRadicalIdealF2C2 (𝟙_ ModF2C2)).mp <|
        by rw [← SetLike.mem_coe, h_univ]; trivial⟩
  have hPrime_proj : I_proj.IsPrime :=
    @Order.Ideal.IsPrime.of_mem_or_mem _ _ I_proj hProper_proj fun {a b} hab ↦ by
      induction a using TensorExactLattice.ind with | _ V =>
      induction b using TensorExactLattice.ind with | _ W =>
      rw [← tensorExactClass_tensor] at hab
      simp only [I_proj, mem_radicalExactTensorIdealOrderIsoIdeal_class_iff] at hab ⊢
      exact projective_or_projective_of_tensor_modF2C2 hab
  let zIdeal : RadicalExactTensorIdeal E :=
    ⟨fun V ↦ IsZero V, isRadicalExactTensorIdeal_isZero_modF2C2⟩
  let I_zero := radicalExactTensorIdealOrderIsoIdeal E zIdeal
  have hProper_zero : Order.Ideal.IsProper I_zero :=
    ⟨fun h_univ ↦ FDRep.not_isZero_leftRegular_zmod_two <|
      (mem_radicalExactTensorIdealOrderIsoIdeal_class_iff E zIdeal leftRegularF2C2).mp <|
        by rw [← SetLike.mem_coe, h_univ]; trivial⟩
  have hPrime_zero : I_zero.IsPrime :=
    @Order.Ideal.IsPrime.of_mem_or_mem _ _ I_zero hProper_zero fun {a b} hab ↦ by
      induction a using TensorExactLattice.ind with | _ V =>
      induction b using TensorExactLattice.ind with | _ W =>
      rw [← tensorExactClass_tensor] at hab
      simp only [I_zero, zIdeal, mem_radicalExactTensorIdealOrderIsoIdeal_class_iff,
        RadicalExactTensorIdeal.mem_mk_iff, isZero_iff_finrank_eq_zero_modF2C2] at hab ⊢
      change Module.finrank (ZMod 2) (V ⊗[ZMod 2] W) = 0 at hab
      rwa [Module.finrank_tensorProduct, mul_eq_zero] at hab
  refine ⟨⟨⟨I_zero, hPrime_zero⟩, ⟨I_proj, hPrime_proj⟩, fun heq ↦ ?_⟩⟩
  have hId : I_zero = I_proj := congrArg PrimeIdealSpectrum.toIdeal heq
  have hmem : tensorExactClass E leftRegularF2C2 ∈ I_proj :=
    (mem_radicalExactTensorIdealOrderIsoIdeal_class_iff E projRadicalIdealF2C2
      leftRegularF2C2).mpr FDRep.projective_leftRegular
  rw [← hId, mem_radicalExactTensorIdealOrderIsoIdeal_class_iff] at hmem
  exact FDRep.not_isZero_leftRegular_zmod_two hmem

/-- The Hochster dual support space `HochsterDual (TensorExactLattice (ExactStructure.abelian
ModF2C2))` is nontrivial. -/
theorem nontrivial_hochsterDual_modF2C2 :
    Nontrivial (HochsterDual
      (TensorExactLattice (ExactStructure.abelian ModF2C2))) := by
  obtain ⟨P, Q, hne⟩ := nontrivial_primeIdealSpectrum_modF2C2
  exact ⟨⟨⟨P⟩, ⟨Q⟩, fun h ↦ hne (congrArg HochsterDual.toPrime h)⟩⟩

end ModularRepresentationExample

end Papers.arxiv_2307_12391
