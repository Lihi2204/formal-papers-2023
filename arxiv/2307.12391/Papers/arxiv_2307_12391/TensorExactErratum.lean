module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henning Krause, "An analogue of Stone duality via support", arXiv:2307.12391 (July 23, 2023;
J. Pure Appl. Algebra, 2024, https://doi.org/10.1016/j.jpaa.2024.107621),
https://arxiv.org/abs/2307.12391v1. Original paper copyright (c) 2023 Henning Krause, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.ThickIdeal
public import Mathlib.Order.Ideal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Rigid
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Character
public import TauCeti.CategoryTheory.Exact.Monoidal

import TauCeti.Algebra.Category.FGModuleCat.Finrank
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Section 7 Erratum Counterexamples for Tensor Exact Geometry

In Section 7 ("Tensor exact geometry") of Henning Krause, "An analogue of Stone duality via
support" (`arXiv:2307.12391v1`, lines 744--756), a thick subcategory of an exact category is
defined as a full additive subcategory satisfying the two-out-of-three property on distinguished
exact sequences, omitting closure under direct summands (retracts). This file formalizes the
literal (non-retract-closed) definitions and two counterexamples on genuine abelian symmetric
rigid tensor exact categories demonstrating that direct-summand closure is essential:

1. **Counterexample 1 on `FGModuleCat.{0} ℚ`**: the property `evenDimProp` of even-dimensional
   finite-dimensional `ℚ`-vector spaces is a literal radical two-out-of-three additive tensor
   ideal that is not stable under retracts, and satisfies
   `literalRadicalGen E (𝟙_ ⊞ 𝟙_) < literalRadicalGen E (𝟙_)`, refuting the identity
   `⟨X⟩ ∨ ⟨Y⟩ = ⟨X ⊕ Y⟩`.
2. **Counterexample 2 on `GmRepRat`**: the genuine symmetric rigid abelian tensor exact category
   `FGComoduleCat.{0, 0, 0} ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))` of finite-dimensional rational
   representations of the multiplicative group `𝔾_m`. Using the Laurent-polynomial formal character
   `gmWeightChar`, the two objects `gmTwo` (character `2`) and `gmOnePlusT` (character `1 + t`)
   lie in the literal radical tensor ideal `evenDimGmRep`, yet any object whose literal radical
   tensor ideal contains both `gmTwo` and `gmOnePlusT` must generate `⊤`. Consequently:
   - the canonical image of `evenDimGmRep` in `LiteralPrincipalRadicalPoset` is not an `Order.Ideal`
     (it fails upward directedness);
   - `ofObj gmTwo` is a coatom of `LiteralPrincipalRadicalPoset`, whereas
     `literalRadicalGen E gmTwo < evenDimGmRep < ⊤` is strictly non-coatomic in the lattice of
     literal radical tensor ideals.

## Main declarations

- `Papers.arxiv_2307_12391.IsLiteralTwoOutOfThreeAdditive`,
  `Papers.arxiv_2307_12391.IsLiteralRadicalTensorIdeal`,
  `Papers.arxiv_2307_12391.literalRadicalGen`,
  `Papers.arxiv_2307_12391.LiteralPrincipalRadicalPoset`.
- `Papers.arxiv_2307_12391.instIsMonoidalAbelianFGModuleCatRat`,
  `Papers.arxiv_2307_12391.evenDimProp`,
  `Papers.arxiv_2307_12391.isLiteralRadicalTensorIdeal_evenDimProp`,
  `Papers.arxiv_2307_12391.not_isStableUnderRetracts_evenDimProp`,
  `Papers.arxiv_2307_12391.literalRadicalGen_unit_biprod_unit_lt_unit`.
- `Papers.arxiv_2307_12391.GmRepRat`,
  `Papers.arxiv_2307_12391.instMonoidalPreadditiveGmRepRat`,
  `Papers.arxiv_2307_12391.isMonoidal_abelian_gmRepRat`,
  `Papers.arxiv_2307_12391.gmWeightChar`,
  `Papers.arxiv_2307_12391.gmTwo`,
  `Papers.arxiv_2307_12391.gmOnePlusT`,
  `Papers.arxiv_2307_12391.evenDimGmRep`,
  `Papers.arxiv_2307_12391.isLiteralRadicalTensorIdeal_evenDimGmRep`,
  `Papers.arxiv_2307_12391.literalRadicalGen_eq_top_of_gmTwo_gmOnePlusT`,
  `Papers.arxiv_2307_12391.not_isIdeal_image_evenDimGmRep`,
  `Papers.arxiv_2307_12391.isCoatom_ofObj_gmTwo`,
  `Papers.arxiv_2307_12391.literalRadicalGen_gmTwo_lt_evenDimGmRep`,
  `Papers.arxiv_2307_12391.evenDimGmRep_lt_top`.

## Source correspondence

- `main.tex` (`\section{Tensor exact geometry}`, lines 744--756):
  literal formalization of the unstated-retract-closure definition of thick subcategory and
  counterexamples refuting the literal Section 7 proposition and ideal-lattice correspondence.

## Formalization Notes

In Section 7 of `arXiv:2307.12391v1` (lines 744--756), omitting closure under direct summands
(retracts) from the definition of a thick subcategory of a tensor exact category invalidates both
`⟨X⟩ ∨ ⟨Y⟩ = ⟨X ⊕ Y⟩` (already on `mod ℚ`) and the ideal-lattice identification with
`Order.Ideal (LiteralPrincipalRadicalPoset E)` (on `Rep_ℚ(𝔾_m)`). Requiring retract closure
restores both claims.
-/

@[expose] public section

namespace Papers.arxiv_2307_12391

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TauCeti TauCeti.ExactStructure
open scoped Papers.arxiv_2307_12391 TensorProduct ZeroObject

universe v u

/-! ### 1. Literal two-out-of-three additive subcategories and radical tensor ideals -/

section LiteralDefs

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- A **literal two-out-of-three additive subcategory** of an exact category `(C, E)` is an
isomorphism-closed object property containing a zero object, closed under binary biproducts, and
satisfying the two-out-of-three property on `E`-conflations, without assuming closure under
direct summands (retracts). -/
class IsLiteralTwoOutOfThreeAdditive (E : ExactStructure C) (P : ObjectProperty C) : Prop extends
    P.ContainsZero, P.IsClosedUnderIsomorphisms where
  /-- Closure under binary biproducts. -/
  prop_biprod {X Y : C} : P X → P Y → P (X ⊞ Y)
  /-- Closure under extensions: outer terms in `P` force the middle term into `P`. -/
  prop_X₂ {S : ShortComplex C} (hS : E.Conflation S) : P S.X₁ → P S.X₃ → P S.X₂
  /-- Closure under kernels of deflations: middle and right terms in `P` force the left term into
  `P`. -/
  prop_X₁ {S : ShortComplex C} (hS : E.Conflation S) : P S.X₂ → P S.X₃ → P S.X₁
  /-- Closure under cokernels of inflations: left and middle terms in `P` force the right term into
  `P`. -/
  prop_X₃ {S : ShortComplex C} (hS : E.Conflation S) : P S.X₁ → P S.X₂ → P S.X₃

/-- Characterization of `IsLiteralTwoOutOfThreeAdditive E P`. -/
@[simp, grind =]
theorem isLiteralTwoOutOfThreeAdditive_iff (E : ExactStructure C) (P : ObjectProperty C) :
    IsLiteralTwoOutOfThreeAdditive E P ↔
      P.ContainsZero ∧ P.IsClosedUnderIsomorphisms ∧
      (∀ {X Y : C}, P X → P Y → P (X ⊞ Y)) ∧
      (∀ {S : ShortComplex C}, E.Conflation S → P S.X₁ → P S.X₃ → P S.X₂) ∧
      (∀ {S : ShortComplex C}, E.Conflation S → P S.X₂ → P S.X₃ → P S.X₁) ∧
      (∀ {S : ShortComplex C}, E.Conflation S → P S.X₁ → P S.X₂ → P S.X₃) :=
  ⟨fun h ↦ ⟨h.toContainsZero, h.toIsClosedUnderIsomorphisms,
      fun hX hY ↦ h.prop_biprod hX hY, fun hS h₁ h₃ ↦ h.prop_X₂ hS h₁ h₃,
      fun hS h₂ h₃ ↦ h.prop_X₁ hS h₂ h₃, fun hS h₁ h₂ ↦ h.prop_X₃ hS h₁ h₂⟩,
    fun ⟨h0, hiso, hbip, h2, h1, h3⟩ ↦
      { toContainsZero := h0, toIsClosedUnderIsomorphisms := hiso, prop_biprod := hbip,
        prop_X₂ := h2, prop_X₁ := h1, prop_X₃ := h3 }⟩

/-- The top object property is a literal two-out-of-three additive subcategory. -/
instance instIsLiteralTwoOutOfThreeAdditiveTop (E : ExactStructure C) :
    IsLiteralTwoOutOfThreeAdditive E ⊤ where
  prop_biprod _ _ := trivial
  prop_X₂ _ _ _ := trivial
  prop_X₁ _ _ _ := trivial
  prop_X₃ _ _ _ := trivial

/-- Arbitrary intersections of literal two-out-of-three additive subcategories are again literal
two-out-of-three additive. -/
instance instIsLiteralTwoOutOfThreeAdditiveIInf (E : ExactStructure C) {ι : Sort*}
    (P : ι → ObjectProperty C) [∀ i, IsLiteralTwoOutOfThreeAdditive E (P i)] :
    IsLiteralTwoOutOfThreeAdditive E (⨅ i, P i) where
  exists_zero := ⟨0, isZero_zero C, by rw [iInf_apply, iInf_Prop_eq]; exact fun i ↦ (P i).prop_zero⟩
  of_iso e h := by rw [iInf_apply, iInf_Prop_eq] at h ⊢; exact fun i ↦ (P i).prop_of_iso e (h i)
  prop_biprod hX hY := by
    rw [iInf_apply, iInf_Prop_eq] at hX hY ⊢
    exact fun i ↦ IsLiteralTwoOutOfThreeAdditive.prop_biprod (E := E) (hX i) (hY i)
  prop_X₂ hS h₁ h₃ := by
    rw [iInf_apply, iInf_Prop_eq] at h₁ h₃ ⊢
    exact fun i ↦ IsLiteralTwoOutOfThreeAdditive.prop_X₂ hS (h₁ i) (h₃ i)
  prop_X₁ hS h₂ h₃ := by
    rw [iInf_apply, iInf_Prop_eq] at h₂ h₃ ⊢
    exact fun i ↦ IsLiteralTwoOutOfThreeAdditive.prop_X₁ hS (h₂ i) (h₃ i)
  prop_X₃ hS h₁ h₂ := by
    rw [iInf_apply, iInf_Prop_eq] at h₁ h₂ ⊢
    exact fun i ↦ IsLiteralTwoOutOfThreeAdditive.prop_X₃ hS (h₁ i) (h₂ i)

variable [MonoidalCategory C]

/-- A **literal radical tensor ideal** of a monoidal exact category `(C, E, ⊗)` is a literal
two-out-of-three additive subcategory `P` that is a two-sided tensor ideal and satisfies
`P (X ⊗ X) → P X` for all `X : C`, without assuming closure under direct summands. -/
class IsLiteralRadicalTensorIdeal (E : ExactStructure C) (P : ObjectProperty C) : Prop extends
    IsLiteralTwoOutOfThreeAdditive E P, P.IsTensorIdeal where
  /-- Radicality: if `X ⊗ X` lies in `P`, then `X` lies in `P`. -/
  prop_of_tensor_self {X : C} : P (X ⊗ X) → P X

/-- Characterization of `IsLiteralRadicalTensorIdeal E P`. -/
@[simp, grind =]
theorem isLiteralRadicalTensorIdeal_iff (E : ExactStructure C) (P : ObjectProperty C) :
    IsLiteralRadicalTensorIdeal E P ↔
      IsLiteralTwoOutOfThreeAdditive E P ∧ P.IsTensorIdeal ∧ ∀ {X : C}, P (X ⊗ X) → P X :=
  ⟨fun h ↦ ⟨h.toIsLiteralTwoOutOfThreeAdditive, h.toIsTensorIdeal,
      fun hX ↦ h.prop_of_tensor_self hX⟩,
    fun ⟨hA, hT, hR⟩ ↦
      { toIsLiteralTwoOutOfThreeAdditive := hA, toIsTensorIdeal := hT, prop_of_tensor_self := hR }⟩

/-- The top object property is a literal radical tensor ideal. -/
instance instIsLiteralRadicalTensorIdealTop (E : ExactStructure C) :
    IsLiteralRadicalTensorIdeal E ⊤ where
  prop_of_tensor_self _ := trivial

/-- Arbitrary intersections of literal radical tensor ideals are literal radical tensor ideals. -/
instance instIsLiteralRadicalTensorIdealIInf (E : ExactStructure C) {ι : Sort*}
    (P : ι → ObjectProperty C) [∀ i, IsLiteralRadicalTensorIdeal E (P i)] :
    IsLiteralRadicalTensorIdeal E (⨅ i, P i) where
  prop_of_tensor_self h := by
    rw [iInf_apply, iInf_Prop_eq] at h ⊢
    exact fun i ↦ IsLiteralRadicalTensorIdeal.prop_of_tensor_self (E := E) (h i)

/-- The **literal radical tensor ideal generated by `X`**: the intersection of all literal radical
tensor ideals of `(C, E)` containing `X`. -/
def literalRadicalGen (E : ExactStructure C) (X : C) : ObjectProperty C :=
  ⨅ P : {P : ObjectProperty C // IsLiteralRadicalTensorIdeal E P ∧ P X}, P.1

/-- Definitional unfolding of `literalRadicalGen`. -/
theorem literalRadicalGen_def (E : ExactStructure C) (X : C) :
    literalRadicalGen E X =
      ⨅ P : {P : ObjectProperty C // IsLiteralRadicalTensorIdeal E P ∧ P X}, P.1 := rfl

@[simp, grind =]
theorem mem_literalRadicalGen_iff (E : ExactStructure C) (X Y : C) :
    literalRadicalGen E X Y ↔
      ∀ P : ObjectProperty C, IsLiteralRadicalTensorIdeal E P → P X → P Y := by
  rw [literalRadicalGen_def, iInf_apply, iInf_Prop_eq]
  exact ⟨fun h P hP hPX ↦ h ⟨P, hP, hPX⟩, fun h ⟨P, hP, hPX⟩ ↦ h P hP hPX⟩

/-- `literalRadicalGen E X` is a literal radical tensor ideal. -/
instance instIsLiteralRadicalTensorIdealGen (E : ExactStructure C) (X : C) :
    IsLiteralRadicalTensorIdeal E (literalRadicalGen E X) := by
  let _ : ∀ P : {P : ObjectProperty C // IsLiteralRadicalTensorIdeal E P ∧ P X},
      IsLiteralRadicalTensorIdeal E P.1 := fun P ↦ P.2.1
  rw [literalRadicalGen_def]; infer_instance

/-- Every object `X` belongs to its own literal radical tensor ideal `literalRadicalGen E X`. -/
theorem prop_literalRadicalGen_self (E : ExactStructure C) (X : C) :
    literalRadicalGen E X X := (mem_literalRadicalGen_iff E X X).mpr fun _ _ hPX ↦ hPX

@[simp, grind =]
theorem literalRadicalGen_le_iff (E : ExactStructure C) {X : C} {P : ObjectProperty C}
    [hP : IsLiteralRadicalTensorIdeal E P] :
    literalRadicalGen E X ≤ P ↔ P X :=
  ⟨fun h ↦ h X (prop_literalRadicalGen_self E X),
    fun hPX _ hY ↦ (mem_literalRadicalGen_iff E X _).mp hY P hP hPX⟩

@[simp, grind =]
theorem literalRadicalGen_eq_top_iff (E : ExactStructure C) (X : C) :
    literalRadicalGen E X = ⊤ ↔ literalRadicalGen E X (𝟙_ C) :=
  ObjectProperty.eq_top_iff_mem_unit (literalRadicalGen E X)

@[simp, grind =]
theorem literalRadicalGen_unit (E : ExactStructure C) : literalRadicalGen E (𝟙_ C) = ⊤ :=
  (literalRadicalGen_eq_top_iff E (𝟙_ C)).mpr (prop_literalRadicalGen_self E (𝟙_ C))

/-- The poset of principal literal radical tensor ideals of `(C, E)`, ordered by inclusion. -/
structure LiteralPrincipalRadicalPoset (E : ExactStructure C) where
  /-- The underlying object property of a principal literal radical tensor ideal. -/
  carrier : ObjectProperty C
  /-- Witness that `carrier` is singly generated. -/
  exists_gen : ∃ X : C, carrier = literalRadicalGen E X

namespace LiteralPrincipalRadicalPoset

variable {E : ExactStructure C}

@[ext]
theorem ext {A B : LiteralPrincipalRadicalPoset E}
    (h : ∀ X : C, A.carrier X ↔ B.carrier X) : A = B := by
  cases A; cases B; congr 1; ext X; exact h X

/-- The principal literal radical tensor ideal generated by an object `X : C`. -/
def ofObj (X : C) : LiteralPrincipalRadicalPoset E where
  carrier := literalRadicalGen E X
  exists_gen := ⟨X, rfl⟩

/-- Definitional unfolding of `LiteralPrincipalRadicalPoset.ofObj`. -/
theorem ofObj_def (X : C) : (ofObj (E := E) X).carrier = literalRadicalGen E X := rfl

@[simp, grind =]
theorem carrier_ofObj (X : C) : (ofObj (E := E) X).carrier = literalRadicalGen E X := rfl

/-- `SetLike` membership on `LiteralPrincipalRadicalPoset E`. -/
instance instSetLike : SetLike (LiteralPrincipalRadicalPoset E) C where
  coe A := {X : C | A.carrier X}
  coe_injective _ _ h := ext fun X ↦ Set.ext_iff.mp h X

/-- Inclusion partial order on `LiteralPrincipalRadicalPoset E`. -/
instance instPartialOrder : PartialOrder (LiteralPrincipalRadicalPoset E) :=
  PartialOrder.ofSetLike (LiteralPrincipalRadicalPoset E)

@[simp, grind =]
theorem mem_carrier_iff (A : LiteralPrincipalRadicalPoset E) (X : C) :
    A.carrier X ↔ X ∈ A := Iff.rfl

@[simp, grind =]
theorem carrier_le_carrier_iff {A B : LiteralPrincipalRadicalPoset E} :
    A.carrier ≤ B.carrier ↔ A ≤ B :=
  ⟨fun h _ hX ↦ h _ hX, fun h _ hX ↦ h hX⟩

@[simp, grind =]
theorem mem_ofObj_iff (X Y : C) : Y ∈ ofObj (E := E) X ↔ literalRadicalGen E X Y := Iff.rfl

/-- Every element of `LiteralPrincipalRadicalPoset E` has a literal radical tensor ideal carrier. -/
instance instIsLiteralRadicalTensorIdealCarrier (A : LiteralPrincipalRadicalPoset E) :
    IsLiteralRadicalTensorIdeal E A.carrier := by
  obtain ⟨X, hX⟩ := A.exists_gen; rw [hX]; infer_instance

@[simp, grind =]
theorem ofObj_le_iff (X : C) (A : LiteralPrincipalRadicalPoset E) :
    ofObj (E := E) X ≤ A ↔ X ∈ A := by
  rw [← carrier_le_carrier_iff, carrier_ofObj, literalRadicalGen_le_iff, mem_carrier_iff]

/-- The top element `⊤ = ofObj (𝟙_ C)` of `LiteralPrincipalRadicalPoset E`. -/
instance instOrderTop : OrderTop (LiteralPrincipalRadicalPoset E) where
  top := ofObj (𝟙_ C)
  le_top A X _ := by change literalRadicalGen E (𝟙_ C) X; rw [literalRadicalGen_unit]; trivial

@[simp, grind =]
theorem ofObj_unit : ofObj (E := E) (𝟙_ C) = ⊤ := rfl

@[simp, grind =]
theorem carrier_top : (⊤ : LiteralPrincipalRadicalPoset E).carrier = ⊤ := literalRadicalGen_unit E

@[simp]
theorem eq_top_iff_mem_unit (A : LiteralPrincipalRadicalPoset E) : A = ⊤ ↔ 𝟙_ C ∈ A :=
  ⟨fun h ↦ h ▸ prop_literalRadicalGen_self E (𝟙_ C),
    fun h ↦ le_antisymm le_top ((ofObj_le_iff (𝟙_ C) A).mpr h)⟩

/-- The bottom element `⊥ = ofObj 0` of `LiteralPrincipalRadicalPoset E`. -/
noncomputable instance instOrderBot : OrderBot (LiteralPrincipalRadicalPoset E) where
  bot := ofObj (0 : C)
  bot_le A := (ofObj_le_iff (0 : C) A).mpr A.carrier.prop_zero

@[simp, grind =]
theorem ofObj_zero : ofObj (E := E) (0 : C) = ⊥ := rfl

end LiteralPrincipalRadicalPoset

end LiteralDefs

/-! ### 2. Counterexample 1: Even-dimensional `ℚ`-vector spaces in `FGModuleCat.{0} ℚ` -/

section CounterexampleFGModuleRat

/-- The canonical abelian exact structure on `FGModuleCat.{0} ℚ` is a monoidal exact structure. -/
noncomputable scoped instance instIsMonoidalAbelianFGModuleCatRat :
    (ExactStructure.abelian (FGModuleCat.{0} ℚ)).IsMonoidal where
  isConflationExact_tensorLeft X := by
    let _ : RigidCategory (FGModuleCat.{0} ℚ) := BraidedCategory.rigidCategoryOfRightRigidCategory
    have : (tensorLeft X).IsRightAdjoint := TauCeti.isRightAdjoint_tensorLeft X
    have : (tensorLeft X).IsLeftAdjoint := TauCeti.isLeftAdjoint_tensorLeft X
    exact ExactStructure.isConflationExact_abelian (tensorLeft X)
  isConflationExact_tensorRight X := by
    let _ : RigidCategory (FGModuleCat.{0} ℚ) := BraidedCategory.rigidCategoryOfRightRigidCategory
    have : (tensorRight X).IsLeftAdjoint := TauCeti.isLeftAdjoint_tensorRight X
    have : (tensorRight X).IsRightAdjoint := TauCeti.isRightAdjoint_tensorRight X
    exact ExactStructure.isConflationExact_abelian (tensorRight X)

/-- The property of finite-dimensional `ℚ`-vector spaces having even dimension. -/
def evenDimProp : ObjectProperty (FGModuleCat.{0} ℚ) := fun V ↦ Even (Module.finrank ℚ V)

/-- Definitional unfolding of `evenDimProp`. -/
theorem evenDimProp_def : evenDimProp = fun V : FGModuleCat.{0} ℚ ↦ Even (Module.finrank ℚ V) := rfl

@[simp, grind =]
theorem evenDimProp_iff (V : FGModuleCat.{0} ℚ) : evenDimProp V ↔ Even (Module.finrank ℚ V) :=
  Iff.rfl

private theorem finrank_shortExact_fgModuleRat {S : ShortComplex (FGModuleCat.{0} ℚ)}
    (hS : S.ShortExact) :
    Module.finrank ℚ S.X₂ = Module.finrank ℚ S.X₁ + Module.finrank ℚ S.X₃ := by
  let F := forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
  let _ : Module.Finite ℚ (S.map F).X₂ := inferInstanceAs (Module.Finite ℚ S.X₂)
  exact (hS.map_of_exact F).moduleCat_finrank_eq_add

private theorem finrank_biprod_fgModuleRat (X Y : FGModuleCat.{0} ℚ) :
    Module.finrank ℚ (X ⊞ Y : FGModuleCat.{0} ℚ) = Module.finrank ℚ X + Module.finrank ℚ Y :=
  finrank_shortExact_fgModuleRat ((ExactStructure.abelian_conflation _).mp
    ((ExactStructure.abelian (FGModuleCat.{0} ℚ)).conflation_biprodShortComplex X Y))

private theorem finrank_unit_fgModuleRat : Module.finrank ℚ (𝟙_ (FGModuleCat.{0} ℚ)) = 1 :=
  Module.finrank_self ℚ

private theorem evenDimProp_unit_biprod_unit :
    evenDimProp (𝟙_ (FGModuleCat.{0} ℚ) ⊞ 𝟙_ (FGModuleCat.{0} ℚ)) := by
  rw [evenDimProp_iff, finrank_biprod_fgModuleRat, finrank_unit_fgModuleRat]; exact ⟨1, rfl⟩

/-- `evenDimProp` is a literal radical tensor ideal for `ExactStructure.abelian (FGModuleCat ℚ)`. -/
theorem isLiteralRadicalTensorIdeal_evenDimProp :
    IsLiteralRadicalTensorIdeal (ExactStructure.abelian (FGModuleCat.{0} ℚ)) evenDimProp where
  exists_zero := ⟨0, isZero_zero _, ⟨0, ModuleCat.finrank_eq_zero_of_isZero
    ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map_isZero (isZero_zero _))⟩⟩
  of_iso e hX := by
    rw [evenDimProp_iff] at hX ⊢; rwa [← (FGModuleCat.isoToLinearEquiv e).finrank_eq]
  prop_biprod hX hY := by
    rw [evenDimProp_iff] at hX hY ⊢; rw [finrank_biprod_fgModuleRat]; exact hX.add hY
  prop_X₂ hS h₁ h₃ := by
    rw [ExactStructure.abelian_conflation] at hS; rw [evenDimProp_iff] at h₁ h₃ ⊢
    rw [finrank_shortExact_fgModuleRat hS]; exact h₁.add h₃
  prop_X₁ hS h₂ h₃ := by
    rw [ExactStructure.abelian_conflation] at hS; rw [evenDimProp_iff] at h₂ h₃ ⊢
    have hdim := finrank_shortExact_fgModuleRat hS; rw [Nat.even_iff] at h₂ h₃ ⊢; omega
  prop_X₃ hS h₁ h₂ := by
    rw [ExactStructure.abelian_conflation] at hS; rw [evenDimProp_iff] at h₁ h₂ ⊢
    have hdim := finrank_shortExact_fgModuleRat hS; rw [Nat.even_iff] at h₁ h₂ ⊢; omega
  toIsTensorIdeal :=
    { toIsLeftTensorIdeal :=
        { prop_tensor := fun X Y _ hY ↦ by
            rw [evenDimProp_iff] at hY ⊢; change Even (Module.finrank ℚ (X ⊗[ℚ] Y))
            rw [Module.finrank_tensorProduct]; exact hY.mul_left _ }
      toIsRightTensorIdeal :=
        { prop_tensor := fun X Y hX _ ↦ by
            rw [evenDimProp_iff] at hX ⊢; change Even (Module.finrank ℚ (X ⊗[ℚ] Y))
            rw [Module.finrank_tensorProduct]; exact hX.mul_right _ } }
  prop_of_tensor_self hX := by
    rw [evenDimProp_iff] at hX ⊢; change Even (Module.finrank ℚ (_ ⊗[ℚ] _)) at hX
    rw [Module.finrank_tensorProduct, Nat.even_mul, or_self] at hX; exact hX

/-- `evenDimProp` is not closed under retracts: `𝟙_ (FGModuleCat ℚ)` is a retract of `𝟙_ ⊞ 𝟙_`,
which has dimension `2`, whereas `𝟙_` has dimension `1`. -/
theorem not_isStableUnderRetracts_evenDimProp : ¬ evenDimProp.IsStableUnderRetracts := fun _ ↦ by
  have h1 : evenDimProp (𝟙_ (FGModuleCat.{0} ℚ)) :=
    ObjectProperty.IsStableUnderRetracts.of_biprod_left evenDimProp evenDimProp_unit_biprod_unit
  rw [evenDimProp_iff, finrank_unit_fgModuleRat] at h1
  exact Nat.not_even_one h1

/-- Counterexample to `⟨X⟩ ∨ ⟨Y⟩ = ⟨X ⊕ Y⟩` without retract closure: in `FGModuleCat.{0} ℚ`,
`literalRadicalGen (𝟙_ ⊞ 𝟙_) < literalRadicalGen 𝟙_`. -/
theorem literalRadicalGen_unit_biprod_unit_lt_unit :
    literalRadicalGen (ExactStructure.abelian (FGModuleCat.{0} ℚ))
        (𝟙_ (FGModuleCat.{0} ℚ) ⊞ 𝟙_ (FGModuleCat.{0} ℚ)) <
      literalRadicalGen (ExactStructure.abelian (FGModuleCat.{0} ℚ))
        (𝟙_ (FGModuleCat.{0} ℚ)) := by
  let E := ExactStructure.abelian (FGModuleCat.{0} ℚ)
  let _ : IsLiteralRadicalTensorIdeal E evenDimProp := isLiteralRadicalTensorIdeal_evenDimProp
  rw [lt_iff_le_not_ge]
  refine ⟨by rw [literalRadicalGen_unit]; exact le_top, fun hle ↦ ?_⟩
  have heven1 : evenDimProp (𝟙_ (FGModuleCat.{0} ℚ)) :=
    ((literalRadicalGen_le_iff E).mpr evenDimProp_unit_biprod_unit) _
      (hle _ (prop_literalRadicalGen_self E _))
  rw [evenDimProp_iff, finrank_unit_fgModuleRat] at heven1
  exact Nat.not_even_one heven1

end CounterexampleFGModuleRat

/-! ### 3. Counterexample 2: `Rep_ℚ(𝔾_m)` via Laurent-polynomial formal characters -/

section CounterexampleGmRep

/-- The category of finite-dimensional rational representations of the multiplicative group `𝔾_m`
over `ℚ`, realized as finite-dimensional right comodules over the coordinate Hopf algebra
`ℚ[ℤ] = MonoidAlgebra ℚ (Multiplicative ℤ)`. -/
abbrev GmRepRat : Type 1 :=
  TauCeti.FGComoduleCat.{0, 0, 0} ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))

private theorem gmRepRat_hom_ext_tmul {A B C : GmRepRat} {f g : A ⊗ B ⟶ C}
    (h : ∀ (a : A) (b : B), f (a ⊗ₜ[ℚ] b) = g (a ⊗ₜ[ℚ] b)) : f = g := by
  apply ObjectProperty.hom_ext; apply ComoduleCat.hom_ext; intro x
  exact LinearMap.congr_fun (TensorProduct.ext' h : f.hom.toLinearMap = g.hom.toLinearMap) x

/-- Tensoring morphisms in `GmRepRat` is additive in each variable. -/
scoped instance instMonoidalPreadditiveGmRepRat :
    MonoidalPreadditive GmRepRat where
  whiskerLeft_zero {X Y Z} := gmRepRat_hom_ext_tmul fun x y ↦ by
    change (𝟙 X ⊗ₘ (0 : Y ⟶ Z)) (x ⊗ₜ[ℚ] y) = (0 : X ⊗ Y ⟶ X ⊗ Z) (x ⊗ₜ[ℚ] y)
    rw [FGComoduleCat.tensorHom_tmul]; simp
  zero_whiskerRight {X Y Z} := gmRepRat_hom_ext_tmul fun y z ↦ by
    change ((0 : Y ⟶ Z) ⊗ₘ 𝟙 X) (y ⊗ₜ[ℚ] z) = (0 : Y ⊗ X ⟶ Z ⊗ X) (y ⊗ₜ[ℚ] z)
    rw [FGComoduleCat.tensorHom_tmul]; simp
  whiskerLeft_add {X Y Z} f g := gmRepRat_hom_ext_tmul fun x y ↦ by
    change (𝟙 X ⊗ₘ (f + g)) (x ⊗ₜ[ℚ] y) = ((𝟙 X ⊗ₘ f) + (𝟙 X ⊗ₘ g)) (x ⊗ₜ[ℚ] y)
    rw [FGComoduleCat.add_apply, FGComoduleCat.tensorHom_tmul, FGComoduleCat.tensorHom_tmul,
      FGComoduleCat.tensorHom_tmul, FGComoduleCat.add_apply, TensorProduct.tmul_add]
  add_whiskerRight {X Y Z} f g := gmRepRat_hom_ext_tmul fun y z ↦ by
    change ((f + g) ⊗ₘ 𝟙 X) (y ⊗ₜ[ℚ] z) = ((f ⊗ₘ 𝟙 X) + (g ⊗ₘ 𝟙 X)) (y ⊗ₜ[ℚ] z)
    rw [FGComoduleCat.add_apply, FGComoduleCat.tensorHom_tmul, FGComoduleCat.tensorHom_tmul,
      FGComoduleCat.tensorHom_tmul, FGComoduleCat.add_apply, TensorProduct.add_tmul]

/-- The canonical abelian exact structure on `GmRepRat` is a monoidal exact structure. -/
noncomputable scoped instance isMonoidal_abelian_gmRepRat :
    (ExactStructure.abelian GmRepRat).IsMonoidal where
  isConflationExact_tensorLeft X := by
    have : (tensorLeft X).IsRightAdjoint := TauCeti.isRightAdjoint_tensorLeft X
    have : (tensorLeft X).IsLeftAdjoint := TauCeti.isLeftAdjoint_tensorLeft X
    exact ExactStructure.isConflationExact_abelian (tensorLeft X)
  isConflationExact_tensorRight X := by
    have : (tensorRight X).IsLeftAdjoint := TauCeti.isLeftAdjoint_tensorRight X
    have : (tensorRight X).IsRightAdjoint := TauCeti.isRightAdjoint_tensorRight X
    exact ExactStructure.isConflationExact_abelian (tensorRight X)

/-- The Laurent-polynomial formal character of a representation `V : GmRepRat`, taking values in
`MonoidAlgebra ℤ (Multiplicative ℤ)`. -/
noncomputable def gmWeightChar (V : GmRepRat) : MonoidAlgebra ℤ (Multiplicative ℤ) :=
  Comodule.formalCharacter ℚ (Multiplicative ℤ) V

/-- Definitional unfolding of `gmWeightChar`. -/
theorem gmWeightChar_def (V : GmRepRat) :
    gmWeightChar V = Comodule.formalCharacter ℚ (Multiplicative ℤ) V := rfl

@[simp, grind =]
theorem gmWeightChar_coeff (V : GmRepRat) (g : Multiplicative ℤ) :
    (gmWeightChar V).coeff g =
      (Module.finrank ℚ (Comodule.weightSpace ℚ (Multiplicative ℤ) V g) : ℤ) :=
  Comodule.formalCharacter_coeff g

/-- Every coefficient of `gmWeightChar V` is nonnegative. -/
theorem gmWeightChar_coeff_nonneg (V : GmRepRat) (g : Multiplicative ℤ) :
    0 ≤ (gmWeightChar V).coeff g := by
  rw [gmWeightChar_coeff]; exact Nat.cast_nonneg _

/-- The sum of the coefficients of `gmWeightChar V` equals `Module.finrank ℚ V`. -/
theorem sum_gmWeightChar_coeff (V : GmRepRat) :
    ((gmWeightChar V).coeff.sum fun _ n ↦ n) = (Module.finrank ℚ V : ℤ) :=
  Comodule.sum_formalCharacter_coeff_eq_finrank ℚ (Multiplicative ℤ) V

/-- Isomorphic objects of `GmRepRat` have the same formal character. -/
theorem gmWeightChar_of_iso {V W : GmRepRat} (e : V ≅ W) :
    gmWeightChar V = gmWeightChar W :=
  Comodule.formalCharacter_congr e.hom.hom
    ⟨fun x y hxy ↦ by
      have h1 : e.inv (e.hom x) = x := by simp
      have h2 : e.inv (e.hom y) = y := by simp
      calc x = e.inv (e.hom x) := h1.symm
        _ = e.inv (e.hom y) := congrArg (fun z ↦ e.inv z) hxy
        _ = y := h2,
      fun y ↦ ⟨e.inv y, by change (e.inv ≫ e.hom) y = y; rw [e.inv_hom_id]; rfl⟩⟩

/-- `gmWeightChar` vanishes on zero objects. -/
theorem gmWeightChar_of_isZero {Z : GmRepRat} (hZ : IsZero Z) : gmWeightChar Z = 0 := by
  rw [gmWeightChar_def, Comodule.formalCharacter_eq_zero_iff]
  exact ModuleCat.finrank_eq_zero_of_isZero ((forget₂ GmRepRat (ModuleCat.{0} ℚ)).map_isZero hZ)

@[simp, grind =]
theorem gmWeightChar_tensor (V W : GmRepRat) :
    gmWeightChar (V ⊗ W) = gmWeightChar V * gmWeightChar W :=
  Comodule.formalCharacter_tensor

@[simp, grind =]
theorem gmWeightChar_unit : gmWeightChar (𝟙_ GmRepRat) = 1 := by
  have hx1 : ∀ x : (𝟙_ GmRepRat : GmRepRat),
      x ∈ Comodule.weightSpace ℚ (Multiplicative ℤ) (𝟙_ GmRepRat) 1 := fun x ↦ by
    rw [Comodule.mem_weightSpace, ← MonoidAlgebra.one_def]; rfl
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g ↦ ?_)
  rw [gmWeightChar_coeff, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
  by_cases hg : g = 1
  · subst hg
    have htop : Comodule.weightSpace ℚ (Multiplicative ℤ) (𝟙_ GmRepRat) 1 = ⊤ :=
      top_unique fun x _ ↦ hx1 x
    rw [htop, finrank_top]
    change (Module.finrank ℚ ℚ : ℤ) = (Finsupp.single (1 : Multiplicative ℤ) (1 : ℤ)) 1
    simp [Module.finrank_self]
  · have hbot : Comodule.weightSpace ℚ (Multiplicative ℤ) (𝟙_ GmRepRat) g = ⊥ :=
      eq_bot_iff.mpr fun x hx ↦ by
        rw [Submodule.mem_bot]
        have h0 := Comodule.weightProj_of_mem_of_ne hg (hx1 x)
        rwa [Comodule.weightProj_of_mem hx] at h0
    rw [hbot, finrank_bot, Finsupp.single_eq_of_ne hg]; rfl

/-- `gmWeightChar` is additive on short exact sequences in `GmRepRat`. -/
theorem gmWeightChar_shortExact {S : ShortComplex GmRepRat} (hS : S.ShortExact) :
    gmWeightChar S.X₂ = gmWeightChar S.X₁ + gmWeightChar S.X₃ := by
  let F := forget₂ GmRepRat (ModuleCat.{0} ℚ)
  have hSF : (S.map F).ShortExact := hS.map_of_exact F
  exact Comodule.formalCharacter_eq_add_of_exact hSF.moduleCat_injective_f
    hSF.moduleCat_surjective_g
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map F)).mp hSF.exact)

@[simp, grind =]
theorem gmWeightChar_biprod (V W : GmRepRat) :
    gmWeightChar (V ⊞ W) = gmWeightChar V + gmWeightChar W :=
  gmWeightChar_shortExact ((ExactStructure.abelian_conflation _).mp
    ((ExactStructure.abelian GmRepRat).conflation_biprodShortComplex V W))

/-- The 1-dimensional representation `ℚ(n)` of `𝔾_m` of integer weight `n : ℤ`. -/
noncomputable def gmWeightLine (n : ℤ) : GmRepRat :=
  let _ : Comodule ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) ℚ :=
    Comodule.groupLike
      ⟨MonoidAlgebra.single (Multiplicative.ofAdd n) 1,
        MonoidAlgebra.isGroupLikeElem_single_one (Multiplicative.ofAdd n)⟩
  FGComoduleCat.of ℚ

@[simp, grind =]
theorem gmWeightChar_gmWeightLine (n : ℤ) :
    gmWeightChar (gmWeightLine n) = MonoidAlgebra.single (Multiplicative.ofAdd n) 1 := by
  rw [gmWeightChar_def, gmWeightLine]; simp [Module.finrank_self]

/-- The 2-dimensional trivial representation `ℚ(0) ⊕ ℚ(0)` (character `2`). -/
noncomputable def gmTwo : GmRepRat := 𝟙_ GmRepRat ⊞ 𝟙_ GmRepRat

/-- The 2-dimensional representation `ℚ(0) ⊕ ℚ(1)` (character `1 + t`). -/
noncomputable def gmOnePlusT : GmRepRat := 𝟙_ GmRepRat ⊞ gmWeightLine 1

/-- Definitional unfolding of `gmTwo`. -/
theorem gmTwo_def : gmTwo = (𝟙_ GmRepRat ⊞ 𝟙_ GmRepRat) := rfl

/-- Definitional unfolding of `gmOnePlusT`. -/
theorem gmOnePlusT_def : gmOnePlusT = (𝟙_ GmRepRat ⊞ gmWeightLine 1) := rfl

@[simp, grind =]
theorem gmWeightChar_gmTwo : gmWeightChar gmTwo = 2 := by
  rw [gmTwo_def, gmWeightChar_biprod, gmWeightChar_unit]; norm_num

@[simp, grind =]
theorem gmWeightChar_gmOnePlusT :
    gmWeightChar gmOnePlusT = 1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1 := by
  rw [gmOnePlusT_def, gmWeightChar_biprod, gmWeightChar_unit, gmWeightChar_gmWeightLine]

/-- The property of representations in `GmRepRat` having even underlying `ℚ`-dimension. -/
def evenDimGmRep : ObjectProperty GmRepRat := fun V ↦ Even (Module.finrank ℚ V)

/-- Definitional unfolding of `evenDimGmRep`. -/
theorem evenDimGmRep_def : evenDimGmRep = fun V : GmRepRat ↦ Even (Module.finrank ℚ V) := rfl

@[simp, grind =]
theorem evenDimGmRep_iff (V : GmRepRat) : evenDimGmRep V ↔ Even (Module.finrank ℚ V) := Iff.rfl

private theorem finrank_shortExact_gmRepRat {S : ShortComplex GmRepRat} (hS : S.ShortExact) :
    Module.finrank ℚ S.X₂ = Module.finrank ℚ S.X₁ + Module.finrank ℚ S.X₃ := by
  let F := forget₂ GmRepRat (ModuleCat.{0} ℚ)
  let _ : Module.Finite ℚ (S.map F).X₂ := inferInstanceAs (Module.Finite ℚ S.X₂)
  exact (hS.map_of_exact F).moduleCat_finrank_eq_add

/-- `evenDimGmRep` is a literal radical tensor ideal for `ExactStructure.abelian GmRepRat`. -/
theorem isLiteralRadicalTensorIdeal_evenDimGmRep :
    IsLiteralRadicalTensorIdeal (ExactStructure.abelian GmRepRat) evenDimGmRep where
  exists_zero := ⟨0, isZero_zero _, ⟨0, ModuleCat.finrank_eq_zero_of_isZero
    ((forget₂ GmRepRat (ModuleCat.{0} ℚ)).map_isZero (isZero_zero _))⟩⟩
  of_iso {X Y} e hX := by
    rw [evenDimGmRep_iff] at hX ⊢
    have hlin : X ≃ₗ[ℚ] Y := ((forget₂ GmRepRat (ModuleCat.{0} ℚ)).mapIso e).toLinearEquiv
    rwa [← hlin.finrank_eq]
  prop_biprod {X Y} hX hY := by
    rw [evenDimGmRep_iff] at hX hY ⊢
    rw [finrank_shortExact_gmRepRat ((ExactStructure.abelian_conflation _).mp
      ((ExactStructure.abelian GmRepRat).conflation_biprodShortComplex X Y))]
    exact hX.add hY
  prop_X₂ hS h₁ h₃ := by
    rw [ExactStructure.abelian_conflation] at hS; rw [evenDimGmRep_iff] at h₁ h₃ ⊢
    rw [finrank_shortExact_gmRepRat hS]; exact h₁.add h₃
  prop_X₁ hS h₂ h₃ := by
    rw [ExactStructure.abelian_conflation] at hS; rw [evenDimGmRep_iff] at h₂ h₃ ⊢
    have hdim := finrank_shortExact_gmRepRat hS; rw [Nat.even_iff] at h₂ h₃ ⊢; omega
  prop_X₃ hS h₁ h₂ := by
    rw [ExactStructure.abelian_conflation] at hS; rw [evenDimGmRep_iff] at h₁ h₂ ⊢
    have hdim := finrank_shortExact_gmRepRat hS; rw [Nat.even_iff] at h₁ h₂ ⊢; omega
  toIsTensorIdeal :=
    { toIsLeftTensorIdeal :=
        { prop_tensor := fun X Y _ hY ↦ by
            rw [evenDimGmRep_iff] at hY ⊢; change Even (Module.finrank ℚ (X ⊗[ℚ] Y))
            rw [Module.finrank_tensorProduct]; exact hY.mul_left _ }
      toIsRightTensorIdeal :=
        { prop_tensor := fun X Y hX _ ↦ by
            rw [evenDimGmRep_iff] at hX ⊢; change Even (Module.finrank ℚ (X ⊗[ℚ] Y))
            rw [Module.finrank_tensorProduct]; exact hX.mul_right _ } }
  prop_of_tensor_self hX := by
    rw [evenDimGmRep_iff] at hX ⊢; change Even (Module.finrank ℚ (_ ⊗[ℚ] _)) at hX
    rw [Module.finrank_tensorProduct, Nat.even_mul, or_self] at hX; exact hX

private theorem finrank_unit_gmRepRat : Module.finrank ℚ (𝟙_ GmRepRat) = 1 :=
  Module.finrank_self ℚ

private theorem two_eq_single_one :
    (2 : MonoidAlgebra ℤ (Multiplicative ℤ)) =
      MonoidAlgebra.single (1 : Multiplicative ℤ) (2 : ℤ) := by
  ext g
  rw [show (2 : MonoidAlgebra ℤ (Multiplicative ℤ)) = 1 + 1 by ring, MonoidAlgebra.coeff_add,
    Finsupp.add_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single]
  by_cases hg : (1 : Multiplicative ℤ) = g <;> simp [hg]

private theorem evenDimGmRep_gmTwo : evenDimGmRep gmTwo := by
  rw [evenDimGmRep_iff]
  have hsum := sum_gmWeightChar_coeff gmTwo
  rw [gmWeightChar_gmTwo, two_eq_single_one, MonoidAlgebra.coeff_single,
    Finsupp.sum_single_index rfl] at hsum
  have hfin : Module.finrank ℚ gmTwo = 2 := by exact_mod_cast hsum.symm
  rw [hfin]; exact ⟨1, rfl⟩

private theorem evenDimGmRep_gmOnePlusT : evenDimGmRep gmOnePlusT := by
  rw [evenDimGmRep_iff]
  have hsum := sum_gmWeightChar_coeff gmOnePlusT
  rw [gmWeightChar_gmOnePlusT, MonoidAlgebra.coeff_add,
    Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hsum
  have hfin : Module.finrank ℚ gmOnePlusT = 2 := by exact_mod_cast hsum.symm
  rw [hfin]; exact ⟨1, rfl⟩

private def charRadDivProp (Z : GmRepRat) : ObjectProperty GmRepRat :=
  fun W ↦ ∃ (m : ℕ) (g : MonoidAlgebra ℤ (Multiplicative ℤ)),
    (gmWeightChar W) ^ (m + 1) = gmWeightChar Z * g

private theorem dvd_add_pow_of_dvd_pows {R : Type*} [CommRing R] {z x y : R} {m n : ℕ}
    (hx : z ∣ x ^ (m + 1)) (hy : z ∣ y ^ (n + 1)) :
    z ∣ (x + y) ^ ((m + n + 1) + 1) := by
  rw [add_pow]
  refine Finset.dvd_sum fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  by_cases hkm : m + 1 ≤ k
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hx (pow_dvd_pow x hkm)) _) _
  · have hkn : n + 1 ≤ (m + n + 1) + 1 - k := by omega
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hy (pow_dvd_pow y hkn)) _) _

private theorem isLiteralRadicalTensorIdeal_charRadDivProp (Z : GmRepRat) :
    IsLiteralRadicalTensorIdeal (ExactStructure.abelian GmRepRat) (charRadDivProp Z) where
  exists_zero := ⟨0, isZero_zero _, 0, 0, by rw [gmWeightChar_of_isZero (isZero_zero _)]; simp⟩
  of_iso e := fun ⟨m, g, hg⟩ ↦ ⟨m, g, by rw [← gmWeightChar_of_iso e, hg]⟩
  prop_biprod := fun ⟨m, g, hg⟩ ⟨n, h, hh⟩ ↦ by
    obtain ⟨q, hq⟩ := dvd_add_pow_of_dvd_pows ⟨g, hg⟩ ⟨h, hh⟩
    exact ⟨m + n + 1, q, by rw [gmWeightChar_biprod, hq]⟩
  prop_X₂ hS := fun ⟨m, g, hg⟩ ⟨n, h, hh⟩ ↦ by
    rw [ExactStructure.abelian_conflation] at hS
    obtain ⟨q, hq⟩ := dvd_add_pow_of_dvd_pows ⟨g, hg⟩ ⟨h, hh⟩
    exact ⟨m + n + 1, q, by rw [gmWeightChar_shortExact hS, hq]⟩
  prop_X₁ {S} hS := fun ⟨m, g, hg⟩ ⟨n, h, hh⟩ ↦ by
    rw [ExactStructure.abelian_conflation] at hS
    have hsub : gmWeightChar S.X₁ = gmWeightChar S.X₂ + (-gmWeightChar S.X₃) := by
      have := gmWeightChar_shortExact hS; linear_combination -this
    have hneg : gmWeightChar Z ∣ (-gmWeightChar S.X₃) ^ (n + 1) := by
      rw [neg_eq_neg_one_mul, mul_pow]; exact dvd_mul_of_dvd_right ⟨h, hh⟩ _
    obtain ⟨q, hq⟩ := dvd_add_pow_of_dvd_pows ⟨g, hg⟩ hneg
    exact ⟨m + n + 1, q, by rw [hsub, hq]⟩
  prop_X₃ {S} hS := fun ⟨m, g, hg⟩ ⟨n, h, hh⟩ ↦ by
    rw [ExactStructure.abelian_conflation] at hS
    have hsub : gmWeightChar S.X₃ = gmWeightChar S.X₂ + (-gmWeightChar S.X₁) := by
      have := gmWeightChar_shortExact hS; linear_combination -this
    have hneg : gmWeightChar Z ∣ (-gmWeightChar S.X₁) ^ (m + 1) := by
      rw [neg_eq_neg_one_mul, mul_pow]; exact dvd_mul_of_dvd_right ⟨g, hg⟩ _
    obtain ⟨q, hq⟩ := dvd_add_pow_of_dvd_pows ⟨h, hh⟩ hneg
    exact ⟨n + m + 1, q, by rw [hsub, hq]⟩
  toIsTensorIdeal :=
    { toIsLeftTensorIdeal :=
        { prop_tensor := fun X _ _ ⟨m, g, hg⟩ ↦
            ⟨m, gmWeightChar X ^ (m + 1) * g, by rw [gmWeightChar_tensor, mul_pow, hg]; ring⟩ }
      toIsRightTensorIdeal :=
        { prop_tensor := fun _ Y ⟨m, g, hg⟩ _ ↦
            ⟨m, g * gmWeightChar Y ^ (m + 1), by rw [gmWeightChar_tensor, mul_pow, hg]; ring⟩ } }
  prop_of_tensor_self := fun ⟨m, g, hg⟩ ↦ by
    refine ⟨2 * m + 1, g, ?_⟩
    rw [gmWeightChar_tensor, ← pow_two, ← pow_mul] at hg
    have hexp : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rwa [← hexp]

private theorem charRadDivProp_of_literalRadicalGen {Z W : GmRepRat}
    (hW : literalRadicalGen (ExactStructure.abelian GmRepRat) Z W) :
    charRadDivProp Z W := by
  let _ : IsLiteralRadicalTensorIdeal (ExactStructure.abelian GmRepRat) (charRadDivProp Z) :=
    isLiteralRadicalTensorIdeal_charRadDivProp Z
  exact ((literalRadicalGen_le_iff (ExactStructure.abelian GmRepRat)).mpr ⟨0, 1, by simp⟩) W hW

private theorem coeff_mul_max_and_min {p q : MonoidAlgebra ℤ (Multiplicative ℤ)}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    let hpS : p.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
      (fun h ↦ hp (MonoidAlgebra.coeff_injective (by simpa using h)))
    let hqS : q.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
      (fun h ↦ hq (MonoidAlgebra.coeff_injective (by simpa using h)))
    (p * q).coeff (p.coeff.support.max' hpS * q.coeff.support.max' hqS) =
        p.coeff (p.coeff.support.max' hpS) * q.coeff (q.coeff.support.max' hqS) ∧
      (p * q).coeff (p.coeff.support.min' hpS * q.coeff.support.min' hqS) =
        p.coeff (p.coeff.support.min' hpS) * q.coeff (q.coeff.support.min' hqS) := by
  intro hpS hqS
  set a₁ := p.coeff.support.max' hpS; set b₁ := q.coeff.support.max' hqS
  set a₀ := p.coeff.support.min' hpS; set b₀ := q.coeff.support.min' hqS
  have hmax : UniqueMul p.coeff.support q.coeff.support a₁ b₁ := fun a b ha hb heq ↦
    ⟨by_contra fun hne ↦ ne_of_lt (mul_lt_mul_of_lt_of_le
        (lt_of_le_of_ne (Finset.le_max' _ a ha) hne) (Finset.le_max' _ b hb)) heq,
      by_contra fun hne ↦ ne_of_lt (mul_lt_mul_of_le_of_lt
        (Finset.le_max' _ a ha) (lt_of_le_of_ne (Finset.le_max' _ b hb) hne)) heq⟩
  have hmin : UniqueMul p.coeff.support q.coeff.support a₀ b₀ := fun a b ha hb heq ↦
    ⟨by_contra fun hne ↦ ne_of_gt (mul_lt_mul_of_lt_of_le
        (lt_of_le_of_ne (Finset.min'_le _ a ha) (Ne.symm hne)) (Finset.min'_le _ b hb)) heq,
      by_contra fun hne ↦ ne_of_gt (mul_lt_mul_of_le_of_lt
        (Finset.min'_le _ a ha) (lt_of_le_of_ne (Finset.min'_le _ b hb) (Ne.symm hne))) heq⟩
  exact ⟨MonoidAlgebra.coeff_mul_mul_of_uniqueMul hmax,
    MonoidAlgebra.coeff_mul_mul_of_uniqueMul hmin⟩

private theorem eq_single_of_dvd_two_pow {p : MonoidAlgebra ℤ (Multiplicative ℤ)}
    (hnonneg : ∀ g, 0 ≤ p.coeff g) {m : ℕ} {q : MonoidAlgebra ℤ (Multiplicative ℤ)}
    (hdvd : (2 : MonoidAlgebra ℤ (Multiplicative ℤ)) ^ (m + 1) = p * q) :
    ∃ (k : ℤ) (r : ℕ), p = MonoidAlgebra.single (Multiplicative.ofAdd k) ((2 : ℤ) ^ r) := by
  have h2pow : (2 : MonoidAlgebra ℤ (Multiplicative ℤ)) ^ (m + 1) =
      MonoidAlgebra.single (1 : Multiplicative ℤ) ((2 : ℤ) ^ (m + 1)) := by
    rw [two_eq_single_one, MonoidAlgebra.single_pow, one_pow]
  have h2ne : (2 : MonoidAlgebra ℤ (Multiplicative ℤ)) ^ (m + 1) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun x : MonoidAlgebra ℤ (Multiplicative ℤ) ↦ x.coeff 1)
      (h2pow.symm.trans h0)
    simp at hc
  have hp : p ≠ 0 := fun h ↦ h2ne (by rw [hdvd, h, zero_mul])
  have hq : q ≠ 0 := fun h ↦ h2ne (by rw [hdvd, h, mul_zero])
  have hpS : p.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun h ↦ hp (MonoidAlgebra.coeff_injective (by simpa using h)))
  have hqS : q.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun h ↦ hq (MonoidAlgebra.coeff_injective (by simpa using h)))
  obtain ⟨hmax_eq, hmin_eq⟩ := coeff_mul_max_and_min hp hq
  set a₁ := p.coeff.support.max' hpS; set b₁ := q.coeff.support.max' hqS
  set a₀ := p.coeff.support.min' hpS; set b₀ := q.coeff.support.min' hqS
  have hmax_ne : (p * q).coeff (a₁ * b₁) ≠ 0 := hmax_eq ▸ mul_ne_zero
    (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hpS))
    (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hqS))
  have hmin_ne : (p * q).coeff (a₀ * b₀) ≠ 0 := hmin_eq ▸ mul_ne_zero
    (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hpS))
    (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hqS))
  have hmax_one : a₁ * b₁ = 1 := by_contra fun hne ↦ by
    rw [← hdvd, h2pow, MonoidAlgebra.coeff_single] at hmax_ne
    exact hmax_ne (Finsupp.single_eq_of_ne hne)
  have hmin_one : a₀ * b₀ = 1 := by_contra fun hne ↦ by
    rw [← hdvd, h2pow, MonoidAlgebra.coeff_single] at hmin_ne
    exact hmin_ne (Finsupp.single_eq_of_ne hne)
  have ha_eq : a₀ = a₁ := by_contra fun hne ↦ by
    have hlt : a₀ * b₀ < a₁ * b₁ := mul_lt_mul_of_lt_of_le
      (lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem _ hpS)) hne)
      (Finset.min'_le _ _ (Finset.max'_mem _ hqS))
    rw [hmin_one, hmax_one] at hlt; exact lt_irrefl _ hlt
  have hsupp : ∀ g, g ≠ a₁ → p.coeff g = 0 := fun g hg ↦ by_contra fun hne ↦ by
    have hmem : g ∈ p.coeff.support := Finsupp.mem_support_iff.mpr hne
    exact hg (le_antisymm (Finset.le_max' _ g hmem) (ha_eq ▸ Finset.min'_le _ g hmem))
  have hp_single : p = MonoidAlgebra.single a₁ (p.coeff a₁) := by
    ext g; rw [MonoidAlgebra.coeff_single]
    by_cases hg : a₁ = g
    · subst hg; simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm hg), hsupp g (Ne.symm hg)]
  have hcoeff_pos : 0 < p.coeff a₁ :=
    lt_of_le_of_ne (hnonneg a₁) (Ne.symm (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hpS)))
  have hmul : p.coeff a₁ * q.coeff b₁ = (2 : ℤ) ^ (m + 1) := by
    have hc := congrArg (fun x : MonoidAlgebra ℤ (Multiplicative ℤ) ↦ x.coeff (a₁ * b₁))
      (hdvd.symm.trans h2pow)
    rwa [hmax_eq, hmax_one, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hc
  have hdvd_nat : (p.coeff a₁).natAbs ∣ 2 ^ (m + 1) := by
    simpa using Int.natAbs_dvd_natAbs.mpr
      (⟨q.coeff b₁, hmul.symm⟩ : p.coeff a₁ ∣ (2 : ℤ) ^ (m + 1))
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_nat
  have hpa : p.coeff a₁ = (2 : ℤ) ^ r := by
    have : ((p.coeff a₁).natAbs : ℤ) = p.coeff a₁ := Int.natAbs_of_nonneg (le_of_lt hcoeff_pos)
    rw [← this, hr]; push_cast; rfl
  exact ⟨Multiplicative.toAdd a₁, r, by simpa [hpa] using hp_single⟩

private theorem iso_of_char_single_eq {Z W : GmRepRat} {k : ℤ} {c : ℕ}
    (hZ : gmWeightChar Z = MonoidAlgebra.single (Multiplicative.ofAdd k) (c : ℤ))
    (hW : gmWeightChar W = MonoidAlgebra.single (Multiplicative.ofAdd k) (c : ℤ)) :
    Nonempty (Z ≅ W) := by
  have hdimZ : Module.finrank ℚ Z = c := by
    have hsum := sum_gmWeightChar_coeff Z
    rw [hZ, MonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl] at hsum
    exact_mod_cast hsum.symm
  have hdimW : Module.finrank ℚ W = c := by
    have hsum := sum_gmWeightChar_coeff W
    rw [hW, MonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl] at hsum
    exact_mod_cast hsum.symm
  have htopZ : Comodule.weightSpace ℚ (Multiplicative ℤ) Z (Multiplicative.ofAdd k) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hc := gmWeightChar_coeff Z (Multiplicative.ofAdd k)
    rw [hZ, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hc
    exact (by exact_mod_cast hc.symm : _ = c).trans hdimZ.symm
  have htopW : Comodule.weightSpace ℚ (Multiplicative ℤ) W (Multiplicative.ofAdd k) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hc := gmWeightChar_coeff W (Multiplicative.ofAdd k)
    rw [hW, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hc
    exact (by exact_mod_cast hc.symm : _ = c).trans hdimW.symm
  let e : Z ≃ₗ[ℚ] W := LinearEquiv.ofFinrankEq Z W (hdimZ.trans hdimW.symm)
  refine ⟨FGComoduleCat.isoOfLinearEquiv e (LinearMap.ext fun z ↦ ?_)⟩
  have hz : z ∈ Comodule.weightSpace ℚ (Multiplicative ℤ) Z (Multiplicative.ofAdd k) := by
    rw [htopZ]; trivial
  have hez : e z ∈ Comodule.weightSpace ℚ (Multiplicative ℤ) W (Multiplicative.ofAdd k) := by
    rw [htopW]; trivial
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Comodule.mem_weightSpace.mp hz, Comodule.mem_weightSpace.mp hez, TensorProduct.map_tmul]
  rfl

private theorem literalRadicalGen_eq_top_of_char_single_one {Z : GmRepRat} {k : ℤ}
    (hchar : gmWeightChar Z = MonoidAlgebra.single (Multiplicative.ofAdd k) 1) :
    literalRadicalGen (ExactStructure.abelian GmRepRat) Z = ⊤ := by
  obtain ⟨e1⟩ := iso_of_char_single_eq (W := gmWeightLine k) (c := 1) (by simpa using hchar)
    (by simp)
  have htchar : gmWeightChar (gmWeightLine k ⊗ gmWeightLine (-k)) =
      MonoidAlgebra.single (Multiplicative.ofAdd (0 : ℤ)) ((1 : ℕ) : ℤ) := by
    rw [gmWeightChar_tensor, gmWeightChar_gmWeightLine, gmWeightChar_gmWeightLine,
      MonoidAlgebra.single_mul_single, ← ofAdd_add, add_neg_cancel, mul_one]; simp
  have huchar : gmWeightChar (𝟙_ GmRepRat) =
      MonoidAlgebra.single (Multiplicative.ofAdd (0 : ℤ)) ((1 : ℕ) : ℤ) := by
    rw [gmWeightChar_unit, MonoidAlgebra.one_def, ofAdd_zero]; simp
  obtain ⟨e2⟩ := iso_of_char_single_eq htchar huchar
  rw [literalRadicalGen_eq_top_iff]
  have hL : literalRadicalGen (ExactStructure.abelian GmRepRat) Z (gmWeightLine k) :=
    (literalRadicalGen (ExactStructure.abelian GmRepRat) Z).prop_of_iso e1
      (prop_literalRadicalGen_self _ Z)
  exact (literalRadicalGen (ExactStructure.abelian GmRepRat) Z).prop_of_iso e2
    ((literalRadicalGen (ExactStructure.abelian GmRepRat) Z).prop_tensor_right hL
      (gmWeightLine (-k)))

/-- If `gmTwo` and `gmOnePlusT` both lie in `literalRadicalGen Z` for `Z : GmRepRat`, then
`literalRadicalGen Z = ⊤`. -/
theorem literalRadicalGen_eq_top_of_gmTwo_gmOnePlusT {Z : GmRepRat}
    (hTwo : literalRadicalGen (ExactStructure.abelian GmRepRat) Z gmTwo)
    (hOneT : literalRadicalGen (ExactStructure.abelian GmRepRat) Z gmOnePlusT) :
    literalRadicalGen (ExactStructure.abelian GmRepRat) Z = ⊤ := by
  obtain ⟨m, g, hg⟩ := charRadDivProp_of_literalRadicalGen hTwo
  rw [gmWeightChar_gmTwo] at hg
  obtain ⟨k, r, hZ⟩ := eq_single_of_dvd_two_pow (gmWeightChar_coeff_nonneg Z) hg
  obtain ⟨n, h, hh⟩ := charRadDivProp_of_literalRadicalGen hOneT
  rw [gmWeightChar_gmOnePlusT, hZ] at hh
  have hpow : ∀ d : ℕ, ((1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1 :
      MonoidAlgebra ℤ (Multiplicative ℤ)) ^ d).coeff (1 : Multiplicative ℤ) = 1 ∧
      ∀ j : ℤ, j < 0 → ((1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1 :
        MonoidAlgebra ℤ (Multiplicative ℤ)) ^ d).coeff (Multiplicative.ofAdd j) = 0 := by
    intro d
    induction d with
    | zero =>
      refine ⟨by simp [MonoidAlgebra.one_def], fun j hj ↦ ?_⟩
      rw [pow_zero, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne fun heq ↦ by
        have h0j : j = 0 := by simpa using congrArg Multiplicative.toAdd heq
        omega
    | succ d ih =>
      rw [pow_succ, mul_add, mul_one]
      have hshift : ∀ j : ℤ,
          (((1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1 :
            MonoidAlgebra ℤ (Multiplicative ℤ)) ^ d) *
            MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1).coeff
            (Multiplicative.ofAdd j) =
          ((1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1 :
            MonoidAlgebra ℤ (Multiplicative ℤ)) ^ d).coeff (Multiplicative.ofAdd (j - 1)) := by
        intro j
        rw [MonoidAlgebra.coeff_mul_single_apply, mul_one]
        rw [show Multiplicative.ofAdd j * (Multiplicative.ofAdd (1 : ℤ))⁻¹ =
          Multiplicative.ofAdd (j - 1) by rw [← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]]
      refine ⟨?_, fun j hj ↦ ?_⟩
      · rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, ih.1]
        have h0 : (1 : Multiplicative ℤ) = Multiplicative.ofAdd (0 : ℤ) := rfl
        rw [h0, hshift 0, show (0 : ℤ) - 1 = -1 by norm_num, ih.2 (-1) (by omega), add_zero]
      · rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, ih.2 j hj, hshift j,
          ih.2 (j - 1) (by omega), add_zero]
  have hc := congrArg (fun x : MonoidAlgebra ℤ (Multiplicative ℤ) ↦
    x.coeff (1 : Multiplicative ℤ)) hh
  rw [(hpow (n + 1)).1, MonoidAlgebra.coeff_single_mul_apply] at hc
  have hr0 : r = 0 := by
    have hnat : 2 ^ r ∣ 1 := by
      simpa using Int.natAbs_dvd_natAbs.mpr
        (⟨h.coeff ((Multiplicative.ofAdd k)⁻¹ * 1), hc⟩ : ((2 : ℤ) ^ r) ∣ 1)
    rcases r with _ | r'
    · rfl
    · have hle : 2 ^ (r' + 1) ≤ 1 := Nat.le_of_dvd Nat.one_pos hnat
      have hge : 2 ≤ 2 ^ (r' + 1) :=
        (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos _))
      omega
  rw [hr0, pow_zero] at hZ
  exact literalRadicalGen_eq_top_of_char_single_one hZ

/-- The canonical image of `evenDimGmRep` inside `LiteralPrincipalRadicalPoset` is **not** an
`Order.Ideal`: it contains `ofObj gmTwo` and `ofObj gmOnePlusT`, whose only common upper bound
is `⊤`, yet `⊤` does not lie in the image. -/
theorem not_isIdeal_image_evenDimGmRep :
    ¬ Order.IsIdeal
      {a : LiteralPrincipalRadicalPoset (ExactStructure.abelian GmRepRat) |
        ∃ W : GmRepRat, a = LiteralPrincipalRadicalPoset.ofObj W ∧ evenDimGmRep W} := by
  let E := ExactStructure.abelian GmRepRat
  intro hIdeal
  obtain ⟨c, ⟨Z, rfl, hZeven⟩, hle1, hle2⟩ := hIdeal.Directed
    (LiteralPrincipalRadicalPoset.ofObj (E := E) gmTwo) ⟨gmTwo, rfl, evenDimGmRep_gmTwo⟩
    (LiteralPrincipalRadicalPoset.ofObj (E := E) gmOnePlusT)
    ⟨gmOnePlusT, rfl, evenDimGmRep_gmOnePlusT⟩
  have htop : literalRadicalGen E Z = ⊤ :=
    literalRadicalGen_eq_top_of_gmTwo_gmOnePlusT
      ((LiteralPrincipalRadicalPoset.ofObj_le_iff gmTwo _).mp hle1)
      ((LiteralPrincipalRadicalPoset.ofObj_le_iff gmOnePlusT _).mp hle2)
  let _ : IsLiteralRadicalTensorIdeal E evenDimGmRep := isLiteralRadicalTensorIdeal_evenDimGmRep
  have hunit : evenDimGmRep (𝟙_ GmRepRat) :=
    ((literalRadicalGen_le_iff E).mpr hZeven) _ (by rw [htop]; trivial)
  rw [evenDimGmRep_iff, finrank_unit_gmRepRat] at hunit
  exact Nat.not_even_one hunit

private theorem gmTwo_tensor_pow_in_gen (r : ℕ) (hr : 1 ≤ r) :
    ∃ W : GmRepRat, literalRadicalGen (ExactStructure.abelian GmRepRat) gmTwo W ∧
      gmWeightChar W = MonoidAlgebra.single (1 : Multiplicative ℤ) ((2 : ℤ) ^ r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases r with _ | r'
    · exact ⟨gmTwo, prop_literalRadicalGen_self _ gmTwo, by
        rw [gmWeightChar_gmTwo, pow_one, two_eq_single_one]⟩
    · obtain ⟨W, hWmem, hWchar⟩ := ih (Nat.succ_pos _)
      exact ⟨W ⊗ gmTwo,
        (literalRadicalGen (ExactStructure.abelian GmRepRat) gmTwo).prop_tensor_right hWmem gmTwo,
        by rw [gmWeightChar_tensor, hWchar, gmWeightChar_gmTwo, two_eq_single_one,
          MonoidAlgebra.single_mul_single, one_mul, ← pow_succ]⟩

/-- `ofObj gmTwo` is a coatom of
`LiteralPrincipalRadicalPoset (ExactStructure.abelian GmRepRat)`. -/
theorem isCoatom_ofObj_gmTwo :
    IsCoatom
      (LiteralPrincipalRadicalPoset.ofObj (E := ExactStructure.abelian GmRepRat) gmTwo) := by
  let E := ExactStructure.abelian GmRepRat
  let _ : IsLiteralRadicalTensorIdeal E evenDimGmRep := isLiteralRadicalTensorIdeal_evenDimGmRep
  constructor
  · intro htop
    have heven1 : evenDimGmRep (𝟙_ GmRepRat) :=
      ((literalRadicalGen_le_iff E).mpr evenDimGmRep_gmTwo) _
        ((LiteralPrincipalRadicalPoset.eq_top_iff_mem_unit _).mp htop)
    rw [evenDimGmRep_iff, finrank_unit_gmRepRat] at heven1
    exact Nat.not_even_one heven1
  · intro A hlt
    obtain ⟨Z, hZcarrier⟩ := A.exists_gen
    have hA_eq : A = LiteralPrincipalRadicalPoset.ofObj (E := E) Z :=
      LiteralPrincipalRadicalPoset.ext fun X ↦ by
        rw [hZcarrier, LiteralPrincipalRadicalPoset.carrier_ofObj]
    subst hA_eq
    obtain ⟨m, g, hg⟩ := charRadDivProp_of_literalRadicalGen
      ((LiteralPrincipalRadicalPoset.ofObj_le_iff gmTwo _).mp (le_of_lt hlt))
    rw [gmWeightChar_gmTwo] at hg
    obtain ⟨k, r, hZchar⟩ := eq_single_of_dvd_two_pow (gmWeightChar_coeff_nonneg Z) hg
    rcases r with _ | r'
    · rw [pow_zero] at hZchar
      have htop : literalRadicalGen E Z = ⊤ := literalRadicalGen_eq_top_of_char_single_one hZchar
      exact (LiteralPrincipalRadicalPoset.eq_top_iff_mem_unit _).mpr
        (by change literalRadicalGen E Z (𝟙_ GmRepRat); rw [htop]; trivial)
    · exfalso
      obtain ⟨W, hWmem, hWchar⟩ := gmTwo_tensor_pow_in_gen (r' + 1) (Nat.succ_pos _)
      have hTWchar : gmWeightChar (gmWeightLine k ⊗ W) =
          MonoidAlgebra.single (Multiplicative.ofAdd k) (((2 ^ (r' + 1) : ℕ) : ℤ)) := by
        rw [gmWeightChar_tensor, gmWeightChar_gmWeightLine, hWchar, MonoidAlgebra.single_mul_single,
          mul_one, one_mul]; push_cast; rfl
      obtain ⟨e⟩ := iso_of_char_single_eq (by rw [hZchar]; push_cast; rfl) hTWchar
      have hZ_in_Two : literalRadicalGen E gmTwo Z :=
        (literalRadicalGen E gmTwo).prop_of_iso e.symm
          ((literalRadicalGen E gmTwo).prop_tensor_left (gmWeightLine k) hWmem)
      exact (not_le_of_gt hlt) ((LiteralPrincipalRadicalPoset.ofObj_le_iff Z _).mpr hZ_in_Two)

/-- In the lattice of literal radical tensor ideals of `GmRepRat`, `literalRadicalGen gmTwo` is
strictly contained in `evenDimGmRep`. -/
theorem literalRadicalGen_gmTwo_lt_evenDimGmRep :
    literalRadicalGen (ExactStructure.abelian GmRepRat) gmTwo < evenDimGmRep := by
  let E := ExactStructure.abelian GmRepRat
  let _ : IsLiteralRadicalTensorIdeal E evenDimGmRep := isLiteralRadicalTensorIdeal_evenDimGmRep
  rw [lt_iff_le_not_ge]
  refine ⟨(literalRadicalGen_le_iff E).mpr evenDimGmRep_gmTwo, fun hle ↦ ?_⟩
  have htop : literalRadicalGen E gmTwo = ⊤ :=
    literalRadicalGen_eq_top_of_gmTwo_gmOnePlusT (prop_literalRadicalGen_self E gmTwo)
      (hle gmOnePlusT evenDimGmRep_gmOnePlusT)
  have hunit : evenDimGmRep (𝟙_ GmRepRat) :=
    ((literalRadicalGen_le_iff E).mpr evenDimGmRep_gmTwo) _ (by rw [htop]; trivial)
  rw [evenDimGmRep_iff, finrank_unit_gmRepRat] at hunit
  exact Nat.not_even_one hunit

/-- `evenDimGmRep` is strictly below `⊤`. -/
theorem evenDimGmRep_lt_top : evenDimGmRep < (⊤ : ObjectProperty GmRepRat) := by
  rw [lt_iff_le_not_ge]
  refine ⟨le_top, fun hle ↦ ?_⟩
  have hunit : evenDimGmRep (𝟙_ GmRepRat) := hle (𝟙_ GmRepRat) trivial
  rw [evenDimGmRep_iff, finrank_unit_gmRepRat] at hunit
  exact Nat.not_even_one hunit

end CounterexampleGmRep

end Papers.arxiv_2307_12391
