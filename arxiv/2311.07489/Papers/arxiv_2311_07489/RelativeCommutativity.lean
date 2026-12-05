module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Shan Deval, Tim Van der Linden, "Twisted
   Commutators and Internal Crossed Modules", arXiv:2311.07489,
   https://arxiv.org/abs/2311.07489v1, DOI: https://doi.org/10.32513/asetmj/1932200824027.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.SemiAbelian.AlgebraicallyCoherent
public import PaperLib.CategoryTheory.SemiAbelian.HuqCommutator
public import Mathlib.CategoryTheory.Subobject.Limits

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.GroupTheory.Perm.Fin

/-!
# Relative Commutativity, Normal Categories, and Relative Commutators

This module formalizes Section 2.1 and Section 2.2 of Bo Shan Deval and Tim Van der Linden,
*Twisted Commutators and Internal Crossed Modules* (`arXiv:2311.07489v1`), developing commutativity
relative to a cospan `(k, s)`, normal categories, the relative cosmash product and relative
commutator `[f, g]_{k,s}`, direct-image preservation, detection of relative commutativity by
triviality of the relative commutator, classical examples (zero cospans, identity cospans and
difference objects, subtraction structures, and the Higgins/Huq commutator), and non-abelian
realizations in `GrpCat`.

## Main declarations
- `Papers.arxiv_2311_07489.RelCommute`, `Papers.arxiv_2311_07489.relCommute_iff`,
  `Papers.arxiv_2311_07489.RelCommute.symm`,
  `Papers.arxiv_2311_07489.huqCooperate_iff_relCommute`,
  `Papers.arxiv_2311_07489.RelCommute.cooperator_unique`:
  relative commutativity with respect to a cospan `(k, s)`, connection to `HuqCooperate`, and
  uniqueness of cooperators for jointly strongly epimorphic cospans.
- `Papers.arxiv_2311_07489.relCommute_of_isZero`, `Papers.arxiv_2311_07489.relCommute_zero_iff`,
  `Papers.arxiv_2311_07489.relCommute_id_id_iff`, `Papers.arxiv_2311_07489.HasSubtractorAlong`,
  `Papers.arxiv_2311_07489.hasSubtractorAlong_iff`, `Papers.arxiv_2311_07489.HasSubtractor`,
  `Papers.arxiv_2311_07489.hasSubtractor_iff`: examples of relative commutativity for zero
  cospans, identity cospans, and subtraction structures.
- `Papers.arxiv_2311_07489.RelCommute.comp_right`,
  `Papers.arxiv_2311_07489.RelCommute.isCooperator_comp_right`,
  `Papers.arxiv_2311_07489.RelCommute.of_comp_mono`,
  `Papers.arxiv_2311_07489.relCommute_comp_right_iff`,
  `Papers.arxiv_2311_07489.RelCommute.comp_left`,
  `Papers.arxiv_2311_07489.relCommute_prod_lift_comp`: postcomposition, monic cancellation, and
  precomposition laws for relative commutativity.
- `Papers.arxiv_2311_07489.IsNormalCategory`, `Papers.arxiv_2311_07489.isNormalCategory_iff`,
  `Papers.arxiv_2311_07489.IsNormalCategory.regular`,
  `Papers.arxiv_2311_07489.IsNormalCategory.normalEpi`,
  `Papers.arxiv_2311_07489.IsNormalCategory.isColimitCokernelCofork`,
  `Papers.arxiv_2311_07489.isNormalCategory_of_isHomological`,
  `Papers.arxiv_2311_07489.isNormalCategory_of_isSemiAbelian`:
  normal categories, cokernel property of `kernel.ι f`, and inheritance from homological and
  semi-abelian categories.
- `Papers.arxiv_2311_07489.relCosmashObj`, `Papers.arxiv_2311_07489.relCosmashι`,
  `Papers.arxiv_2311_07489.relCommutator`, `Papers.arxiv_2311_07489.higginsCommutator`,
  `Papers.arxiv_2311_07489.relCommutator_comp_right`,
  `Papers.arxiv_2311_07489.relCommute_iff_relCommutator_eq_bot`,
  `Papers.arxiv_2311_07489.relCommutator_of_isZero`, `Papers.arxiv_2311_07489.differenceObj`,
  `Papers.arxiv_2311_07489.differenceι`,
  `Papers.arxiv_2311_07489.relCommutator_id_id_eq_bot_iff`:
  relative cosmash products, relative and Higgins commutators, direct-image compatibility,
  detection of relative commutativity, and zero/difference-object examples.

## Source correspondence
References labels in
`Twisted_Commutators_and_Internal_Crossed_Modules.tex`:
- `\label{def:rel commutativity}` ↔ `Papers.arxiv_2311_07489.RelCommute`,
  `Papers.arxiv_2311_07489.relCommute_iff`, `Papers.arxiv_2311_07489.RelCommute.symm`,
  `Papers.arxiv_2311_07489.huqCooperate_iff_relCommute`
- `\label{exs:commutativity}` ↔ `Papers.arxiv_2311_07489.relCommute_of_isZero`,
  `Papers.arxiv_2311_07489.relCommute_zero_iff`, `Papers.arxiv_2311_07489.relCommute_id_id_iff`,
  `Papers.arxiv_2311_07489.HasSubtractorAlong`,
  `Papers.arxiv_2311_07489.hasSubtractorAlong_iff`, `Papers.arxiv_2311_07489.HasSubtractor`,
  `Papers.arxiv_2311_07489.hasSubtractor_iff`
- `\label{rem:unital}` ↔ `Papers.arxiv_2311_07489.RelCommute.cooperator_unique`,
  `Papers.arxiv_2311_07489.isJointlyStronglyEpi_prod_lift_of_isProtomodular`
- `\label{prop:postcomp commutativity}` ↔ `Papers.arxiv_2311_07489.RelCommute.comp_right`,
  `Papers.arxiv_2311_07489.RelCommute.isCooperator_comp_right`,
  `Papers.arxiv_2311_07489.RelCommute.exists_cooperator_of_comp_mono`,
  `Papers.arxiv_2311_07489.RelCommute.of_comp_mono`,
  `Papers.arxiv_2311_07489.relCommute_comp_right_iff`
- `\label{prop:precomp commutativity}` ↔ `Papers.arxiv_2311_07489.RelCommute.comp_left`,
  `Papers.arxiv_2311_07489.RelCommute.isCooperator_comp_left`,
  `Papers.arxiv_2311_07489.relCommute_prod_lift_comp`
- Section 2.2 (Normal categories) ↔ `Papers.arxiv_2311_07489.IsNormalCategory`,
  `Papers.arxiv_2311_07489.isNormalCategory_iff`,
  `Papers.arxiv_2311_07489.IsNormalCategory.regular`,
  `Papers.arxiv_2311_07489.IsNormalCategory.normalEpi`,
  `Papers.arxiv_2311_07489.IsNormalCategory.isColimitCokernelCofork`,
  `Papers.arxiv_2311_07489.isNormalCategory_of_isHomological`,
  `Papers.arxiv_2311_07489.isNormalCategory_of_isSemiAbelian`
- `\label{def:rel commutator}` ↔ `Papers.arxiv_2311_07489.relCosmashObj`,
  `Papers.arxiv_2311_07489.relCosmashι`, `Papers.arxiv_2311_07489.relCosmashι_def`,
  `Papers.arxiv_2311_07489.relCommutator`, `Papers.arxiv_2311_07489.higginsCommutator`,
  `Papers.arxiv_2311_07489.relCommutator_eq_bot_iff_comp_eq_zero`,
  `Papers.arxiv_2311_07489.higginsCommutator_eq_bot_iff_huqCooperate`
- Section 2.2 Proposition (direct images, L481--509) ↔
  `Papers.arxiv_2311_07489.relCommutator_comp_right`
- `\label{prop:rel commutativity}` ↔ `Papers.arxiv_2311_07489.relCommute_iff_relCommutator_eq_bot`
- Section 2.2 Examples (L543--562) ↔ `Papers.arxiv_2311_07489.relCommutator_of_isZero`,
  `Papers.arxiv_2311_07489.differenceObj`, `Papers.arxiv_2311_07489.differenceι`,
  `Papers.arxiv_2311_07489.differenceι_def`,
  `Papers.arxiv_2311_07489.relCommutator_id_id_eq_bot_iff`

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2311_07489

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject

universe v u

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc kernel.lift_ι kernel.lift_ι_assoc
  coprod.inl_desc coprod.inr_desc coprod.inl_desc_assoc coprod.inr_desc_assoc
  Limits.prod.lift_fst Limits.prod.lift_snd Limits.prod.lift_fst_assoc Limits.prod.lift_snd_assoc

section RelativeCommutativity
variable {C : Type u} [Category.{v} C]

/-- Two coterminal morphisms `f : X ⟶ Y` and `g : B ⟶ Y` commute relatively to a cospan
`k : X ⟶ A`, `s : B ⟶ A` if there exists a cooperator `φ : A ⟶ Y` such that `k ≫ φ = f` and
`s ≫ φ = g`. -/
def RelCommute {X A B Y : C} (k : X ⟶ A) (s : B ⟶ A) (f : X ⟶ Y) (g : B ⟶ Y) : Prop :=
  ∃ φ : A ⟶ Y, k ≫ φ = f ∧ s ≫ φ = g

/-- Definitional characterization of `RelCommute`. -/
@[grind =]
lemma relCommute_iff {X A B Y : C} (k : X ⟶ A) (s : B ⟶ A) (f : X ⟶ Y) (g : B ⟶ Y) :
    RelCommute k s f g ↔ ∃ φ : A ⟶ Y, k ≫ φ = f ∧ s ≫ φ = g :=
  Iff.rfl

/-- Symmetry of relative commutativity: `RelCommute k s f g` implies `RelCommute s k g f`. -/
lemma RelCommute.symm {X A B Y : C} {k : X ⟶ A} {s : B ⟶ A} {f : X ⟶ Y} {g : B ⟶ Y}
    (h : RelCommute k s f g) : RelCommute s k g f :=
  let ⟨φ, hφk, hφs⟩ := h
  ⟨φ, hφs, hφk⟩

/-- Classical Huq cooperation `HuqCooperate f g` is relative commutativity with respect to the
canonical product cospan `(prod.lift (𝟙 X) 0, prod.lift 0 (𝟙 B))`. -/
lemma huqCooperate_iff_relCommute [HasZeroMorphisms C] [HasBinaryProducts C]
    {X B Y : C} (f : X ⟶ Y) (g : B ⟶ Y) :
    HuqCooperate f g ↔
      RelCommute (Limits.prod.lift (𝟙 X) 0) (Limits.prod.lift 0 (𝟙 B)) f g := by
  rw [huqCooperate_iff, relCommute_iff]

/-- In a category with equalizers, if `(k, s)` is jointly strongly epimorphic, then any
`(k, s)`-cooperator of `f` and `g` is unique. -/
lemma RelCommute.cooperator_unique [HasEqualizers C] {X A B Y : C}
    {k : X ⟶ A} {s : B ⟶ A} (hks : IsJointlyStronglyEpi k s) {f : X ⟶ Y} {g : B ⟶ Y}
    {φ₁ φ₂ : A ⟶ Y} (h₁k : k ≫ φ₁ = f) (h₁s : s ≫ φ₁ = g)
    (h₂k : k ≫ φ₂ = f) (h₂s : s ≫ φ₂ = g) : φ₁ = φ₂ :=
  hks.hom_ext (h₁k.trans h₂k.symm) (h₁s.trans h₂s.symm)

/-- In any regular pointed-protomodular category with binary coproducts, the canonical product
cospan `(prod.lift (𝟙 X) 0, prod.lift 0 (𝟙 B))` is jointly strongly epimorphic (so the category is
unital). -/
lemma isJointlyStronglyEpi_prod_lift_of_isProtomodular [HasZeroMorphisms C] [Regular C]
    [HasBinaryCoproducts C] (hP : IsProtomodular C) (X B : C) :
    IsJointlyStronglyEpi (Limits.prod.lift (𝟙 X) 0 : X ⟶ X ⨯ B)
      (Limits.prod.lift 0 (𝟙 B) : B ⟶ X ⨯ B) := by
  rw [isJointlyStronglyEpi_iff_strongEpi_coprod_desc, ← coprodToProd_def]
  have hreg : IsRegularEpi (coprodToProd X B) := isRegularEpi_coprodToProd hP X B
  have := hreg.regularEpi.some
  infer_instance

/-- When the cospan vertex `A` is a zero object in a category with zero morphisms, `f` and `g`
`(k, s)`-commute if and only if both `f = 0` and `g = 0`. -/
lemma relCommute_of_isZero [HasZeroMorphisms C] {X A B Y : C} (hA : IsZero A)
    (k : X ⟶ A) (s : B ⟶ A) (f : X ⟶ Y) (g : B ⟶ Y) :
    RelCommute k s f g ↔ f = 0 ∧ g = 0 := by
  rw [relCommute_iff]
  refine ⟨fun ⟨φ, hφk, hφs⟩ ↦ ?_, fun ⟨hf, hg⟩ ↦ ⟨0, by simp [hf], by simp [hg]⟩⟩
  have hφ : φ = 0 := hA.eq_of_src φ 0
  exact ⟨by rw [← hφk, hφ, comp_zero], by rw [← hφs, hφ, comp_zero]⟩

/-- Specialization of `relCommute_of_isZero` to the chosen zero object `(0 : C)`. -/
@[simp]
lemma relCommute_zero_iff [HasZeroMorphisms C] [HasZeroObject C] {X B Y : C}
    (k : X ⟶ (0 : C)) (s : B ⟶ (0 : C)) (f : X ⟶ Y) (g : B ⟶ Y) :
    RelCommute k s f g ↔ f = 0 ∧ g = 0 :=
  relCommute_of_isZero (isZero_zero C) k s f g

/-- Two coterminal morphisms `(𝟙 X, 𝟙 X)`-commute if and only if they are equal. -/
@[simp, grind =]
lemma relCommute_id_id_iff {X Y : C} (f g : X ⟶ Y) :
    RelCommute (𝟙 X) (𝟙 X) f g ↔ f = g := by
  rw [relCommute_iff]
  exact ⟨fun ⟨φ, h₁, h₂⟩ ↦ by rw [← h₁, ← h₂], fun h ↦ ⟨f, id_comp f, by rw [id_comp, h]⟩⟩

/-- In a category with zero morphisms and binary products, `f : X ⟶ Y` admits a subtractor along
`g : Y ⟶ Z` if `g` and `0 : X ⟶ Z` commute relatively to the cospan
`((𝟙 Y, 0), (f, 𝟙 X)) : Y ⟶ Y ⨯ X ⟵ X`. -/
def HasSubtractorAlong [HasZeroMorphisms C] [HasBinaryProducts C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  RelCommute (Limits.prod.lift (𝟙 Y) 0) (Limits.prod.lift f (𝟙 X)) g (0 : X ⟶ Z)

/-- Definitional unfolding of `HasSubtractorAlong` in terms of `RelCommute`. -/
lemma hasSubtractorAlong_def [HasZeroMorphisms C] [HasBinaryProducts C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    HasSubtractorAlong f g =
      RelCommute (Limits.prod.lift (𝟙 Y) 0) (Limits.prod.lift f (𝟙 X)) g (0 : X ⟶ Z) := by
  rfl

/-- Characterization of `HasSubtractorAlong` by an explicit subtractor morphism `φ : Y ⨯ X ⟶ Z`. -/
@[simp, grind =]
lemma hasSubtractorAlong_iff [HasZeroMorphisms C] [HasBinaryProducts C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    HasSubtractorAlong f g ↔
      ∃ φ : Y ⨯ X ⟶ Z, Limits.prod.lift (𝟙 Y) 0 ≫ φ = g ∧ Limits.prod.lift f (𝟙 X) ≫ φ = 0 :=
  Iff.rfl

/-- In a category with zero morphisms and binary products, `f : X ⟶ Y` admits a subtractor if it
admits a subtractor along `𝟙 Y`. -/
def HasSubtractor [HasZeroMorphisms C] [HasBinaryProducts C] {X Y : C} (f : X ⟶ Y) : Prop :=
  HasSubtractorAlong f (𝟙 Y)

/-- Definitional unfolding of `HasSubtractor`. -/
lemma hasSubtractor_def [HasZeroMorphisms C] [HasBinaryProducts C] {X Y : C} (f : X ⟶ Y) :
    HasSubtractor f = HasSubtractorAlong f (𝟙 Y) := by
  rfl

/-- Characterization of `HasSubtractor` by an explicit subtractor morphism `φ : Y ⨯ X ⟶ Y`. -/
@[simp, grind =]
lemma hasSubtractor_iff [HasZeroMorphisms C] [HasBinaryProducts C] {X Y : C} (f : X ⟶ Y) :
    HasSubtractor f ↔
      ∃ φ : Y ⨯ X ⟶ Y, Limits.prod.lift (𝟙 Y) 0 ≫ φ = 𝟙 Y ∧ Limits.prod.lift f (𝟙 X) ≫ φ = 0 :=
  Iff.rfl

/-- Postcomposing a `(k, s)`-cooperator `φ` with `h : Y ⟶ Z` yields a `(k, s)`-cooperator for
`f ≫ h` and `g ≫ h`. -/
lemma RelCommute.isCooperator_comp_right {X A B Y Z : C} {k : X ⟶ A} {s : B ⟶ A}
    {f : X ⟶ Y} {g : B ⟶ Y} {φ : A ⟶ Y} (hk : k ≫ φ = f) (hs : s ≫ φ = g) (h : Y ⟶ Z) :
    k ≫ (φ ≫ h) = f ≫ h ∧ s ≫ (φ ≫ h) = g ≫ h :=
  ⟨by rw [← assoc, hk], by rw [← assoc, hs]⟩

/-- Postcomposition preserves relative commutativity. -/
lemma RelCommute.comp_right {X A B Y Z : C} {k : X ⟶ A} {s : B ⟶ A} {f : X ⟶ Y} {g : B ⟶ Y}
    (hfg : RelCommute k s f g) (h : Y ⟶ Z) : RelCommute k s (f ≫ h) (g ≫ h) :=
  let ⟨φ, hφk, hφs⟩ := hfg
  ⟨φ ≫ h, RelCommute.isCooperator_comp_right hφk hφs h⟩

/-- In a category with pullbacks, if `(k, s)` is jointly strongly epimorphic and `h : Y ⟶ Z` is a
monomorphism, then any `(k, s)`-cooperator `φ'` of `f ≫ h` and `g ≫ h` factors through `h` as
`φ ≫ h = φ'` for a `(k, s)`-cooperator `φ` of `f` and `g`. -/
theorem RelCommute.exists_cooperator_of_comp_mono [HasPullbacks C] {X A B Y Z : C}
    {k : X ⟶ A} {s : B ⟶ A} (hks : IsJointlyStronglyEpi k s)
    {f : X ⟶ Y} {g : B ⟶ Y} {h : Y ⟶ Z} [Mono h] {φ' : A ⟶ Z}
    (hk : k ≫ φ' = f ≫ h) (hs : s ≫ φ' = g ≫ h) :
    ∃ φ : A ⟶ Y, k ≫ φ = f ∧ s ≫ φ = g ∧ φ ≫ h = φ' := by
  let m : Limits.pullback φ' h ⟶ A := pullback.fst φ' h
  have : Mono m := pullback.fst_of_mono
  have : IsIso m := hks m
    ⟨pullback.lift k f hk, pullback.lift_fst k f hk⟩
    ⟨pullback.lift s g hs, pullback.lift_fst s g hs⟩
  let φ : A ⟶ Y := inv m ≫ pullback.snd φ' h
  have hφh : φ ≫ h = φ' := by
    dsimp [φ, m]
    rw [assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  exact ⟨φ, (cancel_mono h).mp (by rw [assoc, hφh, hk]),
    (cancel_mono h).mp (by rw [assoc, hφh, hs]), hφh⟩

/-- In a category with pullbacks, relative commutativity cancels on the right along a monomorphism
when the cospan `(k, s)` is jointly strongly epimorphic. -/
theorem RelCommute.of_comp_mono [HasPullbacks C] {X A B Y Z : C}
    {k : X ⟶ A} {s : B ⟶ A} (hks : IsJointlyStronglyEpi k s)
    {f : X ⟶ Y} {g : B ⟶ Y} {h : Y ⟶ Z} [Mono h]
    (hcomp : RelCommute k s (f ≫ h) (g ≫ h)) : RelCommute k s f g := by
  obtain ⟨φ', hk, hs⟩ := hcomp
  obtain ⟨φ, hφk, hφs, _⟩ := RelCommute.exists_cooperator_of_comp_mono hks hk hs
  exact ⟨φ, hφk, hφs⟩

/-- In a category with pullbacks, if `(k, s)` is jointly strongly epimorphic and `h` is a
monomorphism, then `f ≫ h` and `g ≫ h` `(k, s)`-commute if and only if `f` and `g` do. -/
theorem relCommute_comp_right_iff [HasPullbacks C] {X A B Y Z : C}
    {k : X ⟶ A} {s : B ⟶ A} (hks : IsJointlyStronglyEpi k s)
    (f : X ⟶ Y) (g : B ⟶ Y) (h : Y ⟶ Z) [Mono h] :
    RelCommute k s (f ≫ h) (g ≫ h) ↔ RelCommute k s f g :=
  ⟨fun hc ↦ hc.of_comp_mono hks, fun hc ↦ hc.comp_right h⟩

/-- Precomposition with explicit cooperators: if `ψ : A' ⟶ A` is a `(k', s')`-cooperator of
`x ≫ k` and `y ≫ s`, and `φ : A ⟶ Y` is a `(k, s)`-cooperator of `f` and `g`, then `ψ ≫ φ` is a
`(k', s')`-cooperator of `x ≫ f` and `y ≫ g`. -/
lemma RelCommute.isCooperator_comp_left {X' A' B' X A B Y : C}
    {k' : X' ⟶ A'} {s' : B' ⟶ A'} {k : X ⟶ A} {s : B ⟶ A}
    {x : X' ⟶ X} {y : B' ⟶ B} {f : X ⟶ Y} {g : B ⟶ Y}
    {ψ : A' ⟶ A} {φ : A ⟶ Y} (hxk : k' ≫ ψ = x ≫ k) (hys : s' ≫ ψ = y ≫ s)
    (hkf : k ≫ φ = f) (hsg : s ≫ φ = g) :
    k' ≫ (ψ ≫ φ) = x ≫ f ∧ s' ≫ (ψ ≫ φ) = y ≫ g :=
  ⟨by rw [← assoc, hxk, assoc, hkf], by rw [← assoc, hys, assoc, hsg]⟩

/-- Precomposition property for relative commutativity. -/
theorem RelCommute.comp_left {X' A' B' X A B Y : C}
    {k' : X' ⟶ A'} {s' : B' ⟶ A'} {k : X ⟶ A} {s : B ⟶ A}
    {x : X' ⟶ X} {y : B' ⟶ B} {f : X ⟶ Y} {g : B ⟶ Y}
    (hxy : RelCommute k' s' (x ≫ k) (y ≫ s)) (hfg : RelCommute k s f g) :
    RelCommute k' s' (x ≫ f) (y ≫ g) :=
  let ⟨ψ, hxk, hys⟩ := hxy
  let ⟨φ, hkf, hsg⟩ := hfg
  ⟨ψ ≫ φ, RelCommute.isCooperator_comp_left hxk hys hkf hsg⟩

/-- In the classical product case, `x ≫ (𝟙 X, 0)` and `y ≫ (0, 𝟙 B)` automatically commute
relatively to `((𝟙 X', 0), (0, 𝟙 B'))` with cooperator `Limits.prod.map x y`. -/
lemma relCommute_prod_lift_comp [HasZeroMorphisms C] [HasBinaryProducts C]
    {X' B' X B : C} (x : X' ⟶ X) (y : B' ⟶ B) :
    RelCommute (Limits.prod.lift (𝟙 X') 0) (Limits.prod.lift 0 (𝟙 B'))
      (x ≫ Limits.prod.lift (𝟙 X) 0) (y ≫ Limits.prod.lift 0 (𝟙 B)) :=
  ⟨Limits.prod.map x y,
    Limits.prod.hom_ext (by simp) (by simp),
    Limits.prod.hom_ext (by simp) (by simp)⟩

end RelativeCommutativity

section NormalCategories
variable {C : Type u} [Category.{v} C]

variable (C) in
/-- A category `C` with zero morphisms is a normal category if it is a regular category in which
every regular epimorphism is a normal epimorphism. -/
def IsNormalCategory [HasZeroMorphisms C] : Prop :=
  Nonempty (Regular C) ∧ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsRegularEpi f → Nonempty (NormalEpi f)

/-- Definitional characterization of `IsNormalCategory`. -/
@[grind =]
lemma isNormalCategory_iff [HasZeroMorphisms C] :
    IsNormalCategory C ↔
      Nonempty (Regular C) ∧ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsRegularEpi f → Nonempty (NormalEpi f) :=
  Iff.rfl

namespace IsNormalCategory
variable [HasZeroMorphisms C]

/-- Extract a `Regular C` structure from `IsNormalCategory C`. -/
lemma regular (hN : IsNormalCategory C) : Regular C := hN.1.some

/-- In a normal category, every regular epimorphism admits a `NormalEpi` witness. -/
lemma normalEpi (hN : IsNormalCategory C) {X Y : C} (f : X ⟶ Y) [hf : IsRegularEpi f] :
    Nonempty (NormalEpi f) :=
  hN.2 f hf

/-- In a normal category, every regular epimorphism `f : X ⟶ Y` admitting a kernel is a cokernel
of `kernel.ι f`. -/
noncomputable def isColimitCokernelCofork (hN : IsNormalCategory C) {X Y : C} (f : X ⟶ Y)
    [HasKernel f] [IsRegularEpi f] :
    IsColimit (CokernelCofork.ofπ f (kernel.condition f)) := by
  let ne : NormalEpi f := Classical.choice (hN.normalEpi f)
  have hfac : ne.g = kernel.lift f ne.g ne.w ≫ kernel.ι f := (kernel.lift_ι f ne.g ne.w).symm
  let desc (s : CokernelCofork (kernel.ι f)) : Y ⟶ s.pt :=
    ne.isColimit.desc (CokernelCofork.ofπ s.π (by rw [hfac, assoc, s.condition, comp_zero]))
  have hdesc (s : CokernelCofork (kernel.ι f)) : f ≫ desc s = s.π :=
    Cofork.IsColimit.π_desc ne.isColimit
  have : Epi f := (IsRegularEpi.getStruct f).epi
  exact Cofork.IsColimit.mk _ desc hdesc
    fun s m hm ↦ (cancel_epi f).mp (hm.trans (hdesc s).symm)

end IsNormalCategory

/-- Every homological category with zero morphisms is a normal category. -/
theorem isNormalCategory_of_isHomological [HasZeroMorphisms C] (hH : IsHomological C) :
    IsNormalCategory C := by
  have := hH.regular
  have hP := hH.isProtomodular
  refine ⟨⟨‹Regular C›⟩, fun {X Y} f hf ↦ ?_⟩
  have hse : IsShortExact (kernel.ι f) f :=
    (isShortExact_iff _ _).mpr ⟨kernel.condition f, ⟨kernelIsKernel f⟩, hf⟩
  exact ⟨{
    W := kernel f
    g := kernel.ι f
    w := kernel.condition f
    isColimit := hse.isColimitCokernelCofork hP }⟩

/-- Every semi-abelian category is a normal category. -/
theorem isNormalCategory_of_isSemiAbelian [HasZeroMorphisms C] (hS : IsSemiAbelian C) :
    IsNormalCategory C :=
  isNormalCategory_of_isHomological hS.isHomological

end NormalCategories

section RelativeCommutators
variable {C : Type u} [Category.{v} C]

/-- The `(k, s)`-cosmash product `X ◇_{k,s} B` of a cospan `k : X ⟶ A`, `s : B ⟶ A` is the
kernel object of `coprod.desc k s : X ⨿ B ⟶ A`. -/
noncomputable abbrev relCosmashObj [HasZeroMorphisms C] {X A B : C} (k : X ⟶ A) (s : B ⟶ A)
    [HasBinaryCoproduct X B] [HasKernel (coprod.desc k s)] : C :=
  kernel (coprod.desc k s)

/-- Definitional unfolding of `relCosmashObj`. -/
lemma relCosmashObj_def [HasZeroMorphisms C] {X A B : C} (k : X ⟶ A) (s : B ⟶ A)
    [HasBinaryCoproduct X B] [HasKernel (coprod.desc k s)] :
    relCosmashObj k s = kernel (coprod.desc k s) :=
  rfl

/-- The canonical kernel inclusion `ι_{k,s} : relCosmashObj k s ⟶ X ⨿ B`. -/
noncomputable def relCosmashι [HasZeroMorphisms C] {X A B : C} (k : X ⟶ A) (s : B ⟶ A)
    [HasBinaryCoproduct X B] [HasKernel (coprod.desc k s)] :
    relCosmashObj k s ⟶ X ⨿ B :=
  kernel.ι (coprod.desc k s)

/-- Definitional unfolding of `relCosmashι`. -/
lemma relCosmashι_def [HasZeroMorphisms C] {X A B : C} (k : X ⟶ A) (s : B ⟶ A)
    [HasBinaryCoproduct X B] [HasKernel (coprod.desc k s)] :
    relCosmashι k s = kernel.ι (coprod.desc k s) := by
  rfl

/-- The canonical inclusion `relCosmashι k s` is a monomorphism. -/
instance relCosmashι_mono [HasZeroMorphisms C] {X A B : C} (k : X ⟶ A) (s : B ⟶ A)
    [HasBinaryCoproduct X B] [HasKernel (coprod.desc k s)] :
    Mono (relCosmashι k s) := by
  rw [relCosmashι_def]
  infer_instance

/-- The canonical composite `relCosmashι k s ≫ coprod.desc k s` vanishes. -/
@[simp, reassoc]
lemma relCosmashι_desc [HasZeroMorphisms C] {X A B : C} (k : X ⟶ A) (s : B ⟶ A)
    [HasBinaryCoproduct X B] [HasKernel (coprod.desc k s)] :
    relCosmashι k s ≫ coprod.desc k s = 0 :=
  kernel.condition (coprod.desc k s)

/-- The `(k, s)`-commutator `[f, g]_{k,s}` of two coterminal morphisms `f : X ⟶ Y` and
`g : B ⟶ Y` is the image subobject of `relCosmashι k s ≫ coprod.desc f g` in `Subobject Y`. -/
noncomputable def relCommutator [HasZeroMorphisms C] [HasImages C] {X A B Y : C}
    (k : X ⟶ A) (s : B ⟶ A) [HasBinaryCoproduct X B] [HasKernel (coprod.desc k s)]
    (f : X ⟶ Y) (g : B ⟶ Y) : Subobject Y :=
  imageSubobject (relCosmashι k s ≫ coprod.desc f g)

/-- Definitional unfolding of `relCommutator`. -/
lemma relCommutator_def [HasZeroMorphisms C] [HasImages C] {X A B Y : C}
    (k : X ⟶ A) (s : B ⟶ A) [HasBinaryCoproduct X B] [HasKernel (coprod.desc k s)]
    (f : X ⟶ Y) (g : B ⟶ Y) :
    relCommutator k s f g = imageSubobject (relCosmashι k s ≫ coprod.desc f g) := by
  rfl

/-- The classical Higgins commutator `[f, g]` of two coterminal morphisms `f : X ⟶ Y` and
`g : B ⟶ Y` is their relative commutator along the product cospan `((𝟙 X, 0), (0, 𝟙 B))`. -/
noncomputable def higginsCommutator [HasZeroMorphisms C] [HasBinaryProducts C] [HasImages C]
    {X B Y : C} [HasBinaryCoproduct X B]
    [HasKernel (coprod.desc (Limits.prod.lift (𝟙 X) 0) (Limits.prod.lift 0 (𝟙 B)))]
    (f : X ⟶ Y) (g : B ⟶ Y) : Subobject Y :=
  relCommutator (Limits.prod.lift (𝟙 X) 0) (Limits.prod.lift 0 (𝟙 B)) f g

/-- Definitional unfolding of `higginsCommutator`. -/
lemma higginsCommutator_def [HasZeroMorphisms C] [HasBinaryProducts C] [HasImages C]
    {X B Y : C} [HasBinaryCoproduct X B]
    [HasKernel (coprod.desc (Limits.prod.lift (𝟙 X) 0) (Limits.prod.lift 0 (𝟙 B)))]
    (f : X ⟶ Y) (g : B ⟶ Y) :
    higginsCommutator f g =
      relCommutator (Limits.prod.lift (𝟙 X) 0) (Limits.prod.lift 0 (𝟙 B)) f g := by
  rfl

/-- In a pointed category with images, the relative commutator `relCommutator k s f g` is `⊥` if
and only if `relCosmashι k s ≫ coprod.desc f g = 0`. -/
theorem relCommutator_eq_bot_iff_comp_eq_zero [HasZeroMorphisms C] [HasZeroObject C] [HasImages C]
    {X A B Y : C} (k : X ⟶ A) (s : B ⟶ A) [HasBinaryCoproduct X B] [HasKernel (coprod.desc k s)]
    (f : X ⟶ Y) (g : B ⟶ Y) :
    relCommutator k s f g = ⊥ ↔ relCosmashι k s ≫ coprod.desc f g = 0 := by
  rw [relCommutator_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, imageSubobject_zero]⟩
  have harrow : (imageSubobject (relCosmashι k s ≫ coprod.desc f g)).arrow = 0 := by
    rw [h, Subobject.bot_arrow]
  rw [← imageSubobject_arrow_comp (relCosmashι k s ≫ coprod.desc f g), harrow, comp_zero]

/-- In a regular pointed-protomodular category, vanishing of the Higgins commutator
`higginsCommutator f g` is equivalent to `HuqCooperate f g`. -/
theorem higginsCommutator_eq_bot_iff_huqCooperate [HasZeroMorphisms C] [HasZeroObject C]
    [Regular C] [HasBinaryCoproducts C] (hP : IsProtomodular C)
    {X B Y : C} (f : X ⟶ Y) (g : B ⟶ Y) :
    higginsCommutator f g = ⊥ ↔ HuqCooperate f g := by
  rw [higginsCommutator_def, relCommutator_eq_bot_iff_comp_eq_zero,
    huqCooperate_iff_kernel_coprodToProd_comp_eq_zero hP]
  simp only [relCosmashι_def, coprodToProd_def]
  rfl

/-- Postcomposing a cospan `(k, s)` with an isomorphism `e : A ≅ A'` leaves `relCommutator`
invariant as a subobject of `Y`. -/
theorem relCommutator_comp_iso [HasZeroMorphisms C] [HasImages C] [HasEqualizers C]
    {X A A' B Y : C} (k : X ⟶ A) (s : B ⟶ A) (e : A ≅ A') [HasBinaryCoproduct X B]
    (f : X ⟶ Y) (g : B ⟶ Y) :
    relCommutator (k ≫ e.hom) (s ≫ e.hom) f g = relCommutator k s f g := by
  have hdesc : coprod.desc (k ≫ e.hom) (s ≫ e.hom) = coprod.desc k s ≫ e.hom :=
    coprod.hom_ext (by simp) (by simp)
  let isoK : kernel (coprod.desc (k ≫ e.hom) (s ≫ e.hom)) ≅ kernel (coprod.desc k s) :=
    { hom := kernel.lift (coprod.desc k s)
        (kernel.ι (coprod.desc (k ≫ e.hom) (s ≫ e.hom)))
        ((cancel_mono e.hom).mp (by
          rw [assoc, ← hdesc, kernel.condition, zero_comp]))
      inv := kernel.lift (coprod.desc (k ≫ e.hom) (s ≫ e.hom))
        (kernel.ι (coprod.desc k s))
        (by rw [hdesc, kernel.condition_assoc, zero_comp])
      hom_inv_id := equalizer.hom_ext (by simp)
      inv_hom_id := equalizer.hom_ext (by simp) }
  have hι : relCosmashι (k ≫ e.hom) (s ≫ e.hom) = isoK.hom ≫ relCosmashι k s := by
    simp [relCosmashι_def, isoK]
  have : IsIso isoK.hom := isoK.isIso_hom
  rw [relCommutator_def, relCommutator_def, hι, assoc]
  exact imageSubobject_iso_comp isoK.hom (relCosmashι k s ≫ coprod.desc f g)

/-- In a regular category with zero morphisms, direct images preserve relative commutators:
`[f ≫ h, g ≫ h]_{k,s} = (Subobject.exists h).obj [f, g]_{k,s}`. -/
theorem relCommutator_comp_right [HasZeroMorphisms C] [Regular C] {X A B Y Z : C}
    (k : X ⟶ A) (s : B ⟶ A) [HasBinaryCoproduct X B]
    (f : X ⟶ Y) (g : B ⟶ Y) (h : Y ⟶ Z) :
    relCommutator k s (f ≫ h) (g ≫ h) = (Subobject.«exists» h).obj (relCommutator k s f g) := by
  rw [relCommutator_def, relCommutator_def, Subobject.exists_eq_imageSubobject]
  let φ := relCosmashι k s ≫ coprod.desc f g
  have hcomp : relCosmashι k s ≫ coprod.desc (f ≫ h) (g ≫ h) = φ ≫ h := by
    dsimp [φ]
    rw [assoc]
    congr 1
    exact coprod.hom_ext (by simp) (by simp)
  rw [hcomp]
  let F := Regular.strongEpiMonoFactorisation φ
  let G := Regular.strongEpiMonoFactorisation ((imageSubobject φ).arrow ≫ h)
  have heq : Subobject.mk F.m = imageSubobject φ :=
    Subobject.mk_eq_imageSubobject_of_mono F.e F.m F.fac
  let eIso : F.I ≅ (imageSubobject φ : C) :=
    (Subobject.underlyingIso F.m).symm ≪≫ Subobject.isoOfEq _ _ heq
  have heIso_arrow : eIso.hom ≫ (imageSubobject φ).arrow = F.m := by
    dsimp [eIso]
    rw [assoc, Subobject.isoOfEq_hom, Subobject.ofLE_arrow, Subobject.underlyingIso_arrow]
  let e_img := factorThruImageSubobject φ
  have he_img_eq : e_img = F.e ≫ eIso.hom := (cancel_mono (imageSubobject φ).arrow).mp (by
    rw [imageSubobject_arrow_comp, assoc, heIso_arrow, F.fac])
  have : StrongEpi e_img := by rw [he_img_eq]; exact strongEpi_comp F.e eIso.hom
  have : StrongEpi (e_img ≫ G.e) := strongEpi_comp e_img G.e
  have hfac1 : (e_img ≫ G.e) ≫ G.m = φ ≫ h := by
    rw [assoc, G.fac, ← assoc, imageSubobject_arrow_comp]
  have h1 : imageSubobject (φ ≫ h) = Subobject.mk G.m :=
    (Subobject.mk_eq_imageSubobject_of_mono (e_img ≫ G.e) G.m hfac1).symm
  have h2 : imageSubobject ((imageSubobject φ).arrow ≫ h) = Subobject.mk G.m :=
    (Subobject.mk_eq_imageSubobject_of_mono G.e G.m G.fac).symm
  exact h1.trans h2.symm

/-- In a pointed normal category, two coterminal morphisms `f` and `g` commute relatively to a
jointly strongly epimorphic cospan `(k, s)` if and only if `[f, g]_{k,s} = ⊥`. -/
theorem relCommute_iff_relCommutator_eq_bot [HasZeroMorphisms C] [HasZeroObject C] [Regular C]
    (hN : IsNormalCategory C) {X A B Y : C} {k : X ⟶ A} {s : B ⟶ A}
    [HasBinaryCoproduct X B] (hks : IsJointlyStronglyEpi k s)
    (f : X ⟶ Y) (g : B ⟶ Y) :
    RelCommute k s f g ↔ relCommutator k s f g = ⊥ := by
  rw [relCommute_iff, relCommutator_eq_bot_iff_comp_eq_zero]
  have hstrong : StrongEpi (coprod.desc k s) :=
    (isJointlyStronglyEpi_iff_strongEpi_coprod_desc k s).mp hks
  have hreg : IsRegularEpi (coprod.desc k s) := isRegularEpi_of_strongEpi (coprod.desc k s)
  let hc : IsColimit (CokernelCofork.ofπ (coprod.desc k s) (kernel.condition (coprod.desc k s))) :=
    hN.isColimitCokernelCofork (coprod.desc k s)
  refine ⟨fun ⟨φ, hφk, hφs⟩ ↦ ?_, fun hzero ↦ ?_⟩
  · have hdesc : coprod.desc k s ≫ φ = coprod.desc f g :=
      coprod.hom_ext (by rw [coprod.inl_desc_assoc, hφk, coprod.inl_desc])
        (by rw [coprod.inr_desc_assoc, hφs, coprod.inr_desc])
    rw [← hdesc, relCosmashι_desc_assoc, zero_comp]
  · rw [relCosmashι_def] at hzero
    let φ : A ⟶ Y := hc.desc (CokernelCofork.ofπ (coprod.desc f g) hzero)
    have hφ : coprod.desc k s ≫ φ = coprod.desc f g := Cofork.IsColimit.π_desc hc
    exact ⟨φ, by rw [← coprod.inl_desc k s, assoc, hφ, coprod.inl_desc],
      by rw [← coprod.inr_desc k s, assoc, hφ, coprod.inr_desc]⟩

/-- When the cospan vertex `A` is a zero object, the relative commutator `[f, g]_{k,s}` equals
the image subobject of `coprod.desc f g : X ⨿ B ⟶ Y`. -/
theorem relCommutator_of_isZero [HasZeroMorphisms C] [HasImages C] [HasEqualizers C] {X A B Y : C}
    (hA : IsZero A) (k : X ⟶ A) (s : B ⟶ A) [HasBinaryCoproduct X B]
    (f : X ⟶ Y) (g : B ⟶ Y) :
    relCommutator k s f g = imageSubobject (coprod.desc f g) := by
  have hdesc : coprod.desc k s = 0 := hA.eq_of_tgt _ 0
  have hι : IsIso (relCosmashι k s) := by
    rw [relCosmashι_def]
    let e : (X ⨿ B) ≅ kernel (coprod.desc k s) :=
      { hom := kernel.lift (coprod.desc k s) (𝟙 (X ⨿ B)) (by rw [id_comp, hdesc])
        inv := kernel.ι (coprod.desc k s)
        hom_inv_id := kernel.lift_ι _ _ _
        inv_hom_id := equalizer.hom_ext (by rw [assoc, kernel.lift_ι, comp_id, id_comp]) }
    exact e.symm.isIso_hom
  rw [relCommutator_def]
  exact imageSubobject_iso_comp (relCosmashι k s) (coprod.desc f g)

/-- The difference object `D(X)` of an object `X` is the `(𝟙 X, 𝟙 X)`-cosmash product
`relCosmashObj (𝟙 X) (𝟙 X)`. -/
noncomputable abbrev differenceObj [HasZeroMorphisms C] (X : C)
    [HasBinaryCoproduct X X] [HasKernel (coprod.desc (𝟙 X) (𝟙 X))] : C :=
  relCosmashObj (𝟙 X) (𝟙 X)

/-- Definitional unfolding of `differenceObj`. -/
lemma differenceObj_def [HasZeroMorphisms C] (X : C)
    [HasBinaryCoproduct X X] [HasKernel (coprod.desc (𝟙 X) (𝟙 X))] :
    differenceObj X = relCosmashObj (𝟙 X) (𝟙 X) :=
  rfl

/-- The canonical kernel inclusion `δ_X : differenceObj X ⟶ X ⨿ X`. -/
noncomputable def differenceι [HasZeroMorphisms C] (X : C)
    [HasBinaryCoproduct X X] [HasKernel (coprod.desc (𝟙 X) (𝟙 X))] :
    differenceObj X ⟶ X ⨿ X :=
  relCosmashι (𝟙 X) (𝟙 X)

/-- Definitional unfolding of `differenceι`. -/
lemma differenceι_def [HasZeroMorphisms C] (X : C)
    [HasBinaryCoproduct X X] [HasKernel (coprod.desc (𝟙 X) (𝟙 X))] :
    differenceι X = relCosmashι (𝟙 X) (𝟙 X) := by
  rfl

/-- In a pointed normal category, the `(𝟙 X, 𝟙 X)`-commutator `[f, g]_{𝟙 X, 𝟙 X}` vanishes if
and only if `f = g`. -/
theorem relCommutator_id_id_eq_bot_iff [HasZeroMorphisms C] [HasZeroObject C] [Regular C]
    (hN : IsNormalCategory C) {X Y : C} [HasBinaryCoproduct X X]
    (f g : X ⟶ Y) :
    relCommutator (𝟙 X) (𝟙 X) f g = ⊥ ↔ f = g := by
  have hid : IsJointlyStronglyEpi (𝟙 X) (𝟙 X) :=
    (isJointlyStronglyEpi_iff (𝟙 X) (𝟙 X)).mpr fun _ m _ ⟨u, hu⟩ _ ↦
      ⟨⟨u, (cancel_mono m).mp (by rw [assoc, hu, comp_id, id_comp]), hu⟩⟩
  exact (relCommute_iff_relCommutator_eq_bot hN hid f g).symm.trans (relCommute_id_id_iff f g)

end RelativeCommutators

section Witnesses

private abbrev Perm3 : Type := Equiv.Perm (Fin 3)

/-- Non-abelian nontrivial witness in `GrpCat.{0}`: the classical Higgins commutator of `𝟙 S₃` and
`𝟙 S₃` is nontrivial (`≠ ⊥`). -/
theorem exists_nontrivial_relCommutator_ne_bot :
    let _ := GrpCat.isSemiAbelian.{0}.hasZeroObject
    let _ := GrpCat.isSemiAbelian.{0}.regular
    ∃ (X Y : GrpCat.{0}) (_ : Nontrivial X) (_ : Nontrivial Y) (f : X ⟶ Y) (g : X ⟶ Y),
      higginsCommutator f g ≠ ⊥ := by
  let _ := GrpCat.isSemiAbelian.{0}.hasZeroObject
  let _ := GrpCat.isSemiAbelian.{0}.regular
  let S : GrpCat.{0} := GrpCat.of Perm3
  have hnt : Nontrivial S := ⟨1, Equiv.swap 0 1, by decide⟩
  refine ⟨S, S, hnt, hnt, 𝟙 S, 𝟙 S, fun hbot ↦ ?_⟩
  rw [higginsCommutator_eq_bot_iff_huqCooperate GrpCat.isProtomodular (𝟙 S) (𝟙 S)] at hbot
  exact not_huqCooperate_id_perm_fin_three hbot

private abbrev swap01Subgroup : Subgroup Perm3 :=
  Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)

private def swap01Subtype : GrpCat.of swap01Subgroup ⟶ GrpCat.of Perm3 :=
  GrpCat.ofHom swap01Subgroup.subtype

private lemma swap01Subtype_ne_zero : swap01Subtype ≠ 0 := fun h ↦ by
  let σ : swap01Subgroup := ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩
  have h1 := ConcreteCategory.congr_hom h σ
  exact (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1) h1

/-- Non-abelian nontrivial positive witness in `GrpCat.{0}`: two nonzero homomorphisms into
$S_3$ with commuting images commute relatively to `(⟨𝟙 _, 0⟩, ⟨0, 𝟙 _⟩)` and have trivial
relative commutator. -/
theorem exists_nontrivial_relCommutator_eq_bot :
    let _ := GrpCat.isSemiAbelian.{0}.hasZeroObject
    let _ := GrpCat.isSemiAbelian.{0}.regular
    ∃ (X A B Y : GrpCat.{0}) (_ : Nontrivial X) (_ : Nontrivial A) (_ : Nontrivial B)
      (_ : Nontrivial Y) (k : X ⟶ A) (s : B ⟶ A) (f : X ⟶ Y) (g : B ⟶ Y),
      f ≠ 0 ∧ g ≠ 0 ∧
      IsJointlyStronglyEpi k s ∧ RelCommute k s f g ∧ relCommutator k s f g = ⊥ := by
  let _ := GrpCat.isSemiAbelian.{0}.hasZeroObject
  let _ := GrpCat.isSemiAbelian.{0}.regular
  let C2 : GrpCat.{0} := GrpCat.of swap01Subgroup
  let S : GrpCat.{0} := GrpCat.of Perm3
  have hntC2 : Nontrivial C2 :=
    ⟨1, ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩,
      fun h ↦ (by decide : (1 : Perm3) ≠ Equiv.swap 0 1) (congrArg Subtype.val h)⟩
  have hntS : Nontrivial S := ⟨1, Equiv.swap 0 1, by decide⟩
  let hN := isNormalCategory_of_isSemiAbelian GrpCat.isSemiAbelian.{0}
  let k : C2 ⟶ C2 ⨯ C2 := Limits.prod.lift (𝟙 C2) 0
  let s : C2 ⟶ C2 ⨯ C2 := Limits.prod.lift 0 (𝟙 C2)
  have hks : IsJointlyStronglyEpi k s :=
    isJointlyStronglyEpi_prod_lift_of_isProtomodular GrpCat.isProtomodular C2 C2
  let p₁ : C2 ⨯ C2 ⟶ C2 := Limits.prod.fst
  let p₂ : C2 ⨯ C2 ⟶ C2 := Limits.prod.snd
  have hntProd : Nontrivial (↑(C2 ⨯ C2)) :=
    ⟨k 1, k ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩, fun h ↦ by
      have hfst := congrArg p₁ h
      have h1 : p₁ (k 1) = 1 := ConcreteCategory.congr_hom (Limits.prod.lift_fst (𝟙 C2) 0) 1
      have h2 : p₁ (k ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩) =
          ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩ :=
        ConcreteCategory.congr_hom (Limits.prod.lift_fst (𝟙 C2) 0) _
      rw [h1, h2] at hfst
      exact (by decide : (1 : Perm3) ≠ Equiv.swap 0 1) (congrArg Subtype.val hfst)⟩
  have hcomm : ∀ a b : swap01Subgroup, a.1 * b.1 = b.1 * a.1 := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [Subgroup.mem_zpowers_iff] at ha hb
    obtain ⟨m, rfl⟩ := ha
    obtain ⟨n, rfl⟩ := hb
    exact zpow_mul_comm (Equiv.swap (0 : Fin 3) 1) m n
  let φ : C2 ⨯ C2 ⟶ S := GrpCat.ofHom
    { toFun := fun w ↦ (p₁ w).1 * (p₂ w).1
      map_one' := by rw [map_one p₁.hom, map_one p₂.hom]; exact mul_one 1
      map_mul' := fun u v ↦ by
        rw [map_mul p₁.hom, map_mul p₂.hom]
        change (p₁ u).1 * (p₁ v).1 * ((p₂ u).1 * (p₂ v).1) =
          (p₁ u).1 * (p₂ u).1 * ((p₁ v).1 * (p₂ v).1)
        rw [mul_assoc (p₁ u).1, ← mul_assoc (p₁ v).1, hcomm (p₁ v) (p₂ u),
          mul_assoc, mul_assoc] }
  have hkφ : k ≫ φ = swap01Subtype := ConcreteCategory.hom_ext _ _ fun x ↦ by
    have h1 : (p₁ (k x)).1 = x.1 :=
      congrArg Subtype.val (ConcreteCategory.congr_hom (Limits.prod.lift_fst (𝟙 C2) 0) x)
    have h2 : (p₂ (k x)).1 = 1 :=
      congrArg Subtype.val
        ((ConcreteCategory.congr_hom (Limits.prod.lift_snd (𝟙 C2) (0 : C2 ⟶ C2)) x).trans rfl)
    change (p₁ (k x)).1 * (p₂ (k x)).1 = x.1
    rw [h1, h2, mul_one]
  have hsφ : s ≫ φ = swap01Subtype := ConcreteCategory.hom_ext _ _ fun x ↦ by
    have h1 : (p₁ (s x)).1 = 1 :=
      congrArg Subtype.val
        ((ConcreteCategory.congr_hom (Limits.prod.lift_fst (0 : C2 ⟶ C2) (𝟙 C2)) x).trans rfl)
    have h2 : (p₂ (s x)).1 = x.1 :=
      congrArg Subtype.val (ConcreteCategory.congr_hom (Limits.prod.lift_snd 0 (𝟙 C2)) x)
    change (p₁ (s x)).1 * (p₂ (s x)).1 = x.1
    rw [h1, h2, one_mul]
  have hrel : RelCommute k s swap01Subtype swap01Subtype := ⟨φ, hkφ, hsφ⟩
  have hcomm_bot : relCommutator k s swap01Subtype swap01Subtype = ⊥ :=
    (relCommute_iff_relCommutator_eq_bot hN hks swap01Subtype swap01Subtype).mp hrel
  exact ⟨C2, C2 ⨯ C2, C2, S, hntC2, hntProd, hntC2, hntS, k, s, swap01Subtype, swap01Subtype,
    swap01Subtype_ne_zero, swap01Subtype_ne_zero, hks, hrel, hcomm_bot⟩

end Witnesses

end Papers.arxiv_2311_07489
