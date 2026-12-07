module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanija Mitrovic, Mahouton Norbert
   Hounkonnou, Paula Catarino, "Constructive semigroups with apartness -- a state of the art",
   arXiv:2304.07290, https://arxiv.org/abs/2304.07290v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel
public import Mathlib.Order.RelClasses
public import Mathlib.Order.Setoid.Basic

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Constructive Sets with Apartness, Distinguishing Subsets, and Relations in BISH

This module formalizes Section 3.1.1–3.1.3 of Mitrović, Hounkonnou, and Catarino,
*Constructive semigroups with apartness -- a state of the art* (`arXiv:2304.07290`).
Every theorem and lemma in this file is proved constructively using only `{propext, Quot.sound}`
and verified via `@[constructive_zf]` (zero `Classical.choice`).

## Main declarations

* `eqSetoid`, `eqSetoid_iff`: discrete `Setoid` on a type (`⊥`, equality as Bishop equivalence).
* `IsApartness`, `IsTightApartness`, `IsApartness.ext_left`, `IsApartness.ext`,
  `IsApartness.ne`, `IsTightApartness.not_mem_iff_equiv`, `IsApartness.ap5_iff_ap5'`:
  apartness and tight apartness relations on a `Setoid`, with extensionality and equivalence forms.
* `IsExtMap`, `IsSEMap`, `IsAInjective`, `IsSetoidInj`, `IsSetoidSurj`, `IsSetoidBij`,
  `IsSEInj`, `IsSESurj`, `IsSEBij`, `IsApartBij`: constructive extensionality, strong
  extensionality, injectivity, surjectivity, and apartness-bijectivity predicates on mappings.
* `SEMap`, `SEMap.id`, `SEMap.comp`, `seMapSetoid`, `seMapApart`, `thm_ch_msa_thm1_2`,
  `prodApart`, `instIsApartnessProd`, `instIsTightApartnessProd`, `subtypeSetoid`,
  `subtypeSetoid_def`, `subtypeSetoid_iff`: bundled strongly extensional mappings (`FunLike`),
  apartness on `SEMap X X apX apX`, product apartness on `S × T`, and induced subtype `Setoid`.
* `ApartMem`, `apartCompl`, `singletonApartCompl`, `mem_apartCompl_iff_subset_singleton`,
  `apartCompl_subset_compl`, `IsExtSubset`, `isExtSubset_eqSetoid`, `equivClass_isExtSubset`,
  `singletonApartCompl_isExtSubset`, `IsDSubset`, `IsSDSubset`, `IsQDSubset`,
  `senegcom_i_forward`, `senegcom_ii`, `senegcom_v_forward`: Bishop extensional subsets,
  distinguishing subsets, and forward implications of `senegcom`.
* `coDiag`, `coComp`, `coCompExists`, `IsAssociated`, `IsStronglyIrrefl`, `IsCotrans`,
  `IsCoantisymm`, `IsCoquasiorder`, `IsCoequiv`, `IsCoorder`, `IsRelExtensional`,
  `isIrrefl_iff_subset_coDiag`, `isCotrans_iff_subset_coComp`, `isCotrans_iff_isOrderConnected`,
  `isStronglyIrrefl_imp_irrefl`, `lemma_ch_msa_coComp_mono`, `lemma_ch_msa_pl2_i_left`,
  `lemma_ch_msa_pl2_i_right`, `lemma_ch_msa_pl2_ii`, `lemma_ch_msa_pl2`, `lemma_ch_msa_sepl2`,
  `lemma_ch_msa_reflexiveconsistent_i`, `lemma_ch_msa_reflexiveconsistent_ii`,
  `lemma_ch_msa_reflexiveconsistent_iii`, `lemma_ch_msa_reflexiveconsistent_iv`,
  `lemma_ch_msa_reflexiveconsistent`, `prop_ch_msa_senegcompl_i`, `prop_ch_msa_senegcompl_ii`,
  `prop_ch_msa_senegcompl_iii`, `prop_ch_msa_senegcompl`, `lemma_ch_msa_cun`: constructive binary
  relations, co-composition, and co-quasiorders.

## Source correspondence

* Section 3.1.1: `IsApartness`, `IsTightApartness`, `IsExtMap`, `IsSEMap`,
  `IsAInjective`, `IsSEInj`, `IsSESurj`, `IsSEBij`, `IsApartBij`, `SEMap`, `thm_ch_msa_thm1_2`,
  `prodApart`, `instIsApartnessProd`.
* Section 3.1.2: `ApartMem`, `apartCompl`, `singletonApartCompl`,
  `IsDSubset`, `IsSDSubset`, `IsQDSubset`, `senegcom_i_forward`, `senegcom_ii`,
  `senegcom_v_forward`.
* Section 3.1.3: `coDiag`, `coComp`, `IsAssociated`, `IsStronglyIrrefl`,
  `IsCotrans`, `IsCoantisymm`, `IsCoquasiorder`, `IsCoequiv`, `IsCoorder`,
  `lemma_ch_msa_coComp_mono`, `lemma_ch_msa_pl2*`, `lemma_ch_msa_sepl2*`,
  `lemma_ch_msa_reflexiveconsistent*`,
  `prop_ch_msa_senegcompl*`, `lemma_ch_msa_cun`.

## Formalization Notes

* Section 3.1.3 (main text of `arXiv:2304.07290`, line 1371) defines the
  co-composition `α * β` with `∃ y ∈ S` whereas the Appendix proofs of Lemma 9
  (`ch-msa-*properties`, line 3014) and Lemma 10 (`ch-msa-pl2`, line 3025) use `∀ y ∈ S`. We
  formalize the intended universal operation as `coComp` and preserve the existential variant as
  `coCompExists` for downstream counterexamples.
* Appendix proof of Lemma 12 (`ch-msa-reflexiveconsistent` (iii), lines 3061–3076) invokes strong
  irreflexivity (`α ⊆ #`), which is unnecessary: splitting by co-transitivity at the middle element
  `y` proves transitivity of `~α` constructively from co-transitivity of `α` and irreflexivity of
  `#` alone.
-/

public section

namespace Papers.arxiv_2304_07290

open scoped SetRel

/-! ### Section 3.1.1: Discrete `Setoid`, Apartness, and Tight Apartness -/

/-- Discrete `Setoid` on a type `S`, identifying Bishop equality `≈` with Lean equality `=`. -/
@[expose]
def eqSetoid (S : Type*) : Setoid S := ⊥

/-- Unfolding lemma for `eqSetoid`. -/
@[constructive_zf]
theorem eqSetoid_def (S : Type*) : eqSetoid S = ⊥ := rfl

/-- In `eqSetoid S`, the setoid relation coincides with propositional equality. -/
@[constructive_zf, simp]
theorem eqSetoid_iff {S : Type*} {x y : S} : (eqSetoid S).r x y ↔ x = y := Iff.rfl

/-- An apartness relation `ap` on a Bishop set `(S, ≈)` is irreflexive, symmetric, cotransitive,
and extensional with respect to `≈`. -/
class IsApartness {S : Type*} [Setoid S] (ap : SetRel S S) : Prop where
  /-- Axiom (Ap1): no element is apart from itself. -/
  irrefl : ∀ x : S, (x, x) ∉ ap
  /-- Axiom (Ap2): apartness is symmetric. -/
  symm : ∀ ⦃x y : S⦄, (x, y) ∈ ap → (y, x) ∈ ap
  /-- Axiom (Ap3): apartness is cotransitive. -/
  cotrans : ∀ ⦃x y z : S⦄, (x, z) ∈ ap → (x, y) ∈ ap ∨ (y, z) ∈ ap
  /-- Axiom (Ap5): apartness is extensional in its right argument with respect to `≈`. -/
  ext_right : ∀ ⦃x y z : S⦄, (x, y) ∈ ap → y ≈ z → (x, z) ∈ ap

/-- A tight apartness relation on `(S, ≈)` additionally satisfies (Ap4): `¬ (x # y) → x ≈ y`. -/
class IsTightApartness {S : Type*} [Setoid S] (ap : SetRel S S) : Prop
    extends IsApartness ap where
  /-- Axiom (Ap4): elements not apart are equivalent. -/
  tight : ∀ ⦃x y : S⦄, (x, y) ∉ ap → x ≈ y

/-- Characterization of `IsApartness ap` by its four axioms. -/
@[constructive_zf]
theorem isApartness_iff {S : Type*} [Setoid S] {ap : SetRel S S} :
    IsApartness ap ↔
      (∀ x : S, (x, x) ∉ ap) ∧
      (∀ ⦃x y : S⦄, (x, y) ∈ ap → (y, x) ∈ ap) ∧
      (∀ ⦃x y z : S⦄, (x, z) ∈ ap → (x, y) ∈ ap ∨ (y, z) ∈ ap) ∧
      (∀ ⦃x y z : S⦄, (x, y) ∈ ap → y ≈ z → (x, z) ∈ ap) :=
  ⟨fun h ↦ ⟨h.irrefl, h.symm, h.cotrans, h.ext_right⟩,
   fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Characterization of `IsTightApartness ap`. -/
@[constructive_zf]
theorem isTightApartness_iff {S : Type*} [Setoid S] {ap : SetRel S S} :
    IsTightApartness ap ↔ IsApartness ap ∧ ∀ ⦃x y : S⦄, (x, y) ∉ ap → x ≈ y :=
  ⟨fun h ↦ ⟨h.toIsApartness, h.tight⟩, fun ⟨h₁, h₂⟩ ↦ { toIsApartness := h₁, tight := h₂ }⟩

namespace IsApartness

section BasicApartness

variable {S : Type*} [Setoid S] {ap : SetRel S S}

/-- Symmetry equivalence for an apartness relation. -/
@[constructive_zf]
theorem symm_iff (ap : SetRel S S) [IsApartness ap] {x y : S} :
    (x, y) ∈ ap ↔ (y, x) ∈ ap :=
  ⟨fun h ↦ IsApartness.symm h, fun h ↦ IsApartness.symm h⟩

/-- Left extensionality for an apartness relation with respect to `≈`. -/
@[constructive_zf]
theorem ext_left ⦃x x' y : S⦄ (h : (x, y) ∈ ap) (hx : x ≈ x') [IsApartness ap] :
    (x', y) ∈ ap :=
  IsApartness.symm (IsApartness.ext_right (IsApartness.symm h) hx)

/-- Joint two-sided extensionality `(Ap5')` for an apartness relation with respect to `≈`. -/
@[constructive_zf]
theorem ext ⦃x x' y y' : S⦄ (h : (x, y) ∈ ap) (hx : x ≈ x') (hy : y ≈ y') [IsApartness ap] :
    (x', y') ∈ ap :=
  IsApartness.ext_right (ext_left h hx) hy

/-- Congruence equivalence for an apartness relation with respect to `≈`. -/
@[constructive_zf]
theorem congr {x x' y y' : S} (hx : x ≈ x') (hy : y ≈ y') [IsApartness ap] :
    (x, y) ∈ ap ↔ (x', y') ∈ ap :=
  ⟨fun h ↦ ext h hx hy, fun h ↦ ext h (Setoid.symm hx) (Setoid.symm hy)⟩

/-- Apart elements cannot be `Setoid`-equivalent. -/
@[constructive_zf]
theorem ne ⦃x y : S⦄ (h : (x, y) ∈ ap) [IsApartness ap] : ¬ (x ≈ y) :=
  fun he ↦ IsApartness.irrefl x (IsApartness.ext_right h (Setoid.symm he))

/-- Every apartness relation satisfies `SetRel.IsIrrefl`. -/
@[constructive_zf]
theorem isIrrefl (ap : SetRel S S) [IsApartness ap] : ap.IsIrrefl :=
  ⟨IsApartness.irrefl⟩

/-- Every apartness relation satisfies `SetRel.IsSymm`. -/
@[constructive_zf]
theorem isSymm (ap : SetRel S S) [IsApartness ap] : ap.IsSymm :=
  ⟨fun _ _ h ↦ IsApartness.symm h⟩

end BasicApartness

/-- Equivalence of one-sided extensionality `(Ap5)` and two-sided extensionality `(Ap5')`
for any symmetric relation `ap` on `(S, ≈)`. -/
@[constructive_zf]
theorem ap5_iff_ap5' {S : Type*} [Setoid S] {ap : SetRel S S}
    (hsymm : ∀ ⦃x y : S⦄, (x, y) ∈ ap → (y, x) ∈ ap) :
    (∀ ⦃x y z : S⦄, (x, y) ∈ ap → y ≈ z → (x, z) ∈ ap) ↔
      (∀ ⦃x x' y y' : S⦄, (x, y) ∈ ap → x ≈ x' → y ≈ y' → (x', y') ∈ ap) where
  mp h5 _ _ _ _ hxy hx hy :=
    hsymm (h5 (hsymm (h5 hxy hy)) hx)
  mpr h5' _ _ _ hxy hyz :=
    h5' hxy (Setoid.refl _) hyz

end IsApartness

/-- For a tight apartness relation, `¬ (x # y)` holds if and only if `x ≈ y`. -/
@[constructive_zf]
theorem IsTightApartness.not_mem_iff_equiv {S : Type*} [Setoid S] (ap : SetRel S S)
    [IsTightApartness ap] {x y : S} : (x, y) ∉ ap ↔ x ≈ y :=
  ⟨fun h ↦ IsTightApartness.tight h, fun he h ↦ IsApartness.ne h he⟩

/-! ### Section 3.1.1 (cont.): Mappings, `SEMap`, Function Space, and Products -/

/-- A mapping `f : S → T` between Bishop sets is extensional if it respects `≈`. -/
@[expose]
def IsExtMap {S T : Type*} [Setoid S] [Setoid T] (f : S → T) : Prop :=
  ∀ ⦃x y : S⦄, x ≈ y → f x ≈ f y

/-- Unfolding lemma for `IsExtMap`. -/
@[constructive_zf]
theorem isExtMap_def {S T : Type*} [Setoid S] [Setoid T] (f : S → T) :
    IsExtMap f = ∀ ⦃x y : S⦄, x ≈ y → f x ≈ f y := rfl

/-- Equivalence characterization of `IsExtMap`. -/
@[constructive_zf, simp, grind =]
theorem isExtMap_iff {S T : Type*} [Setoid S] [Setoid T] {f : S → T} :
    IsExtMap f ↔ ∀ ⦃x y : S⦄, x ≈ y → f x ≈ f y := Iff.rfl

/-- A mapping `f : S → T` is strongly extensional (an se-mapping) if it is extensional and
reflects apartness: `(f x, f y) ∈ apT → (x, y) ∈ apS`. -/
@[expose]
def IsSEMap {S T : Type*} [Setoid S] [Setoid T]
    (apS : SetRel S S) (apT : SetRel T T) (f : S → T) : Prop :=
  IsExtMap f ∧ ∀ ⦃x y : S⦄, (f x, f y) ∈ apT → (x, y) ∈ apS

/-- Unfolding lemma for `IsSEMap`. -/
@[constructive_zf]
theorem isSEMap_def {S T : Type*} [Setoid S] [Setoid T]
    (apS : SetRel S S) (apT : SetRel T T) (f : S → T) :
    IsSEMap apS apT f = (IsExtMap f ∧ ∀ ⦃x y : S⦄, (f x, f y) ∈ apT → (x, y) ∈ apS) := rfl

/-- Equivalence characterization of `IsSEMap`. -/
@[constructive_zf, simp, grind =]
theorem isSEMap_iff {S T : Type*} [Setoid S] [Setoid T]
    {apS : SetRel S S} {apT : SetRel T T} {f : S → T} :
    IsSEMap apS apT f ↔ IsExtMap f ∧ ∀ ⦃x y : S⦄, (f x, f y) ∈ apT → (x, y) ∈ apS := Iff.rfl

/-- A mapping `f : S → T` is apartness injective (a-injective) if it preserves apartness. -/
@[expose]
def IsAInjective {S T : Type*} (apS : SetRel S S) (apT : SetRel T T) (f : S → T) : Prop :=
  ∀ ⦃x y : S⦄, (x, y) ∈ apS → (f x, f y) ∈ apT

/-- Unfolding lemma for `IsAInjective`. -/
@[constructive_zf]
theorem isAInjective_def {S T : Type*} (apS : SetRel S S) (apT : SetRel T T) (f : S → T) :
    IsAInjective apS apT f = ∀ ⦃x y : S⦄, (x, y) ∈ apS → (f x, f y) ∈ apT := rfl

/-- Equivalence characterization of `IsAInjective`. -/
@[constructive_zf, simp, grind =]
theorem isAInjective_iff {S T : Type*} {apS : SetRel S S} {apT : SetRel T T} {f : S → T} :
    IsAInjective apS apT f ↔ ∀ ⦃x y : S⦄, (x, y) ∈ apS → (f x, f y) ∈ apT := Iff.rfl

/-- Setoid injectivity of `f : S → T`: `f x ≈ f y → x ≈ y`. -/
@[expose]
def IsSetoidInj {S T : Type*} [Setoid S] [Setoid T] (f : S → T) : Prop :=
  ∀ ⦃x y : S⦄, f x ≈ f y → x ≈ y

/-- Unfolding lemma for `IsSetoidInj`. -/
@[constructive_zf]
theorem isSetoidInj_def {S T : Type*} [Setoid S] [Setoid T] (f : S → T) :
    IsSetoidInj f = ∀ ⦃x y : S⦄, f x ≈ f y → x ≈ y := rfl

/-- Equivalence characterization of `IsSetoidInj`. -/
@[constructive_zf, simp, grind =]
theorem isSetoidInj_iff {S T : Type*} [Setoid S] [Setoid T] {f : S → T} :
    IsSetoidInj f ↔ ∀ ⦃x y : S⦄, f x ≈ f y → x ≈ y := Iff.rfl

/-- Setoid surjectivity of `f : S → T`: `∀ y : T, ∃ x : S, f x ≈ y`. -/
@[expose]
def IsSetoidSurj {S T : Type*} [Setoid T] (f : S → T) : Prop :=
  ∀ y : T, ∃ x : S, f x ≈ y

/-- Unfolding lemma for `IsSetoidSurj`. -/
@[constructive_zf]
theorem isSetoidSurj_def {S T : Type*} [Setoid T] (f : S → T) :
    IsSetoidSurj f = ∀ y : T, ∃ x : S, f x ≈ y := rfl

/-- Equivalence characterization of `IsSetoidSurj`. -/
@[constructive_zf, simp, grind =]
theorem isSetoidSurj_iff {S T : Type*} [Setoid T] {f : S → T} :
    IsSetoidSurj f ↔ ∀ y : T, ∃ x : S, f x ≈ y := Iff.rfl

/-- Setoid bijectivity of `f : S → T`: `IsSetoidInj f ∧ IsSetoidSurj f`. -/
@[expose]
def IsSetoidBij {S T : Type*} [Setoid S] [Setoid T] (f : S → T) : Prop :=
  IsSetoidInj f ∧ IsSetoidSurj f

/-- Unfolding lemma for `IsSetoidBij`. -/
@[constructive_zf]
theorem isSetoidBij_def {S T : Type*} [Setoid S] [Setoid T] (f : S → T) :
    IsSetoidBij f = (IsSetoidInj f ∧ IsSetoidSurj f) := rfl

/-- Equivalence characterization of `IsSetoidBij`. -/
@[constructive_zf, simp, grind =]
theorem isSetoidBij_iff {S T : Type*} [Setoid S] [Setoid T] {f : S → T} :
    IsSetoidBij f ↔ IsSetoidInj f ∧ IsSetoidSurj f := Iff.rfl

/-- An se-injection is a strongly extensional mapping that is setoid-injective. -/
@[expose]
def IsSEInj {S T : Type*} [Setoid S] [Setoid T]
    (apS : SetRel S S) (apT : SetRel T T) (f : S → T) : Prop :=
  IsSEMap apS apT f ∧ IsSetoidInj f

/-- Unfolding lemma for `IsSEInj`. -/
@[constructive_zf]
theorem isSEInj_def {S T : Type*} [Setoid S] [Setoid T]
    (apS : SetRel S S) (apT : SetRel T T) (f : S → T) :
    IsSEInj apS apT f = (IsSEMap apS apT f ∧ IsSetoidInj f) := rfl

/-- Equivalence characterization of `IsSEInj`. -/
@[constructive_zf, simp, grind =]
theorem isSEInj_iff {S T : Type*} [Setoid S] [Setoid T]
    {apS : SetRel S S} {apT : SetRel T T} {f : S → T} :
    IsSEInj apS apT f ↔ IsSEMap apS apT f ∧ IsSetoidInj f := Iff.rfl

/-- An se-surjection is a strongly extensional mapping that is setoid-surjective. -/
@[expose]
def IsSESurj {S T : Type*} [Setoid S] [Setoid T]
    (apS : SetRel S S) (apT : SetRel T T) (f : S → T) : Prop :=
  IsSEMap apS apT f ∧ IsSetoidSurj f

/-- Unfolding lemma for `IsSESurj`. -/
@[constructive_zf]
theorem isSESurj_def {S T : Type*} [Setoid S] [Setoid T]
    (apS : SetRel S S) (apT : SetRel T T) (f : S → T) :
    IsSESurj apS apT f = (IsSEMap apS apT f ∧ IsSetoidSurj f) := rfl

/-- Equivalence characterization of `IsSESurj`. -/
@[constructive_zf, simp, grind =]
theorem isSESurj_iff {S T : Type*} [Setoid S] [Setoid T]
    {apS : SetRel S S} {apT : SetRel T T} {f : S → T} :
    IsSESurj apS apT f ↔ IsSEMap apS apT f ∧ IsSetoidSurj f := Iff.rfl

/-- An se-bijection is a strongly extensional mapping that is setoid-bijective. -/
@[expose]
def IsSEBij {S T : Type*} [Setoid S] [Setoid T]
    (apS : SetRel S S) (apT : SetRel T T) (f : S → T) : Prop :=
  IsSEMap apS apT f ∧ IsSetoidBij f

/-- Unfolding lemma for `IsSEBij`. -/
@[constructive_zf]
theorem isSEBij_def {S T : Type*} [Setoid S] [Setoid T]
    (apS : SetRel S S) (apT : SetRel T T) (f : S → T) :
    IsSEBij apS apT f = (IsSEMap apS apT f ∧ IsSetoidBij f) := rfl

/-- Equivalence characterization of `IsSEBij`. -/
@[constructive_zf, simp, grind =]
theorem isSEBij_iff {S T : Type*} [Setoid S] [Setoid T]
    {apS : SetRel S S} {apT : SetRel T T} {f : S → T} :
    IsSEBij apS apT f ↔ IsSEMap apS apT f ∧ IsSetoidBij f := Iff.rfl

/-- An apartness bijection is an apartness-injective se-bijection. -/
@[expose]
def IsApartBij {S T : Type*} [Setoid S] [Setoid T]
    (apS : SetRel S S) (apT : SetRel T T) (f : S → T) : Prop :=
  IsAInjective apS apT f ∧ IsSEBij apS apT f

/-- Unfolding lemma for `IsApartBij`. -/
@[constructive_zf]
theorem isApartBij_def {S T : Type*} [Setoid S] [Setoid T]
    (apS : SetRel S S) (apT : SetRel T T) (f : S → T) :
    IsApartBij apS apT f = (IsAInjective apS apT f ∧ IsSEBij apS apT f) := rfl

/-- Equivalence characterization of `IsApartBij`. -/
@[constructive_zf, simp, grind =]
theorem isApartBij_iff {S T : Type*} [Setoid S] [Setoid T]
    {apS : SetRel S S} {apT : SetRel T T} {f : S → T} :
    IsApartBij apS apT f ↔ IsAInjective apS apT f ∧ IsSEBij apS apT f := Iff.rfl

section MapLemmas

variable {S T U : Type*} [Setoid S] [Setoid T] [Setoid U]
  {apS : SetRel S S} {apT : SetRel T T} {apU : SetRel U U}

/-- The identity function is extensional. -/
@[constructive_zf]
theorem isExtMap_id : IsExtMap (id : S → S) := fun _ _ h ↦ h

/-- Composition of extensional maps is extensional. -/
@[constructive_zf]
theorem IsExtMap.comp {g : T → U} {f : S → T} (hg : IsExtMap g) (hf : IsExtMap f) :
    IsExtMap (g ∘ f) := fun _ _ h ↦ hg (hf h)

/-- The identity function is an se-mapping. -/
@[constructive_zf]
theorem isSEMap_id : IsSEMap apS apS (id : S → S) := ⟨isExtMap_id, fun _ _ h ↦ h⟩

/-- Composition of se-mappings is an se-mapping. -/
@[constructive_zf]
theorem IsSEMap.comp {g : T → U} {f : S → T}
    (hg : IsSEMap apT apU g) (hf : IsSEMap apS apT f) :
    IsSEMap apS apU (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun _ _ h ↦ hf.2 (hg.2 h)⟩

/-- Every a-injective map into an apartness set with tight domain apartness is
setoid-injective. -/
@[constructive_zf]
theorem IsAInjective.isSetoidInj {f : S → T} (hf : IsAInjective apS apT f)
    [IsTightApartness apS] [IsApartness apT] : IsSetoidInj f :=
  fun _ _ hfeq ↦ IsTightApartness.tight fun hap ↦ IsApartness.ne (hf hap) hfeq

/-- Equivalence between `IsSEBij` and `IsSEInj ∧ IsSESurj`. -/
@[constructive_zf]
theorem isSEBij_iff_isSEInj_and_isSESurj {f : S → T} :
    IsSEBij apS apT f ↔ IsSEInj apS apT f ∧ IsSESurj apS apT f :=
  ⟨fun ⟨hse, hinj, hsurj⟩ ↦ ⟨⟨hse, hinj⟩, ⟨hse, hsurj⟩⟩,
   fun ⟨⟨hse, hinj⟩, ⟨_, hsurj⟩⟩ ↦ ⟨hse, hinj, hsurj⟩⟩

/-- Composition of apartness bijections is an apartness bijection. -/
@[constructive_zf]
theorem IsApartBij.comp {g : T → U} {f : S → T}
    (hg : IsApartBij apT apU g) (hf : IsApartBij apS apT f) :
    IsApartBij apS apU (g ∘ f) := by
  refine ⟨fun _ _ h ↦ hg.1 (hf.1 h), hg.2.1.comp hf.2.1, ?_, ?_⟩
  · exact fun _ _ h ↦ hf.2.2.1 (hg.2.2.1 h)
  · intro z
    obtain ⟨y, hy⟩ := hg.2.2.2 z
    obtain ⟨x, hx⟩ := hf.2.2.2 y
    exact ⟨x, Setoid.trans (hg.2.1.1 hx) hy⟩

/-- An apartness bijection preserves and reflects apartness. -/
@[constructive_zf]
theorem IsApartBij.mem_ap_iff {f : S → T} (hf : IsApartBij apS apT f) {x y : S} :
    (f x, f y) ∈ apT ↔ (x, y) ∈ apS :=
  ⟨fun h ↦ hf.2.1.2 h, fun h ↦ hf.1 h⟩

end MapLemmas

/-- Bundled strongly extensional mapping (se-mapping) between sets with apartness. -/
structure SEMap (S T : Type*) [Setoid S] [Setoid T]
    (apS : SetRel S S) (apT : SetRel T T) where
  /-- The underlying function of an `SEMap`. -/
  toFun : S → T
  /-- Extensionality with respect to `≈`. -/
  ext' : ∀ ⦃x y : S⦄, x ≈ y → toFun x ≈ toFun y
  /-- Strong extensionality with respect to apartness. -/
  se' : ∀ ⦃x y : S⦄, (toFun x, toFun y) ∈ apT → (x, y) ∈ apS

namespace SEMap

section

variable {S T U V : Type*} [Setoid S] [Setoid T] [Setoid U] [Setoid V]
  {apS : SetRel S S} {apT : SetRel T T} {apU : SetRel U U} {apV : SetRel V V}

instance : FunLike (SEMap S T apS apT) S T where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    cases h
    rfl

/-- Coercion to `S → T` agrees with `toFun`. -/
@[constructive_zf, simp]
theorem coe_fn_toFun (f : SEMap S T apS apT) : f.toFun = (f : S → T) := rfl

/-- Evaluation of `SEMap.mk` agrees with the underlying function. -/
@[constructive_zf, simp]
theorem coeFn_mk (f : S → T) (h₁ : ∀ ⦃x y : S⦄, x ≈ y → f x ≈ f y)
    (h₂ : ∀ ⦃x y : S⦄, (f x, f y) ∈ apT → (x, y) ∈ apS) :
    (SEMap.mk f h₁ h₂ : S → T) = f := rfl

/-- Pointwise extensionality for `SEMap`. -/
@[constructive_zf, ext]
theorem ext ⦃f g : SEMap S T apS apT⦄ (h : ∀ x : S, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Build an `SEMap` from a function satisfying `IsSEMap`. -/
@[expose]
def mk' (f : S → T) (hf : IsSEMap apS apT f) : SEMap S T apS apT :=
  ⟨f, hf.1, hf.2⟩

/-- Evaluation of `SEMap.mk'`. -/
@[constructive_zf, simp]
theorem mk'_apply (f : S → T) (hf : IsSEMap apS apT f) (x : S) :
    mk' f hf x = f x := rfl

/-- Extensionality of a bundled `SEMap` wrt `≈`. -/
@[constructive_zf]
theorem ext_equiv (f : SEMap S T apS apT) ⦃x y : S⦄ (h : x ≈ y) : f x ≈ f y :=
  f.ext' h

/-- Strong extensionality of a bundled `SEMap`. -/
@[constructive_zf]
theorem se (f : SEMap S T apS apT) ⦃x y : S⦄ (h : (f x, f y) ∈ apT) : (x, y) ∈ apS :=
  f.se' h

/-- The coercion of an `SEMap` satisfies `IsExtMap`. -/
@[constructive_zf]
theorem isExtMap (f : SEMap S T apS apT) : IsExtMap f :=
  f.ext'

/-- The coercion of an `SEMap` satisfies `IsSEMap`. -/
@[constructive_zf]
theorem isSEMap (f : SEMap S T apS apT) : IsSEMap apS apT f :=
  ⟨f.ext', f.se'⟩

/-- The identity `SEMap` on `(S, apS)`. -/
@[expose]
protected def id (apS : SetRel S S) : SEMap S S apS apS :=
  ⟨id, fun _ _ h ↦ h, fun _ _ h ↦ h⟩

/-- Evaluation of `SEMap.id`. -/
@[constructive_zf, simp]
theorem id_apply (apS : SetRel S S) (x : S) : SEMap.id apS x = x := rfl

/-- Composition of two `SEMap`s. -/
@[expose]
protected def comp (g : SEMap T U apT apU) (f : SEMap S T apS apT) : SEMap S U apS apU :=
  ⟨fun x ↦ g (f x), fun _ _ h ↦ g.ext' (f.ext' h), fun _ _ h ↦ f.se' (g.se' h)⟩

/-- Evaluation of `SEMap.comp`. -/
@[constructive_zf, simp]
theorem comp_apply (g : SEMap T U apT apU) (f : SEMap S T apS apT) (x : S) :
    (g.comp f) x = g (f x) := rfl

/-- Associativity of `SEMap.comp`. -/
@[constructive_zf]
theorem comp_assoc (h : SEMap U V apU apV) (g : SEMap T U apT apU) (f : SEMap S T apS apT) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Right identity law for `SEMap.comp`. -/
@[constructive_zf, simp]
theorem comp_id (f : SEMap S T apS apT) : f.comp (SEMap.id apS) = f := rfl

/-- Left identity law for `SEMap.comp`. -/
@[constructive_zf, simp]
theorem id_comp (f : SEMap S T apS apT) : (SEMap.id apT).comp f = f := rfl

end

end SEMap

/-- Pointwise `Setoid` equivalence on `SEMap X X apX apX`: `f ≈ g ↔ ∀ x, f x ≈ g x`. -/
@[expose]
def seMapSetoid (X : Type*) [Setoid X] (apX : SetRel X X) : Setoid (SEMap X X apX apX) where
  r f g := ∀ x : X, f x ≈ g x
  iseqv :=
    ⟨fun _ _ ↦ Setoid.refl _,
     fun h x ↦ Setoid.symm (h x),
     fun h₁ h₂ x ↦ Setoid.trans (h₁ x) (h₂ x)⟩

/-- Unfolding lemma for `seMapSetoid`. -/
@[constructive_zf]
theorem seMapSetoid_def (X : Type*) [Setoid X] (apX : SetRel X X)
    (f g : SEMap X X apX apX) : (seMapSetoid X apX).r f g = ∀ x : X, f x ≈ g x := rfl

/-- Equivalence characterization of `seMapSetoid`. -/
@[constructive_zf, simp, grind =]
theorem seMapSetoid_iff {X : Type*} [Setoid X] {apX : SetRel X X}
    {f g : SEMap X X apX apX} : (seMapSetoid X apX).r f g ↔ ∀ x : X, f x ≈ g x := Iff.rfl

/-- Canonical apartness relation on `SEMap X X apX apX`:
`(f, g) ∈ seMapApart X apX ↔ ∃ x : X, (f x, g x) ∈ apX`. -/
@[expose]
def seMapApart (X : Type*) [Setoid X] (apX : SetRel X X) :
    SetRel (SEMap X X apX apX) (SEMap X X apX apX) :=
  {p | ∃ x : X, (p.1 x, p.2 x) ∈ apX}

/-- Unfolding lemma for `seMapApart`. -/
@[constructive_zf]
theorem seMapApart_def (X : Type*) [Setoid X] (apX : SetRel X X) :
    seMapApart X apX = {p | ∃ x : X, (p.1 x, p.2 x) ∈ apX} := rfl

/-- Membership characterization for `seMapApart`. -/
@[constructive_zf, simp, grind =]
theorem mem_seMapApart_iff {X : Type*} [Setoid X] {apX : SetRel X X}
    {f g : SEMap X X apX apX} :
    (f, g) ∈ seMapApart X apX ↔ ∃ x : X, (f x, g x) ∈ apX := Iff.rfl

/-- Theorem `ch-msa-thm1.2`: If `(X, ≈, apX)` is a set with apartness, then
`(SEMap X X apX apX, seMapSetoid X apX, seMapApart X apX)` is a set with apartness. -/
@[constructive_zf]
theorem thm_ch_msa_thm1_2 {X : Type*} [Setoid X] (apX : SetRel X X) [IsApartness apX] :
    @IsApartness (SEMap X X apX apX) (seMapSetoid X apX) (seMapApart X apX) := by
  let _ : Setoid (SEMap X X apX apX) := seMapSetoid X apX
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f ⟨x, hx⟩
    exact IsApartness.irrefl (f x) hx
  · intro f g ⟨x, hx⟩
    exact ⟨x, IsApartness.symm hx⟩
  · intro f g h ⟨x, hx⟩
    rcases IsApartness.cotrans (y := g x) hx with hfg | hgh
    · exact Or.inl ⟨x, hfg⟩
    · exact Or.inr ⟨x, hgh⟩
  · intro f g h ⟨x, hx⟩ hgh
    exact ⟨x, IsApartness.ext_right hx (hgh x)⟩

/-- Product apartness on `S × T`: `(s, t) # (u, v) ↔ s #_S u ∨ t #_T v`. -/
@[expose]
def prodApart {S T : Type*} (apS : SetRel S S) (apT : SetRel T T) : SetRel (S × T) (S × T) :=
  {p | (p.1.1, p.2.1) ∈ apS ∨ (p.1.2, p.2.2) ∈ apT}

/-- Unfolding lemma for `prodApart`. -/
@[constructive_zf]
theorem prodApart_def {S T : Type*} (apS : SetRel S S) (apT : SetRel T T) :
    prodApart apS apT = {p | (p.1.1, p.2.1) ∈ apS ∨ (p.1.2, p.2.2) ∈ apT} := rfl

/-- Membership characterization for `prodApart`. -/
@[constructive_zf, simp, grind =]
theorem mem_prodApart_iff {S T : Type*} {apS : SetRel S S} {apT : SetRel T T} {p q : S × T} :
    (p, q) ∈ prodApart apS apT ↔ (p.1, q.1) ∈ apS ∨ (p.2, q.2) ∈ apT := Iff.rfl

/-- Product of two sets with apartness `(S, apS)` and `(T, apT)` is a set with apartness
under `Setoid.prod`. -/
@[constructive_zf]
theorem instIsApartnessProd {S T : Type*} [sS : Setoid S] [sT : Setoid T]
    (apS : SetRel S S) (apT : SetRel T T) [IsApartness apS] [IsApartness apT] :
    @IsApartness (S × T) (Setoid.prod sS sT) (prodApart apS apT) := by
  let _ : Setoid (S × T) := Setoid.prod sS sT
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ (hx | hy)
    · exact IsApartness.irrefl x hx
    · exact IsApartness.irrefl y hy
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ (hx | hy)
    · exact Or.inl (IsApartness.symm hx)
    · exact Or.inr (IsApartness.symm hy)
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨x₃, y₃⟩ (hx | hy)
    · rcases IsApartness.cotrans (y := x₂) hx with h₁ | h₂
      · exact Or.inl (Or.inl h₁)
      · exact Or.inr (Or.inl h₂)
    · rcases IsApartness.cotrans (y := y₂) hy with h₁ | h₂
      · exact Or.inl (Or.inr h₁)
      · exact Or.inr (Or.inr h₂)
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨x₃, y₃⟩ (hx | hy) h₂₃
    · exact Or.inl (IsApartness.ext_right hx h₂₃.1)
    · exact Or.inr (IsApartness.ext_right hy h₂₃.2)

/-- Product of two sets with tight apartness has tight product apartness. -/
@[constructive_zf]
theorem instIsTightApartnessProd {S T : Type*} [sS : Setoid S] [sT : Setoid T]
    (apS : SetRel S S) (apT : SetRel T T) [IsTightApartness apS] [IsTightApartness apT] :
    @IsTightApartness (S × T) (Setoid.prod sS sT) (prodApart apS apT) := by
  let _ : Setoid (S × T) := Setoid.prod sS sT
  refine @IsTightApartness.mk (S × T) (Setoid.prod sS sT) (prodApart apS apT)
    (instIsApartnessProd apS apT) ?_
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  exact ⟨IsTightApartness.tight fun hx ↦ h (Or.inl hx),
    IsTightApartness.tight fun hy ↦ h (Or.inr hy)⟩

/-- Induced `Setoid` on a subtype `{x : S // P x}`, restricting Bishop equality `≈`. -/
@[expose, constructive_zf, instance_reducible]
def subtypeSetoid {S : Type*} [sS : Setoid S] (P : S → Prop) : Setoid {x : S // P x} where
  r x y := sS.r x.1 y.1
  iseqv :=
    ⟨fun x ↦ sS.refl x.1,
     fun h ↦ sS.symm h,
     fun h₁ h₂ ↦ sS.trans h₁ h₂⟩

/-- Unfolding lemma for `subtypeSetoid`. -/
@[constructive_zf]
theorem subtypeSetoid_def {S : Type*} [sS : Setoid S] (P : S → Prop)
    (x y : {z : S // P z}) : (subtypeSetoid P).r x y = (x.1 ≈ y.1) := rfl

/-- Equivalence characterization of `subtypeSetoid`. -/
@[constructive_zf, simp, grind =]
theorem subtypeSetoid_iff {S : Type*} [sS : Setoid S] {P : S → Prop}
    {x y : {z : S // P z}} : (subtypeSetoid P).r x y ↔ x.1 ≈ y.1 := Iff.rfl

/-! ### Section 3.1.2: Distinguishing Subsets -/

/-- Element-subset apartness `x ⋈ Y`: `x` is apart from every element of `Y`. -/
@[expose]
def ApartMem {S : Type*} (ap : SetRel S S) (x : S) (Y : Set S) : Prop :=
  ∀ y ∈ Y, (x, y) ∈ ap

/-- Unfolding lemma for `ApartMem`. -/
@[constructive_zf]
theorem apartMem_def {S : Type*} (ap : SetRel S S) (x : S) (Y : Set S) :
    ApartMem ap x Y = ∀ y ∈ Y, (x, y) ∈ ap := rfl

/-- Equivalence characterization of `ApartMem`. -/
@[constructive_zf, simp, grind =]
theorem apartMem_iff {S : Type*} {ap : SetRel S S} {x : S} {Y : Set S} :
    ApartMem ap x Y ↔ ∀ y ∈ Y, (x, y) ∈ ap := Iff.rfl

/-- The apartness complement (a-complement) `~Y` of a subset `Y ⊆ S`. -/
@[expose]
def apartCompl {S : Type*} (ap : SetRel S S) (Y : Set S) : Set S :=
  {x | ApartMem ap x Y}

/-- Unfolding lemma for `apartCompl`. -/
@[constructive_zf]
theorem apartCompl_def {S : Type*} (ap : SetRel S S) (Y : Set S) :
    apartCompl ap Y = {x | ApartMem ap x Y} := rfl

/-- Membership characterization for `apartCompl`. -/
@[constructive_zf, simp, grind =]
theorem mem_apartCompl_iff {S : Type*} {ap : SetRel S S} {Y : Set S} {x : S} :
    x ∈ apartCompl ap Y ↔ ∀ y ∈ Y, (x, y) ∈ ap := Iff.rfl

/-- The a-complement of a singleton `{x}`, denoted `x̃` in the source. -/
@[expose]
def singletonApartCompl {S : Type*} (ap : SetRel S S) (x : S) : Set S :=
  apartCompl ap {x}

/-- Unfolding lemma for `singletonApartCompl`. -/
@[constructive_zf]
theorem singletonApartCompl_def {S : Type*} (ap : SetRel S S) (x : S) :
    singletonApartCompl ap x = apartCompl ap {x} := rfl

/-- Membership characterization for `singletonApartCompl`. -/
@[constructive_zf, simp, grind =]
theorem mem_singletonApartCompl_iff {S : Type*} {ap : SetRel S S} {x y : S} :
    y ∈ singletonApartCompl ap x ↔ (y, x) ∈ ap :=
  ⟨fun h ↦ h x rfl, fun h _ hz ↦ hz ▸ h⟩

/-- Characterization of the a-complement via singletons: `x ∈ ~Y ↔ Y ⊆ x̃`. -/
@[constructive_zf]
theorem mem_apartCompl_iff_subset_singleton {S : Type*} [Setoid S] (ap : SetRel S S)
    [IsApartness ap] {Y : Set S} {x : S} :
    x ∈ apartCompl ap Y ↔ Y ⊆ singletonApartCompl ap x :=
  ⟨fun h _ hy ↦ mem_singletonApartCompl_iff.mpr (IsApartness.symm (h _ hy)),
   fun h _ hy ↦ IsApartness.symm (mem_singletonApartCompl_iff.mp (h hy))⟩

/-- The apartness complement is always contained in the logical complement. -/
@[constructive_zf]
theorem apartCompl_subset_compl {S : Type*} [Setoid S] (ap : SetRel S S)
    [IsApartness ap] {Y : Set S} : apartCompl ap Y ⊆ Yᶜ :=
  fun x hx hmem ↦ IsApartness.irrefl x (hx x hmem)

/-- `apartCompl` is antitone with respect to set inclusion. -/
@[constructive_zf]
theorem apartCompl_antitone {S : Type*} {ap : SetRel S S} {Y₁ Y₂ : Set S} (h : Y₁ ⊆ Y₂) :
    apartCompl ap Y₂ ⊆ apartCompl ap Y₁ :=
  fun _ hx y hy ↦ hx y (h hy)

/-- Membership in `apartCompl ap Y` is extensional with respect to `≈`. -/
@[constructive_zf]
theorem apartCompl_mem_of_equiv {S : Type*} [Setoid S] {ap : SetRel S S}
    {Y : Set S} {x x' : S} (hxx' : x ≈ x') (hx : x ∈ apartCompl ap Y) [IsApartness ap] :
    x' ∈ apartCompl ap Y :=
  fun y hy ↦ IsApartness.ext_left (hx y hy) hxx'

/-- A subset `Y ⊆ S` is Bishop extensional if membership respects Bishop equality `≈`:
`∀ ⦃x y : S⦄, x ≈ y → x ∈ Y → y ∈ Y`. -/
@[expose]
def IsExtSubset {S : Type*} [Setoid S] (Y : Set S) : Prop :=
  ∀ ⦃x y : S⦄, x ≈ y → x ∈ Y → y ∈ Y

/-- Unfolding lemma for `IsExtSubset`. -/
@[constructive_zf]
theorem isExtSubset_def {S : Type*} [Setoid S] (Y : Set S) :
    IsExtSubset Y = ∀ ⦃x y : S⦄, x ≈ y → x ∈ Y → y ∈ Y := rfl

/-- Equivalence characterization of `IsExtSubset`. -/
@[constructive_zf, simp, grind =]
theorem isExtSubset_iff {S : Type*} [Setoid S] {Y : Set S} :
    IsExtSubset Y ↔ ∀ ⦃x y : S⦄, x ≈ y → x ∈ Y → y ∈ Y := Iff.rfl

/-- Every subset is Bishop extensional with respect to discrete equality `eqSetoid S`. -/
@[constructive_zf]
theorem isExtSubset_eqSetoid {S : Type*} (Y : Set S) :
    @IsExtSubset S (eqSetoid S) Y :=
  fun _ _ hxy hx ↦ (eqSetoid_iff.mp hxy) ▸ hx

/-- Every equivalence class `{y : S | y ≈ x₀}` is Bishop extensional. -/
@[constructive_zf]
theorem equivClass_isExtSubset {S : Type*} [Setoid S] (x₀ : S) :
    IsExtSubset {y : S | y ≈ x₀} :=
  fun _ _ hyy' hy ↦ Setoid.trans (Setoid.symm hyy') hy

/-- For any apartness relation `ap`, the singleton a-complement `singletonApartCompl ap x₀`
is Bishop extensional. -/
@[constructive_zf]
theorem singletonApartCompl_isExtSubset {S : Type*} [Setoid S] (ap : SetRel S S)
    [IsApartness ap] (x₀ : S) : IsExtSubset (singletonApartCompl ap x₀) :=
  fun _ _ hyy' hy ↦
    mem_singletonApartCompl_iff.mpr (IsApartness.ext_left (mem_singletonApartCompl_iff.mp hy) hyy')

/-- A subset `Y ⊆ S` is detachable (a d-subset) if `∀ x ∈ S, x ∈ Y ∨ x ∈ Yᶜ`. -/
@[expose]
def IsDSubset {S : Type*} (Y : Set S) : Prop :=
  ∀ x : S, x ∈ Y ∨ x ∈ Yᶜ

/-- Unfolding lemma for `IsDSubset`. -/
@[constructive_zf]
theorem isDSubset_def {S : Type*} (Y : Set S) :
    IsDSubset Y = ∀ x : S, x ∈ Y ∨ x ∈ Yᶜ := rfl

/-- Equivalence characterization of `IsDSubset`. -/
@[constructive_zf, simp, grind =]
theorem isDSubset_iff {S : Type*} {Y : Set S} :
    IsDSubset Y ↔ ∀ x : S, x ∈ Y ∨ x ∈ Yᶜ := Iff.rfl

/-- A subset `Y ⊆ S` is strongly detachable (an sd-subset) if
`∀ x ∈ S, x ∈ Y ∨ x ∈ apartCompl ap Y`. -/
@[expose]
def IsSDSubset {S : Type*} (ap : SetRel S S) (Y : Set S) : Prop :=
  ∀ x : S, x ∈ Y ∨ x ∈ apartCompl ap Y

/-- Unfolding lemma for `IsSDSubset`. -/
@[constructive_zf]
theorem isSDSubset_def {S : Type*} (ap : SetRel S S) (Y : Set S) :
    IsSDSubset ap Y = ∀ x : S, x ∈ Y ∨ x ∈ apartCompl ap Y := rfl

/-- Equivalence characterization of `IsSDSubset`. -/
@[constructive_zf, simp, grind =]
theorem isSDSubset_iff {S : Type*} {ap : SetRel S S} {Y : Set S} :
    IsSDSubset ap Y ↔ ∀ x : S, x ∈ Y ∨ x ∈ apartCompl ap Y := Iff.rfl

/-- A subset `Y ⊆ S` is quasi-detachable (a qd-subset) if
`∀ x ∈ S, ∀ y ∈ Y, x ∈ Y ∨ (x, y) ∈ ap`. -/
@[expose]
def IsQDSubset {S : Type*} (ap : SetRel S S) (Y : Set S) : Prop :=
  ∀ x : S, ∀ y ∈ Y, x ∈ Y ∨ (x, y) ∈ ap

/-- Unfolding lemma for `IsQDSubset`. -/
@[constructive_zf]
theorem isQDSubset_def {S : Type*} (ap : SetRel S S) (Y : Set S) :
    IsQDSubset ap Y = ∀ x : S, ∀ y ∈ Y, x ∈ Y ∨ (x, y) ∈ ap := rfl

/-- Equivalence characterization of `IsQDSubset`. -/
@[constructive_zf, simp, grind =]
theorem isQDSubset_iff {S : Type*} {ap : SetRel S S} {Y : Set S} :
    IsQDSubset ap Y ↔ ∀ x : S, ∀ y ∈ Y, x ∈ Y ∨ (x, y) ∈ ap := Iff.rfl

/-- Theorem `senegcom` (i), forward direction: every sd-subset is a qd-subset. -/
@[constructive_zf]
theorem senegcom_i_forward {S : Type*} {ap : SetRel S S} {Y : Set S}
    (h : IsSDSubset ap Y) : IsQDSubset ap Y :=
  fun x y hy ↦ (h x).imp_right fun hx ↦ hx y hy

/-- Theorem `senegcom` (ii): for every qd-subset `Y`, `apartCompl ap Y = Yᶜ`. -/
@[constructive_zf]
theorem senegcom_ii {S : Type*} [Setoid S] {ap : SetRel S S} {Y : Set S}
    (h : IsQDSubset ap Y) [IsApartness ap] : apartCompl ap Y = Yᶜ := by
  refine Set.Subset.antisymm (apartCompl_subset_compl ap) fun x hx y hy ↦ ?_
  rcases h x y hy with hxy | hap
  · exact False.elim (hx hxy)
  · exact hap

/-- Theorem `senegcom` (v), forward direction: every sd-subset is a d-subset. -/
@[constructive_zf]
theorem senegcom_v_forward {S : Type*} [Setoid S] {ap : SetRel S S}
    {Y : Set S} (h : IsSDSubset ap Y) [IsApartness ap] : IsDSubset Y :=
  fun x ↦ (h x).imp_right fun hx ↦ apartCompl_subset_compl ap hx

/-! ### Section 3.1.3: Binary Relations, Co-Composition, and Co-Quasiorders -/

/-- The co-diagonal `▽_S` of a Bishop set `(S, ≈)`: `{(x, y) | ¬ (x ≈ y)}`. -/
@[expose]
def coDiag (S : Type*) [Setoid S] : SetRel S S :=
  {p | ¬ (p.1 ≈ p.2)}

/-- Unfolding lemma for `coDiag`. -/
@[constructive_zf]
theorem coDiag_def (S : Type*) [Setoid S] : coDiag S = {p | ¬ (p.1 ≈ p.2)} := rfl

/-- Membership characterization for `coDiag`. -/
@[constructive_zf, simp, grind =]
theorem mem_coDiag_iff {S : Type*} [Setoid S] {x y : S} :
    (x, y) ∈ coDiag S ↔ ¬ (x ≈ y) := Iff.rfl

/-- Co-composition (co-product) `α * β` of binary relations (universal form from the Appendix):
`(x, z) ∈ coComp α β ↔ ∀ y : S, (x, y) ∈ α ∨ (y, z) ∈ β`. -/
@[expose]
def coComp {S : Type*} (α β : SetRel S S) : SetRel S S :=
  {p | ∀ y : S, (p.1, y) ∈ α ∨ (y, p.2) ∈ β}

/-- Unfolding lemma for `coComp`. -/
@[constructive_zf]
theorem coComp_def {S : Type*} (α β : SetRel S S) :
    coComp α β = {p | ∀ y : S, (p.1, y) ∈ α ∨ (y, p.2) ∈ β} := rfl

/-- Membership characterization for `coComp`. -/
@[constructive_zf, simp, grind =]
theorem mem_coComp_iff {S : Type*} {α β : SetRel S S} {x z : S} :
    (x, z) ∈ coComp α β ↔ ∀ y : S, (x, y) ∈ α ∨ (y, z) ∈ β := Iff.rfl

/-- Literal main-text existential variant of co-composition (`∃ y : S, (x, y) ∈ α ∨ (y, z) ∈ β`),
recorded for erratum analysis against `coComp`. -/
@[expose]
def coCompExists {S : Type*} (α β : SetRel S S) : SetRel S S :=
  {p | ∃ y : S, (p.1, y) ∈ α ∨ (y, p.2) ∈ β}

/-- Unfolding lemma for `coCompExists`. -/
@[constructive_zf]
theorem coCompExists_def {S : Type*} (α β : SetRel S S) :
    coCompExists α β = {p | ∃ y : S, (p.1, y) ∈ α ∨ (y, p.2) ∈ β} := rfl

/-- Membership characterization for `coCompExists`. -/
@[constructive_zf, simp, grind =]
theorem mem_coCompExists_iff {S : Type*} {α β : SetRel S S} {x z : S} :
    (x, z) ∈ coCompExists α β ↔ ∃ y : S, (x, y) ∈ α ∨ (y, z) ∈ β := Iff.rfl

/-- Relation association `α ⇷ β`: `(x, y) ∈ α → (y, z) ∈ β → (x, z) ∈ α`. -/
@[expose]
def IsAssociated {S : Type*} (α β : SetRel S S) : Prop :=
  ∀ ⦃x y z : S⦄, (x, y) ∈ α → (y, z) ∈ β → (x, z) ∈ α

/-- Unfolding lemma for `IsAssociated`. -/
@[constructive_zf]
theorem isAssociated_def {S : Type*} (α β : SetRel S S) :
    IsAssociated α β = ∀ ⦃x y z : S⦄, (x, y) ∈ α → (y, z) ∈ β → (x, z) ∈ α := rfl

/-- Equivalence characterization of `IsAssociated`. -/
@[constructive_zf, simp, grind =]
theorem isAssociated_iff {S : Type*} {α β : SetRel S S} :
    IsAssociated α β ↔ ∀ ⦃x y z : S⦄, (x, y) ∈ α → (y, z) ∈ β → (x, z) ∈ α := Iff.rfl

/-- Association `α ⇷ β` is equivalent to `α ○ β ⊆ α`. -/
@[constructive_zf]
theorem isAssociated_iff_comp_subset {S : Type*} {α β : SetRel S S} :
    IsAssociated α β ↔ α ○ β ⊆ α :=
  ⟨fun h ⟨_, _⟩ ⟨_, hxy, hyz⟩ ↦ h hxy hyz,
   fun h _ _ _ hxy hyz ↦ h ⟨_, hxy, hyz⟩⟩

/-- Strong irreflexivity of `α` relative to an apartness `ap`: `α ⊆ ap`. -/
@[expose]
def IsStronglyIrrefl {S : Type*} (ap α : SetRel S S) : Prop :=
  α ⊆ ap

/-- Unfolding lemma for `IsStronglyIrrefl`. -/
@[constructive_zf]
theorem isStronglyIrrefl_def {S : Type*} (ap α : SetRel S S) :
    IsStronglyIrrefl ap α = (α ⊆ ap) := rfl

/-- Equivalence characterization of `IsStronglyIrrefl`. -/
@[constructive_zf, simp, grind =]
theorem isStronglyIrrefl_iff {S : Type*} {ap α : SetRel S S} :
    IsStronglyIrrefl ap α ↔ α ⊆ ap := Iff.rfl

/-- Co-transitivity of a binary relation `α`: `(x, y) ∈ α → (x, z) ∈ α ∨ (z, y) ∈ α`. -/
@[expose]
def IsCotrans {S : Type*} (α : SetRel S S) : Prop :=
  ∀ ⦃x y z : S⦄, (x, y) ∈ α → (x, z) ∈ α ∨ (z, y) ∈ α

/-- Unfolding lemma for `IsCotrans`. -/
@[constructive_zf]
theorem isCotrans_def {S : Type*} (α : SetRel S S) :
    IsCotrans α = ∀ ⦃x y z : S⦄, (x, y) ∈ α → (x, z) ∈ α ∨ (z, y) ∈ α := rfl

/-- Equivalence characterization of `IsCotrans`. -/
@[constructive_zf, simp, grind =]
theorem isCotrans_iff {S : Type*} {α : SetRel S S} :
    IsCotrans α ↔ ∀ ⦃x y z : S⦄, (x, y) ∈ α → (x, z) ∈ α ∨ (z, y) ∈ α := Iff.rfl

/-- Co-antisymmetry of `α` relative to `ap`: `ap ⊆ α ∪ α.inv`. -/
@[expose]
def IsCoantisymm {S : Type*} (ap α : SetRel S S) : Prop :=
  ap ⊆ α ∪ α.inv

/-- Unfolding lemma for `IsCoantisymm`. -/
@[constructive_zf]
theorem isCoantisymm_def {S : Type*} (ap α : SetRel S S) :
    IsCoantisymm ap α = (ap ⊆ α ∪ α.inv) := rfl

/-- Equivalence characterization of `IsCoantisymm`. -/
@[constructive_zf, simp, grind =]
theorem isCoantisymm_iff {S : Type*} {ap α : SetRel S S} :
    IsCoantisymm ap α ↔ ap ⊆ α ∪ α.inv := Iff.rfl

/-- Pointwise characterization of `IsCoantisymm`. -/
@[constructive_zf]
theorem isCoantisymm_iff_forall {S : Type*} {ap α : SetRel S S} :
    IsCoantisymm ap α ↔ ∀ ⦃x y : S⦄, (x, y) ∈ ap → (x, y) ∈ α ∨ (y, x) ∈ α :=
  ⟨fun h _ _ hap ↦ h hap, fun h ⟨_, _⟩ hap ↦ h hap⟩

/-- A co-quasiorder is a strongly irreflexive and co-transitive relation. -/
@[expose]
def IsCoquasiorder {S : Type*} (ap α : SetRel S S) : Prop :=
  IsStronglyIrrefl ap α ∧ IsCotrans α

/-- Unfolding lemma for `IsCoquasiorder`. -/
@[constructive_zf]
theorem isCoquasiorder_def {S : Type*} (ap α : SetRel S S) :
    IsCoquasiorder ap α = (IsStronglyIrrefl ap α ∧ IsCotrans α) := rfl

/-- Equivalence characterization of `IsCoquasiorder`. -/
@[constructive_zf, simp, grind =]
theorem isCoquasiorder_iff {S : Type*} {ap α : SetRel S S} :
    IsCoquasiorder ap α ↔ IsStronglyIrrefl ap α ∧ IsCotrans α := Iff.rfl

/-- A co-equivalence is a symmetric co-quasiorder. -/
@[expose]
def IsCoequiv {S : Type*} (ap α : SetRel S S) : Prop :=
  IsCoquasiorder ap α ∧ α.IsSymm

/-- Unfolding lemma for `IsCoequiv`. -/
@[constructive_zf]
theorem isCoequiv_def {S : Type*} (ap α : SetRel S S) :
    IsCoequiv ap α = (IsCoquasiorder ap α ∧ α.IsSymm) := rfl

/-- Equivalence characterization of `IsCoequiv`. -/
@[constructive_zf, simp, grind =]
theorem isCoequiv_iff {S : Type*} {ap α : SetRel S S} :
    IsCoequiv ap α ↔ IsCoquasiorder ap α ∧ α.IsSymm := Iff.rfl

/-- A co-order is a co-antisymmetric co-quasiorder. -/
@[expose]
def IsCoorder {S : Type*} (ap α : SetRel S S) : Prop :=
  IsCoquasiorder ap α ∧ IsCoantisymm ap α

/-- Unfolding lemma for `IsCoorder`. -/
@[constructive_zf]
theorem isCoorder_def {S : Type*} (ap α : SetRel S S) :
    IsCoorder ap α = (IsCoquasiorder ap α ∧ IsCoantisymm ap α) := rfl

/-- Equivalence characterization of `IsCoorder`. -/
@[constructive_zf, simp, grind =]
theorem isCoorder_iff {S : Type*} {ap α : SetRel S S} :
    IsCoorder ap α ↔ IsCoquasiorder ap α ∧ IsCoantisymm ap α := Iff.rfl

/-- Extensionality of a binary relation `α` with respect to Bishop equality `≈`. -/
@[expose]
def IsRelExtensional {S : Type*} [Setoid S] (α : SetRel S S) : Prop :=
  ∀ ⦃x x' y y' : S⦄, x ≈ x' → y ≈ y' → (x, y) ∈ α → (x', y') ∈ α

/-- Unfolding lemma for `IsRelExtensional`. -/
@[constructive_zf]
theorem isRelExtensional_def {S : Type*} [Setoid S] (α : SetRel S S) :
    IsRelExtensional α =
      ∀ ⦃x x' y y' : S⦄, x ≈ x' → y ≈ y' → (x, y) ∈ α → (x', y') ∈ α := rfl

/-- Equivalence characterization of `IsRelExtensional`. -/
@[constructive_zf, simp, grind =]
theorem isRelExtensional_iff {S : Type*} [Setoid S] {α : SetRel S S} :
    IsRelExtensional α ↔
      ∀ ⦃x x' y y' : S⦄, x ≈ x' → y ≈ y' → (x, y) ∈ α → (x', y') ∈ α := Iff.rfl

/-- An apartness relation is extensional with respect to `≈`. -/
@[constructive_zf]
theorem IsApartness.isRelExtensional {S : Type*} [Setoid S] (ap : SetRel S S)
    [IsApartness ap] : IsRelExtensional ap :=
  fun _ _ _ _ hx hy h ↦ IsApartness.ext h hx hy

section RelationEquivalences

/-- For any extensional relation `α`, `α.IsIrrefl` is equivalent to `α ⊆ coDiag S`. -/
@[constructive_zf]
theorem isIrrefl_iff_subset_coDiag {S : Type*} [Setoid S] {α : SetRel S S}
    (hExt : IsRelExtensional α) : α.IsIrrefl ↔ α ⊆ coDiag S :=
  ⟨fun h ⟨x, _⟩ hxy he ↦
    h.irrefl x (hExt (Setoid.refl x) (Setoid.symm he) hxy),
   fun h ↦ ⟨fun x hxx ↦ h hxx (Setoid.refl x)⟩⟩

/-- For discrete Bishop equality `eqSetoid S`, `α.IsIrrefl` is equivalent to `α ⊆ coDiag S`. -/
@[constructive_zf]
theorem isIrrefl_iff_subset_coDiag_eq {S : Type*} {α : SetRel S S} :
    let _ : Setoid S := eqSetoid S
    α.IsIrrefl ↔ α ⊆ coDiag S := by
  let _ : Setoid S := eqSetoid S
  refine isIrrefl_iff_subset_coDiag fun _ _ _ _ hx hy h ↦ ?_
  rw [← hx, ← hy]
  exact h

/-- Co-transitivity of `α` is equivalent to `α ⊆ coComp α α`. -/
@[constructive_zf]
theorem isCotrans_iff_subset_coComp {S : Type*} {α : SetRel S S} :
    IsCotrans α ↔ α ⊆ coComp α α :=
  ⟨fun h ⟨_, _⟩ hxy _ ↦ h hxy, fun h _ _ z hxy ↦ h hxy z⟩

/-- `IsCotrans α` coincides with Mathlib's `IsOrderConnected S (· ~[α] ·)`. -/
@[constructive_zf]
theorem isCotrans_iff_isOrderConnected {S : Type*} {α : SetRel S S} :
    IsCotrans α ↔ IsOrderConnected S (· ~[α] ·) :=
  ⟨fun h ↦ ⟨fun _ _ _ hac ↦ h hac⟩, fun h _ _ z hxy ↦ h.conn _ z _ hxy⟩

/-- Every strongly irreflexive relation is contained in the co-diagonal `coDiag S`. -/
@[constructive_zf]
theorem isStronglyIrrefl_imp_subset_coDiag {S : Type*} [Setoid S] {ap α : SetRel S S}
    (h : IsStronglyIrrefl ap α) [IsApartness ap] : α ⊆ coDiag S :=
  fun ⟨_, _⟩ hxy ↦ IsApartness.ne (h hxy)

/-- Every strongly irreflexive relation is irreflexive (`SetRel.IsIrrefl`). -/
@[constructive_zf]
theorem isStronglyIrrefl_imp_irrefl {S : Type*} [Setoid S] {ap α : SetRel S S}
    (h : IsStronglyIrrefl ap α) [IsApartness ap] : α.IsIrrefl :=
  ⟨fun x hxx ↦ isStronglyIrrefl_imp_subset_coDiag h hxx (Setoid.refl x)⟩

end RelationEquivalences

section CoquasiorderHelpers

/-- Strong irreflexivity component of a co-quasiorder. -/
@[constructive_zf]
theorem IsCoquasiorder.stronglyIrrefl {S : Type*} {ap τ : SetRel S S}
    (hτ : IsCoquasiorder ap τ) : IsStronglyIrrefl ap τ :=
  hτ.1

/-- Co-transitivity component of a co-quasiorder. -/
@[constructive_zf]
theorem IsCoquasiorder.cotrans {S : Type*} {ap τ : SetRel S S}
    (hτ : IsCoquasiorder ap τ) : IsCotrans τ :=
  hτ.2

/-- Any pair in a co-quasiorder lies in the apartness relation. -/
@[constructive_zf]
theorem IsCoquasiorder.mem_ap {S : Type*} {ap τ : SetRel S S}
    (hτ : IsCoquasiorder ap τ) ⦃x y : S⦄ (h : (x, y) ∈ τ) : (x, y) ∈ ap :=
  hτ.1 h

variable {S : Type*} [Setoid S] {ap τ : SetRel S S}

/-- Every co-quasiorder on a set with apartness is irreflexive. -/
@[constructive_zf]
theorem IsCoquasiorder.irrefl (hτ : IsCoquasiorder ap τ) [IsApartness ap] : τ.IsIrrefl :=
  isStronglyIrrefl_imp_irrefl hτ.1

/-- `Setoid`-equivalent pairs cannot belong to a co-quasiorder. -/
@[constructive_zf]
theorem IsCoquasiorder.setoid_le_compl (hτ : IsCoquasiorder ap τ) [IsApartness ap]
    ⦃x y : S⦄ (he : x ≈ y) : (x, y) ∉ τ :=
  fun hxy ↦ IsApartness.ne (hτ.1 hxy) he

/-- Every co-quasiorder on a set with apartness is extensional with respect to `≈`. -/
@[constructive_zf]
theorem IsCoquasiorder.relExtensional (hτ : IsCoquasiorder ap τ) [IsApartness ap] :
    IsRelExtensional τ := by
  intro x x' y y' hx hy hxy
  have hx'y : (x', y) ∈ τ := by
    rcases hτ.2 (z := x') hxy with hxx' | hx'y
    · exact False.elim (hτ.setoid_le_compl hx hxx')
    · exact hx'y
  rcases hτ.2 (z := y') hx'y with hx'y' | hy'y
  · exact hx'y'
  · exact False.elim (hτ.setoid_le_compl (Setoid.symm hy) hy'y)

end CoquasiorderHelpers

/-- Lemma `ch-msa-*properties`: monotonicity of co-composition `coComp`. -/
@[constructive_zf]
theorem lemma_ch_msa_coComp_mono {S : Type*} {α β γ δ : SetRel S S}
    (h₁ : α ⊆ γ) (h₂ : β ⊆ δ) : coComp α β ⊆ coComp γ δ :=
  fun ⟨_, _⟩ h z ↦ (h z).imp (fun ha ↦ h₁ ha) (fun hb ↦ h₂ hb)

/-- Lemma `ch-msa-pl2` (i), left: if `α` is strongly irreflexive, then `α * β ⊆ β`. -/
@[constructive_zf]
theorem lemma_ch_msa_pl2_i_left {S : Type*} [Setoid S] {ap α β : SetRel S S}
    (h : IsStronglyIrrefl ap α) [IsApartness ap] : coComp α β ⊆ β := by
  rintro ⟨x, y⟩ hxy
  rcases hxy x with hxx | hxy'
  · exact False.elim (IsApartness.irrefl x (h hxx))
  · exact hxy'

/-- Lemma `ch-msa-pl2` (i), right: if `β` is strongly irreflexive, then `α * β ⊆ α`. -/
@[constructive_zf]
theorem lemma_ch_msa_pl2_i_right {S : Type*} [Setoid S] {ap α β : SetRel S S}
    (h : IsStronglyIrrefl ap β) [IsApartness ap] : coComp α β ⊆ α := by
  rintro ⟨x, y⟩ hxy
  rcases hxy y with hxy' | hyy
  · exact hxy'
  · exact False.elim (IsApartness.irrefl y (h hyy))

/-- Lemma `ch-msa-pl2` (ii): if `α` is strongly irreflexive, then `α * α` is
strongly irreflexive. -/
@[constructive_zf]
theorem lemma_ch_msa_pl2_ii {S : Type*} [Setoid S] {ap α : SetRel S S}
    (h : IsStronglyIrrefl ap α) [IsApartness ap] : IsStronglyIrrefl ap (coComp α α) :=
  fun _ hxy ↦ h (lemma_ch_msa_pl2_i_left h hxy)

/-- Lemma `ch-msa-pl2`: properties of co-composition `coComp` with strongly irreflexive
relations. -/
@[constructive_zf]
theorem lemma_ch_msa_pl2 {S : Type*} [Setoid S] {ap : SetRel S S} (α β : SetRel S S)
    [IsApartness ap] :
    (IsStronglyIrrefl ap α → coComp α β ⊆ β) ∧
      (IsStronglyIrrefl ap β → coComp α β ⊆ α) ∧
      (IsStronglyIrrefl ap α → IsStronglyIrrefl ap (coComp α α)) :=
  ⟨fun h ↦ lemma_ch_msa_pl2_i_left h, fun h ↦ lemma_ch_msa_pl2_i_right h,
   fun h ↦ lemma_ch_msa_pl2_ii h⟩

/-- Lemma `ch-msa-sepl2` (strong irreflexivity): `α.inv` is strongly irreflexive when `α` is. -/
@[constructive_zf]
theorem lemma_ch_msa_sepl2_stronglyIrrefl {S : Type*} [Setoid S] {ap α : SetRel S S}
    (h : IsStronglyIrrefl ap α) [IsApartness ap] : IsStronglyIrrefl ap α.inv :=
  fun ⟨_, _⟩ hxy ↦ IsApartness.symm (h hxy)

/-- Lemma `ch-msa-sepl2` (co-transitivity): `α.inv` is co-transitive when `α` is. -/
@[constructive_zf]
theorem lemma_ch_msa_sepl2_cotrans {S : Type*} {α : SetRel S S}
    (h : IsCotrans α) : IsCotrans α.inv :=
  fun _ _ _ hxy ↦ (h hxy).symm

/-- `α.inv` is a co-quasiorder whenever `α` is a co-quasiorder. -/
@[constructive_zf]
theorem lemma_ch_msa_sepl2_coquasiorder {S : Type*} [Setoid S] {ap α : SetRel S S}
    (h : IsCoquasiorder ap α) [IsApartness ap] : IsCoquasiorder ap α.inv :=
  ⟨lemma_ch_msa_sepl2_stronglyIrrefl h.1, lemma_ch_msa_sepl2_cotrans h.2⟩

/-- Lemma `ch-msa-sepl2`: if `α` is strongly irreflexive or co-transitive, then `α.inv`
preserves that property. -/
@[constructive_zf]
theorem lemma_ch_msa_sepl2 {S : Type*} [Setoid S] {ap : SetRel S S} (α : SetRel S S)
    [IsApartness ap] :
    (IsStronglyIrrefl ap α → IsStronglyIrrefl ap α.inv) ∧
      (IsCotrans α → IsCotrans α.inv) :=
  ⟨fun h ↦ lemma_ch_msa_sepl2_stronglyIrrefl h, lemma_ch_msa_sepl2_cotrans⟩

/-- Lemma `ch-msa-reflexiveconsistent` (i): `α` is strongly irreflexive if and only if
`~α` is reflexive. -/
@[constructive_zf]
theorem lemma_ch_msa_reflexiveconsistent_i {S : Type*} [Setoid S] (ap α : SetRel S S)
    [IsApartness ap] :
    IsStronglyIrrefl ap α ↔ SetRel.IsRefl (apartCompl (prodApart ap ap) α) := by
  refine ⟨fun h ↦ ⟨fun x ⟨_, _⟩ hab ↦ ?_⟩, fun h ⟨x, y⟩ hxy ↦ ?_⟩
  · exact (IsApartness.cotrans (y := x) (h hab)).imp_left (fun h' ↦ IsApartness.symm h')
  · rcases h.refl x (x, y) hxy with hxx | hxy'
    · exact False.elim (IsApartness.irrefl x hxx)
    · exact hxy'

/-- Lemma `ch-msa-reflexiveconsistent` (ii): if `α` is symmetric, then `~α` is symmetric. -/
@[constructive_zf]
theorem lemma_ch_msa_reflexiveconsistent_ii {S : Type*} {ap α : SetRel S S}
    (hsymm : α.IsSymm) : SetRel.IsSymm (apartCompl (prodApart ap ap) α) :=
  ⟨fun _ _ h ⟨a, b⟩ hab ↦ (h (b, a) (hsymm.symm _ _ hab)).symm⟩

/-- Lemma `ch-msa-reflexiveconsistent` (iii): if `α` is co-transitive, then `~α` is transitive. -/
@[constructive_zf]
theorem lemma_ch_msa_reflexiveconsistent_iii {S : Type*} [Setoid S] {ap α : SetRel S S}
    (hcot : IsCotrans α) [IsApartness ap] :
    SetRel.IsTrans (apartCompl (prodApart ap ap) α) := by
  refine ⟨fun x y z hxy hyz ⟨a, b⟩ hab ↦ ?_⟩
  rcases hcot (z := y) hab with hay | hyb
  · rcases hxy (a, y) hay with hxa | hyy
    · exact Or.inl hxa
    · exact False.elim (IsApartness.irrefl y hyy)
  · rcases hyz (y, b) hyb with hyy | hzb
    · exact False.elim (IsApartness.irrefl y hyy)
    · exact Or.inr hzb

/-- Lemma `ch-msa-reflexiveconsistent` (iv): if `α` is co-antisymmetric and `ap` is tight,
then `~α` is antisymmetric with respect to `≈`. -/
@[constructive_zf]
theorem lemma_ch_msa_reflexiveconsistent_iv {S : Type*} [Setoid S] {ap α : SetRel S S}
    (hco : IsCoantisymm ap α) [IsTightApartness ap] ⦃x y : S⦄
    (hxy : (x, y) ∈ apartCompl (prodApart ap ap) α)
    (hyx : (y, x) ∈ apartCompl (prodApart ap ap) α) : x ≈ y := by
  refine IsTightApartness.tight (ap := ap) fun hap ↦ ?_
  let _ : Setoid (S × S) := Setoid.prod ‹_› ‹_›
  have hProdAp : IsApartness (prodApart ap ap) := instIsApartnessProd ap ap
  rcases hco hap with hα | hα'
  · exact @apartCompl_subset_compl (S × S) _ (prodApart ap ap) hProdAp α (x, y) hxy hα
  · exact @apartCompl_subset_compl (S × S) _ (prodApart ap ap) hProdAp α (y, x) hyx hα'

/-- Lemma `ch-msa-reflexiveconsistent` (iv) on discrete equality `eqSetoid S`:
if `α` is co-antisymmetric and `ap` is tight on `eqSetoid S`, then `~α` satisfies
`Std.Antisymm`. -/
@[constructive_zf]
theorem lemma_ch_msa_reflexiveconsistent_iv_eq {S : Type*} {ap α : SetRel S S}
    (ht : @IsTightApartness S (eqSetoid S) ap) (hco : IsCoantisymm ap α) :
    Std.Antisymm (· ~[apartCompl (prodApart ap ap) α] ·) :=
  ⟨fun _ _ hxy hyx ↦ @lemma_ch_msa_reflexiveconsistent_iv S (eqSetoid S) ap α hco ht _ _ hxy hyx⟩

/-- Lemma `ch-msa-reflexiveconsistent`: relational properties preserved by the apartness
complement `~α`. -/
@[constructive_zf]
theorem lemma_ch_msa_reflexiveconsistent {S : Type*} [Setoid S] (ap α : SetRel S S)
    [IsApartness ap] :
    (IsStronglyIrrefl ap α ↔ SetRel.IsRefl (apartCompl (prodApart ap ap) α)) ∧
      (α.IsSymm → SetRel.IsSymm (apartCompl (prodApart ap ap) α)) ∧
      (IsCotrans α → SetRel.IsTrans (apartCompl (prodApart ap ap) α)) ∧
      (IsCoantisymm ap α → IsTightApartness ap →
        ∀ ⦃x y : S⦄, (x, y) ∈ apartCompl (prodApart ap ap) α →
          (y, x) ∈ apartCompl (prodApart ap ap) α → x ≈ y) :=
  ⟨lemma_ch_msa_reflexiveconsistent_i ap α,
   fun h ↦ lemma_ch_msa_reflexiveconsistent_ii h,
   fun h ↦ lemma_ch_msa_reflexiveconsistent_iii (ap := ap) h,
   fun hco ht x y hxy hyx ↦ @lemma_ch_msa_reflexiveconsistent_iv S _ ap α hco ht x y hxy hyx⟩

/-- Proposition `ch-msa-senegcompl` (i): every co-quasiorder `τ` on `S` is a qd-subset of
`S × S` with respect to `prodApart ap ap`. -/
@[constructive_zf]
theorem prop_ch_msa_senegcompl_i {S : Type*} [Setoid S] {ap τ : SetRel S S}
    (hτ : IsCoquasiorder ap τ) [IsApartness ap] :
    IsQDSubset (prodApart ap ap) τ := by
  rintro ⟨x, y⟩ ⟨a, b⟩ hab
  rcases hτ.2 (z := x) hab with hax | hxb
  · exact Or.inr (Or.inl (IsApartness.symm (hτ.1 hax)))
  · rcases hτ.2 (z := y) hxb with hxy | hyb
    · exact Or.inl hxy
    · exact Or.inr (Or.inr (hτ.1 hyb))

/-- Proposition `ch-msa-senegcompl` (ii): for every co-quasiorder `τ`, `~τ = τᶜ`. -/
@[constructive_zf]
theorem prop_ch_msa_senegcompl_ii {S : Type*} [Setoid S] {ap τ : SetRel S S}
    (hτ : IsCoquasiorder ap τ) [IsApartness ap] :
    apartCompl (prodApart ap ap) τ = τᶜ :=
  @senegcom_ii (S × S) (Setoid.prod ‹_› ‹_›) (prodApart ap ap) τ
    (prop_ch_msa_senegcompl_i hτ) (instIsApartnessProd ap ap)

/-- Proposition `ch-msa-senegcompl` (iii): for every co-quasiorder `τ`, `τᶜ` is reflexive,
transitive, and extensional with respect to `≈`. -/
@[constructive_zf]
theorem prop_ch_msa_senegcompl_iii {S : Type*} [Setoid S] {ap τ : SetRel S S}
    (hτ : IsCoquasiorder ap τ) [IsApartness ap] :
    IsPreorder S (· ~[τᶜ] ·) ∧ IsRelExtensional τᶜ := by
  have heq : apartCompl (prodApart ap ap) τ = τᶜ := prop_ch_msa_senegcompl_ii hτ
  have hrefl : SetRel.IsRefl (τᶜ : SetRel S S) :=
    heq ▸ (lemma_ch_msa_reflexiveconsistent_i ap τ).mp hτ.1
  have htrans : SetRel.IsTrans (τᶜ : SetRel S S) :=
    heq ▸ lemma_ch_msa_reflexiveconsistent_iii (ap := ap) hτ.2
  refine ⟨@IsPreorder.mk S (· ~[τᶜ] ·) hrefl htrans, ?_⟩
  intro x x' y y' hx hy hxy h'
  exact hxy (hτ.relExtensional (Setoid.symm hx) (Setoid.symm hy) h')

/-- Proposition `ch-msa-senegcompl`: for any co-quasiorder `τ`, `τ` is a `qd`-subset of `S × S`,
`~τ = τᶜ`, and `τᶜ` is an extensional quasiorder. -/
@[constructive_zf]
theorem prop_ch_msa_senegcompl {S : Type*} [Setoid S] {ap τ : SetRel S S}
    (hτ : IsCoquasiorder ap τ) [IsApartness ap] :
    IsQDSubset (prodApart ap ap) τ ∧
      apartCompl (prodApart ap ap) τ = τᶜ ∧
      (IsPreorder S (· ~[τᶜ] ·) ∧ IsRelExtensional τᶜ) :=
  ⟨prop_ch_msa_senegcompl_i hτ, prop_ch_msa_senegcompl_ii hτ, prop_ch_msa_senegcompl_iii hτ⟩

/-- Lemma `ch-msa-cun`: the union of two co-quasiorders is a co-quasiorder. -/
@[constructive_zf]
theorem lemma_ch_msa_cun {S : Type*} {ap τ σ : SetRel S S}
    (hτ : IsCoquasiorder ap τ) (hσ : IsCoquasiorder ap σ) :
    IsCoquasiorder ap (τ ∪ σ) := by
  refine ⟨fun _ h ↦ h.elim (fun ht ↦ hτ.1 ht) (fun hs ↦ hσ.1 hs), ?_⟩
  refine isCotrans_iff_subset_coComp.mpr ?_
  have hsub₁ : τ ⊆ τ ∪ σ := fun _ ht ↦ Or.inl ht
  have hsub₂ : σ ⊆ τ ∪ σ := fun _ hs ↦ Or.inr hs
  have h₁ : coComp τ τ ⊆ coComp (τ ∪ σ) (τ ∪ σ) :=
    lemma_ch_msa_coComp_mono hsub₁ hsub₁
  have h₂ : coComp σ σ ⊆ coComp (τ ∪ σ) (τ ∪ σ) :=
    lemma_ch_msa_coComp_mono hsub₂ hsub₂
  rintro ⟨_, _⟩ (ht | hs)
  · exact h₁ (isCotrans_iff_subset_coComp.mp hτ.2 ht)
  · exact h₂ (isCotrans_iff_subset_coComp.mp hσ.2 hs)

end Papers.arxiv_2304_07290
