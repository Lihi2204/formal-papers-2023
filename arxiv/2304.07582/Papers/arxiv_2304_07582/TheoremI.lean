module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Raymond, "Shifts of finite type on
   locally finite groups", arXiv:2304.07582v2, https://arxiv.org/abs/2304.07582v2, DOI:
   https://doi.org/10.1017/etds.2024.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.Sofic
public import Mathlib.Data.Finsupp.Basic
public import Papers.arxiv_2304_07582.FreeExtensionSFT
public import TauCeti.GroupTheory.LocallyFinite

import Papers.arxiv_2304_07582.MarkedEvenShift

/-!
# Dynamical Characterizations of Locally Finite Groups via Shifts of Finite Type

This module formalizes Section 4.1 of Raymond's *Shifts of Finite Type on Locally Finite Groups*
(`main.tex`, `arXiv:2304.07582`) under standard Lean axioms,
establishing that an arbitrary group `G : Type u` is locally finite if and only if its subshifts of
finite type, sofic subshifts, strongly irreducible subshifts, and subshift automorphism groups over
finite discrete alphabets `A : Type v` satisfy any of five equivalent dynamical rigidity properties
(**Theorem I**, `isLocallyFinite_tfae_subshift.{u, v}`).

## Main declarations

* `Papers.«arxiv-2304.07582».mapAlphabetEquiv`,
  `Papers.«arxiv-2304.07582».mapAlphabetSubshiftEquiv`,
  `Papers.«arxiv-2304.07582».mapAlphabetEquiv_nonempty_iff`,
  `Papers.«arxiv-2304.07582».mapAlphabetEquiv_isOfFiniteType_iff`,
  `Papers.«arxiv-2304.07582».mapAlphabetEquiv_isStronglyIrreducible_iff`,
  `Papers.«arxiv-2304.07582».mapAlphabetEquiv_isSofic_iff`,
  `Papers.«arxiv-2304.07582».topEntropy_mapAlphabetEquiv`, and
  `Papers.«arxiv-2304.07582».mapAlphabetEquiv_isEntropyMinimal_iff`: discrete alphabet-bijection
  transport of subshifts across universes and preservation of dynamical and entropic invariants.
* `Papers.«arxiv-2304.07582».exists_finite_subgroup_freeExtension`,
  `Papers.«arxiv-2304.07582».isStronglyIrreducible_of_finite_subgroup_freeExtension`,
  `Papers.«arxiv-2304.07582».isStronglyIrreducible_of_isOfFiniteType_of_isLocallyFinite`,
  `exists_isOfFiniteType_not_isStronglyIrreducible_of_not_isLocallyFinite`,
  `Papers.«arxiv-2304.07582».isOfFiniteType_of_isStronglyIrreducible_of_isLocallyFinite`, and
  `Papers.«arxiv-2304.07582».isOfFiniteType_iff_isStronglyIrreducible_of_isLocallyFinite`:
  free-extension structure and equivalence of finite type and strong irreducibility on locally
  finite groups.
* `Papers.«arxiv-2304.07582».isOfFiniteType_of_isFactorMap_of_isLocallyFinite`,
  `Papers.«arxiv-2304.07582».isOfFiniteType_of_isSofic_of_isLocallyFinite`,
  `Papers.«arxiv-2304.07582».isSofic_iff_isOfFiniteType_of_isLocallyFinite`,
  `Papers.«arxiv-2304.07582».isSofic_freeExtension`, and
  `Papers.«arxiv-2304.07582».exists_isSofic_not_isOfFiniteType_of_not_isLocallyFinite`:
  equivalence of soficity and finite type on locally finite groups and sofic free extensions.
* `Papers.«arxiv-2304.07582».isLocallyFinite_aut_of_isLocallyFinite`,
  `Papers.«arxiv-2304.07582».isLocallyFinite_of_injective`,
  `Papers.«arxiv-2304.07582».isLocallyFinite_of_isLocallyFinite_aut_top`,
  `Papers.«arxiv-2304.07582».isLocallyFinite_of_forall_isOfFiniteType_isLocallyFinite_aut`, and
  `Papers.«arxiv-2304.07582».isLocallyFinite_tfae_subshift`: automorphism rigidity and Theorem I.
* `Papers.«arxiv-2304.07582».isLocallyFinite_multiplicative_finsupp_zmod2`,
  `Papers.«arxiv-2304.07582».infinite_multiplicative_finsupp_zmod2`,
  `Papers.«arxiv-2304.07582».witness_locallyFinite_finsupp_zmod2`, and
  `Papers.«arxiv-2304.07582».witness_not_locallyFinite_multiplicative_int`: concrete witnesses on
  `Multiplicative (ℕ →₀ ZMod 2)` and `Multiplicative ℤ`.

## Source correspondence

* `main.tex` (`arXiv:2304.07582`):
  - Section 1, lines 34--42: `isLocallyFinite_multiplicative_finsupp_zmod2`,
    `infinite_multiplicative_finsupp_zmod2`, `witness_locallyFinite_finsupp_zmod2`.
  - Section 1, `\label{thmI}` (lines 46--56) and Section 4.1 (lines 773--783):
    `isLocallyFinite_tfae_subshift`.
  - Section 4.1, `\label{LFG:SFT_are_ext}` (lines 791--796):
    `exists_finite_subgroup_freeExtension`.
  - Section 4.1, lines 799--827: `isStronglyIrreducible_of_finite_subgroup_freeExtension`,
    `isStronglyIrreducible_of_isOfFiniteType_of_isLocallyFinite`,
    `exists_isOfFiniteType_not_isStronglyIrreducible_of_not_isLocallyFinite`,
    `isOfFiniteType_of_isStronglyIrreducible_of_isLocallyFinite`,
    `isOfFiniteType_iff_isStronglyIrreducible_of_isLocallyFinite`.
  - Section 4.1.1, lines 837--865: `isOfFiniteType_of_isFactorMap_of_isLocallyFinite`,
    `isOfFiniteType_of_isSofic_of_isLocallyFinite`, `isSofic_iff_isOfFiniteType_of_isLocallyFinite`,
    `isSofic_freeExtension`, `exists_isSofic_not_isOfFiniteType_of_not_isLocallyFinite`.
  - Section 4.1.2, lines 884--930: `isLocallyFinite_aut_of_isLocallyFinite`,
    `isLocallyFinite_of_injective`, `isLocallyFinite_of_isLocallyFinite_aut_top`,
    `isLocallyFinite_of_forall_isOfFiniteType_isLocallyFinite_aut`.

## Formalization notes

In `main.tex` (`arXiv:2304.07582v2`, lines 867--874), implication
`(d) => (a)` of Theorem I (`\ref{thmI}\ref{I:ir2} \implies \ref{thmI}\ref{I:lf}`) cites strong
irreducibility of `evenShift H S` for arbitrary infinite finitely generated groups `H`, which fails
on `ThreeInvGroup` (`Papers.«arxiv-2304.07582».MarkedEvenShift`). Here `(d) => (a)` in
`isLocallyFinite_tfae_subshift` is proved unconditionally with no extra hypotheses on `G` by
applying `exists_isStronglyIrreducible_not_isOfFiniteType_of_not_isLocallyFinite` transported to
`ULift.{v} (Unit ⊕ Bool)` via `mapAlphabetEquiv`.
-/

public section
noncomputable section

namespace Papers.arxiv_2304_07582

open Function SymbolicDynamics FullShift Set

/-! ### 1. Discrete alphabet-bijection transport `mapAlphabetEquiv` -/

section MapAlphabetEquiv

section OneWay
variable {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology B] [Monoid G]

/-- Transport a multiplicative subshift `X : MulSubshift A G` across a bijection `e : A ≃ B` into a
discrete alphabet `B`, sending each configuration `x : G → A` to `e ∘ x : G → B`. -/
def mapAlphabetEquiv (e : A ≃ B) (X : MulSubshift A G) : MulSubshift B G where
  carrier := {y : G → B | (fun g ↦ e.symm (y g)) ∈ X}
  isClosed := X.isClosed.preimage
    (continuous_pi fun g ↦ continuous_of_discreteTopology.comp (continuous_apply g))
  mapsTo g _ hy := X.mapsTo g hy

/-- Definitional expansion of `mapAlphabetEquiv`. -/
theorem mapAlphabetEquiv_def (e : A ≃ B) (X : MulSubshift A G) :
    (mapAlphabetEquiv e X : Set (G → B)) = {y : G → B | (fun g ↦ e.symm (y g)) ∈ X} := by rfl

@[simp, grind =] theorem mem_mapAlphabetEquiv_iff {e : A ≃ B} {X : MulSubshift A G} {y : G → B} :
    y ∈ mapAlphabetEquiv e X ↔ (fun g ↦ e.symm (y g)) ∈ X := by rfl

/-- Composing a configuration `x` with `e` lies in `mapAlphabetEquiv e X` iff `x ∈ X`. -/
theorem comp_mem_mapAlphabetEquiv_iff (e : A ≃ B) (X : MulSubshift A G) {x : G → A} :
    (fun g ↦ e (x g)) ∈ mapAlphabetEquiv e X ↔ x ∈ X := by simp

@[simp] theorem mapAlphabetEquiv_top (e : A ≃ B) : mapAlphabetEquiv e (⊤ : MulSubshift A G) = ⊤ :=
  by ext; simp

@[simp] theorem mapAlphabetEquiv_bot (e : A ≃ B) : mapAlphabetEquiv e (⊥ : MulSubshift A G) = ⊥ :=
  by ext; simp

/-- `mapAlphabetEquiv e` is monotone with respect to subshift inclusion. -/
theorem mapAlphabetEquiv_mono (e : A ≃ B) {X₁ X₂ : MulSubshift A G} (h : X₁ ≤ X₂) :
    mapAlphabetEquiv e X₁ ≤ mapAlphabetEquiv e X₂ := fun _ hy ↦ h hy

@[simp] theorem mapAlphabetEquiv_le_iff (e : A ≃ B) {X₁ X₂ : MulSubshift A G} :
    mapAlphabetEquiv e X₁ ≤ mapAlphabetEquiv e X₂ ↔ X₁ ≤ X₂ :=
  ⟨fun h _ hx ↦ by simpa using h ((comp_mem_mapAlphabetEquiv_iff e X₁).mpr hx),
    mapAlphabetEquiv_mono e⟩

@[simp] theorem mapAlphabetEquiv_lt_iff (e : A ≃ B) {X₁ X₂ : MulSubshift A G} :
    mapAlphabetEquiv e X₁ < mapAlphabetEquiv e X₂ ↔ X₁ < X₂ := by
  simp only [lt_iff_le_not_ge, mapAlphabetEquiv_le_iff]

/-- `mapAlphabetEquiv e X` is nonempty if and only if `X` is nonempty. -/
theorem mapAlphabetEquiv_nonempty_iff (e : A ≃ B) {X : MulSubshift A G} :
    (mapAlphabetEquiv e X : Set (G → B)).Nonempty ↔ (X : Set (G → A)).Nonempty :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨fun g ↦ e.symm (y g), hy⟩,
    fun ⟨x, hx⟩ ↦ ⟨fun g ↦ e (x g), (comp_mem_mapAlphabetEquiv_iff e X).mpr hx⟩⟩

/-- `mapAlphabetEquiv e` preserves topological entropy. -/
theorem topEntropy_mapAlphabetEquiv (e : A ≃ B) (X : MulSubshift A G) :
    (mapAlphabetEquiv e X).topEntropy = X.topEntropy :=
  (MulSubshift.topEntropy_eq_of_mulEquiv_equiv (MulEquiv.refl G) e
    fun _ ↦ (comp_mem_mapAlphabetEquiv_iff e X).symm).symm

end OneWay

section BothDiscreteMonoid
variable {A B G : Type*} [TopologicalSpace A] [DiscreteTopology A]
  [TopologicalSpace B] [DiscreteTopology B] [Monoid G]

@[simp] theorem mapAlphabetEquiv_refl (X : MulSubshift A G) :
    mapAlphabetEquiv (Equiv.refl A) X = X := by ext; simp

@[simp] theorem mapAlphabetEquiv_symm_mapAlphabetEquiv (e : A ≃ B) (X : MulSubshift A G) :
    mapAlphabetEquiv e.symm (mapAlphabetEquiv e X) = X := by ext; simp

/-- Canonical topological conjugacy `X ≃ mapAlphabetEquiv e X` induced by a bijection `e : A ≃ B`
between discrete alphabets. -/
def mapAlphabetSubshiftEquiv (e : A ≃ B) (X : MulSubshift A G) :
    MulSubshiftEquiv X (mapAlphabetEquiv e X) :=
  MulSubshiftEquiv.ofEquiv
    { toFun := fun x ↦ ⟨fun g ↦ e (x.1 g), (comp_mem_mapAlphabetEquiv_iff e X).mpr x.2⟩
      invFun := fun y ↦ ⟨fun g ↦ e.symm (y.1 g), y.2⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun g ↦ e.symm_apply_apply (x.1 g)
      right_inv := fun y ↦ Subtype.ext <| funext fun g ↦ e.apply_symm_apply (y.1 g) }
    (((continuous_pi fun g ↦ continuous_of_discreteTopology.comp (continuous_apply g)).comp
      continuous_subtype_val).subtype_mk _)
    (((continuous_pi fun g ↦ continuous_of_discreteTopology.comp (continuous_apply g)).comp
      continuous_subtype_val).subtype_mk _)
    (fun _ _ ↦ Subtype.ext rfl)

@[simp, grind =] theorem coe_mapAlphabetSubshiftEquiv_apply (e : A ≃ B) (X : MulSubshift A G)
    (x : X) (g : G) : (mapAlphabetSubshiftEquiv e X x : G → B) g = e (x.1 g) := by rfl

@[simp, grind =] theorem coe_mapAlphabetSubshiftEquiv_symm_apply (e : A ≃ B) (X : MulSubshift A G)
    (y : mapAlphabetEquiv e X) (g : G) :
    ((mapAlphabetSubshiftEquiv e X).symm y : G → A) g = e.symm (y.1 g) := by rfl

/-- `mapAlphabetEquiv e` preserves and reflects entropy minimality. -/
theorem mapAlphabetEquiv_isEntropyMinimal_iff (e : A ≃ B) {X : MulSubshift A G} :
    (mapAlphabetEquiv e X).IsEntropyMinimal ↔ X.IsEntropyMinimal := by
  simp only [MulSubshift.isEntropyMinimal_iff, topEntropy_mapAlphabetEquiv]
  refine ⟨fun h Y hYne hYX ↦ ?_, fun h Z hZne hZX ↦ ?_⟩
  · simpa only [topEntropy_mapAlphabetEquiv] using
      h (mapAlphabetEquiv e Y) ((mapAlphabetEquiv_nonempty_iff e).mpr hYne)
        ((mapAlphabetEquiv_lt_iff e).mpr hYX)
  · simpa only [topEntropy_mapAlphabetEquiv] using
      h (mapAlphabetEquiv e.symm Z) ((mapAlphabetEquiv_nonempty_iff e.symm).mpr hZne)
        (by simpa [mapAlphabetEquiv_lt_iff e.symm] using (mapAlphabetEquiv_lt_iff e.symm).mpr hZX)

end BothDiscreteMonoid

section LeftCancelMonoid
variable {A B G : Type*} [TopologicalSpace A] [DiscreteTopology A]
  [TopologicalSpace B] [DiscreteTopology B] [Monoid G] [IsLeftCancelMul G]

/-- `mapAlphabetEquiv e` commutes with `MulSubshift.ofForbidden` by relabeling pattern configs on
their supports. -/
theorem mapAlphabetEquiv_ofForbidden [Inhabited A] [Inhabited B] (e : A ≃ B)
    (F : Set (Pattern A G)) :
    mapAlphabetEquiv e (MulSubshift.ofForbidden F) =
      MulSubshift.ofForbidden
        ((fun p : Pattern A G ↦ Pattern.fromConfig (fun g ↦ e (p.config g)) p.support) '' F) := by
  ext y; simp only [mem_mapAlphabetEquiv_iff, MulSubshift.mem_ofForbidden_iff, mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Pattern.mulOccursInAt_iff,
    Pattern.fromConfig_support]
  refine forall₂_congr fun p _ ↦ forall_congr' fun g ↦ not_congr <| forall₂_congr fun h hh ↦ ?_
  rw [Pattern.fromConfig_config_of_mem _ _ hh]
  exact ⟨fun heq ↦ by simpa using congrArg e heq, fun heq ↦ by simpa using congrArg e.symm heq⟩

private theorem isOfFiniteType_mapAlphabetEquiv [Inhabited A] [Inhabited B] (e : A ≃ B)
    {X : MulSubshift A G} (hX : X.IsOfFiniteType) : (mapAlphabetEquiv e X).IsOfFiniteType := by
  classical
  rcases hX with ⟨F, rfl⟩
  refine ⟨F.image (fun p ↦ Pattern.fromConfig (fun g ↦ e (p.config g)) p.support), ?_⟩
  rw [mapAlphabetEquiv_ofForbidden, Finset.coe_image]

/-- `mapAlphabetEquiv e` preserves and reflects `MulSubshift.IsOfFiniteType`. -/
theorem mapAlphabetEquiv_isOfFiniteType_iff [Inhabited A] [Inhabited B] (e : A ≃ B)
    {X : MulSubshift A G} : (mapAlphabetEquiv e X).IsOfFiniteType ↔ X.IsOfFiniteType :=
  ⟨fun h ↦ mapAlphabetEquiv_symm_mapAlphabetEquiv e X ▸ isOfFiniteType_mapAlphabetEquiv e.symm h,
    isOfFiniteType_mapAlphabetEquiv e⟩

/-- `mapAlphabetEquiv e` preserves and reflects `MulSubshift.IsSofic`. -/
theorem mapAlphabetEquiv_isSofic_iff (e : A ≃ B) {X : MulSubshift A G} :
    (mapAlphabetEquiv e X).IsSofic ↔ X.IsSofic :=
  (MulSubshift.isSofic_congr (mapAlphabetSubshiftEquiv e X)).symm

end LeftCancelMonoid

private theorem isStronglyIrreducible_mapAlphabetEquiv {A B G : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [DiscreteTopology B] [Group G] (e : A ≃ B) {X : MulSubshift A G}
    (hX : X.IsStronglyIrreducible) : (mapAlphabetEquiv e X).IsStronglyIrreducible := by
  rcases MulSubshift.isStronglyIrreducible_iff.mp hX with ⟨K, hK⟩
  refine MulSubshift.isStronglyIrreducible_iff.mpr ⟨K, fun F₁ F₂ y₁ y₂ hy₁ hy₂ hsep ↦ ?_⟩
  obtain ⟨x, hx, hx₁, hx₂⟩ := hK F₁ F₂ (fun g ↦ e.symm (y₁ g)) (fun g ↦ e.symm (y₂ g)) hy₁ hy₂ hsep
  exact ⟨fun g ↦ e (x g), (comp_mem_mapAlphabetEquiv_iff e X).mpr hx,
    fun a ha ↦ by simpa using congrArg e (hx₁ a ha),
    fun b hb ↦ by simpa using congrArg e (hx₂ b hb)⟩

/-- `mapAlphabetEquiv e` preserves and reflects `MulSubshift.IsStronglyIrreducible`. -/
theorem mapAlphabetEquiv_isStronglyIrreducible_iff {A B G : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B] [Group G] (e : A ≃ B)
    {X : MulSubshift A G} :
    (mapAlphabetEquiv e X).IsStronglyIrreducible ↔ X.IsStronglyIrreducible :=
  ⟨fun h ↦ mapAlphabetEquiv_symm_mapAlphabetEquiv e X ▸
      isStronglyIrreducible_mapAlphabetEquiv e.symm h,
    isStronglyIrreducible_mapAlphabetEquiv e⟩

end MapAlphabetEquiv

/-! ### 2. Free-extension structure and strong irreducibility on locally finite groups -/

section FreeExtensionAndSI

/-- Every subshift of finite type `X : MulSubshift A G` over a locally finite group `G` and a
discrete inhabited alphabet `A` is the free extension of a subshift of finite type `Y` on some
finite subgroup `H ≤ G`. -/
theorem exists_finite_subgroup_freeExtension {A G : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Inhabited A] [Group G] [TauCeti.Group.IsLocallyFinite G]
    {X : MulSubshift A G} (hX : X.IsOfFiniteType) :
    ∃ (H : Subgroup G) (_ : Finite H) (Y : MulSubshift A H),
      Y.IsOfFiniteType ∧ X = freeExtension Y := by
  obtain ⟨F, Y, hYsft, hXY⟩ := exists_finset_freeExtension hX
  exact ⟨Subgroup.closure (F : Set G), inferInstance, Y, hYsft, hXY⟩

/-- Any subshift `X : MulSubshift A G` equal to the free extension of a subshift `Y` on a finite
subgroup `H ≤ G` is strongly irreducible. -/
theorem isStronglyIrreducible_of_finite_subgroup_freeExtension {A G : Type*}
    [TopologicalSpace A] [Group G] {X : MulSubshift A G} {H : Subgroup G} [Finite H]
    {Y : MulSubshift A H} (hXY : X = freeExtension Y) : X.IsStronglyIrreducible :=
  hXY ▸ isStronglyIrreducible_freeExtension Y.isStronglyIrreducible_of_finite_group

/-- Over a locally finite group `G` and a discrete inhabited alphabet `A`, every subshift of finite
type `X : MulSubshift A G` is strongly irreducible. -/
theorem isStronglyIrreducible_of_isOfFiniteType_of_isLocallyFinite {A G : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Inhabited A] [Group G]
    [TauCeti.Group.IsLocallyFinite G] {X : MulSubshift A G} (hX : X.IsOfFiniteType) :
    X.IsStronglyIrreducible := by
  obtain ⟨H, _, Y, _, hXY⟩ := exists_finite_subgroup_freeExtension hX
  exact isStronglyIrreducible_of_finite_subgroup_freeExtension hXY

private lemma twoPointSubshift_eq_constBoolSubshift (H : Type*) [Group H] :
    twoPointSubshift H = constBoolSubshift H := by
  ext x; rw [mem_twoPointSubshift_iff, mem_constBoolSubshift_iff]
  refine ⟨fun hx k₁ k₂ ↦ hx.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h]), fun hx ↦ ?_⟩
  cases h1 : x 1
  · exact Or.inl (funext fun k ↦ (hx k 1).trans h1)
  · exact Or.inr (funext fun k ↦ (hx k 1).trans h1)

/-- For every non-locally-finite group `G`, there exists a nonempty `Bool`-subshift of finite type
on `G` that is not strongly irreducible. -/
theorem exists_isOfFiniteType_not_isStronglyIrreducible_of_not_isLocallyFinite
    {G : Type*} [Group G] (hG : ¬ TauCeti.Group.IsLocallyFinite G) :
    ∃ X : MulSubshift Bool G,
      (X : Set (G → Bool)).Nonempty ∧ X.IsOfFiniteType ∧ ¬ X.IsStronglyIrreducible := by
  rw [TauCeti.Group.isLocallyFinite_iff_forall_fg] at hG; push Not at hG
  obtain ⟨H, hFG, hInf⟩ := hG
  refine ⟨freeExtension (twoPointSubshift H),
    freeExtension_nonempty_iff.mpr (twoPointSubshift_nonempty H),
    isOfFiniteType_freeExtension twoPointSubshift_isOfFiniteType, fun hsi ↦ ?_⟩
  have hYsi : (twoPointSubshift H).IsStronglyIrreducible :=
    freeExtension_isStronglyIrreducible_iff.mp hsi
  rw [twoPointSubshift_eq_constBoolSubshift H] at hYsi
  exact not_isStronglyIrreducible_constBoolSubshift hYsi

private theorem isOfFiniteType_of_finite_group {A H : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] [Inhabited A] [Group H] [Finite H] (Y : MulSubshift A H) :
    Y.IsOfFiniteType := by
  let _ : Fintype H := Fintype.ofFinite H
  exact MulSubshift.HasWindow.isOfFiniteType (W := Finset.univ)
    ⟨forbiddenPatterns (Y : Set (H → A)), fun _ _ ↦ Finset.subset_univ _,
      Y.ofForbidden_forbiddenPatterns.symm⟩

/-- Over a locally finite group `G` and a finite discrete inhabited alphabet `A`, every strongly
irreducible subshift `X : MulSubshift A G` is of finite type. -/
theorem isOfFiniteType_of_isStronglyIrreducible_of_isLocallyFinite {A G : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A] [Group G]
    [TauCeti.Group.IsLocallyFinite G] {X : MulSubshift A G} (hX : X.IsStronglyIrreducible) :
    X.IsOfFiniteType := by
  obtain ⟨F, Y, _, hXY⟩ := exists_finset_freeExtension_of_isStronglyIrreducible hX
  exact hXY ▸ isOfFiniteType_freeExtension (isOfFiniteType_of_finite_group Y)

/-- Over a locally finite group `G` and a finite discrete inhabited alphabet `A`, a subshift
`X : MulSubshift A G` is of finite type if and only if it is strongly irreducible. -/
theorem isOfFiniteType_iff_isStronglyIrreducible_of_isLocallyFinite {A G : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A] [Group G]
    [TauCeti.Group.IsLocallyFinite G] {X : MulSubshift A G} :
    X.IsOfFiniteType ↔ X.IsStronglyIrreducible :=
  ⟨isStronglyIrreducible_of_isOfFiniteType_of_isLocallyFinite,
    isOfFiniteType_of_isStronglyIrreducible_of_isLocallyFinite⟩

end FreeExtensionAndSI

/-! ### 3. Sofic shifts on locally finite groups and free extensions of sofic shifts -/

section SoficOnLocallyFinite

private lemma exists_subgroup_localRule_eq_mulSlidingBlockCode {A B G : Type*} [Group G]
    (H : Subgroup G) (F : Finset G) (hFH : ∀ g ∈ F, g ∈ H) (β : (F → B) → A) :
    ∃ (U : Finset H) (f : (U → B) → A),
      mulSlidingBlockCode (U.map ⟨Subtype.val, Subtype.val_injective⟩)
        (liftSubgroupLocalRule U f) = mulSlidingBlockCode F β := by
  classical
  let U : Finset H := F.preimage Subtype.val Subtype.val_injective.injOn
  let f : (U → B) → A := fun v ↦ β fun g ↦ v ⟨⟨g.1, hFH g.1 g.2⟩, Finset.mem_preimage.mpr g.2⟩
  refine ⟨U, f, funext fun x ↦ funext fun g ↦ ?_⟩
  simp only [mulSlidingBlockCode_apply, liftSubgroupLocalRule_apply, f]

/-- Over a locally finite group `G` and finite discrete inhabited alphabets `A` and `B`, any factor
image `Y : MulSubshift A G` of a subshift of finite type `X : MulSubshift B G` is of finite type. -/
theorem isOfFiniteType_of_isFactorMap_of_isLocallyFinite {A B G : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Inhabited B]
    [Group G] [TauCeti.Group.IsLocallyFinite G]
    {X : MulSubshift B G} {Y : MulSubshift A G} {φ : X → Y}
    (hX : X.IsOfFiniteType) (hφ : X.IsFactorMap Y φ) : Y.IsOfFiniteType := by
  classical
  obtain ⟨F₁, Y₀, _, hXY₀⟩ := exists_finset_freeExtension hX
  obtain ⟨F₂, β, hβ⟩ := (X.isMorphism_iff_exists_mulSlidingBlockCode Y φ).mp hφ.1
  let K : Subgroup G := Subgroup.closure (↑(F₁ ∪ F₂) : Set G)
  have hH₁K : Subgroup.closure (F₁ : Set G) ≤ K :=
    Subgroup.closure_mono (Finset.coe_subset.mpr Finset.subset_union_left)
  let Z : MulSubshift B K := freeExtensionOfLE Y₀ hH₁K
  have hXZ : X = freeExtension Z := hXY₀.trans (freeExtension_freeExtensionOfLE Y₀ hH₁K).symm
  have hF₂K : ∀ g ∈ F₂, g ∈ K := fun g hg ↦
    Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_right F₁ hg))
  obtain ⟨U, f, hUf⟩ := exists_subgroup_localRule_eq_mulSlidingBlockCode K F₂ hF₂K β
  let W : MulSubshift A K := Z.imageOfMorphism (fun z : Z ↦ mulSlidingBlockCode U f z.1)
    ((continuous_mulSlidingBlockCode_of_discrete U f).comp continuous_subtype_val)
    (isMulShiftEquivariant_mulSlidingBlockCode Z U f)
  have hYW : Y = freeExtension W := by
    apply SetLike.coe_injective
    rw [← range_mulSlidingBlockCode_freeExtension Z U continuous_of_discreteTopology, hUf, ← hXZ]
    ext y; simp only [SetLike.mem_coe, Set.mem_image]
    refine ⟨fun hy ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hβ ⟨x, hx⟩) ▸ (φ ⟨x, hx⟩).2⟩
    obtain ⟨x, hx⟩ := hφ.2 ⟨y, hy⟩
    exact ⟨x.1, x.2, (hβ x).symm.trans (congrArg Subtype.val hx)⟩
  exact hYW ▸ isOfFiniteType_freeExtension (isOfFiniteType_of_finite_group W)

/-- Over a locally finite group `G` and a finite discrete inhabited alphabet `A`, every sofic
subshift `Y : MulSubshift A G` is of finite type. -/
theorem isOfFiniteType_of_isSofic_of_isLocallyFinite {A G : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    [Group G] [TauCeti.Group.IsLocallyFinite G] {Y : MulSubshift A G} (hY : Y.IsSofic) :
    Y.IsOfFiniteType := by
  rcases hY with ⟨B, _, _, _, _, X, Φ, hXsft, hΦ⟩
  exact isOfFiniteType_of_isFactorMap_of_isLocallyFinite hXsft hΦ

/-- Over a locally finite group `G` and a finite discrete inhabited alphabet `A`, a subshift
`Y : MulSubshift A G` is sofic if and only if it is of finite type. -/
theorem isSofic_iff_isOfFiniteType_of_isLocallyFinite {A G : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    [Group G] [TauCeti.Group.IsLocallyFinite G] {Y : MulSubshift A G} :
    Y.IsSofic ↔ Y.IsOfFiniteType :=
  ⟨isOfFiniteType_of_isSofic_of_isLocallyFinite, MulSubshift.IsOfFiniteType.isSofic⟩

/-- Over a discrete alphabet `A`, the free extension `freeExtension Y` of any sofic subgroup
subshift `Y : MulSubshift A H` (`H ≤ G`) is sofic. -/
theorem isSofic_freeExtension {A G : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Group G] {H : Subgroup G} {Y : MulSubshift A H} (hY : Y.IsSofic) :
    (freeExtension Y).IsSofic := by
  rcases hY with ⟨B, _, _, _, _, X, Φ, hXsft, hΦ⟩
  by_cases hXbot : X = ⊥
  · subst hXbot
    have hYbot : Y = ⊥ := by
      rw [← MulSubshift.coe_eq_empty, Set.eq_empty_iff_forall_notMem]
      intro y hy; obtain ⟨x, _⟩ := hΦ.2 ⟨y, hy⟩; exact x.2
    rw [hYbot, freeExtension_bot]
    exact MulSubshift.isSofic_bot
  · have hXne : (X : Set (H → B)).Nonempty := MulSubshift.coe_nonempty.mpr hXbot
    have _ : Nonempty A := X.nonempty_codomain_of_nonempty hXne (Subtype.val ∘ Φ)
    obtain ⟨U, f, hf⟩ := (X.isMorphism_iff_exists_mulSlidingBlockCode Y Φ).mp hΦ.1
    have hYeq : Y = X.imageOfMorphism (fun x : X ↦ mulSlidingBlockCode U f x.1)
        ((continuous_mulSlidingBlockCode_of_discrete U f).comp continuous_subtype_val)
        (isMulShiftEquivariant_mulSlidingBlockCode X U f) := by
      apply SetLike.coe_injective; rw [MulSubshift.coe_imageOfMorphism]
      ext y; simp only [SetLike.mem_coe, Set.mem_range]
      refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ (hf x) ▸ (Φ x).2⟩
      obtain ⟨x, hx⟩ := hΦ.2 ⟨y, hy⟩
      exact ⟨x, (hf x).symm.trans (congrArg Subtype.val hx)⟩
    rw [hYeq, ← imageOfMorphism_mulSlidingBlockCode_freeExtension X U
      continuous_of_discreteTopology]
    exact (isOfFiniteType_freeExtension hXsft).isSofic.of_isFactorMap
      ((freeExtension X).isFactorMap_rangeFactorization _ _ _)

/-- For every non-locally-finite group `G`, there exists a nonempty sofic `Bool`-subshift on `G`
that is not of finite type. -/
theorem exists_isSofic_not_isOfFiniteType_of_not_isLocallyFinite {G : Type*} [Group G]
    (hG : ¬ TauCeti.Group.IsLocallyFinite G) :
    ∃ X : MulSubshift Bool G,
      (X : Set (G → Bool)).Nonempty ∧ X.IsSofic ∧ ¬ X.IsOfFiniteType := by
  rw [TauCeti.Group.isLocallyFinite_iff_forall_fg] at hG; push Not at hG
  obtain ⟨H, hFG, hInf⟩ := hG; obtain ⟨S_set, hS_gen, hS_fin⟩ := Group.fg_iff.mp hFG
  let S : Finset H := hS_fin.toFinset
  have hS_closure : Subgroup.closure (S : Set H) = ⊤ := by simpa [S] using hS_gen
  exact ⟨freeExtension (evenShift H S),
    freeExtension_nonempty_iff.mpr (evenShift_nonempty H S),
    isSofic_freeExtension (evenShift_isSofic S),
    fun hsft ↦ not_evenShift_isOfFiniteType hS_closure
      (freeExtension_isOfFiniteType_iff.mp hsft)⟩

end SoficOnLocallyFinite

/-! ### 4. Automorphism groups of SFTs on locally finite groups -/

section AutomorphismGroups

private def eqSubshiftEquiv {A G : Type*} [TopologicalSpace A] [Monoid G]
    {X₁ X₂ : MulSubshift A G} (h : X₁ = X₂) : MulSubshiftEquiv X₁ X₂ :=
  MulSubshiftEquiv.ofEquiv
    { toFun := fun x ↦ ⟨x.1, h ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, h.symm ▸ y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
    (continuous_subtype_val.subtype_mk _)
    (continuous_subtype_val.subtype_mk _)
    (fun _ _ ↦ Subtype.ext rfl)

private def conjAutHom {A G : Type*} [TopologicalSpace A] [Monoid G]
    {X₁ X₂ : MulSubshift A G} (c : MulSubshiftEquiv X₁ X₂) :
    MulSubshiftEquiv X₁ X₁ →* MulSubshiftEquiv X₂ X₂ where
  toFun ψ := c.symm.trans (ψ.trans c)
  map_one' := MulSubshiftEquiv.ext fun x ↦ c.apply_symm_apply x
  map_mul' _ _ := MulSubshiftEquiv.ext fun x ↦ by
    simp [MulSubshiftEquiv.mul_apply, c.symm_apply_apply]

private lemma exists_subgroup_aut_of_mulSlidingBlockCode
    {A G : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [Group G] (H : Subgroup G) [Finite H] (Y : MulSubshift A H)
    (U : Finset H) (f : (U → A) → A) {X : MulSubshift A G} (hXY : freeExtension Y = X)
    (φ : MulSubshiftEquiv X X)
    (hφ : ∀ x : X, (φ x : G → A) =
      mulSlidingBlockCode (U.map ⟨Subtype.val, Subtype.val_injective⟩)
        (liftSubgroupLocalRule U f) x.1) :
    ∃ ψ : MulSubshiftEquiv Y Y,
      conjAutHom (eqSubshiftEquiv hXY) (freeExtensionAutHom H Y ψ) = φ := by
  let Z : MulSubshift A H := Y.imageOfMorphism (fun y : Y ↦ mulSlidingBlockCode U f y.1)
    ((continuous_mulSlidingBlockCode_of_discrete U f).comp continuous_subtype_val)
    (isMulShiftEquivariant_mulSlidingBlockCode Y U f)
  have hZY : Z = Y := by
    apply freeExtension_injective (G := G)
    apply SetLike.coe_injective
    rw [← range_mulSlidingBlockCode_freeExtension Y U continuous_of_discreteTopology, hXY]
    ext x; simp only [SetLike.mem_coe, Set.mem_image]
    refine ⟨fun ⟨x₀, hx₀, hxx₀⟩ ↦ hxx₀ ▸ (hφ ⟨x₀, hx₀⟩) ▸ (φ ⟨x₀, hx₀⟩).2, fun hx ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := φ.isFactorMap.2 ⟨x, hx⟩
    exact ⟨x₀.1, x₀.2, (hφ x₀).symm.trans (congrArg Subtype.val hx₀)⟩
  let ψ_fn : Y → Y := fun y ↦
    ⟨mulSlidingBlockCode U f y.1, (SetLike.ext_iff.mp hZY _).mp ⟨y, rfl⟩⟩
  have hψ_surj : Surjective ψ_fn := fun y' ↦ by
    obtain ⟨y, hy⟩ := MulSubshift.mem_imageOfMorphism_iff.mp ((SetLike.ext_iff.mp hZY _).mpr y'.2)
    exact ⟨y, Subtype.ext hy⟩
  let e_ψ : Y ≃ Y := Equiv.ofBijective ψ_fn (Finite.surjective_iff_bijective.mp hψ_surj)
  let ψ : MulSubshiftEquiv Y Y :=
    MulSubshiftEquiv.ofEquiv e_ψ continuous_of_discreteTopology continuous_of_discreteTopology
      (fun h y ↦ Subtype.ext (mulSlidingBlockCode_mulShift U f h y.1))
  refine ⟨ψ, MulSubshiftEquiv.ext fun x ↦ Subtype.ext ?_⟩
  have h1 : (conjAutHom (eqSubshiftEquiv hXY) (freeExtensionAutHom H Y ψ) x : G → A) =
      (freeExtensionAutHom H Y ψ ((eqSubshiftEquiv hXY).symm x) : G → A) := rfl
  rw [h1, coe_freeExtensionAutHom_of_mulSlidingBlockCode H Y ψ U f (fun _ ↦ rfl), hφ x]
  rfl

/-- Over a locally finite group `G` and a finite discrete inhabited alphabet `A`, the automorphism
group `MulSubshiftEquiv X X` of every subshift of finite type `X : MulSubshift A G` is locally
finite. -/
theorem isLocallyFinite_aut_of_isLocallyFinite {A G : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] [Inhabited A] [Group G] [TauCeti.Group.IsLocallyFinite G]
    {X : MulSubshift A G} (hX : X.IsOfFiniteType) :
    TauCeti.Group.IsLocallyFinite (MulSubshiftEquiv X X) := by
  classical
  refine ⟨fun s hs ↦ ?_⟩
  let E : Finset (MulSubshiftEquiv X X) := hs.toFinset
  obtain ⟨F₀, Y₀, _, hXY₀⟩ := exists_finset_freeExtension hX
  choose U_φ f_φ hf_φ using fun φ : E ↦
    (X.isMorphism_iff_exists_mulSlidingBlockCode X φ.1).mp φ.1.isMorphism
  let H : Subgroup G := Subgroup.closure (↑(F₀ ∪ E.attach.biUnion U_φ) : Set G)
  have hH₀H : Subgroup.closure (F₀ : Set G) ≤ H :=
    Subgroup.closure_mono (Finset.coe_subset.mpr Finset.subset_union_left)
  let Y : MulSubshift A H := freeExtensionOfLE Y₀ hH₀H
  have hYX : freeExtension Y = X := (freeExtension_freeExtensionOfLE Y₀ hH₀H).trans hXY₀.symm
  let γ : MulSubshiftEquiv Y Y →* MulSubshiftEquiv X X :=
    (conjAutHom (eqSubshiftEquiv hYX)).comp (freeExtensionAutHom H Y)
  have hs_range : s ⊆ (γ.range : Set (MulSubshiftEquiv X X)) := fun φ hφs ↦ by
    let φ' : E := ⟨φ, hs.mem_toFinset.mpr hφs⟩
    have hUH : ∀ g ∈ U_φ φ', g ∈ H := fun g hg ↦ Subgroup.subset_closure <|
      Finset.mem_coe.mpr <| Finset.mem_union_right F₀ <|
        Finset.mem_biUnion.mpr ⟨φ', Finset.mem_attach _ φ', hg⟩
    obtain ⟨U, f, hUf⟩ := exists_subgroup_localRule_eq_mulSlidingBlockCode H (U_φ φ') hUH (f_φ φ')
    obtain ⟨ψ, hψ⟩ := exists_subgroup_aut_of_mulSlidingBlockCode H Y U f hYX φ
      (fun x ↦ (hf_φ φ' x).trans (congrFun hUf.symm x.1))
    exact ⟨ψ, hψ⟩
  have hle : Subgroup.closure s ≤ γ.range := fun g hg ↦
    Subgroup.closure_induction (fun _ hx ↦ hs_range hx) γ.range.one_mem
      (fun _ _ _ _ ↦ γ.range.mul_mem) (fun _ _ ↦ γ.range.inv_mem) hg
  have _ : Finite γ.range := Finite.of_surjective γ.rangeRestrict γ.rangeRestrict_surjective
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

/-- Any group `G` admitting an injective monoid homomorphism into a locally finite group `K` is
itself locally finite. -/
theorem isLocallyFinite_of_injective {G K : Type*} [Group G] [Group K]
    [TauCeti.Group.IsLocallyFinite K] (f : G →* K) (hf : Injective f) :
    TauCeti.Group.IsLocallyFinite G := by
  refine ⟨fun s hs ↦ ?_⟩
  have _ : Finite (Subgroup.closure (f '' s)) :=
    TauCeti.Group.IsLocallyFinite.finite_closure (f '' s) (hs.image f)
  have hsub : ∀ x : Subgroup.closure s, f x.1 ∈ Subgroup.closure (f '' s) := fun x ↦
    Subgroup.closure_induction (p := fun g _ ↦ f g ∈ Subgroup.closure (f '' s))
      (fun g hg ↦ Subgroup.subset_closure ⟨g, hg, rfl⟩)
      (by rw [map_one]; exact Subgroup.one_mem _)
      (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact Subgroup.mul_mem _ ha hb)
      (fun _ _ ha ↦ by rw [map_inv]; exact Subgroup.inv_mem _ ha) x.2
  exact Finite.of_injective
    (fun x : Subgroup.closure s ↦ (⟨f x.1, hsub x⟩ : Subgroup.closure (f '' s)))
    fun x₁ x₂ h ↦ Subtype.ext (hf (congrArg Subtype.val h))

/-- Over any nontrivial topological alphabet `A`, if the automorphism group of the full shift
`(⊤ : MulSubshift A G)` is locally finite, then `G` is locally finite. -/
theorem isLocallyFinite_of_isLocallyFinite_aut_top {A G : Type*} [TopologicalSpace A]
    [Nontrivial A] [Group G]
    (h : TauCeti.Group.IsLocallyFinite
      (MulSubshiftEquiv (⊤ : MulSubshift A G) (⊤ : MulSubshift A G))) :
    TauCeti.Group.IsLocallyFinite G :=
  @isLocallyFinite_of_injective G _ _ _ h (rightMulAut A) rightMulAut_injective

/-- If every `Bool`-subshift of finite type on `G` has a locally finite automorphism group, then
`G` is locally finite. -/
theorem isLocallyFinite_of_forall_isOfFiniteType_isLocallyFinite_aut {G : Type*} [Group G]
    (h : ∀ X : MulSubshift Bool G, X.IsOfFiniteType →
      TauCeti.Group.IsLocallyFinite (MulSubshiftEquiv X X)) :
    TauCeti.Group.IsLocallyFinite G :=
  isLocallyFinite_of_isLocallyFinite_aut_top
    (h (⊤ : MulSubshift Bool G) MulSubshift.isOfFiniteType_top)

end AutomorphismGroups

/-! ### 5. Universe-polymorphic 6-way dynamical characterization of locally finite groups -/

section MainTheorem

/-- Universe-polymorphic `6`-way dynamical characterization of local finiteness for an arbitrary
group `G : Type u` across any alphabet universe `v`: the following are equivalent:
1. `G` is locally finite (`TauCeti.Group.IsLocallyFinite G`);
2. every `G`-SFT over a finite discrete inhabited alphabet `A : Type v` is the free extension of an
   SFT on a finite subgroup of `G`;
3. every `G`-SFT over a finite discrete inhabited alphabet `A : Type v` is strongly irreducible;
4. every strongly irreducible `G`-subshift over a finite discrete inhabited alphabet `A : Type v`
   is an SFT;
5. every sofic `G`-subshift over a finite discrete inhabited alphabet `A : Type v` is an SFT;
6. for every `G`-SFT `X` over a finite discrete inhabited alphabet `A : Type v`,
   `MulSubshiftEquiv X X` is locally finite. -/
theorem isLocallyFinite_tfae_subshift.{u, v} (G : Type u) [Group G] :
    List.TFAE
      [TauCeti.Group.IsLocallyFinite G,
       ∀ (A : Type v) [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
         (X : MulSubshift A G), X.IsOfFiniteType →
           ∃ (H : Subgroup G) (_ : Finite H) (Y : MulSubshift A H),
             Y.IsOfFiniteType ∧ X = freeExtension Y,
       ∀ (A : Type v) [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
         (X : MulSubshift A G), X.IsOfFiniteType → X.IsStronglyIrreducible,
       ∀ (A : Type v) [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
         (X : MulSubshift A G), X.IsStronglyIrreducible → X.IsOfFiniteType,
       ∀ (A : Type v) [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
         (X : MulSubshift A G), X.IsSofic → X.IsOfFiniteType,
       ∀ (A : Type v) [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
         (X : MulSubshift A G), X.IsOfFiniteType →
           TauCeti.Group.IsLocallyFinite (MulSubshiftEquiv X X)] := by
  tfae_have 1 → 2 := fun _ _ _ _ _ _ _ hX ↦ exists_finite_subgroup_freeExtension hX
  tfae_have 2 → 3 := fun h2 A _ _ _ _ X hX ↦ by
    obtain ⟨H, _, Y, _, hXY⟩ := h2 A X hX
    exact isStronglyIrreducible_of_finite_subgroup_freeExtension hXY
  tfae_have 3 → 1 := fun h3 ↦ by
    by_contra hG
    obtain ⟨X, _, hXsft, hXnsi⟩ :=
      exists_isOfFiniteType_not_isStronglyIrreducible_of_not_isLocallyFinite hG
    let e : Bool ≃ ULift.{v} Bool := Equiv.ulift.symm
    exact hXnsi ((mapAlphabetEquiv_isStronglyIrreducible_iff e).mp
      (h3 (ULift.{v} Bool) (mapAlphabetEquiv e X)
        ((mapAlphabetEquiv_isOfFiniteType_iff e).mpr hXsft)))
  tfae_have 1 → 4 := fun _ _ _ _ _ _ _ hX ↦
    isOfFiniteType_of_isStronglyIrreducible_of_isLocallyFinite hX
  tfae_have 4 → 1 := fun h4 ↦ by
    by_contra hG
    obtain ⟨X, _, hXsi, hXnsft⟩ :=
      exists_isStronglyIrreducible_not_isOfFiniteType_of_not_isLocallyFinite hG
    let e : Unit ⊕ Bool ≃ ULift.{v} (Unit ⊕ Bool) := Equiv.ulift.symm
    exact hXnsft ((mapAlphabetEquiv_isOfFiniteType_iff e).mp
      (h4 (ULift.{v} (Unit ⊕ Bool)) (mapAlphabetEquiv e X)
        ((mapAlphabetEquiv_isStronglyIrreducible_iff e).mpr hXsi)))
  tfae_have 1 → 5 := fun _ _ _ _ _ _ _ hX ↦ isOfFiniteType_of_isSofic_of_isLocallyFinite hX
  tfae_have 5 → 1 := fun h5 ↦ by
    by_contra hG
    obtain ⟨X, _, hXsof, hXnsft⟩ :=
      exists_isSofic_not_isOfFiniteType_of_not_isLocallyFinite hG
    let e : Bool ≃ ULift.{v} Bool := Equiv.ulift.symm
    exact hXnsft ((mapAlphabetEquiv_isOfFiniteType_iff e).mp
      (h5 (ULift.{v} Bool) (mapAlphabetEquiv e X)
        ((mapAlphabetEquiv_isSofic_iff e).mpr hXsof)))
  tfae_have 1 → 6 := fun _ _ _ _ _ _ _ hX ↦ isLocallyFinite_aut_of_isLocallyFinite hX
  tfae_have 6 → 1 := fun h6 ↦
    isLocallyFinite_of_isLocallyFinite_aut_top
      (h6 (ULift.{v} Bool) ⊤ MulSubshift.isOfFiniteType_top)
  tfae_finish

end MainTheorem

/-! ### 6. Concrete witnesses on `Multiplicative (ℕ →₀ ZMod 2)` and `Multiplicative ℤ` -/

section Witnesses

/-- The countable direct sum `Multiplicative (ℕ →₀ ZMod 2)` ($\bigoplus_{n \in \mathbb{N}}
\mathbb{Z}/2\mathbb{Z}$) is locally finite. -/
theorem isLocallyFinite_multiplicative_finsupp_zmod2 :
    TauCeti.Group.IsLocallyFinite (Multiplicative (ℕ →₀ ZMod 2)) := by
  rw [TauCeti.Group.isLocallyFinite_multiplicative_iff]
  intro v
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, Nat.zero_lt_two, ?_⟩
  ext n; simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply]
  exact (by decide : ∀ a : ZMod 2, 2 • a = 0) (v n)

/-- `Multiplicative (ℕ →₀ ZMod 2)` is infinite. -/
theorem infinite_multiplicative_finsupp_zmod2 :
    Infinite (Multiplicative (ℕ →₀ ZMod 2)) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ Multiplicative.ofAdd (Finsupp.single n (1 : ZMod 2))) fun m n h ↦ ?_
  have hm := Finsupp.ext_iff.mp (Multiplicative.ofAdd.injective h) m
  by_contra hne; simp [hne] at hm

/-- Positive intended-domain witness on `G₀ = Multiplicative (ℕ →₀ ZMod 2)`: `G₀` is infinite and
locally finite, every SFT, sofic shift, and strongly irreducible shift over any finite discrete
inhabited alphabet `A : Type v` on `G₀` satisfies all rigidity properties of
`isLocallyFinite_tfae_subshift`, and the free extension of `twoPointSubshift` from the order-`2`
coordinate subgroup `⟨e₀⟩ ≤ G₀` furnishes a proper nonempty SFT (`⊥ < X < ⊤`) on `G₀` that is
strongly irreducible with locally finite automorphism group. -/
theorem witness_locallyFinite_finsupp_zmod2.{v} :
    let G₀ := Multiplicative (ℕ →₀ ZMod 2)
    Nontrivial G₀ ∧ Infinite G₀ ∧ TauCeti.Group.IsLocallyFinite G₀ ∧
      (∀ (A : Type v) [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
        (X : MulSubshift A G₀),
        (X.IsOfFiniteType ↔ X.IsStronglyIrreducible) ∧
        (X.IsSofic ↔ X.IsOfFiniteType) ∧
        (X.IsOfFiniteType → TauCeti.Group.IsLocallyFinite (MulSubshiftEquiv X X))) ∧
      ∃ X : MulSubshift Bool G₀,
        ⊥ < X ∧ X < ⊤ ∧ X.IsOfFiniteType ∧ X.IsStronglyIrreducible ∧
          TauCeti.Group.IsLocallyFinite (MulSubshiftEquiv X X) := by
  let G₀ := Multiplicative (ℕ →₀ ZMod 2)
  have hInf : Infinite G₀ := infinite_multiplicative_finsupp_zmod2
  have hLF : TauCeti.Group.IsLocallyFinite G₀ := isLocallyFinite_multiplicative_finsupp_zmod2
  let e₀ : G₀ := Multiplicative.ofAdd (Finsupp.single 0 (1 : ZMod 2))
  have he₀_ne : e₀ ≠ 1 := fun h ↦ by
    have h0 := Finsupp.ext_iff.mp (Multiplicative.ofAdd.injective h) 0; simp at h0
  let H₀ : Subgroup G₀ := Subgroup.closure ({e₀} : Set G₀)
  have _ : Finite H₀ := hLF.finite_closure _ (Set.finite_singleton e₀)
  have _ : Nontrivial H₀ := ⟨⟨1, Subgroup.one_mem _⟩, ⟨e₀, Subgroup.subset_closure rfl⟩,
    fun h ↦ he₀_ne (congrArg Subtype.val h).symm⟩
  let X₀ : MulSubshift Bool G₀ := freeExtension (twoPointSubshift H₀)
  have hbot : ⊥ < X₀ := bot_lt_iff_ne_bot.mpr <|
    MulSubshift.coe_nonempty.mp (freeExtension_nonempty_iff.mpr (twoPointSubshift_nonempty H₀))
  have htop : X₀ < ⊤ := by
    rw [← freeExtension_top (A := Bool) (H := H₀)]
    exact lt_of_le_of_ne (freeExtension_mono le_top) fun hEq ↦
      (ne_of_lt (twoPointSubshift_lt_top (H := H₀))) (freeExtension_injective hEq)
  have hsft : X₀.IsOfFiniteType :=
    isOfFiniteType_freeExtension (isOfFiniteType_of_finite_group (twoPointSubshift H₀))
  refine ⟨inferInstance, hInf, hLF, fun _ _ _ _ _ _ ↦
    ⟨isOfFiniteType_iff_isStronglyIrreducible_of_isLocallyFinite,
      isSofic_iff_isOfFiniteType_of_isLocallyFinite,
      isLocallyFinite_aut_of_isLocallyFinite⟩,
    X₀, hbot, htop, hsft, isStronglyIrreducible_of_isOfFiniteType_of_isLocallyFinite hsft,
    isLocallyFinite_aut_of_isLocallyFinite hsft⟩

/-- Negative intended-domain witness on `G₁ = Multiplicative ℤ`: `G₁` fails
`TauCeti.Group.IsLocallyFinite`, and simultaneously violates all five dynamical characterizations
in `isLocallyFinite_tfae_subshift` across any alphabet universe `v` via nonempty counterexample
subshifts. -/
theorem witness_not_locallyFinite_multiplicative_int.{v} :
    let G₁ := Multiplicative ℤ
    Nontrivial G₁ ∧ ¬ TauCeti.Group.IsLocallyFinite G₁ ∧
      (¬ ∀ X : MulSubshift Bool G₁, X.IsOfFiniteType →
        ∃ (H : Subgroup G₁) (_ : Finite H) (Y : MulSubshift Bool H),
          Y.IsOfFiniteType ∧ X = freeExtension Y) ∧
      (∃ X : MulSubshift Bool G₁,
        (X : Set (G₁ → Bool)).Nonempty ∧ X.IsOfFiniteType ∧ ¬ X.IsStronglyIrreducible) ∧
      (∃ (A : Type v) (_ : TopologicalSpace A) (_ : DiscreteTopology A) (_ : Finite A)
        (_ : Inhabited A) (X : MulSubshift A G₁),
        (X : Set (G₁ → A)).Nonempty ∧ X.IsStronglyIrreducible ∧ ¬ X.IsOfFiniteType) ∧
      (∃ X : MulSubshift Bool G₁,
        (X : Set (G₁ → Bool)).Nonempty ∧ X.IsSofic ∧ ¬ X.IsOfFiniteType) ∧
      ¬ TauCeti.Group.IsLocallyFinite
          (MulSubshiftEquiv (⊤ : MulSubshift Bool G₁) (⊤ : MulSubshift Bool G₁)) := by
  let G₁ := Multiplicative ℤ
  have hnotLF : ¬ TauCeti.Group.IsLocallyFinite G₁ := not_isLocallyFinite_multiplicative_int
  obtain ⟨X_sft, hne_sft, hsft, hnsi⟩ :=
    exists_isOfFiniteType_not_isStronglyIrreducible_of_not_isLocallyFinite hnotLF
  obtain ⟨X_si, hne_si, hsi, hnsft⟩ :=
    exists_isStronglyIrreducible_not_isOfFiniteType_of_not_isLocallyFinite hnotLF
  let e : Unit ⊕ Bool ≃ ULift.{v} (Unit ⊕ Bool) := Equiv.ulift.symm
  refine ⟨inferInstance, hnotLF, fun hfe ↦ ?_,
    ⟨X_sft, hne_sft, hsft, hnsi⟩,
    ⟨ULift.{v} (Unit ⊕ Bool), inferInstance, inferInstance, inferInstance, inferInstance,
      mapAlphabetEquiv e X_si, (mapAlphabetEquiv_nonempty_iff e).mpr hne_si,
      (mapAlphabetEquiv_isStronglyIrreducible_iff e).mpr hsi,
      fun hsft' ↦ hnsft ((mapAlphabetEquiv_isOfFiniteType_iff e).mp hsft')⟩,
    exists_isSofic_not_isOfFiniteType_of_not_isLocallyFinite hnotLF,
    fun haut ↦ hnotLF (isLocallyFinite_of_isLocallyFinite_aut_top haut)⟩
  obtain ⟨H, _, Y, _, hXY⟩ := hfe X_sft hsft
  exact hnsi (isStronglyIrreducible_of_finite_subgroup_freeExtension hXY)

end Witnesses

end Papers.arxiv_2304_07582
