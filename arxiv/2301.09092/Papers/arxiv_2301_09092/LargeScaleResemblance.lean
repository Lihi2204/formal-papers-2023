module
/- Copyright (c) 2026 Google DeepMind.
   Released under Apache 2.0 license (see LICENSE).
   Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahab Kalantari, "A concept for
   resemblance in large scale geometry", arXiv:2301.09092v1, https://arxiv.org/abs/2301.09092.
   Source paper dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2301_09092.Preliminaries
public import Papers.arxiv_2301_09092.AsymptoticResemblance

/-!
# Large Scale Resemblance Structures, Examples, and Morphisms

This module formalizes Section 3 of Shahab Kalantari, *"A concept for
resemblance in large scale geometry"* (`arXiv:2301.09092v1`), under standard Lean axioms.

## Main declarations

- `IsLargeScaleResemblance`, `LargeScaleResemblance`, `LargeScaleResemblance.instSetLike`,
  `LargeScaleResemblance.instCompleteLattice`: unbundled and bundled large scale resemblance
  (LS.R) structures with complete-lattice ordering by inclusion.
- `finThreeCounterLSR`, `empty_notMem_literal_finThreeCounterSet`: three-point LS.R example on
  `Fin 3`.
- `coarseLSR`, `metricLSR`, `metricLSR_eq_coarseLSR`, `tildeCoarseLSR`, `asrLSR`, `tildeAsrLSR`:
  canonical LS.R structures induced by metric, coarse, and asymptotic resemblance structures,
  together with `interUnionFamily` and `IsASRUniformlyBounded.interUnionFamily`.
- `tildeCoarseLSR_eq_coarseLSR_iff_isBounded_univ`, `mem_coarseLSR_of_isSmall_univ_iff`,
  `not_mem_coarseLSR_pair_singleton_empty`, `coarseLSR_Icc_ne_top`: inclusion chains, bounded-space
  characterization, and the repaired empty-set condition on `coarseLSR`.
- `IsLSRBounded`, `IsLSRConnected`, `IsLSRBounded.union`,
  `not_isLSRBounded_of_mem_of_not_isLSRBounded`: boundedness and connectedness in LS.R spaces.
- `imageFamily`, `IsLSRMap`, `IsLSRInverse`, `IsLSREquiv`, `AreLSREquivalent`,
  `isLSRMap_metricLSR_iff_isCoarseMap`, `isLSREquiv_metricLSR_iff_isCoarseEquiv`,
  `isLSRMap_coarseLSR_of_isBornologous_of_preimage_isSmall`,
  `isLSRMap_tildeCoarseLSR_of_isBornologous_of_preimage_isSmall`,
  `isLSRMap_coarseLSR_of_isCoarseMap`, `isLSRMap_tildeCoarseLSR_of_isCoarseMap`,
  `isLSRMap_asrLSR_iff_isASRMap`, `isLSREquiv_asrLSR_iff_isAsymptoticEquiv`: morphisms,
  equivalences, and functors from metric, coarse, and AS.R spaces.

## Source correspondence

- `main.tex`, Section 3 (§3, lines 144–260):
  - Definition 3.1 (146–153): `IsLargeScaleResemblance`, `LargeScaleResemblance`.
  - Example 3.2 (154–158): `finThreeCounterLSR`, `empty_notMem_literal_finThreeCounterSet`.
  - Metric, coarse (Example 3.4), tilde-coarse, and AS.R LS.R structures (159–178): `metricLSR`,
    `coarseLSR`, `metricLSR_eq_coarseLSR`, `tildeCoarseLSR`, `asrLSR`.
  - First corollary (180–187): `coarseLSR_le_tildeCoarseLSR`,
    `tildeCoarseLSR_eq_coarseLSR_iff_isBounded_univ`, `mem_coarseLSR_of_isSmall_univ_iff`,
    `not_mem_coarseLSR_pair_singleton_empty`, `coarseLSR_Icc_ne_top`, `tildeCoarseLSR_eq_asrLSR`.
  - Lemma 3.8 (188–195), Example 3.9 (196–200), and Corollary 3.10
    (201–209): `interUnionFamily`, `IsASRUniformlyBounded.interUnionFamily`, `tildeAsrLSR`,
    `tildeAsrLSR_le_asrLSR`, `tildeAsrLSR_asrOfMetric_eq_metricLSR`,
    `coarseLSR_le_tildeAsrLSR_asrOfCoarse`, `tildeAsrLSR_asrOfCoarse_le_tildeCoarseLSR`.
  - Boundedness, connectedness, Lemma 3.12, and Lemma 3.13 (210–224): `IsLSRBounded`,
    `IsLSRConnected`, `IsLSRBounded.union`, `not_isLSRBounded_of_mem_of_not_isLSRBounded`.
  - LS.R mappings, equivalences, Lemma 3.15, and propositions (225–260): `imageFamily`,
    `IsLSRMap`, `IsLSRInverse`, `IsLSREquiv`, `AreLSREquivalent`,
    `IsLSRInverse.mem_of_imageFamily_comp_right`, `IsLSRInverse.mem_of_imageFamily_comp_left`,
    `IsLSRInverse.imageFamily_comp_union_mem_right`,
    `IsLSRInverse.imageFamily_comp_union_mem_left`, `isLSRMap_metricLSR_iff_isCoarseMap`,
    `isLSREquiv_metricLSR_iff_isCoarseEquiv`,
    `isLSRMap_coarseLSR_of_isBornologous_of_preimage_isSmall`,
    `isLSRMap_tildeCoarseLSR_of_isBornologous_of_preimage_isSmall`,
    `isLSRMap_coarseLSR_of_isCoarseMap`, `isLSRMap_tildeCoarseLSR_of_isCoarseMap`,
    `isLSRMap_asrLSR_iff_isASRMap`, `isLSREquiv_asrLSR_iff_isAsymptoticEquiv`.
-/

public section

open Set Function
open scoped SetRel ENNReal

universe u

namespace Papers.arxiv_2301_09092

/-! ### 1. Large scale resemblance structures and the `Fin 3` example -/

section StructureAndLattice

/-- Predicate asserting that $\mathfrak{C} \subseteq \mathcal{P}(\mathcal{P}(X))$ is a **large
scale resemblance** (LS.R) on $X$: $\mathfrak{C}$ contains all singletons $\{A\}$, is downward
closed under subfamily inclusion, is closed under unions of intersecting members, and is closed
under `familyJoin`. -/
structure IsLargeScaleResemblance {X : Type*} (ℭ : Set (Set (Set X))) : Prop where
  /-- Every singleton family $\{A\}$ belongs to $\mathfrak{C}$. -/
  singleton_mem : ∀ A : Set X, {A} ∈ ℭ
  /-- Downward closure under subfamily inclusion: $\mathcal{A} \in \mathfrak{C}$ and
  $\mathcal{B} \subseteq \mathcal{A}$ imply $\mathcal{B} \in \mathfrak{C}$. -/
  subset_mem : ∀ ⦃𝒜 ℬ : Set (Set X)⦄, 𝒜 ∈ ℭ → ℬ ⊆ 𝒜 → ℬ ∈ ℭ
  /-- Intersecting union closure: $\mathcal{A}, \mathcal{B} \in \mathfrak{C}$ with
  $(\mathcal{A} \cap \mathcal{B}).\mathrm{Nonempty}$ imply $\mathcal{A} \cup \mathcal{B} \in
  \mathfrak{C}$. -/
  union_mem_of_inter_nonempty :
    ∀ ⦃𝒜 ℬ : Set (Set X)⦄, 𝒜 ∈ ℭ → ℬ ∈ ℭ → (𝒜 ∩ ℬ).Nonempty → 𝒜 ∪ ℬ ∈ ℭ
  /-- Join closure: $\mathcal{A}, \mathcal{B} \in \mathfrak{C}$ imply
  `familyJoin 𝒜 ℬ ∈ ℭ`. -/
  familyJoin_mem : ∀ ⦃𝒜 ℬ : Set (Set X)⦄, 𝒜 ∈ ℭ → ℬ ∈ ℭ → familyJoin 𝒜 ℬ ∈ ℭ

theorem isLargeScaleResemblance_def {X : Type*} (ℭ : Set (Set (Set X))) :
    IsLargeScaleResemblance ℭ ↔
      (∀ A : Set X, {A} ∈ ℭ) ∧
        (∀ ⦃𝒜 ℬ : Set (Set X)⦄, 𝒜 ∈ ℭ → ℬ ⊆ 𝒜 → ℬ ∈ ℭ) ∧
        (∀ ⦃𝒜 ℬ : Set (Set X)⦄, 𝒜 ∈ ℭ → ℬ ∈ ℭ → (𝒜 ∩ ℬ).Nonempty → 𝒜 ∪ ℬ ∈ ℭ) ∧
        (∀ ⦃𝒜 ℬ : Set (Set X)⦄, 𝒜 ∈ ℭ → ℬ ∈ ℭ → familyJoin 𝒜 ℬ ∈ ℭ) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩
@[grind =] theorem isLargeScaleResemblance_iff {X : Type*} {ℭ : Set (Set (Set X))} :
    IsLargeScaleResemblance ℭ ↔
      (∀ A : Set X, {A} ∈ ℭ) ∧
        (∀ ⦃𝒜 ℬ : Set (Set X)⦄, 𝒜 ∈ ℭ → ℬ ⊆ 𝒜 → ℬ ∈ ℭ) ∧
        (∀ ⦃𝒜 ℬ : Set (Set X)⦄, 𝒜 ∈ ℭ → ℬ ∈ ℭ → (𝒜 ∩ ℬ).Nonempty → 𝒜 ∪ ℬ ∈ ℭ) ∧
        (∀ ⦃𝒜 ℬ : Set (Set X)⦄, 𝒜 ∈ ℭ → ℬ ∈ ℭ → familyJoin 𝒜 ℬ ∈ ℭ) :=
  isLargeScaleResemblance_def ℭ

/-- The empty family $\emptyset$ belongs to every large scale resemblance. -/
theorem IsLargeScaleResemblance.empty_mem {X : Type*} {ℭ : Set (Set (Set X))}
    (hℭ : IsLargeScaleResemblance ℭ) : (∅ : Set (Set X)) ∈ ℭ :=
  hℭ.subset_mem (hℭ.singleton_mem ∅) (empty_subset _)

/-- Transitivity of pair membership in a large scale resemblance: $\{A, B\} \in \mathfrak{C}$
and $\{B, C\} \in \mathfrak{C}$ imply $\{A, C\} \in \mathfrak{C}$. -/
theorem IsLargeScaleResemblance.pair_mem_trans {X : Type*} {ℭ : Set (Set (Set X))}
    (hℭ : IsLargeScaleResemblance ℭ) {A B C : Set X} (h₁ : ({A, B} : Set (Set X)) ∈ ℭ)
    (h₂ : ({B, C} : Set (Set X)) ∈ ℭ) : ({A, C} : Set (Set X)) ∈ ℭ := by
  have hunion : ({A, B} ∪ {B, C} : Set (Set X)) ∈ ℭ :=
    hℭ.union_mem_of_inter_nonempty h₁ h₂
      ⟨B, mem_insert_of_mem A (mem_singleton B), mem_insert B {C}⟩
  refine hℭ.subset_mem hunion fun S hS ↦ ?_
  rcases mem_insert_iff.mp hS with rfl | hSC
  · exact Or.inl (mem_insert S {B})
  · exact Or.inr (mem_insert_of_mem B (mem_singleton_iff.mp hSC ▸ mem_singleton C))

/-- Bundled **large scale resemblance structure** (LS.R) on a type $X$, consisting of a family
`carrier : Set (Set (Set X))` satisfying `IsLargeScaleResemblance`. -/
@[ext]
structure LargeScaleResemblance (X : Type u) where
  /-- Underlying collection of subset families belonging to the LS.R structure. -/
  carrier : Set (Set (Set X))
  /-- Proof that `carrier` satisfies `IsLargeScaleResemblance`. -/
  isLargeScaleResemblance : IsLargeScaleResemblance carrier

namespace LargeScaleResemblance
variable {X : Type*}

/-- `SetLike` instance viewing `ℭ : LargeScaleResemblance X` as a set of subset families. -/
instance instSetLike : SetLike (LargeScaleResemblance X) (Set (Set X)) where
  coe ℭ := ℭ.carrier
  coe_injective ℭ₁ ℭ₂ h := by cases ℭ₁; cases ℭ₂; congr

@[simp] theorem mem_carrier {ℭ : LargeScaleResemblance X} {𝒜 : Set (Set X)} :
    𝒜 ∈ ℭ.carrier ↔ 𝒜 ∈ ℭ := Iff.rfl

/-- Construct a bundled `LargeScaleResemblance X` from a carrier satisfying
`IsLargeScaleResemblance`. -/
@[expose] def ofIsLargeScaleResemblance (ℭ : Set (Set (Set X))) (hℭ : IsLargeScaleResemblance ℭ) :
    LargeScaleResemblance X := ⟨ℭ, hℭ⟩
theorem ofIsLargeScaleResemblance_def (ℭ : Set (Set (Set X))) (hℭ : IsLargeScaleResemblance ℭ) :
    ofIsLargeScaleResemblance ℭ hℭ = ⟨ℭ, hℭ⟩ := rfl
@[simp, grind =] theorem mem_ofIsLargeScaleResemblance_iff {ℭ : Set (Set (Set X))}
    {hℭ : IsLargeScaleResemblance ℭ} {𝒜 : Set (Set X)} :
    𝒜 ∈ ofIsLargeScaleResemblance ℭ hℭ ↔ 𝒜 ∈ ℭ := Iff.rfl
@[simp] theorem coe_ofIsLargeScaleResemblance (ℭ : Set (Set (Set X)))
    (hℭ : IsLargeScaleResemblance ℭ) :
    ((ofIsLargeScaleResemblance ℭ hℭ : LargeScaleResemblance X) : Set (Set (Set X))) = ℭ := rfl

/-- Every singleton family $\{A\}$ belongs to `ℭ`. -/
theorem singleton_mem (ℭ : LargeScaleResemblance X) (A : Set X) : {A} ∈ ℭ :=
  ℭ.isLargeScaleResemblance.singleton_mem A
/-- Downward closure of `ℭ` under subfamily inclusion. -/
theorem subset_mem (ℭ : LargeScaleResemblance X) {𝒜 ℬ : Set (Set X)} (h𝒜 : 𝒜 ∈ ℭ)
    (hsub : ℬ ⊆ 𝒜) : ℬ ∈ ℭ := ℭ.isLargeScaleResemblance.subset_mem h𝒜 hsub
/-- Closure of `ℭ` under unions of intersecting members. -/
theorem union_mem_of_inter_nonempty (ℭ : LargeScaleResemblance X) {𝒜 ℬ : Set (Set X)}
    (h𝒜 : 𝒜 ∈ ℭ) (hℬ : ℬ ∈ ℭ) (hne : (𝒜 ∩ ℬ).Nonempty) : 𝒜 ∪ ℬ ∈ ℭ :=
  ℭ.isLargeScaleResemblance.union_mem_of_inter_nonempty h𝒜 hℬ hne
/-- Closure of `ℭ` under pairwise-union join `familyJoin`. -/
theorem familyJoin_mem (ℭ : LargeScaleResemblance X) {𝒜 ℬ : Set (Set X)} (h𝒜 : 𝒜 ∈ ℭ)
    (hℬ : ℬ ∈ ℭ) : familyJoin 𝒜 ℬ ∈ ℭ :=
  ℭ.isLargeScaleResemblance.familyJoin_mem h𝒜 hℬ
/-- The empty family $\emptyset$ belongs to every LS.R structure. -/
@[simp, grind .] theorem empty_mem (ℭ : LargeScaleResemblance X) : (∅ : Set (Set X)) ∈ ℭ :=
  ℭ.isLargeScaleResemblance.empty_mem
/-- Pairwise transitivity in an LS.R structure: `{A, B} ∈ ℭ` and `{B, C} ∈ ℭ` imply
`{A, C} ∈ ℭ`. -/
theorem pair_mem_trans (ℭ : LargeScaleResemblance X) {A B C : Set X}
    (h₁ : ({A, B} : Set (Set X)) ∈ ℭ) (h₂ : ({B, C} : Set (Set X)) ∈ ℭ) :
    ({A, C} : Set (Set X)) ∈ ℭ := ℭ.isLargeScaleResemblance.pair_mem_trans h₁ h₂

/-- Complete lattice instance on `LargeScaleResemblance X` ordered by inclusion of carriers, with
`⊥ = {𝒜 | 𝒜.Subsingleton}` and `⊤ = Set.univ`. -/
instance instCompleteLattice : CompleteLattice (LargeScaleResemblance X) :=
  let sInfAux (S : Set (LargeScaleResemblance X)) : LargeScaleResemblance X :=
    ⟨{𝒜 : Set (Set X) | ∀ ℭ ∈ S, 𝒜 ∈ ℭ},
      { singleton_mem := fun A ℭ _ ↦ ℭ.singleton_mem A
        subset_mem := fun _ _ h𝒜 hsub ℭ hℭ ↦ ℭ.subset_mem (h𝒜 ℭ hℭ) hsub
        union_mem_of_inter_nonempty := fun _ _ h𝒜 hℬ hne ℭ hℭ ↦
          ℭ.union_mem_of_inter_nonempty (h𝒜 ℭ hℭ) (hℬ ℭ hℭ) hne
        familyJoin_mem := fun _ _ h𝒜 hℬ ℭ hℭ ↦ ℭ.familyJoin_mem (h𝒜 ℭ hℭ) (hℬ ℭ hℭ) }⟩
  { le ℭ₁ ℭ₂ := ∀ ⦃𝒜 : Set (Set X)⦄, 𝒜 ∈ ℭ₁ → 𝒜 ∈ ℭ₂
    le_refl _ _ h := h
    le_trans _ _ _ h₁₂ h₂₃ _ h := h₂₃ (h₁₂ h)
    le_antisymm _ _ h₁₂ h₂₁ := SetLike.ext fun _ ↦ ⟨fun h ↦ h₁₂ h, fun h ↦ h₂₁ h⟩
    inf ℭ₁ ℭ₂ :=
      ⟨{𝒜 : Set (Set X) | 𝒜 ∈ ℭ₁ ∧ 𝒜 ∈ ℭ₂},
        { singleton_mem := fun A ↦ ⟨ℭ₁.singleton_mem A, ℭ₂.singleton_mem A⟩
          subset_mem := fun _ _ h hsub ↦ ⟨ℭ₁.subset_mem h.1 hsub, ℭ₂.subset_mem h.2 hsub⟩
          union_mem_of_inter_nonempty := fun _ _ h₁ h₂ hne ↦
            ⟨ℭ₁.union_mem_of_inter_nonempty h₁.1 h₂.1 hne,
              ℭ₂.union_mem_of_inter_nonempty h₁.2 h₂.2 hne⟩
          familyJoin_mem := fun _ _ h₁ h₂ ↦
            ⟨ℭ₁.familyJoin_mem h₁.1 h₂.1, ℭ₂.familyJoin_mem h₁.2 h₂.2⟩ }⟩
    inf_le_left _ _ _ h := h.1
    inf_le_right _ _ _ h := h.2
    le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
    sInf := sInfAux
    isGLB_sInf _ := ⟨fun ℭ hℭ _ h ↦ h ℭ hℭ, fun _ hc _ h ℭ hℭS ↦ hc hℭS h⟩
    sup ℭ₁ ℭ₂ :=
      sInfAux {ℭ : LargeScaleResemblance X |
        (∀ ⦃𝒜⦄, 𝒜 ∈ ℭ₁ → 𝒜 ∈ ℭ) ∧ (∀ ⦃𝒜⦄, 𝒜 ∈ ℭ₂ → 𝒜 ∈ ℭ)}
    le_sup_left _ _ _ h _ hℭ := hℭ.1 h
    le_sup_right _ _ _ h _ hℭ := hℭ.2 h
    sup_le _ _ _ h₁ h₂ _ h := h _ ⟨h₁, h₂⟩
    sSup S := sInfAux {ℭ : LargeScaleResemblance X | ∀ ℭ' ∈ S, ∀ ⦃𝒜⦄, 𝒜 ∈ ℭ' → 𝒜 ∈ ℭ}
    isLUB_sSup _ := ⟨fun ℭ' hℭ' _ h ℭ hℭ ↦ hℭ ℭ' hℭ' h, fun ℭ hc _ h ↦ h ℭ fun _ hℭ' ↦ hc hℭ'⟩
    top :=
      ⟨Set.univ,
        { singleton_mem := fun _ ↦ trivial
          subset_mem := fun _ _ _ _ ↦ trivial
          union_mem_of_inter_nonempty := fun _ _ _ _ _ ↦ trivial
          familyJoin_mem := fun _ _ _ _ ↦ trivial }⟩
    le_top _ _ _ := trivial
    bot :=
      ⟨{𝒜 : Set (Set X) | 𝒜.Subsingleton},
        { singleton_mem := fun _ ↦ subsingleton_singleton
          subset_mem := fun _ _ h𝒜 hsub ↦ h𝒜.anti hsub
          union_mem_of_inter_nonempty := fun _ _ h𝒜 hℬ ⟨_, hC𝒜, hCℬ⟩ _ hS _ hT ↦ by
            rcases hS with hS | hS <;> rcases hT with hT | hT
            · exact h𝒜 hS hT
            · exact (h𝒜 hS hC𝒜).trans (hℬ hCℬ hT)
            · exact (hℬ hS hCℬ).trans (h𝒜 hC𝒜 hT)
            · exact hℬ hS hT
          familyJoin_mem := fun _ _ h𝒜 hℬ ↦ by
            rintro _ ⟨_, hA₁, _, hB₁, rfl⟩ _ ⟨_, hA₂, _, hB₂, rfl⟩
            rw [h𝒜 hA₁ hA₂, hℬ hB₁ hB₂] }⟩
    bot_le ℭ 𝒜 h𝒜 := by
      rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
      · exact ℭ.empty_mem
      · have hsub : 𝒜 = {A} := Subset.antisymm (fun B hB ↦ h𝒜 hB hA) (singleton_subset_iff.mpr hA)
        rw [hsub]; exact ℭ.singleton_mem A }

instance instIsConcreteLE : IsConcreteLE (LargeScaleResemblance X) (Set (Set X)) := ⟨Iff.rfl⟩
/-- `LargeScaleResemblance X` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (LargeScaleResemblance X) := ⟨⊥⟩
theorem le_def {ℭ₁ ℭ₂ : LargeScaleResemblance X} :
    ℭ₁ ≤ ℭ₂ ↔ ∀ ⦃𝒜 : Set (Set X)⦄, 𝒜 ∈ ℭ₁ → 𝒜 ∈ ℭ₂ := Iff.rfl
theorem le_iff {ℭ₁ ℭ₂ : LargeScaleResemblance X} :
    ℭ₁ ≤ ℭ₂ ↔ ∀ ⦃𝒜 : Set (Set X)⦄, 𝒜 ∈ ℭ₁ → 𝒜 ∈ ℭ₂ := Iff.rfl
@[simp, grind .] theorem mem_top (𝒜 : Set (Set X)) : 𝒜 ∈ (⊤ : LargeScaleResemblance X) := trivial
@[simp] theorem coe_top : ((⊤ : LargeScaleResemblance X) : Set (Set (Set X))) = Set.univ := rfl
@[simp, grind =] theorem mem_bot_iff {𝒜 : Set (Set X)} :
    𝒜 ∈ (⊥ : LargeScaleResemblance X) ↔ 𝒜.Subsingleton := Iff.rfl
@[simp, grind =] theorem mem_inf_iff {ℭ₁ ℭ₂ : LargeScaleResemblance X} {𝒜 : Set (Set X)} :
    𝒜 ∈ ℭ₁ ⊓ ℭ₂ ↔ 𝒜 ∈ ℭ₁ ∧ 𝒜 ∈ ℭ₂ := Iff.rfl
@[simp, grind =] theorem mem_sInf_iff {S : Set (LargeScaleResemblance X)} {𝒜 : Set (Set X)} :
    𝒜 ∈ sInf S ↔ ∀ ℭ ∈ S, 𝒜 ∈ ℭ := Iff.rfl
@[simp, grind =] theorem mem_iInf_iff {ι : Sort*} {f : ι → LargeScaleResemblance X}
    {𝒜 : Set (Set X)} : 𝒜 ∈ ⨅ i, f i ↔ ∀ i, 𝒜 ∈ f i := by
  rw [iInf, mem_sInf_iff, forall_mem_range]

end LargeScaleResemblance
end StructureAndLattice

section FinThreeExample

private lemma subset_pair_eq_cases {α : Type*} {a b : α} {s : Set α} (hs : s ⊆ {a, b}) :
    s = ∅ ∨ s = {a} ∨ s = {b} ∨ s = {a, b} := by
  classical
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · exact Or.inr (Or.inr (Or.inr (Subset.antisymm hs (insert_subset_iff.mpr ⟨ha, by simpa⟩))))
  · exact Or.inr (Or.inl (Subset.antisymm
      (fun x hx ↦ (hs hx).elim id fun hxb ↦ (hb (hxb ▸ hx)).elim)
      (singleton_subset_iff.mpr ha)))
  · exact Or.inr (Or.inr (Or.inl (Subset.antisymm
      (fun x hx ↦ (hs hx).elim (fun hxa ↦ (ha (hxa ▸ hx)).elim) mem_singleton_iff.mp)
      (singleton_subset_iff.mpr hb))))
  · refine Or.inl (eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_)
    rcases hs hx with rfl | rfl <;> contradiction

private lemma familyJoin_pair_singleton {α : Type*} (A₁ A₂ B : Set α) :
    familyJoin {A₁, A₂} {B} = {A₁ ∪ B, A₂ ∪ B} := by
  ext C; simp only [mem_familyJoin_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨_, h, _, rfl, rfl⟩
    exact h.elim (fun h₁ ↦ Or.inl (h₁ ▸ rfl)) (fun h₂ ↦ Or.inr (h₂ ▸ rfl))
  · rintro (rfl | rfl)
    · exact ⟨A₁, Or.inl rfl, B, rfl, rfl⟩
    · exact ⟨A₂, Or.inr rfl, B, rfl, rfl⟩

/-- The literal printed union of subset families on `Fin 3` from Example 3.2, which omits
the empty family $\emptyset$. -/
@[expose] def literalFinThreeCounterSet : Set (Set (Set (Fin 3))) :=
  (range fun A : Set (Fin 3) ↦ ({A} : Set (Set (Fin 3)))) ∪ {{{0}, {0, 1}}, {{0, 2}, {0, 1, 2}}}
theorem literalFinThreeCounterSet_def :
    literalFinThreeCounterSet =
      (range fun A : Set (Fin 3) ↦ ({A} : Set (Set (Fin 3)))) ∪
        {{{0}, {0, 1}}, {{0, 2}, {0, 1, 2}}} := rfl
@[simp, grind =] theorem mem_literalFinThreeCounterSet_iff {𝒜 : Set (Set (Fin 3))} :
    𝒜 ∈ literalFinThreeCounterSet ↔
      (∃ A : Set (Fin 3), {A} = 𝒜) ∨ 𝒜 = {{0}, {0, 1}} ∨ 𝒜 = {{0, 2}, {0, 1, 2}} := by
  simp only [literalFinThreeCounterSet, mem_union, mem_range, mem_insert_iff, mem_singleton_iff]

/-- The empty family $\emptyset$ does not belong to `literalFinThreeCounterSet`. -/
theorem empty_notMem_literal_finThreeCounterSet :
    (∅ : Set (Set (Fin 3))) ∉ literalFinThreeCounterSet := by
  intro hmem
  rcases mem_literalFinThreeCounterSet_iff.mp hmem with ⟨A, h⟩ | h | h
  · exact (Set.ext_iff.mp h A).mp (mem_singleton A)
  · exact (Set.ext_iff.mp h {0}).mpr (Or.inl rfl)
  · exact (Set.ext_iff.mp h {0, 2}).mpr (Or.inl rfl)

/-- The three-point counterexample large scale resemblance `finThreeCounterLSR` on `Fin 3`,
extending `literalFinThreeCounterSet` with $\emptyset$ as required by downward closure. -/
@[expose] def finThreeCounterLSR : LargeScaleResemblance (Fin 3) where
  carrier := {∅} ∪ literalFinThreeCounterSet
  isLargeScaleResemblance := by
    classical
    let C₃ : Set (Set (Set (Fin 3))) := {∅} ∪ literalFinThreeCounterSet
    have mem_C₃ : ∀ {𝒜 : Set (Set (Fin 3))},
        𝒜 ∈ C₃ ↔ 𝒜 = ∅ ∨ (∃ A : Set (Fin 3), 𝒜 = {A}) ∨
          𝒜 = {{0}, {0, 1}} ∨ 𝒜 = {{0, 2}, {0, 1, 2}} := fun {𝒜} ↦ by
      simp only [C₃, mem_union, mem_singleton_iff, mem_literalFinThreeCounterSet_iff, eq_comm]
    have hdisj :
        ({({0} : Set (Fin 3)), {0, 1}} ∩ {{0, 2}, {0, 1, 2}} : Set (Set (Fin 3))) = ∅ := by
      ext A; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false,
        iff_false, not_and]
      rintro (rfl | rfl) (h | h)
      · have h2 : (2 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ by simp
        simp at h2
      · have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ by simp
        simp at h1
      · have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h ▸ by simp
        simp at h1
      · have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h ▸ by simp
        simp at h2
    have hjoin01 : ∀ B : Set (Fin 3), familyJoin ({{0}, {0, 1}} : Set (Set (Fin 3))) {B} ∈ C₃ :=
      fun B ↦ by
        rw [familyJoin_pair_singleton]
        by_cases h1 : (1 : Fin 3) ∈ B
        · have heq : ({0, 1} : Set (Fin 3)) ∪ B = {0} ∪ B := by ext x; fin_cases x <;> simp_all
          rw [heq, pair_eq_singleton]; exact mem_C₃.mpr (Or.inr (Or.inl ⟨_, rfl⟩))
        · by_cases h2 : (2 : Fin 3) ∈ B
          · have hA : ({0} : Set (Fin 3)) ∪ B = {0, 2} := by ext x; fin_cases x <;> simp_all
            have hB : ({0, 1} : Set (Fin 3)) ∪ B = {0, 1, 2} := by ext x; fin_cases x <;> simp_all
            rw [hA, hB]; exact mem_C₃.mpr (Or.inr (Or.inr (Or.inr rfl)))
          · have hA : ({0} : Set (Fin 3)) ∪ B = {0} := by ext x; fin_cases x <;> simp_all
            have hB : ({0, 1} : Set (Fin 3)) ∪ B = {0, 1} := by ext x; fin_cases x <;> simp_all
            rw [hA, hB]; exact mem_C₃.mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hjoin02 : ∀ B : Set (Fin 3),
        familyJoin ({{0, 2}, {0, 1, 2}} : Set (Set (Fin 3))) {B} ∈ C₃ := fun B ↦ by
      rw [familyJoin_pair_singleton]
      by_cases h1 : (1 : Fin 3) ∈ B
      · have heq : ({0, 1, 2} : Set (Fin 3)) ∪ B = {0, 2} ∪ B := by ext x; fin_cases x <;> simp_all
        rw [heq, pair_eq_singleton]; exact mem_C₃.mpr (Or.inr (Or.inl ⟨_, rfl⟩))
      · have hA : ({0, 2} : Set (Fin 3)) ∪ B = {0, 2} := by ext x; fin_cases x <;> simp_all
        have hB : ({0, 1, 2} : Set (Fin 3)) ∪ B = {0, 1, 2} := by ext x; fin_cases x <;> simp_all
        rw [hA, hB]; exact mem_C₃.mpr (Or.inr (Or.inr (Or.inr rfl)))
    refine ⟨fun A ↦ mem_C₃.mpr (Or.inr (Or.inl ⟨A, rfl⟩)), ?_, ?_, ?_⟩
    · rintro _ ℬ h𝒜 hsub
      rcases mem_C₃.mp h𝒜 with rfl | ⟨A, rfl⟩ | rfl | rfl
      · exact mem_C₃.mpr (Or.inl (subset_empty_iff.mp hsub))
      · rcases subset_singleton_iff_eq.mp hsub with rfl | rfl <;> exact mem_C₃.mpr (by simp)
      · rcases subset_pair_eq_cases hsub with rfl | rfl | rfl | rfl <;> exact mem_C₃.mpr (by simp)
      · rcases subset_pair_eq_cases hsub with rfl | rfl | rfl | rfl <;> exact mem_C₃.mpr (by simp)
    · rintro 𝒜 ℬ h𝒜 hℬ ⟨C, hC𝒜, hCℬ⟩
      rcases mem_C₃.mp h𝒜 with rfl | ⟨A, rfl⟩ | h𝒜1 | h𝒜2
      · exact False.elim hC𝒜
      · rw [mem_singleton_iff.mp hC𝒜] at hCℬ
        rwa [union_eq_self_of_subset_left (singleton_subset_iff.mpr hCℬ)]
      · rcases mem_C₃.mp hℬ with rfl | ⟨B, rfl⟩ | hℬ1 | hℬ2
        · exact False.elim hCℬ
        · rw [mem_singleton_iff.mp hCℬ] at hC𝒜
          rwa [union_eq_self_of_subset_right (singleton_subset_iff.mpr hC𝒜)]
        · rw [h𝒜1, hℬ1, union_self]; exact h𝒜1 ▸ h𝒜
        · exfalso
          exact (Set.ext_iff.mp hdisj C).mp ⟨h𝒜1 ▸ hC𝒜, hℬ2 ▸ hCℬ⟩
      · rcases mem_C₃.mp hℬ with rfl | ⟨B, rfl⟩ | hℬ1 | hℬ2
        · exact False.elim hCℬ
        · rw [mem_singleton_iff.mp hCℬ] at hC𝒜
          rwa [union_eq_self_of_subset_right (singleton_subset_iff.mpr hC𝒜)]
        · exfalso
          exact (Set.ext_iff.mp hdisj C).mp ⟨hℬ1 ▸ hCℬ, h𝒜2 ▸ hC𝒜⟩
        · rw [h𝒜2, hℬ2, union_self]; exact h𝒜2 ▸ h𝒜
    · rintro 𝒜 ℬ h𝒜 hℬ
      have h0102 : familyJoin ({{0}, {0, 1}} : Set (Set (Fin 3))) {{0, 2}, {0, 1, 2}} =
          {{0, 2}, {0, 1, 2}} := by
        ext C; simp only [mem_familyJoin_iff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨_, hS, _, hT, rfl⟩
          rcases hS with rfl | rfl <;> rcases hT with rfl | rfl
          · left; ext x; fin_cases x <;> simp
          · right; ext x; fin_cases x <;> simp
          · right; ext x; fin_cases x <;> simp
          · right; ext x; fin_cases x <;> simp
        · rintro (rfl | rfl)
          · exact ⟨{0}, Or.inl rfl, {0, 2}, Or.inl rfl, by ext x; fin_cases x <;> simp⟩
          · exact ⟨{0, 1}, Or.inr rfl, {0, 2}, Or.inl rfl, by ext x; fin_cases x <;> simp⟩
      rcases mem_C₃.mp h𝒜 with rfl | ⟨A, rfl⟩ | rfl | rfl
      · rw [familyJoin_empty_left]; exact mem_C₃.mpr (Or.inl rfl)
      · rcases mem_C₃.mp hℬ with rfl | ⟨B, rfl⟩ | rfl | rfl
        · rw [familyJoin_empty_right]; exact mem_C₃.mpr (Or.inl rfl)
        · rw [familyJoin_singleton_singleton]; exact mem_C₃.mpr (Or.inr (Or.inl ⟨_, rfl⟩))
        · rw [familyJoin_comm]; exact hjoin01 A
        · rw [familyJoin_comm]; exact hjoin02 A
      · rcases mem_C₃.mp hℬ with rfl | ⟨B, rfl⟩ | rfl | rfl
        · rw [familyJoin_empty_right]; exact mem_C₃.mpr (Or.inl rfl)
        · exact hjoin01 B
        · refine mem_C₃.mpr (Or.inr (Or.inr (Or.inl (by
            ext C; simp only [mem_familyJoin_iff, mem_insert_iff, mem_singleton_iff]
            constructor
            · rintro ⟨_, hS, _, hT, rfl⟩
              rcases hS with rfl | rfl <;> rcases hT with rfl | rfl
              · left; simp
              · right; ext x; fin_cases x <;> simp
              · right; ext x; fin_cases x <;> simp
              · right; simp
            · rintro (rfl | rfl)
              · exact ⟨{0}, Or.inl rfl, {0}, Or.inl rfl, by simp⟩
              · exact ⟨{0, 1}, Or.inr rfl, {0, 1}, Or.inr rfl, by simp⟩))))
        · rw [h0102]; exact mem_C₃.mpr (Or.inr (Or.inr (Or.inr rfl)))
      · rcases mem_C₃.mp hℬ with rfl | ⟨B, rfl⟩ | rfl | rfl
        · rw [familyJoin_empty_right]; exact mem_C₃.mpr (Or.inl rfl)
        · exact hjoin02 B
        · rw [familyJoin_comm, h0102]; exact mem_C₃.mpr (Or.inr (Or.inr (Or.inr rfl)))
        · refine mem_C₃.mpr (Or.inr (Or.inr (Or.inr (by
            ext C; simp only [mem_familyJoin_iff, mem_insert_iff, mem_singleton_iff]
            constructor
            · rintro ⟨_, hS, _, hT, rfl⟩
              rcases hS with rfl | rfl <;> rcases hT with rfl | rfl
              · left; simp
              · right; ext x; fin_cases x <;> simp
              · right; ext x; fin_cases x <;> simp
              · right; simp
            · rintro (rfl | rfl)
              · exact ⟨{0, 2}, Or.inl rfl, {0, 2}, Or.inl rfl, by simp⟩
              · exact ⟨{0, 1, 2}, Or.inr rfl, {0, 1, 2}, Or.inr rfl, by simp⟩))))

theorem finThreeCounterLSR_def :
    (finThreeCounterLSR : Set (Set (Set (Fin 3)))) = {∅} ∪ literalFinThreeCounterSet := rfl
@[simp, grind =] theorem mem_finThreeCounterLSR_iff {𝒜 : Set (Set (Fin 3))} :
    𝒜 ∈ finThreeCounterLSR ↔
      𝒜 = ∅ ∨ (∃ A : Set (Fin 3), {A} = 𝒜) ∨
        𝒜 = {{0}, {0, 1}} ∨ 𝒜 = {{0, 2}, {0, 1, 2}} := by
  change 𝒜 ∈ ({∅} ∪ literalFinThreeCounterSet : Set (Set (Set (Fin 3)))) ↔ _
  simp only [mem_union, mem_singleton_iff, mem_literalFinThreeCounterSet_iff]

end FinThreeExample

/-! ### 2. Canonical metric, coarse, and AS.R large scale resemblances -/

section CanonicalLSR

/-- The canonical large scale resemblance `coarseLSR X` ($\mathfrak{C}_{\mathcal{E}}$) induced by
a coarse structure on $X$: $\mathcal{A} \in \mathfrak{C}_{\mathcal{E}}$ iff some controlled
entourage $E$ satisfies $A \subseteq E(B)$ for all $A, B \in \mathcal{A}$. -/
@[expose] def coarseLSR (X : Type u) [CoarseSpace X] : LargeScaleResemblance X where
  carrier := {𝒜 : Set (Set X) |
    ∃ E : SetRel X X, CoarseSpace.IsControlled E ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ⊆ E.image B}
  isLargeScaleResemblance :=
    { singleton_mem := fun A ↦ ⟨SetRel.id, CoarseSpace.isControlled_id, fun A₁ h₁ A₂ h₂ ↦ by
        rw [mem_singleton_iff.mp h₁, mem_singleton_iff.mp h₂, SetRel.image_id]⟩
      subset_mem := fun _ _ ⟨E, hE, h𝒜⟩ hsub ↦
        ⟨E, hE, fun A hA B hB ↦ h𝒜 A (hsub hA) B (hsub hB)⟩
      union_mem_of_inter_nonempty := fun _ _ ⟨E, hE, h𝒜⟩ ⟨F, hF, hℬ⟩ ⟨C, hC𝒜, hCℬ⟩ ↦ by
        refine ⟨E ∪ F ∪ (F ○ E) ∪ (E ○ F),
          ((hE.union hF).union (hF.comp hE)).union (hE.comp hF), fun S hS T hT ↦ ?_⟩
        rcases hS with hS | hS <;> rcases hT with hT | hT
        · exact (h𝒜 S hS T hT).trans (SetRel.image_subset_image_left
            (subset_union_left.trans (subset_union_left.trans subset_union_left)))
        · refine fun s hs ↦ ?_
          rcases h𝒜 S hS C hC𝒜 hs with ⟨c, hcC, hcs⟩
          rcases hℬ C hCℬ T hT hcC with ⟨t, htT, htc⟩
          exact ⟨t, htT, Or.inl (Or.inr ⟨c, htc, hcs⟩)⟩
        · refine fun s hs ↦ ?_
          rcases hℬ S hS C hCℬ hs with ⟨c, hcC, hcs⟩
          rcases h𝒜 C hC𝒜 T hT hcC with ⟨t, htT, htc⟩
          exact ⟨t, htT, Or.inr ⟨c, htc, hcs⟩⟩
        · exact (hℬ S hS T hT).trans (SetRel.image_subset_image_left
            (subset_union_right.trans (subset_union_left.trans subset_union_left)))
      familyJoin_mem := fun _ _ ⟨E, hE, h𝒜⟩ ⟨F, hF, hℬ⟩ ↦ by
        refine ⟨E ∪ F, hE.union hF, ?_⟩
        rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
        exact union_subset
          ((h𝒜 A₁ hA₁ A₂ hA₂).trans ((SetRel.image_subset_image subset_union_left).trans
            (SetRel.image_subset_image_left subset_union_left)))
          ((hℬ B₁ hB₁ B₂ hB₂).trans ((SetRel.image_subset_image subset_union_right).trans
            (SetRel.image_subset_image_left subset_union_right))) }

theorem coarseLSR_def (X : Type u) [CoarseSpace X] :
    (coarseLSR X : Set (Set (Set X))) = {𝒜 : Set (Set X) |
      ∃ E : SetRel X X, CoarseSpace.IsControlled E ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ⊆ E.image B} := rfl
@[simp, grind =] theorem mem_coarseLSR_iff {X : Type*} [CoarseSpace X] {𝒜 : Set (Set X)} :
    𝒜 ∈ coarseLSR X ↔
      ∃ E : SetRel X X, CoarseSpace.IsControlled E ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ⊆ E.image B := Iff.rfl

private lemma mem_metricLSR_set_iff_mem_coarseLSR {X : Type*} [PseudoMetricSpace X]
    {𝒜 : Set (Set X)} :
    (∃ k > (0 : ℝ), ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, Metric.hausdorffEDist A B ≤ ENNReal.ofReal k) ↔
      𝒜 ∈ @coarseLSR X (CoarseSpace.ofPseudoMetricSpace X) := by
  rw [@mem_coarseLSR_iff X (CoarseSpace.ofPseudoMetricSpace X)]
  refine ⟨fun ⟨k, _, hk⟩ ↦ ?_, fun ⟨E, hE, hsub⟩ ↦ ?_⟩
  · refine ⟨{p : X × X | dist p.1 p.2 ≤ k + 1},
      CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr ⟨k + 1, by positivity, fun _ h ↦ h⟩,
      fun A hA B hB a ha ↦ ?_⟩
    have hlt : Metric.hausdorffEDist A B < ENNReal.ofReal (k + 1) :=
      (hk A hA B hB).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    rcases Metric.exists_edist_lt_of_hausdorffEDist_lt ha hlt with ⟨b, hbB, hab⟩
    refine ⟨b, hbB, ?_⟩; change dist b a ≤ k + 1
    rw [dist_comm, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ← edist_dist]; exact hab.le
  · rcases CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, hR₀, hR⟩
    refine ⟨R + 1, by positivity, fun A hA B hB ↦
      Metric.hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal (R + 1)) ?_ ?_⟩
    · intro a ha; rcases hsub A hA B hB ha with ⟨b, hb, hba⟩
      exact ⟨b, hb, edist_dist a b ▸ ENNReal.ofReal_le_ofReal
        ((dist_comm a b ▸ hR (b, a) hba).trans (by linarith))⟩
    · intro b hb; rcases hsub B hB A hA hb with ⟨a, ha, hab⟩
      exact ⟨a, ha, edist_dist b a ▸ ENNReal.ofReal_le_ofReal
        ((dist_comm b a ▸ hR (a, b) hab).trans (by linarith))⟩

/-- The canonical large scale resemblance `metricLSR X` ($\mathfrak{C}_d$) induced by a
pseudometric space $(X, d)$: $\mathcal{A} \in \mathfrak{C}_d$ iff the extended Hausdorff distances
between members of $\mathcal{A}$ are uniformly bounded. -/
@[expose] def metricLSR (X : Type u) [PseudoMetricSpace X] : LargeScaleResemblance X where
  carrier := {𝒜 : Set (Set X) |
    ∃ k > (0 : ℝ), ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, Metric.hausdorffEDist A B ≤ ENNReal.ofReal k}
  isLargeScaleResemblance := by
    have hcarrier : {𝒜 : Set (Set X) | ∃ k > (0 : ℝ), ∀ A ∈ 𝒜, ∀ B ∈ 𝒜,
        Metric.hausdorffEDist A B ≤ ENNReal.ofReal k} =
        (@coarseLSR X (CoarseSpace.ofPseudoMetricSpace X) : Set (Set (Set X))) :=
      Set.ext fun _ ↦ mem_metricLSR_set_iff_mem_coarseLSR
    rw [hcarrier]; exact (@coarseLSR X (CoarseSpace.ofPseudoMetricSpace X)).isLargeScaleResemblance

theorem metricLSR_def (X : Type u) [PseudoMetricSpace X] :
    (metricLSR X : Set (Set (Set X))) = {𝒜 : Set (Set X) |
      ∃ k > (0 : ℝ), ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, Metric.hausdorffEDist A B ≤ ENNReal.ofReal k} := rfl
@[simp, grind =] theorem mem_metricLSR_iff {X : Type*} [PseudoMetricSpace X] {𝒜 : Set (Set X)} :
    𝒜 ∈ metricLSR X ↔
      ∃ k > (0 : ℝ), ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, Metric.hausdorffEDist A B ≤ ENNReal.ofReal k := Iff.rfl

/-- For any pseudometric space $X$, `metricLSR X` equals `coarseLSR X` for the bounded metric
coarse structure `CoarseSpace.ofPseudoMetricSpace X`. -/
theorem metricLSR_eq_coarseLSR (X : Type u) [PseudoMetricSpace X] :
    metricLSR X = @coarseLSR X (CoarseSpace.ofPseudoMetricSpace X) :=
  SetLike.ext fun _ ↦ mem_metricLSR_iff.trans mem_metricLSR_set_iff_mem_coarseLSR

/-- The large scale resemblance `asrLSR Λ` ($\mathfrak{C}_\lambda$) induced by an asymptotic
resemblance $\Lambda$: $\mathcal{A} \in \mathfrak{C}_\lambda$ iff all pairs in $\mathcal{A}$ are
asymptotically alike. -/
@[expose] def asrLSR {X : Type u} (Λ : AsymptoticResemblance X) : LargeScaleResemblance X where
  carrier := {𝒜 : Set (Set X) | ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, Λ.Rel A B}
  isLargeScaleResemblance :=
    { singleton_mem := fun A _ h₁ _ h₂ ↦ by
        rw [mem_singleton_iff.mp h₁, mem_singleton_iff.mp h₂]
      subset_mem := fun _ _ h𝒜 hsub A hA B hB ↦ h𝒜 A (hsub hA) B (hsub hB)
      union_mem_of_inter_nonempty := fun _ _ h𝒜 hℬ ⟨C, hC𝒜, hCℬ⟩ S hS T hT ↦ by
        rcases hS with hS | hS <;> rcases hT with hT | hT
        · exact h𝒜 S hS T hT
        · exact Λ.trans (h𝒜 S hS C hC𝒜) (hℬ C hCℬ T hT)
        · exact Λ.trans (hℬ S hS C hCℬ) (h𝒜 C hC𝒜 T hT)
        · exact hℬ S hS T hT
      familyJoin_mem := fun _ _ h𝒜 hℬ ↦ by
        rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
        exact Λ.union_rel (h𝒜 A₁ hA₁ A₂ hA₂) (hℬ B₁ hB₁ B₂ hB₂) }

theorem asrLSR_def {X : Type u} (Λ : AsymptoticResemblance X) :
    (asrLSR Λ : Set (Set (Set X))) = {𝒜 : Set (Set X) | ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, Λ.Rel A B} := rfl
@[simp, grind =] theorem mem_asrLSR_iff {X : Type*} {Λ : AsymptoticResemblance X}
    {𝒜 : Set (Set X)} : 𝒜 ∈ asrLSR Λ ↔ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, Λ.Rel A B := Iff.rfl

/-- The pairwise-entourage large scale resemblance `tildeCoarseLSR X`
($\tilde{\mathfrak{C}}_{\mathcal{E}}$) on a coarse space $X$: for each pair $A, B \in
\mathcal{A}$, some controlled entourage $E$ satisfies $A \subseteq E(B)$ and $B \subseteq E(A)$. -/
@[expose] def tildeCoarseLSR (X : Type u) [CoarseSpace X] : LargeScaleResemblance X where
  carrier := {𝒜 : Set (Set X) | ∀ A ∈ 𝒜, ∀ B ∈ 𝒜,
    ∃ E : SetRel X X, CoarseSpace.IsControlled E ∧ A ⊆ E.image B ∧ B ⊆ E.image A}
  isLargeScaleResemblance := by
    have hcarrier : {𝒜 : Set (Set X) | ∀ A ∈ 𝒜, ∀ B ∈ 𝒜,
        ∃ E : SetRel X X, CoarseSpace.IsControlled E ∧ A ⊆ E.image B ∧ B ⊆ E.image A} =
        (asrLSR (asrOfCoarse X) : Set (Set (Set X))) := by
      ext 𝒜; simp only [mem_ofPred_eq, SetLike.mem_coe, mem_asrLSR_iff, asrOfCoarse_rel_iff]
    rw [hcarrier]; exact (asrLSR (asrOfCoarse X)).isLargeScaleResemblance

theorem tildeCoarseLSR_def (X : Type u) [CoarseSpace X] :
    (tildeCoarseLSR X : Set (Set (Set X))) = {𝒜 : Set (Set X) | ∀ A ∈ 𝒜, ∀ B ∈ 𝒜,
      ∃ E : SetRel X X, CoarseSpace.IsControlled E ∧ A ⊆ E.image B ∧ B ⊆ E.image A} := rfl
@[simp, grind =] theorem mem_tildeCoarseLSR_iff {X : Type*} [CoarseSpace X] {𝒜 : Set (Set X)} :
    𝒜 ∈ tildeCoarseLSR X ↔ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜,
      ∃ E : SetRel X X, CoarseSpace.IsControlled E ∧ A ⊆ E.image B ∧ B ⊆ E.image A := Iff.rfl

/-- Inclusion `coarseLSR X ≤ tildeCoarseLSR X` for every coarse space $X$. -/
theorem coarseLSR_le_tildeCoarseLSR (X : Type u) [CoarseSpace X] :
    coarseLSR X ≤ tildeCoarseLSR X := fun _ ⟨E, hE, hsub⟩ A hA B hB ↦
  ⟨E, hE, hsub A hA B hB, hsub B hB A hA⟩

/-- Identity $\tilde{\mathfrak{C}}_{\mathcal{E}} = \mathfrak{C}_{\lambda_{\mathcal{E}}}$ for
every coarse space $X$. -/
theorem tildeCoarseLSR_eq_asrLSR (X : Type u) [CoarseSpace X] :
    tildeCoarseLSR X = asrLSR (asrOfCoarse X) :=
  SetLike.ext fun _ ↦ by simp only [mem_tildeCoarseLSR_iff, mem_asrLSR_iff, asrOfCoarse_rel_iff]

/-- Exact characterization of `coarseLSR X` when `CoarseSpace.IsSmall Set.univ`: a family belongs to
`coarseLSR X` iff it avoids $\emptyset$ or is contained in $\{\emptyset\}$. -/
theorem mem_coarseLSR_of_isSmall_univ_iff {X : Type u} [CoarseSpace X]
    (hX : CoarseSpace.IsSmall (Set.univ : Set X)) {𝒜 : Set (Set X)} :
    𝒜 ∈ coarseLSR X ↔ (∅ : Set X) ∉ 𝒜 ∨ 𝒜 ⊆ {∅} := by
  refine ⟨fun ⟨E, _, hsub⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hemp : (∅ : Set X) ∈ 𝒜
    · right; intro A hA
      exact mem_singleton_iff.mpr (subset_empty_iff.mp ((hsub A hA ∅ hemp).trans
        (by simp only [SetRel.image_empty_right, Subset.rfl])))
    · exact Or.inl hemp
  · rcases h with hemp | hsub
    · refine ⟨Set.univ ×ˢ Set.univ, (CoarseSpace.isSmall_def _).mp hX, fun A hA B hB a _ ↦ ?_⟩
      obtain ⟨b, hb⟩ := B.eq_empty_or_nonempty.resolve_left fun hBe ↦ hemp (hBe ▸ hB)
      exact ⟨b, hb, trivial, trivial⟩
    · refine ⟨SetRel.id, CoarseSpace.isControlled_id, fun A hA _ _ ↦ ?_⟩
      rw [mem_singleton_iff.mp (hsub hA)]; exact empty_subset _

/-- Bounded connected corollary: when $X$ is connected and `CoarseSpace.IsBounded Set.univ`,
`𝒜 ∈ coarseLSR X ↔ ∅ ∉ 𝒜 ∨ 𝒜 ⊆ {∅}`. -/
theorem mem_coarseLSR_of_isBounded_univ_iff {X : Type u} [CoarseSpace X] [CoarseSpace.IsConnected X]
    (hX : CoarseSpace.IsBounded (Set.univ : Set X)) {𝒜 : Set (Set X)} :
    𝒜 ∈ coarseLSR X ↔ (∅ : Set X) ∉ 𝒜 ∨ 𝒜 ⊆ {∅} :=
  mem_coarseLSR_of_isSmall_univ_iff (CoarseSpace.isBounded_iff_isSmall.mp hX)

/-- Erratum counterexample pattern: for any point `x : X` in any coarse space, `{{x}, ∅}` never
belongs to `coarseLSR X`, refuting `coarseLSR X = ⊤` on nonempty bounded coarse spaces. -/
theorem not_mem_coarseLSR_pair_singleton_empty {X : Type*} [CoarseSpace X] (x : X) :
    ({({x} : Set X), ∅} : Set (Set X)) ∉ coarseLSR X := by
  rintro ⟨E, _, hsub⟩
  have hx : ({x} : Set X) ⊆ E.image ∅ := hsub {x} (Or.inl rfl) ∅ (Or.inr rfl)
  simp only [SetRel.image_empty_right, singleton_subset_iff, mem_empty_iff_false] at hx

/-- The unit interval `Set.Icc (0 : ℝ) 1` is coarsely bounded in its metric coarse structure. -/
theorem isBounded_univ_Icc :
    @CoarseSpace.IsBounded (Set.Icc (0 : ℝ) 1)
      (CoarseSpace.ofPseudoMetricSpace (Set.Icc (0 : ℝ) 1)) Set.univ := by
  rw [@CoarseSpace.isBounded_ofPseudoMetricSpace_iff (Set.Icc (0 : ℝ) 1) _, Metric.isBounded_iff]
  refine ⟨1, fun x _ y _ ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]

/-- On the bounded nonempty metric coarse space `Set.Icc (0 : ℝ) 1`, `coarseLSR` is strictly
smaller than `⊤`. -/
theorem coarseLSR_Icc_ne_top :
    @coarseLSR (Set.Icc (0 : ℝ) 1) (CoarseSpace.ofPseudoMetricSpace (Set.Icc (0 : ℝ) 1)) ≠ ⊤ := by
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  intro htop
  have hmem : ({({x₀} : Set (Set.Icc (0 : ℝ) 1)), ∅} : Set (Set (Set.Icc (0 : ℝ) 1))) ∈
      @coarseLSR (Set.Icc (0 : ℝ) 1) (CoarseSpace.ofPseudoMetricSpace (Set.Icc (0 : ℝ) 1)) := by
    rw [htop]; exact LargeScaleResemblance.mem_top _
  exact @not_mem_coarseLSR_pair_singleton_empty (Set.Icc (0 : ℝ) 1)
    (CoarseSpace.ofPseudoMetricSpace (Set.Icc (0 : ℝ) 1)) x₀ hmem

/-- On a nonempty coarsely connected coarse space $X$, `tildeCoarseLSR X = coarseLSR X` iff
`CoarseSpace.IsBounded Set.univ`. -/
theorem tildeCoarseLSR_eq_coarseLSR_iff_isBounded_univ {X : Type u} [Nonempty X] [CoarseSpace X]
    [CoarseSpace.IsConnected X] :
    tildeCoarseLSR X = coarseLSR X ↔ CoarseSpace.IsBounded (Set.univ : Set X) := by
  refine ⟨fun heq ↦ ?_, fun hX ↦ le_antisymm ?_ (coarseLSR_le_tildeCoarseLSR X)⟩
  · let 𝒮 : Set (Set X) := range fun x : X ↦ ({x} : Set X)
    have h𝒮_tilde : 𝒮 ∈ tildeCoarseLSR X := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      exact ⟨{(x, y), (y, x)},
        (CoarseSpace.isControlled_singleton (x, y)).union
          (CoarseSpace.isControlled_singleton (y, x)),
        singleton_subset_iff.mpr ⟨y, mem_singleton y, Or.inr (mem_singleton (y, x))⟩,
        singleton_subset_iff.mpr ⟨x, mem_singleton x, Or.inl (mem_singleton (x, y))⟩⟩
    rcases mem_coarseLSR_iff.mp (heq ▸ h𝒮_tilde) with ⟨E, hE, hsub⟩
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine (CoarseSpace.isBounded_def (Set.univ : Set X)).mpr
      ⟨{x₀}, finite_singleton x₀, E, hE, fun x _ ↦ hsub {x} ⟨x, rfl⟩ {x₀} ⟨x₀, rfl⟩ rfl⟩
  · intro 𝒜 h𝒜
    refine (mem_coarseLSR_of_isBounded_univ_iff hX).mpr ?_
    by_cases hemp : (∅ : Set X) ∈ 𝒜
    · right; intro A hA
      rcases h𝒜 A hA ∅ hemp with ⟨E, _, hAempty, _⟩
      exact mem_singleton_iff.mpr (subset_empty_iff.mp (hAempty.trans (by simp)))
    · exact Or.inl hemp

/-- Equivalence of `tildeCoarseLSR X = coarseLSR X` with `CoarseSpace.IsSmall Set.univ` on
nonempty coarsely connected spaces. -/
theorem tildeCoarseLSR_eq_coarseLSR_iff_isSmall_univ {X : Type u} [Nonempty X] [CoarseSpace X]
    [CoarseSpace.IsConnected X] :
    tildeCoarseLSR X = coarseLSR X ↔ CoarseSpace.IsSmall (Set.univ : Set X) :=
  tildeCoarseLSR_eq_coarseLSR_iff_isBounded_univ.trans CoarseSpace.isBounded_iff_isSmall

/-- Pairwise unions of intersecting members from two subset families $\mathcal{U}$ and
$\mathcal{V}$. -/
@[expose] def interUnionFamily {X : Type*} (𝒰 𝒱 : Set (Set X)) : Set (Set X) :=
  {W : Set X | ∃ U ∈ 𝒰, ∃ V ∈ 𝒱, (U ∩ V).Nonempty ∧ W = U ∪ V}
theorem interUnionFamily_def {X : Type*} (𝒰 𝒱 : Set (Set X)) :
    interUnionFamily 𝒰 𝒱 = {W : Set X | ∃ U ∈ 𝒰, ∃ V ∈ 𝒱, (U ∩ V).Nonempty ∧ W = U ∪ V} := rfl
@[simp, grind =] theorem mem_interUnionFamily_iff {X : Type*} {𝒰 𝒱 : Set (Set X)} {W : Set X} :
    W ∈ interUnionFamily 𝒰 𝒱 ↔ ∃ U ∈ 𝒰, ∃ V ∈ 𝒱, (U ∩ V).Nonempty ∧ W = U ∪ V := Iff.rfl

/-- If $\mathcal{U}$ and $\mathcal{V}$ are uniformly bounded families in $(X, \Lambda)$, then
`interUnionFamily 𝒰 𝒱` is also uniformly bounded in $(X, \Lambda)$. -/
theorem IsASRUniformlyBounded.interUnionFamily {X : Type*} {Λ : AsymptoticResemblance X}
    {𝒰 𝒱 : Set (Set X)} (h𝒰 : IsASRUniformlyBounded Λ 𝒰) (h𝒱 : IsASRUniformlyBounded Λ 𝒱) :
    IsASRUniformlyBounded Λ (arxiv_2301_09092.interUnionFamily 𝒰 𝒱) := by
  let 𝒲 := arxiv_2301_09092.interUnionFamily 𝒰 𝒱
  have one_side : ∀ {A B : Set X}, A ⊆ (tensorRel 𝒲).image B → ∃ B' ⊆ B, Λ.Rel A B' := by
    intro A B hAB
    let C : Set X := ⋃ U ∈ 𝒰, ⋃ V ∈ 𝒱, U ∩ V
    let C₁ : Set X := (tensorRel 𝒱).image B ∩ C
    let C₂ : Set X := (tensorRel 𝒰).image B ∩ C
    let S₁ := (tensorRel 𝒰).image B; let S₂ := (tensorRel 𝒱).image B
    let S₃ := (tensorRel 𝒰).image C₁; let S₄ := (tensorRel 𝒱).image C₂
    have hA_sub : A ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
      intro a ha
      rcases mem_image_tensorRel_iff.mp (hAB ha) with ⟨b, hbB, W, hW, hbW, haW⟩
      rcases mem_interUnionFamily_iff.mp hW with ⟨U, hU, V, hV, ⟨c, hcU, hcV⟩, rfl⟩
      rcases hbW with hbU | hbV <;> rcases haW with haU | haV
      · exact Or.inl (Or.inl (Or.inl (mem_image_tensorRel_iff.mpr ⟨b, hbB, U, hU, hbU, haU⟩)))
      · have hcC : c ∈ C := mem_iUnion₂.mpr ⟨U, hU, mem_iUnion₂.mpr ⟨V, hV, ⟨hcU, hcV⟩⟩⟩
        exact Or.inr (mem_image_tensorRel_iff.mpr
          ⟨c, ⟨mem_image_tensorRel_iff.mpr ⟨b, hbB, U, hU, hbU, hcU⟩, hcC⟩, V, hV, hcV, haV⟩)
      · have hcC : c ∈ C := mem_iUnion₂.mpr ⟨U, hU, mem_iUnion₂.mpr ⟨V, hV, ⟨hcU, hcV⟩⟩⟩
        exact Or.inl (Or.inr (mem_image_tensorRel_iff.mpr
          ⟨c, ⟨mem_image_tensorRel_iff.mpr ⟨b, hbB, V, hV, hbV, hcV⟩, hcC⟩, U, hU, hcU, haU⟩))
      · exact Or.inl (Or.inl (Or.inr (mem_image_tensorRel_iff.mpr ⟨b, hbB, V, hV, hbV, haV⟩)))
    obtain ⟨B₁, hB₁, hrel₁⟩ := h𝒰.exists_subset_rel (S := S₁) (B := B) Subset.rfl
    obtain ⟨B₂, hB₂, hrel₂⟩ := h𝒱.exists_subset_rel (S := S₂) (B := B) Subset.rfl
    obtain ⟨C₁', hC₁', hrelC₁⟩ := h𝒰.exists_subset_rel (S := S₃) (B := C₁) Subset.rfl
    obtain ⟨B₃, hB₃, hrelC₁B⟩ :=
      h𝒱.exists_subset_rel (S := C₁') (B := B) (hC₁'.trans inter_subset_left)
    obtain ⟨C₂', hC₂', hrelC₂⟩ := h𝒱.exists_subset_rel (S := S₄) (B := C₂) Subset.rfl
    obtain ⟨B₄, hB₄, hrelC₂B⟩ :=
      h𝒰.exists_subset_rel (S := C₂') (B := B) (hC₂'.trans inter_subset_left)
    have hrel_all : Λ.Rel (S₁ ∪ S₂ ∪ S₃ ∪ S₄) (B₁ ∪ B₂ ∪ B₃ ∪ B₄) :=
      Λ.union_rel (Λ.union_rel (Λ.union_rel hrel₁ hrel₂) (Λ.trans hrelC₁ hrelC₁B))
        (Λ.trans hrelC₂ hrelC₂B)
    obtain ⟨B', hB'_sub, hrelA⟩ := Λ.exists_subset_rel_of_subset_rel hA_sub hrel_all
    exact ⟨B', hB'_sub.trans (union_subset (union_subset (union_subset hB₁ hB₂) hB₃) hB₄), hrelA⟩
  intro A B hAB hBA
  obtain ⟨B', hB', hAB'⟩ := one_side hAB; obtain ⟨A', hA', hBA'⟩ := one_side hBA
  exact Λ.rel_of_rel_subset_of_rel_subset hB' hA' hAB' hBA'

/-- The large scale resemblance `tildeAsrLSR Λ` ($\tilde{\mathfrak{C}}_\lambda$) induced by
uniformly bounded families of an AS.R space $(X, \Lambda)$. -/
@[expose] def tildeAsrLSR {X : Type u} (Λ : AsymptoticResemblance X) : LargeScaleResemblance X where
  carrier := {𝒜 : Set (Set X) | ∃ 𝒰 : Set (Set X),
    IsASRUniformlyBounded Λ 𝒰 ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ⊆ (tensorRel 𝒰).image B}
  isLargeScaleResemblance :=
    { singleton_mem := fun A ↦ ⟨range fun x : X ↦ ({x} : Set X),
        isASRUniformlyBounded_singletons Λ, fun S hS T hT a ha ↦ by
          rw [mem_singleton_iff.mp hS] at ha; rw [mem_singleton_iff.mp hT]
          exact mem_image_tensorRel_iff.mpr ⟨a, ha, {a}, ⟨a, rfl⟩, rfl, rfl⟩⟩
      subset_mem := fun _ _ ⟨𝒰, h𝒰, h𝒜⟩ hsub ↦
        ⟨𝒰, h𝒰, fun A hA B hB ↦ h𝒜 A (hsub hA) B (hsub hB)⟩
      union_mem_of_inter_nonempty := fun _ _ ⟨𝒰, h𝒰, h𝒜⟩ ⟨𝒱, h𝒱, hℬ⟩ ⟨C, hC𝒜, hCℬ⟩ ↦ by
        refine ⟨𝒰 ∪ 𝒱 ∪ interUnionFamily 𝒰 𝒱,
          (h𝒰.union h𝒱).union (h𝒰.interUnionFamily h𝒱), fun S hS T hT ↦ ?_⟩
        have h𝒰_sub : (tensorRel 𝒰).image T ⊆
            (tensorRel (𝒰 ∪ 𝒱 ∪ interUnionFamily 𝒰 𝒱)).image T :=
          SetRel.image_subset_image_left
            (tensorRel_mono (subset_union_left.trans subset_union_left))
        have h𝒱_sub : (tensorRel 𝒱).image T ⊆
            (tensorRel (𝒰 ∪ 𝒱 ∪ interUnionFamily 𝒰 𝒱)).image T :=
          SetRel.image_subset_image_left
            (tensorRel_mono (subset_union_right.trans subset_union_left))
        rcases hS with hS | hS <;> rcases hT with hT | hT
        · exact (h𝒜 S hS T hT).trans h𝒰_sub
        · intro s hs
          rcases mem_image_tensorRel_iff.mp (h𝒜 S hS C hC𝒜 hs) with ⟨c, hcC, U, hU, hcU, hsU⟩
          rcases mem_image_tensorRel_iff.mp (hℬ C hCℬ T hT hcC) with ⟨t, htT, V, hV, htV, hcV⟩
          exact mem_image_tensorRel_iff.mpr ⟨t, htT, U ∪ V,
            Or.inr ⟨U, hU, V, hV, ⟨c, hcU, hcV⟩, rfl⟩, Or.inr htV, Or.inl hsU⟩
        · intro s hs
          rcases mem_image_tensorRel_iff.mp (hℬ S hS C hCℬ hs) with ⟨c, hcC, V, hV, hcV, hsV⟩
          rcases mem_image_tensorRel_iff.mp (h𝒜 C hC𝒜 T hT hcC) with ⟨t, htT, U, hU, htU, hcU⟩
          exact mem_image_tensorRel_iff.mpr ⟨t, htT, U ∪ V,
            Or.inr ⟨U, hU, V, hV, ⟨c, hcU, hcV⟩, rfl⟩, Or.inl htU, Or.inr hsV⟩
        · exact (hℬ S hS T hT).trans h𝒱_sub
      familyJoin_mem := fun _ _ ⟨𝒰, h𝒰, h𝒜⟩ ⟨𝒱, h𝒱, hℬ⟩ ↦ by
        refine ⟨𝒰 ∪ 𝒱, h𝒰.union h𝒱, ?_⟩
        rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
        exact union_subset
          ((h𝒜 A₁ hA₁ A₂ hA₂).trans ((SetRel.image_subset_image subset_union_left).trans
            (SetRel.image_subset_image_left (tensorRel_mono subset_union_left))))
          ((hℬ B₁ hB₁ B₂ hB₂).trans ((SetRel.image_subset_image subset_union_right).trans
            (SetRel.image_subset_image_left (tensorRel_mono subset_union_right)))) }

theorem tildeAsrLSR_def {X : Type u} (Λ : AsymptoticResemblance X) :
    (tildeAsrLSR Λ : Set (Set (Set X))) = {𝒜 : Set (Set X) | ∃ 𝒰 : Set (Set X),
      IsASRUniformlyBounded Λ 𝒰 ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ⊆ (tensorRel 𝒰).image B} := rfl
@[simp, grind =] theorem mem_tildeAsrLSR_iff {X : Type*} {Λ : AsymptoticResemblance X}
    {𝒜 : Set (Set X)} : 𝒜 ∈ tildeAsrLSR Λ ↔ ∃ 𝒰 : Set (Set X),
      IsASRUniformlyBounded Λ 𝒰 ∧ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ⊆ (tensorRel 𝒰).image B := Iff.rfl

/-- Inclusion `tildeAsrLSR Λ ≤ asrLSR Λ` for every asymptotic resemblance `Λ`. -/
theorem tildeAsrLSR_le_asrLSR {X : Type u} (Λ : AsymptoticResemblance X) :
    tildeAsrLSR Λ ≤ asrLSR Λ := fun _ ⟨_, h𝒰, hsub⟩ A hA B hB ↦
  h𝒰 (hsub A hA B hB) (hsub B hB A hA)

/-- On any pseudometric space $X$, `tildeAsrLSR (asrOfMetric X)` coincides with `metricLSR X`. -/
theorem tildeAsrLSR_asrOfMetric_eq_metricLSR (X : Type u) [PseudoMetricSpace X] :
    tildeAsrLSR (asrOfMetric X) = metricLSR X := by
  rw [metricLSR_eq_coarseLSR X]
  refine SetLike.ext fun 𝒜 ↦ ?_
  rw [mem_tildeAsrLSR_iff, @mem_coarseLSR_iff X (CoarseSpace.ofPseudoMetricSpace X)]
  refine ⟨fun ⟨𝒰, h𝒰, hsub⟩ ↦ ?_, fun ⟨E, hE, hsub⟩ ↦ ?_⟩
  · exact ⟨tensorRel 𝒰, isASRUniformlyBounded_asrOfMetric_iff_isControlled_tensorRel.mp h𝒰, hsub⟩
  · rcases CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, hR₀, hR⟩
    let 𝒰 : Set (Set X) := (fun p : X × X ↦ ({p.1, p.2} : Set X)) '' E
    refine ⟨𝒰, isASRUniformlyBounded_asrOfMetric_iff.mpr ⟨R + 1, by positivity, ?_⟩,
      fun A hA B hB a ha ↦ ?_⟩
    · rintro _ ⟨⟨x, y⟩, hxy, rfl⟩ u hu v hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · simp only [dist_self]; positivity
      · exact (hR (u, v) hxy).trans (by linarith)
      · rw [dist_comm]; exact (hR (v, u) hxy).trans (by linarith)
      · simp only [dist_self]; positivity
    · rcases hsub A hA B hB ha with ⟨b, hbB, hba⟩
      exact mem_image_tensorRel_iff.mpr ⟨b, hbB, {b, a}, ⟨(b, a), hba, rfl⟩,
        mem_insert b {a}, mem_insert_of_mem b (mem_singleton a)⟩

/-- For any coarse space $X$, `coarseLSR X ≤ tildeAsrLSR (asrOfCoarse X)`. -/
theorem coarseLSR_le_tildeAsrLSR_asrOfCoarse (X : Type u) [CoarseSpace X] :
    coarseLSR X ≤ tildeAsrLSR (asrOfCoarse X) := by
  rintro 𝒜 ⟨E, hE, hsub⟩
  let 𝒰 : Set (Set X) := (fun p : X × X ↦ ({p.1, p.2} : Set X)) '' E
  have hctrl : CoarseSpace.IsControlled (tensorRel 𝒰) := by
    refine hE.symm_refl_superset.mono fun ⟨x, y⟩ hxy ↦ ?_
    rcases mem_tensorRel_iff.mp hxy with ⟨_, ⟨⟨u, v⟩, huv, rfl⟩, hx, hy⟩
    change x = u ∨ x = v at hx; change y = u ∨ y = v at hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr huv)
    · exact Or.inr huv
    · exact Or.inl (Or.inl rfl)
  refine ⟨𝒰, isASRUniformlyBounded_asrOfCoarse_of_isControlled hctrl, fun A hA B hB a ha ↦ ?_⟩
  rcases hsub A hA B hB ha with ⟨b, hbB, hba⟩
  exact mem_image_tensorRel_iff.mpr ⟨b, hbB, {b, a}, ⟨(b, a), hba, rfl⟩,
    mem_insert b {a}, mem_insert_of_mem b (mem_singleton a)⟩

/-- For any coarse space $X$, `tildeAsrLSR (asrOfCoarse X) ≤ tildeCoarseLSR X`. -/
theorem tildeAsrLSR_asrOfCoarse_le_tildeCoarseLSR (X : Type u) [CoarseSpace X] :
    tildeAsrLSR (asrOfCoarse X) ≤ tildeCoarseLSR X :=
  (tildeAsrLSR_le_asrLSR (asrOfCoarse X)).trans (le_of_eq (tildeCoarseLSR_eq_asrLSR X).symm)

end CanonicalLSR

/-! ### 3. Boundedness and connectedness in LS.R spaces -/

section BoundednessAndConnectedness
variable {X : Type*}

/-- A subset $B \subseteq X$ is **bounded** in $(X, \mathfrak{C})$ if $B = \emptyset$ or
$\{B, \{x\}\} \in \mathfrak{C}$ for some $x \in X$. -/
@[expose] def IsLSRBounded (ℭ : LargeScaleResemblance X) (B : Set X) : Prop :=
  B = ∅ ∨ ∃ x : X, ({B, {x}} : Set (Set X)) ∈ ℭ
theorem isLSRBounded_def (ℭ : LargeScaleResemblance X) (B : Set X) :
    IsLSRBounded ℭ B ↔ B = ∅ ∨ ∃ x : X, ({B, {x}} : Set (Set X)) ∈ ℭ := Iff.rfl
@[simp, grind =] theorem isLSRBounded_iff {ℭ : LargeScaleResemblance X} {B : Set X} :
    IsLSRBounded ℭ B ↔ B = ∅ ∨ ∃ x : X, ({B, {x}} : Set (Set X)) ∈ ℭ := Iff.rfl
/-- The empty set is bounded in every LS.R space. -/
@[grind .] theorem isLSRBounded_empty (ℭ : LargeScaleResemblance X) : IsLSRBounded ℭ ∅ :=
  Or.inl rfl
/-- Every singleton `{x}` is bounded in every LS.R space. -/
@[grind .] theorem isLSRBounded_singleton (ℭ : LargeScaleResemblance X) (x : X) :
    IsLSRBounded ℭ {x} :=
  Or.inr ⟨x, by
    simpa only [insert_eq_of_mem (mem_singleton ({x} : Set X))] using ℭ.singleton_mem {x}⟩

/-- In `coarseLSR X`, `IsLSRBounded` coincides with `CoarseSpace.IsSmall`. -/
theorem isLSRBounded_coarseLSR_iff_isSmall [CoarseSpace X] {B : Set X} :
    IsLSRBounded (coarseLSR X) B ↔ CoarseSpace.IsSmall B := by
  refine ⟨?_, fun hB ↦ ?_⟩
  · rintro (rfl | ⟨x, E, hE, hsub⟩)
    · exact CoarseSpace.isSmall_empty
    · refine (CoarseSpace.isSmall_def B).mpr ((hE.inv.comp hE).mono fun ⟨b₁, b₂⟩ ⟨hb₁, hb₂⟩ ↦ ?_)
      rcases hsub B (Or.inl rfl) {x} (Or.inr rfl) hb₁ with ⟨u₁, hu₁, hu₁b⟩
      rcases hsub B (Or.inl rfl) {x} (Or.inr rfl) hb₂ with ⟨u₂, hu₂, hu₂b⟩
      rw [mem_singleton_iff.mp hu₁] at hu₁b; rw [mem_singleton_iff.mp hu₂] at hu₂b
      exact ⟨x, hu₁b, hu₂b⟩
  · rcases B.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact isLSRBounded_empty _
    · refine Or.inr ⟨x₀, B ×ˢ B, (CoarseSpace.isSmall_def B).mp hB, fun S hS T hT s hs ↦ ?_⟩
      have hsB : s ∈ B := by
        rcases hS with rfl | hS
        · exact hs
        · rw [mem_singleton_iff.mp hS] at hs; exact mem_singleton_iff.mp hs ▸ hx₀
      rcases hT with rfl | hT
      · exact ⟨x₀, hx₀, hx₀, hsB⟩
      · rw [mem_singleton_iff.mp hT]; exact ⟨x₀, mem_singleton x₀, hx₀, hsB⟩

/-- In `tildeCoarseLSR X`, `IsLSRBounded` coincides with `CoarseSpace.IsSmall`. -/
theorem isLSRBounded_tildeCoarseLSR_iff_isSmall [CoarseSpace X] {B : Set X} :
    IsLSRBounded (tildeCoarseLSR X) B ↔ CoarseSpace.IsSmall B := by
  refine ⟨?_, fun hB ↦ ?_⟩
  · rintro (rfl | ⟨x, hmem⟩)
    · exact CoarseSpace.isSmall_empty
    · rcases hmem B (Or.inl rfl) {x} (Or.inr rfl) with ⟨E, hE, hBx, _⟩
      refine (CoarseSpace.isSmall_def B).mpr ((hE.inv.comp hE).mono fun ⟨b₁, b₂⟩ ⟨hb₁, hb₂⟩ ↦ ?_)
      rcases hBx hb₁ with ⟨u₁, hu₁, hu₁b⟩; rcases hBx hb₂ with ⟨u₂, hu₂, hu₂b⟩
      rw [mem_singleton_iff.mp hu₁] at hu₁b; rw [mem_singleton_iff.mp hu₂] at hu₂b
      exact ⟨x, hu₁b, hu₂b⟩
  · rcases isLSRBounded_coarseLSR_iff_isSmall.mpr hB with rfl | ⟨x, hx⟩
    · exact isLSRBounded_empty _
    · exact Or.inr ⟨x, coarseLSR_le_tildeCoarseLSR X hx⟩

/-- In a coarsely connected coarse space, `IsLSRBounded (coarseLSR X)` coincides with
`CoarseSpace.IsBounded`. -/
theorem isLSRBounded_coarseLSR_iff_isBounded [CoarseSpace X] [CoarseSpace.IsConnected X]
    {B : Set X} : IsLSRBounded (coarseLSR X) B ↔ CoarseSpace.IsBounded B :=
  isLSRBounded_coarseLSR_iff_isSmall.trans CoarseSpace.isBounded_iff_isSmall.symm

/-- On a pseudometric space, `IsLSRBounded (metricLSR X)` coincides with `Bornology.IsBounded`. -/
theorem isLSRBounded_metricLSR_iff [PseudoMetricSpace X] {B : Set X} :
    IsLSRBounded (metricLSR X) B ↔ Bornology.IsBounded B := by
  rw [metricLSR_eq_coarseLSR, @isLSRBounded_coarseLSR_iff_isSmall X
    (CoarseSpace.ofPseudoMetricSpace X), CoarseSpace.isSmall_ofPseudoMetricSpace_iff]

/-- In `asrLSR Λ`, `IsLSRBounded` coincides with `IsASRBounded Λ`. -/
theorem isLSRBounded_asrLSR_iff {Λ : AsymptoticResemblance X} {B : Set X} :
    IsLSRBounded (asrLSR Λ) B ↔ IsASRBounded Λ B := by
  simp only [isLSRBounded_iff, isASRBounded_iff, mem_asrLSR_iff]
  refine or_congr_right (exists_congr fun x ↦ ⟨fun h ↦ h B (Or.inl rfl) {x} (Or.inr rfl),
    fun h S hS T hT ↦ ?_⟩)
  rcases hS with rfl | hS <;> rcases hT with rfl | hT
  · exact Λ.refl _
  · rwa [mem_singleton_iff.mp hT]
  · rw [mem_singleton_iff.mp hS]; exact Λ.symm h
  · rw [mem_singleton_iff.mp hS, mem_singleton_iff.mp hT]

/-- An LS.R space $(X, \mathfrak{C})$ is **connected** if $\{\{x\}, \{y\}\} \in \mathfrak{C}$ for
all $x, y \in X$. -/
@[expose] def IsLSRConnected (ℭ : LargeScaleResemblance X) : Prop :=
  ∀ x y : X, ({{x}, {y}} : Set (Set X)) ∈ ℭ
theorem isLSRConnected_def (ℭ : LargeScaleResemblance X) :
    IsLSRConnected ℭ ↔ ∀ x y : X, ({{x}, {y}} : Set (Set X)) ∈ ℭ := Iff.rfl
@[simp, grind =] theorem isLSRConnected_iff {ℭ : LargeScaleResemblance X} :
    IsLSRConnected ℭ ↔ ∀ x y : X, ({{x}, {y}} : Set (Set X)) ∈ ℭ := Iff.rfl

/-- Connectedness of `coarseLSR X` coincides with `CoarseSpace.IsConnected X`. -/
theorem isLSRConnected_coarseLSR_iff [CoarseSpace X] :
    IsLSRConnected (coarseLSR X) ↔ CoarseSpace.IsConnected X := by
  refine ⟨fun h ↦ CoarseSpace.isConnected_iff.mpr fun x y ↦ ?_, fun h x y ↦ ?_⟩
  · rcases h x y with ⟨E, hE, hsub⟩
    rcases hsub {y} (Or.inr rfl) {x} (Or.inl rfl) (mem_singleton y) with ⟨u, hu, huy⟩
    rw [mem_singleton_iff.mp hu] at huy; exact hE.mono (singleton_subset_iff.mpr huy)
  · have hctrl : CoarseSpace.IsControlled ({(x, y), (y, x)} : SetRel X X) :=
      (CoarseSpace.isControlled_singleton (x, y)).union (CoarseSpace.isControlled_singleton (y, x))
    refine ⟨SetRel.id ∪ {(x, y), (y, x)}, CoarseSpace.isControlled_id.union hctrl,
      fun S hS T hT ↦ ?_⟩
    rcases hS with rfl | hS <;> rcases hT with rfl | hT
    · exact subset_trans (by simp) (SetRel.image_subset_image_left subset_union_left)
    · rw [mem_singleton_iff.mp hT]
      exact singleton_subset_iff.mpr ⟨y, mem_singleton y, Or.inr (Or.inr (mem_singleton _))⟩
    · rw [mem_singleton_iff.mp hS]
      exact singleton_subset_iff.mpr ⟨x, mem_singleton x, Or.inr (Or.inl rfl)⟩
    · rw [mem_singleton_iff.mp hS, mem_singleton_iff.mp hT]
      exact subset_trans (by simp) (SetRel.image_subset_image_left subset_union_left)

/-- Connectedness of `tildeCoarseLSR X` coincides with `CoarseSpace.IsConnected X`. -/
theorem isLSRConnected_tildeCoarseLSR_iff [CoarseSpace X] :
    IsLSRConnected (tildeCoarseLSR X) ↔ CoarseSpace.IsConnected X := by
  refine ⟨fun h ↦ CoarseSpace.isConnected_iff.mpr fun x y ↦ ?_,
    fun h x y ↦ coarseLSR_le_tildeCoarseLSR X (isLSRConnected_coarseLSR_iff.mpr h x y)⟩
  rcases h x y {y} (Or.inr rfl) {x} (Or.inl rfl) with ⟨E, hE, hyx, _⟩
  rcases hyx (mem_singleton y) with ⟨u, hu, huy⟩
  rw [mem_singleton_iff.mp hu] at huy; exact hE.mono (singleton_subset_iff.mpr huy)

/-- Every pseudometric space induces a connected LS.R `metricLSR X`. -/
theorem isLSRConnected_metricLSR (X : Type*) [PseudoMetricSpace X] :
    IsLSRConnected (metricLSR X) := by
  rw [metricLSR_eq_coarseLSR, @isLSRConnected_coarseLSR_iff X (CoarseSpace.ofPseudoMetricSpace X)]
  exact CoarseSpace.isConnected_ofPseudoMetricSpace X

/-- Connectedness of `asrLSR Λ` coincides with `IsASRConnected Λ`. -/
theorem isLSRConnected_asrLSR_iff {Λ : AsymptoticResemblance X} :
    IsLSRConnected (asrLSR Λ) ↔ IsASRConnected Λ := by
  simp only [isLSRConnected_iff, isASRConnected_iff, mem_asrLSR_iff]
  refine forall₂_congr fun x y ↦ ⟨fun h ↦ h {x} (Or.inl rfl) {y} (Or.inr rfl), fun h S hS T hT ↦ ?_⟩
  rcases hS with rfl | hS <;> rcases hT with rfl | hT
  · exact Λ.refl {x}
  · rwa [mem_singleton_iff.mp hT]
  · rw [mem_singleton_iff.mp hS]; exact Λ.symm h
  · rw [mem_singleton_iff.mp hS, mem_singleton_iff.mp hT]

/-- In a connected LS.R space, the union of two bounded subsets is bounded (Lemma 3.12). -/
theorem IsLSRBounded.union {ℭ : LargeScaleResemblance X} (hconn : IsLSRConnected ℭ)
    {B₁ B₂ : Set X} (hB₁ : IsLSRBounded ℭ B₁) (hB₂ : IsLSRBounded ℭ B₂) :
    IsLSRBounded ℭ (B₁ ∪ B₂) := by
  rcases hB₁ with rfl | ⟨x, hx⟩
  · rwa [empty_union]
  · rcases hB₂ with rfl | ⟨y, hy⟩
    · rw [union_empty]; exact Or.inr ⟨x, hx⟩
    · have h𝒜 : ({B₁, {x}} ∪ {{x}, {y}} : Set (Set X)) ∈ ℭ :=
        ℭ.union_mem_of_inter_nonempty hx (hconn x y)
          ⟨{x}, mem_insert_of_mem B₁ (mem_singleton {x}), mem_insert {x} {{y}}⟩
      have hℬ : ({B₂, {y}} ∪ {{x}, {y}} : Set (Set X)) ∈ ℭ :=
        ℭ.union_mem_of_inter_nonempty hy (hconn x y)
          ⟨{y}, mem_insert_of_mem B₂ (mem_singleton {y}), mem_insert_of_mem {x} (mem_singleton {y})⟩
      have hjoin : familyJoin ({B₁, {x}} ∪ {{x}, {y}}) ({B₂, {y}} ∪ {{x}, {y}}) ∈ ℭ :=
        ℭ.familyJoin_mem h𝒜 hℬ
      refine Or.inr ⟨x, ℭ.subset_mem hjoin fun S hS ↦ ?_⟩
      rcases mem_insert_iff.mp hS with rfl | hSx
      · exact ⟨B₁, Or.inl (Or.inl rfl), B₂, Or.inl (Or.inl rfl), rfl⟩
      · rw [mem_singleton_iff.mp hSx]
        exact ⟨{x}, Or.inr (Or.inl rfl), {x}, Or.inr (Or.inl rfl), (union_self {x}).symm⟩

/-- If $L \subseteq X$ is unbounded and $L, L' \in \mathcal{A}$ for some $\mathcal{A} \in
\mathfrak{C}$, then $L'$ is also unbounded (Lemma 3.13). -/
theorem not_isLSRBounded_of_mem_of_not_isLSRBounded {ℭ : LargeScaleResemblance X}
    {𝒜 : Set (Set X)} {L L' : Set X} (hL : ¬ IsLSRBounded ℭ L) (h𝒜 : 𝒜 ∈ ℭ) (hL𝒜 : L ∈ 𝒜)
    (hL'𝒜 : L' ∈ 𝒜) : ¬ IsLSRBounded ℭ L' := by
  rintro (rfl | ⟨x, hx⟩)
  · obtain ⟨x, hxL⟩ := L.eq_empty_or_nonempty.resolve_left fun hLe ↦ hL (hLe ▸ isLSRBounded_empty ℭ)
    have hpair : ({L, ∅} : Set (Set X)) ∈ ℭ :=
      ℭ.subset_mem h𝒜 (insert_subset_iff.mpr ⟨hL𝒜, singleton_subset_iff.mpr hL'𝒜⟩)
    have hjoin : familyJoin ({L, ∅} : Set (Set X)) {{x}} ∈ ℭ :=
      ℭ.familyJoin_mem hpair (ℭ.singleton_mem {x})
    refine hL (Or.inr ⟨x, ℭ.subset_mem hjoin fun S hS ↦ ?_⟩)
    rcases mem_insert_iff.mp hS with rfl | hSx
    · exact ⟨S, Or.inl rfl, {x}, rfl,
        (union_eq_self_of_subset_right (singleton_subset_iff.mpr hxL)).symm⟩
    · rw [mem_singleton_iff.mp hSx]
      exact ⟨∅, Or.inr rfl, {x}, rfl, (empty_union {x}).symm⟩
  · have hunion : 𝒜 ∪ {L', {x}} ∈ ℭ :=
      ℭ.union_mem_of_inter_nonempty h𝒜 hx ⟨L', hL'𝒜, mem_insert L' {{x}}⟩
    refine hL (Or.inr ⟨x, ℭ.subset_mem hunion ?_⟩)
    exact insert_subset_iff.mpr ⟨Or.inl hL𝒜, singleton_subset_iff.mpr (Or.inr (Or.inr rfl))⟩

end BoundednessAndConnectedness

/-! ### 4. LS.R mappings, equivalences, and metric/coarse/AS.R functors -/

section MorphismsAndEquivalences
variable {X Y Z : Type*}

/-- Pushforward family $f(\mathcal{A}) = \{f(A) \mid A \in \mathcal{A}\}$ of a subset family
$\mathcal{A} \subseteq \mathcal{P}(X)$ along $f : X \to Y$. -/
@[expose] def imageFamily (f : X → Y) (𝒜 : Set (Set X)) : Set (Set Y) := (Set.image f) '' 𝒜
theorem imageFamily_def (f : X → Y) (𝒜 : Set (Set X)) :
    imageFamily f 𝒜 = (Set.image f) '' 𝒜 := rfl
@[simp, grind =] theorem mem_imageFamily_iff {f : X → Y} {𝒜 : Set (Set X)} {B : Set Y} :
    B ∈ imageFamily f 𝒜 ↔ ∃ A ∈ 𝒜, f '' A = B := Iff.rfl
@[simp] theorem imageFamily_id (𝒜 : Set (Set X)) : imageFamily id 𝒜 = 𝒜 := by ext B; simp
theorem imageFamily_comp (g : Y → Z) (f : X → Y) (𝒜 : Set (Set X)) :
    imageFamily (g ∘ f) 𝒜 = imageFamily g (imageFamily f 𝒜) := by
  ext C; simp only [mem_imageFamily_iff, Set.image_comp]
  exact ⟨fun ⟨A, hA, hC⟩ ↦ ⟨f '' A, ⟨A, hA, rfl⟩, hC⟩,
    fun ⟨_, ⟨A, hA, rfl⟩, hC⟩ ↦ ⟨A, hA, hC⟩⟩
theorem imageFamily_union (f : X → Y) (𝒜 ℬ : Set (Set X)) :
    imageFamily f (𝒜 ∪ ℬ) = imageFamily f 𝒜 ∪ imageFamily f ℬ := Set.image_union _ 𝒜 ℬ
@[simp] theorem imageFamily_singleton (f : X → Y) (A : Set X) :
    imageFamily f {A} = {f '' A} := Set.image_singleton
@[simp] theorem imageFamily_empty (f : X → Y) : imageFamily f ∅ = ∅ := Set.image_empty _

/-- A map $f : X \to Y$ is a **large scale resemblance mapping** (LS.R mapping) from `ℭ₁` to
`ℭ₂` if preimages of `ℭ₂`-bounded sets are `ℭ₁`-bounded and `imageFamily f` maps `ℭ₁` into
`ℭ₂`. -/
@[expose] def IsLSRMap (ℭ₁ : LargeScaleResemblance X) (ℭ₂ : LargeScaleResemblance Y)
    (f : X → Y) : Prop :=
  (∀ ⦃B : Set Y⦄, IsLSRBounded ℭ₂ B → IsLSRBounded ℭ₁ (f ⁻¹' B)) ∧
    ∀ ⦃𝒜 : Set (Set X)⦄, 𝒜 ∈ ℭ₁ → imageFamily f 𝒜 ∈ ℭ₂
theorem isLSRMap_def (ℭ₁ : LargeScaleResemblance X) (ℭ₂ : LargeScaleResemblance Y) (f : X → Y) :
    IsLSRMap ℭ₁ ℭ₂ f ↔
      (∀ ⦃B : Set Y⦄, IsLSRBounded ℭ₂ B → IsLSRBounded ℭ₁ (f ⁻¹' B)) ∧
        ∀ ⦃𝒜 : Set (Set X)⦄, 𝒜 ∈ ℭ₁ → imageFamily f 𝒜 ∈ ℭ₂ := Iff.rfl
@[simp, grind =] theorem isLSRMap_iff {ℭ₁ : LargeScaleResemblance X}
    {ℭ₂ : LargeScaleResemblance Y} {f : X → Y} :
    IsLSRMap ℭ₁ ℭ₂ f ↔
      (∀ ⦃B : Set Y⦄, IsLSRBounded ℭ₂ B → IsLSRBounded ℭ₁ (f ⁻¹' B)) ∧
        ∀ ⦃𝒜 : Set (Set X)⦄, 𝒜 ∈ ℭ₁ → imageFamily f 𝒜 ∈ ℭ₂ := Iff.rfl
/-- The identity map on any LS.R space is an LS.R mapping. -/
protected theorem IsLSRMap.id {ℭ : LargeScaleResemblance X} : IsLSRMap ℭ ℭ id :=
  ⟨fun _ hB ↦ hB, fun _ h𝒜 ↦ by simpa only [imageFamily_id] using h𝒜⟩
/-- Composition of LS.R mappings is an LS.R mapping. -/
protected theorem IsLSRMap.comp {ℭ₁ : LargeScaleResemblance X} {ℭ₂ : LargeScaleResemblance Y}
    {ℭ₃ : LargeScaleResemblance Z} {g : Y → Z} {f : X → Y} (hg : IsLSRMap ℭ₂ ℭ₃ g)
    (hf : IsLSRMap ℭ₁ ℭ₂ f) : IsLSRMap ℭ₁ ℭ₃ (g ∘ f) :=
  ⟨fun _ hB ↦ hf.1 (hg.1 hB), fun _ h𝒜 ↦ by simpa only [imageFamily_comp] using hg.2 (hf.2 h𝒜)⟩

/-- Predicate asserting that $g : Y \to X$ is a **large scale inverse** of $f : X \to Y$ between
`ℭ₁` and `ℭ₂`. -/
@[expose] def IsLSRInverse (ℭ₁ : LargeScaleResemblance X) (ℭ₂ : LargeScaleResemblance Y) (f : X → Y)
    (g : Y → X) : Prop :=
  IsLSRMap ℭ₂ ℭ₁ g ∧
    (∀ 𝒜 : Set (Set X), imageFamily (g ∘ f) 𝒜 ∈ ℭ₁ → imageFamily (g ∘ f) 𝒜 ∪ 𝒜 ∈ ℭ₁) ∧
    ∀ ℬ : Set (Set Y), imageFamily (f ∘ g) ℬ ∈ ℭ₂ → imageFamily (f ∘ g) ℬ ∪ ℬ ∈ ℭ₂
theorem isLSRInverse_def (ℭ₁ : LargeScaleResemblance X) (ℭ₂ : LargeScaleResemblance Y) (f : X → Y)
    (g : Y → X) :
    IsLSRInverse ℭ₁ ℭ₂ f g ↔
      IsLSRMap ℭ₂ ℭ₁ g ∧
        (∀ 𝒜 : Set (Set X), imageFamily (g ∘ f) 𝒜 ∈ ℭ₁ → imageFamily (g ∘ f) 𝒜 ∪ 𝒜 ∈ ℭ₁) ∧
        ∀ ℬ : Set (Set Y), imageFamily (f ∘ g) ℬ ∈ ℭ₂ → imageFamily (f ∘ g) ℬ ∪ ℬ ∈ ℭ₂ := Iff.rfl
@[simp, grind =] theorem isLSRInverse_iff {ℭ₁ : LargeScaleResemblance X}
    {ℭ₂ : LargeScaleResemblance Y} {f : X → Y} {g : Y → X} :
    IsLSRInverse ℭ₁ ℭ₂ f g ↔
      IsLSRMap ℭ₂ ℭ₁ g ∧
        (∀ 𝒜 : Set (Set X), imageFamily (g ∘ f) 𝒜 ∈ ℭ₁ → imageFamily (g ∘ f) 𝒜 ∪ 𝒜 ∈ ℭ₁) ∧
        ∀ ℬ : Set (Set Y), imageFamily (f ∘ g) ℬ ∈ ℭ₂ → imageFamily (f ∘ g) ℬ ∪ ℬ ∈ ℭ₂ := Iff.rfl
/-- Symmetry of `IsLSRInverse` when `f` is an LS.R mapping. -/
theorem IsLSRInverse.symm {ℭ₁ : LargeScaleResemblance X} {ℭ₂ : LargeScaleResemblance Y}
    {f : X → Y} {g : Y → X} (hf : IsLSRMap ℭ₁ ℭ₂ f) (hg : IsLSRInverse ℭ₁ ℭ₂ f g) :
    IsLSRInverse ℭ₂ ℭ₁ g f := ⟨hf, hg.2.2, hg.2.1⟩

/-- If `g` is an LS.R inverse of `f` and `imageFamily (f ∘ g) ℬ ∈ ℭ₂`, then `ℬ ∈ ℭ₂`
(Lemma 3.15(i)). -/
theorem IsLSRInverse.mem_of_imageFamily_comp_right {ℭ₁ : LargeScaleResemblance X}
    {ℭ₂ : LargeScaleResemblance Y} {f : X → Y} {g : Y → X} (hg : IsLSRInverse ℭ₁ ℭ₂ f g)
    {ℬ : Set (Set Y)} (h : imageFamily (f ∘ g) ℬ ∈ ℭ₂) : ℬ ∈ ℭ₂ :=
  ℭ₂.subset_mem (hg.2.2 ℬ h) subset_union_right
/-- If `g` is an LS.R inverse of `f` and `imageFamily (g ∘ f) 𝒜 ∈ ℭ₁`, then `𝒜 ∈ ℭ₁`
(Lemma 3.15(i)). -/
theorem IsLSRInverse.mem_of_imageFamily_comp_left {ℭ₁ : LargeScaleResemblance X}
    {ℭ₂ : LargeScaleResemblance Y} {f : X → Y} {g : Y → X} (hg : IsLSRInverse ℭ₁ ℭ₂ f g)
    {𝒜 : Set (Set X)} (h : imageFamily (g ∘ f) 𝒜 ∈ ℭ₁) : 𝒜 ∈ ℭ₁ :=
  ℭ₁.subset_mem (hg.2.1 𝒜 h) subset_union_right
/-- If `f` is an LS.R mapping with LS.R inverse `g` and `ℬ ∈ ℭ₂`, then
`imageFamily (f ∘ g) ℬ ∪ ℬ ∈ ℭ₂` (Lemma 3.15(ii)). -/
theorem IsLSRInverse.imageFamily_comp_union_mem_right {ℭ₁ : LargeScaleResemblance X}
    {ℭ₂ : LargeScaleResemblance Y} {f : X → Y} {g : Y → X} (hf : IsLSRMap ℭ₁ ℭ₂ f)
    (hg : IsLSRInverse ℭ₁ ℭ₂ f g) {ℬ : Set (Set Y)} (hℬ : ℬ ∈ ℭ₂) :
    imageFamily (f ∘ g) ℬ ∪ ℬ ∈ ℭ₂ :=
  hg.2.2 ℬ (by rw [imageFamily_comp]; exact hf.2 (hg.1.2 hℬ))
/-- If `f` is an LS.R mapping with LS.R inverse `g` and `𝒜 ∈ ℭ₁`, then
`imageFamily (g ∘ f) 𝒜 ∪ 𝒜 ∈ ℭ₁` (Lemma 3.15(ii)). -/
theorem IsLSRInverse.imageFamily_comp_union_mem_left {ℭ₁ : LargeScaleResemblance X}
    {ℭ₂ : LargeScaleResemblance Y} {f : X → Y} {g : Y → X} (hf : IsLSRMap ℭ₁ ℭ₂ f)
    (hg : IsLSRInverse ℭ₁ ℭ₂ f g) {𝒜 : Set (Set X)} (h𝒜 : 𝒜 ∈ ℭ₁) :
    imageFamily (g ∘ f) 𝒜 ∪ 𝒜 ∈ ℭ₁ :=
  hg.2.1 𝒜 (by rw [imageFamily_comp]; exact hg.1.2 (hf.2 h𝒜))

/-- A map $f : X \to Y$ is a **large scale equivalence** between `ℭ₁` and `ℭ₂` if it is an LS.R
mapping admitting a large scale inverse. -/
@[expose] def IsLSREquiv (ℭ₁ : LargeScaleResemblance X) (ℭ₂ : LargeScaleResemblance Y)
    (f : X → Y) : Prop :=
  IsLSRMap ℭ₁ ℭ₂ f ∧ ∃ g : Y → X, IsLSRInverse ℭ₁ ℭ₂ f g
theorem isLSREquiv_def (ℭ₁ : LargeScaleResemblance X) (ℭ₂ : LargeScaleResemblance Y) (f : X → Y) :
    IsLSREquiv ℭ₁ ℭ₂ f ↔ IsLSRMap ℭ₁ ℭ₂ f ∧ ∃ g : Y → X, IsLSRInverse ℭ₁ ℭ₂ f g := Iff.rfl
@[simp, grind =] theorem isLSREquiv_iff {ℭ₁ : LargeScaleResemblance X}
    {ℭ₂ : LargeScaleResemblance Y} {f : X → Y} :
    IsLSREquiv ℭ₁ ℭ₂ f ↔ IsLSRMap ℭ₁ ℭ₂ f ∧ ∃ g : Y → X, IsLSRInverse ℭ₁ ℭ₂ f g := Iff.rfl
/-- The identity map on any LS.R space is a large scale equivalence. -/
protected theorem IsLSREquiv.id {ℭ : LargeScaleResemblance X} : IsLSREquiv ℭ ℭ id :=
  ⟨.id, id, .id,
    fun 𝒜 h𝒜 ↦ by simpa only [Function.comp_id, imageFamily_id, union_self] using h𝒜,
    fun ℬ hℬ ↦ by simpa only [Function.comp_id, imageFamily_id, union_self] using hℬ⟩
/-- If `f` is an LS.R mapping and `g` is an LS.R inverse of `f`, then `g` is a large scale
equivalence from `ℭ₂` to `ℭ₁`. -/
theorem IsLSREquiv.symm_of_isLSRInverse {ℭ₁ : LargeScaleResemblance X}
    {ℭ₂ : LargeScaleResemblance Y} {f : X → Y} {g : Y → X} (hf : IsLSRMap ℭ₁ ℭ₂ f)
    (hg : IsLSRInverse ℭ₁ ℭ₂ f g) : IsLSREquiv ℭ₂ ℭ₁ g := ⟨hg.1, f, hg.symm hf⟩

private lemma isLSREquiv_comp_aux {A B C : Type*} {ℭA : LargeScaleResemblance A}
    {ℭB : LargeScaleResemblance B} {f : A → B} {f' : B → A} {g : B → C} {g' : C → B}
    (hfm : IsLSRMap ℭA ℭB f) (hf'm : IsLSRMap ℭB ℭA f')
    (hff' : ∀ 𝒜 : Set (Set A), imageFamily (f' ∘ f) 𝒜 ∈ ℭA → imageFamily (f' ∘ f) 𝒜 ∪ 𝒜 ∈ ℭA)
    (hf'f : ∀ ℬ : Set (Set B), imageFamily (f ∘ f') ℬ ∈ ℭB → imageFamily (f ∘ f') ℬ ∪ ℬ ∈ ℭB)
    (hgg' : ∀ ℬ : Set (Set B), imageFamily (g' ∘ g) ℬ ∈ ℭB → imageFamily (g' ∘ g) ℬ ∪ ℬ ∈ ℭB)
    (𝒜 : Set (Set A)) (h𝒜 : imageFamily ((f' ∘ g') ∘ g ∘ f) 𝒜 ∈ ℭA) :
    imageFamily ((f' ∘ g') ∘ g ∘ f) 𝒜 ∪ 𝒜 ∈ ℭA := by
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · simp only [imageFamily_empty, union_empty]; exact ℭA.empty_mem
  · have hstep₁ : imageFamily (f ∘ f') (imageFamily (g' ∘ g) (imageFamily f 𝒜)) ∈ ℭB := by
      have heq : imageFamily (f ∘ f') (imageFamily (g' ∘ g) (imageFamily f 𝒜)) =
          imageFamily f (imageFamily ((f' ∘ g') ∘ g ∘ f) 𝒜) := by
        simp only [← imageFamily_comp]; rfl
      rw [heq]; exact hfm.2 h𝒜
    have hstep₂ : imageFamily (g' ∘ g) (imageFamily f 𝒜) ∈ ℭB :=
      ℭB.subset_mem (hf'f _ hstep₁) subset_union_right
    have hstep₃ : imageFamily (g' ∘ g) (imageFamily f 𝒜) ∪ imageFamily f 𝒜 ∈ ℭB :=
      hgg' (imageFamily f 𝒜) hstep₂
    have hstep₄ : imageFamily ((f' ∘ g') ∘ g ∘ f) 𝒜 ∪ imageFamily (f' ∘ f) 𝒜 ∈ ℭA := by
      have himg := hf'm.2 hstep₃
      rwa [imageFamily_union, ← imageFamily_comp, ← imageFamily_comp, ← imageFamily_comp] at himg
    have hff'𝒜 : imageFamily (f' ∘ f) 𝒜 ∪ 𝒜 ∈ ℭA :=
      hff' 𝒜 (ℭA.subset_mem hstep₄ subset_union_right)
    have hunion : (imageFamily ((f' ∘ g') ∘ g ∘ f) 𝒜 ∪ imageFamily (f' ∘ f) 𝒜) ∪
        (imageFamily (f' ∘ f) 𝒜 ∪ 𝒜) ∈ ℭA :=
      ℭA.union_mem_of_inter_nonempty hstep₄ hff'𝒜
        ⟨(f' ∘ f) '' A₀, Or.inr ⟨A₀, hA₀, rfl⟩, Or.inl ⟨A₀, hA₀, rfl⟩⟩
    exact ℭA.subset_mem hunion (union_subset (subset_union_left.trans subset_union_left)
      (subset_union_right.trans subset_union_right))

/-- Composition of large scale equivalences is a large scale equivalence. -/
protected theorem IsLSREquiv.comp {ℭ₁ : LargeScaleResemblance X} {ℭ₂ : LargeScaleResemblance Y}
    {ℭ₃ : LargeScaleResemblance Z} {g : Y → Z} {f : X → Y} (hg : IsLSREquiv ℭ₂ ℭ₃ g)
    (hf : IsLSREquiv ℭ₁ ℭ₂ f) : IsLSREquiv ℭ₁ ℭ₃ (g ∘ f) := by
  rcases hf with ⟨hfm, f', hf'inv⟩; rcases hg with ⟨hgm, g', hg'inv⟩
  refine ⟨hgm.comp hfm, f' ∘ g', hf'inv.1.comp hg'inv.1,
    isLSREquiv_comp_aux hfm hf'inv.1 hf'inv.2.1 hf'inv.2.2 hg'inv.2.1, fun 𝒞 h𝒞 ↦ ?_⟩
  simpa only [Function.comp_assoc] using
    isLSREquiv_comp_aux hg'inv.1 hgm hg'inv.2.2 hg'inv.2.1 hf'inv.2.2 𝒞 h𝒞

/-- Two LS.R spaces `(X, ℭ₁)` and `(Y, ℭ₂)` are **large scale equivalent** if there exists a large
scale equivalence $f : X \to Y$. -/
@[expose] def AreLSREquivalent (ℭ₁ : LargeScaleResemblance X)
    (ℭ₂ : LargeScaleResemblance Y) : Prop :=
  ∃ f : X → Y, IsLSREquiv ℭ₁ ℭ₂ f
theorem areLSREquivalent_def (ℭ₁ : LargeScaleResemblance X) (ℭ₂ : LargeScaleResemblance Y) :
    AreLSREquivalent ℭ₁ ℭ₂ ↔ ∃ f : X → Y, IsLSREquiv ℭ₁ ℭ₂ f := Iff.rfl
@[simp, grind =] theorem areLSREquivalent_iff {ℭ₁ : LargeScaleResemblance X}
    {ℭ₂ : LargeScaleResemblance Y} :
    AreLSREquivalent ℭ₁ ℭ₂ ↔ ∃ f : X → Y, IsLSREquiv ℭ₁ ℭ₂ f := Iff.rfl
@[refl] theorem AreLSREquivalent.refl (ℭ : LargeScaleResemblance X) : AreLSREquivalent ℭ ℭ :=
  ⟨id, .id⟩
@[symm] theorem AreLSREquivalent.symm {ℭ₁ : LargeScaleResemblance X}
    {ℭ₂ : LargeScaleResemblance Y} (h : AreLSREquivalent ℭ₁ ℭ₂) : AreLSREquivalent ℭ₂ ℭ₁ :=
  let ⟨_, hfm, g, hg⟩ := h; ⟨g, IsLSREquiv.symm_of_isLSRInverse hfm hg⟩
@[trans] theorem AreLSREquivalent.trans {ℭ₁ : LargeScaleResemblance X}
    {ℭ₂ : LargeScaleResemblance Y} {ℭ₃ : LargeScaleResemblance Z}
    (h₁₂ : AreLSREquivalent ℭ₁ ℭ₂) (h₂₃ : AreLSREquivalent ℭ₂ ℭ₃) : AreLSREquivalent ℭ₁ ℭ₃ :=
  let ⟨f, hf⟩ := h₁₂; let ⟨g, hg⟩ := h₂₃; ⟨g ∘ f, hg.comp hf⟩

/-- Every bornologous map between arbitrary coarse spaces whose preimage preserves
`CoarseSpace.IsSmall` ($B \times B \in \mathcal{E}$, Roe Definition 2.15) is an LS.R mapping from
`coarseLSR X` to `coarseLSR Y`, without connectedness assumptions. -/
theorem isLSRMap_coarseLSR_of_isBornologous_of_preimage_isSmall [CoarseSpace X] [CoarseSpace Y]
    {f : X → Y} (hborn : CoarseSpace.IsBornologous f)
    (hprop : ∀ ⦃B : Set Y⦄, CoarseSpace.IsSmall B → CoarseSpace.IsSmall (f ⁻¹' B)) :
    IsLSRMap (coarseLSR X) (coarseLSR Y) f := by
  refine ⟨fun B hB ↦ isLSRBounded_coarseLSR_iff_isSmall.mpr
      (hprop (isLSRBounded_coarseLSR_iff_isSmall.mp hB)),
    fun 𝒜 ⟨E, hE, hsub⟩ ↦ ⟨Prod.map f f '' E, hborn.image_isControlled hE, ?_⟩⟩
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ _ ⟨a, ha, rfl⟩
  rcases hsub A hA B hB ha with ⟨b, hb, hba⟩
  exact ⟨f b, mem_image_of_mem f hb, (b, a), hba, rfl⟩

/-- Every bornologous map between arbitrary coarse spaces whose preimage preserves
`CoarseSpace.IsSmall` ($B \times B \in \mathcal{E}$, Roe Definition 2.15) is an LS.R mapping from
`tildeCoarseLSR X` to `tildeCoarseLSR Y`, without connectedness assumptions. -/
theorem isLSRMap_tildeCoarseLSR_of_isBornologous_of_preimage_isSmall [CoarseSpace X]
    [CoarseSpace Y] {f : X → Y} (hborn : CoarseSpace.IsBornologous f)
    (hprop : ∀ ⦃B : Set Y⦄, CoarseSpace.IsSmall B → CoarseSpace.IsSmall (f ⁻¹' B)) :
    IsLSRMap (tildeCoarseLSR X) (tildeCoarseLSR Y) f := by
  refine ⟨fun B hB ↦ isLSRBounded_tildeCoarseLSR_iff_isSmall.mpr
      (hprop (isLSRBounded_tildeCoarseLSR_iff_isSmall.mp hB)), fun 𝒜 h𝒜 ↦ ?_⟩
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  rcases h𝒜 A hA B hB with ⟨E, hE, hAB, hBA⟩
  refine ⟨Prod.map f f '' E, hborn.image_isControlled hE, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; rcases hAB ha with ⟨b, hb, hba⟩
    exact ⟨f b, mem_image_of_mem f hb, (b, a), hba, rfl⟩
  · rintro _ ⟨b, hb, rfl⟩; rcases hBA hb with ⟨a, ha, hab⟩
    exact ⟨f a, mem_image_of_mem f ha, (a, b), hab, rfl⟩

/-- Every `CoarseSpace.IsCoarseMap` from a coarsely connected coarse space $X$ to a coarse space
$Y$ is an LS.R mapping from `coarseLSR X` to `coarseLSR Y`. -/
theorem isLSRMap_coarseLSR_of_isCoarseMap [CoarseSpace X] [CoarseSpace.IsConnected X]
    [CoarseSpace Y] {f : X → Y} (hf : CoarseSpace.IsCoarseMap f) :
    IsLSRMap (coarseLSR X) (coarseLSR Y) f :=
  isLSRMap_coarseLSR_of_isBornologous_of_preimage_isSmall hf.isBornologous fun _ hB ↦
    CoarseSpace.isBounded_iff_isSmall.mp (hf.isCoarselyProper hB.isBounded)

/-- Every `CoarseSpace.IsCoarseMap` from a coarsely connected coarse space $X$ to a coarse space
$Y$ is an LS.R mapping from `tildeCoarseLSR X` to `tildeCoarseLSR Y`. -/
theorem isLSRMap_tildeCoarseLSR_of_isCoarseMap [CoarseSpace X] [CoarseSpace.IsConnected X]
    [CoarseSpace Y] {f : X → Y} (hf : CoarseSpace.IsCoarseMap f) :
    IsLSRMap (tildeCoarseLSR X) (tildeCoarseLSR Y) f :=
  isLSRMap_tildeCoarseLSR_of_isBornologous_of_preimage_isSmall hf.isBornologous fun _ hB ↦
    CoarseSpace.isBounded_iff_isSmall.mp (hf.isCoarselyProper hB.isBounded)

/-- Between pseudometric spaces, `IsLSRMap (metricLSR X) (metricLSR Y) f` coincides with
`CoarseSpace.IsCoarseMap f` for the induced metric coarse structures. -/
theorem isLSRMap_metricLSR_iff_isCoarseMap [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} :
    IsLSRMap (metricLSR X) (metricLSR Y) f ↔
      @CoarseSpace.IsCoarseMap X Y (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace Y) f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · refine (@CoarseSpace.isCoarseMap_iff X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) f).mpr ⟨?_, ?_⟩
    · refine CoarseSpace.isBornologous_ofPseudoMetricSpace_iff.mpr fun R hR ↦ ?_
      classical
      by_contra! hunb
      choose u v huv_le hfuv_gt using fun n : ℕ ↦ hunb n (Nat.cast_nonneg n)
      have hI : ∀ I : Set ℕ, Metric.hausdorffEDist ((f ∘ u) '' I) ((f ∘ v) '' I) < ⊤ := fun I ↦ by
        have h𝒜 : ({u '' I, v '' I} : Set (Set X)) ∈ metricLSR X := by
          refine mem_metricLSR_iff.mpr ⟨R + 1, by positivity, fun A hA B hB ↦ ?_⟩
          have hdist : Metric.hausdorffEDist (u '' I) (v '' I) ≤ ENNReal.ofReal (R + 1) :=
            Metric.hausdorffEDist_le_of_mem_edist
              (by rintro _ ⟨i, hi, rfl⟩; exact ⟨v i, ⟨i, hi, rfl⟩,
                edist_dist (u i) (v i) ▸ ENNReal.ofReal_le_ofReal ((huv_le i).trans (by linarith))⟩)
              (by rintro _ ⟨i, hi, rfl⟩; exact ⟨u i, ⟨i, hi, rfl⟩,
                edist_dist (v i) (u i) ▸ ENNReal.ofReal_le_ofReal
                  ((dist_comm (v i) (u i) ▸ huv_le i).trans (by linarith))⟩)
          rcases mem_insert_iff.mp hA with rfl | hA' <;>
            rcases mem_insert_iff.mp hB with rfl | hB'
          · simp only [Metric.hausdorffEDist_self, zero_le]
          · rwa [mem_singleton_iff.mp hB']
          · rw [mem_singleton_iff.mp hA', Metric.hausdorffEDist_comm]; exact hdist
          · rw [mem_singleton_iff.mp hA', mem_singleton_iff.mp hB']
            simp only [Metric.hausdorffEDist_self, zero_le]
        rcases mem_metricLSR_iff.mp (hf.2 h𝒜) with ⟨k, _, hk⟩
        have hle := hk ((f ∘ u) '' I)
          (mem_imageFamily_iff.mpr ⟨u '' I, Or.inl rfl, (image_comp f u I).symm⟩)
          ((f ∘ v) '' I) (mem_imageFamily_iff.mpr ⟨v '' I, Or.inr rfl, (image_comp f v I).symm⟩)
        exact hle.trans_lt ENNReal.ofReal_lt_top
      obtain ⟨S, _, hS⟩ := exists_dist_le_of_forall_hausdorffEDist_lt_top hI
      have hS_ceil : dist (f (u ⌈S⌉₊)) (f (v ⌈S⌉₊)) ≤ S := hS ⌈S⌉₊
      linarith [hfuv_gt ⌈S⌉₊, Nat.le_ceil S]
    · exact CoarseSpace.isCoarselyProper_ofPseudoMetricSpace_iff.mpr fun B hB ↦
        isLSRBounded_metricLSR_iff.mp (hf.1 (isLSRBounded_metricLSR_iff.mpr hB))
  · rw [metricLSR_eq_coarseLSR X, metricLSR_eq_coarseLSR Y]
    exact @isLSRMap_coarseLSR_of_isCoarseMap X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.isConnected_ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace Y) f hf

private lemma coarseLSR_imageFamily_union_mem_of_isCoarselyClose [CoarseSpace X] {h : X → X}
    (hh : CoarseSpace.IsCoarselyClose h id) {𝒜 : Set (Set X)}
    (h𝒜 : imageFamily h 𝒜 ∈ coarseLSR X) : imageFamily h 𝒜 ∪ 𝒜 ∈ coarseLSR X := by
  rcases mem_coarseLSR_iff.mp h𝒜 with ⟨E, hE, hsub⟩
  let F : SetRel X X := Set.range fun x : X ↦ (h x, x)
  have hF : CoarseSpace.IsControlled F := hh.isControlled_range
  let G : SetRel X X := SetRel.id ∪ E ∪ (F.inv ○ E) ∪ (E ○ F) ∪ ((F.inv ○ E) ○ F)
  have hG : CoarseSpace.IsControlled G :=
    (((CoarseSpace.isControlled_id.union hE).union (hF.inv.comp hE)).union (hE.comp hF)).union
      ((hF.inv.comp hE).comp hF)
  refine ⟨G, hG, fun S hS T hT s hs ↦ ?_⟩
  rcases hS with ⟨A₁, hA₁, rfl⟩ | hS𝒜 <;> rcases hT with ⟨A₂, hA₂, rfl⟩ | hT𝒜
  · rcases hsub (h '' A₁) ⟨A₁, hA₁, rfl⟩ (h '' A₂) ⟨A₂, hA₂, rfl⟩ hs with ⟨t, ht, hts⟩
    exact ⟨t, ht, Or.inl (Or.inl (Or.inl (Or.inr hts)))⟩
  · rcases hsub (h '' A₁) ⟨A₁, hA₁, rfl⟩ (h '' T) ⟨T, hT𝒜, rfl⟩ hs with ⟨_, ⟨t, ht, rfl⟩, hts⟩
    exact ⟨t, ht, Or.inl (Or.inl (Or.inr ⟨h t, ⟨t, rfl⟩, hts⟩))⟩
  · rcases hsub (h '' S) ⟨S, hS𝒜, rfl⟩ (h '' A₂) ⟨A₂, hA₂, rfl⟩ (mem_image_of_mem h hs) with
      ⟨y, hy, hys⟩
    exact ⟨y, hy, Or.inl (Or.inr ⟨h s, hys, ⟨s, rfl⟩⟩)⟩
  · rcases hsub (h '' S) ⟨S, hS𝒜, rfl⟩ (h '' T) ⟨T, hT𝒜, rfl⟩ (mem_image_of_mem h hs) with
      ⟨_, ⟨t, ht, rfl⟩, hts⟩
    exact ⟨t, ht, Or.inr ⟨h s, ⟨h t, ⟨t, rfl⟩, hts⟩, ⟨s, rfl⟩⟩⟩

private lemma isCoarselyClose_id_of_metricLSR_union {W : Type*} [PseudoMetricSpace W]
    {h : W → W}
    (hh : ∀ (I : Set ℕ) (u : ℕ → W), imageFamily h {u '' I} ∪ {u '' I} ∈ metricLSR W) :
    @CoarseSpace.IsCoarselyClose W W (CoarseSpace.ofPseudoMetricSpace W) h id := by
  rw [CoarseSpace.isCoarselyClose_ofPseudoMetricSpace_iff]
  classical
  by_contra! hunb
  choose u hu_gt using fun n : ℕ ↦ hunb n (Nat.cast_nonneg n)
  have hI : ∀ I : Set ℕ, Metric.hausdorffEDist ((h ∘ u) '' I) (u '' I) < ⊤ := fun I ↦ by
    rcases mem_metricLSR_iff.mp (hh I u) with ⟨k, _, hk⟩
    have hle := hk (h '' (u '' I)) (Or.inl ⟨u '' I, rfl, rfl⟩) (u '' I) (Or.inr rfl)
    rw [← image_comp] at hle; exact hle.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨R, _, hR⟩ := exists_dist_le_of_forall_hausdorffEDist_lt_top hI
  have hR_ceil : dist (h (u ⌈R⌉₊)) (u ⌈R⌉₊) ≤ R := hR ⌈R⌉₊
  have hu_ceil : (⌈R⌉₊ : ℝ) < dist (h (u ⌈R⌉₊)) (u ⌈R⌉₊) := hu_gt ⌈R⌉₊
  linarith [Nat.le_ceil R]

/-- Between pseudometric spaces, `IsLSREquiv (metricLSR X) (metricLSR Y) f` coincides with
`CoarseSpace.IsCoarseEquiv f` for the induced metric coarse structures. -/
theorem isLSREquiv_metricLSR_iff_isCoarseEquiv [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} :
    IsLSREquiv (metricLSR X) (metricLSR Y) f ↔
      @CoarseSpace.IsCoarseEquiv X Y (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace Y) f := by
  refine ⟨fun ⟨hfm, g, hg_inv⟩ ↦ ?_, fun hf ↦ ?_⟩
  · have hf_coarse := isLSRMap_metricLSR_iff_isCoarseMap.mp hfm
    have hg_coarse := isLSRMap_metricLSR_iff_isCoarseMap.mp hg_inv.1
    refine (@CoarseSpace.isCoarseEquiv_iff X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) f).mpr ⟨hf_coarse.1, g, hg_coarse.1,
      isCoarselyClose_id_of_metricLSR_union fun I u ↦
        hg_inv.imageFamily_comp_union_mem_left hfm ((metricLSR X).singleton_mem (u '' I)),
      isCoarselyClose_id_of_metricLSR_union fun I v ↦
        hg_inv.imageFamily_comp_union_mem_right hfm ((metricLSR Y).singleton_mem (v '' I))⟩
  · obtain ⟨g, hg_eq, hgf, hfg⟩ :=
      @CoarseSpace.IsCoarseEquiv.exists_isCoarseEquiv X Y (CoarseSpace.ofPseudoMetricSpace X)
        (CoarseSpace.ofPseudoMetricSpace Y) f hf
    refine ⟨isLSRMap_metricLSR_iff_isCoarseMap.mpr
        (@CoarseSpace.IsCoarseEquiv.isCoarseMap X Y (CoarseSpace.ofPseudoMetricSpace X)
          (CoarseSpace.ofPseudoMetricSpace Y) f hf),
      g, isLSRMap_metricLSR_iff_isCoarseMap.mpr
        (@CoarseSpace.IsCoarseEquiv.isCoarseMap Y X (CoarseSpace.ofPseudoMetricSpace Y)
          (CoarseSpace.ofPseudoMetricSpace X) g hg_eq),
      fun 𝒜 h𝒜 ↦ ?_, fun ℬ hℬ ↦ ?_⟩
    · rw [metricLSR_eq_coarseLSR X] at h𝒜 ⊢
      exact @coarseLSR_imageFamily_union_mem_of_isCoarselyClose X
        (CoarseSpace.ofPseudoMetricSpace X) (g ∘ f) hgf 𝒜 h𝒜
    · rw [metricLSR_eq_coarseLSR Y] at hℬ ⊢
      exact @coarseLSR_imageFamily_union_mem_of_isCoarselyClose Y
        (CoarseSpace.ofPseudoMetricSpace Y) (f ∘ g) hfg ℬ hℬ

/-- A map $f : X \to Y$ is an LS.R mapping from `asrLSR Λ₁` to `asrLSR Λ₂` iff it is an AS.R
mapping from `Λ₁` to `Λ₂`. -/
theorem isLSRMap_asrLSR_iff_isASRMap {Λ₁ : AsymptoticResemblance X} {Λ₂ : AsymptoticResemblance Y}
    {f : X → Y} : IsLSRMap (asrLSR Λ₁) (asrLSR Λ₂) f ↔ IsASRMap Λ₁ Λ₂ f := by
  simp only [isLSRMap_iff, isASRMap_iff, isLSRBounded_asrLSR_iff]
  refine and_congr_right fun _ ↦ ⟨fun h A B hAB ↦ ?_, fun h 𝒜 h𝒜 ↦ ?_⟩
  · have hpair : ({A, B} : Set (Set X)) ∈ asrLSR Λ₁ := fun S hS T hT ↦ by
      rcases mem_insert_iff.mp hS with rfl | hS' <;> rcases mem_insert_iff.mp hT with rfl | hT'
      · exact Λ₁.refl _
      · rwa [mem_singleton_iff.mp hT']
      · rw [mem_singleton_iff.mp hS']; exact Λ₁.symm hAB
      · rw [mem_singleton_iff.mp hS', mem_singleton_iff.mp hT']
    exact (mem_asrLSR_iff.mp (h hpair)) (f '' A) ⟨A, Or.inl rfl, rfl⟩ (f '' B) ⟨B, Or.inr rfl, rfl⟩
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact h (mem_asrLSR_iff.mp h𝒜 A hA B hB)

private lemma asrLSR_imageFamily_union_iff {W : Type*} (Λ : AsymptoticResemblance W)
    (h : W → W) :
    (∀ 𝒜 : Set (Set W), imageFamily h 𝒜 ∈ asrLSR Λ → imageFamily h 𝒜 ∪ 𝒜 ∈ asrLSR Λ) ↔
      ∀ A : Set W, Λ.Rel (h '' A) A := by
  refine ⟨fun hfam A ↦ ?_, fun hrel 𝒜 h𝒜 S hS T hT ↦ ?_⟩
  · have himg : imageFamily h {A} ∈ asrLSR Λ := by
      rw [imageFamily_singleton]; exact (asrLSR Λ).singleton_mem (h '' A)
    exact (mem_asrLSR_iff.mp (hfam {A} himg)) (h '' A) (Or.inl ⟨A, rfl, rfl⟩) A (Or.inr rfl)
  · have h𝒜' := mem_asrLSR_iff.mp h𝒜
    rcases hS with ⟨A₁, hA₁, rfl⟩ | hS𝒜 <;> rcases hT with ⟨A₂, hA₂, rfl⟩ | hT𝒜
    · exact h𝒜' (h '' A₁) ⟨A₁, hA₁, rfl⟩ (h '' A₂) ⟨A₂, hA₂, rfl⟩
    · exact Λ.trans (h𝒜' (h '' A₁) ⟨A₁, hA₁, rfl⟩ (h '' T) ⟨T, hT𝒜, rfl⟩) (hrel T)
    · exact Λ.trans (Λ.symm (hrel S)) (h𝒜' (h '' S) ⟨S, hS𝒜, rfl⟩ (h '' A₂) ⟨A₂, hA₂, rfl⟩)
    · exact Λ.trans (Λ.symm (hrel S))
        (Λ.trans (h𝒜' (h '' S) ⟨S, hS𝒜, rfl⟩ (h '' T) ⟨T, hT𝒜, rfl⟩) (hrel T))

/-- A map $f : X \to Y$ is a large scale equivalence between `asrLSR Λ₁` and `asrLSR Λ₂` iff it is
an asymptotic equivalence between `Λ₁` and `Λ₂`. -/
theorem isLSREquiv_asrLSR_iff_isAsymptoticEquiv {Λ₁ : AsymptoticResemblance X}
    {Λ₂ : AsymptoticResemblance Y} {f : X → Y} :
    IsLSREquiv (asrLSR Λ₁) (asrLSR Λ₂) f ↔ IsAsymptoticEquiv Λ₁ Λ₂ f := by
  simp only [isLSREquiv_iff, isAsymptoticEquiv_iff, isLSRInverse_iff, isASRInverse_iff,
    isLSRMap_asrLSR_iff_isASRMap, asrLSR_imageFamily_union_iff Λ₁, asrLSR_imageFamily_union_iff Λ₂]

end MorphismsAndEquivalences

end Papers.arxiv_2301_09092
