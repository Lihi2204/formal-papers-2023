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

public import Papers.arxiv_2301_09092.AsymptoticDimension
public import Mathlib.CategoryTheory.Adjunction.Reflective

/-!
# Large Scale Regular Spaces, Induced Asymptotic Resemblances, and Reflective Category Theory

This module formalizes Section 6 of Shahab Kalantari, *"A concept for resemblance in
large scale geometry"* (`arXiv:2301.09092v1`), under standard Lean axioms.

## Main declarations

- `IsLSRegular`, `isLSRegular_coarseLSR`, `isLSRegular_tildeCoarseLSR`, `isLSRegular_asrLSR`,
  `isLSRegular_tildeAsrLSR`, `isLSRegular_metricLSR`, `not_isLSRegular_finThreeCounterLSR`,
  `isLSRegular_topologicalLSR_onePoint_discrete`,
  `isLSRegular_topologicalLSR_onePoint_discreteReal`.
- `isLSRConnected_tildeAsrLSR_iff`, `asrOfLSR`, `asrOfLSR_rel_iff`, `asrOfLSR_rel_iff_exists_mem`,
  `isASRConnected_asrOfLSR`, `isASRBounded_asrOfLSR_iff`, `asrOfLSR_asrLSR_eq`,
  `asrOfLSR_coarseLSR_eq`, `asrOfLSR_tildeAsrLSR_le`, `le_asrLSR_asrOfLSR`.
- `IsLSRUniformlyBounded.isASRUniformlyBounded_asrOfLSR`,
  `isASRUniformlyBounded_asrOfLSR_of_transversal`, `boundedDegreeCoarseSpace`,
  `isConnected_boundedDegreeCoarseSpace`, `asrOfCoarse_boundedDegreeCoarseSpace_nat_rel_iff`,
  `asrOfCoarse_boundedDegreeCoarseSpace_nat_rel_iff_of_nonempty`,
  `not_asrOfCoarse_boundedDegreeCoarseSpace_nat_rel_singleton_empty`, `dyadicBlock`,
  `dyadicBlockFamily`, `isASRUniformlyBounded_asrOfLSR_dyadicBlockFamily`,
  `not_mem_coarseLSR_boundedDegreeCoarseSpace_transversal_dyadicBlockFamily`,
  `not_isLSRUniformlyBounded_coarseLSR_boundedDegreeCoarseSpace_dyadicBlockFamily`.
- `IsALSRSpace`, `isALSRSpace_asrLSR`, `eq_asrLSR_asrOfLSR_of_isALSRSpace`, `LSRCat`,
  `LSRegularCat`, `ALSRCat`, `ASRCat`, `lsRegularToLSRFunctor`, `alsrToLSRegularFunctor`,
  `alsrToASRFunctor`, `asrToALSRFunctor`, `alsrToASRFunctor_comp_asrToALSRFunctor`,
  `asrToALSRFunctor_comp_alsrToASRFunctor`, `alsrCatEquivASRCat`, `lsRegularReflectorFunctor`,
  `lsRegularReflectorAdjunction`, `instReflectiveAlsrToLSRegularFunctor`, `finTwoOneParityLSR`,
  `isALSRSpace_finTwoOneParityLSR`, `not_isLSRConnected_finTwoOneParityLSR`,
  `not_exists_union_split_pair_mem_finTwoOneParityLSR`,
  `not_isASRConnected_discrete_finTwo`.

## Source correspondence

- `main.tex`, Section 6 (§6, lines 409–463), under standing
  nonemptiness (§3, line 147) and connectedness (§3, line 261) conventions.
-/

public section
namespace Papers.arxiv_2301_09092
open Set CategoryTheory
open scoped SetRel ENNReal Quiver CategoryTheory
universe u

/-! ### 1. LS-regularity, canonical examples, and counterexamples -/

section LSRegularity

/-- A large scale resemblance $\mathfrak{C}$ on $X$ is **large scale regular** (**LS-regular**) if
whenever $\mathcal{A} \in \mathfrak{C}$ contains $A_1 \cup A_2$ for nonempty $A_1, A_2 \subseteq X$,
there exist $\mathcal{A}_1, \mathcal{A}_2 \in \mathfrak{C}$ with $A_1 \in \mathcal{A}_1$,
$A_2 \in \mathcal{A}_2$, and $\mathcal{A} \subseteq \mathcal{A}_1 \vee \mathcal{A}_2$. -/
@[expose] def IsLSRegular {X : Type*} (ℭ : LargeScaleResemblance X) : Prop :=
  ∀ ⦃𝒜 : Set (Set X)⦄, 𝒜 ∈ ℭ → ∀ ⦃A₁ A₂ : Set X⦄,
    A₁.Nonempty → A₂.Nonempty → A₁ ∪ A₂ ∈ 𝒜 →
      ∃ 𝒜₁ ∈ ℭ, ∃ 𝒜₂ ∈ ℭ, A₁ ∈ 𝒜₁ ∧ A₂ ∈ 𝒜₂ ∧ 𝒜 ⊆ familyJoin 𝒜₁ 𝒜₂
theorem isLSRegular_def {X : Type*} (ℭ : LargeScaleResemblance X) :
    IsLSRegular ℭ ↔ ∀ ⦃𝒜 : Set (Set X)⦄, 𝒜 ∈ ℭ → ∀ ⦃A₁ A₂ : Set X⦄,
      A₁.Nonempty → A₂.Nonempty → A₁ ∪ A₂ ∈ 𝒜 →
        ∃ 𝒜₁ ∈ ℭ, ∃ 𝒜₂ ∈ ℭ, A₁ ∈ 𝒜₁ ∧ A₂ ∈ 𝒜₂ ∧ 𝒜 ⊆ familyJoin 𝒜₁ 𝒜₂ := Iff.rfl
@[simp, grind =] theorem isLSRegular_iff {X : Type*} {ℭ : LargeScaleResemblance X} :
    IsLSRegular ℭ ↔ ∀ ⦃𝒜 : Set (Set X)⦄, 𝒜 ∈ ℭ → ∀ ⦃A₁ A₂ : Set X⦄,
      A₁.Nonempty → A₂.Nonempty → A₁ ∪ A₂ ∈ 𝒜 →
        ∃ 𝒜₁ ∈ ℭ, ∃ 𝒜₂ ∈ ℭ, A₁ ∈ 𝒜₁ ∧ A₂ ∈ 𝒜₂ ∧ 𝒜 ⊆ familyJoin 𝒜₁ 𝒜₂ := Iff.rfl

private lemma coarseLSR_slice_family_mem {X : Type u} [CoarseSpace X] {𝒜 : Set (Set X)}
    {E : SetRel X X} (hE : CoarseSpace.IsControlled E) (hrefl : SetRel.id ⊆ E) (hsymm : E.IsSymm)
    {A : Set X} (hA_sub : ∀ B ∈ 𝒜, A ⊆ E.image B) :
    insert A ((fun B ↦ B ∩ E.image A) '' 𝒜) ∈ coarseLSR X := by
  let ℬ : Set (Set X) := insert A ((fun B ↦ B ∩ E.image A) '' 𝒜)
  have hS_to_A : ∀ S ∈ ℬ, S ⊆ E.image A := by
    rintro S (rfl | ⟨B, _, rfl⟩); exacts [fun a ha ↦ ⟨a, ha, hrefl rfl⟩, inter_subset_right]
  have hA_to_S : ∀ S ∈ ℬ, A ⊆ E.image S := by
    rintro S (rfl | ⟨B, hB, rfl⟩)
    · exact fun a ha ↦ ⟨a, ha, hrefl rfl⟩
    · exact fun a ha ↦ let ⟨b, hbB, hba⟩ := hA_sub B hB ha
        ⟨b, ⟨hbB, a, ha, hsymm.symm b a hba⟩, hba⟩
  refine mem_coarseLSR_iff.mpr ⟨E ○ E, hE.comp hE, fun S hS T hT s hs ↦ ?_⟩
  rcases hS_to_A S hS hs with ⟨a, haA, has⟩
  rcases hA_to_S T hT haA with ⟨t, htT, hta⟩
  exact ⟨t, htT, a, hta, has⟩

/-- For every coarse space $X$, `coarseLSR X` ($\mathfrak{C}_{\mathcal{E}}$) is LS-regular. -/
theorem isLSRegular_coarseLSR (X : Type u) [CoarseSpace X] : IsLSRegular (coarseLSR X) := by
  refine isLSRegular_iff.mpr fun 𝒜 h𝒜 A₁ A₂ _ _ hU ↦ ?_
  rcases mem_coarseLSR_iff.mp h𝒜 with ⟨E₀, hE₀, hsub₀⟩
  let E : SetRel X X := SetRel.id ∪ E₀ ∪ E₀.inv
  have hE : CoarseSpace.IsControlled E := hE₀.symm_refl_superset
  have hrefl : SetRel.id ⊆ E := subset_union_left.trans subset_union_left
  have hsymm : E.IsSymm := CoarseSpace.isSymm_id_union_inv E₀
  have hsub : ∀ S ∈ 𝒜, ∀ T ∈ 𝒜, S ⊆ E.image T := fun S hS T hT ↦
    (hsub₀ S hS T hT).trans (SetRel.image_subset_image_left
      (subset_union_right.trans subset_union_left))
  refine ⟨insert A₁ ((fun B ↦ B ∩ E.image A₁) '' 𝒜),
    coarseLSR_slice_family_mem hE hrefl hsymm
      (fun B hB ↦ subset_union_left.trans (hsub (A₁ ∪ A₂) hU B hB)),
    insert A₂ ((fun B ↦ B ∩ E.image A₂) '' 𝒜),
    coarseLSR_slice_family_mem hE hrefl hsymm
      (fun B hB ↦ subset_union_right.trans (hsub (A₁ ∪ A₂) hU B hB)),
    mem_insert A₁ _, mem_insert A₂ _, fun B hB ↦
      ⟨B ∩ E.image A₁, Or.inr ⟨B, hB, rfl⟩, B ∩ E.image A₂, Or.inr ⟨B, hB, rfl⟩, ?_⟩⟩
  refine Subset.antisymm (fun b hb ↦ ?_) (union_subset inter_subset_left inter_subset_left)
  rcases hsub B hB (A₁ ∪ A₂) hU hb with ⟨a, ha₁ | ha₂, hab⟩
  exacts [Or.inl ⟨hb, a, ha₁, hab⟩, Or.inr ⟨hb, a, ha₂, hab⟩]
/-- For every asymptotic resemblance $\Lambda$ on $X$, `asrLSR Λ` is LS-regular. -/
theorem isLSRegular_asrLSR {X : Type u} (Λ : AsymptoticResemblance X) :
    IsLSRegular (asrLSR Λ) := by
  refine isLSRegular_iff.mpr fun 𝒜 h𝒜 A₁ A₂ hA₁ hA₂ hU ↦
    ⟨{S : Set X | Λ.Rel A₁ S}, mem_asrLSR_iff.mpr fun _ hS₁ _ hS₂ ↦ Λ.trans (Λ.symm hS₁) hS₂,
      {T : Set X | Λ.Rel A₂ T}, mem_asrLSR_iff.mpr fun _ hT₁ _ hT₂ ↦ Λ.trans (Λ.symm hT₁) hT₂,
      Λ.refl A₁, Λ.refl A₂, fun B hB ↦ ?_⟩
  have hUB : Λ.Rel (A₁ ∪ A₂) B := mem_asrLSR_iff.mp h𝒜 (A₁ ∪ A₂) hU B hB
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · obtain ⟨E₁, hE₁, hrel₁⟩ := Λ.exists_subset_rel_of_subset_rel subset_union_left hUB
    obtain ⟨E₂, hE₂, hrel₂⟩ := Λ.exists_subset_rel_of_subset_rel subset_union_right hUB
    rw [subset_empty_iff.mp hE₁] at hrel₁; rw [subset_empty_iff.mp hE₂] at hrel₂
    exact ⟨∅, hrel₁, ∅, hrel₂, (empty_union ∅).symm⟩
  · rcases Λ.exists_union_split hA₁ hA₂ hBne hUB with ⟨B₁, B₂, _, _, rfl, hrel₁, hrel₂⟩
    exact ⟨B₁, hrel₁, B₂, hrel₂, rfl⟩
/-- For every coarse space $X$, `tildeCoarseLSR X` is LS-regular. -/
theorem isLSRegular_tildeCoarseLSR (X : Type u) [CoarseSpace X] :
    IsLSRegular (tildeCoarseLSR X) :=
  tildeCoarseLSR_eq_asrLSR X ▸ isLSRegular_asrLSR (asrOfCoarse X)

private lemma tildeAsrLSR_slice_family_mem {X : Type u} {Λ : AsymptoticResemblance X}
    {𝒜 𝒰' : Set (Set X)} (h𝒰' : IsASRUniformlyBounded Λ 𝒰')
    (hrefl : ∀ x : X, ({x} : Set X) ∈ 𝒰') {A : Set X}
    (hA_sub : ∀ B ∈ 𝒜, A ⊆ (tensorRel 𝒰').image B) :
    insert A ((fun B ↦ B ∩ (tensorRel 𝒰').image A) '' 𝒜) ∈ tildeAsrLSR Λ := by
  let ℬ : Set (Set X) := insert A ((fun B ↦ B ∩ (tensorRel 𝒰').image A) '' 𝒜)
  have hS_to_A : ∀ S ∈ ℬ, S ⊆ (tensorRel 𝒰').image A := by
    rintro S (rfl | ⟨B, _, rfl⟩)
    exacts [fun a ha ↦ mem_image_tensorRel_iff.mpr ⟨a, ha, {a}, hrefl a, rfl, rfl⟩,
      inter_subset_right]
  have hA_to_S : ∀ S ∈ ℬ, A ⊆ (tensorRel 𝒰').image S := by
    rintro S (rfl | ⟨B, hB, rfl⟩)
    · exact fun a ha ↦ mem_image_tensorRel_iff.mpr ⟨a, ha, {a}, hrefl a, rfl, rfl⟩
    · intro a ha
      rcases mem_image_tensorRel_iff.mp (hA_sub B hB ha) with ⟨b, hbB, U, hU, hbU, haU⟩
      exact mem_image_tensorRel_iff.mpr
        ⟨b, ⟨hbB, mem_image_tensorRel_iff.mpr ⟨a, ha, U, hU, haU, hbU⟩⟩, U, hU, hbU, haU⟩
  refine mem_tildeAsrLSR_iff.mpr
    ⟨interUnionFamily 𝒰' 𝒰', h𝒰'.interUnionFamily h𝒰', fun S hS T hT s hs ↦ ?_⟩
  rcases mem_image_tensorRel_iff.mp (hS_to_A S hS hs) with ⟨a, haA, U, hU, haU, hsU⟩
  rcases mem_image_tensorRel_iff.mp (hA_to_S T hT haA) with ⟨t, htT, V, hV, htV, haV⟩
  exact mem_image_tensorRel_iff.mpr ⟨t, htT, U ∪ V,
    mem_interUnionFamily_iff.mpr ⟨U, hU, V, hV, ⟨a, haU, haV⟩, rfl⟩, Or.inr htV, Or.inl hsU⟩
/-- For every asymptotic resemblance $\Lambda$ on $X$, `tildeAsrLSR Λ` is LS-regular. -/
theorem isLSRegular_tildeAsrLSR {X : Type u} (Λ : AsymptoticResemblance X) :
    IsLSRegular (tildeAsrLSR Λ) := by
  refine isLSRegular_iff.mpr fun 𝒜 h𝒜 A₁ A₂ _ _ hU ↦ ?_
  rcases mem_tildeAsrLSR_iff.mp h𝒜 with ⟨𝒰, h𝒰, hsub₀⟩
  let 𝒰' : Set (Set X) := 𝒰 ∪ range fun x : X ↦ ({x} : Set X)
  have h𝒰' : IsASRUniformlyBounded Λ 𝒰' := h𝒰.union (isASRUniformlyBounded_singletons Λ)
  have hrefl : ∀ x : X, ({x} : Set X) ∈ 𝒰' := fun x ↦ Or.inr ⟨x, rfl⟩
  have hsub : ∀ S ∈ 𝒜, ∀ T ∈ 𝒜, S ⊆ (tensorRel 𝒰').image T := fun S hS T hT ↦
    (hsub₀ S hS T hT).trans (SetRel.image_subset_image_left (tensorRel_mono subset_union_left))
  refine ⟨insert A₁ ((fun B ↦ B ∩ (tensorRel 𝒰').image A₁) '' 𝒜),
    tildeAsrLSR_slice_family_mem h𝒰' hrefl
      (fun B hB ↦ subset_union_left.trans (hsub (A₁ ∪ A₂) hU B hB)),
    insert A₂ ((fun B ↦ B ∩ (tensorRel 𝒰').image A₂) '' 𝒜),
    tildeAsrLSR_slice_family_mem h𝒰' hrefl
      (fun B hB ↦ subset_union_right.trans (hsub (A₁ ∪ A₂) hU B hB)),
    mem_insert A₁ _, mem_insert A₂ _, fun B hB ↦
      ⟨B ∩ (tensorRel 𝒰').image A₁, Or.inr ⟨B, hB, rfl⟩,
        B ∩ (tensorRel 𝒰').image A₂, Or.inr ⟨B, hB, rfl⟩, ?_⟩⟩
  refine Subset.antisymm (fun b hb ↦ ?_) (union_subset inter_subset_left inter_subset_left)
  rcases mem_image_tensorRel_iff.mp (hsub B hB (A₁ ∪ A₂) hU hb) with
    ⟨a, ha₁ | ha₂, U, hU', haU, hbU⟩
  exacts [Or.inl ⟨hb, mem_image_tensorRel_iff.mpr ⟨a, ha₁, U, hU', haU, hbU⟩⟩,
    Or.inr ⟨hb, mem_image_tensorRel_iff.mpr ⟨a, ha₂, U, hU', haU, hbU⟩⟩]
/-- For every pseudometric space $X$, `metricLSR X` is LS-regular. -/
theorem isLSRegular_metricLSR (X : Type u) [PseudoMetricSpace X] : IsLSRegular (metricLSR X) :=
  metricLSR_eq_coarseLSR X ▸ @isLSRegular_coarseLSR X (CoarseSpace.ofPseudoMetricSpace X)

/-- The three-point LS.R space `finThreeCounterLSR` on `Fin 3` is not LS-regular. -/
theorem not_isLSRegular_finThreeCounterLSR : ¬ IsLSRegular finThreeCounterLSR := by
  intro hreg
  have h𝒜 : ({{0}, {0, 1}} : Set (Set (Fin 3))) ∈ finThreeCounterLSR :=
    mem_finThreeCounterLSR_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hU : ({0} ∪ {1} : Set (Fin 3)) ∈ ({{0}, {0, 1}} : Set (Set (Fin 3))) := by
    right; ext x; simp [or_comm]
  obtain ⟨_, _, 𝒜₂, h𝒜₂, _, h1_mem, hsub⟩ :=
    isLSRegular_iff.mp hreg h𝒜 (singleton_nonempty 0) (singleton_nonempty 1) hU
  rcases mem_familyJoin_iff.mp (hsub (Or.inl rfl)) with ⟨_, _, T, hT, h0_eq⟩
  rcases mem_finThreeCounterLSR_iff.mp h𝒜₂ with rfl | ⟨_, rfl⟩ | rfl | rfl
  · exact h1_mem
  · have hT1 : T = {1} := (mem_singleton_iff.mp hT).trans (mem_singleton_iff.mp h1_mem).symm
    have h10 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := by rw [h0_eq, hT1]; exact Or.inr rfl
    simp at h10
  · rcases mem_insert_iff.mp h1_mem with h | h
    · have h' : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ mem_singleton 1; simp at h'
    · have h' : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) :=
        (mem_singleton_iff.mp h).symm ▸ Or.inl rfl; simp at h'
  · rcases mem_insert_iff.mp h1_mem with h | h
    · have h' : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h ▸ mem_singleton 1; simp at h'
    · have h' : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) :=
        (mem_singleton_iff.mp h).symm ▸ Or.inl rfl; simp at h'

/-- For any discrete topological space $X$, `topologicalLSR OnePoint.some` is LS-regular. -/
theorem isLSRegular_topologicalLSR_onePoint_discrete (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] :
    IsLSRegular (topologicalLSR (OnePoint.some : X → OnePoint X)) := by
  let ℱ_fin : Set (Set X) := {S : Set X | S.Finite}
  let ℱ_inf : Set (Set X) := {S : Set X | S.Infinite}
  have hℱ_fin : ℱ_fin ∈ topologicalLSR (OnePoint.some : X → OnePoint X) :=
    mem_topologicalLSR_onePoint_discrete_iff.mpr (Or.inl fun _ h ↦ h)
  have hℱ_inf : ℱ_inf ∈ topologicalLSR (OnePoint.some : X → OnePoint X) :=
    mem_topologicalLSR_onePoint_discrete_iff.mpr (Or.inr fun _ h ↦ h)
  refine isLSRegular_iff.mpr fun 𝒜 h𝒜 A₁ A₂ _ _ hU ↦ ?_
  rcases mem_topologicalLSR_onePoint_discrete_iff.mp h𝒜 with hall_fin | hall_inf
  · obtain ⟨hA₁_fin, hA₂_fin⟩ := finite_union.mp (hall_fin (A₁ ∪ A₂) hU)
    exact ⟨ℱ_fin, hℱ_fin, ℱ_fin, hℱ_fin, hA₁_fin, hA₂_fin,
      fun B hB ↦ ⟨B, hall_fin B hB, ∅, finite_empty, (union_empty B).symm⟩⟩
  · by_cases hA₁_fin : A₁.Finite
    · have hA₂_inf : A₂.Infinite := fun h₂ ↦ hall_inf (A₁ ∪ A₂) hU (hA₁_fin.union h₂)
      refine ⟨ℱ_fin, hℱ_fin, ℱ_inf, hℱ_inf, hA₁_fin, hA₂_inf, fun B hB ↦ ?_⟩
      obtain ⟨b, hb⟩ := (hall_inf B hB).nonempty
      exact ⟨{b}, finite_singleton b, B, hall_inf B hB,
        (union_eq_self_of_subset_left (singleton_subset_iff.mpr hb)).symm⟩
    · by_cases hA₂_fin : A₂.Finite
      · refine ⟨ℱ_inf, hℱ_inf, ℱ_fin, hℱ_fin, hA₁_fin, hA₂_fin, fun B hB ↦ ?_⟩
        obtain ⟨b, hb⟩ := (hall_inf B hB).nonempty
        exact ⟨B, hall_inf B hB, {b}, finite_singleton b,
          (union_eq_self_of_subset_right (singleton_subset_iff.mpr hb)).symm⟩
      · exact ⟨ℱ_inf, hℱ_inf, ℱ_inf, hℱ_inf, hA₁_fin, hA₂_fin,
          fun B hB ↦ ⟨B, hall_inf B hB, B, hall_inf B hB, (union_self B).symm⟩⟩
/-- On discrete $\mathbb{R}$, `topologicalLSR OnePoint.some` is LS-regular. -/
theorem isLSRegular_topologicalLSR_onePoint_discreteReal :
    IsLSRegular (topologicalLSR (OnePoint.some : DiscreteReal → OnePoint DiscreteReal)) :=
  isLSRegular_topologicalLSR_onePoint_discrete DiscreteReal

end LSRegularity

/-! ### 2. Induced asymptotic resemblance $\lambda_{\mathfrak{C}}$ and order comparisons -/

section InducedASR

private lemma pair_singleton_mem_of_pair_empty_mem {X : Type*} {ℭ : LargeScaleResemblance X}
    (hconn : IsLSRConnected ℭ) {A : Set X} (hA : A.Nonempty)
    (hemp : ({A, ∅} : Set (Set X)) ∈ ℭ) (b : X) : ({A, {b}} : Set (Set X)) ∈ ℭ := by
  obtain ⟨a, ha⟩ := hA
  have hAa : ({A, {a}} : Set (Set X)) ∈ ℭ := by
    refine ℭ.subset_mem (ℭ.familyJoin_mem hemp (ℭ.singleton_mem {a})) fun S hS ↦ ?_
    rcases mem_insert_iff.mp hS with rfl | hSa
    · exact ⟨S, Or.inl rfl, {a}, rfl,
        (union_eq_self_of_subset_right (singleton_subset_iff.mpr ha)).symm⟩
    · rw [mem_singleton_iff.mp hSa]; exact ⟨∅, Or.inr rfl, {a}, rfl, (empty_union {a}).symm⟩
  exact ℭ.pair_mem_trans hAa (isLSRConnected_iff.mp hconn a b)

/-- The **asymptotic resemblance** $\lambda_{\mathfrak{C}}$ (`asrOfLSR`) induced by a connected
LS-regular large scale resemblance $\mathfrak{C}$ on $X$, defined by
$A \lambda_{\mathfrak{C}} B \iff \{A, B\} \in \mathfrak{C}$. -/
@[expose] def asrOfLSR {X : Type u} {ℭ : LargeScaleResemblance X}
    (hconn : IsLSRConnected ℭ) (hreg : IsLSRegular ℭ) : AsymptoticResemblance X where
  carrier := {p : Set X × Set X | ({p.1, p.2} : Set (Set X)) ∈ ℭ}
  iseqv' :=
    { refl := fun A ↦ by
        change ({A, A} : Set (Set X)) ∈ ℭ; rw [pair_eq_singleton]; exact ℭ.singleton_mem A
      symm := fun {A B} h ↦ by change ({B, A} : Set (Set X)) ∈ ℭ; rwa [pair_comm B A]
      trans := fun h₁ h₂ ↦ ℭ.pair_mem_trans h₁ h₂ }
  union_rel' := by
    intro A₁ A₂ B₁ B₂ h₁ h₂
    change ({A₁ ∪ A₂, B₁ ∪ B₂} : Set (Set X)) ∈ ℭ
    refine ℭ.subset_mem (ℭ.familyJoin_mem h₁ h₂) fun S hS ↦ ?_
    rcases mem_insert_iff.mp hS with rfl | hSB
    · exact ⟨A₁, Or.inl rfl, A₂, Or.inl rfl, rfl⟩
    · rw [mem_singleton_iff.mp hSB]; exact ⟨B₁, Or.inr rfl, B₂, Or.inr rfl, rfl⟩
  exists_union_split' := by
    intro A₁ A₂ B hA₁ hA₂ hB hrel
    obtain ⟨b₀, hb₀⟩ := hB
    obtain ⟨𝒜₁, h𝒜₁, 𝒜₂, h𝒜₂, hA₁_mem, hA₂_mem, hsub⟩ :=
      isLSRegular_iff.mp hreg hrel hA₁ hA₂ (Or.inl rfl)
    rcases mem_familyJoin_iff.mp (hsub (Or.inr rfl)) with ⟨C₁, hC₁_mem, C₂, hC₂_mem, hBeq⟩
    have pair₁ : ∀ {S : Set X}, S ∈ 𝒜₁ → ({A₁, S} : Set (Set X)) ∈ ℭ := fun hS ↦
      ℭ.subset_mem h𝒜₁ (insert_subset_iff.mpr ⟨hA₁_mem, singleton_subset_iff.mpr hS⟩)
    have pair₂ : ∀ {T : Set X}, T ∈ 𝒜₂ → ({A₂, T} : Set (Set X)) ∈ ℭ := fun hT ↦
      ℭ.subset_mem h𝒜₂ (insert_subset_iff.mpr ⟨hA₂_mem, singleton_subset_iff.mpr hT⟩)
    rcases C₁.eq_empty_or_nonempty with rfl | hC₁_ne
    · rw [empty_union] at hBeq
      exact ⟨{b₀}, B, singleton_nonempty b₀, ⟨b₀, hb₀⟩,
        (union_eq_self_of_subset_left (singleton_subset_iff.mpr hb₀)).symm,
        pair_singleton_mem_of_pair_empty_mem hconn hA₁ (pair₁ hC₁_mem) b₀,
        pair₂ (hBeq.symm ▸ hC₂_mem)⟩
    · rcases C₂.eq_empty_or_nonempty with rfl | hC₂_ne
      · rw [union_empty] at hBeq
        exact ⟨B, {b₀}, ⟨b₀, hb₀⟩, singleton_nonempty b₀,
          (union_eq_self_of_subset_right (singleton_subset_iff.mpr hb₀)).symm,
          pair₁ (hBeq.symm ▸ hC₁_mem),
          pair_singleton_mem_of_pair_empty_mem hconn hA₂ (pair₂ hC₂_mem) b₀⟩
      · exact ⟨C₁, C₂, hC₁_ne, hC₂_ne, hBeq, pair₁ hC₁_mem, pair₂ hC₂_mem⟩
theorem asrOfLSR_rel_def {X : Type u} {ℭ : LargeScaleResemblance X}
    (hconn : IsLSRConnected ℭ) (hreg : IsLSRegular ℭ) (A B : Set X) :
    (asrOfLSR hconn hreg).Rel A B ↔ ({A, B} : Set (Set X)) ∈ ℭ := Iff.rfl
@[simp, grind =] theorem asrOfLSR_rel_iff {X : Type u} {ℭ : LargeScaleResemblance X}
    {hconn : IsLSRConnected ℭ} {hreg : IsLSRegular ℭ} {A B : Set X} :
    (asrOfLSR hconn hreg).Rel A B ↔ ({A, B} : Set (Set X)) ∈ ℭ := Iff.rfl
/-- Joint-membership characterization of `(asrOfLSR hconn hreg).Rel A B`. -/
theorem asrOfLSR_rel_iff_exists_mem {X : Type u} {ℭ : LargeScaleResemblance X}
    {hconn : IsLSRConnected ℭ} {hreg : IsLSRegular ℭ} {A B : Set X} :
    (asrOfLSR hconn hreg).Rel A B ↔ ∃ 𝒜 ∈ ℭ, A ∈ 𝒜 ∧ B ∈ 𝒜 :=
  ⟨fun h ↦ ⟨{A, B}, h, Or.inl rfl, Or.inr rfl⟩,
    fun ⟨_, h𝒜, hA, hB⟩ ↦ ℭ.subset_mem h𝒜 (insert_subset_iff.mpr ⟨hA, singleton_subset_iff.mpr hB⟩)⟩
/-- Every connected LS-regular LS.R space induces a connected AS.R `asrOfLSR hconn hreg`. -/
theorem isASRConnected_asrOfLSR {X : Type u} {ℭ : LargeScaleResemblance X}
    (hconn : IsLSRConnected ℭ) (hreg : IsLSRegular ℭ) :
    IsASRConnected (asrOfLSR hconn hreg) :=
  isASRConnected_iff.mpr fun x y ↦ isLSRConnected_iff.mp hconn x y
/-- Boundedness in `asrOfLSR hconn hreg` coincides with `IsLSRBounded ℭ`. -/
theorem isASRBounded_asrOfLSR_iff {X : Type u} {ℭ : LargeScaleResemblance X}
    {hconn : IsLSRConnected ℭ} {hreg : IsLSRegular ℭ} {D : Set X} :
    IsASRBounded (asrOfLSR hconn hreg) D ↔ IsLSRBounded ℭ D := by
  simp only [isASRBounded_iff, isLSRBounded_iff, asrOfLSR_rel_iff]

private lemma nonempty_subset_pair_rel_singleton {X : Type u} {Λ : AsymptoticResemblance X}
    (hconn : IsASRConnected Λ) {x y : X} {S : Set X} (hS : S.Nonempty) (hsub : S ⊆ {x, y}) :
    Λ.Rel S {x} := by
  by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
  · have hSeq : S = {x} ∪ {y} := Subset.antisymm
      (fun z hz ↦ (mem_insert_iff.mp (hsub hz)).elim (fun h ↦ Or.inl (mem_singleton_iff.mpr h))
        fun h ↦ Or.inr h)
      (union_subset (singleton_subset_iff.mpr hxS) (singleton_subset_iff.mpr hyS))
    simpa only [← hSeq, union_self] using Λ.union_rel (Λ.refl {x}) (isASRConnected_iff.mp hconn y x)
  · have hSeq : S = {x} := Subset.antisymm
      (fun z hz ↦ (mem_insert_iff.mp (hsub hz)).elim mem_singleton_iff.mpr
        fun hzy ↦ (hyS (mem_singleton_iff.mp hzy ▸ hz)).elim) (singleton_subset_iff.mpr hxS)
    rw [hSeq]
  · have hSeq : S = {y} := Subset.antisymm
      (fun z hz ↦ (mem_insert_iff.mp (hsub hz)).elim (fun hzx ↦ (hxS (hzx ▸ hz)).elim) id)
      (singleton_subset_iff.mpr hyS)
    rw [hSeq]; exact isASRConnected_iff.mp hconn y x
  · obtain ⟨z, hz⟩ := hS
    exact ((mem_insert_iff.mp (hsub hz)).elim (fun hzx ↦ hxS (hzx ▸ hz))
      fun hzy ↦ hyS (mem_singleton_iff.mp hzy ▸ hz)).elim

/-- Connectedness of `tildeAsrLSR Λ` coincides with `IsASRConnected Λ`. -/
theorem isLSRConnected_tildeAsrLSR_iff {X : Type u} {Λ : AsymptoticResemblance X} :
    IsLSRConnected (tildeAsrLSR Λ) ↔ IsASRConnected Λ := by
  refine ⟨fun h ↦ isLSRConnected_asrLSR_iff.mp fun x y ↦
      LargeScaleResemblance.le_iff.mp (tildeAsrLSR_le_asrLSR Λ) (isLSRConnected_iff.mp h x y),
    fun hconn ↦ isLSRConnected_iff.mpr fun x y ↦ ?_⟩
  refine mem_tildeAsrLSR_iff.mpr ⟨{{x, y}}, isASRUniformlyBounded_iff.mpr fun A B hAB hBA ↦ ?_,
    fun S hS T hT s hs ↦ ?_⟩
  · rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · have hBe : B = ∅ := subset_empty_iff.mp fun b hb ↦ by
        rcases mem_image_tensorRel_iff.mp (hBA hb) with ⟨_, ha, _⟩; exact ha
      rw [hBe]
    · rcases mem_image_tensorRel_iff.mp (hAB ha₀) with ⟨b₀, hb₀, _⟩
      have hA_sub : A ⊆ {x, y} := fun a ha ↦ by
        rcases mem_image_tensorRel_iff.mp (hAB ha) with ⟨_, _, U, hU, _, haU⟩
        rwa [mem_singleton_iff.mp hU] at haU
      have hB_sub : B ⊆ {x, y} := fun b hb ↦ by
        rcases mem_image_tensorRel_iff.mp (hBA hb) with ⟨_, _, U, hU, _, hbU⟩
        rwa [mem_singleton_iff.mp hU] at hbU
      exact Λ.trans (nonempty_subset_pair_rel_singleton hconn ⟨a₀, ha₀⟩ hA_sub)
        (Λ.symm (nonempty_subset_pair_rel_singleton hconn ⟨b₀, hb₀⟩ hB_sub))
  · have hs_xy : s ∈ ({x, y} : Set X) := by
      rcases mem_insert_iff.mp hS with rfl | hSy
      · exact Or.inl (mem_singleton_iff.mp hs)
      · rw [mem_singleton_iff.mp hSy] at hs; exact Or.inr hs
    rcases mem_insert_iff.mp hT with rfl | hTy
    · exact mem_image_tensorRel_iff.mpr
        ⟨x, mem_singleton x, {x, y}, mem_singleton _, Or.inl rfl, hs_xy⟩
    · rw [mem_singleton_iff.mp hTy]
      exact mem_image_tensorRel_iff.mpr
        ⟨y, mem_singleton y, {x, y}, mem_singleton _, Or.inr (mem_singleton y), hs_xy⟩

/-- For any connected AS.R $\Lambda$ on $X$, the induced AS.R of `asrLSR Λ` recovers $\Lambda$. -/
theorem asrOfLSR_asrLSR_eq {X : Type u} {Λ : AsymptoticResemblance X} (hconn : IsASRConnected Λ) :
    asrOfLSR (isLSRConnected_asrLSR_iff.mpr hconn) (isLSRegular_asrLSR Λ) = Λ := by
  refine AsymptoticResemblance.ext <| funext₂ fun A B ↦ propext ?_
  rw [asrOfLSR_rel_iff, mem_asrLSR_iff]
  refine ⟨fun h ↦ h A (Or.inl rfl) B (Or.inr rfl), fun h S hS T hT ↦ ?_⟩
  rcases mem_insert_iff.mp hS with rfl | hSB <;> rcases mem_insert_iff.mp hT with rfl | hTB
  · exact Λ.refl T
  · rwa [mem_singleton_iff.mp hTB]
  · rw [mem_singleton_iff.mp hSB]; exact Λ.symm h
  · rw [mem_singleton_iff.mp hSB, mem_singleton_iff.mp hTB]
/-- For any coarsely connected coarse space $X$, the AS.R induced by `coarseLSR X` equals
`asrOfCoarse X`. -/
theorem asrOfLSR_coarseLSR_eq (X : Type u) [CoarseSpace X] [CoarseSpace.IsConnected X] :
    asrOfLSR (isLSRConnected_coarseLSR_iff.mpr inferInstance) (isLSRegular_coarseLSR X) =
      asrOfCoarse X := by
  refine AsymptoticResemblance.ext <| funext₂ fun A B ↦ propext ?_
  rw [asrOfLSR_rel_iff, mem_coarseLSR_iff, asrOfCoarse_rel_iff]
  refine ⟨fun ⟨E, hE, hsub⟩ ↦ ⟨E, hE, hsub A (Or.inl rfl) B (Or.inr rfl),
      hsub B (Or.inr rfl) A (Or.inl rfl)⟩,
    fun ⟨E, hE, hAB, hBA⟩ ↦ ⟨SetRel.id ∪ E, CoarseSpace.isControlled_id.union hE,
      fun S hS T hT ↦ ?_⟩⟩
  rcases mem_insert_iff.mp hS with rfl | hSB <;> rcases mem_insert_iff.mp hT with rfl | hTB
  · exact fun s hs ↦ ⟨s, hs, Or.inl rfl⟩
  · rw [mem_singleton_iff.mp hTB]
    exact hAB.trans (SetRel.image_subset_image_left subset_union_right)
  · rw [mem_singleton_iff.mp hSB]
    exact hBA.trans (SetRel.image_subset_image_left subset_union_right)
  · rw [mem_singleton_iff.mp hSB, mem_singleton_iff.mp hTB]; exact fun s hs ↦ ⟨s, hs, Or.inl rfl⟩
/-- Induced AS.R inequality $\lambda_{\tilde{\mathfrak{C}}_\lambda} \le \lambda$ for connected
$\Lambda$. -/
theorem asrOfLSR_tildeAsrLSR_le {X : Type u} {Λ : AsymptoticResemblance X}
    (hconn : IsASRConnected Λ) :
    asrOfLSR (isLSRConnected_tildeAsrLSR_iff.mpr hconn) (isLSRegular_tildeAsrLSR Λ) ≤ Λ :=
  AsymptoticResemblance.le_iff.mpr fun A B h ↦
    mem_asrLSR_iff.mp (LargeScaleResemblance.le_iff.mp (tildeAsrLSR_le_asrLSR Λ)
      (asrOfLSR_rel_iff.mp h)) A (Or.inl rfl) B (Or.inr rfl)
/-- Every connected LS-regular LS.R $\mathfrak{C}$ satisfies $\mathfrak{C} \le
\mathfrak{C}_{\lambda_{\mathfrak{C}}}$. -/
theorem le_asrLSR_asrOfLSR {X : Type u} {ℭ : LargeScaleResemblance X}
    (hconn : IsLSRConnected ℭ) (hreg : IsLSRegular ℭ) :
    ℭ ≤ asrLSR (asrOfLSR hconn hreg) :=
  LargeScaleResemblance.le_iff.mpr fun _ h𝒜 ↦
    mem_asrLSR_iff.mpr fun _ hA _ hB ↦
      asrOfLSR_rel_iff.mpr
        (ℭ.subset_mem h𝒜 (insert_subset_iff.mpr ⟨hA, singleton_subset_iff.mpr hB⟩))

end InducedASR

/-! ### 3. Uniform boundedness transfer and the bounded-degree coarse space on $\mathbb{N}$ -/

section UniformBoundednessComparison

/-- If $\mathcal{U}$ is uniformly bounded in a connected LS-regular LS.R space $(X, \mathfrak{C})$,
then $\mathcal{U}$ is uniformly bounded in the induced AS.R space $(X, \lambda_{\mathfrak{C}})$. -/
theorem isASRUniformlyBounded_asrOfLSR_of_transversal {X : Type*}
    {ℭ : LargeScaleResemblance X} (hconn : IsLSRConnected ℭ) (hreg : IsLSRegular ℭ)
    {𝒰 : Set (Set X)}
    (h𝒰 : ∀ ⦃𝒱 : Set (Set X)⦄, 𝒱 ⊆ 𝒰 → 𝒱.Nonempty →
      {A : Set X | A ⊆ ⋃₀ 𝒱 ∧ ∀ U ∈ 𝒱, (A ∩ U).Nonempty} ∈ ℭ) :
    IsASRUniformlyBounded (asrOfLSR hconn hreg) 𝒰 := by
  refine isASRUniformlyBounded_iff.mpr fun A B hAB hBA ↦ ?_
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · have hBe : B = ∅ := subset_empty_iff.mp fun b hb ↦ by
      rcases mem_image_tensorRel_iff.mp (hBA hb) with ⟨_, ha, _⟩; exact ha
    rw [hBe]
  · let 𝒱 : Set (Set X) := {U ∈ 𝒰 | (A ∩ U).Nonempty ∧ (B ∩ U).Nonempty}
    have hA_sUnion : A ⊆ ⋃₀ 𝒱 := fun a ha ↦ by
      rcases mem_image_tensorRel_iff.mp (hAB ha) with ⟨b, hb, U, hU, hbU, haU⟩
      exact mem_sUnion.mpr ⟨U, ⟨hU, ⟨a, ha, haU⟩, ⟨b, hb, hbU⟩⟩, haU⟩
    have hB_sUnion : B ⊆ ⋃₀ 𝒱 := fun b hb ↦ by
      rcases mem_image_tensorRel_iff.mp (hBA hb) with ⟨a, ha, U, hU, haU, hbU⟩
      exact mem_sUnion.mpr ⟨U, ⟨hU, ⟨a, ha, haU⟩, ⟨b, hb, hbU⟩⟩, hbU⟩
    obtain ⟨U₀, hU₀_mem, _⟩ := mem_sUnion.mp (hA_sUnion ha₀)
    have h𝒯 := h𝒰 (𝒱 := 𝒱) (fun _ h ↦ h.1) ⟨U₀, hU₀_mem⟩
    exact asrOfLSR_rel_iff.mpr (ℭ.subset_mem h𝒯 (insert_subset_iff.mpr
      ⟨⟨hA_sUnion, fun _ hU ↦ hU.2.1⟩,
        singleton_subset_iff.mpr ⟨hB_sUnion, fun _ hU ↦ hU.2.2⟩⟩))

/-- If $\mathcal{U}$ is uniformly bounded (`IsLSRUniformlyBounded ℭ 𝒰`) in a connected LS-regular
LS.R space $(X, \mathfrak{C})$, then $\mathcal{U}$ is uniformly bounded in the induced AS.R space
$(X, \lambda_{\mathfrak{C}})$. -/
theorem IsLSRUniformlyBounded.isASRUniformlyBounded_asrOfLSR {X : Type*}
    {ℭ : LargeScaleResemblance X} (hconn : IsLSRConnected ℭ) (hreg : IsLSRegular ℭ)
    {𝒰 : Set (Set X)} (h𝒰 : IsLSRUniformlyBounded ℭ 𝒰) :
    IsASRUniformlyBounded (asrOfLSR hconn hreg) 𝒰 :=
  isASRUniformlyBounded_asrOfLSR_of_transversal hconn hreg fun 𝒱 hsub hne ↦ by
    have hmem := isLSRUniformlyBounded_iff.mp h𝒰 hsub hne
    rwa [show transversalFamily 𝒱 = {A : Set X | A ⊆ ⋃₀ 𝒱 ∧ ∀ U ∈ 𝒱, (A ∩ U).Nonempty} from
      Set.ext fun _ ↦ mem_transversalFamily_iff] at hmem

private lemma encard_biUnion_finset_le_mul {X : Type u} {R : SetRel X X} {n : ℕ}
    (hR : ∀ x : X, (R.image {x}).encard ≤ n) (t : Finset X) :
    (⋃ x ∈ t, R.image {x}).encard ≤ (t.card * n : ℕ) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem has]
    exact (encard_union_le _ _).trans ((add_le_add (hR a) ih).trans_eq (by push_cast; ring))

private lemma encard_image_le_mul {X : Type u} {R : SetRel X X} {n : ℕ}
    (hR : ∀ x : X, (R.image {x}).encard ≤ n) {S : Set X} {m : ℕ} (hS : S.encard ≤ m) :
    (R.image S).encard ≤ (m * n : ℕ) := by
  have hS_fin : S.Finite := finite_of_encard_le_coe hS
  have hcard : hS_fin.toFinset.card ≤ m := by
    rw [← Nat.cast_le (α := ℕ∞), ← hS_fin.encard_eq_coe_toFinset_card]; exact hS
  have hsub : R.image S ⊆ ⋃ x ∈ hS_fin.toFinset, R.image {x} := fun y hy ↦ by
    rcases SetRel.mem_image.mp hy with ⟨x, hx, hxy⟩
    exact mem_iUnion₂.mpr ⟨x, hS_fin.mem_toFinset.mpr hx, SetRel.mem_image.mpr ⟨x, rfl, hxy⟩⟩
  exact (encard_le_encard hsub).trans ((encard_biUnion_finset_le_mul hR hS_fin.toFinset).trans
    (Nat.cast_le.mpr (Nat.mul_le_mul_right n hcard)))

/-- The **bounded-degree (uniformly locally finite) coarse structure** on a type $X$: an entourage
$E \subseteq X \times X$ is controlled iff there exists $n \in \mathbb{N}$ such that every slice
$E(\{x\})$ and $E^{-1}(\{x\})$ has cardinality at most $n$. -/
@[expose, instance_reducible]
def boundedDegreeCoarseSpace (X : Type u) : CoarseSpace X :=
  CoarseSpace.ofIsControlled
    {E : SetRel X X | ∃ n : ℕ, ∀ x : X, (E.image {x}).encard ≤ n ∧ (E.inv.image {x}).encard ≤ n}
    (by refine ⟨1, fun x ↦ ?_⟩; simp)
    (by
      rintro E F ⟨n, hn⟩ hFE
      have hinv : F.inv ⊆ E.inv := fun _ hp ↦ hFE hp
      exact ⟨n, fun x ↦ ⟨(encard_le_encard (SetRel.image_subset_image_left hFE)).trans (hn x).1,
        (encard_le_encard (SetRel.image_subset_image_left hinv)).trans (hn x).2⟩⟩)
    (by
      rintro E F ⟨m, hm⟩ ⟨n, hn⟩
      have hsub : ∀ R₁ R₂ : SetRel X X, ∀ x : X,
          (R₁ ∪ R₂).image {x} ⊆ R₁.image {x} ∪ R₂.image {x} := fun R₁ R₂ x _ hy ↦ by
        rcases SetRel.mem_image.mp hy with ⟨u, hu, huy⟩
        exact huy.elim (fun h ↦ Or.inl ⟨u, hu, h⟩) fun h ↦ Or.inr ⟨u, hu, h⟩
      refine ⟨m + n, fun x ↦
        ⟨(encard_le_encard (hsub E F x)).trans ((encard_union_le _ _).trans
            (by simpa only [Nat.cast_add] using add_le_add (hm x).1 (hn x).1)),
          (encard_le_encard (hsub E.inv F.inv x)).trans ((encard_union_le _ _).trans
            (by simpa only [Nat.cast_add] using add_le_add (hm x).2 (hn x).2))⟩⟩)
    (by rintro E ⟨n, hn⟩; exact ⟨n, fun x ↦ by simpa only [SetRel.inv_inv] using (hn x).symm⟩)
    (by
      rintro E F ⟨m, hm⟩ ⟨n, hn⟩
      refine ⟨m * n, fun x ↦ ⟨?_, ?_⟩⟩
      · rw [SetRel.image_comp]; exact encard_image_le_mul (fun y ↦ (hn y).1) (hm x).1
      · rw [SetRel.inv_comp, SetRel.image_comp, Nat.mul_comm]
        exact encard_image_le_mul (fun y ↦ (hm y).2) (hn x).2)
theorem isControlled_boundedDegreeCoarseSpace_def {X : Type u} (E : SetRel X X) :
    @CoarseSpace.IsControlled X (boundedDegreeCoarseSpace X) E ↔
      ∃ n : ℕ, ∀ x : X, (E.image {x}).encard ≤ n ∧ (E.inv.image {x}).encard ≤ n := Iff.rfl
@[simp, grind =] theorem isControlled_boundedDegreeCoarseSpace_iff {X : Type u}
    {E : SetRel X X} :
    @CoarseSpace.IsControlled X (boundedDegreeCoarseSpace X) E ↔
      ∃ n : ℕ, ∀ x : X, (E.image {x}).encard ≤ n ∧ (E.inv.image {x}).encard ≤ n := Iff.rfl

/-- `boundedDegreeCoarseSpace X` is coarsely connected for every type $X$. -/
theorem isConnected_boundedDegreeCoarseSpace (X : Type u) :
    @CoarseSpace.IsConnected X (boundedDegreeCoarseSpace X) := by
  refine (@CoarseSpace.isConnected_iff X (boundedDegreeCoarseSpace X)).mpr fun a b ↦
    isControlled_boundedDegreeCoarseSpace_iff.mpr ⟨1, fun x ↦ ⟨?_, ?_⟩⟩
  · refine (encard_le_encard (t := {b}) fun y hy ↦ ?_).trans (by simp)
    rcases SetRel.mem_image.mp hy with ⟨_, _, hxy⟩
    exact mem_singleton_iff.mpr (Prod.mk.inj (mem_singleton_iff.mp hxy)).2
  · refine (encard_le_encard (t := {a}) fun y hy ↦ ?_).trans (by simp)
    rcases SetRel.mem_image.mp hy with ⟨_, _, hyx⟩
    exact mem_singleton_iff.mpr (Prod.mk.inj (mem_singleton_iff.mp hyx)).1

private lemma finite_image_of_isControlled_boundedDegree {X : Type u} {E : SetRel X X}
    (hE : @CoarseSpace.IsControlled X (boundedDegreeCoarseSpace X) E) {S : Set X} (hS : S.Finite) :
    (E.image S).Finite := by
  rcases isControlled_boundedDegreeCoarseSpace_iff.mp hE with ⟨n, hn⟩
  refine (hS.biUnion fun s _ ↦ finite_of_encard_le_coe (hn s).1).subset fun _ hy ↦ ?_
  rcases SetRel.mem_image.mp hy with ⟨s, hs, hsy⟩
  exact mem_biUnion hs (SetRel.mem_image.mpr ⟨s, mem_singleton s, hsy⟩)

/-- On $\mathbb{N}$ equipped with `boundedDegreeCoarseSpace ℕ`, two **nonempty** subsets
$A, B \subseteq \mathbb{N}$ are `asrOfCoarse`-related iff both are finite or both are infinite. -/
theorem asrOfCoarse_boundedDegreeCoarseSpace_nat_rel_iff_of_nonempty {A B : Set ℕ}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (@asrOfCoarse ℕ (boundedDegreeCoarseSpace ℕ)).Rel A B ↔
      (A.Finite ∧ B.Finite) ∨ (A.Infinite ∧ B.Infinite) := by
  let _ : CoarseSpace ℕ := boundedDegreeCoarseSpace ℕ
  refine ⟨fun ⟨E, hE, hAB, hBA⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hAfin : A.Finite
    · exact Or.inl ⟨hAfin, (finite_image_of_isControlled_boundedDegree hE hAfin).subset hBA⟩
    · exact Or.inr ⟨hAfin, fun hBfin ↦
        hAfin ((finite_image_of_isControlled_boundedDegree hE hBfin).subset hAB)⟩
  · rcases h with ⟨hAfin, hBfin⟩ | ⟨hAinf, hBinf⟩
    · obtain ⟨a₀, ha₀⟩ := hA; obtain ⟨b₀, hb₀⟩ := hB
      have hU : (A ∪ B).Finite := hAfin.union hBfin
      have hU_le : (A ∪ B).encard ≤ (hU.toFinset.card : ℕ) := by
        rw [hU.encard_eq_coe_toFinset_card]
      refine asrOfCoarse_rel_iff.mpr ⟨(A ∪ B) ×ˢ (A ∪ B),
        isControlled_boundedDegreeCoarseSpace_iff.mpr ⟨hU.toFinset.card, fun _ ↦
          ⟨(encard_le_encard fun _ hy ↦ by
              rcases SetRel.mem_image.mp hy with ⟨_, _, hp⟩; exact hp.2).trans hU_le,
            (encard_le_encard fun _ hy ↦ by
              rcases SetRel.mem_image.mp hy with ⟨_, _, hp⟩; exact hp.1).trans hU_le⟩⟩,
        fun a ha ↦ ⟨b₀, hb₀, Or.inr hb₀, Or.inl ha⟩,
        fun b hb ↦ ⟨a₀, ha₀, Or.inl ha₀, Or.inr hb⟩⟩
    · have _ : Infinite A := hAinf.to_subtype; have _ : Infinite B := hBinf.to_subtype
      have hcardA : Cardinal.mk A = Cardinal.aleph0 := le_antisymm
        (by simpa only [Cardinal.mk_nat] using
          Cardinal.mk_le_of_injective (Subtype.val_injective (p := (· ∈ A))))
        (Cardinal.aleph0_le_mk A)
      have hcardB : Cardinal.mk B = Cardinal.aleph0 := le_antisymm
        (by simpa only [Cardinal.mk_nat] using
          Cardinal.mk_le_of_injective (Subtype.val_injective (p := (· ∈ B))))
        (Cardinal.aleph0_le_mk B)
      obtain ⟨ϕ⟩ := Cardinal.eq.mp (hcardA.trans hcardB.symm)
      let E₀ : SetRel ℕ ℕ := {p : ℕ × ℕ | ∃ ha : p.1 ∈ A, p.2 = (ϕ ⟨p.1, ha⟩ : ℕ)}
      have hE₀ : CoarseSpace.IsControlled E₀ := by
        refine isControlled_boundedDegreeCoarseSpace_iff.mpr ⟨1, fun x ↦ ⟨?_, ?_⟩⟩
        · by_cases hx : x ∈ A
          · refine (encard_le_encard (t := {(ϕ ⟨x, hx⟩ : ℕ)}) fun y hy ↦ ?_).trans (by simp)
            rcases SetRel.mem_image.mp hy with ⟨u, hux, ha, hy_eq⟩
            change y = (ϕ ⟨u, ha⟩ : ℕ) at hy_eq
            have hux' : u = x := mem_singleton_iff.mp hux; subst hux'
            exact mem_singleton_iff.mpr hy_eq
          · refine (encard_le_encard (t := ∅) fun _ hy ↦ ?_).trans (by simp)
            rcases SetRel.mem_image.mp hy with ⟨u, hux, ha, _⟩
            exact hx (mem_singleton_iff.mp hux ▸ ha)
        · by_cases hx : x ∈ B
          · refine (encard_le_encard (t := {(ϕ.symm ⟨x, hx⟩ : ℕ)}) fun y hy ↦ ?_).trans (by simp)
            rcases SetRel.mem_image.mp hy with ⟨u, hux, ha, heq⟩
            change u = (ϕ ⟨y, ha⟩ : ℕ) at heq; rw [mem_singleton_iff.mp hux] at heq
            have hϕ : (⟨y, ha⟩ : A) = ϕ.symm ⟨x, hx⟩ :=
              ϕ.eq_symm_apply.mpr (Subtype.ext heq.symm)
            exact mem_singleton_iff.mpr (congrArg Subtype.val hϕ)
          · refine (encard_le_encard (t := ∅) fun y hy ↦ ?_).trans (by simp)
            rcases SetRel.mem_image.mp hy with ⟨u, hux, ha, heq⟩
            change u = (ϕ ⟨y, ha⟩ : ℕ) at heq
            exact hx (mem_singleton_iff.mp hux ▸ heq ▸ (ϕ ⟨y, ha⟩).2)
      refine asrOfCoarse_rel_iff.mpr ⟨E₀ ∪ E₀.inv, hE₀.union hE₀.inv,
        fun a ha ↦ ⟨(ϕ ⟨a, ha⟩ : ℕ), (ϕ ⟨a, ha⟩).2, Or.inr ⟨ha, rfl⟩⟩,
        fun b hb ↦ ⟨(ϕ.symm ⟨b, hb⟩ : ℕ), (ϕ.symm ⟨b, hb⟩).2,
          Or.inl ⟨(ϕ.symm ⟨b, hb⟩).2, by simp⟩⟩⟩

/-- Full characterization of `(@asrOfCoarse ℕ (boundedDegreeCoarseSpace ℕ)).Rel A B` for arbitrary
subsets $A, B \subseteq \mathbb{N}$. -/
theorem asrOfCoarse_boundedDegreeCoarseSpace_nat_rel_iff {A B : Set ℕ} :
    (@asrOfCoarse ℕ (boundedDegreeCoarseSpace ℕ)).Rel A B ↔
      (A = ∅ ∧ B = ∅) ∨ (A.Nonempty ∧ B.Nonempty ∧ A.Finite ∧ B.Finite) ∨
        (A.Infinite ∧ B.Infinite) := by
  let _ : CoarseSpace ℕ := boundedDegreeCoarseSpace ℕ
  rcases A.eq_empty_or_nonempty with rfl | hA
  · refine ⟨fun ⟨E, _, _, hBe⟩ ↦ Or.inl ⟨rfl, subset_empty_iff.mp (hBe.trans (by simp))⟩, ?_⟩
    rintro (⟨_, rfl⟩ | ⟨hAe, _⟩ | ⟨hAinf, _⟩)
    exacts [(asrOfCoarse ℕ).refl ∅, (not_nonempty_empty hAe).elim, (hAinf finite_empty).elim]
  · rcases B.eq_empty_or_nonempty with rfl | hB
    · refine ⟨fun ⟨E, _, hAe, _⟩ ↦
        (not_nonempty_empty (hA.mono (hAe.trans (by simp)))).elim, ?_⟩
      rintro (⟨hAe, _⟩ | ⟨_, hBe, _⟩ | ⟨_, hBinf⟩)
      exacts [(not_nonempty_empty (hAe ▸ hA)).elim, (not_nonempty_empty hBe).elim,
        (hBinf finite_empty).elim]
    · rw [asrOfCoarse_boundedDegreeCoarseSpace_nat_rel_iff_of_nonempty hA hB]
      exact ⟨fun h ↦ h.elim (fun hf ↦ Or.inr (Or.inl ⟨hA, hB, hf.1, hf.2⟩))
          fun hi ↦ Or.inr (Or.inr hi),
        fun h ↦ h.elim (fun ⟨hAe, _⟩ ↦ (not_nonempty_empty (hAe ▸ hA)).elim)
          fun h' ↦ h'.elim (fun ⟨_, _, hf₁, hf₂⟩ ↦ Or.inl ⟨hf₁, hf₂⟩) Or.inr⟩

/-- **Empty-set edge case on `boundedDegreeCoarseSpace ℕ`**: $\{0\}$ and $\emptyset$ are both
finite subsets of $\mathbb{N}$, yet they are not related under `asrOfCoarse`. -/
theorem not_asrOfCoarse_boundedDegreeCoarseSpace_nat_rel_singleton_empty :
    ({0} : Set ℕ).Finite ∧ (∅ : Set ℕ).Finite ∧
      ¬ (@asrOfCoarse ℕ (boundedDegreeCoarseSpace ℕ)).Rel {0} ∅ := by
  refine ⟨finite_singleton 0, finite_empty, fun h ↦ ?_⟩
  rcases (@asrOfCoarse_rel_iff ℕ (boundedDegreeCoarseSpace ℕ) {0} ∅).mp h with ⟨E, _, h0, _⟩
  simp only [SetRel.image_empty_right, singleton_subset_iff, mem_empty_iff_false] at h0

/-- The $i$-th dyadic block $U_i = \{i + 1, \dots, 2(i + 1)\} \subseteq \mathbb{N}$. -/
@[expose] def dyadicBlock (i : ℕ) : Set ℕ := Set.Icc (i + 1) (2 * (i + 1))
theorem dyadicBlock_def (i : ℕ) : dyadicBlock i = Set.Icc (i + 1) (2 * (i + 1)) := rfl
@[simp, grind =] theorem mem_dyadicBlock_iff {i x : ℕ} :
    x ∈ dyadicBlock i ↔ i + 1 ≤ x ∧ x ≤ 2 * (i + 1) := Iff.rfl
/-- The family $\mathcal{U} = \{U_i \mid i \in \mathbb{N}\}$ of dyadic blocks in $\mathbb{N}$. -/
@[expose] def dyadicBlockFamily : Set (Set ℕ) := Set.range dyadicBlock
theorem dyadicBlockFamily_def : dyadicBlockFamily = Set.range dyadicBlock := rfl
@[simp, grind =] theorem mem_dyadicBlockFamily_iff {U : Set ℕ} :
    U ∈ dyadicBlockFamily ↔ ∃ i : ℕ, dyadicBlock i = U := Iff.rfl

private lemma finite_image_tensorRel_dyadicBlockFamily {S : Set ℕ} (hS : S.Finite) :
    ((tensorRel dyadicBlockFamily).image S).Finite := by
  let M : ℕ := hS.toFinset.sup id
  refine (Set.finite_le_nat (2 * M)).subset fun y hy ↦ ?_
  rcases mem_image_tensorRel_iff.mp hy with ⟨s, hs, _, ⟨i, rfl⟩, hsU, hyU⟩
  have hsM : s ≤ M := Finset.le_sup (f := id) (hS.mem_toFinset.mpr hs)
  rcases mem_dyadicBlock_iff.mp hsU with ⟨_, _⟩; rcases mem_dyadicBlock_iff.mp hyU with ⟨_, _⟩
  change y ≤ 2 * M; omega

/-- `dyadicBlockFamily` is uniformly bounded in $(\mathbb{N}, \lambda_{\mathfrak{C}})$ for
`boundedDegreeCoarseSpace ℕ`. -/
theorem isASRUniformlyBounded_asrOfLSR_dyadicBlockFamily :
    IsASRUniformlyBounded
      (@asrOfLSR ℕ (@coarseLSR ℕ (boundedDegreeCoarseSpace ℕ))
        ((@isLSRConnected_coarseLSR_iff ℕ (boundedDegreeCoarseSpace ℕ)).mpr
          (isConnected_boundedDegreeCoarseSpace ℕ))
        (@isLSRegular_coarseLSR ℕ (boundedDegreeCoarseSpace ℕ))) dyadicBlockFamily := by
  rw [@asrOfLSR_coarseLSR_eq ℕ (boundedDegreeCoarseSpace ℕ)
    (isConnected_boundedDegreeCoarseSpace ℕ)]
  refine isASRUniformlyBounded_iff.mpr fun A B hAB hBA ↦ ?_
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · have hBe : B = ∅ := subset_empty_iff.mp fun b hb ↦ by
      rcases mem_image_tensorRel_iff.mp (hBA hb) with ⟨_, ha, _⟩; exact ha
    rw [hBe]
  · rcases mem_image_tensorRel_iff.mp (hAB ha₀) with ⟨b₀, hb₀, _⟩
    rw [asrOfCoarse_boundedDegreeCoarseSpace_nat_rel_iff_of_nonempty ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩]
    by_cases hAfin : A.Finite
    · exact Or.inl ⟨hAfin, (finite_image_tensorRel_dyadicBlockFamily hAfin).subset hBA⟩
    · exact Or.inr ⟨hAfin, fun hBfin ↦
        hAfin ((finite_image_tensorRel_dyadicBlockFamily hBfin).subset hAB)⟩

private lemma sUnion_dyadicBlockFamily : ⋃₀ dyadicBlockFamily = Set.Ici 1 := by
  ext n; simp only [mem_sUnion, mem_dyadicBlockFamily_iff, mem_Ici]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hn⟩ ↦ by have h := (mem_dyadicBlock_iff.mp hn).1; omega,
    fun hn ↦ ⟨dyadicBlock (n - 1), ⟨n - 1, rfl⟩, mem_dyadicBlock_iff.mpr ⟨by omega, by omega⟩⟩⟩

/-- **Failure of the converse to uniform boundedness transfer**: on $\mathbb{N}$ equipped with
`boundedDegreeCoarseSpace ℕ`, the full transversal family $\mathcal{A}_{\mathcal{U}}$ of
`dyadicBlockFamily` does not belong to `coarseLSR ℕ`. -/
theorem not_mem_coarseLSR_boundedDegreeCoarseSpace_transversal_dyadicBlockFamily :
    {A : Set ℕ | A ⊆ ⋃₀ dyadicBlockFamily ∧ ∀ U ∈ dyadicBlockFamily, (A ∩ U).Nonempty} ∉
      @coarseLSR ℕ (boundedDegreeCoarseSpace ℕ) := by
  classical
  rintro ⟨E, hE, hsub⟩
  rcases isControlled_boundedDegreeCoarseSpace_iff.mp hE with ⟨N, hN⟩
  have hBad : (⋃ a ∈ Set.Icc 1 (4 * N), E.image {a}).Finite :=
    (Set.finite_Icc 1 (4 * N)).biUnion fun a _ ↦ finite_of_encard_le_coe (hN a).1
  let m : ℕ := hBad.toFinset.sup id + 1
  have hm_not_bad : m ∉ ⋃ a ∈ Set.Icc 1 (4 * N), E.image {a} := fun hmem ↦ by
    have hle : m ≤ hBad.toFinset.sup id := Finset.le_sup (f := id) (hBad.mem_toFinset.mpr hmem)
    omega
  have hex_tail : ∀ i : ℕ, 2 * N ≤ i → ∃ a ∈ dyadicBlock i, (a, m) ∉ E := fun i hi ↦ by
    by_contra! hall
    have hblock_sub : (Finset.Icc (i + 1) (i + 1 + N) : Set ℕ) ⊆ E.inv.image {m} := fun a ha ↦ by
      rcases Finset.mem_Icc.mp ha with ⟨ha₁, _⟩
      exact SetRel.mem_image.mpr
        ⟨m, mem_singleton m, hall a (mem_dyadicBlock_iff.mpr ⟨ha₁, by omega⟩)⟩
    have hcard_le : ((Finset.Icc (i + 1) (i + 1 + N)).card : ℕ∞) ≤ (N : ℕ∞) := by
      rw [← encard_coe_eq_coe_finsetCard]; exact (encard_le_encard hblock_sub).trans (hN m).2
    have hcard_eq : (Finset.Icc (i + 1) (i + 1 + N)).card = N + 1 := by rw [Nat.card_Icc]; omega
    have hle_nat : N + 1 ≤ N := hcard_eq ▸ Nat.cast_le.mp hcard_le
    omega
  let pick (k : ℕ) : ℕ := Classical.choose (hex_tail (2 * N + k) (Nat.le_add_right _ _))
  have hpick : ∀ k : ℕ, pick k ∈ dyadicBlock (2 * N + k) ∧ (pick k, m) ∉ E := fun k ↦
    Classical.choose_spec (hex_tail (2 * N + k) (Nat.le_add_right _ _))
  let A : Set ℕ := (⋃ i < 2 * N, dyadicBlock i) ∪ Set.range pick
  have hA_mem : A ∈ {S : Set ℕ | S ⊆ ⋃₀ dyadicBlockFamily ∧
      ∀ U ∈ dyadicBlockFamily, (S ∩ U).Nonempty} := by
    refine ⟨union_subset (iUnion₂_subset fun i _ ↦
        subset_sUnion_of_mem (mem_dyadicBlockFamily_iff.mpr ⟨i, rfl⟩)) ?_, fun U hU ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact subset_sUnion_of_mem (mem_dyadicBlockFamily_iff.mpr ⟨2 * N + k, rfl⟩) (hpick k).1
    · rcases mem_dyadicBlockFamily_iff.mp hU with ⟨i, rfl⟩
      by_cases hi : i < 2 * N
      · exact ⟨i + 1, Or.inl (mem_iUnion₂.mpr ⟨i, hi, mem_dyadicBlock_iff.mpr ⟨le_rfl, by omega⟩⟩),
          mem_dyadicBlock_iff.mpr ⟨le_rfl, by omega⟩⟩
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = 2 * N + k := ⟨i - 2 * N, by omega⟩
        exact ⟨pick k, Or.inr ⟨k, rfl⟩, (hpick k).1⟩
  have hIci_mem : Set.Ici 1 ∈ {S : Set ℕ | S ⊆ ⋃₀ dyadicBlockFamily ∧
      ∀ U ∈ dyadicBlockFamily, (S ∩ U).Nonempty} :=
    ⟨sUnion_dyadicBlockFamily.symm.subset, fun U hU ↦ by
      rcases mem_dyadicBlockFamily_iff.mp hU with ⟨i, rfl⟩
      exact ⟨i + 1, mem_Ici.mpr (by omega), mem_dyadicBlock_iff.mpr ⟨le_rfl, by omega⟩⟩⟩
  rcases SetRel.mem_image.mp (hsub (Set.Ici 1) hIci_mem A hA_mem (mem_Ici.mpr (by omega : 1 ≤ m)))
    with ⟨a, ha_low | ⟨k, rfl⟩, ham⟩
  · rcases mem_iUnion₂.mp ha_low with ⟨i, hi, ha_block⟩
    rcases mem_dyadicBlock_iff.mp ha_block with ⟨ha₁, ha₂⟩
    exact hm_not_bad (mem_iUnion₂.mpr
      ⟨a, ⟨by omega, by omega⟩, SetRel.mem_image.mpr ⟨a, mem_singleton a, ham⟩⟩)
  · exact (hpick k).2 ham

/-- On $\mathbb{N}$ equipped with `boundedDegreeCoarseSpace ℕ`, `dyadicBlockFamily` is not
uniformly bounded (`¬ IsLSRUniformlyBounded`) in `coarseLSR ℕ`, even though it is uniformly bounded
in the induced AS.R space $(\mathbb{N}, \lambda_{\mathfrak{C}})$. -/
theorem not_isLSRUniformlyBounded_coarseLSR_boundedDegreeCoarseSpace_dyadicBlockFamily :
    ¬ IsLSRUniformlyBounded (@coarseLSR ℕ (boundedDegreeCoarseSpace ℕ)) dyadicBlockFamily :=
  fun h ↦ not_mem_coarseLSR_boundedDegreeCoarseSpace_transversal_dyadicBlockFamily <| by
    have hmem := isLSRUniformlyBounded_iff.mp h Subset.rfl ⟨dyadicBlock 0, 0, rfl⟩
    rwa [show transversalFamily dyadicBlockFamily =
        {A : Set ℕ | A ⊆ ⋃₀ dyadicBlockFamily ∧ ∀ U ∈ dyadicBlockFamily, (A ∩ U).Nonempty} from
      Set.ext fun _ ↦ mem_transversalFamily_iff] at hmem

end UniformBoundednessComparison

/-! ### 4. A-LS.R spaces, category isomorphism, and reflectivity -/

section ALSRAndCategories

/-- A large scale resemblance $\mathfrak{C}$ on $X$ is an **A-LS.R space** if $\mathfrak{C}$ is
LS-regular and every subset family $\mathcal{A} \subseteq \mathcal{P}(X)$ whose pairs belong to
$\mathfrak{C}$ itself belongs to $\mathfrak{C}$. -/
@[expose] def IsALSRSpace {X : Type*} (ℭ : LargeScaleResemblance X) : Prop :=
  IsLSRegular ℭ ∧ ∀ ⦃𝒜 : Set (Set X)⦄, (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ({A, B} : Set (Set X)) ∈ ℭ) → 𝒜 ∈ ℭ
theorem isALSRSpace_def {X : Type*} (ℭ : LargeScaleResemblance X) :
    IsALSRSpace ℭ ↔ IsLSRegular ℭ ∧
      ∀ ⦃𝒜 : Set (Set X)⦄, (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ({A, B} : Set (Set X)) ∈ ℭ) → 𝒜 ∈ ℭ := Iff.rfl
@[simp, grind =] theorem isALSRSpace_iff {X : Type*} {ℭ : LargeScaleResemblance X} :
    IsALSRSpace ℭ ↔ IsLSRegular ℭ ∧
      ∀ ⦃𝒜 : Set (Set X)⦄, (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ({A, B} : Set (Set X)) ∈ ℭ) → 𝒜 ∈ ℭ := Iff.rfl

/-- For every asymptotic resemblance $\Lambda$ on $X$, `asrLSR Λ` is an A-LS.R space. -/
theorem isALSRSpace_asrLSR {X : Type u} (Λ : AsymptoticResemblance X) :
    IsALSRSpace (asrLSR Λ) :=
  ⟨isLSRegular_asrLSR Λ, fun _ hpair ↦
    mem_asrLSR_iff.mpr fun A hA B hB ↦ mem_asrLSR_iff.mp (hpair A hA B hB) A (Or.inl rfl) B
      (Or.inr rfl)⟩

/-- Every connected A-LS.R space $\mathfrak{C}$ equals `asrLSR (asrOfLSR hconn halsr.1)`. -/
theorem eq_asrLSR_asrOfLSR_of_isALSRSpace {X : Type u} {ℭ : LargeScaleResemblance X}
    (hconn : IsLSRConnected ℭ) (halsr : IsALSRSpace ℭ) :
    ℭ = asrLSR (asrOfLSR hconn halsr.1) :=
  le_antisymm (le_asrLSR_asrOfLSR hconn halsr.1)
    (LargeScaleResemblance.le_iff.mpr fun _ h𝒜 ↦
      halsr.2 fun A hA B hB ↦ asrOfLSR_rel_iff.mp (mem_asrLSR_iff.mp h𝒜 A hA B hB))

/-- A connected LS-regular LS.R $\mathfrak{C}$ is an A-LS.R space iff
$\mathfrak{C} = \mathfrak{C}_{\lambda_{\mathfrak{C}}}$. -/
theorem isALSRSpace_iff_eq_asrLSR_asrOfLSR {X : Type u} {ℭ : LargeScaleResemblance X}
    (hconn : IsLSRConnected ℭ) (hreg : IsLSRegular ℭ) :
    IsALSRSpace ℭ ↔ ℭ = asrLSR (asrOfLSR hconn hreg) :=
  ⟨fun halsr ↦ eq_asrLSR_asrOfLSR_of_isALSRSpace hconn halsr,
    fun heq ↦ heq ▸ isALSRSpace_asrLSR (asrOfLSR hconn hreg)⟩

/-- Every LS.R mapping between connected LS-regular LS.R spaces is an AS.R mapping between their
induced AS.R spaces. -/
theorem isASRMap_asrOfLSR_of_isLSRMap {X Y : Type u} {ℭ₁ : LargeScaleResemblance X}
    {ℭ₂ : LargeScaleResemblance Y} (hconn₁ : IsLSRConnected ℭ₁) (hreg₁ : IsLSRegular ℭ₁)
    (hconn₂ : IsLSRConnected ℭ₂) (hreg₂ : IsLSRegular ℭ₂) {f : X → Y}
    (hf : IsLSRMap ℭ₁ ℭ₂ f) :
    IsASRMap (asrOfLSR hconn₁ hreg₁) (asrOfLSR hconn₂ hreg₂) f := by
  rw [isASRMap_iff]
  refine ⟨fun _ hD ↦ isASRBounded_asrOfLSR_iff.mpr
      ((isLSRMap_iff.mp hf).1 (isASRBounded_asrOfLSR_iff.mp hD)),
    fun A B hAB ↦ asrOfLSR_rel_iff.mpr ?_⟩
  refine ℭ₂.subset_mem ((isLSRMap_iff.mp hf).2 (asrOfLSR_rel_iff.mp hAB)) fun S hS ↦ ?_
  rcases mem_insert_iff.mp hS with rfl | hSB
  · exact mem_imageFamily_iff.mpr ⟨A, Or.inl rfl, rfl⟩
  · rw [mem_singleton_iff.mp hSB]; exact mem_imageFamily_iff.mpr ⟨B, Or.inr rfl, rfl⟩

/-- Between connected A-LS.R spaces, LS.R mappings coincide with AS.R mappings on the induced AS.R
spaces. -/
theorem isLSRMap_iff_isASRMap_asrOfLSR {X Y : Type u} {ℭ₁ : LargeScaleResemblance X}
    {ℭ₂ : LargeScaleResemblance Y} (hconn₁ : IsLSRConnected ℭ₁) (halsr₁ : IsALSRSpace ℭ₁)
    (hconn₂ : IsLSRConnected ℭ₂) (halsr₂ : IsALSRSpace ℭ₂) {f : X → Y} :
    IsLSRMap ℭ₁ ℭ₂ f ↔ IsASRMap (asrOfLSR hconn₁ halsr₁.1) (asrOfLSR hconn₂ halsr₂.1) f :=
  ⟨isASRMap_asrOfLSR_of_isLSRMap hconn₁ halsr₁.1 hconn₂ halsr₂.1, fun hf ↦ by
    rw [eq_asrLSR_asrOfLSR_of_isALSRSpace hconn₁ halsr₁,
      eq_asrLSR_asrOfLSR_of_isALSRSpace hconn₂ halsr₂]
    exact isLSRMap_asrLSR_iff_isASRMap.mpr hf⟩

/-- Bundled object of the category $\mathbf{L}$ (`LSRCat`) of nonempty connected LS.R spaces. -/
structure LSRCat : Type (u + 1) where
  /-- Underlying nonempty carrier type. -/
  carrier : Type u
  /-- Standing nonemptiness of the carrier. -/
  [nonempty : Nonempty carrier]
  /-- Underlying large scale resemblance structure on `carrier`. -/
  lsr : LargeScaleResemblance carrier
  /-- Standing connectedness of `lsr`. -/
  isConnected : IsLSRConnected lsr
attribute [scoped instance] LSRCat.nonempty

/-- Bundled LS.R mapping between objects of `LSRCat`. -/
@[ext] structure LSRCat.Hom (X Y : LSRCat.{u}) : Type u where
  /-- Underlying function between carriers. -/
  hom : X.carrier → Y.carrier
  /-- Proof that `hom` is an LS.R mapping. -/
  isLSRMap : IsLSRMap X.lsr Y.lsr hom
instance LSRCat.instCategory : CategoryTheory.Category.{u} LSRCat.{u} where
  Hom := LSRCat.Hom; id _ := ⟨id, IsLSRMap.id⟩
  comp f g := ⟨g.hom ∘ f.hom, g.isLSRMap.comp f.isLSRMap⟩
@[simp] theorem LSRCat.id_hom (X : LSRCat.{u}) : (𝟙 X : LSRCat.Hom X X).hom = id := rfl
@[simp] theorem LSRCat.comp_hom {X Y Z : LSRCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom ∘ f.hom := rfl
/-- Canonical object of `LSRCat` associated with a nonempty pseudometric space $(X, d)$. -/
def LSRCat.ofMetric (X : Type u) [Nonempty X] [PseudoMetricSpace X] : LSRCat.{u} :=
  ⟨X, metricLSR X, isLSRConnected_metricLSR X⟩
instance LSRCat.instInhabited : Inhabited LSRCat.{u} :=
  let _ : PseudoMetricSpace (ULift.{u} ℝ) := PseudoMetricSpace.induced ULift.down inferInstance
  ⟨@LSRCat.ofMetric (ULift.{u} ℝ) ⟨ULift.up 0⟩ _⟩

/-- Bundled object of the full subcategory $\mathbf{R}$ (`LSRegularCat`) of LS-regular connected
LS.R spaces. -/
structure LSRegularCat : Type (u + 1) where
  /-- Underlying connected LS.R space. -/
  toLSRCat : LSRCat.{u}
  /-- Proof that the underlying LS.R structure is LS-regular. -/
  isLSRegular : IsLSRegular toLSRCat.lsr
instance LSRegularCat.instCategory :
    CategoryTheory.Category.{u} LSRegularCat.{u} where
  Hom X Y := LSRCat.Hom X.toLSRCat Y.toLSRCat
  id _ := ⟨id, IsLSRMap.id⟩; comp f g := ⟨g.hom ∘ f.hom, g.isLSRMap.comp f.isLSRMap⟩
/-- Full subcategory inclusion functor $\mathbf{R} \hookrightarrow \mathbf{L}$. -/
def lsRegularToLSRFunctor : LSRegularCat.{u} ⥤ LSRCat.{u} where obj X := X.toLSRCat; map f := f
instance instFullLsRegularToLSRFunctor : Functor.Full (lsRegularToLSRFunctor.{u}) where
  map_surjective f := ⟨f, rfl⟩
instance instFaithfulLsRegularToLSRFunctor : Functor.Faithful (lsRegularToLSRFunctor.{u}) where
  map_injective h := h
/-- Canonical object of `LSRegularCat` associated with a nonempty pseudometric space $(X, d)$. -/
def LSRegularCat.ofMetric (X : Type u) [Nonempty X] [PseudoMetricSpace X] : LSRegularCat.{u} :=
  ⟨LSRCat.ofMetric X, isLSRegular_metricLSR X⟩
instance LSRegularCat.instInhabited : Inhabited LSRegularCat.{u} :=
  let _ : PseudoMetricSpace (ULift.{u} ℝ) := PseudoMetricSpace.induced ULift.down inferInstance
  ⟨@LSRegularCat.ofMetric (ULift.{u} ℝ) ⟨ULift.up 0⟩ _⟩

/-- Bundled object of the full subcategory $\mathbf{A}$ (`ALSRCat`) of connected A-LS.R spaces. -/
structure ALSRCat : Type (u + 1) where
  /-- Underlying connected LS-regular LS.R space. -/
  toLSRegularCat : LSRegularCat.{u}
  /-- Proof that the underlying LS.R structure is an A-LS.R space. -/
  isALSRSpace : IsALSRSpace toLSRegularCat.toLSRCat.lsr
instance ALSRCat.instCategory : CategoryTheory.Category.{u} ALSRCat.{u} where
  Hom X Y := LSRCat.Hom X.toLSRegularCat.toLSRCat Y.toLSRegularCat.toLSRCat
  id _ := ⟨id, IsLSRMap.id⟩; comp f g := ⟨g.hom ∘ f.hom, g.isLSRMap.comp f.isLSRMap⟩
/-- Full subcategory inclusion functor $\mathbf{A} \hookrightarrow \mathbf{R}$. -/
def alsrToLSRegularFunctor : ALSRCat.{u} ⥤ LSRegularCat.{u} where
  obj X := X.toLSRegularCat; map f := f
instance instFullAlsrToLSRegularFunctor : Functor.Full (alsrToLSRegularFunctor.{u}) where
  map_surjective f := ⟨f, rfl⟩
instance instFaithfulAlsrToLSRegularFunctor : Functor.Faithful (alsrToLSRegularFunctor.{u}) where
  map_injective h := h
/-- Canonical object of `ALSRCat` associated with a nonempty pseudometric space $(X, d)$. -/
def ALSRCat.ofMetric (X : Type u) [Nonempty X] [PseudoMetricSpace X] : ALSRCat.{u} :=
  ⟨⟨⟨X, asrLSR (asrOfMetric X), isLSRConnected_asrLSR_iff.mpr (isASRConnected_asrOfMetric X)⟩,
    isLSRegular_asrLSR (asrOfMetric X)⟩, isALSRSpace_asrLSR (asrOfMetric X)⟩
instance ALSRCat.instInhabited : Inhabited ALSRCat.{u} :=
  let _ : PseudoMetricSpace (ULift.{u} ℝ) := PseudoMetricSpace.induced ULift.down inferInstance
  ⟨@ALSRCat.ofMetric (ULift.{u} ℝ) ⟨ULift.up 0⟩ _⟩

/-- Bundled object of the category `ASRCat` of nonempty connected asymptotic resemblance spaces. -/
structure ASRCat : Type (u + 1) where
  /-- Underlying nonempty carrier type. -/
  carrier : Type u
  /-- Standing nonemptiness of the carrier. -/
  [nonempty : Nonempty carrier]
  /-- Underlying asymptotic resemblance relation on `carrier`. -/
  asr : AsymptoticResemblance carrier
  /-- Standing connectedness of `asr`. -/
  isConnected : IsASRConnected asr
attribute [scoped instance] ASRCat.nonempty

/-- Bundled AS.R mapping between objects of `ASRCat`. -/
@[ext] structure ASRCat.Hom (X Y : ASRCat.{u}) : Type u where
  /-- Underlying function between carriers. -/
  hom : X.carrier → Y.carrier
  /-- Proof that `hom` is an AS.R mapping. -/
  isASRMap : IsASRMap X.asr Y.asr hom
instance ASRCat.instCategory : CategoryTheory.Category.{u} ASRCat.{u} where
  Hom := ASRCat.Hom; id _ := ⟨id, IsASRMap.id⟩
  comp f g := ⟨g.hom ∘ f.hom, g.isASRMap.comp f.isASRMap⟩
@[simp] theorem ASRCat.id_hom (X : ASRCat.{u}) : (𝟙 X : ASRCat.Hom X X).hom = id := rfl
@[simp] theorem ASRCat.comp_hom {X Y Z : ASRCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom ∘ f.hom := rfl
/-- Canonical object of `ASRCat` associated with a nonempty pseudometric space $(X, d)$. -/
def ASRCat.ofMetric (X : Type u) [Nonempty X] [PseudoMetricSpace X] : ASRCat.{u} :=
  ⟨X, asrOfMetric X, isASRConnected_asrOfMetric X⟩
instance ASRCat.instInhabited : Inhabited ASRCat.{u} :=
  let _ : PseudoMetricSpace (ULift.{u} ℝ) := PseudoMetricSpace.induced ULift.down inferInstance
  ⟨@ASRCat.ofMetric (ULift.{u} ℝ) ⟨ULift.up 0⟩ _⟩

/-- Functor `alsrToASRFunctor` sending each A-LS.R space $(X, \mathfrak{C})$ to
$(X, \lambda_{\mathfrak{C}})$ and each LS.R mapping to the same underlying AS.R mapping. -/
def alsrToASRFunctor : ALSRCat.{u} ⥤ ASRCat.{u} where
  obj X :=
    @ASRCat.mk X.toLSRegularCat.toLSRCat.carrier X.toLSRegularCat.toLSRCat.nonempty
      (asrOfLSR X.toLSRegularCat.toLSRCat.isConnected X.toLSRegularCat.isLSRegular)
      (isASRConnected_asrOfLSR X.toLSRegularCat.toLSRCat.isConnected X.toLSRegularCat.isLSRegular)
  map {X Y} f :=
    ⟨f.hom, isASRMap_asrOfLSR_of_isLSRMap
      X.toLSRegularCat.toLSRCat.isConnected X.toLSRegularCat.isLSRegular
      Y.toLSRegularCat.toLSRCat.isConnected Y.toLSRegularCat.isLSRegular f.isLSRMap⟩
  map_id _ := ASRCat.Hom.ext rfl; map_comp _ _ := ASRCat.Hom.ext rfl

/-- Inverse functor `asrToALSRFunctor` sending each AS.R space $(X, \Lambda)$ to
$(X, \mathfrak{C}_\Lambda)$ and each AS.R mapping to the same underlying LS.R mapping. -/
def asrToALSRFunctor : ASRCat.{u} ⥤ ALSRCat.{u} where
  obj Y :=
    ⟨⟨@LSRCat.mk Y.carrier Y.nonempty (asrLSR Y.asr)
      (isLSRConnected_asrLSR_iff.mpr Y.isConnected), isLSRegular_asrLSR Y.asr⟩,
      isALSRSpace_asrLSR Y.asr⟩
  map g := ⟨g.hom, isLSRMap_asrLSR_iff_isASRMap.mpr g.isASRMap⟩
  map_id _ := LSRCat.Hom.ext rfl; map_comp _ _ := LSRCat.Hom.ext rfl

private lemma alsrCat_mk_eq {T : Type u} (hne : Nonempty T) {ℭ₁ ℭ₂ : LargeScaleResemblance T}
    (hc₁ : IsLSRConnected ℭ₁) (hr₁ : IsLSRegular ℭ₁) (ha₁ : IsALSRSpace ℭ₁)
    (hc₂ : IsLSRConnected ℭ₂) (hr₂ : IsLSRegular ℭ₂) (ha₂ : IsALSRSpace ℭ₂) (hℭ : ℭ₁ = ℭ₂) :
    (⟨⟨@LSRCat.mk T hne ℭ₁ hc₁, hr₁⟩, ha₁⟩ : ALSRCat.{u}) =
      ⟨⟨@LSRCat.mk T hne ℭ₂ hc₂, hr₂⟩, ha₂⟩ := by subst hℭ; rfl
private lemma asrCat_mk_eq {T : Type u} (hne : Nonempty T) {Λ₁ Λ₂ : AsymptoticResemblance T}
    (hc₁ : IsASRConnected Λ₁) (hc₂ : IsASRConnected Λ₂) (hΛ : Λ₁ = Λ₂) :
    @ASRCat.mk T hne Λ₁ hc₁ = @ASRCat.mk T hne Λ₂ hc₂ := by subst hΛ; rfl
private lemma eqToHom_alsrCat_hom {T : Type u} (hne : Nonempty T)
    {ℭ₁ ℭ₂ : LargeScaleResemblance T}
    (hc₁ : IsLSRConnected ℭ₁) (hr₁ : IsLSRegular ℭ₁) (ha₁ : IsALSRSpace ℭ₁)
    (hc₂ : IsLSRConnected ℭ₂) (hr₂ : IsLSRegular ℭ₂) (ha₂ : IsALSRSpace ℭ₂) (hℭ : ℭ₁ = ℭ₂)
    (h : (⟨⟨@LSRCat.mk T hne ℭ₁ hc₁, hr₁⟩, ha₁⟩ : ALSRCat.{u}) =
      ⟨⟨@LSRCat.mk T hne ℭ₂ hc₂, hr₂⟩, ha₂⟩) :
    (CategoryTheory.eqToHom h : LSRCat.Hom (@LSRCat.mk T hne ℭ₁ hc₁)
      (@LSRCat.mk T hne ℭ₂ hc₂)).hom = id := by
  subst hℭ; have hrfl : h = rfl := Subsingleton.elim h rfl
  rw [hrfl, CategoryTheory.eqToHom_refl]; rfl
private lemma eqToHom_asrCat_hom {T : Type u} (hne : Nonempty T)
    {Λ₁ Λ₂ : AsymptoticResemblance T}
    (hc₁ : IsASRConnected Λ₁) (hc₂ : IsASRConnected Λ₂) (hΛ : Λ₁ = Λ₂)
    (h : @ASRCat.mk T hne Λ₁ hc₁ = @ASRCat.mk T hne Λ₂ hc₂) :
    (CategoryTheory.eqToHom h : ASRCat.Hom (@ASRCat.mk T hne Λ₁ hc₁)
      (@ASRCat.mk T hne Λ₂ hc₂)).hom = id := by
  subst hΛ; have hrfl : h = rfl := Subsingleton.elim h rfl
  rw [hrfl, CategoryTheory.eqToHom_refl]; rfl

/-- **Strict isomorphism of categories (left composite)**:
`alsrToASRFunctor ⋙ asrToALSRFunctor = 𝟭 ALSRCat`. -/
theorem alsrToASRFunctor_comp_asrToALSRFunctor :
    alsrToASRFunctor.{u} ⋙ asrToALSRFunctor.{u} = 𝟭 (ALSRCat.{u}) := by
  have hobj : ∀ X : ALSRCat.{u},
      (alsrToASRFunctor.{u} ⋙ asrToALSRFunctor.{u}).obj X = (𝟭 (ALSRCat.{u})).obj X := by
    rintro ⟨⟨⟨T, ℭ, hc⟩, hr⟩, ha⟩; rename_i hne
    exact alsrCat_mk_eq hne _ _ _ hc hr ha (eq_asrLSR_asrOfLSR_of_isALSRSpace hc ha).symm
  refine CategoryTheory.Functor.ext hobj fun X Y f ↦ ?_
  rcases X with ⟨⟨⟨TX, ℭX, hcX⟩, hrX⟩, haX⟩; rename_i hneX
  rcases Y with ⟨⟨⟨TY, ℭY, hcY⟩, hrY⟩, haY⟩; rename_i hneY
  let X₀ : ALSRCat.{u} := ⟨⟨@LSRCat.mk TX hneX ℭX hcX, hrX⟩, haX⟩
  let Y₀ : ALSRCat.{u} := ⟨⟨@LSRCat.mk TY hneY ℭY hcY, hrY⟩, haY⟩
  have hX := eqToHom_alsrCat_hom hneX _ _ _ hcX hrX haX
    (eq_asrLSR_asrOfLSR_of_isALSRSpace hcX haX).symm (hobj X₀)
  have hY := eqToHom_alsrCat_hom hneY hcY hrY haY _ _ _
    (eq_asrLSR_asrOfLSR_of_isALSRSpace hcY haY) (hobj Y₀).symm
  refine LSRCat.Hom.ext (funext fun x : TX ↦ ?_)
  let gX : TX → TX := (CategoryTheory.eqToHom (hobj X₀) : LSRCat.Hom _ _).hom
  let gY : TY → TY := (CategoryTheory.eqToHom (hobj Y₀).symm : LSRCat.Hom _ _).hom
  exact ((congrArg (fun u : TX ↦ gY (f.hom u)) (congrFun hX x)).trans (congrFun hY (f.hom x))).symm

/-- **Strict isomorphism of categories (right composite)**:
`asrToALSRFunctor ⋙ alsrToASRFunctor = 𝟭 ASRCat`. -/
theorem asrToALSRFunctor_comp_alsrToASRFunctor :
    asrToALSRFunctor.{u} ⋙ alsrToASRFunctor.{u} = 𝟭 (ASRCat.{u}) := by
  have hobj : ∀ Y : ASRCat.{u},
      (asrToALSRFunctor.{u} ⋙ alsrToASRFunctor.{u}).obj Y = (𝟭 (ASRCat.{u})).obj Y := by
    rintro ⟨T, Λ, hc⟩; rename_i hne
    exact asrCat_mk_eq hne _ hc (asrOfLSR_asrLSR_eq hc)
  refine CategoryTheory.Functor.ext hobj fun X Y f ↦ ?_
  rcases X with ⟨TX, ΛX, hcX⟩; rename_i hneX
  rcases Y with ⟨TY, ΛY, hcY⟩; rename_i hneY
  let X₀ : ASRCat.{u} := @ASRCat.mk TX hneX ΛX hcX
  let Y₀ : ASRCat.{u} := @ASRCat.mk TY hneY ΛY hcY
  have hX := eqToHom_asrCat_hom hneX _ hcX (asrOfLSR_asrLSR_eq hcX) (hobj X₀)
  have hY := eqToHom_asrCat_hom hneY hcY _ (asrOfLSR_asrLSR_eq hcY).symm (hobj Y₀).symm
  refine ASRCat.Hom.ext (funext fun x : TX ↦ ?_)
  let gX : TX → TX := (CategoryTheory.eqToHom (hobj X₀) : ASRCat.Hom _ _).hom
  let gY : TY → TY := (CategoryTheory.eqToHom (hobj Y₀).symm : ASRCat.Hom _ _).hom
  exact ((congrArg (fun u : TX ↦ gY (f.hom u)) (congrFun hX x)).trans (congrFun hY (f.hom x))).symm

/-- Bundled equivalence of categories `ALSRCat ≌ ASRCat` induced by `alsrToASRFunctor` and
`asrToALSRFunctor`. -/
def alsrCatEquivASRCat : ALSRCat.{u} ≌ ASRCat.{u} where
  functor := alsrToASRFunctor.{u}; inverse := asrToALSRFunctor.{u}
  unitIso := NatIso.ofComponents
    (fun X ↦
      { hom := ⟨id, by
          dsimp only [Functor.id_obj, Functor.comp_obj, alsrToASRFunctor, asrToALSRFunctor]
          rw [← eq_asrLSR_asrOfLSR_of_isALSRSpace X.toLSRegularCat.toLSRCat.isConnected
            X.isALSRSpace]; exact IsLSRMap.id⟩
        inv := ⟨id, by
          dsimp only [Functor.id_obj, Functor.comp_obj, alsrToASRFunctor, asrToALSRFunctor]
          rw [← eq_asrLSR_asrOfLSR_of_isALSRSpace X.toLSRegularCat.toLSRCat.isConnected
            X.isALSRSpace]; exact IsLSRMap.id⟩
        hom_inv_id := LSRCat.Hom.ext rfl
        inv_hom_id := LSRCat.Hom.ext rfl })
    (fun _ ↦ LSRCat.Hom.ext rfl)
  counitIso := NatIso.ofComponents
    (fun Y ↦
      { hom := ⟨id, by
          dsimp only [Functor.id_obj, Functor.comp_obj, alsrToASRFunctor, asrToALSRFunctor]
          rw [asrOfLSR_asrLSR_eq Y.isConnected]; exact IsASRMap.id⟩
        inv := ⟨id, by
          dsimp only [Functor.id_obj, Functor.comp_obj, alsrToASRFunctor, asrToALSRFunctor]
          rw [asrOfLSR_asrLSR_eq Y.isConnected]; exact IsASRMap.id⟩
        hom_inv_id := ASRCat.Hom.ext rfl
        inv_hom_id := ASRCat.Hom.ext rfl })
    (fun _ ↦ ASRCat.Hom.ext rfl)
  functor_unitIso_comp _ := ASRCat.Hom.ext rfl

/-- Reflector functor $\mathbf{R} \to \mathbf{A}$ (`LSRegularCat ⥤ ALSRCat`) sending $(X,
\mathfrak{C})$ to $(X, \tilde{\mathfrak{C}})$ where $\tilde{\mathfrak{C}} =
\mathfrak{C}_{\lambda_{\mathfrak{C}}}$. -/
@[expose] def lsRegularReflectorFunctor : LSRegularCat.{u} ⥤ ALSRCat.{u} where
  obj X :=
    let Λ := asrOfLSR X.toLSRCat.isConnected X.isLSRegular
    ⟨⟨@LSRCat.mk X.toLSRCat.carrier X.toLSRCat.nonempty (asrLSR Λ)
      (isLSRConnected_asrLSR_iff.mpr
        (isASRConnected_asrOfLSR X.toLSRCat.isConnected X.isLSRegular)),
      isLSRegular_asrLSR Λ⟩, isALSRSpace_asrLSR Λ⟩
  map {X Y} f :=
    ⟨f.hom, isLSRMap_asrLSR_iff_isASRMap.mpr
      (isASRMap_asrOfLSR_of_isLSRMap X.toLSRCat.isConnected X.isLSRegular
        Y.toLSRCat.isConnected Y.isLSRegular f.isLSRMap)⟩
  map_id _ := LSRCat.Hom.ext rfl; map_comp _ _ := LSRCat.Hom.ext rfl

/-- Explicit pairwise description of the reflected LS.R $\tilde{\mathfrak{C}}$. -/
@[simp, grind =] theorem mem_lsr_lsRegularReflectorFunctor_obj_iff {X : LSRegularCat.{u}}
    {𝒜 : Set (Set X.toLSRCat.carrier)} :
    𝒜 ∈ (lsRegularReflectorFunctor.obj X).toLSRegularCat.toLSRCat.lsr ↔
      ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ({A, B} : Set (Set X.toLSRCat.carrier)) ∈ X.toLSRCat.lsr := by
  change 𝒜 ∈ asrLSR (asrOfLSR X.toLSRCat.isConnected X.isLSRegular) ↔ _
  simp only [mem_asrLSR_iff, asrOfLSR_rel_iff]

/-- Reflection adjunction `lsRegularReflectorFunctor ⊣ alsrToLSRegularFunctor` exhibiting A-LS.R
spaces as a reflective subcategory of LS-regular LS.R spaces. -/
def lsRegularReflectorAdjunction :
    lsRegularReflectorFunctor.{u} ⊣ alsrToLSRegularFunctor.{u} where
  unit :=
    { app := fun X ↦
        ⟨id, by
          dsimp only [Functor.id_obj, Functor.comp_obj, lsRegularReflectorFunctor,
            alsrToLSRegularFunctor]
          refine isLSRMap_iff.mpr ⟨fun _ hB ↦
            isASRBounded_asrOfLSR_iff.mp (isLSRBounded_asrLSR_iff.mp hB), fun _ h𝒜 ↦ ?_⟩
          rw [imageFamily_id]
          exact LargeScaleResemblance.le_iff.mp
            (le_asrLSR_asrOfLSR X.toLSRCat.isConnected X.isLSRegular) h𝒜⟩
      naturality := fun _ _ _ ↦ LSRCat.Hom.ext rfl }
  counit :=
    { app := fun Y ↦
        ⟨id, by
          dsimp only [Functor.id_obj, Functor.comp_obj, lsRegularReflectorFunctor,
            alsrToLSRegularFunctor]
          rw [← eq_asrLSR_asrOfLSR_of_isALSRSpace Y.toLSRegularCat.toLSRCat.isConnected
            Y.isALSRSpace]; exact IsLSRMap.id⟩
      naturality := fun _ _ _ ↦ LSRCat.Hom.ext rfl }
  left_triangle_components _ := LSRCat.Hom.ext rfl
  right_triangle_components _ := LSRCat.Hom.ext rfl

/-- **Reflectivity of A-LS.R spaces inside LS-regular LS.R spaces**: the full subcategory inclusion
`alsrToLSRegularFunctor : ALSRCat ⥤ LSRegularCat` is a reflective functor. -/
instance instReflectiveAlsrToLSRegularFunctor :
    CategoryTheory.Reflective (alsrToLSRegularFunctor.{u}) where
  L := lsRegularReflectorFunctor.{u}; adj := lsRegularReflectorAdjunction.{u}

/-- Disconnected LS-regular A-LS.R structure on `Fin 2`: a family `𝒜` belongs to
`finTwoOneParityLSR` iff all members of `𝒜` agree on membership of `1 : Fin 2`. -/
def finTwoOneParityLSR : LargeScaleResemblance (Fin 2) where
  carrier := {𝒜 : Set (Set (Fin 2)) | ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ((1 : Fin 2) ∈ A ↔ (1 : Fin 2) ∈ B)}
  isLargeScaleResemblance :=
    { singleton_mem := fun _ _ h₁ _ h₂ ↦ by rw [mem_singleton_iff.mp h₁, mem_singleton_iff.mp h₂]
      subset_mem := fun _ _ h𝒜 hsub A hA B hB ↦ h𝒜 A (hsub hA) B (hsub hB)
      union_mem_of_inter_nonempty := fun _ _ h𝒜 hℬ ⟨C, hC𝒜, hCℬ⟩ S hS T hT ↦ by
        rcases hS with hS | hS <;> rcases hT with hT | hT
        · exact h𝒜 S hS T hT
        · exact (h𝒜 S hS C hC𝒜).trans (hℬ C hCℬ T hT)
        · exact (hℬ S hS C hCℬ).trans (h𝒜 C hC𝒜 T hT)
        · exact hℬ S hS T hT
      familyJoin_mem := fun _ _ h𝒜 hℬ _ h₁ _ h₂ ↦ by
        rcases h₁ with ⟨A₁, hA₁, B₁, hB₁, rfl⟩
        rcases h₂ with ⟨A₂, hA₂, B₂, hB₂, rfl⟩
        simp only [mem_union]
        exact or_congr (h𝒜 A₁ hA₁ A₂ hA₂) (hℬ B₁ hB₁ B₂ hB₂) }

@[simp, grind =] theorem mem_finTwoOneParityLSR_iff {𝒜 : Set (Set (Fin 2))} :
    𝒜 ∈ finTwoOneParityLSR ↔ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ((1 : Fin 2) ∈ A ↔ (1 : Fin 2) ∈ B) := Iff.rfl

/-- `finTwoOneParityLSR` is LS-regular. -/
theorem isLSRegular_finTwoOneParityLSR : IsLSRegular finTwoOneParityLSR := by
  refine isLSRegular_iff.mpr fun 𝒜 h𝒜 A₁ A₂ _ _ hU ↦ ?_
  let 𝒜₁ : Set (Set (Fin 2)) := {S : Set (Fin 2) | (1 : Fin 2) ∈ S ↔ (1 : Fin 2) ∈ A₁}
  let 𝒜₂ : Set (Set (Fin 2)) := {T : Set (Fin 2) | (1 : Fin 2) ∈ T ↔ (1 : Fin 2) ∈ A₂}
  have h𝒜₁ : 𝒜₁ ∈ finTwoOneParityLSR :=
    mem_finTwoOneParityLSR_iff.mpr fun _ hS _ hT ↦ hS.trans hT.symm
  have h𝒜₂ : 𝒜₂ ∈ finTwoOneParityLSR :=
    mem_finTwoOneParityLSR_iff.mpr fun _ hS _ hT ↦ hS.trans hT.symm
  refine ⟨𝒜₁, h𝒜₁, 𝒜₂, h𝒜₂, Iff.rfl, Iff.rfl, fun B hB ↦ ?_⟩
  have hBA : (1 : Fin 2) ∈ B ↔ (1 : Fin 2) ∈ A₁ ∪ A₂ := h𝒜 B hB (A₁ ∪ A₂) hU
  by_cases h1B : (1 : Fin 2) ∈ B
  · rcases (mem_union _ _ _).mp (hBA.mp h1B) with h1A₁ | h1A₂
    · by_cases h1A₂ : (1 : Fin 2) ∈ A₂
      · exact ⟨B, iff_of_true h1B h1A₁, B, iff_of_true h1B h1A₂, (union_self B).symm⟩
      · exact ⟨B, iff_of_true h1B h1A₁, B \ {1},
          iff_of_false (fun h ↦ h.2 rfl) h1A₂, (union_eq_self_of_subset_right sdiff_subset).symm⟩
    · by_cases h1A₁ : (1 : Fin 2) ∈ A₁
      · exact ⟨B, iff_of_true h1B h1A₁, B, iff_of_true h1B h1A₂, (union_self B).symm⟩
      · exact ⟨B \ {1}, iff_of_false (fun h ↦ h.2 rfl) h1A₁, B,
          iff_of_true h1B h1A₂, (union_eq_self_of_subset_left sdiff_subset).symm⟩
  · have hnot : ¬ ((1 : Fin 2) ∈ A₁ ∨ (1 : Fin 2) ∈ A₂) := fun h ↦ h1B (hBA.mpr h)
    exact ⟨B, iff_of_false h1B fun h ↦ hnot (Or.inl h),
      B, iff_of_false h1B fun h ↦ hnot (Or.inr h), (union_self B).symm⟩

/-- `finTwoOneParityLSR` is an A-LS.R space. -/
theorem isALSRSpace_finTwoOneParityLSR : IsALSRSpace finTwoOneParityLSR :=
  ⟨isLSRegular_finTwoOneParityLSR, fun _ hpair A hA B hB ↦
    mem_finTwoOneParityLSR_iff.mp (hpair A hA B hB) A (Or.inl rfl) B (Or.inr rfl)⟩

/-- `finTwoOneParityLSR` is not connected (`¬ IsLSRConnected finTwoOneParityLSR`). -/
theorem not_isLSRConnected_finTwoOneParityLSR : ¬ IsLSRConnected finTwoOneParityLSR := fun hc ↦ by
  have h := mem_finTwoOneParityLSR_iff.mp (isLSRConnected_iff.mp hc 0 1) {0} (Or.inl rfl)
    {1} (Or.inr rfl)
  simp at h

/-- **Connectedness is necessary in `asrOfLSR`**: on `Fin 2`, the pair relation of the
disconnected A-LS.R space `finTwoOneParityLSR` fails `AsymptoticResemblance.exists_union_split`
for `A₁ = {0}`, `A₂ = {1}`, `B = {1}`. -/
theorem not_exists_union_split_pair_mem_finTwoOneParityLSR :
    let Rel : Set (Fin 2) → Set (Fin 2) → Prop :=
      fun A B ↦ ({A, B} : Set (Set (Fin 2))) ∈ finTwoOneParityLSR
    Rel ({0} ∪ {1}) {1} ∧
      ¬ ∃ B₁ B₂ : Set (Fin 2),
        B₁.Nonempty ∧ B₂.Nonempty ∧ ({1} : Set (Fin 2)) = B₁ ∪ B₂ ∧ Rel {0} B₁ ∧ Rel {1} B₂ := by
  refine ⟨mem_finTwoOneParityLSR_iff.mpr fun S hS T hT ↦ ?_, ?_⟩
  · rcases hS with rfl | hS <;> rcases hT with rfl | hT
    · exact Iff.rfl
    · rw [mem_singleton_iff.mp hT]; exact iff_of_true (Or.inr rfl) rfl
    · rw [mem_singleton_iff.mp hS]; exact iff_of_true rfl (Or.inr rfl)
    · rw [mem_singleton_iff.mp hS, mem_singleton_iff.mp hT]
  · rintro ⟨B₁, _, ⟨x, hxB₁⟩, _, hBeq, h0B₁, _⟩
    have hx1 : x = 1 := mem_singleton_iff.mp (hBeq ▸ Or.inl hxB₁)
    have h1B₁ : (1 : Fin 2) ∈ B₁ := hx1 ▸ hxB₁
    have h := (mem_finTwoOneParityLSR_iff.mp h0B₁ {0} (Or.inl rfl) B₁ (Or.inr rfl)).mpr h1B₁
    simp at h

/-- **Nonemptiness and connectedness scope for Theorem 6.11(i)**: `ULift Empty` carries an AS.R
structure whereas every `LSRCat` carrier is nonempty, and `(Fin 2, @asrOfCoarse (Fin 2) ⊥)` is a
disconnected AS.R whose induced `asrLSR` is not connected (`IsLSRConnected`). -/
theorem not_isASRConnected_discrete_finTwo :
    let Λ : AsymptoticResemblance (Fin 2) := @asrOfCoarse (Fin 2) ⊥
    ¬ IsASRConnected Λ ∧ ¬ IsLSRConnected (asrLSR Λ) ∧
      Nonempty (AsymptoticResemblance (ULift.{u} Empty)) ∧
      ∀ X : LSRCat.{u}, ¬ IsEmpty X.carrier := by
  let Λ : AsymptoticResemblance (Fin 2) := @asrOfCoarse (Fin 2) ⊥
  have hdisc : ¬ IsASRConnected Λ := fun hc ↦ by
    rcases (@asrOfCoarse_rel_iff (Fin 2) ⊥ {0} {1}).mp (hc 0 1) with ⟨E, hE, h01, _⟩
    obtain ⟨u, hu, hu0⟩ := h01 rfl
    have heq : (u : Fin 2) = 0 := SetRel.mem_id.mp (@CoarseSpace.isControlled_bot_iff _ E |>.mp
      hE hu0)
    have hu1 : u = 1 := mem_singleton_iff.mp hu
    exact absurd (hu1.symm.trans heq) (by decide)
  exact ⟨hdisc, fun hc ↦ hdisc (isLSRConnected_asrLSR_iff.mp hc),
    ⟨@asrOfCoarse (ULift.{u} Empty) ⊥⟩, fun X ↦ not_isEmpty_of_nonempty X.carrier⟩

end ALSRAndCategories

end Papers.arxiv_2301_09092
