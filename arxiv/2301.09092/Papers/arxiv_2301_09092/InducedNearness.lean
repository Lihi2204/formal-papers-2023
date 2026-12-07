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

public import Mathlib.Topology.Instances.Nat
public import Papers.arxiv_2301_09092.TopologicalLSR

/-!
# Induced Nearness Structures, Higson Corona Intersections, and Bunches

This module formalizes the second half of Section 4 of Shahab Kalantari, *"A concept for
resemblance in large scale geometry"* (`arXiv:2301.09092v1`), under standard Lean axioms,
covering nearness structures induced by large scale resemblances, Herrlich nearness under coarse
compatibility, Higson corona intersection criteria and the dyadic-power counterexample on
$\mathbb{N}$, bunches and near clusters, and the non-compactness characterization separating
metric induced nearness from compactification topological nearness.

## Main declarations

- `inducedNearness`, `nearnessClosure_inducedNearness_eq`,
  `nearnessClosure_inducedNearness_eq_closure`, `entourageBallFamily`,
  `entourageBallFamily_mem_coarseLSR`, `exists_entourageBallFamily_superset_of_mem_coarseLSR`:
  the collection $\mathfrak{N}_{\mathfrak{C}}$ induced by an LS.R $\mathfrak{C}$, its Čech
  preclosure formula, and the entourage ball families $\mathcal{N}_E(L)$ generating
  $\mathfrak{C}_{\mathcal{E}}$.
- `isNearness_inducedNearness_coarseLSR`, `nearnessTopology_inducedNearness_coarseLSR_eq`,
  `nearnessTopology_inducedNearness_coarseLSR_eq_iff_r0Space`, `SierpinskiBool`,
  `not_nearnessTopology_inducedNearness_coarseLSR_eq_sierpinskiBool`,
  `isHerrlichNearness_inducedNearness_coarseLSR_of_isCompatibleCoarse`,
  `isHerrlichNearness_inducedNearness_coarseLSR`,
  `mem_inducedNearness_onePoint_discreteReal_iff`,
  `isHerrlichNearness_inducedNearness_onePoint_discreteReal`: nearness axioms and $R_0$ topology
  recovery for $\mathfrak{N}_{\mathfrak{C}_{\mathcal{E}}}$, the Sierpiński counterexample without
  `R0Space`, Herrlich nearness on compatible/proper coarse spaces, and the one-point
  compactification nearness on discrete $\mathbb{R}$.
- `higson_closure_iInter_nonempty_of_mem_inducedNearness_coarseLSR`,
  `higsonCorona_iInter_nonempty_of_mem_inducedNearness_coarseLSR`,
  `singleton_zero_mem_inducedNearness_and_higsonCorona_eq_empty_real`, `dyadicMultiplePowers`,
  `dyadicNearnessCounterFamily`, `higsonCorona_iInter_dyadicNearnessCounterFamily_nonempty`,
  `dyadicNearnessCounterFamily_notMem_inducedNearness_metricLSR`: Higson compactification and
  corona intersection theorems on proper coarse spaces, the singleton counterexample on
  $\mathbb{R}$ when $\bigcap_{A \in \mathcal{A}} \overline{A} \neq \emptyset$, and the dyadic
  counterexample refuting the converse on $\mathbb{N}$.
- `IsBunch`, `IsNearCluster`, `iInter_closure_nonempty_of_isBunch_inducedNearness_metricLSR`,
  `not_subset_of_isBunch_inducedNearness_metricLSR`,
  `not_subset_of_isNearCluster_inducedNearness_metricLSR`,
  `exists_mem_inducedNearness_metricLSR_nat_not_subset_bunch`, `topologicalNearness`,
  `isNearness_topologicalNearness`, `isHerrlichNearness_topologicalNearness`,
  `exists_isBunch_topologicalNearness_superset`,
  `inducedNearness_metricLSR_ne_topologicalNearness_of_not_compactSpace`,
  `inducedNearness_metricLSR_ne_topologicalNearness_iff_not_compactSpace`,
  `isHausdorffCompactification_id_unitInterval`,
  `inducedNearness_metricLSR_eq_topologicalNearness_unitInterval`: bunches, near clusters, absence
  of bunches containing free near families in metric spaces (with an explicit witness on
  $\mathbb{N}$), topological nearness associated with a compactification, and the exact
  non-compactness characterization with the unit-interval counterexample on $[0, 1]$.

## Source correspondence

- `main.tex`, Section 4 (§4, lines 288–353):
  - Definition 4.6 and $\mathcal{N}_E(L)$ Corollary 4.7 (288–298): `inducedNearness`,
    `entourageBallFamily`, `entourageBallFamily_mem_coarseLSR`,
    `exists_entourageBallFamily_superset_of_mem_coarseLSR`.
  - Coarse induced nearness theorem (299–304): `isNearness_inducedNearness_coarseLSR`,
    `nearnessTopology_inducedNearness_coarseLSR_eq`,
    `nearnessTopology_inducedNearness_coarseLSR_eq_iff_r0Space`,
    `not_nearnessTopology_inducedNearness_coarseLSR_eq_sierpinskiBool`.
  - Herrlich nearness corollary and discrete $\mathbb{R}$ example (305–316):
    `isHerrlichNearness_inducedNearness_coarseLSR_of_isCompatibleCoarse`,
    `isHerrlichNearness_inducedNearness_coarseLSR`, `mem_inducedNearness_onePoint_discrete_iff`,
    `mem_inducedNearness_onePoint_discreteReal_iff`,
    `isHerrlichNearness_inducedNearness_onePoint_discreteReal`.
  - Proposition 4.11 and dyadic $\mathbb{N}$ Example 4.12 (317–330):
    `higson_closure_iInter_nonempty_of_mem_inducedNearness_coarseLSR`,
    `higsonCorona_iInter_nonempty_of_mem_inducedNearness_coarseLSR`,
    `singleton_zero_mem_inducedNearness_and_higsonCorona_eq_empty_real`, `dyadicMultiplePowers`,
    `dyadicNearnessCounterFamily`, `higsonCorona_iInter_dyadicNearnessCounterFamily_nonempty`,
    `dyadicNearnessCounterFamily_notMem_inducedNearness_metricLSR`.
  - Bunches, near clusters, Proposition 4.14, and Corollary 4.15 (331–353): `IsBunch`,
    `IsNearCluster`, `iInter_closure_nonempty_of_isBunch_inducedNearness_metricLSR`,
    `not_subset_of_isBunch_inducedNearness_metricLSR`, `topologicalNearness`,
    `isNearness_topologicalNearness`, `isHerrlichNearness_topologicalNearness`,
    `exists_isBunch_topologicalNearness_superset`,
    `inducedNearness_metricLSR_ne_topologicalNearness_of_not_compactSpace`,
    `inducedNearness_metricLSR_ne_topologicalNearness_iff_not_compactSpace`,
    `inducedNearness_metricLSR_eq_topologicalNearness_unitInterval`.
-/

public section

namespace Papers.arxiv_2301_09092

open Set Filter Function Topology BoundedContinuousFunction
open scoped SetRel Topology BoundedContinuousFunction ENNReal

universe u v

/-! ### 1. Induced nearness $\mathfrak{N}_{\mathfrak{C}}$ and entourage ball families -/

section InducedNearnessAndBalls

/-- The subset-family collection $\mathfrak{N}_{\mathfrak{C}}$ induced on a topological space $X$
by a large scale resemblance $\mathfrak{C}$: $\mathcal{A} \in \mathfrak{N}_{\mathfrak{C}}$ iff
$\bigcap_{A \in \mathcal{A}} \overline{A} \neq \emptyset$ or some $\mathcal{B} \in \mathfrak{C}$
consisting solely of $\mathfrak{C}$-unbounded subsets corefines $\mathcal{A}$. -/
@[expose] def inducedNearness {X : Type*} [TopologicalSpace X] (ℭ : LargeScaleResemblance X) :
    Set (Set (Set X)) :=
  {𝒜 : Set (Set X) |
    (⋂ A ∈ 𝒜, closure A).Nonempty ∨
      ∃ ℬ ∈ ℭ, (∀ B ∈ ℬ, ¬ IsLSRBounded ℭ B) ∧ Corefines ℬ 𝒜}
theorem inducedNearness_def {X : Type*} [TopologicalSpace X] (ℭ : LargeScaleResemblance X) :
    inducedNearness ℭ =
      {𝒜 : Set (Set X) |
        (⋂ A ∈ 𝒜, closure A).Nonempty ∨
          ∃ ℬ ∈ ℭ, (∀ B ∈ ℬ, ¬ IsLSRBounded ℭ B) ∧ Corefines ℬ 𝒜} := rfl
@[simp, grind =] theorem mem_inducedNearness_iff {X : Type*} [TopologicalSpace X]
    {ℭ : LargeScaleResemblance X} {𝒜 : Set (Set X)} :
    𝒜 ∈ inducedNearness ℭ ↔
      (⋂ A ∈ 𝒜, closure A).Nonempty ∨
        ∃ ℬ ∈ ℭ, (∀ B ∈ ℬ, ¬ IsLSRBounded ℭ B) ∧ Corefines ℬ 𝒜 := Iff.rfl
/-- Every family whose closures have nonempty intersection belongs to `inducedNearness ℭ`. -/
theorem mem_inducedNearness_of_iInter_closure_nonempty {X : Type*} [TopologicalSpace X]
    {ℭ : LargeScaleResemblance X} {𝒜 : Set (Set X)} (h : (⋂ A ∈ 𝒜, closure A).Nonempty) :
    𝒜 ∈ inducedNearness ℭ := Or.inl h
/-- Every family with nonempty set-theoretic intersection belongs to `inducedNearness ℭ`. -/
theorem mem_inducedNearness_of_sInter_nonempty {X : Type*} [TopologicalSpace X]
    {ℭ : LargeScaleResemblance X} {𝒜 : Set (Set X)} (h : (⋂₀ 𝒜).Nonempty) :
    𝒜 ∈ inducedNearness ℭ :=
  let ⟨x, hx⟩ := h; Or.inl ⟨x, mem_iInter₂.mpr fun A hA ↦ subset_closure (hx A hA)⟩
/-- The empty subset family belongs to `inducedNearness ℭ`. -/
@[grind .] theorem empty_mem_inducedNearness {X : Type*} [TopologicalSpace X]
    (ℭ : LargeScaleResemblance X) : (∅ : Set (Set X)) ∈ inducedNearness ℭ :=
  Or.inr ⟨∅, ℭ.empty_mem, fun _ hB ↦ False.elim hB, fun _ hA ↦ False.elim hA⟩
/-- `inducedNearness ℭ` is upward closed under `Corefines`. -/
theorem mem_inducedNearness_of_corefines {X : Type*} [TopologicalSpace X]
    {ℭ : LargeScaleResemblance X} {𝒜 𝒟 : Set (Set X)} (h𝒜 : 𝒜 ∈ inducedNearness ℭ)
    (hcoref : Corefines 𝒜 𝒟) : 𝒟 ∈ inducedNearness ℭ := by
  rcases mem_inducedNearness_iff.mp h𝒜 with ⟨x, hx⟩ | ⟨ℬ, hℬ, hub, hℬ𝒜⟩
  · refine Or.inl ⟨x, mem_iInter₂.mpr fun D hD ↦ ?_⟩
    obtain ⟨A, hA, hAD⟩ := hcoref D hD; exact closure_mono hAD (mem_iInter₂.mp hx A hA)
  · exact Or.inr ⟨ℬ, hℬ, hub, hℬ𝒜.trans hcoref⟩
/-- `inducedNearness ℭ` is downward closed under subfamily inclusion. -/
theorem mem_inducedNearness_of_subset {X : Type*} [TopologicalSpace X]
    {ℭ : LargeScaleResemblance X} {𝒜 𝒟 : Set (Set X)} (h𝒜 : 𝒜 ∈ inducedNearness ℭ)
    (hsub : 𝒟 ⊆ 𝒜) : 𝒟 ∈ inducedNearness ℭ :=
  mem_inducedNearness_of_corefines h𝒜 (Corefines.of_superset hsub)
/-- No member of `inducedNearness ℭ` contains the empty subset $\emptyset$. -/
theorem empty_notMem_of_mem_inducedNearness {X : Type*} [TopologicalSpace X]
    {ℭ : LargeScaleResemblance X} {𝒜 : Set (Set X)} (h𝒜 : 𝒜 ∈ inducedNearness ℭ) :
    (∅ : Set X) ∉ 𝒜 := by
  intro hemp
  rcases mem_inducedNearness_iff.mp h𝒜 with ⟨x, hx⟩ | ⟨ℬ, _, hub, hcoref⟩
  · have hx_emp := mem_iInter₂.mp hx ∅ hemp; rw [closure_empty] at hx_emp; exact hx_emp
  · obtain ⟨B, hB, hBe⟩ := hcoref ∅ hemp
    exact hub B hB (subset_empty_iff.mp hBe ▸ isLSRBounded_empty ℭ)

/-- For every LS.R $\mathfrak{C}$ on a topological space $X$, the preclosure operator of
`inducedNearness ℭ` maps $A$ to $\{x \in X \mid \overline{\{x\}} \cap \overline{A} \neq
\emptyset\}$. -/
theorem nearnessClosure_inducedNearness_eq {X : Type*} [TopologicalSpace X]
    (ℭ : LargeScaleResemblance X) (A : Set X) :
    nearnessClosure (inducedNearness ℭ) A =
      {x : X | (closure ({x} : Set X) ∩ closure A).Nonempty} := by
  ext x; rw [mem_nearnessClosure_iff, mem_inducedNearness_iff, mem_ofPred_eq]
  have hiInter : (⋂ S ∈ ({{x}, A} : Set (Set X)), closure S) = closure {x} ∩ closure A := by
    ext y; simp only [mem_iInter, mem_insert_iff, mem_singleton_iff, mem_inter_iff]
    exact ⟨fun h ↦ ⟨h {x} (Or.inl rfl), h A (Or.inr rfl)⟩,
      fun ⟨hx', hA'⟩ S hS ↦ hS.elim (fun h ↦ h ▸ hx') (fun h ↦ h ▸ hA')⟩
  rw [hiInter]; refine ⟨fun h ↦ h.elim id fun ⟨ℬ, _, hub, hcoref⟩ ↦ ?_, Or.inl⟩
  obtain ⟨B, hB, hBx⟩ := (corefines_iff.mp hcoref) {x} (Or.inl rfl)
  rcases subset_singleton_iff_eq.mp hBx with rfl | rfl
  · exact False.elim (hub ∅ hB (isLSRBounded_empty ℭ))
  · exact False.elim (hub {x} hB (isLSRBounded_singleton ℭ x))

/-- On an $R_0$ topological space $X$, `nearnessClosure (inducedNearness ℭ)` coincides with
topological closure for every LS.R $\mathfrak{C}$. -/
theorem nearnessClosure_inducedNearness_eq_closure {X : Type*} [TopologicalSpace X] [R0Space X]
    (ℭ : LargeScaleResemblance X) (A : Set X) :
    nearnessClosure (inducedNearness ℭ) A = closure A := by
  rw [nearnessClosure_inducedNearness_eq]; ext x
  refine ⟨fun ⟨y, hyx, hyA⟩ ↦ ?_, fun hx ↦ ⟨x, subset_closure (mem_singleton x), hx⟩⟩
  have hyx_spec : y ⤳ x := (specializes_iff_mem_closure.mpr hyx).symm
  exact isClosed_closure.closure_subset_iff.mpr (singleton_subset_iff.mpr hyA)
    (specializes_iff_mem_closure.mp hyx_spec)

/-- The **entourage ball family** $\mathcal{N}_E(L) = \{L' \subseteq X \mid L \subseteq E(L') \land
L' \subseteq E(L)\}$ centered at $L \subseteq X$ for a binary relation $E$ on $X$. -/
@[expose] def entourageBallFamily {X : Type*} (E : SetRel X X) (L : Set X) : Set (Set X) :=
  {L' : Set X | L ⊆ E.image L' ∧ L' ⊆ E.image L}
theorem entourageBallFamily_def {X : Type*} (E : SetRel X X) (L : Set X) :
    entourageBallFamily E L = {L' : Set X | L ⊆ E.image L' ∧ L' ⊆ E.image L} := rfl
@[simp, grind =] theorem mem_entourageBallFamily_iff {X : Type*} {E : SetRel X X} {L L' : Set X} :
    L' ∈ entourageBallFamily E L ↔ L ⊆ E.image L' ∧ L' ⊆ E.image L := Iff.rfl
/-- Monotonicity of `entourageBallFamily` in the entourage relation. -/
theorem entourageBallFamily_mono {X : Type*} {E₁ E₂ : SetRel X X} (h : E₁ ⊆ E₂) (L : Set X) :
    entourageBallFamily E₁ L ⊆ entourageBallFamily E₂ L :=
  fun _ ⟨h₁, h₂⟩ ↦ ⟨h₁.trans (SetRel.image_subset_image_left h),
    h₂.trans (SetRel.image_subset_image_left h)⟩
/-- Whenever `SetRel.id ⊆ E`, $L$ belongs to `entourageBallFamily E L`. -/
theorem self_mem_entourageBallFamily {X : Type*} {E : SetRel X X} (hE : SetRel.id ⊆ E)
    (L : Set X) : L ∈ entourageBallFamily E L :=
  ⟨fun x hx ↦ ⟨x, hx, hE rfl⟩, fun x hx ↦ ⟨x, hx, hE rfl⟩⟩
/-- For every controlled entourage $E$ in a coarse space $X$ and every $L \subseteq X$,
`entourageBallFamily E L` belongs to `coarseLSR X`. -/
theorem entourageBallFamily_mem_coarseLSR {X : Type*} [CoarseSpace X] {E : SetRel X X}
    (hE : CoarseSpace.IsControlled E) (L : Set X) :
    entourageBallFamily E L ∈ coarseLSR X := by
  refine mem_coarseLSR_iff.mpr ⟨E ○ E, hE.comp hE, fun A hA B hB a ha ↦ ?_⟩
  rcases (mem_entourageBallFamily_iff.mp hA).2 ha with ⟨x, hxL, hxa⟩
  rcases (mem_entourageBallFamily_iff.mp hB).1 hxL with ⟨b, hbB, hbx⟩
  exact ⟨b, hbB, x, hbx, hxa⟩

/-- Every family $\mathcal{A} \in \mathrm{coarseLSR}(X)$ is uniformly contained in
`entourageBallFamily E L` for all $L \in \mathcal{A}$ with respect to a single controlled symmetric
entourage $E$. -/
theorem exists_entourageBallFamily_superset_of_mem_coarseLSR {X : Type*} [CoarseSpace X]
    {𝒜 : Set (Set X)} (h𝒜 : 𝒜 ∈ coarseLSR X) :
    ∃ E : SetRel X X, CoarseSpace.IsControlled E ∧ E.IsSymm ∧
      ∀ L ∈ 𝒜, 𝒜 ⊆ entourageBallFamily E L := by
  rcases mem_coarseLSR_iff.mp h𝒜 with ⟨E₀, hE₀, hsub⟩
  let E : SetRel X X := SetRel.id ∪ E₀ ∪ E₀.inv
  have hE₀E : E₀ ⊆ E := subset_union_right.trans subset_union_left
  exact ⟨E, hE₀.symm_refl_superset, CoarseSpace.isSymm_id_union_inv E₀,
    fun L hL L' hL' ↦ ⟨(hsub L hL L' hL').trans (SetRel.image_subset_image_left hE₀E),
      (hsub L' hL' L hL).trans (SetRel.image_subset_image_left hE₀E)⟩⟩

end InducedNearnessAndBalls

/-! ### 2. Coarse induced nearness, $R_0$ recovery, Herrlich nearness, and discrete $\mathbb{R}$ -/

section CoarseInducedNearness

/-- The indiscrete coarse structure `⊤` on any type $X$ is coarsely connected. -/
scoped instance instIsConnectedTop {X : Type*} : @CoarseSpace.IsConnected X ⊤ :=
  CoarseSpace.minConnected_le_iff_isConnected.mp le_top

private lemma subset_image_inter_of_subset_image_union {X : Type*} {E : SetRel X X}
    (hsymm : E.IsSymm) {L S T : Set X} (hcov : L ⊆ E.image (S ∪ T)) :
    L \ E.image S ⊆ E.image (T ∩ E.image (L \ E.image S)) := by
  intro a ⟨haL, haS⟩
  rcases hcov haL with ⟨u, huS | huT, hua⟩
  · exact False.elim (haS ⟨u, huS, hua⟩)
  · exact ⟨u, ⟨huT, a, ⟨haL, haS⟩, hsymm.symm u a hua⟩, hua⟩

/-- **Coarse induced nearness theorem**: on any nonempty coarsely connected topological coarse
space $X$, `inducedNearness (coarseLSR X)` is a nearness structure on $X$. -/
theorem isNearness_inducedNearness_coarseLSR {X : Type*} [Nonempty X] [TopologicalSpace X]
    [CoarseSpace X] [CoarseSpace.IsConnected X] :
    IsNearness (inducedNearness (coarseLSR X)) where
  mem_of_sInter_nonempty := fun _ ↦ mem_inducedNearness_of_sInter_nonempty
  mem_of_corefines := fun _ _ ↦ mem_inducedNearness_of_corefines
  empty_notMem := fun _ ↦ empty_notMem_of_mem_inducedNearness
  not_mem_familyJoin := fun 𝒜 ℬ h𝒜 hℬ hjoin ↦ by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have h𝒜_ne : 𝒜.Nonempty := nonempty_iff_ne_empty.mpr fun hAe ↦
      h𝒜 (Or.inl ⟨x₀, by simp [hAe]⟩)
    have hℬ_ne : ℬ.Nonempty := nonempty_iff_ne_empty.mpr fun hBe ↦
      hℬ (Or.inl ⟨x₀, by simp [hBe]⟩)
    obtain ⟨A₀, hA₀⟩ := h𝒜_ne; obtain ⟨B₀, hB₀⟩ := hℬ_ne
    rcases mem_inducedNearness_iff.mp hjoin with ⟨x, hx⟩ | ⟨𝒞, h𝒞, hub𝒞, hcoref⟩
    · have hx𝒜 : ∃ A ∈ 𝒜, x ∉ closure A := by
        by_contra! hall; exact h𝒜 (Or.inl ⟨x, mem_iInter₂.mpr hall⟩)
      have hxℬ : ∃ B ∈ ℬ, x ∉ closure B := by
        by_contra! hall; exact hℬ (Or.inl ⟨x, mem_iInter₂.mpr hall⟩)
      obtain ⟨A, hA, hxA⟩ := hx𝒜; obtain ⟨B, hB, hxB⟩ := hxℬ
      have hxAB := mem_iInter₂.mp hx (A ∪ B) (union_mem_familyJoin hA hB)
      rw [closure_union] at hxAB; exact hxAB.elim hxA hxB
    · obtain ⟨L, hL𝒞, _⟩ := (corefines_iff.mp hcoref) (A₀ ∪ B₀) (union_mem_familyJoin hA₀ hB₀)
      obtain ⟨E, hE, hsymm, hball⟩ := exists_entourageBallFamily_superset_of_mem_coarseLSR h𝒞
      have hcov : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, L ⊆ E.image (A ∪ B) := fun A hA B hB ↦ by
        obtain ⟨K, hK𝒞, hKAB⟩ := (corefines_iff.mp hcoref) (A ∪ B) (union_mem_familyJoin hA hB)
        exact ((mem_entourageBallFamily_iff.mp (hball L hL𝒞 hK𝒞)).1).trans
          (SetRel.image_subset_image hKAB)
      let LBA : Set X → Set X → Set X := fun A B ↦ B ∩ E.image (L \ E.image A)
      let LB : Set X → Set X := fun B ↦ ⋃ A ∈ 𝒜, LBA A B
      have hLBA_sub : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, L \ E.image A ⊆ E.image (LBA A B) := fun A hA B hB ↦
        subset_image_inter_of_subset_image_union hsymm (hcov A hA B hB)
      have hLB_rel : ∀ B ∈ ℬ, ∀ C ∈ ℬ, LB B ⊆ (E ○ E).image (LB C) := fun B _ C hC x hx ↦ by
        rcases mem_iUnion₂.mp hx with ⟨A, hA, _, a, ha, hax⟩
        rcases hLBA_sub A hA C hC ha with ⟨c, hc, hca⟩
        exact ⟨c, mem_iUnion₂.mpr ⟨A, hA, hc⟩, a, hca, hax⟩
      let 𝒞_B : Set (Set X) := LB '' ℬ
      have h𝒞_B_mem : 𝒞_B ∈ coarseLSR X := mem_coarseLSR_iff.mpr ⟨E ○ E, hE.comp hE, by
        rintro _ ⟨B, hB, rfl⟩ _ ⟨C, hC, rfl⟩; exact hLB_rel B hB C hC⟩
      have h𝒞_B_coref : Corefines 𝒞_B ℬ := corefines_iff.mpr fun B hB ↦
        ⟨LB B, ⟨B, hB, rfl⟩, iUnion₂_subset fun _ _ ↦ inter_subset_left⟩
      have hLB₀_bdd : CoarseSpace.IsBounded (LB B₀) := by
        rw [← isLSRBounded_coarseLSR_iff_isBounded]
        by_contra hub₀
        exact hℬ (Or.inr ⟨𝒞_B, h𝒞_B_mem, by
          rintro _ ⟨B, hB, rfl⟩
          exact not_isLSRBounded_of_mem_of_not_isLSRBounded hub₀ h𝒞_B_mem
            ⟨B₀, hB₀, rfl⟩ ⟨B, hB, rfl⟩, h𝒞_B_coref⟩)
      let RA : Set X → Set X := fun A ↦ A ∩ E.image (L \ E.image (LB B₀))
      have hRA_sub : ∀ A ∈ 𝒜, L \ E.image (LB B₀) ⊆ E.image (RA A) := fun A hA a ⟨haL, haLB⟩ ↦ by
        have haEA : a ∈ E.image A := by
          by_contra hanot
          rcases hLBA_sub A hA B₀ hB₀ ⟨haL, hanot⟩ with ⟨b, hb, hba⟩
          exact haLB ⟨b, mem_iUnion₂.mpr ⟨A, hA, hb⟩, hba⟩
        rcases haEA with ⟨c, hcA, hca⟩
        exact ⟨c, ⟨hcA, a, ⟨haL, haLB⟩, hsymm.symm c a hca⟩, hca⟩
      let 𝒟 : Set (Set X) := RA '' 𝒜
      have h𝒟_mem : 𝒟 ∈ coarseLSR X := mem_coarseLSR_iff.mpr ⟨E ○ E, hE.comp hE, by
        rintro _ ⟨A, hA, rfl⟩ _ ⟨C, hC, rfl⟩ x ⟨_, a, ha, hax⟩
        rcases hRA_sub C hC ha with ⟨c, hc, hca⟩
        exact ⟨c, hc, a, hca, hax⟩⟩
      have h𝒟_coref : Corefines 𝒟 𝒜 := corefines_iff.mpr fun A hA ↦
        ⟨RA A, ⟨A, hA, rfl⟩, inter_subset_left⟩
      have hRA₀_bdd : CoarseSpace.IsBounded (RA A₀) := by
        rw [← isLSRBounded_coarseLSR_iff_isBounded]
        by_contra hub₀
        exact h𝒜 (Or.inr ⟨𝒟, h𝒟_mem, by
          rintro _ ⟨A, hA, rfl⟩
          exact not_isLSRBounded_of_mem_of_not_isLSRBounded hub₀ h𝒟_mem
            ⟨A₀, hA₀, rfl⟩ ⟨A, hA, rfl⟩, h𝒟_coref⟩)
      have hdiff_bdd : CoarseSpace.IsBounded (L \ E.image (LB B₀)) :=
        (hRA₀_bdd.image_isControlled hE).mono (hRA_sub A₀ hA₀)
      have hL_bdd : CoarseSpace.IsBounded L :=
        ((hLB₀_bdd.image_isControlled hE).union hdiff_bdd).mono fun x hx ↦
          by_cases Or.inl fun hnot ↦ Or.inr ⟨hx, hnot⟩
      exact hub𝒞 L hL𝒞 (isLSRBounded_coarseLSR_iff_isBounded.mpr hL_bdd)

/-- **Exact $R_0$ characterization of topology recovery**: for any nonempty coarsely connected
topological coarse space $X$, the topology induced by `inducedNearness (coarseLSR X)` coincides
with the ambient topology on $X$ if and only if `R0Space X` holds. -/
theorem nearnessTopology_inducedNearness_coarseLSR_eq_iff_r0Space {X : Type*} [Nonempty X]
    [TopologicalSpace X] [CoarseSpace X] [CoarseSpace.IsConnected X] :
    nearnessTopology (isNearness_inducedNearness_coarseLSR (X := X)) = ‹TopologicalSpace X› ↔
      R0Space X := by
  let h𝔑 := isNearness_inducedNearness_coarseLSR (X := X)
  constructor
  · intro heq; refine ⟨⟨fun x y hxy ↦ ?_⟩⟩
    have hy_cl : y ∈ closure ({x} : Set X) := specializes_iff_mem_closure.mp hxy
    have hG_closed : @IsClosed X (nearnessTopology h𝔑) (closure ({y} : Set X)) := by
      rw [heq]; exact isClosed_closure
    have hG_fix : nearnessClosure (inducedNearness (coarseLSR X)) (closure ({y} : Set X)) =
        closure ({y} : Set X) :=
      (isClosed_nearnessTopology_iff h𝔑).mp hG_closed
    have hx_mem : x ∈ nearnessClosure (inducedNearness (coarseLSR X)) (closure ({y} : Set X)) := by
      rw [nearnessClosure_inducedNearness_eq]
      exact ⟨y, hy_cl, subset_closure (subset_closure (mem_singleton y))⟩
    rw [hG_fix] at hx_mem
    exact specializes_iff_mem_closure.mpr hx_mem
  · intro _; rw [TopologicalSpace.ext_iff]; intro U
    rw [isOpen_nearnessTopology_iff h𝔑, nearnessClosure_inducedNearness_eq_closure,
      closure_eq_iff_isClosed, isClosed_compl_iff]

/-- On any nonempty $R_0$ coarsely connected topological coarse space $X$,
`inducedNearness (coarseLSR X)` induces the ambient topology on $X$. -/
theorem nearnessTopology_inducedNearness_coarseLSR_eq {X : Type*} [Nonempty X]
    [TopologicalSpace X] [R0Space X] [CoarseSpace X] [CoarseSpace.IsConnected X] :
    nearnessTopology (isNearness_inducedNearness_coarseLSR (X := X)) = ‹TopologicalSpace X› :=
  nearnessTopology_inducedNearness_coarseLSR_eq_iff_r0Space.mpr inferInstance

/-- Sierpiński two-point space: `Bool` equipped with the topology generated by `{{true}}`. -/
abbrev SierpinskiBool : Type :=
  WithTopology Bool (TopologicalSpace.generateFrom ({({true} : Set Bool)} : Set (Set Bool)))

theorem sierpinskiBool_def :
    SierpinskiBool =
      WithTopology Bool (TopologicalSpace.generateFrom ({({true} : Set Bool)} : Set (Set Bool))) :=
  rfl

/-- `SierpinskiBool` does not satisfy the $R_0$ separation axiom. -/
theorem not_r0Space_sierpinskiBool : ¬ R0Space SierpinskiBool := by
  let t₀ : TopologicalSpace Bool :=
    TopologicalSpace.generateFrom ({({true} : Set Bool)} : Set (Set Bool))
  let x_t : SierpinskiBool := WithTopology.toTopology t₀ true
  let x_f : SierpinskiBool := WithTopology.toTopology t₀ false
  have hgen : ∀ s : Set Bool, @IsOpen Bool t₀ s → false ∈ s → true ∈ s := by
    intro s hs; induction hs with
    | basic u hu =>
      intro hf; rw [mem_singleton_iff.mp hu] at hf; cases mem_singleton_iff.mp hf
    | univ => intro _; trivial
    | inter _ _ _ _ ihu ihv => exact fun hf ↦ ⟨ihu hf.1, ihv hf.2⟩
    | sUnion S _ ih =>
      rintro ⟨u, huS, hfu⟩; exact mem_sUnion.mpr ⟨u, huS, ih u huS hfu⟩
  have htf : x_t ⤳ x_f := specializes_iff_forall_open.mpr fun U hU hxf ↦ by
    have hU' : @IsOpen Bool t₀ (WithTopology.toTopology t₀ ⁻¹' U) :=
      (WithTopology.isOpen_iff t₀).mp hU
    exact hgen _ hU' hxf
  have hopen_t : IsOpen ({x_t} : Set SierpinskiBool) := by
    rw [WithTopology.isOpen_iff t₀]
    have hpre : WithTopology.toTopology t₀ ⁻¹' ({x_t} : Set SierpinskiBool) = {true} := by
      ext b; simp [x_t]
    rw [hpre]; exact TopologicalSpace.isOpen_generateFrom_of_mem (mem_singleton {true})
  intro hr0
  have hft : x_f ⤳ x_t := @Specializes.symm SierpinskiBool _ hr0 x_t x_f htf
  have hmem : x_f ∈ ({x_t} : Set SierpinskiBool) := hft.mem_open hopen_t (mem_singleton x_t)
  have heq : false = true := (WithTopology.toTopology_inj t₀).mp (mem_singleton_iff.mp hmem)
  cases heq

/-- **Counterexample without `R0Space`**: on `SierpinskiBool` equipped with the connected
indiscrete coarse structure `⊤`, `inducedNearness (coarseLSR SierpinskiBool)` does not induce the
ambient topology. -/
theorem not_nearnessTopology_inducedNearness_coarseLSR_eq_sierpinskiBool :
    @nearnessTopology SierpinskiBool _
      (@isNearness_inducedNearness_coarseLSR SierpinskiBool _ _ ⊤ inferInstance) ≠
      (inferInstance : TopologicalSpace SierpinskiBool) := fun heq ↦
  not_r0Space_sierpinskiBool
    ((@nearnessTopology_inducedNearness_coarseLSR_eq_iff_r0Space SierpinskiBool _ _ ⊤
      inferInstance).mp heq)

/-- **Herrlich nearness under coarse compatibility**: on any nonempty coarsely connected
topological coarse space satisfying `IsCompatibleCoarse X`, `inducedNearness (coarseLSR X)` is a
Herrlich nearness (*H-nearness*). -/
theorem isHerrlichNearness_inducedNearness_coarseLSR_of_isCompatibleCoarse {X : Type*}
    [Nonempty X] [TopologicalSpace X] [CoarseSpace X] [CoarseSpace.IsConnected X]
    (hcomp : IsCompatibleCoarse X) :
    IsHerrlichNearness (inducedNearness (coarseLSR X)) := by
  refine isHerrlichNearness_iff.mpr ⟨isNearness_inducedNearness_coarseLSR, fun 𝒜 h𝒜_cl ↦ ?_⟩
  rcases mem_inducedNearness_iff.mp h𝒜_cl with ⟨x, hx⟩ | ⟨ℬ, hℬ, hubℬ, hcoref⟩
  · refine Or.inl ⟨x, mem_iInter₂.mpr fun A hA ↦ ?_⟩
    have hxcl := mem_iInter₂.mp hx (closure A) (mem_image_of_mem closure hA)
    rwa [closure_closure] at hxcl
  · obtain ⟨U₁, hU₁_open, hU₁_id, hU₁_ctrl⟩ := isCompatibleCoarse_iff.mp hcomp
    let E : SetRel X X := U₁ ∩ U₁.inv
    have hE_open : IsOpen E := hU₁_open.inter (hU₁_open.preimage continuous_swap)
    have hE_symm : E.IsSymm := ⟨fun _ _ ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩⟩
    have hE_id : SetRel.id ⊆ E := fun p hp ↦ by
      refine ⟨hU₁_id hp, ?_⟩
      change (p.2, p.1) ∈ U₁; rw [SetRel.mem_id.mp hp]; exact hU₁_id rfl
    have hE_ctrl : CoarseSpace.IsControlled E := hU₁_ctrl.mono inter_subset_left
    have hcl_sub : ∀ A : Set X, closure A ⊆ E.image A := fun A x hx ↦ by
      let V : Set X := {y : X | (y, x) ∈ E}
      have hV_open : IsOpen V := hE_open.preimage (continuous_id.prodMk continuous_const)
      obtain ⟨a, haV, haA⟩ := mem_closure_iff.mp hx V hV_open (hE_id rfl)
      exact ⟨a, haA, haV⟩
    rcases mem_coarseLSR_iff.mp hℬ with ⟨F, hF_ctrl, hF_sub⟩
    let 𝒞 : Set (Set X) := {L : Set X | ∃ A ∈ 𝒜, ∃ B ∈ ℬ, B ⊆ closure A ∧ L = E.image B ∩ A}
    have hB_sub_EL : ∀ {A B : Set X}, B ⊆ closure A → B ⊆ E.image (E.image B ∩ A) :=
      fun {A B} hBA b hb ↦ by
        obtain ⟨a, haA, hab⟩ := hcl_sub A (hBA hb)
        exact ⟨a, ⟨⟨b, hb, hE_symm.symm a b hab⟩, haA⟩, hab⟩
    have h𝒞_mem : 𝒞 ∈ coarseLSR X := mem_coarseLSR_iff.mpr
      ⟨(E ○ F) ○ E, (hE_ctrl.comp hF_ctrl).comp hE_ctrl, by
        rintro _ ⟨A₁, _, B₁, hB₁, _, rfl⟩ _ ⟨A₂, _, B₂, hB₂, hB₂A₂, rfl⟩ x ⟨⟨b₁, hb₁, hb₁x⟩, _⟩
        rcases hF_sub B₁ hB₁ B₂ hB₂ hb₁ with ⟨b₂, hb₂, hb₂b₁⟩
        rcases hB_sub_EL hB₂A₂ hb₂ with ⟨y, hy, hyb₂⟩
        exact ⟨y, hy, b₁, ⟨b₂, hyb₂, hb₂b₁⟩, hb₁x⟩⟩
    have h𝒞_unb : ∀ L ∈ 𝒞, ¬ IsLSRBounded (coarseLSR X) L := by
      rintro _ ⟨A, _, B, hB, hBA, rfl⟩ hL_bdd
      have hB_bdd : CoarseSpace.IsBounded B :=
        ((isLSRBounded_coarseLSR_iff_isBounded.mp hL_bdd).image_isControlled hE_ctrl).mono
          (hB_sub_EL hBA)
      exact hubℬ B hB (isLSRBounded_coarseLSR_iff_isBounded.mpr hB_bdd)
    have h𝒞_coref : Corefines 𝒞 𝒜 := corefines_iff.mpr fun A hA ↦ by
      obtain ⟨B, hB, hBA⟩ := (corefines_iff.mp hcoref) (closure A) (mem_image_of_mem closure hA)
      exact ⟨E.image B ∩ A, ⟨A, hA, B, hB, hBA, rfl⟩, inter_subset_right⟩
    exact Or.inr ⟨𝒞, h𝒞_mem, h𝒞_unb, h𝒞_coref⟩

/-- **Herrlich nearness on proper coarse spaces**: on any nonempty coarsely connected proper
topological coarse space $X$, `inducedNearness (coarseLSR X)` is a Herrlich nearness. -/
theorem isHerrlichNearness_inducedNearness_coarseLSR (X : Type*) [Nonempty X]
    [TopologicalSpace X] [CoarseSpace X] [CoarseSpace.IsConnected X]
    [CoarseSpace.IsProperCoarseSpace X] :
    IsHerrlichNearness (inducedNearness (coarseLSR X)) :=
  isHerrlichNearness_inducedNearness_coarseLSR_of_isCompatibleCoarse
    (IsCompatibleCoarse.of_isProperCoarseSpace X)

/-- For any nonempty discrete space $X$, a subset family $\mathcal{A}$ belongs to the nearness
induced by the one-point compactification topological LS.R iff $\bigcap \mathcal{A} \neq \emptyset$
or all members of $\mathcal{A}$ are infinite. -/
theorem mem_inducedNearness_onePoint_discrete_iff {X : Type u} [Nonempty X]
    [TopologicalSpace X] [DiscreteTopology X] {𝒜 : Set (Set X)} :
    𝒜 ∈ inducedNearness (topologicalLSR (OnePoint.some : X → OnePoint X)) ↔
      (⋂₀ 𝒜).Nonempty ∨ ∀ A ∈ 𝒜, A.Infinite := by
  rw [mem_inducedNearness_iff]
  have hcl : (⋂ A ∈ 𝒜, closure A) = ⋂₀ 𝒜 := by
    rw [sInter_eq_biInter]
    exact iInter₂_congr fun A _ ↦ (isClosed_discrete A).closure_eq
  rw [hcl]
  refine or_congr_right ⟨fun ⟨ℬ, _, hub, hcoref⟩ A hA ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨B, hB, hBA⟩ := (corefines_iff.mp hcoref) A hA
    have hB_inf : B.Infinite := fun hfin ↦
      hub B hB (isLSRBounded_topologicalLSR_onePoint_discrete_iff.mpr hfin)
    exact hB_inf.mono hBA
  · exact ⟨𝒜, mem_topologicalLSR_onePoint_discrete_iff.mpr (Or.inr hall),
      fun B hB hbdd ↦ hall B hB (isLSRBounded_topologicalLSR_onePoint_discrete_iff.mp hbdd),
      Corefines.refl 𝒜⟩

/-- Characterization of `inducedNearness` for the one-point compactification topological LS.R on
`DiscreteReal`. -/
theorem mem_inducedNearness_onePoint_discreteReal_iff {𝒜 : Set (Set DiscreteReal)} :
    𝒜 ∈ inducedNearness (topologicalLSR (OnePoint.some : DiscreteReal → OnePoint DiscreteReal)) ↔
      (⋂₀ 𝒜).Nonempty ∨ ∀ A ∈ 𝒜, A.Infinite :=
  mem_inducedNearness_onePoint_discrete_iff

/-- On any nonempty discrete space $X$, `inducedNearness` of the one-point compactification
topological LS.R is a Herrlich nearness. -/
theorem isHerrlichNearness_inducedNearness_onePoint_discrete {X : Type u} [Nonempty X]
    [TopologicalSpace X] [DiscreteTopology X] :
    IsHerrlichNearness (inducedNearness (topologicalLSR (OnePoint.some : X → OnePoint X))) := by
  refine isHerrlichNearness_iff.mpr
    ⟨{ mem_of_sInter_nonempty := fun _ ↦ mem_inducedNearness_of_sInter_nonempty
       mem_of_corefines := fun _ _ ↦ mem_inducedNearness_of_corefines
       empty_notMem := fun _ ↦ empty_notMem_of_mem_inducedNearness
       not_mem_familyJoin := fun 𝒜 ℬ h𝒜 hℬ hjoin ↦ ?_ }, fun 𝒜 h𝒜 ↦ ?_⟩
  · rw [mem_inducedNearness_onePoint_discrete_iff] at h𝒜 hℬ hjoin
    push Not at h𝒜 hℬ
    rcases h𝒜 with ⟨h𝒜_emp, A, hA, hA_fin⟩
    rcases hℬ with ⟨hℬ_emp, B, hB, hB_fin⟩
    rcases hjoin with ⟨x, hx⟩ | hall_inf
    · have hxA : ∃ A₁ ∈ 𝒜, x ∉ A₁ := by
        by_contra! hall; exact eq_empty_iff_forall_notMem.mp h𝒜_emp x hall
      have hxB : ∃ B₁ ∈ ℬ, x ∉ B₁ := by
        by_contra! hall; exact eq_empty_iff_forall_notMem.mp hℬ_emp x hall
      obtain ⟨A₁, hA₁, hxA₁⟩ := hxA; obtain ⟨B₁, hB₁, hxB₁⟩ := hxB
      exact (hx (A₁ ∪ B₁) (union_mem_familyJoin hA₁ hB₁)).elim hxA₁ hxB₁
    · exact hall_inf (A ∪ B) (union_mem_familyJoin hA hB) (hA_fin.union hB_fin)
  · have hcl : closure '' 𝒜 = 𝒜 := by ext S; simp
    rwa [hcl] at h𝒜

/-- On `DiscreteReal`, although the one-point compactification topological LS.R is not induced by
any coarse structure, its `inducedNearness` is a Herrlich nearness. -/
theorem isHerrlichNearness_inducedNearness_onePoint_discreteReal :
    IsHerrlichNearness
      (inducedNearness (topologicalLSR (OnePoint.some : DiscreteReal → OnePoint DiscreteReal))) :=
  isHerrlichNearness_inducedNearness_onePoint_discrete

end CoarseInducedNearness

/-! ### 3. Higson corona intersections and the dyadic counterexample on $\mathbb{N}$ -/

section HigsonCoronaIntersections

private lemma exists_higson_clusterPt_of_not_isBounded {X : Type u} [TopologicalSpace X]
    [CoarseSpace X] {B₀ : Set X} (hub : ¬ CoarseSpace.IsBounded B₀) :
    ∃ χ : CoarseSpace.HigsonCompactification X,
      ClusterPt χ (Filter.map (CoarseSpace.higsonUnit (X := X))
        (CoarseSpace.cobounded X ⊓ 𝓟 B₀)) ∧
      χ ∈ closure (CoarseSpace.higsonUnit '' B₀) := by
  let ℱ : Filter X := CoarseSpace.cobounded X ⊓ 𝓟 B₀
  have hℱ : ℱ.NeBot := Filter.inf_principal_neBot_iff.mpr fun S hS ↦ by_contra fun hSB ↦
    hub ((CoarseSpace.mem_cobounded_iff.mp hS).mono fun x hxB hxS ↦ hSB ⟨x, hxS, hxB⟩)
  have _ : (Filter.map (CoarseSpace.higsonUnit (X := X)) ℱ).NeBot := hℱ.map _
  obtain ⟨χ, hχ⟩ :=
    exists_clusterPt_of_compactSpace (Filter.map (CoarseSpace.higsonUnit (X := X)) ℱ)
  have hnb : (𝓝 χ ⊓ Filter.map (CoarseSpace.higsonUnit (X := X)) ℱ).NeBot := hχ.neBot
  refine ⟨χ, hχ, mem_closure_iff.mpr fun W hW hwW ↦ ?_⟩
  exact @Filter.nonempty_of_mem _ _ hnb _ (Filter.inter_mem
    (Filter.mem_inf_of_left (hW.mem_nhds hwW))
    (Filter.mem_inf_of_right
      (Filter.image_mem_map (Filter.mem_inf_of_right (mem_principal_self B₀)))))

/-- **Full Higson compactification intersection**: on any nonempty coarsely connected topological
coarse space $X$, every family $\mathcal{A} \in \mathrm{inducedNearness}(\mathrm{coarseLSR}(X))$
has nonempty intersection of closures in `CoarseSpace.HigsonCompactification X`. -/
theorem higson_closure_iInter_nonempty_of_mem_inducedNearness_coarseLSR {X : Type u} [Nonempty X]
    [TopologicalSpace X] [CoarseSpace X] [CoarseSpace.IsConnected X] {𝒜 : Set (Set X)}
    (h𝒜 : 𝒜 ∈ inducedNearness (coarseLSR X)) :
    (⋂ A ∈ 𝒜, closure (CoarseSpace.higsonUnit '' A)).Nonempty := by
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    exact ⟨CoarseSpace.higsonUnit x₀, by simp⟩
  · rcases mem_inducedNearness_iff.mp h𝒜 with ⟨x, hx⟩ | ⟨ℬ, hℬ, hubℬ, hcoref⟩
    · refine ⟨CoarseSpace.higsonUnit x, mem_iInter₂.mpr fun A hA ↦ ?_⟩
      exact image_closure_subset_closure_image CoarseSpace.continuous_higsonUnit
        ⟨x, mem_iInter₂.mp hx A hA, rfl⟩
    · obtain ⟨B₀, hB₀, _⟩ := (corefines_iff.mp hcoref) A₀ hA₀
      have hub₀ : ¬ CoarseSpace.IsBounded B₀ :=
        isLSRBounded_coarseLSR_iff_isBounded.not.mp (hubℬ B₀ hB₀)
      obtain ⟨χ, hχ_clpt, _⟩ := exists_higson_clusterPt_of_not_isBounded hub₀
      rcases mem_coarseLSR_iff.mp hℬ with ⟨E, hE, hsub⟩
      refine ⟨χ, mem_iInter₂.mpr fun A hA ↦ ?_⟩
      obtain ⟨B, hB, hBA⟩ := (corefines_iff.mp hcoref) A hA
      have hχB : χ ∈ closure (CoarseSpace.higsonUnit '' B) := by
        by_contra hnotB
        obtain ⟨g₀, hg₀_χ, hg₀_B, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
          isClosed_closure (Set.disjoint_singleton_left.mpr hnotB)
        let g : C(CoarseSpace.HigsonCompactification X, ℂ) :=
          ⟨Complex.ofReal ∘ g₀, Complex.continuous_ofReal.comp g₀.continuous⟩
        let f : X →ᵇ ℂ := (BoundedContinuousFunction.mkOfCompact g).compContinuous
          ⟨CoarseSpace.higsonUnit, CoarseSpace.continuous_higsonUnit⟩
        have hf_var : CoarseSpace.HasVanishingVariation (f : X → ℂ) :=
          CoarseSpace.isHigsonFunction_iff.mp
            (CoarseSpace.isHigsonFunction_iff_exists_continuous_extension.mpr ⟨g, fun _ ↦ rfl⟩)
        obtain ⟨D, hD, hfD⟩ :=
          (CoarseSpace.hasVanishingVariation_def _).mp hf_var hE (1 / 2) (by norm_num)
        let W : Set (CoarseSpace.HigsonCompactification X) := {ξ | dist (g ξ) 0 < 1 / 2}
        have hW_open : IsOpen W := isOpen_lt (g.continuous.dist continuous_const) continuous_const
        have hχW : χ ∈ W := by
          change dist ((g₀ χ : ℂ)) 0 < 1 / 2
          rw [hg₀_χ rfl, Pi.zero_apply, Complex.ofReal_zero, dist_self]; norm_num
        have hS_mem : B₀ ∩ Dᶜ ∈ CoarseSpace.cobounded X ⊓ 𝓟 B₀ := Filter.inter_mem
          (Filter.mem_inf_of_right (mem_principal_self B₀))
          (Filter.mem_inf_of_left (CoarseSpace.mem_cobounded_iff.mpr (by rwa [compl_compl])))
        have hnb := hχ_clpt.neBot
        obtain ⟨_, hdist_a, a, ⟨haB₀, haD⟩, rfl⟩ := @Filter.nonempty_of_mem _ _ hnb _
          (Filter.inter_mem (Filter.mem_inf_of_left (hW_open.mem_nhds hχW))
            (Filter.mem_inf_of_right (Filter.image_mem_map hS_mem)))
        obtain ⟨b, hbB, hba⟩ := hsub B₀ hB₀ B hB haB₀
        have hdist_ba : dist (f b) (f a) < 1 / 2 := hfD hba fun hprod ↦ haD hprod.2
        have hfb : f b = 1 := by
          change ((g₀ (CoarseSpace.higsonUnit b) : ℂ)) = 1
          rw [hg₀_B (subset_closure (mem_image_of_mem _ hbB)), Pi.one_apply, Complex.ofReal_one]
        have hfa : dist (f a) 0 < 1 / 2 := hdist_a
        rw [hfb] at hdist_ba
        have htri := dist_triangle (1 : ℂ) (f a) 0
        have h10 : dist (1 : ℂ) 0 = 1 := by simp
        linarith
      exact closure_mono (image_mono hBA) hχB

/-- **Higson corona intersection for free near families**: on any nonempty Hausdorff coarsely
connected proper coarse space $X$, if $\mathcal{A} \in
\mathrm{inducedNearness}(\mathrm{coarseLSR}(X))$ satisfies $\bigcap_{A \in \mathcal{A}}
\overline{A} = \emptyset$, then $\bigcap_{A \in \mathcal{A}} (\overline{\eta_X(A)} \cap \nu X) \neq
\emptyset$. -/
theorem higsonCorona_iInter_nonempty_of_mem_inducedNearness_coarseLSR (X : Type u) [Nonempty X]
    [TopologicalSpace X] [T2Space X] [CoarseSpace X] [CoarseSpace.IsConnected X]
    [CoarseSpace.IsProperCoarseSpace X] {𝒜 : Set (Set X)}
    (h𝒜 : 𝒜 ∈ inducedNearness (coarseLSR X)) (hfree : (⋂ A ∈ 𝒜, closure A) = ∅) :
    (⋂ A ∈ 𝒜, closure (CoarseSpace.higsonUnit '' A) ∩ CoarseSpace.higsonCorona X).Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h𝒜_ne : 𝒜.Nonempty := nonempty_iff_ne_empty.mpr fun hAe ↦
    eq_empty_iff_forall_notMem.mp hfree x₀ (by simp [hAe])
  obtain ⟨A₀, hA₀⟩ := h𝒜_ne
  rcases mem_inducedNearness_iff.mp h𝒜 with ⟨x, hx⟩ | ⟨ℬ, hℬ, hubℬ, hcoref⟩
  · exact False.elim (eq_empty_iff_forall_notMem.mp hfree x hx)
  · obtain ⟨B₀, hB₀, _⟩ := (corefines_iff.mp hcoref) A₀ hA₀
    have hub₀ : ¬ CoarseSpace.IsBounded B₀ :=
      isLSRBounded_coarseLSR_iff_isBounded.not.mp (hubℬ B₀ hB₀)
    obtain ⟨χ, hχ_clpt, hχ_B₀⟩ := exists_higson_clusterPt_of_not_isBounded hub₀
    have hχ_cor : χ ∈ CoarseSpace.higsonCorona X := by
      rw [CoarseSpace.mem_higsonCorona_iff]
      rintro ⟨x, hEq⟩
      obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x
      let U : Set X := interior K
      let W : Set (CoarseSpace.HigsonCompactification X) := CoarseSpace.higsonUnit '' U
      have hW_open : IsOpen W :=
        CoarseSpace.isOpenEmbedding_higsonUnit.isOpenMap U isOpen_interior
      have hχW : χ ∈ W := hEq ▸ mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr hK_nhds)
      have hU_bdd : CoarseSpace.IsBounded U := hK_comp.isCoarseBounded.mono interior_subset
      have hUc_mem : Uᶜ ∈ CoarseSpace.cobounded X ⊓ 𝓟 B₀ :=
        Filter.mem_inf_of_left (CoarseSpace.mem_cobounded_iff.mpr (by rwa [compl_compl]))
      have hnb := hχ_clpt.neBot
      obtain ⟨_, ⟨y, hyU, hyz⟩, z, hzUc, rfl⟩ := @Filter.nonempty_of_mem _ _ hnb _
        (Filter.inter_mem (Filter.mem_inf_of_left (hW_open.mem_nhds hχW))
          (Filter.mem_inf_of_right (Filter.image_mem_map hUc_mem)))
      exact hzUc (CoarseSpace.injective_higsonUnit hyz ▸ hyU)
    have hℬ_top : ℬ ∈ topologicalLSR (CoarseSpace.higsonUnit (X := X)) :=
      coarseLSR_le_topologicalLSR_higsonUnit X hℬ
    refine ⟨χ, mem_iInter₂.mpr fun A hA ↦ ?_⟩
    obtain ⟨B, hB, hBA⟩ := (corefines_iff.mp hcoref) A hA
    have htrace := mem_topologicalLSR_iff.mp hℬ_top B₀ hB₀ B hB
    rw [← CoarseSpace.higsonCorona_def] at htrace
    have hχ_B : χ ∈ closure (CoarseSpace.higsonUnit '' B) ∩ CoarseSpace.higsonCorona X :=
      htrace ▸ ⟨hχ_B₀, hχ_cor⟩
    exact ⟨closure_mono (image_mono hBA) hχ_B.1, hχ_B.2⟩

/-- **Counterexample on $\mathbb{R}$ when $\bigcap_{A \in \mathcal{A}} \overline{A} \neq
\emptyset$**: the singleton family $\{\{0\}\}$ belongs to
`inducedNearness (coarseLSR ℝ)` while $\overline{\eta_{\mathbb{R}}(\{0\})} \cap
\nu\mathbb{R} = \emptyset$. -/
theorem singleton_zero_mem_inducedNearness_and_higsonCorona_eq_empty_real :
    ({({0} : Set ℝ)} : Set (Set ℝ)) ∈
      @inducedNearness ℝ _ (@coarseLSR ℝ (CoarseSpace.ofPseudoMetricSpace ℝ)) ∧
    closure (metricHigsonUnit ℝ '' {0}) ∩
      @CoarseSpace.higsonCorona ℝ _ (CoarseSpace.ofPseudoMetricSpace ℝ) = ∅ := by
  refine ⟨Or.inl ⟨0, mem_iInter₂.mpr fun A hA ↦ ?_⟩, ?_⟩
  · rw [mem_singleton_iff.mp hA]; exact subset_closure (mem_singleton (0 : ℝ))
  · rw [image_singleton, closure_singleton, singleton_inter_eq_empty]
    exact @CoarseSpace.higsonUnit_notMem_higsonCorona ℝ _ (CoarseSpace.ofPseudoMetricSpace ℝ) 0

/-- The dyadic power sequence $A_{n+1} = \{2^{(n+1)k} \mid k \ge 1\} \subseteq \mathbb{N}$ for
$n \in \mathbb{N}$. -/
@[expose] def dyadicMultiplePowers (n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ k : ℕ, 1 ≤ k ∧ m = 2 ^ ((n + 1) * k)}
theorem dyadicMultiplePowers_def (n : ℕ) :
    dyadicMultiplePowers n = {m : ℕ | ∃ k : ℕ, 1 ≤ k ∧ m = 2 ^ ((n + 1) * k)} := rfl
@[simp, grind =] theorem mem_dyadicMultiplePowers_iff {n m : ℕ} :
    m ∈ dyadicMultiplePowers n ↔ ∃ k : ℕ, 1 ≤ k ∧ m = 2 ^ ((n + 1) * k) := Iff.rfl

/-- The countable family $\{A_{n+1} \mid n \in \mathbb{N}\} \subseteq \mathcal{P}(\mathbb{N})$ of
dyadic multiple-power sets, refuting the converse of the Higson corona intersection criterion. -/
@[expose] def dyadicNearnessCounterFamily : Set (Set ℕ) := Set.range dyadicMultiplePowers
theorem dyadicNearnessCounterFamily_def :
    dyadicNearnessCounterFamily = Set.range dyadicMultiplePowers := rfl
@[simp, grind =] theorem mem_dyadicNearnessCounterFamily_iff {A : Set ℕ} :
    A ∈ dyadicNearnessCounterFamily ↔ ∃ n : ℕ, dyadicMultiplePowers n = A := Iff.rfl

private lemma lt_of_mem_dyadicMultiplePowers {n m : ℕ} (hm : m ∈ dyadicMultiplePowers n) :
    n + 1 < m := by
  rcases mem_dyadicMultiplePowers_iff.mp hm with ⟨k, hk, rfl⟩
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_right (n + 1) hk) Nat.lt_two_pow_self
private lemma dyadicMultiplePowers_nonempty (n : ℕ) : (dyadicMultiplePowers n).Nonempty :=
  ⟨2 ^ ((n + 1) * 1), 1, le_rfl, rfl⟩
private lemma dyadicMultiplePowers_mul_subset_inter (i j : ℕ) :
    dyadicMultiplePowers ((i + 1) * (j + 1) - 1) ⊆
      dyadicMultiplePowers i ∩ dyadicMultiplePowers j := by
  have hp : (i + 1) * (j + 1) - 1 + 1 = (i + 1) * (j + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos i) (Nat.succ_pos j))
  rintro m ⟨k, hk, rfl⟩; rw [hp]
  refine ⟨⟨(j + 1) * k, Nat.mul_pos (Nat.succ_pos j) hk, by rw [Nat.mul_assoc]⟩,
    ⟨(i + 1) * k, Nat.mul_pos (Nat.succ_pos i) hk,
      by rw [Nat.mul_comm (i + 1) (j + 1), Nat.mul_assoc]⟩⟩

/-- The Higson corona traces of `dyadicNearnessCounterFamily` on $\mathbb{N}$ have nonempty
intersection. -/
theorem higsonCorona_iInter_dyadicNearnessCounterFamily_nonempty :
    (⋂ A ∈ dyadicNearnessCounterFamily, closure (metricHigsonUnit ℕ '' A) ∩
      @CoarseSpace.higsonCorona ℕ _ (CoarseSpace.ofPseudoMetricSpace ℕ)).Nonempty := by
  let _ : CoarseSpace ℕ := CoarseSpace.ofPseudoMetricSpace ℕ
  have _ : CoarseSpace.IsProperCoarseSpace ℕ :=
    CoarseSpace.isProperCoarseSpace_ofPseudoMetricSpace ℕ
  have _ : CoarseSpace.IsConnected ℕ := CoarseSpace.isConnected_ofPseudoMetricSpace ℕ
  have hnorm : IsAsymptoticallyNormal (asrOfCoarse ℕ) :=
    asrOfMetric_def ℕ ▸ isAsymptoticallyNormal_asrOfMetric ℕ
  let ℱ : Filter ℕ := ⨅ n : ℕ, 𝓟 (dyadicMultiplePowers n)
  have hdir : Directed (· ≥ ·) fun n : ℕ ↦ 𝓟 (dyadicMultiplePowers n) := fun i j ↦
    ⟨(i + 1) * (j + 1) - 1,
      principal_mono.mpr ((dyadicMultiplePowers_mul_subset_inter i j).trans inter_subset_left),
      principal_mono.mpr ((dyadicMultiplePowers_mul_subset_inter i j).trans inter_subset_right)⟩
  have _ : ℱ.NeBot := Filter.iInf_neBot_of_directed hdir fun n ↦
    Filter.principal_neBot_iff.mpr (dyadicMultiplePowers_nonempty n)
  have hℱ_cob : ℱ ≤ CoarseSpace.cobounded ℕ := fun S hS ↦ by
    have hSc_bdd : Bornology.IsBounded Sᶜ :=
      CoarseSpace.isBounded_ofPseudoMetricSpace_iff.mp (CoarseSpace.mem_cobounded_iff.mp hS)
    obtain ⟨R, hR⟩ := hSc_bdd.subset_closedBall 0
    let N : ℕ := ⌈max R 0⌉₊
    have hsub : dyadicMultiplePowers N ⊆ S := fun m hm ↦ by
      by_contra hmS
      have hdist : dist m 0 ≤ R := hR hmS
      rw [Nat.dist_eq, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg m)] at hdist
      have hgt : (N : ℝ) + 1 < (m : ℝ) := by exact_mod_cast lt_of_mem_dyadicMultiplePowers hm
      have hN : R ≤ (N : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
      linarith
    exact Filter.mem_of_superset (Filter.mem_iInf_of_mem N (mem_principal_self _)) hsub
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of ℱ
  have h𝒰_cob : (𝒰 : Filter ℕ) ≤ CoarseSpace.cobounded ℕ := (Ultrafilter.of_le ℱ).trans hℱ_cob
  let 𝒞₀ : SmirnovCompactification (asrProximity ℕ hnorm) :=
    ⟨ultrafilterProximityCluster (asrProximity ℕ hnorm) 𝒰,
      isProximityCluster_ultrafilterProximityCluster (asrProximity ℕ hnorm) 𝒰⟩
  refine ⟨smirnovHomeomorphHigson ℕ hnorm 𝒞₀, mem_iInter₂.mpr ?_⟩
  rintro _ ⟨n, rfl⟩
  have hn_𝒰 : dyadicMultiplePowers n ∈ 𝒰 :=
    Ultrafilter.of_le ℱ (Filter.mem_iInf_of_mem n (mem_principal_self _))
  exact ⟨(smirnovHomeomorphHigson_mem_closure_higsonUnit_iff ℕ hnorm).mpr
      (subset_ultrafilterProximityCluster _ 𝒰 hn_𝒰),
    (smirnovHomeomorphHigson_mem_higsonCorona_iff ℕ hnorm).mpr
      (singleton_notMem_ultrafilterProximityCluster_asrProximity ℕ hnorm h𝒰_cob)⟩

/-- `dyadicNearnessCounterFamily` does not belong to `inducedNearness (metricLSR ℕ)`, refuting the
converse of the Higson corona intersection proposition. -/
theorem dyadicNearnessCounterFamily_notMem_inducedNearness_metricLSR :
    dyadicNearnessCounterFamily ∉ inducedNearness (metricLSR ℕ) := by
  intro hmem
  rcases mem_inducedNearness_iff.mp hmem with ⟨x, hx⟩ | ⟨ℬ, hℬ, hubℬ, hcoref⟩
  · have hx_mem : x ∈ closure (dyadicMultiplePowers x) := mem_iInter₂.mp hx _ ⟨x, rfl⟩
    rw [(isClosed_discrete _).closure_eq] at hx_mem
    have hlt := lt_of_mem_dyadicMultiplePowers hx_mem
    omega
  · obtain ⟨L, hLℬ, _⟩ := (corefines_iff.mp hcoref) (dyadicMultiplePowers 0) ⟨0, rfl⟩
    obtain ⟨m, hmL⟩ : L.Nonempty :=
      L.eq_empty_or_nonempty.resolve_left fun hLe ↦ hubℬ L hLℬ (hLe ▸ isLSRBounded_empty _)
    rw [metricLSR_eq_coarseLSR ℕ] at hℬ
    rcases (@mem_coarseLSR_iff ℕ (CoarseSpace.ofPseudoMetricSpace ℕ) ℬ).mp hℬ with ⟨E, hE, hsub⟩
    rcases CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, _, hR⟩
    let n : ℕ := m + ⌈R⌉₊ + 1
    obtain ⟨Bn, hBnℬ, hBn_sub⟩ := (corefines_iff.mp hcoref) (dyadicMultiplePowers n) ⟨n, rfl⟩
    obtain ⟨y, hyBn, hym⟩ := hsub L hLℬ Bn hBnℬ hmL
    have hy_gt : n + 1 < y := lt_of_mem_dyadicMultiplePowers (hBn_sub hyBn)
    have hdist_le : dist y m ≤ R := hR (y, m) hym
    have hmy : m ≤ y := by omega
    have hdist_eq : dist y m = (y : ℝ) - (m : ℝ) := by
      rw [Nat.dist_eq, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmy))]
    have hy_cast : (m : ℝ) + (⌈R⌉₊ : ℝ) + 2 < (y : ℝ) := by
      have : m + ⌈R⌉₊ + 2 < y := by omega
      exact_mod_cast this
    linarith [Nat.le_ceil R]

end HigsonCoronaIntersections

/-! ### 4. Bunches, near clusters, and compactification topological nearness -/

section BunchesAndTopologicalNearness

/-- Predicate asserting that $\mathcal{C} \subseteq \mathcal{P}(X)$ is a **bunch** in
$(X, \mathfrak{N})$: $\mathcal{C}$ is nonempty, belongs to $\mathfrak{N}$, distributes over binary
unions, and satisfies $\overline{A} \in \mathcal{C} \implies A \in \mathcal{C}$. -/
@[expose] def IsBunch {X : Type*} [TopologicalSpace X] (𝔑 : Set (Set (Set X)))
    (𝒞 : Set (Set X)) : Prop :=
  𝒞.Nonempty ∧ 𝒞 ∈ 𝔑 ∧ (∀ A B : Set X, A ∪ B ∈ 𝒞 ↔ A ∈ 𝒞 ∨ B ∈ 𝒞) ∧
    ∀ A : Set X, closure A ∈ 𝒞 → A ∈ 𝒞

theorem isBunch_def {X : Type*} [TopologicalSpace X] (𝔑 : Set (Set (Set X))) (𝒞 : Set (Set X)) :
    IsBunch 𝔑 𝒞 =
      (𝒞.Nonempty ∧ 𝒞 ∈ 𝔑 ∧ (∀ A B : Set X, A ∪ B ∈ 𝒞 ↔ A ∈ 𝒞 ∨ B ∈ 𝒞) ∧
        ∀ A : Set X, closure A ∈ 𝒞 → A ∈ 𝒞) := rfl

@[simp, grind =] theorem isBunch_iff {X : Type*} [TopologicalSpace X] {𝔑 : Set (Set (Set X))}
    {𝒞 : Set (Set X)} :
    IsBunch 𝔑 𝒞 ↔
      𝒞.Nonempty ∧ 𝒞 ∈ 𝔑 ∧ (∀ A B : Set X, A ∪ B ∈ 𝒞 ↔ A ∈ 𝒞 ∨ B ∈ 𝒞) ∧
        ∀ A : Set X, closure A ∈ 𝒞 → A ∈ 𝒞 := Iff.rfl

/-- Every bunch is nonempty. -/
theorem IsBunch.nonempty {X : Type*} [TopologicalSpace X] {𝔑 : Set (Set (Set X))}
    {𝒞 : Set (Set X)} (h𝒞 : IsBunch 𝔑 𝒞) : 𝒞.Nonempty := h𝒞.1
/-- Every bunch belongs to $\mathfrak{N}$. -/
theorem IsBunch.mem {X : Type*} [TopologicalSpace X] {𝔑 : Set (Set (Set X))} {𝒞 : Set (Set X)}
    (h𝒞 : IsBunch 𝔑 𝒞) : 𝒞 ∈ 𝔑 := h𝒞.2.1
/-- Binary union distributivity of membership in a bunch. -/
theorem IsBunch.union_iff {X : Type*} [TopologicalSpace X] {𝔑 : Set (Set (Set X))}
    {𝒞 : Set (Set X)} (h𝒞 : IsBunch 𝔑 𝒞) (A B : Set X) :
    A ∪ B ∈ 𝒞 ↔ A ∈ 𝒞 ∨ B ∈ 𝒞 := h𝒞.2.2.1 A B
/-- Closure-reflection property of a bunch: $\overline{A} \in \mathcal{C} \implies A \in
\mathcal{C}$. -/
theorem IsBunch.of_closure_mem {X : Type*} [TopologicalSpace X] {𝔑 : Set (Set (Set X))}
    {𝒞 : Set (Set X)} (h𝒞 : IsBunch 𝔑 𝒞) {A : Set X} (hA : closure A ∈ 𝒞) : A ∈ 𝒞 :=
  h𝒞.2.2.2 A hA
/-- Bunches are upward closed under subset inclusion. -/
theorem IsBunch.mono {X : Type*} [TopologicalSpace X] {𝔑 : Set (Set (Set X))} {𝒞 : Set (Set X)}
    (h𝒞 : IsBunch 𝔑 𝒞) {A B : Set X} (hA : A ∈ 𝒞) (hAB : A ⊆ B) : B ∈ 𝒞 := by
  rw [← union_eq_self_of_subset_left hAB, h𝒞.union_iff]; exact Or.inl hA
/-- The whole carrier `Set.univ` belongs to every bunch. -/
theorem IsBunch.univ_mem {X : Type*} [TopologicalSpace X] {𝔑 : Set (Set (Set X))}
    {𝒞 : Set (Set X)} (h𝒞 : IsBunch 𝔑 𝒞) : Set.univ ∈ 𝒞 :=
  let ⟨A, hA⟩ := h𝒞.nonempty; h𝒞.mono hA (subset_univ A)
/-- In a nearness space, no bunch contains $\emptyset$. -/
theorem IsBunch.empty_notMem {X : Type*} [TopologicalSpace X] {𝔑 : Set (Set (Set X))}
    {𝒞 : Set (Set X)} (h𝔑 : IsNearness 𝔑) (h𝒞 : IsBunch 𝔑 𝒞) : (∅ : Set X) ∉ 𝒞 :=
  h𝔑.empty_notMem h𝒞.mem

/-- Predicate asserting that $\mathcal{C} \subseteq \mathcal{P}(X)$ is a **near cluster** in
$(X, \mathfrak{N})$: $\mathcal{C}$ is a bunch and $\{A\} \cup \mathcal{C} \in \mathfrak{N}$ implies
$A \in \mathcal{C}$. -/
@[expose] def IsNearCluster {X : Type*} [TopologicalSpace X] (𝔑 : Set (Set (Set X)))
    (𝒞 : Set (Set X)) : Prop :=
  IsBunch 𝔑 𝒞 ∧ ∀ A : Set X, insert A 𝒞 ∈ 𝔑 → A ∈ 𝒞
theorem isNearCluster_def {X : Type*} [TopologicalSpace X] (𝔑 : Set (Set (Set X)))
    (𝒞 : Set (Set X)) :
    IsNearCluster 𝔑 𝒞 = (IsBunch 𝔑 𝒞 ∧ ∀ A : Set X, insert A 𝒞 ∈ 𝔑 → A ∈ 𝒞) := rfl
@[simp, grind =] theorem isNearCluster_iff {X : Type*} [TopologicalSpace X]
    {𝔑 : Set (Set (Set X))} {𝒞 : Set (Set X)} :
    IsNearCluster 𝔑 𝒞 ↔ IsBunch 𝔑 𝒞 ∧ ∀ A : Set X, insert A 𝒞 ∈ 𝔑 → A ∈ 𝒞 := Iff.rfl
/-- Every near cluster is a bunch. -/
theorem IsNearCluster.isBunch {X : Type*} [TopologicalSpace X] {𝔑 : Set (Set (Set X))}
    {𝒞 : Set (Set X)} (h𝒞 : IsNearCluster 𝔑 𝒞) : IsBunch 𝔑 𝒞 := h𝒞.1
/-- Maximality clause of a near cluster: `insert A 𝒞 ∈ 𝔑` implies `A ∈ 𝒞`. -/
theorem IsNearCluster.mem_of_insert_mem {X : Type*} [TopologicalSpace X] {𝔑 : Set (Set (Set X))}
    {𝒞 : Set (Set X)} (h𝒞 : IsNearCluster 𝔑 𝒞) {A : Set X} (hA : insert A 𝒞 ∈ 𝔑) : A ∈ 𝒞 :=
  h𝒞.2 A hA
/-- In a nearness space, every near cluster is maximal among bunches under inclusion. -/
theorem IsNearCluster.eq_of_subset {X : Type*} [TopologicalSpace X] {𝔑 : Set (Set (Set X))}
    (h𝔑 : IsNearness 𝔑) {𝒞₁ 𝒞₂ : Set (Set X)} (h𝒞₁ : IsNearCluster 𝔑 𝒞₁)
    (h𝒞₂ : IsBunch 𝔑 𝒞₂) (hsub : 𝒞₁ ⊆ 𝒞₂) : 𝒞₁ = 𝒞₂ :=
  Subset.antisymm hsub fun A hA ↦
    h𝒞₁.2 A (h𝔑.mem_of_subset h𝒞₂.mem (insert_subset hA hsub))

/-- Every bunch in $(X, \mathrm{inducedNearness}(\mathrm{metricLSR}(X)))$ has nonempty intersection
of closures in $X$. -/
theorem iInter_closure_nonempty_of_isBunch_inducedNearness_metricLSR {X : Type*} [MetricSpace X]
    {𝒞 : Set (Set X)} (h𝒞 : IsBunch (inducedNearness (metricLSR X)) 𝒞) :
    (⋂ C ∈ 𝒞, closure C).Nonempty := by
  rcases mem_inducedNearness_iff.mp h𝒞.mem with hx | ⟨ℬ, hℬ, hubℬ, hcoref⟩
  · exact hx
  · exfalso
    obtain ⟨L, hLℬ, _⟩ := (corefines_iff.mp hcoref) Set.univ h𝒞.univ_mem
    have hL_unb : ¬ Bornology.IsBounded L := isLSRBounded_metricLSR_iff.not.mp (hubℬ L hLℬ)
    obtain ⟨L₁, L₂, hL₁L, hL₂L, hub₁, hub₂, hdisj⟩ :=
      exists_unbounded_asymptoticallyDisjoint_subsets hL_unb
    obtain ⟨X₁, X₂, hX_univ, hX₁L₁, hX₂L₂⟩ :=
      (isAsymptoticallyNormal_iff.mp (isAsymptoticallyNormal_asrOfMetric X)) hdisj
    rcases mem_metricLSR_iff.mp hℬ with ⟨k, hk_pos, hk_sub⟩
    have notMem_of_disj : ∀ {S M : Set X}, M ⊆ L → ¬ Bornology.IsBounded M →
        AreAsymptoticallyDisjoint (asrOfMetric X) S M → S ∉ 𝒞 :=
      fun {S M} hML hubM hSM hS𝒞 ↦ by
        obtain ⟨K, hKℬ, hKS⟩ := (corefines_iff.mp hcoref) S hS𝒞
        have hLK : (asrOfMetric X).Rel L K :=
          asrOfMetric_rel_iff_exists_hausdorffEDist_le.mpr ⟨k, hk_pos, hk_sub L hLℬ K hKℬ⟩
        obtain ⟨K', hK'K, hMK'⟩ := (asrOfMetric X).exists_subset_rel_of_subset_rel hML hLK
        have hubM_asr : ¬ IsASRBounded (asrOfMetric X) M :=
          isASRBounded_asrOfMetric_iff.not.mpr hubM
        have hubK'_asr : ¬ IsASRBounded (asrOfMetric X) K' :=
          fun hb ↦ hubM_asr (hb.of_rel (AsymptoticResemblance.symm hMK'))
        exact (areAsymptoticallyDisjoint_iff.mp hSM) (hK'K.trans hKS) Subset.rfl
          hubK'_asr hubM_asr (AsymptoticResemblance.symm hMK')
    exact ((h𝒞.union_iff X₁ X₂).mp (hX_univ ▸ h𝒞.univ_mem)).elim
      (notMem_of_disj hL₁L hub₁ hX₁L₁) (notMem_of_disj hL₂L hub₂ hX₂L₂)

/-- **Absence of bunches containing free families in metric spaces**: if $\mathcal{A} \subseteq
\mathcal{P}(X)$ (in particular, any near family $\mathcal{A} \in
\mathrm{inducedNearness}(\mathrm{metricLSR}(X))$) satisfies $\bigcap_{A \in \mathcal{A}}
\overline{A} = \emptyset$, then no bunch in $(X, \mathrm{inducedNearness}(\mathrm{metricLSR}(X)))$
contains $\mathcal{A}$. -/
theorem not_subset_of_isBunch_inducedNearness_metricLSR {X : Type*} [MetricSpace X]
    {𝒜 𝒞 : Set (Set X)} (hfree : (⋂ A ∈ 𝒜, closure A) = ∅)
    (h𝒞 : IsBunch (inducedNearness (metricLSR X)) 𝒞) : ¬ 𝒜 ⊆ 𝒞 := fun hsub ↦ by
  obtain ⟨x, hx⟩ := iInter_closure_nonempty_of_isBunch_inducedNearness_metricLSR h𝒞
  exact eq_empty_iff_forall_notMem.mp hfree x
    (mem_iInter₂.mpr fun A hA ↦ mem_iInter₂.mp hx A (hsub hA))

/-- No near cluster in $(X, \mathrm{inducedNearness}(\mathrm{metricLSR}(X)))$ contains a family
$\mathcal{A}$ with $\bigcap_{A \in \mathcal{A}} \overline{A} = \emptyset$. -/
theorem not_subset_of_isNearCluster_inducedNearness_metricLSR {X : Type*} [MetricSpace X]
    {𝒜 𝒞 : Set (Set X)} (hfree : (⋂ A ∈ 𝒜, closure A) = ∅)
    (h𝒞 : IsNearCluster (inducedNearness (metricLSR X)) 𝒞) : ¬ 𝒜 ⊆ 𝒞 :=
  not_subset_of_isBunch_inducedNearness_metricLSR hfree h𝒞.isBunch

/-- **Concrete near family in $\mathbb{N}$ contained in no bunch**: on the standard metric space
$\mathbb{N}$, the near family $\{\{2n \mid n \in \mathbb{N}\}, \{2n + 1 \mid n \in \mathbb{N}\}\}$
belongs to `inducedNearness (metricLSR ℕ)`, has empty intersection of closures, and is contained in
no bunch of $(\mathbb{N}, \mathrm{inducedNearness}(\mathrm{metricLSR}(\mathbb{N})))$. -/
theorem exists_mem_inducedNearness_metricLSR_nat_not_subset_bunch :
    ∃ 𝒜 ∈ inducedNearness (metricLSR ℕ), (⋂ A ∈ 𝒜, closure A) = ∅ ∧
      ∀ 𝒞 : Set (Set ℕ), IsBunch (inducedNearness (metricLSR ℕ)) 𝒞 → ¬ 𝒜 ⊆ 𝒞 := by
  let A₀ : Set ℕ := {m : ℕ | ∃ n : ℕ, 2 * n = m}
  let A₁ : Set ℕ := {m : ℕ | ∃ n : ℕ, 2 * n + 1 = m}
  let 𝒜 : Set (Set ℕ) := {A₀, A₁}
  have hfree : (⋂ A ∈ 𝒜, closure A) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun m hm ↦ ?_
    have hm₀ : m ∈ A₀ := by
      have h := mem_iInter₂.mp hm A₀ (Or.inl rfl)
      rwa [(isClosed_discrete _).closure_eq] at h
    have hm₁ : m ∈ A₁ := by
      have h := mem_iInter₂.mp hm A₁ (Or.inr rfl)
      rwa [(isClosed_discrete _).closure_eq] at h
    rcases hm₀ with ⟨j, rfl⟩; rcases hm₁ with ⟨k, hk⟩; omega
  have h𝒜_mem : 𝒜 ∈ inducedNearness (metricLSR ℕ) := by
    refine mem_inducedNearness_iff.mpr
      (Or.inr ⟨𝒜, ?_, ?_, corefines_iff.mpr fun A hA ↦ ⟨A, hA, Subset.rfl⟩⟩)
    · rw [metricLSR_eq_coarseLSR ℕ]
      refine (@mem_coarseLSR_iff ℕ (CoarseSpace.ofPseudoMetricSpace ℕ) 𝒜).mpr
        ⟨{p : ℕ × ℕ | dist p.1 p.2 ≤ 1},
          CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr ⟨1, zero_le_one, fun _ h ↦ h⟩,
          fun S hS T hT m hm ↦ ?_⟩
      rcases hS with rfl | rfl <;> rcases hT with rfl | rfl
      · exact ⟨m, hm, by simp⟩
      · rcases hm with ⟨n, rfl⟩
        refine ⟨2 * n + 1, ⟨n, rfl⟩, ?_⟩
        change dist (2 * n + 1) (2 * n) ≤ 1
        rw [Nat.dist_eq]; push_cast; norm_num
      · rcases hm with ⟨n, rfl⟩
        refine ⟨2 * n, ⟨n, rfl⟩, ?_⟩
        change dist (2 * n) (2 * n + 1) ≤ 1
        rw [Nat.dist_eq]; push_cast; norm_num
      · exact ⟨m, hm, by simp⟩
    · rintro S (rfl | rfl) hbdd
      · obtain ⟨R, hR⟩ := (isLSRBounded_metricLSR_iff.mp hbdd).subset_closedBall 0
        let n : ℕ := ⌈max R 0⌉₊ + 1
        have hdist : dist (2 * n) 0 ≤ R := hR ⟨n, rfl⟩
        rw [Nat.dist_eq, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at hdist
        have hgt : R < ((2 * n : ℕ) : ℝ) := by
          have h1 : R ≤ (⌈max R 0⌉₊ : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
          have h2 : (⌈max R 0⌉₊ : ℝ) + 1 ≤ ((2 * n : ℕ) : ℝ) := by
            exact_mod_cast (by omega : ⌈max R 0⌉₊ + 1 ≤ 2 * n)
          linarith
        linarith
      · obtain ⟨R, hR⟩ := (isLSRBounded_metricLSR_iff.mp hbdd).subset_closedBall 0
        let n : ℕ := ⌈max R 0⌉₊ + 1
        have hdist : dist (2 * n + 1) 0 ≤ R := hR ⟨n, rfl⟩
        rw [Nat.dist_eq, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at hdist
        have hgt : R < ((2 * n + 1 : ℕ) : ℝ) := by
          have h1 : R ≤ (⌈max R 0⌉₊ : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
          have h2 : (⌈max R 0⌉₊ : ℝ) + 1 ≤ ((2 * n + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : ⌈max R 0⌉₊ + 1 ≤ 2 * n + 1)
          linarith
        linarith
  exact ⟨𝒜, h𝒜_mem, hfree, fun _ h𝒞 ↦ not_subset_of_isBunch_inducedNearness_metricLSR hfree h𝒞⟩

/-- The **topological nearness** $\mathfrak{N}_Y$ on $X$ associated with a map $\iota : X \to Y$
into a topological space $Y$: $\mathcal{A} \in \mathfrak{N}_Y$ iff $\bigcap_{A \in \mathcal{A}}
\overline{\iota(A)} \neq \emptyset$. -/
@[expose] def topologicalNearness {X Y : Type*} [TopologicalSpace Y] (ι : X → Y) :
    Set (Set (Set X)) :=
  {𝒜 : Set (Set X) | (⋂ A ∈ 𝒜, closure (ι '' A)).Nonempty}
theorem topologicalNearness_def {X Y : Type*} [TopologicalSpace Y] (ι : X → Y) :
    topologicalNearness ι = {𝒜 : Set (Set X) | (⋂ A ∈ 𝒜, closure (ι '' A)).Nonempty} := rfl
@[simp, grind =] theorem mem_topologicalNearness_iff {X Y : Type*} [TopologicalSpace Y]
    {ι : X → Y} {𝒜 : Set (Set X)} :
    𝒜 ∈ topologicalNearness ι ↔ (⋂ A ∈ 𝒜, closure (ι '' A)).Nonempty := Iff.rfl

/-- For every map $\iota : X \to Y$ into a topological space $Y$, `topologicalNearness ι` is a
nearness structure on $X$. -/
theorem isNearness_topologicalNearness {X Y : Type*} [TopologicalSpace Y] (ι : X → Y) :
    IsNearness (topologicalNearness ι) where
  mem_of_sInter_nonempty := fun _ ⟨x, hx⟩ ↦
    ⟨ι x, mem_iInter₂.mpr fun A hA ↦ subset_closure (mem_image_of_mem ι (hx A hA))⟩
  mem_of_corefines := fun _ _ ⟨y, hy⟩ hcoref ↦
    ⟨y, mem_iInter₂.mpr fun B hB ↦ by
      obtain ⟨A, hA, hAB⟩ := (corefines_iff.mp hcoref) B hB
      exact closure_mono (image_mono hAB) (mem_iInter₂.mp hy A hA)⟩
  empty_notMem := fun _ ⟨y, hy⟩ hemp ↦ by
    have hy_emp := mem_iInter₂.mp hy ∅ hemp
    rw [image_empty, closure_empty] at hy_emp; exact hy_emp
  not_mem_familyJoin := fun 𝒜 ℬ h𝒜 hℬ ⟨y, hy⟩ ↦ by
    have hy𝒜 : ∃ A ∈ 𝒜, y ∉ closure (ι '' A) := by
      by_contra! hall; exact h𝒜 ⟨y, mem_iInter₂.mpr hall⟩
    have hyℬ : ∃ B ∈ ℬ, y ∉ closure (ι '' B) := by
      by_contra! hall; exact hℬ ⟨y, mem_iInter₂.mpr hall⟩
    obtain ⟨A, hA, hyA⟩ := hy𝒜; obtain ⟨B, hB, hyB⟩ := hyℬ
    have hyAB := mem_iInter₂.mp hy (A ∪ B) (union_mem_familyJoin hA hB)
    rw [image_union, closure_union] at hyAB; exact hyAB.elim hyA hyB

/-- Whenever $\iota : X \to Y$ is continuous, `topologicalNearness ι` is a Herrlich nearness. -/
theorem isHerrlichNearness_topologicalNearness {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {ι : X → Y} (hcont : Continuous ι) :
    IsHerrlichNearness (topologicalNearness ι) :=
  isHerrlichNearness_iff.mpr ⟨isNearness_topologicalNearness ι, fun _ ⟨y, hy⟩ ↦
    ⟨y, mem_iInter₂.mpr fun A hA ↦
      isClosed_closure.closure_subset_iff.mpr (image_closure_subset_closure_image hcont)
        (mem_iInter₂.mp hy (closure A) (mem_image_of_mem closure hA))⟩⟩

/-- For any continuous map $\iota : X \to Y$ with dense range and any point $y \in Y$, the family
$\{S \subseteq X \mid y \in \overline{\iota(S)}\}$ is a bunch in `topologicalNearness ι`. -/
theorem isBunch_topologicalNearness_point {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : X → Y} (hcont : Continuous ι) (hdense : DenseRange ι) (y : Y) :
    IsBunch (topologicalNearness ι) {S : Set X | y ∈ closure (ι '' S)} := by
  refine isBunch_iff.mpr ⟨⟨Set.univ, ?_⟩, ⟨y, mem_iInter₂.mpr fun _ hS ↦ hS⟩, fun A B ↦ ?_,
    fun A hA ↦ ?_⟩
  · change y ∈ closure (ι '' Set.univ); rw [image_univ, hdense.closure_range]; trivial
  · simp only [mem_ofPred_eq, image_union, closure_union, mem_union]
  · exact isClosed_closure.closure_subset_iff.mpr (image_closure_subset_closure_image hcont) hA

/-- For any continuous map $\iota : X \to Y$ with dense range, every near family
$\mathcal{A} \in \mathrm{topologicalNearness}(\iota)$ is contained in a bunch of
`topologicalNearness ι`. -/
theorem exists_isBunch_topologicalNearness_superset {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {ι : X → Y} (hcont : Continuous ι) (hdense : DenseRange ι)
    {𝒜 : Set (Set X)} (h𝒜 : 𝒜 ∈ topologicalNearness ι) :
    ∃ 𝒞 : Set (Set X), IsBunch (topologicalNearness ι) 𝒞 ∧ 𝒜 ⊆ 𝒞 := by
  rcases mem_topologicalNearness_iff.mp h𝒜 with ⟨y, hy⟩
  exact ⟨{S : Set X | y ∈ closure (ι '' S)}, isBunch_topologicalNearness_point hcont hdense y,
    fun A hA ↦ mem_iInter₂.mp hy A hA⟩

/-- On any nonempty compact metric space $X$ and Hausdorff compactification $\iota : X \to Y$,
`inducedNearness (metricLSR X)` coincides with `topologicalNearness ι`. -/
theorem inducedNearness_metricLSR_eq_topologicalNearness_of_compactSpace {X : Type u}
    {Y : Type v} [Nonempty X] [MetricSpace X] [CompactSpace X] [TopologicalSpace Y] {ι : X → Y}
    (hι : TopologicalSpace.IsHausdorffCompactification ι) :
    inducedNearness (metricLSR X) = topologicalNearness ι := by
  have _ := hι.compactSpace; have _ := hι.t2Space
  have hrange_closed : IsClosed (Set.range ι) := (isCompact_range hι.continuous).isClosed
  have hrange_univ : Set.range ι = Set.univ :=
    hrange_closed.closure_eq.symm.trans hι.denseRange.closure_range
  have hsurj : Function.Surjective ι := range_eq_univ.mp hrange_univ
  have hclosed_emb : IsClosedEmbedding ι := ⟨hι.isEmbedding, hrange_univ ▸ isClosed_univ⟩
  ext 𝒜; rw [mem_inducedNearness_iff, mem_topologicalNearness_iff]
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · exact iff_of_true (Or.inl ⟨x₀, by simp⟩) ⟨ι x₀, by simp⟩
  · have hno_unb : ¬ ∃ ℬ ∈ metricLSR X, (∀ B ∈ ℬ, ¬ IsLSRBounded (metricLSR X) B) ∧
        Corefines ℬ 𝒜 := by
      rintro ⟨ℬ, _, hubℬ, hcoref⟩
      obtain ⟨B, hB, _⟩ := (corefines_iff.mp hcoref) A₀ hA₀
      exact hubℬ B hB (isLSRBounded_metricLSR_iff.mpr
        (isCompact_univ.isBounded.subset (subset_univ B)))
    rw [or_iff_left hno_unb]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨ι x, mem_iInter₂.mpr fun A hA ↦ ?_⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    · rw [hclosed_emb.closure_image_eq]; exact mem_image_of_mem ι (mem_iInter₂.mp hx A hA)
    · obtain ⟨x, rfl⟩ := hsurj y
      refine ⟨x, mem_iInter₂.mpr fun A hA ↦ ?_⟩
      have hxA := mem_iInter₂.mp hy A hA
      rw [hclosed_emb.closure_image_eq] at hxA
      rcases hxA with ⟨z, hzA, hzx⟩; exact hι.injective hzx ▸ hzA

/-- **Non-compactness theorem for metric induced nearness**: for any non-compact metric space $X$
and Hausdorff compactification $\iota : X \to Y$, `inducedNearness (metricLSR X)` is distinct from
`topologicalNearness ι`. -/
theorem inducedNearness_metricLSR_ne_topologicalNearness_of_not_compactSpace {X : Type u}
    {Y : Type v} [MetricSpace X] [TopologicalSpace Y] {ι : X → Y}
    (hι : TopologicalSpace.IsHausdorffCompactification ι) (hnc : ¬ CompactSpace X) :
    inducedNearness (metricLSR X) ≠ topologicalNearness ι := by
  have _ := hι.compactSpace; have _ := hι.t2Space
  intro heq
  by_cases hex : ∃ 𝒜 ∈ inducedNearness (metricLSR X), (⋂ A ∈ 𝒜, closure A) = ∅
  · obtain ⟨𝒜, h𝒜, hfree⟩ := hex
    obtain ⟨𝒞, h𝒞, hsub⟩ := exists_isBunch_topologicalNearness_superset
      hι.continuous hι.denseRange (heq ▸ h𝒜)
    rw [← heq] at h𝒞
    exact not_subset_of_isBunch_inducedNearness_metricLSR hfree h𝒞 hsub
  · push Not at hex
    have hrem_ne : (TopologicalSpace.compactificationRemainder ι).Nonempty := by
      refine nonempty_iff_ne_empty.mpr fun hemp ↦ hnc ⟨?_⟩
      have hrange : Set.range ι = Set.univ := compl_empty_iff.mp hemp
      rw [hι.isEmbedding.isInducing.isCompact_iff, image_univ, hrange]; exact isCompact_univ
    obtain ⟨w, hw⟩ := hrem_ne
    let 𝒜_w : Set (Set X) := {S : Set X | ∃ U : Set Y, IsOpen U ∧ w ∈ U ∧ S = ι ⁻¹' U}
    have h𝒜_w_top : 𝒜_w ∈ topologicalNearness ι := by
      refine mem_topologicalNearness_iff.mpr ⟨w, mem_iInter₂.mpr ?_⟩
      rintro _ ⟨U, hU, hwU, rfl⟩
      refine mem_closure_iff.mpr fun V hV hwV ↦ ?_
      obtain ⟨_, ⟨hyU, hyV⟩, x, rfl⟩ := hι.denseRange.inter_open_nonempty
        (U ∩ V) (hU.inter hV) ⟨w, hwU, hwV⟩
      exact ⟨ι x, hyV, x, hyU, rfl⟩
    obtain ⟨x, hx⟩ := hex 𝒜_w (heq.symm ▸ h𝒜_w_top)
    have hxw : ι x ≠ w := fun hEq ↦
      (TopologicalSpace.mem_compactificationRemainder_iff.mp hw) ⟨x, hEq⟩
    obtain ⟨V, U, hV, hU, hxV, hwU, hdisj⟩ := t2_separation hxw
    have hx_cl : x ∈ closure (ι ⁻¹' U) := mem_iInter₂.mp hx (ι ⁻¹' U) ⟨U, hU, hwU, rfl⟩
    obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.mp hx_cl (ι ⁻¹' V) (hV.preimage hι.continuous) hxV
    exact disjoint_left.mp hdisj hzV hzU

/-- **Exact characterization comparing metric induced nearness with compactification topological
nearness**: for a nonempty metric space $X$ and Hausdorff compactification $\iota : X \to Y$,
`inducedNearness (metricLSR X) ≠ topologicalNearness ι` holds if and only if `¬ CompactSpace X`. -/
theorem inducedNearness_metricLSR_ne_topologicalNearness_iff_not_compactSpace {X : Type u}
    {Y : Type v} [Nonempty X] [MetricSpace X] [TopologicalSpace Y] {ι : X → Y}
    (hι : TopologicalSpace.IsHausdorffCompactification ι) :
    inducedNearness (metricLSR X) ≠ topologicalNearness ι ↔ ¬ CompactSpace X :=
  ⟨fun hne hcomp ↦ hne (@inducedNearness_metricLSR_eq_topologicalNearness_of_compactSpace
      X Y _ _ hcomp _ ι hι),
    inducedNearness_metricLSR_ne_topologicalNearness_of_not_compactSpace hι⟩

/-- The identity map on the compact unit interval $[0, 1] \subseteq \mathbb{R}$ is a Hausdorff
compactification of $[0, 1]$. -/
theorem isHausdorffCompactification_id_unitInterval :
    TopologicalSpace.IsHausdorffCompactification
      (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) :=
  TopologicalSpace.isHausdorffCompactification_iff.mpr
    ⟨inferInstance, inferInstance, .id⟩

/-- **Counterexample on the compact metric space $[0, 1]$**: for the Hausdorff compactification
$\mathrm{id} : [0, 1] \to [0, 1]$, `inducedNearness (metricLSR [0, 1])` equals
`topologicalNearness id`. -/
theorem inducedNearness_metricLSR_eq_topologicalNearness_unitInterval :
    inducedNearness (metricLSR (Set.Icc (0 : ℝ) 1)) =
      topologicalNearness (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) := by
  have _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  exact inducedNearness_metricLSR_eq_topologicalNearness_of_compactSpace
    isHausdorffCompactification_id_unitInterval

end BunchesAndTopologicalNearness

end Papers.arxiv_2301_09092
