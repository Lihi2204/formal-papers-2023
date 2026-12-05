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
   Papers/arxiv_2301_09092/README.md.
-/

public import PaperLib.Topology.UniformSpace.NearnessCluster.ProximityCoarse
public import PaperLib.Topology.Coarse.HigsonCorona
public import PaperLib.Topology.Proximity.Efremovic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Preliminaries on Nearness, Proximity Clusters, and Topological Coarse Structures

This module formalizes the small-scale and large-scale preliminary definitions and propositions from
Section 2 of Shahab Kalantari, *"A concept for resemblance in large scale geometry"*
(`arXiv:2301.09092v1`), under standard Lean axioms. The general textbook nearness,
proximity-cluster, and topological-coarse foundations are imported from
`PaperLib.Topology.UniformSpace.NearnessCluster.ProximityCoarse`, alongside
`EfremovicProximity`, `TopologicalSpace.IsHausdorffCompactification`, `CoarseSpace`,
`CoarseSpace.IsProperCoarseSpace`, and `CoarseSpace.HigsonCompactification`.

## Main declarations

- `familyJoin`, `Corefines`: pairwise-union join $\mathcal{A} \vee \mathcal{B}$ and corefinement
  $\mathcal{B} \ll \mathcal{A}$ on families of subsets of $X$.
- `IsNearness`, `Nearness`, `nearnessClosure`, `nearnessTopology`, `IsHerrlichNearness`,
  `r0Space_nearnessTopology_of_isHerrlichNearness`,
  `exists_isNearness_not_r0Space_nearnessTopology`: nearness structures, their Čech closure
  operator and induced topology, $R_0$ separation under Herrlich's closure compatibility axiom,
  and an explicit counterexample on $\mathbb{N} \oplus \mathrm{Bool}$ without Herrlich's axiom.
- `IsProximityCluster`, `IsSeparatedProximity`, `pointCluster`, `ultrafilterProximityCluster`:
  clusters and separatedness in Efremovič proximity spaces, cluster incomparability, point
  clusters, and ultrafilter-generated clusters.
- `IsCompatibleCoarse`, `locallyCompactSpace_of_isProperCoarseSpace`,
  `isProperCoarseSpace_iff_compatible_and_relCompact`, `IsTopologicallyControlled`,
  `isTopologicallyControlled_iff_closure_subset`, `topologicalCoarseSpace`: compatible and proper
  coarse structures, local compactness on Hausdorff proper coarse spaces, and the topological
  coarse structure associated with a Hausdorff compactification.
- `higsonUnit_isHausdorffCompactification`, `le_topologicalCoarseSpace_higsonUnit`,
  `existsUnique_continuous_higsonCompactification_lift`: universal property of the Higson
  compactification among Hausdorff compactifications dominating the ambient coarse structure.

## Source correspondence

- `main.tex`, `\label{s1}` (§2.1, lines 58–88):
  - Join $\mathcal{A} \vee \mathcal{B}$ and corefinement $\mathcal{B} \ll \mathcal{A}$ (59–61):
    `familyJoin`, `Corefines`.
  - `\label{near}` (62–70) and Herrlich nearness (307): `IsNearness`, `Nearness`,
    `nearnessClosure`, `isCechClosureOp_nearnessClosure`, `nearnessTopology`,
    `IsHerrlichNearness`, `r0Space_nearnessTopology_of_isHerrlichNearness`,
    `exists_isNearness_not_r0Space_nearnessTopology`.
  - Efremovič proximities, clusters, and separatedness (72–87, 329): `EfremovicProximity`,
    `emptyRel_satisfies_literal_proximity_axioms_and_closure_univ_eq_empty`,
    `IsProximityCluster`, `IsSeparatedProximity`, `pointCluster`,
    `ultrafilterProximityCluster`.
- `main.tex`, `\label{s1}` (§2.2, lines 89–117):
  - `\label{defcoarse}` (89–102): `CoarseSpace`.
  - `\label{tt}` (103–107): `IsTopologicallyControlled`,
    `isTopologicallyControlled_iff_closure_subset`, `topologicalCoarseSpace`.
  - Compatible and proper coarse structures (108): `IsCompatibleCoarse`,
    `locallyCompactSpace_of_isProperCoarseSpace`,
    `isProperCoarseSpace_iff_compatible_and_relCompact`.
  - `\label{hig}` (111–117, Roe Proposition 2.39): `higsonUnit_isHausdorffCompactification`,
    `le_topologicalCoarseSpace_higsonUnit`,
    `existsUnique_continuous_higsonCompactification_lift`.
-/

namespace Papers.arxiv_2301_09092

public section

open Set Filter Function Topology BoundedContinuousFunction
open scoped SetRel Topology BoundedContinuousFunction

universe u

/-! ### 1. Subset-family join and corefinement -/

section FamilyOperations
variable {X : Type*}

/-- Pairwise-union join $\mathcal{A} \vee \mathcal{B} = \{A \cup B \mid A \in \mathcal{A},\,
B \in \mathcal{B}\}$ of two families of subsets of $X$. -/
abbrev familyJoin (𝒜 ℬ : Set (Set X)) : Set (Set X) :=
  TopologicalSpace.familyJoin 𝒜 ℬ

theorem familyJoin_def (𝒜 ℬ : Set (Set X)) :
    familyJoin 𝒜 ℬ = {C : Set X | ∃ A ∈ 𝒜, ∃ B ∈ ℬ, C = A ∪ B} :=
  TopologicalSpace.familyJoin_def 𝒜 ℬ

theorem mem_familyJoin_iff {𝒜 ℬ : Set (Set X)} {C : Set X} :
    C ∈ familyJoin 𝒜 ℬ ↔ ∃ A ∈ 𝒜, ∃ B ∈ ℬ, C = A ∪ B :=
  TopologicalSpace.mem_familyJoin_iff

/-- If $A \in \mathcal{A}$ and $B \in \mathcal{B}$, then $A \cup B \in \mathcal{A} \vee
\mathcal{B}$. -/
theorem union_mem_familyJoin {𝒜 ℬ : Set (Set X)} {A B : Set X} (hA : A ∈ 𝒜) (hB : B ∈ ℬ) :
    A ∪ B ∈ familyJoin 𝒜 ℬ :=
  TopologicalSpace.union_mem_familyJoin hA hB

/-- Commutativity of `familyJoin`:
$\mathcal{A} \vee \mathcal{B} = \mathcal{B} \vee \mathcal{A}$. -/
theorem familyJoin_comm (𝒜 ℬ : Set (Set X)) : familyJoin 𝒜 ℬ = familyJoin ℬ 𝒜 :=
  TopologicalSpace.familyJoin_comm 𝒜 ℬ

/-- Associativity of `familyJoin`: $(\mathcal{A} \vee \mathcal{B}) \vee \mathcal{C} =
\mathcal{A} \vee (\mathcal{B} \vee \mathcal{C})$. -/
theorem familyJoin_assoc (𝒜 ℬ 𝒞 : Set (Set X)) :
    familyJoin (familyJoin 𝒜 ℬ) 𝒞 = familyJoin 𝒜 (familyJoin ℬ 𝒞) :=
  TopologicalSpace.familyJoin_assoc 𝒜 ℬ 𝒞

/-- Monotonicity of `familyJoin` in both arguments. -/
theorem familyJoin_mono {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Set (Set X)} (h𝒜 : 𝒜₁ ⊆ 𝒜₂) (hℬ : ℬ₁ ⊆ ℬ₂) :
    familyJoin 𝒜₁ ℬ₁ ⊆ familyJoin 𝒜₂ ℬ₂ :=
  TopologicalSpace.familyJoin_mono h𝒜 hℬ

theorem familyJoin_empty_left (ℬ : Set (Set X)) : familyJoin ∅ ℬ = ∅ :=
  TopologicalSpace.familyJoin_empty_left ℬ

theorem familyJoin_empty_right (𝒜 : Set (Set X)) : familyJoin 𝒜 ∅ = ∅ :=
  TopologicalSpace.familyJoin_empty_right 𝒜

theorem familyJoin_singleton_singleton (A B : Set X) : familyJoin {A} {B} = {A ∪ B} :=
  TopologicalSpace.familyJoin_singleton_singleton A B

/-- Corefinement relation $\mathcal{B} \ll \mathcal{A}$ on subset families: for every
$A \in \mathcal{A}$ there exists $B \in \mathcal{B}$ with $B \subseteq A$. -/
abbrev Corefines (ℬ 𝒜 : Set (Set X)) : Prop :=
  TopologicalSpace.Corefines ℬ 𝒜

theorem corefines_def (ℬ 𝒜 : Set (Set X)) :
    Corefines ℬ 𝒜 = (∀ A ∈ 𝒜, ∃ B ∈ ℬ, B ⊆ A) :=
  TopologicalSpace.corefines_def ℬ 𝒜

theorem corefines_iff {ℬ 𝒜 : Set (Set X)} :
    Corefines ℬ 𝒜 ↔ ∀ A ∈ 𝒜, ∃ B ∈ ℬ, B ⊆ A :=
  TopologicalSpace.corefines_iff

/-- Reflexivity of `Corefines`: $\mathcal{A} \ll \mathcal{A}$. -/
theorem Corefines.refl (𝒜 : Set (Set X)) : Corefines 𝒜 𝒜 :=
  TopologicalSpace.Corefines.refl 𝒜

/-- Transitivity of `Corefines`: $\mathcal{A} \ll \mathcal{B}$ and $\mathcal{B} \ll \mathcal{C}$
imply $\mathcal{A} \ll \mathcal{C}$. -/
theorem Corefines.trans {𝒜 ℬ 𝒞 : Set (Set X)} (h₁ : Corefines 𝒜 ℬ) (h₂ : Corefines ℬ 𝒞) :
    Corefines 𝒜 𝒞 :=
  TopologicalSpace.Corefines.trans h₁ h₂

/-- Any superset corefines a subfamily:
$\mathcal{B} \subseteq \mathcal{A} \implies \mathcal{A} \ll \mathcal{B}$. -/
theorem Corefines.of_superset {𝒜 ℬ : Set (Set X)} (h : ℬ ⊆ 𝒜) : Corefines 𝒜 ℬ :=
  TopologicalSpace.Corefines.of_superset h

/-- If $\mathcal{B} \ll \mathcal{A}$, then
$\bigcap \mathcal{B} \subseteq \bigcap \mathcal{A}$. -/
theorem Corefines.sInter_subset {𝒜 ℬ : Set (Set X)} (h : Corefines ℬ 𝒜) : ⋂₀ ℬ ⊆ ⋂₀ 𝒜 :=
  TopologicalSpace.Corefines.sInter_subset h

end FamilyOperations

/-! ### 2. Nearness structures, Čech closure, Herrlich nearness, and the $R_0$ analysis -/

section Nearness

/-- Predicate asserting that $\mathfrak{N} \subseteq \mathcal{P}(\mathcal{P}(X))$ is a
**nearness** (or **near structure**) on $X$: families with nonempty intersection belong to
$\mathfrak{N}$, $\mathfrak{N}$ is upward closed under `Corefines`, no member of $\mathfrak{N}$
contains $\emptyset$, and non-members are closed under `familyJoin`. -/
abbrev IsNearness {X : Type*} (𝔑 : Set (Set (Set X))) : Prop :=
  TopologicalSpace.IsNearness 𝔑

theorem isNearness_iff {X : Type*} {𝔑 : Set (Set (Set X))} :
    IsNearness 𝔑 ↔
      (∀ ⦃𝒜 : Set (Set X)⦄, (⋂₀ 𝒜).Nonempty → 𝒜 ∈ 𝔑) ∧
        (∀ ⦃𝒜 ℬ : Set (Set X)⦄, 𝒜 ∈ 𝔑 → Corefines 𝒜 ℬ → ℬ ∈ 𝔑) ∧
        (∀ ⦃𝒜 : Set (Set X)⦄, 𝒜 ∈ 𝔑 → (∅ : Set X) ∉ 𝒜) ∧
        (∀ ⦃𝒜 ℬ : Set (Set X)⦄, 𝒜 ∉ 𝔑 → ℬ ∉ 𝔑 → familyJoin 𝒜 ℬ ∉ 𝔑) :=
  TopologicalSpace.isNearness_iff

/-- Every nearness is downward closed under subfamily inclusion. -/
theorem IsNearness.mem_of_subset {X : Type*} {𝔑 : Set (Set (Set X))} (h𝔑 : IsNearness 𝔑)
    {𝒜 ℬ : Set (Set X)} (h𝒜 : 𝒜 ∈ 𝔑) (hsub : ℬ ⊆ 𝒜) : ℬ ∈ 𝔑 :=
  TopologicalSpace.IsNearness.mem_of_subset h𝔑 h𝒜 hsub

/-- Prime-join property of a nearness: $\mathcal{A} \vee \mathcal{B} \in \mathfrak{N}$ implies
$\mathcal{A} \in \mathfrak{N}$ or $\mathcal{B} \in \mathfrak{N}$. -/
theorem IsNearness.mem_or_mem_of_familyJoin {X : Type*} {𝔑 : Set (Set (Set X))}
    (h𝔑 : IsNearness 𝔑) {𝒜 ℬ : Set (Set X)} (h : familyJoin 𝒜 ℬ ∈ 𝔑) :
    𝒜 ∈ 𝔑 ∨ ℬ ∈ 𝔑 :=
  TopologicalSpace.IsNearness.mem_or_mem_of_familyJoin h𝔑 h

/-- A singleton family $\{A\}$ belongs to a nearness $\mathfrak{N}$ iff $A$ is nonempty. -/
theorem IsNearness.singleton_mem_iff {X : Type*} {𝔑 : Set (Set (Set X))} (h𝔑 : IsNearness 𝔑)
    {A : Set X} : {A} ∈ 𝔑 ↔ A.Nonempty :=
  TopologicalSpace.IsNearness.singleton_mem_iff h𝔑

/-- Bundled **nearness structure** on a type $X$, consisting of a family
`carrier : Set (Set (Set X))` satisfying `IsNearness`. -/
abbrev Nearness (X : Type u) := TopologicalSpace.Nearness X

/-- Construct a bundled `Nearness X` from a collection satisfying `IsNearness`. -/
abbrev Nearness.ofIsNearness {X : Type*} (𝔑 : Set (Set (Set X))) (h𝔑 : IsNearness 𝔑) :
    Nearness X :=
  TopologicalSpace.Nearness.ofIsNearness 𝔑 h𝔑

theorem Nearness.mem_ofIsNearness_iff {X : Type*} {𝔑 : Set (Set (Set X))}
    {h𝔑 : IsNearness 𝔑} {𝒜 : Set (Set X)} :
    𝒜 ∈ Nearness.ofIsNearness 𝔑 h𝔑 ↔ 𝒜 ∈ 𝔑 :=
  TopologicalSpace.Nearness.mem_ofIsNearness_iff

theorem Nearness.coe_ofIsNearness {X : Type*} (𝔑 : Set (Set (Set X)))
    (h𝔑 : IsNearness 𝔑) :
    ((Nearness.ofIsNearness 𝔑 h𝔑 : Nearness X) : Set (Set (Set X))) = 𝔑 :=
  TopologicalSpace.Nearness.coe_ofIsNearness 𝔑 h𝔑

/-- Canonical topological nearness
$\{ \mathcal{A} \mid \bigcap_{A \in \mathcal{A}} \overline{A} \neq \emptyset \}$ on any
topological space $X$. -/
abbrev Nearness.topological (X : Type*) [TopologicalSpace X] : Nearness X :=
  TopologicalSpace.Nearness.topological X

theorem Nearness.mem_topological_iff {X : Type*} [TopologicalSpace X] {𝒜 : Set (Set X)} :
    𝒜 ∈ Nearness.topological X ↔ (⋂ A ∈ 𝒜, closure A).Nonempty :=
  TopologicalSpace.Nearness.mem_topological_iff

/-- Preclosure operator $\overline{A}_{\mathfrak{N}} = \{x \in X \mid \{\{x\}, A\} \in
\mathfrak{N}\}$ associated with a subset-family collection $\mathfrak{N}$. -/
abbrev nearnessClosure {X : Type*} (𝔑 : Set (Set (Set X))) (A : Set X) : Set X :=
  TopologicalSpace.nearnessClosure 𝔑 A

theorem nearnessClosure_def {X : Type*} (𝔑 : Set (Set (Set X))) (A : Set X) :
    nearnessClosure 𝔑 A = {x : X | {{x}, A} ∈ 𝔑} :=
  TopologicalSpace.nearnessClosure_def 𝔑 A

theorem mem_nearnessClosure_iff {X : Type*} {𝔑 : Set (Set (Set X))} {A : Set X} {x : X} :
    x ∈ nearnessClosure 𝔑 A ↔ {{x}, A} ∈ 𝔑 :=
  TopologicalSpace.mem_nearnessClosure_iff

/-- For every nearness $\mathfrak{N}$ on $X$, `nearnessClosure 𝔑` is a Čech closure
operator. -/
theorem isCechClosureOp_nearnessClosure {X : Type*} {𝔑 : Set (Set (Set X))}
    (h𝔑 : IsNearness 𝔑) : TopologicalSpace.IsCechClosureOp (nearnessClosure 𝔑) :=
  TopologicalSpace.isCechClosureOp_nearnessClosure h𝔑

/-- Topology on $X$ induced by a nearness $\mathfrak{N}$, whose closed sets are the fixed points
$\{A \subseteq X \mid \mathrm{nearnessClosure}(\mathfrak{N}, A) = A\}$. -/
abbrev nearnessTopology {X : Type*} {𝔑 : Set (Set (Set X))} (h𝔑 : IsNearness 𝔑) :
    TopologicalSpace X :=
  TopologicalSpace.nearnessTopology h𝔑

theorem nearnessTopology_def {X : Type*} {𝔑 : Set (Set (Set X))} (h𝔑 : IsNearness 𝔑) :
    nearnessTopology h𝔑 =
      TopologicalSpace.cechClosureTopology (nearnessClosure 𝔑)
        (isCechClosureOp_nearnessClosure h𝔑) :=
  TopologicalSpace.nearnessTopology_def h𝔑

theorem isClosed_nearnessTopology_iff {X : Type*} {𝔑 : Set (Set (Set X))}
    (h𝔑 : IsNearness 𝔑) {A : Set X} :
    @IsClosed X (nearnessTopology h𝔑) A ↔ nearnessClosure 𝔑 A = A :=
  TopologicalSpace.isClosed_nearnessTopology_iff h𝔑

theorem isOpen_nearnessTopology_iff {X : Type*} {𝔑 : Set (Set (Set X))}
    (h𝔑 : IsNearness 𝔑) {U : Set X} :
    @IsOpen X (nearnessTopology h𝔑) U ↔ nearnessClosure 𝔑 Uᶜ = Uᶜ :=
  TopologicalSpace.isOpen_nearnessTopology_iff h𝔑

/-- Predicate asserting that $\mathfrak{N}$ is a **Herrlich nearness** (*H-nearness*) on a
topological space $X$: $\mathfrak{N}$ is a nearness and $\overline{\mathcal{A}} \in \mathfrak{N}$
implies $\mathcal{A} \in \mathfrak{N}$. -/
abbrev IsHerrlichNearness {X : Type*} [TopologicalSpace X] (𝔑 : Set (Set (Set X))) : Prop :=
  TopologicalSpace.IsHerrlichNearness 𝔑

theorem isHerrlichNearness_def {X : Type*} [TopologicalSpace X] (𝔑 : Set (Set (Set X))) :
    IsHerrlichNearness 𝔑 =
      (IsNearness 𝔑 ∧ ∀ ⦃𝒜 : Set (Set X)⦄, (closure '' 𝒜) ∈ 𝔑 → 𝒜 ∈ 𝔑) :=
  TopologicalSpace.isHerrlichNearness_def 𝔑

theorem isHerrlichNearness_iff {X : Type*} [TopologicalSpace X] {𝔑 : Set (Set (Set X))} :
    IsHerrlichNearness 𝔑 ↔
      IsNearness 𝔑 ∧ ∀ ⦃𝒜 : Set (Set X)⦄, (closure '' 𝒜) ∈ 𝔑 → 𝒜 ∈ 𝔑 :=
  TopologicalSpace.isHerrlichNearness_iff

/-- If $\mathfrak{N}$ satisfies `IsHerrlichNearness` with respect to `nearnessTopology h𝔑`,
then topological closure in `nearnessTopology h𝔑` coincides with `nearnessClosure 𝔑`. -/
theorem closure_nearnessTopology_eq_of_isHerrlichNearness {X : Type*}
    {𝔑 : Set (Set (Set X))} (h𝔑 : IsNearness 𝔑)
    (hH : @IsHerrlichNearness X (nearnessTopology h𝔑) 𝔑) (A : Set X) :
    @closure X (nearnessTopology h𝔑) A = nearnessClosure 𝔑 A :=
  TopologicalSpace.closure_nearnessTopology_eq_of_isHerrlichNearness h𝔑 hH A

/-- If $\mathfrak{N}$ satisfies `IsHerrlichNearness` with respect to `nearnessTopology h𝔑`,
then `nearnessTopology h𝔑` is an $R_0$ topological space. -/
theorem r0Space_nearnessTopology_of_isHerrlichNearness {X : Type*}
    {𝔑 : Set (Set (Set X))} (h𝔑 : IsNearness 𝔑)
    (hH : @IsHerrlichNearness X (nearnessTopology h𝔑) 𝔑) :
    @R0Space X (nearnessTopology h𝔑) :=
  TopologicalSpace.r0Space_nearnessTopology_of_isHerrlichNearness h𝔑 hH

/-- **Counterexample to $R_0$ separation without Herrlich's axiom**: there exists a nearness
$\mathfrak{N}$ on $\mathbb{N} \oplus \mathrm{Bool}$ whose induced topology
`nearnessTopology h𝔑` is not an $R_0$ space. -/
theorem exists_isNearness_not_r0Space_nearnessTopology :
    ∃ 𝔑 : Set (Set (Set (ℕ ⊕ Bool))), ∃ h𝔑 : IsNearness 𝔑,
      ¬ @R0Space (ℕ ⊕ Bool) (nearnessTopology h𝔑) :=
  TopologicalSpace.exists_isNearness_not_r0Space_nearnessTopology

end Nearness

/-! ### 3. Proximity spaces, clusters, and separated proximities -/

section ProximityAndClusters

/-- On any nonempty type $X$, the empty binary relation satisfies symmetry, union distributivity,
empty avoidance, and Efremovič splitting, yet maps `Set.univ` to
$\emptyset \neq \mathrm{Set.univ}$ under $\{x \mid \{x\} \delta A\}$, illustrating the necessity
of $A \cap B \neq \emptyset \implies A \delta B$ in `EfremovicProximity`. -/
theorem emptyRel_satisfies_literal_proximity_axioms_and_closure_univ_eq_empty
    (X : Type*) [Nonempty X] :
    let rel : Set X → Set X → Prop := fun _ _ ↦ False
    (∀ A B, rel A B → rel B A) ∧
      (∀ A B C, rel A (B ∪ C) ↔ rel A B ∨ rel A C) ∧
      (∀ A B, rel A B → A ≠ ∅ ∧ B ≠ ∅) ∧
      (∀ A B, ¬ rel A B → ∃ D : Set X, ¬ rel A D ∧ ¬ rel Dᶜ B) ∧
      {x : X | rel {x} Set.univ} = ∅ ∧
      ({x : X | rel {x} Set.univ} : Set X) ≠ Set.univ :=
  ⟨fun _ _ h ↦ h, fun _ _ _ ↦ by simp, fun _ _ h ↦ False.elim h,
    fun _ _ _ ↦ ⟨∅, id, id⟩, rfl, empty_ne_univ⟩

variable {X : Type*}

/-- Predicate asserting that $\mathcal{C} \subseteq \mathcal{P}(X)$ is a **cluster** in an
Efremovič proximity space $(X, \delta)$: any two members of $\mathcal{C}$ are proximal,
membership in $\mathcal{C}$ distributes over binary unions, and any subset proximal to all members
of $\mathcal{C}$ belongs to $\mathcal{C}$. -/
abbrev IsProximityCluster (δ : EfremovicProximity X) (𝒞 : Set (Set X)) : Prop :=
  EfremovicProximity.IsProximityCluster δ 𝒞

theorem isProximityCluster_def (δ : EfremovicProximity X) (𝒞 : Set (Set X)) :
    IsProximityCluster δ 𝒞 =
      ((∀ A ∈ 𝒞, ∀ B ∈ 𝒞, δ.Rel A B) ∧
        (∀ A B : Set X, A ∪ B ∈ 𝒞 ↔ A ∈ 𝒞 ∨ B ∈ 𝒞) ∧
        (∀ A : Set X, (∀ B ∈ 𝒞, δ.Rel A B) → A ∈ 𝒞)) :=
  EfremovicProximity.isProximityCluster_def δ 𝒞

theorem isProximityCluster_iff {δ : EfremovicProximity X} {𝒞 : Set (Set X)} :
    IsProximityCluster δ 𝒞 ↔
      (∀ A ∈ 𝒞, ∀ B ∈ 𝒞, δ.Rel A B) ∧
        (∀ A B : Set X, A ∪ B ∈ 𝒞 ↔ A ∈ 𝒞 ∨ B ∈ 𝒞) ∧
        (∀ A : Set X, (∀ B ∈ 𝒞, δ.Rel A B) → A ∈ 𝒞) :=
  EfremovicProximity.isProximityCluster_iff

/-- Any two members of a proximity cluster are proximal. -/
theorem IsProximityCluster.rel {δ : EfremovicProximity X} {𝒞 : Set (Set X)}
    (h𝒞 : IsProximityCluster δ 𝒞) {A B : Set X} (hA : A ∈ 𝒞) (hB : B ∈ 𝒞) : δ.Rel A B :=
  EfremovicProximity.IsProximityCluster.rel h𝒞 hA hB

/-- Binary union distributivity for membership in a proximity cluster. -/
theorem IsProximityCluster.union_iff {δ : EfremovicProximity X} {𝒞 : Set (Set X)}
    (h𝒞 : IsProximityCluster δ 𝒞) (A B : Set X) : A ∪ B ∈ 𝒞 ↔ A ∈ 𝒞 ∨ B ∈ 𝒞 :=
  EfremovicProximity.IsProximityCluster.union_iff h𝒞 A B

/-- Maximality clause of a proximity cluster: if $A \delta B$ for all $B \in \mathcal{C}$,
then $A \in \mathcal{C}$. -/
theorem IsProximityCluster.mem_of_forall_rel {δ : EfremovicProximity X} {𝒞 : Set (Set X)}
    (h𝒞 : IsProximityCluster δ 𝒞) {A : Set X} (h : ∀ B ∈ 𝒞, δ.Rel A B) : A ∈ 𝒞 :=
  EfremovicProximity.IsProximityCluster.mem_of_forall_rel h𝒞 h

/-- The empty subset never belongs to a proximity cluster. -/
theorem IsProximityCluster.empty_notMem {δ : EfremovicProximity X} {𝒞 : Set (Set X)}
    (h𝒞 : IsProximityCluster δ 𝒞) : (∅ : Set X) ∉ 𝒞 :=
  EfremovicProximity.IsProximityCluster.empty_notMem h𝒞

/-- The whole carrier `Set.univ` belongs to every proximity cluster. -/
theorem IsProximityCluster.univ_mem {δ : EfremovicProximity X} {𝒞 : Set (Set X)}
    (h𝒞 : IsProximityCluster δ 𝒞) : Set.univ ∈ 𝒞 :=
  EfremovicProximity.IsProximityCluster.univ_mem h𝒞

/-- Proximity clusters are upward closed under subset inclusion. -/
theorem IsProximityCluster.mono {δ : EfremovicProximity X} {𝒞 : Set (Set X)}
    (h𝒞 : IsProximityCluster δ 𝒞) {A B : Set X} (hA : A ∈ 𝒞) (hAB : A ⊆ B) : B ∈ 𝒞 :=
  EfremovicProximity.IsProximityCluster.mono h𝒞 hA hAB

/-- Proximity clusters are pairwise incomparable under inclusion:
$\mathcal{C}_1 \subseteq \mathcal{C}_2$ implies $\mathcal{C}_1 = \mathcal{C}_2$. -/
theorem IsProximityCluster.eq_of_subset {δ : EfremovicProximity X} {𝒞₁ 𝒞₂ : Set (Set X)}
    (h𝒞₁ : IsProximityCluster δ 𝒞₁) (h𝒞₂ : IsProximityCluster δ 𝒞₂) (hsub : 𝒞₁ ⊆ 𝒞₂) :
    𝒞₁ = 𝒞₂ :=
  EfremovicProximity.IsProximityCluster.eq_of_subset h𝒞₁ h𝒞₂ hsub

/-- An Efremovič proximity $\delta$ is **separated** if $\{x\} \delta \{y\}$ implies $x = y$
for all $x, y \in X$. -/
abbrev IsSeparatedProximity (δ : EfremovicProximity X) : Prop :=
  EfremovicProximity.IsSeparatedProximity δ

theorem isSeparatedProximity_def (δ : EfremovicProximity X) :
    IsSeparatedProximity δ = (∀ ⦃x y : X⦄, δ.Rel {x} {y} → x = y) :=
  EfremovicProximity.isSeparatedProximity_def δ

theorem isSeparatedProximity_iff {δ : EfremovicProximity X} :
    IsSeparatedProximity δ ↔ ∀ ⦃x y : X⦄, δ.Rel {x} {y} → x = y :=
  EfremovicProximity.isSeparatedProximity_iff

/-- The **point cluster** $\sigma_x = \{A \subseteq X \mid \{x\} \delta A\}$ at $x \in X$ in
an Efremovič proximity space $(X, \delta)$. -/
abbrev pointCluster (δ : EfremovicProximity X) (x : X) : Set (Set X) :=
  EfremovicProximity.pointCluster δ x

theorem pointCluster_def (δ : EfremovicProximity X) (x : X) :
    pointCluster δ x = {A : Set X | δ.Rel {x} A} :=
  EfremovicProximity.pointCluster_def δ x

theorem mem_pointCluster_iff {δ : EfremovicProximity X} {x : X} {A : Set X} :
    A ∈ pointCluster δ x ↔ δ.Rel {x} A :=
  EfremovicProximity.mem_pointCluster_iff

/-- Every `pointCluster δ x` is a proximity cluster in $(X, \delta)$. -/
theorem isProximityCluster_pointCluster (δ : EfremovicProximity X) (x : X) :
    IsProximityCluster δ (pointCluster δ x) :=
  EfremovicProximity.isProximityCluster_pointCluster δ x

/-- The **ultrafilter proximity cluster** $\{A \subseteq X \mid \forall B \in \mathcal{U},\,
A \delta B\}$ generated by an ultrafilter $\mathcal{U}$ on $X$. -/
abbrev ultrafilterProximityCluster (δ : EfremovicProximity X) (𝒰 : Ultrafilter X) :
    Set (Set X) :=
  EfremovicProximity.ultrafilterProximityCluster δ 𝒰

theorem ultrafilterProximityCluster_def (δ : EfremovicProximity X) (𝒰 : Ultrafilter X) :
    ultrafilterProximityCluster δ 𝒰 = {A : Set X | ∀ B ∈ 𝒰, δ.Rel A B} :=
  EfremovicProximity.ultrafilterProximityCluster_def δ 𝒰

theorem mem_ultrafilterProximityCluster_iff {δ : EfremovicProximity X}
    {𝒰 : Ultrafilter X} {A : Set X} :
    A ∈ ultrafilterProximityCluster δ 𝒰 ↔ ∀ B ∈ 𝒰, δ.Rel A B :=
  EfremovicProximity.mem_ultrafilterProximityCluster_iff

/-- Every member of an ultrafilter $\mathcal{U}$ belongs to
`ultrafilterProximityCluster δ 𝒰`. -/
theorem subset_ultrafilterProximityCluster (δ : EfremovicProximity X) (𝒰 : Ultrafilter X) :
    (𝒰 : Filter X).sets ⊆ ultrafilterProximityCluster δ 𝒰 :=
  EfremovicProximity.subset_ultrafilterProximityCluster δ 𝒰

/-- For every Efremovič proximity $\delta$ and ultrafilter $\mathcal{U}$ on $X$,
`ultrafilterProximityCluster δ 𝒰` is a proximity cluster. -/
theorem isProximityCluster_ultrafilterProximityCluster (δ : EfremovicProximity X)
    (𝒰 : Ultrafilter X) : IsProximityCluster δ (ultrafilterProximityCluster δ 𝒰) :=
  EfremovicProximity.isProximityCluster_ultrafilterProximityCluster δ 𝒰

end ProximityAndClusters

/-! ### 4. Compatible/proper coarse structures, topological coarse structure, and Higson lift -/

section TopologicalCoarseAndHigson

/-- A coarse structure on a topological space $X$ is **compatible** with the topology if there
exists an open controlled entourage $U_0 \subseteq X \times X$ containing `SetRel.id`. -/
abbrev IsCompatibleCoarse (X : Type*) [TopologicalSpace X] [CoarseSpace X] : Prop :=
  CoarseSpace.IsCompatibleCoarse X

theorem isCompatibleCoarse_def (X : Type*) [TopologicalSpace X] [CoarseSpace X] :
    IsCompatibleCoarse X =
      (∃ U₀ : SetRel X X, IsOpen U₀ ∧ SetRel.id ⊆ U₀ ∧ CoarseSpace.IsControlled U₀) :=
  CoarseSpace.isCompatibleCoarse_def X

theorem isCompatibleCoarse_iff {X : Type*} [TopologicalSpace X] [CoarseSpace X] :
    IsCompatibleCoarse X ↔
      ∃ U₀ : SetRel X X, IsOpen U₀ ∧ SetRel.id ⊆ U₀ ∧ CoarseSpace.IsControlled U₀ :=
  CoarseSpace.isCompatibleCoarse_iff

/-- Every proper topological coarse space is topologically compatible. -/
theorem IsCompatibleCoarse.of_isProperCoarseSpace (X : Type*) [TopologicalSpace X]
    [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X] : IsCompatibleCoarse X :=
  CoarseSpace.IsCompatibleCoarse.of_isProperCoarseSpace X

/-- Every Hausdorff topological space equipped with a proper coarse structure is locally
compact. -/
theorem locallyCompactSpace_of_isProperCoarseSpace (X : Type*) [TopologicalSpace X] [T2Space X]
    [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X] : LocallyCompactSpace X :=
  CoarseSpace.locallyCompactSpace_of_isProperCoarseSpace X

/-- Scoped instance synthesizing `LocallyCompactSpace X` on Hausdorff proper coarse spaces
within this paper's namespace. -/
scoped instance instLocallyCompactSpaceOfIsProperCoarseSpace (X : Type*) [TopologicalSpace X]
    [T2Space X] [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X] : LocallyCompactSpace X :=
  CoarseSpace.locallyCompactSpace_of_isProperCoarseSpace X

/-- On a Hausdorff topological coarse space $X$, `CoarseSpace.IsProperCoarseSpace X` holds iff
the coarse structure is compatible with the topology and every coarsely bounded subset has
compact closure. -/
theorem isProperCoarseSpace_iff_compatible_and_relCompact {X : Type*} [TopologicalSpace X]
    [T2Space X] [CoarseSpace X] :
    CoarseSpace.IsProperCoarseSpace X ↔
      IsCompatibleCoarse X ∧ ∀ B : Set X, CoarseSpace.IsBounded B → IsCompact (closure B) :=
  CoarseSpace.isProperCoarseSpace_iff_compatible_and_relCompact

/-- Predicate asserting that an entourage $E \subseteq X \times X$ belongs to the
**topological coarse structure** associated with $\iota : X \to Y$: $E$ preserves relative
compactness in $X$, and whenever a proper filter on $E$ has first projection converging to a
corona point $w \in Y \setminus \iota(X)$, its second projection also converges to $w$. -/
abbrev IsTopologicallyControlled {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ι : X → Y) (E : SetRel X X) : Prop :=
  CoarseSpace.IsTopologicallyControlled ι E

theorem isTopologicallyControlled_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ι : X → Y) (E : SetRel X X) :
    IsTopologicallyControlled ι E =
      ((∀ K : Set X, IsCompact (closure K) → IsCompact (closure (E.image K))) ∧
        ∀ ⦃ℱ : Filter (X × X)⦄ [ℱ.NeBot], E ∈ ℱ.sets →
          ∀ ⦃w : Y⦄, w ∈ TopologicalSpace.compactificationRemainder ι →
            Filter.Tendsto (ι ∘ Prod.fst) ℱ (𝓝 w) →
              Filter.Tendsto (ι ∘ Prod.snd) ℱ (𝓝 w)) :=
  CoarseSpace.isTopologicallyControlled_def ι E

/-- **Boundary closure characterization of `IsTopologicallyControlled`**: for a Hausdorff
compactification $\iota : X \to Y$ of a locally compact space $X$, an entourage
$E \subseteq X \times X$ satisfies `IsTopologicallyControlled ι E` iff every point of
$\overline{(\iota \times \iota)(E)} \setminus (\iota(X) \times \iota(X))$ lies in
`SetRel.id`. -/
theorem isTopologicallyControlled_iff_closure_subset {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [TopologicalSpace Y] {ι : X → Y}
    (hι : TopologicalSpace.IsHausdorffCompactification ι) {E : SetRel X X} :
    IsTopologicallyControlled ι E ↔
      closure (Prod.map ι ι '' E) \ (Set.range ι ×ˢ Set.range ι) ⊆ SetRel.id :=
  CoarseSpace.isTopologicallyControlled_iff_closure_subset hι

/-- The **topological coarse structure** on a locally compact space $X$ associated with a
Hausdorff compactification $\iota : X \to Y$. -/
abbrev topologicalCoarseSpace {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [TopologicalSpace Y] {ι : X → Y} (hι : TopologicalSpace.IsHausdorffCompactification ι) :
    CoarseSpace X :=
  CoarseSpace.topologicalCoarseSpace hι

theorem isControlled_topologicalCoarseSpace_iff {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [TopologicalSpace Y] {ι : X → Y}
    (hι : TopologicalSpace.IsHausdorffCompactification ι) {E : SetRel X X} :
    @CoarseSpace.IsControlled X (topologicalCoarseSpace hι) E ↔ IsTopologicallyControlled ι E :=
  CoarseSpace.isControlled_topologicalCoarseSpace_iff hι

section HigsonUniversalProperty
variable (X : Type*) [TopologicalSpace X] [T2Space X] [CoarseSpace X]
  [CoarseSpace.IsProperCoarseSpace X]

/-- On any Hausdorff topological space $X$ with a proper coarse structure,
`CoarseSpace.higsonUnit` is a Hausdorff compactification of $X$. -/
theorem higsonUnit_isHausdorffCompactification :
    TopologicalSpace.IsHausdorffCompactification (CoarseSpace.higsonUnit (X := X)) :=
  CoarseSpace.isHausdorffCompactification_higsonUnit (X := X)

/-- On any Hausdorff proper coarse space $X$, the ambient coarse structure is contained in the
topological coarse structure associated with the Higson compactification. -/
theorem le_topologicalCoarseSpace_higsonUnit :
    (inferInstance : CoarseSpace X) ≤
      topologicalCoarseSpace (higsonUnit_isHausdorffCompactification X) :=
  CoarseSpace.le_topologicalCoarseSpace_higsonUnit X

/-- **Universal property of the Higson compactification**: if $\iota : X \to Y$ is a Hausdorff
compactification of a Hausdorff proper coarse space $X$ whose associated topological coarse
structure contains the coarse structure of $X$, then there exists a unique continuous map
$q : \mathrm{HigsonCompactification}(X) \to Y$ satisfying
$q \circ \mathrm{higsonUnit} = \iota$. -/
theorem existsUnique_continuous_higsonCompactification_lift {Y : Type*} [TopologicalSpace Y]
    {ι : X → Y} (hι : TopologicalSpace.IsHausdorffCompactification ι)
    (hle : (inferInstance : CoarseSpace X) ≤ topologicalCoarseSpace hι) :
    ∃! q : CoarseSpace.HigsonCompactification X → Y,
      Continuous q ∧ q ∘ CoarseSpace.higsonUnit = ι :=
  CoarseSpace.existsUnique_continuous_higsonCompactification_lift X hι hle

end HigsonUniversalProperty

end TopologicalCoarseAndHigson

end

end Papers.arxiv_2301_09092
