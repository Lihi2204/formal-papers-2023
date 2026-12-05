module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradipta Bandyopadhyay, Deepak Gothwal,
   "The generalised (uniform) Mazur Intersection Property", arXiv:2301.01974,
   https://arxiv.org/abs/2301.01974v1, DOI: https://doi.org/10.1016/j.jmaa.2023.127001. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2301_01974.Defs

import PaperLib.Analysis.NormedSpace.WeakCompactHull
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Canonical Compatible Classes, Dual Topologies, and Choquet's Slice Lemma

This module develops the order properties of the generalized Mazur intersection properties and
associated dual topologies with respect to the class $\mathcal{C}$, constructs the four canonical
compatible classes $\mathcal{B}, \mathcal{W}, \mathcal{K}, \mathcal{F}$ of subsets of a real
normed space $X$, establishes their dual-topology characterizations and bounded-set closure
coincidences, and proves Choquet's slice lemma on the dual closed unit ball $B(X^*)$ together with
its consequences for $\mathcal{F}$-denting and $\mathcal{K}$-denting points:

1. **Antitone monotonicity in $\mathcal{C}$** (`compatTopology_anti`,
   `closure_compatTopology_subset_of_subset`, `HasCMIP.mono_anti`,
   `HasStrongCMIP.mono_anti`, `HasCUMIP.mono_anti`,
   `HasStrongCUMIP.mono_anti`, `IsCDentingPoint.mono_anti`).
2. **The four canonical compatible classes** (`boundedSubsets`,
   `weakCompactSubsets`, `compactSubsets`,
   `finiteDimSubsets`), satisfying
   $\mathcal{F} \subseteq \mathcal{K} \subseteq \mathcal{W} \subseteq \mathcal{B}$, with
   $\tau_{\mathcal{B}}$ equal to the dual norm topology and equivalence of $\mathcal{B}$-MIP and
   strong $\mathcal{B}$-MIP.
3. **Weak$^*$ coincidence of $\tau_{\mathcal{F}}$ and $\tau_{\mathcal{K}}$ on bounded sets**
   (`compatTopology_finiteDimSubsets_eq_induced_toWeakDual`,
   `mem_closure_compatTopology_finiteDimSubsets_iff`,
   `mem_closure_compatTopology_compactSubsets_iff_finiteDimSubsets_of_isBounded`,
   `mem_closure_compatTopology_compactSubsets_iff_weakStar_of_isBounded`,
   `exists_finiteDimSubsets_subset_closedBall_dualSetBall_subset`).
4. **Extreme points of $B(X^*)$ and Choquet's slice lemma**
   (`extremePoints_closedBall_subset_sphere`,
   `exists_mem_extremePoints_of_isWeakStarSlice`,
   `exists_weakStarSlice_subset_of_mem_extremePoints`,
   `isCDentingPoint_finiteDimSubsets_of_mem_extremePoints`,
   `isCDentingPoint_compactSubsets_of_mem_extremePoints`).

## Main declarations

- `compatTopology_anti`, `HasCMIP.mono_anti`,
  `HasStrongCMIP.mono_anti`, `HasCUMIP.mono_anti`,
  `HasStrongCUMIP.mono_anti`, `IsCDentingPoint.mono_anti`.
- `boundedSubsets`, `isCompatibleClass_boundedSubsets`,
  `hasStrongCMIP_boundedSubsets_iff_hasCMIP`,
  `compatTopology_boundedSubsets`.
- `weakCompactSubsets`, `isCompatibleClass_weakCompactSubsets`,
  `mem_weakCompactSubsets_and_isClosed_and_convex_iff`.
- `compactSubsets`, `isCompatibleClass_compactSubsets`,
  `mem_compactSubsets_and_isClosed_iff`.
- `finiteDimSubsets`, `isCompatibleClass_finiteDimSubsets`,
  `mem_finiteDimSubsets_and_isClosed_and_convex_iff`.
- `finiteDimSubsets_subset_compactSubsets`,
  `compactSubsets_subset_weakCompactSubsets`,
  `weakCompactSubsets_subset_boundedSubsets`.
- `compatTopology_finiteDimSubsets_eq_induced_toWeakDual`,
  `mem_closure_compatTopology_compactSubsets_iff_weakStar_of_isBounded`,
  `exists_finiteDimSubsets_subset_closedBall_dualSetBall_subset`.
- `extremePoints_closedBall_subset_sphere`,
  `exists_mem_extremePoints_of_isWeakStarSlice`,
  `exists_weakStarSlice_subset_of_mem_extremePoints`,
  `isCDentingPoint_finiteDimSubsets_of_mem_extremePoints`,
  `isCDentingPoint_compactSubsets_of_mem_extremePoints`.

## Source correspondence

- `main.tex` (`arXiv:2301.01974v1`):
  - Section 1, Introduction (lines 105–114, 125): classical families $\mathcal{K}, \mathcal{W},
    \mathcal{F}$ and extreme points of $B(X^*)$.
  - Section 2, Definition 2.1 and discussion (lines 147–168): compatible classes $\mathcal{B},
    \mathcal{W}, \mathcal{K}, \mathcal{F}$, identification of $\tau_{\mathcal{B}}$ with the norm
    topology and $\tau_{\mathcal{F}}$ with the weak$^*$ topology, and coincidence of
    $\tau_{\mathcal{F}}$ and $\tau_{\mathcal{K}}$ on bounded subsets of $X^*$.
  - Section 3, Remark and Corollary 3.7 (lines 244, 395–403): equivalence of $\mathcal{B}$-MIP and
    strong $\mathcal{B}$-MIP, Choquet's slice lemma, and extreme points as $\mathcal{F}$-denting
    and $\mathcal{K}$-denting points.
  - Section 4, Corollary 4.4 (lines 584–586) and Section 5, Summary (lines 610–632): finite-net
    reduction from $\mathcal{K}$ to $\mathcal{F}$ on the unit ball and monotonicity across the
    hierarchy $\mathcal{F} \subseteq \mathcal{K} \subseteq \mathcal{W} \subseteq \mathcal{B}$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set
open scoped NNReal Pointwise Topology

namespace Papers.arxiv_2301_01974

open NormedSpace

/-! ### Antitone Monotonicity in the Class $\mathcal{C}$ -/

section Monotonicity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {𝒞₁ 𝒞₂ : Set (Set X)}

/-- Enlarging the class $\mathcal{C}$ refines the topology $\tau_{\mathcal{C}}$ on $X^*$ (smaller
in the `TopologicalSpace` order). -/
theorem compatTopology_anti (h : 𝒞₁ ⊆ 𝒞₂) : compatTopology 𝒞₂ ≤ compatTopology 𝒞₁ := by
  rw [← continuous_id_iff_le, continuous_def]
  intro U hU
  have hballs : ∀ f ∈ U, ∃ s : Finset {C : Set X // C ∈ 𝒞₁ ∧ Bornology.IsBounded C},
      ∃ r > 0, (s.sup (compatSeminormFamily 𝒞₁)).ball f r ⊆ U := by
    let _ : TopologicalSpace (StrongDual ℝ X) := compatTopology 𝒞₁
    exact ((withSeminorms_compatTopology 𝒞₁).isOpen_iff_mem_balls U).mp hU
  let _ : TopologicalSpace (StrongDual ℝ X) := compatTopology 𝒞₂
  rw [(withSeminorms_compatTopology 𝒞₂).isOpen_iff_mem_balls]
  intro f hf
  obtain ⟨s, r, hr, hsU⟩ := hballs f hf
  let emb : {C : Set X // C ∈ 𝒞₁ ∧ Bornology.IsBounded C} ↪
      {C : Set X // C ∈ 𝒞₂ ∧ Bornology.IsBounded C} :=
    ⟨fun i ↦ ⟨i.1, h i.2.1, i.2.2⟩, fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj hab)⟩
  refine ⟨s.map emb, r, hr, ?_⟩
  rw [Finset.sup_map]
  have hcomp : compatSeminormFamily 𝒞₂ ∘ emb = compatSeminormFamily 𝒞₁ := by
    ext i g
    simp only [Function.comp_apply, compatSeminormFamily_apply, dualBoundedSeminorm_apply]
    rfl
  rwa [hcomp]

/-- Enlarging the class $\mathcal{C}$ shrinks $\tau_{\mathcal{C}}$-closures in $X^*$. -/
theorem closure_compatTopology_subset_of_subset (h : 𝒞₁ ⊆ 𝒞₂) {S : Set (StrongDual ℝ X)} :
    @closure _ (compatTopology 𝒞₂) S ⊆ @closure _ (compatTopology 𝒞₁) S := by
  let _ : TopologicalSpace (StrongDual ℝ X) := compatTopology 𝒞₂
  refine closure_minimal (@subset_closure _ (compatTopology 𝒞₁) S) ?_
  rw [← isOpen_compl_iff]
  have hcont : @Continuous _ _ (compatTopology 𝒞₂) (compatTopology 𝒞₁) id :=
    continuous_id_iff_le.mpr (compatTopology_anti h)
  exact continuous_def.mp hcont _ (@isClosed_closure _ (compatTopology 𝒞₁) S).isOpen_compl

/-- Antitone monotonicity of the $\mathcal{C}$-Mazur intersection property with respect to
inclusion of classes $\mathcal{C}_1 \subseteq \mathcal{C}_2$. -/
theorem HasCMIP.mono_anti (h : 𝒞₁ ⊆ 𝒞₂) (h₂ : HasCMIP X 𝒞₂) : HasCMIP X 𝒞₁ := by
  rw [hasCMIP_iff] at h₂ ⊢
  exact fun C hC ↦ h₂ (h hC)

/-- Antitone monotonicity of the strong $\mathcal{C}$-Mazur intersection property with respect to
inclusion of classes $\mathcal{C}_1 \subseteq \mathcal{C}_2$. -/
theorem HasStrongCMIP.mono_anti (h : 𝒞₁ ⊆ 𝒞₂) (h₂ : HasStrongCMIP X 𝒞₂) : HasStrongCMIP X 𝒞₁ := by
  rw [hasStrongCMIP_iff] at h₂ ⊢
  exact fun C hC ↦ h₂ (h hC)

/-- Antitone monotonicity of the $\mathcal{C}$-uniform Mazur intersection property with respect to
inclusion of classes $\mathcal{C}_1 \subseteq \mathcal{C}_2$. -/
theorem HasCUMIP.mono_anti (h : 𝒞₁ ⊆ 𝒞₂) (h₂ : HasCUMIP X 𝒞₂) : HasCUMIP X 𝒞₁ := by
  rw [hasCUMIP_iff] at h₂ ⊢
  intro ε hε M hM
  obtain ⟨K, hK, η, hη, hηε, H⟩ := h₂ ε hε M hM
  exact ⟨K, hK, η, hη, hηε, fun C hC ↦ H (h hC)⟩

/-- Antitone monotonicity of the strong $\mathcal{C}$-uniform Mazur intersection property with
respect to inclusion of classes $\mathcal{C}_1 \subseteq \mathcal{C}_2$. -/
theorem HasStrongCUMIP.mono_anti (h : 𝒞₁ ⊆ 𝒞₂) (h₂ : HasStrongCUMIP X 𝒞₂) :
    HasStrongCUMIP X 𝒞₁ := by
  rw [hasStrongCUMIP_iff] at h₂ ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := h₂ ε hε
  exact ⟨δ, hδ, fun C hC ↦ H (h hC)⟩

/-- Antitone monotonicity of $\mathcal{C}$-denting points with respect to inclusion of classes
$\mathcal{C}_1 \subseteq \mathcal{C}_2$. -/
theorem IsCDentingPoint.mono_anti (h : 𝒞₁ ⊆ 𝒞₂) {f : StrongDual ℝ X}
    (hf : IsCDentingPoint 𝒞₂ f) : IsCDentingPoint 𝒞₁ f := by
  rw [isCDentingPoint_iff] at hf ⊢
  exact ⟨hf.1, fun A hA ↦ hf.2 A (h hA)⟩

end Monotonicity

/-! ### The Class $\mathcal{B}$ of Bounded Subsets -/

section BoundedSubsetsMetric

variable {X : Type*} [NormedAddCommGroup X]

variable (X) in
/-- The family $\mathcal{B}$ of all norm-bounded subsets of $X$. -/
def boundedSubsets : Set (Set X) := {A : Set X | Bornology.IsBounded A}

variable (X) in
theorem boundedSubsets_def : boundedSubsets X = {A : Set X | Bornology.IsBounded A} := rfl

@[simp, grind =]
theorem mem_boundedSubsets_iff {A : Set X} : A ∈ boundedSubsets X ↔ Bornology.IsBounded A :=
  Iff.rfl

end BoundedSubsetsMetric

section BoundedSubsets

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma isBounded_closedAbsConvexHull_of_isBounded {A : Set X} (hA : Bornology.IsBounded A) :
    Bornology.IsBounded (closedAbsConvexHull ℝ A) := by
  obtain ⟨R, _, hAR⟩ := hA.exists_pos_norm_le
  refine Metric.isBounded_closedBall.subset (closedAbsConvexHull_min
    (fun x hx ↦ mem_closedBall_zero_iff.mpr (hAR x hx))
    ⟨balanced_closedBall_zero, convex_closedBall (0 : X) R⟩ Metric.isClosed_closedBall)

/-- The family $\mathcal{B}$ of all norm-bounded subsets of $X$ is a compatible class. -/
theorem isCompatibleClass_boundedSubsets : IsCompatibleClass (boundedSubsets X) := by
  rw [isCompatibleClass_iff]
  exact ⟨Bornology.isBounded_empty, fun _ hC ↦ hC,
    fun _ hC α _ ↦ (hC.smul₀ α).add Bornology.isBounded_singleton,
    fun _ hC _ ↦ hC.union Bornology.isBounded_singleton,
    fun _ hC ↦ isBounded_closedAbsConvexHull_of_isBounded hC,
    fun _ _ hC hAC ↦ hC.subset hAC, fun _ _ h₁ h₂ ↦ h₁.union h₂⟩

/-- For the class $\mathcal{B}$ of all bounded subsets, the strong $\mathcal{B}$-Mazur intersection
property and the $\mathcal{B}$-Mazur intersection property coincide. -/
theorem hasStrongCMIP_boundedSubsets_iff_hasCMIP :
    HasStrongCMIP X (boundedSubsets X) ↔ HasCMIP X (boundedSubsets X) := by
  refine ⟨HasStrongCMIP.hasCMIP, fun h ↦ ?_⟩
  rw [hasStrongCMIP_iff]
  rw [hasCMIP_iff] at h
  intro C hC _ hCv β _
  exact h (hC.add (Metric.isBounded_closedBall.smul₀ β)).closure isClosed_closure
    (hCv.add ((convex_closedBall (0 : X) 1).smul β)).closure

/-- The topology $\tau_{\mathcal{B}}$ of uniform convergence on bounded subsets of $X$ coincides
with the operator-norm topology on $X^*$. -/
theorem compatTopology_boundedSubsets :
    compatTopology (boundedSubsets X) = (inferInstance : TopologicalSpace (StrongDual ℝ X)) := by
  refine le_antisymm ?_ (norm_topology_le_compatTopology (boundedSubsets X))
  rw [← continuous_id_iff_le, continuous_def]
  intro U hU
  let _ : TopologicalSpace (StrongDual ℝ X) := compatTopology (boundedSubsets X)
  rw [isOpen_iff_mem_nhds]
  intro f hf
  obtain ⟨ε, hε, hfU⟩ := Metric.isOpen_iff.mp hU f hf
  rw [mem_nhds_compatTopology_iff isCompatibleClass_boundedSubsets]
  refine ⟨Metric.closedBall (0 : X) 1, Metric.isBounded_closedBall, ε, hε, fun g hg ↦ hfU ?_⟩
  rw [mem_dualSetBall_iff, dualSetSeminorm_closedBall_zero_one] at hg
  rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev]

end BoundedSubsets

/-! ### The Class $\mathcal{W}$ of Relatively Weakly Compact Subsets -/

section WeakCompactSubsets

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (X) in
/-- The family $\mathcal{W}$ of subsets of $X$ contained in a weakly compact subset of $X$. -/
def weakCompactSubsets : Set (Set X) :=
  {A : Set X | ∃ W : Set X, IsCompact (toWeakSpace ℝ X '' W) ∧ A ⊆ W}

variable (X) in
theorem weakCompactSubsets_def :
    weakCompactSubsets X = {A : Set X | ∃ W : Set X, IsCompact (toWeakSpace ℝ X '' W) ∧ A ⊆ W} :=
  rfl

@[simp, grind =]
theorem mem_weakCompactSubsets_iff {A : Set X} :
    A ∈ weakCompactSubsets X ↔ ∃ W : Set X, IsCompact (toWeakSpace ℝ X '' W) ∧ A ⊆ W := Iff.rfl

/-- Membership in $\mathcal{W}$ is equivalent to compactness of the weak closure of $A$ in
`WeakSpace ℝ X`. -/
theorem mem_weakCompactSubsets_iff_isCompact_closure {A : Set X} :
    A ∈ weakCompactSubsets X ↔ IsCompact (closure (toWeakSpace ℝ X '' A)) := by
  rw [mem_weakCompactSubsets_iff]
  refine ⟨fun ⟨W, hW_cpt, hAW⟩ ↦ hW_cpt.closure_of_subset (Set.image_mono hAW), fun hA ↦ ?_⟩
  refine ⟨toWeakSpace ℝ X ⁻¹' closure (toWeakSpace ℝ X '' A),
    by rwa [(toWeakSpace ℝ X).surjective.image_preimage], fun x hx ↦ ?_⟩
  rw [mem_preimage]
  exact subset_closure ⟨x, hx, rfl⟩

/-- Every member of $\mathcal{W}$ is norm-bounded ($\mathcal{W} \subseteq \mathcal{B}$). -/
theorem weakCompactSubsets_subset_boundedSubsets : weakCompactSubsets X ⊆ boundedSubsets X := by
  rintro A ⟨W, hW_cpt, hAW⟩
  exact (IsCompact.isBounded_toWeakSpace_preimage (𝕜 := ℝ) (E := X) hW_cpt).subset
    fun x hx ↦ mem_preimage.mpr (mem_image_of_mem _ (hAW hx))

/-- In a real Banach space $X$, the family $\mathcal{W}$ of relatively weakly compact subsets is a
compatible class. -/
theorem isCompatibleClass_weakCompactSubsets [CompleteSpace X] :
    IsCompatibleClass (weakCompactSubsets X) := by
  rw [isCompatibleClass_iff]
  refine ⟨⟨∅, by simp, Subset.rfl⟩,
    fun C hC ↦ weakCompactSubsets_subset_boundedSubsets hC, ?_, ?_, ?_, ?_, ?_⟩
  · rintro C ⟨W, hW_cpt, hCW⟩ α x
    refine ⟨α • W + {x}, ?_, Set.add_subset_add_right (Set.smul_set_mono hCW)⟩
    have himg : toWeakSpace ℝ X '' (α • W + {x}) =
        (fun z : WeakSpace ℝ X ↦ α • z + toWeakSpace ℝ X x) '' (toWeakSpace ℝ X '' W) := by
      ext z
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, u, hu, rfl⟩, rfl⟩
        rw [Set.mem_singleton_iff.mp hu]
        exact ⟨toWeakSpace ℝ X w, ⟨w, hw, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨α • w + x, ⟨α • w, ⟨w, hw, rfl⟩, x, rfl, rfl⟩, by simp⟩
    rw [himg]
    exact hW_cpt.image (by fun_prop)
  · rintro C ⟨W, hW_cpt, hCW⟩ x
    refine ⟨W ∪ {x}, ?_, Set.union_subset_union_left _ hCW⟩
    rw [Set.image_union, Set.image_singleton]
    exact hW_cpt.union isCompact_singleton
  · intro C hC
    rw [mem_weakCompactSubsets_iff_isCompact_closure] at hC
    exact ⟨closedAbsConvexHull ℝ C, isCompact_toWeakSpace_closedAbsConvexHull hC, Subset.rfl⟩
  · exact fun _ _ ⟨W, hW_cpt, hCW⟩ hAC ↦ ⟨W, hW_cpt, hAC.trans hCW⟩
  · rintro C₁ C₂ ⟨W₁, hW₁, h₁⟩ ⟨W₂, hW₂, h₂⟩
    refine ⟨W₁ ∪ W₂, ?_, Set.union_subset_union h₁ h₂⟩
    rw [Set.image_union]
    exact hW₁.union hW₂

/-- The closed convex members of $\mathcal{W}$ are precisely the weakly compact convex subsets of
$X$. -/
theorem mem_weakCompactSubsets_and_isClosed_and_convex_iff {A : Set X} :
    (A ∈ weakCompactSubsets X ∧ IsClosed A ∧ Convex ℝ A) ↔
      (IsCompact (toWeakSpace ℝ X '' A) ∧ Convex ℝ A) := by
  constructor
  · rintro ⟨hA_mem, hA_closed, hA_conv⟩
    rw [mem_weakCompactSubsets_iff_isCompact_closure, ← hA_conv.toWeakSpace_closure ℝ,
      hA_closed.closure_eq] at hA_mem
    exact ⟨hA_mem, hA_conv⟩
  · rintro ⟨hA_cpt, hA_conv⟩
    refine ⟨⟨A, hA_cpt, Subset.rfl⟩, ?_, hA_conv⟩
    rw [← Set.preimage_image_eq A (toWeakSpace ℝ X).injective]
    exact hA_cpt.isClosed.preimage (toWeakSpaceCLM ℝ X).continuous

end WeakCompactSubsets

/-! ### The Class $\mathcal{K}$ of Relatively Norm-Compact Subsets -/

section CompactSubsetsMetric

variable {X : Type*} [NormedAddCommGroup X]

variable (X) in
/-- The family $\mathcal{K}$ of subsets of $X$ contained in a norm-compact subset of $X$. -/
def compactSubsets : Set (Set X) := {A : Set X | ∃ K : Set X, IsCompact K ∧ A ⊆ K}

variable (X) in
theorem compactSubsets_def : compactSubsets X = {A : Set X | ∃ K : Set X, IsCompact K ∧ A ⊆ K} :=
  rfl

@[simp, grind =]
theorem mem_compactSubsets_iff {A : Set X} :
    A ∈ compactSubsets X ↔ ∃ K : Set X, IsCompact K ∧ A ⊆ K := Iff.rfl

/-- Membership in $\mathcal{K}$ is equivalent to norm-compactness of the closure $\overline{A}$. -/
theorem mem_compactSubsets_iff_isCompact_closure {A : Set X} :
    A ∈ compactSubsets X ↔ IsCompact (closure A) := by
  rw [mem_compactSubsets_iff]
  exact ⟨fun ⟨K, hK, hAK⟩ ↦ hK.closure_of_subset hAK, fun hA ↦ ⟨closure A, hA, subset_closure⟩⟩

/-- In a complete normed space $X$, membership in $\mathcal{K}$ is equivalent to total
boundedness. -/
theorem mem_compactSubsets_iff_totallyBounded [CompleteSpace X] {A : Set X} :
    A ∈ compactSubsets X ↔ TotallyBounded A := by
  rw [mem_compactSubsets_iff_isCompact_closure, isCompact_iff_totallyBounded_isComplete]
  exact ⟨fun h ↦ h.1.subset subset_closure, fun h ↦ ⟨h.closure, isClosed_closure.isComplete⟩⟩

/-- The closed members of $\mathcal{K}$ are precisely the norm-compact subsets of $X$. -/
theorem mem_compactSubsets_and_isClosed_iff {A : Set X} :
    (A ∈ compactSubsets X ∧ IsClosed A) ↔ IsCompact A := by
  rw [mem_compactSubsets_iff]
  exact ⟨fun ⟨⟨K, hK, hAK⟩, hAc⟩ ↦ hK.of_isClosed_subset hAc hAK,
    fun hA ↦ ⟨⟨A, hA, Subset.rfl⟩, hA.isClosed⟩⟩

end CompactSubsetsMetric

section CompactSubsets

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every relatively norm-compact subset is relatively weakly compact
($\mathcal{K} \subseteq \mathcal{W}$). -/
theorem compactSubsets_subset_weakCompactSubsets : compactSubsets X ⊆ weakCompactSubsets X :=
  fun _ ⟨K, hK, hAK⟩ ↦ ⟨K, hK.image (toWeakSpaceCLM ℝ X).continuous, hAK⟩

/-- In a real Banach space $X$, the family $\mathcal{K}$ of relatively norm-compact subsets is a
compatible class. -/
theorem isCompatibleClass_compactSubsets [CompleteSpace X] :
    IsCompatibleClass (compactSubsets X) := by
  rw [isCompatibleClass_iff]
  refine ⟨⟨∅, isCompact_empty, Subset.rfl⟩, fun _ ⟨_, hK, hCK⟩ ↦ hK.isBounded.subset hCK,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro C ⟨K, hK, hCK⟩ α x
    refine ⟨(fun y : X ↦ α • y + x) '' K, hK.image (by fun_prop), ?_⟩
    rintro _ ⟨_, ⟨y, hy, rfl⟩, _, rfl, rfl⟩
    exact ⟨y, hCK hy, rfl⟩
  · exact fun _ ⟨K, hK, hCK⟩ x ↦
      ⟨K ∪ {x}, hK.union isCompact_singleton, Set.union_subset_union_left _ hCK⟩
  · rintro C ⟨K, hK, hCK⟩
    rw [mem_compactSubsets_iff_totallyBounded, closedAbsConvexHull_eq_closure_absConvexHull,
      absConvexHull_eq_convexHull_balancedHull]
    have hbal_sub : balancedHull ℝ C ⊆
        (fun p : ℝ × X ↦ p.1 • p.2) '' (Metric.closedBall (0 : ℝ) 1 ×ˢ K) := by
      intro z hz
      obtain ⟨r, hr, y, hy, rfl⟩ := mem_balancedHull_iff.mp hz
      exact ⟨(r, y), ⟨mem_closedBall_zero_iff.mpr hr, hCK hy⟩, rfl⟩
    have hbal_cpt : IsCompact
        ((fun p : ℝ × X ↦ p.1 • p.2) '' (Metric.closedBall (0 : ℝ) 1 ×ˢ K)) :=
      ((isCompact_closedBall (0 : ℝ) 1).prod hK).image continuous_smul
    exact ((hbal_cpt.totallyBounded.subset hbal_sub).convexHull).closure
  · exact fun _ _ ⟨K, hK, hCK⟩ hAC ↦ ⟨K, hK, hAC.trans hCK⟩
  · exact fun _ _ ⟨K₁, hK₁, h₁⟩ ⟨K₂, hK₂, h₂⟩ ↦
      ⟨K₁ ∪ K₂, hK₁.union hK₂, Set.union_subset_union h₁ h₂⟩

end CompactSubsets

/-! ### The Class $\mathcal{F}$ of Bounded Finite-Dimensional Subsets -/

section FiniteDimSubsets

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma finiteDimensional_of_le {U V : Submodule ℝ X} (hUV : U ≤ V)
    [FiniteDimensional ℝ V] : FiniteDimensional ℝ U :=
  Module.Finite.of_injective (Submodule.inclusion hUV) (Submodule.inclusion_injective hUV)

variable (X) in
/-- The family $\mathcal{F}$ of norm-bounded subsets of $X$ whose linear span is
finite-dimensional. -/
def finiteDimSubsets : Set (Set X) :=
  {A : Set X | Bornology.IsBounded A ∧ FiniteDimensional ℝ (Submodule.span ℝ A)}

variable (X) in
theorem finiteDimSubsets_def :
    finiteDimSubsets X =
      {A : Set X | Bornology.IsBounded A ∧ FiniteDimensional ℝ (Submodule.span ℝ A)} := rfl

@[simp, grind =]
theorem mem_finiteDimSubsets_iff {A : Set X} :
    A ∈ finiteDimSubsets X ↔ Bornology.IsBounded A ∧ FiniteDimensional ℝ (Submodule.span ℝ A) :=
  Iff.rfl

/-- The family $\mathcal{F}$ of bounded subsets with finite-dimensional span is a compatible class
in every real normed space $X$ (without requiring completeness of $X$). -/
theorem isCompatibleClass_finiteDimSubsets : IsCompatibleClass (finiteDimSubsets X) := by
  rw [isCompatibleClass_iff]
  refine ⟨⟨Bornology.isBounded_empty, by rw [Submodule.span_empty]; infer_instance⟩,
    fun _ hC ↦ hC.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hC α x
    have : FiniteDimensional ℝ (Submodule.span ℝ C) := hC.2
    have hle : Submodule.span ℝ (α • C + {x}) ≤ Submodule.span ℝ C ⊔ Submodule.span ℝ {x} := by
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨y, hy, rfl⟩, u, hu, rfl⟩
      rw [Set.mem_singleton_iff.mp hu]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ α (Submodule.subset_span hy))
        (Submodule.subset_span (Set.mem_singleton x))
    exact ⟨(hC.1.smul₀ α).add Bornology.isBounded_singleton, finiteDimensional_of_le hle⟩
  · intro C hC x
    have : FiniteDimensional ℝ (Submodule.span ℝ C) := hC.2
    refine ⟨hC.1.union Bornology.isBounded_singleton, ?_⟩
    rw [Submodule.span_union]
    infer_instance
  · intro C hC
    let V : Submodule ℝ X := Submodule.span ℝ C
    have : FiniteDimensional ℝ V := hC.2
    have hV_bal : Balanced ℝ (V : Set X) := fun c _ _ ⟨y, hy, hcy⟩ ↦ hcy ▸ V.smul_mem c hy
    have hsub : closedAbsConvexHull ℝ C ⊆ (V : Set X) :=
      closedAbsConvexHull_min Submodule.subset_span ⟨hV_bal, V.convex⟩
        V.isClosed_of_finiteDimensional
    exact ⟨isBounded_closedAbsConvexHull_of_isBounded hC.1,
      finiteDimensional_of_le (Submodule.span_le.mpr hsub)⟩
  · intro C A hC hAC
    have : FiniteDimensional ℝ (Submodule.span ℝ C) := hC.2
    exact ⟨hC.1.subset hAC, finiteDimensional_of_le (Submodule.span_mono hAC)⟩
  · intro C₁ C₂ h₁ h₂
    have : FiniteDimensional ℝ (Submodule.span ℝ C₁) := h₁.2
    have : FiniteDimensional ℝ (Submodule.span ℝ C₂) := h₂.2
    refine ⟨h₁.1.union h₂.1, ?_⟩
    rw [Submodule.span_union]
    infer_instance

/-- Every bounded subset with finite-dimensional span is relatively norm-compact
($\mathcal{F} \subseteq \mathcal{K}$), even without completeness of $X$. -/
theorem finiteDimSubsets_subset_compactSubsets : finiteDimSubsets X ⊆ compactSubsets X := by
  intro A hA
  let V : Submodule ℝ X := Submodule.span ℝ A
  have : FiniteDimensional ℝ V := hA.2
  obtain ⟨R, _, hR⟩ := hA.1.exists_pos_norm_le
  exact ⟨V.subtype '' Metric.closedBall (0 : V) R,
    (isCompact_closedBall (0 : V) R).image V.subtypeL.continuous,
    fun a ha ↦ ⟨⟨a, Submodule.subset_span ha⟩, mem_closedBall_zero_iff.mpr (hR a ha), rfl⟩⟩

/-- The closed convex members of $\mathcal{F}$ are precisely the compact convex subsets of $X$
having finite-dimensional affine direction. -/
theorem mem_finiteDimSubsets_and_isClosed_and_convex_iff {A : Set X} :
    (A ∈ finiteDimSubsets X ∧ IsClosed A ∧ Convex ℝ A) ↔
      (IsCompact A ∧ Convex ℝ A ∧ FiniteDimensional ℝ (affineSpan ℝ A).direction) := by
  constructor
  · rintro ⟨hA_fd, hA_closed, hA_conv⟩
    have : FiniteDimensional ℝ (Submodule.span ℝ A) := hA_fd.2
    have hdir_le : (affineSpan ℝ A).direction ≤ Submodule.span ℝ A := by
      rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)
    exact ⟨mem_compactSubsets_and_isClosed_iff.mp
      ⟨finiteDimSubsets_subset_compactSubsets hA_fd, hA_closed⟩,
      hA_conv, finiteDimensional_of_le hdir_le⟩
  · rintro ⟨hA_cpt, hA_conv, hA_dir⟩
    refine ⟨⟨hA_cpt.isBounded, ?_⟩, hA_cpt.isClosed, hA_conv⟩
    rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · rw [Submodule.span_empty]; infer_instance
    · have : FiniteDimensional ℝ (affineSpan ℝ A).direction := hA_dir
      have hspan_le : Submodule.span ℝ A ≤
          (affineSpan ℝ A).direction ⊔ Submodule.span ℝ {a₀} := by
        rw [Submodule.span_le]
        intro a ha
        have hmem_dir : a - a₀ ∈ (affineSpan ℝ A).direction := by
          rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ ha ha₀
        rw [(sub_add_cancel a a₀).symm]
        exact Submodule.add_mem_sup hmem_dir (Submodule.subset_span (Set.mem_singleton a₀))
      exact finiteDimensional_of_le hspan_le

end FiniteDimSubsets

/-! ### Weak$^*$ Identification of $\tau_{\mathcal{F}}$ and Coincidence with $\tau_{\mathcal{K}}$ on
Bounded Sets -/

section FiniteNetMetric

variable {X : Type*} [NormedAddCommGroup X]

private lemma exists_finite_subset_forall_norm_sub_lt {C : Set X} (hC : TotallyBounded C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Set X, F.Finite ∧ F ⊆ C ∧ ∀ y ∈ C, ∃ x ∈ F, ‖y - x‖ < δ := by
  classical
  obtain ⟨t, ht_fin, hCt⟩ := Metric.totallyBounded_iff.mp hC (δ / 2) (half_pos hδ)
  let t' : Set X := {z ∈ t | (C ∩ Metric.ball z (δ / 2)).Nonempty}
  have : Finite t' := (ht_fin.subset (Set.sep_subset _ _)).to_subtype
  let pick : t' → X := fun z ↦ z.2.2.choose
  have hpick_mem : ∀ z : t', pick z ∈ C ∩ Metric.ball z.1 (δ / 2) := fun z ↦ z.2.2.choose_spec
  refine ⟨Set.range pick, Set.finite_range pick, ?_, fun y hy ↦ ?_⟩
  · rintro _ ⟨z, rfl⟩; exact (hpick_mem z).1
  · obtain ⟨z, hzt, hyz⟩ := Set.mem_iUnion₂.mp (hCt hy)
    let z' : t' := ⟨z, hzt, ⟨y, hy, hyz⟩⟩
    refine ⟨pick z', Set.mem_range_self z', ?_⟩
    rw [← dist_eq_norm]
    have h₁ : dist y z < δ / 2 := Metric.mem_ball.mp hyz
    have h₂ : dist z (pick z') < δ / 2 := dist_comm z _ ▸ Metric.mem_ball.mp (hpick_mem z').2
    linarith [dist_triangle y z (pick z')]

end FiniteNetMetric

section WeakStarAndCompactCoincidence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma mem_dualSetBall_of_finite_net {C F : Set X} (hCbdd : Bornology.IsBounded C)
    (hFC : F ⊆ C) {M δ ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε)
    (hnet : ∀ y ∈ C, ∃ x ∈ F, ‖y - x‖ < δ)
    {f g : StrongDual ℝ X} (hfg : ‖f - g‖ ≤ M) (hMδ : M * δ ≤ ε / 4)
    (hgF : g ∈ dualSetBall F f (ε / 2)) :
    g ∈ dualSetBall C f ε := by
  rw [mem_dualSetBall_iff] at hgF ⊢
  refine lt_of_le_of_lt ((dualSetSeminorm_le_iff hCbdd).mpr ⟨by positivity, fun y hy ↦ ?_⟩)
    (by linarith : 3 * ε / 4 < ε)
  obtain ⟨x, hxF, hyx⟩ := hnet y hy
  have hx_le : |(f - g) x| ≤ ε / 2 :=
    (abs_apply_le_dualSetSeminorm (hCbdd.subset hFC) hxF).trans hgF.le
  have hyx_le : |(f - g) (y - x)| ≤ M * δ := by
    rw [← Real.norm_eq_abs]
    exact ((f - g).le_opNorm (y - x)).trans (mul_le_mul hfg hyx.le (norm_nonneg _) hM)
  have hsplit : (f - g) y = (f - g) x + (f - g) (y - x) := by rw [← map_add, add_sub_cancel]
  linarith [congrArg abs hsplit ▸ abs_add_le ((f - g) x) ((f - g) (y - x))]

/-- The topology $\tau_{\mathcal{F}}$ on $X^*$ coincides with the weak$^*$ topology induced by
`StrongDual.toWeakDual : StrongDual ℝ X → WeakDual ℝ X`. -/
theorem compatTopology_finiteDimSubsets_eq_induced_toWeakDual :
    compatTopology (finiteDimSubsets X) =
      TopologicalSpace.induced StrongDual.toWeakDual inferInstance := by
  refine le_antisymm
    (continuous_iff_le_induced.mp
      (continuous_toWeakDual_of_compatTopology isCompatibleClass_finiteDimSubsets)) ?_
  rw [← continuous_id_iff_le, continuous_def]
  intro U hU
  rw [@isOpen_iff_mem_nhds _ (TopologicalSpace.induced StrongDual.toWeakDual inferInstance)]
  intro f hf
  have hU_nhds : U ∈ @nhds _ (compatTopology (finiteDimSubsets X)) f := by
    let _ : TopologicalSpace (StrongDual ℝ X) := compatTopology (finiteDimSubsets X)
    exact hU.mem_nhds hf
  obtain ⟨C, hC, ε, hε, hCU⟩ :=
    (mem_nhds_compatTopology_iff isCompatibleClass_finiteDimSubsets).mp hU_nhds
  let V : Submodule ℝ X := Submodule.span ℝ C
  have : FiniteDimensional ℝ V := hC.2
  obtain ⟨R, hRpos, hCR⟩ := hC.1.exists_pos_norm_le
  let b := Module.Basis.ofVectorSpace ℝ V
  obtain ⟨K, hKpos, hK⟩ := b.exists_opNorm_le (F := ℝ)
  let δ : ℝ := ε / (2 * K * R)
  have hδpos : 0 < δ := by positivity
  classical
  cases nonempty_fintype (Module.Basis.ofVectorSpaceIndex ℝ V)
  let W : Set (WeakDual ℝ X) :=
    ⋂ i : Module.Basis.ofVectorSpaceIndex ℝ V, {φ : WeakDual ℝ X | |φ (b i : X) - f (b i : X)| < δ}
  have hW_nhds : W ∈ 𝓝 (StrongDual.toWeakDual f) := by
    refine Filter.iInter_mem.mpr fun i ↦ ?_
    have hcont : Continuous fun φ : WeakDual ℝ X ↦ |φ (b i : X) - f (b i : X)| :=
      continuous_abs.comp
        ((WeakBilin.eval_continuous (topDualPairing ℝ X) (b i : X)).sub continuous_const)
    exact (isOpen_lt hcont continuous_const).mem_nhds (by simpa using hδpos)
  rw [nhds_induced]
  refine Filter.mem_of_superset (Filter.preimage_mem_comap hW_nhds) fun g hg ↦ hCU ?_
  rw [mem_dualSetBall_iff]
  let u : V →L[ℝ] ℝ := (f - g).comp V.subtypeL
  have hu_norm : ‖u‖ ≤ K * δ := hK hδpos.le fun i ↦ by
    have hgi : |g (b i : X) - f (b i : X)| < δ := Set.mem_iInter.mp hg i
    rw [Real.norm_eq_abs]
    change |(f - g) (b i : X)| ≤ δ
    simpa [sub_apply, abs_sub_comm] using hgi.le
  have hKdR : K * δ * R = ε / 2 := by dsimp [δ]; field_simp [hKpos.ne', hRpos.ne']
  refine lt_of_le_of_lt ((dualSetSeminorm_le_iff hC.1).mpr ⟨by positivity, fun y hy ↦ ?_⟩)
    (half_lt_self hε)
  let y' : V := ⟨y, Submodule.subset_span hy⟩
  calc
    |(f - g) y| = ‖u y'‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖u‖ * ‖y'‖ := u.le_opNorm y'
    _ ≤ (K * δ) * R :=
      mul_le_mul hu_norm (hCR y hy) (norm_nonneg y') (mul_nonneg hKpos.le hδpos.le)
    _ = ε / 2 := hKdR

/-- Closure in $\tau_{\mathcal{F}}$ coincides with weak$^*$ closure on $X^*$. -/
theorem mem_closure_compatTopology_finiteDimSubsets_iff {S : Set (StrongDual ℝ X)}
    {f : StrongDual ℝ X} :
    f ∈ @closure _ (compatTopology (finiteDimSubsets X)) S ↔
      StrongDual.toWeakDual f ∈ closure (StrongDual.toWeakDual '' S) := by
  rw [compatTopology_finiteDimSubsets_eq_induced_toWeakDual,
    @mem_closure_iff_nhds _ (TopologicalSpace.induced StrongDual.toWeakDual inferInstance),
    mem_closure_iff_nhds]
  simp only [nhds_induced, Filter.mem_comap]
  refine ⟨fun hf W hW ↦ ?_, fun hf U ⟨W, hW, hWU⟩ ↦ ?_⟩
  · obtain ⟨g, hgW, hgS⟩ := hf (StrongDual.toWeakDual ⁻¹' W) ⟨W, hW, Subset.rfl⟩
    exact ⟨StrongDual.toWeakDual g, hgW, ⟨g, hgS, rfl⟩⟩
  · obtain ⟨_, ⟨hφW, ⟨g, hgS, rfl⟩⟩⟩ := hf W hW
    exact ⟨g, hWU hφW, hgS⟩

/-- On any norm-bounded subset $S \subseteq X^*$, the $\tau_{\mathcal{K}}$-closure coincides with
the $\tau_{\mathcal{F}}$-closure. -/
theorem mem_closure_compatTopology_compactSubsets_iff_finiteDimSubsets_of_isBounded
    {S : Set (StrongDual ℝ X)} (hS : Bornology.IsBounded S) {f : StrongDual ℝ X} :
    f ∈ @closure _ (compatTopology (compactSubsets X)) S ↔
      f ∈ @closure _ (compatTopology (finiteDimSubsets X)) S := by
  refine ⟨fun hf ↦ closure_compatTopology_subset_of_subset finiteDimSubsets_subset_compactSubsets
    hf, fun hf ↦ ?_⟩
  let _ : TopologicalSpace (StrongDual ℝ X) := compatTopology (compactSubsets X)
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨s, ε, hε, hsU⟩ := ((withSeminorms_compatTopology (compactSubsets X)).mem_nhds_iff f U).mp
    hU
  let C : Set X := ⋃ i ∈ s, i.1
  have hC_mem : C ∈ compactSubsets X := by
    classical
    choose K hK_cpt hK_sub using fun i : s ↦ mem_compactSubsets_iff.mp i.1.2.1
    refine ⟨⋃ i : s, K i, isCompact_iUnion hK_cpt, fun x hx ↦ ?_⟩
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hK_sub ⟨i, hi⟩ hxi⟩
  obtain ⟨K₀, hK₀_cpt, hCK₀⟩ := hC_mem
  have hCbdd : Bornology.IsBounded C := hK₀_cpt.isBounded.subset hCK₀
  obtain ⟨M₀, hM₀pos, hSM₀⟩ :=
    (hS.union (Bornology.isBounded_singleton (x := f))).exists_pos_norm_le
  let δ : ℝ := ε / (8 * M₀)
  obtain ⟨F, hF_fin, hFC, hnet⟩ :=
    exists_finite_subset_forall_norm_sub_lt (hK₀_cpt.totallyBounded.subset hCK₀)
      (by positivity : 0 < δ)
  obtain ⟨g, hgS, hgF⟩ := (mem_closure_compatTopology_iff isCompatibleClass_finiteDimSubsets).mp
    hf F (isCompatibleClass_finiteDimSubsets.finite_mem hF_fin) (ε / 2) (half_pos hε)
  have hfg_norm : ‖f - g‖ ≤ 2 * M₀ := by
    linarith [norm_sub_le f g, hSM₀ f (Or.inr rfl), hSM₀ g (Or.inl hgS)]
  have hMδ : (2 * M₀) * δ ≤ ε / 4 := by
    have heq : (2 * M₀) * δ = ε / 4 := by dsimp [δ]; field_simp [hM₀pos.ne']; ring
    exact heq.le
  have hgC : g ∈ dualSetBall C f ε :=
    mem_dualSetBall_of_finite_net hCbdd hFC (by positivity) hε hnet hfg_norm hMδ hgF
  refine ⟨g, hsU ?_, hgS⟩
  rw [Seminorm.ball_finset_sup_eq_iInter _ _ _ hε]
  refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
  rw [compatSeminormFamily_apply, ball_dualBoundedSeminorm]
  exact dualSetBall_anti_set hCbdd (Set.subset_biUnion_of_mem hi) hgC

/-- On any norm-bounded subset $S \subseteq X^*$, the $\tau_{\mathcal{K}}$-closure coincides with
the weak$^*$ closure. -/
theorem mem_closure_compatTopology_compactSubsets_iff_weakStar_of_isBounded
    {S : Set (StrongDual ℝ X)} (hS : Bornology.IsBounded S) {f : StrongDual ℝ X} :
    f ∈ @closure _ (compatTopology (compactSubsets X)) S ↔
      StrongDual.toWeakDual f ∈ closure (StrongDual.toWeakDual '' S) :=
  (mem_closure_compatTopology_compactSubsets_iff_finiteDimSubsets_of_isBounded hS).trans
    mem_closure_compatTopology_finiteDimSubsets_iff

/-- Uniform finite-net approximation of unit-ball members of $\mathcal{K}$ by unit-ball members of
$\mathcal{F}$ on $B(X^*)$: for every $C \in \mathcal{K}$ with $C \subseteq B[0, 1]$ and every
$\varepsilon > 0$, some $F \in \mathcal{F}$ with $F \subseteq B[0, 1]$ satisfies
$B_F(f, \varepsilon / 2) \cap B(X^*) \subseteq B_C(f, \varepsilon)$ for all $f \in S(X^*)$. -/
theorem exists_finiteDimSubsets_subset_closedBall_dualSetBall_subset {C : Set X}
    (hC : C ∈ compactSubsets X) (hCB : C ⊆ Metric.closedBall (0 : X) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ F ∈ finiteDimSubsets X, F ⊆ Metric.closedBall (0 : X) 1 ∧
      ∀ ⦃f : StrongDual ℝ X⦄, f ∈ Metric.sphere (0 : StrongDual ℝ X) 1 →
      ∀ ⦃g : StrongDual ℝ X⦄, g ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 →
        g ∈ dualSetBall F f (ε / 2) → g ∈ dualSetBall C f ε := by
  obtain ⟨K, hK_cpt, hCK⟩ := hC
  obtain ⟨F, hF_fin, hFC, hnet⟩ := exists_finite_subset_forall_norm_sub_lt
    (hK_cpt.totallyBounded.subset hCK) (by positivity : 0 < ε / 8)
  refine ⟨F, isCompatibleClass_finiteDimSubsets.finite_mem hF_fin, hFC.trans hCB,
    fun f hf g hg hgF ↦ ?_⟩
  have hfg : ‖f - g‖ ≤ 2 := by
    linarith [norm_sub_le f g, mem_sphere_zero_iff_norm.mp hf, mem_closedBall_zero_iff.mp hg]
  exact mem_dualSetBall_of_finite_net (hK_cpt.isBounded.subset hCK) hFC (by positivity) hε hnet
    hfg (by linarith) hgF

end WeakStarAndCompactCoincidence

/-! ### Extreme Points of $B(X^*)$ and Choquet's Slice Lemma -/

section MilmanHelper

private lemma isCompact_convexHull_union_aux {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {s t : Set F}
    (hs : Convex ℝ s) (ht : Convex ℝ t) (hsc : IsCompact s) (htc : IsCompact t) :
    IsCompact (convexHull ℝ (s ∪ t)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs₀
  · simpa [ht.convexHull_eq] using htc
  rcases t.eq_empty_or_nonempty with rfl | ht₀
  · simpa [hs.convexHull_eq] using hsc
  have heq : convexJoin ℝ s t =
      (fun p : ℝ × F × F ↦ p.2.1 + p.1 • (p.2.2 - p.2.1)) '' (Icc 0 1 ×ˢ s ×ˢ t) := by
    ext z
    simp only [mem_convexJoin, segment_eq_image', mem_image, Prod.exists, mem_prod]
    exact ⟨fun ⟨x, hx, y, hy, θ, hθ, h⟩ ↦ ⟨θ, x, y, ⟨hθ, hx, hy⟩, h⟩,
      fun ⟨θ, x, y, ⟨hθ, hx, hy⟩, h⟩ ↦ ⟨x, hx, y, hy, θ, hθ, h⟩⟩
  rw [hs.convexHull_union ht hs₀ ht₀, heq]
  exact (isCompact_Icc.prod (hsc.prod htc)).image (by fun_prop)

private lemma isCompact_convexHull_iUnion_aux {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {ι : Type*} [Finite ι]
    {K : ι → Set F} (hconv : ∀ i, Convex ℝ (K i)) (hcomp : ∀ i, IsCompact (K i)) :
    IsCompact (convexHull ℝ (⋃ i, K i)) := by
  classical
  cases nonempty_fintype ι
  suffices ∀ s : Finset ι, IsCompact (convexHull ℝ (⋃ i ∈ s, K i)) by simpa using this Finset.univ
  intro s
  refine Finset.induction_on s (by simp) fun a s _ ih ↦ ?_
  rw [Finset.set_biUnion_insert, ← convexHull_convexHull_union_right]
  exact isCompact_convexHull_union_aux (hconv a) (convex_convexHull ℝ _) (hcomp a) ih

private lemma extremePoints_closure_convexHull_subset_aux {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    [T2Space F] {A : Set F} (hA : IsCompact A) (hK : IsCompact (closure (convexHull ℝ A))) :
    (closure (convexHull ℝ A)).extremePoints ℝ ⊆ A := by
  rcases A.eq_empty_or_nonempty with rfl | _; · simp
  intro x₀ hx₀
  rw [← hA.isClosed.closure_eq, mem_closure_iff_nhds]
  intro U hU
  have hpre : (fun v : F ↦ x₀ - v) ⁻¹' U ∈ 𝓝 (0 : F) :=
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨W, ⟨hW_nhds, hW_closed⟩, hW_sub⟩ := (closed_nhds_basis (0 : F)).mem_iff.mp hpre
  obtain ⟨V₀, ⟨hV₀_nhds, hV₀_conv⟩, hV₀_sub⟩ :=
    (LocallyConvexSpace.convex_basis_zero ℝ F).mem_iff.mp hW_nhds
  let V : Set F := closure V₀
  have hV_sub : V ⊆ (fun v : F ↦ x₀ - v) ⁻¹' U := (closure_minimal hV₀_sub hW_closed).trans hW_sub
  have h0_int : (0 : F) ∈ interior V₀ := mem_interior_iff_mem_nhds.mpr hV₀_nhds
  obtain ⟨s, hs_cov⟩ := hA.elim_finite_subcover (fun a : A ↦ (a.1 + ·) '' interior V₀)
    (fun a ↦ (isOpenMap_add_left a.1) _ isOpen_interior)
    (fun a ha ↦ mem_iUnion.mpr ⟨⟨a, ha⟩, 0, h0_int, by simp⟩)
  let K : s → Set F := fun i ↦ closure (convexHull ℝ (A ∩ ((i.1.1 + ·) '' V)))
  have hK_sub_cl : ∀ i : s, K i ⊆ closure (convexHull ℝ A) :=
    fun _ ↦ closure_mono (convexHull_mono inter_subset_left)
  have hK_comp : ∀ i : s, IsCompact (K i) :=
    fun i ↦ hK.of_isClosed_subset isClosed_closure (hK_sub_cl i)
  have hK_sub_trans : ∀ i : s, K i ⊆ (i.1.1 + ·) '' V := fun i ↦ by
    have htr_conv : Convex ℝ ((i.1.1 + ·) '' V) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
      refine ⟨a • x + b • y, hV₀_conv.closure hx hy ha hb hab, ?_⟩
      dsimp only
      linear_combination (norm := module) -hab • i.1.1
    exact closure_minimal (convexHull_min inter_subset_right htr_conv)
      ((Homeomorph.addLeft i.1.1).isClosedMap _ isClosed_closure)
  have h_hull_eq : convexHull ℝ (⋃ i : s, K i) = closure (convexHull ℝ A) := by
    refine Subset.antisymm
      (convexHull_min (iUnion_subset hK_sub_cl) (convex_convexHull ℝ A).closure) ?_
    have hC_comp := isCompact_convexHull_iUnion_aux (fun _ ↦ (convex_convexHull ℝ _).closure)
      hK_comp
    refine closure_minimal (convexHull_min (fun a ha ↦ ?_) (convex_convexHull ℝ _))
      hC_comp.isClosed
    obtain ⟨i, hi_s, v, hv, rfl⟩ := mem_iUnion₂.mp (hs_cov ha)
    exact subset_convexHull ℝ _ (mem_iUnion.mpr ⟨⟨i, hi_s⟩, subset_closure
      (subset_convexHull ℝ _ ⟨ha, v, subset_closure (interior_subset hv), rfl⟩)⟩)
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (extremePoints_convexHull_subset (h_hull_eq ▸ hx₀))
  obtain ⟨v, hvV, hv_eq⟩ := hK_sub_trans i hxi
  exact ⟨i.1.1, (show x₀ - v = i.1.1 by rw [← hv_eq, add_sub_cancel_right]) ▸ hV_sub hvV, i.1.2⟩

end MilmanHelper

section ExtremePointsAndChoquetSlice

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a nontrivial real normed space $X$, every extreme point of the dual closed unit ball
$B(X^*)$ lies on the dual unit sphere $S(X^*)$. -/
theorem extremePoints_closedBall_subset_sphere [Nontrivial X] :
    (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ ⊆ Metric.sphere 0 1 := by
  intro e he
  rw [mem_sphere_zero_iff_norm]
  by_contra hne
  have hlt : ‖e‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp he.1) hne
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨u, hu_norm, -⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
  let r : ℝ := 1 - ‖e‖
  have hr : 0 < r := sub_pos.mpr hlt
  have hru_norm : ‖r • u‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu_norm, mul_one]
  have hf₁ : e + r • u ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 :=
    mem_closedBall_zero_iff.mpr (by linarith [norm_add_le e (r • u)])
  have hf₂ : e - r • u ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 :=
    mem_closedBall_zero_iff.mpr (by linarith [norm_sub_le e (r • u)])
  have hseg : e ∈ openSegment ℝ (e + r • u) (e - r • u) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have hu0 : u = 0 := (smul_eq_zero.mp (add_eq_left.mp (he.2 hf₁ hf₂ hseg))).resolve_left hr.ne'
  simp [hu0] at hu_norm

/-- Every weak$^*$ slice of the dual closed unit ball $B(X^*)$ contains an extreme point of
$B(X^*)$. -/
theorem exists_mem_extremePoints_of_isWeakStarSlice {S : Set (StrongDual ℝ X)}
    (hS : IsWeakStarSlice S) :
    ∃ e ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ, e ∈ S := by
  rw [isWeakStarSlice_iff] at hS
  rcases hS with ⟨x₀, hx₀, δ, hδ, rfl⟩
  let B : Set (StrongDual ℝ X) := Metric.closedBall 0 1
  let Bw : Set (WeakDual ℝ X) := WeakDual.toStrongDual ⁻¹' B
  have hBw_eq : StrongDual.toWeakDual '' B = Bw :=
    StrongDual.toWeakDual.toEquiv.image_eq_preimage_symm B
  have hBw_cpt : IsCompact Bw := WeakDual.isCompact_closedBall 0 1
  let l : StrongDual ℝ (WeakDual ℝ X) := WeakBilin.eval (topDualPairing ℝ X) x₀
  let Fw : Set (WeakDual ℝ X) := l.toExposed Bw
  have hExp : IsExposed ℝ Bw Fw := ContinuousLinearMap.toExposed.isExposed
  obtain ⟨f₀, hf₀⟩ := unitDualSet_nonempty hx₀
  rw [mem_unitDualSet_iff] at hf₀
  have hnx₀ : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀
  have hBw_le_one : ∀ ψ ∈ Bw, l ψ ≤ 1 := fun ψ hψ ↦ by
    have hg : ‖WeakDual.toStrongDual ψ‖ ≤ 1 := mem_closedBall_zero_iff.mp hψ
    have h1 := (WeakDual.toStrongDual ψ).le_opNorm x₀
    rw [hnx₀, mul_one, Real.norm_eq_abs] at h1
    exact (le_abs_self (WeakDual.toStrongDual ψ x₀)).trans (h1.trans hg)
  have hf₀_B : f₀ ∈ B := Metric.sphere_subset_closedBall hf₀.1
  have hφ₀_Bw : StrongDual.toWeakDual f₀ ∈ Bw := hf₀_B
  have hφ₀_Fw : StrongDual.toWeakDual f₀ ∈ Fw :=
    ⟨hφ₀_Bw, fun ψ hψ ↦ (hBw_le_one ψ hψ).trans_eq hf₀.2.symm⟩
  obtain ⟨ew, hew_Fw⟩ := (hExp.isCompact hBw_cpt).extremePoints_nonempty ⟨_, hφ₀_Fw⟩
  have hew_Bw : ew ∈ Bw.extremePoints ℝ :=
    hExp.isExtreme.extremePoints_subset_extremePoints hew_Fw
  rw [← hBw_eq, ← image_extremePoints StrongDual.toWeakDual B] at hew_Bw
  rcases hew_Bw with ⟨e, he_ext, rfl⟩
  have he_eval : e x₀ = 1 := le_antisymm (hBw_le_one _ (extremePoints_subset he_ext))
    (hf₀.2 ▸ (extremePoints_subset hew_Fw).2 (StrongDual.toWeakDual f₀) hφ₀_Bw)
  exact ⟨e, he_ext, mem_weakStarSlice_iff.mpr ⟨extremePoints_subset he_ext, by linarith [hδ.1]⟩⟩

/-- **Choquet's slice lemma** on $B(X^*)$: in a nontrivial real normed space $X$, every weak$^*$
open neighborhood $U$ of an extreme point $e$ of $B(X^*)$ contains a weak$^*$ slice of $B(X^*)$
containing $e$. -/
theorem exists_weakStarSlice_subset_of_mem_extremePoints [Nontrivial X]
    {e : StrongDual ℝ X} (he : e ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ)
    {U : Set (WeakDual ℝ X)} (hU_open : IsOpen U) (heU : StrongDual.toWeakDual e ∈ U) :
    ∃ S, IsWeakStarSlice S ∧ e ∈ S ∧ StrongDual.toWeakDual '' S ⊆ U := by
  have he_norm : ‖e‖ = 1 := mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere he)
  let ew : WeakDual ℝ X := StrongDual.toWeakDual e
  have hew_ne : ew ≠ 0 := fun h0 ↦ by
    have he0 : e = 0 := StrongDual.toWeakDual.injective (h0.trans (map_zero _).symm)
    simp [he0] at he_norm
  let U' : Set (WeakDual ℝ X) := U \ {0}
  have hU'_open : IsOpen U' := hU_open.sdiff isClosed_singleton
  let B : Set (StrongDual ℝ X) := Metric.closedBall 0 1
  let Bw : Set (WeakDual ℝ X) := WeakDual.toStrongDual ⁻¹' B
  have hBw_cpt : IsCompact Bw := WeakDual.isCompact_closedBall 0 1
  have hBw_conv : Convex ℝ Bw :=
    (convex_closedBall (0 : StrongDual ℝ X) 1).linear_preimage WeakDual.toStrongDual.toLinearMap
  have hBw_eq : StrongDual.toWeakDual '' B = Bw :=
    StrongDual.toWeakDual.toEquiv.image_eq_preimage_symm B
  have hew_ext : ew ∈ Bw.extremePoints ℝ := by
    rw [← hBw_eq, ← image_extremePoints StrongDual.toWeakDual B]
    exact mem_image_of_mem _ he
  let S₀ : Set (WeakDual ℝ X) := Bw \ U'
  have h0_S₀ : (0 : WeakDual ℝ X) ∈ S₀ := ⟨by simp [Bw, B], fun h ↦ h.2 rfl⟩
  have hew_not_S₀ : ew ∉ S₀ := fun h ↦ h.2 ⟨heU, hew_ne⟩
  let M : Set (WeakDual ℝ X) := closure (convexHull ℝ S₀)
  have hM_sub_Bw : M ⊆ Bw :=
    closure_minimal (convexHull_min Set.sdiff_subset hBw_conv) hBw_cpt.isClosed
  have hew_not_M : ew ∉ M := fun hm ↦
    hew_not_S₀ (extremePoints_closure_convexHull_subset_aux (hBw_cpt.diff hU'_open)
      (hBw_cpt.of_isClosed_subset isClosed_closure hM_sub_Bw)
      (inter_extremePoints_subset_extremePoints_of_subset hM_sub_Bw ⟨hm, hew_ext⟩))
  obtain ⟨L, u, hLM, huL⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ S₀).closure isClosed_closure hew_not_M
  obtain ⟨x₁, hx₁⟩ := WeakDual.exists_forall_apply_eq_apply L
  have hu_pos : 0 < u := by
    simpa using hLM 0 (subset_closure (subset_convexHull ℝ S₀ h0_S₀))
  have hu_lt_ex₁ : u < e x₁ := by simpa [hx₁ ew, ew] using huL
  have hex₁_le_norm : e x₁ ≤ ‖x₁‖ := by
    have h1 := e.le_opNorm x₁
    rw [he_norm, one_mul, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  have hu_lt_nx₁ : u < ‖x₁‖ := hu_lt_ex₁.trans_le hex₁_le_norm
  have hnx₁_pos : 0 < ‖x₁‖ := hu_pos.trans hu_lt_nx₁
  let x₀ : X := ‖x₁‖⁻¹ • x₁
  let δ : ℝ := 1 - u / ‖x₁‖
  have hx₀_sph : x₀ ∈ Metric.sphere (0 : X) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx₁_pos),
      inv_mul_cancel₀ hnx₁_pos.ne']
  have hδ_Ioo : δ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [(div_lt_one hnx₁_pos).mpr hu_lt_nx₁], by linarith [div_pos hu_pos hnx₁_pos]⟩
  refine ⟨weakStarSlice x₀ δ, isWeakStarSlice_iff.mpr ⟨x₀, hx₀_sph, δ, hδ_Ioo, rfl⟩, ?_, ?_⟩
  · refine mem_weakStarSlice_iff.mpr ⟨extremePoints_subset he, ?_⟩
    rw [sub_sub_cancel 1 _, show e x₀ = e x₁ / ‖x₁‖ by simp [x₀, div_eq_inv_mul]]
    exact div_lt_div_of_pos_right hu_lt_ex₁ hnx₁_pos
  · rintro _ ⟨g, hg, rfl⟩
    rw [mem_weakStarSlice_iff] at hg
    have hgx₁ : u < g x₁ := (div_lt_div_iff_of_pos_right hnx₁_pos).mp <|
      (sub_sub_cancel 1 (u / ‖x₁‖)).symm.trans_lt
        (hg.2.trans_eq (by simp [x₀, div_eq_inv_mul]))
    have hg_not_S₀ : StrongDual.toWeakDual g ∉ S₀ := fun hgS₀ ↦ by
      have hlt : g x₁ < u := by
        simpa [hx₁ (StrongDual.toWeakDual g)] using
          hLM _ (subset_closure (subset_convexHull ℝ S₀ hgS₀))
      linarith
    have hg_U' : StrongDual.toWeakDual g ∈ U' := by
      by_contra hnot; exact hg_not_S₀ ⟨hg.1, hnot⟩
    exact hg_U'.1

/-- Every extreme point of the dual closed unit ball $B(X^*)$ in a nontrivial real normed space $X$
is an $\mathcal{F}$-denting point of $B(X^*)$. -/
theorem isCDentingPoint_finiteDimSubsets_of_mem_extremePoints [Nontrivial X]
    {e : StrongDual ℝ X} (he : e ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) :
    IsCDentingPoint (finiteDimSubsets X) e := by
  rw [isCDentingPoint_iff]
  refine ⟨extremePoints_closedBall_subset_sphere he, fun A hA ε hε ↦ ?_⟩
  have hOpen_F : @IsOpen _ (compatTopology (finiteDimSubsets X)) (dualSetBall A e (ε / 3)) :=
    isOpen_dualSetBall_compatTopology isCompatibleClass_finiteDimSubsets hA e
  rw [compatTopology_finiteDimSubsets_eq_induced_toWeakDual, isOpen_induced_iff] at hOpen_F
  obtain ⟨U, hU_open, hU_pre⟩ := hOpen_F
  have heU : StrongDual.toWeakDual e ∈ U := by
    have heB : e ∈ dualSetBall A e (ε / 3) := self_mem_dualSetBall (by positivity)
    rwa [← hU_pre, mem_preimage] at heB
  obtain ⟨S, hS, heS, hSU⟩ := exists_weakStarSlice_subset_of_mem_extremePoints he hU_open heU
  have hSB : S ⊆ dualSetBall A e (ε / 3) := hU_pre ▸ Set.image_subset_iff.mp hSU
  refine ⟨S, hS, heS, lt_of_le_of_lt ((dualSetDiam_le_iff hA.1 hS.isBounded).mpr
    ⟨by positivity, fun f hf g hg ↦ ?_⟩) (by linarith : 2 * ε / 3 < ε)⟩
  have hfB : dualSetSeminorm A (e - f) < ε / 3 := mem_dualSetBall_iff.mp (hSB hf)
  have hgB : dualSetSeminorm A (e - g) < ε / 3 := mem_dualSetBall_iff.mp (hSB hg)
  rw [(sub_add_sub_cancel f e g).symm]
  have htri := dualSetSeminorm_add_le hA.1 (f - e) (e - g)
  rw [dualSetSeminorm_sub_comm A f e] at htri
  linarith

/-- Every extreme point of the dual closed unit ball $B(X^*)$ in a nontrivial real normed space $X$
is a $\mathcal{K}$-denting point of $B(X^*)$. -/
theorem isCDentingPoint_compactSubsets_of_mem_extremePoints [Nontrivial X]
    {e : StrongDual ℝ X} (he : e ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) :
    IsCDentingPoint (compactSubsets X) e := by
  have heF := isCDentingPoint_finiteDimSubsets_of_mem_extremePoints he
  rw [isCDentingPoint_iff] at heF ⊢
  refine ⟨heF.1, fun A ⟨K, hK_cpt, hAK⟩ ε hε ↦ ?_⟩
  have hAbdd : Bornology.IsBounded A := hK_cpt.isBounded.subset hAK
  obtain ⟨F, hF_fin, hFA, hnet⟩ := exists_finite_subset_forall_norm_sub_lt
    (hK_cpt.totallyBounded.subset hAK) (by positivity : 0 < ε / 16)
  obtain ⟨S, hS, heS, hdiamF⟩ :=
    heF.2 F (isCompatibleClass_finiteDimSubsets.finite_mem hF_fin) (ε / 4) (by positivity)
  refine ⟨S, hS, heS, lt_of_le_of_lt ((dualSetDiam_le_iff hAbdd hS.isBounded).mpr
    ⟨by positivity, fun f hf g hg ↦ ?_⟩) (half_lt_self hε)⟩
  have hfg_norm : ‖f - g‖ ≤ 2 := by
    linarith [norm_sub_le f g, mem_closedBall_zero_iff.mp (hS.subset_closedBall hf),
      mem_closedBall_zero_iff.mp (hS.subset_closedBall hg)]
  have hgF : g ∈ dualSetBall F f (ε / 2 / 2) := mem_dualSetBall_iff.mpr <| by
    linarith [dualSetSeminorm_sub_le_dualSetDiam (hAbdd.subset hFA) hS.isBounded hf hg]
  exact (mem_dualSetBall_iff.mp (mem_dualSetBall_of_finite_net hAbdd hFA (by positivity)
    (half_pos hε) hnet hfg_norm (by linarith) hgF)).le

end ExtremePointsAndChoquetSlice

end Papers.arxiv_2301_01974
