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

public import Papers.arxiv_2301_09092.LargeScaleResemblance
public import Papers.arxiv_2301_09092.SmirnovHigson

import Mathlib.Analysis.Real.Cardinality

/-!
# Topological Large Scale Resemblances, Higson Comparisons, and Discrete $\mathbb{R}$ Examples

This module formalizes topological large scale resemblances, Higson compactification inclusions,
metric Higson characterizations, and discrete $\mathbb{R}$ counterexamples from the first half of
Section 4 of Shahab Kalantari, *"A concept for resemblance in large scale geometry"*
(`arXiv:2301.09092v1`), under standard Lean axioms.

## Main declarations

- `topologicalLSR`, `isLSRConnected_topologicalLSR_of_t1Space`, `isLSRBounded_topologicalLSR_iff`,
  `topologicalLSR_comp_homeomorph`, `mem_topologicalLSR_onePoint_discrete_iff`,
  `isLSRBounded_topologicalLSR_onePoint_discrete_iff`: the topological LS.R structure
  $\mathfrak{C}_Y$ associated with $\iota : X \to Y$, connectedness and boundedness on $T_1$
  targets, homeomorphism invariance, and the finite-or-infinite characterization for the one-point
  compactification of a discrete space.
- `higsonCorona_closure_eq_of_asrOfCoarse_rel`, `tildeCoarseLSR_le_topologicalLSR_higsonUnit`,
  `coarseLSR_le_topologicalLSR_higsonUnit`: invariance of Higson corona traces under coarse
  asymptotic resemblance and $\mathfrak{C}_{\mathcal{E}}, \tilde{\mathfrak{C}}_{\mathcal{E}}
  \subseteq \mathfrak{C}_{hX}$ on proper topological coarse spaces.
- `metricHigsonUnit`, `metricHigsonLSR`, `mem_metricHigsonLSR_iff_mem_asrLSR_of_empty_notMem`,
  `mem_metricHigsonLSR_iff`, `OpenUnitInterval`, `not_metricHigsonLSR_eq_asrLSR_openUnitInterval`,
  `pair_singleton_empty_mem_metricHigsonLSR_and_notMem_asrLSR_real`: exact comparison between
  $\mathfrak{C}_{hX}$ and $\mathfrak{C}_{\lambda_d}$ on proper metric spaces, together with
  counterexamples when properness or nonemptiness of family members is omitted.
- `DiscreteReal`, `topologicalLSR_onePoint_discreteReal_ne_coarseLSR`,
  `topologicalLSR_onePoint_discreteReal_ne_tildeCoarseLSR`, `asymLocallyFiniteNotInvClosed`,
  `locallyFiniteCoarseSpace`, `isProperCoarseSpace_locallyFiniteCoarseSpace`,
  `areAsymptoticallyDisjoint_locallyFiniteCoarseSpace_iff`,
  `isAsymptoticallyNormal_locallyFiniteCoarseSpace`, `higsonLocallyFiniteHomeomorphOnePoint`,
  `topologicalLSR_higsonUnit_locallyFiniteCoarseSpace_eq_onePoint`,
  `coarseLSR_locallyFiniteCoarseSpace_lt_topologicalLSR_higsonUnit`,
  `tildeCoarseLSR_locallyFiniteCoarseSpace_lt_topologicalLSR_higsonUnit`: uncountability
  obstruction on discrete $\mathbb{R}$, the symmetric locally finite coarse structure, its
  Higson-to-`OnePoint` homeomorphism, and $\mathfrak{C}_{\mathcal{E}} <
  \tilde{\mathfrak{C}}_{\mathcal{E}} < \mathfrak{C}_{hX}$.

## Source correspondence

- `main.tex`, `\label{s3}` (§4, lines 263–287):
  - Topological LS.R example (263–267): `topologicalLSR`,
    `isLSRConnected_topologicalLSR_of_t1Space`, `isLSRBounded_topologicalLSR_iff`,
    `topologicalLSR_comp_homeomorph`.
  - `\label{subset}` (268–273): `higsonCorona_closure_eq_of_asrOfCoarse_rel`,
    `tildeCoarseLSR_le_topologicalLSR_higsonUnit`, `coarseLSR_le_topologicalLSR_higsonUnit`.
  - Metric Higson proposition (274–279): `metricHigsonUnit`, `metricHigsonLSR`,
    `mem_metricHigsonLSR_iff_mem_asrLSR_of_empty_notMem`, `mem_metricHigsonLSR_iff`,
    `not_metricHigsonLSR_eq_asrLSR_openUnitInterval`,
    `pair_singleton_empty_mem_metricHigsonLSR_and_notMem_asrLSR_real`.
  - `\label{count1}` (280–282): `mem_topologicalLSR_onePoint_discrete_iff`,
    `isLSRBounded_topologicalLSR_onePoint_discrete_iff`, `DiscreteReal`,
    `topologicalLSR_onePoint_discreteReal_ne_coarseLSR`,
    `topologicalLSR_onePoint_discreteReal_ne_tildeCoarseLSR`.
  - Locally finite discrete $\mathbb{R}$ example (283–287): `asymLocallyFiniteNotInvClosed`,
    `locallyFiniteCoarseSpace`, `isConnected_locallyFiniteCoarseSpace`,
    `isSmall_locallyFiniteCoarseSpace_iff_finite`, `isBounded_locallyFiniteCoarseSpace_iff_finite`,
    `isProperCoarseSpace_locallyFiniteCoarseSpace`,
    `areAsymptoticallyDisjoint_locallyFiniteCoarseSpace_iff`,
    `isAsymptoticallyNormal_locallyFiniteCoarseSpace`, `higsonLocallyFiniteHomeomorphOnePoint`,
    `topologicalLSR_higsonUnit_locallyFiniteCoarseSpace_eq_onePoint`,
    `coarseLSR_locallyFiniteCoarseSpace_lt_topologicalLSR_higsonUnit`,
    `tildeCoarseLSR_locallyFiniteCoarseSpace_lt_topologicalLSR_higsonUnit`.
-/

@[expose] public section

namespace Papers.arxiv_2301_09092

open Set Filter Function Topology BoundedContinuousFunction
open scoped SetRel Topology BoundedContinuousFunction ENNReal

universe u v w

/-! ### 1. Topological LS.R $\mathfrak{C}_Y$ and the discrete one-point compactification -/

section TopologicalLSR

/-- The **topological large scale resemblance** $\mathfrak{C}_Y$ on $X$ associated with a map
$\iota : X \to Y$ into a topological space $Y$: a family $\mathcal{A} \subseteq \mathcal{P}(X)$
belongs to `topologicalLSR ι` iff $\overline{\iota(A)} \cap (Y \setminus \iota(X)) =
\overline{\iota(B)} \cap (Y \setminus \iota(X))$ for all $A, B \in \mathcal{A}$. -/
def topologicalLSR {X : Type u} {Y : Type v} [TopologicalSpace Y] (ι : X → Y) :
    LargeScaleResemblance X where
  carrier := {𝒜 : Set (Set X) | ∀ A ∈ 𝒜, ∀ B ∈ 𝒜,
    closure (ι '' A) ∩ TopologicalSpace.compactificationRemainder ι =
      closure (ι '' B) ∩ TopologicalSpace.compactificationRemainder ι}
  isLargeScaleResemblance := by
    refine
      { singleton_mem := fun _ _ h₁ _ h₂ ↦ by rw [mem_singleton_iff.mp h₁, mem_singleton_iff.mp h₂]
        subset_mem := fun _ _ h𝒜 hsub A hA B hB ↦ h𝒜 A (hsub hA) B (hsub hB)
        union_mem_of_inter_nonempty := fun _ _ h𝒜 hℬ ⟨C, hC𝒜, hCℬ⟩ S hS T hT ↦ by
          rcases hS with hS | hS <;> rcases hT with hT | hT
          · exact h𝒜 S hS T hT
          · exact (h𝒜 S hS C hC𝒜).trans (hℬ C hCℬ T hT)
          · exact (hℬ S hS C hCℬ).trans (h𝒜 C hC𝒜 T hT)
          · exact hℬ S hS T hT
        familyJoin_mem := fun _ _ h𝒜 hℬ ↦ by
          rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
          simp only [image_union, closure_union, union_inter_distrib_right]
          rw [h𝒜 A₁ hA₁ A₂ hA₂, hℬ B₁ hB₁ B₂ hB₂] }
theorem topologicalLSR_def {X : Type u} {Y : Type v} [TopologicalSpace Y] (ι : X → Y) :
    (topologicalLSR ι : Set (Set (Set X))) = {𝒜 : Set (Set X) | ∀ A ∈ 𝒜, ∀ B ∈ 𝒜,
      closure (ι '' A) ∩ TopologicalSpace.compactificationRemainder ι =
        closure (ι '' B) ∩ TopologicalSpace.compactificationRemainder ι} := rfl
@[simp, grind =] theorem mem_topologicalLSR_iff {X : Type u} {Y : Type v} [TopologicalSpace Y]
    {ι : X → Y} {𝒜 : Set (Set X)} :
    𝒜 ∈ topologicalLSR ι ↔ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜,
      closure (ι '' A) ∩ TopologicalSpace.compactificationRemainder ι =
        closure (ι '' B) ∩ TopologicalSpace.compactificationRemainder ι := Iff.rfl

private lemma closure_singleton_inter_remainder_eq_empty {X : Type u} {Y : Type v}
    [TopologicalSpace Y] [T1Space Y] (ι : X → Y) (x : X) :
    closure (ι '' ({x} : Set X)) ∩ TopologicalSpace.compactificationRemainder ι = ∅ := by
  rw [image_singleton, closure_singleton, singleton_inter_eq_empty]
  exact TopologicalSpace.apply_notMem_compactificationRemainder ι x

private lemma closure_pair_singleton_eq_empty {X : Type u} {Y : Type v} [TopologicalSpace Y]
    [T1Space Y] {ι : X → Y} {x y : X} {S : Set X} (hS : S ∈ ({{x}, {y}} : Set (Set X))) :
    closure (ι '' S) ∩ TopologicalSpace.compactificationRemainder ι = ∅ := by
  rcases mem_insert_iff.mp hS with rfl | hSy
  · exact closure_singleton_inter_remainder_eq_empty ι x
  · rw [mem_singleton_iff.mp hSy]; exact closure_singleton_inter_remainder_eq_empty ι y

/-- Whenever the target space $Y$ is $T_1$, `topologicalLSR ι` is a connected LS.R space. -/
theorem isLSRConnected_topologicalLSR_of_t1Space {X : Type u} {Y : Type v} [TopologicalSpace Y]
    [T1Space Y] (ι : X → Y) : IsLSRConnected (topologicalLSR ι) :=
  isLSRConnected_iff.mpr fun _ _ ↦ mem_topologicalLSR_iff.mpr fun _ hA _ hB ↦ by
    rw [closure_pair_singleton_eq_empty hA, closure_pair_singleton_eq_empty hB]

/-- On a nonempty domain $X$ with $T_1$ target $Y$, a subset $B \subseteq X$ is bounded in
`topologicalLSR ι` if and only if $\overline{\iota(B)} \cap (Y \setminus \iota(X)) = \emptyset$. -/
theorem isLSRBounded_topologicalLSR_iff {X : Type u} {Y : Type v} [TopologicalSpace Y] [T1Space Y]
    [Nonempty X] {ι : X → Y} {B : Set X} :
    IsLSRBounded (topologicalLSR ι) B ↔
      closure (ι '' B) ∩ TopologicalSpace.compactificationRemainder ι = ∅ := by
  rw [isLSRBounded_iff]
  refine ⟨?_, fun hB ↦ ?_⟩
  · rintro (rfl | ⟨x, hx⟩)
    · rw [image_empty, closure_empty, empty_inter]
    · rw [mem_topologicalLSR_iff.mp hx B (Or.inl rfl) {x} (Or.inr rfl)]
      exact closure_singleton_inter_remainder_eq_empty ι x
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    have hmem : ∀ {S : Set X}, S ∈ ({B, {x₀}} : Set (Set X)) →
        closure (ι '' S) ∩ TopologicalSpace.compactificationRemainder ι = ∅ := fun hS ↦ by
      rcases mem_insert_iff.mp hS with rfl | hSx
      · exact hB
      · rw [mem_singleton_iff.mp hSx]; exact closure_singleton_inter_remainder_eq_empty ι x₀
    exact Or.inr ⟨x₀, mem_topologicalLSR_iff.mpr fun _ hS _ hT ↦ by rw [hmem hS, hmem hT]⟩

/-- Homeomorphism transport of `topologicalLSR`: if $e : Y_1 \simeq_t Y_2$ satisfies
$e \circ \iota_1 = \iota_2$, then `topologicalLSR ι₁ = topologicalLSR ι₂`. -/
theorem topologicalLSR_comp_homeomorph {X : Type u} {Y₁ : Type v} {Y₂ : Type w}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] {ι₁ : X → Y₁} {ι₂ : X → Y₂}
    (e : Y₁ ≃ₜ Y₂) (he : e ∘ ι₁ = ι₂) : topologicalLSR ι₁ = topologicalLSR ι₂ := by
  subst he
  have hrem : TopologicalSpace.compactificationRemainder (e ∘ ι₁) =
      e '' TopologicalSpace.compactificationRemainder ι₁ := by
    rw [TopologicalSpace.compactificationRemainder_def,
      TopologicalSpace.compactificationRemainder_def, range_comp]
    ext y
    exact ⟨fun hy ↦ ⟨e.symm y, fun hmem ↦ hy (e.apply_symm_apply y ▸ mem_image_of_mem e hmem),
        e.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ⟨x', hx', hx'y⟩ ↦ hx (e.injective (hxy.trans hx'y.symm) ▸ hx')⟩
  have htrace : ∀ A : Set X,
      closure ((e ∘ ι₁) '' A) ∩ TopologicalSpace.compactificationRemainder (e ∘ ι₁) =
        e '' (closure (ι₁ '' A) ∩ TopologicalSpace.compactificationRemainder ι₁) := fun A ↦ by
    rw [image_comp, ← e.image_closure, hrem, ← image_inter e.injective]
  refine SetLike.ext fun 𝒜 ↦ ?_
  simp only [mem_topologicalLSR_iff, htrace, image_eq_image e.injective]

private lemma finite_of_isCompact_discrete {X : Type u} [TopologicalSpace X] [DiscreteTopology X]
    {K : Set X} (hK : IsCompact K) : K.Finite := by
  obtain ⟨t, hKt⟩ := hK.elim_finite_subcover (fun x : X ↦ ({x} : Set X))
    (fun _ ↦ isOpen_discrete _) (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_singleton x⟩)
  exact (t.finite_toSet.biUnion fun x _ ↦ finite_singleton x).subset hKt

private lemma closure_some_inter_remainder_onePoint_discrete {X : Type u} [TopologicalSpace X]
    [DiscreteTopology X] (A : Set X) :
    (A.Finite → closure (OnePoint.some '' A) ∩
      TopologicalSpace.compactificationRemainder (OnePoint.some : X → OnePoint X) = ∅) ∧
    (A.Infinite → closure (OnePoint.some '' A) ∩
      TopologicalSpace.compactificationRemainder (OnePoint.some : X → OnePoint X) =
        {OnePoint.infty}) := by
  have hrem : TopologicalSpace.compactificationRemainder (OnePoint.some : X → OnePoint X) =
      {OnePoint.infty} := OnePoint.compl_range_coe
  rw [hrem]
  refine ⟨fun hfin ↦ ?_, fun hinf ↦ ?_⟩
  · have hcl : IsClosed ((OnePoint.some '' A) : Set (OnePoint X)) :=
      OnePoint.isClosed_image_coe.mpr ⟨isClosed_discrete A, hfin.isCompact⟩
    rw [hcl.closure_eq, inter_singleton_eq_empty]; exact OnePoint.infty_notMem_image_coe
  · have hmem : (OnePoint.infty : OnePoint X) ∈ closure (OnePoint.some '' A) := by
      by_contra hnot
      have hK : IsCompact ((OnePoint.some : X → OnePoint X) ⁻¹' closure (OnePoint.some '' A)) :=
        ((OnePoint.isClosed_iff_of_notMem hnot).mp isClosed_closure).2
      exact hinf ((finite_of_isCompact_discrete hK).subset fun a ha ↦
        subset_closure (mem_image_of_mem OnePoint.some ha))
    exact Subset.antisymm inter_subset_right
      (singleton_subset_iff.mpr ⟨hmem, mem_singleton OnePoint.infty⟩)

/-- For any discrete topological space $X$, a family $\mathcal{A} \subseteq \mathcal{P}(X)$ belongs
to `topologicalLSR (OnePoint.some : X → OnePoint X)` if and only if all members of $\mathcal{A}$
are finite or all members of $\mathcal{A}$ are infinite. -/
theorem mem_topologicalLSR_onePoint_discrete_iff {X : Type u} [TopologicalSpace X]
    [DiscreteTopology X] {𝒜 : Set (Set X)} :
    𝒜 ∈ topologicalLSR (OnePoint.some : X → OnePoint X) ↔
      (∀ A ∈ 𝒜, A.Finite) ∨ ∀ A ∈ 𝒜, A.Infinite := by
  rw [mem_topologicalLSR_iff]
  have hpair : ∀ A B : Set X,
      (closure (OnePoint.some '' A) ∩
          TopologicalSpace.compactificationRemainder (OnePoint.some : X → OnePoint X) =
        closure (OnePoint.some '' B) ∩
          TopologicalSpace.compactificationRemainder (OnePoint.some : X → OnePoint X)) ↔
        (A.Finite ↔ B.Finite) := fun A B ↦ by
    by_cases hA : A.Finite <;> by_cases hB : B.Finite
    · rw [(closure_some_inter_remainder_onePoint_discrete A).1 hA,
        (closure_some_inter_remainder_onePoint_discrete B).1 hB]; simp [hA, hB]
    · rw [(closure_some_inter_remainder_onePoint_discrete A).1 hA,
        (closure_some_inter_remainder_onePoint_discrete B).2 hB]
      simp [hA, hB, eq_comm (a := (∅ : Set (OnePoint X)))]
    · rw [(closure_some_inter_remainder_onePoint_discrete A).2 hA,
        (closure_some_inter_remainder_onePoint_discrete B).1 hB]; simp [hA, hB]
    · rw [(closure_some_inter_remainder_onePoint_discrete A).2 hA,
        (closure_some_inter_remainder_onePoint_discrete B).2 hB]; simp [hA, hB]
  simp_rw [hpair]
  refine ⟨fun hall ↦ ?_, fun h A hA B hB ↦ h.elim (fun hf ↦ iff_of_true (hf A hA) (hf B hB))
    fun hi ↦ iff_of_false (hi A hA) (hi B hB)⟩
  by_cases hfin : ∀ A ∈ 𝒜, A.Finite
  · exact Or.inl hfin
  · push Not at hfin; rcases hfin with ⟨A₀, hA₀, hinf₀⟩
    exact Or.inr fun B hB hBfin ↦ hinf₀ ((hall A₀ hA₀ B hB).mpr hBfin)

/-- On a nonempty discrete topological space $X$, a subset $B \subseteq X$ is bounded in
`topologicalLSR (OnePoint.some : X → OnePoint X)` if and only if $B$ is finite. -/
theorem isLSRBounded_topologicalLSR_onePoint_discrete_iff {X : Type u} [Nonempty X]
    [TopologicalSpace X] [DiscreteTopology X] {B : Set X} :
    IsLSRBounded (topologicalLSR (OnePoint.some : X → OnePoint X)) B ↔ B.Finite := by
  rw [isLSRBounded_topologicalLSR_iff]
  refine ⟨fun h ↦ by_contra fun hinf ↦ ?_,
    fun hfin ↦ (closure_some_inter_remainder_onePoint_discrete B).1 hfin⟩
  have heq := (closure_some_inter_remainder_onePoint_discrete B).2 hinf
  rw [h] at heq; exact singleton_ne_empty (OnePoint.infty : OnePoint X) heq.symm

end TopologicalLSR

/-! ### 2. Higson corona trace invariance and inclusions on proper coarse spaces -/

section HigsonInclusions

private lemma higsonCorona_closure_subset_of_subset_image {X : Type u} [TopologicalSpace X]
    [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X] {A B : Set X} {E : SetRel X X}
    (hE : CoarseSpace.IsControlled E) (hAB : A ⊆ E.image B) :
    closure (CoarseSpace.higsonUnit '' A) ∩ CoarseSpace.higsonCorona X ⊆
      closure (CoarseSpace.higsonUnit '' B) ∩ CoarseSpace.higsonCorona X := by
  rintro χ ⟨hχA, hχC⟩; refine ⟨?_, hχC⟩; by_contra hnotB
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
  obtain ⟨K, hK, hDK⟩ := CoarseSpace.IsProperCoarseSpace.isBounded_iff_subset_isCompact.mp hD
  have hK_closed : IsClosed (CoarseSpace.higsonUnit (X := X) '' K) :=
    (hK.image CoarseSpace.continuous_higsonUnit).isClosed
  let W : Set (CoarseSpace.HigsonCompactification X) :=
    {ξ | dist (g ξ) 0 < 1 / 2} ∩ (CoarseSpace.higsonUnit (X := X) '' K)ᶜ
  have hW_open : IsOpen W :=
    (isOpen_lt (g.continuous.dist continuous_const) continuous_const).inter hK_closed.isOpen_compl
  have hχW : χ ∈ W := by
    refine ⟨?_, fun hmem ↦ (CoarseSpace.mem_higsonCorona_iff.mp hχC) (image_subset_range _ _ hmem)⟩
    change dist ((g₀ χ : ℂ)) 0 < 1 / 2
    rw [hg₀_χ rfl, Pi.zero_apply, Complex.ofReal_zero, dist_self]; norm_num
  obtain ⟨_, ⟨hdist_a, haK⟩, a, haA, rfl⟩ := mem_closure_iff.mp hχA W hW_open hχW
  obtain ⟨b, hbB, hba⟩ := hAB haA
  have hdist_ba : dist (f b) (f a) < 1 / 2 :=
    hfD hba fun hprod ↦ haK (mem_image_of_mem _ (hDK hprod.2))
  have hfb : f b = 1 := by
    change ((g₀ (CoarseSpace.higsonUnit b) : ℂ)) = 1
    rw [hg₀_B (subset_closure (mem_image_of_mem _ hbB)), Pi.one_apply, Complex.ofReal_one]
  have hfa : dist (f a) 0 < 1 / 2 := hdist_a
  rw [hfb] at hdist_ba
  have htri := dist_triangle (1 : ℂ) (f a) 0
  have h10 : dist (1 : ℂ) 0 = 1 := by simp
  linarith

/-- On any proper topological coarse space $X$, coarsely asymptotically alike subsets $A, B$ have
identical closures in the Higson corona $\nu X$. -/
theorem higsonCorona_closure_eq_of_asrOfCoarse_rel (X : Type u) [TopologicalSpace X]
    [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X] {A B : Set X}
    (h : (asrOfCoarse X).Rel A B) :
    closure (CoarseSpace.higsonUnit '' A) ∩ CoarseSpace.higsonCorona X =
      closure (CoarseSpace.higsonUnit '' B) ∩ CoarseSpace.higsonCorona X := by
  rcases asrOfCoarse_rel_iff.mp h with ⟨E, hE, hAB, hBA⟩
  exact Subset.antisymm (higsonCorona_closure_subset_of_subset_image hE hAB)
    (higsonCorona_closure_subset_of_subset_image hE hBA)

/-- On any proper topological coarse space $X$, $\tilde{\mathfrak{C}}_{\mathcal{E}} \subseteq
\mathfrak{C}_{hX}$. -/
theorem tildeCoarseLSR_le_topologicalLSR_higsonUnit (X : Type u) [TopologicalSpace X]
    [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X] :
    tildeCoarseLSR X ≤ topologicalLSR (CoarseSpace.higsonUnit (X := X)) := by
  rw [tildeCoarseLSR_eq_asrLSR, LargeScaleResemblance.le_iff]
  refine fun 𝒜 h𝒜 ↦ mem_topologicalLSR_iff.mpr fun A hA B hB ↦ ?_
  rw [← CoarseSpace.higsonCorona_def]
  exact higsonCorona_closure_eq_of_asrOfCoarse_rel X (mem_asrLSR_iff.mp h𝒜 A hA B hB)

/-- On any proper topological coarse space $X$, $\mathfrak{C}_{\mathcal{E}} \subseteq
\mathfrak{C}_{hX}$. -/
theorem coarseLSR_le_topologicalLSR_higsonUnit (X : Type u) [TopologicalSpace X]
    [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X] :
    coarseLSR X ≤ topologicalLSR (CoarseSpace.higsonUnit (X := X)) :=
  (coarseLSR_le_tildeCoarseLSR X).trans (tildeCoarseLSR_le_topologicalLSR_higsonUnit X)

end HigsonInclusions

/-! ### 3. Metric Higson characterization and counterexamples -/

section MetricHigson

/-- Point evaluation map $\eta_X$ from a pseudometric space $X$ into the Higson compactification of
its bounded metric coarse structure `CoarseSpace.ofPseudoMetricSpace X`. -/
noncomputable abbrev metricHigsonUnit (X : Type u) [PseudoMetricSpace X] :
    X → @CoarseSpace.HigsonCompactification X _ (CoarseSpace.ofPseudoMetricSpace X) :=
  @CoarseSpace.higsonUnit X _ (CoarseSpace.ofPseudoMetricSpace X)
theorem metricHigsonUnit_def (X : Type u) [PseudoMetricSpace X] :
    metricHigsonUnit X = @CoarseSpace.higsonUnit X _ (CoarseSpace.ofPseudoMetricSpace X) := rfl

/-- The topological large scale resemblance $\mathfrak{C}_{hX}$ on a pseudometric space $X$
associated with its metric Higson compactification. -/
noncomputable abbrev metricHigsonLSR (X : Type u) [PseudoMetricSpace X] :
    LargeScaleResemblance X :=
  @topologicalLSR X (@CoarseSpace.HigsonCompactification X _ (CoarseSpace.ofPseudoMetricSpace X))
    (inferInstance : TopologicalSpace (WeakDual.characterSpace ℂ _)) (metricHigsonUnit X)
theorem metricHigsonLSR_def (X : Type u) [PseudoMetricSpace X] :
    metricHigsonLSR X = @topologicalLSR X
      (@CoarseSpace.HigsonCompactification X _ (CoarseSpace.ofPseudoMetricSpace X))
      (inferInstance : TopologicalSpace (WeakDual.characterSpace ℂ _)) (metricHigsonUnit X) := rfl

private lemma closure_metricHigsonUnit_inter_corona_eq_empty_iff {X : Type u} [MetricSpace X]
    [ProperSpace X] {B : Set X} :
    closure (metricHigsonUnit X '' B) ∩
      TopologicalSpace.compactificationRemainder (metricHigsonUnit X) = ∅ ↔
        Bornology.IsBounded B := by
  let _ : CoarseSpace X := CoarseSpace.ofPseudoMetricSpace X
  have _ : CoarseSpace.IsProperCoarseSpace X :=
    CoarseSpace.isProperCoarseSpace_ofPseudoMetricSpace X
  refine ⟨fun hemp ↦ by_contra fun hunb ↦ ?_, fun hB ↦ ?_⟩
  · have hunb_c : ¬ CoarseSpace.IsBounded B := fun hb ↦
      hunb (CoarseSpace.isBounded_ofPseudoMetricSpace_iff.mp hb)
    let ℱ : Filter X := CoarseSpace.cobounded X ⊓ 𝓟 B
    have hℱ : ℱ.NeBot := Filter.inf_principal_neBot_iff.mpr fun S hS ↦ by_contra fun hSB ↦
      hunb_c ((CoarseSpace.mem_cobounded_iff.mp hS).mono fun x hxB hxS ↦ hSB ⟨x, hxS, hxB⟩)
    have : (Filter.map (CoarseSpace.higsonUnit (X := X)) ℱ).NeBot := hℱ.map _
    obtain ⟨χ, hχ⟩ := exists_clusterPt_of_compactSpace
      (Filter.map (CoarseSpace.higsonUnit (X := X)) ℱ)
    have hnb : (𝓝 χ ⊓ Filter.map (CoarseSpace.higsonUnit (X := X)) ℱ).NeBot := hχ.neBot
    have hχ_cl : χ ∈ closure (CoarseSpace.higsonUnit (X := X) '' B) :=
      mem_closure_iff.mpr fun W hW hwW ↦ @Filter.nonempty_of_mem _ _ hnb _ (Filter.inter_mem
        (Filter.mem_inf_of_left (hW.mem_nhds hwW))
        (Filter.mem_inf_of_right
          (Filter.image_mem_map (Filter.mem_inf_of_right (mem_principal_self B)))))
    have hχ_rem :
        χ ∈ TopologicalSpace.compactificationRemainder (CoarseSpace.higsonUnit (X := X)) := by
      rw [TopologicalSpace.mem_compactificationRemainder_iff]
      rintro ⟨x₀, hEq⟩
      let U : Set (CoarseSpace.HigsonCompactification X) :=
        CoarseSpace.higsonUnit (X := X) '' Metric.ball x₀ 1
      have hU_open : IsOpen U :=
        CoarseSpace.isOpenEmbedding_higsonUnit.isOpenMap _ Metric.isOpen_ball
      have hχU : χ ∈ U := hEq ▸ mem_image_of_mem _ (Metric.mem_ball_self zero_lt_one)
      have hball_cbdd : CoarseSpace.IsBounded (Metric.ball x₀ 1) :=
        CoarseSpace.isBounded_ofPseudoMetricSpace_iff.mpr Metric.isBounded_ball
      have hbc : (Metric.ball x₀ 1)ᶜ ∈ ℱ := Filter.mem_inf_of_left
        (CoarseSpace.mem_cobounded_iff.mpr (by rwa [compl_compl]))
      obtain ⟨_, ⟨y, hy, hyx⟩, x, hxbc, rfl⟩ := @Filter.nonempty_of_mem _ _ hnb _ (Filter.inter_mem
        (Filter.mem_inf_of_left (hU_open.mem_nhds hχU))
        (Filter.mem_inf_of_right (Filter.image_mem_map hbc)))
      exact hxbc (CoarseSpace.injective_higsonUnit hyx ▸ hy)
    exact eq_empty_iff_forall_notMem.mp hemp χ ⟨hχ_cl, hχ_rem⟩
  · have hK_closed : IsClosed (CoarseSpace.higsonUnit (X := X) '' closure B) :=
      (hB.isCompact_closure.image CoarseSpace.continuous_higsonUnit).isClosed
    have hsub : closure (CoarseSpace.higsonUnit (X := X) '' B) ⊆
        Set.range (CoarseSpace.higsonUnit (X := X)) :=
      (hK_closed.closure_subset_iff.mpr (image_mono subset_closure)).trans (image_subset_range _ _)
    exact disjoint_iff_inter_eq_empty.mp
      ((TopologicalSpace.disjoint_range_compactificationRemainder _).mono_left hsub)

private lemma exists_corona_diff_of_forall_exists_forall_dist_gt {X : Type u} [MetricSpace X]
    [ProperSpace X] {A B : Set X} (hB : B.Nonempty)
    (hfar : ∀ R ≥ (0 : ℝ), ∃ a ∈ A, ∀ b ∈ B, R < dist a b) :
    ∃ χ : @CoarseSpace.HigsonCompactification X _ (CoarseSpace.ofPseudoMetricSpace X),
      χ ∈ closure (metricHigsonUnit X '' A) ∩
          TopologicalSpace.compactificationRemainder (metricHigsonUnit X) ∧
        χ ∉ closure (metricHigsonUnit X '' B) ∩
          TopologicalSpace.compactificationRemainder (metricHigsonUnit X) := by
  classical
  let _ : CoarseSpace X := CoarseSpace.ofPseudoMetricSpace X
  have _ : CoarseSpace.IsProperCoarseSpace X :=
    CoarseSpace.isProperCoarseSpace_ofPseudoMetricSpace X
  have _ : CoarseSpace.IsConnected X := CoarseSpace.isConnected_ofPseudoMetricSpace X
  have hnorm : IsAsymptoticallyNormal (asrOfCoarse X) :=
    asrOfMetric_def X ▸ isAsymptoticallyNormal_asrOfMetric X
  choose a ha_mem ha_dist using fun n : ℕ ↦ hfar ((n : ℝ) + 1) (by positivity)
  let S : Set X := Set.range a
  have hSA : S ⊆ A := by rintro _ ⟨n, rfl⟩; exact ha_mem n
  obtain ⟨b₀, hb₀⟩ := hB
  have hS_unb : ¬ Bornology.IsBounded S := fun hb ↦ by
    obtain ⟨M, hM⟩ := hb.subset_closedBall b₀
    have hle : dist (a ⌈M⌉₊) b₀ ≤ M := hM ⟨⌈M⌉₊, rfl⟩
    linarith [ha_dist ⌈M⌉₊ b₀ hb₀, Nat.le_ceil M]
  have hcl_disj : ¬ (closure S ∩ closure B).Nonempty := by
    rintro ⟨z, hzS, hzB⟩
    obtain ⟨_, ⟨n, rfl⟩, hzn⟩ := Metric.mem_closure_iff.mp hzS (1 / 2) (by norm_num)
    obtain ⟨b, hb, hzb⟩ := Metric.mem_closure_iff.mp hzB (1 / 2) (by norm_num)
    linarith [dist_triangle_left (a n) b z, ha_dist n b hb, Nat.cast_nonneg (α := ℝ) n]
  have has_disj : AreAsymptoticallyDisjoint (asrOfCoarse X) S B := by
    rw [areAsymptoticallyDisjoint_iff]; intro L₁ L₂ hL₁ hL₂ hub₁ _ hrel
    rcases asrOfCoarse_rel_iff.mp hrel with ⟨E, hE, hL₁E, _⟩
    rcases CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, _, hR⟩
    have hL₁_fin : L₁ ⊆ a '' {n : ℕ | n ≤ ⌈R⌉₊} := fun x hx ↦ by
      rcases hL₁ hx with ⟨n, rfl⟩; rcases hL₁E hx with ⟨b, hbL₂, hba⟩
      have hgt : (n : ℝ) + 1 < dist (a n) b := ha_dist n b (hL₂ hbL₂)
      have hle : dist (a n) b ≤ R := dist_comm b (a n) ▸ hR (b, a n) hba
      exact ⟨n, Nat.cast_le.mp ((by linarith : (n : ℝ) ≤ R).trans (Nat.le_ceil R)), rfl⟩
    exact hub₁ (isASRBounded_asrOfCoarse_iff.mpr (CoarseSpace.isBounded_ofPseudoMetricSpace_iff.mpr
      (((Set.finite_le_nat ⌈R⌉₊).image a).isBounded.subset hL₁_fin)))
  have hnot_prox : ¬ asrProximityRel X S B := by
    rw [asrProximityRel_iff]; push Not; exact ⟨not_nonempty_iff_eq_empty.mp hcl_disj, has_disj⟩
  have hcl_inter_emp :
      closure (metricHigsonUnit X '' S) ∩ closure (metricHigsonUnit X '' B) = ∅ :=
    not_nonempty_iff_eq_empty.mp
      ((higson_closure_inter_nonempty_iff_asrProximity X hnorm).not.mpr hnot_prox)
  obtain ⟨χ, hχS, hχrem⟩ := nonempty_iff_ne_empty.mpr
    (closure_metricHigsonUnit_inter_corona_eq_empty_iff.not.mpr hS_unb)
  exact ⟨χ, ⟨closure_mono (image_mono hSA) hχS, hχrem⟩,
    fun ⟨hχB, _⟩ ↦ eq_empty_iff_forall_notMem.mp hcl_inter_emp χ ⟨hχS, hχB⟩⟩

/-- **Metric Higson comparison on nonempty members**: on any proper metric space $X$, a subset
family $\mathcal{A} \subseteq \mathcal{P}(X)$ avoiding $\emptyset$ belongs to `metricHigsonLSR X`
if and only if $\mathcal{A} \in \mathrm{asrLSR}(\mathrm{asrOfMetric}(X))$. -/
theorem mem_metricHigsonLSR_iff_mem_asrLSR_of_empty_notMem {X : Type u} [MetricSpace X]
    [ProperSpace X] {𝒜 : Set (Set X)} (hemp : (∅ : Set X) ∉ 𝒜) :
    𝒜 ∈ metricHigsonLSR X ↔ 𝒜 ∈ asrLSR (asrOfMetric X) := by
  refine ⟨fun h𝒜 ↦ mem_asrLSR_iff.mpr fun A hA B hB ↦ ?_, fun h𝒜 ↦ ?_⟩
  · have hA_ne : A.Nonempty := nonempty_iff_ne_empty.mpr fun hAe ↦ hemp (hAe ▸ hA)
    have hB_ne : B.Nonempty := nonempty_iff_ne_empty.mpr fun hBe ↦ hemp (hBe ▸ hB)
    have heq := mem_topologicalLSR_iff.mp h𝒜 A hA B hB
    by_contra hnot_rel
    have hnot_both : ¬ ((∃ R ≥ (0 : ℝ), ∀ a ∈ A, ∃ b ∈ B, dist a b ≤ R) ∧
        ∃ R ≥ (0 : ℝ), ∀ b ∈ B, ∃ a ∈ A, dist b a ≤ R) := by
      rintro ⟨⟨R₁, hR₁₀, hAB⟩, ⟨R₂, _, hBA⟩⟩; refine hnot_rel ?_
      rw [asrOfMetric_def, @asrOfCoarse_rel_iff X (CoarseSpace.ofPseudoMetricSpace X)]
      refine ⟨{p : X × X | dist p.1 p.2 ≤ max R₁ R₂},
        CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr
          ⟨max R₁ R₂, hR₁₀.trans (le_max_left R₁ R₂), fun _ hp ↦ hp⟩,
        fun a ha ↦ let ⟨b, hb, hab⟩ := hAB a ha
          ⟨b, hb, (dist_comm a b ▸ hab).trans (le_max_left R₁ R₂)⟩,
        fun b hb ↦ let ⟨a, ha, hba⟩ := hBA b hb
          ⟨a, ha, (dist_comm b a ▸ hba).trans (le_max_right R₁ R₂)⟩⟩
    rw [not_and_or] at hnot_both
    rcases hnot_both with hfarAB | hfarBA
    · push Not at hfarAB
      obtain ⟨χ, hχA, hχB⟩ := exists_corona_diff_of_forall_exists_forall_dist_gt hB_ne hfarAB
      exact hχB (heq ▸ hχA)
    · push Not at hfarBA
      obtain ⟨χ, hχB, hχA⟩ := exists_corona_diff_of_forall_exists_forall_dist_gt hA_ne hfarBA
      exact hχA (heq.symm ▸ hχB)
  · let _ : CoarseSpace X := CoarseSpace.ofPseudoMetricSpace X
    have _ : CoarseSpace.IsProperCoarseSpace X :=
      CoarseSpace.isProperCoarseSpace_ofPseudoMetricSpace X
    have htilde : 𝒜 ∈ tildeCoarseLSR X := by rwa [tildeCoarseLSR_eq_asrLSR, ← asrOfMetric_def]
    exact tildeCoarseLSR_le_topologicalLSR_higsonUnit X htilde

/-- **Full characterization of `metricHigsonLSR X` on proper metric spaces**: $\mathcal{A} \in
\mathfrak{C}_{hX}$ holds if and only if either every member of $\mathcal{A}$ is metrically bounded,
or $\emptyset \notin \mathcal{A}$ and $\mathcal{A} \in
\mathrm{asrLSR}(\mathrm{asrOfMetric}(X))$. -/
theorem mem_metricHigsonLSR_iff {X : Type u} [MetricSpace X] [ProperSpace X] {𝒜 : Set (Set X)} :
    𝒜 ∈ metricHigsonLSR X ↔
      (∀ A ∈ 𝒜, Bornology.IsBounded A) ∨ ((∅ : Set X) ∉ 𝒜 ∧ 𝒜 ∈ asrLSR (asrOfMetric X)) := by
  refine ⟨fun h𝒜 ↦ ?_, ?_⟩
  · by_cases hemp : (∅ : Set X) ∈ 𝒜
    · refine Or.inl fun A hA ↦ closure_metricHigsonUnit_inter_corona_eq_empty_iff.mp ?_
      rw [mem_topologicalLSR_iff.mp h𝒜 A hA ∅ hemp, image_empty, closure_empty, empty_inter]
    · exact Or.inr ⟨hemp, (mem_metricHigsonLSR_iff_mem_asrLSR_of_empty_notMem hemp).mp h𝒜⟩
  · rintro (hbdd | ⟨hemp, h𝒜⟩)
    · refine mem_topologicalLSR_iff.mpr fun A hA B hB ↦ ?_
      rw [closure_metricHigsonUnit_inter_corona_eq_empty_iff.mpr (hbdd A hA),
        closure_metricHigsonUnit_inter_corona_eq_empty_iff.mpr (hbdd B hB)]
    · exact (mem_metricHigsonLSR_iff_mem_asrLSR_of_empty_notMem hemp).mpr h𝒜

/-- The open unit interval $(0, 1) \subseteq \mathbb{R}$, a connected non-proper metric space. -/
abbrev OpenUnitInterval : Type := Set.Ioo (0 : ℝ) 1
theorem openUnitInterval_def : OpenUnitInterval = Set.Ioo (0 : ℝ) 1 := rfl

/-- **Counterexample without `[ProperSpace X]`**: on the connected metric space
`OpenUnitInterval = Set.Ioo (0 : ℝ) 1`, the nonempty subsets $A_1 = (0, 1/3)$ and $A_2 = (2/3, 1)$
satisfy $\emptyset \notin \{A_1, A_2\}$ and $\{A_1, A_2\} \in
\mathrm{asrLSR}(\mathrm{asrOfMetric}(\mathrm{OpenUnitInterval}))$, while $\{A_1, A_2\} \notin
\mathrm{metricHigsonLSR}(\mathrm{OpenUnitInterval})$. -/
theorem not_metricHigsonLSR_eq_asrLSR_openUnitInterval :
    let A₁ : Set OpenUnitInterval := {x : OpenUnitInterval | (x : ℝ) < 1 / 3}
    let A₂ : Set OpenUnitInterval := {x : OpenUnitInterval | 2 / 3 < (x : ℝ)}
    (∅ : Set OpenUnitInterval) ∉ ({A₁, A₂} : Set (Set OpenUnitInterval)) ∧
      ({A₁, A₂} : Set (Set OpenUnitInterval)) ∈ asrLSR (asrOfMetric OpenUnitInterval) ∧
      ({A₁, A₂} : Set (Set OpenUnitInterval)) ∉ metricHigsonLSR OpenUnitInterval ∧
      metricHigsonLSR OpenUnitInterval ≠ asrLSR (asrOfMetric OpenUnitInterval) := by
  intro A₁ A₂
  have hx₁ : (⟨1 / 6, by norm_num⟩ : OpenUnitInterval) ∈ A₁ := by
    change (1 / 6 : ℝ) < 1 / 3; norm_num
  have hx₂ : (⟨5 / 6, by norm_num⟩ : OpenUnitInterval) ∈ A₂ := by
    change (2 / 3 : ℝ) < 5 / 6; norm_num
  have hemp : (∅ : Set OpenUnitInterval) ∉ ({A₁, A₂} : Set (Set OpenUnitInterval)) := by
    rintro (h₁ | h₂)
    · exact absurd hx₁ (h₁ ▸ notMem_empty _)
    · exact absurd hx₂ (mem_singleton_iff.mp h₂ ▸ notMem_empty _)
  have hdist_le : ∀ x y : OpenUnitInterval, dist x y ≤ 1 := fun x y ↦ by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
  have huniv_bdd : Bornology.IsBounded (Set.univ : Set OpenUnitInterval) :=
    Metric.isBounded_iff.mpr ⟨1, fun x _ y _ ↦ hdist_le x y⟩
  have hasr : ({A₁, A₂} : Set (Set OpenUnitInterval)) ∈ asrLSR (asrOfMetric OpenUnitInterval) := by
    refine mem_asrLSR_iff.mpr fun S hS T hT ↦ ?_
    have hne : ∀ {W : Set OpenUnitInterval}, W ∈ ({A₁, A₂} : Set (Set OpenUnitInterval)) →
        W.Nonempty := fun hW ↦ (mem_insert_iff.mp hW).elim (fun h ↦ h ▸ ⟨_, hx₁⟩)
          fun h ↦ mem_singleton_iff.mp h ▸ ⟨_, hx₂⟩
    obtain ⟨s₀, hs₀⟩ := hne hS; obtain ⟨t₀, ht₀⟩ := hne hT
    rw [asrOfMetric_def, @asrOfCoarse_rel_iff OpenUnitInterval
      (CoarseSpace.ofPseudoMetricSpace OpenUnitInterval)]
    exact ⟨{p | dist p.1 p.2 ≤ 1},
      CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr ⟨1, zero_le_one, fun _ hp ↦ hp⟩,
      fun s _ ↦ ⟨t₀, ht₀, hdist_le t₀ s⟩, fun t _ ↦ ⟨s₀, hs₀, hdist_le s₀ t⟩⟩
  have hnot_hig :
      ({A₁, A₂} : Set (Set OpenUnitInterval)) ∉ metricHigsonLSR OpenUnitInterval := by
    let _ : CoarseSpace OpenUnitInterval := CoarseSpace.ofPseudoMetricSpace OpenUnitInterval
    have huniv_cbdd : CoarseSpace.IsBounded (Set.univ : Set OpenUnitInterval) :=
      CoarseSpace.isBounded_ofPseudoMetricSpace_iff.mpr huniv_bdd
    let f : OpenUnitInterval →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
      ⟨fun x : OpenUnitInterval ↦ ((x : ℝ) : ℂ),
        Complex.continuous_ofReal.comp continuous_subtype_val⟩ 2 fun x y ↦ by
        rw [ContinuousMap.coe_mk, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_le]
        constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
    have hf_hig : CoarseSpace.IsHigsonFunction f := CoarseSpace.isHigsonFunction_iff.mpr
      (CoarseSpace.hasVanishingVariation_of_isBounded_univ huniv_cbdd _)
    let g : C(CoarseSpace.HigsonCompactification OpenUnitInterval, ℂ) :=
      CoarseSpace.higsonExtension ⟨f, CoarseSpace.mem_higsonStarSubalgebra_iff.mpr hf_hig⟩
    have hg_unit : ∀ x : OpenUnitInterval, (g (CoarseSpace.higsonUnit x)).re = (x : ℝ) := fun x ↦ by
      rw [CoarseSpace.higsonExtension_higsonUnit]; exact Complex.ofReal_re (x : ℝ)
    let u : ℕ → OpenUnitInterval := fun n ↦
      ⟨1 / ((n : ℝ) + 4), by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    have hu_A₁ : ∀ n : ℕ, u n ∈ A₁ := fun n ↦ by
      change 1 / ((n : ℝ) + 4) < 1 / 3
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    let 𝒢 := Filter.map (CoarseSpace.higsonUnit (X := OpenUnitInterval) ∘ u) Filter.atTop
    have : 𝒢.NeBot := Filter.atTop_neBot.map _
    obtain ⟨χ, hχ⟩ := exists_clusterPt_of_compactSpace 𝒢
    have hnb : (𝓝 χ ⊓ 𝒢).NeBot := hχ.neBot
    have hχ_A₁ : χ ∈ closure (CoarseSpace.higsonUnit (X := OpenUnitInterval) '' A₁) :=
      mem_closure_iff.mpr fun W hW hwW ↦ by
        obtain ⟨_, hξW, n, _, rfl⟩ := @Filter.nonempty_of_mem _ _ hnb _ (Filter.inter_mem
          (Filter.mem_inf_of_left (hW.mem_nhds hwW))
          (Filter.mem_inf_of_right (Filter.image_mem_map Filter.univ_mem)))
        exact ⟨_, hξW, u n, hu_A₁ n, rfl⟩
    have hutend : Filter.Tendsto (fun n : ℕ ↦ (g (CoarseSpace.higsonUnit (u n))).re)
        Filter.atTop (𝓝 (0 : ℝ)) := by
      rw [Metric.tendsto_atTop]; intro ε hε; refine ⟨⌈1 / ε⌉₊, fun n hn ↦ ?_⟩
      rw [hg_unit (u n), Real.dist_eq, sub_zero]; change |1 / ((n : ℝ) + 4)| < ε
      rw [abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
      have hmul : 1 ≤ (n : ℝ) * ε := by
        have := mul_le_mul_of_nonneg_right ((Nat.le_ceil (1 / ε)).trans (Nat.cast_le.mpr hn)) hε.le
        rwa [div_mul_cancel₀ 1 hε.ne'] at this
      nlinarith
    have hre_cont : Continuous (fun ξ ↦ (g ξ).re) := Complex.continuous_re.comp g.continuous
    have hre_χ : (g χ).re = 0 := by
      have hmap_nb : (Filter.map (fun ξ ↦ (g ξ).re) (𝓝 χ ⊓ 𝒢)).NeBot := hnb.map _
      have hle : Filter.map (fun ξ ↦ (g ξ).re) (𝓝 χ ⊓ 𝒢) ≤ 𝓝 ((g χ).re) ⊓ 𝓝 0 :=
        le_inf ((Filter.map_mono inf_le_left).trans hre_cont.continuousAt)
          ((Filter.map_mono inf_le_right).trans (Filter.tendsto_map'_iff.mpr hutend))
      exact eq_of_nhds_neBot (hmap_nb.mono hle)
    have hχ_rem : χ ∈ TopologicalSpace.compactificationRemainder
        (CoarseSpace.higsonUnit (X := OpenUnitInterval)) := by
      rw [TopologicalSpace.mem_compactificationRemainder_iff]; rintro ⟨x, hx⟩
      have hx_zero : (x : ℝ) = 0 := by rw [← hg_unit x, hx, hre_χ]
      linarith [x.2.1]
    have hχ_not_A₂ : χ ∉ closure (CoarseSpace.higsonUnit '' A₂) := fun hmem ↦ by
      have hge : (2 / 3 : ℝ) ≤ (g χ).re :=
        (isClosed_le continuous_const hre_cont).closure_subset_iff.mpr
          (by rintro _ ⟨x, hx, rfl⟩; change (2 / 3 : ℝ) ≤ _; rw [hg_unit x]; exact le_of_lt hx) hmem
      linarith [hre_χ]
    intro hmem
    have heq := mem_topologicalLSR_iff.mp hmem A₁ (Or.inl rfl) A₂ (Or.inr rfl)
    have hχ_in : χ ∈ closure (metricHigsonUnit OpenUnitInterval '' A₁) ∩
        TopologicalSpace.compactificationRemainder (metricHigsonUnit OpenUnitInterval) :=
      ⟨hχ_A₁, hχ_rem⟩
    rw [heq] at hχ_in; exact hχ_not_A₂ hχ_in.1
  exact ⟨hemp, hasr, hnot_hig, fun heq ↦ hnot_hig (heq ▸ hasr)⟩

/-- **Counterexample with $\emptyset$ on proper $\mathbb{R}$**: the pair $\{\{0\}, \emptyset\}$
belongs to `metricHigsonLSR ℝ`, whereas $\{\{0\}, \emptyset\} \notin
\mathrm{asrLSR}(\mathrm{asrOfMetric}(\mathbb{R}))$. -/
theorem pair_singleton_empty_mem_metricHigsonLSR_and_notMem_asrLSR_real :
    ({({0} : Set ℝ), ∅} : Set (Set ℝ)) ∈ metricHigsonLSR ℝ ∧
      ({({0} : Set ℝ), ∅} : Set (Set ℝ)) ∉ asrLSR (asrOfMetric ℝ) := by
  refine ⟨mem_metricHigsonLSR_iff.mpr (Or.inl fun A hA ↦ ?_), fun hmem ↦ ?_⟩
  · rcases mem_insert_iff.mp hA with rfl | hAe
    · exact Bornology.isBounded_singleton
    · rw [mem_singleton_iff.mp hAe]; exact Bornology.isBounded_empty
  · have hrel : (asrOfMetric ℝ).Rel {(0 : ℝ)} ∅ :=
      mem_asrLSR_iff.mp hmem {(0 : ℝ)} (Or.inl rfl) ∅ (Or.inr rfl)
    rw [asrOfMetric_rel_iff_hausdorffEDist_lt_top,
      Metric.hausdorffEDist_empty (singleton_nonempty (0 : ℝ))] at hrel
    exact lt_irrefl ⊤ hrel

end MetricHigson

/-! ### 4. Discrete $\mathbb{R}$ examples and the locally finite coarse structure -/

section DiscreteRealExamples

/-- Copy of $\mathbb{R}$ equipped with the discrete topology $\bot$. -/
abbrev DiscreteReal : Type := WithTopology ℝ (⊥ : TopologicalSpace ℝ)
theorem discreteReal_def : DiscreteReal = WithTopology ℝ (⊥ : TopologicalSpace ℝ) := rfl

private lemma normalSpace_discreteReal : NormalSpace DiscreteReal :=
  ⟨fun s t _ _ hst ↦ ⟨s, t, isOpen_discrete s, isOpen_discrete t, Subset.rfl, Subset.rfl, hst⟩⟩

private lemma topologicalLSR_onePoint_discreteReal_ne_of_sandwich
    (c : CoarseSpace DiscreteReal) {ℭ : LargeScaleResemblance DiscreteReal}
    (hle₁ : @coarseLSR DiscreteReal c ≤ ℭ) (hle₂ : ℭ ≤ @tildeCoarseLSR DiscreteReal c) :
    topologicalLSR (OnePoint.some : DiscreteReal → OnePoint DiscreteReal) ≠ ℭ := by
  intro heq
  let natEmbed : ℕ → DiscreteReal := fun n ↦ WithTopology.toTopology ⊥ (n : ℝ)
  have hnat_inj : Function.Injective natEmbed :=
    (WithTopology.toTopology_injective ⊥).comp Nat.cast_injective
  have hpair_top : ({Set.range natEmbed, Set.univ} : Set (Set DiscreteReal)) ∈
      topologicalLSR (OnePoint.some : DiscreteReal → OnePoint DiscreteReal) := by
    refine mem_topologicalLSR_onePoint_discrete_iff.mpr (Or.inr fun A hA ↦ ?_)
    rcases mem_insert_iff.mp hA with rfl | hAu
    · exact infinite_range_of_injective hnat_inj
    · rw [mem_singleton_iff.mp hAu]; exact infinite_univ
  rcases (@mem_tildeCoarseLSR_iff DiscreteReal c _).mp (hle₂ (heq ▸ hpair_top)) Set.univ
    (Or.inr rfl) (Set.range natEmbed) (Or.inl rfl) with ⟨E, hE, huniv_sub, _⟩
  let F : SetRel DiscreteReal DiscreteReal := SetRel.id ∪ E ∪ E.inv
  have hF_ctrl : @CoarseSpace.IsControlled DiscreteReal c F :=
    @CoarseSpace.IsControlled.symm_refl_superset DiscreteReal c E hE
  have hF_fin : ∀ x : DiscreteReal, (F.image {x}).Finite := fun x ↦ by
    have hmem_coarse : ({{x}, F.image {x}} : Set (Set DiscreteReal)) ∈
        @coarseLSR DiscreteReal c := by
      refine (@mem_coarseLSR_iff DiscreteReal c _).mpr ⟨F, hF_ctrl, fun A hA B hB y hy ↦ ?_⟩
      have hrefl : ∀ z : DiscreteReal, (z, z) ∈ F := fun _ ↦ Or.inl (Or.inl rfl)
      rcases mem_insert_iff.mp hA with rfl | hAF <;> rcases mem_insert_iff.mp hB with rfl | hBF
      · rw [mem_singleton_iff.mp hy]; exact ⟨x, mem_singleton x, hrefl x⟩
      · rw [mem_singleton_iff.mp hBF, mem_singleton_iff.mp hy]
        exact ⟨x, ⟨x, mem_singleton x, hrefl x⟩, hrefl x⟩
      · rwa [mem_singleton_iff.mp hAF] at hy
      · rw [mem_singleton_iff.mp hAF] at hy; rw [mem_singleton_iff.mp hBF]
        exact ⟨y, hy, hrefl y⟩
    rcases mem_topologicalLSR_onePoint_discrete_iff.mp (heq.symm ▸ hle₁ hmem_coarse) with
      hfin | hinf
    · exact hfin (F.image {x}) (Or.inr rfl)
    · exact False.elim (hinf {x} (Or.inl rfl) (finite_singleton x))
  have hE_fin : ∀ x : DiscreteReal, (E.image {x}).Finite := fun x ↦
    (hF_fin x).subset (SetRel.image_subset_image_left (subset_union_right.trans subset_union_left))
  have huniv_iUnion : (Set.univ : Set DiscreteReal) ⊆ ⋃ n : ℕ, E.image {natEmbed n} := fun y hy ↦
    let ⟨_, ⟨n, rfl⟩, hny⟩ := huniv_sub hy; mem_iUnion.mpr ⟨n, natEmbed n, mem_singleton _, hny⟩
  have huniv_cnt : (Set.univ : Set DiscreteReal).Countable :=
    (countable_iUnion fun n ↦ (hE_fin (natEmbed n)).countable).mono huniv_iUnion
  have himg : (WithTopology.ofTopology (t := (⊥ : TopologicalSpace ℝ))) '' Set.univ =
      (Set.univ : Set ℝ) := by rw [image_univ, (WithTopology.ofTopology_surjective ⊥).range_eq]
  exact Cardinal.not_countable_real (himg ▸ huniv_cnt.image _)

/-- On discrete $\mathbb{R}$, the topological LS.R of the one-point compactification never equals
`coarseLSR` for any coarse structure `c`. -/
theorem topologicalLSR_onePoint_discreteReal_ne_coarseLSR (c : CoarseSpace DiscreteReal) :
    topologicalLSR (OnePoint.some : DiscreteReal → OnePoint DiscreteReal) ≠
      @coarseLSR DiscreteReal c :=
  topologicalLSR_onePoint_discreteReal_ne_of_sandwich c le_rfl
    (@coarseLSR_le_tildeCoarseLSR DiscreteReal c)

/-- On discrete $\mathbb{R}$, the topological LS.R of the one-point compactification never equals
`tildeCoarseLSR` for any coarse structure `c`. -/
theorem topologicalLSR_onePoint_discreteReal_ne_tildeCoarseLSR (c : CoarseSpace DiscreteReal) :
    topologicalLSR (OnePoint.some : DiscreteReal → OnePoint DiscreteReal) ≠
      @tildeCoarseLSR DiscreteReal c :=
  topologicalLSR_onePoint_discreteReal_ne_of_sandwich c
    (@coarseLSR_le_tildeCoarseLSR DiscreteReal c) le_rfl

/-- **Asymmetric local-finiteness counterexample**: on `DiscreteReal`, the relation
$E = \mathrm{Set.univ} \times \{0\}$ satisfies `(E.image {x}).Finite` for every $x$, while its
inverse $E^{-1}$ fails `(E.inv.image {0}).Finite`, showing that one-sided slice finiteness is not
closed under relational inversion. -/
theorem asymLocallyFiniteNotInvClosed :
    let z₀ : DiscreteReal := WithTopology.toTopology ⊥ (0 : ℝ)
    let E : SetRel DiscreteReal DiscreteReal := Set.univ ×ˢ {z₀}
    (∀ x : DiscreteReal, (E.image {x}).Finite) ∧
      ¬ ∀ x : DiscreteReal, (E.inv.image {x}).Finite := by
  intro z₀ E
  refine ⟨fun x ↦ (finite_singleton z₀).subset fun y ⟨_, _, hxy⟩ ↦ mem_singleton_iff.mpr hxy.2,
    fun hall ↦ infinite_univ ((hall z₀).subset fun y _ ↦ ⟨z₀, mem_singleton z₀, trivial, rfl⟩)⟩

private lemma finite_image_of_forall_finite_singleton {X : Type u} {E : SetRel X X}
    (hE : ∀ x : X, (E.image {x}).Finite) {S : Set X} (hS : S.Finite) : (E.image S).Finite :=
  (hS.biUnion fun x _ ↦ hE x).subset fun _ ⟨x, hx, hxy⟩ ↦
    mem_biUnion hx ⟨x, mem_singleton x, hxy⟩

/-- The **symmetric locally finite coarse structure** on a type $X$: an entourage
$E \subseteq X \times X$ is controlled iff both slices $E(\{x\})$ and $E^{-1}(\{x\})$ are finite
for every $x \in X$. -/
@[instance_reducible]
def locallyFiniteCoarseSpace (X : Type u) : CoarseSpace X :=
  CoarseSpace.ofIsControlled
    {E : SetRel X X | ∀ x : X, (E.image {x}).Finite ∧ (E.inv.image {x}).Finite}
    (by intro x; simp only [SetRel.image_id, SetRel.inv_id, finite_singleton, and_self])
    (fun _ _ hE hFE x ↦ ⟨(hE x).1.subset (SetRel.image_subset_image_left hFE),
      (hE x).2.subset (SetRel.image_subset_image_left fun _ hp ↦ hFE hp)⟩)
    (fun _ _ hE hF x ↦ ⟨((hE x).1.union (hF x).1).subset fun _ ⟨u, hu, huy⟩ ↦
        huy.elim (fun h ↦ Or.inl ⟨u, hu, h⟩) (fun h ↦ Or.inr ⟨u, hu, h⟩),
      ((hE x).2.union (hF x).2).subset fun _ ⟨u, hu, huy⟩ ↦
        huy.elim (fun h ↦ Or.inl ⟨u, hu, h⟩) (fun h ↦ Or.inr ⟨u, hu, h⟩)⟩)
    (by intro _ hE x; simpa only [SetRel.inv_inv] using (hE x).symm)
    (by
      intro E F hE hF x; refine ⟨?_, ?_⟩
      · rw [SetRel.image_comp]
        exact finite_image_of_forall_finite_singleton (fun y ↦ (hF y).1) (hE x).1
      · rw [SetRel.inv_comp, SetRel.image_comp]
        exact finite_image_of_forall_finite_singleton (fun y ↦ (hE y).2) (hF x).2)
theorem isControlled_locallyFiniteCoarseSpace_def {X : Type u} (E : SetRel X X) :
    @CoarseSpace.IsControlled X (locallyFiniteCoarseSpace X) E ↔
      ∀ x : X, (E.image {x}).Finite ∧ (E.inv.image {x}).Finite := Iff.rfl
@[simp, grind =] theorem isControlled_locallyFiniteCoarseSpace_iff {X : Type u} {E : SetRel X X} :
    @CoarseSpace.IsControlled X (locallyFiniteCoarseSpace X) E ↔
      ∀ x : X, (E.image {x}).Finite ∧ (E.inv.image {x}).Finite := Iff.rfl

/-- `locallyFiniteCoarseSpace X` is coarsely connected for every type $X$. -/
theorem isConnected_locallyFiniteCoarseSpace (X : Type u) :
    @CoarseSpace.IsConnected X (locallyFiniteCoarseSpace X) := by
  refine (@CoarseSpace.isConnected_iff X (locallyFiniteCoarseSpace X)).mpr fun a b ↦ ?_
  exact isControlled_locallyFiniteCoarseSpace_iff.mpr fun _ ↦
    ⟨(finite_singleton b).subset fun _ ⟨_, _, hxy⟩ ↦
        mem_singleton_iff.mpr (Prod.mk.inj (mem_singleton_iff.mp hxy)).2,
      (finite_singleton a).subset fun _ ⟨_, _, hyx⟩ ↦
        mem_singleton_iff.mpr (Prod.mk.inj (mem_singleton_iff.mp hyx)).1⟩

/-- In `locallyFiniteCoarseSpace X`, coarsely small subsets are precisely the finite subsets. -/
theorem isSmall_locallyFiniteCoarseSpace_iff_finite {X : Type u} {B : Set X} :
    @CoarseSpace.IsSmall X (locallyFiniteCoarseSpace X) B ↔ B.Finite := by
  rw [@CoarseSpace.isSmall_def X (locallyFiniteCoarseSpace X),
    isControlled_locallyFiniteCoarseSpace_iff]
  refine ⟨fun h ↦ B.eq_empty_or_nonempty.elim (fun hBe ↦ hBe ▸ finite_empty)
    fun ⟨b₀, hb₀⟩ ↦ (h b₀).1.subset fun b hb ↦ ⟨b₀, mem_singleton b₀, hb₀, hb⟩,
    fun hB _ ↦ ⟨hB.subset fun _ ⟨_, _, hp⟩ ↦ hp.2, hB.subset fun _ ⟨_, _, hp⟩ ↦ hp.1⟩⟩

/-- In `locallyFiniteCoarseSpace X`, coarsely bounded subsets are precisely the finite subsets. -/
theorem isBounded_locallyFiniteCoarseSpace_iff_finite {X : Type u} {B : Set X} :
    @CoarseSpace.IsBounded X (locallyFiniteCoarseSpace X) B ↔ B.Finite :=
  (@CoarseSpace.isBounded_iff_isSmall X (locallyFiniteCoarseSpace X)
    (isConnected_locallyFiniteCoarseSpace X) B).trans isSmall_locallyFiniteCoarseSpace_iff_finite

/-- On any discrete topological space $X$, `locallyFiniteCoarseSpace X` is a proper compatible
coarse structure. -/
theorem isProperCoarseSpace_locallyFiniteCoarseSpace (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] :
    @CoarseSpace.IsProperCoarseSpace X _ (locallyFiniteCoarseSpace X) := by
  refine @CoarseSpace.IsProperCoarseSpace.mk X _ (locallyFiniteCoarseSpace X)
    ⟨SetRel.id, isOpen_discrete _, Subset.rfl,
      @CoarseSpace.isControlled_id X (locallyFiniteCoarseSpace X)⟩
    (Bornology.ext_iff_isBounded.mpr fun B ↦ ?_)
  rw [@CoarseSpace.isBounded_toBornology_iff X (locallyFiniteCoarseSpace X),
    isBounded_locallyFiniteCoarseSpace_iff_finite, Bornology.inCompact.isBounded_iff]
  exact ⟨fun hB ↦ ⟨B, hB.isCompact, Subset.rfl⟩,
    fun ⟨K, hK, hBK⟩ ↦ (finite_of_isCompact_discrete hK).subset hBK⟩

/-- Two subsets $A, B \subseteq X$ are asymptotically disjoint in `locallyFiniteCoarseSpace X` if
and only if at least one of $A$ or $B$ is finite. -/
theorem areAsymptoticallyDisjoint_locallyFiniteCoarseSpace_iff {X : Type u} {A B : Set X} :
    AreAsymptoticallyDisjoint (@asrOfCoarse X (locallyFiniteCoarseSpace X)) A B ↔
      A.Finite ∨ B.Finite := by
  let _ : CoarseSpace X := locallyFiniteCoarseSpace X
  have _ : CoarseSpace.IsConnected X := isConnected_locallyFiniteCoarseSpace X
  refine ⟨fun hdisj ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hboth; rcases hboth with ⟨hA_inf, hB_inf⟩
    have _ : Infinite A := Set.Infinite.to_subtype hA_inf
    have _ : Infinite B := Set.Infinite.to_subtype hB_inf
    let u : ℕ → X := fun n ↦ (Infinite.natEmbedding A n).1
    let v : ℕ → X := fun n ↦ (Infinite.natEmbedding B n).1
    have hu_inj : Function.Injective u :=
      Subtype.val_injective.comp (Infinite.natEmbedding A).injective
    have hv_inj : Function.Injective v :=
      Subtype.val_injective.comp (Infinite.natEmbedding B).injective
    have hL₁_sub : Set.range u ⊆ A := by rintro _ ⟨n, rfl⟩; exact (Infinite.natEmbedding A n).2
    have hL₂_sub : Set.range v ⊆ B := by rintro _ ⟨n, rfl⟩; exact (Infinite.natEmbedding B n).2
    have hunb_of_inj : ∀ {w : ℕ → X}, Function.Injective w →
        ¬ IsASRBounded (asrOfCoarse X) (Set.range w) := fun hw hb ↦
      infinite_range_of_injective hw
        (isBounded_locallyFiniteCoarseSpace_iff_finite.mp (isASRBounded_asrOfCoarse_iff.mp hb))
    let E₀ : SetRel X X := Set.range fun n : ℕ ↦ (u n, v n)
    have hE₀_ctrl : CoarseSpace.IsControlled E₀ := by
      refine isControlled_locallyFiniteCoarseSpace_iff.mpr fun x ↦
        ⟨Set.Subsingleton.finite ?_, Set.Subsingleton.finite ?_⟩
      · rintro _ ⟨_, hux₁, n₁, heq₁⟩ _ ⟨_, hux₂, n₂, heq₂⟩
        rw [mem_singleton_iff.mp hux₁] at heq₁; rw [mem_singleton_iff.mp hux₂] at heq₂
        have hn : n₁ = n₂ := hu_inj ((Prod.mk.inj heq₁).1.trans (Prod.mk.inj heq₂).1.symm)
        exact (Prod.mk.inj heq₁).2.symm.trans (hn ▸ (Prod.mk.inj heq₂).2)
      · rintro _ ⟨_, hvx₁, n₁, heq₁⟩ _ ⟨_, hvx₂, n₂, heq₂⟩
        change (u n₁, v n₁) = (_, _) at heq₁; change (u n₂, v n₂) = (_, _) at heq₂
        rw [mem_singleton_iff.mp hvx₁] at heq₁; rw [mem_singleton_iff.mp hvx₂] at heq₂
        have hn : n₁ = n₂ := hv_inj ((Prod.mk.inj heq₁).2.trans (Prod.mk.inj heq₂).2.symm)
        exact (Prod.mk.inj heq₁).1.symm.trans (hn ▸ (Prod.mk.inj heq₂).1)
    have hrel : (asrOfCoarse X).Rel (Set.range u) (Set.range v) :=
      asrOfCoarse_rel_iff.mpr ⟨E₀ ∪ E₀.inv, hE₀_ctrl.union hE₀_ctrl.inv,
        by rintro _ ⟨n, rfl⟩; exact ⟨v n, ⟨n, rfl⟩, Or.inr ⟨n, rfl⟩⟩,
        by rintro _ ⟨n, rfl⟩; exact ⟨u n, ⟨n, rfl⟩, Or.inl ⟨n, rfl⟩⟩⟩
    exact hdisj hL₁_sub hL₂_sub (hunb_of_inj hu_inj) (hunb_of_inj hv_inj) hrel
  · rcases h with hA | hB
    · exact AreAsymptoticallyDisjoint.of_isASRBounded_left
        (isASRBounded_asrOfCoarse_iff.mpr (isBounded_locallyFiniteCoarseSpace_iff_finite.mpr hA)) B
    · exact AreAsymptoticallyDisjoint.of_isASRBounded_right A
        (isASRBounded_asrOfCoarse_iff.mpr (isBounded_locallyFiniteCoarseSpace_iff_finite.mpr hB))

/-- For every type $X$, the asymptotic resemblance induced by `locallyFiniteCoarseSpace X` is
asymptotically normal. -/
theorem isAsymptoticallyNormal_locallyFiniteCoarseSpace (X : Type u) :
    IsAsymptoticallyNormal (@asrOfCoarse X (locallyFiniteCoarseSpace X)) := by
  refine isAsymptoticallyNormal_iff.mpr fun A B hAB ↦ ?_
  rcases areAsymptoticallyDisjoint_locallyFiniteCoarseSpace_iff.mp hAB with hA | hB
  · exact ⟨Set.univ, ∅, union_empty Set.univ,
      areAsymptoticallyDisjoint_locallyFiniteCoarseSpace_iff.mpr (Or.inr hA),
      areAsymptoticallyDisjoint_locallyFiniteCoarseSpace_iff.mpr (Or.inl finite_empty)⟩
  · exact ⟨∅, Set.univ, empty_union Set.univ,
      areAsymptoticallyDisjoint_locallyFiniteCoarseSpace_iff.mpr (Or.inl finite_empty),
      areAsymptoticallyDisjoint_locallyFiniteCoarseSpace_iff.mpr (Or.inr hB)⟩

/-- On `DiscreteReal` equipped with `locallyFiniteCoarseSpace DiscreteReal`, the Higson corona is a
subsingleton. -/
theorem subsingleton_higsonCorona_locallyFiniteCoarseSpace_discreteReal :
    (@CoarseSpace.higsonCorona DiscreteReal _
      (locallyFiniteCoarseSpace DiscreteReal)).Subsingleton := by
  have _ : NormalSpace DiscreteReal := normalSpace_discreteReal
  let _ : CoarseSpace DiscreteReal := locallyFiniteCoarseSpace DiscreteReal
  have _ : CoarseSpace.IsProperCoarseSpace DiscreteReal :=
    isProperCoarseSpace_locallyFiniteCoarseSpace DiscreteReal
  have _ : CoarseSpace.IsConnected DiscreteReal := isConnected_locallyFiniteCoarseSpace DiscreteReal
  have hnorm : IsAsymptoticallyNormal (asrOfCoarse DiscreteReal) :=
    isAsymptoticallyNormal_locallyFiniteCoarseSpace DiscreteReal
  intro χ₁ hχ₁ χ₂ hχ₂; by_contra hne
  let e := smirnovHomeomorphHigson DiscreteReal hnorm
  let 𝒞₁ := e.symm χ₁; let 𝒞₂ := e.symm χ₂
  have hsing₁ : ∀ x : DiscreteReal, {x} ∉ 𝒞₁.1 :=
    (smirnovHomeomorphHigson_mem_higsonCorona_iff DiscreteReal hnorm).mp
      ((e.apply_symm_apply χ₁) ▸ hχ₁)
  have hsing₂ : ∀ x : DiscreteReal, {x} ∉ 𝒞₂.1 :=
    (smirnovHomeomorphHigson_mem_higsonCorona_iff DiscreteReal hnorm).mp
      ((e.apply_symm_apply χ₂) ▸ hχ₂)
  obtain ⟨A, hA₁, B, hB₂, hnot_rel⟩ :=
    exists_not_rel_of_ne_smirnov (fun hEq : 𝒞₁ = 𝒞₂ ↦ hne (e.symm.injective hEq))
  have hdisj : AreAsymptoticallyDisjoint (asrOfCoarse DiscreteReal) A B := by
    rw [rel_asrProximity_iff, asrProximityRel_iff] at hnot_rel; push Not at hnot_rel
    exact hnot_rel.2
  rcases areAsymptoticallyDisjoint_locallyFiniteCoarseSpace_iff.mp hdisj with hAfin | hBfin
  · exact notMem_of_isCompact_closure_of_notMem_singleton
      (toTopologicalSpace_asrProximity_eq DiscreteReal hnorm).symm
      (isSeparatedProximity_asrProximity DiscreteReal hnorm)
      hsing₁ (by rw [(isClosed_discrete A).closure_eq]; exact hAfin.isCompact) hA₁
  · exact notMem_of_isCompact_closure_of_notMem_singleton
      (toTopologicalSpace_asrProximity_eq DiscreteReal hnorm).symm
      (isSeparatedProximity_asrProximity DiscreteReal hnorm)
      hsing₂ (by rw [(isClosed_discrete B).closure_eq]; exact hBfin.isCompact) hB₂

/-- On `DiscreteReal` equipped with `locallyFiniteCoarseSpace DiscreteReal`, the Higson corona is
nonempty. -/
theorem nonempty_higsonCorona_locallyFiniteCoarseSpace_discreteReal :
    (@CoarseSpace.higsonCorona DiscreteReal _
      (locallyFiniteCoarseSpace DiscreteReal)).Nonempty := by
  have _ : NormalSpace DiscreteReal := normalSpace_discreteReal
  let _ : CoarseSpace DiscreteReal := locallyFiniteCoarseSpace DiscreteReal
  have _ : CoarseSpace.IsProperCoarseSpace DiscreteReal :=
    isProperCoarseSpace_locallyFiniteCoarseSpace DiscreteReal
  have _ : CoarseSpace.IsConnected DiscreteReal := isConnected_locallyFiniteCoarseSpace DiscreteReal
  have hnorm : IsAsymptoticallyNormal (asrOfCoarse DiscreteReal) :=
    isAsymptoticallyNormal_locallyFiniteCoarseSpace DiscreteReal
  have _ : (CoarseSpace.cobounded DiscreteReal).NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    have hemp : (∅ : Set DiscreteReal) ∈ CoarseSpace.cobounded DiscreteReal :=
      Filter.empty_mem_iff_bot.mpr hbot
    rw [CoarseSpace.mem_cobounded_iff, compl_empty,
      isBounded_locallyFiniteCoarseSpace_iff_finite] at hemp
    exact infinite_univ hemp
  let 𝒰 : Ultrafilter DiscreteReal := Ultrafilter.of (CoarseSpace.cobounded DiscreteReal)
  let 𝒞₀ : SmirnovCompactification (asrProximity DiscreteReal hnorm) :=
    ⟨ultrafilterProximityCluster (asrProximity DiscreteReal hnorm) 𝒰,
      isProximityCluster_ultrafilterProximityCluster (asrProximity DiscreteReal hnorm) 𝒰⟩
  exact ⟨smirnovHomeomorphHigson DiscreteReal hnorm 𝒞₀,
    (smirnovHomeomorphHigson_mem_higsonCorona_iff DiscreteReal hnorm).mpr
      (singleton_notMem_ultrafilterProximityCluster_asrProximity DiscreteReal hnorm
        (Ultrafilter.of_le (CoarseSpace.cobounded DiscreteReal)))⟩

/-- Homeomorphism identifying the Higson compactification of `DiscreteReal` under
`locallyFiniteCoarseSpace DiscreteReal` with the one-point compactification
`OnePoint DiscreteReal`. -/
noncomputable def higsonLocallyFiniteHomeomorphOnePoint :
    @CoarseSpace.HigsonCompactification DiscreteReal _ (locallyFiniteCoarseSpace DiscreteReal) ≃ₜ
      OnePoint DiscreteReal := by
  let _ : CoarseSpace DiscreteReal := locallyFiniteCoarseSpace DiscreteReal
  have _ : CoarseSpace.IsProperCoarseSpace DiscreteReal :=
    isProperCoarseSpace_locallyFiniteCoarseSpace DiscreteReal
  let χ₀ : CoarseSpace.HigsonCompactification DiscreteReal :=
    Classical.choose nonempty_higsonCorona_locallyFiniteCoarseSpace_discreteReal
  have hχ₀ : χ₀ ∈ CoarseSpace.higsonCorona DiscreteReal :=
    Classical.choose_spec nonempty_higsonCorona_locallyFiniteCoarseSpace_discreteReal
  have hcor_eq : CoarseSpace.higsonCorona DiscreteReal = {χ₀} := Subset.antisymm
    (fun χ hχ ↦ mem_singleton_iff.mpr
      (subsingleton_higsonCorona_locallyFiniteCoarseSpace_discreteReal hχ hχ₀))
    (singleton_subset_iff.mpr hχ₀)
  have hrange : Set.range (CoarseSpace.higsonUnit (X := DiscreteReal)) = {χ₀}ᶜ := by
    rw [← CoarseSpace.compl_higsonCorona, hcor_eq]
  exact (OnePoint.equivOfIsEmbeddingOfRangeEq χ₀
    (CoarseSpace.higsonUnit (X := DiscreteReal)) CoarseSpace.isEmbedding_higsonUnit hrange).symm

@[simp, grind =] theorem higsonLocallyFiniteHomeomorphOnePoint_higsonUnit (x : DiscreteReal) :
    higsonLocallyFiniteHomeomorphOnePoint
      (@CoarseSpace.higsonUnit DiscreteReal _ (locallyFiniteCoarseSpace DiscreteReal) x) =
      OnePoint.some x := by
  unfold higsonLocallyFiniteHomeomorphOnePoint
  exact (Homeomorph.symm_apply_eq _).mpr
    (OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe _ _ _ _ x).symm

theorem higsonLocallyFiniteHomeomorphOnePoint_comp_higsonUnit :
    (higsonLocallyFiniteHomeomorphOnePoint :
      @CoarseSpace.HigsonCompactification DiscreteReal _
        (locallyFiniteCoarseSpace DiscreteReal) → OnePoint DiscreteReal) ∘
      @CoarseSpace.higsonUnit DiscreteReal _ (locallyFiniteCoarseSpace DiscreteReal) =
      OnePoint.some :=
  funext higsonLocallyFiniteHomeomorphOnePoint_higsonUnit

/-- On `DiscreteReal` equipped with `locallyFiniteCoarseSpace DiscreteReal`, the Higson topological
LS.R coincides with the one-point compactification topological LS.R. -/
theorem topologicalLSR_higsonUnit_locallyFiniteCoarseSpace_eq_onePoint :
    @topologicalLSR DiscreteReal
      (@CoarseSpace.HigsonCompactification DiscreteReal _ (locallyFiniteCoarseSpace DiscreteReal))
      (inferInstance : TopologicalSpace (WeakDual.characterSpace ℂ _))
      (@CoarseSpace.higsonUnit DiscreteReal _ (locallyFiniteCoarseSpace DiscreteReal)) =
      topologicalLSR (OnePoint.some : DiscreteReal → OnePoint DiscreteReal) :=
  topologicalLSR_comp_homeomorph higsonLocallyFiniteHomeomorphOnePoint
    higsonLocallyFiniteHomeomorphOnePoint_comp_higsonUnit

/-- On `DiscreteReal` equipped with `locallyFiniteCoarseSpace DiscreteReal`, `coarseLSR` is a
strict sub-resemblance of the Higson topological LS.R. -/
theorem coarseLSR_locallyFiniteCoarseSpace_lt_topologicalLSR_higsonUnit :
    @coarseLSR DiscreteReal (locallyFiniteCoarseSpace DiscreteReal) <
      @topologicalLSR DiscreteReal
        (@CoarseSpace.HigsonCompactification DiscreteReal _ (locallyFiniteCoarseSpace DiscreteReal))
        (inferInstance : TopologicalSpace (WeakDual.characterSpace ℂ _))
        (@CoarseSpace.higsonUnit DiscreteReal _ (locallyFiniteCoarseSpace DiscreteReal)) :=
  lt_of_le_of_ne
    (@coarseLSR_le_topologicalLSR_higsonUnit DiscreteReal _
      (locallyFiniteCoarseSpace DiscreteReal)
      (isProperCoarseSpace_locallyFiniteCoarseSpace DiscreteReal))
    fun heq ↦ topologicalLSR_onePoint_discreteReal_ne_coarseLSR
      (locallyFiniteCoarseSpace DiscreteReal)
      (topologicalLSR_higsonUnit_locallyFiniteCoarseSpace_eq_onePoint.symm.trans heq.symm)

/-- On `DiscreteReal` equipped with `locallyFiniteCoarseSpace DiscreteReal`, `tildeCoarseLSR` is a
strict sub-resemblance of the Higson topological LS.R. -/
theorem tildeCoarseLSR_locallyFiniteCoarseSpace_lt_topologicalLSR_higsonUnit :
    @tildeCoarseLSR DiscreteReal (locallyFiniteCoarseSpace DiscreteReal) <
      @topologicalLSR DiscreteReal
        (@CoarseSpace.HigsonCompactification DiscreteReal _ (locallyFiniteCoarseSpace DiscreteReal))
        (inferInstance : TopologicalSpace (WeakDual.characterSpace ℂ _))
        (@CoarseSpace.higsonUnit DiscreteReal _ (locallyFiniteCoarseSpace DiscreteReal)) :=
  lt_of_le_of_ne
    (@tildeCoarseLSR_le_topologicalLSR_higsonUnit DiscreteReal _
      (locallyFiniteCoarseSpace DiscreteReal)
      (isProperCoarseSpace_locallyFiniteCoarseSpace DiscreteReal))
    fun heq ↦ topologicalLSR_onePoint_discreteReal_ne_tildeCoarseLSR
      (locallyFiniteCoarseSpace DiscreteReal)
      (topologicalLSR_higsonUnit_locallyFiniteCoarseSpace_eq_onePoint.symm.trans heq.symm)

/-- On `DiscreteReal` equipped with `locallyFiniteCoarseSpace DiscreteReal`, `coarseLSR` is
strictly finer than `tildeCoarseLSR`. -/
theorem coarseLSR_locallyFiniteCoarseSpace_lt_tildeCoarseLSR :
    @coarseLSR DiscreteReal (locallyFiniteCoarseSpace DiscreteReal) <
      @tildeCoarseLSR DiscreteReal (locallyFiniteCoarseSpace DiscreteReal) :=
  lt_of_le_of_ne (@coarseLSR_le_tildeCoarseLSR DiscreteReal (locallyFiniteCoarseSpace DiscreteReal))
    fun heq ↦ infinite_univ (isBounded_locallyFiniteCoarseSpace_iff_finite.mp
      ((@tildeCoarseLSR_eq_coarseLSR_iff_isBounded_univ DiscreteReal _
        (locallyFiniteCoarseSpace DiscreteReal)
        (isConnected_locallyFiniteCoarseSpace DiscreteReal)).mp heq.symm))

end DiscreteRealExamples

end Papers.arxiv_2301_09092
