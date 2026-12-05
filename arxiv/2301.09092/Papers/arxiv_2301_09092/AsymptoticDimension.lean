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

public import PaperLib.Topology.Coarse.AsymptoticDimension
public import Papers.arxiv_2301_09092.TopologicalLSR

/-!
# Asymptotic Dimension of Large Scale Resemblance Spaces

This module formalizes Section 5 (`\label{s4}`) of Shahab Kalantari, *"A concept for resemblance
in large scale geometry"* (`arXiv:2301.09092v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.09092».transversalFamily`,
  `Papers.«arxiv-2301.09092».IsLSRUniformlyBounded`,
  `Papers.«arxiv-2301.09092».IsLSRUniformlyBounded.isLSRBounded`,
  `Papers.«arxiv-2301.09092».isLSRUniformlyBounded_metricLSR_iff`,
  `Papers.«arxiv-2301.09092».isLSRUniformlyBounded_metricLSR_iff_ediam`,
  `Papers.«arxiv-2301.09092».isLSRUniformlyBounded_coarseLSR_of_isControlled_tensorRel`:
  transversal families $\mathcal{A}_{\mathcal{V}}$, uniform boundedness in LS.R spaces, boundedness
  of individual members, and metric-diameter / coarse-entourage characterizations.
- `Papers.«arxiv-2301.09092».HasLSRAsymptoticDimLE`,
  `Papers.«arxiv-2301.09092».lsrAsymptoticDim`,
  `Papers.«arxiv-2301.09092».HasCoarseCoverAsymptoticDimLE`,
  `Papers.«arxiv-2301.09092».coarseCoverAsymptoticDim`,
  `Papers.«arxiv-2301.09092».hasCoarseCoverAsymptoticDimLE_of_hasAsymptoticDimLE`,
  `Papers.«arxiv-2301.09092».coarseCoverAsymptoticDim_le_asymptoticDim`,
  `Papers.«arxiv-2301.09092».lsrAsymptoticDim_metricLSR_le_asymptoticDim`,
  `Papers.«arxiv-2301.09092».hasLSRAsymptoticDimLE_metricLSR_iff`,
  `Papers.«arxiv-2301.09092».lsrAsymptoticDim_metricLSR_eq_asrAsymptoticDim`:
  cover-refinement asymptotic dimension $\mathrm{asdim}_{\mathfrak{C}} X$ valued in `WithTop ℕ`,
  coarse cover-refinement asymptotic dimension (§2.2, line 143), comparison with
  `CoarseSpace.HasAsymptoticDimLE` / `CoarseSpace.asymptoticDim`, and agreement with metric and
  AS.R asymptotic dimension on pseudometric spaces.
- `Papers.«arxiv-2301.09092».subspaceLSR`,
  `Papers.«arxiv-2301.09092».HasLSRAsymptoticDimLE.subspace`,
  `Papers.«arxiv-2301.09092».lsrAsymptoticDim_subspaceLSR_le`,
  `Papers.«arxiv-2301.09092».HasLSRAsymptoticDimLE.of_isLSREquiv`,
  `Papers.«arxiv-2301.09092».lsrAsymptoticDim_eq_of_isLSREquiv`,
  `Papers.«arxiv-2301.09092».lsrAsymptoticDim_eq_of_areLSREquivalent`:
  subspace LS.R $\mathfrak{C}|_Y$, monotonicity of asymptotic dimension on subspaces, and
  invariance under large scale equivalences.
- `Papers.«arxiv-2301.09092».hasLSRAsymptoticDimLE_one_onePoint_nat`,
  `Papers.«arxiv-2301.09092».not_hasLSRAsymptoticDimLE_zero_onePoint_nat`,
  `Papers.«arxiv-2301.09092».lsrAsymptoticDim_onePoint_nat`:
  calculation $\mathrm{asdim}_{\mathfrak{C}_Y} \mathbb{N} = 1$ for the topological LS.R induced on
  discrete $\mathbb{N}$ by its one-point compactification $Y = \mathrm{OnePoint}\,\mathbb{N}$.

## Source correspondence

- `main.tex`, `\label{s4}` (§5, lines 354–408) & §2.2 (line 143):
  - `\label{unif}` (355–359): `transversalFamily`, `IsLSRUniformlyBounded`.
  - `\label{ub}` (360–365): `IsLSRUniformlyBounded.isLSRBounded`.
  - `\label{haus}` (366–372): `exists_dist_le_of_forall_hausdorffEDist_lt_top` (imported from
    `AsymptoticResemblance.lean`).
  - Metric uniform-boundedness proposition (373–378): `isLSRUniformlyBounded_metricLSR_iff`,
    `isLSRUniformlyBounded_metricLSR_iff_ediam`,
    `isLSRUniformlyBounded_coarseLSR_of_isControlled_tensorRel`.
  - Cover refinement, multiplicity, coarse and LS.R asymptotic dimension (143, 379–382):
    `HasCoarseCoverAsymptoticDimLE`, `coarseCoverAsymptoticDim`,
    `hasMetricCoverAsymptoticDimLE_iff_hasCoarseCoverAsymptoticDimLE`,
    `hasCoarseCoverAsymptoticDimLE_of_hasAsymptoticDimLE`, `HasLSRAsymptoticDimLE`,
    `lsrAsymptoticDim`, `coarseCoverAsymptoticDim_le_asymptoticDim`,
    `lsrAsymptoticDim_metricLSR_le_asymptoticDim`,
    `hasLSRAsymptoticDimLE_metricLSR_iff`, `lsrAsymptoticDim_metricLSR_eq_asrAsymptoticDim`.
  - Subspace LS.R and `\label{subs}` (383–398): `subspaceLSR`, `HasLSRAsymptoticDimLE.subspace`,
    `lsrAsymptoticDim_subspaceLSR_le`.
  - Large scale equivalence invariance theorem (399–405): `HasLSRAsymptoticDimLE.of_isLSREquiv`,
    `lsrAsymptoticDim_eq_of_isLSREquiv`, `lsrAsymptoticDim_eq_of_areLSREquivalent`.
  - One-point compactification of discrete $\mathbb{N}$ example (406–408):
    `hasLSRAsymptoticDimLE_one_onePoint_nat`, `not_hasLSRAsymptoticDimLE_zero_onePoint_nat`,
    `lsrAsymptoticDim_onePoint_nat`.
-/

@[expose] public section

namespace Papers.arxiv_2301_09092

open Set Function
open scoped SetRel ENNReal

universe u v

/-! ### 1. Transversal families and uniform boundedness in LS.R spaces -/

section UniformBoundedness

/-- The **transversal family** $\mathcal{A}_{\mathcal{V}}$ of a collection $\mathcal{V}$ of subsets
of $X$, consisting of all subsets $A \subseteq \bigcup \mathcal{V}$ that meet every member
$U \in \mathcal{V}$. -/
def transversalFamily {X : Type*} (𝒱 : Set (Set X)) : Set (Set X) :=
  {A : Set X | A ⊆ ⋃₀ 𝒱 ∧ ∀ U ∈ 𝒱, (A ∩ U).Nonempty}

theorem transversalFamily_def {X : Type*} (𝒱 : Set (Set X)) :
    transversalFamily 𝒱 = {A : Set X | A ⊆ ⋃₀ 𝒱 ∧ ∀ U ∈ 𝒱, (A ∩ U).Nonempty} := rfl

@[simp, grind =] theorem mem_transversalFamily_iff {X : Type*} {𝒱 : Set (Set X)} {A : Set X} :
    A ∈ transversalFamily 𝒱 ↔ A ⊆ ⋃₀ 𝒱 ∧ ∀ U ∈ 𝒱, (A ∩ U).Nonempty := Iff.rfl

/-- The transversal family of the empty collection $\emptyset$ is $\{\emptyset\}$. -/
theorem transversalFamily_empty (X : Type*) :
    transversalFamily (∅ : Set (Set X)) = {∅} := by
  ext A
  simp only [mem_transversalFamily_iff, sUnion_empty, subset_empty_iff, mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, and_true, mem_singleton_iff]

/-- The transversal family of a singleton collection $\{U\}$ consists of all nonempty subsets of
$U$ (and is empty when $U = \emptyset$). -/
theorem transversalFamily_singleton {X : Type*} (U : Set X) :
    transversalFamily ({U} : Set (Set X)) = {A : Set X | A ⊆ U ∧ A.Nonempty} := by
  ext A
  simp only [mem_transversalFamily_iff, sUnion_singleton, mem_singleton_iff, forall_eq,
    mem_ofPred_eq]
  exact ⟨fun ⟨hsub, hne⟩ ↦ ⟨hsub, hne.mono inter_subset_left⟩,
    fun ⟨hsub, hne⟩ ↦ ⟨hsub, by rwa [inter_eq_left.mpr hsub]⟩⟩

/-- If $\emptyset \in \mathcal{V}$, then `transversalFamily 𝒱 = ∅`. -/
theorem transversalFamily_eq_empty_of_empty_mem {X : Type*} {𝒱 : Set (Set X)}
    (h : (∅ : Set X) ∈ 𝒱) : transversalFamily 𝒱 = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
    rcases (mem_transversalFamily_iff.mp hA).2 ∅ h with ⟨x, _, hx⟩
    exact hx

/-- Whenever $\emptyset \notin \mathcal{V}$, the union $\bigcup \mathcal{V}$ itself belongs to
`transversalFamily 𝒱`. -/
theorem sUnion_mem_transversalFamily_of_empty_notMem {X : Type*} {𝒱 : Set (Set X)}
    (h : (∅ : Set X) ∉ 𝒱) : ⋃₀ 𝒱 ∈ transversalFamily 𝒱 := by
  refine mem_transversalFamily_iff.mpr ⟨Subset.rfl, fun U hU ↦ ?_⟩
  rw [inter_eq_right.mpr (subset_sUnion_of_mem hU)]
  exact nonempty_iff_ne_empty.mpr fun hUe ↦ h (hUe ▸ hU)

/-- `transversalFamily 𝒱` is empty if and only if $\emptyset \in \mathcal{V}$. -/
theorem transversalFamily_eq_empty_iff {X : Type*} {𝒱 : Set (Set X)} :
    transversalFamily 𝒱 = ∅ ↔ (∅ : Set X) ∈ 𝒱 :=
  ⟨fun heq ↦ by_contra fun hnot ↦
      eq_empty_iff_forall_notMem.mp heq (⋃₀ 𝒱)
        (sUnion_mem_transversalFamily_of_empty_notMem hnot),
    transversalFamily_eq_empty_of_empty_mem⟩

private lemma subset_image_tensorRel_of_mem_transversalFamily {X : Type*}
    {𝒰 𝒱 : Set (Set X)} (h𝒱 : 𝒱 ⊆ 𝒰) {A B : Set X}
    (hA : A ∈ transversalFamily 𝒱) (hB : B ∈ transversalFamily 𝒱) :
    A ⊆ (tensorRel 𝒰).image B := by
  intro a ha
  rcases mem_sUnion.mp ((mem_transversalFamily_iff.mp hA).1 ha) with ⟨U, hU𝒱, haU⟩
  rcases (mem_transversalFamily_iff.mp hB).2 U hU𝒱 with ⟨b, hbB, hbU⟩
  exact mem_image_tensorRel_iff.mpr ⟨b, hbB, U, h𝒱 hU𝒱, hbU, haU⟩

/-- A family $\mathcal{U}$ of subsets of $X$ is **uniformly bounded** in the LS.R space
$(X, \mathfrak{C})$ if `transversalFamily 𝒱 ∈ ℭ` for every nonempty subfamily
$\mathcal{V} \subseteq \mathcal{U}$. -/
def IsLSRUniformlyBounded {X : Type*} (ℭ : LargeScaleResemblance X) (𝒰 : Set (Set X)) : Prop :=
  ∀ ⦃𝒱 : Set (Set X)⦄, 𝒱 ⊆ 𝒰 → 𝒱.Nonempty → transversalFamily 𝒱 ∈ ℭ

theorem isLSRUniformlyBounded_def {X : Type*} (ℭ : LargeScaleResemblance X) (𝒰 : Set (Set X)) :
    IsLSRUniformlyBounded ℭ 𝒰 ↔
      ∀ ⦃𝒱 : Set (Set X)⦄, 𝒱 ⊆ 𝒰 → 𝒱.Nonempty → transversalFamily 𝒱 ∈ ℭ := Iff.rfl

@[simp, grind =] theorem isLSRUniformlyBounded_iff {X : Type*} {ℭ : LargeScaleResemblance X}
    {𝒰 : Set (Set X)} :
    IsLSRUniformlyBounded ℭ 𝒰 ↔
      ∀ ⦃𝒱 : Set (Set X)⦄, 𝒱 ⊆ 𝒰 → 𝒱.Nonempty → transversalFamily 𝒱 ∈ ℭ := Iff.rfl

/-- Subfamilies of uniformly bounded families are uniformly bounded. -/
theorem IsLSRUniformlyBounded.mono {X : Type*} {ℭ : LargeScaleResemblance X}
    {𝒰 𝒱 : Set (Set X)} (h𝒱 : IsLSRUniformlyBounded ℭ 𝒱) (h : 𝒰 ⊆ 𝒱) :
    IsLSRUniformlyBounded ℭ 𝒰 :=
  fun _ hsub hne ↦ h𝒱 (hsub.trans h) hne

/-- Monotonicity of `IsLSRUniformlyBounded` along inclusion of LS.R structures. -/
theorem IsLSRUniformlyBounded.mono_lsr {X : Type*} {ℭ₁ ℭ₂ : LargeScaleResemblance X}
    (hle : ℭ₁ ≤ ℭ₂) {𝒰 : Set (Set X)} (h𝒰 : IsLSRUniformlyBounded ℭ₁ 𝒰) :
    IsLSRUniformlyBounded ℭ₂ 𝒰 :=
  fun _ hsub hne ↦ LargeScaleResemblance.le_iff.mp hle (h𝒰 hsub hne)

/-- The empty family $\emptyset$ is uniformly bounded in every LS.R space. -/
@[grind .] theorem isLSRUniformlyBounded_empty {X : Type*} (ℭ : LargeScaleResemblance X) :
    IsLSRUniformlyBounded ℭ ∅ :=
  fun _ hsub ⟨_, hU⟩ ↦ False.elim (hsub hU)

/-- The family of all singletons $\{\{x\} \mid x \in X\}$ is uniformly bounded in every LS.R space,
because every subfamily $\mathcal{V}$ of singletons satisfies
`transversalFamily 𝒱 = {⋃₀ 𝒱} ∈ ℭ`. -/
@[grind .] theorem isLSRUniformlyBounded_singletons {X : Type*} (ℭ : LargeScaleResemblance X) :
    IsLSRUniformlyBounded ℭ (Set.range fun x : X ↦ ({x} : Set X)) := by
  intro 𝒱 h𝒱 _
  have heq : transversalFamily 𝒱 = {⋃₀ 𝒱} := by
    ext A
    simp only [mem_transversalFamily_iff, mem_singleton_iff]
    refine ⟨fun ⟨hA_sub, hA_meet⟩ ↦ Subset.antisymm hA_sub fun x hx ↦ ?_, fun hA ↦ ?_⟩
    · rcases mem_sUnion.mp hx with ⟨U, hU𝒱, hxU⟩
      rcases h𝒱 hU𝒱 with ⟨y, rfl⟩
      have hxy : x = y := mem_singleton_iff.mp hxU
      rcases hA_meet {y} hU𝒱 with ⟨z, hzA, hzy⟩
      exact hxy.trans (mem_singleton_iff.mp hzy).symm ▸ hzA
    · subst hA
      refine ⟨Subset.rfl, fun U hU𝒱 ↦ ?_⟩
      rcases h𝒱 hU𝒱 with ⟨x, rfl⟩
      exact ⟨x, mem_sUnion_of_mem (mem_singleton x) hU𝒱, mem_singleton x⟩
  rw [heq]
  exact ℭ.singleton_mem (⋃₀ 𝒱)

/-- Every member of a uniformly bounded family in an LS.R space is bounded. -/
theorem IsLSRUniformlyBounded.isLSRBounded {X : Type*} {ℭ : LargeScaleResemblance X}
    {𝒰 : Set (Set X)} (h𝒰 : IsLSRUniformlyBounded ℭ 𝒰) {U : Set X} (hU : U ∈ 𝒰) :
    IsLSRBounded ℭ U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact isLSRBounded_empty ℭ
  · have hmem : transversalFamily ({U} : Set (Set X)) ∈ ℭ :=
      h𝒰 (singleton_subset_iff.mpr hU) (singleton_nonempty U)
    rw [transversalFamily_singleton] at hmem
    refine isLSRBounded_iff.mpr (Or.inr ⟨x, ℭ.subset_mem hmem ?_⟩)
    refine insert_subset_iff.mpr ⟨⟨Subset.rfl, ⟨x, hx⟩⟩, singleton_subset_iff.mpr ?_⟩
    exact ⟨singleton_subset_iff.mpr hx, singleton_nonempty x⟩

/-- If the diagonal-square relation `tensorRel 𝒰` is controlled in a coarse space $X$, then
$\mathcal{U}$ is uniformly bounded in `coarseLSR X`. -/
theorem isLSRUniformlyBounded_coarseLSR_of_isControlled_tensorRel {X : Type*} [CoarseSpace X]
    {𝒰 : Set (Set X)} (h : CoarseSpace.IsControlled (tensorRel 𝒰)) :
    IsLSRUniformlyBounded (coarseLSR X) 𝒰 :=
  fun _ hsub _ ↦ mem_coarseLSR_iff.mpr
    ⟨tensorRel 𝒰, h, fun _ hA _ hB ↦ subset_image_tensorRel_of_mem_transversalFamily hsub hA hB⟩

/-- Every AS.R uniformly bounded family in $(X, \Lambda)$ is LS.R uniformly bounded in
`tildeAsrLSR Λ`. -/
theorem IsASRUniformlyBounded.isLSRUniformlyBounded_tildeAsrLSR {X : Type*}
    {Λ : AsymptoticResemblance X} {𝒰 : Set (Set X)} (h𝒰 : IsASRUniformlyBounded Λ 𝒰) :
    IsLSRUniformlyBounded (tildeAsrLSR Λ) 𝒰 :=
  fun _ hsub _ ↦ mem_tildeAsrLSR_iff.mpr
    ⟨𝒰, h𝒰, fun _ hA _ hB ↦ subset_image_tensorRel_of_mem_transversalFamily hsub hA hB⟩

/-- Every AS.R uniformly bounded family in $(X, \Lambda)$ is LS.R uniformly bounded in
`asrLSR Λ`. -/
theorem IsASRUniformlyBounded.isLSRUniformlyBounded_asrLSR {X : Type*}
    {Λ : AsymptoticResemblance X} {𝒰 : Set (Set X)} (h𝒰 : IsASRUniformlyBounded Λ 𝒰) :
    IsLSRUniformlyBounded (asrLSR Λ) 𝒰 :=
  h𝒰.isLSRUniformlyBounded_tildeAsrLSR.mono_lsr (tildeAsrLSR_le_asrLSR Λ)

/-- On any pseudometric space $(X, d)$, a family $\mathcal{U}$ of subsets of $X$ is uniformly
bounded in `metricLSR X` if and only if there exists $R > 0$ bounding the pairwise distances within
each $U \in \mathcal{U}$. -/
theorem isLSRUniformlyBounded_metricLSR_iff {X : Type*} [PseudoMetricSpace X]
    {𝒰 : Set (Set X)} :
    IsLSRUniformlyBounded (metricLSR X) 𝒰 ↔
      ∃ R > (0 : ℝ), ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ R := by
  refine ⟨fun h𝒰 ↦ ?_, fun ⟨R, hR₀, hR⟩ 𝒱 h𝒱 _ ↦ ?_⟩
  · classical
    by_contra! hunb
    choose U hU_mem a ha_mem b hb_mem hab_gt using fun n : ℕ ↦
      hunb ((n : ℝ) + 1) (by positivity)
    have hI : ∀ I : Set ℕ, Metric.hausdorffEDist (a '' I) (b '' I) < ⊤ := fun I ↦ by
      rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
      · simp only [image_empty, Metric.hausdorffEDist_self, ENNReal.zero_lt_top]
      · have hmem : transversalFamily (U '' I) ∈ metricLSR X :=
          h𝒰 (by rintro _ ⟨i, _, rfl⟩; exact hU_mem i) ⟨U i₀, i₀, hi₀, rfl⟩
        have htrans : ∀ {f : ℕ → X}, (∀ n : ℕ, f n ∈ U n) → f '' I ∈ transversalFamily (U '' I) :=
          fun {f} hf ↦ mem_transversalFamily_iff.mpr
            ⟨by rintro _ ⟨i, hi, rfl⟩; exact mem_sUnion_of_mem (hf i) ⟨i, hi, rfl⟩,
             by rintro _ ⟨i, hi, rfl⟩; exact ⟨f i, ⟨i, hi, rfl⟩, hf i⟩⟩
        rcases mem_metricLSR_iff.mp hmem with ⟨k, _, hk⟩
        exact (hk (a '' I) (htrans ha_mem) (b '' I) (htrans hb_mem)).trans_lt
          ENNReal.ofReal_lt_top
    obtain ⟨R, _, hR⟩ := exists_dist_le_of_forall_hausdorffEDist_lt_top hI
    linarith [hab_gt ⌈R⌉₊, hR ⌈R⌉₊, Nat.le_ceil R]
  · refine mem_metricLSR_iff.mpr ⟨R, hR₀, fun A hA B hB ↦
      Metric.hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal R) ?_ ?_⟩
    · intro a ha
      rcases mem_sUnion.mp ((mem_transversalFamily_iff.mp hA).1 ha) with ⟨U, hU𝒱, haU⟩
      rcases (mem_transversalFamily_iff.mp hB).2 U hU𝒱 with ⟨b, hbB, hbU⟩
      exact ⟨b, hbB, edist_dist a b ▸ ENNReal.ofReal_le_ofReal (hR U (h𝒱 hU𝒱) a haU b hbU)⟩
    · intro b hb
      rcases mem_sUnion.mp ((mem_transversalFamily_iff.mp hB).1 hb) with ⟨U, hU𝒱, hbU⟩
      rcases (mem_transversalFamily_iff.mp hA).2 U hU𝒱 with ⟨a, haA, haU⟩
      exact ⟨a, haA, edist_dist b a ▸ ENNReal.ofReal_le_ofReal (hR U (h𝒱 hU𝒱) b hbU a haU)⟩

/-- Extended-diameter reformulation of metric LS.R uniform boundedness: `IsLSRUniformlyBounded
(metricLSR X) 𝒰` holds iff there exists $R > 0$ such that $\mathrm{ediam}(U) \le R$ for every
$U \in \mathcal{U}$. -/
theorem isLSRUniformlyBounded_metricLSR_iff_ediam {X : Type*} [PseudoMetricSpace X]
    {𝒰 : Set (Set X)} :
    IsLSRUniformlyBounded (metricLSR X) 𝒰 ↔
      ∃ R > (0 : ℝ), ∀ U ∈ 𝒰, Metric.ediam U ≤ ENNReal.ofReal R := by
  rw [isLSRUniformlyBounded_metricLSR_iff]
  refine exists_congr fun R ↦ and_congr_right fun hR₀ ↦ forall₂_congr fun U _ ↦ ?_
  rw [Metric.ediam_le_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hR₀.le]

/-- Agreement of LS.R uniform boundedness in `metricLSR X` and AS.R uniform boundedness in
`asrOfMetric X`. -/
theorem isLSRUniformlyBounded_metricLSR_iff_isASRUniformlyBounded {X : Type*}
    [PseudoMetricSpace X] {𝒰 : Set (Set X)} :
    IsLSRUniformlyBounded (metricLSR X) 𝒰 ↔ IsASRUniformlyBounded (asrOfMetric X) 𝒰 :=
  isLSRUniformlyBounded_metricLSR_iff.trans isASRUniformlyBounded_asrOfMetric_iff.symm

end UniformBoundedness

/-! ### 2. Asymptotic dimension of LS.R spaces, subspaces, and equivalence invariance -/

section AsymptoticDimensionAndInvariance

/-- An LS.R space $(X, \mathfrak{C})$ has **asymptotic dimension at most $n$** if every uniformly
bounded cover $\mathcal{U}$ of $X$ refines a uniformly bounded cover $\mathcal{V}$ of $X$ whose
multiplicity is at most $n + 1$. -/
def HasLSRAsymptoticDimLE {X : Type*} (ℭ : LargeScaleResemblance X) (n : ℕ) : Prop :=
  ∀ ⦃𝒰 : Set (Set X)⦄, IsCover 𝒰 → IsLSRUniformlyBounded ℭ 𝒰 →
    ∃ 𝒱 : Set (Set X),
      IsCover 𝒱 ∧ IsLSRUniformlyBounded ℭ 𝒱 ∧ Refines 𝒰 𝒱 ∧ HasMultiplicityLE (n + 1) 𝒱

theorem hasLSRAsymptoticDimLE_def {X : Type*} (ℭ : LargeScaleResemblance X) (n : ℕ) :
    HasLSRAsymptoticDimLE ℭ n ↔
      ∀ ⦃𝒰 : Set (Set X)⦄, IsCover 𝒰 → IsLSRUniformlyBounded ℭ 𝒰 →
        ∃ 𝒱 : Set (Set X),
          IsCover 𝒱 ∧ IsLSRUniformlyBounded ℭ 𝒱 ∧ Refines 𝒰 𝒱 ∧ HasMultiplicityLE (n + 1) 𝒱 :=
  Iff.rfl

@[simp, grind =] theorem hasLSRAsymptoticDimLE_iff {X : Type*} {ℭ : LargeScaleResemblance X}
    {n : ℕ} :
    HasLSRAsymptoticDimLE ℭ n ↔
      ∀ ⦃𝒰 : Set (Set X)⦄, IsCover 𝒰 → IsLSRUniformlyBounded ℭ 𝒰 →
        ∃ 𝒱 : Set (Set X),
          IsCover 𝒱 ∧ IsLSRUniformlyBounded ℭ 𝒱 ∧ Refines 𝒰 𝒱 ∧ HasMultiplicityLE (n + 1) 𝒱 :=
  Iff.rfl

/-- Monotonicity of `HasLSRAsymptoticDimLE` in the dimension bound $n$. -/
theorem HasLSRAsymptoticDimLE.mono_nat {X : Type*} {ℭ : LargeScaleResemblance X} {m n : ℕ}
    (h : HasLSRAsymptoticDimLE ℭ m) (hmn : m ≤ n) : HasLSRAsymptoticDimLE ℭ n :=
  fun _ hcov hub ↦
    let ⟨𝒱, h𝒱cov, h𝒱ub, href, hmult⟩ := h hcov hub
    ⟨𝒱, h𝒱cov, h𝒱ub, href, hmult.mono_nat (Nat.add_le_add_right hmn 1)⟩

/-- For the top LS.R structure `⊤`, the space has asymptotic dimension at most `0`. -/
theorem hasLSRAsymptoticDimLE_top (X : Type*) :
    HasLSRAsymptoticDimLE (⊤ : LargeScaleResemblance X) 0 := by
  intro 𝒰 _ _
  refine ⟨{Set.univ}, isCover_iff.mpr (sUnion_singleton Set.univ),
    fun _ _ _ ↦ LargeScaleResemblance.mem_top _,
    refines_iff.mpr fun U _ ↦ ⟨Set.univ, mem_singleton _, subset_univ U⟩,
    hasMultiplicityLE_iff.mpr fun x ↦ ?_⟩
  have hsub : {V ∈ ({Set.univ} : Set (Set X)) | x ∈ V} ⊆ {Set.univ} := sep_subset _ _
  exact (Set.encard_le_encard hsub).trans (by simp)

/-- The `WithTop ℕ`-valued **asymptotic dimension** $\mathrm{asdim}_{\mathfrak{C}} X$ of an LS.R
space $(X, \mathfrak{C})$, equal to `⊤` when no finite bound exists. -/
noncomputable def lsrAsymptoticDim {X : Type*} (ℭ : LargeScaleResemblance X) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | HasLSRAsymptoticDimLE ℭ n})

theorem lsrAsymptoticDim_def {X : Type*} (ℭ : LargeScaleResemblance X) :
    lsrAsymptoticDim ℭ =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | HasLSRAsymptoticDimLE ℭ n}) := rfl

/-- Order characterization: `lsrAsymptoticDim ℭ ≤ (n : WithTop ℕ)` iff
`HasLSRAsymptoticDimLE ℭ n`. -/
@[simp, grind =] theorem lsrAsymptoticDim_le_natCast_iff {X : Type*}
    {ℭ : LargeScaleResemblance X} {n : ℕ} :
    lsrAsymptoticDim ℭ ≤ (n : WithTop ℕ) ↔ HasLSRAsymptoticDimLE ℭ n := by
  rw [lsrAsymptoticDim_def]
  refine ⟨fun hle ↦ ?_, fun hn ↦ sInf_le ⟨n, hn, rfl⟩⟩
  by_contra hnot
  have hge : ((n + 1 : ℕ) : WithTop ℕ) ≤
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {m : ℕ | HasLSRAsymptoticDimLE ℭ m}) := le_sInf <| by
    rintro _ ⟨m, hm, rfl⟩
    exact WithTop.coe_le_coe.mpr
      (Nat.succ_le_of_lt (lt_of_not_ge fun hmn ↦ hnot (hm.mono_nat hmn)))
  exact Nat.not_succ_le_self n (WithTop.coe_le_coe.mp (hge.trans hle))

/-- Exact finite-value characterization: `lsrAsymptoticDim ℭ = (n : WithTop ℕ)` iff
`HasLSRAsymptoticDimLE ℭ n` and `¬ HasLSRAsymptoticDimLE ℭ m` for every `m < n`. -/
theorem lsrAsymptoticDim_eq_natCast_iff {X : Type*} {ℭ : LargeScaleResemblance X} {n : ℕ} :
    lsrAsymptoticDim ℭ = (n : WithTop ℕ) ↔
      HasLSRAsymptoticDimLE ℭ n ∧ ∀ m < n, ¬ HasLSRAsymptoticDimLE ℭ m := by
  rw [le_antisymm_iff, lsrAsymptoticDim_le_natCast_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [lsrAsymptoticDim_def, le_sInf_iff]
  constructor
  · intro h m hmn hm
    exact not_le_of_gt hmn (WithTop.coe_le_coe.mp (h (m : WithTop ℕ) ⟨m, hm, rfl⟩))
  · rintro h _ ⟨m, hm, rfl⟩
    exact WithTop.coe_le_coe.mpr (not_lt.mp fun hmn ↦ h m hmn hm)

/-- Zero asymptotic dimension characterization: `lsrAsymptoticDim ℭ = 0` iff
`HasLSRAsymptoticDimLE ℭ 0`. -/
theorem lsrAsymptoticDim_eq_zero_iff {X : Type*} {ℭ : LargeScaleResemblance X} :
    lsrAsymptoticDim ℭ = 0 ↔ HasLSRAsymptoticDimLE ℭ 0 := by
  simpa using lsrAsymptoticDim_eq_natCast_iff (ℭ := ℭ) (n := 0)

/-- Successor asymptotic dimension characterization: `lsrAsymptoticDim ℭ = n + 1` iff
`HasLSRAsymptoticDimLE ℭ (n + 1)` and `¬ HasLSRAsymptoticDimLE ℭ n`. -/
theorem lsrAsymptoticDim_eq_succ_iff {X : Type*} {ℭ : LargeScaleResemblance X} {n : ℕ} :
    lsrAsymptoticDim ℭ = ((n + 1 : ℕ) : WithTop ℕ) ↔
      HasLSRAsymptoticDimLE ℭ (n + 1) ∧ ¬ HasLSRAsymptoticDimLE ℭ n := by
  rw [lsrAsymptoticDim_eq_natCast_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ h n (Nat.lt_succ_self n),
     fun hn m hm hdim ↦ hn (hdim.mono_nat (Nat.lt_succ_iff.mp hm))⟩

/-- Infinite asymptotic dimension characterization: `lsrAsymptoticDim ℭ = ⊤` iff
`HasLSRAsymptoticDimLE ℭ n` fails for every `n : ℕ`. -/
@[simp, grind =] theorem lsrAsymptoticDim_eq_top_iff {X : Type*} {ℭ : LargeScaleResemblance X} :
    lsrAsymptoticDim ℭ = ⊤ ↔ ∀ n : ℕ, ¬ HasLSRAsymptoticDimLE ℭ n := by
  refine ⟨fun htop n hn ↦ ?_, fun hall ↦ ?_⟩
  · have hle : (⊤ : WithTop ℕ) ≤ (n : WithTop ℕ) :=
      htop ▸ lsrAsymptoticDim_le_natCast_iff.mpr hn
    exact WithTop.coe_ne_top (top_le_iff.mp hle)
  · rw [lsrAsymptoticDim_def]
    have hemp : {n : ℕ | HasLSRAsymptoticDimLE ℭ n} = ∅ :=
      eq_empty_iff_forall_notMem.mpr hall
    rw [hemp, image_empty, sInf_empty]

/-- Cover-refinement asymptotic dimension predicate $\mathrm{asdim}(X, \mathcal{E}) \le n$ for a
coarse space $(X, \mathcal{E})$: every uniformly bounded cover $\mathcal{U}$ refines a uniformly
bounded cover $\mathcal{V}$ of multiplicity at most $n + 1$. -/
def HasCoarseCoverAsymptoticDimLE (X : Type*) [CoarseSpace X] (n : ℕ) : Prop :=
  ∀ ⦃𝒰 : Set (Set X)⦄, IsCover 𝒰 → CoarseSpace.IsControlled (tensorRel 𝒰) →
    ∃ 𝒱 : Set (Set X), IsCover 𝒱 ∧ CoarseSpace.IsControlled (tensorRel 𝒱) ∧
      Refines 𝒰 𝒱 ∧ HasMultiplicityLE (n + 1) 𝒱

theorem hasCoarseCoverAsymptoticDimLE_def (X : Type*) [CoarseSpace X] (n : ℕ) :
    HasCoarseCoverAsymptoticDimLE X n ↔
      ∀ ⦃𝒰 : Set (Set X)⦄, IsCover 𝒰 → CoarseSpace.IsControlled (tensorRel 𝒰) →
        ∃ 𝒱 : Set (Set X), IsCover 𝒱 ∧ CoarseSpace.IsControlled (tensorRel 𝒱) ∧
          Refines 𝒰 𝒱 ∧ HasMultiplicityLE (n + 1) 𝒱 := Iff.rfl

@[simp, grind =] theorem hasCoarseCoverAsymptoticDimLE_iff {X : Type*} [CoarseSpace X] {n : ℕ} :
    HasCoarseCoverAsymptoticDimLE X n ↔
      ∀ ⦃𝒰 : Set (Set X)⦄, IsCover 𝒰 → CoarseSpace.IsControlled (tensorRel 𝒰) →
        ∃ 𝒱 : Set (Set X), IsCover 𝒱 ∧ CoarseSpace.IsControlled (tensorRel 𝒱) ∧
          Refines 𝒰 𝒱 ∧ HasMultiplicityLE (n + 1) 𝒱 := Iff.rfl

/-- `WithTop ℕ`-valued cover-refinement asymptotic dimension of a coarse space
$(X, \mathcal{E})$. -/
noncomputable def coarseCoverAsymptoticDim (X : Type*) [CoarseSpace X] : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | HasCoarseCoverAsymptoticDimLE X n})

theorem coarseCoverAsymptoticDim_def (X : Type*) [CoarseSpace X] :
    coarseCoverAsymptoticDim X =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | HasCoarseCoverAsymptoticDimLE X n}) := rfl

/-- On any pseudometric space $X$, `HasMetricCoverAsymptoticDimLE X n` coincides with
`HasCoarseCoverAsymptoticDimLE X n` for `CoarseSpace.ofPseudoMetricSpace X`. -/
theorem hasMetricCoverAsymptoticDimLE_iff_hasCoarseCoverAsymptoticDimLE
    {X : Type*} [PseudoMetricSpace X] {n : ℕ} :
    HasMetricCoverAsymptoticDimLE X n ↔
      @HasCoarseCoverAsymptoticDimLE X (CoarseSpace.ofPseudoMetricSpace X) n := by
  simp_rw [← hasASRAsymptoticDimLE_asrOfMetric_iff, hasASRAsymptoticDimLE_def,
    @hasCoarseCoverAsymptoticDimLE_def X (CoarseSpace.ofPseudoMetricSpace X) n,
    isASRUniformlyBounded_asrOfMetric_iff_isControlled_tensorRel]

/-- Every coarse space satisfying `CoarseSpace.HasAsymptoticDimLE n X` ($E$-multiplicity definition)
also satisfies `HasCoarseCoverAsymptoticDimLE X n` (cover-refinement definition). -/
theorem hasCoarseCoverAsymptoticDimLE_of_hasAsymptoticDimLE {X : Type*} [CoarseSpace X] {n : ℕ}
    (h : CoarseSpace.HasAsymptoticDimLE n X) : HasCoarseCoverAsymptoticDimLE X n := by
  intro 𝒰 hcov hub
  by_cases hX : Nonempty X
  · let E : SetRel X X := SetRel.id ∪ tensorRel 𝒰 ∪ (tensorRel 𝒰).inv
    have hE_ctrl : CoarseSpace.IsControlled E := hub.symm_refl_superset
    have hE_symm : E.IsSymm := CoarseSpace.isSymm_id_union_inv (tensorRel 𝒰)
    obtain ⟨𝒞, h𝒞_ub, h𝒞_mult, h𝒞_cov⟩ :=
      (CoarseSpace.hasAsymptoticDimLESet_def n (Set.univ : Set X)).mp
        ((CoarseSpace.hasAsymptoticDimLE_def n X).mp h) E hE_ctrl
    have hF_ctrl : CoarseSpace.IsControlled (⋃ C : 𝒞, C.1 ×ˢ C.1) :=
      (CoarseSpace.isUniformlyBoundedFamily_def _).mp h𝒞_ub
    let g : 𝒞 → Set X := fun C ↦ E.image C.1
    let 𝒱 : Set (Set X) := Set.range g
    have href : Refines 𝒰 𝒱 := by
      rw [refines_iff]; intro U hU
      rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · obtain ⟨y₀⟩ := hX
        rcases mem_iUnion.mp (h𝒞_cov (mem_univ y₀)) with ⟨C₀, _⟩
        exact ⟨g C₀, ⟨C₀, rfl⟩, empty_subset _⟩
      · rcases mem_iUnion.mp (h𝒞_cov (mem_univ x₀)) with ⟨C₀, hx₀C₀⟩
        refine ⟨g C₀, ⟨C₀, rfl⟩, fun u hu ↦ ⟨x₀, hx₀C₀, ?_⟩⟩
        exact Or.inl (Or.inr (mem_tensorRel_iff.mpr ⟨U, hU, hx₀, hu⟩))
    have h𝒱_ub : CoarseSpace.IsControlled (tensorRel 𝒱) := by
      refine ((hE_ctrl.comp hF_ctrl).comp hE_ctrl).mono ?_
      rintro ⟨y₁, y₂⟩ hp
      rcases mem_tensorRel_iff.mp hp with ⟨_, ⟨C, rfl⟩, ⟨c₁, hc₁, hcy₁⟩, ⟨c₂, hc₂, hcy₂⟩⟩
      exact ⟨c₂, ⟨c₁, hE_symm.symm c₁ y₁ hcy₁, mem_iUnion.mpr ⟨C, hc₁, hc₂⟩⟩, hcy₂⟩
    have h𝒱_mult : HasMultiplicityLE (n + 1) 𝒱 := by
      rw [hasMultiplicityLE_iff]; intro x
      have hsub : {V ∈ 𝒱 | x ∈ V} ⊆ g '' {C : 𝒞 | (E.image {x} ∩ C.1).Nonempty} := by
        rintro _ ⟨⟨C, rfl⟩, c, hcC, hcx⟩
        exact ⟨C, ⟨c, ⟨x, mem_singleton x, hE_symm.symm c x hcx⟩, hcC⟩, rfl⟩
      exact ((Set.encard_le_encard hsub).trans (Set.encard_image_le g _)).trans
        ((CoarseSpace.hasCoarseMultiplicityLE_def E (n + 1) _).mp h𝒞_mult x)
    exact ⟨𝒱, href.isCover hcov, h𝒱_ub, href, h𝒱_mult⟩
  · refine ⟨{∅}, isCover_iff_forall_mem.mpr fun x ↦ False.elim (hX ⟨x⟩), ?_,
      refines_iff.mpr fun U _ ↦ ⟨∅, mem_singleton ∅, fun x _ ↦ False.elim (hX ⟨x⟩)⟩,
      hasMultiplicityLE_iff.mpr fun x ↦ False.elim (hX ⟨x⟩)⟩
    refine CoarseSpace.isControlled_empty.mono fun p _ ↦ False.elim (hX ⟨p.1⟩)

/-- Inequality `coarseCoverAsymptoticDim X ≤ CoarseSpace.asymptoticDim X` on any coarse space
$X$. -/
theorem coarseCoverAsymptoticDim_le_asymptoticDim (X : Type*) [CoarseSpace X] :
    coarseCoverAsymptoticDim X ≤ CoarseSpace.asymptoticDim X := by
  rw [CoarseSpace.asymptoticDim_def, CoarseSpace.asymptoticDimSet_def, le_sInf_iff]
  rintro _ ⟨n, hn, rfl⟩
  exact sInf_le ⟨n, hasCoarseCoverAsymptoticDimLE_of_hasAsymptoticDimLE
    ((CoarseSpace.hasAsymptoticDimLESet_univ_iff).mp hn), rfl⟩

/-- On any pseudometric space $X$, `HasLSRAsymptoticDimLE (metricLSR X) n` coincides with the
metric cover-refinement asymptotic dimension predicate `HasMetricCoverAsymptoticDimLE X n`. -/
theorem hasLSRAsymptoticDimLE_metricLSR_iff {X : Type*} [PseudoMetricSpace X] {n : ℕ} :
    HasLSRAsymptoticDimLE (metricLSR X) n ↔ HasMetricCoverAsymptoticDimLE X n := by
  simp_rw [hasLSRAsymptoticDimLE_def, hasMetricCoverAsymptoticDimLE_def,
    isLSRUniformlyBounded_metricLSR_iff]

/-- On any pseudometric space $X$, the LS.R asymptotic dimension of `metricLSR X` equals the AS.R
asymptotic dimension of `asrOfMetric X`. -/
theorem lsrAsymptoticDim_metricLSR_eq_asrAsymptoticDim (X : Type*) [PseudoMetricSpace X] :
    lsrAsymptoticDim (metricLSR X) = asrAsymptoticDim (asrOfMetric X) := by
  rw [lsrAsymptoticDim_def, asrAsymptoticDim_def]
  congr 1; congr 1; ext n
  exact hasLSRAsymptoticDimLE_metricLSR_iff.trans hasASRAsymptoticDimLE_asrOfMetric_iff.symm

/-- Inequality `lsrAsymptoticDim (metricLSR X) ≤ CoarseSpace.asymptoticDim X` on any pseudometric
space $X$. -/
theorem lsrAsymptoticDim_metricLSR_le_asymptoticDim (X : Type*) [PseudoMetricSpace X] :
    lsrAsymptoticDim (metricLSR X) ≤
      @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X) := by
  refine (le_sInf_iff.mpr ?_).trans
    (@coarseCoverAsymptoticDim_le_asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X))
  rintro _ ⟨n, hn, rfl⟩
  exact lsrAsymptoticDim_le_natCast_iff.mpr
    (hasLSRAsymptoticDimLE_metricLSR_iff.mpr
      (hasMetricCoverAsymptoticDimLE_iff_hasCoarseCoverAsymptoticDimLE.mpr hn))

/-- Monotonicity of `imageFamily` with respect to subfamily inclusion. -/
theorem imageFamily_mono {X Y : Type*} (f : X → Y) {𝒜 ℬ : Set (Set X)} (h : 𝒜 ⊆ ℬ) :
    imageFamily f 𝒜 ⊆ imageFamily f ℬ := by
  rintro _ ⟨A, hA, rfl⟩
  exact mem_imageFamily_iff.mpr ⟨A, h hA, rfl⟩

/-- Compatibility of `imageFamily` with pairwise-union join `familyJoin`. -/
theorem imageFamily_familyJoin {X Y : Type*} (f : X → Y) (𝒜 ℬ : Set (Set X)) :
    imageFamily f (familyJoin 𝒜 ℬ) = familyJoin (imageFamily f 𝒜) (imageFamily f ℬ) := by
  ext D
  simp only [mem_imageFamily_iff, mem_familyJoin_iff]
  constructor
  · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, rfl⟩
    exact ⟨f '' A, ⟨A, hA, rfl⟩, f '' B, ⟨B, hB, rfl⟩, image_union f A B⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
    exact ⟨A ∪ B, ⟨A, hA, B, hB, rfl⟩, image_union f A B⟩

/-- The **subspace large scale resemblance** $\mathfrak{C}|_Y$ induced by `ℭ` on a subset
$Y \subseteq X$: a family $\mathcal{A}$ of subsets of $Y$ belongs to `subspaceLSR ℭ Y` iff its
pushforward along `Subtype.val : Y → X` belongs to `ℭ`. -/
def subspaceLSR {X : Type u} (ℭ : LargeScaleResemblance X) (Y : Set X) :
    LargeScaleResemblance Y where
  carrier := {𝒜 : Set (Set Y) | imageFamily (Subtype.val : Y → X) 𝒜 ∈ ℭ}
  isLargeScaleResemblance := by
    refine
      { singleton_mem := fun A ↦ ?_
        subset_mem := fun _ _ h𝒜 hsub ↦ ℭ.subset_mem h𝒜 (imageFamily_mono Subtype.val hsub)
        union_mem_of_inter_nonempty := fun 𝒜 ℬ h𝒜 hℬ ⟨C, hC𝒜, hCℬ⟩ ↦ ?_
        familyJoin_mem := fun 𝒜 ℬ h𝒜 hℬ ↦ ?_ }
    · change imageFamily (Subtype.val : Y → X) {A} ∈ ℭ
      rw [imageFamily_singleton]
      exact ℭ.singleton_mem _
    · change imageFamily (Subtype.val : Y → X) (𝒜 ∪ ℬ) ∈ ℭ
      rw [imageFamily_union]
      exact ℭ.union_mem_of_inter_nonempty h𝒜 hℬ
        ⟨Subtype.val '' C, mem_imageFamily_iff.mpr ⟨C, hC𝒜, rfl⟩,
          mem_imageFamily_iff.mpr ⟨C, hCℬ, rfl⟩⟩
    · change imageFamily (Subtype.val : Y → X) (familyJoin 𝒜 ℬ) ∈ ℭ
      rw [imageFamily_familyJoin]
      exact ℭ.familyJoin_mem h𝒜 hℬ

theorem subspaceLSR_def {X : Type u} (ℭ : LargeScaleResemblance X) (Y : Set X) :
    (subspaceLSR ℭ Y : Set (Set (Set Y))) =
      {𝒜 : Set (Set Y) | imageFamily (Subtype.val : Y → X) 𝒜 ∈ ℭ} := rfl

@[simp, grind =] theorem mem_subspaceLSR_iff {X : Type*} {ℭ : LargeScaleResemblance X}
    {Y : Set X} {𝒜 : Set (Set Y)} :
    𝒜 ∈ subspaceLSR ℭ Y ↔ imageFamily (Subtype.val : Y → X) 𝒜 ∈ ℭ := Iff.rfl

/-- Monotonicity of `subspaceLSR` with respect to inclusion of ambient LS.R structures. -/
theorem subspaceLSR_mono {X : Type*} {ℭ₁ ℭ₂ : LargeScaleResemblance X} (hle : ℭ₁ ≤ ℭ₂)
    (Y : Set X) : subspaceLSR ℭ₁ Y ≤ subspaceLSR ℭ₂ Y :=
  LargeScaleResemblance.le_iff.mpr fun _ h𝒜 ↦
    mem_subspaceLSR_iff.mpr (LargeScaleResemblance.le_iff.mp hle (mem_subspaceLSR_iff.mp h𝒜))

private lemma isCover_preimage_image {α β : Type*} (g : α → β) {𝒱' : Set (Set β)}
    (hcov : IsCover 𝒱') : IsCover ((Set.preimage g) '' 𝒱') := by
  rw [isCover_iff_forall_mem] at hcov ⊢
  intro a
  rcases hcov (g a) with ⟨V, hV, hga⟩
  exact ⟨g ⁻¹' V, ⟨V, hV, rfl⟩, hga⟩

private lemma refines_preimage_image {α β : Type*} (g : α → β) {𝒰 : Set (Set α)}
    {𝒱' : Set (Set β)} (href : Refines (imageFamily g 𝒰) 𝒱') :
    Refines 𝒰 ((Set.preimage g) '' 𝒱') := by
  rw [refines_iff] at href ⊢
  intro U hU
  rcases href (g '' U) (mem_imageFamily_iff.mpr ⟨U, hU, rfl⟩) with ⟨V, hV, hUV⟩
  exact ⟨g ⁻¹' V, ⟨V, hV, rfl⟩, image_subset_iff.mp hUV⟩

private lemma hasMultiplicityLE_preimage_image {α β : Type*} (g : α → β) {m : ℕ}
    {𝒱' : Set (Set β)} (hmult : HasMultiplicityLE m 𝒱') :
    HasMultiplicityLE m ((Set.preimage g) '' 𝒱') := by
  rw [hasMultiplicityLE_iff] at hmult ⊢
  intro a
  have hsub : {W ∈ (Set.preimage g) '' 𝒱' | a ∈ W} ⊆
      (Set.preimage g) '' {V ∈ 𝒱' | g a ∈ V} := by
    rintro _ ⟨⟨V, hV, rfl⟩, ha⟩
    exact ⟨V, ⟨hV, ha⟩, rfl⟩
  exact ((Set.encard_le_encard hsub).trans (Set.encard_image_le _ _)).trans (hmult (g a))

private lemma imageFamily_transversalFamily_preimage_subset {α β : Type*} (g : α → β)
    {𝒱' : Set (Set β)} {𝒪 : Set (Set α)} (h𝒪 : 𝒪 ⊆ (Set.preimage g) '' 𝒱') :
    imageFamily g (transversalFamily 𝒪) ⊆
      transversalFamily {V ∈ 𝒱' | g ⁻¹' V ∈ 𝒪} := by
  rintro _ ⟨A, hA, rfl⟩
  rcases mem_transversalFamily_iff.mp hA with ⟨hA_sub, hA_meet⟩
  refine mem_transversalFamily_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    rcases mem_sUnion.mp (hA_sub ha) with ⟨W, hW𝒪, haW⟩
    rcases h𝒪 hW𝒪 with ⟨V, hV, rfl⟩
    exact mem_sUnion_of_mem haW ⟨hV, hW𝒪⟩
  · rintro V ⟨_, hV𝒪⟩
    rcases hA_meet (g ⁻¹' V) hV𝒪 with ⟨a, haA, haV⟩
    exact ⟨g a, mem_image_of_mem g haA, haV⟩

private lemma transversalFamily_subspace_extension {X : Type*} {Y : Set X} {𝒰 : Set (Set Y)}
    {𝒲 : Set (Set X)}
    (h𝒲 : 𝒲 ⊆ imageFamily (Subtype.val : Y → X) 𝒰 ∪ (fun x : X ↦ ({x} : Set X)) '' Yᶜ) :
    transversalFamily 𝒲 =
      familyJoin
        (imageFamily (Subtype.val : Y → X)
          (transversalFamily {U ∈ 𝒰 | (Subtype.val : Y → X) '' U ∈ 𝒲}))
        {{x ∈ Yᶜ | ({x} : Set X) ∈ 𝒲}} := by
  let ι : Y → X := Subtype.val
  let 𝒲' : Set (Set Y) := {U ∈ 𝒰 | ι '' U ∈ 𝒲}
  let B : Set X := {x ∈ Yᶜ | ({x} : Set X) ∈ 𝒲}
  ext A
  simp only [mem_transversalFamily_iff, mem_familyJoin_iff, mem_imageFamily_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hA_sub, hA_meet⟩
    let A₀ : Set Y := ι ⁻¹' A
    have hA₀_mem : A₀ ∈ transversalFamily 𝒲' := by
      refine mem_transversalFamily_iff.mpr ⟨fun y hy ↦ ?_, fun U hU ↦ ?_⟩
      · rcases mem_sUnion.mp (hA_sub hy) with ⟨W, hW𝒲, hyW⟩
        rcases h𝒲 hW𝒲 with hW_img | ⟨x, hxY, rfl⟩
        · rcases mem_imageFamily_iff.mp hW_img with ⟨U, hU𝒰, rfl⟩
          rcases hyW with ⟨y', hy'U, hy'eq⟩
          rw [Subtype.val_injective hy'eq] at hy'U
          exact mem_sUnion_of_mem hy'U ⟨hU𝒰, hW𝒲⟩
        · exact False.elim (hxY (mem_singleton_iff.mp hyW ▸ y.2))
      · rcases hA_meet (ι '' U) hU.2 with ⟨z, hzA, y, hyU, rfl⟩
        exact ⟨y, hzA, hyU⟩
    refine ⟨ι '' A₀, ⟨A₀, hA₀_mem, rfl⟩, B, rfl, Subset.antisymm (fun z hz ↦ ?_) ?_⟩
    · by_cases hzY : z ∈ Y
      · exact Or.inl ⟨⟨z, hzY⟩, hz, rfl⟩
      · rcases mem_sUnion.mp (hA_sub hz) with ⟨W, hW𝒲, hzW⟩
        rcases h𝒲 hW𝒲 with hW_img | ⟨x, hxY, rfl⟩
        · rcases mem_imageFamily_iff.mp hW_img with ⟨U, _, rfl⟩
          rcases hzW with ⟨y, _, rfl⟩
          exact False.elim (hzY y.2)
        · rw [mem_singleton_iff.mp hzW] at hzY ⊢
          exact Or.inr ⟨hzY, hW𝒲⟩
    · refine union_subset ?_ (fun x hx ↦ ?_)
      · rintro _ ⟨y, hy, rfl⟩; exact hy
      · rcases hA_meet {x} hx.2 with ⟨z, hzA, hzx⟩
        exact mem_singleton_iff.mp hzx ▸ hzA
  · rintro ⟨_, ⟨A₀, hA₀, rfl⟩, _, rfl, rfl⟩
    rcases mem_transversalFamily_iff.mp hA₀ with ⟨hA₀_sub, hA₀_meet⟩
    refine ⟨?_, fun W hW𝒲 ↦ ?_⟩
    · refine union_subset ?_ (fun x hx ↦ mem_sUnion_of_mem (mem_singleton x) hx.2)
      rintro _ ⟨y, hyA₀, rfl⟩
      rcases mem_sUnion.mp (hA₀_sub hyA₀) with ⟨U, hU𝒲', hyU⟩
      exact mem_sUnion_of_mem (mem_image_of_mem ι hyU) hU𝒲'.2
    · rcases h𝒲 hW𝒲 with hW_img | ⟨x, hxY, rfl⟩
      · rcases mem_imageFamily_iff.mp hW_img with ⟨U, hU𝒰, rfl⟩
        rcases hA₀_meet U ⟨hU𝒰, hW𝒲⟩ with ⟨y, hyA₀, hyU⟩
        exact ⟨ι y, Or.inl (mem_image_of_mem ι hyA₀), mem_image_of_mem ι hyU⟩
      · exact ⟨x, Or.inr ⟨hxY, hW𝒲⟩, mem_singleton x⟩

/-- **Subspace monotonicity of LS.R asymptotic dimension**: if $\mathrm{asdim}_{\mathfrak{C}} X \le
n$, then $\mathrm{asdim}_{\mathfrak{C}|_Y} Y \le n$ for every subset $Y \subseteq X$. -/
theorem HasLSRAsymptoticDimLE.subspace {X : Type*} {ℭ : LargeScaleResemblance X} {n : ℕ}
    (h : HasLSRAsymptoticDimLE ℭ n) (Y : Set X) :
    HasLSRAsymptoticDimLE (subspaceLSR ℭ Y) n := by
  intro 𝒰 h𝒰_cov h𝒰_ub
  let ι : Y → X := Subtype.val
  let 𝒱 : Set (Set X) := imageFamily ι 𝒰 ∪ (fun x : X ↦ ({x} : Set X)) '' Yᶜ
  have h𝒱_cov : IsCover 𝒱 := by
    rw [isCover_iff_forall_mem]
    intro x
    by_cases hxY : x ∈ Y
    · rcases isCover_iff_forall_mem.mp h𝒰_cov ⟨x, hxY⟩ with ⟨U, hU, hxU⟩
      exact ⟨ι '' U, Or.inl (mem_imageFamily_iff.mpr ⟨U, hU, rfl⟩), ⟨x, hxY⟩, hxU, rfl⟩
    · exact ⟨{x}, Or.inr ⟨x, hxY, rfl⟩, mem_singleton x⟩
  have h𝒱_ub : IsLSRUniformlyBounded ℭ 𝒱 := by
    intro 𝒲 h𝒲 _
    rw [transversalFamily_subspace_extension h𝒲]
    let 𝒲' : Set (Set Y) := {U ∈ 𝒰 | ι '' U ∈ 𝒲}
    have h𝒲'_mem : imageFamily ι (transversalFamily 𝒲') ∈ ℭ := by
      rcases 𝒲'.eq_empty_or_nonempty with hemp | hne
      · rw [hemp, transversalFamily_empty, imageFamily_singleton]
        exact ℭ.singleton_mem _
      · exact mem_subspaceLSR_iff.mp (h𝒰_ub (sep_subset 𝒰 _) hne)
    exact ℭ.familyJoin_mem h𝒲'_mem (ℭ.singleton_mem _)
  obtain ⟨𝒱', h𝒱'_cov, h𝒱'_ub, h𝒱'_ref, h𝒱'_mult⟩ := h h𝒱_cov h𝒱_ub
  let 𝒰' : Set (Set Y) := (Set.preimage ι) '' 𝒱'
  have h𝒰'_ref : Refines 𝒰 𝒰' :=
    refines_preimage_image ι (refines_iff.mpr fun W hW ↦ refines_iff.mp h𝒱'_ref W (Or.inl hW))
  refine ⟨𝒰', isCover_preimage_image ι h𝒱'_cov, ?_, h𝒰'_ref,
    hasMultiplicityLE_preimage_image ι h𝒱'_mult⟩
  intro 𝒪 h𝒪 ⟨W₀, hW₀⟩
  rcases h𝒪 hW₀ with ⟨V₀, hV₀, rfl⟩
  have h𝒪'_mem : transversalFamily {V ∈ 𝒱' | ι ⁻¹' V ∈ 𝒪} ∈ ℭ :=
    h𝒱'_ub (sep_subset 𝒱' _) ⟨V₀, hV₀, hW₀⟩
  exact mem_subspaceLSR_iff.mpr
    (ℭ.subset_mem h𝒪'_mem (imageFamily_transversalFamily_preimage_subset ι h𝒪))

/-- Inequality $\mathrm{asdim}_{\mathfrak{C}|_Y} Y \le \mathrm{asdim}_{\mathfrak{C}} X$ in
`WithTop ℕ` for every subset $Y \subseteq X$. -/
theorem lsrAsymptoticDim_subspaceLSR_le {X : Type*} (ℭ : LargeScaleResemblance X) (Y : Set X) :
    lsrAsymptoticDim (subspaceLSR ℭ Y) ≤ lsrAsymptoticDim ℭ := by
  rw [lsrAsymptoticDim_def (ℭ := ℭ), le_sInf_iff]
  rintro _ ⟨n, hn, rfl⟩
  exact lsrAsymptoticDim_le_natCast_iff.mpr (hn.subspace Y)

/-- **Large scale equivalence transfer of asymptotic dimension bounds**: if $f : X \to Y$ is a
large scale equivalence from $(X, \mathfrak{C}_1)$ to $(Y, \mathfrak{C}_2)$ and
$\mathrm{asdim}_{\mathfrak{C}_1} X \le n$, then $\mathrm{asdim}_{\mathfrak{C}_2} Y \le n$. -/
theorem HasLSRAsymptoticDimLE.of_isLSREquiv {X : Type*} {Y : Type*}
    {ℭ₁ : LargeScaleResemblance X} {ℭ₂ : LargeScaleResemblance Y} {f : X → Y}
    (hf : IsLSREquiv ℭ₁ ℭ₂ f) {n : ℕ} (h : HasLSRAsymptoticDimLE ℭ₁ n) :
    HasLSRAsymptoticDimLE ℭ₂ n := by
  rcases isLSREquiv_iff.mp hf with ⟨hfm, g, hg⟩
  have hgm : IsLSRMap ℭ₂ ℭ₁ g := (isLSRInverse_iff.mp hg).1
  let Z : Set X := Set.range g
  let gZ : Y → Z := Set.rangeFactorization g
  have hgZ_comp : (Subtype.val : Z → X) ∘ gZ = g := rfl
  intro 𝒰 h𝒰_cov h𝒰_ub
  let 𝒱 : Set (Set Z) := imageFamily gZ 𝒰
  have h𝒱_cov : IsCover 𝒱 := by
    rw [isCover_iff_forall_mem]
    intro z
    rcases z.2 with ⟨y, hy⟩
    have hgZy : gZ y = z := Subtype.ext hy
    rcases isCover_iff_forall_mem.mp h𝒰_cov y with ⟨U, hU, hyU⟩
    exact ⟨gZ '' U, mem_imageFamily_iff.mpr ⟨U, hU, rfl⟩, hgZy ▸ mem_image_of_mem gZ hyU⟩
  have h𝒱_ub : IsLSRUniformlyBounded (subspaceLSR ℭ₁ Z) 𝒱 := by
    intro 𝒲 h𝒲 ⟨W₀, hW₀⟩
    rcases mem_imageFamily_iff.mp (h𝒲 hW₀) with ⟨U₀, hU₀, rfl⟩
    let 𝒲' : Set (Set Y) := {U ∈ 𝒰 | gZ '' U ∈ 𝒲}
    have h𝒲'_mem : transversalFamily 𝒲' ∈ ℭ₂ := h𝒰_ub (sep_subset 𝒰 _) ⟨U₀, hU₀, hW₀⟩
    have hsub : imageFamily (Subtype.val : Z → X) (transversalFamily 𝒲) ⊆
        imageFamily g (transversalFamily 𝒲') := by
      rintro _ ⟨A, hA, rfl⟩
      rcases mem_transversalFamily_iff.mp hA with ⟨hA_sub, hA_meet⟩
      let A' : Set Y := gZ ⁻¹' A ∩ ⋃₀ 𝒲'
      have hA'_mem : A' ∈ transversalFamily 𝒲' := by
        refine mem_transversalFamily_iff.mpr ⟨inter_subset_right, fun U hU ↦ ?_⟩
        rcases hA_meet (gZ '' U) hU.2 with ⟨_, hzA, y, hyU, rfl⟩
        exact ⟨y, ⟨hzA, mem_sUnion_of_mem hyU hU⟩, hyU⟩
      have hgZA' : gZ '' A' = A := by
        refine Subset.antisymm ?_ (fun z hz ↦ ?_)
        · rintro _ ⟨y, ⟨hyA, _⟩, rfl⟩; exact hyA
        · rcases mem_sUnion.mp (hA_sub hz) with ⟨W, hW𝒲, hzW⟩
          rcases mem_imageFamily_iff.mp (h𝒲 hW𝒲) with ⟨U, hU𝒰, rfl⟩
          rcases hzW with ⟨y, hyU, rfl⟩
          exact ⟨y, ⟨hz, mem_sUnion_of_mem hyU ⟨hU𝒰, hW𝒲⟩⟩, rfl⟩
      refine mem_imageFamily_iff.mpr ⟨A', hA'_mem, ?_⟩
      rw [← hgZ_comp, image_comp, hgZA']
    exact mem_subspaceLSR_iff.mpr (ℭ₁.subset_mem ((isLSRMap_iff.mp hgm).2 h𝒲'_mem) hsub)
  obtain ⟨𝒱', h𝒱'_cov, h𝒱'_ub, h𝒱'_ref, h𝒱'_mult⟩ := (h.subspace Z) h𝒱_cov h𝒱_ub
  let 𝒰' : Set (Set Y) := (Set.preimage gZ) '' 𝒱'
  refine ⟨𝒰', isCover_preimage_image gZ h𝒱'_cov, ?_, refines_preimage_image gZ h𝒱'_ref,
    hasMultiplicityLE_preimage_image gZ h𝒱'_mult⟩
  intro 𝒪 h𝒪 ⟨W₀, hW₀⟩
  rcases h𝒪 hW₀ with ⟨V₀, hV₀, rfl⟩
  let 𝒪' : Set (Set Z) := {V ∈ 𝒱' | gZ ⁻¹' V ∈ 𝒪}
  have h𝒪'_mem : imageFamily (Subtype.val : Z → X) (transversalFamily 𝒪') ∈ ℭ₁ :=
    mem_subspaceLSR_iff.mp (h𝒱'_ub (sep_subset 𝒱' _) ⟨V₀, hV₀, hW₀⟩)
  have hg_sub : imageFamily g (transversalFamily 𝒪) ⊆
      imageFamily (Subtype.val : Z → X) (transversalFamily 𝒪') := by
    rw [← hgZ_comp, imageFamily_comp]
    exact imageFamily_mono Subtype.val (imageFamily_transversalFamily_preimage_subset gZ h𝒪)
  have hg_mem : imageFamily g (transversalFamily 𝒪) ∈ ℭ₁ := ℭ₁.subset_mem h𝒪'_mem hg_sub
  have hfg_mem : imageFamily (f ∘ g) (transversalFamily 𝒪) ∈ ℭ₂ := by
    rw [imageFamily_comp]
    exact (isLSRMap_iff.mp hfm).2 hg_mem
  exact hg.mem_of_imageFamily_comp_right hfg_mem

/-- Equivalence of `HasLSRAsymptoticDimLE` along a large scale equivalence. -/
theorem hasLSRAsymptoticDimLE_iff_of_isLSREquiv {X Y : Type*} {ℭ₁ : LargeScaleResemblance X}
    {ℭ₂ : LargeScaleResemblance Y} {f : X → Y} (hf : IsLSREquiv ℭ₁ ℭ₂ f) {n : ℕ} :
    HasLSRAsymptoticDimLE ℭ₁ n ↔ HasLSRAsymptoticDimLE ℭ₂ n := by
  rcases isLSREquiv_iff.mp hf with ⟨hfm, g, hg⟩
  exact ⟨fun h ↦ h.of_isLSREquiv hf,
    fun h ↦ h.of_isLSREquiv (IsLSREquiv.symm_of_isLSRInverse hfm hg)⟩

/-- **Invariance of LS.R asymptotic dimension under large scale equivalence maps**: if
`IsLSREquiv ℭ₁ ℭ₂ f` holds, then `lsrAsymptoticDim ℭ₁ = lsrAsymptoticDim ℭ₂`. -/
theorem lsrAsymptoticDim_eq_of_isLSREquiv {X Y : Type*} {ℭ₁ : LargeScaleResemblance X}
    {ℭ₂ : LargeScaleResemblance Y} {f : X → Y} (hf : IsLSREquiv ℭ₁ ℭ₂ f) :
    lsrAsymptoticDim ℭ₁ = lsrAsymptoticDim ℭ₂ := by
  rw [lsrAsymptoticDim_def, lsrAsymptoticDim_def]
  congr 1; congr 1; ext n
  exact hasLSRAsymptoticDimLE_iff_of_isLSREquiv hf

/-- **Invariance of LS.R asymptotic dimension for large scale equivalent spaces**: if
$(X, \mathfrak{C}_1)$ and $(Y, \mathfrak{C}_2)$ are large scale equivalent, then
$\mathrm{asdim}_{\mathfrak{C}_1} X = \mathrm{asdim}_{\mathfrak{C}_2} Y$. -/
theorem lsrAsymptoticDim_eq_of_areLSREquivalent {X Y : Type*} {ℭ₁ : LargeScaleResemblance X}
    {ℭ₂ : LargeScaleResemblance Y} (h : AreLSREquivalent ℭ₁ ℭ₂) :
    lsrAsymptoticDim ℭ₁ = lsrAsymptoticDim ℭ₂ := by
  rcases areLSREquivalent_iff.mp h with ⟨f, hf⟩
  exact lsrAsymptoticDim_eq_of_isLSREquiv hf

end AsymptoticDimensionAndInvariance

/-! ### 3. Example: asymptotic dimension of $\mathbb{N}$ via its one-point compactification -/

section OnePointNatExample

private lemma isLSRUniformlyBounded_onePoint_discrete_of_forall_finite {X : Type*}
    [TopologicalSpace X] [DiscreteTopology X] {𝒱 : Set (Set X)} (hfin : ∀ V ∈ 𝒱, V.Finite)
    (hpoint : ∀ x : X, {V ∈ 𝒱 | x ∈ V}.Finite) :
    IsLSRUniformlyBounded (topologicalLSR (OnePoint.some : X → OnePoint X)) 𝒱 := by
  intro 𝒲 h𝒲 _
  rw [mem_topologicalLSR_onePoint_discrete_iff]
  by_cases h𝒲_fin : 𝒲.Finite
  · exact Or.inl fun A hA ↦
      (h𝒲_fin.sUnion fun W hW ↦ hfin W (h𝒲 hW)).subset (mem_transversalFamily_iff.mp hA).1
  · refine Or.inr fun A hA hA_fin ↦ h𝒲_fin ?_
    have hsub : 𝒲 ⊆ ⋃ x ∈ A, {V ∈ 𝒱 | x ∈ V} := fun W hW ↦ by
      rcases (mem_transversalFamily_iff.mp hA).2 W hW with ⟨x, hxA, hxW⟩
      exact mem_biUnion hxA ⟨h𝒲 hW, hxW⟩
    exact (hA_fin.biUnion fun x _ ↦ hpoint x).subset hsub

private lemma finite_star_onePoint_nat {𝒰 : Set (Set ℕ)} (hcov : IsCover 𝒰)
    (hub : IsLSRUniformlyBounded (topologicalLSR (OnePoint.some : ℕ → OnePoint ℕ)) 𝒰) (i : ℕ) :
    (⋃₀ {U ∈ 𝒰 | i ∈ U}).Finite := by
  let 𝒲 : Set (Set ℕ) := {U ∈ 𝒰 | i ∈ U}
  rcases isCover_iff_forall_mem.mp hcov i with ⟨U₀, hU₀, hiU₀⟩
  have hmem : transversalFamily 𝒲 ∈ topologicalLSR (OnePoint.some : ℕ → OnePoint ℕ) :=
    hub (sep_subset 𝒰 _) ⟨U₀, hU₀, hiU₀⟩
  have hi_trans : ({i} : Set ℕ) ∈ transversalFamily 𝒲 :=
    mem_transversalFamily_iff.mpr
      ⟨singleton_subset_iff.mpr (mem_sUnion_of_mem hiU₀ ⟨hU₀, hiU₀⟩),
       fun _ hU ↦ ⟨i, mem_singleton i, hU.2⟩⟩
  have hsUnion_trans : ⋃₀ 𝒲 ∈ transversalFamily 𝒲 :=
    sUnion_mem_transversalFamily_of_empty_notMem fun hemp ↦ hemp.2
  rcases mem_topologicalLSR_onePoint_discrete_iff.mp hmem with hfin | hinf
  · exact hfin (⋃₀ 𝒲) hsUnion_trans
  · exact False.elim (hinf {i} hi_trans (finite_singleton i))

private lemma finite_biUnion_star_onePoint_nat {𝒰 : Set (Set ℕ)} (hcov : IsCover 𝒰)
    (hub : IsLSRUniformlyBounded (topologicalLSR (OnePoint.some : ℕ → OnePoint ℕ)) 𝒰) (K : ℕ) :
    (⋃ i ≤ K, ⋃₀ {U ∈ 𝒰 | i ∈ U}).Finite :=
  (Set.finite_le_nat K).biUnion fun i _ ↦ finite_star_onePoint_nat hcov hub i

private lemma encard_pair_le_two {α : Type*} (u v : α) : ({u, v} : Set α).encard ≤ 2 := by
  calc
    ({u, v} : Set α).encard ≤ ({v} : Set α).encard + 1 := Set.encard_insert_le {v} u
    _ = 2 := by rw [Set.encard_singleton]; norm_num

/-- For discrete $\mathbb{N}$ embedded in its one-point compactification `OnePoint ℕ`, the induced
topological LS.R space has asymptotic dimension at most `1`. -/
theorem hasLSRAsymptoticDimLE_one_onePoint_nat :
    HasLSRAsymptoticDimLE (topologicalLSR (OnePoint.some : ℕ → OnePoint ℕ)) 1 := by
  classical
  intro 𝒰 hcov hub
  let starSup (K : ℕ) : ℕ := (finite_biUnion_star_onePoint_nat hcov hub K).toFinset.sup id
  have hstar_le : ∀ {K i x : ℕ} {U : Set ℕ},
      i ≤ K → U ∈ 𝒰 → i ∈ U → x ∈ U → x ≤ starSup K := by
    intro K i x U hiK hU hiU hxU
    have hmem : x ∈ (finite_biUnion_star_onePoint_nat hcov hub K).toFinset :=
      (Finite.mem_toFinset _).mpr (mem_iUnion₂.mpr ⟨i, hiK, mem_sUnion_of_mem hxU ⟨hU, hiU⟩⟩)
    exact Finset.le_sup (f := id) hmem
  let a : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ max (prev + 1) (starSup (prev + 1))
  have ha_zero : a 0 = 0 := rfl
  have ha_succ : ∀ n : ℕ, a (n + 1) = max (a n + 1) (starSup (a n + 1)) := fun _ ↦ rfl
  have ha_step : ∀ n : ℕ, a n + 1 ≤ a (n + 1) := fun n ↦ by
    rw [ha_succ]; exact le_max_left _ _
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun n ↦ (Nat.le_succ (a n)).trans (ha_step n)
  have ha_id : ∀ n : ℕ, n ≤ a n := by
    intro n; induction n with
    | zero => exact Nat.zero_le _
    | succ k ih => exact (Nat.succ_le_succ ih).trans (ha_step k)
  have ha_star : ∀ {n i x : ℕ} {U : Set ℕ},
      i ≤ a n + 1 → U ∈ 𝒰 → i ∈ U → x ∈ U → x ≤ a (n + 1) := by
    intro n i x U hi hU hiU hxU
    rw [ha_succ]
    exact (hstar_le hi hU hiU hxU).trans (le_max_right _ _)
  have ha_locate : ∀ (K m : ℕ), 1 ≤ m → m ≤ a (K + 1) → ∃ n : ℕ, a n + 1 ≤ m ∧ m ≤ a (n + 1) := by
    intro K; induction K with
    | zero => intro m hm1 hm; exact ⟨0, by rw [ha_zero]; omega, hm⟩
    | succ k ih =>
      intro m hm1 hm
      by_cases hmk : m ≤ a (k + 1)
      · exact ih m hm1 hmk
      · exact ⟨k + 1, by omega, hm⟩
  let V : ℕ → Set ℕ
    | 0 => Set.Icc 0 (a 1)
    | n + 1 => Set.Icc (a n + 1) (a (n + 2))
  have hV_upper : ∀ (j x : ℕ), x ∈ V j → x ≤ a (j + 1)
    | 0, _, hx => hx.2
    | _ + 1, _, hx => hx.2
  have hV_disj : ∀ {j k : ℕ}, j + 2 ≤ k → ∀ x : ℕ, x ∈ V j → x ∉ V k := by
    rintro j (_ | l) hjk x hxj hxk
    · omega
    · have hle : a (j + 1) ≤ a l := @ha_mono (j + 1) l (by omega)
      have hxu : x ≤ a (j + 1) := hV_upper j x hxj
      have hxl : a l + 1 ≤ x := hxk.1
      omega
  let 𝒱 : Set (Set ℕ) := Set.range V
  have href : Refines 𝒰 𝒱 := by
    rw [refines_iff]; intro U hU
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · exact ⟨V 0, ⟨0, rfl⟩, empty_subset _⟩
    · let m : ℕ := Nat.find hUne
      have hmU : m ∈ U := Nat.find_spec hUne
      have hm_min : ∀ x ∈ U, m ≤ x := fun x hx ↦ Nat.find_min' hUne hx
      rcases eq_or_ne m 0 with hmz | hmnz
      · refine ⟨V 0, ⟨0, rfl⟩, fun x hx ↦ ⟨Nat.zero_le x, ?_⟩⟩
        exact ha_star (n := 0) (by omega) hU (hmz ▸ hmU) hx
      · obtain ⟨n, hmn_lo, hmn_hi⟩ :=
          ha_locate m m (by omega) ((ha_id m).trans (ha_mono (Nat.le_succ m)))
        refine ⟨V (n + 1), ⟨n + 1, rfl⟩, fun x hx ↦ ⟨hmn_lo.trans (hm_min x hx), ?_⟩⟩
        exact ha_star (n := n + 1) (by omega) hU hmU hx
  have hmult : HasMultiplicityLE 2 𝒱 := by
    rw [hasMultiplicityLE_iff]; intro x
    by_cases hex : ∃ j : ℕ, x ∈ V j
    · let j₀ : ℕ := Nat.find hex
      have hsub : {W ∈ 𝒱 | x ∈ W} ⊆ {V j₀, V (j₀ + 1)} := by
        rintro _ ⟨⟨k, rfl⟩, hxk⟩
        have hj₀k : j₀ ≤ k := Nat.find_min' hex hxk
        have hk_lt : ¬ j₀ + 2 ≤ k := fun h2 ↦ hV_disj h2 x (Nat.find_spec hex) hxk
        have hk_cases : k = j₀ ∨ k = j₀ + 1 := by omega
        exact hk_cases.elim (fun h ↦ Or.inl (congrArg V h)) (fun h ↦ Or.inr (congrArg V h))
      exact (Set.encard_le_encard hsub).trans (encard_pair_le_two (V j₀) (V (j₀ + 1)))
    · have hemp : {W ∈ 𝒱 | x ∈ W} = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_; rintro _ ⟨⟨j, rfl⟩, hxj⟩; exact hex ⟨j, hxj⟩
      rw [hemp]; simp
  have h𝒱_ub : IsLSRUniformlyBounded (topologicalLSR (OnePoint.some : ℕ → OnePoint ℕ)) 𝒱 := by
    refine isLSRUniformlyBounded_onePoint_discrete_of_forall_finite ?_
      fun x ↦ (hasMultiplicityLE_iff_finite_ncard_le.mp hmult x).1
    rintro _ ⟨_ | n, rfl⟩ <;> exact Set.finite_Icc _ _
  exact ⟨𝒱, href.isCover hcov, h𝒱_ub, href, hmult⟩

/-- For discrete $\mathbb{N}$ embedded in `OnePoint ℕ`, the induced topological LS.R space does not
have asymptotic dimension `0`, witnessed by the adjacent-pair cover
$\mathcal{O} = \{\{n, n + 1\} \mid n \in \mathbb{N}\}$. -/
theorem not_hasLSRAsymptoticDimLE_zero_onePoint_nat :
    ¬ HasLSRAsymptoticDimLE (topologicalLSR (OnePoint.some : ℕ → OnePoint ℕ)) 0 := by
  intro h0
  let pairSet (n : ℕ) : Set ℕ := {n, n + 1}
  let 𝒪 : Set (Set ℕ) := Set.range pairSet
  have h𝒪_cov : IsCover 𝒪 :=
    isCover_iff_forall_mem.mpr fun n ↦ ⟨pairSet n, ⟨n, rfl⟩, Or.inl rfl⟩
  have h𝒪_ub : IsLSRUniformlyBounded (topologicalLSR (OnePoint.some : ℕ → OnePoint ℕ)) 𝒪 := by
    refine isLSRUniformlyBounded_onePoint_discrete_of_forall_finite ?_ fun x ↦ ?_
    · rintro _ ⟨n, rfl⟩
      exact (finite_singleton (n + 1)).insert n
    · have hsub : {V ∈ 𝒪 | x ∈ V} ⊆ pairSet '' {n : ℕ | n ≤ x} := by
        rintro _ ⟨⟨n, rfl⟩, hx⟩
        refine ⟨n, ?_, rfl⟩
        change n ≤ x
        rcases mem_insert_iff.mp hx with rfl | hx1
        · exact Nat.le_refl _
        · have hxn : x = n + 1 := mem_singleton_iff.mp hx1
          omega
      exact ((Set.finite_le_nat x).image pairSet).subset hsub
  obtain ⟨𝒪', _, h𝒪'_ub, href, hmult⟩ := h0 h𝒪_cov h𝒪_ub
  rcases refines_iff.mp href (pairSet 0) ⟨0, rfl⟩ with ⟨O, hO, h01⟩
  have hall : ∀ n : ℕ, n ∈ O := by
    intro n; induction n with
    | zero => exact h01 (Or.inl rfl)
    | succ k ih =>
      rcases refines_iff.mp href (pairSet k) ⟨k, rfl⟩ with ⟨O', hO', hk⟩
      have hle1 : {W ∈ 𝒪' | k ∈ W}.encard ≤ 1 := by
        simpa using hasMultiplicityLE_iff.mp hmult k
      have heq : O' = O :=
        Set.encard_le_one_iff.mp hle1 O' O ⟨hO', hk (Or.inl rfl)⟩ ⟨hO, ih⟩
      exact heq ▸ hk (Or.inr (mem_singleton (k + 1)))
  have hO_univ : O = Set.univ := eq_univ_of_forall hall
  have hO_fin : O.Finite :=
    isLSRBounded_topologicalLSR_onePoint_discrete_iff.mp (h𝒪'_ub.isLSRBounded hO)
  exact infinite_univ (hO_univ ▸ hO_fin)

/-- For discrete $\mathbb{N}$ embedded in its one-point compactification `OnePoint ℕ`,
$\mathrm{asdim}_{\mathfrak{C}_{\mathrm{OnePoint}\,\mathbb{N}}} \mathbb{N} = 1$. -/
theorem lsrAsymptoticDim_onePoint_nat :
    lsrAsymptoticDim (topologicalLSR (OnePoint.some : ℕ → OnePoint ℕ)) = 1 :=
  (lsrAsymptoticDim_eq_succ_iff (n := 0)).mpr
    ⟨hasLSRAsymptoticDimLE_one_onePoint_nat, not_hasLSRAsymptoticDimLE_zero_onePoint_nat⟩

end OnePointNatExample

end Papers.arxiv_2301_09092
