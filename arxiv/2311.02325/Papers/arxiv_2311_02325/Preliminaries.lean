module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sugata Adhya, A. Deb Ray, "Lebesgue
   Property and $G$-completeness in Generalized Quasi-uniform Spaces", arXiv:2311.02325,
   https://arxiv.org/abs/2311.02325. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.UniformSpace.QuasiUniformity
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UrysohnsLemma

/-!
# Preliminaries on Generalized Topologies and Generalized Quasi-Uniform Spaces

This module formalizes Section 2 (Preliminaries) of Sugata Adhya and A. Deb Ray, *Lebesgue
Property and $G$-completeness in Generalized Quasi-uniform Spaces* (`arXiv:2311.02325v1`) under
standard Lean axioms.

It develops Császár's generalized topologies and supratopologies, generalized neighborhoods and
generalized continuity, the Wu–Zhu generalized product topology, Deb Ray and Bhowmik's generalized
quasi-uniformities ($g$-quasi uniformities) and their bases, $g$-quasi uniform continuity, the
induced supratopology $\mu(\mathcal{U})$ and the Pervin-type compatible $g$-quasi uniformity
$\mathcal{U}_\mu$ on a supratopology, the product $g$-quasi uniformity on an arbitrary family, and
the classical metric notions of Lebesgue (Atsuji) spaces, pseudo-Cauchy sequences, $G$-Cauchy
sequences, and weak $G$-completeness, including the Kundu–Jain / Toader characterization of metric
Lebesgue spaces via clustering of distinct-term pseudo-Cauchy sequences.

## Main declarations

- `IsGeneralizedTopology`, `IsSupratopology`, `IsGenNhds`, `IsGenContinuous`: generalized
  topologies, supratopologies, $\mu$-neighborhoods, and generalized continuity.
- `genProdSubbase`, `genProdTopology`, `genProdTopology_minimal`: Wu–Zhu generalized product
  topology, base property, and universal minimality.
- `IsGenQuasiUniformity`, `IsGenQuasiUniformityBase`, `genQuasiUniformityOfBase`,
  `IsGenQuasiUniformContinuous`: $g$-quasi uniformities, bases, and $g$-quasi uniform continuity.
- `inducedSupratopology`, `supratopologyGenQuasiUniformity`: induced supratopology
  $\mu(\mathcal{U})$ and compatible $g$-quasi uniformization $\mathcal{U}_\mu$.
- `prodGenQuasiUniformityBase`, `prodGenQuasiUniformity`: product $g$-quasi uniformity and
  compatibility with `genProdTopology`.
- `IsMetricLebesgue`, `IsMetricPseudoCauchy`, `IsMetricGCauchy`, `IsMetricWeakGComplete`,
  `IsMetricClusterWeakGComplete`: metric Lebesgue, pseudo-Cauchy, and $G$-Cauchy preliminaries.

## Source correspondence

* `main.tex`, Section 2 (lines 70–143):
  - Definition 2.1 & paragraph (lines 74–79): `IsGeneralizedTopology`, `IsSupratopology`,
    `isSupratopology_setOf_isOpen`, `isGeneralizedTopology_setOf_isOpen`, `IsGenNhds`,
    `isGenNhds_setOf_isOpen_iff`, `IsGenContinuous`, `isGenContinuous_id`, `IsGenContinuous.comp`,
    `IsGenContinuous.preimage_isGenNhds`, `isGenContinuous_setOf_isOpen_iff`.
  - Definition 2.2 (lines 80–82): `genProdSubbase`, `genProdTopology`, `subset_genProdTopology`,
    `preimage_eval_mem_genProdTopology`, `isGeneralizedTopology_genProdTopology`,
    `isGenContinuous_eval_genProdTopology`, `genProdTopology_minimal`, `genProdTopology_eq_sInter`,
    `mem_genProdTopology_iff_forall_exists_subbase`, `isSupratopology_genProdTopology`.
  - Definition 2.3 (lines 86–90): `IsGenQuasiUniformity`, `IsQuasiUniformity.isGenQuasiUniformity`,
    `isGenQuasiUniformity_uniformity`, `exists_isGenQuasiUniformity_and_not_isQuasiUniformity`,
    `IsGenQuasiUniformityBase`.
  - Theorem 2.4 (lines 92–96): `genQuasiUniformityOfBase`,
    `isGenQuasiUniformity_genQuasiUniformityOfBase`,
    `isGenQuasiUniformityBase_genQuasiUniformityOfBase`,
    `IsGenQuasiUniformity.eq_genQuasiUniformityOfBase`,
    `exists_isGenQuasiUniformity_isGenQuasiUniformityBase_iff`.
  - Definition 2.5 (lines 98–102): `IsGenQuasiUniformContinuous`,
    `isGenQuasiUniformContinuous_iff_isEntourageUniformContinuous`,
    `isGenQuasiUniformContinuous_uniformity_iff`, `isGenQuasiUniformContinuous_id`,
    `IsGenQuasiUniformContinuous.comp`.
  - Theorem 2.6 (`\label{th554}`, lines 104–106): `inducedSupratopology`,
    `mem_inducedSupratopology_uniformity_iff`, `inducedSupratopology_uniformity`,
    `isGenNhds_inducedSupratopology_uniformity_iff`,
    `IsGenQuasiUniformity.exists_mem_inducedSupratopology_subset_entouragePointBall`,
    `IsGenQuasiUniformity.isGenNhds_inducedSupratopology_entouragePointBall`,
    `IsGenQuasiUniformity.isGenNhds_inducedSupratopology_iff`,
    `IsGenQuasiUniformity.isSupratopology_inducedSupratopology`, `supratopologyEntourage`,
    `supratopologyBase`, `supratopologyGenQuasiUniformity`,
    `IsSupratopology.isGenQuasiUniformity_supratopologyGenQuasiUniformity`,
    `IsSupratopology.isGenQuasiUniformityBase_supratopologyBase`,
    `IsSupratopology.inducedSupratopology_supratopologyGenQuasiUniformity`.
  - Theorem 2.7 (`\label{thm554p}`, lines 108–114):
    `IsGenContinuous.isGenQuasiUniformContinuous_supratopologyGenQuasiUniformity`,
    `IsGenQuasiUniformContinuous.isGenContinuous_inducedSupratopology`.
  - Theorem 2.8 (`\label{th120223}`, lines 116–118) & Definition 2.9 (lines 120–122):
    `prodGenQuasiUniformityBase`, `prodGenQuasiUniformity`,
    `isGenQuasiUniformity_prodGenQuasiUniformity`,
    `isGenQuasiUniformityBase_prodGenQuasiUniformityBase`,
    `isGenQuasiUniformContinuous_eval_prodGenQuasiUniformity`,
    `inducedSupratopology_prodGenQuasiUniformity_eq_genProdTopology`.
  - Definitions 2.10–2.11 & Theorem 2.12 (lines 126–136): `IsMetricLebesgue`,
    `isMetricLebesgue_of_compactSpace`, `IsMetricPseudoCauchy`,
    `isMetricPseudoCauchy_iff_uniformity`, `isMetricPseudoCauchy_iff_uniformity_ge`,
    `mapClusterPt_atTop_iff_forall_pos_exists_ge_dist_lt`,
    `isMetricLebesgue_iff_forall_pseudoCauchy_injective_exists_clusterPt`.
  - Definition 2.13 & closing remark (lines 138–143): `IsMetricGCauchy`,
    `isMetricGCauchy_iff_forall_pos`, `isMetricGCauchy_iff_tendsto_succ`,
    `isMetricGCauchy_iff_uniformity`, `IsMetricWeakGComplete`,
    `completeSpace_of_isMetricWeakGComplete`, `IsMetricClusterWeakGComplete`,
    `isMetricClusterWeakGComplete_of_compactSpace`, `not_isMetricWeakGComplete_unitInterval`.

## Formalization Notes

- In `main.tex` line 95 (Theorem 2.4), the set comprehension
  `\{V \subset X : B \subset V \text{ for some } B \in \mathcal{B}\}` has a minor typographic slip
  writing `V \subset X` in place of `V \subset X \times X` (since `B \in \mathcal{B} \subset
  \mathcal{P}(X \times X)` and a $g$-quasi uniformity on $X$ consists of subsets of $X \times X$
  by Definition 2.3); `genQuasiUniformityOfBase` types `V : Set (X × X)`.
- In Definition 2.13 (line 140), a metric space is termed "weak $G$-complete" when every $G$-Cauchy
  sequence *converges* (distinguished in Section 3, Definition 3.5(v) vs. 3.5(vi), as
  *$G$-completeness*, while *weak $G$-completeness* requires every $G$-Cauchy sequence to have a
  *cluster point*), followed on line 142 by the remark that weak $G$-completeness lies between
  compactness and completeness of metric spaces. Under the convergence wording of line 140, the
  compact interval $[0, 1]$ is not weak $G$-complete (`not_isMetricWeakGComplete_unitInterval`),
  whereas under the cluster-point formulation (`IsMetricClusterWeakGComplete`) every compact metric
  space satisfies the property (`isMetricClusterWeakGComplete_of_compactSpace`).
- Definitions 2.1, 2.3 and Theorems 2.4, 2.6, 2.7 hold on arbitrary types `X` without requiring
  `[Nonempty X]`; Theorem 2.8 makes the standard index-set nonemptiness assumption `[Nonempty I]`
  explicit so that the product base $\mathcal{B}$ is nonempty as required by Definition 2.3.
-/

@[expose] public section

namespace Papers.arxiv_2311_02325

/-! ### Generalized topologies, supratopologies, neighborhoods, and continuity -/

section GeneralizedTopologies

variable {X Y Z : Type*}

/-- A collection $\mu$ of subsets of $X$ is a *generalized topology* on $X$ if $\emptyset \in \mu$
and $\mu$ is closed under arbitrary unions. -/
def IsGeneralizedTopology (μ : Set (Set X)) : Prop := ∅ ∈ μ ∧ ∀ S : Set (Set X), S ⊆ μ → ⋃₀ S ∈ μ

/-- Definitional unfolding of `IsGeneralizedTopology`. -/
lemma isGeneralizedTopology_def (μ : Set (Set X)) :
    IsGeneralizedTopology μ = (∅ ∈ μ ∧ ∀ S : Set (Set X), S ⊆ μ → ⋃₀ S ∈ μ) := rfl

/-- Characterization of `IsGeneralizedTopology` via $\emptyset \in \mu$ and `sUnion` closure. -/
@[grind =] lemma isGeneralizedTopology_iff {μ : Set (Set X)} :
    IsGeneralizedTopology μ ↔ ∅ ∈ μ ∧ ∀ S : Set (Set X), S ⊆ μ → ⋃₀ S ∈ μ := Iff.rfl

/-- The empty set belongs to any generalized topology. -/
lemma IsGeneralizedTopology.empty_mem {μ : Set (Set X)} (hμ : IsGeneralizedTopology μ) : ∅ ∈ μ :=
  hμ.1

/-- Any generalized topology is closed under arbitrary set-system unions `⋃₀`. -/
lemma IsGeneralizedTopology.sUnion_mem {μ : Set (Set X)} (hμ : IsGeneralizedTopology μ)
    {S : Set (Set X)} (hS : S ⊆ μ) : ⋃₀ S ∈ μ := hμ.2 S hS

/-- Any generalized topology is closed under indexed unions `⋃ i, f i`. -/
lemma IsGeneralizedTopology.iUnion_mem {ι : Sort*} {μ : Set (Set X)}
    (hμ : IsGeneralizedTopology μ) {f : ι → Set X} (hf : ∀ i, f i ∈ μ) : (⋃ i, f i) ∈ μ := by
  rw [← Set.sUnion_range]; exact hμ.sUnion_mem (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- Any generalized topology is closed under bounded indexed unions `⋃ i ∈ s, f i`. -/
lemma IsGeneralizedTopology.biUnion_mem {ι : Type*} {μ : Set (Set X)}
    (hμ : IsGeneralizedTopology μ) {s : Set ι} {f : ι → Set X} (hf : ∀ i ∈ s, f i ∈ μ) :
    (⋃ i ∈ s, f i) ∈ μ := by
  refine hμ.iUnion_mem fun i ↦ ?_
  by_cases hi : i ∈ s
  · simpa [hi] using hf i hi
  · simp [hi, hμ.empty_mem]

/-- Any generalized topology is closed under binary unions. -/
lemma IsGeneralizedTopology.union_mem {μ : Set (Set X)} (hμ : IsGeneralizedTopology μ)
    {U V : Set X} (hU : U ∈ μ) (hV : V ∈ μ) : U ∪ V ∈ μ := by
  rw [Set.union_eq_iUnion]; exact hμ.iUnion_mem fun b ↦ by cases b <;> assumption

/-- A collection $\mu$ of subsets of $X$ is a *supratopology* on $X$ if it is a generalized
topology containing `Set.univ`. -/
def IsSupratopology (μ : Set (Set X)) : Prop := IsGeneralizedTopology μ ∧ Set.univ ∈ μ

/-- Definitional unfolding of `IsSupratopology`. -/
lemma isSupratopology_def (μ : Set (Set X)) :
    IsSupratopology μ = (IsGeneralizedTopology μ ∧ Set.univ ∈ μ) := rfl

/-- Characterization of `IsSupratopology` as a generalized topology containing `Set.univ`. -/
@[grind =] lemma isSupratopology_iff {μ : Set (Set X)} :
    IsSupratopology μ ↔ IsGeneralizedTopology μ ∧ Set.univ ∈ μ := Iff.rfl

/-- Every supratopology is a generalized topology. -/
lemma IsSupratopology.isGeneralizedTopology {μ : Set (Set X)} (hμ : IsSupratopology μ) :
    IsGeneralizedTopology μ := hμ.1

/-- The entire space `Set.univ` belongs to any supratopology. -/
lemma IsSupratopology.univ_mem {μ : Set (Set X)} (hμ : IsSupratopology μ) : Set.univ ∈ μ := hμ.2

/-- The empty set belongs to any supratopology. -/
lemma IsSupratopology.empty_mem {μ : Set (Set X)} (hμ : IsSupratopology μ) : ∅ ∈ μ :=
  hμ.1.empty_mem

/-- On any topological space $X$, the collection of open subsets forms a supratopology. -/
theorem isSupratopology_setOf_isOpen (X : Type*) [TopologicalSpace X] :
    IsSupratopology {U : Set X | IsOpen U} :=
  ⟨⟨isOpen_empty, fun _ hS ↦ isOpen_sUnion hS⟩, isOpen_univ⟩

/-- On any topological space $X$, the collection of open subsets forms a generalized topology. -/
theorem isGeneralizedTopology_setOf_isOpen (X : Type*) [TopologicalSpace X] :
    IsGeneralizedTopology {U : Set X | IsOpen U} :=
  (isSupratopology_setOf_isOpen X).isGeneralizedTopology

/-- A subset $A \subseteq X$ is a *generalized neighborhood* (or *$\mu$-neighborhood*) of $a \in X$
if $a \in U \subseteq A$ for some $U \in \mu$. -/
def IsGenNhds (μ : Set (Set X)) (a : X) (A : Set X) : Prop := ∃ U ∈ μ, a ∈ U ∧ U ⊆ A

/-- Definitional unfolding of `IsGenNhds`. -/
lemma isGenNhds_def (μ : Set (Set X)) (a : X) (A : Set X) :
    IsGenNhds μ a A = (∃ U ∈ μ, a ∈ U ∧ U ⊆ A) := rfl

/-- Characterization of `IsGenNhds μ a A` via an open witness $U \in \mu$. -/
@[grind =] lemma isGenNhds_iff {μ : Set (Set X)} {a : X} {A : Set X} :
    IsGenNhds μ a A ↔ ∃ U ∈ μ, a ∈ U ∧ U ⊆ A := Iff.rfl

/-- Every $\mu$-neighborhood of $a$ contains $a$. -/
lemma IsGenNhds.mem {μ : Set (Set X)} {a : X} {A : Set X} (h : IsGenNhds μ a A) : a ∈ A := by
  rcases h with ⟨U, _, haU, hUA⟩; exact hUA haU

/-- Any superset of a $\mu$-neighborhood of $a$ is a $\mu$-neighborhood of $a$. -/
lemma IsGenNhds.mono {μ : Set (Set X)} {a : X} {A B : Set X} (h : IsGenNhds μ a A)
    (hAB : A ⊆ B) : IsGenNhds μ a B := by
  rcases h with ⟨U, hU, haU, hUA⟩; exact ⟨U, hU, haU, hUA.trans hAB⟩

/-- Any generalized open set $U \in \mu$ containing $a$ is a $\mu$-neighborhood of $a$. -/
lemma isGenNhds_of_mem {μ : Set (Set X)} {a : X} {U : Set X} (hU : U ∈ μ) (ha : a ∈ U) :
    IsGenNhds μ a U := ⟨U, hU, ha, Set.Subset.rfl⟩

/-- In a supratopology $\mu$, `Set.univ` is a $\mu$-neighborhood of every point. -/
lemma IsSupratopology.isGenNhds_univ {μ : Set (Set X)} (hμ : IsSupratopology μ) (a : X) :
    IsGenNhds μ a Set.univ := isGenNhds_of_mem hμ.univ_mem (Set.mem_univ a)

/-- Generalized neighborhoods for `{U | IsOpen U}` coincide with `A ∈ nhds a`. -/
theorem isGenNhds_setOf_isOpen_iff [TopologicalSpace X] {a : X} {A : Set X} :
    IsGenNhds {U : Set X | IsOpen U} a A ↔ A ∈ nhds a := by
  rw [isGenNhds_iff, mem_nhds_iff]
  exact ⟨fun ⟨U, hUo, haU, hUA⟩ ↦ ⟨U, hUA, hUo, haU⟩,
    fun ⟨U, hUA, hUo, haU⟩ ↦ ⟨U, hUo, haU, hUA⟩⟩

/-- A map $f : X \to Y$ between generalized topological spaces is *generalized continuous* if
$f^{-1}(G) \in \mu$ for every $G \in \mu'$. -/
def IsGenContinuous (μ : Set (Set X)) (μ' : Set (Set Y)) (f : X → Y) : Prop :=
  ∀ G ∈ μ', f ⁻¹' G ∈ μ

/-- Definitional unfolding of `IsGenContinuous`. -/
lemma isGenContinuous_def (μ : Set (Set X)) (μ' : Set (Set Y)) (f : X → Y) :
    IsGenContinuous μ μ' f = (∀ G ∈ μ', f ⁻¹' G ∈ μ) := rfl

/-- Characterization of `IsGenContinuous` via preimages of generalized open sets. -/
@[grind =] lemma isGenContinuous_iff {μ : Set (Set X)} {μ' : Set (Set Y)} {f : X → Y} :
    IsGenContinuous μ μ' f ↔ ∀ G ∈ μ', f ⁻¹' G ∈ μ := Iff.rfl

/-- The identity map on $(X, \mu)$ is generalized continuous. -/
lemma isGenContinuous_id (μ : Set (Set X)) : IsGenContinuous μ μ id := fun _ hG ↦ hG

/-- Generalized continuity is preserved under composition of maps. -/
lemma IsGenContinuous.comp {μ : Set (Set X)} {μ' : Set (Set Y)} {μ'' : Set (Set Z)}
    {f : X → Y} {g : Y → Z} (hg : IsGenContinuous μ' μ'' g) (hf : IsGenContinuous μ μ' f) :
    IsGenContinuous μ μ'' (g ∘ f) := fun G hG ↦ hf (g ⁻¹' G) (hg G hG)

/-- Pulling back a $\mu'$-neighborhood of $f(x)$ along a generalized continuous map $f$ yields a
$\mu$-neighborhood of $x$. -/
lemma IsGenContinuous.preimage_isGenNhds {μ : Set (Set X)} {μ' : Set (Set Y)} {f : X → Y}
    (hf : IsGenContinuous μ μ' f) {x : X} {B : Set Y} (hB : IsGenNhds μ' (f x) B) :
    IsGenNhds μ x (f ⁻¹' B) := by
  rcases hB with ⟨V, hV, hfxV, hVB⟩; exact ⟨f ⁻¹' V, hf V hV, hfxV, Set.preimage_mono hVB⟩

/-- Between topological spaces, `IsGenContinuous` on open sets coincides with `Continuous`. -/
theorem isGenContinuous_setOf_isOpen_iff [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    IsGenContinuous {U : Set X | IsOpen U} {V : Set Y | IsOpen V} f ↔ Continuous f :=
  continuous_def.symm

end GeneralizedTopologies

/-! ### Generalized product topology (Wu and Zhu) -/

section GeneralizedProductTopology

variable {I : Type*} {Z : I → Type*}

/-- The canonical base $\{\pi_i^{-1}(V_i) \mid i \in I,\ V_i \in \mu_i\}$ generating the Wu–Zhu
generalized product topology on $\prod_{i \in I} Z_i$. -/
def genProdSubbase (μ : ∀ i, Set (Set (Z i))) : Set (Set (∀ i, Z i)) :=
  {W | ∃ i : I, ∃ V ∈ μ i, W = Function.eval i ⁻¹' V}

/-- Definitional unfolding of `genProdSubbase`. -/
lemma genProdSubbase_def (μ : ∀ i, Set (Set (Z i))) :
    genProdSubbase μ = {W | ∃ i : I, ∃ V ∈ μ i, W = Function.eval i ⁻¹' V} := rfl

/-- Membership characterization for `genProdSubbase μ`. -/
@[simp, grind =] lemma mem_genProdSubbase_iff {μ : ∀ i, Set (Set (Z i))} {W : Set (∀ i, Z i)} :
    W ∈ genProdSubbase μ ↔ ∃ i : I, ∃ V ∈ μ i, W = Function.eval i ⁻¹' V := Iff.rfl

/-- The Wu–Zhu *generalized product topology* on $\prod_{i \in I} Z_i$, consisting of arbitrary
unions of coordinate preimages $\pi_i^{-1}(V_i)$ with $V_i \in \mu_i$. -/
def genProdTopology (μ : ∀ i, Set (Set (Z i))) : Set (Set (∀ i, Z i)) :=
  {W | ∃ S ⊆ genProdSubbase μ, W = ⋃₀ S}

/-- Definitional unfolding of `genProdTopology`. -/
lemma genProdTopology_def (μ : ∀ i, Set (Set (Z i))) :
    genProdTopology μ = {W | ∃ S ⊆ genProdSubbase μ, W = ⋃₀ S} := rfl

/-- Membership characterization for `genProdTopology μ`. -/
@[grind =] lemma mem_genProdTopology_iff {μ : ∀ i, Set (Set (Z i))} {W : Set (∀ i, Z i)} :
    W ∈ genProdTopology μ ↔ ∃ S ⊆ genProdSubbase μ, W = ⋃₀ S := Iff.rfl

/-- Every coordinate-preimage generator belongs to `genProdTopology μ`. -/
lemma subset_genProdTopology (μ : ∀ i, Set (Set (Z i))) :
    genProdSubbase μ ⊆ genProdTopology μ :=
  fun B hB ↦ ⟨{B}, Set.singleton_subset_iff.mpr hB, (Set.sUnion_singleton B).symm⟩

/-- For any $i \in I$ and $V \in \mu_i$, $\pi_i^{-1}(V)$ belongs to `genProdTopology μ`. -/
lemma preimage_eval_mem_genProdTopology {μ : ∀ i, Set (Set (Z i))} {i : I} {V : Set (Z i)}
    (hV : V ∈ μ i) : Function.eval i ⁻¹' V ∈ genProdTopology μ :=
  subset_genProdTopology μ ⟨i, V, hV, rfl⟩

/-- For any family $\mu_i$, `genProdTopology μ` is a generalized topology on $\prod_{i \in I}
Z_i$. -/
theorem isGeneralizedTopology_genProdTopology (μ : ∀ i, Set (Set (Z i))) :
    IsGeneralizedTopology (genProdTopology μ) := by
  refine ⟨⟨∅, Set.empty_subset _, Set.sUnion_empty.symm⟩, fun 𝒯 h𝒯 ↦ ?_⟩
  refine ⟨{B ∈ genProdSubbase μ | ∃ W ∈ 𝒯, B ⊆ W}, fun _ hB ↦ hB.1, ?_⟩
  ext z
  simp only [Set.mem_sUnion]
  constructor
  · rintro ⟨W, hW𝒯, hzW⟩
    rcases h𝒯 hW𝒯 with ⟨S, hS, rfl⟩
    rcases Set.mem_sUnion.mp hzW with ⟨B, hBS, hzB⟩
    exact ⟨B, ⟨hS hBS, ⋃₀ S, hW𝒯, Set.subset_sUnion_of_mem hBS⟩, hzB⟩
  · rintro ⟨B, ⟨_, W, hW𝒯, hBW⟩, hzB⟩
    exact ⟨W, hW𝒯, hBW hzB⟩

/-- Every coordinate projection `Function.eval i` is generalized continuous from
`genProdTopology μ` to `μ i`. -/
theorem isGenContinuous_eval_genProdTopology (μ : ∀ i, Set (Set (Z i))) (i : I) :
    IsGenContinuous (genProdTopology μ) (μ i) (Function.eval i) :=
  fun _ hV ↦ preimage_eval_mem_genProdTopology hV

/-- Minimality universal property: `genProdTopology μ` is contained in every generalized topology
$\nu$ on $\prod_{i \in I} Z_i$ making every coordinate projection generalized continuous. -/
theorem genProdTopology_minimal {μ : ∀ i, Set (Set (Z i))} {ν : Set (Set (∀ i, Z i))}
    (hν : IsGeneralizedTopology ν)
    (hcont : ∀ i, IsGenContinuous ν (μ i) (Function.eval i)) :
    genProdTopology μ ⊆ ν := by
  rintro W ⟨S, hS, rfl⟩
  refine hν.sUnion_mem fun B hBS ↦ ?_
  rcases hS hBS with ⟨i, V, hV, rfl⟩
  exact hcont i V hV

/-- `genProdTopology μ` equals the intersection of all generalized topologies on $\prod_{i \in I}
Z_i$ making every projection `Function.eval i` generalized continuous. -/
theorem genProdTopology_eq_sInter (μ : ∀ i, Set (Set (Z i))) :
    genProdTopology μ =
      ⋂₀ {ν : Set (Set (∀ i, Z i)) |
        IsGeneralizedTopology ν ∧ ∀ i, IsGenContinuous ν (μ i) (Function.eval i)} := by
  refine Set.Subset.antisymm
    (Set.subset_sInter fun ν ⟨hν, hcont⟩ ↦ genProdTopology_minimal hν hcont) fun W hW ↦ ?_
  exact Set.mem_sInter.mp hW _
    ⟨isGeneralizedTopology_genProdTopology μ, isGenContinuous_eval_genProdTopology μ⟩

/-- Pointwise base characterization of `genProdTopology μ`: a subset $W$ belongs to
`genProdTopology μ` if and only if every $z \in W$ belongs to some generator
$B \in \mathrm{genProdSubbase}(\mu)$ contained in $W$. -/
theorem mem_genProdTopology_iff_forall_exists_subbase {μ : ∀ i, Set (Set (Z i))}
    {W : Set (∀ i, Z i)} :
    W ∈ genProdTopology μ ↔ ∀ z ∈ W, ∃ B ∈ genProdSubbase μ, z ∈ B ∧ B ⊆ W := by
  constructor
  · rintro ⟨S, hS, rfl⟩ z ⟨B, hBS, hzB⟩
    exact ⟨B, hS hBS, hzB, Set.subset_sUnion_of_mem hBS⟩
  · intro h
    refine ⟨{B ∈ genProdSubbase μ | B ⊆ W}, fun _ hB ↦ hB.1, Set.Subset.antisymm ?_ ?_⟩
    · intro z hz
      rcases h z hz with ⟨B, hBsub, hzB, hBW⟩
      exact Set.mem_sUnion.mpr ⟨B, ⟨hBsub, hBW⟩, hzB⟩
    · exact Set.sUnion_subset fun _ hB ↦ hB.2

/-- Over a nonempty index type $I$, the Wu–Zhu generalized product of supratopologies is a
supratopology. -/
theorem isSupratopology_genProdTopology [Nonempty I] {μ : ∀ i, Set (Set (Z i))}
    (hμ : ∀ i, IsSupratopology (μ i)) : IsSupratopology (genProdTopology μ) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine ⟨isGeneralizedTopology_genProdTopology μ, ?_⟩
  simpa using preimage_eval_mem_genProdTopology (hμ i₀).univ_mem

end GeneralizedProductTopology

/-! ### Generalized quasi-uniformities, bases, and base generation -/

section GeneralizedQuasiUniformities

variable {X Y Z : Type*}

/-- A nonempty family $\mathcal{U}$ of subsets of $X \times X$ is a *generalized quasi-uniformity*
(or *$g$-quasi uniformity*) on $X$ if every member contains $\Delta_X$, $\mathcal{U}$ is upward
closed under supersets, and every $U \in \mathcal{U}$ admits $V \in \mathcal{U}$ with
$V \circ V \subseteq U$. -/
def IsGenQuasiUniformity (𝒰 : Set (Set (X × X))) : Prop :=
  𝒰.Nonempty ∧ (∀ U ∈ 𝒰, Set.diagonal X ⊆ U) ∧
    (∀ U ∈ 𝒰, ∀ V : Set (X × X), U ⊆ V → V ∈ 𝒰) ∧
    (∀ U ∈ 𝒰, ∃ V ∈ 𝒰, entourageComp V V ⊆ U)

/-- Definitional unfolding of `IsGenQuasiUniformity`. -/
lemma isGenQuasiUniformity_def (𝒰 : Set (Set (X × X))) :
    IsGenQuasiUniformity 𝒰 =
      (𝒰.Nonempty ∧ (∀ U ∈ 𝒰, Set.diagonal X ⊆ U) ∧
        (∀ U ∈ 𝒰, ∀ V : Set (X × X), U ⊆ V → V ∈ 𝒰) ∧
        (∀ U ∈ 𝒰, ∃ V ∈ 𝒰, entourageComp V V ⊆ U)) := rfl

/-- Characterization of `IsGenQuasiUniformity`. -/
@[grind =] lemma isGenQuasiUniformity_iff {𝒰 : Set (Set (X × X))} :
    IsGenQuasiUniformity 𝒰 ↔
      𝒰.Nonempty ∧ (∀ U ∈ 𝒰, Set.diagonal X ⊆ U) ∧
        (∀ U ∈ 𝒰, ∀ V : Set (X × X), U ⊆ V → V ∈ 𝒰) ∧
        (∀ U ∈ 𝒰, ∃ V ∈ 𝒰, entourageComp V V ⊆ U) := Iff.rfl

/-- Every generalized quasi-uniformity is nonempty. -/
lemma IsGenQuasiUniformity.nonempty {𝒰 : Set (Set (X × X))} (h𝒰 : IsGenQuasiUniformity 𝒰) :
    𝒰.Nonempty := h𝒰.1

/-- Every member of a generalized quasi-uniformity contains $\Delta_X$. -/
lemma IsGenQuasiUniformity.diagonal_subset {𝒰 : Set (Set (X × X))} (h𝒰 : IsGenQuasiUniformity 𝒰)
    {U : Set (X × X)} (hU : U ∈ 𝒰) : Set.diagonal X ⊆ U := h𝒰.2.1 U hU

/-- Every member of a generalized quasi-uniformity is an entourage (`IsEntourage`). -/
lemma IsGenQuasiUniformity.isEntourage {𝒰 : Set (Set (X × X))} (h𝒰 : IsGenQuasiUniformity 𝒰)
    {U : Set (X × X)} (hU : U ∈ 𝒰) : IsEntourage U := isEntourage_iff.mpr (h𝒰.diagonal_subset hU)

/-- Every member of a generalized quasi-uniformity contains $(x, x)$ for all $x \in X$. -/
lemma IsGenQuasiUniformity.refl_of_mem {𝒰 : Set (Set (X × X))} (h𝒰 : IsGenQuasiUniformity 𝒰)
    {U : Set (X × X)} (hU : U ∈ 𝒰) (x : X) : (x, x) ∈ U := (h𝒰.isEntourage hU).refl x

/-- Any superset of a member of a generalized quasi-uniformity belongs to the family. -/
lemma IsGenQuasiUniformity.mem_of_superset {𝒰 : Set (Set (X × X))} (h𝒰 : IsGenQuasiUniformity 𝒰)
    {U V : Set (X × X)} (hU : U ∈ 𝒰) (hUV : U ⊆ V) : V ∈ 𝒰 := h𝒰.2.2.1 U hU V hUV

/-- The universal relation $X \times X$ belongs to every generalized quasi-uniformity. -/
lemma IsGenQuasiUniformity.univ_mem {𝒰 : Set (Set (X × X))} (h𝒰 : IsGenQuasiUniformity 𝒰) :
    Set.univ ∈ 𝒰 := by
  rcases h𝒰.nonempty with ⟨U, hU⟩; exact h𝒰.mem_of_superset hU (Set.subset_univ U)

/-- Every member $U$ of a generalized quasi-uniformity admits $V \in \mathcal{U}$ with
$V \circ V \subseteq U$. -/
lemma IsGenQuasiUniformity.exists_comp_subset {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsGenQuasiUniformity 𝒰) {U : Set (X × X)} (hU : U ∈ 𝒰) :
    ∃ V ∈ 𝒰, entourageComp V V ⊆ U := h𝒰.2.2.2 U hU

/-- Every quasi-uniformity (`IsQuasiUniformity`) is a generalized quasi-uniformity. -/
theorem IsQuasiUniformity.isGenQuasiUniformity {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsQuasiUniformity 𝒰) : IsGenQuasiUniformity 𝒰 :=
  ⟨h𝒰.isPreUniformity.nonempty,
    fun _ hU ↦ isEntourage_iff.mp (h𝒰.isPreUniformity.isEntourage hU),
    fun _ hU _ hUV ↦ h𝒰.isPreUniformity.mem_of_superset hU hUV,
    fun _ hU ↦ h𝒰.exists_comp_subset hU⟩

/-- For any `UniformSpace X`, `(uniformity X).sets` forms a generalized quasi-uniformity on $X$. -/
theorem isGenQuasiUniformity_uniformity (X : Type*) [UniformSpace X] :
    IsGenQuasiUniformity (uniformity X).sets :=
  IsQuasiUniformity.isGenQuasiUniformity (isQuasiUniformity_uniformity X)

/-- A nonempty subfamily $\mathcal{B} \subseteq \mathcal{U}$ is a *base* for $\mathcal{U}$ if every
$V \in \mathcal{U}$ contains some $B \in \mathcal{B}$. -/
def IsGenQuasiUniformityBase (𝒰 ℬ : Set (Set (X × X))) : Prop :=
  ℬ.Nonempty ∧ ℬ ⊆ 𝒰 ∧ ∀ V ∈ 𝒰, ∃ B ∈ ℬ, B ⊆ V

/-- Definitional unfolding of `IsGenQuasiUniformityBase`. -/
lemma isGenQuasiUniformityBase_def (𝒰 ℬ : Set (Set (X × X))) :
    IsGenQuasiUniformityBase 𝒰 ℬ = (ℬ.Nonempty ∧ ℬ ⊆ 𝒰 ∧ ∀ V ∈ 𝒰, ∃ B ∈ ℬ, B ⊆ V) := rfl

/-- Characterization of `IsGenQuasiUniformityBase`. -/
@[grind =] lemma isGenQuasiUniformityBase_iff {𝒰 ℬ : Set (Set (X × X))} :
    IsGenQuasiUniformityBase 𝒰 ℬ ↔ ℬ.Nonempty ∧ ℬ ⊆ 𝒰 ∧ ∀ V ∈ 𝒰, ∃ B ∈ ℬ, B ⊆ V := Iff.rfl

/-- Every base for a generalized quasi-uniformity is nonempty. -/
lemma IsGenQuasiUniformityBase.nonempty {𝒰 ℬ : Set (Set (X × X))}
    (hℬ : IsGenQuasiUniformityBase 𝒰 ℬ) : ℬ.Nonempty := hℬ.1

/-- Every base for $\mathcal{U}$ is contained in $\mathcal{U}$. -/
lemma IsGenQuasiUniformityBase.subset {𝒰 ℬ : Set (Set (X × X))}
    (hℬ : IsGenQuasiUniformityBase 𝒰 ℬ) : ℬ ⊆ 𝒰 := hℬ.2.1

/-- Every member of $\mathcal{U}$ contains a member of its base $\mathcal{B}$. -/
lemma IsGenQuasiUniformityBase.exists_subset {𝒰 ℬ : Set (Set (X × X))}
    (hℬ : IsGenQuasiUniformityBase 𝒰 ℬ) {V : Set (X × X)} (hV : V ∈ 𝒰) :
    ∃ B ∈ ℬ, B ⊆ V := hℬ.2.2 V hV

/-- The upward-closed family $\{V \subseteq X \times X \mid \exists B \in \mathcal{B},\ B \subseteq
V\}$ generated by a collection $\mathcal{B}$ of binary relations on $X$. -/
def genQuasiUniformityOfBase (ℬ : Set (Set (X × X))) : Set (Set (X × X)) :=
  {V : Set (X × X) | ∃ B ∈ ℬ, B ⊆ V}

/-- Definitional unfolding of `genQuasiUniformityOfBase`. -/
lemma genQuasiUniformityOfBase_def (ℬ : Set (Set (X × X))) :
    genQuasiUniformityOfBase ℬ = {V : Set (X × X) | ∃ B ∈ ℬ, B ⊆ V} := rfl

/-- Membership characterization for `genQuasiUniformityOfBase ℬ`. -/
@[simp, grind =] lemma mem_genQuasiUniformityOfBase_iff {ℬ : Set (Set (X × X))}
    {V : Set (X × X)} : V ∈ genQuasiUniformityOfBase ℬ ↔ ∃ B ∈ ℬ, B ⊆ V := Iff.rfl

/-- If $\mathcal{B}$ is nonempty, every $B \in \mathcal{B}$ contains $\Delta_X$, and every
$B \in \mathcal{B}$ admits $V \in \mathcal{B}$ with $V \circ V \subseteq B$, then
`genQuasiUniformityOfBase ℬ` is a generalized quasi-uniformity on $X$. -/
theorem isGenQuasiUniformity_genQuasiUniformityOfBase {ℬ : Set (Set (X × X))}
    (hℬ : ℬ.Nonempty) (hdiag : ∀ B ∈ ℬ, Set.diagonal X ⊆ B)
    (hcomp : ∀ B ∈ ℬ, ∃ V ∈ ℬ, entourageComp V V ⊆ B) :
    IsGenQuasiUniformity (genQuasiUniformityOfBase ℬ) := by
  rcases hℬ with ⟨B₀, hB₀⟩
  refine ⟨⟨B₀, B₀, hB₀, Set.Subset.rfl⟩, ?_, ?_, ?_⟩
  · rintro U ⟨B, hB, hBU⟩; exact (hdiag B hB).trans hBU
  · rintro U ⟨B, hB, hBU⟩ V hUV; exact ⟨B, hB, hBU.trans hUV⟩
  · rintro U ⟨B, hB, hBU⟩
    rcases hcomp B hB with ⟨V, hV, hVB⟩
    exact ⟨V, ⟨V, hV, Set.Subset.rfl⟩, hVB.trans hBU⟩

/-- Any nonempty collection $\mathcal{B}$ forms a base for `genQuasiUniformityOfBase ℬ`. -/
theorem isGenQuasiUniformityBase_genQuasiUniformityOfBase {ℬ : Set (Set (X × X))}
    (hℬ : ℬ.Nonempty) : IsGenQuasiUniformityBase (genQuasiUniformityOfBase ℬ) ℬ :=
  ⟨hℬ, fun B hB ↦ ⟨B, hB, Set.Subset.rfl⟩, fun _ hV ↦ hV⟩

/-- Any generalized quasi-uniformity $\mathcal{U}$ admitting a base $\mathcal{B}$ equals
`genQuasiUniformityOfBase ℬ`. -/
theorem IsGenQuasiUniformity.eq_genQuasiUniformityOfBase {𝒰 ℬ : Set (Set (X × X))}
    (h𝒰 : IsGenQuasiUniformity 𝒰) (hℬ : IsGenQuasiUniformityBase 𝒰 ℬ) :
    𝒰 = genQuasiUniformityOfBase ℬ := by
  ext V
  exact ⟨fun hV ↦ hℬ.exists_subset hV, fun ⟨B, hB, hBV⟩ ↦ h𝒰.mem_of_superset (hℬ.subset hB) hBV⟩

/-- Base characterization criterion: a nonempty family $\mathcal{B} \subseteq \mathcal{P}(X \times
X)$ forms a base for some generalized quasi-uniformity on $X$ if and only if every $B \in
\mathcal{B}$ contains $\Delta_X$ and admits $V \in \mathcal{B}$ with $V \circ V \subseteq B$. -/
theorem exists_isGenQuasiUniformity_isGenQuasiUniformityBase_iff {ℬ : Set (Set (X × X))}
    (hℬ : ℬ.Nonempty) :
    (∃ 𝒰 : Set (Set (X × X)), IsGenQuasiUniformity 𝒰 ∧ IsGenQuasiUniformityBase 𝒰 ℬ) ↔
      (∀ B ∈ ℬ, Set.diagonal X ⊆ B) ∧ (∀ B ∈ ℬ, ∃ V ∈ ℬ, entourageComp V V ⊆ B) := by
  constructor
  · rintro ⟨𝒰, h𝒰, hbase⟩
    refine ⟨fun B hB ↦ h𝒰.diagonal_subset (hbase.subset hB), fun B hB ↦ ?_⟩
    rcases h𝒰.exists_comp_subset (hbase.subset hB) with ⟨W, hW, hWB⟩
    rcases hbase.exists_subset hW with ⟨V, hV, hVW⟩
    exact ⟨V, hV, (entourageComp_mono hVW hVW).trans hWB⟩
  · rintro ⟨hdiag, hcomp⟩
    exact ⟨genQuasiUniformityOfBase ℬ,
      isGenQuasiUniformity_genQuasiUniformityOfBase hℬ hdiag hcomp,
      isGenQuasiUniformityBase_genQuasiUniformityOfBase hℬ⟩

/-- Strict separation between `IsGenQuasiUniformity` and `IsQuasiUniformity` on $\mathbb{R}$. -/
theorem exists_isGenQuasiUniformity_and_not_isQuasiUniformity :
    ∃ 𝒰 : Set (Set (ℝ × ℝ)), IsGenQuasiUniformity 𝒰 ∧ ¬ IsQuasiUniformity 𝒰 := by
  let B : ℝ → Set (ℝ × ℝ) := fun r ↦ {p | p.1 = p.2 ∨ p = (0, r)}
  let ℬ : Set (Set (ℝ × ℝ)) := {B 1, B 2}
  have hB_comp : ∀ r : ℝ, r ≠ 0 → entourageComp (B r) (B r) ⊆ B r := by
    rintro r hr ⟨x, z⟩ ⟨y, hxy, hyz⟩; dsimp [B] at hxy hyz ⊢
    rcases hxy with rfl | h0r
    · exact hyz
    · rcases Prod.mk.inj h0r with ⟨rfl, rfl⟩
      exact hyz.elim (fun hrz ↦ Or.inr (congrArg (Prod.mk 0) hrz.symm))
        fun hr0 ↦ False.elim (hr (congrArg Prod.fst hr0))
  have hgen : IsGenQuasiUniformity (genQuasiUniformityOfBase ℬ) := by
    refine isGenQuasiUniformity_genQuasiUniformityOfBase ⟨B 1, Or.inl rfl⟩ ?_ ?_
    · rintro _ (rfl | rfl) ⟨x, y⟩ hxy <;> exact Or.inl hxy
    · rintro _ (rfl | rfl)
      · exact ⟨B 1, Or.inl rfl, hB_comp 1 one_ne_zero⟩
      · exact ⟨B 2, Or.inr rfl, hB_comp 2 two_ne_zero⟩
  refine ⟨genQuasiUniformityOfBase ℬ, hgen, fun hq ↦ ?_⟩
  rcases hq.isPreUniformity.inter_mem ⟨B 1, Or.inl rfl, Set.Subset.rfl⟩
    ⟨B 2, Or.inr rfl, Set.Subset.rfl⟩ with ⟨_, (rfl | rfl), hBsub⟩
  · rcases (hBsub (Or.inr rfl)).2 with h01 | h12
    · norm_num at h01
    · have h12' : (1 : ℝ) = 2 := congrArg Prod.snd h12; norm_num at h12'
  · rcases (hBsub (Or.inr rfl)).1 with h02 | h21
    · norm_num at h02
    · have h21' : (2 : ℝ) = 1 := congrArg Prod.snd h21; norm_num at h21'

/-! ### Generalized quasi-uniform continuity -/

/-- A map $f : X \to Y$ between generalized quasi-uniform spaces $(X, \mathcal{U})$ and
$(Y, \mathcal{U}')$ is *$g$-quasi uniform continuous* if $(f \times f)^{-1}(U) \in \mathcal{U}$ for
every $U \in \mathcal{U}'$. -/
def IsGenQuasiUniformContinuous (𝒰 : Set (Set (X × X))) (𝒰' : Set (Set (Y × Y)))
    (f : X → Y) : Prop := ∀ U ∈ 𝒰', entouragePreimage f U ∈ 𝒰

/-- Definitional unfolding of `IsGenQuasiUniformContinuous`. -/
lemma isGenQuasiUniformContinuous_def (𝒰 : Set (Set (X × X))) (𝒰' : Set (Set (Y × Y)))
    (f : X → Y) :
    IsGenQuasiUniformContinuous 𝒰 𝒰' f = (∀ U ∈ 𝒰', entouragePreimage f U ∈ 𝒰) := rfl

/-- Characterization of `IsGenQuasiUniformContinuous` via `entouragePreimage`. -/
@[grind =] lemma isGenQuasiUniformContinuous_iff {𝒰 : Set (Set (X × X))} {𝒰' : Set (Set (Y × Y))}
    {f : X → Y} :
    IsGenQuasiUniformContinuous 𝒰 𝒰' f ↔ ∀ U ∈ 𝒰', entouragePreimage f U ∈ 𝒰 := Iff.rfl

/-- `IsGenQuasiUniformContinuous` agrees with `IsEntourageUniformContinuous`. -/
theorem isGenQuasiUniformContinuous_iff_isEntourageUniformContinuous {𝒰 : Set (Set (X × X))}
    {𝒰' : Set (Set (Y × Y))} {f : X → Y} :
    IsGenQuasiUniformContinuous 𝒰 𝒰' f ↔ IsEntourageUniformContinuous 𝒰 𝒰' f := Iff.rfl

/-- Between classical uniform spaces, `IsGenQuasiUniformContinuous` for `(uniformity _).sets`
coincides with `UniformContinuous`. -/
theorem isGenQuasiUniformContinuous_uniformity_iff [UniformSpace X] [UniformSpace Y] {f : X → Y} :
    IsGenQuasiUniformContinuous (uniformity X).sets (uniformity Y).sets f ↔
      UniformContinuous f := isEntourageUniformContinuous_uniformity_iff

/-- The identity map is $g$-quasi uniform continuous. -/
lemma isGenQuasiUniformContinuous_id (𝒰 : Set (Set (X × X))) :
    IsGenQuasiUniformContinuous 𝒰 𝒰 id := isEntourageUniformContinuous_id 𝒰

/-- $g$-quasi uniform continuity is preserved under map composition. -/
lemma IsGenQuasiUniformContinuous.comp {𝒰 : Set (Set (X × X))} {𝒰' : Set (Set (Y × Y))}
    {𝒰'' : Set (Set (Z × Z))} {f : X → Y} {g : Y → Z}
    (hg : IsGenQuasiUniformContinuous 𝒰' 𝒰'' g) (hf : IsGenQuasiUniformContinuous 𝒰 𝒰' f) :
    IsGenQuasiUniformContinuous 𝒰 𝒰'' (g ∘ f) := IsEntourageUniformContinuous.comp hg hf

end GeneralizedQuasiUniformities

/-! ### Induced supratopology and supratopological uniformization -/

section InducedSupratopologyAndPervin

variable {X Y : Type*}

/-- The supratopology $\mu(\mathcal{U}) = \{G \subseteq X \mid \forall x \in G,\ \exists U \in
\mathcal{U},\ U(x) \subseteq G\}$ induced by an entourage family $\mathcal{U}$ on $X$. -/
def inducedSupratopology (𝒰 : Set (Set (X × X))) : Set (Set X) :=
  {G : Set X | ∀ x ∈ G, ∃ U ∈ 𝒰, entouragePointBall U x ⊆ G}

/-- Definitional unfolding of `inducedSupratopology`. -/
lemma inducedSupratopology_def (𝒰 : Set (Set (X × X))) :
    inducedSupratopology 𝒰 = {G : Set X | ∀ x ∈ G, ∃ U ∈ 𝒰, entouragePointBall U x ⊆ G} := rfl

/-- Membership characterization for `inducedSupratopology 𝒰`. -/
@[grind =]
lemma mem_inducedSupratopology_iff {𝒰 : Set (Set (X × X))} {G : Set X} :
    G ∈ inducedSupratopology 𝒰 ↔ ∀ x ∈ G, ∃ U ∈ 𝒰, entouragePointBall U x ⊆ G := Iff.rfl

/-- On a uniform space $X$, membership in `inducedSupratopology (uniformity X).sets` coincides with
`IsOpen`. -/
@[grind =]
theorem mem_inducedSupratopology_uniformity_iff [UniformSpace X] {G : Set X} :
    G ∈ inducedSupratopology (uniformity X).sets ↔ IsOpen G := by
  rw [mem_inducedSupratopology_iff, isOpen_uniformity]
  refine forall₂_congr fun x _ ↦ ?_
  constructor
  · rintro ⟨U, hU, hUG⟩
    refine Filter.mem_of_superset hU ?_
    rintro ⟨x₁, x₂⟩ hx₁₂ rfl
    exact hUG (mem_entouragePointBall.mpr hx₁₂)
  · intro hU
    exact ⟨{p : X × X | p.1 = x → p.2 ∈ G}, hU, fun y hy ↦ (mem_entouragePointBall.mp hy) rfl⟩

/-- On a uniform space $X$, `inducedSupratopology (uniformity X).sets` is `{G | IsOpen G}`. -/
@[simp, grind =]
theorem inducedSupratopology_uniformity (X : Type*) [UniformSpace X] :
    inducedSupratopology (uniformity X).sets = {G : Set X | IsOpen G} := by
  ext G; exact mem_inducedSupratopology_uniformity_iff

/-- On a uniform space $X$, generalized neighborhoods for `inducedSupratopology
(uniformity X).sets` coincide with classical neighborhoods `N ∈ nhds x`. -/
theorem isGenNhds_inducedSupratopology_uniformity_iff [UniformSpace X] {x : X} {N : Set X} :
    IsGenNhds (inducedSupratopology (uniformity X).sets) x N ↔ N ∈ nhds x := by
  rw [inducedSupratopology_uniformity, isGenNhds_setOf_isOpen_iff]

/-- In any generalized quasi-uniformity $\mathcal{U}$, every point ball $U(x)$ ($U \in
\mathcal{U}$) contains a $\mu(\mathcal{U})$-open set around $x$. -/
theorem IsGenQuasiUniformity.exists_mem_inducedSupratopology_subset_entouragePointBall
    {𝒰 : Set (Set (X × X))} (h𝒰 : IsGenQuasiUniformity 𝒰) (x : X) {U : Set (X × X)}
    (hU : U ∈ 𝒰) :
    ∃ G ∈ inducedSupratopology 𝒰, x ∈ G ∧ G ⊆ entouragePointBall U x := by
  refine ⟨{y : X | ∃ W ∈ 𝒰, entouragePointBall W y ⊆ entouragePointBall U x}, ?_,
    ⟨U, hU, Set.Subset.rfl⟩, ?_⟩
  · intro y ⟨W, hW, hyW⟩
    rcases h𝒰.exists_comp_subset hW with ⟨V, hV, hVW⟩
    refine ⟨V, hV, fun z hzV ↦ ⟨V, hV, fun w hwV ↦ hyW ?_⟩⟩
    exact mem_entouragePointBall.mpr
      (hVW (mem_entourageComp.mpr ⟨z, mem_entouragePointBall.mp hzV,
        mem_entouragePointBall.mp hwV⟩))
  · intro y ⟨W, hW, hyW⟩
    exact hyW (mem_entouragePointBall.mpr (h𝒰.refl_of_mem hW y))

/-- In any generalized quasi-uniformity $\mathcal{U}$, every point ball $U(x)$ ($U \in
\mathcal{U}$) is a $\mu(\mathcal{U})$-neighborhood of $x$. -/
theorem IsGenQuasiUniformity.isGenNhds_inducedSupratopology_entouragePointBall
    {𝒰 : Set (Set (X × X))} (h𝒰 : IsGenQuasiUniformity 𝒰) (x : X) {U : Set (X × X)}
    (hU : U ∈ 𝒰) : IsGenNhds (inducedSupratopology 𝒰) x (entouragePointBall U x) :=
  h𝒰.exists_mem_inducedSupratopology_subset_entouragePointBall x hU

/-- Neighborhood characterization in $\mu(\mathcal{U})$: for a generalized quasi-uniformity
$\mathcal{U}$, $N$ is a $\mu(\mathcal{U})$-neighborhood of $x$ if and only if $U(x) \subseteq N$
for some $U \in \mathcal{U}$. -/
theorem IsGenQuasiUniformity.isGenNhds_inducedSupratopology_iff {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsGenQuasiUniformity 𝒰) {x : X} {N : Set X} :
    IsGenNhds (inducedSupratopology 𝒰) x N ↔ ∃ U ∈ 𝒰, entouragePointBall U x ⊆ N := by
  constructor
  · rintro ⟨G, hG, hxG, hGN⟩
    rcases hG x hxG with ⟨U, hU, hUG⟩
    exact ⟨U, hU, hUG.trans hGN⟩
  · rintro ⟨U, hU, hUN⟩
    exact (h𝒰.isGenNhds_inducedSupratopology_entouragePointBall x hU).mono hUN

/-- For any generalized quasi-uniformity $\mathcal{U}$ on $X$, `inducedSupratopology 𝒰` is a
supratopology on $X$. -/
theorem IsGenQuasiUniformity.isSupratopology_inducedSupratopology {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsGenQuasiUniformity 𝒰) : IsSupratopology (inducedSupratopology 𝒰) := by
  refine ⟨⟨fun _ hx ↦ False.elim hx, fun S hS x ⟨G, hGS, hxG⟩ ↦ ?_⟩, ?_⟩
  · rcases hS hGS x hxG with ⟨U, hU, hUG⟩
    exact ⟨U, hU, hUG.trans (Set.subset_sUnion_of_mem hGS)⟩
  · rcases h𝒰.nonempty with ⟨U₀, hU₀⟩
    exact fun _ _ ↦ ⟨U₀, hU₀, Set.subset_univ _⟩

/-- The Pervin-type relation $(G \times G) \cup ((X \setminus G) \times X)$ associated to a subset
$G \subseteq X$. -/
def supratopologyEntourage (G : Set X) : Set (X × X) := (G ×ˢ G) ∪ (Gᶜ ×ˢ Set.univ)

/-- Definitional unfolding of `supratopologyEntourage`. -/
lemma supratopologyEntourage_def (G : Set X) :
    supratopologyEntourage G = (G ×ˢ G) ∪ (Gᶜ ×ˢ Set.univ) := rfl

/-- Membership in `supratopologyEntourage G`: $(x, y) \in (G \times G) \cup ((X \setminus G) \times
X) \iff (x \in G \to y \in G)$. -/
@[simp, grind =] lemma mem_supratopologyEntourage_iff {G : Set X} {p : X × X} :
    p ∈ supratopologyEntourage G ↔ (p.1 ∈ G → p.2 ∈ G) := by
  by_cases hp : p.1 ∈ G <;> simp [supratopologyEntourage, hp]

/-- For every $G \subseteq X$, `supratopologyEntourage G` contains the diagonal $\Delta_X$. -/
lemma isEntourage_supratopologyEntourage (G : Set X) : IsEntourage (supratopologyEntourage G) :=
  isEntourage_of_forall_refl fun _ ↦ mem_supratopologyEntourage_iff.mpr id

/-- `supratopologyEntourage G` is idempotent under relational composition. -/
@[simp, grind =] lemma entourageComp_supratopologyEntourage_self (G : Set X) :
    entourageComp (supratopologyEntourage G) (supratopologyEntourage G) =
      supratopologyEntourage G := by
  ext ⟨x, z⟩
  simp only [mem_entourageComp, mem_supratopologyEntourage_iff]
  exact ⟨fun ⟨_, hxy, hyz⟩ hx ↦ hyz (hxy hx), fun hxz ↦ ⟨x, id, hxz⟩⟩

/-- When $x \in G$, the point ball of `supratopologyEntourage G` at $x$ equals $G$. -/
lemma entouragePointBall_supratopologyEntourage_of_mem {G : Set X} {x : X} (hx : x ∈ G) :
    entouragePointBall (supratopologyEntourage G) x = G := by ext y; simp [hx]

/-- When $x \notin G$, the point ball of `supratopologyEntourage G` at $x$ is `Set.univ`. -/
lemma entouragePointBall_supratopologyEntourage_of_notMem {G : Set X} {x : X} (hx : x ∉ G) :
    entouragePointBall (supratopologyEntourage G) x = Set.univ := by ext y; simp [hx]

/-- Pulling back `supratopologyEntourage G` along $f$ gives `supratopologyEntourage (f ⁻¹' G)`. -/
@[simp, grind =] lemma entouragePreimage_supratopologyEntourage (f : X → Y) (G : Set Y) :
    entouragePreimage f (supratopologyEntourage G) = supratopologyEntourage (f ⁻¹' G) := by
  ext ⟨_, _⟩; simp

/-- The base $\{(G \times G) \cup ((X \setminus G) \times X) \mid G \in \mu\}$ associated to a
collection $\mu$ of subsets of $X$. -/
def supratopologyBase (μ : Set (Set X)) : Set (Set (X × X)) :=
  {B | ∃ G ∈ μ, B = supratopologyEntourage G}

/-- Definitional unfolding of `supratopologyBase`. -/
lemma supratopologyBase_def (μ : Set (Set X)) :
    supratopologyBase μ = {B | ∃ G ∈ μ, B = supratopologyEntourage G} := rfl

/-- Membership characterization for `supratopologyBase μ`. -/
@[simp, grind =] lemma mem_supratopologyBase_iff {μ : Set (Set X)} {B : Set (X × X)} :
    B ∈ supratopologyBase μ ↔ ∃ G ∈ μ, B = supratopologyEntourage G := Iff.rfl

/-- The generalized quasi-uniformity $\mathcal{U}_\mu$ generated by `supratopologyBase μ`. -/
def supratopologyGenQuasiUniformity (μ : Set (Set X)) : Set (Set (X × X)) :=
  genQuasiUniformityOfBase (supratopologyBase μ)

/-- Definitional unfolding of `supratopologyGenQuasiUniformity`. -/
lemma supratopologyGenQuasiUniformity_def (μ : Set (Set X)) :
    supratopologyGenQuasiUniformity μ = genQuasiUniformityOfBase (supratopologyBase μ) := rfl

/-- Membership in `supratopologyGenQuasiUniformity μ`. -/
@[grind =] lemma mem_supratopologyGenQuasiUniformity_iff {μ : Set (Set X)} {U : Set (X × X)} :
    U ∈ supratopologyGenQuasiUniformity μ ↔ ∃ G ∈ μ, supratopologyEntourage G ⊆ U := by
  simp [supratopologyGenQuasiUniformity]

/-- For any supratopology $\mu$ on $X$, `supratopologyGenQuasiUniformity μ` is a generalized
quasi-uniformity on $X$. -/
theorem IsSupratopology.isGenQuasiUniformity_supratopologyGenQuasiUniformity {μ : Set (Set X)}
    (hμ : IsSupratopology μ) : IsGenQuasiUniformity (supratopologyGenQuasiUniformity μ) := by
  refine isGenQuasiUniformity_genQuasiUniformityOfBase
    ⟨supratopologyEntourage ∅, ∅, hμ.empty_mem, rfl⟩ ?_ ?_
  · rintro _ ⟨G, _, rfl⟩
    exact isEntourage_iff.mp (isEntourage_supratopologyEntourage G)
  · rintro _ ⟨G, hG, rfl⟩
    refine ⟨supratopologyEntourage G, ⟨G, hG, rfl⟩, ?_⟩
    rw [entourageComp_supratopologyEntourage_self]

/-- For any supratopology $\mu$ on $X$, `supratopologyBase μ` is a base for
`supratopologyGenQuasiUniformity μ`. -/
theorem IsSupratopology.isGenQuasiUniformityBase_supratopologyBase {μ : Set (Set X)}
    (hμ : IsSupratopology μ) :
    IsGenQuasiUniformityBase (supratopologyGenQuasiUniformity μ) (supratopologyBase μ) :=
  isGenQuasiUniformityBase_genQuasiUniformityOfBase ⟨supratopologyEntourage ∅, ∅, hμ.empty_mem, rfl⟩

/-- Uniformization recovery: for any supratopology $\mu$ on $X$, the supratopology induced by
$\mathcal{U}_\mu$ equals $\mu$. -/
theorem IsSupratopology.inducedSupratopology_supratopologyGenQuasiUniformity {μ : Set (Set X)}
    (hμ : IsSupratopology μ) : inducedSupratopology (supratopologyGenQuasiUniformity μ) = μ := by
  ext H
  rw [mem_inducedSupratopology_iff]
  constructor
  · intro hH
    by_cases hH_univ : H = Set.univ
    · exact hH_univ ▸ hμ.univ_mem
    · obtain ⟨z, hz⟩ : ∃ z, z ∉ H :=
        Classical.not_forall.mp fun hall ↦ hH_univ (Set.eq_univ_of_forall hall)
      have hH_eq : H = ⋃₀ {G ∈ μ | G ⊆ H} := by
        refine Set.Subset.antisymm (fun x hxH ↦ ?_) (Set.sUnion_subset fun _ hG ↦ hG.2)
        rcases hH x hxH with ⟨U, hU, hUH⟩
        rcases mem_supratopologyGenQuasiUniformity_iff.mp hU with ⟨G, hGμ, hGU⟩
        have hball : entouragePointBall (supratopologyEntourage G) x ⊆ H :=
          (entouragePointBall_mono hGU x).trans hUH
        by_cases hxG : x ∈ G
        · rw [entouragePointBall_supratopologyEntourage_of_mem hxG] at hball
          exact Set.mem_sUnion.mpr ⟨G, ⟨hGμ, hball⟩, hxG⟩
        · rw [entouragePointBall_supratopologyEntourage_of_notMem hxG] at hball
          exact False.elim (hz (hball (Set.mem_univ z)))
      rw [hH_eq]
      exact hμ.isGeneralizedTopology.sUnion_mem fun _ hG ↦ hG.1
  · intro hH x hxH
    refine ⟨supratopologyEntourage H,
      mem_supratopologyGenQuasiUniformity_iff.mpr ⟨H, hH, Set.Subset.rfl⟩, ?_⟩
    rw [entouragePointBall_supratopologyEntourage_of_mem hxH]

/-- Functoriality from generalized continuity to $g$-quasi uniform continuity: if $f : (X, \mu) \to
(Y, \mu')$ is generalized continuous, then $f : (X, \mathcal{U}_\mu) \to (Y, \mathcal{U}_{\mu'})$
is $g$-quasi uniform continuous. -/
theorem IsGenContinuous.isGenQuasiUniformContinuous_supratopologyGenQuasiUniformity
    {μ : Set (Set X)} {μ' : Set (Set Y)} {f : X → Y} (hf : IsGenContinuous μ μ' f) :
    IsGenQuasiUniformContinuous (supratopologyGenQuasiUniformity μ)
      (supratopologyGenQuasiUniformity μ') f := by
  intro U hU
  rcases mem_supratopologyGenQuasiUniformity_iff.mp hU with ⟨G, hG, hGU⟩
  refine mem_supratopologyGenQuasiUniformity_iff.mpr ⟨f ⁻¹' G, hf G hG, ?_⟩
  rw [← entouragePreimage_supratopologyEntourage]
  exact entouragePreimage_mono f hGU

/-- Functoriality from $g$-quasi uniform continuity to generalized continuity: if $g : (X,
\mathcal{U}) \to (Y, \mathcal{U}')$ is $g$-quasi uniform continuous, then $g : (X,
\mu(\mathcal{U})) \to (Y, \mu(\mathcal{U}'))$ is generalized continuous. -/
theorem IsGenQuasiUniformContinuous.isGenContinuous_inducedSupratopology {𝒰 : Set (Set (X × X))}
    {𝒰' : Set (Set (Y × Y))} {g : X → Y} (hg : IsGenQuasiUniformContinuous 𝒰 𝒰' g) :
    IsGenContinuous (inducedSupratopology 𝒰) (inducedSupratopology 𝒰') g := by
  intro G hG x hx
  rcases hG (g x) hx with ⟨U, hU, hUG⟩
  refine ⟨entouragePreimage g U, hg U hU, fun y hy ↦ ?_⟩
  exact hUG (mem_entouragePointBall.mpr (mem_entouragePreimage.mp (mem_entouragePointBall.mp hy)))

end InducedSupratopologyAndPervin

/-! ### Product generalized quasi-uniformity -/

section ProductGenQuasiUniformity

variable {I : Type*} {X : I → Type*}

/-- The canonical base $\{(\pi_i \times \pi_i)^{-1}(U_i) \mid i \in I,\ U_i \in \mathcal{U}_i\}$
for the product generalized quasi-uniformity on $\prod_{i \in I} X_i$. -/
def prodGenQuasiUniformityBase (𝒰 : ∀ i, Set (Set (X i × X i))) :
    Set (Set ((∀ i, X i) × (∀ i, X i))) :=
  {B | ∃ i : I, ∃ U ∈ 𝒰 i, B = entouragePreimage (Function.eval i) U}

/-- Definitional unfolding of `prodGenQuasiUniformityBase`. -/
lemma prodGenQuasiUniformityBase_def (𝒰 : ∀ i, Set (Set (X i × X i))) :
    prodGenQuasiUniformityBase 𝒰 =
      {B | ∃ i : I, ∃ U ∈ 𝒰 i, B = entouragePreimage (Function.eval i) U} := rfl

/-- Membership characterization for `prodGenQuasiUniformityBase 𝒰`. -/
@[simp, grind =] lemma mem_prodGenQuasiUniformityBase_iff {𝒰 : ∀ i, Set (Set (X i × X i))}
    {B : Set ((∀ i, X i) × (∀ i, X i))} :
    B ∈ prodGenQuasiUniformityBase 𝒰 ↔
      ∃ i : I, ∃ U ∈ 𝒰 i, B = entouragePreimage (Function.eval i) U := Iff.rfl

/-- The *product $g$-quasi uniformity* $\prod_{i \in I} \mathcal{U}_i$ on $\prod_{i \in I} X_i$,
generated by `prodGenQuasiUniformityBase 𝒰`. -/
def prodGenQuasiUniformity (𝒰 : ∀ i, Set (Set (X i × X i))) :
    Set (Set ((∀ i, X i) × (∀ i, X i))) :=
  genQuasiUniformityOfBase (prodGenQuasiUniformityBase 𝒰)

/-- Definitional unfolding of `prodGenQuasiUniformity`. -/
lemma prodGenQuasiUniformity_def (𝒰 : ∀ i, Set (Set (X i × X i))) :
    prodGenQuasiUniformity 𝒰 = genQuasiUniformityOfBase (prodGenQuasiUniformityBase 𝒰) := rfl

/-- Membership in `prodGenQuasiUniformity 𝒰`. -/
@[grind =] lemma mem_prodGenQuasiUniformity_iff {𝒰 : ∀ i, Set (Set (X i × X i))}
    {W : Set ((∀ i, X i) × (∀ i, X i))} :
    W ∈ prodGenQuasiUniformity 𝒰 ↔
      ∃ i : I, ∃ U ∈ 𝒰 i, entouragePreimage (Function.eval i) U ⊆ W := by
  simp [prodGenQuasiUniformity]

/-- Over a nonempty index type $I$, `prodGenQuasiUniformity 𝒰` is a generalized quasi-uniformity
whenever every factor $\mathcal{U}_i$ is a generalized quasi-uniformity. -/
theorem isGenQuasiUniformity_prodGenQuasiUniformity [Nonempty I]
    {𝒰 : ∀ i, Set (Set (X i × X i))} (h𝒰 : ∀ i, IsGenQuasiUniformity (𝒰 i)) :
    IsGenQuasiUniformity (prodGenQuasiUniformity 𝒰) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  rcases (h𝒰 i₀).nonempty with ⟨U₀, hU₀⟩
  refine isGenQuasiUniformity_genQuasiUniformityOfBase
    ⟨entouragePreimage (Function.eval i₀) U₀, i₀, U₀, hU₀, rfl⟩ ?_ ?_
  · rintro _ ⟨i, U, hU, rfl⟩ ⟨x, y⟩ hxy
    change (x i, y i) ∈ U
    have hxy_eq : x = y := hxy; subst hxy_eq
    exact (h𝒰 i).refl_of_mem hU (x i)
  · rintro _ ⟨i, U, hU, rfl⟩
    rcases (h𝒰 i).exists_comp_subset hU with ⟨V, hV, hVU⟩
    refine ⟨entouragePreimage (Function.eval i) V, ⟨i, V, hV, rfl⟩, ?_⟩
    exact (entourageComp_entouragePreimage_subset (Function.eval i) V V).trans
      (entouragePreimage_mono (Function.eval i) hVU)

/-- Over a nonempty index type $I$, `prodGenQuasiUniformityBase 𝒰` is a base for
`prodGenQuasiUniformity 𝒰` whenever every factor $\mathcal{U}_i$ is a generalized
quasi-uniformity. -/
theorem isGenQuasiUniformityBase_prodGenQuasiUniformityBase [Nonempty I]
    {𝒰 : ∀ i, Set (Set (X i × X i))} (h𝒰 : ∀ i, IsGenQuasiUniformity (𝒰 i)) :
    IsGenQuasiUniformityBase (prodGenQuasiUniformity 𝒰) (prodGenQuasiUniformityBase 𝒰) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  rcases (h𝒰 i₀).nonempty with ⟨U₀, hU₀⟩
  exact isGenQuasiUniformityBase_genQuasiUniformityOfBase
    ⟨entouragePreimage (Function.eval i₀) U₀, i₀, U₀, hU₀, rfl⟩

/-- Every coordinate projection `Function.eval i` is $g$-quasi uniform continuous on
`prodGenQuasiUniformity 𝒰`. -/
theorem isGenQuasiUniformContinuous_eval_prodGenQuasiUniformity
    (𝒰 : ∀ i, Set (Set (X i × X i))) (i : I) :
    IsGenQuasiUniformContinuous (prodGenQuasiUniformity 𝒰) (𝒰 i) (Function.eval i) :=
  fun U hU ↦ mem_prodGenQuasiUniformity_iff.mpr ⟨i, U, hU, Set.Subset.rfl⟩

/-- Compatibility of product uniformization and product generalized topology: for a family of
generalized quasi-uniform spaces $(X_i, \mathcal{U}_i)$, the supratopology induced by
`prodGenQuasiUniformity 𝒰` coincides with the Wu–Zhu generalized product topology of the induced
supratopologies $\mu(\mathcal{U}_i)$. -/
theorem inducedSupratopology_prodGenQuasiUniformity_eq_genProdTopology
    {𝒰 : ∀ i, Set (Set (X i × X i))} (h𝒰 : ∀ i, IsGenQuasiUniformity (𝒰 i)) :
    inducedSupratopology (prodGenQuasiUniformity 𝒰) =
      genProdTopology (fun i ↦ inducedSupratopology (𝒰 i)) := by
  ext G
  rw [mem_inducedSupratopology_iff, mem_genProdTopology_iff_forall_exists_subbase]
  refine forall₂_congr fun x _ ↦ ?_
  constructor
  · rintro ⟨W, hW, hWG⟩
    rcases mem_prodGenQuasiUniformity_iff.mp hW with ⟨i, U, hU, hUW⟩
    rcases (h𝒰 i).exists_mem_inducedSupratopology_subset_entouragePointBall (x i) hU with
      ⟨V, hV, hxiV, hVU⟩
    refine ⟨Function.eval i ⁻¹' V, ⟨i, V, hV, rfl⟩, hxiV, fun y hy ↦ hWG (hUW (hVU hy))⟩
  · rintro ⟨B, ⟨i, V, hV, rfl⟩, hxiV, hBG⟩
    rcases hV (x i) hxiV with ⟨U, hU, hUV⟩
    refine ⟨entouragePreimage (Function.eval i) U,
      mem_prodGenQuasiUniformity_iff.mpr ⟨i, U, hU, Set.Subset.rfl⟩, fun y hy ↦ hBG (hUV hy)⟩

end ProductGenQuasiUniformity

/-! ### Metric Lebesgue (Atsuji) spaces, pseudo-Cauchy sequences, and weak $G$-completeness -/

section MetricPreliminaries

variable {X : Type*} [MetricSpace X]

variable (X) in
/-- A metric space $X$ is *Lebesgue* (or an *Atsuji space*) if every continuous real-valued
function $f : X \to \mathbb{R}$ is uniformly continuous. -/
def IsMetricLebesgue : Prop := ∀ f : X → ℝ, Continuous f → UniformContinuous f

variable (X) in
/-- Definitional unfolding of `IsMetricLebesgue`. -/
lemma isMetricLebesgue_def :
    IsMetricLebesgue X = (∀ f : X → ℝ, Continuous f → UniformContinuous f) := rfl

/-- Characterization of `IsMetricLebesgue`. -/
@[grind =] lemma isMetricLebesgue_iff :
    IsMetricLebesgue X ↔ ∀ f : X → ℝ, Continuous f → UniformContinuous f := Iff.rfl

/-- Every compact metric space is a Lebesgue (Atsuji) space (Heine–Cantor). -/
theorem isMetricLebesgue_of_compactSpace [CompactSpace X] : IsMetricLebesgue X :=
  fun _ hf ↦ CompactSpace.uniformContinuous_of_continuous hf

/-- A sequence $(x_n)$ in a metric space $(X, d)$ is *pseudo-Cauchy* if for every $\varepsilon > 0$
and $k \in \mathbb{N}$ there exist distinct $m, n > k$ such that $d(x_m, x_n) < \varepsilon$. -/
def IsMetricPseudoCauchy (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∀ k : ℕ, ∃ m > k, ∃ n > k, m ≠ n ∧ dist (x m) (x n) < ε

/-- Definitional unfolding of `IsMetricPseudoCauchy`. -/
lemma isMetricPseudoCauchy_def (x : ℕ → X) :
    IsMetricPseudoCauchy x =
      (∀ ε > 0, ∀ k : ℕ, ∃ m > k, ∃ n > k, m ≠ n ∧ dist (x m) (x n) < ε) := rfl

/-- Characterization of `IsMetricPseudoCauchy`. -/
@[grind =] lemma isMetricPseudoCauchy_iff {x : ℕ → X} :
    IsMetricPseudoCauchy x ↔
      ∀ ε > 0, ∀ k : ℕ, ∃ m > k, ∃ n > k, m ≠ n ∧ dist (x m) (x n) < ε := Iff.rfl

/-- Bridge from `IsMetricPseudoCauchy` to `(uniformity X).sets` with strict index bounds $m, n >
k$. -/
theorem isMetricPseudoCauchy_iff_uniformity {x : ℕ → X} :
    IsMetricPseudoCauchy x ↔
      ∀ U ∈ (uniformity X).sets, ∀ k : ℕ, ∃ m > k, ∃ n > k, m ≠ n ∧ (x m, x n) ∈ U := by
  constructor
  · intro hx U hU k
    rcases Metric.mem_uniformity_dist.mp hU with ⟨ε, hε, hUε⟩
    rcases hx ε hε k with ⟨m, hm, n, hn, hmn, hdist⟩
    exact ⟨m, hm, n, hn, hmn, hUε hdist⟩
  · intro hx ε hε k
    exact hx {p : X × X | dist p.1 p.2 < ε} (Metric.dist_mem_uniformity hε) k

/-- Bridge from `IsMetricPseudoCauchy` to `(uniformity X).sets` with non-strict index bounds
$m, n \ge p$. -/
theorem isMetricPseudoCauchy_iff_uniformity_ge {x : ℕ → X} :
    IsMetricPseudoCauchy x ↔
      ∀ U ∈ (uniformity X).sets, ∀ p : ℕ, ∃ m ≥ p, ∃ n ≥ p, m ≠ n ∧ (x m, x n) ∈ U := by
  rw [isMetricPseudoCauchy_iff_uniformity]
  constructor
  · intro hx U hU p
    rcases hx U hU p with ⟨m, hm, n, hn, hmn, hUmn⟩
    exact ⟨m, hm.le, n, hn.le, hmn, hUmn⟩
  · intro hx U hU k
    rcases hx U hU (k + 1) with ⟨m, hm, n, hn, hmn, hUmn⟩
    exact ⟨m, hm, n, hn, hmn, hUmn⟩

/-- Metric characterization of sequential cluster points `MapClusterPt c Filter.atTop x`. -/
theorem mapClusterPt_atTop_iff_forall_pos_exists_ge_dist_lt {c : X} {x : ℕ → X} :
    MapClusterPt c Filter.atTop x ↔ ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, dist (x n) c < ε := by
  rw [mapClusterPt_iff_frequently]
  constructor
  · intro h ε hε N
    exact Filter.frequently_atTop.mp (h _ (Metric.ball_mem_nhds c hε)) N
  · intro h s hs
    rcases Metric.mem_nhds_iff.mp hs with ⟨ε, hε, hball⟩
    exact Filter.frequently_atTop.mpr fun N ↦ by
      rcases h ε hε N with ⟨n, hn, hdist⟩
      exact ⟨n, hn, hball hdist⟩

private lemma isClosed_of_subset_range_of_no_clusterPt {x : ℕ → X}
    (hno : ∀ c : X, ¬ MapClusterPt c Filter.atTop x) {S : Set X} (hS : S ⊆ Set.range x) :
    IsClosed S := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.mpr fun z hz ↦ ?_
  have hz_ncl := hno z
  rw [mapClusterPt_atTop_iff_forall_pos_exists_ge_dist_lt] at hz_ncl
  push Not at hz_ncl
  rcases hz_ncl with ⟨ε, hε, N, hfar⟩
  let F : Set X := (x '' Set.Iio N) \ {z}
  have hF_closed : IsClosed F :=
    (((Set.finite_lt_nat N).image x).subset Set.sdiff_subset).isClosed
  refine ⟨Metric.ball z ε \ F, ?_, Metric.isOpen_ball.sdiff hF_closed,
    ⟨Metric.mem_ball_self hε, fun h ↦ h.2 rfl⟩⟩
  intro w ⟨hw_ball, hw_notF⟩ hwS
  rcases hS hwS with ⟨n, rfl⟩
  have hnz : x n ≠ z := fun h ↦ hz (h ▸ hwS)
  by_cases hnN : n < N
  · exact hw_notF ⟨⟨n, hnN, rfl⟩, hnz⟩
  · exact not_lt_of_ge (hfar n (le_of_not_gt hnN)) (Metric.mem_ball.mp hw_ball)

private lemma exists_ordered_close_pair {x : ℕ → X} (hx : IsMetricPseudoCauchy x)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ × ℕ, k < p.1 ∧ p.1 < p.2 ∧ dist (x p.1) (x p.2) < ε := by
  rcases hx ε hε k with ⟨m, hm, n, hn, hmn, hdist⟩
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact ⟨(m, n), hm, hlt, hdist⟩
  · exact ⟨(n, m), hn, hgt, dist_comm (x m) (x n) ▸ hdist⟩

private lemma exists_finset_uniform_continuity_delta {f : X → ℝ} (hf : Continuous f)
    (S : Finset X) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ z ∈ S, ∀ w : X, dist w z < η → dist (f w) (f z) < ε := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert z₀ S _ ih =>
    rcases Metric.continuousAt_iff.mp hf.continuousAt ε hε with ⟨η₀, hη₀, hz₀⟩
    rcases ih with ⟨η₁, hη₁, hS⟩
    refine ⟨min η₀ η₁, lt_min hη₀ hη₁, fun z hz w hw ↦ ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hzS
    · exact hz₀ (lt_of_lt_of_le hw (min_le_left _ _))
    · exact hS z hzS w (lt_of_lt_of_le hw (min_le_right _ _))

private lemma exists_fresh_separated_pair {f : X → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ δ > 0, ∃ a b : X, dist a b < δ ∧ ε ≤ dist (f a) (f b))
    (S : Finset X) {r : ℝ} (hr : 0 < r) :
    ∃ p : X × X, p.1 ≠ p.2 ∧ p.1 ∉ S ∧ p.2 ∉ S ∧ dist p.1 p.2 < r ∧
      ε ≤ dist (f p.1) (f p.2) := by
  rcases exists_finset_uniform_continuity_delta hf S hε with ⟨η, hη, hcontS⟩
  rcases hsep (min r η) (lt_min hr hη) with ⟨a, b, hab_dist, hab_sep⟩
  refine ⟨(a, b), ?_, ?_, ?_, lt_of_lt_of_le hab_dist (min_le_left _ _), hab_sep⟩
  · intro heq; dsimp at heq; subst heq; simp at hab_sep; linarith
  · intro haS
    have hlt : dist (f b) (f a) < ε :=
      hcontS a haS b (dist_comm a b ▸ lt_of_lt_of_le hab_dist (min_le_right _ _))
    exact not_lt_of_ge hab_sep (dist_comm (f b) (f a) ▸ hlt)
  · intro hbS
    exact not_lt_of_ge hab_sep (hcontS b hbS a (lt_of_lt_of_le hab_dist (min_le_right _ _)))

/-- Kundu–Jain / Toader characterization of metric Lebesgue spaces: a metric space $X$ is Lebesgue
if and only if every pseudo-Cauchy sequence in $X$ with pairwise distinct terms has a cluster point
in $X$. -/
theorem isMetricLebesgue_iff_forall_pseudoCauchy_injective_exists_clusterPt :
    IsMetricLebesgue X ↔
      ∀ x : ℕ → X, Function.Injective x → IsMetricPseudoCauchy x →
        ∃ c : X, MapClusterPt c Filter.atTop x := by
  classical
  constructor
  · intro hLeb x hx_inj hx_pc
    by_contra hno
    push Not at hno
    let stepPair : ℕ → ℕ × ℕ := fun k ↦
      Nat.recOn k
        (Classical.choose (exists_ordered_close_pair hx_pc 0 zero_lt_one))
        (fun j prev ↦ Classical.choose (exists_ordered_close_pair hx_pc prev.2
          (one_div_pos.mpr (Nat.cast_add_one_pos (j + 1)))))
    have hstep_zero := Classical.choose_spec (exists_ordered_close_pair hx_pc 0 zero_lt_one)
    have hstep_succ : ∀ j : ℕ, (stepPair j).2 < (stepPair (j + 1)).1 ∧
        (stepPair (j + 1)).1 < (stepPair (j + 1)).2 ∧
        dist (x (stepPair (j + 1)).1) (x (stepPair (j + 1)).2) <
          1 / ((j + 1 : ℕ) + 1 : ℝ) :=
      fun j ↦ Classical.choose_spec (exists_ordered_close_pair hx_pc (stepPair j).2
        (one_div_pos.mpr (Nat.cast_add_one_pos (j + 1))))
    have hpair_lt : ∀ k : ℕ, (stepPair k).1 < (stepPair k).2 := by
      rintro (_ | j); · exact hstep_zero.2.1
      · exact (hstep_succ j).2.1
    have hpair_dist : ∀ k : ℕ,
        dist (x (stepPair k).1) (x (stepPair k).2) < 1 / (k + 1 : ℝ) := by
      rintro (_ | j); · simpa [stepPair] using hstep_zero.2.2
      · simpa [Nat.cast_add, Nat.cast_one] using (hstep_succ j).2.2
    let idx : ℕ → ℕ := fun n ↦ if n % 2 = 0 then (stepPair (n / 2)).1 else (stepPair (n / 2)).2
    have hidx_mono : StrictMono idx := by
      refine strictMono_nat_of_lt_succ fun n ↦ ?_
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · simpa [idx, hmod, show (n + 1) % 2 = 1 by omega, show (n + 1) / 2 = n / 2 by omega]
          using hpair_lt (n / 2)
      · simpa [idx, hmod, show (n + 1) % 2 = 0 by omega, show (n + 1) / 2 = n / 2 + 1 by omega]
          using (hstep_succ (n / 2)).1
    let A : Set X := Set.range fun k : ℕ ↦ x (idx (2 * k))
    let B : Set X := Set.range fun k : ℕ ↦ x (idx (2 * k + 1))
    have hA_closed : IsClosed A :=
      isClosed_of_subset_range_of_no_clusterPt hno (by rintro _ ⟨k, hk⟩; exact ⟨_, hk⟩)
    have hB_closed : IsClosed B :=
      isClosed_of_subset_range_of_no_clusterPt hno (by rintro _ ⟨k, hk⟩; exact ⟨_, hk⟩)
    have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ ⟨k, hk⟩ ⟨l, hl⟩ ↦ by
      have heq : 2 * k = 2 * l + 1 := hidx_mono.injective (hx_inj (hk.trans hl.symm)); omega
    obtain ⟨f, hfA, hfB, _⟩ := exists_continuous_zero_one_of_isClosed hA_closed hB_closed hAB_disj
    rcases Metric.uniformContinuous_iff.mp (hLeb f f.continuous) 1 zero_lt_one with ⟨δ, hδ, hδ_uc⟩
    rcases exists_nat_one_div_lt hδ with ⟨k, hk⟩
    have hdist_k : dist (x (idx (2 * k))) (x (idx (2 * k + 1))) < δ := by
      have hev : idx (2 * k) = (stepPair k).1 := by
        simp [idx, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]
      have hodd : idx (2 * k + 1) = (stepPair k).2 := by
        simp [idx, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
      rw [hev, hodd]; exact (hpair_dist k).trans hk
    have hlt1 : dist (f (x (idx (2 * k)))) (f (x (idx (2 * k + 1)))) < 1 := hδ_uc hdist_k
    have hA_k : f (x (idx (2 * k))) = 0 := hfA (Set.mem_range_self k)
    have hB_k : f (x (idx (2 * k + 1))) = 1 := hfB (Set.mem_range_self k)
    rw [hA_k, hB_k] at hlt1; simp at hlt1
  · intro hClust f hf
    by_contra hnuc
    rw [Metric.uniformContinuous_iff] at hnuc; push Not at hnuc
    rcases hnuc with ⟨ε, hε, hsep⟩
    let build : ℕ → Finset X × (X × X) := fun k ↦
      Nat.recOn k
        (let p := Classical.choose (exists_fresh_separated_pair hf hε hsep ∅ zero_lt_one)
         ({p.1, p.2}, p))
        (fun j prev ↦
          let p := Classical.choose (exists_fresh_separated_pair hf hε hsep prev.1
            (one_div_pos.mpr (Nat.cast_add_one_pos (j + 1))))
          (prev.1 ∪ {p.1, p.2}, p))
    let a : ℕ → X := fun k ↦ (build k).2.1
    let b : ℕ → X := fun k ↦ (build k).2.2
    let S : ℕ → Finset X := fun k ↦ (build k).1
    have h0_spec := Classical.choose_spec (exists_fresh_separated_pair hf hε hsep ∅ zero_lt_one)
    have hsucc_spec : ∀ j : ℕ,
        let p := (build (j + 1)).2
        p.1 ≠ p.2 ∧ p.1 ∉ S j ∧ p.2 ∉ S j ∧
          dist p.1 p.2 < 1 / ((j + 1 : ℕ) + 1 : ℝ) ∧ ε ≤ dist (f p.1) (f p.2) :=
      fun j ↦ Classical.choose_spec (exists_fresh_separated_pair hf hε hsep (S j)
        (one_div_pos.mpr (Nat.cast_add_one_pos (j + 1))))
    have hab_ne : ∀ k : ℕ, a k ≠ b k
      | 0 => h0_spec.1
      | j + 1 => (hsucc_spec j).1
    have hab_dist : ∀ k : ℕ, dist (a k) (b k) < 1 / (k + 1 : ℝ) := by
      rintro (_ | j); · simpa [a, b, build] using h0_spec.2.2.2.1
      · simpa [Nat.cast_add, Nat.cast_one] using (hsucc_spec j).2.2.2.1
    have hab_sep : ∀ k : ℕ, ε ≤ dist (f (a k)) (f (b k)) := by
      rintro (_ | j); · exact h0_spec.2.2.2.2
      · exact (hsucc_spec j).2.2.2.2
    have hS_mono : ∀ {j m : ℕ}, j ≤ m → a j ∈ S m ∧ b j ∈ S m := by
      intro j m hjm
      induction m with
      | zero => obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjm; simp [S, a, b, build]
      | succ m ih =>
        rcases eq_or_lt_of_le hjm with rfl | hlt
        · simp [S, a, b, build]
        · rcases ih (Nat.lt_succ_iff.mp hlt) with ⟨ha, hb⟩
          change a j ∈ S m ∪ _ ∧ b j ∈ S m ∪ _
          exact ⟨Finset.mem_union_left _ ha, Finset.mem_union_left _ hb⟩
    let x : ℕ → X := fun n ↦ if n % 2 = 0 then a (n / 2) else b (n / 2)
    have hx_mem_S : ∀ {m k : ℕ}, m / 2 ≤ k → x m ∈ S k := fun {m _} hmk ↦ by
      rcases hS_mono hmk with ⟨ha, hb⟩; by_cases hm : m % 2 = 0 <;> simp [x, hm, ha, hb]
    have hx_notMem_S : ∀ {n j : ℕ}, n / 2 = j + 1 → x n ∉ S j := fun {n j} hnj ↦ by
      rcases (hsucc_spec j).2 with ⟨ha_not, hb_not, _⟩
      by_cases hn : n % 2 = 0
      · simpa [x, hn, hnj, a] using ha_not
      · simpa [x, hn, hnj, b] using hb_not
    have hx_inj : Function.Injective x := by
      intro m n hmn
      wlog hle : m ≤ n generalizing m n
      · exact (this hmn.symm (le_of_not_ge hle)).symm
      rcases eq_or_lt_of_le (Nat.div_le_div_right hle : m / 2 ≤ n / 2) with hdiv_eq | hdiv_lt
      · by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0
        · omega
        · simp only [x, hm, hn, hdiv_eq, ↓reduceIte] at hmn
          exact False.elim (hab_ne (n / 2) hmn)
        · omega
        · omega
      · obtain ⟨j, hj⟩ : ∃ j, n / 2 = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        exact False.elim (hx_notMem_S hj (hmn ▸ hx_mem_S (by omega : m / 2 ≤ j)))
    have hx_pc : IsMetricPseudoCauchy x := by
      intro η hη N
      rcases exists_nat_one_div_lt hη with ⟨K, hK⟩
      let k := max N K + 1
      refine ⟨2 * k, by omega, 2 * k + 1, by omega, by omega, ?_⟩
      have hev : x (2 * k) = a k := by
        simp [x, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]
      have hodd : x (2 * k + 1) = b k := by
        simp [x, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
      rw [hev, hodd]
      have hkK : (K + 1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ k + 1)
      exact (hab_dist k).trans
        (lt_of_le_of_lt (one_div_le_one_div_of_le (Nat.cast_add_one_pos K) hkK) hK)
    rcases hClust x hx_inj hx_pc with ⟨c, hc⟩
    rcases Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (half_pos hε) with ⟨δ, hδ, hfc⟩
    rcases exists_nat_one_div_lt (half_pos hδ) with ⟨K, hK⟩
    rcases (mapClusterPt_atTop_iff_forall_pos_exists_ge_dist_lt.mp hc) (δ / 2) (half_pos hδ)
      (2 * K) with ⟨n, hn, hxn_c⟩
    let k := n / 2
    have hKk : K ≤ k := by omega
    have hstep_k : dist (a k) (b k) < δ / 2 := by
      have hkK : (K + 1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hKk 1
      exact (hab_dist k).trans
        (lt_of_le_of_lt (one_div_le_one_div_of_le (Nat.cast_add_one_pos K) hkK) hK)
    have hak_c : dist (a k) c < δ ∧ dist (b k) c < δ := by
      by_cases hmod : n % 2 = 0
      · have hxn : x n = a k := by simp [x, hmod, k]
        rw [hxn] at hxn_c
        have htri := dist_triangle (b k) (a k) c
        rw [dist_comm (b k) (a k)] at htri; exact ⟨by linarith, by linarith⟩
      · have hxn : x n = b k := by simp [x, hmod, k]
        rw [hxn] at hxn_c
        have htri := dist_triangle (a k) (b k) c; exact ⟨by linarith, by linarith⟩
    have hfa : dist (f (a k)) (f c) < ε / 2 := hfc hak_c.1
    have hfb : dist (f (b k)) (f c) < ε / 2 := hfc hak_c.2
    have htri := dist_triangle (f (a k)) (f c) (f (b k))
    rw [dist_comm (f c) (f (b k))] at htri; linarith [hab_sep k]

/-- A sequence $(x_n)$ in a metric space $(X, d)$ is *$G$-Cauchy* if $\lim_{n \to \infty}
d(x_{n + p}, x_n) = 0$ for every $p \in \mathbb{N}$. -/
def IsMetricGCauchy (x : ℕ → X) : Prop :=
  ∀ p : ℕ, Filter.Tendsto (fun n ↦ dist (x (n + p)) (x n)) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsMetricGCauchy`. -/
lemma isMetricGCauchy_def (x : ℕ → X) :
    IsMetricGCauchy x =
      (∀ p : ℕ, Filter.Tendsto (fun n ↦ dist (x (n + p)) (x n)) Filter.atTop (nhds 0)) := rfl

/-- Characterization of `IsMetricGCauchy`. -/
@[grind =] lemma isMetricGCauchy_iff {x : ℕ → X} :
    IsMetricGCauchy x ↔
      ∀ p : ℕ, Filter.Tendsto (fun n ↦ dist (x (n + p)) (x n)) Filter.atTop (nhds 0) := Iff.rfl

/-- `IsMetricGCauchy` is equivalent to quantifying over strictly positive shifts $p > 0$. -/
theorem isMetricGCauchy_iff_forall_pos {x : ℕ → X} :
    IsMetricGCauchy x ↔
      ∀ p > 0, Filter.Tendsto (fun n ↦ dist (x (n + p)) (x n)) Filter.atTop (nhds 0) := by
  refine ⟨fun h p _ ↦ h p, fun h p ↦ ?_⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp; · simp
  · exact h p hp

/-- One-step characterization of metric $G$-Cauchy sequences: $(x_n)$ is $G$-Cauchy if and only if
$\lim_{n \to \infty} d(x_{n + 1}, x_n) = 0$. -/
theorem isMetricGCauchy_iff_tendsto_succ {x : ℕ → X} :
    IsMetricGCauchy x ↔
      Filter.Tendsto (fun n ↦ dist (x (n + 1)) (x n)) Filter.atTop (nhds 0) := by
  refine ⟨fun h ↦ h 1, fun h1 p ↦ ?_⟩
  induction p with
  | zero => simp
  | succ p ih =>
    have hshift : Filter.Tendsto (fun n ↦ dist (x (n + p + 1)) (x (n + p)))
        Filter.atTop (nhds 0) := h1.comp (Filter.tendsto_add_atTop_nat p)
    have hsum : Filter.Tendsto
        (fun n ↦ dist (x (n + p + 1)) (x (n + p)) + dist (x (n + p)) (x n))
        Filter.atTop (nhds 0) := by simpa using hshift.add ih
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ dist_nonneg) fun n ↦ ?_
    simpa [Nat.add_assoc] using dist_triangle (x (n + (p + 1))) (x (n + p)) (x n)

/-- Uniformity characterization of metric $G$-Cauchy sequences via entourages. -/
theorem isMetricGCauchy_iff_uniformity {x : ℕ → X} :
    IsMetricGCauchy x ↔
      ∀ U ∈ (uniformity X).sets, ∃ k : ℕ, ∀ n ≥ k, (x n, x (n + 1)) ∈ U := by
  rw [isMetricGCauchy_iff_tendsto_succ, Metric.tendsto_atTop]
  constructor
  · intro hx U hU
    rcases Metric.mem_uniformity_dist.mp hU with ⟨ε, hε, hUε⟩
    rcases hx ε hε with ⟨k, hk⟩
    refine ⟨k, fun n hn ↦ hUε ?_⟩
    have hdist := hk n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm] at hdist
  · intro hx ε hε
    rcases hx {p : X × X | dist p.1 p.2 < ε} (Metric.dist_mem_uniformity hε) with ⟨k, hk⟩
    refine ⟨k, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]; exact hk n hn

variable (X) in
/-- A metric space $X$ is *weak $G$-complete* (in the convergence sense stated in the paper's
preliminaries) if every $G$-Cauchy sequence in $X$ converges in $X$. -/
def IsMetricWeakGComplete : Prop :=
  ∀ x : ℕ → X, IsMetricGCauchy x → ∃ c : X, Filter.Tendsto x Filter.atTop (nhds c)

variable (X) in
/-- Definitional unfolding of `IsMetricWeakGComplete`. -/
lemma isMetricWeakGComplete_def :
    IsMetricWeakGComplete X =
      (∀ x : ℕ → X, IsMetricGCauchy x → ∃ c : X, Filter.Tendsto x Filter.atTop (nhds c)) := rfl

/-- Characterization of `IsMetricWeakGComplete`. -/
@[grind =] lemma isMetricWeakGComplete_iff :
    IsMetricWeakGComplete X ↔
      ∀ x : ℕ → X, IsMetricGCauchy x → ∃ c : X, Filter.Tendsto x Filter.atTop (nhds c) := Iff.rfl

/-- Every metric space satisfying `IsMetricWeakGComplete` is complete (`CompleteSpace X`). -/
theorem completeSpace_of_isMetricWeakGComplete (hG : IsMetricWeakGComplete X) :
    CompleteSpace X := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  have hstep : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, dist (x m) (x n) < 1 / (k + 1 : ℝ) :=
    fun k ↦ Metric.cauchySeq_iff.mp hx (1 / (k + 1 : ℝ))
      (one_div_pos.mpr (Nat.cast_add_one_pos k))
  let φ : ℕ → ℕ := fun k ↦
    Nat.recOn k (Classical.choose (hstep 0)) fun j prev ↦
      max (prev + 1) (Classical.choose (hstep (j + 1)))
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_max_left _ _)
  have hφ_bound : ∀ k : ℕ, Classical.choose (hstep k) ≤ φ k := by
    rintro (_ | j); · exact le_rfl
    · exact le_max_right _ _
  have hG_sub : IsMetricGCauchy (x ∘ φ) := by
    rw [isMetricGCauchy_iff_tendsto_succ, Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_one_div_lt hε with ⟨K, hK⟩
    refine ⟨K, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    have hn1_bound : Classical.choose (hstep n) ≤ φ (n + 1) :=
      le_trans (hφ_bound n) (hφ_mono (Nat.lt_succ_self n)).le
    have hdist := Classical.choose_spec (hstep n) (φ (n + 1)) hn1_bound (φ n) (hφ_bound n)
    have hnK : (K + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hn 1
    exact hdist.trans (lt_of_le_of_lt (one_div_le_one_div_of_le (Nat.cast_add_one_pos K) hnK) hK)
  rcases hG (x ∘ φ) hG_sub with ⟨c, hc⟩
  refine ⟨c, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  rcases Metric.cauchySeq_iff.mp hx (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
  rcases Metric.tendsto_atTop.mp hc (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  let k := max N₁ N₂
  have h1 : dist (x n) (x (φ k)) < ε / 2 :=
    hN₁ n (le_trans (le_max_left _ _) hn) (φ k) (le_trans (le_max_left _ _) (hφ_mono.id_le k))
  have h2 : dist (x (φ k)) c < ε / 2 := hN₂ k (le_max_right _ _)
  linarith [dist_triangle (x n) (x (φ k)) c]

variable (X) in
/-- Cluster-point formulation of metric weak $G$-completeness: every $G$-Cauchy sequence in $X$ has
a cluster point in $X$. -/
def IsMetricClusterWeakGComplete : Prop :=
  ∀ x : ℕ → X, IsMetricGCauchy x → ∃ c : X, MapClusterPt c Filter.atTop x

variable (X) in
/-- Definitional unfolding of `IsMetricClusterWeakGComplete`. -/
lemma isMetricClusterWeakGComplete_def :
    IsMetricClusterWeakGComplete X =
      (∀ x : ℕ → X, IsMetricGCauchy x → ∃ c : X, MapClusterPt c Filter.atTop x) := rfl

/-- Characterization of `IsMetricClusterWeakGComplete`. -/
@[grind =] lemma isMetricClusterWeakGComplete_iff :
    IsMetricClusterWeakGComplete X ↔
      ∀ x : ℕ → X, IsMetricGCauchy x → ∃ c : X, MapClusterPt c Filter.atTop x := Iff.rfl

/-- Every compact metric space satisfies `IsMetricClusterWeakGComplete`. -/
theorem isMetricClusterWeakGComplete_of_compactSpace [CompactSpace X] :
    IsMetricClusterWeakGComplete X := fun x _ ↦ by
  obtain ⟨c, _, hc⟩ := isCompact_univ.exists_clusterPt (f := Filter.map x Filter.atTop)
    (Filter.le_principal_iff.mpr Filter.univ_mem)
  exact ⟨c, hc⟩

/-- Counterexample to compactness implying convergence of $G$-Cauchy sequences: the compact unit
interval $[0, 1] \subseteq \mathbb{R}$ does not satisfy `IsMetricWeakGComplete`. -/
theorem not_isMetricWeakGComplete_unitInterval :
    ¬ IsMetricWeakGComplete (Set.Icc (0 : ℝ) 1) := by
  intro hG
  let s : ℕ → ℕ := fun n ↦ Nat.sqrt (n + 1)
  let r : ℕ → ℕ := fun n ↦ n + 1 - s n * s n
  let val : ℕ → ℝ := fun n ↦
    if s n % 2 = 0 then (r n : ℝ) / (2 * (s n : ℝ) + 1)
    else 1 - (r n : ℝ) / (2 * (s n : ℝ) + 1)
  have hsq_succ : ∀ k : ℕ, (k + 1) * (k + 1) = k * k + 2 * k + 1 := fun _ ↦ by ring
  have hs_le : ∀ n : ℕ, s n * s n ≤ n + 1 := fun n ↦ Nat.sqrt_le (n + 1)
  have hs_lt : ∀ n : ℕ, n + 1 < (s n + 1) * (s n + 1) := fun n ↦ Nat.lt_succ_sqrt (n + 1)
  have hr_le : ∀ n : ℕ, r n ≤ 2 * s n := fun n ↦ by
    have h1 := hs_le n; have h2 := hs_lt n; rw [hsq_succ] at h2; dsimp [r]; omega
  have hden_pos : ∀ n : ℕ, (0 : ℝ) < 2 * (s n : ℝ) + 1 := fun n ↦ by positivity
  have hval_mem : ∀ n : ℕ, val n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    have hr_cast : (r n : ℝ) ≤ 2 * (s n : ℝ) := by exact_mod_cast hr_le n
    have hdiv_nonneg : 0 ≤ (r n : ℝ) / (2 * (s n : ℝ) + 1) := by positivity
    have hdiv_le : (r n : ℝ) / (2 * (s n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (hden_pos n)]; linarith
    dsimp [val]; split_ifs <;> constructor <;> linarith
  let x : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨val n, hval_mem n⟩
  have hstep : ∀ n : ℕ, dist (x (n + 1)) (x n) = 1 / (2 * (s n : ℝ) + 1) := by
    intro n
    change |val (n + 1) - val n| = 1 / (2 * (s n : ℝ) + 1)
    have h1 := hs_le n; have h2 := hs_lt n; have hpos := hden_pos n
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt h2) with hlt | heq
    · have hs_le' : s (n + 1) ≤ s n := by
        by_contra hnot
        have hge : s n + 1 ≤ s (n + 1) := by omega
        exact absurd (le_trans (Nat.mul_le_mul hge hge) (hs_le (n + 1))) (not_le_of_gt hlt)
      have hs_eq : s (n + 1) = s n :=
        le_antisymm hs_le' (Nat.sqrt_le_sqrt (Nat.le_succ (n + 1)))
      have hr_eq : r (n + 1) = r n + 1 := by dsimp [r]; rw [hs_eq]; omega
      dsimp [val]; rw [hs_eq, hr_eq]; push_cast
      split_ifs
      · have hdiff : ((r n : ℝ) + 1) / (2 * (s n : ℝ) + 1) -
            (r n : ℝ) / (2 * (s n : ℝ) + 1) = 1 / (2 * (s n : ℝ) + 1) := by ring
        rw [hdiff, abs_of_pos (one_div_pos.mpr hpos)]
      · have hdiff : (1 - ((r n : ℝ) + 1) / (2 * (s n : ℝ) + 1)) -
            (1 - (r n : ℝ) / (2 * (s n : ℝ) + 1)) = -(1 / (2 * (s n : ℝ) + 1)) := by ring
        rw [hdiff, abs_neg, abs_of_pos (one_div_pos.mpr hpos)]
    · have hs_eq : s (n + 1) = s n + 1 := by
        dsimp [s]; rw [show n + 1 + 1 = (s n + 1) * (s n + 1) by omega, Nat.sqrt_eq]
      have hr_next : r (n + 1) = 0 := by dsimp [r]; rw [hs_eq]; omega
      have hr_curr : r n = 2 * s n := by rw [hsq_succ] at heq; dsimp [r]; omega
      dsimp [val]; rw [hs_eq, hr_next, hr_curr]
      rcases Nat.mod_two_eq_zero_or_one (s n) with hmod | hmod
      · simp only [hmod, show (s n + 1) % 2 = 1 by omega, ↓reduceIte, one_ne_zero, Nat.cast_zero,
          zero_div, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
        have hdiff : 1 - 2 * (s n : ℝ) / (2 * (s n : ℝ) + 1) =
            1 / (2 * (s n : ℝ) + 1) := by field_simp; ring
        rw [hdiff, abs_of_pos (one_div_pos.mpr hpos)]
      · simp only [hmod, show (s n + 1) % 2 = 0 by omega, one_ne_zero, ↓reduceIte, Nat.cast_zero,
          zero_div, Nat.cast_mul, Nat.cast_ofNat]
        have hdiff : 0 - (1 - 2 * (s n : ℝ) / (2 * (s n : ℝ) + 1)) =
            -(1 / (2 * (s n : ℝ) + 1)) := by field_simp; ring
        rw [hdiff, abs_neg, abs_of_pos (one_div_pos.mpr hpos)]
  have hx_gc : IsMetricGCauchy x := by
    rw [isMetricGCauchy_iff_tendsto_succ, Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_one_div_lt hε with ⟨K, hK⟩
    refine ⟨(K + 1) * (K + 1), fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, hstep n]
    have hsK : (K + 1 : ℝ) ≤ (s n : ℝ) := by
      exact_mod_cast (Nat.le_sqrt.mpr (by omega) : K + 1 ≤ _)
    exact lt_of_le_of_lt
      (one_div_le_one_div_of_le (Nat.cast_add_one_pos K) (by linarith)) hK
  rcases hG x hx_gc with ⟨c, hc⟩
  rcases Metric.tendsto_atTop.mp hc (1 / 2) (by norm_num) with ⟨N, hN⟩
  let nEven := (2 * N + 1) * (2 * N + 3)
  let nOdd := (2 * N + 2) * (2 * N + 4)
  have hsqEven : nEven + 1 = (2 * N + 2) * (2 * N + 2) := by dsimp [nEven]; ring
  have hsqOdd : nOdd + 1 = (2 * N + 3) * (2 * N + 3) := by dsimp [nOdd]; ring
  have hsEven : s nEven = 2 * N + 2 := by dsimp [s]; rw [hsqEven, Nat.sqrt_eq]
  have hsOdd : s nOdd = 2 * N + 3 := by dsimp [s]; rw [hsqOdd, Nat.sqrt_eq]
  have hxEven : (x nEven : ℝ) = 0 := by
    change val nEven = 0
    have hr0 : r nEven = 0 := by dsimp [r]; rw [hsEven, hsqEven, Nat.sub_self]
    simp [val, show s nEven % 2 = 0 by rw [hsEven]; omega, hr0]
  have hxOdd : (x nOdd : ℝ) = 1 := by
    change val nOdd = 1
    have hr0 : r nOdd = 0 := by dsimp [r]; rw [hsOdd, hsqOdd, Nat.sub_self]
    simp [val, show s nOdd % 2 = 1 by rw [hsOdd]; omega, hr0]
  have hd0 : |(0 : ℝ) - (c : ℝ)| < 1 / 2 := by
    simpa [Subtype.dist_eq, Real.dist_eq, hxEven] using hN nEven (by dsimp [nEven]; nlinarith)
  have hd1 : |(1 : ℝ) - (c : ℝ)| < 1 / 2 := by
    simpa [Subtype.dist_eq, Real.dist_eq, hxOdd] using hN nOdd (by dsimp [nOdd]; nlinarith)
  rw [abs_lt] at hd0 hd1
  linarith

end MetricPreliminaries

end Papers.arxiv_2311_02325
