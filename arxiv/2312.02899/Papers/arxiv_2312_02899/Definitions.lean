module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Liu, David Walmsley, James Xue,
   "Ultra hypercyclicity and its connections to mixing properties", arXiv:2312.02899,
   https://arxiv.org/abs/2312.02899. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Dynamics.LinearDynamics.Chaos.UltraHypercyclicity

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity

/-!
# Linear Dynamics Definitions, Implication Diagram, and the Ultra Hypercyclicity Criterion

Formalization of Section 1 and the operator-theoretic foundations of Section 2 of Martin Liu,
David Walmsley, and James Xue, *Ultra hypercyclicity and its connections to mixing properties*
(`arXiv:2312.02899`, 2025-11-19):

1. First-class bridge lemmas equipping Fréchet spaces (`IsFrechetSpace`) and separable Fréchet
   spaces with uniform additive group, continuous addition, continuous scalar multiplication,
   $T_1$ separation, Baire property, and second-countability instances.
2. Return-set characterizations of hypercyclic vectors, Birkhoff's transitivity theorem on separable
   Fréchet spaces, and the long-return-interval characterization of weak mixing on Fréchet spaces.
3. Exact set-theoretic formulations of strong hypercyclicity, ultra hypercyclicity, hypermixing,
   and supermixing, together with all implications in Diagram 1 and the weak-mixing implication.
4. The ultra hypercyclicity kernel-convergence criterion, non-injectivity of ultra hypercyclic
   operators on nontrivial Fréchet spaces, and the weak-mixing implication on Fréchet spaces.
5. Joint non-vacuity realization on the separable complex Fréchet space `ℕ → ℂ` via the
   unilateral left shift.

## Main declarations

* `Papers.arxiv_2312_02899.frechet_isUniformAddGroup`,
  `Papers.arxiv_2312_02899.frechet_isTopologicalAddGroup`,
  `Papers.arxiv_2312_02899.frechet_continuousAdd`,
  `Papers.arxiv_2312_02899.frechet_continuousSMul`,
  `Papers.arxiv_2312_02899.frechet_t1Space`,
  `Papers.arxiv_2312_02899.frechet_baireSpace`,
  `Papers.arxiv_2312_02899.separable_frechet_secondCountableTopology`: Fréchet-space topology
  and uniformity bridges.
* `Papers.arxiv_2312_02899.mem_returnSet_singleton_iff`,
  `Papers.arxiv_2312_02899.isHypercyclicVector_iff_returnSet_pos_nonempty`,
  `Papers.arxiv_2312_02899.isHypercyclicVector_iff_returnSet_pos_nonempty_frechet`,
  `Papers.arxiv_2312_02899.birkhoff_transitivity_frechet`,
  `Papers.arxiv_2312_02899.isTopologicallyWeaklyMixing_iff_hasLongReturnIntervals_frechet`:
  return-set, Birkhoff transitivity, and weak-mixing characterizations.
* `Papers.arxiv_2312_02899.isStronglyHypercyclic_iff_compl_singleton_subset`,
  `Papers.arxiv_2312_02899.isUltraHypercyclicFor_iff_iUnion_iInter`,
  `Papers.arxiv_2312_02899.isUltraHypercyclic_iff_exists_iUnion_iInter`,
  `Papers.arxiv_2312_02899.isHypermixing_iff_iUnion_iInter`,
  `Papers.arxiv_2312_02899.isHypermixing_iff_iUnion_iInter_pos`,
  `Papers.arxiv_2312_02899.isSupermixing_iff_closure_iUnion_iInter`: Definition 1.1 and Remark 1.2
  characterizations.
* `Papers.arxiv_2312_02899.isStronglyHypercyclic_implies_hypercyclic_frechet`,
  `Papers.arxiv_2312_02899.isWeaklyMixing_implies_hypercyclic_frechet`,
  `Papers.arxiv_2312_02899.diagram_implications_frechet`: Diagram 1 implications on separable
  Fréchet spaces.
* `Papers.arxiv_2312_02899.ultraHypercyclicityCriterion`,
  `Papers.arxiv_2312_02899.ultraHypercyclicityCriterion_frechet`,
  `Papers.arxiv_2312_02899.ultraHypercyclicFor_not_injective`,
  `Papers.arxiv_2312_02899.ultraHypercyclic_not_injective`,
  `Papers.arxiv_2312_02899.ultraHypercyclic_implies_weaklyMixing`: Section 2 operator-theoretic
  criterion, non-injectivity, and weak-mixing implication.
* `Papers.arxiv_2312_02899.exists_nontrivial_separable_frechet_hypermixing`: concrete joint
  non-vacuity realization on `ℕ → ℂ`.

## Source correspondence

* `main.tex` (`arXiv:2312.02899`, 2025-11-19):
  - Section 1 (`main.tex:98-100`): `mem_returnSet_singleton_iff`,
    `isHypercyclicVector_iff_returnSet_pos_nonempty`,
    `isHypercyclicVector_iff_returnSet_pos_nonempty_frechet`, `birkhoff_transitivity_frechet`,
    `isTopologicallyWeaklyMixing_iff_hasLongReturnIntervals_frechet`.
  - Definition 1.1 and Remark 1.2 (`main.tex:110-131`):
    `isStronglyHypercyclic_iff_compl_singleton_subset`,
    `isUltraHypercyclicFor_iff_iUnion_iInter`, `isUltraHypercyclic_iff_exists_iUnion_iInter`,
    `isHypermixing_iff_iUnion_iInter`, `isHypermixing_iff_iUnion_iInter_pos`,
    `isSupermixing_iff_closure_iUnion_iInter`.
  - Diagram 1 (`\label{tab:diagram}`, `main.tex:134-147`):
    `isStronglyHypercyclic_implies_hypercyclic_frechet`,
    `isWeaklyMixing_implies_hypercyclic_frechet`, `diagram_implications_frechet`.
  - Theorem 2.1 (`\label{ultra hyp criterion}`, `main.tex:201-203`):
    `ultraHypercyclicityCriterion`, `ultraHypercyclicityCriterion_frechet`.
  - Remark 2.2 (`\label{ultra hyp not injective}`, `main.tex:207-209`):
    `ultraHypercyclicFor_not_injective`, `ultraHypercyclic_not_injective`.
  - Proposition 2.3 (`\label{ultra hyp implies weak mixing}`, `main.tex:212-218`):
    `ultraHypercyclic_implies_weaklyMixing`.
-/

@[expose] public section

namespace Papers.arxiv_2312_02899

open Dynamics Filter Set Topology UniformSpace
open scoped Uniformity

section FrechetHelpers

/-- Every Fréchet space over a nontrivially normed field is a uniform additive group. -/
theorem frechet_isUniformAddGroup (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [hX : IsFrechetSpace 𝕜 X] : IsUniformAddGroup X :=
  hX.isUniformAddGroup

/-- Every Fréchet space over a nontrivially normed field is a topological additive group. -/
theorem frechet_isTopologicalAddGroup (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [hX : IsFrechetSpace 𝕜 X] : IsTopologicalAddGroup X := by
  have := hX.isUniformAddGroup
  infer_instance

/-- Addition on a Fréchet space over a nontrivially normed field is jointly continuous. -/
theorem frechet_continuousAdd (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [hX : IsFrechetSpace 𝕜 X] : ContinuousAdd X := by
  have := hX.isUniformAddGroup
  infer_instance

/-- Scalar multiplication on a Fréchet space over a nontrivially normed field is jointly
continuous. -/
theorem frechet_continuousSMul (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsFrechetSpace 𝕜 X] : ContinuousSMul 𝕜 X :=
  (PolynormableSpace.withSeminorms 𝕜 X).continuousSMul

/-- Every Fréchet space over a nontrivially normed field is a $T_1$ topological space. -/
theorem frechet_t1Space (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [hX : IsFrechetSpace 𝕜 X] : T1Space X := by
  have := hX.t2Space
  infer_instance

/-- Every Fréchet space over a nontrivially normed field is a Baire space. -/
theorem frechet_baireSpace (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] [hX : IsFrechetSpace 𝕜 X] : BaireSpace X :=
  hX.baireSpace

/-- Every separable Fréchet space over a nontrivially normed field is second-countable. -/
theorem separable_frechet_secondCountableTopology (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [hX : IsFrechetSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] : SecondCountableTopology X := by
  have := hX.isUniformAddGroup
  have := hX.firstCountableTopology
  have : (𝓤 X).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact UniformSpace.secondCountable_of_separable X

end FrechetHelpers

section ReturnSetsAndBirkhoff

/-- For a continuous linear operator $T : X \to_L[\mathbb{K}] X$, $n \in \mathrm{returnSet}\
T\ \{x\}\ U$ holds if and only if $(T^n)(x) \in U$. -/
lemma mem_returnSet_singleton_iff {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X →L[𝕜] X) (x : X) (U : Set X) (n : ℕ) :
    n ∈ returnSet (⇑T) {x} U ↔ (T ^ n) x ∈ U := by
  simp only [returnSet_clm_eq, Set.image_singleton, Set.singleton_inter_nonempty]

/-- On any $T_1$ topological vector space $X$ over a nontrivially normed field $\mathbb{K}$, a
vector $x \in X$ is hypercyclic for $T : X \to_L[\mathbb{K}] X$ if and only if for every nonempty
open set $U \subseteq X$, the positive-time return set $\{n \in \mathbb{N} \mid 1 \le n \land
(T^n)(x) \in U\}$ is nonempty. -/
theorem isHypercyclicVector_iff_returnSet_pos_nonempty {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [T1Space X] [ContinuousAdd X] [ContinuousSMul 𝕜 X] (T : X →L[𝕜] X) (x : X) :
    IsHypercyclicVector T x ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → (returnSet (⇑T) {x} U ∩ Set.Ici 1).Nonempty := by
  refine ⟨fun hx U hU hUne ↦ ?_, fun h ↦ ?_⟩
  · by_cases hnt : Nontrivial X
    · have hperf : PerfectSpace X := perfectSpace_of_module 𝕜 X
      have hne_diff : (U \ {x}).Nonempty := by
        obtain ⟨u, hu⟩ := hUne
        by_cases hux : u = x
        · subst hux
          obtain ⟨z, ⟨hzU, _⟩, hzx⟩ :=
            preperfect_iff_nhds.mp hU.preperfect u hu U (hU.mem_nhds hu)
          exact ⟨z, hzU, hzx⟩
        · exact ⟨u, hu, hux⟩
      obtain ⟨_, ⟨hnU, hnx⟩, n, rfl⟩ := (isHypercyclicVector_iff.mp hx).inter_open_nonempty
        (U \ {x}) (hU.sdiff isClosed_singleton) hne_diff
      have hn_pos : 1 ≤ n := by
        by_contra hlt
        have hn0 : n = 0 := by omega
        subst hn0
        exact hnx rfl
      exact ⟨n, (mem_returnSet_singleton_iff T x U n).mpr hnU, hn_pos⟩
    · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
      obtain ⟨u, hu⟩ := hUne
      refine ⟨1, (mem_returnSet_singleton_iff T x U 1).mpr ?_, Set.mem_Ici.mpr le_rfl⟩
      simpa only [Subsingleton.elim ((T ^ 1) x) u] using hu
  · rw [isHypercyclicVector_iff, dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨n, hnU, _⟩ := h U hU hUne
    exact ⟨(T ^ n) x, (mem_returnSet_singleton_iff T x U n).mp hnU, ⟨n, rfl⟩⟩

/-- On any Fréchet space $X$ over a nontrivially normed field $\mathbb{K}$, a vector $x \in X$ is
hypercyclic for $T : X \to_L[\mathbb{K}] X$ if and only if every nonempty open subset
$U \subseteq X$ is visited by $(T^n)(x)$ at some strictly positive index $1 \le n$. -/
theorem isHypercyclicVector_iff_returnSet_pos_nonempty_frechet {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
    [IsFrechetSpace 𝕜 X] (T : X →L[𝕜] X) (x : X) :
    IsHypercyclicVector T x ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → (returnSet (⇑T) {x} U ∩ Set.Ici 1).Nonempty := by
  have := frechet_t1Space 𝕜 X
  have := frechet_continuousAdd 𝕜 X
  have := frechet_continuousSMul 𝕜 X
  exact isHypercyclicVector_iff_returnSet_pos_nonempty T x

/-- **Birkhoff transitivity theorem on separable Fréchet spaces**: a continuous linear operator
$T : X \to_L[\mathbb{K}] X$ on a separable Fréchet space over a nontrivially normed field
$\mathbb{K}$ is hypercyclic if and only if it is topologically transitive. -/
theorem birkhoff_transitivity_frechet {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [IsFrechetSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] (T : X →L[𝕜] X) :
    IsHypercyclic T ↔ IsTopologicallyTransitive (⇑T) := by
  have := frechet_t1Space 𝕜 X
  have := frechet_continuousAdd 𝕜 X
  have := frechet_continuousSMul 𝕜 X
  have := frechet_baireSpace 𝕜 X
  have := separable_frechet_secondCountableTopology 𝕜 X
  exact isHypercyclic_iff_isTopologicallyTransitive T

/-- On any Fréchet space $X$ over a nontrivially normed field $\mathbb{K}$, a continuous linear
operator $T : X \to_L[\mathbb{K}] X$ is topologically weakly mixing if and only if its return
sets contain arbitrarily long intervals. -/
theorem isTopologicallyWeaklyMixing_iff_hasLongReturnIntervals_frechet {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
    [IsFrechetSpace 𝕜 X] (T : X →L[𝕜] X) :
    IsTopologicallyWeaklyMixing (⇑T) ↔ HasLongReturnIntervals (⇑T) := by
  have := frechet_t1Space 𝕜 X
  have := frechet_continuousAdd 𝕜 X
  have := frechet_continuousSMul 𝕜 X
  exact isTopologicallyWeaklyMixing_clm_iff_hasLongReturnIntervals T

end ReturnSetsAndBirkhoff

section MixingDefinitionsAndDiagram

section SetTheoreticCharacterizations

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]

/-- Strong hypercyclicity of $T : X \to_L[\mathbb{K}] X$ holds if and only if every nonempty
open subset $U \subseteq X$ satisfies $X \setminus \{0\} \subseteq \bigcup_{n=0}^\infty T^n(U)$. -/
theorem isStronglyHypercyclic_iff_compl_singleton_subset (T : X →L[𝕜] X) :
    IsStronglyHypercyclic T ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ({0}ᶜ : Set X) ⊆ ⋃ n : ℕ, (T ^ n) '' U := by
  simp only [isStronglyHypercyclic_iff, Set.subset_def, Set.mem_compl_iff, Set.mem_singleton_iff,
    Set.mem_iUnion]

/-- Ultra hypercyclicity along a sequence $n : \mathbb{N} \to \mathbb{N}$ holds if and only if
$\bigcup_{i=0}^\infty \bigcap_{k=i}^\infty T^{n_k}(U) = X$ for every nonempty open set
$U \subseteq X$. -/
theorem isUltraHypercyclicFor_iff_iUnion_iInter (T : X →L[𝕜] X) (n : ℕ → ℕ) :
    IsUltraHypercyclicFor T n ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → (⋃ i : ℕ, ⋂ k ≥ i, (T ^ n k) '' U) = Set.univ :=
  Dynamics.isUltraHypercyclicFor_iff_iUnion_iInter T n

/-- Ultra hypercyclicity of $T : X \to_L[\mathbb{K}] X$ holds if and only if there exists a
strictly increasing sequence of positive integers $(n_k)$ such that
$\bigcup_{i=0}^\infty \bigcap_{k=i}^\infty T^{n_k}(U) = X$ for every nonempty open set
$U \subseteq X$. -/
theorem isUltraHypercyclic_iff_exists_iUnion_iInter (T : X →L[𝕜] X) :
    IsUltraHypercyclic T ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧
        ∀ U : Set X, IsOpen U → U.Nonempty → (⋃ i : ℕ, ⋂ k ≥ i, (T ^ n k) '' U) = Set.univ := by
  simp only [isUltraHypercyclic_iff, isUltraHypercyclicFor_iff_iUnion_iInter]

/-- Hypermixing of $T : X \to_L[\mathbb{K}] X$ holds if and only if
$\bigcup_{i=0}^\infty \bigcap_{n=i}^\infty T^n(U) = X$ for every nonempty open set
$U \subseteq X$. -/
theorem isHypermixing_iff_iUnion_iInter (T : X →L[𝕜] X) :
    IsHypermixing T ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → (⋃ i : ℕ, ⋂ n ≥ i, (T ^ n) '' U) = Set.univ := by
  simp only [isHypermixing_iff_forall, Set.eq_univ_iff_forall, Set.mem_iUnion, Set.mem_iInter]

/-- Hypermixing of $T : X \to_L[\mathbb{K}] X$ holds if and only if
$\bigcup_{i=0}^\infty \bigcap_{k=i}^\infty T^{k+1}(U) = X$ for every nonempty open set
$U \subseteq X$. -/
theorem isHypermixing_iff_iUnion_iInter_pos (T : X →L[𝕜] X) :
    IsHypermixing T ↔
      ∀ U : Set X, IsOpen U → U.Nonempty →
        (⋃ i : ℕ, ⋂ k ≥ i, (T ^ (k + 1)) '' U) = Set.univ := by
  rw [isHypermixing_iff]
  exact isUltraHypercyclicFor_iff_iUnion_iInter T (fun k ↦ k + 1)

/-- Supermixing of $T : X \to_L[\mathbb{K}] X$ holds if and only if
$\overline{\bigcup_{i=0}^\infty \bigcap_{n=i}^\infty T^n(U)} = X$ for every nonempty open set
$U \subseteq X$. -/
theorem isSupermixing_iff_closure_iUnion_iInter (T : X →L[𝕜] X) :
    IsSupermixing T ↔
      ∀ U : Set X, IsOpen U → U.Nonempty →
        closure (⋃ i : ℕ, ⋂ n ≥ i, (T ^ n) '' U) = Set.univ :=
  Dynamics.isSupermixing_iff_closure_eq_univ T

end SetTheoreticCharacterizations

section DiagramFrechet

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
  [IsFrechetSpace 𝕜 X] [TopologicalSpace.SeparableSpace X]

/-- Every strongly hypercyclic continuous linear operator on a separable Fréchet space over a
nontrivially normed field $\mathbb{K}$ is hypercyclic. -/
theorem isStronglyHypercyclic_implies_hypercyclic_frechet {T : X →L[𝕜] X}
    (hT : IsStronglyHypercyclic T) : IsHypercyclic T := by
  have := frechet_continuousSMul 𝕜 X
  have := frechet_baireSpace 𝕜 X
  have := separable_frechet_secondCountableTopology 𝕜 X
  exact hT.isHypercyclic

/-- Every topologically weakly mixing continuous linear operator on a separable Fréchet space
over a nontrivially normed field $\mathbb{K}$ is hypercyclic. -/
theorem isWeaklyMixing_implies_hypercyclic_frechet {T : X →L[𝕜] X}
    (hT : IsTopologicallyWeaklyMixing (⇑T)) : IsHypercyclic T :=
  (birkhoff_transitivity_frechet T).mpr hT.isTopologicallyTransitive

/-- Complete implication diagram on a separable Fréchet space over a nontrivially normed field
$\mathbb{K}$, combining the seven implications between hypermixing, supermixing, mixing, ultra
hypercyclicity, weak mixing, strong hypercyclicity, and hypercyclicity with the weak-mixing
implication from ultra hypercyclicity. -/
theorem diagram_implications_frechet (T : X →L[𝕜] X) :
    (IsHypermixing T → IsSupermixing T) ∧
      (IsSupermixing T → IsTopologicallyMixing (⇑T)) ∧
      (IsHypermixing T → IsUltraHypercyclic T) ∧
      (IsUltraHypercyclic T → IsStronglyHypercyclic T) ∧
      (IsTopologicallyMixing (⇑T) → IsTopologicallyWeaklyMixing (⇑T)) ∧
      (IsTopologicallyWeaklyMixing (⇑T) → IsHypercyclic T) ∧
      (IsStronglyHypercyclic T → IsHypercyclic T) ∧
      (IsUltraHypercyclic T → IsTopologicallyWeaklyMixing (⇑T)) :=
  ⟨IsHypermixing.isSupermixing,
    IsSupermixing.isTopologicallyMixing,
    IsHypermixing.isUltraHypercyclic,
    IsUltraHypercyclic.isStronglyHypercyclic,
    IsTopologicallyMixing.isTopologicallyWeaklyMixing,
    isWeaklyMixing_implies_hypercyclic_frechet,
    isStronglyHypercyclic_implies_hypercyclic_frechet,
    IsUltraHypercyclic.isTopologicallyWeaklyMixing⟩

end DiagramFrechet

end MixingDefinitionsAndDiagram

section UltraHypercyclicitySectionTwo

/-- **Ultra hypercyclicity criterion**: on a first-countable topological vector space $X$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, if $S : X \to X$ is a right inverse of
$T : X \to_L[\mathbb{K}] X$ (which entails surjectivity of $T$), then $T$ is ultra hypercyclic for
$(n_k)$ if and only if for every nonzero $x \in X$ and every $y \in X$, there exists a sequence
$(u_k)$ with $u_k \in \ker(T^{n_k})$ such that $S^{[n_k]}(x) + u_k \to y$. -/
theorem ultraHypercyclicityCriterion {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]
    [FirstCountableTopology X] {T : X →L[𝕜] X} {S : X → X}
    (hS : Function.RightInverse S T) (n : ℕ → ℕ) :
    IsUltraHypercyclicFor T n ↔
      ∀ x : X, x ≠ 0 → ∀ y : X,
        ∃ u : ℕ → X, (∀ k : ℕ, u k ∈ LinearMap.ker ((T ^ n k).toLinearMap)) ∧
          Filter.Tendsto (fun k : ℕ ↦ (S^[n k]) x + u k) Filter.atTop (nhds y) :=
  isUltraHypercyclicFor_iff_exists_ker_tendsto hS n

/-- **Ultra hypercyclicity criterion on Fréchet spaces**: specialization of
`ultraHypercyclicityCriterion` to a Fréchet space $X$ over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$, where topological group structure, continuous scalar multiplication, and
first-countability hold automatically. -/
theorem ultraHypercyclicityCriterion_frechet {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [UniformSpace X] [IsFrechetSpace 𝕜 X] {T : X →L[𝕜] X} {S : X → X}
    (hS : Function.RightInverse S T) (n : ℕ → ℕ) :
    IsUltraHypercyclicFor T n ↔
      ∀ x : X, x ≠ 0 → ∀ y : X,
        ∃ u : ℕ → X, (∀ k : ℕ, u k ∈ LinearMap.ker ((T ^ n k).toLinearMap)) ∧
          Filter.Tendsto (fun k : ℕ ↦ (S^[n k]) x + u k) Filter.atTop (nhds y) := by
  have := frechet_isTopologicalAddGroup 𝕜 X
  have := frechet_continuousSMul 𝕜 X
  have := (‹IsFrechetSpace 𝕜 X›).firstCountableTopology
  exact ultraHypercyclicityCriterion hS n

/-- On a nontrivial Fréchet space $X$ over a nontrivially normed field $\mathbb{K}$, no operator
satisfying `IsUltraHypercyclicFor T n` is injective. -/
theorem ultraHypercyclicFor_not_injective {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [IsFrechetSpace 𝕜 X] [Nontrivial X]
    {T : X →L[𝕜] X} {n : ℕ → ℕ} (hT : IsUltraHypercyclicFor T n) :
    ¬ Function.Injective T := by
  have := frechet_t1Space 𝕜 X
  exact hT.not_injective

/-- On a nontrivial Fréchet space $X$ over a nontrivially normed field $\mathbb{K}$, no ultra
hypercyclic continuous linear operator is injective. -/
theorem ultraHypercyclic_not_injective {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [IsFrechetSpace 𝕜 X] [Nontrivial X]
    {T : X →L[𝕜] X} (hT : IsUltraHypercyclic T) :
    ¬ Function.Injective T := by
  have := frechet_t1Space 𝕜 X
  exact hT.not_injective

/-- On any Fréchet space $X$ over a nontrivially normed field $\mathbb{K}$, every ultra
hypercyclic continuous linear operator $T : X \to_L[\mathbb{K}] X$ is topologically weakly mixing
and has arbitrarily long return intervals. -/
theorem ultraHypercyclic_implies_weaklyMixing {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [IsFrechetSpace 𝕜 X]
    {T : X →L[𝕜] X} (hT : IsUltraHypercyclic T) :
    IsTopologicallyWeaklyMixing (⇑T) ∧ HasLongReturnIntervals (⇑T) := by
  have := frechet_t1Space 𝕜 X
  have := frechet_continuousAdd 𝕜 X
  have := frechet_continuousSMul 𝕜 X
  exact ⟨hT.isTopologicallyWeaklyMixing, hT.hasLongReturnIntervals⟩

end UltraHypercyclicitySectionTwo

section NonVacuityWitness

private noncomputable def complexLeftShift : (ℕ → ℂ) →L[ℂ] (ℕ → ℂ) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (j + 1)

private def complexRightShift (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | j + 1 => x j

private lemma rightInverse_complexRightShift :
    Function.RightInverse complexRightShift complexLeftShift := fun x ↦ by
  ext j
  rfl

private lemma complexLeftShift_pow_apply (k : ℕ) (x : ℕ → ℂ) (j : ℕ) :
    (complexLeftShift ^ k) x j = x (j + k) := by
  induction k generalizing x j with
  | zero => simp
  | succ k ih =>
    rw [clm_pow_apply_eq_iterate, Function.iterate_succ_apply, ← clm_pow_apply_eq_iterate, ih]
    simp [complexLeftShift, Nat.add_assoc]

private lemma isHypermixing_complexLeftShift : IsHypermixing complexLeftShift := by
  rw [isHypermixing_iff, isUltraHypercyclicFor_iff]
  intro U hU ⟨u, hu⟩ x
  obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp hU u hu
  refine ⟨I.sup id + 1, fun k hk ↦ ?_⟩
  let w : ℕ → ℂ := fun j ↦ if j < k + 1 then u j else x (j - (k + 1))
  refine ⟨w, hsub fun j hj ↦ ?_, ?_⟩
  · have hlt : j < k + 1 := by
      have hle : j ≤ I.sup id := Finset.le_sup (f := id) hj
      omega
    dsimp only [w]
    rw [ite_eq_left hlt]
    exact (ht j hj).2
  · ext j
    have hge : ¬ j + (k + 1) < k + 1 := by omega
    rw [complexLeftShift_pow_apply]
    dsimp only [w]
    rw [ite_eq_right hge, Nat.add_sub_cancel]

/-- Joint non-vacuity realization on the nontrivial separable complex Fréchet space `ℕ → ℂ`:
the unilateral left shift operator together with its zero-padded right inverse satisfies
hypermixing, ultra hypercyclicity, supermixing, strong hypercyclicity, topological mixing,
topological weak mixing, arbitrarily long return intervals, topological transitivity,
hypercyclicity, the kernel-convergence criterion, non-injectivity, and surjectivity. -/
theorem exists_nontrivial_separable_frechet_hypermixing :
    Nontrivial (ℕ → ℂ) ∧
      IsFrechetSpace ℂ (ℕ → ℂ) ∧
      TopologicalSpace.SeparableSpace (ℕ → ℂ) ∧
      ∃ (T : (ℕ → ℂ) →L[ℂ] (ℕ → ℂ)) (S : (ℕ → ℂ) → (ℕ → ℂ)),
        Function.RightInverse S T ∧
        IsHypermixing T ∧
        IsUltraHypercyclic T ∧
        IsSupermixing T ∧
        IsStronglyHypercyclic T ∧
        IsTopologicallyMixing (⇑T) ∧
        IsTopologicallyWeaklyMixing (⇑T) ∧
        HasLongReturnIntervals (⇑T) ∧
        IsTopologicallyTransitive (⇑T) ∧
        IsHypercyclic T ∧
        (∀ x : ℕ → ℂ, x ≠ 0 → ∀ y : ℕ → ℂ,
          ∃ u : ℕ → (ℕ → ℂ),
            (∀ k : ℕ, u k ∈ LinearMap.ker ((T ^ (k + 1)).toLinearMap)) ∧
            Filter.Tendsto (fun k : ℕ ↦ (S^[k + 1]) x + u k) Filter.atTop (nhds y)) ∧
        ¬ Function.Injective T ∧
        Function.Surjective T := by
  have hfrechet_C : IsFrechetSpace ℂ ℂ := IsFrechetSpace.of_normed
  have hfrechet_pi : IsFrechetSpace ℂ (ℕ → ℂ) := IsFrechetSpace.pi
  have hhm : IsHypermixing complexLeftShift := isHypermixing_complexLeftShift
  have huh : IsUltraHypercyclic complexLeftShift := hhm.isUltraHypercyclic
  have hsm : IsSupermixing complexLeftShift := hhm.isSupermixing
  have hsh : IsStronglyHypercyclic complexLeftShift := huh.isStronglyHypercyclic
  have hwm : IsTopologicallyWeaklyMixing (⇑complexLeftShift) ∧
      HasLongReturnIntervals (⇑complexLeftShift) :=
    ultraHypercyclic_implies_weaklyMixing huh
  have hcrit :=
    (ultraHypercyclicityCriterion_frechet rightInverse_complexRightShift (fun k ↦ k + 1)).mp
      (isHypermixing_iff.mp hhm)
  refine ⟨inferInstance, hfrechet_pi, inferInstance, complexLeftShift, complexRightShift,
    rightInverse_complexRightShift, hhm, huh, hsm, hsh, hsm.isTopologicallyMixing, hwm.1, hwm.2,
    hwm.1.isTopologicallyTransitive,
    isStronglyHypercyclic_implies_hypercyclic_frechet hsh, hcrit,
    ultraHypercyclic_not_injective huh, rightInverse_complexRightShift.surjective⟩

end NonVacuityWitness

end Papers.arxiv_2312_02899
