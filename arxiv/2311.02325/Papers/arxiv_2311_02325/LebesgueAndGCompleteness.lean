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

public import Papers.arxiv_2311_02325.Preliminaries

/-!
# Lebesgue Property and (Weak) $G$-Completeness in Generalized Quasi-Uniform Spaces

This module formalizes Section 3 of Sugata Adhya and A. Deb Ray, *Lebesgue Property and
$G$-completeness in Generalized Quasi-uniform Spaces* (`arXiv:2311.02325v1`) in Lean with standard
axioms.

It develops net convergence and cluster points in generalized topological spaces and generalized
quasi-uniform spaces, Cauchy nets, pseudo-Cauchy nets, and $G$-Cauchy sequences, completeness,
Lebesgue, strongly Lebesgue, sequentially Lebesgue, $G$-complete, and weak $G$-complete
generalized quasi-uniform spaces, open-cover compactness and the theorem that every compact
generalized quasi-uniform space is strongly Lebesgue, the discrete-integer separation between
Lebesgue and strongly Lebesgue spaces, and the countable-base theorem showing that every
sequentially Lebesgue generalized quasi-uniform space with a countable base is weak $G$-complete.

## Main declarations

- `IsGenNetConvergent`, `IsGenNetClusterPt`, `IsNetConvergent`, `IsNetClusterPt`: net
  convergence and cluster points in generalized topological and generalized quasi-uniform spaces,
  with point-ball characterizations `IsGenQuasiUniformity.isNetConvergent_iff` and
  `IsGenQuasiUniformity.isNetClusterPt_iff` and bridges to `Filter.Tendsto` and `MapClusterPt`.
- `IsCauchyNet`, `IsPseudoCauchyNet`, `IsGCauchySeq`: Cauchy nets, pseudo-Cauchy nets, and
  $G$-Cauchy sequences, with bridges to `IsMetricPseudoCauchy` and `IsMetricGCauchy`.
- `IsComplete`, `IsLebesgue`, `IsStronglyLebesgue`, `IsSequentiallyLebesgue`, `IsGComplete`,
  `IsWeakGComplete`: completeness and Lebesgue-type properties for generalized quasi-uniform
  spaces, with metric bridges `isSequentiallyLebesgue_uniformity_iff_isMetricLebesgue` and
  `isWeakGComplete_uniformity_iff_isMetricClusterWeakGComplete`.
- `IsGenCompact`, `IsCompact`, `IsCompact.exists_isNetClusterPt`, `IsCompact.isStronglyLebesgue`:
  open-cover compactness, existence of cluster points for directed nets, and strong Lebesgue
  property of compact generalized quasi-uniform spaces.
- `diagram1_implications`: the general implication diagram among compactness, strong Lebesgue,
  Lebesgue, sequential Lebesgue, $G$-completeness, and weak $G$-completeness.
- `isLebesgue_uniformity_int`, `isSequentiallyLebesgue_uniformity_int`,
  `not_isStronglyLebesgue_uniformity_int`: discrete integers separate (sequential) Lebesgue from
  strong Lebesgue.
- `IsSequentiallyLebesgue.isWeakGComplete_of_countable_base`,
  `diagram2_implications_of_countable_base`: countable-base implication from sequential Lebesgue to
  weak $G$-completeness and the completed implication diagram.

## Source correspondence

* `main.tex`, Section 3 (lines 144–270):
  - Definitions 3.1–3.2 (`\label{def558}`, lines 148–160): `IsGenNetConvergent`,
    `IsGenNetClusterPt`, `IsGenNetConvergent.isGenNetClusterPt`,
    `not_isGenNetClusterPt_of_isGenNetConvergent_undirected`.
  - Definition 3.3 & remark (lines 162–170): `IsNetConvergent`, `IsNetClusterPt`,
    `IsGenQuasiUniformity.isNetConvergent_iff`, `IsGenQuasiUniformity.isNetClusterPt_iff`,
    `isNetConvergent_uniformity_nat_iff_tendsto`,
    `isNetClusterPt_uniformity_nat_iff_mapClusterPt`, `IsNetConvergent.isNetClusterPt`,
    `IsNetClusterPt.of_strictMono`, `isNetClusterPt_of_subseq_eq`.
  - Definition 3.4 (lines 172–180): `IsCauchyNet`, `IsPseudoCauchyNet`, `IsGCauchySeq`,
    `IsGCauchySeq.isPseudoCauchyNet`, `isPseudoCauchyNet_uniformity_nat_iff`,
    `isGCauchySeq_uniformity_iff`.
  - Definition 3.5 (lines 182–196): `IsComplete`, `IsLebesgue`, `IsStronglyLebesgue`,
    `IsSequentiallyLebesgue`, `IsGComplete`, `IsWeakGComplete`,
    `isSequentiallyLebesgue_uniformity_iff_isMetricLebesgue`,
    `isWeakGComplete_uniformity_iff_isMetricClusterWeakGComplete`.
  - Definition 3.6 & Theorem 3.7 (lines 198–206): `IsGenCompact`, `IsCompact`,
    `IsCompact.exists_isNetClusterPt`, `IsCompact.isStronglyLebesgue`,
    `exists_isCompact_and_undirected_pseudoCauchy_no_clusterPt`.
  - Implication Diagram 1 (lines 208–213): `IsStronglyLebesgue.isLebesgue`,
    `IsStronglyLebesgue.isWeakGComplete`, `IsLebesgue.isSequentiallyLebesgue`,
    `IsGComplete.isWeakGComplete`, `diagram1_implications`.
  - Note 3.8 (lines 217–219): `isLebesgue_uniformity_int`,
    `isSequentiallyLebesgue_uniformity_int`, `not_isStronglyLebesgue_uniformity_int`.
  - Theorem 3.9 (`\label{th514countable}`, lines 223–262) & Implication Diagram 2 (lines 264–269):
    `IsSequentiallyLebesgue.isWeakGComplete_of_countable_base`,
    `IsLebesgue.isWeakGComplete_of_countable_base`, `diagram2_implications_of_countable_base`.
-/

@[expose] public section

namespace Papers.arxiv_2311_02325

/-! ### Net convergence and cluster points -/

section NetConvergence

variable {X Z : Type*}

/-- A net $(S_n)_{n \in D}$ in a generalized topological space $(X, \mu)$ *converges* to $c \in X$
if for every $\mu$-neighborhood $U$ of $c$, there exists $m \in D$ such that $S_n \in U$ for all
$n \ge m$. -/
def IsGenNetConvergent (μ : Set (Set X)) {D : Type*} [Preorder D] (S : D → X) (c : X) : Prop :=
  ∀ U : Set X, IsGenNhds μ c U → ∃ m : D, ∀ n : D, m ≤ n → S n ∈ U

/-- Definitional unfolding of `IsGenNetConvergent`. -/
lemma isGenNetConvergent_def (μ : Set (Set X)) {D : Type*} [Preorder D] (S : D → X) (c : X) :
    IsGenNetConvergent μ S c =
      (∀ U : Set X, IsGenNhds μ c U → ∃ m : D, ∀ n : D, m ≤ n → S n ∈ U) := rfl

/-- Characterization of `IsGenNetConvergent`. -/
@[grind =] lemma isGenNetConvergent_iff {μ : Set (Set X)} {D : Type*} [Preorder D] {S : D → X}
    {c : X} :
    IsGenNetConvergent μ S c ↔
      ∀ U : Set X, IsGenNhds μ c U → ∃ m : D, ∀ n : D, m ≤ n → S n ∈ U := Iff.rfl

/-- A point $c \in X$ is a *cluster point* of a net $(S_n)_{n \in D}$ in $(X, \mu)$ if for every
$\mu$-neighborhood $U$ of $c$ and every $n \in D$, there exists $m \ge n$ with $S_m \in U$. -/
def IsGenNetClusterPt (μ : Set (Set X)) {D : Type*} [Preorder D] (S : D → X) (c : X) : Prop :=
  ∀ U : Set X, IsGenNhds μ c U → ∀ n : D, ∃ m : D, n ≤ m ∧ S m ∈ U

/-- Definitional unfolding of `IsGenNetClusterPt`. -/
lemma isGenNetClusterPt_def (μ : Set (Set X)) {D : Type*} [Preorder D] (S : D → X) (c : X) :
    IsGenNetClusterPt μ S c =
      (∀ U : Set X, IsGenNhds μ c U → ∀ n : D, ∃ m : D, n ≤ m ∧ S m ∈ U) := rfl

/-- Characterization of `IsGenNetClusterPt`. -/
@[grind =] lemma isGenNetClusterPt_iff {μ : Set (Set X)} {D : Type*} [Preorder D] {S : D → X}
    {c : X} :
    IsGenNetClusterPt μ S c ↔
      ∀ U : Set X, IsGenNhds μ c U → ∀ n : D, ∃ m : D, n ≤ m ∧ S m ∈ U := Iff.rfl

/-- Over an upward-directed preorder $D$, every limit $c$ of a net $(S_n)_{n \in D}$ is a cluster
point of $(S_n)_{n \in D}$. -/
theorem IsGenNetConvergent.isGenNetClusterPt {μ : Set (Set X)} {D : Type*} [Preorder D]
    [IsDirectedOrder D] {S : D → X} {c : X} (hconv : IsGenNetConvergent μ S c) :
    IsGenNetClusterPt μ S c := by
  intro U hU n
  rcases hconv U hU with ⟨m₀, hm₀⟩
  rcases exists_ge_ge n m₀ with ⟨m, hnm, hm₀m⟩
  exact ⟨m, hnm, hm₀ m hm₀m⟩

/-- Without upward directedness of the index preorder $D$, a convergent net in a supratopological
space need not have its limit as a cluster point. -/
theorem not_isGenNetClusterPt_of_isGenNetConvergent_undirected :
    ∃ (X : Type) (μ : Set (Set X)) (D : Type) (_ : Preorder D) (S : D → X) (c : X),
      IsSupratopology μ ∧ IsGenNetConvergent μ S c ∧ ¬ IsGenNetClusterPt μ S c := by
  let μ : Set (Set (Fin 2)) := {∅, {0}, Set.univ}
  let instPre : Preorder (Fin 2) :=
    { le := (· = ·),
      lt := fun _ _ ↦ False,
      le_refl := fun _ ↦ rfl,
      le_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂,
      lt_iff_le_not_ge := fun a b ↦ by
        simp only [false_iff, not_and]
        intro h1 h2
        exact h2 h1.symm }
  refine ⟨Fin 2, μ, Fin 2, instPre, id, 0, ?_, ?_, ?_⟩
  · refine ⟨⟨Or.inl rfl, fun S hS ↦ ?_⟩, Or.inr (Or.inr rfl)⟩
    by_cases huniv : Set.univ ∈ S
    · have heq : ⋃₀ S = Set.univ :=
        Set.Subset.antisymm (Set.subset_univ _) (Set.subset_sUnion_of_mem huniv)
      rw [heq]; exact Or.inr (Or.inr rfl)
    · by_cases hzero : ({0} : Set (Fin 2)) ∈ S
      · have heq : ⋃₀ S = {0} := by
          refine Set.Subset.antisymm ?_ (Set.subset_sUnion_of_mem hzero)
          intro x ⟨U, hUS, hxU⟩
          rcases hS hUS with rfl | rfl | rfl
          · exact False.elim hxU
          · exact hxU
          · exact False.elim (huniv hUS)
        rw [heq]; exact Or.inr (Or.inl rfl)
      · have heq : ⋃₀ S = ∅ := by
          refine Set.Subset.antisymm ?_ (Set.empty_subset _)
          intro x ⟨U, hUS, hxU⟩
          rcases hS hUS with rfl | rfl | rfl
          · exact False.elim hxU
          · exact False.elim (hzero hUS)
          · exact False.elim (huniv hUS)
        rw [heq]; exact Or.inl rfl
  · intro U hU
    refine ⟨0, fun n hn ↦ ?_⟩
    have h0n : (0 : Fin 2) = n := hn
    simpa [← h0n] using hU.mem
  · intro hcl
    have hnhds : IsGenNhds μ 0 ({0} : Set (Fin 2)) :=
      ⟨{0}, Or.inr (Or.inl rfl), Set.mem_singleton 0, Set.Subset.rfl⟩
    rcases hcl {0} hnhds 1 with ⟨m, h1m, hm0⟩
    have h1m_eq : (1 : Fin 2) = m := h1m
    have hm0_eq : m = 0 := hm0
    exact absurd (h1m_eq.trans hm0_eq) (by decide)

/-- A net $(S_n)_{n \in D}$ in a generalized quasi-uniform space $(Z, \mathcal{U})$ *converges* to
$c \in Z$ if it converges to $c$ in the induced supratopology $\mu(\mathcal{U})$. -/
def IsNetConvergent (𝒰 : Set (Set (Z × Z))) {D : Type*} [Preorder D] (S : D → Z) (c : Z) :
    Prop :=
  IsGenNetConvergent (inducedSupratopology 𝒰) S c

/-- Definitional unfolding of `IsNetConvergent`. -/
lemma isNetConvergent_def (𝒰 : Set (Set (Z × Z))) {D : Type*} [Preorder D] (S : D → Z) (c : Z) :
    IsNetConvergent 𝒰 S c = IsGenNetConvergent (inducedSupratopology 𝒰) S c := rfl

/-- Characterization of `IsNetConvergent`. -/
@[grind =] lemma isNetConvergent_iff {𝒰 : Set (Set (Z × Z))} {D : Type*} [Preorder D] {S : D → Z}
    {c : Z} :
    IsNetConvergent 𝒰 S c ↔ IsGenNetConvergent (inducedSupratopology 𝒰) S c := Iff.rfl

/-- A point $c \in Z$ is a *cluster point* of a net $(S_n)_{n \in D}$ in $(Z, \mathcal{U})$ if $c$
is a cluster point of $(S_n)_{n \in D}$ in the induced supratopology $\mu(\mathcal{U})$. -/
def IsNetClusterPt (𝒰 : Set (Set (Z × Z))) {D : Type*} [Preorder D] (S : D → Z) (c : Z) :
    Prop :=
  IsGenNetClusterPt (inducedSupratopology 𝒰) S c

/-- Definitional unfolding of `IsNetClusterPt`. -/
lemma isNetClusterPt_def (𝒰 : Set (Set (Z × Z))) {D : Type*} [Preorder D] (S : D → Z) (c : Z) :
    IsNetClusterPt 𝒰 S c = IsGenNetClusterPt (inducedSupratopology 𝒰) S c := rfl

/-- Characterization of `IsNetClusterPt`. -/
@[grind =] lemma isNetClusterPt_iff {𝒰 : Set (Set (Z × Z))} {D : Type*} [Preorder D] {S : D → Z}
    {c : Z} :
    IsNetClusterPt 𝒰 S c ↔ IsGenNetClusterPt (inducedSupratopology 𝒰) S c := Iff.rfl

/-- Over an upward-directed preorder $D$, every limit of a net in $(Z, \mathcal{U})$ is a cluster
point of that net. -/
theorem IsNetConvergent.isNetClusterPt {𝒰 : Set (Set (Z × Z))} {D : Type*} [Preorder D]
    [IsDirectedOrder D] {S : D → Z} {c : Z} (hconv : IsNetConvergent 𝒰 S c) :
    IsNetClusterPt 𝒰 S c :=
  hconv.isGenNetClusterPt

/-- Entourage point-ball characterization of net convergence in a generalized quasi-uniform space
$(Z, \mathcal{U})$. -/
theorem IsGenQuasiUniformity.isNetConvergent_iff {𝒰 : Set (Set (Z × Z))}
    (h𝒰 : IsGenQuasiUniformity 𝒰) {D : Type*} [Preorder D] {S : D → Z} {c : Z} :
    IsNetConvergent 𝒰 S c ↔ ∀ U ∈ 𝒰, ∃ m : D, ∀ n : D, m ≤ n → (c, S n) ∈ U := by
  rw [Papers.arxiv_2311_02325.isNetConvergent_iff, isGenNetConvergent_iff]
  constructor
  · intro h U hU
    rcases h (entouragePointBall U c)
      (h𝒰.isGenNhds_inducedSupratopology_entouragePointBall c hU) with ⟨m, hm⟩
    exact ⟨m, fun n hmn ↦ mem_entouragePointBall.mp (hm n hmn)⟩
  · intro h N hN
    rcases (h𝒰.isGenNhds_inducedSupratopology_iff).mp hN with ⟨U, hU, hUN⟩
    rcases h U hU with ⟨m, hm⟩
    exact ⟨m, fun n hmn ↦ hUN (mem_entouragePointBall.mpr (hm n hmn))⟩

/-- Entourage point-ball characterization of net cluster points in a generalized quasi-uniform
space $(Z, \mathcal{U})$. -/
theorem IsGenQuasiUniformity.isNetClusterPt_iff {𝒰 : Set (Set (Z × Z))}
    (h𝒰 : IsGenQuasiUniformity 𝒰) {D : Type*} [Preorder D] {S : D → Z} {c : Z} :
    IsNetClusterPt 𝒰 S c ↔ ∀ U ∈ 𝒰, ∀ n : D, ∃ m : D, n ≤ m ∧ (c, S m) ∈ U := by
  rw [Papers.arxiv_2311_02325.isNetClusterPt_iff, isGenNetClusterPt_iff]
  constructor
  · intro h U hU n
    rcases h (entouragePointBall U c)
      (h𝒰.isGenNhds_inducedSupratopology_entouragePointBall c hU) n with ⟨m, hnm, hm⟩
    exact ⟨m, hnm, mem_entouragePointBall.mp hm⟩
  · intro h N hN n
    rcases (h𝒰.isGenNhds_inducedSupratopology_iff).mp hN with ⟨U, hU, hUN⟩
    rcases h U hU n with ⟨m, hnm, hm⟩
    exact ⟨m, hnm, hUN (mem_entouragePointBall.mpr hm)⟩

/-- On a uniform space $X$, `IsNetConvergent (uniformity X).sets` for sequences $x : \mathbb{N} \to
X$ coincides with `Filter.Tendsto x Filter.atTop (nhds c)`. -/
theorem isNetConvergent_uniformity_nat_iff_tendsto [UniformSpace X] {x : ℕ → X} {c : X} :
    IsNetConvergent (uniformity X).sets x c ↔ Filter.Tendsto x Filter.atTop (nhds c) := by
  rw [isNetConvergent_iff, isGenNetConvergent_iff, tendsto_nhds]
  constructor
  · intro h U hUo hcU
    rcases h U (isGenNhds_inducedSupratopology_uniformity_iff.mpr (hUo.mem_nhds hcU)) with ⟨m, hm⟩
    exact Filter.eventually_atTop.mpr ⟨m, hm⟩
  · intro h U hU
    rcases mem_nhds_iff.mp (isGenNhds_inducedSupratopology_uniformity_iff.mp hU) with
      ⟨V, hVU, hVo, hcV⟩
    rcases Filter.eventually_atTop.mp (h V hVo hcV) with ⟨m, hm⟩
    exact ⟨m, fun n hmn ↦ hVU (hm n hmn)⟩

/-- On a uniform space $X$, `IsNetClusterPt (uniformity X).sets` for sequences $x : \mathbb{N} \to
X$ coincides with `MapClusterPt c Filter.atTop x`. -/
theorem isNetClusterPt_uniformity_nat_iff_mapClusterPt [UniformSpace X] {x : ℕ → X} {c : X} :
    IsNetClusterPt (uniformity X).sets x c ↔ MapClusterPt c Filter.atTop x := by
  rw [isNetClusterPt_iff, isGenNetClusterPt_iff, mapClusterPt_iff_frequently]
  constructor
  · intro h U hU
    exact Filter.frequently_atTop.mpr
      (h U (isGenNhds_inducedSupratopology_uniformity_iff.mpr hU))
  · intro h U hU n
    exact Filter.frequently_atTop.mp
      (h U (isGenNhds_inducedSupratopology_uniformity_iff.mp hU)) n

/-- Any cluster point of a subsequence $(x_{\varphi(n)})$ is a cluster point of $(x_n)$. -/
theorem IsNetClusterPt.of_strictMono {𝒰 : Set (Set (Z × Z))} {x : ℕ → Z} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {c : Z} (hc : IsNetClusterPt 𝒰 (x ∘ φ) c) :
    IsNetClusterPt 𝒰 x c := by
  intro U hU n
  rcases hc U hU n with ⟨k, hnk, hxk⟩
  exact ⟨φ k, le_trans hnk (hφ.id_le k), hxk⟩

/-- If a sequence $(x_n)$ has a constant subsequence with value $c$, then $c$ is a cluster point of
$(x_n)$. -/
theorem isNetClusterPt_of_subseq_eq {𝒰 : Set (Set (Z × Z))} {x : ℕ → Z} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {c : Z} (hconst : ∀ n : ℕ, x (φ n) = c) :
    IsNetClusterPt 𝒰 x c := by
  intro U hU n
  exact ⟨φ n, hφ.id_le n, hconst n ▸ hU.mem⟩

end NetConvergence

/-! ### Cauchy nets, pseudo-Cauchy nets, and $G$-Cauchy sequences -/

section CauchyAndPseudoCauchy

variable {X Z : Type*}

/-- A net $(S_n)_{n \in D}$ in $(Z, \mathcal{U})$ is *Cauchy* if for every $U \in \mathcal{U}$,
there exists $m \in D$ such that $(S_p, S_q) \in U$ for all $p, q \ge m$. -/
def IsCauchyNet (𝒰 : Set (Set (Z × Z))) {D : Type*} [Preorder D] (S : D → Z) : Prop :=
  ∀ U ∈ 𝒰, ∃ m : D, ∀ p : D, m ≤ p → ∀ q : D, m ≤ q → (S p, S q) ∈ U

/-- Definitional unfolding of `IsCauchyNet`. -/
lemma isCauchyNet_def (𝒰 : Set (Set (Z × Z))) {D : Type*} [Preorder D] (S : D → Z) :
    IsCauchyNet 𝒰 S =
      (∀ U ∈ 𝒰, ∃ m : D, ∀ p : D, m ≤ p → ∀ q : D, m ≤ q → (S p, S q) ∈ U) := rfl

/-- Characterization of `IsCauchyNet`. -/
@[grind =] lemma isCauchyNet_iff {𝒰 : Set (Set (Z × Z))} {D : Type*} [Preorder D] {S : D → Z} :
    IsCauchyNet 𝒰 S ↔
      ∀ U ∈ 𝒰, ∃ m : D, ∀ p : D, m ≤ p → ∀ q : D, m ≤ q → (S p, S q) ∈ U := Iff.rfl

/-- A net $(S_n)_{n \in D}$ in $(Z, \mathcal{U})$ is *pseudo-Cauchy* if for every $U \in
\mathcal{U}$ and $p \in D$, there exist distinct $m, n \ge p$ with $(S_m, S_n) \in U$. -/
def IsPseudoCauchyNet (𝒰 : Set (Set (Z × Z))) {D : Type*} [Preorder D] (S : D → Z) : Prop :=
  ∀ U ∈ 𝒰, ∀ p : D, ∃ m : D, p ≤ m ∧ ∃ n : D, p ≤ n ∧ m ≠ n ∧ (S m, S n) ∈ U

/-- Definitional unfolding of `IsPseudoCauchyNet`. -/
lemma isPseudoCauchyNet_def (𝒰 : Set (Set (Z × Z))) {D : Type*} [Preorder D] (S : D → Z) :
    IsPseudoCauchyNet 𝒰 S =
      (∀ U ∈ 𝒰, ∀ p : D, ∃ m : D, p ≤ m ∧ ∃ n : D, p ≤ n ∧ m ≠ n ∧ (S m, S n) ∈ U) := rfl

/-- Characterization of `IsPseudoCauchyNet`. -/
@[grind =] lemma isPseudoCauchyNet_iff {𝒰 : Set (Set (Z × Z))} {D : Type*} [Preorder D]
    {S : D → Z} :
    IsPseudoCauchyNet 𝒰 S ↔
      ∀ U ∈ 𝒰, ∀ p : D, ∃ m : D, p ≤ m ∧ ∃ n : D, p ≤ n ∧ m ≠ n ∧ (S m, S n) ∈ U := Iff.rfl

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ in $(Z, \mathcal{U})$ is *$G$-Cauchy* if for every $U \in
\mathcal{U}$, there exists $k \in \mathbb{N}$ such that $(x_n, x_{n+1}) \in U$ for all $n \ge k$.
-/
def IsGCauchySeq (𝒰 : Set (Set (Z × Z))) (x : ℕ → Z) : Prop :=
  ∀ U ∈ 𝒰, ∃ k : ℕ, ∀ n ≥ k, (x n, x (n + 1)) ∈ U

/-- Definitional unfolding of `IsGCauchySeq`. -/
lemma isGCauchySeq_def (𝒰 : Set (Set (Z × Z))) (x : ℕ → Z) :
    IsGCauchySeq 𝒰 x = (∀ U ∈ 𝒰, ∃ k : ℕ, ∀ n ≥ k, (x n, x (n + 1)) ∈ U) := rfl

/-- Characterization of `IsGCauchySeq`. -/
@[grind =] lemma isGCauchySeq_iff {𝒰 : Set (Set (Z × Z))} {x : ℕ → Z} :
    IsGCauchySeq 𝒰 x ↔ ∀ U ∈ 𝒰, ∃ k : ℕ, ∀ n ≥ k, (x n, x (n + 1)) ∈ U := Iff.rfl

/-- Every $G$-Cauchy sequence in $(Z, \mathcal{U})$ is a pseudo-Cauchy net on $\mathbb{N}$. -/
theorem IsGCauchySeq.isPseudoCauchyNet {𝒰 : Set (Set (Z × Z))} {x : ℕ → Z}
    (hx : IsGCauchySeq 𝒰 x) : IsPseudoCauchyNet 𝒰 x := by
  intro U hU p
  rcases hx U hU with ⟨k, hk⟩
  let m := max p k
  exact ⟨m, le_max_left p k, m + 1, le_trans (le_max_left p k) (Nat.le_succ m),
    Nat.ne_of_lt (Nat.lt_succ_self m), hk m (le_max_right p k)⟩

/-- On a metric space $X$, `IsPseudoCauchyNet (uniformity X).sets` for sequences coincides with
`IsMetricPseudoCauchy`. -/
theorem isPseudoCauchyNet_uniformity_nat_iff [MetricSpace X] {x : ℕ → X} :
    IsPseudoCauchyNet (uniformity X).sets x ↔ IsMetricPseudoCauchy x :=
  isMetricPseudoCauchy_iff_uniformity_ge.symm

/-- On a metric space $X$, `IsGCauchySeq (uniformity X).sets` coincides with `IsMetricGCauchy`. -/
theorem isGCauchySeq_uniformity_iff [MetricSpace X] {x : ℕ → X} :
    IsGCauchySeq (uniformity X).sets x ↔ IsMetricGCauchy x :=
  isMetricGCauchy_iff_uniformity.symm

end CauchyAndPseudoCauchy

/-! ### Completeness, Lebesgue properties, and (weak) $G$-completeness -/

section CompletenessAndLebesgueDefs

/-- A generalized quasi-uniform space $(Z, \mathcal{U})$ is *complete* (at net universe `u`) if
every directed Cauchy net in $Z$ converges to some point of $Z$. -/
def IsComplete.{u, v} {Z : Type v} (𝒰 : Set (Set (Z × Z))) : Prop :=
  ∀ (D : Type u) [Preorder D] [Nonempty D] [IsDirectedOrder D] (S : D → Z),
    IsCauchyNet 𝒰 S → ∃ c : Z, IsNetConvergent 𝒰 S c

/-- Definitional unfolding of `IsComplete`. -/
lemma isComplete_def.{u, v} {Z : Type v} (𝒰 : Set (Set (Z × Z))) :
    IsComplete.{u, v} 𝒰 =
      (∀ (D : Type u) [Preorder D] [Nonempty D] [IsDirectedOrder D] (S : D → Z),
        IsCauchyNet 𝒰 S → ∃ c : Z, IsNetConvergent 𝒰 S c) := rfl

/-- Characterization of `IsComplete`. -/
@[grind =] lemma isComplete_iff.{u, v} {Z : Type v} {𝒰 : Set (Set (Z × Z))} :
    IsComplete.{u, v} 𝒰 ↔
      ∀ (D : Type u) [Preorder D] [Nonempty D] [IsDirectedOrder D] (S : D → Z),
        IsCauchyNet 𝒰 S → ∃ c : Z, IsNetConvergent 𝒰 S c := Iff.rfl

/-- A generalized quasi-uniform space $(Z, \mathcal{U})$ is *Lebesgue* (at net universe `u`) if
every directed pseudo-Cauchy net in $Z$ with pairwise distinct terms has a cluster point in $Z$. -/
def IsLebesgue.{u, v} {Z : Type v} (𝒰 : Set (Set (Z × Z))) : Prop :=
  ∀ (D : Type u) [Preorder D] [Nonempty D] [IsDirectedOrder D] (S : D → Z),
    Function.Injective S → IsPseudoCauchyNet 𝒰 S → ∃ c : Z, IsNetClusterPt 𝒰 S c

/-- Definitional unfolding of `IsLebesgue`. -/
lemma isLebesgue_def.{u, v} {Z : Type v} (𝒰 : Set (Set (Z × Z))) :
    IsLebesgue.{u, v} 𝒰 =
      (∀ (D : Type u) [Preorder D] [Nonempty D] [IsDirectedOrder D] (S : D → Z),
        Function.Injective S → IsPseudoCauchyNet 𝒰 S → ∃ c : Z, IsNetClusterPt 𝒰 S c) := rfl

/-- Characterization of `IsLebesgue`. -/
@[grind =] lemma isLebesgue_iff.{u, v} {Z : Type v} {𝒰 : Set (Set (Z × Z))} :
    IsLebesgue.{u, v} 𝒰 ↔
      ∀ (D : Type u) [Preorder D] [Nonempty D] [IsDirectedOrder D] (S : D → Z),
        Function.Injective S → IsPseudoCauchyNet 𝒰 S → ∃ c : Z, IsNetClusterPt 𝒰 S c := Iff.rfl

/-- A generalized quasi-uniform space $(Z, \mathcal{U})$ is *strongly Lebesgue* (at net universe
`u`) if every directed pseudo-Cauchy net in $Z$ has a cluster point in $Z$. -/
def IsStronglyLebesgue.{u, v} {Z : Type v} (𝒰 : Set (Set (Z × Z))) : Prop :=
  ∀ (D : Type u) [Preorder D] [Nonempty D] [IsDirectedOrder D] (S : D → Z),
    IsPseudoCauchyNet 𝒰 S → ∃ c : Z, IsNetClusterPt 𝒰 S c

/-- Definitional unfolding of `IsStronglyLebesgue`. -/
lemma isStronglyLebesgue_def.{u, v} {Z : Type v} (𝒰 : Set (Set (Z × Z))) :
    IsStronglyLebesgue.{u, v} 𝒰 =
      (∀ (D : Type u) [Preorder D] [Nonempty D] [IsDirectedOrder D] (S : D → Z),
        IsPseudoCauchyNet 𝒰 S → ∃ c : Z, IsNetClusterPt 𝒰 S c) := rfl

/-- Characterization of `IsStronglyLebesgue`. -/
@[grind =] lemma isStronglyLebesgue_iff.{u, v} {Z : Type v} {𝒰 : Set (Set (Z × Z))} :
    IsStronglyLebesgue.{u, v} 𝒰 ↔
      ∀ (D : Type u) [Preorder D] [Nonempty D] [IsDirectedOrder D] (S : D → Z),
        IsPseudoCauchyNet 𝒰 S → ∃ c : Z, IsNetClusterPt 𝒰 S c := Iff.rfl

variable {Z : Type*}

/-- A generalized quasi-uniform space $(Z, \mathcal{U})$ is *sequentially Lebesgue* if every
pseudo-Cauchy sequence in $Z$ with pairwise distinct terms has a cluster point in $Z$. -/
def IsSequentiallyLebesgue (𝒰 : Set (Set (Z × Z))) : Prop :=
  ∀ x : ℕ → Z, Function.Injective x → IsPseudoCauchyNet 𝒰 x → ∃ c : Z, IsNetClusterPt 𝒰 x c

/-- Definitional unfolding of `IsSequentiallyLebesgue`. -/
lemma isSequentiallyLebesgue_def (𝒰 : Set (Set (Z × Z))) :
    IsSequentiallyLebesgue 𝒰 =
      (∀ x : ℕ → Z, Function.Injective x → IsPseudoCauchyNet 𝒰 x →
        ∃ c : Z, IsNetClusterPt 𝒰 x c) := rfl

/-- Characterization of `IsSequentiallyLebesgue`. -/
@[grind =] lemma isSequentiallyLebesgue_iff {𝒰 : Set (Set (Z × Z))} :
    IsSequentiallyLebesgue 𝒰 ↔
      ∀ x : ℕ → Z, Function.Injective x → IsPseudoCauchyNet 𝒰 x →
        ∃ c : Z, IsNetClusterPt 𝒰 x c := Iff.rfl

/-- A generalized quasi-uniform space $(Z, \mathcal{U})$ is *$G$-complete* if every $G$-Cauchy
sequence in $Z$ converges to some point of $Z$. -/
def IsGComplete (𝒰 : Set (Set (Z × Z))) : Prop :=
  ∀ x : ℕ → Z, IsGCauchySeq 𝒰 x → ∃ c : Z, IsNetConvergent 𝒰 x c

/-- Definitional unfolding of `IsGComplete`. -/
lemma isGComplete_def (𝒰 : Set (Set (Z × Z))) :
    IsGComplete 𝒰 = (∀ x : ℕ → Z, IsGCauchySeq 𝒰 x → ∃ c : Z, IsNetConvergent 𝒰 x c) := rfl

/-- Characterization of `IsGComplete`. -/
@[grind =] lemma isGComplete_iff {𝒰 : Set (Set (Z × Z))} :
    IsGComplete 𝒰 ↔ ∀ x : ℕ → Z, IsGCauchySeq 𝒰 x → ∃ c : Z, IsNetConvergent 𝒰 x c := Iff.rfl

/-- A generalized quasi-uniform space $(Z, \mathcal{U})$ is *weak $G$-complete* if every $G$-Cauchy
sequence in $Z$ has a cluster point in $Z$. -/
def IsWeakGComplete (𝒰 : Set (Set (Z × Z))) : Prop :=
  ∀ x : ℕ → Z, IsGCauchySeq 𝒰 x → ∃ c : Z, IsNetClusterPt 𝒰 x c

/-- Definitional unfolding of `IsWeakGComplete`. -/
lemma isWeakGComplete_def (𝒰 : Set (Set (Z × Z))) :
    IsWeakGComplete 𝒰 = (∀ x : ℕ → Z, IsGCauchySeq 𝒰 x → ∃ c : Z, IsNetClusterPt 𝒰 x c) := rfl

/-- Characterization of `IsWeakGComplete`. -/
@[grind =] lemma isWeakGComplete_iff {𝒰 : Set (Set (Z × Z))} :
    IsWeakGComplete 𝒰 ↔ ∀ x : ℕ → Z, IsGCauchySeq 𝒰 x → ∃ c : Z, IsNetClusterPt 𝒰 x c := Iff.rfl

/-- On a metric space $X$, `IsSequentiallyLebesgue (uniformity X).sets` coincides with the
classical Atsuji/Lebesgue property `IsMetricLebesgue X`. -/
theorem isSequentiallyLebesgue_uniformity_iff_isMetricLebesgue (X : Type*) [MetricSpace X] :
    IsSequentiallyLebesgue (uniformity X).sets ↔ IsMetricLebesgue X := by
  rw [isSequentiallyLebesgue_iff,
    isMetricLebesgue_iff_forall_pseudoCauchy_injective_exists_clusterPt]
  simp only [isPseudoCauchyNet_uniformity_nat_iff, isNetClusterPt_uniformity_nat_iff_mapClusterPt]

/-- On a metric space $X$, `IsWeakGComplete (uniformity X).sets` coincides with the cluster-point
formulation `IsMetricClusterWeakGComplete X`. -/
theorem isWeakGComplete_uniformity_iff_isMetricClusterWeakGComplete (X : Type*) [MetricSpace X] :
    IsWeakGComplete (uniformity X).sets ↔ IsMetricClusterWeakGComplete X := by
  rw [isWeakGComplete_iff, isMetricClusterWeakGComplete_iff]
  simp only [isGCauchySeq_uniformity_iff, isNetClusterPt_uniformity_nat_iff_mapClusterPt]

end CompletenessAndLebesgueDefs

/-! ### Open-cover compactness and Theorem 3.7 -/

section Compactness

variable {Z : Type*}

/-- A generalized topological space $(Z, \mu)$ is *compact* if every cover of $Z$ by members of
$\mu$ admits a finite subcover. -/
def IsGenCompact (μ : Set (Set Z)) : Prop :=
  ∀ 𝒞 : Set (Set Z), 𝒞 ⊆ μ → Set.univ ⊆ ⋃₀ 𝒞 →
    ∃ ℱ : Finset (Set Z), (↑ℱ : Set (Set Z)) ⊆ 𝒞 ∧ Set.univ ⊆ ⋃₀ (↑ℱ : Set (Set Z))

/-- Definitional unfolding of `IsGenCompact`. -/
lemma isGenCompact_def (μ : Set (Set Z)) :
    IsGenCompact μ =
      (∀ 𝒞 : Set (Set Z), 𝒞 ⊆ μ → Set.univ ⊆ ⋃₀ 𝒞 →
        ∃ ℱ : Finset (Set Z), (↑ℱ : Set (Set Z)) ⊆ 𝒞 ∧ Set.univ ⊆ ⋃₀ (↑ℱ : Set (Set Z))) := rfl

/-- Characterization of `IsGenCompact`. -/
@[grind =] lemma isGenCompact_iff {μ : Set (Set Z)} :
    IsGenCompact μ ↔
      ∀ 𝒞 : Set (Set Z), 𝒞 ⊆ μ → Set.univ ⊆ ⋃₀ 𝒞 →
        ∃ ℱ : Finset (Set Z), (↑ℱ : Set (Set Z)) ⊆ 𝒞 ∧ Set.univ ⊆ ⋃₀ (↑ℱ : Set (Set Z)) :=
  Iff.rfl

/-- A generalized quasi-uniform space $(Z, \mathcal{U})$ is *compact* if $(Z, \mu(\mathcal{U}))$
is compact. -/
def IsCompact (𝒰 : Set (Set (Z × Z))) : Prop :=
  IsGenCompact (inducedSupratopology 𝒰)

/-- Definitional unfolding of `IsCompact`. -/
lemma isCompact_def (𝒰 : Set (Set (Z × Z))) :
    IsCompact 𝒰 = IsGenCompact (inducedSupratopology 𝒰) := rfl

/-- Characterization of `IsCompact`. -/
@[grind =] lemma isCompact_iff {𝒰 : Set (Set (Z × Z))} :
    IsCompact 𝒰 ↔ IsGenCompact (inducedSupratopology 𝒰) := Iff.rfl

/-- Every directed net in a compact generalized quasi-uniform space $(Z, \mathcal{U})$ has a
cluster point in $Z$. -/
theorem IsCompact.exists_isNetClusterPt {𝒰 : Set (Set (Z × Z))} (hcomp : IsCompact 𝒰)
    {D : Type*} [Preorder D] [Nonempty D] [IsDirectedOrder D] (S : D → Z) :
    ∃ c : Z, IsNetClusterPt 𝒰 S c := by
  by_contra hno
  push Not at hno
  have hex : ∀ c : Z, ∃ G ∈ inducedSupratopology 𝒰, ∃ n : D,
      c ∈ G ∧ ∀ m : D, n ≤ m → S m ∉ G := by
    intro c
    have hc := hno c
    rw [isNetClusterPt_iff, isGenNetClusterPt_iff] at hc
    push Not at hc
    rcases hc with ⟨W, ⟨G, hG, hcG, hGW⟩, n, hn⟩
    exact ⟨G, hG, n, hcG, fun m hnm hmG ↦ hn m hnm (hGW hmG)⟩
  let G : Z → Set Z := fun c ↦ Classical.choose (hex c)
  have hG_open : ∀ c : Z, G c ∈ inducedSupratopology 𝒰 :=
    fun c ↦ (Classical.choose_spec (hex c)).1
  let n : Z → D := fun c ↦ Classical.choose (Classical.choose_spec (hex c)).2
  have hcG : ∀ c : Z, c ∈ G c :=
    fun c ↦ (Classical.choose_spec (Classical.choose_spec (hex c)).2).1
  have hnG : ∀ c : Z, ∀ m : D, n c ≤ m → S m ∉ G c :=
    fun c ↦ (Classical.choose_spec (Classical.choose_spec (hex c)).2).2
  have hcov : Set.univ ⊆ ⋃₀ Set.range G :=
    fun c _ ↦ Set.mem_sUnion.mpr ⟨G c, ⟨c, rfl⟩, hcG c⟩
  rcases hcomp (Set.range G) (by rintro _ ⟨c, rfl⟩; exact hG_open c) hcov with
    ⟨ℱ, hℱ_sub, hℱ_cov⟩
  let idx : ℱ → Z := fun U ↦ Classical.choose (hℱ_sub (Finset.mem_coe.mpr U.2))
  have hidx_eq : ∀ U : ℱ, G (idx U) = U.1 :=
    fun U ↦ Classical.choose_spec (hℱ_sub (Finset.mem_coe.mpr U.2))
  have hex_ub : ∃ N : D, ∀ U : ℱ, n (idx U) ≤ N := by
    suffices h : ∀ s : Finset ℱ, ∃ N : D, ∀ U ∈ s, n (idx U) ≤ N from
      let ⟨N, hN⟩ := h ℱ.attach
      ⟨N, fun U ↦ hN U (Finset.mem_attach ℱ U)⟩
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨d₀⟩ := ‹Nonempty D›
      exact ⟨d₀, by simp⟩
    | insert U₀ s _ ih =>
      rcases ih with ⟨N₁, hN₁⟩
      rcases exists_ge_ge (n (idx U₀)) N₁ with ⟨N, hU₀N, hN₁N⟩
      refine ⟨N, fun U hU ↦ ?_⟩
      rcases Finset.mem_insert.mp hU with rfl | hUs
      · exact hU₀N
      · exact le_trans (hN₁ U hUs) hN₁N
  rcases hex_ub with ⟨N, hN⟩
  rcases Set.mem_sUnion.mp (hℱ_cov (Set.mem_univ (S N))) with ⟨U, hUℱ, hSNU⟩
  exact hnG (idx ⟨U, hUℱ⟩) N (hN ⟨U, hUℱ⟩) (by simpa [hidx_eq ⟨U, hUℱ⟩] using hSNU)

/-- **Theorem 3.7**: Every compact generalized quasi-uniform space is strongly Lebesgue. -/
theorem IsCompact.isStronglyLebesgue.{u, v} {Z : Type v} {𝒰 : Set (Set (Z × Z))}
    (hcomp : IsCompact 𝒰) : IsStronglyLebesgue.{u, v} 𝒰 :=
  fun _ _ _ _ S _ ↦ hcomp.exists_isNetClusterPt S

/-- Without upward directedness of the net domain $D$, an undirected pseudo-Cauchy net in a
compact generalized quasi-uniform space need not have a cluster point. -/
theorem exists_isCompact_and_undirected_pseudoCauchy_no_clusterPt :
    ∃ (Z : Type) (𝒰 : Set (Set (Z × Z))) (D : Type) (_ : Preorder D) (_ : Nonempty D)
      (S : D → Z),
      IsGenQuasiUniformity 𝒰 ∧ IsCompact 𝒰 ∧ IsPseudoCauchyNet 𝒰 S ∧
        ∀ c : Z, ¬ IsNetClusterPt 𝒰 S c := by
  let instPre : Preorder (Bool × ℕ) :=
    { le := fun a b ↦ a.1 = b.1 ∧ a.2 ≤ b.2,
      lt := fun a b ↦ a.1 = b.1 ∧ a.2 < b.2,
      le_refl := fun _ ↦ ⟨rfl, le_rfl⟩,
      le_trans := fun _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩,
      lt_iff_le_not_ge := fun a b ↦ by
        cases a.1 <;> cases b.1 <;> simp <;> omega }
  refine ⟨Bool, (uniformity Bool).sets, Bool × ℕ, instPre, ⟨(false, 0)⟩, Prod.fst,
    isGenQuasiUniformity_uniformity Bool, ?_, ?_, ?_⟩
  · intro 𝒞 _ h𝒞_cov
    rcases Set.mem_sUnion.mp (h𝒞_cov (Set.mem_univ false)) with ⟨U₀, hU₀, hfalse⟩
    rcases Set.mem_sUnion.mp (h𝒞_cov (Set.mem_univ true)) with ⟨U₁, hU₁, htrue⟩
    classical
    refine ⟨{U₀, U₁}, ?_, ?_⟩
    · intro U hU
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hU) with rfl | hU'
      · exact hU₀
      · rcases Finset.mem_singleton.mp hU' with rfl; exact hU₁
    · intro b _
      cases b
      · exact Set.mem_sUnion.mpr ⟨U₀, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hfalse⟩
      · exact Set.mem_sUnion.mpr ⟨U₁, Finset.mem_coe.mpr
          (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))), htrue⟩
  · intro U hU p
    refine ⟨(p.1, p.2), ⟨rfl, le_rfl⟩, (p.1, p.2 + 1), ⟨rfl, Nat.le_succ p.2⟩, ?_, ?_⟩
    · intro h
      have hsucc : p.2 = p.2 + 1 := congrArg Prod.snd h
      omega
    · exact (isGenQuasiUniformity_uniformity Bool).refl_of_mem hU p.1
  · intro c hcl
    have hnhds : IsGenNhds (inducedSupratopology (uniformity Bool).sets) c ({c} : Set Bool) :=
      isGenNhds_inducedSupratopology_uniformity_iff.mpr
        ((isOpen_discrete {c}).mem_nhds (Set.mem_singleton c))
    rcases hcl {c} hnhds (!c, 0) with ⟨⟨b, k⟩, hle, hmem⟩
    have hb1 : (!c) = b := hle.1
    have hb2 : b = c := hmem
    exact Bool.not_ne_self c (hb1.trans hb2)

end Compactness

/-! ### Implication Diagram 1 and Note 3.8 -/

section Diagram1AndNote38

variable {Z : Type*}

/-- Every strongly Lebesgue generalized quasi-uniform space is Lebesgue. -/
theorem IsStronglyLebesgue.isLebesgue.{u, v} {Z : Type v} {𝒰 : Set (Set (Z × Z))}
    (h : IsStronglyLebesgue.{u, v} 𝒰) : IsLebesgue.{u, v} 𝒰 :=
  fun D _ _ _ S _ hpc ↦ h D S hpc

/-- Every strongly Lebesgue generalized quasi-uniform space is weak $G$-complete. -/
theorem IsStronglyLebesgue.isWeakGComplete.{v} {Z : Type v} {𝒰 : Set (Set (Z × Z))}
    (h : IsStronglyLebesgue.{0, v} 𝒰) : IsWeakGComplete 𝒰 :=
  fun x hgc ↦ h ℕ x hgc.isPseudoCauchyNet

/-- Every Lebesgue generalized quasi-uniform space is sequentially Lebesgue. -/
theorem IsLebesgue.isSequentiallyLebesgue.{v} {Z : Type v} {𝒰 : Set (Set (Z × Z))}
    (h : IsLebesgue.{0, v} 𝒰) : IsSequentiallyLebesgue 𝒰 :=
  fun x hinj hpc ↦ h ℕ x hinj hpc

/-- Every $G$-complete generalized quasi-uniform space is weak $G$-complete. -/
theorem IsGComplete.isWeakGComplete {𝒰 : Set (Set (Z × Z))}
    (h : IsGComplete 𝒰) : IsWeakGComplete 𝒰 := by
  intro x hgc
  rcases h x hgc with ⟨c, hc⟩
  exact ⟨c, hc.isNetClusterPt⟩

/-- **Implication Diagram 1**: Summary of implications among compactness, strong Lebesgue,
Lebesgue, sequential Lebesgue, $G$-completeness, and weak $G$-completeness for an arbitrary
generalized quasi-uniform space $(Z, \mathcal{U})$. -/
theorem diagram1_implications.{v} {Z : Type v} (𝒰 : Set (Set (Z × Z))) :
    (IsCompact 𝒰 → IsStronglyLebesgue.{0, v} 𝒰) ∧
    (IsStronglyLebesgue.{0, v} 𝒰 → IsLebesgue.{0, v} 𝒰) ∧
    (IsStronglyLebesgue.{0, v} 𝒰 → IsWeakGComplete 𝒰) ∧
    (IsLebesgue.{0, v} 𝒰 → IsSequentiallyLebesgue 𝒰) ∧
    (IsGComplete 𝒰 → IsWeakGComplete 𝒰) :=
  ⟨IsCompact.isStronglyLebesgue, IsStronglyLebesgue.isLebesgue,
    IsStronglyLebesgue.isWeakGComplete, IsLebesgue.isSequentiallyLebesgue,
    IsGComplete.isWeakGComplete⟩

private lemma diagonal_mem_uniformity_int : Set.diagonal ℤ ∈ (uniformity ℤ).sets := by
  have h : Set.diagonal ℤ ∈ uniformity ℤ := Filter.mem_principal_self _
  exact h

/-- **Note 3.8 (Lebesgue part)**: The integers $\mathbb{Z}$ with the discrete metric uniformity
form a Lebesgue generalized quasi-uniform space at every net universe `u`. -/
theorem isLebesgue_uniformity_int.{u} : IsLebesgue.{u, 0} (uniformity ℤ).sets := by
  intro D _ hne _ S hinj hpc
  obtain ⟨p₀⟩ := hne
  rcases hpc (Set.diagonal ℤ) diagonal_mem_uniformity_int p₀ with ⟨m, _, n, _, hmn, hdiag⟩
  exact False.elim (hmn (hinj (Set.mem_diagonal_iff.mp hdiag)))

/-- **Note 3.8 (sequentially Lebesgue part)**: The integers $\mathbb{Z}$ with the discrete
metric uniformity form a sequentially Lebesgue generalized quasi-uniform space. -/
theorem isSequentiallyLebesgue_uniformity_int : IsSequentiallyLebesgue (uniformity ℤ).sets :=
  isLebesgue_uniformity_int.{0}.isSequentiallyLebesgue

/-- **Note 3.8 (counterexample)**: The integers $\mathbb{Z}$ with the discrete metric uniformity
are not strongly Lebesgue, as witnessed by the pseudo-Cauchy sequence $(1, 1, 2, 2, 3, 3, \dots)$.
-/
theorem not_isStronglyLebesgue_uniformity_int :
    ¬ IsStronglyLebesgue.{0, 0} (uniformity ℤ).sets := by
  intro hstr
  let x : ℕ → ℤ := fun n ↦ (n / 2 : ℕ) + 1
  have hpc : IsPseudoCauchyNet (uniformity ℤ).sets x := by
    intro U hU p
    refine ⟨2 * p, by omega, 2 * p + 1, by omega, by omega, ?_⟩
    have hx_eq : x (2 * p) = x (2 * p + 1) := by
      have hdiv : (2 * p) / 2 = (2 * p + 1) / 2 := by omega
      change (((2 * p) / 2 : ℕ) : ℤ) + 1 = (((2 * p + 1) / 2 : ℕ) : ℤ) + 1
      rw [hdiv]
    rw [hx_eq]
    exact (isGenQuasiUniformity_uniformity ℤ).refl_of_mem hU (x (2 * p + 1))
  rcases hstr ℕ x hpc with ⟨c, hc⟩
  rcases ((isGenQuasiUniformity_uniformity ℤ).isNetClusterPt_iff.mp hc)
    (Set.diagonal ℤ) diagonal_mem_uniformity_int (2 * c.natAbs + 2) with ⟨m, hm, hdiag⟩
  have hcm : c = x m := Set.mem_diagonal_iff.mp hdiag
  have hm_div : (c.natAbs : ℤ) + 1 ≤ (m / 2 : ℕ) := by
    exact_mod_cast (by omega : c.natAbs + 1 ≤ m / 2)
  have hle_abs : c ≤ (c.natAbs : ℤ) := Int.le_natAbs
  dsimp [x] at hcm
  omega

end Diagram1AndNote38

/-! ### Theorem 3.9 and Implication Diagram 2 -/

section CountableBaseTheorem

variable {Z : Type*}

private lemma exists_strictMono_mem_of_not_finite {S : Set ℕ} (hinf : ¬ S.Finite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, φ n ∈ S := by
  have hstep : ∀ M : ℕ, ∃ n > M, n ∈ S := by
    intro M
    by_contra hno
    push Not at hno
    exact hinf ((Set.finite_le_nat M).subset fun n hnS ↦ le_of_not_gt fun hgt ↦ hno n hgt hnS)
  let φ : ℕ → ℕ := fun n ↦
    Nat.recOn n (Classical.choose (hstep 0)) fun _ prev ↦ Classical.choose (hstep prev)
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (hstep (φ k))).1
  have hφ_mem : ∀ n : ℕ, φ n ∈ S := by
    rintro (_ | k)
    · exact (Classical.choose_spec (hstep 0)).2
    · exact (Classical.choose_spec (hstep (φ k))).2
  exact ⟨φ, hφ_mono, hφ_mem⟩

private lemma exists_fresh_ne_succ_step {𝒰 : Set (Set (Z × Z))} {x : ℕ → Z}
    (hx : IsGCauchySeq 𝒰 x)
    (hno_const : ¬ ∃ c : Z, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, x (φ n) = c)
    (S : Finset Z) (M : ℕ) {U : Set (Z × Z)} (hU : U ∈ 𝒰) :
    ∃ n > M, x n ∉ S ∧ x (n + 1) ∉ S ∧ x n ≠ x (n + 1) ∧ (x n, x (n + 1)) ∈ U := by
  have hfin_fiber : ∀ c : Z, {n : ℕ | x n = c}.Finite := by
    intro c
    by_contra hinf
    rcases exists_strictMono_mem_of_not_finite hinf with ⟨φ, hφ_mono, hφ_mem⟩
    exact hno_const ⟨c, φ, hφ_mono, hφ_mem⟩
  have hfin_union : (⋃ s ∈ (↑S : Set Z), {n : ℕ | x n = s}).Finite :=
    S.finite_toSet.biUnion fun s _ ↦ hfin_fiber s
  rcases hfin_union.bddAbove with ⟨B₀, hB₀⟩
  let N₁ := max M B₀ + 1
  have hN₁_fresh : ∀ n ≥ N₁, x n ∉ S := by
    intro n hn hxS
    have hn_le : n ≤ B₀ :=
      hB₀ (Set.mem_biUnion (Finset.mem_coe.mpr hxS) (rfl : x n = x n))
    omega
  rcases hx U hU with ⟨K, hKU⟩
  let N := max N₁ K
  have hex_diff : ∃ n ≥ N, x n ≠ x (n + 1) := by
    by_contra hsame
    push Not at hsame
    have hconst : ∀ k : ℕ, x (N + k) = x N := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [← Nat.add_assoc, ← hsame (N + k) (Nat.le_add_right N k), ih]
    exact hno_const ⟨x N, fun k ↦ N + k, strictMono_nat_of_lt_succ fun k ↦ by omega, hconst⟩
  rcases hex_diff with ⟨n, hnN, hne⟩
  exact ⟨n, by omega, hN₁_fresh n (by omega), hN₁_fresh (n + 1) (by omega), hne,
    hKU n (le_trans (le_max_right N₁ K) hnN)⟩

/-- **Theorem 3.9**: Every sequentially Lebesgue generalized quasi-uniform space $(Z, \mathcal{U})$
whose generalized quasi-uniformity admits a countable base is weak $G$-complete. -/
theorem IsSequentiallyLebesgue.isWeakGComplete_of_countable_base {𝒰 : Set (Set (Z × Z))}
    (hseq : IsSequentiallyLebesgue 𝒰)
    (hcount : ∃ ℬ : Set (Set (Z × Z)), IsGenQuasiUniformityBase 𝒰 ℬ ∧ ℬ.Countable) :
    IsWeakGComplete 𝒰 := by
  classical
  rcases hcount with ⟨ℬ, hℬ, hℬ_count⟩
  rcases hℬ_count.exists_eq_range hℬ.nonempty with ⟨B, rfl⟩
  intro x hx
  by_cases hconst : ∃ c : Z, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, x (φ n) = c
  · rcases hconst with ⟨c, φ, hφ, hc⟩
    exact ⟨c, isNetClusterPt_of_subseq_eq hφ hc⟩
  · have hB_mem : ∀ k : ℕ, B (Nat.unpair k).1 ∈ 𝒰 :=
      fun k ↦ hℬ.subset ⟨(Nat.unpair k).1, rfl⟩
    let build : ℕ → ℕ × Finset Z := fun k ↦
      Nat.recOn k
        (let n₀ := Classical.choose (exists_fresh_ne_succ_step hx hconst ∅ 0 (hB_mem 0))
         (n₀, {x n₀, x (n₀ + 1)}))
        (fun j prev ↦
          let n₁ := Classical.choose
            (exists_fresh_ne_succ_step hx hconst prev.2 (prev.1 + 1) (hB_mem (j + 1)))
          (n₁, prev.2 ∪ {x n₁, x (n₁ + 1)}))
    let stepIdx : ℕ → ℕ := fun k ↦ (build k).1
    let seen : ℕ → Finset Z := fun k ↦ (build k).2
    have h0_spec := Classical.choose_spec (exists_fresh_ne_succ_step hx hconst ∅ 0 (hB_mem 0))
    have hsucc_spec : ∀ j : ℕ,
        stepIdx (j + 1) > stepIdx j + 1 ∧
        x (stepIdx (j + 1)) ∉ seen j ∧
        x (stepIdx (j + 1) + 1) ∉ seen j ∧
        x (stepIdx (j + 1)) ≠ x (stepIdx (j + 1) + 1) ∧
        (x (stepIdx (j + 1)), x (stepIdx (j + 1) + 1)) ∈ B (Nat.unpair (j + 1)).1 :=
      fun j ↦ Classical.choose_spec
        (exists_fresh_ne_succ_step hx hconst (seen j) (stepIdx j + 1) (hB_mem (j + 1)))
    have hstep_ne : ∀ k : ℕ, x (stepIdx k) ≠ x (stepIdx k + 1)
      | 0 => h0_spec.2.2.2.1
      | j + 1 => (hsucc_spec j).2.2.2.1
    have hstep_in_B : ∀ k : ℕ, (x (stepIdx k), x (stepIdx k + 1)) ∈ B (Nat.unpair k).1
      | 0 => h0_spec.2.2.2.2
      | j + 1 => (hsucc_spec j).2.2.2.2
    have hseen_mono : ∀ {j m : ℕ}, j ≤ m → x (stepIdx j) ∈ seen m ∧ x (stepIdx j + 1) ∈ seen m := by
      intro j m hjm
      induction m with
      | zero =>
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjm
        simp [seen, stepIdx, build]
      | succ m ih =>
        rcases eq_or_lt_of_le hjm with rfl | hlt
        · simp [seen, stepIdx, build]
        · rcases ih (Nat.lt_succ_iff.mp hlt) with ⟨ha, hb⟩
          change x (stepIdx j) ∈ seen m ∪ _ ∧ x (stepIdx j + 1) ∈ seen m ∪ _
          exact ⟨Finset.mem_union_left _ ha, Finset.mem_union_left _ hb⟩
    let r : ℕ → ℕ := fun m ↦ if m % 2 = 0 then stepIdx (m / 2) else stepIdx (m / 2) + 1
    have hr_mono : StrictMono r := by
      refine strictMono_nat_of_lt_succ fun m ↦ ?_
      rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
      · simp [r, hmod, show (m + 1) % 2 = 1 by omega, show (m + 1) / 2 = m / 2 by omega]
      · have hgt : stepIdx (m / 2) + 1 < stepIdx (m / 2 + 1) := (hsucc_spec (m / 2)).1
        simpa [r, hmod, show (m + 1) % 2 = 0 by omega, show (m + 1) / 2 = m / 2 + 1 by omega]
          using hgt
    have hxr_mem_seen : ∀ {i k : ℕ}, i / 2 ≤ k → x (r i) ∈ seen k := by
      intro i k hik
      rcases hseen_mono hik with ⟨ha, hb⟩
      by_cases hi : i % 2 = 0 <;> simp [r, hi, ha, hb]
    have hxr_notMem_seen : ∀ {i j : ℕ}, i / 2 = j + 1 → x (r i) ∉ seen j := by
      intro i j hij
      rcases (hsucc_spec j).2 with ⟨ha_not, hb_not, _⟩
      by_cases hi : i % 2 = 0
      · simpa [r, hi, hij] using ha_not
      · simpa [r, hi, hij] using hb_not
    have hxr_inj : Function.Injective (x ∘ r) := by
      intro i j hij
      wlog hle : i ≤ j generalizing i j
      · exact (this hij.symm (le_of_not_ge hle)).symm
      rcases eq_or_lt_of_le (Nat.div_le_div_right hle : i / 2 ≤ j / 2) with hdiv_eq | hdiv_lt
      · by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
        · omega
        · have hri : r i = stepIdx (j / 2) := by simp [r, hi, hdiv_eq]
          have hrj : r j = stepIdx (j / 2) + 1 := by simp [r, hj]
          exact False.elim (hstep_ne (j / 2) (by simpa [Function.comp_apply, hri, hrj] using hij))
        · omega
        · omega
      · obtain ⟨m, hm⟩ : ∃ m, j / 2 = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        have hri_eq : x (r i) = x (r j) := hij
        exact False.elim (hxr_notMem_seen hm (hri_eq ▸ hxr_mem_seen (by omega : i / 2 ≤ m)))
    have hxr_pc : IsPseudoCauchyNet 𝒰 (x ∘ r) := by
      intro V hV p
      rcases hℬ.exists_subset hV with ⟨_, ⟨q, rfl⟩, hBqV⟩
      let k := Nat.pair q p
      have hpk : p ≤ k := Nat.right_le_pair q p
      refine ⟨2 * k, by omega, 2 * k + 1, by omega, by omega, ?_⟩
      have hrm : r (2 * k) = stepIdx k := by
        simp [r, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]
      have hrn : r (2 * k + 1) = stepIdx k + 1 := by
        simp [r, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
      simp only [Function.comp_apply, hrm, hrn]
      have hpair : B (Nat.unpair k).1 = B q := by simp [k, Nat.unpair_pair]
      exact hBqV (hpair ▸ hstep_in_B k)
    rcases hseq (x ∘ r) hxr_inj hxr_pc with ⟨c, hc⟩
    exact ⟨c, hc.of_strictMono hr_mono⟩

/-- Every Lebesgue generalized quasi-uniform space whose generalized quasi-uniformity admits a
countable base is weak $G$-complete. -/
theorem IsLebesgue.isWeakGComplete_of_countable_base.{v} {Z : Type v} {𝒰 : Set (Set (Z × Z))}
    (hleb : IsLebesgue.{0, v} 𝒰)
    (hcount : ∃ ℬ : Set (Set (Z × Z)), IsGenQuasiUniformityBase 𝒰 ℬ ∧ ℬ.Countable) :
    IsWeakGComplete 𝒰 :=
  hleb.isSequentiallyLebesgue.isWeakGComplete_of_countable_base hcount

/-- **Implication Diagram 2**: For a generalized quasi-uniform space $(Z, \mathcal{U})$ whose
generalized quasi-uniformity admits a countable base, both Lebesgue and sequentially Lebesgue
spaces are weak $G$-complete in addition to all arrows of Diagram 1. -/
theorem diagram2_implications_of_countable_base.{v} {Z : Type v} {𝒰 : Set (Set (Z × Z))}
    (hcount : ∃ ℬ : Set (Set (Z × Z)), IsGenQuasiUniformityBase 𝒰 ℬ ∧ ℬ.Countable) :
    (IsCompact 𝒰 → IsStronglyLebesgue.{0, v} 𝒰) ∧
    (IsStronglyLebesgue.{0, v} 𝒰 → IsLebesgue.{0, v} 𝒰) ∧
    (IsStronglyLebesgue.{0, v} 𝒰 → IsWeakGComplete 𝒰) ∧
    (IsLebesgue.{0, v} 𝒰 → IsSequentiallyLebesgue 𝒰) ∧
    (IsLebesgue.{0, v} 𝒰 → IsWeakGComplete 𝒰) ∧
    (IsSequentiallyLebesgue 𝒰 → IsWeakGComplete 𝒰) ∧
    (IsGComplete 𝒰 → IsWeakGComplete 𝒰) :=
  ⟨IsCompact.isStronglyLebesgue, IsStronglyLebesgue.isLebesgue,
    IsStronglyLebesgue.isWeakGComplete, IsLebesgue.isSequentiallyLebesgue,
    fun h ↦ h.isWeakGComplete_of_countable_base hcount,
    fun h ↦ h.isWeakGComplete_of_countable_base hcount,
    IsGComplete.isWeakGComplete⟩

end CountableBaseTheorem

end Papers.arxiv_2311_02325
