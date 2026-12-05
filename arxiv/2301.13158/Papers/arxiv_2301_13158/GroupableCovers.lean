module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boaz Tsaban, "Selection principles and
   proofs from the Book", arXiv:2301.13158, https://arxiv.org/abs/2301.13158v1, DOI:
   https://doi.org/10.4153/S0008439523000905. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.SelectionPrinciples.Covers
public import PaperLib.Topology.SelectionPrinciples.Basic

import Mathlib.Data.Nat.Pairing

/-!
# $k$-Covers and Groupable Covers

Foundational definitions and lemmas for Section 3 of Boaz Tsaban,
*"Selection principles and proofs from the Book"* (`arXiv:2301.13158`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsKCover`, `kOpenCovers`, `IsOmegaCover.isKCover`, `isOmegaCover_iff_forall_isKCover`,
  `IsKCover.zero_of_one`, `omegaOpenCovers_subset_kOpenCovers`,
  `kOpenCovers_subset_properOpenCovers`, `kOpenCovers_one_subset_zero`: $k$-covers and
  $\mathcal{O}_k(X)$.
- `hasSingleSelection_omegaOpenCovers_iff_forall_kOpenCovers`,
  `hasFinSelection_omegaOpenCovers_iff_forall_kOpenCovers`,
  `hasUnionFinSelection_omegaOpenCovers_iff_forall_kOpenCovers`: Lemma 3.1.
- `IsOmegaGroupableCover`, `IsKGroupableCover`, `IsLargeGroupableCover`,
  `omegaGroupableOpenCovers`, `kGroupableOpenCovers`, `largeGroupableOpenCovers`,
  `IsOmegaGroupableCover.infinite`, `IsKGroupableCover.infinite`,
  `IsLargeGroupableCover.infinite`: infinite groupable covers and open cover families.
- `exists_eventually_coarser_finset_partition`,
  `isOmegaGroupableCover_iff_forall_isKGroupableCover`: coarser finite-partition lemma.
- `hasSingleSelection_omegaGroupableOpenCovers_iff_forall_kGroupableOpenCovers`,
  `hasFinSelection_omegaGroupableOpenCovers_iff_forall_kGroupableOpenCovers`,
  `hasUnionFinSelection_omegaGroupableOpenCovers_iff_forall_kGroupableOpenCovers`: Lemma 3.3.
- `exists_isOmegaGroupableCover_nat`, `exists_mem_omegaGroupableOpenCovers_nat`,
  `exists_mem_kGroupableOpenCovers_nat`, `exists_mem_largeGroupableOpenCovers_nat`,
  `exists_mem_kOpenCovers_nat`, `not_isLargeGroupableCover_singletons_nat`: $\mathbb{N}$ witnesses.
-/

public section

open scoped Function

namespace Papers.arxiv_2301_13158

/-! ### $k$-covers and $\mathcal{O}_k(X)$ -/

section KCovers

variable {X : Type*}

/-- A family $\mathcal{U} \subseteq \mathcal{P}(X)$ is a **$k$-cover** of $X$ if it is a proper
cover and every $k$-element subset of $X$ is contained in some member of $\mathcal{U}$. -/
def IsKCover (k : ℕ) (𝒰 : Set (Set X)) : Prop :=
  Topology.IsProperCover 𝒰 ∧ ∀ A : Finset X, A.card = k → ∃ U ∈ 𝒰, (A : Set X) ⊆ U

theorem isKCover_def (k : ℕ) (𝒰 : Set (Set X)) : IsKCover k 𝒰 = (Topology.IsProperCover 𝒰 ∧
    ∀ A : Finset X, A.card = k → ∃ U ∈ 𝒰, (A : Set X) ⊆ U) := by rfl

@[simp, grind =]
theorem isKCover_iff {k : ℕ} {𝒰 : Set (Set X)} : IsKCover k 𝒰 ↔ (Topology.IsProperCover 𝒰 ∧
    ∀ A : Finset X, A.card = k → ∃ U ∈ 𝒰, (A : Set X) ⊆ U) := by rfl

/-- Every $\omega$-cover is a $k$-cover for every $k \in \mathbb{N}$. -/
theorem IsOmegaCover.isKCover {𝒰 : Set (Set X)} (h : Topology.IsOmegaCover 𝒰) (k : ℕ) :
    IsKCover k 𝒰 :=
  let ⟨hp, hcov⟩ := Topology.isOmegaCover_iff.mp h; ⟨hp, fun A _ ↦ hcov A⟩

/-- A cover is an $\omega$-cover if and only if it is a $k$-cover for all $k \in \mathbb{N}$. -/
theorem isOmegaCover_iff_forall_isKCover {𝒰 : Set (Set X)} :
    Topology.IsOmegaCover 𝒰 ↔ ∀ k : ℕ, IsKCover k 𝒰 :=
  ⟨fun h k ↦ IsOmegaCover.isKCover h k,
    fun h ↦ Topology.isOmegaCover_iff.mpr ⟨(h 0).1, fun A ↦ (h A.card).2 A rfl⟩⟩

/-- On a nonempty type $X$, every $1$-cover is a $0$-cover. -/
theorem IsKCover.zero_of_one [Nonempty X] {𝒰 : Set (Set X)} (h : IsKCover 1 𝒰) :
    IsKCover 0 𝒰 := by
  refine ⟨h.1, fun A hA ↦ ?_⟩
  rw [Finset.card_eq_zero.mp hA, Finset.coe_empty]
  let ⟨x⟩ := ‹Nonempty X›; let ⟨U, hU, _⟩ := h.1.exists_mem x; exact ⟨U, hU, Set.empty_subset U⟩

/-- The family $\mathcal{O}_k(X)$ of all open $k$-covers of $X$. -/
def kOpenCovers (k : ℕ) (X : Type*) [TopologicalSpace X] : Set (Set (Set X)) :=
  {𝒰 | (∀ U ∈ 𝒰, IsOpen U) ∧ IsKCover k 𝒰}

theorem kOpenCovers_def (k : ℕ) (X : Type*) [TopologicalSpace X] :
    kOpenCovers k X = {𝒰 | (∀ U ∈ 𝒰, IsOpen U) ∧ IsKCover k 𝒰} := by rfl

@[simp, grind =]
theorem mem_kOpenCovers_iff {k : ℕ} {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)} :
    𝒰 ∈ kOpenCovers k X ↔ (∀ U ∈ 𝒰, IsOpen U) ∧ IsKCover k 𝒰 := by rfl

/-- Every open $\omega$-cover is an open $k$-cover: $\Omega(X) \subseteq \mathcal{O}_k(X)$. -/
theorem omegaOpenCovers_subset_kOpenCovers (k : ℕ) (X : Type*) [TopologicalSpace X] :
    Topology.omegaOpenCovers X ⊆ kOpenCovers k X := fun _ h𝒰 ↦
  let ⟨hopen, hom⟩ := Topology.mem_omegaOpenCovers_iff.mp h𝒰
  ⟨hopen, IsOmegaCover.isKCover hom k⟩

/-- Every open $k$-cover is a proper open cover: $\mathcal{O}_k(X) \subseteq \mathcal{O}(X)$. -/
theorem kOpenCovers_subset_properOpenCovers (k : ℕ) (X : Type*) [TopologicalSpace X] :
    kOpenCovers k X ⊆ Topology.properOpenCovers X :=
  fun _ h ↦ Topology.mem_properOpenCovers_iff.mpr ⟨h.1, h.2.1⟩

/-- On a nonempty space $X$, $\mathcal{O}_1(X) \subseteq \mathcal{O}_0(X)$. -/
theorem kOpenCovers_one_subset_zero (X : Type*) [TopologicalSpace X] [Nonempty X] :
    kOpenCovers 1 X ⊆ kOpenCovers 0 X := fun _ h ↦ ⟨h.1, h.2.zero_of_one⟩

end KCovers

section UnpairHelpers

private lemma range_unpair_eq_iUnion {α : Type*} (u : ℕ → ℕ → α) :
    Set.range (fun n ↦ u (Nat.unpair n).1 (Nat.unpair n).2) = ⋃ k, Set.range (u k) := by
  ext y; simp only [Set.mem_range, Set.mem_iUnion]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨_, _, hn⟩, fun ⟨k, m, h⟩ ↦ ⟨Nat.pair k m, by simpa using h⟩⟩

private lemma iUnion_unpair_eq_iUnion {α : Type*} (V : ℕ → ℕ → Set α) :
    (⋃ n, V (Nat.unpair n).1 (Nat.unpair n).2) = ⋃ k, ⋃ m, V k m := by
  ext y; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨_, _, hn⟩, fun ⟨k, m, h⟩ ↦ ⟨Nat.pair k m, by simpa using h⟩⟩

private lemma hasSingleSelection_iff_forall_of_iUnion
    {X : Type*} {𝒜 𝒢 : Set (Set (Set X))} {ℱ : ℕ → Set (Set (Set X))}
    (hsub : ∀ k, 𝒢 ⊆ ℱ k)
    (hiUnion : ∀ 𝒱 : ℕ → Set (Set X), (∀ k, 𝒱 k ∈ ℱ k) → (⋃ k, 𝒱 k) ∈ 𝒢) :
    Topology.HasSingleSelection 𝒜 𝒢 ↔ ∀ k : ℕ, Topology.HasSingleSelection 𝒜 (ℱ k) := by
  refine ⟨fun h k ↦ h.mono Set.Subset.rfl (hsub k), fun h ↦
    Topology.hasSingleSelection_iff.mpr fun 𝒰 h𝒰 ↦ ?_⟩
  choose u hu hrng using fun k ↦
    Topology.hasSingleSelection_iff.mp (h k) (fun m ↦ 𝒰 (Nat.pair k m)) fun m ↦ h𝒰 _
  exact ⟨fun n ↦ u (Nat.unpair n).1 (Nat.unpair n).2,
    fun n ↦ by simpa [Nat.pair_unpair] using hu (Nat.unpair n).1 (Nat.unpair n).2,
    range_unpair_eq_iUnion u ▸ hiUnion _ hrng⟩

private lemma hasFinSelection_iff_forall_of_iUnion
    {X : Type*} {𝒜 𝒢 : Set (Set (Set X))} {ℱ : ℕ → Set (Set (Set X))}
    (hsub : ∀ k, 𝒢 ⊆ ℱ k)
    (hiUnion : ∀ 𝒱 : ℕ → Set (Set X), (∀ k, 𝒱 k ∈ ℱ k) → (⋃ k, 𝒱 k) ∈ 𝒢) :
    Topology.HasFinSelection 𝒜 𝒢 ↔ ∀ k : ℕ, Topology.HasFinSelection 𝒜 (ℱ k) := by
  refine ⟨fun h k ↦ h.mono Set.Subset.rfl (hsub k), fun h ↦
    Topology.hasFinSelection_iff.mpr fun 𝒰 h𝒰 ↦ ?_⟩
  choose V hV hun using fun k ↦
    Topology.hasFinSelection_iff.mp (h k) (fun m ↦ 𝒰 (Nat.pair k m)) fun m ↦ h𝒰 _
  exact ⟨fun n ↦ V (Nat.unpair n).1 (Nat.unpair n).2,
    fun n ↦ by simpa [Nat.pair_unpair] using hV (Nat.unpair n).1 (Nat.unpair n).2,
    iUnion_unpair_eq_iUnion V ▸ hiUnion _ hun⟩

private lemma hasUnionFinSelection_iff_forall_of_iUnion
    {X : Type*} {𝒜 𝒢 : Set (Set (Set X))} {ℱ : ℕ → Set (Set (Set X))}
    (hsub : ∀ k, 𝒢 ⊆ ℱ k)
    (hiUnion : ∀ 𝒱 : ℕ → Set (Set X), (∀ k, 𝒱 k ∈ ℱ k) → (⋃ k, 𝒱 k) ∈ 𝒢) :
    Topology.HasUnionFinSelection 𝒜 𝒢 ↔ ∀ k : ℕ, Topology.HasUnionFinSelection 𝒜 (ℱ k) := by
  refine ⟨fun h k ↦ h.mono Set.Subset.rfl (hsub k), fun h ↦
    Topology.hasUnionFinSelection_iff.mpr fun 𝒰 h𝒰 ↦ ?_⟩
  choose V hV hres using fun k ↦
    Topology.hasUnionFinSelection_iff.mp (h k) (fun m ↦ 𝒰 (Nat.pair k m)) fun m ↦ h𝒰 _
  refine ⟨fun n ↦ V (Nat.unpair n).1 (Nat.unpair n).2,
    fun n ↦ by simpa [Nat.pair_unpair] using hV (Nat.unpair n).1 (Nat.unpair n).2, ?_⟩
  by_cases hex : ∃ k m, ⋃₀ V k m = Set.univ
  · obtain ⟨k, m, hm⟩ := hex; exact Or.inr ⟨Nat.pair k m, by simpa using hm⟩
  · push Not at hex; left; rw [range_unpair_eq_iUnion (fun k m ↦ ⋃₀ V k m)]
    exact hiUnion _ fun k ↦ (hres k).elim id fun ⟨m, hm⟩ ↦ (hex k m hm).elim

end UnpairHelpers

/-! ### Lemma 3.1 -/

section Lemma31

variable {X : Type*} [TopologicalSpace X] {𝒜 : Set (Set (Set X))}

private lemma iUnion_mem_omegaOpenCovers_of_kOpenCovers {𝒱 : ℕ → Set (Set X)}
    (h𝒱 : ∀ k, 𝒱 k ∈ kOpenCovers k X) : (⋃ k, 𝒱 k) ∈ Topology.omegaOpenCovers X := by
  refine Topology.mem_omegaOpenCovers_iff.mpr ⟨fun U hU ↦ ?_,
    isOmegaCover_iff_forall_isKCover.mpr fun k ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hU; exact (h𝒱 k).1 U hk
  · have hp0 := Topology.isProperCover_iff.mp (h𝒱 0).2.1
    refine ⟨Topology.isProperCover_iff.mpr ⟨Set.eq_univ_of_univ_subset
      (hp0.1 ▸ Set.sUnion_mono (Set.subset_iUnion 𝒱 0)), fun huniv ↦ ?_⟩, fun A hA ↦ ?_⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp huniv
      exact (Topology.isProperCover_iff.mp (h𝒱 j).2.1).2 hj
    · obtain ⟨U, hU, hAU⟩ := (h𝒱 k).2.2 A hA; exact ⟨U, Set.mem_iUnion.mpr ⟨k, hU⟩, hAU⟩

/-- **Lemma 3.1 (`\label{lem:ncov}`, $S_1$ case)**:
$S_1(\mathcal{A}, \Omega(X)) \iff \forall k \in \mathbb{N},\; S_1(\mathcal{A}, \mathcal{O}_k(X))$.
-/
theorem hasSingleSelection_omegaOpenCovers_iff_forall_kOpenCovers :
    Topology.HasSingleSelection 𝒜 (Topology.omegaOpenCovers X) ↔
      ∀ k : ℕ, Topology.HasSingleSelection 𝒜 (kOpenCovers k X) :=
  hasSingleSelection_iff_forall_of_iUnion (fun k ↦ omegaOpenCovers_subset_kOpenCovers k X)
    fun _ ↦ iUnion_mem_omegaOpenCovers_of_kOpenCovers

/-- **Lemma 3.1 (`\label{lem:ncov}`, $S_{\mathrm{fin}}$ case)**:
$S_{\mathrm{fin}}(\mathcal{A}, \Omega(X)) \iff
\forall k \in \mathbb{N},\; S_{\mathrm{fin}}(\mathcal{A}, \mathcal{O}_k(X))$. -/
theorem hasFinSelection_omegaOpenCovers_iff_forall_kOpenCovers :
    Topology.HasFinSelection 𝒜 (Topology.omegaOpenCovers X) ↔
      ∀ k : ℕ, Topology.HasFinSelection 𝒜 (kOpenCovers k X) :=
  hasFinSelection_iff_forall_of_iUnion (fun k ↦ omegaOpenCovers_subset_kOpenCovers k X)
    fun _ ↦ iUnion_mem_omegaOpenCovers_of_kOpenCovers

/-- **Lemma 3.1 (`\label{lem:ncov}`, $U_{\mathrm{fin}}$ case)**:
$U_{\mathrm{fin}}(\mathcal{A}, \Omega(X)) \iff
\forall k \in \mathbb{N},\; U_{\mathrm{fin}}(\mathcal{A}, \mathcal{O}_k(X))$. -/
theorem hasUnionFinSelection_omegaOpenCovers_iff_forall_kOpenCovers :
    Topology.HasUnionFinSelection 𝒜 (Topology.omegaOpenCovers X) ↔
      ∀ k : ℕ, Topology.HasUnionFinSelection 𝒜 (kOpenCovers k X) :=
  hasUnionFinSelection_iff_forall_of_iUnion (fun k ↦ omegaOpenCovers_subset_kOpenCovers k X)
    fun _ ↦ iUnion_mem_omegaOpenCovers_of_kOpenCovers

end Lemma31

/-! ### Groupable covers, coarser partitions, and Lemma 3.3 -/

section GroupableCovers

variable {X : Type*}

/-- An infinite proper cover $\mathcal{U}$ is **$\omega$-groupable** ($\Omega^{\mathrm{gp}}$) if
it admits a partition into nonempty finite parts $\mathcal{P}_n$ ($n \in \mathbb{N}$) such that
every finite subset of $X$ is contained in a member of $\mathcal{P}_n$ for all sufficiently large
$n$. -/
def IsOmegaGroupableCover (𝒰 : Set (Set X)) : Prop :=
  Topology.IsProperCover 𝒰 ∧ ∃ P : ℕ → Finset (Set X),
    (∀ n, (P n).Nonempty) ∧ Pairwise (Disjoint on P) ∧ (⋃ n, (P n : Set (Set X))) = 𝒰 ∧
    ∀ A : Finset X, ∀ᶠ n in Filter.atTop, ∃ U ∈ P n, (A : Set X) ⊆ U

theorem isOmegaGroupableCover_def (𝒰 : Set (Set X)) : IsOmegaGroupableCover 𝒰 =
    (Topology.IsProperCover 𝒰 ∧ ∃ P : ℕ → Finset (Set X), (∀ n, (P n).Nonempty) ∧
      Pairwise (Disjoint on P) ∧ (⋃ n, (P n : Set (Set X))) = 𝒰 ∧
      ∀ A : Finset X, ∀ᶠ n in Filter.atTop, ∃ U ∈ P n, (A : Set X) ⊆ U) := by rfl

@[simp, grind =]
theorem isOmegaGroupableCover_iff {𝒰 : Set (Set X)} : IsOmegaGroupableCover 𝒰 ↔
    (Topology.IsProperCover 𝒰 ∧ ∃ P : ℕ → Finset (Set X), (∀ n, (P n).Nonempty) ∧
      Pairwise (Disjoint on P) ∧ (⋃ n, (P n : Set (Set X))) = 𝒰 ∧
      ∀ A : Finset X, ∀ᶠ n in Filter.atTop, ∃ U ∈ P n, (A : Set X) ⊆ U) := by rfl

/-- An infinite proper cover $\mathcal{U}$ is **$k$-groupable** ($\mathcal{O}_k^{\mathrm{gp}}$) if
it admits a partition into nonempty finite parts $\mathcal{P}_n$ ($n \in \mathbb{N}$) such that
every $k$-element subset of $X$ is contained in a member of $\mathcal{P}_n$ for all sufficiently
large $n$. -/
def IsKGroupableCover (k : ℕ) (𝒰 : Set (Set X)) : Prop :=
  Topology.IsProperCover 𝒰 ∧ ∃ P : ℕ → Finset (Set X),
    (∀ n, (P n).Nonempty) ∧ Pairwise (Disjoint on P) ∧ (⋃ n, (P n : Set (Set X))) = 𝒰 ∧
    ∀ A : Finset X, A.card = k → ∀ᶠ n in Filter.atTop, ∃ U ∈ P n, (A : Set X) ⊆ U

theorem isKGroupableCover_def (k : ℕ) (𝒰 : Set (Set X)) : IsKGroupableCover k 𝒰 =
    (Topology.IsProperCover 𝒰 ∧ ∃ P : ℕ → Finset (Set X), (∀ n, (P n).Nonempty) ∧
      Pairwise (Disjoint on P) ∧ (⋃ n, (P n : Set (Set X))) = 𝒰 ∧
      ∀ A : Finset X, A.card = k →
        ∀ᶠ n in Filter.atTop, ∃ U ∈ P n, (A : Set X) ⊆ U) := by rfl

@[simp, grind =]
theorem isKGroupableCover_iff {k : ℕ} {𝒰 : Set (Set X)} : IsKGroupableCover k 𝒰 ↔
    (Topology.IsProperCover 𝒰 ∧ ∃ P : ℕ → Finset (Set X), (∀ n, (P n).Nonempty) ∧
      Pairwise (Disjoint on P) ∧ (⋃ n, (P n : Set (Set X))) = 𝒰 ∧
      ∀ A : Finset X, A.card = k →
        ∀ᶠ n in Filter.atTop, ∃ U ∈ P n, (A : Set X) ⊆ U) := by rfl

/-- An infinite proper cover $\mathcal{U}$ is **large groupable** ($\Lambda^{\mathrm{gp}}$) if it
admits a partition into nonempty finite parts $\mathcal{P}_n$ ($n \in \mathbb{N}$) such that every
point $x \in X$ belongs to $\bigcup \mathcal{P}_n$ for all sufficiently large $n$. -/
def IsLargeGroupableCover (𝒰 : Set (Set X)) : Prop :=
  Topology.IsProperCover 𝒰 ∧ ∃ P : ℕ → Finset (Set X),
    (∀ n, (P n).Nonempty) ∧ Pairwise (Disjoint on P) ∧ (⋃ n, (P n : Set (Set X))) = 𝒰 ∧
    ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ ⋃₀ (P n : Set (Set X))

theorem isLargeGroupableCover_def (𝒰 : Set (Set X)) : IsLargeGroupableCover 𝒰 =
    (Topology.IsProperCover 𝒰 ∧ ∃ P : ℕ → Finset (Set X), (∀ n, (P n).Nonempty) ∧
      Pairwise (Disjoint on P) ∧ (⋃ n, (P n : Set (Set X))) = 𝒰 ∧
      ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ ⋃₀ (P n : Set (Set X))) := by rfl

@[simp, grind =]
theorem isLargeGroupableCover_iff {𝒰 : Set (Set X)} : IsLargeGroupableCover 𝒰 ↔
    (Topology.IsProperCover 𝒰 ∧ ∃ P : ℕ → Finset (Set X), (∀ n, (P n).Nonempty) ∧
      Pairwise (Disjoint on P) ∧ (⋃ n, (P n : Set (Set X))) = 𝒰 ∧
      ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ ⋃₀ (P n : Set (Set X))) := by rfl

private lemma infinite_of_finset_partition {𝒰 : Set (Set X)} {P : ℕ → Finset (Set X)}
    (hne : ∀ n, (P n).Nonempty) (hdisj : Pairwise (Disjoint on P))
    (hun : (⋃ n, (P n : Set (Set X))) = 𝒰) : 𝒰.Infinite := by
  choose f hf using hne
  have hinj : Function.Injective f := fun a b hab ↦ by_contra fun hne_ab ↦
    Finset.disjoint_left.mp (hdisj hne_ab) (hf a) (hab ▸ hf b)
  exact (Set.infinite_range_of_injective hinj).mono
    (by rintro _ ⟨n, rfl⟩; exact hun ▸ Set.mem_iUnion.mpr ⟨n, hf n⟩)

/-- Every $\omega$-groupable cover is infinite. -/
theorem IsOmegaGroupableCover.infinite {𝒰 : Set (Set X)} (h : IsOmegaGroupableCover 𝒰) :
    𝒰.Infinite :=
  let ⟨_, _, hne, hdisj, hun, _⟩ := h; infinite_of_finset_partition hne hdisj hun

/-- Every $k$-groupable cover is infinite. -/
theorem IsKGroupableCover.infinite {k : ℕ} {𝒰 : Set (Set X)} (h : IsKGroupableCover k 𝒰) :
    𝒰.Infinite :=
  let ⟨_, _, hne, hdisj, hun, _⟩ := h; infinite_of_finset_partition hne hdisj hun

/-- Every large groupable cover is infinite. -/
theorem IsLargeGroupableCover.infinite {𝒰 : Set (Set X)} (h : IsLargeGroupableCover 𝒰) :
    𝒰.Infinite :=
  let ⟨_, _, hne, hdisj, hun, _⟩ := h; infinite_of_finset_partition hne hdisj hun

/-- Every $\omega$-groupable cover is $k$-groupable for every $k \in \mathbb{N}$. -/
theorem IsOmegaGroupableCover.isKGroupableCover {𝒰 : Set (Set X)}
    (h : IsOmegaGroupableCover 𝒰) (k : ℕ) : IsKGroupableCover k 𝒰 :=
  let ⟨hp, P, hne, hdisj, hun, hcov⟩ := h; ⟨hp, P, hne, hdisj, hun, fun A _ ↦ hcov A⟩

/-- Every $\omega$-groupable cover is an $\omega$-cover. -/
theorem IsOmegaGroupableCover.isOmegaCover {𝒰 : Set (Set X)}
    (h : IsOmegaGroupableCover 𝒰) : Topology.IsOmegaCover 𝒰 :=
  let ⟨hp, _, _, _, hun, hcov⟩ := h
  Topology.isOmegaCover_iff.mpr ⟨hp, fun A ↦
    let ⟨n, U, hU, hAU⟩ := (hcov A).exists; ⟨U, hun ▸ Set.mem_iUnion.mpr ⟨n, hU⟩, hAU⟩⟩

/-- Every $k$-groupable cover is a $k$-cover. -/
theorem IsKGroupableCover.isKCover {k : ℕ} {𝒰 : Set (Set X)}
    (h : IsKGroupableCover k 𝒰) : IsKCover k 𝒰 :=
  let ⟨hp, _, _, _, hun, hcov⟩ := h
  ⟨hp, fun A hA ↦
    let ⟨n, U, hU, hAU⟩ := (hcov A hA).exists; ⟨U, hun ▸ Set.mem_iUnion.mpr ⟨n, hU⟩, hAU⟩⟩

/-- Every $1$-groupable cover is $0$-groupable. -/
theorem IsKGroupableCover.zero_of_one {𝒰 : Set (Set X)}
    (h : IsKGroupableCover 1 𝒰) : IsKGroupableCover 0 𝒰 := by
  obtain ⟨hp, P, hne, hdisj, hun, _⟩ := h
  refine ⟨hp, P, hne, hdisj, hun, fun A hA ↦ ?_⟩
  rw [Finset.card_eq_zero.mp hA, Finset.coe_empty]
  exact Filter.Eventually.of_forall fun n ↦ let ⟨U, hU⟩ := hne n; ⟨U, hU, Set.empty_subset U⟩

/-- A cover is $1$-groupable if and only if it is large groupable. -/
theorem isKGroupableCover_one_iff_isLargeGroupableCover {𝒰 : Set (Set X)} :
    IsKGroupableCover 1 𝒰 ↔ IsLargeGroupableCover 𝒰 := by
  refine ⟨fun ⟨hp, P, hne, hdisj, hun, hcov⟩ ↦
      ⟨hp, P, hne, hdisj, hun, fun x ↦ (hcov {x} (Finset.card_singleton x)).mono
        fun _ ⟨U, hU, hxU⟩ ↦ Set.mem_sUnion.mpr ⟨U, hU, hxU (by simp)⟩⟩,
    fun ⟨hp, P, hne, hdisj, hun, hcov⟩ ↦ ⟨hp, P, hne, hdisj, hun, fun A hA ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA
  exact (hcov x).mono fun _ hx ↦
    let ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp hx; ⟨U, hU, by simpa using hxU⟩

/-- Every $\omega$-groupable cover is large groupable. -/
theorem IsOmegaGroupableCover.isLargeGroupableCover {𝒰 : Set (Set X)}
    (h : IsOmegaGroupableCover 𝒰) : IsLargeGroupableCover 𝒰 :=
  isKGroupableCover_one_iff_isLargeGroupableCover.mp (h.isKGroupableCover 1)

/-- Every large groupable cover is a large cover. -/
theorem IsLargeGroupableCover.isLargeCover {𝒰 : Set (Set X)}
    (h : IsLargeGroupableCover 𝒰) : Topology.IsLargeCover 𝒰 := by
  obtain ⟨hp, P, _, hdisj, hun, hcov⟩ := h
  refine Topology.isLargeCover_iff.mpr ⟨hp, fun x ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hcov x)
  choose U hUP hxU using fun n : ℕ ↦ Set.mem_sUnion.mp (hN (n + N) (Nat.le_add_left N n))
  refine (Set.infinite_range_of_injective (f := fun n : ℕ ↦ U n) fun a b hab ↦ by
    by_contra hne; dsimp only at hab
    exact Finset.disjoint_left.mp (hdisj fun hEq ↦ hne (Nat.add_right_cancel hEq))
      (hUP a) (hab.symm ▸ hUP b)).mono ?_
  rintro _ ⟨n, rfl⟩; exact ⟨hun ▸ Set.mem_iUnion.mpr ⟨n + N, hUP n⟩, hxU n⟩

/-- The family $\Omega^{\mathrm{gp}}(X)$ of open $\omega$-groupable covers of $X$. -/
def omegaGroupableOpenCovers (X : Type*) [TopologicalSpace X] : Set (Set (Set X)) :=
  {𝒰 | (∀ U ∈ 𝒰, IsOpen U) ∧ IsOmegaGroupableCover 𝒰}

theorem omegaGroupableOpenCovers_def (X : Type*) [TopologicalSpace X] :
    omegaGroupableOpenCovers X = {𝒰 | (∀ U ∈ 𝒰, IsOpen U) ∧ IsOmegaGroupableCover 𝒰} := by rfl

@[simp, grind =]
theorem mem_omegaGroupableOpenCovers_iff {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)} :
    𝒰 ∈ omegaGroupableOpenCovers X ↔ (∀ U ∈ 𝒰, IsOpen U) ∧ IsOmegaGroupableCover 𝒰 := by rfl

/-- The family $\mathcal{O}_k^{\mathrm{gp}}(X)$ of open $k$-groupable covers of $X$. -/
def kGroupableOpenCovers (k : ℕ) (X : Type*) [TopologicalSpace X] : Set (Set (Set X)) :=
  {𝒰 | (∀ U ∈ 𝒰, IsOpen U) ∧ IsKGroupableCover k 𝒰}

theorem kGroupableOpenCovers_def (k : ℕ) (X : Type*) [TopologicalSpace X] :
    kGroupableOpenCovers k X = {𝒰 | (∀ U ∈ 𝒰, IsOpen U) ∧ IsKGroupableCover k 𝒰} := by rfl

@[simp, grind =]
theorem mem_kGroupableOpenCovers_iff {k : ℕ} {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)} :
    𝒰 ∈ kGroupableOpenCovers k X ↔ (∀ U ∈ 𝒰, IsOpen U) ∧ IsKGroupableCover k 𝒰 := by rfl

/-- The family $\Lambda^{\mathrm{gp}}(X)$ of open large groupable covers of $X$. -/
def largeGroupableOpenCovers (X : Type*) [TopologicalSpace X] : Set (Set (Set X)) :=
  {𝒰 | (∀ U ∈ 𝒰, IsOpen U) ∧ IsLargeGroupableCover 𝒰}

theorem largeGroupableOpenCovers_def (X : Type*) [TopologicalSpace X] :
    largeGroupableOpenCovers X = {𝒰 | (∀ U ∈ 𝒰, IsOpen U) ∧ IsLargeGroupableCover 𝒰} := by rfl

@[simp, grind =]
theorem mem_largeGroupableOpenCovers_iff {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)} :
    𝒰 ∈ largeGroupableOpenCovers X ↔ (∀ U ∈ 𝒰, IsOpen U) ∧ IsLargeGroupableCover 𝒰 := by rfl

theorem omegaGroupableOpenCovers_subset_kGroupableOpenCovers (k : ℕ) (X : Type*)
    [TopologicalSpace X] : omegaGroupableOpenCovers X ⊆ kGroupableOpenCovers k X :=
  fun _ h ↦ ⟨h.1, h.2.isKGroupableCover k⟩

theorem omegaGroupableOpenCovers_subset_largeGroupableOpenCovers (X : Type*)
    [TopologicalSpace X] : omegaGroupableOpenCovers X ⊆ largeGroupableOpenCovers X :=
  fun _ h ↦ ⟨h.1, h.2.isLargeGroupableCover⟩

theorem omegaGroupableOpenCovers_subset_omegaOpenCovers (X : Type*) [TopologicalSpace X] :
    omegaGroupableOpenCovers X ⊆ Topology.omegaOpenCovers X :=
  fun _ h ↦ Topology.mem_omegaOpenCovers_iff.mpr ⟨h.1, h.2.isOmegaCover⟩

theorem kGroupableOpenCovers_subset_kOpenCovers (k : ℕ) (X : Type*) [TopologicalSpace X] :
    kGroupableOpenCovers k X ⊆ kOpenCovers k X := fun _ h ↦ ⟨h.1, h.2.isKCover⟩

theorem largeGroupableOpenCovers_subset_largeOpenCovers (X : Type*) [TopologicalSpace X] :
    largeGroupableOpenCovers X ⊆ Topology.largeOpenCovers X :=
  fun _ h ↦ Topology.mem_largeOpenCovers_iff.mpr ⟨h.1, h.2.isLargeCover⟩

theorem kGroupableOpenCovers_one_subset_zero (X : Type*) [TopologicalSpace X] :
    kGroupableOpenCovers 1 X ⊆ kGroupableOpenCovers 0 X := fun _ h ↦ ⟨h.1, h.2.zero_of_one⟩

/-! #### Countable family of finite partitions of $\mathbb{N}$ -/

private lemma exists_disjoint_part_of_finset (P : ℕ → Finset ℕ)
    (hdisj : Pairwise (Disjoint on P)) (hcov : (⋃ n, (P n : Set ℕ)) = Set.univ)
    (F : Finset ℕ) : ∃ n : ℕ, (P n).Nonempty ∧ Disjoint (P n) F := by
  classical
  have hbad_fin : {n : ℕ | ∃ y ∈ F, y ∈ P n}.Finite :=
    (F.finite_toSet.biUnion (t := fun y ↦ {n : ℕ | y ∈ P n}) fun _ _ ↦
      Set.Subsingleton.finite fun _ h₁ _ h₂ ↦ by_contra fun hne ↦
        Finset.disjoint_left.mp (hdisj hne) h₁ h₂).subset
      fun _ ⟨_, hyF, hyP⟩ ↦ Set.mem_biUnion hyF hyP
  let N := (hbad_fin.toFinset.sup id) + 1
  obtain ⟨x, hx⟩ := (Set.infinite_univ.sdiff
    ((Set.finite_lt_nat N).biUnion fun n _ ↦ (P n).finite_toSet)).nonempty
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x : x ∈ ⋃ n, (P n : Set ℕ))
  refine ⟨n, ⟨x, hn⟩, Finset.disjoint_left.mpr fun y hyP hyF ↦ ?_⟩
  have hle : n ≤ hbad_fin.toFinset.sup id :=
    Finset.le_sup (f := id) (hbad_fin.mem_toFinset.mpr ⟨y, hyF, hyP⟩)
  exact hx.2 (Set.mem_iUnion₂.mpr ⟨n, Nat.lt_succ_of_le hle, hn⟩)

/-- For any countable family $\{P_k\}_{k \in \mathbb{N}}$ of partitions of $\mathbb{N}$ into
finite parts, there exists a partition $Q$ of $\mathbb{N}$ into nonempty finite parts that is
eventually coarser than every $P_k$. -/
theorem exists_eventually_coarser_finset_partition (P : ℕ → ℕ → Finset ℕ)
    (hdisj : ∀ k, Pairwise (Disjoint on P k))
    (hcov : ∀ k, (⋃ n, (P k n : Set ℕ)) = Set.univ) :
    ∃ Q : ℕ → Finset ℕ, (∀ m, (Q m).Nonempty) ∧ Pairwise (Disjoint on Q) ∧
      (⋃ m, (Q m : Set ℕ)) = Set.univ ∧
      ∀ k : ℕ, ∀ᶠ m in Filter.atTop, ∃ n : ℕ, (P k n).Nonempty ∧ P k n ⊆ Q m := by
  classical
  have hstep : ∀ (m : ℕ) (prev : ∀ j, j < m → Finset ℕ), ∃ B : Finset ℕ,
      (∀ j (hj : j < m), Disjoint B (prev j hj)) ∧
      (m ∈ B ∨ ∃ j, ∃ hj : j < m, m ∈ prev j hj) ∧
      ∀ k ≤ m, ∃ n : ℕ, (P k n).Nonempty ∧ P k n ⊆ B := fun m prev ↦ by
    let F : Finset ℕ := (Finset.range m).attach.biUnion fun j ↦ prev j.1 (Finset.mem_range.mp j.2)
    choose idx hidx_ne hidx_disj using fun k : Finset.Iic m ↦
      exists_disjoint_part_of_finset (P k.1) (hdisj k.1) (hcov k.1) F
    let base : Finset ℕ := if m ∈ F then ∅ else {m}
    let B : Finset ℕ := base ∪ (Finset.Iic m).attach.biUnion fun k ↦ P k.1 (idx k)
    refine ⟨B, fun j hj ↦ Finset.disjoint_left.mpr fun y hyB hyprev ↦ ?_, ?_, fun k hk ↦
      ⟨idx ⟨k, Finset.mem_Iic.mpr hk⟩, hidx_ne ⟨k, Finset.mem_Iic.mpr hk⟩, fun _ hy ↦
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨⟨k, Finset.mem_Iic.mpr hk⟩, Finset.mem_attach _ _, hy⟩)⟩⟩
    · have hyF : y ∈ F := Finset.mem_biUnion.mpr
        ⟨⟨j, Finset.mem_range.mpr hj⟩, Finset.mem_attach _ _, hyprev⟩
      rcases Finset.mem_union.mp hyB with hyb | hyu
      · dsimp only [base] at hyb; split_ifs at hyb with hm
        · simp at hyb
        · exact hm (Finset.mem_singleton.mp hyb ▸ hyF)
      · obtain ⟨r, _, hyr⟩ := Finset.mem_biUnion.mp hyu
        exact Finset.disjoint_left.mp (hidx_disj r) hyr hyF
    · by_cases hm : m ∈ F
      · right; obtain ⟨⟨j, hj⟩, _, hmj⟩ := Finset.mem_biUnion.mp hm
        exact ⟨j, Finset.mem_range.mp hj, hmj⟩
      · left; exact Finset.mem_union_left _ (by simp [base, hm])
  choose stepFn hstep_disj hstep_mem hstep_sub using hstep
  let Q : ℕ → Finset ℕ := WellFounded.fix Nat.lt_wfRel.wf stepFn
  have hQ_eq : ∀ m, Q m = stepFn m (fun j _ ↦ Q j) := WellFounded.fix_eq Nat.lt_wfRel.wf stepFn
  refine ⟨Q, fun m ↦ ?_, fun a b hab ↦ ?_, Set.eq_univ_iff_forall.mpr fun m ↦ ?_,
    fun k ↦ Filter.eventually_atTop.mpr ⟨k, fun m hm ↦ by
      rw [hQ_eq m]; exact hstep_sub m (fun j _ ↦ Q j) k hm⟩⟩
  · obtain ⟨n, hn_ne, hn_sub⟩ := hstep_sub m (fun j _ ↦ Q j) 0 (Nat.zero_le m)
    exact hn_ne.mono (hQ_eq m ▸ hn_sub)
  · wlog hlt : a < b generalizing a b hab
    · exact (this b a hab.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hab.symm)).symm
    dsimp only [Function.onFun]; rw [hQ_eq b]
    exact (hstep_disj b (fun j _ ↦ Q j) a hlt).symm
  · rcases (hQ_eq m ▸ hstep_mem m (fun j _ ↦ Q j)) with hm | ⟨j, _, hmj⟩
    · exact Set.mem_iUnion.mpr ⟨m, hm⟩
    · exact Set.mem_iUnion.mpr ⟨j, hmj⟩

/-- A cover is $\omega$-groupable if and only if it is $k$-groupable for every
$k \in \mathbb{N}$. -/
theorem isOmegaGroupableCover_iff_forall_isKGroupableCover {𝒰 : Set (Set X)} :
    IsOmegaGroupableCover 𝒰 ↔ ∀ k : ℕ, IsKGroupableCover k 𝒰 := by
  refine ⟨fun h k ↦ h.isKGroupableCover k, fun h ↦ ?_⟩
  classical
  have hp : Topology.IsProperCover 𝒰 := (h 0).1
  obtain ⟨_, P₀, hP₀_ne, hP₀_disj, hP₀_un, _⟩ := h 0
  have hcnt : 𝒰.Countable := hP₀_un ▸ Set.countable_iUnion fun n ↦ (P₀ n).countable_toSet
  have : Infinite 𝒰 := (infinite_of_finset_partition hP₀_ne hP₀_disj hP₀_un).to_subtype
  have : Countable 𝒰 := hcnt.to_subtype
  let e : ℕ ≃ 𝒰 := Classical.choice (nonempty_equiv_of_countable (α := ℕ) (β := 𝒰))
  let val : ℕ → Set X := fun i ↦ (e i : Set X)
  have hval_inj : Function.Injective val := Subtype.val_injective.comp e.injective
  choose Pk _ hPk_disj hPk_un hPk_cov using fun k ↦ (h k).2
  let Pnat : ℕ → ℕ → Finset ℕ := fun k n ↦ (Pk k n).preimage val hval_inj.injOn
  have hPnat_disj : ∀ k, Pairwise (Disjoint on Pnat k) := fun k a b hab ↦
    Finset.disjoint_left.mpr fun i hia hib ↦ Finset.disjoint_left.mp (hPk_disj k hab)
      (Finset.mem_preimage.mp hia) (Finset.mem_preimage.mp hib)
  have hPnat_cov : ∀ k, (⋃ n, (Pnat k n : Set ℕ)) = Set.univ := fun k ↦ by
    ext i; simp only [Set.mem_iUnion, Finset.mem_coe, Pnat, Finset.mem_preimage, Set.mem_univ,
      iff_true]
    exact Set.mem_iUnion.mp (hPk_un k ▸ (e i).2)
  obtain ⟨Qnat, hQnat_ne, hQnat_disj, hQnat_cov, hQnat_coarser⟩ :=
    exists_eventually_coarser_finset_partition Pnat hPnat_disj hPnat_cov
  let Q : ℕ → Finset (Set X) := fun m ↦ (Qnat m).image val
  refine ⟨hp, Q, fun m ↦ (hQnat_ne m).image val, fun a b hab ↦ ?_, ?_, fun A ↦ ?_⟩
  · refine Finset.disjoint_left.mpr fun U hUa hUb ↦ ?_
    obtain ⟨ia, hia, rfl⟩ := Finset.mem_image.mp hUa
    obtain ⟨ib, hib, heq⟩ := Finset.mem_image.mp hUb
    obtain rfl := hval_inj heq
    exact Finset.disjoint_left.mp (hQnat_disj hab) hia hib
  · ext U; simp only [Set.mem_iUnion, Finset.mem_coe, Q, Finset.mem_image]
    refine ⟨by rintro ⟨_, i, _, rfl⟩; exact (e i).2, fun hU ↦ ?_⟩
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hQnat_cov.symm ▸ Set.mem_univ (e.symm ⟨U, hU⟩))
    exact ⟨m, e.symm ⟨U, hU⟩, hm, by simp [val]⟩
  · let k := A.card
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hPk_cov k A rfl)
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (hQnat_coarser k)
    have hall_lt : ∀ᶠ m in Filter.atTop,
        ∀ n ∈ Finset.range N₁, (Pnat k n).Nonempty → ¬ (Pnat k n ⊆ Qnat m) :=
      (Filter.eventually_all_finset (Finset.range N₁)).mpr fun n _ ↦ by
        by_cases hne : (Pnat k n).Nonempty
        · obtain ⟨i₀, hi₀⟩ := hne
          by_cases hex : ∃ m₀, i₀ ∈ Qnat m₀
          · obtain ⟨m₀, hm₀⟩ := hex
            exact Filter.eventually_atTop.mpr ⟨m₀ + 1, fun m hm _ hsub ↦
              Finset.disjoint_left.mp (hQnat_disj (show m₀ ≠ m by omega)) hm₀ (hsub hi₀)⟩
          · push Not at hex; exact Filter.Eventually.of_forall fun m _ hsub ↦ hex m (hsub hi₀)
        · exact Filter.Eventually.of_forall fun _ hne' _ ↦ hne hne'
    refine (hall_lt.and (Filter.eventually_atTop.mpr ⟨M₁, hM₁⟩)).mono fun m ⟨hno_lt, hmM₁⟩ ↦ ?_
    obtain ⟨n, hne, hsub⟩ := hmM₁
    have hn_ge : N₁ ≤ n := by_contra fun hlt ↦
      hno_lt n (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)) hne hsub
    obtain ⟨U, hU, hAU⟩ := hN₁ n hn_ge
    let i := e.symm ⟨U, hPk_un k ▸ Set.mem_iUnion.mpr ⟨n, hU⟩⟩
    have hi_val : val i = U := by simp [val, i]
    exact ⟨U, Finset.mem_image.mpr ⟨i, hsub (by rw [Finset.mem_preimage, hi_val]; exact hU),
      hi_val⟩, hAU⟩

private lemma isKGroupableCover_of_subset_countable_proper {k : ℕ} {𝒱 𝒰 : Set (Set X)}
    (hsub : 𝒱 ⊆ 𝒰) (hk : IsKGroupableCover k 𝒱)
    (hcnt : 𝒰.Countable) (hp : Topology.IsProperCover 𝒰) : IsKGroupableCover k 𝒰 := by
  classical
  obtain ⟨_, P, hne, hdisj, hun, hcov⟩ := hk; subst hun
  by_cases hfin : (𝒰 \ ⋃ n, (P n : Set (Set X))).Finite
  · let D : Finset (Set X) := hfin.toFinset
    let Q : ℕ → Finset (Set X) := fun n ↦ if n = 0 then P 0 ∪ D else P n
    have hD_not_P : ∀ m U, U ∈ D → U ∉ P m := fun m U hUD hUP ↦
      (hfin.mem_toFinset.mp hUD).2 (Set.mem_iUnion.mpr ⟨m, hUP⟩)
    refine ⟨hp, Q, fun n ↦ ?_, fun a b hab ↦ ?_, ?_, fun A hA ↦
        (hcov A hA).mono fun n ⟨U, hU, hAU⟩ ↦ ⟨U, ?_, hAU⟩⟩
    · dsimp only [Q]; split_ifs with hn0
      · subst hn0; exact (hne 0).mono Finset.subset_union_left
      · exact hne n
    · dsimp only [Function.onFun, Q]
      by_cases ha : a = 0 <;> by_cases hb : b = 0
      · exact absurd (ha.trans hb.symm) hab
      · subst ha; simp only [↓reduceIte, hb, Finset.disjoint_union_left]
        exact ⟨hdisj hab, Finset.disjoint_left.mpr fun U hUD hUP ↦ hD_not_P b U hUD hUP⟩
      · subst hb; simp only [↓reduceIte, ha, Finset.disjoint_union_right]
        exact ⟨hdisj hab, Finset.disjoint_right.mpr fun U hUD hUP ↦ hD_not_P a U hUD hUP⟩
      · simp only [ha, hb, ↓reduceIte]; exact hdisj hab
    · ext U; simp only [Set.mem_iUnion, Finset.mem_coe, Q]
      refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hU ↦ ?_⟩
      · split_ifs at hn
        · rcases Finset.mem_union.mp hn with hP | hD
          · exact hsub (Set.mem_iUnion.mpr ⟨0, hP⟩)
          · exact (hfin.mem_toFinset.mp hD).1
        · exact hsub (Set.mem_iUnion.mpr ⟨n, hn⟩)
      · by_cases hUV : U ∈ ⋃ n, (P n : Set (Set X))
        · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hUV
          refine ⟨n, ?_⟩; split_ifs with hn0
          · subst hn0; exact Finset.mem_union_left _ hn
          · exact hn
        · exact ⟨0, by simp [D, hfin.mem_toFinset.mpr ⟨hU, hUV⟩]⟩
    · dsimp only [Q]; split_ifs with hn0
      · subst hn0; exact Finset.mem_union_left _ hU
      · exact hU
  · have hdiff_inf : (𝒰 \ ⋃ n, (P n : Set (Set X))).Infinite := hfin
    have hdiff_cnt : (𝒰 \ ⋃ n, (P n : Set (Set X))).Countable := hcnt.mono Set.sdiff_subset
    have : Infinite {U // U ∈ 𝒰 \ ⋃ n, (P n : Set (Set X))} := hdiff_inf.to_subtype
    have : Countable {U // U ∈ 𝒰 \ ⋃ n, (P n : Set (Set X))} := hdiff_cnt.to_subtype
    let e : ℕ ≃ {U // U ∈ 𝒰 \ ⋃ n, (P n : Set (Set X))} := Classical.choice
      (nonempty_equiv_of_countable (α := ℕ) (β := {U // U ∈ 𝒰 \ ⋃ n, (P n : Set (Set X))}))
    let W : ℕ → Set X := fun n ↦ (e n).1
    have hW_inj : Function.Injective W := Subtype.val_injective.comp e.injective
    let Q : ℕ → Finset (Set X) := fun n ↦ insert (W n) (P n)
    have hW_not_P : ∀ m r, W m ∉ P r := fun m r hmem ↦
      (e m).2.2 (Set.mem_iUnion.mpr ⟨r, hmem⟩)
    refine ⟨hp, Q, fun n ↦ Finset.insert_nonempty (W n) (P n), fun a b hab ↦ ?_, ?_,
        fun A hA ↦ (hcov A hA).mono fun n ⟨U, hU, hAU⟩ ↦ ⟨U, Finset.mem_insert_of_mem hU, hAU⟩⟩
    · dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro U hUa hUb
      simp only [Q, Finset.mem_insert] at hUa hUb
      rcases hUa with rfl | hUa <;> rcases hUb with heq | hUb
      · exact hab (hW_inj heq)
      · exact hW_not_P a b hUb
      · exact hW_not_P b a (heq ▸ hUa)
      · exact Finset.disjoint_left.mp (hdisj hab) hUa hUb
    · ext U; simp only [Set.mem_iUnion, Finset.mem_coe, Q, Finset.mem_insert]
      refine ⟨fun ⟨n, hn⟩ ↦ hn.elim (fun hU ↦ hU ▸ (e n).2.1)
          (fun hP ↦ hsub (Set.mem_iUnion.mpr ⟨n, hP⟩)), fun hU ↦ ?_⟩
      by_cases hUV : U ∈ ⋃ n, (P n : Set (Set X))
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hUV; exact ⟨n, Or.inr hn⟩
      · exact ⟨e.symm ⟨U, hU, hUV⟩, Or.inl (by simp [W])⟩

/-! #### Lemma 3.3 -/

section Lemma33

variable [TopologicalSpace X] {𝒜 : Set (Set (Set X))}

private lemma iUnion_mem_omegaGroupableOpenCovers_of_kGroupableOpenCovers
    {𝒱 : ℕ → Set (Set X)} (h𝒱 : ∀ k, 𝒱 k ∈ kGroupableOpenCovers k X) :
    (⋃ k, 𝒱 k) ∈ omegaGroupableOpenCovers X := by
  have hopen : ∀ U ∈ ⋃ k, 𝒱 k, IsOpen U := fun U hU ↦
    let ⟨k, hk⟩ := Set.mem_iUnion.mp hU; (h𝒱 k).1 U hk
  have hp0 := Topology.isProperCover_iff.mp (h𝒱 0).2.1
  have hp : Topology.IsProperCover (⋃ k, 𝒱 k) := by
    refine Topology.isProperCover_iff.mpr ⟨Set.eq_univ_of_univ_subset
      (hp0.1 ▸ Set.sUnion_mono (Set.subset_iUnion 𝒱 0)), fun huniv ↦ ?_⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp huniv
    exact (Topology.isProperCover_iff.mp (h𝒱 j).2.1).2 hj
  have hcnt : (⋃ k, 𝒱 k).Countable := Set.countable_iUnion fun k ↦ by
    obtain ⟨_, P, _, _, hun, _⟩ := (h𝒱 k).2
    exact hun ▸ Set.countable_iUnion fun n ↦ (P n).countable_toSet
  exact ⟨hopen, isOmegaGroupableCover_iff_forall_isKGroupableCover.mpr fun k ↦
    isKGroupableCover_of_subset_countable_proper (Set.subset_iUnion 𝒱 k) (h𝒱 k).2 hcnt hp⟩

/-- **Lemma 3.3 (`\label{lem:kcov2}`, $S_1$ case)**:
$S_1(\mathcal{A}, \Omega^{\mathrm{gp}}(X)) \iff
\forall k \in \mathbb{N},\; S_1(\mathcal{A}, \mathcal{O}_k^{\mathrm{gp}}(X))$. -/
theorem hasSingleSelection_omegaGroupableOpenCovers_iff_forall_kGroupableOpenCovers :
    Topology.HasSingleSelection 𝒜 (omegaGroupableOpenCovers X) ↔
      ∀ k : ℕ, Topology.HasSingleSelection 𝒜 (kGroupableOpenCovers k X) :=
  hasSingleSelection_iff_forall_of_iUnion
    (fun k ↦ omegaGroupableOpenCovers_subset_kGroupableOpenCovers k X)
    fun _ ↦ iUnion_mem_omegaGroupableOpenCovers_of_kGroupableOpenCovers

/-- **Lemma 3.3 (`\label{lem:kcov2}`, $S_{\mathrm{fin}}$ case)**:
$S_{\mathrm{fin}}(\mathcal{A}, \Omega^{\mathrm{gp}}(X)) \iff
\forall k \in \mathbb{N},\; S_{\mathrm{fin}}(\mathcal{A}, \mathcal{O}_k^{\mathrm{gp}}(X))$. -/
theorem hasFinSelection_omegaGroupableOpenCovers_iff_forall_kGroupableOpenCovers :
    Topology.HasFinSelection 𝒜 (omegaGroupableOpenCovers X) ↔
      ∀ k : ℕ, Topology.HasFinSelection 𝒜 (kGroupableOpenCovers k X) :=
  hasFinSelection_iff_forall_of_iUnion
    (fun k ↦ omegaGroupableOpenCovers_subset_kGroupableOpenCovers k X)
    fun _ ↦ iUnion_mem_omegaGroupableOpenCovers_of_kGroupableOpenCovers

/-- **Lemma 3.3 (`\label{lem:kcov2}`, $U_{\mathrm{fin}}$ case)**:
$U_{\mathrm{fin}}(\mathcal{A}, \Omega^{\mathrm{gp}}(X)) \iff
\forall k \in \mathbb{N},\; U_{\mathrm{fin}}(\mathcal{A}, \mathcal{O}_k^{\mathrm{gp}}(X))$. -/
theorem hasUnionFinSelection_omegaGroupableOpenCovers_iff_forall_kGroupableOpenCovers :
    Topology.HasUnionFinSelection 𝒜 (omegaGroupableOpenCovers X) ↔
      ∀ k : ℕ, Topology.HasUnionFinSelection 𝒜 (kGroupableOpenCovers k X) :=
  hasUnionFinSelection_iff_forall_of_iUnion
    (fun k ↦ omegaGroupableOpenCovers_subset_kGroupableOpenCovers k X)
    fun _ ↦ iUnion_mem_omegaGroupableOpenCovers_of_kGroupableOpenCovers

end Lemma33

end GroupableCovers

/-! ### Non-degenerate witnesses on $\mathbb{N}$ -/

section Witnesses

/-- Non-degenerate witness on $\mathbb{N}$: initial segments
$\{\{m \mid m < n + 1\} \mid n \in \mathbb{N}\}$ form an open $\omega$-groupable cover of
$\mathbb{N}$ with singleton partition parts. -/
theorem exists_mem_omegaGroupableOpenCovers_nat :
    ∃ 𝒰 : Set (Set ℕ), 𝒰 ∈ omegaGroupableOpenCovers ℕ := by
  let U : ℕ → Set ℕ := fun n ↦ Set.Iio (n + 1)
  let 𝒰 : Set (Set ℕ) := Set.range U
  let P : ℕ → Finset (Set ℕ) := fun n ↦ {U n}
  have hcov : ⋃₀ 𝒰 = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦
    Set.mem_sUnion.mpr ⟨U x, ⟨x, rfl⟩, Nat.lt_succ_self x⟩
  have huniv : Set.univ ∉ 𝒰 := fun ⟨n, hn⟩ ↦
    Nat.lt_irrefl (n + 1) (show n + 1 ∈ U n from hn ▸ Set.mem_univ _)
  have hdisj : Pairwise (Disjoint on P) := fun a b hab ↦ by
    dsimp only [Function.onFun, P]; rw [Finset.disjoint_singleton]; intro heq
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm heq.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hab.symm)
    have hmem : a + 1 ∈ U b := by simp [U]; omega
    rw [← heq] at hmem; exact Nat.lt_irrefl (a + 1) hmem
  refine ⟨𝒰, fun _ _ ↦ isOpen_discrete _, Topology.isProperCover_iff.mpr ⟨hcov, huniv⟩, P,
    fun n ↦ Finset.singleton_nonempty (U n), hdisj, by simp [P, 𝒰, Set.iUnion_singleton_eq_range],
    fun A ↦ Filter.eventually_atTop.mpr ⟨A.sup id, fun n hn ↦ ⟨U n, Finset.mem_singleton_self _,
      fun _ hx ↦ Nat.lt_succ_of_le ((Finset.le_sup (f := id) hx).trans hn)⟩⟩⟩

/-- Non-degenerate witness on $\mathbb{N}$ for `IsOmegaGroupableCover`. -/
theorem exists_isOmegaGroupableCover_nat : ∃ 𝒰 : Set (Set ℕ), IsOmegaGroupableCover 𝒰 :=
  let ⟨𝒰, h𝒰⟩ := exists_mem_omegaGroupableOpenCovers_nat
  ⟨𝒰, (mem_omegaGroupableOpenCovers_iff.mp h𝒰).2⟩

/-- Non-degenerate witness on $\mathbb{N}$ for `kGroupableOpenCovers`. -/
theorem exists_mem_kGroupableOpenCovers_nat (k : ℕ) :
    ∃ 𝒰 : Set (Set ℕ), 𝒰 ∈ kGroupableOpenCovers k ℕ :=
  let ⟨𝒰, h𝒰⟩ := exists_mem_omegaGroupableOpenCovers_nat
  ⟨𝒰, omegaGroupableOpenCovers_subset_kGroupableOpenCovers k ℕ h𝒰⟩

/-- Non-degenerate witness on $\mathbb{N}$ for `largeGroupableOpenCovers`. -/
theorem exists_mem_largeGroupableOpenCovers_nat :
    ∃ 𝒰 : Set (Set ℕ), 𝒰 ∈ largeGroupableOpenCovers ℕ :=
  let ⟨𝒰, h𝒰⟩ := exists_mem_omegaGroupableOpenCovers_nat
  ⟨𝒰, omegaGroupableOpenCovers_subset_largeGroupableOpenCovers ℕ h𝒰⟩

/-- Non-degenerate witness on $\mathbb{N}$ for `kOpenCovers`. -/
theorem exists_mem_kOpenCovers_nat (k : ℕ) : ∃ 𝒰 : Set (Set ℕ), 𝒰 ∈ kOpenCovers k ℕ :=
  let ⟨𝒰, h𝒰⟩ := exists_mem_kGroupableOpenCovers_nat k
  ⟨𝒰, kGroupableOpenCovers_subset_kOpenCovers k ℕ h𝒰⟩

/-- Strictness witness on $\mathbb{N}$: the singleton cover $\{\{n\} \mid n \in \mathbb{N}\}$
is a proper open cover that is neither large groupable nor $1$-groupable. -/
theorem not_isLargeGroupableCover_singletons_nat :
    ∃ 𝒰 : Set (Set ℕ), 𝒰 ∈ Topology.properOpenCovers ℕ ∧
      ¬ IsLargeGroupableCover 𝒰 ∧ ¬ IsKGroupableCover 1 𝒰 := by
  let f : ℕ → Set ℕ := fun n ↦ {n}
  let 𝒰 : Set (Set ℕ) := Set.range f
  have hnot : ¬ IsLargeGroupableCover 𝒰 := fun hlg ↦ by
    have hsub : {U ∈ 𝒰 | (0 : ℕ) ∈ U} ⊆ {({0} : Set ℕ)} := by
      rintro _ ⟨⟨n, rfl⟩, h0⟩; simp [f, ← Set.mem_singleton_iff.mp h0]
    exact (Topology.isLargeCover_iff.mp hlg.isLargeCover).2 0
      ((Set.finite_singleton ({0} : Set ℕ)).subset hsub)
  refine ⟨𝒰, Topology.mem_properOpenCovers_iff.mpr ⟨fun _ _ ↦ isOpen_discrete _,
      Topology.isProperCover_iff.mpr ⟨Set.eq_univ_iff_forall.mpr fun x ↦
        Set.mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, rfl⟩, fun ⟨n, hn⟩ ↦ by
          have : n + 1 ∈ f n := hn ▸ Set.mem_univ _; simp [f] at this⟩⟩, hnot,
    fun hk1 ↦ hnot (isKGroupableCover_one_iff_isLargeGroupableCover.mp hk1)⟩

end Witnesses

end Papers.arxiv_2301_13158
