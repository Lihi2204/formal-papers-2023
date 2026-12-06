module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Sun, "Some remarks on selectively
   star-ccc spaces", arXiv:2312.01626 (v1), https://arxiv.org/abs/2312.01626. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Cardinal.Defs
public import PaperLib.Topology.Metrizable.Bing
public import PaperLib.Topology.SelectionPrinciples.StarCovering

import Mathlib.SetTheory.Cardinal.Basic

/-!
# Definitions and Basic Star-Covering Hierarchy for Selectively Star-CCC Spaces

Formalization of the definitions, canonical carrier equivalences, and basic covering hierarchy
from Section 2 of Yuan Sun, "Some remarks on selectively star-ccc spaces" (`arXiv:2312.01626v1`),
built on top of `TopologicalSpace.HasSuslinProperty`, `TopologicalSpace.IsCellularFamily`,
`TopologicalSpace.IsDiscreteCollection`, `Topology.iteratedCoverStar`,
`Topology.IsNStarLindelofSpace`, and `Topology.IsStronglyNStarLindelofSpace`.

## Main declarations

- `Papers.arxiv_2312_01626.hasSuslinProperty_iff_forall_pairwiseDisjoint_countable`: equivalence
  between `TopologicalSpace.HasSuslinProperty` and countability of all pairwise disjoint open
  families.
- `Papers.arxiv_2312_01626.IsDcccSpace`: the discrete countable chain condition (DCCC).
- `Papers.arxiv_2312_01626.IsWeaklyLindelofSpace`,
  `Papers.arxiv_2312_01626.IsWeaklyNStarLindelofSpace`,
  `Papers.arxiv_2312_01626.IsWeaklyStronglyNStarLindelofSpace`,
  `Papers.arxiv_2312_01626.IsWeaklyStarLindelofSpace`,
  `Papers.arxiv_2312_01626.IsWeaklyStronglyStarLindelofSpace`: weakly Lindelöf and weakly
  (strongly) $n$-star-Lindelöf spaces.
- `Papers.arxiv_2312_01626.IsOmegaStarLindelofSpace`,
  `Papers.arxiv_2312_01626.IsStronglyOmegaStarLindelofSpace`,
  `Papers.arxiv_2312_01626.IsWeaklyOmegaStarLindelofSpace`,
  `Papers.arxiv_2312_01626.IsWeaklyStronglyOmegaStarLindelofSpace`: $\omega$-star-Lindelöf
  variants and equivalences `isOmegaStarLindelofSpace_iff_isStronglyOmegaStarLindelofSpace` and
  `isWeaklyOmegaStarLindelofSpace_iff_isWeaklyStronglyOmegaStarLindelofSpace`.
- `Papers.arxiv_2312_01626.IsMaximalCellularFamily`,
  `Papers.arxiv_2312_01626.IsSelectivelyCccSpace`,
  `Papers.arxiv_2312_01626.IsSelectivelyNStarCccSpace`,
  `Papers.arxiv_2312_01626.IsSelectivelyStarCccSpace`,
  `Papers.arxiv_2312_01626.IsSelectivelyOmegaStarCccSpace`: maximal cellular families and
  selectively (iterated / $\omega$-) star-ccc properties.

## Source correspondence

- `main.tex` lines 78–146 (`Section 2. Notation and terminology`,
  `arXiv:2312.01626v1`).

## Formalization Notes

None for the definitions; `IsMaximalCellularFamily` excludes $\emptyset$ (matching Section 4's
$\mathcal{A}_n = \{\{x\} : x \in I(\omega_1) \times I(\omega_1)\}$).
-/

public section

namespace Papers.arxiv_2312_01626

open Set Topology Cardinal

section ChainConditions

/-- A topological space $X$ has the countable chain condition (`TopologicalSpace.HasSuslinProperty`)
if and only if every pairwise disjoint open collection in $X$ is countable. -/
theorem hasSuslinProperty_iff_forall_pairwiseDisjoint_countable {X : Type*} [TopologicalSpace X] :
    TopologicalSpace.HasSuslinProperty X ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → 𝒰.Pairwise Disjoint → 𝒰.Countable := by
  rw [TopologicalSpace.hasSuslinProperty_iff]
  constructor
  · intro hccc 𝒰 hUo hdisj
    let 𝒞 : Set (Set X) := {U ∈ 𝒰 | U.Nonempty}
    have hcell : TopologicalSpace.IsCellularFamily 𝒞 :=
      ⟨fun U hU ↦ ⟨hUo U hU.1, hU.2⟩, hdisj.mono (sep_subset _ _)⟩
    have hcard : #𝒞 ≤ Cardinal.aleph0 :=
      (TopologicalSpace.card_le_cellularity_of_isCellularFamily hcell).trans hccc
    have h𝒞cnt : 𝒞.Countable := Cardinal.mk_le_aleph0_iff.mp hcard
    refine ((h𝒞cnt.insert (∅ : Set X)).mono fun U hU ↦ ?_)
    rcases eq_empty_or_nonempty U with rfl | hne
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨hU, hne⟩
  · intro hall
    rw [TopologicalSpace.cellularity_def]
    refine csSup_le (TopologicalSpace.nonempty_cellularity_set X) ?_
    rintro κ ⟨𝒞, h𝒞, rfl⟩
    exact Cardinal.mk_le_aleph0_iff.mpr (hall 𝒞 (fun U hU ↦ h𝒞.isOpen hU) h𝒞.pairwiseDisjoint)

/-- A topological space $X$ has the **discrete countable chain condition** (DCCC) if every
discrete open collection in $X$ is countable. -/
def IsDcccSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ℬ : Set (Set X), (∀ B ∈ ℬ, IsOpen B) → TopologicalSpace.IsDiscreteCollection ℬ → ℬ.Countable

/-- Definitional equality unfolding `IsDcccSpace`. -/
theorem isDcccSpace_def (X : Type*) [TopologicalSpace X] :
    IsDcccSpace X =
      (∀ ℬ : Set (Set X),
        (∀ B ∈ ℬ, IsOpen B) → TopologicalSpace.IsDiscreteCollection ℬ → ℬ.Countable) := by
  rfl

/-- Unfolding characterization of `IsDcccSpace`. -/
@[simp, grind =]
theorem isDcccSpace_iff {X : Type*} [TopologicalSpace X] :
    IsDcccSpace X ↔
      ∀ ℬ : Set (Set X),
        (∀ B ∈ ℬ, IsOpen B) → TopologicalSpace.IsDiscreteCollection ℬ → ℬ.Countable :=
  Iff.rfl

/-- A topological space satisfies `IsDcccSpace` if and only if every discrete collection of
nonempty open sets is countable. -/
theorem isDcccSpace_iff_nonempty {X : Type*} [TopologicalSpace X] :
    IsDcccSpace X ↔
      ∀ ℬ : Set (Set X), (∀ B ∈ ℬ, IsOpen B ∧ B.Nonempty) →
        TopologicalSpace.IsDiscreteCollection ℬ → ℬ.Countable := by
  constructor
  · intro h ℬ hB hdisc
    exact h ℬ (fun B hBm ↦ (hB B hBm).1) hdisc
  · intro h ℬ hBo hdisc
    let ℬ' : Set (Set X) := {B ∈ ℬ | B.Nonempty}
    have hcnt : ℬ'.Countable :=
      h ℬ' (fun B hB ↦ ⟨hBo B hB.1, hB.2⟩) (hdisc.mono (sep_subset _ _))
    refine (hcnt.insert (∅ : Set X)).mono fun B hB ↦ ?_
    rcases eq_empty_or_nonempty B with rfl | hne
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨hB, hne⟩

/-- Every space with the countable chain condition satisfies the discrete countable chain
condition. -/
theorem hasSuslinProperty_isDcccSpace {X : Type*} [TopologicalSpace X]
    (h : TopologicalSpace.HasSuslinProperty X) : IsDcccSpace X := by
  intro ℬ hBo hdisc
  exact (hasSuslinProperty_iff_forall_pairwiseDisjoint_countable.mp h) ℬ hBo
    hdisc.pairwiseDisjoint

end ChainConditions

section WeakStarLindelof

/-- A space $X$ is **weakly Lindelöf** if every open cover $\mathcal{U}$ of $X$ admits a
countable subfamily $\mathcal{V} \subseteq \mathcal{U}$ with dense union. -/
def IsWeaklyLindelofSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ closure (⋃₀ 𝒱) = Set.univ

/-- Definitional equality unfolding `IsWeaklyLindelofSpace`. -/
theorem isWeaklyLindelofSpace_def (X : Type*) [TopologicalSpace X] :
    IsWeaklyLindelofSpace X =
      (∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover → ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ closure (⋃₀ 𝒱) = Set.univ) := by
  rfl

/-- Unfolding characterization of `IsWeaklyLindelofSpace`. -/
@[simp, grind =]
theorem isWeaklyLindelofSpace_iff {X : Type*} [TopologicalSpace X] :
    IsWeaklyLindelofSpace X ↔
      ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover → ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ closure (⋃₀ 𝒱) = Set.univ :=
  Iff.rfl

/-- A space $X$ is **weakly $n$-star-Lindelöf** if every open cover $\mathcal{U}$ of $X$ admits a
countable subfamily $\mathcal{V} \subseteq \mathcal{U}$ such that
$\overline{\mathrm{St}^n(\bigcup \mathcal{V}, \mathcal{U})} = X$. -/
def IsWeaklyNStarLindelofSpace (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ closure (iteratedCoverStar n (⋃₀ 𝒱) 𝒰) = Set.univ

/-- Definitional equality unfolding `IsWeaklyNStarLindelofSpace`. -/
theorem isWeaklyNStarLindelofSpace_def (n : ℕ) (X : Type*) [TopologicalSpace X] :
    IsWeaklyNStarLindelofSpace n X =
      (∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
        ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ closure (iteratedCoverStar n (⋃₀ 𝒱) 𝒰) = Set.univ) := by
  rfl

/-- Unfolding characterization of `IsWeaklyNStarLindelofSpace`. -/
@[simp, grind =]
theorem isWeaklyNStarLindelofSpace_iff {n : ℕ} {X : Type*} [TopologicalSpace X] :
    IsWeaklyNStarLindelofSpace n X ↔
      ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
        ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ closure (iteratedCoverStar n (⋃₀ 𝒱) 𝒰) = Set.univ :=
  Iff.rfl

/-- A space $X$ is **weakly star-Lindelöf** if it is weakly $1$-star-Lindelöf. -/
abbrev IsWeaklyStarLindelofSpace (X : Type*) [TopologicalSpace X] : Prop :=
  IsWeaklyNStarLindelofSpace 1 X

/-- Weak $0$-star-Lindelöfness coincides with weak Lindelöfness. -/
theorem isWeaklyNStarLindelofSpace_zero_iff {X : Type*} [TopologicalSpace X] :
    IsWeaklyNStarLindelofSpace 0 X ↔ IsWeaklyLindelofSpace X := by
  simp [IsWeaklyNStarLindelofSpace, IsWeaklyLindelofSpace]

/-- A space $X$ is **weakly strongly $n$-star-Lindelöf** if every open cover $\mathcal{U}$ of $X$
admits a countable subset $B \subseteq X$ such that
$\overline{\mathrm{St}^n(B, \mathcal{U})} = X$. -/
def IsWeaklyStronglyNStarLindelofSpace (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
    ∃ B : Set X, B.Countable ∧ closure (iteratedCoverStar n B 𝒰) = Set.univ

/-- Definitional equality unfolding `IsWeaklyStronglyNStarLindelofSpace`. -/
theorem isWeaklyStronglyNStarLindelofSpace_def (n : ℕ) (X : Type*) [TopologicalSpace X] :
    IsWeaklyStronglyNStarLindelofSpace n X =
      (∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
        ∃ B : Set X, B.Countable ∧ closure (iteratedCoverStar n B 𝒰) = Set.univ) := by
  rfl

/-- Unfolding characterization of `IsWeaklyStronglyNStarLindelofSpace`. -/
@[simp, grind =]
theorem isWeaklyStronglyNStarLindelofSpace_iff {n : ℕ} {X : Type*} [TopologicalSpace X] :
    IsWeaklyStronglyNStarLindelofSpace n X ↔
      ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
        ∃ B : Set X, B.Countable ∧ closure (iteratedCoverStar n B 𝒰) = Set.univ :=
  Iff.rfl

/-- A space $X$ is **weakly strongly star-Lindelöf** if it is weakly strongly $1$-star-Lindelöf.
-/
abbrev IsWeaklyStronglyStarLindelofSpace (X : Type*) [TopologicalSpace X] : Prop :=
  IsWeaklyStronglyNStarLindelofSpace 1 X

/-- Every $n$-star-Lindelöf space is weakly $n$-star-Lindelöf. -/
theorem isWeaklyNStarLindelofSpace_of_isNStarLindelofSpace {n : ℕ} {X : Type*} [TopologicalSpace X]
    (h : IsNStarLindelofSpace n X) : IsWeaklyNStarLindelofSpace n X := by
  intro 𝒰 h𝒰
  obtain ⟨𝒱, h𝒱sub, h𝒱cnt, h𝒱cov⟩ := h.exists_countable_subset_iteratedCoverStar 𝒰 h𝒰
  exact ⟨𝒱, h𝒱sub, h𝒱cnt, by rw [h𝒱cov, closure_univ]⟩

/-- Every strongly $n$-star-Lindelöf space is weakly strongly $n$-star-Lindelöf. -/
theorem isWeaklyStronglyNStarLindelofSpace_of_isStronglyNStarLindelofSpace {n : ℕ} {X : Type*}
    [TopologicalSpace X] (h : IsStronglyNStarLindelofSpace n X) :
    IsWeaklyStronglyNStarLindelofSpace n X := by
  intro 𝒰 h𝒰
  obtain ⟨B, hBcnt, hBcov⟩ := h.exists_countable_set_iteratedCoverStar 𝒰 h𝒰
  exact ⟨B, hBcnt, by rw [hBcov, closure_univ]⟩

/-- Every Lindelöf space is weakly Lindelöf. -/
theorem isWeaklyLindelofSpace_of_lindelofSpace {X : Type*} [TopologicalSpace X]
    [LindelofSpace X] : IsWeaklyLindelofSpace X :=
  isWeaklyNStarLindelofSpace_zero_iff.mp
    (isWeaklyNStarLindelofSpace_of_isNStarLindelofSpace
      (isNStarLindelofSpace_zero_iff_lindelofSpace.mpr ‹_›))

/-- Every weakly strongly $n$-star-Lindelöf space is weakly $n$-star-Lindelöf. -/
theorem IsWeaklyStronglyNStarLindelofSpace.isWeaklyNStarLindelofSpace {n : ℕ} {X : Type*}
    [TopologicalSpace X] (h : IsWeaklyStronglyNStarLindelofSpace n X) :
    IsWeaklyNStarLindelofSpace n X := by
  classical
  intro 𝒰 h𝒰
  obtain ⟨B, hBcnt, hBcov⟩ := h 𝒰 h𝒰
  have : Countable B := hBcnt.to_subtype
  choose U hU𝒰 hxU using fun x : B ↦ h𝒰.exists_mem x.1
  refine ⟨range U, by rintro _ ⟨x, rfl⟩; exact hU𝒰 x, countable_range U, ?_⟩
  refine eq_univ_of_univ_subset (hBcov.symm.subset.trans (closure_mono ?_))
  exact iteratedCoverStar_mono_left fun x hx ↦ mem_sUnion.mpr ⟨U ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hxU _⟩

/-- Every weakly $n$-star-Lindelöf space is weakly strongly $(n+1)$-star-Lindelöf. -/
theorem IsWeaklyNStarLindelofSpace.isWeaklyStronglyNStarLindelofSpace_succ {n : ℕ} {X : Type*}
    [TopologicalSpace X] (h : IsWeaklyNStarLindelofSpace n X) :
    IsWeaklyStronglyNStarLindelofSpace (n + 1) X := by
  classical
  intro 𝒰 h𝒰
  obtain ⟨𝒱, h𝒱sub, h𝒱cnt, h𝒱cov⟩ := h 𝒰 h𝒰
  let 𝒱' : Set (Set X) := {V ∈ 𝒱 | V.Nonempty}
  have : Countable 𝒱' := (h𝒱cnt.mono (sep_subset _ _)).to_subtype
  choose f hf using fun V : 𝒱' ↦ V.2.2
  refine ⟨range f, countable_range f, ?_⟩
  refine eq_univ_of_univ_subset (h𝒱cov.symm.subset.trans (closure_mono ?_))
  rw [← iteratedCoverStar_succ_right]
  refine iteratedCoverStar_mono_left fun x hx ↦ ?_
  obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp hx
  exact mem_coverStar_iff.mpr
    ⟨V, h𝒱sub hV, hxV, f ⟨V, hV, x, hxV⟩, hf ⟨V, hV, x, hxV⟩, mem_range_self _⟩

/-- Monotonicity of `IsWeaklyNStarLindelofSpace` in the star iteration count. -/
theorem IsWeaklyNStarLindelofSpace.mono {m n : ℕ} (hmn : m ≤ n) {X : Type*} [TopologicalSpace X]
    (h : IsWeaklyNStarLindelofSpace m X) : IsWeaklyNStarLindelofSpace n X := by
  intro 𝒰 h𝒰
  obtain ⟨𝒱, h𝒱sub, h𝒱cnt, h𝒱cov⟩ := h 𝒰 h𝒰
  refine ⟨𝒱, h𝒱sub, h𝒱cnt, eq_univ_of_univ_subset (h𝒱cov.symm.subset.trans (closure_mono ?_))⟩
  exact iteratedCoverStar_mono_nat_of_sUnion_eq_univ hmn h𝒰.sUnion_eq_univ

/-- Monotonicity of `IsWeaklyStronglyNStarLindelofSpace` in the star iteration count. -/
theorem IsWeaklyStronglyNStarLindelofSpace.mono {m n : ℕ} (hmn : m ≤ n) {X : Type*}
    [TopologicalSpace X] (h : IsWeaklyStronglyNStarLindelofSpace m X) :
    IsWeaklyStronglyNStarLindelofSpace n X := by
  intro 𝒰 h𝒰
  obtain ⟨B, hBcnt, hBcov⟩ := h 𝒰 h𝒰
  refine ⟨B, hBcnt, eq_univ_of_univ_subset (hBcov.symm.subset.trans (closure_mono ?_))⟩
  exact iteratedCoverStar_mono_nat_of_sUnion_eq_univ hmn h𝒰.sUnion_eq_univ

end WeakStarLindelof

section OmegaStarLindelof

/-- A space $X$ is **$\omega$-star-Lindelöf** if for every open cover $\mathcal{U}$ of $X$ there
exist $k \ge 1$ and a countable subfamily $\mathcal{V} \subseteq \mathcal{U}$ such that
$\mathrm{St}^k(\bigcup \mathcal{V}, \mathcal{U}) = X$. -/
def IsOmegaStarLindelofSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
    ∃ k : ℕ, 1 ≤ k ∧ ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ iteratedCoverStar k (⋃₀ 𝒱) 𝒰 = Set.univ

/-- Definitional equality unfolding `IsOmegaStarLindelofSpace`. -/
theorem isOmegaStarLindelofSpace_def (X : Type*) [TopologicalSpace X] :
    IsOmegaStarLindelofSpace X =
      (∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
        ∃ k : ℕ, 1 ≤ k ∧ ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ iteratedCoverStar k (⋃₀ 𝒱) 𝒰 = Set.univ) := by
  rfl

/-- Unfolding characterization of `IsOmegaStarLindelofSpace`. -/
@[simp, grind =]
theorem isOmegaStarLindelofSpace_iff {X : Type*} [TopologicalSpace X] :
    IsOmegaStarLindelofSpace X ↔
      ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
        ∃ k : ℕ, 1 ≤ k ∧ ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ iteratedCoverStar k (⋃₀ 𝒱) 𝒰 = Set.univ :=
  Iff.rfl

/-- A space $X$ is **strongly $\omega$-star-Lindelöf** if for every open cover $\mathcal{U}$ of $X$
there exist $k \ge 1$ and a countable subset $B \subseteq X$ such that
$\mathrm{St}^k(B, \mathcal{U}) = X$. -/
def IsStronglyOmegaStarLindelofSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
    ∃ k : ℕ, 1 ≤ k ∧ ∃ B : Set X, B.Countable ∧ iteratedCoverStar k B 𝒰 = Set.univ

/-- Definitional equality unfolding `IsStronglyOmegaStarLindelofSpace`. -/
theorem isStronglyOmegaStarLindelofSpace_def (X : Type*) [TopologicalSpace X] :
    IsStronglyOmegaStarLindelofSpace X =
      (∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
        ∃ k : ℕ, 1 ≤ k ∧ ∃ B : Set X, B.Countable ∧ iteratedCoverStar k B 𝒰 = Set.univ) := by
  rfl

/-- Unfolding characterization of `IsStronglyOmegaStarLindelofSpace`. -/
@[simp, grind =]
theorem isStronglyOmegaStarLindelofSpace_iff {X : Type*} [TopologicalSpace X] :
    IsStronglyOmegaStarLindelofSpace X ↔
      ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
        ∃ k : ℕ, 1 ≤ k ∧ ∃ B : Set X, B.Countable ∧ iteratedCoverStar k B 𝒰 = Set.univ :=
  Iff.rfl

/-- A space $X$ is **weakly $\omega$-star-Lindelöf** if for every open cover $\mathcal{U}$ of $X$
there exist $k \ge 1$ and a countable subfamily $\mathcal{V} \subseteq \mathcal{U}$ such that
$\overline{\mathrm{St}^k(\bigcup \mathcal{V}, \mathcal{U})} = X$. -/
def IsWeaklyOmegaStarLindelofSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
    ∃ k : ℕ, 1 ≤ k ∧ ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ closure (iteratedCoverStar k (⋃₀ 𝒱) 𝒰) = Set.univ

/-- Definitional equality unfolding `IsWeaklyOmegaStarLindelofSpace`. -/
theorem isWeaklyOmegaStarLindelofSpace_def (X : Type*) [TopologicalSpace X] :
    IsWeaklyOmegaStarLindelofSpace X =
      (∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
        ∃ k : ℕ, 1 ≤ k ∧
          ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ closure (iteratedCoverStar k (⋃₀ 𝒱) 𝒰) = Set.univ) := by
  rfl

/-- Unfolding characterization of `IsWeaklyOmegaStarLindelofSpace`. -/
@[simp, grind =]
theorem isWeaklyOmegaStarLindelofSpace_iff {X : Type*} [TopologicalSpace X] :
    IsWeaklyOmegaStarLindelofSpace X ↔
      ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
        ∃ k : ℕ, 1 ≤ k ∧
          ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ closure (iteratedCoverStar k (⋃₀ 𝒱) 𝒰) = Set.univ :=
  Iff.rfl

/-- A space $X$ is **weakly strongly $\omega$-star-Lindelöf** if for every open cover $\mathcal{U}$
of $X$ there exist $k \ge 1$ and a countable subset $B \subseteq X$ such that
$\overline{\mathrm{St}^k(B, \mathcal{U})} = X$. -/
def IsWeaklyStronglyOmegaStarLindelofSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
    ∃ k : ℕ, 1 ≤ k ∧ ∃ B : Set X, B.Countable ∧ closure (iteratedCoverStar k B 𝒰) = Set.univ

/-- Definitional equality unfolding `IsWeaklyStronglyOmegaStarLindelofSpace`. -/
theorem isWeaklyStronglyOmegaStarLindelofSpace_def (X : Type*) [TopologicalSpace X] :
    IsWeaklyStronglyOmegaStarLindelofSpace X =
      (∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
        ∃ k : ℕ, 1 ≤ k ∧
          ∃ B : Set X, B.Countable ∧ closure (iteratedCoverStar k B 𝒰) = Set.univ) := by
  rfl

/-- Unfolding characterization of `IsWeaklyStronglyOmegaStarLindelofSpace`. -/
@[simp, grind =]
theorem isWeaklyStronglyOmegaStarLindelofSpace_iff {X : Type*} [TopologicalSpace X] :
    IsWeaklyStronglyOmegaStarLindelofSpace X ↔
      ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
        ∃ k : ℕ, 1 ≤ k ∧ ∃ B : Set X, B.Countable ∧ closure (iteratedCoverStar k B 𝒰) = Set.univ :=
  Iff.rfl

/-- A space is $\omega$-star-Lindelöf if and only if it is strongly $\omega$-star-Lindelöf. -/
theorem isOmegaStarLindelofSpace_iff_isStronglyOmegaStarLindelofSpace {X : Type*}
    [TopologicalSpace X] :
    IsOmegaStarLindelofSpace X ↔ IsStronglyOmegaStarLindelofSpace X := by
  classical
  constructor
  · intro h 𝒰 h𝒰
    obtain ⟨k, hk, 𝒱, h𝒱sub, h𝒱cnt, h𝒱cov⟩ := h 𝒰 h𝒰
    let 𝒱' : Set (Set X) := {V ∈ 𝒱 | V.Nonempty}
    have : Countable 𝒱' := (h𝒱cnt.mono (sep_subset _ _)).to_subtype
    choose f hf using fun V : 𝒱' ↦ V.2.2
    refine ⟨k + 1, Nat.le_add_left 1 k, range f, countable_range f, eq_univ_of_univ_subset ?_⟩
    rw [← iteratedCoverStar_succ_right, ← h𝒱cov]
    refine iteratedCoverStar_mono_left fun x hx ↦ ?_
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp hx
    exact mem_coverStar_iff.mpr
      ⟨V, h𝒱sub hV, hxV, f ⟨V, hV, x, hxV⟩, hf ⟨V, hV, x, hxV⟩, mem_range_self _⟩
  · intro h 𝒰 h𝒰
    obtain ⟨k, hk, B, hBcnt, hBcov⟩ := h 𝒰 h𝒰
    have : Countable B := hBcnt.to_subtype
    choose U hU𝒰 hxU using fun x : B ↦ h𝒰.exists_mem x.1
    refine ⟨k, hk, range U, by rintro _ ⟨x, rfl⟩; exact hU𝒰 x, countable_range U,
      eq_univ_of_univ_subset (hBcov.symm.subset.trans (iteratedCoverStar_mono_left fun x hx ↦ ?_))⟩
    exact mem_sUnion.mpr ⟨U ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hxU _⟩

/-- A space is weakly $\omega$-star-Lindelöf if and only if it is weakly strongly
$\omega$-star-Lindelöf. -/
theorem isWeaklyOmegaStarLindelofSpace_iff_isWeaklyStronglyOmegaStarLindelofSpace {X : Type*}
    [TopologicalSpace X] :
    IsWeaklyOmegaStarLindelofSpace X ↔ IsWeaklyStronglyOmegaStarLindelofSpace X := by
  classical
  constructor
  · intro h 𝒰 h𝒰
    obtain ⟨k, hk, 𝒱, h𝒱sub, h𝒱cnt, h𝒱cov⟩ := h 𝒰 h𝒰
    let 𝒱' : Set (Set X) := {V ∈ 𝒱 | V.Nonempty}
    have : Countable 𝒱' := (h𝒱cnt.mono (sep_subset _ _)).to_subtype
    choose f hf using fun V : 𝒱' ↦ V.2.2
    refine ⟨k + 1, Nat.le_add_left 1 k, range f, countable_range f,
      eq_univ_of_univ_subset (h𝒱cov.symm.subset.trans (closure_mono ?_))⟩
    rw [← iteratedCoverStar_succ_right]
    refine iteratedCoverStar_mono_left fun x hx ↦ ?_
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp hx
    exact mem_coverStar_iff.mpr
      ⟨V, h𝒱sub hV, hxV, f ⟨V, hV, x, hxV⟩, hf ⟨V, hV, x, hxV⟩, mem_range_self _⟩
  · intro h 𝒰 h𝒰
    obtain ⟨k, hk, B, hBcnt, hBcov⟩ := h 𝒰 h𝒰
    have : Countable B := hBcnt.to_subtype
    choose U hU𝒰 hxU using fun x : B ↦ h𝒰.exists_mem x.1
    refine ⟨k, hk, range U, by rintro _ ⟨x, rfl⟩; exact hU𝒰 x, countable_range U,
      eq_univ_of_univ_subset (hBcov.symm.subset.trans (closure_mono ?_))⟩
    exact iteratedCoverStar_mono_left fun x hx ↦ mem_sUnion.mpr ⟨U ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hxU _⟩

/-- Every $k$-star-Lindelöf space with $k \ge 1$ is $\omega$-star-Lindelöf. -/
theorem isOmegaStarLindelofSpace_of_isNStarLindelofSpace {k : ℕ} (hk : 1 ≤ k) {X : Type*}
    [TopologicalSpace X] (h : IsNStarLindelofSpace k X) : IsOmegaStarLindelofSpace X :=
  fun 𝒰 h𝒰 ↦ ⟨k, hk, h.exists_countable_subset_iteratedCoverStar 𝒰 h𝒰⟩

/-- Every weakly $k$-star-Lindelöf space with $k \ge 1$ is weakly $\omega$-star-Lindelöf. -/
theorem IsWeaklyNStarLindelofSpace.isWeaklyOmegaStarLindelofSpace {k : ℕ} (hk : 1 ≤ k) {X : Type*}
    [TopologicalSpace X] (h : IsWeaklyNStarLindelofSpace k X) :
    IsWeaklyOmegaStarLindelofSpace X :=
  fun 𝒰 h𝒰 ↦ ⟨k, hk, h 𝒰 h𝒰⟩

/-- Every $\omega$-star-Lindelöf space is weakly $\omega$-star-Lindelöf. -/
theorem IsOmegaStarLindelofSpace.isWeaklyOmegaStarLindelofSpace {X : Type*} [TopologicalSpace X]
    (h : IsOmegaStarLindelofSpace X) : IsWeaklyOmegaStarLindelofSpace X := by
  intro 𝒰 h𝒰
  obtain ⟨k, hk, 𝒱, h𝒱sub, h𝒱cnt, h𝒱cov⟩ := h 𝒰 h𝒰
  exact ⟨k, hk, 𝒱, h𝒱sub, h𝒱cnt, by rw [h𝒱cov, closure_univ]⟩

end OmegaStarLindelof

section SelectivelyStarCcc

/-- A collection $\mathcal{A}$ of subsets of $X$ is a **maximal cellular family** (maximal pairwise
disjoint family of nonempty open sets) if it is maximal with respect to inclusion among
`TopologicalSpace.IsCellularFamily` families. -/
def IsMaximalCellularFamily {X : Type*} [TopologicalSpace X] (𝒜 : Set (Set X)) : Prop :=
  Maximal TopologicalSpace.IsCellularFamily 𝒜

/-- Definitional equality unfolding `IsMaximalCellularFamily`. -/
theorem isMaximalCellularFamily_def {X : Type*} [TopologicalSpace X] (𝒜 : Set (Set X)) :
    IsMaximalCellularFamily 𝒜 = Maximal TopologicalSpace.IsCellularFamily 𝒜 := by
  rfl

/-- A family $\mathcal{A}$ is maximal cellular in $X$ if and only if it is cellular and every
nonempty open subset of $X$ intersects some member of $\mathcal{A}$. -/
@[simp, grind =]
theorem isMaximalCellularFamily_iff {X : Type*} [TopologicalSpace X] {𝒜 : Set (Set X)} :
    IsMaximalCellularFamily 𝒜 ↔
      TopologicalSpace.IsCellularFamily 𝒜 ∧
        ∀ U : Set X, IsOpen U → U.Nonempty → ∃ A ∈ 𝒜, (U ∩ A).Nonempty := by
  constructor
  · intro h
    refine ⟨h.1, fun U hUo hUne ↦ ?_⟩
    by_contra! hdisj
    have hcell : TopologicalSpace.IsCellularFamily (insert U 𝒜) := by
      refine ⟨?_, ?_⟩
      · rintro V (rfl | hV)
        · exact ⟨hUo, hUne⟩
        · exact ⟨h.1.isOpen hV, h.1.nonempty hV⟩
      · rw [pairwise_insert_of_symm]
        refine ⟨h.1.pairwiseDisjoint, fun V hV _ ↦ ?_⟩
        exact disjoint_iff_inter_eq_empty.mpr (hdisj V hV)
    have hle : insert U 𝒜 ≤ 𝒜 := h.le_of_ge hcell (subset_insert U 𝒜)
    have hU𝒜 : U ∈ 𝒜 := hle (mem_insert U 𝒜)
    obtain ⟨x, hxU⟩ := hUne
    have hmem : x ∈ (∅ : Set X) := hdisj U hU𝒜 ▸ ⟨hxU, hxU⟩
    exact hmem.elim
  · rintro ⟨hcell, hhit⟩
    refine ⟨hcell, fun ℬ hℬ h𝒜ℬ B hB ↦ ?_⟩
    obtain ⟨A, hA, x, hxB, hxA⟩ := hhit B (hℬ.isOpen hB) (hℬ.nonempty hB)
    by_contra hBn
    have hBA : B ≠ A := fun heq ↦ hBn (heq ▸ hA)
    exact disjoint_left.mp (hℬ.pairwiseDisjoint hB (h𝒜ℬ hA) hBA) hxB hxA

/-- The union of a maximal cellular family in $X$ is dense in $X$. -/
theorem IsMaximalCellularFamily.dense_sUnion {X : Type*} [TopologicalSpace X] {𝒜 : Set (Set X)}
    (h𝒜 : IsMaximalCellularFamily 𝒜) : Dense (⋃₀ 𝒜) := by
  rw [dense_iff_inter_open]
  intro U hUo hUne
  obtain ⟨A, hA, x, hxU, hxA⟩ := (isMaximalCellularFamily_iff.mp h𝒜).2 U hUo hUne
  exact ⟨x, hxU, mem_sUnion.mpr ⟨A, hA, hxA⟩⟩

/-- A space $X$ is **selectively ccc** if for every sequence $(\mathcal{A}_n)_{n \in \mathbb{N}}$
of maximal cellular families there exist $A_n \in \mathcal{A}_n$ with
$\overline{\bigcup_{n \in \mathbb{N}} A_n} = X$. -/
def IsSelectivelyCccSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒜 : ℕ → Set (Set X), (∀ n, IsMaximalCellularFamily (𝒜 n)) →
    ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ closure (⋃ n, A n) = Set.univ

/-- Definitional equality unfolding `IsSelectivelyCccSpace`. -/
theorem isSelectivelyCccSpace_def (X : Type*) [TopologicalSpace X] :
    IsSelectivelyCccSpace X =
      (∀ 𝒜 : ℕ → Set (Set X), (∀ n, IsMaximalCellularFamily (𝒜 n)) →
        ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ closure (⋃ n, A n) = Set.univ) := by
  rfl

/-- Unfolding characterization of `IsSelectivelyCccSpace`. -/
@[simp, grind =]
theorem isSelectivelyCccSpace_iff {X : Type*} [TopologicalSpace X] :
    IsSelectivelyCccSpace X ↔
      ∀ 𝒜 : ℕ → Set (Set X), (∀ n, IsMaximalCellularFamily (𝒜 n)) →
        ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ closure (⋃ n, A n) = Set.univ :=
  Iff.rfl

/-- A space $X$ is **selectively $k$-star-ccc** if for every open cover $\mathcal{U}$ and
sequence $(\mathcal{A}_n)_{n \in \mathbb{N}}$ of maximal cellular families there exist
$A_n \in \mathcal{A}_n$ such that $\mathrm{St}^k(\bigcup_{n \in \mathbb{N}} A_n, \mathcal{U}) = X$.
-/
def IsSelectivelyNStarCccSpace (k : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover → ∀ 𝒜 : ℕ → Set (Set X),
    (∀ n, IsMaximalCellularFamily (𝒜 n)) →
    ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ iteratedCoverStar k (⋃ n, A n) 𝒰 = Set.univ

/-- Definitional equality unfolding `IsSelectivelyNStarCccSpace`. -/
theorem isSelectivelyNStarCccSpace_def (k : ℕ) (X : Type*) [TopologicalSpace X] :
    IsSelectivelyNStarCccSpace k X =
      (∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover → ∀ 𝒜 : ℕ → Set (Set X),
        (∀ n, IsMaximalCellularFamily (𝒜 n)) →
        ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ iteratedCoverStar k (⋃ n, A n) 𝒰 = Set.univ) := by
  rfl

/-- Unfolding characterization of `IsSelectivelyNStarCccSpace`. -/
@[simp, grind =]
theorem isSelectivelyNStarCccSpace_iff {k : ℕ} {X : Type*} [TopologicalSpace X] :
    IsSelectivelyNStarCccSpace k X ↔
      ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover → ∀ 𝒜 : ℕ → Set (Set X),
        (∀ n, IsMaximalCellularFamily (𝒜 n)) →
        ∃ A : ℕ → Set X, (∀ n, A n ∈ 𝒜 n) ∧ iteratedCoverStar k (⋃ n, A n) 𝒰 = Set.univ :=
  Iff.rfl

/-- A space $X$ is **selectively star-ccc** if it is selectively $1$-star-ccc. -/
abbrev IsSelectivelyStarCccSpace (X : Type*) [TopologicalSpace X] : Prop :=
  IsSelectivelyNStarCccSpace 1 X

/-- A space $X$ is **selectively $\omega$-star-ccc** if for every open cover $\mathcal{U}$ and
sequence $(\mathcal{A}_n)_{n \in \mathbb{N}}$ of maximal cellular families there exist
$A_n \in \mathcal{A}_n$ and $k \ge 1$ such that
$\mathrm{St}^k(\bigcup_{n \in \mathbb{N}} A_n, \mathcal{U}) = X$. -/
def IsSelectivelyOmegaStarCccSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover → ∀ 𝒜 : ℕ → Set (Set X),
    (∀ n, IsMaximalCellularFamily (𝒜 n)) →
    ∃ (A : ℕ → Set X) (k : ℕ),
      1 ≤ k ∧ (∀ n, A n ∈ 𝒜 n) ∧ iteratedCoverStar k (⋃ n, A n) 𝒰 = Set.univ

/-- Definitional equality unfolding `IsSelectivelyOmegaStarCccSpace`. -/
theorem isSelectivelyOmegaStarCccSpace_def (X : Type*) [TopologicalSpace X] :
    IsSelectivelyOmegaStarCccSpace X =
      (∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover → ∀ 𝒜 : ℕ → Set (Set X),
        (∀ n, IsMaximalCellularFamily (𝒜 n)) →
        ∃ (A : ℕ → Set X) (k : ℕ),
          1 ≤ k ∧ (∀ n, A n ∈ 𝒜 n) ∧ iteratedCoverStar k (⋃ n, A n) 𝒰 = Set.univ) := by
  rfl

/-- Unfolding characterization of `IsSelectivelyOmegaStarCccSpace`. -/
@[simp, grind =]
theorem isSelectivelyOmegaStarCccSpace_iff {X : Type*} [TopologicalSpace X] :
    IsSelectivelyOmegaStarCccSpace X ↔
      ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover → ∀ 𝒜 : ℕ → Set (Set X),
        (∀ n, IsMaximalCellularFamily (𝒜 n)) →
        ∃ (A : ℕ → Set X) (k : ℕ),
          1 ≤ k ∧ (∀ n, A n ∈ 𝒜 n) ∧ iteratedCoverStar k (⋃ n, A n) 𝒰 = Set.univ :=
  Iff.rfl

/-- Every selectively ccc space is selectively star-ccc. -/
theorem IsSelectivelyCccSpace.isSelectivelyStarCccSpace {X : Type*} [TopologicalSpace X]
    (h : IsSelectivelyCccSpace X) : IsSelectivelyStarCccSpace X := by
  intro 𝒰 h𝒰 𝒜 h𝒜
  obtain ⟨A, hA, hdense⟩ := h 𝒜 h𝒜
  refine ⟨A, hA, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨U, hU, hxU⟩ := h𝒰.exists_mem x
  have hmem : x ∈ closure (⋃ n, A n) := hdense.symm ▸ mem_univ x
  obtain ⟨y, hyU, hyA⟩ := mem_closure_iff.mp hmem U (h𝒰.isOpen hU) hxU
  rw [iteratedCoverStar_one]
  exact mem_coverStar_iff.mpr ⟨U, hU, hxU, y, hyU, hyA⟩

/-- Monotonicity of `IsSelectivelyNStarCccSpace` in the star iteration count. -/
theorem IsSelectivelyNStarCccSpace.mono {m n : ℕ} (hmn : m ≤ n) {X : Type*} [TopologicalSpace X]
    (h : IsSelectivelyNStarCccSpace m X) : IsSelectivelyNStarCccSpace n X := by
  intro 𝒰 h𝒰 𝒜 h𝒜
  obtain ⟨A, hA, hcov⟩ := h 𝒰 h𝒰 𝒜 h𝒜
  exact ⟨A, hA, eq_univ_of_univ_subset
    (hcov.symm.subset.trans (iteratedCoverStar_mono_nat_of_sUnion_eq_univ hmn h𝒰.sUnion_eq_univ))⟩

/-- Every selectively $k$-star-ccc space with $k \ge 1$ is selectively $\omega$-star-ccc. -/
theorem IsSelectivelyNStarCccSpace.isSelectivelyOmegaStarCccSpace {k : ℕ} (hk : 1 ≤ k) {X : Type*}
    [TopologicalSpace X] (h : IsSelectivelyNStarCccSpace k X) :
    IsSelectivelyOmegaStarCccSpace X := by
  intro 𝒰 h𝒰 𝒜 h𝒜
  obtain ⟨A, hA, hcov⟩ := h 𝒰 h𝒰 𝒜 h𝒜
  exact ⟨A, k, hk, hA, hcov⟩

end SelectivelyStarCcc

end Papers.arxiv_2312_01626
