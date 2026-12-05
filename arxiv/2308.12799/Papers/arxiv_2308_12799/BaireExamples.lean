module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko, "On $\pi$-compatible
   topologies and their special cases", arXiv:2308.12799, https://arxiv.org/abs/2308.12799v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Baire.PiCompatible
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Instances.Rat

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Baire.Lemmas

/-!
# Baire Property Characterizations and Illustrative Topological Spaces

This module formalizes Sections 1 and 2 as well as the counterexamples in Section 3 of
Vitalij A. Chatyrko's paper *"On $\pi$-compatible topologies and their special cases"*
(`arXiv:2308.12799v1`).

All proofs are verified under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2308_12799.baireMeasurableSet_iff_exists_isOpen_sdiff_union`:
  equivalence between `BaireMeasurableSet A` and the representation $A = (O \setminus M) \cup N$
  with $O$ open and $M, N$ meagre.
- `Papers.arxiv_2308_12799.baireMeasurableSet_top_iff`,
  `Papers.arxiv_2308_12799.baireMeasurableSet_bot`,
  `Papers.arxiv_2308_12799.baireMeasurableSet_setOf_ne_pair_of_ne_top`:
  Baire measurable sets in the indiscrete and discrete topologies, and non-triviality for
  nontrivial spaces.
- `Papers.arxiv_2308_12799.countable_isMeagre_iff_subset`,
  `Papers.arxiv_2308_12799.countable_baireMeasurableSet`:
  characterization of meagre sets and universal Baire measurability on countable spaces whose
  points are either nowhere dense or open.
- `Papers.arxiv_2308_12799.rat_isMeagre`,
  `Papers.arxiv_2308_12799.rat_baireMeasurableSet`,
  `Papers.arxiv_2308_12799.evenInts`,
  `Papers.arxiv_2308_12799.khalimskyTopology`,
  `Papers.arxiv_2308_12799.khalimsky_isMeagre_iff`,
  `Papers.arxiv_2308_12799.khalimsky_baireMeasurableSet`:
  applications to $\mathbb{Q}$ with the Euclidean topology and $\mathbb{Z}$ with the Khalimsky
  topology.
- `Papers.arxiv_2308_12799.oddEvenPair`,
  `Papers.arxiv_2308_12799.oddEvenIndex`,
  `Papers.arxiv_2308_12799.oddEvenTopology`,
  `Papers.arxiv_2308_12799.oddEvenTopology_isMeagre_iff`,
  `Papers.arxiv_2308_12799.oddEvenTopology_baireMeasurableSet_iff`,
  `Papers.arxiv_2308_12799.discrete_pnat_baireMeasurableSet_ne_oddEven`:
  the odd-even topology on $\mathbb{N}_+$, where only $\emptyset$ is meagre, Baire measurable
  sets coincide with open sets, and meagre sets agree with the discrete topology without Baire
  measurable sets agreeing.
- `Papers.arxiv_2308_12799.cofiniteTopology_dense_of_infinite`,
  `Papers.arxiv_2308_12799.cofiniteTopology_isMeagre_iff_countable`,
  `Papers.arxiv_2308_12799.cofiniteTopology_baireMeasurableSet_iff_countable`:
  the cofinite topology on an uncountable set $X$, where meagre sets are countable sets and
  sets with the Baire property are countable or cocountable.
- `Papers.arxiv_2308_12799.rat_euclidean_cofinite_same_meagre_and_baire`,
  `Papers.arxiv_2308_12799.rat_euclidean_not_piCompatible_cofinite`:
  the Euclidean and cofinite topologies on $\mathbb{Q}$ share all meagre and Baire measurable
  sets (`Set.univ`), yet fail to be $\pi$-compatible.

## Source correspondence

- Paper: Vitalij A. Chatyrko, *"On $\pi$-compatible topologies and their special cases"*,
  `arXiv:2308.12799v1`.
- Section 1, Baire property formula & remarks:
  `baireMeasurableSet_iff_exists_isOpen_sdiff_union`, `baireMeasurableSet_top_iff`,
  `baireMeasurableSet_top_setOf_eq`, `baireMeasurableSet_bot`,
  `baireMeasurableSet_bot_setOf_eq`, `baireMeasurableSet_setOf_ne_pair_of_ne_top`.
- Section 2, Proposition 2.1: `countable_isMeagre_iff_subset`,
  `countable_meagre_setOf_eq`, `countable_baireMeasurableSet`,
  `countable_not_baireMeasurableSet_eq_empty`.
- Section 2, Corollary 2.2(a): `rat_isMeagre`,
  `rat_baireMeasurableSet`, `rat_meagre_and_baireMeasurableSet_eq_univ`,
  `rat_topologicalSpace_ne_bot`.
- Section 2, Corollary 2.2(b): `evenInts`, `evenInts_def`,
  `mem_evenInts_iff`, `khalimskyTopology`, `khalimskyTopology_def`, `khalimsky_isMeagre_iff`,
  `khalimsky_meagre_setOf_ne_univ`, `khalimsky_baireMeasurableSet`,
  `khalimsky_baireMeasurableSet_setOf_eq_univ`, `khalimskyTopology_ne_bot`.
- Section 2, Example 2.3 & Section 3, Example 3.8:
  `oddEvenPair`, `oddEvenPair_def`, `mem_oddEvenPair_iff`, `oddEvenIndex`,
  `oddEvenIndex_def`, `oddEvenIndex_apply`, `oddEvenTopology`, `oddEvenTopology_def`,
  `oddEvenTopology_eq_induced`, `isOpen_oddEvenTopology_iff`,
  `oddEvenTopology_isNowhereDense_iff`, `oddEvenTopology_isMeagre_iff`,
  `oddEvenTopology_baireMeasurableSet_iff`, `oddEvenTopology_baireMeasurableSet_setOf_ne_univ`,
  `oddEvenTopology_not_baireMeasurableSet_setOf_eq`, `oddEvenTopology_ne_top`,
  `discrete_pnat_nowhereDense_and_meagre_eq_oddEven`,
  `discrete_pnat_baireMeasurableSet_ne_oddEven`.
- Section 2, Example 2.4:
  `cofiniteTopology_dense_of_infinite`, `cofiniteTopology_isMeagre_iff_countable`,
  `cofiniteTopology_baireMeasurableSet_iff_countable`,
  `cofiniteTopology_not_baireMeasurableSet_of_uncountable`,
  `cofiniteTopology_exists_not_baireMeasurableSet`,
  `cofiniteTopology_baireMeasurableSet_setOf_ne_univ`.
- Section 3, Example 3.6:
  `rat_cofinite_isMeagre_and_baireMeasurableSet`,
  `rat_euclidean_cofinite_same_meagre_and_baire`, `rat_euclidean_not_piCompatible_cofinite`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2308_12799

/-! ## Baire Property Representation and Trivial / Discrete Topologies -/

section BaireCharacterization

variable {X : Type*}

/-- A subset `A` of a topological space `X` has the Baire property (`BaireMeasurableSet A`) if
and only if `A = (O \ M) ∪ N` for some open set `O` and meagre sets `M` and `N`. -/
theorem baireMeasurableSet_iff_exists_isOpen_sdiff_union [TopologicalSpace X] (A : Set X) :
    BaireMeasurableSet A ↔
      ∃ O M N : Set X, IsOpen O ∧ IsMeagre M ∧ IsMeagre N ∧ A = (O \ M) ∪ N := by
  constructor
  · intro hA
    obtain ⟨O, hO, hAO⟩ := BaireMeasurableSet.iff_residualEq_isOpen.mp hA
    have hsymm : IsMeagre ((O \ A) ∪ (A \ O)) := by
      have hAO' : {x | x ∈ A ↔ x ∈ O} ∈ residual X := Filter.eventuallyEqSet_iff.mp hAO
      have hcompl : {x | x ∈ A ↔ x ∈ O}ᶜ = (O \ A) ∪ (A \ O) := by
        ext x
        simp only [mem_compl_iff, Set.mem_ofPred_eq, mem_union, Set.mem_sdiff]
        tauto
      change ((O \ A) ∪ (A \ O))ᶜ ∈ residual X
      rwa [← hcompl, compl_compl]
    refine ⟨O, O \ A, A \ O, hO, hsymm.mono subset_union_left, hsymm.mono subset_union_right, ?_⟩
    ext x
    simp only [mem_union, Set.mem_sdiff]
    tauto
  · rintro ⟨O, M, N, hO, hM, hN, rfl⟩
    exact (hO.baireMeasurableSet.diff hM.baireMeasurableSet).union hN.baireMeasurableSet

private lemma isNowhereDense_top_iff {S : Set X} : @IsNowhereDense X ⊤ S ↔ S = ∅ := by
  constructor
  · intro hS
    by_contra hne
    have hSne : S.Nonempty := nonempty_iff_ne_empty.mpr hne
    have hcl : @closure X ⊤ S = Set.univ := by
      have hclosed : IsClosed[⊤] (@closure X ⊤ S) := @isClosed_closure X ⊤ S
      rw [← @isOpen_compl_iff X _ ⊤, @TopologicalSpace.isOpen_top_iff X] at hclosed
      rcases hclosed with h0 | huniv
      · rw [compl_empty_iff] at h0
        exact h0
      · rw [compl_univ_iff] at huniv
        obtain ⟨x, hx⟩ := hSne
        have : x ∈ @closure X ⊤ S := (@subset_closure X ⊤ S) hx
        rw [huniv] at this
        exact False.elim this
    change @interior X ⊤ (@closure X ⊤ S) = ∅ at hS
    rw [hcl, @interior_univ X ⊤] at hS
    obtain ⟨x, hx⟩ := hSne
    have : x ∈ (Set.univ : Set X) := trivial
    rw [hS] at this
    exact this
  · rintro rfl
    exact @isNowhereDense_empty X ⊤

private lemma isMeagre_top_iff {M : Set X} : @IsMeagre X ⊤ M ↔ M = ∅ := by
  constructor
  · intro hM
    rw [@isMeagre_iff_countable_union_isNowhereDense X ⊤] at hM
    obtain ⟨S, hS_nwd, _, hM_sub⟩ := hM
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨T, hTS, hxT⟩ := mem_sUnion.mp (hM_sub hx)
    rw [isNowhereDense_top_iff.mp (hS_nwd T hTS)] at hxT
    exact hxT
  · rintro rfl
    exact @IsMeagre.empty X ⊤

/-- In the indiscrete (trivial) topology `⊤` on `X`, the sets possessing the Baire property are
precisely `∅` and `Set.univ`. -/
theorem baireMeasurableSet_top_iff (A : Set X) :
    @BaireMeasurableSet X ⊤ A ↔ A = ∅ ∨ A = Set.univ := by
  rw [@baireMeasurableSet_iff_exists_isOpen_sdiff_union X ⊤]
  constructor
  · rintro ⟨O, M, N, hO, hM, hN, rfl⟩
    rw [isMeagre_top_iff.mp hM, isMeagre_top_iff.mp hN, sdiff_empty, union_empty]
    rwa [@TopologicalSpace.isOpen_top_iff X] at hO
  · rintro (rfl | rfl)
    · exact ⟨∅, ∅, ∅, @isOpen_empty X ⊤, @IsMeagre.empty X ⊤, @IsMeagre.empty X ⊤, by simp⟩
    · exact ⟨Set.univ, ∅, ∅, @isOpen_univ X ⊤, @IsMeagre.empty X ⊤, @IsMeagre.empty X ⊤, by simp⟩

/-- The collection of Baire measurable subsets of `(X, ⊤)` equals `{∅, Set.univ}`. -/
theorem baireMeasurableSet_top_setOf_eq :
    {A : Set X | @BaireMeasurableSet X ⊤ A} = {∅, Set.univ} := by
  ext A
  simp [baireMeasurableSet_top_iff]

/-- In the discrete topology `⊥` on `X`, every subset of `X` has the Baire property. -/
theorem baireMeasurableSet_bot (A : Set X) : @BaireMeasurableSet X ⊥ A :=
  @IsOpen.baireMeasurableSet X ⊥ A trivial

/-- The collection of Baire measurable subsets of `(X, ⊥)` is all of `Set.univ`. -/
theorem baireMeasurableSet_bot_setOf_eq :
    {A : Set X | @BaireMeasurableSet X ⊥ A} = Set.univ := by
  ext A
  simp [baireMeasurableSet_bot]

/-- No topology `τ` on `X` other than the indiscrete topology `⊤` has `{∅, Set.univ}` as its
family of Baire measurable sets. -/
theorem baireMeasurableSet_setOf_ne_pair_of_ne_top
    {τ : TopologicalSpace X} (hτ : τ ≠ ⊤) :
    {A : Set X | @BaireMeasurableSet X τ A} ≠ {∅, Set.univ} := by
  have hnot_le : ¬(⊤ ≤ τ) := fun hle ↦ hτ (top_unique hle)
  rw [TopologicalSpace.le_def] at hnot_le
  have hex : ∃ O : Set X, IsOpen[τ] O ∧ ¬IsOpen[⊤] O := by
    by_contra hall
    apply hnot_le
    intro O hO
    by_contra hO_top
    exact hall ⟨O, hO, hO_top⟩
  obtain ⟨O, hO_tau, hO_top⟩ := hex
  rw [@TopologicalSpace.isOpen_top_iff X] at hO_top
  intro heq
  have hO_mem : O ∈ {A : Set X | @BaireMeasurableSet X τ A} :=
    @IsOpen.baireMeasurableSet X τ O hO_tau
  rw [heq] at hO_mem
  simp only [mem_insert_iff, mem_singleton_iff] at hO_mem
  exact hO_top hO_mem

end BaireCharacterization

/-! ## Countable Spaces with Nowhere Dense or Open Singletons -/

section CountableSpaces

/-- If `X` is countable and `Y ⊆ X` is such that `{x}` is nowhere dense for every `x ∈ Y` and
open for every `x ∈ Yᶜ`, then the meagre subsets of `X` are precisely the subsets of `Y`. -/
theorem countable_isMeagre_iff_subset {X : Type*} [Countable X] [TopologicalSpace X]
    {Y : Set X} (hY : ∀ x ∈ Y, IsNowhereDense ({x} : Set X))
    (hYc : ∀ x ∈ Yᶜ, IsOpen ({x} : Set X)) (M : Set X) :
    IsMeagre M ↔ M ⊆ Y := by
  constructor
  · intro hM x hxM
    by_contra hxY
    have hsing_meagre : IsMeagre ({x} : Set X) := hM.mono (singleton_subset_iff.mpr hxM)
    have hsing_open : IsOpen ({x} : Set X) := hYc x hxY
    rw [IsMeagre, mem_residual_iff] at hsing_meagre
    obtain ⟨S, hSo, hSd, _, hSsub⟩ := hsing_meagre
    have hx_inter : x ∈ ⋂₀ S := by
      rw [mem_sInter]
      intro T hT
      obtain ⟨y, hyT, hyx⟩ := (hSd T hT).inter_open_nonempty {x} hsing_open ⟨x, rfl⟩
      rw [mem_singleton_iff] at hyT
      rwa [← hyT]
    exact hSsub hx_inter rfl
  · intro hMY
    have heq : M = ⋃ x ∈ M, ({x} : Set X) := by
      ext y
      simp
    rw [heq]
    exact isMeagre_biUnion M.to_countable fun x hxM ↦ (hY x (hMY hxM)).isMeagre

/-- Under the hypotheses of `countable_isMeagre_iff_subset`, the family of meagre sets is
`Set.Iic Y`. -/
theorem countable_meagre_setOf_eq {X : Type*} [Countable X] [TopologicalSpace X]
    {Y : Set X} (hY : ∀ x ∈ Y, IsNowhereDense ({x} : Set X))
    (hYc : ∀ x ∈ Yᶜ, IsOpen ({x} : Set X)) :
    {M : Set X | IsMeagre M} = Set.Iic Y := by
  ext M
  exact countable_isMeagre_iff_subset hY hYc M

/-- If `X` is countable and `Y ⊆ X` is such that `{x}` is nowhere dense for every `x ∈ Y` and
open for every `x ∈ Yᶜ`, then every subset of `X` has the Baire property. -/
theorem countable_baireMeasurableSet {X : Type*} [Countable X] [TopologicalSpace X]
    {Y : Set X} (hY : ∀ x ∈ Y, IsNowhereDense ({x} : Set X))
    (hYc : ∀ x ∈ Yᶜ, IsOpen ({x} : Set X)) (A : Set X) :
    BaireMeasurableSet A := by
  have hA_eq : A = (A \ Y) ∪ (A ∩ Y) := by
    ext x
    simp only [mem_union, Set.mem_sdiff, mem_inter_iff]
    tauto
  have hopen : IsOpen (A \ Y) := by
    have heq : A \ Y = ⋃ x ∈ A \ Y, ({x} : Set X) := by
      ext y
      simp
    rw [heq]
    exact isOpen_biUnion fun x hx ↦ hYc x hx.2
  have hmeagre : IsMeagre (A ∩ Y) :=
    (countable_isMeagre_iff_subset hY hYc (A ∩ Y)).mpr inter_subset_right
  rw [hA_eq]
  exact hopen.baireMeasurableSet.union hmeagre.baireMeasurableSet

/-- Under the hypotheses of `countable_baireMeasurableSet`, no subset of `X` fails to have the
Baire property. -/
theorem countable_not_baireMeasurableSet_eq_empty {X : Type*} [Countable X] [TopologicalSpace X]
    {Y : Set X} (hY : ∀ x ∈ Y, IsNowhereDense ({x} : Set X))
    (hYc : ∀ x ∈ Yᶜ, IsOpen ({x} : Set X)) :
    {A : Set X | ¬BaireMeasurableSet A} = ∅ := by
  ext A
  simp [countable_baireMeasurableSet hY hYc A]

end CountableSpaces

/-! ## Rationals with the Euclidean Topology and Integers with the Khalimsky Topology -/

section RatAndKhalimsky

private lemma rat_singleton_isNowhereDense (q : ℚ) : IsNowhereDense ({q} : Set ℚ) := by
  rw [IsNowhereDense, isClosed_singleton.closure_eq, eq_empty_iff_forall_notMem]
  intro x hx
  have hx_eq : x = q := mem_singleton_iff.mp (interior_subset hx)
  subst hx_eq
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨ε, hε, hball⟩ := hx
  obtain ⟨r, hr_lt, hr_gt⟩ := exists_rat_btwn (sub_lt_self (x : ℝ) hε)
  have hr_mem : r ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Rat.dist_eq, abs_lt]
    constructor <;> linarith
  have hr_eq : r = x := mem_singleton_iff.mp (hball hr_mem)
  subst hr_eq
  linarith

/-- Every subset of `ℚ` with the Euclidean topology is meagre. -/
theorem rat_isMeagre (M : Set ℚ) : IsMeagre M :=
  (countable_isMeagre_iff_subset (Y := Set.univ) (fun q _ ↦ rat_singleton_isNowhereDense q)
    (by simp) M).mpr (subset_univ M)

/-- Every subset of `ℚ` with the Euclidean topology has the Baire property. -/
theorem rat_baireMeasurableSet (A : Set ℚ) : BaireMeasurableSet A :=
  countable_baireMeasurableSet (Y := Set.univ) (fun q _ ↦ rat_singleton_isNowhereDense q)
    (by simp) A

/-- For `ℚ` with the Euclidean topology, both the family of meagre sets and the family of sets
with the Baire property equal `Set.univ`. -/
theorem rat_meagre_and_baireMeasurableSet_eq_univ :
    {M : Set ℚ | IsMeagre M} = Set.univ ∧ {A : Set ℚ | BaireMeasurableSet A} = Set.univ := by
  refine ⟨?_, ?_⟩ <;> ext S <;> simp [rat_isMeagre, rat_baireMeasurableSet]

/-- The Euclidean topology on `ℚ` is distinct from the discrete topology `⊥`. -/
theorem rat_topologicalSpace_ne_bot : (inferInstance : TopologicalSpace ℚ) ≠ ⊥ := by
  intro hbot
  have hopen : IsOpen[(inferInstance : TopologicalSpace ℚ)] ({(0 : ℚ)} : Set ℚ) := by
    rw [hbot]
    trivial
  have hnwd := rat_singleton_isNowhereDense (0 : ℚ)
  rw [IsNowhereDense, isClosed_singleton.closure_eq, hopen.interior_eq] at hnwd
  exact singleton_ne_empty (0 : ℚ) hnwd

/-- The set of even integers. -/
@[expose] def evenInts : Set ℤ :=
  {n : ℤ | Even n}

theorem evenInts_def : evenInts = {n : ℤ | Even n} :=
  rfl

@[simp]
theorem mem_evenInts_iff {n : ℤ} : n ∈ evenInts ↔ Even n :=
  Iff.rfl

/-- The Khalimsky topology on `ℤ`, generated by the intervals `{n - 1, n, n + 1}` for even
integers `n`. -/
@[expose, instance_reducible] def khalimskyTopology : TopologicalSpace ℤ :=
  TopologicalSpace.generateFrom
    {S : Set ℤ | ∃ n ∈ evenInts, S = ({n - 1, n, n + 1} : Set ℤ)}

theorem khalimskyTopology_def :
    khalimskyTopology =
      TopologicalSpace.generateFrom
        {S : Set ℤ | ∃ n ∈ evenInts, S = ({n - 1, n, n + 1} : Set ℤ)} :=
  rfl

private lemma khalimsky_isOpen_triple {n : ℤ} (hn : Even n) :
    IsOpen[khalimskyTopology] ({n - 1, n, n + 1} : Set ℤ) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨n, hn, rfl⟩

private lemma khalimsky_isOpen_singleton_of_odd {m : ℤ} (hm : m ∈ evenIntsᶜ) :
    IsOpen[khalimskyTopology] ({m} : Set ℤ) := by
  have hm_not_even : ¬Even m := hm
  have h1 : Even (m - 1) := by
    rcases Int.even_or_odd m with he | ⟨k, rfl⟩
    · exact False.elim (hm_not_even he)
    · exact ⟨k, by omega⟩
  have h2 : Even (m + 1) := by
    rcases Int.even_or_odd m with he | ⟨k, rfl⟩
    · exact False.elim (hm_not_even he)
    · exact ⟨k + 1, by omega⟩
  have heq : ({m} : Set ℤ) =
      ({(m - 1) - 1, m - 1, (m - 1) + 1} : Set ℤ) ∩
        ({(m + 1) - 1, m + 1, (m + 1) + 1} : Set ℤ) := by
    ext x
    simp only [mem_singleton_iff, mem_inter_iff, mem_insert_iff]
    omega
  rw [heq]
  exact @IsOpen.inter ℤ khalimskyTopology _ _
    (khalimsky_isOpen_triple h1) (khalimsky_isOpen_triple h2)

private lemma khalimsky_succ_mem_of_isOpen {n : ℤ} (hn : Even n) {U : Set ℤ}
    (hU : IsOpen[khalimskyTopology] U) (hnU : n ∈ U) : n + 1 ∈ U := by
  induction hU with
  | basic S hS =>
    obtain ⟨m, hm, rfl⟩ := hS
    simp only [mem_insert_iff, mem_singleton_iff] at hnU ⊢
    obtain ⟨a, ha⟩ := hn
    obtain ⟨b, hb⟩ := hm
    omega
  | univ => trivial
  | inter U₁ U₂ _ _ ih₁ ih₂ => exact ⟨ih₁ hnU.1, ih₂ hnU.2⟩
  | sUnion 𝒮 _ ih =>
    obtain ⟨U, hU𝒮, hnU⟩ := hnU
    exact ⟨U, hU𝒮, ih U hU𝒮 hnU⟩

private lemma khalimsky_singleton_isNowhereDense_of_even {n : ℤ} (hn : n ∈ evenInts) :
    @IsNowhereDense ℤ khalimskyTopology ({n} : Set ℤ) := by
  have hcl : @closure ℤ khalimskyTopology ({n} : Set ℤ) = {n} := by
    apply Subset.antisymm _ (@subset_closure ℤ khalimskyTopology _)
    intro k hk
    by_contra hkn
    rw [mem_singleton_iff] at hkn
    rw [@mem_closure_iff ℤ khalimskyTopology] at hk
    by_cases hk_even : Even k
    · obtain ⟨y, hyU, hyn⟩ := hk {k - 1, k, k + 1} (khalimsky_isOpen_triple hk_even) (by simp)
      simp only [mem_insert_iff, mem_singleton_iff] at hyU hyn
      obtain ⟨a, ha⟩ := hn
      obtain ⟨b, hb⟩ := hk_even
      omega
    · obtain ⟨y, hyU, hyn⟩ := hk {k} (khalimsky_isOpen_singleton_of_odd hk_even) rfl
      simp only [mem_singleton_iff] at hyU hyn
      exact hkn (hyU.symm.trans hyn)
  change @interior ℤ khalimskyTopology (@closure ℤ khalimskyTopology ({n} : Set ℤ)) = ∅
  rw [hcl, eq_empty_iff_forall_notMem]
  intro x hx
  have hopen_int : IsOpen[khalimskyTopology] (@interior ℤ khalimskyTopology ({n} : Set ℤ)) :=
    @isOpen_interior ℤ khalimskyTopology _
  have hx_eq : x = n := mem_singleton_iff.mp ((@interior_subset ℤ khalimskyTopology _) hx)
  subst hx_eq
  have hsucc_mem : x + 1 ∈ ({x} : Set ℤ) :=
    (@interior_subset ℤ khalimskyTopology _) (khalimsky_succ_mem_of_isOpen hn hopen_int hx)
  rw [mem_singleton_iff] at hsucc_mem
  omega

/-- In the Khalimsky topology on `ℤ`, a subset `M` is meagre if and only if `M ⊆ evenInts`. -/
theorem khalimsky_isMeagre_iff (M : Set ℤ) :
    @IsMeagre ℤ khalimskyTopology M ↔ M ⊆ evenInts :=
  @countable_isMeagre_iff_subset ℤ _ khalimskyTopology evenInts
    (fun _ hn ↦ khalimsky_singleton_isNowhereDense_of_even hn)
    (fun _ hm ↦ khalimsky_isOpen_singleton_of_odd hm) M

/-- Not every subset of `ℤ` is meagre in the Khalimsky topology. -/
theorem khalimsky_meagre_setOf_ne_univ :
    {M : Set ℤ | @IsMeagre ℤ khalimskyTopology M} ≠ Set.univ := by
  intro heq
  have hmem : ({(1 : ℤ)} : Set ℤ) ∈ {M : Set ℤ | @IsMeagre ℤ khalimskyTopology M} := by
    rw [heq]
    trivial
  rw [mem_ofPred_eq, khalimsky_isMeagre_iff, singleton_subset_iff] at hmem
  rcases hmem with ⟨k, hk⟩
  omega

/-- Every subset of `ℤ` possesses the Baire property in the Khalimsky topology. -/
theorem khalimsky_baireMeasurableSet (A : Set ℤ) :
    @BaireMeasurableSet ℤ khalimskyTopology A :=
  @countable_baireMeasurableSet ℤ _ khalimskyTopology evenInts
    (fun _ hn ↦ khalimsky_singleton_isNowhereDense_of_even hn)
    (fun _ hm ↦ khalimsky_isOpen_singleton_of_odd hm) A

/-- The family of subsets of `ℤ` with the Baire property in the Khalimsky topology equals
`Set.univ`. -/
theorem khalimsky_baireMeasurableSet_setOf_eq_univ :
    {A : Set ℤ | @BaireMeasurableSet ℤ khalimskyTopology A} = Set.univ := by
  ext A
  simp [khalimsky_baireMeasurableSet]

/-- The Khalimsky topology on `ℤ` is distinct from the discrete topology `⊥`. -/
theorem khalimskyTopology_ne_bot : khalimskyTopology ≠ ⊥ := by
  intro hbot
  have hopen : IsOpen[khalimskyTopology] ({(0 : ℤ)} : Set ℤ) := by
    rw [hbot]
    trivial
  have h1 : (1 : ℤ) ∈ ({(0 : ℤ)} : Set ℤ) :=
    khalimsky_succ_mem_of_isOpen ⟨0, rfl⟩ hopen rfl
  rw [mem_singleton_iff] at h1
  omega

end RatAndKhalimsky

/-! ## The Odd-Even Topology on $\mathbb{N}_+$ -/

section OddEvenTopology

/-- The `k`-th odd-even pair `{2k - 1, 2k}` in `ℕ+` for `k : ℕ+`. -/
@[expose] def oddEvenPair (k : ℕ+) : Set ℕ+ :=
  {(2 * (k : ℕ) - 1).toPNat (by have hk := k.pos; omega),
   (2 * (k : ℕ)).toPNat (by have hk := k.pos; omega)}

theorem oddEvenPair_def (k : ℕ+) :
    oddEvenPair k =
      {(2 * (k : ℕ) - 1).toPNat (by have hk := k.pos; omega),
       (2 * (k : ℕ)).toPNat (by have hk := k.pos; omega)} :=
  rfl

@[simp]
theorem mem_oddEvenPair_iff {k v : ℕ+} :
    v ∈ oddEvenPair k ↔
      v = (2 * (k : ℕ) - 1).toPNat (by have hk := k.pos; omega) ∨
        v = (2 * (k : ℕ)).toPNat (by have hk := k.pos; omega) :=
  Iff.rfl

/-- Map sending `v : ℕ+` to `(v - 1) / 2 : ℕ`, grouping `{2k - 1, 2k}` into fiber `k - 1`. -/
@[expose] def oddEvenIndex (v : ℕ+) : ℕ :=
  ((v : ℕ) - 1) / 2

theorem oddEvenIndex_def : oddEvenIndex = fun v : ℕ+ ↦ ((v : ℕ) - 1) / 2 :=
  rfl

@[simp]
theorem oddEvenIndex_apply (v : ℕ+) : oddEvenIndex v = ((v : ℕ) - 1) / 2 :=
  rfl

private lemma toPNat_val (n : ℕ) (h : 0 < n) : ((n.toPNat h : ℕ+) : ℕ) = n :=
  rfl

private lemma oddEvenPair_eq_preimage (k : ℕ+) :
    oddEvenPair k = oddEvenIndex ⁻¹' {(k : ℕ) - 1} := by
  ext v
  simp only [mem_oddEvenPair_iff, mem_preimage, oddEvenIndex_apply, mem_singleton_iff]
  have hk := k.pos
  have hv := v.pos
  constructor
  · rintro (rfl | rfl) <;> simp only [toPNat_val] <;> omega
  · intro hidx
    by_cases h1 : (v : ℕ) = 2 * (k : ℕ) - 1
    · exact Or.inl (PNat.eq (by simp only [toPNat_val, h1]))
    · right
      apply PNat.eq
      simp only [toPNat_val]
      omega

/-- The odd-even topology on `ℕ+`, generated by the partition `{{2k - 1, 2k} | k : ℕ+}`. -/
@[expose, instance_reducible] def oddEvenTopology : TopologicalSpace ℕ+ :=
  TopologicalSpace.generateFrom (Set.range oddEvenPair)

theorem oddEvenTopology_def :
    oddEvenTopology = TopologicalSpace.generateFrom (Set.range oddEvenPair) :=
  rfl

/-- The odd-even topology on `ℕ+` coincides with the topology induced by `oddEvenIndex` from
the discrete topology `⊥` on `ℕ`. -/
theorem oddEvenTopology_eq_induced :
    oddEvenTopology = TopologicalSpace.induced oddEvenIndex ⊥ := by
  apply le_antisymm
  · intro A hA
    obtain ⟨S, _, rfl⟩ := isOpen_induced_iff.mp hA
    have heq : oddEvenIndex ⁻¹' S = ⋃ m ∈ S, oddEvenPair ((m + 1).toPNat (Nat.succ_pos m)) := by
      ext v
      simp only [mem_preimage, mem_iUnion, oddEvenPair_eq_preimage, mem_singleton_iff,
        toPNat_val, Nat.add_sub_cancel]
      constructor
      · intro hv
        exact ⟨oddEvenIndex v, hv, rfl⟩
      · rintro ⟨m, hmS, rfl⟩
        exact hmS
    rw [heq]
    exact @isOpen_biUnion ℕ+ ℕ oddEvenTopology _ _ fun m _ ↦
      TopologicalSpace.GenerateOpen.basic _ ⟨(m + 1).toPNat (Nat.succ_pos m), rfl⟩
  · rw [oddEvenTopology_def]
    refine le_generateFrom fun U hU ↦ ?_
    obtain ⟨k, rfl⟩ := hU
    rw [oddEvenPair_eq_preimage]
    exact ⟨{(k : ℕ) - 1}, trivial, rfl⟩

/-- A subset of `ℕ+` is open in the odd-even topology if and only if for every `k : ℕ+`,
`2k - 1` belongs to the set if and only if `2k` does. -/
theorem isOpen_oddEvenTopology_iff (A : Set ℕ+) :
    IsOpen[oddEvenTopology] A ↔
      ∀ k : ℕ+,
        ((2 * (k : ℕ) - 1).toPNat (by have hk := k.pos; omega) ∈ A ↔
          (2 * (k : ℕ)).toPNat (by have hk := k.pos; omega) ∈ A) := by
  rw [oddEvenTopology_eq_induced]
  constructor
  · intro hA k
    obtain ⟨S, _, rfl⟩ := isOpen_induced_iff.mp hA
    simp only [mem_preimage, oddEvenIndex_apply, toPNat_val]
    have hk := k.pos
    have hdiv : (2 * (k : ℕ) - 1 - 1) / 2 = (2 * (k : ℕ) - 1) / 2 := by omega
    rw [hdiv]
  · intro hA
    refine ⟨{m : ℕ | (2 * m + 1).toPNat (Nat.succ_pos _) ∈ A}, trivial, ?_⟩
    ext v
    simp only [mem_preimage, oddEvenIndex_apply, mem_ofPred_eq]
    let k : ℕ+ := (((v : ℕ) - 1) / 2 + 1).toPNat (Nat.succ_pos _)
    have hv := v.pos
    have hiff := hA k
    have h1 : (2 * (k : ℕ) - 1).toPNat (by have hk := k.pos; omega) =
        (2 * (((v : ℕ) - 1) / 2) + 1).toPNat (Nat.succ_pos _) := by
      apply PNat.eq
      simp only [toPNat_val, k]
      omega
    rw [h1] at hiff
    by_cases hpar : v = (2 * (((v : ℕ) - 1) / 2) + 1).toPNat (Nat.succ_pos _)
    · rw [← hpar]
    · have h2 : v = (2 * (k : ℕ)).toPNat (by have hk := k.pos; omega) := by
        apply PNat.eq
        have hpar' : (v : ℕ) ≠ 2 * (((v : ℕ) - 1) / 2) + 1 :=
          fun h ↦ hpar (PNat.eq (h.trans (toPNat_val _ _).symm))
        simp only [toPNat_val, k]
        omega
      rw [← h2] at hiff
      exact hiff

private lemma oddEvenPair_isOpen (k : ℕ+) : IsOpen[oddEvenTopology] (oddEvenPair k) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨k, rfl⟩

private lemma oddEvenPair_subset_closure {k : ℕ+} {A : Set ℕ+}
    (hA : (A ∩ oddEvenPair k).Nonempty) :
    oddEvenPair k ⊆ @closure ℕ+ oddEvenTopology A := by
  intro y hy
  rw [@mem_closure_iff ℕ+ oddEvenTopology]
  intro U hU hyU
  obtain ⟨z, hzA, hzk⟩ := hA
  have hzU : z ∈ U := by
    have hpair := (isOpen_oddEvenTopology_iff U).mp hU k
    simp only [mem_oddEvenPair_iff] at hy hzk
    rcases hy with rfl | rfl <;> rcases hzk with rfl | rfl
    · exact hyU
    · exact hpair.mp hyU
    · exact hpair.mpr hyU
    · exact hyU
  exact ⟨z, hzU, hzA⟩

/-- In the odd-even topology on `ℕ+`, the only nowhere dense set is `∅`. -/
theorem oddEvenTopology_isNowhereDense_iff (A : Set ℕ+) :
    @IsNowhereDense ℕ+ oddEvenTopology A ↔ A = ∅ := by
  constructor
  · intro hA
    by_contra hne
    obtain ⟨x, hxA⟩ := nonempty_iff_ne_empty.mpr hne
    let k : ℕ+ := (((x : ℕ) - 1) / 2 + 1).toPNat (Nat.succ_pos _)
    have hxk : x ∈ oddEvenPair k := by
      rw [mem_oddEvenPair_iff]
      have hx := x.pos
      by_cases h1 : (x : ℕ) = 2 * (k : ℕ) - 1
      · exact Or.inl (PNat.eq (h1.trans (toPNat_val _ _).symm))
      · right
        apply PNat.eq
        dsimp only [k] at h1 ⊢
        simp only [toPNat_val] at h1 ⊢
        omega
    have hsub : oddEvenPair k ⊆ @closure ℕ+ oddEvenTopology A :=
      oddEvenPair_subset_closure ⟨x, hxA, hxk⟩
    have hint : oddEvenPair k ⊆ @interior ℕ+ oddEvenTopology (@closure ℕ+ oddEvenTopology A) :=
      @interior_maximal ℕ+ oddEvenTopology _ _ hsub (oddEvenPair_isOpen k)
    change @interior ℕ+ oddEvenTopology (@closure ℕ+ oddEvenTopology A) = ∅ at hA
    rw [hA] at hint
    exact hint hxk
  · rintro rfl
    exact @isNowhereDense_empty ℕ+ oddEvenTopology

/-- In the odd-even topology on `ℕ+`, the only meagre set is `∅`. -/
theorem oddEvenTopology_isMeagre_iff (A : Set ℕ+) :
    @IsMeagre ℕ+ oddEvenTopology A ↔ A = ∅ := by
  constructor
  · intro hA
    rw [@isMeagre_iff_countable_union_isNowhereDense ℕ+ oddEvenTopology] at hA
    obtain ⟨S, hS_nwd, _, hA_sub⟩ := hA
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨T, hTS, hxT⟩ := mem_sUnion.mp (hA_sub hx)
    rw [(oddEvenTopology_isNowhereDense_iff T).mp (hS_nwd T hTS)] at hxT
    exact hxT
  · rintro rfl
    exact @IsMeagre.empty ℕ+ oddEvenTopology

/-- In the odd-even topology on `ℕ+`, a subset possesses the Baire property if and only if it is
open. -/
theorem oddEvenTopology_baireMeasurableSet_iff (A : Set ℕ+) :
    @BaireMeasurableSet ℕ+ oddEvenTopology A ↔ IsOpen[oddEvenTopology] A := by
  rw [@baireMeasurableSet_iff_exists_isOpen_sdiff_union ℕ+ oddEvenTopology]
  constructor
  · rintro ⟨O, M, N, hO, hM, hN, rfl⟩
    rw [(oddEvenTopology_isMeagre_iff M).mp hM, (oddEvenTopology_isMeagre_iff N).mp hN,
      sdiff_empty, union_empty]
    exact hO
  · intro hO
    exact ⟨A, ∅, ∅, hO, @IsMeagre.empty ℕ+ oddEvenTopology, @IsMeagre.empty ℕ+ oddEvenTopology,
      by simp⟩

/-- Not every subset of `ℕ+` has the Baire property in the odd-even topology (for instance,
`{1}` is not open). -/
theorem oddEvenTopology_baireMeasurableSet_setOf_ne_univ :
    {A : Set ℕ+ | @BaireMeasurableSet ℕ+ oddEvenTopology A} ≠ Set.univ := by
  intro heq
  have h1 : ({(1 : ℕ+)} : Set ℕ+) ∈ {A : Set ℕ+ | @BaireMeasurableSet ℕ+ oddEvenTopology A} := by
    rw [heq]
    trivial
  rw [mem_ofPred_eq, oddEvenTopology_baireMeasurableSet_iff, isOpen_oddEvenTopology_iff] at h1
  have hiff := h1 1
  rw [mem_singleton_iff, mem_singleton_iff] at hiff
  have h2eq1 : (2 * ((1 : ℕ+) : ℕ)).toPNat (by decide) = (1 : ℕ+) :=
    hiff.mp (PNat.eq (by decide))
  have hval : ((2 * ((1 : ℕ+) : ℕ)).toPNat (by decide) : ℕ) = ((1 : ℕ+) : ℕ) :=
    congrArg PNat.val h2eq1
  simp only [toPNat_val, PNat.val_ofNat] at hval
  omega

/-- The complement of the Baire measurable sets in `(ℕ+, oddEvenTopology)` consists precisely of
the non-open subsets of `ℕ+`. -/
theorem oddEvenTopology_not_baireMeasurableSet_setOf_eq :
    {A : Set ℕ+ | ¬@BaireMeasurableSet ℕ+ oddEvenTopology A} =
      {A : Set ℕ+ | ¬IsOpen[oddEvenTopology] A} := by
  ext A
  simp [oddEvenTopology_baireMeasurableSet_iff]

/-- The odd-even topology on `ℕ+` is distinct from the indiscrete topology `⊤`. -/
theorem oddEvenTopology_ne_top : oddEvenTopology ≠ ⊤ := by
  intro htop
  have hopen : IsOpen[⊤] (oddEvenPair 1) := by
    rw [← htop]
    exact oddEvenPair_isOpen 1
  rw [@TopologicalSpace.isOpen_top_iff ℕ+] at hopen
  rcases hopen with h0 | huniv
  · have : (1 : ℕ+) ∈ oddEvenPair 1 := Or.inl (PNat.eq (by decide))
    rw [h0] at this
    exact this
  · have h3 : (3 : ℕ+) ∈ oddEvenPair 1 := by
      rw [huniv]
      trivial
    simp only [mem_oddEvenPair_iff] at h3
    rcases h3 with h31 | h32
    · have : (3 : ℕ) = ((2 * ((1 : ℕ+) : ℕ) - 1).toPNat (by decide) : ℕ) :=
        congrArg PNat.val h31
      simp only [toPNat_val, PNat.val_ofNat] at this
      omega
    · have : (3 : ℕ) = ((2 * ((1 : ℕ+) : ℕ)).toPNat (by decide) : ℕ) :=
        congrArg PNat.val h32
      simp only [toPNat_val, PNat.val_ofNat] at this
      omega

/-- On `ℕ+`, the discrete topology `⊥` and the odd-even topology have the exact same families of
nowhere dense sets and meagre sets (`{∅}`). -/
theorem discrete_pnat_nowhereDense_and_meagre_eq_oddEven :
    {A : Set ℕ+ | @IsNowhereDense ℕ+ ⊥ A} = {A : Set ℕ+ | @IsNowhereDense ℕ+ oddEvenTopology A} ∧
      {A : Set ℕ+ | @IsMeagre ℕ+ ⊥ A} = {A : Set ℕ+ | @IsMeagre ℕ+ oddEvenTopology A} := by
  have hbot_nwd : ∀ A : Set ℕ+, @IsNowhereDense ℕ+ ⊥ A ↔ A = ∅ := by
    intro A
    change @interior ℕ+ ⊥ (@closure ℕ+ ⊥ A) = ∅ ↔ A = ∅
    have hclosed : IsClosed[⊥] A := by
      rw [← @isOpen_compl_iff ℕ+ A ⊥]
      trivial
    rw [(@IsClosed.closure_eq ℕ+ ⊥ A hclosed), (@IsOpen.interior_eq ℕ+ ⊥ A trivial)]
  have hbot_meagre : ∀ A : Set ℕ+, @IsMeagre ℕ+ ⊥ A ↔ A = ∅ := by
    intro A
    constructor
    · intro hA
      rw [@isMeagre_iff_countable_union_isNowhereDense ℕ+ ⊥] at hA
      obtain ⟨S, hS, _, hsub⟩ := hA
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨T, hTS, hxT⟩ := mem_sUnion.mp (hsub hx)
      rw [(hbot_nwd T).mp (hS T hTS)] at hxT
      exact hxT
    · rintro rfl
      exact @IsMeagre.empty ℕ+ ⊥
  refine ⟨?_, ?_⟩ <;> ext A <;>
    simp [hbot_nwd, hbot_meagre, oddEvenTopology_isNowhereDense_iff, oddEvenTopology_isMeagre_iff]

/-- Although `⊥` and `oddEvenTopology` on `ℕ+` have the same nowhere dense and meagre sets,
their families of Baire measurable sets differ (`{1}` is Baire measurable in `⊥` but not in
`oddEvenTopology`). -/
theorem discrete_pnat_baireMeasurableSet_ne_oddEven :
    {A : Set ℕ+ | @BaireMeasurableSet ℕ+ oddEvenTopology A} ≠
      {A : Set ℕ+ | @BaireMeasurableSet ℕ+ ⊥ A} := by
  rw [baireMeasurableSet_bot_setOf_eq]
  exact oddEvenTopology_baireMeasurableSet_setOf_ne_univ

end OddEvenTopology

/-! ## The Cofinite Topology on an Uncountable Set -/

section CofiniteUncountable

variable {X : Type*} [Uncountable X]

omit [Uncountable X] in
/-- In the cofinite topology on an uncountable type `X`, every infinite subset is dense. -/
theorem cofiniteTopology_dense_of_infinite (Y : Set (CofiniteTopology X)) (hY : Y.Infinite) :
    Dense Y := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  have hUc : Uᶜ.Finite := CofiniteTopology.isOpen_iff.mp hU hUne
  by_contra hdisj
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty, disjoint_left] at hdisj
  exact hY (hUc.subset fun y hyY hyU ↦ hdisj hyU hyY)

private lemma cofiniteTopology_isNowhereDense_iff_finite (S : Set (CofiniteTopology X)) :
    IsNowhereDense S ↔ S.Finite := by
  constructor
  · intro hS
    by_contra hinf
    have hdense : Dense S := cofiniteTopology_dense_of_infinite S hinf
    change interior (closure S) = ∅ at hS
    rw [hdense.closure_eq, interior_univ] at hS
    have : Nonempty (CofiniteTopology X) :=
      Equiv.nonempty_congr CofiniteTopology.of.symm |>.mp inferInstance
    obtain ⟨x⟩ := this
    have : x ∈ (Set.univ : Set (CofiniteTopology X)) := trivial
    rw [hS] at this
    exact this
  · intro hS
    have hclosed : IsClosed S := CofiniteTopology.isClosed_iff.mpr (Or.inr hS)
    rw [IsNowhereDense, hclosed.closure_eq, eq_empty_iff_forall_notMem]
    intro x hx
    have hopen_int : IsOpen (interior S) := isOpen_interior
    have hcompl_fin : (interior S)ᶜ.Finite := CofiniteTopology.isOpen_iff.mp hopen_int ⟨x, hx⟩
    have huniv_fin : (Set.univ : Set (CofiniteTopology X)).Finite := by
      have huniv : (Set.univ : Set (CofiniteTopology X)) = S ∪ (interior S)ᶜ := by
        ext y
        simp only [mem_univ, mem_union, mem_compl_iff, true_iff]
        by_cases hy : y ∈ interior S
        · exact Or.inl (interior_subset hy)
        · exact Or.inr hy
      rw [huniv]
      exact hS.union hcompl_fin
    have : Finite (CofiniteTopology X) := finite_univ_iff.mp huniv_fin
    have : Countable X :=
      Function.Injective.countable CofiniteTopology.of.injective
    exact (not_countable : ¬Countable X) this

/-- In the cofinite topology on an uncountable type `X`, a subset is meagre if and only if it is
countable. -/
theorem cofiniteTopology_isMeagre_iff_countable (A : Set (CofiniteTopology X)) :
    IsMeagre A ↔ A.Countable := by
  constructor
  · intro hA
    rw [isMeagre_iff_countable_union_isNowhereDense] at hA
    obtain ⟨S, hS_nwd, hS_cnt, hA_sub⟩ := hA
    refine (hS_cnt.sUnion fun T hTS ↦ ?_).mono hA_sub
    exact ((cofiniteTopology_isNowhereDense_iff_finite T).mp (hS_nwd T hTS)).countable
  · intro hA
    have heq : A = ⋃ x ∈ A, ({x} : Set (CofiniteTopology X)) := by
      ext y
      simp
    rw [heq]
    exact isMeagre_biUnion hA fun x _ ↦
      ((cofiniteTopology_isNowhereDense_iff_finite {x}).mpr (finite_singleton x)).isMeagre

/-- In the cofinite topology on an uncountable type `X`, a subset possesses the Baire property if
and only if either the subset or its complement is countable. -/
theorem cofiniteTopology_baireMeasurableSet_iff_countable (A : Set (CofiniteTopology X)) :
    BaireMeasurableSet A ↔ A.Countable ∨ Aᶜ.Countable := by
  rw [baireMeasurableSet_iff_exists_isOpen_sdiff_union]
  constructor
  · rintro ⟨O, M, N, hO, hM, hN, rfl⟩
    rw [cofiniteTopology_isMeagre_iff_countable] at hM hN
    rcases CofiniteTopology.isOpen_iff'.mp hO with rfl | hOc
    · left
      simpa using hN
    · right
      have hsub : ((O \ M) ∪ N)ᶜ ⊆ Oᶜ ∪ M := by
        intro x hx
        simp only [mem_compl_iff, mem_union, Set.mem_sdiff] at hx ⊢
        tauto
      exact (hOc.countable.union hM).mono hsub
  · rintro (hA | hAc)
    · exact ⟨∅, ∅, A, isOpen_empty, IsMeagre.empty,
        (cofiniteTopology_isMeagre_iff_countable A).mpr hA, by simp⟩
    · refine ⟨Set.univ, Aᶜ, ∅, isOpen_univ,
        (cofiniteTopology_isMeagre_iff_countable Aᶜ).mpr hAc, IsMeagre.empty, ?_⟩
      ext x
      simp

/-- Any subset `Y` of `CofiniteTopology X` (with `X` uncountable) such that both `Y` and `Yᶜ` are
uncountable fails to have the Baire property. -/
theorem cofiniteTopology_not_baireMeasurableSet_of_uncountable (Y : Set (CofiniteTopology X))
    (hY : ¬Y.Countable) (hYc : ¬Yᶜ.Countable) : ¬BaireMeasurableSet Y := by
  rw [cofiniteTopology_baireMeasurableSet_iff_countable]
  tauto

/-- When `X` is uncountable, there exists a subset of `CofiniteTopology X` without the Baire
property. -/
theorem cofiniteTopology_exists_not_baireMeasurableSet :
    ∃ Y : Set (CofiniteTopology X), ¬BaireMeasurableSet Y := by
  have hcard : Cardinal.mk (X ⊕ X) = Cardinal.mk X := by
    simp [Cardinal.add_eq_self (Cardinal.aleph0_le_mk X)]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let Y : Set (CofiniteTopology X) := Set.range fun x : X ↦ CofiniteTopology.of (e (Sum.inl x))
  refine ⟨Y, cofiniteTopology_not_baireMeasurableSet_of_uncountable Y ?_ ?_⟩
  · intro hY
    have hinj : Function.Injective (fun x : X ↦ CofiniteTopology.of (e (Sum.inl x))) :=
      CofiniteTopology.of.injective.comp (e.injective.comp Sum.inl_injective)
    have : Countable (Set.range fun x : X ↦ CofiniteTopology.of (e (Sum.inl x))) := hY
    have : Countable X := Countable.of_equiv _ (Equiv.ofInjective _ hinj).symm
    exact (not_countable : ¬Countable X) this
  · intro hYc
    have hinj : Function.Injective (fun x : X ↦ CofiniteTopology.of (e (Sum.inr x))) :=
      CofiniteTopology.of.injective.comp (e.injective.comp Sum.inr_injective)
    have hsub : Set.range (fun x : X ↦ CofiniteTopology.of (e (Sum.inr x))) ⊆ Yᶜ := by
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      have hsum : Sum.inl y = Sum.inr x := e.injective (CofiniteTopology.of.injective hy)
      cases hsum
    have : Countable (Set.range fun x : X ↦ CofiniteTopology.of (e (Sum.inr x))) := hYc.mono hsub
    have : Countable X := Countable.of_equiv _ (Equiv.ofInjective _ hinj).symm
    exact (not_countable : ¬Countable X) this

/-- When `X` is uncountable, the family of Baire measurable subsets of `CofiniteTopology X` is
strictly smaller than `Set.univ`. -/
theorem cofiniteTopology_baireMeasurableSet_setOf_ne_univ :
    {A : Set (CofiniteTopology X) | BaireMeasurableSet A} ≠ Set.univ := by
  obtain ⟨Y, hY⟩ := cofiniteTopology_exists_not_baireMeasurableSet (X := X)
  intro heq
  have hmem : Y ∈ {A : Set (CofiniteTopology X) | BaireMeasurableSet A} := by
    rw [heq]
    trivial
  exact hY hmem

end CofiniteUncountable

/-! ## Euclidean vs. Cofinite Topologies on $\mathbb{Q}$ -/

section RatCofiniteComparison

private lemma rat_cofinite_singleton_isNowhereDense (q : ℚ) :
    @IsNowhereDense ℚ TopologicalSpace.cofinite ({q} : Set ℚ) := by
  have hclosed : IsClosed[TopologicalSpace.cofinite] ({q} : Set ℚ) := by
    rw [← @isOpen_compl_iff ℚ ({q} : Set ℚ) TopologicalSpace.cofinite]
    intro _
    rw [compl_compl]
    exact finite_singleton q
  change @interior ℚ TopologicalSpace.cofinite
      (@closure ℚ TopologicalSpace.cofinite ({q} : Set ℚ)) = ∅
  rw [@IsClosed.closure_eq ℚ TopologicalSpace.cofinite ({q} : Set ℚ) hclosed,
    eq_empty_iff_forall_notMem]
  intro x hx
  have hopen_int : IsOpen[TopologicalSpace.cofinite]
      (@interior ℚ TopologicalSpace.cofinite ({q} : Set ℚ)) :=
    @isOpen_interior ℚ TopologicalSpace.cofinite _
  have hfin_compl : ((@interior ℚ TopologicalSpace.cofinite ({q} : Set ℚ))ᶜ).Finite :=
    hopen_int ⟨x, hx⟩
  have hsub : (@interior ℚ TopologicalSpace.cofinite ({q} : Set ℚ)) ⊆ {q} :=
    @interior_subset ℚ TopologicalSpace.cofinite _
  have huniv_fin : (Set.univ : Set ℚ).Finite := by
    have huniv : (Set.univ : Set ℚ) =
        {q} ∪ (@interior ℚ TopologicalSpace.cofinite ({q} : Set ℚ))ᶜ := by
      ext y
      simp only [mem_univ, mem_union, mem_singleton_iff, mem_compl_iff, true_iff]
      by_cases hy : y ∈ @interior ℚ TopologicalSpace.cofinite ({q} : Set ℚ)
      · exact Or.inl (mem_singleton_iff.mp (hsub hy))
      · exact Or.inr hy
    rw [huniv]
    exact (finite_singleton q).union hfin_compl
  exact Infinite.not_finite (finite_univ_iff.mp huniv_fin)

/-- Every subset of `ℚ` is meagre and possesses the Baire property in the cofinite topology on
`ℚ`. -/
theorem rat_cofinite_isMeagre_and_baireMeasurableSet :
    (∀ M : Set ℚ, @IsMeagre ℚ TopologicalSpace.cofinite M) ∧
      (∀ A : Set ℚ, @BaireMeasurableSet ℚ TopologicalSpace.cofinite A) := by
  refine ⟨fun M ↦ ?_, fun A ↦ ?_⟩
  · exact (@countable_isMeagre_iff_subset ℚ _ TopologicalSpace.cofinite Set.univ
      (fun q _ ↦ rat_cofinite_singleton_isNowhereDense q) (by simp) M).mpr (subset_univ M)
  · exact @countable_baireMeasurableSet ℚ _ TopologicalSpace.cofinite Set.univ
      (fun q _ ↦ rat_cofinite_singleton_isNowhereDense q) (by simp) A

/-- On `ℚ`, the Euclidean topology and the cofinite topology have the exact same families of
meagre sets (`Set.univ`) and sets with the Baire property (`Set.univ`). -/
theorem rat_euclidean_cofinite_same_meagre_and_baire :
    ({M : Set ℚ | @IsMeagre ℚ inferInstance M} =
        {M : Set ℚ | @IsMeagre ℚ TopologicalSpace.cofinite M} ∧
      {M : Set ℚ | @IsMeagre ℚ inferInstance M} = Set.univ) ∧
    ({A : Set ℚ | @BaireMeasurableSet ℚ inferInstance A} =
        {A : Set ℚ | @BaireMeasurableSet ℚ TopologicalSpace.cofinite A} ∧
      {A : Set ℚ | @BaireMeasurableSet ℚ inferInstance A} = Set.univ) := by
  obtain ⟨hcof_m, hcof_b⟩ := rat_cofinite_isMeagre_and_baireMeasurableSet
  have hcof_m_univ : {M : Set ℚ | @IsMeagre ℚ TopologicalSpace.cofinite M} = Set.univ := by
    ext M
    simp [hcof_m]
  have hcof_b_univ :
      {A : Set ℚ | @BaireMeasurableSet ℚ TopologicalSpace.cofinite A} = Set.univ := by
    ext A
    simp [hcof_b]
  obtain ⟨heuc_m_univ, heuc_b_univ⟩ := rat_meagre_and_baireMeasurableSet_eq_univ
  exact ⟨⟨heuc_m_univ.trans hcof_m_univ.symm, heuc_m_univ⟩,
    ⟨heuc_b_univ.trans hcof_b_univ.symm, heuc_b_univ⟩⟩

/-- Despite having identical meagre and Baire measurable sets, the Euclidean topology and the
cofinite topology on `ℚ` are not $\pi$-compatible. -/
theorem rat_euclidean_not_piCompatible_cofinite :
    ¬TopologicalSpace.PiCompatible
      (inferInstance : TopologicalSpace ℚ) TopologicalSpace.cofinite := by
  intro hcompat
  obtain ⟨V, hV_open, hV_ne, hV_sub⟩ :=
    hcompat.2 (Set.Ioo (0 : ℚ) 1) isOpen_Ioo ⟨(1 / 2 : ℚ), by norm_num, by norm_num⟩
  have hVc_fin : Vᶜ.Finite := hV_open hV_ne
  have hIic_sub : Set.Iic (0 : ℚ) ⊆ Vᶜ := by
    intro q hq hqV
    have hq_pos : (0 : ℚ) < q := (hV_sub hqV).1
    exact not_lt_of_ge hq hq_pos
  have hIic_fin : (Set.Iic (0 : ℚ)).Finite := hVc_fin.subset hIic_sub
  have hIic_inf : (Set.Iic (0 : ℚ)).Infinite :=
    Set.infinite_of_injective_forall_mem
      (fun a b hab ↦ Nat.cast_injective (neg_inj.mp hab))
      (fun n ↦ by simp)
  exact hIic_fin.not_infinite hIic_inf

end RatCofiniteComparison

end Papers.arxiv_2308_12799
