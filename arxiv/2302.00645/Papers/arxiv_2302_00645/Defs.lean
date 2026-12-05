module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Waldron, "A combinatorial proof of a
   partition perimeter inequality", arXiv:2302.00645, https://arxiv.org/abs/2302.00645. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.GlaisherBijection
public import PaperLib.Combinatorics.Enumerative.PartitionPerimeter.Basic
public import PaperLib.Combinatorics.Enumerative.PartitionPerimeter.Bijection
public import PaperLib.Combinatorics.Enumerative.PartitionPerimeter.Enumeration
public import Mathlib.Data.Nat.ModEq

/-!
# Core Definitions and Conjugation Duality for Waldron (2023)

This module defines the restricted fixed-perimeter partition families, gap predicates, modular
diagrams, and `m`-regularity condition (`*`) used in Hunter Waldron's *A Combinatorial Proof of a
Partition Perimeter Inequality* (`arXiv:2302.00645`), and establishes the conjugation duality
linking part multiplicities to adjacent gaps and smallest parts.

## Main declarations

- `perimRestrictedParts`, `perimCountRestricted`, `perimOddParts`, `perimDistinctParts`,
  `perimModEqOne`: fixed-perimeter partition families (`h_m(n)`, `g_m(n)`, odd/distinct, and
  congruence-`1` modulo `m + 1`).
- `HasMinGap`, `HasMaxGap`, `HasMaxGapAndSmallestLt`, `perimMinGap`, `perimMaxGapAndSmallestLt`:
  adjacent-gap conditions on sorted partitions of fixed perimeter.
- `count_conjugate_parts_eq_rowLen_sub`: exact conjugation multiplicity formula
  `p.conjugate.parts.count j = (ofPartition p).rowLen (j - 1) - (ofPartition p).rowLen j`
  for `1 ≤ j`.
- `countRestricted_conjugate_iff`: conjugation equivalence between part multiplicities `< m`
  and adjacent gaps `< m` together with smallest part `< m`.
- `modularDiagramRow`, `modularDiagram`: the `m`-modular diagram of a composition.
- `IsMRegular`, `isMRegular_iff_toPartition_not_dvd`: condition `(*)`
  characterizing compositions whose image under `π` has no parts divisible by `m`.
- `euler_partition_theorem`, `glaisher_partition_theorem`: Euler's and Glaisher's classical
  size-based partition theorems restated via `GlaisherBijection`.

## Source correspondence

- `draft.tex:53-56, 81-85`: `euler_partition_theorem`,
  `glaisher_partition_theorem`.
- `draft.tex:87-89, 104-109`: `perimRestrictedParts` (`h_m(n)`),
  `perimCountRestricted` (`g_m(n)`), `perimModEqOne`, `perimMinGap`.
- `draft.tex:267-320`: `modularDiagramRow`, `modularDiagram`,
  `modularDiagram_figure2_witness` (Figure 2), `conjugate_figure3_witness` (Figure 3).
- `draft.tex:540-557`: `IsMRegular`,
  `isMRegular_iff_toPartition_not_dvd`, `perimMaxGapAndSmallestLt`,
  `countRestricted_conjugate_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00645

open scoped Finset

/-! ### Classical Size-Based Partition Theorems (Introduction) -/

/-- **Euler's partition theorem** (`draft.tex:53-56`): for all `n : ℕ` (in particular `n ≥ 1`),
there are as many partitions of `n` with odd parts as partitions of `n` with distinct parts. -/
theorem euler_partition_theorem (n : ℕ) :
    #(Nat.Partition.odds n) = #(Nat.Partition.distincts n) :=
  Nat.Partition.card_odds_eq_card_distincts_bijective n

/-- **Glaisher's partition theorem** (`draft.tex:81-85`): for all `m ≥ 2` and `n : ℕ` (in
particular `n ≥ 1`), there are as many partitions of `n` with parts not divisible by `m` as
partitions of `n` with each part repeating fewer than `m` times. -/
theorem glaisher_partition_theorem (m n : ℕ) (hm : 2 ≤ m) :
    #(Nat.Partition.restricted n (¬ m ∣ ·)) = #(Nat.Partition.countRestricted n m) :=
  Nat.Partition.card_restricted_eq_card_countRestricted_bijective n hm

/-! ### Fixed-Perimeter Partition Families -/

/-- The finite set `h_m(n)` of integer partitions with perimeter `n` whose parts are all not
congruent to `0` modulo `m` (i.e. `¬ m ∣ x`). -/
def perimRestrictedParts (n m : ℕ) : Finset (Σ k : ℕ, Nat.Partition k) :=
  (Nat.Partition.perimeterFinset n).filter fun p ↦ ∀ x ∈ p.2.parts, ¬ m ∣ x

/-- Definitional unfolding of `perimRestrictedParts`. -/
theorem perimRestrictedParts_def (n m : ℕ) :
    perimRestrictedParts n m =
      (Nat.Partition.perimeterFinset n).filter fun p ↦ ∀ x ∈ p.2.parts, ¬ m ∣ x := by
  rfl

@[simp]
theorem mem_perimRestrictedParts {n m : ℕ} {p : Σ k : ℕ, Nat.Partition k} :
    p ∈ perimRestrictedParts n m ↔ p.2.perimeter = n ∧ ∀ x ∈ p.2.parts, ¬ m ∣ x := by
  simp [perimRestrictedParts_def]

/-- The finite set `g_m(n)` of integer partitions with perimeter `n` in which every part repeats
strictly fewer than `m` times. -/
def perimCountRestricted (n m : ℕ) : Finset (Σ k : ℕ, Nat.Partition k) :=
  (Nat.Partition.perimeterFinset n).filter fun p ↦ ∀ x ∈ p.2.parts, p.2.parts.count x < m

/-- Definitional unfolding of `perimCountRestricted`. -/
theorem perimCountRestricted_def (n m : ℕ) :
    perimCountRestricted n m =
      (Nat.Partition.perimeterFinset n).filter fun p ↦ ∀ x ∈ p.2.parts, p.2.parts.count x < m := by
  rfl

@[simp]
theorem mem_perimCountRestricted {n m : ℕ} {p : Σ k : ℕ, Nat.Partition k} :
    p ∈ perimCountRestricted n m ↔
      p.2.perimeter = n ∧ ∀ x ∈ p.2.parts, p.2.parts.count x < m := by
  simp [perimCountRestricted_def]

/-- Characterization of `perimCountRestricted` checking multiplicity on all `x : ℕ`. -/
theorem mem_perimCountRestricted_forall {n m : ℕ} (hm : 0 < m)
    {p : Σ k : ℕ, Nat.Partition k} :
    p ∈ perimCountRestricted n m ↔ p.2.perimeter = n ∧ ∀ x : ℕ, p.2.parts.count x < m := by
  rw [mem_perimCountRestricted]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x _ ↦ h x⟩
  by_cases hx : x ∈ p.2.parts
  · exact h x hx
  · rw [Multiset.count_eq_zero.mpr hx]
    exact hm

/-- The finite set of partitions with perimeter `n` and all parts odd. -/
def perimOddParts (n : ℕ) : Finset (Σ k : ℕ, Nat.Partition k) :=
  (Nat.Partition.perimeterFinset n).filter fun p ↦ ∀ x ∈ p.2.parts, Odd x

/-- Definitional unfolding of `perimOddParts`. -/
theorem perimOddParts_def (n : ℕ) :
    perimOddParts n =
      (Nat.Partition.perimeterFinset n).filter fun p ↦ ∀ x ∈ p.2.parts, Odd x := by
  rfl

@[simp]
theorem mem_perimOddParts {n : ℕ} {p : Σ k : ℕ, Nat.Partition k} :
    p ∈ perimOddParts n ↔ p.2.perimeter = n ∧ ∀ x ∈ p.2.parts, Odd x := by
  simp [perimOddParts_def]

/-- At `m = 2`, `perimRestrictedParts n 2` equals `perimOddParts n`. -/
theorem perimRestrictedParts_two_eq_perimOddParts (n : ℕ) :
    perimRestrictedParts n 2 = perimOddParts n := by
  ext p
  simp [Nat.odd_iff, Nat.dvd_iff_mod_eq_zero]

/-- The finite set of partitions with perimeter `n` and distinct parts (`parts.Nodup`). -/
def perimDistinctParts (n : ℕ) : Finset (Σ k : ℕ, Nat.Partition k) :=
  (Nat.Partition.perimeterFinset n).filter fun p ↦ p.2.parts.Nodup

/-- Definitional unfolding of `perimDistinctParts`. -/
theorem perimDistinctParts_def (n : ℕ) :
    perimDistinctParts n =
      (Nat.Partition.perimeterFinset n).filter fun p ↦ p.2.parts.Nodup := by
  rfl

@[simp]
theorem mem_perimDistinctParts {n : ℕ} {p : Σ k : ℕ, Nat.Partition k} :
    p ∈ perimDistinctParts n ↔ p.2.perimeter = n ∧ p.2.parts.Nodup := by
  simp [perimDistinctParts_def]

/-- At `m = 2`, `perimCountRestricted n 2` equals `perimDistinctParts n`. -/
theorem perimCountRestricted_two_eq_perimDistinctParts (n : ℕ) :
    perimCountRestricted n 2 = perimDistinctParts n := by
  ext p
  simp only [mem_perimCountRestricted, mem_perimDistinctParts, Multiset.nodup_iff_count_le_one]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x _ ↦ Nat.lt_succ_of_le (h x)⟩
  by_cases hx : x ∈ p.2.parts
  · exact Nat.lt_succ_iff.mp (h x hx)
  · simp [Multiset.count_eq_zero.mpr hx]

/-- The finite set of partitions with perimeter `n` and all parts `≡ 1 [MOD m + 1]`. -/
def perimModEqOne (n m : ℕ) : Finset (Σ k : ℕ, Nat.Partition k) :=
  (Nat.Partition.perimeterFinset n).filter fun p ↦ ∀ x ∈ p.2.parts, x ≡ 1 [MOD m + 1]

/-- Definitional unfolding of `perimModEqOne`. -/
theorem perimModEqOne_def (n m : ℕ) :
    perimModEqOne n m =
      (Nat.Partition.perimeterFinset n).filter fun p ↦ ∀ x ∈ p.2.parts, x ≡ 1 [MOD m + 1] := by
  rfl

@[simp]
theorem mem_perimModEqOne {n m : ℕ} {p : Σ k : ℕ, Nat.Partition k} :
    p ∈ perimModEqOne n m ↔ p.2.perimeter = n ∧ ∀ x ∈ p.2.parts, x ≡ 1 [MOD m + 1] := by
  simp [perimModEqOne_def]

/-! ### Adjacent-Gap Predicates on Sorted Partitions -/

/-- A partition `p` satisfies `HasMinGap m p` if every adjacent gap between its weakly
decreasingly sorted parts is at least `m`. -/
def HasMinGap (m : ℕ) (p : Σ k : ℕ, Nat.Partition k) : Prop :=
  ∀ i (hi : i + 1 < (p.2.parts.sort (· ≥ ·)).length),
    m ≤ (p.2.parts.sort (· ≥ ·))[i]'(Nat.lt_of_succ_lt hi) -
      (p.2.parts.sort (· ≥ ·))[i + 1]'hi

/-- Definitional unfolding of `HasMinGap`. -/
theorem hasMinGap_def (m : ℕ) (p : Σ k : ℕ, Nat.Partition k) :
    HasMinGap m p =
      (∀ i (hi : i + 1 < (p.2.parts.sort (· ≥ ·)).length),
        m ≤ (p.2.parts.sort (· ≥ ·))[i]'(Nat.lt_of_succ_lt hi) -
          (p.2.parts.sort (· ≥ ·))[i + 1]'hi) := by
  rfl

@[simp]
theorem hasMinGap_iff {m : ℕ} {p : Σ k : ℕ, Nat.Partition k} :
    HasMinGap m p ↔
      ∀ i (hi : i + 1 < (p.2.parts.sort (· ≥ ·)).length),
        m ≤ (p.2.parts.sort (· ≥ ·))[i]'(Nat.lt_of_succ_lt hi) -
          (p.2.parts.sort (· ≥ ·))[i + 1]'hi := by
  rfl

/-- Bounded `Fin` characterization of `HasMinGap`. -/
theorem hasMinGap_iff_fin {m : ℕ} {p : Σ k : ℕ, Nat.Partition k} :
    HasMinGap m p ↔
      ∀ i : Fin (p.2.parts.sort (· ≥ ·)).length,
        (hi : i.1 + 1 < (p.2.parts.sort (· ≥ ·)).length) →
          m ≤ (p.2.parts.sort (· ≥ ·))[i.1] - (p.2.parts.sort (· ≥ ·))[i.1 + 1]'hi := by
  rw [hasMinGap_iff]
  exact ⟨fun h i hi ↦ h i.1 hi, fun h i hi ↦ h ⟨i, Nat.lt_of_succ_lt hi⟩ hi⟩

instance instDecidableHasMinGap (m : ℕ) (p : Σ k : ℕ, Nat.Partition k) :
    Decidable (HasMinGap m p) :=
  decidable_of_iff _ hasMinGap_iff_fin.symm

/-- The finite set of partitions with perimeter `n` and gaps between adjacent parts `≥ m`. -/
def perimMinGap (n m : ℕ) : Finset (Σ k : ℕ, Nat.Partition k) :=
  (Nat.Partition.perimeterFinset n).filter fun p ↦ HasMinGap m p

/-- Definitional unfolding of `perimMinGap`. -/
theorem perimMinGap_def (n m : ℕ) :
    perimMinGap n m = (Nat.Partition.perimeterFinset n).filter fun p ↦ HasMinGap m p := by
  rfl

@[simp]
theorem mem_perimMinGap {n m : ℕ} {p : Σ k : ℕ, Nat.Partition k} :
    p ∈ perimMinGap n m ↔ p.2.perimeter = n ∧ HasMinGap m p := by
  simp [perimMinGap_def]

/-- `perimMinGap n 1` coincides with `perimDistinctParts n`. -/
theorem perimMinGap_one_eq_perimDistinctParts (n : ℕ) :
    perimMinGap n 1 = perimDistinctParts n := by
  ext ⟨k, p⟩
  simp only [mem_perimMinGap, mem_perimDistinctParts, hasMinGap_iff]
  refine and_congr_right fun _ ↦ ?_
  set w := p.parts.sort (· ≥ ·)
  have hw_sort : w.SortedGE := (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE
  have hnodup : p.parts.Nodup ↔ w.Nodup := by
    rw [← Multiset.sort_eq (s := p.parts) (r := (· ≥ ·)), Multiset.coe_nodup]
  rw [hnodup]
  constructor
  · intro hgap
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    have hge_ij : w[j] ≤ w[i] := hw_sort.pairwise.rel_get_of_lt hij
    have hsucc : i + 1 < w.length := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hij) hj
    have hge_next : w[j] ≤ w[i + 1] := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with heq | hlt
      · subst heq; exact le_rfl
      · exact hw_sort.pairwise.rel_get_of_lt hlt
    have h1 := hgap i hsucc
    omega
  · intro hnd i hi
    have hge : w[i + 1] ≤ w[i] := hw_sort.pairwise.rel_get_of_lt (Nat.lt_succ_self i)
    have hne : w[i] ≠ w[i + 1] :=
      List.pairwise_iff_getElem.mp hnd i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
    omega

/-- A partition `p` satisfies `HasMaxGap m p` if every adjacent gap between its weakly
decreasingly sorted parts is strictly less than `m`. -/
def HasMaxGap (m : ℕ) (p : Σ k : ℕ, Nat.Partition k) : Prop :=
  ∀ i (hi : i + 1 < (p.2.parts.sort (· ≥ ·)).length),
    (p.2.parts.sort (· ≥ ·))[i]'(Nat.lt_of_succ_lt hi) -
      (p.2.parts.sort (· ≥ ·))[i + 1]'hi < m

/-- Definitional unfolding of `HasMaxGap`. -/
theorem hasMaxGap_def (m : ℕ) (p : Σ k : ℕ, Nat.Partition k) :
    HasMaxGap m p =
      (∀ i (hi : i + 1 < (p.2.parts.sort (· ≥ ·)).length),
        (p.2.parts.sort (· ≥ ·))[i]'(Nat.lt_of_succ_lt hi) -
          (p.2.parts.sort (· ≥ ·))[i + 1]'hi < m) := by
  rfl

@[simp]
theorem hasMaxGap_iff {m : ℕ} {p : Σ k : ℕ, Nat.Partition k} :
    HasMaxGap m p ↔
      ∀ i (hi : i + 1 < (p.2.parts.sort (· ≥ ·)).length),
        (p.2.parts.sort (· ≥ ·))[i]'(Nat.lt_of_succ_lt hi) -
          (p.2.parts.sort (· ≥ ·))[i + 1]'hi < m := by
  rfl

/-- Bounded `Fin` characterization of `HasMaxGap`. -/
theorem hasMaxGap_iff_fin {m : ℕ} {p : Σ k : ℕ, Nat.Partition k} :
    HasMaxGap m p ↔
      ∀ i : Fin (p.2.parts.sort (· ≥ ·)).length,
        (hi : i.1 + 1 < (p.2.parts.sort (· ≥ ·)).length) →
          (p.2.parts.sort (· ≥ ·))[i.1] - (p.2.parts.sort (· ≥ ·))[i.1 + 1]'hi < m := by
  rw [hasMaxGap_iff]
  exact ⟨fun h i hi ↦ h i.1 hi, fun h i hi ↦ h ⟨i, Nat.lt_of_succ_lt hi⟩ hi⟩

instance instDecidableHasMaxGap (m : ℕ) (p : Σ k : ℕ, Nat.Partition k) :
    Decidable (HasMaxGap m p) :=
  decidable_of_iff _ hasMaxGap_iff_fin.symm

/-- A partition `p` satisfies `HasMaxGapAndSmallestLt m p` if `HasMaxGap m p` holds and its
smallest part (equivalently the last sorted part, when nonempty) is strictly less than `m`. -/
def HasMaxGapAndSmallestLt (m : ℕ) (p : Σ k : ℕ, Nat.Partition k) : Prop :=
  HasMaxGap m p ∧ p.2.smallestPart < m

/-- Definitional unfolding of `HasMaxGapAndSmallestLt`. -/
theorem hasMaxGapAndSmallestLt_def (m : ℕ) (p : Σ k : ℕ, Nat.Partition k) :
    HasMaxGapAndSmallestLt m p = (HasMaxGap m p ∧ p.2.smallestPart < m) := by
  rfl

@[simp]
theorem hasMaxGapAndSmallestLt_iff {m : ℕ} {p : Σ k : ℕ, Nat.Partition k} :
    HasMaxGapAndSmallestLt m p ↔ HasMaxGap m p ∧ p.2.smallestPart < m := by
  rfl

instance instDecidableHasMaxGapAndSmallestLt (m : ℕ) (p : Σ k : ℕ, Nat.Partition k) :
    Decidable (HasMaxGapAndSmallestLt m p) :=
  decidable_of_iff (HasMaxGap m p ∧ p.2.smallestPart < m)
    hasMaxGapAndSmallestLt_iff.symm

/-- The finite set of partitions with perimeter `n`, adjacent gaps `< m`, and smallest part `< m`.
-/
def perimMaxGapAndSmallestLt (n m : ℕ) : Finset (Σ k : ℕ, Nat.Partition k) :=
  (Nat.Partition.perimeterFinset n).filter fun p ↦ HasMaxGapAndSmallestLt m p

/-- Definitional unfolding of `perimMaxGapAndSmallestLt`. -/
theorem perimMaxGapAndSmallestLt_def (n m : ℕ) :
    perimMaxGapAndSmallestLt n m =
      (Nat.Partition.perimeterFinset n).filter fun p ↦ HasMaxGapAndSmallestLt m p := by
  rfl

@[simp]
theorem mem_perimMaxGapAndSmallestLt {n m : ℕ} {p : Σ k : ℕ, Nat.Partition k} :
    p ∈ perimMaxGapAndSmallestLt n m ↔ p.2.perimeter = n ∧ HasMaxGapAndSmallestLt m p := by
  simp [perimMaxGapAndSmallestLt_def]

/-! ### Conjugation Multiplicity-Gap Duality -/

private theorem count_map_range_eq_card_filter (N : ℕ) (f : ℕ → ℕ) (j : ℕ) :
    ((List.range N).map f).count j = ((Finset.range N).filter fun c ↦ f c = j).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.count_append,
      List.count_singleton, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : f N = j
    · simp [h, Finset.card_insert_of_notMem]
    · simp [h]

/-- For any partition `p` and `1 ≤ j`, the multiplicity of `j` in `p.conjugate` equals the
difference `(ofPartition p).rowLen (j - 1) - (ofPartition p).rowLen j`. -/
theorem count_conjugate_parts_eq_rowLen_sub {k : ℕ} (p : k.Partition) {j : ℕ} (hj : 1 ≤ j) :
    p.conjugate.parts.count j =
      (YoungDiagram.ofPartition p).rowLen (j - 1) - (YoungDiagram.ofPartition p).rowLen j := by
  set μ := YoungDiagram.ofPartition p
  rw [Nat.Partition.conjugate_parts, Multiset.coe_count, YoungDiagram.rowLens,
    YoungDiagram.colLen_transpose]
  have hmap :
      ((List.range (μ.rowLen 0)).map μ.transpose.rowLen) =
        (List.range (μ.rowLen 0)).map μ.colLen := by
    refine List.map_congr_left fun c _ ↦ YoungDiagram.rowLen_transpose μ c
  rw [hmap, count_map_range_eq_card_filter]
  have hset :
      ((Finset.range (μ.rowLen 0)).filter fun c ↦ μ.colLen c = j) =
        Finset.Ico (μ.rowLen j) (μ.rowLen (j - 1)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, hc⟩
      have hmem1 : (j - 1, c) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have hnot : (j, c) ∉ μ := by
        rw [YoungDiagram.mem_iff_lt_colLen]
        omega
      exact ⟨not_lt.mp (fun hlt ↦ hnot (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)),
        YoungDiagram.mem_iff_lt_rowLen.mp hmem1⟩
    · rintro ⟨hle, hlt⟩
      have hmem1 : (j - 1, c) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
      have hmem0 : (0, c) ∈ μ := μ.up_left_mem (Nat.zero_le _) le_rfl hmem1
      have hnot : (j, c) ∉ μ := by
        rw [YoungDiagram.mem_iff_lt_rowLen]
        omega
      have hc0 := YoungDiagram.mem_iff_lt_rowLen.mp hmem0
      have hc_gt : j - 1 < μ.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hmem1
      have hc_le : μ.colLen c ≤ j := not_lt.mp (fun h ↦ hnot (YoungDiagram.mem_iff_lt_colLen.mpr h))
      exact ⟨hc0, by omega⟩
  rw [hset, Nat.card_Ico]

private theorem smallestPart_eq_getLast_sort {k : ℕ} (hk : 0 < k) (p : k.Partition) :
    p.smallestPart =
      (p.parts.sort (· ≥ ·))[p.parts.card - 1]'(by
        rw [Multiset.length_sort]
        exact Nat.sub_lt
          (Multiset.card_pos_iff_exists_mem.mpr ⟨p.largestPart, p.largestPart_mem_parts hk⟩)
          Nat.one_pos) := by
  set w := p.parts.sort (· ≥ ·)
  have hlen : w.length = p.parts.card := Multiset.length_sort _
  have hcard_pos : 0 < p.parts.card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨p.largestPart, p.largestPart_mem_parts hk⟩
  have hlt_last : p.parts.card - 1 < w.length := by
    rw [hlen]
    exact Nat.sub_lt hcard_pos Nat.one_pos
  have hlast_mem : w[p.parts.card - 1]'hlt_last ∈ p.parts := by
    rw [← Multiset.mem_sort (· ≥ ·)]
    exact List.getElem_mem hlt_last
  have hle_all : ∀ a ∈ p.parts, w[p.parts.card - 1]'hlt_last ≤ a := by
    intro a ha
    rw [← Multiset.mem_sort (· ≥ ·)] at ha
    rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
    have hs : w.SortedGE := (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE
    have hile : i ≤ p.parts.card - 1 := by
      rw [hlen] at hi
      omega
    rcases eq_or_lt_of_le hile with heq | hlt
    · simp only [w, heq, le_refl]
    · exact hs.pairwise.rel_get_of_lt hlt
  exact (Nat.Partition.smallestPart_eq_iff (p.parts_pos hlast_mem)).mpr ⟨hlast_mem, hle_all⟩

private theorem getD_zero_eq_zero_of_length_le {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

/-- Conjugation equivalence between part multiplicities `< m` and adjacent gaps `< m` together
with smallest part `< m`. -/
theorem countRestricted_conjugate_iff {k m : ℕ} (hm : 1 ≤ m) (p : k.Partition) :
    (∀ x ∈ p.conjugate.parts, p.conjugate.parts.count x < m) ↔
      HasMaxGapAndSmallestLt m ⟨k, p⟩ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.Partition.partition_zero_parts, Multiset.notMem_zero, IsEmpty.forall_iff,
      implies_true, hasMaxGapAndSmallestLt_iff, hasMaxGap_iff, Multiset.sort_zero, List.length_nil,
      Nat.not_lt_zero, Nat.Partition.smallestPart_zero, true_iff]
    exact ⟨trivial, hm⟩
  · set w := p.parts.sort (· ≥ ·)
    have hlen : w.length = p.parts.card := Multiset.length_sort _
    have hcard_pos : 0 < p.parts.card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨p.largestPart, p.largestPart_mem_parts hk⟩
    have hlt_last : p.parts.card - 1 < w.length := by
      rw [hlen]
      exact Nat.sub_lt hcard_pos Nat.one_pos
    have hrow : ∀ i, (YoungDiagram.ofPartition p).rowLen i = w.getD i 0 := fun i ↦
      YoungDiagram.rowLen_ofPartition p i
    constructor
    · intro hcnt
      have hcnt_all : ∀ j, 1 ≤ j → p.conjugate.parts.count j < m := fun j _ ↦ by
        by_cases hj : j ∈ p.conjugate.parts
        · exact hcnt j hj
        · rw [Multiset.count_eq_zero.mpr hj]
          exact hm
      refine ⟨?_, ?_⟩
      · intro i hi
        have hlt := hcnt_all (i + 1) (Nat.succ_pos i)
        rw [count_conjugate_parts_eq_rowLen_sub p (Nat.succ_pos i), Nat.succ_sub_one,
          hrow i, hrow (i + 1), List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hi),
          List.getD_eq_getElem _ _ hi] at hlt
        exact hlt
      · have hlt := hcnt_all p.parts.card hcard_pos
        rw [count_conjugate_parts_eq_rowLen_sub p hcard_pos, hrow (p.parts.card - 1),
          hrow p.parts.card, List.getD_eq_getElem _ _ hlt_last,
          getD_zero_eq_zero_of_length_le hlen.le, Nat.sub_zero,
          ← smallestPart_eq_getLast_sort hk p] at hlt
        exact hlt
    · rintro ⟨hgap, hsmall⟩ x hx
      have hx_pos : 1 ≤ x := p.conjugate.parts_pos hx
      rw [count_conjugate_parts_eq_rowLen_sub p hx_pos, hrow (x - 1), hrow x]
      rcases lt_trichotomy x w.length with hlt | heq | hgt
      · have hlt1 : (x - 1) + 1 < w.length := by omega
        have hg := hgap (x - 1) hlt1
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hlt]
        simpa [Nat.sub_add_cancel hx_pos] using hg
      · rw [heq, hlen, List.getD_eq_getElem _ _ hlt_last,
          getD_zero_eq_zero_of_length_le hlen.le, Nat.sub_zero,
          ← smallestPart_eq_getLast_sort hk p]
        exact hsmall
      · rw [getD_zero_eq_zero_of_length_le (by omega), Nat.zero_sub]
        exact hm

/-- Conjugation equivalence `perimCountRestricted n m` vs `perimMaxGapAndSmallestLt n m`. -/
theorem mem_perimCountRestricted_conjugate_iff {n m : ℕ} (hm : 1 ≤ m)
    {p : Σ k : ℕ, Nat.Partition k} :
    ⟨p.1, p.2.conjugate⟩ ∈ perimCountRestricted n m ↔ p ∈ perimMaxGapAndSmallestLt n m := by
  simp only [mem_perimCountRestricted, mem_perimMaxGapAndSmallestLt,
    Nat.Partition.perimeter_conjugate]
  exact and_congr_right fun _ ↦ countRestricted_conjugate_iff hm p.2

/-! ### `m`-Modular Diagrams and Condition `(*)` -/

/-- Row entries in the `m`-modular diagram of a positive part `x`: copies of `m` followed by a
final entry in `{1, ..., m}` summing to `x`. -/
def modularDiagramRow (m x : ℕ) : List ℕ :=
  List.replicate ((x - 1) / m) m ++ [(x - 1) % m + 1]

/-- Definitional unfolding of `modularDiagramRow`. -/
theorem modularDiagramRow_def (m x : ℕ) :
    modularDiagramRow m x = List.replicate ((x - 1) / m) m ++ [(x - 1) % m + 1] := by
  rfl

/-- Every row of an `m`-modular diagram for `1 ≤ x` sums back to `x`. -/
theorem sum_modularDiagramRow {m x : ℕ} (hx : 1 ≤ x) :
    (modularDiagramRow m x).sum = x := by
  rw [modularDiagramRow_def, List.sum_append, List.sum_replicate, smul_eq_mul,
    List.sum_singleton, mul_comm ((x - 1) / m) m, ← add_assoc, Nat.div_add_mod]
  omega

/-- Every entry in `modularDiagramRow m x` belongs to `Finset.Icc 1 m` when `1 ≤ m`. -/
theorem mem_modularDiagramRow_le {m x y : ℕ} (hm : 1 ≤ m) (hy : y ∈ modularDiagramRow m x) :
    1 ≤ y ∧ y ≤ m := by
  rw [modularDiagramRow_def, List.mem_append, List.mem_replicate, List.mem_singleton] at hy
  rcases hy with ⟨_, rfl⟩ | rfl
  · exact ⟨hm, le_rfl⟩
  · have hlt : (x - 1) % m < m := Nat.mod_lt (x - 1) hm
    omega

/-- The `m`-modular diagram of a composition `c` (`draft.tex:267-269`), listing the entries of
each row from left to right. -/
def modularDiagram {n : ℕ} (m : ℕ) (c : Composition n) : List (List ℕ) :=
  c.blocks.map (modularDiagramRow m)

/-- Definitional unfolding of `modularDiagram`. -/
theorem modularDiagram_def {n : ℕ} (m : ℕ) (c : Composition n) :
    modularDiagram m c = c.blocks.map (modularDiagramRow m) := by
  rfl

/-- Condition `(*)` (, `draft.tex:543-547`): every suffix partial sum
`1 + ∑_{j=i}^{ℓ(c)-1} (c_j - 1)` is not divisible by `m`. -/
def IsMRegular (m : ℕ) {n : ℕ} (c : Composition n) : Prop :=
  ∀ i, i < c.length → ¬ m ∣ (1 + ∑ j ∈ Finset.Ico i c.length, (c.blocks.getD j 0 - 1))

/-- Definitional unfolding of `IsMRegular`. -/
theorem isMRegular_def (m : ℕ) {n : ℕ} (c : Composition n) :
    IsMRegular m c =
      (∀ i, i < c.length →
        ¬ m ∣ (1 + ∑ j ∈ Finset.Ico i c.length, (c.blocks.getD j 0 - 1))) := by
  rfl

@[simp]
theorem isMRegular_iff {m n : ℕ} {c : Composition n} :
    IsMRegular m c ↔
      ∀ i, i < c.length → ¬ m ∣ (1 + ∑ j ∈ Finset.Ico i c.length, (c.blocks.getD j 0 - 1)) := by
  rfl

/-- Bounded `Fin` characterization of `IsMRegular`. -/
theorem isMRegular_iff_fin {m n : ℕ} {c : Composition n} :
    IsMRegular m c ↔
      ∀ i : Fin c.length, ¬ m ∣ (1 + ∑ j ∈ Finset.Ico i.1 c.length, (c.blocks.getD j 0 - 1)) := by
  rw [isMRegular_iff]
  exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩

instance instDecidableIsMRegular (m : ℕ) {n : ℕ} (c : Composition n) :
    Decidable (IsMRegular m c) :=
  decidable_of_iff _ isMRegular_iff_fin.symm

/-- A composition `c` satisfies `IsMRegular m c` if and only if every part of `c.toPartition`
is not divisible by `m`. -/
theorem isMRegular_iff_toPartition_not_dvd {m n : ℕ} {c : Composition n} :
    IsMRegular m c ↔ ∀ x ∈ c.toPartition.parts, ¬ m ∣ x := by
  rw [isMRegular_iff, Composition.toPartition_parts]
  constructor
  · intro h x hx
    rw [Multiset.mem_coe] at hx
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have hic : i < c.length := c.length_toPartitionRowLens ▸ hi
    rw [c.getElem_toPartitionRowLens hic]
    exact h i hic
  · intro h i hi
    rw [← c.getElem_toPartitionRowLens hi]
    exact h _ (Multiset.mem_coe.mpr (List.getElem_mem _))

/-- Equivalence between `IsMRegular m c` on `Composition n` and checking non-divisibility on
`c.toSigmaPartition.2.parts`. -/
theorem isMRegular_iff_toSigmaPartition_not_dvd {m n : ℕ} {c : Composition n} :
    IsMRegular m c ↔ ∀ x ∈ c.toSigmaPartition.2.parts, ¬ m ∣ x := by
  simpa [Composition.toSigmaPartition_snd_parts] using isMRegular_iff_toPartition_not_dvd

/-- Figure 2 witness (`draft.tex:270-296`): the `3`-modular diagram of `c = (5, 3, 4, 2, 7)`
is `[[3, 2], [3], [3, 1], [2], [3, 3, 1]]`. -/
theorem modularDiagram_figure2_witness :
    let c₀ : Composition 21 := ⟨[5, 3, 4, 2, 7], by decide, by decide⟩
    modularDiagram 3 c₀ = [[3, 2], [3], [3, 1], [2], [3, 3, 1]] := by
  decide

/-- Figure 3 witness (`draft.tex:309-320`): the partitions `(5, 3, 1, 1)` and `(4, 2, 2, 1, 1)`
of `10` are mutual conjugates with perimeter `8`. -/
theorem conjugate_figure3_witness :
    let p₁ : Nat.Partition 10 := ⟨([5, 3, 1, 1] : List ℕ), by decide, by decide⟩
    let p₂ : Nat.Partition 10 := ⟨([4, 2, 2, 1, 1] : List ℕ), by decide, by decide⟩
    p₁.conjugate = p₂ ∧ p₂.conjugate = p₁ ∧ p₁.perimeter = 8 ∧ p₂.perimeter = 8 := by
  let p₁ : Nat.Partition 10 := ⟨([5, 3, 1, 1] : List ℕ), by decide, by decide⟩
  let p₂ : Nat.Partition 10 := ⟨([4, 2, 2, 1, 1] : List ℕ), by decide, by decide⟩
  have hsort : p₁.parts.sort (· ≥ ·) = [5, 3, 1, 1] := by
    change (([5, 3, 1, 1] : List ℕ) : Multiset ℕ).sort (· ≥ ·) = [5, 3, 1, 1]
    rw [Multiset.coe_sort, List.mergeSort_eq_self _ (by decide : [5, 3, 1, 1].SortedGE).pairwise]
  have h12 : p₁.conjugate = p₂ := by
    refine Nat.Partition.ext (Multiset.ext.mpr fun j ↦ ?_)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h01 : 0 ∉ p₁.conjugate.parts := fun h ↦ absurd (p₁.conjugate.parts_pos h) (by omega)
      have h02 : 0 ∉ p₂.parts := fun h ↦ absurd (p₂.parts_pos h) (by omega)
      rw [Multiset.count_eq_zero.mpr h01, Multiset.count_eq_zero.mpr h02]
    · rw [count_conjugate_parts_eq_rowLen_sub p₁ hj, YoungDiagram.rowLen_ofPartition,
        YoungDiagram.rowLen_ofPartition, hsort]
      have hc2 : p₂.parts.count j = ([4, 2, 2, 1, 1] : List ℕ).count j := Multiset.coe_count _ _
      rw [hc2]
      rcases lt_or_ge j 6 with hj6 | hj6
      · interval_cases j <;> decide
      · rw [getD_zero_eq_zero_of_length_le (by simp; omega),
          getD_zero_eq_zero_of_length_le (by simp; omega),
          List.count_eq_zero_of_not_mem (by simp; omega)]
  have h21 : p₂.conjugate = p₁ := by rw [← h12, Nat.Partition.conjugate_conjugate]
  have hp1 : p₁.perimeter = 8 := by
    rw [Nat.Partition.perimeter_eq_largestPart_add_card_sub_one]
    have hcard : p₁.parts.card = 4 := by decide
    have hlg : p₁.largestPart = 5 := by
      rw [Nat.Partition.largestPart_eq_iff (by decide)]
      exact ⟨by decide, by decide⟩
    rw [hcard, hlg]
  have hp2 : p₂.perimeter = 8 := by rw [← h12, Nat.Partition.perimeter_conjugate, hp1]
  exact ⟨h12, h21, hp1, hp2⟩

end Papers.arxiv_2302_00645
