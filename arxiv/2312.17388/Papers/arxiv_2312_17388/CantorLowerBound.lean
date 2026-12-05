module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo González Robert, Mumtaz Hussain,
   Nikita Shulga, Hiroki Takahasi, "Restricted slowly growing digits for infinite iterated
   function systems", arXiv:2312.17388, https://arxiv.org/abs/2312.17388. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2312_17388.Defs

import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Hausdorff Dimension Lower Bound for Nested Cantor Interval Families

This module develops the structural properties of nested Cantor interval families
`Dynamics.IsCantorIntervalFamily` on `[0, 1]`, formalizes the grandchild pairwise-distance sets
governing separation across distinct level-`n` children, proves the general Hausdorff dimension
lower bound for `Dynamics.cantorLimitSet`, and instantiates the theorem on the classical
middle-thirds Cantor family on `[0, 1]` to certify joint hypothesis non-vacuity.

## Main declarations

- **Structural properties of `Dynamics.IsCantorIntervalFamily`**:
  `Dynamics.IsCantorIntervalFamily.isClosed_cantorLimitSet`,
  `Dynamics.IsCantorIntervalFamily.cantorLimitSet_subset_Icc`,
  `Dynamics.IsCantorIntervalFamily.isCompact_cantorLimitSet`,
  `Dynamics.IsCantorIntervalFamily.exists_ancestor_of_le`,
  `Dynamics.IsCantorIntervalFamily.subset_of_le_of_not_disjoint`,
  `Dynamics.IsCantorIntervalFamily.existsUnique_ancestor_of_le`,
  `Dynamics.IsCantorIntervalFamily.disjoint_or_subset_or_subset`,
  `Dynamics.IsCantorIntervalFamily.nonempty_inter_cantorLimitSet`,
  `Dynamics.IsCantorIntervalFamily.cantorLimitSet_nonempty`.
- **Grandchild pairwise-distance sets**: `Dynamics.cantorGrandchildDistSet`,
  `Dynamics.cantorKidsGrandchildDistSet`,
  `Dynamics.IsCantorIntervalFamily.sInf_cantorGrandchildDistSet_pos`,
  `Dynamics.IsCantorIntervalFamily.le_sInf_cantorGrandchildDistSet_iff`,
  `Dynamics.IsCantorIntervalFamily.sInf_cantorKidsGrandchildDistSet_pos`,
  `Dynamics.IsCantorIntervalFamily.le_sInf_cantorKidsGrandchildDistSet_iff`.
- **Hausdorff dimension lower bounds**: `Dynamics.le_dimH_cantorLimitSet`,
  `Dynamics.le_dimH_cantorLimitSet_of_forall_grandchild_dist`,
  `Dynamics.le_dimH_cantorLimitSet_of_forall_dist`.
- **Middle-thirds Cantor family witness**: `Dynamics.middleThirdsNumerators`,
  `Dynamics.middleThirdsInterval`, `Dynamics.middleThirdsCantorFamily`,
  `Dynamics.instIsCantorIntervalFamilyMiddleThirds`,
  `Dynamics.one_div_four_le_dimH_middleThirdsCantorFamily`,
  `Dynamics.dimH_middleThirdsCantorFamily_pos`.

## Source correspondence

In `main.tex`:
- `\label{Section:Preliminaries}` (Section 2, lines 1024–1044): structural properties in
  `Dynamics.IsCantorIntervalFamily`.
- `\label{Eq:LemHD:LowerBound:01}` (Section 2, lines 1047–1050):
  `Dynamics.cantorGrandchildDistSet`, `Dynamics.cantorKidsGrandchildDistSet`,
  `Dynamics.IsCantorIntervalFamily.le_sInf_cantorGrandchildDistSet_iff`,
  `Dynamics.IsCantorIntervalFamily.le_sInf_cantorKidsGrandchildDistSet_iff`.
- `\label{LemHD:LowerBound}` (Section 2, Lemma 2.1, lines 1045–1112):
  `Dynamics.le_dimH_cantorLimitSet`,
  `Dynamics.le_dimH_cantorLimitSet_of_forall_grandchild_dist`,
  `Dynamics.le_dimH_cantorLimitSet_of_forall_dist`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### Section 1: Structural Properties of Cantor Interval Families -/

namespace IsCantorIntervalFamily

section Structural

variable {𝒜 : ℕ → Finset (Set ℝ)} [IsCantorIntervalFamily 𝒜]

/-- The Cantor limit set `cantorLimitSet 𝒜` of a Cantor interval family is closed in `ℝ`. -/
theorem isClosed_cantorLimitSet : IsClosed (cantorLimitSet 𝒜) := by
  rw [cantorLimitSet_def]
  exact isClosed_iInter fun n ↦
    (𝒜 n).finite_toSet.isClosed_biUnion fun _ hA ↦ (isCompact hA).isClosed

/-- The Cantor limit set `cantorLimitSet 𝒜` is contained in `[0, 1]`. -/
theorem cantorLimitSet_subset_Icc : cantorLimitSet 𝒜 ⊆ Set.Icc 0 1 := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := (mem_cantorLimitSet_iff.mp hx) 0
  exact subset_Icc hA hxA

/-- The Cantor limit set `cantorLimitSet 𝒜` of a Cantor interval family is compact. -/
theorem isCompact_cantorLimitSet : IsCompact (cantorLimitSet 𝒜) :=
  isCompact_Icc.of_isClosed_subset isClosed_cantorLimitSet cantorLimitSet_subset_Icc

/-- Every interval `B ∈ 𝒜 n` with `m ≤ n` is contained in some ancestor interval `A ∈ 𝒜 m`. -/
theorem exists_ancestor_of_le {m n : ℕ} (hmn : m ≤ n) {B : Set ℝ} (hB : B ∈ 𝒜 n) :
    ∃ A ∈ 𝒜 m, B ⊆ A := by
  induction n, hmn using Nat.le_induction generalizing B with
  | base => exact ⟨B, hB, Set.Subset.rfl⟩
  | succ k _ ih =>
    obtain ⟨C, hC, hBC⟩ := subset_parent k B hB
    obtain ⟨A, hA, hCA⟩ := ih hC
    exact ⟨A, hA, hBC.trans hCA⟩

/-- If `m ≤ n`, `A ∈ 𝒜 m`, `B ∈ 𝒜 n`, and `A` and `B` are not disjoint, then `B ⊆ A`. -/
theorem subset_of_le_of_not_disjoint {m n : ℕ} (hmn : m ≤ n) {A B : Set ℝ} (hA : A ∈ 𝒜 m)
    (hB : B ∈ 𝒜 n) (h : ¬ Disjoint A B) : B ⊆ A := by
  obtain ⟨A', hA', hBA'⟩ := exists_ancestor_of_le hmn hB
  have hnot : ¬ Disjoint A A' := fun hdisj ↦ h (hdisj.mono_right hBA')
  have hEq : A = A' := (pairwiseDisjoint m).eq hA hA' hnot
  exact hEq ▸ hBA'

/-- Every interval `B ∈ 𝒜 n` with `m ≤ n` has a unique ancestor interval `A ∈ 𝒜 m` satisfying
`B ⊆ A`. -/
theorem existsUnique_ancestor_of_le {m n : ℕ} (hmn : m ≤ n) {B : Set ℝ} (hB : B ∈ 𝒜 n) :
    ∃! A, A ∈ 𝒜 m ∧ B ⊆ A := by
  obtain ⟨A, hA, hBA⟩ := exists_ancestor_of_le hmn hB
  refine ⟨A, ⟨hA, hBA⟩, fun A' ⟨hA', hBA'⟩ ↦ ?_⟩
  obtain ⟨x, hxB⟩ := nonempty_set hB
  have hnot : ¬ Disjoint A' A := Set.not_disjoint_iff.mpr ⟨x, hBA' hxB, hBA hxB⟩
  exact (pairwiseDisjoint m).eq hA' hA hnot

/-- Any two intervals `A ∈ 𝒜 m` and `B ∈ 𝒜 n` in a Cantor interval family are either disjoint
or nested (`A ⊆ B` or `B ⊆ A`). -/
theorem disjoint_or_subset_or_subset {m n : ℕ} {A B : Set ℝ} (hA : A ∈ 𝒜 m) (hB : B ∈ 𝒜 n) :
    Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
  by_cases h : Disjoint A B
  · exact Or.inl h
  · rcases le_total m n with hmn | hnm
    · exact Or.inr (Or.inr (subset_of_le_of_not_disjoint hmn hA hB h))
    · exact Or.inr (Or.inl (subset_of_le_of_not_disjoint hnm hB hA fun hBA ↦ h hBA.symm))

private noncomputable def descendantChain {n : ℕ} {A : Set ℝ} (hA : A ∈ 𝒜 n) :
    ∀ k : ℕ, {S : Set ℝ // S ∈ 𝒜 (n + k)}
  | 0 => ⟨A, hA⟩
  | k + 1 =>
    let cur := descendantChain hA k
    let hne := kids_nonempty cur.2
    ⟨hne.choose, cantorKids_subset 𝒜 (n + k) cur.1 hne.choose_spec⟩

private lemma descendantChain_succ_subset {n : ℕ} {A : Set ℝ} (hA : A ∈ 𝒜 n) (k : ℕ) :
    (descendantChain hA (k + 1)).1 ⊆ (descendantChain hA k).1 := by
  let cur := descendantChain hA k
  have hspec := (kids_nonempty cur.2).choose_spec
  exact (mem_cantorKids_iff.mp hspec).2

/-- Every interval `A ∈ 𝒜 n` has nonempty intersection with `cantorLimitSet 𝒜`. -/
theorem nonempty_inter_cantorLimitSet {n : ℕ} {A : Set ℝ} (hA : A ∈ 𝒜 n) :
    (cantorLimitSet 𝒜 ∩ A).Nonempty := by
  let T : ℕ → Set ℝ := fun k ↦ (descendantChain hA k).1
  have hT_sub : ∀ k, T (k + 1) ⊆ T k := descendantChain_succ_subset hA
  have hT_ne : ∀ k, (T k).Nonempty := fun k ↦ nonempty_set (descendantChain hA k).2
  have hT_comp : IsCompact (T 0) := isCompact (descendantChain hA 0).2
  have hT_cl : ∀ k, IsClosed (T k) := fun k ↦ (isCompact (descendantChain hA k).2).isClosed
  obtain ⟨x, hx⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hT_sub hT_ne hT_comp hT_cl
  have hxT : ∀ k, x ∈ T k := Set.mem_iInter.mp hx
  refine ⟨x, mem_cantorLimitSet_iff.mpr fun m ↦ ?_, hxT 0⟩
  rcases le_or_gt n m with hnm | hmn
  · refine ⟨T (m - n), ?_, hxT (m - n)⟩
    have hmem : T (m - n) ∈ 𝒜 (n + (m - n)) := (descendantChain hA (m - n)).2
    rwa [Nat.add_sub_of_le hnm] at hmem
  · obtain ⟨C, hC, hAC⟩ := exists_ancestor_of_le hmn.le hA
    exact ⟨C, hC, hAC (hxT 0)⟩

/-- The Cantor limit set `cantorLimitSet 𝒜` of any Cantor interval family is nonempty. -/
theorem cantorLimitSet_nonempty : (cantorLimitSet 𝒜).Nonempty := by
  obtain ⟨A, hA⟩ := nonempty_level (𝒜 := 𝒜) 0
  exact (nonempty_inter_cantorLimitSet hA).mono Set.inter_subset_left

end Structural

end IsCantorIntervalFamily

/-! ### Section 2: Grandchild Pairwise-Distance Sets -/

section GrandchildDistance

/-- The set of pairwise distances `|y - z|` between points `y` in level-`(n + 1)` children of `Y`
and points `z` in level-`(n + 1)` children of `Z`:
`{|y - z| | y ∈ ⋃ Y' ∈ cantorKids 𝒜 (n + 1) Y, Y', z ∈ ⋃ Z' ∈ cantorKids 𝒜 (n + 1) Z, Z'}`. -/
def cantorGrandchildDistSet (𝒜 : ℕ → Finset (Set ℝ)) (n : ℕ) (Y Z : Set ℝ) : Set ℝ :=
  Set.image2 (fun y z ↦ |y - z|)
    (⋃ Y' ∈ cantorKids 𝒜 (n + 1) Y, Y')
    (⋃ Z' ∈ cantorKids 𝒜 (n + 1) Z, Z')

/-- Definitional unfolding of `Dynamics.cantorGrandchildDistSet`. -/
theorem cantorGrandchildDistSet_def (𝒜 : ℕ → Finset (Set ℝ)) (n : ℕ) (Y Z : Set ℝ) :
    cantorGrandchildDistSet 𝒜 n Y Z =
      Set.image2 (fun y z ↦ |y - z|)
        (⋃ Y' ∈ cantorKids 𝒜 (n + 1) Y, Y')
        (⋃ Z' ∈ cantorKids 𝒜 (n + 1) Z, Z') := by
  rfl

/-- Membership characterization for `Dynamics.cantorGrandchildDistSet`. -/
@[simp, grind =]
theorem mem_cantorGrandchildDistSet_iff {𝒜 : ℕ → Finset (Set ℝ)} {n : ℕ} {Y Z : Set ℝ} {d : ℝ} :
    d ∈ cantorGrandchildDistSet 𝒜 n Y Z ↔
      ∃ Y' ∈ cantorKids 𝒜 (n + 1) Y, ∃ y ∈ Y',
        ∃ Z' ∈ cantorKids 𝒜 (n + 1) Z, ∃ z ∈ Z', |y - z| = d := by
  simp only [cantorGrandchildDistSet_def, Set.mem_image2, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨y, ⟨Y', hY', hy⟩, z, ⟨Z', hZ', hz⟩, rfl⟩
    exact ⟨Y', hY', y, hy, Z', hZ', z, hz, rfl⟩
  · rintro ⟨Y', hY', y, hy, Z', hZ', z, hz, rfl⟩
    exact ⟨y, ⟨Y', hY', hy⟩, z, ⟨Z', hZ', hz⟩, rfl⟩

/-- Symmetry `cantorGrandchildDistSet 𝒜 n Y Z = cantorGrandchildDistSet 𝒜 n Z Y`. -/
theorem cantorGrandchildDistSet_comm (𝒜 : ℕ → Finset (Set ℝ)) (n : ℕ) (Y Z : Set ℝ) :
    cantorGrandchildDistSet 𝒜 n Y Z = cantorGrandchildDistSet 𝒜 n Z Y := by
  ext d
  simp only [mem_cantorGrandchildDistSet_iff]
  constructor
  · rintro ⟨Y', hY', y, hy, Z', hZ', z, hz, rfl⟩
    exact ⟨Z', hZ', z, hz, Y', hY', y, hy, abs_sub_comm z y⟩
  · rintro ⟨Z', hZ', z, hz, Y', hY', y, hy, rfl⟩
    exact ⟨Y', hY', y, hy, Z', hZ', z, hz, abs_sub_comm y z⟩

/-- Every element of `cantorGrandchildDistSet 𝒜 n Y Z` is nonnegative, so `0` is a lower bound. -/
theorem bddBelow_cantorGrandchildDistSet (𝒜 : ℕ → Finset (Set ℝ)) (n : ℕ) (Y Z : Set ℝ) :
    BddBelow (cantorGrandchildDistSet 𝒜 n Y Z) := by
  refine ⟨0, fun d hd ↦ ?_⟩
  obtain ⟨_, _, y, _, _, _, z, _, rfl⟩ := mem_cantorGrandchildDistSet_iff.mp hd
  exact abs_nonneg (y - z)

/-- The set of all grandchild distances `|y - z|` across distinct level-`n` children `Y ≠ Z` in
`cantorKids 𝒜 n A`. -/
def cantorKidsGrandchildDistSet (𝒜 : ℕ → Finset (Set ℝ)) (n : ℕ) (A : Set ℝ) : Set ℝ :=
  {d : ℝ | ∃ Y ∈ cantorKids 𝒜 n A, ∃ Z ∈ cantorKids 𝒜 n A,
    Y ≠ Z ∧ d ∈ cantorGrandchildDistSet 𝒜 n Y Z}

/-- Definitional unfolding of `Dynamics.cantorKidsGrandchildDistSet`. -/
theorem cantorKidsGrandchildDistSet_def (𝒜 : ℕ → Finset (Set ℝ)) (n : ℕ) (A : Set ℝ) :
    cantorKidsGrandchildDistSet 𝒜 n A =
      {d : ℝ | ∃ Y ∈ cantorKids 𝒜 n A, ∃ Z ∈ cantorKids 𝒜 n A,
        Y ≠ Z ∧ d ∈ cantorGrandchildDistSet 𝒜 n Y Z} := by
  rfl

/-- Membership characterization for `Dynamics.cantorKidsGrandchildDistSet`. -/
@[simp, grind =]
theorem mem_cantorKidsGrandchildDistSet_iff {𝒜 : ℕ → Finset (Set ℝ)} {n : ℕ} {A : Set ℝ}
    {d : ℝ} :
    d ∈ cantorKidsGrandchildDistSet 𝒜 n A ↔
      ∃ Y ∈ cantorKids 𝒜 n A, ∃ Z ∈ cantorKids 𝒜 n A,
        Y ≠ Z ∧ d ∈ cantorGrandchildDistSet 𝒜 n Y Z := by
  rfl

/-- Every element of `cantorKidsGrandchildDistSet 𝒜 n A` is nonnegative, so `0` is a lower
bound. -/
theorem bddBelow_cantorKidsGrandchildDistSet (𝒜 : ℕ → Finset (Set ℝ)) (n : ℕ) (A : Set ℝ) :
    BddBelow (cantorKidsGrandchildDistSet 𝒜 n A) := by
  refine ⟨0, fun d hd ↦ ?_⟩
  obtain ⟨_, _, _, _, _, hdYZ⟩ := mem_cantorKidsGrandchildDistSet_iff.mp hd
  obtain ⟨_, _, y, _, _, _, z, _, rfl⟩ := mem_cantorGrandchildDistSet_iff.mp hdYZ
  exact abs_nonneg (y - z)

namespace IsCantorIntervalFamily

section GrandchildDistanceProps

variable {𝒜 : ℕ → Finset (Set ℝ)} [IsCantorIntervalFamily 𝒜]

/-- For any `Y, Z : Set ℝ`, the grandchild distance set `cantorGrandchildDistSet 𝒜 n Y Z` is
compact. -/
theorem isCompact_cantorGrandchildDistSet (n : ℕ) (Y Z : Set ℝ) :
    IsCompact (cantorGrandchildDistSet 𝒜 n Y Z) := by
  rw [cantorGrandchildDistSet_def, ← Set.image_prod]
  have hcompY : IsCompact (⋃ Y' ∈ cantorKids 𝒜 (n + 1) Y, Y') :=
    (cantorKids 𝒜 (n + 1) Y).finite_toSet.isCompact_biUnion fun Y' hY' ↦
      isCompact (cantorKids_subset 𝒜 (n + 1) Y hY')
  have hcompZ : IsCompact (⋃ Z' ∈ cantorKids 𝒜 (n + 1) Z, Z') :=
    (cantorKids 𝒜 (n + 1) Z).finite_toSet.isCompact_biUnion fun Z' hZ' ↦
      isCompact (cantorKids_subset 𝒜 (n + 1) Z hZ')
  exact (hcompY.prod hcompZ).image (continuous_fst.sub continuous_snd).abs

/-- For `Y, Z ∈ 𝒜 (n + 1)`, the grandchild distance set `cantorGrandchildDistSet 𝒜 n Y Z` is
nonempty. -/
theorem cantorGrandchildDistSet_nonempty {n : ℕ} {Y Z : Set ℝ} (hY : Y ∈ 𝒜 (n + 1))
    (hZ : Z ∈ 𝒜 (n + 1)) : (cantorGrandchildDistSet 𝒜 n Y Z).Nonempty := by
  obtain ⟨Y', hY'⟩ := kids_nonempty hY
  obtain ⟨y, hy⟩ := nonempty_set (cantorKids_subset 𝒜 (n + 1) Y hY')
  obtain ⟨Z', hZ'⟩ := kids_nonempty hZ
  obtain ⟨z, hz⟩ := nonempty_set (cantorKids_subset 𝒜 (n + 1) Z hZ')
  exact ⟨|y - z|, mem_cantorGrandchildDistSet_iff.mpr ⟨Y', hY', y, hy, Z', hZ', z, hz, rfl⟩⟩

/-- For `Y, Z ∈ 𝒜 (n + 1)`, the infimum `sInf (cantorGrandchildDistSet 𝒜 n Y Z)` is attained as a
minimum element of `cantorGrandchildDistSet 𝒜 n Y Z`. -/
theorem sInf_cantorGrandchildDistSet_mem {n : ℕ} {Y Z : Set ℝ} (hY : Y ∈ 𝒜 (n + 1))
    (hZ : Z ∈ 𝒜 (n + 1)) :
    sInf (cantorGrandchildDistSet 𝒜 n Y Z) ∈ cantorGrandchildDistSet 𝒜 n Y Z :=
  (isCompact_cantorGrandchildDistSet n Y Z).sInf_mem (cantorGrandchildDistSet_nonempty hY hZ)

/-- For distinct `Y, Z ∈ 𝒜 (n + 1)`, the minimum grandchild distance
`sInf (cantorGrandchildDistSet 𝒜 n Y Z)` is strictly positive. -/
theorem sInf_cantorGrandchildDistSet_pos {n : ℕ} {Y Z : Set ℝ} (hY : Y ∈ 𝒜 (n + 1))
    (hZ : Z ∈ 𝒜 (n + 1)) (hYZ : Y ≠ Z) :
    0 < sInf (cantorGrandchildDistSet 𝒜 n Y Z) := by
  obtain ⟨Y', hY', y, hy, Z', hZ', z, hz, heq⟩ :=
    mem_cantorGrandchildDistSet_iff.mp (sInf_cantorGrandchildDistSet_mem hY hZ)
  rw [← heq, abs_sub_pos]
  intro hyz
  subst hyz
  have hdisj : Disjoint Y Z := pairwiseDisjoint (n + 1) hY hZ hYZ
  exact Set.disjoint_left.mp hdisj ((mem_cantorKids_iff.mp hY').2 hy)
    ((mem_cantorKids_iff.mp hZ').2 hz)

/-- Pointwise characterization of lower bounds on `sInf (cantorGrandchildDistSet 𝒜 n Y Z)` for
`Y, Z ∈ 𝒜 (n + 1)`. -/
theorem le_sInf_cantorGrandchildDistSet_iff {n : ℕ} {Y Z : Set ℝ} (hY : Y ∈ 𝒜 (n + 1))
    (hZ : Z ∈ 𝒜 (n + 1)) {c : ℝ} :
    c ≤ sInf (cantorGrandchildDistSet 𝒜 n Y Z) ↔
      ∀ Y' ∈ cantorKids 𝒜 (n + 1) Y, ∀ Z' ∈ cantorKids 𝒜 (n + 1) Z,
        ∀ y ∈ Y', ∀ z ∈ Z', c ≤ dist y z := by
  rw [le_csInf_iff (bddBelow_cantorGrandchildDistSet 𝒜 n Y Z)
    (cantorGrandchildDistSet_nonempty hY hZ)]
  constructor
  · intro h Y' hY' Z' hZ' y hy z hz
    rw [Real.dist_eq]
    exact h |y - z| (mem_cantorGrandchildDistSet_iff.mpr ⟨Y', hY', y, hy, Z', hZ', z, hz, rfl⟩)
  · intro h d hd
    obtain ⟨Y', hY', y, hy, Z', hZ', z, hz, rfl⟩ := mem_cantorGrandchildDistSet_iff.mp hd
    rw [← Real.dist_eq]
    exact h Y' hY' Z' hZ' y hy z hz

/-- For any `A : Set ℝ`, the parent-level grandchild distance set
`cantorKidsGrandchildDistSet 𝒜 n A` is compact. -/
theorem isCompact_cantorKidsGrandchildDistSet (n : ℕ) (A : Set ℝ) :
    IsCompact (cantorKidsGrandchildDistSet 𝒜 n A) := by
  classical
  have heq : cantorKidsGrandchildDistSet 𝒜 n A =
      ⋃ Y ∈ cantorKids 𝒜 n A, ⋃ Z ∈ (cantorKids 𝒜 n A).erase Y,
        cantorGrandchildDistSet 𝒜 n Y Z := by
    ext d
    simp only [mem_cantorKidsGrandchildDistSet_iff, Set.mem_iUnion, Finset.mem_erase,
      exists_prop]
    constructor
    · rintro ⟨Y, hY, Z, hZ, hYZ, hd⟩
      exact ⟨Y, hY, Z, ⟨Ne.symm hYZ, hZ⟩, hd⟩
    · rintro ⟨Y, hY, Z, ⟨hZY, hZ⟩, hd⟩
      exact ⟨Y, hY, Z, hZ, Ne.symm hZY, hd⟩
  rw [heq]
  refine (cantorKids 𝒜 n A).finite_toSet.isCompact_biUnion fun Y _ ↦ ?_
  exact ((cantorKids 𝒜 n A).erase Y).finite_toSet.isCompact_biUnion fun Z _ ↦
    isCompact_cantorGrandchildDistSet n Y Z

/-- For `A ∈ 𝒜 n`, `cantorKidsGrandchildDistSet 𝒜 n A` is nonempty because `A` has at least two
distinct children in `cantorKids 𝒜 n A`. -/
theorem cantorKidsGrandchildDistSet_nonempty {n : ℕ} {A : Set ℝ} (hA : A ∈ 𝒜 n) :
    (cantorKidsGrandchildDistSet 𝒜 n A).Nonempty := by
  have hcard : 1 < (cantorKids 𝒜 n A).card :=
    lt_of_lt_of_le (by decide : 1 < 2) (two_le_card_kids n A hA)
  obtain ⟨Y, Z, hY, hZ, hYZ⟩ := Finset.one_lt_card_iff.mp hcard
  obtain ⟨d, hd⟩ := cantorGrandchildDistSet_nonempty
    (cantorKids_subset 𝒜 n A hY) (cantorKids_subset 𝒜 n A hZ)
  exact ⟨d, mem_cantorKidsGrandchildDistSet_iff.mpr ⟨Y, hY, Z, hZ, hYZ, hd⟩⟩

/-- For `A ∈ 𝒜 n`, the infimum `sInf (cantorKidsGrandchildDistSet 𝒜 n A)` is attained as a
minimum element. -/
theorem sInf_cantorKidsGrandchildDistSet_mem {n : ℕ} {A : Set ℝ} (hA : A ∈ 𝒜 n) :
    sInf (cantorKidsGrandchildDistSet 𝒜 n A) ∈ cantorKidsGrandchildDistSet 𝒜 n A :=
  (isCompact_cantorKidsGrandchildDistSet n A).sInf_mem
    (cantorKidsGrandchildDistSet_nonempty hA)

/-- For `A ∈ 𝒜 n`, the minimum grandchild distance `sInf (cantorKidsGrandchildDistSet 𝒜 n A)` is
strictly positive. -/
theorem sInf_cantorKidsGrandchildDistSet_pos {n : ℕ} {A : Set ℝ} (hA : A ∈ 𝒜 n) :
    0 < sInf (cantorKidsGrandchildDistSet 𝒜 n A) := by
  obtain ⟨Y, hY, Z, hZ, hYZ, hd⟩ :=
    mem_cantorKidsGrandchildDistSet_iff.mp (sInf_cantorKidsGrandchildDistSet_mem hA)
  exact lt_of_lt_of_le
    (sInf_cantorGrandchildDistSet_pos
      (cantorKids_subset 𝒜 n A hY) (cantorKids_subset 𝒜 n A hZ) hYZ)
    (csInf_le (bddBelow_cantorGrandchildDistSet 𝒜 n Y Z) hd)

/-- Equivalence between a lower bound on `sInf (cantorKidsGrandchildDistSet 𝒜 n A)` and uniform
lower bounds on `sInf (cantorGrandchildDistSet 𝒜 n Y Z)` across all distinct children `Y ≠ Z` in
`cantorKids 𝒜 n A`. -/
theorem le_sInf_cantorKidsGrandchildDistSet_iff {n : ℕ} {A : Set ℝ} (hA : A ∈ 𝒜 n) {c : ℝ} :
    c ≤ sInf (cantorKidsGrandchildDistSet 𝒜 n A) ↔
      ∀ Y ∈ cantorKids 𝒜 n A, ∀ Z ∈ cantorKids 𝒜 n A,
        Y ≠ Z → c ≤ sInf (cantorGrandchildDistSet 𝒜 n Y Z) := by
  rw [le_csInf_iff (bddBelow_cantorKidsGrandchildDistSet 𝒜 n A)
    (cantorKidsGrandchildDistSet_nonempty hA)]
  constructor
  · intro h Y hY Z hZ hYZ
    rw [le_csInf_iff (bddBelow_cantorGrandchildDistSet 𝒜 n Y Z)
      (cantorGrandchildDistSet_nonempty
        (cantorKids_subset 𝒜 n A hY) (cantorKids_subset 𝒜 n A hZ))]
    intro d hd
    exact h d (mem_cantorKidsGrandchildDistSet_iff.mpr ⟨Y, hY, Z, hZ, hYZ, hd⟩)
  · intro h d hd
    obtain ⟨Y, hY, Z, hZ, hYZ, hdYZ⟩ := mem_cantorKidsGrandchildDistSet_iff.mp hd
    exact (h Y hY Z hZ hYZ).trans
      (csInf_le (bddBelow_cantorGrandchildDistSet 𝒜 n Y Z) hdYZ)

end GrandchildDistanceProps

end IsCantorIntervalFamily

end GrandchildDistance

/-! ### Section 3: Hausdorff Dimension Lower Bound (Section 2) -/

section LowerBound

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion : ∑ a ∈ t i ∪ s.biUnion t, f a ≤
        ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a := by
      have heq := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ ↦ hf a
      linarith
    linarith

private lemma sum_geometric_half_ennreal (k : ℕ) :
    (∑ i ∈ Finset.range k, (2 : ℝ≥0∞)⁻¹ ^ (i + 1)) + (2 : ℝ≥0∞)⁻¹ ^ k = 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have htwo : (2 : ℝ≥0∞)⁻¹ ^ (m + 1) + (2 : ℝ≥0∞)⁻¹ ^ (m + 1) = (2 : ℝ≥0∞)⁻¹ ^ m := by
      rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
    rw [htwo, ih]

private lemma sum_finset_mul_inv_two_pow_le {ℱ : Finset ℕ} (δ : ℝ≥0) :
    ∑ n ∈ ℱ, (δ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) ≤ δ := by
  let M := ℱ.sup id + 1
  have hsub : ℱ ⊆ Finset.range M := fun n hn ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  calc
    ∑ n ∈ ℱ, (δ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1)
      ≤ ∑ n ∈ Finset.range M, (δ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) :=
        Finset.sum_le_sum_of_subset hsub
    _ = (δ : ℝ≥0∞) * ∑ n ∈ Finset.range M, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (δ : ℝ≥0∞) * 1 := by
        refine mul_le_mul_right (le_self_add.trans_eq (sum_geometric_half_ennreal M)) _
    _ = δ := mul_one _

private noncomputable def cantorWeight (ℬ : ℕ → Finset (Set ℝ)) (t : ℝ) : ℕ → Set ℝ → ℝ
  | 0, A => by
    classical
    exact if A ∈ ℬ 0 then Metric.diam A ^ t else 0
  | n + 1, B => by
    classical
    exact ∑ A ∈ ℬ n,
      if B ∈ cantorKids ℬ n A then
        cantorWeight ℬ t n A * Metric.diam B ^ t /
          ∑ C ∈ cantorKids ℬ n A, Metric.diam C ^ t
      else 0

private lemma cantorWeight_nonneg {ℬ : ℕ → Finset (Set ℝ)} [IsCantorIntervalFamily ℬ] (t : ℝ) :
    ∀ (n : ℕ) (A : Set ℝ), 0 ≤ cantorWeight ℬ t n A
  | 0, A => by
    classical
    simp only [cantorWeight]
    split_ifs with hA
    · exact Real.rpow_nonneg (IsCantorIntervalFamily.diam_pos hA).le t
    · exact le_rfl
  | n + 1, B => by
    classical
    simp only [cantorWeight]
    refine Finset.sum_nonneg fun A _ ↦ ?_
    split_ifs with hB
    · have hB_mem := cantorKids_subset ℬ n A hB
      have hnum : 0 ≤ cantorWeight ℬ t n A * Metric.diam B ^ t :=
        mul_nonneg (cantorWeight_nonneg t n A)
          (Real.rpow_nonneg (IsCantorIntervalFamily.diam_pos hB_mem).le t)
      have hden : 0 ≤ ∑ C ∈ cantorKids ℬ n A, Metric.diam C ^ t :=
        Finset.sum_nonneg fun C hC ↦
          Real.rpow_nonneg (IsCantorIntervalFamily.diam_pos (cantorKids_subset ℬ n A hC)).le t
      exact div_nonneg hnum hden
    · exact le_rfl

private lemma cantorWeight_zero_of_mem {ℬ : ℕ → Finset (Set ℝ)} {t : ℝ} {A : Set ℝ}
    (hA : A ∈ ℬ 0) : cantorWeight ℬ t 0 A = Metric.diam A ^ t := by
  classical
  simp [cantorWeight, hA]

private lemma cantorWeight_succ_of_mem_cantorKids {ℬ : ℕ → Finset (Set ℝ)}
    [IsCantorIntervalFamily ℬ] {t : ℝ} {n : ℕ} {A B : Set ℝ} (hA : A ∈ ℬ n)
    (hB : B ∈ cantorKids ℬ n A) :
    cantorWeight ℬ t (n + 1) B =
      cantorWeight ℬ t n A * Metric.diam B ^ t /
        ∑ C ∈ cantorKids ℬ n A, Metric.diam C ^ t := by
  classical
  simp only [cantorWeight]
  rw [Finset.sum_eq_single A]
  · simp [hB]
  · intro A' hA' hne
    split_ifs with hB'
    · obtain ⟨x, hx⟩ := IsCantorIntervalFamily.nonempty_set (cantorKids_subset ℬ n A hB)
      have hdisj := IsCantorIntervalFamily.pairwiseDisjoint n hA' hA hne
      exact False.elim (Set.disjoint_left.mp hdisj ((mem_cantorKids_iff.mp hB').2 hx)
        ((mem_cantorKids_iff.mp hB).2 hx))
    · rfl
  · intro hnot
    exact absurd hA hnot

private lemma sum_cantorKids_cantorWeight {ℬ : ℕ → Finset (Set ℝ)} [IsCantorIntervalFamily ℬ]
    (t : ℝ) {n : ℕ} {A : Set ℝ} (hA : A ∈ ℬ n) :
    ∑ B ∈ cantorKids ℬ n A, cantorWeight ℬ t (n + 1) B = cantorWeight ℬ t n A := by
  have hden_pos : 0 < ∑ C ∈ cantorKids ℬ n A, Metric.diam C ^ t :=
    Finset.sum_pos
      (fun C hC ↦ Real.rpow_pos_of_pos
        (IsCantorIntervalFamily.diam_pos (cantorKids_subset ℬ n A hC)) t)
      (IsCantorIntervalFamily.kids_nonempty hA)
  calc
    ∑ B ∈ cantorKids ℬ n A, cantorWeight ℬ t (n + 1) B
      = ∑ B ∈ cantorKids ℬ n A,
          cantorWeight ℬ t n A * Metric.diam B ^ t /
            ∑ C ∈ cantorKids ℬ n A, Metric.diam C ^ t :=
        Finset.sum_congr rfl fun B hB ↦ cantorWeight_succ_of_mem_cantorKids hA hB
    _ = cantorWeight ℬ t n A * (∑ B ∈ cantorKids ℬ n A, Metric.diam B ^ t) /
          ∑ C ∈ cantorKids ℬ n A, Metric.diam C ^ t := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
    _ = cantorWeight ℬ t n A := mul_div_cancel_right₀ _ hden_pos.ne'

private lemma sum_descendants_cantorWeight {ℬ : ℕ → Finset (Set ℝ)} [IsCantorIntervalFamily ℬ]
    (t : ℝ) {n : ℕ} (d : ℕ) {A : Set ℝ} (hA : A ∈ ℬ n)
    [DecidablePred (· ⊆ A)] :
    ∑ B ∈ {B ∈ ℬ (n + d) | B ⊆ A}, cantorWeight ℬ t (n + d) B = cantorWeight ℬ t n A := by
  classical
  induction d with
  | zero =>
    have hfilter : {B ∈ ℬ n | B ⊆ A} = {A} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hB, hBA⟩
        obtain ⟨x, hx⟩ := IsCantorIntervalFamily.nonempty_set hB
        exact (IsCantorIntervalFamily.pairwiseDisjoint n).eq hB hA
          (Set.not_disjoint_iff.mpr ⟨x, hx, hBA hx⟩)
      · rintro rfl
        exact ⟨hA, Set.Subset.rfl⟩
    simp only [Nat.add_zero]
    have hcongr : @Finset.filter (Set ℝ) (· ⊆ A) ‹_› (ℬ n) = {A} := by
      convert hfilter
    rw [hcongr, Finset.sum_singleton]
  | succ k ih =>
    let S := @Finset.filter (Set ℝ) (· ⊆ A) ‹_› (ℬ (n + k))
    have hbiUnion : @Finset.filter (Set ℝ) (· ⊆ A) ‹_› (ℬ (n + (k + 1))) =
        S.biUnion (cantorKids ℬ (n + k)) := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_biUnion, mem_cantorKids_iff, S]
      constructor
      · rintro ⟨hC, hCA⟩
        obtain ⟨B, hB, hCB⟩ := IsCantorIntervalFamily.subset_parent (n + k) C hC
        obtain ⟨x, hx⟩ := IsCantorIntervalFamily.nonempty_set hC
        have hBA : B ⊆ A := IsCantorIntervalFamily.subset_of_le_of_not_disjoint
          (Nat.le_add_right n k) hA hB (Set.not_disjoint_iff.mpr ⟨x, hCA hx, hCB hx⟩)
        exact ⟨B, ⟨hB, hBA⟩, hC, hCB⟩
      · rintro ⟨B, ⟨_, hBA⟩, hC, hCB⟩
        exact ⟨hC, hCB.trans hBA⟩
    have hdisj : (S : Set (Set ℝ)).PairwiseDisjoint (cantorKids ℬ (n + k)) := by
      intro B₁ hB₁ B₂ hB₂ hne
      change Disjoint (cantorKids ℬ (n + k) B₁) (cantorKids ℬ (n + k) B₂)
      rw [Finset.disjoint_left]
      intro C hC₁ hC₂
      obtain ⟨x, hx⟩ := IsCantorIntervalFamily.nonempty_set (cantorKids_subset ℬ (n + k) B₁ hC₁)
      have hB₁_mem : B₁ ∈ ℬ (n + k) := (Finset.mem_filter.mp hB₁).1
      have hB₂_mem : B₂ ∈ ℬ (n + k) := (Finset.mem_filter.mp hB₂).1
      exact Set.disjoint_left.mp
        (IsCantorIntervalFamily.pairwiseDisjoint (n + k) hB₁_mem hB₂_mem hne)
        ((mem_cantorKids_iff.mp hC₁).2 hx) ((mem_cantorKids_iff.mp hC₂).2 hx)
    rw [hbiUnion, Finset.sum_biUnion hdisj]
    have hstep : ∀ B ∈ S,
        ∑ C ∈ cantorKids ℬ (n + k) B, cantorWeight ℬ t (n + (k + 1)) C =
          cantorWeight ℬ t (n + k) B := fun B hB ↦
      sum_cantorKids_cantorWeight t (Finset.mem_filter.mp hB).1
    rw [Finset.sum_congr rfl hstep, ih]

private lemma cantorWeight_le_diam_rpow {ℬ : ℕ → Finset (Set ℝ)} [IsCantorIntervalFamily ℬ]
    {t : ℝ} (hsum : ∀ n : ℕ, ∀ A ∈ ℬ n,
      Metric.diam A ^ t ≤ ∑ B ∈ cantorKids ℬ n A, Metric.diam B ^ t) :
    ∀ (n : ℕ) {A : Set ℝ}, A ∈ ℬ n → cantorWeight ℬ t n A ≤ Metric.diam A ^ t
  | 0, A, hA => by rw [cantorWeight_zero_of_mem hA]
  | n + 1, B, hB => by
    obtain ⟨A, hA, hBA⟩ := IsCantorIntervalFamily.subset_parent n B hB
    have hBkid : B ∈ cantorKids ℬ n A := mem_cantorKids_iff.mpr ⟨hB, hBA⟩
    rw [cantorWeight_succ_of_mem_cantorKids hA hBkid]
    have hden_pos : 0 < ∑ C ∈ cantorKids ℬ n A, Metric.diam C ^ t :=
      Finset.sum_pos
        (fun C hC ↦ Real.rpow_pos_of_pos
          (IsCantorIntervalFamily.diam_pos (cantorKids_subset ℬ n A hC)) t)
        (IsCantorIntervalFamily.kids_nonempty hA)
    have hle : cantorWeight ℬ t n A ≤ ∑ C ∈ cantorKids ℬ n A, Metric.diam C ^ t :=
      (cantorWeight_le_diam_rpow hsum n hA).trans (hsum n A hA)
    have hBpos : 0 ≤ Metric.diam B ^ t :=
      Real.rpow_nonneg (IsCantorIntervalFamily.diam_pos hB).le t
    rw [mul_div_right_comm]
    calc
      cantorWeight ℬ t n A / (∑ C ∈ cantorKids ℬ n A, Metric.diam C ^ t) * Metric.diam B ^ t
        ≤ 1 * Metric.diam B ^ t :=
          mul_le_mul_of_nonneg_right ((div_le_one hden_pos).mpr hle) hBpos
      _ = Metric.diam B ^ t := one_mul _

private lemma exists_covering_cantor_interval {ℬ : ℕ → Finset (Set ℝ)}
    [IsCantorIntervalFamily ℬ] {ε s : ℝ} (hs : 0 < s)
    (hsep : ∀ n : ℕ, ∀ A ∈ ℬ n, ∀ Y ∈ cantorKids ℬ n A, ∀ Z ∈ cantorKids ℬ n A,
      Y ≠ Z → Metric.diam A ^ (1 + ε) ≤ sInf (cantorGrandchildDistSet ℬ n Y Z))
    {G : Set ℝ} (hG_open : IsOpen G) (hG_ediam : Metric.ediam G ≠ ⊤)
    (hKG : (cantorLimitSet ℬ ∩ G).Nonempty) :
    ∃ (n : ℕ) (A : Set ℝ), A ∈ ℬ n ∧ cantorLimitSet ℬ ∩ G ⊆ A ∧
      Metric.diam A ^ (s * (1 + ε)) ≤ Metric.diam G ^ s := by
  let K := cantorLimitSet ℬ
  let S : Set ℕ := {n : ℕ | ∃ A ∈ ℬ n, K ∩ G ⊆ A}
  obtain ⟨K₀, hK₀⟩ := Finset.card_eq_one.mp (IsCantorIntervalFamily.card_zero (𝒜 := ℬ))
  have h0S : 0 ∈ S := by
    refine ⟨K₀, by simp [hK₀], fun x hx ↦ ?_⟩
    obtain ⟨A, hA, hxA⟩ := mem_cantorLimitSet_iff.mp hx.1 0
    have hAK₀ : A = K₀ := Finset.mem_singleton.mp (hK₀ ▸ hA)
    exact hAK₀ ▸ hxA
  have hBdd : BddAbove S := by
    obtain ⟨x₀, hx₀K, hx₀G⟩ := hKG
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG_open x₀ hx₀G
    obtain ⟨N, hN⟩ :=
      ((IsCantorIntervalFamily.diam_tendsto_zero (𝒜 := ℬ)).eventually (gt_mem_nhds hr)).exists
    obtain ⟨A_N, hA_N, hx₀AN⟩ := mem_cantorLimitSet_iff.mp hx₀K N
    have hAN_sub : A_N ⊆ G := fun y hy ↦ hball <| by
      rw [Metric.mem_ball]
      calc
        dist y x₀ ≤ Metric.diam A_N :=
          Metric.dist_le_diam_of_mem (IsCantorIntervalFamily.isCompact hA_N).isBounded hy hx₀AN
        _ ≤ sSup (Metric.diam '' (ℬ N : Set (Set ℝ))) :=
          IsCantorIntervalFamily.diam_le_sSup hA_N
        _ < r := hN
    have hcard : 1 < (cantorKids ℬ N A_N).card :=
      lt_of_lt_of_le (by decide : 1 < 2) (IsCantorIntervalFamily.two_le_card_kids N A_N hA_N)
    obtain ⟨B₁, B₂, hB₁, hB₂, hB₁₂⟩ := Finset.one_lt_card_iff.mp hcard
    have hB₁_mem := cantorKids_subset ℬ N A_N hB₁
    have hB₂_mem := cantorKids_subset ℬ N A_N hB₂
    obtain ⟨x₁, hx₁K, hx₁B₁⟩ := IsCantorIntervalFamily.nonempty_inter_cantorLimitSet hB₁_mem
    obtain ⟨x₂, hx₂K, hx₂B₂⟩ := IsCantorIntervalFamily.nonempty_inter_cantorLimitSet hB₂_mem
    have hx₁KG : x₁ ∈ K ∩ G := ⟨hx₁K, hAN_sub ((mem_cantorKids_iff.mp hB₁).2 hx₁B₁)⟩
    have hx₂KG : x₂ ∈ K ∩ G := ⟨hx₂K, hAN_sub ((mem_cantorKids_iff.mp hB₂).2 hx₂B₂)⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    by_contra! hlt
    obtain ⟨A, hA, hsub⟩ := hn
    obtain ⟨C, hC, hAC⟩ := IsCantorIntervalFamily.exists_ancestor_of_le hlt hA
    have hB₁C : B₁ = C := (IsCantorIntervalFamily.pairwiseDisjoint (N + 1)).eq hB₁_mem hC
      (Set.not_disjoint_iff.mpr ⟨x₁, hx₁B₁, hAC (hsub hx₁KG)⟩)
    have hB₂C : B₂ = C := (IsCantorIntervalFamily.pairwiseDisjoint (N + 1)).eq hB₂_mem hC
      (Set.not_disjoint_iff.mpr ⟨x₂, hx₂B₂, hAC (hsub hx₂KG)⟩)
    exact hB₁₂ (hB₁C.trans hB₂C.symm)
  let n₀ := sSup S
  have hn₀S : n₀ ∈ S := Nat.sSup_mem ⟨0, h0S⟩ hBdd
  have hn₀_succ : n₀ + 1 ∉ S := fun hmem ↦ (Nat.lt_succ_self n₀).not_ge (le_csSup hBdd hmem)
  obtain ⟨A₀, hA₀, hA₀_sub⟩ := hn₀S
  obtain ⟨y₀, hy₀K, hy₀G⟩ := hKG
  obtain ⟨Y, hY, hy₀Y⟩ := mem_cantorLimitSet_iff.mp hy₀K (n₀ + 1)
  have hY_kid : Y ∈ cantorKids ℬ n₀ A₀ := mem_cantorKids_iff.mpr
    ⟨hY, IsCantorIntervalFamily.subset_of_le_of_not_disjoint (Nat.le_succ n₀) hA₀ hY
      (Set.not_disjoint_iff.mpr ⟨y₀, hA₀_sub ⟨hy₀K, hy₀G⟩, hy₀Y⟩)⟩
  have hnot_sub_Y : ¬ (K ∩ G ⊆ Y) := fun hsubY ↦ hn₀_succ ⟨Y, hY, hsubY⟩
  obtain ⟨z₀, ⟨hz₀K, hz₀G⟩, hz₀_notY⟩ := Set.not_subset.mp hnot_sub_Y
  obtain ⟨Z, hZ, hz₀Z⟩ := mem_cantorLimitSet_iff.mp hz₀K (n₀ + 1)
  have hZ_kid : Z ∈ cantorKids ℬ n₀ A₀ := mem_cantorKids_iff.mpr
    ⟨hZ, IsCantorIntervalFamily.subset_of_le_of_not_disjoint (Nat.le_succ n₀) hA₀ hZ
      (Set.not_disjoint_iff.mpr ⟨z₀, hA₀_sub ⟨hz₀K, hz₀G⟩, hz₀Z⟩)⟩
  have hYZ : Y ≠ Z := fun hEq ↦ hz₀_notY (hEq ▸ hz₀Z)
  obtain ⟨Y', hY', hy₀Y'⟩ := mem_cantorLimitSet_iff.mp hy₀K (n₀ + 2)
  have hY'_kid : Y' ∈ cantorKids ℬ (n₀ + 1) Y := mem_cantorKids_iff.mpr
    ⟨hY', IsCantorIntervalFamily.subset_of_le_of_not_disjoint (Nat.le_succ (n₀ + 1)) hY hY'
      (Set.not_disjoint_iff.mpr ⟨y₀, hy₀Y, hy₀Y'⟩)⟩
  obtain ⟨Z', hZ', hz₀Z'⟩ := mem_cantorLimitSet_iff.mp hz₀K (n₀ + 2)
  have hZ'_kid : Z' ∈ cantorKids ℬ (n₀ + 1) Z := mem_cantorKids_iff.mpr
    ⟨hZ', IsCantorIntervalFamily.subset_of_le_of_not_disjoint (Nat.le_succ (n₀ + 1)) hZ hZ'
      (Set.not_disjoint_iff.mpr ⟨z₀, hz₀Z, hz₀Z'⟩)⟩
  have hmem_dist : |y₀ - z₀| ∈ cantorGrandchildDistSet ℬ n₀ Y Z :=
    mem_cantorGrandchildDistSet_iff.mpr ⟨Y', hY'_kid, y₀, hy₀Y', Z', hZ'_kid, z₀, hz₀Z', rfl⟩
  have hdiam_le : Metric.diam A₀ ^ (1 + ε) ≤ Metric.diam G := by
    calc
      Metric.diam A₀ ^ (1 + ε) ≤ sInf (cantorGrandchildDistSet ℬ n₀ Y Z) :=
        hsep n₀ A₀ hA₀ Y hY_kid Z hZ_kid hYZ
      _ ≤ |y₀ - z₀| := csInf_le (bddBelow_cantorGrandchildDistSet ℬ n₀ Y Z) hmem_dist
      _ = dist y₀ z₀ := (Real.dist_eq y₀ z₀).symm
      _ ≤ Metric.diam G := Metric.dist_le_diam_of_mem' hG_ediam hy₀G hz₀G
  have hA₀_pos : 0 < Metric.diam A₀ := IsCantorIntervalFamily.diam_pos hA₀
  have hrpow : Metric.diam A₀ ^ (s * (1 + ε)) ≤ Metric.diam G ^ s := by
    rw [mul_comm, Real.rpow_mul hA₀_pos.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hA₀_pos.le _) hdiam_le hs.le
  exact ⟨n₀, A₀, hA₀, hA₀_sub, hrpow⟩

private lemma le_dimH_cantorLimitSet_of_all_levels {ℬ : ℕ → Finset (Set ℝ)}
    [IsCantorIntervalFamily ℬ] {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (hsep : ∀ n : ℕ, ∀ A ∈ ℬ n, ∀ Y ∈ cantorKids ℬ n A, ∀ Z ∈ cantorKids ℬ n A,
      Y ≠ Z → Metric.diam A ^ (1 + ε) ≤ sInf (cantorGrandchildDistSet ℬ n Y Z))
    (hsum : ∀ n : ℕ, ∀ A ∈ ℬ n,
      Metric.diam A ^ (s * (1 + ε)) ≤ ∑ B ∈ cantorKids ℬ n A, Metric.diam B ^ (s * (1 + ε))) :
    ENNReal.ofReal s ≤ dimH (cantorLimitSet ℬ) := by
  classical
  let K := cantorLimitSet ℬ
  let t := s * (1 + ε)
  have ht_pos : 0 < t := mul_pos hs (by linarith)
  obtain ⟨K₀, hK₀_eq⟩ := Finset.card_eq_one.mp (IsCantorIntervalFamily.card_zero (𝒜 := ℬ))
  have hK₀ : K₀ ∈ ℬ 0 := by simp [hK₀_eq]
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (Metric.diam K₀) ^ t
  have hc₀_eq : c₀ = ENNReal.ofReal (Metric.diam K₀ ^ t) :=
    ENNReal.ofReal_rpow_of_nonneg (IsCantorIntervalFamily.diam_pos hK₀).le ht_pos.le
  have hc₀_pos : 0 < c₀ := by
    rw [hc₀_eq]
    exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (IsCantorIntervalFamily.diam_pos hK₀) t)
  let d : ℝ≥0 := ⟨s, hs.le⟩
  have hd_coe : (d : ℝ) = s := rfl
  have hc₀_le : c₀ ≤ μH[d] K := by
    rw [MeasureTheory.Measure.hausdorffMeasure_apply]
    refine le_iSup₂_of_le (1 : ℝ≥0∞) zero_lt_one ?_
    refine le_iInf₂ fun u hKu ↦ le_iInf fun hu1 ↦ ?_
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hη_ex : ∀ n : ℕ, ∃ η : ℝ≥0, 0 < η ∧ Metric.ediam (u n) + η ≤ 2 ∧
        ∀ y ∈ Set.Icc (Metric.ediam (u n)) (Metric.ediam (u n) + η),
          y ^ s ≤ Metric.ediam (u n) ^ s + (δ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
      intro n
      have hlt2 : Metric.ediam (u n) < 2 := (hu1 n).trans_lt (by norm_num : (1 : ℝ≥0∞) < 2)
      have h2inv : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
      have hδn : (δ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) ≠ 0 :=
        mul_ne_zero (ENNReal.coe_ne_zero.mpr hδ.ne') (pow_ne_zero (n + 1) h2inv)
      exact ENNReal.exists_pos_forall_mem_Icc_rpow_le_add hlt2 hδn s
    choose η hη_pos hη_le2 hη_rpow using hη_ex
    let G : ℕ → Set ℝ := fun n ↦ ⋃ x ∈ u n, Metric.eball x ((η n : ℝ≥0∞) / 2)
    have hG_open : ∀ n, IsOpen (G n) := fun n ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_eball
    have huG : ∀ n, u n ⊆ G n := fun n x hx ↦ Set.mem_biUnion hx <| by
      rw [Metric.mem_eball, edist_self]
      exact ENNReal.div_pos (ENNReal.coe_ne_zero.mpr (hη_pos n).ne') ENNReal.ofNat_ne_top
    have hG_ediam_le : ∀ n, Metric.ediam (G n) ≤ Metric.ediam (u n) + η n := by
      intro n
      refine Metric.ediam_le fun p hp q hq ↦ ?_
      obtain ⟨x, hx, hpx⟩ := Set.mem_iUnion₂.mp hp
      obtain ⟨y, hy, hqy⟩ := Set.mem_iUnion₂.mp hq
      rw [Metric.mem_eball] at hpx hqy
      have hyq : edist y q ≤ (η n : ℝ≥0∞) / 2 := edist_comm q y ▸ hqy.le
      calc
        edist p q ≤ edist p x + edist x y + edist y q := edist_triangle4 p x y q
        _ ≤ (η n : ℝ≥0∞) / 2 + Metric.ediam (u n) + (η n : ℝ≥0∞) / 2 :=
            add_le_add (add_le_add hpx.le (Metric.edist_le_ediam_of_mem hx hy)) hyq
        _ = Metric.ediam (u n) + ((η n : ℝ≥0∞) / 2 + (η n : ℝ≥0∞) / 2) := by ac_rfl
        _ = Metric.ediam (u n) + η n := by rw [ENNReal.add_halves]
    have hG_ediam_ne_top : ∀ n, Metric.ediam (G n) ≠ ⊤ := fun n ↦
      (((hG_ediam_le n).trans (hη_le2 n)).trans_lt (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
    have hKG_cov : K ⊆ ⋃ n, G n :=
      hKu.trans (Set.iUnion_mono huG)
    obtain ⟨M, hKM⟩ :=
      (IsCantorIntervalFamily.isCompact_cantorLimitSet (𝒜 := ℬ)).elim_finite_subcover
        G hG_open hKG_cov
    let ℱ := M.filter fun n ↦ (K ∩ G n).Nonempty
    have hKℱ : K ⊆ ⋃ n ∈ ℱ, G n := by
      intro x hx
      obtain ⟨n, hnM, hxG⟩ := Set.mem_iUnion₂.mp (hKM hx)
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hnM, ⟨x, hx, hxG⟩⟩) hxG
    have hex_A : ∀ i : ℱ, ∃ (n : ℕ) (A : Set ℝ), A ∈ ℬ n ∧ K ∩ G i.1 ⊆ A ∧
        Metric.diam A ^ t ≤ Metric.diam (G i.1) ^ s := fun i ↦
      exists_covering_cantor_interval hs hsep (hG_open i.1) (hG_ediam_ne_top i.1)
        (Finset.mem_filter.mp i.2).2
    choose n_of A_of hA_mem hA_sub hA_diam using hex_A
    let N := ℱ.attach.sup n_of
    have hBN_sub : ℬ N ⊆ ℱ.attach.biUnion fun i ↦ {B ∈ ℬ N | B ⊆ A_of i} := by
      intro B hB
      obtain ⟨x, hxK, hxB⟩ := IsCantorIntervalFamily.nonempty_inter_cantorLimitSet hB
      obtain ⟨m, hmℱ, hxGm⟩ := Set.mem_iUnion₂.mp (hKℱ hxK)
      let i : ℱ := ⟨m, hmℱ⟩
      have hxA : x ∈ A_of i := hA_sub i ⟨hxK, hxGm⟩
      have hBA : B ⊆ A_of i := IsCantorIntervalFamily.subset_of_le_of_not_disjoint
        (Finset.le_sup (f := n_of) (Finset.mem_attach ℱ i)) (hA_mem i) hB
        (Set.not_disjoint_iff.mpr ⟨x, hxA, hxB⟩)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_attach ℱ i, Finset.mem_filter.mpr ⟨hB, hBA⟩⟩
    have hfilter_K₀ : {B ∈ ℬ N | B ⊆ K₀} = ℬ N := by
      ext B
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hB
      obtain ⟨A, hA, hBA⟩ := IsCantorIntervalFamily.exists_ancestor_of_le (Nat.zero_le N) hB
      have hAK₀ : A = K₀ := Finset.mem_singleton.mp (hK₀_eq ▸ hA)
      exact hAK₀ ▸ hBA
    have hreal_bound : Metric.diam K₀ ^ t ≤ ∑ n ∈ ℱ, Metric.diam (G n) ^ s := by
      calc
        Metric.diam K₀ ^ t = cantorWeight ℬ t 0 K₀ := (cantorWeight_zero_of_mem hK₀).symm
        _ = ∑ B ∈ {B ∈ ℬ (0 + N) | B ⊆ K₀}, cantorWeight ℬ t (0 + N) B :=
            (sum_descendants_cantorWeight t N hK₀).symm
        _ = ∑ B ∈ ℬ N, cantorWeight ℬ t N B := by simp [hfilter_K₀]
        _ ≤ ∑ B ∈ ℱ.attach.biUnion (fun i ↦ {B ∈ ℬ N | B ⊆ A_of i}),
              cantorWeight ℬ t N B :=
            Finset.sum_le_sum_of_subset_of_nonneg hBN_sub
              (fun B _ _ ↦ cantorWeight_nonneg t N B)
        _ ≤ ∑ i ∈ ℱ.attach, ∑ B ∈ {B ∈ ℬ N | B ⊆ A_of i}, cantorWeight ℬ t N B :=
            sum_biUnion_le_of_nonneg ℱ.attach _ (cantorWeight_nonneg t N)
        _ = ∑ i ∈ ℱ.attach, cantorWeight ℬ t (n_of i) (A_of i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hni : n_of i ≤ N := Finset.le_sup (f := n_of) (Finset.mem_attach ℱ i)
            have hN_eq : n_of i + (N - n_of i) = N := Nat.add_sub_of_le hni
            simpa [hN_eq] using sum_descendants_cantorWeight t (N - n_of i) (hA_mem i)
        _ ≤ ∑ i ∈ ℱ.attach, Metric.diam (A_of i) ^ t :=
            Finset.sum_le_sum fun i _ ↦ cantorWeight_le_diam_rpow hsum (n_of i) (hA_mem i)
        _ ≤ ∑ i ∈ ℱ.attach, Metric.diam (G i.1) ^ s :=
            Finset.sum_le_sum fun i _ ↦ hA_diam i
        _ = ∑ n ∈ ℱ, Metric.diam (G n) ^ s := Finset.sum_attach ℱ fun n ↦ Metric.diam (G n) ^ s
    have hennreal_G : c₀ ≤ ∑ n ∈ ℱ, Metric.ediam (G n) ^ s := by
      calc
        c₀ = ENNReal.ofReal (Metric.diam K₀ ^ t) := hc₀_eq
        _ ≤ ENNReal.ofReal (∑ n ∈ ℱ, Metric.diam (G n) ^ s) :=
            ENNReal.ofReal_le_ofReal hreal_bound
        _ = ∑ n ∈ ℱ, ENNReal.ofReal (Metric.diam (G n) ^ s) :=
            ENNReal.ofReal_sum_of_nonneg fun n _ ↦
              Real.rpow_nonneg Metric.diam_nonneg s
        _ = ∑ n ∈ ℱ, Metric.ediam (G n) ^ s := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [← ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hs.le,
              Metric.diam, ENNReal.ofReal_toReal (hG_ediam_ne_top n)]
    have hu_ne : ∀ n ∈ ℱ, (u n).Nonempty := by
      intro n hn
      obtain ⟨w, _, hwG⟩ := (Finset.mem_filter.mp hn).2
      obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp hwG
      exact ⟨x, hx⟩
    calc
      c₀ ≤ ∑ n ∈ ℱ, Metric.ediam (G n) ^ s := hennreal_G
      _ ≤ ∑ n ∈ ℱ, (Metric.ediam (u n) ^ s + (δ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          exact hη_rpow n (Metric.ediam (G n))
            ⟨Metric.ediam_mono (huG n), hG_ediam_le n⟩
      _ = (∑ n ∈ ℱ, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (d : ℝ)) +
            ∑ n ∈ ℱ, (δ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
          rw [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [ciSup_pos (hu_ne n hn), hd_coe]
      _ ≤ (∑' n, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ (d : ℝ)) + δ :=
          add_le_add (sum_le_tsum ℱ) (sum_finset_mul_inv_two_pow_le δ)
  have hne_zero : μH[d] K ≠ 0 := (lt_of_lt_of_le hc₀_pos hc₀_le).ne'
  have hdim : (d : ℝ≥0∞) ≤ dimH K := le_dimH_of_hausdorffMeasure_ne_zero hne_zero
  rwa [ENNReal.ofReal_eq_coe_nnreal hs.le]

private noncomputable def shiftCantorFamily (𝒜 : ℕ → Finset (Set ℝ)) (A₁ : Set ℝ) (k : ℕ) :
    Finset (Set ℝ) := by
  classical
  exact {B ∈ 𝒜 (k + 1) | B ⊆ A₁}

private lemma mem_shiftCantorFamily_iff {𝒜 : ℕ → Finset (Set ℝ)} {A₁ B : Set ℝ} {k : ℕ} :
    B ∈ shiftCantorFamily 𝒜 A₁ k ↔ B ∈ 𝒜 (k + 1) ∧ B ⊆ A₁ := by
  classical
  simp [shiftCantorFamily]

private lemma shiftCantorFamily_zero {𝒜 : ℕ → Finset (Set ℝ)} [IsCantorIntervalFamily 𝒜]
    {A₁ : Set ℝ} (hA₁ : A₁ ∈ 𝒜 1) :
    shiftCantorFamily 𝒜 A₁ 0 = {A₁} := by
  ext B
  rw [mem_shiftCantorFamily_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hB, hBA₁⟩
    obtain ⟨x, hx⟩ := IsCantorIntervalFamily.nonempty_set hB
    exact (IsCantorIntervalFamily.pairwiseDisjoint 1).eq hB hA₁
      (Set.not_disjoint_iff.mpr ⟨x, hx, hBA₁ hx⟩)
  · rintro rfl
    exact ⟨hA₁, Set.Subset.rfl⟩

private lemma cantorKids_shiftCantorFamily {𝒜 : ℕ → Finset (Set ℝ)} {A₁ B : Set ℝ} {k : ℕ}
    (hB : B ∈ shiftCantorFamily 𝒜 A₁ k) :
    cantorKids (shiftCantorFamily 𝒜 A₁) k B = cantorKids 𝒜 (k + 1) B := by
  ext C
  simp only [mem_cantorKids_iff, mem_shiftCantorFamily_iff]
  have hBA₁ : B ⊆ A₁ := (mem_shiftCantorFamily_iff.mp hB).2
  exact ⟨fun ⟨⟨hC, _⟩, hCB⟩ ↦ ⟨hC, hCB⟩, fun ⟨hC, hCB⟩ ↦ ⟨⟨hC, hCB.trans hBA₁⟩, hCB⟩⟩

private lemma shiftCantorFamily_nonempty {𝒜 : ℕ → Finset (Set ℝ)} [IsCantorIntervalFamily 𝒜]
    {A₁ : Set ℝ} (hA₁ : A₁ ∈ 𝒜 1) :
    ∀ k : ℕ, (shiftCantorFamily 𝒜 A₁ k).Nonempty
  | 0 => ⟨A₁, mem_shiftCantorFamily_iff.mpr ⟨hA₁, Set.Subset.rfl⟩⟩
  | k + 1 => by
    obtain ⟨B, hB⟩ := shiftCantorFamily_nonempty hA₁ k
    have hB_mem := (mem_shiftCantorFamily_iff.mp hB).1
    have hBA₁ := (mem_shiftCantorFamily_iff.mp hB).2
    obtain ⟨C, hC⟩ := IsCantorIntervalFamily.kids_nonempty hB_mem
    obtain ⟨hC_mem, hCB⟩ := mem_cantorKids_iff.mp hC
    exact ⟨C, mem_shiftCantorFamily_iff.mpr ⟨hC_mem, hCB.trans hBA₁⟩⟩

private lemma isCantorIntervalFamily_shiftCantorFamily {𝒜 : ℕ → Finset (Set ℝ)}
    [IsCantorIntervalFamily 𝒜] {A₁ : Set ℝ} (hA₁ : A₁ ∈ 𝒜 1) :
    IsCantorIntervalFamily (shiftCantorFamily 𝒜 A₁) where
  isCompactInterval k B hB :=
    IsCantorIntervalFamily.isCompactInterval (k + 1) B (mem_shiftCantorFamily_iff.mp hB).1
  pairwiseDisjoint k :=
    (IsCantorIntervalFamily.pairwiseDisjoint (k + 1)).subset fun _ hB ↦
      Finset.mem_coe.mpr (mem_shiftCantorFamily_iff.mp (Finset.mem_coe.mp hB)).1
  card_zero := by
    rw [shiftCantorFamily_zero hA₁]
    exact Finset.card_singleton A₁
  subset_parent k C hC := by
    obtain ⟨hC_mem, hCA₁⟩ := mem_shiftCantorFamily_iff.mp hC
    obtain ⟨B, hB, hCB⟩ := IsCantorIntervalFamily.subset_parent (k + 1) C hC_mem
    obtain ⟨x, hx⟩ := IsCantorIntervalFamily.nonempty_set hC_mem
    have hBA₁ : B ⊆ A₁ := IsCantorIntervalFamily.subset_of_le_of_not_disjoint
      (Nat.le_add_left 1 k) hA₁ hB (Set.not_disjoint_iff.mpr ⟨x, hCA₁ hx, hCB hx⟩)
    exact ⟨B, mem_shiftCantorFamily_iff.mpr ⟨hB, hBA₁⟩, hCB⟩
  two_le_card_kids k B hB := by
    rw [cantorKids_shiftCantorFamily hB]
    exact IsCantorIntervalFamily.two_le_card_kids (k + 1) B (mem_shiftCantorFamily_iff.mp hB).1
  diam_tendsto_zero := by
    have hnonneg : ∀ k : ℕ,
        0 ≤ sSup (Metric.diam '' (shiftCantorFamily 𝒜 A₁ k : Set (Set ℝ))) := by
      intro k
      obtain ⟨B, hB⟩ := shiftCantorFamily_nonempty hA₁ k
      have hB_pos := IsCantorIntervalFamily.diam_pos (mem_shiftCantorFamily_iff.mp hB).1
      exact hB_pos.le.trans (IsCantorIntervalFamily.diam_le_sSup hB)
    have hle : ∀ k : ℕ,
        sSup (Metric.diam '' (shiftCantorFamily 𝒜 A₁ k : Set (Set ℝ))) ≤
          sSup (Metric.diam '' (𝒜 (k + 1) : Set (Set ℝ))) := by
      intro k
      obtain ⟨B, hB⟩ := shiftCantorFamily_nonempty hA₁ k
      have hsub : (shiftCantorFamily 𝒜 A₁ k : Set (Set ℝ)) ⊆ (𝒜 (k + 1) : Set (Set ℝ)) :=
        fun C hC ↦ Finset.mem_coe.mpr (mem_shiftCantorFamily_iff.mp (Finset.mem_coe.mp hC)).1
      exact csSup_le_csSup
        (((𝒜 (k + 1)).finite_toSet.image Metric.diam).bddAbove)
        ⟨Metric.diam B, B, hB, rfl⟩
        (Set.image_mono hsub)
    exact squeeze_zero hnonneg hle
      ((IsCantorIntervalFamily.diam_tendsto_zero (𝒜 := 𝒜)).comp (tendsto_add_atTop_nat 1))

private lemma cantorLimitSet_shiftCantorFamily_subset {𝒜 : ℕ → Finset (Set ℝ)}
    [IsCantorIntervalFamily 𝒜] (A₁ : Set ℝ) :
    cantorLimitSet (shiftCantorFamily 𝒜 A₁) ⊆ cantorLimitSet 𝒜 := by
  intro x hx
  rw [mem_cantorLimitSet_iff] at hx ⊢
  intro n
  cases n with
  | zero =>
    obtain ⟨B, hB, hxB⟩ := hx 0
    obtain ⟨A, hA, hBA⟩ :=
      IsCantorIntervalFamily.subset_parent 0 B (mem_shiftCantorFamily_iff.mp hB).1
    exact ⟨A, hA, hBA hxB⟩
  | succ k =>
    obtain ⟨B, hB, hxB⟩ := hx k
    exact ⟨B, (mem_shiftCantorFamily_iff.mp hB).1, hxB⟩

/-- **Hausdorff dimension lower bound for Cantor interval families**: if there exists `ε > 0`
such that for every `n ≥ 1`, `A ∈ 𝒜 n`, and distinct children `Y, Z ∈ cantorKids 𝒜 n A`, the
minimum grandchild distance `sInf (cantorGrandchildDistSet 𝒜 n Y Z)` is at least
`Metric.diam A ^ (1 + ε)`, and if `s > 0` satisfies
`Metric.diam A ^ (s * (1 + ε)) ≤ ∑ B ∈ cantorKids 𝒜 n A, Metric.diam B ^ (s * (1 + ε))` for all
`n ≥ 1` and `A ∈ 𝒜 n`, then `ENNReal.ofReal s ≤ dimH (cantorLimitSet 𝒜)`. -/
theorem le_dimH_cantorLimitSet {𝒜 : ℕ → Finset (Set ℝ)} [IsCantorIntervalFamily 𝒜]
    {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (hsep : ∀ n : ℕ, 1 ≤ n → ∀ A ∈ 𝒜 n, ∀ Y ∈ cantorKids 𝒜 n A, ∀ Z ∈ cantorKids 𝒜 n A,
      Y ≠ Z → Metric.diam A ^ (1 + ε) ≤ sInf (cantorGrandchildDistSet 𝒜 n Y Z))
    (hsum : ∀ n : ℕ, 1 ≤ n → ∀ A ∈ 𝒜 n,
      Metric.diam A ^ (s * (1 + ε)) ≤ ∑ B ∈ cantorKids 𝒜 n A, Metric.diam B ^ (s * (1 + ε))) :
    ENNReal.ofReal s ≤ dimH (cantorLimitSet 𝒜) := by
  obtain ⟨A₁, hA₁⟩ := IsCantorIntervalFamily.nonempty_level (𝒜 := 𝒜) 1
  let ℬ := shiftCantorFamily 𝒜 A₁
  have instℬ : IsCantorIntervalFamily ℬ := isCantorIntervalFamily_shiftCantorFamily hA₁
  have hsepℬ : ∀ k : ℕ, ∀ B ∈ ℬ k, ∀ Y ∈ cantorKids ℬ k B, ∀ Z ∈ cantorKids ℬ k B,
      Y ≠ Z → Metric.diam B ^ (1 + ε) ≤ sInf (cantorGrandchildDistSet ℬ k Y Z) := by
    intro k B hB Y hY Z hZ hYZ
    have hY_mem : Y ∈ ℬ (k + 1) := cantorKids_subset ℬ k B hY
    have hZ_mem : Z ∈ ℬ (k + 1) := cantorKids_subset ℬ k B hZ
    rw [cantorKids_shiftCantorFamily hB] at hY hZ
    have hdist_eq : cantorGrandchildDistSet ℬ k Y Z =
        cantorGrandchildDistSet 𝒜 (k + 1) Y Z := by
      rw [cantorGrandchildDistSet_def, cantorGrandchildDistSet_def,
        cantorKids_shiftCantorFamily hY_mem, cantorKids_shiftCantorFamily hZ_mem]
    rw [hdist_eq]
    exact hsep (k + 1) (Nat.le_add_left 1 k) B (mem_shiftCantorFamily_iff.mp hB).1
      Y hY Z hZ hYZ
  have hsumℬ : ∀ k : ℕ, ∀ B ∈ ℬ k,
      Metric.diam B ^ (s * (1 + ε)) ≤ ∑ C ∈ cantorKids ℬ k B, Metric.diam C ^ (s * (1 + ε)) := by
    intro k B hB
    rw [cantorKids_shiftCantorFamily hB]
    exact hsum (k + 1) (Nat.le_add_left 1 k) B (mem_shiftCantorFamily_iff.mp hB).1
  exact (le_dimH_cantorLimitSet_of_all_levels (ℬ := ℬ) hε hs hsepℬ hsumℬ).trans
    (dimH_mono (cantorLimitSet_shiftCantorFamily_subset A₁))

/-- Pointwise grandchild-separation form of `Dynamics.le_dimH_cantorLimitSet`: avoids `sInf` by
accepting pointwise bounds `Metric.diam A ^ (1 + ε) ≤ dist y z` across all grandchildren
`Y' ∈ cantorKids 𝒜 (n + 1) Y` and `Z' ∈ cantorKids 𝒜 (n + 1) Z` of distinct children
`Y ≠ Z ∈ cantorKids 𝒜 n A` for `n ≥ 1`. -/
theorem le_dimH_cantorLimitSet_of_forall_grandchild_dist {𝒜 : ℕ → Finset (Set ℝ)}
    [IsCantorIntervalFamily 𝒜] {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (hsep : ∀ n : ℕ, 1 ≤ n → ∀ A ∈ 𝒜 n, ∀ Y ∈ cantorKids 𝒜 n A, ∀ Z ∈ cantorKids 𝒜 n A,
      Y ≠ Z → ∀ Y' ∈ cantorKids 𝒜 (n + 1) Y, ∀ Z' ∈ cantorKids 𝒜 (n + 1) Z,
        ∀ y ∈ Y', ∀ z ∈ Z', Metric.diam A ^ (1 + ε) ≤ dist y z)
    (hsum : ∀ n : ℕ, 1 ≤ n → ∀ A ∈ 𝒜 n,
      Metric.diam A ^ (s * (1 + ε)) ≤ ∑ B ∈ cantorKids 𝒜 n A, Metric.diam B ^ (s * (1 + ε))) :
    ENNReal.ofReal s ≤ dimH (cantorLimitSet 𝒜) := by
  refine le_dimH_cantorLimitSet hε hs (fun n hn A hA Y hY Z hZ hYZ ↦ ?_) hsum
  rw [IsCantorIntervalFamily.le_sInf_cantorGrandchildDistSet_iff
    (cantorKids_subset 𝒜 n A hY) (cantorKids_subset 𝒜 n A hZ)]
  exact hsep n hn A hA Y hY Z hZ hYZ

/-- Pointwise child-separation corollary of `Dynamics.le_dimH_cantorLimitSet`: if distinct
level-`n` children `B, C ∈ cantorKids 𝒜 n A` (`n ≥ 1`) are already pairwise separated by at
least `Metric.diam A ^ (1 + ε)`, then `ENNReal.ofReal s ≤ dimH (cantorLimitSet 𝒜)`. -/
theorem le_dimH_cantorLimitSet_of_forall_dist {𝒜 : ℕ → Finset (Set ℝ)}
    [IsCantorIntervalFamily 𝒜] {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (hsep : ∀ n : ℕ, 1 ≤ n → ∀ A ∈ 𝒜 n, ∀ B ∈ cantorKids 𝒜 n A, ∀ C ∈ cantorKids 𝒜 n A,
      B ≠ C → ∀ x ∈ B, ∀ y ∈ C, Metric.diam A ^ (1 + ε) ≤ dist x y)
    (hsum : ∀ n : ℕ, 1 ≤ n → ∀ A ∈ 𝒜 n,
      Metric.diam A ^ (s * (1 + ε)) ≤ ∑ B ∈ cantorKids 𝒜 n A, Metric.diam B ^ (s * (1 + ε))) :
    ENNReal.ofReal s ≤ dimH (cantorLimitSet 𝒜) :=
  le_dimH_cantorLimitSet_of_forall_grandchild_dist hε hs
    (fun n hn A hA Y hY Z hZ hYZ _ hY' _ hZ' y hy z hz ↦
      hsep n hn A hA Y hY Z hZ hYZ y ((mem_cantorKids_iff.mp hY').2 hy)
        z ((mem_cantorKids_iff.mp hZ').2 hz))
    hsum

end LowerBound

/-! ### Section 4: Middle-Thirds Cantor Family Witness on `[0, 1]` -/

section MiddleThirdsWitness

/-- Level-`n` ternary left-endpoint numerators `{0}`, `{0, 2}`, `{0, 2, 6, 8}`, ... of the
classical middle-thirds Cantor intervals `[k / 3 ^ n, (k + 1) / 3 ^ n]` on `[0, 1]`. -/
def middleThirdsNumerators : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => (middleThirdsNumerators n).biUnion fun k ↦ {3 * k, 3 * k + 2}

/-- Definitional base equation `middleThirdsNumerators 0 = {0}`. -/
@[simp, grind =]
theorem middleThirdsNumerators_zero : middleThirdsNumerators 0 = {0} := by
  rfl

/-- Definitional step equation for `Dynamics.middleThirdsNumerators`. -/
@[simp, grind =]
theorem middleThirdsNumerators_succ (n : ℕ) :
    middleThirdsNumerators (n + 1) =
      (middleThirdsNumerators n).biUnion fun k ↦ {3 * k, 3 * k + 2} := by
  rfl

/-- The compact subinterval `[k / 3 ^ n, (k + 1) / 3 ^ n]` at ternary level `n` and numerator
`k`. -/
noncomputable def middleThirdsInterval (n k : ℕ) : Set ℝ :=
  Set.Icc ((k : ℝ) / (3 : ℝ) ^ n) (((k : ℝ) + 1) / (3 : ℝ) ^ n)

/-- Definitional unfolding of `Dynamics.middleThirdsInterval`. -/
theorem middleThirdsInterval_def (n k : ℕ) :
    middleThirdsInterval n k =
      Set.Icc ((k : ℝ) / (3 : ℝ) ^ n) (((k : ℝ) + 1) / (3 : ℝ) ^ n) := by
  rfl

/-- The classical middle-thirds Cantor interval family on `[0, 1]`. -/
noncomputable def middleThirdsCantorFamily (n : ℕ) : Finset (Set ℝ) := by
  classical
  exact (middleThirdsNumerators n).image (middleThirdsInterval n)

/-- Definitional unfolding of `Dynamics.middleThirdsCantorFamily`. -/
theorem middleThirdsCantorFamily_def (n : ℕ) :
    middleThirdsCantorFamily n =
      @Finset.image ℕ (Set ℝ) (Classical.decEq _) (middleThirdsInterval n)
        (middleThirdsNumerators n) := by
  rfl

/-- Membership characterization for `Dynamics.middleThirdsCantorFamily`. -/
@[simp, grind =]
theorem mem_middleThirdsCantorFamily_iff {n : ℕ} {A : Set ℝ} :
    A ∈ middleThirdsCantorFamily n ↔
      ∃ k ∈ middleThirdsNumerators n, middleThirdsInterval n k = A := by
  classical
  simp [middleThirdsCantorFamily_def]

private lemma lt_pow_and_even_of_mem_middleThirdsNumerators :
    ∀ {n k : ℕ}, k ∈ middleThirdsNumerators n → k < 3 ^ n ∧ 2 ∣ k
  | 0, k, hk => by
    simp only [middleThirdsNumerators_zero, Finset.mem_singleton] at hk
    subst hk
    exact ⟨Nat.zero_lt_one, dvd_zero 2⟩
  | n + 1, k, hk => by
    simp only [middleThirdsNumerators_succ, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton] at hk
    obtain ⟨m, hm, rfl | rfl⟩ := hk
    · obtain ⟨hlt, hdvd⟩ := lt_pow_and_even_of_mem_middleThirdsNumerators hm
      refine ⟨?_, dvd_mul_of_dvd_right hdvd 3⟩
      rw [pow_succ']
      omega
    · obtain ⟨hlt, hdvd⟩ := lt_pow_and_even_of_mem_middleThirdsNumerators hm
      refine ⟨?_, dvd_add (dvd_mul_of_dvd_right hdvd 3) (dvd_refl 2)⟩
      rw [pow_succ']
      omega

private lemma diam_middleThirdsInterval (n k : ℕ) :
    Metric.diam (middleThirdsInterval n k) = (1 / 3 : ℝ) ^ n := by
  rw [middleThirdsInterval_def]
  have hpow : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hle : (k : ℝ) / (3 : ℝ) ^ n ≤ ((k : ℝ) + 1) / (3 : ℝ) ^ n := by
    gcongr
    linarith
  rw [Real.diam_Icc hle]
  calc
    ((k : ℝ) + 1) / (3 : ℝ) ^ n - (k : ℝ) / (3 : ℝ) ^ n
      = 1 / (3 : ℝ) ^ n := by ring
    _ = (1 / 3 : ℝ) ^ n := (one_div_pow 3 n).symm

private lemma nonempty_middleThirdsInterval (n k : ℕ) :
    (middleThirdsInterval n k).Nonempty := by
  rw [middleThirdsInterval_def, Set.nonempty_Icc]
  have hpow : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  gcongr
  linarith

private lemma one_div_pow_le_dist_middleThirdsInterval {n k₁ k₂ : ℕ}
    (hk₁ : k₁ ∈ middleThirdsNumerators n) (hk₂ : k₂ ∈ middleThirdsNumerators n) (hne : k₁ ≠ k₂)
    {x y : ℝ} (hx : x ∈ middleThirdsInterval n k₁) (hy : y ∈ middleThirdsInterval n k₂) :
    (1 / 3 : ℝ) ^ n ≤ dist x y := by
  have hdvd₁ := (lt_pow_and_even_of_mem_middleThirdsNumerators hk₁).2
  have hdvd₂ := (lt_pow_and_even_of_mem_middleThirdsNumerators hk₂).2
  have hpow : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hpos_div : 0 < 1 / (3 : ℝ) ^ n := div_pos zero_lt_one hpow
  rw [middleThirdsInterval_def, Set.mem_Icc] at hx hy
  rw [Real.dist_eq, one_div_pow]
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hgap : k₁ + 2 ≤ k₂ := by omega
    have hgap_r : ((k₁ : ℝ) + 2) / (3 : ℝ) ^ n ≤ (k₂ : ℝ) / (3 : ℝ) ^ n := by
      gcongr
      exact_mod_cast hgap
    have hxy : 1 / (3 : ℝ) ^ n ≤ y - x := by
      calc
        1 / (3 : ℝ) ^ n = ((k₁ : ℝ) + 2) / (3 : ℝ) ^ n - ((k₁ : ℝ) + 1) / (3 : ℝ) ^ n := by ring
        _ ≤ y - x := sub_le_sub (hgap_r.trans hy.1) hx.2
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hxy
  · exact absurd rfl hne
  · have hgap : k₂ + 2 ≤ k₁ := by omega
    have hgap_r : ((k₂ : ℝ) + 2) / (3 : ℝ) ^ n ≤ (k₁ : ℝ) / (3 : ℝ) ^ n := by
      gcongr
      exact_mod_cast hgap
    have hyx : 1 / (3 : ℝ) ^ n ≤ x - y := by
      calc
        1 / (3 : ℝ) ^ n = ((k₂ : ℝ) + 2) / (3 : ℝ) ^ n - ((k₂ : ℝ) + 1) / (3 : ℝ) ^ n := by ring
        _ ≤ x - y := sub_le_sub (hgap_r.trans hx.1) hy.2
    rw [abs_of_nonneg (by linarith)]
    exact hyx

private lemma disjoint_middleThirdsInterval {n k₁ k₂ : ℕ}
    (hk₁ : k₁ ∈ middleThirdsNumerators n) (hk₂ : k₂ ∈ middleThirdsNumerators n) (hne : k₁ ≠ k₂) :
    Disjoint (middleThirdsInterval n k₁) (middleThirdsInterval n k₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hle := one_div_pow_le_dist_middleThirdsInterval hk₁ hk₂ hne hx₁ hx₂
  rw [dist_self] at hle
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ n := by positivity
  linarith

private lemma middleThirdsInterval_injOn (n : ℕ) :
    Set.InjOn (middleThirdsInterval n) (middleThirdsNumerators n) := by
  intro k₁ hk₁ k₂ hk₂ hEq
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_middleThirdsInterval n k₁
  exact Set.disjoint_left.mp (disjoint_middleThirdsInterval hk₁ hk₂ hne) hx (hEq ▸ hx)

private lemma middleThirdsInterval_mul_three_ne_add_two {n k : ℕ}
    (hk : k ∈ middleThirdsNumerators n) :
    middleThirdsInterval (n + 1) (3 * k) ≠ middleThirdsInterval (n + 1) (3 * k + 2) := by
  intro hEq
  have h3k : 3 * k ∈ middleThirdsNumerators (n + 1) :=
    Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩
  have h3k2 : 3 * k + 2 ∈ middleThirdsNumerators (n + 1) :=
    Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩
  have hinj := middleThirdsInterval_injOn (n + 1) h3k h3k2 hEq
  omega

private lemma middleThirdsInterval_mul_three_subset (n k : ℕ) :
    middleThirdsInterval (n + 1) (3 * k) ⊆ middleThirdsInterval n k := by
  rw [middleThirdsInterval_def, middleThirdsInterval_def]
  have hpow : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  refine Set.Icc_subset_Icc ?_ ?_
  · rw [pow_succ']
    push_cast
    exact (mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0)).ge
  · rw [pow_succ']
    push_cast
    calc
      (3 * (k : ℝ) + 1) / (3 * (3 : ℝ) ^ n)
        ≤ (3 * ((k : ℝ) + 1)) / (3 * (3 : ℝ) ^ n) := by gcongr; linarith
      _ = ((k : ℝ) + 1) / (3 : ℝ) ^ n :=
          mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0)

private lemma middleThirdsInterval_mul_three_add_two_subset (n k : ℕ) :
    middleThirdsInterval (n + 1) (3 * k + 2) ⊆ middleThirdsInterval n k := by
  rw [middleThirdsInterval_def, middleThirdsInterval_def]
  have hpow : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  refine Set.Icc_subset_Icc ?_ ?_
  · rw [pow_succ']
    push_cast
    calc
      (k : ℝ) / (3 : ℝ) ^ n = (3 * (k : ℝ)) / (3 * (3 : ℝ) ^ n) :=
          (mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0)).symm
      _ ≤ (3 * (k : ℝ) + 2) / (3 * (3 : ℝ) ^ n) := by gcongr; linarith
  · rw [pow_succ']
    push_cast
    have hnum : 3 * (k : ℝ) + 2 + 1 = 3 * ((k : ℝ) + 1) := by ring
    rw [hnum, mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0)]

private lemma cantorKids_middleThirdsInterval {n k : ℕ} (hk : k ∈ middleThirdsNumerators n) :
    cantorKids middleThirdsCantorFamily n (middleThirdsInterval n k) =
      {middleThirdsInterval (n + 1) (3 * k), middleThirdsInterval (n + 1) (3 * k + 2)} := by
  ext B
  rw [mem_cantorKids_iff, mem_middleThirdsCantorFamily_iff, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨m, hm, rfl⟩, hsub⟩
    simp only [middleThirdsNumerators_succ, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton] at hm
    obtain ⟨k', hk', rfl | rfl⟩ := hm
    · have hk_eq : k' = k := by
        by_contra hne
        obtain ⟨x, hx⟩ := nonempty_middleThirdsInterval (n + 1) (3 * k')
        exact Set.disjoint_left.mp (disjoint_middleThirdsInterval hk' hk hne)
          (middleThirdsInterval_mul_three_subset n k' hx) (hsub hx)
      exact Or.inl (hk_eq ▸ rfl)
    · have hk_eq : k' = k := by
        by_contra hne
        obtain ⟨x, hx⟩ := nonempty_middleThirdsInterval (n + 1) (3 * k' + 2)
        exact Set.disjoint_left.mp (disjoint_middleThirdsInterval hk' hk hne)
          (middleThirdsInterval_mul_three_add_two_subset n k' hx) (hsub hx)
      exact Or.inr (hk_eq ▸ rfl)
  · rintro (rfl | rfl)
    · refine ⟨⟨3 * k, ?_, rfl⟩, middleThirdsInterval_mul_three_subset n k⟩
      exact Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩
    · refine ⟨⟨3 * k + 2, ?_, rfl⟩, middleThirdsInterval_mul_three_add_two_subset n k⟩
      exact Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩

/-- The classical middle-thirds Cantor interval family on `[0, 1]` satisfies
`Dynamics.IsCantorIntervalFamily`. -/
instance instIsCantorIntervalFamilyMiddleThirds :
    IsCantorIntervalFamily middleThirdsCantorFamily where
  isCompactInterval n A hA := by
    obtain ⟨k, hk, rfl⟩ := mem_middleThirdsCantorFamily_iff.mp hA
    have hlt := (lt_pow_and_even_of_mem_middleThirdsNumerators hk).1
    have hpow : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    refine ⟨(k : ℝ) / (3 : ℝ) ^ n, ((k : ℝ) + 1) / (3 : ℝ) ^ n, by positivity, ?_, ?_,
      middleThirdsInterval_def n k⟩
    · gcongr
      linarith
    · rw [div_le_one hpow]
      have hle : k + 1 ≤ 3 ^ n := hlt
      exact_mod_cast hle
  pairwiseDisjoint n A₁ hA₁ A₂ hA₂ hne := by
    obtain ⟨k₁, hk₁, rfl⟩ := mem_middleThirdsCantorFamily_iff.mp hA₁
    obtain ⟨k₂, hk₂, rfl⟩ := mem_middleThirdsCantorFamily_iff.mp hA₂
    have hkne : k₁ ≠ k₂ := fun hEq ↦ hne (hEq ▸ rfl)
    exact disjoint_middleThirdsInterval hk₁ hk₂ hkne
  card_zero := by
    classical
    simp [middleThirdsCantorFamily_def]
  subset_parent n B hB := by
    obtain ⟨m, hm, rfl⟩ := mem_middleThirdsCantorFamily_iff.mp hB
    simp only [middleThirdsNumerators_succ, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton] at hm
    obtain ⟨k, hk, rfl | rfl⟩ := hm
    · exact ⟨middleThirdsInterval n k, mem_middleThirdsCantorFamily_iff.mpr ⟨k, hk, rfl⟩,
        middleThirdsInterval_mul_three_subset n k⟩
    · exact ⟨middleThirdsInterval n k, mem_middleThirdsCantorFamily_iff.mpr ⟨k, hk, rfl⟩,
        middleThirdsInterval_mul_three_add_two_subset n k⟩
  two_le_card_kids n A hA := by
    obtain ⟨k, hk, rfl⟩ := mem_middleThirdsCantorFamily_iff.mp hA
    rw [cantorKids_middleThirdsInterval hk,
      Finset.card_pair (middleThirdsInterval_mul_three_ne_add_two hk)]
  diam_tendsto_zero := by
    have heq : (fun n : ℕ ↦ sSup (Metric.diam '' (middleThirdsCantorFamily n : Set (Set ℝ)))) =
        fun n : ℕ ↦ (1 / 3 : ℝ) ^ n := by
      ext n
      have h0 : 0 ∈ middleThirdsNumerators n := by
        induction n with
        | zero => simp
        | succ m ih => exact Finset.mem_biUnion.mpr ⟨0, ih, by simp⟩
      have himg : Metric.diam '' (middleThirdsCantorFamily n : Set (Set ℝ)) =
          {(1 / 3 : ℝ) ^ n} := by
        ext d
        simp only [Set.mem_image, Finset.mem_coe, mem_middleThirdsCantorFamily_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, ⟨k, _, rfl⟩, rfl⟩
          exact diam_middleThirdsInterval n k
        · rintro rfl
          exact ⟨middleThirdsInterval n 0, ⟨0, h0, rfl⟩, diam_middleThirdsInterval n 0⟩
      rw [himg, csSup_singleton]
    rw [heq]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Explicit positive Hausdorff dimension lower bound
`1 / 4 ≤ dimH (cantorLimitSet middleThirdsCantorFamily)` deduced directly from
`Dynamics.le_dimH_cantorLimitSet` with parameters `ε = 1` and `s = 1 / 4`. -/
theorem one_div_four_le_dimH_middleThirdsCantorFamily :
    (1 / 4 : ℝ≥0∞) ≤ dimH (cantorLimitSet middleThirdsCantorFamily) := by
  have hbound : ENNReal.ofReal (1 / 4 : ℝ) ≤ dimH (cantorLimitSet middleThirdsCantorFamily) := by
    refine le_dimH_cantorLimitSet (ε := 1) (s := 1 / 4) zero_lt_one (by norm_num) ?_ ?_
    · intro n hn A hA Y hY Z hZ hYZ
      obtain ⟨k, hk, rfl⟩ := mem_middleThirdsCantorFamily_iff.mp hA
      have hY_mem := cantorKids_subset middleThirdsCantorFamily n _ hY
      have hZ_mem := cantorKids_subset middleThirdsCantorFamily n _ hZ
      rw [IsCantorIntervalFamily.le_sInf_cantorGrandchildDistSet_iff hY_mem hZ_mem]
      intro Y' hY' Z' hZ' y hy z hz
      obtain ⟨k₁, hk₁, hYk₁⟩ := mem_middleThirdsCantorFamily_iff.mp hY_mem
      obtain ⟨k₂, hk₂, hZk₂⟩ := mem_middleThirdsCantorFamily_iff.mp hZ_mem
      have hkne : k₁ ≠ k₂ := fun hEq ↦ hYZ (by rw [← hYk₁, ← hZk₂, hEq])
      have hyY : y ∈ Y := (mem_cantorKids_iff.mp hY').2 hy
      have hzZ : z ∈ Z := (mem_cantorKids_iff.mp hZ').2 hz
      rw [← hYk₁] at hyY
      rw [← hZk₂] at hzZ
      rw [diam_middleThirdsInterval]
      have hpow_le : ((1 / 3 : ℝ) ^ n) ^ (1 + (1 : ℝ)) ≤ (1 / 3 : ℝ) ^ (n + 1) := by
        have h2 : (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
        rw [h2, Real.rpow_natCast, ← pow_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact hpow_le.trans (one_div_pow_le_dist_middleThirdsInterval hk₁ hk₂ hkne hyY hzZ)
    · intro n _ A hA
      obtain ⟨k, hk, rfl⟩ := mem_middleThirdsCantorFamily_iff.mp hA
      rw [cantorKids_middleThirdsInterval hk,
        Finset.sum_pair (middleThirdsInterval_mul_three_ne_add_two hk),
        diam_middleThirdsInterval, diam_middleThirdsInterval, diam_middleThirdsInterval]
      have hexp : (1 / 4 : ℝ) * (1 + 1) = 1 / 2 := by norm_num
      rw [hexp, pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
      have hhalf : (1 : ℝ) ≤ 2 * (1 / 3 : ℝ) ^ (1 / 2 : ℝ) := by
        have hquarter : (1 / 2 : ℝ) = (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
          have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [hsq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hmono : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 3 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        linarith
      have hpos : 0 ≤ ((1 / 3 : ℝ) ^ n) ^ (1 / 2 : ℝ) := by positivity
      calc
        ((1 / 3 : ℝ) ^ n) ^ (1 / 2 : ℝ) = ((1 / 3 : ℝ) ^ n) ^ (1 / 2 : ℝ) * 1 := (mul_one _).symm
        _ ≤ ((1 / 3 : ℝ) ^ n) ^ (1 / 2 : ℝ) * (2 * (1 / 3 : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hhalf hpos
        _ = ((1 / 3 : ℝ) ^ n) ^ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (1 / 2 : ℝ) +
              ((1 / 3 : ℝ) ^ n) ^ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (1 / 2 : ℝ) := by ring
  have hofReal : ENNReal.ofReal (1 / 4 : ℝ) = (1 / 4 : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
  rwa [hofReal] at hbound

/-- The middle-thirds Cantor limit set `cantorLimitSet middleThirdsCantorFamily` has strictly
positive Hausdorff dimension. -/
theorem dimH_middleThirdsCantorFamily_pos :
    0 < dimH (cantorLimitSet middleThirdsCantorFamily) :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 4) one_div_four_le_dimH_middleThirdsCantorFamily

end MiddleThirdsWitness

end Dynamics
