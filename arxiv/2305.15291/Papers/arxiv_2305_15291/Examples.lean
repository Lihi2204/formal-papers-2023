module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulle G. F. Borges, Rafael C. S. Schouery,
   Flávio K. Miyazawa, "Mathematical Models and Exact Algorithms for the Colored Bin Packing
   Problem", arXiv:2305.15291, https://arxiv.org/abs/2305.15291. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15291.Defs

import Mathlib.Tactic.IntervalCases

/-!
# Illustrative CBPP Benchmark Solution and Optimality Proof

Formalization of the optimal 3-bin solution (`fig:sol1`) and proof of 3-bin optimality for the
illustrative instance `example1` (`tex/preliminaries.tex`, Figures `example1` and `fig:sol1`) of
Yulle G. F. Borges, Rafael C. S. Schouery, and Flávio K. Miyazawa,
*"Mathematical Models and Exact Algorithms for the Colored Bin Packing Problem"*
(`arXiv:2305.15291`, 2023).

## Main declarations

- `Papers.arxiv_2305_15291.example1OptSolution`: explicit 3-bin CBPP partition solution for
  `example1` (`{x₀₀, x₁}`, `{x₀₁, x₂}`, `{x₃}`).
- `Papers.arxiv_2305_15291.example1OptSolution_numBins`: `example1OptSolution.numBins = 3`.
- `Papers.arxiv_2305_15291.example1OptPattern`: explicit 3-pattern CBPP solution for `example1`.
- `Papers.arxiv_2305_15291.example1OptPattern_length`: `example1OptPattern.patterns.length = 3`.
- `Papers.arxiv_2305_15291.example1_min_bins`: every feasible CBPP partition solution for
  `example1` uses at least 3 bins, proved under standard Lean axioms.
- `Papers.arxiv_2305_15291.example1_opt_eq_three`: exact 3-bin optimality statement for
  `example1` under standard Lean axioms.

## Source correspondence

Compiled `tex/preliminaries.tex`:
- Lines 5–53 (`Figure \ref{example1}`): instance `example1` defined in
  `Papers.arxiv_2305_15291.Defs`.
- Lines 55–89 (`Figure \ref{fig:sol1}`): 3-bin optimal solution and optimality proof.

## Formalization Notes

None for Figures `example1` and `fig:sol1`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_15291

open Finset

private def x00 : example1.CopyItem := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
private def x01 : example1.CopyItem := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
private def x10 : example1.CopyItem := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
private def x20 : example1.CopyItem := ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩
private def x30 : example1.CopyItem := ⟨⟨3, by decide⟩, ⟨0, by decide⟩⟩

private lemma copyItem_cases (x : example1.CopyItem) :
    x = x00 ∨ x = x01 ∨ x = x10 ∨ x = x20 ∨ x = x30 := by
  rcases x with ⟨⟨u, hu⟩, ⟨k, hk⟩⟩
  have hu4 : u < 4 := by simpa [example1_m] using hu
  interval_cases u
  · have hk2 : k < 2 := by simpa [example1_demand] using hk
    interval_cases k
    · left; rfl
    · right; left; rfl
  · have hk1 : k < 1 := by simpa [example1_demand] using hk
    interval_cases k
    right; right; left; rfl
  · have hk1 : k < 1 := by simpa [example1_demand] using hk
    interval_cases k
    right; right; right; left; rfl
  · have hk1 : k < 1 := by simpa [example1_demand] using hk
    interval_cases k
    right; right; right; right; rfl

private lemma copyLen_x00 : example1.copyLen x00 = 4 := by rw [CBPPInstance.copyLen_def]; decide
private lemma copyLen_x01 : example1.copyLen x01 = 4 := by rw [CBPPInstance.copyLen_def]; decide
private lemma copyLen_x10 : example1.copyLen x10 = 3 := by rw [CBPPInstance.copyLen_def]; decide
private lemma copyLen_x20 : example1.copyLen x20 = 3 := by rw [CBPPInstance.copyLen_def]; decide
private lemma copyLen_x30 : example1.copyLen x30 = 2 := by rw [CBPPInstance.copyLen_def]; decide

private lemma copyColor_x00 : example1.copyColor x00 = ⟨0, by decide⟩ := by
  rw [CBPPInstance.copyColor_def]; decide

private lemma copyColor_x01 : example1.copyColor x01 = ⟨0, by decide⟩ := by
  rw [CBPPInstance.copyColor_def]; decide

private lemma copyColor_x10 : example1.copyColor x10 = ⟨1, by decide⟩ := by
  rw [CBPPInstance.copyColor_def]; decide

private lemma copyColor_x20 : example1.copyColor x20 = ⟨2, by decide⟩ := by
  rw [CBPPInstance.copyColor_def]; decide

private lemma copyColor_x30 : example1.copyColor x30 = ⟨2, by decide⟩ := by
  rw [CBPPInstance.copyColor_def]; decide

private lemma ne_x00_x01 : x00 ≠ x01 := by decide
private lemma ne_x00_x10 : x00 ≠ x10 := by decide
private lemma ne_x00_x20 : x00 ≠ x20 := by decide
private lemma ne_x00_x30 : x00 ≠ x30 := by decide
private lemma ne_x01_x10 : x01 ≠ x10 := by decide
private lemma ne_x01_x20 : x01 ≠ x20 := by decide
private lemma ne_x01_x30 : x01 ≠ x30 := by decide
private lemma ne_x10_x20 : x10 ≠ x20 := by decide
private lemma ne_x10_x30 : x10 ≠ x30 := by decide
private lemma ne_x20_x30 : x20 ≠ x30 := by decide

private def optBin1 : Finset example1.CopyItem := {x00, x10}
private def optBin2 : Finset example1.CopyItem := {x01, x20}
private def optBin3 : Finset example1.CopyItem := {x30}
private def optParts : Finset (Finset example1.CopyItem) := {optBin1, optBin2, optBin3}

private lemma ne_optBin1_optBin2 : optBin1 ≠ optBin2 := by
  intro h
  have : x00 ∈ optBin2 := h ▸ by simp [optBin1]
  simp [optBin2, ne_x00_x01, ne_x00_x20] at this

private lemma ne_optBin1_optBin3 : optBin1 ≠ optBin3 := by
  intro h
  have : x00 ∈ optBin3 := h ▸ by simp [optBin1]
  simp [optBin3, ne_x00_x30] at this

private lemma ne_optBin2_optBin3 : optBin2 ≠ optBin3 := by
  intro h
  have : x01 ∈ optBin3 := h ▸ by simp [optBin2]
  simp [optBin3, ne_x01_x30] at this

private lemma optParts_unique {B : Finset example1.CopyItem} {x : example1.CopyItem}
    (hB : B ∈ optParts) (hx : x ∈ B) :
    (x ∈ optBin1 → B = optBin1) ∧ (x ∈ optBin2 → B = optBin2) ∧
      (x ∈ optBin3 → B = optBin3) := by
  simp only [optParts, Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> intro hx'
  all_goals first
    | rfl
    | (rcases copyItem_cases x with rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd hx (by decide) | exact absurd hx' (by decide))

private def optFinpartition : Finpartition (Finset.univ : Finset example1.CopyItem) :=
  Finpartition.ofExistsUnique optParts (fun _ _ ↦ Finset.subset_univ _)
    (by
      intro x _
      rcases copyItem_cases x with rfl | rfl | rfl | rfl | rfl
      · exact ⟨optBin1, ⟨by simp [optParts], by simp [optBin1]⟩,
          fun B ⟨hB, hx⟩ ↦ (optParts_unique hB hx).1 (by simp [optBin1])⟩
      · exact ⟨optBin2, ⟨by simp [optParts], by simp [optBin2]⟩,
          fun B ⟨hB, hx⟩ ↦ (optParts_unique hB hx).2.1 (by simp [optBin2])⟩
      · exact ⟨optBin1, ⟨by simp [optParts], by simp [optBin1]⟩,
          fun B ⟨hB, hx⟩ ↦ (optParts_unique hB hx).1 (by simp [optBin1])⟩
      · exact ⟨optBin2, ⟨by simp [optParts], by simp [optBin2]⟩,
          fun B ⟨hB, hx⟩ ↦ (optParts_unique hB hx).2.1 (by simp [optBin2])⟩
      · exact ⟨optBin3, ⟨by simp [optParts], by simp [optBin3]⟩,
          fun B ⟨hB, hx⟩ ↦ (optParts_unique hB hx).2.2 (by simp [optBin3])⟩)
    (by
      simp only [optParts, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · have : x00 ∈ (∅ : Finset example1.CopyItem) := h ▸ by simp [optBin1]
        simp at this
      · have : x01 ∈ (∅ : Finset example1.CopyItem) := h ▸ by simp [optBin2]
        simp at this
      · have : x30 ∈ (∅ : Finset example1.CopyItem) := h ▸ by simp [optBin3]
        simp at this)

private lemma optFinpartition_parts : optFinpartition.parts = optParts :=
  rfl

/-- Explicit optimal 3-bin CBPP partition solution for `example1` (`fig:sol1`), placing
`{x₀₀, x₁}`, `{x₀₁, x₂}`, and `{x₃}` in three separate bins. -/
def example1OptSolution : CBPPPartitionSolution example1 where
  partition := optFinpartition
  length_le := by
    intro B hB
    rw [optFinpartition_parts] at hB
    simp only [optParts, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl
    · rw [CBPPInstance.binLength_def, optBin1, Finset.sum_pair ne_x00_x10,
        copyLen_x00, copyLen_x10, example1_L]
      decide
    · rw [CBPPInstance.binLength_def, optBin2, Finset.sum_pair ne_x01_x20,
        copyLen_x01, copyLen_x20, example1_L]
      decide
    · rw [CBPPInstance.binLength_def, optBin3, Finset.sum_singleton, copyLen_x30, example1_L]
      decide
  alternating := by
    intro B hB
    rw [optFinpartition_parts] at hB
    simp only [optParts, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl
    · rw [CBPPInstance.admitsColorAlternatingPerm_def]
      refine ⟨[x00, x10], ?_, ?_, ?_⟩
      · simp [ne_x00_x10]
      · intro x; simp [optBin1]
      · rw [CBPPInstance.isColorAlternating_cons_cons]
        refine ⟨?_, CBPPInstance.isColorAlternating_singleton _ _⟩
        rw [copyColor_x00, copyColor_x10]
        decide
    · rw [CBPPInstance.admitsColorAlternatingPerm_def]
      refine ⟨[x01, x20], ?_, ?_, ?_⟩
      · simp [ne_x01_x20]
      · intro x; simp [optBin2]
      · rw [CBPPInstance.isColorAlternating_cons_cons]
        refine ⟨?_, CBPPInstance.isColorAlternating_singleton _ _⟩
        rw [copyColor_x01, copyColor_x20]
        decide
    · rw [CBPPInstance.admitsColorAlternatingPerm_def]
      refine ⟨[x30], List.nodup_singleton _, ?_, CBPPInstance.isColorAlternating_singleton _ _⟩
      intro x; simp [optBin3]

/-- The explicit optimal partition solution for `example1` uses 3 bins. -/
theorem example1OptSolution_numBins : example1OptSolution.numBins = 3 := by
  rw [CBPPPartitionSolution.numBins_def]
  change optFinpartition.parts.card = 3
  rw [optFinpartition_parts, optParts, Finset.card_insert_of_notMem,
    Finset.card_pair ne_optBin2_optBin3]
  simp [ne_optBin1_optBin2, ne_optBin1_optBin3]

/-- Explicit optimal 3-pattern CBPP solution for `example1` matching Figure `fig:sol1`:
`[x₀₀, x₁]`, `[x₀₁, x₂]`, and `[x₃]`. -/
def example1OptPattern : CBPPPatternSolution example1 where
  patterns := [[x00, x10], [x01, x20], [x30]]
  valid := by
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · rw [CBPPInstance.isPackingPattern_def]
      refine ⟨by simp [ne_x00_x10], ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [copyLen_x00, copyLen_x10, example1_L]
        decide
      · rw [CBPPInstance.isColorAlternating_cons_cons]
        refine ⟨?_, CBPPInstance.isColorAlternating_singleton _ _⟩
        rw [copyColor_x00, copyColor_x10]
        decide
    · rw [CBPPInstance.isPackingPattern_def]
      refine ⟨by simp [ne_x01_x20], ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [copyLen_x01, copyLen_x20, example1_L]
        decide
      · rw [CBPPInstance.isColorAlternating_cons_cons]
        refine ⟨?_, CBPPInstance.isColorAlternating_singleton _ _⟩
        rw [copyColor_x01, copyColor_x20]
        decide
    · rw [CBPPInstance.isPackingPattern_def]
      refine ⟨List.nodup_singleton _, ?_, CBPPInstance.isColorAlternating_singleton _ _⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [copyLen_x30, example1_L]
      decide
  covers_once := by
    intro x
    change ([x00, x10, x01, x20, x30].count x) = 1
    rcases copyItem_cases x with rfl | rfl | rfl | rfl | rfl <;>
      simp [ne_x00_x01, ne_x00_x10, ne_x00_x20, ne_x00_x30,
        ne_x01_x10, ne_x01_x20, ne_x01_x30, ne_x10_x20, ne_x10_x30, ne_x20_x30,
        ne_x00_x01.symm, ne_x00_x10.symm, ne_x00_x20.symm, ne_x00_x30.symm,
        ne_x01_x10.symm, ne_x01_x20.symm, ne_x01_x30.symm, ne_x10_x20.symm,
        ne_x10_x30.symm, ne_x20_x30.symm]
  nonempty_patterns := by
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> simp

/-- The explicit optimal pattern solution for `example1` has 3 patterns. -/
theorem example1OptPattern_length : example1OptPattern.patterns.length = 3 := by
  rfl

private lemma not_x00_x01_with_extra {B : Finset example1.CopyItem} {y : example1.CopyItem}
    (hlen : example1.binLength B ≤ 8) (hy : 2 ≤ example1.copyLen y)
    (h0y : x00 ≠ y) (h1y : x01 ≠ y)
    (hx00 : x00 ∈ B) (hx01 : x01 ∈ B) (hyB : y ∈ B) : False := by
  have hsub3 : ({x00, x01, y} : Finset example1.CopyItem) ⊆ B := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hsum_le :
      ∑ z ∈ ({x00, x01, y} : Finset example1.CopyItem), example1.copyLen z ≤
        example1.binLength B := by
    rw [CBPPInstance.binLength_def]
    exact Finset.sum_le_sum_of_subset hsub3
  have hsum_eq :
      ∑ z ∈ ({x00, x01, y} : Finset example1.CopyItem), example1.copyLen z =
        4 + (4 + example1.copyLen y) := by
    rw [Finset.sum_insert (by simp [ne_x00_x01, h0y]), Finset.sum_pair h1y,
      copyLen_x00, copyLen_x01]
  omega

private lemma bin_ne_of_x00_x01 {sol : CBPPPartitionSolution example1}
    {B : Finset example1.CopyItem} (hB : B ∈ sol.partition.parts)
    (hx00 : x00 ∈ B) (hx01 : x01 ∈ B) : False := by
  have hlen : example1.binLength B ≤ 8 := by
    simpa [example1_L] using sol.length_le B hB
  have hsub : B = {x00, x01} := by
    apply Finset.Subset.antisymm
    · intro y hyB
      rcases copyItem_cases y with rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · exfalso
        exact not_x00_x01_with_extra hlen (by rw [copyLen_x10]; decide)
          ne_x00_x10 ne_x01_x10 hx00 hx01 hyB
      · exfalso
        exact not_x00_x01_with_extra hlen (by rw [copyLen_x20]; decide)
          ne_x00_x20 ne_x01_x20 hx00 hx01 hyB
      · exfalso
        exact not_x00_x01_with_extra hlen (by rw [copyLen_x30])
          ne_x00_x30 ne_x01_x30 hx00 hx01 hyB
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  have hcardB : B.card = 2 := by
    rw [hsub, Finset.card_pair ne_x00_x01]
  have hcol0 : ({x00, x01} : Finset example1.CopyItem) ⊆
      example1.colorPart B ⟨0, by decide⟩ := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [CBPPInstance.mem_colorPart_iff]
    rcases hz with rfl | rfl
    · exact ⟨hx00, copyColor_x00⟩
    · exact ⟨hx01, copyColor_x01⟩
  have hcol0_card : 2 ≤ (example1.colorPart B ⟨0, by decide⟩).card := by
    calc
      2 = ({x00, x01} : Finset example1.CopyItem).card := (Finset.card_pair ne_x00_x01).symm
      _ ≤ (example1.colorPart B ⟨0, by decide⟩).card := Finset.card_le_card hcol0
  have hcrit := example1.card_colorPart_le_criticalColor B ⟨0, by decide⟩
  have hnec := example1.necessary_colorAlternating B (sol.alternating B hB)
  omega

private lemma not_two_in_bin {B : Finset example1.CopyItem} {c u v : example1.CopyItem}
    (hlen : example1.binLength B ≤ 8) (hc : example1.copyLen c = 4)
    (huv_len : 5 ≤ example1.copyLen u + example1.copyLen v)
    (hcu : c ≠ u) (hcv : c ≠ v) (huv : u ≠ v)
    (hcB : c ∈ B) (huB : u ∈ B) (hvB : v ∈ B) : False := by
  have hsub : ({c, u, v} : Finset example1.CopyItem) ⊆ B := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hsum_le :
      ∑ z ∈ ({c, u, v} : Finset example1.CopyItem), example1.copyLen z ≤
        example1.binLength B := by
    rw [CBPPInstance.binLength_def]
    exact Finset.sum_le_sum_of_subset hsub
  have hsum_eq :
      ∑ z ∈ ({c, u, v} : Finset example1.CopyItem), example1.copyLen z =
        example1.copyLen c + (example1.copyLen u + example1.copyLen v) := by
    rw [Finset.sum_insert (by simp [hcu, hcv]), Finset.sum_pair huv]
  omega

/-- Every feasible CBPP partition solution for `example1` uses at least 3 bins. -/
theorem example1_min_bins (sol : CBPPPartitionSolution example1) : 3 ≤ sol.numBins := by
  by_contra hlt
  have hle : sol.numBins ≤ 2 := by omega
  rw [CBPPPartitionSolution.numBins_def] at hle
  obtain ⟨B00, hB00, hx00⟩ := sol.partition.exists_mem (Finset.mem_univ x00)
  obtain ⟨B01, hB01, hx01⟩ := sol.partition.exists_mem (Finset.mem_univ x01)
  have hBne : B00 ≠ B01 := fun heq ↦ bin_ne_of_x00_x01 hB00 hx00 (heq ▸ hx01)
  have hparts_sub : ({B00, B01} : Finset (Finset example1.CopyItem)) ⊆ sol.partition.parts := by
    intro B hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl <;> assumption
  have hparts_eq : ({B00, B01} : Finset (Finset example1.CopyItem)) = sol.partition.parts := by
    apply Finset.eq_of_subset_of_card_le hparts_sub
    rw [Finset.card_pair hBne]
    exact hle
  have hmem_pair : ∀ x : example1.CopyItem, x ∈ B00 ∨ x ∈ B01 := by
    intro x
    obtain ⟨B, hB, hxB⟩ := sol.partition.exists_mem (Finset.mem_univ x)
    rw [← hparts_eq, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · exact Or.inl hxB
    · exact Or.inr hxB
  have hlen0 : example1.binLength B00 ≤ 8 := by
    simpa [example1_L] using sol.length_le B00 hB00
  have hlen1 : example1.binLength B01 ≤ 8 := by
    simpa [example1_L] using sol.length_le B01 hB01
  have h12 : 5 ≤ example1.copyLen x10 + example1.copyLen x20 := by
    rw [copyLen_x10, copyLen_x20]; decide
  have h13 : 5 ≤ example1.copyLen x10 + example1.copyLen x30 := by
    rw [copyLen_x10, copyLen_x30]
  have h23 : 5 ≤ example1.copyLen x20 + example1.copyLen x30 := by
    rw [copyLen_x20, copyLen_x30]
  rcases hmem_pair x10 with h1 | h1 <;>
    rcases hmem_pair x20 with h2 | h2 <;>
    rcases hmem_pair x30 with h3 | h3
  · exact not_two_in_bin hlen0 copyLen_x00 h12 ne_x00_x10 ne_x00_x20 ne_x10_x20 hx00 h1 h2
  · exact not_two_in_bin hlen0 copyLen_x00 h12 ne_x00_x10 ne_x00_x20 ne_x10_x20 hx00 h1 h2
  · exact not_two_in_bin hlen0 copyLen_x00 h13 ne_x00_x10 ne_x00_x30 ne_x10_x30 hx00 h1 h3
  · exact not_two_in_bin hlen1 copyLen_x01 h23 ne_x01_x20 ne_x01_x30 ne_x20_x30 hx01 h2 h3
  · exact not_two_in_bin hlen0 copyLen_x00 h23 ne_x00_x20 ne_x00_x30 ne_x20_x30 hx00 h2 h3
  · exact not_two_in_bin hlen1 copyLen_x01 h13 ne_x01_x10 ne_x01_x30 ne_x10_x30 hx01 h1 h3
  · exact not_two_in_bin hlen1 copyLen_x01 h12 ne_x01_x10 ne_x01_x20 ne_x10_x20 hx01 h1 h2
  · exact not_two_in_bin hlen1 copyLen_x01 h12 ne_x01_x10 ne_x01_x20 ne_x10_x20 hx01 h1 h2

/-- The optimal number of bins for `example1` is exactly 3. -/
theorem example1_opt_eq_three :
    (∃ sol : CBPPPartitionSolution example1, sol.numBins = 3) ∧
      ∀ sol : CBPPPartitionSolution example1, 3 ≤ sol.numBins :=
  ⟨⟨example1OptSolution, example1OptSolution_numBins⟩, example1_min_bins⟩

end Papers.arxiv_2305_15291
