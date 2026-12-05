module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Marrelec, A. Giron, "Inferring the
   finest pattern of mutual independence from data", arXiv:2306.12984 (v1),
   https://arxiv.org/abs/2306.12984v1, DOI: https://doi.org/10.1007/s00362-023-01455-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Partition.Coatomic
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2306_12984.Defs

import PaperLib.Combinatorics.Enumerative.AssociatedStirling
import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Worked Partition-Lattice Examples, Enumerative Tables, and Applied Reconstructions

This module formalizes the worked partition-lattice examples, enumerative tables, applied data
reconstructions, and upper-interval erratum from G. Marrelec and A. Giron, *Inferring the finest
pattern of mutual independence from data*, `arXiv:2306.12984v1` (DOI
`10.1007/s00362-023-01455-8`, *Statistical Papers* 65, 1677–1702 (2024)), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Partition-lattice examples (`fig1TopFinest`, `δ₁₂₃_₄`, `δ₁₂₄_₃`, `δ₁₂_₃₄`,
   `fig1BotFinest`, Figure 1)**:
   - On `Fin 4`, the finest pattern `fig1TopFinest = {{0, 1}, {2}, {3}}` (`12 | 3 | 4`) has `3`
     blocks, lies below `3` coatoms out of the `7` bipartitions of `Fin 4`, and satisfies
     `δ₁₂₃_₄ ⊓ δ₁₂₄_₃ ⊓ δ₁₂_₃₄ = fig1TopFinest`.
   - On `Fin 6`, the finest pattern `fig1BotFinest = {{0}, {1, 2}, {3, 4}, {5}}`
     (`1 | 23 | 45 | 6`) has `4` blocks, lies below `7` coatoms out of the `31` bipartitions of
     `Fin 6`, and is recovered as the infimum of all coatoms above it.
2. **Enumerative counts (`table1_bell_values`, `table1_stirlingSecond_two_values`, Table 1)**:
   exact Bell numbers `Nat.bell n` and 2-block Stirling numbers `Nat.stirlingSecond n 2` for
   $n \in \{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20\}$.
3. **Applied partition reconstructions (`hivInferredPartition`, `sepAcceptedSet`,
   `sepInferredPartition`, Sections 5–6 and Table 3)**:
   - On `Fin 6` (HIV study), the single non-rejected bipartition `12356 | 4` yields
     `finInferredFinestMutualIndep {hivInferredPartition} = hivInferredPartition`.
   - On `Fin 10` (SEP brain recordings), the 7 non-rejected bipartitions in Table 3 have infimum
     `sepInferredPartition = {{0, 1, 2, 3, 4, 5, 7}, {6}, {8}, {9}}` (`1234568 | 7 | 9 | 10`).
4. **Upper-interval erratum (`erratum1_upperInterval_fin4`, `manuscript.tex:281`)**:
   the prose list of patterns above `12 | 3 | 4` on `Fin 4` lists 4 partitions and omits the top
   partition `⊤ = 1234` (the true cardinality is `5 = Nat.bell 3`).

## Main declarations

- `Papers.arxiv_2306_12984.twoBlockOfSubset`: 2-block `Finpartition` induced by a nonempty
  proper subset of `Fin n`.
- `Papers.arxiv_2306_12984.fig1TopFinest`, `Papers.arxiv_2306_12984.δ₁₂₃_₄`,
  `Papers.arxiv_2306_12984.δ₁₂₄_₃`, `Papers.arxiv_2306_12984.δ₁₂_₃₄`,
  `Papers.arxiv_2306_12984.twoBlockPartitions_above_fig1TopFinest_eq`,
  `Papers.arxiv_2306_12984.inf_fig1TopCoatoms_eq`,
  `Papers.arxiv_2306_12984.erratum1_upperInterval_fin4`: top `Fin 4` example and Erratum 1.
- `Papers.arxiv_2306_12984.fig1BotFinest`,
  `Papers.arxiv_2306_12984.inf_twoBlockPartitions_above_fig1BotFinest`: bottom `Fin 6` example.
- `Papers.arxiv_2306_12984.table1_bell_values`,
  `Papers.arxiv_2306_12984.table1_stirlingSecond_two_values`: exact Bell and Stirling numbers.
- `Papers.arxiv_2306_12984.hivInferredPartition`,
  `Papers.arxiv_2306_12984.finInferredFinestMutualIndep_hiv`,
  `Papers.arxiv_2306_12984.sepAcceptedSet`, `Papers.arxiv_2306_12984.sepInferredPartition`,
  `Papers.arxiv_2306_12984.finInferredFinestMutualIndep_sep`: applied reconstructions.

## Source correspondence

- `manuscript.tex` (`arXiv:2306.12984v1`):
  - Figure 1 (`\label{fig:Pi:ex}`, lines 124–241), line 329, and Equation (9) (line 394):
    `fig1TopFinest`, `δ₁₂₃_₄`, `δ₁₂₄_₃`, `δ₁₂_₃₄`,
    `twoBlockPartitions_above_fig1TopFinest_eq`, `inf_fig1TopCoatoms_eq`, `fig1BotFinest`,
    `inf_twoBlockPartitions_above_fig1BotFinest`.
  - Table 1 (`\label{tab:bell-stirling}`, lines 568–577): `table1_bell_values`,
    `table1_stirlingSecond_two_values`.
  - Section 5 (`\label{s:hiv}`, lines 464–498): `hivInferredPartition`,
    `finInferredFinestMutualIndep_hiv`.
  - Section 6 (`\label{s:rd}`, Table 3 `\label{tab:analyse:res}`, Equation (11), lines 499–556):
    `sepBipartition1`–`sepBipartition7`, `sepAcceptedSet`, `sepInferredPartition`,
    `finInferredFinestMutualIndep_sep`.
  - Erratum 1 (`manuscript.tex:281`): `erratum1_upperInterval_fin4`.

## Formalization Notes

- `manuscript.tex:281`: lists 4 partitions in $\Pi(X)$ above `12 | 3 | 4` on `Fin 4`, omitting the
  trivial one-block partition `1234` (`⊤`), whereas `#{π | 12 | 3 | 4 ≤ π} = 5 = Nat.bell 3`.
-/

public section

namespace Papers.arxiv_2306_12984

open Finset Set

/-! ### 1. Bipartition-Construction Helpers -/

section Helpers

/-- The 2-block `Finpartition` of `Finset.univ : Finset (Fin n)` with blocks `a` and
`Finset.univ \ a`, for `a ≠ ∅` and `a ≠ Finset.univ`. -/
@[expose] noncomputable def twoBlockOfSubset {n : ℕ} (a : Finset (Fin n))
    (ha : a ≠ ∅) (_hac : a ≠ Finset.univ) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.splitPartition Finset.univ a (Finset.nonempty_iff_ne_empty.mpr ha)
    (Finset.subset_univ a)

/-- Definitional unfolding of `twoBlockOfSubset`. -/
theorem twoBlockOfSubset_def {n : ℕ} (a : Finset (Fin n))
    (ha : a ≠ ∅) (hac : a ≠ Finset.univ) :
    twoBlockOfSubset a ha hac =
      Finpartition.splitPartition Finset.univ a (Finset.nonempty_iff_ne_empty.mpr ha)
        (Finset.subset_univ a) :=
  rfl

private lemma sdiff_nonempty_of_ne_univ {n : ℕ} {a : Finset (Fin n)} (hac : a ≠ Finset.univ) :
    (Finset.univ \ a).Nonempty :=
  Finset.sdiff_nonempty.mpr fun hsub ↦ hac (Finset.Subset.antisymm (Finset.subset_univ a) hsub)

@[simp, grind =]
theorem parts_twoBlockOfSubset {n : ℕ} (a : Finset (Fin n))
    (ha : a ≠ ∅) (hac : a ≠ Finset.univ) :
    (twoBlockOfSubset a ha hac).parts = {a, Finset.univ \ a} :=
  Finpartition.parts_splitPartition (sdiff_nonempty_of_ne_univ hac)

/-- Membership of `twoBlockOfSubset a ha hac` in `Finpartition.twoBlockPartitions Finset.univ`. -/
theorem twoBlockOfSubset_mem_twoBlockPartitions {n : ℕ} (a : Finset (Fin n))
    (ha : a ≠ ∅) (hac : a ≠ Finset.univ) :
    twoBlockOfSubset a ha hac ∈ Finpartition.twoBlockPartitions (Finset.univ : Finset (Fin n)) := by
  rw [← Finpartition.isCoatom_iff_mem_twoBlockPartitions,
    Finpartition.isCoatom_iff_card_parts_eq_two, parts_twoBlockOfSubset, Finset.card_pair]
  intro heq
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr ha
  have hx' : x ∈ Finset.univ \ a := heq ▸ hx
  exact (Finset.mem_sdiff.mp hx').2 hx

/-- Refinement criterion into `twoBlockOfSubset a ha hac`. -/
theorem le_twoBlockOfSubset_of_forall {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {a : Finset (Fin n)}
    (ha : a ≠ ∅) (hac : a ≠ Finset.univ)
    (h : ∀ B ∈ P.parts, B ⊆ a ∨ B ⊆ Finset.univ \ a) :
    P ≤ twoBlockOfSubset a ha hac := by
  intro B hB
  rcases h B hB with hBa | hBac
  · exact ⟨a, by rw [parts_twoBlockOfSubset]; exact Finset.mem_insert_self _ _, hBa⟩
  · exact ⟨Finset.univ \ a,
      by rw [parts_twoBlockOfSubset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      hBac⟩

end Helpers

/-! ### 2. Lattice Examples on `Fin 4` and `Fin 6` and Upper-Interval Erratum -/

section LatticeExamples

/-- The 3-block partition `{{0, 1}, {2}, {3}}` (`12 | 3 | 4`) of `Fin 4`. -/
@[expose] def fig1TopFinest : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0, 1}, {2}, {3}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    have hA' := Finset.mem_coe.mp hA
    have hB' := Finset.mem_coe.mp hB
    revert A B hA' hB' hAB
    decide
  sup_parts := by decide
  bot_notMem := by decide

@[simp, grind =]
theorem fig1TopFinest_parts : fig1TopFinest.parts = {{0, 1}, {2}, {3}} :=
  rfl

/-- `fig1TopFinest` has `3` blocks. -/
theorem card_fig1TopFinest_parts : #fig1TopFinest.parts = 3 := by
  decide

/-- There are `7` bipartitions (2-block partitions) of `Fin 4`. -/
theorem card_twoBlockPartitions_fin4 :
    #(Finpartition.twoBlockPartitions (Finset.univ : Finset (Fin 4))) = 7 := by
  rw [Finpartition.card_twoBlockPartitions Finset.univ_nonempty]
  decide

/-- There are `3` bipartitions of the 3-element block set `fig1TopFinest.parts`. -/
theorem card_twoBlockPartitions_fig1TopFinest_parts :
    #(Finpartition.twoBlockPartitions fig1TopFinest.parts) = 3 := by
  rw [Finpartition.card_twoBlockPartitions (by decide : fig1TopFinest.parts.Nonempty),
    card_fig1TopFinest_parts]
  decide

/-- The 2-block partition `{{0, 1, 2}, {3}}` (`123 | 4`) of `Fin 4`. -/
@[expose] noncomputable def δ₁₂₃_₄ : Finpartition (Finset.univ : Finset (Fin 4)) :=
  twoBlockOfSubset {0, 1, 2} (by decide) (by decide)

/-- The 2-block partition `{{0, 1, 3}, {2}}` (`124 | 3`) of `Fin 4`. -/
@[expose] noncomputable def δ₁₂₄_₃ : Finpartition (Finset.univ : Finset (Fin 4)) :=
  twoBlockOfSubset {0, 1, 3} (by decide) (by decide)

/-- The 2-block partition `{{0, 1}, {2, 3}}` (`12 | 34`) of `Fin 4`. -/
@[expose] noncomputable def δ₁₂_₃₄ : Finpartition (Finset.univ : Finset (Fin 4)) :=
  twoBlockOfSubset {0, 1} (by decide) (by decide)

@[simp, grind =]
theorem δ₁₂₃_₄_parts : δ₁₂₃_₄.parts = {{0, 1, 2}, {3}} := by
  rw [δ₁₂₃_₄, parts_twoBlockOfSubset]
  decide

@[simp, grind =]
theorem δ₁₂₄_₃_parts : δ₁₂₄_₃.parts = {{0, 1, 3}, {2}} := by
  rw [δ₁₂₄_₃, parts_twoBlockOfSubset]
  decide

@[simp, grind =]
theorem δ₁₂_₃₄_parts : δ₁₂_₃₄.parts = {{0, 1}, {2, 3}} := by
  rw [δ₁₂_₃₄, parts_twoBlockOfSubset]
  decide

/-- Each of `δ₁₂₃_₄`, `δ₁₂₄_₃`, `δ₁₂_₃₄` is a 2-block partition of `Fin 4`. -/
theorem fig1TopCoatoms_mem_twoBlockPartitions :
    δ₁₂₃_₄ ∈ Finpartition.twoBlockPartitions (Finset.univ : Finset (Fin 4)) ∧
      δ₁₂₄_₃ ∈ Finpartition.twoBlockPartitions (Finset.univ : Finset (Fin 4)) ∧
      δ₁₂_₃₄ ∈ Finpartition.twoBlockPartitions (Finset.univ : Finset (Fin 4)) :=
  ⟨twoBlockOfSubset_mem_twoBlockPartitions _ _ _,
   twoBlockOfSubset_mem_twoBlockPartitions _ _ _,
   twoBlockOfSubset_mem_twoBlockPartitions _ _ _⟩

/-- `fig1TopFinest` refines `δ₁₂₃_₄`, `δ₁₂₄_₃`, and `δ₁₂_₃₄`. -/
theorem fig1TopFinest_le_coatoms :
    fig1TopFinest ≤ δ₁₂₃_₄ ∧ fig1TopFinest ≤ δ₁₂₄_₃ ∧ fig1TopFinest ≤ δ₁₂_₃₄ := by
  refine ⟨le_twoBlockOfSubset_of_forall _ _ ?_, le_twoBlockOfSubset_of_forall _ _ ?_,
    le_twoBlockOfSubset_of_forall _ _ ?_⟩
  all_goals
    simp only [fig1TopFinest_parts, Finset.mem_insert, Finset.mem_singleton]
    rintro B (rfl | rfl | rfl) <;> decide

private lemma fin4_mem_upperInterval_iff (π : Finpartition (Finset.univ : Finset (Fin 4))) :
    fig1TopFinest ≤ π ↔
      π ∈ ({fig1TopFinest, δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄, ⊤} :
        Finset (Finpartition (Finset.univ : Finset (Fin 4)))) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hle
    have h01_sub : ({0, 1} : Finset (Fin 4)) ⊆ π.part 0 := by
      have h0 : ({0, 1} : Finset (Fin 4)) ∈ fig1TopFinest.parts := by simp
      obtain ⟨C, hC, hsub⟩ := hle h0
      have h0C : (0 : Fin 4) ∈ C := hsub (by decide)
      rwa [π.part_eq_of_mem hC h0C]
    have h0_mem : (0 : Fin 4) ∈ π.part 0 := h01_sub (by decide)
    have h1_mem : (1 : Fin 4) ∈ π.part 0 := h01_sub (by decide)
    by_cases h2 : (2 : Fin 4) ∈ π.part 0
    · by_cases h3 : (3 : Fin 4) ∈ π.part 0
      · right; right; right; right
        have hall : π.part 0 = Finset.univ := by
          ext x; fin_cases x <;> simp [h0_mem, h1_mem, h2, h3]
        apply Finpartition.ext
        ext C
        simp only [Finpartition.parts_top (by decide : (Finset.univ : Finset (Fin 4)) ≠ ⊥),
          Finset.mem_singleton]
        constructor
        · intro hC
          obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hC
          have hC_eq : C = π.part x := (π.part_eq_of_mem hC hx).symm
          have hx0 : x ∈ π.part 0 := by rw [hall]; exact Finset.mem_univ x
          rw [hC_eq, π.part_eq_of_mem (π.part_mem.mpr (Finset.mem_univ 0)) hx0, hall]
        · rintro rfl
          convert π.part_mem.mpr (Finset.mem_univ 0)
          exact hall.symm
      · right; left
        have hp0 : π.part 0 = {0, 1, 2} := by
          ext x; fin_cases x <;> simp [h0_mem, h1_mem, h2, h3]
        have hp3 : π.part 3 = {3} := by
          ext x
          have h3_mem : (3 : Fin 4) ∈ π.part 3 := π.mem_part (Finset.mem_univ 3)
          have h03 : (0 : Fin 4) ∉ π.part 3 := fun h03 ↦
            h3 ((π.eq_of_mem_parts (π.part_mem.mpr (Finset.mem_univ 3))
              (π.part_mem.mpr (Finset.mem_univ 0)) h03 h0_mem) ▸ h3_mem)
          have h13 : (1 : Fin 4) ∉ π.part 3 := fun h13 ↦
            h3 ((π.eq_of_mem_parts (π.part_mem.mpr (Finset.mem_univ 3))
              (π.part_mem.mpr (Finset.mem_univ 0)) h13 h1_mem) ▸ h3_mem)
          have h23 : (2 : Fin 4) ∉ π.part 3 := fun h23 ↦
            h3 ((π.eq_of_mem_parts (π.part_mem.mpr (Finset.mem_univ 3))
              (π.part_mem.mpr (Finset.mem_univ 0)) h23 h2) ▸ h3_mem)
          fin_cases x <;> simp [h03, h13, h23, h3_mem]
        apply Finpartition.ext
        ext C
        rw [δ₁₂₃_₄_parts, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hC
          obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hC
          have hC_eq : C = π.part x := (π.part_eq_of_mem hC hx).symm
          fin_cases x
          · left; exact hC_eq.trans hp0
          · left
            have : π.part 1 = π.part 0 :=
              π.part_eq_of_mem (π.part_mem.mpr (Finset.mem_univ 0)) h1_mem
            exact hC_eq.trans (this.trans hp0)
          · left
            have : π.part 2 = π.part 0 :=
              π.part_eq_of_mem (π.part_mem.mpr (Finset.mem_univ 0)) h2
            exact hC_eq.trans (this.trans hp0)
          · right; exact hC_eq.trans hp3
        · rintro (rfl | rfl)
          · rw [← hp0]; exact π.part_mem.mpr (Finset.mem_univ 0)
          · rw [← hp3]; exact π.part_mem.mpr (Finset.mem_univ 3)
    · by_cases h3 : (3 : Fin 4) ∈ π.part 0
      · right; right; left
        have hp0 : π.part 0 = {0, 1, 3} := by
          ext x; fin_cases x <;> simp [h0_mem, h1_mem, h2, h3]
        have hp2 : π.part 2 = {2} := by
          ext x
          have h2_mem : (2 : Fin 4) ∈ π.part 2 := π.mem_part (Finset.mem_univ 2)
          have h02 : (0 : Fin 4) ∉ π.part 2 := fun h02 ↦
            h2 ((π.eq_of_mem_parts (π.part_mem.mpr (Finset.mem_univ 2))
              (π.part_mem.mpr (Finset.mem_univ 0)) h02 h0_mem) ▸ h2_mem)
          have h12 : (1 : Fin 4) ∉ π.part 2 := fun h12 ↦
            h2 ((π.eq_of_mem_parts (π.part_mem.mpr (Finset.mem_univ 2))
              (π.part_mem.mpr (Finset.mem_univ 0)) h12 h1_mem) ▸ h2_mem)
          have h32 : (3 : Fin 4) ∉ π.part 2 := fun h32 ↦
            h2 ((π.eq_of_mem_parts (π.part_mem.mpr (Finset.mem_univ 2))
              (π.part_mem.mpr (Finset.mem_univ 0)) h32 h3) ▸ h2_mem)
          fin_cases x <;> simp [h02, h12, h2_mem, h32]
        apply Finpartition.ext
        ext C
        rw [δ₁₂₄_₃_parts, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hC
          obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hC
          have hC_eq : C = π.part x := (π.part_eq_of_mem hC hx).symm
          fin_cases x
          · left; exact hC_eq.trans hp0
          · left
            have : π.part 1 = π.part 0 :=
              π.part_eq_of_mem (π.part_mem.mpr (Finset.mem_univ 0)) h1_mem
            exact hC_eq.trans (this.trans hp0)
          · right; exact hC_eq.trans hp2
          · left
            have : π.part 3 = π.part 0 :=
              π.part_eq_of_mem (π.part_mem.mpr (Finset.mem_univ 0)) h3
            exact hC_eq.trans (this.trans hp0)
        · rintro (rfl | rfl)
          · rw [← hp0]; exact π.part_mem.mpr (Finset.mem_univ 0)
          · rw [← hp2]; exact π.part_mem.mpr (Finset.mem_univ 2)
      · have hp0 : π.part 0 = {0, 1} := by
          ext x; fin_cases x <;> simp [h0_mem, h1_mem, h2, h3]
        have h2_mem : (2 : Fin 4) ∈ π.part 2 := π.mem_part (Finset.mem_univ 2)
        have h3_mem : (3 : Fin 4) ∈ π.part 3 := π.mem_part (Finset.mem_univ 3)
        have h0_not_2 : (0 : Fin 4) ∉ π.part 2 := fun h02 ↦
          h2 ((π.eq_of_mem_parts (π.part_mem.mpr (Finset.mem_univ 2))
            (π.part_mem.mpr (Finset.mem_univ 0)) h02 h0_mem) ▸ h2_mem)
        have h1_not_2 : (1 : Fin 4) ∉ π.part 2 := fun h12 ↦
          h2 ((π.eq_of_mem_parts (π.part_mem.mpr (Finset.mem_univ 2))
            (π.part_mem.mpr (Finset.mem_univ 0)) h12 h1_mem) ▸ h2_mem)
        by_cases h32 : (3 : Fin 4) ∈ π.part 2
        · right; right; right; left
          have hp2 : π.part 2 = {2, 3} := by
            ext x; fin_cases x <;> simp [h0_not_2, h1_not_2, h2_mem, h32]
          apply Finpartition.ext
          ext C
          rw [δ₁₂_₃₄_parts, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hC
            obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hC
            have hC_eq : C = π.part x := (π.part_eq_of_mem hC hx).symm
            fin_cases x
            · left; exact hC_eq.trans hp0
            · left
              have : π.part 1 = π.part 0 :=
                π.part_eq_of_mem (π.part_mem.mpr (Finset.mem_univ 0)) h1_mem
              exact hC_eq.trans (this.trans hp0)
            · right; exact hC_eq.trans hp2
            · right
              have : π.part 3 = π.part 2 :=
                π.part_eq_of_mem (π.part_mem.mpr (Finset.mem_univ 2)) h32
              exact hC_eq.trans (this.trans hp2)
          · rintro (rfl | rfl)
            · rw [← hp0]; exact π.part_mem.mpr (Finset.mem_univ 0)
            · rw [← hp2]; exact π.part_mem.mpr (Finset.mem_univ 2)
        · left
          have hp2 : π.part 2 = {2} := by
            ext x; fin_cases x <;> simp [h0_not_2, h1_not_2, h2_mem, h32]
          have h0_not_3 : (0 : Fin 4) ∉ π.part 3 := fun h03 ↦
            h3 ((π.eq_of_mem_parts (π.part_mem.mpr (Finset.mem_univ 3))
              (π.part_mem.mpr (Finset.mem_univ 0)) h03 h0_mem) ▸ h3_mem)
          have h1_not_3 : (1 : Fin 4) ∉ π.part 3 := fun h13 ↦
            h3 ((π.eq_of_mem_parts (π.part_mem.mpr (Finset.mem_univ 3))
              (π.part_mem.mpr (Finset.mem_univ 0)) h13 h1_mem) ▸ h3_mem)
          have h2_not_3 : (2 : Fin 4) ∉ π.part 3 := fun h23 ↦
            h32 ((π.eq_of_mem_parts (π.part_mem.mpr (Finset.mem_univ 3))
              (π.part_mem.mpr (Finset.mem_univ 2)) h23 h2_mem) ▸ h3_mem)
          have hp3 : π.part 3 = {3} := by
            ext x; fin_cases x <;> simp [h0_not_3, h1_not_3, h2_not_3, h3_mem]
          apply Finpartition.ext
          ext C
          rw [fig1TopFinest_parts, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hC
            obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hC
            have hC_eq : C = π.part x := (π.part_eq_of_mem hC hx).symm
            fin_cases x
            · left; exact hC_eq.trans hp0
            · left
              have : π.part 1 = π.part 0 :=
                π.part_eq_of_mem (π.part_mem.mpr (Finset.mem_univ 0)) h1_mem
              exact hC_eq.trans (this.trans hp0)
            · right; left; exact hC_eq.trans hp2
            · right; right; exact hC_eq.trans hp3
          · rintro (rfl | rfl | rfl)
            · rw [← hp0]; exact π.part_mem.mpr (Finset.mem_univ 0)
            · rw [← hp2]; exact π.part_mem.mpr (Finset.mem_univ 2)
            · rw [← hp3]; exact π.part_mem.mpr (Finset.mem_univ 3)
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact le_rfl
    · exact fig1TopFinest_le_coatoms.1
    · exact fig1TopFinest_le_coatoms.2.1
    · exact fig1TopFinest_le_coatoms.2.2
    · exact le_top

/-- The 2-block partitions of `Fin 4` coarsening `fig1TopFinest` are precisely
`{δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄}`. -/
theorem twoBlockPartitions_above_fig1TopFinest_eq :
    (Finpartition.twoBlockPartitions (Finset.univ : Finset (Fin 4))).filter
        (fig1TopFinest ≤ ·) = {δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄} := by
  ext Q
  simp only [Finset.mem_filter, fin4_mem_upperInterval_iff, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h2b, rfl | rfl | rfl | rfl | rfl⟩
    · have hc : #fig1TopFinest.parts = 2 := Finpartition.mem_twoBlockPartitions_iff.mp h2b
      rw [card_fig1TopFinest_parts] at hc
      omega
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · have hc : #(⊤ : Finpartition (Finset.univ : Finset (Fin 4))).parts = 2 :=
        Finpartition.mem_twoBlockPartitions_iff.mp h2b
      rw [Finpartition.parts_top (by decide : (Finset.univ : Finset (Fin 4)) ≠ ⊥),
        Finset.card_singleton] at hc
      omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨fig1TopCoatoms_mem_twoBlockPartitions.1, Or.inr (Or.inl rfl)⟩
    · exact ⟨fig1TopCoatoms_mem_twoBlockPartitions.2.1, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨fig1TopCoatoms_mem_twoBlockPartitions.2.2, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

/-- The infimum of the three coatoms above `fig1TopFinest` recovers `fig1TopFinest`. -/
theorem inf_fig1TopCoatoms_eq :
    δ₁₂₃_₄ ⊓ δ₁₂₄_₃ ⊓ δ₁₂_₃₄ = fig1TopFinest := by
  have h1 : (Finpartition.twoBlockPartitions (Finset.univ : Finset (Fin 4))).filter
      (fig1TopFinest ≤ ·) = {δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄} :=
    twoBlockPartitions_above_fig1TopFinest_eq
  have h2 := Finpartition.inf_twoBlockPartitions_above_eq fig1TopFinest
  rw [h1, Finset.inf_insert, Finset.inf_insert, Finset.inf_singleton, id_eq, id_eq, id_eq,
    ← inf_assoc] at h2
  exact h2

/-- **Upper-interval count above `12 | 3 | 4` on `Fin 4`**: the upper set
`{π : Finpartition (Finset.univ : Finset (Fin 4)) | fig1TopFinest ≤ π}` has cardinality
`5 = Nat.bell 3` and equals `{fig1TopFinest, δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄, ⊤}`, whereas the 4-element
set `{fig1TopFinest, δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄}` omits `⊤` and has cardinality `4 ≠ 5`. -/
theorem erratum1_upperInterval_fin4 :
    (Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin 4)) ↦
        fig1TopFinest ≤ π)) = {fig1TopFinest, δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄, ⊤} ∧
      #(Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin 4)) ↦
        fig1TopFinest ≤ π)) = 5 ∧
      Nat.bell 3 = 5 ∧
      #({fig1TopFinest, δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄} :
        Finset (Finpartition (Finset.univ : Finset (Fin 4)))) = 4 ∧
      (⊤ : Finpartition (Finset.univ : Finset (Fin 4))) ∉
        ({fig1TopFinest, δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄} :
          Finset (Finpartition (Finset.univ : Finset (Fin 4)))) := by
  have hbell3 : Nat.bell 3 = 5 := by
    rw [Nat.bell_eq_sum_stirlingSecond]
    decide
  have hset : (Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin 4)) ↦
      fig1TopFinest ≤ π)) = {fig1TopFinest, δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄, ⊤} := by
    ext π
    simp [fin4_mem_upperInterval_iff]
  have htop_parts : (⊤ : Finpartition (Finset.univ : Finset (Fin 4))).parts = {Finset.univ} :=
    Finpartition.parts_top (by decide : (Finset.univ : Finset (Fin 4)) ≠ ⊥)
  have hne_0_1 : fig1TopFinest ≠ δ₁₂₃_₄ := fun h ↦ by
    have := congrArg Finpartition.parts h; rw [fig1TopFinest_parts, δ₁₂₃_₄_parts] at this
    revert this; decide
  have hne_0_2 : fig1TopFinest ≠ δ₁₂₄_₃ := fun h ↦ by
    have := congrArg Finpartition.parts h; rw [fig1TopFinest_parts, δ₁₂₄_₃_parts] at this
    revert this; decide
  have hne_0_3 : fig1TopFinest ≠ δ₁₂_₃₄ := fun h ↦ by
    have := congrArg Finpartition.parts h; rw [fig1TopFinest_parts, δ₁₂_₃₄_parts] at this
    revert this; decide
  have hne_0_top : fig1TopFinest ≠ (⊤ : Finpartition (Finset.univ : Finset (Fin 4))) := fun h ↦ by
    have := congrArg Finpartition.parts h; rw [fig1TopFinest_parts, htop_parts] at this
    revert this; decide
  have hne_1_2 : δ₁₂₃_₄ ≠ δ₁₂₄_₃ := fun h ↦ by
    have := congrArg Finpartition.parts h; rw [δ₁₂₃_₄_parts, δ₁₂₄_₃_parts] at this
    revert this; decide
  have hne_1_3 : δ₁₂₃_₄ ≠ δ₁₂_₃₄ := fun h ↦ by
    have := congrArg Finpartition.parts h; rw [δ₁₂₃_₄_parts, δ₁₂_₃₄_parts] at this
    revert this; decide
  have hne_1_top : δ₁₂₃_₄ ≠ (⊤ : Finpartition (Finset.univ : Finset (Fin 4))) := fun h ↦ by
    have := congrArg Finpartition.parts h; rw [δ₁₂₃_₄_parts, htop_parts] at this
    revert this; decide
  have hne_2_3 : δ₁₂₄_₃ ≠ δ₁₂_₃₄ := fun h ↦ by
    have := congrArg Finpartition.parts h; rw [δ₁₂₄_₃_parts, δ₁₂_₃₄_parts] at this
    revert this; decide
  have hne_2_top : δ₁₂₄_₃ ≠ (⊤ : Finpartition (Finset.univ : Finset (Fin 4))) := fun h ↦ by
    have := congrArg Finpartition.parts h; rw [δ₁₂₄_₃_parts, htop_parts] at this
    revert this; decide
  have hne_3_top : δ₁₂_₃₄ ≠ (⊤ : Finpartition (Finset.univ : Finset (Fin 4))) := fun h ↦ by
    have := congrArg Finpartition.parts h; rw [δ₁₂_₃₄_parts, htop_parts] at this
    revert this; decide
  have hnot_top : (⊤ : Finpartition (Finset.univ : Finset (Fin 4))) ∉
      ({fig1TopFinest, δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄} :
        Finset (Finpartition (Finset.univ : Finset (Fin 4)))) := by
    simp [hne_0_top.symm, hne_1_top.symm, hne_2_top.symm, hne_3_top.symm]
  have hcard4 : #({fig1TopFinest, δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄} :
      Finset (Finpartition (Finset.univ : Finset (Fin 4)))) = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_0_1, hne_0_2, hne_0_3]),
      Finset.card_insert_of_notMem (by simp [hne_1_2, hne_1_3]),
      Finset.card_pair hne_2_3]
  have hcard5 : #({fig1TopFinest, δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄, ⊤} :
      Finset (Finpartition (Finset.univ : Finset (Fin 4)))) = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_0_1, hne_0_2, hne_0_3, hne_0_top]),
      Finset.card_insert_of_notMem (by simp [hne_1_2, hne_1_3, hne_1_top]),
      Finset.card_insert_of_notMem (by simp [hne_2_3, hne_2_top]),
      Finset.card_insert_of_notMem (by simp [hne_3_top]),
      Finset.card_singleton]
  refine ⟨hset, ?_, hbell3, hcard4, hnot_top⟩
  rw [hset, hcard5]

/-- The 4-block partition `{{0}, {1, 2}, {3, 4}, {5}}` (`1 | 23 | 45 | 6`) of `Fin 6`. -/
@[expose] def fig1BotFinest : Finpartition (Finset.univ : Finset (Fin 6)) where
  parts := {{0}, {1, 2}, {3, 4}, {5}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    have hA' := Finset.mem_coe.mp hA
    have hB' := Finset.mem_coe.mp hB
    revert A B hA' hB' hAB
    decide
  sup_parts := by decide
  bot_notMem := by decide

@[simp, grind =]
theorem fig1BotFinest_parts : fig1BotFinest.parts = {{0}, {1, 2}, {3, 4}, {5}} :=
  rfl

/-- `fig1BotFinest` has `4` blocks. -/
theorem card_fig1BotFinest_parts : #fig1BotFinest.parts = 4 := by
  decide

/-- There are `31` bipartitions (2-block partitions) of `Fin 6`. -/
theorem card_twoBlockPartitions_fin6 :
    #(Finpartition.twoBlockPartitions (Finset.univ : Finset (Fin 6))) = 31 := by
  rw [Finpartition.card_twoBlockPartitions Finset.univ_nonempty]
  decide

/-- There are `7` bipartitions of the 4-element block set `fig1BotFinest.parts`. -/
theorem card_twoBlockPartitions_fig1BotFinest_parts :
    #(Finpartition.twoBlockPartitions fig1BotFinest.parts) = 7 := by
  rw [Finpartition.card_twoBlockPartitions (by decide : fig1BotFinest.parts.Nonempty),
    card_fig1BotFinest_parts]
  decide

/-- The infimum of all 2-block partitions of `Fin 6` above `fig1BotFinest` equals
`fig1BotFinest`. -/
theorem inf_twoBlockPartitions_above_fig1BotFinest :
    (Finset.univ.filter fun Q : Finpartition (Finset.univ : Finset (Fin 6)) ↦
        Q ∈ Finpartition.twoBlockPartitions Finset.univ ∧ fig1BotFinest ≤ Q).inf id =
      fig1BotFinest := by
  have hfilt :
      (Finset.univ.filter fun Q : Finpartition (Finset.univ : Finset (Fin 6)) ↦
        Q ∈ Finpartition.twoBlockPartitions Finset.univ ∧ fig1BotFinest ≤ Q) =
      (Finpartition.twoBlockPartitions (Finset.univ : Finset (Fin 6))).filter
        (fig1BotFinest ≤ ·) := by
    ext Q
    simp
  rw [hfilt, Finpartition.inf_twoBlockPartitions_above_eq]

end LatticeExamples

/-! ### 3. Bell and 2-Block Stirling Numbers -/

section EnumerativeTables

private lemma bell_succ_eq_sum_range (n : ℕ) :
    Nat.bell (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * Nat.bell (n - k) := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]

private def bellRev : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let prev := bellRev n
    let nxt := ∑ k ∈ Finset.range (n + 1), n.choose k * prev.getD k 0
    nxt :: prev

private lemma bellRev_getD (n : ℕ) : ∀ k ≤ n, (bellRev n).getD (n - k) 0 = Nat.bell k := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp [bellRev]
  | succ n ih =>
    intro k hk
    rcases Nat.of_le_succ hk with hle | rfl
    · have hsub : n + 1 - k = (n - k) + 1 := Nat.succ_sub hle
      rw [hsub, bellRev, List.getD_cons_succ]
      exact ih k hle
    · rw [Nat.sub_self, bellRev, List.getD_cons_zero, bell_succ_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub_le : n - j ≤ n := Nat.sub_le n j
      have hsub_sub : n - (n - j) = j := Nat.sub_sub_self hj_le
      have hget := ih (n - j) hsub_le
      rw [hsub_sub] at hget
      rw [hget]

/-- Exact Bell numbers `Nat.bell n` for $n \in \{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20\}$. -/
theorem table1_bell_values :
    Nat.bell 1 = 1 ∧
      Nat.bell 2 = 2 ∧
      Nat.bell 3 = 5 ∧
      Nat.bell 4 = 15 ∧
      Nat.bell 5 = 52 ∧
      Nat.bell 6 = 203 ∧
      Nat.bell 7 = 877 ∧
      Nat.bell 8 = 4140 ∧
      Nat.bell 9 = 21147 ∧
      Nat.bell 10 = 115975 ∧
      Nat.bell 20 = 51724158235372 := by
  simp only [← bellRev_getD 20 1 (by decide), ← bellRev_getD 20 2 (by decide),
    ← bellRev_getD 20 3 (by decide), ← bellRev_getD 20 4 (by decide),
    ← bellRev_getD 20 5 (by decide), ← bellRev_getD 20 6 (by decide),
    ← bellRev_getD 20 7 (by decide), ← bellRev_getD 20 8 (by decide),
    ← bellRev_getD 20 9 (by decide), ← bellRev_getD 20 10 (by decide),
    ← bellRev_getD 20 20 (by decide)]
  decide

/-- Exact 2-block Stirling numbers of the second kind `Nat.stirlingSecond n 2 = 2 ^ (n - 1) - 1`
for $n \in \{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20\}$. -/
theorem table1_stirlingSecond_two_values :
    Nat.stirlingSecond 1 2 = 0 ∧
      Nat.stirlingSecond 2 2 = 1 ∧
      Nat.stirlingSecond 3 2 = 3 ∧
      Nat.stirlingSecond 4 2 = 7 ∧
      Nat.stirlingSecond 5 2 = 15 ∧
      Nat.stirlingSecond 6 2 = 31 ∧
      Nat.stirlingSecond 7 2 = 63 ∧
      Nat.stirlingSecond 8 2 = 127 ∧
      Nat.stirlingSecond 9 2 = 255 ∧
      Nat.stirlingSecond 10 2 = 511 ∧
      Nat.stirlingSecond 20 2 = 524287 := by
  simp only [Nat.stirlingSecond_two_right (by decide : 0 < 1),
    Nat.stirlingSecond_two_right (by decide : 0 < 2),
    Nat.stirlingSecond_two_right (by decide : 0 < 3),
    Nat.stirlingSecond_two_right (by decide : 0 < 4),
    Nat.stirlingSecond_two_right (by decide : 0 < 5),
    Nat.stirlingSecond_two_right (by decide : 0 < 6),
    Nat.stirlingSecond_two_right (by decide : 0 < 7),
    Nat.stirlingSecond_two_right (by decide : 0 < 8),
    Nat.stirlingSecond_two_right (by decide : 0 < 9),
    Nat.stirlingSecond_two_right (by decide : 0 < 10),
    Nat.stirlingSecond_two_right (by decide : 0 < 20)]
  norm_num

end EnumerativeTables

/-! ### 4. Applied Partition Reconstructions on `Fin 6` and `Fin 10` -/

section AppliedReconstructions

/-- The 2-block partition `{{0, 1, 2, 4, 5}, {3}}` (`12356 | 4`) of `Fin 6`. -/
@[expose] noncomputable def hivInferredPartition : Finpartition (Finset.univ : Finset (Fin 6)) :=
  twoBlockOfSubset {3} (by decide) (by decide)

@[simp, grind =]
theorem hivInferredPartition_parts :
    hivInferredPartition.parts = {{3}, {0, 1, 2, 4, 5}} := by
  rw [hivInferredPartition, parts_twoBlockOfSubset]
  decide

/-- `hivInferredPartition` is a 2-block partition (coatom) of `Fin 6`. -/
theorem hivInferredPartition_mem_twoBlockPartitions :
    hivInferredPartition ∈ Finpartition.twoBlockPartitions (Finset.univ : Finset (Fin 6)) :=
  twoBlockOfSubset_mem_twoBlockPartitions _ _ _

/-- `hivInferredPartition` is a coatom of `Finpartition (Finset.univ : Finset (Fin 6))`. -/
theorem hivInferredPartition_isCoatom : IsCoatom hivInferredPartition :=
  Finpartition.isCoatom_iff_mem_twoBlockPartitions.mpr hivInferredPartition_mem_twoBlockPartitions

/-- When `{hivInferredPartition}` is the sole non-rejected bipartition,
`finInferredFinestMutualIndep` evaluates to `hivInferredPartition`. -/
theorem finInferredFinestMutualIndep_hiv :
    finInferredFinestMutualIndep ({hivInferredPartition} :
      Finset (Finpartition (Finset.univ : Finset (Fin 6)))) = hivInferredPartition := by
  rw [finInferredFinestMutualIndep_def, Finset.inf_singleton, id_eq]

/-- Bipartition `{8} | {8}ᶜ` on `Fin 10` (corresponding to `X_9 ⊥ X_{[10] \ {9}}`). -/
@[expose] noncomputable def sepBipartition1 : Finpartition (Finset.univ : Finset (Fin 10)) :=
  twoBlockOfSubset {8} (by decide) (by decide)

/-- Bipartition `{6, 8} | {6, 8}ᶜ` on `Fin 10` (corresponding to `X_{7,9} ⊥ X_{[10] \ {7,9}}`). -/
@[expose] noncomputable def sepBipartition2 : Finpartition (Finset.univ : Finset (Fin 10)) :=
  twoBlockOfSubset {6, 8} (by decide) (by decide)

/-- Bipartition `{6} | {6}ᶜ` on `Fin 10` (corresponding to `X_7 ⊥ X_{[10] \ {7}}`). -/
@[expose] noncomputable def sepBipartition3 : Finpartition (Finset.univ : Finset (Fin 10)) :=
  twoBlockOfSubset {6} (by decide) (by decide)

/-- Bipartition `{8, 9} | {8, 9}ᶜ` on `Fin 10` (corresponding to
`X_{9,10} ⊥ X_{[10] \ {9,10}}`). -/
@[expose] noncomputable def sepBipartition4 : Finpartition (Finset.univ : Finset (Fin 10)) :=
  twoBlockOfSubset {8, 9} (by decide) (by decide)

/-- Bipartition `{9} | {9}ᶜ` on `Fin 10` (corresponding to `X_{10} ⊥ X_{[9]}`). -/
@[expose] noncomputable def sepBipartition5 : Finpartition (Finset.univ : Finset (Fin 10)) :=
  twoBlockOfSubset {9} (by decide) (by decide)

/-- Bipartition `{6, 9} | {6, 9}ᶜ` on `Fin 10` (corresponding to `X_{7,10} ⊥ X_{[10] \ {7,10}}`). -/
@[expose] noncomputable def sepBipartition6 : Finpartition (Finset.univ : Finset (Fin 10)) :=
  twoBlockOfSubset {6, 9} (by decide) (by decide)

/-- Bipartition `{6, 8, 9} | {6, 8, 9}ᶜ` on `Fin 10` (corresponding to
`X_{7,9,10} ⊥ X_{[10] \ {7,9,10}}`). -/
@[expose] noncomputable def sepBipartition7 : Finpartition (Finset.univ : Finset (Fin 10)) :=
  twoBlockOfSubset {6, 8, 9} (by decide) (by decide)

/-- The finset of 7 non-rejected bipartitions on `Fin 10`. -/
@[expose] noncomputable def sepAcceptedSet :
    Finset (Finpartition (Finset.univ : Finset (Fin 10))) :=
  {sepBipartition1, sepBipartition2, sepBipartition3, sepBipartition4,
   sepBipartition5, sepBipartition6, sepBipartition7}

/-- Each of the 7 partitions in `sepAcceptedSet` is a 2-block partition of `Fin 10`. -/
theorem sepAcceptedSet_subset_twoBlockPartitions :
    ∀ δ ∈ sepAcceptedSet,
      δ ∈ Finpartition.twoBlockPartitions (Finset.univ : Finset (Fin 10)) := by
  intro δ hδ
  simp only [sepAcceptedSet, Finset.mem_insert, Finset.mem_singleton] at hδ
  rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact twoBlockOfSubset_mem_twoBlockPartitions _ _ _

/-- The 4-block partition `{{0, 1, 2, 3, 4, 5, 7}, {6}, {8}, {9}}` (`1234568 | 7 | 9 | 10`) of
`Fin 10`. -/
@[expose] def sepInferredPartition : Finpartition (Finset.univ : Finset (Fin 10)) where
  parts := {{0, 1, 2, 3, 4, 5, 7}, {6}, {8}, {9}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    have hA' := Finset.mem_coe.mp hA
    have hB' := Finset.mem_coe.mp hB
    revert A B hA' hB' hAB
    decide
  sup_parts := by decide
  bot_notMem := by decide

@[simp, grind =]
theorem sepInferredPartition_parts :
    sepInferredPartition.parts = {{0, 1, 2, 3, 4, 5, 7}, {6}, {8}, {9}} :=
  rfl

private lemma sepInferredPartition_le_accepted {δ : Finpartition (Finset.univ : Finset (Fin 10))}
    (hδ : δ ∈ sepAcceptedSet) : sepInferredPartition ≤ δ := by
  simp only [sepAcceptedSet, Finset.mem_insert, Finset.mem_singleton] at hδ
  rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine le_twoBlockOfSubset_of_forall _ _ ?_
    simp only [sepInferredPartition_parts, Finset.mem_insert, Finset.mem_singleton]
    rintro B (rfl | rfl | rfl | rfl) <;> decide

/-- The infimum `finInferredFinestMutualIndep sepAcceptedSet` of the 7 non-rejected bipartitions
on `Fin 10` equals `sepInferredPartition`. -/
theorem finInferredFinestMutualIndep_sep :
    finInferredFinestMutualIndep sepAcceptedSet = sepInferredPartition := by
  rw [finInferredFinestMutualIndep_def]
  apply le_antisymm
  · have hle1 : sepAcceptedSet.inf id ≤ sepBipartition1 :=
      Finset.inf_le (Finset.mem_insert_self _ _)
    have hle3 : sepAcceptedSet.inf id ≤ sepBipartition3 :=
      Finset.inf_le (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _)))
    have hle5 : sepAcceptedSet.inf id ≤ sepBipartition5 :=
      Finset.inf_le (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
    have hmeet : sepAcceptedSet.inf id ≤ sepBipartition1 ⊓ sepBipartition3 ⊓ sepBipartition5 :=
      le_inf (le_inf hle1 hle3) hle5
    refine hmeet.trans ?_
    rw [Finpartition.le_iff_forall_part_subset]
    have h1_part8 : sepBipartition1.part 8 = {8} :=
      sepBipartition1.part_eq_of_mem (a := 8)
        (by rw [sepBipartition1, parts_twoBlockOfSubset]; exact Finset.mem_insert_self _ _)
        (by decide)
    have h3_part6 : sepBipartition3.part 6 = {6} :=
      sepBipartition3.part_eq_of_mem (a := 6)
        (by rw [sepBipartition3, parts_twoBlockOfSubset]; exact Finset.mem_insert_self _ _)
        (by decide)
    have h5_part9 : sepBipartition5.part 9 = {9} :=
      sepBipartition5.part_eq_of_mem (a := 9)
        (by rw [sepBipartition5, parts_twoBlockOfSubset]; exact Finset.mem_insert_self _ _)
        (by decide)
    have hinf_part6 : sepInferredPartition.part 6 = {6} :=
      sepInferredPartition.part_eq_of_mem (a := 6) (by simp) (by decide)
    have hinf_part8 : sepInferredPartition.part 8 = {8} :=
      sepInferredPartition.part_eq_of_mem (a := 8) (by simp) (by decide)
    have hinf_part9 : sepInferredPartition.part 9 = {9} :=
      sepInferredPartition.part_eq_of_mem (a := 9) (by simp) (by decide)
    have hinf_part_bulk : ∀ z : Fin 10, z ≠ 6 → z ≠ 8 → z ≠ 9 →
        sepInferredPartition.part z = {0, 1, 2, 3, 4, 5, 7} := by
      intro z hz6 hz8 hz9
      have hz_mem : z ∈ ({0, 1, 2, 3, 4, 5, 7} : Finset (Fin 10)) := by
        fin_cases z <;> simp_all
      exact sepInferredPartition.part_eq_of_mem (a := z) (by simp) hz_mem
    intro x y hy
    have hy1 : y ∈ sepBipartition1.part x := Finpartition.part_mono inf_le_left x
      (Finpartition.part_mono inf_le_left x hy)
    have hy3 : y ∈ sepBipartition3.part x := Finpartition.part_mono inf_le_right x
      (Finpartition.part_mono inf_le_left x hy)
    have hy5 : y ∈ sepBipartition5.part x := Finpartition.part_mono inf_le_right x hy
    rw [sepInferredPartition.mem_part_iff_part_eq_part
      (a := y) (b := x) (Finset.mem_univ y) (Finset.mem_univ x)]
    rw [sepBipartition1.mem_part_iff_part_eq_part
      (a := y) (b := x) (Finset.mem_univ y) (Finset.mem_univ x)] at hy1
    rw [sepBipartition3.mem_part_iff_part_eq_part
      (a := y) (b := x) (Finset.mem_univ y) (Finset.mem_univ x)] at hy3
    rw [sepBipartition5.mem_part_iff_part_eq_part
      (a := y) (b := x) (Finset.mem_univ y) (Finset.mem_univ x)] at hy5
    have hiff6 : y = 6 ↔ x = 6 := by
      have hy6 : y = 6 ↔ sepBipartition3.part y = sepBipartition3.part 6 := by
        rw [← sepBipartition3.mem_part_iff_part_eq_part
          (a := y) (b := 6) (Finset.mem_univ y) (Finset.mem_univ 6), h3_part6,
          Finset.mem_singleton]
      have hx6 : x = 6 ↔ sepBipartition3.part x = sepBipartition3.part 6 := by
        rw [← sepBipartition3.mem_part_iff_part_eq_part
          (a := x) (b := 6) (Finset.mem_univ x) (Finset.mem_univ 6), h3_part6,
          Finset.mem_singleton]
      rw [hy6, hx6, hy3]
    have hiff8 : y = 8 ↔ x = 8 := by
      have hy8 : y = 8 ↔ sepBipartition1.part y = sepBipartition1.part 8 := by
        rw [← sepBipartition1.mem_part_iff_part_eq_part
          (a := y) (b := 8) (Finset.mem_univ y) (Finset.mem_univ 8), h1_part8,
          Finset.mem_singleton]
      have hx8 : x = 8 ↔ sepBipartition1.part x = sepBipartition1.part 8 := by
        rw [← sepBipartition1.mem_part_iff_part_eq_part
          (a := x) (b := 8) (Finset.mem_univ x) (Finset.mem_univ 8), h1_part8,
          Finset.mem_singleton]
      rw [hy8, hx8, hy1]
    have hiff9 : y = 9 ↔ x = 9 := by
      have hy9 : y = 9 ↔ sepBipartition5.part y = sepBipartition5.part 9 := by
        rw [← sepBipartition5.mem_part_iff_part_eq_part
          (a := y) (b := 9) (Finset.mem_univ y) (Finset.mem_univ 9), h5_part9,
          Finset.mem_singleton]
      have hx9 : x = 9 ↔ sepBipartition5.part x = sepBipartition5.part 9 := by
        rw [← sepBipartition5.mem_part_iff_part_eq_part
          (a := x) (b := 9) (Finset.mem_univ x) (Finset.mem_univ 9), h5_part9,
          Finset.mem_singleton]
      rw [hy9, hx9, hy5]
    by_cases hx6 : x = 6
    · subst hx6; rw [hiff6.mpr rfl]
    · by_cases hx8 : x = 8
      · subst hx8; rw [hiff8.mpr rfl]
      · by_cases hx9 : x = 9
        · subst hx9; rw [hiff9.mpr rfl]
        · rw [hinf_part_bulk y (mt hiff6.mp hx6) (mt hiff8.mp hx8) (mt hiff9.mp hx9),
            hinf_part_bulk x hx6 hx8 hx9]
  · exact Finset.le_inf fun δ hδ ↦ sepInferredPartition_le_accepted hδ

end AppliedReconstructions

end Papers.arxiv_2306_12984
