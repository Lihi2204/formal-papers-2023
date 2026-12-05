module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews, Ken
   Ono, Ajit Singh, "Hook lengths in self-conjugate partitions", arXiv:2312.02933,
   https://arxiv.org/abs/2312.02933, DOI: https://doi.org/10.1090/bproc/220. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02933.SelfConjugateSeries

/-!
# Self-Conjugate Partitions of `16`, Hook Multisets, and Table of `a_t^\star(16)`

This module formalizes the complete concrete example for $n = 16$ from Section 1 of
Amdeberhan–Andrews–Ono–Singh, *Hook lengths in self-conjugate partitions* (`arXiv:2312.02933`):

1. **The five self-conjugate partitions of $16$**: explicit constructions of
   $(8, 2, 1^6)$, $(7, 3, 2, 1^4)$, $(6, 4, 2^2, 1^2)$, $(5^2, 2^3)$, and $(4^4)$, the count
   $sc(16) = 5$, and the complete classification of `selfConjugates 16`.
2. **Exact hook-length multisets**: exact evaluation of $\mathcal{H}(\lambda)$ for each of the
   five self-conjugate partitions of $16$, matching the five hook-length Ferrers diagrams.
3. **Complete table of $a_t^\star(16)$**: exact evaluation of $a_t^\star(16)$ for all $t \ge 1$
   (including vanishing for $t \ge 16$).
4. **Illustrative even-hook identities**: verification of the four displayed identities expressing
   $a_2^\star(16)$, $a_4^\star(16)$, $a_6^\star(16)$, and $a_8^\star(16)$ in terms of $q^\star$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_02933.scSixteen1`, `Papers.arxiv_2312_02933.scSixteen2`,
  `Papers.arxiv_2312_02933.scSixteen3`, `Papers.arxiv_2312_02933.scSixteen4`,
  `Papers.arxiv_2312_02933.scSixteen5`: the five self-conjugate partitions of $16$.
- `Papers.arxiv_2312_02933.sc_sixteen`, `Papers.arxiv_2312_02933.selfConjugates_sixteen`:
  $sc(16) = 5$ and the exact five-element listing of `selfConjugates 16`.
- `Papers.arxiv_2312_02933.hookLengths_scSixteen1` through
  `Papers.arxiv_2312_02933.hookLengths_scSixteen5`: exact hook-length multisets for the five
  self-conjugate partitions of $16$.
- `Papers.arxiv_2312_02933.aStar_sixteen_eq_count`,
  `Papers.arxiv_2312_02933.table_aStar_sixteen`: complete evaluation of $a_t^\star(16)$ for all
  $t \ge 1$.
- `Papers.arxiv_2312_02933.example_sixteen_even_identities`: the four displayed even-hook
  identities for $a_2^\star(16)$, $a_4^\star(16)$, $a_6^\star(16)$, and $a_8^\star(16)$.

## Source correspondence

Source file: `Self-ConjugatePartitions_revision.tex`
(`arXiv:2312.02933`) and `Diagrams.png`:

- Example 1.3 and Figure `\label{hooks_in_SC}` (`Diagrams.png`): `scSixteen1` through
  `scSixteen5`, `sc_sixteen`, `selfConjugates_sixteen`, `hookLengths_scSixteen1` through
  `hookLengths_scSixteen5`.
- Table `\label{a_t(16)}`: `aStar_sixteen_eq_count`, `table_aStar_sixteen`.
- Section 1 displayed even-hook identities for $n = 16$: `example_sixteen_even_identities`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02933

open scoped BigOperators Finset

/-! ### Private Young-diagram and beta-set evaluation helpers -/

private theorem colLen_zero_ofRowLensFin_eq {m : ℕ} (f : Fin m → ℕ) (hf : Antitone f)
    (hpos : ∀ i, 0 < f i) :
    (YoungDiagram.ofRowLensFin f hf).colLen 0 = m := by
  apply le_antisymm (YoungDiagram.colLen_zero_ofRowLensFin_le f hf)
  cases m with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hlt : k < (YoungDiagram.ofRowLensFin f hf).colLen 0 :=
      (YoungDiagram.lt_colLen_ofRowLensFin_iff f hf (i := ⟨k, Nat.lt_succ_self k⟩)).mpr (hpos _)
    omega

private theorem ofPartition_eq_ofRowLensFin {n m : ℕ} {p : n.Partition} (f : Fin m → ℕ)
    (hf : Antitone f) (hpos : ∀ i, 0 < f i)
    (hparts : p.parts = ((List.ofFn f : List ℕ) : Multiset ℕ)) :
    YoungDiagram.ofPartition p = YoungDiagram.ofRowLensFin f hf := by
  let μ := YoungDiagram.ofRowLensFin f hf
  have hcol : μ.colLen 0 = m := colLen_zero_ofRowLensFin_eq f hf hpos
  have hrl : μ.rowLens = List.ofFn f := by
    rw [YoungDiagram.rowLens, hcol]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    have him : i < m := by simpa using hi₁
    simp [μ, YoungDiagram.rowLen_ofRowLensFin f hf ⟨i, him⟩]
  have hcard : μ.card = n := by
    rw [← YoungDiagram.sum_rowLens_eq_card, ← Multiset.sum_coe, hrl, ← hparts, p.parts_sum]
  have hp : p = μ.toPartition hcard := Nat.Partition.ext (by rw [hparts, ← hrl]; rfl)
  rw [hp, YoungDiagram.ofPartition_toPartition]

private theorem isSelfConjugate_of_ofPartition_eq_ofRowLensFin {n m : ℕ} {p : n.Partition}
    (f : Fin m → ℕ) (hf : Antitone f)
    (hdiag : YoungDiagram.ofPartition p = YoungDiagram.ofRowLensFin f hf)
    (hle : ∀ i : Fin m, f i ≤ m)
    (hsym : ∀ i j : Fin m, (i : ℕ) < f j ↔ (j : ℕ) < f i) :
    IsSelfConjugate p := by
  rw [isSelfConjugate_iff_ofPartition, hdiag, isSelfConjugateDiagram_iff]
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
    Prod.swap_prod_mk, YoungDiagram.mem_ofRowLensFin_iff, YoungDiagram.mem_ofRowLensFin_iff]
  constructor
  · rintro ⟨hj, hi⟩
    have him : i < m := hi.trans_le (hle ⟨j, hj⟩)
    exact ⟨him, (hsym ⟨i, him⟩ ⟨j, hj⟩).mp hi⟩
  · rintro ⟨hi, hj⟩
    have hjm : j < m := hj.trans_le (hle ⟨i, hi⟩)
    exact ⟨hjm, (hsym ⟨i, hi⟩ ⟨j, hjm⟩).mpr hj⟩

private theorem betaSet_eq_of_ofPartition_eq_ofRowLensFin {n m : ℕ} {p : n.Partition}
    (f : Fin m → ℕ) (hf : Antitone f) (hpos : ∀ i, 0 < f i)
    (hdiag : YoungDiagram.ofPartition p = YoungDiagram.ofRowLensFin f hf) :
    p.betaSet = Finset.univ.image fun i : Fin m ↦ f i + (m - 1 - i) := by
  have hcol : (YoungDiagram.ofRowLensFin f hf).colLen 0 = m :=
    colLen_zero_ofRowLensFin_eq f hf hpos
  rw [Nat.Partition.betaSet_def, hdiag, YoungDiagram.betaSet_def, hcol]
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [YoungDiagram.firstColHook_eq_rowLen_add (by rw [hcol]; exact hi), hcol,
      ← YoungDiagram.rowLen_ofRowLensFin f hf ⟨i, hi⟩]
  · rintro ⟨i, rfl⟩
    refine ⟨i.1, i.2, ?_⟩
    rw [YoungDiagram.firstColHook_eq_rowLen_add (by rw [hcol]; exact i.2), hcol,
      YoungDiagram.rowLen_ofRowLensFin]

private theorem hookLengths_eq_of_betaSet {n : ℕ} {p : n.Partition} {B : Finset ℕ}
    {M : Multiset ℕ} (hB : p.betaSet = B) (hB_lt : ∀ h ∈ B, h < n) (hM_lt : ∀ x ∈ M, x < n)
    (hcnt : ∀ t : Fin n,
      (B.filter fun h ↦ (t : ℕ) ≤ h ∧ h - (t : ℕ) ∉ B).card = M.count (t : ℕ)) :
    hookLengths p = M := by
  ext t
  rw [count_hookLengths_eq_hookCount, Nat.Partition.hookCount_eq_card_betaSet_filter, hB]
  by_cases ht : t < n
  · exact hcnt ⟨t, ht⟩
  · have h1 : (B.filter fun h ↦ t ≤ h ∧ h - t ∉ B).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro h hh hle
      have := hB_lt h hh
      omega
    have h2 : M.count t = 0 := Multiset.count_eq_zero.mpr fun hmem ↦ by
      have := hM_lt t hmem
      omega
    rw [h1, h2]

/-! ### The five self-conjugate partitions of `16` -/

/-- The self-conjugate partition `(8, 2, 1, 1, 1, 1, 1, 1)` of `16`. -/
def scSixteen1 : (16 : ℕ).Partition where
  parts := {8, 2, 1, 1, 1, 1, 1, 1}
  parts_pos := by intro a ha; simp at ha; omega
  parts_sum := by decide

/-- The self-conjugate partition `(7, 3, 2, 1, 1, 1, 1)` of `16`. -/
def scSixteen2 : (16 : ℕ).Partition where
  parts := {7, 3, 2, 1, 1, 1, 1}
  parts_pos := by intro a ha; simp at ha; omega
  parts_sum := by decide

/-- The self-conjugate partition `(6, 4, 2, 2, 1, 1)` of `16`. -/
def scSixteen3 : (16 : ℕ).Partition where
  parts := {6, 4, 2, 2, 1, 1}
  parts_pos := by intro a ha; simp at ha; omega
  parts_sum := by decide

/-- The self-conjugate partition `(5, 5, 2, 2, 2)` of `16`. -/
def scSixteen4 : (16 : ℕ).Partition where
  parts := {5, 5, 2, 2, 2}
  parts_pos := by intro a ha; simp at ha; omega
  parts_sum := by decide

/-- The self-conjugate partition `(4, 4, 4, 4)` of `16`. -/
def scSixteen5 : (16 : ℕ).Partition where
  parts := {4, 4, 4, 4}
  parts_pos := by intro a ha; simp at ha; omega
  parts_sum := by decide

@[simp]
theorem scSixteen1_parts : scSixteen1.parts = {8, 2, 1, 1, 1, 1, 1, 1} := by
  simp [scSixteen1]

@[simp]
theorem scSixteen2_parts : scSixteen2.parts = {7, 3, 2, 1, 1, 1, 1} := by
  simp [scSixteen2]

@[simp]
theorem scSixteen3_parts : scSixteen3.parts = {6, 4, 2, 2, 1, 1} := by
  simp [scSixteen3]

@[simp]
theorem scSixteen4_parts : scSixteen4.parts = {5, 5, 2, 2, 2} := by
  simp [scSixteen4]

@[simp]
theorem scSixteen5_parts : scSixteen5.parts = {4, 4, 4, 4} := by
  simp [scSixteen5]

private theorem ofPartition_scSixteen1 :
    YoungDiagram.ofPartition scSixteen1 =
      YoungDiagram.ofRowLensFin ![8, 2, 1, 1, 1, 1, 1, 1]
        (Fin.antitone_iff_succ_le.mpr (by decide)) :=
  ofPartition_eq_ofRowLensFin _ _ (by decide) (by decide)

private theorem ofPartition_scSixteen2 :
    YoungDiagram.ofPartition scSixteen2 =
      YoungDiagram.ofRowLensFin ![7, 3, 2, 1, 1, 1, 1]
        (Fin.antitone_iff_succ_le.mpr (by decide)) :=
  ofPartition_eq_ofRowLensFin _ _ (by decide) (by decide)

private theorem ofPartition_scSixteen3 :
    YoungDiagram.ofPartition scSixteen3 =
      YoungDiagram.ofRowLensFin ![6, 4, 2, 2, 1, 1]
        (Fin.antitone_iff_succ_le.mpr (by decide)) :=
  ofPartition_eq_ofRowLensFin _ _ (by decide) (by decide)

private theorem ofPartition_scSixteen4 :
    YoungDiagram.ofPartition scSixteen4 =
      YoungDiagram.ofRowLensFin ![5, 5, 2, 2, 2]
        (Fin.antitone_iff_succ_le.mpr (by decide)) :=
  ofPartition_eq_ofRowLensFin _ _ (by decide) (by decide)

private theorem ofPartition_scSixteen5 :
    YoungDiagram.ofPartition scSixteen5 =
      YoungDiagram.ofRowLensFin ![4, 4, 4, 4]
        (Fin.antitone_iff_succ_le.mpr (by decide)) :=
  ofPartition_eq_ofRowLensFin _ _ (by decide) (by decide)

/-- `(8, 2, 1, 1, 1, 1, 1, 1)` is a self-conjugate partition of `16`. -/
theorem isSelfConjugate_scSixteen1 : IsSelfConjugate scSixteen1 :=
  isSelfConjugate_of_ofPartition_eq_ofRowLensFin _ _ ofPartition_scSixteen1 (by decide) (by decide)

/-- `(7, 3, 2, 1, 1, 1, 1)` is a self-conjugate partition of `16`. -/
theorem isSelfConjugate_scSixteen2 : IsSelfConjugate scSixteen2 :=
  isSelfConjugate_of_ofPartition_eq_ofRowLensFin _ _ ofPartition_scSixteen2 (by decide) (by decide)

/-- `(6, 4, 2, 2, 1, 1)` is a self-conjugate partition of `16`. -/
theorem isSelfConjugate_scSixteen3 : IsSelfConjugate scSixteen3 :=
  isSelfConjugate_of_ofPartition_eq_ofRowLensFin _ _ ofPartition_scSixteen3 (by decide) (by decide)

/-- `(5, 5, 2, 2, 2)` is a self-conjugate partition of `16`. -/
theorem isSelfConjugate_scSixteen4 : IsSelfConjugate scSixteen4 :=
  isSelfConjugate_of_ofPartition_eq_ofRowLensFin _ _ ofPartition_scSixteen4 (by decide) (by decide)

/-- `(4, 4, 4, 4)` is a self-conjugate partition of `16`. -/
theorem isSelfConjugate_scSixteen5 : IsSelfConjugate scSixteen5 :=
  isSelfConjugate_of_ofPartition_eq_ofRowLensFin _ _ ofPartition_scSixteen5 (by decide) (by decide)

/-- There are exactly `5` self-conjugate partitions of `16`. -/
theorem sc_sixteen : sc 16 = 5 := by
  rw [sc_eq_card_powerset_filter]
  decide

private theorem scSixteen_ne_of_parts {p q : (16 : ℕ).Partition} (h : p.parts ≠ q.parts) :
    p ≠ q := fun hpq ↦ h (congrArg Nat.Partition.parts hpq)

private theorem scSixteen_pairwise_ne :
    scSixteen1 ≠ scSixteen2 ∧ scSixteen1 ≠ scSixteen3 ∧ scSixteen1 ≠ scSixteen4 ∧
    scSixteen1 ≠ scSixteen5 ∧ scSixteen2 ≠ scSixteen3 ∧ scSixteen2 ≠ scSixteen4 ∧
    scSixteen2 ≠ scSixteen5 ∧ scSixteen3 ≠ scSixteen4 ∧ scSixteen3 ≠ scSixteen5 ∧
    scSixteen4 ≠ scSixteen5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact scSixteen_ne_of_parts (by
      simp only [scSixteen1_parts, scSixteen2_parts, scSixteen3_parts, scSixteen4_parts,
        scSixteen5_parts, Multiset.insert_eq_cons, ne_eq]
      decide)

/-- The complete set of self-conjugate partitions of `16` consists of `scSixteen1` through
`scSixteen5`. -/
theorem selfConjugates_sixteen :
    selfConjugates 16 = {scSixteen1, scSixteen2, scSixteen3, scSixteen4, scSixteen5} := by
  let S : Finset (16 : ℕ).Partition :=
    {scSixteen1, scSixteen2, scSixteen3, scSixteen4, scSixteen5}
  have hsub : S ⊆ selfConjugates 16 := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact mem_selfConjugates.mpr isSelfConjugate_scSixteen1
    · exact mem_selfConjugates.mpr isSelfConjugate_scSixteen2
    · exact mem_selfConjugates.mpr isSelfConjugate_scSixteen3
    · exact mem_selfConjugates.mpr isSelfConjugate_scSixteen4
    · exact mem_selfConjugates.mpr isSelfConjugate_scSixteen5
  obtain ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := scSixteen_pairwise_ne
  have hcard : S.card = 5 := by
    simp [S, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [← sc_def, sc_sixteen, hcard])).symm

/-! ### Exact hook-length multisets of the five self-conjugate partitions of `16` -/

/-- Exact hook-length multiset of `(8, 2, 1, 1, 1, 1, 1, 1)`. -/
theorem hookLengths_scSixteen1 :
    hookLengths scSixteen1 = {15, 8, 8, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1} := by
  have hB : scSixteen1.betaSet = {15, 8, 6, 5, 4, 3, 2, 1} := by
    rw [betaSet_eq_of_ofPartition_eq_ofRowLensFin _ _ (by decide) ofPartition_scSixteen1]
    decide
  exact hookLengths_eq_of_betaSet hB (by decide) (by decide) (by decide)

/-- Exact hook-length multiset of `(7, 3, 2, 1, 1, 1, 1)`. -/
theorem hookLengths_scSixteen2 :
    hookLengths scSixteen2 = {13, 8, 8, 6, 6, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1} := by
  have hB : scSixteen2.betaSet = {13, 8, 6, 4, 3, 2, 1} := by
    rw [betaSet_eq_of_ofPartition_eq_ofRowLensFin _ _ (by decide) ofPartition_scSixteen2]
    decide
  exact hookLengths_eq_of_betaSet hB (by decide) (by decide) (by decide)

/-- Exact hook-length multiset of `(6, 4, 2, 2, 1, 1)`. -/
theorem hookLengths_scSixteen3 :
    hookLengths scSixteen3 = {11, 8, 8, 5, 5, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1} := by
  have hB : scSixteen3.betaSet = {11, 8, 5, 4, 2, 1} := by
    rw [betaSet_eq_of_ofPartition_eq_ofRowLensFin _ _ (by decide) ofPartition_scSixteen3]
    decide
  exact hookLengths_eq_of_betaSet hB (by decide) (by decide) (by decide)

/-- Exact hook-length multiset of `(5, 5, 2, 2, 2)`. -/
theorem hookLengths_scSixteen4 :
    hookLengths scSixteen4 = {9, 8, 8, 7, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1} := by
  have hB : scSixteen4.betaSet = {9, 8, 4, 3, 2} := by
    rw [betaSet_eq_of_ofPartition_eq_ofRowLensFin _ _ (by decide) ofPartition_scSixteen4]
    decide
  exact hookLengths_eq_of_betaSet hB (by decide) (by decide) (by decide)

/-- Exact hook-length multiset of `(4, 4, 4, 4)`. -/
theorem hookLengths_scSixteen5 :
    hookLengths scSixteen5 = {7, 6, 6, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 2, 2, 1} := by
  have hB : scSixteen5.betaSet = {7, 6, 5, 4} := by
    rw [betaSet_eq_of_ofPartition_eq_ofRowLensFin _ _ (by decide) ofPartition_scSixteen5]
    decide
  exact hookLengths_eq_of_betaSet hB (by decide) (by decide) (by decide)

/-! ### Complete evaluation of `a_t^\star(16)` and illustrative even-hook identities -/

/-- For every `t : ℕ`, `aStar t 16` equals the sum of multiplicities of `t` across the five
hook-length multisets of `selfConjugates 16`. -/
theorem aStar_sixteen_eq_count (t : ℕ) :
    aStar t 16 =
      (hookLengths scSixteen1).count t + (hookLengths scSixteen2).count t +
        (hookLengths scSixteen3).count t + (hookLengths scSixteen4).count t +
        (hookLengths scSixteen5).count t := by
  obtain ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := scSixteen_pairwise_ne
  rw [aStar_def, selfConjugates_sixteen]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    h12, h13, h14, h15, h23, h24, h25, h34, h35, h45, or_self, not_false_eq_true,
    count_hookLengths_eq_hookCount]
  omega

/-- Complete table of values of `aStar t 16` for all `t ≥ 1`, including vanishing for `t ≥ 16`. -/
theorem table_aStar_sixteen :
    aStar 1 16 = 14 ∧ aStar 2 16 = 14 ∧ aStar 3 16 = 12 ∧ aStar 4 16 = 12 ∧
    aStar 5 16 = 8 ∧ aStar 6 16 = 6 ∧ aStar 7 16 = 2 ∧ aStar 8 16 = 8 ∧
    aStar 9 16 = 1 ∧ aStar 10 16 = 0 ∧ aStar 11 16 = 1 ∧ aStar 12 16 = 0 ∧
    aStar 13 16 = 1 ∧ aStar 14 16 = 0 ∧ aStar 15 16 = 1 ∧ ∀ t ≥ 16, aStar t 16 = 0 := by
  have heval (t : ℕ) :
      aStar t 16 =
        ({15, 8, 8, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1} : Multiset ℕ).count t +
        ({13, 8, 8, 6, 6, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1} : Multiset ℕ).count t +
        ({11, 8, 8, 5, 5, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1} : Multiset ℕ).count t +
        ({9, 8, 8, 7, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1} : Multiset ℕ).count t +
        ({7, 6, 6, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 2, 2, 1} : Multiset ℕ).count t := by
    rw [aStar_sixteen_eq_count, hookLengths_scSixteen1, hookLengths_scSixteen2,
      hookLengths_scSixteen3, hookLengths_scSixteen4, hookLengths_scSixteen5]
  have hge : ∀ t ≥ 16, aStar t 16 = 0 := by
    intro t ht
    rw [heval]
    have hc {M : Multiset ℕ} (hM : ∀ x ∈ M, x < 16) : M.count t = 0 :=
      Multiset.count_eq_zero.mpr fun hmem ↦ by have := hM t hmem; omega
    rw [hc (by decide), hc (by decide), hc (by decide), hc (by decide), hc (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hge⟩ <;>
    (rw [heval]; decide)

/-- The four displayed even-hook identities expressing `aStar 2 16`, `aStar 4 16`, `aStar 6 16`,
and `aStar 8 16` as multiples of sums of `qStar` values. -/
theorem example_sixteen_even_identities :
    (aStar 2 16 = 2 * (qStar (16 - 4) + qStar (16 - 8) + qStar (16 - 12) + qStar 0) ∧
      aStar 2 16 = 14) ∧
    (aStar 4 16 = 4 * (qStar (16 - 8) + qStar (16 - 16)) ∧ aStar 4 16 = 12) ∧
    (aStar 6 16 = 6 * qStar (16 - 12) ∧ aStar 6 16 = 6) ∧
    (aStar 8 16 = 8 * qStar (16 - 16) ∧ aStar 8 16 = 8) := by
  have htab := table_aStar_sixteen
  have hq0 : qStar 0 = 1 := qStar_zero
  have hq4 : qStar 4 = 1 := by rw [← sc_eq_qStar, sc_four]
  have hq8 : qStar 8 = 2 := by rw [← sc_eq_qStar, sc_eight]
  have hq12 : qStar 12 = 3 := by rw [← sc_eq_qStar, sc_twelve]
  have ha2 : aStar 2 16 = 14 := htab.2.1
  have ha4 : aStar 4 16 = 12 := htab.2.2.2.1
  have ha6 : aStar 6 16 = 6 := htab.2.2.2.2.2.1
  have ha8 : aStar 8 16 = 8 := htab.2.2.2.2.2.2.2.1
  refine ⟨⟨?_, ha2⟩, ⟨?_, ha4⟩, ⟨?_, ha6⟩, ⟨?_, ha8⟩⟩
  · simp only [Nat.reduceSub, ha2, hq12, hq8, hq4, hq0]
  · simp only [Nat.reduceSub, ha4, hq8, hq0]
  · simp only [Nat.reduceSub, ha6, hq4]
  · simp only [Nat.reduceSub, ha8, hq0]

end Papers.arxiv_2312_02933

end
