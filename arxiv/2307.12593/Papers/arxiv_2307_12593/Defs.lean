module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "In search of maximum non-overlapping codes", arXiv:2307.12593 (v1),
   https://arxiv.org/abs/2307.12593, DOI: https://doi.org/10.1007/s10623-023-01344-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.NonOverlappingCode
public import Mathlib.Data.Set.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Benchmark Examples and Kleene Closures for Non-Overlapping Codes

This module connects Section 2 of Stanovnik, Moškon, and Mraz
(`arXiv:2307.12593v1`) to the canonical shared non-overlapping code carriers in
`PaperLib.Combinatorics.Words.NonOverlappingCode`, formalizing Examples 1 and 2 together with
the Kleene star $L^*$ and Kleene plus $L^+$ closures from Definition 7(iii)–(iv).

## Main declarations

- `Papers.arxiv_2307_12593.not_nonOverlappingWords_vrv`,
  `Papers.arxiv_2307_12593.nonOverlappingWords_vrt_krt`: Example 1 (`lines 103–106`).
- `Papers.arxiv_2307_12593.not_isMaximalNonOverlappingCode_pair`,
  `Papers.arxiv_2307_12593.isMaximalNonOverlappingCode_quad`: Example 2 (`lines 117–121`).
- `Papers.arxiv_2307_12593.wordStar`, `Papers.arxiv_2307_12593.wordPlus`,
  `Papers.arxiv_2307_12593.wordStar_subset_of_closed`,
  `Papers.arxiv_2307_12593.wordPlus_subset_of_closed`: Definition 7(iii)–(iv) (`lines 235–236`).

## Source correspondence

- `main.tex`:
  - Definitions 1–4 & Remark 1 (`lines 95–129`) — imported from
    `PaperLib.Combinatorics.Words.NonOverlappingCode` (`List.NonOverlappingWords`,
    `List.IsNonOverlappingCode`, `List.IsMaximalNonOverlappingCode`,
    `List.IsMaximumNonOverlappingCode`, `List.maxNonOverlappingSize`,
    `List.numMaximumNonOverlappingCodes`, `List.IsMaximumNonOverlappingCode.isMaximal`).
  - Example 1 (`lines 103–106`) — `not_nonOverlappingWords_vrv`, `nonOverlappingWords_vrt_krt`.
  - Example 2 (`lines 117–121`) — `not_isMaximalNonOverlappingCode_pair`,
    `isMaximalNonOverlappingCode_quad`.
  - Definition 7 (`lines 231–237`) — `List.wordConcat`, `List.wordSetPow`, `wordStar`, `wordPlus`,
    `wordStar_subset_of_closed`, `wordPlus_subset_of_closed`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12593

open List

section Examples

/-- Example 1(a) (`lines 103–104`): `VRV` (`[0, 1, 0]` over `{V, R, T, K}`) is not
non-overlapping with itself because `V` occurs both as a proper prefix and as a proper suffix. -/
theorem not_nonOverlappingWords_vrv :
    ¬ NonOverlappingWords ([0, 1, 0] : List (Fin 4)) [0, 1, 0] := by
  rw [nonOverlappingWords_self_iff_isBifixFree]
  exact fun h ↦ h [0] ⟨by decide, by decide, ⟨[1, 0], rfl⟩, ⟨[0, 1], rfl⟩⟩

/-- Example 1(b) (`lines 104–105`): `VRT` (`[0, 1, 2]`) and `KRT` (`[3, 1, 2]`) over
`{V, R, T, K}` are non-overlapping. -/
theorem nonOverlappingWords_vrt_krt :
    NonOverlappingWords ([0, 1, 2] : List (Fin 4)) [3, 1, 2] := by
  intro k hk
  rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
  have hk2' : k < 3 := hk2
  interval_cases k <;> decide

/-- Example 2(a) (`lines 118`): `{VRT, KRT}` over `{V, R, T, K}` (`Fin 4`) is non-overlapping
but not maximal, since `RRT` (`[1, 1, 2]`) can be adjoined. -/
theorem not_isMaximalNonOverlappingCode_pair :
    IsNonOverlappingCode 3 ({([0, 1, 2] : List (Fin 4)), [3, 1, 2]} : Finset (List (Fin 4))) ∧
    ¬ IsMaximalNonOverlappingCode 3
      ({([0, 1, 2] : List (Fin 4)), [3, 1, 2]} : Finset (List (Fin 4))) := by
  refine ⟨by decide, ?_⟩
  rw [isMaximalNonOverlappingCode_iff_forall_insert]
  push Not
  intro _
  refine ⟨[1, 1, 2], rfl, by decide, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    have hk2' : k < 3 := hk2
    interval_cases k <;> decide
  · intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;>
      (intro k hk
       rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
       have hk2' : k < 3 := hk2
       interval_cases k <;> decide)

/-- Example 2(b) (`lines 119–120`): `{VRT, VVT, RVT, RRT}` over `{V, R, T}` (`Fin 3`) is a
maximal non-overlapping code of length `3`. -/
theorem isMaximalNonOverlappingCode_quad :
    IsMaximalNonOverlappingCode 3
      ({([0, 1, 2] : List (Fin 3)), [0, 0, 2], [1, 0, 2], [1, 1, 2]} : Finset (List (Fin 3))) := by
  rw [isMaximalNonOverlappingCode_iff_forall_insert]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> rfl
  · intro c₁ h₁ c₂ h₂ k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl | rfl <;>
      rcases h₂ with rfl | rfl | rfl | rfl <;>
      (have hk2' : k < 3 := hk2; interval_cases k <;> decide)
  · intro w hw hnotmem ⟨hww, hwc⟩
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
    · simp at hw
    · simp at hw
    · simp at hw
    · fin_cases a <;> fin_cases b <;> fin_cases c
      · exact (hwc [0, 0, 2] (by decide) 1 (by decide)).1 rfl
      · exact (hwc [1, 0, 2] (by decide) 1 (by decide)).1 rfl
      · exact hnotmem (by decide)
      · exact (hwc [0, 0, 2] (by decide) 1 (by decide)).1 rfl
      · exact (hwc [1, 0, 2] (by decide) 1 (by decide)).1 rfl
      · exact hnotmem (by decide)
      · exact (hwc [0, 0, 2] (by decide) 1 (by decide)).1 rfl
      · exact (hwc [1, 0, 2] (by decide) 1 (by decide)).1 rfl
      · exact (hwc [1, 0, 2] (by decide) 2 (by decide)).2 rfl
      · exact (hwc [0, 0, 2] (by decide) 1 (by decide)).1 rfl
      · exact (hwc [1, 0, 2] (by decide) 1 (by decide)).1 rfl
      · exact hnotmem (by decide)
      · exact (hwc [0, 0, 2] (by decide) 1 (by decide)).1 rfl
      · exact (hwc [1, 0, 2] (by decide) 1 (by decide)).1 rfl
      · exact hnotmem (by decide)
      · exact (hwc [0, 0, 2] (by decide) 1 (by decide)).1 rfl
      · exact (hwc [1, 0, 2] (by decide) 1 (by decide)).1 rfl
      · exact (hwc [0, 1, 2] (by decide) 2 (by decide)).2 rfl
      · exact (hwc [0, 0, 2] (by decide) 1 (by decide)).1 rfl
      · exact (hwc [1, 0, 2] (by decide) 1 (by decide)).1 rfl
      · exact (hww 1 (by decide)).1 rfl
      · exact (hwc [0, 0, 2] (by decide) 1 (by decide)).1 rfl
      · exact (hwc [1, 0, 2] (by decide) 1 (by decide)).1 rfl
      · exact (hww 1 (by decide)).1 rfl
      · exact (hwc [0, 0, 2] (by decide) 1 (by decide)).1 rfl
      · exact (hwc [1, 0, 2] (by decide) 1 (by decide)).1 rfl
      · exact (hww 1 (by decide)).1 rfl
    · simp at hw

end Examples

section KleeneClosures

variable {α : Type*} [DecidableEq α]

/-- Kleene star `L^* = ⋃_{i ≥ 0} L^i` of a finite set of words `L` (`Definition 7(iii)`,
`line 235`). -/
def wordStar (L : Finset (List α)) : Set (List α) :=
  ⋃ i : ℕ, (wordSetPow L i : Set (List α))

lemma wordStar_def (L : Finset (List α)) :
    wordStar L = ⋃ i : ℕ, (wordSetPow L i : Set (List α)) := by rfl

@[simp, grind =] lemma mem_wordStar_iff {L : Finset (List α)} {w : List α} :
    w ∈ wordStar L ↔ ∃ i : ℕ, w ∈ wordSetPow L i := by
  simp [wordStar_def]

/-- Kleene plus `L^+ = ⋃_{i > 0} L^i` of a finite set of words `L` (`Definition 7(iv)`,
`line 236`). -/
def wordPlus (L : Finset (List α)) : Set (List α) :=
  ⋃ i : ℕ, (wordSetPow L (i + 1) : Set (List α))

lemma wordPlus_def (L : Finset (List α)) :
    wordPlus L = ⋃ i : ℕ, (wordSetPow L (i + 1) : Set (List α)) := by rfl

@[simp, grind =] lemma mem_wordPlus_iff {L : Finset (List α)} {w : List α} :
    w ∈ wordPlus L ↔ ∃ i : ℕ, 0 < i ∧ w ∈ wordSetPow L i := by
  simp only [wordPlus_def, Set.mem_iUnion, Finset.mem_coe]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + 1, Nat.succ_pos i, hi⟩,
    fun ⟨i, hi0, hi⟩ ↦ ⟨i - 1, by rwa [Nat.sub_add_cancel hi0]⟩⟩

private lemma wordSetPow_append {L : Finset (List α)} :
    ∀ {i j : ℕ} {u v : List α}, u ∈ wordSetPow L i → v ∈ wordSetPow L j →
      u ++ v ∈ wordSetPow L (i + j)
  | 0, j, u, v, hu, hv => by
    rw [wordSetPow_zero, Finset.mem_singleton] at hu
    subst hu
    simpa using hv
  | i + 1, j, u, v, hu, hv => by
    rw [wordSetPow_succ, mem_wordConcat_iff] at hu
    rcases hu with ⟨a, ha, u', hu', rfl⟩
    rw [Nat.succ_add, wordSetPow_succ, mem_wordConcat_iff]
    exact ⟨a, ha, u' ++ v, wordSetPow_append hu' hv, (append_assoc a u' v).symm⟩

/-- `wordStar L` contains `[]`, contains `L`, and is closed under concatenation. -/
theorem wordStar_closed (L : Finset (List α)) :
    ([] ∈ wordStar L) ∧ ((L : Set (List α)) ⊆ wordStar L) ∧
    (∀ u ∈ wordStar L, ∀ v ∈ wordStar L, u ++ v ∈ wordStar L) := by
  refine ⟨mem_wordStar_iff.mpr ⟨0, by simp⟩, fun x hx ↦ ?_, ?_⟩
  · have hx' : x ∈ L := hx
    exact mem_wordStar_iff.mpr ⟨1, by simp [hx']⟩
  · rintro u hu v hv
    rcases mem_wordStar_iff.mp hu with ⟨i, hi⟩
    rcases mem_wordStar_iff.mp hv with ⟨j, hj⟩
    exact mem_wordStar_iff.mpr ⟨i + j, wordSetPow_append hi hj⟩

/-- `wordStar L` is the smallest superset of `L` containing `[]` and closed under concatenation
(`Definition 7(iii)`). -/
theorem wordStar_subset_of_closed {L : Finset (List α)} {S : Set (List α)}
    (hL : (L : Set (List α)) ⊆ S) (hnil : [] ∈ S)
    (hmul : ∀ u ∈ S, ∀ v ∈ S, u ++ v ∈ S) :
    wordStar L ⊆ S := by
  have hpow : ∀ (i : ℕ) {w : List α}, w ∈ wordSetPow L i → w ∈ S := by
    intro i
    induction i with
    | zero =>
      intro w hw
      rw [wordSetPow_zero, Finset.mem_singleton] at hw
      exact hw ▸ hnil
    | succ i ih =>
      intro w hw
      rw [wordSetPow_succ, mem_wordConcat_iff] at hw
      rcases hw with ⟨a, ha, u, hu, rfl⟩
      exact hmul a (hL ha) u (ih hu)
  intro w hw
  rcases mem_wordStar_iff.mp hw with ⟨i, hi⟩
  exact hpow i hi

/-- `wordPlus L` contains `L`, is closed under concatenation, and excludes `[]` whenever `[] ∉ L`
(`Definition 7(iv)`). -/
theorem wordPlus_closed (L : Finset (List α)) :
    ((L : Set (List α)) ⊆ wordPlus L) ∧
    (∀ u ∈ wordPlus L, ∀ v ∈ wordPlus L, u ++ v ∈ wordPlus L) ∧
    ([] ∉ L → [] ∉ wordPlus L) := by
  refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
  · have hx' : x ∈ L := hx
    exact mem_wordPlus_iff.mpr ⟨1, Nat.one_pos, by simp [hx']⟩
  · rintro u hu v hv
    rcases mem_wordPlus_iff.mp hu with ⟨i, hi0, hi⟩
    rcases mem_wordPlus_iff.mp hv with ⟨j, hj0, hj⟩
    exact mem_wordPlus_iff.mpr ⟨i + j, by omega, wordSetPow_append hi hj⟩
  · intro hnil hmem
    rcases mem_wordPlus_iff.mp hmem with ⟨i, hi0, hi⟩
    cases i with
    | zero => omega
    | succ m =>
      rw [wordSetPow_succ, mem_wordConcat_iff] at hi
      rcases hi with ⟨a, ha, u, _, hau⟩
      have ha0 : a = [] := (append_eq_nil_iff.mp hau).1
      exact hnil (ha0 ▸ ha)

/-- `wordPlus L` is the smallest superset of `L` closed under concatenation (`Definition 7(iv)`). -/
theorem wordPlus_subset_of_closed {L : Finset (List α)} {S : Set (List α)}
    (hL : (L : Set (List α)) ⊆ S)
    (hmul : ∀ u ∈ S, ∀ v ∈ S, u ++ v ∈ S) :
    wordPlus L ⊆ S := by
  have hpow : ∀ (m : ℕ) {w : List α}, w ∈ wordSetPow L (m + 1) → w ∈ S := by
    intro m
    induction m with
    | zero =>
      intro w hw
      rw [wordSetPow_succ, wordSetPow_zero, mem_wordConcat_iff] at hw
      rcases hw with ⟨a, ha, u, hu, rfl⟩
      rw [Finset.mem_singleton] at hu
      subst hu
      simpa using hL ha
    | succ k ih =>
      intro w hw
      rw [wordSetPow_succ, mem_wordConcat_iff] at hw
      rcases hw with ⟨a, ha, u, hu, rfl⟩
      exact hmul a (hL ha) u (ih hu)
  intro w hw
  rcases mem_wordPlus_iff.mp hw with ⟨i, hi0, hi⟩
  cases i with
  | zero => omega
  | succ m => exact hpow m hi

end KleeneClosures

end Papers.arxiv_2307_12593
