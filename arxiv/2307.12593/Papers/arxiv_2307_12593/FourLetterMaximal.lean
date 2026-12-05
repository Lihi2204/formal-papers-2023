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

public import Papers.arxiv_2307_12593.UpperHalfReduction

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characterization of Maximal Three-Letter Codes and Exact Count for Four-Letter Codes

This module formalizes Proposition 1 (`\label{proposition:fimmel}`, lines 239–243, citing Fimmel
et al.) and Theorem 5 (Section 5, lines 813–844) of Stanovnik, Moškon, and Mraz
(`arXiv:2307.12593v1`), giving:
- the exact characterization of maximal three-letter non-overlapping codes for $q \ge 2$, and
- the exact closed-form count of distinct maximal four-letter $q$-ary non-overlapping codes for
  $q \ge 3$.

## Main declarations

- `Papers.arxiv_2307_12593.isMaximalNonOverlappingCode_three_iff`: Proposition 1.
- `Papers.arxiv_2307_12593.maximalFourLetterCodes`: Finset of all maximal four-letter codes.
- `Papers.arxiv_2307_12593.card_maximalFourLetterCodes`: Theorem 5.

## Source correspondence

- `main.tex`:
  - Proposition 1 (`lines 239–243`) —
    `isMaximalNonOverlappingCode_three_iff`.
  - Theorem 5 (`lines 813–844`) — `card_maximalFourLetterCodes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12593

open List (NonOverlappingWords nonOverlappingWords_def
  nonOverlappingWords_iff_no_proper_prefix_suffix nonOverlappingWords_self_iff_isBifixFree
  IsNonOverlappingCode isNonOverlappingCode_def isNonOverlappingCode_empty
  IsMaximalNonOverlappingCode isMaximalNonOverlappingCode_def
  isMaximalNonOverlappingCode_iff_forall_insert IsMaximumNonOverlappingCode
  isMaximumNonOverlappingCode_def isMaximumNonOverlappingCode_iff_card_eq
  isMaximumNonOverlappingCode_iff_card_eq_of_fintype nonOverlappingCodes
  mem_nonOverlappingCodes_iff maxNonOverlappingSize maxNonOverlappingSize_def
  card_le_maxNonOverlappingSize card_le_maxNonOverlappingSize_of_fintype
  exists_isMaximumNonOverlappingCode numMaximumNonOverlappingCodes
  numMaximumNonOverlappingCodes_def mapCodeEquiv card_mapCodeEquiv
  isNonOverlappingCode_mapCodeEquiv_iff maxNonOverlappingSize_two
  exists_isMaximum_blackburnCode_two BlackburnNonOverlappingConjectureAt
  blackburnNonOverlappingConjectureAt_def blackburnNonOverlappingConjectureAt_iff
  BlackburnNonOverlappingConjecture blackburnNonOverlappingConjecture_def
  blackburnNonOverlappingConjecture_iff wordConcat wordConcat_def mem_wordConcat_iff
  wordConcat_empty_left wordConcat_empty_right card_wordConcat_of_length_eq
  wordSetPow wordSetPow_zero wordSetPow_succ card_wordSetPow_of_length_eq
  blackburnCode blackburnCode_def mem_blackburnCode_iff isNonOverlappingCode_blackburnCode
  card_blackburnCode_top)

section ThreeAndFourMaximal

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Proposition 1 (`\label{proposition:fimmel}`, lines 239–243, citing Fimmel et al., Thm. 5.3):
over an alphabet $\Sigma$ of size $q \ge 2$, a three-letter code $C$ is a maximal non-overlapping
code if and only if $C = (L_1 R_2) \cup (L_2 R_1)$ where $(L_1, R_1)$ partitions $\Sigma$ into
two non-empty parts and $(L_2, R_2)$ partitions $(L_1 R_1)$. -/
theorem isMaximalNonOverlappingCode_three_iff (hq : 2 ≤ Fintype.card α) (C : Finset (List α)) :
    IsMaximalNonOverlappingCode 3 C ↔
      ∃ L₁ R₁ L₂ R₂ : Finset (List α),
        (L₁ ∪ R₁ = List.wordsOfLength α 1 ∧
          Disjoint L₁ R₁ ∧ L₁.Nonempty ∧ R₁.Nonempty) ∧
        (L₂ ∪ R₂ = wordConcat L₁ R₁ ∧ Disjoint L₂ R₂) ∧
        C = wordConcat L₁ R₂ ∪ wordConcat L₂ R₁ := by
  constructor
  · intro hmax
    obtain ⟨L, R, hLR, hC⟩ := IsMaximalNonOverlappingCode.inFimmelClass le_rfl hq hmax
    refine ⟨L 1, R 1, L 2, R 2, hLR.2.1, ?_, ?_⟩
    · have h2 := hLR.2.2 2 (by decide)
      have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
      simpa [hIcc] using h2
    · rw [← hC, fimmelCode_def]
      have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
      rw [hIcc, Finset.biUnion_insert, Finset.singleton_biUnion]
  · rintro ⟨L₁, R₁, L₂, R₂, hpart1, hpart2, rfl⟩
    let L : ℕ → Finset (List α) := fun i ↦ if i = 1 then L₁ else if i = 2 then L₂ else ∅
    let R : ℕ → Finset (List α) := fun i ↦ if i = 1 then R₁ else if i = 2 then R₂ else ∅
    have hLR : IsFimmelPartitionSeq 3 L R := by
      refine ⟨le_rfl, ?_, ?_⟩
      · simpa [L, R] using hpart1
      · intro i hi
        have hi2 : i = 2 := by
          rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
          omega
        subst hi2
        have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
        simpa [L, R, hIcc] using hpart2
    have hC : fimmelCode 3 L R = wordConcat L₁ R₂ ∪ wordConcat L₂ R₁ := by
      rw [fimmelCode_def]
      have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
      rw [hIcc, Finset.biUnion_insert, Finset.singleton_biUnion]
      simp [L, R]
    rw [← hC, isMaximalNonOverlappingCode_fimmelCode_iff hLR]
    refine ⟨?_, ?_, fun _ heven ↦ by rcases heven with ⟨k, hk⟩; omega,
      fun _ heven ↦ by rcases heven with ⟨k, hk⟩; omega⟩
    · intro i hi hLi hRni x hx
      left
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
      interval_cases i
      · simp only [Nat.reduceSubDiff, R, OfNat.ofNat_ne_one, ↓reduceIte] at hRni
        have hL2 : L 2 = wordConcat L₁ R₁ := by
          have := hpart2.1
          rw [hRni, Finset.union_empty] at this
          simpa [L] using this
        obtain ⟨r, hr⟩ := hpart1.2.2.2
        have hx1 : x ∈ L₁ := by simpa [L] using hx
        refine ⟨2, by decide, ?_, x ++ r, ?_, List.prefix_append x r⟩
        · simpa [R] using hpart1.2.2.2
        · rw [hL2]
          exact mem_wordConcat_iff.mpr ⟨x, hx1, r, hr, rfl⟩
      · simp only [Nat.reduceSubDiff, R, ↓reduceIte] at hRni
        rw [hRni] at hpart1
        exact False.elim (Finset.not_nonempty_empty hpart1.2.2.2)
    · intro i hi hRi hLni x hx
      left
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
      interval_cases i
      · simp only [Nat.reduceSubDiff, L, OfNat.ofNat_ne_one, ↓reduceIte] at hLni
        have hR2 : R 2 = wordConcat L₁ R₁ := by
          have := hpart2.1
          rw [hLni, Finset.empty_union] at this
          simpa [R] using this
        obtain ⟨l, hl⟩ := hpart1.2.2.1
        have hx1 : x ∈ R₁ := by simpa [R] using hx
        refine ⟨2, by decide, ?_, l ++ x, ?_, List.suffix_append l x⟩
        · simpa [L] using hpart1.2.2.1
        · rw [hR2]
          exact mem_wordConcat_iff.mpr ⟨l, hl, x, hx1, rfl⟩
      · simp only [Nat.reduceSubDiff, L, ↓reduceIte] at hLni
        rw [hLni] at hpart1
        exact False.elim (Finset.not_nonempty_empty hpart1.2.2.1)

end ThreeAndFourMaximal

/-- The finite set of all maximal four-letter non-overlapping codes over `α`. -/
noncomputable def maximalFourLetterCodes (α : Type*) [Fintype α] [DecidableEq α] :
    Finset (Finset (List α)) :=
  @Finset.filter _ (IsMaximalNonOverlappingCode 4) (Classical.decPred _)
    (List.wordsOfLength α 4).powerset

lemma maximalFourLetterCodes_def (α : Type*) [Fintype α] [DecidableEq α] :
    maximalFourLetterCodes α =
      @Finset.filter _ (IsMaximalNonOverlappingCode 4) (Classical.decPred _)
        (List.wordsOfLength α 4).powerset := by rfl

private def fourTupleAmbient (α : Type*) [Fintype α] [DecidableEq α] :
    Finset (Finset (List α) × Finset (List α) × Finset (List α)) :=
  (List.wordsOfLength α 1).powerset ×ˢ
    ((List.wordsOfLength α 2).powerset ×ˢ (List.wordsOfLength α 3).powerset)

section FourMaximal

variable {α : Type*} [Fintype α] [DecidableEq α]

@[simp, grind =] lemma mem_maximalFourLetterCodes_iff {C : Finset (List α)} :
    C ∈ maximalFourLetterCodes α ↔ IsMaximalNonOverlappingCode 4 C := by
  simp only [maximalFourLetterCodes, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun c hc ↦ List.mem_wordsOfLength.mpr (h.1.1 c hc), h⟩⟩

private def fourLetterSeq (L₁ R₁ L₂ R₂ L₃ R₃ : Finset (List α)) :
    (ℕ → Finset (List α)) × (ℕ → Finset (List α)) :=
  (fun i ↦ if i = 1 then L₁ else if i = 2 then L₂ else if i = 3 then L₃ else ∅,
   fun i ↦ if i = 1 then R₁ else if i = 2 then R₂ else if i = 3 then R₃ else ∅)

omit [Fintype α] [DecidableEq α] in
@[simp] private lemma fourLetterSeq_fst_one (L₁ R₁ L₂ R₂ L₃ R₃ : Finset (List α)) :
    (fourLetterSeq L₁ R₁ L₂ R₂ L₃ R₃).1 1 = L₁ := rfl
omit [Fintype α] [DecidableEq α] in
@[simp] private lemma fourLetterSeq_fst_two (L₁ R₁ L₂ R₂ L₃ R₃ : Finset (List α)) :
    (fourLetterSeq L₁ R₁ L₂ R₂ L₃ R₃).1 2 = L₂ := rfl
omit [Fintype α] [DecidableEq α] in
@[simp] private lemma fourLetterSeq_fst_three (L₁ R₁ L₂ R₂ L₃ R₃ : Finset (List α)) :
    (fourLetterSeq L₁ R₁ L₂ R₂ L₃ R₃).1 3 = L₃ := rfl
omit [Fintype α] [DecidableEq α] in
@[simp] private lemma fourLetterSeq_snd_one (L₁ R₁ L₂ R₂ L₃ R₃ : Finset (List α)) :
    (fourLetterSeq L₁ R₁ L₂ R₂ L₃ R₃).2 1 = R₁ := rfl
omit [Fintype α] [DecidableEq α] in
@[simp] private lemma fourLetterSeq_snd_two (L₁ R₁ L₂ R₂ L₃ R₃ : Finset (List α)) :
    (fourLetterSeq L₁ R₁ L₂ R₂ L₃ R₃).2 2 = R₂ := rfl
omit [Fintype α] [DecidableEq α] in
@[simp] private lemma fourLetterSeq_snd_three (L₁ R₁ L₂ R₂ L₃ R₃ : Finset (List α)) :
    (fourLetterSeq L₁ R₁ L₂ R₂ L₃ R₃).2 3 = R₃ := rfl

private def IsValidFourTuple (L₁ L₂ L₃ : Finset (List α)) : Prop :=
  let W₁ := List.wordsOfLength α 1
  let R₁ := W₁ \ L₁
  let W₂ := wordConcat L₁ R₁
  let R₂ := W₂ \ L₂
  let W₃ := wordConcat L₁ R₂ ∪ wordConcat L₂ R₁
  L₁ ⊆ W₁ ∧ L₁.Nonempty ∧ R₁.Nonempty ∧
  L₂ ⊆ W₂ ∧
  L₃ ⊆ W₃ ∧
  (L₂ = ∅ → ∀ y ∈ W₂, ∃ z ∈ W₃ \ L₃, y <:+ z) ∧
  (R₂ = ∅ → ∀ x ∈ W₂, ∃ z ∈ L₃, x <+: z)

private noncomputable instance instDecidableIsValidFourTuple
    (L₁ L₂ L₃ : Finset (List α)) : Decidable (IsValidFourTuple L₁ L₂ L₃) :=
  Classical.propDecidable _

private lemma mem_fourTupleAmbient_of_isValidFourTuple {L₁ L₂ L₃ : Finset (List α)}
    (h : IsValidFourTuple L₁ L₂ L₃) :
    (L₁, L₂, L₃) ∈ fourTupleAmbient α := by
  rcases h with ⟨hL₁, _, _, hL₂, hL₃, _, _⟩
  have hW₂_len : ∀ w ∈ wordConcat L₁ (List.wordsOfLength α 1 \ L₁), w.length = 2 := by
    intro w hw
    rcases mem_wordConcat_iff.mp hw with ⟨a, ha, b, hb, rfl⟩
    have ha1 := List.mem_wordsOfLength.mp (hL₁ ha)
    have hb1 := List.mem_wordsOfLength.mp (Finset.sdiff_subset hb)
    simp [ha1, hb1]
  have hW₃_len : ∀ w ∈ wordConcat L₁ (wordConcat L₁ (List.wordsOfLength α 1 \ L₁) \ L₂) ∪
      wordConcat L₂ (List.wordsOfLength α 1 \ L₁), w.length = 3 := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw1 | hw2
    · rcases mem_wordConcat_iff.mp hw1 with ⟨a, ha, y, hy, rfl⟩
      simp [List.mem_wordsOfLength.mp (hL₁ ha), hW₂_len y (Finset.sdiff_subset hy)]
    · rcases mem_wordConcat_iff.mp hw2 with ⟨x, hx, b, hb, rfl⟩
      simp [hW₂_len x (hL₂ hx), List.mem_wordsOfLength.mp (Finset.sdiff_subset hb)]
  simp only [fourTupleAmbient, Finset.mem_product, Finset.mem_powerset]
  exact ⟨hL₁,
    fun w hw ↦ List.mem_wordsOfLength.mpr (hW₂_len w (hL₂ hw)),
    fun w hw ↦ List.mem_wordsOfLength.mpr (hW₃_len w (hL₃ hw))⟩

private lemma isValidFourTuple_iff_maximal_seq (hq : 3 ≤ Fintype.card α)
    {L₁ L₂ L₃ : Finset (List α)} :
    IsValidFourTuple L₁ L₂ L₃ ↔
      let W₁ := List.wordsOfLength α 1
      let R₁ := W₁ \ L₁
      let W₂ := wordConcat L₁ R₁
      let R₂ := W₂ \ L₂
      let W₃ := wordConcat L₁ R₂ ∪ wordConcat L₂ R₁
      let seq := fourLetterSeq L₁ R₁ L₂ R₂ L₃ (W₃ \ L₃)
      IsFimmelPartitionSeq 4 seq.1 seq.2 ∧ IsFimmelMaximalityCondition 4 seq.1 seq.2 := by
  dsimp only [IsValidFourTuple]
  set W₁ := List.wordsOfLength α 1
  set R₁ := W₁ \ L₁
  set W₂ := wordConcat L₁ R₁
  set R₂ := W₂ \ L₂
  set W₃ := wordConcat L₁ R₂ ∪ wordConcat L₂ R₁
  set R₃ := W₃ \ L₃
  constructor
  · rintro ⟨hL₁W₁, hL₁ne, hR₁ne, hL₂W₂, hL₃W₃, hL₂0, hR₂0⟩
    have hLR : IsFimmelPartitionSeq 4
        (fourLetterSeq L₁ R₁ L₂ R₂ L₃ R₃).1 (fourLetterSeq L₁ R₁ L₂ R₂ L₃ R₃).2 := by
      refine ⟨by decide, ?_, ?_⟩
      · simp only [fourLetterSeq_fst_one, fourLetterSeq_snd_one]
        exact ⟨Finset.union_sdiff_of_subset hL₁W₁, disjoint_sdiff_self_right, hL₁ne, hR₁ne⟩
      · intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi2, hi3⟩
        interval_cases i
        · have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
          simp only [hIcc, Finset.singleton_biUnion, Nat.reduceSubDiff,
            fourLetterSeq_fst_one, fourLetterSeq_fst_two,
            fourLetterSeq_snd_one, fourLetterSeq_snd_two]
          exact ⟨Finset.union_sdiff_of_subset hL₂W₂, disjoint_sdiff_self_right⟩
        · have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
          simp only [hIcc, Finset.biUnion_insert, Finset.singleton_biUnion, Nat.reduceSubDiff,
            fourLetterSeq_fst_one, fourLetterSeq_fst_two, fourLetterSeq_fst_three,
            fourLetterSeq_snd_one, fourLetterSeq_snd_two, fourLetterSeq_snd_three]
          exact ⟨Finset.union_sdiff_of_subset hL₃W₃, disjoint_sdiff_self_right⟩
    refine ⟨hLR, ?_, ?_, fun hq2 ↦ absurd hq2 (by omega), fun hq2 ↦ absurd hq2 (by omega)⟩
    · intro i hi hLi hRni x hx
      left
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hi3⟩
      interval_cases i
      · simp only [Nat.reduceSubDiff, fourLetterSeq_snd_three] at hRni
        simp only [fourLetterSeq_fst_one] at hx
        by_cases hR₂ne : R₂.Nonempty
        · obtain ⟨w, hw⟩ := hR₂ne
          have hxw : x ++ w ∈ wordConcat L₁ R₂ :=
            mem_wordConcat_iff.mpr ⟨x, hx, w, hw, rfl⟩
          have hxwL₃ : x ++ w ∈ L₃ := by
            have hmemW₃ : x ++ w ∈ W₃ := Finset.mem_union_left (wordConcat L₂ R₁) hxw
            have hL₃eq : L₃ = W₃ := by
              have := Finset.union_sdiff_of_subset hL₃W₃
              rwa [show W₃ \ L₃ = R₃ from rfl, hRni, Finset.union_empty] at this
            rwa [hL₃eq]
          exact ⟨3, by decide, by simpa using hR₁ne, x ++ w, by simpa using hxwL₃,
            List.prefix_append x w⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hR₂ne
          have hL₂eq : L₂ = W₂ := by
            have := Finset.union_sdiff_of_subset hL₂W₂
            rwa [show W₂ \ L₂ = R₂ from rfl, hR₂ne, Finset.union_empty] at this
          obtain ⟨r, hr⟩ := hR₁ne
          have hxr : x ++ r ∈ L₂ := by
            rw [hL₂eq]; exact mem_wordConcat_iff.mpr ⟨x, hx, r, hr, rfl⟩
          have hxrr : (x ++ r) ++ r ∈ L₃ := by
            have h1 : (x ++ r) ++ r ∈ W₃ := Finset.mem_union_right (wordConcat L₁ R₂)
              (mem_wordConcat_iff.mpr ⟨x ++ r, hxr, r, hr, rfl⟩)
            have hL₃eq : L₃ = W₃ := by
              have := Finset.union_sdiff_of_subset hL₃W₃
              rwa [show W₃ \ L₃ = R₃ from rfl, hRni, Finset.union_empty] at this
            rwa [hL₃eq]
          exact ⟨3, by decide,
            by simp only [Nat.reduceSubDiff, fourLetterSeq_snd_one]; exact ⟨r, hr⟩,
            (x ++ r) ++ r, by simpa using hxrr,
            (List.prefix_append x r).trans (List.prefix_append (x ++ r) r)⟩
      · simp only [Nat.reduceSubDiff, fourLetterSeq_snd_two] at hRni
        simp only [fourLetterSeq_fst_two] at hx
        obtain ⟨z, hzL₃, hxz⟩ := hR₂0 hRni x (hL₂W₂ hx)
        exact ⟨3, by decide, by simpa using hR₁ne, z, by simpa using hzL₃, hxz⟩
      · simp only [Nat.reduceSubDiff, fourLetterSeq_snd_one] at hRni
        exact False.elim (Finset.not_nonempty_empty (hRni ▸ hR₁ne))
    · intro i hi hRi hLni x hx
      left
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hi3⟩
      interval_cases i
      · simp only [Nat.reduceSubDiff, fourLetterSeq_fst_three] at hLni
        simp only [fourLetterSeq_snd_one] at hx
        by_cases hL₂ne : L₂.Nonempty
        · obtain ⟨w, hw⟩ := hL₂ne
          have hwx : w ++ x ∈ wordConcat L₂ R₁ :=
            mem_wordConcat_iff.mpr ⟨w, hw, x, hx, rfl⟩
          have hwxR₃ : w ++ x ∈ R₃ := by
            have hmemW₃ : w ++ x ∈ W₃ := Finset.mem_union_right (wordConcat L₁ R₂) hwx
            have hR₃eq : R₃ = W₃ := by
              change W₃ \ L₃ = W₃
              rw [hLni, Finset.sdiff_empty]
            rwa [hR₃eq]
          exact ⟨3, by decide, by simpa using hL₁ne, w ++ x, by simpa using hwxR₃,
            List.suffix_append w x⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hL₂ne
          have hR₂eq : R₂ = W₂ := by
            change W₂ \ L₂ = W₂
            rw [hL₂ne, Finset.sdiff_empty]
          obtain ⟨l, hl⟩ := hL₁ne
          have hlx : l ++ x ∈ R₂ := by
            rw [hR₂eq]; exact mem_wordConcat_iff.mpr ⟨l, hl, x, hx, rfl⟩
          have hllx : l ++ (l ++ x) ∈ R₃ := by
            have h1 : l ++ (l ++ x) ∈ W₃ := Finset.mem_union_left (wordConcat L₂ R₁)
              (mem_wordConcat_iff.mpr ⟨l, hl, l ++ x, hlx, rfl⟩)
            have hR₃eq : R₃ = W₃ := by
              change W₃ \ L₃ = W₃
              rw [hLni, Finset.sdiff_empty]
            rwa [hR₃eq]
          exact ⟨3, by decide,
            by simp only [Nat.reduceSubDiff, fourLetterSeq_fst_one]; exact ⟨l, hl⟩,
            l ++ (l ++ x), by simpa using hllx,
            (List.suffix_append l x).trans (List.suffix_append l (l ++ x))⟩
      · simp only [Nat.reduceSubDiff, fourLetterSeq_fst_two] at hLni
        simp only [fourLetterSeq_snd_two] at hx
        obtain ⟨z, hzR₃, hxz⟩ := hL₂0 hLni x (Finset.sdiff_subset hx)
        exact ⟨3, by decide, by simpa using hL₁ne, z, by simpa using hzR₃, hxz⟩
      · simp only [Nat.reduceSubDiff, fourLetterSeq_fst_one] at hLni
        exact False.elim (Finset.not_nonempty_empty (hLni ▸ hL₁ne))
  · rintro ⟨hLR, hcond1, hcond2, _, _⟩
    have h1 := hLR.2.1
    simp only [fourLetterSeq_fst_one, fourLetterSeq_snd_one] at h1
    have hL₁W₁ : L₁ ⊆ W₁ := by
      change L₁ ⊆ List.wordsOfLength α 1
      rw [← h1.1]; exact Finset.subset_union_left
    have h2 := hLR.2.2 2 (by decide)
    have hIcc2 : Finset.Icc 1 (2 - 1) = {1} := by decide
    simp only [hIcc2, Finset.singleton_biUnion, Nat.reduceSubDiff,
      fourLetterSeq_fst_one, fourLetterSeq_fst_two,
      fourLetterSeq_snd_one, fourLetterSeq_snd_two] at h2
    have hL₂W₂ : L₂ ⊆ W₂ := by
      change L₂ ⊆ wordConcat L₁ R₁
      rw [← h2.1]; exact Finset.subset_union_left
    have h3 := hLR.2.2 3 (by decide)
    have hIcc3 : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
    simp only [hIcc3, Finset.biUnion_insert, Finset.singleton_biUnion, Nat.reduceSubDiff,
      fourLetterSeq_fst_one, fourLetterSeq_fst_two, fourLetterSeq_fst_three,
      fourLetterSeq_snd_one, fourLetterSeq_snd_two, fourLetterSeq_snd_three] at h3
    have hL₃W₃ : L₃ ⊆ W₃ := by
      change L₃ ⊆ wordConcat L₁ R₂ ∪ wordConcat L₂ R₁
      rw [← h3.1]; exact Finset.subset_union_left
    refine ⟨hL₁W₁, h1.2.2.1, h1.2.2.2, hL₂W₂, hL₃W₃, ?_, ?_⟩
    · intro hL₂0 y hyW₂
      have hyR₂ : y ∈ (fourLetterSeq L₁ R₁ L₂ R₂ L₃ R₃).2 2 := by
        simp only [fourLetterSeq_snd_two]
        change y ∈ W₂ \ L₂
        rw [hL₂0, Finset.sdiff_empty]
        exact hyW₂
      have hL₂' : (fourLetterSeq L₁ R₁ L₂ R₂ L₃ R₃).1 (4 - 2) = ∅ := by simpa using hL₂0
      rcases hcond2 2 (by decide) ⟨y, hyR₂⟩ hL₂' y hyR₂ with
        ⟨j, hj, _, z, hzR, hyz⟩ | ⟨hq2, _, _⟩
      · rcases Finset.mem_Icc.mp hj with ⟨hj3, hj3'⟩
        have hj_eq : j = 3 := by omega
        subst hj_eq
        exact ⟨z, by simpa using hzR, hyz⟩
      · exact absurd hq2 (by omega)
    · intro hR₂0 x hxW₂
      have hxL₂ : x ∈ (fourLetterSeq L₁ R₁ L₂ R₂ L₃ R₃).1 2 := by
        simp only [fourLetterSeq_fst_two]
        have hL₂eq : L₂ = W₂ := by
          have := Finset.union_sdiff_of_subset hL₂W₂
          rwa [show W₂ \ L₂ = R₂ from rfl, hR₂0, Finset.union_empty] at this
        rwa [hL₂eq]
      have hR₂' : (fourLetterSeq L₁ R₁ L₂ R₂ L₃ R₃).2 (4 - 2) = ∅ := by simpa using hR₂0
      rcases hcond1 2 (by decide) ⟨x, hxL₂⟩ hR₂' x hxL₂ with
        ⟨j, hj, _, z, hzL, hxz⟩ | ⟨hq2, _, _⟩
      · rcases Finset.mem_Icc.mp hj with ⟨hj3, hj3'⟩
        have hj_eq : j = 3 := by omega
        subst hj_eq
        exact ⟨z, by simpa using hzL, hxz⟩
      · exact absurd hq2 (by omega)

private lemma validFourTuple_bijection (hq : 3 ≤ Fintype.card α) :
    (maximalFourLetterCodes α).card =
      ((fourTupleAmbient α).filter fun t ↦ IsValidFourTuple t.1 t.2.1 t.2.2).card := by
  symm
  refine Finset.card_bij
    (fun t _ ↦
      let W₁ := List.wordsOfLength α 1
      let R₁ := W₁ \ t.1
      let W₂ := wordConcat t.1 R₁
      let R₂ := W₂ \ t.2.1
      let W₃ := wordConcat t.1 R₂ ∪ wordConcat t.2.1 R₁
      let seq := fourLetterSeq t.1 R₁ t.2.1 R₂ t.2.2 (W₃ \ t.2.2)
      fimmelCode 4 seq.1 seq.2)
    (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun C hC ↦ ?_)
  · simp only [Finset.mem_filter] at ht
    obtain ⟨hLR, hcond⟩ := (isValidFourTuple_iff_maximal_seq hq).mp ht.2
    exact mem_maximalFourLetterCodes_iff.mpr
      ((isMaximalNonOverlappingCode_fimmelCode_iff hLR).mpr hcond)
  · simp only [Finset.mem_filter] at ht₁ ht₂
    obtain ⟨hLR₁, hcond₁⟩ := (isValidFourTuple_iff_maximal_seq hq).mp ht₁.2
    obtain ⟨hLR₂, _⟩ := (isValidFourTuple_iff_maximal_seq hq).mp ht₂.2
    have hmax₁ := (isMaximalNonOverlappingCode_fimmelCode_iff hLR₁).mpr hcond₁
    have hseq := fimmelPartitionSeq_unique_of_odd_or_three_le_q hLR₁ hLR₂ (Or.inr hq) hmax₁ heq
    have hL1 := (hseq 1 (by decide)).1
    have hL2 := (hseq 2 (by decide)).1
    have hL3 := (hseq 3 (by decide)).1
    simp only [fourLetterSeq_fst_one, fourLetterSeq_fst_two, fourLetterSeq_fst_three]
      at hL1 hL2 hL3
    rcases t₁ with ⟨a₁, b₁, c₁⟩
    rcases t₂ with ⟨a₂, b₂, c₂⟩
    simp only at hL1 hL2 hL3
    subst hL1; subst hL2; subst hL3; rfl
  · rw [mem_maximalFourLetterCodes_iff] at hC
    obtain ⟨L, R, hLR, hCeq⟩ := IsMaximalNonOverlappingCode.inFimmelClass (by decide) (by omega) hC
    set W₁ := List.wordsOfLength α 1
    set R₁ := W₁ \ L 1
    set W₂ := wordConcat (L 1) R₁
    set R₂ := W₂ \ L 2
    set W₃ := wordConcat (L 1) R₂ ∪ wordConcat (L 2) R₁
    have hR1 : R 1 = R₁ := by
      change R 1 = List.wordsOfLength α 1 \ L 1
      rw [← hLR.2.1.1, Finset.union_sdiff_cancel_left hLR.2.1.2.1]
    have h2 := hLR.2.2 2 (by decide)
    have hIcc2 : Finset.Icc 1 (2 - 1) = {1} := by decide
    simp only [hIcc2, Finset.singleton_biUnion, Nat.reduceSubDiff] at h2
    have hR2 : R 2 = R₂ := by
      change R 2 = wordConcat (L 1) R₁ \ L 2
      rw [← hR1, ← h2.1, Finset.union_sdiff_cancel_left h2.2]
    have h3 := hLR.2.2 3 (by decide)
    have hIcc3 : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
    simp only [hIcc3, Finset.biUnion_insert, Finset.singleton_biUnion, Nat.reduceSubDiff] at h3
    have hR3 : R 3 = W₃ \ L 3 := by
      change R 3 = (wordConcat (L 1) R₂ ∪ wordConcat (L 2) R₁) \ L 3
      rw [← hR1, ← hR2, ← h3.1, Finset.union_sdiff_cancel_left h3.2]
    have hcode_seq :
        fimmelCode 4 (fourLetterSeq (L 1) R₁ (L 2) R₂ (L 3) (W₃ \ L 3)).1
          (fourLetterSeq (L 1) R₁ (L 2) R₂ (L 3) (W₃ \ L 3)).2 = C := by
      rw [← hCeq, fimmelCode_def, fimmelCode_def]
      have hIcc4 : Finset.Icc 1 (4 - 1) = {1, 2, 3} := by decide
      rw [hIcc4, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion,
        Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion]
      simp [hR1, hR2, hR3]
    have hLR_seq : IsFimmelPartitionSeq 4
        (fourLetterSeq (L 1) R₁ (L 2) R₂ (L 3) (W₃ \ L 3)).1
        (fourLetterSeq (L 1) R₁ (L 2) R₂ (L 3) (W₃ \ L 3)).2 := by
      refine ⟨by decide, ?_, ?_⟩
      · simp only [fourLetterSeq_fst_one, fourLetterSeq_snd_one]
        exact ⟨by rw [← hR1]; exact hLR.2.1.1, by rw [← hR1]; exact hLR.2.1.2.1,
          hLR.2.1.2.2.1, by rw [← hR1]; exact hLR.2.1.2.2.2⟩
      · intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi2, hi3⟩
        interval_cases i
        · have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
          simp only [hIcc, Finset.singleton_biUnion, Nat.reduceSubDiff,
            fourLetterSeq_fst_one, fourLetterSeq_fst_two,
            fourLetterSeq_snd_one, fourLetterSeq_snd_two]
          exact ⟨by rw [← hR2, ← hR1]; exact h2.1, by rw [← hR2]; exact h2.2⟩
        · have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
          simp only [hIcc, Finset.biUnion_insert, Finset.singleton_biUnion, Nat.reduceSubDiff,
            fourLetterSeq_fst_one, fourLetterSeq_fst_two, fourLetterSeq_fst_three,
            fourLetterSeq_snd_one, fourLetterSeq_snd_two, fourLetterSeq_snd_three]
          exact ⟨by rw [← hR3, ← hR1, ← hR2]; exact h3.1, by rw [← hR3]; exact h3.2⟩
    have hcond_seq : IsFimmelMaximalityCondition 4
        (fourLetterSeq (L 1) R₁ (L 2) R₂ (L 3) (W₃ \ L 3)).1
        (fourLetterSeq (L 1) R₁ (L 2) R₂ (L 3) (W₃ \ L 3)).2 :=
      (isMaximalNonOverlappingCode_fimmelCode_iff hLR_seq).mp (hcode_seq.symm ▸ hC)
    have hvalid : IsValidFourTuple (L 1) (L 2) (L 3) :=
      (isValidFourTuple_iff_maximal_seq hq).mpr ⟨hLR_seq, hcond_seq⟩
    exact ⟨(L 1, L 2, L 3),
      Finset.mem_filter.mpr ⟨mem_fourTupleAmbient_of_isValidFourTuple hvalid, hvalid⟩,
      hcode_seq⟩

private lemma card_powerset_filter_forall_nonempty_inter {ι β : Type*}
    [DecidableEq β] (s : Finset ι) (F : ι → Finset β)
    (hdisj : (s : Set ι).PairwiseDisjoint F) :
    ((s.biUnion F).powerset.filter (fun A ↦ ∀ i ∈ s, (A ∩ F i).Nonempty)).card =
      ∏ i ∈ s, (2 ^ (F i).card - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hdisj_s : (s : Set ι).PairwiseDisjoint F :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hdisj_a : Disjoint (F a) (s.biUnion F) := by
      rw [Finset.disjoint_left]
      intro x hxFa hxU
      rcases Finset.mem_biUnion.mp hxU with ⟨i, his, hxFi⟩
      have hdisj_ai := hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem his)) (ne_of_mem_of_not_mem his ha).symm
      exact Finset.disjoint_left.mp hdisj_ai hxFa hxFi
    rw [Finset.biUnion_insert, Finset.prod_insert ha, ← ih hdisj_s]
    have hfa_card : ((F a).powerset.filter Finset.Nonempty).card = 2 ^ (F a).card - 1 := by
      have hfilt : (F a).powerset.filter Finset.Nonempty = (F a).powerset.erase ∅ := by
        ext X
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.nonempty_iff_ne_empty,
          Finset.mem_erase]
        tauto
      rw [hfilt, Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
    rw [← hfa_card, ← Finset.card_product ((F a).powerset.filter Finset.Nonempty) _]
    symm
    refine Finset.card_bij (fun p _ ↦ p.1 ∪ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun A hA ↦ ?_)
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp ⊢
      refine ⟨Finset.union_subset (hp.1.1.trans Finset.subset_union_left)
        (hp.2.1.trans Finset.subset_union_right), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · have h1 : (p.1 ∪ p.2) ∩ F i = p.1 := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1.1,
            Finset.disjoint_iff_inter_eq_empty.mp (hdisj_a.symm.mono_left hp.2.1),
            Finset.union_empty]
        rw [h1]
        exact hp.1.2
      · have hsub : F i ⊆ s.biUnion F := Finset.subset_biUnion_of_mem F his
        have h1 : (p.1 ∪ p.2) ∩ F i = p.2 ∩ F i := by
          rw [Finset.union_inter_distrib_right,
            Finset.disjoint_iff_inter_eq_empty.mp ((hdisj_a.mono_left hp.1.1).mono_right hsub),
            Finset.empty_union]
        rw [h1]
        exact hp.2.2 i his
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp₁ hp₂
      have h1 : p₁.1 = p₂.1 := by
        have h := congrArg (· ∩ F a) heq
        simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp₁.1.1,
          Finset.inter_eq_left.mpr hp₂.1.1,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj_a.symm.mono_left hp₁.2.1),
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj_a.symm.mono_left hp₂.2.1)] using h
      have h2 : p₁.2 = p₂.2 := by
        have h := congrArg (· ∩ s.biUnion F) heq
        simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp₁.2.1,
          Finset.inter_eq_left.mpr hp₂.2.1,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj_a.mono_left hp₁.1.1),
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj_a.mono_left hp₂.1.1)] using h
      exact Prod.ext h1 h2
    · simp only [Finset.mem_filter, Finset.mem_powerset] at hA
      refine ⟨(A ∩ F a, A ∩ s.biUnion F), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨⟨Finset.inter_subset_right, hA.2 a (Finset.mem_insert_self a s)⟩,
          ⟨Finset.inter_subset_right, fun i his ↦ by
            have hsub : F i ⊆ s.biUnion F := Finset.subset_biUnion_of_mem F his
            rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]
            exact hA.2 i (Finset.mem_insert_of_mem his)⟩⟩
      · rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hA.1]

private lemma card_powerset_filter_forall_ssubset_inter {ι β : Type*}
    [DecidableEq β] (s : Finset ι) (F : ι → Finset β)
    (hdisj : (s : Set ι).PairwiseDisjoint F) :
    ((s.biUnion F).powerset.filter (fun A ↦ ∀ i ∈ s, A ∩ F i ⊂ F i)).card =
      ∏ i ∈ s, (2 ^ (F i).card - 1) := by
  classical
  rw [← card_powerset_filter_forall_nonempty_inter s F hdisj]
  set W := s.biUnion F
  refine Finset.card_bij (fun A _ ↦ W \ A) (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ heq ↦ ?_)
    (fun B hB ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
    refine ⟨Finset.sdiff_subset, fun i hi ↦ ?_⟩
    have hsub : F i ⊆ W := Finset.subset_biUnion_of_mem F hi
    have h1 : (W \ A) ∩ F i = F i \ (A ∩ F i) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨_, hxA⟩, hxF⟩; exact ⟨hxF, fun hx ↦ hxA hx.1⟩
      · rintro ⟨hxF, hxAF⟩; exact ⟨⟨hsub hxF, fun hxA ↦ hxAF ⟨hxA, hxF⟩⟩, hxF⟩
    rw [h1]
    exact Finset.sdiff_nonempty.mpr (not_le_of_gt (hA.2 i hi)).elim
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hA₁ hA₂
    rw [← Finset.sdiff_sdiff_eq_self hA₁.1, ← Finset.sdiff_sdiff_eq_self hA₂.1, heq]
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hB
    refine ⟨W \ B, ?_, Finset.sdiff_sdiff_eq_self hB.1⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.sdiff_subset, fun i hi ↦ ?_⟩
    have hsub : F i ⊆ W := Finset.subset_biUnion_of_mem F hi
    have h1 : (W \ B) ∩ F i = F i \ (B ∩ F i) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨_, hxB⟩, hxF⟩; exact ⟨hxF, fun hx ↦ hxB hx.1⟩
      · rintro ⟨hxF, hxBF⟩; exact ⟨⟨hsub hxF, fun hxB ↦ hxBF ⟨hxB, hxF⟩⟩, hxF⟩
    rw [h1]
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ ?_⟩
    obtain ⟨x, hx⟩ := hB.2 i hi
    have hx1 : x ∈ F i \ (B ∩ F i) := by rw [heq]; exact (Finset.mem_inter.mp hx).2
    exact (Finset.mem_sdiff.mp hx1).2 hx

omit [Fintype α] in
private lemma disjoint_wordConcat_four {L₁ R₁ L₂ : Finset (List α)}
    (hdisj1 : Disjoint L₁ R₁) (hL₁len : ∀ x ∈ L₁, x.length = 1)
    (hR₁len : ∀ y ∈ R₁, y.length = 1) (hL₂sub : L₂ ⊆ wordConcat L₁ R₁) :
    Disjoint (wordConcat L₁ (wordConcat L₁ R₁ \ L₂)) (wordConcat L₂ R₁) ∧
    (wordConcat L₁ (wordConcat L₁ R₁ \ L₂) ∪ wordConcat L₂ R₁).card =
      L₁.card * (L₁.card * R₁.card - L₂.card) + L₂.card * R₁.card := by
  have hW₂len : ∀ w ∈ wordConcat L₁ R₁, w.length = 2 := by
    intro w hw
    rcases mem_wordConcat_iff.mp hw with ⟨a, ha, b, hb, rfl⟩
    simp [hL₁len a ha, hR₁len b hb]
  have hdisjW₃ : Disjoint (wordConcat L₁ (wordConcat L₁ R₁ \ L₂)) (wordConcat L₂ R₁) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases mem_wordConcat_iff.mp hw1 with ⟨a₁, ha₁, y, hy, rfl⟩
    rcases mem_wordConcat_iff.mp hw2 with ⟨x, hx, b₂, _, heq⟩
    rcases mem_wordConcat_iff.mp (Finset.mem_sdiff.mp hy).1 with ⟨a₂, ha₂, b₁', _, rfl⟩
    rcases mem_wordConcat_iff.mp (hL₂sub hx) with ⟨u₁, hu₁, b₁, hb₁, rfl⟩
    rcases List.length_eq_one_iff.mp (hL₁len a₁ ha₁) with ⟨c₁, rfl⟩
    rcases List.length_eq_one_iff.mp (hL₁len a₂ ha₂) with ⟨c₂, rfl⟩
    rcases List.length_eq_one_iff.mp (hL₁len u₁ hu₁) with ⟨d₁, rfl⟩
    rcases List.length_eq_one_iff.mp (hR₁len b₁ hb₁) with ⟨e₁, rfl⟩
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
    exact Finset.disjoint_left.mp hdisj1 ha₂ (heq.2.1 ▸ hb₁)
  refine ⟨hdisjW₃, ?_⟩
  rw [Finset.card_union_of_disjoint hdisjW₃,
    card_wordConcat_of_length_eq hL₁len,
    card_wordConcat_of_length_eq (fun x hx ↦ hW₂len x (hL₂sub hx)),
    Finset.card_sdiff_of_subset hL₂sub,
    card_wordConcat_of_length_eq hL₁len]

/-- Theorem 5 (`Section 5`, lines 813–844): for $q \ge 3$, the number of distinct maximal
four-letter $q$-ary non-overlapping codes equals
$$\sum_{m=1}^{q-1} \binom{q}{m} \Bigl( 2(2^{q-m} - 1)^{m(q-m)} + (2^m + 2^{q-m})^{m(q-m)}
- 2^{m^2(q-m)} - 2^{m(q-m)^2} \Bigr).$$ -/
theorem card_maximalFourLetterCodes (hq : 3 ≤ Fintype.card α) :
    (maximalFourLetterCodes α).card =
      ∑ m ∈ Finset.Icc 1 (Fintype.card α - 1),
        (Fintype.card α).choose m *
          (2 * (2 ^ (Fintype.card α - m) - 1) ^ (m * (Fintype.card α - m)) +
            (2 ^ m + 2 ^ (Fintype.card α - m)) ^ (m * (Fintype.card α - m)) -
            2 ^ (m ^ 2 * (Fintype.card α - m)) -
            2 ^ (m * (Fintype.card α - m) ^ 2)) := by
  classical
  set q := Fintype.card α
  set W₁ := List.wordsOfLength α 1
  have hW₁card : W₁.card = q := by rw [List.card_wordsOfLength, pow_one]
  have hW₁len : ∀ w ∈ W₁, w.length = 1 := fun w hw ↦ List.mem_wordsOfLength.mp hw
  rw [validFourTuple_bijection hq]
  set S₁ := W₁.powerset.filter (fun L₁ ↦ L₁.Nonempty ∧ (W₁ \ L₁).Nonempty)
  have hsplit1 :
      ((fourTupleAmbient α).filter fun t ↦ IsValidFourTuple t.1 t.2.1 t.2.2).card =
      ∑ L₁ ∈ S₁,
        ((wordConcat L₁ (W₁ \ L₁)).powerset.biUnion fun L₂ ↦
          let R₁ := W₁ \ L₁
          let W₂ := wordConcat L₁ R₁
          let R₂ := W₂ \ L₂
          let W₃ := wordConcat L₁ R₂ ∪ wordConcat L₂ R₁
          (W₃.powerset.filter fun L₃ ↦
            (L₂ = ∅ → ∀ y ∈ W₂, ∃ z ∈ W₃ \ L₃, y <:+ z) ∧
            (R₂ = ∅ → ∀ x ∈ W₂, ∃ z ∈ L₃, x <+: z)).image
            fun L₃ ↦ (L₁, L₂, L₃)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨L₁, L₂, L₃⟩
      simp only [Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_powerset, Finset.mem_image, S₁]
      constructor
      · rintro ⟨_, hvalid⟩
        rcases hvalid with ⟨hL₁W₁, hL₁ne, hR₁ne, hL₂W₂, hL₃W₃, hL₂0, hR₂0⟩
        exact ⟨L₁, ⟨hL₁W₁, hL₁ne, hR₁ne⟩, L₂, hL₂W₂, L₃, ⟨hL₃W₃, hL₂0, hR₂0⟩, rfl⟩
      · rintro ⟨L₁', ⟨hL₁W₁, hL₁ne, hR₁ne⟩, L₂', hL₂W₂, L₃', ⟨hL₃W₃, hL₂0, hR₂0⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        have hvalid : IsValidFourTuple L₁' L₂' L₃' :=
          ⟨hL₁W₁, hL₁ne, hR₁ne, hL₂W₂, hL₃W₃, hL₂0, hR₂0⟩
        exact ⟨mem_fourTupleAmbient_of_isValidFourTuple hvalid, hvalid⟩
    · intro L₁ _ L₁' _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht ht'
      simp only [Finset.mem_biUnion, Finset.mem_image] at ht ht'
      rcases ht with ⟨_, _, _, _, rfl⟩
      rcases ht' with ⟨_, _, _, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  rw [hsplit1]
  have hfiber1 : ∀ L₁ ∈ S₁,
      ((wordConcat L₁ (W₁ \ L₁)).powerset.biUnion fun L₂ ↦
        let R₁ := W₁ \ L₁
        let W₂ := wordConcat L₁ R₁
        let R₂ := W₂ \ L₂
        let W₃ := wordConcat L₁ R₂ ∪ wordConcat L₂ R₁
        (W₃.powerset.filter fun L₃ ↦
          (L₂ = ∅ → ∀ y ∈ W₂, ∃ z ∈ W₃ \ L₃, y <:+ z) ∧
          (R₂ = ∅ → ∀ x ∈ W₂, ∃ z ∈ L₃, x <+: z)).image
          fun L₃ ↦ (L₁, L₂, L₃)).card =
      (2 ^ L₁.card - 1) ^ (L₁.card * (q - L₁.card)) +
      (2 ^ (q - L₁.card) - 1) ^ (L₁.card * (q - L₁.card)) +
      (2 ^ L₁.card + 2 ^ (q - L₁.card)) ^ (L₁.card * (q - L₁.card)) -
      2 ^ (L₁.card ^ 2 * (q - L₁.card)) -
      2 ^ (L₁.card * (q - L₁.card) ^ 2) := by
    intro L₁ hL₁
    simp only [S₁, Finset.mem_filter, Finset.mem_powerset] at hL₁
    rcases hL₁ with ⟨hL₁W₁, hL₁ne, hR₁ne⟩
    set R₁ := W₁ \ L₁
    set W₂ := wordConcat L₁ R₁
    have hdisj1 : Disjoint L₁ R₁ := disjoint_sdiff_self_right
    have hL₁len : ∀ x ∈ L₁, x.length = 1 := fun x hx ↦ hW₁len x (hL₁W₁ hx)
    have hR₁len : ∀ y ∈ R₁, y.length = 1 := fun y hy ↦ hW₁len y (Finset.sdiff_subset hy)
    have hR₁card : R₁.card = q - L₁.card := by
      rw [Finset.card_sdiff_of_subset hL₁W₁, hW₁card]
    have hW₂card : W₂.card = L₁.card * (q - L₁.card) := by
      rw [card_wordConcat_of_length_eq hL₁len, hR₁card]
    have hW₂len : ∀ w ∈ W₂, w.length = 2 := by
      intro w hw
      rcases mem_wordConcat_iff.mp hw with ⟨a, ha, b, hb, rfl⟩
      simp [hL₁len a ha, hR₁len b hb]
    rw [Finset.card_biUnion]
    · have hinner_card : ∀ L₂ ∈ W₂.powerset,
          (let R₂ := W₂ \ L₂
           let W₃ := wordConcat L₁ R₂ ∪ wordConcat L₂ R₁
           (W₃.powerset.filter fun L₃ ↦
             (L₂ = ∅ → ∀ y ∈ W₂, ∃ z ∈ W₃ \ L₃, y <:+ z) ∧
             (R₂ = ∅ → ∀ x ∈ W₂, ∃ z ∈ L₃, x <+: z)).image
             fun L₃ ↦ (L₁, L₂, L₃)).card =
          if L₂ = ∅ then (2 ^ L₁.card - 1) ^ W₂.card
          else if L₂ = W₂ then (2 ^ (q - L₁.card) - 1) ^ W₂.card
          else 2 ^ (L₁.card * (W₂.card - L₂.card) + L₂.card * (q - L₁.card)) := by
        intro L₂ hL₂
        rw [Finset.mem_powerset] at hL₂
        dsimp only
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2)]
        split_ifs with hL₂0 hL₂W₂
        · subst hL₂0
          have hR₂eq : W₂ \ ∅ = W₂ := Finset.sdiff_empty
          have hW₃eq : wordConcat L₁ (W₂ \ ∅) ∪ wordConcat ∅ R₁ =
              W₂.biUnion (fun y ↦ wordConcat L₁ {y}) := by
            rw [hR₂eq, wordConcat_empty_left, Finset.union_empty]
            ext w
            constructor
            · intro hw
              rcases mem_wordConcat_iff.mp hw with ⟨l, hl, y, hy, rfl⟩
              exact Finset.mem_biUnion.mpr
                ⟨y, hy, mem_wordConcat_iff.mpr ⟨l, hl, y, Finset.mem_singleton_self y, rfl⟩⟩
            · intro hw
              rcases Finset.mem_biUnion.mp hw with ⟨y, hy, hwy⟩
              rcases mem_wordConcat_iff.mp hwy with ⟨l, hl, y', hy', rfl⟩
              have hy'_eq := Finset.mem_singleton.mp hy'; subst y'
              exact mem_wordConcat_iff.mpr ⟨l, hl, y, hy, rfl⟩
          have hdisjF : (W₂ : Set (List α)).PairwiseDisjoint (fun y ↦ wordConcat L₁ {y}) := by
            intro y₁ hy₁ y₂ hy₂ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro w hw₁ hw₂
            rcases mem_wordConcat_iff.mp hw₁ with ⟨a₁, ha₁, y₁', hy₁', rfl⟩
            rcases mem_wordConcat_iff.mp hw₂ with ⟨a₂, ha₂, y₂', hy₂', heq⟩
            have hy₁'_eq := Finset.mem_singleton.mp hy₁'; subst y₁'
            have hy₂'_eq := Finset.mem_singleton.mp hy₂'; subst y₂'
            have ha₁len := hL₁len a₁ ha₁
            have ha₂len := hL₁len a₂ ha₂
            have hdrop : (a₁ ++ y₁).drop a₁.length = (a₂ ++ y₂).drop a₂.length := by
              rw [heq, ha₁len, ha₂len]
            rw [List.drop_left, List.drop_left] at hdrop
            exact hne hdrop
          have hcond_iff : ∀ L₃ ∈ (W₂.biUnion (fun y ↦ wordConcat L₁ {y})).powerset,
              ((∅ = (∅ : Finset (List α)) → ∀ y ∈ W₂,
                ∃ z ∈ W₂.biUnion (fun y ↦ wordConcat L₁ {y}) \ L₃, y <:+ z) ∧
               (W₂ \ ∅ = ∅ → ∀ x ∈ W₂, ∃ z ∈ L₃, x <+: z)) ↔
              ∀ y ∈ W₂, L₃ ∩ wordConcat L₁ {y} ⊂ wordConcat L₁ {y} := by
            intro L₃ hL₃
            rw [Finset.mem_powerset] at hL₃
            have hW₂ne : W₂ ≠ ∅ := by
              obtain ⟨a, ha⟩ := hL₁ne
              obtain ⟨b, hb⟩ := hR₁ne
              exact Finset.ne_empty_of_mem (mem_wordConcat_iff.mpr ⟨a, ha, b, hb, rfl⟩)
            simp only [true_implies, hR₂eq, hW₂ne, false_implies, and_true]
            refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
            · obtain ⟨z, hz, hyz⟩ := h y hy
              rcases Finset.mem_sdiff.mp hz with ⟨hzW, hzL⟩
              rcases Finset.mem_biUnion.mp hzW with ⟨y', hy', hzy'⟩
              rcases mem_wordConcat_iff.mp hzy' with ⟨a, ha, y'', hy'', rfl⟩
              have hy''_eq := Finset.mem_singleton.mp hy''; subst y''
              have hy_eq : y = y' := by
                have hy1 := hW₂len y hy
                have hy2 := hW₂len y' hy'
                have halen := hL₁len a ha
                rcases hyz with ⟨p, hp⟩
                have hplen : p.length = 1 := by
                  have := congrArg List.length hp; simp only [List.length_append] at this; omega
                have hdrop : (p ++ y).drop p.length = (a ++ y').drop a.length := by
                  rw [hp, hplen, halen]
                rw [List.drop_left, List.drop_left] at hdrop
                exact hdrop
              subst y'
              refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq ↦ hzL ?_⟩
              have hmem : a ++ y ∈ L₃ ∩ wordConcat L₁ {y} := by rw [heq]; exact hzy'
              exact (Finset.mem_inter.mp hmem).1
            · obtain ⟨z, hzF, hzI⟩ := Finset.exists_of_ssubset (h y hy)
              rcases mem_wordConcat_iff.mp hzF with ⟨a, ha, y', hy', rfl⟩
              have hy'_eq := Finset.mem_singleton.mp hy'; subst y'
              refine ⟨a ++ y, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨y, hy, hzF⟩, ?_⟩,
                List.suffix_append a y⟩
              intro hzL
              exact hzI (Finset.mem_inter.mpr ⟨hzL, hzF⟩)
          have hfilt_eq :
              ((wordConcat L₁ (W₂ \ ∅) ∪ wordConcat ∅ R₁).powerset.filter fun L₃ ↦
                (∅ = (∅ : Finset (List α)) → ∀ y ∈ W₂,
                  ∃ z ∈ (wordConcat L₁ (W₂ \ ∅) ∪ wordConcat ∅ R₁) \ L₃, y <:+ z) ∧
                (W₂ \ ∅ = ∅ → ∀ x ∈ W₂, ∃ z ∈ L₃, x <+: z)) =
              (W₂.biUnion (fun y ↦ wordConcat L₁ {y})).powerset.filter
                (fun L₃ ↦ ∀ y ∈ W₂, L₃ ∩ wordConcat L₁ {y} ⊂ wordConcat L₁ {y}) := by
            ext L₃
            rw [hW₃eq, Finset.mem_filter, Finset.mem_filter]
            exact and_congr_right fun hL₃ ↦ hcond_iff L₃ hL₃
          rw [hfilt_eq, card_powerset_filter_forall_ssubset_inter W₂ _ hdisjF]
          have hprod_eq : ∏ y ∈ W₂, (2 ^ (wordConcat L₁ {y}).card - 1) =
              ∏ _ ∈ W₂, (2 ^ L₁.card - 1) :=
            Finset.prod_congr rfl fun y _ ↦ by
              rw [card_wordConcat_of_length_eq hL₁len, Finset.card_singleton, mul_one]
          rw [hprod_eq, Finset.prod_const]
        · subst hL₂W₂
          have hR₂eq : W₂ \ W₂ = ∅ := Finset.sdiff_self W₂
          have hW₃eq : wordConcat L₁ (W₂ \ W₂) ∪ wordConcat W₂ R₁ =
              W₂.biUnion (fun x ↦ wordConcat {x} R₁) := by
            rw [hR₂eq, wordConcat_empty_right, Finset.empty_union]
            ext w
            constructor
            · intro hw
              rcases mem_wordConcat_iff.mp hw with ⟨x, hx, r, hr, rfl⟩
              exact Finset.mem_biUnion.mpr
                ⟨x, hx, mem_wordConcat_iff.mpr ⟨x, Finset.mem_singleton_self x, r, hr, rfl⟩⟩
            · intro hw
              rcases Finset.mem_biUnion.mp hw with ⟨x, hx, hwx⟩
              rcases mem_wordConcat_iff.mp hwx with ⟨x', hx', r, hr, rfl⟩
              have hx'_eq := Finset.mem_singleton.mp hx'; subst x'
              exact mem_wordConcat_iff.mpr ⟨x, hx, r, hr, rfl⟩
          have hdisjF : (W₂ : Set (List α)).PairwiseDisjoint (fun x ↦ wordConcat {x} R₁) := by
            intro x₁ hx₁ x₂ hx₂ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro w hw₁ hw₂
            rcases mem_wordConcat_iff.mp hw₁ with ⟨x₁', hx₁', b₁, hb₁, rfl⟩
            rcases mem_wordConcat_iff.mp hw₂ with ⟨x₂', hx₂', b₂, hb₂, heq⟩
            have hx₁'_eq := Finset.mem_singleton.mp hx₁'; subst x₁'
            have hx₂'_eq := Finset.mem_singleton.mp hx₂'; subst x₂'
            have hx₁len := hW₂len x₁ hx₁
            have hx₂len := hW₂len x₂ hx₂
            have htake : (x₁ ++ b₁).take x₁.length = (x₂ ++ b₂).take x₂.length := by
              rw [heq, hx₁len, hx₂len]
            rw [List.take_left, List.take_left] at htake
            exact hne htake
          have hcond_iff : ∀ L₃ ∈ (W₂.biUnion (fun x ↦ wordConcat {x} R₁)).powerset,
              ((W₂ = ∅ → ∀ y ∈ W₂,
                ∃ z ∈ W₂.biUnion (fun x ↦ wordConcat {x} R₁) \ L₃, y <:+ z) ∧
               (W₂ \ W₂ = ∅ → ∀ x ∈ W₂, ∃ z ∈ L₃, x <+: z)) ↔
              ∀ x ∈ W₂, (L₃ ∩ wordConcat {x} R₁).Nonempty := by
            intro L₃ hL₃
            rw [Finset.mem_powerset] at hL₃
            have hW₂ne : W₂ ≠ ∅ := by
              obtain ⟨a, ha⟩ := hL₁ne
              obtain ⟨b, hb⟩ := hR₁ne
              exact Finset.ne_empty_of_mem (mem_wordConcat_iff.mpr ⟨a, ha, b, hb, rfl⟩)
            simp only [hW₂ne, false_implies, hR₂eq, true_implies, true_and]
            refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
            · obtain ⟨z, hzL, hxz⟩ := h x hx
              have hzW := hL₃ hzL
              rcases Finset.mem_biUnion.mp hzW with ⟨x', hx', hzx'⟩
              rcases mem_wordConcat_iff.mp hzx' with ⟨x'', hx'', b, hb, rfl⟩
              have hx''_eq := Finset.mem_singleton.mp hx''; subst x''
              have hx_eq : x = x' := by
                have hx1 := hW₂len x hx
                have hx2 := hW₂len x' hx'
                rcases hxz with ⟨t, ht⟩
                have htake : (x ++ t).take x.length = (x' ++ b).take x'.length := by
                  rw [ht, hx1, hx2]
                rw [List.take_left, List.take_left] at htake
                exact htake
              subst x'
              exact ⟨x ++ b, Finset.mem_inter.mpr ⟨hzL, hzx'⟩⟩
            · obtain ⟨z, hz⟩ := h x hx
              rcases Finset.mem_inter.mp hz with ⟨hzL, hzF⟩
              rcases mem_wordConcat_iff.mp hzF with ⟨x', hx', b, hb, rfl⟩
              have hx'_eq := Finset.mem_singleton.mp hx'; subst x'
              exact ⟨x ++ b, hzL, List.prefix_append x b⟩
          have hfilt_eq :
              ((wordConcat L₁ (W₂ \ W₂) ∪ wordConcat W₂ R₁).powerset.filter fun L₃ ↦
                (W₂ = ∅ → ∀ y ∈ W₂,
                  ∃ z ∈ (wordConcat L₁ (W₂ \ W₂) ∪ wordConcat W₂ R₁) \ L₃, y <:+ z) ∧
                (W₂ \ W₂ = ∅ → ∀ x ∈ W₂, ∃ z ∈ L₃, x <+: z)) =
              (W₂.biUnion (fun x ↦ wordConcat {x} R₁)).powerset.filter
                (fun L₃ ↦ ∀ x ∈ W₂, (L₃ ∩ wordConcat {x} R₁).Nonempty) := by
            ext L₃
            rw [hW₃eq, Finset.mem_filter, Finset.mem_filter]
            exact and_congr_right fun hL₃ ↦ hcond_iff L₃ hL₃
          rw [hfilt_eq, card_powerset_filter_forall_nonempty_inter W₂ _ hdisjF]
          have hprod_eq : ∏ x ∈ W₂, (2 ^ (wordConcat {x} R₁).card - 1) =
              ∏ _ ∈ W₂, (2 ^ (q - L₁.card) - 1) :=
            Finset.prod_congr rfl fun x _ ↦ by
              rw [card_wordConcat_of_length_eq (fun w hw ↦ by rw [Finset.mem_singleton.mp hw]),
                Finset.card_singleton, one_mul, hR₁card]
          rw [hprod_eq, Finset.prod_const]
        · have hR₂ne : W₂ \ L₂ ≠ ∅ := by
            intro hemp
            exact hL₂W₂ (Finset.eq_of_subset_of_card_le hL₂
              (by have := Finset.card_sdiff_of_subset hL₂
                  rw [hemp, Finset.card_empty] at this; omega))
          have hfilt_eq :
              ((wordConcat L₁ (W₂ \ L₂) ∪ wordConcat L₂ R₁).powerset.filter fun L₃ ↦
                (L₂ = ∅ → ∀ y ∈ W₂,
                  ∃ z ∈ (wordConcat L₁ (W₂ \ L₂) ∪ wordConcat L₂ R₁) \ L₃, y <:+ z) ∧
                (W₂ \ L₂ = ∅ → ∀ x ∈ W₂, ∃ z ∈ L₃, x <+: z)) =
              (wordConcat L₁ (W₂ \ L₂) ∪ wordConcat L₂ R₁).powerset := by
            ext L₃
            simp [hL₂0, hR₂ne]
          rw [hfilt_eq, Finset.card_powerset,
            (disjoint_wordConcat_four hdisj1 hL₁len hR₁len hL₂).2, hR₁card, hW₂card]
      rw [Finset.sum_congr rfl hinner_card]
      set N := W₂.card
      have hN_eq : N = L₁.card * (q - L₁.card) := hW₂card
      have hNpos : 1 ≤ N := by
        have := Finset.card_pos.mpr hL₁ne
        have := Finset.card_pos.mpr hR₁ne
        rw [hN_eq]; nlinarith
      have hNne : N ≠ 0 := by omega
      have hgroup2 :
          ∑ L₂ ∈ W₂.powerset,
            (if L₂ = ∅ then (2 ^ L₁.card - 1) ^ N
             else if L₂ = W₂ then (2 ^ (q - L₁.card) - 1) ^ N
             else 2 ^ (L₁.card * (N - L₂.card) + L₂.card * (q - L₁.card))) =
          ∑ i ∈ Finset.range (N + 1),
            N.choose i *
              (if i = 0 then (2 ^ L₁.card - 1) ^ N
               else if i = N then (2 ^ (q - L₁.card) - 1) ^ N
               else 2 ^ (L₁.card * (N - i) + i * (q - L₁.card))) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (N + 1))
          (fun L₂ hL₂ ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hL₂))))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfib : (W₂.powerset.filter (fun L₂ ↦ L₂.card = i)) = W₂.powersetCard i := by
          ext L₂; simp [Finset.mem_powersetCard]
        rw [hfib]
        have hcongr :
            ∑ L₂ ∈ W₂.powersetCard i,
              (if L₂ = ∅ then (2 ^ L₁.card - 1) ^ N
               else if L₂ = W₂ then (2 ^ (q - L₁.card) - 1) ^ N
               else 2 ^ (L₁.card * (N - L₂.card) + L₂.card * (q - L₁.card))) =
            ∑ _ ∈ W₂.powersetCard i,
              (if i = 0 then (2 ^ L₁.card - 1) ^ N
               else if i = N then (2 ^ (q - L₁.card) - 1) ^ N
               else 2 ^ (L₁.card * (N - i) + i * (q - L₁.card))) := by
          refine Finset.sum_congr rfl fun L₂ hL₂ ↦ ?_
          rcases Finset.mem_powersetCard.mp hL₂ with ⟨hsub, hcard⟩
          subst hcard
          have h0 : (L₂ = ∅) ↔ (L₂.card = 0) := Finset.card_eq_zero.symm
          have hW : (L₂ = W₂) ↔ (L₂.card = N) :=
            ⟨fun h ↦ h ▸ rfl, fun h ↦ Finset.eq_of_subset_of_card_le hsub (by omega)⟩
          simp only [h0, hW]
        rw [hcongr, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, Nat.cast_id]
      have hN_pred : N = (N - 1) + 1 := by omega
      rw [hgroup2, Finset.sum_range_succ]
      conv_lhs => arg 1; rw [hN_pred, Finset.sum_range_succ']
      rw [← hN_pred]
      simp only [Nat.choose_zero_right, one_mul, ↓reduceIte, Nat.choose_self,
        hNne, Nat.succ_ne_zero]
      have hmid :
          ∑ k ∈ Finset.range (N - 1),
            (N.choose (k + 1) *
              if k + 1 = N then (2 ^ (q - L₁.card) - 1) ^ N
              else 2 ^ (L₁.card * (N - (k + 1)) + (k + 1) * (q - L₁.card))) =
          ∑ k ∈ Finset.range (N - 1),
            N.choose (k + 1) * 2 ^ (L₁.card * (N - (k + 1)) + (k + 1) * (q - L₁.card)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkN : k + 1 ≠ N := by
          have := Finset.mem_range.mp hk; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkN]
      rw [hmid]
      have hbinom :
          (2 ^ L₁.card + 2 ^ (q - L₁.card)) ^ N =
          2 ^ (L₁.card * N) +
            (∑ k ∈ Finset.range (N - 1),
              N.choose (k + 1) * 2 ^ (L₁.card * (N - (k + 1)) + (k + 1) * (q - L₁.card))) +
            2 ^ (N * (q - L₁.card)) := by
        rw [add_comm (2 ^ L₁.card), add_pow, Finset.sum_range_succ]
        conv_lhs => arg 1; rw [hN_pred, Finset.sum_range_succ']
        rw [← hN_pred]
        simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, pow_zero, mul_one,
          ← pow_mul, Nat.choose_self, Nat.sub_self, Nat.cast_id]
        have hsum_eq :
            ∑ k ∈ Finset.range (N - 1),
              2 ^ ((q - L₁.card) * (k + 1)) * 2 ^ (L₁.card * (N - (k + 1))) * N.choose (k + 1) =
            ∑ k ∈ Finset.range (N - 1),
              N.choose (k + 1) * 2 ^ (L₁.card * (N - (k + 1)) + (k + 1) * (q - L₁.card)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_comm _ (N.choose (k + 1)), ← pow_add, mul_comm (q - L₁.card) (k + 1),
            add_comm ((k + 1) * (q - L₁.card))]
        rw [hsum_eq, mul_comm (q - L₁.card) N]
        omega
      have hN_sq1 : L₁.card * N = L₁.card ^ 2 * (q - L₁.card) := by
        rw [hN_eq]; ring
      have hN_sq2 : N * (q - L₁.card) = L₁.card * (q - L₁.card) ^ 2 := by
        rw [hN_eq]; ring
      rw [hN_sq1, hN_sq2] at hbinom
      rw [hN_eq] at hbinom ⊢
      omega
    · intro L₂ _ L₂' _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht ht'
      simp only [Finset.mem_image] at ht ht'
      rcases ht with ⟨_, _, rfl⟩
      rcases ht' with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
  rw [Finset.sum_congr rfl hfiber1]
  have hgroup1 :
      ∑ L₁ ∈ S₁,
        ((2 ^ L₁.card - 1) ^ (L₁.card * (q - L₁.card)) +
         (2 ^ (q - L₁.card) - 1) ^ (L₁.card * (q - L₁.card)) +
         (2 ^ L₁.card + 2 ^ (q - L₁.card)) ^ (L₁.card * (q - L₁.card)) -
         2 ^ (L₁.card ^ 2 * (q - L₁.card)) -
         2 ^ (L₁.card * (q - L₁.card) ^ 2)) =
      ∑ m ∈ Finset.Icc 1 (q - 1),
        q.choose m *
          ((2 ^ m - 1) ^ (m * (q - m)) +
           (2 ^ (q - m) - 1) ^ (m * (q - m)) +
           (2 ^ m + 2 ^ (q - m)) ^ (m * (q - m)) -
           2 ^ (m ^ 2 * (q - m)) -
           2 ^ (m * (q - m) ^ 2)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 (q - 1))
      (fun L₁ hL₁ ↦ by
        simp only [S₁, Finset.mem_filter, Finset.mem_powerset] at hL₁
        have hpos1 := Finset.card_pos.mpr hL₁.2.1
        have hpos2 := Finset.card_pos.mpr hL₁.2.2
        have hsd := Finset.card_sdiff_of_subset hL₁.1
        rw [hW₁card] at hsd
        exact Finset.mem_Icc.mpr ⟨hpos1, by omega⟩)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmq⟩
    have hfib : (S₁.filter (fun L₁ ↦ L₁.card = m)) = W₁.powersetCard m := by
      ext L₁
      simp only [S₁, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, _, _⟩, hcard⟩; exact ⟨hsub, hcard⟩
      · rintro ⟨hsub, hcard⟩
        have hsd := Finset.card_sdiff_of_subset hsub
        rw [hW₁card, hcard] at hsd
        exact ⟨⟨hsub, Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega)⟩, hcard⟩
    rw [hfib]
    have hcongr :
        ∑ L₁ ∈ W₁.powersetCard m,
          ((2 ^ L₁.card - 1) ^ (L₁.card * (q - L₁.card)) +
           (2 ^ (q - L₁.card) - 1) ^ (L₁.card * (q - L₁.card)) +
           (2 ^ L₁.card + 2 ^ (q - L₁.card)) ^ (L₁.card * (q - L₁.card)) -
           2 ^ (L₁.card ^ 2 * (q - L₁.card)) -
           2 ^ (L₁.card * (q - L₁.card) ^ 2)) =
        ∑ _ ∈ W₁.powersetCard m,
          ((2 ^ m - 1) ^ (m * (q - m)) +
           (2 ^ (q - m) - 1) ^ (m * (q - m)) +
           (2 ^ m + 2 ^ (q - m)) ^ (m * (q - m)) -
           2 ^ (m ^ 2 * (q - m)) -
           2 ^ (m * (q - m) ^ 2)) := by
      refine Finset.sum_congr rfl fun L₁ hL₁ ↦ ?_
      rw [(Finset.mem_powersetCard.mp hL₁).2]
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, hW₁card, nsmul_eq_mul, Nat.cast_id]
  rw [hgroup1]
  have hreflect :
      ∑ m ∈ Finset.Icc 1 (q - 1), q.choose m * (2 ^ m - 1) ^ (m * (q - m)) =
      ∑ m ∈ Finset.Icc 1 (q - 1), q.choose m * (2 ^ (q - m) - 1) ^ (m * (q - m)) := by
    refine Finset.sum_bij (fun m _ ↦ q - m)
      (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
    · rcases Finset.mem_Icc.mp hm with ⟨hm1, hmq⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_Icc.mp hm₁ with ⟨_, hmq₁⟩
      rcases Finset.mem_Icc.mp hm₂ with ⟨_, hmq₂⟩
      omega
    · rcases Finset.mem_Icc.mp hm with ⟨hm1, hmq⟩
      exact ⟨q - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rcases Finset.mem_Icc.mp hm with ⟨hm1, hmq⟩
      rw [Nat.choose_symm (by omega), show q - (q - m) = m by omega, mul_comm (q - m) m]
  have hle_sum : ∀ m ∈ Finset.Icc 1 (q - 1),
      2 ^ (m ^ 2 * (q - m)) + 2 ^ (m * (q - m) ^ 2) ≤
      (2 ^ m + 2 ^ (q - m)) ^ (m * (q - m)) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmq⟩
    set N := m * (q - m)
    have hNpos : 1 ≤ N := Nat.mul_pos (by omega) (by omega)
    have hN_pred : N = (N - 1) + 1 := by omega
    rw [add_pow, Finset.sum_range_succ]
    conv_rhs => arg 1; rw [hN_pred, Finset.sum_range_succ']
    rw [← hN_pred]
    simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, pow_zero, mul_one,
      ← pow_mul, Nat.choose_self, Nat.sub_self]
    have h1 : m * N = m ^ 2 * (q - m) := by dsimp [N]; ring
    have h2 : (q - m) * N = m * (q - m) ^ 2 := by dsimp [N]; ring
    rw [h1, h2]
    omega
  have hsplit_outer :
      ∑ m ∈ Finset.Icc 1 (q - 1),
        q.choose m *
          ((2 ^ m - 1) ^ (m * (q - m)) +
           (2 ^ (q - m) - 1) ^ (m * (q - m)) +
           (2 ^ m + 2 ^ (q - m)) ^ (m * (q - m)) -
           2 ^ (m ^ 2 * (q - m)) -
           2 ^ (m * (q - m) ^ 2)) =
      (∑ m ∈ Finset.Icc 1 (q - 1), q.choose m * (2 ^ m - 1) ^ (m * (q - m))) +
      ∑ m ∈ Finset.Icc 1 (q - 1),
        q.choose m *
          ((2 ^ (q - m) - 1) ^ (m * (q - m)) +
           (2 ^ m + 2 ^ (q - m)) ^ (m * (q - m)) -
           2 ^ (m ^ 2 * (q - m)) -
           2 ^ (m * (q - m) ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hle := hle_sum m hm
    have heq_inner :
        (2 ^ m - 1) ^ (m * (q - m)) +
          (2 ^ (q - m) - 1) ^ (m * (q - m)) +
          (2 ^ m + 2 ^ (q - m)) ^ (m * (q - m)) -
          2 ^ (m ^ 2 * (q - m)) -
          2 ^ (m * (q - m) ^ 2) =
        (2 ^ m - 1) ^ (m * (q - m)) +
          ((2 ^ (q - m) - 1) ^ (m * (q - m)) +
           (2 ^ m + 2 ^ (q - m)) ^ (m * (q - m)) -
           2 ^ (m ^ 2 * (q - m)) -
           2 ^ (m * (q - m) ^ 2)) := by omega
    rw [heq_inner, mul_add]
  rw [hsplit_outer, hreflect, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle := hle_sum m hm
  have heq_inner :
      (2 ^ (q - m) - 1) ^ (m * (q - m)) +
        ((2 ^ (q - m) - 1) ^ (m * (q - m)) +
         (2 ^ m + 2 ^ (q - m)) ^ (m * (q - m)) -
         2 ^ (m ^ 2 * (q - m)) -
         2 ^ (m * (q - m) ^ 2)) =
      2 * (2 ^ (q - m) - 1) ^ (m * (q - m)) +
        (2 ^ m + 2 ^ (q - m)) ^ (m * (q - m)) -
        2 ^ (m ^ 2 * (q - m)) -
        2 ^ (m * (q - m) ^ 2) := by omega
  rw [← mul_add, heq_inner]

end FourMaximal

end Papers.arxiv_2307_12593
