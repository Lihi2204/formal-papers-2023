module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "In search of maximum non-overlapping codes", arXiv:2307.12593 (v2),
   https://arxiv.org/abs/2307.12593, DOI: https://doi.org/10.1007/s10623-023-01344-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12593.MaximalityTheorem

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.Basic

/-!
# Partition Uniqueness for Maximal Non-Overlapping Codes

This module formalizes Proposition 6 (`\label{proposition:maximal}`, lines 498–518),
Corollary 3 (`\label{corollary:q>2}`, lines 520–526), and Example 3 (`\label{example:n6q3}`,
lines 528–544) of Stanovnik, Moškon, and Mraz (`arXiv:2307.12593v2`).

## Main declarations

- `Papers.arxiv_2307_12593.fimmelPartitionSeq_eq_of_fimmelCode_eq`: Proposition 6 showing that
  any two partition sequences generating the same maximal non-overlapping code agree at all
  levels `i < n / 2` and either agree everywhere or swap singleton `L_{n/2}` and `R_{n/2}` when
  `q = 2` and `n` is even.
- `Papers.arxiv_2307_12593.fimmelPartitionSeq_unique_of_odd_or_three_le_q`: Corollary 3 proving
  exact uniqueness of the generating partition sequence whenever `n` is odd or `q ≥ 3`.
- `Papers.arxiv_2307_12593.example_n6q3_same_sizes_differ_maximality`: Example 3 (`n = 6, q = 3`)
  exhibiting two codes in $\mathcal{M}_{3,6}$ with identical partition sizes where one is maximal
  and the other is not.

## Source correspondence

- `main.tex`:
  - Proposition 6 (`lines 498–518`) —
    `fimmelPartitionSeq_eq_of_fimmelCode_eq`.
  - Corollary 3 (`lines 520–526`) —
    `fimmelPartitionSeq_unique_of_odd_or_three_le_q`.
  - Example 3 (`lines 528–544`) —
    `example_n6q3_same_sizes_differ_maximality`.

## Formalization Notes

None (in `Example~\ref{example:n6q3}`, line 540 prints `00012` as a display typo for the
6-letter codeword `000012` in `L_1 R_5`, while the partition definition on lines 531 and 538
defines the exact 11-word maximal code).
-/

@[expose] public section

namespace Papers.arxiv_2307_12593

open List (NonOverlappingWords nonOverlappingWords_def
  nonOverlappingWords_iff_no_proper_prefix_suffix nonOverlappingWords_self_iff_isBifixFree
  IsNonOverlappingCode isNonOverlappingCode_def IsMaximalNonOverlappingCode
  isMaximalNonOverlappingCode_def isMaximalNonOverlappingCode_iff_forall_insert
  IsMaximumNonOverlappingCode wordConcat wordConcat_def mem_wordConcat_iff
  card_wordConcat_of_length_eq wordSetPow wordSetPow_zero wordSetPow_succ
  card_wordSetPow_of_length_eq)

section PartitionUniqueness

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma union_eq_of_eq_lt {n : ℕ} {L R L' R' : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) (hLR' : IsFimmelPartitionSeq n L' R')
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    (hprev : ∀ j ∈ Finset.Icc 1 (i - 1), L j = L' j ∧ R j = R' j) :
    L i ∪ R i = L' i ∪ R' i := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · rw [hLR.2.1.1, hLR'.2.1.1]
  · rw [(hLR.2.2 i (Finset.mem_Icc.mpr ⟨hi2, hin⟩)).1,
      (hLR'.2.2 i (Finset.mem_Icc.mpr ⟨hi2, hin⟩)).1]
    refine Finset.biUnion_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hji⟩
    have hj_eq := hprev j (Finset.mem_Icc.mpr ⟨hj1, hji⟩)
    have hij_eq := hprev (i - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [hj_eq.1, hij_eq.2]

private lemma level_step_of_fimmelCode_eq {n : ℕ} {L R L' R' : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) (hLR' : IsFimmelPartitionSeq n L' R')
    (hmax : IsMaximalNonOverlappingCode n (fimmelCode n L R))
    (hcode : fimmelCode n L R = fimmelCode n L' R')
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (n - 1))
    (hprev_all : ∀ j ∈ Finset.Icc 1 (i - 1), L j = L' j ∧ R j = R' j) :
    (L i = L' i ∧ R i = R' i) ∨
    (Fintype.card α = 2 ∧ 2 * i = n ∧ L i = R' i ∧ L' i = ∅ ∧ R i = ∅ ∧ (L i).card = 1) ∨
    (Fintype.card α = 2 ∧ 2 * i = n ∧ L i = ∅ ∧ R' i = ∅ ∧ L' i = R i ∧ (R i).card = 1) := by
  have hn3 := hLR.1
  have hmax' : IsMaximalNonOverlappingCode n (fimmelCode n L' R') := hcode ▸ hmax
  have hcond := (isMaximalNonOverlappingCode_fimmelCode_iff hLR).mp hmax
  have hcond' := (isMaximalNonOverlappingCode_fimmelCode_iff hLR').mp hmax'
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
  have hunion : L i ∪ R i = L' i ∪ R' i := union_eq_of_eq_lt hLR hLR' hi1 hin hprev_all
  have hdisj := disjoint_left_right hLR hi1 hin
  have hdisj' := disjoint_left_right hLR' hi1 hin
  by_cases hLi_eq : L i = L' i
  · left
    refine ⟨hLi_eq, ?_⟩
    have h1 : (L i ∪ R i) \ L i = (L' i ∪ R' i) \ L' i := by rw [hunion, hLi_eq]
    rwa [Finset.union_sdiff_cancel_left hdisj, Finset.union_sdiff_cancel_left hdisj'] at h1
  · right
    have hdiff : (L i ∩ R' i).Nonempty ∨ (R i ∩ L' i).Nonempty := by
      by_contra hnone
      rw [not_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hnone
      apply hLi_eq
      ext x
      constructor
      · intro hx
        have hxU : x ∈ L' i ∪ R' i := hunion ▸ Finset.mem_union_left _ hx
        rcases Finset.mem_union.mp hxU with hxL' | hxR'
        · exact hxL'
        · exfalso
          have : x ∈ L i ∩ R' i := Finset.mem_inter.mpr ⟨hx, hxR'⟩
          rw [hnone.1] at this
          simp at this
      · intro hxL'
        have hxU : x ∈ L i ∪ R i := hunion.symm ▸ Finset.mem_union_left _ hxL'
        rcases Finset.mem_union.mp hxU with hxL | hxR
        · exact hxL
        · exfalso
          have : x ∈ R i ∩ L' i := Finset.mem_inter.mpr ⟨hxR, hxL'⟩
          rw [hnone.2] at this
          simp at this
    rcases hdiff with ⟨x, hx⟩ | ⟨x, hx⟩
    · left
      rcases Finset.mem_inter.mp hx with ⟨hxL, hxR'⟩
      have hnot_suff : ¬ IsSuffixInCode (fimmelCode n L R) x :=
        not_isSuffixInCode_of_mem_left hLR hi1 hin hxL
      have hnot_pref : ¬ IsPrefixInCode (fimmelCode n L R) x := by
        rw [hcode]
        exact not_isPrefixInCode_of_mem_right hLR' hi1 hin hxR'
      have hRni : R (n - i) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro b hb
        apply hnot_pref
        refine ⟨x ++ b, ?_, List.prefix_append x b⟩
        rw [mem_fimmelCode_iff]
        exact ⟨i, hi, mem_wordConcat_iff.mpr ⟨x, hxL, b, hb, rfl⟩⟩
      have hL'ni : L' (n - i) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        apply hnot_suff
        rw [hcode]
        refine ⟨a ++ x, ?_, List.suffix_append a x⟩
        rw [mem_fimmelCode_iff]
        have hni : n - i ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hxR'' : x ∈ R' (n - (n - i)) := by convert hxR' using 2; omega
        exact ⟨n - i, hni, mem_wordConcat_iff.mpr ⟨a, ha, x, hxR'', rfl⟩⟩
      rcases hcond.1 i hi ⟨x, hxL⟩ hRni x hxL with
        ⟨j, hj, hRnj, y, hyL, hxy⟩ | ⟨hq2, hmid, hLicard⟩
      · exfalso
        apply hnot_pref
        rw [isPrefixInCode_fimmelCode_iff_of_mem_left hLR hi1 hin hxL]
        exact Or.inr ⟨j, hj, hRnj, y, hyL, hxy⟩
      · rcases hcond'.2.1 i hi ⟨x, hxR'⟩ hL'ni x hxR' with
          ⟨j, hj, hL'nj, y, hyR', hxy⟩ | ⟨_, _, hR'icard⟩
        · exfalso
          apply hnot_suff
          rw [hcode, isSuffixInCode_fimmelCode_iff_of_mem_right hLR' hi1 hin hxR']
          exact Or.inr ⟨j, hj, hL'nj, y, hyR', hxy⟩
        · have hLi_single : L i = {x} := Finset.card_eq_one.mp hLicard |>.elim fun a ha ↦ by
            rw [ha] at hxL; rw [ha, Finset.mem_singleton.mp hxL]
          have hR'i_single : R' i = {x} := Finset.card_eq_one.mp hR'icard |>.elim fun a ha ↦ by
            rw [ha] at hxR'; rw [ha, Finset.mem_singleton.mp hxR']
          have hL'i_empty : L' i = ∅ := by convert hL'ni using 2; omega
          have hRi_empty : R i = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz
            have h1 : (L i ∪ R i).card = (L i).card + (R i).card :=
              Finset.card_union_of_disjoint hdisj
            have h2 : (L' i ∪ R' i).card = (L' i).card + (R' i).card :=
              Finset.card_union_of_disjoint hdisj'
            have heq_card : (L i).card + (R i).card = (L' i).card + (R' i).card := by
              rw [← h1, ← h2, hunion]
            have hz_pos := Finset.card_pos.mpr ⟨z, hz⟩
            rw [hL'i_empty, Finset.card_empty] at heq_card
            omega
          exact ⟨hq2, hmid, hLi_single.trans hR'i_single.symm, hL'i_empty, hRi_empty, hLicard⟩
    · right
      rcases Finset.mem_inter.mp hx with ⟨hxR, hxL'⟩
      have hnot_pref : ¬ IsPrefixInCode (fimmelCode n L R) x :=
        not_isPrefixInCode_of_mem_right hLR hi1 hin hxR
      have hnot_suff : ¬ IsSuffixInCode (fimmelCode n L R) x := by
        rw [hcode]
        exact not_isSuffixInCode_of_mem_left hLR' hi1 hin hxL'
      have hLni : L (n - i) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        apply hnot_suff
        refine ⟨a ++ x, ?_, List.suffix_append a x⟩
        rw [mem_fimmelCode_iff]
        have hni : n - i ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hxR'' : x ∈ R (n - (n - i)) := by convert hxR using 2; omega
        exact ⟨n - i, hni, mem_wordConcat_iff.mpr ⟨a, ha, x, hxR'', rfl⟩⟩
      have hR'ni : R' (n - i) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro b hb
        apply hnot_pref
        rw [hcode]
        refine ⟨x ++ b, ?_, List.prefix_append x b⟩
        rw [mem_fimmelCode_iff]
        exact ⟨i, hi, mem_wordConcat_iff.mpr ⟨x, hxL', b, hb, rfl⟩⟩
      rcases hcond.2.1 i hi ⟨x, hxR⟩ hLni x hxR with
        ⟨j, hj, hLnj, y, hyR, hxy⟩ | ⟨hq2, hmid, hRicard⟩
      · exfalso
        apply hnot_suff
        rw [isSuffixInCode_fimmelCode_iff_of_mem_right hLR hi1 hin hxR]
        exact Or.inr ⟨j, hj, hLnj, y, hyR, hxy⟩
      · rcases hcond'.1 i hi ⟨x, hxL'⟩ hR'ni x hxL' with
          ⟨j, hj, hR'nj, y, hyL', hxy⟩ | ⟨_, _, hL'icard⟩
        · exfalso
          apply hnot_pref
          rw [hcode, isPrefixInCode_fimmelCode_iff_of_mem_left hLR' hi1 hin hxL']
          exact Or.inr ⟨j, hj, hR'nj, y, hyL', hxy⟩
        · have hRi_single : R i = {x} := Finset.card_eq_one.mp hRicard |>.elim fun a ha ↦ by
            rw [ha] at hxR; rw [ha, Finset.mem_singleton.mp hxR]
          have hL'i_single : L' i = {x} := Finset.card_eq_one.mp hL'icard |>.elim fun a ha ↦ by
            rw [ha] at hxL'; rw [ha, Finset.mem_singleton.mp hxL']
          have hR'i_empty : R' i = ∅ := by convert hR'ni using 2; omega
          have hLi_empty : L i = ∅ := by
            have h1 : (L i ∪ R i).card = (L' i ∪ R' i).card := congrArg Finset.card hunion
            rw [Finset.card_union_of_disjoint hdisj,
              Finset.card_union_of_disjoint hdisj', hR'i_empty, Finset.card_empty,
              hL'icard, hRicard] at h1
            exact Finset.card_eq_zero.mp (by omega)
          exact ⟨hq2, hmid, hLi_empty, hR'i_empty, hL'i_single.trans hRi_single.symm, hRicard⟩

/-- Proposition 6 (`\label{proposition:maximal}`, lines 498–518): if
`C = fimmelCode n L R = fimmelCode n L' R' ∈ \mathcal{M}_{q,n}` is maximal, then `L i = L' i` and
`R i = R' i` for all `i < n / 2`, and exactly one of (i)–(iii) holds. -/
theorem fimmelPartitionSeq_eq_of_fimmelCode_eq {n : ℕ} {L R L' R' : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) (hLR' : IsFimmelPartitionSeq n L' R')
    (hmax : IsMaximalNonOverlappingCode n (fimmelCode n L R))
    (hcode : fimmelCode n L R = fimmelCode n L' R') :
    let P₁ := ∀ i ∈ Finset.Icc 1 (n - 1), n ≤ 2 * i → L i = L' i ∧ R i = R' i
    let P₂ := Fintype.card α = 2 ∧ Even n ∧ L (n / 2) = R' (n / 2) ∧ L' (n / 2) = ∅ ∧
      R (n / 2) = ∅ ∧ (L (n / 2)).card = 1
    let P₃ := Fintype.card α = 2 ∧ Even n ∧ L (n / 2) = ∅ ∧ R' (n / 2) = ∅ ∧
      L' (n / 2) = R (n / 2) ∧ (R (n / 2)).card = 1
    (∀ i ∈ Finset.Icc 1 (n - 1), 2 * i < n → L i = L' i ∧ R i = R' i) ∧
    (P₁ ∨ P₂ ∨ P₃) ∧ ¬ (P₁ ∧ P₂) ∧ ¬ (P₁ ∧ P₃) ∧ ¬ (P₂ ∧ P₃) := by
  have hn3 := hLR.1
  dsimp only
  have hlt : ∀ i ∈ Finset.Icc 1 (n - 1), 2 * i < n → L i = L' i ∧ R i = R' i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi h2i
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
      have hprev : ∀ j ∈ Finset.Icc 1 (i - 1), L j = L' j ∧ R j = R' j := by
        intro j hj
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hji⟩
        exact ih j (by omega) (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) (by omega)
      rcases level_step_of_fimmelCode_eq hLR hLR' hmax hcode hi hprev with
        heq | ⟨_, hmid, _⟩ | ⟨_, hmid, _⟩
      · exact heq
      · omega
      · omega
  have hnot12 : ¬ ((∀ i ∈ Finset.Icc 1 (n - 1), n ≤ 2 * i → L i = L' i ∧ R i = R' i) ∧
      (Fintype.card α = 2 ∧ Even n ∧ L (n / 2) = R' (n / 2) ∧ L' (n / 2) = ∅ ∧
        R (n / 2) = ∅ ∧ (L (n / 2)).card = 1)) := by
    rintro ⟨h1, _, ⟨m, rfl⟩, _, hL'0, _, hcard⟩
    have hm_div : (m + m) / 2 = m := by omega
    rw [hm_div] at hL'0 hcard
    have hm_eq := (h1 m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)).1
    rw [hm_eq, hL'0, Finset.card_empty] at hcard
    exact Nat.zero_ne_one hcard
  have hnot13 : ¬ ((∀ i ∈ Finset.Icc 1 (n - 1), n ≤ 2 * i → L i = L' i ∧ R i = R' i) ∧
      (Fintype.card α = 2 ∧ Even n ∧ L (n / 2) = ∅ ∧ R' (n / 2) = ∅ ∧
        L' (n / 2) = R (n / 2) ∧ (R (n / 2)).card = 1)) := by
    rintro ⟨h1, _, ⟨m, rfl⟩, _, hR'0, _, hcard⟩
    have hm_div : (m + m) / 2 = m := by omega
    rw [hm_div] at hR'0 hcard
    have hm_eq := (h1 m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)).2
    rw [hm_eq, hR'0, Finset.card_empty] at hcard
    exact Nat.zero_ne_one hcard
  have hnot23 : ¬ ((Fintype.card α = 2 ∧ Even n ∧ L (n / 2) = R' (n / 2) ∧ L' (n / 2) = ∅ ∧
        R (n / 2) = ∅ ∧ (L (n / 2)).card = 1) ∧
      (Fintype.card α = 2 ∧ Even n ∧ L (n / 2) = ∅ ∧ R' (n / 2) = ∅ ∧
        L' (n / 2) = R (n / 2) ∧ (R (n / 2)).card = 1)) := by
    rintro ⟨⟨_, _, _, _, _, hcard⟩, ⟨_, _, hL0, _, _, _⟩⟩
    rw [hL0, Finset.card_empty] at hcard
    exact Nat.zero_ne_one hcard
  refine ⟨hlt, ?_, hnot12, hnot13, hnot23⟩
  have h_all_of_mid : (∀ i ∈ Finset.Icc 1 (n - 1), 2 * i ≤ n → L i = L' i ∧ R i = R' i) →
      ∀ i ∈ Finset.Icc 1 (n - 1), n ≤ 2 * i → L i = L' i ∧ R i = R' i := by
    intro hle i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi hge
      rcases eq_or_lt_of_le hge with hmid | hgt
      · exact hle i hi (le_of_eq hmid.symm)
      · rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
        have hprev : ∀ j ∈ Finset.Icc 1 (i - 1), L j = L' j ∧ R j = R' j := by
          intro j hj
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hji⟩
          by_cases h2j : 2 * j ≤ n
          · exact hle j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) h2j
          · exact ih j (by omega) (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) (by omega)
        rcases level_step_of_fimmelCode_eq hLR hLR' hmax hcode hi hprev with
          heq | ⟨_, hmid, _⟩ | ⟨_, hmid, _⟩
        · exact heq
        · omega
        · omega
  by_cases heven : Even n
  · obtain ⟨m, rfl⟩ := heven
    have hm_mem : m ∈ Finset.Icc 1 (m + m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm_div : (m + m) / 2 = m := by omega
    have hprev_m : ∀ j ∈ Finset.Icc 1 (m - 1), L j = L' j ∧ R j = R' j := by
      intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
      exact hlt j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) (by omega)
    rcases level_step_of_fimmelCode_eq hLR hLR' hmax hcode hm_mem hprev_m with
      heq_m | ⟨hq2, _, hLRm, hL'0, hR0, hcard⟩ | ⟨hq2, _, hL0, hR'0, hL'R, hcard⟩
    · left
      refine h_all_of_mid fun i hi h2i ↦ ?_
      rcases lt_or_eq_of_le h2i with hlt' | hmid
      · exact hlt i hi hlt'
      · have him : i = m := by omega
        subst him; exact heq_m
    · right; left
      rw [hm_div]
      exact ⟨hq2, ⟨m, rfl⟩, hLRm, hL'0, hR0, hcard⟩
    · right; right
      rw [hm_div]
      exact ⟨hq2, ⟨m, rfl⟩, hL0, hR'0, hL'R, hcard⟩
  · left
    refine h_all_of_mid fun i hi h2i ↦ ?_
    rcases lt_or_eq_of_le h2i with hlt' | hmid
    · exact hlt i hi hlt'
    · exfalso; exact heven ⟨i, by omega⟩

/-- Corollary 3 (`\label{corollary:q>2}`, lines 520–526): if `n` is odd or `q ≥ 3`, then every
maximal non-overlapping code corresponds to a unique partition sequence `(L_i, R_i)_{i=1..n-1}`. -/
theorem fimmelPartitionSeq_unique_of_odd_or_three_le_q {n : ℕ} {L R L' R' : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) (hLR' : IsFimmelPartitionSeq n L' R')
    (hodd_or_q : Odd n ∨ 3 ≤ Fintype.card α)
    (hmax : IsMaximalNonOverlappingCode n (fimmelCode n L R))
    (hcode : fimmelCode n L R = fimmelCode n L' R') :
    ∀ i ∈ Finset.Icc 1 (n - 1), L i = L' i ∧ R i = R' i := by
  rcases fimmelPartitionSeq_eq_of_fimmelCode_eq hLR hLR' hmax hcode with ⟨hlt, hrest, -⟩
  rcases hrest with hge | ⟨hq2, heven, _⟩ | ⟨hq2, heven, _⟩
  · intro i hi
    rcases lt_or_ge (2 * i) n with hlt' | hge'
    · exact hlt i hi hlt'
    · exact hge i hi hge'
  · exfalso
    rcases hodd_or_q with hodd | hq3
    · exact Nat.not_even_iff_odd.mpr hodd heven
    · omega
  · exfalso
    rcases hodd_or_q with hodd | hq3
    · exact Nat.not_even_iff_odd.mpr hodd heven
    · omega

end PartitionUniqueness

section Example3

/-- First partition sequence `L` of Example 3 (`n = 6, q = 3`). -/
def ex3L1 : ℕ → Finset (List (Fin 3))
  | 1 => {[0]}
  | 2 => ∅
  | 3 => {[0, 0, 1]}
  | 4 => {[0, 0, 0, 2]}
  | 5 => {[0, 0, 0, 1, 1], [0, 0, 0, 1, 2]}
  | _ => ∅

/-- First partition sequence `R` of Example 3 (`n = 6, q = 3`). -/
def ex3R1 : ℕ → Finset (List (Fin 3))
  | 1 => {[1], [2]}
  | 2 => {[0, 1], [0, 2]}
  | 3 => {[0, 0, 2]}
  | 4 => {[0, 0, 1, 1], [0, 0, 1, 2]}
  | 5 => {[0, 0, 1, 0, 1], [0, 0, 1, 0, 2], [0, 0, 0, 2, 1], [0, 0, 0, 2, 2]}
  | _ => ∅

/-- Second partition sequence `L'` of Example 3 (`n = 6, q = 3`). -/
def ex3L2 : ℕ → Finset (List (Fin 3))
  | 1 => {[0]}
  | 2 => ∅
  | 3 => {[0, 0, 1]}
  | 4 => {[0, 0, 0, 2]}
  | 5 => {[0, 0, 1, 0, 1], [0, 0, 1, 0, 2]}
  | _ => ∅

/-- Second partition sequence `R'` of Example 3 (`n = 6, q = 3`). -/
def ex3R2 : ℕ → Finset (List (Fin 3))
  | 1 => {[1], [2]}
  | 2 => {[0, 1], [0, 2]}
  | 3 => {[0, 0, 2]}
  | 4 => {[0, 0, 1, 1], [0, 0, 1, 2]}
  | 5 => {[0, 0, 0, 1, 1], [0, 0, 0, 1, 2], [0, 0, 0, 2, 1], [0, 0, 0, 2, 2]}
  | _ => ∅

/-- Example 3 (`\label{example:n6q3}`, lines 528–544): for `n = 6` and `q = 3`, the two partition
sequences `(ex3L1, ex3R1)` and `(ex3L2, ex3R2)` belong to $\mathcal{M}_{3,6}$ with identical
partition sizes at every level, yet `fimmelCode 6 ex3L1 ex3R1` is not maximal (it can be extended
by `001101`) while `fimmelCode 6 ex3L2 ex3R2` is maximal. -/
theorem example_n6q3_same_sizes_differ_maximality :
    IsFimmelPartitionSeq 6 ex3L1 ex3R1 ∧
    IsFimmelPartitionSeq 6 ex3L2 ex3R2 ∧
    (∀ i ∈ Finset.Icc 1 5,
      (ex3L1 i).card = (ex3L2 i).card ∧ (ex3R1 i).card = (ex3R2 i).card) ∧
    ¬ IsMaximalNonOverlappingCode 6 (fimmelCode 6 ex3L1 ex3R1) ∧
    IsMaximalNonOverlappingCode 6 (fimmelCode 6 ex3L2 ex3R2) := by
  have h1 : IsFimmelPartitionSeq 6 ex3L1 ex3R1 := by
    rw [isFimmelPartitionSeq_def]; decide
  have h2 : IsFimmelPartitionSeq 6 ex3L2 ex3R2 := by
    rw [isFimmelPartitionSeq_def]; decide
  have hsizes : ∀ i ∈ Finset.Icc 1 5,
      (ex3L1 i).card = (ex3L2 i).card ∧ (ex3R1 i).card = (ex3R2 i).card := by decide
  have hnotmax1 : ¬ IsMaximalNonOverlappingCode 6 (fimmelCode 6 ex3L1 ex3R1) := by
    intro hmax
    have hno : IsNonOverlappingCode 6 (insert [0, 0, 1, 1, 0, 1] (fimmelCode 6 ex3L1 ex3R1)) := by
      decide
    have heq := hmax.2 _ hno (Finset.subset_insert _ _)
    have hmem : [0, 0, 1, 1, 0, 1] ∈ fimmelCode 6 ex3L1 ex3R1 :=
      heq ▸ Finset.mem_insert_self _ _
    revert hmem
    decide
  have hmax2 : IsMaximalNonOverlappingCode 6 (fimmelCode 6 ex3L2 ex3R2) := by
    rw [isMaximalNonOverlappingCode_fimmelCode_iff h2]
    simp only [isFimmelMaximalityCondition_def, isPrefixInCode_def, isSuffixInCode_def,
      Fintype.card_fin, Nat.reduceEqDiff, IsEmpty.forall_iff, and_true, false_and, or_false]
    refine ⟨?_, ?_⟩ <;> intro i hi <;> rcases i with _ | _ | _ | _ | _ | _ | _ <;>
      simp [Finset.mem_Icc, ex3L2, ex3R2] at hi ⊢
  exact ⟨h1, h2, hsizes, hnotmax1, hmax2⟩

end Example3

end Papers.arxiv_2307_12593
