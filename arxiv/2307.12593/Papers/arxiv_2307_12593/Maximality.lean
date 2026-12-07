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

public import Papers.arxiv_2307_12593.Characterization

import Mathlib.Tactic.Linarith

/-!
# Characterization of Maximal Non-Overlapping Codes in $\mathcal{M}_{q,n}$

This module formalizes Theorem 3 (`\label{theorem:characterization}`, lines 433–493) of Stanovnik,
Moškon, and Mraz (`arXiv:2307.12593v2`), proving that a code
$C = \bigcup_{i=1}^{n-1} (L_i R_{n-i}) \in \mathcal{M}_{q,n}$ is maximal iff the prefix/suffix
extension conditions (i)–(iv) of `IsFimmelMaximalityCondition` hold.

## Main declarations

- `Papers.arxiv_2307_12593.isMaximalNonOverlappingCode_fimmelCode_iff`: Theorem 3 characterizing
  maximality of codes in $\mathcal{M}_{q,n}$.

## Source correspondence

- `main.tex`:
  - Theorem 3 (`lines 433–493`) —
    `isMaximalNonOverlappingCode_fimmelCode_iff`.

## Formalization Notes

None.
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

section MaximalityTheorem

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
lemma prefix_of_prefix_append_le {a x y : List α}
    (h : a <+: x ++ y) (hle : a.length ≤ x.length) : a <+: x := by
  rcases h with ⟨t, ht⟩
  have h1 : (a ++ t).take a.length = (x ++ y).take a.length := congrArg (List.take a.length) ht
  rw [List.take_left, List.take_append_of_le_length hle] at h1
  exact ⟨x.drop a.length, by simpa only [← h1] using List.take_append_drop a.length x⟩

omit [Fintype α] [DecidableEq α] in
lemma suffix_of_suffix_append_le {b x y : List α}
    (h : b <:+ x ++ y) (hle : b.length ≤ y.length) : b <:+ y := by
  have hrev : b.reverse <+: y.reverse ++ x.reverse := by
    rw [← List.reverse_append]
    exact List.reverse_prefix.mpr h
  exact List.reverse_prefix.mp (prefix_of_prefix_append_le hrev (by simpa using hle))

omit [Fintype α] [DecidableEq α] in
lemma eq_of_prefix_of_length_eq {a b : List α} (h : a <+: b) (hlen : a.length = b.length) :
    a = b := by
  rcases h with ⟨t, ht⟩
  have ht0 : t = [] := List.length_eq_zero_iff.mp (by
    have := congrArg List.length ht; simp only [List.length_append] at this; omega)
  simpa [ht0] using ht

omit [Fintype α] [DecidableEq α] in
lemma eq_of_suffix_of_length_eq {a b : List α} (h : a <:+ b) (hlen : a.length = b.length) :
    a = b := by
  rcases h with ⟨t, ht⟩
  have ht0 : t = [] := List.length_eq_zero_iff.mp (by
    have := congrArg List.length ht; simp only [List.length_append] at this; omega)
  simpa [ht0] using ht

omit [Fintype α] [DecidableEq α] in
lemma exists_prefix_and_suffix_of_suffix_append {v x y : List α}
    (h : v <:+ x ++ y) (hgt : y.length < v.length) (hlt : v.length < x.length + y.length) :
    ∃ w : List α, w.length = v.length - y.length ∧ w <+: v ∧ w <:+ x := by
  rcases h with ⟨p, hp⟩
  have hplen : p.length = x.length + y.length - v.length := by
    have := congrArg List.length hp; simp only [List.length_append] at this; omega
  have hv_eq : v = x.drop p.length ++ y := by
    have h1 := congrArg (List.drop p.length) hp
    rw [List.drop_left, List.drop_append_of_le_length (by omega)] at h1
    exact h1
  refine ⟨x.drop p.length, by simp; omega, ?_, List.drop_suffix p.length x⟩
  rw [hv_eq]
  exact List.prefix_append _ _

omit [Fintype α] [DecidableEq α] in
lemma exists_suffix_and_prefix_of_prefix_append {v x y : List α}
    (h : v <+: x ++ y) (hgt : x.length < v.length) (hlt : v.length < x.length + y.length) :
    ∃ w : List α, w.length = v.length - x.length ∧ w <:+ v ∧ w <+: y := by
  have hrev : v.reverse <:+ y.reverse ++ x.reverse := by
    rw [← List.reverse_append]
    exact List.reverse_suffix.mpr h
  obtain ⟨w, hwlen, hw_pref, hw_suff⟩ :=
    exists_prefix_and_suffix_of_suffix_append hrev (by simp; omega) (by simp; omega)
  exact ⟨w.reverse, by simpa using hwlen,
    List.reverse_prefix.mp (by simpa using hw_pref),
    List.reverse_suffix.mp (by simpa using hw_suff)⟩

lemma card_left_union_right_eq_one_of_le {n m : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) (hm2 : 2 ≤ m) (hmn : m ≤ n - 1)
    (hm1 : (L m ∪ R m).card = 1) :
    ∀ j ∈ Finset.Icc 2 m, (L j ∪ R j).card = 1 := by
  intro j hj
  rcases Finset.mem_Icc.mp hj with ⟨hj2, hjm⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjm
  induction d generalizing j with
  | zero =>
    have hj_eq : j = m := by omega
    subst hj_eq
    exact hm1
  | succ d ih =>
    have hd' : j + 1 + d = m := by omega
    have hnext : (L (j + 1) ∪ R (j + 1)).card = 1 :=
      ih (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) (by omega) hd'.symm
    have hle : (L j ∪ R j).card ≤ (L (j + 1) ∪ R (j + 1)).card :=
      card_left_union_right_le_of_le hLR hj2 (by omega)
    have hpos : 1 ≤ (L j ∪ R j).card :=
      Finset.card_pos.mpr (left_union_right_nonempty hLR (by omega) (by omega))
    omega

lemma compl_left_nonempty_of_card_union_eq_one {n s k : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) (hs3 : 3 ≤ s) (hsn : s ≤ n - 1)
    (hs1 : (L s ∪ R s).card = 1) (hk2 : 2 ≤ k) (hks : k ≤ s - 2)
    (hLk : (L k).Nonempty) :
    (L (s - k)).Nonempty := by
  by_contra hLsk
  rw [Finset.not_nonempty_iff_eq_empty] at hLsk
  have hRsk : (R (s - k)).Nonempty := by
    have hu := left_union_right_nonempty hLR (k := s - k) (by omega) (by omega)
    rwa [hLsk, Finset.empty_union] at hu
  obtain ⟨x, hx⟩ := hLk
  obtain ⟨y, hy⟩ := hRsk
  have hxlen : x.length = k := length_eq_of_mem_left hLR (by omega) (by omega) hx
  have hylen : y.length = s - k := length_eq_of_mem_right hLR (by omega) (by omega) hy
  have hxy_mem : x ++ y ∈ L s ∪ R s := by
    rw [(hLR.2.2 s (Finset.mem_Icc.mpr ⟨by omega, hsn⟩)).1]
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_wordConcat_iff.mpr ⟨x, hx, y, hy, rfl⟩⟩
  obtain ⟨w_prev, hw_prev⟩ := left_union_right_nonempty hLR (k := s - 1) (by omega) (by omega)
  rcases Finset.mem_union.mp hw_prev with hLs1 | hRs1
  · let a := w_prev
    have ha : a ∈ L (s - 1) := hLs1
    obtain ⟨b, hb⟩ := hLR.2.1.2.2.2
    have halen : a.length = s - 1 := length_eq_of_mem_left hLR (by omega) (by omega) ha
    have hblen : b.length = 1 := length_eq_of_mem_right hLR le_rfl (by omega) hb
    have hab_mem : a ++ b ∈ L s ∪ R s := by
      rw [(hLR.2.2 s (Finset.mem_Icc.mpr ⟨by omega, hsn⟩)).1]
      refine Finset.mem_biUnion.mpr ⟨s - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
      rw [show s - (s - 1) = 1 by omega]
      exact mem_wordConcat_iff.mpr ⟨a, ha, b, hb, rfl⟩
    have hne : a ++ b ≠ x ++ y := by
      intro heq
      have hx_pref_a : x <+: a := by
        have h1 := congrArg (List.take x.length) heq
        rw [List.take_append_of_le_length (by omega), List.take_left] at h1
        exact ⟨a.drop x.length, by
          have h2 := List.take_append_drop x.length a; rw [h1] at h2; exact h2⟩
      rcases hx_pref_a with ⟨u, hu⟩
      have hulen : u.length = s - 1 - k := by
        have := congrArg List.length hu; simp only [List.length_append, hxlen, halen] at this; omega
      have hu_pref_y : u <+: y := by
        have h1 : x ++ (u ++ b) = x ++ y := by rw [← List.append_assoc, hu, heq]
        exact ⟨b, List.append_cancel_left h1⟩
      exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR u.length (by omega)
        y (mem_fimmelExtendedSet_of_mem_right hLR (by omega) (by omega) hy)
        a (mem_fimmelExtendedSet_of_mem_left hLR (by omega) (by omega) ha)
        (by omega) (by omega) u rfl hu_pref_y ⟨x, hu⟩
    have htwo : 2 ≤ (L s ∪ R s).card :=
      Finset.one_lt_card.mpr ⟨a ++ b, hab_mem, x ++ y, hxy_mem, hne⟩
    omega
  · obtain ⟨a, ha⟩ := hLR.2.1.2.2.1
    let b := w_prev
    have hb : b ∈ R (s - 1) := hRs1
    have halen : a.length = 1 := length_eq_of_mem_left hLR le_rfl (by omega) ha
    have hblen : b.length = s - 1 := length_eq_of_mem_right hLR (by omega) (by omega) hb
    have hab_mem : a ++ b ∈ L s ∪ R s := by
      rw [(hLR.2.2 s (Finset.mem_Icc.mpr ⟨by omega, hsn⟩)).1]
      exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
        mem_wordConcat_iff.mpr ⟨a, ha, b, hb, rfl⟩⟩
    have hne : a ++ b ≠ x ++ y := by
      intro heq
      have ha_pref_x : a <+: x := by
        have h1 := congrArg (List.take a.length) heq
        rw [List.take_left, List.take_append_of_le_length (by omega)] at h1
        exact ⟨x.drop a.length, by
          have h2 := List.take_append_drop a.length x
          rwa [← h1] at h2⟩
      rcases ha_pref_x with ⟨u, hu⟩
      have hulen : u.length = k - 1 := by
        have := congrArg List.length hu; simp only [List.length_append, halen, hxlen] at this; omega
      have hu_pref_b : u <+: b := by
        have h1 : a ++ (u ++ y) = a ++ b := by rw [← List.append_assoc, hu, heq]
        exact ⟨y, List.append_cancel_left h1⟩
      exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR u.length (by omega)
        b (mem_fimmelExtendedSet_of_mem_right hLR (by omega) (by omega) hb)
        x (mem_fimmelExtendedSet_of_mem_left hLR (by omega) (by omega) hx)
        (by omega) (by omega) u rfl hu_pref_b ⟨a, hu⟩
    have htwo : 2 ≤ (L s ∪ R s).card :=
      Finset.one_lt_card.mpr ⟨a ++ b, hab_mem, x ++ y, hxy_mem, hne⟩
    omega

lemma not_prefix_append_self_of_fimmelExtendedSet {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {x u : List α}
    (hu : u ∈ fimmelExtendedSet n L R) (hxpos : 0 < x.length) (hxlt : x.length < u.length) :
    ¬ (u <+: x ++ u) := by
  rintro ⟨t, ht⟩
  have hdrop := congrArg (List.drop x.length) ht
  rw [List.drop_left, List.drop_append_of_le_length (le_of_lt hxlt)] at hdrop
  have hv_pref : u.drop x.length <+: u := ⟨t, hdrop⟩
  have hv_suff : u.drop x.length <:+ u := ⟨u.take x.length, List.take_append_drop x.length u⟩
  exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR (u.drop x.length).length
    (by simp; omega) u hu u hu (by simp; omega) (by simp; omega)
    (u.drop x.length) rfl hv_pref hv_suff

lemma isPrefixInCode_of_fimmelCond1 {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R)
    (hcond1 : ∀ i ∈ Finset.Icc 1 (n - 1), (L i).Nonempty → R (n - i) = ∅ →
      ∀ x ∈ L i,
        (∃ j ∈ Finset.Icc (i + 1) (n - 1), (R (n - j)).Nonempty ∧ ∃ y ∈ L j, x <+: y) ∨
        (Fintype.card α = 2 ∧ 2 * i = n ∧ (L i).card = 1))
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1) {x : List α} (hx : x ∈ L i)
    (hnot_mid : ¬ (Fintype.card α = 2 ∧ 2 * i = n ∧ (L i).card = 1)) :
    IsPrefixInCode (fimmelCode n L R) x := by
  rw [isPrefixInCode_fimmelCode_iff_of_mem_left hLR hi1 hin hx]
  by_cases hR : (R (n - i)).Nonempty
  · exact Or.inl hR
  · rw [Finset.not_nonempty_iff_eq_empty] at hR
    rcases hcond1 i (Finset.mem_Icc.mpr ⟨hi1, hin⟩) ⟨x, hx⟩ hR x hx with hex | hmid
    · exact Or.inr hex
    · exact absurd hmid hnot_mid

lemma isSuffixInCode_of_fimmelCond2 {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R)
    (hcond2 : ∀ i ∈ Finset.Icc 1 (n - 1), (R i).Nonempty → L (n - i) = ∅ →
      ∀ x ∈ R i,
        (∃ j ∈ Finset.Icc (i + 1) (n - 1), (L (n - j)).Nonempty ∧ ∃ y ∈ R j, x <:+ y) ∨
        (Fintype.card α = 2 ∧ 2 * i = n ∧ (R i).card = 1))
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1) {x : List α} (hx : x ∈ R i)
    (hnot_mid : ¬ (Fintype.card α = 2 ∧ 2 * i = n ∧ (R i).card = 1)) :
    IsSuffixInCode (fimmelCode n L R) x := by
  rw [isSuffixInCode_fimmelCode_iff_of_mem_right hLR hi1 hin hx]
  by_cases hL : (L (n - i)).Nonempty
  · exact Or.inl hL
  · rw [Finset.not_nonempty_iff_eq_empty] at hL
    rcases hcond2 i (Finset.mem_Icc.mpr ⟨hi1, hin⟩) ⟨x, hx⟩ hL x hx with hex | hmid
    · exact Or.inr hex
    · exact absurd hmid hnot_mid

omit [Fintype α] in
/-- Left-right swapped and word-reversed partition sequence `(R^rev, L^rev)`. -/
def revLeft (R : ℕ → Finset (List α)) (k : ℕ) : Finset (List α) :=
  (R k).image List.reverse

omit [Fintype α] in
lemma revLeft_def (R : ℕ → Finset (List α)) (k : ℕ) :
    revLeft R k = (R k).image List.reverse := rfl

omit [Fintype α] in
/-- Right-left swapped and word-reversed partition sequence `(R^rev, L^rev)`. -/
def revRight (L : ℕ → Finset (List α)) (k : ℕ) : Finset (List α) :=
  (L k).image List.reverse

omit [Fintype α] in
lemma revRight_def (L : ℕ → Finset (List α)) (k : ℕ) :
    revRight L k = (L k).image List.reverse := rfl

lemma isFimmelPartitionSeq_rev {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) :
    IsFimmelPartitionSeq n (revLeft R) (revRight L) := by
  refine ⟨hLR.1, ⟨?_, ?_, hLR.2.1.2.2.2.image _, hLR.2.1.2.2.1.image _⟩, ?_⟩
  · ext w
    simp only [revLeft, revRight, Finset.mem_union, Finset.mem_image, List.mem_wordsOfLength]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · have h1 : x ∈ List.wordsOfLength α 1 := by
          rw [← hLR.2.1.1]; exact Finset.mem_union_right _ hx
        rw [List.mem_wordsOfLength] at h1; simpa using h1
      · have h1 : x ∈ List.wordsOfLength α 1 := by
          rw [← hLR.2.1.1]; exact Finset.mem_union_left _ hx
        rw [List.mem_wordsOfLength] at h1; simpa using h1
    · intro hw
      have h1 : w.reverse ∈ L 1 ∪ R 1 := by
        rw [hLR.2.1.1, List.mem_wordsOfLength]; simpa using hw
      rcases Finset.mem_union.mp h1 with hL | hR
      · exact Or.inr ⟨w.reverse, hL, List.reverse_reverse w⟩
      · exact Or.inl ⟨w.reverse, hR, List.reverse_reverse w⟩
  · rw [Finset.disjoint_left]
    rintro _ hx hy
    rcases Finset.mem_image.mp hx with ⟨x, hxR, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y, hyL, heq⟩
    have hxy : y = x := List.reverse_injective heq
    subst hxy
    exact Finset.disjoint_left.mp hLR.2.1.2.1 hyL hxR
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk2, hkn⟩
    refine ⟨?_, ?_⟩
    · ext w
      simp only [revLeft, revRight, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
        mem_wordConcat_iff]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · have hx' : x ∈ L k ∪ R k := Finset.mem_union_right _ hx
          rw [(hLR.2.2 k hk).1, Finset.mem_biUnion] at hx'
          rcases hx' with ⟨j, hj, hconcat⟩
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
          rcases mem_wordConcat_iff.mp hconcat with ⟨a, ha, b, hb, rfl⟩
          refine ⟨k - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, b.reverse, ⟨b, hb, rfl⟩,
            a.reverse, ⟨a, ?_, rfl⟩, by simp⟩
          convert ha using 2
          omega
        · have hx' : x ∈ L k ∪ R k := Finset.mem_union_left _ hx
          rw [(hLR.2.2 k hk).1, Finset.mem_biUnion] at hx'
          rcases hx' with ⟨j, hj, hconcat⟩
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
          rcases mem_wordConcat_iff.mp hconcat with ⟨a, ha, b, hb, rfl⟩
          refine ⟨k - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, b.reverse, ⟨b, hb, rfl⟩,
            a.reverse, ⟨a, ?_, rfl⟩, by simp⟩
          convert ha using 2
          omega
      · rintro ⟨j, hj, _, ⟨b, hb, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
        have hab : a ++ b ∈ L k ∪ R k := by
          rw [(hLR.2.2 k hk).1]
          refine Finset.mem_biUnion.mpr ⟨k - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          rw [show k - (k - j) = j by omega]
          exact mem_wordConcat_iff.mpr ⟨a, ha, b, hb, rfl⟩
        rcases Finset.mem_union.mp hab with hL | hR
        · exact Or.inr ⟨a ++ b, hL, by simp⟩
        · exact Or.inl ⟨a ++ b, hR, by simp⟩
    · rw [Finset.disjoint_left]
      rintro _ hx hy
      rcases Finset.mem_image.mp hx with ⟨x, hxR, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨y, hyL, heq⟩
      have hxy : y = x := List.reverse_injective heq
      subst hxy
      exact Finset.disjoint_left.mp (hLR.2.2 k hk).2 hyL hxR

omit [Fintype α] in
lemma fimmelCode_rev (n : ℕ) (L R : ℕ → Finset (List α)) :
    fimmelCode n (revLeft R) (revRight L) = (fimmelCode n L R).image List.reverse := by
  ext w
  simp only [mem_fimmelCode_iff, Finset.mem_image, revLeft, revRight, mem_wordConcat_iff]
  constructor
  · rintro ⟨i, hi, _, ⟨b, hb, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
    refine ⟨a ++ b, ⟨n - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, a, ha, b, ?_, rfl⟩, by simp⟩
    convert hb using 2
    omega
  · rintro ⟨_, ⟨i, hi, a, ha, b, hb, rfl⟩, rfl⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
    refine ⟨n - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, b.reverse, ⟨b, hb, rfl⟩,
      a.reverse, ⟨a, ?_, rfl⟩, by simp⟩
    convert ha using 2
    omega

omit [Fintype α] [DecidableEq α] in
lemma nonOverlappingWords_reverse_iff (u v : List α) :
    NonOverlappingWords u.reverse v.reverse ↔ NonOverlappingWords u v := by
  simp only [nonOverlappingWords_def, List.length_reverse]
  refine forall₂_congr fun k hk ↦ ?_
  rcases Finset.mem_Ico.mp hk with ⟨hk1, hkmin⟩
  have htake_v : v.take (v.length - (v.length - k)) = v.take k := by
    by_cases hkv : k ≤ v.length
    · rw [show v.length - (v.length - k) = k by omega]
    · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  have htake_u : u.take (u.length - (u.length - k)) = u.take k := by
    rw [show u.length - (u.length - k) = k by omega]
  rw [List.take_reverse, List.drop_reverse, List.take_reverse, List.drop_reverse,
    htake_v, htake_u,
    ne_comm (a := (u.take k).reverse),
    ne_comm (a := (v.take k).reverse)]
  exact and_comm.trans (and_congr
    (not_congr List.reverse_injective.eq_iff)
    (not_congr List.reverse_injective.eq_iff))

omit [Fintype α] in
lemma isMaximalNonOverlappingCode_image_reverse_iff {n : ℕ} {C : Finset (List α)} :
    IsMaximalNonOverlappingCode n (C.image List.reverse) ↔ IsMaximalNonOverlappingCode n C := by
  simp only [isMaximalNonOverlappingCode_iff_forall_insert, isNonOverlappingCode_def,
    Finset.mem_image]
  constructor
  · rintro ⟨hno, hmax⟩
    refine ⟨⟨fun x hx ↦ by simpa using hno.1 x.reverse ⟨x, hx, rfl⟩,
      fun x hx y hy ↦ (nonOverlappingWords_reverse_iff x y).mp
        (hno.2 x.reverse ⟨x, hx, rfl⟩ y.reverse ⟨y, hy, rfl⟩)⟩, ?_⟩
    intro w hwlen hwnot ⟨hww, hwc⟩
    refine hmax w.reverse (by simpa using hwlen)
      (by rintro ⟨x, hx, hxeq⟩; exact hwnot (List.reverse_injective hxeq ▸ hx))
      ⟨(nonOverlappingWords_reverse_iff w w).mpr hww, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact (nonOverlappingWords_reverse_iff w c).mpr (hwc c hc)
  · rintro ⟨hno, hmax⟩
    refine ⟨⟨by rintro _ ⟨x, hx, rfl⟩; simpa using hno.1 x hx,
      by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
         exact (nonOverlappingWords_reverse_iff x y).mpr (hno.2 x hx y hy)⟩, ?_⟩
    intro w hwlen hwnot ⟨hww, hwc⟩
    refine hmax w.reverse (by simpa using hwlen)
      (fun hmem ↦ hwnot ⟨w.reverse, hmem, List.reverse_reverse w⟩)
      ⟨(nonOverlappingWords_reverse_iff w w).mpr hww, ?_⟩
    intro c hc
    simpa using (nonOverlappingWords_reverse_iff w c.reverse).mpr (hwc c.reverse ⟨c, hc, rfl⟩)

omit [Fintype α] in
lemma isPrefixInCode_image_reverse_iff (C : Finset (List α)) (u : List α) :
    IsPrefixInCode (C.image List.reverse) u.reverse ↔ IsSuffixInCode C u := by
  simp only [isPrefixInCode_def, isSuffixInCode_def, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hpref⟩
    exact ⟨c, hc, List.reverse_prefix.mp hpref⟩
  · rintro ⟨c, hc, hsuff⟩
    exact ⟨c.reverse, ⟨c, hc, rfl⟩, List.reverse_prefix.mpr hsuff⟩

omit [Fintype α] in
lemma isSuffixInCode_image_reverse_iff (C : Finset (List α)) (u : List α) :
    IsSuffixInCode (C.image List.reverse) u.reverse ↔ IsPrefixInCode C u := by
  simp only [isPrefixInCode_def, isSuffixInCode_def, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hsuff⟩
    exact ⟨c, hc, List.reverse_suffix.mp hsuff⟩
  · rintro ⟨c, hc, hpref⟩
    exact ⟨c.reverse, ⟨c, hc, rfl⟩, List.reverse_suffix.mpr hpref⟩

lemma not_isMaximal_of_can_insert_append {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {a b : List α}
    (hlen : (a ++ b).length = n) (hnotmem : a ++ b ∉ fimmelCode n L R)
    (hno_self : ∀ u : List α, u ≠ [] → u.length < n →
      ¬ (u <+: a ++ b ∧ u <:+ a ++ b))
    (hno_pref_C : ∀ u : List α, u ≠ [] → u.length < n →
      u <+: a ++ b → ¬ IsSuffixInCode (fimmelCode n L R) u)
    (hno_suff_C : ∀ u : List α, u ≠ [] → u.length < n →
      u <:+ a ++ b → ¬ IsPrefixInCode (fimmelCode n L R) u) :
    ¬ IsMaximalNonOverlappingCode n (fimmelCode n L R) := by
  intro hmax
  have hno_ww : NonOverlappingWords (a ++ b) (a ++ b) :=
    (nonOverlappingWords_iff_no_proper_prefix_suffix hlen hlen).mpr fun u hu hlt ↦
      ⟨hno_self u hu hlt, hno_self u hu hlt⟩
  have hno_wc : ∀ c ∈ fimmelCode n L R, NonOverlappingWords (a ++ b) c := by
    intro c hc
    have hclen : c.length = n := length_eq_of_mem_fimmelCode hLR hc
    rw [nonOverlappingWords_iff_no_proper_prefix_suffix hlen hclen]
    intro u hu hlt
    exact ⟨fun ⟨h1, h2⟩ ↦ hno_suff_C u hu hlt h2 ⟨c, hc, h1⟩,
      fun ⟨h1, h2⟩ ↦ hno_pref_C u hu hlt h1 ⟨c, hc, h2⟩⟩
  exact (isMaximalNonOverlappingCode_iff_forall_insert.mp hmax).2
    (a ++ b) hlen hnotmem ⟨hno_ww, hno_wc⟩

private lemma not_suffix_of_mem_left {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) :
    ∀ b ∈ Finset.Icc 1 (n - 1),
      (∀ a ∈ Finset.Icc 1 (b - 1), ∀ y ∈ L a, ∀ x ∈ L b ∪ R b, ¬ (y <:+ x)) ∧
      (∀ a ∈ Finset.Icc 1 (b - 1), ∀ z ∈ R a, ∀ x ∈ L b ∪ R b, z <:+ x →
        ∃ c ∈ Finset.Icc 1 (b - a), ∃ p ∈ L c, p ++ z <:+ x) := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro hb
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbn⟩
    refine ⟨?_, ?_⟩
    · intro a ha y hy x hx hsuff
      rcases Finset.mem_Icc.mp ha with ⟨ha1, hab⟩
      have hb2 : 2 ≤ b := by omega
      rw [(hLR.2.2 b (Finset.mem_Icc.mpr ⟨hb2, hbn⟩)).1, Finset.mem_biUnion] at hx
      rcases hx with ⟨r, hr, hconcat⟩
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrb⟩
      rcases mem_wordConcat_iff.mp hconcat with ⟨u, hu, v, hv, rfl⟩
      have hylen : y.length = a := length_eq_of_mem_left hLR ha1 (by omega) hy
      have hulen : u.length = r := length_eq_of_mem_left hLR hr1 (by omega) hu
      have hvlen : v.length = b - r := length_eq_of_mem_right hLR (by omega) (by omega) hv
      rcases lt_trichotomy a (b - r) with hlt | heq | hgt
      · exact (ih (b - r) (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1 a
          (Finset.mem_Icc.mpr ⟨ha1, by omega⟩) y hy v (Finset.mem_union_right _ hv)
          (suffix_of_suffix_append_le hsuff (by omega))
      · have hy_eq : y = v :=
          eq_of_suffix_of_length_eq (suffix_of_suffix_append_le hsuff (by omega)) (by omega)
        exact Finset.disjoint_left.mp (disjoint_left_right hLR ha1 (by omega)) hy
          ((show a = b - r by omega) ▸ (hy_eq ▸ hv))
      · have hv_suff_y : v <:+ y := by
          rcases hsuff with ⟨q, hq⟩
          exact suffix_of_suffix_append_le ⟨u, hq.symm⟩ (by omega)
        obtain ⟨c, hc, p, hp, hpv_suff⟩ :=
          (ih a (by omega) (Finset.mem_Icc.mpr ⟨ha1, by omega⟩)).2 (b - r)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) v hv y (Finset.mem_union_left _ hy) hv_suff_y
        rcases Finset.mem_Icc.mp hc with ⟨hc1, hca⟩
        have hplen : p.length = c := length_eq_of_mem_left hLR hc1 (by omega) hp
        have hpv_suff_uv : p ++ v <:+ u ++ v := hpv_suff.trans hsuff
        have hp_suff_u : p <:+ u := by
          rcases hpv_suff_uv with ⟨q, hq⟩
          refine ⟨q, List.append_cancel_right (bs := v) ?_⟩
          simpa [List.append_assoc] using hq
        exact (ih r (by omega) (Finset.mem_Icc.mpr ⟨hr1, by omega⟩)).1 c
          (Finset.mem_Icc.mpr ⟨hc1, by omega⟩) p hp u (Finset.mem_union_left _ hu) hp_suff_u
    · intro a ha z hz x hx hsuff
      rcases Finset.mem_Icc.mp ha with ⟨ha1, hab⟩
      have hb2 : 2 ≤ b := by omega
      rw [(hLR.2.2 b (Finset.mem_Icc.mpr ⟨hb2, hbn⟩)).1, Finset.mem_biUnion] at hx
      rcases hx with ⟨r, hr, hconcat⟩
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrb⟩
      rcases mem_wordConcat_iff.mp hconcat with ⟨u, hu, v, hv, rfl⟩
      have hzlen : z.length = a := length_eq_of_mem_right hLR ha1 (by omega) hz
      have hulen : u.length = r := length_eq_of_mem_left hLR hr1 (by omega) hu
      have hvlen : v.length = b - r := length_eq_of_mem_right hLR (by omega) (by omega) hv
      rcases lt_trichotomy a (b - r) with hlt | heq | hgt
      · obtain ⟨c, hc, p, hp, hpz_suff⟩ :=
          (ih (b - r) (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2 a
            (Finset.mem_Icc.mpr ⟨ha1, by omega⟩) z hz v (Finset.mem_union_right _ hv)
            (suffix_of_suffix_append_le hsuff (by omega))
        rcases Finset.mem_Icc.mp hc with ⟨hc1, hcb⟩
        exact ⟨c, Finset.mem_Icc.mpr ⟨hc1, by omega⟩, p, hp,
          hpz_suff.trans (List.suffix_append u v)⟩
      · have hz_eq : z = v :=
          eq_of_suffix_of_length_eq (suffix_of_suffix_append_le hsuff (by omega)) (by omega)
        refine ⟨r, Finset.mem_Icc.mpr ⟨hr1, by omega⟩, u, hu, ?_⟩
        rw [hz_eq]
      · have hv_suff_z : v <:+ z := by
          rcases hsuff with ⟨q, hq⟩
          exact suffix_of_suffix_append_le ⟨u, hq.symm⟩ (by omega)
        obtain ⟨c, hc, p, hp, hpv_suff⟩ :=
          (ih a (by omega) (Finset.mem_Icc.mpr ⟨ha1, by omega⟩)).2 (b - r)
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) v hv z (Finset.mem_union_right _ hz) hv_suff_z
        rcases Finset.mem_Icc.mp hc with ⟨hc1, hca⟩
        have hplen : p.length = c := length_eq_of_mem_left hLR hc1 (by omega) hp
        have hpv_suff_uv : p ++ v <:+ u ++ v := hpv_suff.trans hsuff
        have hp_suff_u : p <:+ u := by
          rcases hpv_suff_uv with ⟨q, hq⟩
          refine ⟨q, List.append_cancel_right (bs := v) ?_⟩
          simpa [List.append_assoc] using hq
        exact False.elim ((ih r (by omega) (Finset.mem_Icc.mpr ⟨hr1, by omega⟩)).1 c
          (Finset.mem_Icc.mpr ⟨hc1, by omega⟩) p hp u (Finset.mem_union_left _ hu) hp_suff_u)

private lemma no_self_overlap_append_of_left {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a + b = n)
    {z x : List α} (hz : z ∈ L a) (hx : x ∈ L b) (hzx_ne : z ≠ x)
    (hnot_pref : a ≤ b ∨ ¬ (x <+: z)) :
    ∀ u : List α, u ≠ [] → u.length < n → ¬ (u <+: z ++ x ∧ u <:+ z ++ x) := by
  have hzlen : z.length = a := length_eq_of_mem_left hLR ha1 (by omega) hz
  have hxlen : x.length = b := length_eq_of_mem_left hLR hb1 (by omega) hx
  have hz_ext : z ∈ fimmelExtendedSet n L R :=
    mem_fimmelExtendedSet_of_mem_left hLR ha1 (by omega) hz
  have hx_ext : x ∈ fimmelExtendedSet n L R :=
    mem_fimmelExtendedSet_of_mem_left hLR hb1 (by omega) hx
  intro u hu hlt ⟨hpref, hsuff⟩
  by_cases hule_z : u.length ≤ z.length
  · by_cases hule_x : u.length ≤ x.length
    · by_cases huz : u.length = z.length
      · have heq1 : u = z := eq_of_prefix_of_length_eq (prefix_of_prefix_append_le hpref hule_z) huz
        have hz_suff_x : z <:+ x := suffix_of_suffix_append_le (heq1 ▸ hsuff) (by omega)
        rcases eq_or_lt_of_le (show a ≤ b by omega) with rfl | hlt_ab
        · exact hzx_ne (eq_of_suffix_of_length_eq hz_suff_x (by omega))
        · exact (not_suffix_of_mem_left hLR b (Finset.mem_Icc.mpr ⟨hb1, by omega⟩)).1 a
            (Finset.mem_Icc.mpr ⟨ha1, by omega⟩) z hz x (Finset.mem_union_left _ hx) hz_suff_x
      · have hlt_uz : u.length < z.length := by omega
        by_cases hux : u.length = x.length
        · have heq2 : u = x :=
            eq_of_suffix_of_length_eq (suffix_of_suffix_append_le hsuff hule_x) hux
          have hx_pref_z : x <+: z := heq2 ▸ prefix_of_prefix_append_le hpref hule_z
          rcases hnot_pref with hab_le | hnp
          · omega
          · exact hnp hx_pref_z
        · have hlt_ux : u.length < x.length := by omega
          exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR u.length
            (List.length_pos_of_ne_nil hu) z hz_ext x hx_ext
            hlt_uz hlt_ux u rfl
            (prefix_of_prefix_append_le hpref hule_z)
            (suffix_of_suffix_append_le hsuff (by omega))
    · have hzu : u <+: z := prefix_of_prefix_append_le hpref hule_z
      have hult_zx : u.length < z.length + x.length := by omega
      obtain ⟨w₁, hw₁len, hw₁_pref_u, hw₁_suff_z⟩ :=
        exists_prefix_and_suffix_of_suffix_append hsuff (by omega) hult_zx
      exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR w₁.length (by omega)
        z hz_ext z hz_ext (by omega) (by omega) w₁ rfl (hw₁_pref_u.trans hzu) hw₁_suff_z
  · by_cases hule_x : u.length ≤ x.length
    · let s := u.drop z.length
      have hslen : s.length = u.length - z.length := List.length_drop
      have hs_pref_x : s <+: x := by
        rcases hpref with ⟨t, ht⟩
        have h1 := congrArg (List.drop z.length) ht
        rw [List.drop_append_of_le_length (by omega), List.drop_left] at h1
        exact ⟨t, h1⟩
      have hu_suff_x : u <:+ x := suffix_of_suffix_append_le hsuff (by omega)
      have hs_suff_x : s <:+ x := (List.drop_suffix z.length u).trans hu_suff_x
      exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR s.length (by omega)
        x hx_ext x hx_ext (by omega) (by omega) s rfl hs_pref_x hs_suff_x
    · have hult_zx : u.length < z.length + x.length := by omega
      obtain ⟨w, hwlen, hw_pref_u, hw_suff_z⟩ :=
        exists_prefix_and_suffix_of_suffix_append hsuff (by omega) hult_zx
      have hw_pref_z : w <+: z :=
        prefix_of_prefix_append_le (hw_pref_u.trans hpref) (by omega)
      exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR w.length (by omega)
        z hz_ext z hz_ext (by omega) (by omega) w rfl hw_pref_z hw_suff_z

lemma fimmelCond1_of_isMaximal {n : ℕ} {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R)
    (hmax : IsMaximalNonOverlappingCode n (fimmelCode n L R)) :
    ∀ i ∈ Finset.Icc 1 (n - 1), (L i).Nonempty → R (n - i) = ∅ →
      ∀ x ∈ L i,
        (∃ j ∈ Finset.Icc (i + 1) (n - 1), (R (n - j)).Nonempty ∧ ∃ y ∈ L j, x <+: y) ∨
        (Fintype.card α = 2 ∧ 2 * i = n ∧ (L i).card = 1) := by
  have hn3 := hLR.1
  let C := fimmelCode n L R
  suffices hdown : ∀ d : ℕ, ∀ i ∈ Finset.Icc 1 (n - 1), n - 1 - i = d →
      (L i).Nonempty → R (n - i) = ∅ →
      ∀ x ∈ L i,
        (∃ j ∈ Finset.Icc (i + 1) (n - 1), (R (n - j)).Nonempty ∧ ∃ y ∈ L j, x <+: y) ∨
        (Fintype.card α = 2 ∧ 2 * i = n ∧ (L i).card = 1) by
    exact fun i hi hLi hRni x hx ↦ hdown (n - 1 - i) i hi rfl hLi hRni x hx
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i hi hd _ hRni x hx
    by_contra hneg
    push Not at hneg
    rcases hneg with ⟨hno_ext, hno_mid⟩
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
    have hnot_pref : ¬ IsPrefixInCode C x := by
      rw [isPrefixInCode_fimmelCode_iff_of_mem_left hLR hi1 hin hx]
      rintro (hne | ⟨j, hj, hRnj, y, hy, hxy⟩)
      · rw [hRni] at hne; exact Finset.not_nonempty_empty hne
      · exact hno_ext j hj hRnj y hy hxy
    have hnot_suff : ¬ IsSuffixInCode C x :=
      not_isSuffixInCode_of_mem_left hLR hi1 hin hx
    have hxlen : x.length = i := length_eq_of_mem_left hLR hi1 hin hx
    have hno_pref_C_of : ∀ {z : List α}, z ∈ L (n - i) →
        ∀ u : List α, u ≠ [] → u.length < n → u <+: z ++ x → ¬ IsSuffixInCode C u := by
      intro z hz u hu hlt hpref ⟨c, hc, hsuff⟩
      have hzlen : z.length = n - i := length_eq_of_mem_left hLR (by omega) (by omega) hz
      by_cases hule : u.length ≤ z.length
      · by_cases huz : u.length = z.length
        · have heq : u = z := eq_of_prefix_of_length_eq (prefix_of_prefix_append_le hpref hule) huz
          exact not_isSuffixInCode_of_mem_left hLR (by omega) (by omega) hz ⟨c, hc, heq ▸ hsuff⟩
        · exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR u.length
            (List.length_pos_of_ne_nil hu)
            z (mem_fimmelExtendedSet_of_mem_left hLR (by omega) (by omega) hz)
            c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc)
            (by omega) (by rw [length_eq_of_mem_fimmelCode hLR hc]; omega)
            u rfl (prefix_of_prefix_append_le hpref hule) hsuff
      · have hdrop_ne : (u.drop z.length) ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp only [List.length_drop, List.length_nil] at this
          omega
        have hdrop_pref_x : u.drop z.length <+: x := by
          rcases hpref with ⟨t, ht⟩
          have h1 := congrArg (List.drop z.length) ht
          rw [List.drop_append_of_le_length (by omega), List.drop_left] at h1
          exact ⟨t, h1⟩
        exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR (u.drop z.length).length
          (List.length_pos_of_ne_nil hdrop_ne)
          x (mem_fimmelExtendedSet_of_mem_left hLR hi1 hin hx)
          c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc)
          (by simp; omega) (by rw [length_eq_of_mem_fimmelCode hLR hc]; simp; omega)
          (u.drop z.length) rfl hdrop_pref_x ((List.drop_suffix z.length u).trans hsuff)
    have hno_suff_C_of : ∀ {z : List α}, z ∈ L (n - i) →
        ∀ u : List α, u ≠ [] → u.length < n → u <:+ z ++ x → ¬ IsPrefixInCode C u := by
      intro z hz u hu hlt hsuff ⟨c, hc, hpref⟩
      have hzlen : z.length = n - i := length_eq_of_mem_left hLR (by omega) (by omega) hz
      by_cases hule : u.length ≤ x.length
      · by_cases hux : u.length = x.length
        · have heq : u = x := eq_of_suffix_of_length_eq (suffix_of_suffix_append_le hsuff hule) hux
          exact hnot_pref ⟨c, hc, heq ▸ hpref⟩
        · exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR u.length
            (List.length_pos_of_ne_nil hu)
            c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc)
            x (mem_fimmelExtendedSet_of_mem_left hLR hi1 hin hx)
            (by rw [length_eq_of_mem_fimmelCode hLR hc]; omega) (by omega)
            u rfl hpref (suffix_of_suffix_append_le hsuff hule)
      · have hx_suff_u : x <:+ u := by
          rcases hsuff with ⟨p, hp⟩
          exact suffix_of_suffix_append_le ⟨z, hp.symm⟩ (by omega)
        rcases hx_suff_u with ⟨s, hs⟩
        have hslen : s.length = u.length - x.length := by
          have := congrArg List.length hs; simp only [List.length_append] at this; omega
        have hs_pref_u : s <+: u := ⟨x, hs⟩
        have hs_suff_z : s <:+ z := by
          rcases hsuff with ⟨p, hp⟩
          have h1 : (p ++ s) ++ x = z ++ x := by rw [List.append_assoc, hs, hp]
          exact ⟨p, List.append_cancel_right h1⟩
        exact no_proper_prefix_eq_proper_suffix_fimmelExtendedSet hLR s.length (by omega)
          c (mem_fimmelExtendedSet_of_mem_fimmelCode hLR hc)
          z (mem_fimmelExtendedSet_of_mem_left hLR (by omega) (by omega) hz)
          (by rw [length_eq_of_mem_fimmelCode hLR hc]; omega) (by omega)
          s rfl (hs_pref_u.trans hpref) hs_suff_z
    by_cases hmid : 2 * i = n
    · have him : i = n - i := by omega
      have hcard_ne1 : (L i).card ≠ 1 := by
        intro h1
        apply hno_mid _ hmid h1
        have hle2_step : ∀ k, 2 + k ≤ i → (L 2 ∪ R 2).card ≤ (L (2 + k) ∪ R (2 + k)).card := by
          intro k
          induction k with
          | zero => intro _; exact le_rfl
          | succ m ihm =>
            intro hm
            exact (ihm (by omega)).trans (card_left_union_right_le_of_le hLR (by omega) (by omega))
        have hle2 : (L 2 ∪ R 2).card ≤ (L i ∪ R i).card := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
          subst hk
          exact hle2_step k le_rfl
        have hLi_union : (L i ∪ R i).card = 1 := by
          have hR0 : R i = ∅ := by convert hRni using 2
          rw [hR0, Finset.union_empty, h1]
        have h2card : (L 2 ∪ R 2).card = (L 1).card * (R 1).card := by
          rw [(hLR.2.2 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).1]
          have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
          rw [hIcc, Finset.singleton_biUnion,
            card_wordConcat_of_length_eq
              (fun l hl ↦ length_eq_of_mem_left hLR le_rfl (by omega) hl)]
        have h1sum : (L 1).card + (R 1).card = Fintype.card α := by
          rw [← Finset.card_union_of_disjoint hLR.2.1.2.1, hLR.2.1.1,
            List.card_wordsOfLength, pow_one]
        have hL1pos := Finset.card_pos.mpr hLR.2.1.2.2.1
        have hR1pos := Finset.card_pos.mpr hLR.2.1.2.2.2
        nlinarith
      have hgt1 : 1 < (L i).card := by
        have hpos : 0 < (L i).card := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      obtain ⟨z, hz, hzx⟩ := Finset.exists_mem_ne hgt1 x
      have hz' : z ∈ L (n - i) := by convert hz using 2; omega
      have hzlen : z.length = n - i := length_eq_of_mem_left hLR (by omega) (by omega) hz'
      exact not_isMaximal_of_can_insert_append hLR
        (by simp [hzlen, hxlen]; omega)
        (fun hmem ↦ hnot_suff ⟨z ++ x, hmem, List.suffix_append z x⟩)
        (no_self_overlap_append_of_left hLR (by omega) hi1 (by omega) hz' hx hzx
          (Or.inl (by omega)))
        (hno_pref_C_of hz') (hno_suff_C_of hz') hmax
    · have hLni_ne : (L (n - i)).Nonempty := by
        have hu := left_union_right_nonempty hLR (k := n - i) (by omega) (by omega)
        rwa [hRni, Finset.union_empty] at hu
      obtain ⟨y, hy⟩ := hLni_ne
      have hylen : y.length = n - i := length_eq_of_mem_left hLR (by omega) (by omega) hy
      have hyx_ne : y ≠ x := fun h ↦ by
        have := congrArg List.length h
        rw [hylen, hxlen] at this
        omega
      have hnot_pref_xy : n - i ≤ i ∨ ¬ (x <+: y) := by
        by_cases hle_ni : n - i ≤ i
        · exact Or.inl hle_ni
        · right
          intro hxy
          by_cases hRi_ne : (R i).Nonempty
          · apply hno_ext (n - i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            · convert hRi_ne using 2; omega
            · exact hy
            · exact hxy
          · rw [Finset.not_nonempty_iff_eq_empty] at hRi_ne
            have hR_nni : R (n - (n - i)) = ∅ := by convert hRi_ne using 2; omega
            rcases ih (n - 1 - (n - i)) (by omega) (n - i)
              (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) rfl ⟨y, hy⟩ hR_nni y hy with
              ⟨j, hj, hRnj, z, hz, hyz⟩ | ⟨_, hmid_ni, _⟩
            · rcases Finset.mem_Icc.mp hj with ⟨hj_lo, hj_hi⟩
              exact hno_ext j (Finset.mem_Icc.mpr ⟨by omega, hj_hi⟩) hRnj z hz (hxy.trans hyz)
            · omega
      exact not_isMaximal_of_can_insert_append hLR
        (by simp [hylen, hxlen]; omega)
        (fun hmem ↦ hnot_suff ⟨y ++ x, hmem, List.suffix_append y x⟩)
        (no_self_overlap_append_of_left hLR (by omega) hi1 (by omega) hy hx hyx_ne hnot_pref_xy)
        (hno_pref_C_of hy) (hno_suff_C_of hy) hmax

end MaximalityTheorem

end Papers.arxiv_2307_12593
