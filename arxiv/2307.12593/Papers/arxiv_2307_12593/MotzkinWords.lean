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

public import Papers.arxiv_2307_12593.Defs

import Mathlib.Tactic.IntervalCases

/-!
# Colored Motzkin Words and Barcucci et al.'s Non-Overlapping Code

This module formalizes Definitions 5–6 (`lines 205–214`), the definition of Barcucci et al.'s
`CBFS` code (`Construction 5`, `lines 216–222`), and the proof
that it is non-overlapping for all `n ≥ 2` and `c ≥ 0` (`q = c + 2 ≥ 2`) in Stanovnik, Moškon,
and Mraz (`arXiv:2307.12593v2`). Maximality (`c ≥ 1`) and counterexamples to the literal printed
form appear in `Papers.arxiv_2307_12593.BarcucciConstruction`.

## Main declarations

- `motzkinWords`, `elevatedMotzkinWords`: colored and elevated colored Motzkin words
  (`Definitions 5–6`).
- `barcucciCodeA`, `barcucciCodeB`, `barcucciCodeC`, `barcucciCode`: the `CBFS` code components
  and union (`Construction 5`).
- `isNonOverlappingCode_barcucciCode`: non-overlappingness of `barcucciCode c n` for `n ≥ 2`.

## Source correspondence

- `main.tex`:
  - Definitions 5–6 (`lines 205–214`) — `motzkinWords`, `elevatedMotzkinWords`.
  - Construction 5 (`lines 216–222`) — `barcucciCode`,
    `isNonOverlappingCode_barcucciCode`.
-/

public section

namespace Papers.arxiv_2307_12593

open List (NonOverlappingWords nonOverlappingWords_def
  nonOverlappingWords_iff_no_proper_prefix_suffix nonOverlappingWords_self_iff_isBifixFree
  IsNonOverlappingCode isNonOverlappingCode_def IsMaximalNonOverlappingCode
  isMaximalNonOverlappingCode_def isMaximalNonOverlappingCode_iff_forall_insert
  IsMaximumNonOverlappingCode wordConcat wordConcat_def mem_wordConcat_iff
  card_wordConcat_of_length_eq wordSetPow wordSetPow_zero wordSetPow_succ
  card_wordSetPow_of_length_eq)

section MotzkinWordsAndBarcucciNonOverlapping

/-- `c`-colored Motzkin words `\mathcal{M}_c(n)` of length `n` over `Fin (c + 2)` (`Definition 5`),
where `0` and `1` are the balanced steps and the remaining `c` letters `{2, ..., c + 1}` are
horizontal color letters (total alphabet size `q = c + 2`). -/
def motzkinWords (c n : ℕ) : Finset (List (Fin (c + 2))) :=
  (List.wordsOfLength (Fin (c + 2)) n).filter fun w ↦
    w.count 0 = w.count 1 ∧
    (List.range (n + 1)).all fun i ↦ decide ((w.take i).count 0 ≤ (w.take i).count 1)

lemma motzkinWords_def (c n : ℕ) :
    motzkinWords c n =
      (List.wordsOfLength (Fin (c + 2)) n).filter fun w ↦
        w.count 0 = w.count 1 ∧
        (List.range (n + 1)).all fun i ↦ decide ((w.take i).count 0 ≤ (w.take i).count 1) := by rfl

@[simp, grind =] lemma mem_motzkinWords_iff {c n : ℕ} {w : List (Fin (c + 2))} :
    w ∈ motzkinWords c n ↔
      w.length = n ∧ w.count 0 = w.count 1 ∧ ∀ i, (w.take i).count 0 ≤ (w.take i).count 1 := by
  simp only [motzkinWords, Finset.mem_filter, List.mem_wordsOfLength, List.all_eq_true,
    List.mem_range, decide_eq_true_eq]
  refine ⟨fun ⟨hl, hc, hp⟩ ↦ ⟨hl, hc, fun i ↦ ?_⟩, fun ⟨hl, hc, hp⟩ ↦ ⟨hl, hc, fun i _ ↦ hp i⟩⟩
  by_cases hi : i < n + 1
  · exact hp i hi
  · rw [List.take_of_length_le (by omega)]; exact le_of_eq hc

/-- Elevated `c`-colored Motzkin words `\hat{\mathcal{M}}_c(n)` of length `n` over `Fin (c + 2)`
(`Definition 6`). -/
def elevatedMotzkinWords (c n : ℕ) : Finset (List (Fin (c + 2))) :=
  if 2 ≤ n then (motzkinWords c (n - 2)).image fun α ↦ (1 : Fin (c + 2)) :: α ++ [0] else ∅

lemma elevatedMotzkinWords_def (c n : ℕ) :
    elevatedMotzkinWords c n =
      if 2 ≤ n then
        (motzkinWords c (n - 2)).image fun α ↦ (1 : Fin (c + 2)) :: α ++ [0]
      else ∅ := by rfl

@[simp, grind =] lemma mem_elevatedMotzkinWords_iff {c n : ℕ} {w : List (Fin (c + 2))} :
    w ∈ elevatedMotzkinWords c n ↔
      2 ≤ n ∧ ∃ α ∈ motzkinWords c (n - 2), (1 : Fin (c + 2)) :: α ++ [0] = w := by
  by_cases hn : 2 ≤ n <;> simp [elevatedMotzkinWords, hn]

lemma length_of_mem_elevatedMotzkinWords {c n : ℕ} {w : List (Fin (c + 2))}
    (hw : w ∈ elevatedMotzkinWords c n) : w.length = n := by
  rcases mem_elevatedMotzkinWords_iff.mp hw with ⟨hn, α, hα, rfl⟩
  have hlen := (mem_motzkinWords_iff.mp hα).1
  simp only [List.length_cons, List.length_append, List.length_nil, hlen]; omega

/-- First component `A_{c+2}(n)` of Barcucci et al.'s `CBFS` code (`Construction 5`, with the
length bound `0 ≤ i ≤ n / 2` from Barcucci et al. 2016). -/
def barcucciCodeA (c n : ℕ) : Finset (List (Fin (c + 2))) :=
  ((Finset.Ico 0 (n / 2 + 1)).biUnion fun i ↦
    wordConcat (motzkinWords c i) (elevatedMotzkinWords c (n - i))) \
  wordConcat (elevatedMotzkinWords c (n / 2)) (elevatedMotzkinWords c (n / 2))

lemma barcucciCodeA_def (c n : ℕ) :
    barcucciCodeA c n =
      ((Finset.Ico 0 (n / 2 + 1)).biUnion fun i ↦
        wordConcat (motzkinWords c i) (elevatedMotzkinWords c (n - i))) \
      wordConcat (elevatedMotzkinWords c (n / 2)) (elevatedMotzkinWords c (n / 2)) := by rfl

/-- Second component `B_{c+2}(n)` of Barcucci et al.'s `CBFS` code (`Construction 5`, with
`α ∈ \mathcal{M}_c(i)` and `0 ≤ i < n / 2` from Barcucci et al. 2016). -/
def barcucciCodeB (c n : ℕ) : Finset (List (Fin (c + 2))) :=
  (Finset.Ico 0 (n / 2)).biUnion fun i ↦
    (wordConcat (motzkinWords c i) (elevatedMotzkinWords c (n - i - 1))).image
      fun w ↦ (1 : Fin (c + 2)) :: w

lemma barcucciCodeB_def (c n : ℕ) :
    barcucciCodeB c n =
      (Finset.Ico 0 (n / 2)).biUnion fun i ↦
        (wordConcat (motzkinWords c i) (elevatedMotzkinWords c (n - i - 1))).image
          fun w ↦ (1 : Fin (c + 2)) :: w := by rfl

/-- Third component `C_{c+2}(n)` of Barcucci et al.'s `CBFS` code (`Construction 5`, avoiding
elevated Motzkin factors of length `(n + 1) / 2 ≤ j < n` from Barcucci et al. 2016). -/
def barcucciCodeC (c n : ℕ) : Finset (List (Fin (c + 2))) :=
  if 1 ≤ n then
    let elev := (Finset.Ico ((n + 1) / 2) n).biUnion (elevatedMotzkinWords c)
    ((motzkinWords c (n - 1)).filter fun γ ↦ ∀ δ ∈ elev, ¬ (δ <:+: γ)).image fun γ ↦ γ ++ [0]
  else ∅

lemma barcucciCodeC_def (c n : ℕ) :
    barcucciCodeC c n =
      if 1 ≤ n then
        let elev := (Finset.Ico ((n + 1) / 2) n).biUnion (elevatedMotzkinWords c)
        ((motzkinWords c (n - 1)).filter fun γ ↦ ∀ δ ∈ elev, ¬ (δ <:+: γ)).image
          fun γ ↦ γ ++ [0]
      else ∅ := by rfl

/-- Barcucci et al.'s `CBFS` non-overlapping code `A_{c+2}(n) ∪ B_{c+2}(n) ∪ C_{c+2}(n)` over
`Fin (c + 2)` of alphabet size `q = c + 2` (`Construction 5`). -/
def barcucciCode (c n : ℕ) : Finset (List (Fin (c + 2))) :=
  barcucciCodeA c n ∪ barcucciCodeB c n ∪ barcucciCodeC c n

lemma barcucciCode_def (c n : ℕ) :
    barcucciCode c n = barcucciCodeA c n ∪ barcucciCodeB c n ∪ barcucciCodeC c n := by rfl

lemma one_ne_zero_fin (c : ℕ) : (1 : Fin (c + 2)) ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

/-- Net Motzkin path height `(count 1) - (count 0)` of a word over `Fin (c + 2)`. -/
def motzkinHeight {c : ℕ} (w : List (Fin (c + 2))) : ℤ :=
  (w.count 1 : ℤ) - (w.count 0 : ℤ)

lemma motzkinHeight_def {c : ℕ} (w : List (Fin (c + 2))) :
    motzkinHeight w = (w.count 1 : ℤ) - (w.count 0 : ℤ) := by rfl

lemma motzkinHeight_append {c : ℕ} (u v : List (Fin (c + 2))) :
    motzkinHeight (u ++ v) = motzkinHeight u + motzkinHeight v := by
  simp only [motzkinHeight, List.count_append, Nat.cast_add]; omega

lemma mem_motzkinWords_iff_height {c n : ℕ} {w : List (Fin (c + 2))} :
    w ∈ motzkinWords c n ↔
      w.length = n ∧ motzkinHeight w = 0 ∧ ∀ i, 0 ≤ motzkinHeight (w.take i) := by
  rw [mem_motzkinWords_iff]; simp only [motzkinHeight]
  exact ⟨fun ⟨hl, hc, hp⟩ ↦ ⟨hl, by omega, fun i ↦ by have := hp i; omega⟩,
    fun ⟨hl, hc, hp⟩ ↦ ⟨hl, by omega, fun i ↦ by have := hp i; omega⟩⟩

lemma motzkinWords_append {c m₁ m₂ : ℕ} {u v : List (Fin (c + 2))}
    (hu : u ∈ motzkinWords c m₁) (hv : v ∈ motzkinWords c m₂) :
    u ++ v ∈ motzkinWords c (m₁ + m₂) := by
  rcases mem_motzkinWords_iff_height.mp hu with ⟨hul, hu0, hup⟩
  rcases mem_motzkinWords_iff_height.mp hv with ⟨hvl, hv0, hvp⟩
  refine mem_motzkinWords_iff_height.mpr ⟨by simp [hul, hvl],
    by rw [motzkinHeight_append, hu0, hv0, add_zero], fun idx ↦ ?_⟩
  by_cases hidx : idx ≤ m₁
  · rw [List.take_append_of_le_length (by omega)]; exact hup idx
  · rw [List.take_append, List.take_of_length_le (by omega), hul,
      motzkinHeight_append, hu0, zero_add]
    exact hvp (idx - m₁)

private lemma motzkinHeight_drop_nonpos_of_mem_motzkinWords {c n : ℕ} {w : List (Fin (c + 2))}
    (hw : w ∈ motzkinWords c n) (i : ℕ) : motzkinHeight (w.drop i) ≤ 0 := by
  rcases mem_motzkinWords_iff_height.mp hw with ⟨_, hw0, hwp⟩
  have hsplit := congrArg motzkinHeight (List.take_append_drop i w)
  rw [motzkinHeight_append, hw0] at hsplit; have := hwp i; omega

lemma mem_motzkinWords_of_mem_elevated {c n : ℕ} {w : List (Fin (c + 2))}
    (hw : w ∈ elevatedMotzkinWords c n) : w ∈ motzkinWords c n := by
  rcases mem_elevatedMotzkinWords_iff.mp hw with ⟨hn, α, hα, rfl⟩
  rcases mem_motzkinWords_iff_height.mp hα with ⟨hαl, hα0, hαp⟩
  have h10 := one_ne_zero_fin c
  have h1 : motzkinHeight ([1] : List (Fin (c + 2))) = 1 := by simp [motzkinHeight, h10]
  have h0 : motzkinHeight ([0] : List (Fin (c + 2))) = -1 := by simp [motzkinHeight, h10.symm]
  refine mem_motzkinWords_iff_height.mpr ⟨by simp [hαl]; omega, ?_, fun i ↦ ?_⟩
  · change motzkinHeight ([1] ++ α ++ [0]) = 0
    rw [motzkinHeight_append, motzkinHeight_append, h1, hα0, h0]; omega
  · cases i with
    | zero => simp [motzkinHeight]
    | succ k =>
      by_cases hk : k ≤ n - 2
      · change 0 ≤ motzkinHeight ([1] ++ (α ++ [0]).take k)
        rw [List.take_append_of_le_length (by omega), motzkinHeight_append, h1]
        have := hαp k; omega
      · rw [List.take_of_length_le (by simp [hαl]; omega)]
        change 0 ≤ motzkinHeight ([1] ++ α ++ [0])
        rw [motzkinHeight_append, motzkinHeight_append, h1, hα0, h0]; omega

lemma motzkinHeight_eq_zero_of_mem_elevatedMotzkinWords {c n : ℕ} {w : List (Fin (c + 2))}
    (hw : w ∈ elevatedMotzkinWords c n) : motzkinHeight w = 0 :=
  (mem_motzkinWords_iff_height.mp (mem_motzkinWords_of_mem_elevated hw)).2.1

lemma motzkinHeight_take_pos_of_mem_elevatedMotzkinWords {c n : ℕ}
    {w : List (Fin (c + 2))} (hw : w ∈ elevatedMotzkinWords c n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) : 0 < motzkinHeight (w.take k) := by
  rcases mem_elevatedMotzkinWords_iff.mp hw with ⟨hn, α, hα, rfl⟩
  have hlen := (mem_motzkinWords_iff.mp hα).1
  cases k with
  | zero => omega
  | succ m =>
    change 0 < motzkinHeight ([1] ++ (α ++ [0]).take m)
    rw [List.take_append_of_le_length (by omega), motzkinHeight_append]
    have h10 := one_ne_zero_fin c
    have h1 : motzkinHeight ([1] : List (Fin (c + 2))) = 1 := by simp [motzkinHeight, h10]
    have hp := (mem_motzkinWords_iff_height.mp hα).2.2 m; omega

lemma barcucciCode_length_eq {c n : ℕ} (hn : 2 ≤ n) {w : List (Fin (c + 2))}
    (hw : w ∈ barcucciCode c n) : w.length = n := by
  simp only [barcucciCode, Finset.mem_union] at hw
  rcases hw with (hwA | hwB) | hwC
  · simp only [barcucciCodeA, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_Ico,
      mem_wordConcat_iff] at hwA
    rcases hwA.1 with ⟨i, ⟨_, hi⟩, α, hα, β, hβ, rfl⟩
    rw [List.length_append, (mem_motzkinWords_iff.mp hα).1, length_of_mem_elevatedMotzkinWords hβ]
    omega
  · simp only [barcucciCodeB, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
      mem_wordConcat_iff] at hwB
    rcases hwB with ⟨i, ⟨_, hi⟩, _, ⟨α, hα, β, hβ, rfl⟩, rfl⟩
    simp only [List.length_cons, List.length_append, (mem_motzkinWords_iff.mp hα).1,
      length_of_mem_elevatedMotzkinWords hβ]; omega
  · simp only [barcucciCodeC, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 1 ≤ n) h),
      Finset.mem_image, Finset.mem_filter] at hwC
    rcases hwC with ⟨γ, ⟨hγ, _⟩, rfl⟩
    simp only [List.length_append, List.length_singleton, (mem_motzkinWords_iff.mp hγ).1]; omega

lemma barcucciCode_suffix_prop {c n k : ℕ} (hn : 2 ≤ n)
    {w : List (Fin (c + 2))} (hw : w ∈ barcucciCode c n) (hk1 : 1 ≤ k) (hkn : k < n) :
    motzkinHeight (w.drop (n - k)) ≤ 0 ∧
      (motzkinHeight (w.drop (n - k)) = 0 →
        ∃ j ≥ (n + 1) / 2, ∃ δ ∈ elevatedMotzkinWords c j, δ <:+ w.drop (n - k)) := by
  simp only [barcucciCode, Finset.mem_union] at hw
  rcases hw with (hwA | hwB) | hwC
  · simp only [barcucciCodeA, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_Ico,
      mem_wordConcat_iff] at hwA
    rcases hwA.1 with ⟨i, ⟨_, hi⟩, α, hα, β, hβ, rfl⟩
    have hα_len : α.length = i := (mem_motzkinWords_iff.mp hα).1
    have hβ_len : β.length = n - i := length_of_mem_elevatedMotzkinWords hβ
    by_cases hsub : n - k ≤ i
    · rw [List.drop_append_of_le_length (by omega), motzkinHeight_append,
        motzkinHeight_eq_zero_of_mem_elevatedMotzkinWords hβ, add_zero]
      exact ⟨motzkinHeight_drop_nonpos_of_mem_motzkinWords hα (n - k),
        fun _ ↦ ⟨n - i, by omega, β, hβ, List.suffix_append _ _⟩⟩
    · have hdrop_eq : (α ++ β).drop (n - k) = β.drop (n - k - i) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hα_len]
      rw [hdrop_eq]
      have hsplit := congrArg motzkinHeight (List.take_append_drop (n - k - i) β)
      rw [motzkinHeight_append, motzkinHeight_eq_zero_of_mem_elevatedMotzkinWords hβ] at hsplit
      have hpos := motzkinHeight_take_pos_of_mem_elevatedMotzkinWords hβ
        (by omega : 1 ≤ n - k - i) (by omega : n - k - i < n - i)
      exact ⟨by omega, fun h0 ↦ absurd h0 (by omega)⟩
  · simp only [barcucciCodeB, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
      mem_wordConcat_iff] at hwB
    rcases hwB with ⟨i, ⟨_, hi⟩, _, ⟨α, hα, β, hβ, rfl⟩, rfl⟩
    have hα_len : α.length = i := (mem_motzkinWords_iff.mp hα).1
    have hβ_len : β.length = n - i - 1 := length_of_mem_elevatedMotzkinWords hβ
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n - k)
    rw [hm, Nat.add_comm 1 m]
    change motzkinHeight ((α ++ β).drop m) ≤ 0 ∧
      (motzkinHeight ((α ++ β).drop m) = 0 →
        ∃ j ≥ (n + 1) / 2, ∃ δ ∈ elevatedMotzkinWords c j, δ <:+ (α ++ β).drop m)
    by_cases hsub : m ≤ i
    · rw [List.drop_append_of_le_length (by omega), motzkinHeight_append,
        motzkinHeight_eq_zero_of_mem_elevatedMotzkinWords hβ, add_zero]
      exact ⟨motzkinHeight_drop_nonpos_of_mem_motzkinWords hα m,
        fun _ ↦ ⟨n - i - 1, by omega, β, hβ, List.suffix_append _ _⟩⟩
    · have hdrop_eq : (α ++ β).drop m = β.drop (m - i) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hα_len]
      rw [hdrop_eq]
      have hsplit := congrArg motzkinHeight (List.take_append_drop (m - i) β)
      rw [motzkinHeight_append, motzkinHeight_eq_zero_of_mem_elevatedMotzkinWords hβ] at hsplit
      have hpos := motzkinHeight_take_pos_of_mem_elevatedMotzkinWords hβ
        (by omega : 1 ≤ m - i) (by omega : m - i < n - i - 1)
      exact ⟨by omega, fun h0 ↦ absurd h0 (by omega)⟩
  · simp only [barcucciCodeC, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 1 ≤ n) h),
      Finset.mem_image, Finset.mem_filter] at hwC
    rcases hwC with ⟨γ, ⟨hγ, _⟩, rfl⟩
    have hγ_len : γ.length = n - 1 := (mem_motzkinWords_iff.mp hγ).1
    rw [List.drop_append_of_le_length (by omega), motzkinHeight_append]
    have hdrop_γ := motzkinHeight_drop_nonpos_of_mem_motzkinWords hγ (n - k)
    have h0 : motzkinHeight ([0] : List (Fin (c + 2))) = -1 := by
      simp [motzkinHeight, (one_ne_zero_fin c).symm]
    exact ⟨by omega, fun h0' ↦ absurd h0' (by omega)⟩

lemma barcucciCode_prefix_prop {c n k : ℕ} (hn : 2 ≤ n)
    {w : List (Fin (c + 2))} (hw : w ∈ barcucciCode c n) (hk1 : 1 ≤ k) (hkn : k < n) :
    0 ≤ motzkinHeight (w.take k) ∧
      (motzkinHeight (w.take k) = 0 →
        ∀ j ≥ (n + 1) / 2, ∀ δ ∈ elevatedMotzkinWords c j, ¬ (δ <:+ w.take k)) := by
  simp only [barcucciCode, Finset.mem_union] at hw
  rcases hw with (hwA | hwB) | hwC
  · simp only [barcucciCodeA, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_Ico,
      mem_wordConcat_iff] at hwA
    rcases hwA with ⟨⟨i, ⟨_, hi⟩, α, hα, β, hβ, rfl⟩, hnot_sub⟩
    rcases mem_motzkinWords_iff_height.mp hα with ⟨hα_len, hα0, hαp⟩
    have hβ_len : β.length = n - i := length_of_mem_elevatedMotzkinWords hβ
    by_cases hki : k ≤ i
    · rw [List.take_append_of_le_length (by omega)]
      refine ⟨hαp k, fun _ j hj δ hδ hsuf ↦ ?_⟩
      have hδ_len := length_of_mem_elevatedMotzkinWords hδ
      have hj_le : j ≤ k := by
        have := hsuf.length_le; rw [hδ_len, List.length_take] at this; omega
      have heq_half : j = n / 2 ∧ k = n / 2 ∧ i = n / 2 ∧ n - i = n / 2 := by omega
      rcases hsuf with ⟨l, hl⟩
      have hll : l.length = 0 := by
        have := congrArg List.length hl
        rw [List.length_append, hδ_len, List.length_take_of_le (by omega)] at this; omega
      rw [List.length_eq_zero_iff.mp hll, List.nil_append,
        List.take_of_length_le (by omega)] at hl
      subst hl
      have hδ' : δ ∈ elevatedMotzkinWords c (n / 2) := heq_half.1 ▸ hδ
      have hβ' : β ∈ elevatedMotzkinWords c (n / 2) := heq_half.2.2.2 ▸ hβ
      exact hnot_sub ⟨δ, hδ', β, hβ', rfl⟩
    · rw [List.take_append, List.take_of_length_le (by omega), hα_len,
        motzkinHeight_append, hα0, zero_add]
      have hpos := motzkinHeight_take_pos_of_mem_elevatedMotzkinWords hβ
        (by omega : 1 ≤ k - i) (by omega : k - i < n - i)
      exact ⟨by omega, fun h0 ↦ absurd h0 (by omega)⟩
  · simp only [barcucciCodeB, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
      mem_wordConcat_iff] at hwB
    rcases hwB with ⟨i, ⟨_, hi⟩, _, ⟨α, hα, β, hβ, rfl⟩, rfl⟩
    cases k with
    | zero => omega
    | succ m =>
      have hpos : 0 < motzkinHeight (((1 : Fin (c + 2)) :: (α ++ β)).take (m + 1)) := by
        change 0 < motzkinHeight ([1] ++ (α ++ β).take m)
        have h10 := one_ne_zero_fin c
        have h1 : motzkinHeight ([1] : List (Fin (c + 2))) = 1 := by simp [motzkinHeight, h10]
        have hαβ := motzkinWords_append hα (mem_motzkinWords_of_mem_elevated hβ)
        have hnonneg := (mem_motzkinWords_iff_height.mp hαβ).2.2 m
        rw [motzkinHeight_append, h1]; omega
      exact ⟨le_of_lt hpos, fun h0 ↦ absurd h0 (ne_of_gt hpos)⟩
  · simp only [barcucciCodeC, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 1 ≤ n) h),
      Finset.mem_image, Finset.mem_filter] at hwC
    rcases hwC with ⟨γ, ⟨hγ, hγ_no⟩, rfl⟩
    rcases mem_motzkinWords_iff_height.mp hγ with ⟨hγ_len, _, hγp⟩
    rw [List.take_append_of_le_length (by omega)]
    refine ⟨hγp k, fun _ j hj δ hδ hsuf ↦ ?_⟩
    have hj_lt : j < n := by
      have := hsuf.length_le
      rw [length_of_mem_elevatedMotzkinWords hδ, List.length_take] at this; omega
    exact hγ_no δ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj, hj_lt⟩, hδ⟩)
      (hsuf.isInfix.trans (List.take_prefix k γ).isInfix)

/-- Construction 5: for `2 ≤ n` and any color count `c : ℕ`
(alphabet size `q = c + 2 ≥ 2`), `barcucciCode c n` is a non-overlapping code of length `n`. -/
theorem isNonOverlappingCode_barcucciCode {c n : ℕ} (hn : 2 ≤ n) :
    IsNonOverlappingCode n (barcucciCode c n) := by
  have hpair : ∀ w₁ ∈ barcucciCode c n, ∀ w₂ ∈ barcucciCode c n, ∀ k ∈ Finset.Ico 1 n,
      w₁.drop (n - k) ≠ w₂.take k := by
    intro w₁ hw₁ w₂ hw₂ k hk heq
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
    rcases barcucciCode_suffix_prop hn hw₁ hk1 hkn with ⟨hsuf_le, hsuf_eq⟩
    rcases barcucciCode_prefix_prop hn hw₂ hk1 hkn with ⟨hpref_ge, hpref_eq⟩
    rw [heq] at hsuf_le hsuf_eq
    have h0 : motzkinHeight (w₂.take k) = 0 := by omega
    rcases hsuf_eq h0 with ⟨j, hj, δ, hδ, hsuf⟩
    exact hpref_eq h0 j hj δ hδ hsuf
  refine ⟨fun w hw ↦ barcucciCode_length_eq hn hw, fun w₁ hw₁ w₂ hw₂ k hk ↦ ?_⟩
  rw [barcucciCode_length_eq hn hw₁] at hk ⊢; rw [barcucciCode_length_eq hn hw₂]
  exact ⟨hpair w₁ hw₁ w₂ hw₂ k hk, hpair w₂ hw₂ w₁ hw₁ k hk⟩

lemma motzkinHeight_singleton {c : ℕ} (a : Fin (c + 2)) :
    motzkinHeight [a] = if a = 1 then 1 else if a = 0 then -1 else 0 := by
  have h10 := one_ne_zero_fin c
  by_cases ha1 : a = 1
  · subst ha1; simp [motzkinHeight, h10]
  · by_cases ha0 : a = 0
    · subst ha0; simp [motzkinHeight, h10.symm]
    · simp [motzkinHeight, ha1, ha0]

lemma replicate_mem_motzkinWords {c : ℕ} {a : Fin (c + 2)}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (m : ℕ) :
    List.replicate m a ∈ motzkinWords c m := by
  refine mem_motzkinWords_iff.mpr ⟨List.length_replicate, ?_, fun i ↦ ?_⟩
  · simp [List.count_replicate, ha0, ha1]
  · simp [List.take_replicate, List.count_replicate, ha0, ha1]

private lemma mem_elevatedMotzkinWords_of_height_pos {c m : ℕ} {w : List (Fin (c + 2))}
    (hm : 2 ≤ m) (hlen : w.length = m) (hw0 : motzkinHeight w = 0)
    (hpos : ∀ t, 1 ≤ t → t < m → 0 < motzkinHeight (w.take t)) :
    w ∈ elevatedMotzkinWords c m := by
  rcases w with _ | ⟨a, w'⟩
  · simp at hlen; omega
  have hw'ne : w' ≠ [] := List.ne_nil_of_length_pos (by simp at hlen; omega)
  set μ := w'.dropLast
  set b := w'.getLast hw'ne
  have hw'_eq : w' = μ ++ [b] := (List.dropLast_append_getLast hw'ne).symm
  have hμ_len : μ.length = m - 2 := by
    simp only [μ, List.length_dropLast, List.length_cons] at hlen ⊢; omega
  have h1 : 0 < motzkinHeight [a] := by simpa using hpos 1 le_rfl (by omega)
  have ha : a = 1 := by
    rw [motzkinHeight_singleton] at h1; split_ifs at h1 <;> first | assumption | omega
  subst ha; rw [hw'_eq] at hw0 hpos ⊢
  have hm1 : 0 < motzkinHeight ([1] ++ μ) := by
    have h := hpos (m - 1) (by omega) (by omega)
    rw [show m - 1 = (m - 2) + 1 by omega, List.take_succ_cons,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at h
    exact h
  have htot : motzkinHeight ([1] ++ μ) + motzkinHeight [b] = 0 := by
    simpa only [List.cons_append, List.nil_append, ← motzkinHeight_append] using hw0
  have hb : b = 0 := by
    have hb_neg : motzkinHeight [b] < 0 := by omega
    rw [motzkinHeight_singleton] at hb_neg; split_ifs at hb_neg <;> first | assumption | omega
  rw [hb] at htot ⊢
  have h1_val : motzkinHeight ([1] : List (Fin (c + 2))) = 1 := by
    rw [motzkinHeight_singleton]; simp
  have h0_val : motzkinHeight ([0] : List (Fin (c + 2))) = -1 := by
    rw [motzkinHeight_singleton]; simp [(one_ne_zero_fin c).symm]
  rw [motzkinHeight_append, h1_val, h0_val] at htot
  refine mem_elevatedMotzkinWords_iff.mpr ⟨hm, μ,
    mem_motzkinWords_iff_height.mpr ⟨hμ_len, by omega, fun s ↦ ?_⟩, rfl⟩
  by_cases hs0 : s = 0
  · subst hs0; simp [motzkinHeight]
  · by_cases hs : s ≤ m - 2
    · have h := hpos (s + 1) (by omega) (by omega)
      rw [List.take_succ_cons, List.take_append_of_le_length (by omega)] at h
      change 0 < motzkinHeight ([1] ++ μ.take s) at h
      rw [motzkinHeight_append, h1_val] at h; omega
    · rw [List.take_of_length_le (by omega)]; omega

lemma motzkin_split_last {c L : ℕ} {v v₀ : List (Fin (c + 2))}
    (hL : 2 ≤ L) (hv : v ∈ motzkinWords c L) (hv_end : v = v₀ ++ [0]) :
    ∃ i, 2 ≤ L - i ∧ v.take i ∈ motzkinWords c i ∧
      v.drop i ∈ elevatedMotzkinWords c (L - i) := by
  rcases mem_motzkinWords_iff_height.mp hv with ⟨hvl, hv0, hvp⟩
  let S := (Finset.Ico 0 L).filter fun i ↦ motzkinHeight (v.take i) = 0
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩,
    by simp [motzkinHeight]⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  set i := S.max' hSne
  rcases Finset.mem_filter.mp (Finset.max'_mem S hSne) with ⟨hi_Ico, hi0⟩
  change motzkinHeight (v.take i) = 0 at hi0
  have hi_lt : i < L := (Finset.mem_Ico.mp hi_Ico).2
  have hv₀_len : v₀.length = L - 1 := by
    have := congrArg List.length hv_end; simp [hvl] at this; omega
  have hL1_pos : motzkinHeight (v.take (L - 1)) = 1 := by
    have h0_val : motzkinHeight ([0] : List (Fin (c + 2))) = -1 := by
      rw [motzkinHeight_singleton]; simp [(one_ne_zero_fin c).symm]
    rw [hv_end, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [hv_end, motzkinHeight_append, h0_val] at hv0; omega
  have hi_ne : i ≠ L - 1 := fun heq ↦ by rw [heq, hL1_pos] at hi0; omega
  have hm2 : 2 ≤ L - i := by omega
  have hα : v.take i ∈ motzkinWords c i :=
    mem_motzkinWords_iff_height.mpr ⟨List.length_take_of_le (by omega), hi0,
      fun t ↦ by rw [List.take_take]; exact hvp _⟩
  have hβ_0 : motzkinHeight (v.drop i) = 0 := by
    have := congrArg motzkinHeight (List.take_append_drop i v)
    rw [motzkinHeight_append, hi0, hv0] at this; omega
  refine ⟨i, hm2, hα, mem_elevatedMotzkinWords_of_height_pos hm2 (by simp [hvl]) hβ_0
    fun t ht1 htm ↦ ?_⟩
  have hne0 : motzkinHeight (v.take (i + t)) ≠ 0 := fun hz ↦ by
    have := Finset.le_max' S (i + t)
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hz⟩)
    omega
  have hge := hvp (i + t)
  have hsum := congrArg motzkinHeight (List.take_add (l := v) (i := i) (j := t))
  rw [motzkinHeight_append, hi0, zero_add] at hsum; omega

lemma motzkin_excursion_of_infix {c L j : ℕ} {μ δ : List (Fin (c + 2))}
    (hμ : μ ∈ motzkinWords c L) (hδ : δ ∈ elevatedMotzkinWords c j) (hinf : δ <:+: μ) :
    ∃ r₁ j₀, j ≤ j₀ ∧ r₁ + j₀ ≤ L ∧ μ.take r₁ ∈ motzkinWords c r₁ ∧
      (μ.drop r₁).take j₀ ∈ elevatedMotzkinWords c j₀ ∧
      μ.take (r₁ + j₀) = μ.take r₁ ++ (μ.drop r₁).take j₀ := by
  rcases mem_motzkinWords_iff_height.mp hμ with ⟨hμl, hμ0, hμp⟩
  have hδl := length_of_mem_elevatedMotzkinWords hδ
  have hj2 : 2 ≤ j := (mem_elevatedMotzkinWords_iff.mp hδ).1
  rcases hinf with ⟨p, s, hps⟩
  have hL_eq : p.length + j + s.length = L := by
    have := congrArg List.length hps; simp [hδl, hμl] at this; omega
  let S₁ := (Finset.Ico 0 (p.length + 1)).filter fun r ↦ motzkinHeight (μ.take r) = 0
  have h0S₁ : 0 ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩,
    by simp [motzkinHeight]⟩
  have hS₁ne : S₁.Nonempty := ⟨0, h0S₁⟩
  set r₁ := S₁.max' hS₁ne
  rcases Finset.mem_filter.mp (Finset.max'_mem S₁ hS₁ne) with ⟨hr₁_Ico, hr₁0⟩
  change motzkinHeight (μ.take r₁) = 0 at hr₁0
  have hr₁_le : r₁ ≤ p.length := by have := (Finset.mem_Ico.mp hr₁_Ico).2; omega
  let S₂ := (Finset.Ico (p.length + j) (L + 1)).filter fun r ↦ motzkinHeight (μ.take r) = 0
  have hLS₂ : L ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
    by rw [List.take_of_length_le (by omega)]; exact hμ0⟩
  have hS₂ne : S₂.Nonempty := ⟨L, hLS₂⟩
  set r₂ := S₂.min' hS₂ne
  rcases Finset.mem_filter.mp (Finset.min'_mem S₂ hS₂ne) with ⟨hr₂_Ico, hr₂0⟩
  change motzkinHeight (μ.take r₂) = 0 at hr₂0
  rcases Finset.mem_Ico.mp hr₂_Ico with ⟨hr₂_ge, hr₂_lt⟩
  set j₀ := r₂ - r₁
  have hp₀ : μ.take r₁ ∈ motzkinWords c r₁ :=
    mem_motzkinWords_iff_height.mpr ⟨List.length_take_of_le (by omega), hr₁0,
      fun t ↦ by rw [List.take_take]; exact hμp _⟩
  have htake_r₂ : μ.take (r₁ + j₀) = μ.take r₁ ++ (μ.drop r₁).take j₀ := List.take_add
  have hr₂_eq : r₁ + j₀ = r₂ := by omega
  have hδ₀_0 : motzkinHeight ((μ.drop r₁).take j₀) = 0 := by
    have := congrArg motzkinHeight htake_r₂
    rw [hr₂_eq, hr₂0, motzkinHeight_append, hr₁0, zero_add] at this; exact this.symm
  have hδ₀ : (μ.drop r₁).take j₀ ∈ elevatedMotzkinWords c j₀ := by
    refine mem_elevatedMotzkinWords_of_height_pos (by omega)
      (List.length_take_of_le (by simp [hμl]; omega)) hδ₀_0 fun t ht1 htj ↦ ?_
    rw [List.take_take, Nat.min_eq_left (by omega)]
    have hsum := congrArg motzkinHeight (List.take_add (l := μ) (i := r₁) (j := t))
    rw [motzkinHeight_append, hr₁0, zero_add] at hsum
    rw [← hsum]
    by_cases hc1 : r₁ + t ≤ p.length
    · have hne : motzkinHeight (μ.take (r₁ + t)) ≠ 0 := fun hz ↦ by
        have := Finset.le_max' S₁ (r₁ + t)
          (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hz⟩)
        omega
      have := hμp (r₁ + t); omega
    · by_cases hc2 : r₁ + t < p.length + j
      · have hpref : μ.take (r₁ + t) = p ++ δ.take (r₁ + t - p.length) := by
          rw [← hps, List.append_assoc, List.take_append,
            List.take_of_length_le (by omega), List.take_append_of_le_length (by omega)]
        rw [hpref, motzkinHeight_append]
        have hp_ge : 0 ≤ motzkinHeight p := by
          have := hμp p.length
          rwa [← hps, List.append_assoc, List.take_left] at this
        have hδ_pos := motzkinHeight_take_pos_of_mem_elevatedMotzkinWords hδ
          (by omega : 1 ≤ r₁ + t - p.length) (by omega : r₁ + t - p.length < j)
        omega
      · have hne : motzkinHeight (μ.take (r₁ + t)) ≠ 0 := fun hz ↦ by
          have := Finset.min'_le S₂ (r₁ + t)
            (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hz⟩)
          omega
        have := hμp (r₁ + t); omega
  exact ⟨r₁, j₀, by omega, by omega, hp₀, hδ₀, htake_r₂⟩

lemma pos_height_drop_motzkin {c n : ℕ} {w γ : List (Fin (c + 2))}
    (hn : 2 ≤ n) (hlen : w.length = n) (hw_end : w = γ ++ [0])
    (hM : 1 ≤ motzkinHeight w) :
    ∃ p, p + 2 ≤ n ∧ w.drop p = (1 : Fin (c + 2)) :: w.drop (p + 1) ∧
      w.drop (p + 1) ∈ motzkinWords c (n - p - 1) ∧
      w.drop (p + 1) = γ.drop (p + 1) ++ [0] := by
  set M := motzkinHeight w
  let S := (Finset.Ico 0 n).filter fun p ↦ motzkinHeight (w.take p) < M
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩,
    by simp [motzkinHeight]; omega⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  set p := S.max' hSne
  rcases Finset.mem_filter.mp (Finset.max'_mem S hSne) with ⟨hp_Ico, hp_ltM⟩
  change motzkinHeight (w.take p) < M at hp_ltM
  have hp_lt_n : p < n := (Finset.mem_Ico.mp hp_Ico).2
  have hγ_len : γ.length = n - 1 := by
    have := congrArg List.length hw_end; simp [hlen] at this; omega
  have hn1_gt : motzkinHeight (w.take (n - 1)) = M + 1 := by
    have h0_val : motzkinHeight ([0] : List (Fin (c + 2))) = -1 := by
      rw [motzkinHeight_singleton]; simp [(one_ne_zero_fin c).symm]
    have htot : M = motzkinHeight γ + motzkinHeight ([0] : List (Fin (c + 2))) := by
      change motzkinHeight w = _; rw [hw_end, motzkinHeight_append]
    rw [hw_end, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    omega
  have hp_ne : p ≠ n - 1 := fun heq ↦ by rw [heq, hn1_gt] at hp_ltM; omega
  have hp2 : p + 2 ≤ n := by omega
  have hp1_geM : M ≤ motzkinHeight (w.take (p + 1)) := by
    by_contra hlt; push Not at hlt
    have := Finset.le_max' S (p + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hlt⟩)
    omega
  have hstep : w.take (p + 1) = w.take p ++ [w[p]'(by omega)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
  have hstep_h := congrArg motzkinHeight hstep
  rw [motzkinHeight_append] at hstep_h
  have hwp_one : w[p]'(by omega) = 1 ∧ motzkinHeight (w.take (p + 1)) = M := by
    have hsing := motzkinHeight_singleton (w[p]'(by omega))
    split_ifs at hsing with h1 h0
    · exact ⟨h1, by omega⟩
    · omega
    · omega
  have hdrop_p : w.drop p = (1 : Fin (c + 2)) :: w.drop (p + 1) := by
    rw [List.drop_eq_getElem_cons (by omega), hwp_one.1]
  have hv_0 : motzkinHeight (w.drop (p + 1)) = 0 := by
    have := congrArg motzkinHeight (List.take_append_drop (p + 1) w)
    rw [motzkinHeight_append, hwp_one.2] at this; change _ = M at this; omega
  have hv_mem : w.drop (p + 1) ∈ motzkinWords c (n - p - 1) := by
    refine mem_motzkinWords_iff_height.mpr ⟨by simp [hlen]; omega, hv_0, fun t ↦ ?_⟩
    by_cases ht : p + 1 + t < n
    · have hge : M ≤ motzkinHeight (w.take (p + 1 + t)) := by
        by_contra hlt; push Not at hlt
        have := Finset.le_max' S (p + 1 + t)
          (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ht⟩, hlt⟩)
        omega
      have hsum := congrArg motzkinHeight (List.take_add (l := w) (i := p + 1) (j := t))
      rw [motzkinHeight_append, hwp_one.2] at hsum; omega
    · rw [List.take_of_length_le (by simp [hlen]; omega), hv_0]
  have hv_end : w.drop (p + 1) = γ.drop (p + 1) ++ [0] := by
    rw [hw_end, List.drop_append_of_le_length (by omega)]
  exact ⟨p, hp2, hdrop_p, hv_mem, hv_end⟩

end MotzkinWordsAndBarcucciNonOverlapping

end Papers.arxiv_2307_12593
