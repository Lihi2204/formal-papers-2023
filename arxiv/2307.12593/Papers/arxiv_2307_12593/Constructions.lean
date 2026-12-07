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
public import Mathlib.Combinatorics.Enumerative.DyckWord

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Classical Constructions of Non-Overlapping Codes

This module formalizes the first four classical families of non-overlapping codes surveyed in
Section 2 (`lines 139–194`) of Stanovnik, Moškon, and Mraz (`arXiv:2307.12593v2`), proved under
standard Lean axioms; Barcucci et al.'s colored Motzkin-word construction (`Construction 5`) is in
`Papers.arxiv_2307_12593.MotzkinWords` and `Papers.arxiv_2307_12593.BarcucciConstruction`.

## Main declarations

- `levenshteinCode`, `isNonOverlappingCode_levenshteinCode`, `levenshteinCode_nonempty`:
  Levenshtein's `q`-ary construction and intended-domain nonemptiness (`Construction 1`).
- `bilottaEvenCode`, `bilottaOddCode`, `isNonOverlappingCode_bilottaEvenCode`,
  `isNonOverlappingCode_bilottaOddCode`, `card_bilottaEvenCode`, `card_bilottaOddCode`: Bilotta
  et al.'s binary Dyck-word constructions and Catalan cardinalities (`Construction 2`).
- `wangCode`, `isNonOverlappingCode_wangCode`: Wang and Wang's alphabet-partition expansion of a
  binary non-overlapping code (`Construction 3`).
- `List.blackburnCode`, `List.isNonOverlappingCode_blackburnCode` (from
  `PaperLib.Combinatorics.Words.NonOverlappingCode`), and `blackburnCode_nonempty`: Blackburn's
  interior-avoiding construction (`Construction 4`).

## Source correspondence

- `main.tex`:
  - Construction 1 (`\label{construction:levenshtein}`, `lines 139–142`) — `levenshteinCode`,
    `isNonOverlappingCode_levenshteinCode`, `levenshteinCode_nonempty`.
  - Construction 2 (`\label{construction:bilotta}`, `lines 158–164`) — `bilottaEvenCode`,
    `bilottaOddCode`, `isNonOverlappingCode_bilottaEvenCode`,
    `isNonOverlappingCode_bilottaOddCode`, `card_bilottaEvenCode`, `card_bilottaOddCode`.
  - Construction 3 (`\label{construction:wang}`, `lines 169–174`) — `wangCode`,
    `isNonOverlappingCode_wangCode`.
  - Construction 4 (`\label{construction:blackburn}`, `lines 186–194`) — `List.blackburnCode`,
    `List.isNonOverlappingCode_blackburnCode`, `blackburnCode_nonempty`.
-/

public section

namespace Papers.arxiv_2307_12593

open List (NonOverlappingWords nonOverlappingWords_def
  nonOverlappingWords_iff_no_proper_prefix_suffix nonOverlappingWords_self_iff_isBifixFree
  IsNonOverlappingCode isNonOverlappingCode_def IsMaximalNonOverlappingCode
  isMaximalNonOverlappingCode_def isMaximalNonOverlappingCode_iff_forall_insert
  IsMaximumNonOverlappingCode wordConcat wordConcat_def mem_wordConcat_iff
  card_wordConcat_of_length_eq wordSetPow wordSetPow_zero wordSetPow_succ
  card_wordSetPow_of_length_eq
  blackburnCode blackburnCode_def mem_blackburnCode_iff isNonOverlappingCode_blackburnCode
  card_blackburnCode_top mapCodeEquiv card_mapCodeEquiv isNonOverlappingCode_mapCodeEquiv_iff)

section LevenshteinConstruction

/-- Levenshtein's `q`-ary code (`Construction 1`): words `s` of length `n` over `Fin q` starting
and ending its prefix `s.take (n - k)` with nonzero letters, ending with `k` zeros, and avoiding
`k` consecutive zeros in `s.take (n - k)`. -/
def levenshteinCode (q n k : ℕ) : Finset (List (Fin q)) :=
  if hq : 0 < q then
    let z : Fin q := ⟨0, hq⟩
    (List.wordsOfLength (Fin q) n).filter fun s ↦
      s[0]? ≠ some z ∧ s[n - 1 - k]? ≠ some z ∧
      (∀ i ∈ Finset.Ico (n - k) n, s[i]? = some z) ∧ ¬ (List.replicate k z <:+: s.take (n - k))
  else ∅

lemma levenshteinCode_def (q n k : ℕ) :
    levenshteinCode q n k =
      if hq : 0 < q then
        let z : Fin q := ⟨0, hq⟩
        (List.wordsOfLength (Fin q) n).filter fun s ↦
          s[0]? ≠ some z ∧ s[n - 1 - k]? ≠ some z ∧
          (∀ i ∈ Finset.Ico (n - k) n, s[i]? = some z) ∧
          ¬ (List.replicate k z <:+: s.take (n - k))
      else ∅ := by rfl

@[simp, grind =] lemma mem_levenshteinCode_iff {q n k : ℕ} (hq : 0 < q) {s : List (Fin q)} :
    s ∈ levenshteinCode q n k ↔
      s.length = n ∧ s[0]? ≠ some ⟨0, hq⟩ ∧ s[n - 1 - k]? ≠ some ⟨0, hq⟩ ∧
      (∀ i, n - k ≤ i → i < n → s[i]? = some ⟨0, hq⟩) ∧
      ¬ (List.replicate k ⟨0, hq⟩ <:+: s.take (n - k)) := by
  simp only [levenshteinCode, hq, ↓reduceDIte, Finset.mem_filter, List.mem_wordsOfLength,
    Finset.mem_Ico, and_imp]

private lemma levenshteinCode_drop_ne_take {q n k m : ℕ}
    (hq : 1 < q) (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (hmn : m < n) {s₁ s₂ : List (Fin q)}
    (hs₁ : s₁ ∈ levenshteinCode q n k) (hs₂ : s₂ ∈ levenshteinCode q n k) :
    s₁.drop (n - m) ≠ s₂.take m := by
  intro heq
  have hq0 : 0 < q := by omega
  let z : Fin q := ⟨0, hq0⟩
  rcases (mem_levenshteinCode_iff hq0).mp hs₁ with ⟨_, _, _, hs₁_zero, _⟩
  rcases (mem_levenshteinCode_iff hq0).mp hs₂ with ⟨_, hs₂_head, hs₂_last, _, hs₂_rep⟩
  by_cases hmk : m ≤ k
  · have hdrop0 : (s₁.drop (n - m))[0]? = some z := by
      rw [List.getElem?_drop, Nat.add_zero]; exact hs₁_zero (n - m) (by omega) (by omega)
    have htake0 : (s₂.take m)[0]? = s₂[0]? := by
      rw [List.getElem?_take, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    rw [heq, htake0] at hdrop0; exact hs₂_head hdrop0
  · by_cases hmnk : m ≤ n - k
    · apply hs₂_rep
      refine ⟨s₂.take (m - k), (s₂.take (n - k)).drop m, ?_⟩
      have hprefix : s₂.take m = s₂.take (m - k) ++ List.replicate k z := by
        refine List.ext_getElem? fun idx ↦ ?_
        by_cases h1 : idx < m - k
        · rw [List.getElem?_take, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
            List.getElem?_append_left (by simp [List.length_take]; omega),
            List.getElem?_take, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
        · by_cases h2 : idx < m
          · have htake_idx : (s₂.take m)[idx]? = some z := by
              rw [← heq, List.getElem?_drop]; exact hs₁_zero (n - m + idx) (by omega) (by omega)
            rw [htake_idx, List.getElem?_append_right (by simp [List.length_take]; omega),
              List.getElem?_replicate, List.length_take, Nat.min_eq_left (by omega),
              ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
          · rw [List.getElem?_take, ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
              List.getElem?_eq_none (by simp [List.length_take, List.length_replicate]; omega)]
      rw [← hprefix]
      have htake_eq : (s₂.take (n - k)).take m = s₂.take m := by
        rw [List.take_take, Nat.min_eq_left hmnk]
      conv_rhs => rw [← List.take_append_drop m (s₂.take (n - k)), htake_eq]
    · have htake_idx : (s₂.take m)[n - 1 - k]? = s₂[n - 1 - k]? := by
        rw [List.getElem?_take, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      have hdrop_idx : (s₁.drop (n - m))[n - 1 - k]? = some z := by
        rw [List.getElem?_drop]; exact hs₁_zero (n - m + (n - 1 - k)) (by omega) (by omega)
      rw [heq, htake_idx] at hdrop_idx; exact hs₂_last hdrop_idx

/-- Construction 1: for `1 < q` and `1 ≤ k`,
`levenshteinCode q n k` is a non-overlapping code of length `n`. -/
theorem isNonOverlappingCode_levenshteinCode {q n k : ℕ} (hq : 1 < q) (hk1 : 1 ≤ k) :
    IsNonOverlappingCode n (levenshteinCode q n k) := by
  have hq0 : 0 < q := by omega
  refine ⟨fun s hs ↦ ((mem_levenshteinCode_iff hq0).mp hs).1, fun s₁ hs₁ s₂ hs₂ m hm ↦ ?_⟩
  rcases Finset.mem_Ico.mp hm with ⟨hm1, hmn⟩
  rw [((mem_levenshteinCode_iff hq0).mp hs₁).1] at hmn ⊢
  rw [((mem_levenshteinCode_iff hq0).mp hs₂).1]
  exact ⟨levenshteinCode_drop_ne_take hq hk1 hm1 hmn hs₁ hs₂,
    levenshteinCode_drop_ne_take hq hk1 hm1 hmn hs₂ hs₁⟩

/-- Intended-domain nonemptiness for Construction 1: for
`1 < q`, `1 < n`, and `1 ≤ k ≤ n - 1`, `levenshteinCode q n k` is nonempty. -/
theorem levenshteinCode_nonempty {q n k : ℕ}
    (hq : 1 < q) (hn : 1 < n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (levenshteinCode q n k).Nonempty := by
  have hq0 : 0 < q := by omega
  let z : Fin q := ⟨0, hq0⟩
  let o : Fin q := ⟨1, hq⟩
  have hne : o ≠ z := by intro h; have := congrArg Fin.val h; simp at this
  refine ⟨List.replicate (n - k) o ++ List.replicate k z, (mem_levenshteinCode_iff hq0).mpr ?_⟩
  refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    exact (Option.some_injective _).ne hne
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    exact (Option.some_injective _).ne hne
  · intro i hi1 hi2
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
      List.getElem?_replicate, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
  · rintro ⟨l₁, l₂, hinf⟩
    have htake : (List.replicate (n - k) o ++ List.replicate k z).take (n - k) =
        List.replicate (n - k) o := by
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    rw [htake] at hinf
    have hz_mem : z ∈ List.replicate (n - k) o := by
      rw [← hinf]
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_replicate.mpr ⟨by omega, rfl⟩))
    exact hne (List.eq_of_mem_replicate hz_mem).symm

end LevenshteinConstruction

section BilottaConstruction

/-- Map `DyckStep.U ↦ 1` and `DyckStep.D ↦ 0` in `Fin 2`. -/
def dyckStepToFin2 : DyckStep → Fin 2
  | .U => 1
  | .D => 0

lemma dyckStepToFin2_injective : Function.Injective dyckStepToFin2 := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Convert a `DyckWord` into a binary word over `Fin 2` via `dyckStepToFin2`. -/
def dyckWordToBinary (d : DyckWord) : List (Fin 2) := d.toList.map dyckStepToFin2

lemma dyckWordToBinary_injective : Function.Injective dyckWordToBinary :=
  fun _ _ h ↦ DyckWord.ext (List.map_injective_iff.mpr dyckStepToFin2_injective h)

@[simp, grind =] lemma length_dyckWordToBinary (d : DyckWord) :
    (dyckWordToBinary d).length = 2 * d.semilength := by
  simp only [dyckWordToBinary, List.length_map, DyckWord.two_mul_semilength_eq_length]

lemma count_zero_dyckWordToBinary (d : DyckWord) :
    (dyckWordToBinary d).count 0 = d.semilength := by
  simpa only [dyckWordToBinary, dyckStepToFin2, DyckWord.semilength_eq_count_D] using
    List.count_map_of_injective d.toList dyckStepToFin2 dyckStepToFin2_injective .D

lemma count_one_dyckWordToBinary (d : DyckWord) :
    (dyckWordToBinary d).count 1 = d.semilength := by
  simpa only [dyckWordToBinary, dyckStepToFin2, DyckWord.semilength] using
    List.count_map_of_injective d.toList dyckStepToFin2 dyckStepToFin2_injective .U

lemma count_zero_take_dyckWordToBinary_le (d : DyckWord) (i : ℕ) :
    ((dyckWordToBinary d).take i).count 0 ≤ ((dyckWordToBinary d).take i).count 1 := by
  have h0 : ((dyckWordToBinary d).take i).count (dyckStepToFin2 .D) =
      (d.toList.take i).count .D := by
    rw [dyckWordToBinary, ← List.map_take]
    exact List.count_map_of_injective _ dyckStepToFin2 dyckStepToFin2_injective .D
  have h1 : ((dyckWordToBinary d).take i).count (dyckStepToFin2 .U) =
      (d.toList.take i).count .U := by
    rw [dyckWordToBinary, ← List.map_take]
    exact List.count_map_of_injective _ dyckStepToFin2 dyckStepToFin2_injective .U
  simpa only [dyckStepToFin2] using h0 ▸ h1 ▸ d.count_D_le_count_U i

lemma count_one_drop_dyckWordToBinary_le (d : DyckWord) (i : ℕ) :
    ((dyckWordToBinary d).drop i).count 1 ≤ ((dyckWordToBinary d).drop i).count 0 := by
  have h0 := congrArg (List.count (0 : Fin 2)) (List.take_append_drop i (dyckWordToBinary d))
  have h1 := congrArg (List.count (1 : Fin 2)) (List.take_append_drop i (dyckWordToBinary d))
  rw [List.count_append, count_zero_dyckWordToBinary] at h0
  rw [List.count_append, count_one_dyckWordToBinary] at h1
  have := count_zero_take_dyckWordToBinary_le d i; omega

/-- Bilotta et al.'s even-length binary non-overlapping code `C_{2n+2} = {1a0 : a ∈ D_n}`
(`Construction 2`). -/
def bilottaEvenCode (n : ℕ) : Finset (List (Fin 2)) :=
  (Finset.univ : Finset { d : DyckWord // d.semilength = n }).image
    fun d ↦ (1 : Fin 2) :: dyckWordToBinary d.1 ++ [0]

/-- Bilotta et al.'s odd-length binary non-overlapping code `C_{2n+1} = {1a : a ∈ D_n}`
(`Construction 2`). -/
def bilottaOddCode (n : ℕ) : Finset (List (Fin 2)) :=
  (Finset.univ : Finset { d : DyckWord // d.semilength = n }).image
    fun d ↦ (1 : Fin 2) :: dyckWordToBinary d.1

lemma mem_bilottaEvenCode_iff {n : ℕ} {c : List (Fin 2)} :
    c ∈ bilottaEvenCode n ↔
      ∃ d : DyckWord, d.semilength = n ∧ (1 : Fin 2) :: dyckWordToBinary d ++ [0] = c := by
  simp only [bilottaEvenCode, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists,
    exists_prop]

lemma mem_bilottaOddCode_iff {n : ℕ} {c : List (Fin 2)} :
    c ∈ bilottaOddCode n ↔
      ∃ d : DyckWord, d.semilength = n ∧ (1 : Fin 2) :: dyckWordToBinary d = c := by
  simp only [bilottaOddCode, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists,
    exists_prop]

/-- Cardinality of `bilottaEvenCode n` equals the `n`-th Catalan number. -/
theorem card_bilottaEvenCode (n : ℕ) : (bilottaEvenCode n).card = catalan n := by
  rw [bilottaEvenCode, Finset.card_image_of_injective, Finset.card_univ,
    DyckWord.card_dyckWord_semilength_eq_catalan]
  intro d₁ d₂ h
  exact Subtype.ext (dyckWordToBinary_injective (List.cons.inj (List.append_cancel_right h)).2)

/-- Cardinality of `bilottaOddCode n` equals the `n`-th Catalan number. -/
theorem card_bilottaOddCode (n : ℕ) : (bilottaOddCode n).card = catalan n := by
  rw [bilottaOddCode, Finset.card_image_of_injective, Finset.card_univ,
    DyckWord.card_dyckWord_semilength_eq_catalan]
  exact fun _ _ h ↦ Subtype.ext (dyckWordToBinary_injective (List.cons.inj h).2)

/-- Construction 2 (`\label{construction:bilotta}`, even length): `bilottaEvenCode n` is a
non-overlapping code of length `2 * n + 2`. -/
theorem isNonOverlappingCode_bilottaEvenCode (n : ℕ) :
    IsNonOverlappingCode (2 * n + 2) (bilottaEvenCode n) := by
  have hlen : ∀ c ∈ bilottaEvenCode n, c.length = 2 * n + 2 := by
    intro c hc; rcases mem_bilottaEvenCode_iff.mp hc with ⟨d, hd, rfl⟩; simp [hd]
  have hpair : ∀ c₁ ∈ bilottaEvenCode n, ∀ c₂ ∈ bilottaEvenCode n, ∀ k ∈ Finset.Ico 1 (2 * n + 2),
      c₁.drop (2 * n + 2 - k) ≠ c₂.take k := by
    intro c₁ hc₁ c₂ hc₂ k hk heq
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    rcases mem_bilottaEvenCode_iff.mp hc₁ with ⟨d₁, hd₁, rfl⟩
    rcases mem_bilottaEvenCode_iff.mp hc₂ with ⟨d₂, hd₂, rfl⟩
    cases k with
    | zero => omega
    | succ m =>
      have hk2' : m + 1 < 2 * n + 2 := hk2
      rw [show 2 * n + 2 - (m + 1) = (2 * n - m) + 1 by omega] at heq
      change (dyckWordToBinary d₁ ++ [0]).drop (2 * n - m) =
        (1 : Fin 2) :: (dyckWordToBinary d₂ ++ [0]).take m at heq
      cases m with
      | zero =>
        rw [Nat.sub_zero, List.drop_append,
          List.drop_eq_nil_of_le (by rw [length_dyckWordToBinary, hd₁]),
          List.nil_append, length_dyckWordToBinary, hd₁, Nat.sub_self, List.drop_zero] at heq
        cases heq
      | succ m' =>
        rw [List.drop_append_of_le_length (by rw [length_dyckWordToBinary, hd₁]; omega),
          List.take_append_of_le_length (by rw [length_dyckWordToBinary, hd₂]; omega)] at heq
        have h0 := congrArg (List.count (0 : Fin 2)) heq
        have h1 := congrArg (List.count (1 : Fin 2)) heq
        have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
        have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
        simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
          ↓reduceIte, beq_iff_eq, h10, h01] at h0 h1
        have := count_one_drop_dyckWordToBinary_le d₁ (2 * n - (m' + 1))
        have := count_zero_take_dyckWordToBinary_le d₂ (m' + 1); omega
  refine ⟨hlen, fun c₁ hc₁ c₂ hc₂ k hk ↦ ?_⟩
  rw [hlen c₁ hc₁] at hk ⊢; rw [hlen c₂ hc₂]
  exact ⟨hpair c₁ hc₁ c₂ hc₂ k hk, hpair c₂ hc₂ c₁ hc₁ k hk⟩

/-- Construction 2 (`\label{construction:bilotta}`, odd length): `bilottaOddCode n` is a
non-overlapping code of length `2 * n + 1`. -/
theorem isNonOverlappingCode_bilottaOddCode (n : ℕ) :
    IsNonOverlappingCode (2 * n + 1) (bilottaOddCode n) := by
  have hlen : ∀ c ∈ bilottaOddCode n, c.length = 2 * n + 1 := by
    intro c hc; rcases mem_bilottaOddCode_iff.mp hc with ⟨d, hd, rfl⟩; simp [hd]
  have hpair : ∀ c₁ ∈ bilottaOddCode n, ∀ c₂ ∈ bilottaOddCode n, ∀ k ∈ Finset.Ico 1 (2 * n + 1),
      c₁.drop (2 * n + 1 - k) ≠ c₂.take k := by
    intro c₁ hc₁ c₂ hc₂ k hk heq
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    rcases mem_bilottaOddCode_iff.mp hc₁ with ⟨d₁, _, rfl⟩
    rcases mem_bilottaOddCode_iff.mp hc₂ with ⟨d₂, _, rfl⟩
    cases k with
    | zero => omega
    | succ m =>
      have hk2' : m + 1 < 2 * n + 1 := hk2
      rw [show 2 * n + 1 - (m + 1) = (2 * n - 1 - m) + 1 by omega] at heq
      change (dyckWordToBinary d₁).drop (2 * n - 1 - m) =
        (1 : Fin 2) :: (dyckWordToBinary d₂).take m at heq
      have h0 := congrArg (List.count (0 : Fin 2)) heq
      have h1 := congrArg (List.count (1 : Fin 2)) heq
      have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
      simp only [List.count_cons, beq_iff_eq, ↓reduceIte, h10] at h0 h1
      have := count_one_drop_dyckWordToBinary_le d₁ (2 * n - 1 - m)
      have := count_zero_take_dyckWordToBinary_le d₂ m; omega
  refine ⟨hlen, fun c₁ hc₁ c₂ hc₂ k hk ↦ ?_⟩
  rw [hlen c₁ hc₁] at hk ⊢; rw [hlen c₂ hc₂]
  exact ⟨hpair c₁ hc₁ c₂ hc₂ k hk, hpair c₂ hc₂ c₁ hc₁ k hk⟩

end BilottaConstruction

section WangConstruction

/-- All words `y` over `α` obtained from a binary word `w` by replacing `0` with elements of `I`
and `1` with elements of `J`. -/
def wangWordImage {α : Type*} [Fintype α] [DecidableEq α]
    (I J : Finset α) (w : List (Fin 2)) : Finset (List α) :=
  (List.wordsOfLength α w.length).filter
    (List.Forall₂ (fun b a ↦ if b = 0 then a ∈ I else a ∈ J) w)

/-- Wang and Wang's alphabet-partition code `Φ(S)` (`Construction 3`). -/
def wangCode {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (List (Fin 2))) (I J : Finset α) : Finset (List α) :=
  S.biUnion (wangWordImage I J)

lemma wangCode_def {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (List (Fin 2))) (I J : Finset α) :
    wangCode S I J = S.biUnion (wangWordImage I J) := by rfl

@[simp, grind =] lemma mem_wangCode_iff {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset (List (Fin 2))} {I J : Finset α} {y : List α} :
    y ∈ wangCode S I J ↔
      ∃ w ∈ S, List.Forall₂ (fun b a ↦ if b = 0 then a ∈ I else a ∈ J) w y := by
  simp only [wangCode, wangWordImage, Finset.mem_biUnion, Finset.mem_filter, List.mem_wordsOfLength]
  exact ⟨fun ⟨w, hw, _, hrel⟩ ↦ ⟨w, hw, hrel⟩,
    fun ⟨w, hw, hrel⟩ ↦ ⟨w, hw, hrel.length_eq.symm, hrel⟩⟩

private lemma forall₂_take {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (k : ℕ) : List.Forall₂ R (l₁.take k) (l₂.take k) := by
  induction h generalizing k with
  | nil => simp
  | cons hr _ ih => cases k with | zero => simp | succ m => exact List.Forall₂.cons hr (ih m)

private lemma forall₂_drop {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (k : ℕ) : List.Forall₂ R (l₁.drop k) (l₂.drop k) := by
  induction h generalizing k with
  | nil => simp
  | cons hr hrest ih =>
    cases k with | zero => exact List.Forall₂.cons hr hrest | succ m => exact ih m

private lemma forall₂_wang_left_eq {α : Type*} {I J : Finset α} (hIJ : Disjoint I J)
    {w₁ w₂ : List (Fin 2)} {y : List α}
    (h₁ : List.Forall₂ (fun b a ↦ if b = 0 then a ∈ I else a ∈ J) w₁ y)
    (h₂ : List.Forall₂ (fun b a ↦ if b = 0 then a ∈ I else a ∈ J) w₂ y) :
    w₁ = w₂ := by
  induction h₁ generalizing w₂ with
  | nil => cases h₂; rfl
  | @cons b₁ a w₁' y' hb₁ _ ih =>
    cases h₂ with
    | @cons b₂ _ w₂' _ hb₂ h₂' =>
      have hb : b₁ = b₂ := by
        fin_cases b₁ <;> fin_cases b₂
        · rfl
        · simp only at hb₁ hb₂; exact absurd hb₂ (Finset.disjoint_left.mp hIJ hb₁)
        · simp only at hb₁ hb₂; exact absurd hb₁ (Finset.disjoint_left.mp hIJ hb₂)
        · rfl
      rw [hb, ih h₂']

/-- Construction 3: if `S` is a binary non-overlapping code of
length `n` and `I, J` are disjoint, then `wangCode S I J` is a non-overlapping code of length `n`.
-/
theorem isNonOverlappingCode_wangCode {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} {S : Finset (List (Fin 2))} {I J : Finset α}
    (hS : IsNonOverlappingCode n S) (hIJ : Disjoint I J) :
    IsNonOverlappingCode n (wangCode S I J) := by
  have hlen : ∀ y ∈ wangCode S I J, y.length = n := by
    intro y hy; rcases mem_wangCode_iff.mp hy with ⟨w, hw, hrel⟩
    exact hrel.length_eq.symm.trans (hS.1 w hw)
  have hpair : ∀ y₁ ∈ wangCode S I J, ∀ y₂ ∈ wangCode S I J, ∀ k ∈ Finset.Ico 1 n,
      y₁.drop (n - k) ≠ y₂.take k := by
    intro y₁ hy₁ y₂ hy₂ k hk heq
    rcases mem_wangCode_iff.mp hy₁ with ⟨w₁, hw₁, hrel₁⟩
    rcases mem_wangCode_iff.mp hy₂ with ⟨w₂, hw₂, hrel₂⟩
    have hdrop1 := forall₂_drop hrel₁ (n - k)
    rw [heq] at hdrop1
    have hw_eq : w₁.drop (n - k) = w₂.take k :=
      forall₂_wang_left_eq hIJ hdrop1 (forall₂_take hrel₂ k)
    have hk' : k ∈ Finset.Ico 1 w₁.length := (hS.1 w₁ hw₁).symm ▸ hk
    have hno := (hS.2 w₁ hw₁ w₂ hw₂ k hk').1
    rw [hS.1 w₁ hw₁] at hno; exact hno hw_eq
  refine ⟨hlen, fun y₁ hy₁ y₂ hy₂ k hk ↦ ?_⟩
  rw [hlen y₁ hy₁] at hk ⊢; rw [hlen y₂ hy₂]
  exact ⟨hpair y₁ hy₁ y₂ hy₂ k hk, hpair y₂ hy₂ y₁ hy₁ k hk⟩

end WangConstruction

section BlackburnNonempty

/-- Intended-domain nonemptiness for Construction 4: when
`1 ≤ k ≤ n - 1`, `I` and `J` are disjoint with `J` nonempty, and `S ⊆ I^k` is nonempty,
`blackburnCode n k J S` is nonempty. -/
theorem blackburnCode_nonempty {α : Type*} [Fintype α] [DecidableEq α]
    {n k : ℕ} {I J : Finset α} {S : Finset (List α)}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (hIJ : Disjoint I J) (hJ : J.Nonempty)
    (hS : ∀ s ∈ S, s.length = k ∧ ∀ a ∈ s, a ∈ I) (hSne : S.Nonempty) :
    (blackburnCode n k J S).Nonempty := by
  rcases hSne with ⟨s₀, hs₀⟩
  rcases hJ with ⟨b, hbJ⟩
  have hs₀_len : s₀.length = k := (hS s₀ hs₀).1
  refine ⟨s₀ ++ List.replicate (n - k) b, mem_blackburnCode_iff.mpr ?_⟩
  have htake : (s₀ ++ List.replicate (n - k) b).take k = s₀ := by rw [← hs₀_len, List.take_left]
  have hdrop : (s₀ ++ List.replicate (n - k) b).drop (k + 1) = List.replicate (n - k - 1) b := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hs₀_len,
      List.drop_replicate]; congr 1; omega
  refine ⟨by simp [hs₀_len]; omega, by rwa [htake], ?_, ?_, ?_⟩
  · rw [List.getElem?_append_right (by omega), hs₀_len, Nat.sub_self, List.getElem?_replicate,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    exact Finset.mem_image_of_mem some hbJ
  · rw [List.getElem?_append_right (by omega), hs₀_len, List.getElem?_replicate,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    exact Finset.mem_image_of_mem some hbJ
  · intro u hu hinf
    rw [hdrop, List.take_replicate] at hinf
    rcases u with _ | ⟨a, u'⟩
    · have := (hS [] hu).1; simp at this; omega
    · have haI : a ∈ I := (hS _ hu).2 a List.mem_cons_self
      have ha_rep : a ∈ List.replicate (min (n - k - 2) (n - k - 1)) b :=
        hinf.subset List.mem_cons_self
      exact Finset.disjoint_left.mp hIJ haI (List.eq_of_mem_replicate ha_rep ▸ hbJ)

end BlackburnNonempty

end Papers.arxiv_2307_12593
