module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Abram, Yining Hu, Shuo Li,
   "Block-counting sequences are not purely morphic", arXiv:2304.14595 (v1),
   https://arxiv.org/abs/2304.14595v1, DOI: https://doi.org/10.1016/j.aam.2024.102673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14595.WindowAlgorithms

import Mathlib.Algebra.Field.ZMod

/-!
# `p`-Block Structure, `(p + 1)`-Power Prefix Bounds, and Multi-Letter Non-Pure Morphicity

Formalizes Section 3 (`\label{sec:morphic}`, lines 1–96) of Antoine Abram, Yining Hu, and Shuo Li,
*"Block-counting sequences are not purely morphic"* (`arXiv:2304.14595v1`), in
`namespace Papers.arxiv_2304_14595`: `wordInit` ($w^\diamond$), `IsType1Block`, `IsType2Block`,
`IsType2BlockIndex`, `isType1Block_or_isType2Block`, `isType2Block_iff_of_pos`, `isType2Block_iff`,
`pow_pred_dvd_length_of_replicate_succ_isSequencePrefix`,
`exists_length_eq_wordOccurrenceCount_append_eq`, `longestPrefixSuffix`,
`longestProperPrefixSuffix`, `exists_length_le_pred_wordOccurrenceCount_mod_ne`,
`not_replicate_succ_isSequencePrefix_of_length_eq_mul_pow`, and `thm1_weak`.

## Source correspondence & errata

- `morphic.tex` (`arXiv:2304.14595v1`, Section 3, lines 1–96).
- Errata: (1) `\label{prop:block}` at $n = 0$ fails for $p = 2, w = [0, 1]$
  (`not_prop_block_type2_iff_zero_zeroOne`), repaired in `isType2Block_iff_of_pos` and
  `isType2Block_iff`; (2) `\label{lem:words-2}` fails for unrestricted prefixes at $p = 2,
  w = [1, 0], a = [1, 0, 1, 0], b = []$ (`not_lem_words2_unrestricted_prefix`), repaired in
  `exists_length_le_pred_wordOccurrenceCount_mod_ne`.
-/

public section

namespace Papers.arxiv_2304_14595

open Computability InfiniteWord TauCeti
/-! ### 1. Truncated Pattern Words `wordInit` and `p`-Block Classification -/
section PBlocks
private lemma suffix_append_singleton_iff {α : Type*} (u v : List α) (a b : α) :
    u ++ [a] <:+ v ++ [b] ↔ u <:+ v ∧ a = b := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨⟨t, htu⟩, hab⟩ ↦ ⟨t, by rw [← htu, hab, List.append_assoc]⟩⟩
  obtain ⟨htu, hab⟩ := List.append_inj'
    (by simpa [List.append_assoc] using ht : (t ++ u) ++ [a] = v ++ [b]) rfl
  exact ⟨⟨t, htu⟩, by simpa using hab⟩
private lemma exists_fin_ne {p : ℕ} (hp : 2 ≤ p) (i : Fin p) : ∃ j : Fin p, j ≠ i :=
  ⟨⟨if i.val = 0 then 1 else 0, by split_ifs <;> omega⟩, fun h ↦ by
    have hv := congrArg Fin.val h; simp only at hv; split_ifs at hv <;> omega⟩

/-- Truncated word `w^\diamond = w[0] ⋯ w[|w| - 2]` obtained by dropping the final symbol of `w`. -/
def wordInit {α : Type*} (w : List α) : List α := w.dropLast
/-- Definitional unfolding of `wordInit`. -/
theorem wordInit_def {α : Type*} (w : List α) : wordInit w = w.dropLast := by rfl
/-- The length of `wordInit w` is `w.length - 1`. -/
@[simp, grind =] theorem length_wordInit {α : Type*} (w : List α) :
    (wordInit w).length = w.length - 1 := by simp [wordInit]
/-- Every nonempty word `w` decomposes as `wordInit w ++ [w.getLast hw]`. -/
@[simp, grind =] theorem wordInit_append_getLast {α : Type*} {w : List α} (hw : w ≠ []) :
    wordInit w ++ [w.getLast hw] = w := by rw [wordInit_def]; exact List.dropLast_append_getLast hw
/-- `wordInit w` is always a prefix of `w`. -/
theorem wordInit_isPrefix {α : Type*} (w : List α) : wordInit w <+: w := List.dropLast_prefix w

/-- A `p`-block `(blockCountMod p w (p * n + i))_{0 ≤ i < p}` is of **type 1** if it is constant. -/
def IsType1Block (p : ℕ) [NeZero p] (w : List (Fin p)) (n : ℕ) : Prop :=
  ∃ t : ZMod p, ∀ i : Fin p, blockCountMod p w (p * n + i.val) = t
/-- Definitional unfolding of `IsType1Block`. -/
theorem isType1Block_def (p : ℕ) [NeZero p] (w : List (Fin p)) (n : ℕ) :
    IsType1Block p w n = ∃ t : ZMod p, ∀ i : Fin p, blockCountMod p w (p * n + i.val) = t := by rfl
/-- Unfolding equivalence for `IsType1Block`. -/
@[simp, grind =] theorem isType1Block_iff {p : ℕ} [NeZero p] {w : List (Fin p)} {n : ℕ} :
    IsType1Block p w n ↔ ∃ t : ZMod p, ∀ i : Fin p, blockCountMod p w (p * n + i.val) = t := by rfl

/-- A `p`-block `(blockCountMod p w (p * n + i))_{0 ≤ i < p}` is of **type 2** if the entry at
`w`'s last letter equals `t + 1` and all other entries equal `t` for some `t : ZMod p`. -/
def IsType2Block (p : ℕ) [NeZero p] (w : List (Fin p)) (n : ℕ) : Prop :=
  ∃ t : ZMod p, ∀ i : Fin p,
    blockCountMod p w (p * n + i.val) = if some i = w.getLast? then t + 1 else t
/-- Definitional unfolding of `IsType2Block`. -/
theorem isType2Block_def (p : ℕ) [NeZero p] (w : List (Fin p)) (n : ℕ) :
    IsType2Block p w n = ∃ t : ZMod p, ∀ i : Fin p,
      blockCountMod p w (p * n + i.val) = if some i = w.getLast? then t + 1 else t := by rfl
/-- Existential unfolding equivalence for `IsType2Block`. -/
@[simp, grind =] theorem isType2Block_iff_exists {p : ℕ} [NeZero p] {w : List (Fin p)} {n : ℕ} :
    IsType2Block p w n ↔ ∃ t : ZMod p, ∀ i : Fin p,
      blockCountMod p w (p * n + i.val) = if some i = w.getLast? then t + 1 else t := by rfl
/-- Characterization of `IsType2Block` for nonempty pattern words `w ≠ []` via `w.getLast hw`. -/
theorem isType2Block_iff_of_ne_nil {p : ℕ} [NeZero p] {w : List (Fin p)} (hw : w ≠ []) {n : ℕ} :
    IsType2Block p w n ↔ ∃ t : ZMod p, ∀ i : Fin p,
      blockCountMod p w (p * n + i.val) = if i = w.getLast hw then t + 1 else t := by
  rw [isType2Block_def, List.getLast?_eq_some_getLast hw]; simp only [Option.some.injEq]

/-- Predicate stating that `i : Fin p` is a distinguishing index of the `n`-th `p`-block. -/
def IsType2BlockIndex (p : ℕ) [NeZero p] (w : List (Fin p)) (n : ℕ) (i : Fin p) : Prop :=
  ∀ j : Fin p, j ≠ i → blockCountMod p w (p * n + i.val) ≠ blockCountMod p w (p * n + j.val)
/-- Definitional unfolding of `IsType2BlockIndex`. -/
theorem isType2BlockIndex_def (p : ℕ) [NeZero p] (w : List (Fin p)) (n : ℕ) (i : Fin p) :
    IsType2BlockIndex p w n i = ∀ j : Fin p, j ≠ i →
      blockCountMod p w (p * n + i.val) ≠ blockCountMod p w (p * n + j.val) := by rfl
/-- Unfolding equivalence for `IsType2BlockIndex`. -/
@[simp, grind =] theorem isType2BlockIndex_iff {p : ℕ} [NeZero p] {w : List (Fin p)} {n : ℕ}
    {i : Fin p} : IsType2BlockIndex p w n i ↔ ∀ j : Fin p, j ≠ i →
      blockCountMod p w (p * n + i.val) ≠ blockCountMod p w (p * n + j.val) := by rfl
/-- For `2 ≤ p` and `w ≠ []`, `w.getLast hw` is a distinguishing index of any type 2 `p`-block. -/
theorem IsType2Block.isType2BlockIndex_getLast {p : ℕ} [NeZero p] (hp : 2 ≤ p) {w : List (Fin p)}
    (hw : w ≠ []) {n : ℕ} (h2 : IsType2Block p w n) :
    IsType2BlockIndex p w n (w.getLast hw) := by
  have : Fact (1 < p) := ⟨by omega⟩
  obtain ⟨t, ht⟩ := (isType2Block_iff_of_ne_nil hw).mp h2
  intro j hj heq; rw [ht (w.getLast hw), ht j] at heq; simp only [hj, ↓reduceIte] at heq
  exact one_ne_zero (by linear_combination heq : (1 : ZMod p) = 0)
/-- For `2 ≤ p` and `w ≠ []`, no `p`-block can simultaneously be of type 1 and type 2. -/
theorem not_isType1Block_and_isType2Block {p : ℕ} [NeZero p] (hp : 2 ≤ p) {w : List (Fin p)}
    (hw : w ≠ []) (n : ℕ) : ¬ (IsType1Block p w n ∧ IsType2Block p w n) := by
  rintro ⟨⟨t, h₁⟩, h₂⟩; obtain ⟨j, hj⟩ := exists_fin_ne hp (w.getLast hw)
  exact h₂.isType2BlockIndex_getLast hp hw j hj ((h₁ _).trans (h₁ j).symm)
/-- For `3 ≤ p` and `w ≠ []`, in any type 2 `p`-block, `i` is a distinguishing index iff
`i = w.getLast hw`. -/
theorem IsType2Block.isType2BlockIndex_iff_eq_getLast {p : ℕ} [NeZero p] (hp : 3 ≤ p)
    {w : List (Fin p)} (hw : w ≠ []) {n : ℕ} (h2 : IsType2Block p w n) (i : Fin p) :
    IsType2BlockIndex p w n i ↔ i = w.getLast hw := by
  refine ⟨fun hi ↦ Classical.byContradiction fun hne ↦ ?_,
    fun h ↦ h ▸ h2.isType2BlockIndex_getLast (by omega) hw⟩
  obtain ⟨t, ht⟩ := (isType2Block_iff_of_ne_nil hw).mp h2; set last : Fin p := w.getLast hw
  let jv : ℕ := if i.val ≠ 0 ∧ last.val ≠ 0 then 0 else if i.val ≠ 1 ∧ last.val ≠ 1 then 1 else 2
  let j : Fin p := ⟨jv, by simp [jv]; split_ifs <;> omega⟩
  have hji : j ≠ i := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [j, jv] at hv; split_ifs at hv <;> omega
  have hjl : j ≠ last := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [j, jv] at hv; split_ifs at hv <;> omega
  exact hi j hji (by rw [ht i, ht j]; simp only [hne, hjl, ↓reduceIte])
/-- For `3 ≤ p` and `w ≠ []`, every type 2 `p`-block has `w.getLast hw` as its unique
distinguishing block index. -/
theorem IsType2Block.existsUnique_isType2BlockIndex {p : ℕ} [NeZero p] (hp : 3 ≤ p)
    {w : List (Fin p)} (hw : w ≠ []) {n : ℕ} (h2 : IsType2Block p w n) :
    ∃! i : Fin p, IsType2BlockIndex p w n i :=
  ⟨w.getLast hw, h2.isType2BlockIndex_getLast (by omega) hw,
    fun i hi ↦ (h2.isType2BlockIndex_iff_eq_getLast hp hw i).mp hi⟩

private lemma blockCountMod_mul_add_eq_ite_getLast {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    {w : List (Fin p)} (hw : w ≠ []) {n : ℕ} (hn : 0 < n) (i : Fin p) :
    blockCountMod p w (p * n + i.val) = blockCountMod p w n +
      if wordInit w <:+ baseExpansion p n ∧ i = w.getLast hw then 1 else 0 := by
  rw [blockCountMod_mul_add_of_pos hp hw hn i]
  have hsuf : (w <:+ baseExpansion p n ++ [i]) ↔
      wordInit w <:+ baseExpansion p n ∧ i = w.getLast hw := by
    conv_lhs => rw [← wordInit_append_getLast hw]
    rw [suffix_append_singleton_iff, eq_comm]
  simp [hsuf]
private lemma isType2Block_of_pos_of_isSuffix {p : ℕ} [NeZero p] (hp : 2 ≤ p) {w : List (Fin p)}
    (hw : w ≠ []) {n : ℕ} (hn : 0 < n) (hsuf : wordInit w <:+ baseExpansion p n) :
    IsType2Block p w n := by
  refine (isType2Block_iff_of_ne_nil hw).mpr ⟨blockCountMod p w n, fun i ↦ ?_⟩
  rw [blockCountMod_mul_add_eq_ite_getLast hp hw hn i]; simp only [hsuf, true_and]
  split_ifs <;> simp
private lemma isType1Block_of_pos_of_not_isSuffix {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    {w : List (Fin p)} (hw : w ≠ []) {n : ℕ} (hn : 0 < n)
    (hnsuf : ¬ (wordInit w <:+ baseExpansion p n)) : IsType1Block p w n :=
  ⟨blockCountMod p w n, fun i ↦ by
    rw [blockCountMod_mul_add_eq_ite_getLast hp hw hn i]; simp [hnsuf]⟩
private lemma isType2Block_zero_of_length_eq_one {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    {w : List (Fin p)} (hw : w ≠ []) (hlen : w.length = 1) : IsType2Block p w 0 := by
  rw [isType2Block_iff_of_ne_nil hw]; set d : Fin p := w.getLast hw
  have hw_eq : w = [d] := by
    simpa [List.eq_nil_of_length_eq_zero (by simp [hlen] : (wordInit w).length = 0), d] using
      (wordInit_append_getLast hw).symm
  refine ⟨0, fun i ↦ ?_⟩
  rw [Nat.mul_zero, Nat.zero_add, blockCountMod_def, blockCount_def, baseExpansion_fin_val hp i,
    wordOccurrenceCount_of_length_eq hw (by simp [hlen])]
  simp only [hw_eq, List.cons.injEq, and_true]; split_ifs <;> simp
private lemma isType1Block_zero_of_two_le_length {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    {w : List (Fin p)} (hlen : 2 ≤ w.length) : IsType1Block p w 0 :=
  ⟨0, fun i ↦ by rw [Nat.mul_zero, Nat.zero_add, blockCountMod_def, blockCount_def,
    baseExpansion_fin_val hp i, wordOccurrenceCount_eq_zero_of_length_lt (by simp; omega),
    Nat.cast_zero]⟩

/-- For `2 ≤ p` and `w ≠ []`, every `p`-block is either of type 1 or of type 2. -/
theorem isType1Block_or_isType2Block {p : ℕ} [NeZero p] (hp : 2 ≤ p) {w : List (Fin p)}
    (hw : w ≠ []) (n : ℕ) : IsType1Block p w n ∨ IsType2Block p w n := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · exact (eq_or_lt_of_le (Nat.succ_le_of_lt (List.length_pos_of_ne_nil hw))).elim
      (fun h1 ↦ Or.inr (isType2Block_zero_of_length_eq_one hp hw h1.symm))
      (fun h2 ↦ Or.inl (isType1Block_zero_of_two_le_length hp h2))
  · exact if hsuf : wordInit w <:+ baseExpansion p n
      then Or.inr (isType2Block_of_pos_of_isSuffix hp hw hn hsuf)
      else Or.inl (isType1Block_of_pos_of_not_isSuffix hp hw hn hsuf)
/-- Counterexample at `n = 0` to the unguarded type-2 suffix equivalence (`p = 2`, `w = [0, 1]`). -/
theorem not_prop_block_type2_iff_zero_zeroOne :
    let w : List (Fin 2) := [0, 1]
    wordInit w <:+ baseExpansion 2 0 ∧ ¬ IsType2Block 2 w 0 :=
  ⟨by simp [wordInit], fun h2 ↦ not_isType1Block_and_isType2Block (by decide) (by decide) 0
    ⟨isType1Block_zero_of_two_le_length (by decide) (by decide), h2⟩⟩
/-- For `2 ≤ p`, `w ≠ []`, and `0 < n`, `IsType2Block p w n ↔ wordInit w <:+ baseExpansion p n`. -/
theorem isType2Block_iff_of_pos {p : ℕ} [NeZero p] (hp : 2 ≤ p) {w : List (Fin p)} (hw : w ≠ [])
    {n : ℕ} (hn : 0 < n) : IsType2Block p w n ↔ wordInit w <:+ baseExpansion p n :=
  ⟨fun h2 ↦ Classical.byContradiction fun hnsuf ↦ not_isType1Block_and_isType2Block hp hw n
      ⟨isType1Block_of_pos_of_not_isSuffix hp hw hn hnsuf, h2⟩,
    isType2Block_of_pos_of_isSuffix hp hw hn⟩
/-- Sharp characterization of type 2 `p`-blocks across all `n : ℕ` for `2 ≤ p` and `w ≠ []`. -/
theorem isType2Block_iff {p : ℕ} [NeZero p] (hp : 2 ≤ p) {w : List (Fin p)} (hw : w ≠ [])
    (n : ℕ) :
    IsType2Block p w n ↔ (n = 0 ∧ w.length = 1) ∨ (0 < n ∧ wordInit w <:+ baseExpansion p n) := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp only [true_and, lt_irrefl, false_and, or_false]
    refine ⟨fun h2 ↦ Classical.byContradiction fun hne1 ↦ ?_,
      isType2Block_zero_of_length_eq_one hp hw⟩
    have := List.length_pos_of_ne_nil hw
    exact not_isType1Block_and_isType2Block hp hw 0
      ⟨isType1Block_zero_of_two_le_length hp (by omega), h2⟩
  · simp only [hn.ne', false_and, hn, true_and, false_or]; exact isType2Block_iff_of_pos hp hw hn
end PBlocks
/-! ### 2. Divisibility of Long `(p + 1)`-Power Prefixes -/
section MultipleBound
private lemma replicate_flatten_index_lt {α : Type*} {c : ℕ} {v : List α} {k j : ℕ} (hk : k < c)
    (hj : j < v.length) : k * v.length + j < ((List.replicate c v).flatten).length := by
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  calc k * v.length + j < (k + 1) * v.length := by rw [Nat.add_one_mul]; omega
    _ ≤ c * v.length := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk)
private lemma getElem_replicate_flatten {α : Type*} {c : ℕ} {v : List α} {k j : ℕ} (hk : k < c)
    (hj : j < v.length) :
    ((List.replicate c v).flatten)[k * v.length + j]'(replicate_flatten_index_lt hk hj) = v[j] := by
  induction c generalizing k with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ c ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    rcases k with _ | k
    · simpa using List.getElem_append_left hj
    · rw [List.getElem_append_right (by rw [Nat.add_one_mul]; omega)]
      simpa [show (k + 1) * v.length + j - v.length = k * v.length + j by
        rw [Nat.add_one_mul]; omega] using ih (Nat.lt_of_succ_lt_succ hk)
private lemma eq_of_replicate_isSequencePrefix {α : Type*} {c : ℕ} {v : List α} {a : ℕ → α}
    (hpref : IsSequencePrefix ((List.replicate c v).flatten) a) {k₁ k₂ j : ℕ} (hk₁ : k₁ < c)
    (hk₂ : k₂ < c) (hj : j < v.length) : a (k₁ * v.length + j) = a (k₂ * v.length + j) :=
  ((hpref.getElem _ (replicate_flatten_index_lt hk₁ hj)).symm.trans
    (getElem_replicate_flatten hk₁ hj)).trans
    ((hpref.getElem _ (replicate_flatten_index_lt hk₂ hj)).symm.trans
      (getElem_replicate_flatten hk₂ hj)).symm

/-- For every prime `p` and finite word `w : List (Fin p)`, if `(List.replicate (p + 1) v).flatten`
is a prefix of `blockCountMod p w` with `2 * p ^ w.length ≤ v.length`, then `p ^ (w.length - 1)`
divides `v.length`. -/
theorem pow_pred_dvd_length_of_replicate_succ_isSequencePrefix {p : ℕ} [Fact p.Prime]
    (w : List (Fin p)) {v : List (ZMod p)}
    (hpref : IsSequencePrefix ((List.replicate (p + 1) v).flatten) (blockCountMod p w))
    (hlen : 2 * p ^ w.length ≤ v.length) : p ^ (w.length - 1) ∣ v.length := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases eq_or_ne w [] with rfl | hw
  · simp
  · let u : List (Fin p) := wordInit w; have hu_len : u.length = w.length - 1 := length_wordInit w
    have hr_lt : wordValue u < p ^ u.length := wordValue_lt_pow p u
    let m : ℕ := 1 * p ^ u.length + wordValue u
    have hm_pos : 0 < m := Nat.add_pos_left (by simp [pow_pos (NeZero.pos p)]) _
    have hm_bound : p * m + p ≤ v.length := by
      have hpow : p * p ^ u.length = p ^ w.length := by
        rw [hu_len, ← pow_succ', Nat.sub_add_cancel (List.length_pos_of_ne_nil hw)]
      calc p * m + p = p * (m + 1) := by ring
        _ ≤ p * (2 * p ^ u.length) := Nat.mul_le_mul_left p (by omega)
        _ = 2 * p ^ w.length := by rw [← mul_left_comm, hpow]
        _ ≤ v.length := hlen
    have hu_suf_m : u <:+ baseExpansion p m := by
      have hbe := baseExpansion_mul_pow_add hp Nat.zero_lt_one hr_lt
      rw [paddedWord_wordValue hp u] at hbe; exact ⟨baseExpansion p 1, hbe.symm⟩
    obtain ⟨t, ht⟩ := (isType2Block_iff_of_ne_nil hw).mp
      ((isType2Block_iff_of_pos hp hw hm_pos).mpr hu_suf_m)
    have hmv_type2 : IsType2Block p w (m + v.length) :=
      (isType2Block_iff_of_ne_nil hw).mpr ⟨t, fun i ↦ by
        have heq := eq_of_replicate_isSequencePrefix hpref (Nat.lt_succ_self p)
          (Nat.zero_lt_succ p) (by have := i.isLt; omega : p * m + i.val < v.length)
        rwa [Nat.zero_mul, Nat.zero_add, show p * v.length + (p * m + i.val) =
          p * (m + v.length) + i.val by ring, ht i] at heq⟩
    obtain ⟨t₂, ht₂⟩ := (isType2Block_iff_of_pos hp hw (by omega)).mp hmv_type2
    have hmv_eq : 1 * p ^ u.length + wordValue u + v.length =
        wordValue t₂ * p ^ u.length + wordValue u := by
      have hv := congrArg wordValue ht₂
      rw [wordValue_append, wordValue_baseExpansion hp] at hv; exact hv.symm
    exact ⟨wordValue t₂ - 1, by rw [← hu_len, mul_comm, Nat.sub_mul, one_mul]; omega⟩
end MultipleBound

/-! ### 3. Word Right-Extension Lemmas and Proper-Prefix Refinement -/

section WordExtensionLemmas
private lemma wordOccurrenceCount_append_replicate_of_ne_getLast {α : Type*} [DecidableEq α]
    {w : List α} (hw : w ≠ []) {x : α} (hx : x ≠ w.getLast hw) (c : List α) (ℓ : ℕ) :
    wordOccurrenceCount w (c ++ List.replicate ℓ x) = wordOccurrenceCount w c := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [List.replicate_succ', ← List.append_assoc, wordOccurrenceCount_append_singleton hw, ih]
    have hnsuf : ¬ (w <:+ (c ++ List.replicate ℓ x) ++ [x]) := by
      rw [← wordInit_append_getLast hw, suffix_append_singleton_iff]; exact fun h ↦ hx h.2.symm
    simp only [hnsuf, ↓reduceIte, Nat.add_zero]
/-- For `2 ≤ p`, any nonempty pattern `w : List (Fin p)`, any two words `a, b : List (Fin p)`, and
any length `ℓ : ℕ`, there exists `u : List (Fin p)` of length `ℓ` preserving
`wordOccurrenceCount w` upon right-appending to both `a` and `b`. -/
theorem exists_length_eq_wordOccurrenceCount_append_eq {p : ℕ} (hp : 2 ≤ p)
    {w : List (Fin p)} (hw : w ≠ []) (a b : List (Fin p)) (ℓ : ℕ) :
    ∃ u : List (Fin p), u.length = ℓ ∧
      wordOccurrenceCount w (a ++ u) = wordOccurrenceCount w a ∧
      wordOccurrenceCount w (b ++ u) = wordOccurrenceCount w b := by
  obtain ⟨x, hx⟩ := exists_fin_ne hp (w.getLast hw)
  exact ⟨List.replicate ℓ x, List.length_replicate,
    wordOccurrenceCount_append_replicate_of_ne_getLast hw hx a ℓ,
    wordOccurrenceCount_append_replicate_of_ne_getLast hw hx b ℓ⟩
/-- Longest suffix of `a` that is simultaneously a prefix of `w`. -/
def longestPrefixSuffix {α : Type*} [DecidableEq α] (w : List α) : List α → List α
  | [] => []
  | c :: rest => if c :: rest <+: w then c :: rest else longestPrefixSuffix w rest
/-- At the empty word, `longestPrefixSuffix w [] = []`. -/
@[simp, grind =] theorem longestPrefixSuffix_nil {α : Type*} [DecidableEq α] (w : List α) :
    longestPrefixSuffix w [] = [] := by rfl
/-- Recursive unfolding of `longestPrefixSuffix` on `c :: rest`. -/
theorem longestPrefixSuffix_cons {α : Type*} [DecidableEq α] (w : List α) (c : α) (rest : List α) :
    longestPrefixSuffix w (c :: rest) =
      if c :: rest <+: w then c :: rest else longestPrefixSuffix w rest := by rfl
/-- `longestPrefixSuffix w a` is always a suffix of `a`. -/
theorem longestPrefixSuffix_isSuffix {α : Type*} [DecidableEq α] (w a : List α) :
    longestPrefixSuffix w a <:+ a := by
  induction a with
  | nil => exact List.suffix_refl []
  | cons c rest ih =>
    rw [longestPrefixSuffix_cons]; split_ifs with h
    · exact List.suffix_refl _
    · exact ih.trans (List.suffix_cons c rest)
/-- `longestPrefixSuffix w a` is always a prefix of `w`. -/
theorem longestPrefixSuffix_isPrefix {α : Type*} [DecidableEq α] (w a : List α) :
    longestPrefixSuffix w a <+: w := by
  induction a with
  | nil => exact List.nil_prefix
  | cons c rest ih => rw [longestPrefixSuffix_cons]; split_ifs with h <;> [exact h; exact ih]
/-- Maximality of `longestPrefixSuffix w a` among suffixes of `a` that are prefixes of `w`. -/
theorem length_le_of_isSuffix_of_isPrefix {α : Type*} [DecidableEq α] {s w a : List α}
    (hs_suf : s <:+ a) (hs_pref : s <+: w) : s.length ≤ (longestPrefixSuffix w a).length := by
  induction a with
  | nil => rw [List.suffix_nil] at hs_suf; simp [hs_suf]
  | cons c rest ih =>
    rw [longestPrefixSuffix_cons]; split_ifs with h
    · exact hs_suf.length_le
    · exact (List.suffix_cons_iff.mp hs_suf).elim (fun hs ↦ False.elim (h (hs ▸ hs_pref))) ih
/-- Longest suffix of `a` that is a prefix of `wordInit w` (proper prefix of `w` when `w ≠ []`). -/
def longestProperPrefixSuffix {α : Type*} [DecidableEq α] (w a : List α) : List α :=
  longestPrefixSuffix (wordInit w) a
/-- Definitional unfolding of `longestProperPrefixSuffix`. -/
theorem longestProperPrefixSuffix_def {α : Type*} [DecidableEq α] (w a : List α) :
    longestProperPrefixSuffix w a = longestPrefixSuffix (wordInit w) a := by rfl
/-- `longestProperPrefixSuffix w a` is a suffix of `a`. -/
theorem longestProperPrefixSuffix_isSuffix {α : Type*} [DecidableEq α] (w a : List α) :
    longestProperPrefixSuffix w a <:+ a := longestPrefixSuffix_isSuffix (wordInit w) a
/-- `longestProperPrefixSuffix w a` is a prefix of `wordInit w`. -/
theorem longestProperPrefixSuffix_isPrefix_wordInit {α : Type*} [DecidableEq α] (w a : List α) :
    longestProperPrefixSuffix w a <+: wordInit w := longestPrefixSuffix_isPrefix (wordInit w) a
/-- `longestProperPrefixSuffix w a` is a prefix of `w`. -/
theorem longestProperPrefixSuffix_isPrefix {α : Type*} [DecidableEq α] (w a : List α) :
    longestProperPrefixSuffix w a <+: w :=
  (longestProperPrefixSuffix_isPrefix_wordInit w a).trans (wordInit_isPrefix w)
/-- The length of `longestProperPrefixSuffix w a` is at most `w.length - 1`. -/
theorem length_longestProperPrefixSuffix_le {α : Type*} [DecidableEq α] (w a : List α) :
    (longestProperPrefixSuffix w a).length ≤ w.length - 1 := by
  simpa using (longestProperPrefixSuffix_isPrefix_wordInit w a).length_le
/-- Counterexample to unrestricted-prefix separation (`p = 2`, `w = [1, 0]`, `a = [1, 0, 1, 0]`). -/
theorem not_lem_words2_unrestricted_prefix :
    let w : List (Fin 2) := [1, 0]; let a : List (Fin 2) := [1, 0, 1, 0]; let b : List (Fin 2) := []
    1 < w.length ∧ longestPrefixSuffix w a ≠ longestPrefixSuffix w b ∧
      ∀ u : List (Fin 2), u.length ≤ w.length - 1 →
        (wordOccurrenceCount w (a ++ u) : ZMod 2) = (wordOccurrenceCount w (b ++ u) : ZMod 2) := by
  refine ⟨by decide, by decide, fun u hu ↦ ?_⟩
  rcases u with _ | ⟨d, _ | ⟨_, _⟩⟩
  · decide
  · fin_cases d <;> decide
  · simp at hu

private lemma eq_of_isPrefix_of_length_eq {α : Type*} {u v z : List α} (hu : u <+: z)
    (hv : v <+: z) (hlen : u.length = v.length) : u = v := by
  obtain ⟨t₁, rfl⟩ := hu; obtain ⟨t₂, ht₂⟩ := hv; exact (List.append_inj ht₂.symm hlen).1
private lemma wordOccurrenceCount_append_eq_of_length_lt_sub_longestProperPrefixSuffix
    {α : Type*} [DecidableEq α] {w x v : List α} (hw : w ≠ [])
    (hv : v.length < w.length - (longestProperPrefixSuffix w x).length) :
    wordOccurrenceCount w (x ++ v) = wordOccurrenceCount w x := by
  have hzero : wordOccurrenceCount w v = 0 := wordOccurrenceCount_eq_zero_of_length_lt (by omega)
  rw [wordOccurrenceCount_append_eq_add hw (by
    intro i hi_ge hi_lt hi_v ⟨t, ht⟩
    let s : List α := w.take (w.length - i); let q : List α := w.drop (w.length - i)
    have hq_len : q.length = (v.take i).length := by
      simp only [q, List.length_drop, List.length_take]; omega
    have hs_suf : s <:+ x := ⟨t, (List.append_inj'
      (by simpa [s, q, List.take_append_drop, List.append_assoc] using ht) hq_len).1⟩
    have hs_pref : s <+: wordInit w := by
      rw [wordInit_def, List.dropLast_eq_take]
      exact (show (w.take (w.length - 1)).take (w.length - i) = s by
        rw [List.take_take, Nat.min_eq_left (by omega)]) ▸ List.take_prefix _ _
    have hs_le := length_le_of_isSuffix_of_isPrefix hs_suf hs_pref
    rw [← longestProperPrefixSuffix_def] at hs_le
    have hs_len : s.length = w.length - i := by simp only [s, List.length_take]; omega
    omega), hzero, Nat.add_zero]
private lemma exists_length_le_pred_wordOccurrenceCount_mod_ne_of_lt {p : ℕ}
    (hp : 2 ≤ p) {w : List (Fin p)} (hw : 1 < w.length) {a b : List (Fin p)}
    (heq_mod : (wordOccurrenceCount w a : ZMod p) = (wordOccurrenceCount w b : ZMod p))
    (hlt : (longestProperPrefixSuffix w b).length < (longestProperPrefixSuffix w a).length) :
    ∃ u : List (Fin p), u.length ≤ w.length - 1 ∧
      (wordOccurrenceCount w (a ++ u) : ZMod p) ≠ (wordOccurrenceCount w (b ++ u) : ZMod p) := by
  have : Fact (1 < p) := ⟨by omega⟩; have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  set aw : List (Fin p) := longestProperPrefixSuffix w a
  have haw_le : aw.length ≤ w.length - 1 := length_longestProperPrefixSuffix_le w a
  set u : List (Fin p) := w.drop aw.length
  have hu_len : u.length = w.length - aw.length := List.length_drop
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have haw_u : aw ++ u = w := by
    obtain ⟨t, ht⟩ := longestProperPrefixSuffix_isPrefix w a
    simpa [u, show w.take aw.length = aw by rw [← ht, List.take_left]] using
      List.take_append_drop aw.length w
  have hb_eq : wordOccurrenceCount w (b ++ u) = wordOccurrenceCount w b :=
    wordOccurrenceCount_append_eq_of_length_lt_sub_longestProperPrefixSuffix hw_ne (by omega)
  have ha_init : wordOccurrenceCount w (a ++ wordInit u) = wordOccurrenceCount w a :=
    wordOccurrenceCount_append_eq_of_length_lt_sub_longestProperPrefixSuffix hw_ne
      (by change (wordInit u).length < w.length - aw.length; rw [length_wordInit, hu_len]; omega)
  have hw_suf_au : w <:+ (a ++ wordInit u) ++ [u.getLast hu_ne] := by
    obtain ⟨t, ht⟩ := longestProperPrefixSuffix_isSuffix w a
    exact ⟨t, by rw [List.append_assoc, wordInit_append_getLast hu_ne, ← haw_u,
      ← List.append_assoc, ht]⟩
  have ha_eq : wordOccurrenceCount w (a ++ u) = wordOccurrenceCount w a + 1 := by
    conv_lhs => rw [← wordInit_append_getLast hu_ne, ← List.append_assoc]
    rw [wordOccurrenceCount_append_singleton hw_ne, ha_init]; simp only [hw_suf_au, ↓reduceIte]
  refine ⟨u, by omega, fun hc ↦ ?_⟩
  rw [ha_eq, hb_eq, Nat.cast_add, Nat.cast_one, heq_mod] at hc
  exact one_ne_zero (by linear_combination hc : (1 : ZMod p) = 0)
/-- Repaired modulo-`p` right-extension separation lemma via `longestProperPrefixSuffix`. -/
theorem exists_length_le_pred_wordOccurrenceCount_mod_ne {p : ℕ} (hp : 2 ≤ p)
    {w : List (Fin p)} (hw : 1 < w.length) {a b : List (Fin p)}
    (hab : longestProperPrefixSuffix w a ≠ longestProperPrefixSuffix w b) :
    ∃ u : List (Fin p), u.length ≤ w.length - 1 ∧
      (wordOccurrenceCount w (a ++ u) : ZMod p) ≠ (wordOccurrenceCount w (b ++ u) : ZMod p) := by
  by_cases h0 : (wordOccurrenceCount w a : ZMod p) = (wordOccurrenceCount w b : ZMod p)
  · rcases lt_or_gt_of_ne (fun hlen ↦ hab (eq_of_isPrefix_of_length_eq
      (longestProperPrefixSuffix_isPrefix_wordInit w a)
      (longestProperPrefixSuffix_isPrefix_wordInit w b) hlen)) with hlt | hgt
    · obtain ⟨u, hu, hne⟩ :=
        exists_length_le_pred_wordOccurrenceCount_mod_ne_of_lt hp hw h0.symm hlt
      exact ⟨u, hu, hne.symm⟩
    · exact exists_length_le_pred_wordOccurrenceCount_mod_ne_of_lt hp hw h0 hgt
  · exact ⟨[], by simp, by simpa using h0⟩
end WordExtensionLemmas
/-! ### 4. Exclusion of `(p + 1)`-Power Prefixes and Multi-Letter Non-Pure Morphicity -/
section PowerPrefixObstruction
private lemma getLast_eq_of_isSuffix {α : Type*} {u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    (hsuf : u <:+ v) : v.getLast hv = u.getLast hu := by
  rw [← wordInit_append_getLast hu, ← wordInit_append_getLast hv,
    suffix_append_singleton_iff] at hsuf; exact hsuf.2.symm
private lemma exists_eq_mul_pow_not_dvd {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 0 < n) :
    ∃ s t : ℕ, 0 < s ∧ ¬ (p ∣ s) ∧ n = s * p ^ t := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hdvd : p ∣ n
    · obtain ⟨q, rfl⟩ := hdvd
      have hq : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
      obtain ⟨s, t, hs, hnd, hq_eq⟩ := ih q ((Nat.lt_mul_iff_one_lt_left hq).mpr (by omega)) hq
      exact ⟨s, t + 1, hs, hnd, by rw [hq_eq, pow_succ']; ring⟩
    · exact ⟨n, 0, hn, hdvd, by simp⟩
private lemma getLast_baseExpansion {m : ℕ} [NeZero m] (hm : 2 ≤ m) (n : ℕ) :
    (baseExpansion m n).getLast (baseExpansion_ne_nil m n) =
      ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩ := by
  set d : Fin m := ⟨n % m, Nat.mod_lt n (NeZero.pos m)⟩; set q : ℕ := n / m
  have hn_eq : m * q + d.val = n := Nat.div_add_mod n m
  rcases eq_or_lt_of_le (Nat.zero_le q) with hq0 | hq_pos
  · simp [show n = d.val by rw [← hn_eq, ← hq0, Nat.mul_zero, Nat.zero_add],
      baseExpansion_fin_val hm d]
  · simp [show baseExpansion m n = baseExpansion m q ++ [d] by
      conv_lhs => rw [← hn_eq]; exact baseExpansion_mul_add_of_pos hm hq_pos d]
private lemma exists_le_prime_getLast_baseExpansion_eq {p : ℕ} [Fact p.Prime] {s : ℕ}
    (hs : ¬ (p ∣ s)) (d : Fin p) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ p ∧
      (baseExpansion p (k * s)).getLast (baseExpansion_ne_nil p (k * s)) = d := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases eq_or_ne d 0 with rfl | hd_ne
  · exact ⟨p, by omega, le_rfl, by rw [getLast_baseExpansion hp (p * s)]; ext; simp⟩
  · have hs_ne : (s : ZMod p) ≠ 0 := fun h ↦ hs ((ZMod.natCast_eq_zero_iff s p).mp h)
    have hd_pos : 0 < d.val := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hd_ne)
    have hd_z : (d.val : ZMod p) ≠ 0 := fun h ↦
      absurd (Nat.le_of_dvd hd_pos ((ZMod.natCast_eq_zero_iff d.val p).mp h)) (by omega)
    let z : ZMod p := (d.val : ZMod p) * (s : ZMod p)⁻¹
    have hz_ne : z ≠ 0 := mul_ne_zero hd_z (inv_ne_zero hs_ne)
    have hk_pos : 1 ≤ z.val := Nat.pos_of_ne_zero fun hk0 ↦ hz_ne (by
      rw [← ZMod.natCast_zmod_val z]; simp [hk0])
    have hval := congrArg ZMod.val (show ((z.val * s : ℕ) : ZMod p) = (d.val : ZMod p) by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hs_ne, mul_one])
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt d.isLt] at hval
    exact ⟨z.val, hk_pos, le_of_lt z.val_lt,
      by rw [getLast_baseExpansion hp (z.val * s)]; ext; exact hval⟩
private lemma not_replicate_succ_isSequencePrefix_two_le_length {p : ℕ} [Fact p.Prime]
    {w : List (Fin p)} (hw : 2 ≤ w.length) {v : List (ZMod p)} {i : ℕ} (hi : p + 1 ≤ i)
    (hlen : v.length = i * p ^ (w.length - 1)) :
    ¬ IsSequencePrefix ((List.replicate (p + 1) v).flatten) (blockCountMod p w) := by
  intro hpref; have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨s, t, hs_pos, hs_ndvd, hi_eq⟩ := exists_eq_mul_pow_not_dvd hp (by omega : 0 < i)
  let r : ℕ := t + (w.length - 1); have hr_ge : w.length - 1 ≤ r := Nat.le_add_left _ _
  have hv_eq : v.length = s * p ^ r := by rw [hlen, hi_eq, mul_assoc, ← pow_add]
  let d₀ : Fin p := w[0]'(by omega); obtain ⟨d₁, hd₁_ne⟩ := exists_fin_ne hp d₀
  obtain ⟨k, hk_lo, hk_hi, hlast_k⟩ := exists_le_prime_getLast_baseExpansion_eq hs_ndvd d₀
  obtain ⟨k', hk'_lo, hk'_hi, hlast_k'⟩ := exists_le_prime_getLast_baseExpansion_eq hs_ndvd d₁
  set Ak : List (Fin p) := baseExpansion p (k * s)
  set Ak' : List (Fin p) := baseExpansion p (k' * s)
  have hAk_ne : Ak ≠ [] := baseExpansion_ne_nil p (k * s)
  have hAk'_ne : Ak' ≠ [] := baseExpansion_ne_nil p (k' * s)
  have hd0_suf : [d₀] <:+ Ak := ⟨wordInit Ak, by rw [← hlast_k, wordInit_append_getLast hAk_ne]⟩
  have hd0_pref : [d₀] <+: wordInit w := by
    rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp [d₀, wordInit] at hw ⊢
  have hlps_ne : longestProperPrefixSuffix w Ak ≠ longestProperPrefixSuffix w Ak' := fun heq ↦ by
    have hz_ne : longestProperPrefixSuffix w Ak ≠ [] := List.ne_nil_of_length_pos (by
      rw [longestProperPrefixSuffix_def]; exact length_le_of_isSuffix_of_isPrefix hd0_suf hd0_pref)
    have h1 := getLast_eq_of_isSuffix hz_ne hAk_ne (longestProperPrefixSuffix_isSuffix w Ak)
    have h2 := getLast_eq_of_isSuffix hz_ne hAk'_ne
      (heq ▸ longestProperPrefixSuffix_isSuffix w Ak')
    exact hd₁_ne (hlast_k'.symm.trans (h2.trans (h1.symm.trans hlast_k)))
  obtain ⟨s₁, hs₁_len, hs₁_ne⟩ :=
    exists_length_le_pred_wordOccurrenceCount_mod_ne hp (by omega) hlps_ne
  obtain ⟨s₂, hs₂_len, hs₂_k, hs₂_k'⟩ :=
    exists_length_eq_wordOccurrenceCount_append_eq hp hw_ne (Ak ++ s₁) (Ak' ++ s₁) (r - s₁.length)
  let u : List (Fin p) := s₁ ++ s₂
  have hu_len : u.length = r := by rw [List.length_append, hs₂_len]; omega
  let j : ℕ := wordValue u; have hj_pow : j < p ^ r := hu_len ▸ wordValue_lt_pow p u
  have hj_lt : j < v.length := hv_eq ▸ lt_of_lt_of_le hj_pow (Nat.le_mul_of_pos_left _ hs_pos)
  have hbe_eval (m : ℕ) (hm_lo : 1 ≤ m) :
      baseExpansion p (m * v.length + j) = baseExpansion p (m * s) ++ u := by
    rw [hv_eq, ← mul_assoc, baseExpansion_mul_pow_add hp (Nat.mul_pos hm_lo hs_pos) hj_pow,
      show paddedWord p r j = u by simpa [j, hu_len] using paddedWord_wordValue hp u]
  have hmod_ne : blockCountMod p w (k * v.length + j) ≠ blockCountMod p w (k' * v.length + j) := by
    rw [blockCountMod_def, blockCountMod_def, blockCount_def, blockCount_def,
      hbe_eval k hk_lo, hbe_eval k' hk'_lo]
    change (wordOccurrenceCount w (Ak ++ (s₁ ++ s₂)) : ZMod p) ≠
      (wordOccurrenceCount w (Ak' ++ (s₁ ++ s₂)) : ZMod p)
    rw [← List.append_assoc, ← List.append_assoc, hs₂_k, hs₂_k']; exact hs₁_ne
  exact hmod_ne (eq_of_replicate_isSequencePrefix hpref (by omega) (by omega) hj_lt)
private lemma blockCountMod_singleton_ne_zero_mul_add {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    {d : Fin p} (hd : d ≠ 0) (n : ℕ) (r : Fin p) :
    blockCountMod p [d] (p * n + r.val) = blockCountMod p [d] n + if r = d then 1 else 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · have hd0 : ([d] : List (Fin p)) ≠ [0] := by simp [hd]
    rw [Nat.mul_zero, Nat.zero_add, blockCountMod_zero (by simp), blockCountMod_def, blockCount_def,
      baseExpansion_fin_val hp r, wordOccurrenceCount_of_length_eq (by simp) (by simp)]
    simp only [hd0, ↓reduceIte, zero_add, List.cons.injEq, and_true]; split_ifs <;> simp
  · rw [blockCountMod_mul_add_eq_ite_getLast hp (by simp) hn r]; simp [wordInit]
private lemma sum_range_mul_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ∑ q ∈ Finset.range b, ∑ r ∈ Finset.range a, f (a * q + r) =
      ∑ m ∈ Finset.range (a * b), f m := by
  induction b with
  | zero => simp
  | succ b ih => rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]
private lemma not_periodic_prefix_singleton_ne_zero {p : ℕ} [Fact p.Prime] {d : Fin p}
    (hd : d ≠ 0) : ∀ L : ℕ, 1 ≤ L →
      ¬ (∀ k ≤ p, ∀ j < L, blockCountMod p [d] (k * L + j) = blockCountMod p [d] j) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro L; induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro hL hper; by_cases hdvd : p ∣ L
    · obtain ⟨L', rfl⟩ := hdvd
      have hL' : 0 < L' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hL
      refine ih L' ((Nat.lt_mul_iff_one_lt_left hL').mpr (by omega)) hL' fun k hk j hj ↦ ?_
      have hstep := hper k hk (p * j) (Nat.mul_lt_mul_of_pos_left hj (by omega))
      rw [show k * (p * L') + p * j = p * (k * L' + j) + (0 : Fin p).val by simp; ring,
        show p * j = p * j + (0 : Fin p).val by simp,
        blockCountMod_singleton_ne_zero_mul_add hp hd,
        blockCountMod_singleton_ne_zero_mul_add hp hd] at hstep
      simpa [hd.symm] using hstep
    · have hsum1 : ∑ m ∈ Finset.range (p * L), blockCountMod p [d] m = (L : ZMod p) := by
        rw [← sum_range_mul_range]
        have hblock (n : ℕ) :
            ∑ r ∈ Finset.range p, blockCountMod p [d] (p * n + r) = (1 : ZMod p) := by
          rw [← Fin.sum_univ_eq_sum_range (fun r ↦ blockCountMod p [d] (p * n + r))]
          simp [blockCountMod_singleton_ne_zero_mul_add hp hd, Finset.sum_add_distrib]
        simp [hblock]
      have hsum2 : ∑ m ∈ Finset.range (p * L), blockCountMod p [d] m = 0 := by
        have hcopy : ∀ k ∈ Finset.range p,
            ∑ j ∈ Finset.range L, blockCountMod p [d] (L * k + j) =
              ∑ j ∈ Finset.range L, blockCountMod p [d] j := fun k hk ↦
          Finset.sum_congr rfl fun j hj ↦
            mul_comm L k ▸ hper k (le_of_lt (Finset.mem_range.mp hk)) j (Finset.mem_range.mp hj)
        rw [mul_comm, ← sum_range_mul_range, Finset.sum_congr rfl hcopy]; simp
      exact hdvd ((ZMod.natCast_eq_zero_iff L p).mp (hsum1.symm.trans hsum2))
private lemma not_periodic_prefix_singleton_zero {p : ℕ} [Fact p.Prime] {L : ℕ} (hL : 1 ≤ L) :
    ¬ (∀ k ≤ p, ∀ j < L, blockCountMod p [0] (k * L + j) = blockCountMod p [0] j) := by
  intro hper; have hp : 2 ≤ p := (Fact.out : p.Prime).two_le; have : Fact (1 < p) := ⟨by omega⟩
  have h1 := hper 1 (by omega) 0 hL; have hp_copy := hper p le_rfl 0 hL
  rw [Nat.one_mul, Nat.add_zero] at h1; rw [Nat.add_zero] at hp_copy
  have hstep := blockCountMod_mul_add_eq_ite_getLast hp
    (by simp : ([(0 : Fin p)] : List (Fin p)) ≠ []) hL (0 : Fin p)
  simp only [Fin.val_zero, Nat.add_zero, wordInit, List.dropLast_singleton, List.nil_suffix,
    List.getLast_singleton, ↓reduceIte, and_self] at hstep
  rw [h1, hp_copy] at hstep; exact one_ne_zero (by linear_combination -hstep : (1 : ZMod p) = 0)
private lemma exists_pow_of_blockCountMod_nil_pred_ne {p : ℕ} [NeZero p] (hp : 2 ≤ p) {m : ℕ}
    (hm : 2 ≤ m) (hne : blockCountMod p [] (m - 1) ≠ blockCountMod p [] m) :
    ∃ r : ℕ, 1 ≤ r ∧ m = p ^ r := by
  have hm1_pos : 0 < m - 1 := by omega
  let r : ℕ := (Nat.digits p (m - 1)).length
  have hr_pos : 1 ≤ r := List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr hm1_pos.ne')
  have hm1_lt : m - 1 < p ^ r := (Nat.digits_length_le_iff hp (m - 1)).mp le_rfl
  have hm1_ge : p ^ (r - 1) ≤ m - 1 := by
    by_contra! hlt
    have hle := (Nat.digits_length_le_iff hp (m - 1)).mpr hlt; change r ≤ r - 1 at hle; omega
  rcases eq_or_lt_of_le (by omega : m ≤ p ^ r) with heq | hlt
  · exact ⟨r, hr_pos, heq⟩
  · have hle : (Nat.digits p m).length ≤ r := (Nat.digits_length_le_iff hp m).mpr hlt
    have hgt : ¬ ((Nat.digits p m).length ≤ r - 1) := by rw [Nat.digits_length_le_iff hp m]; omega
    exact False.elim (hne (by rw [blockCountMod_def, blockCountMod_def, blockCount_def,
      blockCount_def, wordOccurrenceCount_nil, wordOccurrenceCount_nil,
      length_baseExpansion_of_pos hm1_pos, length_baseExpansion_of_pos (by omega),
      show (Nat.digits p m).length = r by omega]))
private lemma baseExpansion_self_eq_one_zero {p : ℕ} [NeZero p] (hp : 2 ≤ p) :
    baseExpansion p p = [1, 0] := by
  have hbe1 : baseExpansion p 1 = [1] := by
    have h := baseExpansion_fin_val hp (1 : Fin p); rwa [Fin.val_one', Nat.mod_eq_of_lt hp] at h
  simpa [hbe1] using baseExpansion_mul_add_of_pos hp Nat.zero_lt_one (0 : Fin p)
private lemma not_periodic_prefix_nil {p : ℕ} [Fact p.Prime] {L : ℕ} (hL : p + 1 ≤ L) :
    ¬ (∀ k ≤ p, ∀ j < L, blockCountMod p [] (k * L + j) = blockCountMod p [] j) := by
  intro hper; have hp : 2 ≤ p := (Fact.out : p.Prime).two_le; have : Fact (1 < p) := ⟨by omega⟩
  have hap_pred : blockCountMod p [] (p - 1) = 1 := by
    simp [blockCountMod_def, blockCount_def, baseExpansion_fin_val hp ⟨p - 1, by omega⟩]
  have hap : blockCountMod p [] p = 2 := by
    rw [blockCountMod_def, blockCount_def, baseExpansion_self_eq_one_zero hp,
      wordOccurrenceCount_nil]; norm_num
  have hcopy (k : ℕ) (hk : k ≤ p) :
      blockCountMod p [] (k * L + p - 1) ≠ blockCountMod p [] (k * L + p) := fun h ↦ by
    have h1 := hper k hk (p - 1) (by omega); have h2 := hper k hk p (by omega)
    rw [show k * L + (p - 1) = k * L + p - 1 by omega] at h1
    have hc := hap_pred.symm.trans (h1.symm.trans (h.trans (h2.trans hap)))
    exact one_ne_zero (by linear_combination -hc : (1 : ZMod p) = 0)
  obtain ⟨r, -, hr_eq⟩ := exists_pow_of_blockCountMod_nil_pred_ne hp (by omega) (hcopy 1 (by omega))
  obtain ⟨s, -, hs_eq⟩ := exists_pow_of_blockCountMod_nil_pred_ne hp (by omega) (hcopy 2 hp)
  rw [Nat.one_mul] at hr_eq
  have hpow_le : p ^ (r + 1) ≤ p ^ s := Nat.pow_le_pow_right (by omega)
    ((Nat.pow_lt_pow_iff_right (by omega : 1 < p)).mp (by omega : p ^ r < p ^ s))
  have hpow_gt : p ^ s < p ^ (r + 1) := calc
    p ^ s = 2 * L + p := hs_eq.symm
    _ < 2 * (L + p) := by omega
    _ = 2 * p ^ r := by rw [hr_eq]
    _ ≤ p * p ^ r := Nat.mul_le_mul_right _ hp
    _ = p ^ (r + 1) := (pow_succ' p r).symm
  omega
/-- For every prime `p` and every finite word `w : List (Fin p)`, `blockCountMod p w` admits no
prefix of the form `(List.replicate (p + 1) v).flatten` whose block length satisfies
`v.length = i * p ^ (w.length - 1)` with `p + 1 ≤ i`. -/
theorem not_replicate_succ_isSequencePrefix_of_length_eq_mul_pow {p : ℕ} [Fact p.Prime]
    (w : List (Fin p)) {v : List (ZMod p)} {i : ℕ} (hi : p + 1 ≤ i)
    (hlen : v.length = i * p ^ (w.length - 1)) :
    ¬ IsSequencePrefix ((List.replicate (p + 1) v).flatten) (blockCountMod p w) := by
  have hper_of (hpref : IsSequencePrefix ((List.replicate (p + 1) v).flatten) (blockCountMod p w)) :
      ∀ k ≤ p, ∀ j < v.length, blockCountMod p w (k * v.length + j) = blockCountMod p w j :=
    fun k hk j hj ↦ by
      simpa using eq_of_replicate_isSequencePrefix hpref (Nat.lt_succ_of_le hk)
        (Nat.zero_lt_succ p) hj
  rcases w with _ | ⟨d, _ | ⟨d₂, rest⟩⟩
  · exact fun hpref ↦ not_periodic_prefix_nil (by simpa [hlen] using hi) (hper_of hpref)
  · have hv_pos : 1 ≤ v.length := by simpa [hlen] using le_trans (by omega : 1 ≤ p + 1) hi
    rcases eq_or_ne d 0 with rfl | hd
    · exact fun hpref ↦ not_periodic_prefix_singleton_zero hv_pos (hper_of hpref)
    · exact fun hpref ↦ not_periodic_prefix_singleton_ne_zero hd v.length hv_pos (hper_of hpref)
  · exact not_replicate_succ_isSequencePrefix_two_le_length (by simp) hi hlen
private lemma flatten_replicate_singleton {α : Type*} (k : ℕ) (a : α) :
    (List.replicate k [a]).flatten = List.replicate k a := by
  induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]
private lemma isSequencePrefix_replicate_zero_of_one_lt_length {p : ℕ} [Fact p.Prime]
    {w : List (Fin p)} (hw_len : 1 < w.length) (hw_ne : w ≠ [1, 0]) :
    IsSequencePrefix ((List.replicate (p + 1) [(0 : ZMod p)]).flatten) (blockCountMod p w) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le; rw [flatten_replicate_singleton]
  refine isSequencePrefix_iff_forall_getElem.mpr fun n hn ↦ ?_
  rw [List.length_replicate] at hn; rw [List.getElem_replicate]; symm
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | hn_eq
  · rw [blockCountMod_def, blockCount_def, show n = (⟨n, hlt⟩ : Fin p).val from rfl,
      baseExpansion_fin_val hp ⟨n, hlt⟩, wordOccurrenceCount_eq_zero_of_length_lt (by simp; omega),
      Nat.cast_zero]
  · rw [hn_eq, blockCountMod_def, blockCount_def, baseExpansion_self_eq_one_zero hp]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hw_len) with hgt2 | heq2
    · rw [wordOccurrenceCount_eq_zero_of_length_lt (by simp; omega), Nat.cast_zero]
    · rw [wordOccurrenceCount_of_length_eq (List.ne_nil_of_length_pos (by omega))
        (by simp [heq2.symm])]; simp [hw_ne.symm]
/-- For every prime `p` and finite pattern word `w : List (Fin p)`, `blockCountMod p w` is
`p`-uniformly morphic, and when `1 < w.length` and `w ≠ [1, 0]` it is not purely morphic. -/
theorem thm1_weak {p : ℕ} [Fact p.Prime] (w : List (Fin p)) :
    IsKUniformlyMorphic p (blockCountMod p w) ∧
      (1 < w.length → w ≠ [1, 0] → ¬ IsPurelyMorphic (blockCountMod p w)) := by
  refine ⟨isKUniformlyMorphic_blockCountMod w, fun hw_len hw_ne hpure ↦ ?_⟩
  have hinit_pref := isSequencePrefix_replicate_zero_of_one_lt_length hw_len hw_ne
  rw [isSequencePrefix_def] at hinit_pref
  let N : ℕ := max (2 * p ^ w.length) ((p + 1) * p ^ (w.length - 1))
  obtain ⟨v, hv_ge, hv_pref⟩ :=
    hpure.exists_length_ge_replicate_flatten_prefix (List.cons_ne_nil _ _) hinit_pref N
  rw [← isSequencePrefix_def] at hv_pref
  obtain ⟨i, hi_eq⟩ := pow_pred_dvd_length_of_replicate_succ_isSequencePrefix w hv_pref
    (le_trans (le_max_left _ _) hv_ge)
  have hv_eq : v.length = i * p ^ (w.length - 1) := by rw [hi_eq, mul_comm]
  have hi_ge : p + 1 ≤ i := (Nat.mul_le_mul_right_iff (pow_pos (NeZero.pos p) _)).mp
    (hv_eq ▸ le_trans (le_max_right _ _) hv_ge)
  exact not_replicate_succ_isSequencePrefix_of_length_eq_mul_pow w hi_ge hv_eq hv_pref
end PowerPrefixObstruction
end Papers.arxiv_2304_14595
