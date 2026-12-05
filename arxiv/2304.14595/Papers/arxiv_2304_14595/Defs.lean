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

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Computability.AutomaticSequence.MorphicWord
public import PaperLib.Computability.AutomaticSequence.RudinShapiro
public import PaperLib.Computability.AutomaticSequence.ThueMorse

import TauCeti.Computability.AutomaticSequence.ReadingDirection
import TauCeti.Data.Nat.Digits

/-!
# Block-Counting Sequences, Canonical Base Expansions, and Automaticity

This module develops the foundational radix-word and factor-counting API for block-counting
sequences in `namespace Papers.arxiv_2304_14595`, formalizing the core definitions, introductory
examples, and base-`m` automaticity from Antoine Abram, Yining Hu, and Shuo Li, *"Block-counting
sequences are not purely morphic"* (`arXiv:2304.14595v1`):

1. **Canonical MSB-first base-`m` expansions, numerical word evaluation, and zero-padding**:
   - `baseExpansion`: canonical most-significant-digit-first base-`m` representation
     `[n]_m : List (Fin m)` with `[0]_m = [0]`, nonemptiness, leading-digit nonvanishing for
     `n > 0`, and digit-append laws (`baseExpansion_mul_add_of_pos`, `baseExpansion_mul_pow_add`).
   - `wordValue`: MSB-first numerical evaluation `(w)_m : ℕ` with `cons`/`append` laws, strict
     bound `wordValue w < m ^ w.length`, and left/right inversion with `baseExpansion`.
   - `paddedWord`: fixed-length `k`-digit zero-padded base-`m` representation of `r < m ^ k`,
     round-trip evaluation, and the prefix-interval characterization `isPrefix_paddedWord_iff`.
2. **Factor-occurrence structural lemmas (`InfiniteWord.wordOccurrenceCount`)**:
   - Length-comparison evaluations (`wordOccurrenceCount_eq_zero_of_length_lt`,
     `wordOccurrenceCount_of_length_eq`), one-letter left/right step recurrences
     (`wordOccurrenceCount_append_singleton`, `wordOccurrenceCount_cons`), and exact concatenation
     additivity when no factor crosses the boundary (`wordOccurrenceCount_append_eq_add`).
3. **Block-counting sequences, modular word shift, and sequence prefixes**:
   - `blockCount` ($e_{m;w}$), `blockCountMod` ($a_{m;w}$), `wordShiftMod` ($u^+$), and
     `IsSequencePrefix`, together with base-`m` step recurrences and initial-block evaluations on
     `0 ≤ n < m ^ |w|` for both nonzero-head and zero-head pattern words.
4. **Classical binary bridges and iterative prefix generation**:
   - Agreement of `blockCountMod 2 [1]` with `TauCeti.thueMorse`, iterative word generation
     `thueMorseWordIter` ($w_0 = 0$, $w_{i+1} = w_i w_i^+$), and agreement of
     `blockCountMod 2 [1, 1]` with `TauCeti.rudinShapiro`.
5. **General `m`-automaticity and `p`-uniform morphicity**:
   - `isAutomatic_blockCountMod` and `isKUniformlyMorphic_blockCountMod`: for every base `m ≥ 2`
     and every finite pattern word `w : List (Fin m)`, `blockCountMod m w` is `m`-automatic (and
     hence `p`-uniformly morphic when `m = p` is prime), proved directly via finite-state
     most-significant-digit-first `DFAO`s.

## Main declarations

- `Papers.arxiv_2304_14595.baseExpansion`, `Papers.arxiv_2304_14595.wordValue`,
  `Papers.arxiv_2304_14595.paddedWord`, `Papers.arxiv_2304_14595.baseExpansion_mul_pow_add`,
  `Papers.arxiv_2304_14595.isPrefix_paddedWord_iff`.
- `Papers.arxiv_2304_14595.wordOccurrenceCount_eq_zero_of_length_lt`,
  `Papers.arxiv_2304_14595.wordOccurrenceCount_of_length_eq`,
  `Papers.arxiv_2304_14595.wordOccurrenceCount_append_singleton`,
  `Papers.arxiv_2304_14595.wordOccurrenceCount_cons`,
  `Papers.arxiv_2304_14595.wordOccurrenceCount_append_eq_add`.
- `Papers.arxiv_2304_14595.blockCount`, `Papers.arxiv_2304_14595.blockCountMod`,
  `Papers.arxiv_2304_14595.wordShiftMod`, `Papers.arxiv_2304_14595.IsSequencePrefix`,
  `Papers.arxiv_2304_14595.blockCount_mul_add_of_pos`,
  `Papers.arxiv_2304_14595.blockCount_lt_pow_nonZeroHead`,
  `Papers.arxiv_2304_14595.blockCount_lt_pow_zeroHead`.
- `Papers.arxiv_2304_14595.blockCountMod_two_one_eq_thueMorse`,
  `Papers.arxiv_2304_14595.thueMorseWordIter`,
  `Papers.arxiv_2304_14595.length_thueMorseWordIter`,
  `Papers.arxiv_2304_14595.isSequencePrefix_thueMorseWordIter`,
  `Papers.arxiv_2304_14595.blockCountMod_two_oneOne_eq_rudinShapiro`.
- `Papers.arxiv_2304_14595.isAutomatic_blockCountMod`,
  `Papers.arxiv_2304_14595.isKUniformlyMorphic_blockCountMod`.

## Source correspondence

- `Introduction.tex` (`arXiv:2304.14595v1`, Section 1):
  definitions of $e_{m;w}$, $a_{m;w}$, $w^+$, prefix convergence, Thue–Morse (`a_{2;1}` and
  iterative prefix construction $w_{i+1} = w_i w_i^+$), Rudin–Shapiro (`a_{2;11}`), and
  $m$-automaticity / $p$-uniform morphicity of $a_{m;w}$.
- `Preliminaries.tex` (`arXiv:2304.14595v1`, Section 2):
  MSB-first radix notation $[n]_m$, numerical word evaluation $(w)_m$, zero-padded radix blocks
  $y 0\cdots 0 [r]_m$, prefix-interval equivalence $\alpha_w m^k \le r < \beta_w m^k$, and initial
  length-$m^{|w|}$ block evaluations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_14595

open Computability InfiniteWord TauCeti

/-! ### 1. Canonical MSB-First Base-`m` Expansion, Word Evaluation, and Zero-Padding -/

section BaseExpansion

/-- Canonical most-significant-digit-first base-`m` expansion `[n]_m` of `n : ℕ` as a nonempty
word over `Fin m`, equal to `[0]` at `n = 0` and reversing `Nat.digits m n` for `n > 0`. -/
def baseExpansion (m : ℕ) [NeZero m] (n : ℕ) : List (Fin m) :=
  if n = 0 then [0] else ((Nat.digits m n).reverse).map (Fin.ofNat m)

/-- Definitional unfolding of `baseExpansion`. -/
theorem baseExpansion_def (m : ℕ) [NeZero m] (n : ℕ) :
    baseExpansion m n = if n = 0 then [0] else ((Nat.digits m n).reverse).map (Fin.ofNat m) := by
  rfl

/-- At `n = 0`, the canonical base-`m` expansion is the single-letter zero word `[0]`. -/
@[simp, grind =] theorem baseExpansion_zero (m : ℕ) [NeZero m] : baseExpansion m 0 = [0] := by
  simp [baseExpansion]

/-- For nonzero `n`, `baseExpansion m n` maps `Fin.ofNat m` over `(Nat.digits m n).reverse`. -/
theorem baseExpansion_of_ne_zero {m : ℕ} [NeZero m] {n : ℕ} (hn : n ≠ 0) :
    baseExpansion m n = ((Nat.digits m n).reverse).map (Fin.ofNat m) := by
  simp [baseExpansion, hn]

/-- For positive `n`, `baseExpansion m n` maps `Fin.ofNat m` over `(Nat.digits m n).reverse`. -/
theorem baseExpansion_of_pos {m : ℕ} [NeZero m] {n : ℕ} (hn : 0 < n) :
    baseExpansion m n = ((Nat.digits m n).reverse).map (Fin.ofNat m) :=
  baseExpansion_of_ne_zero hn.ne'

/-- Every canonical base-`m` expansion is nonempty. -/
theorem baseExpansion_ne_nil (m : ℕ) [NeZero m] (n : ℕ) : baseExpansion m n ≠ [] := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [baseExpansion_of_ne_zero hn, Nat.digits_ne_nil_iff_ne_zero.mpr hn]

/-- For positive `n`, the length of `baseExpansion m n` equals `(Nat.digits m n).length`. -/
theorem length_baseExpansion_of_pos {m : ℕ} [NeZero m] {n : ℕ} (hn : 0 < n) :
    (baseExpansion m n).length = (Nat.digits m n).length := by
  simp [baseExpansion_of_pos hn]

/-- For `2 ≤ m` and `0 < n`, the leading digit of `baseExpansion m n` is nonzero. -/
theorem head_baseExpansion_ne_zero {m : ℕ} [NeZero m] (hm : 2 ≤ m) {n : ℕ} (hn : 0 < n) :
    (baseExpansion m n).head (baseExpansion_ne_nil m n) ≠ 0 := by
  have hL : Nat.digits m n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  have hlast_ne : (Nat.digits m n).getLast hL ≠ 0 := Nat.getLast_digit_ne_zero m hn.ne'
  have hlast_lt : (Nat.digits m n).getLast hL < m := Nat.digits_lt_base hm (List.getLast_mem hL)
  have hhead : (baseExpansion m n).head (baseExpansion_ne_nil m n) =
      Fin.ofNat m ((Nat.digits m n).getLast hL) := by
    simp [baseExpansion_of_pos hn, List.head_reverse]
  rw [hhead]; intro hzero
  have hval : (Fin.ofNat m ((Nat.digits m n).getLast hL) : ℕ) = 0 := congrArg Fin.val hzero
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt hlast_lt] at hval
  exact hlast_ne hval

/-- Evaluating `baseExpansion m` at a single digit `d : Fin m` in base `m ≥ 2` yields `[d]`. -/
@[simp, grind =] theorem baseExpansion_fin_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) (d : Fin m) :
    baseExpansion m d.val = [d] := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hd0 : d.val ≠ 0 := Fin.val_ne_zero_iff.mpr hd
    have hdig : Nat.digits m d.val = [d.val] := by
      simpa using Nat.digits_add m hm d.val 0 d.isLt (Or.inl hd0)
    rw [baseExpansion_of_ne_zero hd0, hdig]; simp [Fin.ofNat, Nat.mod_eq_of_lt d.isLt]

/-- Appending a least-significant digit `d : Fin m` to a positive integer `n` in base `m ≥ 2`
appends `d` at the right end of `baseExpansion m n`. -/
theorem baseExpansion_mul_add_of_pos {m : ℕ} [NeZero m] (hm : 2 ≤ m) {n : ℕ} (hn : 0 < n)
    (d : Fin m) : baseExpansion m (m * n + d.val) = baseExpansion m n ++ [d] := by
  have hpos : 0 < m * n + d.val := Nat.add_pos_left (Nat.mul_pos (Nat.zero_lt_of_lt hm) hn) d.val
  have hdig : Nat.digits m (m * n + d.val) = d.val :: Nat.digits m n := by
    rw [add_comm]; exact Nat.digits_add m hm d.val n d.isLt (Or.inr hn.ne')
  rw [baseExpansion_of_pos hpos, baseExpansion_of_pos hn, hdig]
  simp [Fin.ofNat, Nat.mod_eq_of_lt d.isLt]

/-- Numerical base-`m` evaluation `(w)_m = ∑_{i=0}^{|w|-1} w[i] m^{|w|-1-i}` of a finite word
`w : List (Fin m)`, read most significant digit first. -/
def wordValue {m : ℕ} (w : List (Fin m)) : ℕ := w.foldl (fun acc d ↦ acc * m + d.val) 0

/-- Definitional unfolding of `wordValue`. -/
theorem wordValue_def {m : ℕ} (w : List (Fin m)) :
    wordValue w = w.foldl (fun acc d ↦ acc * m + d.val) 0 := by rfl

/-- The empty word evaluates to `0`. -/
@[simp, grind =] theorem wordValue_nil {m : ℕ} : wordValue ([] : List (Fin m)) = 0 := by rfl

private lemma foldl_wordValue_aux {m : ℕ} (acc : ℕ) (w : List (Fin m)) :
    w.foldl (fun a (d : Fin m) ↦ a * m + d.val) acc = acc * m ^ w.length + wordValue w := by
  induction w generalizing acc with
  | nil => simp [wordValue]
  | cons d u ih =>
    have hcons : wordValue (d :: u) = d.val * m ^ u.length + wordValue u := by
      simpa [wordValue] using ih d.val
    rw [List.foldl_cons, ih (acc * m + d.val), hcons, List.length_cons, pow_succ']; ring

/-- Prepending a leading digit `d` adds `d.val * m ^ u.length` to `wordValue u`. -/
@[simp, grind =] theorem wordValue_cons {m : ℕ} (d : Fin m) (u : List (Fin m)) :
    wordValue (d :: u) = d.val * m ^ u.length + wordValue u := by
  simpa [wordValue] using foldl_wordValue_aux d.val u

/-- A single-digit word `[d]` evaluates to `d.val`. -/
@[grind =] theorem wordValue_singleton {m : ℕ} (d : Fin m) : wordValue [d] = d.val := by simp

/-- Concatenation law `(u ++ v)_m = (u)_m * m ^ |v| + (v)_m` for `wordValue`. -/
@[simp, grind =] theorem wordValue_append {m : ℕ} (u v : List (Fin m)) :
    wordValue (u ++ v) = wordValue u * m ^ v.length + wordValue v := by
  rw [wordValue_def, List.foldl_append, ← wordValue_def, foldl_wordValue_aux]

/-- Every word `w : List (Fin m)` evaluates to a natural number strictly below `m ^ w.length`. -/
theorem wordValue_lt_pow (m : ℕ) [NeZero m] (w : List (Fin m)) : wordValue w < m ^ w.length := by
  induction w with
  | nil => exact pow_pos (NeZero.pos m) 0
  | cons d u ih =>
    rw [wordValue_cons, List.length_cons, pow_succ']
    calc d.val * m ^ u.length + wordValue u < d.val * m ^ u.length + m ^ u.length :=
          Nat.add_lt_add_left ih _
      _ = (d.val + 1) * m ^ u.length := by ring
      _ ≤ m * m ^ u.length := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt d.isLt)

private lemma wordValue_eq_ofDigits {m : ℕ} (w : List (Fin m)) :
    wordValue w = Nat.ofDigits m (w.reverse.map Fin.val) := by
  induction w with
  | nil => simp
  | cons d u ih =>
    rw [wordValue_cons, List.reverse_cons, List.map_append, List.map_singleton,
      Nat.ofDigits_append, List.length_map, List.length_reverse, Nat.ofDigits_singleton, ← ih]; ring

private lemma wordValue_replicate_zero {m : ℕ} [NeZero m] (k : ℕ) :
    wordValue (List.replicate k (0 : Fin m)) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

/-- Evaluating `wordValue` on `baseExpansion m n` for `2 ≤ m` recovers `n`. -/
@[simp, grind =] theorem wordValue_baseExpansion {m : ℕ} [NeZero m] (hm : 2 ≤ m) (n : ℕ) :
    wordValue (baseExpansion m n) = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [wordValue_eq_ofDigits, baseExpansion_of_ne_zero hn, ← List.map_reverse,
      List.reverse_reverse, Nat.map_val_map_ofNat_digits hm, Nat.ofDigits_digits]

/-- For `2 ≤ m`, any nonempty word `w : List (Fin m)` with nonzero leading digit is the canonical
base-`m` expansion of its numerical value `wordValue w`. -/
theorem baseExpansion_wordValue {m : ℕ} [NeZero m] (hm : 2 ≤ m) {w : List (Fin m)} (hw : w ≠ [])
    (hhead : w.head hw ≠ 0) : baseExpansion m (wordValue w) = w := by
  cases w with
  | nil => exact False.elim (hw rfl)
  | cons d u =>
    have hd : d ≠ 0 := by simpa using hhead
    have hd_pos : 0 < d.val := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hd)
    have hval_pos : 0 < wordValue (d :: u) := by
      rw [wordValue_cons]
      exact Nat.add_pos_left (Nat.mul_pos hd_pos (pow_pos (NeZero.pos m) u.length)) _
    let L : List ℕ := (d :: u).reverse.map Fin.val
    have hL_lt : ∀ l ∈ L, l < m := fun l hl ↦ by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hl; exact x.isLt
    have hL_last : ∀ h : L ≠ [], L.getLast h ≠ 0 := fun h ↦ by
      have hget : L.getLast h = d.val := by simp [L]
      rw [hget]; exact Fin.val_ne_zero_iff.mpr hd
    have hdig : Nat.digits m (wordValue (d :: u)) = L := by
      rw [wordValue_eq_ofDigits]; exact Nat.digits_ofDigits m hm L hL_lt hL_last
    rw [baseExpansion_of_pos hval_pos, hdig]
    simp only [L, ← List.map_reverse, List.reverse_reverse, List.map_map]
    conv_rhs => rw [← List.map_id (d :: u)]
    exact List.map_congr_left fun x _ ↦ Fin.ext (Nat.mod_eq_of_lt x.isLt)

/-- Fixed-length `k`-digit base-`m` word representing `r` most significant digit first by
left-padding `Nat.digits m r` with `k - (Nat.digits m r).length` leading zeros. -/
def paddedWord (m : ℕ) [NeZero m] (k r : ℕ) : List (Fin m) :=
  List.replicate (k - (Nat.digits m r).length) 0 ++ ((Nat.digits m r).reverse).map (Fin.ofNat m)

/-- Definitional unfolding of `paddedWord`. -/
theorem paddedWord_def (m : ℕ) [NeZero m] (k r : ℕ) : paddedWord m k r =
    List.replicate (k - (Nat.digits m r).length) 0 ++
      ((Nat.digits m r).reverse).map (Fin.ofNat m) := by rfl

/-- At `r = 0`, `paddedWord m k 0` is the word `0^k` of `k` zeros. -/
@[simp, grind =] theorem paddedWord_zero (m : ℕ) [NeZero m] (k : ℕ) :
    paddedWord m k 0 = List.replicate k 0 := by simp [paddedWord]

/-- For `2 ≤ m` and `r < m ^ k`, `paddedWord m k r` has length exactly `k`. -/
theorem length_paddedWord {m : ℕ} [NeZero m] (hm : 2 ≤ m) {k r : ℕ} (hr : r < m ^ k) :
    (paddedWord m k r).length = k := by
  have hle : (Nat.digits m r).length ≤ k := (Nat.digits_length_le_iff hm r).mpr hr
  simp only [paddedWord, List.length_append, List.length_replicate, List.length_map,
    List.length_reverse]; omega

/-- For `2 ≤ m`, the numerical evaluation of `paddedWord m k r` equals `r`. -/
@[simp, grind =] theorem wordValue_paddedWord {m : ℕ} [NeZero m] (hm : 2 ≤ m) (k r : ℕ) :
    wordValue (paddedWord m k r) = r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [wordValue_replicate_zero]
  · rw [paddedWord_def, wordValue_append, wordValue_replicate_zero, zero_mul, zero_add,
      ← baseExpansion_of_ne_zero hr, wordValue_baseExpansion hm]

/-- Every word `w : List (Fin m)` in base `m ≥ 2` is recovered from its length and `wordValue` via
`paddedWord m w.length (wordValue w)`. -/
@[simp, grind =] theorem paddedWord_wordValue {m : ℕ} [NeZero m] (hm : 2 ≤ m) (w : List (Fin m)) :
    paddedWord m w.length (wordValue w) = w := by
  induction w with
  | nil => simp
  | cons d u ih =>
    rcases eq_or_ne d 0 with rfl | hd
    · have hval : wordValue ((0 : Fin m) :: u) = wordValue u := by simp
      have hlen : (Nat.digits m (wordValue u)).length ≤ u.length :=
        (Nat.digits_length_le_iff hm (wordValue u)).mpr (wordValue_lt_pow m u)
      have hsub : u.length + 1 - (Nat.digits m (wordValue u)).length =
          (u.length - (Nat.digits m (wordValue u)).length) + 1 := by omega
      rw [List.length_cons, hval, paddedWord_def, hsub, List.replicate_succ, List.cons_append,
        ← paddedWord_def, ih]
    · have hne : d :: u ≠ [] := List.cons_ne_nil d u
      have hbe : baseExpansion m (wordValue (d :: u)) = d :: u :=
        baseExpansion_wordValue hm hne (by simpa using hd)
      have hpos : 0 < wordValue (d :: u) := by
        rw [wordValue_cons]
        exact Nat.add_pos_left (Nat.mul_pos (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hd))
          (pow_pos (NeZero.pos m) u.length)) _
      have hlen : (Nat.digits m (wordValue (d :: u))).length = (d :: u).length := by
        rw [← length_baseExpansion_of_pos hpos, hbe]
      rw [paddedWord_def, hlen, Nat.sub_self, List.replicate_zero, List.nil_append,
        ← baseExpansion_of_pos hpos, hbe]

/-- **Radix block concatenation law**: for `2 ≤ m`, `0 < q`, and `r < m ^ k`, the canonical
base-`m` expansion of `q * m ^ k + r` is `baseExpansion m q ++ paddedWord m k r`. -/
theorem baseExpansion_mul_pow_add {m : ℕ} [NeZero m] (hm : 2 ≤ m) {q k r : ℕ} (hq : 0 < q)
    (hr : r < m ^ k) : baseExpansion m (q * m ^ k + r) = baseExpansion m q ++ paddedWord m k r := by
  have hle : (Nat.digits m r).length ≤ k := (Nat.digits_length_le_iff hm r).mpr hr
  have hpos : 0 < q * m ^ k + r := Nat.add_pos_left (Nat.mul_pos hq (pow_pos (NeZero.pos m) k)) r
  have hdig : Nat.digits m (q * m ^ k + r) =
      Nat.digits m r ++ List.replicate (k - (Nat.digits m r).length) 0 ++ Nat.digits m q := by
    have h := Nat.digits_append_zeroes_append_digits (b := m)
      (k := k - (Nat.digits m r).length) (m := q) (n := r) hm hq
    rw [Nat.add_sub_of_le hle, show r + m ^ k * q = q * m ^ k + r by ring] at h
    exact h.symm
  rw [baseExpansion_of_pos hpos, baseExpansion_of_pos hq, paddedWord_def, hdig]
  simp [List.reverse_append, List.map_append, List.append_assoc]

/-- **Prefix-interval equivalence**: for `2 ≤ m`, `r < m ^ k`, and a word `p : List (Fin m)` of
length `|p| ≤ k`, `p` is a prefix of `paddedWord m k r` if and only if
`(p)_m * m ^ (k - |p|) ≤ r < ((p)_m + 1) * m ^ (k - |p|)`. -/
theorem isPrefix_paddedWord_iff {m : ℕ} [NeZero m] (hm : 2 ≤ m) {k r : ℕ} (hr : r < m ^ k)
    {p : List (Fin m)} (hp : p.length ≤ k) : p <+: paddedWord m k r ↔
      wordValue p * m ^ (k - p.length) ≤ r ∧ r < (wordValue p + 1) * m ^ (k - p.length) := by
  constructor
  · rintro ⟨s, hs⟩
    have hlen_s : s.length = k - p.length := by
      have hlen := congrArg List.length hs
      rw [List.length_append, length_paddedWord hm hr] at hlen; omega
    have hval : r = wordValue p * m ^ (k - p.length) + wordValue s := by
      have hv := congrArg wordValue hs
      rw [wordValue_append, wordValue_paddedWord hm, hlen_s] at hv; exact hv.symm
    have hs_lt : wordValue s < m ^ (k - p.length) := hlen_s ▸ wordValue_lt_pow m s
    refine ⟨by omega, ?_⟩; rw [Nat.add_one_mul]; omega
  · rintro ⟨hlow, hhigh⟩
    let sVal : ℕ := r - wordValue p * m ^ (k - p.length)
    have hsVal_lt : sVal < m ^ (k - p.length) := by rw [Nat.add_one_mul] at hhigh; omega
    let s : List (Fin m) := paddedWord m (k - p.length) sVal
    have hs_len : s.length = k - p.length := length_paddedWord hm hsVal_lt
    have hps_len : (p ++ s).length = k := by rw [List.length_append, hs_len]; omega
    have hps_val : wordValue (p ++ s) = r := by
      rw [wordValue_append, hs_len, wordValue_paddedWord hm]; omega
    refine ⟨s, ?_⟩
    have hpad := paddedWord_wordValue hm (p ++ s)
    rw [hps_len, hps_val] at hpad; exact hpad.symm

end BaseExpansion

/-! ### 2. Factor-Occurrence Structural Lemmas -/

section FactorOccurrences

/-- A pattern `w` cannot occur inside a strictly shorter word `u`. -/
theorem wordOccurrenceCount_eq_zero_of_length_lt {α : Type*} [DecidableEq α] {w u : List α}
    (hlen : u.length < w.length) : InfiniteWord.wordOccurrenceCount w u = 0 := by
  rw [InfiniteWord.wordOccurrenceCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro _ _; omega

/-- When `w ≠ []` and `u.length = w.length`, `w` occurs in `u` once if `u = w` and zero times
otherwise. -/
theorem wordOccurrenceCount_of_length_eq {α : Type*} [DecidableEq α] {w u : List α} (hw : w ≠ [])
    (hlen : u.length = w.length) :
    InfiniteWord.wordOccurrenceCount w u = if u = w then 1 else 0 := by
  have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw
  rw [InfiniteWord.wordOccurrenceCount_def]
  split_ifs with heq
  · subst heq
    have hset : (Finset.range u.length).filter
        (fun i ↦ i + u.length ≤ u.length ∧ (u.drop i).take u.length = u) = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨_, hle, _⟩ ↦ (by omega), fun h ↦ h ▸ ⟨hw_pos, by omega, by simp⟩⟩
    rw [hset, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro i - ⟨hle, hmatch⟩
    obtain rfl : i = 0 := by omega
    simp only [List.drop_zero, ← hlen, List.take_length] at hmatch; exact heq hmatch

/-- Appending a single letter `d` on the right increments `InfiniteWord.wordOccurrenceCount w`
by `1` if `w` is a suffix of `u ++ [d]`, and by `0` otherwise. -/
theorem wordOccurrenceCount_append_singleton {α : Type*} [DecidableEq α] {w : List α}
    (hw : w ≠ []) (u : List α) (d : α) :
    InfiniteWord.wordOccurrenceCount w (u ++ [d]) =
      InfiniteWord.wordOccurrenceCount w u + if w <:+ u ++ [d] then 1 else 0 := by
  have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw
  let S₀ : Finset ℕ := (Finset.range u.length).filter
    fun i ↦ i + w.length ≤ u.length ∧ (u.drop i).take w.length = w
  let S₁ : Finset ℕ := (Finset.range (u ++ [d]).length).filter
    fun i ↦ i + w.length = (u ++ [d]).length ∧ ((u ++ [d]).drop i).take w.length = w
  have hpart : ((Finset.range (u ++ [d]).length).filter
      fun i ↦ i + w.length ≤ (u ++ [d]).length ∧ ((u ++ [d]).drop i).take w.length = w) =
      S₀ ∪ S₁ := by
    ext i
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_range, List.length_append,
      List.length_singleton]
    refine ⟨fun ⟨hi, hle, hmatch⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · left
        have hdrop : ((u ++ [d]).drop i).take w.length = (u.drop i).take w.length := by
          rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp; omega)]
        exact ⟨by omega, by omega, hdrop ▸ hmatch⟩
      · exact Or.inr ⟨hi, heq, hmatch⟩
    · rcases h with ⟨hi, hfit, hmatch⟩ | ⟨hi, heq, hmatch⟩
      · have hdrop : ((u ++ [d]).drop i).take w.length = (u.drop i).take w.length := by
          rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp; omega)]
        exact ⟨by omega, by omega, hdrop.symm ▸ hmatch⟩
      · exact ⟨hi, heq.le, hmatch⟩
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun i hi₀ hi₁ ↦ by
    simp only [S₀, S₁, Finset.mem_filter, List.length_append, List.length_singleton] at hi₀ hi₁
    omega
  have hcard₁ : S₁.card = if w <:+ u ++ [d] then 1 else 0 := by
    split_ifs with hsuf
    · obtain ⟨t, ht⟩ := hsuf
      have ht_len : t.length + w.length = (u ++ [d]).length := by
        simpa using congrArg List.length ht
      have hset : S₁ = {t.length} := by
        ext i; simp only [S₁, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        refine ⟨fun ⟨_, heq, _⟩ ↦ (by omega), ?_⟩
        rintro rfl; refine ⟨by omega, ht_len, ?_⟩; rw [← ht, List.drop_left, List.take_length]
      rw [hset, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro i - ⟨heq, hmatch⟩; apply hsuf; refine ⟨(u ++ [d]).take i, ?_⟩
      have htake : ((u ++ [d]).drop i).take w.length = (u ++ [d]).drop i :=
        List.take_of_length_le (by rw [List.length_drop, ← heq]; omega)
      rw [htake] at hmatch; rw [← hmatch, List.take_append_drop]
  rw [InfiniteWord.wordOccurrenceCount_def, InfiniteWord.wordOccurrenceCount_def, hpart,
    Finset.card_union_of_disjoint hdisj, hcard₁]

private lemma take_drop_reverse {α : Type*} (u : List α) {i k : ℕ} (hle : i + k ≤ u.length) :
    (u.reverse.drop (u.length - (i + k))).take k = ((u.drop i).take k).reverse := by
  have hdecomp : u = u.take i ++ ((u.drop i).take k ++ u.drop (i + k)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hrev : u.reverse =
      (u.drop (i + k)).reverse ++ (((u.drop i).take k).reverse ++ (u.take i).reverse) := by
    simpa only [List.reverse_append, List.append_assoc] using congrArg List.reverse hdecomp
  rw [hrev, List.drop_left' (by simp), List.take_left' (by simp; omega)]

private lemma wordOccurrenceCount_reverse {α : Type*} [DecidableEq α] {w : List α} (hw : w ≠ [])
    (u : List α) :
    InfiniteWord.wordOccurrenceCount w.reverse u.reverse =
      InfiniteWord.wordOccurrenceCount w u := by
  have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw
  rw [InfiniteWord.wordOccurrenceCount_def, InfiniteWord.wordOccurrenceCount_def]
  symm
  refine Finset.card_bij (fun i _ ↦ u.length - (i + w.length)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, List.length_reverse] at hi ⊢
    exact ⟨by omega, by omega, by rw [take_drop_reverse u hi.2.1, hi.2.2]⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, List.length_reverse] at hj
    let i : ℕ := u.length - (j + w.length)
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩, by omega⟩
    have hj_eq : u.reverse.length - (j + w.length) = i := by simp [i]
    have htd := take_drop_reverse u.reverse (i := j) (k := w.length) (by simp; omega)
    rw [List.reverse_reverse, hj_eq, hj.2.2, List.reverse_reverse] at htd; exact htd

/-- Prepending a single letter `d` on the left increments `InfiniteWord.wordOccurrenceCount w`
by `1` if `w` is a prefix of `d :: u`, and by `0` otherwise. -/
theorem wordOccurrenceCount_cons {α : Type*} [DecidableEq α] {w : List α} (hw : w ≠ [])
    (d : α) (u : List α) : InfiniteWord.wordOccurrenceCount w (d :: u) =
      InfiniteWord.wordOccurrenceCount w u + if w <+: d :: u then 1 else 0 := by
  have hw_rev : w.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hw
  rw [← wordOccurrenceCount_reverse hw (d :: u), ← wordOccurrenceCount_reverse hw u,
    List.reverse_cons, wordOccurrenceCount_append_singleton hw_rev u.reverse d,
    ← List.reverse_cons]
  simp only [List.reverse_suffix]

/-- **No-boundary-crossing append additivity**: if `w ≠ []` and `w` is never a suffix of
`u ++ v.take i` for `1 ≤ i < w.length` with `i ≤ v.length`, then occurrences of `w` in `u ++ v`
equal the sum of occurrences in `u` and in `v`. -/
theorem wordOccurrenceCount_append_eq_add {α : Type*} [DecidableEq α] {w u v : List α}
    (hw : w ≠ [])
    (hcross : ∀ i : ℕ, 1 ≤ i → i < w.length → i ≤ v.length → ¬ (w <:+ u ++ v.take i)) :
    InfiniteWord.wordOccurrenceCount w (u ++ v) =
      InfiniteWord.wordOccurrenceCount w u + InfiniteWord.wordOccurrenceCount w v := by
  have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw
  let S_u : Finset ℕ := (Finset.range u.length).filter
    fun j ↦ j + w.length ≤ u.length ∧ (u.drop j).take w.length = w
  let S_v : Finset ℕ := ((Finset.range v.length).filter
    fun k ↦ k + w.length ≤ v.length ∧ (v.drop k).take w.length = w).image (u.length + ·)
  have hpart : ((Finset.range (u ++ v).length).filter
      fun j ↦ j + w.length ≤ (u ++ v).length ∧ ((u ++ v).drop j).take w.length = w) =
      S_u ∪ S_v := by
    ext j
    simp only [S_u, S_v, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
      List.length_append]
    refine ⟨fun ⟨hj, hle, hmatch⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hju : u.length ≤ j
      · refine Or.inr ⟨j - u.length, ⟨by omega, by omega, ?_⟩, by omega⟩
        have hdrop : ((u ++ v).drop j).take w.length = (v.drop (j - u.length)).take w.length := by
          rw [show j = u.length + (j - u.length) by omega, List.drop_append,
            List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]
        exact hdrop ▸ hmatch
      · by_cases hfit : j + w.length ≤ u.length
        · have hdrop : ((u ++ v).drop j).take w.length = (u.drop j).take w.length := by
            rw [List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by simp; omega)]
          exact Or.inl ⟨by omega, hfit, hdrop ▸ hmatch⟩
        · exfalso
          let i : ℕ := j + w.length - u.length
          apply hcross i (by omega) (by omega) (by omega)
          have htake_u : u.take (j + w.length) = u := List.take_of_length_le (by omega)
          rw [show u ++ v.take i = (u ++ v).take (j + w.length) by rw [List.take_append, htake_u]]
          refine ⟨(u ++ v).take j, ?_⟩
          rw [List.take_add (l := u ++ v) (i := j) (j := w.length), hmatch]
    · rcases h with ⟨hj, hfit, hmatch⟩ | ⟨k, ⟨hk, hfit, hmatch⟩, rfl⟩
      · have hdrop : ((u ++ v).drop j).take w.length = (u.drop j).take w.length := by
          rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp; omega)]
        exact ⟨by omega, by omega, hdrop.symm ▸ hmatch⟩
      · have hdrop : ((u ++ v).drop (u.length + k)).take w.length = (v.drop k).take w.length := by
          rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
            Nat.add_sub_cancel_left]
        exact ⟨by omega, by omega, hdrop.symm ▸ hmatch⟩
  have hdisj : Disjoint S_u S_v := Finset.disjoint_left.mpr fun j hju hjv ↦ by
    simp only [S_u, Finset.mem_filter, Finset.mem_range] at hju
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hjv; omega
  have hcard_v : S_v.card = InfiniteWord.wordOccurrenceCount w v := by
    rw [InfiniteWord.wordOccurrenceCount_def]
    exact Finset.card_image_of_injective _ fun _ _ h ↦ Nat.add_left_cancel h
  rw [InfiniteWord.wordOccurrenceCount_def, InfiniteWord.wordOccurrenceCount_def, hpart,
    Finset.card_union_of_disjoint hdisj, hcard_v]

end FactorOccurrences

/-! ### 3. Block-Counting Sequences, Modular Word Shift, and Sequence Prefixes -/

section BlockCounting

/-- Block-counting sequence `e_{m;w}(n)`, counting occurrences of the finite pattern word `w` in
the canonical MSB-first base-`m` expansion `baseExpansion m n`. -/
def blockCount (m : ℕ) [NeZero m] (w : List (Fin m)) (n : ℕ) : ℕ :=
  InfiniteWord.wordOccurrenceCount w (baseExpansion m n)

/-- Definitional unfolding of `blockCount`. -/
theorem blockCount_def (m : ℕ) [NeZero m] (w : List (Fin m)) (n : ℕ) :
    blockCount m w n = InfiniteWord.wordOccurrenceCount w (baseExpansion m n) := by rfl

/-- Modular block-counting sequence `a_{m;w}(n) ≡ e_{m;w}(n) (mod m)` valued in `ZMod m`. -/
def blockCountMod (m : ℕ) [NeZero m] (w : List (Fin m)) (n : ℕ) : ZMod m :=
  (blockCount m w n : ZMod m)

/-- Definitional unfolding of `blockCountMod`. -/
theorem blockCountMod_def (m : ℕ) [NeZero m] (w : List (Fin m)) (n : ℕ) :
    blockCountMod m w n = (blockCount m w n : ZMod m) := by rfl

/-- Modular letterwise shift `u^+` of a word `u : List (ZMod m)`, adding `1` in `ZMod m` to each
symbol. -/
def wordShiftMod {m : ℕ} (u : List (ZMod m)) : List (ZMod m) := u.map (· + 1)

/-- Definitional unfolding of `wordShiftMod`. -/
theorem wordShiftMod_def {m : ℕ} (u : List (ZMod m)) : wordShiftMod u = u.map (· + 1) := by rfl

@[simp, grind =] theorem wordShiftMod_nil {m : ℕ} : wordShiftMod ([] : List (ZMod m)) = [] := by
  rfl

@[simp, grind =] theorem wordShiftMod_cons {m : ℕ} (x : ZMod m) (u : List (ZMod m)) :
    wordShiftMod (x :: u) = (x + 1) :: wordShiftMod u := by rfl

@[simp, grind =] theorem wordShiftMod_append {m : ℕ} (u v : List (ZMod m)) :
    wordShiftMod (u ++ v) = wordShiftMod u ++ wordShiftMod v := by simp [wordShiftMod]

@[simp, grind =] theorem length_wordShiftMod {m : ℕ} (u : List (ZMod m)) :
    (wordShiftMod u).length = u.length := by simp [wordShiftMod]

@[simp, grind =] theorem getElem_wordShiftMod {m : ℕ} (u : List (ZMod m)) (i : ℕ)
    (hi : i < (wordShiftMod u).length) :
    (wordShiftMod u)[i] = u[i]'(by simpa using hi) + 1 := by simp [wordShiftMod]

/-- Predicate stating that a finite word `u : List α` is the length-`|u|` initial prefix
`[a 0, a 1, ..., a (|u| - 1)]` of an infinite sequence `a : ℕ → α`. -/
def IsSequencePrefix {α : Type*} (u : List α) (a : ℕ → α) : Prop :=
  (List.range u.length).map a = u

/-- Definitional unfolding of `IsSequencePrefix`. -/
theorem isSequencePrefix_def {α : Type*} (u : List α) (a : ℕ → α) :
    IsSequencePrefix u a = ((List.range u.length).map a = u) := by rfl

/-- Elementwise indexing characterization of `IsSequencePrefix`. -/
@[grind =] theorem isSequencePrefix_iff_forall_getElem {α : Type*} {u : List α} {a : ℕ → α} :
    IsSequencePrefix u a ↔ ∀ (i : ℕ) (hi : i < u.length), u[i] = a i := by
  rw [isSequencePrefix_def]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_⟩
  · simpa [hi] using (congrArg (·[i]?) h).symm
  · rw [List.getElem_map, List.getElem_range, h i hi₂]

/-- Projection extracting `u[i] = a i` from `IsSequencePrefix u a`. -/
theorem IsSequencePrefix.getElem {α : Type*} {u : List α} {a : ℕ → α}
    (h : IsSequencePrefix u a) (i : ℕ) (hi : i < u.length) : u[i] = a i :=
  isSequencePrefix_iff_forall_getElem.mp h i hi

/-- The empty word is a prefix of every sequence. -/
@[simp] theorem isSequencePrefix_nil {α : Type*} (a : ℕ → α) : IsSequencePrefix ([] : List α) a :=
  by simp [IsSequencePrefix]

/-- Any list prefix of a sequence prefix is again a prefix of the same sequence. -/
theorem IsSequencePrefix.of_isPrefix {α : Type*} {u v : List α} {a : ℕ → α}
    (huv : u <+: v) (hv : IsSequencePrefix v a) : IsSequencePrefix u a := by
  obtain ⟨t, rfl⟩ := huv
  refine isSequencePrefix_iff_forall_getElem.mpr fun i hi ↦ ?_
  have h := hv.getElem i (Nat.lt_of_lt_of_le hi (by simp))
  rwa [List.getElem_append_left hi] at h

/-- Concatenation characterization of `IsSequencePrefix (u ++ v) a`. -/
theorem isSequencePrefix_append_iff {α : Type*} {u v : List α} {a : ℕ → α} :
    IsSequencePrefix (u ++ v) a ↔
      IsSequencePrefix u a ∧ ∀ (i : ℕ) (hi : i < v.length), v[i] = a (u.length + i) := by
  rw [isSequencePrefix_iff_forall_getElem, isSequencePrefix_iff_forall_getElem]
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨hu, hv⟩ j hj ↦ ?_⟩
  · have hiv : i < (u ++ v).length := by simp; omega
    simpa [List.getElem_append_left hi] using h i hiv
  · have hiv : u.length + i < (u ++ v).length := by simp [hi]
    simpa [List.getElem_append_right (Nat.le_add_right u.length i)] using h (u.length + i) hiv
  · rw [List.length_append] at hj
    by_cases hju : j < u.length
    · rw [List.getElem_append_left hju]; exact hu j hju
    · rw [List.getElem_append_right (Nat.le_of_not_lt hju)]
      simpa [Nat.add_sub_of_le (Nat.le_of_not_lt hju)] using hv (j - u.length) (by omega)

/-- At `n = 0`, `blockCount m w 0` equals `1` when `w = [0]` and `0` for every other nonempty
word `w`. -/
@[simp, grind =] theorem blockCount_zero {m : ℕ} [NeZero m] {w : List (Fin m)} (hw : w ≠ []) :
    blockCount m w 0 = if w = [0] then 1 else 0 := by
  rw [blockCount_def, baseExpansion_zero]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt (List.length_pos_of_ne_nil hw)) with hgt | heq
  · have hne : w ≠ [0] := by rintro rfl; simp at hgt
    simp only [hne, ↓reduceIte]; exact wordOccurrenceCount_eq_zero_of_length_lt (by simpa using hgt)
  · rw [wordOccurrenceCount_of_length_eq hw (by simpa using heq)]; simp [eq_comm]

/-- At `n = 0`, `blockCountMod m w 0` equals `1` when `w = [0]` and `0` otherwise. -/
@[simp, grind =] theorem blockCountMod_zero {m : ℕ} [NeZero m] {w : List (Fin m)} (hw : w ≠ []) :
    blockCountMod m w 0 = if w = [0] then 1 else 0 := by
  rw [blockCountMod_def, blockCount_zero hw]; split_ifs <;> simp

/-- Base-`m` digit-append recurrence for `blockCount` at positive `n` in base `m ≥ 2`. -/
theorem blockCount_mul_add_of_pos {m : ℕ} [NeZero m] (hm : 2 ≤ m) {w : List (Fin m)}
    (hw : w ≠ []) {n : ℕ} (hn : 0 < n) (d : Fin m) :
    blockCount m w (m * n + d.val) =
      blockCount m w n + if w <:+ baseExpansion m n ++ [d] then 1 else 0 := by
  rw [blockCount_def, baseExpansion_mul_add_of_pos hm hn d,
    wordOccurrenceCount_append_singleton hw, ← blockCount_def]

/-- Base-`m` digit-append recurrence for `blockCountMod` at positive `n` in base `m ≥ 2`. -/
theorem blockCountMod_mul_add_of_pos {m : ℕ} [NeZero m] (hm : 2 ≤ m) {w : List (Fin m)}
    (hw : w ≠ []) {n : ℕ} (hn : 0 < n) (d : Fin m) :
    blockCountMod m w (m * n + d.val) =
      blockCountMod m w n + if w <:+ baseExpansion m n ++ [d] then 1 else 0 := by
  rw [blockCountMod_def, blockCount_mul_add_of_pos hm hw hn d, Nat.cast_add, ← blockCountMod_def]
  split_ifs <;> simp

/-- For `2 ≤ m`, a nonempty word `w` with nonzero leading digit occurs on `0 ≤ n < m ^ |w|` once
at `n = wordValue w` and zero times everywhere else. -/
theorem blockCount_lt_pow_nonZeroHead {m : ℕ} [NeZero m] (hm : 2 ≤ m) {w : List (Fin m)}
    (hw : w ≠ []) (hhead : w.head hw ≠ 0) {n : ℕ} (hn : n < m ^ w.length) :
    blockCount m w n = if n = wordValue w then 1 else 0 := by
  have hw_pos : 0 < wordValue w := by
    cases w with
    | nil => exact False.elim (hw rfl)
    | cons d u =>
      rw [wordValue_cons]
      exact Nat.add_pos_left (Nat.mul_pos (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr
        (by simpa using hhead))) (pow_pos (NeZero.pos m) u.length)) _
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
  · have hw0 : w ≠ [0] := by rintro rfl; exact hhead rfl
    simp [blockCount_zero hw, hw0, hw_pos.ne]
  · have hlen_le : (baseExpansion m n).length ≤ w.length := by
      rw [length_baseExpansion_of_pos hn_pos]; exact (Nat.digits_length_le_iff hm n).mpr hn
    rcases lt_or_eq_of_le hlen_le with hlt | heq
    · have hne : n ≠ wordValue w := by
        rintro rfl; rw [baseExpansion_wordValue hm hw hhead] at hlt; exact lt_irrefl _ hlt
      rw [blockCount_def, wordOccurrenceCount_eq_zero_of_length_lt hlt]; simp [hne]
    · rw [blockCount_def, wordOccurrenceCount_of_length_eq hw heq]
      have hiff : baseExpansion m n = w ↔ n = wordValue w :=
        ⟨fun h ↦ h ▸ (wordValue_baseExpansion hm n).symm,
          fun h ↦ h ▸ baseExpansion_wordValue hm hw hhead⟩
      simp [hiff]

/-- Modular initial-block evaluation on `0 ≤ n < m ^ |w|` for nonempty words with nonzero leading
digit. -/
theorem blockCountMod_lt_pow_nonZeroHead {m : ℕ} [NeZero m] (hm : 2 ≤ m) {w : List (Fin m)}
    (hw : w ≠ []) (hhead : w.head hw ≠ 0) {n : ℕ} (hn : n < m ^ w.length) :
    blockCountMod m w n = if n = wordValue w then 1 else 0 := by
  rw [blockCountMod_def, blockCount_lt_pow_nonZeroHead hm hw hhead hn]; split_ifs <;> simp

/-- For `2 ≤ m`, a nonempty word `w` with leading digit `0` occurs on `0 ≤ n < m ^ |w|` once when
`w = [0]` and `n = 0`, and zero times everywhere else. -/
theorem blockCount_lt_pow_zeroHead {m : ℕ} [NeZero m] (hm : 2 ≤ m) {w : List (Fin m)}
    (hw : w ≠ []) (hhead : w.head hw = 0) {n : ℕ} (hn : n < m ^ w.length) :
    blockCount m w n = if w = [0] ∧ n = 0 then 1 else 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
  · simp [blockCount_zero hw]
  · simp only [hn_pos.ne', and_false, ↓reduceIte]
    have hlen_le : (baseExpansion m n).length ≤ w.length := by
      rw [length_baseExpansion_of_pos hn_pos]; exact (Nat.digits_length_le_iff hm n).mpr hn
    rcases lt_or_eq_of_le hlen_le with hlt | heq
    · rw [blockCount_def, wordOccurrenceCount_eq_zero_of_length_lt hlt]
    · have hne : baseExpansion m n ≠ w := fun hbe ↦
        head_baseExpansion_ne_zero hm hn_pos ((by simp [hbe] :
          (baseExpansion m n).head (baseExpansion_ne_nil m n) = w.head hw).trans hhead)
      rw [blockCount_def, wordOccurrenceCount_of_length_eq hw heq]; simp [hne]

/-- Modular initial-block evaluation on `0 ≤ n < m ^ |w|` for nonempty words with leading digit
`0`. -/
theorem blockCountMod_lt_pow_zeroHead {m : ℕ} [NeZero m] (hm : 2 ≤ m) {w : List (Fin m)}
    (hw : w ≠ []) (hhead : w.head hw = 0) {n : ℕ} (hn : n < m ^ w.length) :
    blockCountMod m w n = if w = [0] ∧ n = 0 then 1 else 0 := by
  rw [blockCountMod_def, blockCount_lt_pow_zeroHead hm hw hhead hn]; split_ifs <;> simp

end BlockCounting

/-! ### 4. Classical Binary Bridges (`ThueMorse`, `RudinShapiro`) and Prefix Iterates -/

section ClassicalExamples

/-- The binary `1`-counting sequence `blockCountMod 2 [1]` (`a_{2;1}`) coincides with the Boolean
Thue–Morse sequence `thueMorse` mapped to `0, 1 : ZMod 2`. -/
theorem blockCountMod_two_one_eq_thueMorse (n : ℕ) :
    blockCountMod 2 [1] n = if thueMorse n then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · have h1 : blockCountMod 2 [1] 1 = 1 := by
        simpa using blockCountMod_lt_pow_nonZeroHead (m := 2) (w := [1]) (n := 1)
          (by decide) (by simp) (by decide) (by decide)
      simp [h1]
    · let q : ℕ := (k + 2) / 2
      have hq_pos : 0 < q := by omega
      have hq_lt : q < k + 2 := Nat.div_lt_self (by omega) (by decide)
      rcases Nat.mod_two_eq_zero_or_one (k + 2) with hmod | hmod
      · have hn_eq : k + 2 = 2 * q + (0 : Fin 2).val := by omega
        have hnsuf : ¬ ([(1 : Fin 2)] <:+ baseExpansion 2 q ++ [(0 : Fin 2)]) := by simp
        rw [hn_eq, blockCountMod_mul_add_of_pos (by decide) (by simp) hq_pos 0, ih q hq_lt]
        simp [hnsuf]
      · have hn_eq : k + 2 = 2 * q + (1 : Fin 2).val := by omega
        have hsuf : [(1 : Fin 2)] <:+ baseExpansion 2 q ++ [(1 : Fin 2)] :=
          ⟨baseExpansion 2 q, rfl⟩
        rw [hn_eq, blockCountMod_mul_add_of_pos (by decide) (by simp) hq_pos 1, ih q hq_lt]
        simp only [hsuf, ↓reduceIte]
        change (if thueMorse q then (1 : ZMod 2) else 0) + 1 =
          if thueMorse (2 * q + 1) then 1 else 0
        rw [thueMorse_two_mul_add_one]; cases thueMorse q <;> decide

/-- Finite word iterates `w_i : List (ZMod 2)` generating the `0, 1`-Thue–Morse sequence via
`w_0 = [0]` and `w_{i+1} = w_i ++ w_i^+`. -/
def thueMorseWordIter : ℕ → List (ZMod 2)
  | 0 => [0]
  | i + 1 => thueMorseWordIter i ++ wordShiftMod (thueMorseWordIter i)

/-- At `i = 0`, `thueMorseWordIter 0 = [0]`. -/
@[simp, grind =] theorem thueMorseWordIter_zero : thueMorseWordIter 0 = [0] := by rfl

/-- Successor recurrence
`thueMorseWordIter (i + 1) = thueMorseWordIter i ++ (thueMorseWordIter i)^+`. -/
@[simp, grind =] theorem thueMorseWordIter_succ (i : ℕ) :
    thueMorseWordIter (i + 1) = thueMorseWordIter i ++ wordShiftMod (thueMorseWordIter i) := by rfl

/-- The `i`-th Thue–Morse prefix iterate has length `2 ^ i`. -/
@[simp, grind =] theorem length_thueMorseWordIter (i : ℕ) :
    (thueMorseWordIter i).length = 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [thueMorseWordIter_succ, List.length_append, length_wordShiftMod, ih, pow_succ, mul_two]

/-- Every finite iterate `thueMorseWordIter i` is the length-`2 ^ i` initial prefix of
`blockCountMod 2 [1]`. -/
theorem isSequencePrefix_thueMorseWordIter (i : ℕ) :
    IsSequencePrefix (thueMorseWordIter i) (blockCountMod 2 [1]) := by
  induction i with
  | zero =>
    refine isSequencePrefix_iff_forall_getElem.mpr fun j hj ↦ ?_
    obtain rfl : j = 0 := by simpa using hj
    simp
  | succ i ih =>
    rw [thueMorseWordIter_succ, isSequencePrefix_append_iff]
    refine ⟨ih, fun r hr ↦ ?_⟩
    rw [length_wordShiftMod, length_thueMorseWordIter] at hr
    rw [getElem_wordShiftMod, ih.getElem r (by simpa using hr), length_thueMorseWordIter,
      blockCountMod_two_one_eq_thueMorse, blockCountMod_two_one_eq_thueMorse,
      thueMorse_two_pow_add hr]
    cases thueMorse r <;> decide

private lemma suffix_append_singleton_iff {α : Type*} (u v : List α) (a b : α) :
    u ++ [a] <:+ v ++ [b] ↔ u <:+ v ∧ a = b := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, ?_⟩
  · obtain ⟨htu, hab⟩ := List.append_inj' (by simpa [List.append_assoc] using ht :
      (t ++ u) ++ [a] = v ++ [b]) rfl
    exact ⟨⟨t, htu⟩, by simpa using hab⟩
  · rintro ⟨⟨t, rfl⟩, rfl⟩; exact ⟨t, by simp [List.append_assoc]⟩

private lemma singleton_one_isSuffix_baseExpansion_two_iff {q : ℕ} (hq : 0 < q) :
    [(1 : Fin 2)] <:+ baseExpansion 2 q ↔ q % 2 = 1 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq) with rfl | hq2
  · have h1 : baseExpansion 2 1 = [(1 : Fin 2)] := baseExpansion_fin_val (by decide) 1
    simp [h1]
  · let e : Fin 2 := ⟨q % 2, Nat.mod_lt q (by decide)⟩
    have hq_div : 0 < q / 2 := by omega
    have hq_eq : 2 * (q / 2) + e.val = q := Nat.div_add_mod q 2
    have hbe : baseExpansion 2 q = baseExpansion 2 (q / 2) ++ [e] := by
      conv_lhs => rw [← hq_eq]
      exact baseExpansion_mul_add_of_pos (by decide) hq_div e
    rw [hbe]
    have hsuf := suffix_append_singleton_iff ([] : List (Fin 2)) (baseExpansion 2 (q / 2)) 1 e
    simp only [List.nil_append, List.nil_suffix, true_and] at hsuf
    rw [hsuf]
    rcases Nat.mod_two_eq_zero_or_one q with hmod | hmod
    · have he : e = 0 := Fin.ext hmod; simp [he, hmod]
    · have he : e = 1 := Fin.ext hmod; simp [he, hmod]

/-- The binary `11`-counting sequence `blockCountMod 2 [1, 1]` (`a_{2;11}`) coincides with the
Boolean Rudin–Shapiro sequence `rudinShapiro` mapped to `0, 1 : ZMod 2`. -/
theorem blockCountMod_two_oneOne_eq_rudinShapiro (n : ℕ) :
    blockCountMod 2 [1, 1] n = if rudinShapiro n then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · have h1 : blockCountMod 2 [1, 1] 1 = 0 := by
        simpa using blockCountMod_lt_pow_nonZeroHead (m := 2) (w := [1, 1]) (n := 1)
          (by decide) (by simp) (by decide) (by decide)
      simp [h1]
    · let q : ℕ := (k + 2) / 2
      have hq_pos : 0 < q := by omega
      have hq_lt : q < k + 2 := Nat.div_lt_self (by omega) (by decide)
      rcases Nat.mod_two_eq_zero_or_one (k + 2) with hmod | hmod
      · have hn_eq : k + 2 = 2 * q + (0 : Fin 2).val := by omega
        have hnsuf : ¬ ([(1 : Fin 2), 1] <:+ baseExpansion 2 q ++ [(0 : Fin 2)]) := by
          change ¬ ([(1 : Fin 2)] ++ [1] <:+ baseExpansion 2 q ++ [0])
          rw [suffix_append_singleton_iff]; simp
        rw [hn_eq, blockCountMod_mul_add_of_pos (by decide) (by simp) hq_pos 0, ih q hq_lt]
        simp [hnsuf]
      · have hn_eq : k + 2 = 2 * q + (1 : Fin 2).val := by omega
        have hsuf_iff : ([(1 : Fin 2), 1] <:+ baseExpansion 2 q ++ [(1 : Fin 2)]) ↔ q % 2 = 1 := by
          change ([(1 : Fin 2)] ++ [1] <:+ baseExpansion 2 q ++ [1]) ↔ q % 2 = 1
          rw [suffix_append_singleton_iff, and_iff_left rfl,
            singleton_one_isSuffix_baseExpansion_two_iff hq_pos]
        rw [hn_eq, blockCountMod_mul_add_of_pos (by decide) (by simp) hq_pos 1, ih q hq_lt]
        change (if rudinShapiro q then (1 : ZMod 2) else 0) +
            (if [(1 : Fin 2), 1] <:+ baseExpansion 2 q ++ [1] then 1 else 0) =
          if rudinShapiro (2 * q + 1) then 1 else 0
        rw [rudinShapiro_two_mul_add_one]
        by_cases hodd : q % 2 = 1
        · simp only [hsuf_iff.mpr hodd, hodd, ↓reduceIte]; cases rudinShapiro q <;> decide
        · simp [mt hsuf_iff.mp hodd, hodd]

end ClassicalExamples

/-! ### 5. Automaticity of `blockCountMod m w` -/

section Automaticity

private abbrev ShortWord (m K : ℕ) : Type := Σ l : Fin K, Fin l.val → Fin m

private def shortWordToList {m K : ℕ} (s : ShortWord m K) : List (Fin m) := List.ofFn s.2

private def listToShortWord {m K : ℕ} (v : List (Fin m)) (hv : v.length < K) : ShortWord m K :=
  ⟨⟨v.length, hv⟩, fun i ↦ v[i.val]'i.isLt⟩

private lemma shortWordToList_listToShortWord {m K : ℕ} (v : List (Fin m)) (hv : v.length < K) :
    shortWordToList (listToShortWord v hv) = v := by simp [shortWordToList, listToShortWord]

private lemma listToShortWord_eq_of_eq {m K : ℕ} {v₁ v₂ : List (Fin m)} (h : v₁ = v₂)
    (hv₁ : v₁.length < K) (hv₂ : v₂.length < K) :
    listToShortWord v₁ hv₁ = listToShortWord v₂ hv₂ := by subst h; rfl

private def tailBuf {α : Type*} (w u : List α) : List α := u.drop (u.length - (w.length - 1))

private lemma tailBuf_length_lt {α : Type*} {w : List α} (hw : w ≠ []) (u : List α) :
    (tailBuf w u).length < w.length := by
  have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw
  simp only [tailBuf, List.length_drop]; omega

private lemma tailBuf_isSuffix {α : Type*} (w u : List α) : tailBuf w u <:+ u :=
  List.drop_suffix _ _

private lemma tailBuf_append_singleton {α : Type*} (w u : List α) (d : α) :
    tailBuf w (tailBuf w u ++ [d]) = tailBuf w (u ++ [d]) := by
  let k : ℕ := w.length - 1
  simp only [tailBuf, List.length_append, List.length_singleton]
  change ((u.drop (u.length - k)) ++ [d]).drop (((u.drop (u.length - k)).length + 1) - k) =
    (u ++ [d]).drop ((u.length + 1) - k)
  rcases eq_or_ne k 0 with hk0 | hk_pos
  · simp [hk0]
  · by_cases hlt : u.length < k
    · simp [show u.length - k = 0 by omega]
    · have hlen_drop : (u.drop (u.length - k)).length = k := by simp; omega
      have hidx : u.length + 1 - k = (u.length - k) + 1 := by omega
      rw [hlen_drop, Nat.add_sub_cancel_left, hidx, ← List.drop_drop (l := u ++ [d]),
        List.drop_append_of_le_length (l₁ := u) (by omega)]

private lemma isSuffix_tailBuf_append_singleton_iff {α : Type*} {w : List α} (hw : w ≠ [])
    (u : List α) (d : α) : w <:+ tailBuf w u ++ [d] ↔ w <:+ u ++ [d] := by
  have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw
  have htb_suf : tailBuf w u ++ [d] <:+ u ++ [d] := by
    obtain ⟨s, hs⟩ := tailBuf_isSuffix w u; exact ⟨s, by rw [← List.append_assoc, hs]⟩
  refine ⟨fun h ↦ h.trans htb_suf, fun ⟨t, ht⟩ ↦ ?_⟩
  have hlen_u : w.length - 1 ≤ u.length := by
    have hl := congrArg List.length ht; simp only [List.length_append, List.length_singleton] at hl
    omega
  have hlen_tb : (tailBuf w u ++ [d]).length = w.length := by
    simp only [tailBuf, List.length_append, List.length_drop, List.length_singleton]; omega
  obtain ⟨s, hs⟩ := htb_suf
  have hts : t ++ w = s ++ (tailBuf w u ++ [d]) := ht.trans hs.symm
  have hlen_ts : t.length = s.length := by
    have hl := congrArg List.length hts; simp only [List.length_append, hlen_tb] at hl; omega
  exact (List.append_inj hts hlen_ts).2 ▸ List.suffix_refl w

private def blockCountStateOfWord {m : ℕ} {w : List (Fin m)} (hw : w ≠ []) (u : List (Fin m)) :
    ShortWord m w.length × ZMod m :=
  (listToShortWord (tailBuf w u) (tailBuf_length_lt hw u),
   (InfiniteWord.wordOccurrenceCount w u : ZMod m))

private def blockCountStepPair {m : ℕ} {w : List (Fin m)} (hw : w ≠ [])
    (q : ShortWord m w.length × ZMod m) (d : Fin m) : ShortWord m w.length × ZMod m :=
  let buf : List (Fin m) := shortWordToList q.1 ++ [d]
  (listToShortWord (tailBuf w buf) (tailBuf_length_lt hw buf), q.2 + if w <:+ buf then 1 else 0)

private lemma blockCountStepPair_stateOfWord {m : ℕ} {w : List (Fin m)} (hw : w ≠ [])
    (u : List (Fin m)) (d : Fin m) :
    blockCountStepPair hw (blockCountStateOfWord hw u) d = blockCountStateOfWord hw (u ++ [d]) := by
  refine Prod.ext ?_ ?_
  · simp only [blockCountStepPair, blockCountStateOfWord, shortWordToList_listToShortWord]
    exact listToShortWord_eq_of_eq (tailBuf_append_singleton w u d) _ _
  · simp only [blockCountStepPair, blockCountStateOfWord, shortWordToList_listToShortWord,
      isSuffix_tailBuf_append_singleton_iff hw u d]
    rw [wordOccurrenceCount_append_singleton hw u d, Nat.cast_add]; split_ifs <;> simp

private def blockCountDFAO (m : ℕ) [NeZero m] {w : List (Fin m)} (hw : w ≠ []) :
    DFAO (Fin m) (Option (ShortWord m w.length × ZMod m)) (ZMod m) where
  step x d := x.elim (if d = 0 then none else some (blockCountStateOfWord hw [d]))
    fun q ↦ some (blockCountStepPair hw q d)
  start := none
  output x := x.elim (blockCountMod m w 0) Prod.snd

private lemma evalFrom_blockCountDFAO_some {m : ℕ} [NeZero m] {w : List (Fin m)} (hw : w ≠ [])
    (u v : List (Fin m)) :
    (blockCountDFAO m hw).evalFrom (some (blockCountStateOfWord hw u)) v =
      some (blockCountStateOfWord hw (u ++ v)) := by
  induction v generalizing u with
  | nil => simp
  | cons d rest ih =>
    rw [DFAO.evalFrom_cons]
    change (blockCountDFAO m hw).evalFrom
      (some (blockCountStepPair hw (blockCountStateOfWord hw u) d)) rest = _
    rw [blockCountStepPair_stateOfWord hw u d, ih (u ++ [d]), List.append_assoc,
      List.singleton_append]

private def nilLengthDFAO (m : ℕ) [NeZero m] : DFAO (Fin m) (Option (ZMod m)) (ZMod m) where
  step x d := x.elim (if d = 0 then none else some 1) fun c ↦ some (c + 1)
  start := none
  output x := x.elim 1 id

private lemma evalFrom_nilLengthDFAO_some (m : ℕ) [NeZero m] (c : ZMod m) (v : List (Fin m)) :
    (nilLengthDFAO m).evalFrom (some c) v = some (c + (v.length : ZMod m)) := by
  induction v generalizing c with
  | nil => simp
  | cons d rest ih =>
    rw [DFAO.evalFrom_cons]
    change (nilLengthDFAO m).evalFrom (some (c + 1)) rest = _
    rw [ih (c + 1)]; simp; ring

/-- For every base `m ≥ 2` and every finite pattern word `w : List (Fin m)`, the modular
block-counting sequence `blockCountMod m w` is `m`-automatic. -/
theorem isAutomatic_blockCountMod {m : ℕ} [NeZero m] (hm : 2 ≤ m) (w : List (Fin m)) :
    IsAutomatic m (blockCountMod m w) := by
  classical
  rcases eq_or_ne w [] with rfl | hw
  · refine isAutomatic_iff_exists_dfao_reverse.mpr
      ⟨Option (ZMod m), inferInstance, nilLengthDFAO m, fun n ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · simp [nilLengthDFAO, blockCountMod_def, blockCount_def]
    · have hrev_eq : ((Nat.digits m n).map (Fin.ofNat m)).reverse = baseExpansion m n := by
        rw [baseExpansion_of_pos hn_pos, List.map_reverse]
      rw [hrev_eq]
      obtain ⟨d, rest, hcons⟩ := List.exists_cons_of_ne_nil (baseExpansion_ne_nil m n)
      have hd : d ≠ 0 := by simpa [hcons] using head_baseExpansion_ne_zero hm hn_pos
      rw [blockCountMod_def, blockCount_def, hcons, DFAO.eval_cons]
      have hstart : (nilLengthDFAO m).step (nilLengthDFAO m).start d = some 1 := by
        simp [nilLengthDFAO, hd]
      rw [hstart, evalFrom_nilLengthDFAO_some m 1 rest]
      simp [nilLengthDFAO, add_comm]
  · refine isAutomatic_iff_exists_dfao_reverse.mpr
      ⟨Option (ShortWord m w.length × ZMod m), inferInstance, blockCountDFAO m hw, fun n ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · simp [blockCountDFAO]
    · have hrev_eq : ((Nat.digits m n).map (Fin.ofNat m)).reverse = baseExpansion m n := by
        rw [baseExpansion_of_pos hn_pos, List.map_reverse]
      rw [hrev_eq]
      have hne : baseExpansion m n ≠ [] := baseExpansion_ne_nil m n
      obtain ⟨d, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
      have hd : d ≠ 0 := by simpa [hcons] using head_baseExpansion_ne_zero hm hn_pos
      rw [blockCountMod_def, blockCount_def, hcons, DFAO.eval_cons]
      have hstart : (blockCountDFAO m hw).step (blockCountDFAO m hw).start d =
          some (blockCountStateOfWord hw [d]) := by simp [blockCountDFAO, hd]
      rw [hstart, evalFrom_blockCountDFAO_some hw [d] rest, List.singleton_append]; rfl

/-- For every prime `p` and every finite word `w : List (Fin p)`, the modular block-counting
sequence `blockCountMod p w` is `p`-uniformly morphic. -/
theorem isKUniformlyMorphic_blockCountMod {p : ℕ} [Fact p.Prime] (w : List (Fin p)) :
    IsKUniformlyMorphic p (blockCountMod p w) :=
  (isKUniformlyMorphic_iff_isAutomatic (Fact.out : p.Prime).two_le).mpr
    (isAutomatic_blockCountMod (Fact.out : p.Prime).two_le w)

end Automaticity

end Papers.arxiv_2304_14595
