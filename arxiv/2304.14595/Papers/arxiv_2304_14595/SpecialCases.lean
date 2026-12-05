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

public import Papers.arxiv_2304_14595.Defs

import Mathlib.Data.ZMod.Basic

/-!
# Special-Word Cases for Pure Morphicity of Block-Counting Sequences

This module formalizes all special-word cases for pure morphicity of modular block-counting
sequences `blockCountMod p w` ($a_{p;w}$) from Antoine Abram, Yining Hu, and Shuo Li,
*"Block-counting sequences are not purely morphic"* (`arXiv:2304.14595v1`, Section 3), plus the
empty-word case `w = []`: nonzero single-digit words `[d]`, zero words `a_{2;0}` and `a_{p;0}`
(`p ≥ 3`), `10`-words `a_{2;10}` and `a_{p;10}` (`p ≥ 3`), and `blockCountMod p []`.

## Source correspondence & errata

- `morphic.tex` (`arXiv:2304.14595v1`, Section 3, lines 97–225):
  `\label{prop:k}`, and the boundary case `w = []`.
- In `\label{prop:0-2}` (`morphic.tex`, lines 124 and 136), the intermediate remark $|v| \ge 5$
  admits the length-$6$ square-prefix witness $v = [1, 0, 1, 0, 0, 1]$
  (`isSequencePrefix_square_a2_zero_six`), whereas the modulo-$4$ proof holds for all $|v| \ge 7$
  (`not_isSequencePrefix_square_a2_zero_of_seven_le`).
-/

public section

namespace Papers.arxiv_2304_14595

open Computability InfiniteWord TauCeti

private lemma fin_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) : ((1 : Fin m) : ℕ) = 1 :=
  Nat.mod_eq_of_lt hm
private lemma fin_one_ne_zero {m : ℕ} [NeZero m] (hm : 2 ≤ m) : (1 : Fin m) ≠ 0 := fun h ↦ by
  have hv := congrArg Fin.val h; rw [fin_one_val hm, Fin.val_zero] at hv; omega
private lemma zmod_natCast_ne_zero {k m : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    ((k : ℕ) : ZMod m) ≠ 0 := fun h ↦
  absurd (Nat.le_of_dvd hk0 ((ZMod.natCast_eq_zero_iff k m).mp h)) (by omega)

private lemma suffix_append_singleton_iff {α : Type*} (u v : List α) (a b : α) :
    u ++ [a] <:+ v ++ [b] ↔ u <:+ v ∧ a = b := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨⟨t, ht⟩, hab⟩ ↦ ?_⟩
  · obtain ⟨htu, hab⟩ := List.append_inj' (by simpa [List.append_assoc] using ht :
      (t ++ u) ++ [a] = v ++ [b]) rfl
    exact ⟨⟨t, htu⟩, by simpa using hab⟩
  · subst ht; subst hab; exact ⟨t, by simp [List.append_assoc]⟩
private lemma singleton_isSuffix_append_singleton_iff {α : Type*} (u : List α) (a b : α) :
    [a] <:+ u ++ [b] ↔ a = b := (suffix_append_singleton_iff [] u a b).trans (by simp)
private lemma pair_isSuffix_append_singleton_iff {α : Type*} (u : List α) (a b c : α) :
    [a, b] <:+ u ++ [c] ↔ [a] <:+ u ∧ b = c := suffix_append_singleton_iff [a] u b c

private lemma singleton_isSuffix_baseExpansion_iff {m : ℕ} [NeZero m] (hm : 2 ≤ m) {q : ℕ}
    (_hq : 0 < q) (c : Fin m) : [c] <:+ baseExpansion m q ↔ q % m = c.val := by
  let e : Fin m := ⟨q % m, Nat.mod_lt q (NeZero.pos m)⟩
  have ⟨pref, hbe⟩ : ∃ pref, baseExpansion m q = pref ++ [e] := by
    by_cases hqm : q < m
    · exact ⟨[], by simpa [e, Nat.mod_eq_of_lt hqm] using baseExpansion_fin_val hm ⟨q, hqm⟩⟩
    · refine ⟨baseExpansion m (q / m), ?_⟩; conv_lhs => rw [← Nat.div_add_mod q m]
      exact baseExpansion_mul_add_of_pos hm (Nat.div_pos (not_lt.mp hqm) (NeZero.pos m)) e
  rw [hbe, singleton_isSuffix_append_singleton_iff]
  exact ⟨fun h ↦ (congrArg Fin.val h).symm, fun h ↦ Fin.ext h.symm⟩

private lemma exists_eq_mul_pow_of_pos {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (hn : 0 < n) :
    ∃ s t : ℕ, 0 < s ∧ ¬ (m ∣ s) ∧ n = s * m ^ t := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  by_cases hdvd : m ∣ n
  · obtain ⟨q, rfl⟩ := hdvd
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
    obtain ⟨s, t, hs_pos, hndvd, rfl⟩ := ih q (lt_mul_of_one_lt_left hq_pos (by omega)) hq_pos
    exact ⟨s, t + 1, hs_pos, hndvd, by ring⟩
  · exact ⟨n, 0, hn, hdvd, by simp⟩

private lemma baseExpansion_mul_pow {m : ℕ} [NeZero m] (hm : 2 ≤ m) {q : ℕ} (hq : 0 < q) (t : ℕ) :
    baseExpansion m (q * m ^ t) = baseExpansion m q ++ List.replicate t 0 := by
  simpa [paddedWord_zero] using baseExpansion_mul_pow_add hm hq (pow_pos (NeZero.pos m) t)
private lemma baseExpansion_mul_pow_add_wordValue {m : ℕ} [NeZero m] (hm : 2 ≤ m) {q : ℕ}
    (hq : 0 < q) (w : List (Fin m)) :
    baseExpansion m (q * m ^ w.length + wordValue w) = baseExpansion m q ++ w := by
  rw [baseExpansion_mul_pow_add hm hq (wordValue_lt_pow m w), paddedWord_wordValue hm]

private lemma wordOccurrenceCount_oneZero_append_replicate_ne_zero {m : ℕ} [NeZero m]
    (u : List (Fin m)) {d : Fin m} (hd : d ≠ 0) (t : ℕ) :
    InfiniteWord.wordOccurrenceCount [(1 : Fin m), 0] (u ++ List.replicate t d) =
      InfiniteWord.wordOccurrenceCount [(1 : Fin m), 0] u := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ', ← List.append_assoc, wordOccurrenceCount_append_singleton (by simp),
      ih]; simp only [pair_isSuffix_append_singleton_iff, hd.symm, and_false, ↓reduceIte, add_zero]

private lemma wordOccurrenceCount_oneZero_append_replicate_zero_of_suffix {m : ℕ} [NeZero m]
    (hm : 2 ≤ m) {u : List (Fin m)} (hsuf : [(1 : Fin m)] <:+ u) {t : ℕ} (ht : 1 ≤ t) :
    InfiniteWord.wordOccurrenceCount [(1 : Fin m), 0] (u ++ List.replicate t 0) =
      InfiniteWord.wordOccurrenceCount [(1 : Fin m), 0] u + 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ht; clear ht; induction r with
  | zero =>
    rw [List.replicate_one, wordOccurrenceCount_append_singleton (by simp)]
    simp only [pair_isSuffix_append_singleton_iff, hsuf, and_self, ↓reduceIte]
  | succ r ih =>
    have hnot1 : ¬ ([(1 : Fin m)] <:+ u ++ List.replicate (r + 1) 0) := by
      rw [List.replicate_succ', ← List.append_assoc, singleton_isSuffix_append_singleton_iff]
      exact fin_one_ne_zero hm
    rw [List.replicate_succ', ← List.append_assoc, wordOccurrenceCount_append_singleton (by simp),
      ih]; simp only [pair_isSuffix_append_singleton_iff, hnot1, false_and, ↓reduceIte, add_zero]

private lemma isSequencePrefix_square_eq {α : Type*} {v : List α} {a : ℕ → α}
    (h : IsSequencePrefix (v ++ v) a) {r : ℕ} (hr : r < v.length) : a (v.length + r) = a r := by
  obtain ⟨h₁, h₂⟩ := isSequencePrefix_append_iff.mp h; exact (h₂ r hr).symm.trans (h₁.getElem r hr)
private lemma exists_length_ge_square_prefix {α : Type*} {a : ℕ → α} (ha : IsPurelyMorphic a)
    {u : List α} (hu : u ≠ []) (hpref : IsSequencePrefix (u ++ u) a) (N : ℕ) :
    ∃ v : List α, N ≤ v.length ∧ IsSequencePrefix (v ++ v) a := by
  rw [isSequencePrefix_def, show u ++ u = (List.replicate 2 u).flatten by
    simp [List.replicate_succ]] at hpref
  obtain ⟨v, hv_len, hv_pref⟩ := ha.exists_length_ge_replicate_flatten_prefix hu hpref N
  exact ⟨v, hv_len, by simpa [isSequencePrefix_def, List.replicate_succ] using hv_pref⟩
private lemma flatten_replicate_singleton {α : Type*} (k : ℕ) (x : α) :
    (List.replicate k [x]).flatten = List.replicate k x := by
  induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]

private lemma isSequencePrefix_replicate_flatten_getElem {α : Type*} {v : List α} {r : ℕ}
    {a : ℕ → α} (h : IsSequencePrefix ((List.replicate r v).flatten) a) {k j : ℕ} (hk : k < r)
    (hj : j < v.length) : a (k * v.length + j) = v[j] := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton] at h
    obtain ⟨h₁, h₂⟩ := isSequencePrefix_append_iff.mp h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hkr | rfl
    · exact ih h₁ hkr
    · simpa [List.length_flatten, smul_eq_mul] using (h₂ j hj).symm
private lemma isSequencePrefix_replicate_flatten_eq {α : Type*} {v : List α} {r : ℕ} {a : ℕ → α}
    (h : IsSequencePrefix ((List.replicate r v).flatten) a) {k j : ℕ} (hk : k < r)
    (hj : j < v.length) : a (k * v.length + j) = a j :=
  (isSequencePrefix_replicate_flatten_getElem h hk hj).trans
    (by simpa using (isSequencePrefix_replicate_flatten_getElem h (Nat.zero_lt_of_lt hk) hj).symm)

/-! ### 1. Nonzero Single-Letter Words `w = [d]`, `d ≠ 0` -/

/-- Explicit `p`-uniform morphism on `ZMod p` associated with a single digit `d : Fin p`, sending
each symbol `a : ZMod p` at position `k : Fin p` to `a + 1` when `k = d` and `a` otherwise. -/
def singleDigitMorphism (p : ℕ) (d : Fin p) : UniformMorphism p (ZMod p) where
  block a k := if k = d then a + 1 else a

/-- Definitional unfolding of `singleDigitMorphism`. -/
theorem singleDigitMorphism_def (p : ℕ) (d : Fin p) :
    singleDigitMorphism p d = ⟨fun a k ↦ if k = d then a + 1 else a⟩ := by rfl

/-- Evaluation of `(singleDigitMorphism p d).block` on a symbol `a` and position `k`. -/
@[simp, grind =] theorem singleDigitMorphism_block (p : ℕ) (d : Fin p) (a : ZMod p) (k : Fin p) :
    (singleDigitMorphism p d).block a k = if k = d then a + 1 else a := by rfl

/-- Base-`m` recurrence for `blockCountMod m [d]` on a nonzero single-letter word `[d]` (`d ≠ 0`,
`2 ≤ m`): `blockCountMod m [d] (m * n + i)` equals `blockCountMod m [d] n + 1` when `i = d` and
`blockCountMod m [d] n` otherwise. -/
theorem blockCountMod_mul_add_singleton_ne_zero {m : ℕ} [NeZero m] (hm : 2 ≤ m) {d : Fin m}
    (hd : d ≠ 0) (n : ℕ) (i : Fin m) :
    blockCountMod m [d] (m * n + i.val) =
      if i = d then blockCountMod m [d] n + 1 else blockCountMod m [d] n := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
  · have hd0 : ([d] : List (Fin m)) ≠ [0] := by simpa using hd
    have hi := blockCountMod_lt_pow_nonZeroHead hm (List.cons_ne_nil d [])
      (by simpa using hd) (by simp : i.val < m ^ [d].length)
    rw [Nat.mul_zero, Nat.zero_add, hi, show blockCountMod m [d] 0 = 0 by simp [hd0],
      wordValue_singleton]; simp [Fin.val_inj]
  · rw [blockCountMod_mul_add_of_pos hm (List.cons_ne_nil d []) hn_pos i]
    simp only [singleton_isSuffix_append_singleton_iff, eq_comm]; split_ifs <;> simp

/-- For every base `m ≥ 2` and nonzero digit `d : Fin m` (`d ≠ 0`), `blockCountMod m [d]` is
`m`-purely morphic. -/
theorem isKPurelyMorphic_blockCountMod_singleton {m : ℕ} [NeZero m] (hm : 2 ≤ m) {d : Fin m}
    (hd : d ≠ 0) : IsKPurelyMorphic m (blockCountMod m [d]) := by
  let φ : UniformMorphism m (ZMod m) := singleDigitMorphism m d
  have hprol : φ.IsProlongable (blockCountMod m [d] 0) := by simp [φ, hd.symm]
  have hfp := (hprol.eq_fixedPoint_iff hm).mpr
    ⟨rfl, fun n i ↦ blockCountMod_mul_add_singleton_ne_zero hm hd n i⟩
  exact (isKPurelyMorphic_iff_exists_uniformMorphism hm).mpr ⟨φ, hprol, congrFun hfp⟩

/-- For `2 ≤ m` and `d ≠ 0`, `blockCountMod m [d]` is purely morphic. -/
theorem isPurelyMorphic_blockCountMod_singleton {m : ℕ} [NeZero m] (hm : 2 ≤ m) {d : Fin m}
    (hd : d ≠ 0) : IsPurelyMorphic (blockCountMod m [d]) :=
  (isKPurelyMorphic_blockCountMod_singleton hm hd).isPurelyMorphic

/-- For every prime `p` and `d ≠ 0`, `blockCountMod p [d]` is purely morphic. -/
theorem isPurelyMorphic_blockCountMod_prime_singleton {p : ℕ} [Fact p.Prime] {d : Fin p}
    (hd : d ≠ 0) : IsPurelyMorphic (blockCountMod p [d]) :=
  isPurelyMorphic_blockCountMod_singleton (Fact.out : p.Prime).two_le hd

/-! ### 2. Zero Words `a_{2;0}` and `a_{p;0}` (`3 ≤ p`) -/

private lemma ap_zero_of_pos_lt {p : ℕ} [NeZero p] (hp2 : 2 ≤ p) {n : ℕ} (hn0 : 0 < n)
    (hnp : n < p) : blockCountMod p [0] n = 0 := by
  have h := blockCountMod_lt_pow_zeroHead (m := p) (w := [0]) hp2 (by simp) rfl (by simpa using hnp)
  simp only [true_and, hn0.ne', ↓reduceIte] at h; exact h
private lemma ap_zero_mul {p : ℕ} [NeZero p] (hp2 : 2 ≤ p) {m : ℕ} (hm : 0 < m) :
    blockCountMod p [0] (p * m) = blockCountMod p [0] m + 1 := by
  simpa [singleton_isSuffix_append_singleton_iff] using
    blockCountMod_mul_add_of_pos (m := p) (w := [0]) hp2 (by simp) hm 0
private lemma ap_zero_mul_add_of_ne {p : ℕ} [NeZero p] (hp2 : 2 ≤ p) {m : ℕ} (hm : 0 < m)
    {r : ℕ} (hr0 : r ≠ 0) (hrp : r < p) :
    blockCountMod p [0] (p * m + r) = blockCountMod p [0] m := by
  let d : Fin p := ⟨r, hrp⟩; have hd : (0 : Fin p) ≠ d := fun h ↦ hr0 (congrArg Fin.val h).symm
  simpa [d, singleton_isSuffix_append_singleton_iff, hd] using
    blockCountMod_mul_add_of_pos (m := p) (w := [0]) hp2 (by simp) hm d
private lemma ap_zero_mul_sq_eq {p : ℕ} [NeZero p] (hp2 : 2 ≤ p) {m : ℕ} (hm : 0 < m) :
    blockCountMod p [0] (m * p ^ 2) = blockCountMod p [0] (m * p ^ 2 + p) + 1 := by
  rw [show m * p ^ 2 + p = p * (p * m + 1) by ring, show m * p ^ 2 = p * (p * m) by ring,
    ap_zero_mul hp2 (by omega : 0 < p * m + 1), ap_zero_mul hp2 (Nat.mul_pos (by omega) hm),
    ap_zero_mul hp2 hm, ap_zero_mul_add_of_ne hp2 hm one_ne_zero (by omega)]

private lemma a2_zero_one : blockCountMod 2 [0] 1 = 0 :=
  ap_zero_of_pos_lt (by decide) zero_lt_one (by decide)
private lemma a2_zero_two_mul {m : ℕ} (hm : 0 < m) :
    blockCountMod 2 [0] (2 * m) = blockCountMod 2 [0] m + 1 := ap_zero_mul (by decide) hm
private lemma a2_zero_two_mul_add_one {m : ℕ} (hm : 0 < m) :
    blockCountMod 2 [0] (2 * m + 1) = blockCountMod 2 [0] m :=
  ap_zero_mul_add_of_ne (by decide) hm one_ne_zero (by decide)
private lemma zmod_two_add_one_add_one (x : ZMod 2) : x + 1 + 1 = x := by
  rw [add_assoc]; exact add_zero x
private lemma a2_zero_four_mul {m : ℕ} (hm : 0 < m) :
    blockCountMod 2 [0] (4 * m) = blockCountMod 2 [0] m := by
  rw [show 4 * m = 2 * (2 * m) by ring, a2_zero_two_mul (by omega), a2_zero_two_mul hm,
    zmod_two_add_one_add_one]
private lemma a2_zero_four_mul_add_one {m : ℕ} (hm : 0 < m) :
    blockCountMod 2 [0] (4 * m + 1) = blockCountMod 2 [0] m + 1 := by
  rw [show 4 * m + 1 = 2 * (2 * m) + 1 by ring, a2_zero_two_mul_add_one (by omega),
    a2_zero_two_mul hm]
private lemma a2_zero_four_mul_add_two {m : ℕ} (hm : 0 < m) :
    blockCountMod 2 [0] (4 * m + 2) = blockCountMod 2 [0] m + 1 := by
  rw [show 4 * m + 2 = 2 * (2 * m + 1) by ring, a2_zero_two_mul (by omega),
    a2_zero_two_mul_add_one hm]
private lemma a2_zero_four_mul_add_three {m : ℕ} (hm : 0 < m) :
    blockCountMod 2 [0] (4 * m + 3) = blockCountMod 2 [0] m := by
  rw [show 4 * m + 3 = 2 * (2 * m + 1) + 1 by ring, a2_zero_two_mul_add_one (by omega),
    a2_zero_two_mul_add_one hm]

/-- The binary zero-counting sequence `blockCountMod 2 [0]` admits the length-`6` square prefix
`v ++ v` for `v = [1, 0, 1, 0, 0, 1]`. -/
theorem isSequencePrefix_square_a2_zero_six :
    let v : List (ZMod 2) := [1, 0, 1, 0, 0, 1]
    v.length = 6 ∧ IsSequencePrefix (v ++ v) (blockCountMod 2 [0]) := by
  dsimp only; refine ⟨rfl, ?_⟩
  have h1 : 0 < (1 : ℕ) := zero_lt_one; have h2p : 0 < (2 : ℕ) := by decide
  have ha0 : blockCountMod 2 [0] 0 = 1 := by simp
  have ha2 : blockCountMod 2 [0] 2 = 1 := by simpa [a2_zero_one] using a2_zero_two_mul h1
  rw [isSequencePrefix_def]
  change (List.range 12).map (blockCountMod 2 [0]) = [1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1]
  rw [show List.range 12 = [0, 1, 2, 2 * 1 + 1, 4 * 1, 4 * 1 + 1, 4 * 1 + 2, 4 * 1 + 3,
    4 * 2, 4 * 2 + 1, 4 * 2 + 2, 4 * 2 + 3] by decide]
  simp only [List.map_cons, List.map_nil, ha0, a2_zero_one, ha2, a2_zero_two_mul_add_one h1,
    a2_zero_four_mul h1, a2_zero_four_mul_add_one h1, a2_zero_four_mul_add_two h1,
    a2_zero_four_mul_add_three h1, a2_zero_four_mul h2p, a2_zero_four_mul_add_one h2p,
    a2_zero_four_mul_add_two h2p, a2_zero_four_mul_add_three h2p]
  decide

/-- Sharp square-prefix bound for `blockCountMod 2 [0]`: no word `v : List (ZMod 2)` of length
`7 ≤ v.length` satisfies `IsSequencePrefix (v ++ v) (blockCountMod 2 [0])`. -/
theorem not_isSequencePrefix_square_a2_zero_of_seven_le (v : List (ZMod 2)) (hlen : 7 ≤ v.length) :
    ¬ IsSequencePrefix (v ++ v) (blockCountMod 2 [0]) := fun hpref ↦ by
  let k : ℕ := v.length / 4; let i : ℕ := v.length % 4
  have hdiv : 4 * k + i = v.length := Nat.div_add_mod v.length 4
  have hi_lt : i < 4 := Nat.mod_lt v.length (by decide)
  have ha0 : blockCountMod 2 [0] 0 = 1 := by simp
  have h2v : blockCountMod 2 [0] 2 = 1 := by simpa [a2_zero_one] using a2_zero_two_mul zero_lt_one
  interval_cases i
  · have hL1 := isSequencePrefix_square_eq hpref (r := 1) (by omega)
    have hL2 := isSequencePrefix_square_eq hpref (r := 2) (by omega)
    rw [← hdiv, Nat.add_zero, a2_zero_four_mul_add_one (by omega), a2_zero_one] at hL1
    rw [← hdiv, Nat.add_zero, a2_zero_four_mul_add_two (by omega), h2v, hL1] at hL2
    exact zero_ne_one hL2
  · have hL1 := isSequencePrefix_square_eq hpref (r := 0) (by omega)
    have hL2 := isSequencePrefix_square_eq hpref (r := 1) (by omega)
    rw [← hdiv, Nat.add_zero, a2_zero_four_mul_add_one (by omega), ha0] at hL1
    rw [← hdiv, show 4 * k + 1 + 1 = 4 * k + 2 by ring, a2_zero_four_mul_add_two (by omega),
      a2_zero_one, hL1] at hL2; exact one_ne_zero hL2
  · let m : ℕ := k - 1; have hm : 0 < m := by omega
    have hshift := isSequencePrefix_square_eq hpref (r := 4 * m + 1) (by omega)
    rw [show v.length = 4 * m + 6 by omega, show 4 * m + 6 + (4 * m + 1) = 2 * (4 * m + 3) + 1
      by ring, a2_zero_two_mul_add_one (by omega), a2_zero_four_mul_add_three hm,
      a2_zero_four_mul_add_one hm] at hshift; simp at hshift
  · have hk : 1 ≤ k := by omega
    have hak : blockCountMod 2 [0] k = 1 := by
      have h0 := isSequencePrefix_square_eq hpref (r := 0) (by omega)
      rwa [← hdiv, Nat.add_zero, a2_zero_four_mul_add_three hk, ha0] at h0
    have h4k1 : blockCountMod 2 [0] (4 * k + 1) = 0 := by rw [a2_zero_four_mul_add_one hk, hak]; rfl
    have h4k2 : blockCountMod 2 [0] (4 * k + 2) = 0 := by rw [a2_zero_four_mul_add_two hk, hak]; rfl
    have ha_odd : blockCountMod 2 [0] (2 * k + 1) = 1 := by
      have h2 := a2_zero_two_mul (m := 2 * k + 1) (by omega)
      rw [show 2 * (2 * k + 1) = 4 * k + 2 by ring, h4k2] at h2
      have hsub := congrArg (· + 1) h2.symm; rwa [zmod_two_add_one_add_one, zero_add] at hsub
    have h8k4 := isSequencePrefix_square_eq hpref (r := 4 * k + 1) (by omega)
    rw [← hdiv, show 4 * k + 3 + (4 * k + 1) = 4 * (2 * k + 1) by ring,
      a2_zero_four_mul (by omega), ha_odd, h4k1] at h8k4; exact one_ne_zero h8k4

/-- The binary zero-counting sequence `blockCountMod 2 [0]` is not purely morphic. -/
theorem not_isPurelyMorphic_blockCountMod_two_zero :
    ¬ IsPurelyMorphic (blockCountMod 2 [0]) := fun ha ↦ by
  obtain ⟨v, hv_len, hv_pref⟩ := exists_length_ge_square_prefix ha (List.cons_ne_nil 1 [0])
    (IsSequencePrefix.of_isPrefix ⟨[0, 1, 1, 0, 1, 0, 0, 1], rfl⟩
      isSequencePrefix_square_a2_zero_six.2) 7
  exact not_isSequencePrefix_square_a2_zero_of_seven_le v hv_len hv_pref

/-- For every prime `p ≥ 3`, no word `v : List (ZMod p)` of length `p ^ 2 ≤ v.length` satisfies
`IsSequencePrefix (v ++ v) (blockCountMod p [0])`. -/
theorem not_isSequencePrefix_square_ap_zero_of_sq_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {v : List (ZMod p)} (hlen : p ^ 2 ≤ v.length) :
    ¬ IsSequencePrefix (v ++ v) (blockCountMod p [0]) := fun hpref ↦ by
  have hp2 : 2 ≤ p := by omega
  have hp_lt_sq : p < p ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_left (by omega) (by omega)
  have hL9 : 9 ≤ v.length := le_trans (by nlinarith : 9 ≤ p ^ 2) hlen
  have ha1 : blockCountMod p [0] 1 = 0 := ap_zero_of_pos_lt hp2 zero_lt_one (by omega)
  have ha2 : blockCountMod p [0] 2 = 0 := ap_zero_of_pos_lt hp2 (by decide) (by omega)
  have hap : blockCountMod p [0] p = 1 := by simpa [ha1] using ap_zero_mul hp2 zero_lt_one
  have hsq {r : ℕ} (hr : r < v.length) := isSequencePrefix_square_eq hpref hr
  have hL0 : blockCountMod p [0] v.length = 1 := by simpa using hsq (r := 0) (by omega)
  have hL1 : blockCountMod p [0] (v.length + 1) = 0 := by simpa [ha1] using hsq (r := 1) (by omega)
  have hL2 : blockCountMod p [0] (v.length + 2) = 0 := by simpa [ha2] using hsq (r := 2) (by omega)
  have hLp : blockCountMod p [0] (v.length + p) = 1 := by
    simpa [hap] using hsq (lt_of_lt_of_le hp_lt_sq hlen)
  have hdvd_p : p ∣ v.length := by
    let k : ℕ := v.length / p; let t : ℕ := v.length % p
    have hdiv : p * k + t = v.length := Nat.div_add_mod v.length p
    have ht_lt : t < p := Nat.mod_lt v.length (by omega)
    have hk_pos : 0 < k := Nat.div_pos (by omega) (by omega)
    suffices ht0 : t = 0 from Nat.dvd_of_mod_eq_zero ht0
    by_contra ht_ne; by_cases htp : t = p - 1
    · have h1 : v.length + 1 = p * (k + 1) := by
        rw [← hdiv, htp, add_assoc, Nat.sub_add_cancel (by omega)]; ring
      have e1 := ap_zero_mul hp2 (Nat.succ_pos k)
      have e2 := ap_zero_mul_add_of_ne hp2 (Nat.succ_pos k) one_ne_zero (by omega)
      rw [← h1, hL1] at e1; rw [show p * (k + 1) + 1 = v.length + 2 by omega, hL2] at e2
      rw [← e2, zero_add] at e1; exact zero_ne_one e1
    · have e1 := ap_zero_mul_add_of_ne hp2 hk_pos ht_ne ht_lt
      have e2 := ap_zero_mul_add_of_ne hp2 hk_pos (by omega) (by omega : t + 1 < p)
      rw [hdiv, hL0] at e1; rw [show p * k + (t + 1) = v.length + 1 by omega, hL1] at e2
      exact one_ne_zero (e1.trans e2.symm)
  have hndvd_sq : ¬ (p ^ 2 ∣ v.length) := by
    rintro ⟨m, hm_eq⟩
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.mul_zero] at hm_eq; omega
    have e := ap_zero_mul_sq_eq hp2 hm_pos
    rw [show m * p ^ 2 = v.length by rw [hm_eq]; ring, hL0, hLp] at e; simp at e
  obtain ⟨q, hLq⟩ := hdvd_p; let k : ℕ := q / p; let t : ℕ := q % p
  have hq_div : p * k + t = q := Nat.div_add_mod q p
  have ht_lt : t < p := Nat.mod_lt q (by omega)
  have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ hndvd_sq ⟨k, by rw [hLq, ← hq_div, h0]; ring⟩
  have hsq_lt_L : p ^ 2 < v.length := lt_of_le_of_ne hlen fun heq ↦ hndvd_sq (heq ▸ dvd_refl _)
  let x : ℕ := (p - t) * p
  have hxp_le : x + p ≤ p ^ 2 := by
    rw [show x + p = (p - t + 1) * p by dsimp [x]; ring, sq]
    exact Nat.mul_le_mul_right p (by omega)
  have hax : blockCountMod p [0] x = 1 := by
    rw [show x = p * (p - t) by ring, ap_zero_mul hp2 (by omega),
      ap_zero_of_pos_lt hp2 (by omega) (by omega), zero_add]
  have hLx_eq : v.length + x = (k + 1) * p ^ 2 := by
    calc v.length + x = k * p ^ 2 + (t + (p - t)) * p := by dsimp [x]; rw [hLq, ← hq_div]; ring
      _ = (k + 1) * p ^ 2 := by rw [Nat.add_sub_of_le ht_lt.le]; ring
  have hstep := ap_zero_mul_sq_eq hp2 (Nat.succ_pos k)
  rw [← hLx_eq, add_assoc, hsq (lt_of_lt_of_le (by omega : x < x + p) (hxp_le.trans hsq_lt_L.le)),
    hsq (lt_of_le_of_lt hxp_le hsq_lt_L), hax] at hstep
  have haxp_zero : blockCountMod p [0] (x + p) = 0 := by simpa using hstep.symm
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht_pos) with ht1 | ht2
  · have hxp_sq : x + p = p * p := by
      dsimp [x]; rw [← ht1, ← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    rw [hxp_sq, ap_zero_mul hp2 (by omega), hap] at haxp_zero
    exact zmod_natCast_ne_zero (by decide : 0 < 2) hp3
      (by simpa [show (1 : ZMod p) + 1 = ((2 : ℕ) : ZMod p) by norm_num] using haxp_zero)
  · have haxp_one : blockCountMod p [0] (x + p) = 1 := by
      rw [show x + p = p * (p - t + 1) by dsimp [x]; ring, ap_zero_mul hp2 (by omega),
        ap_zero_of_pos_lt hp2 (by omega) (by omega : p - t + 1 < p), zero_add]
    exact one_ne_zero (haxp_one.symm.trans haxp_zero)

/-- For every prime `p ≥ 3`, `blockCountMod p [0]` is not purely morphic. -/
theorem not_isPurelyMorphic_blockCountMod_prime_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ¬ IsPurelyMorphic (blockCountMod p [0]) := fun ha ↦ by
  have hp2 : 2 ≤ p := by omega
  have ha0 : blockCountMod p [0] 0 = 1 := by simp
  have hap : blockCountMod p [0] p = 1 := by
    simpa [ap_zero_of_pos_lt hp2 zero_lt_one (by omega)] using ap_zero_mul hp2 zero_lt_one
  let u : List (ZMod p) := (List.range p).map (blockCountMod p [0])
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by simp [u]; omega)
  have hsq_pref : IsSequencePrefix (u ++ u) (blockCountMod p [0]) := by
    rw [isSequencePrefix_append_iff]; refine ⟨by simp [isSequencePrefix_def, u], fun r hr ↦ ?_⟩
    have hrp : r < p := by simpa [u] using hr
    simp only [u, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
    · rw [Nat.add_zero, ha0, hap]
    · rw [show p + r = p * 1 + r by ring, ap_zero_mul_add_of_ne hp2 zero_lt_one hr_pos.ne' hrp,
        ap_zero_of_pos_lt hp2 zero_lt_one (by omega), ap_zero_of_pos_lt hp2 hr_pos hrp]
  obtain ⟨v, hv_len, hv_pref⟩ := exists_length_ge_square_prefix ha hu_ne hsq_pref (p ^ 2)
  exact not_isSequencePrefix_square_ap_zero_of_sq_le hp3 hv_len hv_pref

/-! ### 3. `10`-Words `a_{2;10}` and `a_{p;10}` (`3 ≤ p`) -/

private lemma ap_oneZero_lt_sq {p : ℕ} [NeZero p] (hp2 : 2 ≤ p) {n : ℕ} (hn : n < p ^ 2) :
    blockCountMod p [1, 0] n = if n = p then 1 else 0 := by
  have h := blockCountMod_lt_pow_nonZeroHead (m := p) (w := [1, 0]) (n := n)
    hp2 (by simp) (by simpa using fin_one_ne_zero hp2) (by simpa using hn)
  rwa [wordValue_cons, wordValue_singleton, List.length_singleton, pow_one, fin_one_val hp2,
    Fin.val_zero, one_mul, Nat.add_zero] at h
private lemma a2_oneZero_two_mul_add_one {m : ℕ} (hm : 0 < m) :
    blockCountMod 2 [1, 0] (2 * m + 1) = blockCountMod 2 [1, 0] m := by
  simpa [pair_isSuffix_append_singleton_iff] using
    blockCountMod_mul_add_of_pos (m := 2) (w := [1, 0]) (by decide) (by simp) hm 1
private lemma a2_oneZero_two_mul {m : ℕ} (hm : 0 < m) :
    blockCountMod 2 [1, 0] (2 * m) = blockCountMod 2 [1, 0] m + if m % 2 = 1 then 1 else 0 := by
  simpa [pair_isSuffix_append_singleton_iff,
    singleton_isSuffix_baseExpansion_iff (by decide : 2 ≤ 2) hm 1] using
    blockCountMod_mul_add_of_pos (m := 2) (w := [1, 0]) (by decide) (by simp) hm 0
private lemma a2_oneZero_four_mul_eq_add_one {m : ℕ} (hm : 0 < m) :
    blockCountMod 2 [1, 0] (4 * m + 1) = blockCountMod 2 [1, 0] (4 * m) := by
  have h0 : blockCountMod 2 [1, 0] (4 * m) = blockCountMod 2 [1, 0] (2 * m) := by
    rw [show 4 * m = 2 * (2 * m) by ring, a2_oneZero_two_mul (by omega)]; simp
  rw [show 4 * m + 1 = 2 * (2 * m) + 1 by ring, a2_oneZero_two_mul_add_one (by omega), h0]
private lemma wordOccurrenceCount_two_append_ones_zero (u : List (Fin 2)) (r : ℕ) :
    InfiniteWord.wordOccurrenceCount [(1 : Fin 2), 0] (u ++ (List.replicate (r + 1) 1 ++ [0])) =
      InfiniteWord.wordOccurrenceCount [(1 : Fin 2), 0] u + 1 := by
  have hsuf : [(1 : Fin 2)] <:+ u ++ List.replicate (r + 1) 1 :=
    ⟨u ++ List.replicate r 1, by rw [List.replicate_succ', List.append_assoc]⟩
  rw [← List.append_assoc, wordOccurrenceCount_append_singleton (by simp),
    wordOccurrenceCount_oneZero_append_replicate_ne_zero u one_ne_zero (r + 1)]
  simp only [pair_isSuffix_append_singleton_iff, hsuf, and_self, ↓reduceIte]

/-- No word `v : List (ZMod 2)` of length `2 ≤ v.length` gives a square prefix `v ++ v` of
`blockCountMod 2 [1, 0]`. -/
theorem not_isSequencePrefix_square_a2_oneZero_of_two_le {v : List (ZMod 2)}
    (hlen : 2 ≤ v.length) : ¬ IsSequencePrefix (v ++ v) (blockCountMod 2 [1, 0]) := fun hpref ↦ by
  have hb (n : ℕ) (hn : n < 2 ^ 2) := ap_oneZero_lt_sq (p := 2) (by decide) hn
  have hb4 : blockCountMod 2 [1, 0] 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, a2_oneZero_two_mul (by decide), hb 2 (by decide)]; simp
  rcases eq_or_lt_of_le hlen with hN2 | hN2_lt
  · have h := isSequencePrefix_square_eq hpref (r := 0) (by omega)
    rw [← hN2, Nat.add_zero, hb 2 (by decide), hb 0 (by decide)] at h; simp at h
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN2_lt) with hN3 | hN3_lt
    · have h := isSequencePrefix_square_eq hpref (r := 1) (by omega)
      rw [← hN3, show 3 + 1 = 4 from rfl, hb4, hb 1 (by decide)] at h; simp at h
    · let q : ℕ := v.length / 4; let i : ℕ := v.length % 4
      have hdiv : 4 * q + i = v.length := Nat.div_add_mod v.length 4
      have hi_lt : i < 4 := Nat.mod_lt v.length (by decide); have hq_pos : 0 < q := by omega
      interval_cases i
      · obtain ⟨s, r, hs_pos, hs_odd_dvd, hq_eq⟩ :=
          exists_eq_mul_pow_of_pos (m := 2) (by decide) hq_pos
        let w_m : List (Fin 2) := List.replicate (r + 1) 1 ++ [0]; let m : ℕ := wordValue w_m
        have hlen_wm : w_m.length = r + 2 := by simp [w_m]
        have hN_pow : v.length = s * 2 ^ w_m.length := by
          rw [hlen_wm, ← hdiv, Nat.add_zero, hq_eq]; ring
        have hs_suf : [(1 : Fin 2)] <:+ baseExpansion 2 s :=
          (singleton_isSuffix_baseExpansion_iff (by decide : 2 ≤ 2) hs_pos 1).mpr (by omega)
        have hbe_m : baseExpansion 2 m = w_m := baseExpansion_wordValue (by decide)
          (by simp [w_m, List.replicate_succ]) (by simp [w_m, List.replicate_succ])
        have hbm : blockCountMod 2 [1, 0] m = 1 := by
          rw [blockCountMod_def, blockCount_def, hbe_m, show w_m = [] ++ w_m from rfl,
            wordOccurrenceCount_two_append_ones_zero]; simp
        have hm_lt_N : m < v.length := lt_of_lt_of_le (wordValue_lt_pow 2 w_m)
          ((Nat.le_mul_of_pos_left _ hs_pos).trans_eq hN_pow.symm)
        have hc_eq : blockCount 2 [1, 0] (v.length + m) = blockCount 2 [1, 0] v.length := by
          rw [blockCount_def, blockCount_def, hN_pow,
            baseExpansion_mul_pow_add_wordValue (by decide) hs_pos,
            baseExpansion_mul_pow (by decide) hs_pos w_m.length,
            wordOccurrenceCount_two_append_ones_zero,
            wordOccurrenceCount_oneZero_append_replicate_zero_of_suffix (by decide) hs_suf
              (by omega)]
        have hN0 : blockCountMod 2 [1, 0] v.length = 0 := by
          simpa using isSequencePrefix_square_eq hpref (r := 0) (by omega)
        have hNm : blockCountMod 2 [1, 0] (v.length + m) = 1 := by
          simpa [hbm] using isSequencePrefix_square_eq hpref hm_lt_N
        rw [blockCountMod_def, hc_eq, ← blockCountMod_def, hN0] at hNm; exact zero_ne_one hNm
      · have h3 := isSequencePrefix_square_eq hpref (r := 3) (by omega)
        have h4 := isSequencePrefix_square_eq hpref (r := 4) (by omega)
        rw [← hdiv, show 4 * q + 1 + 3 = 4 * (q + 1) by ring, hb 3 (by decide)] at h3
        rw [← hdiv, show 4 * q + 1 + 4 = 4 * (q + 1) + 1 by ring,
          a2_oneZero_four_mul_eq_add_one (Nat.succ_pos q), h3, hb4] at h4; simp at h4
      · have h0 := isSequencePrefix_square_eq hpref (r := 0) (by omega)
        have h1 := isSequencePrefix_square_eq hpref (r := 1) (by omega)
        rw [← hdiv, Nat.add_zero, show 4 * q + 2 = 2 * (2 * q + 1) by ring,
          a2_oneZero_two_mul (by omega), hb 0 (by decide)] at h0
        rw [← hdiv, show 4 * q + 2 + 1 = 2 * (2 * q + 1) + 1 by ring,
          a2_oneZero_two_mul_add_one (by omega), hb 1 (by decide)] at h1
        rw [h1, show (2 * q + 1) % 2 = 1 by omega] at h0; simp at h0
      · have h1 := isSequencePrefix_square_eq hpref (r := 1) (by omega)
        have h2 := isSequencePrefix_square_eq hpref (r := 2) (by omega)
        rw [← hdiv, show 4 * q + 3 + 1 = 4 * (q + 1) by ring, hb 1 (by decide)] at h1
        rw [← hdiv, show 4 * q + 3 + 2 = 4 * (q + 1) + 1 by ring,
          a2_oneZero_four_mul_eq_add_one (Nat.succ_pos q), h1, hb 2 (by decide)] at h2; simp at h2

/-- Exact nonempty square-prefix characterization for `blockCountMod 2 [1, 0]`: for `v ≠ []`,
`v ++ v` is a prefix of `blockCountMod 2 [1, 0]` if and only if `v = [0]`. -/
theorem isSequencePrefix_square_a2_oneZero_iff {v : List (ZMod 2)} (hv : v ≠ []) :
    IsSequencePrefix (v ++ v) (blockCountMod 2 [1, 0]) ↔ v = [0] := by
  have hb1 : blockCountMod 2 [1, 0] 1 = 0 := by
    simpa using ap_oneZero_lt_sq (by decide : 2 ≤ 2) (by decide : 1 < 2 ^ 2)
  refine ⟨fun hpref ↦ ?_, fun h ↦ ?_⟩
  · have hlt2 := not_le.mp fun hge ↦ not_isSequencePrefix_square_a2_oneZero_of_two_le hge hpref
    obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil hv
    obtain rfl : rest = [] := by cases rest with | nil => rfl | cons _ _ => simp at hlt2
    exact congrArg (· :: []) (by simpa using hpref.getElem 0 (by simp))
  · subst h; refine isSequencePrefix_iff_forall_getElem.mpr fun i hi ↦ ?_
    rcases i with _ | _ | i <;> simp at hi <;> simp [hb1]

/-- The binary `10`-counting sequence `blockCountMod 2 [1, 0]` is not purely morphic. -/
theorem not_isPurelyMorphic_blockCountMod_two_oneZero :
    ¬ IsPurelyMorphic (blockCountMod 2 [1, 0]) := fun ha ↦ by
  obtain ⟨v, hv_len, hv_pref⟩ := exists_length_ge_square_prefix ha (List.cons_ne_nil 0 [])
    ((isSequencePrefix_square_a2_oneZero_iff (List.cons_ne_nil 0 [])).mpr rfl) 2
  exact not_isSequencePrefix_square_a2_oneZero_of_two_le hv_len hv_pref

/-- For every prime `p ≥ 3`, no word `v : List (ZMod p)` of length `p ^ 2 < v.length` satisfies
`IsSequencePrefix ((List.replicate p v).flatten) (blockCountMod p [1, 0])`. -/
theorem not_isSequencePrefix_pow_ap_oneZero_of_sq_lt {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {v : List (ZMod p)} (hlen : p ^ 2 < v.length) :
    ¬ IsSequencePrefix ((List.replicate p v).flatten) (blockCountMod p [1, 0]) := fun hpref ↦ by
  have hp2 : 2 ≤ p := by omega
  have hp_lt_sq : p < p ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_left (by omega) (by omega)
  have hbp : blockCountMod p [1, 0] p = 1 := by simpa using ap_oneZero_lt_sq hp2 hp_lt_sq
  have hb0 : blockCountMod p [1, 0] 0 = 0 := by simp
  by_cases hdvd : p ∣ v.length
  · obtain ⟨q₀, hLq₀⟩ := hdvd
    have hq₀_pos : 0 < q₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.mul_zero] at hLq₀; omega
    obtain ⟨s, r, hs_pos, hs_ndvd, hq₀_eq⟩ := exists_eq_mul_pow_of_pos hp2 hq₀_pos
    have hp_cop : Nat.Coprime s p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hs_ndvd).symm
    have hinv : (s : ZMod p)⁻¹ * s = 1 := by rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one s hp_cop
    let k : ℕ := ((s : ZMod p)⁻¹).val; have hk_lt : k < p := ((s : ZMod p)⁻¹).val_lt
    have hks_mod : (k * s) % p = 1 := by
      have h := congrArg ZMod.val
        (by rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact hinv : ((k * s : ℕ) : ZMod p) = 1)
      rwa [ZMod.val_natCast, ZMod.val_one] at h
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hks_mod
    have hks_pos : 0 < k * s := Nat.mul_pos hk_pos hs_pos
    have hks_suf : [(1 : Fin p)] <:+ baseExpansion p (k * s) :=
      (singleton_isSuffix_baseExpansion_iff hp2 hks_pos 1).mpr (by rwa [fin_one_val hp2])
    let dMax : Fin p := ⟨p - 1, by omega⟩
    have hdMax_ne : dMax ≠ 0 := Fin.ne_of_val_ne (by dsimp [dMax]; omega)
    let wMax : List (Fin p) := List.replicate (r + 1) dMax; let m : ℕ := wordValue wMax
    have hlen_wMax : wMax.length = r + 1 := by simp [wMax]
    have hL_pow : v.length = s * p ^ wMax.length := by rw [hlen_wMax, hLq₀, hq₀_eq]; ring
    have hm_lt_L : m < v.length := lt_of_lt_of_le (wordValue_lt_pow p wMax)
      ((Nat.le_mul_of_pos_left _ hs_pos).trans_eq hL_pow.symm)
    have hbe_m : baseExpansion p m = wMax := baseExpansion_wordValue hp2 (by simp [wMax])
      (by simp [wMax, List.replicate_succ, hdMax_ne])
    have hbm : blockCountMod p [1, 0] m = 0 := by
      rw [blockCountMod_def, blockCount_def, hbe_m, show wMax = [] ++ wMax from rfl,
        wordOccurrenceCount_oneZero_append_replicate_ne_zero [] hdMax_ne (r + 1)]; simp
    have hc_diff :
        blockCount p [1, 0] (k * v.length) = blockCount p [1, 0] (k * v.length + m) + 1 := by
      have hkL : k * v.length = (k * s) * p ^ wMax.length := by rw [hL_pow]; ring
      rw [blockCount_def, blockCount_def, hkL, baseExpansion_mul_pow_add_wordValue hp2 hks_pos,
        baseExpansion_mul_pow hp2 hks_pos wMax.length, hlen_wMax,
        wordOccurrenceCount_oneZero_append_replicate_zero_of_suffix hp2 hks_suf (by omega),
        wordOccurrenceCount_oneZero_append_replicate_ne_zero _ hdMax_ne (r + 1)]
    have hrep {j : ℕ} (hj : j < v.length) := isSequencePrefix_replicate_flatten_eq hpref hk_lt hj
    have hbkL : blockCountMod p [1, 0] (k * v.length) = 0 := by
      simpa [hb0] using hrep (j := 0) (by omega)
    have hbkLm : blockCountMod p [1, 0] (k * v.length + m) = 0 := by simpa [hbm] using hrep hm_lt_L
    rw [blockCountMod_def, hc_diff, Nat.cast_add, Nat.cast_one, ← blockCountMod_def,
      hbkLm, zero_add] at hbkL; exact one_ne_zero hbkL
  · let q : ℕ := v.length / p; let x : ℕ := v.length % p
    have hdiv : p * q + x = v.length := Nat.div_add_mod v.length p
    have hx_lt : x < p := Nat.mod_lt v.length (by omega)
    have hx_pos : 0 < x := Nat.pos_of_ne_zero fun hx0 ↦ hdvd (Nat.dvd_of_mod_eq_zero hx0)
    let c : ℕ := p - x; have hc_lt : c < p := by omega
    have hbc : blockCountMod p [1, 0] c = 0 := by
      simpa [show c ≠ p by omega] using ap_oneZero_lt_sq hp2 (lt_trans hc_lt hp_lt_sq)
    have hrep1 {j : ℕ} (hj : j < v.length) :=
      isSequencePrefix_replicate_flatten_eq hpref (k := 1) (by omega) hj
    have hLc_zero : blockCountMod p [1, 0] (v.length + c) = 0 := by
      simpa [hbc] using hrep1 (lt_trans hc_lt (lt_trans hp_lt_sq hlen))
    have hLp_one : blockCountMod p [1, 0] (v.length + p) = 1 := by
      simpa [hbp] using hrep1 (lt_trans hp_lt_sq hlen)
    let dx : Fin p := ⟨x, hx_lt⟩
    have hdx_ne : (0 : Fin p) ≠ dx := fun h ↦ hx_pos.ne (congrArg Fin.val h)
    have hLp_eq : v.length + p = p * (q + 1) + dx.val := by rw [← hdiv]; dsimp [dx]; ring
    have hLc_eq : v.length + c = p * (q + 1) + (0 : Fin p).val := by
      calc v.length + c = p * q + (x + (p - x)) := by dsimp [c]; rw [← hdiv]; ring
        _ = p * (q + 1) + (0 : Fin p).val := by rw [Nat.add_sub_of_le hx_lt.le]; simp; ring
    have hbq1 : blockCountMod p [1, 0] (q + 1) = 1 := by
      have h := blockCountMod_mul_add_of_pos hp2 (List.cons_ne_nil (1 : Fin p) [0])
        (Nat.succ_pos q) dx
      rw [← hLp_eq, hLp_one] at h; simpa [pair_isSuffix_append_singleton_iff, hdx_ne] using h.symm
    have hLc_step := blockCountMod_mul_add_of_pos hp2 (List.cons_ne_nil (1 : Fin p) [0])
      (Nat.succ_pos q) 0
    rw [← hLc_eq, hLc_zero, hbq1] at hLc_step; split_ifs at hLc_step
    · exact zmod_natCast_ne_zero (by decide : 0 < 2) hp3
        (by simpa [show (1 : ZMod p) + 1 = ((2 : ℕ) : ZMod p) by norm_num] using hLc_step.symm)
    · rw [add_zero] at hLc_step; exact zero_ne_one hLc_step

/-- For every prime `p ≥ 3`, `blockCountMod p [1, 0]` is not purely morphic. -/
theorem not_isPurelyMorphic_blockCountMod_prime_oneZero {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    ¬ IsPurelyMorphic (blockCountMod p [1, 0]) := fun ha ↦ by
  have hp2 : 2 ≤ p := by omega
  have hp_lt_sq : p < p ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_left (by omega) (by omega)
  have hflat := flatten_replicate_singleton p (0 : ZMod p)
  have hpref : (List.range ((List.replicate p [(0 : ZMod p)]).flatten).length).map
      (blockCountMod p [1, 0]) = (List.replicate p [(0 : ZMod p)]).flatten := by
    rw [← isSequencePrefix_def]; refine isSequencePrefix_iff_forall_getElem.mpr fun n hn ↦ ?_
    have hnp : n < p := by simpa [hflat] using hn
    simp [hflat, ap_oneZero_lt_sq hp2 (lt_trans hnp hp_lt_sq), hnp.ne]
  obtain ⟨v, hv_len, hv_pref⟩ :=
    ha.exists_length_ge_replicate_flatten_prefix (List.cons_ne_nil 0 []) hpref (p ^ 2 + 1)
  rw [← isSequencePrefix_def] at hv_pref
  exact not_isSequencePrefix_pow_ap_oneZero_of_sq_lt hp3 (by omega) hv_pref

/-! ### 4. Empty Word `w = []` (`blockCountMod m []`) -/

private lemma blockCountMod_nil_eq_length {m : ℕ} [NeZero m] (n : ℕ) :
    blockCountMod m [] n = ((baseExpansion m n).length : ZMod m) := by
  rw [blockCountMod_def, blockCount_def, InfiniteWord.wordOccurrenceCount_nil]
private lemma blockCountMod_nil_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    blockCountMod m [] 1 = 1 := by
  have h := baseExpansion_fin_val hm 1; rw [fin_one_val hm] at h
  simp [blockCountMod_nil_eq_length, h]

private lemma blockCountMod_nil_jump_iff {m : ℕ} [NeZero m] (hm : 2 ≤ m) {j : ℕ} (hj : 1 ≤ j) :
    blockCountMod m [] (j - 1) ≠ blockCountMod m [] j ↔ ∃ r : ℕ, 1 ≤ r ∧ j = m ^ r := by
  constructor
  · intro hne; rcases eq_or_lt_of_le hj with rfl | hj2
    · exact False.elim (hne (by simp [blockCountMod_nil_eq_length, blockCountMod_nil_one hm]))
    · have hj1_pos : 0 < j - 1 := by omega
      let r : ℕ := (Nat.digits m (j - 1)).length
      have hr_pos : 1 ≤ r := Nat.succ_le_of_lt ((Nat.lt_digits_length_iff hm (j - 1)).mpr hj1_pos)
      have hj1_lt : j - 1 < m ^ r := (Nat.digits_length_le_iff hm (j - 1)).mp le_rfl
      rcases lt_or_eq_of_le (by omega : j ≤ m ^ r) with hj_lt | hj_eq
      · exfalso; apply hne
        have hlow : m ^ (r - 1) ≤ j :=
          le_trans ((Nat.lt_digits_length_iff hm (j - 1)).mp (by omega)) (by omega)
        have hj_dig : (Nat.digits m j).length = r := le_antisymm
          ((Nat.digits_length_le_iff hm j).mpr hj_lt)
          (by have := (Nat.lt_digits_length_iff hm j).mpr hlow; omega)
        rw [blockCountMod_nil_eq_length, blockCountMod_nil_eq_length,
          length_baseExpansion_of_pos hj1_pos, length_baseExpansion_of_pos (by omega), hj_dig]
      · exact ⟨r, hr_pos, hj_eq⟩
  · rintro ⟨r, hr, rfl⟩
    have hpow1 : 1 ≤ m ^ (r - 1) := Nat.one_le_pow (r - 1) m (by omega)
    have hpow_ge : 2 * m ^ (r - 1) ≤ m ^ r := by
      conv_rhs => rw [← Nat.sub_add_cancel hr, pow_succ']
      exact Nat.mul_le_mul_right _ hm
    have hprev_len : (baseExpansion m (m ^ r - 1)).length = r := by
      rw [length_baseExpansion_of_pos (by omega)]
      have hgt := (Nat.lt_digits_length_iff (k := r - 1) hm (m ^ r - 1)).mpr (by omega)
      exact le_antisymm ((Nat.digits_length_le_iff hm _).mpr (by omega)) (by omega)
    have hbe1 : baseExpansion m 1 = [(1 : Fin m)] := by
      have h := baseExpansion_fin_val hm 1; rwa [fin_one_val hm] at h
    have hcur_len : (baseExpansion m (m ^ r)).length = r + 1 := by
      rw [show m ^ r = 1 * m ^ r by ring, baseExpansion_mul_pow hm zero_lt_one r, hbe1]; simp
    rw [blockCountMod_nil_eq_length, blockCountMod_nil_eq_length, hprev_len, hcur_len,
      Nat.cast_add, Nat.cast_one]; intro heq
    exact zmod_natCast_ne_zero zero_lt_one hm
      (by simpa using congrArg (fun z : ZMod m ↦ z - (r : ZMod m)) heq.symm)

/-- For every base `m ≥ 2`, `blockCountMod m []` (radix-expansion length modulo `m`) is not purely
morphic. -/
theorem not_isPurelyMorphic_blockCountMod_nil_of_two_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    ¬ IsPurelyMorphic (blockCountMod m []) := fun ha ↦ by
  have ha0 : blockCountMod m [] 0 = 1 := by simp [blockCountMod_nil_eq_length]
  have ha1 : blockCountMod m [] 1 = 1 := blockCountMod_nil_one hm
  have hinit : IsSequencePrefix (([1] : List (ZMod m)) ++ [1]) (blockCountMod m []) := by
    refine isSequencePrefix_iff_forall_getElem.mpr fun i hi ↦ ?_
    rcases i with _ | _ | i <;> simp at hi <;> simp [ha0, ha1]
  obtain ⟨v, hv_len, hv_pref⟩ :=
    exists_length_ge_square_prefix ha (List.cons_ne_nil 1 []) hinit (m ^ 2 + 1)
  have hm_lt_sq : m < m ^ 2 := by rw [sq]; exact lt_mul_of_one_lt_left (by omega) (by omega)
  have hjump (e : ℕ) (he : 1 ≤ e) (he_lt : m ^ e < v.length) : ∃ r, v.length + m ^ e = m ^ r := by
    have hm_pos : 1 ≤ m ^ e := Nat.one_le_pow e m (by omega)
    have hne :
        blockCountMod m [] (v.length + m ^ e - 1) ≠ blockCountMod m [] (v.length + m ^ e) := by
      rw [show v.length + m ^ e - 1 = v.length + (m ^ e - 1) by omega,
        isSequencePrefix_square_eq hv_pref (r := m ^ e - 1) (by omega),
        isSequencePrefix_square_eq hv_pref he_lt]
      exact (blockCountMod_nil_jump_iff hm hm_pos).mpr ⟨e, he, rfl⟩
    obtain ⟨r, -, hr⟩ := (blockCountMod_nil_jump_iff hm (by omega)).mp hne; exact ⟨r, hr⟩
  obtain ⟨r, hr_eq⟩ := hjump 1 le_rfl (by rw [pow_one]; omega); rw [pow_one] at hr_eq
  obtain ⟨s, hs_eq⟩ := hjump 2 (by decide) (by omega)
  have hr2 : 2 ≤ r := by rcases r with _ | _ | r <;> simp_all; omega
  have hrs : m ^ r < m ^ s := by rw [← hr_eq, ← hs_eq]; omega
  have hle_pow : m ^ (r + 1) ≤ m ^ s := Nat.pow_le_pow_right (by omega)
    (Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by omega)).mp hrs))
  have hlt_pow : m ^ s < m ^ (r + 1) := by
    calc m ^ s = v.length + m ^ 2 := hs_eq.symm
      _ < (v.length + m) + m ^ 2 := by omega
      _ ≤ 2 * m ^ r := by
          rw [hr_eq, two_mul]; exact Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) hr2) _
      _ ≤ m ^ (r + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hm
  omega

/-- For every prime `p`, `blockCountMod p []` is not purely morphic. -/
theorem not_isPurelyMorphic_blockCountMod_nil {p : ℕ} [Fact p.Prime] :
    ¬ IsPurelyMorphic (blockCountMod p []) :=
  not_isPurelyMorphic_blockCountMod_nil_of_two_le (Fact.out : p.Prime).two_le

end Papers.arxiv_2304_14595
