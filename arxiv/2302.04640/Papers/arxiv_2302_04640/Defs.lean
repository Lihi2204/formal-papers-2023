module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Prefixes of the Fibonacci
   word", arXiv:2302.04640, https://arxiv.org/abs/2302.04640v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit,
"Prefixes of the Fibonacci word", arXiv:2302.04640 (v1),
https://arxiv.org/abs/2302.04640v1. Original paper copyright (c) 2023 the
author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2302_04640/README.md.
-/

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.FibonacciWord
public import PaperLib.Combinatorics.Words.Period
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prefixes of the Fibonacci Word: Definitions, Exponents, and Suffix Structure

This module formalizes the foundational definitions, finite Fibonacci word recurrences, prefix
decompositions, suffix exponent functions, and index sets from Sections 1 and 2 of Jeffrey Shallit,
*Prefixes of the Fibonacci word* (`arXiv:2302.04640v1`).

## Main declarations

- `Papers.arxiv_2302_04640.wordExponent`, `Papers.arxiv_2302_04640.IsAlphaPower`:
  the exponent `|w| / \mathrm{per}(w)` of a finite word `w : List α` and the `α`-power predicate
  `|w| = ⌈α * \mathrm{per}(w)⌉`, together with the concrete examples `ententeWord` (minimal period
  `3`, exponent `7 / 3`) and `underfundWord` (minimal period `6`, `√2`-power).
- `Papers.arxiv_2302_04640.hasPeriod_of_suffix`,
  `Papers.arxiv_2302_04640.hasPeriod_drop_of_hasPeriod_lt`,
  `Papers.arxiv_2302_04640.hasPeriod_take_of_hasPeriod_lt`:
  restriction of periods to suffixes and period-subtraction lemmas for words with two periods
  `p < q`.
- `Papers.arxiv_2302_04640.fibWordSeq`, `Papers.arxiv_2302_04640.fibPrefix`:
  the sequence of finite Fibonacci words `X_n` (`X_1 = [true]`, `X_2 = [false]`,
  `X_n = X_{n-1} ++ X_{n-2}` for `n ≥ 3`), agreement
  `fibWordSeq (n + 2) = List.fibonacciWordIter n`, and length-`n` prefixes
  `fibPrefix n = List.infPrefix List.fibonacciWord n` of the infinite Fibonacci word.
- `Papers.arxiv_2302_04640.take_fibWordSeq_append_comm`,
  `Papers.arxiv_2302_04640.getElem_fibWordSeq_append_sub_two_ne`,
  `Papers.arxiv_2302_04640.getElem_fibWordSeq_append_sub_one_ne`,
  `Papers.arxiv_2302_04640.fibPrefix_sub_eq_append`,
  `Papers.arxiv_2302_04640.fibPrefix_sub_isSuffix`:
  near-commutativity of `X_{k+1} ++ X_k` and `X_k ++ X_{k+1}` on their prefixes of length
  `F_{k+2} - 2`, disagreement on the last two letters, and the recursive suffix decomposition
  `fibPrefix (F_i - d) = X_{i-2} ++ fibPrefix (F_{i-1} - d)` for `2 ≤ d ≤ F_{i-1}`.
- `Papers.arxiv_2302_04640.HasPeriodicSuffix`, `Papers.arxiv_2302_04640.maxSuffixExponent`,
  `Papers.arxiv_2302_04640.thresholdSet`, `Papers.arxiv_2302_04640.goodSet`,
  `Papers.arxiv_2302_04640.badSet1`, `Papers.arxiv_2302_04640.badSet2`:
  periodic suffix relation `suff(n, x, y)`, maximum suffix exponent `e(n)` of `fibPrefix n`,
  threshold sets `M_γ`, the good set `G = M_{φ^2}`, the complementary families `B_1` and `B_2`, and
  their first-order Walnut characterizations `mem_badSet1_iff_walnut` and `mem_badSet2_iff_walnut`,
  all proved under standard Lean axioms.

## Source correspondence

Corresponds to Sections 1 and 2 of `arXiv:2302.04640v1`
(`mprop6.tex`):
- Section 1, lines 84–90 — `Papers.arxiv_2302_04640.fibWordSeq`,
  `Papers.arxiv_2302_04640.fibPrefix`, `Papers.arxiv_2302_04640.fibPrefix_eight`,
  `Papers.arxiv_2302_04640.fibPrefix_fib_eq_fibWordSeq`.
- Section 1, lines 91–100 — `Papers.arxiv_2302_04640.wordExponent`,
  `Papers.arxiv_2302_04640.IsAlphaPower`, `Papers.arxiv_2302_04640.ententeWord`,
  `Papers.arxiv_2302_04640.wordExponent_ententeWord`, `Papers.arxiv_2302_04640.underfundWord`,
  `Papers.arxiv_2302_04640.isAlphaPower_underfundWord`.
- Section 1, lines 111–113 — `Papers.arxiv_2302_04640.maxSuffixExponent`,
  `Papers.arxiv_2302_04640.thresholdSet`.
- Section 2, lines 153–245 — `Papers.arxiv_2302_04640.HasPeriodicSuffix`,
  `Papers.arxiv_2302_04640.goodSet`, `Papers.arxiv_2302_04640.goodSet_eq_thresholdSet`,
  `Papers.arxiv_2302_04640.badSet1`, `Papers.arxiv_2302_04640.badSet2`,
  `Papers.arxiv_2302_04640.IsFibPos`, `Papers.arxiv_2302_04640.IsOddFibPos`,
  `Papers.arxiv_2302_04640.mem_badSet1_iff_walnut`,
  `Papers.arxiv_2302_04640.mem_badSet2_iff_walnut`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_04640

section WordExponent

variable {α : Type*}

/-- The exponent `\mathrm{exp}(w) = |w| / \mathrm{per}(w)` of a finite word `w : List α`, defined as
the ratio of its length to its minimal positive period `w.minimalPeriod`. -/
noncomputable def wordExponent (w : List α) : ℝ :=
  (w.length : ℝ) / (w.minimalPeriod : ℝ)

/-- Definitional unfolding of `wordExponent`. -/
theorem wordExponent_def (w : List α) :
    wordExponent w = (w.length : ℝ) / (w.minimalPeriod : ℝ) := by
  rfl

/-- Every nonempty word has strictly positive exponent. -/
theorem wordExponent_pos {w : List α} (hw : w ≠ []) : 0 < wordExponent w := by
  rw [wordExponent_def]
  exact div_pos (Nat.cast_pos.mpr (List.length_pos_of_ne_nil hw))
    (Nat.cast_pos.mpr (List.minimalPeriod_pos hw))

/-- Every nonempty word has exponent at least `1`. -/
theorem one_le_wordExponent {w : List α} (hw : w ≠ []) : 1 ≤ wordExponent w := by
  rw [wordExponent_def, one_le_div (Nat.cast_pos.mpr (List.minimalPeriod_pos hw))]
  exact Nat.cast_le.mpr (List.minimalPeriod_le_length w)

/-- If a finite word `w` has period `p`, then `|w| / p ≤ wordExponent w`. -/
theorem div_le_wordExponent_of_hasPeriod {w : List α} {p : ℕ}
    (hp : List.HasBoundedPeriod w p) :
    (w.length : ℝ) / (p : ℝ) ≤ wordExponent w := by
  have hw : w ≠ [] := List.ne_nil_of_length_pos (hp.pos.trans_le hp.le_length)
  rw [wordExponent_def]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg w.length)
    (Nat.cast_pos.mpr (List.minimalPeriod_pos hw))
    (Nat.cast_le.mpr (List.minimalPeriod_le hp))

/-- A finite word `w : List α` is an `α_pow`-power (for a real number `α_pow ≥ 1`) if `w` is
nonempty and `|w| = ⌈α_pow * \mathrm{per}(w)⌉`. -/
def IsAlphaPower (α_pow : ℝ) (w : List α) : Prop :=
  w ≠ [] ∧ 1 ≤ α_pow ∧ (w.length : ℤ) = ⌈α_pow * (w.minimalPeriod : ℝ)⌉

/-- Definitional unfolding of `IsAlphaPower`. -/
theorem isAlphaPower_def (α_pow : ℝ) (w : List α) :
    IsAlphaPower α_pow w =
      (w ≠ [] ∧ 1 ≤ α_pow ∧ (w.length : ℤ) = ⌈α_pow * (w.minimalPeriod : ℝ)⌉) := by
  rfl

@[simp, grind =]
theorem isAlphaPower_iff {α_pow : ℝ} {w : List α} :
    IsAlphaPower α_pow w ↔
      w ≠ [] ∧ 1 ≤ α_pow ∧ (w.length : ℤ) = ⌈α_pow * (w.minimalPeriod : ℝ)⌉ := by
  rfl

private lemma minimalPeriod_eq_of_hasPeriod {w : List α} {p : ℕ}
    (hp : List.HasBoundedPeriod w p)
    (hmin : ∀ q ∈ Finset.Ico 1 p, ¬ List.HasBoundedPeriod w q) :
    w.minimalPeriod = p := by
  have hle : w.minimalPeriod ≤ p := List.minimalPeriod_le hp
  have hper : List.HasBoundedPeriod w w.minimalPeriod :=
    List.hasBoundedPeriod_minimalPeriod ⟨p, hp⟩
  by_contra hne
  exact hmin w.minimalPeriod (Finset.mem_Ico.mpr ⟨hper.pos, lt_of_le_of_ne hle hne⟩) hper

/-- The English word `"entente"` as a character list of length `7`. -/
def ententeWord : List Char := ['e', 'n', 't', 'e', 'n', 't', 'e']

/-- The minimal period of `"entente"` is `3`. -/
theorem minimalPeriod_ententeWord : ententeWord.minimalPeriod = 3 :=
  minimalPeriod_eq_of_hasPeriod (by decide) (by decide)

/-- The word `"entente"` has exponent `7 / 3`. -/
theorem wordExponent_ententeWord : wordExponent ententeWord = 7 / 3 := by
  rw [wordExponent_def, minimalPeriod_ententeWord]
  norm_num [ententeWord]

/-- The English word `"underfund"` as a character list of length `9`. -/
def underfundWord : List Char := ['u', 'n', 'd', 'e', 'r', 'f', 'u', 'n', 'd']

/-- The minimal period of `"underfund"` is `6`. -/
theorem minimalPeriod_underfundWord : underfundWord.minimalPeriod = 6 :=
  minimalPeriod_eq_of_hasPeriod (by decide) (by decide)

/-- The word `"underfund"` is a `√2`-power: `|underfund| = 9 = ⌈6 * √2⌉`. -/
theorem isAlphaPower_underfundWord : IsAlphaPower (Real.sqrt 2) underfundWord := by
  rw [isAlphaPower_iff, minimalPeriod_underfundWord]
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hlow : (4 / 3 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhigh : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨by decide, h1, ?_⟩
  have hlen : underfundWord.length = 9 := rfl
  rw [hlen]
  symm
  rw [Int.ceil_eq_iff]
  push_cast
  constructor <;> linarith

end WordExponent

section PeriodLemmas

variable {α : Type*}

/-- Any suffix `u` of `w` of length at least `p` inherits period `p` from `w`. -/
theorem hasPeriod_of_suffix {u w : List α} {p : ℕ}
    (huw : u <:+ w) (hw : List.HasBoundedPeriod w p) (hpu : p ≤ u.length) :
    List.HasBoundedPeriod u p :=
  hw.infix huw.isInfix hpu

/-- If a word `w` has periods `p` and `q` with `p < q ≤ w.length`, then `w.drop p` has period
`q - p`. -/
theorem hasPeriod_drop_of_hasPeriod_lt {w : List α} {p q : ℕ}
    (hp : List.HasBoundedPeriod w p) (hq : List.HasBoundedPeriod w q)
    (hpq : p < q) (hqw : q ≤ w.length) :
    List.HasBoundedPeriod (w.drop p) (q - p) := by
  rw [List.hasBoundedPeriod_iff_getElem]
  refine ⟨by omega, by simp only [List.length_drop]; omega, fun i hi ↦ ?_⟩
  simp only [List.length_drop] at hi
  rw [List.getElem_drop, List.getElem_drop]
  have h1 : w[p + i] = w[i] := by
    simpa only [Nat.add_comm p i] using (hp.getElem_eq_add (i := i) (by omega)).symm
  have h2 : w[i] = w[i + q] := hq.getElem_eq_add (i := i) (by omega)
  have h3 : w[i + q] = w[p + (i + (q - p))] := by congr 1; omega
  exact h1.trans (h2.trans h3)

/-- If a word `w` has periods `p` and `q` with `p < q ≤ w.length`, then `w.take (w.length - p)`
has period `q - p`. -/
theorem hasPeriod_take_of_hasPeriod_lt {w : List α} {p q : ℕ}
    (hp : List.HasBoundedPeriod w p) (hq : List.HasBoundedPeriod w q)
    (hpq : p < q) (hqw : q ≤ w.length) :
    List.HasBoundedPeriod (w.take (w.length - p)) (q - p) := by
  rw [(List.hasBoundedPeriod_iff_take_eq_drop.mp hp).2.2]
  exact hasPeriod_drop_of_hasPeriod_lt hp hq hpq hqw

end PeriodLemmas

section FibonacciWordPrefixes

/-- The sequence `(X_n)_{n ≥ 1}` of finite Fibonacci words (`X_0 = []`, `X_1 = [true]`,
`X_2 = [false]`, and `X_n = X_{n-1} ++ X_{n-2}` for `n ≥ 3`), where `false` encodes `0` and
`true` encodes `1`. -/
@[expose]
def fibWordSeq : ℕ → List Bool
  | 0 => []
  | 1 => [true]
  | 2 => [false]
  | n + 3 => fibWordSeq (n + 2) ++ fibWordSeq (n + 1)

/-- Definitional unfolding of `fibWordSeq`. -/
theorem fibWordSeq_def (n : ℕ) :
    fibWordSeq n = match n with
      | 0 => []
      | 1 => [true]
      | 2 => [false]
      | m + 3 => fibWordSeq (m + 2) ++ fibWordSeq (m + 1) := by
  rcases n with _ | _ | _ | m <;> rfl

@[simp]
theorem fibWordSeq_zero : fibWordSeq 0 = [] := rfl

@[simp]
theorem fibWordSeq_one : fibWordSeq 1 = [true] := rfl

@[simp]
theorem fibWordSeq_two : fibWordSeq 2 = [false] := rfl

@[simp]
theorem fibWordSeq_three : fibWordSeq 3 = [false, true] := rfl

/-- Concatenation recurrence `X_{n+3} = X_{n+2} ++ X_{n+1}` for finite Fibonacci words. -/
theorem fibWordSeq_add_three (n : ℕ) :
    fibWordSeq (n + 3) = fibWordSeq (n + 2) ++ fibWordSeq (n + 1) :=
  rfl

/-- Concatenation recurrence `X_n = X_{n-1} ++ X_{n-2}` for `n ≥ 3`. -/
theorem fibWordSeq_sub_add_sub {n : ℕ} (hn : 3 ≤ n) :
    fibWordSeq n = fibWordSeq (n - 1) ++ fibWordSeq (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 3 + k = k + 3 by omega, show k + 3 - 1 = k + 2 by omega,
    show k + 3 - 2 = k + 1 by omega, fibWordSeq_add_three]

/-- For every `n : ℕ`, `fibWordSeq (n + 2)` coincides with the `n`-th substitution iterate
`List.fibonacciWordIter n`. -/
@[simp]
theorem fibWordSeq_add_two_eq_iter (n : ℕ) :
    fibWordSeq (n + 2) = List.fibonacciWordIter n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rfl
    · rfl
    · rw [show k + 2 + 2 = (k + 1) + 3 from rfl, fibWordSeq_add_three,
        ih (k + 1) (by omega), ih k (by omega), ← List.fibonacciWordIter_add_two]

/-- The length of `fibWordSeq n` is `Nat.fib n`. -/
@[simp]
theorem length_fibWordSeq (n : ℕ) : (fibWordSeq n).length = Nat.fib n := by
  rcases n with _ | _ | k
  · rfl
  · rfl
  · rw [fibWordSeq_add_two_eq_iter, List.length_fibonacciWordIter]

/-- For `n ≥ 2`, `fibWordSeq n` is a prefix of `fibWordSeq (n + 1)`. -/
theorem fibWordSeq_prefix_succ {n : ℕ} (hn : 2 ≤ n) :
    fibWordSeq n <+: fibWordSeq (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + k + 1 = (k + 1) + 2 by omega, show 2 + k = k + 2 by omega,
    fibWordSeq_add_two_eq_iter, fibWordSeq_add_two_eq_iter]
  exact List.fibonacciWordIter_prefix_succ k

/-- For `2 ≤ m ≤ n`, `fibWordSeq m` is a prefix of `fibWordSeq n`. -/
theorem fibWordSeq_prefix_of_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    fibWordSeq m <+: fibWordSeq n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [show 2 + k + d = (k + d) + 2 by omega, show 2 + k = k + 2 by omega,
    fibWordSeq_add_two_eq_iter, fibWordSeq_add_two_eq_iter]
  exact List.fibonacciWordIter_prefix_of_le (by omega)

/-- The prefix `\mathbf{f}[0..n-1]` of length `n` of the infinite Fibonacci word. -/
@[expose]
def fibPrefix (n : ℕ) : List Bool :=
  List.infPrefix List.fibonacciWord n

/-- Definitional unfolding of `fibPrefix`. -/
theorem fibPrefix_def (n : ℕ) : fibPrefix n = List.infPrefix List.fibonacciWord n :=
  rfl

@[simp]
theorem fibPrefix_zero : fibPrefix 0 = [] :=
  List.infPrefix_zero List.fibonacciWord

@[simp]
theorem fibPrefix_one : fibPrefix 1 = [false] := by
  rw [fibPrefix_def, List.infPrefix_one, List.fibonacciWord_zero]

@[simp]
theorem length_fibPrefix (n : ℕ) : (fibPrefix n).length = n :=
  List.length_infPrefix List.fibonacciWord n

@[simp]
theorem getElem_fibPrefix (n j : ℕ) (hj : j < (fibPrefix n).length) :
    (fibPrefix n)[j] = List.fibonacciWord j :=
  List.getElem_infPrefix List.fibonacciWord n j hj

@[simp]
theorem fibPrefix_take (n m : ℕ) : (fibPrefix n).take m = fibPrefix (min m n) :=
  List.infPrefix_take List.fibonacciWord n m

/-- If `m ≤ n`, then `fibPrefix m` is a prefix of `fibPrefix n`. -/
theorem fibPrefix_prefix_of_le {m n : ℕ} (h : m ≤ n) : fibPrefix m <+: fibPrefix n :=
  List.infPrefix_prefix_of_le h

/-- The prefix of length `8` of the Fibonacci word is `01001010`
(`[false, true, false, false, true, false, true, false]`). -/
theorem fibPrefix_eight :
    fibPrefix 8 = [false, true, false, false, true, false, true, false] := by
  decide

/-- For `n ≥ 2`, the prefix of `List.fibonacciWord` of length `F_n` equals `fibWordSeq n`. -/
theorem fibPrefix_fib_eq_fibWordSeq {n : ℕ} (hn : 2 ≤ n) :
    fibPrefix (Nat.fib n) = fibWordSeq n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + k = k + 2 by omega, fibPrefix_def, List.infPrefix_eq_ofFn,
    List.ofFn_fibonacciWord_eq_iter, fibWordSeq_add_two_eq_iter]

/-- For `n ≥ 2` and `m ≤ F_n`, `fibPrefix m` is the length-`m` prefix of `fibWordSeq n`. -/
theorem fibPrefix_eq_take_fibWordSeq {m n : ℕ} (hn : 2 ≤ n) (hm : m ≤ Nat.fib n) :
    fibPrefix m = (fibWordSeq n).take m := by
  rw [← fibPrefix_fib_eq_fibWordSeq hn, fibPrefix_take, Nat.min_eq_left hm]

end FibonacciWordPrefixes

section NearCommutativityAndDecomposition

private lemma two_le_fib_of_three_le {n : ℕ} (hn : 3 ≤ n) : 2 ≤ Nat.fib n :=
  Nat.fib_mono hn

private lemma length_fibWordSeq_add_one_append (k : ℕ) :
    (fibWordSeq (k + 1) ++ fibWordSeq k).length = Nat.fib (k + 2) := by
  rw [List.length_append, length_fibWordSeq, length_fibWordSeq, Nat.add_comm, ← Nat.fib_add_two]

private lemma length_fibWordSeq_append_add_one (k : ℕ) :
    (fibWordSeq k ++ fibWordSeq (k + 1)).length = Nat.fib (k + 2) := by
  rw [List.length_append, length_fibWordSeq, length_fibWordSeq, ← Nat.fib_add_two]

private lemma take_length_add {α : Type*} (l₁ l₂ : List α) (m : ℕ) :
    (l₁ ++ l₂).take (l₁.length + m) = l₁ ++ l₂.take m := by
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Near-commutativity of finite Fibonacci words: for `k ≥ 2`, `X_{k+1} ++ X_k` and
`X_k ++ X_{k+1}` agree on their prefixes of length `F_{k+2} - 2`. -/
theorem take_fibWordSeq_append_comm {k : ℕ} (hk : 2 ≤ k) :
    (fibWordSeq (k + 1) ++ fibWordSeq k).take (Nat.fib (k + 2) - 2) =
      (fibWordSeq k ++ fibWordSeq (k + 1)).take (Nat.fib (k + 2) - 2) := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hfib : 2 ≤ Nat.fib (k + 2) := two_le_fib_of_three_le (by omega)
    have hfib_add : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have hsplit : Nat.fib (k + 3) - 2 =
        (fibWordSeq (k + 1)).length + (Nat.fib (k + 2) - 2) := by
      rw [length_fibWordSeq]; omega
    have hrec : fibWordSeq (k + 1 + 1) = fibWordSeq (k + 1) ++ fibWordSeq k := by
      rw [show k + 1 + 1 = (k - 1) + 3 by omega, fibWordSeq_add_three,
        show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega]
    rw [hrec, List.append_assoc, hsplit, take_length_add, take_length_add, ih]

private lemma getElem_eq_of_list_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {idx : ℕ}
    (h1 : idx < l₁.length) (h2 : idx < l₂.length) : l₁[idx]'h1 = l₂[idx]'h2 := by
  subst h; rfl

/-- For `k ≥ 2`, `X_{k+1} ++ X_k` and `X_k ++ X_{k+1}` differ at index `F_{k+2} - 2`. -/
theorem getElem_fibWordSeq_append_sub_two_ne {k : ℕ} (hk : 2 ≤ k) :
    (fibWordSeq (k + 1) ++ fibWordSeq k)[Nat.fib (k + 2) - 2]'(by
        rw [length_fibWordSeq_add_one_append]
        have := two_le_fib_of_three_le (n := k + 2) (by omega); omega) ≠
      (fibWordSeq k ++ fibWordSeq (k + 1))[Nat.fib (k + 2) - 2]'(by
        rw [length_fibWordSeq_append_add_one]
        have := two_le_fib_of_three_le (n := k + 2) (by omega); omega) := by
  induction k, hk using Nat.le_induction with
  | base =>
    change (fibWordSeq 3 ++ fibWordSeq 2)[1] ≠ (fibWordSeq 2 ++ fibWordSeq 3)[1]
    decide
  | succ k hk ih =>
    have hfib : 2 ≤ Nat.fib (k + 2) := two_le_fib_of_three_le (by omega)
    have hfib3 : 2 ≤ Nat.fib (k + 1 + 2) := two_le_fib_of_three_le (by omega)
    have hfib_add : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have hle : (fibWordSeq (k + 1)).length ≤ Nat.fib (k + 3) - 2 := by
      rw [length_fibWordSeq]; omega
    have hsub : Nat.fib (k + 3) - 2 - (fibWordSeq (k + 1)).length = Nat.fib (k + 2) - 2 := by
      rw [length_fibWordSeq]; omega
    have hrec : fibWordSeq (k + 1 + 1) = fibWordSeq (k + 1) ++ fibWordSeq k := by
      simpa using fibWordSeq_sub_add_sub (n := k + 2) (by omega)
    have hL : (fibWordSeq (k + 1 + 1) ++ fibWordSeq (k + 1))[Nat.fib (k + 3) - 2]'(by
        rw [length_fibWordSeq_add_one_append]; exact Nat.sub_lt (by omega) (by omega)) =
      (fibWordSeq k ++ fibWordSeq (k + 1))[Nat.fib (k + 2) - 2]'(by
        rw [length_fibWordSeq_append_add_one]; omega) := by
      refine (getElem_eq_of_list_eq
        (l₂ := fibWordSeq (k + 1) ++ (fibWordSeq k ++ fibWordSeq (k + 1)))
        (by rw [hrec, List.append_assoc]) _ (by
          rw [List.length_append, length_fibWordSeq, length_fibWordSeq_append_add_one]
          omega)).trans ?_
      rw [List.getElem_append_right hle]
      congr 1
    have hR : (fibWordSeq (k + 1) ++ fibWordSeq (k + 1 + 1))[Nat.fib (k + 3) - 2]'(by
        rw [length_fibWordSeq_append_add_one]; exact Nat.sub_lt (by omega) (by omega)) =
      (fibWordSeq (k + 1) ++ fibWordSeq k)[Nat.fib (k + 2) - 2]'(by
        rw [length_fibWordSeq_add_one_append]; omega) := by
      refine (getElem_eq_of_list_eq
        (l₂ := fibWordSeq (k + 1) ++ (fibWordSeq (k + 1) ++ fibWordSeq k))
        (by rw [hrec]) _ (by
          rw [List.length_append, length_fibWordSeq, length_fibWordSeq_add_one_append]
          omega)).trans ?_
      rw [List.getElem_append_right hle]
      congr 1
    rw [hL, hR]
    exact ih.symm

/-- For `k ≥ 2`, `X_{k+1} ++ X_k` and `X_k ++ X_{k+1}` differ at their final index
`F_{k+2} - 1`. -/
theorem getElem_fibWordSeq_append_sub_one_ne {k : ℕ} (hk : 2 ≤ k) :
    (fibWordSeq (k + 1) ++ fibWordSeq k)[Nat.fib (k + 2) - 1]'(by
        rw [length_fibWordSeq_add_one_append]
        have := two_le_fib_of_three_le (n := k + 2) (by omega); omega) ≠
      (fibWordSeq k ++ fibWordSeq (k + 1))[Nat.fib (k + 2) - 1]'(by
        rw [length_fibWordSeq_append_add_one]
        have := two_le_fib_of_three_le (n := k + 2) (by omega); omega) := by
  induction k, hk using Nat.le_induction with
  | base =>
    change (fibWordSeq 3 ++ fibWordSeq 2)[2] ≠ (fibWordSeq 2 ++ fibWordSeq 3)[2]
    decide
  | succ k hk ih =>
    have hfib : 2 ≤ Nat.fib (k + 2) := two_le_fib_of_three_le (by omega)
    have hfib3 : 2 ≤ Nat.fib (k + 1 + 2) := two_le_fib_of_three_le (by omega)
    have hfib_add : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have hle : (fibWordSeq (k + 1)).length ≤ Nat.fib (k + 3) - 1 := by
      rw [length_fibWordSeq]; omega
    have hsub : Nat.fib (k + 3) - 1 - (fibWordSeq (k + 1)).length = Nat.fib (k + 2) - 1 := by
      rw [length_fibWordSeq]; omega
    have hrec : fibWordSeq (k + 1 + 1) = fibWordSeq (k + 1) ++ fibWordSeq k := by
      simpa using fibWordSeq_sub_add_sub (n := k + 2) (by omega)
    have hL : (fibWordSeq (k + 1 + 1) ++ fibWordSeq (k + 1))[Nat.fib (k + 3) - 1]'(by
        rw [length_fibWordSeq_add_one_append]; exact Nat.sub_lt (by omega) (by omega)) =
      (fibWordSeq k ++ fibWordSeq (k + 1))[Nat.fib (k + 2) - 1]'(by
        rw [length_fibWordSeq_append_add_one]; omega) := by
      refine (getElem_eq_of_list_eq
        (l₂ := fibWordSeq (k + 1) ++ (fibWordSeq k ++ fibWordSeq (k + 1)))
        (by rw [hrec, List.append_assoc]) _ (by
          rw [List.length_append, length_fibWordSeq, length_fibWordSeq_append_add_one]
          omega)).trans ?_
      rw [List.getElem_append_right hle]
      congr 1
    have hR : (fibWordSeq (k + 1) ++ fibWordSeq (k + 1 + 1))[Nat.fib (k + 3) - 1]'(by
        rw [length_fibWordSeq_append_add_one]; exact Nat.sub_lt (by omega) (by omega)) =
      (fibWordSeq (k + 1) ++ fibWordSeq k)[Nat.fib (k + 2) - 1]'(by
        rw [length_fibWordSeq_add_one_append]; omega) := by
      refine (getElem_eq_of_list_eq
        (l₂ := fibWordSeq (k + 1) ++ (fibWordSeq (k + 1) ++ fibWordSeq k))
        (by rw [hrec]) _ (by
          rw [List.length_append, length_fibWordSeq, length_fibWordSeq_add_one_append]
          omega)).trans ?_
      rw [List.getElem_append_right hle]
      congr 1
    rw [hL, hR]
    exact ih.symm

/-- Fundamental prefix decomposition: for `i ≥ 5` and `2 ≤ d ≤ F_{i-1}`,
`fibPrefix (F_i - d) = X_{i-2} ++ fibPrefix (F_{i-1} - d)`. -/
theorem fibPrefix_sub_eq_append {i d : ℕ} (hi : 5 ≤ i) (hd2 : 2 ≤ d) (hd : d ≤ Nat.fib (i - 1)) :
    fibPrefix (Nat.fib i - d) = fibWordSeq (i - 2) ++ fibPrefix (Nat.fib (i - 1) - d) := by
  set k := i - 2
  have hk : 3 ≤ k := by omega
  have hi1_eq : i - 1 = k + 1 := by omega
  have hi_eq : i = k + 2 := by omega
  rw [hi1_eq] at hd ⊢
  rw [hi_eq]
  have hrec : fibWordSeq (k + 2) = fibWordSeq (k + 1) ++ fibWordSeq k := by
    simpa using fibWordSeq_sub_add_sub (n := k + 2) (by omega)
  rw [fibPrefix_eq_take_fibWordSeq (n := k + 2) (by omega) (Nat.sub_le _ _), hrec]
  have hmin : min (Nat.fib (k + 2) - d) (Nat.fib (k + 2) - 2) = Nat.fib (k + 2) - d :=
    Nat.min_eq_left (by omega)
  have hcomm := congrArg (List.take (Nat.fib (k + 2) - d))
    (take_fibWordSeq_append_comm (k := k) (by omega))
  simp only [List.take_take, hmin] at hcomm
  have hfib_add : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  rw [hcomm, show Nat.fib (k + 2) - d = (fibWordSeq k).length + (Nat.fib (k + 1) - d) by
      rw [length_fibWordSeq]; omega,
    take_length_add, ← fibPrefix_eq_take_fibWordSeq (by omega) (Nat.sub_le _ _)]

/-- For `4 ≤ k ≤ i` and `2 ≤ d ≤ F_k`, `fibPrefix (F_k - d)` is a suffix of
`fibPrefix (F_i - d)`. -/
theorem fibPrefix_sub_isSuffix {i k d : ℕ} (hk : 4 ≤ k) (hki : k ≤ i)
    (hd2 : 2 ≤ d) (hd : d ≤ Nat.fib k) :
    fibPrefix (Nat.fib k - d) <:+ fibPrefix (Nat.fib i - d) := by
  induction i, hki using Nat.le_induction with
  | base => exact List.suffix_rfl
  | succ i hki ih =>
    have hd_i : d ≤ Nat.fib i := hd.trans (Nat.fib_mono hki)
    rw [fibPrefix_sub_eq_append (i := i + 1) (by omega) hd2 (by simpa using hd_i)]
    exact ih.trans (List.suffix_append _ _)

end NearCommutativityAndDecomposition

section PeriodicSuffixesAndSets

/-- Periodic suffix predicate asserting that `fibPrefix n` has a suffix of length `x` with positive
period `y`. -/
def HasPeriodicSuffix (n x y : ℕ) : Prop :=
  x ≤ n ∧ List.HasBoundedPeriod ((fibPrefix n).drop (n - x)) y

/-- Definitional unfolding of `HasPeriodicSuffix`. -/
theorem hasPeriodicSuffix_def (n x y : ℕ) :
    HasPeriodicSuffix n x y = (x ≤ n ∧ List.HasBoundedPeriod ((fibPrefix n).drop (n - x)) y) := by
  rfl

@[simp, grind =]
theorem hasPeriodicSuffix_iff {n x y : ℕ} :
    HasPeriodicSuffix n x y ↔ x ≤ n ∧ List.HasBoundedPeriod ((fibPrefix n).drop (n - x)) y := by
  rfl

/-- Decidability of `HasPeriodicSuffix n x y`. -/
instance instDecidableHasPeriodicSuffix (n x y : ℕ) : Decidable (HasPeriodicSuffix n x y) := by
  rw [hasPeriodicSuffix_def]
  infer_instance

/-- The largest exponent `e(n)` of a nonempty suffix of `fibPrefix n = \mathbf{f}[0..n-1]`. -/
noncomputable def maxSuffixExponent (n : ℕ) : ℝ :=
  sSup (wordExponent '' {s : List Bool | s ≠ [] ∧ s <:+ fibPrefix n})

/-- Definitional unfolding of `maxSuffixExponent`. -/
theorem maxSuffixExponent_def (n : ℕ) :
    maxSuffixExponent n = sSup (wordExponent '' {s : List Bool | s ≠ [] ∧ s <:+ fibPrefix n}) := by
  rfl

private lemma finite_nonemptySuffixes (n : ℕ) :
    {s : List Bool | s ≠ [] ∧ s <:+ fibPrefix n}.Finite := by
  refine ((Set.finite_Icc 1 n).image (fun x ↦ (fibPrefix n).drop (n - x))).subset ?_
  rintro s ⟨hs, l, hls⟩
  have hlen := congrArg List.length hls
  simp only [List.length_append, length_fibPrefix] at hlen
  have hs_pos : 1 ≤ s.length := List.length_pos_of_ne_nil hs
  refine ⟨s.length, Set.mem_Icc.mpr ⟨hs_pos, by omega⟩, ?_⟩
  dsimp only
  rw [← hls, show n - s.length = l.length by omega, List.drop_left]

private lemma nonempty_nonemptySuffixes {n : ℕ} (hn : 1 ≤ n) :
    {s : List Bool | s ≠ [] ∧ s <:+ fibPrefix n}.Nonempty :=
  ⟨fibPrefix n, List.ne_nil_of_length_pos (by rw [length_fibPrefix]; omega), List.suffix_rfl⟩

/-- Every nonempty suffix `s` of `fibPrefix n` has exponent at most `maxSuffixExponent n`. -/
theorem wordExponent_le_maxSuffixExponent {n : ℕ} {s : List Bool}
    (hs : s ≠ []) (hsuff : s <:+ fibPrefix n) :
    wordExponent s ≤ maxSuffixExponent n := by
  rw [maxSuffixExponent_def]
  exact le_csSup ((finite_nonemptySuffixes n).image wordExponent).bddAbove ⟨s, ⟨hs, hsuff⟩, rfl⟩

/-- If `fibPrefix n` has a suffix of length `x` with period `y`, then
`x / y ≤ maxSuffixExponent n`. -/
theorem div_le_maxSuffixExponent_of_hasPeriodicSuffix {n x y : ℕ}
    (h : HasPeriodicSuffix n x y) :
    (x : ℝ) / (y : ℝ) ≤ maxSuffixExponent n := by
  rcases hasPeriodicSuffix_iff.mp h with ⟨hxn, hper⟩
  set s := (fibPrefix n).drop (n - x)
  have hslen : s.length = x := by simp only [s, List.length_drop, length_fibPrefix]; omega
  have hs_ne : s ≠ [] := List.ne_nil_of_length_pos (hper.pos.trans_le hper.le_length)
  have h1 : (x : ℝ) / (y : ℝ) ≤ wordExponent s := by
    rw [← hslen]
    exact div_le_wordExponent_of_hasPeriod hper
  exact h1.trans (wordExponent_le_maxSuffixExponent hs_ne (List.drop_suffix _ _))

/-- For `n ≥ 1`, the supremum `maxSuffixExponent n` is attained by some nonempty suffix `s` of
`fibPrefix n`. -/
theorem exists_suffix_wordExponent_eq_maxSuffixExponent {n : ℕ} (hn : 1 ≤ n) :
    ∃ s : List Bool, s ≠ [] ∧ s <:+ fibPrefix n ∧ wordExponent s = maxSuffixExponent n := by
  rw [maxSuffixExponent_def]
  have hmem := Set.Nonempty.csSup_mem
    ((nonempty_nonemptySuffixes hn).image wordExponent)
    ((finite_nonemptySuffixes n).image wordExponent)
  rcases hmem with ⟨s, ⟨hs, hsuff⟩, hval⟩
  exact ⟨s, hs, hsuff, hval⟩

/-- For `n ≥ 1`, `γ ≤ maxSuffixExponent n` if and only if some nonempty suffix `s` of
`fibPrefix n` satisfies `γ ≤ wordExponent s`. -/
theorem le_maxSuffixExponent_iff {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} :
    γ ≤ maxSuffixExponent n ↔
      ∃ s : List Bool, s ≠ [] ∧ s <:+ fibPrefix n ∧ γ ≤ wordExponent s := by
  constructor
  · intro hγ
    obtain ⟨s, hs, hsuff, heq⟩ := exists_suffix_wordExponent_eq_maxSuffixExponent hn
    exact ⟨s, hs, hsuff, heq ▸ hγ⟩
  · rintro ⟨s, hs, hsuff, hγ⟩
    exact hγ.trans (wordExponent_le_maxSuffixExponent hs hsuff)

/-- For `n ≥ 1`, `γ < maxSuffixExponent n` if and only if `fibPrefix n` has a suffix of length `x`
with period `y` such that `γ < x / y`. -/
theorem lt_maxSuffixExponent_iff_exists_hasPeriodicSuffix {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} :
    γ < maxSuffixExponent n ↔
      ∃ x y : ℕ, HasPeriodicSuffix n x y ∧ γ < (x : ℝ) / (y : ℝ) := by
  constructor
  · intro hγ
    obtain ⟨s, hs, ⟨l, hls⟩, heq⟩ := exists_suffix_wordExponent_eq_maxSuffixExponent hn
    have hlen := congrArg List.length hls
    simp only [List.length_append, length_fibPrefix] at hlen
    have hs_drop : (fibPrefix n).drop (n - s.length) = s := by
      rw [← hls, show n - s.length = l.length by omega, List.drop_left]
    have hper : List.HasBoundedPeriod s s.minimalPeriod :=
      List.hasBoundedPeriod_minimalPeriod
        ⟨s.length, List.hasBoundedPeriod_length (List.length_pos_of_ne_nil hs)⟩
    refine ⟨s.length, s.minimalPeriod,
      hasPeriodicSuffix_iff.mpr ⟨by omega, hs_drop.symm ▸ hper⟩, ?_⟩
    rwa [← wordExponent_def, heq]
  · rintro ⟨x, y, hper, hγ⟩
    exact hγ.trans_le (div_le_maxSuffixExponent_of_hasPeriodicSuffix hper)

/-- The threshold set `M_γ = {n ≥ 1 | e(n) ≥ γ}` of positive prefix lengths whose maximum suffix
exponent is at least `γ`. -/
def thresholdSet (γ : ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ γ ≤ maxSuffixExponent n}

/-- Definitional unfolding of `thresholdSet`. -/
theorem thresholdSet_def (γ : ℝ) :
    thresholdSet γ = {n : ℕ | 1 ≤ n ∧ γ ≤ maxSuffixExponent n} := by
  rfl

@[simp, grind =]
theorem mem_thresholdSet_iff {n : ℕ} {γ : ℝ} :
    n ∈ thresholdSet γ ↔ 1 ≤ n ∧ γ ≤ maxSuffixExponent n := by
  rfl

/-- The set `G` of positive prefix lengths `n` for which `fibPrefix n` has a suffix of exponent
strictly greater than `φ^2`. -/
def goodSet : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ Real.goldenRatio ^ 2 < maxSuffixExponent n}

/-- Definitional unfolding of `goodSet`. -/
theorem goodSet_def :
    goodSet = {n : ℕ | 1 ≤ n ∧ Real.goldenRatio ^ 2 < maxSuffixExponent n} := by
  rfl

@[simp, grind =]
theorem mem_goodSet_iff {n : ℕ} :
    n ∈ goodSet ↔ 1 ≤ n ∧ Real.goldenRatio ^ 2 < maxSuffixExponent n := by
  rfl

/-- The empty prefix length `0` does not belong to `goodSet`. -/
theorem zero_not_mem_goodSet : 0 ∉ goodSet := by
  simp

/-- The prefix of length `1` has maximum suffix exponent `1`, so `1 ∉ goodSet`. -/
theorem one_not_mem_goodSet : 1 ∉ goodSet := by
  rw [mem_goodSet_iff, not_and_or]
  right
  push Not
  obtain ⟨s, hs, hsuff, heq⟩ := exists_suffix_wordExponent_eq_maxSuffixExponent le_rfl
  rw [← heq, wordExponent_def]
  have hslen : s.length ≤ 1 := by
    have := hsuff.length_le; rwa [length_fibPrefix] at this
  have hsper : 1 ≤ s.minimalPeriod := List.minimalPeriod_pos hs
  have h1 : (s.length : ℝ) / (s.minimalPeriod : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hsper)]
    exact_mod_cast hslen.trans hsper
  linarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

/-- Because `φ^2 = φ + 1` is irrational while every suffix exponent `|s| / \mathrm{per}(s)` is
rational, `goodSet` coincides with `thresholdSet (Real.goldenRatio ^ 2)`. -/
theorem goodSet_eq_thresholdSet : goodSet = thresholdSet (Real.goldenRatio ^ 2) := by
  ext n
  simp only [mem_goodSet_iff, mem_thresholdSet_iff, and_congr_right_iff]
  intro hn
  refine ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle ?_⟩
  intro heq
  obtain ⟨s, _, _, hs_eq⟩ := exists_suffix_wordExponent_eq_maxSuffixExponent hn
  have hirr : Irrational (Real.goldenRatio ^ 2) := by
    rw [Real.goldenRatio_sq]
    simpa using Real.goldenRatio_irrational.add_ratCast 1
  apply hirr
  refine ⟨(s.length : ℚ) / (s.minimalPeriod : ℚ), ?_⟩
  push_cast
  rw [← wordExponent_def, hs_eq, heq]

/-- Characterization of `goodSet` in terms of `HasPeriodicSuffix`: `n ∈ goodSet` iff `fibPrefix n`
has a suffix of length `x` and period `y` with `φ^2 < x / y`. -/
theorem mem_goodSet_iff_exists_hasPeriodicSuffix {n : ℕ} :
    n ∈ goodSet ↔
      ∃ x y : ℕ, HasPeriodicSuffix n x y ∧ Real.goldenRatio ^ 2 < (x : ℝ) / (y : ℝ) := by
  rw [mem_goodSet_iff]
  constructor
  · rintro ⟨hn, hlt⟩
    exact (lt_maxSuffixExponent_iff_exists_hasPeriodicSuffix hn).mp hlt
  · rintro ⟨x, y, hxy, hlt⟩
    have hxy' := hasPeriodicSuffix_iff.mp hxy
    have hpos : 1 ≤ y := hxy'.2.pos
    have hle := hxy'.2.le_length
    simp only [List.length_drop, length_fibPrefix] at hle
    have hn : 1 ≤ n := by have := hxy'.1; omega
    exact ⟨hn, (lt_maxSuffixExponent_iff_exists_hasPeriodicSuffix hn).mpr ⟨x, y, hxy, hlt⟩⟩

/-- The first exceptional set
`B_1 = {n | ∃ i ≥ 5, ∃ j, 3 ≤ j ≤ i - 2 ∧ n = F_i - F_j - 1}`. -/
def badSet1 : Set ℕ :=
  {n : ℕ | ∃ i ≥ 5, ∃ j, 3 ≤ j ∧ j ≤ i - 2 ∧ n = Nat.fib i - Nat.fib j - 1}

/-- Definitional unfolding of `badSet1`. -/
theorem badSet1_def :
    badSet1 = {n : ℕ | ∃ i ≥ 5, ∃ j, 3 ≤ j ∧ j ≤ i - 2 ∧ n = Nat.fib i - Nat.fib j - 1} := by
  rfl

@[simp, grind =]
theorem mem_badSet1_iff {n : ℕ} :
    n ∈ badSet1 ↔ ∃ i ≥ 5, ∃ j, 3 ≤ j ∧ j ≤ i - 2 ∧ n = Nat.fib i - Nat.fib j - 1 := by
  rfl

/-- The second exceptional set
`B_2 = {n | ∃ i ≥ 5, ∃ j, 1 ≤ j ≤ (i - 3) / 2 ∧ n = F_i - F_{2j+1}}`. -/
def badSet2 : Set ℕ :=
  {n : ℕ | ∃ i ≥ 5, ∃ j, 1 ≤ j ∧ j ≤ (i - 3) / 2 ∧ n = Nat.fib i - Nat.fib (2 * j + 1)}

/-- Definitional unfolding of `badSet2`. -/
theorem badSet2_def :
    badSet2 =
      {n : ℕ | ∃ i ≥ 5, ∃ j, 1 ≤ j ∧ j ≤ (i - 3) / 2 ∧ n = Nat.fib i - Nat.fib (2 * j + 1)} := by
  rfl

@[simp, grind =]
theorem mem_badSet2_iff {n : ℕ} :
    n ∈ badSet2 ↔ ∃ i ≥ 5, ∃ j, 1 ≤ j ∧ j ≤ (i - 3) / 2 ∧ n = Nat.fib i - Nat.fib (2 * j + 1) := by
  rfl

/-- Predicate asserting that `x` is a positive Fibonacci number (`x = F_k` for some `k ≥ 1`). -/
def IsFibPos (x : ℕ) : Prop :=
  ∃ k ≥ 1, x = Nat.fib k

/-- Definitional unfolding of `IsFibPos`. -/
theorem isFibPos_def (x : ℕ) : IsFibPos x = (∃ k ≥ 1, x = Nat.fib k) := by
  rfl

@[simp, grind =]
theorem isFibPos_iff {x : ℕ} : IsFibPos x ↔ ∃ k ≥ 1, x = Nat.fib k := by
  rfl

/-- Predicate asserting that `y` is an odd-indexed Fibonacci number (`y = F_{2j+1}`). -/
def IsOddFibPos (y : ℕ) : Prop :=
  ∃ j, y = Nat.fib (2 * j + 1)

/-- Definitional unfolding of `IsOddFibPos`. -/
theorem isOddFibPos_def (y : ℕ) : IsOddFibPos y = (∃ j, y = Nat.fib (2 * j + 1)) := by
  rfl

@[simp, grind =]
theorem isOddFibPos_iff {y : ℕ} : IsOddFibPos y ↔ ∃ j, y = Nat.fib (2 * j + 1) := by
  rfl

private lemma three_le_and_add_two_le_iff_two_mul_fib_lt {i k : ℕ} :
    (3 ≤ k ∧ k + 2 ≤ i) ↔ (2 ≤ Nat.fib k ∧ 2 * Nat.fib k < Nat.fib i) := by
  constructor
  · rintro ⟨hk, hki⟩
    have h2 : 2 ≤ Nat.fib k := Nat.fib_mono hk
    have hlt : Nat.fib k < Nat.fib (k + 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
      rw [show 2 + m + 1 = (m + 1) + 2 by omega, show 2 + m = m + 2 by omega]
      exact Nat.fib_add_two_strictMono (Nat.lt_succ_self m)
    have hfib : Nat.fib (k + 2) ≤ Nat.fib i := Nat.fib_mono hki
    have hfib_add : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    exact ⟨h2, by omega⟩
  · rintro ⟨h2, hlt⟩
    have hk : 3 ≤ k := by
      by_contra hlt3
      have hle2 : k ≤ 2 := by omega
      have : Nat.fib k ≤ Nat.fib 2 := Nat.fib_mono hle2
      change Nat.fib k ≤ 1 at this
      omega
    have hki : k + 2 ≤ i := by
      by_contra hlt_i
      have hle_i : i ≤ k + 1 := by omega
      have hfib_le : Nat.fib i ≤ Nat.fib (k + 1) := Nat.fib_mono hle_i
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hfib_add : Nat.fib (3 + m + 1) = Nat.fib (m + 2) + Nat.fib (3 + m) := by
        rw [show 3 + m + 1 = (m + 2) + 2 by omega, Nat.fib_add_two,
          show m + 2 + 1 = 3 + m by omega]
      have hmono : Nat.fib (m + 2) ≤ Nat.fib (3 + m) := Nat.fib_mono (by omega)
      omega
    exact ⟨hk, hki⟩

/-- First-order characterization of `badSet1` in terms of positive Fibonacci numbers `x, y`
satisfying `2 * y < x`, `2 ≤ y`, and `n + 1 + y = x`. -/
theorem mem_badSet1_iff_walnut (n : ℕ) :
    n ∈ badSet1 ↔
      ∃ x y : ℕ, IsFibPos x ∧ IsFibPos y ∧ 2 * y < x ∧ 2 ≤ y ∧ n + 1 + y = x := by
  simp only [mem_badSet1_iff, isFibPos_iff]
  constructor
  · rintro ⟨i, hi, j, hj3, hji, rfl⟩
    obtain ⟨h2, hlt⟩ :=
      three_le_and_add_two_le_iff_two_mul_fib_lt (i := i) (k := j).mp ⟨hj3, by omega⟩
    exact ⟨Nat.fib i, Nat.fib j, ⟨i, by omega, rfl⟩, ⟨j, by omega, rfl⟩, hlt, h2, by omega⟩
  · rintro ⟨x, y, ⟨i, _, rfl⟩, ⟨j, _, rfl⟩, hlt, h2, hsum⟩
    obtain ⟨hj3, hji⟩ :=
      three_le_and_add_two_le_iff_two_mul_fib_lt (i := i) (k := j).mpr ⟨h2, hlt⟩
    exact ⟨i, by omega, j, hj3, by omega, by omega⟩

/-- First-order characterization of `badSet2` in terms of a positive Fibonacci number `x` and an
odd-indexed Fibonacci number `y` satisfying `2 * y < x`, `y ≤ n`, `2 ≤ y`, and `n + y = x`. -/
theorem mem_badSet2_iff_walnut (n : ℕ) :
    n ∈ badSet2 ↔
      ∃ x y : ℕ, IsFibPos x ∧ IsOddFibPos y ∧ 2 * y < x ∧ y ≤ n ∧ 2 ≤ y ∧ n + y = x := by
  simp only [mem_badSet2_iff, isFibPos_iff, isOddFibPos_iff]
  constructor
  · rintro ⟨i, hi, j, hj1, hji, rfl⟩
    obtain ⟨h2, hlt⟩ :=
      three_le_and_add_two_le_iff_two_mul_fib_lt (i := i) (k := 2 * j + 1).mp ⟨by omega, by omega⟩
    exact ⟨Nat.fib i, Nat.fib (2 * j + 1), ⟨i, by omega, rfl⟩, ⟨j, rfl⟩,
      hlt, by omega, h2, by omega⟩
  · rintro ⟨x, y, ⟨i, _, rfl⟩, ⟨j, rfl⟩, hlt, _, h2, hsum⟩
    obtain ⟨hj3, hji⟩ :=
      three_le_and_add_two_le_iff_two_mul_fib_lt (i := i) (k := 2 * j + 1).mpr ⟨h2, hlt⟩
    exact ⟨i, by omega, j, by omega, by omega, by omega⟩

end PeriodicSuffixesAndSets

end Papers.arxiv_2302_04640
