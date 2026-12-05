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

/-!
# Window Functions and Prefix-Generation Algorithms for Block-Counting Sequences

This module formalizes the window-function construction and iterative prefix-generation algorithms
for base-`m` modular block-counting sequences `blockCountMod m w` ($a_{m;w}$) from Section 2 of
Antoine Abram, Yining Hu, and Shuo Li, *"Block-counting sequences are
not purely morphic"* (`arXiv:2304.14595v1`), in `namespace Papers.arxiv_2304_14595`:

1. **Window parameters and window shift operator**: `windowAlpha`, `windowBeta`, and `windowPhi`,
   with bounds `0 ≤ windowAlpha w < windowBeta w ≤ 1`, integer scaling (`windowInterval_pow_iff`),
   and radix-prefix equivalence (`windowInterval_pow_iff_isPrefix_paddedWord`).
2. **Non-zero-word prefix iteration**: `windowInitWord` and `nonZeroWindowIter`
   ($u_{k+1} = u_k^x \phi_w(u_k) u_k^{m-x-1}$), prefix convergence
   `isSequencePrefix_nonZeroWindowIter`, pointwise stabilization, and the Rudin–Shapiro iterates
   `rudinShapiro_nonZeroWindowIter_values`.
3. **Zero-word block recurrences, statement discrepancies, and repaired prefix generation**:
   radix shift invariance `blockCount_add_mul_pow_succ_eq`, unit increment bounds
   `blockCount_le_blockCount_add_pow_and_sub_le_one`, unshifted-window counterexample
   `not_lem_zeroBlock_part3_unshifted` and shifted characterization
   `blockCount_add_pow_sub_eq_one_iff`, all-zero initial-block counterexample
   `not_prop_block0_allZero_length_two`, repaired concatenation algorithm
   `isSequencePrefix_zeroWindowConcatPrefix`, and $a_{2;01}$ blocks
   `a2_zeroOne_zeroWindow_values`.

## Main declarations

- `Papers.arxiv_2304_14595.windowAlpha`, `Papers.arxiv_2304_14595.windowBeta`,
  `Papers.arxiv_2304_14595.windowPhi`, `Papers.arxiv_2304_14595.windowAlpha_nonneg`,
  `Papers.arxiv_2304_14595.windowAlpha_lt_windowBeta`,
  `Papers.arxiv_2304_14595.windowBeta_le_one`,
  `Papers.arxiv_2304_14595.windowInterval_pow_iff`,
  `Papers.arxiv_2304_14595.windowInterval_pow_iff_isPrefix_paddedWord`.
- `Papers.arxiv_2304_14595.windowInitWord`, `Papers.arxiv_2304_14595.nonZeroWindowIter`,
  `Papers.arxiv_2304_14595.length_nonZeroWindowIter`,
  `Papers.arxiv_2304_14595.blockCount_add_mul_pow_nonZeroHead`,
  `Papers.arxiv_2304_14595.isSequencePrefix_nonZeroWindowIter`,
  `Papers.arxiv_2304_14595.nonZeroWindowIter_getElem_eventually`,
  `Papers.arxiv_2304_14595.nonZeroWindowIter_getElem?_of_le`,
  `Papers.arxiv_2304_14595.rudinShapiro_nonZeroWindowIter_values`.
- `Papers.arxiv_2304_14595.blockCount_add_mul_pow_succ_eq`,
  `Papers.arxiv_2304_14595.blockCount_le_blockCount_add_pow_and_sub_le_one`,
  `Papers.arxiv_2304_14595.not_windowInterval_of_pow_le`,
  `Papers.arxiv_2304_14595.not_lem_zeroBlock_part3_unshifted`,
  `Papers.arxiv_2304_14595.blockCount_add_pow_sub_eq_one_imp`,
  `Papers.arxiv_2304_14595.blockCount_add_pow_sub_eq_one_iff`.
- `Papers.arxiv_2304_14595.zeroWindowIter`, `Papers.arxiv_2304_14595.zeroWindowBlock`,
  `Papers.arxiv_2304_14595.zeroWindowHeadBlock`,
  `Papers.arxiv_2304_14595.zeroWindowConcatPrefix`,
  `Papers.arxiv_2304_14595.not_isSequencePrefix_windowInitWord_of_allZero`,
  `Papers.arxiv_2304_14595.not_prop_block0_allZero_length_two`,
  `Papers.arxiv_2304_14595.isSequencePrefix_zeroWindowConcatPrefix`,
  `Papers.arxiv_2304_14595.zeroWindowConcatPrefix_getElem_eventually`,
  `Papers.arxiv_2304_14595.zeroWindowConcatPrefix_getElem?_of_le`,
  `Papers.arxiv_2304_14595.a2_zeroOne_zeroWindow_values`.

## Source correspondence

- `Preliminaries.tex` (`arXiv:2304.14595v1`, Section 2): window parameters/operator (lines
  4–11), `\label{prop:blockx}` (lines
  16–27), `\label{exa_3}` (lines 46–52), `\label{prop:block0}` (lines 56–69), `\label{lem:0block}`
  (lines 71–79), and the $a_{2;01}$ example (lines 103–110).

## Formalization Notes

1. In `\label{lem:0block}` part (3) (`Preliminaries.tex`, lines 78 and 87), $\beta_w \le 1$ implies
   $\beta_w m^k \le m^k \le r$, so the unshifted inequality $\alpha_w m^k \le r < \beta_w m^k$
   never holds (`not_windowInterval_of_pow_le`, `not_lem_zeroBlock_part3_unshifted`). The intended
   condition applies to $r - (m - 1) m^k$ (`blockCount_add_pow_sub_eq_one_imp`,
   `blockCount_add_pow_sub_eq_one_iff`).
2. In `\label{prop:block0}` (`Preliminaries.tex`, line 68), setting $w_{-1} = u_0$ for $w = 0^{|w|}$
   with $|w| \ge 2$ gives $u_0[0] = 1 \neq 0 = a_{m;w}(0)$
   (`not_isSequencePrefix_windowInitWord_of_allZero`, `not_prop_block0_allZero_length_two`).
   Using $w_{-1} = u_0$ only when $w = [0]$ repairs the theorem
   (`isSequencePrefix_zeroWindowConcatPrefix`).
-/

public section

namespace Papers.arxiv_2304_14595

open Computability InfiniteWord TauCeti

/-! ### 1. Window Parameters and Window Shift Operator -/

section WindowOperator

/-- Left endpoint `α_w = (w.tail)_m / m ^ (|w| - 1)` of the window interval associated to a base-`m`
pattern word `w : List (Fin m)`. -/
def windowAlpha {m : ℕ} (w : List (Fin m)) : ℚ :=
  (wordValue w.tail : ℚ) / (m : ℚ) ^ (w.length - 1)

theorem windowAlpha_def {m : ℕ} (w : List (Fin m)) :
    windowAlpha w = (wordValue w.tail : ℚ) / (m : ℚ) ^ (w.length - 1) := by rfl

/-- Right endpoint `β_w = ((w.tail)_m + 1) / m ^ (|w| - 1)` of the window interval associated to a
base-`m` pattern word `w : List (Fin m)`. -/
def windowBeta {m : ℕ} (w : List (Fin m)) : ℚ :=
  ((wordValue w.tail + 1 : ℕ) : ℚ) / (m : ℚ) ^ (w.length - 1)

theorem windowBeta_def {m : ℕ} (w : List (Fin m)) :
    windowBeta w = ((wordValue w.tail + 1 : ℕ) : ℚ) / (m : ℚ) ^ (w.length - 1) := by rfl

/-- Window shift operator `ϕ_w` on words `v : List (ZMod m)`, adding `1` in `ZMod m` to every
entry at index `i` satisfying `windowAlpha w * |v| ≤ i < windowBeta w * |v|`. -/
def windowPhi {m : ℕ} (w : List (Fin m)) (v : List (ZMod m)) : List (ZMod m) :=
  v.mapIdx fun i a ↦
    if windowAlpha w * (v.length : ℚ) ≤ (i : ℚ) ∧ (i : ℚ) < windowBeta w * (v.length : ℚ) then
      a + 1 else a

theorem windowPhi_def {m : ℕ} (w : List (Fin m)) (v : List (ZMod m)) :
    windowPhi w v = v.mapIdx fun i a ↦
      if windowAlpha w * (v.length : ℚ) ≤ (i : ℚ) ∧ (i : ℚ) < windowBeta w * (v.length : ℚ) then
        a + 1 else a := by rfl

@[simp, grind =] theorem length_windowPhi {m : ℕ} (w : List (Fin m)) (v : List (ZMod m)) :
    (windowPhi w v).length = v.length := by simp [windowPhi]

@[simp, grind =] theorem getElem_windowPhi {m : ℕ} (w : List (Fin m)) (v : List (ZMod m))
    (i : ℕ) (hi : i < (windowPhi w v).length) :
    (windowPhi w v)[i] =
      if windowAlpha w * (v.length : ℚ) ≤ (i : ℚ) ∧ (i : ℚ) < windowBeta w * (v.length : ℚ) then
        v[i]'(by simpa using hi) + 1 else v[i]'(by simpa using hi) := by simp [windowPhi]

@[simp, grind =] theorem windowPhi_nil {m : ℕ} (w : List (Fin m)) :
    windowPhi w ([] : List (ZMod m)) = [] := by rfl

/-- The left window endpoint `windowAlpha w` is always nonnegative. -/
theorem windowAlpha_nonneg {m : ℕ} (w : List (Fin m)) : 0 ≤ windowAlpha w :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

/-- For `0 < m`, the left window endpoint `windowAlpha w` is strictly less than `windowBeta w`. -/
theorem windowAlpha_lt_windowBeta {m : ℕ} (hm : 0 < m) (w : List (Fin m)) :
    windowAlpha w < windowBeta w := by
  rw [windowAlpha_def, windowBeta_def]
  exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self (wordValue w.tail))
    (pow_pos (Nat.cast_pos.mpr hm) _)

/-- For `0 < m`, the right window endpoint `windowBeta w` is at most `1`. -/
theorem windowBeta_le_one {m : ℕ} (hm : 0 < m) (w : List (Fin m)) : windowBeta w ≤ 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  have hlt : wordValue w.tail < m ^ (w.length - 1) := by
    simpa [List.length_tail] using wordValue_lt_pow m w.tail
  rw [windowBeta_def, div_le_one (pow_pos (Nat.cast_pos.mpr hm) _)]
  exact_mod_cast Nat.succ_le_of_lt hlt

private lemma div_pow_mul_pow_eq {m a d k : ℕ} (hm : 0 < m) (hd : d ≤ k) :
    ((a : ℚ) / (m : ℚ) ^ d) * (m ^ k : ℚ) = ((a * m ^ (k - d) : ℕ) : ℚ) := by
  have hden : ((m : ℚ) ^ d) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne')
  have hpow : (m : ℚ) ^ k = (m : ℚ) ^ d * (m : ℚ) ^ (k - d) := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  rw [hpow, div_mul_eq_mul_div, ← mul_assoc, mul_comm (a : ℚ), mul_assoc,
    mul_div_cancel_left₀ _ hden]
  push_cast; rfl

/-- Exact integer scaling of `windowAlpha w` by `m ^ k` when `0 < m` and `w.length - 1 ≤ k`. -/
theorem windowAlpha_mul_pow {m : ℕ} (hm : 0 < m) (w : List (Fin m)) {k : ℕ}
    (hk : w.length - 1 ≤ k) :
    windowAlpha w * (m ^ k : ℚ) = ((wordValue w.tail * m ^ (k - (w.length - 1)) : ℕ) : ℚ) :=
  div_pow_mul_pow_eq hm hk

/-- Exact integer scaling of `windowBeta w` by `m ^ k` when `0 < m` and `w.length - 1 ≤ k`. -/
theorem windowBeta_mul_pow {m : ℕ} (hm : 0 < m) (w : List (Fin m)) {k : ℕ}
    (hk : w.length - 1 ≤ k) :
    windowBeta w * (m ^ k : ℚ) =
      (((wordValue w.tail + 1) * m ^ (k - (w.length - 1)) : ℕ) : ℚ) :=
  div_pow_mul_pow_eq hm hk

/-- Exact natural-number characterization of the window interval at power length `m ^ k` for
`0 < m` and `w.length - 1 ≤ k`. -/
theorem windowInterval_pow_iff {m : ℕ} (hm : 0 < m) (w : List (Fin m)) {k r : ℕ}
    (hk : w.length - 1 ≤ k) :
    (windowAlpha w * (m ^ k : ℚ) ≤ (r : ℚ) ∧ (r : ℚ) < windowBeta w * (m ^ k : ℚ)) ↔
      wordValue w.tail * m ^ (k - (w.length - 1)) ≤ r ∧
        r < (wordValue w.tail + 1) * m ^ (k - (w.length - 1)) := by
  rw [windowAlpha_mul_pow hm w hk, windowBeta_mul_pow hm w hk, Nat.cast_le, Nat.cast_lt]

/-- For `2 ≤ m`, `w.length - 1 ≤ k`, and `r < m ^ k`, index `r` lies in the scaled window interval
`[windowAlpha w * m ^ k, windowBeta w * m ^ k)` if and only if `w.tail` is a prefix of
`paddedWord m k r`. -/
theorem windowInterval_pow_iff_isPrefix_paddedWord {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {w : List (Fin m)} {k r : ℕ} (hk : w.length - 1 ≤ k) (hr : r < m ^ k) :
    (windowAlpha w * (m ^ k : ℚ) ≤ (r : ℚ) ∧ (r : ℚ) < windowBeta w * (m ^ k : ℚ)) ↔
      w.tail <+: paddedWord m k r := by
  have hp : w.tail.length ≤ k := by simpa [List.length_tail] using hk
  rw [windowInterval_pow_iff (by omega) w hk, isPrefix_paddedWord_iff hm hr hp, List.length_tail]

end WindowOperator

/-! ### 2. Non-Zero-Word Window Iteration and Rudin–Shapiro Values -/

section NonZeroWords

private lemma getElem_idx_eq {α : Type*} (u : List α) {i j : ℕ} (h : i = j)
    (hi : i < u.length) : u[i]'hi = u[j]'(h ▸ hi) := by subst h; rfl

private lemma getElem_flatten_replicate {α : Type*} (c : ℕ) (u : List α) {i : ℕ}
    (hi : i < ((List.replicate c u).flatten).length) :
    ((List.replicate c u).flatten)[i] =
      u[i % u.length]'(Nat.mod_lt i (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi)) := by
  induction c generalizing i with
  | zero => simp at hi
  | succ c ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    by_cases hiu : i < u.length
    · rw [List.getElem_append_left hiu]; exact getElem_idx_eq u (Nat.mod_eq_of_lt hiu).symm hiu
    · have hge : u.length ≤ i := Nat.le_of_not_lt hiu
      rw [List.getElem_append_right hge, ih (by
        simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
          Nat.add_one_mul] at hi ⊢; omega)]
      exact getElem_idx_eq u (Nat.mod_eq_sub_mod hge).symm _

/-- Initial length-`m ^ |w|` word `u_0 : List (ZMod m)` for window iteration, equal to `1` at
index `wordValue w` and `0` everywhere else. -/
def windowInitWord (m : ℕ) (w : List (Fin m)) : List (ZMod m) :=
  (List.range (m ^ w.length)).map fun i ↦ if i = wordValue w then 1 else 0

theorem windowInitWord_def (m : ℕ) (w : List (Fin m)) : windowInitWord m w =
    (List.range (m ^ w.length)).map fun i ↦ if i = wordValue w then 1 else 0 := by rfl

@[simp, grind =] theorem length_windowInitWord (m : ℕ) (w : List (Fin m)) :
    (windowInitWord m w).length = m ^ w.length := by simp [windowInitWord]

@[simp, grind =] theorem getElem_windowInitWord (m : ℕ) (w : List (Fin m)) (i : ℕ)
    (hi : i < (windowInitWord m w).length) :
    (windowInitWord m w)[i] = if i = wordValue w then 1 else 0 := by simp [windowInitWord]

/-- Iterative prefix sequence `u_k` for a non-zero-headed word `w : List (Fin m)`, starting at
`u_0 = windowInitWord m w` and advancing by `u_{k+1} = u_k^x ++ windowPhi w u_k ++ u_k^{m-x-1}`
where `x` is the leading digit of `w`. -/
def nonZeroWindowIter (m : ℕ) (w : List (Fin m)) : ℕ → List (ZMod m)
  | 0 => windowInitWord m w
  | k + 1 =>
    let x := (w.head?.map Fin.val).getD 0
    (List.replicate x (nonZeroWindowIter m w k)).flatten ++ windowPhi w (nonZeroWindowIter m w k) ++
      (List.replicate (m - x - 1) (nonZeroWindowIter m w k)).flatten

@[simp, grind =] theorem nonZeroWindowIter_zero (m : ℕ) (w : List (Fin m)) :
    nonZeroWindowIter m w 0 = windowInitWord m w := by rfl

theorem nonZeroWindowIter_succ (m : ℕ) (w : List (Fin m)) (k : ℕ) :
    nonZeroWindowIter m w (k + 1) = let x := (w.head?.map Fin.val).getD 0
      (List.replicate x (nonZeroWindowIter m w k)).flatten ++
        windowPhi w (nonZeroWindowIter m w k) ++
        (List.replicate (m - x - 1) (nonZeroWindowIter m w k)).flatten := by rfl

/-- Successor recurrence `u_{k+1} = u_k^x ++ ϕ_w(u_k) ++ u_k^{m-x-1}` when `w ≠ []` has leading
digit `x`. -/
theorem nonZeroWindowIter_succ_of_head {m : ℕ} {x : Fin m} {w : List (Fin m)} (hw : w ≠ [])
    (hhead : w.head hw = x) (k : ℕ) :
    nonZeroWindowIter m w (k + 1) =
      (List.replicate x.val (nonZeroWindowIter m w k)).flatten ++
        windowPhi w (nonZeroWindowIter m w k) ++
        (List.replicate (m - x.val - 1) (nonZeroWindowIter m w k)).flatten := by
  rw [nonZeroWindowIter_succ, List.head?_eq_some_head hw, hhead]; rfl

/-- For `[NeZero m]`, every iterate `nonZeroWindowIter m w k` has length `m ^ (w.length + k)`. -/
@[simp, grind =] theorem length_nonZeroWindowIter {m : ℕ} [NeZero m] (w : List (Fin m)) (k : ℕ) :
    (nonZeroWindowIter m w k).length = m ^ (w.length + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx_lt : (w.head?.map Fin.val).getD 0 < m := by
      cases w with | nil => exact NeZero.pos m | cons d _ => exact d.isLt
    rw [nonZeroWindowIter_succ]
    simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul, length_windowPhi, ih]
    rw [show (w.head?.map Fin.val).getD 0 * m ^ (w.length + k) + m ^ (w.length + k) +
        (m - (w.head?.map Fin.val).getD 0 - 1) * m ^ (w.length + k) =
        ((w.head?.map Fin.val).getD 0 + 1 + (m - (w.head?.map Fin.val).getD 0 - 1)) *
          m ^ (w.length + k) by ring,
      show (w.head?.map Fin.val).getD 0 + 1 + (m - (w.head?.map Fin.val).getD 0 - 1) = m by omega,
      ← Nat.add_assoc, pow_succ']

private lemma wordOccurrenceCount_cons_zero_of_head_ne_zero {m : ℕ} [NeZero m]
    {w : List (Fin m)} (hw : w ≠ []) (hhead : w.head hw ≠ 0) (u : List (Fin m)) :
    InfiniteWord.wordOccurrenceCount w (0 :: u) = InfiniteWord.wordOccurrenceCount w u := by
  rw [wordOccurrenceCount_cons hw]
  have hnpref : ¬ (w <+: 0 :: u) := by
    intro hpref; cases w with
    | nil => exact hw rfl
    | cons d rest => rw [List.cons_prefix_cons] at hpref; exact hhead (by simpa using hpref.1)
  simp [hnpref]

private lemma wordOccurrenceCount_replicate_zero_append {m : ℕ} [NeZero m]
    {w : List (Fin m)} (hw : w ≠ []) (hhead : w.head hw ≠ 0) (c : ℕ) (u : List (Fin m)) :
    InfiniteWord.wordOccurrenceCount w (List.replicate c 0 ++ u) =
      InfiniteWord.wordOccurrenceCount w u := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.replicate_succ, List.cons_append, wordOccurrenceCount_cons_zero_of_head_ne_zero hw
      hhead, ih]

private lemma wordOccurrenceCount_paddedWord_nonZeroHead {m : ℕ} [NeZero m] {w : List (Fin m)}
    (hw : w ≠ []) (hhead : w.head hw ≠ 0) (k r : ℕ) :
    InfiniteWord.wordOccurrenceCount w (paddedWord m k r) = blockCount m w r := by
  rw [paddedWord_def, wordOccurrenceCount_replicate_zero_append hw hhead]
  rcases eq_or_ne r 0 with rfl | hr
  · simp [blockCount_zero hw, show w ≠ [0] by rintro rfl; exact hhead rfl,
      wordOccurrenceCount_eq_zero_of_length_lt (u := ([] : List (Fin m)))
        (by simpa using List.length_pos_of_ne_nil hw)]
  · rw [← baseExpansion_of_ne_zero hr, ← blockCount_def]

/-- Exact radix-block increment formula for a non-zero-headed word `w` with leading digit `x ≠ 0`:
for `2 ≤ m`, `y ≠ 0`, `w.length - 1 ≤ k`, and `r < m ^ k`, adding `y * m ^ k` increments
`blockCount m w` by `1` precisely when `y = x` and `r` lies in the window interval
`[windowAlpha w * m ^ k, windowBeta w * m ^ k)`. -/
theorem blockCount_add_mul_pow_nonZeroHead {m : ℕ} [NeZero m] (hm : 2 ≤ m) {x y : Fin m}
    (hx : x ≠ 0) (hy : y ≠ 0) {w : List (Fin m)} (hw : w ≠ []) (hhead : w.head hw = x)
    {k r : ℕ} (hk : w.length - 1 ≤ k) (hr : r < m ^ k) :
    blockCount m w (r + y.val * m ^ k) =
      blockCount m w r +
        if y = x ∧ windowAlpha w * (m ^ k : ℚ) ≤ (r : ℚ) ∧ (r : ℚ) < windowBeta w * (m ^ k : ℚ)
        then 1 else 0 := by
  have hy_pos : 0 < y.val := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hy)
  have hbe : baseExpansion m (r + y.val * m ^ k) = y :: paddedWord m k r := by
    rw [add_comm, baseExpansion_mul_pow_add hm hy_pos hr, baseExpansion_fin_val hm y,
      List.singleton_append]
  have hpref_iff : (w <+: y :: paddedWord m k r) ↔ y = x ∧ w.tail <+: paddedWord m k r := by
    cases w with
    | nil => exact False.elim (hw rfl)
    | cons d rest =>
      have hd : d = x := by simpa using hhead
      subst hd; simp [List.cons_prefix_cons, eq_comm]
  rw [blockCount_def, hbe, wordOccurrenceCount_cons hw,
    wordOccurrenceCount_paddedWord_nonZeroHead hw (hhead ▸ hx)]
  simp only [hpref_iff, ← windowInterval_pow_iff_isPrefix_paddedWord hm hk hr]

/-- For a base `m ≥ 2` and a nonempty word `w : List (Fin m)` with nonzero leading digit `x`,
every window iterate `nonZeroWindowIter m w k` is the length-`m ^ (|w| + k)` initial prefix of
`blockCountMod m w`. -/
theorem isSequencePrefix_nonZeroWindowIter {m : ℕ} [NeZero m] (hm : 2 ≤ m) {x : Fin m}
    (hx : x ≠ 0) {w : List (Fin m)} (hw : w ≠ []) (hhead : w.head hw = x) (k : ℕ) :
    IsSequencePrefix (nonZeroWindowIter m w k) (blockCountMod m w) := by
  induction k with
  | zero =>
    refine isSequencePrefix_iff_forall_getElem.mpr fun n hn ↦ ?_
    simp only [nonZeroWindowIter_zero, getElem_windowInitWord]
    exact (blockCountMod_lt_pow_nonZeroHead hm hw (hhead ▸ hx) (by simpa using hn)).symm
  | succ k ih =>
    let u : List (ZMod m) := nonZeroWindowIter m w k
    let N : ℕ := w.length + k
    have hu_len : u.length = m ^ N := length_nonZeroWindowIter w k
    have hpos : 0 < m ^ N := pow_pos (NeZero.pos m) N
    refine isSequencePrefix_iff_forall_getElem.mpr fun n hn ↦ ?_
    have hn_lt : n < m * m ^ N := by
      have hlen : (nonZeroWindowIter m w (k + 1)).length = m * m ^ N := by
        rw [length_nonZeroWindowIter, show w.length + (k + 1) = N + 1 by omega, pow_succ']
      omega
    let q : ℕ := n / m ^ N
    let r : ℕ := n % m ^ N
    have hq_lt : q < m := (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [mul_comm] using hn_lt)
    have hr_lt : r < m ^ N := Nat.mod_lt n hpos
    have hn_eq : n = r + q * m ^ N := by
      have hdiv := Nat.div_add_mod n (m ^ N); rw [mul_comm, add_comm] at hdiv; exact hdiv.symm
    have hlen_l : ((List.replicate x.val u).flatten).length = x.val * m ^ N := by simp [hu_len]
    have hlen_lm : ((List.replicate x.val u).flatten ++ windowPhi w u).length =
        (x.val + 1) * m ^ N := by
      rw [List.length_append, hlen_l, length_windowPhi, hu_len]; ring
    have hbc_ne : ∀ (y : Fin m), y ≠ x → blockCountMod m w (r + y.val * m ^ N) =
        blockCountMod m w r := fun y hyx ↦ by
      rcases eq_or_ne y 0 with rfl | hy0
      · simp
      · rw [blockCountMod_def, blockCount_add_mul_pow_nonZeroHead hm hx hy0 hw hhead (by omega)
          hr_lt]; simp [hyx, blockCountMod_def]
    simp only [nonZeroWindowIter_succ_of_head hw hhead k]
    by_cases hlt : q < x.val
    · have hidx : n < ((List.replicate x.val u).flatten).length := by
        rw [hlen_l, hn_eq]
        have hmul : (q + 1) * m ^ N ≤ x.val * m ^ N :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
        rw [Nat.add_one_mul] at hmul; omega
      rw [List.getElem_append_left (lt_of_lt_of_le hidx
          (List.length_append ▸ Nat.le_add_right _ _)),
        List.getElem_append_left hidx, getElem_flatten_replicate,
        getElem_idx_eq u (by rw [hu_len] : n % u.length = r),
        ih.getElem r (by rw [hu_len]; exact hr_lt), hn_eq]
      exact (hbc_ne ⟨q, hq_lt⟩ (fun h ↦ by have : q = x.val := congrArg Fin.val h; omega)).symm
    · by_cases heq : q = x.val
      · have hge : ((List.replicate x.val u).flatten).length ≤ n := by
          rw [hlen_l, hn_eq, heq]; exact Nat.le_add_left _ _
        have hlt_lm : n < ((List.replicate x.val u).flatten ++ windowPhi w u).length := by
          rw [hlen_lm, hn_eq, heq, Nat.add_one_mul, add_comm]; exact Nat.add_lt_add_left hr_lt _
        rw [List.getElem_append_left hlt_lm, List.getElem_append_right hge, getElem_windowPhi]
        simp only [show n - ((List.replicate x.val u).flatten).length = r by
          rw [hlen_l, hn_eq, heq, Nat.add_sub_cancel], hu_len, Nat.cast_pow]
        rw [ih.getElem r (by rw [hu_len]; exact hr_lt), hn_eq, heq, blockCountMod_def,
          blockCountMod_def, blockCount_add_mul_pow_nonZeroHead hm hx hx hw hhead (by omega) hr_lt]
        simp only [true_and, Nat.cast_add]; split_ifs <;> simp
      · have hmul : (x.val + 1) * m ^ N ≤ q * m ^ N := Nat.mul_le_mul_right _ (by omega)
        have hge_lm : ((List.replicate x.val u).flatten ++ windowPhi w u).length ≤ n := by
          rw [hlen_lm, hn_eq]; exact le_trans hmul (Nat.le_add_left _ _)
        rw [List.getElem_append_right hge_lm, getElem_flatten_replicate]
        have hmod : (n - ((List.replicate x.val u).flatten ++ windowPhi w u).length) % u.length =
            r := by
          rw [hlen_lm, hu_len, hn_eq, show r + q * m ^ N - (x.val + 1) * m ^ N =
            r + (q - (x.val + 1)) * m ^ N by rw [Nat.sub_mul]; omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
        rw [getElem_idx_eq u hmod, ih.getElem r (by rw [hu_len]; exact hr_lt), hn_eq]
        exact (hbc_ne ⟨q, hq_lt⟩ (fun h ↦ by have : q = x.val := congrArg Fin.val h; omega)).symm

/-- Pointwise evaluation of `nonZeroWindowIter m w k` at any index `n < m ^ (w.length + k)`. -/
theorem nonZeroWindowIter_getElem_eventually {m : ℕ} [NeZero m] (hm : 2 ≤ m) {x : Fin m}
    (hx : x ≠ 0) {w : List (Fin m)} (hw : w ≠ []) (hhead : w.head hw = x) (n k : ℕ)
    (hn : n < m ^ (w.length + k)) :
    (nonZeroWindowIter m w k)[n]'(by simpa using hn) = blockCountMod m w n :=
  (isSequencePrefix_nonZeroWindowIter hm hx hw hhead k).getElem n (by simpa using hn)

/-- Pointwise stabilization of `nonZeroWindowIter m w k` as `k → ∞`: for every `n ≤ k`,
`(nonZeroWindowIter m w k)[n]? = some (blockCountMod m w n)`. -/
theorem nonZeroWindowIter_getElem?_of_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) {x : Fin m}
    (hx : x ≠ 0) {w : List (Fin m)} (hw : w ≠ []) (hhead : w.head hw = x) {n k : ℕ}
    (hnk : n ≤ k) :
    (nonZeroWindowIter m w k)[n]? = some (blockCountMod m w n) := by
  have hn : n < m ^ (w.length + k) :=
    calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ m ^ n := Nat.pow_le_pow_left hm n
      _ ≤ m ^ (w.length + k) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [List.getElem?_eq_getElem (by simpa using hn),
    nonZeroWindowIter_getElem_eventually hm hx hw hhead n k hn]

private lemma windowPhi_eq_half_shift {w : List (Fin 2)} (hα : windowAlpha w = 1 / 2)
    (hβ : windowBeta w = 1) (v₁ v₂ : List (ZMod 2)) (hlen : v₁.length = v₂.length) :
    windowPhi w (v₁ ++ v₂) = v₁ ++ wordShiftMod v₂ := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  rw [getElem_windowPhi, hα, hβ, List.length_append, hlen]
  have hhalf : (1 / 2 : ℚ) * ((v₂.length + v₂.length : ℕ) : ℚ) = (v₂.length : ℚ) := by
    push_cast; ring
  have hfull : (1 : ℚ) * ((v₂.length + v₂.length : ℕ) : ℚ) = ((v₂.length + v₂.length : ℕ) : ℚ) :=
    one_mul _
  simp only [hhalf, hfull, Nat.cast_le, Nat.cast_lt]
  have hi_lt : i < v₂.length + v₂.length := by simpa [hlen] using hi₁
  by_cases hlt : i < v₂.length
  · have hcond : ¬ (v₂.length ≤ i ∧ i < v₂.length + v₂.length) := fun h ↦ by omega
    simp only [hcond, ↓reduceIte]
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
  · have hcond : v₂.length ≤ i ∧ i < v₂.length + v₂.length := ⟨by omega, hi_lt⟩
    simp only [hcond]
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
      getElem_wordShiftMod]
    exact congrArg (· + 1) (getElem_idx_eq v₂ (by omega) _)

/-- Explicit verification of the window parameters and iterates `s_0, s_1, s_2, s_3` for the
Rudin–Shapiro block-counting word `w = [1, 1]` in base `2`. -/
theorem rudinShapiro_nonZeroWindowIter_values :
    windowAlpha (m := 2) [1, 1] = 1 / 2 ∧ windowBeta (m := 2) [1, 1] = 1 ∧
      nonZeroWindowIter 2 [1, 1] 0 = [0, 0, 0, 1] ∧
      nonZeroWindowIter 2 [1, 1] 1 = [0, 0, 0, 1, 0, 0, 1, 0] ∧
      nonZeroWindowIter 2 [1, 1] 2 = [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1] ∧
      nonZeroWindowIter 2 [1, 1] 3 = [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1,
        0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0] := by
  have hval : wordValue [(1 : Fin 2), 1] = 3 := by simp
  have htail : wordValue [(1 : Fin 2), 1].tail = 1 := by simp
  have hα : windowAlpha (m := 2) [1, 1] = 1 / 2 := by rw [windowAlpha_def, htail]; norm_num
  have hβ : windowBeta (m := 2) [1, 1] = 1 := by rw [windowBeta_def, htail]; norm_num
  have hphi := windowPhi_eq_half_shift hα hβ
  have hs0 : nonZeroWindowIter 2 [1, 1] 0 = [0, 0, 0, 1] := by
    rw [nonZeroWindowIter_zero, windowInitWord_def, hval]; decide
  have hs1 : nonZeroWindowIter 2 [1, 1] 1 = [0, 0, 0, 1, 0, 0, 1, 0] := by
    rw [nonZeroWindowIter_succ_of_head (x := 1) (by decide) rfl 0, hs0,
      show windowPhi (m := 2) [1, 1] [0, 0, 0, 1] = [0, 0] ++ wordShiftMod [0, 1] from
        hphi [0, 0] [0, 1] rfl, wordShiftMod_def]; decide
  have hs2 : nonZeroWindowIter 2 [1, 1] 2 = [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1] := by
    rw [nonZeroWindowIter_succ_of_head (x := 1) (by decide) rfl 1, hs1,
      show windowPhi (m := 2) [1, 1] [0, 0, 0, 1, 0, 0, 1, 0] =
        [0, 0, 0, 1] ++ wordShiftMod [0, 0, 1, 0] from
        hphi [0, 0, 0, 1] [0, 0, 1, 0] rfl, wordShiftMod_def]; decide
  refine ⟨hα, hβ, hs0, hs1, hs2, ?_⟩
  rw [nonZeroWindowIter_succ_of_head (x := 1) (by decide) rfl 2, hs2,
    show windowPhi (m := 2) [1, 1] [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1] =
      [0, 0, 0, 1, 0, 0, 1, 0] ++ wordShiftMod [0, 0, 0, 1, 1, 1, 0, 1] from
      hphi [0, 0, 0, 1, 0, 0, 1, 0] [0, 0, 0, 1, 1, 1, 0, 1] rfl, wordShiftMod_def]; decide

end NonZeroWords

/-! ### 3. Zero-Word Block Lemma and Unshifted-Window Discrepancy -/

section ZeroWordBlockLemma

private lemma wordOccurrenceCount_cons_ne_zero_of_head_zero {m : ℕ} [NeZero m]
    {w : List (Fin m)} (hw : w ≠ []) (hhead : w.head hw = 0) {d : Fin m} (hd : d ≠ 0)
    (u : List (Fin m)) :
    InfiniteWord.wordOccurrenceCount w (d :: u) = InfiniteWord.wordOccurrenceCount w u := by
  rw [wordOccurrenceCount_cons hw]
  have hnpref : ¬ (w <+: d :: u) := by
    intro hpref; cases w with
    | nil => exact hw rfl
    | cons a rest =>
      rw [List.cons_prefix_cons] at hpref
      exact hd (hpref.1.symm.trans (by simpa using hhead))
  simp [hnpref]

private lemma paddedWord_succ_of_lt {m : ℕ} [NeZero m] (hm : 2 ≤ m) {k r : ℕ} (hr : r < m ^ k) :
    paddedWord m (k + 1) r = 0 :: paddedWord m k r := by
  have hle : (Nat.digits m r).length ≤ k := (Nat.digits_length_le_iff hm r).mpr hr
  rw [paddedWord_def, show k + 1 - (Nat.digits m r).length = (k - (Nat.digits m r).length) + 1 by
    omega, List.replicate_succ, List.cons_append, ← paddedWord_def]

private lemma paddedWord_eq_baseExpansion_of_le_lt {m : ℕ} [NeZero m] (hm : 2 ≤ m) {k r : ℕ}
    (hr_lo : m ^ k ≤ r) (hr_hi : r < m ^ (k + 1)) :
    paddedWord m (k + 1) r = baseExpansion m r := by
  have hr_pos : 0 < r := lt_of_lt_of_le (pow_pos (NeZero.pos m) k) hr_lo
  have hle : (Nat.digits m r).length ≤ k + 1 := (Nat.digits_length_le_iff hm r).mpr hr_hi
  have hgt : ¬ ((Nat.digits m r).length ≤ k) := by rw [Nat.digits_length_le_iff hm r]; omega
  rw [paddedWord_def, show (Nat.digits m r).length = k + 1 by omega, Nat.sub_self,
    List.replicate_zero, List.nil_append, ← baseExpansion_of_pos hr_pos]

private lemma baseExpansion_of_le_lt {m : ℕ} [NeZero m] (hm : 2 ≤ m) {k r : ℕ}
    (hr_lo : m ^ k ≤ r) (hr_hi : r < m ^ (k + 1)) :
    baseExpansion m r =
      ⟨r / m ^ k, (Nat.div_lt_iff_lt_mul (pow_pos (NeZero.pos m) k)).mpr
        (by simpa [pow_succ', mul_comm] using hr_hi)⟩ :: paddedWord m k (r % m ^ k) := by
  have hpos : 0 < m ^ k := pow_pos (NeZero.pos m) k
  have hq_pos : 0 < r / m ^ k := (Nat.div_pos_iff).mpr ⟨hpos, hr_lo⟩
  have hq_lt : r / m ^ k < m :=
    (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [pow_succ', mul_comm] using hr_hi)
  have hr_eq : (r / m ^ k) * m ^ k + r % m ^ k = r := by
    simpa [mul_comm] using Nat.div_add_mod r (m ^ k)
  conv_lhs => rw [← hr_eq]
  rw [baseExpansion_mul_pow_add hm hq_pos (Nat.mod_lt r hpos),
    show baseExpansion m (r / m ^ k) = [⟨r / m ^ k, hq_lt⟩] from
      baseExpansion_fin_val hm ⟨r / m ^ k, hq_lt⟩, List.singleton_append]

private lemma sub_topDigit_mul_pow_eq_mod {m k r : ℕ} [NeZero m] (hm : 2 ≤ m) (hr_lo : m ^ k ≤ r)
    (hr_hi : r < m ^ (k + 1))
    (hhead_r : (baseExpansion m r).head (baseExpansion_ne_nil m r) = ⟨m - 1, by omega⟩) :
    r - (m - 1) * m ^ k = r % m ^ k := by
  have hpos : 0 < m ^ k := pow_pos (NeZero.pos m) k
  have hhead_eq : (baseExpansion m r).head (baseExpansion_ne_nil m r) =
      ⟨r / m ^ k, (Nat.div_lt_iff_lt_mul hpos).mpr
        (by simpa [pow_succ', mul_comm] using hr_hi)⟩ := by
    simp [baseExpansion_of_le_lt hm hr_lo hr_hi]
  have hq_eq : r / m ^ k = m - 1 := congrArg Fin.val (hhead_eq.symm.trans hhead_r)
  have hdiv := Nat.div_add_mod r (m ^ k)
  rw [hq_eq, mul_comm] at hdiv
  exact Nat.sub_eq_of_eq_add (by rw [add_comm]; exact hdiv.symm)

private lemma blockCount_add_pow_zeroHead {m : ℕ} [NeZero m] (hm : 2 ≤ m) {w : List (Fin m)}
    (hw : w ≠ []) (hhead : w.head hw = 0) {k r : ℕ} (hr_lo : m ^ k ≤ r)
    (hr_hi : r < m ^ (k + 1)) :
    blockCount m w (r + m ^ k) =
      blockCount m w r +
        if (baseExpansion m r).head (baseExpansion_ne_nil m r) = ⟨m - 1, by omega⟩ ∧
          w.tail <+: paddedWord m k (r % m ^ k) then 1 else 0 := by
  have hpos : 0 < m ^ k := pow_pos (NeZero.pos m) k
  let q : ℕ := r / m ^ k
  let r' : ℕ := r % m ^ k
  have hq_lt : q < m :=
    (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [pow_succ', mul_comm] using hr_hi)
  have hr'_lt : r' < m ^ k := Nat.mod_lt r hpos
  have hr_eq : r = q * m ^ k + r' := by
    have h := Nat.div_add_mod r (m ^ k); rw [mul_comm] at h; exact h.symm
  let d : Fin m := ⟨q, hq_lt⟩
  have hd_ne : d ≠ 0 := fun h ↦ by
    have hq_pos : 0 < q := (Nat.div_pos_iff).mpr ⟨hpos, hr_lo⟩
    have hval := congrArg Fin.val h; simp only [d, Fin.val_zero] at hval; omega
  have hbe_r : baseExpansion m r = d :: paddedWord m k r' := baseExpansion_of_le_lt hm hr_lo hr_hi
  have hhead_r : (baseExpansion m r).head (baseExpansion_ne_nil m r) = d := by simp [hbe_r]
  have hbc_r : blockCount m w r = InfiniteWord.wordOccurrenceCount w (paddedWord m k r') := by
    rw [blockCount_def, hbe_r, wordOccurrenceCount_cons_ne_zero_of_head_zero hw hhead hd_ne]
  by_cases htop : q = m - 1
  · have hadd_eq : r + m ^ k = 1 * m ^ (k + 1) + r' := by
      calc r + m ^ k = (q + 1) * m ^ k + r' := by rw [hr_eq]; ring
        _ = m * m ^ k + r' := by rw [show q + 1 = m by omega]
        _ = 1 * m ^ (k + 1) + r' := by rw [pow_succ', one_mul]
    have h1_lt : (1 : ℕ) < m := by omega
    have h1_ne : (⟨1, h1_lt⟩ : Fin m) ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp at this
    have hr'_lt' : r' < m ^ (k + 1) :=
      lt_of_lt_of_le hr'_lt (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
    have hbe_add : baseExpansion m (r + m ^ k) = ⟨1, h1_lt⟩ :: 0 :: paddedWord m k r' := by
      rw [hadd_eq, baseExpansion_mul_pow_add hm Nat.zero_lt_one hr'_lt',
        paddedWord_succ_of_lt hm hr'_lt,
        show baseExpansion m 1 = [⟨1, h1_lt⟩] from baseExpansion_fin_val hm ⟨1, h1_lt⟩,
        List.singleton_append]
    have hpref_iff : (w <+: 0 :: paddedWord m k r') ↔ w.tail <+: paddedWord m k r' := by
      cases w with
      | nil => exact False.elim (hw rfl)
      | cons a rest =>
        have ha : a = 0 := by simpa using hhead
        subst ha; simp [List.cons_prefix_cons]
    have hd_eq : d = ⟨m - 1, by omega⟩ := Fin.ext htop
    rw [blockCount_def, hbe_add, wordOccurrenceCount_cons_ne_zero_of_head_zero hw hhead h1_ne,
      wordOccurrenceCount_cons hw, ← hbc_r]
    simp only [hpref_iff, hhead_r, hd_eq, true_and, r']
  · let d' : Fin m := ⟨q + 1, by omega⟩
    have hd'_ne : d' ≠ 0 := fun h ↦ by have hval := congrArg Fin.val h; simp [d'] at hval
    have hadd_eq : r + m ^ k = d'.val * m ^ k + r' := by
      change r + m ^ k = (q + 1) * m ^ k + r'; rw [hr_eq]; ring
    have hbe_add : baseExpansion m (r + m ^ k) = d' :: paddedWord m k r' := by
      rw [hadd_eq, baseExpansion_mul_pow_add hm (Nat.succ_pos q) hr'_lt,
        baseExpansion_fin_val hm d', List.singleton_append]
    rw [blockCount_def, hbe_add, wordOccurrenceCount_cons_ne_zero_of_head_zero hw hhead hd'_ne,
      ← hbc_r, hhead_r]
    simp [show d ≠ ⟨m - 1, by omega⟩ from fun h ↦ htop (congrArg Fin.val h)]

/-- For `2 ≤ m`, a nonzero digit `y`, a `0`-word `w`, and `m ^ k ≤ r < m ^ (k + 1)`, prepending
`y` at the `m ^ (k + 1)` place does not change `blockCount m w`. -/
theorem blockCount_add_mul_pow_succ_eq {m : ℕ} [NeZero m] (hm : 2 ≤ m) {y : Fin m} (hy : y ≠ 0)
    {w : List (Fin m)} (hw : w ≠ []) (hhead : w.head hw = 0) {k r : ℕ} (hr_lo : m ^ k ≤ r)
    (hr_hi : r < m ^ (k + 1)) :
    blockCount m w (r + y.val * m ^ (k + 1)) = blockCount m w r := by
  have hy_pos : 0 < y.val := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hy)
  have hbe : baseExpansion m (r + y.val * m ^ (k + 1)) = y :: baseExpansion m r := by
    rw [add_comm, baseExpansion_mul_pow_add hm hy_pos hr_hi, baseExpansion_fin_val hm y,
      paddedWord_eq_baseExpansion_of_le_lt hm hr_lo hr_hi, List.singleton_append]
  rw [blockCount_def, hbe, wordOccurrenceCount_cons_ne_zero_of_head_zero hw hhead hy,
    ← blockCount_def]

/-- For `2 ≤ m`, a `0`-word `w`, and `m ^ k ≤ r < m ^ (k + 1)`, adding `m ^ k` increases
`blockCount m w r` by either `0` or `1`. -/
theorem blockCount_le_blockCount_add_pow_and_sub_le_one {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {w : List (Fin m)} (hw : w ≠ []) (hhead : w.head hw = 0) {k r : ℕ} (hr_lo : m ^ k ≤ r)
    (hr_hi : r < m ^ (k + 1)) :
    blockCount m w r ≤ blockCount m w (r + m ^ k) ∧
      blockCount m w (r + m ^ k) - blockCount m w r ≤ 1 := by
  rw [blockCount_add_pow_zeroHead hm hw hhead hr_lo hr_hi]; split_ifs <;> omega

/-- General obstruction to the unshifted window interval on `m ^ k ≤ r`: since `windowBeta w ≤ 1`
for `0 < m`, `windowBeta w * m ^ k ≤ m ^ k ≤ r` always holds. -/
theorem not_windowInterval_of_pow_le {m : ℕ} (hm : 0 < m) (w : List (Fin m)) {k r : ℕ}
    (hr : m ^ k ≤ r) :
    ¬ (windowAlpha w * (m ^ k : ℚ) ≤ (r : ℚ) ∧ (r : ℚ) < windowBeta w * (m ^ k : ℚ)) := by
  rintro ⟨_, hlt⟩
  have hbound : windowBeta w * (m : ℚ) ^ k ≤ (m : ℚ) ^ k := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right (windowBeta_le_one hm w)
      (pow_nonneg (Nat.cast_nonneg m) k)
  have hrq : (m : ℚ) ^ k ≤ (r : ℚ) := by exact_mod_cast hr
  linarith

/-- Concrete counterexample showing that the unshifted inequality
`windowAlpha w * m ^ k ≤ r < windowBeta w * m ^ k` fails under all standing assumptions on
`m = 2`, `w = [0, 1]`, `k = 1`, `r = 3`. -/
theorem not_lem_zeroBlock_part3_unshifted :
    ∃ (w : List (Fin 2)) (hw : w ≠ []) (k r : ℕ),
      w.head hw = 0 ∧ wordValue w < 2 ^ k ∧ 2 ^ k ≤ r ∧ r < 2 ^ (k + 1) ∧
      blockCount 2 w (r + 2 ^ k) - blockCount 2 w r = 1 ∧
      ¬ (windowAlpha w * (2 ^ k : ℚ) ≤ (r : ℚ) ∧ (r : ℚ) < windowBeta w * (2 ^ k : ℚ)) := by
  refine ⟨[0, 1], by decide, 1, 3, by decide, by simp, by decide, by decide, ?_,
    not_windowInterval_of_pow_le (by decide) [0, 1] (by decide)⟩
  have h1 : baseExpansion 2 1 = [(1 : Fin 2)] := baseExpansion_fin_val (m := 2) (by decide) 1
  have h2 : baseExpansion 2 2 = [(1 : Fin 2), 0] := by
    simpa [h1] using baseExpansion_mul_add_of_pos (m := 2) (by decide) (n := 1) (by decide) 0
  have h3 : baseExpansion 2 3 = [(1 : Fin 2), 1] := by
    simpa [h1] using baseExpansion_mul_add_of_pos (m := 2) (by decide) (n := 1) (by decide) 1
  have h5 : baseExpansion 2 5 = [(1 : Fin 2), 0, 1] := by
    simpa [h2] using baseExpansion_mul_add_of_pos (m := 2) (by decide) (n := 2) (by decide) 1
  have hc3 : blockCount 2 [0, 1] 3 = 0 := by
    rw [blockCount_def, h3, wordOccurrenceCount_of_length_eq (w := [(0 : Fin 2), 1])
      (u := [(1 : Fin 2), 1]) (by decide) (by simp)]; decide
  have hc5 : blockCount 2 [0, 1] 5 = 1 := by
    rw [blockCount_def, h5, wordOccurrenceCount_cons (by decide),
      wordOccurrenceCount_of_length_eq (w := [(0 : Fin 2), 1]) (u := [(0 : Fin 2), 1])
        (by decide) (by simp)]; decide
  rw [show 3 + 2 ^ 1 = 5 by decide, hc5, hc3]

/-- Sharp repaired forward implication for the `0`-word unit-increment condition: for `2 ≤ m`, a
`0`-word `w`, and `m ^ k ≤ r < m ^ (k + 1)`, if `blockCount m w (r + m ^ k) - blockCount m w r = 1`,
then `baseExpansion m r` begins with `m - 1` and the shifted remainder `r - (m - 1) * m ^ k` lies
in the scaled window interval `[windowAlpha w * m ^ k, windowBeta w * m ^ k)`. -/
theorem blockCount_add_pow_sub_eq_one_imp {m : ℕ} [NeZero m] (hm : 2 ≤ m) {w : List (Fin m)}
    (hw : w ≠ []) (hhead : w.head hw = 0) {k r : ℕ} (hr_lo : m ^ k ≤ r) (hr_hi : r < m ^ (k + 1))
    (hdiff : blockCount m w (r + m ^ k) - blockCount m w r = 1) :
    (baseExpansion m r).head (baseExpansion_ne_nil m r) = ⟨m - 1, by omega⟩ ∧
      windowAlpha w * (m ^ k : ℚ) ≤ ((r - (m - 1) * m ^ k : ℕ) : ℚ) ∧
      ((r - (m - 1) * m ^ k : ℕ) : ℚ) < windowBeta w * (m ^ k : ℚ) := by
  rw [blockCount_add_pow_zeroHead hm hw hhead hr_lo hr_hi] at hdiff
  split_ifs at hdiff with hcond
  · rcases hcond with ⟨hhead_r, hpref⟩
    have hr'_lt : r % m ^ k < m ^ k := Nat.mod_lt r (pow_pos (NeZero.pos m) k)
    have hk : w.length - 1 ≤ k := by
      have hlen_le := hpref.length_le
      rwa [List.length_tail, length_paddedWord hm hr'_lt] at hlen_le
    refine ⟨hhead_r, ?_⟩
    rw [sub_topDigit_mul_pow_eq_mod hm hr_lo hr_hi hhead_r]
    exact (windowInterval_pow_iff_isPrefix_paddedWord hm hk hr'_lt).mpr hpref
  · omega

/-- Exact equivalence for the shifted `0`-word unit-increment condition when `w.length - 1 ≤ k`:
for `2 ≤ m`, a `0`-word `w`, and `m ^ k ≤ r < m ^ (k + 1)`, `blockCount m w (r + m ^ k)` exceeds
`blockCount m w r` by `1` if and only if `baseExpansion m r` starts with `m - 1` and
`r - (m - 1) * m ^ k` lies in `[windowAlpha w * m ^ k, windowBeta w * m ^ k)`. -/
theorem blockCount_add_pow_sub_eq_one_iff {m : ℕ} [NeZero m] (hm : 2 ≤ m) {w : List (Fin m)}
    (hw : w ≠ []) (hhead : w.head hw = 0) {k r : ℕ} (hk : w.length - 1 ≤ k) (hr_lo : m ^ k ≤ r)
    (hr_hi : r < m ^ (k + 1)) :
    blockCount m w (r + m ^ k) - blockCount m w r = 1 ↔
      (baseExpansion m r).head (baseExpansion_ne_nil m r) = ⟨m - 1, by omega⟩ ∧
        windowAlpha w * (m ^ k : ℚ) ≤ ((r - (m - 1) * m ^ k : ℕ) : ℚ) ∧
        ((r - (m - 1) * m ^ k : ℕ) : ℚ) < windowBeta w * (m ^ k : ℚ) := by
  refine ⟨blockCount_add_pow_sub_eq_one_imp hm hw hhead hr_lo hr_hi, ?_⟩
  rintro ⟨hhead_r, hwin⟩
  have hr'_lt : r % m ^ k < m ^ k := Nat.mod_lt r (pow_pos (NeZero.pos m) k)
  rw [sub_topDigit_mul_pow_eq_mod hm hr_lo hr_hi hhead_r] at hwin
  have hpref : w.tail <+: paddedWord m k (r % m ^ k) :=
    (windowInterval_pow_iff_isPrefix_paddedWord hm hk hr'_lt).mp hwin
  rw [blockCount_add_pow_zeroHead hm hw hhead hr_lo hr_hi]; simp [hhead_r, hpref]

end ZeroWordBlockLemma

/-! ### 4. Zero-Word Window Concatenation, Discrepancy, and `a_{2;01}` Values -/

section ZeroWords

/-- Auxiliary iterates `u_k` for the zero-word concatenation algorithm, defined by
`u_0 = windowInitWord m w` and `u_{k+1} = ϕ_w(u_k) ++ u_k^{m-1}`. -/
def zeroWindowIter (m : ℕ) (w : List (Fin m)) : ℕ → List (ZMod m)
  | 0 => windowInitWord m w
  | k + 1 =>
    windowPhi w (zeroWindowIter m w k) ++
      (List.replicate (m - 1) (zeroWindowIter m w k)).flatten

@[simp, grind =] theorem zeroWindowIter_zero (m : ℕ) (w : List (Fin m)) :
    zeroWindowIter m w 0 = windowInitWord m w := by rfl

@[simp, grind =] theorem zeroWindowIter_succ (m : ℕ) (w : List (Fin m)) (k : ℕ) :
    zeroWindowIter m w (k + 1) =
      windowPhi w (zeroWindowIter m w k) ++
        (List.replicate (m - 1) (zeroWindowIter m w k)).flatten := by rfl

@[simp, grind =] theorem length_zeroWindowIter {m : ℕ} [NeZero m] (w : List (Fin m)) (k : ℕ) :
    (zeroWindowIter m w k).length = m ^ (w.length + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm1 : 1 ≤ m := NeZero.one_le
    rw [zeroWindowIter_succ, List.length_append, length_windowPhi, List.length_flatten,
      List.map_replicate, List.sum_replicate, smul_eq_mul, ih,
      show m ^ (w.length + k) + (m - 1) * m ^ (w.length + k) =
        (1 + (m - 1)) * m ^ (w.length + k) by ring,
      show 1 + (m - 1) = m by omega, ← Nat.add_assoc, pow_succ']

/-- Concatenation block `w_k = u_k^{m-1}` for the zero-word window algorithm. -/
def zeroWindowBlock (m : ℕ) (w : List (Fin m)) (k : ℕ) : List (ZMod m) :=
  (List.replicate (m - 1) (zeroWindowIter m w k)).flatten

theorem zeroWindowBlock_def (m : ℕ) (w : List (Fin m)) (k : ℕ) :
    zeroWindowBlock m w k = (List.replicate (m - 1) (zeroWindowIter m w k)).flatten := by rfl

@[simp, grind =] theorem length_zeroWindowBlock {m : ℕ} [NeZero m] (w : List (Fin m)) (k : ℕ) :
    (zeroWindowBlock m w k).length = (m - 1) * m ^ (w.length + k) := by simp [zeroWindowBlock]

/-- Repaired initial block `w_{-1}` for the zero-word concatenation algorithm: `windowInitWord m w`
when `w = [0]` and the all-zero word `0^{m^{|w|}}` otherwise. -/
def zeroWindowHeadBlock (m : ℕ) [NeZero m] (w : List (Fin m)) : List (ZMod m) :=
  if w = [0] then windowInitWord m w else List.replicate (m ^ w.length) 0

theorem zeroWindowHeadBlock_def (m : ℕ) [NeZero m] (w : List (Fin m)) :
    zeroWindowHeadBlock m w =
      if w = [0] then windowInitWord m w else List.replicate (m ^ w.length) 0 := by rfl

@[simp, grind =] theorem length_zeroWindowHeadBlock (m : ℕ) [NeZero m] (w : List (Fin m)) :
    (zeroWindowHeadBlock m w).length = m ^ w.length := by
  rw [zeroWindowHeadBlock_def]; split_ifs <;> simp

/-- Concatenated finite prefix `w_{-1} w_0 ⋯ w_{K-1}` for the zero-word window algorithm. -/
def zeroWindowConcatPrefix (m : ℕ) [NeZero m] (w : List (Fin m)) (K : ℕ) : List (ZMod m) :=
  zeroWindowHeadBlock m w ++ ((List.range K).map (zeroWindowBlock m w)).flatten

theorem zeroWindowConcatPrefix_def (m : ℕ) [NeZero m] (w : List (Fin m)) (K : ℕ) :
    zeroWindowConcatPrefix m w K =
      zeroWindowHeadBlock m w ++ ((List.range K).map (zeroWindowBlock m w)).flatten := by rfl

@[simp, grind =] theorem zeroWindowConcatPrefix_zero (m : ℕ) [NeZero m] (w : List (Fin m)) :
    zeroWindowConcatPrefix m w 0 = zeroWindowHeadBlock m w := by simp [zeroWindowConcatPrefix]

theorem zeroWindowConcatPrefix_succ (m : ℕ) [NeZero m] (w : List (Fin m)) (K : ℕ) :
    zeroWindowConcatPrefix m w (K + 1) =
      zeroWindowConcatPrefix m w K ++ zeroWindowBlock m w K := by
  rw [zeroWindowConcatPrefix_def, zeroWindowConcatPrefix_def, List.range_succ, List.map_append,
    List.map_singleton, List.flatten_append, List.flatten_singleton, List.append_assoc]

/-- For `[NeZero m]`, `zeroWindowConcatPrefix m w K` has length `m ^ (w.length + K)`. -/
@[simp, grind =] theorem length_zeroWindowConcatPrefix {m : ℕ} [NeZero m] (w : List (Fin m))
    (K : ℕ) : (zeroWindowConcatPrefix m w K).length = m ^ (w.length + K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hm1 : 1 ≤ m := NeZero.one_le
    rw [zeroWindowConcatPrefix_succ, List.length_append, ih, length_zeroWindowBlock,
      show m ^ (w.length + K) + (m - 1) * m ^ (w.length + K) =
        (1 + (m - 1)) * m ^ (w.length + K) by ring,
      show 1 + (m - 1) = m by omega, ← Nat.add_assoc, pow_succ']

/-- General obstruction to taking `w_{-1} = windowInitWord m w` for all-zero words of length at
least `2`: for `2 ≤ m` and `w = 0^{|w|}` with `2 ≤ |w|`, `windowInitWord m w` is not a prefix of
`blockCountMod m w` because index `0` evaluates to `1 ≠ 0` in `ZMod m`. -/
theorem not_isSequencePrefix_windowInitWord_of_allZero {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {w : List (Fin m)} (hlen : 2 ≤ w.length) (hall : w = List.replicate w.length 0) :
    ¬ IsSequencePrefix (windowInitWord m w) (blockCountMod m w) := by
  have hw_ne : w ≠ [] := by intro h; simp [h] at hlen
  have hw_ne0 : w ≠ [0] := by intro h; simp [h] at hlen
  have hval : wordValue w = 0 := by
    have hrep : ∀ n : ℕ, wordValue (List.replicate n (0 : Fin m)) = 0 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => simp [List.replicate_succ, ih]
    rw [hall, hrep]
  intro hpref
  have h0 := hpref.getElem 0 (by rw [length_windowInitWord]; exact pow_pos (by omega) _)
  rw [getElem_windowInitWord, hval, blockCountMod_zero hw_ne] at h0
  simp only [↓reduceIte, hw_ne0] at h0
  have : Fact (1 < m) := ⟨by omega⟩
  exact one_ne_zero h0

/-- Concrete counterexample showing that setting `w_{-1} = windowInitWord 2 w` fails for the
length-`2` all-zero word `w = [0, 0]`. -/
theorem not_prop_block0_allZero_length_two :
    let w : List (Fin 2) := [0, 0]
    w = List.replicate w.length 0 ∧ ¬ IsSequencePrefix (windowInitWord 2 w) (blockCountMod 2 w) :=
  ⟨rfl, not_isSequencePrefix_windowInitWord_of_allZero (by decide) (by decide) rfl⟩

private lemma blockCount_mul_pow_add_zeroHead_eq_of_ne_zero {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {w : List (Fin m)} (hw : w ≠ []) (hhead : w.head hw = 0) {d₁ d₂ : Fin m} (hd₁ : d₁ ≠ 0)
    (hd₂ : d₂ ≠ 0) {L r : ℕ} (hr : r < m ^ L) :
    blockCount m w (d₁.val * m ^ L + r) = blockCount m w (d₂.val * m ^ L + r) := by
  have hd₁_pos : 0 < d₁.val := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hd₁)
  have hd₂_pos : 0 < d₂.val := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hd₂)
  rw [blockCount_def, blockCount_def, baseExpansion_mul_pow_add hm hd₁_pos hr,
    baseExpansion_mul_pow_add hm hd₂_pos hr, baseExpansion_fin_val hm d₁,
    baseExpansion_fin_val hm d₂, List.singleton_append, List.singleton_append,
    wordOccurrenceCount_cons_ne_zero_of_head_zero hw hhead hd₁,
    wordOccurrenceCount_cons_ne_zero_of_head_zero hw hhead hd₂]

private lemma getElem_zeroWindowIter_eq_blockCountMod {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {w : List (Fin m)} (hw : w ≠ []) (hhead : w.head hw = 0) (k : ℕ) :
    ∀ (d : Fin m) (_hd : d ≠ 0) (r : ℕ) (hr : r < m ^ (w.length + k)),
      (zeroWindowIter m w k)[r]'(by simpa using hr) =
        blockCountMod m w (d.val * m ^ (w.length + k) + r) := by
  induction k with
  | zero =>
    intro d hd r hr
    have hd_pos : 0 < d.val := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hd)
    have hr' : r < m ^ w.length := by simpa using hr
    have hbe : baseExpansion m (d.val * m ^ w.length + r) = d :: paddedWord m w.length r := by
      rw [baseExpansion_mul_pow_add hm hd_pos hr', baseExpansion_fin_val hm d,
        List.singleton_append]
    have hiff : paddedWord m w.length r = w ↔ r = wordValue w :=
      ⟨fun h ↦ by rw [← wordValue_paddedWord hm w.length r, h],
        fun h ↦ by rw [h, paddedWord_wordValue hm w]⟩
    simp only [Nat.add_zero, zeroWindowIter_zero, getElem_windowInitWord, blockCountMod_def,
      blockCount_def, hbe, wordOccurrenceCount_cons_ne_zero_of_head_zero hw hhead hd,
      wordOccurrenceCount_of_length_eq hw (length_paddedWord hm hr'), hiff]
    split_ifs <;> simp
  | succ k ih =>
    intro d hd r hr
    let u : List (ZMod m) := zeroWindowIter m w k
    let N : ℕ := w.length + k
    have hpos : 0 < m ^ N := pow_pos (NeZero.pos m) N
    have hN1 : w.length + (k + 1) = N + 1 := by omega
    have hr_lt : r < m ^ (N + 1) := by simpa [hN1] using hr
    simp only [zeroWindowIter_succ]
    by_cases hlt : r < m ^ N
    · rw [List.getElem_append_left (by simpa [N] using hlt), getElem_windowPhi]
      simp only [length_zeroWindowIter, Nat.cast_pow]
      let dTop : Fin m := ⟨m - 1, by omega⟩
      have hdTop_ne : dTop ≠ 0 := fun h ↦ by
        have hval := congrArg Fin.val h; simp only [dTop, Fin.val_zero] at hval; omega
      let d1 : Fin m := ⟨1, by omega⟩
      have hd1_ne : d1 ≠ 0 := fun h ↦ by have hval := congrArg Fin.val h; simp [d1] at hval
      let R : ℕ := (m - 1) * m ^ N + r
      have hR_lo : m ^ N ≤ R := by
        have h1 : 1 * m ^ N ≤ (m - 1) * m ^ N := Nat.mul_le_mul_right _ (by omega); omega
      have hR_hi : R < m ^ (N + 1) := by
        have hmul : (m - 1) * m ^ N + m ^ N = m ^ (N + 1) := by
          rw [← Nat.add_one_mul, show m - 1 + 1 = m by omega, pow_succ']
        omega
      have hR_add : R + m ^ N = d1.val * m ^ (N + 1) + r := by
        change (m - 1) * m ^ N + r + m ^ N = 1 * m ^ (N + 1) + r
        calc (m - 1) * m ^ N + r + m ^ N = ((m - 1) + 1) * m ^ N + r := by ring
          _ = 1 * m ^ (N + 1) + r := by rw [show m - 1 + 1 = m by omega, pow_succ', one_mul]
      have hR_head : (baseExpansion m R).head (baseExpansion_ne_nil m R) = dTop := by
        have hbe : baseExpansion m R = dTop :: paddedWord m N r := by
          change baseExpansion m (dTop.val * m ^ N + r) = dTop :: paddedWord m N r
          rw [baseExpansion_mul_pow_add hm (by simp only [dTop]; omega) hlt,
            baseExpansion_fin_val hm dTop, List.singleton_append]
        simp [hbe]
      have hbc_d :
          blockCount m w (d.val * m ^ (w.length + (k + 1)) + r) = blockCount m w (R + m ^ N) := by
        rw [hN1, hR_add]
        exact blockCount_mul_pow_add_zeroHead_eq_of_ne_zero hm hw hhead hd hd1_ne hr_lt
      have hbounds := blockCount_le_blockCount_add_pow_and_sub_le_one hm hw hhead hR_lo hR_hi
      have hiff := blockCount_add_pow_sub_eq_one_iff hm hw hhead (by omega) hR_lo hR_hi
      rw [hR_head, Nat.add_sub_cancel_left] at hiff
      rw [ih dTop hdTop_ne r hlt, blockCountMod_def, blockCountMod_def, hbc_d]
      change (if windowAlpha w * (m : ℚ) ^ N ≤ (r : ℚ) ∧ (r : ℚ) < windowBeta w * (m : ℚ) ^ N
        then (blockCount m w R : ZMod m) + 1 else (blockCount m w R : ZMod m)) =
        (blockCount m w (R + m ^ N) : ZMod m)
      split_ifs with hwin
      · have hdiff : blockCount m w (R + m ^ N) - blockCount m w R = 1 := hiff.mpr ⟨rfl, hwin⟩
        rw [show blockCount m w (R + m ^ N) = blockCount m w R + 1 by omega, Nat.cast_add,
          Nat.cast_one]
      · have hdiff : blockCount m w (R + m ^ N) - blockCount m w R ≠ 1 :=
          fun h ↦ hwin (hiff.mp h).2
        rw [show blockCount m w (R + m ^ N) = blockCount m w R by omega]
    · have hge : m ^ N ≤ r := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right (by simpa [N] using hge), getElem_flatten_replicate]
      let q : ℕ := r / m ^ N
      have hq_pos : 0 < q := (Nat.div_pos_iff).mpr ⟨hpos, hge⟩
      have hq_lt : q < m :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [pow_succ', mul_comm] using hr_lt)
      have hmod : (r - (windowPhi w u).length) % u.length = r % m ^ N := by
        rw [length_windowPhi, length_zeroWindowIter]; exact (Nat.mod_eq_sub_mod hge).symm
      let qFin : Fin m := ⟨q, hq_lt⟩
      have hq_ne : qFin ≠ 0 := fun h ↦ by
        have hval := congrArg Fin.val h; simp only [qFin, Fin.val_zero] at hval; omega
      rw [getElem_idx_eq u hmod, ih qFin hq_ne (r % m ^ N) (Nat.mod_lt r hpos),
        show qFin.val * m ^ (w.length + k) + r % m ^ N = r by
          simpa [mul_comm] using Nat.div_add_mod r (m ^ N),
        hN1, add_comm, blockCountMod_def, blockCountMod_def,
        blockCount_add_mul_pow_succ_eq hm hd hw hhead hge hr_lt]

/-- Repaired zero-word concatenation prefix theorem: for `2 ≤ m` and any nonempty `0`-word
`w : List (Fin m)`, every concatenated prefix `zeroWindowConcatPrefix m w K` is the
length-`m ^ (|w| + K)` initial prefix of `blockCountMod m w`. -/
theorem isSequencePrefix_zeroWindowConcatPrefix {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {w : List (Fin m)} (hw : w ≠ []) (hhead : w.head hw = 0) (K : ℕ) :
    IsSequencePrefix (zeroWindowConcatPrefix m w K) (blockCountMod m w) := by
  induction K with
  | zero =>
    refine isSequencePrefix_iff_forall_getElem.mpr fun n hn ↦ ?_
    simp only [zeroWindowConcatPrefix_zero, zeroWindowHeadBlock_def]
    rw [blockCountMod_lt_pow_zeroHead hm hw hhead (by simpa using hn)]
    split_ifs with hw0
    · subst hw0; rw [getElem_windowInitWord]; simp
    · simp [hw0]
  | succ K ih =>
    rw [zeroWindowConcatPrefix_succ, isSequencePrefix_append_iff]
    refine ⟨ih, fun i hi ↦ ?_⟩
    rw [length_zeroWindowConcatPrefix]
    rw [length_zeroWindowBlock] at hi
    let N : ℕ := w.length + K
    have hpos : 0 < m ^ N := pow_pos (NeZero.pos m) N
    let q : ℕ := i / m ^ N
    let r : ℕ := i % m ^ N
    have hq_lt : q < m - 1 := (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [mul_comm] using hi)
    have hi_eq : i = q * m ^ N + r := by
      have h := Nat.div_add_mod i (m ^ N); rw [mul_comm] at h; exact h.symm
    let d : Fin m := ⟨q + 1, by omega⟩
    have hd_ne : d ≠ 0 := fun h ↦ by have hval := congrArg Fin.val h; simp [d] at hval
    have hidx : m ^ N + i = d.val * m ^ N + r := by
      change m ^ N + i = (q + 1) * m ^ N + r; rw [hi_eq]; ring
    simp only [zeroWindowBlock_def]
    rw [getElem_flatten_replicate,
      getElem_idx_eq (zeroWindowIter m w K) (by rw [length_zeroWindowIter] :
        i % (zeroWindowIter m w K).length = r),
      getElem_zeroWindowIter_eq_blockCountMod hm hw hhead K d hd_ne r (Nat.mod_lt i hpos), hidx]

/-- Pointwise evaluation of `zeroWindowConcatPrefix m w K` at any index
`n < m ^ (w.length + K)`. -/
theorem zeroWindowConcatPrefix_getElem_eventually {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {w : List (Fin m)} (hw : w ≠ []) (hhead : w.head hw = 0) (n K : ℕ)
    (hn : n < m ^ (w.length + K)) :
    (zeroWindowConcatPrefix m w K)[n]'(by simpa using hn) = blockCountMod m w n :=
  (isSequencePrefix_zeroWindowConcatPrefix hm hw hhead K).getElem n (by simpa using hn)

/-- Pointwise stabilization of `zeroWindowConcatPrefix m w K` as `K → ∞`: for every `n ≤ K`,
`(zeroWindowConcatPrefix m w K)[n]? = some (blockCountMod m w n)`. -/
theorem zeroWindowConcatPrefix_getElem?_of_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) {w : List (Fin m)}
    (hw : w ≠ []) (hhead : w.head hw = 0) {n K : ℕ} (hnK : n ≤ K) :
    (zeroWindowConcatPrefix m w K)[n]? = some (blockCountMod m w n) := by
  have hn : n < m ^ (w.length + K) :=
    calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ m ^ n := Nat.pow_le_pow_left hm n
      _ ≤ m ^ (w.length + K) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [List.getElem?_eq_getElem (by simpa using hn),
    zeroWindowConcatPrefix_getElem_eventually hm hw hhead n K hn]

/-- Explicit verification of the window parameters and concatenation blocks
`s_{-1}, s_0, s_1, s_2, s_3` for the zero-word sequence `a_{2;01}`. -/
theorem a2_zeroOne_zeroWindow_values :
    windowAlpha (m := 2) [0, 1] = 1 / 2 ∧ windowBeta (m := 2) [0, 1] = 1 ∧
      zeroWindowHeadBlock 2 [0, 1] = [0, 0, 0, 0] ∧
      zeroWindowBlock 2 [0, 1] 0 = [0, 1, 0, 0] ∧
      zeroWindowBlock 2 [0, 1] 1 = [0, 1, 1, 1, 0, 1, 0, 0] ∧
      zeroWindowBlock 2 [0, 1] 2 = [0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0] ∧
      zeroWindowBlock 2 [0, 1] 3 = [0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1,
        0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0] := by
  have hval : wordValue [(0 : Fin 2), 1] = 1 := by simp
  have htail : wordValue [(0 : Fin 2), 1].tail = 1 := by simp
  have hα : windowAlpha (m := 2) [0, 1] = 1 / 2 := by rw [windowAlpha_def, htail]; norm_num
  have hβ : windowBeta (m := 2) [0, 1] = 1 := by rw [windowBeta_def, htail]; norm_num
  have hphi := windowPhi_eq_half_shift hα hβ
  have hu0 : zeroWindowIter 2 [0, 1] 0 = [0, 1, 0, 0] := by
    rw [zeroWindowIter_zero, windowInitWord_def, hval]; decide
  have hu1 : zeroWindowIter 2 [0, 1] 1 = [0, 1, 1, 1, 0, 1, 0, 0] := by
    rw [zeroWindowIter_succ, hu0,
      show windowPhi (m := 2) [0, 1] [0, 1, 0, 0] = [0, 1] ++ wordShiftMod [0, 0] from
        hphi [0, 1] [0, 0] rfl, wordShiftMod_def]; decide
  have hu2 : zeroWindowIter 2 [0, 1] 2 = [0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0] := by
    rw [zeroWindowIter_succ, hu1,
      show windowPhi (m := 2) [0, 1] [0, 1, 1, 1, 0, 1, 0, 0] =
        [0, 1, 1, 1] ++ wordShiftMod [0, 1, 0, 0] from
        hphi [0, 1, 1, 1] [0, 1, 0, 0] rfl, wordShiftMod_def]; decide
  have hu3 : zeroWindowIter 2 [0, 1] 3 = [0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1,
      0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0] := by
    rw [zeroWindowIter_succ, hu2,
      show windowPhi (m := 2) [0, 1] [0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0] =
        [0, 1, 1, 1, 1, 0, 1, 1] ++ wordShiftMod [0, 1, 1, 1, 0, 1, 0, 0] from
        hphi [0, 1, 1, 1, 1, 0, 1, 1] [0, 1, 1, 1, 0, 1, 0, 0] rfl, wordShiftMod_def]; decide
  exact ⟨hα, hβ, by rw [zeroWindowHeadBlock_def]; decide, by rw [zeroWindowBlock_def, hu0]; decide,
    by rw [zeroWindowBlock_def, hu1]; decide, by rw [zeroWindowBlock_def, hu2]; decide,
    by rw [zeroWindowBlock_def, hu3]; decide⟩

end ZeroWords

end Papers.arxiv_2304_14595
