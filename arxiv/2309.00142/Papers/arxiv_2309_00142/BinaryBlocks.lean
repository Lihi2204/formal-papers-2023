module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, Lukas Spiegelhofer,
   "Block occurrences in the binary expansion", arXiv:2309.00142,
   https://arxiv.org/abs/2309.00142. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Digits, Block-Counting Functions, and Base-4 Difference Recurrences

This module formalizes the binary digit extraction, left-zero-padded word occurrence counting,
block-counting functions $\lvert t \rvert_{\mathtt{01}}$ and $\mathsf{r}(n) =
\lvert n \rvert_{\mathtt{11}}$ (OEIS `A014081`), and the sixteen base-$4$ recurrence identities for
the forward difference $d(t, n) = \mathsf{r}(n + t) - \mathsf{r}(n)$ from Bartosz Sobolewski and
Lukas Spiegelhofer, *Block occurrences in the binary expansion* (`arXiv:2309.00142`,
`Block_occurences.tex`, Section 1.1, Section 2, and
`\label{lem_d_rec}`).

## Main declarations

* `Papers.arxiv_2309_00142.binaryDigit`: $j$-th binary digit $\delta_j(n) \in \{0, 1\}$.
* `Papers.arxiv_2309_00142.wordOccurrences`: number $\lvert n \rvert_\omega$ of (overlapping)
  occurrences of a big-endian binary word $\omega$ in the left-zero-padded binary expansion of $n$.
* `Papers.arxiv_2309_00142.blockCount01`: number $\lvert t \rvert_{\mathtt{01}}$ of maximal
  contiguous blocks of $\mathtt{1}$s in the binary expansion of $t$.
* `Papers.arxiv_2309_00142.blockOccurrence11`: number $\mathsf{r}(n) =
  \lvert n \rvert_{\mathtt{11}}$ of overlapping occurrences of $\mathtt{11}$ in the binary
  expansion of $n$.
* `Papers.arxiv_2309_00142.blockDiff`: forward difference $d(t, n) = \mathsf{r}(n + t) -
  \mathsf{r}(n)$ and its sixteen base-$4$ recurrences.

## Source correspondence

From `Block_occurences.tex` (`arXiv:2309.00142`):
* Eq. `\eqref{eqn_binary_expansion}` (line 150) & Subsection 1.1 (lines 253–258): `binaryDigit`,
  `wordOccurrences`, `blockCount01`.
* Section 2 (lines 275–288): `blockOccurrence11`, `blockOccurrence11_thirty_one`, `blockDiff`.
* Lemma `\ref{lem_d_rec}` (lines 462–493): `blockDiff_zero_left` and the sixteen base-$4$
  identities `blockDiff_four_mul_*`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_00142

/-! ### Binary digits -/

/-- The $j$-th binary digit $\delta_j(n) = \lfloor n / 2^j \rfloor \bmod 2 \in \{0, 1\}$ of
$n \in \mathbb{N}$ (with $\delta_j(n) = 0$ for $2^j > n$). -/
def binaryDigit (n j : ℕ) : ℕ := (n / 2 ^ j) % 2

/-- Unfolding formula for `binaryDigit`. -/
lemma binaryDigit_def (n j : ℕ) : binaryDigit n j = (n / 2 ^ j) % 2 := rfl

/-- Every binary digit is strictly less than $2$. -/
lemma binaryDigit_lt_two (n j : ℕ) : binaryDigit n j < 2 := Nat.mod_lt _ (by decide)

/-- Every binary digit equals $0$ or $1$. -/
lemma binaryDigit_eq_zero_or_one (n j : ℕ) : binaryDigit n j = 0 ∨ binaryDigit n j = 1 := by
  have h := binaryDigit_lt_two n j; omega

/-- Every binary digit of $0$ is $0$. -/
@[simp, grind =]
lemma binaryDigit_zero (j : ℕ) : binaryDigit 0 j = 0 := by simp [binaryDigit]

/-- If $n < 2^j$, then the $j$-th binary digit of $n$ is $0$. -/
lemma binaryDigit_eq_zero_of_lt {n j : ℕ} (h : n < 2 ^ j) : binaryDigit n j = 0 := by
  simp [binaryDigit, Nat.div_eq_of_lt h]

/-- If $\delta_j(n) = 1$, then $2^j \le n$. -/
lemma two_pow_le_of_binaryDigit_eq_one {n j : ℕ} (h : binaryDigit n j = 1) : 2 ^ j ≤ n := by
  by_contra hlt
  push Not at hlt
  rw [binaryDigit_eq_zero_of_lt hlt] at h
  omega

/-- Shifting the bit index by $1$ corresponds to integer division by $2$. -/
@[simp, grind =]
lemma binaryDigit_succ (n j : ℕ) : binaryDigit n (j + 1) = binaryDigit (n / 2) j := by
  simp [binaryDigit, pow_succ', Nat.div_div_eq_div_mul]

/-- The least-significant binary digit of $2n$ is $0$. -/
@[simp, grind =]
lemma binaryDigit_two_mul_zero (n : ℕ) : binaryDigit (2 * n) 0 = 0 := by
  simp [binaryDigit]

/-- Higher binary digits of $2n$ shift by $1$. -/
@[grind =]
lemma binaryDigit_two_mul_succ (n j : ℕ) : binaryDigit (2 * n) (j + 1) = binaryDigit n j := by
  simp [binaryDigit_succ]

/-- The least-significant binary digit of $2n + 1$ is $1$. -/
@[simp, grind =]
lemma binaryDigit_two_mul_add_one_zero (n : ℕ) : binaryDigit (2 * n + 1) 0 = 1 := by
  simp [binaryDigit, Nat.add_mod]

/-- Higher binary digits of $2n + 1$ shift by $1$. -/
@[grind =]
lemma binaryDigit_two_mul_add_one_succ (n j : ℕ) :
    binaryDigit (2 * n + 1) (j + 1) = binaryDigit n j := by
  rw [binaryDigit_succ]; congr 1; omega

/-! ### Factor-counting functions $\lvert n \rvert_\omega$, $\lvert t \rvert_{\mathtt{01}}$,
and $\mathsf{r}(n)$ -/

/-- Number $\lvert n \rvert_\omega$ of (possibly overlapping) occurrences of a big-endian binary
word $\omega \in \{\mathtt{0}, \mathtt{1}\}^*$ in the left-zero-padded binary expansion of
$n \in \mathbb{N}$. Whenever $\omega$ contains at least one $\mathtt{1}$, every occurrence at
least-significant index $j \ge 0$ satisfies $j \le n$. -/
def wordOccurrences (ω : List Bool) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun j ↦
    ∀ i : Fin ω.length, (binaryDigit n (j + (ω.length - 1 - i)) == 1) = ω[i]).card

/-- Unfolding formula for `wordOccurrences`. -/
lemma wordOccurrences_def (ω : List Bool) (n : ℕ) :
    wordOccurrences ω n = ((Finset.range (n + 1)).filter fun j ↦
      ∀ i : Fin ω.length, (binaryDigit n (j + (ω.length - 1 - i)) == 1) = ω[i]).card := rfl

/-- If $\omega$ contains `true` ($\mathtt{1}$), any occurrence of $\omega$ at index $j$ in $n$
satisfies $j \le n$. -/
lemma le_of_word_match {ω : List Bool} (hω : true ∈ ω) {n j : ℕ}
    (hm : ∀ i : Fin ω.length, (binaryDigit n (j + (ω.length - 1 - i)) == 1) = ω[i]) :
    j ≤ n := by
  rw [List.mem_iff_getElem] at hω
  rcases hω with ⟨i, hi, hget⟩
  have hmi : binaryDigit n (j + (ω.length - 1 - i)) = 1 := by
    have h0 := hm ⟨i, hi⟩
    simpa [hget] using h0
  have hpow := two_pow_le_of_binaryDigit_eq_one hmi
  have hjpow : j < 2 ^ j := Nat.lt_two_pow_self
  have hmono : 2 ^ j ≤ 2 ^ (j + (ω.length - 1 - i)) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Number $\lvert t \rvert_{\mathtt{01}}$ of occurrences of $\mathtt{01}$ in the left-zero-padded
binary expansion of $t$, i.e., the number of maximal blocks of contiguous $\mathtt{1}$s in the
binary expansion of $t$. -/
def blockCount01 (t : ℕ) : ℕ := wordOccurrences [false, true] t

/-- Number $\mathsf{r}(n) = \lvert n \rvert_{\mathtt{11}}$ of (overlapping) occurrences of
$\mathtt{11}$ in the binary expansion of $n$ (OEIS `A014081`). -/
def blockOccurrence11 (n : ℕ) : ℕ := wordOccurrences [true, true] n

/-- Explicit filter-cardinality formula for `blockCount01`. -/
lemma blockCount01_eq_card (t : ℕ) :
    blockCount01 t =
      ((Finset.range (t + 1)).filter fun j ↦
        binaryDigit t (j + 1) = 0 ∧ binaryDigit t j = 1).card := by
  unfold blockCount01 wordOccurrences
  congr 1 with j
  simp only [Finset.mem_filter, Finset.mem_range, List.length_cons, List.length_nil]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have h0 : (binaryDigit t (j + 1) == 1) = false := by
      have := h ⟨0, by decide⟩; simpa using this
    have h1 : (binaryDigit t j == 1) = true := by
      have := h ⟨1, by decide⟩; simpa using this
    simp only [beq_eq_false_iff_ne, beq_iff_eq] at h0 h1
    have hd := binaryDigit_eq_zero_or_one t (j + 1)
    omega
  · rintro ⟨h0, h1⟩ ⟨_ | _ | i, hi⟩
    · dsimp; rw [h0]; rfl
    · dsimp; rw [h1]; rfl
    · omega

/-- Explicit filter-cardinality formula for `blockOccurrence11`. -/
lemma blockOccurrence11_eq_card (n : ℕ) :
    blockOccurrence11 n =
      ((Finset.range (n + 1)).filter fun j ↦
        binaryDigit n (j + 1) = 1 ∧ binaryDigit n j = 1).card := by
  unfold blockOccurrence11 wordOccurrences
  congr 1 with j
  simp only [Finset.mem_filter, Finset.mem_range, List.length_cons, List.length_nil]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have h0 : (binaryDigit n (j + 1) == 1) = true := by
      have := h ⟨0, by decide⟩; simpa using this
    have h1 : (binaryDigit n j == 1) = true := by
      have := h ⟨1, by decide⟩; simpa using this
    simp only [beq_iff_eq] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ ⟨_ | _ | i, hi⟩
    · dsimp; rw [h0]; rfl
    · dsimp; rw [h1]; rfl
    · omega

/-- $\mathsf{r}(0) = 0$. -/
@[simp, grind =]
lemma blockOccurrence11_zero : blockOccurrence11 0 = 0 := by
  rw [blockOccurrence11_eq_card]
  simp

/-- $\lvert 0 \rvert_{\mathtt{01}} = 0$. -/
@[simp, grind =]
lemma blockCount01_zero : blockCount01 0 = 0 := by
  rw [blockCount01_eq_card]
  simp

private lemma card_filter_range_shift {P : ℕ → Prop} [DecidablePred P] {M N : ℕ}
    (hMN : M ≤ N) (hbound : ∀ j, P j → j < M) :
    ((Finset.range N).filter P).card = ((Finset.range M).filter P).card := by
  congr 1 with j
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨_, hp⟩ ↦ ⟨hbound j hp, hp⟩, fun ⟨hj, hp⟩ ↦ ⟨lt_of_lt_of_le hj hMN, hp⟩⟩

private lemma card_filter_succ_split {P : ℕ → Prop} [DecidablePred P] (n : ℕ) :
    ((Finset.range (n + 1)).filter P).card =
      ((Finset.range n).filter fun j ↦ P (j + 1)).card + (if P 0 then 1 else 0) := by
  have heq : (Finset.range (n + 1)).filter P =
      ((Finset.range n).filter fun j ↦ P (j + 1)).image (· + 1) ∪ (if P 0 then {0} else ∅) := by
    ext k
    rcases k with _ | k
    · split_ifs <;> simp [*]
    · split_ifs <;> simp [*]
  have hdisj : Disjoint (((Finset.range n).filter fun j ↦ P (j + 1)).image (· + 1))
      (if P 0 then {0} else ∅) := by
    split_ifs <;> simp
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (add_left_injective 1)]
  split_ifs <;> simp

/-- Appending a trailing $\mathtt{0}$ preserves $\mathsf{r}(n)$:
$\mathsf{r}(2n) = \mathsf{r}(n)$. -/
@[simp, grind =]
theorem blockOccurrence11_two_mul (n : ℕ) : blockOccurrence11 (2 * n) = blockOccurrence11 n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [blockOccurrence11_eq_card, blockOccurrence11_eq_card, card_filter_succ_split]
  have h0 : ¬ (binaryDigit (2 * n) (0 + 1) = 1 ∧ binaryDigit (2 * n) 0 = 1) := by
    rw [binaryDigit_two_mul_zero]; omega
  split_ifs
  rw [add_zero]
  simp only [binaryDigit_two_mul_succ]
  refine card_filter_range_shift (by omega) fun j hj ↦ ?_
  have hle := two_pow_le_of_binaryDigit_eq_one hj.2
  have hjlt : j < n := lt_of_lt_of_le Nat.lt_two_pow_self hle
  omega

/-- Appending a trailing $\mathtt{1}$ increments $\mathsf{r}(m)$ iff the least-significant bit of
$m$ is $1$. -/
theorem blockOccurrence11_two_mul_add_one (m : ℕ) :
    blockOccurrence11 (2 * m + 1) =
      blockOccurrence11 m + (if binaryDigit m 0 = 1 then 1 else 0) := by
  rw [blockOccurrence11_eq_card, blockOccurrence11_eq_card, card_filter_succ_split]
  simp only [binaryDigit_two_mul_add_one_succ, binaryDigit_two_mul_add_one_zero, and_true]
  congr 1
  refine card_filter_range_shift (by omega) fun j hj ↦ ?_
  have hle := two_pow_le_of_binaryDigit_eq_one hj.2
  have hjlt : j < m := lt_of_lt_of_le Nat.lt_two_pow_self hle
  omega

/-- Appending $\mathtt{01}$ preserves $\mathsf{r}(n)$: $\mathsf{r}(4n + 1) = \mathsf{r}(n)$. -/
@[simp, grind =]
theorem blockOccurrence11_four_mul_add_one (n : ℕ) :
    blockOccurrence11 (4 * n + 1) = blockOccurrence11 n := by
  have h4 : 4 * n + 1 = 2 * (2 * n) + 1 := by omega
  rw [h4, blockOccurrence11_two_mul_add_one, binaryDigit_two_mul_zero]
  simp

/-- Appending $\mathtt{11}$ increments $\mathsf{r}$ by $1$:
$\mathsf{r}(4n + 3) = \mathsf{r}(2n + 1) + 1$. -/
@[simp, grind =]
theorem blockOccurrence11_four_mul_add_three (n : ℕ) :
    blockOccurrence11 (4 * n + 3) = blockOccurrence11 (2 * n + 1) + 1 := by
  have h4 : 4 * n + 3 = 2 * (2 * n + 1) + 1 := by omega
  rw [h4, blockOccurrence11_two_mul_add_one, binaryDigit_two_mul_add_one_zero]
  simp

/-- Explicit evaluation $\mathsf{r}(31) = 4$ for $31 = (\mathtt{11111})_2$. -/
theorem blockOccurrence11_thirty_one : blockOccurrence11 31 = 4 := by
  rw [show (31 : ℕ) = 4 * 7 + 3 by norm_num, blockOccurrence11_four_mul_add_three,
    show 2 * 7 + 1 = 4 * 3 + 3 by norm_num, blockOccurrence11_four_mul_add_three,
    show 2 * 3 + 1 = 4 * 1 + 3 by norm_num, blockOccurrence11_four_mul_add_three,
    show 2 * 1 + 1 = 4 * 0 + 3 by norm_num, blockOccurrence11_four_mul_add_three,
    show 2 * 0 + 1 = 4 * 0 + 1 by norm_num, blockOccurrence11_four_mul_add_one,
    blockOccurrence11_zero]

/-- Appending a trailing $\mathtt{0}$ preserves $\lvert t \rvert_{\mathtt{01}}$:
$\lvert 2t \rvert_{\mathtt{01}} = \lvert t \rvert_{\mathtt{01}}$. -/
@[simp, grind =]
theorem blockCount01_two_mul (t : ℕ) : blockCount01 (2 * t) = blockCount01 t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  rw [blockCount01_eq_card, blockCount01_eq_card, card_filter_succ_split]
  have h0 : ¬ (binaryDigit (2 * t) (0 + 1) = 0 ∧ binaryDigit (2 * t) 0 = 1) := by
    rw [binaryDigit_two_mul_zero]; omega
  split_ifs
  rw [add_zero]
  simp only [binaryDigit_two_mul_succ]
  refine card_filter_range_shift (by omega) fun j hj ↦ ?_
  have hle := two_pow_le_of_binaryDigit_eq_one hj.2
  have hjlt : j < t := lt_of_lt_of_le Nat.lt_two_pow_self hle
  omega

/-- Appending a trailing $\mathtt{1}$ increments $\lvert m \rvert_{\mathtt{01}}$ iff the
least-significant bit of $m$ is $0$. -/
theorem blockCount01_two_mul_add_one (m : ℕ) :
    blockCount01 (2 * m + 1) = blockCount01 m + (if binaryDigit m 0 = 0 then 1 else 0) := by
  rw [blockCount01_eq_card, blockCount01_eq_card, card_filter_succ_split]
  simp only [binaryDigit_two_mul_add_one_succ, binaryDigit_two_mul_add_one_zero, and_true]
  congr 1
  refine card_filter_range_shift (by omega) fun j hj ↦ ?_
  have hle := two_pow_le_of_binaryDigit_eq_one hj.2
  have hjlt : j < m := lt_of_lt_of_le Nat.lt_two_pow_self hle
  omega

/-- Appending $\mathtt{01}$ increases $\lvert t \rvert_{\mathtt{01}}$ by $1$:
$\lvert 4t + 1 \rvert_{\mathtt{01}} = \lvert t \rvert_{\mathtt{01}} + 1$. -/
@[simp, grind =]
theorem blockCount01_four_mul_add_one (t : ℕ) :
    blockCount01 (4 * t + 1) = blockCount01 t + 1 := by
  have h4 : 4 * t + 1 = 2 * (2 * t) + 1 := by omega
  rw [h4, blockCount01_two_mul_add_one, binaryDigit_two_mul_zero]
  simp

/-- Appending $\mathtt{11}$ preserves $\lvert t \rvert_{\mathtt{01}}$:
$\lvert 4t + 3 \rvert_{\mathtt{01}} = \lvert 2t + 1 \rvert_{\mathtt{01}}$. -/
@[simp, grind =]
theorem blockCount01_four_mul_add_three (t : ℕ) :
    blockCount01 (4 * t + 3) = blockCount01 (2 * t + 1) := by
  have h4 : 4 * t + 3 = 2 * (2 * t + 1) + 1 := by omega
  rw [h4, blockCount01_two_mul_add_one, binaryDigit_two_mul_add_one_zero]
  simp

/-- $\lvert 1 \rvert_{\mathtt{01}} = 1$. -/
@[simp, grind =]
lemma blockCount01_one : blockCount01 1 = 1 := by
  have h1 : (1 : ℕ) = 4 * 0 + 1 := by norm_num
  rw [h1, blockCount01_four_mul_add_one, blockCount01_zero]

/-- Appending $k$ trailing zeros preserves $\lvert t \rvert_{\mathtt{01}}$:
$\lvert 2^k t \rvert_{\mathtt{01}} = \lvert t \rvert_{\mathtt{01}}$. -/
@[simp, grind =]
theorem blockCount01_two_pow_mul (k t : ℕ) : blockCount01 (2 ^ k * t) = blockCount01 t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, blockCount01_two_mul, ih]

/-- Appending $k \ge 1$ trailing ones to $t$ produces the same number of $\mathtt{01}$ blocks as
appending a single $\mathtt{1}$: $\lvert 2^k t + 2^k - 1 \rvert_{\mathtt{01}} =
\lvert 2t + 1 \rvert_{\mathtt{01}}$. -/
theorem blockCount01_two_pow_mul_add_pred {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    blockCount01 (2 ^ k * t + 2 ^ k - 1) = blockCount01 (2 * t + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow_succ : 2 ^ (1 + (m + 1)) = 2 * 2 ^ (1 + m) := by
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega, pow_succ']
    have hpow_m : 2 ^ (1 + m) = 2 * 2 ^ m := by
      rw [show 1 + m = m + 1 by omega, pow_succ']
    have hpm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hrew : 2 ^ (1 + (m + 1)) * t + 2 ^ (1 + (m + 1)) - 1 =
        4 * (2 ^ m * t + 2 ^ m - 1) + 3 := by
      rw [hpow_succ, hpow_m]
      have hmul : 2 * (2 * 2 ^ m) * t = 4 * (2 ^ m * t) := by ring
      omega
    have hrew2 : 2 ^ (1 + m) * t + 2 ^ (1 + m) - 1 =
        2 * (2 ^ m * t + 2 ^ m - 1) + 1 := by
      rw [hpow_m]
      have hmul : 2 * 2 ^ m * t = 2 * (2 ^ m * t) := by ring
      omega
    rw [hrew, blockCount01_four_mul_add_three, ← hrew2]
    exact ih (by omega)

/-- Every positive integer $t \ge 1$ has at least one $\mathtt{01}$ block:
$1 \le \lvert t \rvert_{\mathtt{01}}$. -/
theorem one_le_blockCount01_of_pos {t : ℕ} (ht : 1 ≤ t) : 1 ≤ blockCount01 t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases eq_or_ne t 1 with rfl | ht1
    · simp
    · have hmod4 : t % 4 < 4 := Nat.mod_lt t (by decide)
      have hdiv4 : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
      rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show m + m = 2 * m by omega, blockCount01_two_mul]
        exact ih m (by omega) (by omega)
      · rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · rw [show 2 * (q + q) + 1 = 4 * q + 1 by omega, blockCount01_four_mul_add_one]
          omega
        · rw [show 2 * (2 * q + 1) + 1 = 4 * q + 3 by omega, blockCount01_four_mul_add_three]
          exact ih (2 * q + 1) (by omega) (by omega)

/-- Conversely, $\lvert t \rvert_{\mathtt{01}} = 0$ if and only if $t = 0$. -/
@[simp, grind =]
theorem blockCount01_eq_zero_iff (t : ℕ) : blockCount01 t = 0 ↔ t = 0 := by
  constructor
  · intro h
    by_contra ht0
    have h1 := one_le_blockCount01_of_pos (Nat.one_le_iff_ne_zero.mpr ht0)
    omega
  · rintro rfl; simp

/-! ### Forward difference $d(t, n) = \mathsf{r}(n + t) - \mathsf{r}(n)$ -/

/-- Forward difference $d(t, n) = \mathsf{r}(n + t) - \mathsf{r}(n) \in \mathbb{Z}$ for
$t, n \in \mathbb{N}$. -/
def blockDiff (t n : ℕ) : ℤ := (blockOccurrence11 (n + t) : ℤ) - (blockOccurrence11 n : ℤ)

/-- Unfolding formula for `blockDiff`. -/
lemma blockDiff_def (t n : ℕ) :
    blockDiff t n = (blockOccurrence11 (n + t) : ℤ) - (blockOccurrence11 n : ℤ) := rfl

/-- Base identity $d(0, n) = 0$. -/
@[simp, grind =]
theorem blockDiff_zero_left (n : ℕ) : blockDiff 0 n = 0 := by
  simp [blockDiff]

/-- Base-$4$ recurrence for $d(4t, 4n)$: $d(4t, 4n) = d(2t, 2n)$. -/
theorem blockDiff_four_mul_zero_zero (t n : ℕ) :
    blockDiff (4 * t) (4 * n) = blockDiff (2 * t) (2 * n) := by
  unfold blockDiff
  have h1 : 4 * n + 4 * t = 2 * (2 * n + 2 * t) := by omega
  have h2 : 4 * n = 2 * (2 * n) := by omega
  rw [h1, h2, blockOccurrence11_two_mul, blockOccurrence11_two_mul]

/-- Base-$4$ recurrence for $d(4t, 4n + 1)$: $d(4t, 4n + 1) = d(2t, 2n)$. -/
theorem blockDiff_four_mul_zero_one (t n : ℕ) :
    blockDiff (4 * t) (4 * n + 1) = blockDiff (2 * t) (2 * n) := by
  unfold blockDiff
  have h1 : 4 * n + 1 + 4 * t = 4 * (n + t) + 1 := by omega
  have h2 : 2 * n + 2 * t = 2 * (n + t) := by omega
  rw [h1, blockOccurrence11_four_mul_add_one, blockOccurrence11_four_mul_add_one, h2,
    blockOccurrence11_two_mul, blockOccurrence11_two_mul]

/-- Base-$4$ recurrence for $d(4t, 4n + 2)$: $d(4t, 4n + 2) = d(2t, 2n + 1)$. -/
theorem blockDiff_four_mul_zero_two (t n : ℕ) :
    blockDiff (4 * t) (4 * n + 2) = blockDiff (2 * t) (2 * n + 1) := by
  unfold blockDiff
  have h1 : 4 * n + 2 + 4 * t = 2 * (2 * n + 1 + 2 * t) := by omega
  have h2 : 4 * n + 2 = 2 * (2 * n + 1) := by omega
  rw [h1, h2, blockOccurrence11_two_mul, blockOccurrence11_two_mul]

/-- Base-$4$ recurrence for $d(4t, 4n + 3)$: $d(4t, 4n + 3) = d(2t, 2n + 1)$. -/
theorem blockDiff_four_mul_zero_three (t n : ℕ) :
    blockDiff (4 * t) (4 * n + 3) = blockDiff (2 * t) (2 * n + 1) := by
  unfold blockDiff
  have h1 : 4 * n + 3 + 4 * t = 4 * (n + t) + 3 := by omega
  have h2 : 2 * (n + t) + 1 = 2 * n + 1 + 2 * t := by omega
  rw [h1, blockOccurrence11_four_mul_add_three, blockOccurrence11_four_mul_add_three, h2]
  push_cast; ring

/-- Base-$4$ recurrence for $d(4t + 1, 4n)$: $d(4t + 1, 4n) = d(2t, 2n)$. -/
theorem blockDiff_four_mul_one_zero (t n : ℕ) :
    blockDiff (4 * t + 1) (4 * n) = blockDiff (2 * t) (2 * n) := by
  unfold blockDiff
  have h1 : 4 * n + (4 * t + 1) = 4 * (n + t) + 1 := by omega
  have h2 : 4 * n = 2 * (2 * n) := by omega
  have h3 : 2 * n + 2 * t = 2 * (n + t) := by omega
  rw [h1, h2, blockOccurrence11_four_mul_add_one, blockOccurrence11_two_mul, h3,
    blockOccurrence11_two_mul, blockOccurrence11_two_mul]

/-- Base-$4$ recurrence for $d(4t + 1, 4n + 1)$: $d(4t + 1, 4n + 1) = d(2t + 1, 2n)$. -/
theorem blockDiff_four_mul_one_one (t n : ℕ) :
    blockDiff (4 * t + 1) (4 * n + 1) = blockDiff (2 * t + 1) (2 * n) := by
  unfold blockDiff
  have h1 : 4 * n + 1 + (4 * t + 1) = 2 * (2 * n + (2 * t + 1)) := by omega
  rw [h1, blockOccurrence11_two_mul, blockOccurrence11_four_mul_add_one,
    blockOccurrence11_two_mul]

/-- Base-$4$ recurrence for $d(4t + 1, 4n + 2)$: $d(4t + 1, 4n + 2) = d(2t, 2n + 1) + 1$. -/
theorem blockDiff_four_mul_one_two (t n : ℕ) :
    blockDiff (4 * t + 1) (4 * n + 2) = blockDiff (2 * t) (2 * n + 1) + 1 := by
  unfold blockDiff
  have h1 : 4 * n + 2 + (4 * t + 1) = 4 * (n + t) + 3 := by omega
  have h2 : 4 * n + 2 = 2 * (2 * n + 1) := by omega
  have h3 : 2 * (n + t) + 1 = 2 * n + 1 + 2 * t := by omega
  rw [h1, h2, blockOccurrence11_four_mul_add_three, blockOccurrence11_two_mul, h3]
  push_cast; ring

/-- Base-$4$ recurrence for $d(4t + 1, 4n + 3)$: $d(4t + 1, 4n + 3) = d(2t + 1, 2n + 1) - 1$. -/
theorem blockDiff_four_mul_one_three (t n : ℕ) :
    blockDiff (4 * t + 1) (4 * n + 3) = blockDiff (2 * t + 1) (2 * n + 1) - 1 := by
  unfold blockDiff
  have h1 : 4 * n + 3 + (4 * t + 1) = 2 * (2 * n + 1 + (2 * t + 1)) := by omega
  rw [h1, blockOccurrence11_two_mul, blockOccurrence11_four_mul_add_three]
  push_cast; ring

/-- Base-$4$ recurrence for $d(4t + 2, 4n)$: $d(4t + 2, 4n) = d(2t + 1, 2n)$. -/
theorem blockDiff_four_mul_two_zero (t n : ℕ) :
    blockDiff (4 * t + 2) (4 * n) = blockDiff (2 * t + 1) (2 * n) := by
  unfold blockDiff
  have h1 : 4 * n + (4 * t + 2) = 2 * (2 * n + (2 * t + 1)) := by omega
  have h2 : 4 * n = 2 * (2 * n) := by omega
  rw [h1, h2, blockOccurrence11_two_mul, blockOccurrence11_two_mul, blockOccurrence11_two_mul]

/-- Base-$4$ recurrence for $d(4t + 2, 4n + 1)$: $d(4t + 2, 4n + 1) = d(2t + 1, 2n) + 1$. -/
theorem blockDiff_four_mul_two_one (t n : ℕ) :
    blockDiff (4 * t + 2) (4 * n + 1) = blockDiff (2 * t + 1) (2 * n) + 1 := by
  unfold blockDiff
  have h1 : 4 * n + 1 + (4 * t + 2) = 4 * (n + t) + 3 := by omega
  have h2 : 2 * (n + t) + 1 = 2 * n + (2 * t + 1) := by omega
  rw [h1, blockOccurrence11_four_mul_add_three, blockOccurrence11_four_mul_add_one, h2,
    blockOccurrence11_two_mul]
  push_cast; ring

/-- Base-$4$ recurrence for $d(4t + 2, 4n + 2)$: $d(4t + 2, 4n + 2) = d(2t + 1, 2n + 1)$. -/
theorem blockDiff_four_mul_two_two (t n : ℕ) :
    blockDiff (4 * t + 2) (4 * n + 2) = blockDiff (2 * t + 1) (2 * n + 1) := by
  unfold blockDiff
  have h1 : 4 * n + 2 + (4 * t + 2) = 2 * (2 * n + 1 + (2 * t + 1)) := by omega
  have h2 : 4 * n + 2 = 2 * (2 * n + 1) := by omega
  rw [h1, h2, blockOccurrence11_two_mul, blockOccurrence11_two_mul]

/-- Base-$4$ recurrence for $d(4t + 2, 4n + 3)$: $d(4t + 2, 4n + 3) = d(2t + 1, 2n + 1) - 1$. -/
theorem blockDiff_four_mul_two_three (t n : ℕ) :
    blockDiff (4 * t + 2) (4 * n + 3) = blockDiff (2 * t + 1) (2 * n + 1) - 1 := by
  unfold blockDiff
  have h1 : 4 * n + 3 + (4 * t + 2) = 4 * (n + t + 1) + 1 := by omega
  have h3 : 2 * (n + t + 1) = 2 * n + 1 + (2 * t + 1) := by omega
  rw [h1, blockOccurrence11_four_mul_add_one, blockOccurrence11_four_mul_add_three,
    ← blockOccurrence11_two_mul (n + t + 1), h3]
  push_cast; ring

/-- Base-$4$ recurrence for $d(4t + 3, 4n)$: $d(4t + 3, 4n) = d(2t + 1, 2n) + 1$. -/
theorem blockDiff_four_mul_three_zero (t n : ℕ) :
    blockDiff (4 * t + 3) (4 * n) = blockDiff (2 * t + 1) (2 * n) + 1 := by
  unfold blockDiff
  have h1 : 4 * n + (4 * t + 3) = 4 * (n + t) + 3 := by omega
  have h2 : 4 * n = 2 * (2 * n) := by omega
  have h3 : 2 * (n + t) + 1 = 2 * n + (2 * t + 1) := by omega
  rw [h1, h2, blockOccurrence11_four_mul_add_three, blockOccurrence11_two_mul, h3,
    blockOccurrence11_two_mul]
  push_cast; ring

/-- Base-$4$ recurrence for $d(4t + 3, 4n + 1)$: $d(4t + 3, 4n + 1) = d(2t + 2, 2n)$. -/
theorem blockDiff_four_mul_three_one (t n : ℕ) :
    blockDiff (4 * t + 3) (4 * n + 1) = blockDiff (2 * t + 2) (2 * n) := by
  unfold blockDiff
  have h1 : 4 * n + 1 + (4 * t + 3) = 2 * (2 * n + (2 * t + 2)) := by omega
  rw [h1, blockOccurrence11_two_mul, blockOccurrence11_four_mul_add_one,
    blockOccurrence11_two_mul]

/-- Base-$4$ recurrence for $d(4t + 3, 4n + 2)$: $d(4t + 3, 4n + 2) = d(2t + 1, 2n + 1)$. -/
theorem blockDiff_four_mul_three_two (t n : ℕ) :
    blockDiff (4 * t + 3) (4 * n + 2) = blockDiff (2 * t + 1) (2 * n + 1) := by
  unfold blockDiff
  have h1 : 4 * n + 2 + (4 * t + 3) = 4 * (n + t + 1) + 1 := by omega
  have h2 : 4 * n + 2 = 2 * (2 * n + 1) := by omega
  have h3 : 2 * (n + t + 1) = 2 * n + 1 + (2 * t + 1) := by omega
  rw [h1, h2, blockOccurrence11_four_mul_add_one, blockOccurrence11_two_mul,
    ← blockOccurrence11_two_mul (n + t + 1), h3]

/-- Base-$4$ recurrence for $d(4t + 3, 4n + 3)$: $d(4t + 3, 4n + 3) = d(2t + 2, 2n + 1) - 1$. -/
theorem blockDiff_four_mul_three_three (t n : ℕ) :
    blockDiff (4 * t + 3) (4 * n + 3) = blockDiff (2 * t + 2) (2 * n + 1) - 1 := by
  unfold blockDiff
  have h1 : 4 * n + 3 + (4 * t + 3) = 2 * (2 * n + 1 + (2 * t + 2)) := by omega
  rw [h1, blockOccurrence11_two_mul, blockOccurrence11_four_mul_add_three]
  push_cast; ring

end Papers.arxiv_2309_00142
