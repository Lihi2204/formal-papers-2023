module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jarosław Grytczuk, Bartłomiej Pawlik, and Mariusz Pleszczyński, "Variations on shuffle squares",
arXiv:2308.13882 (v2), https://arxiv.org/abs/2308.13882v2. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2308_13882.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Shuffle Squares with Two `1`'s and Centered Triangular Enumeration

This module formalizes Section 2.5 ("The number of binary shuffle squares with two `1`'s") of
Jarosław Grytczuk, Bartłomiej Pawlik, and Mariusz Pleszczyński, *Variations on shuffle squares*
(`arXiv:2308.13882v2`):

1. **The finite set $\mathtt{B}(2n, 2k)$ (`binaryShuffleSquares`)**: computable `Finset` of all
   binary shuffle squares `w : List Bool` of length `2 * n` with `w.count true = 2 * k`, together
   with the explicit evaluations $\mathtt{B}(2, 2)$ and $\mathtt{B}(4, 2)$, boundary cardinalities
   $|\mathtt{B}(2n, 0)| = |\mathtt{B}(2n, 2n)| = 1$, and complementation symmetry
   $|\mathtt{B}(2n, 2k)| = |\mathtt{B}(2n, 2n - 2k)|$ for $k \le n$.
2. **Factor characterization of $\mathtt{B}(2n, 2)$ (`mem_binaryShuffleSquares_one_iff`)**:
   canonical unique decomposition of every binary word with two `true`s as
   $0^p 1 0^k 1 0^s$ (`exists_eq_two_ones_decomp`) and proof that a binary word of length $2n$
   with two `1`'s is a shuffle square if and only if it either begins with an even-length prefix
   $0\cdots 011$ or contains a factor $10\cdots 01$ of length $l$ with $3 \le l \le n + 1$, plus
   positive and negative non-vacuity checks at $n = 3$.
3. **Centered triangular enumeration (`card_binaryShuffleSquares_one`)**: exact divisibility
   $2 \mid 3n(n - 1)$ and the closed-form count $|\mathtt{B}(2n, 2)| = \frac{3n(n - 1)}{2} + 1$ for
   all $n \ge 1$ in both `ℕ` and `ℚ` (`card_binaryShuffleSquares_one_rat`), alongside the
   OEIS A005448 initial values $1, 4, 10, 19, 31$ for $n = 1, 2, 3, 4, 5$.

## Main declarations

- `binaryShuffleSquares`, `mem_binaryShuffleSquares`, `binaryShuffleSquares_one_one`,
  `binaryShuffleSquares_two_one`, `card_binaryShuffleSquares_two_one`,
  `card_binaryShuffleSquares_zero`, `card_binaryShuffleSquares_self`,
  `card_binaryShuffleSquares_sub`: the finite set $\mathtt{B}(2n, 2k)$, small examples, boundary
  values, and bit-flip symmetry.
- `twoOnesWord`, `twoOnesWord_eq_iff`, `exists_eq_two_ones_decomp`,
  `mem_binaryShuffleSquares_one_iff`, `mem_binaryShuffleSquares_three_one_witness`,
  `not_mem_binaryShuffleSquares_three_one_odd_prefix`,
  `not_mem_binaryShuffleSquares_three_one_wide_gap`: unique $0^p 1 0^k 1 0^s$ factorization,
  characterization of $\mathtt{B}(2n, 2)$, and $n = 3$ witnesses.
- `even_three_mul_mul_sub_one`, `card_binaryShuffleSquares_one`,
  `card_binaryShuffleSquares_one_rat`, `card_binaryShuffleSquares_one_small`: centered triangular
  enumeration of $\mathtt{B}(2n, 2)$ and initial values.

## Source correspondence

- `Variations.tex`, Section 2.5 (`\label{bss}`, lines 312–390):
  - Definition of $\mathtt{B}(2n, 2k)$, examples $\mathtt{B}(2, 2)$ and $\mathtt{B}(4, 2)$,
    $|\mathtt{B}(2n, 0)| = |\mathtt{B}(2n, 2n)| = 1$, and
    $|\mathtt{B}(2n, 2k)| = |\mathtt{B}(2n, 2n - 2k)|$ (lines 314–321):
    `binaryShuffleSquares`, `mem_binaryShuffleSquares`, `binaryShuffleSquares_one_one`,
    `binaryShuffleSquares_two_one`, `card_binaryShuffleSquares_two_one`,
    `card_binaryShuffleSquares_zero`, `card_binaryShuffleSquares_self`,
    `card_binaryShuffleSquares_sub`.
  - `\label{ThChar}` (lines 323–348): `exists_eq_two_ones_decomp`,
    `mem_binaryShuffleSquares_one_iff`.
  - `\label{CorTrian}` and `\label{TabNum}` row $2k = 2$ (lines 350–389):
    `even_three_mul_mul_sub_one`, `card_binaryShuffleSquares_one`,
    `card_binaryShuffleSquares_one_rat`, `card_binaryShuffleSquares_one_small`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_13882

open List

/-! ### 1. The finite set $\mathtt{B}(2n, 2k)$ (`binaryShuffleSquares`) -/

/-- The finite set $\mathtt{B}(2n, 2k)$ of all binary shuffle squares `w : List Bool` of length
`2 * n` with `w.count true = 2 * k`. -/
def binaryShuffleSquares (n k : ℕ) : Finset (List Bool) :=
  ((Finset.univ : Finset (Fin (2 * n) → Bool)).image List.ofFn).filter
    fun w ↦ w.count true = 2 * k ∧ IsShuffleSquare w

lemma binaryShuffleSquares_def (n k : ℕ) :
    binaryShuffleSquares n k =
      ((Finset.univ : Finset (Fin (2 * n) → Bool)).image List.ofFn).filter
        fun w ↦ w.count true = 2 * k ∧ IsShuffleSquare w := rfl

@[simp, grind =]
theorem mem_binaryShuffleSquares {n k : ℕ} {w : List Bool} :
    w ∈ binaryShuffleSquares n k ↔
      w.length = 2 * n ∧ w.count true = 2 * k ∧ IsShuffleSquare w := by
  simp only [binaryShuffleSquares, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨f, hf⟩, hc, hshuf⟩ ↦ ⟨by rw [← hf, length_ofFn], hc, hshuf⟩,
    fun ⟨hlen, hc, hshuf⟩ ↦ ?_⟩
  refine ⟨⟨fun i ↦ w.get (i.cast hlen.symm), ?_⟩, hc, hshuf⟩
  exact ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp

/-- Explicit evaluation $\mathtt{B}(2, 2) = \{\mathtt{11}\}$. -/
theorem binaryShuffleSquares_one_one : binaryShuffleSquares 1 1 = {[true, true]} := by decide

/-- Explicit evaluation
$\mathtt{B}(4, 2) = \{\mathtt{0011}, \mathtt{0101}, \mathtt{1010}, \mathtt{1100}\}$. -/
theorem binaryShuffleSquares_two_one :
    binaryShuffleSquares 2 1 =
      {[false, false, true, true], [false, true, false, true],
       [true, false, true, false], [true, true, false, false]} := by decide

/-- The set $\mathtt{B}(4, 2)$ has cardinality $4$. -/
theorem card_binaryShuffleSquares_two_one : (binaryShuffleSquares 2 1).card = 4 := by
  rw [binaryShuffleSquares_two_one]; decide

private lemma count_true_add_count_false (w : List Bool) :
    w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rw [count_cons_of_ne Bool.false_ne_true, count_cons_self, length_cons]; omega
    · rw [count_cons_self, count_cons_of_ne Bool.false_ne_true.symm, length_cons]; omega

private lemma count_true_map_not (w : List Bool) :
    (w.map (!·)).count true = w.count false := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simpa [map_cons] using ih

@[simp]
private lemma count_true_replicate_false (m : ℕ) : (List.replicate m false).count true = 0 :=
  count_eq_zero.mpr (by simp)

/-- The set $\mathtt{B}(2n, 0)$ consists solely of the all-`false` word $0^{2n}$. -/
theorem binaryShuffleSquares_zero (n : ℕ) :
    binaryShuffleSquares n 0 = {List.replicate (2 * n) false} := by
  ext w
  rw [mem_binaryShuffleSquares, Finset.mem_singleton]
  refine ⟨fun ⟨hlen, hc, _⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [Nat.mul_zero, count_eq_zero] at hc
    exact eq_replicate_iff.mpr ⟨hlen, fun b hb ↦ by cases b; exacts [rfl, False.elim (hc hb)]⟩
  · subst h
    refine ⟨length_replicate, by simp, ?_⟩
    have h2 : 2 * n = n + n := Nat.two_mul n
    rw [h2, replicate_add]
    exact isShuffleSquare_self_append (List.replicate n false)

/-- There is a unique binary shuffle square of length $2n$ with zero `1`'s:
$|\mathtt{B}(2n, 0)| = 1$. -/
@[simp]
theorem card_binaryShuffleSquares_zero (n : ℕ) : (binaryShuffleSquares n 0).card = 1 := by
  rw [binaryShuffleSquares_zero, Finset.card_singleton]

/-- The set $\mathtt{B}(2n, 2n)$ consists solely of the all-`true` word $1^{2n}$. -/
theorem binaryShuffleSquares_self (n : ℕ) :
    binaryShuffleSquares n n = {List.replicate (2 * n) true} := by
  ext w
  rw [mem_binaryShuffleSquares, Finset.mem_singleton]
  refine ⟨fun ⟨hlen, hc, _⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hcf : w.count false = 0 := by
      have hsum := count_true_add_count_false w
      omega
    rw [count_eq_zero] at hcf
    exact eq_replicate_iff.mpr ⟨hlen, fun b hb ↦ by cases b; exacts [False.elim (hcf hb), rfl]⟩
  · subst h
    refine ⟨length_replicate, by simp, ?_⟩
    have h2 : 2 * n = n + n := Nat.two_mul n
    rw [h2, replicate_add]
    exact isShuffleSquare_self_append (List.replicate n true)

/-- There is a unique binary shuffle square of length $2n$ with $2n$ `1`'s:
$|\mathtt{B}(2n, 2n)| = 1$. -/
@[simp]
theorem card_binaryShuffleSquares_self (n : ℕ) : (binaryShuffleSquares n n).card = 1 := by
  rw [binaryShuffleSquares_self, Finset.card_singleton]

/-- Bitwise complementation $w \mapsto \neg w$ induces the cardinality symmetry
$|\mathtt{B}(2n, 2k)| = |\mathtt{B}(2n, 2n - 2k)|$ for all $k \le n$. -/
theorem card_binaryShuffleSquares_sub {n k : ℕ} (hk : k ≤ n) :
    (binaryShuffleSquares n k).card = (binaryShuffleSquares n (n - k)).card := by
  have hmap_not : ∀ {m : ℕ} {w : List Bool}, m ≤ n →
      w ∈ binaryShuffleSquares n m → w.map (!·) ∈ binaryShuffleSquares n (n - m) := by
    intro m w hm hw
    obtain ⟨hlen, hc, hshuf⟩ := mem_binaryShuffleSquares.mp hw
    refine mem_binaryShuffleSquares.mpr ⟨by rw [length_map, hlen], ?_, hshuf.map (!·)⟩
    rw [count_true_map_not]
    have hsum := count_true_add_count_false w
    omega
  have hinvol : ∀ w : List Bool, (w.map (!·)).map (!·) = w := by
    intro w; rw [map_map]; simp [Function.comp_def]
  refine Finset.card_bij (fun w _ ↦ w.map (!·))
    (fun w hw ↦ hmap_not hk hw)
    (fun w₁ _ w₂ _ h ↦ by simpa [hinvol] using congrArg (List.map (!·)) h)
    (fun v hv ↦ ⟨v.map (!·), ?_, hinvol v⟩)
  have hsub : n - (n - k) = k := by omega
  simpa [hsub] using hmap_not (Nat.sub_le n k) hv

/-! ### 2. Canonical two-`1`'s decomposition and characterization of $\mathtt{B}(2n, 2)$ -/

/-- Canonical binary word $0^p 1 0^k 1 0^s$ with exactly two occurrences of `true`. -/
def twoOnesWord (p k s : ℕ) : List Bool :=
  List.replicate p false ++ [true] ++ List.replicate k false ++ [true] ++ List.replicate s false

lemma twoOnesWord_def (p k s : ℕ) :
    twoOnesWord p k s =
      List.replicate p false ++ [true] ++ List.replicate k false ++ [true] ++
        List.replicate s false := rfl

@[simp, grind =]
theorem length_twoOnesWord (p k s : ℕ) : (twoOnesWord p k s).length = p + k + s + 2 := by
  simp [twoOnesWord]; omega

@[simp, grind =]
theorem count_true_twoOnesWord (p k s : ℕ) : (twoOnesWord p k s).count true = 2 := by
  simp [twoOnesWord]

private lemma replicate_false_append_true_inj {a₁ a₂ : ℕ} {u₁ u₂ : List Bool}
    (h : List.replicate a₁ false ++ true :: u₁ = List.replicate a₂ false ++ true :: u₂) :
    a₁ = a₂ ∧ u₁ = u₂ := by
  induction a₁ generalizing a₂ with
  | zero =>
    cases a₂ with
    | zero => simpa using h
    | succ a₂ => simp [replicate_succ] at h
  | succ a₁ ih =>
    cases a₂ with
    | zero => simp [replicate_succ] at h
    | succ a₂ =>
      simp only [replicate_succ, cons_append, cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

/-- `twoOnesWord` is injective in all three run-length parameters `(p, k, s)`. -/
@[simp, grind =]
theorem twoOnesWord_eq_iff {p₁ k₁ s₁ p₂ k₂ s₂ : ℕ} :
    twoOnesWord p₁ k₁ s₁ = twoOnesWord p₂ k₂ s₂ ↔ p₁ = p₂ ∧ k₁ = k₂ ∧ s₁ = s₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl, rfl⟩ ↦ rfl⟩
  simp only [twoOnesWord, append_assoc, singleton_append] at h
  obtain ⟨rfl, h'⟩ := replicate_false_append_true_inj h
  obtain ⟨rfl, h''⟩ := replicate_false_append_true_inj h'
  exact ⟨rfl, rfl, by simpa using congrArg List.length h''⟩

private lemma exists_of_count_true_eq_one {w : List Bool} (h : w.count true = 1) :
    ∃ p s : ℕ, w = List.replicate p false ++ [true] ++ List.replicate s false := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    cases b
    · simp only [count_cons_of_ne Bool.false_ne_true] at h
      obtain ⟨p, s, rfl⟩ := ih h
      exact ⟨p + 1, s, by rw [replicate_succ, cons_append, cons_append]⟩
    · simp only [count_cons_self] at h
      have hw0 : w.count true = 0 := by omega
      rw [count_eq_zero] at hw0
      have hw : w = List.replicate w.length false :=
        eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ by cases x; exacts [rfl, False.elim (hw0 hx)]⟩
      exact ⟨0, w.length, by simp only [replicate_zero, nil_append, singleton_append, ← hw]⟩

/-- Every binary word `w : List Bool` with `w.count true = 2` decomposes uniquely as
`twoOnesWord p k s = 0^p 1 0^k 1 0^s` with `p + k + s + 2 = w.length`. -/
theorem exists_eq_two_ones_decomp {w : List Bool} (h : w.count true = 2) :
    ∃ p k s : ℕ, w = twoOnesWord p k s ∧ p + k + s + 2 = w.length := by
  suffices ∃ p k s : ℕ, w = twoOnesWord p k s by
    obtain ⟨p, k, s, rfl⟩ := this
    exact ⟨p, k, s, rfl, (length_twoOnesWord p k s).symm⟩
  induction w with
  | nil => simp at h
  | cons b w ih =>
    cases b
    · simp only [count_cons_of_ne Bool.false_ne_true] at h
      obtain ⟨p, k, s, rfl⟩ := ih h
      refine ⟨p + 1, k, s, ?_⟩
      simp only [twoOnesWord, replicate_succ, cons_append]
    · simp only [count_cons_self] at h
      have hw1 : w.count true = 1 := by omega
      obtain ⟨k, s, rfl⟩ := exists_of_count_true_eq_one hw1
      exact ⟨0, k, s, by simp [twoOnesWord, append_assoc]⟩

private lemma prefix_cond_twoOnesWord_iff {p k s : ℕ} :
    (∃ m : ℕ, Even (m + 2) ∧ (List.replicate m false ++ [true, true]) <+: twoOnesWord p k s) ↔
      k = 0 ∧ Even p := by
  refine ⟨fun ⟨m, hm, t, ht⟩ ↦ ?_, fun ⟨hk, hp⟩ ↦ ?_⟩
  · simp only [twoOnesWord, append_assoc, cons_append, nil_append] at ht
    obtain ⟨rfl, ht'⟩ := replicate_false_append_true_inj ht.symm
    have ht'' : List.replicate 0 false ++ true :: t =
        List.replicate k false ++ true :: List.replicate s false := ht'.symm
    obtain ⟨hk, _⟩ := replicate_false_append_true_inj ht''
    obtain ⟨r, hr⟩ := hm
    exact ⟨hk.symm, ⟨r - 1, by omega⟩⟩
  · subst hk
    obtain ⟨r, rfl⟩ := hp
    refine ⟨r + r, ⟨r + 1, by omega⟩, List.replicate s false, ?_⟩
    simp [twoOnesWord, append_assoc]

private lemma infix_cond_twoOnesWord_iff {n p k s : ℕ} :
    (∃ m : ℕ, 3 ≤ m + 2 ∧ m + 2 ≤ n + 1 ∧
      ([true] ++ List.replicate m false ++ [true]) <:+: twoOnesWord p k s) ↔
      1 ≤ k ∧ k + 1 ≤ n := by
  refine ⟨fun ⟨m, hm₁, hm₂, u, v, huv⟩ ↦ ?_, fun ⟨hk₁, hk₂⟩ ↦ ?_⟩
  · have hc : (u ++ ([true] ++ List.replicate m false ++ [true]) ++ v).count true =
        (twoOnesWord p k s).count true := congrArg (List.count true) huv
    simp only [count_append, count_true_twoOnesWord, count_true_replicate_false,
      singleton_append, count_cons_self, count_nil] at hc
    have hu0 : u.count true = 0 := by omega
    rw [count_eq_zero] at hu0
    have hu : u = List.replicate u.length false :=
      eq_replicate_iff.mpr ⟨rfl, fun b hb ↦ by cases b; exacts [rfl, False.elim (hu0 hb)]⟩
    rw [hu] at huv
    simp only [twoOnesWord, append_assoc, cons_append, nil_append] at huv
    obtain ⟨_, huv'⟩ := replicate_false_append_true_inj huv
    obtain ⟨rfl, _⟩ := replicate_false_append_true_inj huv'
    omega
  · refine ⟨k, by omega, by omega, List.replicate p false, List.replicate s false, ?_⟩
    simp [twoOnesWord, append_assoc]

private lemma isShuffleOf_replicate {α : Type*} (a b : ℕ) (x : α) :
    IsShuffleOf (List.replicate a x) (List.replicate b x) (List.replicate (a + b) x) := by
  rw [replicate_add]; exact isShuffleOf_self_append _ _

private lemma isShuffleSquare_twoOnesWord_of_cond {n p k s : ℕ}
    (hlen : p + k + s + 2 = 2 * n)
    (hcond : (k = 0 ∧ Even p) ∨ (1 ≤ k ∧ k + 1 ≤ n)) :
    IsShuffleSquare (twoOnesWord p k s) := by
  rw [isShuffleSquare_iff]
  rcases hcond with ⟨rfl, ⟨p', hp'⟩⟩ | ⟨hk₁, hk₂⟩
  · have hs_even : ∃ s' : ℕ, s = s' + s' := ⟨s / 2, by omega⟩
    obtain ⟨s', hs'⟩ := hs_even
    subst hp' hs'
    refine ⟨List.replicate p' false ++ [true] ++ List.replicate s' false, ?_⟩
    have h1 := isShuffleOf_replicate p' p' false
    have h2 : IsShuffleOf [true] [] [true] := isShuffleOf_nil_right.mpr rfl
    have h3 : IsShuffleOf [] [true] [true] := isShuffleOf_nil_left.mpr rfl
    have h4 := isShuffleOf_replicate s' s' false
    simpa [twoOnesWord, append_assoc] using ((h1.append h2).append h3).append h4
  · let x₂ : ℕ := if (min k s) % 2 = s % 2 then min k s else k - 1
    let x₁ : ℕ := (p + k - x₂) / 2
    let x₃ : ℕ := (s - x₂) / 2
    have harith :
        x₁ + (p - x₁) = p ∧ x₂ + (k - x₂) = k ∧ x₃ + (s - x₃) = s ∧
          x₁ = (p - x₁) + (k - x₂) ∧ x₂ + x₃ = s - x₃ := by
      dsimp only [x₁, x₂, x₃]
      split_ifs with hmod <;> omega
    obtain ⟨hp, hk, hs, ha, hb⟩ := harith
    refine ⟨List.replicate x₁ false ++ [true] ++ List.replicate (x₂ + x₃) false, ?_⟩
    have b1 : IsShuffleOf (List.replicate x₁ false) (List.replicate (p - x₁) false)
        (List.replicate p false) := by simpa [hp] using isShuffleOf_replicate x₁ (p - x₁) false
    have b2 : IsShuffleOf [true] [] [true] := isShuffleOf_nil_right.mpr rfl
    have b3 : IsShuffleOf (List.replicate x₂ false) (List.replicate (k - x₂) false)
        (List.replicate k false) := by simpa [hk] using isShuffleOf_replicate x₂ (k - x₂) false
    have b4 : IsShuffleOf [] [true] [true] := isShuffleOf_nil_left.mpr rfl
    have b5 : IsShuffleOf (List.replicate x₃ false) (List.replicate (s - x₃) false)
        (List.replicate s false) := by simpa [hs] using isShuffleOf_replicate x₃ (s - x₃) false
    have hall := (((b1.append b2).append b3).append b4).append b5
    have hlhs : ((List.replicate x₁ false ++ [true]) ++ List.replicate x₂ false ++ []) ++
        List.replicate x₃ false =
        List.replicate x₁ false ++ [true] ++ List.replicate (x₂ + x₃) false := by
      simp [append_assoc]
    have hrhs : ((List.replicate (p - x₁) false ++ []) ++ List.replicate (k - x₂) false ++
        [true]) ++ List.replicate (s - x₃) false =
        List.replicate x₁ false ++ [true] ++ List.replicate (x₂ + x₃) false := by
      simp only [append_nil, replicate_append_replicate, ← ha, hb]
    rwa [hlhs, hrhs] at hall

private lemma min_le_of_isShuffleOf_true_head {p p₁ p₂ : ℕ} {u' v' rest : List Bool}
    (h : IsShuffleOf (List.replicate p₁ false ++ true :: u')
      (List.replicate p₂ false ++ true :: v') (List.replicate p false ++ true :: rest)) :
    min p₁ p₂ ≤ p := by
  induction p generalizing p₁ p₂ with
  | zero =>
    rcases p₁ with _ | p₁
    · simp
    · rcases p₂ with _ | p₂
      · simp
      · simp only [replicate_succ, cons_append, replicate_zero, nil_append] at h
        cases h
  | succ p ih =>
    simp only [replicate_succ, cons_append] at h
    generalize hu : List.replicate p₁ false ++ true :: u' = u at h
    generalize hv : List.replicate p₂ false ++ true :: v' = v at h
    cases h with
    | left h' =>
      rcases p₁ with _ | p₁
      · simp at hu
      · simp only [replicate_succ, cons_append, cons.injEq, true_and] at hu
        subst hu hv; have := ih h'; omega
    | right h' =>
      rcases p₂ with _ | p₂
      · simp at hv
      · simp only [replicate_succ, cons_append, cons.injEq, true_and] at hv
        subst hu hv; have := ih h'; omega

private lemma add_eq_of_isShuffleOf_double_true {p p₁ p₂ s₁ s₂ s : ℕ}
    (h : IsShuffleOf (List.replicate p₁ false ++ true :: List.replicate s₁ false)
      (List.replicate p₂ false ++ true :: List.replicate s₂ false)
      (List.replicate p false ++ true :: true :: List.replicate s false)) :
    p₁ + p₂ = p := by
  induction p generalizing p₁ p₂ with
  | zero =>
    have hnot_true : ∀ {m : ℕ} {v w : List Bool},
        ¬ IsShuffleOf (List.replicate m false) (false :: v) (true :: w) := by
      intro m v w hm
      rcases m with _ | m <;> simp only [replicate_zero, replicate_succ] at hm
      · rw [isShuffleOf_nil_left] at hm; simp at hm
      · cases hm
    rcases p₁ with _ | p₁
    · rcases p₂ with _ | p₂
      · rfl
      · simp only [replicate_zero, replicate_succ, nil_append, cons_append] at h
        cases h with
        | left h' => exact False.elim (hnot_true h')
    · rcases p₂ with _ | p₂
      · simp only [replicate_zero, replicate_succ, nil_append, cons_append] at h
        cases h with
        | right h' => exact False.elim (hnot_true h'.symm)
      · simp only [replicate_succ, replicate_zero, nil_append, cons_append] at h
        cases h
  | succ p ih =>
    simp only [replicate_succ, cons_append] at h
    generalize hu : List.replicate p₁ false ++ true :: List.replicate s₁ false = u at h
    generalize hv : List.replicate p₂ false ++ true :: List.replicate s₂ false = v at h
    cases h with
    | left h' =>
      rcases p₁ with _ | p₁
      · simp at hu
      · simp only [replicate_succ, cons_append, cons.injEq, true_and] at hu
        subst hu hv; have := ih h'; omega
    | right h' =>
      rcases p₂ with _ | p₂
      · simp at hv
      · simp only [replicate_succ, cons_append, cons.injEq, true_and] at hv
        subst hu hv; have := ih h'; omega

private lemma cond_of_isShuffleSquare_twoOnesWord {n p k s : ℕ}
    (hlen : p + k + s + 2 = 2 * n) (hshuf : IsShuffleSquare (twoOnesWord p k s)) :
    (k = 0 ∧ Even p) ∨ (1 ≤ k ∧ k + 1 ≤ n) := by
  obtain ⟨u, hu⟩ := isShuffleSquare_iff.mp hshuf
  have hu_len : u.length = n := by
    have := hu.length_eq; rw [length_twoOnesWord] at this; omega
  have hu_cnt : u.count true = 1 := by
    have := hu.count_eq true; rw [count_true_twoOnesWord] at this; omega
  obtain ⟨p', s', rfl⟩ := exists_of_count_true_eq_one hu_cnt
  simp only [length_append, length_replicate, length_singleton] at hu_len
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine Or.inl ⟨rfl, ?_⟩
    have hp_eq := add_eq_of_isShuffleOf_double_true
      (by simpa [twoOnesWord, append_assoc] using hu)
    exact ⟨p', hp_eq.symm⟩
  · refine Or.inr ⟨hk_pos, ?_⟩
    have hp_le : p' ≤ p := by
      have := min_le_of_isShuffleOf_true_head (by simpa [twoOnesWord, append_assoc] using hu)
      simpa using this
    have hs_le : s' ≤ s := by
      have hrev := hu.reverse
      simp only [twoOnesWord, reverse_append, reverse_cons, reverse_replicate, singleton_append,
        append_assoc] at hrev
      have := min_le_of_isShuffleOf_true_head hrev
      simpa using this
    omega

/-- Characterization of binary shuffle squares with two `1`'s: a binary word `w` of length `2 * n`
with `w.count true = 2` belongs to `binaryShuffleSquares n 1` if and only if either `w` begins with
an even-length prefix `0⋯011` or `w` contains a factor `10⋯01` of length `l` with
`3 ≤ l ≤ n + 1`. -/
theorem mem_binaryShuffleSquares_one_iff {n : ℕ} {w : List Bool}
    (hlen : w.length = 2 * n) (h1 : w.count true = 2) :
    w ∈ binaryShuffleSquares n 1 ↔
      (∃ m : ℕ, Even (m + 2) ∧ (List.replicate m false ++ [true, true]) <+: w) ∨
      (∃ m : ℕ, 3 ≤ m + 2 ∧ m + 2 ≤ n + 1 ∧
        ([true] ++ List.replicate m false ++ [true]) <:+: w) := by
  obtain ⟨p, k, s, rfl, hpks⟩ := exists_eq_two_ones_decomp h1
  have hlen' : p + k + s + 2 = 2 * n := hpks.trans hlen
  rw [mem_binaryShuffleSquares, prefix_cond_twoOnesWord_iff, infix_cond_twoOnesWord_iff]
  exact ⟨fun ⟨_, _, hshuf⟩ ↦ cond_of_isShuffleSquare_twoOnesWord hlen' hshuf,
    fun hcond ↦ ⟨hlen, h1, isShuffleSquare_twoOnesWord_of_cond hlen' hcond⟩⟩

/-- Positive $n = 3$ benchmark: `010010` has length $6$, two `1`'s, and factor `1001` of length
$4 \le 3 + 1$, so it lies in $\mathtt{B}(6, 2)$. -/
theorem mem_binaryShuffleSquares_three_one_witness :
    [false, true, false, false, true, false] ∈ binaryShuffleSquares 3 1 := by
  rw [mem_binaryShuffleSquares]; decide

/-- Negative $n = 3$ benchmark (odd-length `0⋯011` prefix): `011000` has length $6$ and two `1`'s
but starts with the odd-length prefix `011`, so it does not lie in $\mathtt{B}(6, 2)$. -/
theorem not_mem_binaryShuffleSquares_three_one_odd_prefix :
    [false, true, true, false, false, false] ∉ binaryShuffleSquares 3 1 := by
  rw [mem_binaryShuffleSquares]; decide

/-- Negative $n = 3$ benchmark (excessive gap between `1`'s): `100010` has length $6$ and two `1`'s
separated by $3 \ge n$ zeros (`10001` has length $5 > 3 + 1$), so it does not lie in
$\mathtt{B}(6, 2)$. -/
theorem not_mem_binaryShuffleSquares_three_one_wide_gap :
    [true, false, false, false, true, false] ∉ binaryShuffleSquares 3 1 := by
  rw [mem_binaryShuffleSquares]; decide

/-! ### 3. Centered triangular enumeration of $\mathtt{B}(2n, 2)$ -/

/-- For every `n : ℕ`, the product `3 * n * (n - 1)` is even (`2 ∣ 3 * n * (n - 1)`). -/
theorem even_three_mul_mul_sub_one (n : ℕ) : 2 ∣ 3 * n * (n - 1) := by
  rcases n.even_or_odd with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · cases m with
    | zero => simp
    | succ m =>
      have hsub : m + 1 + (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hsub]
      exact ⟨3 * (m + 1) * (2 * m + 1), by ring⟩
  · have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hsub]
    exact ⟨3 * (2 * m + 1) * m, by ring⟩

private lemma two_mul_sum_Ico_id (n : ℕ) : 2 * ∑ k ∈ Finset.Ico 1 n, k = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Finset.sum_Ico_succ_top hn, Nat.mul_add, ih]
      cases n with
      | zero => contradiction
      | succ m => simp; ring

private lemma two_mul_card_formula (n : ℕ) (hn : 1 ≤ n) :
    2 * (n + ∑ k ∈ Finset.Ico 1 n, (2 * n - k - 1)) = 3 * n * (n - 1) + 2 := by
  have hpair : (∑ k ∈ Finset.Ico 1 n, (2 * n - k - 1)) + ∑ k ∈ Finset.Ico 1 n, k =
      (n - 1) * (2 * n - 1) := by
    rw [← Finset.sum_add_distrib]
    have hcongr : ∑ k ∈ Finset.Ico 1 n, ((2 * n - k - 1) + k) =
        ∑ _ ∈ Finset.Ico 1 n, (2 * n - 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk; omega
    rw [hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have h2 := congrArg (2 * ·) hpair
  rw [Nat.mul_add, two_mul_sum_Ico_id] at h2
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hsub1 : m + 1 - 1 = m := rfl
  have hsub2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [hsub1] at h2 ⊢
  rw [hsub2] at h2
  have htarget :
      2 * ((m + 1) + ∑ k ∈ Finset.Ico 1 (m + 1), (2 * (m + 1) - k - 1)) + (m + 1) * m =
        (3 * (m + 1) * m + 2) + (m + 1) * m := by
    calc 2 * ((m + 1) + ∑ k ∈ Finset.Ico 1 (m + 1), (2 * (m + 1) - k - 1)) + (m + 1) * m
      _ = 2 * (m + 1) +
            (2 * ∑ k ∈ Finset.Ico 1 (m + 1), (2 * (m + 1) - k - 1) + (m + 1) * m) := by ring
      _ = 2 * (m + 1) + 2 * (m * (2 * m + 1)) := by rw [h2]
      _ = (3 * (m + 1) * m + 2) + (m + 1) * m := by ring
  exact Nat.add_right_cancel htarget

/-- Exact enumeration of binary shuffle squares of length `2 * n` with two `1`'s (`n ≥ 1`):
$|\mathtt{B}(2n, 2)| = \frac{3n(n - 1)}{2} + 1$ (centered triangular numbers, OEIS A005448). -/
theorem card_binaryShuffleSquares_one (n : ℕ) (hn : 1 ≤ n) :
    (binaryShuffleSquares n 1).card = 3 * n * (n - 1) / 2 + 1 := by
  let f₁ : ℕ → List Bool := fun r ↦ twoOnesWord (2 * r) 0 (2 * n - 2 * r - 2)
  let row (k : ℕ) : Finset (List Bool) :=
    (Finset.range (2 * n - k - 1)).image fun p ↦ twoOnesWord p k (2 * n - p - k - 2)
  let typeOne : Finset (List Bool) := (Finset.range n).image f₁
  let typeTwo : Finset (List Bool) := (Finset.Ico 1 n).biUnion row
  have hf₁_inj : Function.Injective f₁ := fun r₁ r₂ h ↦ by
    have := (twoOnesWord_eq_iff.mp h).1; omega
  have hrow_card : ∀ k : ℕ, (row k).card = 2 * n - k - 1 := fun k ↦ by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro p₁ p₂ h; exact (twoOnesWord_eq_iff.mp h).1
  have hrow_disj : Set.PairwiseDisjoint (Finset.Ico 1 n : Set ℕ) row := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    simp only [row, Finset.mem_image] at hw₁ hw₂
    obtain ⟨p₁, _, rfl⟩ := hw₁
    obtain ⟨p₂, _, heq⟩ := hw₂
    exact hne (twoOnesWord_eq_iff.mp heq).2.1.symm
  have hdisj : _root_.Disjoint typeOne typeTwo := by
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    simp only [typeOne, typeTwo, row, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_Ico] at hw₁ hw₂
    obtain ⟨r, _, rfl⟩ := hw₁
    obtain ⟨k, ⟨hk₁, _⟩, p, _, heq⟩ := hw₂
    have hk0 := (twoOnesWord_eq_iff.mp heq).2.1
    omega
  have hunion : binaryShuffleSquares n 1 = typeOne ∪ typeTwo := by
    ext w
    simp only [Finset.mem_union, typeOne, typeTwo, row, Finset.mem_image, Finset.mem_range,
      Finset.mem_biUnion, Finset.mem_Ico]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨hlen, hc, hshuf⟩ := mem_binaryShuffleSquares.mp hw
      obtain ⟨p, k, s, rfl, hpks⟩ := exists_eq_two_ones_decomp hc
      have hlen' : p + k + s + 2 = 2 * n := hpks.trans hlen
      rcases cond_of_isShuffleSquare_twoOnesWord hlen' hshuf with ⟨rfl, ⟨r, hr⟩⟩ | ⟨hk₁, hk₂⟩
      · refine Or.inl ⟨r, by omega, ?_⟩
        dsimp only [f₁]; rw [twoOnesWord_eq_iff]; omega
      · refine Or.inr ⟨k, ⟨hk₁, by omega⟩, p, by omega, ?_⟩
        rw [twoOnesWord_eq_iff]; omega
    · rcases hw with ⟨r, hr, rfl⟩ | ⟨k, ⟨hk₁, hk₂⟩, p, hp, rfl⟩
      · dsimp only [f₁]
        have hlen : 2 * r + 0 + (2 * n - 2 * r - 2) + 2 = 2 * n := by omega
        exact mem_binaryShuffleSquares.mpr ⟨by rw [length_twoOnesWord, hlen],
          count_true_twoOnesWord _ _ _,
          isShuffleSquare_twoOnesWord_of_cond hlen (Or.inl ⟨rfl, ⟨r, by omega⟩⟩)⟩
      · have hlen : p + k + (2 * n - p - k - 2) + 2 = 2 * n := by omega
        exact mem_binaryShuffleSquares.mpr ⟨by rw [length_twoOnesWord, hlen],
          count_true_twoOnesWord _ _ _,
          isShuffleSquare_twoOnesWord_of_cond hlen (Or.inr ⟨hk₁, by omega⟩)⟩
  have hcard : (binaryShuffleSquares n 1).card =
      n + ∑ k ∈ Finset.Ico 1 n, (2 * n - k - 1) := by
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hf₁_inj, Finset.card_range,
      Finset.card_biUnion hrow_disj]
    simp only [hrow_card]
  have h2 := two_mul_card_formula n hn
  rw [hcard]; omega

/-- Rational-cast form of `card_binaryShuffleSquares_one`: for every `n ≥ 1`,
$|\mathtt{B}(2n, 2)| = \frac{3n(n - 1)}{2} + 1$ in `ℚ`. -/
theorem card_binaryShuffleSquares_one_rat (n : ℕ) (hn : 1 ≤ n) :
    ((binaryShuffleSquares n 1).card : ℚ) = 3 * (n : ℚ) * ((n : ℚ) - 1) / 2 + 1 := by
  rw [card_binaryShuffleSquares_one n hn]
  obtain ⟨d, hd⟩ := even_three_mul_mul_sub_one n
  have hdiv : 3 * n * (n - 1) / 2 = d := by omega
  have hcast : ((3 * n * (n - 1) : ℕ) : ℚ) = 3 * (n : ℚ) * ((n : ℚ) - 1) := by
    push_cast [Nat.cast_sub hn]; ring
  have hd_q : ((3 * n * (n - 1) : ℕ) : ℚ) = 2 * (d : ℚ) := by exact_mod_cast hd
  rw [hdiv]
  push_cast
  linarith

/-- Initial centered triangular values $|\mathtt{B}(2n, 2)| = 1, 4, 10, 19, 31$ for
$n = 1, 2, 3, 4, 5$. -/
theorem card_binaryShuffleSquares_one_small :
    (binaryShuffleSquares 1 1).card = 1 ∧
      (binaryShuffleSquares 2 1).card = 4 ∧
      (binaryShuffleSquares 3 1).card = 10 ∧
      (binaryShuffleSquares 4 1).card = 19 ∧
      (binaryShuffleSquares 5 1).card = 31 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [card_binaryShuffleSquares_one _ (by omega)]

end Papers.arxiv_2308_13882
