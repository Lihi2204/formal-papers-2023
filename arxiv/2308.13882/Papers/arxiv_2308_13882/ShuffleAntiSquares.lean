module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jarosław Grytczuk, Bartłomiej Pawlik, and Mariusz Pleszczyński, "Variations on shuffle squares",
arXiv:2308.13882 (v2), https://arxiv.org/abs/2308.13882v2. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2308_13882.PermSquares

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Rotate

/-!
# Shuffle Anti-Squares, Cyclic Shift Counts, Table 1 Values, and Conjecture 1

This module formalizes the shuffle anti-square theory, concrete counterexamples, cyclic shift
statistics, Table 1 small values, and Conjecture 1 from Section 2.2 (lines 142–146, 173–199,
Table `\ref{T1}`) and Appendix `\ref{apA}` (lines 448–531) of Jarosław Grytczuk, Bartłomiej
Pawlik, and Mariusz Pleszczyński, *Variations on shuffle squares* (`arXiv:2308.13882v2`):

1. **Shuffle anti-squares (`IsShuffleAntiSquare`)**: even words none of whose cyclic rotations are
   shuffle squares, together with the concatenation-reversal characterization
   (`isShuffleAntiSquare_iff_append`), cyclic permutation-power characterization
   (`isShuffleAntiSquare_iff_forall_pow`), fast computable `Decidable` instance, and invariance
   under cyclic shifts, word reversal, and alphabet bijections.
2. **Concrete examples and Appendix A witnesses**: the non-shuffle square `10010110` whose
   2-shift `01011010` is a shuffle square, the smallest shuffle anti-square `antiSquare24` of
   length $24$, all $26$ length-$26$ shuffle anti-squares `antiSquare26List`, and the length-$28$
   witness `antiSquare28Sample`.
3. **Cyclic shift multiset $\overline{W}$, count $s(W)$, $T_{2n}$, $s_{2n}$, $\overline{S_{2n}}$,
   Table 1 values, and Conjecture 1**: the multiset `cyclicShifts` and count
   `cyclicShuffleSquareCount`, evaluations $s(0011) = 2$ and $s(0101) = 4$, saturation $s(W) = l$
   for square words, exact characterization of shuffle anti-squares by $s(W) = 0$ on nonempty even
   words, the set $T_{2n}$ (`evenBinaryWords`), minimum $s_{2n}$ (`minCyclicShuffleSquareCount`),
   minimizer set $\overline{S_{2n}}$ (`minCyclicShiftWords`) with rotation, reversal, and bitwise
   complement invariance, Table 1 values $s_2 = 2$, $s_4 = 2$, $s_6 = 3$, $s_8 = 3$,
   $s_{24} = s_{26} = s_{28} = 0$, and Conjecture 1 (`BinaryShuffleAntiSquareConjecture`) along with
   its equivalence to $s_{2n} = 0$ for all $n \ge 12$.

## Main declarations

- `IsShuffleAntiSquare`, `isShuffleAntiSquare_def`, `isShuffleAntiSquare_iff`,
  `isShuffleAntiSquare_iff_append`, `isShuffleAntiSquare_iff_forall_pow`,
  `instDecidableIsShuffleAntiSquare`, `isShuffleAntiSquare_rotate_iff`,
  `isShuffleAntiSquare_reverse_iff`, `isShuffleAntiSquare_map_equiv_iff`: shuffle anti-squares,
  characterizations, decidability, and symmetries.
- `not_isShuffleSquare_10010110`, `isShuffleSquare_rotate_two_10010110`, `antiSquare24`,
  `length_antiSquare24`, `isShuffleAntiSquare_antiSquare24`, `antiSquare26List`,
  `length_antiSquare26List`, `forall_antiSquare26List`, `antiSquare28Sample`,
  `length_antiSquare28Sample`, `isShuffleAntiSquare_antiSquare28Sample`: Section 2.2 examples and
  Appendix A witnesses.
- `cyclicShiftList`, `cyclicShifts`, `cyclicShuffleSquareCount`, `cyclicShuffleSquareCount_0011`,
  `cyclicShuffleSquareCount_0101`, `IsSquareWord.cyclicShuffleSquareCount`,
  `isShuffleAntiSquare_iff_cyclicShuffleSquareCount_eq_zero`: cyclic shift multiset $\overline{W}$
  and shuffle-square count $s(W)$.
- `evenBinaryWords`, `nonempty_evenBinaryWords`, `minCyclicShuffleSquareCount`,
  `minCyclicShiftWords`, `rotate_mem_minCyclicShiftWords_iff`,
  `reverse_mem_minCyclicShiftWords_iff`, `map_not_mem_minCyclicShiftWords_iff`: $T_{2n}$,
  $s_{2n}$, and $\overline{S_{2n}}$ with invariance properties.
- `minCyclicShuffleSquareCount_one`, `minCyclicShuffleSquareCount_two`,
  `minCyclicShuffleSquareCount_three`, `minCyclicShuffleSquareCount_four`,
  `minCyclicShuffleSquareCount_twelve`, `minCyclicShuffleSquareCount_thirteen`,
  `minCyclicShuffleSquareCount_fourteen`: Table 1 values of $s_{2n}$.
- `BinaryShuffleAntiSquareConjecture`, `binaryShuffleAntiSquareConjecture_iff_minCount_eq_zero`:
  Conjecture 1 and its $s_{2n} = 0$ equivalence.

## Source correspondence

- `Variations.tex`, Section 2.2 (lines 142–146, 173–199,
  Table `\ref{T1}`) and Appendix `\ref{apA}` (lines 448–531):
  - Example `10010110` and `000001001111000011101111` (lines 142–145):
    `not_isShuffleSquare_10010110`, `isShuffleSquare_rotate_two_10010110`, `antiSquare24`,
    `isShuffleAntiSquare_antiSquare24`, `IsShuffleAntiSquare`.
  - Cyclic shift multiset $\overline{W}$, count $s(W)$, $T_{2n}$, $s_{2n}$, $\overline{S_{2n}}$,
    and symmetry invariance (lines 173–183): `cyclicShifts`, `cyclicShuffleSquareCount`,
    `cyclicShuffleSquareCount_0011`, `cyclicShuffleSquareCount_0101`,
    `IsSquareWord.cyclicShuffleSquareCount`, `evenBinaryWords`, `minCyclicShuffleSquareCount`,
    `minCyclicShiftWords`, `rotate_mem_minCyclicShiftWords_iff`,
    `reverse_mem_minCyclicShiftWords_iff`, `map_not_mem_minCyclicShiftWords_iff`.
  - Table `\ref{T1}` (lines 185–193) and Conjecture `\ref{newGPP}` (lines 195–198):
    `minCyclicShuffleSquareCount_one`, `minCyclicShuffleSquareCount_two`,
    `minCyclicShuffleSquareCount_three`, `minCyclicShuffleSquareCount_four`,
    `minCyclicShuffleSquareCount_twelve`, `minCyclicShuffleSquareCount_thirteen`,
    `minCyclicShuffleSquareCount_fourteen`, `BinaryShuffleAntiSquareConjecture`,
    `binaryShuffleAntiSquareConjecture_iff_minCount_eq_zero`.
  - Appendix `\ref{apA}` (lines 448–531): `isShuffleAntiSquare_iff_append`, `antiSquare24`,
    `antiSquare26List`, `forall_antiSquare26List`, `antiSquare28Sample`,
    `isShuffleAntiSquare_antiSquare28Sample`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_13882

open List

/-! ### 1. Shuffle anti-squares, characterizations, decidability, and symmetries -/

section ShuffleAntiSquares

variable {α β : Type*}

/-- A finite word `w : List α` is a *shuffle anti-square* if every letter occurs an even number of
times in `w` and no cyclic rotation `w.rotate k` is a shuffle square. -/
def IsShuffleAntiSquare [DecidableEq α] (w : List α) : Prop :=
  (∀ a : α, Even (w.count a)) ∧ ∀ k : ℕ, ¬ IsShuffleSquare (w.rotate k)

lemma isShuffleAntiSquare_def [DecidableEq α] (w : List α) :
    IsShuffleAntiSquare w =
      ((∀ a : α, Even (w.count a)) ∧ ∀ k : ℕ, ¬ IsShuffleSquare (w.rotate k)) := rfl

@[grind =]
theorem isShuffleAntiSquare_iff [DecidableEq α] {w : List α} :
    IsShuffleAntiSquare w ↔
      (∀ a : α, Even (w.count a)) ∧ ∀ k : ℕ, ¬ IsShuffleSquare (w.rotate k) :=
  Iff.rfl

/-- Every letter occurs an even number of times in a shuffle anti-square. -/
theorem IsShuffleAntiSquare.even_count [DecidableEq α] {w : List α}
    (hw : IsShuffleAntiSquare w) (a : α) : Even (w.count a) :=
  hw.1 a

/-- No cyclic rotation of a shuffle anti-square is a shuffle square. -/
theorem IsShuffleAntiSquare.not_isShuffleSquare_rotate [DecidableEq α] {w : List α}
    (hw : IsShuffleAntiSquare w) (k : ℕ) : ¬ IsShuffleSquare (w.rotate k) :=
  hw.2 k

/-- A shuffle anti-square is not itself a shuffle square. -/
theorem IsShuffleAntiSquare.not_isShuffleSquare [DecidableEq α] {w : List α}
    (hw : IsShuffleAntiSquare w) : ¬ IsShuffleSquare w := by
  simpa using hw.2 0

/-- The empty word is not a shuffle anti-square because it is a shuffle square. -/
theorem not_isShuffleAntiSquare_nil [DecidableEq α] : ¬ IsShuffleAntiSquare ([] : List α) :=
  fun h ↦ h.not_isShuffleSquare isShuffleSquare_nil

/-- Every shuffle anti-square is nonempty. -/
theorem IsShuffleAntiSquare.ne_nil [DecidableEq α] {w : List α} (hw : IsShuffleAntiSquare w) :
    w ≠ [] := by
  rintro rfl
  exact not_isShuffleAntiSquare_nil hw

/-- Factorization characterization of shuffle anti-squares: `w` is a shuffle anti-square iff `w`
is even, `w` is not a shuffle square, and for every split `w = P ++ S`, `S ++ P` is not a shuffle
square. -/
theorem isShuffleAntiSquare_iff_append [DecidableEq α] {w : List α} :
    IsShuffleAntiSquare w ↔
      (∀ a : α, Even (w.count a)) ∧ ¬ IsShuffleSquare w ∧
        ∀ P S : List α, w = P ++ S → ¬ IsShuffleSquare (S ++ P) := by
  rw [isShuffleAntiSquare_iff]
  refine ⟨fun ⟨hev, hrot⟩ ↦ ⟨hev, by simpa using hrot 0, fun P S hPS ↦ ?_⟩,
    fun ⟨hev, _, hPS⟩ ↦ ⟨hev, fun k ↦ ?_⟩⟩
  · subst hPS
    rw [← rotate_append_length_eq P S]
    exact hrot P.length
  · rcases eq_or_ne w [] with rfl | hne
    · simpa using hPS [] [] rfl
    · have hm : k % w.length ≤ w.length := (Nat.mod_lt k (length_pos_of_ne_nil hne)).le
      have hrot : w.rotate k = w.drop (k % w.length) ++ w.take (k % w.length) := by
        rw [← rotate_mod w k, rotate_eq_drop_append_take hm]
      rw [hrot]
      exact hPS (w.take (k % w.length)) (w.drop (k % w.length)) (take_append_drop _ w).symm

/-- Permutation-power characterization of shuffle anti-squares via `finRotate w.length ^ k`. -/
theorem isShuffleAntiSquare_iff_forall_pow [DecidableEq α] {w : List α} :
    IsShuffleAntiSquare w ↔
      (∀ a : α, Even (w.count a)) ∧
        ∀ k : ℕ, ¬ IsShuffleSquare (permuteWord (finRotate w.length ^ k) w rfl) := by
  simp only [isShuffleAntiSquare_iff, permuteWord_finRotate_pow_eq_rotate]

/-- Fast computable `Decidable` instance for `IsShuffleAntiSquare` checking letter-count parity on
`w.dedup`, nonemptiness `w ≠ []`, and `¬ IsShuffleSquare (w.rotate k)` for all
`k ∈ List.range w.length`. -/
instance instDecidableIsShuffleAntiSquare [DecidableEq α] (w : List α) :
    Decidable (IsShuffleAntiSquare w) :=
  decidable_of_iff
    ((w.dedup.all (fun a ↦ w.count a % 2 == 0) && !w.isEmpty &&
      (List.range w.length).all (fun k ↦ !isShuffleSquareBool (w.rotate k))) = true)
    (by
      have hbool_false : ∀ u : List α, isShuffleSquareBool u = false ↔ ¬ IsShuffleSquare u :=
        fun u ↦ by rw [← Bool.not_eq_true, not_iff_not, isShuffleSquare_iff_isShuffleSquareBool]
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq,
        mem_dedup, mem_range, hbool_false, isShuffleAntiSquare_iff]
      have hne_iff : w.isEmpty = false ↔ w ≠ [] := by cases w <;> simp
      have hev_iff : (∀ a ∈ w, w.count a % 2 = 0) ↔ ∀ a : α, Even (w.count a) := by
        refine ⟨fun h a ↦ ?_, fun h a _ ↦ Nat.even_iff.mp (h a)⟩
        by_cases ha : a ∈ w
        · exact Nat.even_iff.mpr (h a ha)
        · rw [count_eq_zero.mpr ha]; exact ⟨0, rfl⟩
      rw [hne_iff, hev_iff]
      refine ⟨fun ⟨⟨hev, hne⟩, hrot⟩ ↦ ⟨hev, fun k ↦ ?_⟩,
        fun ⟨hev, hrot⟩ ↦ ⟨⟨hev, ?_⟩, fun k _ ↦ hrot k⟩⟩
      · rw [← rotate_mod w k]
        exact hrot (k % w.length) (Nat.mod_lt k (length_pos_of_ne_nil hne))
      · rintro rfl; exact hrot 0 isShuffleSquare_nil)

/-- Any cyclic rotation of a shuffle anti-square is a shuffle anti-square. -/
theorem IsShuffleAntiSquare.rotate [DecidableEq α] {w : List α}
    (hw : IsShuffleAntiSquare w) (k : ℕ) : IsShuffleAntiSquare (w.rotate k) := by
  refine ⟨fun a ↦ ?_, fun m ↦ ?_⟩
  · rw [(rotate_perm w k).count_eq]; exact hw.even_count a
  · rw [rotate_rotate]; exact hw.not_isShuffleSquare_rotate (k + m)

/-- Shuffle anti-squares are invariant under cyclic rotations `List.rotate k`. -/
theorem isShuffleAntiSquare_rotate_iff [DecidableEq α] {w : List α} {k : ℕ} :
    IsShuffleAntiSquare (w.rotate k) ↔ IsShuffleAntiSquare w := by
  refine ⟨fun hr ↦ ?_, fun hw ↦ hw.rotate k⟩
  rcases eq_or_ne w [] with rfl | hne
  · simpa using hr
  · have hle : k ≤ w.length * k := Nat.le_mul_of_pos_left k (length_pos_of_ne_nil hne)
    have hback : (w.rotate k).rotate (w.length * k - k) = w := by
      rw [rotate_rotate, Nat.add_sub_cancel' hle, rotate_length_mul]
    simpa [hback] using hr.rotate (w.length * k - k)

/-- Reversing a shuffle anti-square produces a shuffle anti-square. -/
theorem IsShuffleAntiSquare.reverse [DecidableEq α] {w : List α}
    (hw : IsShuffleAntiSquare w) : IsShuffleAntiSquare w.reverse := by
  refine ⟨fun a ↦ ?_, fun k ↦ ?_⟩
  · rw [count_reverse]; exact hw.even_count a
  · rw [← isShuffleSquare_reverse_iff, reverse_rotate, reverse_reverse]
    exact hw.not_isShuffleSquare_rotate _

/-- Shuffle anti-squares are invariant under word reversal `List.reverse`. -/
@[simp]
theorem isShuffleAntiSquare_reverse_iff [DecidableEq α] {w : List α} :
    IsShuffleAntiSquare w.reverse ↔ IsShuffleAntiSquare w :=
  ⟨fun hr ↦ by simpa using hr.reverse, IsShuffleAntiSquare.reverse⟩

private lemma isShuffleSquare_map_equiv_iff (e : α ≃ β) {u : List α} :
    IsShuffleSquare (u.map e) ↔ IsShuffleSquare u :=
  ⟨fun h ↦ by simpa [map_map] using h.map e.symm, IsShuffleSquare.map e⟩

private lemma count_map_equiv [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (w : List α) (b : β) : (w.map e).count b = w.count (e.symm b) := by
  induction w with
  | nil => simp
  | cons c w ih =>
    by_cases hcb : c = e.symm b
    · subst hcb
      rw [map_cons, e.apply_symm_apply, count_cons_self, count_cons_self, ih]
    · have hne : b ≠ e c := fun h ↦ hcb (e.eq_symm_apply.mpr h.symm)
      rw [map_cons, count_cons_of_ne hne.symm, count_cons_of_ne hcb, ih]

/-- Shuffle anti-squares are invariant under alphabet bijections `e : α ≃ β`. -/
theorem isShuffleAntiSquare_map_equiv_iff [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    {w : List α} : IsShuffleAntiSquare (w.map e) ↔ IsShuffleAntiSquare w := by
  simp only [isShuffleAntiSquare_iff, ← map_rotate, isShuffleSquare_map_equiv_iff e]
  refine and_congr ⟨fun h a ↦ ?_, fun h b ↦ ?_⟩ Iff.rfl
  · simpa [count_map_equiv] using h (e a)
  · rw [count_map_equiv]; exact h (e.symm b)

private def boolNotEquiv : Bool ≃ Bool :=
  ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

/-- Shuffle anti-squares over `Bool` are invariant under bitwise complementation. -/
theorem isShuffleAntiSquare_map_not_iff {w : List Bool} :
    IsShuffleAntiSquare (w.map Bool.not) ↔ IsShuffleAntiSquare w :=
  isShuffleAntiSquare_map_equiv_iff boolNotEquiv

end ShuffleAntiSquares

/-! ### 2. Concrete Section 2.2 examples and Appendix A witnesses -/

section ConcreteWitnesses

private inductive BoolTrie : Type
  | leaf : BoolTrie
  | node : Bool → BoolTrie → BoolTrie → BoolTrie

private def memTrie : List Bool → BoolTrie → Bool
  | _, .leaf => false
  | [], .node acc _ _ => acc
  | false :: q, .node _ l _ => memTrie q l
  | true :: q, .node _ _ r => memTrie q r

private def unionTrie : BoolTrie → BoolTrie → BoolTrie
  | .leaf, t => t
  | t, .leaf => t
  | .node a₁ l₁ r₁, .node a₂ l₂ r₂ =>
      .node (a₁ || a₂) (unionTrie l₁ l₂) (unionTrie r₁ r₂)

private def dequeueTrie (c : Bool) : BoolTrie → BoolTrie
  | .leaf => .leaf
  | .node _ l r => if c then r else l

private def addNilTrie : Bool → BoolTrie → BoolTrie
  | false, t => t
  | true, .leaf => .node true .leaf .leaf
  | true, .node _ l r => .node true l r

private def enqueueTrie (c : Bool) : BoolTrie → BoolTrie
  | .leaf => .leaf
  | .node acc l r =>
      let l' := enqueueTrie c l
      let r' := enqueueTrie c r
      if c then .node false l' (addNilTrie acc r')
      else .node false (addNilTrie acc l') r'

private def stepTrie (c : Bool) (t : BoolTrie) : BoolTrie :=
  unionTrie (dequeueTrie c t) (enqueueTrie c t)

private def runTrie (t : BoolTrie) : List Bool → BoolTrie
  | [] => t
  | c :: w => runTrie (stepTrie c t) w

private def anyMatchAux (t₂ : BoolTrie) (pref : List Bool) : BoolTrie → Bool
  | .leaf => false
  | .node acc l r =>
      (acc && memTrie pref t₂) ||
      anyMatchAux t₂ (false :: pref) l ||
      anyMatchAux t₂ (true :: pref) r

private def isSSMid (w : List Bool) : Bool :=
  (w.length % 2 == 0) &&
    let m := w.length / 2
    anyMatchAux (runTrie (.node true .leaf .leaf) (w.drop m).reverse) []
      (runTrie (.node true .leaf .leaf) (w.take m))

private def isASMid (w : List Bool) : Bool :=
  (w.count true % 2 == 0) && (w.count false % 2 == 0) && !w.isEmpty &&
    (List.range w.length).all (fun k ↦ !isSSMid (w.rotate k))

private lemma memTrie_unionTrie (q : List Bool) (t₁ t₂ : BoolTrie) :
    memTrie q (unionTrie t₁ t₂) = (memTrie q t₁ || memTrie q t₂) := by
  induction q generalizing t₁ t₂ with
  | nil => cases t₁ <;> cases t₂ <;> simp [unionTrie, memTrie]
  | cons b q ih => cases b <;> cases t₁ <;> cases t₂ <;> simp [unionTrie, memTrie, ih]

private lemma memTrie_dequeueTrie (c : Bool) (q : List Bool) (t : BoolTrie) :
    memTrie q (dequeueTrie c t) = memTrie (c :: q) t := by
  cases c <;> cases t <;> simp [dequeueTrie, memTrie]

private lemma memTrie_addNilTrie (acc : Bool) (q : List Bool) (t : BoolTrie) :
    memTrie q (addNilTrie acc t) = ((q == [] && acc) || memTrie q t) := by
  cases acc <;> cases t <;> cases q with
  | nil => simp [addNilTrie, memTrie]
  | cons b q' => cases b <;> simp [addNilTrie, memTrie]

private lemma memTrie_enqueueTrie (c : Bool) (t : BoolTrie) (q : List Bool) :
    memTrie q (enqueueTrie c t) = true ↔
      ∃ q₀ : List Bool, memTrie q₀ t = true ∧ q = q₀ ++ [c] := by
  induction t generalizing q with
  | leaf => simp [enqueueTrie, memTrie]
  | node acc l r ihl ihr =>
    cases q with
    | nil => cases c <;> simp [enqueueTrie, memTrie]
    | cons b q' =>
      cases b <;> cases c
      · simp only [enqueueTrie, Bool.false_eq_true, ↓reduceIte, memTrie, memTrie_addNilTrie,
          Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, ihl]
        refine ⟨?_, ?_⟩
        · rintro (⟨rfl, hacc⟩ | ⟨q₀', hq₀', rfl⟩)
          · exact ⟨[], hacc, rfl⟩
          · exact ⟨false :: q₀', hq₀', rfl⟩
        · rintro ⟨q₀, hq₀, heq⟩
          rcases q₀ with _ | ⟨b₀, q₀'⟩
          · simp only [nil_append, cons.injEq] at heq
            obtain ⟨_, rfl⟩ := heq; exact Or.inl ⟨rfl, hq₀⟩
          · cases b₀
            · simp only [cons_append, cons.injEq, true_and] at heq; exact Or.inr ⟨q₀', hq₀, heq⟩
            · simp at heq
      · simp only [enqueueTrie, ↓reduceIte, memTrie, ihl]
        refine ⟨fun ⟨q₀', hq₀', heq⟩ ↦ ⟨false :: q₀', hq₀', by simp [heq]⟩,
          fun ⟨q₀, hq₀, heq⟩ ↦ ?_⟩
        rcases q₀ with _ | ⟨b₀, q₀'⟩
        · simp at heq
        · cases b₀
          · simp only [cons_append, cons.injEq, true_and] at heq; exact ⟨q₀', hq₀, heq⟩
          · simp at heq
      · simp only [enqueueTrie, Bool.false_eq_true, ↓reduceIte, memTrie, ihr]
        refine ⟨fun ⟨q₀', hq₀', heq⟩ ↦ ⟨true :: q₀', hq₀', by simp [heq]⟩,
          fun ⟨q₀, hq₀, heq⟩ ↦ ?_⟩
        rcases q₀ with _ | ⟨b₀, q₀'⟩
        · simp at heq
        · cases b₀
          · simp at heq
          · simp only [cons_append, cons.injEq, true_and] at heq; exact ⟨q₀', hq₀, heq⟩
      · simp only [enqueueTrie, ↓reduceIte, memTrie, memTrie_addNilTrie, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq, ihr]
        refine ⟨?_, ?_⟩
        · rintro (⟨rfl, hacc⟩ | ⟨q₀', hq₀', rfl⟩)
          · exact ⟨[], hacc, rfl⟩
          · exact ⟨true :: q₀', hq₀', rfl⟩
        · rintro ⟨q₀, hq₀, heq⟩
          rcases q₀ with _ | ⟨b₀, q₀'⟩
          · simp only [nil_append, cons.injEq] at heq
            obtain ⟨_, rfl⟩ := heq; exact Or.inl ⟨rfl, hq₀⟩
          · cases b₀
            · simp at heq
            · simp only [cons_append, cons.injEq, true_and] at heq; exact Or.inr ⟨q₀', hq₀, heq⟩

private lemma memTrie_stepTrie (c : Bool) (t : BoolTrie) (q : List Bool) :
    memTrie q (stepTrie c t) = true ↔
      memTrie (c :: q) t = true ∨ ∃ q₀ : List Bool, memTrie q₀ t = true ∧ q = q₀ ++ [c] := by
  simp only [stepTrie, memTrie_unionTrie, Bool.or_eq_true, memTrie_dequeueTrie,
    memTrie_enqueueTrie]

private def QueueReachable (w q : List Bool) : Prop :=
  ∃ v : List Bool, IsShuffleOf v (v ++ q) w

private lemma queueReachable_nil (q : List Bool) : QueueReachable [] q ↔ q = [] := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun h ↦ ⟨[], by subst h; exact .nil⟩⟩
  obtain ⟨rfl, hq⟩ := isShuffleOf_nil_iff.mp hv
  simpa using hq

private lemma queueReachable_append_singleton (w : List Bool) (c : Bool) (q' : List Bool) :
    QueueReachable (w ++ [c]) q' ↔
      QueueReachable w (c :: q') ∨ ∃ q₀ : List Bool, QueueReachable w q₀ ∧ q' = q₀ ++ [c] := by
  refine ⟨fun ⟨v', hv'⟩ ↦ ?_, ?_⟩
  · have hrev := hv'.reverse
    simp only [reverse_append, reverse_singleton, singleton_append] at hrev
    generalize hvr : v'.reverse = vr at hrev
    generalize hur : q'.reverse ++ vr = ur at hrev
    generalize hwr : c :: w.reverse = wr at hrev
    cases hrev with
    | nil => cases hwr
    | left h1 =>
      rename_i a v_rev _
      obtain ⟨rfl, hwr'⟩ := List.cons.inj hwr
      have hback := h1.reverse
      rw [← hwr', reverse_reverse] at hback
      have hsub1 : v' = v_rev.reverse ++ [c] := by
        have := congrArg List.reverse hvr; simpa using this
      have hsub2 : v' ++ q' = ur.reverse := by
        have := congrArg List.reverse hur
        simpa [reverse_append, ← hvr] using this
      rw [← hsub2, hsub1, append_assoc, singleton_append] at hback
      exact Or.inl ⟨v_rev.reverse, hback⟩
    | right h2 =>
      rename_i b u_rev _
      obtain ⟨rfl, hwr'⟩ := List.cons.inj hwr
      have hback := h2.reverse
      rw [← hwr', reverse_reverse] at hback
      have hsub1 : v' = vr.reverse := by
        have := congrArg List.reverse hvr; simpa using this
      have hsum_eq : v' ++ q' = u_rev.reverse ++ [c] := by
        have := congrArg List.reverse hur
        simpa [reverse_append, ← hvr] using this
      rw [← hsub1] at hback
      induction q' using List.reverseRecOn with
      | nil =>
        rw [append_nil] at hsum_eq
        rw [hsum_eq] at hback
        exact Or.inl ⟨u_rev.reverse, hback.symm⟩
      | append_singleton q₀ d =>
        rw [← append_assoc] at hsum_eq
        have hrev_eq := congrArg List.reverse hsum_eq
        simp only [reverse_append, reverse_singleton, singleton_append, cons.injEq] at hrev_eq
        obtain ⟨rfl, hsub⟩ := hrev_eq
        have hsub' : v' ++ q₀ = u_rev.reverse := by
          have := congrArg List.reverse hsub; simpa using this
        rw [← hsub'] at hback
        exact Or.inr ⟨q₀, ⟨v', hback⟩, rfl⟩
  · rintro (⟨v, hv⟩ | ⟨q₀, ⟨v, hv⟩, rfl⟩)
    · refine ⟨v ++ [c], ?_⟩
      simpa only [append_assoc, singleton_append, append_nil] using
        hv.append (IsShuffleOf.left (x := c) .nil)
    · refine ⟨v, ?_⟩
      simpa only [append_assoc, append_nil] using hv.append (IsShuffleOf.right (y := c) .nil)

private lemma runTrie_append (t : BoolTrie) (u v : List Bool) :
    runTrie t (u ++ v) = runTrie (runTrie t u) v := by
  induction u generalizing t with
  | nil => rfl
  | cons c u ih => simp [runTrie, ih]

private lemma memTrie_runTrie (w q : List Bool) :
    memTrie q (runTrie (.node true .leaf .leaf) w) = true ↔ QueueReachable w q := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    rw [queueReachable_nil]
    cases q with
    | nil => simp [runTrie, memTrie]
    | cons b q' => cases b <;> simp [runTrie, memTrie]
  | append_singleton w c ih =>
    rw [runTrie_append, runTrie, runTrie, memTrie_stepTrie, queueReachable_append_singleton]
    simp only [ih]

private lemma isShuffleOf_append_iff {u v w₁ w₂ : List Bool} :
    IsShuffleOf u v (w₁ ++ w₂) ↔
      ∃ u₁ u₂ v₁ v₂ : List Bool,
        u = u₁ ++ u₂ ∧ v = v₁ ++ v₂ ∧ IsShuffleOf u₁ v₁ w₁ ∧ IsShuffleOf u₂ v₂ w₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction w₁ generalizing u v with
    | nil => exact ⟨[], u, [], v, rfl, rfl, .nil, h⟩
    | cons c w₁' ih =>
      rw [cons_append] at h
      generalize hcw : c :: (w₁' ++ w₂) = cw at h
      cases h with
      | nil => cases hcw
      | left h' =>
        obtain ⟨rfl, hcw'⟩ := List.cons.inj hcw
        rw [← hcw'] at h'
        obtain ⟨u₁, u₂, v₁, v₂, rfl, rfl, hs₁, hs₂⟩ := ih h'
        exact ⟨c :: u₁, u₂, v₁, v₂, rfl, rfl, .left hs₁, hs₂⟩
      | right h' =>
        obtain ⟨rfl, hcw'⟩ := List.cons.inj hcw
        rw [← hcw'] at h'
        obtain ⟨u₁, u₂, v₁, v₂, rfl, rfl, hs₁, hs₂⟩ := ih h'
        exact ⟨u₁, u₂, c :: v₁, v₂, rfl, rfl, .right hs₁, hs₂⟩
  · rintro ⟨u₁, u₂, v₁, v₂, rfl, rfl, hs₁, hs₂⟩
    exact hs₁.append hs₂

private lemma memTrie_anyMatchAux (t₁ t₂ : BoolTrie) (pref : List Bool) :
    anyMatchAux t₂ pref t₁ = true ↔
      ∃ q : List Bool, memTrie q t₁ = true ∧ memTrie (q.reverse ++ pref) t₂ = true := by
  induction t₁ generalizing pref with
  | leaf => simp [anyMatchAux, memTrie]
  | node acc l r ihl ihr =>
    simp only [anyMatchAux, Bool.or_eq_true, Bool.and_eq_true, ihl, ihr]
    refine ⟨?_, ?_⟩
    · rintro ((⟨hacc, hmem⟩ | ⟨q, hq, hm⟩) | ⟨q, hq, hm⟩)
      · exact ⟨[], by simpa [memTrie] using hacc, by simpa using hmem⟩
      · exact ⟨false :: q, hq, by simpa [append_assoc] using hm⟩
      · exact ⟨true :: q, hq, by simpa [append_assoc] using hm⟩
    · rintro ⟨q, hq, hm⟩
      cases q with
      | nil => exact Or.inl (Or.inl ⟨hq, by simpa using hm⟩)
      | cons b q' =>
        cases b
        · exact Or.inl (Or.inr ⟨q', hq, by simpa [append_assoc] using hm⟩)
        · exact Or.inr ⟨q', hq, by simpa [append_assoc] using hm⟩

private lemma isShuffleSquare_iff_isSSMid (w : List Bool) :
    IsShuffleSquare w ↔ isSSMid w = true := by
  rw [isSSMid, Bool.and_eq_true, beq_iff_eq, memTrie_anyMatchAux]
  simp only [append_nil, memTrie_runTrie]
  refine ⟨fun hw ↦ ?_, fun ⟨heven, q, ⟨v₁, hv₁⟩, ⟨u₂, hu₂⟩⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hw.even_length
    have hmod : w.length % 2 = 0 := by omega
    refine ⟨hmod, ?_⟩
    obtain ⟨u, hu⟩ := hw
    rw [← take_append_drop (w.length / 2) w] at hu
    obtain ⟨u₁, u₂, v₁, v₂, hu_eq₁, hu_eq₂, hs₁, hs₂⟩ := isShuffleOf_append_iff.mp hu
    have huv : u₁ ++ u₂ = v₁ ++ v₂ := hu_eq₁.symm.trans hu_eq₂
    rcases le_total u₁.length v₁.length with hle | hle
    · have htake : u₁ = v₁.take u₁.length := by
        have := congrArg (List.take u₁.length) huv
        simpa [take_left, take_append_of_le_length hle] using this
      have hdrop : u₂ = v₁.drop u₁.length ++ v₂ := by
        have := congrArg (List.drop u₁.length) huv
        simpa [drop_left, drop_append_of_le_length hle] using this
      let q := v₁.drop u₁.length
      have hv₁_eq : v₁ = u₁ ++ q := by conv_lhs => rw [← take_append_drop u₁.length v₁, ← htake]
      refine ⟨q, ⟨u₁, by rwa [← hv₁_eq]⟩, ⟨v₂.reverse, ?_⟩⟩
      rw [hdrop] at hs₂
      simpa [q] using hs₂.symm.reverse
    · have htake : v₁ = u₁.take v₁.length := by
        have := congrArg (List.take v₁.length) huv.symm
        simpa [take_left, take_append_of_le_length hle] using this
      have hdrop : v₂ = u₁.drop v₁.length ++ u₂ := by
        have := congrArg (List.drop v₁.length) huv.symm
        simpa [drop_left, drop_append_of_le_length hle] using this
      let q := u₁.drop v₁.length
      have hu₁_eq : u₁ = v₁ ++ q := by conv_lhs => rw [← take_append_drop v₁.length u₁, ← htake]
      refine ⟨q, ⟨v₁, by rw [← hu₁_eq]; exact hs₁.symm⟩, ⟨u₂.reverse, ?_⟩⟩
      rw [hdrop] at hs₂
      simpa [q] using hs₂.reverse
  · have hu₂' := hu₂.reverse
    rw [reverse_reverse, reverse_append, reverse_reverse] at hu₂'
    have hcomb := hv₁.append hu₂'.symm
    rw [← append_assoc] at hcomb
    rw [take_append_drop] at hcomb
    exact ⟨(v₁ ++ q) ++ u₂.reverse, hcomb⟩

private lemma isShuffleAntiSquare_iff_isASMid (w : List Bool) :
    IsShuffleAntiSquare w ↔ isASMid w = true := by
  have hfalse : ∀ u : List Bool, isSSMid u = false ↔ ¬ IsShuffleSquare u :=
    fun u ↦ by rw [← Bool.not_eq_true, not_iff_not, isShuffleSquare_iff_isSSMid]
  have has : isASMid w = true ↔
      ((w.count true % 2 = 0 ∧ w.count false % 2 = 0) ∧ w.isEmpty = false) ∧
        ∀ k < w.length, ¬ IsShuffleSquare (w.rotate k) := by
    simp only [isASMid, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq,
      mem_range, hfalse, and_assoc]
  have hne_iff : w.isEmpty = false ↔ w ≠ [] := by cases w <;> simp
  have hev_iff : (w.count true % 2 = 0 ∧ w.count false % 2 = 0) ↔
      ∀ b : Bool, Even (w.count b) := by
    refine ⟨fun ⟨ht, hf⟩ b ↦ by cases b <;> exact Nat.even_iff.mpr (by assumption),
      fun h ↦ ⟨Nat.even_iff.mp (h true), Nat.even_iff.mp (h false)⟩⟩
  rw [has, hne_iff, hev_iff, isShuffleAntiSquare_iff]
  refine ⟨fun ⟨hev, hrot⟩ ↦ ⟨⟨hev, ?_⟩, fun k _ ↦ hrot k⟩,
    fun ⟨⟨hev, hne⟩, hrot⟩ ↦ ⟨hev, fun k ↦ ?_⟩⟩
  · rintro rfl; exact hrot 0 isShuffleSquare_nil
  · rw [← rotate_mod w k]
    exact hrot (k % w.length) (Nat.mod_lt k (length_pos_of_ne_nil hne))

/-- The smallest binary shuffle anti-square `000001001111000011101111` of length `24`. -/
def antiSquare24 : List Bool :=
  [false, false, false, false, false, true, false, false, true, true, true, true,
   false, false, false, false, true, true, true, false, true, true, true, true]

/-- `antiSquare24` has length `24`. -/
theorem length_antiSquare24 : antiSquare24.length = 24 := rfl

/-- `antiSquare24` is a shuffle anti-square. -/
theorem isShuffleAntiSquare_antiSquare24 : IsShuffleAntiSquare antiSquare24 :=
  (isShuffleAntiSquare_iff_isASMid antiSquare24).mpr (by decide)

/-- The $26$ canonical binary shuffle anti-squares of length $26$ up to cyclic shifts, reversal,
and alphabet complementation. -/
def antiSquare26List : List (List Bool) :=
  [ [false, false, false, false, false, false, false, true, false, false, true, true, true,
     false, false, true, false, false, false, false, true, true, false, true, true, true],
    [false, false, false, false, false, false, false, true, false, false, true, true, true,
     false, false, true, false, false, false, true, true, false, false, true, true, true],
    [false, false, false, false, false, false, false, true, true, true, false, true, false,
     false, true, false, false, false, true, false, false, true, false, true, true, true],
    [false, false, false, false, false, false, true, true, false, true, false, false, true,
     true, false, true, true, false, false, false, false, true, true, true, true, true],
    [false, false, false, false, false, false, true, true, false, true, false, true, true,
     false, false, true, true, false, false, false, false, true, true, true, true, true],
    [false, false, false, false, false, false, true, true, false, true, false, true, true,
     false, true, false, true, false, false, false, false, true, true, true, true, true],
    [false, false, false, false, false, false, true, true, false, true, true, false, true,
     false, true, false, true, false, false, false, false, true, true, true, true, true],
    [false, false, false, false, false, true, false, false, false, true, true, true, false,
     true, false, false, false, false, true, true, false, true, true, true, true, true],
    [false, false, false, false, false, true, false, false, false, true, true, true, true,
     false, false, false, false, false, true, true, false, true, true, true, true, true],
    [false, false, false, false, false, true, false, false, false, true, true, true, true,
     false, false, false, false, true, true, false, true, false, true, true, true, true],
    [false, false, false, false, false, true, false, false, true, true, true, true, false,
     false, false, false, true, true, false, true, false, true, true, false, true, true],
    [false, false, false, false, false, true, false, false, true, true, true, true, true,
     false, false, false, true, true, true, false, false, true, true, true, true, true],
    [false, false, false, false, false, true, false, true, false, true, true, false, true,
     false, true, false, true, false, false, false, false, true, true, true, true, true],
    [false, false, false, false, false, true, false, true, false, true, true, true, true,
     false, true, false, false, false, true, true, true, false, true, true, true, true],
    [false, false, false, false, false, true, false, true, false, true, true, true, true,
     false, true, false, false, false, true, true, true, true, false, true, true, true],
    [false, false, false, false, false, true, true, true, true, false, false, true, true,
     false, false, true, false, true, true, false, false, true, true, true, true, true],
    [false, false, false, false, true, true, true, true, false, true, false, false, true,
     false, false, false, false, true, true, true, true, true, false, true, true, true],
    [false, false, false, false, true, true, true, true, true, false, false, false, true,
     false, false, false, false, true, true, true, true, true, false, true, true, true],
    [false, false, false, false, true, true, true, true, true, false, false, false, true,
     false, false, false, false, true, true, true, true, true, true, false, true, true],
    [false, false, false, false, true, true, true, true, true, false, true, false, true,
     false, false, false, true, false, false, true, true, true, false, false, false, true],
    [false, false, false, false, true, true, true, true, true, false, true, true, false,
     false, true, false, false, true, true, true, true, false, false, true, false, true],
    [false, false, false, false, true, true, true, true, true, false, true, true, false,
     true, false, false, false, true, true, true, true, true, false, false, false, true],
    [false, false, false, false, true, true, true, true, true, false, true, true, true,
     true, false, false, false, true, true, true, true, true, false, true, false, true],
    [false, false, false, false, true, true, true, true, true, false, true, true, true,
     true, false, false, false, true, true, true, true, true, true, false, false, true],
    [false, false, false, false, true, true, true, true, true, true, false, true, true,
     true, false, false, false, true, true, true, true, true, true, false, false, true],
    [false, false, false, false, true, true, true, true, true, true, true, false, false,
     false, true, true, false, true, true, false, true, true, true, false, true, true]]

/-- `antiSquare26List` contains $26$ words. -/
theorem length_antiSquare26List : antiSquare26List.length = 26 := rfl

private lemma check_antiSquare26_slice (k m : ℕ)
    (h : ((antiSquare26List.drop k).take m).all
      (fun w ↦ (w.length == 26) && isASMid w) = true) :
    ∀ w ∈ (antiSquare26List.drop k).take m, w.length = 26 ∧ IsShuffleAntiSquare w := by
  intro w hw
  have h1 := List.all_eq_true.mp h w hw
  simp only [Bool.and_eq_true, beq_iff_eq, ← isShuffleAntiSquare_iff_isASMid] at h1
  exact h1

private lemma antiSquare26_slice0 :
    ∀ w ∈ (antiSquare26List.drop 0).take 5, w.length = 26 ∧ IsShuffleAntiSquare w :=
  check_antiSquare26_slice 0 5 (by decide)

private lemma antiSquare26_slice1 :
    ∀ w ∈ (antiSquare26List.drop 5).take 5, w.length = 26 ∧ IsShuffleAntiSquare w :=
  check_antiSquare26_slice 5 5 (by decide)

private lemma antiSquare26_slice2 :
    ∀ w ∈ (antiSquare26List.drop 10).take 5, w.length = 26 ∧ IsShuffleAntiSquare w :=
  check_antiSquare26_slice 10 5 (by decide)

private lemma antiSquare26_slice3 :
    ∀ w ∈ (antiSquare26List.drop 15).take 5, w.length = 26 ∧ IsShuffleAntiSquare w :=
  check_antiSquare26_slice 15 5 (by decide)

private lemma antiSquare26_slice4 :
    ∀ w ∈ (antiSquare26List.drop 20).take 5, w.length = 26 ∧ IsShuffleAntiSquare w :=
  check_antiSquare26_slice 20 5 (by decide)

private lemma antiSquare26_slice5 :
    ∀ w ∈ (antiSquare26List.drop 25).take 1, w.length = 26 ∧ IsShuffleAntiSquare w :=
  check_antiSquare26_slice 25 1 (by decide)

/-- Every word in `antiSquare26List` has length `26` and is a shuffle anti-square. -/
theorem forall_antiSquare26List :
    ∀ w ∈ antiSquare26List, w.length = 26 ∧ IsShuffleAntiSquare w := by
  have hsplit : antiSquare26List =
      (antiSquare26List.drop 0).take 5 ++ (antiSquare26List.drop 5).take 5 ++
        (antiSquare26List.drop 10).take 5 ++ (antiSquare26List.drop 15).take 5 ++
        (antiSquare26List.drop 20).take 5 ++ (antiSquare26List.drop 25).take 1 := rfl
  intro w hw
  rw [hsplit] at hw
  simp only [mem_append, or_assoc] at hw
  rcases hw with h | h | h | h | h | h
  · exact antiSquare26_slice0 w h
  · exact antiSquare26_slice1 w h
  · exact antiSquare26_slice2 w h
  · exact antiSquare26_slice3 w h
  · exact antiSquare26_slice4 w h
  · exact antiSquare26_slice5 w h

/-- The first binary shuffle anti-square `0000000010001110010000110111` of length `28`. -/
def antiSquare28Sample : List Bool :=
  [false, false, false, false, false, false, false, false, true, false, false, false,
   true, true, true, false, false, true, false, false, false, false, true, true,
   false, true, true, true]

/-- `antiSquare28Sample` has length `28`. -/
theorem length_antiSquare28Sample : antiSquare28Sample.length = 28 := rfl

/-- `antiSquare28Sample` is a shuffle anti-square. -/
theorem isShuffleAntiSquare_antiSquare28Sample : IsShuffleAntiSquare antiSquare28Sample :=
  (isShuffleAntiSquare_iff_isASMid antiSquare28Sample).mpr (by decide)

end ConcreteWitnesses

/-! ### 3. Cyclic shifts, counts, $T_{2n}$, $s_{2n}$, $\overline{S_{2n}}$, and Conjecture 1 -/

section CyclicCounts

variable {α β : Type*}

/-- The ordered list of `w.length` cyclic rotations `w.rotate 0, ..., w.rotate (w.length - 1)`. -/
def cyclicShiftList (w : List α) : List (List α) :=
  (List.range w.length).map w.rotate

lemma cyclicShiftList_def (w : List α) :
    cyclicShiftList w = (List.range w.length).map w.rotate := rfl

@[simp]
theorem length_cyclicShiftList (w : List α) : (cyclicShiftList w).length = w.length := by
  simp [cyclicShiftList]

/-- The multiset $\overline{W}$ of all `w.length` cyclic rotations of `w`. -/
def cyclicShifts (w : List α) : Multiset (List α) :=
  ↑(cyclicShiftList w)

lemma cyclicShifts_def (w : List α) : cyclicShifts w = ↑(cyclicShiftList w) := rfl

@[simp]
theorem card_cyclicShifts (w : List α) : (cyclicShifts w).card = w.length := by
  simp [cyclicShifts, cyclicShiftList]

private lemma cyclicShiftList_rotate_one_perm (w : List α) :
    (cyclicShiftList (w.rotate 1)).Perm (cyclicShiftList w) := by
  rcases w with _ | ⟨a, v⟩
  · exact .refl _
  · let w := a :: v
    change (cyclicShiftList (w.rotate 1)).Perm (cyclicShiftList w)
    have hlhs : cyclicShiftList (w.rotate 1) =
        ((List.range v.length).map fun i ↦ w.rotate (i + 1)) ++ [w] := by
      simp only [cyclicShiftList, length_rotate, show w.length = v.length + 1 from rfl,
        range_succ, map_append, map_singleton]
      congr 1
      · refine map_congr_left fun i _ ↦ ?_
        rw [rotate_rotate, Nat.add_comm]
      · simp [w]
    have hrhs : cyclicShiftList w =
        w :: ((List.range v.length).map fun i ↦ w.rotate (i + 1)) := by
      simp only [cyclicShiftList, show w.length = v.length + 1 from rfl,
        range_succ_eq_map, map_cons, map_map, rotate_zero]
      rfl
    rw [hlhs, hrhs]
    exact perm_append_singleton w _

private lemma cyclicShiftList_rotate_perm (w : List α) (k : ℕ) :
    (cyclicShiftList (w.rotate k)).Perm (cyclicShiftList w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← rotate_rotate]
    exact (cyclicShiftList_rotate_one_perm (w.rotate k)).trans ih

/-- The multiset $\overline{W}$ of cyclic shifts is invariant under `List.rotate k`. -/
@[simp]
theorem cyclicShifts_rotate (w : List α) (k : ℕ) :
    cyclicShifts (w.rotate k) = cyclicShifts w :=
  Multiset.coe_eq_coe.mpr (cyclicShiftList_rotate_perm w k)

private lemma cyclicShiftList_reverse_perm (w : List α) :
    (cyclicShiftList w.reverse).Perm ((cyclicShiftList w).map List.reverse) := by
  rcases w with _ | ⟨a, v⟩
  · exact .refl _
  · let w := a :: v
    change (cyclicShiftList w.reverse).Perm ((cyclicShiftList w).map List.reverse)
    let L : List (List α) := (List.range v.length).map fun i ↦ w.reverse.rotate (i + 1)
    have hrev_eq : ((List.range v.length).map fun i ↦ (w.rotate (i + 1)).reverse) = L.reverse := by
      refine ext_getElem (by simp [L]) fun i hi₁ hi₂ ↦ ?_
      have him : i < v.length := by simpa using hi₁
      simp only [getElem_map, getElem_range, getElem_reverse, length_map, length_range, L]
      rw [reverse_rotate, show w.length = v.length + 1 from rfl,
        Nat.mod_eq_of_lt (Nat.succ_lt_succ him)]
      congr 1; omega
    have hlhs : cyclicShiftList w.reverse = w.reverse :: L := by
      simp only [cyclicShiftList, length_reverse, show w.length = v.length + 1 from rfl,
        range_succ_eq_map, map_cons, map_map, rotate_zero]
      rfl
    have hrhs : (cyclicShiftList w).map List.reverse = w.reverse :: L.reverse := by
      simp only [cyclicShiftList, show w.length = v.length + 1 from rfl,
        range_succ_eq_map, map_cons, map_map, rotate_zero]
      exact congrArg (w.reverse :: ·) hrev_eq
    rw [hlhs, hrhs]
    exact (reverse_perm L).symm.cons w.reverse

/-- Reversing `w` replaces each cyclic shift in $\overline{W}$ by its reverse. -/
theorem cyclicShifts_reverse (w : List α) :
    cyclicShifts w.reverse = (cyclicShifts w).map List.reverse :=
  Multiset.coe_eq_coe.mpr (cyclicShiftList_reverse_perm w)

/-- Mapping letters via `f : α → β` distributes over `cyclicShiftList`. -/
theorem cyclicShiftList_map (f : α → β) (w : List α) :
    cyclicShiftList (w.map f) = (cyclicShiftList w).map (List.map f) := by
  simp only [cyclicShiftList, length_map, map_map]
  refine map_congr_left fun k _ ↦ ?_
  exact (map_rotate f w k).symm

/-- Mapping letters via `f : α → β` distributes over `cyclicShifts`. -/
theorem cyclicShifts_map (f : α → β) (w : List α) :
    cyclicShifts (w.map f) = (cyclicShifts w).map (List.map f) := by
  simp [cyclicShifts, cyclicShiftList_map]

/-- The number $s(W)$ of cyclic rotations of `w` (counted with multiplicity in $\overline{W}$)
that are shuffle squares. -/
def cyclicShuffleSquareCount [DecidableEq α] (w : List α) : ℕ :=
  (cyclicShiftList w).countP fun u ↦ decide (IsShuffleSquare u)

lemma cyclicShuffleSquareCount_def [DecidableEq α] (w : List α) :
    cyclicShuffleSquareCount w =
      (cyclicShiftList w).countP fun u ↦ decide (IsShuffleSquare u) := rfl

/-- `cyclicShuffleSquareCount w` never exceeds `w.length`. -/
theorem cyclicShuffleSquareCount_le_length [DecidableEq α] (w : List α) :
    cyclicShuffleSquareCount w ≤ w.length := by
  simpa [cyclicShuffleSquareCount] using
    countP_le_length (p := fun u : List α ↦ decide (IsShuffleSquare u)) (l := cyclicShiftList w)

/-- Cyclic rotation preserves `cyclicShuffleSquareCount`. -/
@[simp]
theorem cyclicShuffleSquareCount_rotate [DecidableEq α] (w : List α) (k : ℕ) :
    cyclicShuffleSquareCount (w.rotate k) = cyclicShuffleSquareCount w :=
  (cyclicShiftList_rotate_perm w k).countP_eq _

/-- Word reversal preserves `cyclicShuffleSquareCount`. -/
@[simp]
theorem cyclicShuffleSquareCount_reverse [DecidableEq α] (w : List α) :
    cyclicShuffleSquareCount w.reverse = cyclicShuffleSquareCount w := by
  rw [cyclicShuffleSquareCount_def, (cyclicShiftList_reverse_perm w).countP_eq, countP_map]
  refine countP_congr fun u _ ↦ ?_
  simp [Function.comp_apply, isShuffleSquare_reverse_iff]

/-- Any alphabet bijection `e : α ≃ β` preserves `cyclicShuffleSquareCount`. -/
theorem cyclicShuffleSquareCount_map_equiv [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (w : List α) : cyclicShuffleSquareCount (w.map e) = cyclicShuffleSquareCount w := by
  rw [cyclicShuffleSquareCount_def, cyclicShiftList_map, countP_map]
  refine countP_congr fun u _ ↦ ?_
  simp [Function.comp_apply, isShuffleSquare_map_equiv_iff e]

/-- Bitwise complementation preserves `cyclicShuffleSquareCount`. -/
@[simp]
theorem cyclicShuffleSquareCount_map_not (w : List Bool) :
    cyclicShuffleSquareCount (w.map Bool.not) = cyclicShuffleSquareCount w :=
  cyclicShuffleSquareCount_map_equiv boolNotEquiv w

/-- For `W = 0011`, exactly two of the four cyclic shifts are shuffle squares: $s(0011) = 2$. -/
theorem cyclicShuffleSquareCount_0011 :
    cyclicShuffleSquareCount [false, false, true, true] = 2 := by decide

/-- For `W = 0101`, all four cyclic shifts are shuffle squares: $s(0101) = 4$. -/
theorem cyclicShuffleSquareCount_0101 :
    cyclicShuffleSquareCount [false, true, false, true] = 4 := by decide

/-- Every square word `w` satisfies $s(W) = |W|$. -/
theorem IsSquareWord.cyclicShuffleSquareCount [DecidableEq α] {w : List α}
    (hw : IsSquareWord w) : cyclicShuffleSquareCount w = w.length := by
  rw [cyclicShuffleSquareCount_def, ← length_cyclicShiftList w, countP_eq_length]
  intro u hu
  rw [cyclicShiftList, mem_map] at hu
  obtain ⟨k, _, rfl⟩ := hu
  exact decide_eq_true (hw.rotate k).isShuffleSquare

/-- A nonempty even word is a shuffle anti-square if and only if `cyclicShuffleSquareCount w = 0`.
(The empty word `[]` is excluded because `[]` is a shuffle square yet `cyclicShiftList [] = []`.)
-/
theorem isShuffleAntiSquare_iff_cyclicShuffleSquareCount_eq_zero [DecidableEq α] {w : List α}
    (hne : w ≠ []) (hev : ∀ a : α, Even (w.count a)) :
    IsShuffleAntiSquare w ↔ cyclicShuffleSquareCount w = 0 := by
  rw [isShuffleAntiSquare_iff, cyclicShuffleSquareCount_def, countP_eq_zero]
  refine ⟨fun ⟨_, hrot⟩ u hu ↦ ?_, fun hz ↦ ⟨hev, fun k ↦ ?_⟩⟩
  · rw [cyclicShiftList, mem_map] at hu
    obtain ⟨k, _, rfl⟩ := hu
    simpa using hrot k
  · rw [← rotate_mod w k]
    have hmem : w.rotate (k % w.length) ∈ cyclicShiftList w :=
      mem_map.mpr ⟨k % w.length, mem_range.mpr (Nat.mod_lt k (length_pos_of_ne_nil hne)), rfl⟩
    simpa using hz _ hmem

/-- The finite set $T_{2n}$ of all even binary words of length `2 * n`. -/
def evenBinaryWords (n : ℕ) : Finset (List Bool) :=
  ((Finset.univ : Finset (Fin (2 * n) → Bool)).image List.ofFn).filter
    fun w ↦ ∀ b : Bool, Even (w.count b)

lemma evenBinaryWords_def (n : ℕ) :
    evenBinaryWords n =
      ((Finset.univ : Finset (Fin (2 * n) → Bool)).image List.ofFn).filter
        fun w ↦ ∀ b : Bool, Even (w.count b) := rfl

@[simp, grind =]
theorem mem_evenBinaryWords {n : ℕ} {w : List Bool} :
    w ∈ evenBinaryWords n ↔ w.length = 2 * n ∧ ∀ b : Bool, Even (w.count b) := by
  simp only [evenBinaryWords, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨f, hf⟩, hev⟩ ↦ ⟨by rw [← hf, length_ofFn], hev⟩, fun ⟨hlen, hev⟩ ↦ ?_⟩
  refine ⟨⟨fun i ↦ w.get (i.cast hlen.symm), ?_⟩, hev⟩
  exact ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp

/-- The finite set $T_{2n}$ is nonempty for every `n`, witnessed by $0^{2n}$. -/
theorem nonempty_evenBinaryWords (n : ℕ) : (evenBinaryWords n).Nonempty := by
  refine ⟨List.replicate (2 * n) false, mem_evenBinaryWords.mpr ⟨length_replicate, fun b ↦ ?_⟩⟩
  cases b
  · exact ⟨n, by simp [Nat.two_mul]⟩
  · exact ⟨0, by simp [count_replicate]⟩

/-- The minimum number $s_{2n} = \min_{W \in T_{2n}} s(W)$ of shuffle-square cyclic shifts among
even binary words of length `2 * n`. -/
def minCyclicShuffleSquareCount (n : ℕ) : ℕ :=
  (evenBinaryWords n).inf' (nonempty_evenBinaryWords n) cyclicShuffleSquareCount

lemma minCyclicShuffleSquareCount_def (n : ℕ) :
    minCyclicShuffleSquareCount n =
      (evenBinaryWords n).inf' (nonempty_evenBinaryWords n) cyclicShuffleSquareCount := rfl

/-- Upper bound on $s_{2n}$ from any witness `w ∈ evenBinaryWords n`. -/
theorem minCyclicShuffleSquareCount_le {n : ℕ} {w : List Bool} (hw : w ∈ evenBinaryWords n) :
    minCyclicShuffleSquareCount n ≤ cyclicShuffleSquareCount w :=
  Finset.inf'_le _ hw

/-- Universal lower bound characterization for `minCyclicShuffleSquareCount`. -/
theorem le_minCyclicShuffleSquareCount_iff {n m : ℕ} :
    m ≤ minCyclicShuffleSquareCount n ↔
      ∀ w ∈ evenBinaryWords n, m ≤ cyclicShuffleSquareCount w :=
  Finset.le_inf'_iff _ _

/-- Existence of a minimizer `w ∈ evenBinaryWords n` attaining $s_{2n}$. -/
theorem exists_mem_evenBinaryWords_eq_minCyclicShuffleSquareCount (n : ℕ) :
    ∃ w ∈ evenBinaryWords n, cyclicShuffleSquareCount w = minCyclicShuffleSquareCount n := by
  obtain ⟨w, hw, heq⟩ := Finset.exists_mem_eq_inf' (nonempty_evenBinaryWords n)
    cyclicShuffleSquareCount
  exact ⟨w, hw, heq.symm⟩

/-- The finite set $\overline{S_{2n}}$ of even binary words of length `2 * n` attaining the minimum
cyclic shuffle-square count $s_{2n}$. -/
def minCyclicShiftWords (n : ℕ) : Finset (List Bool) :=
  (evenBinaryWords n).filter fun w ↦ cyclicShuffleSquareCount w = minCyclicShuffleSquareCount n

lemma minCyclicShiftWords_def (n : ℕ) :
    minCyclicShiftWords n =
      (evenBinaryWords n).filter
        fun w ↦ cyclicShuffleSquareCount w = minCyclicShuffleSquareCount n := rfl

@[simp, grind =]
theorem mem_minCyclicShiftWords {n : ℕ} {w : List Bool} :
    w ∈ minCyclicShiftWords n ↔
      w ∈ evenBinaryWords n ∧ cyclicShuffleSquareCount w = minCyclicShuffleSquareCount n :=
  Finset.mem_filter

/-- The minimizer set $\overline{S_{2n}}$ is nonempty for every `n`. -/
theorem nonempty_minCyclicShiftWords (n : ℕ) : (minCyclicShiftWords n).Nonempty := by
  obtain ⟨w, hw, heq⟩ := exists_mem_evenBinaryWords_eq_minCyclicShuffleSquareCount n
  exact ⟨w, mem_minCyclicShiftWords.mpr ⟨hw, heq⟩⟩

/-- Membership in $\overline{S_{2n}}$ is invariant under cyclic rotations `List.rotate k`. -/
theorem rotate_mem_minCyclicShiftWords_iff {n : ℕ} {w : List Bool} {k : ℕ} :
    w.rotate k ∈ minCyclicShiftWords n ↔ w ∈ minCyclicShiftWords n := by
  simp only [mem_minCyclicShiftWords, mem_evenBinaryWords, length_rotate,
    cyclicShuffleSquareCount_rotate]
  refine and_congr (and_congr Iff.rfl ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩) Iff.rfl
  · rw [← (rotate_perm w k).count_eq]; exact h b
  · rw [(rotate_perm w k).count_eq]; exact h b

/-- Membership in $\overline{S_{2n}}$ is invariant under word reversal `List.reverse`. -/
theorem reverse_mem_minCyclicShiftWords_iff {n : ℕ} {w : List Bool} :
    w.reverse ∈ minCyclicShiftWords n ↔ w ∈ minCyclicShiftWords n := by
  simp only [mem_minCyclicShiftWords, mem_evenBinaryWords, length_reverse, count_reverse,
    cyclicShuffleSquareCount_reverse]

/-- Membership in $\overline{S_{2n}}$ is invariant under bitwise complementation
`List.map Bool.not`. -/
theorem map_not_mem_minCyclicShiftWords_iff {n : ℕ} {w : List Bool} :
    w.map Bool.not ∈ minCyclicShiftWords n ↔ w ∈ minCyclicShiftWords n := by
  have hcount : ∀ b : Bool, (w.map Bool.not).count b = w.count (!b) :=
    fun b ↦ count_map_equiv boolNotEquiv w b
  simp only [mem_minCyclicShiftWords, mem_evenBinaryWords, length_map,
    cyclicShuffleSquareCount_map_not, hcount]
  exact and_congr (and_congr Iff.rfl ⟨fun h b ↦ by simpa using h (!b), fun h b ↦ h (!b)⟩) Iff.rfl

private def allBinaryLists : ℕ → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allBinaryLists m).map (false :: ·) ++ (allBinaryLists m).map (true :: ·)

private lemma mem_allBinaryLists {m : ℕ} {w : List Bool} :
    w ∈ allBinaryLists m ↔ w.length = m := by
  induction m generalizing w with
  | zero => simp [allBinaryLists, length_eq_zero_iff]
  | succ m ih =>
    simp only [allBinaryLists, mem_append, mem_map]
    refine ⟨?_, ?_⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> simp [ih.mp ht]
    · intro hlen
      rcases w with _ | ⟨b, t⟩
      · simp at hlen
      · simp only [length_cons, Nat.succ_inj] at hlen
        cases b
        · exact Or.inl ⟨t, ih.mpr hlen, rfl⟩
        · exact Or.inr ⟨t, ih.mpr hlen, rfl⟩

private lemma minCyclicShuffleSquareCount_eq_of_witness {n m : ℕ} {w₀ : List Bool}
    (hw₀ : w₀ ∈ evenBinaryWords n) (hcw₀ : cyclicShuffleSquareCount w₀ = m)
    (hlb : ((allBinaryLists (2 * n)).filter (fun w ↦ w.count true % 2 == 0)).all
      (fun w ↦ decide (m ≤ (cyclicShiftList w).countP isSSMid)) = true) :
    minCyclicShuffleSquareCount n = m := by
  refine le_antisymm ?_ (le_minCyclicShuffleSquareCount_iff.mpr fun w hw ↦ ?_)
  · simpa [hcw₀] using minCyclicShuffleSquareCount_le hw₀
  · obtain ⟨hlen, hev⟩ := mem_evenBinaryWords.mp hw
    simp only [List.all_eq_true, mem_filter, mem_allBinaryLists, beq_iff_eq,
      decide_eq_true_eq] at hlb
    have hcount : (cyclicShiftList w).countP isSSMid = cyclicShuffleSquareCount w :=
      countP_congr fun u _ ↦ by simp [isShuffleSquare_iff_isSSMid]
    rw [← hcount]
    exact hlb w ⟨hlen, Nat.even_iff.mp (hev true)⟩

/-- Minimum cyclic shuffle-square count $s_2 = 2$ for binary even words of length `2`. -/
theorem minCyclicShuffleSquareCount_one : minCyclicShuffleSquareCount 1 = 2 := by
  refine minCyclicShuffleSquareCount_eq_of_witness (w₀ := [false, false])
    (mem_evenBinaryWords.mpr ⟨rfl, by decide⟩) (by decide) (by decide)

/-- Minimum cyclic shuffle-square count $s_4 = 2$ for binary even words of length `4`. -/
theorem minCyclicShuffleSquareCount_two : minCyclicShuffleSquareCount 2 = 2 := by
  refine minCyclicShuffleSquareCount_eq_of_witness (w₀ := [false, false, true, true])
    (mem_evenBinaryWords.mpr ⟨rfl, by decide⟩) (by decide) (by decide)

/-- Minimum cyclic shuffle-square count $s_6 = 3$ for binary even words of length `6`. -/
theorem minCyclicShuffleSquareCount_three : minCyclicShuffleSquareCount 3 = 3 := by
  refine minCyclicShuffleSquareCount_eq_of_witness
    (w₀ := [false, false, false, false, true, true])
    (mem_evenBinaryWords.mpr ⟨rfl, by decide⟩) (by decide) (by decide)

/-- Minimum cyclic shuffle-square count $s_8 = 3$ for binary even words of length `8`. -/
theorem minCyclicShuffleSquareCount_four : minCyclicShuffleSquareCount 4 = 3 := by
  refine minCyclicShuffleSquareCount_eq_of_witness
    (w₀ := [false, false, false, true, false, true, true, true])
    (mem_evenBinaryWords.mpr ⟨rfl, by decide⟩) (by decide) (by decide)

private lemma minCyclicShuffleSquareCount_eq_zero_of_antiSquare {n : ℕ}
    {w : List Bool} (hlen : w.length = 2 * n) (hw : IsShuffleAntiSquare w) :
    minCyclicShuffleSquareCount n = 0 := by
  have hne : w ≠ [] := hw.ne_nil
  have hmem : w ∈ evenBinaryWords n := mem_evenBinaryWords.mpr ⟨hlen, hw.even_count⟩
  have hzero : cyclicShuffleSquareCount w = 0 :=
    (isShuffleAntiSquare_iff_cyclicShuffleSquareCount_eq_zero hne hw.even_count).mp hw
  exact Nat.eq_zero_of_le_zero (hzero ▸ minCyclicShuffleSquareCount_le hmem)

/-- Minimum cyclic shuffle-square count $s_{24} = 0$, witnessed by `antiSquare24`. -/
theorem minCyclicShuffleSquareCount_twelve : minCyclicShuffleSquareCount 12 = 0 :=
  minCyclicShuffleSquareCount_eq_zero_of_antiSquare length_antiSquare24
    isShuffleAntiSquare_antiSquare24

/-- Minimum cyclic shuffle-square count $s_{26} = 0$, witnessed by the head of
`antiSquare26List`. -/
theorem minCyclicShuffleSquareCount_thirteen : minCyclicShuffleSquareCount 13 = 0 := by
  rcases h : antiSquare26List with _ | ⟨w, _⟩
  · have := length_antiSquare26List; simp [h] at this
  · have hmem : w ∈ antiSquare26List := by simp [h]
    obtain ⟨hlen, hw⟩ := forall_antiSquare26List w hmem
    exact minCyclicShuffleSquareCount_eq_zero_of_antiSquare hlen hw

/-- Minimum cyclic shuffle-square count $s_{28} = 0$, witnessed by `antiSquare28Sample`. -/
theorem minCyclicShuffleSquareCount_fourteen : minCyclicShuffleSquareCount 14 = 0 :=
  minCyclicShuffleSquareCount_eq_zero_of_antiSquare length_antiSquare28Sample
    isShuffleAntiSquare_antiSquare28Sample

/-- The open conjecture that there exists a binary shuffle anti-square of length `2 * n` for
every `n ≥ 12`. -/
def BinaryShuffleAntiSquareConjecture : Prop :=
  ∀ n : ℕ, 12 ≤ n → ∃ w : List Bool, w.length = 2 * n ∧ IsShuffleAntiSquare w

/-- Equivalence between the existence of a binary shuffle anti-square of length `2 * n` for all
`n ≥ 12` and the vanishing identity $s_{2n} = 0$ for all `n ≥ 12`. -/
theorem binaryShuffleAntiSquareConjecture_iff_minCount_eq_zero :
    BinaryShuffleAntiSquareConjecture ↔ ∀ n : ℕ, 12 ≤ n → minCyclicShuffleSquareCount n = 0 := by
  refine ⟨fun hconj n hn ↦ ?_, fun hmin n hn ↦ ?_⟩
  · obtain ⟨w, hlen, hw⟩ := hconj n hn
    exact minCyclicShuffleSquareCount_eq_zero_of_antiSquare hlen hw
  · obtain ⟨w, hw_mem, hcw⟩ := exists_mem_evenBinaryWords_eq_minCyclicShuffleSquareCount n
    rw [hmin n hn] at hcw
    obtain ⟨hlen, hev⟩ := mem_evenBinaryWords.mp hw_mem
    have hne : w ≠ [] := by intro h; simp [h] at hlen; omega
    exact ⟨w, hlen, (isShuffleAntiSquare_iff_cyclicShuffleSquareCount_eq_zero hne hev).mpr hcw⟩

end CyclicCounts

end Papers.arxiv_2308_13882
