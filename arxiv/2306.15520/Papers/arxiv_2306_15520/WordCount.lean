module

/- Source paper attribution (adapted work):
Petr Kiyashko, "Bases for counting functions on free monoids and groups",
arXiv:2306.15520 (2023-06-27), https://arxiv.org/abs/2306.15520.
Copyright © 2023 Petr Kiyashko.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Ring.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Elementary Word-Counting Functions on Lists and Free Monoids

Elementary overlapping subword-counting functions `p_v(w)` on `List β` and `FreeMonoid α`
(with `p_ε(w) = |w|`), extension identities, and block-splitting lemmas.

## Main declarations

- `Papers.arxiv_2306_15520.WordCount.elemWordCount`,
  `Papers.arxiv_2306_15520.WordCount.elemWordCount_cons_sum`,
  `Papers.arxiv_2306_15520.WordCount.elemWordCount_append_sum`,
  `Papers.arxiv_2306_15520.WordCount.elemWordCount_replicate_flatten`.
- `Papers.arxiv_2306_15520.FreeMonoid.elemCount`,
  `Papers.arxiv_2306_15520.FreeMonoid.elemCount_one_eq_sum`,
  `Papers.arxiv_2306_15520.FreeMonoid.elemCount_left_ext_identity`,
  `Papers.arxiv_2306_15520.FreeMonoid.elemCount_right_ext_identity`.

## Source correspondence

- `\label{eq:cdef}`, `\label{lemm:cbas}` (`main.tex`):
  `WordCount.elemWordCount`, `FreeMonoid.elemCount`,
  `WordCount.elemWordCount_nil_eq_sum_singleton`, `FreeMonoid.elemCount_one_eq_sum`.
- `\label{lem:ext}`, `\label{lemm:find}`:
  `WordCount.elemWordCount_cons_sum`, `WordCount.elemWordCount_append_sum`,
  `WordCount.elemWordCount_replicate_flatten`, `FreeMonoid.elemCount_left_ext_identity`,
  `FreeMonoid.elemCount_right_ext_identity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15520

namespace WordCount

section ElementaryWordCount

variable {β : Type*}

/-- Number of contiguous overlapping occurrences of `v` in `w`, extended to the empty pattern
by `elemWordCount [] w = w.length`. -/
def elemWordCount [DecidableEq β] (v w : List β) : ℕ :=
  if v = [] then w.length else (w.tails.filter (v <+: ·)).length

/-- Definitional unfolding of `WordCount.elemWordCount`. -/
theorem elemWordCount_def [DecidableEq β] (v w : List β) :
    elemWordCount v w = if v = [] then w.length else (w.tails.filter (v <+: ·)).length := by rfl

/-- For the empty pattern `[]`, `elemWordCount [] w = w.length`. -/
@[simp] theorem elemWordCount_nil_left [DecidableEq β] (w : List β) :
    elemWordCount [] w = w.length := by rw [elemWordCount_def]; simp

/-- Every pattern has `0` occurrences in the empty list `[]`. -/
@[simp] theorem elemWordCount_nil_right [DecidableEq β] (v : List β) :
    elemWordCount v [] = 0 := by rw [elemWordCount_def]; split_ifs <;> simp [*]

/-- Prepending `a` to `w` increments `elemWordCount v w` by `1` iff `v` is a prefix of `a :: w`. -/
theorem elemWordCount_cons [DecidableEq β] (v : List β) (a : β) (w : List β) :
    elemWordCount v (a :: w) = (if v <+: a :: w then 1 else 0) + elemWordCount v w := by
  rw [elemWordCount_def, elemWordCount_def]
  by_cases hv : v = []
  · subst hv; simp; omega
  · by_cases hpre : v <+: a :: w <;> simp [hv, hpre]; omega

/-- Index-set characterization of `elemWordCount v w` as the number of starting positions
`i ∈ Finset.range w.length` at which `v` is a prefix of `w.drop i`. -/
theorem elemWordCount_eq_card_filter [DecidableEq β] (v w : List β) :
    elemWordCount v w = ((Finset.range w.length).filter fun i ↦ v <+: w.drop i).card := by
  induction w with
  | nil => simp
  | cons a l ih =>
    rw [elemWordCount_cons, ih, List.length_cons]
    have hbij : ((Finset.range (l.length + 1)).filter fun i ↦ v <+: (a :: l).drop i) =
        (if v <+: a :: l then {0} else ∅) ∪
          (((Finset.range l.length).filter fun i ↦ v <+: l.drop i).map
            ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext i; cases i with
      | zero => split_ifs <;> simp [*]
      | succ _ => split_ifs <;> simp
    rw [hbij, Finset.card_union_of_disjoint, Finset.card_map]
    · split_ifs <;> simp
    · rw [Finset.disjoint_left]; intro i hi1 hi2
      split_ifs at hi1 <;> simp at hi1 hi2; omega

/-- Any nonempty word `v` occurs exactly once in itself. -/
theorem elemWordCount_eq_self [DecidableEq β] {v : List β} (hv : v ≠ []) :
    elemWordCount v v = 1 := by
  rw [elemWordCount_eq_card_filter]
  have hset : ((Finset.range v.length).filter fun i ↦ v <+: v.drop i) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hpre⟩
      by_contra hi0
      have hlen := hpre.length_le
      simp only [List.length_drop] at hlen
      omega
    · rintro rfl
      exact ⟨List.length_pos_iff.mpr hv, by simp⟩
  rw [hset, Finset.card_singleton]

private lemma mem_tails_suffix : ∀ {w t : List β}, t ∈ w.tails → ∃ u, u ++ t = w
  | [], t, ht => by simp only [List.tails, List.mem_singleton] at ht; exact ⟨[], by simp [ht]⟩
  | a :: w, t, ht => by
    simp only [List.tails, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨[], rfl⟩
    · obtain ⟨u, hu⟩ := mem_tails_suffix ht
      exact ⟨a :: u, by rw [List.cons_append, hu]⟩

/-- Any nonempty word `v` has `0` occurrences in a strictly shorter word `w`. -/
theorem elemWordCount_eq_zero_of_length_lt [DecidableEq β] {v w : List β} (hv : v ≠ [])
    (hlen : w.length < v.length) : elemWordCount v w = 0 := by
  rw [elemWordCount_def, ite_eq_right_iff.mpr fun h ↦ (hv h).elim, List.length_eq_zero_iff,
    List.filter_eq_nil_iff]
  intro t ht hpre
  rw [decide_eq_true_iff] at hpre
  obtain ⟨u, hu⟩ := mem_tails_suffix ht
  have ht_le : t.length ≤ w.length := by
    have := congrArg List.length hu; simp only [List.length_append] at this; omega
  have hp_le := hpre.length_le; omega

/-- Any word `v` has `0` occurrences in a word `w` of length at most `v.length` whenever
`v ≠ w`. -/
theorem elemWordCount_eq_zero_of_length_le_of_ne [DecidableEq β] {v w : List β}
    (hlen : w.length ≤ v.length) (hne : v ≠ w) : elemWordCount v w = 0 := by
  rw [elemWordCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi hpre
  rw [Finset.mem_range] at hi
  have hle := hpre.length_le; rw [List.length_drop] at hle
  have hi0 : i = 0 := by omega
  subst hi0; rw [List.drop_zero] at hpre
  exact hne (hpre.eq_of_length (by omega))

/-- Counting occurrences of a singleton `[x]` agrees with `List.count x`. -/
theorem elemWordCount_singleton [DecidableEq β] (x : β) (w : List β) :
    elemWordCount [x] w = w.count x := by
  induction w with
  | nil => simp
  | cons a l ih =>
    rw [elemWordCount_cons, ih, List.count_cons]
    by_cases hxa : x = a
    · subst hxa; simp; omega
    · have hne : a ≠ x := fun h ↦ hxa h.symm
      simp [hxa, hne]

private lemma elemWordCount_le_reverse [DecidableEq β] {v : List β} (hv : v ≠ [])
    (w : List β) : elemWordCount v w ≤ elemWordCount v.reverse w.reverse := by
  rw [elemWordCount_eq_card_filter, elemWordCount_eq_card_filter]
  refine Finset.card_le_card_of_injOn (fun j ↦ w.length - v.length - j) (fun j hj ↦ ?_)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hj_lt, s, hs⟩ := hj
    have hlen_s : s.length = w.length - v.length - j := by
      have := congrArg List.length hs; simp only [List.length_drop,
        List.length_append] at this; omega
    have hw_split : w.reverse = s.reverse ++ (v.reverse ++ (w.take j).reverse) := by
      have hsplit : w = w.take j ++ (v ++ s) :=
        (List.take_append_drop j w).symm.trans (by rw [← hs])
      simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse hsplit
    have hv_pos : 0 < v.length := List.length_pos_iff.mpr hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, List.length_reverse]
    exact ⟨by omega, (w.take j).reverse,
      by rw [← hlen_s, ← List.length_reverse (as := s), hw_split, List.drop_left]⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    dsimp only at heq
    have h1 := hj₁.2.length_le; have h2 := hj₂.2.length_le
    simp only [List.length_drop] at h1 h2; omega

/-- Reversing both the pattern and the target list preserves `elemWordCount`. -/
theorem elemWordCount_reverse [DecidableEq β] (v w : List β) :
    elemWordCount v.reverse w.reverse = elemWordCount v w := by
  by_cases hv : v = []
  · subst hv; simp
  · have hrev : v.reverse ≠ [] := by simp [hv]
    exact le_antisymm
      (by simpa only [List.reverse_reverse] using elemWordCount_le_reverse hrev w.reverse)
      (elemWordCount_le_reverse hv w)

/-- Over a finite alphabet `β`, `elemWordCount [] w` equals `∑ s : β, elemWordCount [s] w`. -/
theorem elemWordCount_nil_eq_sum_singleton [Fintype β] [DecidableEq β] (w : List β) :
    elemWordCount [] w = ∑ s : β, elemWordCount [s] w := by
  induction w with
  | nil => simp
  | cons a l ih =>
    rw [elemWordCount_nil_left, List.length_cons]
    simp only [elemWordCount_singleton, List.count_cons] at ih ⊢
    rw [Finset.sum_add_distrib, ← ih, elemWordCount_nil_left]
    simp [beq_iff_eq]

/-- Left-extension identity over a finite alphabet: for nonempty `v`, `elemWordCount v w` equals
`(if v <+: w then 1 else 0) + ∑ s : β, elemWordCount (s :: v) w`. -/
theorem elemWordCount_cons_sum [Fintype β] [DecidableEq β] {v : List β} (hv : v ≠ [])
    (w : List β) :
    elemWordCount v w = (if v <+: w then 1 else 0) + ∑ s : β, elemWordCount (s :: v) w := by
  induction w with
  | nil => simp [hv]
  | cons a l ih =>
    rw [elemWordCount_cons]
    have hsum : ∑ s : β, elemWordCount (s :: v) (a :: l) =
        (if v <+: l then 1 else 0) + ∑ s : β, elemWordCount (s :: v) l := by
      simp_rw [elemWordCount_cons, Finset.sum_add_distrib]
      congr 1
      have hite : ∀ s : β, (if (s :: v) <+: (a :: l) then (1 : ℕ) else 0) =
          if s = a then (if v <+: l then 1 else 0) else 0 := fun s ↦ by
        by_cases hsa : s = a
        · subst hsa; simp
        · simp [hsa]
      simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, ← ih]

/-- Right-extension identity over a finite alphabet: for nonempty `v`, `elemWordCount v w` equals
`(if v <:+ w then 1 else 0) + ∑ s : β, elemWordCount (v ++ [s]) w`. -/
theorem elemWordCount_append_sum [Fintype β] [DecidableEq β] {v : List β} (hv : v ≠ [])
    (w : List β) :
    elemWordCount v w = (if v <:+ w then 1 else 0) + ∑ s : β, elemWordCount (v ++ [s]) w := by
  rw [← elemWordCount_reverse v w]
  have hrev : v.reverse ≠ [] := by simp [hv]
  rw [elemWordCount_cons_sum hrev w.reverse]
  simp only [List.reverse_prefix]
  simp_rw [← List.reverse_concat, elemWordCount_reverse]

private lemma not_isPrefix_replicate_of_ne {c : β} {z : List β}
    (hrep : ∀ m, z ≠ List.replicate m c) {m : ℕ} : ¬ (z <+: List.replicate m c) := by
  rintro ⟨t, ht⟩
  have htake := congrArg (List.take z.length) ht
  rw [List.take_left, List.take_replicate] at htake
  exact hrep (min z.length m) htake

/-- A nonempty word `z` not of the form `List.replicate m c` never occurs in
`List.replicate L c`. -/
theorem elemWordCount_replicate_eq_zero_of_ne [DecidableEq β] {c : β} {z : List β}
    (hz : z ≠ []) (hrep : ∀ m, z ≠ List.replicate m c) (L : ℕ) :
    elemWordCount z (List.replicate L c) = 0 := by
  rw [elemWordCount_def, ite_eq_right_iff.mpr fun h ↦ (hz h).elim, List.length_eq_zero_iff,
    List.filter_eq_nil_iff]
  intro t ht hpre
  rw [decide_eq_true_iff] at hpre
  obtain ⟨u, hu⟩ := mem_tails_suffix ht
  have ht_eq : t = List.replicate t.length c := by
    have hdrop := congrArg (List.drop u.length) hu
    rw [List.drop_left, List.drop_replicate] at hdrop
    have hlen : t.length = L - u.length := by have := congrArg List.length hdrop; simpa using this
    rw [hlen, ← hdrop]
  exact not_isPrefix_replicate_of_ne hrep (ht_eq ▸ hpre)

/-- Splitting occurrences of a nonempty non-replicate word `z` across a barrier `List.replicate L c`
with `z.length ≤ L`. -/
theorem elemWordCount_append_replicate_append [DecidableEq β] {c : β} {L : ℕ} {z : List β}
    (hz : z ≠ []) (hlen : z.length ≤ L) (hrep : ∀ m, z ≠ List.replicate m c)
    (p q : List β) :
    elemWordCount z (p ++ List.replicate L c ++ q) =
      elemWordCount z (p ++ List.replicate L c) + elemWordCount z (List.replicate L c ++ q) := by
  induction p with
  | nil => simp [elemWordCount_replicate_eq_zero_of_ne hz hrep L]
  | cons a p' ih =>
    rw [List.cons_append, List.cons_append, elemWordCount_cons, elemWordCount_cons, ih]
    have hlen' : z.length ≤ (a :: (p' ++ List.replicate L c)).length := by simp; omega
    have hiff : z <+: a :: (p' ++ List.replicate L c ++ q) ↔
        z <+: a :: (p' ++ List.replicate L c) := by
      simpa only [List.cons_append, List.append_assoc] using
        (List.isPrefix_append_of_length (l₁ := z) (l₂ := a :: (p' ++ List.replicate L c))
          (l₃ := q) hlen')
    simp only [hiff]; omega

private lemma isPrefix_append_replicate_iff {c : β} {z : List β}
    (hlast : z.getLast? ≠ some c) (u : List β) (L : ℕ) :
    z <+: u ++ List.replicate L c ↔ z <+: u := by
  refine ⟨fun hpre ↦ ?_, fun hpre ↦ hpre.trans (List.prefix_append u _)⟩
  by_cases hlen : z.length ≤ u.length
  · exact (List.isPrefix_append_of_length hlen).mp hpre
  · exfalso
    obtain ⟨t, ht⟩ := hpre
    have htake := congrArg (List.take z.length) ht
    rw [List.take_left, List.take_append, List.take_of_length_le (by omega),
      List.take_replicate] at htake
    have hlen_le : z.length ≤ u.length + L := by
      have := congrArg List.length ht; simp only [List.length_append, List.length_replicate] at this
      omega
    have hmin : min (z.length - u.length) L = z.length - u.length := by omega
    rw [hmin] at htake
    have hne : List.replicate (z.length - u.length) c ≠ [] := by
      simp only [ne_eq, List.replicate_eq_nil_iff]; omega
    have hgl : z.getLast? = some c := by
      conv_lhs => rw [htake]
      rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_replicate]
      simp [show z.length - u.length ≠ 0 by omega]
    exact hlast hgl

/-- Appending `List.replicate L c` preserves `elemWordCount z p` for nonempty `z` whose last
element is not `c`. -/
theorem elemWordCount_append_replicate_of_getLast?_ne [DecidableEq β] {c : β} {z : List β}
    (hz : z ≠ []) (hlast : z.getLast? ≠ some c) (p : List β) (L : ℕ) :
    elemWordCount z (p ++ List.replicate L c) = elemWordCount z p := by
  have hrep : ∀ m, z ≠ List.replicate m c := by
    intro m hm
    cases m with
    | zero => exact hz hm
    | succ m => apply hlast; rw [hm, List.getLast?_replicate]; simp
  induction p with
  | nil =>
    rw [List.nil_append, elemWordCount_nil_right, elemWordCount_replicate_eq_zero_of_ne hz hrep]
  | cons a p' ih =>
    rw [List.cons_append, elemWordCount_cons, elemWordCount_cons, ih]
    simp only [← List.cons_append, isPrefix_append_replicate_iff hlast]

/-- Prepending `List.replicate L c` preserves `elemWordCount z q` for nonempty `z` whose first
element is not `c`. -/
theorem elemWordCount_replicate_append_of_head?_ne [DecidableEq β] {c : β} {z : List β}
    (hz : z ≠ []) (hhead : z.head? ≠ some c) (L : ℕ) (q : List β) :
    elemWordCount z (List.replicate L c ++ q) = elemWordCount z q := by
  have hz_rev : z.reverse ≠ [] := by simp [hz]
  have hlast : z.reverse.getLast? ≠ some c := by simpa [List.getLast?_reverse] using hhead
  rw [← elemWordCount_reverse z (List.replicate L c ++ q), List.reverse_append,
    List.reverse_replicate, elemWordCount_append_replicate_of_getLast?_ne hz_rev hlast,
    elemWordCount_reverse]

private lemma exists_flatten_replicate_eq_append (c : β) (L : ℕ) (u : List β) (n : ℕ) :
    ∃ p : List β, (List.replicate (n + 1) (u ++ List.replicate L c)).flatten =
      p ++ List.replicate L c := by
  induction n with
  | zero => exact ⟨u, by simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p ++ List.replicate L c ++ u, ?_⟩
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, hp]
    simp only [List.append_assoc]

/-- Decomposition of `elemWordCount z` on powers of a block `u ++ List.replicate L c` when `z` is
nonempty, not a constant replicate of `c`, and has `z.length ≤ L`. -/
theorem elemWordCount_replicate_flatten [DecidableEq β] {c : β} {L : ℕ} {z u : List β}
    (hz : z ≠ []) (hlen : z.length ≤ L) (hrep : ∀ m, z ≠ List.replicate m c) (k : ℕ) :
    elemWordCount z (List.replicate k (u ++ List.replicate L c)).flatten =
      if k = 0 then 0 else
        elemWordCount z (u ++ List.replicate L c) +
          (k - 1) * elemWordCount z (List.replicate L c ++ u ++ List.replicate L c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      obtain ⟨p, hp⟩ := exists_flatten_replicate_eq_append c L u m
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, hp]
      have hstep := elemWordCount_append_replicate_append hz hlen hrep p (u ++ List.replicate L c)
      rw [hstep, ← hp, ih]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, List.append_assoc]
      ring

end ElementaryWordCount

end WordCount

namespace FreeMonoid

section ElementaryCount

variable {α : Type*}

/-- Elementary `w`-counting function `p_w(v)` on `FreeMonoid α` with values in a semiring `𝕜`
(taking `p_1(v) = v.toList.length`). -/
noncomputable def elemCount (𝕜 : Type*) [Semiring 𝕜] (w v : _root_.FreeMonoid α) : 𝕜 := by
  classical exact (WordCount.elemWordCount w.toList v.toList : 𝕜)

/-- Definitional unfolding of `FreeMonoid.elemCount`. -/
theorem elemCount_def (𝕜 : Type*) [Semiring 𝕜] (w v : _root_.FreeMonoid α) :
    elemCount 𝕜 w v =
      by classical exact (WordCount.elemWordCount w.toList v.toList : 𝕜) := by rfl

/-- Cast characterization of `FreeMonoid.elemCount` in terms of `WordCount.elemWordCount`. -/
theorem elemCount_eq_cast [DecidableEq α] {𝕜 : Type*} [Semiring 𝕜]
    (w v : _root_.FreeMonoid α) :
    elemCount 𝕜 w v = (WordCount.elemWordCount w.toList v.toList : 𝕜) := by
  rw [elemCount_def]; congr!

/-- For the identity word `1`, `elemCount 𝕜 1 v` equals the word length `(v.toList.length : 𝕜)`. -/
@[simp] theorem elemCount_one_left {𝕜 : Type*} [Semiring 𝕜] (v : _root_.FreeMonoid α) :
    elemCount 𝕜 1 v = (v.toList.length : 𝕜) := by
  classical rw [elemCount_eq_cast, _root_.FreeMonoid.toList_one, WordCount.elemWordCount_nil_left]

/-- Every pattern `w` has `0` occurrences in the identity word `1`. -/
@[simp] theorem elemCount_one_right {𝕜 : Type*} [Semiring 𝕜] (w : _root_.FreeMonoid α) :
    elemCount 𝕜 w 1 = 0 := by
  classical
  rw [elemCount_eq_cast, _root_.FreeMonoid.toList_one, WordCount.elemWordCount_nil_right,
    Nat.cast_zero]

/-- Every non-identity free monoid element `w ≠ 1` occurs once in itself. -/
theorem elemCount_self {𝕜 : Type*} [Semiring 𝕜] {w : _root_.FreeMonoid α} (hw : w ≠ 1) :
    elemCount 𝕜 w w = 1 := by
  classical
  have hne : w.toList ≠ [] := fun h ↦ hw (_root_.FreeMonoid.ext h)
  rw [elemCount_eq_cast, WordCount.elemWordCount_eq_self hne, Nat.cast_one]

/-- If `v.toList.length < w.toList.length`, then `elemCount 𝕜 w v = 0`. -/
theorem elemCount_eq_zero_of_length_lt {𝕜 : Type*} [Semiring 𝕜] {w v : _root_.FreeMonoid α}
    (hlen : v.toList.length < w.toList.length) : elemCount 𝕜 w v = 0 := by
  classical
  have hne : w.toList ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [elemCount_eq_cast, WordCount.elemWordCount_eq_zero_of_length_lt hne hlen, Nat.cast_zero]

/-- If `v.toList.length ≤ w.toList.length` and `w ≠ v`, then `elemCount 𝕜 w v = 0`. -/
theorem elemCount_eq_zero_of_length_le_of_ne {𝕜 : Type*} [Semiring 𝕜] {w v : _root_.FreeMonoid α}
    (hlen : v.toList.length ≤ w.toList.length) (hne : w ≠ v) : elemCount 𝕜 w v = 0 := by
  classical
  have hne_vw : w.toList ≠ v.toList := fun h ↦ hne (_root_.FreeMonoid.ext h)
  rw [elemCount_eq_cast, WordCount.elemWordCount_eq_zero_of_length_le_of_ne hlen hne_vw,
    Nat.cast_zero]

/-- Over a finite alphabet `α`, `elemCount 𝕜 1 v = ∑ s : α, elemCount 𝕜 (of s) v`. -/
theorem elemCount_one_eq_sum [Fintype α] {𝕜 : Type*} [Semiring 𝕜] (v : _root_.FreeMonoid α) :
    elemCount 𝕜 1 v = ∑ s : α, elemCount 𝕜 (_root_.FreeMonoid.of s) v := by
  classical
  simp only [elemCount_eq_cast, _root_.FreeMonoid.toList_one, _root_.FreeMonoid.toList_of]
  rw [WordCount.elemWordCount_nil_eq_sum_singleton, Nat.cast_sum]

/-- Left-extension relation on `FreeMonoid α`: for `w ≠ 1`,
`elemCount R w v - ∑ s : α, elemCount R (of s * w) v` is `1` if `w.toList <+: v.toList` and `0`
otherwise. -/
theorem elemCount_left_ext_identity [Fintype α] [DecidableEq α] {R : Type*} [Ring R]
    {w : _root_.FreeMonoid α} (hw : w ≠ 1) (v : _root_.FreeMonoid α) :
    elemCount R w v - ∑ s : α, elemCount R (_root_.FreeMonoid.of s * w) v =
      if w.toList <+: v.toList then 1 else 0 := by
  have hne : w.toList ≠ [] := fun h ↦ hw (_root_.FreeMonoid.ext h)
  have hnat := WordCount.elemWordCount_cons_sum hne v.toList
  have hcast := congrArg (Nat.cast (R := R)) hnat
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_sum] at hcast
  simp only [elemCount_eq_cast, _root_.FreeMonoid.toList_of_mul]
  exact sub_eq_iff_eq_add.mpr hcast

/-- Right-extension relation on `FreeMonoid α`: for `w ≠ 1`,
`elemCount R w v - ∑ s : α, elemCount R (w * of s) v` is `1` if `w.toList <:+ v.toList` and `0`
otherwise. -/
theorem elemCount_right_ext_identity [Fintype α] [DecidableEq α] {R : Type*} [Ring R]
    {w : _root_.FreeMonoid α} (hw : w ≠ 1) (v : _root_.FreeMonoid α) :
    elemCount R w v - ∑ s : α, elemCount R (w * _root_.FreeMonoid.of s) v =
      if w.toList <:+ v.toList then 1 else 0 := by
  have hne : w.toList ≠ [] := fun h ↦ hw (_root_.FreeMonoid.ext h)
  have hnat := WordCount.elemWordCount_append_sum hne v.toList
  have hcast := congrArg (Nat.cast (R := R)) hnat
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_sum] at hcast
  simp only [elemCount_eq_cast, _root_.FreeMonoid.toList_mul, _root_.FreeMonoid.toList_of]
  exact sub_eq_iff_eq_add.mpr hcast

end ElementaryCount

end FreeMonoid

end Papers.arxiv_2306_15520
