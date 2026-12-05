module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Counting Clean Words According to the Number of Their Clean Neighbors", arXiv:2304.11253,
   https://arxiv.org/abs/2304.11253. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11253.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Locality of Clean Neighbor Differences and Cycle Weight Nonnegativity

Proves the fundamental combinatorial locality property underlying the transfer-matrix method of
Ekhad and Zeilberger: when the prefix length `k` satisfies `k ≥ max 1 (2 * m - 2)` (where `m` is
the maximum length of a forbidden substring in `M`), deleting the leading letter `v₁` from any
clean word `v₁ … v_k a w` changes the number of clean Hamming neighbors by a constant integer
`alphaDiff M v a` independent of the suffix `w`.

We also establish the exact set partitions of clean words by length-`k` prefixes and prove that the
sum of `alphaDiff` along every directed cycle in the clean `k`-word transition graph is
nonnegative—a key structural fact ensuring that negative `y`-exponents cancel from the transfer
determinant.

## Main declarations

* `maxForbiddenLen`, `length_le_maxForbiddenLen`: maximum length of a forbidden word in `M`.
* `isClean_cons_iff`, `isClean_cons_append_iff`: prefix-locality of cleanliness.
* `alphaDiff`: the constant integer difference `NCN(va) - NCN(v.tail ++ [a])`.
* `cleanNeighborCount_cons_sub_const`, `cleanNeighborCount_prefix_sub`: constancy of
  `NCN(v₁ … v_k a w) - NCN(v₂ … v_k a w)` for all suffixes `w` whenever `2 * m ≤ k + 2`.
* `cleanWordsOfLength_eq_biUnion_prefix`, `cleanWordsWithPrefix_eq_self`,
  `cleanWordsWithPrefix_step_biUnion`, `cleanWordsWithPrefix_cons_image`: exact set decompositions
  of clean words and prefix-restricted clean words.
* `cycle_alphaDiff_sum_nonneg`: nonnegativity of the cumulative `alphaDiff` along any directed
  cycle in the length-`k` transition graph.

## Source correspondence

* `main.tex` (`arXiv:2304.11253`):
  * Line 191 (Decomposition of `C(A, M)` into short words and length-`k` prefix classes):
    `cleanWordsOfLength_eq_biUnion_prefix`.
  * Line 196 (Prefix extension decomposition, separating the length-`k` base word `{v}` from
    extensions of length `≥ k + 1`; see `README.md#formalization-notes`):
    `cleanWordsWithPrefix_eq_self`, `cleanWordsWithPrefix_step_biUnion`.
  * Lines 199–205 (Constancy of `NCN(v₁ … v_k a w) - NCN(v₂ … v_k a w) = α(v, a)`):
    `alphaDiff`, `cleanNeighborCount_prefix_sub`.
-/

public section

namespace Papers.arxiv_2304_11253

open scoped BigOperators

section Locality

variable {A : Type*}

/-- The maximum length of a forbidden substring in `M` (`0` if `M = ∅`). -/
def maxForbiddenLen (M : Finset (List A)) : ℕ :=
  M.sup List.length

theorem maxForbiddenLen_def (M : Finset (List A)) :
    maxForbiddenLen M = M.sup List.length := by
  rfl

theorem length_le_maxForbiddenLen {M : Finset (List A)} {p : List A} (hp : p ∈ M) :
    p.length ≤ maxForbiddenLen M :=
  Finset.le_sup (f := List.length) hp

private theorem isInfix_iff_exists_slice {p w : List A} :
    p <:+: w ↔ ∃ i : ℕ, i + p.length ≤ w.length ∧ (w.drop i).take p.length = p := by
  constructor
  · rintro ⟨s, t, rfl⟩
    refine ⟨s.length, by simp, ?_⟩
    rw [List.append_assoc, List.drop_left, List.take_left]
  · rintro ⟨i, _, hslice⟩
    refine ⟨w.take i, w.drop (i + p.length), ?_⟩
    calc
      w.take i ++ p ++ w.drop (i + p.length)
          = w.take i ++ ((w.drop i).take p.length ++ w.drop (i + p.length)) := by
            rw [List.append_assoc, hslice]
      _ = w.take i ++ ((w.drop i).take p.length ++ (w.drop i).drop p.length) := by
            rw [List.drop_drop, add_comm]
      _ = w.take i ++ w.drop i := by rw [List.take_append_drop]
      _ = w := List.take_append_drop i w

/-- Prepending a letter `c` to a word `s` yields a clean word iff `s` is clean and the length-`m`
prefix of `c :: s` is clean (when every forbidden word has length at most `m`). -/
theorem isClean_cons_iff {M : Finset (List A)} {m : ℕ} (hm : ∀ p ∈ M, p.length ≤ m)
    (c : A) (s : List A) :
    IsClean M (c :: s) ↔ IsClean M s ∧ IsClean M ((c :: s).take m) := by
  constructor
  · intro h
    exact ⟨h.of_isSuffix (List.suffix_cons c s), h.take m⟩
  · rintro ⟨hs, hpref⟩
    rw [isClean_iff]
    intro p hp hinf
    rw [isInfix_iff_exists_slice] at hinf
    obtain ⟨i, hi, hslice⟩ := hinf
    cases i with
    | zero =>
      have hp_le : p.length ≤ m := hm p hp
      have htake : ((c :: s).take m).take p.length = p := by
        rw [List.take_take, Nat.min_eq_left hp_le]
        simpa using hslice
      have hpre := (htake ▸ List.take_prefix p.length ((c :: s).take m)).isInfix
      exact (isClean_iff.mp hpref) p hp hpre
    | succ j =>
      have hj : j + p.length ≤ s.length := by simp only [List.length_cons] at hi; omega
      have hslice' : (s.drop j).take p.length = p := by simpa using hslice
      exact (isClean_iff.mp hs) p hp (isInfix_iff_exists_slice.mpr ⟨j, hj, hslice'⟩)

/-- When `c :: u` is clean and `m ≤ u.length + 1`, prepending `c` to `u ++ w` preserves
cleanliness. -/
theorem isClean_cons_append_iff {M : Finset (List A)} {m : ℕ} (hm : ∀ p ∈ M, p.length ≤ m)
    {c : A} {u : List A} (hcu : IsClean M (c :: u)) (hmu : m ≤ u.length + 1) (w : List A) :
    IsClean M (c :: (u ++ w)) ↔ IsClean M (u ++ w) := by
  rw [isClean_cons_iff hm]
  have htake : (c :: (u ++ w)).take m = (c :: u).take m := by
    cases m with
    | zero => rfl
    | succ m' =>
      have hm' : m' ≤ u.length := by omega
      simp [List.take_append_of_le_length hm']
  rw [htake]
  exact ⟨And.left, fun h ↦ ⟨h, hcu.take m⟩⟩

private theorem isClean_append_set_iff {M : Finset (List A)} {m : ℕ} (hm : ∀ p ∈ M, p.length ≤ m)
    {u w : List A} (huw : IsClean M (u ++ w)) {j : ℕ} (hj : j < u.length)
    (hjm : j + m ≤ u.length) (b : A) :
    IsClean M ((u ++ w).set j b) ↔ IsClean M (u.set j b) := by
  have hset : (u ++ w).set j b = u.set j b ++ w := by simp [hj]
  rw [hset]
  constructor
  · intro h
    exact h.of_isPrefix (List.prefix_append _ _)
  · intro hu
    rw [isClean_iff]
    intro p hp hinf
    rw [isInfix_iff_exists_slice] at hinf
    obtain ⟨i, hi, hslice⟩ := hinf
    have hpm : p.length ≤ m := hm p hp
    by_cases hij : i ≤ j
    · have hip : i + p.length ≤ (u.set j b).length := by
        rw [List.length_set]; omega
      have hdrop : (u.set j b ++ w).drop i = (u.set j b).drop i ++ w :=
        List.drop_append_of_le_length (by rw [List.length_set]; omega)
      have hle_drop : p.length ≤ ((u.set j b).drop i).length := by
        rw [List.length_drop, List.length_set]; omega
      have hslice' : ((u.set j b).drop i).take p.length = p := by
        calc
          ((u.set j b).drop i).take p.length
              = (((u.set j b).drop i) ++ w).take p.length :=
                (List.take_append_of_le_length hle_drop).symm
          _ = ((u.set j b ++ w).drop i).take p.length := by rw [hdrop]
          _ = p := hslice
      exact (isClean_iff.mp hu) p hp (isInfix_iff_exists_slice.mpr ⟨i, hip, hslice'⟩)
    · have hjlt : j < i := Nat.lt_of_not_ge hij
      have hdrop : (u.set j b ++ w).drop i = (u ++ w).drop i := by
        rw [← hset]
        refine List.ext_getElem (by simp) (fun t ht₁ ht₂ ↦ ?_)
        have hne : j ≠ i + t := by omega
        simp [hne]
      rw [hdrop] at hslice
      have hi' : i + p.length ≤ (u ++ w).length := by simpa using hi
      exact (isClean_iff.mp huw) p hp (isInfix_iff_exists_slice.mpr ⟨i, hi', hslice⟩)

private theorem take_set_eq_of_ge {s : List A} {m j : ℕ} (h : m ≤ j) (b : A) :
    (s.set j b).take m = s.take m := by
  refine List.ext_getElem (by simp) (fun t ht₁ ht₂ ↦ ?_)
  have ht : t < m := by
    have := Nat.lt_of_lt_of_le ht₁ (List.length_take_le m _)
    exact this
  have hne : j ≠ t := by omega
  simp [hne]

/-- Fundamental locality theorem: if every forbidden word in `M` has length at most `m`, `c :: u`
and `u ++ w` are clean, and `2 * m ≤ u.length + 2`, then the integer difference
`NCN(c :: (u ++ w)) - NCN(u ++ w)` is independent of `w` and equals `NCN(c :: u) - NCN(u)`. -/
theorem cleanNeighborCount_cons_sub_const [Fintype A] [DecidableEq A]
    {M : Finset (List A)} {m : ℕ} (hm : ∀ p ∈ M, p.length ≤ m)
    {c : A} {u w : List A} (hcu : IsClean M (c :: u)) (huw : IsClean M (u ++ w))
    (h2m : 2 * m ≤ u.length + 2) :
    (cleanNeighborCount M (c :: (u ++ w)) : ℤ) - (cleanNeighborCount M (u ++ w) : ℤ) =
      (cleanNeighborCount M (c :: u) : ℤ) - (cleanNeighborCount M u : ℤ) := by
  have hmu : m ≤ u.length + 1 := by omega
  have hu : IsClean M u := hcu.of_isSuffix (List.suffix_cons c u)
  rw [cleanNeighborCount_eq_sum, cleanNeighborCount_eq_sum,
    cleanNeighborCount_eq_sum, cleanNeighborCount_eq_sum]
  let f : List A → ℕ → ℕ := fun s i ↦
    if h : i < s.length then
      (Finset.univ.filter (fun b : A ↦ b ≠ s[i] ∧ IsClean M (s.set i b))).card
    else 0
  have hsum_eq : ∀ s : List A,
      (∑ i : Fin s.length,
        (Finset.univ.filter (fun b : A ↦ b ≠ s[i] ∧ IsClean M (s.set i b))).card) =
        ∑ i ∈ Finset.range s.length, f s i := by
    intro s
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ f s i) s.length]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    simp [f, i.2]
  have hsum_cons : ∀ s : List A,
      (∑ i : Fin (c :: s).length,
        (Finset.univ.filter (fun b : A ↦ b ≠ (c :: s)[i] ∧ IsClean M ((c :: s).set i b))).card) =
        (Finset.univ.filter (fun b : A ↦ b ≠ c ∧ IsClean M (b :: s))).card +
        ∑ i ∈ Finset.range s.length, f (c :: s) (i + 1) := by
    intro s
    rw [hsum_eq (c :: s), List.length_cons, Finset.sum_range_succ', add_comm]
    simp only [f, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
      List.set_cons_zero]
    rfl
  rw [hsum_cons (u ++ w), hsum_eq (u ++ w), hsum_cons u, hsum_eq u]
  -- Position 0 matches between `c :: (u ++ w)` and `c :: u`
  have hpos0 : (Finset.univ.filter (fun b : A ↦ b ≠ c ∧ IsClean M (b :: (u ++ w)))).card =
      (Finset.univ.filter (fun b : A ↦ b ≠ c ∧ IsClean M (b :: u))).card := by
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right (fun _ ↦ ?_)
    rw [isClean_cons_iff hm b (u ++ w), isClean_cons_iff hm b u]
    have htake : (b :: (u ++ w)).take m = (b :: u).take m := by
      cases m with
      | zero => rfl
      | succ m' =>
        have hm' : m' ≤ u.length := by omega
        simp [List.take_append_of_le_length hm']
    rw [htake]
    exact ⟨fun h ↦ ⟨hu, h.2⟩, fun h ↦ ⟨huw, h.2⟩⟩
  -- For any `i ≥ m - 1` (in `u ++ w`), `f (c :: (u ++ w)) (i + 1) = f (u ++ w) i`
  have hcancel_uw : ∀ i < (u ++ w).length, m - 1 ≤ i →
      f (c :: (u ++ w)) (i + 1) = f (u ++ w) i := by
    intro i hi him
    have hi' : i + 1 < (c :: (u ++ w)).length := by simpa using hi
    simp only [f, hi, hi', ↓reduceDIte]
    congr 1
    ext b
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, List.getElem_cons_succ, List.set_cons_succ]
    refine and_congr_right (fun _ ↦ ?_)
    rw [isClean_cons_iff hm c ((u ++ w).set i b)]
    have htake : (c :: (u ++ w).set i b).take m = (c :: u).take m := by
      cases m with
      | zero => rfl
      | succ m' =>
        have hm'i : m' ≤ i := by omega
        have hm'u : m' ≤ u.length := by omega
        simp [take_set_eq_of_ge hm'i, List.take_append_of_le_length hm'u]
    rw [htake]
    exact ⟨And.left, fun h ↦ ⟨h, hcu.take m⟩⟩
  -- Same cancellation for `u`
  have hcancel_u : ∀ i < u.length, m - 1 ≤ i → f (c :: u) (i + 1) = f u i := by
    intro i hi him
    have hi' : i + 1 < (c :: u).length := by simpa using hi
    simp only [f, hi, hi', ↓reduceDIte]
    congr 1
    ext b
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, List.getElem_cons_succ, List.set_cons_succ]
    refine and_congr_right (fun _ ↦ ?_)
    rw [isClean_cons_iff hm c (u.set i b)]
    have htake : (c :: u.set i b).take m = (c :: u).take m := by
      cases m with
      | zero => rfl
      | succ m' =>
        have hm'i : m' ≤ i := by omega
        simp [take_set_eq_of_ge hm'i]
    rw [htake]
    exact ⟨And.left, fun h ↦ ⟨h, hcu.take m⟩⟩
  -- For `i < m - 1`, terms for `u ++ w` and `c :: (u ++ w)` match those for `u` and `c :: u`
  have hmatch_low : ∀ i < m - 1,
      f (u ++ w) i = f u i ∧ f (c :: (u ++ w)) (i + 1) = f (c :: u) (i + 1) := by
    intro i him
    have hiu : i < u.length := by omega
    have hiuw : i < (u ++ w).length := by rw [List.length_append]; omega
    have him_bound : i + m ≤ u.length := by omega
    have hget : (u ++ w)[i]'hiuw = u[i]'hiu := List.getElem_append_left hiu
    have h1 : f (u ++ w) i = f u i := by
      simp only [f, hiuw, hiu, ↓reduceDIte, hget]
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right (fun _ ↦ isClean_append_set_iff hm huw hiu him_bound b)
    have h2 : f (c :: (u ++ w)) (i + 1) = f (c :: u) (i + 1) := by
      have hiuw' : i + 1 < (c :: (u ++ w)).length := by simpa using hiuw
      have hiu' : i + 1 < (c :: u).length := by simpa using hiu
      simp only [f, hiuw', hiu', ↓reduceDIte]
      congr 1
      ext b
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, List.getElem_cons_succ, List.set_cons_succ, hget]
      refine and_congr_right (fun _ ↦ ?_)
      rw [isClean_cons_iff hm c ((u ++ w).set i b), isClean_cons_iff hm c (u.set i b),
        isClean_append_set_iff hm huw hiu him_bound b]
      have htake : (c :: (u ++ w).set i b).take m = (c :: u.set i b).take m := by
        cases m with
        | zero => rfl
        | succ m' =>
          have hm' : m' ≤ (u.set i b).length := by rw [List.length_set]; omega
          have hset : (u ++ w).set i b = u.set i b ++ w := by simp [hiu]
          rw [hset]
          simp [List.take_append_of_le_length hm']
      rw [htake]
    exact ⟨h1, h2⟩
  -- Combine sums in `ℤ`
  push_cast
  rw [hpos0]
  have hdiff_eq : ∀ n (g₁ g₂ : ℕ → ℕ),
      (∑ i ∈ Finset.range n, (g₁ i : ℤ)) - (∑ i ∈ Finset.range n, (g₂ i : ℤ)) =
        ∑ i ∈ Finset.range n, ((g₁ i : ℤ) - (g₂ i : ℤ)) := fun n g₁ g₂ ↦
    (Finset.sum_sub_distrib _ _).symm
  have htrunc : ∀ (n : ℕ) (h1 : List A) (h2 : List A) (g₁ g₂ : ℕ → ℕ),
      m - 1 ≤ n →
      (∀ i < n, m - 1 ≤ i → g₁ i = g₂ i) →
      (∑ i ∈ Finset.range n, ((g₁ i : ℤ) - (g₂ i : ℤ))) =
        ∑ i ∈ Finset.range (m - 1), ((g₁ i : ℤ) - (g₂ i : ℤ)) := by
    intro n _ _ g₁ g₂ hle hcan
    rw [← Finset.sum_subset (Finset.range_mono hle)]
    intro i hi hnot
    have hilt : i < n := Finset.mem_range.mp hi
    have hge : m - 1 ≤ i := Nat.le_of_not_lt (by simpa using hnot)
    rw [hcan i hilt hge, sub_self]
  have hle_u : m - 1 ≤ u.length := by omega
  have hle_uw : m - 1 ≤ (u ++ w).length := by rw [List.length_append]; omega
  have hsum1 :
      (∑ i ∈ Finset.range (u ++ w).length, (f (c :: (u ++ w)) (i + 1) : ℤ)) -
        (∑ i ∈ Finset.range (u ++ w).length, (f (u ++ w) i : ℤ)) =
      ∑ i ∈ Finset.range (m - 1), ((f (c :: (u ++ w)) (i + 1) : ℤ) - (f (u ++ w) i : ℤ)) := by
    rw [hdiff_eq]
    exact htrunc (u ++ w).length (c :: (u ++ w)) (u ++ w)
      (fun i ↦ f (c :: (u ++ w)) (i + 1)) (fun i ↦ f (u ++ w) i) hle_uw hcancel_uw
  have hsum2 :
      (∑ i ∈ Finset.range u.length, (f (c :: u) (i + 1) : ℤ)) -
        (∑ i ∈ Finset.range u.length, (f u i : ℤ)) =
      ∑ i ∈ Finset.range (m - 1), ((f (c :: u) (i + 1) : ℤ) - (f u i : ℤ)) := by
    rw [hdiff_eq]
    exact htrunc u.length (c :: u) u
      (fun i ↦ f (c :: u) (i + 1)) (fun i ↦ f u i) hle_u hcancel_u
  have hlow_sum :
      (∑ i ∈ Finset.range (m - 1), ((f (c :: (u ++ w)) (i + 1) : ℤ) - (f (u ++ w) i : ℤ))) =
      ∑ i ∈ Finset.range (m - 1), ((f (c :: u) (i + 1) : ℤ) - (f u i : ℤ)) := by
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    obtain ⟨h1, h2⟩ := hmatch_low i (Finset.mem_range.mp hi)
    rw [h1, h2]
  linarith

/-- The constant integer clean-neighbor difference `α(v, a) = NCN(v a) - NCN(v.tail ++ [a])`. -/
def alphaDiff [Fintype A] [DecidableEq A] (M : Finset (List A)) (v : List A) (a : A) : ℤ :=
  (cleanNeighborCount M (v ++ [a]) : ℤ) - (cleanNeighborCount M (v.tail ++ [a]) : ℤ)

theorem alphaDiff_def [Fintype A] [DecidableEq A] (M : Finset (List A)) (v : List A) (a : A) :
    alphaDiff M v a =
      (cleanNeighborCount M (v ++ [a]) : ℤ) - (cleanNeighborCount M (v.tail ++ [a]) : ℤ) := by
  rfl

/-- Prefix-form statement of constancy of `α(v, a)`: for any nonempty word `v` of length `k`
satisfying `2 * maxForbiddenLen M ≤ k + 2`, any letter `a` such that `v ++ [a]` is clean, and any
suffix `w` such that `v ++ [a] ++ w` is clean,
`NCN(v ++ [a] ++ w) - NCN(v.tail ++ [a] ++ w) = alphaDiff M v a`. -/
theorem cleanNeighborCount_prefix_sub [Fintype A] [DecidableEq A]
    (M : Finset (List A)) {v : List A} (hv : v ≠ [])
    (hk : 2 * maxForbiddenLen M ≤ v.length + 2)
    (a : A) (hva : IsClean M (v ++ [a])) (w : List A) (hvaw : IsClean M (v ++ [a] ++ w)) :
    (cleanNeighborCount M (v ++ [a] ++ w) : ℤ) -
        (cleanNeighborCount M (v.tail ++ [a] ++ w) : ℤ) =
      alphaDiff M v a := by
  cases v with
  | nil => exact absurd rfl hv
  | cons c v' =>
    have h2m : 2 * maxForbiddenLen M ≤ (v' ++ [a]).length + 2 := by
      simp only [List.length_append, List.length_singleton]
      simpa using hk
    have hcu : IsClean M (c :: (v' ++ [a])) := by simpa using hva
    have huw : IsClean M ((v' ++ [a]) ++ w) := by
      have h1 : IsClean M (c :: ((v' ++ [a]) ++ w)) := by simpa [List.append_assoc] using hvaw
      exact h1.of_isSuffix (List.suffix_cons c _)
    have h := cleanNeighborCount_cons_sub_const (fun p hp ↦ length_le_maxForbiddenLen hp)
      hcu huw h2m
    simpa [alphaDiff, List.append_assoc] using h

end Locality

/-! ### Exact prefix decompositions of clean word sets -/

section Decompositions

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Decomposition of clean words of length `n ≥ k` into disjoint length-`k` prefix classes
(`main.tex:191`). -/
theorem cleanWordsOfLength_eq_biUnion_prefix (M : Finset (List A)) {k n : ℕ} (hkn : k ≤ n) :
    cleanWordsOfLength M n =
      (cleanWordsOfLength M k).biUnion (fun v ↦ cleanWordsWithPrefix M v n) := by
  ext w
  simp only [mem_cleanWordsOfLength, Finset.mem_biUnion, mem_cleanWordsWithPrefix]
  constructor
  · rintro ⟨hlen, hcl⟩
    refine ⟨w.take k, ⟨by rw [List.length_take, Nat.min_eq_left (hlen ▸ hkn)], hcl.take k⟩,
      hlen, hcl, List.take_prefix k w⟩
  · rintro ⟨_, _, hlen, hcl, _⟩
    exact ⟨hlen, hcl⟩

/-- Distinct length-`k` prefixes yield pairwise disjoint prefix classes. -/
theorem cleanWordsWithPrefix_pairwiseDisjoint (M : Finset (List A)) (k n : ℕ) :
    ((cleanWordsOfLength M k : Set (List A)).PairwiseDisjoint
      (fun v ↦ cleanWordsWithPrefix M v n)) := by
  intro v₁ hv₁ v₂ hv₂ hne
  change Disjoint (cleanWordsWithPrefix M v₁ n) (cleanWordsWithPrefix M v₂ n)
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  have h1 := (mem_cleanWordsWithPrefix.mp hw₁).2.2
  have h2 := (mem_cleanWordsWithPrefix.mp hw₂).2.2
  have hl1 : v₁.length = k := (mem_cleanWordsOfLength.mp hv₁).1
  have hl2 : v₂.length = k := (mem_cleanWordsOfLength.mp hv₂).1
  have ht1 : w.take k = v₁ := by
    obtain ⟨t, rfl⟩ := h1
    rw [List.take_append_of_le_length (le_of_eq hl1.symm), ← hl1, List.take_length]
  have ht2 : w.take k = v₂ := by
    obtain ⟨t, rfl⟩ := h2
    rw [List.take_append_of_le_length (le_of_eq hl2.symm), ← hl2, List.take_length]
  exact hne (ht1.symm.trans ht2)

/-- For `n < v.length`, there are no clean words of length `n` starting with `v`. -/
theorem cleanWordsWithPrefix_eq_empty_of_lt (M : Finset (List A)) {v : List A} {n : ℕ}
    (h : n < v.length) :
    cleanWordsWithPrefix M v n = ∅ := by
  ext w
  simp only [mem_cleanWordsWithPrefix, Finset.notMem_empty, iff_false, not_and]
  rintro rfl _ hpre
  exact absurd (hpre.length_le) (not_le_of_gt h)

/-- At length `n = v.length`, the prefix class of a clean word `v` is the singleton `{v}` (the base
term omitted from `main.tex:196`). -/
theorem cleanWordsWithPrefix_eq_self (M : Finset (List A)) {v : List A} (hv : IsClean M v) :
    cleanWordsWithPrefix M v v.length = {v} := by
  ext w
  simp only [mem_cleanWordsWithPrefix, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, _, ⟨t, rfl⟩⟩
    have ht : t = [] :=
      List.eq_nil_of_length_eq_zero (by simp only [List.length_append] at hlen; omega)
    simp [ht]
  · intro hw
    subst hw
    exact ⟨rfl, hv, List.prefix_refl _⟩

/-- For `n > v.length`, the prefix class of `v` decomposes as the disjoint union over all
clean one-letter extensions `v ++ [a]`. -/
theorem cleanWordsWithPrefix_step_biUnion (M : Finset (List A)) (v : List A) {n : ℕ}
    (hvn : v.length < n) :
    cleanWordsWithPrefix M v n =
      (Finset.univ.filter (fun a : A ↦ IsClean M (v ++ [a]))).biUnion
        (fun a ↦ cleanWordsWithPrefix M (v ++ [a]) n) := by
  ext w
  simp only [mem_cleanWordsWithPrefix, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨hlen, hcl, ⟨t, rfl⟩⟩
    cases t with
    | nil =>
      simp only [List.append_nil] at hlen
      omega
    | cons a t' =>
      have hpre : v ++ [a] <+: v ++ a :: t' := ⟨t', by simp [List.append_assoc]⟩
      exact ⟨a, hcl.of_isPrefix hpre, hlen, hcl, hpre⟩
  · rintro ⟨a, _, hlen, hcl, hpre⟩
    exact ⟨hlen, hcl, (List.prefix_append v [a]).trans hpre⟩

/-- Distinct next letters yield pairwise disjoint extension prefix classes. -/
theorem cleanWordsWithPrefix_step_pairwiseDisjoint (M : Finset (List A)) (v : List A) (n : ℕ) :
    ((Finset.univ.filter (fun a : A ↦ IsClean M (v ++ [a])) : Set A).PairwiseDisjoint
      (fun a ↦ cleanWordsWithPrefix M (v ++ [a]) n)) := by
  intro a₁ _ a₂ _ hne
  change Disjoint (cleanWordsWithPrefix M (v ++ [a₁]) n) (cleanWordsWithPrefix M (v ++ [a₂]) n)
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨t₁, h1⟩ := (mem_cleanWordsWithPrefix.mp hw₁).2.2
  obtain ⟨t₂, h2⟩ := (mem_cleanWordsWithPrefix.mp hw₂).2.2
  have heq : (v ++ [a₁]) ++ t₁ = (v ++ [a₂]) ++ t₂ := h1.trans h2.symm
  rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at heq
  exact hne (List.cons.inj heq).1

/-- When `v` is nonempty, `maxForbiddenLen M ≤ v.length + 1`, and `v ++ [a]` is clean, prepending
`v.head` gives an exact image bijection from `cleanWordsWithPrefix M (v.tail ++ [a]) n` onto
`cleanWordsWithPrefix M (v ++ [a]) (n + 1)`. -/
theorem cleanWordsWithPrefix_cons_image (M : Finset (List A)) {v : List A} (hv : v ≠ [])
    (hmv : maxForbiddenLen M ≤ v.length + 1) (a : A) (hva : IsClean M (v ++ [a])) (n : ℕ) :
    (cleanWordsWithPrefix M (v.tail ++ [a]) n).image (fun w ↦ v.head hv :: w) =
      cleanWordsWithPrefix M (v ++ [a]) (n + 1) := by
  cases v with
  | nil => exact absurd rfl hv
  | cons c v' =>
    ext u
    simp only [Finset.mem_image, mem_cleanWordsWithPrefix, List.head_cons, List.tail_cons]
    constructor
    · rintro ⟨w, ⟨hlen, hcl, ⟨t, rfl⟩⟩, rfl⟩
      have hcu : IsClean M (c :: (v' ++ [a])) := by simpa using hva
      have hmu : maxForbiddenLen M ≤ (v' ++ [a]).length + 1 := by
        simpa using hmv
      refine ⟨by simpa using hlen, ?_, ⟨t, by simp [List.append_assoc]⟩⟩
      exact (isClean_cons_append_iff (fun p hp ↦ length_le_maxForbiddenLen hp) hcu hmu t).mpr hcl
    · rintro ⟨hlen, hcl, ⟨t, rfl⟩⟩
      refine ⟨(v' ++ [a]) ++ t, ?_, by simp [List.append_assoc]⟩
      have hlen' : ((v' ++ [a]) ++ t).length = n := by
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      refine ⟨hlen', ?_, List.prefix_append _ _⟩
      exact hcl.of_isSuffix (by simp [List.append_assoc])

end Decompositions

/-! ### Cycle weight nonnegativity -/

section CycleNonnegativity

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Prepending a directed walk of valid clean transitions to any clean word starting with its
endpoint yields a clean word whose `NCN` increases by the sum of `alphaDiff` along the walk. -/
private theorem prepending_cycle_step {M : Finset (List A)} {k : ℕ}
    (hk1 : 1 ≤ k) (h2m : 2 * maxForbiddenLen M ≤ k + 2)
    {v : List A} (hvlen : v.length = k) (a : A) (hva : IsClean M (v ++ [a]))
    {u : List A} (hucl : IsClean M u) (hupre : v.tail ++ [a] <+: u) :
    let hvne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
    let u' := v.head hvne :: u
    IsClean M u' ∧ v <+: u' ∧
      (cleanNeighborCount M u' : ℤ) = (cleanNeighborCount M u : ℤ) + alphaDiff M v a := by
  intro hvne u'
  obtain ⟨w, rfl⟩ := hupre
  cases v with
  | nil => exact absurd rfl hvne
  | cons c v' =>
    have hcu : IsClean M (c :: (v' ++ [a])) := by simpa using hva
    have hmu : maxForbiddenLen M ≤ (v' ++ [a]).length + 1 := by
      simp only [List.length_cons] at hvlen
      simp only [List.length_append, List.length_singleton]
      omega
    have hu'cl : IsClean M (c :: ((v' ++ [a]) ++ w)) :=
      (isClean_cons_append_iff (fun p hp ↦ length_le_maxForbiddenLen hp) hcu hmu w).mpr hucl
    have hpre : c :: v' <+: c :: ((v' ++ [a]) ++ w) := ⟨a :: w, by simp [List.append_assoc]⟩
    have hdiff := cleanNeighborCount_prefix_sub M (List.cons_ne_nil c v')
      (by simpa [hvlen] using h2m) a hva w (by simpa [List.append_assoc] using hu'cl)
    refine ⟨by simpa [u'] using hu'cl, hpre, ?_⟩
    have hdiff' : (cleanNeighborCount M (c :: ((v' ++ [a]) ++ w)) : ℤ) -
        (cleanNeighborCount M ((v' ++ [a]) ++ w) : ℤ) = alphaDiff M (c :: v') a := by
      simpa [List.append_assoc] using hdiff
    dsimp only [u', List.head_cons, List.tail_cons]
    linarith

/-- For any directed cycle `v₀ → v₁ → ⋯ → v_{L-1} → v₀` (`L ≥ 1`) in the transition graph of
clean words of length `k ≥ max 1 (2 * maxForbiddenLen M - 2)`, the cumulative `alphaDiff` sum
around the cycle is nonnegative. -/
theorem cycle_alphaDiff_sum_nonneg (M : Finset (List A)) {k L : ℕ}
    (hk1 : 1 ≤ k) (h2m : 2 * maxForbiddenLen M ≤ k + 2) (hL : 0 < L)
    (v : Fin L → List A) (a : Fin L → A)
    (hlen : ∀ i, (v i).length = k)
    (hclean : ∀ i, IsClean M (v i ++ [a i]))
    (hstep : ∀ i : Fin L,
      v ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩ = (v i).tail ++ [a i]) :
    0 ≤ ∑ i : Fin L, alphaDiff M (v i) (a i) := by
  let Δ : ℤ := ∑ i : Fin L, alphaDiff M (v i) (a i)
  have hwalk : ∀ m : ℕ, (hm : m ≤ L) → ∀ u : List A,
      IsClean M u → v ⟨m % L, Nat.mod_lt _ hL⟩ <+: u →
      ∃ u' : List A, IsClean M u' ∧ v ⟨0, hL⟩ <+: u' ∧
        (cleanNeighborCount M u' : ℤ) =
          (cleanNeighborCount M u : ℤ) +
            ∑ j ∈ Finset.range m,
              if hj : j < L then alphaDiff M (v ⟨j, hj⟩) (a ⟨j, hj⟩) else 0 := by
    intro m
    induction m with
    | zero =>
      intro _ u hucl hpre
      exact ⟨u, hucl, by simpa using hpre, by simp⟩
    | succ m ih =>
      intro hm u hucl hpre
      have hmL : m < L := Nat.lt_of_succ_le hm
      have hpre' : (v ⟨m, hmL⟩).tail ++ [a ⟨m, hmL⟩] <+: u := by
        rw [← hstep ⟨m, hmL⟩]
        exact hpre
      have hvne : v ⟨m, hmL⟩ ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; omega)
      obtain ⟨hu1cl, hu1pre, hu1ncn⟩ :=
        prepending_cycle_step hk1 h2m (hlen ⟨m, hmL⟩) (a ⟨m, hmL⟩) (hclean ⟨m, hmL⟩) hucl hpre'
      have hmod : m % L = m := Nat.mod_eq_of_lt hmL
      have hu1pre' : v ⟨m % L, Nat.mod_lt _ hL⟩ <+: ((v ⟨m, hmL⟩).head hvne :: u) := by
        convert hu1pre using 2
        exact Fin.ext hmod
      obtain ⟨u', hu'cl, hu'pre, hu'ncn⟩ :=
        ih (Nat.le_of_succ_le hm) ((v ⟨m, hmL⟩).head hvne :: u) hu1cl hu1pre'
      refine ⟨u', hu'cl, hu'pre, ?_⟩
      rw [hu'ncn, hu1ncn, Finset.sum_range_succ]
      simp only [hmL, ↓reduceDIte]
      ring
  have hone : ∀ u : List A, IsClean M u → v ⟨0, hL⟩ <+: u →
      ∃ u' : List A, IsClean M u' ∧ v ⟨0, hL⟩ <+: u' ∧
        (cleanNeighborCount M u' : ℤ) = (cleanNeighborCount M u : ℤ) + Δ := by
    intro u hucl hpre
    have hpre' : v ⟨L % L, Nat.mod_lt _ hL⟩ <+: u := by
      convert hpre using 2
      exact Fin.ext (Nat.mod_self L)
    obtain ⟨u', hu'cl, hu'pre, hu'ncn⟩ := hwalk L le_rfl u hucl hpre'
    refine ⟨u', hu'cl, hu'pre, ?_⟩
    rw [hu'ncn]
    congr 1
    dsimp only [Δ]
    rw [← Fin.sum_univ_eq_sum_range
      (fun j ↦ if hj : j < L then alphaDiff M (v ⟨j, hj⟩) (a ⟨j, hj⟩) else 0) L]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    simp [i.2]
  have hiter : ∀ r : ℕ, ∃ u : List A, IsClean M u ∧ v ⟨0, hL⟩ <+: u ∧
      (cleanNeighborCount M u : ℤ) =
        (cleanNeighborCount M (v ⟨0, hL⟩) : ℤ) + (r : ℤ) * Δ := by
    intro r
    induction r with
    | zero =>
      have hv0cl : IsClean M (v ⟨0, hL⟩) :=
        (hclean ⟨0, hL⟩).of_isPrefix (List.prefix_append _ _)
      exact ⟨v ⟨0, hL⟩, hv0cl, List.prefix_refl _, by simp⟩
    | succ r ih =>
      obtain ⟨u, hucl, hupre, huncn⟩ := ih
      obtain ⟨u', hu'cl, hu'pre, hu'ncn⟩ := hone u hucl hupre
      refine ⟨u', hu'cl, hu'pre, ?_⟩
      rw [hu'ncn, huncn]
      push_cast
      ring
  by_contra hneg
  push Not at hneg
  have hle : Δ ≤ -1 := by omega
  obtain ⟨u, _, _, huncn⟩ := hiter (cleanNeighborCount M (v ⟨0, hL⟩) + 1)
  have hnonneg : (0 : ℤ) ≤ (cleanNeighborCount M u : ℤ) := Nat.cast_nonneg _
  push_cast at huncn
  nlinarith

end CycleNonnegativity

end Papers.arxiv_2304_11253
