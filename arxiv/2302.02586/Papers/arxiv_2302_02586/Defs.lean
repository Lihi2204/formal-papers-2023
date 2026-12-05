module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideo Bannai, Mitsuru Funakoshi, Kazuhiro
   Kurita, Yuto Nakashima, Kazuhisa Seto, Takeaki Uno, "Optimal LZ-End Parsing is Hard",
   arXiv:2302.02586, https://arxiv.org/abs/2302.02586. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Sublists

/-!
# Core Definitions for LZ-End Parsing and `OptLE`

This module defines LZ-End-like parsings, greedy LZ-End parsing (`Definition 1` of
`arXiv:2302.02586`), optimal LZ-End parsing size `z_end`, greedy LZ-End parsing size `z_e`,
non-overlapping LZ77 parsing size `z_no`, and the decision problem `OptLE` (`Problem 2`).

## Main definitions

* `Papers.arxiv_2302_02586.IsLZEndParsing`: valid LZ-End-like parsing of a string.
* `Papers.arxiv_2302_02586.IsGreedyLZEndParsing`: greedy LZ-End parsing (`Definition 1`).
* `Papers.arxiv_2302_02586.greedyLZEnd`: computable greedy LZ-End parser.
* `Papers.arxiv_2302_02586.greedyLZEndSize`: number of phrases `z_e` in the greedy parsing.
* `Papers.arxiv_2302_02586.optLZEndSize`: minimum number of phrases `z_end` in an LZ-End parsing.
* `Papers.arxiv_2302_02586.IsLZ77NoParsing`, `Papers.arxiv_2302_02586.lz77NoSize`:
  non-overlapping LZ77 parsing and its minimum phrase count `z_no`.
* `Papers.arxiv_2302_02586.OptLEInstance`, `Papers.arxiv_2302_02586.encOptLEInstance`,
  `Papers.arxiv_2302_02586.OptLE`: the decision problem `OptLE` (`Problem 2`) and its encoding.

## Main results

* `Papers.arxiv_2302_02586.isGreedyLZEndParsing_greedyLZEnd` and
  `Papers.arxiv_2302_02586.IsGreedyLZEndParsing.eq_greedyLZEnd`: existence and uniqueness of
  the greedy LZ-End parsing.
* `Papers.arxiv_2302_02586.lz77NoSize_le_optLZEndSize` and
  `Papers.arxiv_2302_02586.optLZEndSize_le_greedyLZEndSize`: the hierarchy
  `z_no(w) ≤ z_end(w) ≤ z_e(w)`.
* `Papers.arxiv_2302_02586.IsLZEndParsing.split_at_unique`: decomposition of an LZ-End parsing
  across a symbol occurring uniquely in the string.
* `Papers.arxiv_2302_02586.greedyLZEndSize_fig1Word` and
  `Papers.arxiv_2302_02586.optLZEndSize_fig1Word_le`: verification of the Figure 1 example
  `aacbbbbaababbabbba` (`z_e = 12`, `z_end ≤ 11`).
-/

public section

namespace Papers.arxiv_2302_02586

open Turing.MultiTapeTM

section ListHelpers

variable {α : Type*}

/-- Any prefix `u` of `v` equals `v.take u.length`. -/
theorem isPrefix_eq_take {u v : List α} (h : u <+: v) : u = v.take u.length := by
  rcases h with ⟨t, rfl⟩
  simp

/-- If `m ≤ n`, then `l.take m` is a prefix of `l.take n`. -/
theorem take_isPrefix_take_of_le (l : List α) {m n : ℕ} (h : m ≤ n) :
    l.take m <+: l.take n := by
  refine ⟨(l.take n).drop m, ?_⟩
  have h1 : (l.take n).take m = l.take m := by
    rw [List.take_take, Nat.min_eq_left h]
  rw [← h1]
  exact List.take_append_drop m (l.take n)

/-- Flattening `w.map ([·])` recovers `w`. -/
theorem flatten_map_singleton (w : List α) : (w.map fun c => [c]).flatten = w := by
  induction w with
  | nil => rfl
  | cons a rest ih => simp [ih]

end ListHelpers

section ParsingDefs

variable {α : Type*}

/-- Position `i` is the leftmost occurrence of `w[i]` in `w`. -/
@[expose] def IsLeftmostOcc (w : List α) (i : ℕ) : Prop :=
  ∃ hi : i < w.length, ∀ (j : ℕ) (hj : j < i), w[j]'(Nat.lt_trans hj hi) ≠ w[i]

/-- Decidable check for whether position `i` is the leftmost occurrence of its symbol in `w`. -/
def isLeftmostOccBool [DecidableEq α] (w : List α) (i : ℕ) : Bool :=
  if h : i < w.length then !(w.take i).contains w[i] else false

/-- `IsLeftmostOcc w i` holds iff `i < w.length` and `w[i]` does not appear in `w.take i`. -/
theorem isLeftmostOcc_iff_not_mem_take {w : List α} {i : ℕ} :
    IsLeftmostOcc w i ↔ ∃ hi : i < w.length, w[i] ∉ w.take i := by
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨hi, fun hmem => ?_⟩
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨j, hj, hEq⟩ := hmem
    have hj_lt : j < i := by
      simp only [List.length_take] at hj
      omega
    have hget : (w.take i)[j] = w[j]'(Nat.lt_trans hj_lt hi) := List.getElem_take
    exact h j hj_lt (hget.symm.trans hEq)
  · rintro ⟨hi, hnot⟩
    refine ⟨hi, fun j hj hEq => hnot ?_⟩
    rw [List.mem_iff_getElem]
    have hj_take : j < (w.take i).length := by
      simp only [List.length_take]
      omega
    exact ⟨j, hj_take, by rw [List.getElem_take]; exact hEq⟩

/-- `isLeftmostOccBool` decides `IsLeftmostOcc`. -/
theorem isLeftmostOccBool_eq_true_iff [DecidableEq α] {w : List α} {i : ℕ} :
    isLeftmostOccBool w i = true ↔ IsLeftmostOcc w i := by
  rw [isLeftmostOccBool, isLeftmostOcc_iff_not_mem_take]
  split_ifs with hi
  · simp [hi]
  · simp [hi]

/-- A single phrase `qs[i]` satisfies the LZ-End phrase condition relative to earlier phrases
`qs.take i`: either it is a singleton `[c]` whose symbol does not occur in `(qs.take i).flatten`,
or it is a suffix of `(qs.take (j + 1)).flatten` for some earlier phrase index `j < i`. -/
@[expose] def IsLZEndPhraseAt (qs : List (List α)) (i : Fin qs.length) : Prop :=
  (∃ c, qs[i] = [c] ∧ c ∉ (qs.take i.1).flatten) ∨
    ∃ j : Fin qs.length, j.1 < i.1 ∧ qs[i] <:+ (qs.take (j.1 + 1)).flatten

/-- An LZ-End-like parsing of `w`: a sequence `qs = [q₁, …, q_m]` of nonempty phrases
concatenating to `w` where every phrase satisfies `IsLZEndPhraseAt`. -/
@[expose] def IsLZEndParsing (w : List α) (qs : List (List α)) : Prop :=
  qs.flatten = w ∧ (∀ q ∈ qs, q ≠ []) ∧ ∀ i : Fin qs.length, IsLZEndPhraseAt qs i

/-- Characterization of `IsLZEndParsing`. -/
theorem isLZEndParsing_iff {w : List α} {qs : List (List α)} :
    IsLZEndParsing w qs ↔
      qs.flatten = w ∧ (∀ q ∈ qs, q ≠ []) ∧ ∀ i : Fin qs.length, IsLZEndPhraseAt qs i :=
  Iff.rfl

/-- The empty parsing `[]` is an LZ-End parsing of the empty string `[]`. -/
theorem isLZEndParsing_nil : IsLZEndParsing ([] : List α) [] :=
  ⟨rfl, by simp, fun i => Fin.elim0 i⟩

/-- Any LZ-End parsing of the empty string is empty. -/
theorem IsLZEndParsing.eq_nil {qs : List (List α)} (h : IsLZEndParsing [] qs) : qs = [] := by
  cases qs with
  | nil => rfl
  | cons q rest =>
    have hne : q ≠ [] := h.2.1 q List.mem_cons_self
    have hflat : q ++ rest.flatten = [] := h.1
    exact absurd (List.append_eq_nil_iff.mp hflat).1 hne

/-- Any LZ-End parsing of a nonempty string has positive length. -/
theorem IsLZEndParsing.length_pos {w : List α} {qs : List (List α)}
    (h : IsLZEndParsing w qs) (hw : w ≠ []) : 0 < qs.length := by
  cases qs with
  | nil => exact absurd h.1.symm hw
  | cons _ _ => exact Nat.succ_pos _

/-- In an LZ-End parsing, every phrase is nonempty. -/
theorem IsLZEndParsing.getElem_ne_nil {w : List α} {qs : List (List α)}
    (h : IsLZEndParsing w qs) {i : ℕ} (hi : i < qs.length) : qs[i] ≠ [] :=
  h.2.1 qs[i] (List.getElem_mem hi)

/-- The trivial singleton parsing `w.map ([·])` is always a valid LZ-End parsing of `w`. -/
theorem isLZEndParsing_singleton_map (w : List α) : IsLZEndParsing w (w.map ([·])) := by
  classical
  refine ⟨flatten_map_singleton w, ?_, ?_⟩
  · intro q hq
    rw [List.mem_map] at hq
    obtain ⟨c, _, rfl⟩ := hq
    simp
  · intro i
    have hi : i.1 < w.length := by simpa using i.2
    have hqi : (w.map ([·]))[i] = [w[i.1]'hi] := by simp
    have htake : ((w.map ([·])).take i.1).flatten = w.take i.1 := by
      rw [← List.map_take]
      exact flatten_map_singleton (w.take i.1)
    by_cases hmem : w[i.1]'hi ∈ w.take i.1
    · right
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨j, hj, hEq⟩ := hmem
      have hj_lt : j < i.1 := by
        simp only [List.length_take] at hj
        omega
      have hj_len : j < (w.map ([·])).length := by
        simp only [List.length_map]
        omega
      refine ⟨⟨j, hj_len⟩, hj_lt, ?_⟩
      rw [hqi, ← List.map_take, flatten_map_singleton]
      have htake_j : w.take (j + 1) = w.take j ++ [w[j]'(Nat.lt_trans hj_lt hi)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (Nat.lt_trans hj_lt hi)]
        simp
      rw [htake_j]
      have hget : (w.take i.1)[j] = w[j]'(Nat.lt_trans hj_lt hi) := List.getElem_take
      rw [← hEq, hget]
      exact List.suffix_append _ _
    · left
      exact ⟨w[i.1]'hi, hqi, by rwa [htake]⟩

/-- Every string admits at least one LZ-End parsing. -/
theorem exists_isLZEndParsing (w : List α) : ∃ qs, IsLZEndParsing w qs :=
  ⟨w.map ([·]), isLZEndParsing_singleton_map w⟩

/-- Taking a prefix of an LZ-End parsing yields an LZ-End parsing of its flattened prefix. -/
theorem IsLZEndParsing.take {w : List α} {qs : List (List α)}
    (h : IsLZEndParsing w qs) (k : ℕ) : IsLZEndParsing (qs.take k).flatten (qs.take k) := by
  refine ⟨rfl, fun q hq => h.2.1 q (List.mem_of_mem_take hq), fun i => ?_⟩
  have hlen_take : (qs.take k).length = min k qs.length := List.length_take
  have hi_min : i.1 < min k qs.length := hlen_take ▸ i.2
  have hi_k : i.1 < k := Nat.lt_of_lt_of_le hi_min (Nat.min_le_left _ _)
  have hi_len : i.1 < qs.length := Nat.lt_of_lt_of_le hi_min (Nat.min_le_right _ _)
  have hget : (qs.take k)[i] = qs[i.1]'hi_len := List.getElem_take
  have htake_eq : ((qs.take k).take i.1) = qs.take i.1 := by
    rw [List.take_take, Nat.min_eq_left hi_k.le]
  rcases h.2.2 ⟨i.1, hi_len⟩ with ⟨c, hc, hnot⟩ | ⟨j, hj_lt, hsuf⟩
  · left
    exact ⟨c, hget.trans hc, by rwa [htake_eq]⟩
  · right
    have hj_lt_i : j.1 < i.1 := hj_lt
    have hj_take : j.1 < (qs.take k).length := by
      rw [hlen_take]
      omega
    refine ⟨⟨j.1, hj_take⟩, hj_lt_i, ?_⟩
    have htake_j : (qs.take k).take (j.1 + 1) = qs.take (j.1 + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [hget, htake_j]
    exact hsuf

/-- Appending a valid next phrase preserves `IsLZEndParsing`. -/
theorem IsLZEndParsing.concat {w q : List α} {qs : List (List α)}
    (h : IsLZEndParsing w qs) (hq_ne : q ≠ [])
    (hvalid : (∃ c, q = [c] ∧ c ∉ w) ∨ ∃ j : Fin qs.length, q <:+ (qs.take (j.1 + 1)).flatten) :
    IsLZEndParsing (w ++ q) (qs ++ [q]) := by
  refine ⟨by simp [h.1], ?_, ?_⟩
  · intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h.2.1 x hx
    · exact hq_ne
  · intro i
    have hlen_app : (qs ++ [q]).length = qs.length + 1 := by simp
    have hi_le : i.1 < qs.length + 1 := hlen_app ▸ i.2
    by_cases hi : i.1 < qs.length
    · have hget : (qs ++ [q])[i] = qs[i.1]'hi := List.getElem_append_left hi
      have htake : (qs ++ [q]).take i.1 = qs.take i.1 := List.take_append_of_le_length hi.le
      rcases h.2.2 ⟨i.1, hi⟩ with ⟨c, hc, hnot⟩ | ⟨j, hj_lt, hsuf⟩
      · left
        exact ⟨c, hget.trans hc, by rwa [htake]⟩
      · right
        have hj_len : j.1 < (qs ++ [q]).length := by rw [hlen_app]; omega
        have htake_j : (qs ++ [q]).take (j.1 + 1) = qs.take (j.1 + 1) :=
          List.take_append_of_le_length (by omega)
        exact ⟨⟨j.1, hj_len⟩, hj_lt, by rwa [hget, htake_j]⟩
    · have hi_eq : i.1 = qs.length := by omega
      have hget : (qs ++ [q])[i] = q := by simp [hi_eq]
      have htake : (qs ++ [q]).take i.1 = qs := by simp [hi_eq]
      rcases hvalid with ⟨c, hc, hnot⟩ | ⟨j, hsuf⟩
      · left
        exact ⟨c, hget.trans hc, by rwa [htake, h.1]⟩
      · right
        have hj_len : j.1 < (qs ++ [q]).length := by rw [hlen_app]; omega
        have htake_j : (qs ++ [q]).take (j.1 + 1) = qs.take (j.1 + 1) :=
          List.take_append_of_le_length j.2
        exact ⟨⟨j.1, hj_len⟩, by change j.1 < i.1; omega, by rwa [hget, htake_j]⟩

/-- Any phrase of length `≥ 2` in an LZ-End parsing must have a previous phrase-end source. -/
theorem IsLZEndParsing.exists_source_of_length_gt_one {w : List α} {qs : List (List α)}
    (h : IsLZEndParsing w qs) {i : Fin qs.length} (hlen : 1 < qs[i].length) :
    ∃ j : Fin qs.length, j.1 < i.1 ∧ qs[i] <:+ (qs.take (j.1 + 1)).flatten := by
  rcases h.2.2 i with ⟨c, hc, _⟩ | hsrc
  · rw [hc] at hlen
    simp at hlen
  · exact hsrc

/-- Every phrase of length `≥ 2` in an LZ-End parsing is an infix of `(qs.take i).flatten`. -/
theorem IsLZEndParsing.isInfix_of_length_gt_one {w : List α} {qs : List (List α)}
    (h : IsLZEndParsing w qs) {i : Fin qs.length} (hlen : 1 < qs[i].length) :
    qs[i] <:+: (qs.take i.1).flatten := by
  obtain ⟨j, hj, hsuf⟩ := h.exists_source_of_length_gt_one hlen
  have hpre : (qs.take (j.1 + 1)).flatten <+: (qs.take i.1).flatten :=
    List.IsPrefix.flatten (take_isPrefix_take_of_le qs hj)
  exact hsuf.isInfix.trans hpre.isInfix

/-- If a symbol `c` appears in `qs[i]` and does not appear in `(qs.take i).flatten`, then
`qs[i] = [c]`. -/
theorem IsLZEndParsing.eq_singleton_of_mem_of_not_mem_take {w : List α} {qs : List (List α)}
    (h : IsLZEndParsing w qs) {i : Fin qs.length} {c : α}
    (hc : c ∈ qs[i]) (hnot : c ∉ (qs.take i.1).flatten) :
    qs[i] = [c] := by
  rcases h.2.2 i with ⟨c', hc', _⟩ | ⟨j, hj, hsuf⟩
  · rw [hc'] at hc
    simp only [List.mem_singleton] at hc
    rw [hc', hc]
  · exfalso
    have hpre : (qs.take (j.1 + 1)).flatten <+: (qs.take i.1).flatten :=
      List.IsPrefix.flatten (take_isPrefix_take_of_le qs hj)
    exact hnot (hpre.subset (hsuf.subset hc))

/-- Splitting a list of phrases at a symbol `sep` that occurs uniquely in `w = u ++ [sep] ++ v`:
the unique occurrence of `sep` must be a singleton phrase `[sep]`, splitting `qs` cleanly into
a prefix parsing `qs₁` of `u`, the singleton `[sep]`, and a suffix list `qs₂` of `v`. -/
theorem IsLZEndParsing.split_at_unique {u v : List α} {sep : α} {qs : List (List α)}
    (h : IsLZEndParsing (u ++ [sep] ++ v) qs) (hu : sep ∉ u) (hv : sep ∉ v) :
    ∃ qs₁ qs₂, qs = qs₁ ++ [sep] :: qs₂ ∧ qs₁.flatten = u ∧ qs₂.flatten = v ∧
      IsLZEndParsing u qs₁ := by
  have hsep_mem : sep ∈ qs.flatten := by
    rw [h.1]
    simp
  rw [List.mem_flatten] at hsep_mem
  obtain ⟨q, hq_mem, hsep_q⟩ := hsep_mem
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq_mem
  have hsplit : qs = qs.take i ++ qs[i] :: qs.drop (i + 1) := by
    have h1 := List.take_append_drop i qs
    have h2 : qs.drop i = qs[i] :: qs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1
    exact h1.symm
  have hflat : (qs.take i).flatten ++ qs[i] ++ (qs.drop (i + 1)).flatten = u ++ [sep] ++ v := by
    have h1 := h.1
    rw [hsplit] at h1
    simpa only [List.flatten_append, List.flatten_cons, List.append_assoc] using h1
  have hnot_take : sep ∉ (qs.take i).flatten := by
    intro hmem
    have hlen_lt : (qs.take i).flatten.length < (u ++ [sep]).length := by
      by_contra hge
      push Not at hge
      have hlen_u : u.length + 1 ≤ (qs.take i).flatten.length := by simpa using hge
      have htake_u : ((qs.take i).flatten ++ qs[i] ++ (qs.drop (i + 1)).flatten).drop
          (u.length + 1) = v := by
        rw [hflat]
        have hlu : (u ++ [sep]).length = u.length + 1 := by simp
        rw [← hlu, List.drop_left]
      have hsep_in_drop : sep ∈
          ((qs.take i).flatten ++ qs[i] ++ (qs.drop (i + 1)).flatten).drop (u.length + 1) := by
        rw [List.append_assoc, List.drop_append_of_le_length hlen_u]
        exact List.mem_append_right _ (List.mem_append_left _ hsep_q)
      rw [htake_u] at hsep_in_drop
      exact hv hsep_in_drop
    have hpref : (qs.take i).flatten <+: u := by
      have hlen_le : (qs.take i).flatten.length ≤ u.length := by
        simp only [List.length_append, List.length_singleton] at hlen_lt
        omega
      have htake_eq := congrArg (List.take (qs.take i).flatten.length) hflat
      rw [List.append_assoc, List.take_left] at htake_eq
      rw [List.append_assoc, List.take_append_of_le_length hlen_le] at htake_eq
      rw [htake_eq]
      exact List.take_prefix _ _
    exact hu (hpref.subset hmem)
  have hqi_eq : qs[i] = [sep] :=
    h.eq_singleton_of_mem_of_not_mem_take (i := ⟨i, hi⟩) hsep_q hnot_take
  rw [hqi_eq] at hsplit hflat
  have hlen_u : (qs.take i).flatten.length = u.length := by
    by_contra hne
    set k := (qs.take i).flatten.length
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l => l[k]?) hflat
      have hL : ((qs.take i).flatten ++ [sep] ++ (qs.drop (i + 1)).flatten)[k]? = some sep := by
        rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
        simp
      have hR : (u ++ [sep] ++ v)[k]? = some (u[k]'hlt) := by
        rw [List.append_assoc, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
      rw [hL, hR] at hget
      have hEq : sep = u[k]'hlt := Option.some.inj hget
      exact hu (hEq ▸ List.getElem_mem hlt)
    · have hget := congrArg (fun l => l[u.length]?) hflat
      have hL : ((qs.take i).flatten ++ [sep] ++ (qs.drop (i + 1)).flatten)[u.length]? =
          some ((qs.take i).flatten[u.length]'hgt) := by
        rw [List.append_assoc, List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt]
      have hR : (u ++ [sep] ++ v)[u.length]? = some sep := by
        rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
        simp
      rw [hL, hR] at hget
      have hEq : (qs.take i).flatten[u.length]'hgt = sep := Option.some.inj hget
      exact hnot_take (hEq ▸ List.getElem_mem hgt)
  have htake_u : (qs.take i).flatten = u := by
    have := congrArg (List.take u.length) hflat
    rw [List.append_assoc, List.append_assoc, ← hlen_u, List.take_left, hlen_u,
      List.take_left] at this
    exact this
  have hdrop_v : (qs.drop (i + 1)).flatten = v := by
    rw [htake_u, List.append_assoc, List.append_assoc] at hflat
    have h1 := List.append_cancel_left hflat
    exact List.append_cancel_left h1
  refine ⟨qs.take i, qs.drop (i + 1), hsplit, htake_u, hdrop_v, ?_⟩
  simpa [htake_u] using h.take i

/-- Optimal LZ-End parsing size `z_end(w)`: minimum number of phrases in any LZ-End parsing
of `w`. -/
noncomputable def optLZEndSize (w : List α) : ℕ := by
  classical
  exact Nat.find (⟨w.length, w.map ([·]), isLZEndParsing_singleton_map w, by simp⟩ :
    ∃ n, ∃ qs, IsLZEndParsing w qs ∧ qs.length = n)

/-- Every valid LZ-End parsing has at least `optLZEndSize w` phrases. -/
theorem optLZEndSize_le_of_isLZEndParsing {w : List α} {qs : List (List α)}
    (h : IsLZEndParsing w qs) : optLZEndSize w ≤ qs.length := by
  classical
  exact Nat.find_min' _ ⟨qs, h, rfl⟩

/-- There exists an optimal LZ-End parsing attaining `optLZEndSize w`. -/
theorem exists_isLZEndParsing_optLZEndSize (w : List α) :
    ∃ qs, IsLZEndParsing w qs ∧ qs.length = optLZEndSize w := by
  classical
  exact Nat.find_spec (⟨w.length, w.map ([·]), isLZEndParsing_singleton_map w, by simp⟩ :
    ∃ n, ∃ qs, IsLZEndParsing w qs ∧ qs.length = n)

/-- `optLZEndSize w ≤ k` iff `w` has an LZ-End parsing of size at most `k`. -/
theorem optLZEndSize_le_iff {w : List α} {k : ℕ} :
    optLZEndSize w ≤ k ↔ ∃ qs, IsLZEndParsing w qs ∧ qs.length ≤ k := by
  constructor
  · intro hk
    obtain ⟨qs, hqs, hlen⟩ := exists_isLZEndParsing_optLZEndSize w
    exact ⟨qs, hqs, hlen.le.trans hk⟩
  · rintro ⟨qs, hqs, hlen⟩
    exact (optLZEndSize_le_of_isLZEndParsing hqs).trans hlen

/-- The empty string has optimal LZ-End size `0`. -/
@[simp]
theorem optLZEndSize_nil : optLZEndSize ([] : List α) = 0 :=
  Nat.eq_zero_of_le_zero (optLZEndSize_le_of_isLZEndParsing isLZEndParsing_nil)

/-- Every nonempty string has positive optimal LZ-End size. -/
theorem optLZEndSize_pos_of_ne_nil {w : List α} (hw : w ≠ []) : 0 < optLZEndSize w := by
  obtain ⟨qs, hqs, hlen⟩ := exists_isLZEndParsing_optLZEndSize w
  rw [← hlen]
  exact hqs.length_pos hw

/-- Optimal LZ-End size is at most the string length. -/
theorem optLZEndSize_le_length (w : List α) : optLZEndSize w ≤ w.length := by
  simpa using optLZEndSize_le_of_isLZEndParsing (isLZEndParsing_singleton_map w)

/-! ### Greedy LZ-End Parsing (`Definition 1`) -/

/-- A greedy LZ-End parsing (`Definition 1` of `arXiv:2302.02586`): an LZ-End parsing in which
every phrase is as long as possible among prefixes of the remaining suffix that occur as a suffix
of some earlier phrase-end prefix `q₁ ⋯ q_j` (`j < i`). -/
@[expose] def IsGreedyLZEndParsing (w : List α) (qs : List (List α)) : Prop :=
  IsLZEndParsing w qs ∧
    ∀ i : Fin qs.length, ∀ j : Fin qs.length, j.1 < i.1 → ∀ u : List α,
      u <+: (qs.drop i.1).flatten → u <:+ (qs.take (j.1 + 1)).flatten →
        u.length ≤ qs[i].length

/-- The greedy LZ-End parsing of `w` is unique. -/
theorem IsGreedyLZEndParsing.unique {w : List α} {qs₁ qs₂ : List (List α)}
    (h₁ : IsGreedyLZEndParsing w qs₁) (h₂ : IsGreedyLZEndParsing w qs₂) :
    qs₁ = qs₂ := by
  suffices hstep : ∀ k, qs₁.take k = qs₂.take k by
    have := hstep (max qs₁.length qs₂.length)
    rwa [List.take_of_length_le (le_max_left _ _),
      List.take_of_length_le (le_max_right _ _)] at this
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hrem : (qs₁.drop k).flatten = (qs₂.drop k).flatten := by
      have h1 : (qs₁.take k).flatten ++ (qs₁.drop k).flatten = w := by
        rw [← List.flatten_append, List.take_append_drop, h₁.1.1]
      have h2 : (qs₂.take k).flatten ++ (qs₂.drop k).flatten = w := by
        rw [← List.flatten_append, List.take_append_drop, h₂.1.1]
      rw [ih] at h1
      exact List.append_cancel_left (h1.trans h2.symm)
    by_cases hk₁ : k < qs₁.length
    · by_cases hk₂ : k < qs₂.length
      · have hq₁_pre : qs₁[k] <+: (qs₂.drop k).flatten := by
          rw [← hrem, List.drop_eq_getElem_cons hk₁, List.flatten_cons]
          exact List.prefix_append _ _
        have hq₂_pre : qs₂[k] <+: (qs₁.drop k).flatten := by
          rw [hrem, List.drop_eq_getElem_cons hk₂, List.flatten_cons]
          exact List.prefix_append _ _
        have hle₁ : qs₁[k].length ≤ qs₂[k].length := by
          rcases h₁.1.2.2 ⟨k, hk₁⟩ with ⟨c, hc, _⟩ | ⟨j, hj, hsuf⟩
          · change qs₁[k] = [c] at hc
            rw [hc]
            have hne := h₂.1.getElem_ne_nil hk₂
            exact Nat.pos_of_ne_zero (List.length_pos_iff.mpr hne).ne'
          · have hj_lt : j.1 < k := hj
            have htake_j : qs₁.take (j.1 + 1) = qs₂.take (j.1 + 1) := by
              have hcongr := congrArg (List.take (j.1 + 1)) ih
              rw [List.take_take, List.take_take, Nat.min_eq_left hj_lt] at hcongr
              exact hcongr
            rw [htake_j] at hsuf
            exact h₂.2 ⟨k, hk₂⟩ ⟨j.1, Nat.lt_trans hj_lt hk₂⟩ hj_lt qs₁[k] hq₁_pre hsuf
        have hle₂ : qs₂[k].length ≤ qs₁[k].length := by
          rcases h₂.1.2.2 ⟨k, hk₂⟩ with ⟨c, hc, _⟩ | ⟨j, hj, hsuf⟩
          · change qs₂[k] = [c] at hc
            rw [hc]
            have hne := h₁.1.getElem_ne_nil hk₁
            exact Nat.pos_of_ne_zero (List.length_pos_iff.mpr hne).ne'
          · have hj_lt : j.1 < k := hj
            have htake_j : qs₂.take (j.1 + 1) = qs₁.take (j.1 + 1) := by
              have hcongr := congrArg (List.take (j.1 + 1)) ih.symm
              rw [List.take_take, List.take_take, Nat.min_eq_left hj_lt] at hcongr
              exact hcongr
            rw [htake_j] at hsuf
            exact h₁.2 ⟨k, hk₁⟩ ⟨j.1, Nat.lt_trans hj_lt hk₁⟩ hj_lt qs₂[k] hq₂_pre hsuf
        have hlen_eq : qs₁[k].length = qs₂[k].length := le_antisymm hle₁ hle₂
        have hq_eq : qs₁[k] = qs₂[k] := by
          have h1 := isPrefix_eq_take hq₁_pre
          have h2 : qs₂[k] = (qs₂.drop k).flatten.take qs₂[k].length := by
            rw [List.drop_eq_getElem_cons hk₂, List.flatten_cons, List.take_left]
          rw [h1, hlen_eq, ← h2]
        rw [List.take_add_one, List.take_add_one,
          List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂, ih, hq_eq]
      · exfalso
        have hdrop2 : qs₂.drop k = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hk₂)
        rw [hdrop2, List.flatten_nil, List.drop_eq_getElem_cons hk₁, List.flatten_cons] at hrem
        exact h₁.1.getElem_ne_nil hk₁ (List.append_eq_nil_iff.mp hrem).1
    · by_cases hk₂ : k < qs₂.length
      · exfalso
        have hdrop1 : qs₁.drop k = [] := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hk₁)
        rw [hdrop1, List.flatten_nil, List.drop_eq_getElem_cons hk₂, List.flatten_cons] at hrem
        exact h₂.1.getElem_ne_nil hk₂ (List.append_eq_nil_iff.mp hrem.symm).1
      · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at ih
        exact ih

section GreedyComputable

variable [DecidableEq α]

/-- Helper testing whether `u` is a suffix of `(prev.take (j + 1)).flatten` for some
`j < prev.length`. -/
def hasPrevSource (prev : List (List α)) (u : List α) : Bool :=
  (List.range prev.length).any fun j => decide (u <:+ (prev.take (j + 1)).flatten)

theorem hasPrevSource_eq_true_iff {prev : List (List α)} {u : List α} :
    hasPrevSource prev u = true ↔
      ∃ j : Fin prev.length, u <:+ (prev.take (j.1 + 1)).flatten := by
  simp only [hasPrevSource, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, h⟩, fun ⟨j, h⟩ => ⟨j.1, j.2, h⟩⟩

/-- Candidate list of zero-based offsets `t < rem.length` whose prefix `rem.take (t + 1)` has a
source in `prev`. -/
private def greedyCands (prev : List (List α)) (rem : List α) : List ℕ :=
  (List.range rem.length).filter fun t => hasPrevSource prev (rem.take (t + 1))

/-- Length of the next greedy LZ-End phrase given prior phrases `prev` and remaining suffix `rem`:
the largest `L` with `1 ≤ L ≤ rem.length` such that `rem.take L` has a source in `prev`, or `1`
if no nonempty prefix has a source (and `0` if `rem = []`). -/
def greedyPhraseLen (prev : List (List α)) (rem : List α) : ℕ :=
  if rem = [] then 0
  else
    match (greedyCands prev rem).getLast? with
    | some t => t + 1
    | none => 1

theorem greedyPhraseLen_pos {prev : List (List α)} {rem : List α} (hrem : rem ≠ []) :
    0 < greedyPhraseLen prev rem := by
  unfold greedyPhraseLen
  rw [ite_eq_right_iff.mpr (fun h => absurd h hrem)]
  cases (greedyCands prev rem).getLast? <;> simp

theorem greedyPhraseLen_le_length (prev : List (List α)) (rem : List α) :
    greedyPhraseLen prev rem ≤ rem.length := by
  unfold greedyPhraseLen
  split_ifs with hrem
  · exact Nat.zero_le _
  · cases hlast : (greedyCands prev rem).getLast? with
    | none => exact List.length_pos_iff.mpr hrem
    | some t =>
      have ht_mem : t ∈ greedyCands prev rem := List.mem_of_getLast? hlast
      have ht_lt : t < rem.length := List.mem_range.mp (List.mem_filter.mp ht_mem).1
      dsimp only
      omega

private theorem mem_list_le_getLast_of_sorted {l : List ℕ} (hnd : l.Pairwise (· < ·))
    {x y : ℕ} (hx : x ∈ l) (hlast : l.getLast? = some y) : x ≤ y := by
  induction l generalizing x y with
  | nil => simp at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      simp only [List.mem_singleton] at hx
      omega
    | cons b tail =>
      have hlast' : (b :: tail).getLast? = some y := by simpa using hlast
      have hpair_tail : (b :: tail).Pairwise (· < ·) := (List.pairwise_cons.mp hnd).2
      rcases List.mem_cons.mp hx with rfl | hx_tail
      · have hy_mem : y ∈ b :: tail := List.mem_of_getLast? hlast'
        exact Nat.le_of_lt ((List.pairwise_cons.mp hnd).1 y hy_mem)
      · exact ih hpair_tail hx_tail hlast'

/-- Every prefix of `rem` with a source in `prev` has length at most `greedyPhraseLen prev rem`. -/
theorem length_le_greedyPhraseLen {prev : List (List α)} {rem u : List α}
    (hu_pre : u <+: rem) (hsrc : ∃ j : Fin prev.length, u <:+ (prev.take (j.1 + 1)).flatten) :
    u.length ≤ greedyPhraseLen prev rem := by
  by_cases hu : u = []
  · simp [hu]
  · have hrem : rem ≠ [] := fun h => hu (by rw [h] at hu_pre; exact List.prefix_nil.mp hu_pre)
    have hulen : 0 < u.length := List.length_pos_iff.mpr hu
    have hule : u.length ≤ rem.length := hu_pre.length_le
    have hmem : u.length - 1 ∈ greedyCands prev rem := by
      rw [greedyCands, List.mem_filter, List.mem_range, hasPrevSource_eq_true_iff]
      refine ⟨by omega, ?_⟩
      have htake_u : rem.take (u.length - 1 + 1) = u := by
        rw [Nat.sub_add_cancel hulen]
        exact (isPrefix_eq_take hu_pre).symm
      rw [htake_u]
      exact hsrc
    have hcands_ne : greedyCands prev rem ≠ [] := List.ne_nil_of_mem hmem
    have hne_none : (greedyCands prev rem).getLast? ≠ none := by
      rw [ne_eq, List.getLast?_eq_none_iff]
      exact hcands_ne
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne_none
    have hsorted : (greedyCands prev rem).Pairwise (· < ·) :=
      List.Pairwise.filter _ List.pairwise_lt_range
    have hle : u.length - 1 ≤ y := mem_list_le_getLast_of_sorted hsorted hmem hy
    unfold greedyPhraseLen
    rw [ite_eq_right_iff.mpr (fun h => absurd h hrem), hy]
    dsimp only
    omega

/-- When `rem ≠ []`, the greedy phrase `rem.take (greedyPhraseLen prev rem)` satisfies the
LZ-End phrase condition relative to `prev` (provided `prev` is already a valid LZ-End parsing). -/
theorem greedyPhrase_valid {prev : List (List α)} {rem : List α}
    (hprev : IsLZEndParsing prev.flatten prev) (hrem : rem ≠ []) :
    (∃ c, rem.take (greedyPhraseLen prev rem) = [c] ∧ c ∉ prev.flatten) ∨
      ∃ j : Fin prev.length,
        rem.take (greedyPhraseLen prev rem) <:+ (prev.take (j.1 + 1)).flatten := by
  cases hlast : (greedyCands prev rem).getLast? with
  | some t =>
    right
    have ht_mem : t ∈ greedyCands prev rem := List.mem_of_getLast? hlast
    have hsrc := hasPrevSource_eq_true_iff.mp (List.mem_filter.mp ht_mem).2
    have hlen : greedyPhraseLen prev rem = t + 1 := by
      unfold greedyPhraseLen
      rw [ite_eq_right_iff.mpr (fun h => absurd h hrem), hlast]
    rw [hlen]
    exact hsrc
  | none =>
    left
    have hcands_nil : greedyCands prev rem = [] := List.getLast?_eq_none_iff.mp hlast
    have hrem_pos : 0 < rem.length := List.length_pos_iff.mpr hrem
    have hlen : greedyPhraseLen prev rem = 1 := by
      unfold greedyPhraseLen
      rw [ite_eq_right_iff.mpr (fun h => absurd h hrem), hlast]
    refine ⟨rem[0]'hrem_pos, ?_, ?_⟩
    · rw [hlen]
      cases rem with
      | nil => exact absurd rfl hrem
      | cons a rest => rfl
    · intro hmem
      have hex : ∃ j : ℕ, ∃ hj : j < prev.length, rem[0]'hrem_pos ∈ prev[j] := by
        rw [List.mem_flatten] at hmem
        obtain ⟨q, hq, hc⟩ := hmem
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
        exact ⟨j, hj, hc⟩
      let j₀ := Nat.find hex
      have hj₀_spec : ∃ hj : j₀ < prev.length, rem[0]'hrem_pos ∈ prev[j₀] := Nat.find_spec hex
      obtain ⟨hj₀_lt, hc_in_j₀⟩ := hj₀_spec
      have hnot_before : rem[0]'hrem_pos ∉ (prev.take j₀).flatten := by
        intro hbefore
        rw [List.mem_flatten] at hbefore
        obtain ⟨q, hq, hc⟩ := hbefore
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
        have hk_lt : k < j₀ := by
          rw [List.length_take] at hk
          omega
        have hk_len : k < prev.length := Nat.lt_trans hk_lt hj₀_lt
        have hget : (prev.take j₀)[k] = prev[k]'hk_len := List.getElem_take
        exact Nat.find_min hex hk_lt ⟨hk_len, hget ▸ hc⟩
      have hsing : prev[j₀] = [rem[0]'hrem_pos] :=
        hprev.eq_singleton_of_mem_of_not_mem_take (i := ⟨j₀, hj₀_lt⟩) hc_in_j₀ hnot_before
      have hsuf : rem.take 1 <:+ (prev.take (j₀ + 1)).flatten := by
        have hrem1 : rem.take 1 = [rem[0]'hrem_pos] := by
          cases rem with
          | nil => exact absurd rfl hrem
          | cons a rest => rfl
        rw [hrem1, List.take_add_one, List.getElem?_eq_getElem hj₀_lt, Option.toList_some,
          List.flatten_append, List.flatten_singleton, hsing]
        exact List.suffix_append _ _
      have h0_mem : 0 ∈ greedyCands prev rem := by
        rw [greedyCands, List.mem_filter, List.mem_range, hasPrevSource_eq_true_iff]
        exact ⟨hrem_pos, ⟨j₀, hj₀_lt⟩, hsuf⟩
      rw [hcands_nil] at h0_mem
      simp at h0_mem

/-- Recursive worker for the greedy LZ-End parser. -/
def greedyLZEndAux (prev : List (List α)) (rem : List α) : List (List α) :=
  match rem with
  | [] => prev
  | a :: rest =>
    let L := greedyPhraseLen prev (a :: rest)
    greedyLZEndAux (prev ++ [(a :: rest).take L]) ((a :: rest).drop L)
termination_by rem.length
decreasing_by
  have hpos : 0 < greedyPhraseLen prev (a :: rest) := greedyPhraseLen_pos (List.cons_ne_nil a rest)
  simp only [List.length_drop, List.length_cons]
  omega

/-- The computable greedy LZ-End parsing `LZEnd(w)` (`Definition 1`). -/
def greedyLZEnd (w : List α) : List (List α) :=
  greedyLZEndAux [] w

private theorem isGreedyLZEndParsing_greedyLZEndAux (prev : List (List α)) (rem : List α)
    (hprev : IsLZEndParsing prev.flatten prev)
    (hmax : ∀ i : Fin prev.length, ∀ j : Fin prev.length, j.1 < i.1 → ∀ u : List α,
      u <+: (prev.drop i.1).flatten ++ rem → u <:+ (prev.take (j.1 + 1)).flatten →
        u.length ≤ prev[i].length) :
    IsGreedyLZEndParsing (prev.flatten ++ rem) (greedyLZEndAux prev rem) := by
  induction hn : rem.length using Nat.strong_induction_on generalizing prev rem with
  | ind n ih =>
    unfold greedyLZEndAux
    cases rem with
    | nil =>
      refine ⟨by simpa using hprev, ?_⟩
      intro i j hj u hu hsuf
      exact hmax i j hj u (by simpa using hu) hsuf
    | cons a rest =>
      set rem' := a :: rest
      have hrem : rem' ≠ [] := List.cons_ne_nil a rest
      set L := greedyPhraseLen prev rem'
      have hL_pos : 0 < L := greedyPhraseLen_pos hrem
      have hL_le : L ≤ rem'.length := greedyPhraseLen_le_length prev rem'
      have htake_ne : rem'.take L ≠ [] := by
        intro h
        have := congrArg List.length h
        simp only [List.length_take, List.length_nil] at this
        omega
      have hvalid := greedyPhrase_valid hprev hrem
      have hprev' : IsLZEndParsing (prev ++ [rem'.take L]).flatten (prev ++ [rem'.take L]) := by
        simpa [List.flatten_append] using hprev.concat htake_ne hvalid
      have hflat' : (prev ++ [rem'.take L]).flatten ++ rem'.drop L = prev.flatten ++ rem' := by
        rw [List.flatten_append, List.flatten_singleton, List.append_assoc, List.take_append_drop]
      have hmax' : ∀ i : Fin (prev ++ [rem'.take L]).length,
          ∀ j : Fin (prev ++ [rem'.take L]).length, j.1 < i.1 → ∀ u : List α,
            u <+: ((prev ++ [rem'.take L]).drop i.1).flatten ++ rem'.drop L →
            u <:+ ((prev ++ [rem'.take L]).take (j.1 + 1)).flatten →
              u.length ≤ (prev ++ [rem'.take L])[i].length := by
        intro i j hj u hu hsuf
        by_cases hi : i.1 < prev.length
        · have hj_lt : j.1 < prev.length := Nat.lt_trans hj hi
          have hget : (prev ++ [rem'.take L])[i] = prev[i.1]'hi := List.getElem_append_left hi
          have htake_j : (prev ++ [rem'.take L]).take (j.1 + 1) = prev.take (j.1 + 1) :=
            List.take_append_of_le_length (by omega)
          have hdrop_i : ((prev ++ [rem'.take L]).drop i.1).flatten ++ rem'.drop L =
              (prev.drop i.1).flatten ++ rem' := by
            rw [List.drop_append_of_le_length hi.le, List.flatten_append, List.flatten_singleton,
              List.append_assoc, List.take_append_drop]
          rw [hget]
          rw [hdrop_i] at hu
          rw [htake_j] at hsuf
          exact hmax ⟨i.1, hi⟩ ⟨j.1, hj_lt⟩ hj u hu hsuf
        · have hi_eq : i.1 = prev.length := by
            have := i.2
            simp only [List.length_append, List.length_singleton] at this
            omega
          have hj_lt : j.1 < prev.length := by omega
          have hget : (prev ++ [rem'.take L])[i] = rem'.take L := by simp [hi_eq]
          have htake_j : (prev ++ [rem'.take L]).take (j.1 + 1) = prev.take (j.1 + 1) :=
            List.take_append_of_le_length (by omega)
          have hdrop_i : ((prev ++ [rem'.take L]).drop i.1).flatten ++ rem'.drop L = rem' := by
            simp [hi_eq, List.take_append_drop]
          rw [hget, List.length_take, Nat.min_eq_left hL_le]
          rw [hdrop_i] at hu
          rw [htake_j] at hsuf
          exact length_le_greedyPhraseLen hu ⟨⟨j.1, hj_lt⟩, hsuf⟩
      have hdrop_lt : (rem'.drop L).length < n := by
        rw [← hn, List.length_drop]
        omega
      change IsGreedyLZEndParsing (prev.flatten ++ rem')
        (greedyLZEndAux (prev ++ [rem'.take L]) (rem'.drop L))
      rw [← hflat']
      exact ih (rem'.drop L).length hdrop_lt (prev ++ [rem'.take L]) (rem'.drop L) hprev' hmax' rfl

/-- `greedyLZEnd w` is a valid greedy LZ-End parsing of `w`. -/
theorem isGreedyLZEndParsing_greedyLZEnd (w : List α) :
    IsGreedyLZEndParsing w (greedyLZEnd w) := by
  simpa [greedyLZEnd] using isGreedyLZEndParsing_greedyLZEndAux [] w isLZEndParsing_nil
    (fun i => Fin.elim0 i)

/-- Every greedy LZ-End parsing of `w` equals `greedyLZEnd w`. -/
theorem IsGreedyLZEndParsing.eq_greedyLZEnd {w : List α} {qs : List (List α)}
    (h : IsGreedyLZEndParsing w qs) : qs = greedyLZEnd w :=
  h.unique (isGreedyLZEndParsing_greedyLZEnd w)

/-- The greedy LZ-End parsing of `w` is in particular an LZ-End parsing. -/
theorem isLZEndParsing_greedyLZEnd (w : List α) : IsLZEndParsing w (greedyLZEnd w) :=
  (isGreedyLZEndParsing_greedyLZEnd w).1

/-- Size `z_e(w)` of the greedy LZ-End parsing of `w`. -/
@[expose] def greedyLZEndSize (w : List α) : ℕ :=
  (greedyLZEnd w).length

/-- `greedyLZEndSize w` equals `(greedyLZEnd w).length`. -/
theorem greedyLZEndSize_eq_length (w : List α) : greedyLZEndSize w = (greedyLZEnd w).length := rfl

/-- The optimal LZ-End size never exceeds the greedy LZ-End size (`z_end(w) ≤ z_e(w)`). -/
theorem optLZEndSize_le_greedyLZEndSize (w : List α) :
    optLZEndSize w ≤ greedyLZEndSize w :=
  optLZEndSize_le_of_isLZEndParsing (isLZEndParsing_greedyLZEnd w)

end GreedyComputable

/-! ### Non-Overlapping LZ77 Parsing (`z_no`) -/

/-- A non-overlapping LZ77 parsing of `w`: each phrase is either a leftmost-occurrence singleton
or a substring (infix) of the already parsed prefix `(qs.take i).flatten`. -/
@[expose] def IsLZ77NoParsing (w : List α) (qs : List (List α)) : Prop :=
  qs.flatten = w ∧ (∀ q ∈ qs, q ≠ []) ∧
    ∀ i : Fin qs.length,
      (∃ c, qs[i] = [c] ∧ c ∉ (qs.take i.1).flatten) ∨ qs[i] <:+: (qs.take i.1).flatten

/-- Every LZ-End parsing is a non-overlapping LZ77 parsing. -/
theorem IsLZEndParsing.isLZ77NoParsing {w : List α} {qs : List (List α)}
    (h : IsLZEndParsing w qs) : IsLZ77NoParsing w qs := by
  refine ⟨h.1, h.2.1, fun i => ?_⟩
  rcases h.2.2 i with hsing | ⟨j, hj, hsuf⟩
  · exact Or.inl hsing
  · right
    have hpre : (qs.take (j.1 + 1)).flatten <+: (qs.take i.1).flatten :=
      List.IsPrefix.flatten (take_isPrefix_take_of_le qs hj)
    exact hsuf.isInfix.trans hpre.isInfix

/-- Minimum size `z_no(w)` of a non-overlapping LZ77 parsing of `w`. -/
noncomputable def lz77NoSize (w : List α) : ℕ := by
  classical
  exact Nat.find (⟨w.length, w.map ([·]), (isLZEndParsing_singleton_map w).isLZ77NoParsing,
    by simp⟩ : ∃ n, ∃ qs, IsLZ77NoParsing w qs ∧ qs.length = n)

/-- Every non-overlapping LZ77 parsing has at least `lz77NoSize w` phrases. -/
theorem lz77NoSize_le_of_isLZ77NoParsing {w : List α} {qs : List (List α)}
    (h : IsLZ77NoParsing w qs) : lz77NoSize w ≤ qs.length := by
  classical
  exact Nat.find_min' _ ⟨qs, h, rfl⟩

/-- There exists a non-overlapping LZ77 parsing attaining `lz77NoSize w`. -/
theorem exists_isLZ77NoParsing_lz77NoSize (w : List α) :
    ∃ qs, IsLZ77NoParsing w qs ∧ qs.length = lz77NoSize w := by
  classical
  exact Nat.find_spec (⟨w.length, w.map ([·]), (isLZEndParsing_singleton_map w).isLZ77NoParsing,
    by simp⟩ : ∃ n, ∃ qs, IsLZ77NoParsing w qs ∧ qs.length = n)

/-- Non-overlapping LZ77 size is at most optimal LZ-End size (`z_no(w) ≤ z_end(w)`). -/
theorem lz77NoSize_le_optLZEndSize (w : List α) : lz77NoSize w ≤ optLZEndSize w := by
  obtain ⟨qs, hqs, hlen⟩ := exists_isLZEndParsing_optLZEndSize w
  rw [← hlen]
  exact lz77NoSize_le_of_isLZ77NoParsing hqs.isLZ77NoParsing

/-- Non-overlapping LZ77 size is at most greedy LZ-End size (`z_no(w) ≤ z_e(w)`). -/
theorem lz77NoSize_le_greedyLZEndSize [DecidableEq α] (w : List α) :
    lz77NoSize w ≤ greedyLZEndSize w :=
  (lz77NoSize_le_optLZEndSize w).trans (optLZEndSize_le_greedyLZEndSize w)

/-- Every nonempty string has positive `lz77NoSize`. -/
theorem lz77NoSize_pos_of_ne_nil {w : List α} (hw : w ≠ []) : 0 < lz77NoSize w := by
  obtain ⟨qs, hqs, hlen⟩ := exists_isLZ77NoParsing_lz77NoSize w
  rw [← hlen]
  cases qs with
  | nil => exact absurd hqs.1.symm hw
  | cons _ _ => exact Nat.succ_pos _

end ParsingDefs

/-! ### Decision Problem `OptLE` (`Problem 2`) -/

/-- An instance `(word, bound)` of the decision problem `OptLE` (`Problem 2` of
`arXiv:2302.02586`): given a string `word` over `ℕ` and an integer `bound`, decide whether
`word` admits an LZ-End parsing of size at most `bound`. -/
@[ext]
structure OptLEInstance where
  /-- Input string over a natural-number alphabet. -/
  word : List ℕ
  /-- Upper bound `k` on the number of LZ-End phrases. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence identifying `OptLEInstance` with `List ℕ × ℕ`. -/
def OptLEInstance.toPairEquiv : OptLEInstance ≃ List ℕ × ℕ where
  toFun x := (x.word, x.bound)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Standard binary encoding of an `OptLE` instance `(word, bound)` as a framed list of binary
symbols paired with a binary bound. -/
def encOptLEInstance : OptLEInstance ↪ List Bool :=
  OptLEInstance.toPairEquiv.toEmbedding.trans (encPair (encList encNat) encNat)

/-- Explicit formula for `encOptLEInstance`. -/
theorem encOptLEInstance_apply (x : OptLEInstance) :
    encOptLEInstance x = encPair (encList encNat) encNat (x.word, x.bound) := by
  rfl

/-- The input string length is bounded by the encoded length of an `OptLE` instance. -/
theorem OptLEInstance.length_word_le_enc (x : OptLEInstance) :
    x.word.length ≤ (encOptLEInstance x).length := by
  calc x.word.length ≤ (encList encNat x.word).length := length_le_length_encList encNat x.word
    _ ≤ (encOptLEInstance x).length := by
      rw [encOptLEInstance_apply]
      enc_len

private theorem computableInPolyTime_optLEToPair :
    ComputableInPolyTime (fun x : OptLEInstance => (x.word, x.bound))
      encOptLEInstance (encPair (encList encNat) encNat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Extracting `word` from an encoded `OptLEInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_optLEWord :
    ComputableInPolyTime OptLEInstance.word encOptLEInstance (encList encNat) :=
  (ComputableInPolyTime.fst (encList encNat) encNat).comp computableInPolyTime_optLEToPair

/-- Extracting `bound` from an encoded `OptLEInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_optLEBound :
    ComputableInPolyTime OptLEInstance.bound encOptLEInstance encNat :=
  (ComputableInPolyTime.snd (encList encNat) encNat).comp computableInPolyTime_optLEToPair

/-- Constructing an `OptLEInstance` from polynomial-time components is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_optLEMk {γ : Type} {enc : γ ↪ List Bool}
    {w : γ → List ℕ} {k : γ → ℕ}
    (hw : ComputableInPolyTime w enc (encList encNat))
    (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun x => OptLEInstance.mk (w x) (k x)) enc encOptLEInstance :=
  (ComputableInPolyTime.of_eq (f := fun p : List ℕ × ℕ => OptLEInstance.mk p.1 p.2)
    (encIn := encPair (encList encNat) encNat) (encOut := encOptLEInstance)
    fun _ => rfl).comp (hw.prod hk)

/-- The decision problem `OptLE` (`Problem 2`): instances `(w, k)` admitting an LZ-End parsing of
size at most `k`. -/
@[expose] def OptLE : Set OptLEInstance :=
  {x | ∃ qs, IsLZEndParsing x.word qs ∧ qs.length ≤ x.bound}

/-- Membership in `OptLE` is equivalent to `optLZEndSize x.word ≤ x.bound`. -/
theorem mem_OptLE_iff {x : OptLEInstance} :
    x ∈ OptLE ↔ optLZEndSize x.word ≤ x.bound :=
  optLZEndSize_le_iff.symm

/-! ### Figure 1 Witness (`aacbbbbaababbabbba`) -/

/-- The Figure 1 example string `aacbbbbaababbabbba` encoded over `Fin 3`
(`0 = a`, `1 = b`, `2 = c`). -/
def fig1Word : List (Fin 3) :=
  [0, 0, 2, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0]

/-- The 12-phrase greedy LZ-End parsing of `fig1Word` from Figure 1. -/
def fig1GreedyParsing : List (List (Fin 3)) :=
  [[0], [0], [2], [1], [1], [1, 1], [0, 0], [1], [0, 1], [1, 0, 1], [1, 1], [0]]

/-- The 11-phrase optimal LZ-End parsing of `fig1Word` from Figure 1. -/
def fig1OptParsing : List (List (Fin 3)) :=
  [[0], [0], [2], [1], [1], [1, 1], [0], [0], [1, 0], [1, 1, 0], [1, 1, 1, 0]]

private theorem isLZEndParsing_fig1GreedyParsing :
    IsLZEndParsing fig1Word fig1GreedyParsing := by
  refine ⟨by decide, by decide, ?_⟩
  intro i
  fin_cases i
  · exact Or.inl ⟨0, rfl, by decide⟩
  · exact Or.inr ⟨⟨0, by decide⟩, by decide, by decide⟩
  · exact Or.inl ⟨2, rfl, by decide⟩
  · exact Or.inl ⟨1, rfl, by decide⟩
  · exact Or.inr ⟨⟨3, by decide⟩, by decide, by decide⟩
  · exact Or.inr ⟨⟨4, by decide⟩, by decide, by decide⟩
  · exact Or.inr ⟨⟨1, by decide⟩, by decide, by decide⟩
  · exact Or.inr ⟨⟨3, by decide⟩, by decide, by decide⟩
  · exact Or.inr ⟨⟨7, by decide⟩, by decide, by decide⟩
  · exact Or.inr ⟨⟨8, by decide⟩, by decide, by decide⟩
  · exact Or.inr ⟨⟨4, by decide⟩, by decide, by decide⟩
  · exact Or.inr ⟨⟨0, by decide⟩, by decide, by decide⟩

private theorem fig1Greedy_maximal_aux :
    ∀ (a b : Fin fig1GreedyParsing.length), b.1 < a.1 →
      ∀ L ∈ List.range ((fig1GreedyParsing.drop a.1).flatten.length + 1),
        fig1GreedyParsing[a].length < L →
        ¬ ((fig1GreedyParsing.drop a.1).flatten.take L <:+
            (fig1GreedyParsing.take (b.1 + 1)).flatten) := by
  decide

/-- `fig1GreedyParsing` is the greedy LZ-End parsing of `fig1Word` (Figure 1). -/
theorem isGreedyLZEndParsing_fig1GreedyParsing :
    IsGreedyLZEndParsing fig1Word fig1GreedyParsing := by
  refine ⟨isLZEndParsing_fig1GreedyParsing, ?_⟩
  intro i j hj u hu_pre hu_suf
  by_contra hgt
  push Not at hgt
  have hu_suf' : (fig1GreedyParsing.drop i.1).flatten.take u.length <:+
      (fig1GreedyParsing.take (j.1 + 1)).flatten := by
    rw [← isPrefix_eq_take hu_pre]
    exact hu_suf
  exact fig1Greedy_maximal_aux i j hj u.length
    (List.mem_range.mpr (Nat.lt_succ_of_le hu_pre.length_le)) hgt hu_suf'

/-- The greedy LZ-End parsing of `fig1Word` has 12 phrases (Figure 1). -/
theorem greedyLZEndSize_fig1Word : greedyLZEndSize fig1Word = 12 := by
  unfold greedyLZEndSize
  rw [← isGreedyLZEndParsing_fig1GreedyParsing.eq_greedyLZEnd]
  rfl

/-- `fig1OptParsing` is a valid LZ-End parsing of `fig1Word` of size 11 (Figure 1). -/
theorem isLZEndParsing_fig1OptParsing : IsLZEndParsing fig1Word fig1OptParsing := by
  refine ⟨by decide, by decide, ?_⟩
  intro i
  fin_cases i
  · exact Or.inl ⟨0, rfl, by decide⟩
  · exact Or.inr ⟨⟨0, by decide⟩, by decide, by decide⟩
  · exact Or.inl ⟨2, rfl, by decide⟩
  · exact Or.inl ⟨1, rfl, by decide⟩
  · exact Or.inr ⟨⟨3, by decide⟩, by decide, by decide⟩
  · exact Or.inr ⟨⟨4, by decide⟩, by decide, by decide⟩
  · exact Or.inr ⟨⟨0, by decide⟩, by decide, by decide⟩
  · exact Or.inr ⟨⟨0, by decide⟩, by decide, by decide⟩
  · exact Or.inr ⟨⟨6, by decide⟩, by decide, by decide⟩
  · exact Or.inr ⟨⟨6, by decide⟩, by decide, by decide⟩
  · exact Or.inr ⟨⟨6, by decide⟩, by decide, by decide⟩

/-- The optimal LZ-End parsing of `fig1Word` has at most 11 phrases, strictly fewer than the
12-phrase greedy parsing (Figure 1). -/
theorem optLZEndSize_fig1Word_le : optLZEndSize fig1Word ≤ 11 :=
  optLZEndSize_le_of_isLZEndParsing isLZEndParsing_fig1OptParsing

/-- Strict separation `z_end < z_e` witnessed on `fig1Word` (`11 < 12`). -/
theorem optLZEndSize_lt_greedyLZEndSize_fig1Word :
    optLZEndSize fig1Word < greedyLZEndSize fig1Word := by
  rw [greedyLZEndSize_fig1Word]
  exact Nat.lt_of_le_of_lt optLZEndSize_fig1Word_le (by decide)

end Papers.arxiv_2302_02586
