module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keya Prakash, "Checking History-Determinism
   is NP-hard for Parity Automata", arXiv:2310.13498, https://arxiv.org/abs/2310.13498. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Succinct Universal Ordered Trees for Parity Games (Jurdziński–Lazić 2017)

Constructs the succinct universal ordered trees of Jurdziński and Lazić (2017) used to solve parity
games in quasi-polynomial time `N ^ O(log d)` (and polynomial time for fixed priority index `d`),
supporting Section 5 (`thm:inclusion-theorem`, `cor:fixed-parity-index-inc-in-polytime`) of Keya
Prakash, *"Checking History-Determinism is NP-hard for Parity Automata"* (`arXiv:2310.13498`).

## Main definitions

* `Papers.arxiv_2310_13498.bitStrCmp`, `Papers.arxiv_2310_13498.utCmp`: in-order (`0 < ε < 1`)
  linear order on bitstrings and lexicographic linear order on tuples of bitstrings.
* `Papers.arxiv_2310_13498.IsUTreeLeaf`: membership predicate for the universal ordered tree
  `UTree h b` of height `h` and bit budget `b`.
* `Papers.arxiv_2310_13498.minUTree`, `Papers.arxiv_2310_13498.succBitStr`,
  `Papers.arxiv_2310_13498.succUTree`, `Papers.arxiv_2310_13498.liftVal`: polynomial-time
  exact lifting operator for succinct progress measures.
* `Papers.arxiv_2310_13498.utList`: enumeration of `UTree h b`.

## Main results

* `Papers.arxiv_2310_13498.utOptLe_liftVal_iff`: exact Galois connection characterizing
  `liftVal h b p t` as the least progress measure dominating `t` at priority `p`.
* `Papers.arxiv_2310_13498.utList_length_le_choose`,
  `Papers.arxiv_2310_13498.utList_length_le_poly`,
  `Papers.arxiv_2310_13498.utList_length_le_qpoly`: cardinality bounds
  `≤ 2^b * C(b + h, h)`, `≤ 2^b * (b + h + 1)^h`, and `≤ (2^b + 1)^(log₂(h + 1) + 4)`.
-/

public section

namespace Papers.arxiv_2310_13498

/-! ### In-Order Comparison on Bitstrings (`false < ε < true`) -/

/-- In-order (trie) comparison on bitstrings where `false :: _ < [] < true :: _`. -/
@[expose] def bitStrCmp : List Bool → List Bool → Ordering
  | [], [] => .eq
  | [], false :: _ => .gt
  | [], true :: _ => .lt
  | false :: _, [] => .lt
  | true :: _, [] => .gt
  | false :: as, false :: bs => bitStrCmp as bs
  | true :: as, true :: bs => bitStrCmp as bs
  | false :: _, true :: _ => .lt
  | true :: _, false :: _ => .gt

/-- Strict in-order relation on bitstrings. -/
@[expose] def bitStrLt (s t : List Bool) : Prop := bitStrCmp s t = .lt

/-- Weak in-order relation on bitstrings. -/
@[expose] def bitStrLe (s t : List Bool) : Prop := bitStrCmp s t ≠ .gt

/-- In-order comparison of two empty bitstrings is `.eq`. -/
@[simp] theorem bitStrCmp_nil_nil : bitStrCmp [] [] = .eq := rfl

/-- In-order comparison of `[]` with `false :: bs` is `.gt`. -/
@[simp] theorem bitStrCmp_nil_cons_false (bs : List Bool) : bitStrCmp [] (false :: bs) = .gt := rfl

/-- In-order comparison of `[]` with `true :: bs` is `.lt`. -/
@[simp] theorem bitStrCmp_nil_cons_true (bs : List Bool) : bitStrCmp [] (true :: bs) = .lt := rfl

/-- In-order comparison of `false :: as` with `[]` is `.lt`. -/
@[simp] theorem bitStrCmp_cons_false_nil (as : List Bool) : bitStrCmp (false :: as) [] = .lt := rfl

/-- In-order comparison of `true :: as` with `[]` is `.gt`. -/
@[simp] theorem bitStrCmp_cons_true_nil (as : List Bool) : bitStrCmp (true :: as) [] = .gt := rfl

/-- In-order comparison of `false :: as` with `true :: bs` is `.lt`. -/
@[simp] theorem bitStrCmp_cons_false_true (as bs : List Bool) :
    bitStrCmp (false :: as) (true :: bs) = .lt := rfl

/-- In-order comparison of `true :: as` with `false :: bs` is `.gt`. -/
@[simp] theorem bitStrCmp_cons_true_false (as bs : List Bool) :
    bitStrCmp (true :: as) (false :: bs) = .gt := rfl

/-- Prepending identical head bits preserves `bitStrLt`. -/
@[simp] theorem bitStrLt_cons_same (b : Bool) (s t : List Bool) :
    bitStrLt (b :: s) (b :: t) ↔ bitStrLt s t := by
  cases b <;> rfl

theorem bitStrCmp_refl (s : List Bool) : bitStrCmp s s = .eq := by
  induction s with
  | nil => rfl
  | cons a as ih => cases a <;> exact ih

theorem bitStrCmp_eq_eq_iff (s t : List Bool) : bitStrCmp s t = .eq ↔ s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => simp [bitStrCmp]
    | cons b bs => cases b <;> simp [bitStrCmp]
  | cons a as ih =>
    cases t with
    | nil => cases a <;> simp [bitStrCmp]
    | cons b bs => cases a <;> cases b <;> simp [bitStrCmp, ih]

theorem bitStrCmp_swap (s t : List Bool) : (bitStrCmp s t).swap = bitStrCmp t s := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  | cons a as ih =>
    cases t with
    | nil => cases a <;> rfl
    | cons b bs => cases a <;> cases b <;> simp [bitStrCmp, ih]

theorem bitStrCmp_eq_gt_iff (s t : List Bool) : bitStrCmp s t = .gt ↔ bitStrCmp t s = .lt := by
  rw [← bitStrCmp_swap t s]
  cases bitStrCmp t s <;> simp

theorem bitStrCmp_cons_same (b : Bool) (s t : List Bool) :
    bitStrCmp (b :: s) (b :: t) = bitStrCmp s t := by
  cases b <;> rfl

theorem bitStrLt_trans {s t u : List Bool} (h1 : bitStrLt s t) (h2 : bitStrLt t u) :
    bitStrLt s u := by
  unfold bitStrLt at h1 h2 ⊢
  induction s generalizing t u with
  | nil =>
    cases t with
    | nil => simp [bitStrCmp] at h1
    | cons b bs =>
      cases b with
      | false => simp [bitStrCmp] at h1
      | true =>
        cases u with
        | nil => simp [bitStrCmp] at h2
        | cons c cs =>
          cases c with
          | false => simp [bitStrCmp] at h2
          | true => rfl
  | cons a as ih =>
    cases a with
    | false =>
      cases t with
      | nil =>
        cases u with
        | nil => simp [bitStrCmp] at h2
        | cons c cs =>
          cases c with
          | false => simp [bitStrCmp] at h2
          | true => rfl
      | cons b bs =>
        cases b with
        | false =>
          cases u with
          | nil => rfl
          | cons c cs =>
            cases c with
            | false => exact ih h1 h2
            | true => rfl
        | true =>
          cases u with
          | nil => simp [bitStrCmp] at h2
          | cons c cs =>
            cases c with
            | false => simp [bitStrCmp] at h2
            | true => rfl
    | true =>
      cases t with
      | nil => simp [bitStrCmp] at h1
      | cons b bs =>
        cases b with
        | false => simp [bitStrCmp] at h1
        | true =>
          cases u with
          | nil => simp [bitStrCmp] at h2
          | cons c cs =>
            cases c with
            | false => simp [bitStrCmp] at h2
            | true => exact ih h1 h2

theorem bitStrLe_iff_lt_or_eq (s t : List Bool) : bitStrLe s t ↔ bitStrLt s t ∨ s = t := by
  unfold bitStrLe bitStrLt
  rw [← bitStrCmp_eq_eq_iff s t]
  cases bitStrCmp s t <;> simp

theorem bitStrLe_refl (s : List Bool) : bitStrLe s s := by
  simp [bitStrLe, bitStrCmp_refl]

theorem bitStrLe_antisymm {s t : List Bool} (h1 : bitStrLe s t) (h2 : bitStrLe t s) : s = t := by
  rw [bitStrLe_iff_lt_or_eq] at h1 h2
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exfalso
      have := bitStrLt_trans h1 h2
      unfold bitStrLt at this
      rw [bitStrCmp_refl] at this
      exact absurd this (by decide)
    · rfl
  · rfl

theorem bitStrLe_trans {s t u : List Bool} (h1 : bitStrLe s t) (h2 : bitStrLe t u) :
    bitStrLe s u := by
  rw [bitStrLe_iff_lt_or_eq] at h1 h2 ⊢
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (bitStrLt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem bitStrLt_of_le_of_lt {s t u : List Bool} (h1 : bitStrLe s t) (h2 : bitStrLt t u) :
    bitStrLt s u := by
  rw [bitStrLe_iff_lt_or_eq] at h1
  rcases h1 with h1 | rfl
  · exact bitStrLt_trans h1 h2
  · exact h2

theorem bitStrLt_of_lt_of_le {s t u : List Bool} (h1 : bitStrLt s t) (h2 : bitStrLe t u) :
    bitStrLt s u := by
  rw [bitStrLe_iff_lt_or_eq] at h2
  rcases h2 with h2 | rfl
  · exact bitStrLt_trans h1 h2
  · exact h1

theorem not_bitStrLt_iff_le (s t : List Bool) : ¬ bitStrLt s t ↔ bitStrLe t s := by
  unfold bitStrLe bitStrLt
  rw [← bitStrCmp_eq_gt_iff]

theorem bitStrCmp_append_left (p s t : List Bool) :
    bitStrCmp (p ++ s) (p ++ t) = bitStrCmp s t := by
  induction p with
  | nil => rfl
  | cons b bs ih => simp [bitStrCmp_cons_same, ih]

theorem bitStrLe_replicate_false {c : ℕ} {s : List Bool} (hs : s.length ≤ c) :
    bitStrLe (List.replicate c false) s := by
  induction c generalizing s with
  | zero =>
    have : s = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hs)
    subst this; exact bitStrLe_refl []
  | succ c ih =>
    cases s with
    | nil => simp [List.replicate_succ, bitStrLe]
    | cons b bs =>
      cases b with
      | false =>
        simp only [List.replicate_succ, bitStrLe, bitStrCmp_cons_same]
        exact ih (by simp at hs; omega)
      | true => simp [List.replicate_succ, bitStrLe]

theorem bitStrLe_replicate_true {c : ℕ} {s : List Bool} (hs : s.length ≤ c) :
    bitStrLe s (List.replicate c true) := by
  induction c generalizing s with
  | zero =>
    have : s = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hs)
    subst this; exact bitStrLe_refl []
  | succ c ih =>
    cases s with
    | nil => simp [List.replicate_succ, bitStrLe]
    | cons b bs =>
      cases b with
      | false => simp [List.replicate_succ, bitStrLe]
      | true =>
        simp only [List.replicate_succ, bitStrLe, bitStrCmp_cons_same]
        exact ih (by simp at hs; omega)

/-! ### Lexicographic Order on Tuples of Bitstrings -/

/-- Lexicographic comparison on lists of bitstrings using `bitStrCmp` componentwise. -/
@[expose] def utCmp : List (List Bool) → List (List Bool) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | s :: ss, t :: ts =>
      match bitStrCmp s t with
      | .eq => utCmp ss ts
      | o => o

/-- Strict lexicographic order on bitstring tuples. -/
@[expose] def utLt (u v : List (List Bool)) : Prop := utCmp u v = .lt

/-- Weak lexicographic order on bitstring tuples. -/
@[expose] def utLe (u v : List (List Bool)) : Prop := utCmp u v ≠ .gt

/-- Lexicographic comparison of two empty tuples is `.eq`. -/
@[simp] theorem utCmp_nil_nil : utCmp [] [] = .eq := rfl

/-- Lexicographic comparison of `[]` with `t :: ts` is `.lt`. -/
@[simp] theorem utCmp_nil_cons (t : List Bool) (ts : List (List Bool)) :
    utCmp [] (t :: ts) = .lt := rfl

/-- Lexicographic comparison of `s :: ss` with `[]` is `.gt`. -/
@[simp] theorem utCmp_cons_nil (s : List Bool) (ss : List (List Bool)) :
    utCmp (s :: ss) [] = .gt := rfl

/-- Lexicographic comparison on cons cells. -/
theorem utCmp_cons_cons (s t : List Bool) (ss ts : List (List Bool)) :
    utCmp (s :: ss) (t :: ts) =
      match bitStrCmp s t with
      | .eq => utCmp ss ts
      | o => o := rfl

/-- `utLt` on matching head bitstrings reduces to the tails. -/
@[simp] theorem utLt_cons_cons_same (s : List Bool) (ss ts : List (List Bool)) :
    utLt (s :: ss) (s :: ts) ↔ utLt ss ts := by
  simp [utLt, utCmp, bitStrCmp_refl]

/-- `utLe` on matching head bitstrings reduces to the tails. -/
@[simp] theorem utLe_cons_cons_same (s : List Bool) (ss ts : List (List Bool)) :
    utLe (s :: ss) (s :: ts) ↔ utLe ss ts := by
  simp [utLe, utCmp, bitStrCmp_refl]

/-- Strict head comparison implies `utLt` on cons cells. -/
theorem utLt_cons_cons_of_lt {s t : List Bool} {ss ts : List (List Bool)} (h : bitStrLt s t) :
    utLt (s :: ss) (t :: ts) := by
  simp [utLt, utCmp, show bitStrCmp s t = .lt from h]

/-- The empty tuple is weakly below every tuple in `utLe`. -/
@[simp] theorem utLe_nil_left (v : List (List Bool)) : utLe [] v := by
  cases v <;> simp [utLe]

/-- A nonempty tuple is never weakly below `[]` in `utLe`. -/
@[simp] theorem utLe_cons_nil (s : List Bool) (ss : List (List Bool)) : ¬ utLe (s :: ss) [] := by
  simp [utLe]

/-- Characterization of `utLe` on cons cells. -/
theorem utLe_cons_cons_iff (s t : List Bool) (ss ts : List (List Bool)) :
    utLe (s :: ss) (t :: ts) ↔
      (match bitStrCmp s t with | .eq => utCmp ss ts | o => o) ≠ .gt := Iff.rfl

theorem utCmp_refl (u : List (List Bool)) : utCmp u u = .eq := by
  induction u with
  | nil => rfl
  | cons s ss ih => simp [utCmp, bitStrCmp_refl, ih]

/-- Irreflexivity of `utLt`. -/
@[simp] theorem utLt_irrefl (u : List (List Bool)) : ¬ utLt u u := by
  simp [utLt, utCmp_refl]

theorem utCmp_eq_eq_iff (u v : List (List Bool)) : utCmp u v = .eq ↔ u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp [utCmp]
  | cons s ss ih =>
    cases v with
    | nil => simp [utCmp]
    | cons t ts =>
      simp only [utCmp]
      cases h : bitStrCmp s t with
      | eq =>
        rw [bitStrCmp_eq_eq_iff] at h
        simp [h, ih]
      | lt =>
        have hne : s ≠ t := fun heq ↦ by rw [heq, bitStrCmp_refl] at h; exact absurd h (by decide)
        simp [hne]
      | gt =>
        have hne : s ≠ t := fun heq ↦ by rw [heq, bitStrCmp_refl] at h; exact absurd h (by decide)
        simp [hne]

theorem utCmp_swap (u v : List (List Bool)) : (utCmp u v).swap = utCmp v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons s ss ih =>
    cases v with
    | nil => rfl
    | cons t ts =>
      simp only [utCmp]
      have hs := bitStrCmp_swap s t
      cases h : bitStrCmp s t <;> rw [h] at hs <;> simp [← hs, ih]

theorem utCmp_eq_gt_iff (u v : List (List Bool)) : utCmp u v = .gt ↔ utCmp v u = .lt := by
  rw [← utCmp_swap v u]
  cases utCmp v u <;> simp

theorem utLt_trans {u v w : List (List Bool)} (h1 : utLt u v) (h2 : utLt v w) : utLt u w := by
  unfold utLt at h1 h2 ⊢
  induction u generalizing v w with
  | nil =>
    cases v with
    | nil => simp [utCmp] at h1
    | cons _ _ =>
      cases w with
      | nil => simp [utCmp] at h2
      | cons _ _ => rfl
  | cons s ss ih =>
    cases v with
    | nil => simp [utCmp] at h1
    | cons t ts =>
      cases w with
      | nil => simp [utCmp] at h2
      | cons r rs =>
        simp only [utCmp] at h1 h2 ⊢
        cases hst : bitStrCmp s t with
        | lt =>
          rw [hst] at h1; dsimp only at h1
          cases htr : bitStrCmp t r with
          | lt => rw [show bitStrCmp s r = .lt from bitStrLt_trans hst htr]
          | eq => rw [bitStrCmp_eq_eq_iff] at htr; subst htr; rw [hst]
          | gt => rw [htr] at h2; simp at h2
        | eq =>
          rw [hst] at h1; dsimp only at h1
          rw [bitStrCmp_eq_eq_iff] at hst; subst hst
          cases htr : bitStrCmp s r with
          | lt => rfl
          | eq => rw [htr] at h2; exact ih h1 h2
          | gt => rw [htr] at h2; simp at h2
        | gt => rw [hst] at h1; simp at h1

theorem utLe_iff_lt_or_eq (u v : List (List Bool)) : utLe u v ↔ utLt u v ∨ u = v := by
  unfold utLe utLt
  rw [← utCmp_eq_eq_iff u v]
  cases utCmp u v <;> simp

theorem utLe_refl (u : List (List Bool)) : utLe u u := by
  simp [utLe, utCmp_refl]

theorem utLe_antisymm {u v : List (List Bool)} (h1 : utLe u v) (h2 : utLe v u) : u = v := by
  rw [utLe_iff_lt_or_eq] at h1 h2
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exfalso
      have := utLt_trans h1 h2
      unfold utLt at this
      rw [utCmp_refl] at this
      exact absurd this (by decide)
    · rfl
  · rfl

theorem utLe_trans {u v w : List (List Bool)} (h1 : utLe u v) (h2 : utLe v w) : utLe u w := by
  rw [utLe_iff_lt_or_eq] at h1 h2 ⊢
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (utLt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem utLt_of_le_of_lt {u v w : List (List Bool)} (h1 : utLe u v) (h2 : utLt v w) : utLt u w := by
  rw [utLe_iff_lt_or_eq] at h1
  rcases h1 with h1 | rfl
  · exact utLt_trans h1 h2
  · exact h2

theorem utLt_of_lt_of_le {u v w : List (List Bool)} (h1 : utLt u v) (h2 : utLe v w) : utLt u w := by
  rw [utLe_iff_lt_or_eq] at h2
  rcases h2 with h2 | rfl
  · exact utLt_trans h1 h2
  · exact h1

theorem not_utLt_iff_le (u v : List (List Bool)) : ¬ utLt u v ↔ utLe v u := by
  unfold utLe utLt
  rw [← utCmp_eq_gt_iff]

theorem utLe_take_of_le {u v : List (List Bool)} {r r' : ℕ} (hrr : r ≤ r')
    (h : utLe (u.take r') (v.take r')) : utLe (u.take r) (v.take r) := by
  induction r generalizing u v r' with
  | zero => exact utLe_refl []
  | succ r ih =>
    cases r' with
    | zero => omega
    | succ r' =>
      cases u with
      | nil => cases v <;> simp [utLe]
      | cons s ss =>
        cases v with
        | nil => simp [utLe] at h
        | cons t ts =>
          simp only [List.take_succ_cons, utLe, utCmp] at h ⊢
          cases hst : bitStrCmp s t <;> rw [hst] at h <;> dsimp only at h ⊢
          · decide
          · exact ih (by omega) h
          · exact absurd rfl h

theorem utLt_append_of_lt {u₁ v₁ u₂ v₂ : List (List Bool)} (hlen : u₁.length = v₁.length)
    (h : utLt u₁ v₁) : utLt (u₁ ++ u₂) (v₁ ++ v₂) := by
  unfold utLt at h ⊢
  induction u₁ generalizing v₁ with
  | nil =>
    have : v₁ = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst this; simp [utCmp] at h
  | cons s ss ih =>
    cases v₁ with
    | nil => simp at hlen
    | cons t ts =>
      simp only [List.cons_append, utCmp] at h ⊢
      cases hst : bitStrCmp s t with
      | lt => rfl
      | eq => rw [hst] at h; exact ih (by simp at hlen; omega) h
      | gt => rw [hst] at h; simp at h

theorem utCmp_append_same (p u v : List (List Bool)) : utCmp (p ++ u) (p ++ v) = utCmp u v := by
  induction p with
  | nil => rfl
  | cons s ss ih => simp [utCmp, bitStrCmp_refl, ih]

theorem utLe_append_of_le {u₁ v₁ u₂ v₂ : List (List Bool)} (hlen : u₁.length = v₁.length)
    (h : utLe (u₁ ++ u₂) (v₁ ++ v₂)) : utLe u₁ v₁ := by
  induction u₁ generalizing v₁ with
  | nil =>
    have : v₁ = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst this; exact utLe_refl []
  | cons s ss ih =>
    cases v₁ with
    | nil => simp at hlen
    | cons t ts =>
      simp only [List.cons_append, utLe, utCmp] at h ⊢
      cases hst : bitStrCmp s t <;> rw [hst] at h <;> dsimp only at h ⊢
      · decide
      · exact ih (by simp at hlen; omega) h
      · exact absurd rfl h

/-! ### Universal Ordered Trees `UTree h b`, Minimum, Successor, and Exact Lifting -/

/-- Total bit length of a tuple of bitstrings. -/
@[expose] def bitsSum (t : List (List Bool)) : ℕ := (t.map List.length).sum

/-- Total bit length of the empty tuple is `0`. -/
@[simp] theorem bitsSum_nil : bitsSum [] = 0 := rfl

@[simp] theorem bitsSum_cons (s : List Bool) (ts : List (List Bool)) :
    bitsSum (s :: ts) = s.length + bitsSum ts := rfl

theorem bitsSum_append (u v : List (List Bool)) :
    bitsSum (u ++ v) = bitsSum u + bitsSum v := by
  simp [bitsSum, List.map_append, List.sum_append]

theorem bitsSum_take_le (k : ℕ) (t : List (List Bool)) : bitsSum (t.take k) ≤ bitsSum t := by
  have h := bitsSum_append (t.take k) (t.drop k)
  rw [List.take_append_drop] at h
  omega

/-- Membership predicate for a leaf `t` of the succinct universal ordered tree `UTree h b`
of height `h` and bit budget `b`. -/
@[expose] def IsUTreeLeaf (h b : ℕ) (t : List (List Bool)) : Prop :=
  t.length = h ∧ bitsSum t ≤ b

/-- The empty tuple `[]` is a valid leaf of `UTree 0 b`. -/
@[simp] theorem isUTreeLeaf_nil (b : ℕ) : IsUTreeLeaf 0 b [] := ⟨rfl, Nat.zero_le b⟩

/-- Minimum leaf of `UTree h b`: `[replicate b false, [], ..., []]` when `h > 0`, and `[]` when
`h = 0`. -/
@[expose] def minUTree : ℕ → ℕ → List (List Bool)
  | 0, _ => []
  | h + 1, b => List.replicate b false :: List.replicate h []

private theorem le_sum_of_mem_nat {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp
    · have := ih hx'; simp; omega

theorem isUTreeLeaf_minUTree (h b : ℕ) : IsUTreeLeaf h b (minUTree h b) := by
  cases h with
  | zero => exact ⟨rfl, Nat.zero_le _⟩
  | succ h =>
    refine ⟨by simp [minUTree], ?_⟩
    simp [minUTree, bitsSum, List.map_replicate]

theorem minUTree_le {h b : ℕ} {t : List (List Bool)} (ht : IsUTreeLeaf h b t) :
    utLe (minUTree h b) t := by
  cases h with
  | zero =>
    have : t = [] := List.eq_nil_of_length_eq_zero ht.1
    subst this; exact utLe_refl []
  | succ h =>
    cases t with
    | nil => simp [IsUTreeLeaf] at ht
    | cons s ts =>
      have hs : s.length ≤ b := by
        have := ht.2; simp only [bitsSum_cons] at this; omega
      have hcmp := bitStrLe_replicate_false hs
      rw [bitStrLe_iff_lt_or_eq] at hcmp
      simp only [minUTree, utLe, utCmp]
      rcases hcmp with hlt | heq
      · rw [hlt]; dsimp only; decide
      · rw [← heq, bitStrCmp_refl]; dsimp only
        have hsum0 : bitsSum ts = 0 := by
          have := ht.2
          simp only [bitsSum_cons, ← heq, List.length_replicate] at this
          omega
        have hall : ∀ x ∈ ts, x = [] := by
          intro x hx
          have hle : x.length ≤ bitsSum ts := le_sum_of_mem_nat (List.mem_map.mpr ⟨x, hx, rfl⟩)
          exact List.eq_nil_of_length_eq_zero (by omega)
        have hts_len : ts.length = h := by
          have := ht.1; simp only [List.length_cons, Nat.add_right_cancel_iff] at this; exact this
        have hts_eq : ts = List.replicate h [] := List.eq_replicate_iff.mpr ⟨hts_len, hall⟩
        rw [hts_eq, utCmp_refl]
        decide

/-- Strip trailing `true`s from a bitstring and drop the final `false` before them, returning
`some prefix` or `none` if the bitstring consists solely of `true`s. -/
@[expose] def stripTrailingTrues : List Bool → Option (List Bool)
  | [] => none
  | b :: bs =>
      match stripTrailingTrues bs with
      | some r => some (b :: r)
      | none => if b then none else some []

/-- `stripTrailingTrues` on the empty bitstring is `none`. -/
@[simp] theorem stripTrailingTrues_nil : stripTrailingTrues [] = none := rfl

/-- Cons step equation for `stripTrailingTrues`. -/
theorem stripTrailingTrues_cons (b : Bool) (bs : List Bool) :
    stripTrailingTrues (b :: bs) =
      match stripTrailingTrues bs with
      | some r => some (b :: r)
      | none => if b then none else some [] := rfl

/-- `stripTrailingTrues` on `List.replicate k true` is `none`. -/
@[simp] theorem stripTrailingTrues_replicate_true (k : ℕ) :
    stripTrailingTrues (List.replicate k true) = none := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, stripTrailingTrues, ih]

/-- `stripTrailingTrues` strips `false :: replicate k true` from the end of `p`. -/
theorem stripTrailingTrues_append_false_replicate (p : List Bool) (k : ℕ) :
    stripTrailingTrues (p ++ false :: List.replicate k true) = some p := by
  induction p with
  | nil => simp [stripTrailingTrues, stripTrailingTrues_replicate_true]
  | cons a as ih => simp [stripTrailingTrues, ih]

private theorem stripTrailingTrues_eq_none_iff (s : List Bool) :
    stripTrailingTrues s = none ↔ ∀ b ∈ s, b = true := by
  induction s with
  | nil => simp [stripTrailingTrues]
  | cons b bs ih =>
    simp only [stripTrailingTrues]
    cases h : stripTrailingTrues bs with
    | some r =>
      simp only [reduceCtorEq, false_iff]
      intro hall
      have hnone := ih.mpr (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx))
      rw [h] at hnone
      exact absurd hnone (by simp)
    | none =>
      have hbs := ih.mp h
      cases b with
      | false => simp
      | true =>
        simp only [↓reduceIte, true_iff]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · rfl
        · exact hbs x hx'

private theorem stripTrailingTrues_eq_some_iff (s p : List Bool) :
    stripTrailingTrues s = some p ↔
      ∃ k, s = p ++ false :: List.replicate k true := by
  induction s generalizing p with
  | nil => simp [stripTrailingTrues]
  | cons b bs ih =>
    simp only [stripTrailingTrues]
    cases h : stripTrailingTrues bs with
    | some r =>
      obtain ⟨k, hk⟩ := (ih r).mp h
      constructor
      · intro hp
        injection hp with hp
        subst hp
        exact ⟨k, by simp [hk]⟩
      · rintro ⟨k', hk'⟩
        cases p with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hk'
          have hfalse : false ∈ bs := by rw [hk]; simp
          have hall : ∀ x ∈ bs, x = true := by
            intro x hx; rw [hk'.2] at hx; exact List.eq_of_mem_replicate hx
          exact absurd (hall false hfalse) (by decide)
        | cons a as =>
          simp only [List.cons_append, List.cons.injEq] at hk'
          have hr : stripTrailingTrues bs = some as := (ih as).mpr ⟨k', hk'.2⟩
          rw [h] at hr; injection hr with hr
          rw [hk'.1, hr]
    | none =>
      have hbs := (stripTrailingTrues_eq_none_iff bs).mp h
      have hbs_rep : bs = List.replicate bs.length true :=
        List.eq_replicate_iff.mpr ⟨rfl, hbs⟩
      cases b with
      | true =>
        simp only [↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨k, hk⟩
        cases p with
        | nil => simp at hk
        | cons a as =>
          simp only [List.cons_append, List.cons.injEq] at hk
          have : false ∈ bs := by rw [hk.2]; simp
          exact absurd (hbs false this) (by decide)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨bs.length, by simpa using hbs_rep⟩
        · rintro ⟨k, hk⟩
          cases p with
          | nil => rfl
          | cons a as =>
            simp only [List.cons_append, List.cons.injEq] at hk
            have : false ∈ bs := by rw [hk.2]; simp
            exact absurd (hbs false this) (by decide)

/-- Immediate in-order successor of a bitstring `s` within length bound `c`. -/
@[expose] def succBitStr (c : ℕ) (s : List Bool) : Option (List Bool) :=
  if s.length < c then
    some (s ++ true :: List.replicate (c - s.length - 1) false)
  else
    stripTrailingTrues s

/-- When `s.length < c`, `succBitStr c s` appends `true` padded with `false`s to length `c`. -/
theorem succBitStr_of_lt {c : ℕ} {s : List Bool} (h : s.length < c) :
    succBitStr c s = some (s ++ true :: List.replicate (c - s.length - 1) false) := by
  simp [succBitStr, h]

/-- When `¬ s.length < c`, `succBitStr c s` equals `stripTrailingTrues s`. -/
theorem succBitStr_of_not_lt {c : ℕ} {s : List Bool} (h : ¬ s.length < c) :
    succBitStr c s = stripTrailingTrues s := by
  simp [succBitStr, h]

theorem succBitStr_spec {c : ℕ} {s : List Bool} (hs : s.length ≤ c) :
    match succBitStr c s with
    | none => ∀ u : List Bool, u.length ≤ c → bitStrLe u s
    | some s' =>
        s'.length ≤ c ∧ bitStrLt s s' ∧
          ∀ u : List Bool, u.length ≤ c → bitStrLt s u → bitStrLe s' u := by
  unfold succBitStr
  by_cases hlt : s.length < c
  · rw [ite_eq_left hlt]
    refine ⟨by simp; omega, ?_, ?_⟩
    · unfold bitStrLt
      have : bitStrCmp (s ++ []) (s ++ true :: List.replicate (c - s.length - 1) false) = .lt := by
        rw [bitStrCmp_append_left]; rfl
      simpa using this
    · intro u hu hsu
      suffices ∀ (p u : List Bool) (r : ℕ), u.length ≤ p.length + 1 + r →
          bitStrLt p u → bitStrLe (p ++ true :: List.replicate r false) u by
        exact this s u (c - s.length - 1) (by omega) hsu
      intro p
      induction p with
      | nil =>
        intro u r hu hpu
        cases u with
        | nil => simp [bitStrLt, bitStrCmp] at hpu
        | cons b bs =>
          cases b with
          | false => simp [bitStrLt, bitStrCmp] at hpu
          | true =>
            simp only [List.nil_append, bitStrLe, bitStrCmp_cons_same]
            exact bitStrLe_replicate_false (by simp at hu; omega)
      | cons a as ih =>
        intro u r hu hpu
        cases u with
        | nil =>
          cases a with
          | false => simp [bitStrLe]
          | true => simp [bitStrLt, bitStrCmp] at hpu
        | cons b bs =>
          cases a <;> cases b
          · simp only [List.cons_append, bitStrLe, bitStrCmp_cons_same]
            exact ih bs r (by simp at hu; omega) hpu
          · simp [bitStrLe]
          · simp [bitStrLt, bitStrCmp] at hpu
          · simp only [List.cons_append, bitStrLe, bitStrCmp_cons_same]
            exact ih bs r (by simp at hu; omega) hpu
  · rw [ite_eq_right hlt]
    have hlen : s.length = c := by omega
    cases hst : stripTrailingTrues s with
    | none =>
      intro u hu
      have hs_rep : s = List.replicate c true :=
        List.eq_replicate_iff.mpr ⟨hlen, (stripTrailingTrues_eq_none_iff s).mp hst⟩
      rw [hs_rep]
      exact bitStrLe_replicate_true hu
    | some p =>
      obtain ⟨k, hk⟩ := (stripTrailingTrues_eq_some_iff s p).mp hst
      refine ⟨by have := congrArg List.length hk; simp at this; omega, ?_, ?_⟩
      · unfold bitStrLt
        rw [hk]
        have : bitStrCmp (p ++ false :: List.replicate k true) (p ++ []) = .lt := by
          rw [bitStrCmp_append_left]; rfl
        simpa using this
      · intro u hu hsu
        rw [hk] at hsu
        have hlen_p : p.length + 1 + k = c := by
          have := congrArg List.length hk; simp at this; omega
        suffices ∀ (p u : List Bool) (k : ℕ), u.length ≤ p.length + 1 + k →
            bitStrLt (p ++ false :: List.replicate k true) u → bitStrLe p u by
          exact this p u k (by omega) hsu
        intro p
        induction p with
        | nil =>
          intro u k hu hpu
          cases u with
          | nil => exact bitStrLe_refl []
          | cons b bs =>
            cases b with
            | true => simp [bitStrLe, bitStrCmp]
            | false =>
              exfalso
              simp only [List.nil_append, bitStrLt, bitStrCmp_cons_same] at hpu
              have hle := bitStrLe_replicate_true (c := k) (s := bs) (by simp at hu; omega)
              exact absurd hpu ((not_bitStrLt_iff_le _ _).mpr hle)
        | cons a as ih =>
          intro u k hu hpu
          cases u with
          | nil =>
            cases a with
            | false => simp [bitStrLe]
            | true => simp [bitStrLt] at hpu
          | cons b bs =>
            cases a <;> cases b
            · simp only [bitStrLe, bitStrCmp_cons_same]
              exact ih bs k (by simp at hu; omega) hpu
            · simp [bitStrLe]
            · simp [bitStrLt] at hpu
            · simp only [bitStrLe, bitStrCmp_cons_same]
              exact ih bs k (by simp at hu; omega) hpu

/-- Immediate lexicographic successor of a bitstring tuple `pref` inside `UTree pref.length b`. -/
@[expose] def succUTree : ℕ → List (List Bool) → Option (List (List Bool))
  | _, [] => none
  | b, s :: rest =>
      match succUTree (b - s.length) rest with
      | some rest' => some (s :: rest')
      | none =>
          match succBitStr b s with
          | some s' => some (s' :: minUTree rest.length (b - s'.length))
          | none => none

/-- `succUTree` on the empty tuple is `none`. -/
@[simp] theorem succUTree_nil (b : ℕ) : succUTree b [] = none := rfl

/-- Cons step equation for `succUTree`. -/
theorem succUTree_cons (b : ℕ) (s : List Bool) (rest : List (List Bool)) :
    succUTree b (s :: rest) =
      match succUTree (b - s.length) rest with
      | some rest' => some (s :: rest')
      | none =>
          match succBitStr b s with
          | some s' => some (s' :: minUTree rest.length (b - s'.length))
          | none => none := rfl

theorem succUTree_spec {b : ℕ} {t : List (List Bool)} (ht : bitsSum t ≤ b) :
    match succUTree b t with
    | none => ∀ u : List (List Bool), IsUTreeLeaf t.length b u → utLe u t
    | some t' =>
        IsUTreeLeaf t.length b t' ∧ utLt t t' ∧
          ∀ u : List (List Bool), IsUTreeLeaf t.length b u → utLt t u → utLe t' u := by
  induction t generalizing b with
  | nil =>
    intro u hu
    have : u = [] := List.eq_nil_of_length_eq_zero hu.1
    subst this; exact utLe_refl []
  | cons s rest ih =>
    have hs_le : s.length ≤ b := by simp only [bitsSum_cons] at ht; omega
    have hrest_le : bitsSum rest ≤ b - s.length := by simp only [bitsSum_cons] at ht; omega
    have hih := ih hrest_le
    simp only [succUTree]
    cases hrec : succUTree (b - s.length) rest with
    | some rest' =>
      rw [hrec] at hih
      obtain ⟨⟨hlen', hsum'⟩, hlt', hmin'⟩ := hih
      refine ⟨⟨by simp [hlen'], by simp only [bitsSum_cons]; omega⟩, ?_, ?_⟩
      · unfold utLt utCmp; rw [bitStrCmp_refl]; exact hlt'
      · intro u hu htu
        cases u with
        | nil => simp [IsUTreeLeaf] at hu
        | cons r rs =>
          simp only [utLt, utCmp] at htu
          simp only [utLe, utCmp]
          cases hsr : bitStrCmp s r <;> rw [hsr] at htu <;> dsimp only at htu ⊢
          · decide
          · rw [bitStrCmp_eq_eq_iff] at hsr; subst hsr
            have hrs : IsUTreeLeaf rest.length (b - s.length) rs :=
              ⟨by have h1 := hu.1; simp only [List.length_cons] at h1; omega,
               by have := hu.2; simp only [bitsSum_cons] at this; omega⟩
            exact hmin' rs hrs htu
          · exact absurd htu (by decide)
    | none =>
      rw [hrec] at hih
      have hsb := succBitStr_spec hs_le
      cases hsuc : succBitStr b s with
      | none =>
        rw [hsuc] at hsb
        intro u hu
        cases u with
        | nil => simp [IsUTreeLeaf] at hu
        | cons r rs =>
          have hr_le : r.length ≤ b := by have := hu.2; simp only [bitsSum_cons] at this; omega
          have hcmp := hsb r hr_le
          rw [bitStrLe_iff_lt_or_eq] at hcmp
          simp only [utLe, utCmp]
          rcases hcmp with hlt | rfl
          · rw [hlt]; dsimp only; decide
          · rw [bitStrCmp_refl]; dsimp only
            exact hih rs ⟨by have h1 := hu.1; simp only [List.length_cons] at h1; omega,
              by have := hu.2; simp only [bitsSum_cons] at this; omega⟩
      | some s' =>
        rw [hsuc] at hsb
        obtain ⟨hs'_le, hs_lt, hs_min⟩ := hsb
        have hmin_valid := isUTreeLeaf_minUTree rest.length (b - s'.length)
        refine ⟨⟨by simp [hmin_valid.1], by simp only [bitsSum_cons]; have := hmin_valid.2; omega⟩,
          ?_, ?_⟩
        · unfold utLt utCmp; rw [hs_lt]
        · intro u hu htu
          cases u with
          | nil => simp [IsUTreeLeaf] at hu
          | cons r rs =>
            have hr_le : r.length ≤ b := by have := hu.2; simp only [bitsSum_cons] at this; omega
            simp only [utLt, utCmp] at htu
            cases hsr : bitStrCmp s r <;> rw [hsr] at htu <;> dsimp only at htu
            · have hcmp := hs_min r hr_le hsr
              rw [bitStrLe_iff_lt_or_eq] at hcmp
              simp only [utLe, utCmp]
              rcases hcmp with hlt | rfl
              · rw [hlt]; dsimp only; decide
              · rw [bitStrCmp_refl]; dsimp only
                exact minUTree_le ⟨by have h1 := hu.1; simp only [List.length_cons] at h1; omega,
                  by have := hu.2; simp only [bitsSum_cons] at this; omega⟩
            · exfalso
              rw [bitStrCmp_eq_eq_iff] at hsr; subst hsr
              have hle := hih rs ⟨by have h1 := hu.1; simp only [List.length_cons] at h1; omega,
                by have := hu.2; simp only [bitsSum_cons] at this; omega⟩
              exact absurd htu ((not_utLt_iff_le _ _).mpr hle)
            · exact absurd htu (by decide)

/-- Weak order on `Option (List (List Bool))` where `none` represents `⊤`. -/
@[expose] def utOptLe : Option (List (List Bool)) → Option (List (List Bool)) → Prop
  | _, none => True
  | none, some _ => False
  | some u, some v => utLe u v

/-- Decidable Boolean check for `utOptLe`. -/
@[expose] def utOptLeBool : Option (List (List Bool)) → Option (List (List Bool)) → Bool
  | _, none => true
  | none, some _ => false
  | some u, some v => decide (utCmp u v ≠ .gt)

theorem utOptLeBool_eq_true_iff (a b : Option (List (List Bool))) :
    utOptLeBool a b = true ↔ utOptLe a b := by
  cases a <;> cases b <;> simp [utOptLeBool, utOptLe, utLe]

/-- Minimum of two optional progress measures (`none = ⊤`). -/
@[expose] def utOptMin (a b : Option (List (List Bool))) : Option (List (List Bool)) :=
  if utOptLeBool a b then a else b

/-- Maximum of two optional progress measures (`none = ⊤`). -/
@[expose] def utOptMax (a b : Option (List (List Bool))) : Option (List (List Bool)) :=
  if utOptLeBool a b then b else a

/-- `none` (`⊤`) is the identity of `utOptMin` on the right. -/
@[simp] theorem utOptMin_none_right (a : Option (List (List Bool))) :
    utOptMin a none = a := by
  simp [utOptMin, utOptLeBool]

/-- `utOptMin a b` equals `a` when `utOptLeBool a b = true`. -/
theorem utOptMin_of_leBool_true {a b : Option (List (List Bool))} (h : utOptLeBool a b = true) :
    utOptMin a b = a := by
  simp [utOptMin, h]

/-- `utOptMin a b` equals `b` when `utOptLeBool a b = false`. -/
theorem utOptMin_of_leBool_false {a b : Option (List (List Bool))} (h : utOptLeBool a b = false) :
    utOptMin a b = b := by
  simp [utOptMin, h]

/-- `utOptMin a b` is either `a` or `b`. -/
theorem utOptMin_eq_left_or_right (a b : Option (List (List Bool))) :
    utOptMin a b = a ∨ utOptMin a b = b := by
  unfold utOptMin; split_ifs <;> simp

/-- `utOptMax a b` equals `b` when `utOptLeBool a b = true`. -/
theorem utOptMax_of_leBool_true {a b : Option (List (List Bool))} (h : utOptLeBool a b = true) :
    utOptMax a b = b := by
  simp [utOptMax, h]

/-- `utOptMax a b` equals `a` when `utOptLeBool a b = false`. -/
theorem utOptMax_of_leBool_false {a b : Option (List (List Bool))} (h : utOptLeBool a b = false) :
    utOptMax a b = a := by
  simp [utOptMax, h]

/-- `utOptMax a b` is either `a` or `b`. -/
theorem utOptMax_eq_left_or_right (a b : Option (List (List Bool))) :
    utOptMax a b = a ∨ utOptMax a b = b := by
  unfold utOptMax; split_ifs <;> simp

theorem utOptLe_refl (a : Option (List (List Bool))) : utOptLe a a := by
  cases a with
  | none => trivial
  | some u => exact utLe_refl u

theorem utOptLe_trans {a b c : Option (List (List Bool))}
    (h1 : utOptLe a b) (h2 : utOptLe b c) : utOptLe a c := by
  cases a <;> cases b <;> cases c <;> simp only [utOptLe] at h1 h2 ⊢
  · exact utLe_trans h1 h2

theorem utOptLe_antisymm {a b : Option (List (List Bool))}
    (h1 : utOptLe a b) (h2 : utOptLe b a) : a = b := by
  cases a <;> cases b <;> simp only [utOptLe] at h1 h2
  · rfl
  · exact congrArg some (utLe_antisymm h1 h2)

theorem utOptLe_total (a b : Option (List (List Bool))) : utOptLe a b ∨ utOptLe b a := by
  cases a with
  | none => exact Or.inr trivial
  | some u =>
    cases b with
    | none => exact Or.inl trivial
    | some v =>
      change utLe u v ∨ utLe v u
      unfold utLe
      cases h : utCmp u v with
      | lt => left; decide
      | eq => left; decide
      | gt => right; rw [utCmp_eq_gt_iff] at h; rw [h]; decide

theorem utOptMin_le_left (a b : Option (List (List Bool))) : utOptLe (utOptMin a b) a := by
  unfold utOptMin
  split_ifs with h
  · exact utOptLe_refl a
  · rcases utOptLe_total a b with hab | hba
    · exact absurd ((utOptLeBool_eq_true_iff a b).mpr hab) h
    · exact hba

theorem utOptMin_le_right (a b : Option (List (List Bool))) : utOptLe (utOptMin a b) b := by
  unfold utOptMin
  split_ifs with h
  · exact (utOptLeBool_eq_true_iff a b).mp h
  · exact utOptLe_refl b

theorem le_utOptMin_iff {x a b : Option (List (List Bool))} :
    utOptLe x (utOptMin a b) ↔ utOptLe x a ∧ utOptLe x b := by
  constructor
  · intro h; exact ⟨utOptLe_trans h (utOptMin_le_left a b), utOptLe_trans h (utOptMin_le_right a b)⟩
  · rintro ⟨ha, hb⟩; unfold utOptMin; split_ifs <;> assumption

theorem left_le_utOptMax (a b : Option (List (List Bool))) : utOptLe a (utOptMax a b) := by
  unfold utOptMax
  split_ifs with h
  · exact (utOptLeBool_eq_true_iff a b).mp h
  · exact utOptLe_refl a

theorem right_le_utOptMax (a b : Option (List (List Bool))) : utOptLe b (utOptMax a b) := by
  unfold utOptMax
  split_ifs with h
  · exact utOptLe_refl b
  · rcases utOptLe_total a b with hab | hba
    · exact absurd ((utOptLeBool_eq_true_iff a b).mpr hab) h
    · exact hba

theorem utOptMax_le_iff {x a b : Option (List (List Bool))} :
    utOptLe (utOptMax a b) x ↔ utOptLe a x ∧ utOptLe b x := by
  constructor
  · intro h; exact ⟨utOptLe_trans (left_le_utOptMax a b) h, utOptLe_trans (right_le_utOptMax a b) h⟩
  · rintro ⟨ha, hb⟩; unfold utOptMax; split_ifs <;> assumption

/-- Validity predicate for an optional progress measure in `UTree h b ∪ {⊤}`. -/
@[expose] def IsUTreeOpt (h b : ℕ) : Option (List (List Bool)) → Prop
  | none => True
  | some t => IsUTreeLeaf h b t

/-- Progress-measure domination relation `t ≤_p s` (even `p`) or `t <_p s` (odd `p`) at height `h`,
comparing the prefix of length `h - p / 2` (all odd priorities `≥ p`). -/
@[expose] def progLe (h p : ℕ) : Option (List (List Bool)) → Option (List (List Bool)) → Prop
  | _, none => True
  | none, some _ => False
  | some t, some s =>
      let k := h - p / 2
      if p % 2 = 0 then utLe (t.take k) (s.take k) else utLt (t.take k) (s.take k)

/-- Every value is `progLe`-below `none` (`⊤`). -/
@[simp] theorem progLe_none_right (h p : ℕ) (a : Option (List (List Bool))) :
    progLe h p a none := trivial

/-- `none` (`⊤`) is never `progLe`-below a finite value `some s`. -/
@[simp] theorem progLe_none_some (h p : ℕ) (s : List (List Bool)) :
    ¬ progLe h p none (some s) := id

/-- Characterization of `progLe` on finite values at an even priority. -/
theorem progLe_some_some_even {h p : ℕ} (hp : p % 2 = 0) (t s : List (List Bool)) :
    progLe h p (some t) (some s) ↔ utLe (t.take (h - p / 2)) (s.take (h - p / 2)) := by
  simp [progLe, hp]

/-- Characterization of `progLe` on finite values at an odd priority. -/
theorem progLe_some_some_odd {h p : ℕ} (hp : p % 2 ≠ 0) (t s : List (List Bool)) :
    progLe h p (some t) (some s) ↔ utLt (t.take (h - p / 2)) (s.take (h - p / 2)) := by
  simp [progLe, hp]

/-- Exact polynomial-time progress-measure lift `liftVal h b p t`: the least element `s` of
`UTree h b ∪ {⊤}` satisfying `progLe h p t s`. -/
@[expose] def liftVal (h b p : ℕ) : Option (List (List Bool)) → Option (List (List Bool))
  | none => none
  | some t =>
      let k := h - p / 2
      if p % 2 = 0 then
        let pref := t.take k
        some (pref ++ minUTree (h - k) (b - bitsSum pref))
      else
        match succUTree b (t.take k) with
        | none => none
        | some pref' => some (pref' ++ minUTree (h - k) (b - bitsSum pref'))

/-- Lifting `none` (`⊤`) returns `none`. -/
@[simp] theorem liftVal_none (h b p : ℕ) : liftVal h b p none = none := rfl

/-- Exact lift formula on `some t` at an even priority. -/
theorem liftVal_some_even {h b p : ℕ} (hp : p % 2 = 0) (t : List (List Bool)) :
    liftVal h b p (some t) =
      let k := h - p / 2
      let pref := t.take k
      some (pref ++ minUTree (h - k) (b - bitsSum pref)) := by
  simp [liftVal, hp]

/-- Exact lift formula on `some t` at an odd priority. -/
theorem liftVal_some_odd {h b p : ℕ} (hp : p % 2 ≠ 0) (t : List (List Bool)) :
    liftVal h b p (some t) =
      let k := h - p / 2
      (succUTree b (t.take k)).map fun pref' ↦
        pref' ++ minUTree (h - k) (b - bitsSum pref') := by
  simp only [liftVal, hp, ↓reduceIte]
  cases succUTree b (t.take (h - p / 2)) <;> rfl

theorem liftVal_valid {h b p : ℕ} {t : Option (List (List Bool))} (ht : IsUTreeOpt h b t) :
    IsUTreeOpt h b (liftVal h b p t) := by
  cases t with
  | none => trivial
  | some l =>
    simp only [liftVal]
    have hkl : (l.take (h - p / 2)).length = h - p / 2 := by
      rw [List.length_take, ht.1]; omega
    have hksum : bitsSum (l.take (h - p / 2)) ≤ b := (bitsSum_take_le _ l).trans ht.2
    split_ifs with hev
    · have hm := isUTreeLeaf_minUTree (h - (h - p / 2)) (b - bitsSum (l.take (h - p / 2)))
      refine ⟨by simp [hkl, hm.1], ?_⟩
      rw [bitsSum_append]; have := hm.2; omega
    · have hs := succUTree_spec hksum
      cases hsu : succUTree b (l.take (h - p / 2)) with
      | none => trivial
      | some pref' =>
        rw [hsu] at hs
        have hm := isUTreeLeaf_minUTree (h - (h - p / 2)) (b - bitsSum pref')
        refine ⟨by simp [hs.1.1, hkl, hm.1], ?_⟩
        rw [bitsSum_append]; have := hm.2; have := hs.1.2; omega

/-- **Galois connection for `liftVal`:** for all valid `t, s ∈ UTree h b ∪ {⊤}`,
`liftVal h b p t ≤ s ↔ progLe h p t s`. -/
theorem utOptLe_liftVal_iff {h b p : ℕ} {t s : Option (List (List Bool))}
    (ht : IsUTreeOpt h b t) (hs : IsUTreeOpt h b s) :
    utOptLe (liftVal h b p t) s ↔ progLe h p t s := by
  cases s with
  | none => simp [utOptLe, progLe]
  | some sl =>
    cases t with
    | none => simp [liftVal, utOptLe, progLe]
    | some tl =>
      let k := h - p / 2
      have htl_len : (tl.take k).length = k := by rw [List.length_take, ht.1]; omega
      have hsl_len : (sl.take k).length = k := by rw [List.length_take, hs.1]; omega
      have htl_sum : bitsSum (tl.take k) ≤ b := (bitsSum_take_le k tl).trans ht.2
      have hsl_split : sl = sl.take k ++ sl.drop k := (List.take_append_drop k sl).symm
      have hsl_drop_valid : IsUTreeLeaf (h - k) (b - bitsSum (sl.take k)) (sl.drop k) := by
        refine ⟨by simp [hs.1], ?_⟩
        have hsum := bitsSum_append (sl.take k) (sl.drop k)
        rw [List.take_append_drop] at hsum
        have := hs.2; omega
      simp only [liftVal, progLe]
      by_cases hev : p % 2 = 0
      · simp only [hev, ↓reduceIte]
        change utLe (tl.take k ++ minUTree (h - k) (b - bitsSum (tl.take k))) sl ↔
          utLe (tl.take k) (sl.take k)
        constructor
        · intro hle
          rw [hsl_split] at hle
          exact utLe_append_of_le (by rw [htl_len, hsl_len]) hle
        · intro hle
          rw [utLe_iff_lt_or_eq] at hle
          rw [hsl_split]
          rcases hle with hlt | heq
          · exact (utLe_iff_lt_or_eq _ _).mpr
              (Or.inl (utLt_append_of_lt (by rw [htl_len, hsl_len]) hlt))
          · rw [heq, utLe, utCmp_append_same]
            exact minUTree_le hsl_drop_valid
      · simp only [hev, ↓reduceIte]
        have hspec := succUTree_spec htl_sum
        cases hsu : succUTree b (tl.take k) with
        | none =>
          rw [hsu] at hspec
          simp only [utOptLe, false_iff]
          have hle := hspec (sl.take k)
            ⟨by rw [htl_len, hsl_len], (bitsSum_take_le k sl).trans hs.2⟩
          exact (not_utLt_iff_le _ _).mpr hle
        | some pref' =>
          rw [hsu] at hspec
          obtain ⟨⟨hplen', _⟩, hplt', hpmin'⟩ := hspec
          change utLe (pref' ++ minUTree (h - k) (b - bitsSum pref')) sl ↔
            utLt (tl.take k) (sl.take k)
          constructor
          · intro hle
            rw [hsl_split] at hle
            have hle_pref := utLe_append_of_le (by rw [hplen', htl_len, hsl_len]) hle
            exact utLt_of_lt_of_le hplt' hle_pref
          · intro hlt
            have hle_pref := hpmin' (sl.take k)
              ⟨by rw [htl_len, hsl_len], (bitsSum_take_le k sl).trans hs.2⟩ hlt
            rw [utLe_iff_lt_or_eq] at hle_pref
            rw [hsl_split]
            rcases hle_pref with hlt' | heq
            · exact (utLe_iff_lt_or_eq _ _).mpr
                (Or.inl (utLt_append_of_lt (by rw [hplen', htl_len, hsl_len]) hlt'))
            · rw [heq, utLe, utCmp_append_same]
              exact minUTree_le hsl_drop_valid

theorem liftVal_mono {h b p : ℕ} {t₁ t₂ : Option (List (List Bool))}
    (ht₁ : IsUTreeOpt h b t₁) (ht₂ : IsUTreeOpt h b t₂) (h12 : utOptLe t₁ t₂) :
    utOptLe (liftVal h b p t₁) (liftVal h b p t₂) := by
  have hv₂ : IsUTreeOpt h b (liftVal h b p t₂) := liftVal_valid (p := p) ht₂
  rw [utOptLe_liftVal_iff ht₁ hv₂]
  have h2 : progLe h p t₂ (liftVal h b p t₂) :=
    (utOptLe_liftVal_iff (p := p) ht₂ hv₂).mp (utOptLe_refl _)
  cases hl : liftVal h b p t₂ with
  | none => trivial
  | some sl =>
    cases t₁ with
    | none =>
      cases t₂ with
      | none => simp [liftVal] at hl
      | some _ => exact False.elim h12
    | some l₁ =>
      cases t₂ with
      | none => simp [liftVal] at hl
      | some l₂ =>
        rw [hl] at h2
        simp only [progLe] at h2 ⊢
        change utLe l₁ l₂ at h12
        have htake : utLe (l₁.take (h - p / 2)) (l₂.take (h - p / 2)) :=
          utLe_take_of_le (r' := l₁.length + l₂.length) (by rw [ht₁.1]; omega)
            (by simpa [List.take_of_length_le, ht₁.1, ht₂.1] using h12)
        split_ifs at h2 ⊢
        · exact utLe_trans htake h2
        · exact utLt_of_le_of_lt htake h2

/-! ### Exact Enumeration and Cardinality Bounds of `UTree h b` -/

/-- Prepend a single bit `bit` to the head bitstring of a nonempty tuple. -/
@[expose] def prependHeadBit (bit : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | s :: ts => (bit :: s) :: ts

/-- Prepending a head bit to `[]` yields `[]`. -/
@[simp] theorem prependHeadBit_nil (bit : Bool) : prependHeadBit bit [] = [] := rfl

/-- Prepending a head bit to `s :: ts` yields `(bit :: s) :: ts`. -/
@[simp] theorem prependHeadBit_cons (bit : Bool) (s : List Bool) (ts : List (List Bool)) :
    prependHeadBit bit (s :: ts) = (bit :: s) :: ts := rfl

/-- Enumeration of all leaves in `UTree h b`, via the 3-way decomposition
`UTree (h + 1) (b + 1) = ([] :: UTree h (b + 1)) ⊔ (false :: UTree (h + 1) b) ⊔
(true :: UTree (h + 1) b)`. -/
@[expose] def utList : ℕ → ℕ → List (List (List Bool))
  | 0, _ => [[]]
  | h + 1, 0 => [List.replicate (h + 1) []]
  | h + 1, b + 1 =>
      (utList h (b + 1)).map ([] :: ·) ++
      (utList (h + 1) b).map (prependHeadBit false) ++
      (utList (h + 1) b).map (prependHeadBit true)

theorem mem_utList_iff (h b : ℕ) (t : List (List Bool)) :
    t ∈ utList h b ↔ IsUTreeLeaf h b t := by
  induction h generalizing b t with
  | zero =>
    simp only [utList, List.mem_singleton, IsUTreeLeaf]
    constructor
    · rintro rfl; exact ⟨rfl, Nat.zero_le _⟩
    · intro h; exact List.eq_nil_of_length_eq_zero h.1
  | succ h ih_h =>
    induction b generalizing t with
    | zero =>
      simp only [utList, List.mem_singleton, IsUTreeLeaf]
      constructor
      · rintro rfl
        exact ⟨by simp, by simp [bitsSum, List.map_replicate]⟩
      · rintro ⟨hlen, hsum⟩
        refine List.eq_replicate_iff.mpr ⟨hlen, fun x hx ↦ ?_⟩
        have hxle : x.length ≤ bitsSum t := le_sum_of_mem_nat (List.mem_map.mpr ⟨x, hx, rfl⟩)
        exact List.eq_nil_of_length_eq_zero (by omega)
    | succ b ih_b =>
      simp only [utList, List.mem_append, List.mem_map]
      constructor
      · rintro ((⟨ts, hts, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
        · obtain ⟨hlen, hsum⟩ := (ih_h (b + 1) ts).mp hts
          exact ⟨by simp [hlen], by simpa [bitsSum_cons] using hsum⟩
        · obtain ⟨hlen, hsum⟩ := (ih_b u).mp hu
          cases u with
          | nil => simp at hlen
          | cons s ts =>
            exact ⟨by simp only [prependHeadBit, List.length_cons] at hlen ⊢; exact hlen,
              by simp only [prependHeadBit, bitsSum_cons, List.length_cons] at hsum ⊢; omega⟩
        · obtain ⟨hlen, hsum⟩ := (ih_b u).mp hu
          cases u with
          | nil => simp at hlen
          | cons s ts =>
            exact ⟨by simp only [prependHeadBit, List.length_cons] at hlen ⊢; exact hlen,
              by simp only [prependHeadBit, bitsSum_cons, List.length_cons] at hsum ⊢; omega⟩
      · rintro ⟨hlen, hsum⟩
        cases t with
        | nil => simp at hlen
        | cons s ts =>
          cases s with
          | nil =>
            left; left
            refine ⟨ts, (ih_h (b + 1) ts).mpr ⟨by simp at hlen; omega, ?_⟩, rfl⟩
            simpa [bitsSum_cons] using hsum
          | cons bit bs =>
            cases bit with
            | false =>
              left; right
              refine ⟨bs :: ts, (ih_b (bs :: ts)).mpr ⟨by simpa using hlen, ?_⟩, rfl⟩
              simp only [bitsSum_cons, List.length_cons] at hsum ⊢; omega
            | true =>
              right
              refine ⟨bs :: ts, (ih_b (bs :: ts)).mpr ⟨by simpa using hlen, ?_⟩, rfl⟩
              simp only [bitsSum_cons, List.length_cons] at hsum ⊢; omega

/-- **Pascal cardinality bound (Jurdziński–Lazić 2017):**
`|UTree h b| ≤ 2 ^ b * Nat.choose (b + h) h`. -/
theorem utList_length_le_choose (h b : ℕ) :
    (utList h b).length ≤ 2 ^ b * Nat.choose (b + h) h := by
  induction h generalizing b with
  | zero => simp [utList, Nat.one_le_pow]
  | succ h ih_h =>
    induction b with
    | zero => simp [utList]
    | succ b ih_b =>
      simp only [utList, List.length_append, List.length_map]
      have h1 := ih_h (b + 1)
      have h2 := ih_b
      have hchoose : Nat.choose (b + 1 + (h + 1)) (h + 1) =
          Nat.choose (b + 1 + h) h + Nat.choose (b + 1 + h) (h + 1) := by
        rw [show b + 1 + (h + 1) = (b + 1 + h) + 1 by omega, Nat.choose_succ_succ]
      rw [show b + (h + 1) = b + 1 + h by omega] at h2
      rw [hchoose, Nat.mul_add, pow_succ']
      rw [pow_succ'] at h1
      linarith

private theorem nat_choose_le_pow (n k : ℕ) : Nat.choose n k ≤ n ^ k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ, pow_succ']
      have h1 : Nat.choose n k ≤ (n + 1) ^ k := (ih k).trans (Nat.pow_le_pow_left (by omega) k)
      have h2 : Nat.choose n (k + 1) ≤ n * (n + 1) ^ k := by
        calc Nat.choose n (k + 1) ≤ n ^ (k + 1) := ih (k + 1)
          _ = n * n ^ k := pow_succ' n k
          _ ≤ n * (n + 1) ^ k := Nat.mul_le_mul_left n (Nat.pow_le_pow_left (by omega) k)
      linarith

/-- Fixed-height polynomial cardinality bound `|UTree h b| ≤ 2 ^ b * (b + h + 1) ^ h`. -/
theorem utList_length_le_poly (h b : ℕ) :
    (utList h b).length ≤ 2 ^ b * (b + h + 1) ^ h := by
  have h1 := utList_length_le_choose h b
  have h2 : Nat.choose (b + h) h ≤ (b + h + 1) ^ h :=
    (nat_choose_le_pow (b + h) h).trans (Nat.pow_le_pow_left (by omega) h)
  exact h1.trans (Nat.mul_le_mul_left _ h2)

private theorem choose_le_qpoly_aux (h b : ℕ) :
    Nat.choose (b + h) h ≤ (2 ^ b + 1) ^ (Nat.log 2 (h + 1) + 3) := by
  by_cases hb0 : b = 0
  · subst hb0; simp [Nat.one_le_pow]
  by_cases hh0 : h = 0
  · subst hh0; simp [Nat.one_le_pow]
  have hh_pos : 1 ≤ h := Nat.pos_of_ne_zero hh0
  have hlog : h ≤ 2 ^ (Nat.log 2 (h + 1) + 1) := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (h + 1)
    omega
  by_cases hle : b ≤ h
  · have hc : Nat.choose (b + h) h ≤ (2 * h) ^ b := by
      rw [show b + h = h + b by omega, Nat.choose_symm_add]
      exact (nat_choose_le_pow (h + b) b).trans (Nat.pow_le_pow_left (by omega) b)
    have h2h : 2 * h ≤ 2 ^ (Nat.log 2 (h + 1) + 2) := by
      rw [pow_succ']; omega
    calc Nat.choose (b + h) h
        ≤ (2 * h) ^ b := hc
      _ ≤ (2 ^ (Nat.log 2 (h + 1) + 2)) ^ b := Nat.pow_le_pow_left h2h b
      _ = (2 ^ b) ^ (Nat.log 2 (h + 1) + 2) := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (2 ^ b + 1) ^ (Nat.log 2 (h + 1) + 2) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 ^ b + 1) ^ (Nat.log 2 (h + 1) + 3) :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  · let q := b / h
    have hqh_le : q * h ≤ b := Nat.div_mul_le_self b h
    have hb_lt : b < (q + 1) * h := by
      have hdm := Nat.div_add_mod b h
      have hmod := Nat.mod_lt b hh_pos
      have hmul : (q + 1) * h = q * h + h := by ring
      have hcomm : h * q = q * h := Nat.mul_comm h q
      dsimp only [q] at hmul hcomm ⊢; linarith
    have hq_pow : q + 1 ≤ 2 ^ q := by
      clear hqh_le hb_lt
      induction q with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ']
        have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        omega
    have h2h : 2 * h ≤ 2 ^ (Nat.log 2 (h + 1) + 2) := by rw [pow_succ']; omega
    have hc : Nat.choose (b + h) h ≤ (2 * b) ^ h :=
      (nat_choose_le_pow (b + h) h).trans (Nat.pow_le_pow_left (by omega) h)
    have hstep1 : (2 * b) ^ h ≤ (2 * h) ^ h * (q + 1) ^ h := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by nlinarith) h
    have hstep2 : (2 * h) ^ h ≤ (2 ^ b) ^ (Nat.log 2 (h + 1) + 2) := by
      calc (2 * h) ^ h
          ≤ (2 ^ (Nat.log 2 (h + 1) + 2)) ^ h := Nat.pow_le_pow_left h2h h
        _ = (2 ^ h) ^ (Nat.log 2 (h + 1) + 2) := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (2 ^ b) ^ (Nat.log 2 (h + 1) + 2) :=
              Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) _
    have hstep3 : (q + 1) ^ h ≤ 2 ^ b := by
      calc (q + 1) ^ h
          ≤ (2 ^ q) ^ h := Nat.pow_le_pow_left hq_pow h
        _ = 2 ^ (q * h) := (pow_mul 2 q h).symm
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hqh_le
    calc Nat.choose (b + h) h
        ≤ (2 * h) ^ h * (q + 1) ^ h := hc.trans hstep1
      _ ≤ (2 ^ b) ^ (Nat.log 2 (h + 1) + 2) * 2 ^ b := Nat.mul_le_mul hstep2 hstep3
      _ = (2 ^ b) ^ (Nat.log 2 (h + 1) + 3) := (pow_succ (2 ^ b) _).symm
      _ ≤ (2 ^ b + 1) ^ (Nat.log 2 (h + 1) + 3) := Nat.pow_le_pow_left (by omega) _

/-- **Quasi-polynomial cardinality bound (Jurdziński–Lazić 2017):**
`|UTree h b| ≤ (2 ^ b + 1) ^ (Nat.log 2 (h + 1) + 4)`. -/
theorem utList_length_le_qpoly (h b : ℕ) :
    (utList h b).length ≤ (2 ^ b + 1) ^ (Nat.log 2 (h + 1) + 4) := by
  calc (utList h b).length
      ≤ 2 ^ b * Nat.choose (b + h) h := utList_length_le_choose h b
    _ ≤ (2 ^ b + 1) * (2 ^ b + 1) ^ (Nat.log 2 (h + 1) + 3) :=
          Nat.mul_le_mul (by omega) (choose_le_qpoly_aux h b)
    _ = (2 ^ b + 1) ^ (Nat.log 2 (h + 1) + 4) := (pow_succ' (2 ^ b + 1) _).symm

end Papers.arxiv_2310_13498
