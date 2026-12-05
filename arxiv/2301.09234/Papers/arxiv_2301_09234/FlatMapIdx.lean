module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Data.List.Basic

/-!
# Two-Way Indexing Helpers for `List.flatMap`

This module defines the mutually inverse index maps `flatMapPos` and `flatMapIdx` between flat
positions in `L.flatMap F` and two-dimensional `(chunk, offset)` coordinates, used by the
Chytil–Jákl transducer composition proof in `Composition.lean`.

## Main definitions

* `Papers.arxiv_2301_09234.flatMapPos`: map a flat index `j` in `L.flatMap F` to `(t, idx)`.
* `Papers.arxiv_2301_09234.flatMapIdx`: map `(t, idx)` back to a flat index in `L.flatMap F`.

## Main results

* `Papers.arxiv_2301_09234.flatMapPos_spec`: coordinate bounds and element lookup.
* `Papers.arxiv_2301_09234.flatMapPos_flatMapIdx`, `flatMapIdx_flatMapPos`: mutual inversion.
* `Papers.arxiv_2301_09234.flatMapIdx_step_between`: stepping across empty chunks.
-/

public section

namespace Papers.arxiv_2301_09234

/-- Map a flat index `j` in `L.flatMap F` to `(chunkIndex, offsetInChunk)`. -/
def flatMapPos {α β : Type*} (F : α → List β) : List α → ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | a :: as, j =>
    if j < (F a).length then (0, j)
    else
      let r := flatMapPos F as (j - (F a).length)
      (r.1 + 1, r.2)

/-- Map `(chunkIndex, offsetInChunk)` to the corresponding flat index in `L.flatMap F`. -/
def flatMapIdx {α β : Type*} (F : α → List β) : List α → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | _ :: _, 0, idx => idx
  | a :: as, t + 1, idx => (F a).length + flatMapIdx F as t idx

/-- Specification of `flatMapPos`: bounds and element equality on `L.flatMap F`. -/
theorem flatMapPos_spec {α β : Type*} (F : α → List β) (L : List α) {j : ℕ}
    (hj : j < (L.flatMap F).length) :
    let r := flatMapPos F L j
    ∃ (ht : r.1 < L.length) (hidx : r.2 < (F L[r.1]).length),
      (L.flatMap F)[j] = (F L[r.1])[r.2] := by
  induction L generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append] at hj
    simp only [flatMapPos]
    by_cases hja : j < (F a).length
    · simp only [hja, ↓reduceIte]
      refine ⟨Nat.zero_lt_succ _, hja, ?_⟩
      simp only [List.flatMap_cons, List.getElem_append_left hja, List.getElem_cons_zero]
    · simp only [hja, ↓reduceIte]
      obtain ⟨ht, hidx, hget⟩ := ih (show j - (F a).length < (as.flatMap F).length by omega)
      refine ⟨Nat.succ_lt_succ ht, hidx, ?_⟩
      simp only [List.flatMap_cons, List.getElem_append_right (Nat.le_of_not_lt hja),
        List.getElem_cons_succ]
      exact hget

/-- `flatMapIdx` maps valid `(t, idx)` coordinates into bounds of `L.flatMap F`. -/
theorem flatMapIdx_lt {α β : Type*} (F : α → List β) (L : List α) {t idx : ℕ}
    (ht : t < L.length) (hidx : idx < (F L[t]).length) :
    flatMapIdx F L t idx < (L.flatMap F).length := by
  induction L generalizing t with
  | nil => simp at ht
  | cons a as ih =>
    cases t with
    | zero =>
      simp only [flatMapIdx, List.flatMap_cons, List.length_append]
      simp only [List.getElem_cons_zero] at hidx; omega
    | succ t' =>
      simp only [flatMapIdx, List.flatMap_cons, List.length_append]
      have := ih (by simp at ht; omega) (by simpa using hidx); omega

/-- `flatMapPos` is a left inverse of `flatMapIdx` on valid coordinates. -/
theorem flatMapPos_flatMapIdx {α β : Type*} (F : α → List β) (L : List α) {t idx : ℕ}
    (ht : t < L.length) (hidx : idx < (F L[t]).length) :
    flatMapPos F L (flatMapIdx F L t idx) = (t, idx) := by
  induction L generalizing t with
  | nil => simp at ht
  | cons a as ih =>
    cases t with
    | zero =>
      simp only [List.getElem_cons_zero] at hidx; simp [flatMapIdx, flatMapPos, hidx]
    | succ t' =>
      simp only [flatMapIdx, flatMapPos]
      have hnot : ¬((F a).length + flatMapIdx F as t' idx < (F a).length) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [ih (by simp at ht; omega) (by simpa using hidx)]

/-- `flatMapIdx` is a left inverse of `flatMapPos` on valid flat indices. -/
theorem flatMapIdx_flatMapPos {α β : Type*} (F : α → List β) (L : List α) {j : ℕ}
    (hj : j < (L.flatMap F).length) :
    flatMapIdx F L (flatMapPos F L j).1 (flatMapPos F L j).2 = j := by
  induction L generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append] at hj
    simp only [flatMapPos]
    by_cases hja : j < (F a).length
    · simp [hja, flatMapIdx]
    · simp only [hja, ↓reduceIte, flatMapIdx]
      rw [ih (show j - (F a).length < (as.flatMap F).length by omega)]; omega

/-- If all chunks before `t` are empty, `(t, 0)` has flat index `0`. -/
theorem flatMapIdx_eq_zero_of_all_empty {α β : Type*} (F : α → List β) (L : List α)
    {t : ℕ} (ht : t < L.length) (hempty : ∀ s (hs : s < t), (F (L[s]'(by omega))).length = 0) :
    flatMapIdx F L t 0 = 0 := by
  induction L generalizing t with
  | nil => simp at ht
  | cons a as ih =>
    cases t with
    | zero => rfl
    | succ t' =>
      simp only [flatMapIdx]
      have h0 : (F a).length = 0 := by simpa using hempty 0 (Nat.zero_lt_succ t')
      rw [h0, Nat.zero_add]
      exact ih (by simp at ht; omega) (fun s hs => by
        have := hempty (s + 1) (by omega); simpa using this)

/-- If all chunks after `t` are empty, the last element of chunk `t` is the last element overall. -/
theorem flatMapIdx_eq_last_of_all_empty {α β : Type*} (F : α → List β) (L : List α)
    {t : ℕ} (ht : t < L.length) (hpos : 0 < (F L[t]).length)
    (hempty : ∀ s, t < s → (hs : s < L.length) → (F L[s]).length = 0) :
    flatMapIdx F L t ((F L[t]).length - 1) + 1 = (L.flatMap F).length := by
  induction L generalizing t with
  | nil => simp at ht
  | cons a as ih =>
    cases t with
    | zero =>
      simp only [flatMapIdx, List.getElem_cons_zero, List.flatMap_cons, List.length_append]
      have has0 : (as.flatMap F).length = 0 := by
        rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
        intro x hx; obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
        have hlen := hempty (s + 1) (by omega) (by simp; omega)
        simp only [List.getElem_cons_succ] at hlen; exact List.length_eq_zero_iff.1 hlen
      simp only [List.getElem_cons_zero] at hpos; omega
    | succ t' =>
      simp only [flatMapIdx, List.getElem_cons_succ, List.flatMap_cons, List.length_append]
      have hrec := ih (by simp at ht; omega) (by simpa using hpos) (fun s hs1 hs2 => by
        have := hempty (s + 1) (by omega) (by simp; omega); simpa using this)
      omega

/-- If all chunks strictly between `t` and `t'` are empty, the end of `t` precedes the start of
`t'`. -/
theorem flatMapIdx_step_between {α β : Type*} (F : α → List β) (L : List α)
    {t t' : ℕ} (ht : t < t') (ht' : t' < L.length) (hpos : 0 < (F (L[t]'(by omega))).length)
    (hempty : ∀ s, t < s → (hs2 : s < t') → (F (L[s]'(by omega))).length = 0) :
    flatMapIdx F L t ((F (L[t]'(by omega))).length - 1) + 1 = flatMapIdx F L t' 0 := by
  induction L generalizing t t' with
  | nil => simp at ht'
  | cons a as ih =>
    cases t with
    | zero =>
      cases t' with
      | zero => omega
      | succ t₁ =>
        simp only [flatMapIdx, List.getElem_cons_zero]
        simp only [List.getElem_cons_zero] at hpos
        have hzero : flatMapIdx F as t₁ 0 = 0 :=
          flatMapIdx_eq_zero_of_all_empty F as (by simp at ht'; omega) (fun s hs => by
            have := hempty (s + 1) (by omega) (by omega); simpa using this)
        rw [hzero]; omega
    | succ t₀ =>
      cases t' with
      | zero => omega
      | succ t₁ =>
        simp only [flatMapIdx, List.getElem_cons_succ]
        have hrec := ih (t := t₀) (t' := t₁) (by omega) (by simp at ht'; omega)
          (by simpa using hpos) (fun s hs1 hs2 => by
            have := hempty (s + 1) (by omega) (by omega); simpa using this)
        omega

/-- Incrementing the offset within the same valid chunk increments the flat index by `1`. -/
theorem flatMapIdx_succ_same {α β : Type*} (F : α → List β) (L : List α)
    {t idx : ℕ} (ht : t < L.length) :
    flatMapIdx F L t (idx + 1) = flatMapIdx F L t idx + 1 := by
  induction L generalizing t with
  | nil => simp at ht
  | cons a as ih =>
    cases t with
    | zero => rfl
    | succ t' => simp only [flatMapIdx, ih (by simp at ht; omega)]; omega

/-- If `a` is the unique element of `L` satisfying `p`, then `L.find? p = some a`. -/
theorem list_find?_eq_some_of_unique {α : Type*} {L : List α} {p : α → Bool} {a : α}
    (ha : a ∈ L) (hpa : p a = true) (huniq : ∀ b ∈ L, p b = true → b = a) :
    L.find? p = some a := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.find?]
    cases hpx : p x with
    | true => rw [huniq x List.mem_cons_self hpx]
    | false =>
      have hne : a ≠ x := fun h => by rw [← h, hpa] at hpx; cases hpx
      exact ih ((List.mem_cons.1 ha).resolve_left hne)
        (fun b hb hpb => huniq b (List.mem_cons_of_mem x hb) hpb)

end Papers.arxiv_2301_09234
