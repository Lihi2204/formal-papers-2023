module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroto Fujimaru, Yuto Nakashima, Shunsuke
   Inenaga, "Tight bounds for the sensitivity of CDAWGs with left-end edits", arXiv:2303.01726,
   https://arxiv.org/abs/2303.01726. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01726.Prelims

import Mathlib.Data.Finset.Insert

/-!
# Alternating-Word Engine for CDAWG Lower-Bound Families

This module provides a unified combinatorial engine for strings of the form
`b^r (ab)^p c (ab)^q t`, where `a, b, c` are pairwise distinct, `r ≤ 2`, and `t` is either empty
or a single unique terminal symbol `[d]` distinct from `a, b, c`. These words simultaneously cover
the lower-bound families of Theorems 2, 4, 6 (Appendix A) and Theorem 7 (Section 6) of Fujimaru,
Nakashima, and Inenaga (`arXiv:2303.01726`).

## Main definitions

- `abPow`: the alternating word `(ab)^n`.
- `altWord`: the parameterized alternating family `b^r ++ (ab)^p ++ [c] ++ (ab)^q ++ t`.

## Main results

- `mem_maximal_altWord_forms`: every proper nonempty maximal substring of `altWord a b c r p q t`
  has the form `(ab)^i` (`i ≥ 1`) or `b(ab)^i` (`i ≥ 0`).
- `mem_rightExts_abPow_altWord` and `mem_rightExts_cons_b_abPow_altWord`: exact characterization
  of right-extension characters for `(ab)^i` and `b(ab)^i`.
- `not_mem_maximal_cons_b_of_r_zero` and `not_mem_maximal_abPow_of_gt`: non-maximality criteria
  used to pinpoint the exact maximal substring sets of all four lower-bound families.
- `outDegree_nil_altWord_nil` and `outDegree_nil_altWord_singleton`: root out-degrees (`3` and
  `4` respectively).
-/

public section

namespace Papers.arxiv_2303_01726

variable {α : Type*}

/-- The alternating string `(ab)^n`. -/
@[expose] def abPow (a b : α) : ℕ → List α
  | 0 => []
  | n + 1 => a :: b :: abPow a b n

/-- The parameterized alternating family `b^r ++ (ab)^p ++ [c] ++ (ab)^q ++ t`. -/
def altWord (a b c : α) (r p q : ℕ) (t : List α) : List α :=
  List.replicate r b ++ abPow a b p ++ [c] ++ abPow a b q ++ t

/-- Explicit concatenation form of `altWord a b c r p q t`. -/
theorem altWord_eq (a b c : α) (r p q : ℕ) (t : List α) :
    altWord a b c r p q t = List.replicate r b ++ abPow a b p ++ [c] ++ abPow a b q ++ t := by
  rfl

/-- `c` occurs in `altWord a b c r p q t`. -/
theorem c_mem_altWord (a b c : α) (r p q : ℕ) (t : List α) :
    c ∈ altWord a b c r p q t := by
  rw [altWord_eq]; simp

/-- `abPow a b 0 = []`. -/
@[simp]
theorem abPow_zero (a b : α) : abPow a b 0 = [] := rfl

/-- `abPow a b (n + 1) = a :: b :: abPow a b n`. -/
@[simp]
theorem abPow_succ (a b : α) (n : ℕ) : abPow a b (n + 1) = a :: b :: abPow a b n := rfl

/-- Length of `(ab)^n` is `2 * n`. -/
@[simp]
theorem length_abPow (a b : α) (n : ℕ) : (abPow a b n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]; omega

/-- Length of `altWord a b c r p q t`. -/
theorem length_altWord (a b c : α) (r p q : ℕ) (t : List α) :
    (altWord a b c r p q t).length = r + 2 * p + 1 + 2 * q + t.length := by
  rw [altWord_eq]; simp; omega

/-- `(ab)^{m + n} = (ab)^m ++ (ab)^n`. -/
theorem abPow_add (a b : α) (m n : ℕ) : abPow a b (m + n) = abPow a b m ++ abPow a b n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, abPow_succ, ih]
    rfl

/-- `(ab)^n ++ [a, b] = (ab)^{n+1}`. -/
theorem abPow_append_pair (a b : α) (n : ℕ) : abPow a b n ++ [a, b] = abPow a b (n + 1) := by
  simpa using (abPow_add a b n 1).symm

/-- Every element of `abPow a b n` is `a` or `b`. -/
theorem mem_abPow {a b x : α} {n : ℕ} (hx : x ∈ abPow a b n) : x = a ∨ x = b := by
  induction n with
  | zero => simp at hx
  | succ n ih =>
    simp only [abPow_succ, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx'
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ih hx'

/-- If `n ≥ 1`, `a ∈ abPow a b n` and `b ∈ abPow a b n`. -/
theorem mem_abPow_of_pos {a b : α} {n : ℕ} (hn : 1 ≤ n) :
    a ∈ abPow a b n ∧ b ∈ abPow a b n := by
  rcases n with _ | n'
  · omega
  · simp

/-- `abPow a b i <+: abPow a b n` whenever `i ≤ n`. -/
theorem abPow_isPrefix_abPow (a b : α) {i n : ℕ} (h : i ≤ n) :
    abPow a b i <+: abPow a b n :=
  ⟨abPow a b (n - i), by rw [← abPow_add, Nat.add_sub_of_le h]⟩

/-- `abPow a b i <:+ abPow a b n` whenever `i ≤ n`. -/
theorem abPow_isSuffix_abPow (a b : α) {i n : ℕ} (h : i ≤ n) :
    abPow a b i <:+ abPow a b n :=
  ⟨abPow a b (n - i), by rw [← abPow_add, Nat.sub_add_cancel h]⟩

/-- `b :: abPow a b i <:+ abPow a b n` whenever `i < n`. -/
theorem cons_b_abPow_isSuffix_abPow (a b : α) {i n : ℕ} (h : i < n) :
    b :: abPow a b i <:+ abPow a b n := by
  rcases abPow_isSuffix_abPow a b h with ⟨p, hp⟩
  exact ⟨p ++ [a], by simpa [List.append_assoc] using hp⟩

/-- `abPow a b i ++ [a] <+: abPow a b n` whenever `i < n`. -/
theorem abPow_append_a_isPrefix_abPow (a b : α) {i n : ℕ} (h : i < n) :
    abPow a b i ++ [a] <+: abPow a b n := by
  rcases abPow_isPrefix_abPow a b h with ⟨s, hs⟩
  rw [← abPow_append_pair] at hs
  exact ⟨b :: s, by simpa [List.append_assoc] using hs⟩

/-- `(abPow a b n).getLast? = some b` when `1 ≤ n`. -/
theorem getLast?_abPow {a b : α} {n : ℕ} (hn : 1 ≤ n) :
    (abPow a b n).getLast? = some b := by
  rcases n with _ | n'
  · omega
  · rw [← abPow_append_pair]
    simp

/-- `[a, a]` is not a substring of `abPow a b n` when `a ≠ b`. -/
theorem not_aa_isInfix_abPow {a b : α} (hab : a ≠ b) (n : ℕ) :
    ¬([a, a] <:+: abPow a b n) := by
  induction n with
  | zero =>
    rintro ⟨p, s, h⟩
    have := congrArg List.length h
    simp at this
  | succ n ih =>
    intro h
    rcases isInfix_cons_iff.mp h with hp | h1
    · rcases hp with ⟨s, hs⟩
      exact hab (List.cons.inj (List.cons.inj hs).2).1
    · rcases isInfix_cons_iff.mp h1 with hp2 | h2
      · rcases hp2 with ⟨s, hs⟩
        exact hab (List.cons.inj hs).1
      · exact ih h2

/-- `[b, b]` is not a substring of `abPow a b n` when `a ≠ b`. -/
theorem not_bb_isInfix_abPow {a b : α} (hab : a ≠ b) (n : ℕ) :
    ¬([b, b] <:+: abPow a b n) := by
  induction n with
  | zero =>
    rintro ⟨p, s, h⟩
    have := congrArg List.length h
    simp at this
  | succ n ih =>
    intro h
    rcases isInfix_cons_iff.mp h with hp | h1
    · rcases hp with ⟨s, hs⟩
      exact hab (List.cons.inj hs).1.symm
    · rcases isInfix_cons_iff.mp h1 with hp2 | h2
      · rcases hp2 with ⟨s, hs⟩
        rcases n with _ | n'
        · have := congrArg List.length hs; simp at this
        · exact hab (List.cons.inj (List.cons.inj hs).2).1.symm
      · exact ih h2

/-- Any occurrence of `a` inside `abPow a b n` is immediately followed by `b`. -/
theorem next_eq_b_of_abPow_split {a b : α} (hab : a ≠ b) {n : ℕ} {p s : List α}
    (h : p ++ [a] ++ s = abPow a b n) : ∃ s', s = b :: s' := by
  induction n generalizing p with
  | zero =>
    have := congrArg List.length h; simp at this
  | succ n ih =>
    rcases p with _ | ⟨p₀, _ | ⟨p₁, p'⟩⟩
    · simp only [List.nil_append, List.singleton_append, abPow_succ, List.cons.injEq] at h
      exact ⟨abPow a b n, h.2⟩
    · simp only [List.cons_append, List.nil_append, abPow_succ, List.cons.injEq] at h
      exact (hab h.2.1).elim
    · simp only [List.cons_append, abPow_succ, List.cons.injEq] at h
      exact ih h.2.2

/-- Any occurrence of `b` inside `abPow a b n` is immediately preceded by `a`. -/
theorem prev_eq_a_of_abPow_split {a b : α} (hab : a ≠ b) {n : ℕ} {p s : List α}
    (h : p ++ [b] ++ s = abPow a b n) : ∃ p', p = p' ++ [a] := by
  induction n generalizing p with
  | zero =>
    have := congrArg List.length h; simp at this
  | succ n ih =>
    rcases p with _ | ⟨p₀, _ | ⟨p₁, p'⟩⟩
    · simp only [List.nil_append, List.singleton_append, abPow_succ, List.cons.injEq] at h
      exact (hab h.1.symm).elim
    · simp only [List.cons_append, List.nil_append, abPow_succ, List.cons.injEq] at h
      exact ⟨[], by simp [h.1]⟩
    · simp only [List.cons_append, abPow_succ, List.cons.injEq] at h
      obtain ⟨p'', hp''⟩ := ih h.2.2
      exact ⟨p₀ :: p₁ :: p'', by simp [hp'']⟩

/-- Classification of alternating `{a, b}`-strings ending in `b`: any nonempty `u` over `{a, b}`
containing neither `[a, a]` nor `[b, b]` and ending in `b` equals `(ab)^i` (`i ≥ 1`) or
`b(ab)^i` (`i ≥ 0`). -/
theorem eq_abPow_or_cons_abPow {a b : α} (hab : a ≠ b) :
    ∀ u : List α, u ≠ [] → (∀ x ∈ u, x = a ∨ x = b) →
      ¬([a, a] <:+: u) → ¬([b, b] <:+: u) → u.getLast? = some b →
      (∃ i, 1 ≤ i ∧ u = abPow a b i) ∨ (∃ i, u = b :: abPow a b i) := by
  intro u
  induction hlen : u.length using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    intro hne hmem hnaa hnbb hlast
    rcases u with _ | ⟨x, _ | ⟨y, tl⟩⟩
    · exact (hne rfl).elim
    · have hxb : x = b := Option.some.inj (by simpa using hlast)
      subst x
      exact Or.inr ⟨0, rfl⟩
    · have hx : x = a ∨ x = b := hmem x List.mem_cons_self
      have hy : y = a ∨ y = b := hmem y (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases hx with hxa | hxb
      · subst x
        rcases hy with hya | hyb
        · subst y
          exact (hnaa ⟨[], tl, rfl⟩).elim
        · subst y
          rcases tl with _ | ⟨z, tl'⟩
          · exact Or.inl ⟨1, le_rfl, rfl⟩
          · have hlt : (z :: tl').length < k := by
              simp only [List.length_cons] at hlen ⊢; omega
            have hsub := ih (z :: tl').length hlt (z :: tl') rfl
              (List.cons_ne_nil _ _)
              (fun w hw ↦ hmem w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
              (fun h ↦ hnaa (isInfix_cons_iff.mpr (Or.inr (isInfix_cons_iff.mpr (Or.inr h)))))
              (fun h ↦ hnbb (isInfix_cons_iff.mpr (Or.inr (isInfix_cons_iff.mpr (Or.inr h)))))
              (by simpa using hlast)
            rcases hsub with ⟨i, hi, heq⟩ | ⟨i, heq⟩
            · exact Or.inl ⟨i + 1, by omega, by rw [heq]; rfl⟩
            · exfalso
              apply hnbb
              rw [heq]
              exact ⟨[a], abPow a b i, rfl⟩
      · subst x
        rcases hy with hya | hyb
        · subst y
          rcases tl with _ | ⟨z, tl'⟩
          · exact (hab (Option.some.inj (by simpa using hlast))).elim
          · have hlt : (a :: z :: tl').length < k := by
              simp only [List.length_cons] at hlen ⊢; omega
            have hsub := ih (a :: z :: tl').length hlt (a :: z :: tl') rfl
              (List.cons_ne_nil _ _)
              (fun w hw ↦ hmem w (List.mem_cons_of_mem _ hw))
              (fun h ↦ hnaa (isInfix_cons_iff.mpr (Or.inr h)))
              (fun h ↦ hnbb (isInfix_cons_iff.mpr (Or.inr h)))
              (by simpa using hlast)
            rcases hsub with ⟨i, _, heq⟩ | ⟨i, heq⟩
            · exact Or.inr ⟨i, by rw [heq]⟩
            · exact (hab (List.cons.inj heq).1).elim
        · subst y
          exact (hnbb ⟨[], tl, rfl⟩).elim

/-- Character at index `r + 2 * p` in `altWord a b c r p q t` is `c`. -/
theorem getElem?_altWord_c (a b c : α) (r p q : ℕ) (t : List α) :
    (altWord a b c r p q t)[r + 2 * p]? = some c := by
  unfold altWord
  rw [show List.replicate r b ++ abPow a b p ++ [c] ++ abPow a b q ++ t =
      (List.replicate r b ++ abPow a b p) ++ c :: (abPow a b q ++ t) by
    simp [List.append_assoc], List.getElem?_append_right (by simp)]
  simp

private theorem drop_r_altWord (a b c : α) (r p q : ℕ) (t : List α) :
    (altWord a b c r p q t).drop r = abPow a b p ++ ([c] ++ abPow a b q ++ t) := by
  unfold altWord
  rw [show List.replicate r b ++ abPow a b p ++ [c] ++ abPow a b q ++ t =
      List.replicate r b ++ (abPow a b p ++ ([c] ++ abPow a b q ++ t)) by
    simp [List.append_assoc]]
  exact List.drop_left' (by simp)

/-- Dropping `r + 2 * p + 1` characters from `altWord a b c r p q t` leaves `(ab)^q ++ t`. -/
theorem drop_c_altWord (a b c : α) (r p q : ℕ) (t : List α) :
    (altWord a b c r p q t).drop (r + 2 * p + 1) = abPow a b q ++ t := by
  unfold altWord
  rw [show List.replicate r b ++ abPow a b p ++ [c] ++ abPow a b q ++ t =
      (List.replicate r b ++ abPow a b p ++ [c]) ++ (abPow a b q ++ t) by
    simp [List.append_assoc]]
  exact List.drop_left' (by simp; omega)

/-- Any suffix `u` of `b^r ++ (ab)^p ++ [c] ++ (ab)^q` avoiding `c` has length `≤ 2 * q`. -/
private theorem length_le_two_mul_q_of_suffix_no_c {a b c : α} {r p q : ℕ} {p' u : List α}
    (hcu : c ∉ u)
    (hEq : p' ++ u = List.replicate r b ++ abPow a b p ++ [c] ++ abPow a b q) :
    u.length ≤ 2 * q := by
  by_contra hgt
  have hlen := congrArg List.length hEq
  simp only [List.length_append, List.length_replicate, length_abPow,
    List.length_cons, List.length_nil] at hlen
  have hc_in : (p' ++ u)[r + 2 * p]? = some c := by
    rw [hEq]
    have hrew : List.replicate r b ++ abPow a b p ++ [c] ++ abPow a b q =
        (List.replicate r b ++ abPow a b p) ++ c :: abPow a b q := by
      simp [List.append_assoc]
    rw [hrew, List.getElem?_append_right (by simp)]
    simp
  rw [List.getElem?_append_right (by omega)] at hc_in
  exact hcu (List.mem_of_getElem? hc_in)

private theorem take_left_altWord (a b c : α) (r p q : ℕ) (t : List α) :
    (altWord a b c r p q t).take (r + 2 * p) = List.replicate r b ++ abPow a b p := by
  unfold altWord
  rw [show List.replicate r b ++ abPow a b p ++ [c] ++ abPow a b q ++ t =
      (List.replicate r b ++ abPow a b p) ++ ([c] ++ abPow a b q ++ t) by
    simp [List.append_assoc]]
  exact List.take_left' (by simp)

private theorem not_mem_tail_of_ht {a b c : α} {t : List α}
    (ht : t = [] ∨ ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ t = [d]) :
    a ∉ t ∧ b ∉ t ∧ c ∉ t := by
  rcases ht with rfl | ⟨d, hda, hdb, hdc, rfl⟩
  · simp
  · simp [hda.symm, hdb.symm, hdc.symm]

private theorem count_c_altWord_le_one [DecidableEq α] {a b c : α}
    (hac : a ≠ c) (hbc : b ≠ c) {r p q : ℕ} {t : List α} (hct : c ∉ t) :
    (altWord a b c r p q t).count c ≤ 1 := by
  unfold altWord
  have h1 : (List.replicate r b).count c = 0 :=
    List.count_eq_zero.mpr (fun hc ↦ hbc (List.eq_of_mem_replicate hc).symm)
  have h2 : (abPow a b p).count c = 0 :=
    List.count_eq_zero.mpr (fun hc ↦ by
      rcases mem_abPow hc with h | h <;> [exact hac h.symm; exact hbc h.symm])
  have h3 : (abPow a b q).count c = 0 :=
    List.count_eq_zero.mpr (fun hc ↦ by
      rcases mem_abPow hc with h | h <;> [exact hac h.symm; exact hbc h.symm])
  have h4 : t.count c = 0 := List.count_eq_zero.mpr hct
  rw [List.count_append, List.count_append, List.count_append, List.count_append,
    h1, h2, h3, h4]
  simp

private theorem count_d_altWord_le_one [DecidableEq α] {a b c d : α}
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) {r p q : ℕ} :
    (altWord a b c r p q [d]).count d ≤ 1 := by
  unfold altWord
  have h1 : (List.replicate r b).count d = 0 :=
    List.count_eq_zero.mpr (fun hd ↦ hdb (List.eq_of_mem_replicate hd))
  have h2 : (abPow a b p).count d = 0 :=
    List.count_eq_zero.mpr (fun hd ↦ by
      rcases mem_abPow hd with h | h <;> [exact hda h; exact hdb h])
  have h3 : (abPow a b q).count d = 0 :=
    List.count_eq_zero.mpr (fun hd ↦ by
      rcases mem_abPow hd with h | h <;> [exact hda h; exact hdb h])
  have h4 : ([c] : List α).count d = 0 := List.count_eq_zero.mpr (by simp [hdc])
  rw [List.count_append, List.count_append, List.count_append, List.count_append,
    h1, h2, h3, h4]
  simp

/-- If `x` appears at most once in `L`, then any substring containing `x` has at most one
beginning position in `L`. -/
theorem card_begPos_le_one_of_unique_char [DecidableEq α] {x : α} {u L : List α}
    (hcnt : L.count x ≤ 1) (hx : x ∈ u) : (begPos u L).card ≤ 1 := by
  by_contra hgt
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (begPos u L).card)
  rcases mem_begPos_iff_exists.mp hi₁ with ⟨p₁, s₁, hL₁, rfl⟩
  rcases mem_begPos_iff_exists.mp hi₂ with ⟨p₂, s₂, hL₂, rfl⟩
  obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem hx
  have hidx1 : L[p₁.length + u₁.length]? = some x := by
    rw [hL₁]
    have h1 : p₁ ++ (u₁ ++ x :: u₂) ++ s₁ = (p₁ ++ u₁) ++ x :: (u₂ ++ s₁) := by
      simp [List.append_assoc]
    rw [h1, List.getElem?_append_right (by simp)]
    simp
  have hidx2 : L[p₂.length + u₁.length]? = some x := by
    rw [hL₂]
    have h2 : p₂ ++ (u₁ ++ x :: u₂) ++ s₂ = (p₂ ++ u₁) ++ x :: (u₂ ++ s₂) := by
      simp [List.append_assoc]
    rw [h2, List.getElem?_append_right (by simp)]
    simp
  have hpos_ne : p₁.length + u₁.length ≠ p₂.length + u₁.length := by omega
  have hlt1 : p₁.length + u₁.length < L.length := by rw [hL₁]; simp
  have hlt2 : p₂.length + u₁.length < L.length := by rw [hL₂]; simp
  have hge2 : 2 ≤ L.count x := by
    have hsplit : ∀ (M : List α) (k₁ k₂ : ℕ), k₁ < k₂ → k₂ < M.length →
        M[k₁]? = some x → M[k₂]? = some x → 2 ≤ M.count x := by
      intro M k₁ k₂ h12 h2len hm1 hm2
      have hdecomp : M = M.take k₁ ++ x :: (M.drop (k₁ + 1)).take (k₂ - k₁ - 1) ++
          x :: M.drop (k₂ + 1) := by
        have hM1 : M = M.take k₁ ++ x :: M.drop (k₁ + 1) := by
          have := List.take_append_drop k₁ M
          have hd : M.drop k₁ = x :: M.drop (k₁ + 1) := by
            rw [List.drop_eq_getElem_cons (by omega)]
            have hx1 : M[k₁] = x := by
              rw [List.getElem?_eq_getElem (by omega)] at hm1
              exact Option.some.inj hm1
            rw [hx1]
          rw [← hd, this]
        have hM2 : M.drop (k₁ + 1) =
            (M.drop (k₁ + 1)).take (k₂ - k₁ - 1) ++ x :: M.drop (k₂ + 1) := by
          have := List.take_append_drop (k₂ - k₁ - 1) (M.drop (k₁ + 1))
          have hdrop_eq : (M.drop (k₁ + 1)).drop (k₂ - k₁ - 1) = M.drop k₂ := by
            rw [List.drop_drop]; congr 1; omega
          have hd2 : M.drop k₂ = x :: M.drop (k₂ + 1) := by
            rw [List.drop_eq_getElem_cons h2len]
            have hx2 : M[k₂] = x := by
              rw [List.getElem?_eq_getElem h2len] at hm2
              exact Option.some.inj hm2
            rw [hx2]
          rw [hdrop_eq, hd2] at this
          exact this.symm
        conv_lhs => rw [hM1, hM2]
        simp [List.append_assoc]
      rw [hdecomp]
      simp only [List.count_append, List.count_cons_self]
      omega
    rcases Nat.lt_or_gt_of_ne hpos_ne with hlt | hgt'
    · exact hsplit L _ _ hlt hlt2 hidx1 hidx2
    · exact hsplit L _ _ hgt' hlt1 hidx2 hidx1
  omega

/-- Any `u ∈ M(L) \ {[], L}` has `2 ≤ (begPos u L).card`, so it cannot contain a character
occurring at most once in `L`. -/
theorem not_mem_of_mem_maximal_of_unique_char [DecidableEq α] {x : α} {u L : List α}
    (hcnt : L.count x ≤ 1) (hu : u ∈ maximalSubstrings L) (hne : u ≠ L) : x ∉ u := by
  intro hxu
  have hne0 : u ≠ [] := fun hnil ↦ by simp [hnil] at hxu
  have hrep : u ∈ maximalRepeats L := by
    rw [maximalRepeats_eq]
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_erase.mpr ⟨hne0, hu⟩⟩
  have h2 := (mem_maximalRepeats.mp hrep).2.2
  have hle1 := card_begPos_le_one_of_unique_char hcnt hxu
  omega

/-- Every occurrence of `a` in `altWord a b c r p q t` is immediately followed by `b`
(assuming `a ≠ b`, `a ≠ c`, and `a ∉ t`). -/
theorem next_eq_b_of_altWord_split {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    {r p q : ℕ} {t : List α} (hat : a ∉ t) {u₁ u₂ : List α}
    (h : u₁ ++ [a] ++ u₂ = altWord a b c r p q t) : ∃ u₂', u₂ = b :: u₂' := by
  have ha_idx : (altWord a b c r p q t)[u₁.length]? = some a := by
    rw [← h, List.append_assoc, List.getElem?_append_right le_rfl]
    simp
  by_cases h1 : u₁.length < r
  · exfalso
    have hget : (altWord a b c r p q t)[u₁.length]? = some b := by
      unfold altWord
      simp only [List.append_assoc]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp [h1]
    rw [hget] at ha_idx
    exact hab (Option.some.inj ha_idx).symm
  · by_cases h2 : u₁.length < r + 2 * p
    · have hsplit : (u₁.drop r) ++ [a] ++ u₂ = abPow a b p ++ ([c] ++ abPow a b q ++ t) := by
        have := congrArg (List.drop r) h
        rw [List.append_assoc, List.drop_append_of_le_length (by omega),
          ← List.append_assoc, drop_r_altWord] at this
        exact this
      have htake := congrArg (List.take (2 * p)) hsplit
      have htakeR : (abPow a b p ++ ([c] ++ abPow a b q ++ t)).take (2 * p) = abPow a b p :=
        List.take_left' (by simp)
      have hlen1 : (u₁.drop r ++ [a]).length ≤ 2 * p := by simp; omega
      rw [htakeR, List.take_append, List.take_of_length_le hlen1] at htake
      obtain ⟨s', hs'⟩ := next_eq_b_of_abPow_split hab htake
      rcases u₂ with _ | ⟨y, ys⟩
      · simp at hs'
      · have hkpos : 0 < 2 * p - (u₁.drop r ++ [a]).length := by
          by_contra h0
          have hzero : 2 * p - (u₁.drop r ++ [a]).length = 0 := by omega
          rw [hzero] at hs'
          simp at hs'
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
        rw [hk, List.take_succ_cons] at hs'
        exact ⟨ys, by rw [(List.cons.inj hs').1]⟩
    · by_cases h3 : u₁.length = r + 2 * p
      · exfalso
        rw [h3, getElem?_altWord_c] at ha_idx
        exact hac (Option.some.inj ha_idx).symm
      · by_cases h4 : u₁.length < r + 2 * p + 1 + 2 * q
        · have hsplit : (u₁.drop (r + 2 * p + 1)) ++ [a] ++ u₂ = abPow a b q ++ t := by
            have := congrArg (List.drop (r + 2 * p + 1)) h
            rw [List.append_assoc, List.drop_append_of_le_length (by omega),
              ← List.append_assoc, drop_c_altWord] at this
            exact this
          have htake := congrArg (List.take (2 * q)) hsplit
          have htakeR : (abPow a b q ++ t).take (2 * q) = abPow a b q :=
            List.take_left' (by simp)
          have hlen1 : (u₁.drop (r + 2 * p + 1) ++ [a]).length ≤ 2 * q := by simp; omega
          rw [htakeR, List.take_append, List.take_of_length_le hlen1] at htake
          obtain ⟨s', hs'⟩ := next_eq_b_of_abPow_split hab htake
          rcases u₂ with _ | ⟨y, ys⟩
          · simp at hs'
          · have hkpos : 0 < 2 * q - (u₁.drop (r + 2 * p + 1) ++ [a]).length := by
              by_contra h0
              have hzero : 2 * q - (u₁.drop (r + 2 * p + 1) ++ [a]).length = 0 := by omega
              rw [hzero] at hs'
              simp at hs'
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
            rw [hk, List.take_succ_cons] at hs'
            exact ⟨ys, by rw [(List.cons.inj hs').1]⟩
        · exfalso
          unfold altWord at ha_idx
          have hrew : List.replicate r b ++ abPow a b p ++ [c] ++ abPow a b q ++ t =
              (List.replicate r b ++ abPow a b p ++ [c] ++ abPow a b q) ++ t := by
            simp [List.append_assoc]
          rw [hrew, List.getElem?_append_right (by simp; omega)] at ha_idx
          exact hat (List.mem_of_getElem? ha_idx)

/-- No nonempty substring ending in `a` is maximal in `altWord a b c r p q t`. -/
theorem not_mem_maximal_altWord_of_getLast?_a [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) {r p q : ℕ} {t : List α} (hat : a ∉ t)
    {u : List α} (hlast : u.getLast? = some a) :
    u ∉ maximalSubstrings (altWord a b c r p q t) := by
  intro hu
  have hune : u ≠ [] := by intro hnil; simp [hnil] at hlast
  have hdrop : u.dropLast ++ [a] = u := by
    have := List.dropLast_append_getLast hune
    have hg : u.getLast hune = a := by
      rw [List.getLast?_eq_getLast_of_ne_nil hune] at hlast
      exact Option.some.inj hlast
    rwa [hg] at this
  rcases (mem_rightMaximal_iff.mp (mem_maximalSubstrings.mp hu).2).2 with hsuf | htwo
  · rcases hsuf with ⟨p', hp'⟩
    have hsplit : (p' ++ u.dropLast) ++ [a] ++ [] = altWord a b c r p q t := by
      simpa [List.append_assoc, hdrop] using hp'
    obtain ⟨_, hnil⟩ := next_eq_b_of_altWord_split hab hac hat hsplit
    simp at hnil
  · have hsub : rightExts u (altWord a b c r p q t) ⊆ {b} := by
      intro x hx
      simp only [Finset.mem_singleton]
      rcases mem_rightExts.mp hx with ⟨p', s', hW⟩
      have hsplit : (p' ++ u.dropLast) ++ [a] ++ (x :: s') = altWord a b c r p q t := by
        simpa [List.append_assoc, hdrop] using hW
      obtain ⟨s'', hs''⟩ := next_eq_b_of_altWord_split hab hac hat hsplit
      exact (List.cons.inj hs'').1
    have hle1 : (rightExts u (altWord a b c r p q t)).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega

/-- `[a, a]` does not occur in `altWord a b c r p q t`. -/
theorem not_aa_isInfix_altWord {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    {r p q : ℕ} {t : List α} (hat : a ∉ t) :
    ¬([a, a] <:+: altWord a b c r p q t) := by
  rintro ⟨p', s', hW⟩
  have hsplit : p' ++ [a] ++ (a :: s') = altWord a b c r p q t := by
    simpa [List.append_assoc] using hW
  obtain ⟨_, hs⟩ := next_eq_b_of_altWord_split hab hac hat hsplit
  exact hab (List.cons.inj hs).1

/-- For `r ≤ 2` and `b ∉ t`, `[b, b]` can only occur at index `0` in `altWord a b c r p q t`. -/
theorem begPos_bb_subset_zero [DecidableEq α] {a b c : α} (hab : a ≠ b) (hbc : b ≠ c)
    {r p q : ℕ} (hr : r ≤ 2) {t : List α} (hbt : b ∉ t) :
    begPos [b, b] (altWord a b c r p q t) ⊆ {0} := by
  intro i hi
  simp only [Finset.mem_singleton]
  rcases mem_begPos_iff_exists.mp hi with ⟨p', s', hW, rfl⟩
  by_contra hne0
  have hpos : 1 ≤ p'.length := Nat.pos_of_ne_zero hne0
  have h1 : (altWord a b c r p q t)[p'.length]? = some b := by
    rw [hW, List.append_assoc, List.getElem?_append_right le_rfl]; simp
  have h2 : (altWord a b c r p q t)[p'.length + 1]? = some b := by
    rw [hW, List.append_assoc, List.getElem?_append_right (by omega)]
    have : p'.length + 1 - p'.length = 1 := by omega
    simp [this]
  by_cases hlt_r : p'.length < r
  · have hp1 : p'.length = 1 := by omega
    have hr2 : r = 2 := by omega
    subst hr2
    rw [hp1] at h2
    unfold altWord at h2
    have hidx2 : (List.replicate 2 b ++ abPow a b p ++ [c] ++ abPow a b q ++ t)[2]? =
        (abPow a b p ++ [c] ++ abPow a b q ++ t)[0]? := by
      simp only [List.append_assoc]
      rw [List.getElem?_append_right (by simp)]
      simp
    rw [hidx2] at h2
    rcases p with _ | p''
    · exact hbc (Option.some.inj (by simpa using h2)).symm
    · exact hab (Option.some.inj (by simpa using h2))
  · by_cases hlt_p : p'.length < r + 2 * p
    · by_cases hlt_p1 : p'.length + 1 < r + 2 * p
      · apply not_bb_isInfix_abPow hab p
        have hsp : (p'.drop r) ++ [b, b] ++ s' = abPow a b p ++ ([c] ++ abPow a b q ++ t) := by
          have := congrArg (List.drop r) hW.symm
          rw [List.append_assoc, List.drop_append_of_le_length (by omega),
            ← List.append_assoc, drop_r_altWord] at this
          exact this
        have htk := congrArg (List.take (2 * p)) hsp
        have htkR : (abPow a b p ++ ([c] ++ abPow a b q ++ t)).take (2 * p) = abPow a b p :=
          List.take_left' (by simp)
        have hle : (p'.drop r ++ [b, b]).length ≤ 2 * p := by simp; omega
        rw [htkR, List.take_append, List.take_of_length_le hle] at htk
        exact ⟨p'.drop r, s'.take (2 * p - (p'.drop r ++ [b, b]).length), htk⟩
      · have heq : p'.length + 1 = r + 2 * p := by omega
        rw [heq, getElem?_altWord_c] at h2
        exact hbc (Option.some.inj h2).symm
    · by_cases heq_c : p'.length = r + 2 * p
      · rw [heq_c, getElem?_altWord_c] at h1
        exact hbc (Option.some.inj h1).symm
      · by_cases hlt_q : p'.length + 1 < r + 2 * p + 1 + 2 * q
        · apply not_bb_isInfix_abPow hab q
          have hsp : (p'.drop (r + 2 * p + 1)) ++ [b, b] ++ s' = abPow a b q ++ t := by
            have := congrArg (List.drop (r + 2 * p + 1)) hW.symm
            rw [List.append_assoc, List.drop_append_of_le_length (by omega),
              ← List.append_assoc, drop_c_altWord] at this
            exact this
          have htk := congrArg (List.take (2 * q)) hsp
          have htkR : (abPow a b q ++ t).take (2 * q) = abPow a b q := List.take_left' (by simp)
          have hle : (p'.drop (r + 2 * p + 1) ++ [b, b]).length ≤ 2 * q := by simp; omega
          rw [htkR, List.take_append, List.take_of_length_le hle] at htk
          exact ⟨p'.drop (r + 2 * p + 1),
            s'.take (2 * q - (p'.drop (r + 2 * p + 1) ++ [b, b]).length), htk⟩
        · unfold altWord at h2
          have hrew : List.replicate r b ++ abPow a b p ++ [c] ++ abPow a b q ++ t =
              (List.replicate r b ++ abPow a b p ++ [c] ++ abPow a b q) ++ t := by
            simp [List.append_assoc]
          rw [hrew, List.getElem?_append_right (by simp; omega)] at h2
          exact hbt (List.mem_of_getElem? h2)

/-- No proper maximal substring of `altWord a b c r p q t` (for `r ≤ 2`, `b ∉ t`) contains
`[b, b]`. -/
theorem not_bb_of_mem_maximal_altWord [DecidableEq α] {a b c : α} (hab : a ≠ b) (hbc : b ≠ c)
    {r p q : ℕ} (hr : r ≤ 2) {t : List α} (hbt : b ∉ t)
    {u : List α} (hu : u ∈ maximalSubstrings (altWord a b c r p q t))
    (hne : u ≠ altWord a b c r p q t) : ¬([b, b] <:+: u) := by
  rintro ⟨u₁, u₂, rfl⟩
  have hne0 : u₁ ++ [b, b] ++ u₂ ≠ [] := by simp
  have hrep : u₁ ++ [b, b] ++ u₂ ∈ maximalRepeats (altWord a b c r p q t) := by
    rw [maximalRepeats_eq]
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_erase.mpr ⟨hne0, hu⟩⟩
  have h2 := (mem_maximalRepeats.mp hrep).2.2
  have hsub : (begPos (u₁ ++ [b, b] ++ u₂) (altWord a b c r p q t)).image (· + u₁.length) ⊆
      {0} := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    apply begPos_bb_subset_zero hab hbc hr hbt
    rcases mem_begPos_iff_exists.mp hi with ⟨p', s', hW, rfl⟩
    exact mem_begPos_iff_exists.mpr
      ⟨p' ++ u₁, u₂ ++ s', by simpa [List.append_assoc] using hW, by simp⟩
  have hcard : (begPos (u₁ ++ [b, b] ++ u₂) (altWord a b c r p q t)).card ≤ 1 := by
    have hinj : Function.Injective (· + u₁.length) := fun x y h ↦ by dsimp at h; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_singleton] at this
    exact this
  omega

/-- Master candidate classification for `altWord a b c r p q t`: every `u ∈ M(W) \ {[], W}`
equals `(ab)^i` (`i ≥ 1`) or `b(ab)^i` (`i ≥ 0`). -/
theorem mem_maximal_altWord_forms [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {r p q : ℕ} (hr : r ≤ 2) {t : List α}
    (ht : t = [] ∨ ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ t = [d])
    {u : List α} (hu : u ∈ maximalSubstrings (altWord a b c r p q t))
    (hne0 : u ≠ []) (hneW : u ≠ altWord a b c r p q t) :
    (∃ i, 1 ≤ i ∧ u = abPow a b i) ∨ (∃ i, u = b :: abPow a b i) := by
  obtain ⟨hat, hbt, hct⟩ := not_mem_tail_of_ht ht
  have hcnt_c := count_c_altWord_le_one (r := r) (p := p) (q := q) hac hbc hct
  have hc_not_u : c ∉ u := not_mem_of_mem_maximal_of_unique_char hcnt_c hu hneW
  have hmem_ab : ∀ x ∈ u, x = a ∨ x = b := by
    intro x hxu
    have hxW : x ∈ altWord a b c r p q t := by
      rcases isInfix_of_mem_maximalSubstrings hu with ⟨p', s', hW⟩
      rw [← hW]; simp [hxu]
    unfold altWord at hxW
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hxW
    rcases hxW with ((((⟨_, rfl⟩ | hx1) | rfl) | hx2) | hxt)
    · exact Or.inr rfl
    · exact mem_abPow hx1
    · exact (hc_not_u hxu).elim
    · exact mem_abPow hx2
    · exfalso
      rcases ht with rfl | ⟨d, hda, hdb, hdc, rfl⟩
      · simp at hxt
      · have hxd : x = d := by simpa using hxt
        subst x
        have hcnt_d := count_d_altWord_le_one (r := r) (p := p) (q := q) hda hdb hdc
        exact not_mem_of_mem_maximal_of_unique_char hcnt_d hu hneW hxu
  have hnaa : ¬([a, a] <:+: u) := fun h ↦
    not_aa_isInfix_altWord hab hac hat (h.trans (isInfix_of_mem_maximalSubstrings hu))
  have hnbb : ¬([b, b] <:+: u) := not_bb_of_mem_maximal_altWord hab hbc hr hbt hu hneW
  have hlast : u.getLast? = some b := by
    have hmem_last : u.getLast hne0 ∈ u := List.getLast_mem hne0
    rcases hmem_ab _ hmem_last with ha | hb
    · exfalso
      exact not_mem_maximal_altWord_of_getLast?_a hab hac hat
        (by rw [List.getLast?_eq_getLast_of_ne_nil hne0, ha]) hu
    · rw [List.getLast?_eq_getLast_of_ne_nil hne0, hb]
  exact eq_abPow_or_cons_abPow hab u hne0 hmem_ab hnaa hnbb hlast

/-- Any substring `u` over `{a, b}` of `altWord a b c r p q t` (with `c ∉ u`, `∀ x ∈ u, x ∉ t`)
must be a substring of the left block `b^r ++ (ab)^p` or the right block `(ab)^q`. -/
theorem isInfix_altWord_of_ab {a b c : α} {r p q : ℕ} {t u : List α}
    (hcu : c ∉ u) (htu : ∀ x ∈ u, x ∉ t)
    (h : u <:+: altWord a b c r p q t) :
    u <:+: List.replicate r b ++ abPow a b p ∨ u <:+: abPow a b q := by
  by_cases hu0 : u = []
  · subst hu0; exact Or.inr ⟨[], abPow a b q, by simp⟩
  have hu_pos : 1 ≤ u.length := List.length_pos_of_ne_nil hu0
  rcases h with ⟨p', s', hW⟩
  unfold altWord at hW
  have hsplit : p' ++ u ++ s' = (List.replicate r b ++ abPow a b p) ++ c :: (abPow a b q ++ t) := by
    simpa [List.append_assoc] using hW
  let L := List.replicate r b ++ abPow a b p
  by_cases h1 : p'.length + u.length ≤ L.length
  · left
    have htk := congrArg (List.take L.length) hsplit
    have htkR : (L ++ c :: (abPow a b q ++ t)).take L.length = L := List.take_left' rfl
    rw [htkR] at htk
    have htk' : p' ++ u ++ s'.take (L.length - (p'.length + u.length)) = L := by
      rw [List.take_append, List.take_of_length_le (by simp; omega)] at htk
      simpa using htk
    exact ⟨p', s'.take (L.length - (p'.length + u.length)), htk'⟩
  · by_cases h2 : p'.length ≤ L.length
    · exfalso
      have hc_idx : (p' ++ u ++ s')[L.length]? = some c := by
        rw [hsplit, List.getElem?_append_right le_rfl]
        simp
      rw [List.append_assoc, List.getElem?_append_right h2,
        List.getElem?_append_left (by omega)] at hc_idx
      exact hcu (List.mem_of_getElem? hc_idx)
    · right
      have hdr := congrArg (List.drop (L.length + 1)) hsplit
      have hdrR : (L ++ c :: (abPow a b q ++ t)).drop (L.length + 1) = abPow a b q ++ t := by
        rw [show L ++ c :: (abPow a b q ++ t) = (L ++ [c]) ++ (abPow a b q ++ t) by
          simp [List.append_assoc], List.drop_left' (by simp)]
      rw [hdrR] at hdr
      have hdrL : (p' ++ u ++ s').drop (L.length + 1) =
          p'.drop (L.length + 1) ++ u ++ s' := by
        rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.append_assoc]
      rw [hdrL] at hdr
      have hle_q : (p'.drop (L.length + 1)).length + u.length ≤ (abPow a b q).length := by
        by_contra hgt
        let k := max (abPow a b q).length (p'.drop (L.length + 1)).length
        have hk_lt_sum : k < (p'.drop (L.length + 1)).length + u.length := by
          simp only [k]; omega
        have hk_lt : k < (p'.drop (L.length + 1) ++ u ++ s').length := by
          simp only [List.length_append]; omega
        have hk_u : (p'.drop (L.length + 1) ++ u ++ s')[k]? =
            u[k - (p'.drop (L.length + 1)).length]? := by
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_max_right _ _),
            List.getElem?_append_left (by omega)]
        have hk_t : (abPow a b q ++ t)[k]? = t[k - (abPow a b q).length]? :=
          List.getElem?_append_right (Nat.le_max_left _ _)
        have hsome : ∃ x, (abPow a b q ++ t)[k]? = some x := by
          have hk_lt' : k < (abPow a b q ++ t).length := by rw [← hdr]; exact hk_lt
          exact ⟨(abPow a b q ++ t)[k]'hk_lt', List.getElem?_eq_getElem hk_lt'⟩
        rcases hsome with ⟨x, hx⟩
        have hxt : x ∈ t := List.mem_of_getElem? (hk_t.symm.trans hx)
        have hxu : x ∈ u := List.mem_of_getElem? (hk_u.symm.trans (hdr ▸ hx))
        exact htu x hxu hxt
      have htk := congrArg (List.take (abPow a b q).length) hdr
      have htkR : (abPow a b q ++ t).take (abPow a b q).length = abPow a b q :=
        List.take_left' rfl
      have hlen_le : (p'.drop (L.length + 1) ++ u).length ≤ (abPow a b q).length := by
        simp only [List.length_append]; exact hle_q
      rw [htkR, List.take_append, List.take_of_length_le hlen_le] at htk
      exact ⟨p'.drop (L.length + 1), s'.take ((abPow a b q).length -
        ((p'.drop (L.length + 1)).length + u.length)), by simpa using htk⟩

/-- In `b^r ++ (ab)^p` (with `a ≠ b`), any occurrence of `a :: u` must lie inside `(ab)^p`. -/
theorem isInfix_cons_a_replicate_b_append_abPow {a b : α} (hab : a ≠ b)
    {r p : ℕ} {u : List α} (h : (a :: u) <:+: List.replicate r b ++ abPow a b p) :
    (a :: u) <:+: abPow a b p := by
  rcases h with ⟨p', s', hW⟩
  have hrle : r ≤ p'.length := by
    by_contra hlt
    have hidx1 : (List.replicate r b ++ abPow a b p)[p'.length]? = some b := by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp [show p'.length < r by omega]
    have hidx2 : (p' ++ (a :: u) ++ s')[p'.length]? = some a := by
      rw [List.append_assoc, List.getElem?_append_right le_rfl]; simp
    rw [hW] at hidx2
    exact hab (Option.some.inj (hidx2.symm.trans hidx1))
  have hdr := congrArg (List.drop r) hW
  have hdrR : (List.replicate r b ++ abPow a b p).drop r = abPow a b p :=
    List.drop_left' (by simp)
  rw [hdrR, List.append_assoc, List.drop_append_of_le_length hrle, ← List.append_assoc] at hdr
  exact ⟨p'.drop r, s', hdr⟩

/-- In `b^r ++ (ab)^p` (with `a ≠ b`, `r ≤ 2`), any occurrence of `b :: abPow a b i` satisfies
`i ≤ p`, and strictly `i < p` when `r = 0`. -/
theorem cons_b_abPow_isInfix_left_bound {a b : α} (hab : a ≠ b)
    {r p i : ℕ} (hr : r ≤ 2)
    (h : (b :: abPow a b i) <:+: List.replicate r b ++ abPow a b p) :
    (r = 0 → i < p) ∧ i ≤ p := by
  rcases h with ⟨p', s', hW⟩
  constructor
  · intro hr0
    subst hr0
    simp only [List.replicate_zero, List.nil_append] at hW
    have hlen := congrArg List.length hW
    simp at hlen
    omega
  · by_cases hr0 : r = 0
    · subst hr0
      simp only [List.replicate_zero, List.nil_append] at hW
      have hlen := congrArg List.length hW
      simp at hlen
      omega
    · by_cases hi0 : i = 0
      · omega
      · have hge : r - 1 ≤ p'.length := by
          by_contra hlt
          have h1 : p'.length + 1 < r := by omega
          have hidx1 : (List.replicate r b ++ abPow a b p)[p'.length + 1]? = some b := by
            rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
            simp [h1]
          have hidx2 : (p' ++ (b :: abPow a b i) ++ s')[p'.length + 1]? = some a := by
            rcases i with _ | i'
            · exact (hi0 rfl).elim
            · rw [List.append_assoc, List.getElem?_append_right (by omega)]
              have : p'.length + 1 - p'.length = 1 := by omega
              simp [this]
          rw [hW] at hidx2
          exact hab (Option.some.inj (hidx2.symm.trans hidx1))
        have hlen := congrArg List.length hW
        simp at hlen
        omega

/-- When `r = 0`, `b :: abPow a b i` is never maximal in `altWord a b c 0 p q t` (for `a ≠ b`,
`b ≠ c`, `b ∉ t`). -/
theorem not_mem_maximal_cons_b_of_r_zero [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) {p q i : ℕ} {t : List α} (hbt : b ∉ t) :
    (b :: abPow a b i) ∉ maximalSubstrings (altWord a b c 0 p q t) := by
  intro hu
  have hL := (mem_leftMaximal_iff.mp (mem_maximalSubstrings.mp hu).1).2
  rcases hL with hpref | htwo
  · rcases hpref with ⟨s, hs⟩
    unfold altWord at hs
    rcases p with _ | p'
    · simp only [List.replicate_zero, List.nil_append, abPow_zero, List.cons_append] at hs
      exact hbc (List.cons.inj hs).1
    · simp only [List.replicate_zero, List.nil_append, abPow_succ, List.cons_append] at hs
      exact hab (List.cons.inj hs).1.symm
  · have hsub : leftExts (b :: abPow a b i) (altWord a b c 0 p q t) ⊆ {a} := by
      intro x hx
      simp only [Finset.mem_singleton]
      rcases mem_leftExts.mp hx with ⟨p', s', hW⟩
      have hb_idx : (altWord a b c 0 p q t)[p'.length + 1]? = some b := by
        rw [← hW, List.append_assoc, List.getElem?_append_right (by omega)]
        have : p'.length + 1 - p'.length = 1 := by omega
        simp [this]
      by_cases h1 : p'.length + 1 < 2 * p
      · have hsplit : ((p' ++ [x]) ++ [b]) ++ (abPow a b i ++ s') = altWord a b c 0 p q t := by
          simpa [List.append_assoc] using hW
        have htk := congrArg (List.take (2 * p)) hsplit
        have htkR : (altWord a b c 0 p q t).take (2 * p) = abPow a b p := by
          simpa using take_left_altWord a b c 0 p q t
        have hle : ((p' ++ [x]) ++ [b]).length ≤ 2 * p := by simp; omega
        rw [htkR, List.take_append, List.take_of_length_le hle] at htk
        obtain ⟨q', hq'⟩ := prev_eq_a_of_abPow_split hab htk
        exact Option.some.inj (by simpa using congrArg List.getLast? hq')
      · by_cases h2 : p'.length + 1 = 2 * p
        · exfalso
          have hc_idx : (altWord a b c 0 p q t)[2 * p]? = some c := by
            simpa using getElem?_altWord_c a b c 0 p q t
          rw [h2, hc_idx] at hb_idx
          exact hbc (Option.some.inj hb_idx).symm
        · by_cases h3 : p'.length + 1 < 2 * p + 1 + 2 * q
          · by_cases hpeq : p'.length = 2 * p
            · exfalso
              rcases q with _ | q'
              · omega
              · have ha_idx : (altWord a b c 0 p (q' + 1) t)[2 * p + 1]? = some a := by
                  unfold altWord
                  have hrew : List.replicate 0 b ++ abPow a b p ++ [c] ++
                      abPow a b (q' + 1) ++ t =
                      (abPow a b p ++ [c]) ++ (abPow a b (q' + 1) ++ t) := by
                    simp [List.append_assoc]
                  rw [hrew, List.getElem?_append_right (by simp)]
                  simp
                rw [hpeq, ha_idx] at hb_idx
                exact hab (Option.some.inj hb_idx)
            · have hpge' : 2 * p + 1 ≤ p'.length := by omega
              have hsplit : ((p'.drop (2 * p + 1) ++ [x]) ++ [b]) ++ (abPow a b i ++ s') =
                  abPow a b q ++ t := by
                have hdr := congrArg (List.drop (2 * p + 1)) hW
                have hdropR : (altWord a b c 0 p q t).drop (2 * p + 1) = abPow a b q ++ t := by
                  simpa using drop_c_altWord a b c 0 p q t
                rw [hdropR, List.append_assoc, List.drop_append_of_le_length hpge'] at hdr
                simpa [List.append_assoc] using hdr
              have htk := congrArg (List.take (2 * q)) hsplit
              have htkR : (abPow a b q ++ t).take (2 * q) = abPow a b q :=
                List.take_left' (by simp)
              have hle : ((p'.drop (2 * p + 1) ++ [x]) ++ [b]).length ≤ 2 * q := by simp; omega
              rw [htkR, List.take_append, List.take_of_length_le hle] at htk
              obtain ⟨q', hq'⟩ := prev_eq_a_of_abPow_split hab htk
              exact Option.some.inj (by simpa using congrArg List.getLast? hq')
          · exfalso
            unfold altWord at hb_idx
            have hrew : List.replicate 0 b ++ abPow a b p ++ [c] ++ abPow a b q ++ t =
                (abPow a b p ++ [c] ++ abPow a b q) ++ t := by simp [List.append_assoc]
            rw [hrew, List.getElem?_append_right (by simp; omega)] at hb_idx
            exact hbt (List.mem_of_getElem? hb_idx)
    have hle1 : (leftExts (b :: abPow a b i) (altWord a b c 0 p q t)).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega

/-- In `altWord a b c r p q t` (with `a, b, c` distinct, `r ≤ 2`, `t = []` or `[d]` distinct from
`a, b, c`), any right-extension character `x` of `abPow a b i` (`i ≥ 1`) satisfies:
- `x ≠ b`,
- `x = a → i < p ∨ i < q`,
- `x = c → i ≤ p`,
- `x ∈ t → i ≤ q`. -/
theorem mem_rightExts_abPow_altWord [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {r p q i : ℕ} (hr : r ≤ 2) (hi : 1 ≤ i) {t : List α}
    (ht : t = [] ∨ ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ t = [d])
    {x : α} (hx : x ∈ rightExts (abPow a b i) (altWord a b c r p q t)) :
    (x = a ∧ (i < p ∨ i < q)) ∨ (x = c ∧ i ≤ p) ∨ (x ∈ t ∧ i ≤ q) := by
  obtain ⟨hat, hbt, hct⟩ := not_mem_tail_of_ht ht
  have hinf : abPow a b i ++ [x] <:+: altWord a b c r p q t := mem_rightExts.mp hx
  have hxW : x ∈ altWord a b c r p q t := by
    rcases hinf with ⟨p', s', hW⟩; rw [← hW]; simp
  have hx_cases : x = a ∨ x = b ∨ x = c ∨ x ∈ t := by
    unfold altWord at hxW
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hxW
    rcases hxW with ((((⟨_, rfl⟩ | h1) | rfl) | h2) | h3)
    · exact Or.inr (Or.inl rfl)
    · rcases mem_abPow h1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rcases mem_abPow h2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr h3))
  rcases hx_cases with hxa | hxb | hxc | hxt
  · subst x
    left
    refine ⟨rfl, ?_⟩
    have hc_not : c ∉ abPow a b i ++ [a] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      refine ⟨fun hc ↦ ?_, hac.symm⟩
      rcases mem_abPow hc with h | h <;> [exact hac h.symm; exact hbc h.symm]
    have ht_not : ∀ z ∈ abPow a b i ++ [a], z ∉ t := by
      intro z hz
      simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with h1 | rfl
      · rcases mem_abPow h1 with rfl | rfl <;> assumption
      · exact hat
    rcases isInfix_altWord_of_ab hc_not ht_not hinf with hL | hR
    · left
      rcases i with _ | i'
      · omega
      · have hlen := (isInfix_cons_a_replicate_b_append_abPow hab hL).length_le
        simp at hlen
        omega
    · right
      have hlen := hR.length_le
      simp at hlen
      omega
  · subst x
    exfalso
    rcases i with _ | i'
    · omega
    · rcases hinf with ⟨p', s', hW⟩
      have hbb_pos : p'.length + (2 * i' + 1) ∈ begPos [b, b] (altWord a b c r p q t) := by
        refine mem_begPos_iff_exists.mpr ⟨p' ++ (abPow a b i' ++ [a]), s', ?_, by simp⟩
        rw [← hW, ← abPow_append_pair]
        simp [List.append_assoc]
      have h0 := Finset.mem_singleton.mp (begPos_bb_subset_zero hab hbc hr hbt hbb_pos)
      omega
  · subst x
    right; left
    refine ⟨rfl, ?_⟩
    rcases hinf with ⟨p', s', hW⟩
    have hp'_eq : p'.length + 2 * i = r + 2 * p := by
      by_contra hne
      have hcnt_c := count_c_altWord_le_one (r := r) (p := p) (q := q) hac hbc hct
      have h2 := card_begPos_le_one_of_unique_char (u := [c]) hcnt_c (by simp)
      have hm1 : p'.length + 2 * i ∈ begPos [c] (altWord a b c r p q t) :=
        mem_begPos_iff_exists.mpr
          ⟨p' ++ abPow a b i, s', by simpa [List.append_assoc] using hW.symm, by simp⟩
      have hm2 : r + 2 * p ∈ begPos [c] (altWord a b c r p q t) :=
        mem_begPos_iff_exists.mpr
          ⟨List.replicate r b ++ abPow a b p, abPow a b q ++ t,
            by unfold altWord; simp [List.append_assoc], by simp⟩
      have hsub : ({p'.length + 2 * i, r + 2 * p} : Finset ℕ) ⊆
          begPos [c] (altWord a b c r p q t) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      have hcard2 : 2 ≤ (begPos [c] (altWord a b c r p q t)).card := by
        simpa [Finset.card_pair hne] using Finset.card_le_card hsub
      omega
    have hinf_L : abPow a b i <:+: List.replicate r b ++ abPow a b p := by
      have htk := congrArg (List.take (r + 2 * p)) hW
      rw [take_left_altWord] at htk
      have htkL : (p' ++ (abPow a b i ++ [c]) ++ s').take (r + 2 * p) = p' ++ abPow a b i := by
        have h1 : p' ++ (abPow a b i ++ [c]) ++ s' = (p' ++ abPow a b i) ++ (c :: s') := by
          simp [List.append_assoc]
        rw [h1, List.take_left' (by simp; omega)]
      rw [htkL] at htk
      exact ⟨p', [], by simpa using htk⟩
    rcases i with _ | i'
    · omega
    · have hlen := (isInfix_cons_a_replicate_b_append_abPow hab hinf_L).length_le
      simp at hlen
      omega
  · right; right
    refine ⟨hxt, ?_⟩
    rcases ht with rfl | ⟨d, hda, hdb, hdc, rfl⟩
    · simp at hxt
    · have hxd : x = d := by simpa using hxt
      subst x
      rcases hinf with ⟨p', s', hW⟩
      have hs' : s' = [] := by
        by_contra hne
        have hlen_lt : p'.length + 2 * i < (altWord a b c r p q [d]).length - 1 := by
          have := congrArg List.length hW
          have hpos := List.length_pos_of_ne_nil hne
          simp at this; omega
        have hcnt_d := count_d_altWord_le_one (r := r) (p := p) (q := q) hda hdb hdc
        have h2 := card_begPos_le_one_of_unique_char (u := [d]) hcnt_d (by simp)
        have hm1 : p'.length + 2 * i ∈ begPos [d] (altWord a b c r p q [d]) :=
          mem_begPos_iff_exists.mpr
            ⟨p' ++ abPow a b i, s', by simpa [List.append_assoc] using hW.symm, by simp⟩
        have hm2 : (altWord a b c r p q [d]).length - 1 ∈ begPos [d] (altWord a b c r p q [d]) := by
          refine mem_begPos_iff_exists.mpr
            ⟨List.replicate r b ++ abPow a b p ++ [c] ++ abPow a b q, [],
              by unfold altWord; simp [List.append_assoc], ?_⟩
          unfold altWord; simp; omega
        have hsub : ({p'.length + 2 * i, (altWord a b c r p q [d]).length - 1} : Finset ℕ) ⊆
            begPos [d] (altWord a b c r p q [d]) := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption
        have hcard2 : 2 ≤ (begPos [d] (altWord a b c r p q [d])).card := by
          simpa [Finset.card_pair (Nat.ne_of_lt hlen_lt)] using Finset.card_le_card hsub
        omega
      subst hs'
      unfold altWord at hW
      have hEq : p' ++ abPow a b i =
          List.replicate r b ++ abPow a b p ++ [c] ++ abPow a b q := by
        have h1 : (p' ++ abPow a b i) ++ [d] =
            (List.replicate r b ++ abPow a b p ++ [c] ++ abPow a b q) ++ [d] := by
          simpa [List.append_assoc] using hW
        exact List.append_cancel_right h1
      have hc_not : c ∉ abPow a b i := by
        intro hc; rcases mem_abPow hc with h | h <;> [exact hac h.symm; exact hbc h.symm]
      have hle_q := length_le_two_mul_q_of_suffix_no_c hc_not hEq
      simp only [length_abPow] at hle_q
      omega

/-- Analogous right-extension bound for `b :: abPow a b i` in `altWord a b c r p q t`
(`r ≤ 2`). -/
theorem mem_rightExts_cons_b_abPow_altWord [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {r p q i : ℕ} (hr : r ≤ 2) {t : List α}
    (ht : t = [] ∨ ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ t = [d])
    {x : α} (hx : x ∈ rightExts (b :: abPow a b i) (altWord a b c r p q t)) :
    (x = a ∧ (i < p ∨ i + 1 < q)) ∨ (x = b ∧ r = 2 ∧ i = 0) ∨
      (x = c ∧ i ≤ p) ∨ (x ∈ t ∧ i < q) := by
  obtain ⟨hat, hbt, hct⟩ := not_mem_tail_of_ht ht
  have hinf : (b :: abPow a b i) ++ [x] <:+: altWord a b c r p q t := mem_rightExts.mp hx
  have hxW : x ∈ altWord a b c r p q t := by
    rcases hinf with ⟨p', s', hW⟩; rw [← hW]; simp
  have hx_cases : x = a ∨ x = b ∨ x = c ∨ x ∈ t := by
    unfold altWord at hxW
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hxW
    rcases hxW with ((((⟨_, rfl⟩ | h1) | rfl) | h2) | h3)
    · exact Or.inr (Or.inl rfl)
    · rcases mem_abPow h1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rcases mem_abPow h2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr h3))
  rcases hx_cases with hxa | hxb | hxc | hxt
  · subst x
    left
    refine ⟨rfl, ?_⟩
    have hc_not : c ∉ (b :: abPow a b i) ++ [a] := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨⟨hbc.symm, fun hc ↦ ?_⟩, hac.symm⟩
      rcases mem_abPow hc with h | h <;> [exact hac h.symm; exact hbc h.symm]
    have ht_not : ∀ z ∈ (b :: abPow a b i) ++ [a], z ∉ t := by
      intro z hz
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with (rfl | h1) | rfl
      · exact hbt
      · rcases mem_abPow h1 with rfl | rfl <;> assumption
      · exact hat
    rcases isInfix_altWord_of_ab hc_not ht_not hinf with hL | hR
    · left
      rcases hL with ⟨p', s', hW⟩
      have hs'ne : s' ≠ [] := by
        intro hnil; subst hnil
        have hlast : (p' ++ ((b :: abPow a b i) ++ [a]) ++ []).getLast? = some a := by
          rw [List.append_nil, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_concat]
        rw [hW] at hlast
        rcases p with _ | p''
        · rcases r with _ | r'
          · simp at hW
          · rw [abPow_zero, List.append_nil, List.getLast?_replicate] at hlast
            exact hab (Option.some.inj (by simpa using hlast.symm))
        · rw [List.getLast?_append_of_ne_nil _ (by simp), getLast?_abPow (by omega)] at hlast
          exact hab (Option.some.inj hlast.symm)
      have hs'pos : 1 ≤ s'.length := List.length_pos_of_ne_nil hs'ne
      have hp'ge : r - 1 ≤ p'.length := by
        by_contra hlt
        have h1 : p'.length + 1 < r := by omega
        have hidx1 : (List.replicate r b ++ abPow a b p)[p'.length + 1]? = some b := by
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
          simp [h1]
        have hidx2 : (p' ++ ((b :: abPow a b i) ++ [a]) ++ s')[p'.length + 1]? = some a := by
          rw [List.append_assoc, List.getElem?_append_right (by omega)]
          have : p'.length + 1 - p'.length = 1 := by omega
          rcases i with _ | i' <;> simp [this]
        rw [hW] at hidx2
        exact hab (Option.some.inj (hidx2.symm.trans hidx1))
      have hlen := congrArg List.length hW
      simp at hlen
      omega
    · right
      rcases hR with ⟨p', s', hW⟩
      have hp'ne : p' ≠ [] := by
        intro hnil; subst hnil
        rcases q with _ | q'
        · simp at hW
        · exact hab (List.cons.inj (by simpa using hW)).1.symm
      have hs'ne : s' ≠ [] := by
        intro hnil; subst hnil
        have hlast : (p' ++ ((b :: abPow a b i) ++ [a]) ++ []).getLast? = some a := by
          rw [List.append_nil, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_concat]
        rw [hW] at hlast
        rcases q with _ | q'
        · simp at hW
        · rw [getLast?_abPow (by omega)] at hlast
          exact hab (Option.some.inj hlast.symm)
      have hlen := congrArg List.length hW
      have hp'pos : 1 ≤ p'.length := List.length_pos_of_ne_nil hp'ne
      have hs'pos : 1 ≤ s'.length := List.length_pos_of_ne_nil hs'ne
      simp at hlen
      omega
  · subst x
    right; left
    refine ⟨rfl, ?_⟩
    rcases hinf with ⟨p', s', hW⟩
    have hbb_pos : p'.length + 2 * i ∈ begPos [b, b] (altWord a b c r p q t) := by
      rcases i with _ | i'
      · exact mem_begPos_iff_exists.mpr ⟨p', s', by simpa using hW.symm, by simp⟩
      · refine mem_begPos_iff_exists.mpr ⟨p' ++ (b :: abPow a b i' ++ [a]), s', ?_, by simp; omega⟩
        rw [← hW, ← abPow_append_pair]
        simp [List.append_assoc]
    have h0 := Finset.mem_singleton.mp (begPos_bb_subset_zero hab hbc hr hbt hbb_pos)
    have hi0 : i = 0 := by omega
    have hp0 : p' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hi0; subst hp0
    refine ⟨?_, rfl⟩
    by_contra hrne2
    unfold altWord at hW
    rcases r with _ | _ | r'
    · rcases p with _ | p''
      · exact hbc (List.cons.inj (by simpa using hW)).1
      · exact hab (List.cons.inj (by simpa using hW)).1.symm
    · rcases p with _ | p''
      · exact hbc (by simpa using hW : b = c ∧ _).1
      · exact hab (by simpa using hW : b = a ∧ _).1.symm
    · omega
  · subst x
    right; right; left
    refine ⟨rfl, ?_⟩
    rcases hinf with ⟨p', s', hW⟩
    have hp'_eq : p'.length + (2 * i + 1) = r + 2 * p := by
      by_contra hne
      have hcnt_c := count_c_altWord_le_one (r := r) (p := p) (q := q) hac hbc hct
      have h2 := card_begPos_le_one_of_unique_char (u := [c]) hcnt_c (by simp)
      have hm1 : p'.length + (2 * i + 1) ∈ begPos [c] (altWord a b c r p q t) :=
        mem_begPos_iff_exists.mpr
          ⟨p' ++ (b :: abPow a b i), s', by simpa [List.append_assoc] using hW.symm, by simp⟩
      have hm2 : r + 2 * p ∈ begPos [c] (altWord a b c r p q t) :=
        mem_begPos_iff_exists.mpr
          ⟨List.replicate r b ++ abPow a b p, abPow a b q ++ t,
            by unfold altWord; simp [List.append_assoc], by simp⟩
      have hsub : ({p'.length + (2 * i + 1), r + 2 * p} : Finset ℕ) ⊆
          begPos [c] (altWord a b c r p q t) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      have hcard2 : 2 ≤ (begPos [c] (altWord a b c r p q t)).card := by
        simpa [Finset.card_pair hne] using Finset.card_le_card hsub
      omega
    have hinf_L : b :: abPow a b i <:+: List.replicate r b ++ abPow a b p := by
      have htk := congrArg (List.take (r + 2 * p)) hW
      rw [take_left_altWord] at htk
      have htkL : (p' ++ ((b :: abPow a b i) ++ [c]) ++ s').take (r + 2 * p) =
          p' ++ (b :: abPow a b i) := by
        have h1 : p' ++ ((b :: abPow a b i) ++ [c]) ++ s' =
            (p' ++ (b :: abPow a b i)) ++ (c :: s') := by simp [List.append_assoc]
        rw [h1, List.take_left' (by simp; omega)]
      rw [htkL] at htk
      exact ⟨p', [], by simpa using htk⟩
    exact (cons_b_abPow_isInfix_left_bound hab hr hinf_L).2
  · right; right; right
    refine ⟨hxt, ?_⟩
    rcases ht with rfl | ⟨d, hda, hdb, hdc, rfl⟩
    · simp at hxt
    · have hxd : x = d := by simpa using hxt
      subst x
      rcases hinf with ⟨p', s', hW⟩
      have hs' : s' = [] := by
        by_contra hne
        have hlen_lt : p'.length + (2 * i + 1) < (altWord a b c r p q [d]).length - 1 := by
          have := congrArg List.length hW
          have hpos := List.length_pos_of_ne_nil hne
          simp at this; omega
        have hcnt_d := count_d_altWord_le_one (r := r) (p := p) (q := q) hda hdb hdc
        have h2 := card_begPos_le_one_of_unique_char (u := [d]) hcnt_d (by simp)
        have hm1 : p'.length + (2 * i + 1) ∈ begPos [d] (altWord a b c r p q [d]) :=
          mem_begPos_iff_exists.mpr
            ⟨p' ++ (b :: abPow a b i), s',
              by simpa [List.append_assoc] using hW.symm, by simp⟩
        have hm2 : (altWord a b c r p q [d]).length - 1 ∈ begPos [d] (altWord a b c r p q [d]) := by
          refine mem_begPos_iff_exists.mpr
            ⟨List.replicate r b ++ abPow a b p ++ [c] ++ abPow a b q, [],
              by unfold altWord; simp [List.append_assoc], ?_⟩
          unfold altWord; simp; omega
        have hsub : ({p'.length + (2 * i + 1), (altWord a b c r p q [d]).length - 1} : Finset ℕ) ⊆
            begPos [d] (altWord a b c r p q [d]) := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption
        have hcard2 : 2 ≤ (begPos [d] (altWord a b c r p q [d])).card := by
          simpa [Finset.card_pair (Nat.ne_of_lt hlen_lt)] using Finset.card_le_card hsub
        omega
      subst hs'
      unfold altWord at hW
      have hEq : p' ++ (b :: abPow a b i) =
          List.replicate r b ++ abPow a b p ++ [c] ++ abPow a b q := by
        have h1 : (p' ++ (b :: abPow a b i)) ++ [d] =
            (List.replicate r b ++ abPow a b p ++ [c] ++ abPow a b q) ++ [d] := by
          simpa [List.append_assoc] using hW
        exact List.append_cancel_right h1
      have hc_not : c ∉ b :: abPow a b i := by
        simp only [List.mem_cons, not_or]
        refine ⟨hbc.symm, fun hc ↦ ?_⟩
        rcases mem_abPow hc with h | h <;> [exact hac h.symm; exact hbc h.symm]
      have hle_q := length_le_two_mul_q_of_suffix_no_c hc_not hEq
      simp only [List.length_cons, length_abPow] at hle_q
      omega

/-- Suffix check in `altWord a b c r p q []`: `abPow a b i <:+ altWord a b c r p q []` implies
`i ≤ q`, and `b :: abPow a b i <:+ altWord a b c r p q []` implies `i < q`. -/
theorem suffix_bounds_altWord_nil {a b c : α} (hac : a ≠ c) (hbc : b ≠ c) {r p q : ℕ} :
    (∀ i, abPow a b i <:+ altWord a b c r p q [] → i ≤ q) ∧
    (∀ i, b :: abPow a b i <:+ altWord a b c r p q [] → i < q) := by
  have hgen : ∀ u : List α, c ∉ u → u <:+ altWord a b c r p q [] → u.length ≤ 2 * q := by
    intro u hcu ⟨p', hp'⟩
    unfold altWord at hp'
    simp only [List.append_nil] at hp'
    exact length_le_two_mul_q_of_suffix_no_c hcu hp'
  refine ⟨fun i h ↦ ?_, fun i h ↦ ?_⟩
  · have hcu : c ∉ abPow a b i := by
      intro hc; rcases mem_abPow hc with h | h <;> [exact hac h.symm; exact hbc h.symm]
    have hle := hgen _ hcu h
    simp at hle; omega
  · have hcu : c ∉ b :: abPow a b i := by
      simp only [List.mem_cons, not_or]
      refine ⟨hbc.symm, fun hc ↦ ?_⟩
      rcases mem_abPow hc with h | h <;> [exact hac h.symm; exact hbc h.symm]
    have hle := hgen _ hcu h
    simp at hle; omega

/-- If `u = abPow a b i` (`i ≥ 1`) exceeds one of `p` or `q` and is at least the other, then
`u` occurs at most once in `altWord a b c r p q t`, so `u ∉ M(W)`. -/
theorem not_mem_maximal_abPow_of_gt [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {r p q i : ℕ} {t : List α}
    (ht : t = [] ∨ ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ t = [d])
    (hi : 1 ≤ i) (hcase : (p < i ∧ q ≤ i) ∨ (q < i ∧ p ≤ i)) :
    abPow a b i ∉ maximalSubstrings (altWord a b c r p q t) := by
  intro hu
  have hne0 : abPow a b i ≠ [] := by
    rcases i with _ | i'
    · omega
    · simp
  have hneW : abPow a b i ≠ altWord a b c r p q t := by
    intro h
    have hc_in : c ∈ altWord a b c r p q t := by unfold altWord; simp
    rw [← h] at hc_in
    rcases mem_abPow hc_in with h1 | h1 <;> [exact hac h1.symm; exact hbc h1.symm]
  have hrep : abPow a b i ∈ maximalRepeats (altWord a b c r p q t) := by
    rw [maximalRepeats_eq]
    exact Finset.mem_erase.mpr ⟨hneW, Finset.mem_erase.mpr ⟨hne0, hu⟩⟩
  have h2 := (mem_maximalRepeats.mp hrep).2.2
  obtain ⟨hat, hbt, _⟩ := not_mem_tail_of_ht ht
  have hc_not : c ∉ abPow a b i := by
    intro hc; rcases mem_abPow hc with h | h <;> [exact hac h.symm; exact hbc h.symm]
  have ht_not : ∀ z ∈ abPow a b i, z ∉ t := by
    intro z hz; rcases mem_abPow hz with rfl | rfl <;> assumption
  have hpos_sub : ∀ k ∈ begPos (abPow a b i) (altWord a b c r p q t),
      (p < i → k = r + 2 * p + 1) ∧ (q < i → k = r) := by
    intro k hk
    rcases mem_begPos_iff_exists.mp hk with ⟨p', s', hW, rfl⟩
    unfold altWord at hW
    have hsplit : p' ++ abPow a b i ++ s' =
        (List.replicate r b ++ abPow a b p) ++ c :: (abPow a b q ++ t) := by
      simpa [List.append_assoc] using hW.symm
    let L := List.replicate r b ++ abPow a b p
    have hnot_c : ¬(p'.length ≤ L.length ∧ L.length < p'.length + 2 * i) := by
      rintro ⟨h1, h2'⟩
      have hc_idx : (p' ++ abPow a b i ++ s')[L.length]? = some c := by
        rw [hsplit, List.getElem?_append_right le_rfl]; simp
      rw [List.append_assoc, List.getElem?_append_right h1,
        List.getElem?_append_left (by simp; omega)] at hc_idx
      exact hc_not (List.mem_of_getElem? hc_idx)
    have hle_L_or_gt : p'.length + 2 * i ≤ L.length ∨ L.length + 1 ≤ p'.length := by omega
    have hleft_cond : p'.length + 2 * i ≤ L.length →
        r ≤ p'.length ∧ p'.length + 2 * i ≤ r + 2 * p := by
      intro hleL
      have hrle : r ≤ p'.length := by
        by_contra hlt
        have hidx1 : (L ++ c :: (abPow a b q ++ t))[p'.length]? = some b := by
          rw [List.getElem?_append_left (by simp [L]; omega),
            List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
          simp [show p'.length < r by omega]
        have hidx2 : (p' ++ abPow a b i ++ s')[p'.length]? = some a := by
          rcases i with _ | i'
          · omega
          · rw [List.append_assoc, List.getElem?_append_right le_rfl]; simp
        rw [hsplit] at hidx2
        exact hab (Option.some.inj (hidx2.symm.trans hidx1))
      exact ⟨hrle, by simpa [L] using hleL⟩
    have hright_cond : L.length + 1 ≤ p'.length →
        p'.length + 2 * i ≤ r + 2 * p + 1 + 2 * q := by
      intro hge
      by_contra hgt
      have hdr := congrArg (List.drop (L.length + 1)) hsplit
      have hdrR : (L ++ c :: (abPow a b q ++ t)).drop (L.length + 1) = abPow a b q ++ t := by
        rw [show L ++ c :: (abPow a b q ++ t) = (L ++ [c]) ++ (abPow a b q ++ t) by
          simp [List.append_assoc], List.drop_left' (by simp)]
      have hdrL : (p' ++ abPow a b i ++ s').drop (L.length + 1) =
          p'.drop (L.length + 1) ++ abPow a b i ++ s' := by
        rw [List.append_assoc, List.drop_append_of_le_length hge, List.append_assoc]
      rw [hdrR, hdrL] at hdr
      let idx := max (abPow a b q).length (p'.drop (L.length + 1)).length
      have hidx_lt : idx < (abPow a b q ++ t).length := by
        rw [← hdr]; dsimp [idx, L] at hgt ⊢
        simp only [List.length_append, List.length_drop, length_abPow,
          List.length_replicate] at hgt ⊢
        omega
      have hxu : (abPow a b q ++ t)[idx] ∈ abPow a b i := by
        have h1 : (p'.drop (L.length + 1) ++ abPow a b i ++ s')[idx]? =
            (abPow a b i)[idx - (p'.drop (L.length + 1)).length]? := by
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_max_right _ _),
            List.getElem?_append_left (by
              dsimp [idx, L] at hgt ⊢
              simp only [List.length_drop, length_abPow, List.length_append,
                List.length_replicate] at hgt ⊢
              omega)]
        exact List.mem_of_getElem? (h1.symm.trans (by rw [hdr, List.getElem?_eq_getElem hidx_lt]))
      have hxt : (abPow a b q ++ t)[idx] ∈ t := by
        have h1 : (abPow a b q ++ t)[idx]? = t[idx - (abPow a b q).length]? :=
          List.getElem?_append_right (Nat.le_max_left _ _)
        exact List.mem_of_getElem? (h1.symm.trans (List.getElem?_eq_getElem hidx_lt))
      exact ht_not _ hxu hxt
    constructor
    · intro hpi
      rcases hle_L_or_gt with hleL | hge
      · have := hleft_cond hleL; omega
      · have := hright_cond hge
        have hlenL : L.length = r + 2 * p := by simp [L]
        have hqi : i = q := by rcases hcase with ⟨_, hq⟩ | ⟨hq, _⟩ <;> omega
        omega
    · intro hqi
      rcases hle_L_or_gt with hleL | hge
      · have := hleft_cond hleL
        have hpi : i = p := by rcases hcase with ⟨hp, _⟩ | ⟨_, hp⟩ <;> omega
        omega
      · have := hright_cond hge
        have hlenL : L.length = r + 2 * p := by simp [L]
        omega
  rcases hcase with ⟨hpi, _⟩ | ⟨hqi, _⟩
  · have hsub : begPos (abPow a b i) (altWord a b c r p q t) ⊆ {r + 2 * p + 1} := fun k hk ↦
      Finset.mem_singleton.mpr ((hpos_sub k hk).1 hpi)
    have hle1 : (begPos (abPow a b i) (altWord a b c r p q t)).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega
  · have hsub : begPos (abPow a b i) (altWord a b c r p q t) ⊆ {r} := fun k hk ↦
      Finset.mem_singleton.mpr ((hpos_sub k hk).2 hqi)
    have hle1 : (begPos (abPow a b i) (altWord a b c r p q t)).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega

/-- Root out-degree of `altWord a b c r p q []` is `3` when `p + q ≥ 1`. -/
theorem outDegree_nil_altWord_nil [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {r p q : ℕ} (hpq : 1 ≤ p + q) :
    outDegree (altWord a b c r p q []) [] = 3 := by
  rw [outDegree_nil]
  have hto : (altWord a b c r p q []).toFinset = {a, b, c} := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    unfold altWord
    simp only [List.append_nil, List.mem_append, List.mem_replicate, List.mem_singleton]
    constructor
    · rintro (((⟨_, rfl⟩ | h1) | rfl) | h2)
      · exact Or.inr (Or.inl rfl)
      · rcases mem_abPow h1 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rcases mem_abPow h2 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | rfl)
      · by_cases hp : 1 ≤ p
        · exact Or.inl (Or.inl (Or.inr (mem_abPow_of_pos hp).1))
        · exact Or.inr (mem_abPow_of_pos (by omega)).1
      · by_cases hp : 1 ≤ p
        · exact Or.inl (Or.inl (Or.inr (mem_abPow_of_pos hp).2))
        · exact Or.inr (mem_abPow_of_pos (by omega)).2
      · exact Or.inl (Or.inr rfl)
  rw [hto, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

/-- Root out-degree of `altWord a b c r p q [d]` is `4` when `p + q ≥ 1` and `a, b, c, d` are
pairwise distinct. -/
theorem outDegree_nil_altWord_singleton [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    {r p q : ℕ} (hpq : 1 ≤ p + q) :
    outDegree (altWord a b c r p q [d]) [] = 4 := by
  rw [outDegree_nil]
  have hto : (altWord a b c r p q [d]).toFinset = {d, a, b, c} := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    unfold altWord
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton]
    constructor
    · rintro ((((⟨_, rfl⟩ | h1) | rfl) | h2) | rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases mem_abPow h1 with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · rcases mem_abPow h2 with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr rfl
      · left
        by_cases hp : 1 ≤ p
        · exact Or.inl (Or.inl (Or.inr (mem_abPow_of_pos hp).1))
        · exact Or.inr (mem_abPow_of_pos (by omega)).1
      · left
        by_cases hp : 1 ≤ p
        · exact Or.inl (Or.inl (Or.inr (mem_abPow_of_pos hp).2))
        · exact Or.inr (mem_abPow_of_pos (by omega)).2
      · exact Or.inl (Or.inl (Or.inr rfl))
  rw [hto, Finset.card_insert_of_notMem (by simp [hda, hdb, hdc]),
    Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

end Papers.arxiv_2303_01726
