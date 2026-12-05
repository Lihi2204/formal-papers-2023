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

public import Papers.arxiv_2303_01726.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Insert
import Mathlib.Data.List.TakeDrop

/-!
# CDAWG Preliminaries and Left-End Edit Combinatorics

This module proves derived preliminary results from Section 2 of `arXiv:2303.01726`
(`maximalRepeats_eq`, `cdawgSize_replicate`, `three_le_length_of_three_le_cdawgSize`) and shared
left-end edit combinatorics lemmas used across the insertion, deletion, and substitution analyses.

## Main results

- `outDegree_self`, `outDegree_nil`, `outDegree_pos_of_ne_self`: fundamental properties of
  $\mathsf{d}_T(x)$.
- `maximalRepeats_eq`: the maximal repeats coincide with
  $\mathsf{M}(T) \setminus \{\varepsilon, T\}$.
- `cdawgSize_replicate`: exact CDAWG size $\mathsf{e}(a^n) = n$ for unary strings.
- `three_le_length_of_three_le_cdawgSize`: $\mathsf{e}(T) \ge 3 \implies |T| \ge 3$.
- `cdawgSize_diff_le_new_add_existing`: decomposition of $\mathsf{e}(T_2) - \mathsf{e}(T_1)$
  into new-node out-degrees plus existing-node branch increases.
-/

public section

namespace Papers.arxiv_2303_01726

section ListHelpers

variable {α : Type*}

/-- `u` is a substring of `a :: T` iff `u` is a prefix of `a :: T` or a substring of `T`. -/
theorem isInfix_cons_iff {u T : List α} {a : α} :
    u <:+: a :: T ↔ u <+: a :: T ∨ u <:+: T := by
  constructor
  · rintro ⟨p, s, h⟩
    rcases p with _ | ⟨p₀, p'⟩
    · exact Or.inl ⟨s, by simpa using h⟩
    · exact Or.inr ⟨p', s, by simpa using (List.cons.inj (by simpa using h)).2⟩
  · rintro (⟨s, h⟩ | ⟨p, s, h⟩)
    · exact ⟨[], s, by simpa using h⟩
    · exact ⟨a :: p, s, by simpa using congrArg (a :: ·) h⟩

/-- If `a :: x` is a suffix of `a :: T`, then `x` is a suffix of `T`. -/
theorem isSuffix_of_cons_isSuffix_cons {a : α} {x T : List α} (h : a :: x <:+ a :: T) :
    x <:+ T := by
  rcases h with ⟨p, hp⟩
  rcases p with _ | ⟨p₀, p'⟩
  · exact ⟨[], by simpa using hp⟩
  · exact ⟨p' ++ [a], by
      have h2 := (List.cons.inj (by simpa [List.append_assoc] using hp)).2
      simpa [List.append_assoc] using h2⟩

/-- If `a` occurs in `T` and `T` does not start with `a`, then some `b ≠ a` immediately
precedes `a` in `T`. -/
theorem exists_ne_leftExt_of_head_ne {a : α} {T : List α} (ha : a ∈ T)
    (hhead : T.head? ≠ some a) : ∃ b, b ≠ a ∧ [b, a] <:+: T := by
  classical
  induction T with
  | nil => simp at ha
  | cons x xs ih =>
    have hxa : x ≠ a := by
      intro h; subst h; exact hhead rfl
    have ha' : a ∈ xs := by
      simpa [hxa.symm] using ha
    rcases xs with _ | ⟨y, ys⟩
    · simp at ha'
    · by_cases hya : y = a
      · subst hya
        exact ⟨x, hxa, ⟨[], ys, by simp⟩⟩
      · obtain ⟨b, hba, hinf⟩ := ih ha' (by simp [hya])
        exact ⟨b, hba, isInfix_cons_iff.mpr (Or.inr hinf)⟩

/-- If `a` occurs in `T`, then either `[a]` is a suffix of `T` or some `b ≠ a` immediately
follows `a` in `T`. -/
theorem isSuffix_or_exists_ne_rightExt {a : α} {T : List α} (ha : a ∈ T) :
    [a] <:+ T ∨ ∃ b, b ≠ a ∧ [a, b] <:+: T := by
  classical
  induction T with
  | nil => simp at ha
  | cons x xs ih =>
    rcases xs with _ | ⟨y, ys⟩
    · have hxa : x = a := (by simpa using ha : a = x).symm
      subst x
      exact Or.inl List.suffix_rfl
    · by_cases ha' : a ∈ y :: ys
      · rcases ih ha' with hsuf | ⟨b, hba, hinf⟩
        · rcases hsuf with ⟨p, hp⟩
          exact Or.inl ⟨x :: p, by simpa using congrArg (x :: ·) hp⟩
        · exact Or.inr ⟨b, hba, isInfix_cons_iff.mpr (Or.inr hinf)⟩
      · have hxa : x = a := by
          rcases List.mem_cons.mp ha with h | h
          · exact h.symm
          · exact (ha' h).elim
        subst x
        have hya : y ≠ a := fun h ↦ ha' (h ▸ List.mem_cons_self)
        exact Or.inr ⟨y, hya, ⟨[], ys, by simp⟩⟩

/-- If `x <+: a :: x`, then `x = List.replicate x.length a`. -/
theorem eq_replicate_of_isPrefix_cons_self {a : α} {x : List α} (h : x <+: a :: x) :
    x = List.replicate x.length a := by
  induction x with
  | nil => rfl
  | cons c xs ih =>
    rcases h with ⟨s, hs⟩
    have hca : c = a := (List.cons.inj hs).1
    subst c
    have htail : xs <+: a :: xs := ⟨s, (List.cons.inj hs).2⟩
    simpa [List.replicate_succ] using congrArg (a :: ·) (ih htail)

/-- If `a :: x = x ++ [b]`, then `x = List.replicate x.length a` and `b = a`. -/
theorem eq_replicate_and_eq_of_cons_eq_append_singleton {a b : α} {x : List α}
    (h : a :: x = x ++ [b]) : x = List.replicate x.length a ∧ b = a := by
  have hx : x = List.replicate x.length a :=
    eq_replicate_of_isPrefix_cons_self ⟨[b], h.symm⟩
  refine ⟨hx, ?_⟩
  rw [hx] at h
  have h1 := congrArg List.getLast? h
  have h2 : (a :: List.replicate x.length a).getLast? = some a := by
    rw [← List.replicate_succ, List.getLast?_replicate]
    simp
  simp [h2] at h1
  exact h1.symm

end ListHelpers

section Prelims

variable {α : Type*} [DecidableEq α]

/-- `outDegree T T = 0`. -/
@[simp]
theorem outDegree_self (T : List α) : outDegree T T = 0 := by
  rw [outDegree_eq_card_rightExts, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc
  have hlen := (mem_rightExts.mp hc).length_le
  simp at hlen

/-- `outDegree T []` equals the number of distinct characters occurring in `T`. -/
theorem outDegree_nil (T : List α) : outDegree T [] = T.toFinset.card := by
  rw [outDegree_eq_card_rightExts]
  congr 1
  ext c
  simp only [mem_rightExts, List.nil_append, List.mem_toFinset]
  constructor
  · rintro ⟨p, s, rfl⟩; simp
  · intro hc
    obtain ⟨p, s, rfl⟩ := List.append_of_mem hc
    exact ⟨p, s, by simp⟩

/-- Every maximal substring `x ≠ T` has at least one right-extension in `T`. -/
theorem outDegree_pos_of_ne_self {T x : List α} (hx : x ∈ maximalSubstrings T) (hne : x ≠ T) :
    0 < outDegree T x := by
  rw [outDegree_eq_card_rightExts, Finset.card_pos]
  rcases (mem_rightMaximal_iff.mp (mem_maximalSubstrings.mp hx).2).2 with hsuf | htwo
  · rcases (mem_leftMaximal_iff.mp (mem_maximalSubstrings.mp hx).1).2 with hpref | htwoL
    · rcases hpref with ⟨s, hs⟩
      have hsne : s ≠ [] := by
        intro hnil; subst hnil; exact hne (by simpa using hs)
      rcases s with _ | ⟨c, s'⟩
      · exact (hsne rfl).elim
      exact ⟨c, mem_rightExts.mpr ⟨[], s', by simpa using hs⟩⟩
    · obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (leftExts x T).card)
      rcases mem_leftExts.mp hc₁ with ⟨p₁, s₁, hT₁⟩
      rcases mem_leftExts.mp hc₂ with ⟨p₂, s₂, hT₂⟩
      by_cases hs₁ : s₁ = []
      · by_cases hs₂ : s₂ = []
        · subst hs₁; subst hs₂
          have heq : p₁ ++ (c₁ :: x) = p₂ ++ (c₂ :: x) := by simpa using hT₁.trans hT₂.symm
          have h1 : (p₁ ++ [c₁]) ++ x = (p₂ ++ [c₂]) ++ x := by
            simpa [List.append_assoc] using heq
          have h2 : p₁ ++ [c₁] = p₂ ++ [c₂] := List.append_cancel_right h1
          have h3 : (p₁ ++ [c₁]).getLast? = (p₂ ++ [c₂]).getLast? := congrArg List.getLast? h2
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton, List.getLast?_singleton] at h3
          exact (hcne (Option.some.inj h3)).elim
        · rcases s₂ with _ | ⟨d, s₂'⟩
          · exact (hs₂ rfl).elim
          exact ⟨d, mem_rightExts.mpr ⟨p₂ ++ [c₂], s₂', by simpa [List.append_assoc] using hT₂⟩⟩
      · rcases s₁ with _ | ⟨d, s₁'⟩
        · exact (hs₁ rfl).elim
        exact ⟨d, mem_rightExts.mpr ⟨p₁ ++ [c₁], s₁', by simpa [List.append_assoc] using hT₁⟩⟩
  · exact Finset.card_pos.mp (by omega)

/-- Section 2 remark (`main.tex:209-211`): the maximal repeats of `T` coincide with
`M(T) \ {ε, T}`. -/
theorem maximalRepeats_eq (T : List α) :
    maximalRepeats T = ((maximalSubstrings T).erase []).erase T := by
  ext x
  simp only [mem_maximalRepeats, Finset.mem_erase]
  constructor
  · rintro ⟨hx, hne, hcard⟩
    refine ⟨?_, hne, hx⟩
    intro hxT
    subst x
    have hsub : begPos T T ⊆ {0} := by
      intro i hi
      have hle := (mem_begPos.mp hi).1
      simp only [Finset.mem_singleton]
      omega
    have hle1 : (begPos T T).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega
  · rintro ⟨hneT, hne0, hx⟩
    refine ⟨hx, hne0, ?_⟩
    by_contra hlt
    have hinf : x <:+: T := isInfix_of_mem_maximalSubstrings hx
    obtain ⟨i₀, hi₀⟩ := begPos_nonempty_iff_isInfix.mpr hinf
    have huniq : ∀ i ∈ begPos x T, i = i₀ := by
      intro i hi
      by_contra hne
      have hsub : ({i, i₀} : Finset ℕ) ⊆ begPos x T := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      have h2 : 2 ≤ (begPos x T).card := by
        simpa [Finset.card_pair hne] using Finset.card_le_card hsub
      omega
    have hpref : x <+: T := by
      rcases (mem_leftMaximal_iff.mp (mem_maximalSubstrings.mp hx).1).2 with hp | htwoL
      · exact hp
      · exfalso
        obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (leftExts x T).card)
        rcases mem_leftExts.mp hc₁ with ⟨p₁, s₁, hT₁⟩
        rcases mem_leftExts.mp hc₂ with ⟨p₂, s₂, hT₂⟩
        have hi₁ : p₁.length + 1 ∈ begPos x T :=
          mem_begPos_iff_exists.mpr
            ⟨p₁ ++ [c₁], s₁, by simpa [List.append_assoc] using hT₁.symm, by simp⟩
        have hi₂ : p₂.length + 1 ∈ begPos x T :=
          mem_begPos_iff_exists.mpr
            ⟨p₂ ++ [c₂], s₂, by simpa [List.append_assoc] using hT₂.symm, by simp⟩
        have hp_eq : p₁.length = p₂.length := by
          have := (huniq _ hi₁).trans (huniq _ hi₂).symm
          omega
        have h1 : p₁.length ∈ begPos (c₁ :: x) T :=
          mem_begPos_iff_exists.mpr ⟨p₁, s₁, hT₁.symm, rfl⟩
        have h2 : p₁.length ∈ begPos (c₂ :: x) T :=
          mem_begPos_iff_exists.mpr ⟨p₂, s₂, hT₂.symm, hp_eq.symm⟩
        have heq := eq_of_mem_begPos_of_length_eq h1 h2 (by simp)
        exact hcne (List.cons.inj heq).1
    have hsuf : x <:+ T := by
      rcases (mem_rightMaximal_iff.mp (mem_maximalSubstrings.mp hx).2).2 with hs | htwoR
      · exact hs
      · exfalso
        obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (rightExts x T).card)
        rcases mem_rightExts.mp hc₁ with ⟨p₁, s₁, hT₁⟩
        rcases mem_rightExts.mp hc₂ with ⟨p₂, s₂, hT₂⟩
        have hi₁ : p₁.length ∈ begPos x T :=
          mem_begPos_iff_exists.mpr
            ⟨p₁, c₁ :: s₁, by simpa [List.append_assoc] using hT₁.symm, rfl⟩
        have hi₂ : p₂.length ∈ begPos x T :=
          mem_begPos_iff_exists.mpr
            ⟨p₂, c₂ :: s₂, by simpa [List.append_assoc] using hT₂.symm, rfl⟩
        have hp_eq : p₁.length = p₂.length := (huniq _ hi₁).trans (huniq _ hi₂).symm
        have h1 : p₁.length ∈ begPos (x ++ [c₁]) T :=
          mem_begPos_iff_exists.mpr ⟨p₁, s₁, hT₁.symm, rfl⟩
        have h2 : p₁.length ∈ begPos (x ++ [c₂]) T :=
          mem_begPos_iff_exists.mpr ⟨p₂, s₂, hT₂.symm, hp_eq.symm⟩
        have heq := eq_of_mem_begPos_of_length_eq h1 h2 (by simp)
        exact hcne (List.cons.inj (List.append_cancel_left heq)).1
    have h0 : 0 ∈ begPos x T := zero_mem_begPos_iff_isPrefix.mpr hpref
    have hlast := sub_length_mem_begPos_iff_isSuffix.mpr hsuf
    have hlen : T.length - x.length = 0 := (huniq _ hlast.2).trans (huniq _ h0).symm
    rcases hpref with ⟨s, hs⟩
    have hs0 : s = [] := List.eq_nil_of_length_eq_zero
      (by have := congrArg List.length hs; simp at this; omega)
    exact hneT (by simpa [hs0] using hs)

/-- `M(a^n) = { a^k | 0 ≤ k ≤ n }`. -/
theorem maximalSubstrings_replicate (n : ℕ) (a : α) :
    maximalSubstrings (List.replicate n a) =
      (Finset.range (n + 1)).image (fun k ↦ List.replicate k a) := by
  ext u
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · intro hu
    have hinf := isInfix_of_mem_maximalSubstrings hu
    rcases hinf with ⟨p, s, hT⟩
    have hlen : u.length ≤ n := by
      have := congrArg List.length hT
      simp at this
      omega
    have hu_rep : u = List.replicate u.length a := by
      apply List.eq_replicate_iff.mpr
      refine ⟨rfl, fun x hx ↦ ?_⟩
      have hxT : x ∈ List.replicate n a := by rw [← hT]; simp [hx]
      exact List.eq_of_mem_replicate hxT
    exact ⟨u.length, by omega, hu_rep.symm⟩
  · rintro ⟨k, hk, rfl⟩
    have hpref : List.replicate k a <+: List.replicate n a :=
      ⟨List.replicate (n - k) a, by rw [← List.replicate_add]; congr 1; omega⟩
    have hsuf : List.replicate k a <:+ List.replicate n a :=
      ⟨List.replicate (n - k) a, by rw [← List.replicate_add]; congr 1; omega⟩
    rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
    exact ⟨⟨hpref.isInfix, Or.inl hpref⟩, ⟨hpref.isInfix, Or.inl hsuf⟩⟩

/-- For a unary string `a^n`, `outDegree (a^n) (a^k) = 1` when `k < n`. -/
theorem outDegree_replicate {n k : ℕ} (a : α) (hk : k < n) :
    outDegree (List.replicate n a) (List.replicate k a) = 1 := by
  rw [outDegree_eq_card_rightExts]
  have heq : rightExts (List.replicate k a) (List.replicate n a) = {a} := by
    ext c
    simp only [mem_rightExts, Finset.mem_singleton]
    constructor
    · rintro ⟨p, s, hT⟩
      have hc : c ∈ List.replicate n a := by rw [← hT]; simp
      exact List.eq_of_mem_replicate hc
    · intro hca
      subst c
      refine ⟨[], List.replicate (n - k - 1) a, ?_⟩
      simp only [List.nil_append]
      rw [show [a] = List.replicate 1 a from rfl, ← List.replicate_add, ← List.replicate_add]
      congr 1
      omega
  rw [heq, Finset.card_singleton]

/-- Exact CDAWG size of a unary string: `e(a^n) = n`.
Consequently `e(a^{n+1}) - e(a^n) = 1` and `e(a^{n-1}) - e(a^n) = -1` (Section 2). -/
theorem cdawgSize_replicate (n : ℕ) (a : α) : cdawgSize (List.replicate n a) = n := by
  rw [cdawgSize_eq_sum_outDegree, maximalSubstrings_replicate, Finset.sum_image]
  · rw [Finset.sum_range_succ, outDegree_self, add_zero]
    calc
      ∑ k ∈ Finset.range n, outDegree (List.replicate n a) (List.replicate k a)
          = ∑ _k ∈ Finset.range n, 1 :=
              Finset.sum_congr rfl fun k hk ↦ outDegree_replicate a (Finset.mem_range.mp hk)
      _ = n := by simp
  · intro i _ j _ h
    simpa using congrArg List.length h

/-- `e([]) = 0`. -/
@[simp]
theorem cdawgSize_nil : cdawgSize ([] : List α) = 0 := by
  rw [cdawgSize_eq_sum_outDegree]
  have hM : maximalSubstrings ([] : List α) = {[]} := by
    ext u
    simp only [Finset.mem_singleton]
    exact ⟨fun hu ↦ List.eq_nil_of_length_eq_zero
      (by simpa using (isInfix_of_mem_maximalSubstrings hu).length_le),
      fun hu ↦ by rw [hu]; exact nil_mem_maximalSubstrings []⟩
  rw [hM, Finset.sum_singleton, outDegree_self]

/-- Any string of length 1 has `e(T) = 1`. -/
theorem cdawgSize_singleton (a : α) : cdawgSize [a] = 1 := by
  simpa using cdawgSize_replicate 1 a

/-- Any string of length 2 has `e(T) = 2`. -/
theorem cdawgSize_pair (a b : α) : cdawgSize [a, b] = 2 := by
  by_cases hab : a = b
  · subst hab
    simpa using cdawgSize_replicate 2 a
  · have hM : maximalSubstrings [a, b] = {[], [a, b]} := by
      ext u
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hu
        have hinf := isInfix_of_mem_maximalSubstrings hu
        rcases u with _ | ⟨x, _ | ⟨y, z⟩⟩
        · exact Or.inl rfl
        · exfalso
          have hx : x = a ∨ x = b := by
            rcases hinf with ⟨p, s, hT⟩
            have : x ∈ [a, b] := by rw [← hT]; simp
            simpa using this
          rcases hx with hxa | hxb
          · subst x
            rcases (mem_rightMaximal_iff.mp (mem_maximalSubstrings.mp hu).2).2 with hsuf | htwo
            · rcases hsuf with ⟨p, hp⟩
              rcases p with _ | ⟨p₀, _ | ⟨p₁, p₂⟩⟩
              · simp at hp
              · exact hab (by simpa using hp : p₀ = a ∧ a = b).2
              · simp at hp
            · have hsub : rightExts [a] [a, b] ⊆ {b} := by
                intro c hc
                simp only [Finset.mem_singleton]
                rcases mem_rightExts.mp hc with ⟨p, s, hT⟩
                rcases p with _ | ⟨p₀, p'⟩
                · exact (by simpa using hT : c = b ∧ s = []).1
                · have hlen := congrArg List.length hT; simp at hlen; omega
              have := Finset.card_le_card hsub
              simp at this
              omega
          · subst x
            rcases (mem_leftMaximal_iff.mp (mem_maximalSubstrings.mp hu).1).2 with hpref | htwo
            · rcases hpref with ⟨s, hs⟩
              exact hab (List.cons.inj (by simpa using hs)).1.symm
            · have hsub : leftExts [b] [a, b] ⊆ {a} := by
                intro c hc
                simp only [Finset.mem_singleton]
                rcases mem_leftExts.mp hc with ⟨p, s, hT⟩
                rcases p with _ | ⟨p₀, p'⟩
                · exact (List.cons.inj (by simpa using hT)).1
                · have hlen := congrArg List.length hT; simp at hlen; omega
              have := Finset.card_le_card hsub
              simp at this
              omega
        · have hlen := hinf.length_le
          have hz : z = [] := by simpa using hlen
          subst hz
          rcases hinf with ⟨p, s, hT⟩
          have hp : p = [] := List.eq_nil_of_length_eq_zero
            (by have := congrArg List.length hT; simp at this; omega)
          have hs : s = [] := List.eq_nil_of_length_eq_zero
            (by have := congrArg List.length hT; simp at this; omega)
          subst hp; subst hs
          exact Or.inr (by simpa using hT)
      · rintro (rfl | rfl)
        · exact nil_mem_maximalSubstrings _
        · exact self_mem_maximalSubstrings _
    rw [cdawgSize_eq_sum_outDegree, hM, Finset.sum_pair (by simp), outDegree_self, add_zero,
      outDegree_nil]
    have hto : ([a, b] : List α).toFinset = {a, b} := by ext c; simp
    rw [hto, Finset.card_pair hab]

/-- Section 3.1 (`main.tex:465`): if `e(T) ≥ 3`, then `|T| ≥ 3`. -/
theorem three_le_length_of_three_le_cdawgSize {T : List α} (h : 3 ≤ cdawgSize T) :
    3 ≤ T.length := by
  rcases T with _ | ⟨a, _ | ⟨b, tl⟩⟩
  · rw [cdawgSize_nil] at h; omega
  · rw [cdawgSize_singleton] at h; omega
  · rcases tl with _ | ⟨c, tl'⟩
    · rw [cdawgSize_pair] at h; omega
    · simp

/-- `rightExts x T ⊆ rightExts x (a :: T)`. -/
theorem rightExts_subset_cons (x T : List α) (a : α) :
    rightExts x T ⊆ rightExts x (a :: T) := by
  intro c hc
  exact mem_rightExts.mpr (isInfix_cons_iff.mpr (Or.inr (mem_rightExts.mp hc)))

/-- Prepending a character never decreases out-degree: `d_T(x) ≤ d_{aT}(x)`. -/
theorem outDegree_le_cons (x T : List α) (a : α) :
    outDegree T x ≤ outDegree (a :: T) x := by
  rw [outDegree_eq_card_rightExts, outDegree_eq_card_rightExts]
  exact Finset.card_le_card (rightExts_subset_cons x T a)

/-- Right-maximality is preserved under prepending a character. -/
theorem rightMaximal_cons_of_rightMaximal {x T : List α} {a : α} (hx : x ∈ rightMaximal T) :
    x ∈ rightMaximal (a :: T) := by
  rw [mem_rightMaximal_iff] at hx ⊢
  refine ⟨isInfix_cons_iff.mpr (Or.inr hx.1), ?_⟩
  rcases hx.2 with ⟨p, hp⟩ | htwo
  · exact Or.inl ⟨a :: p, by simpa using congrArg (a :: ·) hp⟩
  · exact Or.inr (le_trans htwo (Finset.card_le_card (rightExts_subset_cons x T a)))

/-- `rightExts (a :: x) (a :: T) ⊆ rightExts x T`. -/
theorem rightExts_cons_subset (a : α) (x T : List α) :
    rightExts (a :: x) (a :: T) ⊆ rightExts x T := by
  intro c hc
  rw [mem_rightExts] at hc ⊢
  rcases hc with ⟨p, s, h⟩
  rcases p with _ | ⟨p₀, p'⟩
  · exact ⟨[], s, by simpa using h⟩
  · exact ⟨p' ++ [a], s, by
      have h2 := (List.cons.inj (by simpa [List.append_assoc] using h)).2
      simpa [List.append_assoc] using h2⟩

/-- Any new maximal substring `u ∈ M(aT) \ M(T)` must be a prefix of `aT`. -/
theorem isPrefix_of_mem_maximal_cons_not_mem {a : α} {u T : List α}
    (hu1 : u ∈ maximalSubstrings (a :: T)) (hu2 : u ∉ maximalSubstrings T) :
    u <+: a :: T := by
  by_contra hnpref
  have hinf1 : u <:+: a :: T := isInfix_of_mem_maximalSubstrings hu1
  have hinfT : u <:+: T := (isInfix_cons_iff.mp hinf1).resolve_left hnpref
  have hR1 : u ∈ rightMaximal (a :: T) := (mem_maximalSubstrings.mp hu1).2
  have hL1 : u ∈ leftMaximal (a :: T) := (mem_maximalSubstrings.mp hu1).1
  have hRT : u ∈ rightMaximal T := by
    rw [mem_rightMaximal_iff]
    refine ⟨hinfT, ?_⟩
    rcases (mem_rightMaximal_iff.mp hR1).2 with hsuf | htwo
    · left
      rcases hsuf with ⟨p, hp⟩
      rcases p with _ | ⟨p₀, p'⟩
      · exact (hnpref ⟨[], by simpa using hp⟩).elim
      · exact ⟨p', (List.cons.inj (by simpa using hp)).2⟩
    · right
      have hsub : rightExts u (a :: T) ⊆ rightExts u T := by
        intro c hc
        rw [mem_rightExts] at hc ⊢
        rcases isInfix_cons_iff.mp hc with hprefc | hinfc
        · exfalso
          rcases hprefc with ⟨s, hs⟩
          exact hnpref ⟨c :: s, by simpa [List.append_assoc] using hs⟩
        · exact hinfc
      exact le_trans htwo (Finset.card_le_card hsub)
  have hLT : u ∈ leftMaximal T := by
    rw [mem_leftMaximal_iff]
    refine ⟨hinfT, ?_⟩
    by_cases hprefT : u <+: T
    · exact Or.inl hprefT
    · right
      rcases (mem_leftMaximal_iff.mp hL1).2 with hp | htwo
      · exact (hnpref hp).elim
      · have hsub : leftExts u (a :: T) ⊆ leftExts u T := by
          intro c hc
          rw [mem_leftExts] at hc ⊢
          rcases isInfix_cons_iff.mp hc with hprefc | hinfc
          · exfalso
            rcases hprefc with ⟨s, hs⟩
            exact hprefT ⟨s, (List.cons.inj (by simpa using hs)).2⟩
          · exact hinfc
        exact le_trans htwo (Finset.card_le_card hsub)
  exact hu2 (mem_maximalSubstrings.mpr ⟨hLT, hRT⟩)

/-- If `[a, a] <:+: T` and `T` does not start with `a`, then `[a] ∈ M(T)`. -/
theorem mem_maximalSubstrings_singleton_of_pair {a : α} {T : List α}
    (haa : [a, a] <:+: T) (hhead : T.head? ≠ some a) : [a] ∈ maximalSubstrings T := by
  have ha : a ∈ T := by
    rcases haa with ⟨p, s, rfl⟩; simp
  have hainf : [a] <:+: T := by
    obtain ⟨p, s, rfl⟩ := List.append_of_mem ha
    exact ⟨p, s, by simp⟩
  rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
  refine ⟨⟨hainf, Or.inr ?_⟩, ⟨hainf, ?_⟩⟩
  · obtain ⟨b, hba, hba_inf⟩ := exists_ne_leftExt_of_head_ne ha hhead
    have hsub : ({a, b} : Finset α) ⊆ leftExts [a] T := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact mem_leftExts.mpr haa
      · exact mem_leftExts.mpr hba_inf
    simpa [Finset.card_pair hba.symm] using Finset.card_le_card hsub
  · rcases isSuffix_or_exists_ne_rightExt ha with hsuf | ⟨b, hba, hab_inf⟩
    · exact Or.inl hsuf
    · right
      have hsub : ({a, b} : Finset α) ⊆ rightExts [a] T := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact mem_rightExts.mpr haa
        · exact mem_rightExts.mpr hab_inf
      simpa [Finset.card_pair hba.symm] using Finset.card_le_card hsub

/-- Universal decomposition of `e(T₂) - e(T₁)` into the sum of out-degrees of new nodes
`M(T₂) \ M(T₁)` plus the sum of positive out-degree increases on surviving nodes
`M(T₁) ∩ M(T₂)`. -/
theorem cdawgSize_diff_le_new_add_existing (T₁ T₂ : List α) :
    (cdawgSize T₂ : ℤ) - (cdawgSize T₁ : ℤ) ≤
      ((∑ u ∈ maximalSubstrings T₂ \ maximalSubstrings T₁, outDegree T₂ u : ℕ) : ℤ) +
      ((∑ y ∈ maximalSubstrings T₁ ∩ maximalSubstrings T₂,
          (outDegree T₂ y - outDegree T₁ y) : ℕ) : ℤ) := by
  rw [cdawgSize_eq_sum_outDegree T₂, cdawgSize_eq_sum_outDegree T₁]
  have hsplit2 :
      ∑ u ∈ maximalSubstrings T₂, outDegree T₂ u =
        (∑ u ∈ maximalSubstrings T₂ \ maximalSubstrings T₁, outDegree T₂ u) +
        (∑ y ∈ maximalSubstrings T₁ ∩ maximalSubstrings T₂, outDegree T₂ y) := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
      Finset.sdiff_union_inter]
  have hle1 :
      ∑ y ∈ maximalSubstrings T₁ ∩ maximalSubstrings T₂, outDegree T₁ y ≤
        ∑ x ∈ maximalSubstrings T₁, outDegree T₁ x :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_left
  have hdiff : ∀ s : Finset (List α),
      ((∑ y ∈ s, outDegree T₂ y : ℕ) : ℤ) - ((∑ y ∈ s, outDegree T₁ y : ℕ) : ℤ) ≤
        ((∑ y ∈ s, (outDegree T₂ y - outDegree T₁ y) : ℕ) : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
        Int.natCast_add, Int.natCast_add, Int.natCast_add]
      omega
  have hdiff' := hdiff (maximalSubstrings T₁ ∩ maximalSubstrings T₂)
  rw [hsplit2, Int.natCast_add]
  omega

/-- Maximal substrings of `a :: b^m` for `a ≠ b` and `m ≥ 1`. -/
theorem maximalSubstrings_cons_replicate {a b : α} (hab : a ≠ b) {m : ℕ} (hm : 1 ≤ m) :
    maximalSubstrings (a :: List.replicate m b) =
      insert (a :: List.replicate m b)
        ((Finset.range m).image fun k ↦ List.replicate k b) := by
  ext u
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hu
    by_cases huT : u = a :: List.replicate m b
    · exact Or.inl huT
    · right
      have hinf := isInfix_of_mem_maximalSubstrings hu
      by_cases ha : a ∈ u
      · exfalso
        rcases hinf with ⟨p, s, hT⟩
        have hp : p = [] := by
          rcases p with _ | ⟨p₀, p'⟩
          · rfl
          · have h1 := (List.cons.inj (by simpa using hT)).2
            have ha' : a ∈ List.replicate m b := by rw [← h1]; simp [ha]
            exact (hab (List.eq_of_mem_replicate ha')).elim
        subst hp
        simp only [List.nil_append] at hT
        have hR := (mem_rightMaximal_iff.mp (mem_maximalSubstrings.mp hu).2).2
        rcases hR with hsuf | htwo
        · rcases hsuf with ⟨p', hp'⟩
          have hp'ne : p' ≠ [] := by
            intro hnil; subst hnil; exact huT (by simpa using hp')
          rcases p' with _ | ⟨p₀, p''⟩
          · exact (hp'ne rfl).elim
          · have h1 := (List.cons.inj (by simpa using hp')).2
            have ha' : a ∈ List.replicate m b := by rw [← h1]; simp [ha]
            exact (hab (List.eq_of_mem_replicate ha')).elim
        · have hsub : rightExts u (a :: List.replicate m b) ⊆ {b} := by
            intro c hc
            simp only [Finset.mem_singleton]
            rcases mem_rightExts.mp hc with ⟨p', s', hT'⟩
            have hp' : p' = [] := by
              rcases p' with _ | ⟨p₀, p''⟩
              · rfl
              · have h1 := (List.cons.inj (by simpa using hT')).2
                have ha' : a ∈ List.replicate m b := by rw [← h1]; simp [ha]
                exact (hab (List.eq_of_mem_replicate ha')).elim
            subst hp'
            have hune : u ≠ [] := fun hnil ↦ by simp [hnil] at ha
            rcases u with _ | ⟨u₀, u'⟩
            · exact (hune rfl).elim
            · have h1 := (List.cons.inj (by simpa [List.append_assoc] using hT')).2
              have hc' : c ∈ List.replicate m b := by rw [← h1]; simp
              exact List.eq_of_mem_replicate hc'
          have hle1 : (rightExts u (a :: List.replicate m b)).card ≤ 1 := by
            simpa using Finset.card_le_card hsub
          omega
      · have hrep : u = List.replicate u.length b := by
          apply List.eq_replicate_iff.mpr
          refine ⟨rfl, fun x hx ↦ ?_⟩
          rcases hinf with ⟨p, s, hT⟩
          have hxT : x ∈ a :: List.replicate m b := by rw [← hT]; simp [hx]
          rcases List.mem_cons.mp hxT with rfl | hxrep
          · exact (ha hx).elim
          · exact List.eq_of_mem_replicate hxrep
        have hlenlt : u.length < m := by
          have hlenle : u.length ≤ m := by
            rcases hinf with ⟨p, s, hT⟩
            have hpne : p ≠ [] ∨ u = [] := by
              rcases p with _ | ⟨_, _⟩
              · right
                rcases u with _ | ⟨u₀, u'⟩
                · rfl
                · have hu0 : u₀ = a := (List.cons.inj (by simpa using hT)).1
                  exact (ha (hu0 ▸ List.mem_cons_self)).elim
              · exact Or.inl (List.cons_ne_nil _ _)
            rcases hpne with hpne | rfl
            · have := congrArg List.length hT
              have hppos : 1 ≤ p.length := List.length_pos_of_ne_nil hpne
              simp at this; omega
            · simp
          by_contra hge
          have hlenEq : u.length = m := by omega
          have huEq : u = List.replicate m b := hlenEq ▸ hrep
          subst huEq
          have hL := (mem_leftMaximal_iff.mp (mem_maximalSubstrings.mp hu).1).2
          rcases hL with hpref | htwo
          · rcases hpref with ⟨s, hs⟩
            have hba : b = a := by
              rcases m with _ | m'
              · omega
              · rw [List.replicate_succ, List.cons_append] at hs
                exact (List.cons.inj hs).1
            exact hab hba.symm
          · have hsub : leftExts (List.replicate m b) (a :: List.replicate m b) ⊆ {a} := by
              intro c hc
              simp only [Finset.mem_singleton]
              rcases mem_leftExts.mp hc with ⟨p, s, hT⟩
              have hlen := congrArg List.length hT
              simp at hlen
              have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hp
              exact (List.cons.inj (by simpa using hT)).1
            have hle1 : (leftExts (List.replicate m b) (a :: List.replicate m b)).card ≤ 1 := by
              simpa using Finset.card_le_card hsub
            omega
        exact ⟨u.length, hlenlt, hrep.symm⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact self_mem_maximalSubstrings _
    · rcases k with _ | k'
      · exact nil_mem_maximalSubstrings _
      · have hinf : List.replicate (k' + 1) b <:+: a :: List.replicate m b := by
          refine ⟨[a], List.replicate (m - (k' + 1)) b, ?_⟩
          simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
          rw [← List.replicate_add]
          congr 1
          omega
        rw [mem_maximalSubstrings, mem_leftMaximal_iff, mem_rightMaximal_iff]
        refine ⟨⟨hinf, Or.inr ?_⟩, ⟨hinf, Or.inl ?_⟩⟩
        · have hsub : ({a, b} : Finset α) ⊆
              leftExts (List.replicate (k' + 1) b) (a :: List.replicate m b) := by
            intro c hc
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with hca | hcb
            · subst c
              exact mem_leftExts.mpr ⟨[], List.replicate (m - (k' + 1)) b, by
                simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and]
                rw [← List.replicate_add]; congr 1; omega⟩
            · subst c
              exact mem_leftExts.mpr ⟨[a], List.replicate (m - (k' + 2)) b, by
                simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
                rw [← List.replicate_add, ← List.replicate_succ]; congr 1; omega⟩
          simpa [Finset.card_pair hab] using Finset.card_le_card hsub
        · refine ⟨a :: List.replicate (m - (k' + 1)) b, ?_⟩
          simp only [List.cons_append, List.cons.injEq, true_and]
          rw [← List.replicate_add]
          congr 1
          omega

/-- For `a ≠ b` and `m ≥ 1`, `e(a :: b^m) = m + 1`. -/
theorem cdawgSize_cons_replicate {a b : α} (hab : a ≠ b) {m : ℕ} (hm : 1 ≤ m) :
    cdawgSize (a :: List.replicate m b) = m + 1 := by
  rw [cdawgSize_eq_sum_outDegree, maximalSubstrings_cons_replicate hab hm]
  have hnotmem : a :: List.replicate m b ∉
      (Finset.range m).image (fun k ↦ List.replicate k b) := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro k hk heq
    have := congrArg List.length heq
    simp at this
    omega
  rw [Finset.sum_insert hnotmem, outDegree_self, zero_add, Finset.sum_image]
  · rcases m with _ | m'
    · omega
    · rw [Finset.sum_range_succ']
      have hnil : outDegree (a :: List.replicate (m' + 1) b) [] = 2 := by
        rw [outDegree_nil]
        have hto : (a :: List.replicate (m' + 1) b).toFinset = {a, b} := by
          ext c
          simp only [List.mem_toFinset, List.mem_cons, List.mem_replicate,
            Finset.mem_insert, Finset.mem_singleton, Nat.succ_ne_zero, ne_eq,
            not_false_eq_true, true_and]
        rw [hto, Finset.card_pair hab]
      rw [List.replicate_zero, hnil]
      have hpos : ∀ k ∈ Finset.range m',
          outDegree (a :: List.replicate (m' + 1) b) (List.replicate (k + 1) b) = 1 := by
        intro k hk
        have hklt : k < m' := Finset.mem_range.mp hk
        rw [outDegree_eq_card_rightExts]
        have heq : rightExts (List.replicate (k + 1) b) (a :: List.replicate (m' + 1) b) = {b} := by
          ext c
          simp only [mem_rightExts, Finset.mem_singleton]
          constructor
          · rintro ⟨p, s, hT⟩
            have hpne : p ≠ [] := by
              intro hnil; subst hnil
              have hba : b = a := (List.cons.inj (by simpa [List.replicate_succ] using hT)).1
              exact hab hba.symm
            rcases p with _ | ⟨p₀, p'⟩
            · exact (hpne rfl).elim
            · have h1 := (List.cons.inj (by simpa [List.append_assoc] using hT)).2
              have hc : c ∈ List.replicate (m' + 1) b := by rw [← h1]; simp
              exact List.eq_of_mem_replicate hc
          · intro hcb
            subst c
            refine ⟨[a], List.replicate (m' - k - 1) b, ?_⟩
            simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
            rw [show [b] = List.replicate 1 b from rfl, ← List.replicate_add, ← List.replicate_add]
            congr 1
            omega
        rw [heq, Finset.card_singleton]
      rw [Finset.sum_congr rfl hpos, Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range]
      omega
  · intro i _ j _ h
    simpa using congrArg List.length h

end Prelims

end Papers.arxiv_2303_01726
