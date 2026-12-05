module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarno N. Alanko, Elena Biagi, Simon J.
   Puglisi, "Longest Common Prefix Arrays for Succinct k-Spectra", arXiv:2306.04850,
   https://arxiv.org/abs/2306.04850. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04850.SBWTProperties

/-!
# L-Intervals and Structural Lemmas 1–2 (Section 5.1)

This module formalizes L-intervals (`main.tex:417`) and proves Lemma 1 (`lemma:L_interval_to_lcs`,
`main.tex:419-424`) and Lemma 2 (`lemma:L_interval_tree`, `main.tex:427-433`) of Alanko, Biagi,
and Puglisi (`arXiv:2306.04850`), together with shared invariants and potential helpers used by
both Algorithm 2 (`LinearAlgo.lean`) and its endpoint-only variant (`LinearEndpoints.lean`).

## Main definitions

* `IsLInterval`: an L-interval `[ℓ, r]_s` (`main.tex:417`) — the longest colexicographic interval
  ending at `r`, represented by its shortest string `s`.
* `LCSInv`: invariant describing the finalized prefix of the LCS array after `d` rounds.
* `unsetCount`: number of unset (`none`) entries in a partial LCS table.

## Main results

* `isLInterval_unique`, `exists_isLInterval_of_lt`: every endpoint `r < n` admits a unique
  L-interval and shortest representative string.
* `lemma_L_interval_to_lcs_withBot`, `lemma_L_interval_to_lcs`: Lemma 1
  (`lemma:L_interval_to_lcs`, `main.tex:419-424`).
* `lemma_L_interval_tree_withBot`, `lemma_L_interval_tree`: Lemma 2 (`lemma:L_interval_tree`,
  `main.tex:427-433`).
* `isLInterval_of_ge_lcsVal`, `no_isLInterval_of_ge`: characterization of L-interval discovery and
  early-termination completeness.
-/

public section

namespace Papers.arxiv_2306_04850

section LIntervals

variable {α : Type*} [LinearOrder α]

/-- An L-interval `[ℓ, r]_s` (`main.tex:417`): the longest colexicographic interval ending at `r`
(equivalently, minimizing `ℓ`), where `s` is the shortest string with colexicographic interval
`[ℓ, r]`. -/
def IsLInterval (k : ℕ) (Ts : Finset (List α)) (ℓ r : ℕ) (s : List (WithBot α)) : Prop :=
  IsColexInterval k Ts ℓ r s ∧
  (∀ ℓ' t, IsColexInterval k Ts ℓ' r t → ℓ ≤ ℓ') ∧
  (∀ t, IsColexInterval k Ts ℓ r t → s.length ≤ t.length)

theorem isLInterval_iff {k : ℕ} {Ts : Finset (List α)} {ℓ r : ℕ} {s : List (WithBot α)} :
    IsLInterval k Ts ℓ r s ↔
      IsColexInterval k Ts ℓ r s ∧
      (∀ ℓ' t, IsColexInterval k Ts ℓ' r t → ℓ ≤ ℓ') ∧
      (∀ t, IsColexInterval k Ts ℓ r t → s.length ≤ t.length) := by
  rfl

theorem IsLInterval.colex {k : ℕ} {Ts : Finset (List α)} {ℓ r : ℕ} {s : List (WithBot α)}
    (h : IsLInterval k Ts ℓ r s) : IsColexInterval k Ts ℓ r s := by
  exact h.1

theorem IsLInterval.min_left {k : ℕ} {Ts : Finset (List α)} {ℓ r : ℕ} {s : List (WithBot α)}
    (h : IsLInterval k Ts ℓ r s) {ℓ' : ℕ} {t : List (WithBot α)}
    (ht : IsColexInterval k Ts ℓ' r t) : ℓ ≤ ℓ' := by
  exact h.2.1 ℓ' t ht

theorem IsLInterval.min_len {k : ℕ} {Ts : Finset (List α)} {ℓ r : ℕ} {s : List (WithBot α)}
    (h : IsLInterval k Ts ℓ r s) {t : List (WithBot α)}
    (ht : IsColexInterval k Ts ℓ r t) : s.length ≤ t.length := by
  exact h.2.2 t ht

private theorem isSuffix_of_suffix_same_length_le {β : Type*} {s t x : List β}
    (hs : s <:+ x) (ht : t <:+ x) (hlen : s.length ≤ t.length) : s <:+ t := by
  rcases hs with ⟨ps, hps⟩
  rcases ht with ⟨pt, hpt⟩
  have hdrop : x.drop (x.length - s.length) = s := by
    rw [← hps, List.length_append, Nat.add_sub_cancel, List.drop_left]
  have hdrop_t : x.drop (x.length - t.length) = t := by
    rw [← hpt, List.length_append, Nat.add_sub_cancel, List.drop_left]
  refine ⟨t.take (t.length - s.length), ?_⟩
  have hsub : t.drop (t.length - s.length) = s := by
    have hxlen : t.length ≤ x.length := by
      have := congrArg List.length hpt; rw [List.length_append] at this; omega
    calc t.drop (t.length - s.length)
        = (x.drop (x.length - t.length)).drop (t.length - s.length) := by rw [hdrop_t]
      _ = x.drop (x.length - t.length + (t.length - s.length)) := List.drop_drop
      _ = x.drop (x.length - s.length) := by congr 1; omega
      _ = s := hdrop
  calc t.take (t.length - s.length) ++ s
      = t.take (t.length - s.length) ++ t.drop (t.length - s.length) := by rw [hsub]
    _ = t := List.take_append_drop _ _

/-- Two strings with the same colexicographic interval and equal length are equal. -/
theorem eq_of_isColexInterval_length_eq {k : ℕ} {Ts : Finset (List α)} {ℓ r : ℕ}
    {s t : List (WithBot α)} (hs : IsColexInterval k Ts ℓ r s) (ht : IsColexInterval k Ts ℓ r t)
    (hlen : s.length = t.length) : s = t := by
  have hr : r < sbwtSize k Ts := hs.rt_lt
  have hsr : s <:+ sortedKmer k Ts ⟨r, hr⟩ := (hs.mem_iff ⟨r, hr⟩).mpr ⟨hs.le, le_rfl⟩
  have htr : t <:+ sortedKmer k Ts ⟨r, hr⟩ := (ht.mem_iff ⟨r, hr⟩).mpr ⟨ht.le, le_rfl⟩
  rcases isSuffix_of_suffix_same_length_le hsr htr hlen.le with ⟨p, hp⟩
  have hplen : p.length = 0 := by
    have := congrArg List.length hp
    rw [List.length_append, hlen] at this
    omega
  rw [List.eq_nil_of_length_eq_zero hplen, List.nil_append] at hp
  exact hp

/-- Uniqueness of the L-interval and its shortest representative for a given endpoint `r`. -/
theorem isLInterval_unique {k : ℕ} {Ts : Finset (List α)} {ℓ₁ ℓ₂ r : ℕ}
    {s₁ s₂ : List (WithBot α)} (h₁ : IsLInterval k Ts ℓ₁ r s₁) (h₂ : IsLInterval k Ts ℓ₂ r s₂) :
    ℓ₁ = ℓ₂ ∧ s₁ = s₂ := by
  have hℓ : ℓ₁ = ℓ₂ := le_antisymm (h₁.min_left h₂.colex) (h₂.min_left h₁.colex)
  subst hℓ
  have hlen : s₁.length = s₂.length := le_antisymm (h₁.min_len h₂.colex) (h₂.min_len h₁.colex)
  exact ⟨rfl, eq_of_isColexInterval_length_eq h₁.colex h₂.colex hlen⟩

/-- Every endpoint `r < sbwtSize k Ts` is the right endpoint of an L-interval (`main.tex:441`). -/
theorem exists_isLInterval_of_lt {k : ℕ} {Ts : Finset (List α)} {r : ℕ}
    (hr : r < sbwtSize k Ts) :
    ∃ ℓ s, IsLInterval k Ts ℓ r s := by
  classical
  have hex_ℓ : ∃ ℓ, ∃ t, IsColexInterval k Ts ℓ r t :=
    ⟨r, sortedKmer k Ts ⟨r, hr⟩, isColexInterval_self k Ts ⟨r, hr⟩⟩
  let ℓ := Nat.find hex_ℓ
  have hℓ_spec : ∃ t, IsColexInterval k Ts ℓ r t := Nat.find_spec hex_ℓ
  have hex_len : ∃ m, ∃ t, t.length = m ∧ IsColexInterval k Ts ℓ r t := by
    rcases hℓ_spec with ⟨t, ht⟩
    exact ⟨t.length, t, rfl, ht⟩
  let m := Nat.find hex_len
  rcases Nat.find_spec hex_len with ⟨s, hs_len, hs_int⟩
  refine ⟨ℓ, s, hs_int, ?_, ?_⟩
  · intro ℓ' t ht
    exact Nat.find_min' hex_ℓ ⟨t, ht⟩
  · intro t ht
    rw [hs_len]
    exact Nat.find_min' hex_len ⟨t, rfl, ht⟩

/-- `[0, n - 1]_{[]}` is always an L-interval. -/
theorem isLInterval_nil (k : ℕ) (Ts : Finset (List α)) :
    IsLInterval k Ts 0 (sbwtSize k Ts - 1) [] :=
  ⟨isColexInterval_nil k Ts, fun _ _ _ ↦ Nat.zero_le _, fun _ _ ↦ Nat.zero_le _⟩

/-- When `0 < k` and `1 < sbwtSize k Ts`, `[0, 0]_{[⊥]}` is an L-interval (`main.tex:391`). -/
theorem isLInterval_singleton_bot {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    (hn : 1 < sbwtSize k Ts) :
    IsLInterval k Ts 0 0 [(⊥ : WithBot α)] := by
  refine ⟨isColexInterval_singleton_bot hk Ts, fun _ _ _ ↦ Nat.zero_le _, fun t ht ↦ ?_⟩
  cases t with
  | nil =>
    have huniq := isColexInterval_unique ht (isColexInterval_nil k Ts)
    omega
  | cons a tl =>
    simp only [List.length_cons, List.length_nil]
    omega

/-- Any L-interval with non-empty representative string has `r + 1 < sbwtSize k Ts`. -/
theorem succ_lt_of_isLInterval_ne_nil {k : ℕ} {Ts : Finset (List α)} {ℓ r : ℕ}
    {s : List (WithBot α)} (hL : IsLInterval k Ts ℓ r s) (hne : s ≠ []) :
    r + 1 < sbwtSize k Ts := by
  have hr : r < sbwtSize k Ts := hL.colex.rt_lt
  by_contra hge
  have hreq : r = sbwtSize k Ts - 1 := by omega
  subst hreq
  have hnil := isColexInterval_nil k Ts
  have hℓ0 : ℓ = 0 := Nat.eq_zero_of_le_zero (hL.min_left hnil)
  subst hℓ0
  have hlen := hL.min_len hnil
  cases s with
  | nil => exact hne rfl
  | cons _ _ => simp only [List.length_cons, List.length_nil] at hlen; omega

/-- If `s` is a non-empty L-interval representative, every symbol after index `0` is non-`$`
(belongs to `α`, not `⊥`). -/
theorem isLInterval_tail_ne_bot {k : ℕ} {Ts : Finset (List α)} {ℓ r : ℕ}
    {s : List (WithBot α)} (hL : IsLInterval k Ts ℓ r s) :
    ∀ idx : ℕ, 0 < idx → (hidx : idx < s.length) → s[idx]'hidx ≠ ⊥ := by
  intro idx hpos hidx hbot
  have hdrop_int : IsColexInterval k Ts ℓ r (s.drop idx) := by
    rw [isColexInterval_iff]
    refine ⟨hL.colex.le, hL.colex.rt_lt, fun j ↦ ?_⟩
    rw [← hL.colex.mem_iff j]
    constructor
    · intro hdrop_suf
      rcases hdrop_suf with ⟨p, hp⟩
      have hsr : s <:+ sortedKmer k Ts ⟨r, hL.colex.rt_lt⟩ :=
        (hL.colex.mem_iff ⟨r, hL.colex.rt_lt⟩).mpr ⟨hL.colex.le, le_rfl⟩
      have hslen : s.length ≤ k := by
        rcases hsr with ⟨q, hq⟩
        have := congrArg List.length hq
        rw [List.length_append, length_sortedKmer] at this
        omega
      have hplen : p.length = k - (s.length - idx) := by
        have := congrArg List.length hp
        rw [List.length_append, List.length_drop, length_sortedKmer] at this
        omega
      have hkj : p.length < k := by omega
      have hxj_bot : (sortedKmer k Ts j)[p.length]'(by rw [length_sortedKmer]; exact hkj) = ⊥ := by
        have hget : (p ++ s.drop idx)[p.length]'(by
            rw [List.length_append, List.length_drop]; omega) = s[idx]'hidx := by
          rw [List.getElem_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem_drop, Nat.add_zero]
        simpa only [hp, hbot] using hget
      have hall_bot_j : ∀ t, (ht : t ≤ p.length) →
          (sortedKmer k Ts j)[t]'(by rw [length_sortedKmer]; omega) = ⊥ := fun t ht ↦
        getElem_eq_bot_of_le (sortedKmer_mem k Ts j) ht (by rw [length_sortedKmer]; exact hkj)
          hxj_bot
      have hsr_bot : ∀ t, (ht : t < idx) → s[t]'(by omega) = ⊥ := by
        rcases hsr with ⟨q, hq⟩
        have hqlen : q.length = k - s.length := by
          have := congrArg List.length hq
          rw [List.length_append, length_sortedKmer] at this
          omega
        have hxr_bot : (sortedKmer k Ts ⟨r, hL.colex.rt_lt⟩)[q.length + idx]'(by
            rw [length_sortedKmer]; omega) = ⊥ := by
          have hget : (q ++ s)[q.length + idx]'(by rw [List.length_append]; omega) =
              s[idx]'hidx := by
            rw [List.getElem_append_right (Nat.le_add_right _ _)]
            simp only [Nat.add_sub_cancel_left]
          simpa only [hq, hbot] using hget
        intro t ht
        have hle := getElem_eq_bot_of_le (sortedKmer_mem k Ts ⟨r, hL.colex.rt_lt⟩)
          (show q.length + t ≤ q.length + idx by omega) (by rw [length_sortedKmer]; omega) hxr_bot
        have hget : (q ++ s)[q.length + t]'(by rw [List.length_append]; omega) =
            s[t]'(by omega) := by
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left]
        rw [← hget]
        simpa only [hq] using hle
      have htake_eq : p.drop (p.length - idx) = s.take idx := by
        apply List.ext_getElem
        · simp only [List.length_drop, List.length_take]; omega
        · intro t ht1 ht2
          simp only [List.length_drop] at ht1
          simp only [List.getElem_drop, List.getElem_take]
          rw [hsr_bot t (by omega)]
          have hget_p : (p ++ s.drop idx)[p.length - idx + t]'(by
              rw [List.length_append]; omega) = p[p.length - idx + t]'(by omega) :=
            List.getElem_append_left (by omega)
          rw [← hget_p]
          simpa only [hp] using hall_bot_j (p.length - idx + t) (by omega)
      refine ⟨p.take (p.length - idx), ?_⟩
      calc p.take (p.length - idx) ++ s
          = p.take (p.length - idx) ++ (s.take idx ++ s.drop idx) := by rw [List.take_append_drop]
        _ = (p.take (p.length - idx) ++ p.drop (p.length - idx)) ++ s.drop idx := by
            rw [← htake_eq, List.append_assoc]
        _ = p ++ s.drop idx := by rw [List.take_append_drop]
        _ = sortedKmer k Ts j := hp
    · intro hs_suf
      exact List.IsSuffix.trans (List.drop_suffix idx s) hs_suf
  have hle := hL.min_len hdrop_int
  rw [List.length_drop] at hle
  omega

/-- Every L-interval representative of length `≥ 2` ends in a non-`$` character `c : α`. -/
theorem isLInterval_exists_append_coe {k : ℕ} {Ts : Finset (List α)} {ℓ r : ℕ}
    {s : List (WithBot α)} (hL : IsLInterval k Ts ℓ r s) (hlen : 2 ≤ s.length) :
    ∃ (t : List (WithBot α)) (c : α), t.length + 1 = s.length ∧ s = t ++ [(c : WithBot α)] := by
  have hne_bot := isLInterval_tail_ne_bot hL (s.length - 1) (by omega) (by omega)
  obtain ⟨c, hc⟩ := WithBot.ne_bot_iff_exists.mp hne_bot
  refine ⟨s.take (s.length - 1), c, by simp only [List.length_take]; omega, ?_⟩
  have hsplit : s = s.take (s.length - 1) ++ s.drop (s.length - 1) :=
    (List.take_append_drop _ _).symm
  have hdrop : s.drop (s.length - 1) = [(c : WithBot α)] := by
    rw [List.drop_eq_getElem_cons (by omega : s.length - 1 < s.length)]
    have hnil : s.drop (s.length - 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil, ← hc]
  rw [← hdrop]
  exact hsplit

/-- Lemma 1 (`lemma:L_interval_to_lcs`, `main.tex:419-424`), generalized to any leading symbol
`c : WithBot α` and any suffix `s : List (WithBot α)`: if `[ℓ, r]_{c :: s}` is an L-interval, then
`r + 1 < n` and `LCS[r + 1] = |s|`. -/
theorem lemma_L_interval_to_lcs_withBot {k : ℕ} {Ts : Finset (List α)} {ℓ r : ℕ}
    {c : WithBot α} {s : List (WithBot α)} (hL : IsLInterval k Ts ℓ r (c :: s)) :
    ∃ hr : r + 1 < sbwtSize k Ts, lcsVal k Ts ⟨r + 1, hr⟩ = s.length := by
  have hr : r + 1 < sbwtSize k Ts :=
    succ_lt_of_isLInterval_ne_nil hL (List.cons_ne_nil c s)
  refine ⟨hr, ?_⟩
  rw [lcsVal_of_pos k Ts (Nat.succ_pos r)]
  have hsub : (⟨r + 1 - 1, by omega⟩ : Fin (sbwtSize k Ts)) = ⟨r, hL.colex.rt_lt⟩ :=
    Fin.ext (Nat.add_sub_cancel r 1)
  rw [hsub]
  have hcs_r : c :: s <:+ sortedKmer k Ts ⟨r, hL.colex.rt_lt⟩ :=
    (hL.colex.mem_iff ⟨r, hL.colex.rt_lt⟩).mpr ⟨hL.colex.le, le_rfl⟩
  have hlt : lcsLen (sortedKmer k Ts ⟨r, hL.colex.rt_lt⟩) (sortedKmer k Ts ⟨r + 1, hr⟩) <
      (c :: s).length := by
    by_contra hge
    push Not at hge
    have hcs_next : c :: s <:+ sortedKmer k Ts ⟨r + 1, hr⟩ :=
      (length_le_lcsLen_of_suffix_iff hcs_r).mp hge
    have hin := (hL.colex.mem_iff ⟨r + 1, hr⟩).mp hcs_next
    dsimp only at hin
    omega
  have hs_r : s <:+ sortedKmer k Ts ⟨r, hL.colex.rt_lt⟩ :=
    List.IsSuffix.trans (List.suffix_cons c s) hcs_r
  obtain ⟨ℓ', r', hs_int⟩ := exists_isColexInterval ⟨⟨r, hL.colex.rt_lt⟩, hs_r⟩
  have hr_in : ℓ' ≤ r ∧ r ≤ r' := (hs_int.mem_iff ⟨r, hL.colex.rt_lt⟩).mp hs_r
  have hℓ_lt : ℓ < sbwtSize k Ts := lt_of_le_of_lt hL.colex.le hL.colex.rt_lt
  have hℓ'_le : ℓ' ≤ ℓ := by
    have hcs_ℓ : c :: s <:+ sortedKmer k Ts ⟨ℓ, hℓ_lt⟩ :=
      (hL.colex.mem_iff ⟨ℓ, hℓ_lt⟩).mpr ⟨le_rfl, hL.colex.le⟩
    exact ((hs_int.mem_iff ⟨ℓ, hℓ_lt⟩).mp
      (List.IsSuffix.trans (List.suffix_cons c s) hcs_ℓ)).1
  have hr_lt : r < r' := by
    by_contra hle
    have hreq : r' = r := by omega
    subst hreq
    have hℓ_eq : ℓ = ℓ' := le_antisymm (hL.min_left hs_int) hℓ'_le
    subst hℓ_eq
    have hlen := hL.min_len hs_int
    simp only [List.length_cons] at hlen
    omega
  have hs_next : s <:+ sortedKmer k Ts ⟨r + 1, hr⟩ :=
    (hs_int.mem_iff ⟨r + 1, hr⟩).mpr (by dsimp only; have := hL.colex.le; omega)
  have hle : s.length ≤
      lcsLen (sortedKmer k Ts ⟨r, hL.colex.rt_lt⟩) (sortedKmer k Ts ⟨r + 1, hr⟩) :=
    (length_le_lcsLen_of_suffix_iff hs_r).mpr hs_next
  simp only [List.length_cons] at hlt
  omega

/-- Lemma 1 (`lemma:L_interval_to_lcs`, `main.tex:419-424`): if `[ℓ, r]_{c s}` is an L-interval
with `s ∈ Σ*` and `c ∈ Σ`, then `r + 1 < n` and `LCS[r + 1] = |s|`. -/
theorem lemma_L_interval_to_lcs {k : ℕ} {Ts : Finset (List α)} {ℓ r : ℕ}
    {c : α} {s : List α} (hL : IsLInterval k Ts ℓ r ((c : WithBot α) :: s.map (↑))) :
    ∃ hr : r + 1 < sbwtSize k Ts, lcsVal k Ts ⟨r + 1, hr⟩ = s.length := by
  obtain ⟨hr, heq⟩ := lemma_L_interval_to_lcs_withBot hL
  exact ⟨hr, by simpa only [List.length_map] using heq⟩

/-- Lemma 2 (`lemma:L_interval_tree`, `main.tex:427-433`), generalized to any `s : List (WithBot α)`
and `c : α`: if `[ℓ, r]_{s c}` is an L-interval, then the colexicographic interval `[ℓ', r']_s` of
`s` is an L-interval, with `c ∈ EnumerateRight(ℓ', r')` and `ExtendRight(ℓ', r', c) = (ℓ, r)`. -/
theorem lemma_L_interval_tree_withBot [Fintype α] {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {ℓ r : ℕ} {s : List (WithBot α)} {c : α}
    (hL : IsLInterval k Ts ℓ r (s ++ [(c : WithBot α)])) :
    ∃ ℓ' r', IsLInterval k Ts ℓ' r' s ∧
      c ∈ enumerateRight k Ts ℓ' r' ∧ extendRight k Ts ℓ' r' c = (ℓ, r) := by
  have hsc_r : s ++ [(c : WithBot α)] <:+ sortedKmer k Ts ⟨r, hL.colex.rt_lt⟩ :=
    (hL.colex.mem_iff ⟨r, hL.colex.rt_lt⟩).mpr ⟨hL.colex.le, le_rfl⟩
  have hslen : s.length < k := by
    rcases hsc_r with ⟨p, hp⟩
    have := congrArg List.length hp
    rw [List.length_append, List.length_append, List.length_singleton, length_sortedKmer] at this
    omega
  have hr_pos : 0 < r := by
    by_contra hr0
    have hreq : r = 0 := by omega
    have h0 : (⟨r, hL.colex.rt_lt⟩ : Fin (sbwtSize k Ts)) = ⟨0, sbwtSize_pos k Ts⟩ := Fin.ext hreq
    rw [h0, sortedKmer_zero] at hsc_r
    rcases hsc_r with ⟨p, hp⟩
    have hlast := congrArg List.getLast? hp
    rw [← List.append_assoc, List.getLast?_concat] at hlast
    have hrep : (List.replicate k (⊥ : WithBot α)).getLast? = some ⊥ := by
      cases k with
      | zero => omega
      | succ m =>
        rw [List.replicate_succ', List.getLast?_concat]
    rw [hrep] at hlast
    exact WithBot.coe_ne_bot (Option.some.inj hlast)
  obtain ⟨⟨i₀, d₀⟩, ⟨hd₀_sub, hd₀_step⟩, _⟩ :=
    existsUnique_sbwt_pred hk (j := ⟨r, hL.colex.rt_lt⟩) hr_pos
  dsimp only at hd₀_sub hd₀_step
  have hs_i₀ : s <:+ sortedKmer k Ts i₀ := by
    rw [← hd₀_step] at hsc_r
    exact (suffix_of_append_coe_suffix_sbwtStep hsc_r).2
  obtain ⟨ℓ', r', hs_int⟩ := exists_isColexInterval ⟨i₀, hs_i₀⟩
  have hc_enum : c ∈ enumerateRight k Ts ℓ' r' :=
    (mem_enumerateRight_iff hk hs_int hslen c).mpr ⟨⟨r, hL.colex.rt_lt⟩, hsc_r⟩
  have hext_int := isColexInterval_extendRight hk hs_int hslen hc_enum
  have hext_eq : extendRight k Ts ℓ' r' c = (ℓ, r) := by
    have ⟨h1, h2⟩ := isColexInterval_unique hext_int hL.colex
    exact Prod.ext h1 h2
  refine ⟨ℓ', r', ⟨hs_int, ?_, ?_⟩, hc_enum, hext_eq⟩
  · intro x t hxt
    by_contra hlt
    push Not at hlt
    have htr' : t <:+ sortedKmer k Ts ⟨r', hs_int.rt_lt⟩ :=
      (hxt.mem_iff ⟨r', hs_int.rt_lt⟩).mpr ⟨hxt.le, le_rfl⟩
    have hsr' : s <:+ sortedKmer k Ts ⟨r', hs_int.rt_lt⟩ :=
      (hs_int.mem_iff ⟨r', hs_int.rt_lt⟩).mpr ⟨hs_int.le, le_rfl⟩
    have ht_lt_s : t.length < s.length := by
      by_contra hge
      push Not at hge
      have hst : s <:+ t := isSuffix_of_suffix_same_length_le hsr' htr' hge
      have hxlt : x < sbwtSize k Ts := lt_of_le_of_lt hxt.le hs_int.rt_lt
      have htx : t <:+ sortedKmer k Ts ⟨x, hxlt⟩ :=
        (hxt.mem_iff ⟨x, hxlt⟩).mpr ⟨le_rfl, hxt.le⟩
      have hsx : s <:+ sortedKmer k Ts ⟨x, hxlt⟩ := List.IsSuffix.trans hst htx
      have hx_in := (hs_int.mem_iff ⟨x, hxlt⟩).mp hsx
      dsimp only at hx_in
      omega
    have hc_xt : c ∈ enumerateRight k Ts x r' := by
      rw [mem_enumerateRight_exists] at hc_enum ⊢
      rcases hc_enum with ⟨i, hi1, hi2, hic⟩
      exact ⟨i, by omega, hi2, hic⟩
    have hext_t := isColexInterval_extendRight hk hxt (by omega : t.length < k) hc_xt
    have hr_eq : (extendRight k Ts x r' c).2 = r := by
      have := congrArg Prod.snd hext_eq
      rw [extendRight_snd] at this ⊢
      exact this
    have hℓ_le : (extendRight k Ts x r' c).1 ≤ ℓ := by
      have h1 := congrArg Prod.fst hext_eq
      rw [extendRight_fst] at h1 ⊢
      have hm := sbwtRank_mono k Ts c (le_of_lt hlt)
      omega
    rw [hr_eq] at hext_t
    have hℓ_ge := hL.min_left hext_t
    have hℓ_eq : (extendRight k Ts x r' c).1 = ℓ := le_antisymm hℓ_le hℓ_ge
    rw [hℓ_eq] at hext_t
    have hlen_le := hL.min_len hext_t
    simp only [List.length_append, List.length_singleton] at hlen_le
    omega
  · intro t hxt
    by_contra hlt
    push Not at hlt
    have hext_t := isColexInterval_extendRight hk hxt (by omega : t.length < k) hc_enum
    rw [hext_eq] at hext_t
    have hlen_le := hL.min_len hext_t
    simp only [List.length_append, List.length_singleton] at hlen_le
    omega

/-- Lemma 2 (`lemma:L_interval_tree`, `main.tex:427-433`): if `[ℓ, r]_{s c}` is an L-interval with
`s ∈ Σ*` and `c ∈ Σ`, then the colexicographic interval `[ℓ', r']_s` of `s` is an L-interval. -/
theorem lemma_L_interval_tree [Finite α] {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {ℓ r : ℕ} {s : List α} {c : α}
    (hL : IsLInterval k Ts ℓ r ((s ++ [c]).map (↑))) :
    ∃ ℓ' r', IsLInterval k Ts ℓ' r' (s.map (↑)) := by
  let := Fintype.ofFinite α
  rw [List.map_append, List.map_singleton] at hL
  obtain ⟨ℓ', r', hL', _, _⟩ := lemma_L_interval_tree_withBot hk hL
  exact ⟨ℓ', r', hL'⟩

/-- If there is no L-interval of length `d` (`1 ≤ d`), then there is no L-interval of any length
`m ≥ d`. -/
theorem no_isLInterval_of_ge [Finite α] {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    {d : ℕ} (hd : 1 ≤ d) (hnone : ∀ ℓ r s, s.length = d → ¬ IsLInterval k Ts ℓ r s) :
    ∀ m, d ≤ m → ∀ ℓ r s, s.length = m → ¬ IsLInterval k Ts ℓ r s := by
  let := Fintype.ofFinite α
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro ℓ r s hs hL
    by_cases hdm : d = m + 1
    · exact hnone ℓ r s (by omega) hL
    · have hlen2 : 2 ≤ s.length := by omega
      obtain ⟨t, c, ht_len, rfl⟩ := isLInterval_exists_append_coe hL hlen2
      obtain ⟨ℓ', r', hL', _, _⟩ := lemma_L_interval_tree_withBot hk hL
      exact ih (by omega) ℓ' r' t (by omega) hL'

/-- For any `k > 0` and `1 < n`, `lcsVal k Ts ⟨1, _⟩ = 0`. -/
theorem lcsVal_one_eq_zero {k : ℕ} (hk : 0 < k) {Ts : Finset (List α)}
    (hn : 1 < sbwtSize k Ts) :
    lcsVal k Ts ⟨1, hn⟩ = 0 := by
  obtain ⟨_, heq⟩ := lemma_L_interval_to_lcs_withBot (isLInterval_singleton_bot hk hn)
  exact heq

/-- If `(ℓ, r)` is a colexicographic interval for `s` with `r + 1 < n` and `s.length - 1 ≤ lcsVal`,
then `(ℓ, r)` is an L-interval for `s` and `lcsVal = s.length - 1`. -/
theorem isLInterval_of_ge_lcsVal {k : ℕ} {Ts : Finset (List α)}
    {ℓ r : ℕ} {s : List (WithBot α)} (hint : IsColexInterval k Ts ℓ r s)
    (hr : r + 1 < sbwtSize k Ts) (hspos : 1 ≤ s.length)
    (hge : s.length - 1 ≤ lcsVal k Ts ⟨r + 1, hr⟩) :
    IsLInterval k Ts ℓ r s ∧ lcsVal k Ts ⟨r + 1, hr⟩ = s.length - 1 := by
  have hsr : s <:+ sortedKmer k Ts ⟨r, hint.rt_lt⟩ :=
    (hint.mem_iff ⟨r, hint.rt_lt⟩).mpr ⟨hint.le, le_rfl⟩
  have hL : IsLInterval k Ts ℓ r s := by
    refine ⟨hint, ?_, ?_⟩
    · intro x t hxt
      by_contra hlt
      push Not at hlt
      have htr : t <:+ sortedKmer k Ts ⟨r, hint.rt_lt⟩ :=
        (hxt.mem_iff ⟨r, hint.rt_lt⟩).mpr ⟨hxt.le, le_rfl⟩
      have ht_lt : t.length < s.length := by
        by_contra hlen
        push Not at hlen
        have hst : s <:+ t := isSuffix_of_suffix_same_length_le hsr htr hlen
        have hxlt : x < sbwtSize k Ts := lt_of_le_of_lt hxt.le hint.rt_lt
        have htx : t <:+ sortedKmer k Ts ⟨x, hxlt⟩ :=
          (hxt.mem_iff ⟨x, hxlt⟩).mpr ⟨le_rfl, hxt.le⟩
        have hxin := (hint.mem_iff ⟨x, hxlt⟩).mp (List.IsSuffix.trans hst htx)
        dsimp only at hxin
        omega
      rw [lcsVal_of_pos k Ts (Nat.succ_pos r)] at hge
      have hsub : (⟨r + 1 - 1, by omega⟩ : Fin (sbwtSize k Ts)) = ⟨r, hint.rt_lt⟩ :=
        Fin.ext (Nat.add_sub_cancel r 1)
      rw [hsub] at hge
      have ht_next : t <:+ sortedKmer k Ts ⟨r + 1, hr⟩ :=
        (length_le_lcsLen_of_suffix_iff htr).mp (by omega)
      have hin := (hxt.mem_iff ⟨r + 1, hr⟩).mp ht_next
      dsimp only at hin
      omega
    · intro t hxt
      by_contra hlt
      push Not at hlt
      have htr : t <:+ sortedKmer k Ts ⟨r, hint.rt_lt⟩ :=
        (hxt.mem_iff ⟨r, hint.rt_lt⟩).mpr ⟨hxt.le, le_rfl⟩
      rw [lcsVal_of_pos k Ts (Nat.succ_pos r)] at hge
      have hsub : (⟨r + 1 - 1, by omega⟩ : Fin (sbwtSize k Ts)) = ⟨r, hint.rt_lt⟩ :=
        Fin.ext (Nat.add_sub_cancel r 1)
      rw [hsub] at hge
      have ht_next : t <:+ sortedKmer k Ts ⟨r + 1, hr⟩ :=
        (length_le_lcsLen_of_suffix_iff htr).mp (by omega)
      have hin := (hxt.mem_iff ⟨r + 1, hr⟩).mp ht_next
      dsimp only at hin
      omega
  cases s with
  | nil => simp only [List.length_nil] at hspos; omega
  | cons a tl =>
    obtain ⟨_, heq⟩ := lemma_L_interval_to_lcs_withBot hL
    exact ⟨hL, by simpa only [List.length_cons, Nat.add_sub_cancel] using heq⟩

/-- Exact characterization of `LCS` entries filled after `d` rounds (`LCS[0] = some 0`, and for
`j > 0`, `LCS[j] = some (lcsVal j)` iff `lcsVal j < d`). -/
def LCSInv (k : ℕ) (Ts : Finset (List α)) (d : ℕ)
    (lcs : Fin (sbwtSize k Ts) → Option ℕ) : Prop :=
  ∀ j : Fin (sbwtSize k Ts),
    if j.val = 0 then lcs j = some 0
    else if lcsVal k Ts j < d then lcs j = some (lcsVal k Ts j)
    else lcs j = none

theorem lcsInv_iff {k : ℕ} {Ts : Finset (List α)} {d : ℕ}
    {lcs : Fin (sbwtSize k Ts) → Option ℕ} :
    LCSInv k Ts d lcs ↔
      ∀ j : Fin (sbwtSize k Ts),
        if j.val = 0 then lcs j = some 0
        else if lcsVal k Ts j < d then lcs j = some (lcsVal k Ts j)
        else lcs j = none := by
  rfl

/-- Number of unset (`none`) entries in a partial LCS table. -/
def unsetCount {n : ℕ} (lcs : Fin n → Option ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ (lcs j).isNone).card

theorem unsetCount_update_some {n : ℕ} {lcs : Fin n → Option ℕ} {j₀ : Fin n}
    (hnone : lcs j₀ = none) (val : ℕ) :
    unsetCount (Function.update lcs j₀ (some val)) + 1 = unsetCount lcs := by
  unfold unsetCount
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (lcs j).isNone
  have hj₀ : j₀ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hnone, Option.isNone_none]
  have heq : (Finset.univ.filter fun j : Fin n ↦ (Function.update lcs j₀ (some val) j).isNone) =
      S.erase j₀ := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hjeq : j = j₀
    · subst hjeq
      simp only [Function.update_self, Option.isNone_some, ne_eq, not_true_eq_false, false_and,
        Bool.false_eq_true]
    · simp only [Function.update_of_ne hjeq, ne_eq, hjeq, not_false_eq_true, true_and]
  rw [heq]
  exact Finset.card_erase_add_one hj₀

/-- Initial unset count after initializing `LCS[0] = some 0` and (when `1 < n`)
`LCS[1] = some 0`. -/
theorem unsetCount_init_01 {n : ℕ} (hn : 0 < n) :
    unsetCount (fun j : Fin n ↦ if j.val = 0 ∨ j.val = 1 then some 0 else none) +
        (if 1 < n then 1 else 0) + 1 = n := by
  unfold unsetCount
  split_ifs with hn1
  · have hfilter : (Finset.univ.filter fun j : Fin n ↦
        (if j.val = 0 ∨ j.val = 1 then some 0 else none).isNone) =
        (Finset.univ.erase ⟨0, hn⟩).erase ⟨1, hn1⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      by_cases h0 : j.val = 0
      · have hfin : j = ⟨0, hn⟩ := Fin.ext h0
        simp only [hfin, true_or, ↓reduceIte, Option.isNone_some, not_true_eq_false, false_and,
          and_false, Bool.false_eq_true]
      · by_cases h1 : j.val = 1
        · have hfin : j = ⟨1, hn1⟩ := Fin.ext h1
          simp only [hfin, or_true, ↓reduceIte, Option.isNone_some, not_true_eq_false,
            false_and, Bool.false_eq_true]
        · have hne0 : j ≠ ⟨0, hn⟩ := fun h ↦ h0 (congrArg Fin.val h)
          have hne1 : j ≠ ⟨1, hn1⟩ := fun h ↦ h1 (congrArg Fin.val h)
          simp only [h0, h1, or_self, ↓reduceIte, Option.isNone_none, hne1, hne0,
            not_false_eq_true, and_self]
    rw [hfilter, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    · omega
    · rw [Finset.mem_erase]
      refine ⟨fun h ↦ ?_, Finset.mem_univ _⟩
      have : (1 : ℕ) = 0 := congrArg Fin.val h
      omega
  · have hn_eq : n = 1 := by omega
    have hfilter : (Finset.univ.filter fun j : Fin n ↦
        (if j.val = 0 ∨ j.val = 1 then some 0 else none).isNone) = ∅ := by
      ext j
      have hj0 : j.val = 0 := by omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj0, true_or, ↓reduceIte,
        Option.isNone_some, Finset.notMem_empty, Bool.false_eq_true]
    rw [hfilter, Finset.card_empty]
    omega

end LIntervals

end Papers.arxiv_2306_04850
