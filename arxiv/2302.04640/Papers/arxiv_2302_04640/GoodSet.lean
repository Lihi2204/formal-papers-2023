module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Prefixes of the Fibonacci
   word", arXiv:2302.04640, https://arxiv.org/abs/2302.04640v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit,
"Prefixes of the Fibonacci word", arXiv:2302.04640 (v1),
https://arxiv.org/abs/2302.04640v1. Original paper copyright (c) 2023 the
author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2302_04640/README.md.
-/

public import Papers.arxiv_2302_04640.Prefixes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Prefixes of the Fibonacci Word: Singular Suffix Obstructions and Good Set Characterization

This module establishes the necessity half and complete characterization of the good set
`G = M_{φ^2}` (`goodSet`) as the complement of `B_1 ∪ B_2` (`badSet1 ∪ badSet2`) in
`{n : ℕ | 2 ≤ n}` from Section 2 (*Prefixes*) of Jeffrey Shallit, *Prefixes of the Fibonacci word*
(`arXiv:2302.04640v1`), together with the first-order Walnut equivalence and initial-element
tables, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_04640.singularFibWord`,
  `Papers.arxiv_2302_04640.not_hasPeriod_singularFibWord_of_lt`,
  `Papers.arxiv_2302_04640.singularFibWord_isInfix_of_suffix_append`,
  `Papers.arxiv_2302_04640.not_hasPeriod_of_suffix_append_fibWordSeq`: singular Fibonacci words
  of length `F_k`, absence of periods `< F_k`, and suffix-period obstructions for `a ++ X_k ++ u`.
- `Papers.arxiv_2302_04640.tailFibWord`,
  `Papers.arxiv_2302_04640.not_hasPeriod_tailFibWord_of_lt`:
  length-`F_{m-1}` suffix of `fibPrefix (F_m - 1)` and absence of periods `< F_{m-1}`.
- `Papers.arxiv_2302_04640.not_mem_goodSet_of_mem_badSet1`,
  `Papers.arxiv_2302_04640.not_mem_goodSet_of_mem_badSet2`,
  `Papers.arxiv_2302_04640.mem_goodSet_iff_not_mem_badSet`,
  `Papers.arxiv_2302_04640.not_mem_goodSet_iff_walnut`: characterization
  `n ∈ goodSet ↔ n ∉ badSet1 ∧ n ∉ badSet2` for all `n ≥ 2` and first-order Walnut equivalence.
- `Papers.arxiv_2302_04640.initial_elements_badSet1`,
  `Papers.arxiv_2302_04640.initial_elements_badSet2`,
  `Papers.arxiv_2302_04640.initial_elements_goodSet`: initial elements of `B_1`, `B_2`, and `G`.

## Source correspondence

Corresponds to Section 2 of `arXiv:2302.04640v1` (`mprop6.tex`,
lines 153–245):
- Line 158 — `Papers.arxiv_2302_04640.initial_elements_goodSet`.
- Lines 215–220, 239–240 — `Papers.arxiv_2302_04640.not_mem_goodSet_of_mem_badSet1`,
  `Papers.arxiv_2302_04640.not_mem_goodSet_of_mem_badSet2`,
  `Papers.arxiv_2302_04640.mem_goodSet_iff_not_mem_badSet`.
- Lines 224–225 — `Papers.arxiv_2302_04640.initial_elements_badSet1`,
  `Papers.arxiv_2302_04640.initial_elements_badSet2`.
- Lines 242–245 (`eval test`) — `Papers.arxiv_2302_04640.not_mem_goodSet_iff_walnut`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_04640

section GoodSetNecessity

private lemma one_le_fib_of_one_le {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Nat.fib n := Nat.fib_pos.mpr hn
private lemma two_le_fib_of_three_le {n : ℕ} (hn : 3 ≤ n) : 2 ≤ Nat.fib n := Nat.fib_mono hn
private lemma three_le_fib_of_four_le {n : ℕ} (hn : 4 ≤ n) : 3 ≤ Nat.fib n := Nat.fib_mono hn

private lemma fib_eq_add_sub {n : ℕ} (hn : 2 ≤ n) :
    Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + k - 2 = k by omega, show 2 + k - 1 = k + 1 by omega,
    show 2 + k = k + 2 by omega, Nat.fib_add_two]

private lemma fib_sub_one_eq {m : ℕ} (hm : 3 ≤ m) :
    Nat.fib (m - 1) = Nat.fib (m - 3) + Nat.fib (m - 2) := by
  simpa [show m - 1 - 2 = m - 3 by omega, show m - 1 - 1 = m - 2 by omega] using
    fib_eq_add_sub (n := m - 1) (by omega)

private lemma take_length_add {α : Type*} (l₁ l₂ : List α) (m : ℕ) :
    (l₁ ++ l₂).take (l₁.length + m) = l₁ ++ l₂.take m := by
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private lemma take_append_of_eq_add {α : Type*} (l₁ l₂ : List α) {n m : ℕ}
    (h : n = l₁.length + m) : (l₁ ++ l₂).take n = l₁ ++ l₂.take m := by
  rw [h, take_length_add]

private lemma drop_append_of_eq_add {α : Type*} (l₁ l₂ : List α) {n m : ℕ}
    (h : n = l₁.length + m) : (l₁ ++ l₂).drop n = l₂.drop m := by
  rw [h, ← List.drop_drop, List.drop_left]

private lemma getElem_eq_of_list_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {idx : ℕ}
    (h1 : idx < l₁.length) (h2 : idx < l₂.length) : l₁[idx]'h1 = l₂[idx]'h2 := by
  subst h; rfl

private lemma suffix_of_suffix_append {α : Type*} {l₁ l₂ s : List α}
    (hs : s <:+ l₁ ++ l₂) (hlen : s.length ≤ l₂.length) : s <:+ l₂ := by
  rcases hs with ⟨t, ht⟩
  have hdrop := congrArg (List.drop (l₁.length + (l₂.length - s.length))) ht
  have hlen_eq := congrArg List.length ht
  simp only [List.length_append] at hlen_eq
  rw [show l₁.length + (l₂.length - s.length) = t.length by omega, List.drop_left,
    show t.length = l₁.length + (l₂.length - s.length) by omega, ← List.drop_drop,
    List.drop_left] at hdrop
  exact hdrop ▸ List.drop_suffix _ _

private lemma suffix_of_suffix_append_ge {α : Type*} {l₁ l₂ s : List α}
    (hs : s <:+ l₁ ++ l₂) (hlen : l₂.length ≤ s.length) : l₂ <:+ s := by
  rcases hs with ⟨t, ht⟩
  have hdrop := congrArg (List.drop l₁.length) ht
  have hlen_eq := congrArg List.length ht
  simp only [List.length_append] at hlen_eq
  rw [List.drop_left, show l₁.length = t.length + (s.length - l₂.length) by omega,
    ← List.drop_drop, List.drop_left] at hdrop
  exact hdrop.symm ▸ List.drop_suffix _ _

/-- The `k`-th singular Fibonacci word, obtained by prepending the last letter of `X_k` to
`fibPrefix (F_k - 1)`. -/
def singularFibWord (k : ℕ) : List Bool :=
  (fibWordSeq k).drop (Nat.fib k - 1) ++ fibPrefix (Nat.fib k - 1)

/-- Definitional unfolding of `singularFibWord`. -/
theorem singularFibWord_def (k : ℕ) :
    singularFibWord k = (fibWordSeq k).drop (Nat.fib k - 1) ++ fibPrefix (Nat.fib k - 1) := by
  rfl

/-- For `k ≥ 1`, the length of `singularFibWord k` is `F_k`. -/
@[simp]
theorem length_singularFibWord {k : ℕ} (hk : 1 ≤ k) :
    (singularFibWord k).length = Nat.fib k := by
  have hfib : 1 ≤ Nat.fib k := one_le_fib_of_one_le hk
  rw [singularFibWord_def, List.length_append, List.length_drop, length_fibWordSeq,
    length_fibPrefix]; omega

/-- Dropping the first letter of `singularFibWord k` (`k ≥ 1`) yields `fibPrefix (F_k - 1)`. -/
theorem drop_one_singularFibWord {k : ℕ} (hk : 1 ≤ k) :
    (singularFibWord k).drop 1 = fibPrefix (Nat.fib k - 1) := by
  have hfib : 1 ≤ Nat.fib k := one_le_fib_of_one_le hk
  rw [singularFibWord_def]
  exact List.drop_left' (by rw [List.length_drop, length_fibWordSeq]; omega)

private lemma drop_fibWordSeq_sub_one_eq {k : ℕ} (hk : 3 ≤ k) :
    (fibWordSeq k).drop (Nat.fib k - 1) = (fibWordSeq (k - 2)).drop (Nat.fib (k - 2) - 1) := by
  have hfib_k2 : 1 ≤ Nat.fib (k - 2) := one_le_fib_of_one_le (by omega)
  have hfib_k : Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := fib_eq_add_sub (by omega)
  rw [fibWordSeq_sub_add_sub hk,
    drop_append_of_eq_add _ _ (m := Nat.fib (k - 2) - 1) (by rw [length_fibWordSeq]; omega)]

private lemma take_singularFibWord_sub_two {k : ℕ} (hk : 4 ≤ k) :
    (singularFibWord k).take (Nat.fib (k - 2)) = singularFibWord (k - 2) := by
  have hfib_k2 : 1 ≤ Nat.fib (k - 2) := one_le_fib_of_one_le (by omega)
  have hfib_le : Nat.fib (k - 2) ≤ Nat.fib k := Nat.fib_mono (by omega)
  rw [singularFibWord_def, drop_fibWordSeq_sub_one_eq (by omega),
    take_append_of_eq_add _ _ (m := Nat.fib (k - 2) - 1)
      (by rw [List.length_drop, length_fibWordSeq]; omega),
    fibPrefix_take, Nat.min_eq_left (by omega)]
  rfl

private lemma drop_singularFibWord_add_one {k : ℕ} (hk : 4 ≤ k) :
    (singularFibWord k).drop (Nat.fib (k - 1) + 1) = (singularFibWord (k - 2)).drop 1 := by
  rw [Nat.add_comm _ 1, ← List.drop_drop, drop_one_singularFibWord (by omega),
    fibPrefix_sub_one_eq_append (by omega), ← length_fibWordSeq (k - 1), List.drop_left,
    drop_one_singularFibWord (by omega)]

private lemma length_fibWordSeq_succ_append (k : ℕ) :
    (fibWordSeq (k + 1) ++ fibWordSeq k).length = Nat.fib (k + 2) := by
  rw [List.length_append, length_fibWordSeq, length_fibWordSeq, Nat.add_comm, ← Nat.fib_add_two]

private lemma length_fibWordSeq_append_succ (k : ℕ) :
    (fibWordSeq k ++ fibWordSeq (k + 1)).length = Nat.fib (k + 2) := by
  rw [List.length_append, length_fibWordSeq, length_fibWordSeq, ← Nat.fib_add_two]

/-- For `k ≥ 3`, `singularFibWord k` (of length `F_k`) has no period strictly smaller than `F_k`. -/
theorem not_hasPeriod_singularFibWord_of_lt {k p : ℕ} (hk : 3 ≤ k) (hp : p < Nat.fib k) :
    ¬ List.HasBoundedPeriod (singularFibWord k) p := by
  induction k using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    rcases (show k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with rfl | rfl | hk5
    · intro hper; have := hper.pos; change p < 2 at hp
      obtain rfl : p = 1 := by omega
      revert hper; decide
    · intro hper; have := hper.pos; change p < 3 at hp; interval_cases p <;> revert hper <;> decide
    · intro hper
      set m := k - 2
      have hm3 : 3 ≤ m := by omega
      have hk1_eq : k - 1 = m + 1 := by omega
      have hk_eq : k = m + 2 := by omega
      have hfib_m : 2 ≤ Nat.fib m := two_le_fib_of_three_le hm3
      have hfib_m1 : 3 ≤ Nat.fib (m + 1) := three_le_fib_of_four_le (by omega)
      have hfib_add : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
      have hfib_k : Nat.fib k = Nat.fib m + Nat.fib (k - 1) := by rw [hk1_eq, hk_eq, hfib_add]
      rcases lt_trichotomy p (Nat.fib (k - 1)) with hlt | rfl | hgt
      · have hdrop := hper.drop (m := 1)
          (by rw [List.length_drop, length_singularFibWord (by omega)]; omega)
        rw [drop_one_singularFibWord (by omega)] at hdrop
        exact not_hasPeriod_fibPrefix_sub_one_of_lt hk hlt hdrop
      · rw [hk1_eq, hk_eq] at hper
        have hidx : 0 + Nat.fib (m + 1) < (singularFibWord (m + 2)).length := by
          rw [length_singularFibWord (by omega)]; omega
        have hget := hper.getElem_eq_add (i := 0) hidx
        have hrec : fibWordSeq (m + 2) = fibWordSeq (m + 1) ++ fibWordSeq m := by
          simpa using fibWordSeq_sub_add_sub (n := m + 2) (by omega)
        have hlen1 := length_fibWordSeq_succ_append m
        have hlen2 := length_fibWordSeq_append_succ m
        have hdrop_len : ((fibWordSeq (m + 2)).drop (Nat.fib (m + 2) - 1)).length = 1 := by
          rw [List.length_drop, length_fibWordSeq]; omega
        have hL : (singularFibWord (m + 2))[0]'(by
            rw [length_singularFibWord (by omega)]; omega) =
            (fibWordSeq (m + 1) ++ fibWordSeq m)[Nat.fib (m + 2) - 1]'(by rw [hlen1]; omega) := by
          simp only [singularFibWord_def]
          rw [List.getElem_append_left (by omega), List.getElem_drop]
          exact getElem_eq_of_list_eq hrec _ (by rw [hlen1]; omega)
        have hR : (singularFibWord (m + 2))[0 + Nat.fib (m + 1)]'hidx =
            (fibWordSeq m ++ fibWordSeq (m + 1))[Nat.fib (m + 2) - 1]'(by rw [hlen2]; omega) := by
          simp only [singularFibWord_def]; rw [List.getElem_append_right (by omega)]
          have hpref : fibPrefix (Nat.fib (m + 2) - 1) =
              (fibWordSeq (m + 1) ++ fibWordSeq m).take (Nat.fib (m + 2) - 1) := by
            rw [← hrec, fibPrefix_eq_take_fibWordSeq (by omega) (Nat.sub_le _ _)]
          have h1 : (fibPrefix (Nat.fib (m + 2) - 1))[0 + Nat.fib (m + 1) -
              ((fibWordSeq (m + 2)).drop (Nat.fib (m + 2) - 1)).length]'(by
              rw [length_fibPrefix]; omega) =
              (fibWordSeq (m + 1) ++ fibWordSeq m)[Nat.fib (m + 1) - 1]'(by rw [hlen1]; omega) := by
            refine (getElem_eq_of_list_eq hpref _ (by rw [List.length_take, hlen1]; omega)).trans ?_
            rw [List.getElem_take]; congr 1; omega
          rw [h1, List.getElem_append_left (by rw [length_fibWordSeq]; omega),
            List.getElem_append_right (by rw [length_fibWordSeq]; omega)]
          congr 1; rw [length_fibWordSeq]; omega
        rw [hL, hR] at hget
        exact getElem_fibWordSeq_append_sub_one_ne (k := m) (by omega) hget
      · set q := p - Nat.fib (k - 1)
        have hq1 : 1 ≤ q := by omega
        have hq_lt : q < Nat.fib m := by omega
        have heq := (List.hasBoundedPeriod_iff_take_eq_drop.mp hper).2.2
        rw [length_singularFibWord (by omega)] at heq
        have hL : (singularFibWord k).take (Nat.fib k - p) =
            (singularFibWord m).take (Nat.fib m - q) := by
          rw [show Nat.fib k - p = Nat.fib m - q by omega,
            ← take_singularFibWord_sub_two (k := k) (by omega),
            List.take_take, Nat.min_eq_left (by omega : Nat.fib m - q ≤ Nat.fib m)]
        have hR : (singularFibWord k).drop p = (singularFibWord m).drop q := by
          rw [show p = (Nat.fib (k - 1) + 1) + (q - 1) by omega,
            ← List.drop_drop, drop_singularFibWord_add_one (by omega),
            List.drop_drop, show 1 + (q - 1) = q by omega]
        rw [hL, hR] at heq
        have hper_m : List.HasBoundedPeriod (singularFibWord m) q := by
          rw [List.hasBoundedPeriod_iff_take_eq_drop, length_singularFibWord (by omega)]
          exact ⟨hq1, by omega, heq⟩
        exact ih m (by omega) hm3 hq_lt hper_m

/-- If `k ≥ 3`, `fibPrefix (F_k - 1)` is a prefix of `u`, and `s` is a suffix of `a ++ X_k ++ u` of
length at least `|u| + 1`, then `singularFibWord k` is an infix of `s`. -/
theorem singularFibWord_isInfix_of_suffix_append {a u s : List Bool} {k : ℕ}
    (hk : 3 ≤ k) (hu : fibPrefix (Nat.fib k - 1) <+: u)
    (hs : s <:+ a ++ fibWordSeq k ++ u) (hlen : u.length + 1 ≤ s.length) :
    singularFibWord k <:+: s := by
  have hfib_k : 2 ≤ Nat.fib k := two_le_fib_of_three_le hk
  let c := (fibWordSeq k).drop (Nat.fib k - 1)
  have hclen : c.length = 1 := by rw [List.length_drop, length_fibWordSeq]; omega
  have hsplit : fibWordSeq k = (fibWordSeq k).take (Nat.fib k - 1) ++ c :=
    (List.take_append_drop (Nat.fib k - 1) (fibWordSeq k)).symm
  have heq : a ++ fibWordSeq k ++ u = (a ++ (fibWordSeq k).take (Nat.fib k - 1)) ++ (c ++ u) := by
    conv_lhs => rw [hsplit]
    simp only [List.append_assoc]
  have hcu_suff : c ++ u <:+ s :=
    suffix_of_suffix_append_ge (heq ▸ hs) (by rw [List.length_append, hclen]; omega)
  have hsing_pref : singularFibWord k <+: c ++ u := by
    rcases hu with ⟨t, rfl⟩; exact ⟨t, by rw [singularFibWord_def, List.append_assoc]⟩
  exact hsing_pref.isInfix.trans hcu_suff.isInfix

/-- Any suffix `s` of `a ++ X_k ++ u` (`k ≥ 3`, `fibPrefix (F_k - 1) <+: u`) of length at least
`|u| + 1` has no period strictly smaller than `F_k`. -/
theorem not_hasPeriod_of_suffix_append_fibWordSeq {a u s : List Bool} {k p : ℕ}
    (hk : 3 ≤ k) (hu : fibPrefix (Nat.fib k - 1) <+: u)
    (hs : s <:+ a ++ fibWordSeq k ++ u) (hlen : u.length + 1 ≤ s.length) (hp : p < Nat.fib k) :
    ¬ List.HasBoundedPeriod s p := by
  intro hper
  have hinfix := singularFibWord_isInfix_of_suffix_append hk hu hs hlen
  have hlen_sing : (singularFibWord k).length = Nat.fib k := length_singularFibWord (by omega)
  exact not_hasPeriod_singularFibWord_of_lt hk hp (hper.infix hinfix (by rw [hlen_sing]; omega))

private lemma fib_le_minimalPeriod_of_suffix_append_fibWordSeq {a u s : List Bool} {k : ℕ}
    (hk : 3 ≤ k) (hu : fibPrefix (Nat.fib k - 1) <+: u)
    (hs : s <:+ a ++ fibWordSeq k ++ u) (hlen : u.length + 1 ≤ s.length) :
    Nat.fib k ≤ s.minimalPeriod := by
  by_contra hlt; push Not at hlt
  have hs_ne : s ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hper : List.HasBoundedPeriod s s.minimalPeriod :=
    List.hasBoundedPeriod_minimalPeriod
      ⟨s.length, List.hasBoundedPeriod_length (List.length_pos_of_ne_nil hs_ne)⟩
  exact not_hasPeriod_of_suffix_append_fibWordSeq hk hu hs hlen hlt hper

/-- The suffix of `fibPrefix (F_m - 1)` of length `F_{m-1}` (for `m ≥ 4`). -/
def tailFibWord (m : ℕ) : List Bool :=
  (fibPrefix (Nat.fib m - 1)).drop (Nat.fib (m - 2) - 1)

/-- Definitional unfolding of `tailFibWord`. -/
theorem tailFibWord_def (m : ℕ) :
    tailFibWord m = (fibPrefix (Nat.fib m - 1)).drop (Nat.fib (m - 2) - 1) := by
  rfl

/-- For `m ≥ 3`, the length of `tailFibWord m` is `F_{m-1}`. -/
@[simp]
theorem length_tailFibWord {m : ℕ} (hm : 3 ≤ m) :
    (tailFibWord m).length = Nat.fib (m - 1) := by
  have hfib_m2 : 1 ≤ Nat.fib (m - 2) := one_le_fib_of_one_le (by omega)
  have hfib_m : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := fib_eq_add_sub (by omega)
  rw [tailFibWord_def, List.length_drop, length_fibPrefix]; omega

private lemma tailFibWord_eq_append {m : ℕ} (hm : 4 ≤ m) :
    tailFibWord m = (fibWordSeq (m - 2)).drop (Nat.fib (m - 2) - 1) ++
      (fibWordSeq (m - 3) ++ fibPrefix (Nat.fib (m - 2) - 1)) := by
  have hfib_m2 : 1 ≤ Nat.fib (m - 2) := one_le_fib_of_one_le (by omega)
  rw [tailFibWord_def, fibPrefix_sub_one_eq_append (by omega),
    fibWordSeq_sub_add_sub (n := m - 1) (by omega),
    show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega,
    List.append_assoc, List.drop_append_of_le_length (by rw [length_fibWordSeq]; omega)]

private lemma drop_one_tailFibWord {m : ℕ} (hm : 4 ≤ m) :
    (tailFibWord m).drop 1 = fibWordSeq (m - 3) ++ fibPrefix (Nat.fib (m - 2) - 1) := by
  have hfib_m2 : 1 ≤ Nat.fib (m - 2) := one_le_fib_of_one_le (by omega)
  rw [tailFibWord_eq_append hm]
  exact List.drop_left' (by rw [List.length_drop, length_fibWordSeq]; omega)

private lemma take_sub_one_tailFibWord {m : ℕ} (hm : 5 ≤ m) :
    (tailFibWord m).take (Nat.fib (m - 1) - 1) =
      (fibWordSeq (m - 2)).drop (Nat.fib (m - 2) - 1) ++ fibPrefix (Nat.fib (m - 1) - 2) := by
  have hfib_m2 : 2 ≤ Nat.fib (m - 2) := two_le_fib_of_three_le (by omega)
  have hfib_m3 : 1 ≤ Nat.fib (m - 3) := one_le_fib_of_one_le (by omega)
  have hfib_m1 := fib_sub_one_eq (m := m) (by omega)
  rw [tailFibWord_eq_append (by omega),
    take_append_of_eq_add _ _ (m := Nat.fib (m - 1) - 2)
      (by rw [List.length_drop, length_fibWordSeq]; omega),
    take_append_of_eq_add _ _ (m := Nat.fib (m - 2) - 2) (by rw [length_fibWordSeq]; omega),
    fibPrefix_take, Nat.min_eq_left (by omega)]
  have hsub2 := fibPrefix_sub_two_eq_append (i := m - 1) (by omega)
  simp only [show m - 1 - 2 = m - 3 by omega, show m - 1 - 1 = m - 2 by omega] at hsub2
  rw [← hsub2]

private lemma take_tailFibWord_eq_singularFibWord {m : ℕ} (hm : 6 ≤ m) :
    (tailFibWord m).take (Nat.fib (m - 2)) = singularFibWord (m - 2) := by
  have hfib_m2 : 2 ≤ Nat.fib (m - 2) := two_le_fib_of_three_le (by omega)
  have hfib_m3 : 2 ≤ Nat.fib (m - 3) := two_le_fib_of_three_le (by omega)
  have hfib_m1 := fib_sub_one_eq (m := m) (by omega)
  have h := congrArg (List.take (Nat.fib (m - 2))) (take_sub_one_tailFibWord (m := m) (by omega))
  rw [List.take_take, Nat.min_eq_left (by omega)] at h
  rw [h, take_append_of_eq_add _ _ (m := Nat.fib (m - 2) - 1)
      (by rw [List.length_drop, length_fibWordSeq]; omega),
    fibPrefix_take, Nat.min_eq_left (by omega)]
  rfl

private lemma take_tailFibWord_sub_three {m : ℕ} (hm : 7 ≤ m) :
    (tailFibWord m).take (Nat.fib (m - 3) - 1) =
      (tailFibWord (m - 2)).take (Nat.fib (m - 3) - 1) := by
  have hfib_m4 : 2 ≤ Nat.fib (m - 4) := two_le_fib_of_three_le (by omega)
  have hfib_m3 : 2 ≤ Nat.fib (m - 3) := two_le_fib_of_three_le (by omega)
  have hfib_m2 : 3 ≤ Nat.fib (m - 2) := three_le_fib_of_four_le (by omega)
  have hfib_m1 := fib_sub_one_eq (m := m) (by omega)
  have h1 := congrArg (List.take (Nat.fib (m - 3) - 1))
    (take_sub_one_tailFibWord (m := m) (by omega))
  rw [List.take_take, Nat.min_eq_left (by omega)] at h1
  rw [h1, drop_fibWordSeq_sub_one_eq (k := m - 2) (by omega), show m - 2 - 2 = m - 4 by omega,
    take_append_of_eq_add _ _ (m := Nat.fib (m - 3) - 2)
      (by rw [List.length_drop, length_fibWordSeq]; omega),
    fibPrefix_take, Nat.min_eq_left (by omega)]
  have h2 := take_sub_one_tailFibWord (m := m - 2) (by omega)
  simp only [show m - 2 - 1 = m - 3 by omega, show m - 2 - 2 = m - 4 by omega] at h2
  rw [h2]

private lemma drop_tailFibWord_sub_two {m : ℕ} (hm : 6 ≤ m) :
    (tailFibWord m).drop (Nat.fib (m - 2)) = tailFibWord (m - 2) := by
  have hfib_m4 : 1 ≤ Nat.fib (m - 4) := one_le_fib_of_one_le (by omega)
  have hfib_m2 := fib_sub_one_eq (m := m - 1) (by omega)
  simp only [show m - 1 - 1 = m - 2 by omega, show m - 1 - 3 = m - 4 by omega,
    show m - 1 - 2 = m - 3 by omega] at hfib_m2
  have hfib_m1 := fib_sub_one_eq (m := m) (by omega)
  rw [tailFibWord_def, List.drop_drop, fibPrefix_sub_one_eq_append (by omega),
    drop_append_of_eq_add _ _ (m := Nat.fib (m - 4) - 1) (by rw [length_fibWordSeq]; omega)]
  rfl

/-- For `m ≥ 4`, `tailFibWord m` (of length `F_{m-1}`) has no period strictly smaller than
`F_{m-1}`. -/
theorem not_hasPeriod_tailFibWord_of_lt {m p : ℕ} (hm : 4 ≤ m) (hp : p < Nat.fib (m - 1)) :
    ¬ List.HasBoundedPeriod (tailFibWord m) p := by
  induction m using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    rcases (show m = 4 ∨ m = 5 ∨ m = 6 ∨ 7 ≤ m by omega) with rfl | rfl | rfl | hm7
    · intro hper; have := hper.pos; change p < 2 at hp
      obtain rfl : p = 1 := by omega
      revert hper; decide
    · intro hper; have := hper.pos; change p < 3 at hp; interval_cases p <;> revert hper <;> decide
    · intro hper; have := hper.pos; change p < 5 at hp; interval_cases p <;> revert hper <;> decide
    · intro hper
      set k := m - 3 with hk_def
      have hk4 : 4 ≤ k := by omega
      have hm2_eq : m - 2 = k + 1 := by omega
      have hm1_eq : m - 1 = k + 2 := by omega
      have hfib_k : 3 ≤ Nat.fib k := three_le_fib_of_four_le hk4
      have hfib_k1 : 5 ≤ Nat.fib (k + 1) := Nat.fib_mono (by omega : 5 ≤ k + 1)
      have hfib_add : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      have hfib_m1 : Nat.fib (m - 1) = Nat.fib (m - 3) + Nat.fib (m - 2) := by
        rw [hm1_eq, hm2_eq, ← hk_def, hfib_add]
      rcases lt_trichotomy p (Nat.fib (m - 2)) with hlt | rfl | hgt
      · have htake := hper.take (m := Nat.fib (m - 2)) (by omega)
        rw [take_tailFibWord_eq_singularFibWord (by omega)] at htake
        exact not_hasPeriod_singularFibWord_of_lt (by omega) hlt htake
      · have hdrop := hper.drop (m := 1)
          (by rw [List.length_drop, length_tailFibWord (by omega)]; omega)
        rw [drop_one_tailFibWord (by omega), hm2_eq, ← hk_def] at hdrop
        have hlen_drop :
            (fibWordSeq k ++ fibPrefix (Nat.fib (k + 1) - 1)).length = Nat.fib (k + 2) - 1 := by
          rw [List.length_append, length_fibWordSeq, length_fibPrefix]; omega
        have hidx_lt : (Nat.fib k - 2) + Nat.fib (k + 1) <
            (fibWordSeq k ++ fibPrefix (Nat.fib (k + 1) - 1)).length := by
          rw [hlen_drop]; omega
        have hget := hdrop.getElem_eq_add (i := Nat.fib k - 2) hidx_lt
        have hlen1 := length_fibWordSeq_succ_append k
        have hlen2 := length_fibWordSeq_append_succ k
        have hjoin : fibWordSeq k ++ fibPrefix (Nat.fib (k + 1) - 1) =
            (fibWordSeq k ++ fibWordSeq (k + 1)).take (Nat.fib (k + 2) - 1) := by
          rw [fibPrefix_eq_take_fibWordSeq (by omega) (Nat.sub_le _ _), ← take_length_add,
            length_fibWordSeq]; congr 1; omega
        have hL : (fibWordSeq k ++ fibPrefix (Nat.fib (k + 1) - 1))[Nat.fib k - 2]'(by
            rw [hlen_drop]; omega) =
            (fibWordSeq (k + 1) ++ fibWordSeq k)[Nat.fib (k + 2) - 2]'(by rw [hlen1]; omega) := by
          rw [List.getElem_append_left (by rw [length_fibWordSeq]; omega),
            List.getElem_append_right (by rw [length_fibWordSeq]; omega)]
          congr 1; rw [length_fibWordSeq]; omega
        have hR : (fibWordSeq k ++ fibPrefix (Nat.fib (k + 1) - 1))[(Nat.fib k - 2) +
            Nat.fib (k + 1)]'hidx_lt =
            (fibWordSeq k ++ fibWordSeq (k + 1))[Nat.fib (k + 2) - 2]'(by rw [hlen2]; omega) := by
          refine (getElem_eq_of_list_eq hjoin _ (by rw [List.length_take, hlen2]; omega)).trans ?_
          rw [List.getElem_take]; congr 1; omega
        rw [hL, hR] at hget
        exact getElem_fibWordSeq_append_sub_two_ne (k := k) (by omega) hget
      · set q := p - Nat.fib (m - 2)
        have hq1 : 1 ≤ q := by omega
        have hq_lt : q < Nat.fib (m - 3) := by omega
        have heq := (List.hasBoundedPeriod_iff_take_eq_drop.mp hper).2.2
        rw [length_tailFibWord (by omega)] at heq
        have hL : (tailFibWord m).take (Nat.fib (m - 1) - p) =
            (tailFibWord (m - 2)).take (Nat.fib (m - 3) - q) := by
          have h1 := congrArg (List.take (Nat.fib (m - 3) - q)) (take_tailFibWord_sub_three hm7)
          simp only [List.take_take,
            Nat.min_eq_left (by omega : Nat.fib (m - 3) - q ≤ Nat.fib (m - 3) - 1)] at h1
          rwa [show Nat.fib (m - 1) - p = Nat.fib (m - 3) - q by omega]
        have hR : (tailFibWord m).drop p = (tailFibWord (m - 2)).drop q := by
          rw [show p = Nat.fib (m - 2) + q by omega, ← List.drop_drop,
            drop_tailFibWord_sub_two (by omega)]
        rw [hL, hR] at heq
        have hper_m2 : List.HasBoundedPeriod (tailFibWord (m - 2)) q := by
          rw [List.hasBoundedPeriod_iff_take_eq_drop, length_tailFibWord (by omega),
            show m - 2 - 1 = m - 3 by omega]
          exact ⟨hq1, by omega, heq⟩
        exact ih (m - 2) (by omega) (by omega)
          (by simpa [show m - 2 - 1 = m - 3 by omega] using hq_lt) hper_m2

private lemma not_mem_goodSet_iff_forall_suffix {n : ℕ} (hn : 1 ≤ n) :
    n ∉ goodSet ↔
      ∀ s : List Bool, s ≠ [] → s <:+ fibPrefix n → wordExponent s < Real.goldenRatio ^ 2 := by
  rw [goodSet_eq_thresholdSet, mem_thresholdSet_iff, and_iff_right hn, le_maxSuffixExponent_iff hn]
  push Not; rfl

private lemma wordExponent_le_of_minimalPeriod_ge {s : List Bool} {L P : ℕ}
    (hs_len : s.length ≤ L) (hP_pos : 1 ≤ P) (hs_per : P ≤ s.minimalPeriod) :
    wordExponent s ≤ (L : ℝ) / (P : ℝ) := by
  rw [wordExponent_def]
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hP_pos)
    (Nat.cast_le.mpr hs_per)).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs_len) (Nat.cast_nonneg _))

private lemma wordExponent_lt_goldenRatio_sq_of_fib {s : List Bool} {k : ℕ}
    (hk : 1 ≤ k) (hlen : s.length ≤ Nat.fib (k + 2) - 1) (hper : Nat.fib k ≤ s.minimalPeriod) :
    wordExponent s < Real.goldenRatio ^ 2 := by
  have h1 := wordExponent_le_of_minimalPeriod_ge hlen (one_le_fib_of_one_le hk) hper
  rw [Nat.cast_sub (one_le_fib_of_one_le (by omega)), Nat.cast_one] at h1
  exact h1.trans_lt (fib_add_two_sub_one_div_fib_lt_goldenRatio_sq hk)

private lemma two_lt_goldenRatio_sq : (2 : ℝ) < Real.goldenRatio ^ 2 := by
  linarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

private lemma fib_le_minimalPeriod_of_tailFibWord_infix {m : ℕ} {s : List Bool}
    (hm : 4 ≤ m) (hinf : tailFibWord m <:+: s) :
    Nat.fib (m - 1) ≤ s.minimalPeriod := by
  by_contra hlt; push Not at hlt
  have hlen : Nat.fib (m - 1) ≤ s.length := by
    rw [← length_tailFibWord (by omega)]; exact hinf.length_le
  have hfib_pos : 1 ≤ Nat.fib (m - 1) := one_le_fib_of_one_le (by omega)
  have hs_ne : s ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hper : List.HasBoundedPeriod s s.minimalPeriod :=
    List.hasBoundedPeriod_minimalPeriod
      ⟨s.length, List.hasBoundedPeriod_length (List.length_pos_of_ne_nil hs_ne)⟩
  exact not_hasPeriod_tailFibWord_of_lt hm hlt
    (hper.infix hinf (by rw [length_tailFibWord (by omega)]; omega))

private lemma not_mem_goodSet_fib_sub_one {m : ℕ} (hm : 4 ≤ m) :
    Nat.fib m - 1 ∉ goodSet := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hfib_m : 3 ≤ Nat.fib m := three_le_fib_of_four_le hm
    rw [not_mem_goodSet_iff_forall_suffix (by omega)]
    intro s hs_ne hs_suff
    rcases (show m = 4 ∨ m = 5 ∨ 6 ≤ m by omega) with rfl | rfl | hm6
    · have hslen : s.length ≤ 2 := by
        have := hs_suff.length_le; rw [length_fibPrefix] at this
        change s.length ≤ 3 - 1 at this; omega
      have h1 := wordExponent_le_of_minimalPeriod_ge hslen le_rfl (List.minimalPeriod_pos hs_ne)
      norm_num at h1; exact h1.trans_lt two_lt_goldenRatio_sq
    · have hslen : s.length ≤ 4 := by
        have := hs_suff.length_le; rw [length_fibPrefix] at this
        change s.length ≤ 5 - 1 at this; omega
      by_cases hle2 : s.length ≤ 2
      · have h1 := wordExponent_le_of_minimalPeriod_ge hle2 le_rfl (List.minimalPeriod_pos hs_ne)
        norm_num at h1; exact h1.trans_lt two_lt_goldenRatio_sq
      · have htail_len : (tailFibWord 5).length = 3 := by rw [length_tailFibWord (by omega)]; rfl
        have hinf : tailFibWord 5 <:+: s :=
          (suffix_of_suffix_append_ge (l₁ := (fibPrefix 4).take 1) (l₂ := tailFibWord 5) (s := s)
            (by rw [tailFibWord_def, show Nat.fib 5 - 1 = 4 from rfl,
                  show Nat.fib (5 - 2) - 1 = 1 from rfl, List.take_append_drop]; exact hs_suff)
            (by omega)).isInfix
        have hper_ge := fib_le_minimalPeriod_of_tailFibWord_infix (m := 5) (by omega) hinf
        have h1 := wordExponent_le_of_minimalPeriod_ge hslen (by decide : 1 ≤ Nat.fib 4) hper_ge
        change wordExponent s ≤ (4 : ℝ) / (3 : ℝ) at h1
        exact h1.trans_lt (by linarith [two_lt_goldenRatio_sq])
    · have hfib_m2 : 3 ≤ Nat.fib (m - 2) := three_le_fib_of_four_le (by omega)
      have hfib_m3 : 2 ≤ Nat.fib (m - 3) := two_le_fib_of_three_le (by omega)
      have hfib_m3_le : Nat.fib (m - 3) ≤ Nat.fib (m - 2) := Nat.fib_mono (by omega)
      have hfib_m1 := fib_sub_one_eq (m := m) (by omega)
      have hfib_m_add : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := fib_eq_add_sub (by omega)
      have hdecomp : fibPrefix (Nat.fib m - 1) =
          fibWordSeq (m - 2) ++ (fibWordSeq (m - 3) ++ fibPrefix (Nat.fib (m - 2) - 1)) := by
        rw [fibPrefix_sub_one_eq_append (by omega), fibWordSeq_sub_add_sub (n := m - 1) (by omega),
          show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega, List.append_assoc]
      by_cases hcase1 : s.length ≤ Nat.fib (m - 2) - 1
      · have hs_sub : s <:+ fibPrefix (Nat.fib (m - 2) - 1) :=
          suffix_of_suffix_append (l₁ := fibWordSeq (m - 1))
            (by rwa [← fibPrefix_sub_one_eq_append (by omega)])
            (by rw [length_fibPrefix]; exact hcase1)
        exact (not_mem_goodSet_iff_forall_suffix (by omega)).mp
          (ih (m - 2) (by omega) (by omega)) s hs_ne hs_sub
      · by_cases hcase2 : s.length ≤ Nat.fib (m - 1) - 1
        · have hs_sub : s <:+ [] ++ fibWordSeq (m - 3) ++ fibPrefix (Nat.fib (m - 2) - 1) := by
            simp only [List.nil_append]
            exact suffix_of_suffix_append (l₁ := fibWordSeq (m - 2)) (by rwa [← hdecomp])
              (by rw [List.length_append, length_fibWordSeq, length_fibPrefix]; omega)
          have hper_ge := fib_le_minimalPeriod_of_suffix_append_fibWordSeq (k := m - 3)
            (by omega) (fibPrefix_prefix_of_le (by omega)) hs_sub
            (by rw [length_fibPrefix]; omega)
          exact wordExponent_lt_goldenRatio_sq_of_fib (k := m - 3) (by omega)
            (by simpa [show m - 3 + 2 = m - 1 by omega] using hcase2) hper_ge
        · have htail_suff : tailFibWord m <:+ s :=
            suffix_of_suffix_append_ge
              (l₁ := (fibPrefix (Nat.fib m - 1)).take (Nat.fib (m - 2) - 1))
              (by rw [tailFibWord_def, List.take_append_drop]; exact hs_suff)
              (by rw [length_tailFibWord (by omega)]; omega)
          have hper_ge := fib_le_minimalPeriod_of_tailFibWord_infix hm htail_suff.isInfix
          have hslen : s.length ≤ Nat.fib (m - 1 + 2) - 1 := by
            have := hs_suff.length_le; rw [length_fibPrefix] at this
            have := Nat.fib_mono (show m ≤ m - 1 + 2 by omega); omega
          exact wordExponent_lt_goldenRatio_sq_of_fib (k := m - 1) (by omega) hslen hper_ge

private lemma not_mem_goodSet_fib_even {j : ℕ} (hj : 1 ≤ j) :
    Nat.fib (2 * j + 2) ∉ goodSet := by
  induction j, hj using Nat.le_induction with
  | base =>
    change 3 ∉ goodSet
    rw [not_mem_goodSet_iff_forall_suffix (by decide)]
    intro s hs_ne hs_suff
    have hslen : s.length ≤ 3 := by have := hs_suff.length_le; rwa [length_fibPrefix] at this
    by_cases hle2 : s.length ≤ 2
    · have h1 := wordExponent_le_of_minimalPeriod_ge hle2 le_rfl (List.minimalPeriod_pos hs_ne)
      norm_num at h1; exact h1.trans_lt two_lt_goldenRatio_sq
    · have hlen3 : s.length = 3 := by omega
      have hs_eq : s = fibPrefix 3 := by
        rcases hs_suff with ⟨t, ht⟩
        have h := congrArg List.length ht
        simp only [List.length_append, hlen3, length_fibPrefix] at h
        obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by omega)
        simpa using ht
      subst hs_eq
      have hper : (fibPrefix 3).minimalPeriod = 2 :=
        minimalPeriod_fibPrefix_eq_fib (k := 4) (n := 3) (by omega) (by decide) (by decide)
      rw [wordExponent_def, length_fibPrefix, hper]; linarith [two_lt_goldenRatio_sq]
  | succ j hj ih =>
    set m := 2 * (j + 1) + 2
    have hm6 : 6 ≤ m := by omega
    have hfib_m : 3 ≤ Nat.fib m := three_le_fib_of_four_le (by omega)
    have hfib_m2 : 3 ≤ Nat.fib (m - 2) := three_le_fib_of_four_le (by omega)
    have hfib_m3 : 2 ≤ Nat.fib (m - 3) := two_le_fib_of_three_le (by omega)
    have hfib_m1 := fib_sub_one_eq (m := m) (by omega)
    have hfib_m_add : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := fib_eq_add_sub (by omega)
    rw [not_mem_goodSet_iff_forall_suffix (by omega)]
    intro s hs_ne hs_suff
    have hdecomp : fibPrefix (Nat.fib m) =
        fibWordSeq (m - 2) ++ (fibWordSeq (m - 3) ++ fibWordSeq (m - 2)) := by
      rw [fibPrefix_fib_eq_fibWordSeq (by omega), fibWordSeq_sub_add_sub (by omega),
        fibWordSeq_sub_add_sub (n := m - 1) (by omega),
        show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega, List.append_assoc]
    by_cases hcase1 : s.length ≤ Nat.fib (m - 2)
    · have hs_sub : s <:+ fibPrefix (Nat.fib (2 * j + 2)) := by
        rw [fibPrefix_fib_eq_fibWordSeq (by omega), show 2 * j + 2 = m - 2 by omega]
        exact suffix_of_suffix_append (l₁ := fibWordSeq (m - 1))
          (by rwa [← fibWordSeq_sub_add_sub (by omega), ← fibPrefix_fib_eq_fibWordSeq (by omega)])
          (by rw [length_fibWordSeq]; exact hcase1)
      exact (not_mem_goodSet_iff_forall_suffix
        (one_le_fib_of_one_le (by omega))).mp ih s hs_ne hs_sub
    · by_cases hcase2 : s.length ≤ Nat.fib (m - 1)
      · have hs_sub : s <:+ [] ++ fibWordSeq (m - 3) ++ fibWordSeq (m - 2) := by
          simp only [List.nil_append]
          exact suffix_of_suffix_append (l₁ := fibWordSeq (m - 2)) (by rwa [← hdecomp])
            (by rw [List.length_append, length_fibWordSeq, length_fibWordSeq]; omega)
        have hu_pref : fibPrefix (Nat.fib (m - 3) - 1) <+: fibWordSeq (m - 2) := by
          rw [← fibPrefix_fib_eq_fibWordSeq (by omega)]
          exact fibPrefix_prefix_of_le
            (by have := Nat.fib_mono (show m - 3 ≤ m - 2 by omega); omega)
        have hper_ge := fib_le_minimalPeriod_of_suffix_append_fibWordSeq (k := m - 3)
          (by omega) hu_pref hs_sub (by rw [length_fibWordSeq]; omega)
        have h1 := wordExponent_le_of_minimalPeriod_ge hcase2 (by omega) hper_ge
        rw [show m - 1 = 2 * j + 3 by omega, show m - 3 = 2 * j + 1 by omega] at h1
        exact h1.trans_lt (fib_odd_div_lt_goldenRatio_sq j)
      · have hs_take_suff : s.take (s.length - 1) <:+ fibPrefix (Nat.fib m - 1) := by
          rcases hs_suff with ⟨t, ht⟩
          have hlen_t := congrArg List.length ht
          simp only [List.length_append, length_fibPrefix] at hlen_t
          have htake := congrArg (List.take (Nat.fib m - 1)) ht
          rw [fibPrefix_take, Nat.min_eq_left (Nat.sub_le _ _),
            take_append_of_eq_add t s (m := s.length - 1) (by omega)] at htake
          exact ⟨t, htake⟩
        have htail_suff : tailFibWord m <:+ s.take (s.length - 1) :=
          suffix_of_suffix_append_ge
            (l₁ := (fibPrefix (Nat.fib m - 1)).take (Nat.fib (m - 2) - 1))
            (by rw [tailFibWord_def, List.take_append_drop]; exact hs_take_suff)
            (by rw [List.length_take, length_tailFibWord (by omega)]; omega)
        have hper_ge := fib_le_minimalPeriod_of_tailFibWord_infix (by omega)
          (htail_suff.isInfix.trans (List.take_prefix _ _).isInfix)
        have hslen : s.length ≤ Nat.fib (m - 1 + 2) - 1 := by
          have := hs_suff.length_le; rw [length_fibPrefix] at this
          have := fib_sub_one_eq (m := m + 2) (by omega)
          simp only [show m + 2 - 1 = m - 1 + 2 by omega, show m + 2 - 3 = m - 1 by omega,
            show m + 2 - 2 = m by omega] at this; omega
        exact wordExponent_lt_goldenRatio_sq_of_fib (k := m - 1) (by omega) hslen hper_ge

private lemma not_mem_goodSet_fib_sub_of_prev {i d : ℕ}
    (hi : 6 ≤ i) (hd2 : 2 ≤ d) (hd : d ≤ Nat.fib (i - 3) + 1)
    (hprev : Nat.fib (i - 1) - d ∉ goodSet) :
    Nat.fib i - d ∉ goodSet := by
  have hfib_i3 : 2 ≤ Nat.fib (i - 3) := two_le_fib_of_three_le (by omega)
  have hfib_i2 : 3 ≤ Nat.fib (i - 2) := three_le_fib_of_four_le (by omega)
  have hfib_i1 := fib_sub_one_eq (m := i) (by omega)
  have hfib_i : Nat.fib i = Nat.fib (i - 2) + Nat.fib (i - 1) := fib_eq_add_sub (by omega)
  rw [not_mem_goodSet_iff_forall_suffix (by omega)]
  intro s hs_ne hs_suff
  have hdecomp := fibPrefix_sub_eq_append (i := i) (d := d) (by omega) hd2 (by omega)
  by_cases hle : s.length ≤ Nat.fib (i - 1) - d
  · have hs_sub : s <:+ fibPrefix (Nat.fib (i - 1) - d) :=
      suffix_of_suffix_append (l₁ := fibWordSeq (i - 2)) (by rwa [← hdecomp])
        (by rw [length_fibPrefix]; exact hle)
    exact (not_mem_goodSet_iff_forall_suffix (by omega)).mp hprev s hs_ne hs_sub
  · have hs_app : s <:+ [] ++ fibWordSeq (i - 2) ++ fibPrefix (Nat.fib (i - 1) - d) := by
      simpa only [List.nil_append, ← hdecomp] using hs_suff
    have hper_ge := fib_le_minimalPeriod_of_suffix_append_fibWordSeq (k := i - 2)
      (by omega) (fibPrefix_prefix_of_le (by omega)) hs_app (by rw [length_fibPrefix]; omega)
    have hslen : s.length ≤ Nat.fib (i - 2 + 2) - 1 := by
      have := hs_suff.length_le; rw [length_fibPrefix] at this
      rw [show i - 2 + 2 = i by omega]; omega
    exact wordExponent_lt_goldenRatio_sq_of_fib (k := i - 2) (by omega) hslen hper_ge

/-- Necessity for `badSet1`: no element of `badSet1` belongs to `goodSet`. -/
theorem not_mem_goodSet_of_mem_badSet1 {n : ℕ} (hn : n ∈ badSet1) :
    n ∉ goodSet := by
  rw [mem_badSet1_iff] at hn
  rcases hn with ⟨i, hi5, j, hj3, hji, rfl⟩
  have hij : j + 2 ≤ i := by omega
  have hfib_j : 2 ≤ Nat.fib j := two_le_fib_of_three_le hj3
  rw [Nat.sub_sub]
  induction i, hij using Nat.le_induction with
  | base =>
    have hfib_add : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
    rw [show Nat.fib (j + 2) - (Nat.fib j + 1) = Nat.fib (j + 1) - 1 by omega]
    exact not_mem_goodSet_fib_sub_one (by omega)
  | succ i hij ih =>
    have hfib_le : Nat.fib j ≤ Nat.fib (i + 1 - 3) := Nat.fib_mono (by omega)
    exact not_mem_goodSet_fib_sub_of_prev (i := i + 1) (d := Nat.fib j + 1)
      (by omega) (by omega) (by omega) (ih (by omega) (by omega))

/-- Necessity for `badSet2`: no element of `badSet2` belongs to `goodSet`. -/
theorem not_mem_goodSet_of_mem_badSet2 {n : ℕ} (hn : n ∈ badSet2) :
    n ∉ goodSet := by
  rw [mem_badSet2_iff] at hn
  rcases hn with ⟨i, hi5, j, hj1, hji, rfl⟩
  have hij : 2 * j + 3 ≤ i := by omega
  have hfib_j : 2 ≤ Nat.fib (2 * j + 1) := two_le_fib_of_three_le (by omega)
  induction i, hij using Nat.le_induction with
  | base =>
    have hfib_add : Nat.fib (2 * j + 3) = Nat.fib (2 * j + 1) + Nat.fib (2 * j + 2) :=
      Nat.fib_add_two
    rw [show Nat.fib (2 * j + 3) - Nat.fib (2 * j + 1) = Nat.fib (2 * j + 2) by omega]
    exact not_mem_goodSet_fib_even hj1
  | succ i hij ih =>
    have hfib_le : Nat.fib (2 * j + 1) ≤ Nat.fib (i + 1 - 3) := Nat.fib_mono (by omega)
    exact not_mem_goodSet_fib_sub_of_prev (i := i + 1) (d := Nat.fib (2 * j + 1))
      (by omega) (by omega) (by omega) (ih (by omega) (by omega))

end GoodSetNecessity

section GoodSetCharacterization

/-- Characterization of `goodSet`: for every `n ≥ 2`, `n ∈ goodSet` if and only if
`n ∉ badSet1` and `n ∉ badSet2`. -/
theorem mem_goodSet_iff_not_mem_badSet {n : ℕ} (hn : 2 ≤ n) :
    n ∈ goodSet ↔ n ∉ badSet1 ∧ n ∉ badSet2 := by
  refine ⟨fun h ↦ ⟨fun hb1 ↦ not_mem_goodSet_of_mem_badSet1 hb1 h,
    fun hb2 ↦ not_mem_goodSet_of_mem_badSet2 hb2 h⟩,
    fun ⟨hb1, hb2⟩ ↦ mem_goodSet_of_not_mem_badSet1_of_not_mem_badSet2 hn hb1 hb2⟩

/-- First-order characterization of `n ∉ goodSet`: for every `n ≥ 2`, `n ∉ goodSet` if and only if
there exist `x, y : ℕ` satisfying either the positive-Fibonacci condition for `badSet1` or the
odd-indexed-Fibonacci condition for `badSet2`. -/
theorem not_mem_goodSet_iff_walnut {n : ℕ} (hn : 2 ≤ n) :
    n ∉ goodSet ↔ ∃ x y : ℕ,
      (IsFibPos x ∧ IsFibPos y ∧ 2 * y < x ∧ 2 ≤ y ∧ n + 1 + y = x) ∨
        (IsFibPos x ∧ IsOddFibPos y ∧ 2 * y < x ∧ y ≤ n ∧ 2 ≤ y ∧ n + y = x) := by
  rw [mem_goodSet_iff_not_mem_badSet hn, not_and_or, not_not, not_not,
    mem_badSet1_iff_walnut, mem_badSet2_iff_walnut]
  simp only [exists_or]

private lemma mem_badSet1_of_check {n : ℕ}
    (h : ∃ i ∈ Finset.Icc 5 11, ∃ j ∈ Finset.Icc 3 (i - 2), n = Nat.fib i - Nat.fib j - 1) :
    n ∈ badSet1 := by
  rcases h with ⟨i, hi, j, hj, rfl⟩
  exact mem_badSet1_iff.mpr
    ⟨i, (Finset.mem_Icc.mp hi).1, j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, rfl⟩

/-- Membership of the first sixteen listed elements
`[2, 4, 5, 7, 9, 10, 12, 15, 17, 18, 20, 25, 28, 30, 31, 33]` in `badSet1`. -/
theorem initial_elements_badSet1 :
    ∀ n ∈ ([2, 4, 5, 7, 9, 10, 12, 15, 17, 18, 20, 25, 28, 30, 31, 33] : List ℕ), n ∈ badSet1 := by
  intro n hn; fin_cases hn <;> exact mem_badSet1_of_check (by decide)

private lemma mem_badSet2_of_check {n : ℕ}
    (h : ∃ i ∈ Finset.Icc 5 11, ∃ j ∈ Finset.Icc 1 ((i - 3) / 2),
      n = Nat.fib i - Nat.fib (2 * j + 1)) : n ∈ badSet2 := by
  rcases h with ⟨i, hi, j, hj, rfl⟩
  exact mem_badSet2_iff.mpr
    ⟨i, (Finset.mem_Icc.mp hi).1, j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, rfl⟩

/-- Membership of the first sixteen listed elements
`[3, 6, 8, 11, 16, 19, 21, 29, 32, 42, 50, 53, 55, 76, 84, 87]` in `badSet2`. -/
theorem initial_elements_badSet2 :
    ∀ n ∈ ([3, 6, 8, 11, 16, 19, 21, 29, 32, 42, 50, 53, 55, 76, 84, 87] : List ℕ),
      n ∈ badSet2 := by
  intro n hn; fin_cases hn <;> exact mem_badSet2_of_check (by decide)

private lemma le_fib_sub_one_add_two {i : ℕ} (hi : 5 ≤ i) : i ≤ Nat.fib (i - 1) + 2 := by
  by_cases h6 : 6 ≤ i
  · have := Nat.le_fib_self (n := i - 1) (by omega); omega
  · obtain rfl : i = 5 := by omega
    decide

private lemma not_mem_badSet1_of_check {n : ℕ}
    (h : ∀ i ∈ Finset.Icc 5 (n + 5), ∀ j ∈ Finset.Icc 3 (i - 2), n ≠ Nat.fib i - Nat.fib j - 1) :
    n ∉ badSet1 := by
  rw [mem_badSet1_iff]; rintro ⟨i, hi5, j, hj3, hji, rfl⟩
  have := Nat.fib_mono hji; have := fib_eq_add_sub (n := i) (by omega)
  exact h i (Finset.mem_Icc.mpr ⟨hi5, by have := le_fib_sub_one_add_two hi5; omega⟩)
    j (Finset.mem_Icc.mpr ⟨hj3, hji⟩) rfl

private lemma not_mem_badSet2_of_check {n : ℕ}
    (h : ∀ i ∈ Finset.Icc 5 (n + 5), ∀ j ∈ Finset.Icc 1 ((i - 3) / 2),
      n ≠ Nat.fib i - Nat.fib (2 * j + 1)) : n ∉ badSet2 := by
  rw [mem_badSet2_iff]; rintro ⟨i, hi5, j, hj1, hji, rfl⟩
  have := Nat.fib_mono (show 2 * j + 1 ≤ i - 2 by omega); have := fib_eq_add_sub (n := i) (by omega)
  exact h i (Finset.mem_Icc.mpr ⟨hi5, by have := le_fib_sub_one_add_two hi5; omega⟩)
    j (Finset.mem_Icc.mpr ⟨hj1, hji⟩) rfl

/-- Membership of the first fifteen listed elements
`[13, 14, 22, 23, 24, 26, 27, 34, 35, 36, 37, 38, 39, 40, 43]` in `goodSet`. -/
theorem initial_elements_goodSet :
    ∀ n ∈ ([13, 14, 22, 23, 24, 26, 27, 34, 35, 36, 37, 38, 39, 40, 43] : List ℕ), n ∈ goodSet := by
  intro n hn; fin_cases hn <;> exact (mem_goodSet_iff_not_mem_badSet (by decide)).mpr
    ⟨not_mem_badSet1_of_check (by decide), not_mem_badSet2_of_check (by decide)⟩

end GoodSetCharacterization

end Papers.arxiv_2302_04640
