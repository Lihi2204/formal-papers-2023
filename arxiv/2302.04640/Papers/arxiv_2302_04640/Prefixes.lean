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

public import Papers.arxiv_2302_04640.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prefixes of the Fibonacci Word: Least Periods, Periodic Suffixes, and Sufficiency

This module formalizes the minimal-period theory for prefixes of the Fibonacci word, Lemmas 1 and 2
on the periodic suffix structure of the exceptional prefix lengths `B_1` (`badSet1`) and `B_2`
(`badSet2`), and the sufficiency half of the characterization of `G = M_{φ^2}` (`goodSet`) from
Section 2 (*Prefixes*) of Jeffrey Shallit, *Prefixes of the Fibonacci word* (`arXiv:2302.04640v1`),
all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_04640.hasPeriod_fibPrefix_sub_two`,
  `Papers.arxiv_2302_04640.hasPeriod_fibPrefix_of_le_sub_two`,
  `Papers.arxiv_2302_04640.not_hasPeriod_fibPrefix_sub_one_of_lt`,
  `Papers.arxiv_2302_04640.minimalPeriod_fibPrefix_eq_fib`,
  `Papers.arxiv_2302_04640.exists_minimalPeriod_fibPrefix_eq_fib`:
  period `F_{i-2}` of `fibPrefix (F_i - 2)`, absence of periods `< F_{k-1}` for
  `fibPrefix (F_k - 1)`, and Currie–Saari's theorem that every nonempty prefix `fibPrefix n` has
  minimal period `F_{k-1}` for the unique `k ≥ 3` with `F_k - 1 ≤ n ≤ F_{k+1} - 2`.
- `Papers.arxiv_2302_04640.hasPeriod_and_hasPeriodicSuffix_of_badSet1`,
  `Papers.arxiv_2302_04640.hasPeriodicSuffix_and_of_badSet1`,
  `Papers.arxiv_2302_04640.hasPeriod_or_hasPeriodicSuffix_of_badSet1`:
  periodic prefix and suffix properties for `n = F_i - F_j - 1 ∈ B_1`.
- `Papers.arxiv_2302_04640.hasPeriod_fibWordSeq_append_succ`,
  `Papers.arxiv_2302_04640.hasPeriod_of_badSet2`,
  `Papers.arxiv_2302_04640.hasPeriodicSuffix_self_of_badSet2`,
  `Papers.arxiv_2302_04640.hasPeriodicSuffix_of_badSet2`:
  periodic prefix and suffix properties for `n = F_i - F_{2j+1} ∈ B_2`.
- `Papers.arxiv_2302_04640.fib_add_two_sub_goldenRatio_sq_mul_fib`,
  `Papers.arxiv_2302_04640.fib_add_two_sub_one_div_fib_lt_goldenRatio_sq`,
  `Papers.arxiv_2302_04640.goldenRatio_sq_lt_fib_add_two_add_one_div_fib`,
  `Papers.arxiv_2302_04640.goldenRatio_sq_lt_fib_even_div`,
  `Papers.arxiv_2302_04640.fib_odd_div_lt_goldenRatio_sq`,
  `Papers.arxiv_2302_04640.mem_goodSet_of_not_mem_badSet1_of_not_mem_badSet2`:
  exact Binet discrepancy identity `F_{k+2} - φ^2 F_k = ψ^k`, sharp ratio bounds around `φ^2`, and
  sufficiency `n ∉ badSet1 → n ∉ badSet2 → n ∈ goodSet` for all `n ≥ 2`.

## Source correspondence

Corresponds to Section 2 of `arXiv:2302.04640v1` (`mprop6.tex`,
lines 128–293):
- Lines 144–151 (Currie and Saari [Cor. 4]) —
  `Papers.arxiv_2302_04640.minimalPeriod_fibPrefix_eq_fib`,
  `Papers.arxiv_2302_04640.exists_minimalPeriod_fibPrefix_eq_fib`.
- Lines 153–240 (sufficiency direction of `G = M_{α^2}`) —
  `Papers.arxiv_2302_04640.mem_goodSet_of_not_mem_badSet1_of_not_mem_badSet2`.
- Lines 250–270 (Lemma 1, , `eval check1`) —
  `Papers.arxiv_2302_04640.hasPeriod_and_hasPeriodicSuffix_of_badSet1`,
  `Papers.arxiv_2302_04640.hasPeriodicSuffix_and_of_badSet1`,
  `Papers.arxiv_2302_04640.hasPeriod_or_hasPeriodicSuffix_of_badSet1`.
- Lines 272–290 (Lemma 2, , `eval check2a`, `eval check2b`) —
  `Papers.arxiv_2302_04640.hasPeriod_of_badSet2`,
  `Papers.arxiv_2302_04640.hasPeriodicSuffix_self_of_badSet2`,
  `Papers.arxiv_2302_04640.hasPeriodicSuffix_of_badSet2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_04640

section PrefixPeriods

private lemma one_le_fib_of_one_le {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Nat.fib n :=
  Nat.fib_pos.mpr hn

private lemma two_le_fib_of_three_le {n : ℕ} (hn : 3 ≤ n) : 2 ≤ Nat.fib n :=
  Nat.fib_mono hn

private lemma three_le_fib_of_four_le {n : ℕ} (hn : 4 ≤ n) : 3 ≤ Nat.fib n :=
  Nat.fib_mono hn

private lemma fib_eq_add_sub {n : ℕ} (hn : 2 ≤ n) :
    Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + k - 2 = k by omega, show 2 + k - 1 = k + 1 by omega,
    show 2 + k = k + 2 by omega, Nat.fib_add_two]

private lemma take_length_add {α : Type*} (l₁ l₂ : List α) (m : ℕ) :
    (l₁ ++ l₂).take (l₁.length + m) = l₁ ++ l₂.take m := by
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private lemma take_append_of_eq_add {α : Type*} (l₁ l₂ : List α) {n m : ℕ}
    (h : n = l₁.length + m) : (l₁ ++ l₂).take n = l₁ ++ l₂.take m := by
  rw [h, take_length_add]

private lemma getElem_eq_of_list_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {idx : ℕ}
    (h1 : idx < l₁.length) (h2 : idx < l₂.length) : l₁[idx]'h1 = l₂[idx]'h2 := by
  subst h; rfl

/-- For `i ≥ 4`, the prefix `fibPrefix (F_i - 2)` of length `F_i - 2` decomposes as
`X_{i-2} ++ fibPrefix (F_{i-1} - 2)`. -/
theorem fibPrefix_sub_two_eq_append {i : ℕ} (hi : 4 ≤ i) :
    fibPrefix (Nat.fib i - 2) = fibWordSeq (i - 2) ++ fibPrefix (Nat.fib (i - 1) - 2) := by
  set k := i - 2
  have hk : 2 ≤ k := by omega
  have hi1_eq : i - 1 = k + 1 := by omega
  have hi_eq : i = k + 2 := by omega
  rw [hi1_eq, hi_eq]
  have hrec : fibWordSeq (k + 2) = fibWordSeq (k + 1) ++ fibWordSeq k := by
    simpa using fibWordSeq_sub_add_sub (n := k + 2) (by omega)
  have hfib_k1 : 2 ≤ Nat.fib (k + 1) := two_le_fib_of_three_le (by omega)
  have hfib_add : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  rw [fibPrefix_eq_take_fibWordSeq (n := k + 2) (by omega) (Nat.sub_le _ _), hrec,
    take_fibWordSeq_append_comm hk,
    take_append_of_eq_add _ _ (m := Nat.fib (k + 1) - 2) (by rw [length_fibWordSeq]; omega),
    ← fibPrefix_eq_take_fibWordSeq (by omega) (Nat.sub_le _ _)]

/-- For `i ≥ 4`, `fibPrefix (F_i - 2)` has period `F_{i-2}`. -/
theorem hasPeriod_fibPrefix_sub_two {i : ℕ} (hi : 4 ≤ i) :
    List.HasBoundedPeriod (fibPrefix (Nat.fib i - 2)) (Nat.fib (i - 2)) := by
  have hfib_i2 : 1 ≤ Nat.fib (i - 2) := one_le_fib_of_one_le (by omega)
  have hfib_i1 : 2 ≤ Nat.fib (i - 1) := two_le_fib_of_three_le (by omega)
  have hfib_i : Nat.fib i = Nat.fib (i - 2) + Nat.fib (i - 1) := fib_eq_add_sub (by omega)
  rw [List.hasBoundedPeriod_iff_take_eq_drop, length_fibPrefix]
  refine ⟨hfib_i2, by omega, ?_⟩
  rw [show Nat.fib i - 2 - Nat.fib (i - 2) = Nat.fib (i - 1) - 2 by omega,
    fibPrefix_take, Nat.min_eq_left (by omega)]
  conv_rhs => rw [fibPrefix_sub_two_eq_append hi]
  rw [← length_fibWordSeq (i - 2), List.drop_left]

/-- For `i ≥ 4` and `F_{i-2} ≤ n ≤ F_i - 2`, `fibPrefix n` has period `F_{i-2}`. -/
theorem hasPeriod_fibPrefix_of_le_sub_two {i n : ℕ} (hi : 4 ≤ i)
    (hlo : Nat.fib (i - 2) ≤ n) (hhi : n ≤ Nat.fib i - 2) :
    List.HasBoundedPeriod (fibPrefix n) (Nat.fib (i - 2)) := by
  have h := (hasPeriod_fibPrefix_sub_two hi).take hlo
  rwa [fibPrefix_take, Nat.min_eq_left hhi] at h

/-- For `k ≥ 3`, `fibPrefix (F_k - 1)` decomposes as `X_{k-1} ++ fibPrefix (F_{k-2} - 1)`. -/
theorem fibPrefix_sub_one_eq_append {k : ℕ} (hk : 3 ≤ k) :
    fibPrefix (Nat.fib k - 1) = fibWordSeq (k - 1) ++ fibPrefix (Nat.fib (k - 2) - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk4
  · decide
  · set m := k - 2
    have hm : 2 ≤ m := by omega
    rw [show k - 1 = m + 1 by omega, show k = m + 2 by omega]
    have hrec : fibWordSeq (m + 2) = fibWordSeq (m + 1) ++ fibWordSeq m := by
      simpa using fibWordSeq_sub_add_sub (n := m + 2) (by omega)
    have hfib_m : 1 ≤ Nat.fib m := one_le_fib_of_one_le (by omega)
    have hfib_add : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    rw [fibPrefix_eq_take_fibWordSeq (n := m + 2) (by omega) (Nat.sub_le _ _), hrec,
      take_append_of_eq_add _ _ (m := Nat.fib m - 1) (by rw [length_fibWordSeq]; omega),
      ← fibPrefix_eq_take_fibWordSeq hm (Nat.sub_le _ _)]

/-- For `k ≥ 3`, `fibPrefix (F_k - 1)` has no period strictly smaller than `F_{k-1}`. -/
theorem not_hasPeriod_fibPrefix_sub_one_of_lt {k p : ℕ} (hk : 3 ≤ k)
    (hp : p < Nat.fib (k - 1)) :
    ¬ List.HasBoundedPeriod (fibPrefix (Nat.fib k - 1)) p := by
  induction k using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    rcases (show k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with rfl | rfl | hk5
    · intro hper; have := hper.pos; change p < 1 at hp; omega
    · intro hper; have := hper.pos; change p < 2 at hp
      have hp1 : p = 1 := by omega
      subst hp1; revert hper; decide
    · intro hper
      set m := k - 2 with hm_def
      have hm3 : 3 ≤ m := by omega
      have hk1_eq : k - 1 = m + 1 := by omega
      have hk_eq : k = m + 2 := by omega
      rw [hk_eq] at hper
      rw [hk1_eq] at hp
      have hfib_m : 2 ≤ Nat.fib m := two_le_fib_of_three_le hm3
      have hfib_m1 : 3 ≤ Nat.fib (m + 1) := three_le_fib_of_four_le (by omega)
      have hfib_add : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
      rcases lt_trichotomy p (Nat.fib m) with hlt | rfl | hgt
      · have htake := hper.take (m := Nat.fib (m + 1) - 1) (by omega)
        rw [fibPrefix_take, Nat.min_eq_left (by omega)] at htake
        exact ih (m + 1) (by omega) (by omega) (by simpa using hlt) htake
      · have hidx_lt :
            (Nat.fib (m + 1) - 2) + Nat.fib m < (fibPrefix (Nat.fib (m + 2) - 1)).length := by
          rw [length_fibPrefix]; omega
        have hget := hper.getElem_eq_add (i := Nat.fib (m + 1) - 2) hidx_lt
        have hrec : fibWordSeq (m + 2) = fibWordSeq (m + 1) ++ fibWordSeq m := by
          simpa using fibWordSeq_sub_add_sub (n := m + 2) (by omega)
        have hpref : fibPrefix (Nat.fib (m + 2) - 1) =
            (fibWordSeq (m + 1) ++ fibWordSeq m).take (Nat.fib (m + 2) - 1) := by
          rw [← hrec, fibPrefix_eq_take_fibWordSeq (by omega) (Nat.sub_le _ _)]
        have hlen1 : (fibWordSeq (m + 1) ++ fibWordSeq m).length = Nat.fib (m + 2) := by
          rw [List.length_append, length_fibWordSeq, length_fibWordSeq]; omega
        have hlen2 : (fibWordSeq m ++ fibWordSeq (m + 1)).length = Nat.fib (m + 2) := by
          rw [List.length_append, length_fibWordSeq, length_fibWordSeq]; omega
        have hL : (fibPrefix (Nat.fib (m + 2) - 1))[Nat.fib (m + 1) - 2]'(by
            rw [length_fibPrefix]; omega) =
          (fibWordSeq m ++ fibWordSeq (m + 1))[Nat.fib (m + 2) - 2]'(by rw [hlen2]; omega) := by
          have h1 : (fibPrefix (Nat.fib (m + 2) - 1))[Nat.fib (m + 1) - 2]'(by
              rw [length_fibPrefix]; omega) =
            (fibWordSeq (m + 1) ++ fibWordSeq m)[Nat.fib (m + 1) - 2]'(by rw [hlen1]; omega) :=
            (getElem_eq_of_list_eq hpref _ (by
              rw [List.length_take, hlen1]; omega)).trans List.getElem_take
          rw [h1, List.getElem_append_left (by rw [length_fibWordSeq]; omega),
            List.getElem_append_right (by rw [length_fibWordSeq]; omega)]
          congr 1; rw [length_fibWordSeq]; omega
        have hR : (fibPrefix (Nat.fib (m + 2) - 1))[(Nat.fib (m + 1) - 2) + Nat.fib m]'hidx_lt =
          (fibWordSeq (m + 1) ++ fibWordSeq m)[Nat.fib (m + 2) - 2]'(by rw [hlen1]; omega) := by
          refine (getElem_eq_of_list_eq hpref _ (by
            rw [List.length_take, hlen1]; omega)).trans ?_
          rw [List.getElem_take]; congr 1; omega
        rw [hL, hR] at hget
        exact getElem_fibWordSeq_append_sub_two_ne (k := m) (by omega) hget.symm
      · have hfib_m_split : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) :=
          fib_eq_add_sub (by omega)
        have hfib_m1_split : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
          simpa [show m + 1 - 2 = m - 1 by omega] using fib_eq_add_sub (n := m + 1) (by omega)
        have hfib_m3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
        have hq :
            List.HasBoundedPeriod (fibPrefix (Nat.fib (m + 2) - 1)) (Nat.fib (m + 1)) := by
          have h := hasPeriod_fibPrefix_of_le_sub_two (i := m + 3)
            (n := Nat.fib (m + 2) - 1) (by omega)
            (by simpa [show m + 3 - 2 = m + 1 by omega] using
              (by omega : Nat.fib (m + 1) ≤ Nat.fib (m + 2) - 1)) (by omega)
          simpa [show m + 3 - 2 = m + 1 by omega] using h
        have hsub_per := hasPeriod_take_of_hasPeriod_lt hper hq hp
          (by rw [length_fibPrefix]; omega)
        rw [length_fibPrefix, fibPrefix_take, Nat.min_eq_left (Nat.sub_le _ _)] at hsub_per
        have htake := hsub_per.take (m := Nat.fib m - 1) (by omega)
        rw [fibPrefix_take, Nat.min_eq_left (by omega)] at htake
        exact ih m (by omega) hm3 (by omega) htake

private lemma exists_fib_sub_one_le_and_le_fib_succ_sub_two {n : ℕ} (hn : 1 ≤ n) :
    ∃ k ≥ 3, Nat.fib k - 1 ≤ n ∧ n ≤ Nat.fib (k + 1) - 2 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨3, le_rfl, by decide, by decide⟩
  | succ n hn ih =>
    rcases ih with ⟨k, hk, hlo, hhi⟩
    by_cases hlt : n + 1 ≤ Nat.fib (k + 1) - 2
    · exact ⟨k, hk, by omega, hlt⟩
    · have hfib_k : 2 ≤ Nat.fib k := two_le_fib_of_three_le hk
      have hfib_add : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      refine ⟨k + 1, by omega, by omega, ?_⟩
      rw [show k + 1 + 1 = k + 2 from rfl]; omega

/-- Currie–Saari characterization of minimal prefix periods (interval form): for `k ≥ 3` and
`F_k - 1 ≤ n ≤ F_{k+1} - 2`, the minimal period of `fibPrefix n` is `F_{k-1}`. -/
theorem minimalPeriod_fibPrefix_eq_fib {k n : ℕ} (hk : 3 ≤ k)
    (hlo : Nat.fib k - 1 ≤ n) (hhi : n ≤ Nat.fib (k + 1) - 2) :
    (fibPrefix n).minimalPeriod = Nat.fib (k - 1) := by
  have hfib_k2 : 1 ≤ Nat.fib (k - 2) := one_le_fib_of_one_le (by omega)
  have hfib_k : Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := fib_eq_add_sub (by omega)
  have hper : List.HasBoundedPeriod (fibPrefix n) (Nat.fib (k - 1)) := by
    have h := hasPeriod_fibPrefix_of_le_sub_two (i := k + 1) (n := n) (by omega)
      (by simpa [show k + 1 - 2 = k - 1 by omega] using (by omega : Nat.fib (k - 1) ≤ n)) hhi
    simpa [show k + 1 - 2 = k - 1 by omega] using h
  have hle : (fibPrefix n).minimalPeriod ≤ Nat.fib (k - 1) := List.minimalPeriod_le hper
  by_contra hne
  have hlt : (fibPrefix n).minimalPeriod < Nat.fib (k - 1) := lt_of_le_of_ne hle hne
  have hmin_per : List.HasBoundedPeriod (fibPrefix n) (fibPrefix n).minimalPeriod :=
    List.hasBoundedPeriod_minimalPeriod ⟨Nat.fib (k - 1), hper⟩
  have htake := hmin_per.take (m := Nat.fib k - 1) (by omega)
  rw [fibPrefix_take, Nat.min_eq_left hlo] at htake
  exact not_hasPeriod_fibPrefix_sub_one_of_lt hk hlt htake

/-- Currie–Saari characterization of minimal prefix periods: every nonempty prefix `fibPrefix n`
(`n ≥ 1`) of the Fibonacci word has minimal period equal to `F_k` for some `k ≥ 2`. -/
theorem exists_minimalPeriod_fibPrefix_eq_fib {n : ℕ} (hn : 1 ≤ n) :
    ∃ k ≥ 2, (fibPrefix n).minimalPeriod = Nat.fib k := by
  obtain ⟨k, hk, hlo, hhi⟩ := exists_fib_sub_one_le_and_le_fib_succ_sub_two hn
  exact ⟨k - 1, by omega, minimalPeriod_fibPrefix_eq_fib hk hlo hhi⟩

end PrefixPeriods

section BadSetLemmas

private lemma hasPeriodicSuffix_of_isSuffix {n p : ℕ} {s : List Bool}
    (hs : s <:+ fibPrefix n) (hper : List.HasBoundedPeriod s p) :
    HasPeriodicSuffix n s.length p := by
  rcases hs with ⟨l, hl⟩
  have hlen := congrArg List.length hl
  simp only [List.length_append, length_fibPrefix] at hlen
  rw [hasPeriodicSuffix_iff]
  refine ⟨by omega, ?_⟩
  rw [← hl, show n - s.length = l.length by omega, List.drop_left]
  exact hper

/-- For `j ≥ 3`, the word `X_{j-2} ++ fibPrefix (F_{j-1} - 1)` of length `F_j - 1` has period
`F_{j-2}`. -/
theorem hasPeriod_fibWordSeq_append_fibPrefix_sub_one {j : ℕ} (hj : 3 ≤ j) :
    List.HasBoundedPeriod (fibWordSeq (j - 2) ++ fibPrefix (Nat.fib (j - 1) - 1))
      (Nat.fib (j - 2)) := by
  rcases eq_or_lt_of_le hj with rfl | hj4
  · decide
  · set k := j - 2
    have hk : 2 ≤ k := by omega
    rw [show j - 1 = k + 1 by omega]
    have hfib_k : 1 ≤ Nat.fib k := one_le_fib_of_one_le (by omega)
    have hfib_k1 : 2 ≤ Nat.fib (k + 1) := two_le_fib_of_three_le (by omega)
    have hfib_add : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    rw [List.hasBoundedPeriod_iff_take_eq_drop]
    have hlen :
        (fibWordSeq k ++ fibPrefix (Nat.fib (k + 1) - 1)).length = Nat.fib (k + 2) - 1 := by
      rw [List.length_append, length_fibWordSeq, length_fibPrefix]; omega
    rw [hlen]
    refine ⟨hfib_k, by omega, ?_⟩
    rw [← length_fibWordSeq k, List.drop_left, length_fibWordSeq,
      show Nat.fib (k + 2) - 1 - Nat.fib k = Nat.fib (k + 1) - 1 by omega]
    have hpref1 : fibPrefix (Nat.fib (k + 1) - 1) =
        (fibWordSeq (k + 1)).take (Nat.fib (k + 1) - 1) :=
      fibPrefix_eq_take_fibWordSeq (by omega) (Nat.sub_le _ _)
    have hjoin :
        fibWordSeq k ++ fibPrefix (Nat.fib (k + 1) - 1) =
          (fibWordSeq k ++ fibWordSeq (k + 1)).take (Nat.fib (k + 2) - 1) := by
      rw [hpref1, ← take_length_add, length_fibWordSeq]; congr 1; omega
    rw [hjoin, List.take_take, Nat.min_eq_left (by omega)]
    have hcomm := congrArg (List.take (Nat.fib (k + 1) - 1)) (take_fibWordSeq_append_comm hk).symm
    simp only [List.take_take,
      Nat.min_eq_left (by omega : Nat.fib (k + 1) - 1 ≤ Nat.fib (k + 2) - 2)] at hcomm
    rw [hcomm, List.take_append_of_le_length (by rw [length_fibWordSeq]; omega), ← hpref1]

/-- For `i ≥ 5` and `3 ≤ j ≤ i - 2`, `X_{j-2} ++ fibPrefix (F_{j-1} - 1)` is a suffix of
`fibPrefix (F_i - F_j - 1)`. -/
theorem fibWordSeq_append_fibPrefix_sub_one_isSuffix {i j : ℕ}
    (hi : 5 ≤ i) (hj3 : 3 ≤ j) (hji : j ≤ i - 2) :
    fibWordSeq (j - 2) ++ fibPrefix (Nat.fib (j - 1) - 1) <:+
      fibPrefix (Nat.fib i - Nat.fib j - 1) := by
  set d := Nat.fib j + 1 with hd_def
  have hfib_j : 2 ≤ Nat.fib j := two_le_fib_of_three_le hj3
  have hfib_j1 : 1 ≤ Nat.fib (j - 1) := one_le_fib_of_one_le (by omega)
  have hfib_add1 : Nat.fib (j + 1) = Nat.fib (j - 1) + Nat.fib j := by
    simpa [show j + 1 - 2 = j - 1 by omega] using fib_eq_add_sub (n := j + 1) (by omega)
  have hfib_add2 : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
  have hsuff1 : fibPrefix (Nat.fib (j + 2) - d) <:+ fibPrefix (Nat.fib i - d) :=
    fibPrefix_sub_isSuffix (i := i) (k := j + 2) (d := d) (by omega) (by omega)
      (by omega) (by omega)
  have hdecomp :
      fibPrefix (Nat.fib (j + 2) - d) =
        fibWordSeq (j - 1) ++ (fibWordSeq (j - 2) ++ fibPrefix (Nat.fib (j - 1) - 1)) := by
    have h1 := fibPrefix_sub_eq_append (i := j + 2) (d := d) (by omega) (by omega)
      (by simpa [show j + 2 - 1 = j + 1 by omega] using (by omega : d ≤ Nat.fib (j + 1)))
    simp only [show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega] at h1
    rw [h1, fibWordSeq_sub_add_sub hj3, List.append_assoc,
      show Nat.fib (j + 1) - d = Nat.fib (j - 1) - 1 by omega]
  have hsuff2 :
      fibWordSeq (j - 2) ++ fibPrefix (Nat.fib (j - 1) - 1) <:+
        fibPrefix (Nat.fib (j + 2) - d) := by
    rw [hdecomp]; exact List.suffix_append _ _
  simpa [d, Nat.sub_sub] using hsuff2.trans hsuff1

/-- For `i ≥ 5`, `3 ≤ j ≤ i - 2`, and `n = F_i - F_j - 1`, `fibPrefix n` both has period `F_{i-2}`
and has a suffix of length `F_j - 1` with period `F_{j-2}`. -/
theorem hasPeriod_and_hasPeriodicSuffix_of_badSet1 {i j n : ℕ}
    (hi : 5 ≤ i) (hj3 : 3 ≤ j) (hji : j ≤ i - 2) (hn : n = Nat.fib i - Nat.fib j - 1) :
    List.HasBoundedPeriod (fibPrefix n) (Nat.fib (i - 2)) ∧
      HasPeriodicSuffix n (Nat.fib j - 1) (Nat.fib (j - 2)) := by
  subst hn
  have hfib_j : 2 ≤ Nat.fib j := two_le_fib_of_three_le hj3
  have hfib_le : Nat.fib j ≤ Nat.fib (i - 2) := Nat.fib_mono hji
  have hfib_i3 : 1 ≤ Nat.fib (i - 3) := one_le_fib_of_one_le (by omega)
  have hfib_i1 : Nat.fib (i - 1) = Nat.fib (i - 3) + Nat.fib (i - 2) := by
    simpa [show i - 1 - 2 = i - 3 by omega, show i - 1 - 1 = i - 2 by omega] using
      fib_eq_add_sub (n := i - 1) (by omega)
  have hfib_i : Nat.fib i = Nat.fib (i - 2) + Nat.fib (i - 1) := fib_eq_add_sub (by omega)
  have hper1 :
      List.HasBoundedPeriod (fibPrefix (Nat.fib i - Nat.fib j - 1)) (Nat.fib (i - 2)) :=
    hasPeriod_fibPrefix_of_le_sub_two (i := i) (by omega) (by omega) (by omega)
  have hsuff := hasPeriodicSuffix_of_isSuffix
    (fibWordSeq_append_fibPrefix_sub_one_isSuffix hi hj3 hji)
    (hasPeriod_fibWordSeq_append_fibPrefix_sub_one hj3)
  have hlen :
      (fibWordSeq (j - 2) ++ fibPrefix (Nat.fib (j - 1) - 1)).length = Nat.fib j - 1 := by
    have hfib_j1 : 1 ≤ Nat.fib (j - 1) := one_le_fib_of_one_le (by omega)
    have hfib_j_add : Nat.fib j = Nat.fib (j - 2) + Nat.fib (j - 1) := fib_eq_add_sub (by omega)
    rw [List.length_append, length_fibWordSeq, length_fibPrefix]; omega
  rw [hlen] at hsuff
  exact ⟨hper1, hsuff⟩

/-- Periodic-suffix conjunction for `badSet1`: for `i ≥ 5`, `3 ≤ j ≤ i - 2`, and
`n = F_i - F_j - 1`, both `HasPeriodicSuffix n n (Nat.fib (i - 2))` and
`HasPeriodicSuffix n (Nat.fib j - 1) (Nat.fib (j - 2))` hold. -/
theorem hasPeriodicSuffix_and_of_badSet1 {i j n : ℕ}
    (hi : 5 ≤ i) (hj3 : 3 ≤ j) (hji : j ≤ i - 2) (hn : n = Nat.fib i - Nat.fib j - 1) :
    HasPeriodicSuffix n n (Nat.fib (i - 2)) ∧
      HasPeriodicSuffix n (Nat.fib j - 1) (Nat.fib (j - 2)) := by
  obtain ⟨hper, hsuff⟩ := hasPeriod_and_hasPeriodicSuffix_of_badSet1 hi hj3 hji hn
  refine ⟨hasPeriodicSuffix_iff.mpr ⟨le_rfl, ?_⟩, hsuff⟩
  simpa only [Nat.sub_self, List.drop_zero] using hper

/-- For `i ≥ 5`, `3 ≤ j ≤ i - 2`, and `n = F_i - F_j - 1`, `fibPrefix n` either has period
`F_{i-2}` or has a suffix of length `F_j - 1` and period `F_{j-2}`. -/
theorem hasPeriod_or_hasPeriodicSuffix_of_badSet1 {i j n : ℕ}
    (hi : 5 ≤ i) (hj3 : 3 ≤ j) (hji : j ≤ i - 2) (hn : n = Nat.fib i - Nat.fib j - 1) :
    List.HasBoundedPeriod (fibPrefix n) (Nat.fib (i - 2)) ∨
      HasPeriodicSuffix n (Nat.fib j - 1) (Nat.fib (j - 2)) :=
  Or.inl (hasPeriod_and_hasPeriodicSuffix_of_badSet1 hi hj3 hji hn).1

/-- For `k ≥ 3`, `X_k ++ X_{k+1}` (of length `F_{k+2}`) has period `F_k`. -/
theorem hasPeriod_fibWordSeq_append_succ {k : ℕ} (hk : 3 ≤ k) :
    List.HasBoundedPeriod (fibWordSeq k ++ fibWordSeq (k + 1)) (Nat.fib k) := by
  have hfib_k : 2 ≤ Nat.fib k := two_le_fib_of_three_le hk
  have hfib_add1 : Nat.fib (k + 1) = Nat.fib (k - 1) + Nat.fib k := by
    simpa [show k + 1 - 2 = k - 1 by omega] using fib_eq_add_sub (n := k + 1) (by omega)
  have hfib_add2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  rw [List.hasBoundedPeriod_iff_take_eq_drop]
  have hlen : (fibWordSeq k ++ fibWordSeq (k + 1)).length = Nat.fib (k + 2) := by
    rw [List.length_append, length_fibWordSeq, length_fibWordSeq]; omega
  rw [hlen]
  refine ⟨by omega, by omega, ?_⟩
  rw [← length_fibWordSeq k, List.drop_left, length_fibWordSeq,
    take_append_of_eq_add _ _ (m := Nat.fib (k - 1)) (by rw [length_fibWordSeq]; omega)]
  rcases fibWordSeq_prefix_of_le (m := k - 1) (n := k + 1) (by omega) (by omega) with ⟨t, ht⟩
  have htake : (fibWordSeq (k + 1)).take (Nat.fib (k - 1)) = fibWordSeq (k - 1) := by
    rw [← ht, ← length_fibWordSeq (k - 1), List.take_left]
  rw [htake]
  simpa [show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega] using
    (fibWordSeq_sub_add_sub (n := k + 1) (by omega)).symm

/-- For `m ≥ 4` and `m + 2 ≤ i`, `X_{m-2} ++ X_{m-1}` (of length `F_m`) is a suffix of
`fibPrefix (F_i - F_m)`. -/
theorem fibWordSeq_append_succ_isSuffix {i m : ℕ} (hm : 4 ≤ m) (hmi : m + 2 ≤ i) :
    fibWordSeq (m - 2) ++ fibWordSeq (m - 1) <:+ fibPrefix (Nat.fib i - Nat.fib m) := by
  set d := Nat.fib m with hd_def
  have hfib_m : 3 ≤ d := three_le_fib_of_four_le hm
  have hfib_m1 : Nat.fib (m + 1) = Nat.fib (m - 1) + d := by
    simpa [d, show m + 1 - 2 = m - 1 by omega] using fib_eq_add_sub (n := m + 1) (by omega)
  have hfib_m2 : Nat.fib (m + 2) = d + Nat.fib (m + 1) := Nat.fib_add_two
  have hsuff1 : fibPrefix (Nat.fib (m + 2) - d) <:+ fibPrefix (Nat.fib i - d) :=
    fibPrefix_sub_isSuffix (i := i) (k := m + 2) (d := d) (by omega) hmi (by omega) (by omega)
  have hdecomp1 :
      fibPrefix (Nat.fib (m + 2) - d) = fibWordSeq m ++ fibPrefix (Nat.fib (m + 1) - d) := by
    simpa [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega] using
      fibPrefix_sub_eq_append (i := m + 2) (d := d) (by omega) (by omega)
        (by simpa [show m + 2 - 1 = m + 1 by omega] using (by omega : d ≤ Nat.fib (m + 1)))
  have hdecomp2 : fibPrefix (Nat.fib (m + 1) - d) = fibWordSeq (m - 1) := by
    have h := fibPrefix_sub_eq_append (i := m + 1) (d := d) (by omega) (by omega) (by simp [d])
    simp only [show m + 1 - 2 = m - 1 by omega, show m + 1 - 1 = m by omega, d, Nat.sub_self] at h
    have h0 : fibPrefix 0 = [] := rfl
    rw [h, h0, List.append_nil]
  have hsuff2 :
      fibWordSeq (m - 2) ++ fibWordSeq (m - 1) <:+ fibPrefix (Nat.fib (m + 2) - d) := by
    rw [hdecomp1, hdecomp2, fibWordSeq_sub_add_sub (n := m) (by omega), List.append_assoc]
    exact List.suffix_append _ _
  exact hsuff2.trans hsuff1

/-- For `m ≥ 5` and `m + 2 ≤ i`, `fibPrefix (F_i - F_m)` has a suffix of length `F_m` with period
`F_{m-2}`. -/
theorem hasPeriodicSuffix_fib_sub_fib {i m : ℕ} (hm : 5 ≤ m) (hmi : m + 2 ≤ i) :
    HasPeriodicSuffix (Nat.fib i - Nat.fib m) (Nat.fib m) (Nat.fib (m - 2)) := by
  have hsuff := fibWordSeq_append_succ_isSuffix (i := i) (m := m) (by omega) hmi
  have hper :
      List.HasBoundedPeriod (fibWordSeq (m - 2) ++ fibWordSeq (m - 1)) (Nat.fib (m - 2)) := by
    simpa [show m - 2 + 1 = m - 1 by omega] using
      hasPeriod_fibWordSeq_append_succ (k := m - 2) (by omega)
  have hps := hasPeriodicSuffix_of_isSuffix hsuff hper
  have hlen : (fibWordSeq (m - 2) ++ fibWordSeq (m - 1)).length = Nat.fib m := by
    rw [List.length_append, length_fibWordSeq, length_fibWordSeq, ← fib_eq_add_sub (by omega)]
  rwa [hlen] at hps

/-- For `i ≥ 5`, `1 ≤ j ≤ (i - 3) / 2`, and `n = F_i - F_{2j+1}`, `fibPrefix n` has period
`F_{i-2}`. -/
theorem hasPeriod_of_badSet2 {i j n : ℕ}
    (hi : 5 ≤ i) (hj1 : 1 ≤ j) (hji : j ≤ (i - 3) / 2) (hn : n = Nat.fib i - Nat.fib (2 * j + 1)) :
    List.HasBoundedPeriod (fibPrefix n) (Nat.fib (i - 2)) := by
  subst hn
  have h2j : 2 * j + 1 ≤ i - 2 := by omega
  have hfib_lo : 2 ≤ Nat.fib (2 * j + 1) := two_le_fib_of_three_le (by omega)
  have hfib_le : Nat.fib (2 * j + 1) ≤ Nat.fib (i - 2) := Nat.fib_mono h2j
  have hfib_i3 : 1 ≤ Nat.fib (i - 3) := one_le_fib_of_one_le (by omega)
  have hfib_i1 : Nat.fib (i - 1) = Nat.fib (i - 3) + Nat.fib (i - 2) := by
    simpa [show i - 1 - 2 = i - 3 by omega, show i - 1 - 1 = i - 2 by omega] using
      fib_eq_add_sub (n := i - 1) (by omega)
  have hfib_i : Nat.fib i = Nat.fib (i - 2) + Nat.fib (i - 1) := fib_eq_add_sub (by omega)
  exact hasPeriod_fibPrefix_of_le_sub_two (i := i) (by omega) (by omega) (by omega)

/-- Full-prefix periodic-suffix form for `badSet2`: for `i ≥ 5`, `1 ≤ j ≤ (i - 3) / 2`, and
`n = F_i - F_{2j+1}`, `HasPeriodicSuffix n n (Nat.fib (i - 2))` holds. -/
theorem hasPeriodicSuffix_self_of_badSet2 {i j n : ℕ}
    (hi : 5 ≤ i) (hj1 : 1 ≤ j) (hji : j ≤ (i - 3) / 2) (hn : n = Nat.fib i - Nat.fib (2 * j + 1)) :
    HasPeriodicSuffix n n (Nat.fib (i - 2)) := by
  rw [hasPeriodicSuffix_iff]
  refine ⟨le_rfl, ?_⟩
  simpa only [Nat.sub_self, List.drop_zero] using hasPeriod_of_badSet2 hi hj1 hji hn

/-- For `i ≥ 5`, `2 ≤ j ≤ (i - 3) / 2`, and `n = F_i - F_{2j+1}`, `fibPrefix n` has a suffix of
length `F_{2j+1}` and period `F_{2j-1}`. -/
theorem hasPeriodicSuffix_of_badSet2 {i j n : ℕ}
    (hi : 5 ≤ i) (hj2 : 2 ≤ j) (hji : j ≤ (i - 3) / 2) (hn : n = Nat.fib i - Nat.fib (2 * j + 1)) :
    HasPeriodicSuffix n (Nat.fib (2 * j + 1)) (Nat.fib (2 * j - 1)) := by
  subst hn
  have h := hasPeriodicSuffix_fib_sub_fib (i := i) (m := 2 * j + 1) (by omega) (by omega)
  simpa [show 2 * j + 1 - 2 = 2 * j - 1 by omega] using h

end BadSetLemmas

section GoodSetSufficiency

/-- Exact Binet discrepancy identity `F_{k+2} - φ^2 * F_k = ψ^k` for all `k : ℕ`, where
`φ = Real.goldenRatio` and `ψ = Real.goldenConj`. -/
theorem fib_add_two_sub_goldenRatio_sq_mul_fib (k : ℕ) :
    (Nat.fib (k + 2) : ℝ) - Real.goldenRatio ^ 2 * (Nat.fib k : ℝ) = Real.goldenConj ^ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => norm_num
    | 1 =>
      have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
      have hsum : Real.goldenRatio + Real.goldenConj = 1 := Real.goldenRatio_add_goldenConj
      norm_num [Nat.fib_add_two]; linarith
    | m + 2 =>
      have h1 := ih m (by omega)
      have h2 := ih (m + 1) (by omega)
      have hfib1 : (Nat.fib (m + 2) : ℝ) = (Nat.fib m : ℝ) + (Nat.fib (m + 1) : ℝ) := by
        exact_mod_cast Nat.fib_add_two (n := m)
      have hfib2 : (Nat.fib (m + 4) : ℝ) = (Nat.fib (m + 2) : ℝ) + (Nat.fib (m + 3) : ℝ) := by
        exact_mod_cast Nat.fib_add_two (n := m + 2)
      have hsq : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
      calc
        (Nat.fib (m + 2 + 2) : ℝ) - Real.goldenRatio ^ 2 * (Nat.fib (m + 2) : ℝ)
            = ((Nat.fib (m + 2) : ℝ) - Real.goldenRatio ^ 2 * (Nat.fib m : ℝ)) +
                ((Nat.fib (m + 1 + 2) : ℝ) - Real.goldenRatio ^ 2 * (Nat.fib (m + 1) : ℝ)) := by
              rw [show m + 2 + 2 = m + 4 from rfl, show m + 1 + 2 = m + 3 from rfl, hfib2, hfib1]
              ring
        _ = Real.goldenConj ^ m + Real.goldenConj ^ (m + 1) := by rw [h1, h2]
        _ = Real.goldenConj ^ m * (Real.goldenConj + 1) := by ring
        _ = Real.goldenConj ^ m * Real.goldenConj ^ 2 := by rw [hsq]
        _ = Real.goldenConj ^ (m + 2) := by ring

private lemma abs_goldenConj_pow_lt_one {k : ℕ} (hk : 1 ≤ k) :
    |Real.goldenConj ^ k| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg _)
    (abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, lt_trans Real.goldenConj_neg zero_lt_one⟩) (by omega)

/-- For every `k ≥ 1`, `(F_{k+2} - 1) / F_k < φ^2`. -/
theorem fib_add_two_sub_one_div_fib_lt_goldenRatio_sq {k : ℕ} (hk : 1 ≤ k) :
    ((Nat.fib (k + 2) : ℝ) - 1) / (Nat.fib k : ℝ) < Real.goldenRatio ^ 2 := by
  have hfk_pos : (0 : ℝ) < (Nat.fib k : ℝ) := Nat.cast_pos.mpr (one_le_fib_of_one_le hk)
  rw [div_lt_iff₀ hfk_pos]
  linarith [fib_add_two_sub_goldenRatio_sq_mul_fib k, (abs_lt.mp (abs_goldenConj_pow_lt_one hk)).2]

/-- For every `k ≥ 1`, `φ^2 < (F_{k+2} + 1) / F_k`. -/
theorem goldenRatio_sq_lt_fib_add_two_add_one_div_fib {k : ℕ} (hk : 1 ≤ k) :
    Real.goldenRatio ^ 2 < ((Nat.fib (k + 2) : ℝ) + 1) / (Nat.fib k : ℝ) := by
  have hfk_pos : (0 : ℝ) < (Nat.fib k : ℝ) := Nat.cast_pos.mpr (one_le_fib_of_one_le hk)
  rw [lt_div_iff₀ hfk_pos]
  linarith [fib_add_two_sub_goldenRatio_sq_mul_fib k, (abs_lt.mp (abs_goldenConj_pow_lt_one hk)).1]

/-- For every `m ≥ 1`, `φ^2 < F_{2m+2} / F_{2m}`. -/
theorem goldenRatio_sq_lt_fib_even_div {m : ℕ} (hm : 1 ≤ m) :
    Real.goldenRatio ^ 2 < (Nat.fib (2 * m + 2) : ℝ) / (Nat.fib (2 * m) : ℝ) := by
  have hfk_pos : (0 : ℝ) < (Nat.fib (2 * m) : ℝ) :=
    Nat.cast_pos.mpr (one_le_fib_of_one_le (by omega))
  rw [lt_div_iff₀ hfk_pos]
  have hpow_pos : 0 < Real.goldenConj ^ (2 * m) := by
    rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero Real.goldenConj_neg.ne) m
  linarith [fib_add_two_sub_goldenRatio_sq_mul_fib (2 * m)]

/-- For every `m : ℕ`, `F_{2m+3} / F_{2m+1} < φ^2`. -/
theorem fib_odd_div_lt_goldenRatio_sq (m : ℕ) :
    (Nat.fib (2 * m + 3) : ℝ) / (Nat.fib (2 * m + 1) : ℝ) < Real.goldenRatio ^ 2 := by
  have hfk_pos : (0 : ℝ) < (Nat.fib (2 * m + 1) : ℝ) :=
    Nat.cast_pos.mpr (one_le_fib_of_one_le (by omega))
  rw [div_lt_iff₀ hfk_pos]
  have hpow_neg : Real.goldenConj ^ (2 * m + 1) < 0 := by
    rw [pow_succ, pow_mul]
    exact mul_neg_of_pos_of_neg
      (pow_pos (sq_pos_of_ne_zero Real.goldenConj_neg.ne) m) Real.goldenConj_neg
  linarith [fib_add_two_sub_goldenRatio_sq_mul_fib (2 * m + 1)]

private lemma hasPeriod_take_append {α : Type*} {w : List α} {p : ℕ}
    (hw : List.HasBoundedPeriod w p) : List.HasBoundedPeriod (w.take p ++ w) p := by
  have hplen : (w.take p).length = p := by
    rw [List.length_take, Nat.min_eq_left hw.le_length]
  have hle : p ≤ w.length := hw.le_length
  rw [List.hasBoundedPeriod_iff_take_eq_drop]
  refine ⟨hw.pos, by rw [List.length_append, hplen]; omega, ?_⟩
  rw [List.drop_left' hplen, List.length_append,
    take_append_of_eq_add _ _ (m := w.length - p) (by omega),
    (List.hasBoundedPeriod_iff_take_eq_drop.mp hw).2.2, List.take_append_drop]

private lemma exists_fib_lt_and_le_fib {r d : ℕ}
    (hr : 3 ≤ r) (hd2 : 2 ≤ d) (hd : d ≤ Nat.fib r) :
    ∃ m, 3 ≤ m ∧ m ≤ r ∧ Nat.fib (m - 1) < d ∧ d ≤ Nat.fib m := by
  induction r, hr using Nat.le_induction with
  | base =>
    change d ≤ 2 at hd
    exact ⟨3, le_rfl, le_rfl, by change 1 < d; omega, hd⟩
  | succ r hr ih =>
    by_cases hle : d ≤ Nat.fib r
    · obtain ⟨m, hm3, hmr, hlo, hhi⟩ := ih hle
      exact ⟨m, hm3, by omega, hlo, hhi⟩
    · exact ⟨r + 1, by omega, le_rfl, by simpa using Nat.lt_of_not_ge hle, hd⟩

private lemma exists_hasPeriodicSuffix_of_between_fib {i m d : ℕ}
    (hm : 6 ≤ m) (hmi : m + 2 ≤ i)
    (hd_lo : Nat.fib (m - 1) + 2 ≤ d) (hd_hi : d ≤ Nat.fib m - 1) :
    ∃ x ≥ Nat.fib m + 1, HasPeriodicSuffix (Nat.fib i - d) x (Nat.fib (m - 2)) := by
  set d' := d - Nat.fib (m - 1) with hd'_def
  have hfib_m : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := fib_eq_add_sub (by omega)
  have hfib_m1 : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
    simpa [show m + 1 - 2 = m - 1 by omega] using fib_eq_add_sub (n := m + 1) (by omega)
  have hfib_m2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  have hfib_m_sub2 : 3 ≤ Nat.fib (m - 2) := three_le_fib_of_four_le (by omega)
  have hfib_m_mono : Nat.fib (m - 2) ≤ Nat.fib (m - 1) := Nat.fib_mono (by omega)
  have hd'_lo : 2 ≤ d' := by omega
  have hd'_hi : d' + 1 ≤ Nat.fib (m - 2) := by omega
  have hlo_w : Nat.fib (m - 2) ≤ Nat.fib m - d' := by omega
  have hhi_w : Nat.fib m - d' ≤ Nat.fib m - 2 := by omega
  set w := fibPrefix (Nat.fib m - d')
  have hw_per : List.HasBoundedPeriod w (Nat.fib (m - 2)) :=
    hasPeriod_fibPrefix_of_le_sub_two (i := m) (by omega) hlo_w hhi_w
  have htake_w : w.take (Nat.fib (m - 2)) = fibWordSeq (m - 2) := by
    rw [show w.take (Nat.fib (m - 2)) =
        (fibPrefix (Nat.fib m - d')).take (Nat.fib (m - 2)) from rfl,
      fibPrefix_take, Nat.min_eq_left hlo_w,
      fibPrefix_fib_eq_fibWordSeq (by omega)]
  have hv_per : List.HasBoundedPeriod (fibWordSeq (m - 2) ++ w) (Nat.fib (m - 2)) := by
    rw [← htake_w]; exact hasPeriod_take_append hw_per
  have hsuff1 : fibPrefix (Nat.fib (m + 2) - d) <:+ fibPrefix (Nat.fib i - d) :=
    fibPrefix_sub_isSuffix (i := i) (k := m + 2) (d := d) (by omega) hmi (by omega) (by omega)
  have hdecomp :
      fibPrefix (Nat.fib (m + 2) - d) = fibWordSeq (m - 1) ++ (fibWordSeq (m - 2) ++ w) := by
    have h1 := fibPrefix_sub_eq_append (i := m + 2) (d := d) (by omega) (by omega)
      (by simpa [show m + 2 - 1 = m + 1 by omega] using (by omega : d ≤ Nat.fib (m + 1)))
    simp only [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega] at h1
    rw [h1, fibWordSeq_sub_add_sub (n := m) (by omega), List.append_assoc,
      show Nat.fib (m + 1) - d = Nat.fib m - d' by omega]
  have hsuff2 : fibWordSeq (m - 2) ++ w <:+ fibPrefix (Nat.fib i - d) := by
    refine (?_ : fibWordSeq (m - 2) ++ w <:+ fibPrefix (Nat.fib (m + 2) - d)).trans hsuff1
    rw [hdecomp]; exact List.suffix_append _ _
  have hps := hasPeriodicSuffix_of_isSuffix hsuff2 hv_per
  have hlen : (fibWordSeq (m - 2) ++ w).length = Nat.fib (m - 2) + (Nat.fib m - d') := by
    rw [List.length_append, length_fibWordSeq, length_fibPrefix]
  exact ⟨(fibWordSeq (m - 2) ++ w).length, by omega, hps⟩

/-- Sufficiency for `goodSet`: every `n ≥ 2` belonging to neither `badSet1` nor `badSet2`
belongs to `goodSet`. -/
theorem mem_goodSet_of_not_mem_badSet1_of_not_mem_badSet2 {n : ℕ}
    (hn : 2 ≤ n) (hb1 : n ∉ badSet1) (hb2 : n ∉ badSet2) :
    n ∈ goodSet := by
  obtain ⟨k, hk3, hlo, hhi⟩ := exists_fib_sub_one_le_and_le_fib_succ_sub_two (by omega : 1 ≤ n)
  have hk4 : 4 ≤ k := by
    by_contra hlt4
    have hk_eq : k = 3 := by omega
    subst hk_eq; change n ≤ 3 - 2 at hhi; omega
  set i := k + 1 with hi_def
  have hi5 : 5 ≤ i := by omega
  have hfib_i : Nat.fib i = Nat.fib (i - 2) + Nat.fib k := by
    simpa [i, show k + 1 - 2 = k - 1 by omega] using fib_eq_add_sub (n := k + 1) (by omega)
  by_cases heq : n = Nat.fib k - 1
  · exfalso; exact hb1 (mem_badSet1_iff.mpr ⟨i, hi5, i - 2, by omega, le_rfl, by omega⟩)
  have hnk : Nat.fib k ≤ n := by omega
  set d := Nat.fib i - n with hd_def
  have hn_eq : n = Nat.fib i - d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_le : d ≤ Nat.fib (i - 2) := by omega
  obtain ⟨m, hm3, hmi, hd_gt, hd_le_m⟩ :=
    exists_fib_lt_and_le_fib (r := i - 2) (d := d) (by omega) hd2 hd_le
  by_cases hd_eq_m : d = Nat.fib m
  · by_cases hodd : m % 2 = 1
    · exfalso
      set j := m / 2
      have hm_odd : m = 2 * j + 1 := by omega
      exact hb2 (mem_badSet2_iff.mpr
        ⟨i, hi5, j, by omega, by omega, by rw [hn_eq, hd_eq_m, hm_odd]⟩)
    · have hm4 : 4 ≤ m := by omega
      by_cases hm_eq4 : m = 4
      · exfalso
        have hd3 : d = Nat.fib 3 + 1 := by rw [hd_eq_m, hm_eq4]; decide
        exact hb1 (mem_badSet1_iff.mpr ⟨i, hi5, 3, le_rfl, by omega, by omega⟩)
      · have hm6 : 6 ≤ m := by omega
        set j := (m - 2) / 2
        have hm_even : m - 2 = 2 * j := by omega
        have hm_add : m = 2 * j + 2 := by omega
        rw [mem_goodSet_iff_exists_hasPeriodicSuffix]
        refine ⟨Nat.fib m, Nat.fib (m - 2), ?_, ?_⟩
        · rw [hn_eq, hd_eq_m]; exact hasPeriodicSuffix_fib_sub_fib (by omega) (by omega)
        · rw [hm_even, hm_add]; exact goldenRatio_sq_lt_fib_even_div (by omega)
  · by_cases hd_eq_m1 : d = Nat.fib (m - 1) + 1
    · exfalso
      have hm4 : 4 ≤ m := by
        by_contra hlt4
        have hm_eq3 : m = 3 := by omega
        subst hm_eq3; change d ≠ 2 at hd_eq_m; change d = 1 + 1 at hd_eq_m1; omega
      exact hb1 (mem_badSet1_iff.mpr ⟨i, hi5, m - 1, by omega, by omega, by omega⟩)
    · have hd_lo : Nat.fib (m - 1) + 2 ≤ d := by omega
      have hd_hi : d ≤ Nat.fib m - 1 := by omega
      have hfib_m : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := fib_eq_add_sub (by omega)
      have hfib_m2_ge3 : 3 ≤ Nat.fib (m - 2) := by omega
      have hm6 : 6 ≤ m := by
        by_contra hlt6
        have : Nat.fib (m - 2) ≤ Nat.fib 3 := Nat.fib_mono (by omega : m - 2 ≤ 3)
        change Nat.fib (m - 2) ≤ 2 at this; omega
      obtain ⟨x, hx_ge, hps⟩ :=
        exists_hasPeriodicSuffix_of_between_fib (i := i) hm6 (by omega) hd_lo hd_hi
      rw [← hn_eq] at hps
      rw [mem_goodSet_iff_exists_hasPeriodicSuffix]
      refine ⟨x, Nat.fib (m - 2), hps, ?_⟩
      have h1 := goldenRatio_sq_lt_fib_add_two_add_one_div_fib (k := m - 2) (by omega)
      rw [show m - 2 + 2 = m by omega] at h1
      have h2 :
          ((Nat.fib m : ℝ) + 1) / (Nat.fib (m - 2) : ℝ) ≤ (x : ℝ) / (Nat.fib (m - 2) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hx_ge) (Nat.cast_nonneg _)
      exact h1.trans_le h2

end GoodSetSufficiency

end Papers.arxiv_2302_04640
