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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2302_04640.Automaton
public import Papers.arxiv_2302_04640.Case2Bounds
public import Papers.arxiv_2302_04640.Case3Bounds
public import Papers.arxiv_2302_04640.GoodSet

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefixes of the Fibonacci Word: Automaton Bridge, Main Theorem, and Final Remarks

This module completes the formalization of Jeffrey Shallit, *Prefixes of the Fibonacci word*
(`arXiv:2302.04640v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). It connects the 12-state Fibonacci automaton to `goodSet`, establishes the main
quantitative lower bound `φ^2 - 3 n^{-1/2} ≤ e(n)` for all `n ≥ 1`, derives the quantitative and
cofiniteness corollaries for `M_{φ^2 - ε}`, and formalizes the rational-threshold Walnut
characterizations (`emmpq`, `has_suff`, `largest_index`) together with the boundary comparison at
attained rational exponents.

## Main declarations

- `Papers.arxiv_2302_04640.mem_goodSet_iff_two_le_and_not_mem_badSet`,
  `Papers.arxiv_2302_04640.goodDfaAccepts_iff_mem_goodSet`,
  `Papers.arxiv_2302_04640.goodDfaAccepts_zeckendorfToMsdFib_iff_mem_goodSet`,
  `Papers.arxiv_2302_04640.mem_goodDfa_accepts_iff`,
  `Papers.arxiv_2302_04640.zeckendorfToMsdFib_mem_goodDfa_accepts_iff`,
  `Papers.arxiv_2302_04640.isRegular_goodSet_msdFib`:
  exact equivalence between acceptance by the 12-state `msd_fib` deterministic finite automaton
  (`goodDfa : DFA Bool (Option (Fin 12))`) and membership in `goodSet`, and regularity of the
  valid `msd_fib` language of `goodSet`.
- `Papers.arxiv_2302_04640.one_le_maxSuffixExponent`,
  `Papers.arxiv_2302_04640.goldenRatio_sq_sub_three_div_sqrt_le_maxSuffixExponent`,
  `Papers.arxiv_2302_04640.goldenRatio_sq_sub_three_mul_rpow_le_maxSuffixExponent`,
  `Papers.arxiv_2302_04640.exists_suffix_wordExponent_ge_goldenRatio_sq_sub_div_sqrt`,
  `Papers.arxiv_2302_04640.exists_suffix_wordExponent_ge_goldenRatio_sq_sub`:
  quantitative suffix-exponent lower bound `φ^2 - 3 n^{-1/2} ≤ e(n)` and its existential suffix
  formulations.
- `Papers.arxiv_2302_04640.mem_thresholdSet_goldenRatio_sq_sub_of_le`,
  `Papers.arxiv_2302_04640.eventually_mem_thresholdSet_goldenRatio_sq_sub`,
  `Papers.arxiv_2302_04640.finite_compl_thresholdSet_goldenRatio_sq_sub`,
  `Papers.arxiv_2302_04640.finite_pos_not_mem_thresholdSet_goldenRatio_sq_sub`:
  explicit threshold bound `(3 / ε)^2 ≤ n → n ∈ M_{φ^2 - ε}` and cofiniteness of `M_{φ^2 - ε}` in
  `ℕ`.
- `Papers.arxiv_2302_04640.mem_thresholdSet_div_iff_walnut`,
  `Papers.arxiv_2302_04640.lt_maxSuffixExponent_div_iff_walnut`,
  `Papers.arxiv_2302_04640.largest_index_le_div_iff_walnut`,
  `Papers.arxiv_2302_04640.largest_index_lt_div_iff_walnut`,
  `Papers.arxiv_2302_04640.maxSuffixExponent_five_lt_two`,
  `Papers.arxiv_2302_04640.two_le_maxSuffixExponent_of_six_le`,
  `Papers.arxiv_2302_04640.maxSuffixExponent_six_eq_two`,
  `Papers.arxiv_2302_04640.not_largest_index_walnut_five_two_one`:
  first-order characterizations of rational threshold sets and largest non-exceeding / strictly
  smaller prefix indices.

## Source correspondence

- Section 2, Figure 1 (`good.pdf`, , `mprop6.tex`, lines 204–245) ↔
  `mem_goodSet_iff_two_le_and_not_mem_badSet`, `goodDfaAccepts_iff_mem_goodSet`,
  `goodDfaAccepts_zeckendorfToMsdFib_iff_mem_goodSet`, `mem_goodDfa_accepts_iff`,
  `zeckendorfToMsdFib_mem_goodDfa_accepts_iff`, `isRegular_goodSet_msdFib`
- Section 3, Theorem 5 (, `mprop6.tex`, lines 347–610) ↔
  `one_le_maxSuffixExponent`, `goldenRatio_sq_sub_three_div_sqrt_le_maxSuffixExponent`,
  `goldenRatio_sq_sub_three_mul_rpow_le_maxSuffixExponent`,
  `exists_suffix_wordExponent_ge_goldenRatio_sq_sub_div_sqrt`,
  `exists_suffix_wordExponent_ge_goldenRatio_sq_sub`
- Abstract & Section 1, Mignosi–Restivo–Salemi [6, Prop. 2] consequence
  (`mprop6.tex`, lines 71–75, 114–116) ↔
  `mem_thresholdSet_goldenRatio_sq_sub_of_le`, `eventually_mem_thresholdSet_goldenRatio_sq_sub`,
  `finite_compl_thresholdSet_goldenRatio_sq_sub`,
  `finite_pos_not_mem_thresholdSet_goldenRatio_sq_sub`
- Section 4, Final remarks (`emmpq`, `has_suff`, `largest_index`, `mprop6.tex`, lines 614–636) ↔
  `mem_thresholdSet_div_iff_walnut`, `lt_maxSuffixExponent_div_iff_walnut`,
  `largest_index_le_div_iff_walnut`, `largest_index_lt_div_iff_walnut`,
  `maxSuffixExponent_five_lt_two`, `two_le_maxSuffixExponent_of_six_le`,
  `maxSuffixExponent_six_eq_two`, `not_largest_index_walnut_five_two_one`

## Formalization Notes

In Section 4 (`mprop6.tex`, lines 626–631 of `arXiv:2302.04640v1`), `has_suff` tests the strict
inequality `p * y < q * x` (`e(n) > p / q`), so `largest_index` (`(~has_suff(n)) & ∀ m > n,
has_suff(m)`) characterizes the largest `n` with `e(n) ≤ p / q` (`largest_index_le_div_iff_walnut`)
rather than the prose condition `e(n) < p / q`. At `p = 2, q = 1 < φ^2`, the largest `n` with
`e(n) < 2` is `n = 5` (`maxSuffixExponent_five_lt_two`, `two_le_maxSuffixExponent_of_six_le`),
where `largest_index` is false because `e(6) = 2` (`maxSuffixExponent_six_eq_two`,
`not_largest_index_walnut_five_two_one`); replacing `has_suff` by `emmpq` (`p * y ≤ q * x`)
characterizes the largest `n` with `e(n) < p / q` (`largest_index_lt_div_iff_walnut`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_04640

/-! ### Fibonacci automaton acceptance of `goodSet` -/

section AutomatonGoodSetBridge

/-- Characterization of `goodSet` across all natural numbers: `n ∈ goodSet` if and only if
`2 ≤ n`, `n ∉ badSet1`, and `n ∉ badSet2`. -/
theorem mem_goodSet_iff_two_le_and_not_mem_badSet {n : ℕ} :
    n ∈ goodSet ↔ 2 ≤ n ∧ n ∉ badSet1 ∧ n ∉ badSet2 := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · exact ⟨fun h ↦ (zero_not_mem_goodSet h).elim, fun h ↦ by omega⟩
    · exact ⟨fun h ↦ (one_not_mem_goodSet h).elim, fun h ↦ by omega⟩
  · rw [mem_goodSet_iff_not_mem_badSet hn2, and_iff_right hn2]

/-- On every valid `msd_fib` bitstring `w`, the 12-state Fibonacci automaton accepts `w` if and
only if its Fibonacci numerical value `msdFibVal w` belongs to `goodSet`. -/
theorem goodDfaAccepts_iff_mem_goodSet {w : List Bool} (hw : IsValidMsdFib w) :
    goodDfaAccepts w = true ↔ msdFibVal w ∈ goodSet :=
  (goodDfaAccepts_iff_not_mem_badSet hw).trans mem_goodSet_iff_two_le_and_not_mem_badSet.symm

/-- For every natural number `n`, the 12-state Fibonacci automaton accepts the canonical
Zeckendorf bitstring `zeckendorfToMsdFib n` if and only if `n ∈ goodSet`. -/
theorem goodDfaAccepts_zeckendorfToMsdFib_iff_mem_goodSet (n : ℕ) :
    goodDfaAccepts (zeckendorfToMsdFib n) = true ↔ n ∈ goodSet :=
  (goodDfaAccepts_zeckendorfToMsdFib_iff n).trans mem_goodSet_iff_two_le_and_not_mem_badSet.symm

/-- Language characterization of the Mathlib `DFA` `goodDfa`: a bitstring `w : List Bool` is
accepted by `goodDfa` if and only if `w` is a valid `msd_fib` representation of an element of
`goodSet`. -/
theorem mem_goodDfa_accepts_iff (w : List Bool) :
    w ∈ goodDfa.accepts ↔ IsValidMsdFib w ∧ msdFibVal w ∈ goodSet := by
  rw [mem_goodDfa_accepts_iff_valid_and_not_mem_badSet, mem_goodSet_iff_two_le_and_not_mem_badSet]

/-- On canonical Zeckendorf bitstrings `zeckendorfToMsdFib n`, `goodDfa` accepts if and only if
`n ∈ goodSet`. -/
theorem zeckendorfToMsdFib_mem_goodDfa_accepts_iff (n : ℕ) :
    zeckendorfToMsdFib n ∈ goodDfa.accepts ↔ n ∈ goodSet := by
  rw [mem_goodDfa_accepts_iff, msdFibVal_zeckendorfToMsdFib,
    and_iff_right (isValidMsdFib_zeckendorfToMsdFib n)]

/-- The language of valid `msd_fib` bitstrings representing elements of `goodSet` is regular,
witnessed by the 12-state Figure 1 automaton `goodDfa`. -/
theorem isRegular_goodSet_msdFib :
    Language.IsRegular ({w : List Bool | IsValidMsdFib w ∧ msdFibVal w ∈ goodSet} :
      Language Bool) :=
  ⟨Option (Fin 12), inferInstance, goodDfa, by ext w; exact mem_goodDfa_accepts_iff w⟩

end AutomatonGoodSetBridge

/-! ### Quantitative suffix-exponent lower bound and cofiniteness of `M_{φ^2 - ε}` -/

section MainTheorem

/-- For every `n ≥ 1`, the maximum suffix exponent `e(n)` is at least `1`. -/
theorem one_le_maxSuffixExponent {n : ℕ} (hn : 1 ≤ n) : 1 ≤ maxSuffixExponent n := by
  have hne : fibPrefix n ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [length_fibPrefix, List.length_nil] at hlen
    omega
  exact (one_le_wordExponent hne).trans (wordExponent_le_maxSuffixExponent hne (List.suffix_refl _))

/-- Quantitative lower bound on the maximum suffix exponent of Fibonacci-word prefixes: for every
`n ≥ 1`, `φ^2 - 3 / √n ≤ maxSuffixExponent n`. -/
theorem goldenRatio_sq_sub_three_div_sqrt_le_maxSuffixExponent {n : ℕ} (hn : 1 ≤ n) :
    Real.goldenRatio ^ 2 - 3 / Real.sqrt (n : ℝ) ≤ maxSuffixExponent n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h1 : 1 ≤ maxSuffixExponent 1 := one_le_maxSuffixExponent le_rfl
    have hφ : Real.goldenRatio ^ 2 < 3 := by
      rw [Real.goldenRatio_sq, Real.goldenRatio]
      have h5 : Real.sqrt 5 < 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    rw [Nat.cast_one, Real.sqrt_one, div_one]
    linarith
  · by_cases hg : n ∈ goodSet
    · have hlt : Real.goldenRatio ^ 2 < maxSuffixExponent n := (mem_goodSet_iff.mp hg).2
      have hdiv : (0 : ℝ) ≤ 3 / Real.sqrt (n : ℝ) := by positivity
      linarith
    · have hnot := (mem_goodSet_iff_not_mem_badSet hn2).not.mp hg
      push Not at hnot
      by_cases hb1 : n ∈ badSet1
      · rcases mem_badSet1_iff.mp hb1 with ⟨i, hi5, j, hj3, hji, hn_eq⟩
        obtain ⟨hps1, hps2⟩ := hasPeriodicSuffix_and_of_badSet1 hi5 hj3 hji hn_eq
        have hle1 : case2G i j ≤ maxSuffixExponent n := by
          have h := div_le_maxSuffixExponent_of_hasPeriodicSuffix hps1
          have hfi_ge : Nat.fib j + 1 ≤ Nat.fib i := by
            have hmono : Nat.fib (j + 2) ≤ Nat.fib i := Nat.fib_mono (by omega)
            have hadd : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
            have hfj1 : 1 ≤ Nat.fib (j + 1) := Nat.fib_pos.mpr (by omega)
            omega
          have hcast : (n : ℝ) = (Nat.fib i : ℝ) - (Nat.fib j : ℝ) - 1 := by
            rw [hn_eq, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
          rwa [case2G_def, ← hcast]
        have hle2 : case2F i j ≤ maxSuffixExponent n := by
          have h := div_le_maxSuffixExponent_of_hasPeriodicSuffix hps2
          have hfj_pos : 1 ≤ Nat.fib j := Nat.fib_pos.mpr (by omega)
          have hcast : ((Nat.fib j - 1 : ℕ) : ℝ) = (Nat.fib j : ℝ) - 1 := by
            rw [Nat.cast_sub hfj_pos, Nat.cast_one]
          rwa [case2F_def, ← hcast]
        exact (case2_bound hi5 hj3 hji hn_eq).trans (max_le hle2 hle1)
      · have hb2 : n ∈ badSet2 := hnot hb1
        rcases mem_badSet2_iff.mp hb2 with ⟨i, hi5, j, hj1, hji, hn_eq⟩
        have hps1 := hasPeriodicSuffix_self_of_badSet2 hi5 hj1 hji hn_eq
        have hle1 : case3S i j ≤ maxSuffixExponent n := by
          have h := div_le_maxSuffixExponent_of_hasPeriodicSuffix hps1
          have hle_fib : Nat.fib (2 * j + 1) ≤ Nat.fib i := Nat.fib_mono (by omega)
          have hcast : (n : ℝ) = (Nat.fib i : ℝ) - (Nat.fib (2 * j + 1) : ℝ) := by
            rw [hn_eq, Nat.cast_sub hle_fib]
          rwa [case3S_def, ← hcast]
        rcases eq_or_lt_of_le hj1 with rfl | hj2
        · exact (case3_bound_one hi5 hn_eq).trans hle1
        · have hps2 := hasPeriodicSuffix_of_badSet2 hi5 hj2 hji hn_eq
          have hle2 : case3R i j ≤ maxSuffixExponent n := by
            simpa only [case3R_def] using div_le_maxSuffixExponent_of_hasPeriodicSuffix hps2
          exact (case3_bound_ge_two hi5 hj2 hji hn_eq).trans (max_le hle2 hle1)

private lemma three_mul_rpow_neg_half_eq_div_sqrt (n : ℕ) :
    3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) = 3 / Real.sqrt (n : ℝ) := by
  rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- Negative real-power formulation of the suffix-exponent lower bound: for every `n ≥ 1`,
`φ^2 - 3 * n^{-(1/2)} ≤ maxSuffixExponent n`. -/
theorem goldenRatio_sq_sub_three_mul_rpow_le_maxSuffixExponent {n : ℕ} (hn : 1 ≤ n) :
    Real.goldenRatio ^ 2 - 3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ maxSuffixExponent n := by
  rw [three_mul_rpow_neg_half_eq_div_sqrt]
  exact goldenRatio_sq_sub_three_div_sqrt_le_maxSuffixExponent hn

/-- Existential suffix formulation of the quantitative lower bound using `3 / √n`: for every
`n ≥ 1`, `fibPrefix n` has a nonempty suffix `s` whose word exponent is at least `φ^2 - 3 / √n`. -/
theorem exists_suffix_wordExponent_ge_goldenRatio_sq_sub_div_sqrt {n : ℕ} (hn : 1 ≤ n) :
    ∃ s : List Bool, s ≠ [] ∧ s <:+ fibPrefix n ∧
      Real.goldenRatio ^ 2 - 3 / Real.sqrt (n : ℝ) ≤ wordExponent s :=
  (le_maxSuffixExponent_iff hn).mp (goldenRatio_sq_sub_three_div_sqrt_le_maxSuffixExponent hn)

/-- Existential suffix formulation of the quantitative lower bound using `3 * n^{-(1/2)}`: for
every `n ≥ 1`, `fibPrefix n` has a nonempty suffix `s` whose word exponent is at least
`φ^2 - 3 * n^{-(1/2)}`. -/
theorem exists_suffix_wordExponent_ge_goldenRatio_sq_sub {n : ℕ} (hn : 1 ≤ n) :
    ∃ s : List Bool, s ≠ [] ∧ s <:+ fibPrefix n ∧
      Real.goldenRatio ^ 2 - 3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ wordExponent s :=
  (le_maxSuffixExponent_iff hn).mp (goldenRatio_sq_sub_three_mul_rpow_le_maxSuffixExponent hn)

/-- Explicit quantitative threshold bound: for every `ε > 0` and every `n ≥ 1` with
`(3 / ε)^2 ≤ n`, `n ∈ thresholdSet (φ^2 - ε)`. -/
theorem mem_thresholdSet_goldenRatio_sq_sub_of_le {ε : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hε : 0 < ε) (hbound : (3 / ε) ^ 2 ≤ (n : ℝ)) :
    n ∈ thresholdSet (Real.goldenRatio ^ 2 - ε) := by
  rw [mem_thresholdSet_iff]
  refine ⟨hn, ?_⟩
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hdiv_pos : 0 < 3 / ε := div_pos (by norm_num) hε
  have hsqrt_ge : 3 / ε ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq hdiv_pos.le]
    exact Real.sqrt_le_sqrt hbound
  have hle_ε : 3 / Real.sqrt (n : ℝ) ≤ ε := by
    rw [div_le_iff₀ hsqrt_pos, mul_comm]
    exact (div_le_iff₀ hε).mp hsqrt_ge
  have hmain := goldenRatio_sq_sub_three_div_sqrt_le_maxSuffixExponent hn
  linarith

/-- Eventual membership in `thresholdSet (φ^2 - ε)`: for every `ε > 0`, there exists `N ≥ 1` such
that every `n ≥ N` belongs to `thresholdSet (φ^2 - ε)`. -/
theorem eventually_mem_thresholdSet_goldenRatio_sq_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, n ∈ thresholdSet (Real.goldenRatio ^ 2 - ε) := by
  refine ⟨max 1 ⌈(3 / ε) ^ 2⌉₊, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_ceil : ⌈(3 / ε) ^ 2⌉₊ ≤ n := (le_max_right _ _).trans hn
  have hbound : (3 / ε) ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn_ceil)
  exact mem_thresholdSet_goldenRatio_sq_sub_of_le hn1 hε hbound

/-- For every `ε > 0`, `thresholdSet (φ^2 - ε)` contains all but finitely many natural numbers,
i.e., its complement `(thresholdSet (φ^2 - ε))ᶜ` in `ℕ` is finite. -/
theorem finite_compl_thresholdSet_goldenRatio_sq_sub {ε : ℝ} (hε : 0 < ε) :
    (thresholdSet (Real.goldenRatio ^ 2 - ε))ᶜ.Finite := by
  obtain ⟨N, _, hN⟩ := eventually_mem_thresholdSet_goldenRatio_sq_sub hε
  refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hn ⊢
  by_contra hge
  exact hn (hN n (Nat.le_of_not_lt hge))

/-- For every `ε > 0`, the set of positive prefix lengths not belonging to `thresholdSet (φ^2 - ε)`
is finite. -/
theorem finite_pos_not_mem_thresholdSet_goldenRatio_sq_sub {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | 1 ≤ n ∧ n ∉ thresholdSet (Real.goldenRatio ^ 2 - ε)}.Finite :=
  (finite_compl_thresholdSet_goldenRatio_sq_sub hε).subset fun _ h ↦ h.2

end MainTheorem

/-! ### Rational threshold sets and largest non-exceeding / strictly smaller indices -/

section FinalRemarks

/-- First-order characterization of rational threshold sets `thresholdSet (p / q)`: for every
`n, p : ℕ` and `q ≥ 1`, `n ∈ thresholdSet (p / q)` if and only if there exist `x, y : ℕ` satisfying
`HasPeriodicSuffix n x y` and `p * y ≤ q * x`. -/
theorem mem_thresholdSet_div_iff_walnut {n p q : ℕ} (hq : 1 ≤ q) :
    n ∈ thresholdSet ((p : ℝ) / (q : ℝ)) ↔
      ∃ x y : ℕ, HasPeriodicSuffix n x y ∧ p * y ≤ q * x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mem_thresholdSet_iff]
    refine ⟨fun ⟨h1, _⟩ ↦ by omega, ?_⟩
    rintro ⟨x, y, hxy, _⟩
    rcases hasPeriodicSuffix_iff.mp hxy with ⟨hx0, hper⟩
    have hy1 : 1 ≤ y := hper.pos
    have hyle : y ≤ ((fibPrefix 0).drop (0 - x)).length := hper.le_length
    simp only [List.length_drop, length_fibPrefix] at hyle
    omega
  · have hn1 : 1 ≤ n := hn
    rw [mem_thresholdSet_iff, and_iff_right hn1]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    constructor
    · intro hle
      obtain ⟨s, hs, ⟨l, hls⟩, heq⟩ := exists_suffix_wordExponent_eq_maxSuffixExponent hn
      have hlen := congrArg List.length hls
      simp only [List.length_append, length_fibPrefix] at hlen
      have hs_drop : (fibPrefix n).drop (n - s.length) = s := by
        rw [← hls, show n - s.length = l.length by omega, List.drop_left]
      have hper : List.HasBoundedPeriod s s.minimalPeriod :=
        List.hasBoundedPeriod_minimalPeriod
          ⟨s.length, List.hasBoundedPeriod_length (List.length_pos_of_ne_nil hs)⟩
      have hy_pos : (0 : ℝ) < (s.minimalPeriod : ℝ) := Nat.cast_pos.mpr hper.pos
      refine ⟨s.length, s.minimalPeriod,
        hasPeriodicSuffix_iff.mpr ⟨by omega, hs_drop.symm ▸ hper⟩, ?_⟩
      rw [← heq, wordExponent_def, div_le_div_iff₀ hq_pos hy_pos, mul_comm (s.length : ℝ)] at hle
      exact_mod_cast hle
    · rintro ⟨x, y, hxy, hmul⟩
      have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (hasPeriodicSuffix_iff.mp hxy).2.pos
      have hdiv : (p : ℝ) / (q : ℝ) ≤ (x : ℝ) / (y : ℝ) := by
        rw [div_le_div_iff₀ hq_pos hy_pos, mul_comm (x : ℝ)]
        exact_mod_cast hmul
      exact hdiv.trans (div_le_maxSuffixExponent_of_hasPeriodicSuffix hxy)

/-- First-order characterization of strict rational suffix-exponent exceedance: for `n ≥ 1` and
`q ≥ 1`, `p / q < maxSuffixExponent n` if and only if there exist `x, y : ℕ` satisfying
`HasPeriodicSuffix n x y` and `p * y < q * x`. -/
theorem lt_maxSuffixExponent_div_iff_walnut {n p q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    (p : ℝ) / (q : ℝ) < maxSuffixExponent n ↔
      ∃ x y : ℕ, HasPeriodicSuffix n x y ∧ p * y < q * x := by
  rw [lt_maxSuffixExponent_iff_exists_hasPeriodicSuffix hn]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  refine ⟨fun ⟨x, y, hxy, hlt⟩ ↦ ⟨x, y, hxy, ?_⟩, fun ⟨x, y, hxy, hlt⟩ ↦ ⟨x, y, hxy, ?_⟩⟩
  · have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (hasPeriodicSuffix_iff.mp hxy).2.pos
    rw [div_lt_div_iff₀ hq_pos hy_pos, mul_comm (x : ℝ)] at hlt
    exact_mod_cast hlt
  · have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (hasPeriodicSuffix_iff.mp hxy).2.pos
    rw [div_lt_div_iff₀ hq_pos hy_pos, mul_comm (x : ℝ)]
    exact_mod_cast hlt

/-- First-order characterization of the largest positive prefix length whose maximum suffix exponent
is at most `p / q`: for `n ≥ 1` and `q ≥ 1`, the formula using strict exceedance `p * y < q * x`
holds if and only if `maxSuffixExponent n ≤ p / q` and `p / q < maxSuffixExponent m` for all
`m > n`. -/
theorem largest_index_le_div_iff_walnut {n p q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    ((¬∃ x y : ℕ, HasPeriodicSuffix n x y ∧ p * y < q * x) ∧
        ∀ m > n, ∃ x y : ℕ, HasPeriodicSuffix m x y ∧ p * y < q * x) ↔
      (maxSuffixExponent n ≤ (p : ℝ) / (q : ℝ) ∧
        ∀ m > n, (p : ℝ) / (q : ℝ) < maxSuffixExponent m) := by
  rw [← lt_maxSuffixExponent_div_iff_walnut hn hq, not_lt]
  refine and_congr_right' (forall_congr' fun m ↦ imp_congr_right fun hmn ↦ ?_)
  exact (lt_maxSuffixExponent_div_iff_walnut (by omega) hq).symm

/-- First-order characterization of the largest positive prefix length whose maximum suffix exponent
is strictly less than `p / q`: for `n ≥ 1` and `q ≥ 1`, the formula using non-strict exceedance
`p * y ≤ q * x` holds if and only if `maxSuffixExponent n < p / q` and `p / q ≤ maxSuffixExponent m`
for all `m > n`. -/
theorem largest_index_lt_div_iff_walnut {n p q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) :
    ((¬∃ x y : ℕ, HasPeriodicSuffix n x y ∧ p * y ≤ q * x) ∧
        ∀ m > n, ∃ x y : ℕ, HasPeriodicSuffix m x y ∧ p * y ≤ q * x) ↔
      (maxSuffixExponent n < (p : ℝ) / (q : ℝ) ∧
        ∀ m > n, (p : ℝ) / (q : ℝ) ≤ maxSuffixExponent m) := by
  rw [← mem_thresholdSet_div_iff_walnut hq, mem_thresholdSet_iff, and_iff_right hn, not_le]
  refine and_congr_right' (forall_congr' fun m ↦ imp_congr_right fun hmn ↦ ?_)
  rw [← mem_thresholdSet_div_iff_walnut hq, mem_thresholdSet_iff, and_iff_right (by omega)]

private lemma fibPrefix_five : fibPrefix 5 = [false, true, false, false, true] := by
  have h := fibPrefix_take 8 5
  rw [fibPrefix_eight] at h
  exact h

private lemma fibPrefix_six : fibPrefix 6 = [false, true, false, false, true, false] := by
  have h := fibPrefix_take 8 6
  rw [fibPrefix_eight] at h
  exact h

private lemma fib_eq_two_mul_sub_two_add {k : ℕ} (hk : 3 ≤ k) :
    Nat.fib k = 2 * Nat.fib (k - 2) + Nat.fib (k - 3) := by
  have h1 : Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := by
    simpa [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] using
      Nat.fib_add_two (n := k - 2)
  have h2 : Nat.fib (k - 1) = Nat.fib (k - 3) + Nat.fib (k - 2) := by
    simpa [show k - 3 + 2 = k - 1 by omega, show k - 3 + 1 = k - 2 by omega] using
      Nat.fib_add_two (n := k - 3)
  omega

private lemma two_le_div_of_two_mul_le {a b : ℕ} (hb : 1 ≤ b) (hab : 2 * b ≤ a) :
    (2 : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast hab

/-- At prefix length `5`, `maxSuffixExponent 5 < 2`. -/
theorem maxSuffixExponent_five_lt_two : maxSuffixExponent 5 < 2 := by
  rw [show (2 : ℝ) = (2 : ℕ) / (1 : ℕ) by norm_num]
  by_contra hge
  push Not at hge
  have hmem : 5 ∈ thresholdSet ((2 : ℕ) / (1 : ℕ)) :=
    mem_thresholdSet_iff.mpr ⟨by omega, hge⟩
  obtain ⟨x, y, hxy, hmul⟩ := (mem_thresholdSet_div_iff_walnut (by omega)).mp hmem
  rcases hasPeriodicSuffix_iff.mp hxy with ⟨hx5, hper⟩
  have hy1 : 1 ≤ y := hper.pos
  have hy2 : y ≤ 2 := by omega
  have hxy_bound : 2 * y ≤ x := by omega
  rw [fibPrefix_five] at hper
  interval_cases y <;> interval_cases x <;> exact absurd hper (by decide)

/-- Every prefix length `m ≥ 6` satisfies `2 ≤ maxSuffixExponent m`. -/
theorem two_le_maxSuffixExponent_of_six_le {m : ℕ} (hm : 6 ≤ m) :
    2 ≤ maxSuffixExponent m := by
  by_cases hg : m ∈ goodSet
  · have hlt : Real.goldenRatio ^ 2 < maxSuffixExponent m := (mem_goodSet_iff.mp hg).2
    linarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  · have hnot := (mem_goodSet_iff_not_mem_badSet (by omega)).not.mp hg
    push Not at hnot
    by_cases hb1 : m ∈ badSet1
    · rcases mem_badSet1_iff.mp hb1 with ⟨i, hi5, j, hj3, hji, hm_eq⟩
      obtain ⟨hps1, hps2⟩ := hasPeriodicSuffix_and_of_badSet1 hi5 hj3 hji hm_eq
      rcases eq_or_lt_of_le hj3 with rfl | hj4
      · have hi7 : 7 ≤ i := by
          by_contra hlt7
          have hle6 : Nat.fib i ≤ Nat.fib 6 := Nat.fib_mono (by omega)
          have hf6 : Nat.fib 6 = 8 := by decide
          have hf3 : Nat.fib 3 = 2 := by decide
          omega
        have hf_eq := fib_eq_two_mul_sub_two_add (k := i) (by omega)
        have hf4 : 3 ≤ Nat.fib (i - 3) :=
          (show 3 ≤ Nat.fib 4 by decide).trans (Nat.fib_mono (by omega))
        have hf3 : Nat.fib 3 = 2 := by decide
        exact (two_le_div_of_two_mul_le (Nat.fib_pos.mpr (by omega)) (by omega)).trans
          (div_le_maxSuffixExponent_of_hasPeriodicSuffix hps1)
      · have hf_eq := fib_eq_two_mul_sub_two_add (k := j) (by omega)
        have hf1 : 1 ≤ Nat.fib (j - 3) := Nat.fib_pos.mpr (by omega)
        exact (two_le_div_of_two_mul_le (Nat.fib_pos.mpr (by omega)) (by omega)).trans
          (div_le_maxSuffixExponent_of_hasPeriodicSuffix hps2)
    · rcases mem_badSet2_iff.mp (hnot hb1) with ⟨i, hi5, j, hj1, hji, hm_eq⟩
      rcases eq_or_lt_of_le hj1 with rfl | hj2
      · have hi6 : 6 ≤ i := by
          by_contra hlt6
          have h5 : i = 5 := by omega
          subst h5
          have : m = 3 := by rw [hm_eq]; decide
          omega
        have hps1 := hasPeriodicSuffix_self_of_badSet2 hi5 le_rfl hji hm_eq
        rw [show 2 * 1 + 1 = 3 from rfl] at hm_eq
        have hf_eq := fib_eq_two_mul_sub_two_add (k := i) (by omega)
        have hf3_ge : 2 ≤ Nat.fib (i - 3) :=
          (show 2 ≤ Nat.fib 3 by decide).trans (Nat.fib_mono (by omega))
        have hf3 : Nat.fib 3 = 2 := by decide
        exact (two_le_div_of_two_mul_le (Nat.fib_pos.mpr (by omega)) (by omega)).trans
          (div_le_maxSuffixExponent_of_hasPeriodicSuffix hps1)
      · have hps2 := hasPeriodicSuffix_of_badSet2 hi5 hj2 hji hm_eq
        have hf_eq := fib_eq_two_mul_sub_two_add (k := 2 * j + 1) (by omega)
        have hsub : 2 * j + 1 - 2 = 2 * j - 1 := by omega
        rw [hsub] at hf_eq
        have hf_pos : 1 ≤ Nat.fib (2 * j + 1 - 3) := Nat.fib_pos.mpr (by omega)
        exact (two_le_div_of_two_mul_le (Nat.fib_pos.mpr (by omega)) (by omega)).trans
          (div_le_maxSuffixExponent_of_hasPeriodicSuffix hps2)

/-- At prefix length `6`, `maxSuffixExponent 6 = 2`. -/
theorem maxSuffixExponent_six_eq_two : maxSuffixExponent 6 = 2 := by
  refine le_antisymm ?_ (two_le_maxSuffixExponent_of_six_le le_rfl)
  by_contra hlt
  push Not at hlt
  rw [show (2 : ℝ) = (2 : ℕ) / (1 : ℕ) by norm_num] at hlt
  obtain ⟨x, y, hxy, hmul⟩ :=
    (lt_maxSuffixExponent_div_iff_walnut (by omega) (by omega)).mp hlt
  rcases hasPeriodicSuffix_iff.mp hxy with ⟨hx6, hper⟩
  have hy1 : 1 ≤ y := hper.pos
  have hy2 : y ≤ 2 := by omega
  have hxy_bound : 2 * y + 1 ≤ x := by omega
  rw [fibPrefix_six] at hper
  interval_cases y <;> interval_cases x <;> exact absurd hper (by decide)

/-- At the rational threshold `p / q = 2 / 1 < φ^2`, `n = 5` is the largest index with
`maxSuffixExponent n < 2 / 1`, yet the strict-inequality `largest_index` formula is false at
`n = 5` because `maxSuffixExponent 6 = 2`. -/
theorem not_largest_index_walnut_five_two_one :
    (2 : ℝ) / 1 < Real.goldenRatio ^ 2 ∧
      maxSuffixExponent 5 < (2 : ℝ) / 1 ∧
      (∀ m > 5, (2 : ℝ) / 1 ≤ maxSuffixExponent m) ∧
      ¬((¬∃ x y : ℕ, HasPeriodicSuffix 5 x y ∧ 2 * y < 1 * x) ∧
        ∀ m > 5, ∃ x y : ℕ, HasPeriodicSuffix m x y ∧ 2 * y < 1 * x) := by
  refine ⟨by linarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio],
    by simpa using maxSuffixExponent_five_lt_two,
    fun m hm ↦ by simpa using two_le_maxSuffixExponent_of_six_le (by omega), ?_⟩
  rw [largest_index_le_div_iff_walnut (by omega) (by omega)]
  rintro ⟨_, hgt⟩
  have h6 := hgt 6 (by omega)
  rw [maxSuffixExponent_six_eq_two] at h6
  norm_num at h6

end FinalRemarks

end Papers.arxiv_2302_04640
