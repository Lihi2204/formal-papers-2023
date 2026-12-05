module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Proving properties of
   some greedily-defined integer recurrences via automata theory", arXiv:2308.06544,
   https://arxiv.org/abs/2308.06544, DOI: https://doi.org/10.1016/j.tcs.2023.114363. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06544.AvdispahicZejnulahi
public import Papers.arxiv_2308_06544.HofstadterMarried
public import Papers.arxiv_2308_06544.Venkatachala

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Sequence Comparison: Venkatachala, Avdispahić–Zejnulahi, and Hofstadter

This module formalizes the cross-section sequence identities and index characterizations from
Section 1 (lines 171–175), Section 5 (Theorem 6 and Remark 7, lines 537–569), and Section 6.1
(line 582) of Jeffrey Shallit, *Proving properties of some greedily-defined integer recurrences via
automata theory* (`arXiv:2308.06544`), under standard Lean axioms (the companion module
`SequenceComparisonAutomata` provides the explicit unary Zeckendorf automata and regularity proofs
for Remark 7):

1. **Identification of `m(n)` and `b(n)` (`OEIS A005379`)**: the Avdispahić–Zejnulahi quotient
   sequence `azM` coincides pointwise with Hofstadter's married sequence `hofstadterB`, and their
   `8`-state Fibonacci-synchronized automata `azMpDFA` and `hofstadterHbDFA` are identical and
   accept the exact same word and Zeckendorf-pair languages.
2. **Four-value relation between `z(n)` and `f(n)`**: for every `n : ℕ`, `azZ n` takes one of the
   four values `venkatachalaF n`, `venkatachalaF n + n`, `venkatachalaF n + 1`, or
   `venkatachalaF n - n`, proved in truncation-free natural-number disjunction form, exact integer
   set-membership form, and natural-number set-membership form.
3. **Exact index characterizations**: closed-form Fibonacci and golden-ratio Wythoff
   characterizations of all four solution sets (`z(n) = f(n)`, `z(n) = f(n) + n`,
   `z(n) = f(n) + 1`, and `z(n) + n = f(n)`).

## Main declarations

* `azM_eq_hofstadterB`, `azMpDFA_acceptsZeckendorfPair_iff_hofstadterHbDFA`,
  `azMpDFA_eq_hofstadterHbDFA`, `azMpDFA_evalBool_eq_hofstadterHbDFA`,
  `azMpDFA_accepts_eq_hofstadterHbDFA`: pointwise equality `azM n = hofstadterB n` and equality of
  `azMpDFA` with `hofstadterHbDFA`.
* `azZ_eq_or_venkatachalaF`, `azZ_intCast_mem_venkatachalaF_set`, `azZ_mem_venkatachalaF_set`:
  the four-value relation linking `azZ` and `venkatachalaF`.
* `azZ_eq_venkatachalaF_iff`, `azZ_eq_venkatachalaF_add_self_iff`,
  `azZ_intCast_eq_venkatachalaF_add_self_iff`, `azZ_eq_venkatachalaF_add_one_iff`,
  `azZ_add_self_eq_venkatachalaF_iff`: exact index characterizations of all four cases.

## Source correspondence

* `venkat2.tex` (`arXiv:2308.06544`):
  * Section 1 (lines 171–175) and Section 6.1 (line 582): `azM_eq_hofstadterB`,
    `azMpDFA_acceptsZeckendorfPair_iff_hofstadterHbDFA`, `azMpDFA_eq_hofstadterHbDFA`,
    `azMpDFA_evalBool_eq_hofstadterHbDFA`, `azMpDFA_accepts_eq_hofstadterHbDFA`.
  * Section 5, Theorem 6 (lines 539–549): `azZ_eq_or_venkatachalaF`,
    `azZ_intCast_mem_venkatachalaF_set`, `azZ_mem_venkatachalaF_set`.
  * Section 5, Remark 7 (lines 551–569): `azZ_eq_venkatachalaF_iff`,
    `azZ_eq_venkatachalaF_add_self_iff`, `azZ_intCast_eq_venkatachalaF_add_self_iff`,
    `azZ_eq_venkatachalaF_add_one_iff`, `azZ_add_self_eq_venkatachalaF_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06544

open Automata Nat

/-! ### Section 1 & Section 6.1: Equality of `azM` and `hofstadterB` (`OEIS A005379`) -/

/-- The Avdispahić–Zejnulahi quotient sequence `azM` and Hofstadter's married sequence
`hofstadterB` coincide at every natural number `n` (`OEIS A005379`). -/
theorem azM_eq_hofstadterB (n : ℕ) : azM n = hofstadterB n := by
  rw [azM_eq_fibPredShift_sub, hofstadterB_eq_fibPredShift_sub_stollEps2, stollEps2_def]
  exact congrArg (fibPredShift n - ·) (ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl))

/-- Synchronized Zeckendorf pair acceptance agrees between `azMpDFA` and `hofstadterHbDFA` for all
`n, x : ℕ`. -/
theorem azMpDFA_acceptsZeckendorfPair_iff_hofstadterHbDFA (n x : ℕ) :
    azMpDFA.AcceptsZeckendorfPair n x ↔ hofstadterHbDFA.AcceptsZeckendorfPair n x := by
  rw [computesZeckendorfFun_azMpDFA.acceptsZeckendorfPair_iff n x,
    computesZeckendorfFun_hofstadterHbDFA.acceptsZeckendorfPair_iff n x, azM_eq_hofstadterB]

/-- The `8`-state Fibonacci-synchronized automata `azMpDFA` and `hofstadterHbDFA` are identical. -/
theorem azMpDFA_eq_hofstadterHbDFA : azMpDFA = hofstadterHbDFA := by
  refine (PartialFinDFA.mk.injEq _ _ _ _ _ _ _ _).mpr ⟨rfl, heq_of_eq ?_, HEq.rfl, heq_of_eq ?_⟩
  · funext q p
    fin_cases q <;> rcases p with ⟨_ | _, _ | _⟩ <;> rfl
  · funext q
    fin_cases q <;> rfl

/-- `azMpDFA` and `hofstadterHbDFA` return the same Boolean acceptance value on every pair-word
`w : List (Bool × Bool)`. -/
theorem azMpDFA_evalBool_eq_hofstadterHbDFA (w : List (Bool × Bool)) :
    azMpDFA.evalBool w = hofstadterHbDFA.evalBool w := by
  rw [azMpDFA_eq_hofstadterHbDFA]

/-- `azMpDFA` and `hofstadterHbDFA` accept the exact same formal language over `Bool × Bool`. -/
theorem azMpDFA_accepts_eq_hofstadterHbDFA : azMpDFA.accepts = hofstadterHbDFA.accepts := by
  rw [azMpDFA_eq_hofstadterHbDFA]

/-! ### Section 5, Theorem 6 & Remark 7: Four-Value Relation and Index Characterizations -/

private lemma fib_four_eq : fib 4 = 3 := by decide
private lemma fib_five_eq : fib 5 = 5 := by decide

private lemma three_le_fib_of_four_le {k : ℕ} (hk : 4 ≤ k) : 3 ≤ fib k :=
  fib_four_eq ▸ fib_mono hk
private lemma five_le_fib_of_five_le {k : ℕ} (hk : 5 ≤ k) : 5 ≤ fib k :=
  fib_five_eq ▸ fib_mono hk

private lemma fib_sub_one_ne_fib {k : ℕ} (hk : 5 ≤ k) (j : ℕ) : fib k - 1 ≠ fib j := by
  rcases eq_or_lt_of_le hk with rfl | hk6
  · rw [show fib 5 - 1 = 4 by decide]
    rcases lt_or_ge j 5 with hj5 | hj5; · interval_cases j <;> decide
    have := five_le_fib_of_five_le hj5; omega
  · obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    have : fib (r + 2) = fib r + fib (r + 1) := fib_add_two
    have := three_le_fib_of_four_le (show 4 ≤ r by omega)
    rcases lt_or_ge j (r + 2) with hjk | hkj
    · have := fib_mono (show j ≤ r + 1 by omega); omega
    · have := fib_mono hkj; omega

private lemma exists_mem_zeckendorf_getLast_of_pos {x : ℕ} (hx : 1 ≤ x) :
    ∃ k₀ : ℕ, k₀ ∈ x.zeckendorf.getLast? := by
  cases hzl : x.zeckendorf with
  | nil =>
    have hsum := sum_zeckendorf_fib x
    rw [hzl] at hsum; simp at hsum; omega
  | cons a t => exact ⟨(a :: t).getLast (List.cons_ne_nil a t), List.getLast?_eq_some_getLast _⟩

private lemma getLast_eq_some_two_of_two_mem_rep :
    ∀ {l : List ℕ}, l.IsZeckendorfRep → 2 ∈ l → l.getLast? = some 2
  | [], _, hm => nomatch hm
  | [c], _, hm => by simp only [List.mem_singleton] at hm; simp [hm]
  | c :: d :: t, hl, hm => by
    have := hl.of_cons.two_le_of_mem List.mem_cons_self
    have := (List.pairwise_cons.mp hl.pairwise_add_two_le).1 d List.mem_cons_self
    simpa using getLast_eq_some_two_of_two_mem_rep hl.of_cons
      ((List.mem_cons.mp hm).resolve_left (by omega))

private lemma getLast_zeckendorf_eq_some_two_of_two_mem {n : ℕ} (h2 : 2 ∈ n.zeckendorf) :
    n.zeckendorf.getLast? = some 2 :=
  getLast_eq_some_two_of_two_mem_rep (isZeckendorfRep_zeckendorf n) h2

private lemma two_mem_zeckendorf_fib_two_mul_add_one_sub_one {m : ℕ} (hm : 1 ≤ m) :
    2 ∈ (fib (2 * m + 1) - 1).zeckendorf := by
  rw [zeckendorf_fib_two_mul_add_one_sub_one, List.mem_reverse, List.mem_map]
  exact ⟨0, List.mem_range.mpr hm, rfl⟩

private lemma getLast_zeckendorf_odd_of_even_fib_sub_one {m : ℕ} (hm : 2 ≤ m) :
    ∀ k ∈ (fib (2 * m) - 1).zeckendorf.getLast?, Odd k := by
  intro k hk
  have hmem := List.mem_of_mem_getLast? hk
  rw [zeckendorf_fib_two_mul_sub_one (by omega), List.mem_reverse, List.mem_map] at hmem
  rcases hmem with ⟨i, _, rfl⟩
  exact ⟨i + 1, by omega⟩

private lemma two_notMem_succ_zeckendorf_of_two_mem {x : ℕ} (h2 : 2 ∈ x.zeckendorf) :
    2 ∉ (x + 1).zeckendorf :=
  mem_range_fibSuccShift_iff.mp ⟨fibPredShift x, fibSuccShift_fibPredShift_of_two_mem h2⟩

private lemma venkatachalaF_succ_of_mem_lower {m : ℕ}
    (hmem : m ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0) :
    venkatachalaF (m + 1) = fibSuccShift m + 1 := by
  rcases hmem with ⟨k, _, hk⟩
  rw [venkatachalaF_eq_ite (by omega : 1 ≤ m + 1)]
  have hex : ∃ k : ℕ, m + 1 - 1 = ⌊(k : ℝ) * Real.goldenRatio⌋₊ :=
    ⟨k, by rw [Nat.add_sub_cancel, ← Beatty.natSeq_def, hk]⟩
  simp only [hex, ↓reduceIte]
  rw [← Beatty.natSeq_def, Beatty.natSeq_goldenRatio_succ]

private lemma venkatachalaF_succ_of_notMem_lower {m : ℕ} (hm : 1 ≤ m)
    (hmem : m ∉ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0) :
    venkatachalaF (m + 1) = fibPredShift m + 1 := by
  rw [venkatachalaF_eq_ite (by omega : 1 ≤ m + 1)]
  have hnot : ¬ ∃ k : ℕ, m + 1 - 1 = ⌊(k : ℝ) * Real.goldenRatio⌋₊ := by
    rintro ⟨k, hk⟩
    rw [Nat.add_sub_cancel, ← Beatty.natSeq_def] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp at hk; omega
    · exact hmem ⟨k, hk_pos, hk.symm⟩
  simp only [hnot, ↓reduceIte]
  rw [div_eq_mul_inv, ← Beatty.natSeq_def, Beatty.natSeq_inv_goldenRatio_succ]

private lemma golden_disj : Disjoint (Beatty.natSeq Real.goldenRatio '' Set.Ioi 0)
    (Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0) :=
  Beatty.disjoint_natSeq_pos Beatty.holderConjugate_goldenRatio Real.goldenRatio_irrational

private lemma succ_mem_lower_iff_two_notMem {m : ℕ} :
    m + 1 ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 ↔ 2 ∉ m.zeckendorf := by
  rw [← mem_range_fibSuccShift_iff]
  refine ⟨fun ⟨k, hk, heq⟩ ↦ ?_, fun ⟨q, hq⟩ ↦
    ⟨q + 1, Nat.succ_pos q, hq ▸ Beatty.natSeq_goldenRatio_succ q⟩⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Beatty.natSeq_goldenRatio_succ] at heq; exact ⟨q, by omega⟩

private lemma succ_mem_upper_iff_two_mem {m : ℕ} :
    m + 1 ∈ Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 ↔ 2 ∈ m.zeckendorf := by
  have hcov : m + 1 ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 ∪
      Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
    rw [Beatty.natSeq_pos_union Beatty.holderConjugate_goldenRatio Real.goldenRatio_irrational]
    exact Nat.le_add_left 1 m
  refine ⟨fun hup ↦ ?_, fun h2 ↦ hcov.resolve_left fun hl ↦ succ_mem_lower_iff_two_notMem.mp hl h2⟩
  by_contra hnot2
  exact Set.disjoint_left.mp golden_disj (succ_mem_lower_iff_two_notMem.mpr hnot2) hup

private lemma two_notMem_zeckendorf_of_getLast_odd {x : ℕ}
    (hodd : ∀ j ∈ x.zeckendorf.getLast?, Odd j) : 2 ∉ x.zeckendorf := fun h2 ↦ by
  have hlast := getLast_zeckendorf_eq_some_two_of_two_mem h2
  exact absurd (hodd 2 (Option.mem_def.mpr hlast)) (by decide)

private lemma azZ_eq_fibSuccShift_of_upper_succ {k : ℕ} (hk : 1 ≤ k) :
    azZ (Beatty.natSeq (Real.goldenRatio ^ 2) k + 1) =
      fibSuccShift (Beatty.natSeq (Real.goldenRatio ^ 2) k + 1) := by
  set m := Beatty.natSeq (Real.goldenRatio ^ 2) k
  have hm_pos : 1 ≤ m := Beatty.natSeq_pos Beatty.holderConjugate_goldenRatio.symm.lt.le hk
  have hm_odd : ∀ j ∈ m.zeckendorf.getLast?, Odd j :=
    (Beatty.mem_natSeq_goldenRatio_sq_pos_iff hm_pos).mp ⟨k, hk, rfl⟩
  have hm_not2 : 2 ∉ m.zeckendorf := two_notMem_zeckendorf_of_getLast_odd hm_odd
  have hn_ge3 : 3 ≤ m + 1 := by
    have h1 := (Beatty.natSeq_strictMono Beatty.holderConjugate_goldenRatio.symm.lt).monotone hk
    rw [Beatty.natSeq_goldenRatio_sq_one] at h1; omega
  have hev_n : ∀ j ∈ (m + 1).zeckendorf.getLast?, Even j :=
    (Beatty.mem_natSeq_goldenRatio_pos_iff (by omega)).mp
      (succ_mem_lower_iff_two_notMem.mpr hm_not2)
  rw [azZ_zeckendorf_cases (m + 1)]
  simp only [show m + 1 ≠ 0 by omega, show m + 1 ≠ 1 by omega, ↓reduceIte]
  split_ifs with hfib hfibm1
  · rfl
  · exfalso
    rcases hfibm1 with ⟨i, hi5, hi⟩
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · obtain ⟨k₀, hk₀⟩ := exists_mem_zeckendorf_getLast_of_pos (x := m + 1) (by omega)
      have hodd_i := getLast_zeckendorf_odd_of_even_fib_sub_one (m := j) (by omega) k₀
        (by simpa [two_mul, ← hi] using hk₀)
      exact Nat.not_odd_iff_even.mpr (hev_n k₀ hk₀) hodd_i
    · have hj2 : 2 ≤ j := by omega
      have hm_eq : m = fibSuccShift (fib (2 * j) - 1) := by
        have h1 : fib (2 * j + 1) - 1 = fibSuccShift (fib (2 * j) - 1) + 1 := by
          rw [fibSuccShift_eq_add_fibPredShift, fibPredShift_fib_two_mul_sub_one (by omega)]
          have : fib (2 * j + 1) = fib (2 * j - 1) + fib (2 * j) := by
            rw [show 2 * j + 1 = (2 * j - 1) + 2 by omega, show 2 * j = (2 * j - 1) + 1 by omega]
            exact fib_add_two
          have := fib_pos.mpr (show 0 < 2 * j - 1 by omega)
          have := fib_pos.mpr (show 0 < 2 * j by omega); omega
        omega
      have hlast_m : m.zeckendorf.getLast? = some 4 := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj2
        rw [hm_eq, zeckendorf_fibSuccShift, zeckendorf_fib_two_mul_sub_one (by omega),
          List.getLast?_map, List.getLast?_reverse, show r + 2 - 1 = r + 1 by omega,
          List.range_succ_eq_map]; rfl
      exact absurd (hm_odd 4 (Option.mem_def.mpr hlast_m)) (by decide)
  · rfl

private lemma azZ_upper_succ_eq_venkatachalaF_add_self {k : ℕ} (hk : 1 ≤ k) :
    let n := Beatty.natSeq (Real.goldenRatio ^ 2) k + 1
    azZ n = venkatachalaF n + n := by
  dsimp only
  set m := Beatty.natSeq (Real.goldenRatio ^ 2) k
  have hm1 : 1 ≤ m := Beatty.natSeq_pos Beatty.holderConjugate_goldenRatio.symm.lt.le hk
  have hm_not_low : m ∉ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 :=
    fun hl ↦ Set.disjoint_left.mp golden_disj hl ⟨k, hk, rfl⟩
  have hm_odd : ∀ j ∈ m.zeckendorf.getLast?, Odd j :=
    (Beatty.mem_natSeq_goldenRatio_sq_pos_iff hm1).mp ⟨k, hk, rfl⟩
  have hm_not2 : 2 ∉ m.zeckendorf := two_notMem_zeckendorf_of_getLast_odd hm_odd
  have hz := azZ_eq_fibSuccShift_of_upper_succ hk
  have hf := venkatachalaF_succ_of_notMem_lower hm1 hm_not_low
  have hp := fibPredShift_add_one_of_two_notMem hm_not2
  have hs := fibSuccShift_eq_add_fibPredShift (m + 1)
  change azZ (m + 1) = fibSuccShift (m + 1) at hz
  omega

private lemma azZ_case_A1 {m : ℕ} (hm : 1 ≤ m) (h2 : 2 ∈ m.zeckendorf) :
    (∃ k : ℕ, m + 1 = fib (2 * k + 1) ∧ azZ (m + 1) = venkatachalaF (m + 1)) ∨
      ((¬ ∃ k : ℕ, m + 1 = fib (2 * k + 1)) ∧ azZ (m + 1) + (m + 1) = venkatachalaF (m + 1)) := by
  have hm_low : m ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 := by
    rw [Beatty.mem_natSeq_goldenRatio_pos_iff hm]
    intro j hj; rw [getLast_zeckendorf_eq_some_two_of_two_mem h2, Option.mem_some_iff] at hj
    exact hj ▸ ⟨1, rfl⟩
  have hf_eq : venkatachalaF (m + 1) = fibSuccShift (m + 1) := by
    rw [venkatachalaF_succ_of_mem_lower hm_low, fibSuccShift_add_one_of_two_mem h2]
  have hn_up : m + 1 ∈ Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 :=
    succ_mem_upper_iff_two_mem.mpr h2
  have hn_odd : ∀ j ∈ (m + 1).zeckendorf.getLast?, Odd j :=
    (Beatty.mem_natSeq_goldenRatio_sq_pos_iff (by omega)).mp hn_up
  obtain ⟨k₀, hk₀⟩ := exists_mem_zeckendorf_getLast_of_pos (x := m + 1) (by omega)
  have hnot_ev : ¬ ∀ j ∈ (m + 1).zeckendorf.getLast?, Even j :=
    fun hev ↦ Nat.not_odd_iff_even.mpr (hev k₀ hk₀) (hn_odd k₀ hk₀)
  by_cases hodd_fib : ∃ k : ℕ, m + 1 = fib (2 * k + 1)
  · left
    rcases hodd_fib with ⟨k, hk⟩
    have hk1 : 1 ≤ k := by rcases k with _ | k'; · simp at hk; omega
                           · omega
    refine ⟨k, hk, ?_⟩
    rw [hf_eq, hk, azZ_fib (by omega), fibSuccShift_fib (by omega)]
  · right
    refine ⟨hodd_fib, ?_⟩
    have hnot_fib : ¬ ∃ i ≥ 3, m + 1 = fib i := by
      rintro ⟨i, hi3, hi⟩
      rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hj_mem : j + j ∈ (m + 1).zeckendorf.getLast? := by
          rw [hi, zeckendorf_fib (by omega)]; simp
        exact Nat.not_odd_iff_even.mpr ⟨j, rfl⟩ (hn_odd _ hj_mem)
      · exact hodd_fib ⟨j, hi⟩
    have hz_eq : azZ (m + 1) = fibPredShift (m + 1) := by
      rw [azZ_zeckendorf_cases (m + 1)]
      simp only [show m + 1 ≠ 0 by omega, show m + 1 ≠ 1 by omega, hnot_fib, hnot_ev, ↓reduceIte]
      split_ifs with hfibm1
      · rcases hfibm1 with ⟨i, hi5, hi⟩
        rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · have hj3 : 3 ≤ j := by omega
          have h5 := five_le_fib_of_five_le (show 5 ≤ j + j by omega)
          rw [hi, show fib (j + j) - 1 + 1 = fib (j + j) by omega, fibPredShift_fib (by omega),
            show j + j = 2 * j by omega, fibPredShift_fib_two_mul_sub_one (by omega)]
        · exfalso
          have h2_in := two_mem_zeckendorf_fib_two_mul_add_one_sub_one (m := j) (by omega)
          rw [← hi] at h2_in
          exact two_notMem_succ_zeckendorf_of_two_mem h2 h2_in
      · rfl
    rw [hz_eq, hf_eq, fibSuccShift_eq_add_fibPredShift]; omega

private lemma azZ_case_A2 {m : ℕ} (hm : 1 ≤ m)
    (hm_low : m ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0) (hnot2 : 2 ∉ m.zeckendorf) :
    ((∃ j ≥ 2, m + 1 = fib (2 * j + 1) - 1) ∧ azZ (m + 1) + (m + 1) = venkatachalaF (m + 1)) ∨
      ((¬ ∃ j ≥ 2, m + 1 = fib (2 * j + 1) - 1) ∧ azZ (m + 1) = venkatachalaF (m + 1) + 1) := by
  have hf_eq : venkatachalaF (m + 1) + 1 = fibSuccShift (m + 1) := by
    rw [venkatachalaF_succ_of_mem_lower hm_low, fibSuccShift_add_one_of_two_notMem hnot2]
  have hn_low : m + 1 ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 :=
    succ_mem_lower_iff_two_notMem.mpr hnot2
  have hev_n : ∀ j ∈ (m + 1).zeckendorf.getLast?, Even j :=
    (Beatty.mem_natSeq_goldenRatio_pos_iff (by omega)).mp hn_low
  by_cases hoddm1 : ∃ j ≥ 2, m + 1 = fib (2 * j + 1) - 1
  · left
    rcases hoddm1 with ⟨j, hj2, hj⟩
    refine ⟨⟨j, hj2, hj⟩, ?_⟩
    have hz : azZ (m + 1) = fibPredShift (m + 1) - 1 := by
      rw [hj, azZ_fib_sub_one (by omega), fibPredShift_fib_two_mul_add_one_sub_one,
        show 2 * j + 1 - 1 = 2 * j by omega]
    have hp_pos : 1 ≤ fibPredShift (m + 1) := by
      rw [hj, fibPredShift_fib_two_mul_add_one_sub_one]; exact fib_pos.mpr (by omega)
    have hs := fibSuccShift_eq_add_fibPredShift (m + 1)
    omega
  · right
    refine ⟨hoddm1, ?_⟩
    have hnot_fibm1 : ¬ ∃ i ≥ 5, m + 1 = fib i - 1 := by
      rintro ⟨i, hi5, hi⟩
      rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨k₀, hk₀⟩ := exists_mem_zeckendorf_getLast_of_pos (x := m + 1) (by omega)
        have hodd_i := getLast_zeckendorf_odd_of_even_fib_sub_one (m := j) (by omega) k₀
          (by simpa [two_mul, ← hi] using hk₀)
        exact Nat.not_odd_iff_even.mpr (hev_n k₀ hk₀) hodd_i
      · exact hoddm1 ⟨j, by omega, hi⟩
    have hz : azZ (m + 1) = fibSuccShift (m + 1) := by
      rw [azZ_zeckendorf_cases (m + 1)]
      simp only [show m + 1 ≠ 0 by omega, show m + 1 ≠ 1 by omega, hnot_fibm1, ↓reduceIte]
      split_ifs <;> rfl
    omega

private lemma azZ_venkatachalaF_exact_class (n : ℕ) :
    (azZ n = venkatachalaF n ∧ (n = 0 ∨ ∃ k : ℕ, n = fib (2 * k + 1))) ∨
    (azZ n = venkatachalaF n + n ∧
      (n = 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ n = ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1)) ∨
    (azZ n = venkatachalaF n + 1 ∧ 2 ≤ n ∧
      (∃ k : ℕ, 1 ≤ k ∧ n - 1 = ⌊(k : ℝ) * Real.goldenRatio⌋₊) ∧
      2 ∉ (n - 1).zeckendorf ∧ ¬ ∃ j : ℕ, 2 ≤ j ∧ n = fib (2 * j + 1) - 1) ∨
    (azZ n + n = venkatachalaF n ∧ (n = 0 ∨
      ((∃ k : ℕ, 1 ≤ k ∧ n = ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋₊) ∧
        ¬ ∃ j : ℕ, n = fib (2 * j + 1)) ∨
      ∃ j : ℕ, 2 ≤ j ∧ n = fib (2 * j + 1) - 1)) := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · exact Or.inl ⟨by simp, Or.inl rfl⟩
    · exact Or.inl ⟨by simp, Or.inr ⟨0, by simp⟩⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    have hm1 : 1 ≤ m := by omega
    have hcov : m ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 ∪
        Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
      rw [Beatty.natSeq_pos_union Beatty.holderConjugate_goldenRatio Real.goldenRatio_irrational]
      exact hm1
    rcases hcov with hm_low | ⟨k, hk, hmk⟩
    · by_cases h2 : 2 ∈ m.zeckendorf
      · rcases azZ_case_A1 hm1 h2 with ⟨k, hk_eq, hP1⟩ | ⟨hnfib, hP4⟩
        · exact Or.inl ⟨hP1, Or.inr ⟨k, hk_eq⟩⟩
        · rcases succ_mem_upper_iff_two_mem.mpr h2 with ⟨r, hr, hr_eq⟩
          exact Or.inr (Or.inr (Or.inr ⟨hP4, Or.inr (Or.inl
            ⟨⟨r, hr, by rw [← Beatty.natSeq_def, hr_eq]⟩, hnfib⟩)⟩))
      · rcases azZ_case_A2 hm1 hm_low h2 with ⟨hoddm1, hP4⟩ | ⟨hnoddm1, hP3⟩
        · exact Or.inr (Or.inr (Or.inr ⟨hP4, Or.inr (Or.inr hoddm1)⟩))
        · rcases hm_low with ⟨k, hk, hk_eq⟩
          exact Or.inr (Or.inr (Or.inl ⟨hP3, hn2,
            ⟨k, hk, by rw [Nat.add_sub_cancel, ← Beatty.natSeq_def, hk_eq]⟩,
            by rwa [Nat.add_sub_cancel], hnoddm1⟩))
    · subst hmk
      exact Or.inr (Or.inl ⟨azZ_upper_succ_eq_venkatachalaF_add_self hk,
        Or.inr ⟨k, hk, by rw [← Beatty.natSeq_def]⟩⟩)

/-- **Four-value relation between `azZ` and `venkatachalaF` (natural-number disjunction form)**:
for every `n : ℕ`, either `azZ n = venkatachalaF n`, `azZ n = venkatachalaF n + n`,
`azZ n = venkatachalaF n + 1`, or `azZ n + n = venkatachalaF n`. -/
theorem azZ_eq_or_venkatachalaF (n : ℕ) :
    azZ n = venkatachalaF n ∨ azZ n = venkatachalaF n + n ∨
      azZ n = venkatachalaF n + 1 ∨ azZ n + n = venkatachalaF n := by
  rcases azZ_venkatachalaF_exact_class n with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
    Or.inr (Or.inr (Or.inr h))]

/-- **Four-value relation between `azZ` and `venkatachalaF` (integer set-membership form)**:
for every `n : ℕ`, `(azZ n : ℤ)` belongs to
`{venkatachalaF n, venkatachalaF n + n, venkatachalaF n + 1, venkatachalaF n - n}` in `ℤ`. -/
theorem azZ_intCast_mem_venkatachalaF_set (n : ℕ) :
    (azZ n : ℤ) ∈ ({(venkatachalaF n : ℤ), (venkatachalaF n : ℤ) + (n : ℤ),
      (venkatachalaF n : ℤ) + 1, (venkatachalaF n : ℤ) - (n : ℤ)} : Set ℤ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases azZ_eq_or_venkatachalaF n with h | h | h | h
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr (Or.inl (by exact_mod_cast h))
  · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast h)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

/-- **Four-value relation between `azZ` and `venkatachalaF` (natural-number set-membership form)**:
for every `n : ℕ`, `azZ n` belongs to
`{venkatachalaF n, venkatachalaF n + n, venkatachalaF n + 1, venkatachalaF n - n}` in `ℕ`. -/
theorem azZ_mem_venkatachalaF_set (n : ℕ) :
    azZ n ∈ ({venkatachalaF n, venkatachalaF n + n, venkatachalaF n + 1,
      venkatachalaF n - n} : Set ℕ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases azZ_eq_or_venkatachalaF n with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

private lemma four_char_disjoint_of_pos {n : ℕ} (hn : 1 ≤ n) :
    let Q1 := n = 0 ∨ ∃ k : ℕ, n = fib (2 * k + 1)
    let Q2 := n = 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ n = ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1
    let Q3 := 2 ≤ n ∧ (∃ k : ℕ, 1 ≤ k ∧ n - 1 = ⌊(k : ℝ) * Real.goldenRatio⌋₊) ∧
      2 ∉ (n - 1).zeckendorf ∧ ¬ ∃ j : ℕ, 2 ≤ j ∧ n = fib (2 * j + 1) - 1
    let Q4 := n = 0 ∨ ((∃ k : ℕ, 1 ≤ k ∧ n = ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋₊) ∧
      ¬ ∃ j : ℕ, n = fib (2 * j + 1)) ∨ ∃ j : ℕ, 2 ≤ j ∧ n = fib (2 * j + 1) - 1
    ¬ (Q1 ∧ Q2) ∧ ¬ (Q1 ∧ Q3) ∧ ¬ (Q1 ∧ Q4) ∧ ¬ (Q2 ∧ Q3) ∧ ¬ (Q2 ∧ Q4) ∧ ¬ (Q3 ∧ Q4) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h0 | ⟨j, rfl⟩, h0' | ⟨k, hk, heq⟩⟩ <;> try omega
    rw [← Beatty.natSeq_def] at heq
    have hm1 := Beatty.natSeq_pos Beatty.holderConjugate_goldenRatio.symm.lt.le hk
    have hm_not2 := two_notMem_zeckendorf_of_getLast_odd
      ((Beatty.mem_natSeq_goldenRatio_sq_pos_iff hm1).mp ⟨k, hk, rfl⟩)
    have hj1 : 1 ≤ j := by
      rcases j with _ | _
      · rw [Nat.mul_zero, Nat.zero_add, fib_one] at heq; omega
      · omega
    exact hm_not2 ((show Beatty.natSeq (Real.goldenRatio ^ 2) k = fib (2 * j + 1) - 1 by omega) ▸
      two_mem_zeckendorf_fib_two_mul_add_one_sub_one hj1)
  · rintro ⟨h0 | ⟨j, rfl⟩, h2le, _, hnot2, _⟩ <;> try omega
    have hj1 : 1 ≤ j := by
      rcases j with _ | _
      · rw [Nat.mul_zero, Nat.zero_add, fib_one] at h2le; omega
      · omega
    exact hnot2 (two_mem_zeckendorf_fib_two_mul_add_one_sub_one hj1)
  · rintro ⟨h0 | ⟨j, rfl⟩, h0' | ⟨_, hnf⟩ | ⟨r, hr2, hreq⟩⟩ <;> try omega
    · exact hnf ⟨j, rfl⟩
    · exact fib_sub_one_ne_fib (by omega) (2 * j + 1) hreq.symm
  · rintro ⟨h0 | ⟨k, hk, heq⟩, _, ⟨r, hr, hreq⟩, _, _⟩ <;> try omega
    rw [← Beatty.natSeq_def] at heq hreq
    exact Set.disjoint_left.mp golden_disj ⟨r, hr, by omega⟩ ⟨k, hk, rfl⟩
  · rintro ⟨h0 | ⟨k, hk, heq⟩, h0' | ⟨⟨r, hr, hreq⟩, _⟩ | ⟨j, hj2, hjeq⟩⟩ <;> try omega
    · rw [← Beatty.natSeq_def] at heq hreq
      have hm1 := Beatty.natSeq_pos Beatty.holderConjugate_goldenRatio.symm.lt.le hk
      have hm_not2 := two_notMem_zeckendorf_of_getLast_odd
        ((Beatty.mem_natSeq_goldenRatio_sq_pos_iff hm1).mp ⟨k, hk, rfl⟩)
      exact hm_not2 (succ_mem_upper_iff_two_mem.mp ⟨r, hr, by omega⟩)
    · rw [← Beatty.natSeq_def] at heq
      have hm1 := Beatty.natSeq_pos Beatty.holderConjugate_goldenRatio.symm.lt.le hk
      have hm_odd := (Beatty.mem_natSeq_goldenRatio_sq_pos_iff hm1).mp ⟨k, hk, rfl⟩
      have hm_eq : Beatty.natSeq (Real.goldenRatio ^ 2) k = fibSuccShift (fib (2 * j) - 1) := by
        rw [fibSuccShift_eq_add_fibPredShift, fibPredShift_fib_two_mul_sub_one (by omega)]
        have : fib (2 * j + 1) = fib (2 * j - 1) + fib (2 * j) := by
          rw [show 2 * j + 1 = (2 * j - 1) + 2 by omega,
            show 2 * j = (2 * j - 1) + 1 by omega]; exact fib_add_two
        have := fib_pos.mpr (show 0 < 2 * j - 1 by omega)
        have := fib_pos.mpr (show 0 < 2 * j by omega); omega
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hj2
      have hlast_m : (Beatty.natSeq (Real.goldenRatio ^ 2) k).zeckendorf.getLast? = some 4 := by
        rw [hm_eq, zeckendorf_fibSuccShift, zeckendorf_fib_two_mul_sub_one (by omega),
          List.getLast?_map, List.getLast?_reverse, show q + 2 - 1 = q + 1 by omega,
          List.range_succ_eq_map]; rfl
      exact absurd (hm_odd 4 (Option.mem_def.mpr hlast_m)) (by decide)
  · rintro ⟨⟨h2le, _, hnot2, hnoddm1⟩, h0 | ⟨⟨r, hr, hreq⟩, _⟩ | hoddm1⟩ <;> try omega
    · rw [← Beatty.natSeq_def] at hreq
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
      exact hnot2 (succ_mem_upper_iff_two_mem.mp ⟨r, hr, hreq.symm⟩)
    · exact hnoddm1 hoddm1

private lemma four_cases_disjoint_of_pos {n : ℕ} (hn : 1 ≤ n) :
    let P1 := azZ n = venkatachalaF n
    let P2 := azZ n = venkatachalaF n + n
    let P3 := azZ n = venkatachalaF n + 1
    let P4 := azZ n + n = venkatachalaF n
    ¬ (P1 ∧ P2) ∧ ¬ (P1 ∧ P3) ∧ ¬ (P1 ∧ P4) ∧ ¬ (P2 ∧ P3) ∧ ¬ (P2 ∧ P4) ∧ ¬ (P3 ∧ P4) := by
  dsimp only
  rcases eq_or_lt_of_le hn with rfl | hn2 <;>
    refine ⟨by omega, by omega, by omega, ?_, by omega, by omega⟩
  · simp
  · omega

/-- Exact characterization of `azZ n = venkatachalaF n`: `azZ n = venkatachalaF n` holds if and
only if `n = 0` or `n = fib (2 * k + 1)` for some `k : ℕ`. -/
theorem azZ_eq_venkatachalaF_iff (n : ℕ) :
    azZ n = venkatachalaF n ↔ n = 0 ∨ ∃ k : ℕ, n = fib (2 * k + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  rcases four_cases_disjoint_of_pos hn with ⟨hd12, hd13, hd14, _, _, _⟩
  rcases four_char_disjoint_of_pos hn with ⟨hq12, hq13, hq14, _, _, _⟩
  rcases azZ_venkatachalaF_exact_class n with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · exact ⟨fun _ ↦ hQ, fun _ ↦ hP⟩
  · exact ⟨fun h ↦ (hd12 ⟨h, hP⟩).elim, fun h ↦ (hq12 ⟨h, hQ⟩).elim⟩
  · exact ⟨fun h ↦ (hd13 ⟨h, hP⟩).elim, fun h ↦ (hq13 ⟨h, hQ⟩).elim⟩
  · exact ⟨fun h ↦ (hd14 ⟨h, hP⟩).elim, fun h ↦ (hq14 ⟨h, hQ⟩).elim⟩

/-- Exact upper-Wythoff characterization of `azZ n = venkatachalaF n + n` (`ℕ`-floor form):
`azZ n = venkatachalaF n + n` holds if and only if `n = 0` or
`n = ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1` for some `k : ℕ` with `1 ≤ k`. -/
theorem azZ_eq_venkatachalaF_add_self_iff (n : ℕ) :
    azZ n = venkatachalaF n + n ↔
      n = 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ n = ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  rcases four_cases_disjoint_of_pos hn with ⟨hd12, _, _, hd23, hd24, _⟩
  rcases four_char_disjoint_of_pos hn with ⟨hq12, _, _, hq23, hq24, _⟩
  rcases azZ_venkatachalaF_exact_class n with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · exact ⟨fun h ↦ (hd12 ⟨hP, h⟩).elim, fun h ↦ (hq12 ⟨hQ, h⟩).elim⟩
  · exact ⟨fun _ ↦ hQ, fun _ ↦ hP⟩
  · exact ⟨fun h ↦ (hd23 ⟨h, hP⟩).elim, fun h ↦ (hq23 ⟨h, hQ⟩).elim⟩
  · exact ⟨fun h ↦ (hd24 ⟨h, hP⟩).elim, fun h ↦ (hq24 ⟨h, hQ⟩).elim⟩

/-- Exact upper-Wythoff characterization of `(azZ n : ℤ) = venkatachalaF n + n` (`ℤ`-floor form):
`(azZ n : ℤ) = (venkatachalaF n : ℤ) + (n : ℤ)` holds if and only if `n = 0` or
`(n : ℤ) = ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋ + 1` for some `k : ℤ` with `1 ≤ k`. -/
theorem azZ_intCast_eq_venkatachalaF_add_self_iff (n : ℕ) :
    (azZ n : ℤ) = (venkatachalaF n : ℤ) + (n : ℤ) ↔
      n = 0 ∨ ∃ k : ℤ, 1 ≤ k ∧ (n : ℤ) = ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋ + 1 := by
  have hcast : ((azZ n : ℤ) = (venkatachalaF n : ℤ) + (n : ℤ)) ↔
      azZ n = venkatachalaF n + n := by rw [← Nat.cast_add]; exact Int.ofNat_inj
  rw [hcast, azZ_eq_venkatachalaF_add_self_iff]
  refine or_congr Iff.rfl ⟨fun ⟨k, hk, hn⟩ ↦ ?_, fun ⟨k, hk, hn⟩ ↦ ?_⟩
  · have hnn := mul_nonneg k.cast_nonneg Beatty.holderConjugate_goldenRatio.symm.pos.le
    refine ⟨(k : ℤ), by exact_mod_cast hk, ?_⟩
    rw [hn, Nat.cast_add, Nat.cast_one, Int.natCast_floor_eq_floor hnn]; push_cast; rfl
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    have hnn := mul_nonneg m.cast_nonneg Beatty.holderConjugate_goldenRatio.symm.pos.le
    refine ⟨m, by omega, Int.ofNat_inj.mp ?_⟩
    rw [Nat.cast_add, Nat.cast_one, Int.natCast_floor_eq_floor hnn]; simpa using hn

/-- Exact characterization of `azZ n = venkatachalaF n + 1`: `azZ n = venkatachalaF n + 1` holds if
and only if `2 ≤ n`, `n - 1` lies in the positive lower Wythoff set
`{⌊k φ⌋₊ | k ≥ 1}`, `2 ∉ (n - 1).zeckendorf`, and `n` is not of the form `fib (2 * j + 1) - 1` for
any `j ≥ 2`. -/
theorem azZ_eq_venkatachalaF_add_one_iff (n : ℕ) :
    azZ n = venkatachalaF n + 1 ↔
      2 ≤ n ∧ (∃ k : ℕ, 1 ≤ k ∧ n - 1 = ⌊(k : ℝ) * Real.goldenRatio⌋₊) ∧
        2 ∉ (n - 1).zeckendorf ∧ ¬ ∃ j : ℕ, 2 ≤ j ∧ n = fib (2 * j + 1) - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  rcases four_cases_disjoint_of_pos hn with ⟨_, hd13, _, hd23, _, hd34⟩
  rcases four_char_disjoint_of_pos hn with ⟨_, hq13, _, hq23, _, hq34⟩
  rcases azZ_venkatachalaF_exact_class n with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · exact ⟨fun h ↦ (hd13 ⟨hP, h⟩).elim, fun h ↦ (hq13 ⟨hQ, h⟩).elim⟩
  · exact ⟨fun h ↦ (hd23 ⟨hP, h⟩).elim, fun h ↦ (hq23 ⟨hQ, h⟩).elim⟩
  · exact ⟨fun _ ↦ hQ, fun _ ↦ hP⟩
  · exact ⟨fun h ↦ (hd34 ⟨h, hP⟩).elim, fun h ↦ (hq34 ⟨h, hQ⟩).elim⟩

/-- Exact characterization of `azZ n + n = venkatachalaF n`: `azZ n + n = venkatachalaF n` holds if
and only if `n = 0`, or `n` is a non-Fibonacci positive upper Wythoff number
(`(∃ k : ℕ, 1 ≤ k ∧ n = ⌊k φ^2⌋₊) ∧ ¬ ∃ j : ℕ, n = fib (2 * j + 1)`), or `n = fib (2 * j + 1) - 1`
for some `j : ℕ` with `2 ≤ j`. -/
theorem azZ_add_self_eq_venkatachalaF_iff (n : ℕ) :
    azZ n + n = venkatachalaF n ↔
      n = 0 ∨ ((∃ k : ℕ, 1 ≤ k ∧ n = ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋₊) ∧
        ¬ ∃ j : ℕ, n = fib (2 * j + 1)) ∨ ∃ j : ℕ, 2 ≤ j ∧ n = fib (2 * j + 1) - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  rcases four_cases_disjoint_of_pos hn with ⟨_, _, hd14, _, hd24, hd34⟩
  rcases four_char_disjoint_of_pos hn with ⟨_, _, hq14, _, hq24, hq34⟩
  rcases azZ_venkatachalaF_exact_class n with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · exact ⟨fun h ↦ (hd14 ⟨hP, h⟩).elim, fun h ↦ (hq14 ⟨hQ, h⟩).elim⟩
  · exact ⟨fun h ↦ (hd24 ⟨hP, h⟩).elim, fun h ↦ (hq24 ⟨hQ, h⟩).elim⟩
  · exact ⟨fun h ↦ (hd34 ⟨hP, h⟩).elim, fun h ↦ (hq34 ⟨hQ, h⟩).elim⟩
  · exact ⟨fun _ ↦ hQ, fun _ ↦ hP⟩

end Papers.arxiv_2308_06544
