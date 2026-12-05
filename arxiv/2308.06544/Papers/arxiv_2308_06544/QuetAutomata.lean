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

public import Papers.arxiv_2308_06544.QuetSequence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Synchronized Fibonacci Automata for Quet's Sequences `quetA` and `quetB`

Companion module to `Papers.arxiv_2308_06544.QuetSequence` formalizing Figures 6 and 7 of
Section 6.2 (`venkat2.tex`, lines 680–775; `queta.pdf` and `quetb.pdf`) of Jeffrey Shallit,
*Proving properties of some greedily-defined integer recurrences via automata theory*
(`arXiv:2308.06544`), verified under standard Lean axioms via
`PartialFinDFA.computesZeckendorfFun_of_cert_of_invariant`:

1. **`quetBDFA`** (`quetb.pdf`, Figure 7): `17`-state synchronized Fibonacci automaton with `33`
   transitions computing `quetB` (`B_{-1}(n)`) in most-significant-digit Zeckendorf numeration
   (`computesZeckendorfFun_quetBDFA`).
2. **`quetADFA`** (`queta.pdf`, Figure 6): `29`-state synchronized Fibonacci automaton with `52`
   transitions computing `quetA` (`A_{-1}(n)`) in most-significant-digit Zeckendorf numeration
   (`computesZeckendorfFun_quetADFA`).

## Main declarations

* `quetBDFA`, `computesZeckendorfFun_quetBDFA`.
* `quetADFA`, `computesZeckendorfFun_quetADFA`.

## Source correspondence

* `venkat2.tex` (`arXiv:2308.06544`), Section 6.2:
  * Figure 7 (`\label{fig7}`, `quetb.pdf`, lines 728–734): `quetBDFA`,
    `computesZeckendorfFun_quetBDFA`.
  * Figure 6 (`\label{fig6}`, `queta.pdf`, lines 720–726): `quetADFA`,
    `computesZeckendorfFun_quetADFA`.

## Formalization Notes

None (see `Papers.arxiv_2308_06544.QuetSequence` for the Section 6.2 typographical slips in
`venkat2.tex` lines 657 and 693).
-/

public section

namespace Papers.arxiv_2308_06544

open Automata Nat

/-! ### Shared Zeckendorf transition predicates and step lemmas -/

private def HasP (n : ℕ) : Prop :=
  3 ≤ n.zeckendorf.length ∧ 2 ∈ n.zeckendorf ∧ ∀ k ∈ (n.zeckendorf.dropLast).getLast?, Even k
private def PenultEven (n : ℕ) : Prop := ∀ k ∈ (n.zeckendorf.dropLast).getLast?, Even k
private def PenultOdd (n : ℕ) : Prop := ∀ k ∈ (n.zeckendorf.dropLast).getLast?, Odd k
private def IsFibGe (m n : ℕ) : Prop := ∃ k, m ≤ k ∧ n = fib k
private def LastEvenGe4 (n : ℕ) : Prop :=
  2 ≤ n.zeckendorf.length ∧ ∀ k ∈ n.zeckendorf.getLast?, 4 ≤ k ∧ Even k
private def LastOddGe5 (n : ℕ) : Prop :=
  2 ≤ n.zeckendorf.length ∧ ∀ k ∈ n.zeckendorf.getLast?, 5 ≤ k ∧ Odd k

private lemma zeck_zero' : (0 : ℕ).zeckendorf = [] := zeckendorf_zero
private lemma zeck_one' : (1 : ℕ).zeckendorf = [2] := zeckendorf_fib (k := 2) le_rfl
private lemma zeck_two' : (2 : ℕ).zeckendorf = [3] := zeckendorf_fib (k := 3) (by decide)
private lemma zeck_three' : (3 : ℕ).zeckendorf = [4] := zeckendorf_fib (k := 4) (by decide)
private lemma zeck_four' : (4 : ℕ).zeckendorf = [4, 2] :=
  (show (([4, 2] : List ℕ).map fib).sum = 4 by decide) ▸ zeckendorf_sum_fib
    (List.isZeckendorfRep_cons_iff.mpr ⟨by decide, by simp,
      List.isZeckendorfRep_singleton_iff.mpr le_rfl⟩)
private lemma zeck_five' : (5 : ℕ).zeckendorf = [5] := zeckendorf_fib (k := 5) (by decide)
private lemma fs_zero : fibSuccShift 0 = 0 := fibSuccShift_zero
private lemma fs_one : fibSuccShift 1 = 2 := by rw [fibSuccShift_def, zeck_one']; rfl
private lemma fs_two : fibSuccShift 2 = 3 := by rw [fibSuccShift_def, zeck_two']; rfl
private lemma fs_three : fibSuccShift 3 = 5 := by rw [fibSuccShift_def, zeck_three']; rfl
private lemma fs_four : fibSuccShift 4 = 7 := by rw [fibSuccShift_def, zeck_four']; rfl
private lemma fs_five : fibSuccShift 5 = 8 := by rw [fibSuccShift_def, zeck_five']; rfl
private lemma fp_two : fibPredShift 2 = 1 := by rw [fibPredShift_def, zeck_two']; rfl
private lemma fp_three : fibPredShift 3 = 2 := by rw [fibPredShift_def, zeck_three']; rfl
private lemma fp_four : fibPredShift 4 = 3 := by rw [fibPredShift_def, zeck_four']; rfl
private lemma fp_five : fibPredShift 5 = 3 := by rw [fibPredShift_def, zeck_five']; rfl

private lemma fib_four_eq : fib 4 = 3 := rfl
private lemma fib_five_eq : fib 5 = 5 := rfl

private lemma ne_nil_of_len_ge_two {n : ℕ} (h : 2 ≤ n.zeckendorf.length) : n.zeckendorf ≠ [] :=
  fun hnil ↦ by rw [hnil] at h; simp at h
private lemma two_notMem_of_getLast_ge {n m : ℕ} (hne : n.zeckendorf ≠ [])
    (hlast : ∀ k ∈ n.zeckendorf.getLast?, m ≤ k) (hm : 3 ≤ m) : 2 ∉ n.zeckendorf := fun h2 ↦ by
  have hsplit : n.zeckendorf.dropLast ++ [n.zeckendorf.getLast hne] = n.zeckendorf :=
    List.dropLast_append_getLast hne
  have hm_le : m ≤ n.zeckendorf.getLast hne := hlast _ (List.getLast?_eq_some_getLast hne)
  rw [← hsplit, List.mem_append, List.mem_singleton] at h2
  rcases h2 with hp | hl
  · have hrep := hsplit.symm ▸ isZeckendorfRep_zeckendorf n
    have := (List.pairwise_append.mp hrep.pairwise_add_two_le).2.2 2 hp _
      (List.mem_singleton_self _)
    omega
  · omega
private lemma two_notMem_of_three_mem' {n : ℕ} (h3 : 3 ∈ n.zeckendorf) : 2 ∉ n.zeckendorf := by
  have hne : n.zeckendorf ≠ [] := fun h0 ↦ by rw [h0] at h3; simp at h3
  have hsplit : n.zeckendorf.dropLast ++ [n.zeckendorf.getLast hne] = n.zeckendorf :=
    List.dropLast_append_getLast hne
  have hrep := hsplit.symm ▸ isZeckendorfRep_zeckendorf n
  have hlast3 : n.zeckendorf.getLast hne = 3 := by
    rw [← hsplit, List.mem_append, List.mem_singleton] at h3
    rcases h3 with hp | hl
    · have := (List.pairwise_append.mp hrep.pairwise_add_two_le).2.2 3 hp _
        (List.mem_singleton_self _)
      have := (isZeckendorfRep_zeckendorf n).two_le_of_mem (List.getLast_mem hne); omega
    · exact hl.symm
  exact two_notMem_of_getLast_ge hne (fun k hk ↦ by
    rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hk; omega) le_rfl
private lemma three_notMem_of_two_mem' {n : ℕ} (h2 : 2 ∈ n.zeckendorf) : 3 ∉ n.zeckendorf :=
  fun h3 ↦ two_notMem_of_three_mem' h3 h2
private lemma three_notMem_of_getLast_ge {n m : ℕ} (hne : n.zeckendorf ≠ [])
    (hlast : ∀ k ∈ n.zeckendorf.getLast?, m ≤ k) (hm : 4 ≤ m) : 3 ∉ n.zeckendorf := fun h3 ↦ by
  have hsplit : n.zeckendorf.dropLast ++ [n.zeckendorf.getLast hne] = n.zeckendorf :=
    List.dropLast_append_getLast hne
  have hm_le : m ≤ n.zeckendorf.getLast hne := hlast _ (List.getLast?_eq_some_getLast hne)
  rw [← hsplit, List.mem_append, List.mem_singleton] at h3
  rcases h3 with hp | hl
  · have hrep := hsplit.symm ▸ isZeckendorfRep_zeckendorf n
    have := (List.pairwise_append.mp hrep.pairwise_add_two_le).2.2 3 hp _
      (List.mem_singleton_self _)
    omega
  · omega
private lemma two_notMem_fibPredShift_of_not_two_three {n : ℕ}
    (h2 : 2 ∉ n.zeckendorf) (h3 : 3 ∉ n.zeckendorf) : 2 ∉ (fibPredShift n).zeckendorf := by
  obtain ⟨m, rfl⟩ := mem_range_fibSuccShift_iff.mpr h2
  rw [fibPredShift_fibSuccShift]; intro h2m
  exact h3 (by rw [zeckendorf_fibSuccShift, List.mem_map]; exact ⟨2, h2m, rfl⟩)
private lemma fibSuccShift_fibPredShift_add_one_of_three_mem' {n : ℕ} (h3 : 3 ∈ n.zeckendorf) :
    fibSuccShift (fibPredShift n + 1) = n + 1 := by
  obtain ⟨m, rfl⟩ := mem_range_fibSuccShift_iff.mpr (two_notMem_of_three_mem' h3)
  rw [zeckendorf_fibSuccShift, List.mem_map] at h3; rcases h3 with ⟨k, hk, hk3⟩
  rw [fibPredShift_fibSuccShift, fibSuccShift_add_one_of_two_mem ((by omega : k = 2) ▸ hk)]
private lemma two_notMem_of_isFibGe {m n : ℕ} (hm : 3 ≤ m) (hf : IsFibGe m n) :
    2 ∉ n.zeckendorf := by
  rcases hf with ⟨k, hk, rfl⟩; rw [zeckendorf_fib (by omega)]; simp; omega
private lemma three_notMem_of_isFibGe {m n : ℕ} (hm : 4 ≤ m) (hf : IsFibGe m n) :
    3 ∉ n.zeckendorf := by
  rcases hf with ⟨k, hk, rfl⟩; rw [zeckendorf_fib (by omega)]; simp; omega
private lemma two_notMem_of_lastEvenGe4 {n : ℕ} (h : LastEvenGe4 n) : 2 ∉ n.zeckendorf :=
  two_notMem_of_getLast_ge (ne_nil_of_len_ge_two h.1) (fun k hk ↦ (h.2 k hk).1) (by decide)
private lemma three_notMem_of_lastEvenGe4 {n : ℕ} (h : LastEvenGe4 n) : 3 ∉ n.zeckendorf :=
  three_notMem_of_getLast_ge (ne_nil_of_len_ge_two h.1) (fun k hk ↦ (h.2 k hk).1) le_rfl
private lemma two_notMem_of_lastOddGe5 {n : ℕ} (h : LastOddGe5 n) : 2 ∉ n.zeckendorf :=
  two_notMem_of_getLast_ge (ne_nil_of_len_ge_two h.1) (fun k hk ↦ (h.2 k hk).1) (by decide)
private lemma three_notMem_of_lastOddGe5 {n : ℕ} (h : LastOddGe5 n) : 3 ∉ n.zeckendorf :=
  three_notMem_of_getLast_ge (ne_nil_of_len_ge_two h.1) (fun k hk ↦ (h.2 k hk).1) (by decide)
private lemma three_le_of_isFibGe4 {n : ℕ} (h : IsFibGe 4 n) : 3 ≤ n := by
  rcases h with ⟨k, hk, rfl⟩; have := fib_mono hk; rw [fib_four_eq] at this; omega
private lemma four_le_of_len_ge_two {n : ℕ} (h : 2 ≤ n.zeckendorf.length) : 4 ≤ n := by
  by_contra hlt; have : n < 4 := by omega
  interval_cases n
  · rw [zeck_zero'] at h; simp at h
  · rw [zeck_one'] at h; simp at h
  · rw [zeck_two'] at h; simp at h
  · rw [zeck_three'] at h; simp at h
private lemma six_le_of_len_ge_three {n : ℕ} (h : 3 ≤ n.zeckendorf.length) : 6 ≤ n := by
  by_contra hlt; have : n < 6 := by omega
  interval_cases n
  · rw [zeck_zero'] at h; simp at h
  · rw [zeck_one'] at h; simp at h
  · rw [zeck_two'] at h; simp at h
  · rw [zeck_three'] at h; simp at h
  · rw [zeck_four'] at h; simp at h
  · rw [zeck_five'] at h; simp at h
private lemma six_le_of_len_ge_two_three_mem {n : ℕ} (hlen : 2 ≤ n.zeckendorf.length)
    (h3 : 3 ∈ n.zeckendorf) : 6 ≤ n := by
  have h4 := four_le_of_len_ge_two hlen
  by_contra hlt; have : n = 4 ∨ n = 5 := by omega
  rcases this with rfl | rfl
  · rw [zeck_four'] at h3; simp at h3
  · rw [zeck_five'] at h3; simp at h3
private lemma not_hasP_of_two_notMem {n : ℕ} (h : 2 ∉ n.zeckendorf) : ¬ HasP n := fun hp ↦ h hp.2.1
private lemma penult_not_both {n : ℕ} (h2 : 2 ≤ n.zeckendorf.length)
    (he : PenultEven n) (ho : PenultOdd n) : False := by
  have hne : n.zeckendorf.dropLast ≠ [] := fun h0 ↦ by
    have := congrArg List.length h0; simp at this; omega
  have hg := List.getLast?_eq_some_getLast hne
  exact (Nat.not_odd_iff_even.mpr (he _ hg)) (ho _ hg)

/-! #### Transition combinators on Zeckendorf representations -/

private lemma step_isFibGe {m n : ℕ} (hm : 2 ≤ m) (h : IsFibGe m n) :
    IsFibGe (m + 1) (fibSuccShift n) := by
  rcases h with ⟨k, hk, rfl⟩
  refine ⟨k + 1, by omega, ?_⟩
  apply zeckendorfOrderIso.injective; ext1
  rw [coe_zeckendorfOrderIso_apply, coe_zeckendorfOrderIso_apply, zeckendorf_fibSuccShift,
    zeckendorf_fib (by omega), zeckendorf_fib (by omega)]; rfl
private lemma step_fib_to_len2_two {m n : ℕ} (hm : 3 ≤ m) (h : IsFibGe m n) :
    (fibSuccShift n + 1).zeckendorf.length = 2 ∧ 2 ∈ (fibSuccShift n + 1).zeckendorf ∧
      ¬ HasP (fibSuccShift n + 1) := by
  rcases h with ⟨k, hk, rfl⟩
  have hnot2 : 2 ∉ (fib k).zeckendorf := by rw [zeckendorf_fib (by omega)]; simp; omega
  have hzn : (fibSuccShift (fib k) + 1).zeckendorf = [k + 1, 2] := by
    rw [zeckendorf_fibSuccShift_add_one hnot2, zeckendorf_fib (by omega)]; rfl
  refine ⟨by rw [hzn]; rfl, by rw [hzn]; simp,
    fun hp ↦ by have := hp.1; rw [hzn] at this; simp at this⟩
private lemma step_two_mem_to_three_mem {n : ℕ} (h2 : 2 ∈ n.zeckendorf) :
    (fibSuccShift n).zeckendorf.length = n.zeckendorf.length ∧
      3 ∈ (fibSuccShift n).zeckendorf ∧
      (PenultEven n → PenultOdd (fibSuccShift n)) ∧
      (PenultOdd n → PenultEven (fibSuccShift n)) := by
  have hmap : (fibSuccShift n).zeckendorf.dropLast.getLast? =
      (n.zeckendorf.dropLast.getLast?).map (· + 1) := by
    rw [zeckendorf_fibSuccShift, ← List.map_dropLast, List.getLast?_map]
  refine ⟨by rw [zeckendorf_fibSuccShift, List.length_map],
    by rw [zeckendorf_fibSuccShift, List.mem_map]; exact ⟨2, h2, rfl⟩,
    fun he k hk ↦ ?_, fun ho k hk ↦ ?_⟩
  · rw [hmap, Option.mem_def, Option.map_eq_some_iff] at hk
    rcases hk with ⟨j, hj, rfl⟩; exact (he j hj).add_one
  · rw [hmap, Option.mem_def, Option.map_eq_some_iff] at hk
    rcases hk with ⟨j, hj, rfl⟩; exact (ho j hj).add_one
private lemma step_three_mem_to_lastEven {n : ℕ} (hlen : 2 ≤ n.zeckendorf.length)
    (h3 : 3 ∈ n.zeckendorf) : LastEvenGe4 (fibSuccShift n) := by
  have hne := ne_nil_of_len_ge_two hlen
  have hsplit : n.zeckendorf.dropLast ++ [n.zeckendorf.getLast hne] = n.zeckendorf :=
    List.dropLast_append_getLast hne
  have hlast3 : n.zeckendorf.getLast hne = 3 := by
    rw [← hsplit, List.mem_append, List.mem_singleton] at h3
    rcases h3 with hp | hl
    · have hrep := hsplit.symm ▸ isZeckendorfRep_zeckendorf n
      have := (List.pairwise_append.mp hrep.pairwise_add_two_le).2.2 3 hp _
        (List.mem_singleton_self _)
      have := (isZeckendorfRep_zeckendorf n).two_le_of_mem (List.getLast_mem hne); omega
    · exact hl.symm
  refine ⟨by rw [zeckendorf_fibSuccShift, List.length_map]; exact hlen, fun k hk ↦ ?_⟩
  rw [zeckendorf_fibSuccShift, List.getLast?_map, List.getLast?_eq_some_getLast hne, hlast3,
    Option.mem_def, Option.map_some, Option.some.injEq] at hk
  subst hk; exact ⟨le_rfl, by decide⟩
private lemma step_lastEven_to_lastOdd {n : ℕ} (h : LastEvenGe4 n) :
    LastOddGe5 (fibSuccShift n) := by
  refine ⟨by rw [zeckendorf_fibSuccShift, List.length_map]; exact h.1, fun k hk ↦ ?_⟩
  rw [zeckendorf_fibSuccShift, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hk
  rcases hk with ⟨j, hj, rfl⟩; rcases h.2 j hj with ⟨h4, he⟩; exact ⟨by omega, he.add_one⟩
private lemma step_lastOdd_to_lastEven {n : ℕ} (h : LastOddGe5 n) :
    LastEvenGe4 (fibSuccShift n) := by
  refine ⟨by rw [zeckendorf_fibSuccShift, List.length_map]; exact h.1, fun k hk ↦ ?_⟩
  rw [zeckendorf_fibSuccShift, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hk
  rcases hk with ⟨j, hj, rfl⟩; rcases h.2 j hj with ⟨h5, ho⟩; exact ⟨by omega, ho.add_one⟩
private lemma step_append_two_from_lastEven {n : ℕ} (h : LastEvenGe4 n) :
    3 ≤ (fibSuccShift n + 1).zeckendorf.length ∧ 2 ∈ (fibSuccShift n + 1).zeckendorf ∧
      PenultOdd (fibSuccShift n + 1) ∧ ¬ HasP (fibSuccShift n + 1) := by
  have hnot2 := two_notMem_of_lastEvenGe4 h
  have hzn := zeckendorf_fibSuccShift_add_one hnot2
  have hlen3 : 3 ≤ (fibSuccShift n + 1).zeckendorf.length := by
    rw [hzn, List.length_append, List.length_map, List.length_singleton]; have := h.1; omega
  have hodd : PenultOdd (fibSuccShift n + 1) := fun k hk ↦ by
    rw [hzn, List.dropLast_concat, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hk
    rcases hk with ⟨j, hj, rfl⟩; exact (h.2 j hj).2.add_one
  exact ⟨hlen3, by rw [hzn]; simp, hodd, fun hp ↦ penult_not_both (by omega) hp.2.2 hodd⟩
private lemma step_append_two_from_lastOdd {n : ℕ} (h : LastOddGe5 n) :
    HasP (fibSuccShift n + 1) := by
  have hnot2 := two_notMem_of_lastOddGe5 h
  have hzn := zeckendorf_fibSuccShift_add_one hnot2
  refine ⟨by rw [hzn, List.length_append, List.length_map, List.length_singleton]
             have := h.1; omega,
    by rw [hzn]; simp, fun k hk ↦ ?_⟩
  rw [hzn, List.dropLast_concat, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hk
  rcases hk with ⟨j, hj, rfl⟩; exact (h.2 j hj).2.add_one
private lemma step_append_two_from_three {n : ℕ} (hlen : 2 ≤ n.zeckendorf.length)
    (h3 : 3 ∈ n.zeckendorf) : HasP (fibSuccShift n + 1) := by
  have hnot2 := two_notMem_of_three_mem' h3
  have hzn := zeckendorf_fibSuccShift_add_one hnot2
  have hne := ne_nil_of_len_ge_two hlen
  have hsplit : n.zeckendorf.dropLast ++ [n.zeckendorf.getLast hne] = n.zeckendorf :=
    List.dropLast_append_getLast hne
  have hlast3 : n.zeckendorf.getLast hne = 3 := by
    rw [← hsplit, List.mem_append, List.mem_singleton] at h3
    rcases h3 with hp | hl
    · have hrep := hsplit.symm ▸ isZeckendorfRep_zeckendorf n
      have := (List.pairwise_append.mp hrep.pairwise_add_two_le).2.2 3 hp _
        (List.mem_singleton_self _)
      have := (isZeckendorfRep_zeckendorf n).two_le_of_mem (List.getLast_mem hne); omega
    · exact hl.symm
  refine ⟨by rw [hzn, List.length_append, List.length_map, List.length_singleton]; omega,
    by rw [hzn]; simp, fun k hk ↦ ?_⟩
  rw [hzn, List.dropLast_concat, List.getLast?_map, List.getLast?_eq_some_getLast hne, hlast3,
    Option.mem_def, Option.map_some, Option.some.injEq] at hk
  subst hk; decide
private lemma fibSuccShift_fp_of_not_two {n : ℕ} (h2 : 2 ∉ n.zeckendorf) :
    fibSuccShift (fibPredShift n) = fibPredShift (fibSuccShift n) := by
  rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift]
private lemma fibSuccShift_fp_add_one_of_not_two_three' {n : ℕ} (h2 : 2 ∉ n.zeckendorf)
    (h3 : 3 ∉ n.zeckendorf) :
    fibSuccShift (fibPredShift n + 1) = fibPredShift (fibSuccShift n + 1) + 1 := by
  rw [fibSuccShift_add_one_of_two_notMem (two_notMem_fibPredShift_of_not_two_three h2 h3),
    fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]

/-! ### Figure 7: The `17`-state synchronized Fibonacci automaton `quetBDFA` for `quetB` -/

/-- The `17`-state synchronized Fibonacci automaton computing `quetB` (`B_{-1}(n)`) in
most-significant-digit Zeckendorf numeration. -/
def quetBDFA : PartialFinDFA (Bool × Bool) where
  stateCount := 17
  step q p := match q.val, p with
    | 0, (false, false) => some 0 | 0, (false, true) => some 2
    | 0, (true, false) => some 1 | 0, (true, true) => some 3
    | 1, (false, true) => some 4 | 2, (true, false) => some 5
    | 3, (false, false) => some 6 | 4, (false, false) => some 7
    | 4, (true, false) => some 8 | 5, (false, false) => some 9
    | 6, (false, false) => some 10 | 6, (true, false) => some 11
    | 6, (true, true) => some 9 | 7, (false, false) => some 7
    | 7, (false, true) => some 10 | 7, (true, false) => some 8
    | 7, (true, true) => some 11 | 8, (false, true) => some 12
    | 10, (true, false) => some 9 | 11, (false, false) => some 13
    | 12, (false, false) => some 14 | 12, (true, false) => some 8
    | 13, (false, false) => some 10 | 13, (true, false) => some 15
    | 14, (false, false) => some 16 | 14, (false, true) => some 9
    | 14, (true, false) => some 8 | 14, (true, true) => some 11
    | 15, (false, false) => some 13 | 16, (false, false) => some 14
    | 16, (false, true) => some 10 | 16, (true, false) => some 8
    | 16, (true, true) => some 15 | _, _ => none
  start := 0
  accept q := decide (q.val ∈ ([0, 3, 9, 10, 13, 15] : List ℕ))

private def quetBInv (q : Fin 17) (n x : ℕ) : Prop := match q.val with
  | 0 => n = 0 ∧ x = 0 | 1 => n = 1 ∧ x = 0 | 2 => n = 0 ∧ x = 1 | 3 => n = 1 ∧ x = 1
  | 4 => n = 2 ∧ x = 1 | 5 => n = 1 ∧ x = 2 | 6 => n = 2 ∧ x = 2
  | 7 => IsFibGe 4 n ∧ x = fibPredShift n
  | 8 => 2 ≤ n.zeckendorf.length ∧ 2 ∈ n.zeckendorf ∧ x + 1 = fibPredShift n
  | 9 => (n = 2 ∧ x = 3) ∨ (3 ≤ n ∧ ¬ HasP n ∧ x = fibPredShift n + 1)
  | 10 => (IsFibGe 4 n ∨ LastEvenGe4 n) ∧ x = fibPredShift n + 1
  | 11 => 2 ≤ n.zeckendorf.length ∧ 2 ∈ n.zeckendorf ∧ ¬ HasP n ∧ x = fibPredShift n
  | 12 => 2 ≤ n.zeckendorf.length ∧ 3 ∈ n.zeckendorf ∧ x = fibPredShift n
  | 13 => 2 ≤ n.zeckendorf.length ∧ 3 ∈ n.zeckendorf ∧ x = fibPredShift n + 1
  | 14 => LastEvenGe4 n ∧ x = fibPredShift n
  | 15 => HasP n ∧ x = fibPredShift n
  | _ => LastOddGe5 n ∧ x = fibPredShift n

private lemma quetBInv_step (q : Fin 17) (a b : Bool) (q' : Fin 17) (n x : ℕ)
    (hinv : quetBInv q n x) (hstep : quetBDFA.step q (a, b) = some q')
    (_ : a = true → 2 ∉ n.zeckendorf) (hb : b = true → 2 ∉ x.zeckendorf) :
    quetBInv q' (fibSuccShift n + a.toNat) (fibSuccShift x + b.toNat) := by
  fin_cases q <;> cases a <;> cases b <;> dsimp only [quetBDFA] at hstep <;>
    cases hstep <;> simp only [quetBInv, Fin.isValue, Fin.val_zero, Fin.val_one,
      Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at hinv ⊢
  · rcases hinv with ⟨rfl, rfl⟩; simp
  · rcases hinv with ⟨rfl, rfl⟩; simp
  · rcases hinv with ⟨rfl, rfl⟩; simp
  · rcases hinv with ⟨rfl, rfl⟩; simp
  · rcases hinv with ⟨rfl, rfl⟩; simp [fs_one]
  · rcases hinv with ⟨rfl, rfl⟩; simp [fs_one]
  · rcases hinv with ⟨rfl, rfl⟩; simp [fs_one]
  · rcases hinv with ⟨rfl, rfl⟩; exact ⟨⟨4, le_rfl, fs_two⟩, by rw [fs_two, fs_one, fp_three]⟩
  · rcases hinv with ⟨rfl, rfl⟩
    exact ⟨by rw [fs_two, zeck_four']; decide, by rw [fs_two, zeck_four']; simp,
      by rw [fs_two, fs_one, fp_four]⟩
  · rcases hinv with ⟨rfl, rfl⟩; exact Or.inl ⟨fs_one, fs_two⟩
  · rcases hinv with ⟨rfl, rfl⟩; exact ⟨Or.inl ⟨4, le_rfl, fs_two⟩, by rw [fs_two, fp_three]⟩
  · rcases hinv with ⟨rfl, rfl⟩
    refine ⟨by rw [fs_two, zeck_four']; decide, by rw [fs_two, zeck_four']; simp,
      fun hp ↦ by have := hp.1; rw [fs_two, zeck_four'] at this; simp at this,
      by rw [fs_two, fp_four]⟩
  · rcases hinv with ⟨rfl, rfl⟩
    refine Or.inr ⟨by rw [fs_two]; omega,
      fun hp ↦ by have := hp.1; rw [fs_two, zeck_four'] at this; simp at this,
      by rw [fs_two, fp_four]⟩
  · rcases hinv with ⟨hf, rfl⟩; have h2 := two_notMem_of_isFibGe (by decide) hf
    rcases step_isFibGe (by decide) hf with ⟨k, hk, hkeq⟩
    exact ⟨⟨k, by omega, hkeq⟩, fibSuccShift_fp_of_not_two h2⟩
  · rcases hinv with ⟨hf, rfl⟩; have h2 := two_notMem_of_isFibGe (by decide) hf
    rcases step_isFibGe (by decide) hf with ⟨k, hk, hkeq⟩
    exact ⟨Or.inl ⟨k, by omega, hkeq⟩, by rw [fibSuccShift_fp_of_not_two h2]⟩
  · rcases hinv with ⟨hf, rfl⟩; have h2 := two_notMem_of_isFibGe (by decide) hf
    obtain ⟨hl2, h2s, _⟩ := step_fib_to_len2_two (by decide) hf
    exact ⟨by omega, h2s, by rw [fibSuccShift_fibPredShift_of_two_notMem h2,
      fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨hf, rfl⟩; have h2 := two_notMem_of_isFibGe (by decide) hf
    obtain ⟨hl2, h2s, hnp⟩ := step_fib_to_len2_two (by decide) hf
    exact ⟨by omega, h2s, hnp, by rw [fibSuccShift_fibPredShift_of_two_notMem h2,
      fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨hlen, h2n, hx⟩; have hsx := fibSuccShift_add_one_of_two_notMem (hb rfl)
    have hfs := fibSuccShift_fibPredShift_of_two_mem h2n; rw [hx] at hsx
    rcases step_two_mem_to_three_mem h2n with ⟨hl, h3, _, _⟩
    exact ⟨by omega, h3, by rw [fibPredShift_fibSuccShift]; omega⟩
  · rcases hinv with ⟨hf | he, rfl⟩
    · have h2 := two_notMem_of_isFibGe (by decide) hf
      have h3 := three_notMem_of_isFibGe le_rfl hf
      obtain ⟨hl2, _, hnp⟩ := step_fib_to_len2_two (by decide) hf
      have h3n := three_le_of_isFibGe4 hf; have := le_fibSuccShift n
      exact Or.inr ⟨by omega, hnp, fibSuccShift_fp_add_one_of_not_two_three' h2 h3⟩
    · have h2 := two_notMem_of_lastEvenGe4 he; have h3 := three_notMem_of_lastEvenGe4 he
      obtain ⟨_, _, _, hnp⟩ := step_append_two_from_lastEven he
      have h4n := four_le_of_len_ge_two he.1; have := le_fibSuccShift n
      exact Or.inr ⟨by omega, hnp, fibSuccShift_fp_add_one_of_not_two_three' h2 h3⟩
  · rcases hinv with ⟨hlen, h2n, _, rfl⟩
    rcases step_two_mem_to_three_mem h2n with ⟨hl, h3, _, _⟩
    exact ⟨by omega, h3,
      by rw [fibSuccShift_fibPredShift_of_two_mem h2n, fibPredShift_fibSuccShift]⟩
  · rcases hinv with ⟨hlen, h3n, rfl⟩
    exact ⟨step_three_mem_to_lastEven hlen h3n,
      fibSuccShift_fp_of_not_two (two_notMem_of_three_mem' h3n)⟩
  · rcases hinv with ⟨hlen, h3n, rfl⟩; have h2 := two_notMem_of_three_mem' h3n
    have hp := step_append_two_from_three hlen h3n
    exact ⟨by have := hp.1; omega, hp.2.1,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨hlen, h3n, rfl⟩
    exact ⟨Or.inr (step_three_mem_to_lastEven hlen h3n),
      by rw [fibSuccShift_fibPredShift_add_one_of_three_mem' h3n, fibPredShift_fibSuccShift]⟩
  · rcases hinv with ⟨hlen, h3n, rfl⟩
    exact ⟨step_append_two_from_three hlen h3n, by
      rw [fibSuccShift_fibPredShift_add_one_of_three_mem' h3n, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨he, rfl⟩
    exact ⟨step_lastEven_to_lastOdd he, fibSuccShift_fp_of_not_two (two_notMem_of_lastEvenGe4 he)⟩
  · rcases hinv with ⟨he, rfl⟩; have h2 := two_notMem_of_lastEvenGe4 he
    have ho := step_lastEven_to_lastOdd he
    have h4n := four_le_of_len_ge_two he.1; have := le_fibSuccShift n
    exact Or.inr ⟨by omega, not_hasP_of_two_notMem (two_notMem_of_lastOddGe5 ho),
      by rw [fibSuccShift_fp_of_not_two h2]⟩
  · rcases hinv with ⟨he, rfl⟩; have h2 := two_notMem_of_lastEvenGe4 he
    obtain ⟨hl3, h2s, _, _⟩ := step_append_two_from_lastEven he
    exact ⟨by omega, h2s,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨he, rfl⟩; have h2 := two_notMem_of_lastEvenGe4 he
    obtain ⟨hl3, h2s, _, hnp⟩ := step_append_two_from_lastEven he
    exact ⟨by omega, h2s, hnp,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨hp, rfl⟩
    rcases step_two_mem_to_three_mem hp.2.1 with ⟨hl, h3, _, _⟩
    exact ⟨by have := hp.1; omega, h3,
      by rw [fibSuccShift_fibPredShift_of_two_mem hp.2.1, fibPredShift_fibSuccShift]⟩
  · rcases hinv with ⟨ho, rfl⟩
    exact ⟨step_lastOdd_to_lastEven ho, fibSuccShift_fp_of_not_two (two_notMem_of_lastOddGe5 ho)⟩
  · rcases hinv with ⟨ho, rfl⟩
    exact ⟨Or.inr (step_lastOdd_to_lastEven ho),
      by rw [fibSuccShift_fp_of_not_two (two_notMem_of_lastOddGe5 ho)]⟩
  · rcases hinv with ⟨ho, rfl⟩; have h2 := two_notMem_of_lastOddGe5 ho
    have hp := step_append_two_from_lastOdd ho
    exact ⟨by have := hp.1; omega, hp.2.1,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨ho, rfl⟩; have h2 := two_notMem_of_lastOddGe5 ho
    exact ⟨step_append_two_from_lastOdd ho,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩

private lemma quetB_eq_of_hasP {n : ℕ} (hn : 3 ≤ n) (hp : HasP n) : quetB n = fibPredShift n := by
  rw [quetB_eq_zeckendorf_ite hn]; split_ifs with h; · rfl
  exact False.elim (h hp)
private lemma quetB_eq_of_not_hasP {n : ℕ} (hn : 3 ≤ n) (hnp : ¬ HasP n) :
    quetB n = fibPredShift n + 1 := by
  rw [quetB_eq_zeckendorf_ite hn]; split_ifs with h; · exact False.elim (hnp h)
  rfl

/-- The `17`-state synchronized Fibonacci automaton `quetBDFA` computes `quetB` in Zeckendorf
numeration. -/
theorem computesZeckendorfFun_quetBDFA : quetBDFA.ComputesZeckendorfFun quetB := by
  let cert : List (Bool × List (Fin 17)) :=
    [(false, [0, 2]), (false, [4, 6, 9]), (false, [7, 10]), (false, [9, 16]), (false, [10, 14]),
     (false, [12, 13]), (true, [1, 3, 5]), (true, [8, 9, 11]), (true, [8, 15])]
  refine PartialFinDFA.computesZeckendorfFun_of_cert_of_invariant (cert := cert) (by decide)
    quetBInv ⟨rfl, rfl⟩ quetBInv_step ?_
  intro q n x hacc hinv; symm
  fin_cases q <;> dsimp only [quetBDFA] at hacc
  all_goals try (simp at hacc; done)
  all_goals dsimp only [quetBInv] at hinv
  · rcases hinv with ⟨rfl, rfl⟩; exact quetB_zero
  · rcases hinv with ⟨rfl, rfl⟩; exact quetB_one
  · rcases hinv with ⟨rfl, rfl⟩ | ⟨hn3, hnp, rfl⟩
    · rw [quetB_eq_hofstadterA_sub_two_add_two le_rfl]; simp
    · exact quetB_eq_of_not_hasP hn3 hnp
  · rcases hinv with ⟨hf | he, rfl⟩
    · exact quetB_eq_of_not_hasP (three_le_of_isFibGe4 hf)
        (not_hasP_of_two_notMem (two_notMem_of_isFibGe (by decide) hf))
    · exact quetB_eq_of_not_hasP (by have := four_le_of_len_ge_two he.1; omega)
        (not_hasP_of_two_notMem (two_notMem_of_lastEvenGe4 he))
  · rcases hinv with ⟨hlen, h3n, rfl⟩
    exact quetB_eq_of_not_hasP (by have := four_le_of_len_ge_two hlen; omega)
      (not_hasP_of_two_notMem (two_notMem_of_three_mem' h3n))
  · rcases hinv with ⟨hp, rfl⟩
    exact quetB_eq_of_hasP (by have := six_le_of_len_ge_three hp.1; omega) hp

/-! ### Figure 6: The `29`-state synchronized Fibonacci automaton `quetADFA` for `quetA` -/

/-- The `29`-state synchronized Fibonacci automaton computing `quetA` (`A_{-1}(n)`) in
most-significant-digit Zeckendorf numeration. -/
def quetADFA : PartialFinDFA (Bool × Bool) where
  stateCount := 29
  step q p := match q.val, p with
    | 0, (false, false) => some 0 | 0, (false, true) => some 2
    | 0, (true, false) => some 1 | 0, (true, true) => some 3
    | 1, (false, true) => some 4 | 2, (true, false) => some 5
    | 3, (false, false) => some 6 | 4, (false, false) => some 7
    | 4, (true, false) => some 8 | 5, (false, false) => some 9
    | 5, (false, true) => some 10 | 6, (false, false) => some 11
    | 6, (false, true) => some 13 | 6, (true, false) => some 12
    | 7, (false, false) => some 14 | 7, (false, true) => some 11
    | 7, (true, false) => some 8 | 7, (true, true) => some 12
    | 8, (false, true) => some 15 | 9, (false, false) => some 9
    | 9, (false, true) => some 10 | 9, (true, true) => some 16
    | 10, (true, false) => some 17 | 12, (false, false) => some 18
    | 13, (false, false) => some 19 | 14, (false, false) => some 14
    | 14, (true, false) => some 8 | 14, (true, true) => some 12
    | 15, (false, false) => some 20 | 15, (true, false) => some 8
    | 16, (false, false) => some 19 | 17, (false, false) => some 21
    | 17, (false, true) => some 10 | 18, (true, false) => some 22
    | 19, (false, true) => some 23 | 20, (false, false) => some 24
    | 20, (true, false) => some 8 | 20, (true, true) => some 25
    | 21, (false, false) => some 26 | 21, (false, true) => some 10
    | 21, (true, true) => some 13 | 22, (false, false) => some 18
    | 23, (false, false) => some 27 | 24, (false, false) => some 20
    | 24, (true, false) => some 8 | 24, (true, true) => some 22
    | 25, (false, false) => some 28 | 26, (false, false) => some 21
    | 26, (false, true) => some 10 | 26, (true, true) => some 23
    | 27, (false, true) => some 23 | 28, (true, false) => some 22
    | _, _ => none
  start := 0
  accept q := decide (q.val ∈ ([0, 3, 6, 11, 16, 18, 22, 23, 27] : List ℕ))

private def quetAInv (q : Fin 29) (n x : ℕ) : Prop := match q.val with
  | 0 => n = 0 ∧ x = 0 | 1 => n = 1 ∧ x = 0 | 2 => n = 0 ∧ x = 1 | 3 => n = 1 ∧ x = 1
  | 4 => n = 2 ∧ x = 1 | 5 => n = 1 ∧ x = 2 | 6 => n = 2 ∧ x = 2 | 7 => n = 3 ∧ x = 2
  | 8 => 2 ≤ n.zeckendorf.length ∧ 2 ∈ n.zeckendorf ∧ x + 1 = fibPredShift n
  | 9 => IsFibGe 4 x ∧ n = fibPredShift x
  | 10 => 2 ≤ x.zeckendorf.length ∧ 2 ∈ x.zeckendorf ∧ n + 1 = fibPredShift x
  | 11 => (n = 3 ∧ x = 3) ∨ (n = 5 ∧ x = 4)
  | 12 => n.zeckendorf.length = 2 ∧ 2 ∈ n.zeckendorf ∧ x = fibPredShift n
  | 13 => (n = 3 ∧ x = 4) ∨
      (3 ≤ x.zeckendorf.length ∧ 2 ∈ x.zeckendorf ∧ PenultOdd x ∧ n = fibPredShift x)
  | 14 => IsFibGe 5 n ∧ x = fibPredShift n
  | 15 => 2 ≤ n.zeckendorf.length ∧ 3 ∈ n.zeckendorf ∧ x = fibPredShift n
  | 16 => x.zeckendorf.length = 2 ∧ 2 ∈ x.zeckendorf ∧ 6 ≤ x ∧ n = fibPredShift x
  | 17 => 2 ≤ x.zeckendorf.length ∧ 3 ∈ x.zeckendorf ∧ n = fibPredShift x
  | 18 => 2 ≤ n.zeckendorf.length ∧ 3 ∈ n.zeckendorf ∧
      (n.zeckendorf.length = 2 ∨ PenultOdd n) ∧ x = fibPredShift n + 1
  | 19 => 2 ≤ x.zeckendorf.length ∧ 3 ∈ x.zeckendorf ∧
      (x.zeckendorf.length = 2 ∨ PenultEven x) ∧ n = fibPredShift x + 1
  | 20 => LastEvenGe4 n ∧ x = fibPredShift n
  | 21 => LastEvenGe4 x ∧ n = fibPredShift x
  | 22 => HasP n ∧ x = fibPredShift n
  | 23 => HasP x ∧ n = fibPredShift x
  | 24 => LastOddGe5 n ∧ x = fibPredShift n
  | 25 => 3 ≤ n.zeckendorf.length ∧ 2 ∈ n.zeckendorf ∧ PenultOdd n ∧ x = fibPredShift n
  | 26 => LastOddGe5 x ∧ n = fibPredShift x
  | 27 => 3 ≤ x.zeckendorf.length ∧ 3 ∈ x.zeckendorf ∧ PenultOdd x ∧ n = fibPredShift x + 1
  | _ => 3 ≤ n.zeckendorf.length ∧ 3 ∈ n.zeckendorf ∧ PenultEven n ∧ x = fibPredShift n + 1

private lemma quetAInv_step_lo (q : Fin 29) (hq : q.val < 15) (a b : Bool) (q' : Fin 29) (n x : ℕ)
    (hinv : quetAInv q n x) (hstep : quetADFA.step q (a, b) = some q')
    (ha : a = true → 2 ∉ n.zeckendorf) (hb : b = true → 2 ∉ x.zeckendorf) :
    quetAInv q' (fibSuccShift n + a.toNat) (fibSuccShift x + b.toNat) := by
  rcases q with ⟨qv, hqv⟩; dsimp only at hq
  interval_cases qv
  all_goals
    cases a <;> cases b <;> dsimp only [quetADFA] at hstep <;> cases hstep <;>
      simp only [quetAInv, Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at hinv ⊢
  · rcases hinv with ⟨rfl, rfl⟩; simp
  · rcases hinv with ⟨rfl, rfl⟩; simp
  · rcases hinv with ⟨rfl, rfl⟩; simp
  · rcases hinv with ⟨rfl, rfl⟩; simp
  · rcases hinv with ⟨rfl, rfl⟩; simp [fs_one]
  · rcases hinv with ⟨rfl, rfl⟩; simp [fs_one]
  · rcases hinv with ⟨rfl, rfl⟩; simp [fs_one]
  · rcases hinv with ⟨rfl, rfl⟩; simp [fs_two, fs_one]
  · rcases hinv with ⟨rfl, rfl⟩
    exact ⟨by rw [fs_two, zeck_four']; decide, by rw [fs_two, zeck_four']; simp,
      by rw [fs_two, fs_one, fp_four]⟩
  · rcases hinv with ⟨rfl, rfl⟩; exact ⟨⟨4, le_rfl, fs_two⟩, by rw [fs_two, fs_one, fp_three]⟩
  · rcases hinv with ⟨rfl, rfl⟩
    exact ⟨by rw [fs_two, zeck_four']; decide, by rw [fs_two, zeck_four']; simp,
      by rw [fs_two, fs_one, fp_four]⟩
  · rcases hinv with ⟨rfl, rfl⟩; exact Or.inl ⟨fs_two, fs_two⟩
  · rcases hinv with ⟨rfl, rfl⟩; exact Or.inl ⟨fs_two, by rw [fs_two]⟩
  · rcases hinv with ⟨rfl, rfl⟩
    exact ⟨by rw [fs_two, zeck_four']; rfl, by rw [fs_two, zeck_four']; simp,
      by rw [fs_two, fp_four]⟩
  · rcases hinv with ⟨rfl, rfl⟩; exact ⟨⟨5, le_rfl, fs_three⟩, by rw [fs_three, fs_two, fp_five]⟩
  · rcases hinv with ⟨rfl, rfl⟩; exact Or.inr ⟨fs_three, by rw [fs_two]⟩
  · rcases hinv with ⟨rfl, rfl⟩
    have hz6 : (fibSuccShift 3 + 1).zeckendorf = [5, 2] := by
      rw [zeckendorf_fibSuccShift_add_one (by rw [zeck_three']; decide), zeck_three']; rfl
    have hfp6 : fibPredShift (fibSuccShift 3 + 1) = 4 := by
      rw [fibPredShift_def, hz6]; decide
    exact ⟨by rw [hz6]; decide, by rw [hz6]; simp, by rw [fs_two, hfp6]⟩
  · rcases hinv with ⟨rfl, rfl⟩
    have hz6 : (fibSuccShift 3 + 1).zeckendorf = [5, 2] := by
      rw [zeckendorf_fibSuccShift_add_one (by rw [zeck_three']; decide), zeck_three']; rfl
    have hfp6 : fibPredShift (fibSuccShift 3 + 1) = 4 := by
      rw [fibPredShift_def, hz6]; decide
    exact ⟨by rw [hz6]; rfl, by rw [hz6]; simp, by rw [fs_two, hfp6]⟩
  · rcases hinv with ⟨hlen, h2n, hx⟩; have hsx := fibSuccShift_add_one_of_two_notMem (hb rfl)
    have hfs := fibSuccShift_fibPredShift_of_two_mem h2n; rw [hx] at hsx
    rcases step_two_mem_to_three_mem h2n with ⟨hl, h3, _, _⟩
    exact ⟨by omega, h3, by rw [fibPredShift_fibSuccShift]; omega⟩
  · rcases hinv with ⟨hf, rfl⟩; have h2 := two_notMem_of_isFibGe (by decide) hf
    rcases step_isFibGe (by decide) hf with ⟨k, hk, hkeq⟩
    exact ⟨⟨k, by omega, hkeq⟩, fibSuccShift_fp_of_not_two h2⟩
  · rcases hinv with ⟨hf, rfl⟩; have h2 := two_notMem_of_isFibGe (by decide) hf
    obtain ⟨hl2, h2s, _⟩ := step_fib_to_len2_two (by decide) hf
    exact ⟨by omega, h2s,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨hf, rfl⟩; have h2 := two_notMem_of_isFibGe (by decide) hf
    obtain ⟨hl2, h2s, _⟩ := step_fib_to_len2_two (by decide) hf
    have hge6 : 6 ≤ fibSuccShift x + 1 := by
      have := fibSuccShift_le_iff.mpr (three_le_of_isFibGe4 hf); rw [fs_three] at this; omega
    exact ⟨hl2, h2s, hge6,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨hlen, h2x, hn⟩; have hsn := fibSuccShift_add_one_of_two_notMem (ha rfl)
    have hfs := fibSuccShift_fibPredShift_of_two_mem h2x; rw [hn] at hsn
    rcases step_two_mem_to_three_mem h2x with ⟨hl, h3, _, _⟩
    exact ⟨by omega, h3, by rw [fibPredShift_fibSuccShift]; omega⟩
  · rcases hinv with ⟨hl2, h2n, rfl⟩
    rcases step_two_mem_to_three_mem h2n with ⟨hl, h3, _, _⟩
    exact ⟨by omega, h3, Or.inl (by omega),
      by rw [fibSuccShift_fibPredShift_of_two_mem h2n, fibPredShift_fibSuccShift]⟩
  · rcases hinv with ⟨rfl, rfl⟩ | ⟨hl3, h2x, ho, rfl⟩
    · have hz7 : (fibSuccShift 4).zeckendorf = [5, 3] := by
        rw [fs_four]
        exact (show (([5, 3] : List ℕ).map fib).sum = 7 by decide) ▸ zeckendorf_sum_fib
          (List.isZeckendorfRep_cons_iff.mpr ⟨by decide, by simp,
            List.isZeckendorfRep_singleton_iff.mpr (by decide)⟩)
      have hfp7 : fibPredShift 7 = 4 := by rw [← fs_four, fibPredShift_fibSuccShift]
      exact ⟨by rw [hz7]; decide, by rw [hz7]; simp, Or.inl (by rw [hz7]; rfl),
        by rw [fs_three, fs_four, hfp7]⟩
    · rcases step_two_mem_to_three_mem h2x with ⟨hl, h3, _, hpe⟩
      exact ⟨by omega, h3, Or.inr (hpe ho),
        by rw [fibSuccShift_fibPredShift_of_two_mem h2x, fibPredShift_fibSuccShift]⟩
  · rcases hinv with ⟨hf, rfl⟩; have h2 := two_notMem_of_isFibGe (by decide) hf
    rcases step_isFibGe (by decide) hf with ⟨k, hk, hkeq⟩
    exact ⟨⟨k, by omega, hkeq⟩, fibSuccShift_fp_of_not_two h2⟩
  · rcases hinv with ⟨hf, rfl⟩; have h2 := two_notMem_of_isFibGe (by decide) hf
    obtain ⟨hl2, h2s, _⟩ := step_fib_to_len2_two (by decide) hf
    exact ⟨by omega, h2s,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨hf, rfl⟩; have h2 := two_notMem_of_isFibGe (by decide) hf
    obtain ⟨hl2, h2s, _⟩ := step_fib_to_len2_two (by decide) hf
    exact ⟨hl2, h2s,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩

private lemma quetAInv_step_hi (q : Fin 29) (hq : 15 ≤ q.val) (a b : Bool) (q' : Fin 29) (n x : ℕ)
    (hinv : quetAInv q n x) (hstep : quetADFA.step q (a, b) = some q') :
    quetAInv q' (fibSuccShift n + a.toNat) (fibSuccShift x + b.toNat) := by
  rcases q with ⟨qv, hqv⟩; dsimp only at hq
  interval_cases qv
  all_goals
    cases a <;> cases b <;> dsimp only [quetADFA] at hstep <;> cases hstep <;>
      simp only [quetAInv, Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at hinv ⊢
  · rcases hinv with ⟨hlen, h3n, rfl⟩
    exact ⟨step_three_mem_to_lastEven hlen h3n,
      fibSuccShift_fp_of_not_two (two_notMem_of_three_mem' h3n)⟩
  · rcases hinv with ⟨hlen, h3n, rfl⟩; have h2 := two_notMem_of_three_mem' h3n
    have hp := step_append_two_from_three hlen h3n
    exact ⟨by have := hp.1; omega, hp.2.1,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨hl2, h2x, _, rfl⟩
    rcases step_two_mem_to_three_mem h2x with ⟨hl, h3, _, _⟩
    exact ⟨by omega, h3, Or.inl (by omega),
      by rw [fibSuccShift_fibPredShift_of_two_mem h2x, fibPredShift_fibSuccShift]⟩
  · rcases hinv with ⟨hlen, h3x, rfl⟩
    exact ⟨step_three_mem_to_lastEven hlen h3x,
      fibSuccShift_fp_of_not_two (two_notMem_of_three_mem' h3x)⟩
  · rcases hinv with ⟨hlen, h3x, rfl⟩; have h2 := two_notMem_of_three_mem' h3x
    have hp := step_append_two_from_three hlen h3x
    exact ⟨by have := hp.1; omega, hp.2.1,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨hlen, h3n, _, rfl⟩
    exact ⟨step_append_two_from_three hlen h3n, by
      rw [fibSuccShift_fibPredShift_add_one_of_three_mem' h3n, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨hlen, h3x, _, rfl⟩
    exact ⟨step_append_two_from_three hlen h3x, by
      rw [fibSuccShift_fibPredShift_add_one_of_three_mem' h3x, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨he, rfl⟩
    exact ⟨step_lastEven_to_lastOdd he, fibSuccShift_fp_of_not_two (two_notMem_of_lastEvenGe4 he)⟩
  · rcases hinv with ⟨he, rfl⟩; have h2 := two_notMem_of_lastEvenGe4 he
    obtain ⟨hl3, h2s, _, _⟩ := step_append_two_from_lastEven he
    exact ⟨by omega, h2s,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨he, rfl⟩; have h2 := two_notMem_of_lastEvenGe4 he
    obtain ⟨hl3, h2s, hpo, _⟩ := step_append_two_from_lastEven he
    exact ⟨hl3, h2s, hpo,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨he, rfl⟩
    exact ⟨step_lastEven_to_lastOdd he, fibSuccShift_fp_of_not_two (two_notMem_of_lastEvenGe4 he)⟩
  · rcases hinv with ⟨he, rfl⟩; have h2 := two_notMem_of_lastEvenGe4 he
    obtain ⟨hl3, h2s, _, _⟩ := step_append_two_from_lastEven he
    exact ⟨by omega, h2s,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨he, rfl⟩; have h2 := two_notMem_of_lastEvenGe4 he
    obtain ⟨hl3, h2s, hpo, _⟩ := step_append_two_from_lastEven he
    exact Or.inr ⟨hl3, h2s, hpo,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨hp, rfl⟩
    rcases step_two_mem_to_three_mem hp.2.1 with ⟨hl, h3, hpo, _⟩
    exact ⟨by have := hp.1; omega, h3, Or.inr (hpo hp.2.2),
      by rw [fibSuccShift_fibPredShift_of_two_mem hp.2.1, fibPredShift_fibSuccShift]⟩
  · rcases hinv with ⟨hp, rfl⟩
    rcases step_two_mem_to_three_mem hp.2.1 with ⟨hl, h3, hpo, _⟩
    exact ⟨by have := hp.1; omega, h3, hpo hp.2.2,
      by rw [fibSuccShift_fibPredShift_of_two_mem hp.2.1, fibPredShift_fibSuccShift]⟩
  · rcases hinv with ⟨ho, rfl⟩
    exact ⟨step_lastOdd_to_lastEven ho, fibSuccShift_fp_of_not_two (two_notMem_of_lastOddGe5 ho)⟩
  · rcases hinv with ⟨ho, rfl⟩; have h2 := two_notMem_of_lastOddGe5 ho
    have hp := step_append_two_from_lastOdd ho
    exact ⟨by have := hp.1; omega, hp.2.1,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨ho, rfl⟩; have h2 := two_notMem_of_lastOddGe5 ho
    exact ⟨step_append_two_from_lastOdd ho,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨hl3, h2n, hpo, rfl⟩
    rcases step_two_mem_to_three_mem h2n with ⟨hl, h3, _, hpe⟩
    exact ⟨by omega, h3, hpe hpo,
      by rw [fibSuccShift_fibPredShift_of_two_mem h2n, fibPredShift_fibSuccShift]⟩
  · rcases hinv with ⟨ho, rfl⟩
    exact ⟨step_lastOdd_to_lastEven ho, fibSuccShift_fp_of_not_two (two_notMem_of_lastOddGe5 ho)⟩
  · rcases hinv with ⟨ho, rfl⟩; have h2 := two_notMem_of_lastOddGe5 ho
    have hp := step_append_two_from_lastOdd ho
    exact ⟨by have := hp.1; omega, hp.2.1,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨ho, rfl⟩; have h2 := two_notMem_of_lastOddGe5 ho
    exact ⟨step_append_two_from_lastOdd ho,
      by rw [fibSuccShift_fibPredShift_of_two_notMem h2, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨hl3, h3x, _, rfl⟩
    exact ⟨step_append_two_from_three (by omega) h3x, by
      rw [fibSuccShift_fibPredShift_add_one_of_three_mem' h3x, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨hl3, h3n, _, rfl⟩
    exact ⟨step_append_two_from_three (by omega) h3n, by
      rw [fibSuccShift_fibPredShift_add_one_of_three_mem' h3n, fibPredShift_fibSuccShift_add_one]⟩

private lemma quetAInv_step (q : Fin 29) (a b : Bool) (q' : Fin 29) (n x : ℕ)
    (hinv : quetAInv q n x) (hstep : quetADFA.step q (a, b) = some q')
    (ha : a = true → 2 ∉ n.zeckendorf) (hb : b = true → 2 ∉ x.zeckendorf) :
    quetAInv q' (fibSuccShift n + a.toNat) (fibSuccShift x + b.toNat) :=
  (lt_or_ge q.val 15).elim (fun h ↦ quetAInv_step_lo q h a b q' n x hinv hstep ha hb)
    fun h ↦ quetAInv_step_hi q h a b q' n x hinv hstep

private lemma quetA_of_table6' {n v : ℕ} (hn : n < 19)
    (hv : ([0, 1, 2, 3, 6, 4, 9, 5, 12, 14, 7, 17, 8, 20, 22, 10, 25, 11, 28] : List ℕ).getD n 0 =
      v) : quetA n = v := by
  have h := congrArg (fun l ↦ l.getD n 0) paramGreedySeq_table6_neg_one
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, Option.map_some,
    Option.getD_some, paramGreedySeq_neg_one_eq_quetA] at h
  exact h.trans hv

private lemma fp_six : fibPredShift 6 = 4 := by
  rw [fibPredShift_def, show (6 : ℕ).zeckendorf = [5, 2] from
    (show (([5, 2] : List ℕ).map fib).sum = 6 by decide) ▸ zeckendorf_sum_fib
      (List.isZeckendorfRep_cons_iff.mpr ⟨by decide, by simp,
        List.isZeckendorfRep_singleton_iff.mpr le_rfl⟩)]; decide

/-- The `29`-state synchronized Fibonacci automaton `quetADFA` computes `quetA` in Zeckendorf
numeration. -/
theorem computesZeckendorfFun_quetADFA : quetADFA.ComputesZeckendorfFun quetA := by
  let cert : List (Bool × List (Fin 29)) :=
    [(false, [0, 2]), (false, [4, 6, 9, 10]), (false, [7, 9, 10, 11, 13]),
     (false, [9, 10, 11, 14, 19]), (false, [9, 10, 14, 23]), (false, [9, 10, 14, 27]),
     (false, [10, 15, 18, 19, 21]), (false, [10, 15, 21, 27, 28]), (false, [10, 20, 23, 26]),
     (false, [10, 21, 24, 27]), (true, [1, 3, 5]), (true, [8, 12, 16, 17]),
     (true, [8, 13, 17, 22]), (true, [8, 17, 23, 25])]
  refine PartialFinDFA.computesZeckendorfFun_of_cert_of_invariant (cert := cert) (by decide)
    quetAInv ⟨rfl, rfl⟩ quetAInv_step ?_
  intro q n x hacc hinv; symm
  fin_cases q <;> dsimp only [quetADFA] at hacc
  all_goals try (simp at hacc; done)
  all_goals dsimp only [quetAInv] at hinv
  · rcases hinv with ⟨rfl, rfl⟩; exact quetA_zero
  · rcases hinv with ⟨rfl, rfl⟩; exact quetA_one
  · rcases hinv with ⟨rfl, rfl⟩; exact quetA_of_table6' (n := 2) (by decide) rfl
  · rcases hinv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact quetA_of_table6' (n := 3) (by decide) rfl
    · exact quetA_of_table6' (n := 5) (by decide) rfl
  · rcases hinv with ⟨hl2, h2x, hx6, rfl⟩
    have hn4 : 4 ≤ fibPredShift x := by have := fibPredShift_mono hx6; rw [fp_six] at this; omega
    exact quetA_eq_fibSuccShift_sub_one_of_zeckendorf hn4 (fibSuccShift_fibPredShift_of_two_mem h2x)
      (Or.inl ⟨hl2, h2x, hx6⟩)
  · rcases hinv with ⟨hlen, h3n, hcond, rfl⟩
    have hn4 : 4 ≤ n := four_le_of_len_ge_two hlen
    have hnp := not_hasP_of_two_notMem (two_notMem_of_three_mem' h3n)
    rw [quetA_eq_zeckendorf_ite hn4]; unfold HasP at hnp; unfold PenultOdd at hcond
    simp only [hnp, ↓reduceIte, hlen, h3n, hcond, and_self]
  · rcases hinv with ⟨hp, rfl⟩
    have hn4 : 4 ≤ n := by have := six_le_of_len_ge_three hp.1; omega
    rw [quetA_eq_zeckendorf_ite hn4]; split_ifs with h <;> first | rfl | exact False.elim (h hp)
  · rcases hinv with ⟨hp, rfl⟩
    have hn4 : 4 ≤ fibPredShift x := by
      have := fibPredShift_mono (six_le_of_len_ge_three hp.1); rw [fp_six] at this; omega
    exact quetA_eq_fibSuccShift_sub_one_of_zeckendorf hn4
      (fibSuccShift_fibPredShift_of_two_mem hp.2.1) (Or.inr (Or.inl hp))
  · rcases hinv with ⟨hl3, h3x, hpo, rfl⟩
    have hx6 := six_le_of_len_ge_three hl3
    have hn4 : 4 ≤ fibPredShift x + 1 := by
      have := fibPredShift_mono (show 5 ≤ x by omega); rw [fp_five] at this; omega
    exact quetA_eq_fibSuccShift_sub_one_of_zeckendorf hn4
      (fibSuccShift_fibPredShift_add_one_of_three_mem' h3x) (Or.inr (Or.inr ⟨hl3, h3x, hpo⟩))

end Papers.arxiv_2308_06544

end
