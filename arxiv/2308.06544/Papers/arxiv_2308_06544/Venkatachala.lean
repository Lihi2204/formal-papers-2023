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

public import PaperLib.Computability.Automata.Synchronized
public import PaperLib.NumberTheory.Beatty.Zeckendorf

import Mathlib.Tactic.Linarith

/-!
# Venkatachala's Greedy Sum-Divisibility Sequence and Synchronized Automata

This module formalizes Sections 1–3 and Section 5 (Theorem 4 and Corollary 5) of Jeffrey Shallit,
*Proving properties of some greedily-defined integer recurrences via automata theory*
(`arXiv:2308.06544`), studying Venkatachala's greedy sequence `venkatachalaF` (OEIS A019444)
and its prefix-mean sequence `venkatachalaH` (OEIS A019446) under standard Lean axioms.

Starting from `venkatachalaF 0 = 0`, each term `venkatachalaF n` (`n ≥ 1`) is the least natural
number avoiding `{venkatachalaF 0, ..., venkatachalaF (n - 1)}` such that `n` divides
`∑_{1 ≤ i ≤ n} venkatachalaF i`, and `venkatachalaH n = (∑_{1 ≤ i ≤ n} venkatachalaF i) / n` (with
`venkatachalaH 0 = 0`). Following Section 2's inductive method, we establish the Zeckendorf shift
and golden-ratio Beatty closed forms, all seventeen properties `(a)`–`(q)` of Venkatachala's
theorem, Neretin's greedy distinct-differences characterization (`neretinF`), and the `8`-state
Fibonacci-synchronized automata `venkatachalaFpDFA` and `venkatachalaHpDFA`.

## Main declarations

* `venkatachalaF`, `venkatachalaH`, `venkatachalaF_eq_iff`, `mul_venkatachalaH`,
  `venkatachalaF_succ_eq_sub`, `venkatachalaF_succ_intCast_eq_sub`: greedy definitions and
  prefix-sum/difference laws.
* `venkatachalaH_eq_fibPredShift_add_one`, `venkatachalaF_eq_zeckendorf_ite`,
  `venkatachalaF_eq_ite`, `venkatachalaF_intCast_eq_ite`, `venkatachalaF_bounds`,
  `venkatachalaF_intCast_bounds`: Zeckendorf and golden-ratio Beatty closed forms and bounds.
* `venkatachalaH_monotone` through `not_exists_venkatachalaF_succ_eq_add_one`, and
  `venkatachalaFPerm`: all seventeen properties `(a)`–`(q)` of Venkatachala's sequence.
* `neretinF`, `neretinF_eq_venkatachalaF`, `venkatachalaF_lex_le_of_distinct_sub`,
  `venkatachalaF_lt_of_first_ne`: Neretin's greedy distinct-differences sequence and global
  lexicographic-least characterization.
* `venkatachalaFpDFA`, `computesZeckendorfFun_venkatachalaFpDFA`, `venkatachalaHpDFA`,
  `computesZeckendorfFun_venkatachalaHpDFA`, `map_range_venkatachalaF`,
  `map_range_venkatachalaH`, `two_mul_venkatachalaF_sub_counterexample`: `8`-state synchronized
  automata, Table 1 initial values, and Section 2 typo counterexample.

## Source correspondence

* `arXiv:2308.06544` (`venkat2.tex`):
  * Section 1: `exists_venkatachala_step`, `venkatachalaF`,
    `venkatachalaF_zero`, `venkatachalaF_ne_of_lt`, `dvd_sum_venkatachalaF`,
    `venkatachalaF_min`, `venkatachalaF_eq_iff`, `venkatachalaH`,
    `venkatachalaH_def`, `venkatachalaH_zero`, `venkatachalaH_of_pos`,
    `map_range_venkatachalaF`, `map_range_venkatachalaH`.
  * Section 2 (`\label{sec2}`,
    Remark 1): `mul_venkatachalaH`, `venkatachalaF_succ_eq_sub`,
    `venkatachalaF_succ_intCast_eq_sub`, `venkatachalaH_succ`,
    `venkatachalaH_eq_fibPredShift_add_one`, `venkatachalaF_one`,
    `venkatachalaF_eq_zeckendorf_ite`, `venkatachalaF_lt_two_mul`,
    `venkatachalaF_le_or_exists_lt_add`, `exists_neretin_step`, `neretinF`,
    `neretinF_zero`, `one_le_neretinF`, `neretinF_ne_of_lt`,
    `neretinF_sub_ne_of_lt`, `neretinF_min`, `neretinF_eq_iff`,
    `neretinF_eq_venkatachalaF`, `venkatachalaF_lex_le_of_distinct_sub`,
    `venkatachalaF_lt_of_first_ne`, `venkatachalaFpDFA`,
    `computesZeckendorfFun_venkatachalaFpDFA`, `venkatachalaHpDFA`,
    `computesZeckendorfFun_venkatachalaHpDFA`, `two_mul_venkatachalaF_sub_counterexample`.
  * Section 3 (`\label{sec3}`, Theorem 2 `(a)`–`(q)`): `venkatachalaH_monotone`,
    `venkatachalaH_le`, `venkatachalaH_succ_eq_or`, `venkatachalaH_succ_mem`,
    `venkatachalaH_succ_eq_iff`, `venkatachalaH_succ_eq_add_one_iff`,
    `venkatachalaH_comp_add_succ`, `venkatachalaF_involutive`,
    `venkatachalaF_venkatachalaF`, `venkatachalaH_add_self`,
    `venkatachalaH_eq_floor_goldenRatio`, `venkatachalaH_eq_natFloor_goldenRatio`,
    `not_exists_three_venkatachalaH_eq`, `not_venkatachalaH_eq_of_pairwise_ne`,
    `venkatachalaH_lt_add_two`, `venkatachalaH_surjective`, `venkatachalaF_surjective`,
    `venkatachalaF_injective`, `venkatachalaFPerm`, `venkatachalaFPerm_apply`,
    `venkatachalaFPerm_symm`, `venkatachalaH_le_sub_two`,
    `venkatachalaH_intCast_le_sub_two`, `venkatachalaH_lt_venkatachalaF_of_lt`,
    `venkatachalaF_ne_pred_add_one`, `not_exists_venkatachalaF_succ_eq_add_one`.
  * Section 5 (Theorem 4 and Corollary 5): `venkatachalaF_eq_ite`,
    `venkatachalaF_intCast_eq_ite`, `venkatachalaF_bounds`,
    `venkatachalaF_intCast_bounds`.

## Formalization Notes

* Section 2, line 297 (`venkat2.tex`, `arXiv:2308.06544`): the
  prose writes `(n+1)f'(n+1) - n f'(n) - h'(n+1)` with `f'` and `h'` swapped, whereas lines 262
  and 267 write `(n+1)h'(n+1) - n h'(n) - f'(n+1)`. At `n = 1` the swapped expression is nonzero
  (`two_mul_venkatachalaF_sub_counterexample`), while the true identity is proved in
  `venkatachalaF_succ_eq_sub` and `venkatachalaF_succ_intCast_eq_sub`.
-/

public section

namespace Papers.arxiv_2308_06544

open Automata Nat

/-! ### Section 1: Genuine Greedy Definition of `venkatachalaF` and `venkatachalaH` -/

private lemma eq_add_one_of_one_le {n : ℕ} (hn : 1 ≤ n) : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
private lemma sum_Icc_one_succ (g : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 (n + 1), g i = (∑ i ∈ Finset.Icc 1 n, g i) + g (n + 1) := by
  have heq : ∀ m : ℕ, Finset.Icc 1 m = Finset.Ioc 0 m := fun m ↦ by
    ext i; simp [Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]
  rw [heq, heq, Finset.sum_Ioc_succ_top (Nat.zero_le n)]

/-- Existence of a valid greedy extension at step `n + 1` for Venkatachala's recurrence. -/
theorem exists_venkatachala_step (n : ℕ) (prev : Fin (n + 1) → ℕ) :
    ∃ x : ℕ, (∀ i : Fin (n + 1), x ≠ prev i) ∧
      (n + 1) ∣ ((∑ i : Fin (n + 1) with 1 ≤ i.val, prev i) + x) := by
  let S := ∑ i : Fin (n + 1) with 1 ≤ i.val, prev i
  let M := (∑ i : Fin (n + 1), prev i) + 1
  have hms : M + S ≤ (n + 1) * (M + S) := Nat.le_mul_of_pos_left (M + S) (Nat.succ_pos n)
  refine ⟨(n + 1) * (M + S) - S, fun i _ ↦ ?_, ⟨M + S, by omega⟩⟩
  have := Finset.single_le_sum (f := prev) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega

/-- Venkatachala's greedy sequence `(f(n))_{n ≥ 0}` (OEIS A019444): `venkatachalaF 0 = 0`, and for
`n ≥ 1`, `venkatachalaF n` is the least `x : ℕ` avoiding `venkatachalaF i` (`i < n`) such that
`n ∣ (∑_{1 ≤ i ≤ n - 1} venkatachalaF i) + x`. -/
noncomputable def venkatachalaF : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.find (exists_venkatachala_step n fun i ↦ venkatachalaF i.val)
/-- Base value `venkatachalaF 0 = 0`. -/
@[simp, grind =] theorem venkatachalaF_zero : venkatachalaF 0 = 0 := by rw [venkatachalaF]

private lemma sum_fin_pos_eq_sum_Icc (g : ℕ → ℕ) (n : ℕ) :
    (∑ i : Fin (n + 1) with 1 ≤ i.val, g i.val) = ∑ k ∈ Finset.Icc 1 n, g k := by
  refine Finset.sum_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_Icc.mpr ⟨hi, Nat.le_of_lt_succ i.isLt⟩
  · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    exact ⟨⟨k, Nat.lt_succ_of_le hkn⟩, by simp [hk1], rfl⟩
private lemma venkatachalaF_succ_spec (m : ℕ) :
    (∀ i : Fin (m + 1), venkatachalaF (m + 1) ≠ venkatachalaF i.val) ∧
      (m + 1) ∣ ((∑ k ∈ Finset.Icc 1 m, venkatachalaF k) + venkatachalaF (m + 1)) := by
  have hs := Nat.find_spec (exists_venkatachala_step m fun j ↦ venkatachalaF j.val)
  rw [← venkatachalaF] at hs; rwa [sum_fin_pos_eq_sum_Icc] at hs

/-- Every term `venkatachalaF n` avoids all earlier values `venkatachalaF i` (`i < n`). -/
theorem venkatachalaF_ne_of_lt {i n : ℕ} (hi : i < n) : venkatachalaF n ≠ venkatachalaF i := by
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le (by omega : 1 ≤ n)
  exact (venkatachalaF_succ_spec m).1 ⟨i, hi⟩
private lemma venkatachalaF_pos {n : ℕ} (hn : 1 ≤ n) : 0 < venkatachalaF n :=
  Nat.pos_of_ne_zero (by simpa using venkatachalaF_ne_of_lt hn)
/-- For every `1 ≤ n`, `n` divides `∑ i ∈ Finset.Icc 1 n, venkatachalaF i`. -/
theorem dvd_sum_venkatachalaF {n : ℕ} (hn : 1 ≤ n) :
    n ∣ ∑ i ∈ Finset.Icc 1 n, venkatachalaF i := by
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hn
  rw [sum_Icc_one_succ]; exact (venkatachalaF_succ_spec m).2
/-- Greedy minimality of `venkatachalaF n` (`1 ≤ n`) among distinct divisible extensions. -/
theorem venkatachalaF_min {n x : ℕ} (hn : 1 ≤ n) (hdistinct : ∀ i < n, x ≠ venkatachalaF i)
    (hdvd : n ∣ ((∑ i ∈ Finset.Icc 1 (n - 1), venkatachalaF i) + x)) : venkatachalaF n ≤ x := by
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hn; rw [venkatachalaF]
  exact Nat.find_min' (exists_venkatachala_step m fun j ↦ venkatachalaF j.val)
    ⟨fun j ↦ hdistinct j.val j.isLt, by rwa [sum_fin_pos_eq_sum_Icc]⟩
/-- Exact greedy characterization of `venkatachalaF n = x` for `1 ≤ n`. -/
theorem venkatachalaF_eq_iff {n x : ℕ} (hn : 1 ≤ n) :
    venkatachalaF n = x ↔ (∀ i < n, x ≠ venkatachalaF i) ∧
      n ∣ ((∑ i ∈ Finset.Icc 1 (n - 1), venkatachalaF i) + x) ∧
      ∀ y < x, (∃ i < n, y = venkatachalaF i) ∨
        ¬ n ∣ ((∑ i ∈ Finset.Icc 1 (n - 1), venkatachalaF i) + y) := by
  have hsum_fn : (∑ i ∈ Finset.Icc 1 (n - 1), venkatachalaF i) + venkatachalaF n =
      ∑ i ∈ Finset.Icc 1 n, venkatachalaF i := by
    obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hn; exact (sum_Icc_one_succ venkatachalaF m).symm
  refine ⟨?_, fun ⟨hdist, hdvd, hmin⟩ ↦ le_antisymm (venkatachalaF_min hn hdist hdvd) ?_⟩
  · rintro rfl; refine ⟨fun _ hi ↦ venkatachalaF_ne_of_lt hi,
      hsum_fn.symm ▸ dvd_sum_venkatachalaF hn, fun y hy ↦ ?_⟩
    by_contra h; push Not at h; have := venkatachalaF_min hn h.1 h.2; omega
  · by_contra hlt; push Not at hlt
    exact (hmin (venkatachalaF n) hlt).elim (fun ⟨_, hi, heq⟩ ↦ venkatachalaF_ne_of_lt hi heq)
      fun hndvd ↦ hndvd (hsum_fn.symm ▸ dvd_sum_venkatachalaF hn)

/-- Venkatachala's prefix-mean sequence `(h(n))_{n ≥ 0}` (OEIS A019446). -/
noncomputable def venkatachalaH (n : ℕ) : ℕ :=
  if n = 0 then 0 else (∑ i ∈ Finset.Icc 1 n, venkatachalaF i) / n
/-- Definitional unfolding of `venkatachalaH`. -/
theorem venkatachalaH_def (n : ℕ) :
    venkatachalaH n = if n = 0 then 0 else (∑ i ∈ Finset.Icc 1 n, venkatachalaF i) / n := by
  rfl
/-- Base value `venkatachalaH 0 = 0`. -/
@[simp, grind =] theorem venkatachalaH_zero : venkatachalaH 0 = 0 := by rfl
/-- Quotient formula for `venkatachalaH n` at positive indices `1 ≤ n`. -/
theorem venkatachalaH_of_pos {n : ℕ} (hn : 1 ≤ n) :
    venkatachalaH n = (∑ i ∈ Finset.Icc 1 n, venkatachalaF i) / n := by
  have hne : n ≠ 0 := by omega
  simp [venkatachalaH_def, hne]
/-- Exact prefix-sum identity `n * venkatachalaH n = ∑_{1 ≤ i ≤ n} venkatachalaF i`. -/
theorem mul_venkatachalaH (n : ℕ) :
    n * venkatachalaH n = ∑ i ∈ Finset.Icc 1 n, venkatachalaF i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  · rw [venkatachalaH_of_pos hn]; exact Nat.mul_div_cancel' (dvd_sum_venkatachalaF hn)
/-- Natural-number difference law `(n + 1) * venkatachalaH (n + 1) - n * venkatachalaH n =
venkatachalaF (n + 1)`. -/
theorem venkatachalaF_succ_eq_sub (n : ℕ) :
    (n + 1) * venkatachalaH (n + 1) - n * venkatachalaH n = venkatachalaF (n + 1) := by
  rw [mul_venkatachalaH (n + 1), mul_venkatachalaH n, sum_Icc_one_succ, Nat.add_sub_cancel_left]
/-- Integer-cast difference law `(n + 1) * venkatachalaH (n + 1) - n * venkatachalaH n =
venkatachalaF (n + 1)` in `ℤ`. -/
theorem venkatachalaF_succ_intCast_eq_sub (n : ℕ) :
    ((n + 1 : ℕ) : ℤ) * (venkatachalaH (n + 1) : ℤ) - (n : ℤ) * (venkatachalaH n : ℤ) =
      (venkatachalaF (n + 1) : ℤ) := by
  have hadd : n * venkatachalaH n + venkatachalaF (n + 1) = (n + 1) * venkatachalaH (n + 1) := by
    rw [mul_venkatachalaH, mul_venkatachalaH, sum_Icc_one_succ]
  have hz := congrArg (Nat.cast (R := ℤ)) hadd; push_cast at hz ⊢; linarith

/-! ### Section 2: Candidate Shift Functions, Inductive Verification, and Beatty Closed Forms -/

private def candH : ℕ → ℕ | 0 => 0 | n + 1 => fibPredShift n + 1
private def candF : ℕ → ℕ | 0 => 0 | n + 1 => (n + 1) * candH (n + 1) - n * candH n
private lemma candH_mono_succ (n : ℕ) : candH n ≤ candH (n + 1) := by
  cases n with
  | zero => simp [candH]
  | succ m => exact Nat.add_le_add_right (fibPredShift_mono m.le_succ) 1
private lemma mul_candH_add_candF_succ (n : ℕ) :
    n * candH n + candF (n + 1) = (n + 1) * candH (n + 1) := by
  dsimp [candF]; have := Nat.mul_le_mul (Nat.le_add_right n 1) (candH_mono_succ n); omega
private lemma sum_Icc_candF (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, candF i = n * candH n := by
  induction n with
  | zero => simp [candH]
  | succ m ih => rw [sum_Icc_one_succ, ih, mul_candH_add_candF_succ]
private lemma mem_range_natSeq_goldenRatio_succ_iff (m : ℕ) :
    m + 1 ∈ Set.range (Beatty.natSeq Real.goldenRatio) ↔ 2 ∉ m.zeckendorf := by
  rw [← mem_range_fibSuccShift_iff]
  refine ⟨?_, fun ⟨q, hq⟩ ↦ ⟨q + 1, hq ▸ Beatty.natSeq_goldenRatio_succ q⟩⟩
  rintro ⟨k, hk⟩; cases k with
  | zero => simp at hk
  | succ q => rw [Beatty.natSeq_goldenRatio_succ] at hk; exact ⟨q, by omega⟩
private lemma candF_succ_of_mem_range {r : ℕ}
    (hr : r ∈ Set.range (Beatty.natSeq Real.goldenRatio)) : candF (r + 1) = fibSuccShift r + 1 := by
  cases r with
  | zero => simp [candF, candH]
  | succ m =>
    have h2 := (mem_range_natSeq_goldenRatio_succ_iff m).mp hr
    have := fibSuccShift_eq_add_fibPredShift m; dsimp [candF, candH]
    rw [fibPredShift_add_one_of_two_notMem h2, fibSuccShift_add_one_of_two_notMem h2]
    have : (m + 1 + 1) * (fibPredShift m + 1 + 1) =
        (m + 1) * (fibPredShift m + 1) + fibPredShift m + m + 3 := by ring
    omega
private lemma candF_succ_of_notMem_range {r : ℕ}
    (hr : r ∉ Set.range (Beatty.natSeq Real.goldenRatio)) : candF (r + 1) = fibPredShift r + 1 := by
  cases r with
  | zero => exact False.elim (hr ⟨0, Beatty.natSeq_zero _⟩)
  | succ m =>
    have h2 : 2 ∈ m.zeckendorf := by
      by_contra hnot; exact hr ((mem_range_natSeq_goldenRatio_succ_iff m).mpr hnot)
    dsimp [candF, candH]; rw [fibPredShift_add_one_of_two_mem h2]
    have : (m + 1 + 1) * (fibPredShift m + 1) =
        (m + 1) * (fibPredShift m + 1) + (fibPredShift m + 1) := by ring
    omega
private lemma pos_of_natSeq_goldenRatio_eq_pos {k x : ℕ} (hx : 0 < x)
    (hk : Beatty.natSeq Real.goldenRatio k = x) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl | hkp; · simp at hk; omega
  · exact hkp
private lemma candF_involutive : Function.Involutive candF := fun n ↦ by
  cases n with
  | zero => rfl
  | succ r =>
    have hrs := Beatty.holderConjugate_goldenRatio; have hirr := Real.goldenRatio_irrational
    by_cases hr : r ∈ Set.range (Beatty.natSeq Real.goldenRatio)
    · rw [candF_succ_of_mem_range hr]; rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · rw [fibSuccShift_zero, candF_succ_of_mem_range hr, fibSuccShift_zero]
      · rcases hr with ⟨k, hk⟩; have hkpos := pos_of_natSeq_goldenRatio_eq_pos hrpos hk
        have hupper : fibSuccShift r = Beatty.natSeq (Real.goldenRatio ^ 2) k := by
          rw [← hk, Beatty.natSeq_goldenRatio_sq_eq_fibSuccShift]
        have hnot_lower : fibSuccShift r ∉ Set.range (Beatty.natSeq Real.goldenRatio) := by
          rintro ⟨j, hj⟩
          exact Set.disjoint_left.mp (Beatty.disjoint_natSeq_pos hrs hirr)
            ⟨j, pos_of_natSeq_goldenRatio_eq_pos (lt_trans hrpos (lt_fibSuccShift hrpos)) hj, hj⟩
            ⟨k, hkpos, hupper.symm⟩
        rw [candF_succ_of_notMem_range hnot_lower, fibPredShift_fibSuccShift]
    · rw [candF_succ_of_notMem_range hr]
      have hrpos : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | h; · exact False.elim (hr ⟨0, Beatty.natSeq_zero _⟩)
        · exact h
      have hcov : r ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 ∪
          Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
        rw [Beatty.natSeq_pos_union hrs hirr]; exact hrpos
      rcases hcov.resolve_left (fun ⟨k, _, hk⟩ ↦ hr ⟨k, hk⟩) with ⟨k, _, hk⟩
      rw [Beatty.natSeq_goldenRatio_sq_eq_fibSuccShift] at hk
      rw [← hk, fibPredShift_fibSuccShift, candF_succ_of_mem_range ⟨k, rfl⟩]
private lemma candF_lt_two_mul {n : ℕ} (hn : 1 ≤ n) : candF n < 2 * n := by
  obtain ⟨r, rfl⟩ := eq_add_one_of_one_le hn
  have := fibPredShift_le r; have := fibSuccShift_eq_add_fibPredShift r
  by_cases hr : r ∈ Set.range (Beatty.natSeq Real.goldenRatio)
  · rw [candF_succ_of_mem_range hr]; omega
  · rw [candF_succ_of_notMem_range hr]; omega
private lemma candF_le_natSeq_goldenRatio (m : ℕ) :
    candF m ≤ Beatty.natSeq Real.goldenRatio m := by
  cases m with
  | zero => simp [candF]
  | succ q =>
    rw [Beatty.natSeq_goldenRatio_succ]; have := fibSuccShift_eq_add_fibPredShift q
    by_cases hq : q ∈ Set.range (Beatty.natSeq Real.goldenRatio)
    · rw [candF_succ_of_mem_range hq]
    · rw [candF_succ_of_notMem_range hq]; omega
private lemma candF_le_or_exists_lt_add (n : ℕ) :
    candF n ≤ n ∨ ∃ i < n, candF n = n + candF i := by
  cases n with
  | zero => exact Or.inl le_rfl
  | succ r =>
    by_cases hr : r ∈ Set.range (Beatty.natSeq Real.goldenRatio)
    · right; rw [candF_succ_of_mem_range hr]; rcases hr with ⟨k, hk⟩
      refine ⟨candF k, by have := candF_le_natSeq_goldenRatio k; omega, ?_⟩
      rw [candF_involutive k, ← Beatty.fibPredShift_natSeq_goldenRatio k, hk,
        fibSuccShift_eq_add_fibPredShift]; omega
    · left; rw [candF_succ_of_notMem_range hr]; have := fibPredShift_le r; omega
private lemma venkatachalaF_eq_candF : ∀ n : ℕ, venkatachalaF n = candF n := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [candF]
    | succ m =>
      have hsum_eq : ∑ i ∈ Finset.Icc 1 m, venkatachalaF i = m * candH m := by
        rw [← sum_Icc_candF]
        exact Finset.sum_congr rfl fun i hi ↦ ih i (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
      have hle : venkatachalaF (m + 1) ≤ candF (m + 1) := by
        refine venkatachalaF_min (by omega) (fun i hi hEq ↦ ?_)
          (by simp [hsum_eq, mul_candH_add_candF_succ])
        rw [ih i hi] at hEq; exact hi.ne (candF_involutive.injective hEq).symm
      refine le_antisymm hle ?_; by_contra hlt; push Not at hlt
      have hdvd1 : (m + 1) ∣ (m * candH m + venkatachalaF (m + 1)) := by
        rw [← hsum_eq, ← sum_Icc_one_succ]; exact dvd_sum_venkatachalaF (by omega)
      have hdvd2 : (m + 1) ∣ (m * candH m + candF (m + 1)) := by
        rw [mul_candH_add_candF_succ]; exact dvd_mul_right (m + 1) (candH (m + 1))
      have hEq : (m * candH m + venkatachalaF (m + 1)) +
          (candF (m + 1) - venkatachalaF (m + 1)) = m * candH m + candF (m + 1) := by omega
      rcases (Nat.dvd_add_right hdvd1).mp (hEq ▸ hdvd2) with ⟨q, hq⟩
      have hlt2 : candF (m + 1) < 2 * (m + 1) := candF_lt_two_mul (by omega)
      have hq1 : q = 1 := by
        rcases q with _ | _ | q'; · omega
        · rfl
        · have : (m + 1) * (q' + 1 + 1) ≤ candF (m + 1) := hq ▸ Nat.sub_le _ _; nlinarith
      subst hq1; have hfpos : 0 < venkatachalaF (m + 1) := venkatachalaF_pos (by omega)
      rcases candF_le_or_exists_lt_add (m + 1) with hle_m | ⟨i, hi, hi_eq⟩
      · omega
      · exact venkatachalaF_ne_of_lt hi (by rw [ih i hi]; omega)
private lemma venkatachalaH_eq_candH (n : ℕ) : venkatachalaH n = candH n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · rfl
  · refine Nat.eq_of_mul_eq_mul_left hn ?_
    rw [mul_venkatachalaH, ← sum_Icc_candF]
    exact Finset.sum_congr rfl fun i _ ↦ venkatachalaF_eq_candF i

/-- At every successor index `n + 1`, `venkatachalaH (n + 1) = fibPredShift n + 1`. -/
@[simp, grind =] theorem venkatachalaH_succ (n : ℕ) :
    venkatachalaH (n + 1) = fibPredShift n + 1 := venkatachalaH_eq_candH (n + 1)
/-- Closed form `venkatachalaH n = fibPredShift (n - 1) + 1` for `1 ≤ n`. -/
theorem venkatachalaH_eq_fibPredShift_add_one {n : ℕ} (hn : 1 ≤ n) :
    venkatachalaH n = fibPredShift (n - 1) + 1 := by
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hn; exact venkatachalaH_succ m
/-- Base value `venkatachalaF 1 = 1`. -/
@[simp, grind =] theorem venkatachalaF_one : venkatachalaF 1 = 1 := by
  rw [venkatachalaF_eq_candF]; simp [candF, candH]
/-- Exact Zeckendorf closed form for `venkatachalaF n` (`1 ≤ n`). -/
theorem venkatachalaF_eq_zeckendorf_ite {n : ℕ} (hn : 1 ≤ n) :
    venkatachalaF n =
      if n = 1 ∨ 2 ∉ (n - 2).zeckendorf then fibSuccShift (n - 1) + 1
      else fibPredShift (n - 1) + 1 := by
  obtain ⟨r, rfl⟩ := eq_add_one_of_one_le hn; rw [venkatachalaF_eq_candF]; cases r with
  | zero => simp [candF, candH]
  | succ m =>
    have hne : m + 1 + 1 ≠ 1 := by omega
    simp only [hne, false_or, show m + 1 + 1 - 2 = m by omega, show m + 1 + 1 - 1 = m + 1 by omega]
    by_cases h2 : 2 ∈ m.zeckendorf
    · simp [h2, candF_succ_of_notMem_range fun hr ↦
        ((mem_range_natSeq_goldenRatio_succ_iff m).mp hr) h2]
    · simp [h2, candF_succ_of_mem_range ((mem_range_natSeq_goldenRatio_succ_iff m).mpr h2)]
/-- Linear upper bound `venkatachalaF n < 2 * n` for all `1 ≤ n`. -/
theorem venkatachalaF_lt_two_mul {n : ℕ} (hn : 1 ≤ n) : venkatachalaF n < 2 * n :=
  venkatachalaF_eq_candF n ▸ candF_lt_two_mul hn
/-- Dichotomy: either `venkatachalaF n ≤ n`, or `venkatachalaF n - n` occurs earlier. -/
theorem venkatachalaF_le_or_exists_lt_add (n : ℕ) :
    venkatachalaF n ≤ n ∨ ∃ i < n, venkatachalaF n = n + venkatachalaF i := by
  simp_rw [venkatachalaF_eq_candF]; exact candF_le_or_exists_lt_add n
/-- Golden-ratio Beatty closed form for `venkatachalaF n` (`1 ≤ n`) using `ℕ`-valued floors. -/
theorem venkatachalaF_eq_ite {n : ℕ} (hn : 1 ≤ n) :
    venkatachalaF n =
      @ite _ (∃ m : ℕ, n - 1 = ⌊(m : ℝ) * Real.goldenRatio⌋₊) (Classical.propDecidable _)
        ⌊(n : ℝ) * Real.goldenRatio⌋₊ (⌊(n : ℝ) / Real.goldenRatio⌋₊ + 1) := by
  obtain ⟨r, rfl⟩ := eq_add_one_of_one_le hn; rw [venkatachalaF_eq_candF]
  have hhi : ⌊((r + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ = fibSuccShift r + 1 := by
    rw [← Beatty.natSeq_def, Beatty.natSeq_goldenRatio_succ]
  have hlo : ⌊((r + 1 : ℕ) : ℝ) / Real.goldenRatio⌋₊ = fibPredShift r := by
    rw [div_eq_mul_inv, ← Beatty.natSeq_def, Beatty.natSeq_inv_goldenRatio_succ]
  split_ifs with h
  · rcases h with ⟨m, hm⟩
    exact hhi ▸ candF_succ_of_mem_range ⟨m, by rw [Beatty.natSeq_def]; omega⟩
  · refine hlo ▸ candF_succ_of_notMem_range fun ⟨m, hm⟩ ↦ h ⟨m, ?_⟩
    rw [Beatty.natSeq_def] at hm; omega
/-- Golden-ratio Beatty closed form for `venkatachalaF n` (`1 ≤ n`) using `ℤ`-valued floors. -/
theorem venkatachalaF_intCast_eq_ite {n : ℕ} (hn : 1 ≤ n) :
    (venkatachalaF n : ℤ) =
      @ite _ (∃ m : ℕ, (n : ℤ) - 1 = ⌊(m : ℝ) * Real.goldenRatio⌋) (Classical.propDecidable _)
        ⌊(n : ℝ) * Real.goldenRatio⌋ (⌊(n : ℝ) / Real.goldenRatio⌋ + 1) := by
  have hphi_nn : ∀ k : ℕ, 0 ≤ (k : ℝ) * Real.goldenRatio :=
    fun k ↦ mul_nonneg (Nat.cast_nonneg k) Real.goldenRatio_pos.le
  have hdiv_nn : 0 ≤ (n : ℝ) / Real.goldenRatio :=
    div_nonneg (Nat.cast_nonneg n) Real.goldenRatio_pos.le
  have hcond : (∃ m : ℕ, (n : ℤ) - 1 = ⌊(m : ℝ) * Real.goldenRatio⌋) ↔
      ∃ m : ℕ, n - 1 = ⌊(m : ℝ) * Real.goldenRatio⌋₊ := by
    refine exists_congr fun m ↦ ?_
    rw [← Int.natCast_floor_eq_floor (hphi_nn m), ← Nat.cast_one, ← Nat.cast_sub hn]
    exact Int.ofNat_inj
  rw [venkatachalaF_eq_ite hn]
  by_cases h : ∃ m : ℕ, n - 1 = ⌊(m : ℝ) * Real.goldenRatio⌋₊
  · simp only [h, hcond.mpr h, ↓reduceIte, Int.natCast_floor_eq_floor (hphi_nn n)]
  · have hz : ¬ ∃ m : ℕ, (n : ℤ) - 1 = ⌊(m : ℝ) * Real.goldenRatio⌋ := fun h' ↦ h (hcond.mp h')
    simp only [h, hz, ↓reduceIte, Nat.cast_add, Nat.cast_one, Int.natCast_floor_eq_floor hdiv_nn]
/-- Sharp golden-ratio floor bounds `⌊n / φ⌋₊ + 1 ≤ venkatachalaF n ≤ ⌊n * φ⌋₊` for `1 ≤ n`. -/
theorem venkatachalaF_bounds {n : ℕ} (hn : 1 ≤ n) :
    ⌊(n : ℝ) / Real.goldenRatio⌋₊ + 1 ≤ venkatachalaF n ∧
      venkatachalaF n ≤ ⌊(n : ℝ) * Real.goldenRatio⌋₊ := by
  have hadd := Beatty.natSeq_goldenRatio_eq_add_inv n
  rw [Beatty.natSeq_def, Beatty.natSeq_def, ← div_eq_mul_inv] at hadd
  rw [venkatachalaF_eq_ite hn]; split_ifs <;> omega
/-- Sharp integer-floor bounds `⌊n / φ⌋ + 1 ≤ venkatachalaF n ≤ ⌊n * φ⌋` in `ℤ` for `1 ≤ n`. -/
theorem venkatachalaF_intCast_bounds {n : ℕ} (hn : 1 ≤ n) :
    ⌊(n : ℝ) / Real.goldenRatio⌋ + 1 ≤ (venkatachalaF n : ℤ) ∧
      (venkatachalaF n : ℤ) ≤ ⌊(n : ℝ) * Real.goldenRatio⌋ := by
  rcases venkatachalaF_bounds hn with ⟨hlo, hhi⟩
  have h1 := Int.natCast_floor_eq_floor (div_nonneg (Nat.cast_nonneg n) Real.goldenRatio_pos.le)
  have h2 := Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg n) Real.goldenRatio_pos.le)
  have hlo' : (⌊(n : ℝ) / Real.goldenRatio⌋₊ : ℤ) + 1 ≤ (venkatachalaF n : ℤ) := by
    exact_mod_cast hlo
  have hhi' : (venkatachalaF n : ℤ) ≤ (⌊(n : ℝ) * Real.goldenRatio⌋₊ : ℤ) := by exact_mod_cast hhi
  exact ⟨h1 ▸ hlo', h2 ▸ hhi'⟩

/-! ### Section 3: Venkatachala's Seventeen Structural Properties `(a)`–`(q)` -/

/-- `venkatachalaH` is a nondecreasing function on `ℕ`. -/
theorem venkatachalaH_monotone : Monotone venkatachalaH := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  simp_rw [venkatachalaH_eq_candH]; exact candH_mono_succ n
/-- For every `n : ℕ`, `venkatachalaH n ≤ n`. -/
theorem venkatachalaH_le (n : ℕ) : venkatachalaH n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  · obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hn
    rw [venkatachalaH_succ]; exact Nat.add_le_add_right (fibPredShift_le m) 1
/-- Every unit step `n ↦ n + 1` increments `venkatachalaH` by either `0` or `1`. -/
theorem venkatachalaH_succ_eq_or (n : ℕ) :
    venkatachalaH (n + 1) = venkatachalaH n ∨ venkatachalaH (n + 1) = venkatachalaH n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · exact Or.inr (by simp)
  · obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hn; rw [venkatachalaH_succ, venkatachalaH_succ]
    exact (fibPredShift_succ_eq_or m).elim (fun h ↦ Or.inl (by omega)) fun h ↦ Or.inr (by omega)
/-- Set-membership form `venkatachalaH (n + 1) ∈ {venkatachalaH n, venkatachalaH n + 1}`. -/
theorem venkatachalaH_succ_mem (n : ℕ) :
    venkatachalaH (n + 1) ∈ ({venkatachalaH n, venkatachalaH n + 1} : Set ℕ) :=
  venkatachalaH_succ_eq_or n
private lemma mul_venkatachalaH_succ_pair (n : ℕ) :
    (n + 1) * venkatachalaH n = n * venkatachalaH n + venkatachalaH n ∧
      (n + 1) * (venkatachalaH n + 1) = n * venkatachalaH n + venkatachalaH n + n + 1 :=
  ⟨by ring, by ring⟩
/-- `venkatachalaH (n + 1) = venkatachalaH n` iff `venkatachalaF (n + 1) = venkatachalaH n`. -/
theorem venkatachalaH_succ_eq_iff (n : ℕ) :
    venkatachalaH (n + 1) = venkatachalaH n ↔ venkatachalaF (n + 1) = venkatachalaH n := by
  rw [← venkatachalaF_succ_eq_sub]; rcases mul_venkatachalaH_succ_pair n with ⟨h0, h1⟩
  rcases venkatachalaH_succ_eq_or n with h | h <;> rw [h] <;> omega
/-- `venkatachalaH (n + 1) = venkatachalaH n + 1` iff
`venkatachalaF (n + 1) = venkatachalaH n + n + 1`. -/
theorem venkatachalaH_succ_eq_add_one_iff (n : ℕ) :
    venkatachalaH (n + 1) = venkatachalaH n + 1 ↔
      venkatachalaF (n + 1) = venkatachalaH n + n + 1 := by
  rw [← venkatachalaF_succ_eq_sub]; rcases mul_venkatachalaH_succ_pair n with ⟨h0, h1⟩
  rcases venkatachalaH_succ_eq_or n with h | h <;> rw [h] <;> omega
/-- Self-composition identity `venkatachalaH (venkatachalaH n) + venkatachalaH (n + 1) = n + 2` for
`1 ≤ n`. -/
theorem venkatachalaH_comp_add_succ {n : ℕ} (hn : 1 ≤ n) :
    venkatachalaH (venkatachalaH n) + venkatachalaH (n + 1) = n + 2 := by
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hn
  rw [venkatachalaH_succ, venkatachalaH_succ, venkatachalaH_succ]
  have := fibSuccShift_eq_add_fibPredShift (fibPredShift m)
  by_cases h2 : 2 ∈ m.zeckendorf
  · have := fibPredShift_add_one_of_two_mem h2
    have := fibSuccShift_fibPredShift_of_two_mem h2; omega
  · have := fibPredShift_add_one_of_two_notMem h2
    have := fibSuccShift_fibPredShift_of_two_notMem h2; omega
/-- `venkatachalaF` is an involution on `ℕ`. -/
theorem venkatachalaF_involutive : Function.Involutive venkatachalaF := fun n ↦ by
  simp_rw [venkatachalaF_eq_candF]; exact candF_involutive n
@[simp, grind =] theorem venkatachalaF_venkatachalaF (n : ℕ) :
    venkatachalaF (venkatachalaF n) = n := venkatachalaF_involutive n
/-- Shifted self-composition identity `venkatachalaH (venkatachalaH n + n) = n + 1` for `1 ≤ n`. -/
theorem venkatachalaH_add_self {n : ℕ} (hn : 1 ≤ n) :
    venkatachalaH (venkatachalaH n + n) = n + 1 := by
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hn
  rw [venkatachalaH_succ,
    show fibPredShift m + 1 + (m + 1) = (m + fibPredShift m + 1) + 1 by omega,
    ← fibSuccShift_eq_add_fibPredShift, venkatachalaH_succ, fibPredShift_fibSuccShift_add_one]
/-- Golden-ratio Beatty formula `venkatachalaH n = ⌊n * φ⌋₊ - n + 1` in `ℕ` for `1 ≤ n`. -/
theorem venkatachalaH_eq_natFloor_goldenRatio {n : ℕ} (hn : 1 ≤ n) :
    venkatachalaH n = ⌊(n : ℝ) * Real.goldenRatio⌋₊ - n + 1 := by
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hn; have hb := Beatty.natSeq_goldenRatio_succ m
  rw [Beatty.natSeq_def, fibSuccShift_eq_add_fibPredShift] at hb; rw [venkatachalaH_succ, hb]; omega
/-- Golden-ratio Beatty formula `(venkatachalaH n : ℤ) = ⌊n * φ⌋ - n + 1` in `ℤ` for `1 ≤ n`. -/
theorem venkatachalaH_eq_floor_goldenRatio {n : ℕ} (hn : 1 ≤ n) :
    (venkatachalaH n : ℤ) = ⌊(n : ℝ) * Real.goldenRatio⌋ - (n : ℤ) + 1 := by
  have hle : n ≤ ⌊(n : ℝ) * Real.goldenRatio⌋₊ := by
    rw [← Beatty.natSeq_def, Beatty.natSeq_goldenRatio_eq_add_inv]; omega
  have hfl := Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg n) Real.goldenRatio_pos.le)
  rw [venkatachalaH_eq_natFloor_goldenRatio hn, Nat.cast_add, Nat.cast_sub hle, hfl, Nat.cast_one]
/-- Two-step strict growth `venkatachalaH n < venkatachalaH (n + 2)` for all `n : ℕ`. -/
theorem venkatachalaH_lt_add_two (n : ℕ) : venkatachalaH n < venkatachalaH (n + 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · rw [venkatachalaH_zero, venkatachalaH_succ]; omega
  · obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hn
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, venkatachalaH_succ, venkatachalaH_succ]
    by_cases h2 : 2 ∈ m.zeckendorf
    · have hnot2 : 2 ∉ (m + 1).zeckendorf :=
        mem_range_fibSuccShift_iff.mp ⟨fibPredShift m, fibSuccShift_fibPredShift_of_two_mem h2⟩
      have hp1 := fibPredShift_add_one_of_two_mem h2
      have hp2 := fibPredShift_add_one_of_two_notMem hnot2
      rw [show m + 1 + 1 = m + 2 by omega] at hp2; omega
    · have := fibPredShift_add_one_of_two_notMem h2
      have : fibPredShift (m + 1) ≤ fibPredShift (m + 2) := fibPredShift_mono (by omega); omega
private lemma abs_le_one_of_venkatachalaH_eq {a b : ℕ}
    (h : venkatachalaH a = venkatachalaH b) : a ≤ b + 1 ∧ b ≤ a + 1 := by
  refine ⟨?_, ?_⟩ <;> by_contra hgt
  · have := @venkatachalaH_monotone (b + 2) a (by omega); have := venkatachalaH_lt_add_two b; omega
  · have := @venkatachalaH_monotone (a + 2) b (by omega); have := venkatachalaH_lt_add_two a; omega
/-- `venkatachalaH` never takes the same value at three strictly increasing indices. -/
theorem not_exists_three_venkatachalaH_eq :
    ¬ ∃ n₁ n₂ n₃ : ℕ, n₁ < n₂ ∧ n₂ < n₃ ∧
      venkatachalaH n₁ = venkatachalaH n₂ ∧ venkatachalaH n₂ = venkatachalaH n₃ := by
  rintro ⟨n₁, n₂, n₃, h12, h23, heq1, heq2⟩
  have := (venkatachalaH_lt_add_two n₁).trans_le (@venkatachalaH_monotone (n₁ + 2) n₃ (by omega))
  omega
/-- `venkatachalaH` does not assume the same value at any three pairwise distinct indices. -/
theorem not_venkatachalaH_eq_of_pairwise_ne {n₁ n₂ n₃ : ℕ}
    (h₁₂ : n₁ ≠ n₂) (h₁₃ : n₁ ≠ n₃) (h₂₃ : n₂ ≠ n₃) :
    ¬ (venkatachalaH n₁ = venkatachalaH n₂ ∧ venkatachalaH n₂ = venkatachalaH n₃) := by
  rintro ⟨heq1, heq2⟩
  have := abs_le_one_of_venkatachalaH_eq heq1; have := abs_le_one_of_venkatachalaH_eq heq2
  have := abs_le_one_of_venkatachalaH_eq (heq1.trans heq2); omega
/-- `venkatachalaH` is surjective onto `ℕ`. -/
theorem venkatachalaH_surjective : Function.Surjective venkatachalaH := fun y ↦ by
  rcases Nat.eq_zero_or_pos y with rfl | hy; · exact ⟨0, venkatachalaH_zero⟩
  · obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hy
    exact ⟨fibSuccShift m + 1, by rw [venkatachalaH_succ, fibPredShift_fibSuccShift]⟩
/-- `venkatachalaF` is surjective onto `ℕ`. -/
theorem venkatachalaF_surjective : Function.Surjective venkatachalaF :=
  venkatachalaF_involutive.surjective
/-- `venkatachalaF` is injective on `ℕ`. -/
theorem venkatachalaF_injective : Function.Injective venkatachalaF :=
  venkatachalaF_involutive.injective
/-- Bundled involutive permutation of `ℕ` induced by `venkatachalaF`. -/
noncomputable def venkatachalaFPerm : Equiv.Perm ℕ :=
  venkatachalaF_involutive.toPerm venkatachalaF
@[simp, grind =] theorem venkatachalaFPerm_apply (n : ℕ) : venkatachalaFPerm n = venkatachalaF n :=
  congrFun (Function.Involutive.coe_toPerm venkatachalaF_involutive) n
@[simp] theorem venkatachalaFPerm_symm : venkatachalaFPerm.symm = venkatachalaFPerm :=
  Function.Involutive.toPerm_symm venkatachalaF_involutive
/-- For every `6 ≤ n`, `venkatachalaH n ≤ n - 2`. -/
theorem venkatachalaH_le_sub_two {n : ℕ} (hn : 6 ≤ n) : venkatachalaH n ≤ n - 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hp5 : fibPredShift 5 = 3 := fibPredShift_fib (k := 5) (by decide)
    rw [show (6 : ℕ) = 5 + 1 from rfl, venkatachalaH_succ, hp5]
  | succ k _ ih => rcases venkatachalaH_succ_eq_or k with h | h <;> omega
/-- Integer-cast bound `(venkatachalaH n : ℤ) ≤ n - 2` for all `6 ≤ n`. -/
theorem venkatachalaH_intCast_le_sub_two {n : ℕ} (hn : 6 ≤ n) :
    (venkatachalaH n : ℤ) ≤ (n : ℤ) - 2 := by have := venkatachalaH_le_sub_two hn; omega
private lemma venkatachalaH_le_venkatachalaF_succ (m : ℕ) :
    venkatachalaH m ≤ venkatachalaF (m + 1) := by
  rcases venkatachalaH_succ_eq_or m with h | h
  · rw [(venkatachalaH_succ_eq_iff m).mp h]
  · rw [(venkatachalaH_succ_eq_add_one_iff m).mp h]; omega
/-- Persistence of `venkatachalaH n < venkatachalaF (n + 1)` across all `j ≥ n + 1`. -/
theorem venkatachalaH_lt_venkatachalaF_of_lt {n : ℕ}
    (h : venkatachalaH n < venkatachalaF (n + 1)) {j : ℕ} (hj : n + 1 ≤ j) :
    venkatachalaH n < venkatachalaF j := by
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le (by omega : 1 ≤ j)
  rcases eq_or_lt_of_le (by omega : n ≤ m) with rfl | hnm; · exact h
  · have hstep : venkatachalaH (n + 1) = venkatachalaH n + 1 := by
      rcases venkatachalaH_succ_eq_or n with heq | hadd
      · have := (venkatachalaH_succ_eq_iff n).mp heq; omega
      · exact hadd
    have := @venkatachalaH_monotone (n + 1) m (by omega)
    have := venkatachalaH_le_venkatachalaF_succ m; omega
/-- No index `k ≥ 2` satisfies `venkatachalaF k = venkatachalaF (k - 1) + 1`. -/
theorem venkatachalaF_ne_pred_add_one {k : ℕ} (hk : 2 ≤ k) :
    venkatachalaF k ≠ venkatachalaF (k - 1) + 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; have hk2 := venkatachalaH_lt_add_two n
  have hor2 := venkatachalaH_succ_eq_or (n + 1); have heq2 := venkatachalaH_succ_eq_iff (n + 1)
  have hadd2 := venkatachalaH_succ_eq_add_one_iff (n + 1)
  rw [show n + 1 + 1 = n + 2 by omega] at hor2 heq2 hadd2; rw [show n + 2 - 1 = n + 1 by omega]
  rcases venkatachalaH_succ_eq_or n with h1 | h1 <;> rcases hor2 with h2 | h2
  · omega
  · have := (venkatachalaH_succ_eq_iff n).mp h1; have := hadd2.mp h2; omega
  · have := (venkatachalaH_succ_eq_add_one_iff n).mp h1; have := heq2.mp h2; omega
  · have := (venkatachalaH_succ_eq_add_one_iff n).mp h1; have := hadd2.mp h2; omega
/-- No `k ≥ 2` and `ℓ : ℤ` satisfy `venkatachalaF (k - 1) = ℓ` and `venkatachalaF k = ℓ + 1`. -/
theorem not_exists_venkatachalaF_succ_eq_add_one :
    ¬ ∃ (k : ℕ) (ℓ : ℤ), 2 ≤ k ∧
      (venkatachalaF (k - 1) : ℤ) = ℓ ∧ (venkatachalaF k : ℤ) = ℓ + 1 := by
  rintro ⟨k, _, hk, rfl, hEq⟩; exact venkatachalaF_ne_pred_add_one hk (by omega)

/-! ### Section 4: Neretin's Greedy Distinct-Differences Characterization -/

/-- Existence of a valid greedy extension at step `n + 1` for Neretin's recurrence. -/
theorem exists_neretin_step (n : ℕ) (prev : Fin (n + 1) → ℕ) :
    ∃ x : ℕ, 1 ≤ x ∧ (∀ i : Fin (n + 1), 1 ≤ i.val → x ≠ prev i) ∧
      ∀ i : Fin (n + 1), 1 ≤ i.val →
        (x : ℤ) - ((n + 1 : ℕ) : ℤ) ≠ (prev i : ℤ) - (i.val : ℤ) := by
  let M := (∑ i : Fin (n + 1), prev i) + n + 2
  refine ⟨M, by omega, fun i _ _ ↦ ?_, fun i _ _ ↦ ?_⟩ <;>
    have := Finset.single_le_sum (f := prev) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) <;>
    omega
/-- Neretin's greedy sequence: `neretinF 0 = 0`, and for `1 ≤ n`, `neretinF n` is the least `x ≥ 1`
with distinct values and distinct differences `(x : ℤ) - n` across `1 ≤ i < n`. -/
noncomputable def neretinF : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.find (exists_neretin_step n fun i ↦ neretinF i.val)
/-- Base value `neretinF 0 = 0`. -/
@[simp, grind =] theorem neretinF_zero : neretinF 0 = 0 := by rw [neretinF]
private lemma neretinF_succ_spec (m : ℕ) :
    1 ≤ neretinF (m + 1) ∧ (∀ j : Fin (m + 1), 1 ≤ j.val → neretinF (m + 1) ≠ neretinF j.val) ∧
      ∀ j : Fin (m + 1), 1 ≤ j.val →
        (neretinF (m + 1) : ℤ) - ((m + 1 : ℕ) : ℤ) ≠ (neretinF j.val : ℤ) - (j.val : ℤ) := by
  have hs := Nat.find_spec (exists_neretin_step m fun j ↦ neretinF j.val); rwa [← neretinF] at hs
/-- For every `1 ≤ n`, `1 ≤ neretinF n`. -/
theorem one_le_neretinF {n : ℕ} (hn : 1 ≤ n) : 1 ≤ neretinF n := by
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hn; exact (neretinF_succ_spec m).1
/-- Distinctness of values of `neretinF` on positive indices `1 ≤ i < n`. -/
theorem neretinF_ne_of_lt {i n : ℕ} (hi1 : 1 ≤ i) (hin : i < n) : neretinF n ≠ neretinF i := by
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le (by omega : 1 ≤ n)
  exact (neretinF_succ_spec m).2.1 ⟨i, hin⟩ hi1
/-- Distinctness of differences `(neretinF n : ℤ) - n` on positive indices `1 ≤ i < n`. -/
theorem neretinF_sub_ne_of_lt {i n : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    (neretinF n : ℤ) - (n : ℤ) ≠ (neretinF i : ℤ) - (i : ℤ) := by
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le (by omega : 1 ≤ n)
  exact (neretinF_succ_spec m).2.2 ⟨i, hin⟩ hi1
/-- Greedy minimality of `neretinF n` for `1 ≤ n`. -/
theorem neretinF_min {n x : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x)
    (hval : ∀ i, 1 ≤ i → i < n → x ≠ neretinF i)
    (hdiff : ∀ i, 1 ≤ i → i < n → (x : ℤ) - (n : ℤ) ≠ (neretinF i : ℤ) - (i : ℤ)) :
    neretinF n ≤ x := by
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hn; rw [neretinF]
  exact Nat.find_min' (exists_neretin_step m fun j ↦ neretinF j.val)
    ⟨hx, fun j hj ↦ hval j.val hj j.isLt, fun j hj ↦ hdiff j.val hj j.isLt⟩
/-- Exact greedy characterization of `neretinF n = x` for `1 ≤ n`. -/
theorem neretinF_eq_iff {n x : ℕ} (hn : 1 ≤ n) :
    neretinF n = x ↔ 1 ≤ x ∧ (∀ i, 1 ≤ i → i < n → x ≠ neretinF i) ∧
      (∀ i, 1 ≤ i → i < n → (x : ℤ) - (n : ℤ) ≠ (neretinF i : ℤ) - (i : ℤ)) ∧
      ∀ y, 1 ≤ y → y < x → (∃ i, 1 ≤ i ∧ i < n ∧ y = neretinF i) ∨
        ∃ i, 1 ≤ i ∧ i < n ∧ (y : ℤ) - (n : ℤ) = (neretinF i : ℤ) - (i : ℤ) := by
  refine ⟨?_, fun ⟨hx1, hval, hdiff, hmin⟩ ↦ le_antisymm (neretinF_min hn hx1 hval hdiff) ?_⟩
  · rintro rfl
    refine ⟨one_le_neretinF hn, fun _ hi1 hin ↦ neretinF_ne_of_lt hi1 hin,
      fun _ hi1 hin ↦ neretinF_sub_ne_of_lt hi1 hin, fun y hy1 hylt ↦ ?_⟩
    by_contra h; push Not at h; have := neretinF_min hn hy1 h.1 h.2; omega
  · by_contra hlt; push Not at hlt
    exact (hmin (neretinF n) (one_le_neretinF hn) hlt).elim
      (fun ⟨_, hi1, hin, heq⟩ ↦ neretinF_ne_of_lt hi1 hin heq)
      fun ⟨_, hi1, hin, hdeq⟩ ↦ neretinF_sub_ne_of_lt hi1 hin hdeq

private lemma exists_venkatachalaF_sub_eq_iff (m : ℕ) (d : ℤ) :
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ (venkatachalaF i : ℤ) - (i : ℤ) = d) ↔
      -((m : ℤ) - (venkatachalaH m : ℤ)) ≤ d ∧ d ≤ (venkatachalaH m : ℤ) - 1 := by
  induction m with
  | zero =>
    simp only [venkatachalaH_zero, Nat.cast_zero, sub_self, neg_zero, zero_sub]
    constructor <;> [rintro ⟨i, _, _, _⟩; intro _] <;> omega
  | succ m ih =>
    have hsplit : (∃ i : ℕ, 1 ≤ i ∧ i ≤ m + 1 ∧ (venkatachalaF i : ℤ) - (i : ℤ) = d) ↔
        (∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ (venkatachalaF i : ℤ) - (i : ℤ) = d) ∨
          (venkatachalaF (m + 1) : ℤ) - ((m + 1 : ℕ) : ℤ) = d := by
      refine ⟨fun ⟨i, hi1, him, hd⟩ ↦ ?_, fun h ↦ h.elim
        (fun ⟨i, hi1, him, hd⟩ ↦ ⟨i, hi1, by omega, hd⟩) fun hd ↦ ⟨m + 1, by omega, le_rfl, hd⟩⟩
      exact (eq_or_lt_of_le him).elim (fun h ↦ Or.inr (h ▸ hd))
        fun _ ↦ Or.inl ⟨i, hi1, by omega, hd⟩
    rw [hsplit, ih]; have := venkatachalaH_le m
    rcases venkatachalaH_succ_eq_or m with heq | hadd
    · have hmpos : 1 ≤ m := by rcases Nat.eq_zero_or_pos m with rfl | h; · simp at heq
                               · exact h
      have : 1 ≤ venkatachalaH m := by simpa using venkatachalaH_monotone hmpos
      rw [heq, (venkatachalaH_succ_eq_iff m).mp heq]; push_cast; omega
    · rw [hadd, (venkatachalaH_succ_eq_add_one_iff m).mp hadd]; push_cast; omega
private lemma neretinF_eq_venkatachalaF_aux : ∀ k : ℕ, neretinF k = venkatachalaF k := by
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
    · obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hk; rw [neretinF_eq_iff (by omega)]
      refine ⟨venkatachalaF_pos (by omega),
        fun i _ hin ↦ ih i hin ▸ venkatachalaF_ne_of_lt hin,
        fun i hi1 hin hdeq ↦ ?_, fun y hy1 hylt ↦ ?_⟩
      · rw [ih i hin] at hdeq
        have hmem := (exists_venkatachalaF_sub_eq_iff m
          ((venkatachalaF (m + 1) : ℤ) - ((m + 1 : ℕ) : ℤ))).mp ⟨i, hi1, by omega, hdeq.symm⟩
        rcases venkatachalaH_succ_eq_or m with heq | hadd
        · rw [(venkatachalaH_succ_eq_iff m).mp heq] at hmem; push_cast at hmem; omega
        · rw [(venkatachalaH_succ_eq_add_one_iff m).mp hadd] at hmem; push_cast at hmem; omega
      · by_cases hyh : y ≤ venkatachalaH m
        · left; have hfy1 : 1 ≤ venkatachalaF y := venkatachalaF_pos hy1
          have hfy_lt : venkatachalaF y < m + 1 := by
            by_contra hge; push Not at hge
            rcases lt_or_eq_of_le hyh with hylt_h | rfl
            · obtain ⟨r, hfy_eq⟩ := eq_add_one_of_one_le hfy1
              have := @venkatachalaH_monotone m r (by omega)
              have := venkatachalaH_le_venkatachalaF_succ r
              have : venkatachalaF (r + 1) = y := by rw [← hfy_eq, venkatachalaF_venkatachalaF]
              omega
            · have hpersist := venkatachalaH_lt_venkatachalaF_of_lt hylt hge
              rw [venkatachalaF_venkatachalaF] at hpersist; omega
          exact ⟨venkatachalaF y, hfy1, hfy_lt,
            by rw [ih (venkatachalaF y) hfy_lt, venkatachalaF_venkatachalaF]⟩
        · right
          have hf_jump : venkatachalaF (m + 1) = venkatachalaH m + m + 1 := by
            rcases venkatachalaH_succ_eq_or m with heq | hadd
            · have := (venkatachalaH_succ_eq_iff m).mp heq; omega
            · exact (venkatachalaH_succ_eq_add_one_iff m).mp hadd
          rcases (exists_venkatachalaF_sub_eq_iff m ((y : ℤ) - ((m + 1 : ℕ) : ℤ))).mpr
            (by push_cast; omega) with ⟨i, hi1, him, hdi⟩
          exact ⟨i, hi1, by omega, by rw [ih i (by omega)]; exact hdi.symm⟩
/-- **Neretin's characterization:** for every `1 ≤ n`, `neretinF n = venkatachalaF n`. -/
theorem neretinF_eq_venkatachalaF {n : ℕ} (hn : 1 ≤ n) : neretinF n = venkatachalaF n := by
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hn; exact neretinF_eq_venkatachalaF_aux (m + 1)

/-- **Lexicographic minimality of `venkatachalaF`:** among sequences `g` of positive integers on
`[1, n]` with distinct values and distinct differences `g i - i` that agree with `venkatachalaF`
on `[1, n - 1]`, `venkatachalaF n ≤ g n`. -/
theorem venkatachalaF_lex_le_of_distinct_sub {g : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hg_pos : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ g i)
    (hg_inj : ∀ i j, 1 ≤ i → i < j → j ≤ n → g i ≠ g j)
    (hg_diff : ∀ i j, 1 ≤ i → i < j → j ≤ n → (g i : ℤ) - (i : ℤ) ≠ (g j : ℤ) - (j : ℤ))
    (hprefix : ∀ i, 1 ≤ i → i < n → g i = venkatachalaF i) :
    venkatachalaF n ≤ g n := by
  rw [← neretinF_eq_venkatachalaF hn]
  refine neretinF_min hn (hg_pos n hn le_rfl) (fun i hi1 hin hEq ↦ ?_) (fun i hi1 hin hdEq ↦ ?_)
  · exact hg_inj i n hi1 hin le_rfl
      ((hprefix i hi1 hin).trans ((neretinF_eq_venkatachalaF hi1).symm.trans hEq.symm))
  · refine hg_diff i n hi1 hin le_rfl ?_
    rw [hprefix i hi1 hin, ← neretinF_eq_venkatachalaF hi1, hdEq]

/-- **Strict lexicographic minimality at first divergence:** if a sequence `g` of positive
integers on `[1, n]` with distinct values and distinct differences `g i - i` agrees with
`venkatachalaF` on `[1, n - 1]` and satisfies `g n ≠ venkatachalaF n`, then `venkatachalaF n < g n`.
-/
theorem venkatachalaF_lt_of_first_ne {g : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hg_pos : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ g i)
    (hg_inj : ∀ i j, 1 ≤ i → i < j → j ≤ n → g i ≠ g j)
    (hg_diff : ∀ i j, 1 ≤ i → i < j → j ≤ n → (g i : ℤ) - (i : ℤ) ≠ (g j : ℤ) - (j : ℤ))
    (hprefix : ∀ i, 1 ≤ i → i < n → g i = venkatachalaF i)
    (hne : g n ≠ venkatachalaF n) :
    venkatachalaF n < g n :=
  lt_of_le_of_ne (venkatachalaF_lex_le_of_distinct_sub hn hg_pos hg_inj hg_diff hprefix) hne.symm

/-! ### Section 5: `8`-State Fibonacci-Synchronized Automata and Initial Values -/

/-- The `8`-state Fibonacci-synchronized incomplete DFA `fp` computing `venkatachalaF` on
parallel most-significant-digit Zeckendorf representations. -/
@[expose] def venkatachalaFpDFA : PartialFinDFA (Bool × Bool) where
  stateCount := 8
  step q p := match q.val, p with
    | 0, (false, false) => some 0 | 0, (true, false) => some 1
    | 0, (false, true) => some 2 | 0, (true, true) => some 3
    | 1, (false, true) => some 4 | 2, (true, false) => some 5
    | 4, (true, false) => some 1 | 4, (false, false) => some 6
    | 5, (false, true) => some 2 | 5, (false, false) => some 7
    | 6, (true, false) => some 1 | 6, (true, true) => some 3 | 6, (false, false) => some 4
    | 7, (false, true) => some 2 | 7, (true, true) => some 3 | 7, (false, false) => some 5
    | _, _ => none
  start := 0
  accept q := decide (q.val ∈ ([0, 3, 6, 7] : List ℕ))
/-- The `8`-state Fibonacci-synchronized incomplete DFA `hp` computing `venkatachalaH` on
parallel most-significant-digit Zeckendorf representations. -/
@[expose] def venkatachalaHpDFA : PartialFinDFA (Bool × Bool) where
  stateCount := 8
  step q p := match q.val, p with
    | 0, (false, false) => some 0 | 0, (true, false) => some 1 | 0, (true, true) => some 2
    | 1, (false, true) => some 3 | 2, (false, false) => some 4
    | 3, (true, false) => some 1 | 3, (false, false) => some 5 | 4, (true, false) => some 2
    | 5, (true, false) => some 1 | 5, (true, true) => some 2
    | 5, (false, false) => some 6 | 5, (false, true) => some 7
    | 6, (true, false) => some 1 | 6, (true, true) => some 2 | 6, (false, false) => some 5
    | _, _ => none
  start := 0
  accept q := decide (q.val ∈ ([0, 2, 4, 5, 7] : List ℕ))

private lemma two_mem_zeckendorf_one : 2 ∈ (1 : ℕ).zeckendorf := by
  rw [show (1 : ℕ) = fib 2 from rfl, zeckendorf_fib (by decide)]; simp
private lemma getLast?_eq_some_two_of_two_mem {m : ℕ} (h2 : 2 ∈ m.zeckendorf) :
    m.zeckendorf.getLast? = some 2 := by
  have hl := isZeckendorfRep_zeckendorf m; revert h2 hl; generalize m.zeckendorf = l
  induction l with
  | nil => simp
  | cons a t ih =>
    intro h2 hl; have hgt := (List.pairwise_cons.mp hl.pairwise_gt).1
    rcases List.mem_cons.mp h2 with rfl | h2t
    · cases t with
      | nil => simp
      | cons b _ =>
        have := hl.of_cons.two_le_of_mem List.mem_cons_self; have := hgt b List.mem_cons_self; omega
    · cases t with | nil => simp at h2t | cons _ _ => simpa using ih h2t hl.of_cons
private lemma pos_of_two_mem_zeckendorf {m : ℕ} (h2 : 2 ∈ m.zeckendorf) : 1 ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp at h2
  · exact hm
private lemma two_notMem_fibSuccShift_zeckendorf (m : ℕ) : 2 ∉ (fibSuccShift m).zeckendorf :=
  mem_range_fibSuccShift_iff.mp ⟨m, rfl⟩
private lemma two_mem_fibSuccShift_add_one_zeckendorf {m : ℕ} (h2 : 2 ∉ m.zeckendorf) :
    2 ∈ (fibSuccShift m + 1).zeckendorf := by rw [zeckendorf_fibSuccShift_add_one h2]; simp
private lemma getLast?_fibSuccShift_odd_of_even {m : ℕ} (h : ∀ k ∈ m.zeckendorf.getLast?, Even k) :
    ∀ k ∈ (fibSuccShift m).zeckendorf.getLast?, Odd k := by
  intro k hk
  rw [zeckendorf_fibSuccShift, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hk
  rcases hk with ⟨k₀, hk₀, rfl⟩; have hev := h k₀ hk₀
  exact Nat.odd_iff.mpr (by rw [Nat.even_iff] at hev; omega)
private lemma getLast?_fibSuccShift_even_of_odd {m : ℕ} (h : ∀ k ∈ m.zeckendorf.getLast?, Odd k) :
    ∀ k ∈ (fibSuccShift m).zeckendorf.getLast?, Even k := by
  intro k hk
  rw [zeckendorf_fibSuccShift, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hk
  rcases hk with ⟨k₀, hk₀, rfl⟩; have hod := h k₀ hk₀
  exact Nat.even_iff.mpr (by rw [Nat.odd_iff] at hod; omega)
private lemma exists_mem_zeckendorf_getLast {n : ℕ} (hn : 1 ≤ n) :
    ∃ k₀ : ℕ, k₀ ∈ n.zeckendorf.getLast? := by
  refine Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr fun hemp ↦ ?_)
  have hs := sum_zeckendorf_fib n; rw [hemp] at hs; simp at hs; omega
private lemma two_notMem_pred_zeckendorf_iff_even {m : ℕ} :
    2 ∉ m.zeckendorf ↔ ∀ k ∈ (m + 1).zeckendorf.getLast?, Even k := by
  rw [← mem_range_fibSuccShift_iff, ← Beatty.mem_natSeq_goldenRatio_pos_iff (by omega)]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u + 1, Nat.succ_pos u, by rw [Beatty.natSeq_goldenRatio_succ]; omega⟩, ?_⟩
  rintro ⟨r, _, hrm⟩; rcases Nat.eq_zero_or_pos r with rfl | hr; · simp at hrm
  · obtain ⟨u, rfl⟩ := eq_add_one_of_one_le hr
    rw [Beatty.natSeq_goldenRatio_succ] at hrm; exact ⟨u, by omega⟩
private lemma two_mem_pred_zeckendorf_iff_odd {m : ℕ} :
    2 ∈ m.zeckendorf ↔ ∀ k ∈ (m + 1).zeckendorf.getLast?, Odd k := by
  obtain ⟨k₀, hk₀⟩ := exists_mem_zeckendorf_getLast (n := m + 1) (by omega)
  rw [Option.mem_def] at hk₀
  have h1 : (∀ k ∈ (m + 1).zeckendorf.getLast?, Even k) ↔ Even k₀ := by
    simp only [hk₀, Option.mem_some_iff, forall_eq']
  have h2 : (∀ k ∈ (m + 1).zeckendorf.getLast?, Odd k) ↔ Odd k₀ := by
    simp only [hk₀, Option.mem_some_iff, forall_eq']
  rw [h2, ← Nat.not_even_iff_odd, ← h1, ← two_notMem_pred_zeckendorf_iff_even, not_not]
private lemma venkatachalaH_eq_fibPredShift_of_even {n : ℕ} (hn : 1 ≤ n)
    (hev : ∀ k ∈ n.zeckendorf.getLast?, Even k) : venkatachalaH n = fibPredShift n := by
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hn
  rw [venkatachalaH_succ,
    fibPredShift_add_one_of_two_notMem (two_notMem_pred_zeckendorf_iff_even.mpr hev)]
private lemma venkatachalaH_eq_fibPredShift_add_one_of_odd {n : ℕ} (hn : 1 ≤ n)
    (hodd : ∀ k ∈ n.zeckendorf.getLast?, Odd k) : venkatachalaH n = fibPredShift n + 1 := by
  obtain ⟨m, rfl⟩ := eq_add_one_of_one_le hn
  rw [venkatachalaH_succ,
    fibPredShift_add_one_of_two_mem (two_mem_pred_zeckendorf_iff_odd.mpr hodd)]

private lemma venkatachalaFp_acc_six {n x : ℕ} (hn3 : 3 ≤ n) (h2n : 2 ∉ n.zeckendorf)
    (heven : ∀ k ∈ n.zeckendorf.getLast?, Even k) (hnx : n = fibSuccShift x) :
    x = venkatachalaF n := by
  rcases (Beatty.mem_natSeq_goldenRatio_pos_iff (by omega)).mpr heven with ⟨m, _, hmn⟩
  have hxm : x = m := by
    have h1 := congrArg fibPredShift hnx
    rw [fibPredShift_fibSuccShift, ← hmn, Beatty.fibPredShift_natSeq_goldenRatio] at h1
    exact h1.symm
  subst hxm; rcases Nat.eq_zero_or_pos x with rfl | hx; · simp at hnx; omega
  · obtain ⟨q, rfl⟩ := eq_add_one_of_one_le hx; rw [Beatty.natSeq_goldenRatio_succ] at hmn
    have h2q : 2 ∈ q.zeckendorf := by
      by_contra hnot2q; exact h2n (hmn ▸ two_mem_fibSuccShift_add_one_zeckendorf hnot2q)
    have hpos_fs : 1 ≤ fibSuccShift q :=
      le_trans (pos_of_two_mem_zeckendorf h2q) (le_fibSuccShift q)
    have hnot_range : fibSuccShift q ∉ Set.range (Beatty.natSeq Real.goldenRatio) := by
      rintro ⟨r, hr⟩
      have hev_fs := (Beatty.mem_natSeq_goldenRatio_pos_iff hpos_fs).mp
        ⟨r, pos_of_natSeq_goldenRatio_eq_pos hpos_fs hr, hr⟩
      have hlast3 : (fibSuccShift q).zeckendorf.getLast? = some 3 := by
        rw [zeckendorf_fibSuccShift, List.getLast?_map, getLast?_eq_some_two_of_two_mem h2q]; rfl
      exact absurd (hev_fs 3 hlast3) (by decide)
    rw [← hmn, venkatachalaF_eq_candF, candF_succ_of_notMem_range hnot_range,
      fibPredShift_fibSuccShift]
private lemma venkatachalaFp_acc_seven {n x : ℕ} (hn2 : 2 ≤ n)
    (hodd : ∀ k ∈ n.zeckendorf.getLast?, Odd k) (hxn : x = fibSuccShift n) :
    x = venkatachalaF n := by
  obtain ⟨r, rfl⟩ := eq_add_one_of_one_le (by omega : 1 ≤ n)
  have h2r : 2 ∈ r.zeckendorf := two_mem_pred_zeckendorf_iff_odd.mpr hodd
  have hL : r ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 := by
    rw [Beatty.mem_natSeq_goldenRatio_pos_iff (pos_of_two_mem_zeckendorf h2r),
      getLast?_eq_some_two_of_two_mem h2r]
    rintro _ ⟨rfl⟩; exact ⟨1, rfl⟩
  rcases hL with ⟨m, _, hm⟩
  rw [hxn, venkatachalaF_eq_candF, candF_succ_of_mem_range ⟨m, hm⟩,
    fibSuccShift_add_one_of_two_mem h2r]

private def fpInv (q : Fin 8) (n x : ℕ) : Prop :=
  match q.val with
  | 0 => n = 0 ∧ x = 0 | 1 => 2 ∈ n.zeckendorf ∧ 2 ∉ x.zeckendorf ∧ n = fibSuccShift x + 1
  | 2 => 2 ∉ n.zeckendorf ∧ 2 ∈ x.zeckendorf ∧ x = fibSuccShift n + 1
  | 3 => 2 ∈ n.zeckendorf ∧ 2 ∈ x.zeckendorf ∧ x = venkatachalaF n
  | 4 => 2 ≤ n ∧ 2 ∉ n.zeckendorf ∧ (∀ k ∈ n.zeckendorf.getLast?, Odd k) ∧ n = fibSuccShift x
  | 5 => 1 ≤ n ∧ 2 ∉ x.zeckendorf ∧ (∀ k ∈ n.zeckendorf.getLast?, Even k) ∧ x = fibSuccShift n
  | 6 => 3 ≤ n ∧ 2 ∉ n.zeckendorf ∧ 2 ∉ x.zeckendorf ∧
      (∀ k ∈ n.zeckendorf.getLast?, Even k) ∧ n = fibSuccShift x
  | _ => 2 ≤ n ∧ 2 ∉ n.zeckendorf ∧ 2 ∉ x.zeckendorf ∧
      (∀ k ∈ n.zeckendorf.getLast?, Odd k) ∧ x = fibSuccShift n
private lemma fp_step_to_one {n x : ℕ} (h2n : 2 ∉ n.zeckendorf) (hnx : n = fibSuccShift x) :
    fpInv ⟨1, by decide⟩ (fibSuccShift n + 1) (fibSuccShift x) :=
  ⟨two_mem_fibSuccShift_add_one_zeckendorf h2n, two_notMem_fibSuccShift_zeckendorf x, by rw [← hnx]⟩
private lemma fp_step_to_two {n x : ℕ} (h2x : 2 ∉ x.zeckendorf) (hxn : x = fibSuccShift n) :
    fpInv ⟨2, by decide⟩ (fibSuccShift n) (fibSuccShift x + 1) :=
  ⟨two_notMem_fibSuccShift_zeckendorf n, two_mem_fibSuccShift_add_one_zeckendorf h2x, by rw [← hxn]⟩

/-- `venkatachalaFpDFA` computes `venkatachalaF` in synchronized Zeckendorf numeration. -/
theorem computesZeckendorfFun_venkatachalaFpDFA :
    venkatachalaFpDFA.ComputesZeckendorfFun venkatachalaF := by
  let cert : List (Bool × List (Fin venkatachalaFpDFA.stateCount)) :=
    [(false, [⟨0, by decide⟩, ⟨2, by decide⟩]),
     (true, [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]),
     (false, [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩]),
     (false, [⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩])]
  refine PartialFinDFA.computesZeckendorfFun_of_cert_of_invariant (cert := cert) (by decide)
    fpInv ⟨rfl, rfl⟩ ?_ ?_
  · intro q a b q' n x hinv hstep _ _
    fin_cases q <;> cases a <;> cases b <;> simp only [venkatachalaFpDFA] at hstep
    all_goals cases hstep
    all_goals dsimp only [fpInv, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
    · rcases hinv with ⟨rfl, rfl⟩; simp
    · rcases hinv with ⟨rfl, rfl⟩; simpa using two_mem_zeckendorf_one
    · rcases hinv with ⟨rfl, rfl⟩; simpa using two_mem_zeckendorf_one
    · rcases hinv with ⟨rfl, rfl⟩; simpa using two_mem_zeckendorf_one
    · rcases hinv with ⟨h2n, _, hnx⟩
      have hfs1 : fibSuccShift 1 = 2 := fibSuccShift_fib (k := 2) (by decide)
      have hlast : (fibSuccShift n).zeckendorf.getLast? = some 3 := by
        rw [zeckendorf_fibSuccShift, List.getLast?_map, getLast?_eq_some_two_of_two_mem h2n]; rfl
      refine ⟨hfs1 ▸ fibSuccShift_strictMono.monotone (pos_of_two_mem_zeckendorf h2n),
        two_notMem_fibSuccShift_zeckendorf n, ?_, congrArg fibSuccShift hnx⟩
      rw [hlast]; rintro _ ⟨rfl⟩; exact ⟨1, rfl⟩
    · rcases hinv with ⟨h2n, _, hxn⟩
      have hlast : (fibSuccShift n + 1).zeckendorf.getLast? = some 2 := by
        rw [zeckendorf_fibSuccShift_add_one h2n, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
      refine ⟨by omega, two_notMem_fibSuccShift_zeckendorf x, ?_, congrArg fibSuccShift hxn⟩
      rw [hlast]; rintro _ ⟨rfl⟩; exact ⟨1, rfl⟩
    · rcases hinv with ⟨hn2, _, hodd, hnx⟩
      have hfs2 : fibSuccShift 2 = 3 := fibSuccShift_fib (k := 3) (by decide)
      exact ⟨hfs2 ▸ fibSuccShift_strictMono.monotone hn2, two_notMem_fibSuccShift_zeckendorf n,
        two_notMem_fibSuccShift_zeckendorf x, getLast?_fibSuccShift_even_of_odd hodd,
        congrArg fibSuccShift hnx⟩
    · rcases hinv with ⟨_, h2n, _, hnx⟩; exact fp_step_to_one h2n hnx
    · rcases hinv with ⟨hn1, _, heven, hxn⟩
      have hfs1 : fibSuccShift 1 = 2 := fibSuccShift_fib (k := 2) (by decide)
      exact ⟨hfs1 ▸ fibSuccShift_strictMono.monotone hn1, two_notMem_fibSuccShift_zeckendorf n,
        two_notMem_fibSuccShift_zeckendorf x, getLast?_fibSuccShift_odd_of_even heven,
        congrArg fibSuccShift hxn⟩
    · rcases hinv with ⟨_, h2x, _, hxn⟩; exact fp_step_to_two h2x hxn
    · rcases hinv with ⟨hn3, _, _, heven, hnx⟩
      exact ⟨le_trans (by omega) (le_fibSuccShift n), two_notMem_fibSuccShift_zeckendorf n,
        getLast?_fibSuccShift_odd_of_even heven, congrArg fibSuccShift hnx⟩
    · rcases hinv with ⟨_, h2n, _, _, hnx⟩; exact fp_step_to_one h2n hnx
    · rcases hinv with ⟨hn3, h2n, h2x, heven, hnx⟩
      have hpos_fs : 1 ≤ fibSuccShift n := le_trans (by omega) (le_fibSuccShift n)
      have hnot_range : fibSuccShift n ∉ Set.range (Beatty.natSeq Real.goldenRatio) := by
        rintro ⟨r, hr⟩
        have hev_fs := (Beatty.mem_natSeq_goldenRatio_pos_iff hpos_fs).mp
          ⟨r, pos_of_natSeq_goldenRatio_eq_pos hpos_fs hr, hr⟩
        obtain ⟨k₀, hk₀⟩ := exists_mem_zeckendorf_getLast hpos_fs
        exact (Nat.not_odd_iff_even.mpr (hev_fs k₀ hk₀))
          (getLast?_fibSuccShift_odd_of_even heven k₀ hk₀)
      refine ⟨two_mem_fibSuccShift_add_one_zeckendorf h2n,
        two_mem_fibSuccShift_add_one_zeckendorf h2x, ?_⟩
      rw [← hnx, venkatachalaF_eq_candF, candF_succ_of_notMem_range hnot_range,
        fibPredShift_fibSuccShift]
    · rcases hinv with ⟨hn2, _, _, hodd, hxn⟩
      exact ⟨le_trans (by omega) (le_fibSuccShift n), two_notMem_fibSuccShift_zeckendorf x,
        getLast?_fibSuccShift_even_of_odd hodd, congrArg fibSuccShift hxn⟩
    · rcases hinv with ⟨_, _, h2x, _, hxn⟩; exact fp_step_to_two h2x hxn
    · rcases hinv with ⟨hn2, h2n, h2x, hodd, hxn⟩
      have hpos_fs : 1 ≤ fibSuccShift n := le_trans (by omega) (le_fibSuccShift n)
      rcases (Beatty.mem_natSeq_goldenRatio_pos_iff hpos_fs).mpr
        (getLast?_fibSuccShift_even_of_odd hodd) with ⟨r, _, hr⟩
      refine ⟨two_mem_fibSuccShift_add_one_zeckendorf h2n,
        two_mem_fibSuccShift_add_one_zeckendorf h2x, ?_⟩
      rw [hxn, venkatachalaF_eq_candF, candF_succ_of_mem_range ⟨r, hr⟩]
  · intro q n x hacc hinv
    fin_cases q <;> simp only [venkatachalaFpDFA] at hacc
    all_goals cases hacc
    · rcases hinv with ⟨rfl, rfl⟩; simp
    · exact hinv.2.2
    · exact venkatachalaFp_acc_six hinv.1 hinv.2.1 hinv.2.2.2.1 hinv.2.2.2.2
    · exact venkatachalaFp_acc_seven hinv.1 hinv.2.2.2.1 hinv.2.2.2.2

private lemma two_notMem_of_getLast?_ge_three {n : ℕ}
    (h : ∀ k ∈ n.zeckendorf.getLast?, 3 ≤ k) : 2 ∉ n.zeckendorf := fun h2 ↦ by
  have := h 2 (getLast?_eq_some_two_of_two_mem h2); omega
private lemma pos_of_getLast?_eq_some {n k : ℕ} (h : n.zeckendorf.getLast? = some k) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp at h
  · exact hn
private def hpInv (q : Fin 8) (n x : ℕ) : Prop :=
  match q.val with
  | 0 => n = 0 ∧ x = 0 | 1 => 2 ∈ n.zeckendorf ∧ x + 1 = fibPredShift n
  | 2 => 2 ∈ n.zeckendorf ∧ x = fibPredShift n
  | 3 => n.zeckendorf.getLast? = some 3 ∧ x = fibPredShift n
  | 4 => n.zeckendorf.getLast? = some 3 ∧ x = fibPredShift n + 1
  | 5 => 0 < n ∧ (∀ k ∈ n.zeckendorf.getLast?, 4 ≤ k ∧ Even k) ∧ x = fibPredShift n
  | 6 => 0 < n ∧ (∀ k ∈ n.zeckendorf.getLast?, 5 ≤ k ∧ Odd k) ∧ x = fibPredShift n
  | _ => 0 < n ∧ (∀ k ∈ n.zeckendorf.getLast?, 5 ≤ k ∧ Odd k) ∧ x = fibPredShift n + 1
private lemma hp_step_to_one {n : ℕ} (h3 : ∀ k ∈ n.zeckendorf.getLast?, 3 ≤ k) :
    hpInv ⟨1, by decide⟩ (fibSuccShift n + 1) (fibSuccShift (fibPredShift n)) := by
  have h2n := two_notMem_of_getLast?_ge_three h3
  exact ⟨two_mem_fibSuccShift_add_one_zeckendorf h2n,
    by rw [fibSuccShift_fibPredShift_of_two_notMem h2n, fibPredShift_fibSuccShift_add_one]⟩
private lemma hp_step_to_two {n : ℕ} (h3 : ∀ k ∈ n.zeckendorf.getLast?, 3 ≤ k) :
    hpInv ⟨2, by decide⟩ (fibSuccShift n + 1) (fibSuccShift (fibPredShift n) + 1) := by
  have h2n := two_notMem_of_getLast?_ge_three h3
  exact ⟨two_mem_fibSuccShift_add_one_zeckendorf h2n,
    by rw [fibSuccShift_fibPredShift_of_two_notMem h2n, fibPredShift_fibSuccShift_add_one]⟩
private lemma hp_shift_four_even {n : ℕ} (hlast : ∀ k ∈ n.zeckendorf.getLast?, 4 ≤ k ∧ Even k) :
    (∀ k ∈ (fibSuccShift n).zeckendorf.getLast?, 5 ≤ k ∧ Odd k) ∧
      fibSuccShift (fibPredShift n) = fibPredShift (fibSuccShift n) := by
  have h2n := two_notMem_of_getLast?_ge_three fun k hk ↦ by have := (hlast k hk).1; omega
  refine ⟨fun k hk ↦ ?_,
    by rw [fibSuccShift_fibPredShift_of_two_notMem h2n, fibPredShift_fibSuccShift]⟩
  rw [zeckendorf_fibSuccShift, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hk
  rcases hk with ⟨k₀, hk₀, rfl⟩; rcases hlast k₀ hk₀ with ⟨hk4, hev⟩
  exact ⟨by omega, Nat.odd_iff.mpr (by rw [Nat.even_iff] at hev; omega)⟩

/-- `venkatachalaHpDFA` computes `venkatachalaH` in synchronized Zeckendorf numeration. -/
theorem computesZeckendorfFun_venkatachalaHpDFA :
    venkatachalaHpDFA.ComputesZeckendorfFun venkatachalaH := by
  let cert : List (Bool × List (Fin venkatachalaHpDFA.stateCount)) :=
    [(false, [⟨0, by decide⟩]), (true, [⟨1, by decide⟩, ⟨2, by decide⟩]),
     (false, [⟨3, by decide⟩, ⟨4, by decide⟩]), (false, [⟨5, by decide⟩]),
     (false, [⟨6, by decide⟩, ⟨7, by decide⟩])]
  refine PartialFinDFA.computesZeckendorfFun_of_cert_of_invariant (cert := cert) (by decide)
    hpInv ⟨rfl, rfl⟩ ?_ ?_
  · intro q a b q' n x hinv hstep _ hb
    fin_cases q <;> cases a <;> cases b <;> simp only [venkatachalaHpDFA] at hstep
    all_goals cases hstep
    all_goals dsimp only [hpInv, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
    · rcases hinv with ⟨rfl, rfl⟩; simp
    · rcases hinv with ⟨rfl, rfl⟩; simpa using two_mem_zeckendorf_one
    · rcases hinv with ⟨rfl, rfl⟩; simpa using two_mem_zeckendorf_one
    · rcases hinv with ⟨h2n, hxn⟩
      have hs1 := fibSuccShift_add_one_of_two_notMem (hb rfl)
      have hs2 := hxn ▸ fibSuccShift_fibPredShift_of_two_mem h2n
      have hlast : (fibSuccShift n).zeckendorf.getLast? = some 3 := by
        rw [zeckendorf_fibSuccShift, List.getLast?_map, getLast?_eq_some_two_of_two_mem h2n]; rfl
      exact ⟨hlast, by rw [fibPredShift_fibSuccShift]; omega⟩
    · rcases hinv with ⟨h2n, rfl⟩
      have hlast : (fibSuccShift n).zeckendorf.getLast? = some 3 := by
        rw [zeckendorf_fibSuccShift, List.getLast?_map, getLast?_eq_some_two_of_two_mem h2n]; rfl
      exact ⟨hlast, by rw [fibSuccShift_fibPredShift_of_two_mem h2n, fibPredShift_fibSuccShift]⟩
    · rcases hinv with ⟨hlast, rfl⟩
      have h2n := two_notMem_of_getLast?_ge_three (by rw [hlast]; simp)
      refine ⟨lt_of_lt_of_le (pos_of_getLast?_eq_some hlast) (le_fibSuccShift n), ?_,
        by rw [fibSuccShift_fibPredShift_of_two_notMem h2n, fibPredShift_fibSuccShift]⟩
      simp only [zeckendorf_fibSuccShift, List.getLast?_map, hlast, Option.map_some,
        Option.mem_some_iff]
      rintro _ rfl; exact ⟨by decide, ⟨2, rfl⟩⟩
    · rcases hinv with ⟨hlast, rfl⟩; exact hp_step_to_one (by rw [hlast]; simp)
    · rcases hinv with ⟨hlast, rfl⟩
      have h2n := two_notMem_of_getLast?_ge_three (by rw [hlast]; simp)
      have hfs_fp := fibSuccShift_fibPredShift_of_two_notMem h2n
      have h2fp : 2 ∈ (fibPredShift n).zeckendorf := by
        have hl' : (fibSuccShift (fibPredShift n)).zeckendorf.getLast? = some 3 :=
          hfs_fp.symm ▸ hlast
        rw [zeckendorf_fibSuccShift, List.getLast?_map, Option.map_eq_some_iff] at hl'
        rcases hl' with ⟨k₀, hk₀, hk3⟩
        exact (show k₀ = 2 by omega) ▸ List.mem_of_getLast? hk₀
      exact ⟨two_mem_fibSuccShift_add_one_zeckendorf h2n,
        by rw [fibSuccShift_add_one_of_two_mem h2fp, hfs_fp, fibPredShift_fibSuccShift_add_one]⟩
    · rcases hinv with ⟨hn0, hlast, rfl⟩
      exact ⟨lt_of_lt_of_le hn0 (le_fibSuccShift n), (hp_shift_four_even hlast).1,
        (hp_shift_four_even hlast).2⟩
    · rcases hinv with ⟨hn0, hlast, rfl⟩
      exact ⟨lt_of_lt_of_le hn0 (le_fibSuccShift n), (hp_shift_four_even hlast).1,
        congrArg (· + 1) (hp_shift_four_even hlast).2⟩
    · rcases hinv with ⟨_, hlast, rfl⟩
      exact hp_step_to_one fun k hk ↦ by have := (hlast k hk).1; omega
    · rcases hinv with ⟨_, hlast, rfl⟩
      exact hp_step_to_two fun k hk ↦ by have := (hlast k hk).1; omega
    · rcases hinv with ⟨hn0, hlast, rfl⟩
      have h2n := two_notMem_of_getLast?_ge_three fun k hk ↦ by have := (hlast k hk).1; omega
      refine ⟨lt_of_lt_of_le hn0 (le_fibSuccShift n), ?_,
        by rw [fibSuccShift_fibPredShift_of_two_notMem h2n, fibPredShift_fibSuccShift]⟩
      intro k hk
      rw [zeckendorf_fibSuccShift, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hk
      rcases hk with ⟨k₀, hk₀, rfl⟩; rcases hlast k₀ hk₀ with ⟨hk5, hod⟩
      exact ⟨by omega, Nat.even_iff.mpr (by rw [Nat.odd_iff] at hod; omega)⟩
    · rcases hinv with ⟨_, hlast, rfl⟩
      exact hp_step_to_one fun k hk ↦ by have := (hlast k hk).1; omega
    · rcases hinv with ⟨_, hlast, rfl⟩
      exact hp_step_to_two fun k hk ↦ by have := (hlast k hk).1; omega
  · intro q n x hacc hinv
    fin_cases q <;> simp only [venkatachalaHpDFA] at hacc
    all_goals cases hacc
    · rcases hinv with ⟨rfl, rfl⟩; simp
    · rcases hinv with ⟨h2n, rfl⟩
      refine (venkatachalaH_eq_fibPredShift_of_even (pos_of_two_mem_zeckendorf h2n) ?_).symm
      rw [getLast?_eq_some_two_of_two_mem h2n]; rintro _ ⟨rfl⟩; exact ⟨1, rfl⟩
    · rcases hinv with ⟨hlast, rfl⟩
      refine (venkatachalaH_eq_fibPredShift_add_one_of_odd (pos_of_getLast?_eq_some hlast) ?_).symm
      rw [hlast]; rintro _ ⟨rfl⟩; exact ⟨1, rfl⟩
    · rcases hinv with ⟨hn0, hlast, rfl⟩
      exact (venkatachalaH_eq_fibPredShift_of_even hn0 fun k hk ↦ (hlast k hk).2).symm
    · rcases hinv with ⟨hn0, hlast, rfl⟩
      exact (venkatachalaH_eq_fibPredShift_add_one_of_odd hn0 fun k hk ↦ (hlast k hk).2).symm

private def fibBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, n =>
    if fib (k + 2) ≤ n then true :: fibBits k (n - fib (k + 2)) else false :: fibBits k n
private lemma map_range_eq_of_computesZeckendorfFun {M : PartialFinDFA (Bool × Bool)} {g : ℕ → ℕ}
    (hM : M.ComputesZeckendorfFun g) (h0 : M.step M.start (false, false) = some M.start)
    (m : ℕ) (vals : List ℕ) (hlen_v : vals.length = m)
    (hall : ((List.zip (List.range m) vals).all fun q ↦
      let u := fibBits 7 q.1; let v := fibBits 7 q.2
      (u.length == v.length) && (u.fibEval == q.1) && (v.fibEval == q.2) &&
        decide u.IsZeckendorfWord && decide v.IsZeckendorfWord &&
        M.evalBool (List.zip u v)) = true) :
    (List.range m).map g = vals := by
  have hfst : ((List.zip (List.range m) vals).map Prod.fst) = List.range m :=
    List.map_fst_zip (by simp [hlen_v])
  have hsnd : ((List.zip (List.range m) vals).map Prod.snd) = vals :=
    List.map_snd_zip (by simp [hlen_v])
  conv_lhs => rw [← hfst, List.map_map]
  conv_rhs => rw [← hsnd]
  refine List.map_congr_left fun q hq ↦ ?_
  have hq' := List.all_eq_true.mp hall q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rcases hq' with ⟨⟨⟨⟨⟨hlen, hfe1⟩, hfe2⟩, hu⟩, hv⟩, heval⟩
  obtain ⟨k, hzip⟩ := exists_replicate_append_zeckendorfPairWord hlen hu hv
  dsimp only [Function.comp_apply]; rw [← hfe1, ← hfe2]
  refine ((hM.acceptsZeckendorfPair_iff _ _).mp ?_).symm
  rw [PartialFinDFA.acceptsZeckendorfPair_iff,
    ← PartialFinDFA.evalBool_replicate_append_of_step_start h0 k, ← hzip]
  exact heval

/-- Verification of the initial twenty values of `venkatachalaF` (`0 ≤ n ≤ 19`). -/
theorem map_range_venkatachalaF :
    (List.range 20).map venkatachalaF =
      [0, 1, 3, 2, 6, 8, 4, 11, 5, 14, 16, 7, 19, 21, 9, 24, 10, 27, 29, 12] :=
  map_range_eq_of_computesZeckendorfFun computesZeckendorfFun_venkatachalaFpDFA rfl 20
    [0, 1, 3, 2, 6, 8, 4, 11, 5, 14, 16, 7, 19, 21, 9, 24, 10, 27, 29, 12] rfl (by decide)
/-- Verification of the initial twenty values of `venkatachalaH` (`0 ≤ n ≤ 19`). -/
theorem map_range_venkatachalaH :
    (List.range 20).map venkatachalaH =
      [0, 1, 2, 2, 3, 4, 4, 5, 5, 6, 7, 7, 8, 9, 9, 10, 10, 11, 12, 12] :=
  map_range_eq_of_computesZeckendorfFun computesZeckendorfFun_venkatachalaHpDFA rfl 20
    [0, 1, 2, 2, 3, 4, 4, 5, 5, 6, 7, 7, 8, 9, 9, 10, 10, 11, 12, 12] rfl (by decide)

/-- Counterexample at `n = 1` to the transposed expression
`(n + 1) * venkatachalaF (n + 1) - n * venkatachalaF n - venkatachalaH (n + 1)`:
`2 * venkatachalaF 2 - 1 * venkatachalaF 1 - venkatachalaH 2 = 2 * 3 - 1 - 2 = 3 ≠ 0`. -/
theorem two_mul_venkatachalaF_sub_counterexample :
    ((1 + 1 : ℕ) : ℤ) * (venkatachalaF (1 + 1) : ℤ) - (1 : ℤ) * (venkatachalaF 1 : ℤ) -
      (venkatachalaH (1 + 1) : ℤ) ≠ 0 := by
  have hf2 : venkatachalaF 2 = 3 := by
    have h := congrArg (fun l ↦ l[2]?) map_range_venkatachalaF
    simpa using h
  have hh2 : venkatachalaH 2 = 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, venkatachalaH_succ, fibPredShift_one]
  rw [show 1 + 1 = 2 from rfl, hf2, venkatachalaF_one, hh2]
  decide

end Papers.arxiv_2308_06544
