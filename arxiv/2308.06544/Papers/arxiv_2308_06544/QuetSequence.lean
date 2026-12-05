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

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Quet's Sequence, Parameterized Greedy Family, and Hofstadter's Married Function

Formalization of Sections 6.2 and 6.3 (`venkat2.tex`, lines 649–788) of Jeffrey Shallit,
*Proving properties of some greedily-defined integer recurrences via automata theory*
(`arXiv:2308.06544`), proved under standard Lean axioms (companion module `QuetAutomata` verifies
the `17`-state and `29`-state Fibonacci automata `quetBDFA` and `quetADFA` from Figures 7 and 6):

1. **Quet's greedy sequence `quetA` (`OEIS A125147`, shifted) and mean sequence `quetB`**:
   genuine `Nat.find` construction, prefix-mean `quetB`, and line 742 telescoping difference law.
2. **Parameterized family `paramGreedySeq k n` (`-1 ≤ k`) and Tables 4–5**: specializations to
`quetA`, `venkatachalaF`, and `azZ`, verified computable
   mirror `paramGreedySeqComp`, all six rows of Table 4 (`\label{tab6}`, `0 ≤ n ≤ 18`), Table 5
   (`\label{tab7}`, `0 ≤ n ≤ 18`), and errata counterexamples.
3. **Closed forms, Theorem 8, and Theorem 9**: pure Zeckendorf closed forms for `quetB` and
   `quetA`, bijectivity of `quetA` (`quetA_bijective`, `quetAPerm` — Theorem 8), and
   `quetB n = hofstadterA (n - 2) + 2` for `2 ≤ n` (Theorem 9).

## Main declarations

* `exists_quetA_step`, `quetA`, `quetA_zero`, `quetA_one`, `quetA_ne_of_lt`, `dvd_sum_quetA`,
  `quetA_min`, `quetA_eq_iff`, `quetB`, `quetB_def`, `quetB_zero`, `quetB_one`, `quetB_of_two_le`,
  `mul_quetB_succ_succ`, `quetA_add_three_eq_sub`, `quetA_add_three_intCast_eq_sub`.
* `paramGreedySeq`, `paramGreedySeq_base`, `paramGreedySeq_ne_of_lt`, `dvd_sum_paramGreedySeq`,
  `paramGreedySeq_neg_one_eq_quetA`, `paramGreedySeq_zero_eq_venkatachalaF`,
  `paramGreedySeq_one_eq_azZ`, `paramGreedySeqComp`, `paramGreedySeqComp_eq`,
  `paramGreedySeq_table6_neg_one`–`_four`, `paramGreedySeq_literal_modulus_counterexample`,
  `quetB_literal_sum_counterexample`.
* `quetB_eq_hofstadterA_sub_two_add_two`, `quetB_eq_zeckendorf_ite`, `quetA_eq_zeckendorf_ite`,
  `quetA_eq_fibSuccShift_sub_one_of_zeckendorf`, `quetA_bijective`, `quetA_injective`,
  `quetA_surjective`, `quetAPerm`, `quetAPerm_apply`, `quetB_table7_values`.

## Source correspondence

* `venkat2.tex` (`arXiv:2308.06544`), Sections 6.2–6.3:
  * Parameterized family & Table 4 (`\label{tab6}`, lines 651–678): `paramGreedySeq`,
    `paramGreedySeq_base`, `dvd_sum_paramGreedySeq`, `paramGreedySeq_neg_one_eq_quetA`,
    `paramGreedySeq_zero_eq_venkatachalaF`, `paramGreedySeq_one_eq_azZ`,
    `paramGreedySeq_table6_neg_one`–`_four`.
  * Quet's sequence, `B_{-1}`, Table 5 (`\label{tab7}`, lines 680–709), line 742 identity:
    `quetA`, `quetB`, `mul_quetB_succ_succ`, `quetA_add_three_eq_sub`,
    `quetA_add_three_intCast_eq_sub`, `quetB_table7_values`.
  * Theorem 8 (lines 685–687): `quetA_bijective`, `quetA_injective`, `quetA_surjective`,
    `quetAPerm`, `quetAPerm_apply`.
  * Theorem 9 (Section 6.3, lines 777–779): `quetB_eq_hofstadterA_sub_two_add_two`.

## Formalization Notes

* Section 6.2, line 657 (`venkat2.tex`, `arXiv:2308.06544`): `\sum_{k+1 \le i \le n+1} A_k(n)
  \equiv 0 \pmod{n+k}` has typo `A_k(n)` for `A_k(i)` and modulus `m + k = n + 1 + k` at index
  `m = n + 1` (with `A_{-1}(0) = 0, A_{-1}(1) = 1` and modulus `m - 1` for `m ≥ 2`); under literal
  modulus `n + k` at `k = 0, n = 1`, the greedy value is `2 ≠ 3 = venkatachalaF 2`
  (`paramGreedySeq_literal_modulus_counterexample`).
* Section 6.2, line 693 (`\eqref{quetb}`, `venkat2.tex`, `arXiv:2308.06544`): the sum upper limit
  reads `0 \le i \le n` instead of `0 \le i \le n + 1`, whereas Table 5 (`\label{tab7}`,
  `B_{-1}(2) = 3`) and line 742 sum through `n + 1` (`quetB_literal_sum_counterexample`).
-/

public section

namespace Papers.arxiv_2308_06544

open Nat

/-! ### Section 6.2: Genuine greedy definitions of `quetA` and `quetB` -/

private lemma sum_Icc_zero_succ (g : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 0 (n + 1), g i = (∑ i ∈ Finset.Icc 0 n, g i) + g (n + 1) :=
  Finset.sum_Icc_succ_top (Nat.zero_le (n + 1)) g
private lemma sum_fin_eq_sum_Icc_zero (g : ℕ → ℕ) (m : ℕ) :
    (∑ i : Fin (m + 1), g i.val) = ∑ k ∈ Finset.Icc 0 m, g k :=
  Finset.sum_bij (fun i _ ↦ i.val)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_of_lt_succ i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Existence of a valid greedy extension at step `n + 2` for Quet's recurrence. -/
theorem exists_quetA_step (n : ℕ) (prev : Fin (n + 2) → ℕ) :
    ∃ x : ℕ, (∀ i : Fin (n + 2), x ≠ prev i) ∧
      (n + 1) ∣ ((∑ i : Fin (n + 2), prev i) + x) := by
  let S := ∑ i : Fin (n + 2), prev i
  have hms : 2 * S + 1 ≤ (n + 1) * (2 * S + 1) :=
    Nat.le_mul_of_pos_left (2 * S + 1) (Nat.succ_pos n)
  refine ⟨(n + 1) * (2 * S + 1) - S, fun i _ ↦ ?_, ⟨2 * S + 1, by omega⟩⟩
  have := Finset.single_le_sum (f := prev) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega

/-- Quet's greedy sequence `A_{-1}(n)` (`OEIS A125147`, shifted): `quetA 0 = 0`, `quetA 1 = 1`,
and for `n + 2`, `quetA (n + 2)` is the least natural number `x` avoiding
`quetA 0, ..., quetA (n + 1)` such that `n + 1` divides `(∑_{0 ≤ i ≤ n + 1} quetA i) + x`. -/
noncomputable def quetA : ℕ → ℕ
  | 0 => 0 | 1 => 1 | n + 2 => Nat.find (exists_quetA_step n fun i ↦ quetA i.val)

/-- Base value `quetA 0 = 0`. -/
@[simp, grind =] theorem quetA_zero : quetA 0 = 0 := by rw [quetA]
/-- Base value `quetA 1 = 1`. -/
@[simp, grind =] theorem quetA_one : quetA 1 = 1 := by rw [quetA]
private lemma quetA_add_two_spec (n : ℕ) :
    (∀ i : Fin (n + 2), quetA (n + 2) ≠ quetA i.val) ∧
      (n + 1) ∣ ((∑ k ∈ Finset.Icc 0 (n + 1), quetA k) + quetA (n + 2)) := by
  have hs := Nat.find_spec (exists_quetA_step n fun j ↦ quetA j.val)
  rw [← quetA] at hs; rwa [sum_fin_eq_sum_Icc_zero] at hs
/-- Every term `quetA n` avoids all earlier values `quetA i` (`i < n`). -/
theorem quetA_ne_of_lt {i n : ℕ} (hi : i < n) : quetA n ≠ quetA i := match n with
  | 0 => by omega
  | 1 => by obtain rfl : i = 0 := by omega
            simp
  | m + 2 => (quetA_add_two_spec m).1 ⟨i, hi⟩
/-- For every `1 ≤ n`, `n` divides `∑ i ∈ Finset.Icc 0 (n + 1), quetA i`. -/
theorem dvd_sum_quetA {n : ℕ} (hn : 1 ≤ n) : n ∣ ∑ i ∈ Finset.Icc 0 (n + 1), quetA i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 1 + 1 = m + 2 by omega, sum_Icc_zero_succ]; exact (quetA_add_two_spec m).2
/-- Greedy minimality of `quetA n` (`2 ≤ n`) among distinct divisible extensions. -/
theorem quetA_min {n x : ℕ} (hn : 2 ≤ n) (hdistinct : ∀ i < n, x ≠ quetA i)
    (hdvd : (n - 1) ∣ ((∑ i ∈ Finset.Icc 0 (n - 1), quetA i) + x)) : quetA n ≤ x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [quetA]
  refine Nat.find_min' (exists_quetA_step m fun j ↦ quetA j.val)
    ⟨fun j ↦ hdistinct j.val j.isLt, ?_⟩
  rw [sum_fin_eq_sum_Icc_zero]; simpa [show m + 2 - 1 = m + 1 by omega] using hdvd
/-- Exact greedy characterization of `quetA n = x` for `2 ≤ n`. -/
theorem quetA_eq_iff {n x : ℕ} (hn : 2 ≤ n) :
    quetA n = x ↔ (∀ i < n, x ≠ quetA i) ∧
      (n - 1) ∣ ((∑ i ∈ Finset.Icc 0 (n - 1), quetA i) + x) ∧
      ∀ y < x, (∃ i < n, y = quetA i) ∨
        ¬ (n - 1) ∣ ((∑ i ∈ Finset.Icc 0 (n - 1), quetA i) + y) := by
  have hsum_fn : (∑ i ∈ Finset.Icc 0 (n - 1), quetA i) + quetA n =
      ∑ i ∈ Finset.Icc 0 n, quetA i := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa [show m + 2 - 1 = m + 1 by omega] using (sum_Icc_zero_succ quetA (m + 1)).symm
  have hdvd_self : (n - 1) ∣ ∑ i ∈ Finset.Icc 0 n, quetA i := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa [show m + 2 - 1 = m + 1 by omega] using dvd_sum_quetA (show 1 ≤ m + 1 by omega)
  refine ⟨?_, fun ⟨hdist, hdvd, hmin⟩ ↦ le_antisymm (quetA_min hn hdist hdvd) ?_⟩
  · rintro rfl; refine ⟨fun _ hi ↦ quetA_ne_of_lt hi, hsum_fn.symm ▸ hdvd_self, fun y hy ↦ ?_⟩
    by_contra h; push Not at h; have := quetA_min hn h.1 h.2; omega
  · by_contra hlt; push Not at hlt
    exact (hmin (quetA n) hlt).elim (fun ⟨_, hi, heq⟩ ↦ quetA_ne_of_lt hi heq)
      fun hndvd ↦ hndvd (hsum_fn.symm ▸ hdvd_self)

/-- Associated prefix-mean sequence `B_{-1}(n)` for Quet's sequence: `quetB 0 = 0`, `quetB 1 = 1`,
and `quetB n = (∑_{0 ≤ i ≤ n} quetA i) / (n - 1)` for `2 ≤ n`. -/
noncomputable def quetB (n : ℕ) : ℕ :=
  if n < 2 then n else (∑ i ∈ Finset.Icc 0 n, quetA i) / (n - 1)
/-- Definitional unfolding of `quetB`. -/
theorem quetB_def (n : ℕ) :
    quetB n = if n < 2 then n else (∑ i ∈ Finset.Icc 0 n, quetA i) / (n - 1) := by rw [quetB]
/-- Base value `quetB 0 = 0`. -/
@[simp, grind =] theorem quetB_zero : quetB 0 = 0 := by simp [quetB_def]
/-- Base value `quetB 1 = 1`. -/
@[simp, grind =] theorem quetB_one : quetB 1 = 1 := by simp [quetB_def]
/-- Quotient formula for `quetB n` when `2 ≤ n`. -/
theorem quetB_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    quetB n = (∑ i ∈ Finset.Icc 0 n, quetA i) / (n - 1) := by
  simp [quetB_def, show ¬ n < 2 by omega]
/-- Division-free prefix-sum identity `(n + 1) * quetB (n + 2) = ∑_{0 ≤ i ≤ n + 2} quetA i`. -/
theorem mul_quetB_succ_succ (n : ℕ) :
    (n + 1) * quetB (n + 2) = ∑ i ∈ Finset.Icc 0 (n + 2), quetA i := by
  rw [quetB_of_two_le (by omega), show n + 2 - 1 = n + 1 by omega]
  exact Nat.mul_div_cancel' (dvd_sum_quetA (Nat.succ_pos n))
/-- Telescoping natural-number difference law for Quet's sequence:
`quetA (n + 3) = (n + 2) * quetB (n + 3) - (n + 1) * quetB (n + 2)`. -/
theorem quetA_add_three_eq_sub (n : ℕ) :
    quetA (n + 3) = (n + 2) * quetB (n + 3) - (n + 1) * quetB (n + 2) := by
  have h1 : (n + 2) * quetB (n + 3) = ∑ i ∈ Finset.Icc 0 (n + 3), quetA i :=
    mul_quetB_succ_succ (n + 1)
  have h2 := mul_quetB_succ_succ n
  have hsum : ∑ i ∈ Finset.Icc 0 (n + 3), quetA i =
      (∑ i ∈ Finset.Icc 0 (n + 2), quetA i) + quetA (n + 3) := sum_Icc_zero_succ quetA (n + 2)
  rw [hsum, ← h2] at h1; omega
/-- Exact integer-cast telescoping difference law for Quet's sequence. -/
theorem quetA_add_three_intCast_eq_sub (n : ℕ) : (quetA (n + 3) : ℤ) =
    ((n : ℤ) + 2) * (quetB (n + 3) : ℤ) - ((n : ℤ) + 1) * (quetB (n + 2) : ℤ) := by
  have h1 : (((n + 2) * quetB (n + 3) : ℕ) : ℤ) =
      ((∑ i ∈ Finset.Icc 0 (n + 3), quetA i : ℕ) : ℤ) :=
    congrArg Nat.cast (mul_quetB_succ_succ (n + 1))
  have h2 := congrArg (Nat.cast (R := ℤ)) (mul_quetB_succ_succ n)
  rw [sum_Icc_zero_succ quetA (n + 2), Nat.cast_add, ← h2] at h1; push_cast at h1 ⊢; linarith

/-! ### Section 6.2: Parameterized family `paramGreedySeq` and Table 4 -/

private def paramCutoff (k : ℤ) : ℕ := if k = -1 then 1 else k.toNat
private def paramLower (k : ℤ) : ℕ := (k + 1).toNat
private lemma paramMod_pos {k : ℤ} (hk : -1 ≤ k) {m : ℕ} (hm : paramCutoff k < m) :
    0 < ((m : ℤ) + k).toNat := by dsimp only [paramCutoff] at hm; split_ifs at hm <;> omega
private lemma exists_paramGreedy_step (k : ℤ) (hk : -1 ≤ k) (m : ℕ) (hm : paramCutoff k < m)
    (prev : (i : ℕ) → i < m → ℕ) :
    ∃ x : ℕ, (∀ (i : ℕ) (hi : i < m), x ≠ prev i hi) ∧
      ((m : ℤ) + k).toNat ∣ ((Finset.Icc (paramLower k) (m - 1)).attach.sum
        (fun j ↦ prev j.1 (by have := (Finset.mem_Icc.mp j.2).2; omega)) + x) := by
  let d := ((m : ℤ) + k).toNat
  let S := (Finset.Icc (paramLower k) (m - 1)).attach.sum
    (fun j ↦ prev j.1 (by have := (Finset.mem_Icc.mp j.2).2; omega))
  let M := (Finset.range m).attach.sum (fun j ↦ prev j.1 (Finset.mem_range.mp j.2))
  have hmul : S + M + 1 ≤ d * (S + M + 1) := Nat.le_mul_of_pos_left _ (paramMod_pos hk hm)
  refine ⟨d * (S + M + 1) - S, fun i hi ↦ ?_, ⟨S + M + 1, ?_⟩⟩
  · have hle : prev i hi ≤ M := Finset.single_le_sum
      (f := fun j : {t // t ∈ Finset.range m} ↦ prev j.1 (Finset.mem_range.mp j.2))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_attach _ ⟨i, Finset.mem_range.mpr hi⟩)
    omega
  · change S + (d * (S + M + 1) - S) = d * (S + M + 1); omega

/-- Avdispahić's parameterized greedy family `A_k(n)` (`k : ℤ`, `-1 ≤ k`; returns `0` for
`k < -1`). For `-1 ≤ k`, `paramGreedySeq k n = n` on the base prefix (`n ≤ 1` if `k = -1`,
`n ≤ k` if `0 ≤ k`), and each subsequent term `paramGreedySeq k m` is the least unused natural
number `x` such that `(m + k).toNat ∣ (∑_{(k + 1).toNat ≤ i ≤ m - 1} paramGreedySeq k i) + x`. -/
noncomputable def paramGreedySeq (k : ℤ) (n : ℕ) : ℕ :=
  if hk : -1 ≤ k then
    Nat.strongRec (fun m ih ↦
      if hm : m ≤ paramCutoff k then m
      else @Nat.find _ (Classical.decPred _) (exists_paramGreedy_step k hk m (by omega) ih)) n
  else 0
private lemma paramGreedySeq_eq_strongRec {k : ℤ} (hk : -1 ≤ k) (n : ℕ) :
    paramGreedySeq k n = if hm : n ≤ paramCutoff k then n else
      @Nat.find _ (Classical.decPred _) (exists_paramGreedy_step k hk n (by omega)
        fun i _ ↦ paramGreedySeq k i) := by
  conv_lhs => rw [paramGreedySeq]; simp only [hk, ↓reduceDIte]; rw [Nat.strongRec_eq]
  by_cases hm : n ≤ paramCutoff k
  · simp [hm]
  · simp only [hm, ↓reduceDIte]; congr 1; funext x; congr 1
    · exact propext (forall_congr' fun i ↦ forall_congr' fun _ ↦ by simp [paramGreedySeq, hk])
    · congr 1; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [paramGreedySeq, hk]
private lemma paramGreedySeq_of_le_cutoff {k : ℤ} (hk : -1 ≤ k) {n : ℕ}
    (hn : n ≤ paramCutoff k) : paramGreedySeq k n = n := by
  rw [paramGreedySeq_eq_strongRec hk]; simp [hn]
private lemma paramGreedySeq_of_cutoff_lt_spec {k : ℤ} (hk : -1 ≤ k) {m : ℕ}
    (hm : paramCutoff k < m) :
    (∀ i < m, paramGreedySeq k m ≠ paramGreedySeq k i) ∧
      ((m : ℤ) + k).toNat ∣
        ((∑ i ∈ Finset.Icc (paramLower k) (m - 1), paramGreedySeq k i) +
          paramGreedySeq k m) := by
  have hnot : ¬ m ≤ paramCutoff k := by omega
  have hfind : paramGreedySeq k m = @Nat.find _ (Classical.decPred _)
      (exists_paramGreedy_step k hk m hm fun i _ ↦ paramGreedySeq k i) := by
    rw [paramGreedySeq_eq_strongRec hk]; simp only [hnot, ↓reduceDIte]
  have hspec := @Nat.find_spec _ (Classical.decPred _)
    (exists_paramGreedy_step k hk m hm fun i _ ↦ paramGreedySeq k i)
  rwa [← hfind, Finset.sum_attach (Finset.Icc (paramLower k) (m - 1)) (paramGreedySeq k)] at hspec
private lemma paramGreedySeq_min {k : ℤ} (hk : -1 ≤ k) {m x : ℕ} (hm : paramCutoff k < m)
    (hdist : ∀ i < m, x ≠ paramGreedySeq k i)
    (hdvd : ((m : ℤ) + k).toNat ∣
      ((∑ i ∈ Finset.Icc (paramLower k) (m - 1), paramGreedySeq k i) + x)) :
    paramGreedySeq k m ≤ x := by
  have hnot : ¬ m ≤ paramCutoff k := by omega
  rw [paramGreedySeq_eq_strongRec hk]; simp only [hnot, ↓reduceDIte]
  exact @Nat.find_min' _ (Classical.decPred _)
    (exists_paramGreedy_step k hk m hm fun i _ ↦ paramGreedySeq k i) x
    ⟨hdist, by rwa [Finset.sum_attach (Finset.Icc (paramLower k) (m - 1)) (paramGreedySeq k)]⟩
/-- Base values `paramGreedySeq k n = n` for `0 ≤ k` and `n ≤ k`. -/
theorem paramGreedySeq_base {k : ℤ} {n : ℕ} (hk : 0 ≤ k) (hn : (n : ℤ) ≤ k) :
    paramGreedySeq k n = n :=
  paramGreedySeq_of_le_cutoff (by omega) (by dsimp only [paramCutoff]; split_ifs <;> omega)
/-- Every term `paramGreedySeq k n` (`-1 ≤ k`) avoids all earlier values `paramGreedySeq k i`. -/
theorem paramGreedySeq_ne_of_lt {k : ℤ} {i n : ℕ} (hk : -1 ≤ k) (hi : i < n) :
    paramGreedySeq k n ≠ paramGreedySeq k i := by
  by_cases hn : n ≤ paramCutoff k
  · rw [paramGreedySeq_of_le_cutoff hk hn, paramGreedySeq_of_le_cutoff hk (by omega)]; omega
  · exact (paramGreedySeq_of_cutoff_lt_spec hk (by omega)).1 i hi
/-- Sum divisibility for `0 ≤ k` and `k < m`: `(m + k.toNat)` divides
`∑_{k.toNat + 1 ≤ i ≤ m} paramGreedySeq k i`. -/
theorem dvd_sum_paramGreedySeq {k : ℤ} {m : ℕ} (hk : 0 ≤ k) (hm : k < (m : ℤ)) :
    (m + k.toNat) ∣ ∑ i ∈ Finset.Icc (k.toNat + 1) m, paramGreedySeq k i := by
  have hspec := (paramGreedySeq_of_cutoff_lt_spec (by omega)
    (show paramCutoff k < m by dsimp only [paramCutoff]; split_ifs <;> omega)).2
  rw [show paramLower k = k.toNat + 1 by dsimp only [paramLower]; omega,
    show ((m : ℤ) + k).toNat = m + k.toNat by omega] at hspec
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show k.toNat + 1 ≤ m by omega)
  rwa [show r + (k.toNat + 1) - 1 = r + k.toNat by omega,
    show r + (k.toNat + 1) = (r + k.toNat) + 1 by omega, ← Finset.sum_Icc_succ_top (by omega)]
    at hspec

private lemma paramGreedySeq_eq_iff {k : ℤ} (hk : -1 ≤ k) {m x : ℕ} (hm : paramCutoff k < m) :
    paramGreedySeq k m = x ↔ (∀ i < m, x ≠ paramGreedySeq k i) ∧
      ((m : ℤ) + k).toNat ∣ ((∑ i ∈ Finset.Icc (paramLower k) (m - 1), paramGreedySeq k i) + x) ∧
      ∀ y < x, (∃ i < m, y = paramGreedySeq k i) ∨
        ¬ ((m : ℤ) + k).toNat ∣
          ((∑ i ∈ Finset.Icc (paramLower k) (m - 1), paramGreedySeq k i) + y) := by
  have hspec := paramGreedySeq_of_cutoff_lt_spec hk hm
  refine ⟨?_, fun ⟨hd, hdv, hmin⟩ ↦ le_antisymm (paramGreedySeq_min hk hm hd hdv) ?_⟩
  · rintro rfl; refine ⟨hspec.1, hspec.2, fun y hy ↦ ?_⟩
    by_contra h; push Not at h; have := paramGreedySeq_min hk hm h.1 h.2; omega
  · by_contra hlt; push Not at hlt
    exact (hmin (paramGreedySeq k m) hlt).elim (fun ⟨i, hi, heq⟩ ↦ hspec.1 i hi heq) (· hspec.2)

/-- Specialization `k = -1`: `paramGreedySeq (-1)` coincides with Quet's sequence `quetA`. -/
theorem paramGreedySeq_neg_one_eq_quetA (n : ℕ) : paramGreedySeq (-1) n = quetA n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rcases lt_or_ge m 2 with hm | hm
    · interval_cases m <;> rw [paramGreedySeq_of_le_cutoff (by decide) (by decide)] <;> simp
    · have hsum : ∑ i ∈ Finset.Icc 0 (m - 1), paramGreedySeq (-1) i =
          ∑ i ∈ Finset.Icc 0 (m - 1), quetA i :=
        Finset.sum_congr rfl fun i hi ↦ ih i (by have := (Finset.mem_Icc.mp hi).2; omega)
      rcases (quetA_eq_iff hm).mp rfl with ⟨h1, h2, h3⟩
      rw [paramGreedySeq_eq_iff (by decide) (show paramCutoff (-1) < m by change 1 < m; omega),
        show paramLower (-1) = 0 by decide, show ((m : ℤ) + (-1)).toNat = m - 1 by omega, hsum]
      exact ⟨fun i hi ↦ ih i hi ▸ h1 i hi, h2,
        fun y hy ↦ (h3 y hy).imp (fun ⟨i, hi, he⟩ ↦ ⟨i, hi, ih i hi ▸ he⟩) id⟩

/-- Specialization `k = 0`: `paramGreedySeq 0` coincides with Venkatachala's sequence
`venkatachalaF`. -/
theorem paramGreedySeq_zero_eq_venkatachalaF (n : ℕ) : paramGreedySeq 0 n = venkatachalaF n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [paramGreedySeq_base (by decide) (by decide)]; simp
    · have hsum : ∑ i ∈ Finset.Icc 1 (m - 1), paramGreedySeq 0 i =
          ∑ i ∈ Finset.Icc 1 (m - 1), venkatachalaF i :=
        Finset.sum_congr rfl fun i hi ↦ ih i (by have := (Finset.mem_Icc.mp hi).2; omega)
      rcases (venkatachalaF_eq_iff hm).mp rfl with ⟨h1, h2, h3⟩
      rw [paramGreedySeq_eq_iff (by decide) (show paramCutoff 0 < m by change 0 < m; omega),
        show paramLower 0 = 1 by decide, show ((m : ℤ) + 0).toNat = m by omega, hsum]
      exact ⟨fun i hi ↦ ih i hi ▸ h1 i hi, h2,
        fun y hy ↦ (h3 y hy).imp (fun ⟨i, hi, he⟩ ↦ ⟨i, hi, ih i hi ▸ he⟩) id⟩

/-- Specialization `k = 1`: `paramGreedySeq 1` coincides with the Avdispahić–Zejnulahi sequence
`azZ`. -/
theorem paramGreedySeq_one_eq_azZ (n : ℕ) : paramGreedySeq 1 n = azZ n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rcases lt_or_ge m 2 with hm | hm
    · interval_cases m <;> rw [paramGreedySeq_base (by decide) (by decide)] <;> simp
    · have hcut : paramCutoff 1 < m := by change 1 < m; omega
      have hspec := paramGreedySeq_of_cutoff_lt_spec (k := 1) (by decide) hcut
      rw [show paramLower 1 = 2 by decide, show ((m : ℤ) + 1).toNat = m + 1 by omega] at hspec
      have hsum : ∑ i ∈ Finset.Icc 2 (m - 1), paramGreedySeq 1 i =
          ∑ i ∈ Finset.Icc 2 (m - 1), azZ i :=
        Finset.sum_congr rfl fun i hi ↦ ih i (by have := (Finset.mem_Icc.mp hi).2; omega)
      have hle1 : azZ m ≤ paramGreedySeq 1 m :=
        azZ_min (by omega) (fun i hi ↦ by rw [← ih i hi]; exact hspec.1 i hi)
          (by simp only [hm, ↓reduceIte]; exact hsum ▸ hspec.2)
      have hle2 : paramGreedySeq 1 m ≤ azZ m := by
        refine paramGreedySeq_min (k := 1) (by decide) hcut
          (fun i hi ↦ by rw [ih i hi]; exact azZ_ne_of_lt hi) ?_
        rw [show paramLower 1 = 2 by decide, show ((m : ℤ) + 1).toNat = m + 1 by omega, hsum]
        have hd := dvd_sum_azZ m; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
        rw [show r + 2 - 1 = r + 1 by omega]
        rwa [show r + 2 = (r + 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega)] at hd
      omega

private def findLeastFrom (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | x, 0 => x | x, fuel + 1 => if p x then x else findLeastFrom p (x + 1) fuel
private lemma findLeastFrom_spec (p : ℕ → Bool) :
    ∀ (fuel x : ℕ), (∃ y, x ≤ y ∧ y < x + fuel ∧ p y = true) →
      p (findLeastFrom p x fuel) = true ∧ ∀ z, x ≤ z → z < findLeastFrom p x fuel → p z = false
  | 0, _, ⟨_, _, _, _⟩ => by omega
  | fuel + 1, x, ⟨y, hxy, hyx, hpy⟩ => by
    unfold findLeastFrom
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte]; exact ⟨trivial, fun z hz1 hz2 ↦ by omega⟩
    · simp only [hpx, Bool.false_eq_true, ↓reduceIte]
      have hxy' : x + 1 ≤ y :=
        (eq_or_lt_of_le hxy).elim (fun h ↦ False.elim (hpx (h ▸ hpy))) fun h ↦ h
      obtain ⟨h1, h2⟩ := findLeastFrom_spec p fuel (x + 1) ⟨y, hxy', by omega, hpy⟩
      exact ⟨h1, fun z hz1 hz2 ↦ (eq_or_lt_of_le hz1).elim
        (fun h ↦ h ▸ Bool.eq_false_iff.mpr hpx) fun h ↦ h2 z (by omega) hz2⟩
private def paramGreedyHist (k : ℤ) : ℕ → List ℕ
  | 0 => [0]
  | m + 1 =>
    let h := paramGreedyHist k m
    if m + 1 ≤ paramCutoff k then h ++ [m + 1]
    else
      let d := (((m + 1 : ℕ) : ℤ) + k).toNat; let S := (h.drop (paramLower k)).sum
      h ++ [findLeastFrom (fun x ↦ decide (x ∉ h ∧ (S + x) % d = 0)) 0 (d * (S + h.sum + 1) + 1)]
private lemma sum_drop_map_range (g : ℕ → ℕ) (lo : ℕ) :
    ∀ m : ℕ, (((List.range (m + 1)).map g).drop lo).sum = ∑ i ∈ Finset.Icc lo m, g i
  | 0 => by cases lo <;> simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.drop_append]
    have hlen : ((List.range (m + 1)).map g).length = m + 1 := by simp
    by_cases hlo : lo ≤ m + 1
    · rw [hlen, Nat.sub_eq_zero_of_le hlo, List.drop_zero, List.sum_append, List.sum_singleton,
        sum_drop_map_range g lo m, Finset.sum_Icc_succ_top hlo]
    · rw [hlen, List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by simp; omega)]
      simp [Finset.Icc_eq_empty (by omega : ¬ lo ≤ m + 1)]

/-- Computable mirror of `paramGreedySeq` evaluating `A_k(n)` via a bounded linear search. -/
def paramGreedySeqComp (k : ℤ) (n : ℕ) : ℕ :=
  if -1 ≤ k then (paramGreedyHist k n).getD n 0 else 0

private lemma paramGreedyHist_eq_map_range {k : ℤ} (hk : -1 ≤ k) (n : ℕ) :
    paramGreedyHist k n = (List.range (n + 1)).map (paramGreedySeq k) := by
  induction n with
  | zero => simp [paramGreedyHist, paramGreedySeq_of_le_cutoff hk (Nat.zero_le _)]
  | succ m ih =>
    unfold paramGreedyHist; dsimp only
    rw [List.range_succ, List.map_append, List.map_singleton, ← ih]
    by_cases hcut : m + 1 ≤ paramCutoff k
    · simp only [hcut, ↓reduceIte, paramGreedySeq_of_le_cutoff hk hcut]
    · simp only [hcut, ↓reduceIte]; congr 1; congr 1
      set h := paramGreedyHist k m; set d := (((m + 1 : ℕ) : ℤ) + k).toNat
      set lo := paramLower k; set S := (h.drop lo).sum; set M := h.sum
      set p : ℕ → Bool := fun x ↦ decide (x ∉ h ∧ (S + x) % d = 0)
      have hS_eq : S = ∑ i ∈ Finset.Icc lo m, paramGreedySeq k i := by
        dsimp only [S]; rw [ih, sum_drop_map_range]
      have hp_iff : ∀ x : ℕ, p x = true ↔
          (∀ i < m + 1, x ≠ paramGreedySeq k i) ∧ d ∣ (S + x) := fun x ↦ by
        simp only [p, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero, ih, List.mem_map,
          List.mem_range, not_exists, not_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi heq ↦ h1 i hi heq.symm, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨fun i hi heq ↦ h1 i hi heq.symm, h2⟩⟩
      have hex : ∃ y, 0 ≤ y ∧ y < 0 + (d * (S + M + 1) + 1) ∧ p y = true := by
        have hmul : S + M + 1 ≤ d * (S + M + 1) :=
          Nat.le_mul_of_pos_left _ (paramMod_pos hk (by omega))
        refine ⟨d * (S + M + 1) - S, Nat.zero_le _, by omega, (hp_iff _).mpr ⟨fun i hi ↦ ?_,
          ⟨S + M + 1, by omega⟩⟩⟩
        have := List.le_sum_of_mem (ih ▸ List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩); omega
      obtain ⟨hfound, hleast⟩ := findLeastFrom_spec p (d * (S + M + 1) + 1) 0 hex
      set x := findLeastFrom p 0 (d * (S + M + 1) + 1)
      obtain ⟨hdist, hdvd⟩ := (hp_iff x).mp hfound
      have hspec := paramGreedySeq_of_cutoff_lt_spec hk (show paramCutoff k < m + 1 by omega)
      have hle1 : paramGreedySeq k (m + 1) ≤ x :=
        paramGreedySeq_min hk (by omega) hdist (by simpa [hS_eq, d, lo] using hdvd)
      have hle2 : x ≤ paramGreedySeq k (m + 1) := by
        by_contra hlt; push Not at hlt
        have hf := hleast (paramGreedySeq k (m + 1)) (Nat.zero_le _) hlt
        have ht : p (paramGreedySeq k (m + 1)) = true :=
          (hp_iff _).mpr ⟨hspec.1, by simpa [hS_eq, d, lo] using hspec.2⟩
        simp [ht] at hf
      omega

/-- Exact agreement between `paramGreedySeqComp` and `paramGreedySeq` for `-1 ≤ k`. -/
theorem paramGreedySeqComp_eq {k : ℤ} (hk : -1 ≤ k) (n : ℕ) :
    paramGreedySeqComp k n = paramGreedySeq k n := by
  simp only [paramGreedySeqComp, hk, ↓reduceIte, paramGreedyHist_eq_map_range hk]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_self n)]; rfl

/-- Initial nineteen values of `paramGreedySeq (-1)` (`quetA n` for `0 ≤ n ≤ 18`). -/
theorem paramGreedySeq_table6_neg_one : (List.range 19).map (paramGreedySeq (-1)) =
    [0, 1, 2, 3, 6, 4, 9, 5, 12, 14, 7, 17, 8, 20, 22, 10, 25, 11, 28] := by
  rw [List.map_congr_left fun n _ ↦ (paramGreedySeqComp_eq (by decide) n).symm]; decide
/-- Initial nineteen values of `paramGreedySeq 0` (`venkatachalaF n` for `0 ≤ n ≤ 18`). -/
theorem paramGreedySeq_table6_zero : (List.range 19).map (paramGreedySeq 0) =
    [0, 1, 3, 2, 6, 8, 4, 11, 5, 14, 16, 7, 19, 21, 9, 24, 10, 27, 29] := by
  rw [List.map_congr_left fun n _ ↦ (paramGreedySeqComp_eq (by decide) n).symm]; decide
/-- Initial nineteen values of `paramGreedySeq 1` (`azZ n` for `0 ≤ n ≤ 18`). -/
theorem paramGreedySeq_table6_one : (List.range 19).map (paramGreedySeq 1) =
    [0, 1, 3, 5, 2, 8, 10, 4, 13, 15, 6, 18, 7, 21, 23, 9, 26, 28, 11] := by
  rw [List.map_congr_left fun n _ ↦ (paramGreedySeqComp_eq (by decide) n).symm]; decide
/-- Initial nineteen values of `paramGreedySeq 2` (`0 ≤ n ≤ 18`). -/
theorem paramGreedySeq_table6_two : (List.range 19).map (paramGreedySeq 2) =
    [0, 1, 2, 5, 7, 9, 3, 12, 4, 15, 17, 6, 20, 22, 8, 25, 27, 10, 30] := by
  rw [List.map_congr_left fun n _ ↦ (paramGreedySeqComp_eq (by decide) n).symm]; decide
/-- Initial nineteen values of `paramGreedySeq 3` (`0 ≤ n ≤ 18`). -/
theorem paramGreedySeq_table6_three : (List.range 19).map (paramGreedySeq 3) =
    [0, 1, 2, 3, 7, 9, 11, 13, 4, 16, 5, 19, 6, 22, 24, 8, 27, 29, 10] := by
  rw [List.map_congr_left fun n _ ↦ (paramGreedySeqComp_eq (by decide) n).symm]; decide
/-- Initial nineteen values of `paramGreedySeq 4` (`0 ≤ n ≤ 18`). -/
theorem paramGreedySeq_table6_four : (List.range 19).map (paramGreedySeq 4) =
    [0, 1, 2, 3, 4, 9, 11, 13, 15, 17, 5, 20, 6, 23, 7, 26, 8, 29, 31] := by
  rw [List.map_congr_left fun n _ ↦ (paramGreedySeqComp_eq (by decide) n).symm]; decide

/-! ### Section 6.2: Source discrepancy counterexamples (`venkat2.tex`, lines 657 and 693) -/

private lemma quetA_of_table6 {n v : ℕ} (hn : n < 19)
    (hv : ([0, 1, 2, 3, 6, 4, 9, 5, 12, 14, 7, 17, 8, 20, 22, 10, 25, 11, 28] : List ℕ).getD n 0 =
      v) : quetA n = v := by
  have h := congrArg (fun l ↦ l.getD n 0) paramGreedySeq_table6_neg_one
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, Option.map_some,
    Option.getD_some, paramGreedySeq_neg_one_eq_quetA] at h
  exact h.trans hv

/-- Counterexample to using the unshifted modulus `n + k` at index `n + 1`: at `k = 0, n = 1`
(modulus `1 + 0 = 1`), the least unused natural number `x ∉ {venkatachalaF 0, venkatachalaF 1}`
satisfying `1 ∣ (∑_{1 ≤ i ≤ 1} venkatachalaF i + x)` is `2`, whereas `venkatachalaF 2 = 3`. -/
theorem paramGreedySeq_literal_modulus_counterexample :
    (∀ i < 2, (2 : ℕ) ≠ venkatachalaF i) ∧
      (1 + 0) ∣ ((∑ i ∈ Finset.Icc 1 1, venkatachalaF i) + 2) ∧
      (∀ y < 2, ∃ i < 2, y = venkatachalaF i) ∧ (2 : ℕ) ≠ venkatachalaF 2 := by
  have hf2 : venkatachalaF 2 = 3 := by
    have h := congrArg (fun l ↦ l.getD 2 0) paramGreedySeq_table6_zero
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by decide),
      Option.map_some, Option.getD_some, paramGreedySeq_zero_eq_venkatachalaF] at h
    exact h
  refine ⟨fun i hi ↦ ?_, by simp, fun y hy ↦ ?_, by omega⟩
  · interval_cases i <;> simp [venkatachalaF_one]
  · interval_cases y <;>
      [exact ⟨0, by decide, by simp⟩; exact ⟨1, by decide, by simp [venkatachalaF_one]⟩]

/-- Counterexample to summing `quetA i` only over `0 ≤ i ≤ n` rather than `0 ≤ i ≤ n + 1`: at
`n = 2`, `2` does not divide `∑_{0 ≤ i ≤ 2} quetA i = 3`, and at `n = 1`,
`(∑_{0 ≤ i ≤ 1} quetA i) / 1 = 1 ≠ 3 = quetB 2`. -/
theorem quetB_literal_sum_counterexample :
    ¬ (2 ∣ ∑ i ∈ Finset.Icc 0 2, quetA i) ∧
      (∑ i ∈ Finset.Icc 0 1, quetA i) / 1 ≠ quetB 2 := by
  have h2 : quetA 2 = 2 := quetA_of_table6 (by decide) rfl
  have hs1 : ∑ i ∈ Finset.Icc 0 1, quetA i = 1 := by rw [sum_Icc_zero_succ]; simp
  have hs2 : ∑ i ∈ Finset.Icc 0 2, quetA i = 3 := by rw [sum_Icc_zero_succ, hs1, h2]
  have hb2 : quetB 2 = 3 := by rw [quetB_of_two_le le_rfl, hs2]
  rw [hs1, hs2, hb2]; decide

/-! ### Section 6.2 & 6.3: Zeckendorf predecessor structure, Theorem 8, and Theorem 9 -/

private lemma zeck_pair {n a b : ℕ} (hb : 2 ≤ b) (hab : b + 2 ≤ a) (hs : fib a + fib b = n) :
    n.zeckendorf = [a, b] :=
  (show (([a, b] : List ℕ).map fib).sum = n by simpa using hs) ▸ zeckendorf_sum_fib
    (List.isZeckendorfRep_cons_iff.mpr ⟨by omega, by simp [hab],
      List.isZeckendorfRep_singleton_iff.mpr hb⟩)
private lemma zeck_one : (1 : ℕ).zeckendorf = [2] := zeckendorf_fib (k := 2) le_rfl
private lemma zeck_two : (2 : ℕ).zeckendorf = [3] := zeckendorf_fib (k := 3) (by decide)
private lemma zeck_three : (3 : ℕ).zeckendorf = [4] := zeckendorf_fib (k := 4) (by decide)
private lemma zeck_four : (4 : ℕ).zeckendorf = [4, 2] := zeck_pair le_rfl le_rfl rfl
private lemma zeck_five : (5 : ℕ).zeckendorf = [5] := zeckendorf_fib (k := 5) (by decide)
private lemma zeck_six : (6 : ℕ).zeckendorf = [5, 2] := zeck_pair le_rfl (by decide) rfl
private lemma zeck_seven : (7 : ℕ).zeckendorf = [5, 3] := zeck_pair (by decide) le_rfl rfl
private lemma zeck_eight : (8 : ℕ).zeckendorf = [6] := zeckendorf_fib (k := 6) (by decide)
private lemma zeck_nine : (9 : ℕ).zeckendorf = [6, 2] := zeck_pair le_rfl (by decide) rfl
private lemma fibSuccShift_four : fibSuccShift 4 = 7 := by rw [fibSuccShift_def, zeck_four]; rfl
private lemma fibSuccShift_five : fibSuccShift 5 = 8 := by rw [fibSuccShift_def, zeck_five]; rfl
private lemma fibSuccShift_six : fibSuccShift 6 = 10 := by rw [fibSuccShift_def, zeck_six]; rfl
private lemma fibPredShift_three : fibPredShift 3 = 2 := by rw [fibPredShift_def, zeck_three]; rfl
private lemma fibPredShift_four : fibPredShift 4 = 3 := by rw [fibPredShift_def, zeck_four]; rfl
private lemma fibPredShift_five : fibPredShift 5 = 3 := by rw [fibPredShift_def, zeck_five]; rfl
private lemma fibPredShift_six : fibPredShift 6 = 4 := by rw [fibPredShift_def, zeck_six]; rfl

private lemma isZeckendorfRep_append_iff {l₁ l₂ : List ℕ} :
    (l₁ ++ l₂).IsZeckendorfRep ↔ l₁.IsZeckendorfRep ∧ l₂.IsZeckendorfRep ∧
      ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, b + 2 ≤ a := by
  induction l₁ with
  | nil => simp [List.IsZeckendorfRep_nil]
  | cons a t ih =>
    rw [List.cons_append, List.isZeckendorfRep_cons_iff, List.isZeckendorfRep_cons_iff, ih]
    cases t with
    | nil =>
      simp only [List.nil_append, List.IsZeckendorfRep_nil, List.head?_nil, List.getLast?_nil,
        List.getLast?_singleton, Option.mem_def, Option.some.injEq, reduceCtorEq,
        IsEmpty.forall_iff, implies_true, true_and, and_true]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, fun _ heq ↦ heq ▸ h2⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3 a rfl, h2⟩⟩
    | cons _ _ =>
      simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq,
        List.getLast?_cons_cons]; tauto
private lemma zeckendorf_ne_nil_of_pos {n : ℕ} (hn : 1 ≤ n) : n.zeckendorf ≠ [] := by
  rw [zeckendorf_of_pos hn]; simp
private lemma zeckendorf_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (n - 1).zeckendorf = n.zeckendorf.dropLast ++
      (fib (n.zeckendorf.getLast (zeckendorf_ne_nil_of_pos hn)) - 1).zeckendorf := by
  have hne := zeckendorf_ne_nil_of_pos hn
  set pref := n.zeckendorf.dropLast; set k₀ := n.zeckendorf.getLast hne
  have hsplit : pref ++ [k₀] = n.zeckendorf := List.dropLast_append_getLast hne
  rcases isZeckendorfRep_append_iff.mp (hsplit.symm ▸ isZeckendorfRep_zeckendorf n)
    with ⟨hpref, hk0_rep, hgap⟩
  have hk0 : 2 ≤ k₀ := List.isZeckendorfRep_singleton_iff.mp hk0_rep
  set l₂ := (fib k₀ - 1).zeckendorf
  have hrep_sub : (pref ++ l₂).IsZeckendorfRep := by
    refine isZeckendorfRep_append_iff.mpr ⟨hpref, isZeckendorfRep_zeckendorf _, fun a ha b hb ↦ ?_⟩
    have hpos : 0 < fib k₀ - 1 := Nat.pos_of_ne_zero fun h0 ↦ by
      dsimp only [l₂] at hb; rw [h0, zeckendorf_zero] at hb; simp at hb
    have hb_eq : b = greatestFib (fib k₀ - 1) := by
      have hhead : l₂.head? = some (greatestFib (fib k₀ - 1)) := by
        simp [l₂, zeckendorf_of_pos hpos]
      rw [hhead, Option.mem_def, Option.some.injEq] at hb; exact hb.symm
    have hblt : b < k₀ := by
      rw [hb_eq, greatestFib_lt]; have := fib_pos.mpr (show 0 < k₀ by omega); omega
    have := hgap a ha k₀ (by simp); omega
  have hsum : ((pref ++ l₂).map fib).sum = n - 1 := by
    have hs := sum_zeckendorf_fib n
    rw [← hsplit, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at hs
    rw [List.map_append, List.sum_append, sum_zeckendorf_fib]
    have := fib_pos.mpr (show 0 < k₀ by omega); omega
  rw [← hsum, zeckendorf_sum_fib hrep_sub]
private lemma zeckendorf_fibSuccShift_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (fibSuccShift n - 1).zeckendorf = n.zeckendorf.dropLast.map (· + 1) ++
      (fib (n.zeckendorf.getLast (zeckendorf_ne_nil_of_pos hn) + 1) - 1).zeckendorf := by
  have hfs_pos : 1 ≤ fibSuccShift n := le_trans hn (le_fibSuccShift n)
  have hne := zeckendorf_ne_nil_of_pos hn; have h := zeckendorf_sub_one hfs_pos
  have hdrop : (fibSuccShift n).zeckendorf.dropLast = n.zeckendorf.dropLast.map (· + 1) := by
    rw [zeckendorf_fibSuccShift, List.map_dropLast]
  have hlast : (fibSuccShift n).zeckendorf.getLast (zeckendorf_ne_nil_of_pos hfs_pos) =
      n.zeckendorf.getLast hne + 1 := by
    have hopt : (fibSuccShift n).zeckendorf.getLast? = some (n.zeckendorf.getLast hne + 1) := by
      rw [zeckendorf_fibSuccShift, List.getLast?_map, List.getLast?_eq_some_getLast hne]; rfl
    rw [List.getLast?_eq_some_getLast (zeckendorf_ne_nil_of_pos hfs_pos)] at hopt
    exact Option.some.inj hopt
  rwa [hdrop, hlast] at h
private lemma range_add_two_eq (m : ℕ) :
    List.range (m + 2) = 0 :: 1 :: (List.range m).map (· + 2) := by
  rw [List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
private lemma zeckendorf_fib_two_mul_add_five_sub_one (m : ℕ) :
    (fib (2 * (m + 2) + 1) - 1).zeckendorf =
      ((List.range m).map fun i ↦ 2 * i + 6).reverse ++ [4, 2] := by
  rw [zeckendorf_fib_two_mul_add_one_sub_one, range_add_two_eq, List.map_cons, List.map_cons,
    List.map_map, List.reverse_cons, List.reverse_cons, List.append_assoc]
  rw [show ((fun i ↦ 2 * i + 2) ∘ (· + 2)) = (fun i ↦ 2 * i + 6) from
    funext fun i ↦ by dsimp only [Function.comp_apply]; omega]; rfl
private lemma zeckendorf_fib_two_mul_add_six_sub_one (m : ℕ) :
    (fib (2 * (m + 3)) - 1).zeckendorf =
      ((List.range m).map fun i ↦ 2 * i + 7).reverse ++ [5, 3] := by
  rw [zeckendorf_fib_two_mul_sub_one (by omega : 1 ≤ m + 3),
    show m + 3 - 1 = m + 2 by omega, range_add_two_eq, List.map_cons, List.map_cons,
    List.map_map, List.reverse_cons, List.reverse_cons, List.append_assoc]
  rw [show ((fun i ↦ 2 * i + 3) ∘ (· + 2)) = (fun i ↦ 2 * i + 7) from
    funext fun i ↦ by dsimp only [Function.comp_apply]; omega]; rfl
private lemma getLast_lt_of_mem_dropLast {n k : ℕ} (hn : 1 ≤ n) (hk : k ∈ n.zeckendorf.dropLast) :
    n.zeckendorf.getLast (zeckendorf_ne_nil_of_pos hn) + 2 ≤ k := by
  have hne := zeckendorf_ne_nil_of_pos hn
  have hrep : (n.zeckendorf.dropLast ++ [n.zeckendorf.getLast hne]).IsZeckendorfRep := by
    rw [List.dropLast_append_getLast hne]; exact isZeckendorfRep_zeckendorf n
  exact (List.pairwise_append.mp hrep.pairwise_add_two_le).2.2 k hk _ (List.mem_singleton_self _)
private lemma mem_iff_getLast_eq_of_le_three {n c : ℕ} (hn : 1 ≤ n) (hc : c ≤ 3) :
    c ∈ n.zeckendorf ↔ n.zeckendorf.getLast (zeckendorf_ne_nil_of_pos hn) = c := by
  have hne := zeckendorf_ne_nil_of_pos hn
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ List.getLast_mem hne⟩
  rw [← List.dropLast_append_getLast hne, List.mem_append, List.mem_singleton] at h
  rcases h with hp | hl
  · have := getLast_lt_of_mem_dropLast hn hp
    have := (isZeckendorfRep_zeckendorf n).two_le_of_mem (List.getLast_mem hne); omega
  · exact hl.symm
private lemma not_mem_of_getLast_ne {n c : ℕ} (hn : 1 ≤ n) (hc : c ≤ 3)
    (hne : n.zeckendorf.getLast (zeckendorf_ne_nil_of_pos hn) ≠ c) : c ∉ n.zeckendorf :=
  fun h ↦ hne ((mem_iff_getLast_eq_of_le_three hn hc).mp h)
private lemma two_notMem_of_three_mem {n : ℕ} (h3 : 3 ∈ n.zeckendorf) : 2 ∉ n.zeckendorf := by
  have hpos : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h3
  exact not_mem_of_getLast_ne hpos (by decide)
    (by rw [(mem_iff_getLast_eq_of_le_three hpos le_rfl).mp h3]; decide)
private lemma three_notMem_of_two_mem {n : ℕ} (h2 : 2 ∈ n.zeckendorf) : 3 ∉ n.zeckendorf :=
  fun h3 ↦ two_notMem_of_three_mem h3 h2
private lemma two_notMem_succ_of_two_mem {m : ℕ} (h2 : 2 ∈ m.zeckendorf) :
    2 ∉ (m + 1).zeckendorf := fun h2s ↦ by
  have hlast := (mem_iff_getLast_eq_of_le_three (Nat.succ_pos m) (by decide)).mp h2s
  have hsub := zeckendorf_sub_one (Nat.succ_pos m); change (m + 1 - 1).zeckendorf = _ at hsub
  rw [Nat.add_sub_cancel, hlast, show (fib 2 - 1).zeckendorf = [] from zeckendorf_zero,
    List.append_nil] at hsub
  have := getLast_lt_of_mem_dropLast (Nat.succ_pos m) (hsub ▸ h2); omega
private lemma fibSuccShift_fibPredShift_add_one_of_three_mem {n : ℕ} (h3 : 3 ∈ n.zeckendorf) :
    fibSuccShift (fibPredShift n + 1) = n + 1 := by
  obtain ⟨m, rfl⟩ := mem_range_fibSuccShift_iff.mpr (two_notMem_of_three_mem h3)
  rw [zeckendorf_fibSuccShift, List.mem_map] at h3; rcases h3 with ⟨k, hk, hk3⟩
  rw [fibPredShift_fibSuccShift, fibSuccShift_add_one_of_two_mem ((by omega : k = 2) ▸ hk)]

private def quetP (n : ℕ) : Prop :=
  3 ≤ n.zeckendorf.length ∧ 2 ∈ n.zeckendorf ∧ ∀ k ∈ (n.zeckendorf.dropLast).getLast?, Even k
private instance instDecidableQuetP (n : ℕ) : Decidable (quetP n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
private def quetCaseB (n : ℕ) : Prop :=
  2 ≤ n.zeckendorf.length ∧ 3 ∈ n.zeckendorf ∧
    (n.zeckendorf.length = 2 ∨ ∀ k ∈ (n.zeckendorf.dropLast).getLast?, Odd k)
private def quetFlat (n : ℕ) : Prop :=
  n = 3 ∨ (4 ≤ n ∧ (quetP n ∨ (2 ∈ (n - 1).zeckendorf ∧ ¬ quetP (n - 1))))
private def quetQJump (y : ℕ) : Prop :=
  (y.zeckendorf.length = 2 ∧ 2 ∈ y.zeckendorf ∧ 6 ≤ y) ∨ quetP y ∨
    (3 ≤ y.zeckendorf.length ∧ 3 ∈ y.zeckendorf ∧
      ∀ k ∈ (y.zeckendorf.dropLast).getLast?, Odd k)

private lemma six_le_of_quetP {n : ℕ} (hp : quetP n) : 6 ≤ n := by
  by_contra hlt; have : n < 6 := by omega
  unfold quetP at hp
  interval_cases n
  · simp at hp
  · rw [zeck_one] at hp; simp at hp
  · rw [zeck_two] at hp; simp at hp
  · rw [zeck_three] at hp; simp at hp
  · rw [zeck_four] at hp; simp at hp
  · rw [zeck_five] at hp; simp at hp
private lemma dropLast_getLast?_append_pair (l : List ℕ) (a b : ℕ) :
    (l ++ [a, b]).dropLast.getLast? = some a := by
  rw [show l ++ [a, b] = (l ++ [a]) ++ [b] by simp, List.dropLast_concat, List.getLast?_concat]
private lemma quetP_of_append_four_two {l : List ℕ} {n : ℕ} (hzn : n.zeckendorf = l ++ [4, 2])
    (hl : 1 ≤ l.length) : quetP n :=
  ⟨by rw [hzn, List.length_append]; simp; omega, by rw [hzn]; simp, fun k hk ↦ by
    rw [hzn, dropLast_getLast?_append_pair, Option.mem_def, Option.some.injEq] at hk; subst hk
    decide⟩
private lemma quetQJump_of_append_five_three {l : List ℕ} {y : ℕ}
    (hzy : y.zeckendorf = l ++ [5, 3]) (hl : 1 ≤ l.length) : quetQJump y :=
  Or.inr (Or.inr ⟨by rw [hzy, List.length_append]; simp; omega, by rw [hzy]; simp, fun k hk ↦ by
    rw [hzy, dropLast_getLast?_append_pair, Option.mem_def, Option.some.injEq] at hk; subst hk
    decide⟩)
private lemma quetCaseB_of_append_five_three {l : List ℕ} {n : ℕ}
    (hzn : n.zeckendorf = l ++ [5, 3]) : quetCaseB n :=
  ⟨by rw [hzn, List.length_append]; simp, by rw [hzn]; simp, Or.inr fun k hk ↦ by
    rw [hzn, dropLast_getLast?_append_pair, Option.mem_def, Option.some.injEq] at hk; subst hk
    decide⟩
private lemma pref_ne_nil_of_sum_gt {n k₀ : ℕ} (hn : 1 ≤ n)
    (hk : n.zeckendorf.getLast (zeckendorf_ne_nil_of_pos hn) = k₀) (hgt : fib k₀ < n) :
    n.zeckendorf.dropLast ≠ [] := fun hnil ↦ by
  have hs := sum_zeckendorf_fib n
  rw [← List.dropLast_append_getLast (zeckendorf_ne_nil_of_pos hn), hnil, hk] at hs
  simp at hs; omega
private lemma one_le_length_pref_append {n k₀ m : ℕ} (hn : 1 ≤ n) (f : ℕ → ℕ) (g : ℕ → ℕ)
    (hk : m = 0 → n.zeckendorf.getLast (zeckendorf_ne_nil_of_pos hn) = k₀) (hgt : fib k₀ < n) :
    1 ≤ (n.zeckendorf.dropLast.map f ++ ((List.range m).map g).reverse).length := by
  by_contra h0
  simp only [List.length_append, List.length_reverse, List.length_map, List.length_range] at h0
  exact pref_ne_nil_of_sum_gt hn (hk (by omega)) hgt (List.eq_nil_of_length_eq_zero (by omega))
private lemma quetP_iff_of_two_mem {n j len : ℕ} (h2 : 2 ∈ n.zeckendorf)
    (hlen : n.zeckendorf.length = len + 1) (hj : n.zeckendorf.dropLast.getLast? = some j) :
    quetP n ↔ 2 ≤ len ∧ Even j := by
  unfold quetP; rw [hlen, hj]
  simp only [h2, Option.mem_def, Option.some.injEq, forall_eq', true_and]
  exact ⟨fun ⟨h, e⟩ ↦ ⟨by omega, e⟩, fun ⟨h, e⟩ ↦ ⟨by omega, e⟩⟩
private lemma quetCaseB_iff_of_three_mem {n j len : ℕ} (h3 : 3 ∈ n.zeckendorf)
    (hlen : n.zeckendorf.length = len + 1) (hj : n.zeckendorf.dropLast.getLast? = some j)
    (hpos : 1 ≤ len) : quetCaseB n ↔ len = 1 ∨ Odd j := by
  unfold quetCaseB; rw [hlen, hj]
  simp only [h3, Option.mem_def, Option.some.injEq, forall_eq', true_and]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ Or.inl (by omega)) Or.inr,
    fun h ↦ ⟨by omega, h.elim (fun h1 ↦ Or.inl (by omega)) Or.inr⟩⟩
private lemma quetQJump_iff_of_two_mem {n j len : ℕ} (h2 : 2 ∈ n.zeckendorf) (hn6 : 6 ≤ n)
    (hlen : n.zeckendorf.length = len + 1) (hj : n.zeckendorf.dropLast.getLast? = some j) :
    quetQJump n ↔ len = 1 ∨ (2 ≤ len ∧ Even j) := by
  unfold quetQJump; rw [quetP_iff_of_two_mem h2 hlen hj, hlen]
  simp only [h2, hn6, three_notMem_of_two_mem h2, false_and, and_false, or_false, and_true]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (by omega)) Or.inr,
    fun h ↦ h.elim (fun h1 ↦ Or.inl (by omega)) Or.inr⟩
private lemma quetQJump_iff_of_three_mem {n j len : ℕ} (h3 : 3 ∈ n.zeckendorf)
    (hlen : n.zeckendorf.length = len + 1) (hj : n.zeckendorf.dropLast.getLast? = some j) :
    quetQJump n ↔ 2 ≤ len ∧ Odd j := by
  unfold quetQJump quetP; rw [hlen, hj]
  simp only [two_notMem_of_three_mem h3, false_and, and_false, false_or, h3, Option.mem_def,
    Option.some.injEq, forall_eq', true_and]
  exact ⟨fun ⟨h, o⟩ ↦ ⟨by omega, o⟩, fun ⟨h, o⟩ ↦ ⟨by omega, o⟩⟩
private lemma quetFlat_iff_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    quetFlat n ↔ quetP n ∨ quetCaseB n := by
  have hne := zeckendorf_ne_nil_of_pos (by omega : 1 ≤ n)
  set pref := n.zeckendorf.dropLast; set k₀ := n.zeckendorf.getLast hne
  have hsplit : pref ++ [k₀] = n.zeckendorf := List.dropLast_append_getLast hne
  have hk0 : 2 ≤ k₀ := (isZeckendorfRep_zeckendorf n).two_le_of_mem (List.getLast_mem hne)
  have hsub := zeckendorf_sub_one (show 1 ≤ n by omega)
  change (n - 1).zeckendorf = pref ++ (fib k₀ - 1).zeckendorf at hsub
  have hfl : quetFlat n ↔ quetP n ∨ (2 ∈ (n - 1).zeckendorf ∧ ¬ quetP (n - 1)) := by
    unfold quetFlat; simp [show n ≠ 3 by omega, show 4 ≤ n by omega]
  rw [hfl]
  by_cases hk2 : k₀ = 2
  · have h2n := (mem_iff_getLast_eq_of_le_three (by omega) (by decide)).mpr hk2
    have hnot2m : 2 ∉ (n - 1).zeckendorf := fun h2m ↦
      two_notMem_succ_of_two_mem h2m (by simpa [show n - 1 + 1 = n by omega] using h2n)
    have hnotB : ¬ quetCaseB n := fun hb ↦ three_notMem_of_two_mem h2n hb.2.1
    simp [hnot2m, hnotB]
  have hnotP : ¬ quetP n := fun hp ↦ not_mem_of_getLast_ne (by omega) (by decide) hk2 hp.2.1
  by_cases hk3 : k₀ = 3
  · have h3n := (mem_iff_getLast_eq_of_le_three (by omega) le_rfl).mpr hk3
    have hsub3 : (n - 1).zeckendorf = pref ++ [2] := by
      simpa [hk3, show (fib 3 - 1).zeckendorf = [2] from zeck_one] using hsub
    have h2m : 2 ∈ (n - 1).zeckendorf := by rw [hsub3]; simp
    have hpref_ne : pref ≠ [] := pref_ne_nil_of_sum_gt (by omega) hk3 (by change 2 < n; omega)
    have hp1 : 1 ≤ pref.length := List.length_pos_iff.mpr hpref_ne
    have hlen_n : n.zeckendorf.length = pref.length + 1 := by
      rw [← hsplit, List.length_append]; simp
    have hlen_m : (n - 1).zeckendorf.length = pref.length + 1 := by
      rw [hsub3, List.length_append]; simp
    obtain ⟨j, hj⟩ : ∃ j, pref.getLast? = some j := ⟨_, List.getLast?_eq_some_getLast hpref_ne⟩
    have hjm : (n - 1).zeckendorf.dropLast.getLast? = some j := by
      rw [hsub3, List.dropLast_concat, hj]
    rw [quetP_iff_of_two_mem h2m hlen_m hjm, quetCaseB_iff_of_three_mem h3n hlen_n hj hp1]
    simp only [hnotP, false_or, h2m, true_and]; have hpar := Nat.not_even_iff_odd (n := j)
    exact ⟨fun h ↦ if h1 : pref.length = 1 then Or.inl h1
      else Or.inr (hpar.mp fun he ↦ h ⟨by omega, he⟩),
      fun h ⟨h2, he⟩ ↦ h.elim (fun h1 ↦ by omega) fun ho ↦ hpar.mpr ho he⟩
  have hnotB : ¬ quetCaseB n := fun hb ↦ not_mem_of_getLast_ne (by omega) le_rfl hk3 hb.2.1
  refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim (h.elim hnotP hnotB)⟩
  rcases h with hp | ⟨h2m, hnp⟩; · exact hnotP hp
  rcases Nat.even_or_odd' k₀ with ⟨r, hr | hr⟩
  · rw [hr, zeckendorf_fib_two_mul_sub_one (by omega)] at hsub; rw [hsub, List.mem_append] at h2m
    rcases h2m with h2p | h2r
    · have := getLast_lt_of_mem_dropLast (by omega) h2p; omega
    · rw [List.mem_reverse, List.mem_map] at h2r; rcases h2r with ⟨i, _, hi⟩; omega
  · obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
    rw [hr, zeckendorf_fib_two_mul_add_five_sub_one, ← List.append_assoc] at hsub
    have hlen := one_le_length_pref_append (n := n) (k₀ := 5) (m := m) (by omega) id
      (fun i ↦ 2 * i + 6) (fun hm0 ↦ by change k₀ = 5; omega) (by change 5 < n; omega)
    rw [List.map_id] at hlen; exact hnp (quetP_of_append_four_two hsub hlen)
private lemma fibSuccShift_sub_one_both {n : ℕ} (hn : 6 ≤ n) :
    (quetQJump (fibSuccShift n - 1) ↔ ¬ (quetP n ∨ quetCaseB n)) ∧
      ((quetP (fibSuccShift n - 1) ∨ quetCaseB (fibSuccShift n - 1)) ↔ ¬ quetQJump n) := by
  have hne := zeckendorf_ne_nil_of_pos (by omega : 1 ≤ n)
  set pref := n.zeckendorf.dropLast; set k₀ := n.zeckendorf.getLast hne
  have hsplit : pref ++ [k₀] = n.zeckendorf := List.dropLast_append_getLast hne
  have hk0 : 2 ≤ k₀ := (isZeckendorfRep_zeckendorf n).two_le_of_mem (List.getLast_mem hne)
  set s := fibSuccShift n - 1
  have hs6 : 6 ≤ s := by have := fibSuccShift_le_iff.mpr hn; rw [fibSuccShift_six] at this; omega
  have hzs := zeckendorf_fibSuccShift_sub_one (show 1 ≤ n by omega)
  change s.zeckendorf = pref.map (· + 1) ++ (fib (k₀ + 1) - 1).zeckendorf at hzs
  have hlen_n : n.zeckendorf.length = pref.length + 1 := by rw [← hsplit, List.length_append]; simp
  by_cases hk2 : k₀ = 2
  · have hzs2 : s.zeckendorf = pref.map (· + 1) ++ [2] := by
      simpa [hk2, show (fib 3 - 1).zeckendorf = [2] from zeck_one] using hzs
    have h2s : 2 ∈ s.zeckendorf := by rw [hzs2]; simp
    have h2n := (mem_iff_getLast_eq_of_le_three (by omega) (by decide)).mpr hk2
    have hpref_ne : pref ≠ [] := pref_ne_nil_of_sum_gt (by omega) hk2 (by change 1 < n; omega)
    have hlen_s : s.zeckendorf.length = pref.length + 1 := by rw [hzs2, List.length_append]; simp
    obtain ⟨j, hj⟩ : ∃ j, pref.getLast? = some j := ⟨_, List.getLast?_eq_some_getLast hpref_ne⟩
    have hjs : s.zeckendorf.dropLast.getLast? = some (j + 1) := by
      rw [hzs2, List.dropLast_concat, List.getLast?_map, hj]; rfl
    rw [quetQJump_iff_of_two_mem h2s hs6 hlen_s hjs, quetP_iff_of_two_mem h2n hlen_n hj,
      quetP_iff_of_two_mem h2s hlen_s hjs, quetQJump_iff_of_two_mem h2n hn hlen_n hj]
    simp only [show ¬ quetCaseB n from fun hb ↦ three_notMem_of_two_mem h2n hb.2.1,
      show ¬ quetCaseB s from fun hb ↦ three_notMem_of_two_mem h2s hb.2.1, or_false,
      Nat.even_add_one]
    have hp1 : 1 ≤ pref.length := List.length_pos_iff.mpr hpref_ne
    refine ⟨⟨fun h ⟨_, he⟩ ↦ h.elim (fun h1 ↦ by omega) fun ⟨_, hne⟩ ↦ hne he, fun h ↦
      if h1 : pref.length = 1 then Or.inl h1 else Or.inr ⟨by omega, fun he ↦ h ⟨by omega, he⟩⟩⟩,
      ⟨fun ⟨_, hne⟩ h ↦ h.elim (fun h1 ↦ by omega) fun ⟨_, he⟩ ↦ hne he, fun h ↦
        ⟨by by_contra hlt; exact h (Or.inl (by omega)),
          fun he ↦ h (Or.inr ⟨by by_contra hlt; exact h (Or.inl (by omega)), he⟩)⟩⟩⟩
  by_cases hk3 : k₀ = 3
  · have hzs3 : s.zeckendorf = pref.map (· + 1) ++ [3] := by
      simpa [hk3, show (fib 4 - 1).zeckendorf = [3] from zeck_two] using hzs
    have h3s : 3 ∈ s.zeckendorf := by rw [hzs3]; simp
    have h3n := (mem_iff_getLast_eq_of_le_three (by omega) le_rfl).mpr hk3
    have hpref_ne : pref ≠ [] := pref_ne_nil_of_sum_gt (by omega) hk3 (by change 2 < n; omega)
    have hp1 : 1 ≤ pref.length := List.length_pos_iff.mpr hpref_ne
    have hlen_s : s.zeckendorf.length = pref.length + 1 := by rw [hzs3, List.length_append]; simp
    obtain ⟨j, hj⟩ : ∃ j, pref.getLast? = some j := ⟨_, List.getLast?_eq_some_getLast hpref_ne⟩
    have hjs : s.zeckendorf.dropLast.getLast? = some (j + 1) := by
      rw [hzs3, List.dropLast_concat, List.getLast?_map, hj]; rfl
    rw [quetQJump_iff_of_three_mem h3s hlen_s hjs, quetCaseB_iff_of_three_mem h3n hlen_n hj hp1,
      quetCaseB_iff_of_three_mem h3s hlen_s hjs hp1, quetQJump_iff_of_three_mem h3n hlen_n hj]
    simp only [show ¬ quetP n from fun hp ↦ two_notMem_of_three_mem h3n hp.2.1,
      show ¬ quetP s from fun hp ↦ two_notMem_of_three_mem h3s hp.2.1, false_or, Nat.odd_add_one]
    refine ⟨⟨fun ⟨_, hno⟩ h ↦ h.elim (fun h1 ↦ by omega) hno, fun h ↦
      ⟨by by_contra hlt; exact h (Or.inl (by omega)), fun ho ↦ h (Or.inr ho)⟩⟩,
      ⟨fun h ⟨_, ho⟩ ↦ h.elim (fun h1 ↦ by omega) fun hno ↦ hno ho,
        fun h ↦ if h1 : pref.length = 1 then Or.inl h1 else Or.inr fun ho ↦ h ⟨by omega, ho⟩⟩⟩
  have hnot2n := not_mem_of_getLast_ne (by omega) (by decide) hk2
  have hnot3n := not_mem_of_getLast_ne (by omega) le_rfl hk3
  have hnotQn : ¬ quetQJump n := by
    rintro (⟨_, h2, _⟩ | hp | ⟨_, h3, _⟩) <;>
      [exact hnot2n h2; exact hnot2n hp.2.1; exact hnot3n h3]
  simp only [show ¬ quetP n from fun hp ↦ hnot2n hp.2.1,
    show ¬ quetCaseB n from fun hb ↦ hnot3n hb.2.1, hnotQn, or_self, not_false_eq_true, iff_true]
  rcases Nat.even_or_odd' k₀ with ⟨r, hr | hr⟩
  · obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
    rw [hr, zeckendorf_fib_two_mul_add_five_sub_one, ← List.append_assoc] at hzs
    have hlen := one_le_length_pref_append (n := n) (k₀ := 4) (m := m) (by omega) (· + 1)
      (fun i ↦ 2 * i + 6) (fun hm0 ↦ by change k₀ = 4; omega) (by change 3 < n; omega)
    have hps := quetP_of_append_four_two hzs hlen; exact ⟨Or.inr (Or.inl hps), Or.inl hps⟩
  · obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
    rw [show k₀ + 1 = 2 * (m + 3) by omega, zeckendorf_fib_two_mul_add_six_sub_one,
      ← List.append_assoc] at hzs
    have hlen := one_le_length_pref_append (n := n) (k₀ := 5) (m := m) (by omega) (· + 1)
      (fun i ↦ 2 * i + 7) (fun hm0 ↦ by change k₀ = 5; omega) (by change 5 < n; omega)
    exact ⟨quetQJump_of_append_five_three hzs hlen, Or.inr (quetCaseB_of_append_five_three hzs)⟩

private lemma quetQJump_fibSuccShift_sub_one_iff {n : ℕ} (hn : 4 ≤ n) :
    quetQJump (fibSuccShift n - 1) ↔ ¬ quetFlat n := by
  by_cases hn4 : n = 4
  · subst hn4; rw [fibSuccShift_four]
    exact iff_of_true (Or.inl ⟨by rw [zeck_six]; rfl, by rw [zeck_six]; simp, le_rfl⟩)
      (by unfold quetFlat quetP; rw [zeck_four, show 4 - 1 = 3 by rfl, zeck_three]; decide)
  by_cases hn5 : n = 5
  · subst hn5; rw [fibSuccShift_five]
    refine iff_of_false (by unfold quetQJump quetP; rw [zeck_seven]; decide) (not_not.mpr ?_)
    refine Or.inr ⟨by decide, Or.inr ⟨by rw [show 5 - 1 = 4 by rfl, zeck_four]; simp, ?_⟩⟩
    unfold quetP; rw [show 5 - 1 = 4 by rfl, zeck_four]; decide
  rw [quetFlat_iff_of_six_le (by omega)]; exact (fibSuccShift_sub_one_both (by omega)).1
private lemma quetFlat_fibSuccShift_sub_one_iff {y : ℕ} (hy : 5 ≤ y) :
    quetFlat (fibSuccShift y - 1) ↔ ¬ quetQJump y := by
  by_cases hy5 : y = 5
  · subst hy5; rw [fibSuccShift_five]
    refine iff_of_true ?_ (by unfold quetQJump quetP; rw [zeck_five]; decide)
    rw [quetFlat_iff_of_six_le (by decide)]
    exact Or.inr ⟨by rw [zeck_seven]; decide, by rw [zeck_seven]; simp,
      Or.inl (by rw [zeck_seven]; rfl)⟩
  have hs6 : 6 ≤ fibSuccShift y - 1 := by
    have := fibSuccShift_le_iff.mpr hy; rw [fibSuccShift_five] at this; omega
  rw [quetFlat_iff_of_six_le hs6]; exact (fibSuccShift_sub_one_both (by omega)).2
private lemma exists_fibSuccShift_sub_one_of_quetQJump {y : ℕ} (hy : 5 ≤ y) (hq : quetQJump y) :
    ∃ x, 4 ≤ x ∧ fibSuccShift x - 1 = y := by
  rcases hq with ⟨_, h2, hy6⟩ | hp | ⟨_, h3, _⟩
  · refine ⟨fibPredShift y, ?_, by rw [fibSuccShift_fibPredShift_of_two_mem h2]; omega⟩
    have := fibPredShift_mono hy6; rw [fibPredShift_six] at this; omega
  · refine ⟨fibPredShift y, ?_, by rw [fibSuccShift_fibPredShift_of_two_mem hp.2.1]; omega⟩
    have := fibPredShift_mono (six_le_of_quetP hp); rw [fibPredShift_six] at this; omega
  · refine ⟨fibPredShift y + 1, ?_,
      by rw [fibSuccShift_fibPredShift_add_one_of_three_mem h3]; omega⟩
    have := fibPredShift_mono hy; rw [fibPredShift_five] at this; omega

private def bCand (n : ℕ) : ℕ := if n < 2 then n else hofstadterA (n - 2) + 2
private def aCand : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | m + 3 => (m + 2) * bCand (m + 3) - (m + 1) * bCand (m + 2)
private lemma bCand_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    bCand n = if quetP n then fibPredShift n else fibPredShift n + 1 := by
  simp only [bCand, show ¬ n < 2 by omega, ↓reduceIte]; exact hofstadterA_sub_two_add_two hn
private lemma bCand_mono : Monotone bCand := monotone_nat_of_le_succ fun n ↦ match n with
  | 0 => by simp [bCand] | 1 => by simp [bCand]
  | m + 2 => by
    simp only [bCand, show ¬ m + 2 < 2 by omega, show ¬ m + 3 < 2 by omega, ↓reduceIte,
      show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega]
    have := hofstadterA_mono (show m ≤ m + 1 by omega); omega
private lemma bCand_succ_eq_or {n : ℕ} (hn : 2 ≤ n) :
    bCand (n + 1) = bCand n ∨ bCand (n + 1) = bCand n + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [bCand, show ¬ m + 2 < 2 by omega, show ¬ m + 2 + 1 < 2 by omega, ↓reduceIte,
    show m + 2 - 2 = m by omega, show m + 2 + 1 - 2 = m + 1 by omega]
  rcases hofstadterA_succ_eq_or m with h | h <;> omega
private lemma bCand_eq_pred_iff {n : ℕ} (hn : 3 ≤ n) :
    bCand n = bCand (n - 1) ↔ quetFlat n := by
  by_cases hn3 : n = 3; · subst hn3; exact iff_of_true (by simp [bCand]) (Or.inl rfl)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, bCand_of_three_le (by omega), bCand_of_three_le (by omega)]
  have hfl : quetFlat (m + 1) ↔ quetP (m + 1) ∨ (2 ∈ m.zeckendorf ∧ ¬ quetP m) := by
    unfold quetFlat; simp [show m + 1 ≠ 3 by omega, show 4 ≤ m + 1 by omega]
  rw [hfl]
  by_cases h2 : 2 ∈ m.zeckendorf
  · have hnotP : ¬ quetP (m + 1) := fun hp ↦ two_notMem_succ_of_two_mem h2 hp.2.1
    rw [fibPredShift_add_one_of_two_mem h2]; simp only [hnotP, ↓reduceIte, false_or, h2, true_and]
    split_ifs with hpm <;>
      [exact iff_of_false (by omega) (not_not.mpr hpm); exact iff_of_true rfl hpm]
  · have hnotPm : ¬ quetP m := fun hp ↦ h2 hp.2.1
    rw [fibPredShift_add_one_of_two_notMem h2]
    simp only [hnotPm, ↓reduceIte, h2, false_and, or_false]
    split_ifs with hp1 <;> [exact iff_of_true rfl hp1; exact iff_of_false (by omega) hp1]
private lemma aCand_eq_bCand_of_flat {n : ℕ} (hn : 3 ≤ n) (hf : quetFlat n) :
    aCand n = bCand n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hbe : bCand (m + 3) = bCand (m + 2) := by
    simpa [show m + 3 - 1 = m + 2 by omega] using (bCand_eq_pred_iff hn).mpr hf
  dsimp only [aCand]; rw [hbe]
  have : (m + 2) * bCand (m + 2) = (m + 1) * bCand (m + 2) + bCand (m + 2) := by ring
  omega
private lemma aCand_eq_fibSuccShift_sub_one_of_not_flat {n : ℕ} (hn : 4 ≤ n) (hnf : ¬ quetFlat n) :
    aCand n = fibSuccShift n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
  have hstep : bCand (m + 3) = bCand (m + 2) + 1 :=
    (bCand_succ_eq_or (show 2 ≤ m + 2 by omega)).resolve_left fun h ↦
      hnf ((bCand_eq_pred_iff (by omega)).mp (by simpa using h))
  have hb3 : bCand (m + 3) = fibPredShift (m + 3) + 1 := by
    rw [bCand_of_three_le (by omega)]
    simp [show ¬ quetP (m + 3) from fun hp ↦ hnf (Or.inr ⟨hn, Or.inl hp⟩)]
  have hb2 : bCand (m + 2) = fibPredShift (m + 3) := by omega
  have hfs := fibSuccShift_eq_add_fibPredShift (m + 3); dsimp only [aCand]; rw [hb3, hb2]
  have : (m + 2) * (fibPredShift (m + 3) + 1) =
      (m + 1) * fibPredShift (m + 3) + (m + 2 + fibPredShift (m + 3)) := by ring
  omega
private lemma fibSuccShift_aCand_sub_one_of_flat {n : ℕ} (hn : 6 ≤ n) (hf : quetFlat n) :
    fibSuccShift (aCand n) - 1 = n := by
  rw [aCand_eq_bCand_of_flat (by omega) hf, bCand_of_three_le (by omega)]
  rcases (quetFlat_iff_of_six_le hn).mp hf with hp | hb
  · simp only [hp, ↓reduceIte]; rw [fibSuccShift_fibPredShift_of_two_mem hp.2.1]; omega
  · simp only [show ¬ quetP n from fun hp ↦ two_notMem_of_three_mem hb.2.1 hp.2.1, ↓reduceIte]
    rw [fibSuccShift_fibPredShift_add_one_of_three_mem hb.2.1]; omega
private lemma aCand_small_values :
    aCand 0 = 0 ∧ aCand 1 = 1 ∧ aCand 2 = 2 ∧ aCand 3 = 3 ∧ aCand 4 = 6 ∧ aCand 5 = 4 := by
  have hb : bCand 2 = 3 ∧ bCand 3 = 3 ∧ bCand 4 = 4 ∧ bCand 5 = 4 := by simp [bCand]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> simp [aCand, hb]
private lemma five_le_aCand_of_six_le {n : ℕ} (hn : 6 ≤ n) : 5 ≤ aCand n := by
  by_cases hf : quetFlat n
  · rw [aCand_eq_bCand_of_flat (by omega) hf]
    have hb6 : bCand 6 = 5 := by simp [bCand]
    exact hb6 ▸ bCand_mono hn
  · rw [aCand_eq_fibSuccShift_sub_one_of_not_flat (by omega) hf]
    have := fibSuccShift_le_iff.mpr hn; rw [fibSuccShift_six] at this; omega
private lemma aCand_ne_of_lt_six_le {n₁ n₂ : ℕ} (h1 : n₁ < 6) (h2 : 6 ≤ n₂) :
    aCand n₁ ≠ aCand n₂ := fun heq ↦ by
  have hge5 := five_le_aCand_of_six_le h2
  rcases aCand_small_values with ⟨h0, h1v, h2v, h3v, h4v, h5v⟩
  interval_cases n₁ <;> try omega
  have ha2 : aCand n₂ = 6 := by omega
  by_cases hf2 : quetFlat n₂
  · have hfs := fibSuccShift_aCand_sub_one_of_flat h2 hf2
    rw [ha2, fibSuccShift_six] at hfs; obtain rfl : n₂ = 9 := by omega
    unfold quetFlat quetP at hf2; rw [zeck_nine, show 9 - 1 = 8 by rfl, zeck_eight] at hf2
    simp at hf2
  · rw [aCand_eq_fibSuccShift_sub_one_of_not_flat (by omega) hf2] at ha2
    have := fibSuccShift_le_iff.mpr h2; rw [fibSuccShift_six] at this; omega
private lemma aCand_ne_of_flat_not_flat {n₁ n₂ : ℕ} (h1 : 6 ≤ n₁) (h2 : 6 ≤ n₂)
    (hf1 : quetFlat n₁) (hf2 : ¬ quetFlat n₂) : aCand n₁ ≠ aCand n₂ := fun heq ↦ by
  have hq : quetQJump (aCand n₂) := by
    rw [aCand_eq_fibSuccShift_sub_one_of_not_flat (by omega) hf2]
    exact (quetQJump_fibSuccShift_sub_one_iff (by omega)).mpr hf2
  have hnq : ¬ quetQJump (aCand n₁) := by
    rw [← quetFlat_fibSuccShift_sub_one_iff (five_le_aCand_of_six_le h1),
      fibSuccShift_aCand_sub_one_of_flat h1 hf1]; exact hf1
  exact hnq (heq ▸ hq)
private lemma aCand_injective : Function.Injective aCand := fun n₁ n₂ heq ↦ by
  rcases lt_or_ge n₁ 6 with h1 | h1 <;> rcases lt_or_ge n₂ 6 with h2 | h2
  · rcases aCand_small_values with ⟨h0, h1v, h2v, h3v, h4v, h5v⟩
    interval_cases n₁ <;> interval_cases n₂ <;> simp_all
  · exact False.elim (aCand_ne_of_lt_six_le h1 h2 heq)
  · exact False.elim (aCand_ne_of_lt_six_le h2 h1 heq.symm)
  · by_cases hf1 : quetFlat n₁ <;> by_cases hf2 : quetFlat n₂
    · have hs1 := fibSuccShift_aCand_sub_one_of_flat h1 hf1
      have hs2 := fibSuccShift_aCand_sub_one_of_flat h2 hf2; rw [heq] at hs1; omega
    · exact False.elim (aCand_ne_of_flat_not_flat h1 h2 hf1 hf2 heq)
    · exact False.elim (aCand_ne_of_flat_not_flat h2 h1 hf2 hf1 heq.symm)
    · rw [aCand_eq_fibSuccShift_sub_one_of_not_flat (by omega) hf1,
        aCand_eq_fibSuccShift_sub_one_of_not_flat (by omega) hf2] at heq
      have := le_fibSuccShift n₁; have := le_fibSuccShift n₂
      exact fibSuccShift_injective (by omega)
private lemma aCand_surjective : Function.Surjective aCand := fun y ↦ by
  rcases lt_or_ge y 5 with hy | hy
  · rcases aCand_small_values with ⟨h0, h1, h2, h3, _, h5⟩
    interval_cases y <;> [exact ⟨0, h0⟩; exact ⟨1, h1⟩; exact ⟨2, h2⟩; exact ⟨3, h3⟩; exact ⟨5, h5⟩]
  · by_cases hq : quetQJump y
    · obtain ⟨x, hx4, hxy⟩ := exists_fibSuccShift_sub_one_of_quetQJump hy hq
      have hnf : ¬ quetFlat x := (quetQJump_fibSuccShift_sub_one_iff hx4).mp (hxy.symm ▸ hq)
      exact ⟨x, by rw [aCand_eq_fibSuccShift_sub_one_of_not_flat hx4 hnf, hxy]⟩
    · set s := fibSuccShift y - 1
      have hs6 : 6 ≤ s := by
        have := fibSuccShift_le_iff.mpr hy; rw [fibSuccShift_five] at this; omega
      have heq :=
        fibSuccShift_aCand_sub_one_of_flat hs6 ((quetFlat_fibSuccShift_sub_one_iff hy).mpr hq)
      have := le_fibSuccShift (aCand s); have := five_le_aCand_of_six_le hs6
      have := le_fibSuccShift y; exact ⟨s, fibSuccShift_injective (by omega)⟩
private lemma sum_aCand_eq {n : ℕ} (hn : 2 ≤ n) :
    ∑ i ∈ Finset.Icc 0 n, aCand i = (n - 1) * bCand n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    have hb2 : bCand 2 = 3 := by simp [bCand]
    rw [show 0 + 2 = 2 by rfl, sum_Icc_zero_succ, sum_Icc_zero_succ]; simp [aCand, hb2]
  | succ k ih =>
    have hle : (k + 1) * bCand (k + 2) ≤ (k + 2) * bCand (k + 3) :=
      Nat.mul_le_mul (Nat.le_succ _) (bCand_mono (Nat.le_succ _))
    have hih : ∑ i ∈ Finset.Icc 0 (k + 2), aCand i = (k + 1) * bCand (k + 2) := by
      simpa [show k + 2 - 1 = k + 1 by omega] using ih (by omega)
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, sum_Icc_zero_succ, hih,
      show k + 2 + 1 - 1 = k + 2 by omega]
    change (k + 1) * bCand (k + 2) + ((k + 2) * bCand (k + 3) - (k + 1) * bCand (k + 2)) =
      (k + 2) * bCand (k + 3); omega
private lemma bCand_le_sub_one {n : ℕ} (hn : 5 ≤ n) : bCand n ≤ n - 1 := by
  have hfp : fibPredShift n + 2 ≤ n := by
    by_cases h2 : 2 ∈ n.zeckendorf
    · have hn6 : 6 ≤ n := by
        by_contra hlt; obtain rfl : n = 5 := by omega
        exact absurd (zeck_five ▸ h2) (by decide)
      have hfs := fibSuccShift_fibPredShift_of_two_mem h2
      rw [fibSuccShift_eq_add_fibPredShift] at hfs
      have hge4 : 4 ≤ fibPredShift n := by
        have := fibPredShift_mono hn6; rw [fibPredShift_six] at this; omega
      have := fibPredShift_mono hge4; rw [fibPredShift_four] at this; omega
    · have hfs := fibSuccShift_fibPredShift_of_two_notMem h2
      rw [fibSuccShift_eq_add_fibPredShift] at hfs
      have hge3 : 3 ≤ fibPredShift n := by
        have := fibPredShift_mono hn; rw [fibPredShift_five] at this; omega
      have := fibPredShift_mono hge3; rw [fibPredShift_three] at this; omega
  rw [bCand_of_three_le (by omega)]; split_ifs <;> omega
private lemma aCand_eq_add_bCand_pred_of_not_flat {k : ℕ} (hk : 4 ≤ k) (hnf : ¬ quetFlat k) :
    bCand k = bCand (k - 1) + 1 ∧ aCand k = (k - 1) + bCand (k - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ k by omega)
  have hstep : bCand (r + 3) = bCand (r + 2) + 1 :=
    (bCand_succ_eq_or (show 2 ≤ r + 2 by omega)).resolve_left fun h ↦
      hnf ((bCand_eq_pred_iff (by omega)).mp (by simpa using h))
  have : (r + 2) * (bCand (r + 2) + 1) = (r + 1) * bCand (r + 2) + (r + 2 + bCand (r + 2)) := by
    ring
  refine ⟨by simpa [show r + 3 - 1 = r + 2 by omega] using hstep, ?_⟩
  dsimp only [aCand]; rw [hstep]; simp only [show r + 3 - 1 = r + 2 by omega]; omega
private lemma quetA_eq_aCand (n : ℕ) : quetA n = aCand n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rcases lt_or_ge m 6 with hm6 | hm6
    · rcases aCand_small_values with ⟨h0, h1, h2, h3, h4, h5⟩
      interval_cases m <;>
        [exact h0.symm ▸ quetA_zero; exact h1.symm ▸ quetA_one;
         exact h2.symm ▸ quetA_of_table6 (by decide) rfl;
         exact h3.symm ▸ quetA_of_table6 (by decide) rfl;
         exact h4.symm ▸ quetA_of_table6 (by decide) rfl;
         exact h5.symm ▸ quetA_of_table6 (by decide) rfl]
    · have hsum : ∑ i ∈ Finset.Icc 0 (m - 1), quetA i = (m - 2) * bCand (m - 1) := by
        rw [Finset.sum_congr rfl fun i hi ↦ ih i (by have := (Finset.mem_Icc.mp hi).2; omega),
          sum_aCand_eq (by omega)]; simp [show m - 1 - 1 = m - 2 by omega]
      have hsum_full : (m - 2) * bCand (m - 1) + aCand m = (m - 1) * bCand m := by
        have hs := sum_aCand_eq (show 2 ≤ m by omega)
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ m by omega)
        rw [show r + 3 = (r + 2) + 1 by omega, sum_Icc_zero_succ, sum_aCand_eq (by omega)] at hs
        simpa [show r + 2 + 1 - 1 = r + 2 by omega, show r + 2 + 1 - 2 = r + 1 by omega] using hs
      rw [quetA_eq_iff (by omega)]
      refine ⟨fun i hi ↦ by rw [ih i hi]; exact aCand_injective.ne (by omega),
        by rw [hsum, hsum_full]; exact dvd_mul_right _ _, fun y hy ↦ ?_⟩
      by_cases hdvd : (m - 1) ∣ ((∑ i ∈ Finset.Icc 0 (m - 1), quetA i) + y)
      · left; rw [hsum] at hdvd
        have hdvd_diff : (m - 1) ∣ (aCand m - y) := by
          rw [← show ((m - 2) * bCand (m - 1) + aCand m) -
              ((m - 2) * bCand (m - 1) + y) = aCand m - y by omega]
          exact Nat.dvd_sub (hsum_full ▸ dvd_mul_right _ _) hdvd
        obtain ⟨q, hq⟩ := hdvd_diff
        have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq; omega
        by_cases hf : quetFlat m
        · have hle : aCand m ≤ m - 1 := by
            rw [aCand_eq_bCand_of_flat (by omega) hf]; exact bCand_le_sub_one (by omega)
          have := Nat.le_mul_of_pos_right (m - 1) hq_pos
          exact ⟨0, by omega, by rw [show y = 0 by omega, quetA_zero]⟩
        · obtain ⟨_, ha_eq⟩ := aCand_eq_add_bCand_pred_of_not_flat (by omega) hf
          have hb_lt : bCand (m - 1) < m - 1 := by
            have := bCand_le_sub_one (show 5 ≤ m - 1 by omega); omega
          have hq1 : q = 1 := by
            by_contra hne1; have := Nat.mul_le_mul_left (m - 1) (show 2 ≤ q by omega); omega
          have hy_eq : y = bCand (m - 1) := by rw [hq1, mul_one] at hq; omega
          obtain ⟨k, hk⟩ := aCand_surjective (bCand (m - 1))
          have hk_lt : k < m := by
            by_contra hge; push Not at hge
            by_cases hfk : quetFlat k
            · have := aCand_eq_bCand_of_flat (by omega) hfk; have := bCand_mono hge; omega
            · obtain ⟨_, hak⟩ := aCand_eq_add_bCand_pred_of_not_flat (by omega) hfk
              have := bCand_mono (show m - 1 ≤ k - 1 by omega); omega
          exact ⟨k, hk_lt, by rw [ih k hk_lt, hk, hy_eq]⟩
      · exact Or.inr hdvd
private lemma quetB_eq_bCand (n : ℕ) : quetB n = bCand n := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [quetB_def, bCand]
  · rw [quetB_of_two_le hn, Finset.sum_congr rfl fun i _ ↦ quetA_eq_aCand i, sum_aCand_eq hn]
    exact Nat.mul_div_cancel_left _ (by omega)

/-- For all `2 ≤ n`, Quet's mean sequence satisfies `quetB n = hofstadterA (n - 2) + 2`. -/
theorem quetB_eq_hofstadterA_sub_two_add_two {n : ℕ} (hn : 2 ≤ n) :
    quetB n = hofstadterA (n - 2) + 2 := by
  rw [quetB_eq_bCand, bCand]; simp only [show ¬ n < 2 by omega, ↓reduceIte]
/-- Closed-form Zeckendorf evaluation of `quetB n` for `3 ≤ n`. -/
theorem quetB_eq_zeckendorf_ite {n : ℕ} (hn : 3 ≤ n) :
    quetB n =
      if 3 ≤ n.zeckendorf.length ∧ 2 ∈ n.zeckendorf ∧
          ∀ k ∈ (n.zeckendorf.dropLast).getLast?, Even k
      then fibPredShift n else fibPredShift n + 1 := by
  rw [quetB_eq_bCand, bCand_of_three_le hn]; rfl
/-- Pure Zeckendorf closed-form evaluation of `quetA n` for `4 ≤ n`. -/
theorem quetA_eq_zeckendorf_ite {n : ℕ} (hn : 4 ≤ n) :
    quetA n =
      if 3 ≤ n.zeckendorf.length ∧ 2 ∈ n.zeckendorf ∧
          ∀ k ∈ (n.zeckendorf.dropLast).getLast?, Even k
      then fibPredShift n
      else if 2 ≤ n.zeckendorf.length ∧ 3 ∈ n.zeckendorf ∧
          (n.zeckendorf.length = 2 ∨ ∀ k ∈ (n.zeckendorf.dropLast).getLast?, Odd k)
      then fibPredShift n + 1
      else if n = 5 then 4 else fibSuccShift n - 1 := by
  rw [quetA_eq_aCand]
  by_cases hn4 : n = 4
  · subst hn4; rw [aCand_small_values.2.2.2.2.1, zeck_four, fibSuccShift_four]; decide
  by_cases hn5 : n = 5
  · subst hn5; rw [aCand_small_values.2.2.2.2.2, zeck_five]; decide
  have hn6 : 6 ≤ n := by omega
  split_ifs with hp hb
  · have hp' : quetP n := hp
    rw [aCand_eq_bCand_of_flat (by omega) ((quetFlat_iff_of_six_le hn6).mpr (Or.inl hp')),
      bCand_of_three_le (by omega)]; simp only [hp', ↓reduceIte]
  · have hp' : ¬ quetP n := hp; have hb' : quetCaseB n := hb
    rw [aCand_eq_bCand_of_flat (by omega) ((quetFlat_iff_of_six_le hn6).mpr (Or.inr hb')),
      bCand_of_three_le (by omega)]; simp only [hp', ↓reduceIte]
  · exact aCand_eq_fibSuccShift_sub_one_of_not_flat hn
      fun hf ↦ ((quetFlat_iff_of_six_le hn6).mp hf).elim hp hb
/-- Inverse jump-branch characterization: if `4 ≤ n`, `fibSuccShift n = x + 1`, and `x` lies in
one of the three jump-image Zeckendorf classes, then `quetA n = x`. -/
theorem quetA_eq_fibSuccShift_sub_one_of_zeckendorf {n x : ℕ} (hn : 4 ≤ n)
    (hx : fibSuccShift n = x + 1)
    (hcond : (x.zeckendorf.length = 2 ∧ 2 ∈ x.zeckendorf ∧ 6 ≤ x) ∨
      (3 ≤ x.zeckendorf.length ∧ 2 ∈ x.zeckendorf ∧
        ∀ k ∈ (x.zeckendorf.dropLast).getLast?, Even k) ∨
      (3 ≤ x.zeckendorf.length ∧ 3 ∈ x.zeckendorf ∧
        ∀ k ∈ (x.zeckendorf.dropLast).getLast?, Odd k)) :
    quetA n = x := by
  have hx_eq : fibSuccShift n - 1 = x := by omega
  have hnf : ¬ quetFlat n := (quetQJump_fibSuccShift_sub_one_iff hn).mp (hx_eq.symm ▸ hcond)
  rw [quetA_eq_aCand, aCand_eq_fibSuccShift_sub_one_of_not_flat hn hnf, hx_eq]
/-- Injectivity of Quet's sequence `quetA`. -/
theorem quetA_injective : Function.Injective quetA := fun _ _ h ↦ by
  rw [quetA_eq_aCand, quetA_eq_aCand] at h; exact aCand_injective h
/-- Surjectivity of Quet's sequence `quetA` onto `ℕ`. -/
theorem quetA_surjective : Function.Surjective quetA := fun y ↦ by
  obtain ⟨n, hn⟩ := aCand_surjective y; exact ⟨n, by rw [quetA_eq_aCand, hn]⟩
/-- Quet's sequence `quetA` is a bijection from `ℕ` onto `ℕ`. -/
theorem quetA_bijective : Function.Bijective quetA := ⟨quetA_injective, quetA_surjective⟩
/-- Quet's sequence `quetA` bundled as a permutation `Equiv.Perm ℕ`. -/
noncomputable def quetAPerm : Equiv.Perm ℕ := Equiv.ofBijective quetA quetA_bijective
/-- Application formula `quetAPerm n = quetA n`. -/
@[simp] theorem quetAPerm_apply (n : ℕ) : quetAPerm n = quetA n := by
  rw [quetAPerm]; exact Equiv.ofBijective_apply quetA quetA_bijective n
/-- Initial nineteen values of `quetB` (`0 ≤ n ≤ 18`). -/
theorem quetB_table7_values : (List.range 19).map quetB =
    [0, 1, 3, 3, 4, 4, 5, 5, 6, 7, 7, 8, 8, 9, 10, 10, 11, 11, 12] := by
  have h17 : ((List.range 17).map hofstadterA).map (· + 2) =
      [3, 3, 4, 4, 5, 5, 6, 7, 7, 8, 8, 9, 10, 10, 11, 11, 12] := by
    have ht := congrArg (List.take 17) hofstadterA_table_values
    rw [← List.map_take, show (List.range 19).take 17 = List.range 17 by decide] at ht
    rw [ht]; decide
  rw [range_add_two_eq 17, List.map_cons, List.map_cons, List.map_map, quetB_zero, quetB_one]
  refine congrArg (0 :: 1 :: ·) ?_; rw [← h17, List.map_map]
  exact List.map_congr_left fun m _ ↦ by
    simpa [Function.comp_apply] using
      quetB_eq_hofstadterA_sub_two_add_two (show 2 ≤ m + 2 by omega)

end Papers.arxiv_2308_06544

end
