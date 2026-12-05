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

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# The Greedily-Defined Sequences of Avdispahić and Zejnulahi

This module formalizes Section 1 (lines 139–180) and Section 4 (lines 437–506) of Jeffrey Shallit,
*Proving properties of some greedily-defined integer recurrences via automata theory*
(`arXiv:2308.06544`), studying under standard Lean axioms the greedily-defined sequences
`(z(n))_{n ≥ 0}` (`OEIS A340510`) and `(m(n))_{n ≥ 0}` (`OEIS A005379`) of Avdispahić and
Zejnulahi (2020):

1. **Greedy definitions (`azZ`, `azM`)**: `azZ 0 = 0`, and for `n ≥ 1`, `azZ n` is the
   least natural number distinct from `azZ 0, ..., azZ (n - 1)` such that `n + 1` divides
   `∑_{2 ≤ i ≤ n} azZ i`; `azM n = (∑_{2 ≤ i ≤ n} azZ i) / (n + 1)`.
2. **Closed forms (`azM_eq_fibPredShift_sub`, `azZ_zeckendorf_cases`)**: identification of
   `azZ` and `azM` via `Nat.fibSuccShift`, `Nat.fibPredShift`, and golden-ratio Wythoff sequences.
3. **Theorem 3 `(a)`–`(h)` and boundary counterexamples**: Fibonacci, shifted-Fibonacci, Beatty,
   step-dichotomy, and bijectivity properties (`azZPerm`), with `ℕ`- and `ℤ`-floor forms.
4. **Synchronized automata**: the `18`-state `azZpDFA` (Figure 3) computing `azZ`, the `8`-state
   `azMpDFA` (Figure 4) computing `azM`, and Table 2 (`n = 0, ..., 19`).

## Main declarations

* `azZ`, `azZ_def`, `azZ_zero`, `azZ_one`, `azZ_ne_of_lt`, `dvd_sum_azZ`,
  `azZ_min`, `azM`, `azM_def`, `azM_zero`, `azM_one`, `mul_azM`,
  `azZ_eq_sub_mul_azM`, `azZ_intCast_eq_sub_mul_azM`, `azM_eq_fibPredShift_sub`,
  `azZ_zeckendorf_cases`.
* `azZ_fib`, `azZ_fib_two_counterexample`, `azZ_fib_sub_one`,
  `azZ_fib_four_sub_one_counterexample`, `azZ_of_eq_floor_goldenRatio_sq`,
  `azZ_intCast_of_eq_intFloor_goldenRatio_sq`, `azZ_of_eq_floor_goldenRatio`,
  `azZ_intCast_of_eq_intFloor_goldenRatio`, `azZ_floor_goldenRatio_one_counterexample`,
  `azZ_eq_azM_of_forall_ne`, `azZ_eq_add_of_exists_eq`, `azZ_surjective`,
  `azZ_injective`, `azZ_bijective`, `azZPerm`.
* `azZpDFA`, `computesZeckendorfFun_azZpDFA`, `azMpDFA`,
  `computesZeckendorfFun_azMpDFA`, `azZ_table2_values`, `azM_table2_values`.

## Source correspondence

* `venkat2.tex` (`arXiv:2308.06544`): Section 1 (lines 144–156)
  and Table 2: `azZ`, `azM`, `dvd_sum_azZ`, `mul_azM`,
  `azZ_eq_sub_mul_azM`, `azZ_table2_values`, `azM_table2_values`; Section 4, Figures 3 and 4:
  `azZpDFA`, `computesZeckendorfFun_azZpDFA`,
  `azMpDFA`, `computesZeckendorfFun_azMpDFA`; Theorem 3 `(a)`–`(h)` (lines 464–505):
  `azZ_fib`, `azZ_fib_sub_one`, `azZ_of_eq_floor_goldenRatio_sq`,
  `azZ_intCast_of_eq_intFloor_goldenRatio_sq`, `azZ_of_eq_floor_goldenRatio`,
  `azZ_intCast_of_eq_intFloor_goldenRatio`, `azZ_eq_azM_of_forall_ne`,
  `azZ_eq_add_of_exists_eq`, `azZ_surjective`, `azZ_injective`, `azZ_bijective`,
  `azZPerm`.

## Formalization Notes

Under `F_0 = 0, F_1 = 1, F_n = F_{n - 1} + F_{n - 2}` (`venkat2.tex`, line 193,
`arXiv:2308.06544`, matching `Nat.fib`), Theorem 3 `(a)`, `(b)`, and `(d)` (lines 467–476)
exhibit a one-step Fibonacci index shift discrepancy from the convention `f_1 = 1, f_2 = 2` of
Avdispahić and Zejnulahi (2020) (while the Walnut queries in lines 491–496 test `F_k ≥ 2`,
`F_k ≥ 5`, and `~$isfib(n)`): at `k = 2` in `(a)`, `z(F_2) = 1 ≠ 2 = F_3`
(`azZ_fib_two_counterexample`, repaired for `k ≥ 3` in `azZ_fib`); at `k = 4` in `(b)`,
`z(F_4 - 1) = 3 ≠ 1 = F_3 - 1` (`azZ_fib_four_sub_one_counterexample`, repaired for `k ≥ 5` in
`azZ_fib_sub_one`); at `k = 1, n = 1 = F_2` in `(d)`, `z(1) = 1 ≠ 2 = ⌊1 · φ^2⌋`
(`azZ_floor_goldenRatio_one_counterexample`, repaired with `i ≥ 2` in
`azZ_of_eq_floor_goldenRatio`).
-/

public section

namespace Papers.arxiv_2308_06544

open Automata Nat

/-! ### Genuine Greedy Definitions of `z(n)` and `m(n)` -/

private lemma exists_azZ_candidate (n : ℕ) (hn : 1 ≤ n) (prev : (i : ℕ) → i < n → ℕ) :
    ∃ x : ℕ, (∀ (i : ℕ) (hi : i < n), x ≠ prev i hi) ∧
      (n + 1) ∣ ((Finset.Icc 2 (n - 1)).attach.sum
        (fun j ↦ prev j.1 (by have := (Finset.mem_Icc.mp j.2).2; omega)) +
        if 2 ≤ n then x else 0) := by
  let S := (Finset.Icc 2 (n - 1)).attach.sum
    (fun j ↦ prev j.1 (by have := (Finset.mem_Icc.mp j.2).2; omega))
  let M := (Finset.range n).attach.sum (fun j ↦ prev j.1 (Finset.mem_range.mp j.2))
  let x := (n + 1) * (S + M + 1) - S
  have hmul : S + M + 1 ≤ (n + 1) * (S + M + 1) := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨x, fun i hi ↦ ?_, ?_⟩
  · have hle : prev i hi ≤ M := Finset.single_le_sum
      (f := fun j : {k // k ∈ Finset.range n} ↦ prev j.1 (Finset.mem_range.mp j.2))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_attach _ ⟨i, Finset.mem_range.mpr hi⟩)
    omega
  · by_cases h2 : 2 ≤ n
    · simp only [h2, ↓reduceIte]; refine ⟨S + M + 1, ?_⟩; dsimp only [x]; omega
    · obtain rfl : n = 1 := by omega
      have h0 : S = 0 := Finset.sum_eq_zero fun j _ ↦ by
        have := (Finset.mem_Icc.mp j.2).1; have := (Finset.mem_Icc.mp j.2).2; omega
      change (1 + 1) ∣ S + if 2 ≤ 1 then x else 0; rw [h0]; simp

/-- The Avdispahić–Zejnulahi greedy sequence `z(n)` (`OEIS A340510`): `azZ 0 = 0`, and for `1 ≤ n`,
`azZ n` is the least natural number `x` distinct from `azZ 0, ..., azZ (n - 1)` such that `n + 1`
divides `(∑ i ∈ Finset.Icc 2 (n - 1), azZ i) + (if 2 ≤ n then x else 0)`. -/
noncomputable def azZ (n : ℕ) : ℕ :=
  Nat.strongRec (fun m ih ↦ if hm : m = 0 then 0 else
    @Nat.find _ (Classical.decPred _) (exists_azZ_candidate m (Nat.pos_of_ne_zero hm) ih)) n

private lemma sum_attach_Icc_azZ (m : ℕ) :
    (Finset.Icc 2 m).attach.sum (fun j ↦ azZ j.1) = ∑ i ∈ Finset.Icc 2 m, azZ i :=
  Finset.sum_attach (Finset.Icc 2 m) azZ

/-- Base value `azZ 0 = 0`. -/
@[simp, grind =] theorem azZ_zero : azZ 0 = 0 := by rw [azZ, Nat.strongRec_eq]; rfl

private lemma azZ_succ_eq_find (m : ℕ) : azZ (m + 1) = @Nat.find _ (Classical.decPred _)
    (exists_azZ_candidate (m + 1) (Nat.succ_pos m) fun i _ ↦ azZ i) := by
  rw [azZ, Nat.strongRec_eq]; rfl
private lemma azZ_succ_spec (m : ℕ) : (∀ i < m + 1, azZ (m + 1) ≠ azZ i) ∧
    (m + 2) ∣ (∑ i ∈ Finset.Icc 2 m, azZ i + if 2 ≤ m + 1 then azZ (m + 1) else 0) := by
  have hspec := @Nat.find_spec _ (Classical.decPred _)
    (exists_azZ_candidate (m + 1) (Nat.succ_pos m) fun i _ ↦ azZ i)
  rw [← azZ_succ_eq_find m] at hspec
  exact ⟨fun i hi ↦ hspec.1 i hi, by simpa [sum_attach_Icc_azZ] using hspec.2⟩

/-- Every term `azZ n` avoids all earlier values `azZ i` (`i < n`). -/
theorem azZ_ne_of_lt {i n : ℕ} (hi : i < n) : azZ n ≠ azZ i := by
  cases n with | zero => omega | succ m => exact (azZ_succ_spec m).1 i hi
/-- For every natural number `n`, `n + 1` divides `∑ i ∈ Finset.Icc 2 n, azZ i`. -/
theorem dvd_sum_azZ (n : ℕ) : (n + 1) ∣ ∑ i ∈ Finset.Icc 2 n, azZ i := by
  rcases lt_or_ge n 2 with hn2 | hn2; · interval_cases n <;> simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hdvd := (azZ_succ_spec m).2; simp only [hn2, ↓reduceIte] at hdvd
  rwa [Finset.sum_Icc_succ_top (by omega)]
/-- Minimality of `azZ n` (`1 ≤ n`) among valid greedy candidates. -/
theorem azZ_min {n x : ℕ} (hn : 1 ≤ n) (hdistinct : ∀ i < n, x ≠ azZ i)
    (hdvd : (n + 1) ∣ (∑ i ∈ Finset.Icc 2 (n - 1), azZ i + if 2 ≤ n then x else 0)) :
    azZ n ≤ x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [azZ_succ_eq_find]
  exact @Nat.find_min' _ (Classical.decPred _)
    (exists_azZ_candidate (m + 1) (Nat.succ_pos m) fun i _ ↦ azZ i) x
    ⟨fun i hi ↦ hdistinct i hi, by simpa [sum_attach_Icc_azZ] using hdvd⟩
/-- Complete greedy characterization of `azZ`. -/
theorem azZ_def (n : ℕ) :
    (n = 0 ∧ azZ n = 0) ∨ (1 ≤ n ∧ (∀ i < n, azZ n ≠ azZ i) ∧
      ((n + 1) ∣ (∑ i ∈ Finset.Icc 2 (n - 1), azZ i + if 2 ≤ n then azZ n else 0)) ∧
      ∀ x : ℕ, (∀ i < n, x ≠ azZ i) →
        (n + 1) ∣ (∑ i ∈ Finset.Icc 2 (n - 1), azZ i + if 2 ≤ n then x else 0) → azZ n ≤ x) := by
  cases n with
  | zero => exact Or.inl ⟨rfl, azZ_zero⟩
  | succ m => exact Or.inr ⟨Nat.succ_pos m, fun i hi ↦ azZ_ne_of_lt hi,
      by simpa using (azZ_succ_spec m).2, fun x hdist hdvd ↦ azZ_min (Nat.succ_pos m) hdist hdvd⟩
/-- Evaluation `azZ 1 = 1` from the greedy recurrence (`Finset.Icc 2 1 = ∅`). -/
@[simp, grind =] theorem azZ_one : azZ 1 = 1 := by
  have hne : azZ 1 ≠ 0 := by simpa using azZ_ne_of_lt (i := 0) (n := 1) (by decide)
  have hle : azZ 1 ≤ 1 := azZ_min (by decide) (fun i hi ↦ by interval_cases i; simp) (by simp)
  omega
/-- The companion quotient sequence `m(n) := (∑_{2 ≤ i ≤ n} z(i)) / (n + 1)` (`OEIS A005379`). -/
noncomputable def azM (n : ℕ) : ℕ := (∑ i ∈ Finset.Icc 2 n, azZ i) / (n + 1)
/-- Definitional unfolding of `azM`. -/
theorem azM_def (n : ℕ) : azM n = (∑ i ∈ Finset.Icc 2 n, azZ i) / (n + 1) := by rw [azM]
/-- Base value `azM 0 = 0`. -/
@[simp, grind =] theorem azM_zero : azM 0 = 0 := by simp [azM_def]
/-- Initial value `azM 1 = 0`. -/
@[simp, grind =] theorem azM_one : azM 1 = 0 := by simp [azM_def]
/-- Exact division-free sum identity `(n + 1) * azM n = ∑ i ∈ Finset.Icc 2 n, azZ i`. -/
theorem mul_azM (n : ℕ) : (n + 1) * azM n = ∑ i ∈ Finset.Icc 2 n, azZ i :=
  Nat.mul_div_cancel' (dvd_sum_azZ n)
/-- Natural-number telescoping step `(n + 1) * azM n - n * azM (n - 1) = azZ n` for `2 ≤ n`. -/
theorem azZ_eq_sub_mul_azM {n : ℕ} (hn : 2 ≤ n) : (n + 1) * azM n - n * azM (n - 1) = azZ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have h1 := mul_azM (m + 1); have h2 := mul_azM m
  rw [Finset.sum_Icc_succ_top (by omega), ← h2] at h1; simpa using by omega
/-- Integer-cast telescoping step `((n : ℤ) + 1) * azM n - n * azM (n - 1) = azZ n` for `2 ≤ n`. -/
theorem azZ_intCast_eq_sub_mul_azM {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℤ) + 1) * (azM n : ℤ) - (n : ℤ) * (azM (n - 1) : ℤ) = (azZ n : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have h1 := congrArg (Nat.cast (R := ℤ)) (mul_azM (m + 1))
  have h2 := congrArg (Nat.cast (R := ℤ)) (mul_azM m)
  rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, ← h2] at h1; push_cast at h1 ⊢; linarith

/-! ### Zeckendorf–Wythoff Closed Forms and Bijectivity -/

private def OddFibM1 (n : ℕ) : Prop := ∃ k ≥ 1, n = fib (2 * k + 1) - 1
private def EvenFibM1 (n : ℕ) : Prop := ∃ k ≥ 1, n = fib (2 * k) - 1
private def IsExceptional (n : ℕ) : Prop :=
  n = 0 ∨ n = 1 ∨ (∃ k ≥ 3, n = fib k) ∨ (∃ k ≥ 5, n = fib k - 1)

private noncomputable def mStar (n : ℕ) : ℕ := by
  classical exact fibPredShift n - if OddFibM1 n then 1 else 0
private noncomputable def zStar (n : ℕ) : ℕ := by
  classical exact if n = 0 then 0 else if n = 1 then 1
    else if ∃ k ≥ 3, n = fib k then fibSuccShift n
    else if ∃ k ≥ 5, n = fib k - 1 then fibPredShift (n + 1) - 1
    else if ∀ j ∈ n.zeckendorf.getLast?, Even j then fibSuccShift n else fibPredShift n
private noncomputable def zStarInv (y : ℕ) : ℕ := by
  classical exact if y = 0 then 0 else if y = 1 then 1 else if y = 2 then 4
    else if ∃ m ≥ 4, y = fib m then fibPredShift y
    else if ∃ m ≥ 5, y = fib m - 1 then fibSuccShift (y + 1) - 1 else zStar y

private lemma fib_three_eq : fib 3 = 2 := by decide
private lemma fib_four_eq : fib 4 = 3 := by decide
private lemma fib_five_eq : fib 5 = 5 := by decide
private lemma two_le_fib_of_three_le {k : ℕ} (hk : 3 ≤ k) : 2 ≤ fib k := fib_three_eq ▸ fib_mono hk
private lemma three_le_fib_of_four_le {k : ℕ} (hk : 4 ≤ k) : 3 ≤ fib k := fib_four_eq ▸ fib_mono hk
private lemma five_le_fib_of_five_le {k : ℕ} (hk : 5 ≤ k) : 5 ≤ fib k := fib_five_eq ▸ fib_mono hk
private lemma fib_inj_of_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : fib a = fib b) :
    a = b := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha; obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  exact congrArg (· + 2) (fib_add_two_strictMono.injective h)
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

private lemma zStar_zero : zStar 0 = 0 := by simp [zStar]
private lemma zStar_one : zStar 1 = 1 := by simp [zStar]
private lemma zStar_fib {k : ℕ} (hk : 3 ≤ k) : zStar (fib k) = fib (k + 1) := by
  classical have := two_le_fib_of_three_le hk
  simp only [zStar, show fib k ≠ 0 by omega, show fib k ≠ 1 by omega,
    show ∃ m ≥ 3, fib k = fib m from ⟨k, hk, rfl⟩, ↓reduceIte]
  exact fibSuccShift_fib (by omega)
private lemma zStar_fib_sub_one {k : ℕ} (hk : 5 ≤ k) : zStar (fib k - 1) = fib (k - 1) - 1 := by
  classical have := five_le_fib_of_five_le hk
  have hnf : ¬ ∃ m ≥ 3, fib k - 1 = fib m := fun ⟨m, _, hm⟩ ↦ fib_sub_one_ne_fib hk m hm
  simp only [zStar, show fib k - 1 ≠ 0 by omega, show fib k - 1 ≠ 1 by omega, hnf,
    show ∃ m ≥ 5, fib k - 1 = fib m - 1 from ⟨k, hk, rfl⟩, ↓reduceIte]
  rw [show fib k - 1 + 1 = fib k by omega, fibPredShift_fib (by omega)]
private lemma zStar_of_not_isExceptional {n : ℕ} (hn : ¬ IsExceptional n) :
    zStar n = if ∀ j ∈ n.zeckendorf.getLast?, Even j then fibSuccShift n else fibPredShift n := by
  classical simp only [zStar, show n ≠ 0 from fun h ↦ hn (Or.inl h),
    show n ≠ 1 from fun h ↦ hn (Or.inr (Or.inl h)),
    show ¬ ∃ k ≥ 3, n = fib k from fun h ↦ hn (Or.inr (Or.inr (Or.inl h))),
    show ¬ ∃ k ≥ 5, n = fib k - 1 from fun h ↦ hn (Or.inr (Or.inr (Or.inr h))), ↓reduceIte]

private lemma golden_disj : Disjoint (Beatty.natSeq Real.goldenRatio '' Set.Ioi 0)
    (Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0) :=
  Beatty.disjoint_natSeq_pos Beatty.holderConjugate_goldenRatio Real.goldenRatio_irrational

private lemma isExceptional_iff_wythoff_or {x : ℕ} (hx : 1 ≤ x) : IsExceptional x ↔
    (∃ r ≥ 1, (∃ j ≥ 2, r = fib j) ∧ Beatty.natSeq Real.goldenRatio r = x) ∨
      (∃ r ≥ 1, (∃ j ≥ 2, r = fib j) ∧ Beatty.natSeq (Real.goldenRatio ^ 2) r = x) := by
  constructor
  · rintro (rfl | rfl | ⟨k, hk3, rfl⟩ | ⟨k, hk5, rfl⟩)
    · omega
    · exact Or.inl ⟨1, le_rfl, ⟨2, le_rfl, rfl⟩, Beatty.natSeq_goldenRatio_one⟩
    · rcases eq_or_lt_of_le hk3 with rfl | hk4
      · rw [fib_three_eq]; exact Or.inr ⟨1, le_rfl, ⟨2, le_rfl, rfl⟩,
          Beatty.natSeq_goldenRatio_sq_one⟩
      · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact Or.inl ⟨fib (2 * (m - 1) + 1), fib_pos.mpr (by omega), ⟨2 * (m - 1) + 1, by omega,
            rfl⟩, by rw [Beatty.natSeq_goldenRatio_fib_odd (by omega),
              show 2 * (m - 1) + 2 = m + m by omega]⟩
        · exact Or.inr ⟨fib (2 * (m - 1) + 1), fib_pos.mpr (by omega), ⟨2 * (m - 1) + 1, by omega,
            rfl⟩, by rw [Beatty.natSeq_goldenRatio_sq_fib_odd (by omega),
              show 2 * (m - 1) + 3 = 2 * m + 1 by omega]⟩
    · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact Or.inr ⟨fib (2 * (m - 1)), fib_pos.mpr (by omega), ⟨2 * (m - 1), by omega, rfl⟩,
          by rw [Beatty.natSeq_goldenRatio_sq_fib_even (by omega),
            show 2 * (m - 1) + 2 = m + m by omega]⟩
      · exact Or.inl ⟨fib (2 * m), fib_pos.mpr (by omega), ⟨2 * m, by omega, rfl⟩,
          Beatty.natSeq_goldenRatio_fib_even (by omega)⟩
  · have hfc : ∀ j ≥ 2, IsExceptional (Beatty.natSeq Real.goldenRatio (fib j)) ∧
        IsExceptional (Beatty.natSeq (Real.goldenRatio ^ 2) (fib j)) := fun j hj2 ↦ by
      rcases eq_or_lt_of_le hj2 with rfl | hj3
      · rw [fib_two, Beatty.natSeq_goldenRatio_one, Beatty.natSeq_goldenRatio_sq_one]
        exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl ⟨3, le_rfl, fib_three_eq.symm⟩))⟩
      · rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [show m + m = 2 * m by omega, Beatty.natSeq_goldenRatio_fib_even (by omega),
            Beatty.natSeq_goldenRatio_sq_fib_even (by omega)]
          exact ⟨Or.inr (Or.inr (Or.inr ⟨2 * m + 1, by omega, rfl⟩)),
            Or.inr (Or.inr (Or.inr ⟨2 * m + 2, by omega, rfl⟩))⟩
        · rw [Beatty.natSeq_goldenRatio_fib_odd (by omega),
            Beatty.natSeq_goldenRatio_sq_fib_odd (by omega)]
          exact ⟨Or.inr (Or.inr (Or.inl ⟨2 * m + 2, by omega, rfl⟩)),
            Or.inr (Or.inr (Or.inl ⟨2 * m + 3, by omega, rfl⟩))⟩
    rintro (⟨_, _, ⟨j, hj2, rfl⟩, rfl⟩ | ⟨_, _, ⟨j, hj2, rfl⟩, rfl⟩)
    exacts [(hfc j hj2).1, (hfc j hj2).2]

private lemma isExceptional_natSeq_goldenRatio_iff {r : ℕ} (hr : 1 ≤ r) :
    IsExceptional (Beatty.natSeq Real.goldenRatio r) ↔ ∃ j ≥ 2, r = fib j := by
  rw [isExceptional_iff_wythoff_or (Beatty.natSeq_pos Real.one_lt_goldenRatio.le hr)]
  exact ⟨fun h ↦ h.elim
      (fun ⟨_, _, hj, heq⟩ ↦ Beatty.natSeq_injective Real.one_lt_goldenRatio heq ▸ hj)
      (fun ⟨r', hr', _, heq⟩ ↦ (Set.disjoint_left.1 golden_disj ⟨r, hr, rfl⟩ ⟨r', hr', heq⟩).elim),
    fun hj ↦ Or.inl ⟨r, hr, hj, rfl⟩⟩
private lemma isExceptional_natSeq_goldenRatio_sq_iff {r : ℕ} (hr : 1 ≤ r) :
    IsExceptional (Beatty.natSeq (Real.goldenRatio ^ 2) r) ↔ ∃ j ≥ 2, r = fib j := by
  rw [isExceptional_iff_wythoff_or
    (Beatty.natSeq_pos Beatty.holderConjugate_goldenRatio.symm.lt.le hr)]
  exact ⟨fun h ↦ h.elim
      (fun ⟨r', hr', _, heq⟩ ↦ (Set.disjoint_left.1 golden_disj ⟨r', hr', heq⟩ ⟨r, hr, rfl⟩).elim)
      (fun ⟨_, _, hj, heq⟩ ↦
        Beatty.natSeq_injective Beatty.holderConjugate_goldenRatio.symm.lt heq ▸ hj),
    fun hj ↦ Or.inr ⟨r, hr, hj, rfl⟩⟩
private lemma zStar_natSeq_goldenRatio_of_not_fib {r : ℕ} (hr : 1 ≤ r)
    (hr_not : ¬ ∃ j ≥ 2, r = fib j) :
    zStar (Beatty.natSeq Real.goldenRatio r) = Beatty.natSeq (Real.goldenRatio ^ 2) r := by
  have hn := (isExceptional_natSeq_goldenRatio_iff hr).not.mpr hr_not
  have heven := (Beatty.mem_natSeq_goldenRatio_pos_iff
    (Beatty.natSeq_pos Real.one_lt_goldenRatio.le hr)).mp ⟨r, hr, rfl⟩
  rw [zStar_of_not_isExceptional hn]; split_ifs
  exact (Beatty.natSeq_goldenRatio_sq_eq_fibSuccShift r).symm
private lemma zStar_natSeq_goldenRatio_sq_of_not_fib {r : ℕ} (hr : 1 ≤ r)
    (hr_not : ¬ ∃ j ≥ 2, r = fib j) :
    zStar (Beatty.natSeq (Real.goldenRatio ^ 2) r) = Beatty.natSeq Real.goldenRatio r := by
  have hn := (isExceptional_natSeq_goldenRatio_sq_iff hr).not.mpr hr_not
  have hn1 := Beatty.natSeq_pos Beatty.holderConjugate_goldenRatio.symm.lt.le hr
  have hnot_even : ¬ ∀ j ∈ (Beatty.natSeq (Real.goldenRatio ^ 2) r).zeckendorf.getLast?, Even j :=
    fun hev ↦ Set.disjoint_left.1 golden_disj
      ((Beatty.mem_natSeq_goldenRatio_pos_iff hn1).mpr hev) ⟨r, hr, rfl⟩
  rw [zStar_of_not_isExceptional hn]; split_ifs; exact Beatty.fibPredShift_natSeq_goldenRatio_sq r
private lemma zStar_involution_of_not_isExceptional {n : ℕ} (hn : ¬ IsExceptional n) :
    ¬ IsExceptional (zStar n) ∧ zStar (zStar n) = n := by
  have hcov : n ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 ∪
      Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
    rw [Beatty.natSeq_pos_union Beatty.holderConjugate_goldenRatio Real.goldenRatio_irrational]
    exact Nat.pos_of_ne_zero fun h ↦ hn (Or.inl h)
  rcases hcov with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · have hr_not := (isExceptional_natSeq_goldenRatio_iff hr).not.mp hn
    rw [zStar_natSeq_goldenRatio_of_not_fib hr hr_not]
    exact ⟨(isExceptional_natSeq_goldenRatio_sq_iff hr).not.mpr hr_not,
      zStar_natSeq_goldenRatio_sq_of_not_fib hr hr_not⟩
  · have hr_not := (isExceptional_natSeq_goldenRatio_sq_iff hr).not.mp hn
    rw [zStar_natSeq_goldenRatio_sq_of_not_fib hr hr_not]
    exact ⟨(isExceptional_natSeq_goldenRatio_iff hr).not.mpr hr_not,
      zStar_natSeq_goldenRatio_of_not_fib hr hr_not⟩

private lemma zStarInv_of_not_isExceptional {y : ℕ} (hy : ¬ IsExceptional y) :
    zStarInv y = zStar y := by
  classical simp only [zStarInv, show y ≠ 0 from fun h ↦ hy (Or.inl h),
    show y ≠ 1 from fun h ↦ hy (Or.inr (Or.inl h)),
    show y ≠ 2 from fun h ↦ hy (Or.inr (Or.inr (Or.inl ⟨3, le_rfl, h.trans fib_three_eq.symm⟩))),
    show ¬ ∃ m ≥ 4, y = fib m from fun ⟨m, hm, eq⟩ ↦
      hy (Or.inr (Or.inr (Or.inl ⟨m, by omega, eq⟩))),
    show ¬ ∃ m ≥ 5, y = fib m - 1 from fun h ↦ hy (Or.inr (Or.inr (Or.inr h))), ↓reduceIte]
private lemma zStarInv_fib {m : ℕ} (hm : 4 ≤ m) : zStarInv (fib m) = fib (m - 1) := by
  classical have := three_le_fib_of_four_le hm
  simp only [zStarInv, show fib m ≠ 0 by omega, show fib m ≠ 1 by omega, show fib m ≠ 2 by omega,
    show ∃ k ≥ 4, fib m = fib k from ⟨m, hm, rfl⟩, ↓reduceIte]
  exact fibPredShift_fib (by omega)
private lemma zStarInv_fib_sub_one {m : ℕ} (hm : 5 ≤ m) :
    zStarInv (fib m - 1) = fib (m + 1) - 1 := by
  classical have := five_le_fib_of_five_le hm
  have hnf : ¬ ∃ k ≥ 4, fib m - 1 = fib k := fun ⟨k, _, hk⟩ ↦ fib_sub_one_ne_fib hm k hk
  simp only [zStarInv, show fib m - 1 ≠ 0 by omega, show fib m - 1 ≠ 1 by omega,
    show fib m - 1 ≠ 2 by omega, hnf, show ∃ k ≥ 5, fib m - 1 = fib k - 1 from ⟨m, hm, rfl⟩,
    ↓reduceIte]
  rw [show fib m - 1 + 1 = fib m by omega, fibSuccShift_fib (by omega)]
private lemma leftInverse_zStarInv : Function.LeftInverse zStarInv zStar := fun n ↦ by
  by_cases hn : IsExceptional n
  · rcases hn with rfl | rfl | ⟨k, hk3, rfl⟩ | ⟨k, hk5, rfl⟩
    · simp [zStar_zero, zStarInv]
    · simp [zStar_one, zStarInv]
    · rw [zStar_fib hk3, zStarInv_fib (by omega), show k + 1 - 1 = k by omega]
    · rw [zStar_fib_sub_one hk5]; rcases eq_or_lt_of_le hk5 with rfl | hk6
      · rw [show (5 - 1 : ℕ) = 4 from rfl, fib_four_eq, show (3 - 1 : ℕ) = 2 from rfl,
          show zStarInv 2 = 4 by simp [zStarInv]]
        decide
      · rw [zStarInv_fib_sub_one (by omega), show k - 1 + 1 = k by omega]
  · obtain ⟨hnot, hinv⟩ := zStar_involution_of_not_isExceptional hn
    rw [zStarInv_of_not_isExceptional hnot, hinv]
private lemma rightInverse_zStarInv : Function.RightInverse zStarInv zStar := fun y ↦ by
  by_cases hy : IsExceptional y
  · rcases hy with rfl | rfl | ⟨m, hm3, rfl⟩ | ⟨m, hm5, rfl⟩
    · simp [zStarInv, zStar_zero]
    · simp [zStarInv, zStar_one]
    · rcases eq_or_lt_of_le hm3 with rfl | hm4
      · rw [fib_three_eq, show zStarInv 2 = 4 by simp [zStarInv],
          show (4 : ℕ) = fib 5 - 1 by decide, zStar_fib_sub_one (by decide),
          show (5 - 1 : ℕ) = 4 from rfl, fib_four_eq]
      · rw [zStarInv_fib hm4, zStar_fib (by omega), show m - 1 + 1 = m by omega]
    · rw [zStarInv_fib_sub_one hm5, zStar_fib_sub_one (by omega), show m + 1 - 1 = m by omega]
  · rw [zStarInv_of_not_isExceptional hy, (zStar_involution_of_not_isExceptional hy).2]
private lemma zStar_bijective : Function.Bijective zStar :=
  ⟨leftInverse_zStarInv.injective, rightInverse_zStarInv.surjective⟩

/-! ### Odd/Even Shifted-Fibonacci Laws and Telescoping Dichotomy -/

private lemma two_mem_zeckendorf_of_oddFibM1 {n : ℕ} (h : OddFibM1 n) : 2 ∈ n.zeckendorf := by
  rcases h with ⟨k, hk1, rfl⟩
  rw [zeckendorf_fib_two_mul_add_one_sub_one, List.mem_reverse, List.mem_map]
  exact ⟨0, List.mem_range.mpr hk1, rfl⟩
private lemma two_notMem_zeckendorf_of_evenFibM1 {n : ℕ} (h : EvenFibM1 n) : 2 ∉ n.zeckendorf := by
  rcases h with ⟨k, hk1, rfl⟩
  rw [zeckendorf_fib_two_mul_sub_one hk1, List.mem_reverse, List.mem_map]
  rintro ⟨i, _, hi⟩; omega
private lemma getLast_zeckendorf_odd_of_evenFibM1 {n : ℕ} (he : EvenFibM1 n) :
    ∀ k ∈ n.zeckendorf.getLast?, Odd k := by
  rcases he with ⟨m, hm1, rfl⟩; intro k hk; have hmem := List.mem_of_mem_getLast? hk
  rw [zeckendorf_fib_two_mul_sub_one hm1, List.mem_reverse, List.mem_map] at hmem
  rcases hmem with ⟨i, _, rfl⟩; exact ⟨i + 1, by omega⟩
private lemma getLast_zeckendorf_even_of_oddFibM1 {n : ℕ} (ho : OddFibM1 n) :
    ∀ k ∈ n.zeckendorf.getLast?, Even k := by
  rcases ho with ⟨m, _, rfl⟩; intro k hk; have hmem := List.mem_of_mem_getLast? hk
  rw [zeckendorf_fib_two_mul_add_one_sub_one, List.mem_reverse, List.mem_map] at hmem
  rcases hmem with ⟨i, _, rfl⟩; exact ⟨i + 1, by omega⟩
private lemma not_oddFibM1_of_evenFibM1 {n : ℕ} (h : EvenFibM1 n) : ¬ OddFibM1 n :=
  fun ho ↦ two_notMem_zeckendorf_of_evenFibM1 h (two_mem_zeckendorf_of_oddFibM1 ho)
private lemma not_oddFibM1_fibSuccShift (n : ℕ) : ¬ OddFibM1 (fibSuccShift n) :=
  fun h ↦ (mem_range_fibSuccShift_iff.mp ⟨n, rfl⟩) (two_mem_zeckendorf_of_oddFibM1 h)
private lemma evenFibM1_fibSuccShift_iff (n : ℕ) :
    EvenFibM1 (fibSuccShift n) ↔ n = 0 ∨ OddFibM1 n := by
  constructor
  · rintro ⟨m, hm1, hm⟩; rcases eq_or_lt_of_le hm1 with rfl | hm2
    · exact Or.inl (fibSuccShift_injective
        ((by simpa using hm : fibSuccShift n = 0).trans fibSuccShift_zero.symm))
    · have hn : n = fib (2 * m - 1) - 1 := by
        have h := congrArg fibPredShift hm
        rwa [fibPredShift_fibSuccShift, fibPredShift_fib_two_mul_sub_one hm1] at h
      exact Or.inr ⟨m - 1, by omega, by rw [hn, show 2 * (m - 1) + 1 = 2 * m - 1 by omega]⟩
  · rintro (rfl | ⟨k, hk1, rfl⟩); · exact ⟨1, le_rfl, by simp⟩
    have hnot2 := two_notMem_zeckendorf_of_evenFibM1 ⟨k + 1, by omega, rfl⟩
    have hp : fibPredShift (fib (2 * (k + 1)) - 1) = fib (2 * k + 1) - 1 := by
      rw [fibPredShift_fib_two_mul_sub_one (by omega), show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    exact ⟨k + 1, by omega, by rw [← hp, fibSuccShift_fibPredShift_of_two_notMem hnot2]⟩
private lemma not_evenFibM1_fibSuccShift {n : ℕ} (hn0 : n ≠ 0) (hno : ¬ OddFibM1 n) :
    ¬ EvenFibM1 (fibSuccShift n) := by
  rw [evenFibM1_fibSuccShift_iff]; rintro (rfl | ho); exacts [hn0 rfl, hno ho]
private lemma oddFibM1_fibSuccShift_add_one_iff {n : ℕ} :
    OddFibM1 (fibSuccShift n + 1) ↔ EvenFibM1 n := by
  constructor
  · rintro ⟨k, hk1, hk⟩; have h := congrArg fibPredShift hk
    rw [fibPredShift_fibSuccShift_add_one, fibPredShift_fib_two_mul_add_one_sub_one] at h
    exact ⟨k, hk1, by omega⟩
  · rintro ⟨k, hk1, rfl⟩; rcases eq_or_lt_of_le hk1 with rfl | hk2
    · exact ⟨1, le_rfl, by rw [fib_two, Nat.sub_self, fibSuccShift_zero]; decide⟩
    · refine ⟨k, hk1, ?_⟩
      rw [fibSuccShift_eq_add_fibPredShift, fibPredShift_fib_two_mul_sub_one hk1]
      have : fib (2 * k + 1) = fib (2 * k - 1) + fib (2 * k) := by
        rw [show 2 * k + 1 = (2 * k - 1) + 2 by omega, show 2 * k = (2 * k - 1) + 1 by omega]
        exact fib_add_two
      have : 1 ≤ fib (2 * k - 1) := fib_pos.mpr (by omega)
      have : 1 ≤ fib (2 * k) := fib_pos.mpr (by omega)
      omega
private lemma even_getLast_zeckendorf_succ_iff (d : ℕ) :
    (∀ j ∈ (d + 1).zeckendorf.getLast?, Even j) ↔ 2 ∉ d.zeckendorf := by
  rw [← Beatty.mem_natSeq_goldenRatio_pos_iff (Nat.le_add_left 1 d)]
  refine ⟨fun ⟨m, hm, heq⟩ ↦ ?_, fun hnot2 ↦ ?_⟩
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Beatty.natSeq_goldenRatio_succ] at heq; exact mem_range_fibSuccShift_iff.mp ⟨q, by omega⟩
  · obtain ⟨q, rfl⟩ := mem_range_fibSuccShift_iff.mpr hnot2
    exact ⟨q + 1, Nat.succ_pos q, Beatty.natSeq_goldenRatio_succ q⟩
private lemma exists_mem_zeckendorf_getLast_of_len {n : ℕ} (hlen : 1 ≤ n.zeckendorf.length) :
    ∃ k₀, k₀ ∈ n.zeckendorf.getLast? := by
  cases hzl : n.zeckendorf with
  | nil => simp [hzl] at hlen
  | cons a t => exact ⟨(a :: t).getLast (List.cons_ne_nil a t), List.getLast?_eq_some_getLast _⟩

private lemma mStar_of_oddFibM1 {n : ℕ} (h : OddFibM1 n) : mStar n = fibPredShift n - 1 := by
  classical simp only [mStar, h, ↓reduceIte]
private lemma mStar_of_not_oddFibM1 {n : ℕ} (h : ¬ OddFibM1 n) : mStar n = fibPredShift n := by
  classical simp only [mStar, h, ↓reduceIte, Nat.sub_zero]
private lemma mStar_le (n : ℕ) : mStar n ≤ n := by
  classical exact (Nat.sub_le _ _).trans (fibPredShift_le n)

private lemma zStar_succ_of_not_oddFibM1 {d : ℕ} (hd : 1 ≤ d) (h1 : ¬ OddFibM1 d)
    (h2 : ¬ OddFibM1 (d + 1)) :
    zStar (d + 1) = if ∀ j ∈ (d + 1).zeckendorf.getLast?, Even j then fibSuccShift (d + 1)
      else fibPredShift (d + 1) := by
  by_cases hexc : IsExceptional (d + 1)
  · rcases hexc with h0 | h1' | ⟨k, hk3, hk⟩ | ⟨k, hk5, hk⟩ <;> try omega
    · rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hev : ∀ m ∈ (d + 1).zeckendorf.getLast?, Even m := by
          rw [hk, zeckendorf_fib (by omega)]
          simp only [List.getLast?_singleton, Option.mem_some_iff, forall_eq']; exact ⟨j, rfl⟩
        split_ifs; rw [hk, zStar_fib hk3, fibSuccShift_fib (by omega)]
      · exact (h1 ⟨j, by omega, by omega⟩).elim
    · rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have he : EvenFibM1 (d + 1) := ⟨j, by omega, by simpa [two_mul] using hk⟩
        obtain ⟨k₀, hk₀⟩ := exists_mem_zeckendorf_getLast_of_len (n := d + 1)
          (by rw [zeckendorf_of_pos (by omega), List.length_cons]; omega)
        have hnot_ev : ¬ ∀ m ∈ (d + 1).zeckendorf.getLast?, Even m := fun hev ↦
          Nat.not_odd_iff_even.mpr (hev k₀ hk₀) (getLast_zeckendorf_odd_of_evenFibM1 he k₀ hk₀)
        split_ifs; rw [hk, zStar_fib_sub_one hk5, show j + j = 2 * j by omega,
          fibPredShift_fib_two_mul_sub_one (by omega)]
      · exact (h2 ⟨j, by omega, hk⟩).elim
  · exact zStar_of_not_isExceptional hexc

private lemma mStar_zStar_step_dichotomy {d : ℕ} (hd : 1 ≤ d) :
    (mStar (d + 1) = mStar d ∧ zStar (d + 1) = mStar d) ∨
      (mStar (d + 1) = mStar d + 1 ∧ zStar (d + 1) = mStar d + d + 2 ∧
        (OddFibM1 d ∨ (¬ OddFibM1 d ∧ ¬ OddFibM1 (d + 1) ∧ 2 ∉ d.zeckendorf))) := by
  by_cases hodd_d : OddFibM1 d
  · right; obtain ⟨k, hk1, rfl⟩ := hodd_d
    have hpos_fib : 1 ≤ fib (2 * k + 1) := fib_pos.mpr (by omega)
    have hsucc : fib (2 * k + 1) - 1 + 1 = fib (2 * k + 1) := by omega
    have hnot_odd_succ : ¬ OddFibM1 (fib (2 * k + 1) - 1 + 1) := by
      rw [hsucc]; rintro ⟨j, hj1, hj⟩; rcases eq_or_lt_of_le hj1 with rfl | hj2
      · have := two_le_fib_of_three_le (show 3 ≤ 2 * k + 1 by omega)
        have : fib (2 * 1 + 1) - 1 = 1 := (by decide); omega
      · exact fib_sub_one_ne_fib (by omega) (2 * k + 1) hj.symm
    have : mStar (fib (2 * k + 1) - 1) = fib (2 * k) - 1 := by
      rw [mStar_of_oddFibM1 ⟨k, hk1, rfl⟩, fibPredShift_fib_two_mul_add_one_sub_one]
    have : mStar (fib (2 * k + 1) - 1 + 1) = fib (2 * k) := by
      rw [mStar_of_not_oddFibM1 hnot_odd_succ, hsucc, fibPredShift_fib (by omega),
        show 2 * k + 1 - 1 = 2 * k by omega]
    have : 1 ≤ fib (2 * k) := fib_pos.mpr (by omega)
    have : zStar (fib (2 * k + 1) - 1 + 1) = fib (2 * k + 2) := by rw [hsucc, zStar_fib (by omega)]
    have : fib (2 * k + 2) = fib (2 * k) + fib (2 * k + 1) := fib_add_two
    exact ⟨by omega, by omega, Or.inl ⟨k, hk1, rfl⟩⟩
  · by_cases hodd_s : OddFibM1 (d + 1)
    · left; rcases hodd_s with ⟨k, hk1, hds⟩
      have hk2 : 2 ≤ k := by
        rcases eq_or_lt_of_le hk1 with rfl | hk2
        · have : fib (2 * 1 + 1) - 1 = 1 := (by decide); omega
        · exact hk2
      have hnot2 := (even_getLast_zeckendorf_succ_iff d).mp
        (getLast_zeckendorf_even_of_oddFibM1 ⟨k, hk1, hds⟩)
      have := mStar_of_not_oddFibM1 hodd_d; have := mStar_of_oddFibM1 ⟨k, hk1, hds⟩
      have := fibPredShift_add_one_of_two_notMem hnot2
      have : zStar (d + 1) = fib (2 * k) - 1 := by
        rw [hds, zStar_fib_sub_one (by omega), show 2 * k + 1 - 1 = 2 * k by omega]
      have : fibPredShift (d + 1) = fib (2 * k) := by
        rw [hds, fibPredShift_fib_two_mul_add_one_sub_one]
      exact ⟨by omega, by omega⟩
    · have := mStar_of_not_oddFibM1 hodd_d; have := mStar_of_not_oddFibM1 hodd_s
      have hz_eq := zStar_succ_of_not_oddFibM1 hd hodd_d hodd_s
      by_cases h2 : 2 ∈ d.zeckendorf
      · left; have := fibPredShift_add_one_of_two_mem h2
        have := (even_getLast_zeckendorf_succ_iff d).not.mpr (not_not.mpr h2)
        split_ifs at hz_eq; exact ⟨by omega, by omega⟩
      · right; have := fibPredShift_add_one_of_two_notMem h2
        have := (even_getLast_zeckendorf_succ_iff d).mpr h2
        have := fibSuccShift_eq_add_fibPredShift (d + 1)
        split_ifs at hz_eq; exact ⟨by omega, by omega, Or.inr ⟨hodd_d, hodd_s, h2⟩⟩

private lemma mul_mStar_sub_eq_zStar {n : ℕ} (hn : 2 ≤ n) :
    (n + 1) * mStar n - n * mStar (n - 1) = zStar n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega); rw [Nat.add_sub_cancel]
  rcases mStar_zStar_step_dichotomy (d := d) (by omega) with ⟨hm, hz⟩ | ⟨hm, hz, _⟩
  · rw [hm, hz]; have : (d + 1 + 1) * mStar d = (d + 1) * mStar d + mStar d := by ring
    omega
  · rw [hm, hz]
    have : (d + 1 + 1) * (mStar d + 1) = (d + 1) * mStar d + (mStar d + d + 2) := by ring
    omega

private lemma not_oddFibM1_two : ¬ OddFibM1 2 := by
  rintro ⟨k, hk1, hk⟩; rcases eq_or_lt_of_le hk1 with rfl | hk2; · exact absurd hk (by decide)
  have := five_le_fib_of_five_le (show 5 ≤ 2 * k + 1 by omega); omega

private lemma zStarInv_mStar_le_of_branch2 {d : ℕ} (hd : 1 ≤ d)
    (hbr : OddFibM1 d ∨ (¬ OddFibM1 d ∧ ¬ OddFibM1 (d + 1) ∧ 2 ∉ d.zeckendorf)) :
    zStarInv (mStar d) ≤ d := by
  classical set w := mStar d with hw_def; have hw_le : w ≤ d := mStar_le d
  by_cases hw_exc : IsExceptional w
  · rcases hw_exc with hw0 | hw1 | ⟨m, hm3, hwm⟩ | ⟨m, hm5, hwm⟩
    · simp [hw0, zStarInv]
    · simp [hw1, zStarInv, hd]
    · rcases eq_or_lt_of_le hm3 with rfl | hm4
      · rw [fib_three_eq] at hwm; rw [hwm, show zStarInv 2 = 4 by simp [zStarInv]]
        by_contra hlt4; interval_cases d
        · omega
        · have : w = 1 := by
            rw [hw_def, mStar_of_not_oddFibM1 not_oddFibM1_two, ← fib_three_eq,
              fibPredShift_fib (by decide), fib_two]
          omega
        · rcases hbr with ⟨k, hk1, hk⟩ | ⟨_, hodd4, _⟩
          · rcases eq_or_lt_of_le hk1 with rfl | hk2; · exact absurd hk (by decide)
            have := five_le_fib_of_five_le (show 5 ≤ 2 * k + 1 by omega); omega
          · exact hodd4 ⟨2, by decide, by decide⟩
      · rw [hwm, zStarInv_fib hm4, ← fibPredShift_fib (by omega)]
        exact (fibPredShift_le (fib m)).trans (hwm ▸ hw_le)
    · rw [hwm, zStarInv_fib_sub_one hm5]
      rcases hbr with ⟨k, hk1, rfl⟩ | ⟨hnot_odd, hnot_odds, hnot2⟩
      · have hmd : w = fib (2 * k) - 1 := by
          rw [hw_def, mStar_of_oddFibM1 ⟨k, hk1, rfl⟩, fibPredShift_fib_two_mul_add_one_sub_one]
        have := hwm.symm.trans hmd; have := five_le_fib_of_five_le hm5
        have : 1 ≤ fib (2 * k) := fib_pos.mpr (by omega)
        rw [fib_inj_of_two_le (a := m) (b := 2 * k) (by omega) (by omega) (by omega)]
      · have hw_tau : w = fibPredShift d := hw_def.trans (mStar_of_not_oddFibM1 hnot_odd)
        have hd_sig : d = fibSuccShift w := by
          rw [hw_tau, fibSuccShift_fibPredShift_of_two_notMem hnot2]
        rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact (hnot_odds (hd_sig ▸ oddFibM1_fibSuccShift_add_one_iff.mpr
            ⟨j, by omega, by simpa [two_mul] using hwm⟩)).elim
        · rcases (evenFibM1_fibSuccShift_iff w).mpr (Or.inr ⟨j, by omega, hwm⟩) with ⟨q, hq1, hqd⟩
          rw [← hd_sig] at hqd
          have hp_d : fibPredShift d = fib (2 * q - 1) - 1 := by
            rw [hqd, fibPredShift_fib_two_mul_sub_one hq1]
          have hq2 : 2 ≤ q := by
            rcases eq_or_lt_of_le hq1 with rfl | hq2
            · simp at hp_d; have := five_le_fib_of_five_le hm5; omega
            · exact hq2
          have := hwm.symm.trans (hw_tau.trans hp_d); have := five_le_fib_of_five_le hm5
          have : 1 ≤ fib (2 * q - 1) := fib_pos.mpr (by omega)
          have := fib_inj_of_two_le (a := 2 * j + 1) (b := 2 * q - 1)
            (by omega) (by omega) (by omega)
          have hle_fib : fib (2 * j + 2) ≤ fib (2 * q) := by rw [show 2 * j + 2 = 2 * q by omega]
          rw [hqd]; exact Nat.sub_le_sub_right hle_fib 1
  · rw [zStarInv_of_not_isExceptional hw_exc, zStar_of_not_isExceptional hw_exc]
    split_ifs with heven
    · rcases hbr with ⟨k, hk1, rfl⟩ | ⟨hnot_odd, _, hnot2⟩
      · exfalso
        have hmd : w = fib (2 * k) - 1 := by
          rw [hw_def, mStar_of_oddFibM1 ⟨k, hk1, rfl⟩, fibPredShift_fib_two_mul_add_one_sub_one]
        rcases lt_or_ge k 3 with hk3 | hk3
        · interval_cases k
          · exact hw_exc (Or.inl (by simpa using hmd))
          · exact hw_exc (Or.inr (Or.inr (Or.inl
              ⟨3, le_rfl, (by rw [hmd, fib_four_eq] : w = 2).trans fib_three_eq.symm⟩)))
        · exact hw_exc (Or.inr (Or.inr (Or.inr ⟨2 * k, by omega, hmd⟩)))
      · rw [hw_def, mStar_of_not_oddFibM1 hnot_odd, fibSuccShift_fibPredShift_of_two_notMem hnot2]
    · exact (fibPredShift_le w).trans hw_le

private lemma azZ_eq_zStar_and_sum (n : ℕ) :
    azZ n = zStar n ∧ ∑ i ∈ Finset.Icc 2 n, azZ i = (n + 1) * mStar n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · simp [zStar_zero, show mStar 0 = 0 by simp [mStar]]
      · simp [zStar_one, show mStar 1 = 0 by
          rw [mStar_of_oddFibM1 ⟨1, le_rfl, by decide⟩, fibPredShift_one]]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
      have hd : 1 ≤ d := by omega
      have ih_prev : ∀ i < d + 1, azZ i = zStar i := fun i hi ↦ (ih i hi).1
      have hsum_prev : ∑ i ∈ Finset.Icc 2 d, azZ i = (d + 1) * mStar d :=
        (ih d (Nat.lt_succ_self d)).2
      have htel : (d + 2) * mStar (d + 1) - (d + 1) * mStar d = zStar (d + 1) := by
        simpa using mul_mStar_sub_eq_zStar (n := d + 1) hn2
      have hmn_le : (d + 1) * mStar d ≤ (d + 2) * mStar (d + 1) := by
        rcases mStar_zStar_step_dichotomy hd with ⟨hm, _⟩ | ⟨hm, _, _⟩
        · rw [hm]; exact Nat.mul_le_mul_right _ (by omega)
        · rw [hm]; exact Nat.mul_le_mul (by omega) (by omega)
      have hsum_eq : (d + 1) * mStar d + zStar (d + 1) = (d + 2) * mStar (d + 1) := by omega
      have hdvd_zStar : (d + 2) ∣ (∑ i ∈ Finset.Icc 2 (d + 1 - 1), azZ i +
          if 2 ≤ d + 1 then zStar (d + 1) else 0) := by
        simp only [Nat.add_sub_cancel, hn2, ↓reduceIte, hsum_prev]; exact ⟨mStar (d + 1), hsum_eq⟩
      have hle_zStar : azZ (d + 1) ≤ zStar (d + 1) := azZ_min (by omega)
        (fun i hi heq ↦ hi.ne (zStar_bijective.1 ((ih_prev i hi).symm.trans heq.symm))) hdvd_zStar
      have hge_zStar : zStar (d + 1) ≤ azZ (d + 1) := by
        by_contra hlt; push Not at hlt
        have hdvd_azZ : (d + 2) ∣ ((d + 1) * mStar d + azZ (d + 1)) := by
          have h := dvd_sum_azZ (d + 1); rwa [Finset.sum_Icc_succ_top (by omega), hsum_prev] at h
        have hdvd_diff : (d + 2) ∣ (zStar (d + 1) - azZ (d + 1)) := by
          have hsub := Nat.dvd_sub ⟨mStar (d + 1), hsum_eq⟩ hdvd_azZ
          rwa [show (d + 1) * mStar d + zStar (d + 1) - ((d + 1) * mStar d + azZ (d + 1)) =
            zStar (d + 1) - azZ (d + 1) by omega] at hsub
        have := Nat.le_of_dvd (by omega) hdvd_diff
        rcases mStar_zStar_step_dichotomy hd with ⟨_, hz⟩ | ⟨_, hz, hbr⟩
        · have := mStar_le d; omega
        · have := mStar_le d
          have haz_eq : azZ (d + 1) = mStar d := by
            rcases hdvd_diff with ⟨q, hq⟩
            obtain rfl : q = 1 := by
              have hq0 : q ≠ 0 := by rintro rfl; simp at hq; omega
              by_contra hqne; have := Nat.mul_le_mul_left (d + 2) (show 2 ≤ q by omega); omega
            omega
          let i₀ := zStarInv (mStar d)
          have hi₀_lt : i₀ < d + 1 := Nat.lt_succ_of_le (zStarInv_mStar_le_of_branch2 hd hbr)
          exact azZ_ne_of_lt hi₀_lt (haz_eq.trans
            ((ih_prev i₀ hi₀_lt).trans (rightInverse_zStarInv (mStar d))).symm)
      have heq_z := le_antisymm hle_zStar hge_zStar
      exact ⟨heq_z, by rw [Finset.sum_Icc_succ_top (by omega), hsum_prev, heq_z, hsum_eq]⟩

private lemma azZ_eq_zStar (n : ℕ) : azZ n = zStar n := (azZ_eq_zStar_and_sum n).1
private lemma azM_eq_mStar (n : ℕ) : azM n = mStar n :=
  Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) ((mul_azM n).trans (azZ_eq_zStar_and_sum n).2)

/-- Computable decidability for `∃ k ≥ c, n = fib k`. -/
scoped instance instDecidableExistsGeEqFib (c n : ℕ) : Decidable (∃ k ≥ c, n = fib k) :=
  decidable_of_iff (∃ k ∈ Finset.Icc c (n + 1), n = fib k)
    ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, (Finset.mem_Icc.mp hk).1, h⟩,
      fun ⟨k, hk, h⟩ ↦ ⟨k, Finset.mem_Icc.mpr ⟨hk, by have := le_fib_add_one k; omega⟩, h⟩⟩
/-- Computable decidability for `∃ k ≥ c, n = fib k - 1`. -/
scoped instance instDecidableExistsGeEqFibSubOne (c n : ℕ) : Decidable (∃ k ≥ c, n = fib k - 1) :=
  decidable_of_iff (∃ k ∈ Finset.Icc c (n + 2), n = fib k - 1)
    ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, (Finset.mem_Icc.mp hk).1, h⟩,
      fun ⟨k, hk, h⟩ ↦ ⟨k, Finset.mem_Icc.mpr ⟨hk, by have := le_fib_add_one k; omega⟩, h⟩⟩
/-- Computable decidability for `∃ k ≥ 1, n = fib (2 * k + 1) - 1`. -/
scoped instance instDecidableExistsOneLeEqFibOddSubOne (n : ℕ) :
    Decidable (∃ k ≥ 1, n = fib (2 * k + 1) - 1) :=
  decidable_of_iff (∃ k ∈ Finset.Icc 1 (n + 1), n = fib (2 * k + 1) - 1)
    ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, (Finset.mem_Icc.mp hk).1, h⟩, fun ⟨k, hk, h⟩ ↦
      ⟨k, Finset.mem_Icc.mpr ⟨hk, by have := le_fib_add_one (2 * k + 1); omega⟩, h⟩⟩

/-- Closed-form Zeckendorf-shift formula for `azM`. -/
theorem azM_eq_fibPredShift_sub (n : ℕ) :
    azM n = fibPredShift n - if ∃ k ≥ 1, n = fib (2 * k + 1) - 1 then 1 else 0 := by
  rw [azM_eq_mStar, mStar]
  exact congrArg (fibPredShift n - ·) (ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl))
/-- Closed-form Zeckendorf case decomposition for `azZ`. -/
theorem azZ_zeckendorf_cases (n : ℕ) :
    azZ n = if n = 0 then 0 else if n = 1 then 1
      else if ∃ k ≥ 3, n = fib k then fibSuccShift n
      else if ∃ k ≥ 5, n = fib k - 1 then fibPredShift (n + 1) - 1
      else if ∀ j ∈ n.zeckendorf.getLast?, Even j then fibSuccShift n else fibPredShift n := by
  rw [azZ_eq_zStar, zStar]
  refine ite_congr rfl (fun _ ↦ rfl) fun _ ↦ ite_congr rfl (fun _ ↦ rfl) fun _ ↦ ?_
  exact ite_congr rfl (fun _ ↦ rfl) fun _ ↦
    ite_congr rfl (fun _ ↦ rfl) fun _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-! ### Properties `(a)`–`(h)` and Boundary Counterexamples -/

/-- For every `k ≥ 3`, `azZ (fib k) = fib (k + 1)`. -/
theorem azZ_fib {k : ℕ} (hk : 3 ≤ k) : azZ (fib k) = fib (k + 1) := by
  rw [azZ_eq_zStar, zStar_fib hk]
/-- Boundary counterexample at `k = 2` to the Fibonacci identity `azZ (fib k) = fib (k + 1)`:
`azZ (fib 2) = 1 ≠ 2 = fib 3`. -/
theorem azZ_fib_two_counterexample : 2 ≤ 2 ∧ azZ (fib 2) ≠ fib (2 + 1) := by
  refine ⟨le_rfl, ?_⟩; rw [fib_two, show (2 + 1 : ℕ) = 3 from rfl, fib_three_eq, azZ_one]; decide
/-- For every `k ≥ 5`, `azZ (fib k - 1) = fib (k - 1) - 1`. -/
theorem azZ_fib_sub_one {k : ℕ} (hk : 5 ≤ k) : azZ (fib k - 1) = fib (k - 1) - 1 := by
  rw [azZ_eq_zStar, zStar_fib_sub_one hk]
/-- Boundary counterexample at `k = 4` to `azZ (fib k - 1) = fib (k - 1) - 1`:
`azZ (fib 4 - 1) = 3 ≠ 1 = fib 3 - 1`. -/
theorem azZ_fib_four_sub_one_counterexample : 4 ≤ 4 ∧ azZ (fib 4 - 1) ≠ fib (4 - 1) - 1 := by
  refine ⟨le_rfl, ?_⟩
  have hz2 : azZ 2 = 3 := by
    have h := azZ_fib (k := 3) (by decide); rwa [fib_three_eq, fib_four_eq] at h
  rw [fib_four_eq, show (4 - 1 : ℕ) = 3 from rfl, fib_three_eq, show (3 - 1 : ℕ) = 2 from rfl,
    show (2 - 1 : ℕ) = 1 from rfl, hz2]; decide

private lemma eq_natFloor_of_intCast_eq_floor {r : ℝ} (hr : 0 < r) {k : ℤ} {n : ℕ}
    (hn : (n : ℤ) = ⌊(k : ℝ) * r⌋) : ∃ m : ℕ, k = m ∧ n = ⌊(m : ℝ) * r⌋₊ := by
  have hk_nonneg : 0 ≤ k := by
    by_contra hlt
    have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hlt)
    have hfl : ⌊(k : ℝ) * r⌋ < 0 := Int.floor_lt.mpr (by simpa using by nlinarith)
    rw [← hn] at hfl; omega
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk_nonneg
  have hfl := Int.natCast_floor_eq_floor (mul_nonneg m.cast_nonneg hr.le)
  exact ⟨m, rfl, Int.ofNat.inj (hn.trans (by push_cast at hfl ⊢; exact hfl.symm))⟩

/-- Natural-floor upper-Wythoff evaluation: if `n = ⌊k φ^2⌋₊` avoids Fibonacci numbers `fib i`
(`i > 2`) and shifted Fibonacci numbers `fib i - 1` (`i > 4`), then `azZ n = ⌊k φ⌋₊`. -/
theorem azZ_of_eq_floor_goldenRatio_sq {k n : ℕ} (hn : n = ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋₊)
    (hfib : ∀ i > 2, n ≠ fib i) (hfibm1 : ∀ i > 4, n ≠ fib i - 1) :
    azZ n = ⌊(k : ℝ) * Real.goldenRatio⌋₊ := by
  rw [← Beatty.natSeq_def] at hn ⊢; rcases Nat.eq_zero_or_pos k with rfl | hk; · subst hn; simp
  have hn_ge2 : 2 ≤ n := by
    have h1 := (Beatty.natSeq_strictMono Beatty.holderConjugate_goldenRatio.symm.lt).monotone hk
    rw [Beatty.natSeq_goldenRatio_sq_one] at h1; omega
  have hnot_exc : ¬ IsExceptional n := by
    rintro (rfl | rfl | ⟨i, hi3, hi⟩ | ⟨i, hi5, hi⟩) <;> try omega
    exacts [hfib i (by omega) hi, hfibm1 i (by omega) hi]
  rw [azZ_eq_zStar, hn, zStar_natSeq_goldenRatio_sq_of_not_fib hk
    ((isExceptional_natSeq_goldenRatio_sq_iff hk).not.mp (hn ▸ hnot_exc))]
/-- Integer-floor upper-Wythoff evaluation: if `(n : ℤ) = ⌊k φ^2⌋` avoids Fibonacci numbers
`fib i` (`i > 2`) and shifted Fibonacci numbers `fib i - 1` (`i > 4`), then `(azZ n : ℤ) = ⌊k φ⌋`.
-/
theorem azZ_intCast_of_eq_intFloor_goldenRatio_sq {k : ℤ} {n : ℕ}
    (hn : (n : ℤ) = ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋)
    (hfib : ∀ i > 2, n ≠ fib i) (hfibm1 : ∀ i > 4, n ≠ fib i - 1) :
    (azZ n : ℤ) = ⌊(k : ℝ) * Real.goldenRatio⌋ := by
  obtain ⟨m, rfl, hnm⟩ :=
    eq_natFloor_of_intCast_eq_floor Beatty.holderConjugate_goldenRatio.symm.pos hn
  rw [azZ_of_eq_floor_goldenRatio_sq hnm hfib hfibm1,
    Int.natCast_floor_eq_floor (mul_nonneg m.cast_nonneg Real.goldenRatio_pos.le)]; push_cast; rfl
/-- Natural-floor lower-Wythoff evaluation: if `n = ⌊k φ⌋₊` avoids Fibonacci numbers `fib i`
(`i ≥ 2`) and shifted Fibonacci numbers `fib i - 1` (`i > 4`), then `azZ n = ⌊k φ^2⌋₊`. -/
theorem azZ_of_eq_floor_goldenRatio {k n : ℕ} (hn : n = ⌊(k : ℝ) * Real.goldenRatio⌋₊)
    (hfib : ∀ i ≥ 2, n ≠ fib i) (hfibm1 : ∀ i > 4, n ≠ fib i - 1) :
    azZ n = ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋₊ := by
  rw [← Beatty.natSeq_def] at hn ⊢; rcases Nat.eq_zero_or_pos k with rfl | hk; · subst hn; simp
  have hn_pos : 1 ≤ n := hn ▸ Beatty.natSeq_pos Real.one_lt_goldenRatio.le hk
  have hnot_exc : ¬ IsExceptional n := by
    rintro (rfl | rfl | ⟨i, hi3, hi⟩ | ⟨i, hi5, hi⟩); · omega
    exacts [hfib 2 le_rfl fib_two.symm, hfib i (by omega) hi, hfibm1 i (by omega) hi]
  rw [azZ_eq_zStar, hn, zStar_natSeq_goldenRatio_of_not_fib hk
    ((isExceptional_natSeq_goldenRatio_iff hk).not.mp (hn ▸ hnot_exc))]
/-- Integer-floor lower-Wythoff evaluation: if `(n : ℤ) = ⌊k φ⌋` avoids Fibonacci numbers `fib i`
(`i ≥ 2`) and shifted Fibonacci numbers `fib i - 1` (`i > 4`), then `(azZ n : ℤ) = ⌊k φ^2⌋`. -/
theorem azZ_intCast_of_eq_intFloor_goldenRatio {k : ℤ} {n : ℕ}
    (hn : (n : ℤ) = ⌊(k : ℝ) * Real.goldenRatio⌋)
    (hfib : ∀ i ≥ 2, n ≠ fib i) (hfibm1 : ∀ i > 4, n ≠ fib i - 1) :
    (azZ n : ℤ) = ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋ := by
  obtain ⟨m, rfl, hnm⟩ := eq_natFloor_of_intCast_eq_floor Real.goldenRatio_pos hn
  rw [azZ_of_eq_floor_goldenRatio hnm hfib hfibm1, Int.natCast_floor_eq_floor
    (mul_nonneg m.cast_nonneg Beatty.holderConjugate_goldenRatio.symm.pos.le)]; push_cast; rfl
/-- Boundary counterexample at `k = 1, n = 1` when `fib 2 = 1` is not excluded from the
lower-Wythoff evaluation: `azZ 1 = 1 ≠ 2 = ⌊1 · φ^2⌋₊`. -/
theorem azZ_floor_goldenRatio_one_counterexample :
    1 = ⌊((1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ ∧ (∀ i > 2, 1 ≠ fib i) ∧
      (∀ i > 4, 1 ≠ fib i - 1) ∧ azZ 1 ≠ ⌊((1 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋₊ := by
  refine ⟨by rw [← Beatty.natSeq_def, Beatty.natSeq_goldenRatio_one],
    fun i hi ↦ by have := two_le_fib_of_three_le hi; omega,
    fun i hi ↦ by have := five_le_fib_of_five_le hi; omega, ?_⟩
  rw [← Beatty.natSeq_def, Beatty.natSeq_goldenRatio_sq_one, azZ_one]; decide

private lemma mStar_pos_of_two_le {d : ℕ} (hd : 2 ≤ d) : 1 ≤ mStar d := by
  by_cases hodd : OddFibM1 d
  · rcases hodd with ⟨k, hk1, rfl⟩; rcases eq_or_lt_of_le hk1 with rfl | hk2
    · exact absurd hd (by decide)
    · rw [mStar_of_oddFibM1 ⟨k, hk1, rfl⟩, fibPredShift_fib_two_mul_add_one_sub_one]
      have := three_le_fib_of_four_le (show 4 ≤ 2 * k by omega); omega
  · rw [mStar_of_not_oddFibM1 hodd]
    have h1 : 1 ≤ fibPredShift 2 := by rw [← fib_three_eq, fibPredShift_fib (by decide), fib_two]
    exact h1.trans (fibPredShift_mono hd)

/-- Step-dichotomy flat branch: if `n > 2` and `azM (n - 1) ≠ azZ i` for all `1 ≤ i < n`, then
`azZ n = azM n` and `azM n = azM (n - 1)`. -/
theorem azZ_eq_azM_of_forall_ne {n : ℕ} (hn : 2 < n)
    (h : ∀ i, 1 ≤ i → i < n → azM (n - 1) ≠ azZ i) : azZ n = azM n ∧ azM n = azM (n - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  rw [Nat.add_sub_cancel] at h ⊢; rw [azZ_eq_zStar, azM_eq_mStar, azM_eq_mStar]
  rcases mStar_zStar_step_dichotomy (d := d) (by omega) with ⟨hm, hz⟩ | ⟨_, _, hbr⟩
  · exact ⟨hz.trans hm.symm, hm⟩
  · exfalso; let i₀ := zStarInv (mStar d)
    have hi₀_le : i₀ ≤ d := zStarInv_mStar_le_of_branch2 (by omega) hbr
    have hzi₀ : azZ i₀ = mStar d := (azZ_eq_zStar i₀).trans (rightInverse_zStarInv (mStar d))
    have hi₀_pos : 1 ≤ i₀ := by
      rcases Nat.eq_zero_or_pos i₀ with hi0 | hpos
      · rw [hi0, azZ_zero] at hzi₀; have := mStar_pos_of_two_le (show 2 ≤ d by omega); omega
      · exact hpos
    exact h i₀ hi₀_pos (by omega) (by rw [azM_eq_mStar, hzi₀])
/-- Step-dichotomy jump branch: if `n > 2` and `azM (n - 1) = azZ i` for some `1 ≤ i < n`, then
`azZ n = azM (n - 1) + n + 1` and `azM n = azM (n - 1) + 1`. -/
theorem azZ_eq_add_of_exists_eq {n : ℕ} (hn : 2 < n)
    (h : ∃ i, 1 ≤ i ∧ i < n ∧ azM (n - 1) = azZ i) :
    azZ n = azM (n - 1) + n + 1 ∧ azM n = azM (n - 1) + 1 := by
  rcases h with ⟨i₀, _, hin, heq⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  rw [Nat.add_sub_cancel] at heq ⊢; rw [azZ_eq_zStar, azM_eq_mStar, azM_eq_mStar]
  rcases mStar_zStar_step_dichotomy (d := d) (by omega) with ⟨_, hz⟩ | ⟨hm, hz, _⟩
  · exfalso; rw [azM_eq_mStar] at heq
    exact azZ_ne_of_lt hin (((azZ_eq_zStar (d + 1)).trans hz).trans heq)
  · rw [hz, hm]; exact ⟨rfl, rfl⟩
/-- The sequence `azZ` is surjective onto `ℕ`. -/
theorem azZ_surjective : Function.Surjective azZ := by
  rw [show azZ = zStar from funext azZ_eq_zStar]; exact zStar_bijective.2
/-- The sequence `azZ` is injective on `ℕ`. -/
theorem azZ_injective : Function.Injective azZ := by
  rw [show azZ = zStar from funext azZ_eq_zStar]; exact zStar_bijective.1
/-- `azZ` is a bijection from `ℕ` onto `ℕ`. -/
theorem azZ_bijective : Function.Bijective azZ := ⟨azZ_injective, azZ_surjective⟩
/-- Bundled permutation of `ℕ` induced by the greedy bijection `azZ`. -/
noncomputable def azZPerm : Equiv.Perm ℕ := Equiv.ofBijective azZ azZ_bijective
/-- Applying `azZPerm` evaluates `azZ`. -/
@[simp, grind =] theorem azZPerm_apply (n : ℕ) : azZPerm n = azZ n := by rfl

/-! ### Fibonacci-Synchronized Automata (`zp`, `mp`) and Table 2 -/

private lemma length_zeckendorf_fibSuccShift_add_one {n : ℕ} (hn2 : 2 ∉ n.zeckendorf) :
    (fibSuccShift n + 1).zeckendorf.length = n.zeckendorf.length + 1 := by
  rw [zeckendorf_fibSuccShift_add_one hn2, List.length_append, List.length_map,
    List.length_singleton]
private lemma two_notMem_zeckendorf_fibSuccShift (n : ℕ) : 2 ∉ (fibSuccShift n).zeckendorf :=
  mem_range_fibSuccShift_iff.mp ⟨n, rfl⟩
private lemma two_mem_zeckendorf_fibSuccShift_add_one {n : ℕ} (hn2 : 2 ∉ n.zeckendorf) :
    2 ∈ (fibSuccShift n + 1).zeckendorf := by rw [zeckendorf_fibSuccShift_add_one hn2]; simp
private lemma three_mem_zeckendorf_fibSuccShift_iff (n : ℕ) :
    3 ∈ (fibSuccShift n).zeckendorf ↔ 2 ∈ n.zeckendorf := by
  rw [zeckendorf_fibSuccShift, List.mem_map]
  exact ⟨fun ⟨k, hk, hk3⟩ ↦ (show k = 2 by omega) ▸ hk, fun h ↦ ⟨2, h, rfl⟩⟩
private lemma three_notMem_zeckendorf_of_oddFibM1 {n : ℕ} (h : OddFibM1 n) : 3 ∉ n.zeckendorf := by
  rcases h with ⟨k, _, rfl⟩
  rw [zeckendorf_fib_two_mul_add_one_sub_one, List.mem_reverse, List.mem_map]
  rintro ⟨i, _, hi⟩; omega
private lemma shift_tau_sub_one_zero_one {n x : ℕ} (hn2 : 2 ∈ n.zeckendorf)
    (hx2 : 2 ∉ x.zeckendorf) (hx : x + 1 = fibPredShift n) :
    fibSuccShift x + 1 = fibPredShift (fibSuccShift n) := by
  have h1 := fibSuccShift_add_one_of_two_notMem hx2
  rw [hx, fibSuccShift_fibPredShift_of_two_mem hn2] at h1; rw [fibPredShift_fibSuccShift]; omega
private lemma ne_zero_of_one_le_length_zeckendorf {n : ℕ} (h : 1 ≤ n.zeckendorf.length) :
    n ≠ 0 := by rintro rfl; simp at h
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
private lemma two_notMem_of_three_mem_rep :
    ∀ {l : List ℕ}, l.IsZeckendorfRep → 3 ∈ l → 2 ∉ l
  | [], _, hm3, _ => nomatch hm3
  | c :: t, hl, hm3, hm2 => by
    have hpair := (List.pairwise_cons.mp hl.pairwise_add_two_le).1
    rcases List.mem_cons.mp hm3 with rfl | hm3'
    · rcases List.mem_cons.mp hm2 with h23 | hm2'; · omega
      have := hpair 2 hm2'; omega
    · rcases List.mem_cons.mp hm2 with rfl | hm2'; · have := hpair 3 hm3'; omega
      exact two_notMem_of_three_mem_rep hl.of_cons hm3' hm2'
private lemma getLast_fibSuccShift_even_of_odd {n : ℕ} (hodd : ∀ k ∈ n.zeckendorf.getLast?, Odd k) :
    ∀ k ∈ (fibSuccShift n).zeckendorf.getLast?, 4 ≤ k ∧ Even k := by
  intro k hk
  rw [zeckendorf_fibSuccShift, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hk
  rcases hk with ⟨k₀, hk₀, rfl⟩
  have := (isZeckendorfRep_zeckendorf n).two_le_of_mem (List.mem_of_mem_getLast? hk₀)
  have := Nat.odd_iff.mp (hodd k₀ hk₀); exact ⟨by omega, Nat.even_iff.mpr (by omega)⟩
private lemma getLast_fibSuccShift_odd_of_even {n : ℕ}
    (heven : ∀ k ∈ n.zeckendorf.getLast?, Even k) :
    ∀ k ∈ (fibSuccShift n).zeckendorf.getLast?, Odd k := by
  intro k hk
  rw [zeckendorf_fibSuccShift, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hk
  rcases hk with ⟨k₀, hk₀, rfl⟩
  have := Nat.even_iff.mp (heven k₀ hk₀); exact Nat.odd_iff.mpr (by omega)
private lemma getLast_fibSuccShift_add_one_even {n : ℕ} (hn2 : 2 ∉ n.zeckendorf) :
    ∀ k ∈ (fibSuccShift n + 1).zeckendorf.getLast?, Even k := by
  intro k hk
  rw [zeckendorf_fibSuccShift_add_one hn2, List.getLast?_append_of_ne_nil _ (by simp),
    List.getLast?_singleton, Option.mem_some_iff] at hk; exact hk ▸ ⟨1, rfl⟩
private lemma not_isExceptional_of_two_le_length {n : ℕ} (hlen : 2 ≤ n.zeckendorf.length)
    (hn_odd : ¬ OddFibM1 n) (hn_even : ¬ EvenFibM1 n) : ¬ IsExceptional n := by
  rintro (rfl | rfl | ⟨k, hk3, rfl⟩ | ⟨k, hk5, rfl⟩)
  · simp at hlen
  · have hz1 : (1 : ℕ).zeckendorf = [2] := zeckendorf_fib (k := 2) (by decide)
    rw [hz1] at hlen; simp at hlen
  · rw [zeckendorf_fib (by omega)] at hlen; simp at hlen
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    exacts [hn_even ⟨m, by omega, by simp [two_mul]⟩, hn_odd ⟨m, by omega, rfl⟩]

/-- The `18`-state Fibonacci-synchronized incomplete DFA `zp` computing `azZ` in
most-significant-digit Zeckendorf numeration. -/
@[expose] def azZpDFA : PartialFinDFA (Bool × Bool) where
  stateCount := 18
  step q p := match q.val, p with
    | 0, (false, false) => some 0 | 0, (true, false) => some 1 | 0, (false, true) => some 2
    | 0, (true, true) => some 3 | 1, (false, true) => some 4 | 2, (true, false) => some 5
    | 4, (false, false) => some 6 | 4, (true, false) => some 7 | 5, (false, false) => some 8
    | 5, (false, true) => some 9 | 6, (false, false) => some 6 | 6, (true, false) => some 10
    | 7, (false, true) => some 11 | 8, (false, false) => some 8 | 8, (false, true) => some 12
    | 9, (true, false) => some 13 | 10, (false, true) => some 14 | 11, (true, false) => some 7
    | 11, (false, false) => some 15 | 12, (true, false) => some 16 | 13, (false, true) => some 9
    | 13, (false, false) => some 17 | 14, (true, false) => some 10 | 14, (false, false) => some 15
    | 15, (true, false) => some 10 | 15, (false, false) => some 14 | 16, (false, true) => some 12
    | 16, (false, false) => some 17 | 17, (false, true) => some 12 | 17, (false, false) => some 16
    | _, _ => none
  start := 0
  accept q := decide (q.val ∈ ([0, 3, 7, 8, 11, 14, 16] : List ℕ))

private def azZpInv (q : Fin 18) (n x : ℕ) : Prop := match q.val with
  | 0 => n = 0 ∧ x = 0 | 1 => n = 1 ∧ x = 0 | 2 => n = 0 ∧ x = 1
  | 3 => n = 1 ∧ x = 1 | 4 => n = 2 ∧ x = 1 | 5 => n = 1 ∧ x = 2
  | 6 => (∃ k ≥ 4, n = fib k) ∧ x = fibPredShift n
  | 7 => 4 ≤ n ∧ OddFibM1 n ∧ x + 1 = fibPredShift n
  | 8 => (∃ k ≥ 3, n = fib k) ∧ x = fibSuccShift n
  | 9 => 2 ≤ n ∧ EvenFibM1 n ∧ x = fibSuccShift n + 1
  | 10 => 2 ≤ n.zeckendorf.length ∧ ¬ OddFibM1 n ∧ 2 ∈ n.zeckendorf ∧ x + 1 = fibPredShift n
  | 11 => 7 ≤ n ∧ EvenFibM1 n ∧ x = fibPredShift n
  | 12 => 2 ∉ n.zeckendorf ∧ ¬ EvenFibM1 n ∧ x = fibSuccShift n + 1 ∧
      (2 ≤ n.zeckendorf.length ∨ ∃ k ≥ 4, n = fib k)
  | 13 => 4 ≤ n ∧ OddFibM1 n ∧ x = fibSuccShift n
  | 14 => 2 ≤ n.zeckendorf.length ∧ ¬ EvenFibM1 n ∧
      (∀ k ∈ n.zeckendorf.getLast?, Odd k) ∧ x = fibPredShift n
  | 15 => 2 ≤ n.zeckendorf.length ∧
      (∀ k ∈ n.zeckendorf.getLast?, 4 ≤ k ∧ Even k) ∧ x = fibPredShift n
  | 16 => 2 ≤ n.zeckendorf.length ∧ ¬ OddFibM1 n ∧
      (∀ k ∈ n.zeckendorf.getLast?, Even k) ∧ x = fibSuccShift n
  | _ => 2 ≤ n.zeckendorf.length ∧ (∀ k ∈ n.zeckendorf.getLast?, Odd k) ∧ x = fibSuccShift n

private def azZpCert : List (Bool × List (Fin 18)) :=
  [(false, [0, 2]), (true, [1, 3, 5]), (false, [4, 8, 9]), (false, [6, 8, 12]), (true, [7, 13]),
    (true, [10, 16]), (false, [9, 11, 17]), (false, [12, 14, 17]), (false, [12, 15, 16])]

private lemma azZp_to_10 {n : ℕ} (hlen : 1 ≤ n.zeckendorf.length) (hne : ¬ EvenFibM1 n)
    (hn2 : 2 ∉ n.zeckendorf) :
    2 ≤ (fibSuccShift n + 1).zeckendorf.length ∧ ¬ OddFibM1 (fibSuccShift n + 1) ∧
      2 ∈ (fibSuccShift n + 1).zeckendorf ∧
      fibSuccShift (fibPredShift n) + 1 = fibPredShift (fibSuccShift n + 1) :=
  ⟨by rw [length_zeckendorf_fibSuccShift_add_one hn2]; omega,
    oddFibM1_fibSuccShift_add_one_iff.not.mpr hne, two_mem_zeckendorf_fibSuccShift_add_one hn2,
    by rw [fibSuccShift_fibPredShift_of_two_notMem hn2, fibPredShift_fibSuccShift_add_one]⟩
private lemma azZp_to_12 {n : ℕ} (hlen : 2 ≤ n.zeckendorf.length) (hno : ¬ OddFibM1 n) :
    2 ∉ (fibSuccShift n).zeckendorf ∧ ¬ EvenFibM1 (fibSuccShift n) ∧
      fibSuccShift (fibSuccShift n) + 1 = fibSuccShift (fibSuccShift n) + 1 ∧
      (2 ≤ (fibSuccShift n).zeckendorf.length ∨ ∃ k ≥ 4, fibSuccShift n = fib k) :=
  ⟨two_notMem_zeckendorf_fibSuccShift n,
    not_evenFibM1_fibSuccShift (ne_zero_of_one_le_length_zeckendorf (by omega)) hno,
    rfl, Or.inl (by rwa [length_zeckendorf_fibSuccShift])⟩

private lemma azZpInv_step (q : Fin 18) (a b : Bool) (q' : Fin 18) (n x : ℕ)
    (hinv : azZpInv q n x) (hstep : azZpDFA.step q (a, b) = some q')
    (ha2 : a = true → 2 ∉ n.zeckendorf) (hb2 : b = true → 2 ∉ x.zeckendorf) :
    azZpInv q' (fibSuccShift n + a.toNat) (fibSuccShift x + b.toNat) := by
  have hs1 : fibSuccShift 1 = 2 := by
    simpa [fib_two, fib_three_eq] using fibSuccShift_fib (k := 2) (by decide)
  have hs2 : fibSuccShift 2 = 3 := by
    simpa [fib_three_eq, fib_four_eq] using fibSuccShift_fib (k := 3) (by decide)
  fin_cases q <;> cases a <;> cases b <;>
    simp only [azZpDFA, Bool.toNat_false, Bool.toNat_true, add_zero] at hstep ⊢
  all_goals try contradiction
  all_goals (obtain ⟨rfl⟩ := Option.some.injEq _ _ ▸ hstep; dsimp only [azZpInv] at hinv ⊢)
  all_goals try (rcases hinv with ⟨rfl, rfl⟩; simp [hs1]; done)
  · rcases hinv with ⟨rfl, rfl⟩; rw [hs2, hs1]; exact ⟨⟨4, le_rfl, fib_four_eq.symm⟩,
      by rw [← fib_four_eq, fibPredShift_fib (by decide), fib_three_eq]⟩
  · rcases hinv with ⟨rfl, rfl⟩; rw [hs2, hs1, show (3 + 1 : ℕ) = 4 from rfl]
    have hp4 := fibPredShift_fib_two_mul_add_one_sub_one 2
    exact ⟨le_rfl, ⟨2, by decide, by decide⟩, by simpa [fib_five_eq, fib_four_eq] using hp4.symm⟩
  · rcases hinv with ⟨rfl, rfl⟩; rw [hs1]; exact ⟨⟨3, le_rfl, fib_three_eq.symm⟩, rfl⟩
  · rcases hinv with ⟨rfl, rfl⟩; rw [hs1, hs2]
    exact ⟨le_rfl, ⟨2, by decide, by rw [fib_four_eq]⟩, rfl⟩
  · rcases hinv with ⟨⟨k, hk4, rfl⟩, rfl⟩
    have hnot2 : 2 ∉ (fib k).zeckendorf := by
      rw [zeckendorf_fib (by omega), List.mem_singleton]; omega
    exact ⟨⟨k + 1, by omega, fibSuccShift_fib (by omega)⟩,
      by rw [fibSuccShift_fibPredShift_of_two_notMem hnot2, fibPredShift_fibSuccShift]⟩
  · rcases hinv with ⟨⟨k, hk4, rfl⟩, rfl⟩
    refine azZp_to_10 (by rw [zeckendorf_fib (by omega), List.length_singleton]) ?_ (ha2 rfl)
    rintro ⟨m, hm1, hm⟩; rcases lt_or_ge m 3 with hm3 | hm3
    · interval_cases m
      · have := three_le_fib_of_four_le hk4; simp at hm; omega
      · have := three_le_fib_of_four_le hk4; have : fib (2 * 2) - 1 = 2 := (by decide); omega
    · exact fib_sub_one_ne_fib (by omega) k hm.symm
  · rcases hinv with ⟨hn4, ho, hx⟩; have := fibSuccShift_le_iff.mpr hn4
    have : fibSuccShift 4 = 7 := by
      rw [fibSuccShift_eq_add_fibPredShift, show (4 : ℕ) = fib 5 - 1 by decide,
        fibPredShift_fib_two_mul_add_one_sub_one 2, fib_four_eq]; decide
    exact ⟨by omega, (evenFibM1_fibSuccShift_iff n).mpr (Or.inr ho),
      shift_tau_sub_one_zero_one (two_mem_zeckendorf_of_oddFibM1 ho) (hb2 rfl) hx⟩
  · rcases hinv with ⟨⟨k, hk3, rfl⟩, rfl⟩
    exact ⟨⟨k + 1, by omega, fibSuccShift_fib (by omega)⟩, rfl⟩
  · rcases hinv with ⟨⟨k, hk3, rfl⟩, rfl⟩
    refine ⟨two_notMem_zeckendorf_fibSuccShift _, not_evenFibM1_fibSuccShift ?_ ?_, rfl,
      Or.inr ⟨k + 1, by omega, fibSuccShift_fib (by omega)⟩⟩
    · have := two_le_fib_of_three_le hk3; omega
    · rintro ⟨m, hm1, hm⟩; rcases eq_or_lt_of_le hm1 with rfl | hm2
      · have := two_le_fib_of_three_le hk3; have : fib (2 * 1 + 1) - 1 = 1 := (by decide); omega
      · exact fib_sub_one_ne_fib (by omega) k hm.symm
  · rcases hinv with ⟨hn2, he, rfl⟩; have := lt_fibSuccShift (show 1 ≤ n by omega)
    exact ⟨by omega, oddFibM1_fibSuccShift_add_one_iff.mpr he, rfl⟩
  · rcases hinv with ⟨hlen, hn_odd, hn2, hx⟩
    refine ⟨by rwa [length_zeckendorf_fibSuccShift],
      not_evenFibM1_fibSuccShift (ne_zero_of_one_le_length_zeckendorf (by omega)) hn_odd,
      getLast_fibSuccShift_odd_of_even fun j hj ↦ ?_,
      shift_tau_sub_one_zero_one hn2 (hb2 rfl) hx⟩
    rw [getLast_zeckendorf_eq_some_two_of_two_mem hn2, Option.mem_some_iff] at hj
    exact hj ▸ ⟨1, rfl⟩
  · rcases hinv with ⟨hn7, he, rfl⟩; have hnot2 := two_notMem_zeckendorf_of_evenFibM1 he
    have hlen : 2 ≤ n.zeckendorf.length := by
      rcases he with ⟨k, hk1, rfl⟩; rcases lt_or_ge k 3 with hlt | hk3
      · interval_cases k <;> exact absurd hn7 (by decide)
      · rw [zeckendorf_fib_two_mul_sub_one hk1, List.length_reverse, List.length_map,
          List.length_range]; omega
    exact ⟨by rwa [length_zeckendorf_fibSuccShift],
      getLast_fibSuccShift_even_of_odd (getLast_zeckendorf_odd_of_evenFibM1 he),
      by rw [fibSuccShift_fibPredShift_of_two_notMem hnot2, fibPredShift_fibSuccShift]⟩
  · rcases hinv with ⟨hn7, he, rfl⟩; have hnot2 := ha2 rfl
    have := lt_fibSuccShift (show 1 ≤ n by omega)
    exact ⟨by omega, oddFibM1_fibSuccShift_add_one_iff.mpr he,
      by rw [fibSuccShift_fibPredShift_of_two_notMem hnot2, fibPredShift_fibSuccShift_add_one]⟩
  · rcases hinv with ⟨hn2, hn_even, rfl, hlen_or⟩
    refine ⟨?_, oddFibM1_fibSuccShift_add_one_iff.not.mpr hn_even,
      getLast_fibSuccShift_add_one_even hn2, rfl⟩
    rw [length_zeckendorf_fibSuccShift_add_one hn2]
    rcases hlen_or with hlen | ⟨k, hk4, rfl⟩; · omega
    rw [zeckendorf_fib (by omega), List.length_singleton]
  · rcases hinv with ⟨hn4, ho, rfl⟩
    have hlen : 2 ≤ n.zeckendorf.length := by
      rcases ho with ⟨k, hk1, rfl⟩; rcases eq_or_lt_of_le hk1 with rfl | hk2
      · exact absurd hn4 (by decide)
      · rwa [length_zeckendorf_fib_two_mul_add_one_sub_one]
    exact ⟨by rwa [length_zeckendorf_fibSuccShift],
      getLast_fibSuccShift_odd_of_even (getLast_zeckendorf_even_of_oddFibM1 ho), rfl⟩
  · rcases hinv with ⟨hn4, ho, rfl⟩; have := lt_fibSuccShift (show 1 ≤ n by omega)
    exact ⟨by omega, (evenFibM1_fibSuccShift_iff n).mpr (Or.inr ho), rfl⟩
  · rcases hinv with ⟨hlen, _, hodd, rfl⟩
    have hnot2 : 2 ∉ n.zeckendorf := fun h2 ↦
      absurd (hodd 2 (by simp [getLast_zeckendorf_eq_some_two_of_two_mem h2])) (by decide)
    exact ⟨by rwa [length_zeckendorf_fibSuccShift], getLast_fibSuccShift_even_of_odd hodd,
      by rw [fibSuccShift_fibPredShift_of_two_notMem hnot2, fibPredShift_fibSuccShift]⟩
  · rcases hinv with ⟨hlen, hn_even, _, rfl⟩; exact azZp_to_10 (by omega) hn_even (ha2 rfl)
  · rcases hinv with ⟨hlen, h4ev, rfl⟩
    have hnot2 : 2 ∉ n.zeckendorf := fun h2 ↦ by
      have := (h4ev 2 (by simp [getLast_zeckendorf_eq_some_two_of_two_mem h2])).1; omega
    exact ⟨by rwa [length_zeckendorf_fibSuccShift],
      not_evenFibM1_fibSuccShift (ne_zero_of_one_le_length_zeckendorf (by omega))
        (fun ho ↦ hnot2 (two_mem_zeckendorf_of_oddFibM1 ho)),
      getLast_fibSuccShift_odd_of_even fun k hk ↦ (h4ev k hk).2,
      by rw [fibSuccShift_fibPredShift_of_two_notMem hnot2, fibPredShift_fibSuccShift]⟩
  · rcases hinv with ⟨hlen, h4ev, rfl⟩
    obtain ⟨k₀, hk₀⟩ := exists_mem_zeckendorf_getLast_of_len (n := n) (by omega)
    exact azZp_to_10 (by omega) (fun he ↦ Nat.not_odd_iff_even.mpr (h4ev k₀ hk₀).2
      (getLast_zeckendorf_odd_of_evenFibM1 he k₀ hk₀)) (ha2 rfl)
  · rcases hinv with ⟨hlen, _, heven, rfl⟩
    exact ⟨by rwa [length_zeckendorf_fibSuccShift], getLast_fibSuccShift_odd_of_even heven, rfl⟩
  · rcases hinv with ⟨hlen, hn_odd, _, rfl⟩; exact azZp_to_12 hlen hn_odd
  · rcases hinv with ⟨hlen, hodd, rfl⟩
    exact ⟨by rwa [length_zeckendorf_fibSuccShift], not_oddFibM1_fibSuccShift n,
      fun k hk ↦ (getLast_fibSuccShift_even_of_odd hodd k hk).2, rfl⟩
  · rcases hinv with ⟨hlen, hodd, rfl⟩
    obtain ⟨k₀, hk₀⟩ := exists_mem_zeckendorf_getLast_of_len (n := n) (by omega)
    exact azZp_to_12 hlen (fun ho ↦ Nat.not_odd_iff_even.mpr
      (getLast_zeckendorf_even_of_oddFibM1 ho k₀ hk₀) (hodd k₀ hk₀))

/-- `azZpDFA` computes `azZ` in synchronized MSD Zeckendorf numeration. -/
theorem computesZeckendorfFun_azZpDFA : azZpDFA.ComputesZeckendorfFun azZ := by
  refine PartialFinDFA.computesZeckendorfFun_of_cert_of_invariant
    (cert := azZpCert) (by decide) azZpInv ⟨rfl, rfl⟩ azZpInv_step ?_
  intro q n x hacc hinv; fin_cases q <;> simp only [azZpDFA, decide_eq_true_eq] at hacc
  all_goals try exact absurd hacc (by decide)
  all_goals try (rcases hinv with ⟨rfl, rfl⟩; simp)
  · dsimp only [azZpInv] at hinv; rcases hinv with ⟨hn4, ⟨k, hk1, rfl⟩, hx⟩
    rcases eq_or_lt_of_le hk1 with rfl | hk2; · exact absurd hn4 (by decide)
    rw [azZ_fib_sub_one (by omega), show 2 * k + 1 - 1 = 2 * k by omega]
    rw [fibPredShift_fib_two_mul_add_one_sub_one] at hx; omega
  · dsimp only [azZpInv] at hinv; rcases hinv with ⟨⟨k, hk3, rfl⟩, rfl⟩
    rw [azZ_fib hk3, fibSuccShift_fib (by omega)]
  · dsimp only [azZpInv] at hinv; rcases hinv with ⟨hn7, ⟨k, hk1, rfl⟩, rfl⟩
    rcases lt_or_ge k 3 with hlt | hk3; · interval_cases k <;> exact absurd hn7 (by decide)
    rw [azZ_fib_sub_one (by omega), fibPredShift_fib_two_mul_sub_one hk1]
  · dsimp only [azZpInv] at hinv; rcases hinv with ⟨hlen, hn_even, hodd, rfl⟩
    obtain ⟨k₀, hk₀⟩ := exists_mem_zeckendorf_getLast_of_len (n := n) (by omega)
    have hn_odd : ¬ OddFibM1 n := fun ho ↦
      Nat.not_odd_iff_even.mpr (getLast_zeckendorf_even_of_oddFibM1 ho k₀ hk₀) (hodd k₀ hk₀)
    have hnot_ev : ¬ ∀ j ∈ n.zeckendorf.getLast?, Even j := fun hev ↦
      Nat.not_odd_iff_even.mpr (hev k₀ hk₀) (hodd k₀ hk₀)
    rw [azZ_eq_zStar, zStar_of_not_isExceptional
      (not_isExceptional_of_two_le_length hlen hn_odd hn_even)]; split_ifs; rfl
  · dsimp only [azZpInv] at hinv; rcases hinv with ⟨hlen, hn_odd, heven, rfl⟩
    obtain ⟨k₀, hk₀⟩ := exists_mem_zeckendorf_getLast_of_len (n := n) (by omega)
    have hn_even : ¬ EvenFibM1 n := fun he ↦
      Nat.not_odd_iff_even.mpr (heven k₀ hk₀) (getLast_zeckendorf_odd_of_evenFibM1 he k₀ hk₀)
    rw [azZ_eq_zStar, zStar_of_not_isExceptional
      (not_isExceptional_of_two_le_length hlen hn_odd hn_even)]; split_ifs; rfl

/-- The `8`-state Fibonacci-synchronized incomplete DFA `mp` computing `azM` in
most-significant-digit Zeckendorf numeration. -/
@[expose] def azMpDFA : PartialFinDFA (Bool × Bool) where
  stateCount := 8
  step q p := match q.val, p with
    | 0, (false, false) => some 0 | 0, (true, false) => some 1 | 1, (false, true) => some 2
    | 2, (true, false) => some 1 | 2, (false, false) => some 3
    | 3, (false, false) => some 3 | 3, (true, false) => some 4 | 3, (true, true) => some 5
    | 4, (false, true) => some 6 | 5, (false, false) => some 7
    | 6, (false, false) => some 3 | 6, (true, false) => some 4 | 7, (true, false) => some 5
    | _, _ => none
  start := 0
  accept q := decide (q.val ∈ ([0, 1, 2, 3, 5, 6] : List ℕ))

private def azMpInv (q : Fin 8) (n x : ℕ) : Prop := match q.val with
  | 0 => n = 0 ∧ x = 0 | 1 => 1 ≤ n ∧ OddFibM1 n ∧ x + 1 = fibPredShift n
  | 2 => 2 ≤ n ∧ EvenFibM1 n ∧ x = fibPredShift n
  | 3 => 3 ≤ n ∧ ¬ OddFibM1 n ∧ ¬ EvenFibM1 n ∧ 2 ∉ n.zeckendorf ∧ x = fibPredShift n
  | 4 => ¬ OddFibM1 n ∧ 2 ∈ n.zeckendorf ∧ x + 1 = fibPredShift n
  | 5 => ¬ OddFibM1 n ∧ 2 ∈ n.zeckendorf ∧ x = fibPredShift n
  | 6 => ¬ EvenFibM1 n ∧ 3 ∈ n.zeckendorf ∧ x = fibPredShift n
  | _ => ¬ EvenFibM1 n ∧ 3 ∈ n.zeckendorf ∧ x = fibPredShift n + 1

private def azMpCert : List (Bool × List (Fin 8)) :=
  [(false, [0]), (true, [1]), (false, [2]), (false, [3]), (true, [4, 5]), (false, [6, 7])]

/-- `azMpDFA` computes `azM` in synchronized MSD Zeckendorf numeration. -/
theorem computesZeckendorfFun_azMpDFA : azMpDFA.ComputesZeckendorfFun azM := by
  refine PartialFinDFA.computesZeckendorfFun_of_cert_of_invariant
    (cert := azMpCert) (by decide) azMpInv ⟨rfl, rfl⟩ ?_ ?_
  · intro q a b q' n x hinv hstep ha2 hb2
    have hs2 : fibSuccShift 2 = 3 := by
      simpa [fib_three_eq, fib_four_eq] using fibSuccShift_fib (k := 3) (by decide)
    have to3 : ∀ {m : ℕ}, 2 ≤ m → ¬ OddFibM1 m → 2 ∉ m.zeckendorf →
        3 ≤ fibSuccShift m ∧ ¬ OddFibM1 (fibSuccShift m) ∧ ¬ EvenFibM1 (fibSuccShift m) ∧
          2 ∉ (fibSuccShift m).zeckendorf ∧
          fibSuccShift (fibPredShift m) = fibPredShift (fibSuccShift m) := fun {m} hm2 hno hm2' ↦ by
      have := fibSuccShift_le_iff.mpr hm2
      exact ⟨by omega, not_oddFibM1_fibSuccShift m, not_evenFibM1_fibSuccShift (by omega) hno,
        two_notMem_zeckendorf_fibSuccShift m,
        by rw [fibSuccShift_fibPredShift_of_two_notMem hm2', fibPredShift_fibSuccShift]⟩
    have to45 : ∀ {m : ℕ}, ¬ EvenFibM1 m → 2 ∉ m.zeckendorf →
        ¬ OddFibM1 (fibSuccShift m + 1) ∧ 2 ∈ (fibSuccShift m + 1).zeckendorf ∧
          fibSuccShift (fibPredShift m) + 1 = fibPredShift (fibSuccShift m + 1) :=
      fun hne hm2 ↦ ⟨oddFibM1_fibSuccShift_add_one_iff.not.mpr hne,
        two_mem_zeckendorf_fibSuccShift_add_one hm2,
        by rw [fibSuccShift_fibPredShift_of_two_notMem hm2, fibPredShift_fibSuccShift_add_one]⟩
    fin_cases q <;> cases a <;> cases b <;>
      simp only [azMpDFA, Bool.toNat_false, Bool.toNat_true, add_zero] at hstep ⊢
    all_goals try contradiction
    all_goals (obtain ⟨rfl⟩ := Option.some.injEq _ _ ▸ hstep; dsimp only [azMpInv] at hinv ⊢)
    · rcases hinv with ⟨rfl, rfl⟩; simp
    · rcases hinv with ⟨rfl, rfl⟩; rw [fibSuccShift_zero]
      exact ⟨le_rfl, ⟨1, le_rfl, by decide⟩, fibPredShift_one.symm⟩
    · rcases hinv with ⟨hn1, ho, hx⟩; have := lt_fibSuccShift hn1
      exact ⟨by omega, (evenFibM1_fibSuccShift_iff n).mpr (Or.inr ho),
        shift_tau_sub_one_zero_one (two_mem_zeckendorf_of_oddFibM1 ho) (hb2 rfl) hx⟩
    · rcases hinv with ⟨hn2, he, rfl⟩
      exact to3 hn2 (not_oddFibM1_of_evenFibM1 he) (two_notMem_zeckendorf_of_evenFibM1 he)
    · rcases hinv with ⟨hn2, he, rfl⟩; have hnot2 := ha2 rfl
      have := lt_fibSuccShift (show 1 ≤ n by omega)
      exact ⟨by omega, oddFibM1_fibSuccShift_add_one_iff.mpr he,
        by rw [fibSuccShift_fibPredShift_of_two_notMem hnot2, fibPredShift_fibSuccShift_add_one]⟩
    · rcases hinv with ⟨hn3, hn_odd, _, hn2, rfl⟩; exact to3 (by omega) hn_odd hn2
    · rcases hinv with ⟨_, _, hn_even, hn2, rfl⟩; exact to45 hn_even hn2
    · rcases hinv with ⟨_, _, hn_even, hn2, rfl⟩; exact to45 hn_even hn2
    · rcases hinv with ⟨hn_odd, hn2, hx⟩
      exact ⟨not_evenFibM1_fibSuccShift (by rintro rfl; simp at hn2) hn_odd,
        (three_mem_zeckendorf_fibSuccShift_iff n).mpr hn2,
        shift_tau_sub_one_zero_one hn2 (hb2 rfl) hx⟩
    · rcases hinv with ⟨hn_odd, hn2, rfl⟩
      exact ⟨not_evenFibM1_fibSuccShift (by rintro rfl; simp at hn2) hn_odd,
        (three_mem_zeckendorf_fibSuccShift_iff n).mpr hn2,
        by rw [fibSuccShift_fibPredShift_of_two_mem hn2, fibPredShift_fibSuccShift]⟩
    · rcases hinv with ⟨_, hn3_mem, rfl⟩
      have hn_ge2 : 2 ≤ n := by
        have hle : fib 3 ≤ (n.zeckendorf.map fib).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨3, hn3_mem, rfl⟩)
        rwa [sum_zeckendorf_fib, fib_three_eq] at hle
      exact to3 hn_ge2 (fun ho ↦ three_notMem_zeckendorf_of_oddFibM1 ho hn3_mem)
        (two_notMem_of_three_mem_rep (isZeckendorfRep_zeckendorf n) hn3_mem)
    · rcases hinv with ⟨hn_even, _, rfl⟩; exact to45 hn_even (ha2 rfl)
    · rcases hinv with ⟨hn_even, hn3_mem, rfl⟩; have hnot2 := ha2 rfl
      have h2_tau : 2 ∈ (fibPredShift n).zeckendorf := by
        rwa [← three_mem_zeckendorf_fibSuccShift_iff,
          fibSuccShift_fibPredShift_of_two_notMem hnot2]
      exact ⟨oddFibM1_fibSuccShift_add_one_iff.not.mpr hn_even,
        two_mem_zeckendorf_fibSuccShift_add_one hnot2,
        by rw [fibSuccShift_add_one_of_two_mem h2_tau,
          fibSuccShift_fibPredShift_of_two_notMem hnot2, fibPredShift_fibSuccShift_add_one]⟩
  · intro q n x hacc hinv; fin_cases q <;> simp only [azMpDFA, decide_eq_true_eq] at hacc
    all_goals try exact absurd hacc (by decide)
    · rcases hinv with ⟨rfl, rfl⟩; simp
    · dsimp only [azMpInv] at hinv; rcases hinv with ⟨_, ho, hx⟩
      rw [azM_eq_mStar, mStar_of_oddFibM1 ho]; omega
    · dsimp only [azMpInv] at hinv; rcases hinv with ⟨_, he, rfl⟩
      rw [azM_eq_mStar, mStar_of_not_oddFibM1 (not_oddFibM1_of_evenFibM1 he)]
    · dsimp only [azMpInv] at hinv; rcases hinv with ⟨_, hno, _, _, rfl⟩
      rw [azM_eq_mStar, mStar_of_not_oddFibM1 hno]
    · dsimp only [azMpInv] at hinv; rcases hinv with ⟨hno, _, rfl⟩
      rw [azM_eq_mStar, mStar_of_not_oddFibM1 hno]
    · dsimp only [azMpInv] at hinv; rcases hinv with ⟨_, hn3, rfl⟩
      rw [azM_eq_mStar, mStar_of_not_oddFibM1 (fun ho ↦ three_notMem_zeckendorf_of_oddFibM1 ho hn3)]

private lemma azZM_table2_all :
    (List.range 20).map azZ =
        [0, 1, 3, 5, 2, 8, 10, 4, 13, 15, 6, 18, 7, 21, 23, 9, 26, 28, 11, 31] ∧
      (List.range 20).map azM =
        [0, 0, 1, 2, 2, 3, 4, 4, 5, 6, 6, 7, 7, 8, 9, 9, 10, 11, 11, 12] := by
  have hz0 := azZ_zero; have hm0 := azM_zero; have hz1 := azZ_one; have hm1 := azM_one
  have hz2 : azZ 2 = 3 := by simpa [fib_three_eq, fib_four_eq] using azZ_fib (k := 3) (by decide)
  have hm2 : azM 2 = 1 := by
    have h := mul_azM 2; simp only [Finset.Icc_self, Finset.sum_singleton, hz2] at h; omega
  have stepF (d n i : ℕ) (heq : azM d = azZ i) (hd : 2 ≤ d := by decide)
      (hnd : n = d + 1 := by rfl) (hi1 : 1 ≤ i := by decide) (hi2 : i ≤ d := by decide) :
      azZ n = azM d + d + 2 ∧ azM n = azM d + 1 := by
    subst hnd
    obtain ⟨hz, hm⟩ := azZ_eq_add_of_exists_eq (n := d + 1) (by omega) ⟨i, hi1, by omega, heq⟩
    rw [Nat.add_sub_cancel] at hz hm; exact ⟨by omega, hm⟩
  have stepE (d n : ℕ) (hne : ∀ i, 1 ≤ i → i ≤ d → azM d ≠ azZ i) (hd : 2 ≤ d := by decide)
      (hnd : n = d + 1 := by rfl) : azZ n = azM d ∧ azM n = azM d := by
    subst hnd; obtain ⟨hz, hm⟩ := azZ_eq_azM_of_forall_ne (n := d + 1) (by omega)
      (fun i hi1 hi2 ↦ by rw [Nat.add_sub_cancel]; exact hne i hi1 (by omega))
    rw [Nat.add_sub_cancel] at hm; exact ⟨hz.trans hm, hm⟩
  have stepSub (d n : ℕ) (hd : 2 ≤ d := by decide) (hnd : n = d + 1 := by rfl) :
      (n + 1) * azM n - n * azM d = azZ n := by
    subst hnd; simpa using azZ_eq_sub_mul_azM (n := d + 1) (by omega)
  have hf6 : fib 6 = 8 := (by decide); have hf7 : fib 7 = 13 := (by decide)
  obtain ⟨hz3, hm3⟩ := stepF 2 3 1 (by omega)
  have hz4 : azZ 4 = 2 := by
    simpa [fib_five_eq, fib_four_eq] using azZ_fib_sub_one (k := 5) (by decide)
  have hm4 : azM 4 = 2 := by have := stepSub 3 4; omega
  obtain ⟨hz5, hm5⟩ := stepF 4 5 4 (by omega); obtain ⟨hz6, hm6⟩ := stepF 5 6 2 (by omega)
  have hz7 : azZ 7 = 4 := by simpa [hf6, fib_five_eq] using azZ_fib_sub_one (k := 6) (by decide)
  have hm7 : azM 7 = 4 := by have := stepSub 6 7; omega
  obtain ⟨hz8, hm8⟩ := stepF 7 8 7 (by omega); obtain ⟨hz9, hm9⟩ := stepF 8 9 3 (by omega)
  obtain ⟨hz10, hm10⟩ := stepE 9 10 (fun i _ _ ↦ by interval_cases i <;> omega)
  obtain ⟨hz11, hm11⟩ := stepF 10 11 10 (by omega)
  have hz12 : azZ 12 = 7 := by simpa [hf7, hf6] using azZ_fib_sub_one (k := 7) (by decide)
  have hm12 : azM 12 = 7 := by have := stepSub 11 12; omega
  obtain ⟨hz13, hm13⟩ := stepF 12 13 12 (by omega); obtain ⟨hz14, hm14⟩ := stepF 13 14 5 (by omega)
  obtain ⟨hz15, hm15⟩ := stepE 14 15 (fun i _ _ ↦ by interval_cases i <;> omega)
  obtain ⟨hz16, hm16⟩ := stepF 15 16 15 (by omega); obtain ⟨hz17, hm17⟩ := stepF 16 17 6 (by omega)
  obtain ⟨hz18, hm18⟩ := stepE 17 18 (fun i _ _ ↦ by interval_cases i <;> omega)
  obtain ⟨hz19, hm19⟩ := stepF 18 19 18 (by omega)
  refine ⟨List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_,
    List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_⟩ <;>
  · simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range]
    interval_cases i <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;> omega

/-- Initial twenty values of `azZ` (`n = 0, ..., 19`). -/
theorem azZ_table2_values : (List.range 20).map azZ =
    [0, 1, 3, 5, 2, 8, 10, 4, 13, 15, 6, 18, 7, 21, 23, 9, 26, 28, 11, 31] := azZM_table2_all.1
/-- Initial twenty values of `azM` (`n = 0, ..., 19`). -/
theorem azM_table2_values : (List.range 20).map azM =
    [0, 0, 1, 2, 2, 3, 4, 4, 5, 6, 6, 7, 7, 8, 9, 9, 10, 11, 11, 12] := azZM_table2_all.2

end Papers.arxiv_2308_06544
