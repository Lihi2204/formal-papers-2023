module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Anatoly Zavyalov,
   "Transduction of Automatic Sequences and Applications", arXiv:2303.15203 (v1),
   https://arxiv.org/abs/2303.15203v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.FibonacciWord
public import PaperLib.Computability.AutomaticSequence.Transducer
public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.NumberTheory.Additive.ChungGraham.GoldenShift
public import Papers.arxiv_2303_15203.Dekking
public import Papers.arxiv_2303_15203.NonuniformNumeration
public import Papers.arxiv_2303_15203.Preliminaries
public import Papers.arxiv_2303_15203.ThueMorseRunningSum
public import TauCeti.Computability.DFAO

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Computability.AutomaticSequence.ReadingDirection
import TauCeti.Data.Nat.Digits

/-!
# Second-to-Last Zeckendorf Bit, Fibonacci Word Sum, and LSD-First Transductions

This module formalizes Sections 6.2 and 6.3 (plus Appendix `TSUM1_REV.txt`) of Jeffrey Shallit
and Anatoly Zavyalov, *Transduction of Automatic Sequences and Applications*
(`arXiv:2303.15203v1`), under standard Lean axioms:

- **Section 6.2 (`s(n)`, `s'(n)`, and the infinite Fibonacci word)**:
  - `sSeq n := Nat.zeckendorfDigit n 3` and `sPrimeSeq n := 1 - sSeq n`, matched with the
    second-to-last bit of `zeckendorfRepr n` and verified against Table `slzeck` (`0 ≤ n ≤ 16`).
  - **Erratum 2** (`arxiv2.tex`, L1181): disproof at `n = 2` of the literal OEIS display formula
    `⌊(n + 2) * τ⌋ - ⌊n * τ⌋ - 3`, together with the proof of the repaired floor identity
    `sSeq n = ⌊(n + 3) * τ⌋₊ - ⌊(n + 1) * τ⌋₊ - 3` (matching L1191–1192).
  - **Erratum 3** (`arxiv2.tex`, L1199): disproof at `n = 3` of the literal formula
    `(∑_{0 ≤ i ≤ n} s'(n)) mod 2`, together with the proof of the repaired theorem
    `(if List.fibonacciWord (n + 1) then 1 else 0) =`
    `(∑ i ∈ Finset.range (n + 1), sPrimeSeq i) % 2` and its `runSum2Transducer` realization.
- **Section 6.3 (Transducing `lsd`-first automatic sequences)**:
  - The Allouche–Shallit Reversal Theorem (4.3.3–4.3.4) via both `TauCeti.DFAO.reverse`
    (`≤ |Δ| ^ |Q|`) and the explicit `Q → Δ` function-state construction.
  - Closure of `lsd`-`k` automatic sequences under `1`-uniform transduction via the
    reverse → Dekking → reverse pipeline, exponential worst-case complexity bound (L1263), and
    the generalized `𝒩`-automatic `lsd` extension remark (L1265).
  - Explicit `7`-state `tsum1RevDFAO` (`TSUM1_REV`) and `10`-state `tsum2RevDFAO` (`TSUM2_REV`),
    proving they compute `t_1` and `t_2` on all binary words in `lsd`-`2` order and agree with
    `tsum1DFAO` / `tsum2DFAO` under word reversal.
-/

@[expose] public section

namespace Papers.arxiv_2303_15203

open PaperLib Computability Finset TauCeti

/-! ### Section 6.2: Second-to-last Zeckendorf bit, Errata 2 & 3, and Fibonacci word -/

section SecondToLastZeckendorfBit

private local instance instIsTransGapDec : IsTrans ℕ fun a b ↦ b + 2 ≤ a :=
  ⟨fun _ _ _ _ _ ↦ by omega⟩

private local instance instIsTransGapInc : IsTrans ℕ fun a b ↦ a + 2 ≤ b :=
  ⟨fun _ _ _ _ _ ↦ by omega⟩

/-- Second-to-last bit `s(n)` of the msd Fibonacci (Zeckendorf) representation of `n`,
i.e., `Nat.zeckendorfDigit n 3` (the coefficient of `F_3 = 2`). -/
def sSeq (n : ℕ) : ℕ := Nat.zeckendorfDigit n 3
/-- Definitional unfolding of `sSeq`. -/
theorem sSeq_def (n : ℕ) : sSeq n = Nat.zeckendorfDigit n 3 := rfl
/-- Complement `s'(n) = 1 - s(n)` of `sSeq`. -/
def sPrimeSeq (n : ℕ) : ℕ := 1 - sSeq n
/-- Definitional unfolding of `sPrimeSeq`. -/
theorem sPrimeSeq_def (n : ℕ) : sPrimeSeq n = 1 - sSeq n := rfl

/-- `sSeq n` is either `0` or `1`. -/
theorem sSeq_eq_zero_or_one (n : ℕ) : sSeq n = 0 ∨ sSeq n = 1 :=
  Nat.zeckendorfDigit_eq_zero_or_one n 3
/-- `sSeq n < 2`. -/
theorem sSeq_lt_two (n : ℕ) : sSeq n < 2 := Nat.zeckendorfDigit_lt_two n 3
/-- `sSeq n = 1 ↔ 3 ∈ n.zeckendorf`. -/
@[simp, grind =] theorem sSeq_eq_one_iff (n : ℕ) : sSeq n = 1 ↔ 3 ∈ n.zeckendorf :=
  Nat.zeckendorfDigit_eq_one_iff
/-- `sSeq n = 0 ↔ 3 ∉ n.zeckendorf`. -/
@[simp, grind =] theorem sSeq_eq_zero_iff (n : ℕ) : sSeq n = 0 ↔ 3 ∉ n.zeckendorf :=
  Nat.zeckendorfDigit_eq_zero_iff
/-- `sPrimeSeq n` is either `0` or `1`. -/
theorem sPrimeSeq_eq_zero_or_one (n : ℕ) : sPrimeSeq n = 0 ∨ sPrimeSeq n = 1 := by
  rw [sPrimeSeq_def]; rcases sSeq_eq_zero_or_one n with h | h <;> simp [h]
/-- `sPrimeSeq n < 2`. -/
theorem sPrimeSeq_lt_two (n : ℕ) : sPrimeSeq n < 2 := by
  rcases sPrimeSeq_eq_zero_or_one n with h | h <;> omega
/-- `sSeq n + sPrimeSeq n = 1`. -/
@[simp, grind =] theorem sSeq_add_sPrimeSeq (n : ℕ) : sSeq n + sPrimeSeq n = 1 := by
  rw [sPrimeSeq_def]; rcases sSeq_eq_zero_or_one n with h | h <;> omega

private theorem zeckendorf_one_eq : Nat.zeckendorf 1 = [2] := by
  rw [← Nat.fib_two]; exact Nat.zeckendorf_fib (by decide)
private theorem zeckendorf_two_eq : Nat.zeckendorf 2 = [3] := by
  rw [← (by decide : Nat.fib 3 = 2)]; exact Nat.zeckendorf_fib (by decide)
private theorem zeckendorf_three_eq : Nat.zeckendorf 3 = [4] := by
  rw [← (by decide : Nat.fib 4 = 3)]; exact Nat.zeckendorf_fib (by decide)
private theorem fibSuccShift_one_eq : Nat.fibSuccShift 1 = 2 := by
  rw [Nat.fibSuccShift_def, zeckendorf_one_eq]; decide
private theorem fibSuccShift_three_eq : Nat.fibSuccShift 3 = 5 := by
  rw [Nat.fibSuccShift_def, zeckendorf_three_eq]; decide

private theorem zeckendorfRepr_eq (n : ℕ) :
    zeckendorfRepr n = if n = 0 then [] else
      ((List.range (Nat.greatestFib n - 1)).reverse).map
        (fun j ↦ if j + 2 ∈ n.zeckendorf then 1 else 0) := rfl

/-- `sSeq n` equals the second-to-last bit of the msd Fibonacci representation
`zeckendorfRepr n` (with `0` when the representation has length `< 2`). -/
theorem sSeq_eq_zeckendorfRepr_second_to_last (n : ℕ) :
    sSeq n = ((zeckendorfRepr n).reverse[1]?.map Fin.val).getD 0 := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · simp [zeckendorfRepr_zero]
    · have hg1 : Nat.greatestFib 1 = 2 := by
        rw [← Nat.fib_two]; exact Nat.greatestFib_fib (by decide)
      rw [sSeq_def, Nat.zeckendorfDigit_def, zeckendorf_one_eq, zeckendorfRepr_eq, hg1]
      simp
  · have hpos : 0 < n := by omega
    have hg3 : 3 ≤ Nat.greatestFib n :=
      Nat.le_greatestFib.mpr (by rw [show Nat.fib 3 = 2 by rfl]; exact hn2)
    have hrev : (zeckendorfRepr n).reverse =
        (List.range (Nat.greatestFib n - 1)).map
          (fun j ↦ if j + 2 ∈ n.zeckendorf then (1 : Fin 2) else 0) := by
      rw [zeckendorfRepr_eq, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hpos.ne',
        List.map_reverse, List.reverse_reverse]
    rw [hrev, List.getElem?_eq_getElem (by simp; omega), List.getElem_map, List.getElem_range]
    simp only [Option.map_some, Option.getD_some, sSeq_def, Nat.zeckendorfDigit_def]
    split_ifs <;> simp

private theorem sSeq_of_isZeckendorfRep {l : List ℕ} (hl : l.IsZeckendorfRep) :
    sSeq (l.map Nat.fib).sum = if 3 ∈ l then 1 else 0 := by
  rw [sSeq_def, Nat.zeckendorfDigit_sum_fib_of_isZeckendorfRep hl]

/-- Verification of Table `slzeck` (`arxiv2.tex`, L1169–1173) for `0 ≤ n ≤ 16`. -/
theorem table_slzeck_zero_to_sixteen :
    (List.range 17).map sSeq = [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0] ∧
    (List.range 17).map sPrimeSeq = [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1] := by
  let reps : List (List ℕ) :=
    [[], [2], [3], [4], [4, 2], [5], [5, 2], [5, 3], [6], [6, 2], [6, 3], [6, 4],
      [6, 4, 2], [7], [7, 2], [7, 3], [7, 4]]
  have hrange : List.range 17 = reps.map (fun l ↦ (l.map Nat.fib).sum) := by
    simp [reps, Nat.fib_add_two, List.range_succ]
  have hrep : ∀ l ∈ reps, l.IsZeckendorfRep := by simp [reps, List.IsZeckendorfRep]
  have hs : (List.range 17).map sSeq = [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0] := by
    rw [hrange, List.map_map]
    trans reps.map (fun l ↦ if 3 ∈ l then 1 else 0)
    · exact List.map_congr_left fun l hl ↦ sSeq_of_isZeckendorfRep (hrep l hl)
    · decide
  refine ⟨hs, ?_⟩
  have hsp : (List.range 17).map sPrimeSeq = ((List.range 17).map sSeq).map (1 - ·) := by
    rw [List.map_map]; rfl
  rw [hsp, hs]; decide

private theorem isZeckendorfRep_of_pairwise {l : List ℕ}
    (hp : l.Pairwise (fun a b ↦ b + 2 ≤ a)) (h2 : ∀ x ∈ l, 2 ≤ x) : l.IsZeckendorfRep := by
  rw [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append]
  exact ⟨hp, List.pairwise_singleton _ _, fun x hx _ hy ↦ by
    rw [List.mem_singleton] at hy; subst hy; exact h2 x hx⟩

private def mergeFib (c : ℕ) : List ℕ → List ℕ
  | [] => [c]
  | b :: t => if b = c + 1 then mergeFib (c + 2) t else c :: b :: t

private theorem mergeFib_spec (c : ℕ) (t : List ℕ) (hc : 2 ≤ c)
    (ht : t.Pairwise (fun a b ↦ a + 2 ≤ b)) (hbd : ∀ x ∈ t, c + 1 ≤ x) :
    let l := mergeFib c t
    l.reverse.IsZeckendorfRep ∧
      (l.map Nat.fib).sum = Nat.fib c + (t.map Nat.fib).sum ∧
      (l.map fun k ↦ Nat.fib (k + 1)).sum =
        Nat.fib (c + 1) + (t.map fun k ↦ Nat.fib (k + 1)).sum ∧
      (∀ x ∈ l, c ≤ x) := by
  induction t generalizing c with
  | nil =>
    refine ⟨List.isZeckendorfRep_singleton_iff.mpr hc, by simp [mergeFib], by simp [mergeFib],
      fun x hx ↦ ?_⟩
    simp only [mergeFib, List.mem_singleton] at hx; omega
  | cons b t ih =>
    rw [List.pairwise_cons] at ht
    have hcb : c + 1 ≤ b := hbd b List.mem_cons_self
    by_cases hbeq : b = c + 1
    · subst hbeq
      obtain ⟨hrep, hsum, hsh, hall⟩ :=
        ih (c + 2) (by omega) ht.2 fun x hx ↦ by have := ht.1 x hx; omega
      rw [show mergeFib c ((c + 1) :: t) = mergeFib (c + 2) t by simp [mergeFib]]
      refine ⟨hrep, ?_, ?_, fun x hx ↦ by have := hall x hx; omega⟩
      · rw [hsum]; simp only [List.map_cons, List.sum_cons, Nat.fib_add_two]; omega
      · rw [hsh]; simp only [List.map_cons, List.sum_cons]
        rw [show c + 2 + 1 = (c + 1) + 2 from rfl, Nat.fib_add_two]; omega
    · have hcb2 : c + 2 ≤ b := by omega
      rw [show mergeFib c (b :: t) = c :: b :: t by simp [mergeFib, hbeq]]
      have hinc : (c :: b :: t).Pairwise (fun x y ↦ x + 2 ≤ y) :=
        List.pairwise_cons.mpr ⟨fun y hy ↦ by
          rcases List.mem_cons.mp hy with rfl | hyt <;> [exact hcb2; (have := ht.1 y hyt; omega)],
          List.pairwise_cons.mpr ht⟩
      have hrep := isZeckendorfRep_of_pairwise (List.pairwise_reverse.mpr hinc) fun x hx ↦ by
        rw [List.mem_reverse, List.mem_cons] at hx
        rcases hx with rfl | hx' <;> [exact hc; (have := hbd x hx'; omega)]
      refine ⟨hrep, by simp, by simp, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx' <;> [exact le_rfl; (have := hbd x hx'; omega)]

private theorem zeckendorf_reverse_cons_props {n : ℕ} (hn : 0 < n) :
    ∃ a t, n.zeckendorf.reverse = a :: t ∧ 2 ≤ a ∧
      t.Pairwise (fun x y ↦ x + 2 ≤ y) ∧ (∀ x ∈ t, a + 2 ≤ x) := by
  have hne : n.zeckendorf ≠ [] := fun hnil ↦ by
    have := Nat.sum_zeckendorf_fib n; rw [hnil] at this; simp at this; omega
  cases hrev : n.zeckendorf.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hne
  | cons a t =>
    have hp : (a :: t).Pairwise (fun x y ↦ x + 2 ≤ y) := by
      rw [← hrev]
      exact List.pairwise_reverse.mpr (Nat.isZeckendorfRep_zeckendorf n).pairwise_add_two_le
    rw [List.pairwise_cons] at hp
    have ha2 : 2 ≤ a := (Nat.isZeckendorfRep_zeckendorf n).two_le_of_mem
      (by rw [← List.mem_reverse, hrev]; exact List.mem_cons_self)
    exact ⟨a, t, rfl, ha2, hp.2, hp.1⟩

private theorem zeckendorf_succ_cases (n : ℕ) :
    (2 ∈ n.zeckendorf →
      2 ∉ (n + 1).zeckendorf ∧ Nat.fibSuccShift (n + 1) - Nat.fibSuccShift n = 1) ∧
    (3 ∈ n.zeckendorf →
      2 ∉ (n + 1).zeckendorf ∧ Nat.fibSuccShift (n + 1) - Nat.fibSuccShift n = 2) ∧
    (2 ∉ n.zeckendorf → 3 ∉ n.zeckendorf →
      2 ∈ (n + 1).zeckendorf ∧ Nat.fibSuccShift (n + 1) - Nat.fibSuccShift n = 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun h ↦ by simp at h, fun h ↦ by simp at h, fun _ _ ↦ ⟨?_, ?_⟩⟩
    · rw [zeckendorf_one_eq]; decide
    · rw [fibSuccShift_one_eq, Nat.fibSuccShift_zero]
  · obtain ⟨a, t, hrev, ha2, ht_pw, ht_bd⟩ := zeckendorf_reverse_cons_props hn
    have hsum_n : n = Nat.fib a + (t.map Nat.fib).sum := by
      have h := Nat.sum_zeckendorf_fib n
      rw [← List.sum_reverse, ← List.map_reverse, hrev, List.map_cons, List.sum_cons] at h
      exact h.symm
    have hsh_n : Nat.fibSuccShift n =
        Nat.fib (a + 1) + (t.map fun k ↦ Nat.fib (k + 1)).sum := by
      rw [Nat.fibSuccShift_def, ← List.sum_reverse, ← List.map_reverse, hrev,
        List.map_cons, List.sum_cons]
    have hmem_iff : ∀ x, x ∈ n.zeckendorf ↔ x = a ∨ x ∈ t := fun x ↦ by
      rw [← List.mem_reverse, hrev, List.mem_cons]
    have hhead : ∀ (c : ℕ), 2 ≤ c → c ≤ 3 → a = c →
        2 ∉ (n + 1).zeckendorf ∧
          Nat.fibSuccShift (n + 1) - Nat.fibSuccShift n = if c = 2 then 1 else 2 := by
      intro c hc2 hc3 hac; subst a
      obtain ⟨hrep, hsum, hsh, hall⟩ :=
        mergeFib_spec (c + 1) t (by omega) ht_pw fun x hx ↦ by have := ht_bd x hx; omega
      have hfib_step : Nat.fib (c + 1) = Nat.fib c + 1 := by interval_cases c <;> decide
      have hsh_step : Nat.fib (c + 2) - Nat.fib (c + 1) = if c = 2 then 1 else 2 := by
        interval_cases c <;> decide
      have hzeck1 : (n + 1).zeckendorf = (mergeFib (c + 1) t).reverse := by
        rw [show n + 1 = ((mergeFib (c + 1) t).reverse.map Nat.fib).sum by
          rw [List.map_reverse, List.sum_reverse, hsum, hsum_n, hfib_step]; omega]
        exact Nat.zeckendorf_sum_fib hrep
      refine ⟨by rw [hzeck1, List.mem_reverse]; intro hm; have := hall 2 hm; omega, ?_⟩
      rw [Nat.fibSuccShift_def, hzeck1, List.map_reverse, List.sum_reverse, hsh, hsh_n,
        show c + 1 + 1 = c + 2 from rfl]
      have hle : Nat.fib (c + 1) ≤ Nat.fib (c + 2) := Nat.fib_mono (by omega)
      omega
    refine ⟨fun h2 ↦ ?_, fun h3 ↦ ?_, fun hn2 hn3 ↦ ?_⟩
    · have ha : a = 2 := by
        rcases (hmem_iff 2).mp h2 with rfl | h2t <;> [rfl; (have := ht_bd 2 h2t; omega)]
      have h := hhead 2 (by omega) (by omega) ha
      rw [show (if (2 : ℕ) = 2 then 1 else 2) = 1 from rfl] at h; exact h
    · have ha : a = 3 := by
        rcases (hmem_iff 3).mp h3 with rfl | h3t <;> [rfl; (have := ht_bd 3 h3t; omega)]
      have h := hhead 3 (by omega) (by omega) ha
      rw [show (if (3 : ℕ) = 2 then 1 else 2) = 2 from rfl] at h; exact h
    · have ha4 : 4 ≤ a := by
        have hne2 : a ≠ 2 := fun h ↦ hn2 ((hmem_iff 2).mpr (Or.inl h.symm))
        have hne3 : a ≠ 3 := fun h ↦ hn3 ((hmem_iff 3).mpr (Or.inl h.symm))
        omega
      have hinc : (2 :: a :: t).Pairwise (fun x y ↦ x + 2 ≤ y) :=
        List.pairwise_cons.mpr ⟨fun y hy ↦ by
          rcases List.mem_cons.mp hy with rfl | hyt <;> [exact ha4; (have := ht_bd y hyt; omega)],
          List.pairwise_cons.mpr ⟨ht_bd, ht_pw⟩⟩
      have hrep := isZeckendorfRep_of_pairwise (List.pairwise_reverse.mpr hinc) fun x hx ↦ by
        rw [List.mem_reverse, List.mem_cons, List.mem_cons] at hx
        rcases hx with rfl | rfl | hxt <;> [omega; omega; (have := ht_bd x hxt; omega)]
      have hzeck1 : (n + 1).zeckendorf = (2 :: a :: t).reverse := by
        rw [show n + 1 = ((2 :: a :: t).reverse.map Nat.fib).sum by
          rw [List.map_reverse, List.sum_reverse, List.map_cons, List.sum_cons,
            List.map_cons, List.sum_cons, ← hsum_n]; simp [Nat.fib_two]; omega]
        exact Nat.zeckendorf_sum_fib hrep
      have hsh1 : Nat.fibSuccShift (n + 1) = 2 + Nat.fibSuccShift n := by
        rw [Nat.fibSuccShift_def, hzeck1, List.map_reverse, List.sum_reverse,
          List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← hsh_n]
        simp [Nat.fib_add_two]
      exact ⟨by rw [hzeck1, List.mem_reverse]; exact List.mem_cons_self, by omega⟩

/-- Single-step difference of `Nat.fibSuccShift`: `1` when `2 ∈ n.zeckendorf` and `2`
otherwise. -/
theorem fibSuccShift_succ_sub (n : ℕ) :
    Nat.fibSuccShift (n + 1) - Nat.fibSuccShift n = if 2 ∈ n.zeckendorf then 1 else 2 := by
  have hc := zeckendorf_succ_cases n
  by_cases h2 : 2 ∈ n.zeckendorf
  · simp [h2, (hc.1 h2).2]
  · by_cases h3 : 3 ∈ n.zeckendorf
    · simp [h2, (hc.2.1 h3).2]
    · simp [h2, (hc.2.2 h2 h3).2]

/-- Two-step difference of `Nat.fibSuccShift`:
`Nat.fibSuccShift (n + 2) - Nat.fibSuccShift n = 3 + sSeq n`. -/
theorem fibSuccShift_add_two_sub (n : ℕ) :
    Nat.fibSuccShift (n + 2) - Nat.fibSuccShift n = 3 + sSeq n := by
  have hm1 : Nat.fibSuccShift n ≤ Nat.fibSuccShift (n + 1) :=
    Nat.fibSuccShift_strictMono.monotone (Nat.le_succ n)
  have hm2 : Nat.fibSuccShift (n + 1) ≤ Nat.fibSuccShift (n + 2) :=
    Nat.fibSuccShift_strictMono.monotone (Nat.le_succ (n + 1))
  have hdiff1 := fibSuccShift_succ_sub n
  have hdiff2 := fibSuccShift_succ_sub (n + 1)
  rw [show n + 1 + 1 = n + 2 from rfl] at hdiff2
  have hc := zeckendorf_succ_cases n
  by_cases h3 : 3 ∈ n.zeckendorf
  · have hn2 : 2 ∉ n.zeckendorf := fun h2 ↦ by
      have hgp := List.pairwise_iff_getElem.mp
        (Nat.isZeckendorfRep_zeckendorf n).pairwise_add_two_le
      obtain ⟨i, hi, h3i⟩ := List.getElem_of_mem h3
      obtain ⟨j, hj, h2j⟩ := List.getElem_of_mem h2
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have := hgp i j hi hj hlt; omega
      · omega
      · have := hgp j i hj hi hgt; omega
    have hs1 : 2 ∉ (n + 1).zeckendorf := (hc.2.1 h3).1
    have h1 : sSeq n = 1 := (sSeq_eq_one_iff n).mpr h3
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn2] at hdiff1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs1] at hdiff2
    omega
  · have hs0 : sSeq n = 0 := (sSeq_eq_zero_iff n).mpr h3
    by_cases h2 : 2 ∈ n.zeckendorf
    · have hs1 : 2 ∉ (n + 1).zeckendorf := (hc.1 h2).1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at hdiff1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs1] at hdiff2
      omega
    · have hs1 : 2 ∈ (n + 1).zeckendorf := (hc.2.2 h2 h3).1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2] at hdiff1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hs1 h] at hdiff2
      omega

private theorem floor_succ_mul_goldenRatio (m : ℕ) :
    ⌊((m + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ = Nat.fibSuccShift m + 1 := by
  have h := Nat.fibSuccShift_eq_floor m
  have h1 : 1 ≤ ⌊((m + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
    rw [Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le), Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos m)
      Real.one_lt_goldenRatio.le
  omega

/-- **Erratum 2 (`arxiv2.tex`, L1181) counterexample**: at `n = 2`, the literal display formula
`⌊(n + 2) * τ⌋₊ - ⌊n * τ⌋₊ - 3` evaluates to `0`, whereas `sSeq 2 = 1`. -/
theorem erratum2_counterexample_n_two :
    sSeq 2 = 1 ∧
      ⌊((2 + 2 : ℕ) : ℝ) * Real.goldenRatio⌋₊ - ⌊(2 : ℝ) * Real.goldenRatio⌋₊ - 3 = 0 ∧
      sSeq 2 ≠ ⌊((2 + 2 : ℕ) : ℝ) * Real.goldenRatio⌋₊ - ⌊(2 : ℝ) * Real.goldenRatio⌋₊ - 3 := by
  have hs2 : sSeq 2 = 1 := by
    rw [sSeq_def, Nat.zeckendorfDigit_def, zeckendorf_two_eq]; decide
  have hfl4 : ⌊((2 + 2 : ℕ) : ℝ) * Real.goldenRatio⌋₊ = 6 := by
    rw [show (2 + 2 : ℕ) = 3 + 1 from rfl, floor_succ_mul_goldenRatio 3, fibSuccShift_three_eq]
  have hfl2 : ⌊(2 : ℝ) * Real.goldenRatio⌋₊ = 3 := by
    rw [show (2 : ℝ) = ((1 + 1 : ℕ) : ℝ) by norm_num, floor_succ_mul_goldenRatio 1,
      fibSuccShift_one_eq]
  rw [hfl4, hfl2, hs2]; decide

/-- Negation of the literal L1181 identity. -/
theorem erratum2_literal_false :
    ¬ ∀ n : ℕ, sSeq n =
      ⌊((n + 2 : ℕ) : ℝ) * Real.goldenRatio⌋₊ - ⌊(n : ℝ) * Real.goldenRatio⌋₊ - 3 :=
  fun h ↦ erratum2_counterexample_n_two.2.2 (h 2)

/-- **Repaired floor characterization of `s(n)`** (`arxiv2.tex`, L1181 & Walnut L1191–1192):
`sSeq n = ⌊(n + 3) * Real.goldenRatio⌋₊ - ⌊(n + 1) * Real.goldenRatio⌋₊ - 3` for all `n`. -/
theorem sSeq_eq_floor_goldenRatio_sub (n : ℕ) :
    sSeq n =
      ⌊((n + 3 : ℕ) : ℝ) * Real.goldenRatio⌋₊ -
        ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ - 3 := by
  rw [show n + 3 = (n + 2) + 1 by omega, floor_succ_mul_goldenRatio (n + 2),
    floor_succ_mul_goldenRatio n, show Nat.fibSuccShift (n + 2) + 1 - (Nat.fibSuccShift n + 1) =
      Nat.fibSuccShift (n + 2) - Nat.fibSuccShift n by omega, fibSuccShift_add_two_sub]
  omega

/-- Zeckendorf characterization of the infinite Fibonacci word (`arxiv2.tex`, Sec. 6.2):
`List.fibonacciWord k = true ↔ 2 ∈ k.zeckendorf`. -/
theorem fibonacciWord_eq_decide_two_mem_zeckendorf (k : ℕ) :
    List.fibonacciWord k = decide (2 ∈ k.zeckendorf) := by
  let f : ℕ → Bool := fun m ↦ decide (2 ∈ m.zeckendorf)
  have hsubst_range : ∀ N : ℕ,
      List.fibonacciSubst ((List.range N).map f) =
        (List.range (Nat.fibSuccShift N)).map f := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.fibonacciSubst_append, ih]
      have hmon : Nat.fibSuccShift N ≤ Nat.fibSuccShift (N + 1) :=
        Nat.fibSuccShift_strictMono.monotone (Nat.le_succ N)
      rw [show Nat.fibSuccShift (N + 1) =
          Nat.fibSuccShift N + (Nat.fibSuccShift (N + 1) - Nat.fibSuccShift N) by omega,
        List.range_add, List.map_append, List.map_map]
      congr 1
      have hnot2_sh : 2 ∉ (Nat.fibSuccShift N).zeckendorf :=
        Nat.mem_range_fibSuccShift_iff.mp ⟨N, rfl⟩
      have hdiff := fibSuccShift_succ_sub N
      by_cases h2 : 2 ∈ N.zeckendorf
      · have hfn : f N = true := decide_eq_true h2
        have hlen1 : Nat.fibSuccShift (N + 1) - Nat.fibSuccShift N = 1 := by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at hdiff; exact hdiff
        rw [hfn, hlen1, List.range_one, List.map_singleton]
        change [false] = [f (Nat.fibSuccShift N + 0)]
        rw [show f (Nat.fibSuccShift N + 0) = false from decide_eq_false hnot2_sh]
      · have hfn : f N = false := decide_eq_false h2
        have hlen2 : Nat.fibSuccShift (N + 1) - Nat.fibSuccShift N = 2 := by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2] at hdiff; exact hdiff
        have h4 : ∀ x ∈ (Nat.fibSuccShift N).zeckendorf, 4 ≤ x := by
          intro x hx; rw [Nat.zeckendorf_fibSuccShift, List.mem_map] at hx
          rcases hx with ⟨y, hy, rfl⟩
          have hy2 := (Nat.isZeckendorfRep_zeckendorf N).two_le_of_mem hy
          have hyne : y ≠ 2 := fun heq ↦ h2 (heq ▸ hy)
          omega
        have hrep1 : ((Nat.fibSuccShift N).zeckendorf ++ [2]).IsZeckendorfRep :=
          isZeckendorfRep_of_pairwise (List.pairwise_append.mpr
            ⟨(Nat.isZeckendorfRep_zeckendorf _).pairwise_add_two_le,
              List.pairwise_singleton _ _, fun x hx _ hy ↦ by
                rw [List.mem_singleton] at hy; subst hy; have := h4 x hx; omega⟩)
            fun x hx ↦ by
              rcases List.mem_append.mp hx with hx' | hx'
              · have := h4 x hx'; omega
              · rw [List.mem_singleton] at hx'; omega
        have hmem2_succ : 2 ∈ (Nat.fibSuccShift N + 1).zeckendorf := by
          have hsum : (((Nat.fibSuccShift N).zeckendorf ++ [2]).map Nat.fib).sum =
              Nat.fibSuccShift N + 1 := by
            rw [List.map_append, List.sum_append, Nat.sum_zeckendorf_fib, List.map_singleton,
              List.sum_singleton, Nat.fib_two]
          rw [← hsum, Nat.zeckendorf_sum_fib hrep1]
          exact List.mem_append_right _ List.mem_cons_self
        rw [hfn, hlen2, show List.range 2 = [0, 1] by decide]
        change [false, true] = [f (Nat.fibSuccShift N + 0), f (Nat.fibSuccShift N + 1)]
        rw [show f (Nat.fibSuccShift N + 0) = false from decide_eq_false hnot2_sh,
          show f (Nat.fibSuccShift N + 1) = true from decide_eq_true hmem2_succ]
  have hiter : ∀ n : ℕ, List.fibonacciWordIter n = (List.range (Nat.fib (n + 2))).map f := by
    intro n; induction n with
    | zero => simp [f, Nat.fib_two]
    | succ n ih =>
      rw [List.fibonacciWordIter_succ, ih, hsubst_range,
        Nat.fibSuccShift_fib (by omega : 2 ≤ n + 2)]
  have hlt_fib : k < Nat.fib (k + 2) := by
    clear hsubst_range hiter
    induction k with
    | zero => decide
    | succ k ih =>
      have hmono := Nat.fib_add_two_strictMono (Nat.lt_succ_self k)
      change Nat.fib (k + 2) < Nat.fib (k + 1 + 2) at hmono; omega
  have hlt : k < (List.fibonacciWordIter k).length := by
    rw [List.length_fibonacciWordIter]; exact hlt_fib
  have hget := List.fibonacciWord_eq_getElem (n := k) hlt
  have hget2 : (List.fibonacciWordIter k)[k]'hlt = ((List.range (Nat.fib (k + 2))).map f)[k]'(by
      simpa [List.length_fibonacciWordIter] using hlt) := by
    have heq := hiter k; simp only [heq]
  rw [hget, hget2, List.getElem_map, List.getElem_range]

/-- `Nat.fibSuccShift (k + 1) - Nat.fibSuccShift k` equals `1` if `List.fibonacciWord k` is
`true` and `2` otherwise. -/
theorem fibSuccShift_succ_sub_eq_fibonacciWord (k : ℕ) :
    Nat.fibSuccShift (k + 1) - Nat.fibSuccShift k = if List.fibonacciWord k then 1 else 2 := by
  rw [fibSuccShift_succ_sub, fibonacciWord_eq_decide_two_mem_zeckendorf]
  by_cases h : 2 ∈ k.zeckendorf <;> simp [h]

/-- Exact telescoping identity linking `∑_{i=0}^n s'(i)` and `Nat.fibSuccShift`:
`(∑ i ∈ Finset.range (n + 1), sPrimeSeq i) + Nat.fibSuccShift (n + 1) +
Nat.fibSuccShift (n + 2) = 4 * (n + 1) + 2`. -/
theorem sum_range_sPrimeSeq_add_fibSuccShift (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), sPrimeSeq i) + Nat.fibSuccShift (n + 1) +
      Nat.fibSuccShift (n + 2) = 4 * (n + 1) + 2 := by
  have hpt : ∀ i : ℕ, sPrimeSeq i + Nat.fibSuccShift (i + 2) = 4 + Nat.fibSuccShift i :=
    fun i ↦ by
    have hm : Nat.fibSuccShift i ≤ Nat.fibSuccShift (i + 2) :=
      Nat.fibSuccShift_strictMono.monotone (by omega)
    have hdiff := fibSuccShift_add_two_sub i
    have hs := sSeq_add_sPrimeSeq i
    omega
  have hsum := Finset.sum_congr (rfl : Finset.range (n + 1) = Finset.range (n + 1))
    fun i _ ↦ hpt i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_comm (n + 1) 4] at hsum
  have hshift :
      (∑ i ∈ Finset.range (n + 1), Nat.fibSuccShift (i + 2)) + 2 =
        (∑ i ∈ Finset.range (n + 1), Nat.fibSuccShift i) + Nat.fibSuccShift (n + 1) +
          Nat.fibSuccShift (n + 2) := by
    have hL : (∑ i ∈ Finset.range (n + 1), Nat.fibSuccShift (i + 2)) + 2 =
        ∑ j ∈ Finset.range (n + 3), Nat.fibSuccShift j := by
      rw [Finset.sum_range_succ' _ (n + 2), Finset.sum_range_succ' _ (n + 1),
        Nat.fibSuccShift_zero, fibSuccShift_one_eq]
    have hR : ∑ j ∈ Finset.range (n + 3), Nat.fibSuccShift j =
        (∑ i ∈ Finset.range (n + 1), Nat.fibSuccShift i) + Nat.fibSuccShift (n + 1) +
          Nat.fibSuccShift (n + 2) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact hL.trans hR
  omega

/-- **Erratum 3 (`arxiv2.tex`, L1199) counterexample**: at `n = 3`, the literal display formula
with constant summand `s'(n)` evaluates to `0`, whereas `List.fibonacciWord (3 + 1)` is
`true` (`1`). -/
theorem erratum3_counterexample_n_three :
    (if List.fibonacciWord (3 + 1) then 1 else 0) = 1 ∧
      (∑ _i ∈ Finset.range (3 + 1), sPrimeSeq 3) % 2 = 0 ∧
      (if List.fibonacciWord (3 + 1) then 1 else 0) ≠
        (∑ _i ∈ Finset.range (3 + 1), sPrimeSeq 3) % 2 := by
  have hs3 : sPrimeSeq 3 = 1 := by
    rw [sPrimeSeq_def, sSeq_def, Nat.zeckendorfDigit_def, zeckendorf_three_eq]; decide
  have hf4 : List.fibonacciWord (3 + 1) = true := List.fibonacciWord_four
  simp [hf4, hs3]

/-- Negation of the literal L1199 statement. -/
theorem erratum3_literal_false :
    ¬ ∀ n : ℕ, (if List.fibonacciWord (n + 1) then 1 else 0) =
      (∑ _i ∈ Finset.range (n + 1), sPrimeSeq n) % 2 :=
  fun h ↦ erratum3_counterexample_n_three.2.2 (h 3)

/-- **Repaired Fibonacci word running-sum theorem** (`arxiv2.tex`, Theorem L1197–1200 & Walnut
L1205–1213): for every `n : ℕ`,
`(if List.fibonacciWord (n + 1) then 1 else 0) = (∑ i ∈ Finset.range (n + 1), sPrimeSeq i) % 2`.
-/
theorem fibonacciWord_succ_eq_sum_sPrimeSeq_mod_two (n : ℕ) :
    (if List.fibonacciWord (n + 1) then 1 else 0) =
      (∑ i ∈ Finset.range (n + 1), sPrimeSeq i) % 2 := by
  have htel := sum_range_sPrimeSeq_add_fibSuccShift n
  have hm : Nat.fibSuccShift (n + 1) ≤ Nat.fibSuccShift (n + 2) :=
    Nat.fibSuccShift_strictMono.monotone (Nat.le_succ (n + 1))
  have hdiff := fibSuccShift_succ_sub_eq_fibonacciWord (n + 1)
  have hsplit : (∑ i ∈ Finset.range (n + 1), sPrimeSeq i) +
      (Nat.fibSuccShift (n + 2) - Nat.fibSuccShift (n + 1)) +
      2 * Nat.fibSuccShift (n + 1) = 4 * (n + 1) + 2 := by omega
  rw [hdiff] at hsplit
  cases hfw : List.fibonacciWord (n + 1) <;> simp [hfw] at hsplit ⊢ <;> omega

/-- `runSum2Transducer` realization of the repaired theorem (matching Walnut L1205–1213):
transducing `fun i ↦ decide (sPrimeSeq i = 1)` with `runSum2Transducer` yields
`fun n ↦ List.fibonacciWord (n + 1)`. -/
theorem runSum2Transducer_transduce_sPrimeSeq (n : ℕ) :
    runSum2Transducer.transduce (fun i ↦ decide (sPrimeSeq i = 1)) n =
      List.fibonacciWord (n + 1) := by
  have htoNat := transduce_runSum2Transducer_toNat (fun i ↦ decide (sPrimeSeq i = 1)) n
  have hsum : (∑ i ∈ Finset.range (n + 1), (decide (sPrimeSeq i = 1)).toNat) =
      ∑ i ∈ Finset.range (n + 1), sPrimeSeq i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases sPrimeSeq_eq_zero_or_one i with h | h <;> simp [h]
  rw [hsum, ← fibonacciWord_succ_eq_sum_sPrimeSeq_mod_two n] at htoNat
  cases hfw : List.fibonacciWord (n + 1) <;>
    cases htr : runSum2Transducer.transduce (fun i ↦ decide (sPrimeSeq i = 1)) n <;>
    simp [hfw, htr] at htoNat ⊢

end SecondToLastZeckendorfBit

/-! ### Section 6.3: Allouche–Shallit reversal, lsd-first transduction, and state bounds -/

section ReversalAndLsdTransduction

/-- Explicit reversal DFAO `M^R` with state space `Q → Δ` (Allouche–Shallit Theorem 4.3.3–4.3.4):
`step f a q := f (M.step q a)`, `start := M.output`, `output f := f M.start`. -/
def reverseFunDFAO {A Q Δ : Type*} (M : DFAO A Q Δ) : DFAO A (Q → Δ) Δ where
  step f a q := f (M.step q a)
  start q := M.output q
  output f := f M.start

/-- Definitional unfolding of `reverseFunDFAO`. -/
theorem reverseFunDFAO_def {A Q Δ : Type*} (M : DFAO A Q Δ) :
    reverseFunDFAO M =
      { step := fun f a q ↦ f (M.step q a)
        start := fun q ↦ M.output q
        output := fun f ↦ f M.start } := rfl

/-- Running `reverseFunDFAO M` from `f` on `w` precomposes `f` with `M.evalFrom · w.reverse`. -/
theorem evalFrom_reverseFunDFAO {A Q Δ : Type*} (M : DFAO A Q Δ) (f : Q → Δ) (w : List A)
    (q : Q) : ((reverseFunDFAO M).evalFrom f w) q = f (M.evalFrom q w.reverse) := by
  induction w generalizing f with
  | nil => simp [DFAO.evalFrom_nil]
  | cons a w ih =>
    rw [DFAO.evalFrom_cons, ih, List.reverse_cons, DFAO.evalFrom_append, DFAO.evalFrom_singleton]
    rfl

/-- `reverseFunDFAO M` computes `w ↦ M.output (M.eval w.reverse)` on every word `w`. -/
@[simp, grind =]
theorem output_eval_reverseFunDFAO {A Q Δ : Type*} (M : DFAO A Q Δ) (w : List A) :
    (reverseFunDFAO M).output ((reverseFunDFAO M).eval w) = M.output (M.eval w.reverse) := by
  rw [DFAO.eval_eq_evalFrom, DFAO.eval_eq_evalFrom]
  exact evalFrom_reverseFunDFAO M M.output w M.start

/-- State-count upper bound for `TauCeti.DFAO.reverse`: `|Q → Set.range M.output| ≤ |Δ| ^ |Q|`. -/
theorem card_reverse_state_le {A Q Δ : Type*} [Fintype Q] [Fintype Δ] (M : DFAO A Q Δ) :
    Nat.card (Q → Set.range M.output) ≤ (Fintype.card Δ) ^ (Fintype.card Q) := by
  have hsub : Nat.card (Set.range M.output) ≤ Fintype.card Δ := by
    rw [← Nat.card_eq_fintype_card (α := Δ)]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Q)]
  exact Nat.pow_le_pow_left hsub (Fintype.card Q)

/-- **Allouche–Shallit Reversal Theorem (4.3.3–4.3.4, `arxiv2.tex`, L1223–1225)**: for every
finite-state DFAO `M : DFAO A Q Δ` with finite output alphabet `Δ`, there exists a finite-state
DFAO `M_R` with at most `|Δ| ^ |Q|` states computing `w ↦ M.output (M.eval w.reverse)`. -/
theorem allouche_shallit_reversal {A Q Δ : Type*} [Fintype Q] [Fintype Δ] (M : DFAO A Q Δ) :
    ∃ (m : ℕ) (M_R : DFAO A (Fin m) Δ),
      m ≤ (Fintype.card Δ) ^ (Fintype.card Q) ∧
        ∀ w : List A, M_R.output (M_R.eval w) = M.output (M.eval w.reverse) := by
  have : Finite (Q → Set.range M.output) := inferInstance
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Q → Set.range M.output)
  refine ⟨m, DFAO.reindex e M.reverse, ?_, fun w ↦ ?_⟩
  · rw [← Nat.card_eq_of_equiv_fin e]; exact card_reverse_state_le M
  · rw [DFAO.output_eval_reindex, DFAO.output_eval_reverse]

/-- Numeric value of a least-significant-digit-first word `w : List (Fin k)` in base `k`. -/
def lsdWordToNat {k : ℕ} (w : List (Fin k)) : ℕ := Nat.ofDigits k (w.map Fin.val)
/-- Definitional unfolding of `lsdWordToNat`. -/
theorem lsdWordToNat_def {k : ℕ} (w : List (Fin k)) :
    lsdWordToNat w = Nat.ofDigits k (w.map Fin.val) := rfl
/-- Numeric value of a most-significant-digit-first word `w : List (Fin k)` in base `k`. -/
def msdWordToNat {k : ℕ} (w : List (Fin k)) : ℕ := Nat.ofDigits k (w.map Fin.val).reverse
/-- Definitional unfolding of `msdWordToNat`. -/
theorem msdWordToNat_def {k : ℕ} (w : List (Fin k)) :
    msdWordToNat w = Nat.ofDigits k (w.map Fin.val).reverse := rfl

/-- Over `Fin 2`, `msdWordToNat` coincides with `wordToNat` from `ThueMorseRunningSum`. -/
@[simp, grind =] theorem msdWordToNat_eq_wordToNat (w : List (Fin 2)) :
    msdWordToNat w = wordToNat w := rfl
/-- Reversing an lsd word yields its msd numeric value. -/
@[simp, grind =] theorem lsdWordToNat_reverse {k : ℕ} (w : List (Fin k)) :
    lsdWordToNat w.reverse = msdWordToNat w := by
  rw [lsdWordToNat_def, List.map_reverse, msdWordToNat_def]
/-- Reversing an msd word yields its lsd numeric value. -/
@[simp, grind =] theorem msdWordToNat_reverse {k : ℕ} (w : List (Fin k)) :
    msdWordToNat w.reverse = lsdWordToNat w := by
  rw [msdWordToNat_def, List.map_reverse, List.reverse_reverse, lsdWordToNat_def]
/-- Cons evaluation for `lsdWordToNat`: `lsdWordToNat (a :: u) = k * lsdWordToNat u + a.1`. -/
@[simp, grind =] theorem lsdWordToNat_cons {k : ℕ} (a : Fin k) (u : List (Fin k)) :
    lsdWordToNat (a :: u) = k * lsdWordToNat u + a.1 := by
  rw [lsdWordToNat_def, List.map_cons, Nat.ofDigits_cons, lsdWordToNat_def]; ring
/-- Evaluating `lsdWordToNat` on `lsdDigits k n` recovers `n` when `2 ≤ k`. -/
@[simp, grind =] theorem lsdWordToNat_lsdDigits {k : ℕ} [NeZero k] (hk : 2 ≤ k) (n : ℕ) :
    lsdWordToNat (lsdDigits k n) = n := by
  rw [lsdWordToNat_def, ofDigits_lsdDigits hk]

/-- Sequence computed by a DFAO `M` over `Fin k` reading `lsdDigits k n` from `M.start`. -/
def dfaoComputeLsd {k : ℕ} [NeZero k] {Q Δ : Type*} (M : DFAO (Fin k) Q Δ) (n : ℕ) : Δ :=
  M.output (M.eval (lsdDigits k n))
/-- Definitional unfolding of `dfaoComputeLsd`. -/
theorem dfaoComputeLsd_def {k : ℕ} [NeZero k] {Q Δ : Type*} (M : DFAO (Fin k) Q Δ) :
    dfaoComputeLsd M = fun n ↦ M.output (M.eval (lsdDigits k n)) := rfl
/-- Pointwise evaluation of `dfaoComputeLsd`. -/
@[simp, grind =] theorem dfaoComputeLsd_apply {k : ℕ} [NeZero k] {Q Δ : Type*}
    (M : DFAO (Fin k) Q Δ) (n : ℕ) :
    dfaoComputeLsd M n = M.output (M.eval (lsdDigits k n)) := rfl

/-- Reading `M.reverse` in msd-`k` mode matches reading `M` in lsd-`k` mode. -/
@[grind =] theorem dfaoComputeMsd_reverse {k : ℕ} [NeZero k] {Q Δ : Type*}
    (M : DFAO (Fin k) Q Δ) (n : ℕ) :
    dfaoComputeMsd M.reverse n = dfaoComputeLsd M n := by
  rw [dfaoComputeMsd_apply, DFAO.output_eval_reverse, msdDigits_reverse, dfaoComputeLsd_apply]
/-- Reading `M.reverse` in lsd-`k` mode matches reading `M` in msd-`k` mode. -/
@[grind =] theorem dfaoComputeLsd_reverse {k : ℕ} [NeZero k] {Q Δ : Type*}
    (M : DFAO (Fin k) Q Δ) (n : ℕ) :
    dfaoComputeLsd M.reverse n = dfaoComputeMsd M n := by
  rw [dfaoComputeLsd_apply, DFAO.output_eval_reverse, lsdDigits_reverse, dfaoComputeMsd_apply]

/-- A sequence is `k`-automatic iff some finite-state DFAO computes it in lsd-`k` mode. -/
theorem isAutomatic_iff_exists_dfao_lsd {k : ℕ} [NeZero k] {Δ : Type*} {x : ℕ → Δ} :
    IsAutomatic k x ↔
      ∃ (Q : Type) (_ : Fintype Q) (M : DFAO (Fin k) Q Δ), ∀ n, dfaoComputeLsd M n = x n := by
  rw [TauCeti.isAutomatic_iff]
  exact ⟨fun ⟨Q, _, M, hM⟩ ↦ ⟨Q, inferInstance, M, fun n ↦ (hM n).symm⟩,
    fun ⟨Q, _, M, hM⟩ ↦ ⟨Q, inferInstance, M, fun n ↦ (hM n).symm⟩⟩

/-- For `2 ≤ k`, `x` is `k`-automatic iff some finite-state DFAO computes `x (lsdWordToNat w)`
on **every** word `w : List (Fin k)` (including trailing zeros). -/
theorem isAutomatic_iff_exists_dfao_lsd_allWords {k : ℕ} [NeZero k] (hk : 2 ≤ k) {Δ : Type*}
    {x : ℕ → Δ} :
    IsAutomatic k x ↔
      ∃ (Q : Type) (_ : Fintype Q) (M : DFAO (Fin k) Q Δ),
        ∀ w : List (Fin k), M.output (M.eval w) = x (lsdWordToNat w) := by
  constructor
  · intro hx
    obtain ⟨Q, _, M, hM⟩ :=
      (TauCeti.isAutomatic_iff_exists_dfao_output_eval_eq_ofDigits_reverse (k := k) (d := k - 1)
        hk (by omega)).mp hx
    have : NeZero (k - 1 + 1) := ⟨by omega⟩
    let castK : Fin k → Fin (k - 1 + 1) := Fin.cast (by omega)
    let M' : DFAO (Fin k) Q Δ := M.comap castK
    have : Finite (Q → Set.range M'.output) := inferInstance
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Q → Set.range M'.output)
    refine ⟨Fin m, inferInstance, DFAO.reindex e M'.reverse, fun w ↦ ?_⟩
    rw [DFAO.output_eval_reindex, DFAO.output_eval_reverse, DFAO.comap_output, DFAO.eval_comap,
      hM, lsdWordToNat_def]
    congr 1; simp [List.map_map, Function.comp_def, castK]
  · rintro ⟨Q, _, M, hM⟩
    refine isAutomatic_iff_exists_dfao_lsd.mpr ⟨Q, inferInstance, M, fun n ↦ ?_⟩
    rw [dfaoComputeLsd_apply, hM, lsdWordToNat_lsdDigits hk]

/-- **LSD-first transduction closure (`arxiv2.tex`, L1227–1228)**: if a finite-state lsd-`k`
DFAO `M` computes `x` and `T` is a finite-state `1`-uniform transducer, then `T.transduce x` is
`k`-automatic and computed by a finite-state lsd-`k` DFAO `N` (constructed via `M` → reverse →
transduce → reverse). -/
theorem thm_lsdTransduce {k : ℕ} [NeZero k] {Q V Δ Γ : Type*} [Finite Q] [Finite V]
    (M : DFAO (Fin k) Q Δ) (T : UniformTransducer V Δ Γ) {x : ℕ → Δ}
    (hx : ∀ n : ℕ, dfaoComputeLsd M n = x n) :
    IsAutomatic k (T.transduce x) ∧
      ∃ (Q' : Type) (_ : Fintype Q') (N : DFAO (Fin k) Q' Γ),
        ∀ n : ℕ, dfaoComputeLsd N n = T.transduce x n := by
  have hx_auto : IsAutomatic k x :=
    isAutomatic_iff_exists_dfao_lsd.mpr (by
      obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
      exact ⟨Fin m, inferInstance, DFAO.reindex e M, fun n ↦ by
        rw [dfaoComputeLsd_apply, DFAO.output_eval_reindex]; exact hx n⟩)
  have htx : IsAutomatic k (T.transduce x) := thm_automaticTransduce T hx_auto
  exact ⟨htx, isAutomatic_iff_exists_dfao_lsd.mp htx⟩

/-- All-word version of lsd-`k` transduction (`2 ≤ k`): if `M` computes `x` on every word `w` in
lsd-`k` order, then some finite-state DFAO `N` computes `T.transduce x` on every word `w` in
lsd-`k` order. -/
theorem thm_lsdTransduce_allWords {k : ℕ} [NeZero k] (hk : 2 ≤ k) {Q V Δ Γ : Type*}
    [Finite Q] [Finite V] (M : DFAO (Fin k) Q Δ) (T : UniformTransducer V Δ Γ) {x : ℕ → Δ}
    (hx : ∀ w : List (Fin k), M.output (M.eval w) = x (lsdWordToNat w)) :
    ∃ (Q' : Type) (_ : Fintype Q') (N : DFAO (Fin k) Q' Γ),
      ∀ w : List (Fin k), N.output (N.eval w) = T.transduce x (lsdWordToNat w) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  have hauto : IsAutomatic k x := (isAutomatic_iff_exists_dfao_lsd_allWords hk).mpr
    ⟨Fin m, inferInstance, DFAO.reindex e M, fun w ↦ by rw [DFAO.output_eval_reindex, hx]⟩
  exact (isAutomatic_iff_exists_dfao_lsd_allWords hk).mp (thm_automaticTransduce T hauto)

/-- **Explicit reverse → Dekking/BFS → reverse pipeline and exponential state bound
(`arxiv2.tex`, L1227–1228 & L1263)**: for `2 ≤ k`, reversing `M` via `reverseFunDFAO M`
(`|Δ| ^ |Q|` states), lifting to `UniformMorphism.ofDFAO`, applying `bfsDFAO`, and reversing
again via `DFAO.reverse` yields an lsd-`k` DFAO `N` computing `T.transduce x` with at most
`|Γ| ^ |bfsStates|` states. -/
theorem lsdTransduce_dekking_pipeline_and_bound {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {Q V Δ Γ : Type*} [Fintype Q] [DecidableEq Q] [Fintype V] [DecidableEq V]
    [Fintype Δ] [DecidableEq Δ] [Fintype Γ] (M : DFAO (Fin k) Q Δ)
    (T : UniformTransducer V Δ Γ) {x : ℕ → Δ} (hx : ∀ n : ℕ, dfaoComputeLsd M n = x n) :
    let M_R := reverseFunDFAO M
    let h := UniformMorphism.ofDFAO M_R
    let lam : Option (Q → Δ) → Δ := fun q? ↦ M_R.output (q?.getD M_R.start)
    let pr := findPeriodPreperiod h lam T
    ∃ (hp : 1 ≤ pr.1),
      let N_R := bfsDFAO h lam T pr.1 pr.2 hp none
      let N := N_R.reverse
      (∀ n : ℕ, dfaoComputeLsd N n = T.transduce x n) ∧
        Fintype.card (Q → Δ) = (Fintype.card Δ) ^ (Fintype.card Q) ∧
        Nat.card ({s // s ∈ reachableStatesBFS h lam T pr.1 pr.2 hp none} →
            Set.range N_R.output) ≤
          (Fintype.card Γ) ^ (reachableStatesBFS h lam T pr.1 pr.2 hp none).card := by
  let M_R := reverseFunDFAO M
  let h := UniformMorphism.ofDFAO M_R
  let lam : Option (Q → Δ) → Δ := fun q? ↦ M_R.output (q?.getD M_R.start)
  let pr := findPeriodPreperiod h lam T
  obtain ⟨hp1, _, _, _, hper⟩ := findPeriodPreperiod_spec h lam T
  have hh : h.IsProlongable none := UniformMorphism.isProlongable_ofDFAO M_R
  have hfix : lam ∘ h.fixedPoint none = x := by
    funext n
    change M_R.output ((h.fixedPoint none n).getD M_R.start) = x n
    rw [← dfaoComputeMsd_eq_ofDFAO hk M_R n, dfaoComputeMsd_apply, output_eval_reverseFunDFAO,
      msdDigits_reverse, ← dfaoComputeLsd_apply, hx]
  refine ⟨hp1, fun n ↦ ?_, Fintype.card_fun, ?_⟩
  · rw [dfaoComputeLsd_apply, DFAO.output_eval_reverse, lsdDigits_reverse, msdDigits_def,
      bfsDFAO_output_eval_digits_reverse hk hh lam T hp1 hper n, hfix]
  · let S := {s // s ∈ reachableStatesBFS h lam T pr.1 pr.2 hp1 none}
    let N_R := bfsDFAO h lam T pr.1 pr.2 hp1 none
    have hcardS : Fintype.card S = (reachableStatesBFS h lam T pr.1 pr.2 hp1 none).card :=
      Fintype.card_coe _
    rw [← hcardS]
    exact card_reverse_state_le N_R

/-- Specification that a `PartialDFAO` `M` computes `x : ℕ → Δ` over a generalized numeration
system `𝒩` in least-significant-digit-first (`lsd`) order (`arxiv2.tex`, L1265). -/
def PartialDFAO.ComputesLsd {k : ℕ} [NeZero k] {σ Δ : Type*} (M : PartialDFAO (Fin k) σ Δ)
    (𝒩 : NumerationSystem k) (x : ℕ → Δ) : Prop :=
  (∀ n : ℕ, M.computeOpt (𝒩.repr n).reverse = some (x n)) ∧
    (∀ m : ℕ, (¬ ∃ n : ℕ, 𝒩.baseVal n = m) → M.eval (lsdDigits k m) = none)

/-- Definitional unfolding of `PartialDFAO.ComputesLsd`. -/
theorem PartialDFAO.computesLsd_def {k : ℕ} [NeZero k] {σ Δ : Type*}
    (M : PartialDFAO (Fin k) σ Δ) (𝒩 : NumerationSystem k) (x : ℕ → Δ) :
    M.ComputesLsd 𝒩 x ↔
      (∀ n : ℕ, M.computeOpt (𝒩.repr n).reverse = some (x n)) ∧
        (∀ m : ℕ, (¬ ∃ n : ℕ, 𝒩.baseVal n = m) → M.eval (lsdDigits k m) = none) :=
  Iff.rfl

/-- Sequence `ℕ → Option Δ` computed in `lsd`-`k` mode by the completion `extendPartialDFAO M`. -/
def extendedSeqLsd {k : ℕ} [NeZero k] {σ Δ : Type*} (M : PartialDFAO (Fin k) σ Δ) (m : ℕ) :
    Option Δ :=
  dfaoComputeLsd (extendPartialDFAO M) m

/-- `extendedSeqLsd M m` simplifies to `M.computeOpt (lsdDigits k m)`. -/
@[simp, grind =]
theorem extendedSeqLsd_eq_computeOpt {k : ℕ} [NeZero k] {σ Δ : Type*}
    (M : PartialDFAO (Fin k) σ Δ) (m : ℕ) :
    extendedSeqLsd M m = M.computeOpt (lsdDigits k m) := by
  rw [extendedSeqLsd, dfaoComputeLsd_apply, output_eval_extendPartialDFAO]

private theorem filterMap_map_range_padded {k : ℕ} [NeZero k] {Δ : Type*}
    (𝒩 : NumerationSystem k) (x : ℕ → Δ) (y : ℕ → Option Δ)
    (hy_some : ∀ n : ℕ, y (𝒩.baseVal n) = some (x n))
    (hy_none : ∀ m : ℕ, (¬ ∃ n : ℕ, 𝒩.baseVal n = m) → y m = none) (n : ℕ) :
    ((List.range (𝒩.baseVal n)).map y).filterMap id = (List.range n).map x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt : 𝒩.baseVal n < 𝒩.baseVal (n + 1) := 𝒩.baseVal_strictMono (Nat.lt_succ_self n)
    have hsplit : List.range (𝒩.baseVal (n + 1)) = List.range (𝒩.baseVal n) ++
        [𝒩.baseVal n] ++
          (List.range (𝒩.baseVal (n + 1) - 𝒩.baseVal n - 1)).map (𝒩.baseVal n + 1 + ·) := by
      have h1 : 𝒩.baseVal (n + 1) =
          𝒩.baseVal n + 1 + (𝒩.baseVal (n + 1) - 𝒩.baseVal n - 1) := by omega
      conv_lhs => rw [h1, List.range_add, List.range_add]
      simp only [List.range_one]
      rfl
    have hnil : ((List.range (𝒩.baseVal (n + 1) - 𝒩.baseVal n - 1)).map
        (y ∘ fun j ↦ 𝒩.baseVal n + 1 + j)).filterMap id = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro m hm; rw [List.mem_map] at hm; rcases hm with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      exact hy_none _ fun ⟨r, hr⟩ ↦ by
        dsimp only at hr
        have h1 := 𝒩.baseVal_lt_iff.mp (by omega : 𝒩.baseVal n < 𝒩.baseVal r)
        have h2 := 𝒩.baseVal_lt_iff.mp (by omega : 𝒩.baseVal r < 𝒩.baseVal (n + 1))
        omega
    rw [hsplit, List.map_append, List.map_append, List.map_singleton, List.map_map,
      List.filterMap_append, List.filterMap_append, ih, List.filterMap_cons, hy_some n,
      show id (some (x n)) = some (x n) from rfl, hnil]
    simp [List.range_succ]

/-- **Generalized numeration `lsd` extension remark (`arxiv2.tex`, L1265)**: if a finite-state
partial DFAO `M` computes `x` in `lsd`-`𝒩`, then `extendPartialDFAO M` computes `extendedSeqLsd M`
as a `k`-automatic sequence; transducing with `extendTransducer T` via the `lsd`-`k` pipeline
yields an `lsd`-`k` DFAO matching `some (T.transduce x n)` at `𝒩.baseVal n` and `none`
elsewhere. -/
theorem generalized_numeration_lsd_transduce {k : ℕ} [NeZero k] {σ V Δ Γ : Type*} [Finite σ]
    [Finite V] {M : PartialDFAO (Fin k) σ Δ} {𝒩 : NumerationSystem k} {x : ℕ → Δ}
    (hM : M.ComputesLsd 𝒩 x) (T : UniformTransducer V Δ Γ) :
    let y := extendedSeqLsd M
    IsAutomatic k y ∧
      IsAutomatic k ((extendTransducer T).transduce y) ∧
      (∃ (Q' : Type) (_ : Fintype Q') (N : DFAO (Fin k) Q' (Option Γ)),
        ∀ m : ℕ, dfaoComputeLsd N m = (extendTransducer T).transduce y m) ∧
      (∀ n m : ℕ, 𝒩.repr n = baseMsdDigits k m →
        (extendTransducer T).transduce y m = some (T.transduce x n)) ∧
      (∀ m : ℕ, (¬ ∃ n : ℕ, 𝒩.repr n = baseMsdDigits k m) →
        (extendTransducer T).transduce y m = none) := by
  have hy_auto : IsAutomatic k (extendedSeqLsd M) := by
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Option σ)
    exact isAutomatic_iff_exists_dfao_lsd.mpr
      ⟨Fin m, inferInstance, DFAO.reindex e (extendPartialDFAO M), fun k₀ ↦ by
        rw [dfaoComputeLsd_apply, DFAO.output_eval_reindex, output_eval_extendPartialDFAO,
          extendedSeqLsd_eq_computeOpt]⟩
  have hy_some : ∀ n : ℕ, extendedSeqLsd M (𝒩.baseVal n) = some (x n) := fun n ↦ by
    rw [extendedSeqLsd_eq_computeOpt]
    have hrev : lsdDigits k (𝒩.baseVal n) = (𝒩.repr n).reverse := by
      rw [𝒩.repr_eq_baseMsdDigits_baseVal, baseMsdDigits_def, List.reverse_reverse,
        lsdDigits_def]
    rw [hrev]; exact hM.1 n
  have hy_none : ∀ m : ℕ, (¬ ∃ n : ℕ, 𝒩.baseVal n = m) → extendedSeqLsd M m = none :=
    fun m hm ↦ by
      rw [extendedSeqLsd_eq_computeOpt, PartialDFAO.computeOpt_def, hM.2 m hm, Option.map_none]
  have ⟨ht_auto, hN⟩ := thm_lsdTransduce (extendPartialDFAO M) (extendTransducer T) (fun _ ↦ rfl)
  refine ⟨hy_auto, ht_auto, hN, fun n m hnm ↦ ?_, fun m hm ↦ ?_⟩
  · have hm_eq : 𝒩.baseVal n = m := (𝒩.repr_eq_baseMsdDigits_iff n m).mp hnm
    subst hm_eq
    rw [UniformTransducer.transduce_eq_output_eval, eval_extendTransducer_eq_eval_filterMap,
      filterMap_map_range_padded 𝒩 x (extendedSeqLsd M) hy_some hy_none n, hy_some n]
    exact congrArg some (UniformTransducer.transduce_eq_output_eval T x n).symm
  · have hm' : ¬ ∃ n : ℕ, 𝒩.baseVal n = m := fun ⟨n, hn⟩ ↦
      hm ⟨n, (𝒩.repr_eq_baseMsdDigits_iff n m).mpr hn⟩
    rw [UniformTransducer.transduce_eq_output_eval, hy_none m hm']; rfl

/-- Non-degenerate witness for `PartialDFAO.ComputesLsd`: `ftmPartialDFAO` computes `ftm` in
`lsd`-order over `zeckendorfNumeration` (inhabiting the hypotheses of
`generalized_numeration_lsd_transduce`). -/
theorem ftmPartialDFAO_computesLsd :
    ftmPartialDFAO.ComputesLsd zeckendorfNumeration ftm := by
  refine ⟨fun n ↦ (ftmPartialDFAO_computeOpt_reverse _).trans (ftmPartialDFAO_computes.1 n),
    fun m hm ↦ ?_⟩
  have hrev : lsdDigits 2 m = (baseMsdDigits 2 m).reverse := by
    rw [baseMsdDigits_def, List.reverse_reverse, lsdDigits_def]
  have hopt : ftmPartialDFAO.computeOpt (lsdDigits 2 m) = none := by
    rw [hrev, ftmPartialDFAO_computeOpt_reverse, PartialDFAO.computeOpt_def,
      ftmPartialDFAO_computes.2 m hm, Option.map_none]
  rw [PartialDFAO.computeOpt_def] at hopt
  exact Option.map_eq_none_iff.mp hopt

end ReversalAndLsdTransduction

/-! ### Section 6.3 Example: `TSUM1_REV` and `TSUM2_REV` -/

section TsumRevExamples

/-- Explicit `7`-state lsd-`2` DFAO `TSUM1_REV` (`arxiv2.tex`, Figure `fig:TSUM1_REV` & Appendix
`TSUM1_REV.txt` L1461–1493) computing `t_1 = iterRunSum2 1 thueMorse`. -/
def tsum1RevDFAO : DFAO (Fin 2) (Fin 7) Bool where
  step q d := match q.1, d.1 with
    | 0, 0 => 1 | 0, _ => 2 | 1, 0 => 3 | 1, _ => 3 | 2, 0 => 4 | 2, _ => 5
    | 3, 0 => 3 | 3, _ => 6 | 4, 0 => 4 | 4, _ => 4 | 5, 0 => 5 | 5, _ => 5
    | 6, 0 => 6 | 6, _ => 3 | _, _ => 0
  start := 0
  output q := match q.1 with
    | 0 => false | 1 => false | 2 => true | 3 => false | 4 => true | 5 => false | _ => true

/-- Explicit `10`-state lsd-`2` DFAO `TSUM2_REV` (`arxiv2.tex`, Figure `fig:TSUM2_REV` /
`TSUM2_REV.pdf`) computing `t_2 = iterRunSum2 2 thueMorse`. -/
def tsum2RevDFAO : DFAO (Fin 2) (Fin 10) Bool where
  step q d := match q.1, d.1 with
    | 0, 0 => 1 | 0, _ => 2 | 1, 0 => 3 | 1, _ => 4 | 2, 0 => 5 | 2, _ => 4
    | 3, 0 => 6 | 3, _ => 6 | 4, 0 => 7 | 4, _ => 8 | 5, 0 => 9 | 5, _ => 9
    | 6, 0 => 6 | 6, _ => 9 | 7, 0 => 7 | 7, _ => 7 | 8, 0 => 8 | 8, _ => 8
    | 9, 0 => 9 | 9, _ => 6 | _, _ => 0
  start := 0
  output q := match q.1 with
    | 0 => false | 1 => false | 2 => true | 3 => false | 4 => true
    | 5 => true  | 6 => false | 7 => true | 8 => false | _ => true

private theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private theorem thueMorse_lsdWordToNat_cons (a : Fin 2) (u : List (Fin 2)) :
    thueMorse (lsdWordToNat (a :: u)) = xor (decide (a = 1)) (thueMorse (lsdWordToNat u)) := by
  rw [lsdWordToNat_cons]
  rcases fin2_cases a with rfl | rfl <;> simp [thueMorse_two_mul, thueMorse_two_mul_add_one]

private theorem evalFrom_tsumRev_toggle {σ : Type*} (M : DFAO (Fin 2) σ Bool) (s0 s1 : σ)
    (h0 : ∀ a : Fin 2, M.step s0 a = if decide (a = 1) then s1 else s0)
    (h1 : ∀ a : Fin 2, M.step s1 a = if decide (a = 1) then s0 else s1)
    (b : Bool) (u : List (Fin 2)) :
    M.evalFrom (if b then s1 else s0) u =
      if xor b (thueMorse (lsdWordToNat u)) then s1 else s0 := by
  induction u generalizing b with
  | nil => simp [DFAO.evalFrom_nil, lsdWordToNat_def, thueMorse_zero]
  | cons a u ih =>
    rw [DFAO.evalFrom_cons, thueMorse_lsdWordToNat_cons]
    have hstep : M.step (if b then s1 else s0) a =
        if xor b (decide (a = 1)) then s1 else s0 := by
      cases b <;> rcases fin2_cases a with rfl | rfl <;> simp [h0, h1]
    rw [hstep, ih (xor b (decide (a = 1))), Bool.xor_assoc]

private theorem evalFrom_sink {σ : Type*} (M : DFAO (Fin 2) σ Bool) (s : σ)
    (hs : ∀ a : Fin 2, M.step s a = s) (u : List (Fin 2)) : M.evalFrom s u = s := by
  induction u with
  | nil => exact DFAO.evalFrom_nil M s
  | cons a u ih => rw [DFAO.evalFrom_cons, hs a, ih]

/-- On every binary word `w` (including trailing zeros), `tsum1RevDFAO` outputs
`iterRunSum2 1 thueMorse (lsdWordToNat w)`. -/
theorem output_eval_tsum1RevDFAO (w : List (Fin 2)) :
    tsum1RevDFAO.output (tsum1RevDFAO.eval w) = iterRunSum2 1 thueMorse (lsdWordToNat w) := by
  have hev := iterRunSum2_two_pow_thueMorse_mul_add 0
  simp only [pow_zero, mul_one, show (2 ^ (0 + 2) : ℕ) = 4 by rfl] at hev
  have htog := evalFrom_tsumRev_toggle tsum1RevDFAO 3 6 (fun a ↦ by fin_cases a <;> rfl)
    (fun a ↦ by fin_cases a <;> rfl)
  have hs4 := evalFrom_sink tsum1RevDFAO 4 fun a ↦ by fin_cases a <;> rfl
  have hs5 := evalFrom_sink tsum1RevDFAO 5 fun a ↦ by fin_cases a <;> rfl
  rcases w with _ | ⟨a, _ | ⟨b, u⟩⟩
  · simp [tsum1RevDFAO, DFAO.eval_nil, lsdWordToNat_def, iterRunSum2_apply_zero, thueMorse_zero]
  · rw [show lsdWordToNat [a] = 4 * 0 + a.1 by simp [lsdWordToNat_def], hev 0 a.1 (by omega)]
    rcases fin2_cases a with rfl | rfl <;> simp [tsum1RevDFAO, thueMorse_zero]
  · have hval : lsdWordToNat (a :: b :: u) = 4 * lsdWordToNat u + (a.1 + 2 * b.1) := by
      rw [lsdWordToNat_cons, lsdWordToNat_cons]; ring
    rw [hval, hev (lsdWordToNat u) (a.1 + 2 * b.1) (by omega), DFAO.eval_cons, DFAO.evalFrom_cons]
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · rw [show tsum1RevDFAO.step (tsum1RevDFAO.step tsum1RevDFAO.start 0) 0 =
        if false then 6 else 3 from rfl, htog false u]
      simp [tsum1RevDFAO, thueMorse_zero]; cases thueMorse (lsdWordToNat u) <;> rfl
    · rw [show tsum1RevDFAO.step (tsum1RevDFAO.step tsum1RevDFAO.start 0) 1 =
        if false then 6 else 3 from rfl, htog false u]
      simp [tsum1RevDFAO, thueMorse_zero]; cases thueMorse (lsdWordToNat u) <;> rfl
    · rw [show tsum1RevDFAO.step (tsum1RevDFAO.step tsum1RevDFAO.start 1) 0 = 4 from rfl, hs4]
      simp [tsum1RevDFAO]
    · rw [show tsum1RevDFAO.step (tsum1RevDFAO.step tsum1RevDFAO.start 1) 1 = 5 from rfl, hs5]
      simp [tsum1RevDFAO]

/-- `tsum1RevDFAO` computes `iterRunSum2 1 thueMorse` in lsd-`2` mode. -/
theorem dfaoComputeLsd_tsum1RevDFAO (n : ℕ) :
    dfaoComputeLsd tsum1RevDFAO n = iterRunSum2 1 thueMorse n := by
  rw [dfaoComputeLsd_apply, output_eval_tsum1RevDFAO, lsdWordToNat_lsdDigits (by decide)]

/-- `tsum1RevDFAO` agrees with `tsum1DFAO` on reversed binary words. -/
theorem output_eval_tsum1RevDFAO_eq_tsum1DFAO_reverse (w : List (Fin 2)) :
    tsum1RevDFAO.output (tsum1RevDFAO.eval w) = tsum1DFAO.output (tsum1DFAO.eval w.reverse) := by
  rw [output_eval_tsum1RevDFAO, output_eval_tsum1DFAO, ← msdWordToNat_reverse,
    msdWordToNat_eq_wordToNat]

/-- Reversing `tsum1RevDFAO` matches `tsum1DFAO` in msd-`2` mode (`arxiv2.tex`, L1240–1242). -/
theorem dfaoComputeMsd_reverse_tsum1RevDFAO (n : ℕ) :
    dfaoComputeMsd tsum1RevDFAO.reverse n = dfaoComputeMsd tsum1DFAO n := by
  rw [dfaoComputeMsd_reverse, dfaoComputeLsd_tsum1RevDFAO, dfaoComputeMsd_tsum1DFAO]

/-- On every binary word `w` (including trailing zeros), `tsum2RevDFAO` outputs
`iterRunSum2 2 thueMorse (lsdWordToNat w)`. -/
theorem output_eval_tsum2RevDFAO (w : List (Fin 2)) :
    tsum2RevDFAO.output (tsum2RevDFAO.eval w) = iterRunSum2 2 thueMorse (lsdWordToNat w) := by
  have hev := iterRunSum2_two_pow_thueMorse_mul_add 1
  simp only [pow_one, show (2 * 2 : ℕ) = 4 by rfl, show (3 * 2 : ℕ) = 6 by rfl,
    show (2 ^ (1 + 2) : ℕ) = 8 by rfl] at hev
  have htog := evalFrom_tsumRev_toggle tsum2RevDFAO 6 9 (fun a ↦ by fin_cases a <;> rfl)
    (fun a ↦ by fin_cases a <;> rfl)
  have hs7 := evalFrom_sink tsum2RevDFAO 7 fun a ↦ by fin_cases a <;> rfl
  have hs8 := evalFrom_sink tsum2RevDFAO 8 fun a ↦ by fin_cases a <;> rfl
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
  · simp [tsum2RevDFAO, DFAO.eval_nil, lsdWordToNat_def, iterRunSum2_apply_zero, thueMorse_zero]
  · rw [show lsdWordToNat [a] = 8 * 0 + a.1 by simp [lsdWordToNat_def], hev 0 a.1 (by omega)]
    rcases fin2_cases a with rfl | rfl <;> simp [tsum2RevDFAO, thueMorse_zero, thueMorse_one]
  · rw [show lsdWordToNat [a, b] = 8 * 0 + (a.1 + 2 * b.1) by
        rw [lsdWordToNat_cons, lsdWordToNat_cons, lsdWordToNat_def, List.map_nil,
          Nat.ofDigits_nil]; ring,
      hev 0 (a.1 + 2 * b.1) (by omega)]
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      simp [tsum2RevDFAO, DFAO.eval_cons, thueMorse_zero, thueMorse_one]
  · have hval : lsdWordToNat (a :: b :: c :: u) =
        8 * lsdWordToNat u + (a.1 + 2 * b.1 + 4 * c.1) := by
      rw [lsdWordToNat_cons, lsdWordToNat_cons, lsdWordToNat_cons]; ring
    rw [hval, hev (lsdWordToNat u) (a.1 + 2 * b.1 + 4 * c.1) (by omega),
      DFAO.eval_cons, DFAO.evalFrom_cons, DFAO.evalFrom_cons]
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      rcases fin2_cases c with rfl | rfl
    · rw [show tsum2RevDFAO.step (tsum2RevDFAO.step (tsum2RevDFAO.step tsum2RevDFAO.start 0) 0) 0
        = if false then 9 else 6 from rfl, htog false u]
      simp [tsum2RevDFAO, thueMorse_zero]; cases thueMorse (lsdWordToNat u) <;> rfl
    · rw [show tsum2RevDFAO.step (tsum2RevDFAO.step (tsum2RevDFAO.step tsum2RevDFAO.start 0) 0) 1
        = if false then 9 else 6 from rfl, htog false u]
      simp [tsum2RevDFAO, thueMorse_zero]; cases thueMorse (lsdWordToNat u) <;> rfl
    · rw [show tsum2RevDFAO.step (tsum2RevDFAO.step (tsum2RevDFAO.step tsum2RevDFAO.start 0) 1) 0
        = 7 from rfl, hs7]; simp [tsum2RevDFAO]
    · rw [show tsum2RevDFAO.step (tsum2RevDFAO.step (tsum2RevDFAO.step tsum2RevDFAO.start 0) 1) 1
        = 8 from rfl, hs8]; simp [tsum2RevDFAO]
    · rw [show tsum2RevDFAO.step (tsum2RevDFAO.step (tsum2RevDFAO.step tsum2RevDFAO.start 1) 0) 0
        = if true then 9 else 6 from rfl, htog true u]
      simp [tsum2RevDFAO, thueMorse_one]; cases thueMorse (lsdWordToNat u) <;> rfl
    · rw [show tsum2RevDFAO.step (tsum2RevDFAO.step (tsum2RevDFAO.step tsum2RevDFAO.start 1) 0) 1
        = if true then 9 else 6 from rfl, htog true u]
      simp [tsum2RevDFAO, thueMorse_one]; cases thueMorse (lsdWordToNat u) <;> rfl
    · rw [show tsum2RevDFAO.step (tsum2RevDFAO.step (tsum2RevDFAO.step tsum2RevDFAO.start 1) 1) 0
        = 7 from rfl, hs7]; simp [tsum2RevDFAO]
    · rw [show tsum2RevDFAO.step (tsum2RevDFAO.step (tsum2RevDFAO.step tsum2RevDFAO.start 1) 1) 1
        = 8 from rfl, hs8]; simp [tsum2RevDFAO]

/-- `tsum2RevDFAO` computes `iterRunSum2 2 thueMorse` in lsd-`2` mode. -/
theorem dfaoComputeLsd_tsum2RevDFAO (n : ℕ) :
    dfaoComputeLsd tsum2RevDFAO n = iterRunSum2 2 thueMorse n := by
  rw [dfaoComputeLsd_apply, output_eval_tsum2RevDFAO, lsdWordToNat_lsdDigits (by decide)]

/-- `tsum2RevDFAO` computes the `runSum2Transducer` transduction of `tsum1RevDFAO` (`arxiv2.tex`,
L1244–1246). -/
theorem dfaoComputeLsd_tsum2RevDFAO_eq_runSum2_tsum1Rev (n : ℕ) :
    dfaoComputeLsd tsum2RevDFAO n =
      runSum2Transducer.transduce (dfaoComputeLsd tsum1RevDFAO) n := by
  rw [dfaoComputeLsd_tsum2RevDFAO,
    show dfaoComputeLsd tsum1RevDFAO = iterRunSum2 1 thueMorse from
      funext dfaoComputeLsd_tsum1RevDFAO,
    ← iterRunSum2_succ 1 thueMorse]

/-- `tsum2RevDFAO` agrees with `tsum2DFAO` on reversed binary words. -/
theorem output_eval_tsum2RevDFAO_eq_tsum2DFAO_reverse (w : List (Fin 2)) :
    tsum2RevDFAO.output (tsum2RevDFAO.eval w) = tsum2DFAO.output (tsum2DFAO.eval w.reverse) := by
  rw [output_eval_tsum2RevDFAO, output_eval_tsum2DFAO, ← msdWordToNat_reverse,
    msdWordToNat_eq_wordToNat]

/-- Reversing `tsum2RevDFAO` matches `tsum2DFAO` in msd-`2` mode (`arxiv2.tex`, L1257–1259). -/
theorem dfaoComputeMsd_reverse_tsum2RevDFAO (n : ℕ) :
    dfaoComputeMsd tsum2RevDFAO.reverse n = dfaoComputeMsd tsum2DFAO n := by
  rw [dfaoComputeMsd_reverse, dfaoComputeLsd_tsum2RevDFAO, dfaoComputeMsd_tsum2DFAO]

/-- Every state of `tsum1RevDFAO` (`7` states) and `tsum2RevDFAO` (`10` states) is reachable
from `start`. -/
theorem tsumRevDFAO_reachable_all_states :
    (∀ q : Fin 7, ∃ w : List (Fin 2), tsum1RevDFAO.eval w = q) ∧
    (∀ q : Fin 10, ∃ w : List (Fin 2), tsum2RevDFAO.eval w = q) := by
  refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
  · fin_cases q
    · exact ⟨[], by simp [tsum1RevDFAO]⟩
    · exact ⟨[0], by simp [tsum1RevDFAO]⟩
    · exact ⟨[1], by simp [tsum1RevDFAO]⟩
    · exact ⟨[0, 0], by simp [tsum1RevDFAO]⟩
    · exact ⟨[1, 0], by simp [tsum1RevDFAO]⟩
    · exact ⟨[1, 1], by simp [tsum1RevDFAO]⟩
    · exact ⟨[0, 0, 1], by simp [tsum1RevDFAO]⟩
  · fin_cases q
    · exact ⟨[], by simp [tsum2RevDFAO]⟩
    · exact ⟨[0], by simp [tsum2RevDFAO]⟩
    · exact ⟨[1], by simp [tsum2RevDFAO]⟩
    · exact ⟨[0, 0], by simp [tsum2RevDFAO]⟩
    · exact ⟨[0, 1], by simp [tsum2RevDFAO]⟩
    · exact ⟨[1, 0], by simp [tsum2RevDFAO]⟩
    · exact ⟨[0, 0, 0], by simp [tsum2RevDFAO]⟩
    · exact ⟨[0, 1, 0], by simp [tsum2RevDFAO]⟩
    · exact ⟨[0, 1, 1], by simp [tsum2RevDFAO]⟩
    · exact ⟨[1, 0, 0], by simp [tsum2RevDFAO]⟩

end TsumRevExamples

end Papers.arxiv_2303_15203
