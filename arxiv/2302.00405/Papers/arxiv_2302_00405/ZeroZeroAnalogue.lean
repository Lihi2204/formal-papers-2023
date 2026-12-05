module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narad Rampersad, Jeffrey Shallit,
   "Rudin-Shapiro Sums Via Automata Theory and Logic", arXiv:2302.00405 (v1),
   https://arxiv.org/abs/2302.00405. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00405.Automata

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The `00`-Counting Rudin–Shapiro Analogue: Definitions, Recurrences, and Synchronization

This module formalizes the first half of Section 11 (*Going further*, `rssums3.tex:1335-1406`) of
Narad Rampersad and Jeffrey Shallit, *Rudin-Shapiro Sums Via Automata Theory and Logic*
(`arXiv:2302.00405v1`), under standard Lean axioms:

1. **Overlapping `00`-count and sequences $a'(n)$, $s'(n)$, $t'(n)$** (`rssums3.tex:1338-1379`,
   Table 2 `\label{tab2}`): canonical binary `00`-block count `count00`, recursive sign sequence
   `rudinShapiroPrimeSign` ($a'(n) = (-1)^{\mathrm{count00}(n)}$), inclusive summatory functions
   `rudinShapiroSPrime` and `rudinShapiroTPrime`, and Table 2 values ($0 \le n \le 15$).
2. **Coupled binary and base-$4$ recurrences** (`rssums3.tex:1389-1406`, Theorem 29, parts (a) and
   (b)): binary recurrences for $s'(2n)$, $s'(2n + 1)$, $t'(2n)$ (both for $n \ge 1$ using
   $s'(n - 1)$ and for all $n \ge 0$ using $\sum_{i < n} a'(i)$), and $t'(2n + 1)$, together with
   base-$4$ recurrences for $a'$, $s'$, and $t'$, $s'(n) \ge 1$, and $t'(n) \le 1$.
3. **`(4, 2)`-synchronization** (`rssums3.tex:1380-1382`): explicit finite-state discrepancy
   automata proving `IsSynchronized 4 2` for $s'(n)$ and $1 - t'(n)$.

## Main declarations

- `Papers.arxiv_2302_00405.wordCount00`, `Papers.arxiv_2302_00405.count00`,
  `Papers.arxiv_2302_00405.rudinShapiroPrimeSign`,
  `Papers.arxiv_2302_00405.rudinShapiroPrimeSign_eq_neg_one_pow_count00`,
  `Papers.arxiv_2302_00405.rudinShapiroSPrime`, `Papers.arxiv_2302_00405.rudinShapiroTPrime`,
  `Papers.arxiv_2302_00405.rudinShapiroPrime_table2_values`.
- `Papers.arxiv_2302_00405.rudinShapiroSPrime_two_mul`,
  `Papers.arxiv_2302_00405.rudinShapiroSPrime_two_mul_add_one`,
  `Papers.arxiv_2302_00405.rudinShapiroTPrime_two_mul`,
  `Papers.arxiv_2302_00405.rudinShapiroTPrime_two_mul_range`,
  `Papers.arxiv_2302_00405.rudinShapiroTPrime_two_mul_add_one`.
- `Papers.arxiv_2302_00405.rudinShapiroSPrime_four_mul`,
  `Papers.arxiv_2302_00405.rudinShapiroSPrime_four_mul_add_one`,
  `Papers.arxiv_2302_00405.rudinShapiroSPrime_four_mul_add_two`,
  `Papers.arxiv_2302_00405.rudinShapiroSPrime_four_mul_add_three`.
- `Papers.arxiv_2302_00405.isSynchronized_rudinShapiroSPrime`,
  `Papers.arxiv_2302_00405.isSynchronized_one_sub_rudinShapiroTPrime`.

## Source correspondence

- `rssums3.tex:1338-1382` (Section 11, Table 2 `\label{tab2}`): `wordCount00`,
  `count00`, `rudinShapiroPrimeSign`, `rudinShapiroPrimeSign_eq_neg_one_pow_count00`,
  `rudinShapiroSPrime`, `rudinShapiroTPrime`, `rudinShapiroPrime_table2_values`,
  `isSynchronized_rudinShapiroSPrime`, `isSynchronized_one_sub_rudinShapiroTPrime`.
- `rssums3.tex:1389-1406` (Theorem 29, parts (a)–(b), with $r'_n = a'(n)$):
  `rudinShapiroSPrime_two_mul`, `rudinShapiroSPrime_two_mul_add_one`, `rudinShapiroTPrime_two_mul`,
  `rudinShapiroTPrime_two_mul_range`, `rudinShapiroTPrime_two_mul_add_one`,
  `rudinShapiroSPrime_four_mul`, `rudinShapiroSPrime_four_mul_add_one`,
  `rudinShapiroSPrime_four_mul_add_two`, `rudinShapiroSPrime_four_mul_add_three`.

## Formalization Notes

None in parts (a)–(b) of Theorem 29 (for errata in parts (c) and (f), see `ZeroZeroExtrema.lean`
and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2302_00405

open scoped BigOperators

/-! ### Overlapping `00`-Count, Sign Sequence `a'(n)`, and Sums `s'(n)`, `t'(n)` -/

/-- Number of (possibly overlapping) occurrences of adjacent zeros `00` in a binary word. -/
def wordCount00 : List (Fin 2) → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a.val = 0 ∧ b.val = 0 then 1 else 0) + wordCount00 (b :: rest)

/-- The empty binary word contains zero `00` blocks. -/
@[simp] theorem wordCount00_nil : wordCount00 [] = 0 := by rfl

/-- Any single-digit binary word contains zero `00` blocks. -/
@[simp] theorem wordCount00_singleton (a : Fin 2) : wordCount00 [a] = 0 := by rfl

/-- Step recurrence for `wordCount00` on a word of length at least $2$. -/
@[simp] theorem wordCount00_cons_cons (a b : Fin 2) (rest : List (Fin 2)) :
    wordCount00 (a :: b :: rest) =
      (if a.val = 0 ∧ b.val = 0 then 1 else 0) + wordCount00 (b :: rest) := by rfl

private lemma wordCount00_snoc (xs : List (Fin 2)) (c d : Fin 2) :
    wordCount00 (xs ++ [c, d]) =
      wordCount00 (xs ++ [c]) + (if c.val = 0 ∧ d.val = 0 then 1 else 0) := by
  induction xs with
  | nil => simp [add_comm]
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail => simp only [List.cons_append, wordCount00_cons_cons] at ih ⊢; rw [ih, add_assoc]

/-- Number of (possibly overlapping) occurrences of `00` in $(n)_2$. -/
def count00 (n : ℕ) : ℕ := wordCount00 (msdDigits 2 n)

/-- Unfolded formula for `count00` in terms of `wordCount00` and `msdDigits`. -/
theorem count00_def (n : ℕ) : count00 n = wordCount00 (msdDigits 2 n) := by rfl

/-- Zero has empty canonical binary expansion `(0)_2 = []` and hence zero `00` blocks. -/
@[simp] theorem count00_zero : count00 0 = 0 := by simp [count00_def]

/-- Appending a binary `0` to $(n)_2$ for $n \ge 1$ increments `count00` iff $n$ is even. -/
theorem count00_two_mul {n : ℕ} (hn : 1 ≤ n) : count00 (2 * n) = count00 n + (n + 1) % 2 := by
  have hdig : msdDigits 2 (2 * n) = msdDigits 2 n ++ [0] := by
    simpa using msdDigits_mul_add (b := 2) (by decide) (q := n) (r := 0) (by decide)
      (Or.inl (by omega))
  rw [count00_def, count00_def, hdig]
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  · have hsub : msdDigits 2 n = msdDigits 2 (n / 2) ++ [0] := by
      conv_lhs => rw [show n = 2 * (n / 2) + 0 by omega]
      exact msdDigits_mul_add (b := 2) (by decide) (by decide) (Or.inl (by omega))
    rw [hsub, show (n + 1) % 2 = 1 by omega]
    simpa [List.append_assoc] using wordCount00_snoc (msdDigits 2 (n / 2)) 0 0
  · have hsub : msdDigits 2 n = msdDigits 2 (n / 2) ++ [1] := by
      conv_lhs => rw [show n = 2 * (n / 2) + 1 by omega]
      exact msdDigits_mul_add (b := 2) (by decide) (by decide) (Or.inr (by decide))
    rw [hsub, show (n + 1) % 2 = 0 by omega]
    simpa [List.append_assoc] using wordCount00_snoc (msdDigits 2 (n / 2)) 1 0

/-- Appending a binary `1` leaves the number of `00` blocks unchanged. -/
@[simp] theorem count00_two_mul_add_one (n : ℕ) : count00 (2 * n + 1) = count00 n := by
  rw [count00_def, count00_def,
    msdDigits_mul_add (b := 2) (by decide) (q := n) (r := 1) (by decide) (Or.inr (by decide))]
  cases msdDigits 2 n using List.reverseRecOn with
  | nil => simp
  | append_singleton xs c => simpa using wordCount00_snoc xs c 1

/-- The `00`-analogue Rudin–Shapiro sign sequence $a'(n) \in \{-1, 1\}$, defined recursively by
$a'(0) = 1$, $a'(2n) = (-1)^{n + 1} a'(n)$ for $n \ge 1$, and $a'(2n + 1) = a'(n)$ for $n \ge 0$. -/
def rudinShapiroPrimeSign (n : ℕ) : ℤ :=
  if n = 0 then 1
  else if n % 2 = 0 then (-1 : ℤ) ^ (n / 2 + 1) * rudinShapiroPrimeSign (n / 2)
  else rudinShapiroPrimeSign (n / 2)

/-- Unfolded one-step recursive equation for `rudinShapiroPrimeSign`. -/
theorem rudinShapiroPrimeSign_def (n : ℕ) : rudinShapiroPrimeSign n =
    if n = 0 then 1 else if n % 2 = 0 then (-1 : ℤ) ^ (n / 2 + 1) * rudinShapiroPrimeSign (n / 2)
    else rudinShapiroPrimeSign (n / 2) := by rw [rudinShapiroPrimeSign]

/-- Initial condition $a'(0) = 1$. -/
@[simp] theorem rudinShapiroPrimeSign_zero : rudinShapiroPrimeSign 0 = 1 := by
  rw [rudinShapiroPrimeSign_def]; simp

/-- Even-index recurrence $a'(2n) = (-1)^{n + 1} a'(n)$ for $n \ge 1$. -/
theorem rudinShapiroPrimeSign_two_mul {n : ℕ} (hn : 1 ≤ n) :
    rudinShapiroPrimeSign (2 * n) = (-1 : ℤ) ^ (n + 1) * rudinShapiroPrimeSign n := by
  rw [rudinShapiroPrimeSign_def]; simp [show 2 * n ≠ 0 by omega]

/-- Odd-index recurrence $a'(2n + 1) = a'(n)$ for $n \ge 0$. -/
@[simp] theorem rudinShapiroPrimeSign_two_mul_add_one (n : ℕ) :
    rudinShapiroPrimeSign (2 * n + 1) = rudinShapiroPrimeSign n := by
  rw [rudinShapiroPrimeSign_def]
  simp [show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]

/-- Value $a'(1) = 1$. -/
@[simp] theorem rudinShapiroPrimeSign_one : rudinShapiroPrimeSign 1 = 1 := by
  simpa using rudinShapiroPrimeSign_two_mul_add_one 0

/-- Parity characterization $a'(n) = (-1)^{\mathrm{count00}(n)}$ relating $a'(n)$ to `count00`. -/
theorem rudinShapiroPrimeSign_eq_neg_one_pow_count00 (n : ℕ) :
    rudinShapiroPrimeSign n = (-1 : ℤ) ^ count00 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hk : 1 ≤ k := by omega
        rw [rudinShapiroPrimeSign_two_mul hk, count00_two_mul hk, ih k (by omega),
          pow_add (-1 : ℤ) (count00 k), mul_comm ((-1 : ℤ) ^ (k + 1))]; congr 1
        rcases Nat.even_or_odd' (k + 1) with ⟨m, hm | hm⟩
        · rw [hm]; simp [(even_two_mul m).neg_one_pow]
        · rw [show (k + 1) % 2 = 1 by omega, pow_one, hm, (odd_two_mul_add_one m).neg_one_pow]
      · rw [rudinShapiroPrimeSign_two_mul_add_one, count00_two_mul_add_one, ih k (by omega)]

/-- Every term of `rudinShapiroPrimeSign` equals $1$ or $-1$. -/
theorem rudinShapiroPrimeSign_eq_one_or_neg_one (n : ℕ) :
    rudinShapiroPrimeSign n = 1 ∨ rudinShapiroPrimeSign n = -1 :=
  rudinShapiroPrimeSign_eq_neg_one_pow_count00 n ▸ neg_one_pow_eq_or ℤ (count00 n)

/-- Inclusive summatory function $s'(n) = \sum_{0 \le i \le n} a'(i)$ of the `00`-analogue. -/
def rudinShapiroSPrime (n : ℕ) : ℤ := ∑ i ∈ Finset.Iic n, rudinShapiroPrimeSign i

/-- Inclusive alternating summatory function $t'(n) = \sum_{0 \le i \le n} (-1)^i a'(i)$. -/
def rudinShapiroTPrime (n : ℕ) : ℤ := ∑ i ∈ Finset.Iic n, (-1 : ℤ) ^ i * rudinShapiroPrimeSign i

/-- Unfolded finite-sum formula for `rudinShapiroSPrime`. -/
theorem rudinShapiroSPrime_def (n : ℕ) :
    rudinShapiroSPrime n = ∑ i ∈ Finset.Iic n, rudinShapiroPrimeSign i := by rfl

/-- Unfolded finite-sum formula for `rudinShapiroTPrime`. -/
theorem rudinShapiroTPrime_def (n : ℕ) :
    rudinShapiroTPrime n = ∑ i ∈ Finset.Iic n, (-1 : ℤ) ^ i * rudinShapiroPrimeSign i := by rfl

/-- Initial value $s'(0) = 1$. -/
@[simp] theorem rudinShapiroSPrime_zero : rudinShapiroSPrime 0 = 1 := by
  rw [rudinShapiroSPrime_def, ← Nat.range_succ_eq_Iic, Finset.sum_range_one]; simp

/-- Initial value $t'(0) = 1$. -/
@[simp] theorem rudinShapiroTPrime_zero : rudinShapiroTPrime 0 = 1 := by
  rw [rudinShapiroTPrime_def, ← Nat.range_succ_eq_Iic, Finset.sum_range_one]; simp

/-- One-step recurrence $s'(n + 1) = s'(n) + a'(n + 1)$. -/
theorem rudinShapiroSPrime_succ (n : ℕ) :
    rudinShapiroSPrime (n + 1) = rudinShapiroSPrime n + rudinShapiroPrimeSign (n + 1) := by
  simp only [rudinShapiroSPrime_def, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ]

/-- One-step recurrence $t'(n + 1) = t'(n) + (-1)^{n + 1} a'(n + 1)$. -/
theorem rudinShapiroTPrime_succ (n : ℕ) : rudinShapiroTPrime (n + 1) =
    rudinShapiroTPrime n + (-1 : ℤ) ^ (n + 1) * rudinShapiroPrimeSign (n + 1) := by
  simp only [rudinShapiroTPrime_def, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ]

/-- Value $s'(1) = 2$. -/
@[simp] theorem rudinShapiroSPrime_one : rudinShapiroSPrime 1 = 2 := by
  rw [rudinShapiroSPrime_succ 0, rudinShapiroSPrime_zero, rudinShapiroPrimeSign_one]; ring

/-- Value $t'(1) = 0$. -/
@[simp] theorem rudinShapiroTPrime_one : rudinShapiroTPrime 1 = 0 := by
  rw [rudinShapiroTPrime_succ 0, rudinShapiroTPrime_zero, rudinShapiroPrimeSign_one]; ring

private def aPrimeFuel : ℕ → ℕ → ℤ
  | _, 0 | 0, _ + 1 => 1
  | fuel + 1, m + 1 =>
    if (m + 1) % 2 = 0 then (-1 : ℤ) ^ ((m + 1) / 2 + 1) * aPrimeFuel fuel ((m + 1) / 2)
    else aPrimeFuel fuel ((m + 1) / 2)

private def aPrimeFast (n : ℕ) : ℤ := aPrimeFuel n n

private def sPrimeFast : ℕ → ℤ | 0 => 1 | n + 1 => sPrimeFast n + aPrimeFast (n + 1)

private def tPrimeFast : ℕ → ℤ
  | 0 => 1 | n + 1 => tPrimeFast n + (-1 : ℤ) ^ (n + 1) * aPrimeFast (n + 1)

private lemma aPrime_eq_fuel (fuel : ℕ) :
    ∀ n ≤ fuel, rudinShapiroPrimeSign n = aPrimeFuel fuel n := by
  induction fuel with
  | zero => intro n hn; obtain rfl : n = 0 := by omega
            simp [aPrimeFuel]
  | succ fuel ih =>
    rintro (_ | m) hn; · simp [aPrimeFuel]
    rw [rudinShapiroPrimeSign_def, aPrimeFuel, ih ((m + 1) / 2) (by omega)]; simp

private lemma aPrime_eq_fast (n : ℕ) : rudinShapiroPrimeSign n = aPrimeFast n :=
  aPrime_eq_fuel n n le_rfl

private lemma sPrime_eq_fast (n : ℕ) : rudinShapiroSPrime n = sPrimeFast n := by
  induction n with
  | zero => simp [sPrimeFast]
  | succ m ih => rw [rudinShapiroSPrime_succ, ih, aPrime_eq_fast]; rfl

private lemma tPrime_eq_fast (n : ℕ) : rudinShapiroTPrime n = tPrimeFast n := by
  induction n with
  | zero => simp [tPrimeFast]
  | succ m ih => rw [rudinShapiroTPrime_succ, ih, aPrime_eq_fast]; rfl

/-- Initial values of $a'(n)$, $s'(n)$, and $t'(n)$ for $0 \le n \le 15$. -/
theorem rudinShapiroPrime_table2_values :
    (List.range 16).map rudinShapiroPrimeSign =
        [1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1] ∧
      (List.range 16).map rudinShapiroSPrime = [1, 2, 3, 4, 3, 4, 5, 6, 7, 6, 7, 8, 7, 8, 9, 10] ∧
      (List.range 16).map rudinShapiroTPrime =
        [1, 0, 1, 0, -1, -2, -1, -2, -1, 0, 1, 0, -1, -2, -1, -2] := by
  rw [show rudinShapiroPrimeSign = aPrimeFast from funext aPrime_eq_fast,
    show rudinShapiroSPrime = sPrimeFast from funext sPrime_eq_fast,
    show rudinShapiroTPrime = tPrimeFast from funext tPrime_eq_fast]; decide

/-! ### Coupled Binary and Base-`4` Recurrences and `(4, 2)`-Synchronization -/

private lemma rudinShapiroSPrime_and_TPrime_odd (n : ℕ) :
    rudinShapiroSPrime (2 * n + 1) = rudinShapiroSPrime n - rudinShapiroTPrime n + 2 ∧
      rudinShapiroTPrime (2 * n + 1) = -rudinShapiroTPrime n - rudinShapiroSPrime n + 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    obtain ⟨ihS, ihT⟩ := ih
    have hev : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    have ha_ev : rudinShapiroPrimeSign (2 * m + 2) =
        (-1 : ℤ) ^ (m + 2) * rudinShapiroPrimeSign (m + 1) := by
      simpa [Nat.mul_add] using rudinShapiroPrimeSign_two_mul (n := m + 1) (by omega)
    have ha_od : rudinShapiroPrimeSign (2 * m + 3) = rudinShapiroPrimeSign (m + 1) := by
      simpa [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] using
        rudinShapiroPrimeSign_two_mul_add_one (m + 1)
    have hpow : (-1 : ℤ) ^ (m + 2) = -((-1 : ℤ) ^ (m + 1)) := by
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]; ring
    have hp2 : (-1 : ℤ) ^ (2 * m + 2) = 1 := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, (even_two_mul (m + 1)).neg_one_pow]
    have hp3 : (-1 : ℤ) ^ (2 * m + 3) = -1 := by
      rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega, (odd_two_mul_add_one (m + 1)).neg_one_pow]
    refine ⟨?_, ?_⟩ <;> rw [hev]
    · rw [rudinShapiroSPrime_succ, rudinShapiroSPrime_succ, ihS,
        show 2 * m + 1 + 1 = 2 * m + 2 by omega, show 2 * m + 2 + 1 = 2 * m + 3 by omega,
        ha_ev, ha_od, hpow, rudinShapiroSPrime_succ, rudinShapiroTPrime_succ]; ring
    · rw [rudinShapiroTPrime_succ, rudinShapiroTPrime_succ, ihT,
        show 2 * m + 1 + 1 = 2 * m + 2 by omega, show 2 * m + 2 + 1 = 2 * m + 3 by omega,
        hp2, hp3, ha_ev, ha_od, hpow, rudinShapiroSPrime_succ, rudinShapiroTPrime_succ]; ring

/-- Odd-index recurrence $s'(2n + 1) = s'(n) - t'(n) + 2$ for $n \ge 0$. -/
theorem rudinShapiroSPrime_two_mul_add_one (n : ℕ) :
    rudinShapiroSPrime (2 * n + 1) = rudinShapiroSPrime n - rudinShapiroTPrime n + 2 :=
  (rudinShapiroSPrime_and_TPrime_odd n).1

/-- Odd-index recurrence $t'(2n + 1) = -t'(n) - s'(n) + 2$ for $n \ge 0$. -/
theorem rudinShapiroTPrime_two_mul_add_one (n : ℕ) :
    rudinShapiroTPrime (2 * n + 1) = -rudinShapiroTPrime n - rudinShapiroSPrime n + 2 :=
  (rudinShapiroSPrime_and_TPrime_odd n).2

/-- Even-index recurrence $s'(2n) = s'(n - 1) - t'(n) + 2$ for $n \ge 1$. -/
theorem rudinShapiroSPrime_two_mul {n : ℕ} (hn : 1 ≤ n) :
    rudinShapiroSPrime (2 * n) = rudinShapiroSPrime (n - 1) - rudinShapiroTPrime n + 2 := by
  have hodd := rudinShapiroSPrime_two_mul_add_one n
  rw [rudinShapiroSPrime_succ (2 * n), rudinShapiroPrimeSign_two_mul_add_one] at hodd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]; linarith [rudinShapiroSPrime_succ m]

/-- Even-index recurrence $t'(2n) = -t'(n) - s'(n - 1) + 2$ for $n \ge 1$. -/
theorem rudinShapiroTPrime_two_mul {n : ℕ} (hn : 1 ≤ n) :
    rudinShapiroTPrime (2 * n) = -rudinShapiroTPrime n - rudinShapiroSPrime (n - 1) + 2 := by
  have hodd := rudinShapiroTPrime_two_mul_add_one n
  rw [rudinShapiroTPrime_succ (2 * n), (odd_two_mul_add_one n).neg_one_pow,
    rudinShapiroPrimeSign_two_mul_add_one] at hodd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]; linarith [rudinShapiroSPrime_succ m]

/-- All-$n$ even-index recurrence $t'(2n) = -t'(n) - \sum_{i < n} a'(i) + 2$ valid for every
$n \in \mathbb{N}$ (matching $s'(-1) = 0$ at $n = 0$ and $s'(n - 1)$ for $n \ge 1$). -/
theorem rudinShapiroTPrime_two_mul_range (n : ℕ) :
    rudinShapiroTPrime (2 * n) =
      -rudinShapiroTPrime n - (∑ i ∈ Finset.range n, rudinShapiroPrimeSign i) + 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [rudinShapiroTPrime_two_mul (by omega), rudinShapiroSPrime_def, ← Nat.range_succ_eq_Iic,
      show n - 1 + 1 = n by omega]

/-- Base-$4$ sign recurrence $a'(4n) = (-1)^n a'(n)$ for $n \ge 1$. -/
theorem rudinShapiroPrimeSign_four_mul {n : ℕ} (hn : 1 ≤ n) :
    rudinShapiroPrimeSign (4 * n) = (-1 : ℤ) ^ n * rudinShapiroPrimeSign n := by
  rw [show 4 * n = 2 * (2 * n) by omega, rudinShapiroPrimeSign_two_mul (by omega),
    rudinShapiroPrimeSign_two_mul hn, (odd_two_mul_add_one n).neg_one_pow, pow_succ]; ring

/-- Base-$4$ sign recurrence $a'(4n + 1) = -(-1)^n a'(n)$ for $n \ge 1$. -/
theorem rudinShapiroPrimeSign_four_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    rudinShapiroPrimeSign (4 * n + 1) = -((-1 : ℤ) ^ n) * rudinShapiroPrimeSign n := by
  rw [show 4 * n + 1 = 2 * (2 * n) + 1 by omega, rudinShapiroPrimeSign_two_mul_add_one,
    rudinShapiroPrimeSign_two_mul hn, pow_succ]; ring

/-- Base-$4$ sign recurrence $a'(4n + 2) = a'(n)$ for $n \ge 0$. -/
@[simp] theorem rudinShapiroPrimeSign_four_mul_add_two (n : ℕ) :
    rudinShapiroPrimeSign (4 * n + 2) = rudinShapiroPrimeSign n := by
  rw [show 4 * n + 2 = 2 * (2 * n + 1) by omega, rudinShapiroPrimeSign_two_mul (by omega),
    rudinShapiroPrimeSign_two_mul_add_one, show 2 * n + 1 + 1 = 2 * (n + 1) by omega,
    (even_two_mul (n + 1)).neg_one_pow, one_mul]

/-- Base-$4$ sign recurrence $a'(4n + 3) = a'(n)$ for $n \ge 0$. -/
@[simp] theorem rudinShapiroPrimeSign_four_mul_add_three (n : ℕ) :
    rudinShapiroPrimeSign (4 * n + 3) = rudinShapiroPrimeSign n := by
  rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by omega, rudinShapiroPrimeSign_two_mul_add_one,
    rudinShapiroPrimeSign_two_mul_add_one]

/-- Base-$4$ recurrence $s'(4n + 3) = 2 s'(n) + 2$ for $n \ge 0$. -/
theorem rudinShapiroSPrime_four_mul_add_three (n : ℕ) :
    rudinShapiroSPrime (4 * n + 3) = 2 * rudinShapiroSPrime n + 2 := by
  rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by omega, rudinShapiroSPrime_two_mul_add_one,
    rudinShapiroSPrime_two_mul_add_one, rudinShapiroTPrime_two_mul_add_one]; ring

/-- Base-$4$ recurrence $s'(4n + 2) = 2 s'(n) - a'(n) + 2$ for $n \ge 0$. -/
theorem rudinShapiroSPrime_four_mul_add_two (n : ℕ) :
    rudinShapiroSPrime (4 * n + 2) = 2 * rudinShapiroSPrime n - rudinShapiroPrimeSign n + 2 := by
  have h3 := rudinShapiroSPrime_four_mul_add_three n
  rw [show 4 * n + 3 = (4 * n + 2) + 1 by omega, rudinShapiroSPrime_succ,
    show 4 * n + 2 + 1 = 4 * n + 3 by omega, rudinShapiroPrimeSign_four_mul_add_three] at h3
  linarith

/-- Base-$4$ recurrence $s'(4n + 1) = 2 s'(n) - 2 a'(n) + 2$ for $n \ge 0$. -/
theorem rudinShapiroSPrime_four_mul_add_one (n : ℕ) :
    rudinShapiroSPrime (4 * n + 1) =
      2 * rudinShapiroSPrime n - 2 * rudinShapiroPrimeSign n + 2 := by
  have h2 := rudinShapiroSPrime_four_mul_add_two n
  rw [show 4 * n + 2 = (4 * n + 1) + 1 by omega, rudinShapiroSPrime_succ,
    show 4 * n + 1 + 1 = 4 * n + 2 by omega, rudinShapiroPrimeSign_four_mul_add_two] at h2
  linarith

/-- Base-$4$ recurrence $s'(4n) = 2 s'(n) - (2 - (-1)^n) a'(n) + 2$ for $n \ge 1$. -/
theorem rudinShapiroSPrime_four_mul {n : ℕ} (hn : 1 ≤ n) :
    rudinShapiroSPrime (4 * n) =
      2 * rudinShapiroSPrime n - (2 - (-1 : ℤ) ^ n) * rudinShapiroPrimeSign n + 2 := by
  have h1 := rudinShapiroSPrime_four_mul_add_one n
  rw [rudinShapiroSPrime_succ (4 * n), rudinShapiroPrimeSign_four_mul_add_one hn] at h1; linarith

/-- Base-$4$ recurrence $t'(4n + 3) = 2 t'(n) - 2$ for $n \ge 0$. -/
theorem rudinShapiroTPrime_four_mul_add_three (n : ℕ) :
    rudinShapiroTPrime (4 * n + 3) = 2 * rudinShapiroTPrime n - 2 := by
  rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by omega, rudinShapiroTPrime_two_mul_add_one,
    rudinShapiroTPrime_two_mul_add_one, rudinShapiroSPrime_two_mul_add_one]; ring

/-- Base-$4$ recurrence $t'(4n + 2) = 2 t'(n) + a'(n) - 2$ for $n \ge 0$. -/
theorem rudinShapiroTPrime_four_mul_add_two (n : ℕ) :
    rudinShapiroTPrime (4 * n + 2) = 2 * rudinShapiroTPrime n + rudinShapiroPrimeSign n - 2 := by
  have h3 := rudinShapiroTPrime_four_mul_add_three n
  rw [show 4 * n + 3 = (4 * n + 2) + 1 by omega, rudinShapiroTPrime_succ,
    show 4 * n + 2 + 1 = 4 * n + 3 by omega, show (-1 : ℤ) ^ (4 * n + 3) = -1 by
      rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by omega, (odd_two_mul_add_one _).neg_one_pow],
    rudinShapiroPrimeSign_four_mul_add_three] at h3; linarith

/-- Base-$4$ recurrence $t'(4n + 1) = 2 t'(n) - 2$ for $n \ge 0$. -/
theorem rudinShapiroTPrime_four_mul_add_one (n : ℕ) :
    rudinShapiroTPrime (4 * n + 1) = 2 * rudinShapiroTPrime n - 2 := by
  have h2 := rudinShapiroTPrime_four_mul_add_two n
  rw [show 4 * n + 2 = (4 * n + 1) + 1 by omega, rudinShapiroTPrime_succ,
    show 4 * n + 1 + 1 = 4 * n + 2 by omega, show (-1 : ℤ) ^ (4 * n + 2) = 1 by
      rw [show 4 * n + 2 = 2 * (2 * n + 1) by omega, (even_two_mul _).neg_one_pow],
    rudinShapiroPrimeSign_four_mul_add_two] at h2; linarith

/-- Base-$4$ recurrence $t'(4n) = 2 t'(n) - (-1)^n a'(n) - 2$ for $n \ge 1$. -/
theorem rudinShapiroTPrime_four_mul {n : ℕ} (hn : 1 ≤ n) :
    rudinShapiroTPrime (4 * n) =
      2 * rudinShapiroTPrime n - (-1 : ℤ) ^ n * rudinShapiroPrimeSign n - 2 := by
  have h1 := rudinShapiroTPrime_four_mul_add_one n
  rw [rudinShapiroTPrime_succ (4 * n), show (-1 : ℤ) ^ (4 * n + 1) = -1 by
    rw [show 4 * n + 1 = 2 * (2 * n) + 1 by omega, (odd_two_mul_add_one _).neg_one_pow],
    rudinShapiroPrimeSign_four_mul_add_one hn] at h1; linarith

/-- Lower bound $s'(n) \ge 2$ for all $n \ge 1$. -/
theorem two_le_rudinShapiroSPrime_of_pos {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ rudinShapiroSPrime n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn4 | hn4
    · have hfast : ∀ m : Fin 4, 1 ≤ m.val → 2 ≤ sPrimeFast m.val := by decide
      rw [sPrime_eq_fast]; exact hfast ⟨n, hn4⟩ hn
    · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
      have hq1 : 1 ≤ q := by omega
      have hq : 2 ≤ rudinShapiroSPrime q := ih q (by omega) hq1
      have ha : -1 ≤ rudinShapiroPrimeSign q ∧ rudinShapiroPrimeSign q ≤ 1 := by
        rcases rudinShapiroPrimeSign_eq_one_or_neg_one q with h | h <;> omega
      have hp : -1 ≤ (-1 : ℤ) ^ q ∧ (-1 : ℤ) ^ q ≤ 1 := by
        rcases neg_one_pow_eq_or ℤ q with h | h <;> omega
      interval_cases r
      · rw [Nat.add_zero, rudinShapiroSPrime_four_mul hq1]; nlinarith
      · rw [rudinShapiroSPrime_four_mul_add_one]; omega
      · rw [rudinShapiroSPrime_four_mul_add_two]; omega
      · rw [rudinShapiroSPrime_four_mul_add_three]; omega

/-- Strict positivity $s'(n) \ge 1$ for every $n \in \mathbb{N}$. -/
theorem one_le_rudinShapiroSPrime (n : ℕ) : 1 ≤ rudinShapiroSPrime n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  exact le_trans (by decide) (two_le_rudinShapiroSPrime_of_pos (by omega))

/-- Global sharp upper bound $t'(n) \le 1$ for every $n \in \mathbb{N}$. -/
theorem rudinShapiroTPrime_le_one (n : ℕ) : rudinShapiroTPrime n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn4 | hn4
    · have hfast : ∀ m : Fin 4, tPrimeFast m.val ≤ 1 := by decide
      rw [tPrime_eq_fast]; exact hfast ⟨n, hn4⟩
    · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
      have hq1 : 1 ≤ q := by omega
      have hq : rudinShapiroTPrime q ≤ 1 := ih q (by omega)
      have ha : -1 ≤ rudinShapiroPrimeSign q ∧ rudinShapiroPrimeSign q ≤ 1 := by
        rcases rudinShapiroPrimeSign_eq_one_or_neg_one q with h | h <;> omega
      have hp : -1 ≤ (-1 : ℤ) ^ q * rudinShapiroPrimeSign q ∧
          (-1 : ℤ) ^ q * rudinShapiroPrimeSign q ≤ 1 := by
        rcases neg_one_pow_eq_or ℤ q with h | h <;> rw [h] <;> omega
      interval_cases r
      · rw [Nat.add_zero, rudinShapiroTPrime_four_mul hq1]; omega
      · rw [rudinShapiroTPrime_four_mul_add_one]; omega
      · rw [rudinShapiroTPrime_four_mul_add_two]; omega
      · rw [rudinShapiroTPrime_four_mul_add_three]; omega

private def rs4PrimeState (n : ℕ) : Bool × Bool × Fin 2 :=
  (decide (n ≠ 0), decide (rudinShapiroPrimeSign n = -1), Fin.ofNat 2 n)

private def rs4PrimeStep : (Bool × Bool × Fin 2) → Fin 4 → Bool × Bool × Fin 2
  | (false, _, _), d => (decide (d.val ≠ 0), false, Fin.ofNat 2 d.val)
  | (true, sgn, par), d =>
    let s' := match d.val with
      | 0 => if par = 1 then !sgn else sgn | 1 => if par = 0 then !sgn else sgn | _ => sgn
    (true, s', Fin.ofNat 2 d.val)

private lemma rs4PrimeStep_invariant (n : ℕ) (d : Fin 4) :
    rs4PrimeStep (rs4PrimeState n) d = rs4PrimeState (4 * n + d.val) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hfast : ∀ d : Fin 4, rs4PrimeStep (false, false, 0) d =
        (decide (d.val ≠ 0), decide (aPrimeFast d.val = -1), Fin.ofNat 2 d.val) := by decide
    rw [show rs4PrimeState 0 = (false, false, 0) by simp [rs4PrimeState], Nat.mul_zero,
      Nat.zero_add, rs4PrimeState, aPrime_eq_fast]; exact hfast d
  · have hn1 : 1 ≤ n := by omega
    rw [rs4PrimeState, decide_eq_true hn]
    refine Prod.ext (decide_eq_true (by omega)).symm (Prod.ext ?_ ?_)
    · fin_cases d <;> dsimp only [rs4PrimeStep, rs4PrimeState]
      · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · rw [show Fin.ofNat 2 (2 * m) = 0 from Fin.ext (by simp), Nat.add_zero,
            rudinShapiroPrimeSign_four_mul hn1, (even_two_mul m).neg_one_pow]
          rcases rudinShapiroPrimeSign_eq_one_or_neg_one (2 * m) with ha | ha <;> rw [ha] <;> decide
        · rw [show Fin.ofNat 2 (2 * m + 1) = 1 from Fin.ext (by simp [Fin.ofNat]),
            show 4 * (2 * m + 1) + 0 = 4 * (2 * m + 1) by omega,
            rudinShapiroPrimeSign_four_mul hn1, (odd_two_mul_add_one m).neg_one_pow]
          rcases rudinShapiroPrimeSign_eq_one_or_neg_one (2 * m + 1) with ha | ha <;>
            rw [ha] <;> decide
      · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · rw [show Fin.ofNat 2 (2 * m) = 0 from Fin.ext (by simp),
            rudinShapiroPrimeSign_four_mul_add_one hn1, (even_two_mul m).neg_one_pow]
          rcases rudinShapiroPrimeSign_eq_one_or_neg_one (2 * m) with ha | ha <;> rw [ha] <;> decide
        · rw [show Fin.ofNat 2 (2 * m + 1) = 1 from Fin.ext (by simp [Fin.ofNat]),
            rudinShapiroPrimeSign_four_mul_add_one hn1, (odd_two_mul_add_one m).neg_one_pow]
          rcases rudinShapiroPrimeSign_eq_one_or_neg_one (2 * m + 1) with ha | ha <;>
            rw [ha] <;> decide
      · rw [rudinShapiroPrimeSign_four_mul_add_two]; rfl
      · rw [rudinShapiroPrimeSign_four_mul_add_three]; rfl
    · apply Fin.ext; simp only [rs4PrimeStep, rs4PrimeState, Fin.val_ofNat]; omega

private def primeDiscEncode (δ : ℤ) (st : Bool × Bool × Fin 2) :
    Option (Fin 10 × Bool × Bool × Fin 2) :=
  if h : 0 ≤ δ + 4 ∧ δ + 4 < 10 then some (⟨(δ + 4).toNat, by omega⟩, st) else none

private def primeDiscDFA (initIdx : Fin 10) (shift : (Bool × Bool × Fin 2) → Fin 4 → ℤ) :
    DFA (Fin 4 × Fin 2) (Option (Fin 10 × Bool × Bool × Fin 2)) where
  step q d := match q with
    | none => none
    | some (k, st) =>
      primeDiscEncode (2 * ((k.val : ℤ) - 4) + shift st d.1 - (d.2.val : ℤ)) (rs4PrimeStep st d.1)
  start := some (initIdx, (false, false, 0))
  accept := {q | (match q with | some (k, _) => k == ⟨4, by decide⟩ | none => false) = true}

private lemma isSynchronized_of_primeShift (initIdx : Fin 10)
    (shift : (Bool × Bool × Fin 2) → Fin 4 → ℤ) (F : ℕ → ℤ)
    (hF_nn : ∀ n, 0 ≤ F n) (hF0 : (initIdx.val : ℤ) - 4 = F 0)
    (hrec : ∀ n (d₄ : Fin 4), F (4 * n + d₄.val) = 2 * F n + shift (rs4PrimeState n) d₄)
    (hbnd : ∀ st d₄, -5 ≤ shift st d₄ ∧ shift st d₄ ≤ 5) :
    IsSynchronized 4 2 (fun n ↦ (F n).toNat) := by
  refine IsSynchronized.of_dfa (primeDiscDFA initIdx shift) (isSynchronizedBy_iff.mpr fun w ↦ ?_)
  have heval : ∀ u : List (Fin 4 × Fin 2),
      (primeDiscDFA initIdx shift).eval u =
        primeDiscEncode (F (msdValue 4 (u.map Prod.fst)) - (msdValue 2 (u.map Prod.snd) : ℤ))
          (rs4PrimeState (msdValue 4 (u.map Prod.fst))) := fun u ↦ by
    induction u using List.reverseRecOn with
    | nil =>
      simp only [DFA.eval_nil, List.map_nil, msdValue_nil, Nat.cast_zero, sub_zero, primeDiscDFA,
        primeDiscEncode]
      rw [dite_eq_left_of_eq_true (eq_true (by omega : 0 ≤ F 0 + 4 ∧ F 0 + 4 < 10))]
      congr 2
      · apply Fin.ext; dsimp only; omega
      · simp [rs4PrimeState]
    | append_singleton xs d ih =>
      rw [DFA.eval_append_singleton, ih]
      set n := msdValue 4 (xs.map Prod.fst); set y := msdValue 2 (xs.map Prod.snd)
      set st := rs4PrimeState n; set δ := F n - (y : ℤ)
      have hsh := hbnd st d.1; have hd2 : d.2.val < 2 := d.2.isLt
      have hstep : (primeDiscDFA initIdx shift).step (primeDiscEncode δ st) d =
          primeDiscEncode (2 * δ + shift st d.1 - (d.2.val : ℤ)) (rs4PrimeStep st d.1) := by
        by_cases hδ : 0 ≤ δ + 4 ∧ δ + 4 < 10
        · rw [show primeDiscEncode δ st = some (⟨(δ + 4).toNat, by omega⟩, st) by
            simp [primeDiscEncode, hδ]]; dsimp only [primeDiscDFA]
          rw [show ((⟨(δ + 4).toNat, by omega⟩ : Fin 10).val : ℤ) - 4 = δ by
            have := Int.toNat_of_nonneg hδ.1; dsimp only; omega]
        · rw [show primeDiscEncode δ st = none by simp [primeDiscEncode, hδ]]
          dsimp only [primeDiscDFA]
          rw [primeDiscEncode, dite_eq_right_of_eq_false (eq_false (by omega))]
      rw [hstep, rs4PrimeStep_invariant n d.1, List.map_append, List.map_singleton, msdValue_snoc,
        mul_comm n 4, List.map_append, List.map_singleton, msdValue_snoc, mul_comm y 2, hrec]
      congr 1; push_cast; ring
  rw [DFA.mem_accepts, heval]
  set δ := F (msdValue 4 (w.map Prod.fst)) - (msdValue 2 (w.map Prod.snd) : ℤ)
  set st := rs4PrimeState (msdValue 4 (w.map Prod.fst))
  have hpos := hF_nn (msdValue 4 (w.map Prod.fst))
  by_cases h : 0 ≤ δ + 4 ∧ δ + 4 < 10
  · rw [show primeDiscEncode δ st = some (⟨(δ + 4).toNat, by omega⟩, st) by
      simp [primeDiscEncode, h]]
    change ((⟨(δ + 4).toNat, _⟩ : Fin 10) == ⟨4, _⟩) = true ↔ _
    rw [beq_iff_eq, Fin.ext_iff]; dsimp only; omega
  · rw [show primeDiscEncode δ st = none by simp [primeDiscEncode, h]]; change false = true ↔ _
    exact ⟨Bool.noConfusion, fun h0 ↦ False.elim (h ⟨by omega, by omega⟩)⟩

private def sPrimeShift (st : Bool × Bool × Fin 2) (d₄ : Fin 4) : ℤ :=
  if !st.1 then (d₄.val : ℤ) - 1 else let a : ℤ := if st.2.1 then -1 else 1
    match d₄.val with
    | 0 => -2 * a + (if st.2.2 = 1 then -a else a) + 2 | 1 => -2 * a + 2 | 2 => -a + 2 | _ => 2

private def oneSubTPrimeShift (st : Bool × Bool × Fin 2) (d₄ : Fin 4) : ℤ :=
  if !st.1 then (d₄.val % 2 : ℕ) else let a : ℤ := if st.2.1 then -1 else 1
    match d₄.val with | 0 => 1 + (if st.2.2 = 1 then -a else a) | 2 => 1 - a | _ => 1

private lemma sign_of_rs4PrimeState (n : ℕ) :
    (if (rs4PrimeState n).2.1 then (-1 : ℤ) else 1) = rudinShapiroPrimeSign n := by
  rcases rudinShapiroPrimeSign_eq_one_or_neg_one n with h | h <;> simp [rs4PrimeState, h]

private lemma parity_sign_prime_eq (n : ℕ) :
    (if (rs4PrimeState n).2.2 = 1 then -rudinShapiroPrimeSign n else rudinShapiroPrimeSign n) =
      (-1 : ℤ) ^ n * rudinShapiroPrimeSign n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show (rs4PrimeState (2 * m)).2.2 = 0 from Fin.ext (by simp [rs4PrimeState]),
      (even_two_mul m).neg_one_pow, one_mul]; rfl
  · rw [show (rs4PrimeState (2 * m + 1)).2.2 = 1 from
      Fin.ext (by simp only [rs4PrimeState, Fin.val_ofNat, Fin.val_one]; omega),
      (odd_two_mul_add_one m).neg_one_pow, neg_one_mul]; rfl

/-- The `00`-analogue Rudin–Shapiro summatory function $s'(n)$ is $(4, 2)$-synchronized. -/
theorem isSynchronized_rudinShapiroSPrime :
    IsSynchronized 4 2 (fun n ↦ (rudinShapiroSPrime n).toNat) := by
  refine isSynchronized_of_primeShift ⟨5, by decide⟩ sPrimeShift rudinShapiroSPrime
    (fun n ↦ le_trans (by decide) (one_le_rudinShapiroSPrime n)) (by simp) (fun n d₄ ↦ ?_) ?_
  · rcases eq_or_ne n 0 with rfl | hn
    · have h0 : ∀ d : Fin 4,
          sPrimeFast d.val = 2 * sPrimeFast 0 + sPrimeShift (false, false, 0) d := by decide
      simpa [sPrime_eq_fast, show rs4PrimeState 0 = (false, false, 0) by simp [rs4PrimeState]]
        using h0 d₄
    · have hn1 : 1 ≤ n := by omega
      have hst1 : (rs4PrimeState n).1 = true := by simp [rs4PrimeState, hn]
      fin_cases d₄ <;> [change rudinShapiroSPrime (4 * n + 0) = _;
        change rudinShapiroSPrime (4 * n + 1) = _; change rudinShapiroSPrime (4 * n + 2) = _;
        change rudinShapiroSPrime (4 * n + 3) = _]
      · rw [Nat.add_zero, rudinShapiroSPrime_four_mul hn1]
        simp only [sPrimeShift, hst1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          sign_of_rs4PrimeState, parity_sign_prime_eq]; ring
      · rw [rudinShapiroSPrime_four_mul_add_one]
        simp only [sPrimeShift, hst1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          sign_of_rs4PrimeState]; ring
      · rw [rudinShapiroSPrime_four_mul_add_two]
        simp only [sPrimeShift, hst1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          sign_of_rs4PrimeState]; ring
      · rw [rudinShapiroSPrime_four_mul_add_three]
        simp only [sPrimeShift, hst1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · rintro ⟨nz, sgn, par⟩ d₄; cases nz <;> cases sgn <;> fin_cases par <;> fin_cases d₄ <;> decide

/-- The shifted alternating summatory function $1 - t'(n)$ is $(4, 2)$-synchronized. -/
theorem isSynchronized_one_sub_rudinShapiroTPrime :
    IsSynchronized 4 2 (fun n ↦ (1 - rudinShapiroTPrime n).toNat) := by
  refine isSynchronized_of_primeShift ⟨4, by decide⟩ oneSubTPrimeShift
    (fun n ↦ 1 - rudinShapiroTPrime n) (fun n ↦ by linarith [rudinShapiroTPrime_le_one n])
    (by simp) (fun n d₄ ↦ ?_) ?_
  · rcases eq_or_ne n 0 with rfl | hn
    · have h0 : ∀ d : Fin 4,
          1 - tPrimeFast d.val = 2 * (1 - tPrimeFast 0) + oneSubTPrimeShift (false, false, 0) d :=
        by decide
      simpa [tPrime_eq_fast, show rs4PrimeState 0 = (false, false, 0) by simp [rs4PrimeState]]
        using h0 d₄
    · have hn1 : 1 ≤ n := by omega
      have hst1 : (rs4PrimeState n).1 = true := by simp [rs4PrimeState, hn]
      fin_cases d₄ <;> [change 1 - rudinShapiroTPrime (4 * n + 0) = _;
        change 1 - rudinShapiroTPrime (4 * n + 1) = _;
        change 1 - rudinShapiroTPrime (4 * n + 2) = _;
        change 1 - rudinShapiroTPrime (4 * n + 3) = _]
      · rw [Nat.add_zero, rudinShapiroTPrime_four_mul hn1]
        simp only [oneSubTPrimeShift, hst1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          sign_of_rs4PrimeState, parity_sign_prime_eq]; ring
      · rw [rudinShapiroTPrime_four_mul_add_one]
        simp only [oneSubTPrimeShift, hst1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; ring
      · rw [rudinShapiroTPrime_four_mul_add_two]
        simp only [oneSubTPrimeShift, hst1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          sign_of_rs4PrimeState]; ring
      · rw [rudinShapiroTPrime_four_mul_add_three]
        simp only [oneSubTPrimeShift, hst1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; ring
  · rintro ⟨nz, sgn, par⟩ d₄; cases nz <;> cases sgn <;> fin_cases par <;> fin_cases d₄ <;> decide

end Papers.arxiv_2302_00405
