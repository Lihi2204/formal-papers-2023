module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Du, Philip B. Zhang, "Enumerations of
   some pattern-avoiding Fishburn permutations", arXiv:2302.13767,
   https://arxiv.org/abs/2302.13767v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PellNumber
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Companion Pell Half-Sums and Appendix Summation Identities

This module formalizes the companion sequence `Q_n` (`pellQ`) and the Appendix Pell-number
summation identities from Yujie Du and Philip B. Zhang, *Enumerations of some pattern-avoiding
Fishburn permutations* (`arXiv:2302.13767`), staged in
`Fishburn.tex`. All declarations are proved under standard Lean
axioms.

## Main declarations

- **Companion sequence `Q_n`** (`pellQ`): `pellQ`, `pellQ_def`, `pellQ_zero`, `pellQ_succ`,
  `pellQ_eq_of_pos`, `two_mul_pellQ_succ`, `two_mul_pellQ_of_pos`, `pellQ_cast_rat_of_pos`,
  `pellQ_succ_eq_add`, `pellQ_add_two`, `pellQ_one`, `pellQ_two`, `pellQ_three`, `pellQ_four`,
  `pellQ_five`, `pellQ_pos`, `pellQ_mono`.
- **Partial and weighted sums**: `two_mul_sum_range_pell`, `lem_pn_sum`, `lem_pn_sum_rat`,
  `two_mul_sum_range_pellQ`, `cor_Qn_sum`, `cor_Qn_sum_rat`, `two_mul_sum_Icc_one_mul_pell_sub`,
  `lem_k_pn_sub_k`, `lem_k_pn_sub_k_rat`.
- **Section 4 Appendix identities**: `eq_q_add_kp`, `sum_two_pow_mul_pellQ`,
  `eq_pellQ_double_sum`, `pell_appendix_witnesses`.

## Source correspondence

Source file: `Fishburn.tex`:

- Companion definition `Q_n` (lines 1087 & 1341): `pellQ` through `pellQ_mono`.
- Appendix Lemma  / `\eqref{Pn-sum}` (lines 1325–1340):
  `two_mul_sum_range_pell`, `lem_pn_sum`, `lem_pn_sum_rat`.
- Appendix Corollary  (lines 1343–1348):
  `two_mul_sum_range_pellQ`, `cor_Qn_sum`, `cor_Qn_sum_rat`.
- Appendix Lemma  (lines 1362–1376):
  `two_mul_sum_Icc_one_mul_pell_sub`, `lem_k_pn_sub_k`, `lem_k_pn_sub_k_rat`.
- Appendix proof of `\eqref{q+kp}` (lines 1126 & 1379–1393): `eq_q_add_kp`.
- Appendix proof of `\eqref{eq:A}` (lines 1179 & 1419–1437):
  `sum_two_pow_mul_pellQ`, `eq_pellQ_double_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13767

private lemma sum_Icc_sub {M : Type*} [AddCommMonoid M] {a b n : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (f : ℕ → M) :
    ∑ k ∈ Finset.Icc a b, f (n - k) = ∑ i ∈ Finset.Icc (n - b) (n - a), f i := by
  refine Finset.sum_bij (fun k _ ↦ n - k)
    (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
    (fun k₁ hk₁ k₂ hk₂ _ ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
    (fun i hi ↦ ⟨n - i, by simp only [Finset.mem_Icc] at hi ⊢; omega,
      by simp only [Finset.mem_Icc] at hi; omega⟩)
    (fun _ _ ↦ rfl)

/-! ### Companion sequence `Q_n` (`pellQ`) -/

/-- The companion sequence `Q_n` associated with the Pell numbers `Nat.pell`, defined by
`Q_0 = 1` and `Q_{n + 1} = (P_{n + 1} + P_n + 1) / 2`. -/
def pellQ : ℕ → ℕ
  | 0 => 1
  | n + 1 => (Nat.pell (n + 1) + Nat.pell n + 1) / 2

/-- Unapplied definitional characterization of `pellQ`. -/
theorem pellQ_def :
    pellQ = fun n ↦ match n with
      | 0 => 1
      | m + 1 => (Nat.pell (m + 1) + Nat.pell m + 1) / 2 := by
  ext (_ | m) <;> rfl

/-- Base evaluation `pellQ 0 = 1`. -/
@[simp, grind =]
theorem pellQ_zero : pellQ 0 = 1 := by rfl

/-- Successor formula `pellQ (n + 1) = (Nat.pell (n + 1) + Nat.pell n + 1) / 2`. -/
theorem pellQ_succ (n : ℕ) : pellQ (n + 1) = (Nat.pell (n + 1) + Nat.pell n + 1) / 2 := by rfl

/-- Explicit half-sum formula `pellQ n = (Nat.pell n + Nat.pell (n - 1) + 1) / 2` for `1 ≤ n`. -/
theorem pellQ_eq_of_pos {n : ℕ} (hn : 1 ≤ n) :
    pellQ n = (Nat.pell n + Nat.pell (n - 1) + 1) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact pellQ_succ m

/-- Exact division-free identity `2 * pellQ (n + 1) = Nat.pell (n + 1) + Nat.pell n + 1`. -/
theorem two_mul_pellQ_succ (n : ℕ) :
    2 * pellQ (n + 1) = Nat.pell (n + 1) + Nat.pell n + 1 := by
  have hdvd : 2 ∣ Nat.pell (n + 1) + Nat.pell n + 1 := by
    simpa [Nat.add_sub_cancel] using Nat.two_dvd_pell_add_pell_pred_add_one (Nat.succ_pos n)
  rw [pellQ_succ, Nat.mul_div_cancel' hdvd]

/-- Exact division-free identity `2 * pellQ n = Nat.pell n + Nat.pell (n - 1) + 1` for `1 ≤ n`. -/
theorem two_mul_pellQ_of_pos {n : ℕ} (hn : 1 ≤ n) :
    2 * pellQ n = Nat.pell n + Nat.pell (n - 1) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact two_mul_pellQ_succ m

/-- Exact rational-division formula for `pellQ n` when `1 ≤ n`. -/
theorem pellQ_cast_rat_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (pellQ n : ℚ) = ((Nat.pell n : ℚ) + Nat.pell (n - 1) + 1) / 2 := by
  have h : (2 : ℚ) * (pellQ n : ℚ) = (Nat.pell n : ℚ) + (Nat.pell (n - 1) : ℚ) + 1 := by
    exact_mod_cast two_mul_pellQ_of_pos hn
  linarith

/-- First-difference recurrence `pellQ (n + 1) = pellQ n + Nat.pell n`. -/
theorem pellQ_succ_eq_add (n : ℕ) : pellQ (n + 1) = pellQ n + Nat.pell n := by
  apply Nat.eq_of_mul_eq_mul_left Nat.two_pos
  cases n with
  | zero => rw [two_mul_pellQ_succ, pellQ_zero, Nat.pell_zero, Nat.pell_one]
  | succ m =>
    rw [mul_add, two_mul_pellQ_succ, two_mul_pellQ_succ, Nat.pell_add_two]
    ring

/-- Inhomogeneous two-step recurrence `pellQ (n + 2) + 1 = 2 * pellQ (n + 1) + pellQ n`. -/
theorem pellQ_add_two (n : ℕ) :
    pellQ (n + 2) + 1 = 2 * pellQ (n + 1) + pellQ n := by
  apply Nat.eq_of_mul_eq_mul_left Nat.two_pos
  cases n with
  | zero =>
    rw [mul_add, mul_add, two_mul_pellQ_succ, two_mul_pellQ_succ, pellQ_zero,
      Nat.pell_zero, Nat.pell_one, Nat.pell_two]
  | succ m =>
    rw [mul_add, mul_add, two_mul_pellQ_succ, two_mul_pellQ_succ, two_mul_pellQ_succ,
      Nat.pell_add_two, Nat.pell_add_two]
    ring

/-- Concrete evaluation `pellQ 1 = 1`. -/
theorem pellQ_one : pellQ 1 = 1 := by simp [pellQ_succ]

/-- Concrete evaluation `pellQ 2 = 2`. -/
theorem pellQ_two : pellQ 2 = 2 := by simp [pellQ_succ]

/-- Concrete evaluation `pellQ 3 = 4`. -/
theorem pellQ_three : pellQ 3 = 4 := by simp [pellQ_succ]

/-- Concrete evaluation `pellQ 4 = 9`. -/
theorem pellQ_four : pellQ 4 = 9 := by simp [pellQ_succ]

/-- Concrete evaluation `pellQ 5 = 21`. -/
theorem pellQ_five : pellQ 5 = 21 := by simp [pellQ_succ]

/-- Every term `pellQ n` of the companion sequence is strictly positive. -/
theorem pellQ_pos (n : ℕ) : 0 < pellQ n := by
  cases n with
  | zero => simp
  | succ m => have := two_mul_pellQ_succ m; omega

/-- The companion sequence `pellQ` is monotone nondecreasing on `ℕ`. -/
@[gcongr, mono]
theorem pellQ_mono : Monotone pellQ := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [pellQ_succ_eq_add]
  exact Nat.le_add_right _ _

/-! ### Partial sums of Pell numbers -/

/-- Division-free partial-sum identity for Pell numbers:
`2 * ∑ i ∈ Finset.range (n + 1), Nat.pell i + 1 = Nat.pell (n + 1) + Nat.pell n`. -/
theorem two_mul_sum_range_pell (n : ℕ) :
    2 * ∑ i ∈ Finset.range (n + 1), Nat.pell i + 1 = Nat.pell (n + 1) + Nat.pell n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, Nat.pell_add_two]
    ring

/-- Closed-form partial sum of Pell numbers in `ℚ` for `1 ≤ n`:
`∑ i ∈ Finset.Icc 1 n, (Nat.pell i : ℚ) = ((Nat.pell (n + 1) : ℚ) + Nat.pell n - 1) / 2`. -/
theorem lem_pn_sum_rat {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, (Nat.pell i : ℚ) =
      ((Nat.pell (n + 1) : ℚ) + Nat.pell n - 1) / 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp), ih]
    have hp : (Nat.pell (m + 2) : ℚ) = 2 * (Nat.pell (m + 1) : ℚ) + Nat.pell m := by
      exact_mod_cast Nat.pell_add_two m
    linarith

/-- Closed-form partial sum of Pell numbers in `ℕ` for `1 ≤ n`:
`∑ i ∈ Finset.Icc 1 n, Nat.pell i = (Nat.pell (n + 1) + Nat.pell n - 1) / 2`. -/
theorem lem_pn_sum {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, Nat.pell i = (Nat.pell (n + 1) + Nat.pell n - 1) / 2 := by
  have hrat := lem_pn_sum_rat hn
  have hle : 1 ≤ Nat.pell (n + 1) + Nat.pell n := Nat.one_le_pell_add_pell_succ n
  have h2q :
      (2 : ℚ) * (∑ i ∈ Finset.Icc 1 n, Nat.pell i : ℕ) + 1 =
        (Nat.pell (n + 1) : ℚ) + Nat.pell n := by push_cast; linarith
  have h2 : 2 * ∑ i ∈ Finset.Icc 1 n, Nat.pell i + 1 = Nat.pell (n + 1) + Nat.pell n := by
    exact_mod_cast h2q
  omega

/-! ### Partial sums of companion terms -/

/-- Division-free partial-sum identity for the companion sequence `pellQ`:
`2 * ∑ i ∈ Finset.range (n + 1), pellQ i = Nat.pell (n + 1) + n + 1`. -/
theorem two_mul_sum_range_pellQ (n : ℕ) :
    2 * ∑ i ∈ Finset.range (n + 1), pellQ i = Nat.pell (n + 1) + n + 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, two_mul_pellQ_succ, Nat.pell_add_two]
    ring

/-- Closed-form partial sum of the companion sequence `pellQ` in `ℚ` for `1 ≤ n`:
`∑ i ∈ Finset.Icc 0 n, (pellQ i : ℚ) = ((Nat.pell (n + 1) : ℚ) + n + 1) / 2`. -/
theorem cor_Qn_sum_rat {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 0 n, (pellQ i : ℚ) = ((Nat.pell (n + 1) : ℚ) + n + 1) / 2 := by
  have hsplit : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), pellQ_zero, Nat.cast_one]
  have hcongr :
      2 * ∑ i ∈ Finset.Icc 1 n, (pellQ i : ℚ) =
        ∑ i ∈ Finset.Icc 1 n, ((Nat.pell i : ℚ) + Nat.pell (i - 1) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [pellQ_cast_rat_of_pos (Finset.mem_Icc.mp hi).1]; ring
  have hshift :
      ∑ i ∈ Finset.Icc 1 n, (Nat.pell (i - 1) : ℚ) =
        ((Nat.pell n : ℚ) + Nat.pell (n - 1) - 1) / 2 := by
    obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
    · simp
    · have h1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hbij :
          ∑ i ∈ Finset.Icc 2 n, (Nat.pell (i - 1) : ℚ) =
            ∑ j ∈ Finset.Icc 1 (n - 1), (Nat.pell j : ℚ) :=
        Finset.sum_bij (fun i _ ↦ i - 1)
          (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
          (fun i₁ hi₁ i₂ hi₂ _ ↦ by simp only [Finset.mem_Icc] at hi₁ hi₂; omega)
          (fun j hj ↦ ⟨j + 1, by simp only [Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
          (fun _ _ ↦ rfl)
      have hsub := lem_pn_sum_rat (by omega : 1 ≤ n - 1)
      rw [show n - 1 + 1 = n by omega] at hsub
      rw [h1, Finset.sum_insert (by simp), Nat.sub_self, Nat.pell_zero, Nat.cast_zero, zero_add,
        hbij, hsub]
  have hsum1 : ∑ _i ∈ Finset.Icc 1 n, (1 : ℚ) = (n : ℚ) := by
    simp [Nat.card_Icc, show n + 1 - 1 = n by omega]
  have hrec : (Nat.pell (n + 1) : ℚ) = 2 * (Nat.pell n : ℚ) + Nat.pell (n - 1) := by
    exact_mod_cast Nat.pell_add_one (by omega : n ≠ 0)
  have hpn := lem_pn_sum_rat hn
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hpn, hshift, hsum1] at hcongr
  linarith

/-- Closed-form partial sum of the companion sequence `pellQ` in `ℕ` for `1 ≤ n`:
`∑ i ∈ Finset.Icc 0 n, pellQ i = (Nat.pell (n + 1) + n + 1) / 2`. -/
theorem cor_Qn_sum {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 0 n, pellQ i = (Nat.pell (n + 1) + n + 1) / 2 := by
  have hrat := cor_Qn_sum_rat hn
  have h2q :
      (2 : ℚ) * (∑ i ∈ Finset.Icc 0 n, pellQ i : ℕ) = (Nat.pell (n + 1) : ℚ) + n + 1 := by
    push_cast; linarith
  have h2 : 2 * ∑ i ∈ Finset.Icc 0 n, pellQ i = Nat.pell (n + 1) + n + 1 := by
    exact_mod_cast h2q
  omega

/-! ### Weighted tail sums of Pell numbers -/

private lemma sum_Icc_one_mul_pell_sub_succ (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), k * Nat.pell (n + 1 - k) =
      (∑ k ∈ Finset.Icc 1 n, k * Nat.pell (n - k)) + ∑ i ∈ Finset.range (n + 1), Nat.pell i := by
  cases n with
  | zero => simp
  | succ m =>
    have hset : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hshift :
        ∑ k ∈ Finset.Icc 2 (m + 2), k * Nat.pell (m + 2 - k) =
          ∑ j ∈ Finset.Icc 1 (m + 1), (j + 1) * Nat.pell (m + 1 - j) :=
      Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun k₁ hk₁ k₂ hk₂ _ ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun j hj ↦ ⟨j + 1, by simp only [Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
        (fun k hk ↦ by
          simp only [Finset.mem_Icc] at hk
          rw [show k - 1 + 1 = k by omega, show m + 2 - k = m + 1 - (k - 1) by omega])
    have hrev :
        ∑ j ∈ Finset.Icc 1 (m + 1), Nat.pell (m + 1 - j) =
          ∑ i ∈ Finset.range (m + 1), Nat.pell i := by
      have hr : Finset.Icc 0 m = Finset.range (m + 1) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_range]; omega
      simpa [hr] using sum_Icc_sub (Nat.succ_pos m) le_rfl Nat.pell
    rw [hset, Finset.sum_insert (by simp), one_mul, show m + 2 - 1 = m + 1 by omega, hshift]
    simp only [add_mul, one_mul, Finset.sum_add_distrib]
    rw [hrev, Finset.sum_range_succ Nat.pell (m + 1)]
    ring

/-- Division-free weighted tail-sum identity for Pell numbers:
`2 * ∑ k ∈ Finset.Icc 1 n, k * Nat.pell (n - k) + n + 1 = Nat.pell (n + 1)`. -/
theorem two_mul_sum_Icc_one_mul_pell_sub (n : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 n, k * Nat.pell (n - k) + n + 1 = Nat.pell (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_one_mul_pell_sub_succ, mul_add, Nat.pell_add_two]
    have hsum := two_mul_sum_range_pell m
    omega

/-- Closed-form weighted tail sum of Pell numbers in `ℚ` for `1 ≤ n`:
`∑ k ∈ Finset.Icc 1 n, (k : ℚ) * (Nat.pell (n - k) : ℚ) =
  ((Nat.pell (n + 1) : ℚ) - n - 1) / 2`. -/
theorem lem_k_pn_sub_k_rat {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℚ) * (Nat.pell (n - k) : ℚ) =
      ((Nat.pell (n + 1) : ℚ) - n - 1) / 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp; norm_num
  | succ m hm ih =>
    have hstep :
        ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℚ) * (Nat.pell (m + 1 - k) : ℚ) =
          (∑ k ∈ Finset.Icc 1 m, (k : ℚ) * (Nat.pell (m - k) : ℚ)) +
            ∑ i ∈ Finset.Icc 1 m, (Nat.pell i : ℚ) := by
      have hnat :
          (∑ k ∈ Finset.Icc 1 (m + 1), k * Nat.pell (m + 1 - k) : ℚ) =
            (∑ k ∈ Finset.Icc 1 m, k * Nat.pell (m - k) : ℚ) +
              (∑ i ∈ Finset.range (m + 1), Nat.pell i : ℚ) := by
        exact_mod_cast sum_Icc_one_mul_pell_sub_succ m
      have hrange : insert 0 (Finset.Icc 1 m) = Finset.range (m + 1) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]; omega
      simpa [← hrange] using hnat
    have hpn := lem_pn_sum_rat hm
    have hrec : (Nat.pell (m + 2) : ℚ) = 2 * (Nat.pell (m + 1) : ℚ) + Nat.pell m := by
      exact_mod_cast Nat.pell_add_two m
    rw [hstep, ih, hpn]
    push_cast
    linarith

/-- Closed-form weighted tail sum of Pell numbers in `ℕ` for `1 ≤ n`:
`∑ k ∈ Finset.Icc 1 n, k * Nat.pell (n - k) = (Nat.pell (n + 1) - n - 1) / 2`. -/
theorem lem_k_pn_sub_k {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, k * Nat.pell (n - k) = (Nat.pell (n + 1) - n - 1) / 2 := by
  have hrat := lem_k_pn_sub_k_rat hn
  have hle : n + 1 ≤ Nat.pell (n + 1) := Nat.succ_le_pell_succ n
  have h2q :
      (2 : ℚ) * (∑ k ∈ Finset.Icc 1 n, k * Nat.pell (n - k) : ℕ) + n + 1 =
        (Nat.pell (n + 1) : ℚ) := by push_cast; linarith
  have h2 : 2 * ∑ k ∈ Finset.Icc 1 n, k * Nat.pell (n - k) + n + 1 = Nat.pell (n + 1) := by
    exact_mod_cast h2q
  omega

/-! ### Appendix proof of equality `\eqref{q+kp}` -/

/-- Summation identity combining weighted Pell numbers and companion terms for `2 ≤ n`:
`pellQ (n - 2) + ∑ k ∈ Finset.Icc 3 n, ((k - 2) * Nat.pell (n - k) + pellQ (n - k)) =
Nat.pell (n - 1)`. -/
theorem eq_q_add_kp {n : ℕ} (hn : 2 ≤ n) :
    pellQ (n - 2) + ∑ k ∈ Finset.Icc 3 n, ((k - 2) * Nat.pell (n - k) + pellQ (n - k)) =
      Nat.pell (n - 1) := by
  obtain rfl | hn3 : n = 2 ∨ 3 ≤ n := by omega
  · simp
  · suffices hq :
        ((pellQ (n - 2) +
            ∑ k ∈ Finset.Icc 3 n, ((k - 2) * Nat.pell (n - k) + pellQ (n - k)) : ℕ) : ℚ) =
          (Nat.pell (n - 1) : ℚ) by exact_mod_cast hq
    have hQ :
        (pellQ (n - 2) : ℚ) + ∑ k ∈ Finset.Icc 3 n, (pellQ (n - k) : ℚ) =
          ((Nat.pell (n - 1) : ℚ) + (n - 2 : ℕ) + 1) / 2 := by
      have hset : Finset.Icc 0 (n - 2) = insert (n - 2) (Finset.Icc 0 (n - 3)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hrev := sum_Icc_sub hn3 le_rfl (fun i ↦ (pellQ i : ℚ))
      rw [Nat.sub_self] at hrev
      have hcor := cor_Qn_sum_rat (by omega : 1 ≤ n - 2)
      rw [show n - 2 + 1 = n - 1 by omega, hset, Finset.sum_insert (by simp; omega)] at hcor
      rw [hrev, hcor]
    have hPsplit :
        ∑ k ∈ Finset.Icc 3 n, ((k - 2 : ℕ) : ℚ) * (Nat.pell (n - k) : ℚ) =
          (∑ k ∈ Finset.Icc 1 n, (k : ℚ) * (Nat.pell (n - k) : ℚ)) -
            (Nat.pell (n - 1) : ℚ) - 2 * (Nat.pell (n - 2) : ℚ) -
            2 * ∑ k ∈ Finset.Icc 3 n, (Nat.pell (n - k) : ℚ) := by
      have h12 : Finset.Icc 1 n = insert 1 (insert 2 (Finset.Icc 3 n)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hlin :
          ∑ k ∈ Finset.Icc 3 n, (k : ℚ) * (Nat.pell (n - k) : ℚ) =
            (∑ k ∈ Finset.Icc 3 n, ((k - 2 : ℕ) : ℚ) * (Nat.pell (n - k) : ℚ)) +
              2 * ∑ k ∈ Finset.Icc 3 n, (Nat.pell (n - k) : ℚ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Nat.cast_sub (le_trans (by decide) (Finset.mem_Icc.mp hk).1)]; ring
      rw [h12, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hlin]
      simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]; linarith
    have hPtail :
        2 * ∑ k ∈ Finset.Icc 3 n, (Nat.pell (n - k) : ℚ) =
          (Nat.pell (n - 2) : ℚ) + Nat.pell (n - 3) - 1 := by
      obtain rfl | hn4 : n = 3 ∨ 4 ≤ n := by omega
      · simp
      · have hset : Finset.Icc 3 n = insert n (Finset.Icc 3 (n - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hrev := sum_Icc_sub (by omega : 3 ≤ n - 1) (by omega : n - 1 ≤ n)
          (fun i ↦ (Nat.pell i : ℚ))
        rw [show n - (n - 1) = 1 by omega] at hrev
        have hpn := lem_pn_sum_rat (by omega : 1 ≤ n - 3)
        rw [show n - 3 + 1 = n - 2 by omega] at hpn
        rw [hset, Finset.sum_insert (by simp; omega), Nat.sub_self, Nat.pell_zero, Nat.cast_zero,
          zero_add, hrev, hpn]
        ring
    have hkpn := lem_k_pn_sub_k_rat (by omega : 1 ≤ n)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn3
    have hr0 : (Nat.pell (m + 2) : ℚ) = 2 * (Nat.pell (m + 1) : ℚ) + Nat.pell m := by
      exact_mod_cast Nat.pell_add_two m
    have hr1 : (Nat.pell (m + 3) : ℚ) = 2 * (Nat.pell (m + 2) : ℚ) + Nat.pell (m + 1) := by
      exact_mod_cast Nat.pell_add_two (m + 1)
    have hr2 : (Nat.pell (m + 4) : ℚ) = 2 * (Nat.pell (m + 3) : ℚ) + Nat.pell (m + 2) := by
      exact_mod_cast Nat.pell_add_two (m + 2)
    simp only [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega,
      show m + 3 - 3 = m by omega, show m + 3 + 1 = m + 4 by omega] at hQ hPsplit hPtail hkpn ⊢
    push_cast at hQ hkpn ⊢
    rw [Finset.sum_add_distrib]; linarith

/-! ### Appendix proof of equality `\eqref{eq:A}` -/

/-- Binary-weighted telescoping sum identity for the companion sequence `pellQ`:
`∑ l ∈ Finset.range m, 2 ^ (m - l) * pellQ l + pellQ m + pellQ (m + 1) + pellQ (m + 2) =
pellQ (m + 3)`. -/
theorem sum_two_pow_mul_pellQ (m : ℕ) :
    ∑ l ∈ Finset.range m, 2 ^ (m - l) * pellQ l +
      pellQ m + pellQ (m + 1) + pellQ (m + 2) = pellQ (m + 3) := by
  induction m with
  | zero => simp [pellQ_one, pellQ_two, pellQ_three]
  | succ m ih =>
    have hsum :
        ∑ l ∈ Finset.range (m + 1), 2 ^ (m + 1 - l) * pellQ l =
          2 * ∑ l ∈ Finset.range m, 2 ^ (m - l) * pellQ l + 2 * pellQ m := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one,
        two_mul (∑ l ∈ Finset.range m, _), ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlm : l < m := Finset.mem_range.mp hl
      rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ', two_mul, add_mul]
    have h1 := pellQ_add_two (m + 1)
    have h2 := pellQ_add_two (m + 2)
    rw [show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega] at h1
    rw [show m + 2 + 1 = m + 3 by omega, show m + 2 + 2 = m + 4 by omega] at h2
    rw [show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega,
      show m + 1 + 3 = m + 4 by omega]
    omega

private lemma sum_Icc_choose_sub_three {l : ℕ} (hl : 4 ≤ l) :
    ∑ k ∈ Finset.Icc 3 (l - 1), (l - 3).choose (l - k) = 2 ^ (l - 3) - 1 := by
  have hbij := sum_Icc_sub (by omega : 3 ≤ l - 1) (by omega : l - 1 ≤ l) (l - 3).choose
  rw [show l - (l - 1) = 1 by omega] at hbij
  have hset : insert 0 (Finset.Icc 1 (l - 3)) = Finset.range (l - 3 + 1) := by
    ext i; simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]; omega
  have htot := Nat.sum_range_choose (l - 3)
  rw [← hset, Finset.sum_insert (by simp), Nat.choose_zero_right] at htot
  omega

/-- Double binomial summation identity for the companion sequence `pellQ` when `2 ≤ n`. -/
theorem eq_pellQ_double_sum {n : ℕ} (hn : 2 ≤ n) :
    pellQ (n - 1) + pellQ (n - 2) +
      ∑ k ∈ Finset.Icc 3 n,
        (pellQ (n - k) + ∑ l ∈ Finset.Icc (k + 1) n, (l - 3).choose (l - k) * pellQ (n - l)) =
      pellQ n := by
  obtain rfl | rfl | hn4 : n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
  · simp [pellQ_one, pellQ_two]
  · simp [pellQ_one, pellQ_two, pellQ_three]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ n)
    rw [Finset.sum_add_distrib]
    have hswap :
        ∑ k ∈ Finset.Icc 3 (m + 3),
          ∑ l ∈ Finset.Icc (k + 1) (m + 3), (l - 3).choose (l - k) * pellQ (m + 3 - l) =
        ∑ l ∈ Finset.Icc 4 (m + 3),
          ∑ k ∈ Finset.Icc 3 (l - 1), (l - 3).choose (l - k) * pellQ (m + 3 - l) :=
      Finset.sum_comm' fun k l ↦ by simp only [Finset.mem_Icc]; omega
    have hbinom :
        ∑ l ∈ Finset.Icc 4 (m + 3),
          ∑ k ∈ Finset.Icc 3 (l - 1), (l - 3).choose (l - k) * pellQ (m + 3 - l) =
        ∑ j ∈ Finset.range m, (2 ^ (m - j) - 1) * pellQ j := by
      have h1 :
          ∑ l ∈ Finset.Icc 4 (m + 3),
            ∑ k ∈ Finset.Icc 3 (l - 1), (l - 3).choose (l - k) * pellQ (m + 3 - l) =
          ∑ l ∈ Finset.Icc 4 (m + 3), (2 ^ (m - (m + 3 - l)) - 1) * pellQ (m + 3 - l) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl4 := Finset.mem_Icc.mp hl
        rw [← Finset.sum_mul, sum_Icc_choose_sub_three hl4.1,
          show l - 3 = m - (m + 3 - l) by omega]
      have h2 := sum_Icc_sub (by omega : 4 ≤ m + 3) le_rfl
        (fun j ↦ (2 ^ (m - j) - 1) * pellQ j)
      have hr : Finset.Icc 0 (m + 3 - 4) = Finset.range m := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_range]; omega
      rw [h1, h2, Nat.sub_self, hr]
    have hQrev :
        ∑ k ∈ Finset.Icc 3 (m + 3), pellQ (m + 3 - k) =
          (∑ j ∈ Finset.range m, pellQ j) + pellQ m := by
      have hr : Finset.Icc 0 (m + 3 - 3) = Finset.range (m + 1) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_range]; omega
      rw [sum_Icc_sub (by omega : 3 ≤ m + 3) le_rfl pellQ, Nat.sub_self, hr,
        Finset.sum_range_succ]
    have hcomb :
        (∑ j ∈ Finset.range m, pellQ j) + ∑ j ∈ Finset.range m, (2 ^ (m - j) - 1) * pellQ j =
          ∑ j ∈ Finset.range m, 2 ^ (m - j) * pellQ j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : 1 ≤ 2 ^ (m - j) := Nat.one_le_two_pow
      calc
        pellQ j + (2 ^ (m - j) - 1) * pellQ j
          = (1 + (2 ^ (m - j) - 1)) * pellQ j := by ring
        _ = 2 ^ (m - j) * pellQ j := by rw [show 1 + (2 ^ (m - j) - 1) = 2 ^ (m - j) by omega]
    have htele := sum_two_pow_mul_pellQ m
    rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, hswap, hbinom, hQrev]
    omega

/-! ### Concrete evaluation witnesses at `n = 4, 5` -/

/-- Concrete evaluation checks at `n = 4` and `n = 5` witnessing the Pell and companion
summation identities on nontrivial values. -/
theorem pell_appendix_witnesses :
    pellQ 4 = 9 ∧ pellQ 5 = 21 ∧
    ∑ i ∈ Finset.Icc 1 4, Nat.pell i = 20 ∧
    ∑ i ∈ Finset.Icc 1 5, Nat.pell i = 49 ∧
    ∑ i ∈ Finset.Icc 0 4, pellQ i = 17 ∧
    ∑ i ∈ Finset.Icc 0 5, pellQ i = 38 ∧
    ∑ k ∈ Finset.Icc 1 4, k * Nat.pell (4 - k) = 12 ∧
    ∑ k ∈ Finset.Icc 1 5, k * Nat.pell (5 - k) = 32 ∧
    pellQ 2 + ∑ k ∈ Finset.Icc 3 4, ((k - 2) * Nat.pell (4 - k) + pellQ (4 - k)) = 5 ∧
    pellQ 3 + ∑ k ∈ Finset.Icc 3 5, ((k - 2) * Nat.pell (5 - k) + pellQ (5 - k)) = 12 ∧
    pellQ 3 + pellQ 2 +
      ∑ k ∈ Finset.Icc 3 4,
        (pellQ (4 - k) + ∑ l ∈ Finset.Icc (k + 1) 4, (l - 3).choose (l - k) * pellQ (4 - l)) =
      9 ∧
    pellQ 4 + pellQ 3 +
      ∑ k ∈ Finset.Icc 3 5,
        (pellQ (5 - k) + ∑ l ∈ Finset.Icc (k + 1) 5, (l - 3).choose (l - k) * pellQ (5 - l)) =
      21 := by
  refine ⟨pellQ_four, pellQ_five, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Nat.pell_four, Nat.pell_five] using lem_pn_sum (n := 4) (by decide)
  · simpa [Nat.pell_five, Nat.pell_six] using lem_pn_sum (n := 5) (by decide)
  · simpa [Nat.pell_five] using cor_Qn_sum (n := 4) (by decide)
  · simpa [Nat.pell_six] using cor_Qn_sum (n := 5) (by decide)
  · simpa [Nat.pell_five] using lem_k_pn_sub_k (n := 4) (by decide)
  · simpa [Nat.pell_six] using lem_k_pn_sub_k (n := 5) (by decide)
  · simpa [Nat.pell_three] using eq_q_add_kp (n := 4) (by decide)
  · simpa [Nat.pell_four] using eq_q_add_kp (n := 5) (by decide)
  · simpa [pellQ_four] using eq_pellQ_double_sum (n := 4) (by decide)
  · simpa [pellQ_five] using eq_pellQ_double_sum (n := 5) (by decide)

end Papers.arxiv_2302_13767
