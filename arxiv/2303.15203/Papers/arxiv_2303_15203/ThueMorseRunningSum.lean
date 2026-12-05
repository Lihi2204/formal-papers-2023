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

public import PaperLib.Combinatorics.Words.Morphic
public import PaperLib.Computability.AutomaticSequence.HigherPaperfolding
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import PaperLib.Computability.Automata.MyhillNerode
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2303_15203.Preliminaries

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Computability.AutomaticSequence.ReadingDirection
import TauCeti.Data.Nat.Digits

/-!
# Iterated Running Sums of the Thue–Morse Sequence

Formalizes Section 5.3 of Jeffrey Shallit and Anatoly Zavyalov, *Transduction of Automatic
Sequences and Applications* (`arXiv:2303.15203v1`), under standard Lean axioms:

- **Explicit automata `TSUM1` and `TSUM2`**: `8`-state `tsum1DFAO` and `16`-state `tsum2DFAO`
  computing `t_1` and `t_2` on all binary words (including leading zeros).
- **Binomial formula (`lem:tm_binom`)**:
  `t_m[k] ≡ ∑_{j=0}^k binom(m - 1 + k - j, k - j) * t[j] (mod 2)` (`m ≥ 1`).
- **Power-of-two formula (`lem:tm_pow2sum`) and `cor:tm_pow2sum_explicit`**:
  `t_{2^n}[k] ≡ t_1[⌊k / 2^n⌋] + (⌊k / 2^n⌋ + 1) * t[k mod 2^n] (mod 2)` and mod-`2^(n+2)` cases.
- **Morphism presentation (`lem:tm_sum_as_morphism`)**: `t_{2^n} = (g_n ∘ h^ω)(0)` via
  `applyCoding` and `WordMorphism` for `g_n(x) = h^n(x) 1^{2^n} h^n(x) 0^{2^n}`.
- **Minimal state count (`thm:tm_min_states`)**: Nerode congruence and quotient cardinality
  `2 ^ (n + 3)` for `tmPow2Lang n`, explicit `tmPow2DFAO n` (`card_state_tmPow2DFAO`), and
  `2 ^ (n + 3) ≤ Fintype.card σ` for every DFAO computing `t_{2^n}` on all binary words.
-/

@[expose] public section

namespace Papers.arxiv_2303_15203

open Computability Finset TauCeti

/-! ### 1. Modulo-2 bit representation, dyadic block laws, and `lem:tm_binom` -/

section BinomialFormula

/-- Embed a Boolean bit into `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def tmBit (b : Bool) : ZMod 2 := if b then 1 else 0
/-- Definitional unfolding of `tmBit`. -/
theorem tmBit_def (b : Bool) : tmBit b = if b then 1 else 0 := rfl
/-- `tmBit false = 0`. -/
@[simp, grind =] theorem tmBit_false : tmBit false = 0 := rfl
/-- `tmBit true = 1`. -/
@[simp, grind =] theorem tmBit_true : tmBit true = 1 := rfl
/-- Casting `b.toNat` into `ZMod 2` equals `tmBit b`. -/
@[simp, grind =] theorem natCast_toNat_eq_tmBit (b : Bool) : (b.toNat : ZMod 2) = tmBit b :=
  by cases b <;> rfl
/-- Negating a Boolean adds `1` in `ZMod 2`. -/
@[simp] theorem tmBit_not (b : Bool) : tmBit (!b) = tmBit b + 1 := by cases b <;> decide
/-- Boolean `xor` corresponds to addition in `ZMod 2`. -/
@[simp] theorem tmBit_xor (a b : Bool) : tmBit (xor a b) = tmBit a + tmBit b :=
  by cases a <;> cases b <;> decide
/-- `tmBit : Bool → ZMod 2` is injective. -/
theorem tmBit_injective : Function.Injective tmBit := fun a b h ↦ by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Evaluating `runSum2Transducer.transduce x` in `ZMod 2` yields the partial sum of `tmBit`. -/
theorem tmBit_runSum2Transducer_transduce (x : ℕ → Bool) (k : ℕ) :
    tmBit (runSum2Transducer.transduce x k) = ∑ i ∈ range (k + 1), tmBit (x i) := by
  rw [← natCast_toNat_eq_tmBit, transduce_runSum2Transducer_toNat, ZMod.natCast_mod,
    Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ natCast_toNat_eq_tmBit (x i)

/-- In `ZMod 2`, `iterRunSum2 (m + 1) x k` equals the partial sum of `iterRunSum2 m x`. -/
theorem tmBit_iterRunSum2_succ (m : ℕ) (x : ℕ → Bool) (k : ℕ) : tmBit (iterRunSum2 (m + 1) x k) =
    ∑ i ∈ range (k + 1), tmBit (iterRunSum2 m x i) := by
  rw [iterRunSum2_succ, tmBit_runSum2Transducer_transduce]

/-- In `ZMod 2`, `iterRunSum2 (m + 1) x` satisfies the Pascal-type recurrence. -/
theorem tmBit_iterRunSum2_succ_apply_succ (m : ℕ) (x : ℕ → Bool) (k : ℕ) :
    tmBit (iterRunSum2 (m + 1) x (k + 1)) =
      tmBit (iterRunSum2 (m + 1) x k) + tmBit (iterRunSum2 m x (k + 1)) := by
  rw [iterRunSum2_succ_apply_succ, tmBit_xor]

/-- General binomial representation of `iterRunSum2 m x` modulo `2` for any `m ≥ 1`. -/
theorem tmBit_iterRunSum2_eq_sum_choose (x : ℕ → Bool) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    tmBit (iterRunSum2 m x k) = ∑ j ∈ range (k + 1),
      ((Nat.choose (m - 1 + (k - j)) (k - j) : ℕ) : ZMod 2) * tmBit (x j) := by
  induction m, hm using Nat.le_induction generalizing k with
  | base =>
    rw [tmBit_iterRunSum2_succ 0 x k, iterRunSum2_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  | succ m hm ih =>
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [tmBit_iterRunSum2_succ_apply_succ, ihk, ih (k + 1), Finset.sum_range_succ (n := k + 1),
        Nat.sub_self, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, ← add_assoc,
        ← Finset.sum_add_distrib, Finset.sum_range_succ (n := k + 1), Nat.sub_self, Nat.add_zero,
        Nat.choose_zero_right, Nat.cast_one, one_mul]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + 1 - 1 + (k - j) = m + (k - j) by omega,
        show m - 1 + (k + 1 - j) = m + (k - j) by omega,
        show m + 1 - 1 + (k + 1 - j) = m + (k - j) + 1 by omega,
        show k + 1 - j = (k - j) + 1 by omega, Nat.choose_succ_succ, Nat.cast_add]; ring

/-- **Binomial formula (`lem:tm_binom`)**:
`t_m[k] ≡ ∑_{j=0}^k binom(m - 1 + k - j, k - j) * t[j] (mod 2)` for `m ≥ 1`. -/
theorem tmBit_iterRunSum2_thueMorse_eq_sum_choose {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    tmBit (iterRunSum2 m thueMorse k) = ∑ j ∈ range (k + 1),
      ((Nat.choose (m - 1 + (k - j)) (k - j) : ℕ) : ZMod 2) * tmBit (thueMorse j) :=
  tmBit_iterRunSum2_eq_sum_choose thueMorse hm k

/-- Dyadic block splitting of `TauCeti.thueMorse` (`r < 2^n`): `t[2^n q + r] = t[q] ⊕ t[r]`. -/
theorem thueMorse_two_pow_mul_add (n q r : ℕ) (hr : r < 2 ^ n) :
    thueMorse (2 ^ n * q + r) = xor (thueMorse q) (thueMorse r) := by
  induction n generalizing q r with
  | zero => obtain rfl : r = 0 := Nat.lt_one_iff.mp hr; simp
  | succ n ih =>
    have hr2 : r / 2 < 2 ^ n := by rw [pow_succ'] at hr; omega
    rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
    · have hr0 : r = 2 * (r / 2) := by omega
      rw [show 2 ^ (n + 1) * q + r = 2 * (2 ^ n * q + r / 2) by
        rw [pow_succ']; nth_rw 1 [hr0]; ring, thueMorse_two_mul, ih q (r / 2) hr2]
      conv_rhs => rw [hr0, thueMorse_two_mul]
    · have hr1 : r = 2 * (r / 2) + 1 := by omega
      rw [show 2 ^ (n + 1) * q + r = 2 * (2 ^ n * q + r / 2) + 1 by
        rw [pow_succ']; nth_rw 1 [hr1]; ring, thueMorse_two_mul_add_one, ih q (r / 2) hr2]
      conv_rhs => rw [hr1, thueMorse_two_mul_add_one]
      cases thueMorse q <;> cases thueMorse (r / 2) <;> rfl

/-- `ZMod 2` version of dyadic block splitting for `TauCeti.thueMorse`. -/
theorem tmBit_thueMorse_two_pow_mul_add (n q r : ℕ) (hr : r < 2 ^ n) :
    tmBit (thueMorse (2 ^ n * q + r)) = tmBit (thueMorse q) + tmBit (thueMorse r) :=
  by rw [thueMorse_two_pow_mul_add n q r hr, tmBit_xor]

/-- Sum of `tmBit (thueMorse i)` over `[0, 2 * m)` equals `(m : ZMod 2)`. -/
theorem sum_range_two_mul_tmBit_thueMorse (m : ℕ) :
    ∑ i ∈ range (2 * m), tmBit (thueMorse i) = (m : ZMod 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, Finset.sum_range_one,
      add_zero, thueMorse_two_mul, thueMorse_two_mul_add_one, tmBit_not,
      show tmBit (thueMorse m) + (tmBit (thueMorse m) + 1) = 1 by cases thueMorse m <;> decide,
      Nat.cast_succ]

/-- Explicit residue-mod-4 formulas for the first running sum `t_1` of Thue–Morse in `ZMod 2`. -/
theorem tmBit_iterRunSum2_one_four_mul_add (q : ℕ) :
    tmBit (iterRunSum2 1 thueMorse (4 * q)) = tmBit (thueMorse q) ∧
      tmBit (iterRunSum2 1 thueMorse (4 * q + 1)) = 1 ∧
      tmBit (iterRunSum2 1 thueMorse (4 * q + 2)) = tmBit (thueMorse q) ∧
      tmBit (iterRunSum2 1 thueMorse (4 * q + 3)) = 0 := by
  have h0 : tmBit (iterRunSum2 1 thueMorse (4 * q)) = tmBit (thueMorse q) := by
    rw [tmBit_iterRunSum2_succ, iterRunSum2_zero, Finset.sum_range_succ,
      show 4 * q = 2 * (2 * q) by ring, sum_range_two_mul_tmBit_thueMorse, Nat.cast_mul,
      Nat.cast_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add, thueMorse_two_mul,
      thueMorse_two_mul]
  have h1 : tmBit (iterRunSum2 1 thueMorse (4 * q + 1)) = 1 := by
    rw [tmBit_iterRunSum2_succ_apply_succ, iterRunSum2_zero, h0,
      show 4 * q + 1 = 2 * (2 * q) + 1 by ring, thueMorse_two_mul_add_one, thueMorse_two_mul,
      tmBit_not]; cases thueMorse q <;> decide
  have h2 : tmBit (iterRunSum2 1 thueMorse (4 * q + 2)) = tmBit (thueMorse q) := by
    rw [tmBit_iterRunSum2_succ_apply_succ, iterRunSum2_zero, h1,
      show 4 * q + 2 = 2 * (2 * q + 1) by ring, thueMorse_two_mul, thueMorse_two_mul_add_one,
      tmBit_not]; cases thueMorse q <;> decide
  have h3 : tmBit (iterRunSum2 1 thueMorse (4 * q + 3)) = 0 := by
    rw [tmBit_iterRunSum2_succ_apply_succ, iterRunSum2_zero, h2,
      show 4 * q + 3 = 2 * (2 * q + 1) + 1 by ring, thueMorse_two_mul_add_one,
      thueMorse_two_mul_add_one, Bool.not_not]; cases thueMorse q <;> decide
  exact ⟨h0, h1, h2, h3⟩

end BinomialFormula

/-! ### 2. Lucas modulo-2 reduction, `lem:tm_pow2sum`, and `cor:tm_pow2sum_explicit` -/

section PowerOfTwoRunningSum

/-- **Lucas's theorem modulo `2` (`binom(2^n - 1 + d, d)`)**: odd iff `2 ^ n ∣ d`. -/
theorem choose_two_pow_pred_add_mod_two (n d : ℕ) :
    Nat.choose (2 ^ n - 1 + d) d % 2 = if 2 ^ n ∣ d then 1 else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)]
    rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
    · have hdvd : 2 ^ (n + 1) ∣ d ↔ 2 ^ n ∣ d / 2 := by
        rw [pow_succ']; conv_lhs => rw [show d = 2 * (d / 2) by omega]
        exact Nat.mul_dvd_mul_iff_left two_pos
      rw [show (2 ^ (n + 1) - 1 + d) % 2 = 1 by rw [pow_succ']; omega, hd0,
        show (2 ^ (n + 1) - 1 + d) / 2 = 2 ^ n - 1 + d / 2 by rw [pow_succ']; omega,
        Nat.choose_zero_right, one_mul, ih (d / 2)]; simp only [hdvd]
    · have hndvd : ¬ 2 ^ (n + 1) ∣ d := fun h ↦ by
        have h2 : 2 ∣ d := (pow_dvd_pow 2 (Nat.succ_pos n)).trans h; omega
      rw [show (2 ^ (n + 1) - 1 + d) % 2 = 0 by rw [pow_succ']; omega, hd1,
        Nat.choose_zero_succ, zero_mul, Nat.zero_mod, ite_eq_right_iff.mpr fun h ↦ absurd h hndvd]

private lemma natCast_choose_two_pow_pred_add (n d : ℕ) :
    ((Nat.choose (2 ^ n - 1 + d) d : ℕ) : ZMod 2) = if 2 ^ n ∣ d then 1 else 0 :=
  by rw [← ZMod.natCast_mod, choose_two_pow_pred_add_mod_two]; split_ifs <;> rfl

/-- **Power-of-two formula (`lem:tm_pow2sum`)**:
`t_{2^n}[k] ≡ t_1[⌊k / 2^n⌋] + (⌊k / 2^n⌋ + 1) * t[k mod 2^n] (mod 2)`. -/
theorem tmBit_iterRunSum2_two_pow_thueMorse (n k : ℕ) :
    tmBit (iterRunSum2 (2 ^ n) thueMorse k) = tmBit (iterRunSum2 1 thueMorse (k / 2 ^ n)) +
      ((k / 2 ^ n + 1 : ℕ) : ZMod 2) * tmBit (thueMorse (k % 2 ^ n)) := by
  have hpowpos : 0 < 2 ^ n := pow_pos two_pos n
  have href : ∑ j ∈ range (k + 1),
        ((Nat.choose (2 ^ n - 1 + (k - j)) (k - j) : ℕ) : ZMod 2) * tmBit (thueMorse j) =
      ∑ d ∈ range (k + 1), if 2 ^ n ∣ d then tmBit (thueMorse (k - d)) else 0 := by
    rw [Finset.sum_congr rfl fun j hj ↦ show
      ((Nat.choose (2 ^ n - 1 + (k - j)) (k - j) : ℕ) : ZMod 2) * tmBit (thueMorse j) =
        if 2 ^ n ∣ k - j then tmBit (thueMorse (k - (k - j))) else 0 by
      rw [natCast_choose_two_pow_pred_add,
        Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; split_ifs <;> simp]
    exact Finset.sum_range_reflect
      (fun d ↦ if 2 ^ n ∣ d then tmBit (thueMorse (k - d)) else 0) (k + 1)
  have hbij : ∑ d ∈ (range (k + 1)).filter (2 ^ n ∣ ·), tmBit (thueMorse (k - d)) =
      ∑ i ∈ range (k / 2 ^ n + 1), tmBit (thueMorse (k - i * 2 ^ n)) := by
    symm; refine Finset.sum_nbij (fun i ↦ i * 2 ^ n) ?_
      (fun _ _ _ _ h ↦ Nat.mul_right_cancel hpowpos h) ?_ fun _ _ ↦ rfl
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.mul_le_mul_right (2 ^ n) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans
          (Nat.div_mul_le_self k (2 ^ n)))), dvd_mul_left _ _⟩
    · intro d hd; rcases Finset.mem_filter.mp hd with ⟨hdr, i, rfl⟩
      have hlt : i * 2 ^ n < k + 1 := by rw [mul_comm]; exact Finset.mem_range.mp hdr
      exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_div_iff_mul_le hpowpos).mpr (Nat.lt_succ_iff.mp hlt))), mul_comm i (2 ^ n)⟩
  have hsplit : ∑ i ∈ range (k / 2 ^ n + 1), tmBit (thueMorse (k - i * 2 ^ n)) =
      ∑ i ∈ range (k / 2 ^ n + 1),
        (tmBit (thueMorse (k / 2 ^ n - i)) + tmBit (thueMorse (k % 2 ^ n))) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hk_eq : k - i * 2 ^ n = 2 ^ n * (k / 2 ^ n - i) + k % 2 ^ n := by
      have := Nat.div_add_mod k (2 ^ n)
      have := Nat.mul_le_mul_left (2 ^ n) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      rw [Nat.mul_sub_left_distrib, mul_comm i (2 ^ n)]; omega
    rw [hk_eq, tmBit_thueMorse_two_pow_mul_add n _ _ (Nat.mod_lt k hpowpos)]
  have hrefl := Finset.sum_range_reflect (fun i ↦ tmBit (thueMorse i)) (k / 2 ^ n + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  have hsum1 : ∑ i ∈ range (k / 2 ^ n + 1), tmBit (thueMorse i) =
      tmBit (iterRunSum2 1 thueMorse (k / 2 ^ n)) := by
    rw [tmBit_iterRunSum2_succ 0 thueMorse, iterRunSum2_zero]
  rw [tmBit_iterRunSum2_thueMorse_eq_sum_choose (Nat.one_le_two_pow) k, href,
    ← Finset.sum_filter, hbij, hsplit, Finset.sum_add_distrib, hrefl, hsum1, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

private lemma natCast_four_mul_add_zmod2 (q r : ℕ) : ((4 * q + r : ℕ) : ZMod 2) = (r : ZMod 2) :=
  by rw [Nat.cast_add, show 4 * q = 2 * (2 * q) by ring, Nat.cast_mul, Nat.cast_ofNat,
       show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]

/-- **Explicit modulo-`2^(n+2)` evaluation (`cor:tm_pow2sum_explicit`)** in `ZMod 2`. -/
theorem tmBit_iterRunSum2_two_pow_thueMorse_explicit (n k : ℕ) :
    let q := k / 2 ^ (n + 2); let r := k % 2 ^ (n + 2)
    (r < 2 ^ n →
      tmBit (iterRunSum2 (2 ^ n) thueMorse k) = tmBit (thueMorse q) + tmBit (thueMorse r)) ∧
    (2 ^ n ≤ r → r < 2 * 2 ^ n → tmBit (iterRunSum2 (2 ^ n) thueMorse k) = 1) ∧
    (2 * 2 ^ n ≤ r → r < 3 * 2 ^ n → tmBit (iterRunSum2 (2 ^ n) thueMorse k) =
      tmBit (thueMorse q) + tmBit (thueMorse (r - 2 * 2 ^ n))) ∧
    (3 * 2 ^ n ≤ r → tmBit (iterRunSum2 (2 ^ n) thueMorse k) = 0) := by
  intro q r; have hpowpos : 0 < 2 ^ n := pow_pos two_pos n
  have hpow4 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add, pow_two]; ring
  have hk_eq : k = 2 ^ n * (4 * q + r / 2 ^ n) + r % 2 ^ n := by
    have h1 := Nat.div_add_mod k (2 ^ (n + 2)); have h2 := Nat.div_add_mod r (2 ^ n)
    calc k = 2 ^ (n + 2) * q + r := h1.symm
      _ = (4 * 2 ^ n) * q + (2 ^ n * (r / 2 ^ n) + r % 2 ^ n) := by rw [hpow4, h2]
      _ = 2 ^ n * (4 * q + r / 2 ^ n) + r % 2 ^ n := by ring
  have hdiv_n : k / 2 ^ n = 4 * q + r / 2 ^ n := by
    conv_lhs => rw [hk_eq, Nat.mul_add_div hpowpos, Nat.div_eq_of_lt (Nat.mod_lt r hpowpos),
      add_zero]
  have hmod_n : k % 2 ^ n = r % 2 ^ n := by conv_lhs => rw [hk_eq, Nat.mul_add_mod, Nat.mod_mod]
  have hrlt : r < 4 * 2 ^ n := by rw [← hpow4]; exact Nat.mod_lt k (by positivity)
  have h1 := tmBit_iterRunSum2_one_four_mul_add q
  have hbase := tmBit_iterRunSum2_two_pow_thueMorse n k; rw [hdiv_n, hmod_n] at hbase
  refine ⟨fun hr1 ↦ ?_, fun hr1 hr2 ↦ ?_, fun hr2 hr3 ↦ ?_, fun hr3 ↦ ?_⟩
  · rw [hbase, Nat.div_eq_of_lt hr1, add_zero, Nat.mod_eq_of_lt hr1, h1.1,
      natCast_four_mul_add_zmod2, Nat.cast_one, one_mul]
  · have hq1 : r / 2 ^ n = 1 :=
      Nat.div_eq_of_lt_le (by simpa using hr1) (by simpa [two_mul] using hr2)
    rw [hbase, hq1, h1.2.1, add_assoc, natCast_four_mul_add_zmod2,
      show ((1 + 1 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, add_zero]
  · have hq2 : r / 2 ^ n = 2 :=
      Nat.div_eq_of_lt_le (by simpa using hr2) (by simpa [Nat.succ_mul] using hr3)
    have hrmod : r % 2 ^ n = r - 2 * 2 ^ n := by
      have := Nat.div_add_mod r (2 ^ n); rw [hq2] at this; omega
    rw [hbase, hq2, hrmod, h1.2.2.1, add_assoc, natCast_four_mul_add_zmod2,
      show ((2 + 1 : ℕ) : ZMod 2) = 1 from rfl, one_mul]
  · have hq3 : r / 2 ^ n = 3 :=
      Nat.div_eq_of_lt_le (by simpa using hr3) (by simpa [Nat.succ_mul] using hrlt)
    rw [hbase, hq3, h1.2.2.2, add_assoc, natCast_four_mul_add_zmod2,
      show ((3 + 1 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, add_zero]

/-- Boolean form of `cor:tm_pow2sum_explicit` on the four blocks modulo `2 ^ (n + 2)`. -/
theorem iterRunSum2_two_pow_thueMorse_explicit (n k : ℕ) :
    let q := k / 2 ^ (n + 2); let r := k % 2 ^ (n + 2)
    iterRunSum2 (2 ^ n) thueMorse k =
      if r < 2 ^ n then xor (thueMorse q) (thueMorse r)
      else if r < 2 * 2 ^ n then true
      else if r < 3 * 2 ^ n then xor (thueMorse q) (thueMorse (r - 2 * 2 ^ n)) else false := by
  intro q r; have hex := tmBit_iterRunSum2_two_pow_thueMorse_explicit n k
  apply tmBit_injective; split_ifs with h1 h2 h3
  · rw [hex.1 h1, tmBit_xor]
  · rw [hex.2.1 (not_lt.mp h1) h2, tmBit_true]
  · rw [hex.2.2.1 (not_lt.mp h2) h3, tmBit_xor]
  · rw [hex.2.2.2 (not_lt.mp h3), tmBit_false]

/-- Decomposed `(2^(n+2) * q + r)` form (`eqn:tm_pow2sum_explicit`). -/
theorem iterRunSum2_two_pow_thueMorse_mul_add (n q r : ℕ) (hr : r < 2 ^ (n + 2)) :
    iterRunSum2 (2 ^ n) thueMorse (2 ^ (n + 2) * q + r) =
      if r < 2 ^ n then xor (thueMorse q) (thueMorse r)
      else if r < 2 * 2 ^ n then true
      else if r < 3 * 2 ^ n then xor (thueMorse q) (thueMorse (r - 2 * 2 ^ n)) else false := by
  simpa [Nat.mul_add_div (pow_pos two_pos (n + 2)), Nat.div_eq_of_lt hr, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hr] using iterRunSum2_two_pow_thueMorse_explicit n (2 ^ (n + 2) * q + r)

end PowerOfTwoRunningSum

/-! ### 3. Morphism presentation (`lem:tm_sum_as_morphism`) -/

section MorphismPresentation

/-- `n`-th block power of `TauCeti.thueMorseMorphism` on `x` at `r < 2 ^ n`: `x ⊕ t[r]`. -/
theorem thueMorseMorphism_pow_block (n : ℕ) (x : Bool) (r : Fin (2 ^ n)) :
    (thueMorseMorphism.pow n).block x r = xor x (thueMorse r.1) := by
  induction n generalizing x with
  | zero =>
    rw [Nat.lt_one_iff.mp r.isLt, UniformMorphism.pow_zero_block, thueMorse_zero, Bool.xor_false]
  | succ n ih =>
    rw [UniformMorphism.pow_succ_block, ih]
    rcases Nat.mod_two_eq_zero_or_one r.1 with hmod | hmod
    · rw [show (⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩ : Fin 2) = 0 from Fin.ext hmod,
        thueMorseMorphism_block_zero]
      conv_rhs => rw [show r.1 = 2 * (r.1 / 2) by omega, thueMorse_two_mul]
    · rw [show (⟨r.1 % 2, Nat.mod_lt r.1 two_pos⟩ : Fin 2) = 1 from Fin.ext hmod,
        thueMorseMorphism_block_one]
      conv_rhs => rw [show r.1 = 2 * (r.1 / 2) + 1 by omega, thueMorse_two_mul_add_one]
      cases x <;> cases thueMorse (r.1 / 2) <;> rfl

/-- `WordMorphism` counterpart of `TauCeti.thueMorseMorphism` (`0 ↦ 01`, `1 ↦ 10`). -/
def thueMorseWordMorphism : WordMorphism Bool where mapLetter b := [b, !b]
/-- Definitional unfolding of `thueMorseWordMorphism`. -/
theorem thueMorseWordMorphism_def : thueMorseWordMorphism = ⟨fun b ↦ [b, !b]⟩ := rfl
/-- Expanding `w` under `thueMorseWordMorphism` equals `thueMorseMorphism.expandWord w`. -/
theorem expand_thueMorseWordMorphism_eq (w : List Bool) :
    thueMorseWordMorphism.expand w = thueMorseMorphism.expandWord w := by
  induction w with
  | nil => simp [WordMorphism.expand_nil, UniformMorphism.expandWord_nil]
  | cons a u ih =>
    rw [WordMorphism.expand_cons, UniformMorphism.expandWord_cons, ih]; congr 1
    rw [UniformMorphism.wordBlock_def]
    change [a, !a] = [thueMorseMorphism.block a 0, thueMorseMorphism.block a 1]
    rw [thueMorseMorphism_block_zero, thueMorseMorphism_block_one]
/-- `thueMorseWordMorphism.iterWord x n` equals `thueMorseMorphism.iterWord x n`. -/
theorem iterWord_thueMorseWordMorphism_eq (x : Bool) (n : ℕ) :
    thueMorseWordMorphism.iterWord x n = thueMorseMorphism.iterWord x n := by
  rw [WordMorphism.iterWord_def, WordMorphism.expand_pow, UniformMorphism.iterWord_def,
    show thueMorseWordMorphism.expand = thueMorseMorphism.expandWord from
      funext expand_thueMorseWordMorphism_eq]
/-- Length of `thueMorseWordMorphism.iterWord x n` is `2 ^ n`. -/
@[simp, grind =] theorem length_thueMorseWordMorphism_iterWord (x : Bool) (n : ℕ) :
    (thueMorseWordMorphism.iterWord x n).length = 2 ^ n := by
  rw [iterWord_thueMorseWordMorphism_eq, UniformMorphism.length_iterWord]

private lemma list_getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i]'h₁ = l₂[i]'h₂ := by subst h; rfl

/-- Entry `r` of `thueMorseWordMorphism.iterWord x n` is `xor x (thueMorse r)`. -/
theorem getElem_thueMorseWordMorphism_iterWord (x : Bool) (n : ℕ) {r : ℕ}
    (hr : r < (thueMorseWordMorphism.iterWord x n).length) :
    (thueMorseWordMorphism.iterWord x n)[r]'hr = xor x (thueMorse r) := by
  have heq : thueMorseWordMorphism.iterWord x n = (thueMorseMorphism.pow n).wordBlock x := by
    rw [iterWord_thueMorseWordMorphism_eq, UniformMorphism.wordBlock_pow]
  rw [list_getElem_of_eq heq hr (by simpa [heq] using hr), UniformMorphism.getElem_wordBlock,
    thueMorseMorphism_pow_block]
/-- `thueMorseWordMorphism` is prolongable at `false`. -/
theorem isProlongable_thueMorseWordMorphism : thueMorseWordMorphism.IsProlongable false := by
  rw [WordMorphism.isProlongable_iff]; refine ⟨⟨[true], rfl⟩, fun k ↦ ⟨k + 1, ?_⟩⟩
  rw [length_thueMorseWordMorphism_iterWord]
  exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right two_pos (Nat.le_succ k))
/-- Fixed point of `thueMorseWordMorphism` at `false` equals `TauCeti.thueMorse`. -/
theorem fixedPoint_thueMorseWordMorphism (k : ℕ) :
    thueMorseWordMorphism.fixedPoint isProlongable_thueMorseWordMorphism k = thueMorse k := by
  have hlt : k < (thueMorseWordMorphism.iterWord false (k + 1)).length := by
    rw [length_thueMorseWordMorphism_iterWord]
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right two_pos (Nat.le_succ k))
  rw [← WordMorphism.getElem_iterWord_eq_fixedPoint isProlongable_thueMorseWordMorphism (k + 1)
    hlt, getElem_thueMorseWordMorphism_iterWord, Bool.false_xor]

/-- `2^(n+2)`-coding `g_n(x) = h^n(x) ++ 1^{2^n} ++ h^n(x) ++ 0^{2^n}`
(`lem:tm_sum_as_morphism`). -/
def gCoding (n : ℕ) (x : Bool) (i : Fin (2 ^ (n + 2))) : Bool :=
  if h1 : (i : ℕ) < 2 ^ n then (thueMorseMorphism.pow n).block x ⟨i, h1⟩
  else if (i : ℕ) < 2 * 2 ^ n then true
  else if h3 : (i : ℕ) < 3 * 2 ^ n then
    (thueMorseMorphism.pow n).block x ⟨(i : ℕ) - 2 * 2 ^ n, by omega⟩
  else false
/-- Unfolded definition of `gCoding`. -/
theorem gCoding_def (n : ℕ) (x : Bool) (i : Fin (2 ^ (n + 2))) : gCoding n x i =
    if h1 : (i : ℕ) < 2 ^ n then (thueMorseMorphism.pow n).block x ⟨i, h1⟩
    else if (i : ℕ) < 2 * 2 ^ n then true
    else if h3 : (i : ℕ) < 3 * 2 ^ n then
      (thueMorseMorphism.pow n).block x ⟨(i : ℕ) - 2 * 2 ^ n, by omega⟩ else false := rfl
/-- Pointwise evaluation of `gCoding n x` in terms of `TauCeti.thueMorse`. -/
theorem gCoding_apply (n : ℕ) (x : Bool) (i : Fin (2 ^ (n + 2))) :
    gCoding n x i =
      if (i : ℕ) < 2 ^ n then xor x (thueMorse i)
      else if (i : ℕ) < 2 * 2 ^ n then true
      else if (i : ℕ) < 3 * 2 ^ n then xor x (thueMorse ((i : ℕ) - 2 * 2 ^ n)) else false := by
  rw [gCoding_def]; split_ifs with h1 h2 h3
  · exact thueMorseMorphism_pow_block n x ⟨i, h1⟩
  · rfl
  · exact thueMorseMorphism_pow_block n x ⟨(i : ℕ) - 2 * 2 ^ n, by omega⟩
  · rfl

/-- `WordMorphism` sending `x` to `h^n(x) ++ 1^{2^n} ++ h^n(x) ++ 0^{2^n}`. -/
def gWordMorphism (n : ℕ) : WordMorphism Bool where
  mapLetter x := thueMorseWordMorphism.iterWord x n ++ List.replicate (2 ^ n) true ++
    thueMorseWordMorphism.iterWord x n ++ List.replicate (2 ^ n) false
/-- Length of `(gWordMorphism n).mapLetter x` is `2 ^ (n + 2)`. -/
@[simp, grind =] theorem length_gWordMorphism_mapLetter (n : ℕ) (x : Bool) :
    ((gWordMorphism n).mapLetter x).length = 2 ^ (n + 2) := by
  simp only [gWordMorphism, List.length_append, length_thueMorseWordMorphism_iterWord,
    List.length_replicate, pow_add, pow_two]; ring

/-- Length-`2^(n+2)` block of `gCoding n x` equals `(gWordMorphism n).mapLetter x`. -/
theorem map_finRange_gCoding_eq_gWordMorphism (n : ℕ) (x : Bool) :
    (List.finRange (2 ^ (n + 2))).map (gCoding n x) = (gWordMorphism n).mapLetter x := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  rw [List.getElem_map, List.getElem_finRange, gCoding_apply]
  change (if i < 2 ^ n then xor x (thueMorse i) else if i < 2 * 2 ^ n then true
    else if i < 3 * 2 ^ n then xor x (thueMorse (i - 2 * 2 ^ n)) else false) =
      ((gWordMorphism n).mapLetter x)[i]'hi2
  let A := thueMorseWordMorphism.iterWord x n; let B := List.replicate (2 ^ n) true
  let C := thueMorseWordMorphism.iterWord x n; let D := List.replicate (2 ^ n) false
  have hlenA : A.length = 2 ^ n := length_thueMorseWordMorphism_iterWord x n
  have hlenB : B.length = 2 ^ n := List.length_replicate
  have hlenC : C.length = 2 ^ n := length_thueMorseWordMorphism_iterWord x n
  have hlenAB : (A ++ B).length = 2 * 2 ^ n := by
    simp only [List.length_append, hlenA, hlenB]; ring
  have hlenABC : ((A ++ B) ++ C).length = 3 * 2 ^ n := by
    simp only [List.length_append, hlenA, hlenB, hlenC]; ring
  have hmap : (gWordMorphism n).mapLetter x = ((A ++ B) ++ C) ++ D := rfl
  rw [list_getElem_of_eq hmap hi2 (hmap ▸ hi2)]
  by_cases h3 : i < 3 * 2 ^ n
  · rw [List.getElem_append_left (by rw [hlenABC]; exact h3)]
    by_cases h2 : i < 2 * 2 ^ n
    · rw [List.getElem_append_left (by rw [hlenAB]; exact h2)]
      by_cases h1 : i < 2 ^ n
      · rw [List.getElem_append_left (by rw [hlenA]; exact h1), ite_eq_left_iff.mpr (by omega),
          getElem_thueMorseWordMorphism_iterWord]
      · rw [List.getElem_append_right (by rw [hlenA]; exact not_lt.mp h1), List.getElem_replicate,
          ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    · rw [List.getElem_append_right (by rw [hlenAB]; exact not_lt.mp h2)]; simp only [hlenAB]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_left_iff.mpr (by omega), getElem_thueMorseWordMorphism_iterWord]
  · rw [List.getElem_append_right (by rw [hlenABC]; exact not_lt.mp h3), List.getElem_replicate,
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega)]

/-- **Morphism presentation (`lem:tm_sum_as_morphism`)**:
`applyCoding (gCoding n) thueMorse = t_{2^n}`. -/
theorem applyCoding_gCoding_thueMorse (n k : ℕ) :
    UniformMorphism.applyCoding (gCoding n) thueMorse k = iterRunSum2 (2 ^ n) thueMorse k := by
  rw [UniformMorphism.applyCoding_def, gCoding_apply, iterRunSum2_two_pow_thueMorse_explicit]
/-- Fixed-point form of `lem:tm_sum_as_morphism`: `t_{2^n} = (g_n ∘ h^ω)(0)`. -/
theorem applyCoding_gCoding_fixedPoint (n k : ℕ) :
    UniformMorphism.applyCoding (gCoding n) (thueMorseMorphism.fixedPoint false) k =
      iterRunSum2 (2 ^ n) thueMorse k := by
  rw [fixedPoint_thueMorseMorphism, applyCoding_gCoding_thueMorse]

private def gCodingMorph (n : ℕ) : UniformMorphism (2 ^ (n + 2)) Bool := ⟨gCoding n⟩
private lemma expand_gWordMorphism_eq_expandWord (n : ℕ) (w : List Bool) :
    (gWordMorphism n).expand w = (gCodingMorph n).expandWord w := by
  rw [WordMorphism.expand_def, UniformMorphism.expandWord_def]; congr 1; funext b
  rw [UniformMorphism.wordBlock_def, gCodingMorph, map_finRange_gCoding_eq_gWordMorphism]

/-- Finite-prefix expansion form of `lem:tm_sum_as_morphism` on `k < 2 ^ (m + n + 2)`. -/
theorem getElem_expand_gWordMorphism_thueMorse (n m k : ℕ) (hk : k < 2 ^ (m + n + 2)) :
    ((gWordMorphism n).expand (thueMorseWordMorphism.iterWord false m))[k]'(by
      rw [expand_gWordMorphism_eq_expandWord, UniformMorphism.length_expandWord,
        length_thueMorseWordMorphism_iterWord, mul_comm, ← pow_add,
        show m + (n + 2) = m + n + 2 by omega]; exact hk) =
      iterRunSum2 (2 ^ n) thueMorse k := by
  have hk' : k < ((gCodingMorph n).expandWord (thueMorseWordMorphism.iterWord false m)).length :=
    by rw [UniformMorphism.length_expandWord, length_thueMorseWordMorphism_iterWord, mul_comm,
        ← pow_add, show m + (n + 2) = m + n + 2 by omega]; exact hk
  rw [list_getElem_of_eq (expand_gWordMorphism_eq_expandWord n _) _ hk',
    UniformMorphism.getElem_expandWord _ _ _ hk', getElem_thueMorseWordMorphism_iterWord,
    Bool.false_xor, ← applyCoding_gCoding_thueMorse n k, UniformMorphism.applyCoding_def]; rfl

end MorphismPresentation

/-! ### 4. Binary words, `TSUM1`, `TSUM2`, and the general `2^(n+3)`-state DFAO -/

section AutomataAndExplicitTSUM

/-- Numerical value of a most-significant-digit-first binary word `w : List (Fin 2)`. -/
def wordToNat (w : List (Fin 2)) : ℕ := Nat.ofDigits 2 (w.map Fin.val).reverse
/-- Definitional unfolding of `wordToNat`. -/
theorem wordToNat_def (w : List (Fin 2)) :
    wordToNat w = Nat.ofDigits 2 (w.map Fin.val).reverse := rfl
/-- The empty word represents `0`. -/
@[simp, grind =] theorem wordToNat_nil : wordToNat [] = 0 := rfl
/-- Concatenating `u ++ v` shifts `wordToNat u` by `2 ^ v.length` and adds `wordToNat v`. -/
@[simp, grind =] theorem wordToNat_append (u v : List (Fin 2)) :
    wordToNat (u ++ v) = 2 ^ v.length * wordToNat u + wordToNat v := by
  simp [wordToNat_def, Nat.ofDigits_append, add_comm]
/-- Appending a single bit `d` on the right computes `2 * wordToNat u + d`. -/
theorem wordToNat_append_singleton (u : List (Fin 2)) (d : Fin 2) :
    wordToNat (u ++ [d]) = 2 * wordToNat u + d.1 := by
  simp [wordToNat_def, Nat.ofDigits_cons, add_comm]
/-- Any word `v : List (Fin 2)` satisfies `wordToNat v < 2 ^ v.length`. -/
theorem wordToNat_lt_two_pow (v : List (Fin 2)) : wordToNat v < 2 ^ v.length := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton u d ih =>
    rw [wordToNat_append_singleton, List.length_append, List.length_singleton, pow_succ']; omega
/-- Prepending a leading zero bit preserves `wordToNat`. -/
@[simp, grind =] theorem wordToNat_cons_zero (w : List (Fin 2)) :
    wordToNat (0 :: w) = wordToNat w := by
  rw [show (0 : Fin 2) :: w = [0] ++ w from rfl, wordToNat_append,
    show wordToNat [0] = 0 by decide, mul_zero, zero_add]
/-- Evaluating `wordToNat` on `List.replicate m 0` gives `0`. -/
@[simp, grind =] theorem wordToNat_replicate_zero (m : ℕ) : wordToNat (List.replicate m 0) = 0 :=
  by induction m with
     | zero => simp
     | succ m ih => rw [List.replicate_succ, wordToNat_cons_zero, ih]
/-- Prepending `m` leading zero bits preserves `wordToNat`. -/
theorem wordToNat_replicate_zero_append (m : ℕ) (w : List (Fin 2)) :
    wordToNat (List.replicate m 0 ++ w) = wordToNat w :=
  by rw [wordToNat_append, wordToNat_replicate_zero, mul_zero, zero_add]
/-- Appending `m` trailing zero bits multiplies `wordToNat u` by `2 ^ m`. -/
theorem wordToNat_append_replicate_zero (u : List (Fin 2)) (m : ℕ) :
    wordToNat (u ++ List.replicate m 0) = 2 ^ m * wordToNat u :=
  by rw [wordToNat_append, List.length_replicate, wordToNat_replicate_zero, add_zero]
/-- Evaluating `wordToNat` on `msdDigits 2 k` recovers `k`. -/
@[simp, grind =] theorem wordToNat_msdDigits (k : ℕ) : wordToNat (msdDigits 2 k) = k :=
  ofDigits_msdDigits_reverse (by decide) k

/-- State `(t[⌊wordToNat w / 2^(n+2)⌋], wordToNat w mod 2^(n+2))` classifying `w`. -/
def tmPow2StateOfWord (n : ℕ) (w : List (Fin 2)) : Bool × Fin (2 ^ (n + 2)) :=
  (thueMorse (wordToNat w / 2 ^ (n + 2)),
    ⟨wordToNat w % 2 ^ (n + 2), Nat.mod_lt _ (pow_pos two_pos (n + 2))⟩)
/-- Definitional unfolding of `tmPow2StateOfWord`. -/
theorem tmPow2StateOfWord_def (n : ℕ) (w : List (Fin 2)) : tmPow2StateOfWord n w =
    (thueMorse (wordToNat w / 2 ^ (n + 2)),
      ⟨wordToNat w % 2 ^ (n + 2), Nat.mod_lt _ (pow_pos two_pos (n + 2))⟩) := rfl

/-- Explicit `2 ^ (n + 3)`-state DFAO computing `t_{2^n}` on all binary words (msd-first). -/
def tmPow2DFAO (n : ℕ) : DFAO (Fin 2) (Bool × Fin (2 ^ (n + 2))) Bool where
  step s d := (xor s.1 (decide (2 ^ (n + 1) ≤ (s.2 : ℕ))),
    ⟨(2 * (s.2 : ℕ) + (d : ℕ)) % 2 ^ (n + 2), Nat.mod_lt _ (pow_pos two_pos (n + 2))⟩)
  start := (false, 0)
  output s := if (s.2 : ℕ) < 2 ^ n then xor s.1 (thueMorse (s.2 : ℕ))
    else if (s.2 : ℕ) < 2 * 2 ^ n then true
    else if (s.2 : ℕ) < 3 * 2 ^ n then xor s.1 (thueMorse ((s.2 : ℕ) - 2 * 2 ^ n)) else false
/-- Definitional unfolding of `tmPow2DFAO`. -/
theorem tmPow2DFAO_def (n : ℕ) : tmPow2DFAO n =
    { step := fun s d ↦ (xor s.1 (decide (2 ^ (n + 1) ≤ (s.2 : ℕ))),
        ⟨(2 * (s.2 : ℕ) + (d : ℕ)) % 2 ^ (n + 2), Nat.mod_lt _ (pow_pos two_pos (n + 2))⟩)
      start := (false, 0)
      output := fun s ↦ if (s.2 : ℕ) < 2 ^ n then xor s.1 (thueMorse (s.2 : ℕ))
        else if (s.2 : ℕ) < 2 * 2 ^ n then true
        else if (s.2 : ℕ) < 3 * 2 ^ n then xor s.1 (thueMorse ((s.2 : ℕ) - 2 * 2 ^ n))
        else false } := rfl

/-- State reached by `tmPow2DFAO n` on `w : List (Fin 2)` equals `tmPow2StateOfWord n w`. -/
theorem eval_tmPow2DFAO (n : ℕ) (w : List (Fin 2)) :
    (tmPow2DFAO n).eval w = tmPow2StateOfWord n w := by
  induction w using List.reverseRecOn with
  | nil => rw [DFAO.eval_nil, tmPow2StateOfWord_def]; ext <;> simp [tmPow2DFAO]
  | append_singleton u d ih =>
    rw [DFAO.eval_append_singleton, ih, tmPow2StateOfWord_def, tmPow2StateOfWord_def]
    set k := wordToNat u; set q := k / 2 ^ (n + 2); set r := k % 2 ^ (n + 2)
    have hpow2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; ring
    have hk_eq : k = 2 ^ (n + 2) * q + r := (Nat.div_add_mod k (2 ^ (n + 2))).symm
    have hshift : 2 * k + d.1 = 2 ^ (n + 2) * (2 * q) + (2 * r + d.1) := by
      conv_lhs => rw [hk_eq]
      ring
    have hq_next : wordToNat (u ++ [d]) / 2 ^ (n + 2) =
        2 * q + if 2 ^ (n + 1) ≤ r then 1 else 0 := by
      rw [wordToNat_append_singleton]; change (2 * k + d.1) / 2 ^ (n + 2) = _
      rw [hshift, Nat.mul_add_div (pow_pos two_pos (n + 2))]
      congr 1; split_ifs with h
      · exact Nat.div_eq_of_lt_le (by omega) (by omega)
      · exact Nat.div_eq_of_lt (by omega)
    ext
    · change xor (thueMorse q) (decide (2 ^ (n + 1) ≤ r)) =
        thueMorse (wordToNat (u ++ [d]) / 2 ^ (n + 2))
      rw [hq_next]; split_ifs with h <;> simp [h, thueMorse_two_mul, thueMorse_two_mul_add_one]
    · rw [wordToNat_append_singleton]; change (2 * r + d.1) % 2 ^ (n + 2) = (2 * k + d.1) % _
      rw [hshift, Nat.mul_add_mod]

/-- On every binary word `w` (including leading zeros), `tmPow2DFAO n` outputs `t_{2^n}[w]`. -/
theorem output_eval_tmPow2DFAO (n : ℕ) (w : List (Fin 2)) :
    (tmPow2DFAO n).output ((tmPow2DFAO n).eval w) = iterRunSum2 (2 ^ n) thueMorse (wordToNat w) :=
  by rw [eval_tmPow2DFAO, tmPow2StateOfWord_def]
     exact (iterRunSum2_two_pow_thueMorse_explicit n (wordToNat w)).symm
/-- `tmPow2DFAO n` computes `iterRunSum2 (2 ^ n) thueMorse` in msd-`2` mode. -/
theorem dfaoComputeMsd_tmPow2DFAO (n k : ℕ) : dfaoComputeMsd (tmPow2DFAO n) k =
    iterRunSum2 (2 ^ n) thueMorse k :=
  by rw [dfaoComputeMsd_apply, output_eval_tmPow2DFAO, wordToNat_msdDigits]
/-- The state space of `tmPow2DFAO n` has cardinality `2 ^ (n + 3)`. -/
theorem card_state_tmPow2DFAO (n : ℕ) :
    Fintype.card (Bool × Fin (2 ^ (n + 2))) = 2 ^ (n + 3) := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, mul_comm, ← pow_succ]
/-- For every `n : ℕ`, `iterRunSum2 (2 ^ n) thueMorse` is `2`-automatic. -/
theorem isAutomatic_iterRunSum2_two_pow (n : ℕ) : IsAutomatic 2 (iterRunSum2 (2 ^ n) thueMorse) :=
  (isAutomatic_iff_exists_dfao_output_eval_eq_ofDigits_reverse (k := 2) (d := 1) le_rfl
    le_rfl).mpr ⟨_, inferInstance, tmPow2DFAO n, output_eval_tmPow2DFAO n⟩

/-- Explicit `8`-state DFAO `TSUM1` from Figure `fig:TSUM1` computing `t_1`. -/
def tsum1DFAO : DFAO (Fin 2) (Fin 8) Bool where
  step q d := match q.1, d.1 with
    | 0, 0 => 0 | 0, _ => 1 | 1, 0 => 2 | 1, _ => 3 | 2, 0 => 4 | 2, _ => 5
    | 3, 0 => 6 | 3, _ => 7 | 4, 0 => 4 | 4, _ => 5 | 5, 0 => 6 | 5, _ => 7
    | 6, 0 => 0 | 6, _ => 1 | 7, 0 => 2 | 7, _ => 3 | _, _ => 0
  start := 0
  output q := match q.1 with
    | 0 => false | 1 => true | 2 => false | 3 => false
    | 4 => true  | 5 => true | 6 => true  | _ => false
/-- State isomorphism identifying `Fin 8` of `TSUM1` with `Bool × Fin (2 ^ (0 + 2))`. -/
def tsum1Equiv : Fin 8 ≃ Bool × Fin (2 ^ (0 + 2)) where
  toFun q := (decide (4 ≤ q.1), ⟨q.1 % 4, Nat.mod_lt _ (by decide)⟩)
  invFun p := ⟨(if p.1 then 4 else 0) + p.2.1, by have := p.2.isLt; cases p.1 <;> simp <;> omega⟩
  left_inv q := by ext; have := q.isLt; by_cases h : 4 ≤ q.1 <;> simp [h] <;> omega
  right_inv p := by rcases p with ⟨b, r⟩; cases b <;> fin_cases r <;> rfl
/-- Reindexing `tsum1DFAO` by `tsum1Equiv` yields `tmPow2DFAO 0`. -/
theorem reindex_tsum1DFAO : DFAO.reindex tsum1Equiv tsum1DFAO = tmPow2DFAO 0 := by
  refine DFAO.ext ?_ (by rw [DFAO.reindex_apply_start]; decide) ?_
  · funext ⟨b, r⟩ d
    rw [DFAO.reindex_apply_step]; cases b <;> fin_cases r <;> fin_cases d <;> decide
  · funext ⟨b, r⟩; rw [DFAO.reindex_apply_output]; cases b <;> fin_cases r <;>
      · simp only [tmPow2DFAO, pow_zero, mul_one, Nat.sub_self, thueMorse_zero]; decide
/-- `tsum1DFAO` computes `iterRunSum2 1 thueMorse` on all binary words. -/
theorem output_eval_tsum1DFAO (w : List (Fin 2)) :
    tsum1DFAO.output (tsum1DFAO.eval w) = iterRunSum2 1 thueMorse (wordToNat w) :=
  by rw [(tsum1DFAO.output_eval_reindex tsum1Equiv w).symm, reindex_tsum1DFAO,
       output_eval_tmPow2DFAO, pow_zero]
/-- `tsum1DFAO` computes `iterRunSum2 1 thueMorse` in msd-`2` mode. -/
theorem dfaoComputeMsd_tsum1DFAO (k : ℕ) :
    dfaoComputeMsd tsum1DFAO k = iterRunSum2 1 thueMorse k :=
  by rw [dfaoComputeMsd_apply, output_eval_tsum1DFAO, wordToNat_msdDigits]

/-- Explicit `16`-state DFAO `TSUM2` from Figure `fig:TSUM2` computing `t_2`. -/
def tsum2DFAO : DFAO (Fin 2) (Fin 16) Bool where
  step q d := match q.1, d.1 with
    | 0, 0 => 0   | 0, _ => 1   | 1, 0 => 2   | 1, _ => 3   | 2, 0 => 4   | 2, _ => 5
    | 3, 0 => 6   | 3, _ => 7   | 4, 0 => 8   | 4, _ => 9   | 5, 0 => 10  | 5, _ => 11
    | 6, 0 => 12  | 6, _ => 13  | 7, 0 => 14  | 7, _ => 15  | 8, 0 => 8   | 8, _ => 9
    | 9, 0 => 10  | 9, _ => 11  | 10, 0 => 12 | 10, _ => 13 | 11, 0 => 14 | 11, _ => 15
    | 12, 0 => 0  | 12, _ => 1  | 13, 0 => 2  | 13, _ => 3  | 14, 0 => 4  | 14, _ => 5
    | 15, 0 => 6  | 15, _ => 7  | _, _ => 0
  start := 0
  output q := match q.1 with
    | 0 => false | 1 => true  | 2 => true  | 3 => true  | 4 => false | 5 => true  | 6 => false
    | 7 => false | 8 => true  | 9 => false | 10 => true | 11 => true | 12 => true | 13 => false
    | 14 => false | _ => false
/-- State isomorphism identifying `Fin 16` of `TSUM2` with `Bool × Fin (2 ^ (1 + 2))`. -/
def tsum2Equiv : Fin 16 ≃ Bool × Fin (2 ^ (1 + 2)) where
  toFun q := (decide (8 ≤ q.1), ⟨q.1 % 8, Nat.mod_lt _ (by decide)⟩)
  invFun p := ⟨(if p.1 then 8 else 0) + p.2.1, by have := p.2.isLt; cases p.1 <;> simp <;> omega⟩
  left_inv q := by ext; have := q.isLt; by_cases h : 8 ≤ q.1 <;> simp [h] <;> omega
  right_inv p := by rcases p with ⟨b, r⟩; cases b <;> fin_cases r <;> rfl
/-- Reindexing `tsum2DFAO` by `tsum2Equiv` yields `tmPow2DFAO 1`. -/
theorem reindex_tsum2DFAO : DFAO.reindex tsum2Equiv tsum2DFAO = tmPow2DFAO 1 := by
  refine DFAO.ext ?_ (by rw [DFAO.reindex_apply_start]; decide) ?_
  · funext ⟨b, r⟩ d
    rw [DFAO.reindex_apply_step]; cases b <;> fin_cases r <;> fin_cases d <;> decide
  · funext ⟨b, r⟩; rw [DFAO.reindex_apply_output]; have h0 := thueMorse_zero
    have h1 := thueMorse_one
    cases b <;> fin_cases r <;> · simp only [tmPow2DFAO, pow_one, h0, h1]; decide
/-- `tsum2DFAO` computes `iterRunSum2 2 thueMorse` on all binary words. -/
theorem output_eval_tsum2DFAO (w : List (Fin 2)) :
    tsum2DFAO.output (tsum2DFAO.eval w) = iterRunSum2 2 thueMorse (wordToNat w) :=
  by rw [(tsum2DFAO.output_eval_reindex tsum2Equiv w).symm, reindex_tsum2DFAO,
       output_eval_tmPow2DFAO, pow_one]
/-- `tsum2DFAO` computes `iterRunSum2 2 thueMorse` in msd-`2` mode. -/
theorem dfaoComputeMsd_tsum2DFAO (k : ℕ) :
    dfaoComputeMsd tsum2DFAO k = iterRunSum2 2 thueMorse k :=
  by rw [dfaoComputeMsd_apply, output_eval_tsum2DFAO, wordToNat_msdDigits]

end AutomataAndExplicitTSUM

/-! ### 5. Myhill–Nerode characterization and minimal state count (`thm:tm_min_states`) -/

section MyhillNerodeMinimality

/-- Language `L_n = {0^* (k)_2 : t_{2^n}[k] = 1}` of binary words evaluating to `true` under
`iterRunSum2 (2 ^ n) thueMorse`. -/
def tmPow2Lang (n : ℕ) : Language (Fin 2) :=
  {w | iterRunSum2 (2 ^ n) thueMorse (wordToNat w) = true}
/-- Membership characterization of `tmPow2Lang n`. -/
@[simp, grind =] theorem mem_tmPow2Lang_iff (n : ℕ) (w : List (Fin 2)) :
    w ∈ tmPow2Lang n ↔ iterRunSum2 (2 ^ n) thueMorse (wordToNat w) = true := Iff.rfl
/-- `tmPow2DFAO n` turned into a `DFA` accepting `true` recognizes `tmPow2Lang n`. -/
theorem accepts_toDFA_tmPow2DFAO (n : ℕ) : ((tmPow2DFAO n).toDFA {true}).accepts = tmPow2Lang n :=
  by ext w; rw [DFAO.mem_accepts_toDFA, Set.mem_singleton_iff, output_eval_tmPow2DFAO,
       mem_tmPow2Lang_iff]
/-- Prepending arbitrary leading zeros preserves Nerode congruence for `tmPow2Lang n`. -/
theorem nerodeCongruence_replicate_zero_append (n m : ℕ) (w : List (Fin 2)) :
    (tmPow2Lang n).NerodeCongruence (List.replicate m 0 ++ w) w := by
  rw [Language.nerodeCongruence_iff_forall]; intro z
  rw [mem_tmPow2Lang_iff, mem_tmPow2Lang_iff, List.append_assoc, wordToNat_replicate_zero_append]
/-- Right-to-left Myhill–Nerode direction for `tmPow2Lang n`. -/
theorem nerodeCongruence_tmPow2Lang_of_state_eq {n : ℕ} {u v : List (Fin 2)}
    (h : tmPow2StateOfWord n u = tmPow2StateOfWord n v) :
    (tmPow2Lang n).NerodeCongruence u v := by
  rw [← accepts_toDFA_tmPow2DFAO n]
  refine Language.nerodeCongruence_accepts_of_eval_eq ((tmPow2DFAO n).toDFA {true}) ?_
  rw [DFAO.eval_toDFA, DFAO.eval_toDFA, eval_tmPow2DFAO, eval_tmPow2DFAO, h]

private lemma tmPow2StateOfWord_witness (n : ℕ) (b : Bool) (r : Fin (2 ^ (n + 2))) :
    tmPow2StateOfWord n (msdDigits 2 ((if b then 2 ^ (n + 2) else 0) + r.1)) = (b, r) := by
  rw [tmPow2StateOfWord_def, wordToNat_msdDigits]; ext
  · have hdiv : ((if b then 2 ^ (n + 2) else 0) + r.1) / 2 ^ (n + 2) = if b then 1 else 0 := by
      cases b <;> simp [Nat.div_eq_of_lt r.isLt]
    rw [hdiv]; cases b <;> simp
  · cases b <;> simp [Nat.mod_eq_of_lt r.isLt]

private def StateEquiv (n : ℕ) (s₁ s₂ : Bool × Fin (2 ^ (n + 2))) : Prop :=
  ∀ z : List (Fin 2), (tmPow2DFAO n).output ((tmPow2DFAO n).evalFrom s₁ z) =
    (tmPow2DFAO n).output ((tmPow2DFAO n).evalFrom s₂ z)

private lemma output_evalFrom_tmPow2DFAO (n : ℕ) (b : Bool) (r : Fin (2 ^ (n + 2)))
    (z : List (Fin 2)) : (tmPow2DFAO n).output ((tmPow2DFAO n).evalFrom (b, r) z) =
    iterRunSum2 (2 ^ n) thueMorse
      (2 ^ z.length * ((if b then 2 ^ (n + 2) else 0) + r.1) + wordToNat z) := by
  have hu : (tmPow2DFAO n).eval (msdDigits 2 ((if b then 2 ^ (n + 2) else 0) + r.1)) = (b, r) :=
    by rw [eval_tmPow2DFAO]; exact tmPow2StateOfWord_witness n b r
  rw [← hu, ← DFAO.eval_append, output_eval_tmPow2DFAO, wordToNat_append, wordToNat_msdDigits]

private lemma output_evalFrom_tmPow2DFAO_replicate_zeros (n : ℕ) (b : Bool)
    (r : Fin (2 ^ (n + 2))) :
    (tmPow2DFAO n).output ((tmPow2DFAO n).evalFrom (b, r) (List.replicate (n + 2) 0)) =
      xor b (thueMorse r.1) := by
  rw [output_evalFrom_tmPow2DFAO, List.length_replicate, wordToNat_replicate_zero, add_zero]
  have heval := iterRunSum2_two_pow_thueMorse_mul_add n ((if b then 2 ^ (n + 2) else 0) + r.1)
    0 (pow_pos two_pos (n + 2))
  rw [add_zero, ite_eq_left_iff.mpr fun h ↦ absurd (pow_pos two_pos n) h, thueMorse_zero,
    Bool.xor_false] at heval
  rw [heval]; cases b
  · simp
  · simp only [↓reduceIte, thueMorse_two_pow_add r.isLt]; cases thueMorse r.1 <;> rfl

private lemma mul_stateVal_decomp (n m j : ℕ) (hmj : m + j = n + 1) (b : Bool) (r : ℕ) :
    2 ^ m * ((if b then 2 ^ (n + 2) else 0) + r) =
      2 ^ (n + 2) * (2 ^ m * (if b then 1 else 0) + r / 2 ^ (j + 1)) +
        (2 ^ (n + 1) * ((r / 2 ^ j) % 2) + 2 ^ m * (r % 2 ^ j)) := by
  have hp1 : 2 ^ m * 2 ^ j = 2 ^ (n + 1) := by rw [← pow_add, hmj]
  have hp2 : 2 ^ m * 2 ^ (j + 1) = 2 ^ (n + 2) :=
    by rw [← pow_add, show m + (j + 1) = n + 2 by omega]
  have hr1 := (Nat.div_add_mod r (2 ^ (j + 1))).symm
  have hr2 : r % 2 ^ (j + 1) = r % 2 ^ j + 2 ^ j * ((r / 2 ^ j) % 2) :=
    by rw [pow_succ, Nat.mod_mul]
  rw [show (if b then 2 ^ (n + 2) else 0) = 2 ^ (n + 2) * (if b then 1 else 0) by
    cases b <;> simp]
  conv_lhs => rw [hr1, hr2]
  calc 2 ^ m * (2 ^ (n + 2) * (if b then 1 else 0) +
        (2 ^ (j + 1) * (r / 2 ^ (j + 1)) + (r % 2 ^ j + 2 ^ j * ((r / 2 ^ j) % 2))))
      = 2 ^ (n + 2) * (2 ^ m * (if b then 1 else 0)) + ((2 ^ m * 2 ^ (j + 1)) *
          (r / 2 ^ (j + 1)) + (2 ^ m * (r % 2 ^ j) + (2 ^ m * 2 ^ j) * ((r / 2 ^ j) % 2))) := by
        ring
    _ = 2 ^ (n + 2) * (2 ^ m * (if b then 1 else 0) + r / 2 ^ (j + 1)) +
          (2 ^ (n + 1) * ((r / 2 ^ j) % 2) + 2 ^ m * (r % 2 ^ j)) := by rw [hp2, hp1]; ring

private lemma output_evalFrom_tmPow2DFAO_rep_zero (n : ℕ) (b : Bool) (r : Fin (2 ^ (n + 2)))
    (m : ℕ) : (tmPow2DFAO n).output ((tmPow2DFAO n).evalFrom (b, r) (List.replicate m 0)) =
    iterRunSum2 (2 ^ n) thueMorse (2 ^ m * ((if b then 2 ^ (n + 2) else 0) + r.1)) :=
  by rw [output_evalFrom_tmPow2DFAO, List.length_replicate, wordToNat_replicate_zero, add_zero]

private lemma eq_of_stateEquiv_ordered {n : ℕ} (s₁ s₂ : Bool × Fin (2 ^ (n + 2)))
    (heq : StateEquiv n s₁ s₂) (hspec : ∃ j ≤ n + 1, s₁.2.1 % 2 ^ j = s₂.2.1 % 2 ^ j ∧
      (s₁.2.1 / 2 ^ j) % 2 = 0 ∧ (s₂.2.1 / 2 ^ j) % 2 = 1) : False := by
  rcases hspec with ⟨j, hjle, hmod, hb0, hb1⟩
  let m := n + 1 - j; let k₁ := (if s₁.1 then 2 ^ (n + 2) else 0) + s₁.2.1
  let k₂ := (if s₂.1 then 2 ^ (n + 2) else 0) + s₂.2.1; let a := 2 ^ m * (s₁.2.1 % 2 ^ j)
  have ha : a < 2 ^ (n + 1) := by
    rw [show 2 ^ (n + 1) = 2 ^ m * 2 ^ j by rw [← pow_add, show m + j = n + 1 by omega]]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (pow_pos two_pos j)) (by positivity)
  let q₁ := 2 ^ m * (if s₁.1 then 1 else 0) + s₁.2.1 / 2 ^ (j + 1)
  let q₂ := 2 ^ m * (if s₂.1 then 1 else 0) + s₂.2.1 / 2 ^ (j + 1)
  have hk₁ : 2 ^ m * k₁ = 2 ^ (n + 2) * q₁ + a := by
    simpa [k₁, q₁, a, hb0] using mul_stateVal_decomp n m j (by omega) s₁.1 s₁.2.1
  have hk₂ : 2 ^ m * k₂ = 2 ^ (n + 2) * q₂ + (2 ^ (n + 1) + a) := by
    simpa [k₂, q₂, a, hmod, hb1] using mul_stateVal_decomp n m j (by omega) s₂.1 s₂.2.1
  have hm0 := heq (List.replicate m 0)
  rw [output_evalFrom_tmPow2DFAO_rep_zero, output_evalFrom_tmPow2DFAO_rep_zero] at hm0
  have h2pow2 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add, pow_two]; ring
  have h2pow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
  change iterRunSum2 (2 ^ n) thueMorse (2 ^ m * k₁) =
    iterRunSum2 (2 ^ n) thueMorse (2 ^ m * k₂) at hm0
  rw [hk₁, hk₂, iterRunSum2_two_pow_thueMorse_mul_add n q₁ a (by omega),
    iterRunSum2_two_pow_thueMorse_mul_add n q₂ (2 ^ (n + 1) + a) (by omega)] at hm0
  by_cases ha_lt : a < 2 ^ n
  · rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
      show 2 ^ (n + 1) + a - 2 * 2 ^ n = a by omega] at hm0
    have hq_eq : thueMorse q₁ = thueMorse q₂ := by
      cases hq₁ : thueMorse q₁ <;> cases hq₂ : thueMorse q₂ <;> cases ha' : thueMorse a <;>
        simp [hq₁, hq₂, ha'] at hm0 ⊢
    have hm1 := heq (List.replicate (m + (n + 2)) 0)
    rw [output_evalFrom_tmPow2DFAO_rep_zero, output_evalFrom_tmPow2DFAO_rep_zero] at hm1
    change iterRunSum2 (2 ^ n) thueMorse (2 ^ (m + (n + 2)) * k₁) =
      iterRunSum2 (2 ^ n) thueMorse (2 ^ (m + (n + 2)) * k₂) at hm1
    have hmul0 (x) : 2 ^ (m + (n + 2)) * x = 2 ^ (n + 2) * (2 ^ m * x) + 0 := by
      rw [pow_add, add_zero]; ring
    rw [hmul0 k₁, hmul0 k₂,
      iterRunSum2_two_pow_thueMorse_mul_add n (2 ^ m * k₁) 0 (by positivity),
      iterRunSum2_two_pow_thueMorse_mul_add n (2 ^ m * k₂) 0 (by positivity),
      ite_eq_left_iff.mpr fun h ↦ absurd (pow_pos two_pos n) h, thueMorse_zero, Bool.xor_false,
      Bool.xor_false, hk₁, hk₂,
      show 2 ^ (n + 2) * q₁ + a = 2 ^ (n + 1) * (2 * q₁) + a by rw [h2pow2, h2pow1]; ring,
      show 2 ^ (n + 2) * q₂ + (2 ^ (n + 1) + a) = 2 ^ (n + 1) * (2 * q₂ + 1) + a by
        rw [h2pow2, h2pow1]; ring,
      thueMorse_two_pow_mul_add (n + 1) (2 * q₁) a ha,
      thueMorse_two_pow_mul_add (n + 1) (2 * q₂ + 1) a ha,
      thueMorse_two_mul, thueMorse_two_mul_add_one, hq_eq] at hm1
    cases thueMorse q₂ <;> cases thueMorse a <;> simp at hm1
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega)] at hm0
    exact Bool.noConfusion hm0

private lemma eq_of_stateEquiv {n : ℕ} {s₁ s₂ : Bool × Fin (2 ^ (n + 2))}
    (heq : StateEquiv n s₁ s₂) : s₁ = s₂ := by
  have hr : s₁.2 = s₂.2 := by
    by_contra hne
    have hval : s₁.2.1 ≠ s₂.2.1 := fun h ↦ hne (Fin.ext h)
    have hex : ∃ j, s₁.2.1 % 2 ^ (j + 1) ≠ s₂.2.1 % 2 ^ (j + 1) :=
      ⟨n + 1, by simpa [Nat.mod_eq_of_lt s₁.2.isLt, Nat.mod_eq_of_lt s₂.2.isLt] using hval⟩
    let j := Nat.find hex
    have hj_le : j ≤ n + 1 := Nat.find_min' hex (by
      simpa [Nat.mod_eq_of_lt s₁.2.isLt, Nat.mod_eq_of_lt s₂.2.isLt] using hval)
    have hj_eq : s₁.2.1 % 2 ^ j = s₂.2.1 % 2 ^ j := by
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · rw [hj0, pow_zero, Nat.mod_one, Nat.mod_one]
      · have hm := Nat.find_min hex (Nat.sub_lt hjpos Nat.one_pos)
        rw [Nat.sub_add_cancel hjpos] at hm; exact not_not.mp hm
    have hmod_step : ∀ r : ℕ, r % 2 ^ (j + 1) = r % 2 ^ j + 2 ^ j * ((r / 2 ^ j) % 2) :=
      fun r ↦ by rw [pow_succ, Nat.mod_mul]
    have hbit_ne : (s₁.2.1 / 2 ^ j) % 2 ≠ (s₂.2.1 / 2 ^ j) % 2 := fun h ↦ Nat.find_spec hex <| by
      rw [hmod_step s₁.2.1, hmod_step s₂.2.1, hj_eq, h]
    rcases Nat.mod_two_eq_zero_or_one (s₁.2.1 / 2 ^ j) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (s₂.2.1 / 2 ^ j) with h2 | h2
    · exact hbit_ne (h1.trans h2.symm)
    · exact eq_of_stateEquiv_ordered s₁ s₂ heq ⟨j, hj_le, hj_eq, h1, h2⟩
    · exact eq_of_stateEquiv_ordered s₂ s₁ (fun z ↦ (heq z).symm) ⟨j, hj_le, hj_eq.symm, h2, h1⟩
    · exact hbit_ne (h1.trans h2.symm)
  have hb : s₁.1 = s₂.1 := by
    have hrep := heq (List.replicate (n + 2) 0)
    rcases s₁ with ⟨b₁, r₁⟩; rcases s₂ with ⟨b₂, r₂⟩; dsimp only at hr
    rw [output_evalFrom_tmPow2DFAO_replicate_zeros,
      output_evalFrom_tmPow2DFAO_replicate_zeros, hr] at hrep
    cases b₁ <;> cases b₂ <;> cases thueMorse r₂.1 <;> simp_all
  exact Prod.ext hb hr

/-- Complete Myhill–Nerode characterization (`thm:tm_min_states`): two binary words `u`, `v`
are Nerode-congruent for `tmPow2Lang n` iff they agree on `tmPow2StateOfWord n`. -/
theorem nerodeCongruence_tmPow2Lang_iff (n : ℕ) (u v : List (Fin 2)) :
    (tmPow2Lang n).NerodeCongruence u v ↔ tmPow2StateOfWord n u = tmPow2StateOfWord n v := by
  refine ⟨fun huv ↦ eq_of_stateEquiv fun z ↦ ?_, nerodeCongruence_tmPow2Lang_of_state_eq⟩
  have hmem := (Language.nerodeCongruence_iff_forall (tmPow2Lang n)).mp huv z
  rw [mem_tmPow2Lang_iff, mem_tmPow2Lang_iff, ← output_eval_tmPow2DFAO,
    ← output_eval_tmPow2DFAO, DFAO.eval_append, DFAO.eval_append, eval_tmPow2DFAO,
    eval_tmPow2DFAO] at hmem
  cases h1 : (tmPow2DFAO n).output ((tmPow2DFAO n).evalFrom (tmPow2StateOfWord n u) z) <;>
    cases h2 : (tmPow2DFAO n).output ((tmPow2DFAO n).evalFrom (tmPow2StateOfWord n v) z) <;>
    simp_all

/-- Numeric form of `nerodeCongruence_tmPow2Lang_iff` (`(k)_2 ~ (k')_2 ↔ t[q]=t[q'] ∧ r=r'`). -/
theorem nerodeCongruence_msdDigits_tmPow2Lang_iff (n k₁ k₂ : ℕ) :
    (tmPow2Lang n).NerodeCongruence (msdDigits 2 k₁) (msdDigits 2 k₂) ↔
      thueMorse (k₁ / 2 ^ (n + 2)) = thueMorse (k₂ / 2 ^ (n + 2)) ∧
        k₁ % 2 ^ (n + 2) = k₂ % 2 ^ (n + 2) := by
  rw [nerodeCongruence_tmPow2Lang_iff, tmPow2StateOfWord_def, tmPow2StateOfWord_def,
    wordToNat_msdDigits, wordToNat_msdDigits, Prod.mk.injEq, Fin.ext_iff]

/-- Equivalence `(tmPow2Lang n).NerodeQuotient ≃ Bool × Fin (2 ^ (n + 2))`. -/
noncomputable def nerodeQuotientTmPow2Equiv (n : ℕ) :
    (tmPow2Lang n).NerodeQuotient ≃ Bool × Fin (2 ^ (n + 2)) where
  toFun := Quotient.lift (tmPow2StateOfWord n) fun u v huv ↦
    (nerodeCongruence_tmPow2Lang_iff n u v).mp ((Language.nerodeSetoid_r _ u v).mp huv)
  invFun p :=
    (tmPow2Lang n).nerodeQuotientMk (msdDigits 2 ((if p.1 then 2 ^ (n + 2) else 0) + p.2.1))
  left_inv q := by
    obtain ⟨u, rfl⟩ := (tmPow2Lang n).nerodeQuotientMk_surjective q
    change (tmPow2Lang n).nerodeQuotientMk _ = (tmPow2Lang n).nerodeQuotientMk u
    rw [Language.nerodeQuotientMk_eq_iff, nerodeCongruence_tmPow2Lang_iff]
    exact tmPow2StateOfWord_witness n _ _
  right_inv p := by change tmPow2StateOfWord n _ = p; exact tmPow2StateOfWord_witness n p.1 p.2

/-- The Nerode quotient of `tmPow2Lang n` is finite. -/
theorem finite_nerodeQuotient_tmPow2Lang (n : ℕ) : Finite (tmPow2Lang n).NerodeQuotient :=
  (nerodeQuotientTmPow2Equiv n).finite_iff.mpr inferInstance
/-- Exact `Nat.card` of `(tmPow2Lang n).NerodeQuotient`: `2 ^ (n + 3)`. -/
theorem natCard_nerodeQuotient_tmPow2Lang (n : ℕ) : Nat.card (tmPow2Lang n).NerodeQuotient =
    2 ^ (n + 3) := by
  rw [Nat.card_congr (nerodeQuotientTmPow2Equiv n), Nat.card_eq_fintype_card,
    card_state_tmPow2DFAO]
/-- Exact `Fintype.card` of `(tmPow2Lang n).NerodeQuotient`: `2 ^ (n + 3)`. -/
theorem card_nerodeQuotient_tmPow2Lang (n : ℕ) [Fintype (tmPow2Lang n).NerodeQuotient] :
    Fintype.card (tmPow2Lang n).NerodeQuotient = 2 ^ (n + 3) := by
  rw [Fintype.card_congr (nerodeQuotientTmPow2Equiv n), card_state_tmPow2DFAO]

private lemma msdDigits_wordToNat_of_head?_ne_zero {w : List (Fin 2)} (hne : w ≠ [])
    (hhead : w.head? ≠ some 0) : msdDigits 2 (wordToNat w) = w := by
  have hrev_ne : (w.map Fin.val).reverse ≠ [] := by simpa using hne
  have hlast : (w.map Fin.val).reverse.getLast hrev_ne ≠ 0 := by
    have h0 : w.head hne ≠ 0 := fun h ↦ hhead (by rw [List.head?_eq_some_head hne, h])
    have hgl : (w.map Fin.val).reverse.getLast hrev_ne = (w.head hne).val := by
      cases w with | nil => contradiction | cons d tl => simp
    exact hgl ▸ Fin.val_ne_of_ne h0
  have hlt : ∀ d ∈ (w.map Fin.val).reverse, d < 2 := fun d hd ↦ by
    rw [List.mem_reverse, List.mem_map] at hd; obtain ⟨x, _, rfl⟩ := hd; exact x.isLt
  rw [msdDigits_def, wordToNat_def, Nat.digits_ofDigits 2 (by decide) _ hlt (fun _ ↦ hlast),
    List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun x _ ↦ (Fin.ofNat_eq_cast 2 x.val).trans (Fin.cast_val_eq_self x)

/-- **Canonical lower bound (`thm:tm_min_states`)**: any finite-state DFAO computing `t_{2^n}` on
canonical base-`2` representations (`dfaoComputeMsd M k = t_{2^n}[k]`, with no leading-zero
invariance hypothesis) has at least `2 ^ (n + 3)` states. -/
theorem card_le_of_dfaoComputeMsd_iterRunSum2_two_pow {n : ℕ} {σ : Type*} [Fintype σ]
    (M : DFAO (Fin 2) σ Bool)
    (hM : ∀ k : ℕ, dfaoComputeMsd M k = iterRunSum2 (2 ^ n) thueMorse k) :
    2 ^ (n + 3) ≤ Fintype.card σ := by
  let wit : Bool × Fin (2 ^ (n + 2)) → ℕ :=
    fun p ↦ (if p.1 then 1 else 3) * 2 ^ (n + 2) + p.2.1
  have hwit_ne : ∀ p, wit p ≠ 0 := fun p ↦ by
    cases hp : p.1 <;> simp [wit, hp]
  have hstate : ∀ p, tmPow2StateOfWord n (msdDigits 2 (wit p)) = p := fun p ↦ by
    rw [tmPow2StateOfWord_def, wordToNat_msdDigits]; ext
    · have hdiv : wit p / 2 ^ (n + 2) = if p.1 then 1 else 3 := by
        dsimp [wit]
        rw [mul_comm, Nat.mul_add_div (pow_pos two_pos (n + 2)), Nat.div_eq_of_lt p.2.isLt,
          add_zero]
      rw [hdiv]; cases p.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, thueMorse_two_mul_add_one, thueMorse_one]; rfl
      · simp [thueMorse_one]
    · dsimp [wit]
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  have hmsd_app : ∀ p (z : List (Fin 2)),
      msdDigits 2 (wordToNat (msdDigits 2 (wit p) ++ z)) = msdDigits 2 (wit p) ++ z := fun p z ↦ by
    have hne : msdDigits 2 (wit p) ≠ [] := fun hnil ↦ by
      have := wordToNat_msdDigits (wit p)
      rw [hnil, wordToNat_nil] at this; exact hwit_ne p this.symm
    have hhd : (msdDigits 2 (wit p)).head? ≠ some 0 :=
      msdDigits_head?_ne_zero (by decide) (hwit_ne p)
    refine msdDigits_wordToNat_of_head?_ne_zero (by simp [hne]) ?_
    cases h : msdDigits 2 (wit p) with
    | nil => exact absurd h hne
    | cons d tl => simpa [h] using hhd
  let f : Bool × Fin (2 ^ (n + 2)) → σ := fun p ↦ M.eval (msdDigits 2 (wit p))
  have hf_inj : Function.Injective f := fun s₁ s₂ hEq ↦ eq_of_stateEquiv fun z ↦ by
    have hside : ∀ s, (tmPow2DFAO n).output ((tmPow2DFAO n).evalFrom s z) =
        M.output (M.evalFrom (f s) z) := fun s ↦ by
      have hs_eval : (tmPow2DFAO n).eval (msdDigits 2 (wit s)) = s := by
        rw [eval_tmPow2DFAO, hstate s]
      nth_rw 1 [← hs_eval]
      rw [← DFAO.eval_append, output_eval_tmPow2DFAO, ← hM, dfaoComputeMsd_apply,
        hmsd_app s z, DFAO.eval_append]
    rw [hside s₁, hside s₂, hEq]
  rw [← card_state_tmPow2DFAO n]
  exact Fintype.card_le_of_injective f hf_inj

/-- **Lower bound (`thm:tm_min_states`)**: any finite-state DFAO computing `t_{2^n}` on all
binary words (including leading zeros) has at least `2 ^ (n + 3)` states. -/
theorem card_le_of_dfao_computes_iterRunSum2_two_pow {n : ℕ} {σ : Type*} [Fintype σ]
    (M : DFAO (Fin 2) σ Bool)
    (hM : ∀ w : List (Fin 2), M.output (M.eval w) = iterRunSum2 (2 ^ n) thueMorse (wordToNat w)) :
    2 ^ (n + 3) ≤ Fintype.card σ :=
  card_le_of_dfaoComputeMsd_iterRunSum2_two_pow M fun k ↦ by
    rw [dfaoComputeMsd_apply, hM, wordToNat_msdDigits]

/-- **Minimal DFAO state count (`thm:tm_min_states`)**: `(tmPow2Lang n).NerodeQuotient` has
cardinality `2 ^ (n + 3)`, `tmPow2DFAO n` achieves `2 ^ (n + 3)` states on all binary words,
and any finite-state DFAO computing `t_{2^n}` in msd-`2` mode has `≥ 2 ^ (n + 3)` states. -/
theorem thm_tm_min_states.{u} (n : ℕ) :
    Nat.card (tmPow2Lang n).NerodeQuotient = 2 ^ (n + 3) ∧
      (∃ (Q : Type) (_ : Fintype Q) (M : DFAO (Fin 2) Q Bool), Fintype.card Q = 2 ^ (n + 3) ∧
        ∀ w : List (Fin 2), M.output (M.eval w) = iterRunSum2 (2 ^ n) thueMorse (wordToNat w)) ∧
      (∀ {σ : Type u} [Fintype σ] (M : DFAO (Fin 2) σ Bool),
        (∀ k : ℕ, dfaoComputeMsd M k = iterRunSum2 (2 ^ n) thueMorse k) →
          2 ^ (n + 3) ≤ Fintype.card σ) :=
  ⟨natCard_nerodeQuotient_tmPow2Lang n, ⟨Bool × Fin (2 ^ (n + 2)), inferInstance, tmPow2DFAO n,
    card_state_tmPow2DFAO n, output_eval_tmPow2DFAO n⟩,
    fun M hM ↦ card_le_of_dfaoComputeMsd_iterRunSum2_two_pow M hM⟩

end MyhillNerodeMinimality

end Papers.arxiv_2303_15203
