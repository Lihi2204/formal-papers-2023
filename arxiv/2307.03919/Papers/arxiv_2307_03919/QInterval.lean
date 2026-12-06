module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhu Prasad Tripathy, Bijan Kumar Patel,
   "Common terms of generalized Pell and Narayana's cows sequences", arXiv:2307.03919,
   https://arxiv.org/abs/2307.03919v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic

/-!
# Kernel-Reducible Rational Pair Arithmetic

Lightweight unnormalized rational pair `(num, den) : ℤ × ℕ` arithmetic (`QPair`) and exact
homomorphism lemmas into `ℚ` via `mkRat`, enabling kernel `decide` evaluation of multi-precision
interval arithmetic without intermediate `Rat` normalization bottlenecks.

## Main declarations

- `QPair`, `qpOfRat`, `qpToRat`, `qpAdd`, `qpSub`, `qpMul`, `qpDiv`, `qpPow`, `qpAbs`, `qpLe`,
  `qpLt`, `qpMax`, `qpMin`, `qpFloor`, `qpRound`, `bitLog2`, `pow2QPair`, `logOneAddHornerQP`,
  `atanhSumQP`, `logScaleFoldQP`:
  kernel-reducible operations and recursive series evaluators on `ℤ × ℕ`.
- `qpToRat_qpOfRat`, `qpToRat_qpAdd`, `qpToRat_qpSub`, `qpToRat_qpMul`, `qpToRat_qpDiv`,
  `qpToRat_qpPow`, `qpToRat_qpAbs`, `qpLe_iff`, `qpLt_iff`, `qpToRat_qpMax`, `qpToRat_qpMin`,
  `qpFloor_eq`, `qpRound_eq`, `bitLog2_eq`, `qpToRat_pow2QPair`, `qpToRat_logOneAddHornerQP`,
  `qpToRat_atanhSumQP`, `logScaleFoldQP_eq`:
  homomorphism and loop-equivalence theorems relating `QPair` operations to `ℚ`.

## Source correspondence

Internal computational backend for `Papers/arxiv_2307_03919/LogBounds.lean` supporting
`arXiv:2307.03919`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_03919

open Finset

/-- Kernel-reducible rational pair `(num, den)` representing `mkRat num den`. -/
abbrev QPair := ℤ × ℕ

/-- Converts a `ℚ` value to a `QPair` with positive denominator. -/
abbrev qpOfRat (q : ℚ) : QPair := (q.num, q.den)

/-- Definitional formula for `qpOfRat`. -/
theorem qpOfRat_def (q : ℚ) : qpOfRat q = (q.num, q.den) := rfl

/-- Converts a `QPair` `(n, d)` to `ℚ` via `mkRat n d`. -/
abbrev qpToRat (a : QPair) : ℚ := mkRat a.1 a.2

/-- Definitional formula for `qpToRat`. -/
theorem qpToRat_def (a : QPair) : qpToRat a = mkRat a.1 a.2 := rfl

/-- Addition on `QPair`. -/
abbrev qpAdd (a b : QPair) : QPair := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

/-- Definitional formula for `qpAdd`. -/
theorem qpAdd_def (a b : QPair) : qpAdd a b = (a.1 * b.2 + b.1 * a.2, a.2 * b.2) := rfl

/-- Subtraction on `QPair`. -/
abbrev qpSub (a b : QPair) : QPair := (a.1 * b.2 - b.1 * a.2, a.2 * b.2)

/-- Definitional formula for `qpSub`. -/
theorem qpSub_def (a b : QPair) : qpSub a b = (a.1 * b.2 - b.1 * a.2, a.2 * b.2) := rfl

/-- Multiplication on `QPair`. -/
abbrev qpMul (a b : QPair) : QPair := (a.1 * b.1, a.2 * b.2)

/-- Definitional formula for `qpMul`. -/
theorem qpMul_def (a b : QPair) : qpMul a b = (a.1 * b.1, a.2 * b.2) := rfl

/-- Division on `QPair`. -/
abbrev qpDiv (a b : QPair) : QPair :=
  if b.1 = 0 then (0, 1)
  else (if 0 ≤ b.1 then a.1 * b.2 else -a.1 * b.2, a.2 * b.1.natAbs)

/-- Definitional formula for `qpDiv`. -/
theorem qpDiv_def (a b : QPair) :
    qpDiv a b =
      if b.1 = 0 then (0, 1)
      else (if 0 ≤ b.1 then a.1 * b.2 else -a.1 * b.2, a.2 * b.1.natAbs) := rfl

/-- Natural-number exponentiation on `QPair`. -/
abbrev qpPow (a : QPair) (n : ℕ) : QPair := (a.1 ^ n, a.2 ^ n)

/-- Definitional formula for `qpPow`. -/
theorem qpPow_def (a : QPair) (n : ℕ) : qpPow a n = (a.1 ^ n, a.2 ^ n) := rfl

/-- Absolute value on `QPair`. -/
abbrev qpAbs (a : QPair) : QPair := ((a.1.natAbs : ℤ), a.2)

/-- Definitional formula for `qpAbs`. -/
theorem qpAbs_def (a : QPair) : qpAbs a = ((a.1.natAbs : ℤ), a.2) := rfl

/-- Decidable `≤` comparison on `QPair` with positive denominators. -/
abbrev qpLe (a b : QPair) : Bool := decide (a.1 * b.2 ≤ b.1 * a.2)

/-- Definitional formula for `qpLe`. -/
theorem qpLe_def (a b : QPair) : qpLe a b = decide (a.1 * b.2 ≤ b.1 * a.2) := rfl

/-- Decidable `<` comparison on `QPair` with positive denominators. -/
abbrev qpLt (a b : QPair) : Bool := decide (a.1 * b.2 < b.1 * a.2)

/-- Definitional formula for `qpLt`. -/
theorem qpLt_def (a b : QPair) : qpLt a b = decide (a.1 * b.2 < b.1 * a.2) := rfl

/-- Maximum of two `QPair` values with positive denominators. -/
abbrev qpMax (a b : QPair) : QPair := if a.1 * b.2 ≤ b.1 * a.2 then b else a

/-- Definitional formula for `qpMax`. -/
theorem qpMax_def (a b : QPair) :
    qpMax a b = if a.1 * b.2 ≤ b.1 * a.2 then b else a := rfl

/-- Minimum of two `QPair` values with positive denominators. -/
abbrev qpMin (a b : QPair) : QPair := if a.1 * b.2 ≤ b.1 * a.2 then a else b

/-- Definitional formula for `qpMin`. -/
theorem qpMin_def (a b : QPair) :
    qpMin a b = if a.1 * b.2 ≤ b.1 * a.2 then a else b := rfl

/-- Integer floor on `QPair`. -/
abbrev qpFloor (a : QPair) : ℤ := a.1 / (a.2 : ℤ)

/-- Definitional formula for `qpFloor`. -/
theorem qpFloor_def (a : QPair) : qpFloor a = a.1 / (a.2 : ℤ) := rfl

/-- Nearest-integer rounding (`⌊x + 1/2⌋`) on `QPair`. -/
abbrev qpRound (a : QPair) : ℤ := (2 * a.1 + a.2) / (2 * (a.2 : ℤ))

/-- Definitional formula for `qpRound`. -/
theorem qpRound_def (a : QPair) : qpRound a = (2 * a.1 + a.2) / (2 * (a.2 : ℤ)) := rfl

/-- Fuel-bounded binary logarithm `Nat.log2` using 64/16/4/1-bit chunking for fast kernel
reduction. -/
abbrev bitLog2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n < 2 then 0
    else if 18446744073709551616 ≤ n then 64 + bitLog2 fuel (n / 18446744073709551616)
    else if 65536 ≤ n then 16 + bitLog2 fuel (n / 65536)
    else if 16 ≤ n then 4 + bitLog2 fuel (n / 16)
    else 1 + bitLog2 fuel (n / 2)

/-- Definitional formula for `bitLog2`. -/
theorem bitLog2_def (fuel n : ℕ) :
    bitLog2 fuel n = match fuel with
      | 0 => 0
      | k + 1 =>
        if n < 2 then 0
        else if 18446744073709551616 ≤ n then 64 + bitLog2 k (n / 18446744073709551616)
        else if 65536 ≤ n then 16 + bitLog2 k (n / 65536)
        else if 16 ≤ n then 4 + bitLog2 k (n / 16)
        else 1 + bitLog2 k (n / 2) := by
  cases fuel <;> rfl

/-- Integer power of `2` as a `QPair`. -/
abbrev pow2QPair (k : ℤ) : QPair :=
  if 0 ≤ k then (((2 ^ k.toNat : ℕ) : ℤ), 1)
  else (1, 2 ^ (-k).toNat)

/-- Definitional formula for `pow2QPair`. -/
theorem pow2QPair_def (k : ℤ) :
    pow2QPair k =
      if 0 ≤ k then (((2 ^ k.toNat : ℕ) : ℤ), 1)
      else (1, 2 ^ (-k).toNat) := rfl

/-- Tail-recursive Horner evaluator for `log(1 + x)` on `QPair`. -/
abbrev logOneAddHornerQP (x : QPair) : ℕ → QPair → QPair
  | 0, acc => qpMul x acc
  | j + 1, acc =>
    let term : QPair := (if j % 2 = 0 then 1 else -1, j + 1)
    logOneAddHornerQP x j (qpAdd term (qpMul x acc))

/-- Definitional formula for `logOneAddHornerQP`. -/
theorem logOneAddHornerQP_def (x : QPair) (M : ℕ) (acc : QPair) :
    logOneAddHornerQP x M acc = match M with
      | 0 => qpMul x acc
      | j + 1 =>
        let term : QPair := (if j % 2 = 0 then 1 else -1, j + 1)
        logOneAddHornerQP x j (qpAdd term (qpMul x acc)) := by
  cases M <;> rfl

/-- Tail-recursive odd-degree series evaluator `∑ j < N, u^(2j+1) / (2j+1)` on `QPair`. -/
abbrev atanhSumQP (u : QPair) : ℕ → QPair → QPair
  | 0, acc => acc
  | j + 1, acc =>
    let term : QPair := (u.1 ^ (2 * j + 1), u.2 ^ (2 * j + 1) * (2 * j + 1))
    atanhSumQP u j (qpAdd acc term)

/-- Definitional formula for `atanhSumQP`. -/
theorem atanhSumQP_def (u : QPair) (N : ℕ) (acc : QPair) :
    atanhSumQP u N acc = match N with
      | 0 => acc
      | j + 1 =>
        let term : QPair := (u.1 ^ (2 * j + 1), u.2 ^ (2 * j + 1) * (2 * j + 1))
        atanhSumQP u j (qpAdd acc term) := by
  cases N <;> rfl

/-- Tail-recursive dyadic scaling fold over `(f, lo85, hi85)` entries on `QPair`. -/
abbrev logScaleFoldQP : List (QPair × ℤ × ℤ) → QPair → ℤ → ℤ → QPair × ℤ × ℤ
  | [], cur, accLo, accHi => (cur, accLo, accHi)
  | (f, lo, hi) :: tl, cur, accLo, accHi =>
    if qpLe f cur then logScaleFoldQP tl (qpDiv cur f) (accLo + lo) (accHi + hi)
    else logScaleFoldQP tl cur accLo accHi

/-- Definitional formula for `logScaleFoldQP`. -/
theorem logScaleFoldQP_def (tbl : List (QPair × ℤ × ℤ)) (cur : QPair) (accLo accHi : ℤ) :
    logScaleFoldQP tbl cur accLo accHi = match tbl with
      | [] => (cur, accLo, accHi)
      | (f, lo, hi) :: tl =>
        if qpLe f cur then logScaleFoldQP tl (qpDiv cur f) (accLo + lo) (accHi + hi)
        else logScaleFoldQP tl cur accLo accHi := by
  cases tbl <;> rfl

/-! ### Homomorphism Lemmas into `ℚ` -/

/-- `qpToRat (qpOfRat q) = q`. -/
theorem qpToRat_qpOfRat (q : ℚ) : qpToRat (qpOfRat q) = q := by
  dsimp only [qpToRat, qpOfRat]
  rw [Rat.mkRat_eq_div, Rat.num_div_den]

/-- `qpOfRat q` has nonzero denominator. -/
theorem qpOfRat_den_ne_zero (q : ℚ) : (qpOfRat q).2 ≠ 0 :=
  q.den_nz

/-- Nonzero denominator preservation for `qpAdd`. -/
theorem qpAdd_den_ne_zero {a b : QPair} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    (qpAdd a b).2 ≠ 0 :=
  Nat.mul_ne_zero ha hb

/-- Homomorphism property for `qpAdd`. -/
theorem qpToRat_qpAdd {a b : QPair} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    qpToRat (qpAdd a b) = qpToRat a + qpToRat b := by
  dsimp only [qpToRat, qpAdd]
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  have haQ : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hbQ : (b.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  push_cast
  field_simp [haQ, hbQ]

/-- Nonzero denominator preservation for `qpSub`. -/
theorem qpSub_den_ne_zero {a b : QPair} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    (qpSub a b).2 ≠ 0 :=
  Nat.mul_ne_zero ha hb

/-- Homomorphism property for `qpSub`. -/
theorem qpToRat_qpSub {a b : QPair} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    qpToRat (qpSub a b) = qpToRat a - qpToRat b := by
  dsimp only [qpToRat, qpSub]
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  have haQ : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hbQ : (b.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  push_cast
  field_simp [haQ, hbQ]

/-- Nonzero denominator preservation for `qpMul`. -/
theorem qpMul_den_ne_zero {a b : QPair} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    (qpMul a b).2 ≠ 0 :=
  Nat.mul_ne_zero ha hb

/-- Homomorphism property for `qpMul`. -/
theorem qpToRat_qpMul (a b : QPair) :
    qpToRat (qpMul a b) = qpToRat a * qpToRat b := by
  dsimp only [qpToRat, qpMul]
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  push_cast
  ring

/-- Nonzero denominator preservation for `qpDiv`. -/
theorem qpDiv_den_ne_zero {a b : QPair} (ha : a.2 ≠ 0) :
    (qpDiv a b).2 ≠ 0 := by
  dsimp only [qpDiv]
  split_ifs with hb
  · exact one_ne_zero
  · exact Nat.mul_ne_zero ha (Int.natAbs_ne_zero.mpr hb)
  · exact Nat.mul_ne_zero ha (Int.natAbs_ne_zero.mpr hb)

/-- Homomorphism property for `qpDiv`. -/
theorem qpToRat_qpDiv {a b : QPair} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    qpToRat (qpDiv a b) = qpToRat a / qpToRat b := by
  dsimp only [qpToRat, qpDiv]
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  have haQ : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hbQ : (b.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  split_ifs with hb1 hpos
  · simp [hb1]
  · rw [Rat.mkRat_eq_div]
    have hb1Q : (b.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb1
    have habs : ((b.1.natAbs : ℕ) : ℚ) = (b.1 : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos]
    push_cast
    rw [habs]
    field_simp [haQ, hbQ, hb1Q]
  · rw [Rat.mkRat_eq_div]
    have hb1Q : (b.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb1
    have habs : ((b.1.natAbs : ℕ) : ℚ) = -(b.1 : ℚ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hpos), Int.cast_neg]
    push_cast
    rw [habs]
    field_simp [haQ, hbQ, hb1Q]

/-- Nonzero denominator preservation for `qpPow`. -/
theorem qpPow_den_ne_zero {a : QPair} (ha : a.2 ≠ 0) (n : ℕ) :
    (qpPow a n).2 ≠ 0 :=
  pow_ne_zero n ha

/-- Homomorphism property for `qpPow`. -/
theorem qpToRat_qpPow (a : QPair) (n : ℕ) :
    qpToRat (qpPow a n) = (qpToRat a) ^ n := by
  dsimp only [qpToRat, qpPow]
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  push_cast
  ring

/-- Homomorphism property for `qpAbs`. -/
theorem qpToRat_qpAbs (a : QPair) :
    qpToRat (qpAbs a) = |qpToRat a| := by
  dsimp only [qpToRat, qpAbs]
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div, Int.natCast_natAbs, abs_div, Nat.abs_cast, Int.cast_abs]

/-- Order equivalence for `qpLe`. -/
theorem qpLe_iff {a b : QPair} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    qpLe a b = true ↔ qpToRat a ≤ qpToRat b := by
  dsimp only [qpLe, qpToRat]
  rw [decide_eq_true_iff, Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  have haQ : (0 : ℚ) < a.2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  have hbQ : (0 : ℚ) < b.2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
  rw [div_le_div_iff₀ haQ hbQ]
  exact_mod_cast Iff.rfl

/-- Strict order equivalence for `qpLt`. -/
theorem qpLt_iff {a b : QPair} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    qpLt a b = true ↔ qpToRat a < qpToRat b := by
  dsimp only [qpLt, qpToRat]
  rw [decide_eq_true_iff, Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  have haQ : (0 : ℚ) < a.2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  have hbQ : (0 : ℚ) < b.2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
  rw [div_lt_div_iff₀ haQ hbQ]
  exact_mod_cast Iff.rfl

/-- Nonzero denominator preservation for `qpMax`. -/
theorem qpMax_den_ne_zero {a b : QPair} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    (qpMax a b).2 ≠ 0 := by
  dsimp only [qpMax]; split_ifs <;> assumption

/-- Homomorphism property for `qpMax`. -/
theorem qpToRat_qpMax {a b : QPair} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    qpToRat (qpMax a b) = max (qpToRat a) (qpToRat b) := by
  dsimp only [qpMax]
  have hle : a.1 * b.2 ≤ b.1 * a.2 ↔ qpToRat a ≤ qpToRat b := by
    rw [← qpLe_iff ha hb, qpLe, decide_eq_true_iff]
  split_ifs with h
  · exact (max_eq_right (hle.mp h)).symm
  · exact (max_eq_left (le_of_not_ge (fun h' ↦ h (hle.mpr h')))).symm

/-- Nonzero denominator preservation for `qpMin`. -/
theorem qpMin_den_ne_zero {a b : QPair} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    (qpMin a b).2 ≠ 0 := by
  dsimp only [qpMin]; split_ifs <;> assumption

/-- Homomorphism property for `qpMin`. -/
theorem qpToRat_qpMin {a b : QPair} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    qpToRat (qpMin a b) = min (qpToRat a) (qpToRat b) := by
  dsimp only [qpMin]
  have hle : a.1 * b.2 ≤ b.1 * a.2 ↔ qpToRat a ≤ qpToRat b := by
    rw [← qpLe_iff ha hb, qpLe, decide_eq_true_iff]
  split_ifs with h
  · exact (min_eq_left (hle.mp h)).symm
  · exact (min_eq_right (le_of_not_ge (fun h' ↦ h (hle.mpr h')))).symm

/-- Floor equivalence for `qpFloor`. -/
theorem qpFloor_eq (a : QPair) : qpFloor a = ⌊qpToRat a⌋ := by
  dsimp only [qpFloor, qpToRat]
  rw [Rat.mkRat_eq_div, Rat.floor_intCast_div_natCast]

/-- Rounding equivalence for `qpRound`. -/
theorem qpRound_eq {a : QPair} (ha : a.2 ≠ 0) : qpRound a = round (qpToRat a) := by
  dsimp only [qpRound, qpToRat]
  rw [round_eq, Rat.mkRat_eq_div]
  have haQ : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hid : (a.1 : ℚ) / (a.2 : ℚ) + 1 / 2 =
      ((2 * a.1 + a.2 : ℤ) : ℚ) / ((2 * a.2 : ℕ) : ℚ) := by
    push_cast
    field_simp [haQ]
  rw [hid, Rat.floor_intCast_div_natCast, Int.natCast_mul]
  norm_num

private lemma log2_eq_add_div_two_pow {n k : ℕ} (h : 2 ^ k ≤ n) :
    n.log2 = k + (n / 2 ^ k).log2 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have h2 : 2 ≤ n := (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ k + 1)).trans h
    rw [Nat.log2_def, ite_eq_left h2, ih (n := n / 2) (by
      rw [Nat.le_div_iff_mul_le (by omega), ← pow_succ]; exact h),
      Nat.div_div_eq_div_mul, pow_succ']
    omega

/-- Binary logarithm equivalence `bitLog2 fuel n = n.log2` whenever `n ≤ fuel`. -/
theorem bitLog2_eq : ∀ {fuel n : ℕ}, n ≤ fuel → bitLog2 fuel n = n.log2
  | 0, n, hn => by
    obtain rfl : n = 0 := by omega
    simp [bitLog2]
  | fuel + 1, n, hn => by
    rw [bitLog2]
    by_cases h2 : n < 2
    · rw [ite_eq_left h2, Nat.log2_def, ite_eq_right (by omega)]
    · rw [ite_eq_right h2]
      by_cases h64 : 18446744073709551616 ≤ n
      · rw [ite_eq_left h64, bitLog2_eq (by omega)]
        have hpow : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
        rw [← hpow, ← log2_eq_add_div_two_pow (hpow.symm ▸ h64)]
      · rw [ite_eq_right h64]
        by_cases h16 : 65536 ≤ n
        · rw [ite_eq_left h16, bitLog2_eq (by omega)]
          have hpow : (2 : ℕ) ^ 16 = 65536 := by norm_num
          rw [← hpow, ← log2_eq_add_div_two_pow (hpow.symm ▸ h16)]
        · rw [ite_eq_right h16]
          by_cases h4 : 16 ≤ n
          · rw [ite_eq_left h4, bitLog2_eq (by omega)]
            have hpow : (2 : ℕ) ^ 4 = 16 := by norm_num
            rw [← hpow, ← log2_eq_add_div_two_pow (hpow.symm ▸ h4)]
          · rw [ite_eq_right h4, Nat.log2_def, ite_eq_left (by omega), bitLog2_eq (by omega)]
            omega

/-- Nonzero denominator preservation for `pow2QPair`. -/
theorem pow2QPair_den_ne_zero (k : ℤ) : (pow2QPair k).2 ≠ 0 := by
  dsimp only [pow2QPair]; split_ifs <;> positivity

/-- Homomorphism property for `pow2QPair`. -/
theorem qpToRat_pow2QPair (k : ℤ) : qpToRat (pow2QPair k) = (2 : ℚ) ^ k := by
  dsimp only [pow2QPair, qpToRat]
  split_ifs with hk
  · rw [Rat.mkRat_eq_div]
    push_cast
    rw [div_one, ← zpow_natCast, Int.toNat_of_nonneg hk]
  · have hneg : 0 ≤ -k := by omega
    rw [Rat.mkRat_eq_div]
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg hneg, zpow_neg, one_div, inv_inv]

/-- Homomorphism property for `logOneAddHornerQP`. -/
theorem qpToRat_logOneAddHornerQP (x : QPair) (hx : x.2 ≠ 0) :
    ∀ (M : ℕ) (acc : QPair), acc.2 ≠ 0 →
      qpToRat (logOneAddHornerQP x M acc) =
        (∑ j ∈ Finset.range M, (-1 : ℚ) ^ j * (qpToRat x) ^ (j + 1) / (j + 1 : ℚ)) +
          (qpToRat x) ^ (M + 1) * qpToRat acc
  | 0, acc, _ => by
    simp [logOneAddHornerQP, qpToRat_qpMul]
  | j + 1, acc, hacc => by
    rw [logOneAddHornerQP]
    set term : QPair := (if j % 2 = 0 then 1 else -1, j + 1)
    have hterm_den : term.2 ≠ 0 := Nat.succ_ne_zero j
    have ih := qpToRat_logOneAddHornerQP x hx j (qpAdd term (qpMul x acc))
      (qpAdd_den_ne_zero hterm_den (qpMul_den_ne_zero hx hacc))
    rw [ih, qpToRat_qpAdd hterm_den (qpMul_den_ne_zero hx hacc), qpToRat_qpMul,
      Finset.sum_range_succ]
    have hterm_rat : qpToRat term = (-1 : ℚ) ^ j / (j + 1 : ℚ) := by
      dsimp only [qpToRat, term]
      rw [Rat.mkRat_eq_div]
      rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩ <;> simp [pow_add, pow_mul]
    rw [hterm_rat]
    ring

/-- Homomorphism property for `atanhSumQP`. -/
theorem qpToRat_atanhSumQP (u : QPair) (hu : u.2 ≠ 0) (N : ℕ) (acc : QPair)
    (hacc : acc.2 ≠ 0) :
    qpToRat (atanhSumQP u N acc) =
      qpToRat acc + ∑ j ∈ Finset.range N, (qpToRat u) ^ (2 * j + 1) / (2 * j + 1 : ℚ) := by
  induction N generalizing acc with
  | zero => simp [atanhSumQP]
  | succ j ih =>
    dsimp only [atanhSumQP]
    set term : QPair := (u.1 ^ (2 * j + 1), u.2 ^ (2 * j + 1) * (2 * j + 1))
    have hterm_den : term.2 ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ hu) (Nat.succ_ne_zero _)
    rw [ih (qpAdd acc term) (qpAdd_den_ne_zero hacc hterm_den),
      qpToRat_qpAdd hacc hterm_den, Finset.sum_range_succ]
    have hterm_rat : qpToRat term = (qpToRat u) ^ (2 * j + 1) / (2 * j + 1 : ℚ) := by
      dsimp only [qpToRat, term]
      rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]
      have huQ : (u.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu
      push_cast
      rw [div_pow]
      field_simp [huQ]
    rw [hterm_rat]
    ring

/-- Equivalence between `logScaleFoldQP` and `List.foldl` over `ℚ × ℚ × ℚ`. -/
theorem logScaleFoldQP_eq :
    ∀ (tbl : List (QPair × ℤ × ℤ)),
      (∀ e ∈ tbl, e.1.2 ≠ 0) →
      ∀ (cur : QPair), cur.2 ≠ 0 → ∀ (accLo accHi : ℤ) (scale : ℚ),
      let res := logScaleFoldQP tbl cur accLo accHi
      let step : ℚ × ℚ × ℚ → ℚ × ℚ × ℚ → ℚ × ℚ × ℚ := fun st entry ↦
        if entry.1 ≤ st.1 then (st.1 / entry.1, st.2.1 + entry.2.1, st.2.2 + entry.2.2) else st
      let qtbl := tbl.map (fun e ↦ (qpToRat e.1, (e.2.1 : ℚ) / scale, (e.2.2 : ℚ) / scale))
      let qres := qtbl.foldl step (qpToRat cur, (accLo : ℚ) / scale, (accHi : ℚ) / scale)
      res.1.2 ≠ 0 ∧ qpToRat res.1 = qres.1 ∧
        ((res.2.1 : ℚ) / scale) = qres.2.1 ∧ ((res.2.2 : ℚ) / scale) = qres.2.2
  | [], _, cur, hcur, accLo, accHi, _ => ⟨hcur, rfl, rfl, rfl⟩
  | (f, lo, hi) :: tl, htbl, cur, hcur, accLo, accHi, scale => by
    have hf : f.2 ≠ 0 := htbl (f, lo, hi) List.mem_cons_self
    have htl : ∀ e ∈ tl, e.1.2 ≠ 0 := fun e he ↦ htbl e (List.mem_cons_of_mem _ he)
    dsimp only [logScaleFoldQP]
    rw [List.map_cons, List.foldl_cons]
    dsimp only
    by_cases h1 : qpLe f cur = true
    · have h2 : qpToRat f ≤ qpToRat cur := (qpLe_iff hf hcur).mp h1
      simp only [h1, ↓reduceIte, h2]
      have ih := logScaleFoldQP_eq tl htl (qpDiv cur f) (qpDiv_den_ne_zero hcur)
        (accLo + lo) (accHi + hi) scale
      dsimp only at ih
      rw [qpToRat_qpDiv hcur hf] at ih
      have haddLo : ((accLo + lo : ℤ) : ℚ) / scale = (accLo : ℚ) / scale + (lo : ℚ) / scale := by
        push_cast; ring
      have haddHi : ((accHi + hi : ℤ) : ℚ) / scale = (accHi : ℚ) / scale + (hi : ℚ) / scale := by
        push_cast; ring
      rw [haddLo, haddHi] at ih
      exact ih
    · have h2 : ¬ qpToRat f ≤ qpToRat cur := fun h' ↦ h1 ((qpLe_iff hf hcur).mpr h')
      simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
      exact logScaleFoldQP_eq tl htl cur hcur accLo accHi scale

end Papers.arxiv_2307_03919
