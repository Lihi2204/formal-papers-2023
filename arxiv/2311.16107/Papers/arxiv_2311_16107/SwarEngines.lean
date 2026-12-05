module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashif Ishaq, Awais Ahmed Qarni, "An
   Innovative Design of Substitution Box Using Trigonometric Transformation", arXiv:2311.16107,
   https://arxiv.org/abs/2311.16107. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16107.BitPacked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SWAR Walsh–Hadamard and Differential Uniformity Engines (`arXiv:2311.16107`)

This module implements and proves sound two pure-kernel (`decide +kernel`, standard Lean axioms
only) bit-packed SWAR verifiers for `8 × 8` S-boxes:

1. **10-bit-lane SWAR Fast Walsh–Hadamard Transform** (`spread10`, `swarFwht`, `checkWalshBound`,
   `checkAll255Walsh`): verifies `maxWalshAbs (sboxComponent S b) ≤ B` across all `255` nonzero
   output masks `b` in under one second of kernel time.
2. **8-bit-packed S-box & 9-bit-lane SWAR DDT histogram** (`flipBytes8`, `histBytes9`,
   `checkAll255Ddt`): verifies `differentialUniformity _ S ≤ B` across all `255` nonzero input
   differences `dx` and all `256` output differences `dy` in ~5 seconds of kernel time.
-/

public section

namespace Papers.arxiv_2311_16107

open Cslib Cslib.BitString Finset

/-! ### 1. 10-Bit-Lane SWAR Fast Walsh–Hadamard Transform -/

/-- All-ones 256-bit mask `2 ^ 256 - 1`. -/
@[expose] def all256 : ℕ := (1 <<< 256) - 1

/-- 256 lanes of `1` spaced by `10` bits. -/
@[expose] def ones10 : ℕ := repBits 10 8 1

/-- 256 lanes of `512` (the MSB of each 10-bit lane). -/
@[expose] def hiBit10 : ℕ := repBits 10 8 512

/-- 10-bit lane mask selecting all lanes `i < 256` with bit `k` equal to `0`. -/
@[expose] def lowMask10 (k : ℕ) : ℕ :=
  repBits (10 * 2 ^ (k + 1)) (7 - k) (repBits 10 k 1023)

/-- 10-bit lane bias mask placing `2 ^ (k + 1)` in all lanes `i < 256` with bit `k` equal to `0`. -/
@[expose] def biasMask10 (k : ℕ) : ℕ :=
  repBits (10 * 2 ^ (k + 1)) (7 - k) (repBits 10 k (2 ^ (k + 1)))

/-- Bit-spreading low mask for stage `s < 8` (block width `2 ^ s` spaced by `20 * 2 ^ s`). -/
@[expose] def spLo (s : ℕ) : ℕ :=
  repBits (20 * 2 ^ s) (7 - s) ((1 <<< (2 ^ s)) - 1)

/-- Cached `lowMask10` table for `k = 0 .. 7`. -/
@[expose] def lm10 : Fin 8 → ℕ
  | 0 => lowMask10 0 | 1 => lowMask10 1 | 2 => lowMask10 2 | 3 => lowMask10 3
  | 4 => lowMask10 4 | 5 => lowMask10 5 | 6 => lowMask10 6 | 7 => lowMask10 7

/-- Cached `biasMask10` table for `k = 0 .. 7`. -/
@[expose] def bm10 : Fin 8 → ℕ
  | 0 => biasMask10 0 | 1 => biasMask10 1 | 2 => biasMask10 2 | 3 => biasMask10 3
  | 4 => biasMask10 4 | 5 => biasMask10 5 | 6 => biasMask10 6 | 7 => biasMask10 7

/-- Cached `spLo` table for `s = 0 .. 7`. -/
@[expose] def spLoTbl : Fin 8 → ℕ
  | 0 => spLo 0 | 1 => spLo 1 | 2 => spLo 2 | 3 => spLo 3
  | 4 => spLo 4 | 5 => spLo 5 | 6 => spLo 6 | 7 => spLo 7

/-- Single stage `s < 8` of Morton bit-spreading from 1-bit spacing to 10-bit lane spacing. -/
@[expose] def spreadStep (s : Fin 8) (y : ℕ) : ℕ :=
  let m := spLoTbl s
  (y &&& m) ||| ((y &&& (m <<< (2 ^ s.val))) <<< (9 * 2 ^ s.val))

/-- Convert a 256-bit truth table `v` into 256 10-bit lanes (`0` for `true`, `2` for `false`). -/
@[expose] def spread10 (v : ℕ) : ℕ :=
  let y := all256 ^^^ v
  let y := spreadStep 7 y
  let y := spreadStep 6 y
  let y := spreadStep 5 y
  let y := spreadStep 4 y
  let y := spreadStep 3 y
  let y := spreadStep 2 y
  let y := spreadStep 1 y
  let y := spreadStep 0 y
  y <<< 1

/-- Exact bit specification of `spLo s` for `s < 8`. -/
theorem testBit_spLo (s : ℕ) (m : ℕ) :
    (spLo s).testBit m =
      (decide (m / (20 * 2 ^ s) < 2 ^ (7 - s)) && decide (m % (20 * 2 ^ s) < 2 ^ s)) := by
  have hstep : 0 < 20 * 2 ^ s := Nat.mul_pos (by decide) (Nat.two_pow_pos s)
  have hpat_eq : (1 <<< (2 ^ s)) - 1 = 2 ^ (2 ^ s) - 1 := by
    rw [Nat.shiftLeft_eq, one_mul]
  have hpat_lt : 2 ^ (2 ^ s) - 1 < 2 ^ (20 * 2 ^ s) := by
    have h1 : 2 ^ (2 ^ s) ≤ 2 ^ (20 * 2 ^ s) :=
      Nat.pow_le_pow_right (by decide) (by linarith [Nat.two_pow_pos s])
    have hpos : 0 < 2 ^ (2 ^ s) := Nat.two_pow_pos _
    omega
  rw [spLo, hpat_eq, testBit_repBits (20 * 2 ^ s) hstep (7 - s) _ hpat_lt m]
  congr 1
  exact Nat.testBit_two_pow_sub_one (2 ^ s) (m % (20 * 2 ^ s))

/-- Invariant satisfied after spreading down to block width `2 ^ s`. -/
private def SpreadInv (s y v : ℕ) : Prop :=
  ∀ m : ℕ,
    y.testBit m =
      (decide (m / (10 * 2 ^ s) < 2 ^ (8 - s)) &&
       decide (m % (10 * 2 ^ s) < 2 ^ s) &&
       !v.testBit ((m / (10 * 2 ^ s)) * 2 ^ s + m % (10 * 2 ^ s)))

private theorem spreadStep_preserves (s : Fin 8) (y v : ℕ)
    (hinv : SpreadInv (s.val + 1) y v) :
    SpreadInv s.val (spreadStep s y) v := by
  intro m
  have htbl : spLoTbl s = spLo s.val := by fin_cases s <;> rfl
  rw [spreadStep, htbl, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and,
    Nat.testBit_shiftLeft, testBit_spLo s.val m]
  set h := 2 ^ s.val
  have hh : 0 < h := Nat.two_pow_pos s.val
  have h10 : 0 < 10 * h := by omega
  have h20 : 0 < 20 * h := by omega
  set q := m / (10 * h)
  set r := m % (10 * h)
  have hmq : m = (10 * h) * q + r := (Nat.div_add_mod m (10 * h)).symm
  have hrlt : r < 10 * h := Nat.mod_lt m h10
  have h20_eq : 10 * 2 ^ (s.val + 1) = 20 * h := by simp [h, pow_succ]; ring
  have h2s_eq : 2 ^ (s.val + 1) = 2 * h := by simp [h, pow_succ]; ring
  have hq20 : m / (20 * h) = q / 2 := by
    rw [show 20 * h = (10 * h) * 2 by ring, ← Nat.div_div_eq_div_mul]
  have hr20 : m % (20 * h) = (q % 2) * (10 * h) + r := by
    have hq2 := Nat.div_add_mod q 2
    have hlt20 : (q % 2) * (10 * h) + r < 20 * h := by
      have : q % 2 ≤ 1 := by omega
      nlinarith
    have heq : m = (20 * h) * (q / 2) + ((q % 2) * (10 * h) + r) := by
      calc m = (10 * h) * q + r := hmq
        _ = (10 * h) * (2 * (q / 2) + q % 2) + r := by rw [hq2]
        _ = (20 * h) * (q / 2) + ((q % 2) * (10 * h) + r) := by ring
    conv_lhs => rw [heq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt20]
  have hpow_lim : 2 ^ (8 - s.val) = 2 * 2 ^ (7 - s.val) := by
    rw [show 8 - s.val = (7 - s.val) + 1 by omega, pow_succ, Nat.mul_comm]
  have hpow_lim' : 8 - (s.val + 1) = 7 - s.val := by omega
  by_cases hq_even : q % 2 = 0
  · have hright : (decide (9 * h ≤ m) &&
        (y.testBit (m - 9 * h) &&
          (decide (h ≤ m - 9 * h) && (spLo s.val).testBit (m - 9 * h - h)))) = false := by
      by_cases hge1 : 9 * h ≤ m
      · by_cases hge2 : h ≤ m - 9 * h
        · rw [testBit_spLo s.val (m - 9 * h - h)]
          have hsub : m - 9 * h - h = m - 10 * h := by omega
          rw [hsub]
          have h10_le : 10 * h ≤ m := by omega
          have hq_pos : 1 ≤ q := Nat.div_pos h10_le h10
          have hsub10 : m - 10 * h = (10 * h) * (q - 1) + r := by
            have h1 : (10 * h) * (q - 1) + 10 * h = (10 * h) * q := by
              rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel
                (Nat.le_mul_of_pos_right (10 * h) hq_pos)]
            omega
          have hsub_eq : m - 10 * h = (20 * h) * ((q - 1) / 2) + (10 * h + r) := by
            have hodd : 2 * ((q - 1) / 2) + 1 = q - 1 := by omega
            calc m - 10 * h = (10 * h) * (q - 1) + r := hsub10
              _ = (10 * h) * (2 * ((q - 1) / 2) + 1) + r := by rw [hodd]
              _ = (20 * h) * ((q - 1) / 2) + (10 * h + r) := by ring
          have hmod_sub : (m - 10 * h) % (20 * h) = 10 * h + r := by
            rw [hsub_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 10 * h + r < 20 * h)]
          have hnot : ¬ (10 * h + r < 2 ^ s.val) := by dsimp only [h]; omega
          rw [show 20 * 2 ^ s.val = 20 * h from rfl, hmod_sub]
          simp [hnot]
        · simp [hge2]
      · simp [hge1]
    rw [hright, Bool.or_false, hinv m, h20_eq, h2s_eq, hpow_lim', hq20, hr20, hq_even]
    simp only [zero_mul, zero_add]
    have hql : q / 2 < 2 ^ (7 - s.val) ↔ q < 2 ^ (8 - s.val) := by omega
    by_cases hql' : q < 2 ^ (8 - s.val)
    · by_cases hrl : r < h
      · have hrl2 : r < 2 * h := by omega
        have hidx : q / 2 * (2 * h) + r = q * h + r := by
          have : 2 * (q / 2) = q := by omega
          nlinarith
        simp only [hql', hql.mpr hql', hrl, hrl2, hidx, decide_true, Bool.true_and, Bool.and_true]
      · simp only [hrl, decide_false, Bool.and_false, Bool.false_and]
    · simp only [hql', show ¬ (q / 2 < 2 ^ (7 - s.val)) from fun c ↦ hql' (hql.mp c),
        decide_false, Bool.false_and]
  · have hq_odd : q % 2 = 1 := by omega
    have hleft : (y.testBit m &&
        (decide (m / (20 * h) < 2 ^ (7 - s.val)) && decide (m % (20 * h) < h))) = false := by
      rw [hr20, hq_odd, one_mul]
      have hnot : ¬ (10 * h + r < h) := by omega
      simp [hnot]
    rw [hleft, Bool.false_or]
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hq_odd; simp at hq_odd
    have h10_le : 10 * h ≤ m := by
      have : 10 * h ≤ (10 * h) * q := Nat.le_mul_of_pos_right (10 * h) hq_pos
      omega
    have hge1 : 9 * h ≤ m := by omega
    have hge2 : h ≤ m - 9 * h := by omega
    have hsub9 : m - 9 * h = (20 * h) * (q / 2) + (h + r) := by
      have hq2 : 2 * (q / 2) + 1 = q := by omega
      have h1 : m = (20 * h) * (q / 2) + (h + r) + 9 * h := by
        calc m = (10 * h) * q + r := hmq
          _ = (10 * h) * (2 * (q / 2) + 1) + r := by rw [hq2]
          _ = (20 * h) * (q / 2) + (h + r) + 9 * h := by ring
      omega
    have hsub10_20 : m - 9 * h - h = (20 * h) * (q / 2) + r := by omega
    rw [testBit_spLo s.val (m - 9 * h - h), hinv (m - 9 * h), h20_eq, h2s_eq, hpow_lim']
    have hdiv10 : (m - 9 * h - h) / (20 * h) = q / 2 := by
      rw [hsub10_20, Nat.mul_add_div h20, Nat.div_eq_of_lt (by omega : r < 20 * h), add_zero]
    have hmod10 : (m - 9 * h - h) % (20 * h) = r := by
      rw [hsub10_20, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r < 20 * h)]
    have hdiv9 : (m - 9 * h) / (20 * h) = q / 2 := by
      rw [hsub9, Nat.mul_add_div h20, Nat.div_eq_of_lt (by omega : h + r < 20 * h), add_zero]
    have hmod9 : (m - 9 * h) % (20 * h) = h + r := by
      rw [hsub9, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : h + r < 20 * h)]
    rw [show 20 * 2 ^ s.val = 20 * h from rfl, hdiv10, hmod10, hdiv9, hmod9]
    have hql : q / 2 < 2 ^ (7 - s.val) ↔ q < 2 ^ (8 - s.val) := by omega
    by_cases hql' : q < 2 ^ (8 - s.val)
    · by_cases hrl : r < h
      · have hrl2 : h + r < 2 * h := by omega
        have hrl_pow : r < 2 ^ s.val := hrl
        have hidx : q / 2 * (2 * h) + (h + r) = q * h + r := by
          have : 2 * (q / 2) + 1 = q := by omega
          nlinarith
        simp only [hge1, hge2, hql', hql.mpr hql', hrl, hrl_pow, hrl2, hidx, decide_true,
          Bool.true_and, Bool.and_true]
      · have hrl_pow : ¬ (r < 2 ^ s.val) := hrl
        simp only [hrl, hrl_pow, decide_false, Bool.and_false, Bool.false_and]
    · simp only [hql', show ¬ (q / 2 < 2 ^ (7 - s.val)) from fun c ↦ hql' (hql.mp c),
        decide_false, Bool.false_and, Bool.and_false]

/-- **Soundness of `spread10`**: for any `v < 2 ^ 256`, lane `i < 256` of `spread10 v` is `0` if
`v.testBit i = true` and `2` if `v.testBit i = false`; lanes `i ≥ 256` are `0`. -/
theorem lane_spread10 (v : ℕ) (hv : v < 2 ^ 256) (i : ℕ) :
    lane 10 (spread10 v) i = if i < 256 then (if v.testBit i then 0 else 2) else 0 := by
  have hbase : SpreadInv 8 (all256 ^^^ v) v := by
    intro m
    rw [all256, Nat.shiftLeft_eq, one_mul, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    have hdiv : m / 2560 < 1 ↔ m < 2560 := Nat.div_lt_iff_lt_mul (by decide)
    by_cases hm : m < 256
    · have hm2 : m < 2560 := by omega
      have hd : m / 2560 = 0 := Nat.div_eq_of_lt hm2
      have hmod : m % 2560 = m := Nat.mod_eq_of_lt hm2
      simp [hm, hd, hmod]
    · have hv0 : v.testBit m = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide)
          (Nat.le_of_not_lt hm)))
      by_cases hm2 : m < 2560
      · have hd : m / 2560 = 0 := Nat.div_eq_of_lt hm2
        have hmod : m % 2560 = m := Nat.mod_eq_of_lt hm2
        simp [hm, hv0, hd, hmod]
      · have hd : ¬ (m / 2560 < 1) := fun c ↦ hm2 (hdiv.mp c)
        simp [hm, hv0, hd]
  have h0 : SpreadInv 0
      (spreadStep 0 (spreadStep 1 (spreadStep 2 (spreadStep 3
        (spreadStep 4 (spreadStep 5 (spreadStep 6 (spreadStep 7 (all256 ^^^ v))))))))) v :=
    spreadStep_preserves 0 _ v (spreadStep_preserves 1 _ v (spreadStep_preserves 2 _ v
      (spreadStep_preserves 3 _ v (spreadStep_preserves 4 _ v (spreadStep_preserves 5 _ v
        (spreadStep_preserves 6 _ v (spreadStep_preserves 7 _ v hbase)))))))
  set y := spreadStep 0 (spreadStep 1 (spreadStep 2 (spreadStep 3
    (spreadStep 4 (spreadStep 5 (spreadStep 6 (spreadStep 7 (all256 ^^^ v))))))))
  have hval_lt : (if i < 256 then (if v.testBit i then 0 else 2) else 0) < 2 ^ 10 := by
    split_ifs <;> decide
  change lane 10 (y <<< 1) i = _
  rw [lane_eq_iff 10 _ i _ hval_lt]
  intro b hb
  rw [Nat.testBit_shiftLeft]
  cases b with
  | zero =>
    simp only [add_zero]
    by_cases h1 : 1 ≤ 10 * i
    · rw [h0 (10 * i - 1)]
      have hmod : (10 * i - 1) % 10 = 9 := by omega
      have hnot : ¬ ((10 * i - 1) % 10 < 1) := by omega
      simp only [pow_zero, mul_one, hnot, decide_false, Bool.and_false, Bool.false_and]
      split_ifs <;> simp
    · simp only [h1, decide_false, Bool.false_and]
      split_ifs <;> simp
  | succ b =>
    have hge : 1 ≤ 10 * i + (b + 1) := by omega
    have hsub : 10 * i + (b + 1) - 1 = 10 * i + b := by omega
    simp only [hge, decide_true, Bool.true_and, hsub]
    rw [h0 (10 * i + b)]
    have hdiv : (10 * i + b) / 10 = i := by
      rw [Nat.mul_add_div (by decide : 0 < 10), Nat.div_eq_of_lt (by omega : b < 10), add_zero]
    have hmod : (10 * i + b) % 10 = b := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : b < 10)]
    simp only [pow_zero, mul_one, Nat.sub_zero, hdiv, hmod]
    cases b with
    | zero =>
      simp only [zero_lt_one, decide_true, Bool.and_true, add_zero]
      by_cases hi : i < 256
      · simp only [hi, show i < 2 ^ 8 from hi, decide_true, Bool.true_and, ↓reduceIte]
        cases v.testBit i <;> decide
      · simp [hi]
    | succ b =>
      have hnot : ¬ (b + 1 < 1) := by omega
      simp only [hnot, decide_false, Bool.and_false, Bool.false_and]
      split_ifs
      · simp
      · symm
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      · simp

/-- Exact 10-bit lane specification of `lowMask10 k` for `k < 8`. -/
theorem lane_lowMask10 (k : ℕ) (hk : k < 8) (i : ℕ) :
    lane 10 (lowMask10 k) i = if i < 256 ∧ !i.testBit k then 1023 else 0 :=
  lane_repBits_even 10 k 1023 (by decide) hk (by decide) i

/-- Exact 10-bit lane specification of `biasMask10 k` for `k < 8`. -/
theorem lane_biasMask10 (k : ℕ) (hk : k < 8) (i : ℕ) :
    lane 10 (biasMask10 k) i = if i < 256 ∧ !i.testBit k then 2 ^ (k + 1) else 0 :=
  lane_repBits_even 10 k (2 ^ (k + 1)) (by decide) hk
    (Nat.pow_lt_pow_right (by decide) (by omega)) i

/-- Single butterfly stage `k < 8` of the 10-bit-lane SWAR Fast Walsh–Hadamard Transform. -/
@[expose] def swarStep (k : Fin 8) (x : ℕ) : ℕ :=
  let sh := 10 * 2 ^ k.val
  let m := lm10 k
  let c := bm10 k
  let l := x &&& m
  let r := (x >>> sh) &&& m
  (l + r) + ((l + c - r) <<< sh)

/-- Iterative `k`-stage SWAR FWHT helper for inductive verification. -/
private def swarFwhtIter (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => if hk : k < 8 then swarStep ⟨k, hk⟩ (swarFwhtIter x k) else swarFwhtIter x k

/-- Full 8-stage 10-bit-lane SWAR Fast Walsh–Hadamard Transform. -/
@[expose] def swarFwht (x : ℕ) : ℕ :=
  let x := swarStep 0 x
  let x := swarStep 1 x
  let x := swarStep 2 x
  let x := swarStep 3 x
  let x := swarStep 4 x
  let x := swarStep 5 x
  let x := swarStep 6 x
  swarStep 7 x

private theorem swarFwht_eq_iter (x : ℕ) : swarFwht x = swarFwhtIter x 8 := rfl

/-- Exact lanewise effect of `swarStep k` under the stage-`k` bounded-lane invariant. -/
theorem lane_swarStep (k : Fin 8) (x : ℕ)
    (hle : ∀ i < 256, lane 10 x i ≤ 2 ^ (k.val + 1))
    (i : ℕ) :
    lane 10 (swarStep k x) i =
      if i < 256 then
        if !i.testBit k.val then lane 10 x i + lane 10 x (i + 2 ^ k.val)
        else lane 10 x (i - 2 ^ k.val) + 2 ^ (k.val + 1) - lane 10 x i
      else 0 := by
  have hlm : lm10 k = lowMask10 k.val := by fin_cases k <;> rfl
  have hbm : bm10 k = biasMask10 k.val := by fin_cases k <;> rfl
  have hstep_eq : swarStep k x =
      ((x &&& lowMask10 k.val) + ((x >>> (10 * 2 ^ k.val)) &&& lowMask10 k.val)) +
      (((x &&& lowMask10 k.val) + biasMask10 k.val -
        ((x >>> (10 * 2 ^ k.val)) &&& lowMask10 k.val)) <<< (10 * 2 ^ k.val)) := by
    simp [swarStep, hlm, hbm]
  rw [hstep_eq]
  set sh := 10 * 2 ^ k.val
  set m := lowMask10 k.val
  set c := biasMask10 k.val
  set l := x &&& m
  set r := (x >>> sh) &&& m
  have hl_lane : ∀ j, lane 10 l j = if j < 256 ∧ !j.testBit k.val then lane 10 x j else 0 := by
    intro j; rw [lane_land, lane_lowMask10 k.val k.isLt j]
    split_ifs
    · exact land_full_mask 10 (lane 10 x j) (lane_lt 10 x j)
    · simp
  have hr_lane : ∀ j, lane 10 r j =
      if j < 256 ∧ !j.testBit k.val then lane 10 x (j + 2 ^ k.val) else 0 := by
    intro j; rw [lane_land, lane_shiftRight, lane_lowMask10 k.val k.isLt j]
    split_ifs
    · exact land_full_mask 10 _ (lane_lt 10 x _)
    · simp
  have hc_lane : ∀ j, lane 10 c j =
      if j < 256 ∧ !j.testBit k.val then 2 ^ (k.val + 1) else 0 :=
    lane_biasMask10 k.val k.isLt
  have hpow_le : 2 ^ (k.val + 1) ≤ 256 := by
    calc 2 ^ (k.val + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 256 := rfl
  have hj_plus : ∀ j, j < 256 → !j.testBit k.val = true → j + 2 ^ k.val < 256 := by
    intro j hj hnb
    have hbit0 : j.testBit k.val = false := by
      cases hb : j.testBit k.val
      · rfl
      · rw [hb] at hnb; exact absurd hnb Bool.false_ne_true
    have h2k : 2 ^ k.val < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) k.isLt
    rw [← xor_two_pow_of_testBit_false hbit0]
    exact Nat.xor_lt_two_pow (show j < 2 ^ 8 from hj) h2k
  have hlr_lt : ∀ j, lane 10 l j + lane 10 r j < 2 ^ 10 := by
    intro j; rw [hl_lane j, hr_lane j]
    split_ifs with hcond
    · have h1 := hle j hcond.1
      have h2 := hle (j + 2 ^ k.val) (hj_plus j hcond.1 hcond.2)
      omega
    · decide
  have hlc_lt : ∀ j, lane 10 l j + lane 10 c j < 2 ^ 10 := by
    intro j; rw [hl_lane j, hc_lane j]
    split_ifs with hcond
    · have h1 := hle j hcond.1; omega
    · decide
  have hr_le_lc : ∀ j, lane 10 r j ≤ lane 10 (l + c) j := by
    intro j; rw [lane_add 10 l c hlc_lt j, hl_lane j, hc_lane j, hr_lane j]
    split_ifs with hcond
    · have h2 := hle (j + 2 ^ k.val) (hj_plus j hcond.1 hcond.2); omega
    · exact le_rfl
  have hdiff_lane : ∀ j, lane 10 (l + c - r) j =
      if j < 256 ∧ !j.testBit k.val then
        lane 10 x j + 2 ^ (k.val + 1) - lane 10 x (j + 2 ^ k.val)
      else 0 := by
    intro j
    rw [lane_sub 10 (l + c) r (by decide) hr_le_lc j, lane_add 10 l c hlc_lt j,
      hl_lane j, hc_lane j, hr_lane j]
    split_ifs <;> simp
  have hsh_lane : ∀ j, lane 10 ((l + c - r) <<< sh) j =
      if j < 256 ∧ j.testBit k.val then
        lane 10 x (j - 2 ^ k.val) + 2 ^ (k.val + 1) - lane 10 x j
      else 0 := by
    intro j
    rw [lane_shiftLeft, hdiff_lane (j - 2 ^ k.val)]
    by_cases hcond : j < 256 ∧ j.testBit k.val
    · rcases hcond with ⟨hj, hbit⟩
      have hge : 2 ^ k.val ≤ j := by
        by_contra hlt
        have := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt)
        simp [hbit] at this
      have hsub_lt : j - 2 ^ k.val < 256 := lt_of_le_of_lt (Nat.sub_le _ _) hj
      have hsub_bit : (j - 2 ^ k.val).testBit k.val = false := by
        rw [testBit_sub_two_pow hge, hbit]; rfl
      simp only [Nat.not_lt.mpr hge, ↓reduceIte, hsub_lt, hsub_bit, Bool.not_false, and_self,
        Nat.sub_add_cancel hge, hj, hbit]
    · simp only [hcond, ↓reduceIte]
      split_ifs with hlt hsub
      · rfl
      · rcases hsub with ⟨hsub_lt, hsub_nb⟩
        have hge : 2 ^ k.val ≤ j := Nat.le_of_not_lt hlt
        have hsub_bit : (j - 2 ^ k.val).testBit k.val = false := by
          cases hb : (j - 2 ^ k.val).testBit k.val
          · rfl
          · rw [hb] at hsub_nb; exact absurd hsub_nb Bool.false_ne_true
        have hbit : j.testBit k.val = true := by
          have hsub_eq := testBit_sub_two_pow hge
          rw [hsub_bit] at hsub_eq
          cases hjbit : j.testBit k.val
          · rw [hjbit] at hsub_eq; exact absurd hsub_eq Bool.false_ne_true
          · rfl
        have hj256 : j < 256 := by
          have hplus := hj_plus (j - 2 ^ k.val) hsub_lt hsub_nb
          rwa [Nat.sub_add_cancel hge] at hplus
        exact absurd ⟨hj256, hbit⟩ hcond
      · rfl
  have hfinal_lt : ∀ j, lane 10 (l + r) j + lane 10 ((l + c - r) <<< sh) j < 2 ^ 10 := by
    intro j
    rw [lane_add 10 l r hlr_lt j, hl_lane j, hr_lane j, hsh_lane j]
    by_cases hj : j < 256
    · cases hbit : j.testBit k.val
      · have h1 := hle j hj
        have h2 := hle (j + 2 ^ k.val) (hj_plus j hj (by simp [hbit]))
        simp only [hj, Bool.not_false, Bool.false_eq_true, and_self, and_false, ↓reduceIte,
          add_zero]
        omega
      · have hge : 2 ^ k.val ≤ j := by
          by_contra hlt
          have := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt)
          simp [hbit] at this
        have h1 := hle (j - 2 ^ k.val) (lt_of_le_of_lt (Nat.sub_le _ _) hj)
        simp only [hj, Bool.not_true, Bool.false_eq_true, and_false, and_self, ↓reduceIte,
          zero_add]
        omega
    · simp [hj]
  rw [lane_add 10 (l + r) ((l + c - r) <<< sh) hfinal_lt i, lane_add 10 l r hlr_lt i,
    hl_lane i, hr_lane i, hsh_lane i]
  by_cases hi : i < 256
  · cases hbit : i.testBit k.val <;> simp [hi]
  · simp [hi]

/-- Partial dot product on the first `k` coordinates of `a, x : BitString 8`. -/
private def partialDot (k : ℕ) (a x : BitString 8) : Bool :=
  (Finset.univ.filter (fun j : Fin 8 ↦ j.val < k ∧ a j = true ∧ x j = true)).card % 2 == 1

/-- Partial Walsh sum over the first `k` coordinates of `f : BooleanFunction 8`. -/
private def partialWalsh (f : BooleanFunction 8) (k : ℕ) (a : BitString 8) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x : BitString 8 ↦ ∀ j : Fin 8, k ≤ j.val → x j = a j),
    if f x ^^ partialDot k a x then (-1 : ℤ) else 1

private theorem partialDot_eight (a x : BitString 8) : partialDot 8 a x = (a ⬝ᵥ x) := by
  have hfilt : Finset.univ.filter (fun j : Fin 8 ↦ j.val < 8 ∧ a j = true ∧ x j = true) =
      Finset.univ.filter (fun j : Fin 8 ↦ a j = true ∧ x j = true) := by
    ext j; simp
  have hdot : a ⬝ᵥ x = ∑ j : Fin 8, (a j && x j) := by
    change ∑ j : Fin 8, a j * x j = ∑ j : Fin 8, (a j && x j)
    refine Finset.sum_congr rfl fun j _ ↦ Bool.mul_eq_and (a j) (x j)
  rw [partialDot, hfilt, hdot]
  have hsum : ∀ (S : Finset (Fin 8)),
      (∑ j ∈ S, (a j && x j)) =
        decide ((S.filter (fun j ↦ a j = true ∧ x j = true)).card % 2 = 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert j S hjs ih =>
      rw [Finset.sum_insert hjs, Finset.filter_insert]
      by_cases hax : a j = true ∧ x j = true
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hax h),
          Finset.card_insert_of_notMem (by simp [hjs]), ih]
        simp only [hax.1, hax.2, Bool.and_self, Bool.add_eq_xor]
        cases hmod : (Finset.filter (fun j ↦ a j = true ∧ x j = true) S).card % 2 with
        | zero =>
          have : ((Finset.filter (fun j ↦ a j = true ∧ x j = true) S).card + 1) % 2 = 1 := by
            omega
          simp [this]
        | succ m =>
          have hlt := Nat.mod_lt (Finset.filter (fun j ↦ a j = true ∧ x j = true) S).card
            (by decide : 0 < 2)
          have hm : m = 0 := by omega
          subst hm
          have : ((Finset.filter (fun j ↦ a j = true ∧ x j = true) S).card + 1) % 2 = 0 := by
            omega
          simp [this]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hax), ih]
        have hfalse : (a j && x j) = false := by
          cases ha : a j <;> cases hx : x j <;> simp_all
        simp [hfalse, Bool.add_eq_xor]
  rw [hsum Finset.univ]
  cases hmod : (Finset.univ.filter (fun j : Fin 8 ↦ a j = true ∧ x j = true)).card % 2 with
  | zero => decide
  | succ m =>
    have hlt := Nat.mod_lt (Finset.univ.filter (fun j : Fin 8 ↦ a j = true ∧ x j = true)).card
      (by decide : 0 < 2)
    have hm : m = 0 := by omega
    subst hm; decide

/-- **Soundness of `swarFwht ∘ spread10`**: for any `f : BooleanFunction 8` and `v < 2 ^ 256`
encoding `f`, lane `equivFin 8 a` of `swarFwht (spread10 v)` equals `walshSum f a + 256`. -/
theorem lane_swarFwht_spread10 (f : BooleanFunction 8) (v : ℕ) (hvlt : v < 2 ^ 256)
    (hv : ∀ x : BitString 8, v.testBit (BitString.equivFin 8 x : ℕ) = f x) :
    (∀ i < 256, lane 10 (swarFwht (spread10 v)) i ≤ 512) ∧
    (∀ i, 256 ≤ i → lane 10 (swarFwht (spread10 v)) i = 0) ∧
    (∀ a : BitString 8,
      (lane 10 (swarFwht (spread10 v)) (BitString.equivFin 8 a : ℕ) : ℤ) - 256 =
        walshSum f a) := by
  have hinv : ∀ k ≤ 8,
      (∀ i < 256, lane 10 (swarFwhtIter (spread10 v) k) i ≤ 2 ^ (k + 1)) ∧
      (∀ i, 256 ≤ i → lane 10 (swarFwhtIter (spread10 v) k) i = 0) ∧
      (∀ a : BitString 8,
        (lane 10 (swarFwhtIter (spread10 v) k) (BitString.equivFin 8 a : ℕ) : ℤ) - (2 : ℤ) ^ k =
          partialWalsh f k a) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun a ↦ ?_⟩
      · rw [swarFwhtIter, lane_spread10 v hvlt i]
        simp only [hi, ↓reduceIte]; split_ifs <;> decide
      · rw [swarFwhtIter, lane_spread10 v hvlt i]
        simp [Nat.not_lt.mpr hi]
      · rw [swarFwhtIter, lane_spread10 v hvlt _]
        have ha_lt : (BitString.equivFin 8 a : ℕ) < 256 := (BitString.equivFin 8 a).isLt
        simp only [ha_lt, ↓reduceIte, hv a]
        have hfilt : Finset.univ.filter (fun x : BitString 8 ↦
            ∀ j : Fin 8, 0 ≤ j.val → x j = a j) = {a} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ funext fun j ↦ h j (Nat.zero_le _), fun h ↦ by subst h; intro _ _; rfl⟩
        have hdot0 : partialDot 0 a a = false := by
          simp [partialDot]
        rw [partialWalsh, hfilt, Finset.sum_singleton, hdot0, Bool.xor_false]
        cases f a <;> norm_num
    | succ k ih =>
      obtain ⟨hle_prev, _, heq_prev⟩ := ih (Nat.le_of_succ_le hk)
      have hk8 : k < 8 := hk
      have hiter_step : swarFwhtIter (spread10 v) (k + 1) =
          swarStep ⟨k, hk8⟩ (swarFwhtIter (spread10 v) k) := by
        simp [swarFwhtIter, hk8]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun a ↦ ?_⟩
      · rw [hiter_step, lane_swarStep ⟨k, hk8⟩ (swarFwhtIter (spread10 v) k) hle_prev i]
        simp only [hi, ↓reduceIte]
        cases hbit : i.testBit k
        · simp only [Bool.not_false, ↓reduceIte]
          have h2k : 2 ^ k < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) hk8
          have hplus : i + 2 ^ k < 256 := by
            rw [← xor_two_pow_of_testBit_false hbit]
            exact Nat.xor_lt_two_pow (show i < 2 ^ 8 from hi) h2k
          have h1 := hle_prev i hi
          have h2 := hle_prev (i + 2 ^ k) hplus
          rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pow_succ]
          omega
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have h1 := hle_prev (i - 2 ^ k) (lt_of_le_of_lt (Nat.sub_le _ _) hi)
          rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pow_succ]
          omega
      · rw [hiter_step, lane_swarStep ⟨k, hk8⟩ (swarFwhtIter (spread10 v) k) hle_prev i]
        simp [Nat.not_lt.mpr hi]
      · rw [hiter_step, lane_swarStep ⟨k, hk8⟩ (swarFwhtIter (spread10 v) k) hle_prev _,
          testBit_equivFin8 a ⟨k, hk8⟩]
        have ha_lt : (BitString.equivFin 8 a : ℕ) < 256 := (BitString.equivFin 8 a).isLt
        simp only [ha_lt, ↓reduceIte]
        set a0 := Function.update a ⟨k, hk8⟩ false
        set a1 := Function.update a ⟨k, hk8⟩ true
        have hsplit : partialWalsh f (k + 1) a =
            if a ⟨k, hk8⟩ then partialWalsh f k a0 - partialWalsh f k a1
            else partialWalsh f k a0 + partialWalsh f k a1 := by
          rw [partialWalsh, partialWalsh, partialWalsh]
          have hunion :
              Finset.univ.filter (fun x : BitString 8 ↦ ∀ j : Fin 8, k + 1 ≤ j.val → x j = a j) =
              Finset.univ.filter (fun x : BitString 8 ↦ ∀ j : Fin 8, k ≤ j.val → x j = a0 j) ∪
              Finset.univ.filter (fun x : BitString 8 ↦ ∀ j : Fin 8, k ≤ j.val → x j = a1 j) := by
            ext x
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h
              cases hxk : x ⟨k, hk8⟩
              · left; intro j hj
                by_cases hjk : j = ⟨k, hk8⟩
                · subst hjk; simp [a0, hxk]
                · rw [show a0 j = a j from Function.update_of_ne hjk _ _]
                  exact h j (by have : j.val ≠ k := fun c ↦ hjk (Fin.ext c); omega)
              · right; intro j hj
                by_cases hjk : j = ⟨k, hk8⟩
                · subst hjk; simp [a1, hxk]
                · rw [show a1 j = a j from Function.update_of_ne hjk _ _]
                  exact h j (by have : j.val ≠ k := fun c ↦ hjk (Fin.ext c); omega)
            · rintro (h | h) j hj
              · have hne : j ≠ ⟨k, hk8⟩ := fun c ↦ by subst c; dsimp at hj; omega
                simpa [a0, Function.update_of_ne hne] using h j (by omega)
              · have hne : j ≠ ⟨k, hk8⟩ := fun c ↦ by subst c; dsimp at hj; omega
                simpa [a1, Function.update_of_ne hne] using h j (by omega)
          have hdisj : Disjoint
              (Finset.univ.filter (fun x : BitString 8 ↦ ∀ j : Fin 8, k ≤ j.val → x j = a0 j))
              (Finset.univ.filter (fun x : BitString 8 ↦ ∀ j : Fin 8, k ≤ j.val → x j = a1 j)) := by
            rw [Finset.disjoint_filter]
            intro x _ h0 h1
            have c0 := h0 ⟨k, hk8⟩ le_rfl
            have c1 := h1 ⟨k, hk8⟩ le_rfl
            simp only [a0, a1, Function.update_self] at c0 c1
            rw [c0] at c1
            exact Bool.false_ne_true c1
          rw [hunion, Finset.sum_union hdisj]
          have hdot_step : ∀ x : BitString 8,
              partialDot (k + 1) a x = (partialDot k a x ^^ (a ⟨k, hk8⟩ && x ⟨k, hk8⟩)) := by
            intro x
            have hfeq :
                Finset.univ.filter (fun j : Fin 8 ↦ j.val < k + 1 ∧ a j = true ∧ x j = true) =
                (if a ⟨k, hk8⟩ = true ∧ x ⟨k, hk8⟩ = true then
                  insert ⟨k, hk8⟩
                    (Finset.univ.filter (fun j : Fin 8 ↦ j.val < k ∧ a j = true ∧ x j = true))
                else
                  Finset.univ.filter (fun j : Fin 8 ↦ j.val < k ∧ a j = true ∧ x j = true)) := by
              split_ifs with hboth
              · ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · intro ⟨hj, haj, hxj⟩
                  by_cases hjk : j.val = k
                  · left; exact Fin.ext hjk
                  · right; exact ⟨by omega, haj, hxj⟩
                · rintro (rfl | ⟨hj, haj, hxj⟩)
                  · exact ⟨Nat.lt_succ_self k, hboth.1, hboth.2⟩
                  · exact ⟨by omega, haj, hxj⟩
              · ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro ⟨hj, haj, hxj⟩
                  have hjk : j.val ≠ k := fun c ↦ by
                    have hjeq : j = ⟨k, hk8⟩ := Fin.ext c
                    subst hjeq; exact hboth ⟨haj, hxj⟩
                  exact ⟨by omega, haj, hxj⟩
                · intro ⟨hj, haj, hxj⟩; exact ⟨by omega, haj, hxj⟩
            rw [partialDot, partialDot, hfeq]
            have hnotmem : (⟨k, hk8⟩ : Fin 8) ∉
                Finset.univ.filter (fun j : Fin 8 ↦ j.val < k ∧ a j = true ∧ x j = true) := by
              simp
            split_ifs with hboth
            · rw [Finset.card_insert_of_notMem hnotmem]
              simp only [hboth.1, hboth.2, Bool.and_self, Bool.xor_true]
              cases hmod : (Finset.univ.filter
                  (fun j : Fin 8 ↦ j.val < k ∧ a j = true ∧ x j = true)).card % 2 with
              | zero =>
                have : ((Finset.univ.filter
                    (fun j : Fin 8 ↦ j.val < k ∧ a j = true ∧ x j = true)).card + 1) % 2 = 1 := by
                  omega
                simp [this]
              | succ m =>
                have hlt := Nat.mod_lt (Finset.univ.filter
                    (fun j : Fin 8 ↦ j.val < k ∧ a j = true ∧ x j = true)).card (by decide : 0 < 2)
                have hm : m = 0 := by omega
                subst hm
                have : ((Finset.univ.filter
                    (fun j : Fin 8 ↦ j.val < k ∧ a j = true ∧ x j = true)).card + 1) % 2 = 0 := by
                  omega
                simp [this]
            · have hfalse : (a ⟨k, hk8⟩ && x ⟨k, hk8⟩) = false := by
                cases ha' : a ⟨k, hk8⟩ <;> cases hx' : x ⟨k, hk8⟩ <;> simp_all
              simp [hfalse]
          have hdot_upd : ∀ (b : Bool) (x : BitString 8),
              partialDot k (Function.update a ⟨k, hk8⟩ b) x = partialDot k a x := by
            intro b x
            have hfeq :
                Finset.univ.filter
                  (fun j : Fin 8 ↦ j.val < k ∧ Function.update a ⟨k, hk8⟩ b j = true ∧ x j = true) =
                Finset.univ.filter (fun j : Fin 8 ↦ j.val < k ∧ a j = true ∧ x j = true) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro ⟨hj, ha', hx'⟩
                have hne : j ≠ ⟨k, hk8⟩ := fun c ↦ by subst c; dsimp at hj; omega
                rw [Function.update_of_ne hne] at ha'
                exact ⟨hj, ha', hx'⟩
              · intro ⟨hj, ha', hx'⟩
                have hne : j ≠ ⟨k, hk8⟩ := fun c ↦ by subst c; dsimp at hj; omega
                rw [Function.update_of_ne hne]
                exact ⟨hj, ha', hx'⟩
            simp only [partialDot, hfeq]
          have hs0 :
              ∑ x ∈ Finset.univ.filter (fun x : BitString 8 ↦ ∀ j : Fin 8, k ≤ j.val → x j = a0 j),
                (if f x ^^ partialDot (k + 1) a x then (-1 : ℤ) else 1) =
              ∑ x ∈ Finset.univ.filter (fun x : BitString 8 ↦ ∀ j : Fin 8, k ≤ j.val → x j = a0 j),
                (if f x ^^ partialDot k a0 x then (-1 : ℤ) else 1) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxk : x ⟨k, hk8⟩ = false := by
              simpa [a0] using (Finset.mem_filter.mp hx).2 ⟨k, hk8⟩ le_rfl
            rw [hdot_step, hxk, Bool.and_false, Bool.xor_false, hdot_upd]
          rw [hs0]
          cases ha : a ⟨k, hk8⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            congr 1
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [hdot_step, ha, Bool.false_and, Bool.xor_false, hdot_upd]
          · simp only [↓reduceIte, sub_eq_add_neg, ← Finset.sum_neg_distrib]
            congr 1
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxk : x ⟨k, hk8⟩ = true := by
              simpa [a1] using (Finset.mem_filter.mp hx).2 ⟨k, hk8⟩ le_rfl
            rw [hdot_step, ha, hxk, Bool.and_true, hdot_upd]
            cases f x <;> cases partialDot k a x <;> decide
        rw [hsplit]
        cases ha : a ⟨k, hk8⟩
        · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          have ha0 : a0 = a := by funext j; by_cases h : j = ⟨k, hk8⟩ <;> simp [a0, h, ha]
          have ha1_val : (BitString.equivFin 8 a1 : ℕ) = (BitString.equivFin 8 a : ℕ) + 2 ^ k := by
            rw [equivFin8_update_true, ha]; simp
          rw [← ha1_val, Nat.cast_add]
          have h0 := heq_prev a0
          have h1 := heq_prev a1
          rw [ha0] at h0 ⊢
          have h2k : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
          linarith
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have ha1 : a1 = a := by funext j; by_cases h : j = ⟨k, hk8⟩ <;> simp [a1, h, ha]
          have ha0_val : (BitString.equivFin 8 a0 : ℕ) = (BitString.equivFin 8 a : ℕ) - 2 ^ k := by
            rw [equivFin8_update_false, ha]; simp
          rw [← ha0_val]
          have h0 := heq_prev a0
          have h1 := heq_prev a1
          rw [ha1] at h1 ⊢
          have hle_sub : lane 10 (swarFwhtIter (spread10 v) k) (BitString.equivFin 8 a : ℕ) ≤
              lane 10 (swarFwhtIter (spread10 v) k) (BitString.equivFin 8 a0 : ℕ) +
                2 ^ (k + 1) := by
            have := hle_prev (BitString.equivFin 8 a : ℕ) (BitString.equivFin 8 a).isLt
            omega
          rw [Nat.cast_sub hle_sub, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
          linarith
  obtain ⟨hle8, hhi8, heq8⟩ := hinv 8 le_rfl
  rw [swarFwht_eq_iter]
  refine ⟨hle8, hhi8, fun a ↦ ?_⟩
  rw [show (256 : ℤ) = (2 : ℤ) ^ 8 by norm_num, heq8 a, partialWalsh, walshSum_eq_sum]
  have huniv : Finset.univ.filter (fun x : BitString 8 ↦ ∀ j : Fin 8, 8 ≤ j.val → x j = a j) =
      Finset.univ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro j hj; exact absurd hj (Nat.not_le.mpr j.isLt)
  rw [huniv]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [partialDot_eight]

/-- One-operation bitwise bound verifier for a 10-bit-lane Walsh spectrum (`B < 256`). -/
@[expose] def checkWalshBound (B w : ℕ) : Bool :=
  let upPad := (255 - B) * ones10
  let loPad := (256 + B) * ones10
  (((w + upPad) &&& hiBit10) == 0) && (((w + loPad) &&& hiBit10) == hiBit10)

/-- **Soundness of `checkWalshBound`**: if `checkWalshBound B w = true` for `B < 256` and `w`
has all `256` lanes in `[0, 512]` (and `0` above), then `|(lane 10 w i : ℤ) - 256| ≤ B` for all
`i < 256`. -/
theorem natAbs_le_of_checkWalshBound (B w : ℕ) (hB : B < 256)
    (hle : ∀ i < 256, lane 10 w i ≤ 512)
    (hhi : ∀ i, 256 ≤ i → lane 10 w i = 0)
    (hchk : checkWalshBound B w = true) (i : ℕ) (hi : i < 256) :
    ((lane 10 w i : ℤ) - 256).natAbs ≤ B := by
  simp only [checkWalshBound, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hup, hlo⟩
  have hup_pad : ∀ j, lane 10 ((255 - B) * ones10) j = if j < 256 then 255 - B else 0 :=
    lane_mul_repBits_one 10 (255 - B) (by decide) (by omega)
  have hlo_pad : ∀ j, lane 10 ((256 + B) * ones10) j = if j < 256 then 256 + B else 0 :=
    lane_mul_repBits_one 10 (256 + B) (by decide) (by omega)
  have hhib : ∀ j, lane 10 hiBit10 j = if j < 256 then 512 else 0 :=
    lane_repBits_const 10 512 (by decide) (by decide)
  have hup_lt : ∀ j, lane 10 w j + lane 10 ((255 - B) * ones10) j < 2 ^ 10 := fun j ↦ by
    rw [hup_pad j]
    split_ifs with hj
    · have := hle j hj; omega
    · rw [hhi j (Nat.le_of_not_lt hj)]; decide
  have hlo_lt : ∀ j, lane 10 w j + lane 10 ((256 + B) * ones10) j < 2 ^ 10 := fun j ↦ by
    rw [hlo_pad j]
    split_ifs with hj
    · have := hle j hj; omega
    · rw [hhi j (Nat.le_of_not_lt hj)]; decide
  have hup_i : (lane 10 w i + (255 - B)) &&& 512 = 0 := by
    have h := congrArg (fun z ↦ lane 10 z i) hup
    rw [lane_land, lane_add 10 _ _ hup_lt i, hup_pad i, hhib i, lane_zero] at h
    simpa [hi] using h
  have hlo_i : (lane 10 w i + (256 + B)) &&& 512 = 512 := by
    have h := congrArg (fun z ↦ lane 10 z i) hlo
    rw [lane_land, lane_add 10 _ _ hlo_lt i, hlo_pad i, hhib i] at h
    simpa [hi] using h
  have hbit9 : ∀ u < 1024, (u &&& 512 = 0 → u < 512) ∧ (u &&& 512 = 512 → 512 ≤ u) := by
    intro u hu
    have htb : (u &&& 512).testBit 9 = u.testBit 9 := by
      rw [Nat.testBit_and, show (512 : ℕ) = 2 ^ 9 from rfl, Nat.testBit_two_pow_self, Bool.and_true]
    have hdiv : u.testBit 9 = decide (512 ≤ u) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 9 : ℕ) = 512 from rfl]
      by_cases h5 : 512 ≤ u
      · have : u / 512 = 1 := by omega
        simp [h5, this]
      · have : u / 512 = 0 := by omega
        simp [h5, this]
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · have hb := congrArg (fun z ↦ z.testBit 9) h0
      rw [htb, hdiv, Nat.zero_testBit] at hb
      by_contra hge
      have : 512 ≤ u := Nat.le_of_not_lt hge
      simp [this] at hb
    · have hb := congrArg (fun z ↦ z.testBit 9) h1
      rw [htb, hdiv, show (512 : ℕ).testBit 9 = true from by decide] at hb
      exact of_decide_eq_true hb
  have h1 : lane 10 w i + (255 - B) < 512 := (hbit9 _ (by have := hle i hi; omega)).1 hup_i
  have h2 : 512 ≤ lane 10 w i + (256 + B) := (hbit9 _ (by have := hle i hi; omega)).2 hlo_i
  omega

/-- Linear combination (XOR) of 8 coordinate 256-bit truth tables according to mask `b`. -/
@[expose] def maskVec (v : Fin 8 → ℕ) (b : ℕ) : ℕ :=
  (if (b &&& 1) != 0 then v 0 else 0) ^^^
  (if (b &&& 2) != 0 then v 1 else 0) ^^^
  (if (b &&& 4) != 0 then v 2 else 0) ^^^
  (if (b &&& 8) != 0 then v 3 else 0) ^^^
  (if (b &&& 16) != 0 then v 4 else 0) ^^^
  (if (b &&& 32) != 0 then v 5 else 0) ^^^
  (if (b &&& 64) != 0 then v 6 else 0) ^^^
  (if (b &&& 128) != 0 then v 7 else 0)

/-- `maskVec v b` stays strictly below `2 ^ 256` whenever each `v j < 2 ^ 256`. -/
theorem maskVec_lt (v : Fin 8 → ℕ) (hv : ∀ j, v j < 2 ^ 256) (b : ℕ) :
    maskVec v b < 2 ^ 256 := by
  have hterm : ∀ j : Fin 8, ∀ c : Bool, (if c then v j else 0) < 2 ^ 256 := fun j c ↦ by
    cases c <;> [exact Nat.two_pow_pos 256; exact hv j]
  unfold maskVec
  repeat' apply Nat.xor_lt_two_pow
  all_goals apply hterm

/-- Bit `equivFin 8 x` of `maskVec v (equivFin 8 b)` equals `sboxComponent S b x`. -/
theorem maskVec_testBit_eq_sboxComponent (S : SBox 8 8) (v : Fin 8 → ℕ)
    (hv : ∀ j : Fin 8, ∀ x : BitString 8,
      (v j).testBit (BitString.equivFin 8 x : ℕ) = sboxCoord S j x)
    (b x : BitString 8) :
    (maskVec v (BitString.equivFin 8 b : ℕ)).testBit (BitString.equivFin 8 x : ℕ) =
      sboxComponent S b x := by
  have hbit : ∀ j : Fin 8,
      (((BitString.equivFin 8 b : ℕ) &&& 2 ^ j.val) != 0) = b j := by
    intro j
    rw [← testBit_equivFin8 b j]
    cases htb : (BitString.equivFin 8 b : ℕ).testBit j.val
    · have h0 : (BitString.equivFin 8 b : ℕ) &&& 2 ^ j.val = 0 := by
        apply Nat.eq_of_testBit_eq; intro t
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases ht : j.val = t
        · subst ht; simp [htb]
        · simp [ht]
      simp [h0]
    · have hne : (BitString.equivFin 8 b : ℕ) &&& 2 ^ j.val ≠ 0 := by
        intro h0
        have := congrArg (fun z ↦ z.testBit j.val) h0
        rw [Nat.testBit_and, Nat.testBit_two_pow_self, htb, Nat.zero_testBit] at this
        exact Bool.false_ne_true this.symm
      simp [hne]
  have h0 : (((BitString.equivFin 8 b : ℕ) &&& 1) != 0) = b 0 := hbit 0
  have h1 : (((BitString.equivFin 8 b : ℕ) &&& 2) != 0) = b 1 := hbit 1
  have h2 : (((BitString.equivFin 8 b : ℕ) &&& 4) != 0) = b 2 := hbit 2
  have h3 : (((BitString.equivFin 8 b : ℕ) &&& 8) != 0) = b 3 := hbit 3
  have h4 : (((BitString.equivFin 8 b : ℕ) &&& 16) != 0) = b 4 := hbit 4
  have h5 : (((BitString.equivFin 8 b : ℕ) &&& 32) != 0) = b 5 := hbit 5
  have h6 : (((BitString.equivFin 8 b : ℕ) &&& 64) != 0) = b 6 := hbit 6
  have h7 : (((BitString.equivFin 8 b : ℕ) &&& 128) != 0) = b 7 := hbit 7
  simp only [maskVec, Nat.testBit_xor, h0, h1, h2, h3, h4, h5, h6, h7]
  have hdot : b ⬝ᵥ S x = ∑ j : Fin 8, (b j && S x j) := by
    change ∑ j : Fin 8, b j * S x j = ∑ j : Fin 8, (b j && S x j)
    refine Finset.sum_congr rfl fun j _ ↦ Bool.mul_eq_and (b j) (S x j)
  rw [sboxComponent_apply, hdot, Fin.sum_univ_eight]
  have ht : ∀ j : Fin 8,
      (if b j = true then v j else 0).testBit (BitString.equivFin 8 x : ℕ) =
        (b j && S x j) := fun j ↦ by
    cases hb : b j
    · simp
    · simp [hv j x, sboxCoord_apply]
  simp only [ht, Bool.add_eq_xor]

/-- Recursive worker for `checkAll255Walsh`, checking masks `1 .. k` with precomputed pads. -/
@[expose] def checkAll255WalshAux (v : Fin 8 → ℕ) (upPad loPad : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let w := swarFwht (spread10 (maskVec v (k + 1)))
    if (((w + upPad) &&& hiBit10) == 0) && (((w + loPad) &&& hiBit10) == hiBit10) then
      checkAll255WalshAux v upPad loPad k
    else false

/-- Exhaustively check `checkWalshBound B` over all `255` nonzero output masks `b = 1 .. 255`. -/
@[expose] def checkAll255Walsh (v : Fin 8 → ℕ) (B : ℕ) : Bool :=
  checkAll255WalshAux v ((255 - B) * ones10) ((256 + B) * ones10) 255

/-- **Master soundness theorem for `checkAll255Walsh`**: if `checkAll255Walsh v B = true`
(`B < 256`) for the coordinate bitvectors `v` of `S`, then `maxWalshAbs (sboxComponent S b) ≤ B`
for every nonzero output mask `b : BitString 8`. -/
theorem maxWalshAbs_le_of_checkAll255Walsh (S : SBox 8 8) (v : Fin 8 → ℕ) (B : ℕ) (hB : B < 256)
    (hvlt : ∀ j, v j < 2 ^ 256)
    (hv : ∀ j : Fin 8, ∀ x : BitString 8,
      (v j).testBit (BitString.equivFin 8 x : ℕ) = sboxCoord S j x)
    (hchk : checkAll255Walsh v B = true) (b : BitString 8) (hb : b ≠ 0) :
    maxWalshAbs (sboxComponent S b) ≤ B := by
  have hb_pos : 1 ≤ (BitString.equivFin 8 b : ℕ) := by
    by_contra h0
    have hval : (BitString.equivFin 8 b : ℕ) = 0 := by omega
    have h0' : (BitString.equivFin 8 (0 : BitString 8) : ℕ) = 0 := BitString.val_equivFin_false 8
    exact hb ((BitString.equivFin 8).injective (Fin.ext (hval.trans h0'.symm)))
  have hb_le : (BitString.equivFin 8 b : ℕ) ≤ 255 := by
    have := (BitString.equivFin 8 b).isLt; omega
  have hgo : ∀ m, checkAll255WalshAux v ((255 - B) * ones10) ((256 + B) * ones10) m = true →
      ∀ k, 1 ≤ k → k ≤ m → checkWalshBound B (swarFwht (spread10 (maskVec v k))) = true := by
    intro m
    induction m with
    | zero => intro _ k hk1 hk0; omega
    | succ m ih =>
      intro hm k hk1 hkm
      simp only [checkAll255WalshAux] at hm
      split_ifs at hm with hstep
      by_cases hEq : k = m + 1
      · subst hEq; exact hstep
      · exact ih hm k hk1 (by omega)
  have hmb : checkWalshBound B (swarFwht (spread10 (maskVec v (BitString.equivFin 8 b : ℕ)))) =
      true :=
    hgo 255 hchk _ hb_pos hb_le
  obtain ⟨hle8, hhi8, heq8⟩ := lane_swarFwht_spread10 (sboxComponent S b)
    (maskVec v (BitString.equivFin 8 b : ℕ)) (maskVec_lt v hvlt _)
    (maskVec_testBit_eq_sboxComponent S v hv b)
  rw [maxWalshAbs_le_iff]
  intro a
  rw [← heq8 a]
  exact natAbs_le_of_checkWalshBound B _ hB hle8 hhi8 hmb _ (BitString.equivFin 8 a).isLt

/-! ### 2. 8-Bit-Packed S-Box and 9-Bit-Lane SWAR DDT Histogram -/

/-- 256 lanes of `1` spaced by `9` bits. -/
@[expose] def ones9 : ℕ := repBits 9 8 1

/-- 256 lanes of `256` (the MSB of each 9-bit lane). -/
@[expose] def hiBit9 : ℕ := repBits 9 8 256

/-- 8-bit lane mask selecting all byte lanes `i < 256` whose `k`-th bit is `0`. -/
@[expose] def evBytes8 (k : ℕ) : ℕ :=
  repBits (8 * 2 ^ (k + 1)) (7 - k) (repBits 8 k 255)

/-- Cached `evBytes8` table for `k = 0 .. 7`. -/
@[expose] def evB8 : Fin 8 → ℕ
  | 0 => evBytes8 0 | 1 => evBytes8 1 | 2 => evBytes8 2 | 3 => evBytes8 3
  | 4 => evBytes8 4 | 5 => evBytes8 5 | 6 => evBytes8 6 | 7 => evBytes8 7

/-- Exact 8-bit lane specification of `evBytes8 k` for `k < 8`. -/
theorem lane_evBytes8 (k : ℕ) (hk : k < 8) (i : ℕ) :
    lane 8 (evBytes8 k) i = if i < 256 ∧ !i.testBit k then 255 else 0 :=
  lane_repBits_even 8 k 255 (by decide) hk (by decide) i

/-- Swap pairs of 8-bit byte lanes at stride `2 ^ k`. -/
@[expose] def flipBytes8Step (k : Fin 8) (v : ℕ) : ℕ :=
  let sh := 8 * 2 ^ k.val
  let ev := evB8 k
  ((v &&& ev) <<< sh) ||| ((v >>> sh) &&& ev)

/-- Exact 8-bit lane effect of `flipBytes8Step k`. -/
theorem lane_flipBytes8Step (k : Fin 8) (v : ℕ) (i : ℕ) :
    lane 8 (flipBytes8Step k v) i = if i < 256 then lane 8 v (i ^^^ 2 ^ k.val) else 0 := by
  have hev : evB8 k = evBytes8 k.val := by fin_cases k <;> rfl
  rw [flipBytes8Step, hev, lane_lor, lane_shiftLeft, lane_land, lane_land, lane_shiftRight,
    lane_evBytes8 k.val k.isLt i]
  by_cases hi : i < 256
  · simp only [hi, ↓reduceIte]
    cases hbit : i.testBit k.val
    · have hleft :
          (if i < 2 ^ k.val then 0
            else lane 8 v (i - 2 ^ k.val) &&& lane 8 (evBytes8 k.val) (i - 2 ^ k.val)) = 0 := by
        split_ifs with hlt
        · rfl
        · rw [lane_evBytes8 k.val k.isLt (i - 2 ^ k.val),
            testBit_sub_two_pow (Nat.le_of_not_lt hlt), hbit]
          simp
      rw [hleft, Nat.zero_or, xor_two_pow_of_testBit_false hbit]
      simp only [Bool.not_false, and_self, ↓reduceIte]
      exact land_full_mask 8 _ (lane_lt 8 v _)
    · have hge : 2 ^ k.val ≤ i := by
        by_contra hlt
        have := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt)
        simp [hbit] at this
      have hsub_lt : i - 2 ^ k.val < 256 := lt_of_le_of_lt (Nat.sub_le _ _) hi
      have hsub_bit : (i - 2 ^ k.val).testBit k.val = false := by
        rw [testBit_sub_two_pow hge, hbit]; rfl
      simp only [Nat.not_lt.mpr hge, ↓reduceIte, Bool.not_true, Bool.false_eq_true, and_false,
        Nat.and_zero, Nat.or_zero, lane_evBytes8 k.val k.isLt (i - 2 ^ k.val), hsub_lt,
        hsub_bit, Bool.not_false, and_self, xor_two_pow_of_testBit_true hbit]
      exact land_full_mask 8 _ (lane_lt 8 v _)
  · simp only [hi, false_and, ↓reduceIte, Nat.and_zero, Nat.or_zero]
    split_ifs with hlt
    · rfl
    · rw [lane_evBytes8 k.val k.isLt (i - 2 ^ k.val)]
      split_ifs with hcond
      · rcases hcond with ⟨hsub_lt, hsub_nb⟩
        have hge : 2 ^ k.val ≤ i := Nat.le_of_not_lt hlt
        have hsub_bit : (i - 2 ^ k.val).testBit k.val = false := by
          cases hb : (i - 2 ^ k.val).testBit k.val
          · rfl
          · rw [hb] at hsub_nb; exact absurd hsub_nb Bool.false_ne_true
        have h2k : 2 ^ k.val < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) k.isLt
        have hplus : i < 256 := by
          rw [← Nat.sub_add_cancel hge, ← xor_two_pow_of_testBit_false hsub_bit]
          exact Nat.xor_lt_two_pow (show i - 2 ^ k.val < 2 ^ 8 from hsub_lt) h2k
        exact absurd hplus hi
      · simp

/-- Iterative `k`-stage byte-lane permutation helper. -/
private def flipBytes8Iter (dx v : ℕ) : ℕ → ℕ
  | 0 => v
  | k + 1 =>
    if hk : k < 8 then
      if (dx &&& 2 ^ k) != 0 then flipBytes8Step ⟨k, hk⟩ (flipBytes8Iter dx v k)
      else flipBytes8Iter dx v k
    else flipBytes8Iter dx v k

/-- Permute all `256` byte lanes of `v` by XORing their indices with `dx < 256`. -/
@[expose] def flipBytes8 (dx v : ℕ) : ℕ :=
  let v := if (dx &&& 1) != 0 then flipBytes8Step 0 v else v
  let v := if (dx &&& 2) != 0 then flipBytes8Step 1 v else v
  let v := if (dx &&& 4) != 0 then flipBytes8Step 2 v else v
  let v := if (dx &&& 8) != 0 then flipBytes8Step 3 v else v
  let v := if (dx &&& 16) != 0 then flipBytes8Step 4 v else v
  let v := if (dx &&& 32) != 0 then flipBytes8Step 5 v else v
  let v := if (dx &&& 64) != 0 then flipBytes8Step 6 v else v
  if (dx &&& 128) != 0 then flipBytes8Step 7 v else v

private theorem flipBytes8_eq_iter (dx v : ℕ) : flipBytes8 dx v = flipBytes8Iter dx v 8 := rfl

/-- Exact 8-bit lane effect of `flipBytes8 dx v` for `dx < 256`. -/
theorem lane_flipBytes8 (dx : ℕ) (hdx : dx < 256) (v : ℕ) (i : ℕ) (hi : i < 256) :
    lane 8 (flipBytes8 dx v) i = lane 8 v (i ^^^ dx) := by
  have hinv : ∀ k ≤ 8, ∀ j < 256,
      lane 8 (flipBytes8Iter dx v k) j = lane 8 v (j ^^^ (dx % 2 ^ k)) := by
    intro k hk
    induction k with
    | zero => intro j _; simp [flipBytes8Iter, Nat.mod_one]
    | succ k ih =>
      intro j hj
      have hk8 : k < 8 := hk
      have hiter_step : flipBytes8Iter dx v (k + 1) =
          if (dx &&& 2 ^ k) != 0 then flipBytes8Step ⟨k, hk8⟩ (flipBytes8Iter dx v k)
          else flipBytes8Iter dx v k := by
        simp [flipBytes8Iter, hk8]
      have hbit : ((dx &&& 2 ^ k) != 0) = dx.testBit k := by
        cases htb : dx.testBit k
        · have h0 : dx &&& 2 ^ k = 0 := by
            apply Nat.eq_of_testBit_eq; intro t
            rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
            by_cases ht : k = t
            · subst ht; simp [htb]
            · simp [ht]
          simp [h0]
        · have hne : dx &&& 2 ^ k ≠ 0 := by
            intro h0
            have := congrArg (fun z ↦ z.testBit k) h0
            rw [Nat.testBit_and, Nat.testBit_two_pow_self, htb, Nat.zero_testBit] at this
            exact Bool.false_ne_true this.symm
          simp [hne]
      have hmod_step : dx % 2 ^ (k + 1) =
          if (dx &&& 2 ^ k) != 0 then (dx % 2 ^ k) ^^^ 2 ^ k else dx % 2 ^ k := by
        rw [hbit]
        apply Nat.eq_of_testBit_eq; intro t
        rw [Nat.testBit_mod_two_pow]
        cases htb : dx.testBit k
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_mod_two_pow]
          by_cases ht : t < k
          · simp [ht, show t < k + 1 by omega]
          · by_cases hteq : t = k
            · subst hteq; simp [htb]
            · simp [ht, show ¬ (t < k + 1) by omega]
        · simp only [↓reduceIte, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
          by_cases ht : t < k
          · simp [ht, show t < k + 1 by omega, show k ≠ t by omega]
          · by_cases hteq : t = k
            · subst hteq; simp [htb]
            · simp [ht, show ¬ (t < k + 1) by omega, show k ≠ t by omega]
      rw [hiter_step, hmod_step]
      split_ifs
      · rw [lane_flipBytes8Step ⟨k, hk8⟩ _ j]
        simp only [hj, ↓reduceIte]
        have hxor_lt : j ^^^ 2 ^ k < 256 :=
          Nat.xor_lt_two_pow hj (Nat.pow_lt_pow_right (by decide) hk8)
        rw [ih (Nat.le_of_succ_le hk) _ hxor_lt, Nat.xor_assoc, Nat.xor_comm (2 ^ k)]
      · exact ih (Nat.le_of_succ_le hk) j hj
  rw [flipBytes8_eq_iter, hinv 8 le_rfl i hi, Nat.mod_eq_of_lt (show dx < 2 ^ 8 from hdx)]

/-- Accumulate a 9-bit-lane histogram over the first `n` byte lanes of `d`. -/
@[expose] def histBytes9 : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, d, acc => histBytes9 n (d >>> 8) (acc + (1 <<< (9 * (d &&& 255))))

/-- Exact 9-bit lane count computed by `histBytes9`. -/
theorem lane_histBytes9 :
    ∀ (n d acc : ℕ), (∀ y, lane 9 acc y + n < 512) →
      ∀ y : ℕ, lane 9 (histBytes9 n d acc) y =
        lane 9 acc y + #{i ∈ Finset.range n | lane 8 d i = y}
  | 0, _, acc, _, y => by simp [histBytes9]
  | n + 1, d, acc, hbound, y => by
    have hd0 : d &&& 255 = lane 8 d 0 := by
      rw [show (255 : ℕ) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, lane_eq_div_mod]
      simp
    have hadd_lt : ∀ z, lane 9 acc z + lane 9 (1 <<< (9 * (d &&& 255))) z < 2 ^ 9 := fun z ↦ by
      rw [lane_single 9 _ z (by decide)]
      have hz := hbound z
      split_ifs <;> omega
    have hnext_bound : ∀ z, lane 9 (acc + (1 <<< (9 * (d &&& 255)))) z + n < 512 := fun z ↦ by
      rw [lane_add 9 _ _ hadd_lt z, lane_single 9 _ z (by decide)]
      have hz := hbound z
      split_ifs <;> omega
    rw [histBytes9, lane_histBytes9 n (d >>> 8) _ hnext_bound y,
      lane_add 9 _ _ hadd_lt y, lane_single 9 _ y (by decide), hd0]
    have hcard : #{i ∈ Finset.range (n + 1) | lane 8 d i = y} =
        (if y = lane 8 d 0 then 1 else 0) +
          #{i ∈ Finset.range n | lane 8 (d >>> 8) i = y} := by
      have hsplit : Finset.range (n + 1) = insert 0 ((Finset.range n).image Nat.succ) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        cases k with
        | zero => simp
        | succ k => simp
      rw [hsplit, Finset.filter_insert]
      have hnotmem : (0 : ℕ) ∉ (Finset.range n).image Nat.succ := by simp
      have hsh8 : ∀ k, lane 8 (d >>> 8) k = lane 8 d (k + 1) := fun k ↦
        lane_shiftRight 8 d 1 k
      have himg : #{i ∈ (Finset.range n).image Nat.succ | lane 8 d i = y} =
          #{i ∈ Finset.range n | lane 8 (d >>> 8) i = y} := by
        refine Finset.card_bij (fun i _ ↦ i - 1) ?_ ?_ ?_
        · intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hmem, heq⟩
          rcases Finset.mem_image.mp hmem with ⟨k, hk, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨by simpa using hk, ?_⟩
          rw [hsh8]; exact heq
        · intro i₁ h₁ i₂ h₂ heq
          rcases Finset.mem_image.mp (Finset.mem_filter.mp h₁).1 with ⟨k₁, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp h₂).1 with ⟨k₂, _, rfl⟩
          change k₁ = k₂ at heq; rw [heq]
        · intro k hk
          rcases Finset.mem_filter.mp hk with ⟨hklt, hkeq⟩
          refine ⟨k + 1, ?_, Nat.add_sub_cancel k 1⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_image.mpr ⟨k, hklt, rfl⟩, ?_⟩
          rw [← hsh8]; exact hkeq
      by_cases h0 : lane 8 d 0 = y
      · have hnot0 : (0 : ℕ) ∉
            Finset.filter (fun i ↦ lane 8 d i = y) ((Finset.range n).image Nat.succ) := by
          simp [hnotmem]
        rw [ite_eq_left_iff.mpr (fun c ↦ absurd h0 c),
          ite_eq_left_iff.mpr (fun c ↦ absurd h0.symm c),
          Finset.card_insert_of_notMem hnot0, himg]
        omega
      · have h0' : y ≠ lane 8 d 0 := Ne.symm h0
        simp only [h0, h0', ↓reduceIte, himg, zero_add]
    rw [hcard]
    omega

/-- Pack a `BTree ℕ n` S-box table directly into one `(8 * 2 ^ n)`-bit `Nat` (`8` bits per
entry). -/
@[expose] def BTree.packBytes8 : ∀ {n : ℕ}, BTree ℕ n → ℕ
  | 0, .leaf v => v &&& 255
  | n + 1, .node l r => l.packBytes8 ||| (r.packBytes8 <<< (8 * 2 ^ n))

/-- `t.packBytes8` vanishes at all byte lanes `i ≥ 2 ^ n`. -/
theorem BTree.lane_packBytes8_eq_zero :
    ∀ {n : ℕ} (t : BTree ℕ n) (i : ℕ), 2 ^ n ≤ i → lane 8 t.packBytes8 i = 0
  | 0, .leaf v, i, hi => by
    have hlt : v &&& 255 < 2 ^ 8 := by
      rw [show (255 : ℕ) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    rw [BTree.packBytes8, lane_eq_div_mod]
    have hpow : 2 ^ 8 ≤ 2 ^ (8 * i) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hpow), Nat.zero_mod]
  | n + 1, .node l r, i, hi => by
    rw [BTree.packBytes8, lane_lor, lane_shiftLeft]
    have hl0 : lane 8 l.packBytes8 i = 0 :=
      BTree.lane_packBytes8_eq_zero l i
        (le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)) hi)
    have hr0 : (if i < 2 ^ n then 0 else lane 8 r.packBytes8 (i - 2 ^ n)) = 0 := by
      split_ifs with hlt
      · rfl
      · apply BTree.lane_packBytes8_eq_zero r (i - 2 ^ n)
        rw [pow_succ] at hi; omega
    rw [hl0, hr0]; rfl

/-- Byte lane `equivFin n x` of `t.packBytes8` equals `t.get x &&& 255`. -/
theorem BTree.lane_packBytes8 :
    ∀ {n : ℕ} (t : BTree ℕ n) (x : BitString n),
      lane 8 t.packBytes8 (BitString.equivFin n x : ℕ) = t.get x &&& 255
  | 0, .leaf v, x => by
    have h0 : (BitString.equivFin 0 x : ℕ) = 0 := by
      have := (BitString.equivFin 0 x).isLt; omega
    rw [h0, BTree.packBytes8, BTree.get_leaf, lane_eq_div_mod]
    have hlt : v &&& 255 < 2 ^ 8 := by
      rw [show (255 : ℕ) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    rw [mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hlt]
  | n + 1, .node l r, x => by
    rw [BTree.packBytes8, BTree.get_node, lane_lor, lane_shiftLeft, BitString.val_equivFin_succ]
    have hinit : (BitString.equivFin n (Fin.init x) : ℕ) < 2 ^ n :=
      (BitString.equivFin n (Fin.init x)).isLt
    cases hx : x (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, zero_mul, add_zero, hinit,
        Nat.or_zero]
      exact BTree.lane_packBytes8 l (Fin.init x)
    · simp only [↓reduceIte, Bool.toNat_true, one_mul]
      have hge : 2 ^ n ≤ (BitString.equivFin n (Fin.init x) : ℕ) + 2 ^ n := by omega
      rw [BTree.lane_packBytes8_eq_zero l _ hge, Nat.zero_or]
      simp only [Nat.not_lt.mpr hge, ↓reduceIte, Nat.add_sub_cancel]
      exact BTree.lane_packBytes8 r (Fin.init x)

/-- Recursive worker for `checkAll255Ddt`, checking differences `1 .. dx` with precomputed pad. -/
@[expose] def checkAll255DdtAux (s upPad : ℕ) : ℕ → Bool
  | 0 => true
  | dx + 1 =>
    let diffs := s ^^^ flipBytes8 (dx + 1) s
    let h := histBytes9 256 diffs 0
    if ((h + upPad) &&& hiBit9) == 0 then checkAll255DdtAux s upPad dx else false

/-- Exhaustively check `∀ dx ∈ 1..255, ∀ dy < 256, DDT(dx, dy) ≤ B` in packed 9-bit lanes. -/
@[expose] def checkAll255Ddt (s B : ℕ) : Bool :=
  checkAll255DdtAux s ((255 - B) * ones9) 255

/-- **Master soundness theorem for `checkAll255Ddt`**: if `checkAll255Ddt s B = true` (`B < 256`)
for the 8-bit-packed representation `s` of `S`, then `differentialUniformity _ S ≤ B`. -/
theorem differentialUniformity_le_of_checkAll255Ddt (S : SBox 8 8) (s B : ℕ) (hB : B < 256)
    (hs_eq : ∀ x : BitString 8, lane 8 s (BitString.equivFin 8 x : ℕ) =
      (BitString.equivFin 8 (S x) : ℕ))
    (hchk : checkAll255Ddt s B = true) :
    differentialUniformity (by decide : 1 ≤ 8) S ≤ B := by
  have hgo : ∀ m, checkAll255DdtAux s ((255 - B) * ones9) m = true →
      ∀ dx, 1 ≤ dx → dx ≤ m →
        ((histBytes9 256 (s ^^^ flipBytes8 dx s) 0 + (255 - B) * ones9) &&& hiBit9) = 0 := by
    intro m
    induction m with
    | zero => intro _ dx h1 h0; omega
    | succ m ih =>
      intro hm dx h1 hle
      simp only [checkAll255DdtAux] at hm
      split_ifs at hm with hstep
      by_cases hEq : dx = m + 1
      · subst hEq; exact beq_iff_eq.mp hstep
      · exact ih hm dx h1 (by omega)
  have hup_pad : ∀ y, lane 9 ((255 - B) * ones9) y = if y < 256 then 255 - B else 0 :=
    lane_mul_repBits_one 9 (255 - B) (by decide) (by omega)
  have hhib : ∀ y, lane 9 hiBit9 y = if y < 256 then 256 else 0 :=
    lane_repBits_const 9 256 (by decide) (by decide)
  rw [differentialUniformity_le_iff]
  intro dx hdx dy
  have hdx_pos : 1 ≤ (BitString.equivFin 8 dx : ℕ) := by
    by_contra h0
    have hval : (BitString.equivFin 8 dx : ℕ) = 0 := by omega
    have h0' : (BitString.equivFin 8 (0 : BitString 8) : ℕ) = 0 := BitString.val_equivFin_false 8
    exact hdx ((BitString.equivFin 8).injective (Fin.ext (hval.trans h0'.symm)))
  have hdx_le : (BitString.equivFin 8 dx : ℕ) ≤ 255 := by
    have := (BitString.equivFin 8 dx).isLt; omega
  set d := s ^^^ flipBytes8 (BitString.equivFin 8 dx : ℕ) s
  set h := histBytes9 256 d 0
  have hzero := hgo 255 hchk _ hdx_pos hdx_le
  have hlane_h : ∀ y, lane 9 h y = #{i ∈ Finset.range 256 | lane 8 d i = y} := fun y ↦ by
    have := lane_histBytes9 256 d 0 (fun z ↦ by rw [lane_zero]; decide) y
    simpa [lane_zero] using this
  have hlane_le : ∀ y, lane 9 h y ≤ 256 := fun y ↦ by
    rw [hlane_h y]
    calc #{i ∈ Finset.range 256 | lane 8 d i = y} ≤ (Finset.range 256).card :=
          Finset.card_filter_le _ _
      _ = 256 := Finset.card_range 256
  have hadd_lt : ∀ y, lane 9 h y + lane 9 ((255 - B) * ones9) y < 2 ^ 9 := fun y ↦ by
    rw [hup_pad y]
    have := hlane_le y
    split_ifs <;> omega
  set y := (BitString.equivFin 8 dy : ℕ)
  have hy : y < 256 := (BitString.equivFin 8 dy).isLt
  have hland0 : (lane 9 h y + (255 - B)) &&& 256 = 0 := by
    have h' := congrArg (fun z ↦ lane 9 z y) hzero
    rw [lane_land, lane_add 9 _ _ hadd_lt y, hup_pad y, hhib y, lane_zero] at h'
    simpa [hy] using h'
  have hle_B : lane 9 h y ≤ B := by
    set u := lane 9 h y + (255 - B)
    have hu : u < 512 := by have := hlane_le y; omega
    have htb := congrArg (fun z ↦ z.testBit 8) hland0
    rw [Nat.testBit_and, show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_two_pow_self,
      Bool.and_true, Nat.zero_testBit, Nat.testBit_eq_decide_div_mod_eq,
      show (2 ^ 8 : ℕ) = 256 from rfl] at htb
    by_contra hgt
    have h256 : 256 ≤ u := by omega
    have hdiv1 : u / 256 = 1 := by omega
    simp [hdiv1] at htb
  have hddt_eq : ddtEntry S dx dy = lane 9 h y := by
    rw [ddtEntry_eq, hlane_h y]
    refine Finset.card_bij (fun x _ ↦ (BitString.equivFin 8 x : ℕ)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_range.mpr (BitString.equivFin 8 x).isLt, ?_⟩
      rw [lane_xor, hs_eq x, lane_flipBytes8 _ (BitString.equivFin 8 dx).isLt s _
        (BitString.equivFin 8 x).isLt, ← equivFin8_add_eq_xor, hs_eq (x + dx),
        ← equivFin8_add_eq_xor]
      have hcomm : S x + S (x + dx) = dy := by
        rw [← hx.2, add_comm]
      rw [hcomm]
    · intro x₁ _ x₂ _ heq
      exact (BitString.equivFin 8).injective (Fin.ext heq)
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hilt, hieq⟩
      let x := (BitString.equivFin 8).symm ⟨i, Finset.mem_range.mp hilt⟩
      refine ⟨x, ?_, by simp [x]⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hx_val : (BitString.equivFin 8 x : ℕ) = i := by simp [x]
      rw [← hx_val, lane_xor, hs_eq x, lane_flipBytes8 _ (BitString.equivFin 8 dx).isLt s _
        (BitString.equivFin 8 x).isLt, ← equivFin8_add_eq_xor, hs_eq (x + dx),
        ← equivFin8_add_eq_xor] at hieq
      have hsum : S x + S (x + dx) = dy :=
        (BitString.equivFin 8).injective (Fin.ext hieq)
      rw [← hsum, add_comm]
  rw [hddt_eq]
  exact hle_B

end Papers.arxiv_2311_16107
