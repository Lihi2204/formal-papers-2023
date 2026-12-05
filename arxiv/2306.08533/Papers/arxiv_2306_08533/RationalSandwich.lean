module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-fu Chou, "Early-Stopped Technique for
   BCH Decoding Algorithm Under Tolerant Fault Probability", arXiv:2306.08533 (v1),
   https://arxiv.org/abs/2306.08533. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_08533/README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Scaled Natural-Number Exponentiation Sandwich Evaluators

This module formalizes computable scaled natural-number base-4 exponentiation sandwich evaluators
and their real-arithmetic soundness proofs, used to certify the numerical malfunction bounds in
Hong-fu Chou, *Early-Stopped Technique for BCH Decoding Algorithm Under Tolerant Fault
Probability* (`arXiv:2306.08533v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_08533.natCeilDiv`, `Papers.arxiv_2306_08533.mulRemLower`,
  `Papers.arxiv_2306_08533.powLowerNatAux`, `Papers.arxiv_2306_08533.powLowerNat`,
  `Papers.arxiv_2306_08533.mulRemUpper`, `Papers.arxiv_2306_08533.powUpperNatAux`,
  `Papers.arxiv_2306_08533.powUpperNat`, `Papers.arxiv_2306_08533.powLowerNat_le_pow`,
  `Papers.arxiv_2306_08533.pow_le_powUpperNat`: scaled natural-number base-4 exponentiation
  sandwich evaluators avoiding rational GCD normalization overhead.

## Source correspondence

Supports the verified numerical evaluations in `esbm010821.tex`
(`arXiv:2306.08533v1`), Section 4 (lines 188–220).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_08533

/-! ### 1. Scaled Natural-Number Base-4 Exponentiation Sandwiches -/

section ScaledNatPow

private lemma lt_four_pow_log2_half_add_one (n : ℕ) : n < 4 ^ (Nat.log2 n / 2 + 1) := by
  have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : Nat.log2 n + 1 ≤ 2 * (Nat.log2 n / 2 + 1) := by omega
  have h3 : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ (2 * (Nat.log2 n / 2 + 1)) :=
    Nat.pow_le_pow_right (by decide) h2
  have h4 : 2 ^ (2 * (Nat.log2 n / 2 + 1)) = 4 ^ (Nat.log2 n / 2 + 1) := by
    rw [pow_mul]; norm_num
  omega

/-- Ceiling integer division `⌈a / b⌉` for natural numbers without duplicating `b` in kernel
reduction. -/
def natCeilDiv (a b : ℕ) : ℕ :=
  if a = 0 then 0 else (a - 1) / b + 1

/-- Definitional expansion of `natCeilDiv`. -/
@[simp]
theorem natCeilDiv_def (a b : ℕ) :
    natCeilDiv a b = if a = 0 then 0 else (a - 1) / b + 1 :=
  rfl

private lemma le_natCeilDiv_mul (a : ℕ) {b : ℕ} (hb : 0 < b) :
    a ≤ natCeilDiv a b * b := by
  rw [natCeilDiv_def]
  split_ifs with ha
  · simp [ha]
  · have hmod : (a - 1) % b ≤ b - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hb)
    have hdiv : (a - 1) / b * b + (a - 1) % b = a - 1 := Nat.div_add_mod' (a - 1) b
    have hmul : ((a - 1) / b + 1) * b = (a - 1) / b * b + b := Nat.succ_mul _ _
    omega

private lemma nat_div_real_le (a b c : ℕ) (hb : 0 < b) (hc : 0 < c) :
    ((a / b : ℕ) : ℝ) / (c : ℝ) ≤ (a : ℝ) / ((b : ℝ) * (c : ℝ)) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hmul : (((a / b) * b : ℕ) : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (Nat.div_mul_le_self a b)
  rw [div_le_div_iff₀ hcR (mul_pos hbR hcR)]
  push_cast at hmul
  nlinarith

private lemma real_le_natCeilDiv (a b c : ℕ) (hb : 0 < b) (hc : 0 < c) :
    (a : ℝ) / ((b : ℝ) * (c : ℝ)) ≤ ((natCeilDiv a b : ℕ) : ℝ) / (c : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hmul : (a : ℝ) ≤ ((natCeilDiv a b * b : ℕ) : ℝ) :=
    Nat.cast_le.mpr (le_natCeilDiv_mul a hb)
  rw [div_le_div_iff₀ (mul_pos hbR hcR) hcR]
  push_cast at hmul
  nlinarith

/-- Remainder-multiplication loop for base-4 lower-bound exponentiation. -/
def mulRemLower (scale bNum bDen x : ℕ) : ℕ → ℕ
  | 0 => x
  | r + 1 => (mulRemLower scale bNum bDen x r * bNum) / bDen

/-- Fuel-indexed base-4 exponentiation lower bound returning the numerator scaled by `scale`. -/
def powLowerNatAux (scale bNum bDen e : ℕ) : ℕ → ℕ
  | 0 => scale
  | fuel + 1 =>
    if e = 0 then scale
    else
      let q := powLowerNatAux scale bNum bDen (e / 4) fuel
      let q2 := (q * q) / scale
      let q4 := (q2 * q2) / scale
      mulRemLower scale bNum bDen q4 (e % 4)

/-- Scaled natural-number binary-exponentiation lower bound for `(bNum / bDen) ^ e` at
precision `1 / scale`. -/
def powLowerNat (scale bNum bDen e : ℕ) : ℕ :=
  powLowerNatAux scale bNum bDen e (Nat.log2 e / 2 + 1)

/-- Definitional expansion of `powLowerNat`. -/
theorem powLowerNat_def (scale bNum bDen e : ℕ) :
    powLowerNat scale bNum bDen e = powLowerNatAux scale bNum bDen e (Nat.log2 e / 2 + 1) :=
  rfl

/-- Remainder-multiplication loop for base-4 upper-bound exponentiation. -/
def mulRemUpper (scale bNum bDen x : ℕ) : ℕ → ℕ
  | 0 => x
  | r + 1 => natCeilDiv (mulRemUpper scale bNum bDen x r * bNum) bDen

/-- Fuel-indexed base-4 exponentiation upper bound returning the numerator scaled by `scale`. -/
def powUpperNatAux (scale bNum bDen e : ℕ) : ℕ → ℕ
  | 0 => scale
  | fuel + 1 =>
    if e = 0 then scale
    else
      let q := powUpperNatAux scale bNum bDen (e / 4) fuel
      let q2 := natCeilDiv (q * q) scale
      let q4 := natCeilDiv (q2 * q2) scale
      mulRemUpper scale bNum bDen q4 (e % 4)

/-- Scaled natural-number binary-exponentiation upper bound for `(bNum / bDen) ^ e` at
precision `1 / scale`. -/
def powUpperNat (scale bNum bDen e : ℕ) : ℕ :=
  powUpperNatAux scale bNum bDen e (Nat.log2 e / 2 + 1)

/-- Definitional expansion of `powUpperNat`. -/
theorem powUpperNat_def (scale bNum bDen e : ℕ) :
    powUpperNat scale bNum bDen e = powUpperNatAux scale bNum bDen e (Nat.log2 e / 2 + 1) :=
  rfl

private lemma mulRemLower_le {scale bNum bDen : ℕ} (hscale : 0 < scale) (hbDen : 0 < bDen)
    (x r : ℕ) :
    ((mulRemLower scale bNum bDen x r : ℕ) : ℝ) / (scale : ℝ) ≤
      ((x : ℕ) : ℝ) / (scale : ℝ) * ((bNum : ℝ) / (bDen : ℝ)) ^ r := by
  induction r with
  | zero => simp [mulRemLower]
  | succ r ih =>
    rw [mulRemLower]
    have h1 := nat_div_real_le (mulRemLower scale bNum bDen x r * bNum) bDen scale hbDen hscale
    push_cast at h1
    rw [mul_comm (bDen : ℝ) (scale : ℝ), ← div_mul_div_comm] at h1
    refine h1.trans ?_
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ih (by positivity)

private lemma sq_div_le {q scale : ℕ} {x : ℝ} (hscale : 0 < scale) (hx : 0 ≤ x)
    (hq : ((q : ℕ) : ℝ) / (scale : ℝ) ≤ x) :
    (((q * q / scale : ℕ) : ℝ) / (scale : ℝ)) ≤ x ^ 2 := by
  have h1 := nat_div_real_le (q * q) scale scale hscale hscale
  push_cast at h1
  rw [← div_mul_div_comm] at h1
  refine h1.trans ?_
  rw [sq]
  exact mul_le_mul hq hq (by positivity) hx

private lemma powLowerNatAux_le_pow {scale bNum bDen : ℕ} (hscale : 0 < scale) (hbDen : 0 < bDen)
    (fuel e : ℕ) (he : e < 4 ^ fuel) :
    ((powLowerNatAux scale bNum bDen e fuel : ℕ) : ℝ) / (scale : ℝ) ≤
      ((bNum : ℝ) / (bDen : ℝ)) ^ e := by
  have hsR : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by rw [pow_zero] at he; omega
    subst he0
    simp [powLowerNatAux, hsR.ne']
  | succ fuel ih =>
    rw [powLowerNatAux]
    split_ifs with he0
    · subst he0; simp [hsR.ne']
    · have hq_lt : e / 4 < 4 ^ fuel := by rw [pow_succ'] at he; omega
      let q := powLowerNatAux scale bNum bDen (e / 4) fuel
      let q2 := (q * q) / scale
      let q4 := (q2 * q2) / scale
      have hq2 := sq_div_le hscale (by positivity) (ih (e / 4) hq_lt)
      have hq4 := sq_div_le hscale (by positivity) hq2
      rw [← pow_mul, ← pow_mul] at hq4
      refine (mulRemLower_le hscale hbDen q4 (e % 4)).trans ?_
      have hmul := mul_le_mul_of_nonneg_right hq4
        (pow_nonneg (by positivity : (0 : ℝ) ≤ (bNum : ℝ) / (bDen : ℝ)) (e % 4))
      rw [← pow_add] at hmul
      simpa [q4, q2, q, show (e / 4) * (2 * 2) + e % 4 = e by omega] using hmul

/-- Soundness lower bound for `powLowerNat` when `0 < scale` and `0 < bDen`. -/
theorem powLowerNat_le_pow {scale bNum bDen : ℕ} (hscale : 0 < scale) (hbDen : 0 < bDen)
    (e : ℕ) :
    ((powLowerNat scale bNum bDen e : ℕ) : ℝ) / (scale : ℝ) ≤
      ((bNum : ℝ) / (bDen : ℝ)) ^ e :=
  powLowerNatAux_le_pow hscale hbDen (Nat.log2 e / 2 + 1) e (lt_four_pow_log2_half_add_one e)

private lemma le_mulRemUpper {scale bNum bDen : ℕ} (hscale : 0 < scale) (hbDen : 0 < bDen)
    (x r : ℕ) :
    ((x : ℕ) : ℝ) / (scale : ℝ) * ((bNum : ℝ) / (bDen : ℝ)) ^ r ≤
      ((mulRemUpper scale bNum bDen x r : ℕ) : ℝ) / (scale : ℝ) := by
  induction r with
  | zero => simp [mulRemUpper]
  | succ r ih =>
    rw [mulRemUpper]
    have h1 := real_le_natCeilDiv (mulRemUpper scale bNum bDen x r * bNum) bDen scale hbDen hscale
    push_cast at h1
    rw [mul_comm (bDen : ℝ) (scale : ℝ), ← div_mul_div_comm] at h1
    refine le_trans ?_ h1
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ih (by positivity)

private lemma le_sq_ceilDiv {q scale : ℕ} {x : ℝ} (hscale : 0 < scale) (hx : 0 ≤ x)
    (hq : x ≤ ((q : ℕ) : ℝ) / (scale : ℝ)) :
    x ^ 2 ≤ (((natCeilDiv (q * q) scale : ℕ) : ℝ) / (scale : ℝ)) := by
  have h1 := real_le_natCeilDiv (q * q) scale scale hscale hscale
  push_cast at h1
  rw [← div_mul_div_comm] at h1
  refine le_trans ?_ h1
  rw [sq]
  exact mul_le_mul hq hq hx (hx.trans hq)

private lemma pow_le_powUpperNatAux {scale bNum bDen : ℕ} (hscale : 0 < scale) (hbDen : 0 < bDen)
    (fuel e : ℕ) (he : e < 4 ^ fuel) :
    ((bNum : ℝ) / (bDen : ℝ)) ^ e ≤
      ((powUpperNatAux scale bNum bDen e fuel : ℕ) : ℝ) / (scale : ℝ) := by
  have hsR : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by rw [pow_zero] at he; omega
    subst he0
    simp [powUpperNatAux, hsR.ne']
  | succ fuel ih =>
    rw [powUpperNatAux]
    split_ifs with he0
    · subst he0; simp [hsR.ne']
    · have hq_lt : e / 4 < 4 ^ fuel := by rw [pow_succ'] at he; omega
      let q := powUpperNatAux scale bNum bDen (e / 4) fuel
      let q2 := natCeilDiv (q * q) scale
      let q4 := natCeilDiv (q2 * q2) scale
      have hq2 := le_sq_ceilDiv hscale (by positivity) (ih (e / 4) hq_lt)
      have hq4 := le_sq_ceilDiv hscale (by positivity) hq2
      rw [← pow_mul, ← pow_mul] at hq4
      refine le_trans ?_ (le_mulRemUpper hscale hbDen q4 (e % 4))
      have hmul := mul_le_mul_of_nonneg_right hq4
        (pow_nonneg (by positivity : (0 : ℝ) ≤ (bNum : ℝ) / (bDen : ℝ)) (e % 4))
      rw [← pow_add] at hmul
      simpa [q4, q2, q, show (e / 4) * (2 * 2) + e % 4 = e by omega] using hmul

/-- Soundness upper bound for `powUpperNat` when `0 < scale` and `0 < bDen`. -/
theorem pow_le_powUpperNat {scale bNum bDen : ℕ} (hscale : 0 < scale) (hbDen : 0 < bDen)
    (e : ℕ) :
    ((bNum : ℝ) / (bDen : ℝ)) ^ e ≤
      ((powUpperNat scale bNum bDen e : ℕ) : ℝ) / (scale : ℝ) :=
  pow_le_powUpperNatAux hscale hbDen (Nat.log2 e / 2 + 1) e (lt_four_pow_log2_half_add_one e)

end ScaledNatPow

end Papers.arxiv_2306_08533

end
