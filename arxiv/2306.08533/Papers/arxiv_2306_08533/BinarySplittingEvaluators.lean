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

public import Papers.arxiv_2306_08533.FaultKLBounds
public import Papers.arxiv_2306_08533.RationalSandwich

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Binary Exponentiation, Guarded Newton Roots, and Scaled KL Sandwich Evaluators

This module develops fast kernel-computable binary exponentiation, guarded Heron--Newton integer
square-root, iterative binomial-weighted summation, and scaled integer sandwich evaluators for
`Papers.arxiv_2306_08533.malfunctionKLApprox` and
`Papers.arxiv_2306_08533.malfunctionBinomialApprox` from Hong-fu Chou, *Early-Stopped
Technique for BCH Decoding Algorithm Under Tolerant Fault Probability* (`arXiv:2306.08533v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_08533.fastPowNat`, `Papers.arxiv_2306_08533.fastPowNat_eq_pow`:
  logarithmic-depth binary exponentiation in `ℕ`.
* `Papers.arxiv_2306_08533.newtonSqrtStep`, `Papers.arxiv_2306_08533.newtonSqrtLoop`,
  `Papers.arxiv_2306_08533.fastSqrtLower`, `Papers.arxiv_2306_08533.fastSqrtUpper`,
  `Papers.arxiv_2306_08533.fastSqrtLower_le_sqrt`,
  `Papers.arxiv_2306_08533.sqrt_le_fastSqrtUpper`: guarded Heron--Newton scaled natural-number
  square-root sandwich evaluators with unconditional real soundness bounds.
* `Papers.arxiv_2306_08533.choose_succ_eq_mul_div`,
  `Papers.arxiv_2306_08533.binomWeightedIntLoop`,
  `Papers.arxiv_2306_08533.binomWeightedIntLoop_zero_eq_sum`: iterative binomial-coefficient
  update identity and logarithmic-depth binomial-weighted integer summation evaluator.
* `Papers.arxiv_2306_08533.klTermLowerNat`, `Papers.arxiv_2306_08533.klTermUpperNat`,
  `Papers.arxiv_2306_08533.klLambda2LowerNat`, `Papers.arxiv_2306_08533.klLambda2UpperNat`,
  `Papers.arxiv_2306_08533.malfunctionKLSumLowerInt`,
  `Papers.arxiv_2306_08533.malfunctionKLSumUpperInt`,
  `Papers.arxiv_2306_08533.malfunctionKLApprox_ge_of_int`,
  `Papers.arxiv_2306_08533.malfunctionKLApprox_le_of_int`,
  `Papers.arxiv_2306_08533.lt_malfunctionKLApprox_of_pow10`,
  `Papers.arxiv_2306_08533.malfunctionKLApprox_lt_of_pow10`: scaled natural-number and
  integer evaluators and scientific-notation sandwich theorems for `malfunctionKLApprox`.
* `Papers.arxiv_2306_08533.bscTailNumeratorInt`,
  `Papers.arxiv_2306_08533.malfunctionBinomialNumeratorInt`,
  `Papers.arxiv_2306_08533.malfunctionBinomialApprox_eq_of_int`,
  `Papers.arxiv_2306_08533.lt_malfunctionBinomialApprox_of_pow10`,
  `Papers.arxiv_2306_08533.malfunctionBinomialApprox_lt_of_pow10`: exact scaled-integer
  evaluators and rational threshold bounds for `malfunctionBinomialApprox`.

## Source correspondence

Provides the certified kernel-reduction arithmetic infrastructure for the numerical malfunction
evaluations in `esbm010821.tex` (`arXiv:2306.08533v1`),
Section 2.2 (Equations (4)–(5), lines 127–135) and Section 4 (lines 188–220).
-/

@[expose] public section

namespace Papers.arxiv_2306_08533

open scoped BigOperators
open Finset Real

/-! ### 1. Fast Binary Exponentiation in `ℕ` -/

section FastPowNat

/-- Fuel-indexed binary-exponentiation helper on `ℕ` for logarithmic-depth kernel reduction. -/
def fastPowNatAux (b e : ℕ) : ℕ → ℕ
  | 0 => 1
  | fuel + 1 =>
    if e = 0 then 1
    else
      let half := fastPowNatAux b (e / 2) fuel
      let sq := half * half
      if e % 2 = 0 then sq else sq * b

/-- Fast binary exponentiation computing `b ^ e` in `O(log₂ e)` multiplications. -/
def fastPowNat (b e : ℕ) : ℕ := fastPowNatAux b e (Nat.log2 e + 1)

/-- Definitional expansion of `fastPowNat`. -/
theorem fastPowNat_def (b e : ℕ) : fastPowNat b e = fastPowNatAux b e (Nat.log2 e + 1) := rfl

/-- Evaluation of `fastPowNat` at exponent `0`. -/
@[simp, grind =]
theorem fastPowNat_zero (b : ℕ) : fastPowNat b 0 = 1 := rfl

private lemma fastPowNatAux_eq_pow (b fuel e : ℕ) (he : e < 2 ^ fuel) :
    fastPowNatAux b e fuel = b ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by rw [pow_zero] at he; omega
    subst he0; rfl
  | succ fuel ih =>
    rw [fastPowNatAux]
    split_ifs with he0 hmod
    · subst he0; simp
    · dsimp only
      have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [ih (e / 2) hhalf, ← pow_add, show e / 2 + e / 2 = e by omega]
    · dsimp only
      have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [ih (e / 2) hhalf, ← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

/-- Exact agreement of `fastPowNat b e` with `b ^ e`. -/
@[simp, grind =]
theorem fastPowNat_eq_pow (b e : ℕ) : fastPowNat b e = b ^ e :=
  fastPowNatAux_eq_pow b (Nat.log2 e + 1) e Nat.lt_log2_self

/-- Positivity of `fastPowNat b e` when `0 < b`. -/
theorem fastPowNat_pos {b : ℕ} (hb : 0 < b) (e : ℕ) : 0 < fastPowNat b e := by
  rw [fastPowNat_eq_pow]; exact Nat.pow_pos hb

end FastPowNat

/-! ### 2. Guarded Heron--Newton Certified Integer Square Roots -/

section GuardedNewtonSqrt

/-- Strict natural-number continuation combinator forcing `x` to WHNF before applying `k`,
preventing deep thunk chains during kernel `decide` evaluation. -/
def strictNat {α : Type*} (x : ℕ) (k : ℕ → α) : α :=
  match x with | 0 => k 0 | m + 1 => k (m + 1)

/-- Strict integer continuation combinator forcing `x` and its magnitude to WHNF before
applying `k`, preventing deep `Int.add` thunk chains during kernel `decide` evaluation. -/
def strictInt {α : Type*} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | Int.ofNat 0 => k 0 | Int.ofNat (m + 1) => k (Int.ofNat (m + 1))
  | Int.negSucc 0 => k (Int.negSucc 0) | Int.negSucc (m + 1) => k (Int.negSucc (m + 1))

/-- Identity law for `strictNat`. -/
@[simp, grind =]
theorem strictNat_eq {α : Type*} (x : ℕ) (k : ℕ → α) : strictNat x k = k x := by
  cases x <;> rfl

/-- Identity law for `strictInt`. -/
@[simp, grind =]
theorem strictInt_eq {α : Type*} (x : ℤ) (k : ℤ → α) : strictInt x k = k x := by
  cases x with
  | ofNat m => cases m <;> rfl
  | negSucc m => cases m <;> rfl

/-- Single integer Heron--Newton step `r ↦ (r + m / r) / 2` toward `⌊√m⌋`. -/
def newtonSqrtStep (m r : ℕ) : ℕ := if r = 0 then 0 else (r + m / r) / 2

/-- Definitional expansion of `newtonSqrtStep`. -/
@[simp, grind =]
theorem newtonSqrtStep_def (m r : ℕ) :
    newtonSqrtStep m r = if r = 0 then 0 else (r + m / r) / 2 := rfl

/-- Strict iterated Heron--Newton integer square-root loop running `fuel` steps from `r`. -/
def newtonSqrtLoop (m r : ℕ) : ℕ → ℕ
  | 0 => r
  | fuel + 1 => strictNat (newtonSqrtStep m r) fun r' ↦ newtonSqrtLoop m r' fuel

/-- Base step of `newtonSqrtLoop`. -/
@[simp, grind =]
theorem newtonSqrtLoop_zero (m r : ℕ) : newtonSqrtLoop m r 0 = r := rfl

/-- Recursive step of `newtonSqrtLoop`. -/
@[simp, grind =]
theorem newtonSqrtLoop_succ (m r fuel : ℕ) :
    newtonSqrtLoop m r (fuel + 1) = newtonSqrtLoop m (newtonSqrtStep m r) fuel := by
  rw [newtonSqrtLoop, strictNat_eq]

/-- Certified scaled natural-number lower bound for `Real.sqrt (num / den)` at precision
`1 / scale`, combining 12 Heron--Newton iterations with an integer-square guard. -/
def fastSqrtLower (scale num den : ℕ) : ℕ :=
  let target := num * (scale * scale)
  if den = 0 ∨ target = 0 then 0
  else
    let m := target / den
    if m = 0 then 0
    else
      let r := newtonSqrtLoop m (fastPowNat 2 (Nat.log2 m / 2 + 1)) 12
      if r * r * den ≤ target then r
      else if (r - 1) * (r - 1) * den ≤ target then r - 1 else 0

/-- Certified scaled natural-number upper bound for `Real.sqrt (num / den)` at precision
`1 / scale`, combining 12 Heron--Newton iterations with an integer-square guard. -/
def fastSqrtUpper (scale num den : ℕ) : ℕ :=
  let target := num * (scale * scale)
  if target = 0 then 0
  else
    let m := natCeilDiv target den
    let r := newtonSqrtLoop m (fastPowNat 2 (Nat.log2 m / 2 + 1)) 12
    if target ≤ r * r * den then r
    else if target ≤ (r + 1) * (r + 1) * den then r + 1 else target

/-- Exact natural-number square inequality certified by `fastSqrtLower`. -/
theorem fastSqrtLower_sq_mul_le (scale num den : ℕ) :
    fastSqrtLower scale num den * fastSqrtLower scale num den * den ≤
      num * (scale * scale) := by
  rw [fastSqrtLower]; dsimp only
  split_ifs with h1 h2 h3 h4 <;> first | exact h3 | exact h4 | simp

/-- Exact natural-number square inequality certified by `fastSqrtUpper` when `0 < den`. -/
theorem le_fastSqrtUpper_sq_mul (scale num : ℕ) {den : ℕ} (hden : 0 < den) :
    num * (scale * scale) ≤
      fastSqrtUpper scale num den * fastSqrtUpper scale num den * den := by
  rw [fastSqrtUpper]; dsimp only
  split_ifs with h1 h2 h3
  · simp [h1]
  · exact h2
  · exact h3
  · exact (Nat.le_mul_self _).trans (Nat.le_mul_of_pos_right _ hden)

/-- Soundness lower bound `(fastSqrtLower scale num den : ℝ) / scale ≤ Real.sqrt (num / den)`
when `0 < scale` and `0 < den`. -/
theorem fastSqrtLower_le_sqrt {scale : ℕ} (hscale : 0 < scale) (num : ℕ)
    {den : ℕ} (hden : 0 < den) :
    ((fastSqrtLower scale num den : ℕ) : ℝ) / (scale : ℝ) ≤
      Real.sqrt ((num : ℝ) / (den : ℝ)) := by
  let L := fastSqrtLower scale num den
  have hs2_pos : (0 : ℝ) < ((scale * scale : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hscale hscale)
  refine Real.le_sqrt_of_sq_le ?_
  rw [show ((L : ℝ) / (scale : ℝ)) ^ 2 =
      ((L * L : ℕ) : ℝ) / ((scale * scale : ℕ) : ℝ) by push_cast; ring,
    div_le_div_iff₀ hs2_pos (Nat.cast_pos.mpr hden)]
  have hnat := Nat.cast_le (α := ℝ).mpr (fastSqrtLower_sq_mul_le scale num den)
  push_cast at hnat ⊢; exact hnat

/-- Soundness upper bound `Real.sqrt (num / den) ≤ (fastSqrtUpper scale num den : ℝ) / scale`
when `0 < scale` and `0 < den`. -/
theorem sqrt_le_fastSqrtUpper {scale : ℕ} (hscale : 0 < scale) (num : ℕ)
    {den : ℕ} (hden : 0 < den) :
    Real.sqrt ((num : ℝ) / (den : ℝ)) ≤
      ((fastSqrtUpper scale num den : ℕ) : ℝ) / (scale : ℝ) := by
  let U := fastSqrtUpper scale num den
  have hs2_pos : (0 : ℝ) < ((scale * scale : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hscale hscale)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [show ((U : ℝ) / (scale : ℝ)) ^ 2 =
      ((U * U : ℕ) : ℝ) / ((scale * scale : ℕ) : ℝ) by push_cast; ring,
    div_le_div_iff₀ (Nat.cast_pos.mpr hden) hs2_pos]
  have hnat := Nat.cast_le (α := ℝ).mpr (le_fastSqrtUpper_sq_mul scale num hden)
  push_cast at hnat ⊢; exact hnat

end GuardedNewtonSqrt

/-! ### 3. Iterative Binomial Recurrence and Scaled KL Term Evaluators -/

section ScaledKLEvaluators

/-- Multiplicative recurrence `(n.choose s * (n - s)) / (s + 1) = n.choose (s + 1)` enabling
Pascal-free evaluation of consecutive binomial coefficients. -/
theorem choose_succ_eq_mul_div (n s : ℕ) :
    (n.choose s * (n - s)) / (s + 1) = n.choose (s + 1) := by
  rw [← Nat.choose_succ_right_eq n s]; exact Nat.mul_div_cancel _ (Nat.succ_pos s)

/-- Logarithmic-depth binary-splitting accumulator returning
`(n.choose (s + rem), ∑ j ∈ range rem, n.choose (s + j) * term (s + j))` from
`binomAcc = n.choose s` via iterative `(binomAcc * (n - s)) / (s + 1)` leaf updates. -/
def binomWeightedPairAux (n : ℕ) (term : ℕ → ℤ) (rem s binomAcc : ℕ) : ℕ → ℕ × ℤ
  | 0 =>
    if rem = 0 then (binomAcc, 0)
    else ((binomAcc * (n - s)) / (s + 1), (binomAcc : ℤ) * term s)
  | fuel + 1 =>
    if rem = 0 then (binomAcc, 0)
    else if rem = 1 then
      strictNat ((binomAcc * (n - s)) / (s + 1)) fun binomNext ↦
        strictInt ((binomAcc : ℤ) * term s) fun val ↦ (binomNext, val)
    else
      let mid := rem / 2
      let left := binomWeightedPairAux n term mid s binomAcc fuel
      strictNat left.1 fun binomMid ↦
        strictInt left.2 fun sumLeft ↦
          strictNat (s + mid) fun sMid ↦
            let right := binomWeightedPairAux n term (rem - mid) sMid binomMid fuel
            strictNat right.1 fun binomEnd ↦
              strictInt (sumLeft + right.2) fun sumTot ↦ (binomEnd, sumTot)

private lemma binomWeightedPairAux_eq (n : ℕ) (term : ℕ → ℤ) (fuel rem s : ℕ)
    (hrem : rem ≤ 2 ^ fuel) :
    binomWeightedPairAux n term rem s (n.choose s) fuel =
      (n.choose (s + rem),
        ∑ j ∈ Finset.range rem, (n.choose (s + j) : ℤ) * term (s + j)) := by
  induction fuel generalizing rem s with
  | zero =>
    rw [pow_zero] at hrem; rw [binomWeightedPairAux]
    rcases (by omega : rem = 0 ∨ rem = 1) with rfl | rfl <;> simp [choose_succ_eq_mul_div]
  | succ fuel ih =>
    rw [binomWeightedPairAux]
    split_ifs with hr0 hr1
    · subst hr0; simp
    · subst hr1; simp [choose_succ_eq_mul_div]
    · dsimp only
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
      rw [ih (rem / 2) s (by omega)]
      simp only [strictNat_eq, strictInt_eq]
      rw [ih (rem - rem / 2) (s + rem / 2) (by omega)]
      dsimp only; rw [Prod.mk.injEq]
      refine ⟨by rw [show s + rem / 2 + (rem - rem / 2) = s + rem by omega], ?_⟩
      have hsplit := Finset.sum_range_add
        (fun j ↦ (n.choose (s + j) : ℤ) * term (s + j)) (rem / 2) (rem - rem / 2)
      rw [show rem / 2 + (rem - rem / 2) = rem by omega] at hsplit
      rw [hsplit]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show s + rem / 2 + j = s + (rem / 2 + j) by omega]

/-- Logarithmic-depth binomial-weighted integer summation evaluator accumulating
`acc + ∑ j ∈ Finset.range rem, (n.choose (s + j) : ℤ) * term (s + j)` from `n.choose s`. -/
def binomWeightedIntLoop (n : ℕ) (term : ℕ → ℤ) (rem s binomAcc : ℕ) (acc : ℤ) : ℤ :=
  let res := (binomWeightedPairAux n term rem s binomAcc (Nat.log2 rem + 1)).2
  if acc = 0 then res else acc + res

/-- Equivalence between `binomWeightedIntLoop` and `Finset.sum` when `binomAcc = n.choose s`. -/
theorem binomWeightedIntLoop_eq_add_sum (n : ℕ) (term : ℕ → ℤ) (rem s : ℕ) (acc : ℤ) :
    binomWeightedIntLoop n term rem s (n.choose s) acc =
      acc + ∑ j ∈ Finset.range rem, (n.choose (s + j) : ℤ) * term (s + j) := by
  rw [binomWeightedIntLoop,
    binomWeightedPairAux_eq n term (Nat.log2 rem + 1) rem s Nat.lt_log2_self.le]
  split_ifs with hacc <;> simp [hacc]

/-- Evaluation of `binomWeightedIntLoop` from `s = 0`, `binomAcc = 1`, and `acc = 0`. -/
theorem binomWeightedIntLoop_zero_eq_sum (n : ℕ) (term : ℕ → ℤ) (sMax : ℕ) :
    binomWeightedIntLoop n term (sMax + 1) 0 1 0 =
      ∑ s ∈ Finset.range (sMax + 1), (n.choose s : ℤ) * term s := by
  simpa using binomWeightedIntLoop_eq_add_sum n term (sMax + 1) 0 0

private lemma le_natCeilDiv_mul_local (a : ℕ) {b : ℕ} (hb : 0 < b) :
    a ≤ natCeilDiv a b * b := by
  rw [natCeilDiv_def]
  split_ifs with ha
  · simp [ha]
  · have hmod : (a - 1) % b ≤ b - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hb)
    have hdiv : (a - 1) / b * b + (a - 1) % b = a - 1 := Nat.div_add_mod' (a - 1) b
    have hmul : ((a - 1) / b + 1) * b = (a - 1) / b * b + b := Nat.succ_mul _ _
    omega

private lemma prod_div_scale_le {p1 p2 scale : ℕ} {x1 x2 : ℝ} (hscale : 0 < scale)
    (hx1 : 0 ≤ x1) (h1 : ((p1 : ℕ) : ℝ) / (scale : ℝ) ≤ x1)
    (h2 : ((p2 : ℕ) : ℝ) / (scale : ℝ) ≤ x2) :
    (((p1 * p2) / scale : ℕ) : ℝ) / (scale : ℝ) ≤ x1 * x2 := by
  have hsR : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  have hdiv : (((p1 * p2) / scale : ℕ) : ℝ) / (scale : ℝ) ≤
      ((p1 : ℝ) / (scale : ℝ)) * ((p2 : ℝ) / (scale : ℝ)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ hsR (mul_pos hsR hsR)]
    have hmul : (((p1 * p2) / scale * scale : ℕ) : ℝ) ≤ ((p1 * p2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.div_mul_le_self (p1 * p2) scale)
    push_cast at hmul; nlinarith
  exact hdiv.trans (mul_le_mul h1 h2 (by positivity) hx1)

private lemma le_natCeilDiv_prod_scale {p1 p2 scale : ℕ} {x1 x2 : ℝ} (hscale : 0 < scale)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (h1 : x1 ≤ ((p1 : ℕ) : ℝ) / (scale : ℝ))
    (h2 : x2 ≤ ((p2 : ℕ) : ℝ) / (scale : ℝ)) :
    x1 * x2 ≤ ((natCeilDiv (p1 * p2) scale : ℕ) : ℝ) / (scale : ℝ) := by
  have hsR : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  refine (mul_le_mul h1 h2 hx2 (hx1.trans h1)).trans ?_
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hsR hsR) hsR]
  have hceil : ((p1 * p2 : ℕ) : ℝ) ≤ ((natCeilDiv (p1 * p2) scale * scale : ℕ) : ℝ) :=
    Nat.cast_le.mpr (le_natCeilDiv_mul_local (p1 * p2) hscale)
  push_cast at hceil; nlinarith

/-- Two-stage WHNF-strict scaled natural-number power lower bound splitting `e = 64 * q + r`. -/
def fastPowLowerNat (scale bNum bDen e : ℕ) : ℕ :=
  if e < 64 then powLowerNat scale bNum bDen e
  else
    strictNat (powLowerNat scale bNum bDen (e / 64)) fun q ↦
      strictNat (powLowerNat scale q scale 64) fun q64 ↦
        strictNat (powLowerNat scale bNum bDen (e % 64)) fun rem ↦ (q64 * rem) / scale

/-- Two-stage WHNF-strict scaled natural-number power upper bound splitting `e = 64 * q + r`. -/
def fastPowUpperNat (scale bNum bDen e : ℕ) : ℕ :=
  if e < 64 then powUpperNat scale bNum bDen e
  else
    strictNat (powUpperNat scale bNum bDen (e / 64)) fun q ↦
      strictNat (powUpperNat scale q scale 64) fun q64 ↦
        strictNat (powUpperNat scale bNum bDen (e % 64)) fun rem ↦ natCeilDiv (q64 * rem) scale

/-- Soundness lower bound for `fastPowLowerNat` when `0 < scale` and `0 < bDen`. -/
theorem fastPowLowerNat_le_pow {scale bNum bDen : ℕ} (hscale : 0 < scale) (hbDen : 0 < bDen)
    (e : ℕ) :
    ((fastPowLowerNat scale bNum bDen e : ℕ) : ℝ) / (scale : ℝ) ≤
      ((bNum : ℝ) / (bDen : ℝ)) ^ e := by
  rw [fastPowLowerNat]; split_ifs with he
  · exact powLowerNat_le_pow hscale hbDen e
  · simp only [strictNat_eq]
    have hq := powLowerNat_le_pow hscale (bNum := bNum) hbDen (e / 64)
    have hq64 := (powLowerNat_le_pow hscale (bNum := powLowerNat scale bNum bDen (e / 64))
      hscale 64).trans (pow_le_pow_left₀ (by positivity) hq 64)
    have hrem := powLowerNat_le_pow hscale (bNum := bNum) hbDen (e % 64)
    refine (prod_div_scale_le hscale (by positivity) hq64 hrem).trans ?_
    rw [← pow_mul, ← pow_add, show e / 64 * 64 + e % 64 = e by omega]

/-- Soundness upper bound for `fastPowUpperNat` when `0 < scale` and `0 < bDen`. -/
theorem pow_le_fastPowUpperNat {scale bNum bDen : ℕ} (hscale : 0 < scale) (hbDen : 0 < bDen)
    (e : ℕ) :
    ((bNum : ℝ) / (bDen : ℝ)) ^ e ≤
      ((fastPowUpperNat scale bNum bDen e : ℕ) : ℝ) / (scale : ℝ) := by
  rw [fastPowUpperNat]; split_ifs with he
  · exact pow_le_powUpperNat hscale hbDen e
  · simp only [strictNat_eq]
    have hq := pow_le_powUpperNat hscale (bNum := bNum) hbDen (e / 64)
    have hq64 := (pow_le_pow_left₀ (by positivity) hq 64).trans
      (pow_le_powUpperNat hscale (bNum := powUpperNat scale bNum bDen (e / 64)) hscale 64)
    have hrem := pow_le_powUpperNat hscale (bNum := bNum) hbDen (e % 64)
    rw [show ((bNum : ℝ) / (bDen : ℝ)) ^ e =
      (((bNum : ℝ) / (bDen : ℝ)) ^ (e / 64)) ^ 64 * ((bNum : ℝ) / (bDen : ℝ)) ^ (e % 64) by
        rw [← pow_mul, ← pow_add, show e / 64 * 64 + e % 64 = e by omega]]
    exact le_natCeilDiv_prod_scale hscale (by positivity) (by positivity) hq64 hrem

private lemma rat_base_pair_eq (m a b : ℕ) {epsNum epsDen : ℕ} (heps1 : epsNum < epsDen) :
    (m : ℝ) * ((epsNum : ℝ) / (epsDen : ℝ)) / (a : ℝ) =
        ((m * epsNum : ℕ) : ℝ) / ((a * epsDen : ℕ) : ℝ) ∧
      (m : ℝ) * (1 - (epsNum : ℝ) / (epsDen : ℝ)) / (b : ℝ) =
        ((m * (epsDen - epsNum) : ℕ) : ℝ) / ((b * epsDen : ℕ) : ℝ) := by
  have hd : (epsDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((epsDen - epsNum : ℕ) : ℝ) = (epsDen : ℝ) - (epsNum : ℝ) :=
    Nat.cast_sub heps1.le
  exact ⟨by rw [mul_div_assoc, div_div]; push_cast; ring,
    by rw [one_sub_div hd, ← hsub, mul_div_assoc, div_div]; push_cast; ring⟩

/-- Scaled natural-number lower bound for
`2 ^ (-n * relEntropyRate (malfunctionLambda1 n s κ) (epsNum / epsDen))` at `1 / scale`. -/
def klTermLowerNat (scale n s κ epsNum epsDen : ℕ) : ℕ :=
  let a := s + κ + 1; let b := 2 * n - s - κ - 1
  strictNat (fastPowLowerNat scale (2 * n * epsNum) (a * epsDen) a) fun p1 ↦
    strictNat (fastPowLowerNat scale (2 * n * (epsDen - epsNum)) (b * epsDen) b) fun p2 ↦
      strictNat ((p1 * p2) / scale) fun prod ↦ fastSqrtLower scale prod scale

/-- Scaled natural-number upper bound for
`2 ^ (-n * relEntropyRate (malfunctionLambda1 n s κ) (epsNum / epsDen))` at `1 / scale`. -/
def klTermUpperNat (scale n s κ epsNum epsDen : ℕ) : ℕ :=
  let a := s + κ + 1; let b := 2 * n - s - κ - 1
  strictNat (fastPowUpperNat scale (2 * n * epsNum) (a * epsDen) a) fun p1 ↦
    strictNat (fastPowUpperNat scale (2 * n * (epsDen - epsNum)) (b * epsDen) b) fun p2 ↦
      strictNat (natCeilDiv (p1 * p2) scale) fun prod ↦ fastSqrtUpper scale prod scale

/-- Soundness lower bound for `klTermLowerNat` when `0 < scale`, `0 < epsNum < epsDen`, and
`s + κ + 1 < 2 * n`. -/
theorem klTermLowerNat_le {scale n s κ epsNum epsDen : ℕ} (hscale : 0 < scale)
    (heps0 : 0 < epsNum) (heps1 : epsNum < epsDen) (hsn : s + κ + 1 < 2 * n) :
    ((klTermLowerNat scale n s κ epsNum epsDen : ℕ) : ℝ) / (scale : ℝ) ≤
      (2 : ℝ) ^
        (-(n : ℝ) *
          relEntropyRate (malfunctionLambda1 n s κ) ((epsNum : ℝ) / (epsDen : ℝ))) := by
  have hd_pos : 0 < epsDen := lt_trans heps0 heps1
  have hε1 : (epsNum : ℝ) / (epsDen : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hd_pos)).mpr (Nat.cast_lt.mpr heps1)
  rw [two_pow_neg_mul_relEntropyRate_lambda1_eq_sqrt (by positivity) hε1 hsn, klTermLowerNat]
  simp only [strictNat_eq]
  obtain ⟨hb1, hb2⟩ := rat_base_pair_eq (2 * n) (s + κ + 1) (2 * n - s - κ - 1) heps1
  rw [Nat.cast_mul, Nat.cast_ofNat] at hb1 hb2; rw [hb1, hb2]
  have hp1 := fastPowLowerNat_le_pow hscale (bNum := 2 * n * epsNum)
    (bDen := (s + κ + 1) * epsDen) (Nat.mul_pos (by omega) hd_pos) (s + κ + 1)
  have hp2 := fastPowLowerNat_le_pow hscale (bNum := 2 * n * (epsDen - epsNum))
    (bDen := (2 * n - s - κ - 1) * epsDen) (Nat.mul_pos (by omega) hd_pos) (2 * n - s - κ - 1)
  exact (fastSqrtLower_le_sqrt hscale _ hscale).trans
    (Real.sqrt_le_sqrt (prod_div_scale_le hscale (by positivity) hp1 hp2))

/-- Soundness upper bound for `klTermUpperNat` when `0 < scale`, `0 < epsNum < epsDen`, and
`s + κ + 1 < 2 * n`. -/
theorem le_klTermUpperNat {scale n s κ epsNum epsDen : ℕ} (hscale : 0 < scale)
    (heps0 : 0 < epsNum) (heps1 : epsNum < epsDen) (hsn : s + κ + 1 < 2 * n) :
    (2 : ℝ) ^
        (-(n : ℝ) *
          relEntropyRate (malfunctionLambda1 n s κ) ((epsNum : ℝ) / (epsDen : ℝ))) ≤
      ((klTermUpperNat scale n s κ epsNum epsDen : ℕ) : ℝ) / (scale : ℝ) := by
  have hd_pos : 0 < epsDen := lt_trans heps0 heps1
  have hε1 : (epsNum : ℝ) / (epsDen : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hd_pos)).mpr (Nat.cast_lt.mpr heps1)
  rw [two_pow_neg_mul_relEntropyRate_lambda1_eq_sqrt (by positivity) hε1 hsn, klTermUpperNat]
  simp only [strictNat_eq]
  obtain ⟨hb1, hb2⟩ := rat_base_pair_eq (2 * n) (s + κ + 1) (2 * n - s - κ - 1) heps1
  rw [Nat.cast_mul, Nat.cast_ofNat] at hb1 hb2; rw [hb1, hb2]
  have hp1 := pow_le_fastPowUpperNat hscale (bNum := 2 * n * epsNum)
    (bDen := (s + κ + 1) * epsDen) (Nat.mul_pos (by omega) hd_pos) (s + κ + 1)
  have hp2 := pow_le_fastPowUpperNat hscale (bNum := 2 * n * (epsDen - epsNum))
    (bDen := (2 * n - s - κ - 1) * epsDen) (Nat.mul_pos (by omega) hd_pos) (2 * n - s - κ - 1)
  exact (Real.sqrt_le_sqrt (le_natCeilDiv_prod_scale hscale (by positivity)
    (by positivity) hp1 hp2)).trans (sqrt_le_fastSqrtUpper hscale _ hscale)

/-- Scaled natural-number lower bound for
`2 ^ (-n * relEntropyRate (malfunctionLambda2 n t) (epsNum / epsDen))` at `1 / scale`. -/
def klLambda2LowerNat (scale n t epsNum epsDen : ℕ) : ℕ :=
  let c := t + 1; let d := n - t - 1
  (fastPowLowerNat scale (n * epsNum) (c * epsDen) c *
    fastPowLowerNat scale (n * (epsDen - epsNum)) (d * epsDen) d) / scale

/-- Scaled natural-number upper bound for
`2 ^ (-n * relEntropyRate (malfunctionLambda2 n t) (epsNum / epsDen))` at `1 / scale`. -/
def klLambda2UpperNat (scale n t epsNum epsDen : ℕ) : ℕ :=
  let c := t + 1; let d := n - t - 1
  natCeilDiv
    (fastPowUpperNat scale (n * epsNum) (c * epsDen) c *
      fastPowUpperNat scale (n * (epsDen - epsNum)) (d * epsDen) d) scale

/-- Soundness lower bound for `klLambda2LowerNat` when `0 < scale`, `0 < epsNum < epsDen`, and
`t + 1 < n`. -/
theorem klLambda2LowerNat_le {scale n t epsNum epsDen : ℕ} (hscale : 0 < scale)
    (heps0 : 0 < epsNum) (heps1 : epsNum < epsDen) (htn : t + 1 < n) :
    ((klLambda2LowerNat scale n t epsNum epsDen : ℕ) : ℝ) / (scale : ℝ) ≤
      (2 : ℝ) ^
        (-(n : ℝ) *
          relEntropyRate (malfunctionLambda2 n t) ((epsNum : ℝ) / (epsDen : ℝ))) := by
  have hd_pos : 0 < epsDen := lt_trans heps0 heps1
  have hε1 : (epsNum : ℝ) / (epsDen : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hd_pos)).mpr (Nat.cast_lt.mpr heps1)
  rw [two_pow_neg_mul_relEntropyRate_lambda2_eq (by positivity) hε1 htn, klLambda2LowerNat]
  obtain ⟨hb1, hb2⟩ := rat_base_pair_eq n (t + 1) (n - t - 1) heps1
  rw [hb1, hb2]
  exact prod_div_scale_le hscale (by positivity)
    (fastPowLowerNat_le_pow hscale (bNum := n * epsNum) (bDen := (t + 1) * epsDen)
      (Nat.mul_pos (by omega) hd_pos) (t + 1))
    (fastPowLowerNat_le_pow hscale (bNum := n * (epsDen - epsNum))
      (bDen := (n - t - 1) * epsDen) (Nat.mul_pos (by omega) hd_pos) (n - t - 1))

/-- Soundness upper bound for `klLambda2UpperNat` when `0 < scale`, `0 < epsNum < epsDen`, and
`t + 1 < n`. -/
theorem le_klLambda2UpperNat {scale n t epsNum epsDen : ℕ} (hscale : 0 < scale)
    (heps0 : 0 < epsNum) (heps1 : epsNum < epsDen) (htn : t + 1 < n) :
    (2 : ℝ) ^
        (-(n : ℝ) *
          relEntropyRate (malfunctionLambda2 n t) ((epsNum : ℝ) / (epsDen : ℝ))) ≤
      ((klLambda2UpperNat scale n t epsNum epsDen : ℕ) : ℝ) / (scale : ℝ) := by
  have hd_pos : 0 < epsDen := lt_trans heps0 heps1
  have hε1 : (epsNum : ℝ) / (epsDen : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hd_pos)).mpr (Nat.cast_lt.mpr heps1)
  rw [two_pow_neg_mul_relEntropyRate_lambda2_eq (by positivity) hε1 htn, klLambda2UpperNat]
  obtain ⟨hb1, hb2⟩ := rat_base_pair_eq n (t + 1) (n - t - 1) heps1
  rw [hb1, hb2]
  exact le_natCeilDiv_prod_scale hscale (by positivity) (by positivity)
    (pow_le_fastPowUpperNat hscale (bNum := n * epsNum) (bDen := (t + 1) * epsDen)
      (Nat.mul_pos (by omega) hd_pos) (t + 1))
    (pow_le_fastPowUpperNat hscale (bNum := n * (epsDen - epsNum))
      (bDen := (n - t - 1) * epsDen) (Nat.mul_pos (by omega) hd_pos) (n - t - 1))

end ScaledKLEvaluators

/-! ### 4. Scaled Integer Sum Sandwiches and Scientific-Notation Threshold Theorems -/

section MasterSandwichTheorems

/-- Scaled integer lower-bound accumulator for the binomial-weighted relative-entropy sum in
`malfunctionKLApprox` at precision `1 / scale`. -/
def malfunctionKLSumLowerInt (scale n t κ sMax epsNum epsDen : ℕ) : ℤ :=
  strictInt (klLambda2UpperNat scale n t epsNum epsDen : ℤ) fun l2Hi ↦
    binomWeightedIntLoop n (fun s ↦ (klTermLowerNat scale n s κ epsNum epsDen : ℤ) - l2Hi)
      (sMax + 1) 0 1 0

/-- Scaled integer upper-bound accumulator for the binomial-weighted relative-entropy sum in
`malfunctionKLApprox` at precision `1 / scale`. -/
def malfunctionKLSumUpperInt (scale n t κ sMax epsNum epsDen : ℕ) : ℤ :=
  strictInt (klLambda2LowerNat scale n t epsNum epsDen : ℤ) fun l2Lo ↦
    binomWeightedIntLoop n (fun s ↦ (klTermUpperNat scale n s κ epsNum epsDen : ℤ) - l2Lo)
      (sMax + 1) 0 1 0

/-- Master lower-bound sandwich theorem for `malfunctionKLApprox` via
`malfunctionKLSumLowerInt`. -/
theorem malfunctionKLApprox_ge_of_int {scale n m t κ sMax epsNum epsDen : ℕ}
    (hscale : 0 < scale) (heps0 : 0 < epsNum) (heps1 : epsNum < epsDen)
    (hsn : sMax + κ + 1 < 2 * n) (htn : t + 1 < n) :
    ((malfunctionKLSumLowerInt scale n t κ sMax epsNum epsDen : ℝ) / (scale : ℝ)) *
        (2 : ℝ) ^ (-(m * t : ℤ)) ≤
      malfunctionKLApprox n m t κ sMax ((epsNum : ℝ) / (epsDen : ℝ)) := by
  have hsR : (scale : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hscale.ne'
  rw [malfunctionKLSumLowerInt, strictInt_eq, binomWeightedIntLoop_zero_eq_sum, Int.cast_sum,
    Finset.sum_div, mul_comm, malfunctionKLApprox_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs ↦ ?_)
    (zpow_nonneg (by norm_num) _)
  have hs_le : s ≤ sMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have h1 := klTermLowerNat_le (n := n) (s := s) (κ := κ) hscale heps0 heps1 (by omega)
  have h2 := le_klLambda2UpperNat (n := n) (t := t) hscale heps0 heps1 htn
  have hcast :
      (((n.choose s : ℤ) * ((klTermLowerNat scale n s κ epsNum epsDen : ℤ) -
          (klLambda2UpperNat scale n t epsNum epsDen : ℤ)) : ℤ) : ℝ) / (scale : ℝ) =
        (n.choose s : ℝ) * (((klTermLowerNat scale n s κ epsNum epsDen : ℕ) : ℝ) / (scale : ℝ) -
          ((klLambda2UpperNat scale n t epsNum epsDen : ℕ) : ℝ) / (scale : ℝ)) := by
    push_cast; field_simp [hsR]
  rw [hcast]; exact mul_le_mul_of_nonneg_left (sub_le_sub h1 h2) (Nat.cast_nonneg _)

/-- Master upper-bound sandwich theorem for `malfunctionKLApprox` via
`malfunctionKLSumUpperInt`. -/
theorem malfunctionKLApprox_le_of_int {scale n m t κ sMax epsNum epsDen : ℕ}
    (hscale : 0 < scale) (heps0 : 0 < epsNum) (heps1 : epsNum < epsDen)
    (hsn : sMax + κ + 1 < 2 * n) (htn : t + 1 < n) :
    malfunctionKLApprox n m t κ sMax ((epsNum : ℝ) / (epsDen : ℝ)) ≤
      ((malfunctionKLSumUpperInt scale n t κ sMax epsNum epsDen : ℝ) / (scale : ℝ)) *
        (2 : ℝ) ^ (-(m * t : ℤ)) := by
  have hsR : (scale : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hscale.ne'
  rw [malfunctionKLSumUpperInt, strictInt_eq, binomWeightedIntLoop_zero_eq_sum, Int.cast_sum,
    Finset.sum_div, mul_comm, malfunctionKLApprox_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs ↦ ?_)
    (zpow_nonneg (by norm_num) _)
  have hs_le : s ≤ sMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have h1 := le_klTermUpperNat (n := n) (s := s) (κ := κ) hscale heps0 heps1 (by omega)
  have h2 := klLambda2LowerNat_le (n := n) (t := t) hscale heps0 heps1 htn
  have hcast :
      (((n.choose s : ℤ) * ((klTermUpperNat scale n s κ epsNum epsDen : ℤ) -
          (klLambda2LowerNat scale n t epsNum epsDen : ℤ)) : ℤ) : ℝ) / (scale : ℝ) =
        (n.choose s : ℝ) * (((klTermUpperNat scale n s κ epsNum epsDen : ℕ) : ℝ) / (scale : ℝ) -
          ((klLambda2LowerNat scale n t epsNum epsDen : ℕ) : ℝ) / (scale : ℝ)) := by
    push_cast; field_simp [hsR]
  rw [hcast]; exact mul_le_mul_of_nonneg_left (sub_le_sub h1 h2) (Nat.cast_nonneg _)

private lemma zpow_neg_mul_nat_eq_inv_pow (m t : ℕ) :
    (2 : ℝ) ^ (-(m * t : ℤ)) = ((2 : ℝ) ^ (m * t))⁻¹ := by
  rw [show (-(m * t : ℤ)) = -((m * t : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

/-- Strict rational lower bound `(lowNum : ℝ) / lowDen < malfunctionKLApprox n m t κ sMax ε`
from a decidable scaled-integer inequality. -/
theorem lt_malfunctionKLApprox_of_int {scale n m t κ sMax epsNum epsDen lowNum lowDen : ℕ}
    {ε : ℝ} (hε : ε = (epsNum : ℝ) / (epsDen : ℝ)) (hscale : 0 < scale) (hlowDen : 0 < lowDen)
    (heps0 : 0 < epsNum) (heps1 : epsNum < epsDen)
    (hsn : sMax + κ + 1 < 2 * n) (htn : t + 1 < n)
    (hcert : (lowNum : ℤ) * (scale : ℤ) * (fastPowNat 2 (m * t) : ℤ) <
      malfunctionKLSumLowerInt scale n t κ sMax epsNum epsDen * (lowDen : ℤ)) :
    (lowNum : ℝ) / (lowDen : ℝ) < malfunctionKLApprox n m t κ sMax ε := by
  subst hε
  refine lt_of_lt_of_le ?_ (malfunctionKLApprox_ge_of_int hscale heps0 heps1 hsn htn)
  rw [zpow_neg_mul_nat_eq_inv_pow, ← div_eq_mul_inv, div_div,
    div_lt_div_iff₀ (Nat.cast_pos.mpr hlowDen) (by positivity)]
  rw [fastPowNat_eq_pow] at hcert
  have hcertR := Int.cast_lt (R := ℝ).mpr hcert; push_cast at hcertR; linarith

/-- Non-strict rational lower bound
`(lowNum : ℝ) / lowDen ≤ malfunctionKLApprox n m t κ sMax ε` from `decide`. -/
theorem le_malfunctionKLApprox_of_int {scale n m t κ sMax epsNum epsDen lowNum lowDen : ℕ}
    {ε : ℝ} (hε : ε = (epsNum : ℝ) / (epsDen : ℝ)) (hscale : 0 < scale) (hlowDen : 0 < lowDen)
    (heps0 : 0 < epsNum) (heps1 : epsNum < epsDen)
    (hsn : sMax + κ + 1 < 2 * n) (htn : t + 1 < n)
    (hcert : (lowNum : ℤ) * (scale : ℤ) * (fastPowNat 2 (m * t) : ℤ) ≤
      malfunctionKLSumLowerInt scale n t κ sMax epsNum epsDen * (lowDen : ℤ)) :
    (lowNum : ℝ) / (lowDen : ℝ) ≤ malfunctionKLApprox n m t κ sMax ε := by
  subst hε
  refine le_trans ?_ (malfunctionKLApprox_ge_of_int hscale heps0 heps1 hsn htn)
  rw [zpow_neg_mul_nat_eq_inv_pow, ← div_eq_mul_inv, div_div,
    div_le_div_iff₀ (Nat.cast_pos.mpr hlowDen) (by positivity)]
  rw [fastPowNat_eq_pow] at hcert
  have hcertR := Int.cast_le (R := ℝ).mpr hcert; push_cast at hcertR; linarith

/-- Strict rational upper bound `malfunctionKLApprox n m t κ sMax ε < (highNum : ℝ) / highDen`
from a decidable scaled-integer inequality. -/
theorem malfunctionKLApprox_lt_of_int_rat
    {scale n m t κ sMax epsNum epsDen highNum highDen : ℕ}
    {ε : ℝ} (hε : ε = (epsNum : ℝ) / (epsDen : ℝ)) (hscale : 0 < scale) (hhighDen : 0 < highDen)
    (heps0 : 0 < epsNum) (heps1 : epsNum < epsDen)
    (hsn : sMax + κ + 1 < 2 * n) (htn : t + 1 < n)
    (hcert : malfunctionKLSumUpperInt scale n t κ sMax epsNum epsDen * (highDen : ℤ) <
      (highNum : ℤ) * (scale : ℤ) * (fastPowNat 2 (m * t) : ℤ)) :
    malfunctionKLApprox n m t κ sMax ε < (highNum : ℝ) / (highDen : ℝ) := by
  subst hε
  refine lt_of_le_of_lt (malfunctionKLApprox_le_of_int hscale heps0 heps1 hsn htn) ?_
  rw [zpow_neg_mul_nat_eq_inv_pow, ← div_eq_mul_inv, div_div,
    div_lt_div_iff₀ (by positivity) (Nat.cast_pos.mpr hhighDen)]
  rw [fastPowNat_eq_pow] at hcert
  have hcertR := Int.cast_lt (R := ℝ).mpr hcert; push_cast at hcertR; linarith

/-- Non-strict rational upper bound
`malfunctionKLApprox n m t κ sMax ε ≤ (highNum : ℝ) / highDen` from `decide`. -/
theorem malfunctionKLApprox_le_of_int_rat
    {scale n m t κ sMax epsNum epsDen highNum highDen : ℕ}
    {ε : ℝ} (hε : ε = (epsNum : ℝ) / (epsDen : ℝ)) (hscale : 0 < scale) (hhighDen : 0 < highDen)
    (heps0 : 0 < epsNum) (heps1 : epsNum < epsDen)
    (hsn : sMax + κ + 1 < 2 * n) (htn : t + 1 < n)
    (hcert : malfunctionKLSumUpperInt scale n t κ sMax epsNum epsDen * (highDen : ℤ) ≤
      (highNum : ℤ) * (scale : ℤ) * (fastPowNat 2 (m * t) : ℤ)) :
    malfunctionKLApprox n m t κ sMax ε ≤ (highNum : ℝ) / (highDen : ℝ) := by
  subst hε
  refine le_trans (malfunctionKLApprox_le_of_int hscale heps0 heps1 hsn htn) ?_
  rw [zpow_neg_mul_nat_eq_inv_pow, ← div_eq_mul_inv, div_div,
    div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hhighDen)]
  rw [fastPowNat_eq_pow] at hcert
  have hcertR := Int.cast_le (R := ℝ).mpr hcert; push_cast at hcertR; linarith

/-- Strict scientific-notation lower bound
`(lowNum : ℝ) / 10 ^ exp10 < malfunctionKLApprox n m t κ sMax ε` using `fastPowNat`. -/
theorem lt_malfunctionKLApprox_of_pow10 {scaleExp n m t κ sMax epsNum epsDen lowNum exp10 : ℕ}
    {ε : ℝ} (hε : ε = (epsNum : ℝ) / (epsDen : ℝ))
    (heps0 : 0 < epsNum) (heps1 : epsNum < epsDen)
    (hsn : sMax + κ + 1 < 2 * n) (htn : t + 1 < n)
    (hcert : (lowNum : ℤ) * (fastPowNat 10 scaleExp : ℤ) * (fastPowNat 2 (m * t) : ℤ) <
      malfunctionKLSumLowerInt (fastPowNat 10 scaleExp) n t κ sMax epsNum epsDen *
        (fastPowNat 10 exp10 : ℤ)) :
    (lowNum : ℝ) / (10 : ℝ) ^ exp10 < malfunctionKLApprox n m t κ sMax ε := by
  have h := lt_malfunctionKLApprox_of_int hε (fastPowNat_pos (by decide) scaleExp)
    (fastPowNat_pos (by decide) exp10) heps0 heps1 hsn htn hcert
  rwa [fastPowNat_eq_pow 10 exp10, Nat.cast_pow, Nat.cast_ofNat] at h

/-- Non-strict scientific-notation lower bound
`(lowNum : ℝ) / 10 ^ exp10 ≤ malfunctionKLApprox n m t κ sMax ε` using `fastPowNat`. -/
theorem le_malfunctionKLApprox_of_pow10 {scaleExp n m t κ sMax epsNum epsDen lowNum exp10 : ℕ}
    {ε : ℝ} (hε : ε = (epsNum : ℝ) / (epsDen : ℝ))
    (heps0 : 0 < epsNum) (heps1 : epsNum < epsDen)
    (hsn : sMax + κ + 1 < 2 * n) (htn : t + 1 < n)
    (hcert : (lowNum : ℤ) * (fastPowNat 10 scaleExp : ℤ) * (fastPowNat 2 (m * t) : ℤ) ≤
      malfunctionKLSumLowerInt (fastPowNat 10 scaleExp) n t κ sMax epsNum epsDen *
        (fastPowNat 10 exp10 : ℤ)) :
    (lowNum : ℝ) / (10 : ℝ) ^ exp10 ≤ malfunctionKLApprox n m t κ sMax ε := by
  have h := le_malfunctionKLApprox_of_int hε (fastPowNat_pos (by decide) scaleExp)
    (fastPowNat_pos (by decide) exp10) heps0 heps1 hsn htn hcert
  rwa [fastPowNat_eq_pow 10 exp10, Nat.cast_pow, Nat.cast_ofNat] at h

/-- Strict scientific-notation upper bound
`malfunctionKLApprox n m t κ sMax ε < (highNum : ℝ) / 10 ^ exp10` using `fastPowNat`. -/
theorem malfunctionKLApprox_lt_of_pow10 {scaleExp n m t κ sMax epsNum epsDen highNum exp10 : ℕ}
    {ε : ℝ} (hε : ε = (epsNum : ℝ) / (epsDen : ℝ))
    (heps0 : 0 < epsNum) (heps1 : epsNum < epsDen)
    (hsn : sMax + κ + 1 < 2 * n) (htn : t + 1 < n)
    (hcert : malfunctionKLSumUpperInt (fastPowNat 10 scaleExp) n t κ sMax epsNum epsDen *
        (fastPowNat 10 exp10 : ℤ) <
      (highNum : ℤ) * (fastPowNat 10 scaleExp : ℤ) * (fastPowNat 2 (m * t) : ℤ)) :
    malfunctionKLApprox n m t κ sMax ε < (highNum : ℝ) / (10 : ℝ) ^ exp10 := by
  have h := malfunctionKLApprox_lt_of_int_rat hε (fastPowNat_pos (by decide) scaleExp)
    (fastPowNat_pos (by decide) exp10) heps0 heps1 hsn htn hcert
  rwa [fastPowNat_eq_pow 10 exp10, Nat.cast_pow, Nat.cast_ofNat] at h

/-- Non-strict scientific-notation upper bound
`malfunctionKLApprox n m t κ sMax ε ≤ (highNum : ℝ) / 10 ^ exp10` using `fastPowNat`. -/
theorem malfunctionKLApprox_le_of_pow10 {scaleExp n m t κ sMax epsNum epsDen highNum exp10 : ℕ}
    {ε : ℝ} (hε : ε = (epsNum : ℝ) / (epsDen : ℝ))
    (heps0 : 0 < epsNum) (heps1 : epsNum < epsDen)
    (hsn : sMax + κ + 1 < 2 * n) (htn : t + 1 < n)
    (hcert : malfunctionKLSumUpperInt (fastPowNat 10 scaleExp) n t κ sMax epsNum epsDen *
        (fastPowNat 10 exp10 : ℤ) ≤
      (highNum : ℤ) * (fastPowNat 10 scaleExp : ℤ) * (fastPowNat 2 (m * t) : ℤ)) :
    malfunctionKLApprox n m t κ sMax ε ≤ (highNum : ℝ) / (10 : ℝ) ^ exp10 := by
  have h := malfunctionKLApprox_le_of_int_rat hε (fastPowNat_pos (by decide) scaleExp)
    (fastPowNat_pos (by decide) exp10) heps0 heps1 hsn htn hcert
  rwa [fastPowNat_eq_pow 10 exp10, Nat.cast_pow, Nat.cast_ofNat] at h

end MasterSandwichTheorems

/-! ### 5. Exact Scaled-Integer Evaluators for Binomial-Tail Malfunction Approximations -/

section ExactBinomialEvaluators

/-- Exact integer numerator of `InformationTheory.bscTailProb n (epsNum / epsDen) k` over
common denominator `epsDen ^ n`. -/
def bscTailNumeratorInt (n epsNum epsDen k : ℕ) : ℤ :=
  binomWeightedIntLoop n
    (fun h ↦ if k ≤ h then
      (fastPowNat epsNum h : ℤ) * (fastPowNat (epsDen - epsNum) (n - h) : ℤ) else 0)
    (n + 1) 0 1 0

/-- Exact real identity expressing `InformationTheory.bscTailProb n (epsNum / epsDen) k` as
`bscTailNumeratorInt n epsNum epsDen k / epsDen ^ n` when `0 < epsDen` and `epsNum ≤ epsDen`. -/
theorem bscTailProb_eq_bscTailNumeratorInt {n epsNum epsDen : ℕ} (k : ℕ)
    (hepsDen : 0 < epsDen) (hepsLe : epsNum ≤ epsDen) :
    InformationTheory.bscTailProb n ((epsNum : ℝ) / (epsDen : ℝ)) k =
      (bscTailNumeratorInt n epsNum epsDen k : ℝ) / (epsDen : ℝ) ^ n := by
  have hd : (epsDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hepsDen.ne'
  have hsub : ((epsDen - epsNum : ℕ) : ℝ) = (epsDen : ℝ) - (epsNum : ℝ) :=
    Nat.cast_sub hepsLe
  rw [bscTailNumeratorInt, binomWeightedIntLoop_zero_eq_sum, Int.cast_sum, Finset.sum_div,
    InformationTheory.bscTailProb_def]
  have hfilter : Finset.Icc k n = (Finset.range (n + 1)).filter (fun h ↦ k ≤ h) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have hle : h ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  split_ifs with hkh
  · rw [InformationTheory.bscShellProb_def, one_sub_div hd, ← hsub, div_pow, div_pow,
      fastPowNat_eq_pow, fastPowNat_eq_pow]
    push_cast
    rw [mul_assoc, div_mul_div_comm, ← pow_add, show h + (n - h) = n by omega]; ring
  · simp

/-- Exact integer numerator of `malfunctionBinomialApprox n m t κ sMax (epsNum / epsDen)` over
common denominator `epsDen ^ n * 2 ^ (m * t)`. -/
def malfunctionBinomialNumeratorInt (n t κ sMax epsNum epsDen : ℕ) : ℤ :=
  strictInt (bscTailNumeratorInt n epsNum epsDen (t + 1)) fun tailT1 ↦
    binomWeightedIntLoop n
      (fun s ↦ bscTailNumeratorInt n epsNum epsDen ((s + κ + 2) / 2) - tailT1)
      (sMax + 1) 0 1 0

/-- Exact rational-denominator evaluation of `malfunctionBinomialApprox` via
`malfunctionBinomialNumeratorInt` when `0 < epsDen` and `epsNum ≤ epsDen`. -/
theorem malfunctionBinomialApprox_eq_of_int {n m t κ sMax epsNum epsDen : ℕ}
    (hepsDen : 0 < epsDen) (hepsLe : epsNum ≤ epsDen) :
    malfunctionBinomialApprox n m t κ sMax ((epsNum : ℝ) / (epsDen : ℝ)) =
      (malfunctionBinomialNumeratorInt n t κ sMax epsNum epsDen : ℝ) /
        ((epsDen : ℝ) ^ n * (2 : ℝ) ^ (m * t)) := by
  have hdn : (epsDen : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hepsDen.ne')
  rw [malfunctionBinomialApprox_def, zpow_neg_mul_nat_eq_inv_pow, mul_comm, ← div_eq_mul_inv,
    malfunctionBinomialNumeratorInt, strictInt_eq, binomWeightedIntLoop_zero_eq_sum,
    Int.cast_sum, ← div_div]
  congr 1; rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [condErrorPatternProbApprox_def, bscTailProb_eq_bscTailNumeratorInt _ hepsDen hepsLe,
    bscTailProb_eq_bscTailNumeratorInt _ hepsDen hepsLe]
  push_cast; field_simp [hdn]

/-- Strict scientific-notation lower bound
`(lowNum : ℝ) / 10 ^ exp10 < malfunctionBinomialApprox n m t κ sMax ε` from `decide`. -/
theorem lt_malfunctionBinomialApprox_of_pow10 {n m t κ sMax epsNum epsDen lowNum exp10 : ℕ}
    {ε : ℝ} (hε : ε = (epsNum : ℝ) / (epsDen : ℝ))
    (hepsDen : 0 < epsDen) (hepsLe : epsNum ≤ epsDen)
    (hcert : (lowNum : ℤ) * (fastPowNat epsDen n : ℤ) * (fastPowNat 2 (m * t) : ℤ) <
      malfunctionBinomialNumeratorInt n t κ sMax epsNum epsDen * (fastPowNat 10 exp10 : ℤ)) :
    (lowNum : ℝ) / (10 : ℝ) ^ exp10 < malfunctionBinomialApprox n m t κ sMax ε := by
  subst hε
  rw [malfunctionBinomialApprox_eq_of_int hepsDen hepsLe, div_lt_div_iff₀ (by positivity)
    (mul_pos (pow_pos (Nat.cast_pos.mpr hepsDen) n) (by positivity))]
  rw [fastPowNat_eq_pow, fastPowNat_eq_pow, fastPowNat_eq_pow] at hcert
  have hcertR := Int.cast_lt (R := ℝ).mpr hcert; push_cast at hcertR; linarith

/-- Strict scientific-notation upper bound
`malfunctionBinomialApprox n m t κ sMax ε < (highNum : ℝ) / 10 ^ exp10` from `decide`. -/
theorem malfunctionBinomialApprox_lt_of_pow10 {n m t κ sMax epsNum epsDen highNum exp10 : ℕ}
    {ε : ℝ} (hε : ε = (epsNum : ℝ) / (epsDen : ℝ))
    (hepsDen : 0 < epsDen) (hepsLe : epsNum ≤ epsDen)
    (hcert :
      malfunctionBinomialNumeratorInt n t κ sMax epsNum epsDen * (fastPowNat 10 exp10 : ℤ) <
        (highNum : ℤ) * (fastPowNat epsDen n : ℤ) * (fastPowNat 2 (m * t) : ℤ)) :
    malfunctionBinomialApprox n m t κ sMax ε < (highNum : ℝ) / (10 : ℝ) ^ exp10 := by
  subst hε
  rw [malfunctionBinomialApprox_eq_of_int hepsDen hepsLe,
    div_lt_div_iff₀ (mul_pos (pow_pos (Nat.cast_pos.mpr hepsDen) n) (by positivity))
      (by positivity)]
  rw [fastPowNat_eq_pow, fastPowNat_eq_pow, fastPowNat_eq_pow] at hcert
  have hcertR := Int.cast_lt (R := ℝ).mpr hcert; push_cast at hcertR; linarith

/-! ### 6. Kernel Reduction Smoke Checks -/

private theorem smoke_kl_and_binomial_31 :
    (125561 : ℝ) / (10 : ℝ) ^ 9 < malfunctionKLApprox 31 5 3 2 1 (1 / 100) ∧
      malfunctionKLApprox 31 5 3 2 1 (1 / 100) < (125562 : ℝ) / (10 : ℝ) ^ 9 ∧
      (3724 : ℝ) / (10 : ℝ) ^ 8 < malfunctionBinomialApprox 31 5 3 2 1 (1 / 100) ∧
      malfunctionBinomialApprox 31 5 3 2 1 (1 / 100) < (3725 : ℝ) / (10 : ℝ) ^ 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using lt_malfunctionKLApprox_of_pow10 (scaleExp := 20) (epsNum := 1) (epsDen := 100)
      (lowNum := 125561) (exp10 := 9) (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · simpa using malfunctionKLApprox_lt_of_pow10 (scaleExp := 20) (epsNum := 1) (epsDen := 100)
      (highNum := 125562) (exp10 := 9) (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · simpa using lt_malfunctionBinomialApprox_of_pow10 (epsNum := 1) (epsDen := 100)
      (lowNum := 3724) (exp10 := 8) (by norm_num) (by decide) (by decide) (by decide)
  · simpa using malfunctionBinomialApprox_lt_of_pow10 (epsNum := 1) (epsDen := 100)
      (highNum := 3725) (exp10 := 8) (by norm_num) (by decide) (by decide) (by decide)

private theorem smoke_kl_1024_and_16384 :
    (185604 : ℝ) / (10 : ℝ) ^ 31 < malfunctionKLApprox 1024 10 17 6 11 (3 / 400) ∧
      malfunctionKLApprox 1024 10 17 6 11 (3 / 400) < (185605 : ℝ) / (10 : ℝ) ^ 31 ∧
      (649436 : ℝ) / (10 : ℝ) ^ 124 < malfunctionKLApprox 16384 14 72 6 66 (1 / 400) ∧
      malfunctionKLApprox 16384 14 72 6 66 (1 / 400) < (649437 : ℝ) / (10 : ℝ) ^ 124 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using lt_malfunctionKLApprox_of_pow10 (scaleExp := 30) (epsNum := 3) (epsDen := 400)
      (lowNum := 185604) (exp10 := 31) (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · simpa using malfunctionKLApprox_lt_of_pow10 (scaleExp := 30) (epsNum := 3) (epsDen := 400)
      (highNum := 185605) (exp10 := 31) (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · simpa using lt_malfunctionKLApprox_of_pow10 (scaleExp := 25) (epsNum := 1) (epsDen := 400)
      (lowNum := 649436) (exp10 := 124) (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · simpa using malfunctionKLApprox_lt_of_pow10 (scaleExp := 25) (epsNum := 1) (epsDen := 400)
      (highNum := 649437) (exp10 := 124) (by norm_num) (by decide) (by decide) (by decide)
      (by decide) (by decide)

end ExactBinomialEvaluators

end Papers.arxiv_2306_08533

end
