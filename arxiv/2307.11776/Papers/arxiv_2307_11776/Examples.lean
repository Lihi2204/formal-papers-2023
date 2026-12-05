module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghavendra N Bhat, Cristian Cobeli,
   Alexandru Zaharescu, "On Quasi-Periodicity in Proth-Gilbreath Triangles", arXiv:2307.11776,
   https://arxiv.org/abs/2307.11776. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11776.LeapFixedPoints
public import Papers.arxiv_2307_11776.MersenneSeries

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic Ducci-Type Examples and Multi-Representation Case Studies

This module formalizes all four explicit binary Proth--Gilbreath case studies from Section 1
(lines 667--745) and Section 7 (lines 1389--1554) of Raghavendra N. Bhat, Cristian Cobeli, and
Alexandru Zaharescu, *On Quasi-Periodicity in Proth-Gilbreath Triangles* (`arXiv:2307.11776v1`,
`ACR_periodicity_arxiv.tex`):

1. **Section 7.1 (`Example \delta`)**: the period-$5$ sequence
   $\bdelta = (1, 0, 0, 0, 1, \dots)$ with exact Proth--Gilbreath row period $15$, strict minimal
   quotient period $3$ under $\widehat{\Psi}$, and rational representations
   $\phi(\bdelta) = (1 + X^4) / (1 + X^5) = (1 + X + X^2 + X^3) / ((1 + X)^3 + X^4)$.
2. **Section 7.2 (`Example \gamma`)**: the period-$7$ cycle sequence $\bgamma =
   (1, 0, 0, 0, 1, 0, 0, \dots)$ (together with the initial sequence $(1, 1, 0, 0, 0, 1, 1, \dots)$
   whose next row shifted by $4$ equals $\bgamma$), having row period $7$, $7$-leap fixed-point
   property, non-fixed-point status (`¬ IsPGFixedPoint seqGamma`), and rational representations
   $\phi(\bgamma) = (1 + X^4) / (1 + X^7) = (1 + X + X^2 + X^3) / ((1 + X)^7 + X^7)$.
3. **Section 7.3 (`Example \nu`)**: the period-$5$ pre-cycle sequence
   $\bnu = (1, 0, 0, 0, 0, \dots)$ mapping in one step to $\bdelta$, which is not an $l$-leap fixed
   point for any $l \ge 1$ and whose series $\phi(\bnu) = 1 / (1 + X^5)$ admits no representation
   $P(X) / ((1 + X)^l + X^r)$ or $P(X) / (X^r(1 + X)^l + 1)$ for any $l \ge 1$ and $r \ge 0$.
4. **Section 1 & Section 7.4 (`Example \iota`)**: the period-$127$ sequence $\biota$ supported on
   the $64$-element set $\mathcal{M} \subset [0, 126]$, its degree-$126$ numerator $Q(X)$, its
   simultaneous $(l_1, r_1) = (3, 21)$ and $(l_2, r_2) = (2, 14)$ rational representations, its
   reduced $\gcd(3, 2) = 1$ representation $X(1 + X^5) / (1 + X + X^7)$, and the complete
   $20$-factor polynomial factorization of $Q(X)$ over $\mathbb{F}_2[X]$.

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `seqDelta`, `isBinary_seqDelta`, `absDiffNextRow_iterate_three_seqDelta`,
  `absDiffNextRow_iterate_15_seqDelta`, `absDiffNextRow_iterate_ne_seqDelta_of_lt_15`,
  `isLeapFixedPoint_three_seqDelta`, `pgQuotOp_iterate_three_mul_seqDelta`,
  `not_isLeapFixedPoint_one_seqDelta`, `not_isLeapFixedPoint_two_seqDelta`,
  `phiF2_seqDelta_laurent`.
- `seqGamma`, `seqGammaInit`, `absDiffNextRow_seqGammaInit_add_four`,
  `absDiffNextRow_iterate_seven_seqGamma`, `isLeapFixedPoint_seven_seqGamma`,
  `not_isPGFixedPoint_seqGamma`, `phiF2_seqGamma_laurent`,
  `not_phiF2_seqGammaInit_eq_gamma_laurent`.
- `seqNu`, `absDiffNextRow_seqNu`, `not_isLeapFixedPoint_seqNu`, `phiF2_seqNu_laurent`,
  `not_exists_leap_ratio_seqNu`.
- `listM`, `setM`, `mem_setM_iff_mem_listM`, `card_setM`, `seqIota`, `polyQ`, `natDegree_polyQ`,
  `phiF2_seqIota_mersenne`, `phiF2_seqIota_laurent`, `phiF2_seqIota_eqPolyP1`,
  `phiF2_seqIota_eqPolyP2`, `polyQ_factorization`.

## Source correspondence

- `ACR_periodicity_arxiv.tex`:
  - Section 1 (`\label{eqfdeX}`, lines 667--745) and
    Section 7.4 (lines 1517--1553): `setM`, `card_setM`, `seqIota`, `polyQ`, `natDegree_polyQ`,
    `phiF2_seqIota_mersenne`, `phiF2_seqIota_laurent`, `phiF2_seqIota_eqPolyP1`,
    `phiF2_seqIota_eqPolyP2`, `polyQ_factorization`.
  - Section 7.1 (`\label{eqDelta1}`, lines 1401--1445): `seqDelta`,
    `absDiffNextRow_iterate_15_seqDelta`, `isLeapFixedPoint_three_seqDelta`,
    `not_isLeapFixedPoint_one_seqDelta`, `not_isLeapFixedPoint_two_seqDelta`,
    `phiF2_seqDelta_laurent`.
  - Section 7.2 (lines 1449--1480): `seqGamma`, `seqGammaInit`,
    `absDiffNextRow_seqGammaInit_add_four`, `absDiffNextRow_iterate_seven_seqGamma`,
    `not_isPGFixedPoint_seqGamma`, `phiF2_seqGamma_laurent`,
    `not_phiF2_seqGammaInit_eq_gamma_laurent`.
  - Section 7.3 (lines 1483--1514): `seqNu`, `absDiffNextRow_seqNu`, `not_isLeapFixedPoint_seqNu`,
    `phiF2_seqNu_laurent`, `not_exists_leap_ratio_seqNu`.

## Formalization notes

In Section 7.2 (lines 1449--1480), line 1450 introduces `seqGammaInit` $= (1,1,0,0,0,1,1,\dots)$,
whereas lines 1455--1479 display `seqGamma` $= (1,0,0,0,1,0,0,\dots)$
(`absDiffNextRow_seqGammaInit_add_four`) and $(1 + X^4)/(1 + X^7)$ (`phiF2_seqGamma_laurent`,
refuted for `seqGammaInit` by `not_phiF2_seqGammaInit_eq_gamma_laurent`); see `README.md`.
-/

public section

namespace Papers.arxiv_2307_11776

open Finset PaperLib
open scoped PowerSeries

/-! ### 1. Fast $\mathbb{F}_2[X]$ Bit-Vector Evaluator -/

section BitPolyEval

private theorem poly_zmod2_add_self'' (P : Polynomial (ZMod 2)) : P + P = 0 := by
  ext n
  have h : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> decide
  simp [h]

private theorem poly_zmod2_sub_eq_add'' (P Q : Polynomial (ZMod 2)) : P - Q = P + Q := by
  ext n
  simp [sub_eq_add_neg]

private noncomputable def bitVecToPoly : List Bool → Polynomial (ZMod 2)
  | [] => 0
  | b :: bs => (if b then 1 else 0) + Polynomial.X * bitVecToPoly bs

private def addBitVec : List Bool → List Bool → List Bool
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => bne x y :: addBitVec xs ys

private theorem bitVecToPoly_add :
    ∀ xs ys : List Bool, bitVecToPoly (addBitVec xs ys) = bitVecToPoly xs + bitVecToPoly ys
  | [], ys => by simp [addBitVec, bitVecToPoly]
  | x :: xs, [] => by simp [addBitVec, bitVecToPoly]
  | x :: xs, y :: ys => by
    simp only [addBitVec, bitVecToPoly, bitVecToPoly_add xs ys]
    cases x <;> cases y
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      ring
    · simp only [Bool.bne_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, zero_add]
      ring
    · simp only [Bool.bne_false, ↓reduceIte, Bool.false_eq_true, zero_add]
      ring
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      calc Polynomial.X * (bitVecToPoly xs + bitVecToPoly ys)
          = (1 + 1) + Polynomial.X * (bitVecToPoly xs + bitVecToPoly ys) := by
              rw [poly_zmod2_add_self'', zero_add]
        _ = 1 + Polynomial.X * bitVecToPoly xs + (1 + Polynomial.X * bitVecToPoly ys) := by ring

private def trimBitVec : List Bool → List Bool
  | [] => []
  | b :: bs =>
      match trimBitVec bs with
      | [] => if b then [true] else []
      | cs => b :: cs

private theorem bitVecToPoly_trim :
    ∀ xs : List Bool, bitVecToPoly (trimBitVec xs) = bitVecToPoly xs
  | [] => rfl
  | b :: bs => by
    dsimp only [trimBitVec]
    have ih := bitVecToPoly_trim bs
    cases h : trimBitVec bs with
    | nil =>
      rw [h] at ih
      dsimp only [bitVecToPoly] at ih
      cases b <;> simp [bitVecToPoly, ← ih]
    | cons c cs =>
      rw [h] at ih
      dsimp only [bitVecToPoly] at ih ⊢
      rw [ih]

private def mulBitVec : List Bool → List Bool → List Bool
  | [], _ => []
  | false :: xs, ys => false :: mulBitVec xs ys
  | true :: xs, ys => addBitVec ys (false :: mulBitVec xs ys)

private theorem bitVecToPoly_mul :
    ∀ xs ys : List Bool, bitVecToPoly (mulBitVec xs ys) = bitVecToPoly xs * bitVecToPoly ys
  | [], _ => by simp [mulBitVec, bitVecToPoly]
  | false :: xs, ys => by
    simp only [mulBitVec, bitVecToPoly, Bool.false_eq_true, ↓reduceIte, zero_add,
      bitVecToPoly_mul xs ys]
    ring
  | true :: xs, ys => by
    simp only [mulBitVec, bitVecToPoly, ↓reduceIte, bitVecToPoly_add, Bool.false_eq_true, zero_add,
      bitVecToPoly_mul xs ys]
    ring

private def mulTrimBitVec (xs ys : List Bool) : List Bool :=
  trimBitVec (mulBitVec xs ys)

private theorem bitVecToPoly_mulTrim (xs ys : List Bool) :
    bitVecToPoly (mulTrimBitVec xs ys) = bitVecToPoly xs * bitVecToPoly ys := by
  rw [mulTrimBitVec, bitVecToPoly_trim, bitVecToPoly_mul]

private def monoBitVec : ℕ → List Bool
  | 0 => [true]
  | n + 1 => false :: monoBitVec n

private theorem bitVecToPoly_monoBitVec :
    ∀ n : ℕ, bitVecToPoly (monoBitVec n) = Polynomial.X ^ n
  | 0 => by simp [monoBitVec, bitVecToPoly]
  | n + 1 => by
    simp only [monoBitVec, bitVecToPoly, Bool.false_eq_true, ↓reduceIte, zero_add,
      bitVecToPoly_monoBitVec n]
    ring

/-- Sum of monomials $\sum_{e \in \mathrm{es}} X^e \in \mathbb{F}_2[X]$ for an exponent list `es`.
-/
noncomputable def expsToPoly (es : List ℕ) : Polynomial (ZMod 2) :=
  (es.map fun e ↦ (Polynomial.X : Polynomial (ZMod 2)) ^ e).sum

private theorem expsToPoly_append (xs ys : List ℕ) :
    expsToPoly (xs ++ ys) = expsToPoly xs + expsToPoly ys := by
  simp [expsToPoly, List.map_append, List.sum_append]

private def expsToBitVec : List ℕ → List Bool
  | [] => []
  | e :: es => trimBitVec (addBitVec (monoBitVec e) (expsToBitVec es))

private theorem bitVecToPoly_expsToBitVec :
    ∀ es : List ℕ, bitVecToPoly (expsToBitVec es) = expsToPoly es
  | [] => by simp [expsToBitVec, expsToPoly, bitVecToPoly]
  | e :: es => by
    rw [expsToBitVec, bitVecToPoly_trim, bitVecToPoly_add, bitVecToPoly_monoBitVec,
      bitVecToPoly_expsToBitVec es, expsToPoly, expsToPoly, List.map_cons, List.sum_cons]

private theorem expsToPoly_mul_eq_of_trim {a b c d : List ℕ}
    (h : mulTrimBitVec (expsToBitVec a) (expsToBitVec b) =
      mulTrimBitVec (expsToBitVec c) (expsToBitVec d)) :
    expsToPoly a * expsToPoly b = expsToPoly c * expsToPoly d := by
  rw [← bitVecToPoly_expsToBitVec a, ← bitVecToPoly_expsToBitVec b, ← bitVecToPoly_mulTrim,
    h, bitVecToPoly_mulTrim, bitVecToPoly_expsToBitVec, bitVecToPoly_expsToBitVec]

private def powOneAddXBitVec : ℕ → List Bool
  | 0 => [true]
  | l + 1 => mulTrimBitVec [true, true] (powOneAddXBitVec l)

private theorem bitVecToPoly_powOneAddXBitVec :
    ∀ l : ℕ, bitVecToPoly (powOneAddXBitVec l) = (1 + Polynomial.X) ^ l
  | 0 => by simp [powOneAddXBitVec, bitVecToPoly]
  | l + 1 => by
    rw [powOneAddXBitVec, bitVecToPoly_mulTrim, bitVecToPoly_powOneAddXBitVec l]
    have h1X : bitVecToPoly [true, true] = 1 + Polynomial.X := by simp [bitVecToPoly]
    rw [h1X, pow_succ']

private theorem leapDenom1_eq_expsToPoly {l r : ℕ} {es : List ℕ}
    (h : trimBitVec (addBitVec (powOneAddXBitVec l) (monoBitVec r)) = expsToBitVec es) :
    leapDenom1 l r = expsToPoly es := by
  rw [leapDenom1_def, ← bitVecToPoly_powOneAddXBitVec l, ← bitVecToPoly_monoBitVec r,
    ← bitVecToPoly_add, ← bitVecToPoly_trim, h, bitVecToPoly_expsToBitVec]

private theorem leapDenom1_laurent_ne_zero {l : ℕ} (hl : 1 ≤ l) (r : ℕ) :
    ((leapDenom1 l r : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ≠ 0 := by
  intro hz
  have hps := HahnSeries.ofPowerSeries_injective (hz.trans (map_zero _).symm)
  exact leapDenom1_ne_zero hl r (Polynomial.coe_eq_zero_iff.mp hps)

end BitPolyEval

/-! ### 2. Section 7.1: Example $\bdelta$ -/

/-- The period-`5` binary sequence $\bdelta = (1, 0, 0, 0, 1, 1, 0, 0, 0, 1, \dots)$ of Section 7.1
(line 1405). -/
def seqDelta (k : ℕ) : ℕ :=
  if k % 5 = 0 ∨ k % 5 = 4 then 1 else 0

theorem seqDelta_apply (k : ℕ) :
    seqDelta k = if k % 5 = 0 ∨ k % 5 = 4 then 1 else 0 := by rfl

/-- `seqDelta` is binary (`IsBinary seqDelta`). -/
theorem isBinary_seqDelta : IsBinary seqDelta :=
  isBinary_iff.mpr fun k ↦ by
    rw [seqDelta_apply]
    split_ifs <;> omega

private theorem periodic_five_absDiffNextRow {u : ℕ → ℕ} (hper : ∀ k, u (k + 5) = u k) :
    ∀ k, Nat.absDiffNextRow u (k + 5) = Nat.absDiffNextRow u k := by
  intro k
  rw [Nat.absDiffNextRow_apply, Nat.absDiffNextRow_apply,
    show k + 5 + 1 = (k + 1) + 5 by omega, hper (k + 1), hper k]

private theorem periodic_five_iterate {u : ℕ → ℕ} (hper : ∀ k, u (k + 5) = u k) (j : ℕ) :
    ∀ k, (Nat.absDiffNextRow^[j] u) (k + 5) = (Nat.absDiffNextRow^[j] u) k := by
  induction j with
  | zero => exact hper
  | succ j ih =>
    intro k
    rw [Function.iterate_succ_apply']
    exact periodic_five_absDiffNextRow ih k

/-- After `3` iterations of `Nat.absDiffNextRow`, `seqDelta` shifts cyclically by `4` (`-1 mod 5`,
lines 1412--1424). -/
theorem absDiffNextRow_iterate_three_seqDelta (k : ℕ) :
    (Nat.absDiffNextRow^[3] seqDelta) k = seqDelta (k + 4) := by
  have h1 : ∀ n, Nat.absDiffNextRow seqDelta n =
      if n % 5 = 0 ∨ n % 5 = 3 then 1 else 0 := by
    intro n
    rw [Nat.absDiffNextRow_apply, seqDelta_apply, seqDelta_apply]
    have hmod : n % 5 < 5 := Nat.mod_lt n (by omega)
    have hn1 : (n + 1) % 5 = (n % 5 + 1) % 5 := Nat.add_mod n 1 5
    rw [hn1]
    interval_cases n % 5 <;> decide
  have h2 : ∀ n, (Nat.absDiffNextRow^[2] seqDelta) n =
      if n % 5 = 1 then 0 else 1 := by
    intro n
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
      Nat.absDiffNextRow_apply, h1 (n + 1), h1 n]
    have hmod : n % 5 < 5 := Nat.mod_lt n (by omega)
    have hn1 : (n + 1) % 5 = (n % 5 + 1) % 5 := Nat.add_mod n 1 5
    rw [hn1]
    interval_cases n % 5 <;> decide
  rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', Nat.absDiffNextRow_apply,
    h2 (k + 1), h2 k, seqDelta_apply]
  have hmod : k % 5 < 5 := Nat.mod_lt k (by omega)
  have hk1 : (k + 1) % 5 = (k % 5 + 1) % 5 := Nat.add_mod k 1 5
  have hk4 : (k + 4) % 5 = (k % 5 + 4) % 5 := Nat.add_mod k 4 5
  rw [hk1, hk4]
  interval_cases k % 5 <;> decide

/-- `seqDelta` cycles back to itself in `15` Proth--Gilbreath steps (line 1421). -/
theorem absDiffNextRow_iterate_15_seqDelta :
    (Nat.absDiffNextRow^[15] seqDelta) = seqDelta := by
  have hstep : ∀ (m : ℕ) (k : ℕ),
      (Nat.absDiffNextRow^[3 * m] seqDelta) k = seqDelta (k + 4 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro k
      have hcongr : (Nat.absDiffNextRow^[3 * m] seqDelta) = fun n ↦ seqDelta (n + 4 * m) :=
        funext ih
      rw [Nat.mul_succ, Nat.add_comm (3 * m) 3, Function.iterate_add_apply, hcongr,
        Nat.absDiffNextRow_iterate, Nat.absDiffEntry_shift, ← Nat.absDiffNextRow_iterate,
        absDiffNextRow_iterate_three_seqDelta, show k + 4 * m + 4 = k + 4 * (m + 1) by omega]
  ext k
  have h15 := hstep 5 k
  rw [show 3 * 5 = 15 by decide, show k + 4 * 5 = k + 20 by omega] at h15
  rw [h15, seqDelta_apply, seqDelta_apply]
  have hmod : (k + 20) % 5 = k % 5 := by omega
  rw [hmod]

private def absDiffEntryEval (u : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, k => u k
  | j + 1, k => Nat.dist (absDiffEntryEval u j (k + 1)) (absDiffEntryEval u j k)

private theorem absDiffEntry_eq_eval (u : ℕ → ℕ) (j k : ℕ) :
    Nat.absDiffEntry u j k = absDiffEntryEval u j k := by
  induction j generalizing k with
  | zero => exact Nat.absDiffEntry_zero u k
  | succ j ih =>
    rw [Nat.absDiffEntry_succ, absDiffEntryEval, ih (k + 1), ih k]

/-- No positive step `j < 15` fixes `seqDelta` on the nose (`15` is the minimal period). -/
theorem absDiffNextRow_iterate_ne_seqDelta_of_lt_15 {j : ℕ} (hj1 : 1 ≤ j) (hj15 : j < 15) :
    (Nat.absDiffNextRow^[j] seqDelta) ≠ seqDelta := by
  intro heq
  have hval : ∀ k < 5, Nat.absDiffEntry seqDelta j k = seqDelta k := by
    intro k _
    rw [← Nat.absDiffNextRow_iterate, heq]
  have hall : ∀ m ∈ Finset.Ico 1 15,
      ∃ k ∈ Finset.range 5, Nat.absDiffEntry seqDelta m k ≠ seqDelta k := by
    simp only [absDiffEntry_eq_eval]
    decide
  obtain ⟨k, hk_mem, hne⟩ := hall j (Finset.mem_Ico.mpr ⟨hj1, hj15⟩)
  exact hne (hval k (Finset.mem_range.mp hk_mem))

/-- `seqDelta` is a `3`-leap fixed point (`IsLeapFixedPoint 3 seqDelta`, line 1426). -/
theorem isLeapFixedPoint_three_seqDelta : IsLeapFixedPoint 3 seqDelta := by
  rw [isLeapFixedPoint_iff, piNat_shiftTailEquiv_iff_exists_add]
  refine ⟨0, 4, fun k ↦ ?_⟩
  rw [zero_add, absDiffNextRow_iterate_three_seqDelta, add_comm 4 k]

/-- For every `m : ℕ`, `(pgQuotOp^[3 * m]) (pgQuotMk seqDelta) = pgQuotMk seqDelta` (line 1426). -/
theorem pgQuotOp_iterate_three_mul_seqDelta (m : ℕ) :
    (pgQuotOp^[3 * m]) (pgQuotMk seqDelta) = pgQuotMk seqDelta := by
  rw [← isLeapFixedPoint_iff_pgQuotOp_iterate, mul_comm]
  exact isLeapFixedPoint_mul m isLeapFixedPoint_three_seqDelta

private theorem sum_five_window_periodic {u : ℕ → ℕ} (hper : ∀ k, u (k + 5) = u k) (m : ℕ) :
    (∑ i ∈ Finset.range 5, u (m + i)) = ∑ i ∈ Finset.range 5, u i := by
  have hstep : ∀ n : ℕ, (∑ i ∈ Finset.range 5, u (n + 1 + i)) =
      ∑ i ∈ Finset.range 5, u (n + i) := by
    intro n
    rw [Finset.sum_range_succ, Finset.sum_range_succ' _ 4]
    simp only [Nat.add_zero, show n + 1 + 4 = n + 5 by omega, hper n]
    have h4 : ∑ k ∈ Finset.range 4, u (n + 1 + k) =
        ∑ x ∈ Finset.range 4, u (n + (x + 1)) :=
      Finset.sum_congr rfl fun x _ ↦ by congr 1; omega
    omega
  induction m with
  | zero => simp
  | succ m ih => rw [hstep m, ih]

/-- `seqDelta` is not a `2`-leap fixed point (`3` is the minimal positive leap period, line 1426).
-/
theorem not_isLeapFixedPoint_two_seqDelta : ¬ IsLeapFixedPoint 2 seqDelta := by
  rw [isLeapFixedPoint_iff, piNat_shiftTailEquiv_iff_exists_add]
  rintro ⟨m, n, hmn⟩
  have hper0 : ∀ k, seqDelta (k + 5) = seqDelta k := fun k ↦ by simp [seqDelta]
  have hper2 : ∀ k, (Nat.absDiffNextRow^[2] seqDelta) (k + 5) =
      (Nat.absDiffNextRow^[2] seqDelta) k := periodic_five_iterate hper0 2
  have hsum_eq : (∑ i ∈ Finset.range 5, (Nat.absDiffNextRow^[2] seqDelta) (m + i)) =
      ∑ i ∈ Finset.range 5, seqDelta (n + i) :=
    Finset.sum_congr rfl fun i _ ↦ hmn i
  rw [sum_five_window_periodic hper2 m, sum_five_window_periodic hper0 n] at hsum_eq
  have hlhs : (∑ i ∈ Finset.range 5, (Nat.absDiffNextRow^[2] seqDelta) i) = 4 := by
    simp only [Nat.absDiffNextRow_iterate, absDiffEntry_eq_eval]
    decide
  have hrhs : (∑ i ∈ Finset.range 5, seqDelta i) = 2 := by decide
  omega

/-- `seqDelta` is not a `1`-leap fixed point (`¬ IsPGFixedPoint seqDelta`). -/
theorem not_isLeapFixedPoint_one_seqDelta : ¬ IsLeapFixedPoint 1 seqDelta := by
  intro h1
  exact not_isLeapFixedPoint_two_seqDelta (by simpa using isLeapFixedPoint_mul 2 h1)

/-- Rational representations of $\phi(\bdelta)$ (`\label{eqDelta1}`, lines 1433, 1444):
$\phi(\bdelta) = (1 + X^4) / (1 + X^5) = (1 + X + X^2 + X^3) / ((1 + X)^3 + X^4)$. -/
theorem phiF2_seqDelta_laurent :
    (phiF2 seqDelta : LaurentSeries (ZMod 2)) =
        (((1 + Polynomial.X ^ 4 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
          LaurentSeries (ZMod 2)) /
          (((1 + Polynomial.X ^ 5 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
            LaurentSeries (ZMod 2)) ∧
      (phiF2 seqDelta : LaurentSeries (ZMod 2)) =
        (((1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial (ZMod 2)) :
          (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
          ((leapDenom1 3 4 : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) := by
  have hden5 := one_add_X_pow_laurent_ne_zero (by omega : 1 ≤ 5)
  have hdenL := leapDenom1_laurent_ne_zero (by omega : 1 ≤ 3) 4
  have hps5 : (1 + PowerSeries.X ^ 5) * phiF2 seqDelta =
      (((1 + Polynomial.X ^ 4 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧)) := by
    rw [one_add_X_pow_mul_phiF2_of_periodic (p := 5) (fun k ↦ by simp [seqDelta])]
    congr 1
    norm_num [Finset.sum_range_succ, seqDelta, Polynomial.monomial_one_right_eq_X_pow]
  have hfirst : (phiF2 seqDelta : LaurentSeries (ZMod 2)) =
      (((1 + Polynomial.X ^ 4 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
        (((1 + Polynomial.X ^ 5 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
          LaurentSeries (ZMod 2)) := by
    rw [eq_div_iff hden5, mul_comm, ← map_mul]
    congr 1
    simpa [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using hps5
  refine ⟨hfirst, ?_⟩
  rw [hfirst, div_eq_div_iff hden5 hdenL, ← map_mul, ← map_mul, ← Polynomial.coe_mul,
    ← Polynomial.coe_mul]
  congr 2
  have hid := expsToPoly_mul_eq_of_trim (a := [0, 4]) (b := [0, 1, 2, 3, 4]) (c := [0, 1, 2, 3])
    (d := [0, 5]) (by decide)
  have ha : expsToPoly [0, 4] = 1 + Polynomial.X ^ 4 := by simp [expsToPoly]
  have hb : leapDenom1 3 4 = expsToPoly [0, 1, 2, 3, 4] :=
    leapDenom1_eq_expsToPoly (by decide)
  have hc : expsToPoly [0, 1, 2, 3] = 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    simp [expsToPoly]; ring
  have hd : expsToPoly [0, 5] = 1 + Polynomial.X ^ 5 := by simp [expsToPoly]
  rw [← ha, hb, ← hc, ← hd, hid]

/-! ### 3. Section 7.2: Example $\bgamma$ -/

/-- The period-`7` cycle sequence $\bgamma = (1, 0, 0, 0, 1, 0, 0, \dots)$ of Section 7.2
(lines 1455--1480). -/
def seqGamma (k : ℕ) : ℕ :=
  if k % 7 = 0 ∨ k % 7 = 4 then 1 else 0

/-- The period-`7` sequence $(1, 1, 0, 0, 0, 1, 1, \dots)$ mentioned on line 1450, whose first
Proth--Gilbreath difference row shifted by `4` equals `seqGamma`. -/
def seqGammaInit (k : ℕ) : ℕ :=
  if k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 5 ∨ k % 7 = 6 then 1 else 0

/-- `seqGamma` is binary (`IsBinary seqGamma`). -/
theorem isBinary_seqGamma : IsBinary seqGamma :=
  isBinary_iff.mpr fun k ↦ by
    dsimp only [seqGamma]
    split_ifs <;> omega

/-- Shifting `Nat.absDiffNextRow seqGammaInit` by `4` yields `seqGamma`. -/
theorem absDiffNextRow_seqGammaInit_add_four (k : ℕ) :
    Nat.absDiffNextRow seqGammaInit (k + 4) = seqGamma k := by
  rw [Nat.absDiffNextRow_apply]
  dsimp only [seqGammaInit, seqGamma]
  have hmod : k % 7 < 7 := Nat.mod_lt k (by omega)
  have hk4 : (k + 4) % 7 = (k % 7 + 4) % 7 := Nat.add_mod k 4 7
  have hk5 : (k + 4 + 1) % 7 = (k % 7 + 5) % 7 := Nat.add_mod k 5 7
  rw [hk4, hk5]
  interval_cases k % 7 <;> decide

/-- `seqGamma` has exact Proth--Gilbreath period `7` (lines 1455--1462). -/
theorem absDiffNextRow_iterate_seven_seqGamma :
    (Nat.absDiffNextRow^[7] seqGamma) = seqGamma := by
  ext k
  rw [Nat.absDiffNextRow_iterate,
    Nat.absDiffEntry_eq_val_sum_choose (fun m _ _ ↦ isBinary_iff.mp isBinary_seqGamma m)]
  have hper : ∀ m : ℕ, seqGamma (m + 7) = seqGamma m := fun m ↦ by simp [seqGamma]
  have hchoose : ∀ i ∈ Finset.range 8, ((Nat.choose 7 i : ℕ) : ZMod 2) = 1 := by decide
  have hsum : (∑ i ∈ Finset.range 8,
      ((Nat.choose 7 i : ℕ) : ZMod 2) * (seqGamma (k + i) : ZMod 2)) =
      ∑ i ∈ Finset.range 8, (seqGamma (k + i) : ZMod 2) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hchoose i hi, one_mul]
  rw [hsum, Finset.sum_range_succ, hper k]
  have h7 : (∑ i ∈ Finset.range 7, (seqGamma (k + i) : ZMod 2)) = 0 := by
    have hmod : k % 7 < 7 := Nat.mod_lt k (by omega)
    have hcong : (∑ i ∈ Finset.range 7, (seqGamma (k + i) : ZMod 2)) =
        ∑ i ∈ Finset.range 7, (seqGamma (k % 7 + i) : ZMod 2) :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [seqGamma]
        rw [Nat.add_mod k i 7, Nat.add_mod (k % 7) i 7, Nat.mod_mod]
    rw [hcong]
    interval_cases k % 7 <;> decide
  rw [h7, zero_add]
  exact isBinary_seqGamma.val_cast_zmod2 k

/-- `seqGamma` is a `7`-leap fixed point (`IsLeapFixedPoint 7 seqGamma`). -/
theorem isLeapFixedPoint_seven_seqGamma : IsLeapFixedPoint 7 seqGamma := by
  rw [isLeapFixedPoint_iff, absDiffNextRow_iterate_seven_seqGamma]
  exact PiNat.shiftTailEquiv_refl seqGamma

/-- `seqGamma` is not a `1`-leap fixed point (`¬ IsPGFixedPoint seqGamma`), providing a period-$7$
($2^3 - 1$) counterexample to the unrestricted converse of Theorem 5. -/
theorem not_isPGFixedPoint_seqGamma : ¬ IsPGFixedPoint seqGamma := by
  intro hfp
  have h3 : IsLeapFixedPoint 3 seqGamma := hfp.isLeapFixedPoint 3
  rw [isLeapFixedPoint_iff, piNat_shiftTailEquiv_iff_exists_add] at h3
  obtain ⟨m, n, hmn⟩ := h3
  let s : ℕ := 6 * m
  have hwin : ∀ i < 7,
      Nat.absDiffEntry seqGamma 3 (7 * m + i) = seqGamma (n + s + i) := by
    intro i _
    have hi := hmn (s + i)
    rw [Nat.absDiffNextRow_iterate, show m + (s + i) = 7 * m + i by omega,
      show n + (s + i) = n + s + i by omega] at hi
    exact hi
  have hlhs_eq : ∀ i < 7, Nat.absDiffEntry seqGamma 3 (7 * m + i) =
      Nat.absDiffEntry seqGamma 3 i := by
    intro i _
    rw [Nat.add_comm (7 * m) i, ← Nat.absDiffEntry_shift]
    apply Nat.absDiffEntry_eq_of_eqOn
    intro t _ _
    dsimp only [seqGamma]
    have hmod : (t + 7 * m) % 7 = t % 7 := by omega
    rw [hmod]
  have hsum_eq : (∑ i ∈ Finset.range 7, Nat.absDiffEntry seqGamma 3 i) =
      ∑ i ∈ Finset.range 7, seqGamma (n + s + i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← hlhs_eq i (Finset.mem_range.mp hi), hwin i (Finset.mem_range.mp hi)]
  have hlhs6 : (∑ i ∈ Finset.range 7, Nat.absDiffEntry seqGamma 3 i) = 6 := by
    simp only [absDiffEntry_eq_eval]
    decide
  have hrhs2 : (∑ i ∈ Finset.range 7, seqGamma (n + s + i)) = 2 := by
    have hmod : (n + s) % 7 < 7 := Nat.mod_lt _ (by omega)
    have hcong : (∑ i ∈ Finset.range 7, seqGamma (n + s + i)) =
        ∑ i ∈ Finset.range 7, seqGamma ((n + s) % 7 + i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [seqGamma]
        rw [Nat.add_mod (n + s) i 7, Nat.add_mod ((n + s) % 7) i 7, Nat.mod_mod]
    rw [hcong]
    interval_cases (n + s) % 7 <;> decide
  omega

/-- Rational representations of $\phi(\bgamma)$ (lines 1472, 1478):
$\phi(\bgamma) = (1 + X^4) / (1 + X^7) = (1 + X + X^2 + X^3) / ((1 + X)^7 + X^7)$. -/
theorem phiF2_seqGamma_laurent :
    (phiF2 seqGamma : LaurentSeries (ZMod 2)) =
        (((1 + Polynomial.X ^ 4 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
          LaurentSeries (ZMod 2)) /
          (((1 + Polynomial.X ^ 7 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
            LaurentSeries (ZMod 2)) ∧
      (phiF2 seqGamma : LaurentSeries (ZMod 2)) =
        (((1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial (ZMod 2)) :
          (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
          ((leapDenom1 7 7 : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) := by
  have hden7 := one_add_X_pow_laurent_ne_zero (by omega : 1 ≤ 7)
  have hdenL := leapDenom1_laurent_ne_zero (by omega : 1 ≤ 7) 7
  have hps7 : (1 + PowerSeries.X ^ 7) * phiF2 seqGamma =
      (((1 + Polynomial.X ^ 4 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧)) := by
    rw [one_add_X_pow_mul_phiF2_of_periodic (p := 7) (fun k ↦ by simp [seqGamma])]
    congr 1
    norm_num [Finset.sum_range_succ, seqGamma, Polynomial.monomial_one_right_eq_X_pow]
  have hfirst : (phiF2 seqGamma : LaurentSeries (ZMod 2)) =
      (((1 + Polynomial.X ^ 4 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
        (((1 + Polynomial.X ^ 7 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
          LaurentSeries (ZMod 2)) := by
    rw [eq_div_iff hden7, mul_comm, ← map_mul]
    congr 1
    simpa [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X] using hps7
  refine ⟨hfirst, ?_⟩
  rw [hfirst, div_eq_div_iff hden7 hdenL, ← map_mul, ← map_mul, ← Polynomial.coe_mul,
    ← Polynomial.coe_mul]
  congr 2
  have hid := expsToPoly_mul_eq_of_trim (a := [0, 4]) (b := [0, 1, 2, 3, 4, 5, 6])
    (c := [0, 1, 2, 3]) (d := [0, 7]) (by decide)
  have ha : expsToPoly [0, 4] = 1 + Polynomial.X ^ 4 := by simp [expsToPoly]
  have hb : leapDenom1 7 7 = expsToPoly [0, 1, 2, 3, 4, 5, 6] :=
    leapDenom1_eq_expsToPoly (by decide)
  have hc : expsToPoly [0, 1, 2, 3] = 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    simp [expsToPoly]; ring
  have hd : expsToPoly [0, 7] = 1 + Polynomial.X ^ 7 := by simp [expsToPoly]
  rw [← ha, hb, ← hc, ← hd, hid]

/-- Counterexample showing that the sequence `seqGammaInit` on line 1450 does not satisfy
the displayed series formula `(1 + X^4)/(1 + X^7)` (they disagree at the coefficient of `X`). -/
theorem not_phiF2_seqGammaInit_eq_gamma_laurent :
    (phiF2 seqGammaInit : LaurentSeries (ZMod 2)) ≠
      (((1 + Polynomial.X ^ 4 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
        LaurentSeries (ZMod 2)) /
        (((1 + Polynomial.X ^ 7 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
          LaurentSeries (ZMod 2)) := by
  intro h
  have hden7 := one_add_X_pow_laurent_ne_zero (by omega : 1 ≤ 7)
  rw [eq_div_iff hden7, mul_comm, ← map_mul] at h
  have hps := HahnSeries.ofPowerSeries_injective h
  have hc := congrArg (PowerSeries.coeff 1) hps
  simp only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X,
    add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow, coeff_phiF2] at hc
  have h1 : (seqGammaInit 1 : ZMod 2) = 1 := by decide
  rw [h1] at hc
  norm_num at hc

/-! ### 4. Section 7.3: Example $\bnu$ -/

/-- The period-`5` pre-cycle sequence $\bnu = (1, 0, 0, 0, 0, 1, 0, 0, 0, 0, \dots)$ of
Section 7.3 (line 1489). -/
def seqNu (k : ℕ) : ℕ :=
  if k % 5 = 0 then 1 else 0

/-- `seqNu` is binary (`IsBinary seqNu`). -/
theorem isBinary_seqNu : IsBinary seqNu :=
  isBinary_iff.mpr fun k ↦ by
    dsimp only [seqNu]
    split_ifs <;> omega

/-- One step of `Nat.absDiffNextRow` maps `seqNu` to `seqDelta` (lines 1509--1513). -/
theorem absDiffNextRow_seqNu : Nat.absDiffNextRow seqNu = seqDelta := by
  ext k
  rw [Nat.absDiffNextRow_apply, seqDelta_apply]
  dsimp only [seqNu]
  have hmod : k % 5 < 5 := Nat.mod_lt k (by omega)
  have hk1 : (k + 1) % 5 = (k % 5 + 1) % 5 := Nat.add_mod k 1 5
  rw [hk1]
  interval_cases k % 5 <;> decide

/-- `seqNu` is not an `l`-leap fixed point for any `1 ≤ l` because every positive iterate has even
sum over each `5`-term period whereas `seqNu` has sum `1` (lines 1508--1513). -/
theorem not_isLeapFixedPoint_seqNu {l : ℕ} (hl : 1 ≤ l) : ¬ IsLeapFixedPoint l seqNu := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0) with ⟨t, rfl⟩
  rw [isLeapFixedPoint_iff, piNat_shiftTailEquiv_iff_exists_add]
  rintro ⟨m, n, hmn⟩
  have hper_nu : ∀ k, seqNu (k + 5) = seqNu k := fun k ↦ by simp [seqNu]
  let v := Nat.absDiffNextRow^[t] seqNu
  have hper_v : ∀ k, v (k + 5) = v k := periodic_five_iterate hper_nu t
  have hstep : Nat.absDiffNextRow^[t + 1] seqNu = Nat.absDiffNextRow v :=
    Function.iterate_succ_apply' Nat.absDiffNextRow t seqNu
  rw [hstep] at hmn
  have hsum_zmod2 : (∑ i ∈ Finset.range 5, (Nat.absDiffNextRow v (m + i) : ZMod 2)) =
      ∑ i ∈ Finset.range 5, (seqNu (n + i) : ZMod 2) :=
    Finset.sum_congr rfl fun i _ ↦ congrArg (fun x : ℕ ↦ (x : ZMod 2)) (hmn i)
  have hlhs0 : (∑ i ∈ Finset.range 5, (Nat.absDiffNextRow v (m + i) : ZMod 2)) = 0 := by
    have h1 : ∀ i, (Nat.absDiffNextRow v (m + i) : ZMod 2) =
        (v (m + i + 1) : ZMod 2) + (v (m + i) : ZMod 2) := by
      intro i
      have hc := Nat.absDiffEntry_cast_zmod2 v 1 (m + i)
      simpa [Nat.absDiffNextRow_apply, Nat.absDiffZMod2_succ, Nat.absDiffZMod2_zero] using hc
    have hsplit : (∑ i ∈ Finset.range 5, (Nat.absDiffNextRow v (m + i) : ZMod 2)) =
        (∑ i ∈ Finset.range 5, (v (m + (i + 1)) : ZMod 2)) +
          ∑ i ∈ Finset.range 5, (v (m + i) : ZMod 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [h1 i, show m + i + 1 = m + (i + 1) by omega]
    have hshift : (∑ i ∈ Finset.range 5, (v (m + (i + 1)) : ZMod 2)) =
        ∑ i ∈ Finset.range 5, (v (m + i) : ZMod 2) := by
      have hs1 := Finset.sum_range_succ (fun j ↦ (v (m + j) : ZMod 2)) 5
      have hs2 := Finset.sum_range_succ' (fun j ↦ (v (m + j) : ZMod 2)) 5
      rw [hper_v m] at hs1
      rw [Nat.add_zero] at hs2
      linear_combination hs1 - hs2
    rw [hsplit, hshift]
    have hs : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> decide
    exact hs _
  have hrhs1 : (∑ i ∈ Finset.range 5, (seqNu (n + i) : ZMod 2)) = 1 := by
    have hmod : n % 5 < 5 := Nat.mod_lt n (by omega)
    have hcong : (∑ i ∈ Finset.range 5, (seqNu (n + i) : ZMod 2)) =
        ∑ i ∈ Finset.range 5, (seqNu (n % 5 + i) : ZMod 2) :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [seqNu]
        rw [Nat.add_mod n i 5, Nat.add_mod (n % 5) i 5, Nat.mod_mod]
    rw [hcong]
    interval_cases n % 5 <;> decide
  rw [hlhs0, hrhs1] at hsum_zmod2
  exact zero_ne_one hsum_zmod2

/-- Rational series formula for $\bnu$ (line 1495): $\phi(\bnu) = 1 / (1 + X^5)$. -/
theorem phiF2_seqNu_laurent :
    (phiF2 seqNu : LaurentSeries (ZMod 2)) =
      (((1 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
        (((1 + Polynomial.X ^ 5 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
          LaurentSeries (ZMod 2)) := by
  have hden5 := one_add_X_pow_laurent_ne_zero (by omega : 1 ≤ 5)
  rw [eq_div_iff hden5, mul_comm, ← map_mul]
  congr 1
  rw [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X,
    one_add_X_pow_mul_phiF2_of_periodic (p := 5) (fun k ↦ by simp [seqNu]), ← Polynomial.coe_one]
  congr 1
  norm_num [Finset.sum_range_succ, seqNu]

/-- As stated on lines 1498--1507, $\phi(\bnu)$ cannot be written as $P(X) / ((1 + X)^l + X^r)$ or
$P(X) / (X^r(1 + X)^l + 1)$ for any `1 ≤ l`, `r : ℕ` (including all `1 ≤ r`), and
`P : Polynomial (ZMod 2)`. -/
theorem not_exists_leap_ratio_seqNu {l : ℕ} (hl : 1 ≤ l) :
    ¬ ∃ (r : ℕ) (P : Polynomial (ZMod 2)),
      (phiF2 seqNu : LaurentSeries (ZMod 2)) =
        ((P : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
          ((leapDenom1 l r : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ∨
      (phiF2 seqNu : LaurentSeries (ZMod 2)) =
        ((P : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
          ((leapDenom2 l r : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) := by
  rw [← theoremSeriesFP2 hl isBinary_seqNu]
  exact not_isLeapFixedPoint_seqNu hl

/-! ### 5. Section 1 & Section 7.4: Example $\biota$ and the $20$-Factor Splitting of $Q(X)$ -/

/-- Ordered list of the $64$ exponents in $\mathcal{M} \subset [0, 126]$ (lines 672--676). -/
def listM : List ℕ :=
  [1, 2, 3, 4, 5, 8, 10, 12, 13, 14, 17, 18, 20, 24, 27, 28, 29, 30, 34, 36, 41, 42, 48,
   55, 56, 57, 58, 59, 60, 61, 63, 65, 67, 70, 71, 74, 75, 76, 78, 79, 80, 82, 85, 87, 88,
   92, 93, 95, 96, 97, 98, 100, 101, 103, 105, 106, 108, 109, 112, 115, 119, 120, 121, 126]

private def bitsMLo : List Bool :=
  [false, true, true, true, true, true, false, false, true, false, true, false, true, true,
   true, false, false, true, true, false, true, false, false, false, true, false, false, true,
   true, true, true, false, false, false, true, false, true, false, false, false, false, true,
   true, false, false, false, false, false, true, false, false, false, false, false, false,
   true, true, true, true, true, true, true, false, true]

private def bitsMHi : List Bool :=
  [false, true, false, true, false, false, true, true, false, false, true, true, true, false,
   true, true, true, false, true, false, false, true, false, true, true, false, false, false,
   true, true, false, true, true, true, true, false, true, true, false, true, false, true,
   true, false, true, true, false, false, true, false, false, true, false, false, false, true,
   true, true, false, false, false, false, true]

private def bitAt : List Bool → ℕ → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, i + 1 => bitAt bs i

private theorem bitAt_eq_false_of_length_le :
    ∀ (bs : List Bool) (i : ℕ), bs.length ≤ i → bitAt bs i = false
  | [], _, _ => rfl
  | _ :: bs, i + 1, hle =>
    bitAt_eq_false_of_length_le bs i (by simp only [List.length_cons] at hle; omega)

private def inSetM (n : ℕ) : Bool :=
  if n < 64 then bitAt bitsMLo n else bitAt bitsMHi (n - 64)

/-- The $64$-element exponent set $\mathcal{M} \subset [0, 126]$ of Section 1 (lines 672--676,
697). -/
def setM : Finset ℕ :=
  (Finset.range 127).filter fun n ↦ inSetM n

private theorem mem_setM_iff_inSetM {n : ℕ} :
    n ∈ setM ↔ n < 127 ∧ inSetM n = true := by
  simp [setM]

private theorem inSetM_iff_mem_listM {n : ℕ} (hn : n < 127) :
    inSetM n = true ↔ n ∈ listM := by
  have h1 : ∀ m ∈ Finset.Ico 0 45, (inSetM m == listM.contains m) = true := by decide
  have h2 : ∀ m ∈ Finset.Ico 45 90, (inSetM m == listM.contains m) = true := by decide
  have h3 : ∀ m ∈ Finset.Ico 90 127, (inSetM m == listM.contains m) = true := by decide
  have hm : (inSetM n == listM.contains n) = true := by
    by_cases hn1 : n < 45
    · exact h1 n (Finset.mem_Ico.mpr ⟨by omega, hn1⟩)
    · by_cases hn2 : n < 90
      · exact h2 n (Finset.mem_Ico.mpr ⟨by omega, hn2⟩)
      · exact h3 n (Finset.mem_Ico.mpr ⟨by omega, hn⟩)
  rw [beq_iff_eq] at hm
  rw [hm, List.contains_eq_mem, decide_eq_true_eq]

/-- Membership in `setM` coincides with membership in the $64$-element list `listM`. -/
theorem mem_setM_iff_mem_listM {n : ℕ} :
    n ∈ setM ↔ n ∈ listM := by
  rw [mem_setM_iff_inSetM]
  by_cases hn : n < 127
  · simp [hn, inSetM_iff_mem_listM hn]
  · refine ⟨fun ⟨hlt, _⟩ ↦ absurd hlt hn, fun hmem ↦ ?_⟩
    have hlt_all : (listM.all fun s ↦ decide (s < 127)) = true := by decide
    have hs := List.all_eq_true.mp hlt_all n hmem
    exact absurd (decide_eq_true_eq.mp hs) hn

/-- Cardinality of $\mathcal{M}$ is `64` (line 697). -/
theorem card_setM : setM.card = 64 := by decide

/-- The period-`127` binary sequence $\biota$ supported modulo `127` on $\mathcal{M}$
(lines 681--685, 1518--1521). -/
def seqIota (k : ℕ) : ℕ :=
  if inSetM (k % 127) then 1 else 0

/-- Characterization of `seqIota` via `setM`: `seqIota k = 1` iff `k % 127 ∈ setM`. -/
theorem seqIota_eq_ite_setM (k : ℕ) :
    seqIota k = if (k % 127) ∈ setM then 1 else 0 := by
  have hlt : k % 127 < 127 := Nat.mod_lt k (by omega)
  dsimp only [seqIota]
  by_cases h : inSetM (k % 127) = true
  · have hm : k % 127 ∈ setM := mem_setM_iff_inSetM.mpr ⟨hlt, h⟩
    simp [h, hm]
  · have hm : k % 127 ∉ setM := fun hmem ↦ h (mem_setM_iff_inSetM.mp hmem).2
    simp [h, hm]

/-- `seqIota` is binary (`IsBinary seqIota`). -/
theorem isBinary_seqIota : IsBinary seqIota :=
  isBinary_iff.mpr fun k ↦ by
    dsimp only [seqIota]
    split_ifs <;> omega

/-- The numerator polynomial $Q(X) = \sum_{s \in \mathcal{M}} X^s \in \mathbb{F}_2[X]$ of degree
`126` (lines 1528--1536). -/
noncomputable def polyQ : Polynomial (ZMod 2) :=
  expsToPoly listM

private theorem coeff_bitVecToPoly :
    ∀ (bs : List Bool) (i : ℕ),
      (bitVecToPoly bs).coeff i = if bitAt bs i then 1 else 0
  | [], _ => by simp [bitVecToPoly, bitAt]
  | b :: bs, 0 => by cases b <;> simp [bitVecToPoly, bitAt]
  | b :: bs, i + 1 => by
    rw [bitVecToPoly, bitAt, Polynomial.coeff_add, Polynomial.coeff_X_mul, coeff_bitVecToPoly bs i]
    have h0 : (if b = true then (1 : Polynomial (ZMod 2)) else 0).coeff (i + 1) = 0 := by
      cases b <;> simp [Polynomial.coeff_one]
    rw [h0, zero_add]

private theorem coeff_X_pow_mul_eq (P : Polynomial (ZMod 2)) :
    ∀ (k i : ℕ), (Polynomial.X ^ k * P).coeff i = if k ≤ i then P.coeff (i - k) else 0
  | 0, i => by simp
  | k + 1, 0 => by
    rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero]
    simp
  | k + 1, i + 1 => by
    rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul, coeff_X_pow_mul_eq P k i]
    by_cases hk : k ≤ i
    · have hk1 : k + 1 ≤ i + 1 := by omega
      have hsub : i + 1 - (k + 1) = i - k := by omega
      simp [hk, hk1, hsub]
    · have hk1 : ¬ k + 1 ≤ i + 1 := by omega
      simp [hk, hk1]

private noncomputable def pairToPoly (p : List Bool × List Bool) : Polynomial (ZMod 2) :=
  bitVecToPoly p.1 + Polynomial.X ^ 64 * bitVecToPoly p.2

private theorem bitVecToPoly_take_add_drop :
    ∀ (k : ℕ) (xs : List Bool),
      bitVecToPoly xs = bitVecToPoly (xs.take k) + Polynomial.X ^ k * bitVecToPoly (xs.drop k)
  | 0, xs => by simp [bitVecToPoly]
  | k + 1, [] => by simp [bitVecToPoly]
  | k + 1, b :: xs => by
    simp only [List.take_succ_cons, List.drop_succ_cons, bitVecToPoly, pow_succ']
    rw [bitVecToPoly_take_add_drop k xs]
    ring

private def mulSmallPair (s : List Bool) (p : List Bool × List Bool) : List Bool × List Bool :=
  let u := mulBitVec s p.1
  (trimBitVec (u.take 64), trimBitVec (addBitVec (u.drop 64) (mulBitVec s p.2)))

private theorem pairToPoly_mulSmallPair (s : List Bool) (p : List Bool × List Bool) :
    pairToPoly (mulSmallPair s p) = bitVecToPoly s * pairToPoly p := by
  dsimp only [mulSmallPair, pairToPoly]
  rw [bitVecToPoly_trim, bitVecToPoly_trim, bitVecToPoly_add, bitVecToPoly_mul]
  have htd := bitVecToPoly_take_add_drop 64 (mulBitVec s p.1)
  rw [bitVecToPoly_mul] at htd
  linear_combination -htd

private theorem expsToPoly_map_add (k : ℕ) :
    ∀ es : List ℕ, expsToPoly (es.map (· + k)) = Polynomial.X ^ k * expsToPoly es
  | [] => by simp [expsToPoly]
  | e :: es => by
    have ih := expsToPoly_map_add k es
    simp only [List.map_cons, expsToPoly, List.sum_cons] at ih ⊢
    rw [ih, pow_add]
    ring

private theorem polyQ_eq_pairToPoly : polyQ = pairToPoly (bitsMLo, bitsMHi) := by
  let mLo : List ℕ :=
    [1, 2, 3, 4, 5, 8, 10, 12, 13, 14, 17, 18, 20, 24, 27, 28, 29, 30, 34, 36, 41, 42, 48,
     55, 56, 57, 58, 59, 60, 61, 63]
  let mHiSh : List ℕ :=
    [1, 3, 6, 7, 10, 11, 12, 14, 15, 16, 18, 21, 23, 24, 28, 29, 31, 32, 33, 34, 36, 37, 39,
     41, 42, 44, 45, 48, 51, 55, 56, 57, 62]
  have hsplit : listM = mLo ++ mHiSh.map (· + 64) := by decide
  have hlo : expsToBitVec mLo = bitsMLo := by decide
  have hhi : expsToBitVec mHiSh = bitsMHi := by decide
  rw [polyQ, hsplit, expsToPoly_append, expsToPoly_map_add 64,
    ← bitVecToPoly_expsToBitVec mLo, ← bitVecToPoly_expsToBitVec mHiSh, hlo, hhi, pairToPoly]

private theorem coeff_polyQ (i : ℕ) :
    polyQ.coeff i = if i ∈ setM then 1 else 0 := by
  rw [polyQ_eq_pairToPoly, pairToPoly, Polynomial.coeff_add, coeff_bitVecToPoly,
    coeff_X_pow_mul_eq, coeff_bitVecToPoly]
  have hlenLo : bitsMLo.length = 64 := by decide
  have hlenHi : bitsMHi.length = 63 := by decide
  by_cases hi64 : i < 64
  · have hle : ¬ 64 ≤ i := by omega
    have hi127 : i < 127 := by omega
    have hin : inSetM i = bitAt bitsMLo i := by simp [inSetM, hi64]
    rw [ite_eq_right hle, add_zero]
    by_cases hb : bitAt bitsMLo i = true
    · have hm : i ∈ setM := mem_setM_iff_inSetM.mpr ⟨hi127, hin.trans hb⟩
      simp [hb, hm]
    · have hm : i ∉ setM := fun hs ↦ hb (hin.symm.trans (mem_setM_iff_inSetM.mp hs).2)
      simp [hb, hm]
  · have hle : 64 ≤ i := by omega
    have hlo0 : bitAt bitsMLo i = false := bitAt_eq_false_of_length_le bitsMLo i (by omega)
    rw [hlo0, ite_eq_left hle]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    by_cases hi127 : i < 127
    · have hin : inSetM i = bitAt bitsMHi (i - 64) := by simp [inSetM, hi64]
      by_cases hb : bitAt bitsMHi (i - 64) = true
      · have hm : i ∈ setM := mem_setM_iff_inSetM.mpr ⟨hi127, hin.trans hb⟩
        simp [hb, hm]
      · have hm : i ∉ setM := fun hs ↦ hb (hin.symm.trans (mem_setM_iff_inSetM.mp hs).2)
        simp [hb, hm]
    · have hm : i ∉ setM := fun hs ↦ hi127 (mem_setM_iff_inSetM.mp hs).1
      have hhi0 : bitAt bitsMHi (i - 64) = false :=
        bitAt_eq_false_of_length_le bitsMHi (i - 64) (by omega)
      simp [hm, hhi0]

/-- `polyQ` has degree `126` (line 1535). -/
theorem natDegree_polyQ : polyQ.natDegree = 126 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_polyQ]
    have hnot : n ∉ setM := fun hs ↦ by
      have hlt := (mem_setM_iff_inSetM.mp hs).1
      omega
    simp [hnot]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_polyQ]
    have h126 : 126 ∈ setM := by decide
    simp [h126]

/-- Equation `\label{eqfdeX}` and line 1532:
$\phi(\biota) = Q(X) \sum_{k \ge 0} X^{127 k}$ (`= polyQ * mersenneGeomSeries 7`). -/
theorem phiF2_seqIota_mersenne :
    phiF2 seqIota = (polyQ : (ZMod 2)⟦X⟧) * mersenneGeomSeries 7 := by
  have h127 : 2 ^ 7 - 1 = 127 := by decide
  have hps : (1 - PowerSeries.X ^ (2 ^ 7 - 1)) * phiF2 seqIota = (polyQ : (ZMod 2)⟦X⟧) := by
    have hsub : (1 - PowerSeries.X ^ (2 ^ 7 - 1) : (ZMod 2)⟦X⟧) = 1 + PowerSeries.X ^ 127 := by
      rw [h127]
      ext n
      simp [sub_eq_add_neg]
    rw [hsub, one_add_X_pow_mul_phiF2_of_periodic (p := 127) (fun k ↦ by simp [seqIota])]
    refine congrArg _ ?_
    ext n
    rw [← Polynomial.lcoeff_apply, map_sum, coeff_polyQ]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hn : n < 127
    · rw [Finset.sum_eq_single n]
      · rw [seqIota_eq_ite_setM, Nat.mod_eq_of_lt hn]
        by_cases hm : n ∈ setM <;> simp [hm]
      · intro i _ hin
        simp [hin]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hn) hnot
    · have hnotM : n ∉ setM := fun hs ↦ hn (mem_setM_iff_inSetM.mp hs).1
      simp only [hnotM, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < 127 := Finset.mem_range.mp hi
      have hne : i ≠ n := by omega
      simp [hne]
  rw [← one_mul (phiF2 seqIota),
    ← one_sub_X_pow_mersenne_mul_mersenneGeomSeries (by omega : 1 ≤ 7), mul_right_comm, hps]

/-- Rational representations of $\phi(\biota)$ from Section 1 (line 741) and Section 7.4
(line 1531): $\phi(\biota) = Q(X) / (X^{127} - 1) = X(1 + X^5) / (1 + X + X^7)$. -/
theorem phiF2_seqIota_laurent :
    (phiF2 seqIota : LaurentSeries (ZMod 2)) =
        ((polyQ : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
          (((Polynomial.X ^ 127 - 1 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
            LaurentSeries (ZMod 2)) ∧
      (phiF2 seqIota : LaurentSeries (ZMod 2)) =
        (((Polynomial.X * (1 + Polynomial.X ^ 5) : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
          LaurentSeries (ZMod 2)) /
          (((1 + Polynomial.X + Polynomial.X ^ 7 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
            LaurentSeries (ZMod 2)) := by
  have hden127_eq : (Polynomial.X ^ 127 - 1 : Polynomial (ZMod 2)) = 1 + Polynomial.X ^ 127 := by
    rw [poly_zmod2_sub_eq_add'', add_comm]
  have hden127 : (((Polynomial.X ^ 127 - 1 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
      LaurentSeries (ZMod 2)) ≠ 0 := by
    rw [hden127_eq]
    exact one_add_X_pow_laurent_ne_zero (by omega : 1 ≤ 127)
  have hden7 := one_add_X_add_X_pow_laurent_ne_zero 7
  have hfirst : (phiF2 seqIota : LaurentSeries (ZMod 2)) =
      ((polyQ : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
        (((Polynomial.X ^ 127 - 1 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
          LaurentSeries (ZMod 2)) := by
    rw [eq_div_iff hden127, mul_comm, phiF2_seqIota_mersenne, ← map_mul]
    refine congrArg _ ?_
    rw [hden127_eq, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
    have hm := one_sub_X_pow_mersenne_mul_mersenneGeomSeries (d := 7) (by omega)
    have hsub : (1 - PowerSeries.X ^ (2 ^ 7 - 1) : (ZMod 2)⟦X⟧) = 1 + PowerSeries.X ^ 127 := by
      rw [show 2 ^ 7 - 1 = 127 by decide]
      ext n
      simp [sub_eq_add_neg]
    rw [hsub] at hm
    rw [mul_left_comm, hm, mul_one]
  refine ⟨hfirst, ?_⟩
  rw [hfirst, div_eq_div_iff hden127 hden7, ← map_mul, ← map_mul, ← Polynomial.coe_mul,
    ← Polynomial.coe_mul]
  congr 2
  have hpair : mulSmallPair (expsToBitVec [0, 1, 7]) (bitsMLo, bitsMHi) =
      mulSmallPair (expsToBitVec [1, 6]) ([true], monoBitVec 63) := by decide
  have hb : bitVecToPoly (expsToBitVec [0, 1, 7]) = 1 + Polynomial.X + Polynomial.X ^ 7 := by
    rw [bitVecToPoly_expsToBitVec]
    simp [expsToPoly]; ring
  have hc : bitVecToPoly (expsToBitVec [1, 6]) = Polynomial.X * (1 + Polynomial.X ^ 5) := by
    rw [bitVecToPoly_expsToBitVec]
    simp [expsToPoly]; ring
  have hd : pairToPoly ([true], monoBitVec 63) = Polynomial.X ^ 127 - 1 := by
    rw [hden127_eq, pairToPoly, bitVecToPoly_monoBitVec, ← pow_add]
    simp [bitVecToPoly]
  rw [mul_comm polyQ, polyQ_eq_pairToPoly, ← hb, ← hc, ← hd, ← pairToPoly_mulSmallPair, hpair,
    pairToPoly_mulSmallPair]

/-- Equation `\label{eqPolyP1}` (lines 710--715):
$\phi(\biota) = (X + X^3 + X^6 + X^9 + X^{13} + X^{14} + X^{15} + X^{20}) / ((1 + X)^3 + X^{21})$.
-/
theorem phiF2_seqIota_eqPolyP1 :
    (phiF2 seqIota : LaurentSeries (ZMod 2)) =
      (((Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 6 + Polynomial.X ^ 9 +
          Polynomial.X ^ 13 + Polynomial.X ^ 14 + Polynomial.X ^ 15 + Polynomial.X ^ 20 :
            Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) /
        ((leapDenom1 3 21 : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) := by
  have h7 := one_add_X_add_X_pow_laurent_ne_zero 7
  have hL := leapDenom1_laurent_ne_zero (by omega : 1 ≤ 3) 21
  rw [phiF2_seqIota_laurent.2, div_eq_div_iff h7 hL, ← map_mul, ← map_mul, ← Polynomial.coe_mul,
    ← Polynomial.coe_mul]
  congr 2
  have hid := expsToPoly_mul_eq_of_trim (a := [1, 6]) (b := [0, 1, 2, 3, 21])
    (c := [1, 3, 6, 9, 13, 14, 15, 20]) (d := [0, 1, 7]) (by decide)
  have ha : expsToPoly [1, 6] = Polynomial.X * (1 + Polynomial.X ^ 5) := by
    simp [expsToPoly]; ring
  have hb : leapDenom1 3 21 = expsToPoly [0, 1, 2, 3, 21] :=
    leapDenom1_eq_expsToPoly (by decide)
  have hc : expsToPoly [1, 3, 6, 9, 13, 14, 15, 20] =
      Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 6 + Polynomial.X ^ 9 +
        Polynomial.X ^ 13 + Polynomial.X ^ 14 + Polynomial.X ^ 15 + Polynomial.X ^ 20 := by
    simp [expsToPoly]; ring
  have hd : expsToPoly [0, 1, 7] = 1 + Polynomial.X + Polynomial.X ^ 7 := by
    simp [expsToPoly]; ring
  rw [← ha, hb, ← hc, ← hd, hid]

/-- Equation `\label{eqPolyP2}` (lines 724--729):
$\phi(\biota) = (X + X^2 + X^6 + X^7 + X^8 + X^{13}) / ((1 + X)^2 + X^{14})$. -/
theorem phiF2_seqIota_eqPolyP2 :
    (phiF2 seqIota : LaurentSeries (ZMod 2)) =
      (((Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 6 + Polynomial.X ^ 7 +
          Polynomial.X ^ 8 + Polynomial.X ^ 13 : Polynomial (ZMod 2)) : (ZMod 2)⟦X⟧) :
            LaurentSeries (ZMod 2)) /
        ((leapDenom1 2 14 : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) := by
  have h7 := one_add_X_add_X_pow_laurent_ne_zero 7
  have hL := leapDenom1_laurent_ne_zero (by omega : 1 ≤ 2) 14
  rw [phiF2_seqIota_laurent.2, div_eq_div_iff h7 hL, ← map_mul, ← map_mul, ← Polynomial.coe_mul,
    ← Polynomial.coe_mul]
  congr 2
  have hid := expsToPoly_mul_eq_of_trim (a := [1, 6]) (b := [0, 2, 14])
    (c := [1, 2, 6, 7, 8, 13]) (d := [0, 1, 7]) (by decide)
  have ha : expsToPoly [1, 6] = Polynomial.X * (1 + Polynomial.X ^ 5) := by
    simp [expsToPoly]; ring
  have hb : leapDenom1 2 14 = expsToPoly [0, 2, 14] :=
    leapDenom1_eq_expsToPoly (by decide)
  have hc : expsToPoly [1, 2, 6, 7, 8, 13] =
      Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 6 + Polynomial.X ^ 7 +
        Polynomial.X ^ 8 + Polynomial.X ^ 13 := by
    simp [expsToPoly]; ring
  have hd : expsToPoly [0, 1, 7] = 1 + Polynomial.X + Polynomial.X ^ 7 := by
    simp [expsToPoly]; ring
  rw [← ha, hb, ← hc, ← hd, hid]

private def step3Pair (a b c : List ℕ) (p : List Bool × List Bool) : List Bool × List Bool :=
  mulSmallPair (expsToBitVec a)
    (mulSmallPair (expsToBitVec b) (mulSmallPair (expsToBitVec c) p))

private theorem pairToPoly_step3Pair (a b c : List ℕ) (p : List Bool × List Bool) :
    pairToPoly (step3Pair a b c p) =
      expsToPoly a * (expsToPoly b * (expsToPoly c * pairToPoly p)) := by
  simp only [step3Pair, pairToPoly_mulSmallPair, bitVecToPoly_expsToBitVec]

private def accP6 : List Bool × List Bool :=
  ([true, true, false, false, true, false, true, false, false, true, true, true, true, true,
    true, false, false, true, false, false, true, true],
   [])

private def accP5 : List Bool × List Bool :=
  ([true, false, false, false, false, true, true, true, false, false, false, true, true, true,
    true, true, false, false, false, true, true, false, false, false, false, false, false,
    false, true, true, false, false, true, false, false, true, true, false, true, true, false,
    false, true],
   [])

private def accP4 : List Bool × List Bool :=
  ([true, false, true, true, false, false, false, false, true, true, true, true, true, true,
    true, true, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true],
   [])

private def accP3 : List Bool × List Bool :=
  ([true, false, true, true, false, true, false, false, false, false, true, false, false,
    false, false, true, false, true, false, false, false, true, true, false, true, false, true,
    true, true, false, true, true, true, true, true, false, false, false, false, true, true,
    true, false, true, true, true, false, false, true, true, true, false, false, true, true,
    true, true, true, true, true, true, true, true, true],
   [false, false, false, false, false, true, true, false, false, false, true, false, false,
    false, true, true, false, false, false, true, true])

private def accP2 : List Bool × List Bool :=
  ([true, true, true, false, true, true, false, false, true, true, true, true, false, true,
    false, false, false, false, false, true, false, true, false, true, false, false, true,
    false, false, true, true, false, false, false, true, true, true, true, true, true, true,
    true, true, false, true, true, true, false, true, true, false, false, true, false, true,
    true, false, false, false, true, false, false, true],
   [true, true, false, true, true, true, true, false, true, true, true, true, false, true,
    true, true, false, true, false, true, false, false, true, true, false, false, true, false,
    true, true, false, true, true, false, true, false, false, true, true, true, true, true])

private def accP1 : List Bool × List Bool :=
  ([true, true, false, false, true, false, true, true, true, false, true, true, false, false,
    false, false, true, true, true, false, true, false, true, true, true, true, false, false,
    true, true, true, true, true, false, true, true, true, true, true, true, false, false,
    false, false, false, false, false, true, false, true, false, true, false, true, true,
    false, false, true, true, false, false, false, true],
   [false, false, true, false, true, true, false, true, false, false, true, true, true, false,
    false, true, false, false, false, false, true, false, false, true, false, true, false,
    false, true, false, false, true, true, false, true, true, false, true, true, true, false,
    false, false, true, true, true, true, false, true, false, false, false, false, false, true,
    true, false, true, false, true])

section NatPolyIrred

private theorem testBit_eq_false_of_log2_lt {n i : ℕ} (hn : n.log2 < i) :
    n.testBit i = false :=
  Nat.testBit_lt_two_pow
    (lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) hn))

private noncomputable def natToPoly (n : ℕ) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range (n.log2 + 1), if n.testBit i then Polynomial.X ^ i else 0

private theorem natToPoly_coeff (n j : ℕ) :
    (natToPoly n).coeff j = if n.testBit j then 1 else 0 := by
  rw [natToPoly, ← Polynomial.lcoeff_apply, map_sum]
  have hterm : ∀ i, Polynomial.lcoeff (ZMod 2) j
      (if n.testBit i then Polynomial.X (R := ZMod 2) ^ i else 0) =
      if i = j then (if n.testBit j then 1 else 0) else 0 := fun i ↦ by
    simp only [Polynomial.lcoeff_apply]
    by_cases hij : i = j
    · subst hij; by_cases hb : n.testBit i = true <;> simp [hb]
    · by_cases hb : n.testBit i = true <;> simp [hb, hij, Ne.symm hij]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_range]
  by_cases hj : j < n.log2 + 1
  · simp [hj]
  · simp [hj, @testBit_eq_false_of_log2_lt n j (by omega)]

private theorem natToPoly_eq_zero_iff {n : ℕ} : natToPoly n = 0 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ext j; simp [natToPoly_coeff]⟩
  by_contra hn
  have hc := congrArg (fun P : Polynomial (ZMod 2) ↦ P.coeff n.log2) h
  rw [natToPoly_coeff, Nat.testBit_log2 hn, Polynomial.coeff_zero] at hc; simp at hc

private theorem natToPoly_natDegree {n : ℕ} (hn : n ≠ 0) :
    (natToPoly n).natDegree = n.log2 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj; rw [natToPoly_coeff, testBit_eq_false_of_log2_lt hj]; rfl
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [natToPoly_coeff, Nat.testBit_log2 hn]; simp)

private theorem natToPoly_xor (a b : ℕ) :
    natToPoly (a ^^^ b) = natToPoly a + natToPoly b := by
  ext j; simp only [Polynomial.coeff_add, natToPoly_coeff, Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> decide

private theorem natToPoly_shiftLeft (d s : ℕ) :
    natToPoly (d <<< s) = Polynomial.X ^ s * natToPoly d := by
  ext j; rw [natToPoly_coeff, coeff_X_pow_mul_eq, natToPoly_coeff, Nat.testBit_shiftLeft]
  by_cases h : s ≤ j <;> simp [h]

private theorem natToPoly_two_pow (e : ℕ) : natToPoly (2 ^ e) = Polynomial.X ^ e := by
  ext j; rw [natToPoly_coeff, Nat.testBit_two_pow, Polynomial.coeff_X_pow]
  by_cases h : e = j
  · subst h; simp
  · simp [h, Ne.symm h]

private def expsToNat : List ℕ → ℕ
  | [] => 0
  | e :: es => (2 ^ e) ^^^ expsToNat es

private theorem natToPoly_expsToNat :
    ∀ es : List ℕ, natToPoly (expsToNat es) = expsToPoly es
  | [] => by simp [expsToNat, expsToPoly, natToPoly_eq_zero_iff.mpr rfl]
  | e :: es => by
    simp only [expsToNat, natToPoly_xor, natToPoly_two_pow, natToPoly_expsToNat es,
      expsToPoly, List.map_cons, List.sum_cons]

private def fastLog2 (n : ℕ) : ℕ :=
  if 128 ≤ n then 7 else if 64 ≤ n then 6 else if 32 ≤ n then 5 else
  if 16 ≤ n then 4 else if 8 ≤ n then 3 else if 4 ≤ n then 2 else
  if 2 ≤ n then 1 else 0

private theorem log2_eq_of_bounds {n k : ℕ} (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) :
    n.log2 = k := by
  have hn : n ≠ 0 := by have := Nat.one_le_two_pow (n := k); omega
  have := (Nat.le_log2 hn).mpr h1; have := (Nat.log2_lt hn).mpr h2; omega

private theorem fastLog2_eq_log2 {n : ℕ} (hn : n < 256) : fastLog2 n = n.log2 := by
  dsimp only [fastLog2]; split_ifs with h7 h6 h5 h4 h3 h2 h1
  · exact (log2_eq_of_bounds h7 hn).symm
  · exact (log2_eq_of_bounds h6 (by omega)).symm
  · exact (log2_eq_of_bounds h5 (by omega)).symm
  · exact (log2_eq_of_bounds h4 (by omega)).symm
  · exact (log2_eq_of_bounds h3 (by omega)).symm
  · exact (log2_eq_of_bounds h2 (by omega)).symm
  · exact (log2_eq_of_bounds h1 (by omega)).symm
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> decide

private def polyRemNatAux : ℕ → ℕ → ℕ → ℕ
  | 0, p, _ => p
  | fuel + 1, p, d =>
    if p = 0 ∨ d = 0 ∨ fastLog2 p < fastLog2 d then p
    else polyRemNatAux fuel (p ^^^ (d <<< (fastLog2 p - fastLog2 d))) d

private def polyRemNat (p d : ℕ) : ℕ := polyRemNatAux 8 p d

private theorem natToPoly_eq_mul_add_polyRemNatAux :
    ∀ (fuel p d : ℕ), ∃ q : Polynomial (ZMod 2),
      natToPoly p = q * natToPoly d + natToPoly (polyRemNatAux fuel p d)
  | 0, p, d => ⟨0, by simp [polyRemNatAux]⟩
  | fuel + 1, p, d => by
    dsimp only [polyRemNatAux]; split_ifs with h
    · exact ⟨0, by simp⟩
    · let s := fastLog2 p - fastLog2 d
      obtain ⟨q, hq⟩ := natToPoly_eq_mul_add_polyRemNatAux fuel (p ^^^ (d <<< s)) d
      refine ⟨Polynomial.X ^ s + q, ?_⟩
      rw [natToPoly_xor, natToPoly_shiftLeft] at hq
      linear_combination hq - poly_zmod2_add_self'' (Polynomial.X ^ s * natToPoly d)

private theorem xor_shiftLeft_lt {p d : ℕ} (hp : p ≠ 0) (hd : d ≠ 0) (hdeg : d.log2 ≤ p.log2) :
    let q := p ^^^ (d <<< (p.log2 - d.log2))
    q < p ∧ (q = 0 ∨ q.log2 < p.log2) := by
  intro q
  have hlog : q = 0 ∨ q.log2 < p.log2 := by
    by_cases hq : q = 0
    · exact Or.inl hq
    · refine Or.inr ?_; by_contra hle
      have hpi : p.log2 ≤ q.log2 := Nat.le_of_not_lt hle
      have hqt : q.testBit q.log2 = true := Nat.testBit_log2 hq
      have hq_false : q.testBit q.log2 = false := by
        change (p ^^^ (d <<< (p.log2 - d.log2))).testBit q.log2 = false
        rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
        rcases eq_or_lt_of_le hpi with hpeq | hplt
        · have hpt : p.testBit q.log2 = true := hpeq ▸ Nat.testBit_log2 hp
          have hdt : d.testBit (q.log2 - (p.log2 - d.log2)) = true := by
            rw [show q.log2 - (p.log2 - d.log2) = d.log2 by omega]; exact Nat.testBit_log2 hd
          rw [hpt, decide_eq_true (by omega : q.log2 ≥ p.log2 - d.log2), hdt]; rfl
        · rw [testBit_eq_false_of_log2_lt hplt, Bool.false_xor]
          by_cases hs : q.log2 ≥ p.log2 - d.log2
          · rw [decide_eq_true hs, Bool.true_and,
              testBit_eq_false_of_log2_lt (show d.log2 < q.log2 - (p.log2 - d.log2) by omega)]
          · rw [decide_eq_false hs, Bool.false_and]
      rw [hqt] at hq_false; cases hq_false
  refine ⟨?_, hlog⟩
  rcases hlog with hq0 | hqlt
  · rw [hq0]; omega
  · exact lt_of_lt_of_le Nat.lt_log2_self
      (le_trans (Nat.pow_le_pow_right (by omega) hqlt) ((Nat.le_log2 hp).mp le_rfl))

private theorem polyRemNatAux_log2_lt :
    ∀ (fuel p d : ℕ), p < 256 → d < 256 → d ≠ 0 → p.log2 < fuel + d.log2 →
      polyRemNatAux fuel p d = 0 ∨ (polyRemNatAux fuel p d).log2 < d.log2
  | 0, _, _, _, _, _, hlt => by dsimp only [polyRemNatAux]; exact Or.inr (by omega)
  | fuel + 1, p, d, hp256, hd256, hd, hlt => by
    dsimp only [polyRemNatAux]; rw [fastLog2_eq_log2 hp256, fastLog2_eq_log2 hd256]
    split_ifs with h
    · rcases h with rfl | rfl | hlt_pd
      · exact Or.inl rfl
      · exact absurd rfl hd
      · exact Or.inr hlt_pd
    · push Not at h; rcases h with ⟨hp, _, hle⟩
      have ⟨hq_lt, hq_log⟩ := xor_shiftLeft_lt hp hd hle
      rcases hq_log with hq0 | hqlt
      · rw [hq0]; exact Or.inl (by induction fuel <;> simp [polyRemNatAux])
      · exact polyRemNatAux_log2_lt fuel _ d (by omega) hd256 hd (by omega)

private theorem not_dvd_natToPoly_of_polyRemNat_ne_zero {p d : ℕ} (hp256 : p < 256)
    (hd256 : d < 256) (hd : d ≠ 0) (hrem : polyRemNat p d ≠ 0) :
    ¬ (natToPoly d ∣ natToPoly p) := by
  rintro ⟨m, hm⟩
  obtain ⟨q, hq⟩ := natToPoly_eq_mul_add_polyRemNatAux 8 p d
  change natToPoly p = q * natToPoly d + natToPoly (polyRemNat p d) at hq
  have hdvd : natToPoly d ∣ natToPoly (polyRemNat p d) := ⟨m - q, by linear_combination -hq + hm⟩
  have hr_ne : natToPoly (polyRemNat p d) ≠ 0 := by rwa [ne_eq, natToPoly_eq_zero_iff]
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hr_ne
  rw [natToPoly_natDegree hd, natToPoly_natDegree hrem] at hdeg_le
  have hp_log : p.log2 < 8 + d.log2 := by
    by_cases hp0 : p = 0
    · rw [hp0, Nat.log2_zero]; omega
    · have : p.log2 < 8 := (Nat.log2_lt hp0).mpr hp256; omega
  rcases polyRemNatAux_log2_lt 8 p d hp256 hd256 hd hp_log with hz | hlt
  · exact hrem hz
  · exact absurd hdeg_le (not_le_of_gt hlt)

private theorem pos_natDegree_of_not_isUnit {a : Polynomial (ZMod 2)} (ha0 : a ≠ 0)
    (ha_nu : ¬ IsUnit a) : 1 ≤ a.natDegree := by
  by_contra hle; have h0 : a.natDegree = 0 := by omega
  exact ha_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
    (by rw [Polynomial.degree_eq_natDegree ha0, h0, Nat.cast_zero]))

private theorem irreducible_natToPoly_of_le_seven {p : ℕ} (hp256 : p < 256)
    (hp_deg : 4 ≤ (natToPoly p).natDegree)
    (hrem : ∀ d ∈ Finset.Ico 2 16, polyRemNat p d ≠ 0) : Irreducible (natToPoly p) := by
  have hp_ne : natToPoly p ≠ 0 := fun hz ↦ by rw [hz, Polynomial.natDegree_zero] at hp_deg; omega
  have hp_nu : ¬ IsUnit (natToPoly p) := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  have hp_le : (natToPoly p).natDegree ≤ 7 := by
    have hp0 : p ≠ 0 := fun hz ↦ hp_ne (natToPoly_eq_zero_iff.mpr hz)
    rw [natToPoly_natDegree hp0]; have : p.log2 < 8 := (Nat.log2_lt hp0).mpr hp256; omega
  rw [irreducible_iff]; refine ⟨hp_nu, fun a b hab ↦ ?_⟩; by_contra hnot
  rcases not_or.mp hnot with ⟨ha_nu, hb_nu⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp [hp_ne] at hab
  have hb0 : b ≠ 0 := by rintro rfl; simp [hp_ne] at hab
  have ha_pos := pos_natDegree_of_not_isUnit ha0 ha_nu
  have hb_pos := pos_natDegree_of_not_isUnit hb0 hb_nu
  have hmul_deg : (natToPoly p).natDegree = a.natDegree + b.natDegree := by
    rw [hab, Polynomial.natDegree_mul ha0 hb0]
  have exists_small : ∃ c : Polynomial (ZMod 2),
      c ∣ natToPoly p ∧ 1 ≤ c.natDegree ∧ c.natDegree ≤ 3 := by
    by_cases ha3 : a.natDegree ≤ 3
    · exact ⟨a, ⟨b, hab⟩, ha_pos, ha3⟩
    · exact ⟨b, ⟨a, by rw [hab, mul_comm]⟩, hb_pos, by omega⟩
  obtain ⟨c, hc_dvd, hc1, hc3⟩ := exists_small
  let k := (c.coeff 0).val + 2 * (c.coeff 1).val + 4 * (c.coeff 2).val + 8 * (c.coeff 3).val
  have h0 := ZMod.val_lt (c.coeff 0); have h1 := ZMod.val_lt (c.coeff 1)
  have h2 := ZMod.val_lt (c.coeff 2); have h3 := ZMod.val_lt (c.coeff 3)
  have hk_lt : k < 16 := by dsimp only [k]; omega
  have hk_ge : 2 ≤ k := by
    have hc_ne : c ≠ 0 := by rintro rfl; simp at hc1
    have hlc : c.coeff c.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hc_ne
    have hval_ne : ∀ x : ZMod 2, x ≠ 0 → x.val = 1 := by decide
    rcases (by omega : c.natDegree = 1 ∨ c.natDegree = 2 ∨ c.natDegree = 3) with hd | hd | hd <;>
      · rw [hd] at hlc; have := hval_ne _ hlc; dsimp only [k]; omega
  have hck : natToPoly k = c := by
    ext i; rw [natToPoly_coeff]
    by_cases hi4 : 4 ≤ i
    · have hc0 : c.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hpow : k < 2 ^ i := lt_of_lt_of_le hk_lt
        (Nat.pow_le_pow_right (n := 2) (by omega) hi4)
      rw [hc0, Nat.testBit_lt_two_pow hpow]; rfl
    · have hval2 : ∀ x : ZMod 2, (if decide (x.val = 1) then (1 : ZMod 2) else 0) = x := by decide
      have hm : k / 2 ^ i % 2 = (c.coeff i).val := by
        interval_cases i <;> dsimp only [k] <;> omega
      rw [Nat.testBit_eq_decide_div_mod_eq, hm, hval2]
  rw [← hck] at hc_dvd
  exact not_dvd_natToPoly_of_polyRemNat_ne_zero hp256 (by omega) (by omega)
    (hrem k (Finset.mem_Ico.mpr ⟨hk_ge, hk_lt⟩)) hc_dvd

private def deg47Exps : List (List ℕ) :=
  [[4, 3, 2, 1, 0], [7, 3, 0], [7, 3, 2, 1, 0], [7, 4, 0], [7, 4, 3, 2, 0],
   [7, 5, 2, 1, 0], [7, 5, 3, 1, 0], [7, 5, 4, 3, 0], [7, 5, 4, 3, 2, 1, 0],
   [7, 6, 0], [7, 6, 3, 1, 0], [7, 6, 4, 1, 0], [7, 6, 4, 2, 0], [7, 6, 5, 2, 0],
   [7, 6, 5, 3, 2, 1, 0], [7, 6, 5, 4, 0], [7, 6, 5, 4, 2, 1, 0], [7, 6, 5, 4, 3, 2, 0]]

private theorem deg47Exps_ok : ∀ es ∈ deg47Exps,
    expsToNat es < 256 ∧ 4 ≤ fastLog2 (expsToNat es) ∧
      ∀ d ∈ Finset.Ico 2 16, polyRemNat (expsToNat es) d ≠ 0 := by decide

private theorem irreducible_mem_deg47 {es : List ℕ} (hes : es ∈ deg47Exps) :
    Irreducible (expsToPoly es) := by
  obtain ⟨hp256, hlo, hrem⟩ := deg47Exps_ok es hes
  rw [← natToPoly_expsToNat]; rw [fastLog2_eq_log2 hp256] at hlo
  have hne : expsToNat es ≠ 0 := by intro hz; rw [hz, Nat.log2_zero] at hlo; omega
  exact irreducible_natToPoly_of_le_seven hp256 (by rw [natToPoly_natDegree hne]; exact hlo) hrem

private theorem polyQ_eq_expsProd :
    polyQ = ([1] :: [1, 0] :: [1, 0] :: deg47Exps).foldr
      (fun es acc ↦ expsToPoly es * acc) 1 := by
  have hs6 : step3Pair [7, 6, 5, 4, 0] [7, 6, 5, 4, 2, 1, 0] [7, 6, 5, 4, 3, 2, 0]
      ([true], []) = accP6 := by decide
  have hs5 : step3Pair [7, 6, 4, 2, 0] [7, 6, 5, 2, 0] [7, 6, 5, 3, 2, 1, 0] accP6 =
      accP5 := by decide
  have hs4 : step3Pair [7, 6, 0] [7, 6, 3, 1, 0] [7, 6, 4, 1, 0] accP5 = accP4 := by decide
  have hs3 : step3Pair [7, 5, 3, 1, 0] [7, 5, 4, 3, 0] [7, 5, 4, 3, 2, 1, 0] accP4 =
      accP3 := by decide
  have hs2 : step3Pair [7, 4, 0] [7, 4, 3, 2, 0] [7, 5, 2, 1, 0] accP3 = accP2 := by decide
  have hs1 : step3Pair [4, 3, 2, 1, 0] [7, 3, 0] [7, 3, 2, 1, 0] accP2 = accP1 := by decide
  have hs0 : step3Pair [1] [1, 0] [1, 0] accP1 = (bitsMLo, bitsMHi) := by decide
  rw [polyQ_eq_pairToPoly, ← hs0, pairToPoly_step3Pair, ← hs1, pairToPoly_step3Pair,
    ← hs2, pairToPoly_step3Pair, ← hs3, pairToPoly_step3Pair, ← hs4, pairToPoly_step3Pair,
    ← hs5, pairToPoly_step3Pair, ← hs6, pairToPoly_step3Pair,
    show pairToPoly ([true], []) = 1 by simp [pairToPoly, bitVecToPoly]]
  rfl

end NatPolyIrred

/-- Complete factorization of `polyQ` over $\mathbb{F}_2[X]$ into powers of irreducible polynomials
displayed in Section 7.4 (lines 1536--1551). -/
theorem polyQ_factorization :
    polyQ =
      Polynomial.X (R := ZMod 2) * (Polynomial.X (R := ZMod 2) + 1) ^ 2 *
        (Polynomial.X (R := ZMod 2) ^ 4 + Polynomial.X (R := ZMod 2) ^ 3 +
          Polynomial.X (R := ZMod 2) ^ 2 + Polynomial.X (R := ZMod 2) + 1) *
        (Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 3 + 1) *
        (Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 3 +
          Polynomial.X (R := ZMod 2) ^ 2 + Polynomial.X (R := ZMod 2) + 1) *
        (Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 4 + 1) *
        (Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 4 +
          Polynomial.X (R := ZMod 2) ^ 3 + Polynomial.X (R := ZMod 2) ^ 2 + 1) *
        (Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 5 +
          Polynomial.X (R := ZMod 2) ^ 2 + Polynomial.X (R := ZMod 2) + 1) *
        (Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 5 +
          Polynomial.X (R := ZMod 2) ^ 3 + Polynomial.X (R := ZMod 2) + 1) *
        (Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 5 +
          Polynomial.X (R := ZMod 2) ^ 4 + Polynomial.X (R := ZMod 2) ^ 3 + 1) *
        (Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 5 +
          Polynomial.X (R := ZMod 2) ^ 4 + Polynomial.X (R := ZMod 2) ^ 3 +
          Polynomial.X (R := ZMod 2) ^ 2 + Polynomial.X (R := ZMod 2) + 1) *
        (Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 6 + 1) *
        (Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 6 +
          Polynomial.X (R := ZMod 2) ^ 3 + Polynomial.X (R := ZMod 2) + 1) *
        (Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 6 +
          Polynomial.X (R := ZMod 2) ^ 4 + Polynomial.X (R := ZMod 2) + 1) *
        (Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 6 +
          Polynomial.X (R := ZMod 2) ^ 4 + Polynomial.X (R := ZMod 2) ^ 2 + 1) *
        (Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 6 +
          Polynomial.X (R := ZMod 2) ^ 5 + Polynomial.X (R := ZMod 2) ^ 2 + 1) *
        (Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 6 +
          Polynomial.X (R := ZMod 2) ^ 5 + Polynomial.X (R := ZMod 2) ^ 3 +
          Polynomial.X (R := ZMod 2) ^ 2 + Polynomial.X (R := ZMod 2) + 1) *
        (Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 6 +
          Polynomial.X (R := ZMod 2) ^ 5 + Polynomial.X (R := ZMod 2) ^ 4 + 1) *
        (Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 6 +
          Polynomial.X (R := ZMod 2) ^ 5 + Polynomial.X (R := ZMod 2) ^ 4 +
          Polynomial.X (R := ZMod 2) ^ 2 + Polynomial.X (R := ZMod 2) + 1) *
        (Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 6 +
          Polynomial.X (R := ZMod 2) ^ 5 + Polynomial.X (R := ZMod 2) ^ 4 +
          Polynomial.X (R := ZMod 2) ^ 3 + Polynomial.X (R := ZMod 2) ^ 2 + 1) ∧
      ∀ f ∈ ([
        Polynomial.X (R := ZMod 2), Polynomial.X (R := ZMod 2) + 1,
        Polynomial.X (R := ZMod 2) ^ 4 + Polynomial.X (R := ZMod 2) ^ 3 +
          Polynomial.X (R := ZMod 2) ^ 2 + Polynomial.X (R := ZMod 2) + 1,
        Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 3 + 1,
        Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 3 +
          Polynomial.X (R := ZMod 2) ^ 2 + Polynomial.X (R := ZMod 2) + 1,
        Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 4 + 1,
        Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 4 +
          Polynomial.X (R := ZMod 2) ^ 3 + Polynomial.X (R := ZMod 2) ^ 2 + 1,
        Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 5 +
          Polynomial.X (R := ZMod 2) ^ 2 + Polynomial.X (R := ZMod 2) + 1,
        Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 5 +
          Polynomial.X (R := ZMod 2) ^ 3 + Polynomial.X (R := ZMod 2) + 1,
        Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 5 +
          Polynomial.X (R := ZMod 2) ^ 4 + Polynomial.X (R := ZMod 2) ^ 3 + 1,
        Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 5 +
          Polynomial.X (R := ZMod 2) ^ 4 + Polynomial.X (R := ZMod 2) ^ 3 +
          Polynomial.X (R := ZMod 2) ^ 2 + Polynomial.X (R := ZMod 2) + 1,
        Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 6 + 1,
        Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 6 +
          Polynomial.X (R := ZMod 2) ^ 3 + Polynomial.X (R := ZMod 2) + 1,
        Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 6 +
          Polynomial.X (R := ZMod 2) ^ 4 + Polynomial.X (R := ZMod 2) + 1,
        Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 6 +
          Polynomial.X (R := ZMod 2) ^ 4 + Polynomial.X (R := ZMod 2) ^ 2 + 1,
        Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 6 +
          Polynomial.X (R := ZMod 2) ^ 5 + Polynomial.X (R := ZMod 2) ^ 2 + 1,
        Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 6 +
          Polynomial.X (R := ZMod 2) ^ 5 + Polynomial.X (R := ZMod 2) ^ 3 +
          Polynomial.X (R := ZMod 2) ^ 2 + Polynomial.X (R := ZMod 2) + 1,
        Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 6 +
          Polynomial.X (R := ZMod 2) ^ 5 + Polynomial.X (R := ZMod 2) ^ 4 + 1,
        Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 6 +
          Polynomial.X (R := ZMod 2) ^ 5 + Polynomial.X (R := ZMod 2) ^ 4 +
          Polynomial.X (R := ZMod 2) ^ 2 + Polynomial.X (R := ZMod 2) + 1,
        Polynomial.X (R := ZMod 2) ^ 7 + Polynomial.X (R := ZMod 2) ^ 6 +
          Polynomial.X (R := ZMod 2) ^ 5 + Polynomial.X (R := ZMod 2) ^ 4 +
          Polynomial.X (R := ZMod 2) ^ 3 + Polynomial.X (R := ZMod 2) ^ 2 + 1
      ] : List (Polynomial (ZMod 2))), Irreducible f := by
  refine ⟨?_, ?_⟩
  · rw [polyQ_eq_expsProd]
    simp only [deg47Exps, List.foldr, expsToPoly, List.map, List.sum_cons, List.sum_nil,
      pow_zero, pow_one, add_zero, add_assoc, mul_assoc, mul_one, sq]
  · have hirr : ∀ f ∈ deg47Exps.map expsToPoly, Irreducible f := by
      rintro f hf; obtain ⟨es, hes, rfl⟩ := List.mem_map.mp hf; exact irreducible_mem_deg47 hes
    simp only [deg47Exps, List.map_cons, expsToPoly, List.map,
      List.sum_cons, List.sum_nil, pow_zero, pow_one, add_zero] at hirr
    intro f hf; rcases List.mem_cons.mp hf with rfl | hf1
    · exact Polynomial.irreducible_X
    · rcases List.mem_cons.mp hf1 with rfl | hf2
      · simpa only [Polynomial.C_1] using
          Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C (1 : ZMod 2))
      · simp only [add_assoc] at hf2; exact hirr f hf2

end Papers.arxiv_2307_11776
