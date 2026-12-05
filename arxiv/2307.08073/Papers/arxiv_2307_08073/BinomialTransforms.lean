module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalika Prasad, Munesh Kumari, Rabiranjan
   Mohanta, Hrishikesh Mahato, "The sequence of higher order Mersenne numbers and associated
   binomial transforms", arXiv:2307.08073, https://arxiv.org/abs/2307.08073. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08073.Defs
public import Papers.arxiv_2307_08073.SumsAndGeneratingFunctions

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial Transforms of Higher-Order Mersenne Numbers

This module formalizes Subsection 2.4 (`Binomial transforms`) of
*The sequence of higher order Mersenne numbers and associated binomial transforms*
(`arXiv:2307.08073v1`): initial sequence tables `B_1, ..., B_5`, Pascal shift and forward
difference relations (Lemma 2.21), homogeneous second-order linear recurrence (Theorem 2.22),
Binet-type closed-form formula (Theorem 2.23), formal and real-analytic ordinary generating
functions with the Barry–Prodinger transformation (Theorem 2.24), and formal and real-analytic
exponential generating functions (Theorem 2.25).

## Main declarations

- `Papers.arxiv_2307_08073.higherOrderMersenneBinomial_succ`,
  `Papers.arxiv_2307_08073.higherOrderMersenneBinomial_succ_sub`: Pascal shift and forward
  difference identities for `b_{k, n}`.
- `Papers.arxiv_2307_08073.cast_higherOrderMersenneBinomial_recurrence`,
  `Papers.arxiv_2307_08073.cast_higherOrderMersenneBinomial_eq_lucasU`: two-step recurrence
  `b_{k, n+1} = (2 + m_k) b_{k, n} - 2 m_k b_{k, n-1}` and `LinearRecurrence.lucasU` bridge.
- `Papers.arxiv_2307_08073.higherOrderMersenneBinomial_binet`,
  `Papers.arxiv_2307_08073.higherOrderMersenneBinomial_table`: Binet-type formula
  `b_{k, n} = (m_k^n - 2^n) / (2^k - 1)` and exact tables for `B_1, ..., B_5`.
- `Papers.arxiv_2307_08073.higherOrderMersenneBinomialOGF`,
  `Papers.arxiv_2307_08073.higherOrderMersenneBinomialOGF_mul_eq_X`,
  `Papers.arxiv_2307_08073.tsum_higherOrderMersenneBinomial_mul_pow`,
  `Papers.arxiv_2307_08073.tsum_higherOrderMersenneBinomial_eq_barry_prodinger`: formal and
  analytic ordinary generating functions and Barry–Prodinger transformation.
- `Papers.arxiv_2307_08073.egf_higherOrderMersenneBinomial`,
  `Papers.arxiv_2307_08073.hasSum_higherOrderMersenneBinomial_egf`,
  `Papers.arxiv_2307_08073.tsum_higherOrderMersenneBinomial_egf`: formal and analytic
  exponential generating functions `E_k(x) = (e^{m_k x} - e^{2x}) / (2^k - 1)`.

## Source correspondence

- `main.tex` (`arXiv:2307.08073v1`):
  - Initial lists `B_1, ..., B_5` (L503–509): `higherOrderMersenneBinomial_table`.
  - Lemma 2.21 (L510–527) and forward difference (L529–531):
    `higherOrderMersenneBinomial_succ`, `higherOrderMersenneBinomial_succ_sub`,
    `cast_higherOrderMersenneBinomial_succ_sub`.
  - Theorem 2.22 (Eq. (2.12), L532–563):
    `cast_higherOrderMersenneBinomial_recurrence`, `higherOrderMersenneBinomial_add_two_nat`,
    `cast_higherOrderMersenneBinomial_eq_lucasU`, `isSolution_higherOrderMersenneBinomial`.
  - Theorem 2.23 (L564–581):
    `mul_cast_higherOrderMersenneBinomial_eq`, `higherOrderMersenneBinomial_binet`,
    `higherOrderMersenneBinomial_eq_div_nat`, `charPoly_higherOrderMersenneBinomial_eq`.
  - Theorem 2.24 (Eq. (2.15), L583–592):
    `higherOrderMersenneBinomialOGF_mul_eq_X`, `hasSum_higherOrderMersenneBinomial_mul_pow`,
    `tsum_higherOrderMersenneBinomial_mul_pow`,
    `tsum_higherOrderMersenneBinomial_eq_barry_prodinger`.
  - Theorem 2.25 (L593–607):
    `egf_higherOrderMersenneBinomial`, `hasSum_higherOrderMersenneBinomial_egf`,
    `tsum_higherOrderMersenneBinomial_egf`.

## Formalization notes

All theorem statements formalized in this module hold without modification (in the printed proof
of Theorem 2.23 at `main.tex:572`, the intermediate characteristic equation is written with
`- 2 m_k` instead of `+ 2 m_k`, while its stated roots `r_1 = m_k`, `r_2 = 2` and the resulting
Binet formula in Theorem 2.23 are unaffected).
-/

public section

namespace Papers.arxiv_2307_08073

section ShiftAndRecurrence

/-- Pascal shift identity for the binomial transform of higher-order Mersenne numbers:
`b_{k, n+1} = ∑_{i=0}^n C(n, i) * (M_{i+1}^{(k)} + M_i^{(k)})`. -/
theorem higherOrderMersenneBinomial_succ (k n : ℕ) :
    higherOrderMersenneBinomial k (n + 1) =
      ∑ i ∈ Finset.range (n + 1),
        n.choose i * (higherOrderMersenne k (i + 1) + higherOrderMersenne k i) := by
  rw [higherOrderMersenneBinomial_apply, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_mul, Nat.choose_succ_succ]
  have hsplit :
      (∑ i ∈ Finset.range (n + 1),
          (n.choose i + n.choose (i + 1)) * higherOrderMersenne k (i + 1)) +
        higherOrderMersenne k 0 =
      (∑ i ∈ Finset.range (n + 1), n.choose i * higherOrderMersenne k (i + 1)) +
        ((∑ i ∈ Finset.range (n + 1), n.choose (i + 1) * higherOrderMersenne k (i + 1)) +
          higherOrderMersenne k 0) := by
    simp only [add_mul, Finset.sum_add_distrib, add_assoc]
  rw [hsplit]
  have hshift :
      (∑ i ∈ Finset.range (n + 1), n.choose (i + 1) * higherOrderMersenne k (i + 1)) +
          higherOrderMersenne k 0 =
        ∑ i ∈ Finset.range (n + 1), n.choose i * higherOrderMersenne k i := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, zero_mul, add_zero]
    symm
    rw [Finset.sum_range_succ', Nat.choose_zero_right, one_mul]
  rw [hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Monotonicity `b_{k, n} ≤ b_{k, n+1}` for all `k, n : ℕ`. -/
theorem higherOrderMersenneBinomial_le_succ (k n : ℕ) :
    higherOrderMersenneBinomial k n ≤ higherOrderMersenneBinomial k (n + 1) := by
  rw [higherOrderMersenneBinomial_succ, higherOrderMersenneBinomial_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

/-- Forward difference of `b_{k, n}` on `ℕ`:
`b_{k, n+1} - b_{k, n} = ∑_{i=0}^n C(n, i) * M_{i+1}^{(k)}`. -/
theorem higherOrderMersenneBinomial_succ_sub (k n : ℕ) :
    higherOrderMersenneBinomial k (n + 1) - higherOrderMersenneBinomial k n =
      ∑ i ∈ Finset.range (n + 1), n.choose i * higherOrderMersenne k (i + 1) := by
  have hadd :
      higherOrderMersenneBinomial k (n + 1) =
        (∑ i ∈ Finset.range (n + 1), n.choose i * higherOrderMersenne k (i + 1)) +
          higherOrderMersenneBinomial k n := by
    rw [higherOrderMersenneBinomial_succ, higherOrderMersenneBinomial_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  omega

/-- Forward difference of `b_{k, n}` over any commutative ring `R`:
`b_{k, n+1} - b_{k, n} = ∑_{i=0}^n C(n, i) * M_{i+1}^{(k)}`. -/
theorem cast_higherOrderMersenneBinomial_succ_sub {R : Type*} [CommRing R] (k n : ℕ) :
    (higherOrderMersenneBinomial k (n + 1) : R) - (higherOrderMersenneBinomial k n : R) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : R) * (higherOrderMersenne k (i + 1) : R) := by
  have hle := higherOrderMersenneBinomial_le_succ k n
  have h := congrArg (Nat.cast (R := R)) (higherOrderMersenneBinomial_succ_sub k n)
  rw [Nat.cast_sub hle] at h
  push_cast at h
  exact h

/-- Cleared-denominator Binet identity for `b_{k, n}` over any commutative ring `R`:
`((2 : R)^k - 1) * b_{k, n} = m_k^n - 2^n`. -/
theorem mul_cast_higherOrderMersenneBinomial_eq {R : Type*} [CommRing R] (k n : ℕ) :
    ((2 : R) ^ k - 1) * (higherOrderMersenneBinomial k n : R) =
      (mersenneLucas k : R) ^ n - (2 : R) ^ n := by
  rw [higherOrderMersenneBinomial_apply, Nat.cast_sum, Finset.mul_sum]
  have hsum :
      (∑ i ∈ Finset.range (n + 1),
          ((2 : R) ^ k - 1) * ↑(n.choose i * higherOrderMersenne k i)) =
        (∑ i ∈ Finset.range (n + 1), (n.choose i : R) * ((2 : R) ^ k) ^ i) -
          (∑ i ∈ Finset.range (n + 1), (n.choose i : R) * 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    have hm := mul_cast_higherOrderMersenne_eq (R := R) k i
    linear_combination (n.choose i : R) * hm
  rw [hsum, ← PaperLib.Combinatorics.binomialTransform_apply,
    ← PaperLib.Combinatorics.binomialTransform_apply,
    PaperLib.Combinatorics.binomialTransform_pow,
    PaperLib.Combinatorics.binomialTransform_const, mul_one, cast_mersenneLucas_eq]

/-- **Binet-type formula** for the binomial transform `b_{k, n}` over any characteristic-zero
field `K`: `b_{k, n} = (m_k^n - 2^n) / (2^k - 1)` for `k ≥ 1`. -/
theorem higherOrderMersenneBinomial_binet {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) :
    (higherOrderMersenneBinomial k n : K) =
      ((mersenneLucas k : K) ^ n - (2 : K) ^ n) / ((2 : K) ^ k - 1) := by
  rw [eq_div_iff (two_pow_sub_one_ne_zero hk), mul_comm]
  exact mul_cast_higherOrderMersenneBinomial_eq k n

/-- Exact `ℕ` closed-form quotient `b_{k, n} = (m_k^n - 2^n) / (2^k - 1)` for `k ≥ 1`. -/
theorem higherOrderMersenneBinomial_eq_div_nat {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    higherOrderMersenneBinomial k n = (mersenneLucas k ^ n - 2 ^ n) / (2 ^ k - 1) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hpos : 0 < 2 ^ k - 1 := by
    have : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  have hle : 2 ^ n ≤ mersenneLucas k ^ n := by
    refine Nat.pow_le_pow_left ?_ n
    rw [mersenneLucas_apply]
    have : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  have hmul : higherOrderMersenneBinomial k n * (2 ^ k - 1) = mersenneLucas k ^ n - 2 ^ n := by
    zify [h1, hle]
    have hz := mul_cast_higherOrderMersenneBinomial_eq (R := ℤ) k n
    linarith [hz]
  exact (Nat.div_eq_of_eq_mul_left hpos hmul.symm).symm

/-- Homogeneous order-two recurrence on `ℕ` (written without subtraction):
`b_{k, n+2} + 2 * m_k * b_{k, n} = (2 + m_k) * b_{k, n+1}` for `k ≥ 1`. -/
theorem higherOrderMersenneBinomial_add_two_nat {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    higherOrderMersenneBinomial k (n + 2) + 2 * mersenneLucas k * higherOrderMersenneBinomial k n =
      (2 + mersenneLucas k) * higherOrderMersenneBinomial k (n + 1) := by
  zify
  have hc : (2 : ℤ) ^ k - 1 ≠ 0 := two_pow_sub_one_ne_zero hk
  refine mul_left_cancel₀ hc ?_
  have h0 := mul_cast_higherOrderMersenneBinomial_eq (R := ℤ) k n
  have h1 := mul_cast_higherOrderMersenneBinomial_eq (R := ℤ) k (n + 1)
  have h2 := mul_cast_higherOrderMersenneBinomial_eq (R := ℤ) k (n + 2)
  have hm1 : (mersenneLucas k : ℤ) ^ (n + 1) = (mersenneLucas k : ℤ) * (mersenneLucas k : ℤ) ^ n :=
    pow_succ' _ _
  have hm2 : (mersenneLucas k : ℤ) ^ (n + 2) =
      (mersenneLucas k : ℤ) ^ 2 * (mersenneLucas k : ℤ) ^ n := by
    rw [pow_add, mul_comm]
  have hp1 : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := pow_succ' _ _
  have hp2 : (2 : ℤ) ^ (n + 2) = 4 * (2 : ℤ) ^ n := by rw [pow_add]; ring
  linear_combination
    h2 + 2 * (mersenneLucas k : ℤ) * h0 - (2 + (mersenneLucas k : ℤ)) * h1 +
      hm2 - (2 + (mersenneLucas k : ℤ)) * hm1 - hp2 + (2 + (mersenneLucas k : ℤ)) * hp1

/-- Homogeneous order-two recurrence `b_{k, n+2} = (2 + m_k) * b_{k, n+1} - 2 * m_k * b_{k, n}`
in any commutative ring `R` for `k ≥ 1`. -/
theorem cast_higherOrderMersenneBinomial_add_two {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    (higherOrderMersenneBinomial k (n + 2) : R) =
      (2 + (mersenneLucas k : R)) * (higherOrderMersenneBinomial k (n + 1) : R) -
        2 * (mersenneLucas k : R) * (higherOrderMersenneBinomial k n : R) := by
  have h := congrArg (Nat.cast (R := R)) (higherOrderMersenneBinomial_add_two_nat hk n)
  push_cast at h
  exact eq_sub_of_add_eq h

/-- Two-step recurrence `b_{k, n+1} = (2 + m_k) * b_{k, n} - 2 * m_k * b_{k, n-1}` for `k ≥ 1`
and `n ≥ 1` in any commutative ring `R`. -/
theorem cast_higherOrderMersenneBinomial_recurrence {R : Type*} [CommRing R] {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (higherOrderMersenneBinomial k (n + 1) : R) =
      (2 + (mersenneLucas k : R)) * (higherOrderMersenneBinomial k n : R) -
        2 * (mersenneLucas k : R) * (higherOrderMersenneBinomial k (n - 1) : R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa using cast_higherOrderMersenneBinomial_add_two (R := R) hk m

/-- Over any commutative ring `R` and `k ≥ 1`, `(higherOrderMersenneBinomial k · : ℕ → R)` solves
`LinearRecurrence.orderTwo (2 + m_k) (2 * m_k)`. -/
theorem isSolution_higherOrderMersenneBinomial {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (LinearRecurrence.orderTwo (2 + (mersenneLucas k : R)) (2 * (mersenneLucas k : R))).IsSolution
      (fun n ↦ (higherOrderMersenneBinomial k n : R)) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]
  exact cast_higherOrderMersenneBinomial_add_two hk

/-- Over any commutative ring `R` and `k ≥ 1`, `(higherOrderMersenneBinomial k n : R)` coincides
with `LinearRecurrence.lucasU (2 + m_k) (2 * m_k) n`. -/
theorem cast_higherOrderMersenneBinomial_eq_lucasU {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    (higherOrderMersenneBinomial k n : R) =
      LinearRecurrence.lucasU (2 + (mersenneLucas k : R)) (2 * (mersenneLucas k : R)) n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [higherOrderMersenneBinomial_zero]
    simp
  | one =>
    rw [higherOrderMersenneBinomial_one hk]
    simp
  | more n ih0 ih1 =>
    rw [cast_higherOrderMersenneBinomial_add_two hk n, LinearRecurrence.lucasU_add_two, ih0, ih1]

/-- Factorization of the characteristic polynomial of the binomial-transform recurrence:
`r^2 - (2 + m_k) r + 2 m_k = (r - m_k)(r - 2)`. -/
theorem charPoly_higherOrderMersenneBinomial_eq (R : Type*) [CommRing R] (k : ℕ) :
    (LinearRecurrence.orderTwo (2 + (mersenneLucas k : R))
        (2 * (mersenneLucas k : R))).charPoly =
      (Polynomial.X - Polynomial.C (mersenneLucas k : R)) *
        (Polynomial.X - Polynomial.C 2) := by
  simp only [LinearRecurrence.charPoly_orderTwo, map_add, map_mul, map_ofNat]
  ring

private lemma higherOrderMersenneBinomial_table_k1 :
    (List.range 6).map (higherOrderMersenneBinomial 1) = [0, 1, 5, 19, 65, 211] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, higherOrderMersenneBinomial_eq_div_nat (by decide : 1 ≤ 1),
    mersenneLucas_apply]
  norm_num

private lemma higherOrderMersenneBinomial_table_k2 :
    (List.range 6).map (higherOrderMersenneBinomial 2) = [0, 1, 7, 39, 203, 1031] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, higherOrderMersenneBinomial_eq_div_nat (by decide : 1 ≤ 2),
    mersenneLucas_apply]
  norm_num

private lemma higherOrderMersenneBinomial_table_k3 :
    (List.range 6).map (higherOrderMersenneBinomial 3) = [0, 1, 11, 103, 935, 8431] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, higherOrderMersenneBinomial_eq_div_nat (by decide : 1 ≤ 3),
    mersenneLucas_apply]
  norm_num

private lemma higherOrderMersenneBinomial_table_k4 :
    (List.range 6).map (higherOrderMersenneBinomial 4) = [0, 1, 19, 327, 5567, 94655] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, higherOrderMersenneBinomial_eq_div_nat (by decide : 1 ≤ 4),
    mersenneLucas_apply]
  norm_num

private lemma higherOrderMersenneBinomial_table_k5 :
    (List.range 6).map (higherOrderMersenneBinomial 5) = [0, 1, 35, 1159, 38255, 1262431] := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, higherOrderMersenneBinomial_eq_div_nat (by decide : 1 ≤ 5),
    mersenneLucas_apply]
  norm_num

/-- Initial six values of the binomial transform sequences `B_1, B_2, B_3, B_4, B_5`
(`n = 0, 1, 2, 3, 4, 5`). -/
theorem higherOrderMersenneBinomial_table :
    (List.range 6).map (higherOrderMersenneBinomial 1) = [0, 1, 5, 19, 65, 211] ∧
    (List.range 6).map (higherOrderMersenneBinomial 2) = [0, 1, 7, 39, 203, 1031] ∧
    (List.range 6).map (higherOrderMersenneBinomial 3) = [0, 1, 11, 103, 935, 8431] ∧
    (List.range 6).map (higherOrderMersenneBinomial 4) = [0, 1, 19, 327, 5567, 94655] ∧
    (List.range 6).map (higherOrderMersenneBinomial 5) = [0, 1, 35, 1159, 38255, 1262431] :=
  ⟨higherOrderMersenneBinomial_table_k1, higherOrderMersenneBinomial_table_k2,
    higherOrderMersenneBinomial_table_k3, higherOrderMersenneBinomial_table_k4,
    higherOrderMersenneBinomial_table_k5⟩

end ShiftAndRecurrence

section GeneratingFunctions

/-- Formal ordinary generating series `b_k(X) = ∑_{n ≥ 0} b_{k, n} X^n` over a semiring `R`. -/
def higherOrderMersenneBinomialOGF (R : Type*) [Semiring R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (higherOrderMersenneBinomial k n : R)

/-- Definitional equation for `higherOrderMersenneBinomialOGF`. -/
theorem higherOrderMersenneBinomialOGF_def (R : Type*) [Semiring R] (k : ℕ) :
    higherOrderMersenneBinomialOGF R k =
      PowerSeries.mk fun n ↦ (higherOrderMersenneBinomial k n : R) := by
  rfl

@[simp]
theorem coeff_higherOrderMersenneBinomialOGF (R : Type*) [Semiring R] (k n : ℕ) :
    PowerSeries.coeff n (higherOrderMersenneBinomialOGF R k) =
      (higherOrderMersenneBinomial k n : R) := by
  simp [higherOrderMersenneBinomialOGF_def]

@[simp]
theorem constantCoeff_higherOrderMersenneBinomialOGF (R : Type*) [Semiring R] (k : ℕ) :
    PowerSeries.constantCoeff (higherOrderMersenneBinomialOGF R k) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_higherOrderMersenneBinomialOGF,
    higherOrderMersenneBinomial_zero, Nat.cast_zero]

/-- Formal rational ordinary generating-function identity for `b_{k, n}`:
`b_k(X) * (1 - (2 + m_k) X + 2 m_k X^2) = X` over any commutative ring `R` for `k ≥ 1`. -/
theorem higherOrderMersenneBinomialOGF_mul_eq_X {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    higherOrderMersenneBinomialOGF R k *
        (1 - PowerSeries.C (2 + (mersenneLucas k : R)) * PowerSeries.X +
          PowerSeries.C (2 * (mersenneLucas k : R)) * PowerSeries.X ^ 2) =
      PowerSeries.X := by
  have hmul :
      higherOrderMersenneBinomialOGF R k *
          (1 - PowerSeries.C (2 + (mersenneLucas k : R)) * PowerSeries.X +
            PowerSeries.C (2 * (mersenneLucas k : R)) * PowerSeries.X ^ 2) =
        higherOrderMersenneBinomialOGF R k -
          PowerSeries.C (2 + (mersenneLucas k : R)) *
            (PowerSeries.X * higherOrderMersenneBinomialOGF R k) +
          PowerSeries.C (2 * (mersenneLucas k : R)) *
            (PowerSeries.X * (PowerSeries.X * higherOrderMersenneBinomialOGF R k)) := by
    ring
  rw [hmul]
  ext n
  rcases n with _ | _ | n
  · simp
  · rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul,
      coeff_higherOrderMersenneBinomialOGF, coeff_higherOrderMersenneBinomialOGF,
      higherOrderMersenneBinomial_one hk, higherOrderMersenneBinomial_zero]
    simp
  · have hne : n + 2 ≠ 1 := by omega
    rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      coeff_higherOrderMersenneBinomialOGF, coeff_higherOrderMersenneBinomialOGF,
      coeff_higherOrderMersenneBinomialOGF, PowerSeries.coeff_X,
      cast_higherOrderMersenneBinomial_add_two hk n]
    simp only [hne, ↓reduceIte]
    ring

/-- Analytic ordinary generating function for `b_{k, n}` over `ℝ`: for `k ≥ 1` and
`|x| < 1 / m_k`,
`∑_{n=0}^∞ b_{k, n} x^n = x / (1 - (2 + m_k) x + 2 m_k x^2)`. -/
theorem hasSum_higherOrderMersenneBinomial_mul_pow {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : |x| < 1 / (mersenneLucas k : ℝ)) :
    HasSum (fun n : ℕ ↦ (higherOrderMersenneBinomial k n : ℝ) * x ^ n)
      (x / (1 - (2 + (mersenneLucas k : ℝ)) * x + 2 * (mersenneLucas k : ℝ) * x ^ 2)) := by
  have h2k_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hmk_ge3 : (3 : ℝ) ≤ (mersenneLucas k : ℝ) := by
    rw [cast_mersenneLucas_eq]
    linarith
  have hmk_pos : (0 : ℝ) < (mersenneLucas k : ℝ) := by linarith
  have hmkx_lt_one : |(mersenneLucas k : ℝ) * x| < 1 := by
    rw [abs_mul, abs_of_pos hmk_pos]
    exact (lt_div_iff₀' hmk_pos).mp hx
  have h2x_lt_one : |2 * x| < 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hinv : 1 / (mersenneLucas k : ℝ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hmk_ge3
    linarith
  have hg1 : HasSum (fun n : ℕ ↦ ((mersenneLucas k : ℝ) * x) ^ n)
      (1 - (mersenneLucas k : ℝ) * x)⁻¹ :=
    hasSum_geometric_of_abs_lt_one hmkx_lt_one
  have hg2 : HasSum (fun n : ℕ ↦ (2 * x) ^ n) (1 - 2 * x)⁻¹ :=
    hasSum_geometric_of_abs_lt_one h2x_lt_one
  have hcomb := (hg1.sub hg2).div_const ((2 : ℝ) ^ k - 1)
  have hfun :
      (fun n : ℕ ↦ (((mersenneLucas k : ℝ) * x) ^ n - (2 * x) ^ n) / ((2 : ℝ) ^ k - 1)) =
        fun n : ℕ ↦ (higherOrderMersenneBinomial k n : ℝ) * x ^ n := by
    ext n
    rw [higherOrderMersenneBinomial_binet (K := ℝ) hk n, mul_pow, mul_pow]
    ring
  have h1mk_ne : 1 - (mersenneLucas k : ℝ) * x ≠ 0 := by
    linarith [(abs_lt.mp hmkx_lt_one).2]
  have h12_ne : 1 - 2 * x ≠ 0 := by
    linarith [(abs_lt.mp h2x_lt_one).2]
  have hquad_eq :
      1 - (2 + (mersenneLucas k : ℝ)) * x + 2 * (mersenneLucas k : ℝ) * x ^ 2 =
        (1 - (mersenneLucas k : ℝ) * x) * (1 - 2 * x) := by
    ring
  have hquad_ne :
      1 - (2 + (mersenneLucas k : ℝ)) * x + 2 * (mersenneLucas k : ℝ) * x ^ 2 ≠ 0 := by
    rw [hquad_eq]
    exact mul_ne_zero h1mk_ne h12_ne
  have hc_ne : (2 : ℝ) ^ k - 1 ≠ 0 := two_pow_sub_one_ne_zero hk
  have hval :
      ((1 - (mersenneLucas k : ℝ) * x)⁻¹ - (1 - 2 * x)⁻¹) / ((2 : ℝ) ^ k - 1) =
        x / (1 - (2 + (mersenneLucas k : ℝ)) * x + 2 * (mersenneLucas k : ℝ) * x ^ 2) := by
    rw [hquad_eq, inv_sub_inv h1mk_ne h12_ne, div_div, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero h1mk_ne h12_ne) hc_ne) (mul_ne_zero h1mk_ne h12_ne),
      cast_mersenneLucas_eq]
    ring
  rwa [hfun, hval] at hcomb

/-- Summability of the ordinary generating series `∑_{n=0}^∞ b_{k, n} x^n` for `k ≥ 1` and
`|x| < 1 / m_k`. -/
theorem summable_higherOrderMersenneBinomial_mul_pow {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : |x| < 1 / (mersenneLucas k : ℝ)) :
    Summable (fun n : ℕ ↦ (higherOrderMersenneBinomial k n : ℝ) * x ^ n) :=
  (hasSum_higherOrderMersenneBinomial_mul_pow hk hx).summable

/-- Analytic ordinary generating function formula
`∑' n, b_{k, n} x^n = x / (1 - (2 + m_k) x + 2 m_k x^2)` for `k ≥ 1` and `|x| < 1 / m_k`. -/
theorem tsum_higherOrderMersenneBinomial_mul_pow {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : |x| < 1 / (mersenneLucas k : ℝ)) :
    (∑' n : ℕ, (higherOrderMersenneBinomial k n : ℝ) * x ^ n) =
      x / (1 - (2 + (mersenneLucas k : ℝ)) * x + 2 * (mersenneLucas k : ℝ) * x ^ 2) :=
  (hasSum_higherOrderMersenneBinomial_mul_pow hk hx).tsum_eq

/-- Barry–Prodinger generating-function relation for `b_{k, n}` over `ℝ`: for `k ≥ 1` and
`|x| < 1 / m_k`, the generating series of `b_{k, n}` equals `(1 / (1 - x)) * G(x / (1 - x), k)`. -/
theorem tsum_higherOrderMersenneBinomial_eq_barry_prodinger {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : |x| < 1 / (mersenneLucas k : ℝ)) :
    (∑' n : ℕ, (higherOrderMersenneBinomial k n : ℝ) * x ^ n) =
      (1 / (1 - x)) *
        (∑' n : ℕ, (higherOrderMersenne k n : ℝ) * (x / (1 - x)) ^ n) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hmk_pos : (0 : ℝ) < (mersenneLucas k : ℝ) := by
    rw [cast_mersenneLucas_eq]; linarith
  have hmk_mul : (mersenneLucas k : ℝ) * |x| < 1 := (lt_div_iff₀' hmk_pos).mp hx
  rw [cast_mersenneLucas_eq] at hmk_mul
  have hx_lt_one : |x| < 1 := by
    have : 0 ≤ |x| := abs_nonneg x
    nlinarith
  have h1x_pos : 0 < 1 - x := by linarith [(abs_lt.mp hx_lt_one).2]
  have hsub_lt : |x / (1 - x)| < 1 / (2 : ℝ) ^ k := by
    rw [abs_div, abs_of_pos h1x_pos, div_lt_div_iff₀ h1x_pos h2k_pos, one_mul]
    have hx_le : x ≤ |x| := le_abs_self x
    linarith
  rw [tsum_higherOrderMersenneBinomial_mul_pow hk hx,
    tsum_higherOrderMersenne_mul_pow hk hsub_lt]
  have h1x_ne : 1 - x ≠ 0 := h1x_pos.ne'
  have ht1_ne : x / (1 - x) - 1 ≠ 0 := by
    intro h
    have hmul1 : x = 1 * (1 - x) := (div_eq_iff h1x_ne).mp (sub_eq_zero.mp h)
    have hx_half : x = 1 / 2 := by linarith
    rw [hx_half, abs_of_pos (by norm_num)] at hmk_mul
    linarith
  have ht2_ne : (2 : ℝ) ^ k * (x / (1 - x)) - 1 ≠ 0 := by
    have hlt : (2 : ℝ) ^ k * |x / (1 - x)| < 1 := (lt_div_iff₀' h2k_pos).mp hsub_lt
    have hle : x / (1 - x) ≤ |x / (1 - x)| := le_abs_self _
    nlinarith
  have hquad_ne :
      1 - (2 + (mersenneLucas k : ℝ)) * x + 2 * (mersenneLucas k : ℝ) * x ^ 2 ≠ 0 := by
    have h1 : 1 - ((2 : ℝ) ^ k + 1) * x > 0 := by
      have hx_le : x ≤ |x| := le_abs_self x
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ k + 1 := by linarith
      nlinarith
    have h2 : 1 - 2 * x > 0 := by
      have hx_le : x ≤ |x| := le_abs_self x
      nlinarith
    have hfac :
        1 - (2 + (mersenneLucas k : ℝ)) * x + 2 * (mersenneLucas k : ℝ) * x ^ 2 =
          (1 - ((2 : ℝ) ^ k + 1) * x) * (1 - 2 * x) := by
      rw [cast_mersenneLucas_eq]
      ring
    rw [hfac]
    exact mul_ne_zero h1.ne' h2.ne'
  field_simp [h1x_ne, ht1_ne, ht2_ne, hquad_ne]
  rw [cast_mersenneLucas_eq]
  ring

/-- Formal exponential generating series (`PowerSeries.egf`) for `b_{k, n}` over any
characteristic-zero field `K` and `k ≥ 1`:
`egf (b_{k, n}) = (2^k - 1)⁻¹ • (exp(m_k X) - exp(2 X))`. -/
theorem egf_higherOrderMersenneBinomial {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.egf (fun n ↦ (higherOrderMersenneBinomial k n : K)) =
      ((2 : K) ^ k - 1)⁻¹ •
        (PowerSeries.rescale (mersenneLucas k : K) (PowerSeries.exp K) -
          PowerSeries.rescale (2 : K) (PowerSeries.exp K)) := by
  ext n
  simp only [PowerSeries.coeff_egf, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, higherOrderMersenneBinomial_binet hk n]
  ring

/-- Analytic exponential generating function for `b_{k, n}` over `ℝ`: for every `k ≥ 1` and
every `x : ℝ`, `∑_{n=0}^∞ b_{k, n} x^n / n! = (e^{m_k x} - e^{2x}) / (2^k - 1)`. -/
theorem hasSum_higherOrderMersenneBinomial_egf {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (higherOrderMersenneBinomial k n : ℝ) * (x ^ n / (n.factorial : ℝ)))
      ((Real.exp ((mersenneLucas k : ℝ) * x) - Real.exp (2 * x)) / ((2 : ℝ) ^ k - 1)) := by
  have he1 : HasSum (fun n : ℕ ↦ ((mersenneLucas k : ℝ) * x) ^ n / (n.factorial : ℝ))
      (Real.exp ((mersenneLucas k : ℝ) * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ((mersenneLucas k : ℝ) * x)
  have he2 : HasSum (fun n : ℕ ↦ (2 * x) ^ n / (n.factorial : ℝ)) (Real.exp (2 * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (2 * x)
  have hcomb := (he1.sub he2).div_const ((2 : ℝ) ^ k - 1)
  refine hcomb.congr_fun fun n ↦ ?_
  rw [higherOrderMersenneBinomial_binet (K := ℝ) hk n, mul_pow, mul_pow]
  ring

/-- Summability of the exponential generating series `∑_{n=0}^∞ b_{k, n} x^n / n!` for all
`k ≥ 1` and `x : ℝ`. -/
theorem summable_higherOrderMersenneBinomial_egf {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    Summable (fun n : ℕ ↦ (higherOrderMersenneBinomial k n : ℝ) * (x ^ n / (n.factorial : ℝ))) :=
  (hasSum_higherOrderMersenneBinomial_egf hk x).summable

/-- Analytic exponential generating function formula
`∑' n, b_{k, n} (x^n / n!) = (e^{m_k x} - e^{2x}) / (2^k - 1)` for all `k ≥ 1` and `x : ℝ`. -/
theorem tsum_higherOrderMersenneBinomial_egf {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    (∑' n : ℕ, (higherOrderMersenneBinomial k n : ℝ) * (x ^ n / (n.factorial : ℝ))) =
      (Real.exp ((mersenneLucas k : ℝ) * x) - Real.exp (2 * x)) / ((2 : ℝ) ^ k - 1) :=
  (hasSum_higherOrderMersenneBinomial_egf hk x).tsum_eq

end GeneratingFunctions

end Papers.arxiv_2307_08073
