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
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Identities for Mersenne and Higher-Order Mersenne Numbers

This module formalizes all algebraic identities, limiting ratios, and inter-relations with
higher-order Jacobsthal and Jacobsthal–Lucas numbers from Sections 1 and 2.1–2.2 of
*The sequence of higher order Mersenne numbers and associated binomial transforms*
(`arXiv:2307.08073`).

## Main results

- `Papers.arxiv_2307_08073.mersenne_mul_succ_add`, `mersenne_mul_succ`, `mersenne_add`,
  `mersenne_two_mul`, `mersenne_three_mul`, `mersenne_four_mul`: classical Mersenne
  subsequence and addition identities (Theorems 2.1–2.5, Corollaries 2.2, 2.4, Example 1).
- `Papers.arxiv_2307_08073.tendsto_higherOrderMersenne_succ_div`: limiting ratio
  `lim_{n → ∞} M_{n+1}^{(k)} / M_n^{(k)} = 2^k` (Theorem 2.7).
- `Papers.arxiv_2307_08073.catalan_identity`, `cassini_identity`, `docagne_identity`,
  `vajda_identity`, `honsberger_identity`: Binet-derived identities, including the sharp
  repair of Vajda's identity (Theorems 2.8–2.12, Corollary 2.9).
- `Papers.arxiv_2307_08073.higherOrderMersenne_eq_higherOrderJacobsthal_*`,
  `higherOrderMersenne_two_mul_eq_jacobsthal_mul_lucas`, and Theorem 2.16 identities relating
  `M_n^{(k)}`, `J_n^{(k)}`, and `j_n^{(k)}` (Theorems 2.15–2.16).

## Source correspondence

- `main.tex` (`arXiv:2307.08073`):
  - Section 1 (L71–82): `mersenne_succ`, initial lists, `charPoly_mersenne_eq`.
  - Section 2 (L88–159): Theorems `thm1` (2.1), 2.3, 2.5; Corollaries 2.2, 2.4; Example 1.
  - Subsection 2.1 (L174–215): Table 1 (`higherOrderMersenne_table`), characteristic
    polynomial `charPoly_higherOrderMersenne_eq` (L219).
  - Subsection 2.2 (L224–417): Theorems 2.7, 2.8 (`thmCatalan`), Corollary 2.9 (`cassini`),
    Theorems 2.10, 2.11 (repaired), 2.12, 2.15 (`relation`), and 2.16.

## Formalization Notes

Theorem 2.11 (Vajda's identity, `main.tex:279-284`) contains a sign and constant error in
the source paper; `vajda_identity` proves the sharp corrected formula, and the literal source
formula is refuted in `Papers/arxiv_2307_08073/ErrataCounterexamples.lean` and documented in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_08073

section ClassicalIdentities

/-- One-step affine recurrence `M_{n+1} = 2 * M_n + 1` for classical Mersenne numbers. -/
theorem mersenne_succ (n : ℕ) : mersenne (n + 1) = 2 * mersenne n + 1 := by
  zify
  simp only [cast_mersenne_eq]
  rw [pow_succ']
  ring

/-- Initial classical Mersenne numbers `M_0, ..., M_8` (`0, 1, 3, 7, 15, 31, 63, 127, 255`). -/
theorem mersenne_initial_values :
    (List.range 9).map mersenne = [0, 1, 3, 7, 15, 31, 63, 127, 255] := by
  norm_num [List.range_succ, mersenne]

/-- Initial Mersenne–Lucas numbers `m_0, ..., m_7` (`2, 3, 5, 9, 17, 33, 65, 129`). -/
theorem mersenneLucas_initial_values :
    (List.range 8).map mersenneLucas = [2, 3, 5, 9, 17, 33, 65, 129] := by
  norm_num [List.range_succ, mersenneLucas_apply]

/-- Factorization of the characteristic polynomial of the classical Mersenne/Mersenne–Lucas
recurrence `r^2 - 3r + 2 = (r - 1)(r - 2)`. -/
theorem charPoly_mersenne_eq (R : Type*) [CommRing R] :
    (LinearRecurrence.orderTwo (3 : R) 2).charPoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C 2) := by
  simp only [LinearRecurrence.charPoly_orderTwo, map_ofNat]
  ring

/-- Subsequence recurrence for classical Mersenne numbers:
`M_{k(n+1) + α} = 2^k * M_{kn + α} + M_k` for all `k, n, α : ℕ`. -/
theorem mersenne_mul_succ_add (k n α : ℕ) :
    mersenne (k * (n + 1) + α) = 2 ^ k * mersenne (k * n + α) + mersenne k := by
  zify
  simp only [cast_mersenne_eq]
  rw [show k * (n + 1) + α = k + (k * n + α) by ring, pow_add]
  ring

/-- Subsequence recurrence specialized to `α = 0`:
`M_{k(n+1)} = 2^k * M_{kn} + M_k`. -/
theorem mersenne_mul_succ (k n : ℕ) :
    mersenne (k * (n + 1)) = 2 ^ k * mersenne (k * n) + mersenne k := by
  simpa using mersenne_mul_succ_add k n 0

/-- Initial five terms of the residue-class subsequences `{M_{3n}}`, `{M_{3n+1}}`,
and `{M_{3n+2}}`. -/
theorem example_mersenne_three_mul :
    (List.range 5).map (fun n ↦ mersenne (3 * n)) = [0, 7, 63, 511, 4095] ∧
    (List.range 5).map (fun n ↦ mersenne (3 * n + 1)) = [1, 15, 127, 1023, 8191] ∧
    (List.range 5).map (fun n ↦ mersenne (3 * n + 2)) = [3, 31, 255, 2047, 16383] := by
  norm_num [List.range_succ, mersenne]

/-- Addition formula for classical Mersenne numbers: `M_{n+m} = 2^n * M_m + M_n`. -/
theorem mersenne_add (n m : ℕ) : mersenne (n + m) = 2 ^ n * mersenne m + mersenne n := by
  zify
  simp only [cast_mersenne_eq]
  rw [pow_add]
  ring

/-- Doubling formula `M_{2k} = M_k * (2^k + 1)` and `M_{2k} = M_k * m_k`. -/
theorem mersenne_two_mul (k : ℕ) :
    mersenne (2 * k) = mersenne k * (2 ^ k + 1) ∧
    mersenne (2 * k) = mersenne k * mersenneLucas k := by
  have h : mersenne (2 * k) = mersenne k * (2 ^ k + 1) := by
    zify
    simp only [cast_mersenne_eq]
    rw [mul_comm 2 k, pow_mul]
    ring
  exact ⟨h, by simpa only [mersenneLucas_apply] using h⟩

/-- Tripling formula `M_{3k} = 2^k * M_k * m_k + M_k = M_k * (2^k * m_k + 1)`. -/
theorem mersenne_three_mul (k : ℕ) :
    mersenne (3 * k) = 2 ^ k * mersenne k * mersenneLucas k + mersenne k ∧
    mersenne (3 * k) = mersenne k * (2 ^ k * mersenneLucas k + 1) := by
  zify
  simp only [cast_mersenne_eq, cast_mersenneLucas_eq]
  rw [mul_comm 3 k, pow_mul]
  constructor <;> ring

/-- Quadrupling formula `M_{4k} = M_k * m_k * m_{2k}`. -/
theorem mersenne_four_mul (k : ℕ) :
    mersenne (4 * k) = mersenne k * mersenneLucas k * mersenneLucas (2 * k) := by
  zify
  simp only [cast_mersenne_eq, cast_mersenneLucas_eq]
  rw [mul_comm 4 k, mul_comm 2 k, pow_mul, pow_mul]
  ring

/-- Explicit geometric-sum factorization `M_{kn} = M_k * ∑ i < n, (2^k)^i`. -/
theorem mersenne_mul_eq_mul_sum (k n : ℕ) :
    mersenne (k * n) = mersenne k * ∑ i ∈ Finset.range n, (2 ^ k) ^ i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [mersenne_zero]
  · rw [← higherOrderMersenne_mul_mersenne k n, mul_comm]
    congr 1
    simpa using cast_higherOrderMersenne_eq_sum_range (R := ℕ) hk n

end ClassicalIdentities

section TableAndCharacteristic

private lemma higherOrderMersenne_table_k1 :
    (List.range 6).map (higherOrderMersenne 1) = [0, 1, 3, 7, 15, 31] := by
  simp [List.range_succ, higherOrderMersenne_succ]

private lemma higherOrderMersenne_table_k2 :
    (List.range 6).map (higherOrderMersenne 2) = [0, 1, 5, 21, 85, 341] := by
  simp [List.range_succ, higherOrderMersenne_succ]

private lemma higherOrderMersenne_table_k3 :
    (List.range 6).map (higherOrderMersenne 3) = [0, 1, 9, 73, 585, 4681] := by
  simp [List.range_succ, higherOrderMersenne_succ]

private lemma higherOrderMersenne_table_k4 :
    (List.range 6).map (higherOrderMersenne 4) = [0, 1, 17, 273, 4369, 69905] := by
  simp [List.range_succ, higherOrderMersenne_succ]

private lemma higherOrderMersenne_table_k5 :
    (List.range 6).map (higherOrderMersenne 5) = [0, 1, 33, 1057, 33825, 1082401] := by
  simp [List.range_succ, higherOrderMersenne_succ]

/-- Exact values of `M_n^{(k)}` for `k ∈ {1, 2, 3, 4, 5}` and `n ∈ {0, 1, 2, 3, 4, 5}`. -/
theorem higherOrderMersenne_table :
    (List.range 6).map (higherOrderMersenne 1) = [0, 1, 3, 7, 15, 31] ∧
    (List.range 6).map (higherOrderMersenne 2) = [0, 1, 5, 21, 85, 341] ∧
    (List.range 6).map (higherOrderMersenne 3) = [0, 1, 9, 73, 585, 4681] ∧
    (List.range 6).map (higherOrderMersenne 4) = [0, 1, 17, 273, 4369, 69905] ∧
    (List.range 6).map (higherOrderMersenne 5) = [0, 1, 33, 1057, 33825, 1082401] :=
  ⟨higherOrderMersenne_table_k1, higherOrderMersenne_table_k2, higherOrderMersenne_table_k3,
    higherOrderMersenne_table_k4, higherOrderMersenne_table_k5⟩

/-- Factorization of the characteristic polynomial of the higher-order Mersenne recurrence:
`x^2 - (2^k + 1)x + 2^k = (x - 2^k)(x - 1)`. -/
theorem charPoly_higherOrderMersenne_eq (R : Type*) [CommRing R] (k : ℕ) :
    (LinearRecurrence.orderTwo ((2 : R) ^ k + 1) ((2 : R) ^ k)).charPoly =
      (Polynomial.X - Polynomial.C ((2 : R) ^ k)) * (Polynomial.X - 1) := by
  simp only [LinearRecurrence.charPoly_orderTwo, map_add, map_one]
  ring

end TableAndCharacteristic

section LimitAndBinetIdentities

open Filter

/-- Limiting ratio of consecutive higher-order Mersenne numbers:
`lim_{n → ∞} M_{n+1}^{(k)} / M_n^{(k)} = 2^k` for `k ≥ 1`. -/
theorem tendsto_higherOrderMersenne_succ_div {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n ↦ (higherOrderMersenne k (n + 1) : ℝ) / (higherOrderMersenne k n : ℝ))
      atTop (nhds ((2 : ℝ) ^ k)) := by
  let q : ℝ := (2 : ℝ) ^ (- (k : ℤ))
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt_one : q < 1 := by
    dsimp [q]
    rw [zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hq_ne : q ≠ 0 := by positivity
  have hpow_lim : Tendsto (fun n : ℕ ↦ q ^ (n + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).comp (tendsto_add_atTop_nat 1)
  have hnum : Tendsto (fun n : ℕ ↦ 1 - q ^ (n + 1)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hpow_lim
  have hden : Tendsto (fun n : ℕ ↦ q - q ^ (n + 1)) atTop (nhds (q - 0)) :=
    tendsto_const_nhds.sub hpow_lim
  have hquot : Tendsto (fun n : ℕ ↦ (1 - q ^ (n + 1)) / (q - q ^ (n + 1)))
      atTop (nhds ((1 - 0) / (q - 0))) :=
    hnum.div hden (by simpa using hq_ne)
  have hlim_eq : (1 - 0 : ℝ) / (q - 0) = (2 : ℝ) ^ k := by
    dsimp [q]
    rw [sub_zero, sub_zero, zpow_neg, zpow_natCast, div_inv_eq_mul, one_mul]
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hbinet_n := higherOrderMersenne_binet (K := ℝ) hk n
  have hbinet_succ := higherOrderMersenne_binet (K := ℝ) hk (n + 1)
  have h2k_sub_ne : (2 : ℝ) ^ k - 1 ≠ 0 := two_pow_sub_one_ne_zero hk
  have hpow_n_sub_ne : ((2 : ℝ) ^ k) ^ n - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < ((2 : ℝ) ^ k) ^ n := one_lt_pow₀ (by linarith) (by omega)
    linarith
  have hq_mul : q * (2 : ℝ) ^ k = 1 := by
    dsimp [q]
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ h2k_pos.ne']
  have hq_pow : q ^ (n + 1) * ((2 : ℝ) ^ k) ^ (n + 1) = 1 := by
    rw [← mul_pow, hq_mul, one_pow]
  have hden_ne : q - q ^ (n + 1) ≠ 0 := by
    have hlt : q ^ (n + 1) < q := by
      have := pow_lt_pow_right_of_lt_one₀ (by positivity : 0 < q) hq_lt_one (by omega : 1 < n + 1)
      simpa using this
    linarith
  rw [hbinet_succ, hbinet_n, div_div_div_cancel_right₀ h2k_sub_ne]
  rw [div_eq_div_iff hden_ne hpow_n_sub_ne]
  have hqn : q ^ n * ((2 : ℝ) ^ k) ^ n = 1 := by
    rw [← mul_pow, hq_mul, one_pow]
  have h2 : q ^ (n + 1) * ((2 : ℝ) ^ k) ^ n = q := by
    rw [pow_succ', mul_assoc, hqn, mul_one]
  have h4 : q * ((2 : ℝ) ^ k) ^ (n + 1) = ((2 : ℝ) ^ k) ^ n := by
    rw [pow_succ', ← mul_assoc, hq_mul, one_mul]
  linear_combination -h2 + hq_pow - h4

private lemma catalan_identity_int {k : ℕ} (hk : 1 ≤ k) {n r : ℕ} (hr : r ≤ n) :
    (higherOrderMersenne k (n - r) : ℤ) * (higherOrderMersenne k (n + r) : ℤ) -
        (higherOrderMersenne k n : ℤ) ^ 2 =
      -((2 : ℤ) ^ k) ^ (n - r) * (higherOrderMersenne k r : ℤ) ^ 2 := by
  have hc : ((2 : ℤ) ^ k - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (two_pow_sub_one_ne_zero hk)
  refine mul_left_cancel₀ hc ?_
  have hm1 := mul_cast_higherOrderMersenne_eq (R := ℤ) k (n - r)
  have hm2 := mul_cast_higherOrderMersenne_eq (R := ℤ) k (n + r)
  have hm3 := mul_cast_higherOrderMersenne_eq (R := ℤ) k n
  have hm4 := mul_cast_higherOrderMersenne_eq (R := ℤ) k r
  have hexp1 : ((2 : ℤ) ^ k) ^ (n - r) * ((2 : ℤ) ^ k) ^ (n + r) = ((2 : ℤ) ^ k) ^ (2 * n) := by
    rw [← pow_add, show (n - r) + (n + r) = 2 * n by omega]
  have hexp2 : ((2 : ℤ) ^ k) ^ (n - r) * ((2 : ℤ) ^ k) ^ r = ((2 : ℤ) ^ k) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  have hexp3 : ((2 : ℤ) ^ k) ^ (n - r) * ((2 : ℤ) ^ k) ^ (2 * r) = ((2 : ℤ) ^ k) ^ (n + r) := by
    rw [← pow_add, show (n - r) + 2 * r = n + r by omega]
  have hexp4 : (((2 : ℤ) ^ k) ^ n) ^ 2 = ((2 : ℤ) ^ k) ^ (2 * n) := by
    rw [← pow_mul, mul_comm n 2]
  have hexp5 : (((2 : ℤ) ^ k) ^ r) ^ 2 = ((2 : ℤ) ^ k) ^ (2 * r) := by
    rw [← pow_mul, mul_comm r 2]
  calc
    ((2 : ℤ) ^ k - 1) ^ 2 *
        ((higherOrderMersenne k (n - r) : ℤ) * (higherOrderMersenne k (n + r) : ℤ) -
          (higherOrderMersenne k n : ℤ) ^ 2)
      = (((2 : ℤ) ^ k - 1) * (higherOrderMersenne k (n - r) : ℤ)) *
          (((2 : ℤ) ^ k - 1) * (higherOrderMersenne k (n + r) : ℤ)) -
          (((2 : ℤ) ^ k - 1) * (higherOrderMersenne k n : ℤ)) ^ 2 := by ring
    _ = (((2 : ℤ) ^ k) ^ (n - r) - 1) * (((2 : ℤ) ^ k) ^ (n + r) - 1) -
          (((2 : ℤ) ^ k) ^ n - 1) ^ 2 := by rw [hm1, hm2, hm3]
    _ = -((2 : ℤ) ^ k) ^ (n - r) * (((2 : ℤ) ^ k) ^ r - 1) ^ 2 := by
          linear_combination
            hexp1 - hexp4 + ((2 : ℤ) ^ k) ^ (n - r) * hexp5 + hexp3 - 2 * hexp2
    _ = -((2 : ℤ) ^ k) ^ (n - r) * (((2 : ℤ) ^ k - 1) * (higherOrderMersenne k r : ℤ)) ^ 2 := by
          rw [hm4]
    _ = ((2 : ℤ) ^ k - 1) ^ 2 *
          (-((2 : ℤ) ^ k) ^ (n - r) * (higherOrderMersenne k r : ℤ) ^ 2) := by ring

/-- **Catalan's identity** for higher-order Mersenne numbers over any commutative ring `R`:
`M_{n-r}^{(k)} * M_{n+r}^{(k)} - (M_n^{(k)})^2 = -(2^k)^{n-r} * (M_r^{(k)})^2` for `r ≤ n`
and `k ≥ 1`. -/
theorem catalan_identity {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) {n r : ℕ} (hr : r ≤ n) :
    (higherOrderMersenne k (n - r) : R) * (higherOrderMersenne k (n + r) : R) -
        (higherOrderMersenne k n : R) ^ 2 =
      -((2 : R) ^ k) ^ (n - r) * (higherOrderMersenne k r : R) ^ 2 := by
  have h := congrArg (Int.cast (R := R)) (catalan_identity_int hk hr)
  push_cast at h
  exact h

/-- **Cassini's identity** for higher-order Mersenne numbers over any commutative ring `R`:
`M_{n-1}^{(k)} * M_{n+1}^{(k)} - (M_n^{(k)})^2 = -(2^k)^{n-1}` for `k ≥ 1` and `n ≥ 1`. -/
theorem cassini_identity {R : Type*} [CommRing R] {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (higherOrderMersenne k (n - 1) : R) * (higherOrderMersenne k (n + 1) : R) -
        (higherOrderMersenne k n : R) ^ 2 =
      -((2 : R) ^ k) ^ (n - 1) := by
  have h := catalan_identity (R := R) hk hn
  simpa [higherOrderMersenne_one hk] using h

private lemma docagne_identity_int {k : ℕ} (hk : 1 ≤ k) {n m : ℕ} (hnm : n ≤ m) :
    (higherOrderMersenne k (n + 1) : ℤ) * (higherOrderMersenne k m : ℤ) -
        (higherOrderMersenne k n : ℤ) * (higherOrderMersenne k (m + 1) : ℤ) =
      ((2 : ℤ) ^ k) ^ n * (higherOrderMersenne k (m - n) : ℤ) := by
  have hc : ((2 : ℤ) ^ k - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (two_pow_sub_one_ne_zero hk)
  refine mul_left_cancel₀ hc ?_
  have hm1 := mul_cast_higherOrderMersenne_eq (R := ℤ) k (n + 1)
  have hm2 := mul_cast_higherOrderMersenne_eq (R := ℤ) k m
  have hm3 := mul_cast_higherOrderMersenne_eq (R := ℤ) k n
  have hm4 := mul_cast_higherOrderMersenne_eq (R := ℤ) k (m + 1)
  have hm5 := mul_cast_higherOrderMersenne_eq (R := ℤ) k (m - n)
  have hexp1 : ((2 : ℤ) ^ k) ^ (n + 1) * ((2 : ℤ) ^ k) ^ m =
      ((2 : ℤ) ^ k) ^ n * ((2 : ℤ) ^ k) ^ (m + 1) := by
    rw [← pow_add, ← pow_add, show n + 1 + m = n + (m + 1) by ring]
  have hexp2 : ((2 : ℤ) ^ k) ^ n * ((2 : ℤ) ^ k) ^ (m - n) = ((2 : ℤ) ^ k) ^ m := by
    rw [← pow_add, Nat.add_sub_cancel' hnm]
  have hexp3 : ((2 : ℤ) ^ k) ^ (n + 1) = (2 : ℤ) ^ k * ((2 : ℤ) ^ k) ^ n := pow_succ' _ _
  have hexp4 : ((2 : ℤ) ^ k) ^ (m + 1) = (2 : ℤ) ^ k * ((2 : ℤ) ^ k) ^ m := pow_succ' _ _
  calc
    ((2 : ℤ) ^ k - 1) ^ 2 *
        ((higherOrderMersenne k (n + 1) : ℤ) * (higherOrderMersenne k m : ℤ) -
          (higherOrderMersenne k n : ℤ) * (higherOrderMersenne k (m + 1) : ℤ))
      = (((2 : ℤ) ^ k - 1) * (higherOrderMersenne k (n + 1) : ℤ)) *
          (((2 : ℤ) ^ k - 1) * (higherOrderMersenne k m : ℤ)) -
          (((2 : ℤ) ^ k - 1) * (higherOrderMersenne k n : ℤ)) *
          (((2 : ℤ) ^ k - 1) * (higherOrderMersenne k (m + 1) : ℤ)) := by ring
    _ = (((2 : ℤ) ^ k) ^ (n + 1) - 1) * (((2 : ℤ) ^ k) ^ m - 1) -
          (((2 : ℤ) ^ k) ^ n - 1) * (((2 : ℤ) ^ k) ^ (m + 1) - 1) := by
          rw [hm1, hm2, hm3, hm4]
    _ = ((2 : ℤ) ^ k - 1) * ((2 : ℤ) ^ k) ^ n * (((2 : ℤ) ^ k) ^ (m - n) - 1) := by
          linear_combination hexp1 - hexp3 - ((2 : ℤ) ^ k - 1) * hexp2 + hexp4
    _ = ((2 : ℤ) ^ k - 1) * ((2 : ℤ) ^ k) ^ n *
          (((2 : ℤ) ^ k - 1) * (higherOrderMersenne k (m - n) : ℤ)) := by rw [hm5]
    _ = ((2 : ℤ) ^ k - 1) ^ 2 *
          (((2 : ℤ) ^ k) ^ n * (higherOrderMersenne k (m - n) : ℤ)) := by ring

/-- **d'Ocagne's identity** for higher-order Mersenne numbers over any commutative ring `R`:
`M_{n+1}^{(k)} * M_m^{(k)} - M_n^{(k)} * M_{m+1}^{(k)} = (2^k)^n * M_{m-n}^{(k)}` for
`n ≤ m` (in particular for `m > n`) and `k ≥ 1`. -/
theorem docagne_identity {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) {n m : ℕ} (hnm : n ≤ m) :
    (higherOrderMersenne k (n + 1) : R) * (higherOrderMersenne k m : R) -
        (higherOrderMersenne k n : R) * (higherOrderMersenne k (m + 1) : R) =
      ((2 : R) ^ k) ^ n * (higherOrderMersenne k (m - n) : R) := by
  have h := congrArg (Int.cast (R := R)) (docagne_identity_int hk hnm)
  push_cast at h
  exact h

private lemma vajda_identity_int {k : ℕ} (hk : 1 ≤ k) (n m r : ℕ) :
    (higherOrderMersenne k (n + m) : ℤ) * (higherOrderMersenne k (n + r) : ℤ) -
        (higherOrderMersenne k n : ℤ) * (higherOrderMersenne k (n + m + r) : ℤ) =
      ((2 : ℤ) ^ k) ^ n * (higherOrderMersenne k r : ℤ) * (higherOrderMersenne k m : ℤ) := by
  have hc : ((2 : ℤ) ^ k - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (two_pow_sub_one_ne_zero hk)
  refine mul_left_cancel₀ hc ?_
  have hm1 := mul_cast_higherOrderMersenne_eq (R := ℤ) k (n + m)
  have hm2 := mul_cast_higherOrderMersenne_eq (R := ℤ) k (n + r)
  have hm3 := mul_cast_higherOrderMersenne_eq (R := ℤ) k n
  have hm4 := mul_cast_higherOrderMersenne_eq (R := ℤ) k (n + m + r)
  have hmr := mul_cast_higherOrderMersenne_eq (R := ℤ) k r
  have hmm := mul_cast_higherOrderMersenne_eq (R := ℤ) k m
  have hexp1 : ((2 : ℤ) ^ k) ^ (n + m) * ((2 : ℤ) ^ k) ^ (n + r) =
      ((2 : ℤ) ^ k) ^ n * ((2 : ℤ) ^ k) ^ (n + m + r) := by
    rw [← pow_add, ← pow_add, show n + m + (n + r) = n + (n + m + r) by ring]
  have hexp2 : ((2 : ℤ) ^ k) ^ (n + m) = ((2 : ℤ) ^ k) ^ n * ((2 : ℤ) ^ k) ^ m := pow_add _ _ _
  have hexp3 : ((2 : ℤ) ^ k) ^ (n + r) = ((2 : ℤ) ^ k) ^ n * ((2 : ℤ) ^ k) ^ r := pow_add _ _ _
  have hexp4 : ((2 : ℤ) ^ k) ^ (n + m + r) =
      ((2 : ℤ) ^ k) ^ n * (((2 : ℤ) ^ k) ^ m * ((2 : ℤ) ^ k) ^ r) := by
    rw [← pow_add, ← pow_add, add_assoc]
  calc
    ((2 : ℤ) ^ k - 1) ^ 2 *
        ((higherOrderMersenne k (n + m) : ℤ) * (higherOrderMersenne k (n + r) : ℤ) -
          (higherOrderMersenne k n : ℤ) * (higherOrderMersenne k (n + m + r) : ℤ))
      = (((2 : ℤ) ^ k - 1) * (higherOrderMersenne k (n + m) : ℤ)) *
          (((2 : ℤ) ^ k - 1) * (higherOrderMersenne k (n + r) : ℤ)) -
          (((2 : ℤ) ^ k - 1) * (higherOrderMersenne k n : ℤ)) *
          (((2 : ℤ) ^ k - 1) * (higherOrderMersenne k (n + m + r) : ℤ)) := by ring
    _ = (((2 : ℤ) ^ k) ^ (n + m) - 1) * (((2 : ℤ) ^ k) ^ (n + r) - 1) -
          (((2 : ℤ) ^ k) ^ n - 1) * (((2 : ℤ) ^ k) ^ (n + m + r) - 1) := by
          rw [hm1, hm2, hm3, hm4]
    _ = ((2 : ℤ) ^ k) ^ n * (((2 : ℤ) ^ k) ^ r - 1) * (((2 : ℤ) ^ k) ^ m - 1) := by
          linear_combination hexp1 - hexp2 - hexp3 + hexp4
    _ = ((2 : ℤ) ^ k) ^ n * (((2 : ℤ) ^ k - 1) * (higherOrderMersenne k r : ℤ)) *
          (((2 : ℤ) ^ k - 1) * (higherOrderMersenne k m : ℤ)) := by rw [hmr, hmm]
    _ = ((2 : ℤ) ^ k - 1) ^ 2 *
          (((2 : ℤ) ^ k) ^ n * (higherOrderMersenne k r : ℤ) *
            (higherOrderMersenne k m : ℤ)) := by ring

/-- **Vajda's identity** for higher-order Mersenne numbers over any commutative ring `R`:
`M_{n+m}^{(k)} * M_{n+r}^{(k)} - M_n^{(k)} * M_{n+m+r}^{(k)} = (2^k)^n * M_r^{(k)} * M_m^{(k)}`
for `k ≥ 1`. -/
theorem vajda_identity {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (n m r : ℕ) :
    (higherOrderMersenne k (n + m) : R) * (higherOrderMersenne k (n + r) : R) -
        (higherOrderMersenne k n : R) * (higherOrderMersenne k (n + m + r) : R) =
      ((2 : R) ^ k) ^ n * (higherOrderMersenne k r : R) * (higherOrderMersenne k m : R) := by
  have h := congrArg (Int.cast (R := R)) (vajda_identity_int hk n m r)
  push_cast at h
  exact h

/-- **Vajda's identity (Binet form)** over any characteristic-zero field `K`:
`M_{n+m}^{(k)} * M_{n+r}^{(k)} - M_n^{(k)} * M_{n+m+r}^{(k)} =`
`(2^k)^n * (((2^k)^r - 1) / (2^k - 1)) * M_m^{(k)}` for `k ≥ 1`. -/
theorem vajda_identity_binet {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k)
    (n m r : ℕ) :
    (higherOrderMersenne k (n + m) : K) * (higherOrderMersenne k (n + r) : K) -
        (higherOrderMersenne k n : K) * (higherOrderMersenne k (n + m + r) : K) =
      ((2 : K) ^ k) ^ n * ((((2 : K) ^ k) ^ r - 1) / ((2 : K) ^ k - 1)) *
        (higherOrderMersenne k m : K) := by
  rw [vajda_identity (R := K) hk n m r, ← higherOrderMersenne_binet (K := K) hk r]

/-- **Honsberger's identity** for higher-order Mersenne numbers over any characteristic-zero
field `K`, for `k ≥ 1` and `p ≥ 1`. -/
theorem honsberger_identity {K : Type*} [Field K] [CharZero K] {k p : ℕ} (hk : 1 ≤ k)
    (hp : 1 ≤ p) (n : ℕ) :
    (higherOrderMersenne k (p - 1) : K) * (higherOrderMersenne k n : K) +
        (higherOrderMersenne k p : K) * (higherOrderMersenne k (n + 1) : K) =
      (((2 : K) ^ k) ^ (p + n - 1) * (mersenneLucas (2 * k) : K) -
          (((2 : K) ^ k) ^ (p - 1) + ((2 : K) ^ k) ^ n) * (mersenneLucas k : K) + 2) /
        ((2 : K) ^ k - 1) ^ 2 := by
  have hc : (2 : K) ^ k - 1 ≠ 0 := two_pow_sub_one_ne_zero hk
  rw [higherOrderMersenne_binet hk (p - 1), higherOrderMersenne_binet hk n,
    higherOrderMersenne_binet hk p, higherOrderMersenne_binet hk (n + 1)]
  simp only [cast_mersenneLucas_eq]
  rw [mul_comm 2 k, pow_mul (2 : K) k 2]
  have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp
  have hpn_sub : p + n - 1 = (p - 1) + n := by omega
  have hp1 : ((2 : K) ^ k) ^ p = (2 : K) ^ k * ((2 : K) ^ k) ^ (p - 1) := by
    nth_rw 1 [← hp_sub]
    rw [pow_succ']
  have hn1 : ((2 : K) ^ k) ^ (n + 1) = (2 : K) ^ k * ((2 : K) ^ k) ^ n := pow_succ' _ _
  have hpn : ((2 : K) ^ k) ^ (p + n - 1) = ((2 : K) ^ k) ^ (p - 1) * ((2 : K) ^ k) ^ n := by
    rw [hpn_sub, pow_add]
  field_simp [hc]
  rw [hp1, hn1, hpn]
  ring

end LimitAndBinetIdentities

section JacobsthalRelations

private lemma two_pow_four_sub_one_ne_zero {R : Type*} [Ring R] [CharZero R] {k : ℕ}
    (hk : 1 ≤ k) : (4 : R) ^ k - 1 ≠ 0 := by
  have hpos : (0 : ℤ) < (4 : ℤ) ^ k - 1 := by
    have hle : (4 : ℤ) ≤ (4 : ℤ) ^ k := by
      calc
        (4 : ℤ) = (4 : ℤ) ^ 1 := (pow_one 4).symm
        _ ≤ (4 : ℤ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  have hcast : (((4 : ℤ) ^ k - 1 : ℤ) : R) = (4 : R) ^ k - 1 := by
    rw [Int.cast_sub, Int.cast_pow, Int.cast_one]
    norm_num
  rw [← hcast]
  exact Int.cast_ne_zero.mpr (ne_of_gt hpos)

/-- For even `k ≥ 1` and any `n : ℕ`, `M_n^{(k)} = J_n^{(k)}`. -/
theorem higherOrderMersenne_eq_higherOrderJacobsthal_of_even {K : Type*} [Field K]
    [CharZero K] {k : ℕ} (hk : 1 ≤ k) (hke : Even k) (n : ℕ) :
    (higherOrderMersenne k n : K) = higherOrderJacobsthal K k n := by
  rw [higherOrderMersenne_binet hk n, higherOrderJacobsthal_apply, hke.neg_one_pow, one_pow]

/-- For even `n` and odd `k ≥ 1`,
`M_n^{(k)} = ((2^k + 1) / (2^k - 1)) * J_n^{(k)}`. -/
theorem higherOrderMersenne_eq_higherOrderJacobsthal_of_even_odd {K : Type*} [Field K]
    [CharZero K] {k n : ℕ} (hk : 1 ≤ k) (hne : Even n) (hko : Odd k) :
    (higherOrderMersenne k n : K) =
      (((2 : K) ^ k + 1) / ((2 : K) ^ k - 1)) * higherOrderJacobsthal K k n := by
  have hc1 : (2 : K) ^ k - 1 ≠ 0 := two_pow_sub_one_ne_zero hk
  have hc2 : (2 : K) ^ k + 1 ≠ 0 := by
    simpa [hko.neg_one_pow, sub_neg_eq_add] using two_pow_sub_neg_one_pow_ne_zero (R := K) hk
  rw [higherOrderMersenne_binet hk n, higherOrderJacobsthal_apply, hko.neg_one_pow,
    hne.neg_one_pow, sub_neg_eq_add]
  field_simp [hc1, hc2]

/-- For odd `n` and odd `k ≥ 1`, `M_n^{(k)} = j_n^{(k)}`. -/
theorem higherOrderMersenne_eq_higherOrderJacobsthalLucas_of_odd_odd {K : Type*} [Field K]
    [CharZero K] {k n : ℕ} (hk : 1 ≤ k) (hno : Odd n) (hko : Odd k) :
    (higherOrderMersenne k n : K) = higherOrderJacobsthalLucas K k n := by
  rw [higherOrderMersenne_binet hk n, higherOrderJacobsthalLucas_apply, hko.neg_one_pow,
    hno.neg_one_pow]
  ring

/-- Product factorization `M_n^{(2k)} = J_n^{(k)} * j_n^{(k)}` for all `k ≥ 1` and `n : ℕ`. -/
theorem higherOrderMersenne_two_mul_eq_jacobsthal_mul_lucas {K : Type*} [Field K]
    [CharZero K] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (higherOrderMersenne (2 * k) n : K) =
      higherOrderJacobsthal K k n * higherOrderJacobsthalLucas K k n := by
  have hc1 : (2 : K) ^ k - (-1 : K) ^ k ≠ 0 := two_pow_sub_neg_one_pow_ne_zero hk
  have hc2 : (2 : K) ^ k + (-1 : K) ^ k ≠ 0 := two_pow_add_neg_one_pow_ne_zero hk
  have hc2k : (2 : K) ^ (2 * k) - 1 ≠ 0 := two_pow_sub_one_ne_zero (by omega : 1 ≤ 2 * k)
  rw [higherOrderMersenne_binet (by omega : 1 ≤ 2 * k) n,
    higherOrderJacobsthal_apply, higherOrderJacobsthalLucas_apply]
  have h2k : (2 : K) ^ (2 * k) = ((2 : K) ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
  have h2kn : ((2 : K) ^ (2 * k)) ^ n = (((2 : K) ^ k) ^ n) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have hc2k' : ((2 : K) ^ k) ^ 2 - 1 ≠ 0 := by rw [← h2k]; exact hc2k
  have h1k : ((-1 : K) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have h1kn : (((-1 : K) ^ k) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm n 2, pow_mul, h1k, one_pow]
  rw [h2kn, h2k, div_mul_div_comm, div_eq_div_iff hc2k' (mul_ne_zero hc1 hc2)]
  have hsq1 : ((2 : K) ^ k - (-1 : K) ^ k) * ((2 : K) ^ k + (-1 : K) ^ k) =
      ((2 : K) ^ k) ^ 2 - 1 := by
    linear_combination -h1k
  have hsq2 : (((2 : K) ^ k) ^ n - ((-1 : K) ^ k) ^ n) *
      (((2 : K) ^ k) ^ n + ((-1 : K) ^ k) ^ n) = (((2 : K) ^ k) ^ n) ^ 2 - 1 := by
    linear_combination -h1kn
  rw [hsq1, hsq2, mul_comm]

/-- Piecewise relations of `M_n^{(k)}` with `J_n^{(k)}` and `j_n^{(k)}` by the parities of `n`
and `k`, together with `M_n^{(2k)} = J_n^{(k)} * j_n^{(k)}`. -/
theorem higherOrderMersenne_jacobsthal_relations {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (Even n → (higherOrderMersenne k n : K) =
      if Even k then higherOrderJacobsthal K k n
      else (((2 : K) ^ k + 1) / ((2 : K) ^ k - 1)) * higherOrderJacobsthal K k n) ∧
    (Odd n → (higherOrderMersenne k n : K) =
      if Even k then higherOrderJacobsthal K k n
      else higherOrderJacobsthalLucas K k n) ∧
    (higherOrderMersenne (2 * k) n : K) =
      higherOrderJacobsthal K k n * higherOrderJacobsthalLucas K k n := by
  refine ⟨fun hne ↦ ?_, fun hno ↦ ?_, higherOrderMersenne_two_mul_eq_jacobsthal_mul_lucas hk n⟩
  · by_cases hke : Even k
    · simp [hke, higherOrderMersenne_eq_higherOrderJacobsthal_of_even hk hke n]
    · have hko : Odd k := Nat.not_even_iff_odd.mp hke
      simp [hke, higherOrderMersenne_eq_higherOrderJacobsthal_of_even_odd hk hne hko]
  · by_cases hke : Even k
    · simp [hke, higherOrderMersenne_eq_higherOrderJacobsthal_of_even hk hke n]
    · have hko : Odd k := Nat.not_even_iff_odd.mp hke
      simp [hke, higherOrderMersenne_eq_higherOrderJacobsthalLucas_of_odd_odd hk hno hko]

/-- Square identity `(M_n^{(k)})^2 = (1 / (2^k - 1)) * (M_{2n}^{(k)} - 2 * M_n^{(k)})`
for `k ≥ 1` over any characteristic-zero field `K`. -/
theorem higherOrderMersenne_sq_eq {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    (higherOrderMersenne k n : K) ^ 2 =
      (1 / ((2 : K) ^ k - 1)) *
        ((higherOrderMersenne k (2 * n) : K) - 2 * (higherOrderMersenne k n : K)) := by
  have hc : (2 : K) ^ k - 1 ≠ 0 := two_pow_sub_one_ne_zero hk
  rw [higherOrderMersenne_binet hk n, higherOrderMersenne_binet hk (2 * n)]
  have hpow : ((2 : K) ^ k) ^ (2 * n) = (((2 : K) ^ k) ^ n) ^ 2 := by
    rw [mul_comm 2 n, pow_mul]
  field_simp [hc]
  rw [hpow]
  ring

/-- Sum `M_n^{(k)} + J_n^{(k)}` for even `n` and `k ≥ 1`. -/
theorem higherOrderMersenne_add_jacobsthal_of_even {K : Type*} [Field K] [CharZero K]
    {k n : ℕ} (hk : 1 ≤ k) (hne : Even n) :
    (higherOrderMersenne k n : K) + higherOrderJacobsthal K k n =
      if Even k then 2 * higherOrderJacobsthal K k n
      else ((2 : K) ^ (k + 1) / ((2 : K) ^ k - 1)) * higherOrderJacobsthal K k n := by
  by_cases hke : Even k
  · simp only [hke, ↓reduceIte]
    rw [higherOrderMersenne_eq_higherOrderJacobsthal_of_even hk hke n]
    ring
  · have hko : Odd k := Nat.not_even_iff_odd.mp hke
    have hc : (2 : K) ^ k - 1 ≠ 0 := two_pow_sub_one_ne_zero hk
    simp only [hke, ↓reduceIte]
    rw [higherOrderMersenne_eq_higherOrderJacobsthal_of_even_odd hk hne hko, pow_succ']
    field_simp [hc]
    ring

/-- Sum `M_n^{(k)} + J_n^{(k)}` for odd `n` and `k ≥ 1`. -/
theorem higherOrderMersenne_add_jacobsthal_of_odd {K : Type*} [Field K] [CharZero K]
    {k n : ℕ} (hk : 1 ≤ k) (hno : Odd n) :
    (higherOrderMersenne k n : K) + higherOrderJacobsthal K k n =
      if Even k then 2 * higherOrderJacobsthal K k n
      else 2 * ((((2 : K) ^ k) ^ (n + 1) - 1) / ((4 : K) ^ k - 1)) := by
  by_cases hke : Even k
  · simp only [hke, ↓reduceIte]
    rw [higherOrderMersenne_eq_higherOrderJacobsthal_of_even hk hke n]
    ring
  · have hko : Odd k := Nat.not_even_iff_odd.mp hke
    have hc1 : (2 : K) ^ k - 1 ≠ 0 := two_pow_sub_one_ne_zero hk
    have hc2 : (2 : K) ^ k + 1 ≠ 0 := by
      simpa [hko.neg_one_pow, sub_neg_eq_add] using two_pow_sub_neg_one_pow_ne_zero (R := K) hk
    have hc4 : (4 : K) ^ k - 1 ≠ 0 := two_pow_four_sub_one_ne_zero hk
    simp only [hke, ↓reduceIte]
    rw [higherOrderMersenne_binet hk n, higherOrderJacobsthal_apply, hko.neg_one_pow,
      hno.neg_one_pow, sub_neg_eq_add, sub_neg_eq_add]
    have h4k : (4 : K) ^ k = ((2 : K) ^ k) ^ 2 := by
      rw [show (4 : K) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]
    have hsucc : ((2 : K) ^ k) ^ (n + 1) = (2 : K) ^ k * ((2 : K) ^ k) ^ n := pow_succ' _ _
    field_simp [hc1, hc2, hc4]
    rw [h4k, hsucc]
    ring

/-- Product `M_n^{(k)} * J_n^{(k)}` for even `n` and `k ≥ 1`. -/
theorem higherOrderMersenne_mul_jacobsthal_of_even {K : Type*} [Field K] [CharZero K]
    {k n : ℕ} (hk : 1 ≤ k) (hne : Even n) :
    (higherOrderMersenne k n : K) * higherOrderJacobsthal K k n =
      if Even k then (higherOrderJacobsthal K k n) ^ 2
      else (((2 : K) ^ k + 1) / ((2 : K) ^ k - 1)) * (higherOrderJacobsthal K k n) ^ 2 := by
  by_cases hke : Even k
  · simp only [hke, ↓reduceIte]
    rw [higherOrderMersenne_eq_higherOrderJacobsthal_of_even hk hke n, sq]
  · have hko : Odd k := Nat.not_even_iff_odd.mp hke
    simp only [hke, ↓reduceIte]
    rw [higherOrderMersenne_eq_higherOrderJacobsthal_of_even_odd hk hne hko]
    ring

/-- Product `M_n^{(k)} * J_n^{(k)}` for odd `n` and `k ≥ 1`. -/
theorem higherOrderMersenne_mul_jacobsthal_of_odd {K : Type*} [Field K] [CharZero K]
    {k n : ℕ} (hk : 1 ≤ k) (hno : Odd n) :
    (higherOrderMersenne k n : K) * higherOrderJacobsthal K k n =
      if Even k then (higherOrderJacobsthal K k n) ^ 2
      else (higherOrderMersenne (2 * k) n : K) := by
  by_cases hke : Even k
  · simp only [hke, ↓reduceIte]
    rw [higherOrderMersenne_eq_higherOrderJacobsthal_of_even hk hke n, sq]
  · have hko : Odd k := Nat.not_even_iff_odd.mp hke
    simp only [hke, ↓reduceIte]
    rw [higherOrderMersenne_eq_higherOrderJacobsthalLucas_of_odd_odd hk hno hko,
      mul_comm, higherOrderMersenne_two_mul_eq_jacobsthal_mul_lucas hk n]

end JacobsthalRelations

end Papers.arxiv_2307_08073
