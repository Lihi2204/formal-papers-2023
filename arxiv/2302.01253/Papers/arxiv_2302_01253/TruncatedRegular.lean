module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca,
   "$6$-regular partitions: new combinatorial properties, congruences, and linear inequalities",
   arXiv:2302.01253 (v1), https://arxiv.org/abs/2302.01253. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01253.Q2Recurrences
public import Papers.arxiv_2302_01253.TruncatedCombinatorics

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncated Partition Identities and Linear Inequalities for $6$-Regular Partitions

This module formalizes, in Lean with standard axioms, the truncated pentagonal identities for the
$6$-regular partition function $b_6(n)$ (Theorems 5 and 5a), the nonnegativity and strict positivity
corollaries for $M_k(j)$ and the truncated $6$-regular linear inequalities, and the double
inequality `\eqref{C8_1_2}` (in both $p(n)$ and $\mathrm{mex}_{2,2}$ forms) in Cristina Ballantine
and Mircea Merca, "$6$-regular partitions: new combinatorial properties, congruences, and linear
inequalities" (`arXiv:2302.01253v1`).

## Main declarations

- **Truncated generating-series identities**: `thm5_series`, `thm5a_series`.
- **Theorems 5 and 5a**: `thm5_truncated_b6_eq_sum_Icc`, `thm5_truncated_b6_eq_sum_Iic`,
  `thm5a_truncated_b6_eq_sum_Icc`, `thm5a_truncated_b6_eq_sum_Iic`.
- **Witness for strict positivity of $M_k$**: `mCount_strict_pos_witness`.
- **Section 8 corollary and double inequality `\eqref{C8_1_2}`**: `thm5_cor_nonneg`,
  `thm5_cor_pos_of_le`, `c8_double_ineq_pInt`, `c8_double_ineq_mexEven`.
- **Concrete non-vacuity checks and erratum witness**: `truncated_regular_concrete_witnesses`,
  `thm5a_proof_display_counterexample`.

## Source correspondence

Source file: `main.tex` (`arXiv:2302.01253v1`):

- Lines 383–389 (`\ref{Th:5}`), 714–730 (Section 4): `thm5_series`,
  `thm5_truncated_b6_eq_sum_Icc`, `thm5_truncated_b6_eq_sum_Iic`.
- Lines 391–397 (`\ref{Th:5a}`), 732–755 (Section 4): `thm5a_series`,
  `thm5a_truncated_b6_eq_sum_Icc`, `thm5a_truncated_b6_eq_sum_Iic`,
  `thm5a_proof_display_counterexample`.
- Lines 891–900 (Section 8 corollary): `mCount_strict_pos_witness`, `thm5_cor_nonneg`,
  `thm5_cor_pos_of_le`.
- Lines 902–906 (`\eqref{C8_1_2}`): `c8_double_ineq_pInt`, `c8_double_ineq_mexEven`.

## Formalization notes

In `main.tex` lines 750–753, the intermediate expanded display in the proof of Theorem
`\ref{Th:5a}` omits the constant ($n = 0$) terms of $p(n)$ and $b_6(n)$ and writes $q^{n(3n-1)/2}$
instead of $q^{3n(3n-1)}$ (`thm5a_proof_display_counterexample`); Theorem `\ref{Th:5a}` itself
(lines 391–397), Theorem `\ref{Th:5}` (lines 383–389), the Section 8 corollary (lines 893–900),
and `\eqref{C8_1_2}` (lines 904–906) hold as stated.
-/

public section

namespace Papers.arxiv_2302_01253

open scoped Finset PowerSeries

/-! ### 1. Arithmetic and Power-Series Coefficient Helpers -/

section Helpers

private lemma three_mul_sub_one_eq_six_mul_pentagonal (j : ℤ) :
    3 * j * (3 * j - 1) = 6 * (pentagonal j : ℤ) := by
  have hp := two_mul_natCast_pentagonal j
  linarith

private lemma two_mul_half_k_three_k_add_one (k : ℕ) :
    2 * (k * (3 * k + 1) / 2) = k * (3 * k + 1) := by
  refine Nat.mul_div_cancel' (even_iff_two_dvd.mp ?_)
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨r * (3 * (r + r) + 1), by ring⟩
  · exact ⟨(2 * r + 1) * (3 * r + 2), by ring⟩

private lemma six_mul_half_k_three_k_add_one (k : ℕ) :
    6 * (k * (3 * k + 1) / 2) = 3 * k * (3 * k + 1) := by
  have h := two_mul_half_k_three_k_add_one k
  linarith

private lemma sum_Icc_one_pred (k : ℕ) : ∑ i ∈ Finset.Icc 1 (k - 1), i = k * (k - 1) / 2 := by
  rw [← Nat.choose_two_right, Nat.choose_two_right]
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel]
    have hsum := Finset.sum_range_id (k + 1)
    have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), zero_add, Nat.add_sub_cancel] at hsum
    rw [hsum, mul_comm]

private lemma neg_one_pow_zsmul {R : Type*} [CommRing R] (a : ℕ) (f : R⟦X⟧) :
    (-1 : R) ^ a • f = ((-1 : ℤ) ^ a) • f := by
  rw [zsmul_eq_mul, Algebra.smul_def, PowerSeries.algebraMap_eq,
    PowerSeries.C_eq_algebraMap, map_pow, map_neg, map_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one]

private lemma bRegularSeries_six_mul_expand_six_partitionSeries (R : Type*) [CommRing R] :
    bRegularSeries R 6 *
        PowerSeries.expand 6 (NeZero.ne 6) (Nat.Partition.partitionSeries R) =
      Nat.Partition.partitionSeries R := by
  calc
    bRegularSeries R 6 * PowerSeries.expand 6 (NeZero.ne 6) (Nat.Partition.partitionSeries R)
      = (PowerSeries.expand 6 (NeZero.ne 6) (PowerSeries.pentagonalSeries R) *
          Nat.Partition.partitionSeries R) *
          PowerSeries.expand 6 (NeZero.ne 6) (Nat.Partition.partitionSeries R) := by
          rw [bRegularSeries_six_eq_expand_mul_partitionSeries]
    _ = PowerSeries.expand 6 (NeZero.ne 6)
          (PowerSeries.pentagonalSeries R * Nat.Partition.partitionSeries R) *
          Nat.Partition.partitionSeries R := by rw [map_mul]; ring
    _ = PowerSeries.expand 6 (NeZero.ne 6) 1 * Nat.Partition.partitionSeries R := by
          rw [Nat.Partition.pentagonalSeries_mul_partitionSeries]
    _ = Nat.Partition.partitionSeries R := by rw [map_one, one_mul]

private lemma coeff_mul_expand_eq_sum_range {R : Type*} [CommRing R] (f g : R⟦X⟧)
    {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    (f * PowerSeries.expand m hm g).coeff n =
      ∑ j ∈ Finset.range (n / m + 1), f.coeff (n - m * j) * g.coeff j := by
  rw [PowerSeries.coeff_mul]
  symm
  refine Finset.sum_of_injOn (fun j ↦ (n - m * j, m * j)) ?_ ?_ ?_ ?_
  · intro j₁ hj₁ j₂ hj₂ h
    have hm_eq : m * j₁ = m * j₂ := congrArg Prod.snd h
    exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hm) hm_eq
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_range] at hj
    have hle : m * j ≤ n := (Nat.mul_le_mul_left m (Nat.lt_succ_iff.mp hj)).trans
      (Nat.mul_div_le n m)
    rw [Finset.mem_coe, Finset.mem_antidiagonal]
    exact Nat.sub_add_cancel hle
  · intro ab hab hnot
    rw [Finset.mem_antidiagonal] at hab
    by_cases hd : m ∣ ab.2
    · obtain ⟨j, hj⟩ := hd
      exfalso; apply hnot
      have hj_le : j ≤ n / m := by
        rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm), mul_comm]; omega
      refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), ?_⟩
      exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    · rw [PowerSeries.coeff_expand_of_not_dvd m hm g hd, mul_zero]
  · intro j _
    rw [PowerSeries.coeff_expand_mul]

private lemma finset_range_succ_eq_Iic (m : ℕ) : Finset.range (m + 1) = Finset.Iic m := by
  ext j; simp only [Finset.mem_range, Finset.mem_Iic]; omega

end Helpers

/-! ### 2. Generating-Series Identities and Theorems 5 and 5a -/

section TheoremsFiveAndFiveA

/-- Generating-series identity for Theorem 5 (`1 ≤ k`):
$(-1)^k \left(\sum_{n \ge 0} b_6(n) X^n - \left(\sum_{n \ge 0} p(n) X^n\right)
\sum_{j = -(k - 1)}^k (-1)^j X^{3j(3j - 1)}\right) =
\left(\sum_{n \ge 0} b_6(n) X^n\right) \left(\sum_{n \ge 0} M_k(n) X^{6n}\right)$. -/
theorem thm5_series (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (-1 : R) ^ k •
        (bRegularSeries R 6 -
          Nat.Partition.partitionSeries R *
            PowerSeries.expand 6 (NeZero.ne 6) (truncAMSeries R k)) =
      bRegularSeries R 6 * PowerSeries.expand 6 (NeZero.ne 6) (mkSeries R k) := by
  have hbase := congrArg (PowerSeries.expand 6 (NeZero.ne 6))
    (partitionSeries_mul_truncAMSeries_sub_one R hk)
  rw [neg_one_pow_zsmul, map_zsmul, map_sub, map_mul, map_one, ← neg_one_pow_zsmul] at hbase
  have hmul := congrArg (bRegularSeries R 6 * ·) hbase
  rw [mul_smul_comm, mul_sub, mul_one, ← mul_assoc,
    bRegularSeries_six_mul_expand_six_partitionSeries] at hmul
  have hpow : (-1 : R) ^ k = -((-1 : R) ^ (k - 1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, pow_succ', neg_one_mul]
  calc
    (-1 : R) ^ k •
        (bRegularSeries R 6 -
          Nat.Partition.partitionSeries R *
            PowerSeries.expand 6 (NeZero.ne 6) (truncAMSeries R k))
      = (-1 : R) ^ (k - 1) •
          (Nat.Partition.partitionSeries R *
              PowerSeries.expand 6 (NeZero.ne 6) (truncAMSeries R k) -
            bRegularSeries R 6) := by
          rw [hpow, neg_smul, ← smul_neg, neg_sub]
    _ = bRegularSeries R 6 * PowerSeries.expand 6 (NeZero.ne 6) (mkSeries R k) := hmul

/-- **Theorem 5** (`main.tex:383-389`): for all $n \ge 0$ and $k \ge 1$,
$(-1)^k \left(b_6(n) - \sum_{j = -(k - 1)}^k (-1)^j p(n - 3j(3j - 1))\right) =
\sum_{j = 0}^{\lfloor n / 6 \rfloor} b_6(n - 6j) M_k(j)$
(expressed over `Finset.range (n / 6 + 1)`). -/
theorem thm5_truncated_b6_eq_sum_Icc (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (-1 : ℤ) ^ k *
        ((b6 n : ℤ) -
          ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) (k : ℤ),
            j.negOnePow * (pInt ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ)) =
      ∑ j ∈ Finset.range (n / 6 + 1), (b6 (n - 6 * j) : ℤ) * (mCount k j : ℤ) := by
  have h := congrArg (PowerSeries.coeff n) (thm5_series ℤ hk)
  rw [map_smul, smul_eq_mul, map_sub, coeff_bRegularSeries, ← b6_def,
    coeff_mul_expand_truncAMSeries ℤ (Nat.Partition.partitionSeries ℤ) (NeZero.ne 6) k n,
    coeff_mul_expand_eq_sum_range (bRegularSeries ℤ 6) (mkSeries ℤ k) (NeZero.ne 6) n] at h
  simp only [Int.cast_id, Nat.cast_ofNat] at h
  have hp_fun : (fun r : ℕ ↦ (Nat.Partition.partitionSeries ℤ).coeff r) =
      fun r : ℕ ↦ (partitionCount r : ℤ) := funext fun r ↦ coeff_partitionSeries_eq ℤ r
  have hsum_lhs :
      ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) (k : ℤ),
          j.negOnePow *
            Int.extendZero (fun r ↦ (Nat.Partition.partitionSeries ℤ).coeff r)
              ((n : ℤ) - (6 : ℤ) * (pentagonal j : ℤ)) =
        ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) (k : ℤ),
          j.negOnePow * (pInt ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hp_fun, ← Int.natCast_extendZero partitionCount, pInt_def,
      three_mul_sub_one_eq_six_mul_pentagonal]
  have hsum_rhs :
      ∑ j ∈ Finset.range (n / 6 + 1),
          (bRegularSeries ℤ 6).coeff (n - 6 * j) * (mkSeries ℤ k).coeff j =
        ∑ j ∈ Finset.range (n / 6 + 1), (b6 (n - 6 * j) : ℤ) * (mCount k j : ℤ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_bRegularSeries, ← b6_def, coeff_mkSeries]
  rw [hsum_lhs, hsum_rhs] at h
  exact h

/-- `Finset.Iic (n / 6)` formulation of **Theorem 5**. -/
theorem thm5_truncated_b6_eq_sum_Iic (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (-1 : ℤ) ^ k *
        ((b6 n : ℤ) -
          ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) (k : ℤ),
            j.negOnePow * (pInt ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ)) =
      ∑ j ∈ Finset.Iic (n / 6), (b6 (n - 6 * j) : ℤ) * (mCount k j : ℤ) := by
  rw [← finset_range_succ_eq_Iic]
  exact thm5_truncated_b6_eq_sum_Icc n hk

/-- Generating-series identity for Theorem 5a (`1 ≤ k`):
$(-1)^{k - 1} \left(\sum_{n \ge 0} b_6(n) X^n - \left(\sum_{n \ge 0} p(n) X^n\right)
\sum_{j = -k}^k (-1)^j X^{3j(3j - 1)}\right) =
\left(\sum_{n \ge 0} b_6(n) X^n\right) \left(\sum_{n \ge 0} \widetilde{P}_k(n) X^{6n}\right)$. -/
theorem thm5a_series (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (-1 : R) ^ (k - 1) •
        (bRegularSeries R 6 -
          Nat.Partition.partitionSeries R *
            PowerSeries.expand 6 (NeZero.ne 6) (truncXZSeries R k)) =
      bRegularSeries R 6 * PowerSeries.expand 6 (NeZero.ne 6) (pTildeSeries R k) := by
  have hbase := congrArg (PowerSeries.expand 6 (NeZero.ne 6))
    (partitionSeries_mul_truncXZSeries_sub_one R k)
  rw [neg_one_pow_zsmul, map_zsmul, map_sub, map_mul, map_one, ← neg_one_pow_zsmul] at hbase
  have hmul := congrArg (bRegularSeries R 6 * ·) hbase
  rw [mul_smul_comm, mul_sub, mul_one, ← mul_assoc,
    bRegularSeries_six_mul_expand_six_partitionSeries] at hmul
  have hpow : (-1 : R) ^ (k - 1) = -((-1 : R) ^ k) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, pow_succ', neg_one_mul, neg_neg]
  calc
    (-1 : R) ^ (k - 1) •
        (bRegularSeries R 6 -
          Nat.Partition.partitionSeries R *
            PowerSeries.expand 6 (NeZero.ne 6) (truncXZSeries R k))
      = (-1 : R) ^ k •
          (Nat.Partition.partitionSeries R *
              PowerSeries.expand 6 (NeZero.ne 6) (truncXZSeries R k) -
            bRegularSeries R 6) := by
          rw [hpow, neg_smul, ← smul_neg, neg_sub]
    _ = bRegularSeries R 6 * PowerSeries.expand 6 (NeZero.ne 6) (pTildeSeries R k) := hmul

/-- **Theorem 5a** (`main.tex:391-397`): for all $n \ge 0$ and $k \ge 1$,
$(-1)^{k - 1} \left(b_6(n) - \sum_{j = -k}^k (-1)^j p(n - 3j(3j - 1))\right) =
\sum_{j = 0}^{\lfloor n / 6 \rfloor} b_6(n - 6j) \widetilde{P}_k(j)$
(expressed over `Finset.range (n / 6 + 1)`). -/
theorem thm5a_truncated_b6_eq_sum_Icc (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (-1 : ℤ) ^ (k - 1) *
        ((b6 n : ℤ) -
          ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
            j.negOnePow * (pInt ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ)) =
      ∑ j ∈ Finset.range (n / 6 + 1), (b6 (n - 6 * j) : ℤ) * (pTildeCount k j : ℤ) := by
  have h := congrArg (PowerSeries.coeff n) (thm5a_series ℤ hk)
  rw [map_smul, smul_eq_mul, map_sub, coeff_bRegularSeries, ← b6_def,
    coeff_mul_expand_truncXZSeries ℤ (Nat.Partition.partitionSeries ℤ) (NeZero.ne 6) k n,
    coeff_mul_expand_eq_sum_range (bRegularSeries ℤ 6) (pTildeSeries ℤ k) (NeZero.ne 6) n] at h
  simp only [Int.cast_id, Nat.cast_ofNat] at h
  have hp_fun : (fun r : ℕ ↦ (Nat.Partition.partitionSeries ℤ).coeff r) =
      fun r : ℕ ↦ (partitionCount r : ℤ) := funext fun r ↦ coeff_partitionSeries_eq ℤ r
  have hsum_lhs :
      ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
          j.negOnePow *
            Int.extendZero (fun r ↦ (Nat.Partition.partitionSeries ℤ).coeff r)
              ((n : ℤ) - (6 : ℤ) * (pentagonal j : ℤ)) =
        ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
          j.negOnePow * (pInt ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hp_fun, ← Int.natCast_extendZero partitionCount, pInt_def,
      three_mul_sub_one_eq_six_mul_pentagonal]
  have hsum_rhs :
      ∑ j ∈ Finset.range (n / 6 + 1),
          (bRegularSeries ℤ 6).coeff (n - 6 * j) * (pTildeSeries ℤ k).coeff j =
        ∑ j ∈ Finset.range (n / 6 + 1), (b6 (n - 6 * j) : ℤ) * (pTildeCount k j : ℤ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_bRegularSeries, ← b6_def, coeff_pTildeSeries]
  rw [hsum_lhs, hsum_rhs] at h
  exact h

/-- `Finset.Iic (n / 6)` formulation of **Theorem 5a**. -/
theorem thm5a_truncated_b6_eq_sum_Iic (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (-1 : ℤ) ^ (k - 1) *
        ((b6 n : ℤ) -
          ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
            j.negOnePow * (pInt ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ)) =
      ∑ j ∈ Finset.Iic (n / 6), (b6 (n - 6 * j) : ℤ) * (pTildeCount k j : ℤ) := by
  rw [← finset_range_succ_eq_Iic]
  exact thm5a_truncated_b6_eq_sum_Icc n hk

end TheoremsFiveAndFiveA

/-! ### 3. Section 8 Corollary and Double Inequality `\eqref{C8_1_2}` -/

section SectionEightCorollary

/-- Explicit witness partition $(1, 2, \dots, k - 1, (k + 1)^k)$ in `mkPartitions k (k*(3*k+1)/2)`,
proving $1 \le M_k(k(3k + 1)/2)$ for all $k \ge 1$. -/
theorem mCount_strict_pos_witness {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ mCount k (k * (3 * k + 1) / 2) := by
  let parts : Multiset ℕ := (Finset.Icc 1 (k - 1)).val + Multiset.replicate k (k + 1)
  have hIcc_sum : ((Finset.Icc 1 (k - 1)).val : Multiset ℕ).sum = k * (k - 1) / 2 := by
    rw [← Multiset.map_id (Finset.Icc 1 (k - 1)).val]
    exact sum_Icc_one_pred k
  have hsum : parts.sum = k * (3 * k + 1) / 2 := by
    dsimp [parts]
    rw [Multiset.sum_add, hIcc_sum, Multiset.sum_replicate, smul_eq_mul]
    have h1 := two_mul_half_k_three_k_add_one k
    have h2 : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel] at h1 h2 ⊢
    nlinarith
  let p : Nat.Partition (k * (3 * k + 1) / 2) :=
    Nat.Partition.ofSums (k * (3 * k + 1) / 2) parts hsum
  have hp_parts : p.parts = parts := by
    simp only [p, Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
    intro x hx
    simp only [parts, Multiset.mem_add, Multiset.mem_replicate] at hx
    rcases hx with hx | ⟨_, rfl⟩
    · exact Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp (Finset.mem_val.mp hx)).1
    · exact Nat.succ_ne_zero k
  have hflt_lt : p.parts.filter (· < k) = (Finset.Icc 1 (k - 1)).val := by
    rw [hp_parts]
    dsimp [parts]
    have h0 : (Multiset.replicate k (k + 1)).filter (· < k) = 0 :=
      Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
        obtain ⟨hx1, hx2⟩ := Multiset.mem_filter.mp hx
        rw [Multiset.eq_of_mem_replicate hx1] at hx2
        omega
    rw [Multiset.filter_add, h0, add_zero, Multiset.filter_eq_self]
    intro x hx
    have := (Finset.mem_Icc.mp (Finset.mem_val.mp hx)).2
    omega
  have hflt_gt : p.parts.filter (k < ·) = Multiset.replicate k (k + 1) := by
    rw [hp_parts]
    dsimp [parts]
    have h0 : (Finset.Icc 1 (k - 1)).val.filter (k < ·) = 0 :=
      Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
        obtain ⟨hx1, hx2⟩ := Multiset.mem_filter.mp hx
        have := (Finset.mem_Icc.mp (Finset.mem_val.mp hx1)).2
        omega
    rw [Multiset.filter_add, h0, zero_add, Multiset.filter_eq_self]
    intro x hx
    rw [Multiset.eq_of_mem_replicate hx]
    omega
  have hmem : p ∈ mkPartitions k (k * (3 * k + 1) / 2) := by
    rw [mem_mkPartitions]
    refine ⟨fun m hm1 hmk ↦ ?_, fun hkmem ↦ ?_, ?_⟩
    · rw [hp_parts]
      exact Multiset.mem_add.mpr (Or.inl (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)))
    · rw [hp_parts] at hkmem
      simp only [parts, Multiset.mem_add, Multiset.mem_replicate] at hkmem
      rcases hkmem with hkmem | ⟨_, hkeq⟩
      · have := (Finset.mem_Icc.mp (Finset.mem_val.mp hkmem)).2
        omega
      · omega
    · rw [hflt_lt, hflt_gt, Multiset.card_replicate]
      change (Finset.Icc 1 (k - 1)).card < k
      rw [Nat.card_Icc]
      omega
  rw [mCount_def, Finset.one_le_card]
  exact ⟨p, hmem⟩

/-- **Section 8 Corollary (weak inequality)** (`main.tex:893-900`): for all $n \ge 0$ and $k \ge 1$,
$0 \le (-1)^k \left(b_6(n) - \sum_{j = -(k - 1)}^k (-1)^j p(n - 3j(3j - 1))\right)$. -/
theorem thm5_cor_nonneg (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤
      (-1 : ℤ) ^ k *
        ((b6 n : ℤ) -
          ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) (k : ℤ),
            j.negOnePow * (pInt ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ)) := by
  rw [thm5_truncated_b6_eq_sum_Icc n hk]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **Section 8 Corollary (strict inequality)** (`main.tex:893-900`): whenever $k \ge 1$ and
$n \ge 3k(3k + 1)$, the inequality in `thm5_cor_nonneg` is strict. -/
theorem thm5_cor_pos_of_le {n k : ℕ} (hk : 1 ≤ k) (hn : 3 * k * (3 * k + 1) ≤ n) :
    0 <
      (-1 : ℤ) ^ k *
        ((b6 n : ℤ) -
          ∑ j ∈ Finset.Icc (-((k : ℤ) - 1)) (k : ℤ),
            j.negOnePow * (pInt ((n : ℤ) - 3 * j * (3 * j - 1)) : ℤ)) := by
  rw [thm5_truncated_b6_eq_sum_Icc n hk]
  let j0 : ℕ := k * (3 * k + 1) / 2
  have hj0_mul : 6 * j0 = 3 * k * (3 * k + 1) := six_mul_half_k_three_k_add_one k
  have hj0_mem : j0 ∈ Finset.range (n / 6 + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by decide)]
    omega
  have hsingle := Finset.single_le_sum (s := Finset.range (n / 6 + 1))
    (f := fun j : ℕ ↦ (b6 (n - 6 * j) : ℤ) * (mCount k j : ℤ))
    (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hj0_mem
  have hb : (1 : ℤ) ≤ (b6 (n - 6 * j0) : ℤ) := by exact_mod_cast b6_pos (n - 6 * j0)
  have hm : (1 : ℤ) ≤ (mCount k j0 : ℤ) := by exact_mod_cast mCount_strict_pos_witness hk
  nlinarith

/-- Double inequality `\eqref{C8_1_2}` (`main.tex:904`) from the $k = 1$ and $k = 2$ cases of the
Section 8 corollary:
$p(n) - p(n - 6) - p(n - 12) + p(n - 30) \le b_6(n) \le p(n) - p(n - 6)$. -/
theorem c8_double_ineq_pInt (n : ℕ) :
    (pInt n : ℤ) - (pInt ((n : ℤ) - 6) : ℤ) - (pInt ((n : ℤ) - 12) : ℤ) +
        (pInt ((n : ℤ) - 30) : ℤ) ≤
      (b6 n : ℤ) ∧
      (b6 n : ℤ) ≤ (pInt n : ℤ) - (pInt ((n : ℤ) - 6) : ℤ) := by
  have h1 := thm5_cor_nonneg n (k := 1) (by decide)
  have h2 := thm5_cor_nonneg n (k := 2) (by decide)
  have hIcc1 : Finset.Icc (-(((1 : ℕ) : ℤ) - 1)) ((1 : ℕ) : ℤ) = {0, 1} := by decide
  have hIcc2 : Finset.Icc (-(((2 : ℕ) : ℤ) - 1)) ((2 : ℕ) : ℤ) = {-1, 0, 1, 2} := by decide
  rw [hIcc1, Finset.sum_pair (by decide)] at h1
  rw [hIcc2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h2
  have hn1 : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide
  have h0 : ((0 : ℤ).negOnePow : ℤ) = 1 := by decide
  have h1p : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
  have h2p : ((2 : ℤ).negOnePow : ℤ) = 1 := by decide
  simp only [pow_one, h0, h1p, hn1, h2p] at h1 h2
  have hz0 : (n : ℤ) - 3 * 0 * (3 * 0 - 1) = (n : ℤ) := by ring
  have hz1 : (n : ℤ) - 3 * 1 * (3 * 1 - 1) = (n : ℤ) - 6 := by ring
  have hzn1 : (n : ℤ) - 3 * (-1) * (3 * (-1) - 1) = (n : ℤ) - 12 := by ring
  have hz2 : (n : ℤ) - 3 * 2 * (3 * 2 - 1) = (n : ℤ) - 30 := by ring
  rw [hz0, hz1, pInt_natCast] at h1
  rw [hzn1, hz0, hz1, hz2, pInt_natCast] at h2
  rw [pInt_natCast]
  exact ⟨by linarith, by linarith⟩

/-- Even minimal excludant ($\mathrm{mex}_{2,2}$) form of `\eqref{C8_1_2}` (`main.tex:906`):
$pm_2(n) + pm_4(n) - pm_8(n) - pm_{10}(n) \le b_6(n) \le pm_2(n) + pm_4(n)$. -/
theorem c8_double_ineq_mexEven (n : ℕ) :
    (pmEven 1 n : ℤ) + (pmEven 2 n : ℤ) - (pmEven 4 n : ℤ) - (pmEven 5 n : ℤ) ≤
      (b6 n : ℤ) ∧
      (b6 n : ℤ) ≤ (pmEven 1 n : ℤ) + (pmEven 2 n : ℤ) := by
  obtain ⟨hlo, hhi⟩ := c8_double_ineq_pInt n
  rw [pInt_natCast] at hlo hhi
  have h1 := pmEven_succ_eq_pInt_sub 0 n
  have h2 := pmEven_succ_eq_pInt_sub 1 n
  have h4 := pmEven_succ_eq_pInt_sub 3 n
  have h5 := pmEven_succ_eq_pInt_sub 4 n
  simp only [Nat.cast_zero, zero_add, zero_mul, sub_zero, pInt_natCast, Nat.cast_one,
    Nat.cast_ofNat] at h1 h2 h4 h5
  norm_num at h1 h2 h4 h5
  exact ⟨by linarith, by linarith⟩

end SectionEightCorollary

/-! ### 4. Concrete Non-Vacuity Checks -/

section ConcreteWitnesses

/-- Concrete non-vacuity checks for Theorem 5, Theorem 5a, the Section 8 corollary, and
`\eqref{C8_1_2}` at $n = 5, 6, 12, 30$:
- $n = 5$: $b_6(5) = p(5)$ gives equality in both bounds of `c8_double_ineq_pInt 5`;
- $n = 6$: $b_6(6) = p(6) - p(0)$ gives equality on the $k = 1$ upper bound;
- $n = 12$: $k = 1$ achieves strict positivity ($12 = 3 \cdot 1 \cdot (3 \cdot 1 + 1)$) while the
  $k = 2$ difference vanishes ($b_6(12) = p(12) - p(6) - p(0)$);
- $n = 30$: $k = 1$ achieves strict positivity and the $k = 2$ difference vanishes
  ($b_6(30) = p(30) - p(24) - p(18) + p(0)$). -/
theorem truncated_regular_concrete_witnesses :
    ((b6 5 : ℤ) = (partitionCount 5 : ℤ)) ∧
      ((b6 6 : ℤ) = (partitionCount 6 : ℤ) - (partitionCount 0 : ℤ)) ∧
      ((b6 12 : ℤ) = (partitionCount 12 : ℤ) - (partitionCount 6 : ℤ) - (partitionCount 0 : ℤ)) ∧
      ((b6 30 : ℤ) =
        (partitionCount 30 : ℤ) - (partitionCount 24 : ℤ) - (partitionCount 18 : ℤ) +
          (partitionCount 0 : ℤ)) ∧
      (0 <
        (-1 : ℤ) ^ 1 *
          ((b6 12 : ℤ) -
            ∑ j ∈ Finset.Icc (-(((1 : ℕ) : ℤ) - 1)) (1 : ℤ),
              j.negOnePow * (pInt (12 - 3 * j * (3 * j - 1)) : ℤ))) ∧
      (0 <
        (-1 : ℤ) ^ 1 *
          ((b6 30 : ℤ) -
            ∑ j ∈ Finset.Icc (-(((1 : ℕ) : ℤ) - 1)) (1 : ℤ),
              j.negOnePow * (pInt (30 - 3 * j * (3 * j - 1)) : ℤ))) := by
  have hb5 : (b6 5 : ℤ) = (partitionCount 5 : ℤ) := by
    change (Nat.Partition.regularCount 6 5 : ℤ) = (partitionCount 5 : ℤ)
    rw [Nat.Partition.regularCount_eq_card_partition_of_lt (by decide), partitionCount_def]
  have hn1 : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide
  have h0 : ((0 : ℤ).negOnePow : ℤ) = 1 := by decide
  have h1 : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
  have h2 : ((2 : ℤ).negOnePow : ℤ) = 1 := by decide
  have hb6 : (b6 6 : ℤ) = (partitionCount 6 : ℤ) - (partitionCount 0 : ℤ) := by
    have h := b6_eq_sum_Icc_pInt_mul 6
    simp only [Nat.cast_ofNat] at h
    have hsub : ({0, 1} : Finset ℤ) ⊆ Finset.Icc (-6 : ℤ) 6 := by decide
    have hzero : ∀ j ∈ Finset.Icc (-6 : ℤ) 6, j ∉ ({0, 1} : Finset ℤ) →
        j.negOnePow * (pInt (6 - 3 * j * (3 * j - 1)) : ℤ) = 0 := by
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hge : 12 ≤ 3 * j * (3 * j - 1) := by
        rcases le_or_gt j (-1) with _ | _
        · nlinarith
        · have : 2 ≤ j := by omega
          nlinarith
      rw [pInt_of_neg (by omega), Nat.cast_zero, mul_zero]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_pair (by decide)] at h
    rw [h0, h1, show (6 : ℤ) - 3 * 0 * (3 * 0 - 1) = ((6 : ℕ) : ℤ) by decide,
      show (6 : ℤ) - 3 * 1 * (3 * 1 - 1) = 0 by decide, pInt_natCast, pInt_zero] at h
    rw [partitionCount_zero]
    linarith
  have hb12 :
      (b6 12 : ℤ) = (partitionCount 12 : ℤ) - (partitionCount 6 : ℤ) - (partitionCount 0 : ℤ) := by
    have h := b6_eq_sum_Icc_pInt_mul 12
    simp only [Nat.cast_ofNat] at h
    have hsub : ({-1, 0, 1} : Finset ℤ) ⊆ Finset.Icc (-12 : ℤ) 12 := by decide
    have hzero : ∀ j ∈ Finset.Icc (-12 : ℤ) 12, j ∉ ({-1, 0, 1} : Finset ℤ) →
        j.negOnePow * (pInt (12 - 3 * j * (3 * j - 1)) : ℤ) = 0 := by
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hge : 30 ≤ 3 * j * (3 * j - 1) := by
        rcases le_or_gt j (-2) with _ | _
        · nlinarith
        · have : 2 ≤ j := by omega
          nlinarith
      rw [pInt_of_neg (by omega), Nat.cast_zero, mul_zero]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at h
    rw [hn1, h0, h1, show (12 : ℤ) - 3 * (-1) * (3 * (-1) - 1) = 0 by decide,
      show (12 : ℤ) - 3 * 0 * (3 * 0 - 1) = ((12 : ℕ) : ℤ) by decide,
      show (12 : ℤ) - 3 * 1 * (3 * 1 - 1) = ((6 : ℕ) : ℤ) by decide,
      pInt_zero, pInt_natCast, pInt_natCast] at h
    rw [partitionCount_zero]
    linarith
  have hb30 :
      (b6 30 : ℤ) =
        (partitionCount 30 : ℤ) - (partitionCount 24 : ℤ) - (partitionCount 18 : ℤ) +
          (partitionCount 0 : ℤ) := by
    have h := b6_eq_sum_Icc_pInt_mul 30
    simp only [Nat.cast_ofNat] at h
    have hsub : ({-1, 0, 1, 2} : Finset ℤ) ⊆ Finset.Icc (-30 : ℤ) 30 := by decide
    have hzero : ∀ j ∈ Finset.Icc (-30 : ℤ) 30, j ∉ ({-1, 0, 1, 2} : Finset ℤ) →
        j.negOnePow * (pInt (30 - 3 * j * (3 * j - 1)) : ℤ) = 0 := by
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hge : 42 ≤ 3 * j * (3 * j - 1) := by
        rcases le_or_gt j (-2) with _ | _
        · nlinarith
        · have : 3 ≤ j := by omega
          nlinarith
      rw [pInt_of_neg (by omega), Nat.cast_zero, mul_zero]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
    rw [hn1, h0, h1, h2, show (30 : ℤ) - 3 * (-1) * (3 * (-1) - 1) = ((18 : ℕ) : ℤ) by decide,
      show (30 : ℤ) - 3 * 0 * (3 * 0 - 1) = ((30 : ℕ) : ℤ) by decide,
      show (30 : ℤ) - 3 * 1 * (3 * 1 - 1) = ((24 : ℕ) : ℤ) by decide,
      show (30 : ℤ) - 3 * 2 * (3 * 2 - 1) = 0 by decide,
      pInt_zero, pInt_natCast, pInt_natCast, pInt_natCast] at h
    rw [partitionCount_zero]
    linarith
  have hs12 := thm5_cor_pos_of_le (n := 12) (k := 1) (by decide) (by decide)
  have hs30 := thm5_cor_pos_of_le (n := 30) (k := 1) (by decide) (by decide)
  exact ⟨hb5, hb6, hb12, hb30, hs12, hs30⟩

/-- Explicit counterexample to the intermediate expanded display in the proof of Theorem
`\ref{Th:5a}` (`main.tex:750-753`), which omits the $n = 0$ constant terms of $p(n)$ and $b_6(n)$
and writes $q^{n(3n-1)/2}$ instead of $q^{3n(3n-1)}$: at $k = 1$, the `X^2` coefficient of the
printed LHS is $1$ while the `X^2` coefficient of the printed RHS is $0$. -/
theorem thm5a_proof_display_counterexample :
    ((-1 : ℤ) ^ 1 •
        ((Nat.Partition.partitionSeries ℤ - 1) * truncXZSeries ℤ 1 -
          (bRegularSeries ℤ 6 - 1)) ≠
      (bRegularSeries ℤ 6 - 1) *
        PowerSeries.expand 6 (NeZero.ne 6) (pTildeSeries ℤ 1)) ∧
      (((-1 : ℤ) ^ 1 •
          ((Nat.Partition.partitionSeries ℤ - 1) * truncXZSeries ℤ 1 -
            (bRegularSeries ℤ 6 - 1))).coeff 2 = 1) ∧
      (((bRegularSeries ℤ 6 - 1) *
          PowerSeries.expand 6 (NeZero.ne 6) (pTildeSeries ℤ 1)).coeff 2 = 0) := by
  have hp1 : partitionCount 1 = 1 := partitionCount_one
  have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have hp2 : partitionCount 2 = 2 := by
    have hmul :=
      congrArg (PowerSeries.coeff 2) (Nat.Partition.pentagonalSeries_mul_partitionSeries ℤ)
    rw [PowerSeries.coeff_mul, hanti, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at hmul
    have hc0 : (PowerSeries.pentagonalSeries ℤ).coeff 0 = 1 := by
      simpa [pentagonal_def] using PowerSeries.coeff_pentagonalSeries_pentagonal ℤ 0
    have hc1 : (PowerSeries.pentagonalSeries ℤ).coeff 1 = -1 := by
      simpa [pentagonal_def] using PowerSeries.coeff_pentagonalSeries_pentagonal ℤ 1
    have hc2 : (PowerSeries.pentagonalSeries ℤ).coeff 2 = -1 := by
      simpa [pentagonal_def] using PowerSeries.coeff_pentagonalSeries_pentagonal ℤ (-1)
    rw [hc0, hc1, hc2, coeff_partitionSeries_eq, coeff_partitionSeries_eq,
      coeff_partitionSeries_eq, partitionCount_zero, hp1] at hmul
    simp only [PowerSeries.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte] at hmul
    omega
  have hb6_2 : b6 2 = 2 := by
    change Nat.Partition.regularCount 6 2 = 2
    rw [Nat.Partition.regularCount_eq_card_partition_of_lt (by decide), ← partitionCount_def, hp2]
  have hL :
      ((-1 : ℤ) ^ 1 •
          ((Nat.Partition.partitionSeries ℤ - 1) * truncXZSeries ℤ 1 -
            (bRegularSeries ℤ 6 - 1))).coeff 2 = 1 := by
    rw [map_smul, smul_eq_mul, map_sub, map_sub, coeff_bRegularSeries, ← b6_def, hb6_2,
      PowerSeries.coeff_one, coeff_mul_truncXZSeries]
    have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have hn1 : ((-1 : ℤ).negOnePow : ℤ) = -1 := by decide
    have h0 : ((0 : ℤ).negOnePow : ℤ) = 1 := by decide
    have h1 : ((1 : ℤ).negOnePow : ℤ) = -1 := by decide
    have hp_n1 : pentagonal (-1 : ℤ) = 2 := by rw [pentagonal_def]; decide
    have hp_0 : pentagonal (0 : ℤ) = 0 := by rw [pentagonal_def]; decide
    have hp_1 : pentagonal (1 : ℤ) = 1 := by rw [pentagonal_def]; decide
    simp only [hn1, h0, h1, hp_n1, hp_0, hp_1, Int.cast_neg, Int.cast_one, Int.reduceNeg,
      sub_self, map_sub, PowerSeries.coeff_one, coeff_partitionSeries_eq]
    iterate 3 rw [Int.extendZero_of_nonneg _ (by decide)]
    norm_num [hp1, hp2]
  have hR :
      ((bRegularSeries ℤ 6 - 1) * PowerSeries.expand 6 (NeZero.ne 6) (pTildeSeries ℤ 1)).coeff 2 =
        0 := by
    rw [PowerSeries.coeff_mul, hanti, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have hc0 : (bRegularSeries ℤ 6 - 1).coeff 0 = 0 := by
      rw [map_sub, coeff_bRegularSeries, ← b6_def, b6_zero, PowerSeries.coeff_one]
      simp
    have he0 : (PowerSeries.expand 6 (NeZero.ne 6) (pTildeSeries ℤ 1)).coeff 0 = 0 := by
      rw [show (0 : ℕ) = 6 * 0 by decide, PowerSeries.coeff_expand_mul, coeff_pTildeSeries,
        pTildeCount_zero, Nat.cast_zero]
    have he1 : (PowerSeries.expand 6 (NeZero.ne 6) (pTildeSeries ℤ 1)).coeff 1 = 0 :=
      PowerSeries.coeff_expand_of_not_dvd 6 (NeZero.ne 6) _ (by decide)
    rw [hc0, he1, he0]
    ring
  refine ⟨fun h ↦ ?_, hL, hR⟩
  have h2 := congrArg (PowerSeries.coeff 2) h
  rw [hL, hR] at h2
  exact absurd h2 (by decide)

end ConcreteWitnesses

end Papers.arxiv_2302_01253
