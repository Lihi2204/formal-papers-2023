module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06316.ThreeColorBounds

import PaperLib.Combinatorics.Enumerative.WeightedPartition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Strict Log-Subadditivity of the $3$-Crank Modulo $c$

This module completes Section 5 of `main.tex` (`arXiv:2304.06316v1`)
under standard Lean axioms, establishing the elementary upper bound on $p(m)$, the $c = 3$ strict
log-subadditivity inequality for all $n_1, n_2 \ge 4$, and the combined Theorem `\ref{ineq-sum}`:

- `Papers.«arxiv-2304.06316».coloredPartitionCount_one_le_exp`
- `Papers.«arxiv-2304.06316».kCrankModCount_three_log_subadd_three`
- `Papers.«arxiv-2304.06316».kCrankModCount_three_log_subadd`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - Theorem `\ref{ineq-sum}` (`L286–294`, `L1506–1576`):
    `Papers.«arxiv-2304.06316».kCrankModCount_three_log_subadd_three`,
    `Papers.«arxiv-2304.06316».kCrankModCount_three_log_subadd`.

## Formalization notes

In `main.tex` (`L1575`), the `c = 3` proof handles `n₁, n₂ ≥ 58` and finite `4 ≤ n₁, n₂ ≤ 57`
but omits the mixed region `4 ≤ n₂ ≤ 57, n₁ ≥ 58`. We cover all `n₁, n₂ ≥ 4` (including all
mixed pairs) uniformly via `kCrankModCount_three_three` and the elementary `p(m)` bound
`coloredPartitionCount_one_le_exp`.
-/

public section

namespace Papers.arxiv_2304_06316

open Combinatorics Complex Filter Finset
open scoped BigOperators Nat Real Topology

/-! ### Elementary $p(m)$ Bound and Strict Log-Subadditivity for `c = 3` (`n₁, n₂ ≥ 4`) -/

/-- Elementary Hardy--Ramanujan upper bound on the ordinary partition function:
$p(m) \le \exp(\pi \sqrt{2m / 3})$ for all $m \in \mathbb{N}$. -/
theorem coloredPartitionCount_one_le_exp (m : ℕ) :
    (coloredPartitionCount 1 m : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2 * (m : ℝ) / 3)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [coloredPartitionCount_zero_right]
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  set x : ℝ := Real.pi / Real.sqrt (6 * (m : ℝ))
  have hx_pos : 0 < x := by positivity
  set q : ℝ := Real.exp (-x)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq_abs : |q| < 1 := by rwa [abs_of_pos hq_pos]
  have hα : HasPolyWeightGrowth (fun _ ↦ 1) := hasPolyWeightGrowth_const 1
  have hsumm := summable_real_weightedPartitionCount_mul_pow hα hq_abs
  have hprod := hasProd_real_weightedPartitionCount hα hq_abs
  have hterm_le : (coloredPartitionCount 1 m : ℝ) * q ^ m ≤
      ∑' n : ℕ, (weightedPartitionCount (fun _ ↦ 1) n : ℝ) * q ^ n := by
    rw [coloredPartitionCount_eq_weightedPartitionCount]
    exact hsumm.le_tsum m fun _ _ ↦ by positivity
  have hN_le : ∀ N : ℕ, ∏ k ∈ Finset.range N, ((1 - q ^ (k + 1)) ^ 1)⁻¹ ≤
      Real.exp (Real.pi ^ 2 / (6 * x)) := fun N ↦ by
    have hfac_eq : ∀ k : ℕ, ((1 - q ^ (k + 1)) ^ 1)⁻¹ = Real.exp (-Real.log (1 - q ^ (k + 1))) :=
      fun k ↦ by
        have hlt : q ^ (k + 1) < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (Nat.succ_ne_zero k)
        rw [pow_one, Real.exp_neg, Real.exp_log (by linarith)]
    simp_rw [hfac_eq, ← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hfin := hasSum_sum (s := Finset.range N) fun k _ ↦ by
      have hab : |q ^ (k + 1)| < 1 := by
        rw [abs_of_nonneg (pow_nonneg hq_pos.le _)]
        exact pow_lt_one₀ hq_pos.le hq_lt1 (Nat.succ_ne_zero k)
      simpa [Nat.cast_add, Nat.cast_one] using Real.hasSum_pow_div_log_of_abs_lt_one hab
    have hz_shift : HasSum (fun j : ℕ ↦ (1 / x) * (1 / ((j : ℝ) + 1) ^ 2))
        ((1 / x) * (Real.pi ^ 2 / 6)) := by
      have hz := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr
        hasSum_zeta_two
      simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at hz
      exact hz.mul_left (1 / x)
    have hterm_dom : ∀ j : ℕ,
        (∑ k ∈ Finset.range N, (q ^ (k + 1)) ^ (j + 1) / ((j : ℝ) + 1)) ≤
          (1 / x) * (1 / ((j : ℝ) + 1) ^ 2) := fun j ↦ by
      set r : ℝ := q ^ (j + 1)
      have hr0 : 0 < r := pow_pos hq_pos _
      have hr1 : r < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (Nat.succ_ne_zero j)
      have hr_pow : ∀ k : ℕ, (q ^ (k + 1)) ^ (j + 1) = r ^ (k + 1) := fun k ↦ by
        dsimp [r]; rw [← pow_mul, ← pow_mul, mul_comm]
      simp_rw [hr_pow, ← Finset.sum_div]
      have hgeom : ∑ k ∈ Finset.range N, r ^ (k + 1) ≤ r / (1 - r) := by
        have hs : HasSum (fun k : ℕ ↦ r ^ (k + 1)) (r * (1 - r)⁻¹) := by
          simpa [pow_succ'] using (hasSum_geometric_of_lt_one hr0.le hr1).mul_left r
        calc ∑ k ∈ Finset.range N, r ^ (k + 1)
            ≤ ∑' k : ℕ, r ^ (k + 1) := hs.summable.sum_le_tsum _ fun _ _ ↦ by positivity
          _ = r / (1 - r) := by rw [hs.tsum_eq, div_eq_mul_inv]
      have hexp_r : r = Real.exp (-(((j : ℝ) + 1) * x)) := by
        dsimp [r, q]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hr_inv : r / (1 - r) ≤ 1 / (((j : ℝ) + 1) * x) := by
        set y : ℝ := ((j : ℝ) + 1) * x
        have hy_pos : 0 < y := by positivity
        have he1 : 0 < Real.exp y - 1 := by linarith [Real.add_one_le_exp y]
        have hr_eq : r = Real.exp (-y) := hexp_r
        rw [show r / (1 - r) = 1 / (Real.exp y - 1) by
          rw [hr_eq, Real.exp_neg]; field_simp [(Real.exp_pos y).ne', he1.ne']]
        exact one_div_le_one_div_of_le hy_pos (by linarith [Real.add_one_le_exp y])
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      calc (∑ k ∈ Finset.range N, r ^ (k + 1)) / ((j : ℝ) + 1)
          ≤ (r / (1 - r)) / ((j : ℝ) + 1) := by gcongr
        _ ≤ (1 / (((j : ℝ) + 1) * x)) / ((j : ℝ) + 1) := by gcongr
        _ = (1 / x) * (1 / ((j : ℝ) + 1) ^ 2) := by field_simp [hx_pos.ne', hj_pos.ne']
    exact (hasSum_le hterm_dom hfin hz_shift).trans_eq (by ring)
  have htsum_le : (∑' n : ℕ, (weightedPartitionCount (fun _ ↦ 1) n : ℝ) * q ^ n) ≤
      Real.exp (Real.pi ^ 2 / (6 * x)) :=
    le_of_tendsto hprod.tendsto_prod_nat (Eventually.of_forall hN_le)
  have hqm_pos : 0 < q ^ m := pow_pos hq_pos m
  have hmul_le : (coloredPartitionCount 1 m : ℝ) ≤
      Real.exp ((m : ℝ) * x) * Real.exp (Real.pi ^ 2 / (6 * x)) := by
    have hq_inv : (q ^ m)⁻¹ = Real.exp ((m : ℝ) * x) := by
      dsimp [q]; rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
    have h1 := mul_le_mul_of_nonneg_right (hterm_le.trans htsum_le) (inv_nonneg.mpr hqm_pos.le)
    rwa [mul_assoc, mul_inv_cancel₀ hqm_pos.ne', mul_one, hq_inv, mul_comm] at h1
  have hsq6 : Real.sqrt (6 * (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hdiv : (m : ℝ) / Real.sqrt (6 * (m : ℝ)) = Real.sqrt (6 * (m : ℝ)) / 6 := by
    rw [div_eq_div_iff hsq6 (by norm_num)]
    linarith [Real.mul_self_sqrt (by positivity : 0 ≤ 6 * (m : ℝ))]
  have hsq3 : Real.sqrt (6 * (m : ℝ)) / 3 = Real.sqrt (2 * (m : ℝ) / 3) := by
    rw [show 6 * (m : ℝ) = 3 ^ 2 * (2 * (m : ℝ) / 3) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]; ring
  have harg : (m : ℝ) * x + Real.pi ^ 2 / (6 * x) = Real.pi * Real.sqrt (2 * (m : ℝ) / 3) := by
    dsimp [x]
    have hterm2 : Real.pi ^ 2 / (6 * (Real.pi / Real.sqrt (6 * (m : ℝ)))) =
        Real.pi * (Real.sqrt (6 * (m : ℝ)) / 6) := by
      field_simp [Real.pi_pos.ne', hsq6]
    rw [show (m : ℝ) * (Real.pi / Real.sqrt (6 * (m : ℝ))) =
        Real.pi * ((m : ℝ) / Real.sqrt (6 * (m : ℝ))) by ring, hdiv, hterm2, ← hsq3]; ring
  rwa [← Real.exp_add, harg] at hmul_le

private lemma sqrt_pow_eight {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ^ 8 = x ^ 4 := by
  rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Real.sq_sqrt hx]

private lemma three_mul_kCrankModCount_three_bounds (a : ℤ) (n : ℕ) :
    (coloredPartitionCount 3 n : ℝ) -
        (if 3 ∣ n then (coloredPartitionCount 1 (n / 3) : ℝ) else 0) ≤
      3 * (kCrankModCount 3 a 3 n : ℝ) ∧
    3 * (kCrankModCount 3 a 3 n : ℝ) ≤
      (coloredPartitionCount 3 n : ℝ) +
        (if 3 ∣ n then 2 * (coloredPartitionCount 1 (n / 3) : ℝ) else 0) := by
  have h := congrArg (Int.cast (R := ℝ)) (kCrankModCount_three_three a n)
  have hp1 : (0 : ℝ) ≤ (coloredPartitionCount 1 (n / 3) : ℝ) := Nat.cast_nonneg _
  by_cases hn3 : 3 ∣ n <;> by_cases ha3 : (3 : ℤ) ∣ a <;>
    simp [hn3, ha3] at h ⊢ <;> constructor <;> linarith

private lemma three_crank_bounds_ge16 (a : ℤ) {n : ℕ} (hn : 16 ≤ n) :
    1.50 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n) <
        3 * (kCrankModCount 3 a 3 n : ℝ) ∧
      3 * (kCrankModCount 3 a 3 n : ℝ) <
        3.24 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n) := by
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h8n1 : (0 : ℝ) < 8 * (n : ℝ) - 1 := by linarith
  have hsq_mu : 1.408 * Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * (n : ℝ) - 1 / 4) := by
    have h1 : 1.408 ≤ Real.sqrt 1.984 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    calc 1.408 * Real.sqrt (n : ℝ) ≤ Real.sqrt 1.984 * Real.sqrt (n : ℝ) := by gcongr
      _ = Real.sqrt (1.984 * (n : ℝ)) := (Real.sqrt_mul (by norm_num) _).symm
      _ ≤ Real.sqrt (2 * (n : ℝ) - 1 / 4) := Real.sqrt_le_sqrt (by linarith)
  have hmu_lb : 4.423 * Real.sqrt (n : ℝ) ≤ muThree n := by
    rw [muThree_def]
    have hpi := Real.pi_gt_d4
    calc 4.423 * Real.sqrt (n : ℝ) ≤ (Real.pi * 1.408) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = Real.pi * (1.408 * Real.sqrt (n : ℝ)) := by ring
      _ ≤ Real.pi * Real.sqrt (2 * (n : ℝ) - 1 / 4) := by gcongr
  have hsq16 : 4 ≤ Real.sqrt (n : ℝ) := by rw [Real.le_sqrt (by norm_num) hn_pos.le]; linarith
  have hmu16 : 17.69 < muThree n := by linarith
  have hfrac_lb : 0.8304 < 1 - 3 / muThree n := by
    have : 3 / muThree n < 3 / 17.69 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hmu16
    linarith
  have hfrac_ub : 9 / 7 + 3 / muThree n < 1.4554 := by
    have : 3 / muThree n < 3 / 17.69 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hmu16
    linarith
  have hp1_arg : Real.pi * Real.sqrt (2 * ((n / 3 : ℕ) : ℝ) / 3) ≤ 1.482 * Real.sqrt (n : ℝ) := by
    have hdiv3 : ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) / 3 := by
      have : 3 * (n / 3 : ℕ) ≤ n := Nat.mul_div_le n 3
      have : (3 : ℝ) * ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hsq1 : Real.sqrt (2 * ((n / 3 : ℕ) : ℝ) / 3) ≤ 0.4715 * Real.sqrt (n : ℝ) := by
      calc Real.sqrt (2 * ((n / 3 : ℕ) : ℝ) / 3)
          ≤ Real.sqrt (0.4715 ^ 2 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt (0.4715 ^ 2) * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num) _
        _ = 0.4715 * Real.sqrt (n : ℝ) := by rw [Real.sqrt_sq (by norm_num)]
    have hpi : Real.pi * 0.4715 ≤ 1.482 := by linarith [Real.pi_lt_d4]
    calc Real.pi * Real.sqrt (2 * ((n / 3 : ℕ) : ℝ) / 3)
        ≤ Real.pi * (0.4715 * Real.sqrt (n : ℝ)) := by gcongr
      _ = (Real.pi * 0.4715) * Real.sqrt (n : ℝ) := by ring
      _ ≤ 1.482 * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hpi (Real.sqrt_nonneg _)
  have hp1_exp : (coloredPartitionCount 1 (n / 3) : ℝ) ≤
      0.16 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n) := by
    have hgap : 2.941 * Real.sqrt (n : ℝ) ≤
        muThree n - Real.pi * Real.sqrt (2 * ((n / 3 : ℕ) : ℝ) / 3) := by linarith
    have hexp : (2.941 : ℝ) ^ 8 * (n : ℝ) ^ 4 / 40320 ≤ Real.exp (2.941 * Real.sqrt (n : ℝ)) := by
      have h := Real.pow_div_factorial_le_exp (x := 2.941 * Real.sqrt (n : ℝ)) (by positivity) 8
      rw [mul_pow, sqrt_pow_eight hn_pos.le] at h
      simpa [Nat.factorial] using h
    have hnr4 : (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ 4 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos,
        ← Real.rpow_add hn_pos, show ((2 : ℕ) : ℝ) + 1 / 2 + 3 / 2 = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hn52 : 1024 ≤ (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
      have : (256 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hn142 : 142 * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (2.941 : ℝ) ^ 8 * (n : ℝ) ^ 4 / 40320 := by
      have h1 : 142 * (n : ℝ) ^ (3 / 2 : ℝ) ≤ 0.1388 * (1024 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
        have : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
        linarith
      have h2 : 0.1388 * (1024 * (n : ℝ) ^ (3 / 2 : ℝ)) ≤ 0.1388 * (n : ℝ) ^ 4 := by
        have : 1024 * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ 4 := by
          calc 1024 * (n : ℝ) ^ (3 / 2 : ℝ)
              ≤ (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by gcongr
            _ = (n : ℝ) ^ 4 := hnr4
        linarith
      have h3 : 0.1388 * (n : ℝ) ^ 4 ≤ (2.941 : ℝ) ^ 8 * (n : ℝ) ^ 4 / 40320 := by
        have : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
        linarith
      linarith
    have h8n : (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) ≤ 22.628 * (n : ℝ) ^ (3 / 2 : ℝ) :=
      (Real.rpow_le_rpow h8n1.le (by linarith) (by norm_num)).trans_eq
        (Real.mul_rpow (by norm_num) hn_pos.le) |>.trans
        (mul_le_mul_of_nonneg_right eight_rpow_three_halves_lt.le (by positivity))
    have h16 : (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) ≤
        0.16 * Real.exp (muThree n - Real.pi * Real.sqrt (2 * ((n / 3 : ℕ) : ℝ) / 3)) := by
      have h22 : 22.628 * (n : ℝ) ^ (3 / 2 : ℝ) ≤ 0.16 * (142 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
        have : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
        linarith
      have hexp2 : 142 * (n : ℝ) ^ (3 / 2 : ℝ) ≤
          Real.exp (muThree n - Real.pi * Real.sqrt (2 * ((n / 3 : ℕ) : ℝ) / 3)) :=
        hn142.trans (hexp.trans (Real.exp_le_exp.mpr hgap))
      linarith
    have hmul : (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) *
        Real.exp (Real.pi * Real.sqrt (2 * ((n / 3 : ℕ) : ℝ) / 3)) ≤
          0.16 * Real.exp (muThree n) := by
      calc (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) *
            Real.exp (Real.pi * Real.sqrt (2 * ((n / 3 : ℕ) : ℝ) / 3))
          ≤ 0.16 * Real.exp (muThree n - Real.pi * Real.sqrt (2 * ((n / 3 : ℕ) : ℝ) / 3)) *
              Real.exp (Real.pi * Real.sqrt (2 * ((n / 3 : ℕ) : ℝ) / 3)) := by gcongr
        _ = 0.16 * Real.exp (muThree n) := by rw [mul_assoc, ← Real.exp_add, sub_add_cancel]
    have hdiv_le : Real.exp (Real.pi * Real.sqrt (2 * ((n / 3 : ℕ) : ℝ) / 3)) ≤
        0.16 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos h8n1 _)]
      linarith
    exact (coloredPartitionCount_one_le_exp (n / 3)).trans hdiv_le
  have h8r_pos : 0 < (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos h8n1 _
  have hp3 := coloredPartitionCount_three_gt_and_lt (by omega : 1 ≤ n)
  have hM := three_mul_kCrankModCount_three_bounds a n
  have hite_nonneg : (0 : ℝ) ≤ if 3 ∣ n then (coloredPartitionCount 1 (n / 3) : ℝ) else 0 := by
    split_ifs <;> positivity
  have hite_le : (if 3 ∣ n then (coloredPartitionCount 1 (n / 3) : ℝ) else 0) ≤
      (coloredPartitionCount 1 (n / 3) : ℝ) := by
    split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]
  have hite2_le : (if 3 ∣ n then 2 * (coloredPartitionCount 1 (n / 3) : ℝ) else 0) ≤
      2 * (coloredPartitionCount 1 (n / 3) : ℝ) := by
    split_ifs <;> [exact le_rfl; positivity]
  constructor
  · have hp3_lb : 1.6608 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n) <
        (coloredPartitionCount 3 n : ℝ) := by
      have h1 : 1.6608 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n) <
          2 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * (1 - 3 / muThree n) * Real.exp (muThree n) := by
        rw [show 2 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * (1 - 3 / muThree n) * Real.exp (muThree n) =
            (2 * (1 - 3 / muThree n)) / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n) by
          ring]
        gcongr; linarith
      exact h1.trans hp3.1
    calc 1.50 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n)
        = 1.6608 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n) -
            0.1608 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n) := by ring
      _ < (coloredPartitionCount 3 n : ℝ) -
            0.16 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n) := by
          have : 0.16 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n) <
              0.1608 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n) := by gcongr; norm_num
          linarith
      _ ≤ (coloredPartitionCount 3 n : ℝ) -
            (if 3 ∣ n then (coloredPartitionCount 1 (n / 3) : ℝ) else 0) := by linarith
      _ ≤ 3 * (kCrankModCount 3 a 3 n : ℝ) := hM.1
  · have hp3_ub : (coloredPartitionCount 3 n : ℝ) <
        2.9108 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n) := by
      have h1 : 2 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * (9 / 7 + 3 / muThree n) *
          Real.exp (muThree n) <
          2.9108 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n) := by
        rw [show 2 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * (9 / 7 + 3 / muThree n) *
            Real.exp (muThree n) =
            (2 * (9 / 7 + 3 / muThree n)) / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) *
              Real.exp (muThree n) by ring]
        gcongr; linarith
      exact hp3.2.trans h1
    calc 3 * (kCrankModCount 3 a 3 n : ℝ)
        ≤ (coloredPartitionCount 3 n : ℝ) +
            (if 3 ∣ n then 2 * (coloredPartitionCount 1 (n / 3) : ℝ) else 0) := hM.2
      _ ≤ (coloredPartitionCount 3 n : ℝ) + 2 * (coloredPartitionCount 1 (n / 3) : ℝ) := by
          linarith
      _ < 2.9108 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n) +
            2 * (0.16 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n)) := by linarith
      _ < 3.24 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n) := by
          rw [show 2.9108 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n) +
              2 * (0.16 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n)) =
              3.2308 / (8 * (n : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree n) by ring]
          gcongr; norm_num

private lemma kCrankModCount_three_log_subadd_three_ge22 (a : ℤ) {m₁ m₂ : ℕ} (hm12 : m₂ ≤ m₁)
    (hm2 : 22 ≤ m₂) :
    kCrankModCount 3 a 3 m₁ * kCrankModCount 3 a 3 m₂ > kCrankModCount 3 a 3 (m₁ + m₂) := by
  have hm2R : (22 : ℝ) ≤ (m₂ : ℝ) := mod_cast hm2
  have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by positivity
  have h8m1 : (0 : ℝ) < 8 * (m₁ : ℝ) - 1 := by
    have : (22 : ℝ) ≤ (m₁ : ℝ) := mod_cast (by omega : 22 ≤ m₁); linarith
  have h8m2 : (0 : ℝ) < 8 * (m₂ : ℝ) - 1 := by linarith
  have h8m12 : (0 : ℝ) < 8 * ((m₁ + m₂ : ℕ) : ℝ) - 1 := by
    have : (22 : ℝ) ≤ ((m₁ + m₂ : ℕ) : ℝ) := mod_cast (by omega : 22 ≤ m₁ + m₂); linarith
  have hB1 := (three_crank_bounds_ge16 a (by omega : 16 ≤ m₁)).1
  have hB2 := (three_crank_bounds_ge16 a (by omega : 16 ≤ m₂)).1
  have hB12 := (three_crank_bounds_ge16 a (by omega : 16 ≤ m₁ + m₂)).2
  have hT_lb : 2.576 * Real.sqrt (m₂ : ℝ) ≤ muThree m₁ + muThree m₂ - muThree (m₁ + m₂) := by
    have hmono := muThree_subadd_mono hm12 (by omega : 1 ≤ m₂)
    have hsq1 : 1.41 * Real.sqrt (m₂ : ℝ) ≤ Real.sqrt (2 * (m₂ : ℝ) - 1 / 4) := by
      have : 1.41 ≤ Real.sqrt 1.9886 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      calc 1.41 * Real.sqrt (m₂ : ℝ) ≤ Real.sqrt 1.9886 * Real.sqrt (m₂ : ℝ) := by gcongr
        _ = Real.sqrt (1.9886 * (m₂ : ℝ)) := (Real.sqrt_mul (by norm_num) _).symm
        _ ≤ Real.sqrt (2 * (m₂ : ℝ) - 1 / 4) := Real.sqrt_le_sqrt (by linarith)
    have hsq2 : Real.sqrt (2 * ((2 * m₂ : ℕ) : ℝ) - 1 / 4) ≤ 2 * Real.sqrt (m₂ : ℝ) := by
      calc Real.sqrt (2 * ((2 * m₂ : ℕ) : ℝ) - 1 / 4)
          ≤ Real.sqrt (4 * (m₂ : ℝ)) := Real.sqrt_le_sqrt (by push_cast; linarith)
        _ = Real.sqrt (2 ^ 2) * Real.sqrt (m₂ : ℝ) := by
            rw [Real.sqrt_mul (by norm_num)]; norm_num
        _ = 2 * Real.sqrt (m₂ : ℝ) := by rw [Real.sqrt_sq zero_le_two]
    have hdiff : 0.82 * Real.sqrt (m₂ : ℝ) ≤
        2 * Real.sqrt (2 * (m₂ : ℝ) - 1 / 4) - Real.sqrt (2 * ((2 * m₂ : ℕ) : ℝ) - 1 / 4) := by
      linarith
    have hpi : 2.576 ≤ Real.pi * 0.82 := by linarith [Real.pi_gt_d4]
    calc 2.576 * Real.sqrt (m₂ : ℝ)
        ≤ (Real.pi * 0.82) * Real.sqrt (m₂ : ℝ) :=
          mul_le_mul_of_nonneg_right hpi (Real.sqrt_nonneg _)
      _ = Real.pi * (0.82 * Real.sqrt (m₂ : ℝ)) := by ring
      _ ≤ Real.pi * (2 * Real.sqrt (2 * (m₂ : ℝ) - 1 / 4) -
            Real.sqrt (2 * ((2 * m₂ : ℕ) : ℝ) - 1 / 4)) := by gcongr
      _ = 2 * muThree m₂ - muThree (2 * m₂) := by rw [muThree_def, muThree_def]; ring
      _ ≤ muThree m₁ + muThree m₂ - muThree (m₁ + m₂) := hmono
  have hexp_gap : 108 * (m₂ : ℝ) ^ (3 / 2 : ℝ) * Real.exp (muThree (m₁ + m₂)) ≤
      Real.exp (muThree m₁) * Real.exp (muThree m₂) := by
    have hx : (2.576 : ℝ) ^ 8 * (m₂ : ℝ) ^ 4 / 40320 ≤ Real.exp (2.576 * Real.sqrt (m₂ : ℝ)) := by
      have h := Real.pow_div_factorial_le_exp (x := 2.576 * Real.sqrt (m₂ : ℝ)) (by positivity) 8
      rw [mul_pow, sqrt_pow_eight hm2_pos.le] at h
      simpa [Nat.factorial] using h
    have hnr4 : (m₂ : ℝ) ^ 2 * Real.sqrt (m₂ : ℝ) * (m₂ : ℝ) ^ (3 / 2 : ℝ) = (m₂ : ℝ) ^ 4 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (m₂ : ℝ) 2, ← Real.rpow_add hm2_pos,
        ← Real.rpow_add hm2_pos, show ((2 : ℕ) : ℝ) + 1 / 2 + 3 / 2 = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hsq22 : 4.69 ≤ Real.sqrt (m₂ : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hm2_pos.le]; linarith
    have hm52 : 2269 ≤ (m₂ : ℝ) ^ 2 * Real.sqrt (m₂ : ℝ) := by
      have : (484 : ℝ) ≤ (m₂ : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h108 : 108 * (m₂ : ℝ) ^ (3 / 2 : ℝ) ≤
        Real.exp (muThree m₁ + muThree m₂ - muThree (m₁ + m₂)) := by
      have h1 : 108 * (m₂ : ℝ) ^ (3 / 2 : ℝ) ≤ 0.048 * (2269 * (m₂ : ℝ) ^ (3 / 2 : ℝ)) := by
        have : (0 : ℝ) ≤ (m₂ : ℝ) ^ (3 / 2 : ℝ) := by positivity
        linarith
      have h2 : 0.048 * (2269 * (m₂ : ℝ) ^ (3 / 2 : ℝ)) ≤ 0.048 * (m₂ : ℝ) ^ 4 := by
        have : 2269 * (m₂ : ℝ) ^ (3 / 2 : ℝ) ≤ (m₂ : ℝ) ^ 4 := by
          calc 2269 * (m₂ : ℝ) ^ (3 / 2 : ℝ)
              ≤ (m₂ : ℝ) ^ 2 * Real.sqrt (m₂ : ℝ) * (m₂ : ℝ) ^ (3 / 2 : ℝ) := by gcongr
            _ = (m₂ : ℝ) ^ 4 := hnr4
        linarith
      have h3 : 0.048 * (m₂ : ℝ) ^ 4 ≤ (2.576 : ℝ) ^ 8 * (m₂ : ℝ) ^ 4 / 40320 := by
        have : (0 : ℝ) ≤ (m₂ : ℝ) ^ 4 := by positivity
        linarith
      exact h1.trans (h2.trans (h3.trans (hx.trans (Real.exp_le_exp.mpr hT_lb))))
    have hmul := mul_le_mul_of_nonneg_right h108 (Real.exp_pos (muThree (m₁ + m₂))).le
    rwa [← Real.exp_add, sub_add_cancel, Real.exp_add] at hmul
  have h8m1_le : (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) ≤ (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow h8m1.le (by push_cast; linarith) (by norm_num)
  have h8m2_le : (8 * (m₂ : ℝ) - 1) ^ (3 / 2 : ℝ) ≤ 22.628 * (m₂ : ℝ) ^ (3 / 2 : ℝ) :=
    (Real.rpow_le_rpow h8m2.le (by linarith) (by norm_num)).trans_eq
      (Real.mul_rpow (by norm_num) hm2_pos.le) |>.trans
      (mul_le_mul_of_nonneg_right eight_rpow_three_halves_lt.le (by positivity))
  have hprod_lb : (1.50 / (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree m₁)) *
      (1.50 / (8 * (m₂ : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree m₂)) <
      (3 * (kCrankModCount 3 a 3 m₁ : ℝ)) * (3 * (kCrankModCount 3 a 3 m₂ : ℝ)) :=
    mul_lt_mul'' hB1 hB2 (by positivity) (by positivity)
  have hrhs_ub : 3 * (3 * (kCrankModCount 3 a 3 (m₁ + m₂) : ℝ)) <
      3 * (3.24 / (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree (m₁ + m₂))) := by
    linarith
  have hmid : 3 * (3.24 / (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ) *
        Real.exp (muThree (m₁ + m₂))) ≤
      (1.50 / (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree m₁)) *
        (1.50 / (8 * (m₂ : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree m₂)) := by
    rw [show 3 * (3.24 / (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ) *
          Real.exp (muThree (m₁ + m₂))) =
        (9.72 * Real.exp (muThree (m₁ + m₂))) / (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ) by ring,
      show (1.50 / (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree m₁)) *
          (1.50 / (8 * (m₂ : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree m₂)) =
        (2.25 * (Real.exp (muThree m₁) * Real.exp (muThree m₂))) /
          ((8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) * (8 * (m₂ : ℝ) - 1) ^ (3 / 2 : ℝ)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hpos_rhs : 0 ≤ (m₂ : ℝ) ^ (3 / 2 : ℝ) * Real.exp (muThree (m₁ + m₂)) := by positivity
    calc 9.72 * Real.exp (muThree (m₁ + m₂)) *
          ((8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) * (8 * (m₂ : ℝ) - 1) ^ (3 / 2 : ℝ))
        ≤ 9.72 * Real.exp (muThree (m₁ + m₂)) *
            ((8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ) * (22.628 * (m₂ : ℝ) ^ (3 / 2 : ℝ))) := by
          gcongr
      _ = (9.72 * 22.628) * ((m₂ : ℝ) ^ (3 / 2 : ℝ) * Real.exp (muThree (m₁ + m₂))) *
            (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ) := by ring
      _ ≤ (2.25 * 108) * ((m₂ : ℝ) ^ (3 / 2 : ℝ) * Real.exp (muThree (m₁ + m₂))) *
            (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) hpos_rhs) (by positivity)
      _ = 2.25 * (108 * (m₂ : ℝ) ^ (3 / 2 : ℝ) * Real.exp (muThree (m₁ + m₂))) *
            (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ) := by ring
      _ ≤ 2.25 * (Real.exp (muThree m₁) * Real.exp (muThree m₂)) *
            (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ) := by gcongr
  have h9 : 9 * (kCrankModCount 3 a 3 (m₁ + m₂) : ℝ) <
      9 * ((kCrankModCount 3 a 3 m₁ : ℝ) * (kCrankModCount 3 a 3 m₂ : ℝ)) := by linarith
  have hR : (kCrankModCount 3 a 3 (m₁ + m₂) : ℝ) <
      (kCrankModCount 3 a 3 m₁ : ℝ) * (kCrankModCount 3 a 3 m₂ : ℝ) := by linarith
  exact_mod_cast hR

private def mixedPrefixOk : Bool :=
  let L3 := weightedPartitionRevList (fun _ ↦ 3) 21
  let L1 := weightedPartitionRevList (fun _ ↦ 1) 7
  (List.range 22).all fun m ↦
    !(4 ≤ m) ||
      let p3 := L3.getD (21 - m) 0
      let p1 := if m % 3 = 0 then L1.getD (7 - m / 3) 0 else 0
      (p1 ≤ p3) && (13 * 8 ^ m ≤ 2 * 5 ^ m * (p3 - p1))

private theorem mixedPrefixOk_eq : mixedPrefixOk = true := by decide

private lemma mixed_prefix_bound {m : ℕ} (hm4 : 4 ≤ m) (hm21 : m ≤ 21) :
    (if 3 ∣ m then coloredPartitionCount 1 (m / 3) else 0) ≤ coloredPartitionCount 3 m ∧
    13 * 8 ^ m ≤ 2 * 5 ^ m * (coloredPartitionCount 3 m -
      if 3 ∣ m then coloredPartitionCount 1 (m / 3) else 0) := by
  have htrue := List.all_eq_true.mp mixedPrefixOk_eq m (List.mem_range.mpr (by omega))
  dsimp only [mixedPrefixOk] at htrue
  simp only [hm4, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
    at htrue
  have hL3 : (weightedPartitionRevList (fun _ ↦ 3) 21).getD (21 - m) 0 =
      coloredPartitionCount 3 m := by
    rw [(weightedPartitionRevList_spec (fun _ ↦ 3) 21).2 (21 - m) (by omega),
      coloredPartitionCount_eq_weightedPartitionCount, show 21 - (21 - m) = m by omega]
  have hL1 : (if m % 3 = 0 then (weightedPartitionRevList (fun _ ↦ 1) 7).getD (7 - m / 3) 0
      else 0) = if 3 ∣ m then coloredPartitionCount 1 (m / 3) else 0 := by
    by_cases hd : 3 ∣ m
    · have hm0 : m % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
      simp only [hd, hm0, ↓reduceIte]
      rw [(weightedPartitionRevList_spec (fun _ ↦ 1) 7).2 (7 - m / 3) (by omega),
        coloredPartitionCount_eq_weightedPartitionCount, show 7 - (7 - m / 3) = m / 3 by omega]
    · have hm0 : m % 3 ≠ 0 := fun h ↦ hd (Nat.dvd_of_mod_eq_zero h)
      simp [hd, hm0]
  rw [← hL3, ← hL1]
  exact htrue

private lemma kCrankModCount_three_log_subadd_three_mixed (a : ℤ) {m₁ m₂ : ℕ} (hm1 : 22 ≤ m₁)
    (hm2_lo : 4 ≤ m₂) (hm2_hi : m₂ ≤ 21) :
    kCrankModCount 3 a 3 m₁ * kCrankModCount 3 a 3 m₂ > kCrankModCount 3 a 3 (m₁ + m₂) := by
  have hm1R : (22 : ℝ) ≤ (m₁ : ℝ) := mod_cast hm1
  have hm2R : (4 : ℝ) ≤ (m₂ : ℝ) := mod_cast hm2_lo
  have h8m1 : (0 : ℝ) < 8 * (m₁ : ℝ) - 1 := by linarith
  have h8m12 : (0 : ℝ) < 8 * ((m₁ + m₂ : ℕ) : ℝ) - 1 := by push_cast; linarith
  have hB1 := (three_crank_bounds_ge16 a (by omega : 16 ≤ m₁)).1
  have hB12 := (three_crank_bounds_ge16 a (by omega : 16 ≤ m₁ + m₂)).2
  have hm2_lb : (13 / 2 : ℝ) * (8 / 5 : ℝ) ^ m₂ ≤ 3 * (kCrankModCount 3 a 3 m₂ : ℝ) := by
    obtain ⟨hle, hbound⟩ := mixed_prefix_bound hm2_lo hm2_hi
    have hM := (three_mul_kCrankModCount_three_bounds a m₂).1
    have hnat : (13 : ℝ) * (8 : ℝ) ^ m₂ ≤ 2 * (5 : ℝ) ^ m₂ *
        ((coloredPartitionCount 3 m₂ : ℝ) -
          if 3 ∣ m₂ then (coloredPartitionCount 1 (m₂ / 3) : ℝ) else 0) := by
      have hcast : ((13 * 8 ^ m₂ : ℕ) : ℝ) ≤
          ((2 * 5 ^ m₂ * (coloredPartitionCount 3 m₂ -
            if 3 ∣ m₂ then coloredPartitionCount 1 (m₂ / 3) else 0) : ℕ) : ℝ) := by
        exact_mod_cast hbound
      push_cast [Nat.cast_sub hle] at hcast
      simpa using hcast
    have h5pow : (0 : ℝ) < 2 * (5 : ℝ) ^ m₂ := by positivity
    calc (13 / 2 : ℝ) * (8 / 5 : ℝ) ^ m₂
        = (13 * (8 : ℝ) ^ m₂) / (2 * (5 : ℝ) ^ m₂) := by rw [div_pow]; ring
      _ ≤ (2 * (5 : ℝ) ^ m₂ * ((coloredPartitionCount 3 m₂ : ℝ) -
            if 3 ∣ m₂ then (coloredPartitionCount 1 (m₂ / 3) : ℝ) else 0)) /
            (2 * (5 : ℝ) ^ m₂) := div_le_div_of_nonneg_right hnat h5pow.le
      _ = (coloredPartitionCount 3 m₂ : ℝ) -
            if 3 ∣ m₂ then (coloredPartitionCount 1 (m₂ / 3) : ℝ) else 0 := by
          field_simp [h5pow.ne']
      _ ≤ 3 * (kCrankModCount 3 a 3 m₂ : ℝ) := hM
  have hmu_diff : muThree (m₁ + m₂) - muThree m₁ ≤ 0.456 * (m₂ : ℝ) := by
    set u : ℝ := 2 * ((m₁ + m₂ : ℕ) : ℝ) - 1 / 4
    set v : ℝ := 2 * (m₁ : ℝ) - 1 / 4
    have hv_lb : 43.75 ≤ v := by dsimp [v]; linarith
    have hu_lb : 51.75 ≤ u := by dsimp [u]; push_cast; linarith
    have hsqv : 6.614 ≤ Real.sqrt v := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hsqu : 7.193 ≤ Real.sqrt u := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hsum : 13.807 ≤ Real.sqrt u + Real.sqrt v := by linarith
    have hrat : Real.sqrt u - Real.sqrt v = 2 * (m₂ : ℝ) / (Real.sqrt u + Real.sqrt v) := by
      rw [eq_div_iff (by linarith), mul_comm (Real.sqrt u - Real.sqrt v), ← sq_sub_sq,
        Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      dsimp [u, v]; push_cast; ring
    have hle : Real.sqrt u - Real.sqrt v ≤ 2 * (m₂ : ℝ) / 13.807 := by
      rw [hrat]; exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hsum
    have hpi : Real.pi * 2 / 13.807 ≤ 0.456 := by
      rw [div_le_iff₀ (by norm_num)]; linarith [Real.pi_lt_d4]
    rw [muThree_def, muThree_def, ← mul_sub]
    calc Real.pi * (Real.sqrt u - Real.sqrt v)
        ≤ Real.pi * (2 * (m₂ : ℝ) / 13.807) := by gcongr
      _ = (Real.pi * 2 / 13.807) * (m₂ : ℝ) := by ring
      _ ≤ 0.456 * (m₂ : ℝ) := mul_le_mul_of_nonneg_right hpi (by positivity)
  have hexp_diff : Real.exp (muThree (m₁ + m₂) - muThree m₁) ≤ (8 / 5 : ℝ) ^ m₂ := by
    have he0456 : Real.exp 0.456 ≤ 8 / 5 := by
      have hb := (abs_sub_le_iff.mp (Real.exp_bound (x := (0.456 : ℝ)) (by norm_num) (n := 4)
        (by decide))).1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hb
      norm_num at hb; linarith
    calc Real.exp (muThree (m₁ + m₂) - muThree m₁)
        ≤ Real.exp (0.456 * (m₂ : ℝ)) := Real.exp_le_exp.mpr hmu_diff
      _ = Real.exp 0.456 ^ m₂ := by rw [mul_comm, Real.exp_nat_mul]
      _ ≤ (8 / 5 : ℝ) ^ m₂ := pow_le_pow_left₀ (Real.exp_pos _).le he0456 m₂
  have h8le : (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) ≤ (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow h8m1.le (by push_cast; linarith) (by norm_num)
  have h8_pos1 : 0 < (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos h8m1 _
  have h8_pos12 : 0 < (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos h8m12 _
  have hmain_R : 9 * (kCrankModCount 3 a 3 (m₁ + m₂) : ℝ) <
      9 * ((kCrankModCount 3 a 3 m₁ : ℝ) * (kCrankModCount 3 a 3 m₂ : ℝ)) := by
    have hrhs : 3 * (3 * (kCrankModCount 3 a 3 (m₁ + m₂) : ℝ)) <
        9.72 / (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) *
          (Real.exp (muThree m₁) * (8 / 5 : ℝ) ^ m₂) := by
      have hexp12 : Real.exp (muThree (m₁ + m₂)) ≤
          Real.exp (muThree m₁) * (8 / 5 : ℝ) ^ m₂ := by
        calc Real.exp (muThree (m₁ + m₂))
            = Real.exp (muThree m₁) * Real.exp (muThree (m₁ + m₂) - muThree m₁) := by
              rw [← Real.exp_add, add_sub_cancel]
          _ ≤ Real.exp (muThree m₁) * (8 / 5 : ℝ) ^ m₂ := by gcongr
      calc 3 * (3 * (kCrankModCount 3 a 3 (m₁ + m₂) : ℝ))
          < 3 * (3.24 / (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ) *
              Real.exp (muThree (m₁ + m₂))) := by linarith
        _ = 9.72 / (8 * ((m₁ + m₂ : ℕ) : ℝ) - 1) ^ (3 / 2 : ℝ) *
              Real.exp (muThree (m₁ + m₂)) := by ring
        _ ≤ 9.72 / (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree (m₁ + m₂)) := by gcongr
        _ ≤ 9.72 / (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) *
              (Real.exp (muThree m₁) * (8 / 5 : ℝ) ^ m₂) := by gcongr
    have hlhs : 9.72 / (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) *
          (Real.exp (muThree m₁) * (8 / 5 : ℝ) ^ m₂) <
        (3 * (kCrankModCount 3 a 3 m₁ : ℝ)) * (3 * (kCrankModCount 3 a 3 m₂ : ℝ)) := by
      have hpow_nn : 0 ≤ (8 / 5 : ℝ) ^ m₂ := by positivity
      calc 9.72 / (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) *
            (Real.exp (muThree m₁) * (8 / 5 : ℝ) ^ m₂)
          = (1.50 / (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree m₁)) *
              ((9.72 / 1.50) * (8 / 5 : ℝ) ^ m₂) := by ring
        _ ≤ (1.50 / (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree m₁)) *
              ((13 / 2 : ℝ) * (8 / 5 : ℝ) ^ m₂) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by norm_num) hpow_nn) (by positivity)
        _ < (3 * (kCrankModCount 3 a 3 m₁ : ℝ)) * (3 * (kCrankModCount 3 a 3 m₂ : ℝ)) := by
            have h1 : (1.50 / (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree m₁)) *
                ((13 / 2 : ℝ) * (8 / 5 : ℝ) ^ m₂) <
                (3 * (kCrankModCount 3 a 3 m₁ : ℝ)) * ((13 / 2 : ℝ) * (8 / 5 : ℝ) ^ m₂) :=
              mul_lt_mul_of_pos_right hB1 (by positivity)
            have h2 : (3 * (kCrankModCount 3 a 3 m₁ : ℝ)) * ((13 / 2 : ℝ) * (8 / 5 : ℝ) ^ m₂) ≤
                (3 * (kCrankModCount 3 a 3 m₁ : ℝ)) * (3 * (kCrankModCount 3 a 3 m₂ : ℝ)) :=
              mul_le_mul_of_nonneg_left hm2_lb (by
                have hpos :
                    0 < 1.50 / (8 * (m₁ : ℝ) - 1) ^ (3 / 2 : ℝ) * Real.exp (muThree m₁) := by
                  positivity
                linarith)
            exact h1.trans_le h2
    linarith
  have hR : (kCrankModCount 3 a 3 (m₁ + m₂) : ℝ) <
      (kCrankModCount 3 a 3 m₁ : ℝ) * (kCrankModCount 3 a 3 m₂ : ℝ) := by linarith
  exact_mod_cast hR

private def crankThreeTableVal (L3 L1 : List ℕ) (b : ℤ) (n : ℕ) : ℤ :=
  (L3.getD (42 - n) 0 : ℤ) + if n % 3 = 0 then b * (L1.getD (14 - n / 3) 0 : ℤ) else 0

private def finiteBoxOk : Bool :=
  let L3 := weightedPartitionRevList (fun _ ↦ 3) 42
  let L1 := weightedPartitionRevList (fun _ ↦ 1) 14
  [(-1 : ℤ), 2].all fun b ↦
    (List.range 22).all fun m₁ ↦
      (List.range 22).all fun m₂ ↦
        !(4 ≤ m₂ && m₂ ≤ m₁) ||
          decide (3 * crankThreeTableVal L3 L1 b (m₁ + m₂) <
            crankThreeTableVal L3 L1 b m₁ * crankThreeTableVal L3 L1 b m₂)

private theorem finiteBoxOk_eq : finiteBoxOk = true := by decide

private lemma crankThreeTableVal_eq (a : ℤ) {n : ℕ} (hn : n ≤ 42) :
    3 * kCrankModCount 3 a 3 n =
      crankThreeTableVal (weightedPartitionRevList (fun _ ↦ 3) 42)
        (weightedPartitionRevList (fun _ ↦ 1) 14) (if (3 : ℤ) ∣ a then 2 else -1) n := by
  rw [kCrankModCount_three_three, crankThreeTableVal]
  have hL3 : (weightedPartitionRevList (fun _ ↦ 3) 42).getD (42 - n) 0 =
      coloredPartitionCount 3 n := by
    rw [(weightedPartitionRevList_spec (fun _ ↦ 3) 42).2 (42 - n) (by omega),
      coloredPartitionCount_eq_weightedPartitionCount, show 42 - (42 - n) = n by omega]
  rw [hL3]
  by_cases hd : 3 ∣ n
  · have hm0 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
    have hL1 : (weightedPartitionRevList (fun _ ↦ 1) 14).getD (14 - n / 3) 0 =
        coloredPartitionCount 1 (n / 3) := by
      rw [(weightedPartitionRevList_spec (fun _ ↦ 1) 14).2 (14 - n / 3) (by omega),
        coloredPartitionCount_eq_weightedPartitionCount, show 14 - (14 - n / 3) = n / 3 by omega]
    simp only [hd, hm0, ↓reduceIte, hL1]
  · have hm0 : n % 3 ≠ 0 := fun h ↦ hd (Nat.dvd_of_mod_eq_zero h)
    simp [hd, hm0]

private lemma kCrankModCount_three_log_subadd_three_finite (a : ℤ) {m₁ m₂ : ℕ} (hm2 : 4 ≤ m₂)
    (hm12 : m₂ ≤ m₁) (hm1 : m₁ ≤ 21) :
    kCrankModCount 3 a 3 m₁ * kCrankModCount 3 a 3 m₂ > kCrankModCount 3 a 3 (m₁ + m₂) := by
  set b : ℤ := if (3 : ℤ) ∣ a then 2 else -1
  have hb : b ∈ [(-1 : ℤ), 2] := by dsimp [b]; split_ifs <;> simp
  have htrue := List.all_eq_true.mp finiteBoxOk_eq b hb
  have h1 := List.all_eq_true.mp htrue m₁ (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 m₂ (List.mem_range.mpr (by omega))
  simp only [hm2, hm12, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at h2
  rw [← crankThreeTableVal_eq a (by omega : m₁ + m₂ ≤ 42),
    ← crankThreeTableVal_eq a (by omega : m₁ ≤ 42),
    ← crankThreeTableVal_eq a (by omega : m₂ ≤ 42)] at h2
  change 3 * (3 * kCrankModCount 3 a 3 (m₁ + m₂)) <
    (3 * kCrankModCount 3 a 3 m₁) * (3 * kCrankModCount 3 a 3 m₂) at h2
  rw [show (3 * kCrankModCount 3 a 3 m₁) * (3 * kCrankModCount 3 a 3 m₂) =
      9 * (kCrankModCount 3 a 3 m₁ * kCrankModCount 3 a 3 m₂) by ring,
    show 3 * (3 * kCrankModCount 3 a 3 (m₁ + m₂)) =
      9 * kCrankModCount 3 a 3 (m₁ + m₂) by ring] at h2
  omega

/-- Theorem `\ref{ineq-sum}` (`main.tex:286–294, 1549–1576`), `c = 3` case: for any `a : ℤ` and
all `n₁, n₂ ≥ 4`, $M_3(a, 3; n_1) M_3(a, 3; n_2) > M_3(a, 3; n_1 + n_2)$. -/
theorem kCrankModCount_three_log_subadd_three (a : ℤ) {n₁ n₂ : ℕ} (hn1 : 4 ≤ n₁) (hn2 : 4 ≤ n₂) :
    kCrankModCount 3 a 3 n₁ * kCrankModCount 3 a 3 n₂ > kCrankModCount 3 a 3 (n₁ + n₂) := by
  suffices hmain : ∀ {m₁ m₂ : ℕ}, 4 ≤ m₂ → m₂ ≤ m₁ →
      kCrankModCount 3 a 3 m₁ * kCrankModCount 3 a 3 m₂ > kCrankModCount 3 a 3 (m₁ + m₂) by
    rcases le_total n₂ n₁ with hle | hle
    · exact hmain hn2 hle
    · rw [mul_comm, add_comm]; exact hmain hn1 hle
  intro m₁ m₂ hm2 hm12
  by_cases hm2_22 : 22 ≤ m₂
  · exact kCrankModCount_three_log_subadd_three_ge22 a hm12 hm2_22
  · by_cases hm1_22 : 22 ≤ m₁
    · exact kCrankModCount_three_log_subadd_three_mixed a hm1_22 hm2 (by omega)
    · exact kCrankModCount_three_log_subadd_three_finite a hm2 hm12 (by omega)

/-- Theorem `\ref{ineq-sum}` (`main.tex:286–294`): for odd `c ≥ 4` with `n₁, n₂ ≥ thresholdMc c`,
or for `c = 3` with `n₁, n₂ ≥ 4`, $M_3(a, c; n_1) M_3(a, c; n_2) > M_3(a, c; n_1 + n_2)$. -/
theorem kCrankModCount_three_log_subadd {c n₁ n₂ : ℕ} (a : ℤ)
    (h : (Odd c ∧ 4 ≤ c ∧ thresholdMc c ≤ (n₁ : ℝ) ∧ thresholdMc c ≤ (n₂ : ℝ)) ∨
      (c = 3 ∧ 4 ≤ n₁ ∧ 4 ≤ n₂)) :
    kCrankModCount 3 a c n₁ * kCrankModCount 3 a c n₂ > kCrankModCount 3 a c (n₁ + n₂) := by
  rcases h with ⟨hc_odd, hc4, hn1, hn2⟩ | ⟨rfl, hn1, hn2⟩
  · have hc5 : 5 ≤ c := by obtain ⟨k, rfl⟩ := hc_odd; omega
    exact kCrankModCount_three_log_subadd_large hc_odd hc5 a hn1 hn2
  · exact kCrankModCount_three_log_subadd_three a hn1 hn2

end Papers.arxiv_2304_06316
