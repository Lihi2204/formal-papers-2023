module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Senping Luo, Juncheng Wei, "On lattice
   hexagonal crystallization for non-monotone potentials", arXiv:2302.05042,
   https://arxiv.org/abs/2302.05042, DOI: https://doi.org/10.1063/5.0200485. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05042.Defs
public import Papers.arxiv_2302_05042.VerticalLineZeros
public import Papers.arxiv_2302_05042.VerticalLineRb
public import Papers.arxiv_2302_05042.VerticalLineRcBounds
public import Papers.arxiv_2302_05042.VerticalLineRc
public import Papers.arxiv_2302_05042.VerticalLineRdSums
public import Papers.arxiv_2302_05042.VerticalLineRd
public import Papers.arxiv_2302_05042.VerticalLineRaSums

import PaperLib.NumberTheory.ModularForms.JacobiTheta.DerivativeBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 4 Literal Errata Counterexamples

This module formalizes explicit genuine-carrier counterexamples to all Section 4 literal errata
in `arXiv:2302.05042v1` (except the second error bound of Lemma 4.13, which is formalized as
`lemma413_second_counterexample` in `VerticalLineRcMoments`) under standard Lean axioms.

## Source correspondence

- `Lattice-Hex-2023-02-09.tex` (`arXiv:2302.05042v1`):
  - Section 4.1: `\label{Lemma46}` (`lemma46_counterexample`),
    `\label{Lemma45}` (`lemma45_counterexample`), `\label{Lemma44}` (`lemma44_counterexample`),
    `\label{Lemma43}` (`lemma43_counterexample`).
  - Section 4.2: `\label{Lemma412}` (`lemma412_counterexample`),
    `\label{Lemma411}` (`lemma411_counterexample`),
    `\label{Lemma410}` (`lemma410_counterexample`).
  - Section 4.3: `\label{Lemma425}` (`lemma425_counterexample`),
    `\label{Lemma426}` (`lemma426_counterexample`),
    `\label{Lemma421}` (`lemma421_counterexample`).
  - Section 4.4: `\label{Lemma433}` (`lemma433_counterexample`),
    `\label{Lemma430}` (`lemma430_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05042

open Filter Set Topology
open scoped Real UpperHalfPlane

/-! ### 1. Numerical Exponential Helpers -/

private lemma exp_neg_pi_mul_lt_d6 (c B : ℝ) (k : ℕ) (hc : 0 ≤ c) (hk : 1 ≤ k)
    (hpoly : ((∑ i ∈ Finset.range 8, ((3.141592 : ℝ) * c / k) ^ i /
        (i.factorial : ℝ))⁻¹) ^ k < B) :
    Real.exp (-Real.pi * c) < B := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hsum_le := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (3.141592 : ℝ) * c / k) 8
  have hsum_pos : 0 < ∑ i ∈ Finset.range 8,
      ((3.141592 : ℝ) * c / k) ^ i / (i.factorial : ℝ) :=
    Finset.sum_pos' (fun i _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (by omega), by norm_num⟩
  have hinv : Real.exp (-((3.141592 : ℝ) * c / k)) ≤
      (∑ i ∈ Finset.range 8, ((3.141592 : ℝ) * c / k) ^ i / (i.factorial : ℝ))⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hsum_pos hsum_le
  have hpow : Real.exp (-((3.141592 : ℝ) * c)) = (Real.exp (-((3.141592 : ℝ) * c / k))) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp [hk0]
  have hpi : (3.141592 : ℝ) ≤ Real.pi := Real.pi_gt_d6.le
  calc Real.exp (-Real.pi * c)
    _ ≤ Real.exp (-((3.141592 : ℝ) * c)) := Real.exp_le_exp.mpr (by nlinarith)
    _ = (Real.exp (-((3.141592 : ℝ) * c / k))) ^ k := hpow
    _ ≤ ((∑ i ∈ Finset.range 8, ((3.141592 : ℝ) * c / k) ^ i /
          (i.factorial : ℝ))⁻¹) ^ k :=
        pow_le_pow_left₀ (Real.exp_pos _).le hinv k
    _ < B := hpoly

private lemma exp_neg_pi_mul_gt_d6 (c B : ℝ) (k : ℕ) (hc : 0 ≤ c) (hk : 1 ≤ k)
    (hx : (3.141593 : ℝ) * c / k ≤ 1)
    (hpoly : B < (((∑ i ∈ Finset.range 8, ((3.141593 : ℝ) * c / k) ^ i /
        (i.factorial : ℝ)) + ((3.141593 : ℝ) * c / k) ^ 8 * 9 /
          ((Nat.factorial 8 : ℝ) * 8))⁻¹) ^ k) :
    B < Real.exp (-Real.pi * c) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hx0 : 0 ≤ (3.141593 : ℝ) * c / k := by positivity
  have hexp_le : Real.exp ((3.141593 : ℝ) * c / k) ≤
      (∑ i ∈ Finset.range 8, ((3.141593 : ℝ) * c / k) ^ i / (i.factorial : ℝ)) +
        ((3.141593 : ℝ) * c / k) ^ 8 * 9 / ((Nat.factorial 8 : ℝ) * 8) := by
    have h0 := Real.exp_bound' hx0 hx (n := 8) (by norm_num)
    norm_num at h0 ⊢; exact h0
  have hinv : ((∑ i ∈ Finset.range 8, ((3.141593 : ℝ) * c / k) ^ i / (i.factorial : ℝ)) +
      ((3.141593 : ℝ) * c / k) ^ 8 * 9 / ((Nat.factorial 8 : ℝ) * 8))⁻¹ ≤
      Real.exp (-((3.141593 : ℝ) * c / k)) := by
    rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) hexp_le
  have hpow : Real.exp (-((3.141593 : ℝ) * c)) = (Real.exp (-((3.141593 : ℝ) * c / k))) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp [hk0]
  have hpi : Real.pi ≤ 3.141593 := Real.pi_lt_d6.le
  calc B < _ := hpoly
    _ ≤ (Real.exp (-((3.141593 : ℝ) * c / k))) ^ k := pow_le_pow_left₀ (by positivity) hinv k
    _ = Real.exp (-((3.141593 : ℝ) * c)) := hpow.symm
    _ ≤ Real.exp (-Real.pi * c) := Real.exp_le_exp.mpr (by nlinarith)

private lemma exp_neg_11pi_div_30_lt : Real.exp (-Real.pi * (11 / 30 : ℝ)) < 0.316031 :=
  exp_neg_pi_mul_lt_d6 (11 / 30) 0.316031 2 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma exp_neg_11pi_div_30_gt : (0.316030 : ℝ) < Real.exp (-Real.pi * (11 / 30 : ℝ)) :=
  exp_neg_pi_mul_gt_d6 (11 / 30) 0.316030 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma exp_neg_6pi_div_5_lt : Real.exp (-Real.pi * (6 / 5 : ℝ)) < 0.0230548 :=
  exp_neg_pi_mul_lt_d6 (6 / 5) 0.0230548 4 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma exp_neg_6pi_div_5_gt : (0.0230540 : ℝ) < Real.exp (-Real.pi * (6 / 5 : ℝ)) :=
  exp_neg_pi_mul_gt_d6 (6 / 5) 0.0230540 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma exp_neg_3pi_div_2_lt : Real.exp (-Real.pi * (3 / 2 : ℝ)) < 0.00898361 :=
  exp_neg_pi_mul_lt_d6 (3 / 2) 0.00898361 5 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma exp_neg_3pi_div_2_gt : (0.00898328 : ℝ) < Real.exp (-Real.pi * (3 / 2 : ℝ)) :=
  exp_neg_pi_mul_gt_d6 (3 / 2) 0.00898328 5 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma exp_neg_39pi_div_10_gt : (4.7745e-6 : ℝ) < Real.exp (-Real.pi * (39 / 10 : ℝ)) :=
  exp_neg_pi_mul_gt_d6 (39 / 10) 4.7745e-6 14 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma exp_neg_39pi_div_10_lt : Real.exp (-Real.pi * (39 / 10 : ℝ)) < 4.7749e-6 :=
  exp_neg_pi_mul_lt_d6 (39 / 10) 4.7749e-6 14 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma exp_neg_24pi_div_5_gt : (2.824e-7 : ℝ) < Real.exp (-Real.pi * (24 / 5 : ℝ)) := by
  have h1 : Real.exp (-Real.pi * (24 / 5 : ℝ)) = Real.exp (-Real.pi * (6 / 5 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h0 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.0230540) exp_neg_6pi_div_5_gt.le 4
  linarith [show (2.824e-7 : ℝ) < (0.0230540 : ℝ) ^ 4 by norm_num]
private lemma exp_neg_24pi_div_5_lt : Real.exp (-Real.pi * (24 / 5 : ℝ)) < 2.826e-7 := by
  have h1 : Real.exp (-Real.pi * (24 / 5 : ℝ)) = Real.exp (-Real.pi * (6 / 5 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h0 := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_6pi_div_5_lt.le 4
  linarith [show (0.0230548 : ℝ) ^ 4 < 2.826e-7 by norm_num]
private lemma exp_neg_pi_lt : Real.exp (-Real.pi) < 0.0432143 := by
  simpa only [mul_one] using exp_neg_pi_mul_lt_d6 1 0.0432143 4 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma exp_neg_pi_gt : (0.0432138 : ℝ) < Real.exp (-Real.pi) := by
  simpa only [mul_one] using exp_neg_pi_mul_gt_d6 1 0.0432138 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma exp_neg_5pi_div_4_lt : Real.exp (-Real.pi * (5 / 4 : ℝ)) < 0.0197036 :=
  exp_neg_pi_mul_lt_d6 (5 / 4) 0.0197036 4 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma exp_neg_5pi_div_4_gt : (0.0197028 : ℝ) < Real.exp (-Real.pi * (5 / 4 : ℝ)) :=
  exp_neg_pi_mul_gt_d6 (5 / 4) 0.0197028 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma exp_neg_13pi_div_4_lt : Real.exp (-Real.pi * (13 / 4 : ℝ)) < 3.6796e-5 :=
  exp_neg_pi_mul_lt_d6 (13 / 4) 3.6796e-5 12 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma exp_neg_13pi_div_4_gt : (3.6793e-5 : ℝ) < Real.exp (-Real.pi * (13 / 4 : ℝ)) :=
  exp_neg_pi_mul_gt_d6 (13 / 4) 3.6793e-5 12 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
private lemma exp_neg_4pi_lt : Real.exp (-4 * Real.pi) < 3.4876e-6 := by
  have h1 : Real.exp (-4 * Real.pi) = Real.exp (-Real.pi) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h0 := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_lt.le 4
  linarith [show (0.0432143 : ℝ) ^ 4 < 3.4876e-6 by norm_num]
private lemma exp_neg_4pi_gt : (3.4872e-6 : ℝ) < Real.exp (-4 * Real.pi) := by
  have h1 : Real.exp (-4 * Real.pi) = Real.exp (-Real.pi) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h0 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.0432138) exp_neg_pi_gt.le 4
  linarith [show (3.4872e-6 : ℝ) < (0.0432138 : ℝ) ^ 4 by norm_num]

private lemma six_fifths_one_mem_regionRb : ((6 / 5 : ℝ), (1 : ℝ)) ∈ regionRb :=
  (mem_regionRb_iff (6 / 5, 1)).mpr ⟨by norm_num, by norm_num, by norm_num⟩

private lemma sqrt_three_lt_two : Real.sqrt 3 < 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma six_fifths_one_mem_regionRd : ((6 / 5 : ℝ), (1 : ℝ)) ∈ regionRd :=
  (mem_regionRd_iff (6 / 5, 1)).mpr ⟨by norm_num, by linarith [sqrt_three_lt_two], by norm_num⟩

private lemma one_one_mem_regionRa : ((1 : ℝ), (1 : ℝ)) ∈ regionRa :=
  (mem_regionRa_iff (1, 1)).mpr ⟨le_rfl, by norm_num, by linarith [sqrt_three_lt_two], le_rfl⟩

/-! ### 2. Shared `tsum_prod_symm_split` Upper Bound at $y = 1$ -/

private lemma rdQ_pow_mul_exp_le_two_fifths {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {q : ℝ} (hq : 0 ≤ q) :
    q ^ d * Real.exp (-Real.pi * (2 / 5 : ℝ) * q) ≤ 0.78 := by
  have hc : 0 < 2 * Real.pi / 5 := by positivity
  have hpi : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hpi_lb : 2 * (3.1415 : ℝ) / 5 ≤ 2 * Real.pi / 5 := by linarith
  have hmax := pow_mul_exp_neg_le d hd1 (mul_nonneg hc.le hq)
  have hmax' : (2 * Real.pi / 5) ^ d * (q ^ d * Real.exp (-Real.pi * (2 / 5 : ℝ) * q)) ≤
      (d : ℝ) ^ d * Real.exp (-(d : ℝ)) := by
    simpa [mul_pow, mul_assoc, show -((2 * Real.pi / 5) * q) = -Real.pi * (2 / 5 : ℝ) * q by ring]
      using hmax
  rw [← le_div_iff₀' (pow_pos hc d)] at hmax'
  have he1 : Real.exp (-1) < 2 / 5 := Real.exp_neg_one_lt_d9.trans (by norm_num)
  have he2 : Real.exp (-2) < 1 / 7 := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.exp_neg, ← one_div,
      one_div_lt (Real.exp_pos _) (by norm_num)]
    have hs : (1 / (1 / 7 : ℝ)) < ∑ i ∈ Finset.range 6, ((2 : ℕ) : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hs.trans_le (Real.sum_le_exp_of_nonneg (by positivity) 6)
  have hfin (C : ℝ) (hC0 : 0 ≤ C) (hC : (d : ℝ) ^ d * Real.exp (-(d : ℝ)) ≤ C)
      (hnum : C / (2 * 3.1415 / 5) ^ d ≤ 0.78) :
      q ^ d * Real.exp (-Real.pi * (2 / 5 : ℝ) * q) ≤ 0.78 :=
    hmax'.trans ((div_le_div_of_nonneg_right hC (by positivity)).trans
      ((div_le_div_of_nonneg_left hC0 (by positivity)
        (pow_le_pow_left₀ (by positivity) hpi_lb d)).trans hnum))
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
  · exact hfin (2 / 5) (by norm_num) (by norm_num; linarith) (by norm_num)
  · exact hfin (4 / 7) (by norm_num) (by norm_num; linarith) (by norm_num)
  · have he3 : Real.exp (-3) < 2 / 35 := by
      rw [show (-3 : ℝ) = -2 + -1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (-1), Real.exp_pos (-2)]
    exact hfin (54 / 35) (by norm_num) (by norm_num; linarith) (by norm_num)

private lemma rdQ_pow_mul_exp_le_three_fifths {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {α q : ℝ} (hα : 1 ≤ α) (hq : 0 ≤ q) :
    q ^ d * Real.exp (-Real.pi * α * q) ≤
      (0.78 : ℝ) * Real.exp (-Real.pi * (3 / 5 : ℝ) * q) := by
  have hα_split : Real.exp (-Real.pi * α * q) ≤
      Real.exp (-Real.pi * (2 / 5 : ℝ) * q) * Real.exp (-Real.pi * (3 / 5 : ℝ) * q) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hlin : Real.pi * 1 * q ≤ Real.pi * α * q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα Real.pi_pos.le) hq
    linarith
  calc q ^ d * Real.exp (-Real.pi * α * q)
    _ ≤ q ^ d * (Real.exp (-Real.pi * (2 / 5 : ℝ) * q) *
          Real.exp (-Real.pi * (3 / 5 : ℝ) * q)) :=
        mul_le_mul_of_nonneg_left hα_split (pow_nonneg hq d)
    _ = (q ^ d * Real.exp (-Real.pi * (2 / 5 : ℝ) * q)) *
          Real.exp (-Real.pi * (3 / 5 : ℝ) * q) := by ring
    _ ≤ 0.78 * Real.exp (-Real.pi * (3 / 5 : ℝ) * q) :=
        mul_le_mul_of_nonneg_right (rdQ_pow_mul_exp_le_two_fifths hd1 hd3 hq) (Real.exp_pos _).le

private lemma add_pow_le_four_mul {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ d ≤ 4 * (a ^ d + b ^ d) := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
  · linarith
  · nlinarith [sq_nonneg (a - b)]
  · nlinarith [sq_nonneg (a - b), mul_nonneg ha hb]

private lemma tsum_rdQ_tail_y1_le {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) {α : ℝ} (hα : 1 ≤ α) :
    2 * (∑' k : ℕ, rdQ 0 ((k + 3 : ℕ) : ℤ) 1 ^ d *
        Real.exp (-Real.pi * α * rdQ 0 ((k + 3 : ℕ) : ℤ) 1)) +
      4 * (∑' k : ℕ, rdQ 1 ((k + 2 : ℕ) : ℤ) 1 ^ d *
        Real.exp (-Real.pi * α * rdQ 1 ((k + 2 : ℕ) : ℤ) 1)) +
      2 * (∑' m : ℤ,
        (if m = -1 then 0 else rdQ 2 m 1 ^ d * Real.exp (-Real.pi * α * rdQ 2 m 1))) +
      2 * (∑' k : ℕ, ∑' m : ℤ, rdQ ((k + 3 : ℕ) : ℤ) m 1 ^ d *
        Real.exp (-Real.pi * α * rdQ ((k + 3 : ℕ) : ℤ) m 1)) ≤ 0.00035 := by
  have hα_pos : 0 < α := by linarith
  have hs_full := summable_rdQ_pow_mul_exp d hα_pos one_pos
  obtain ⟨hs_row, hs_col⟩ := (summable_prod_of_nonneg fun p ↦
    mul_nonneg (pow_nonneg (rdQ_nonneg _ _ one_pos) d) (Real.exp_pos _).le).mp hs_full
  have hs0 : Summable fun k : ℕ ↦ rdQ 0 ((k + 3 : ℕ) : ℤ) 1 ^ d *
      Real.exp (-Real.pi * α * rdQ 0 ((k + 3 : ℕ) : ℤ) 1) :=
    (summable_int_add (hs_row 0) 3).congr fun k ↦ by push_cast; rfl
  have hT0 : ∑' k : ℕ, rdQ 0 ((k + 3 : ℕ) : ℤ) 1 ^ d *
      Real.exp (-Real.pi * α * rdQ 0 ((k + 3 : ℕ) : ℤ) 1) ≤
      0.78 * (0.044 : ℝ) ^ 5 / (1 - (0.044 : ℝ) ^ 2) := by
    have hg : Summable fun k : ℕ ↦ (0.78 * (0.044 : ℝ) ^ 5) * ((0.044 : ℝ) ^ 2) ^ k :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    refine (hs0.tsum_le_tsum (fun k ↦ ?_) hg).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; ring)
    refine (rdQ_pow_mul_exp_le_three_fifths hd1 hd3 hα (rdQ_nonneg _ _ one_pos)).trans ?_
    rw [show (0.78 : ℝ) * (0.044 : ℝ) ^ 5 * ((0.044 : ℝ) ^ 2) ^ k =
      0.78 * ((0.044 : ℝ) ^ (5 + 2 * k)) by rw [pow_add, pow_mul]; ring]
    refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (by rw [mul_assoc])).trans
      (exp_neg_pi_mul_nat_lt (5 + 2 * k) (c := (3 / 5 : ℝ) * rdQ 0 ((k + 3 : ℕ) : ℤ) 1) ?_))
      (by norm_num)
    rw [rdQ_apply]; push_cast; nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
  have hs1 : Summable fun k : ℕ ↦ rdQ 1 ((k + 2 : ℕ) : ℤ) 1 ^ d *
      Real.exp (-Real.pi * α * rdQ 1 ((k + 2 : ℕ) : ℤ) 1) :=
    (summable_int_add (hs_row 1) 2).congr fun k ↦ by push_cast; rfl
  have hT1 : ∑' k : ℕ, rdQ 1 ((k + 2 : ℕ) : ℤ) 1 ^ d *
      Real.exp (-Real.pi * α * rdQ 1 ((k + 2 : ℕ) : ℤ) 1) ≤
      0.78 * (0.044 : ℝ) ^ 4 / (1 - (0.044 : ℝ) ^ 3) := by
    have hg : Summable fun k : ℕ ↦ (0.78 * (0.044 : ℝ) ^ 4) * ((0.044 : ℝ) ^ 3) ^ k :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    refine (hs1.tsum_le_tsum (fun k ↦ ?_) hg).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; ring)
    refine (rdQ_pow_mul_exp_le_three_fifths hd1 hd3 hα (rdQ_nonneg _ _ one_pos)).trans ?_
    rw [show (0.78 : ℝ) * (0.044 : ℝ) ^ 4 * ((0.044 : ℝ) ^ 3) ^ k =
      0.78 * ((0.044 : ℝ) ^ (4 + 3 * k)) by rw [pow_add, pow_mul]; ring]
    refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (by rw [mul_assoc])).trans
      (exp_neg_pi_mul_nat_lt (4 + 3 * k) (c := (3 / 5 : ℝ) * rdQ 1 ((k + 2 : ℕ) : ℤ) 1) ?_))
      (by norm_num)
    rw [rdQ_apply]; push_cast; nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
  have hT2m : ∑' m : ℤ,
      (if m = -1 then 0 else rdQ 2 m 1 ^ d * Real.exp (-Real.pi * α * rdQ 2 m 1)) ≤
      2 * (0.78 * (0.044 : ℝ) ^ 3 / (1 - 0.044)) := by
    let phi : ℤ → ℝ := fun m ↦
      if m = 0 then 0 else (4 + (m : ℝ) ^ 2) ^ d * Real.exp (-Real.pi * α * (4 + (m : ℝ) ^ 2))
    have heq_phi : ∑' m : ℤ,
        (if m = -1 then 0 else rdQ 2 m 1 ^ d * Real.exp (-Real.pi * α * rdQ 2 m 1)) =
        ∑' m : ℤ, phi m := by
      rw [← (Equiv.subRight (1 : ℤ)).tsum_eq]; refine tsum_congr fun m ↦ ?_
      simp only [phi, Equiv.subRight_apply]
      by_cases hm : m = 0
      · subst hm; simp
      · have hne : m - 1 ≠ -1 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hm), rdQ_apply]; simp; norm_num
    have hs_phi : Summable phi := by
      have hs_sub : Summable fun m : ℤ ↦
          rdQ 2 (m - 1) 1 ^ d * Real.exp (-Real.pi * α * rdQ 2 (m - 1) 1) :=
        (hs_row 2).comp_injective (Equiv.subRight (1 : ℤ)).injective
      refine Summable.of_nonneg_of_le (fun m ↦ by dsimp [phi]; split_ifs <;> positivity)
        (fun m ↦ ?_) hs_sub
      dsimp only [phi]; split_ifs
      · exact mul_nonneg (pow_nonneg (rdQ_nonneg _ _ one_pos) d) (Real.exp_pos _).le
      · rw [rdQ_apply]; push_cast; exact le_of_eq (by ring_nf)
    have hphi_even : ∀ m : ℤ, phi (-m) = phi m := fun m ↦ by
      dsimp only [phi]
      by_cases hm : m = 0
      · subst hm; simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (neg_ne_zero.mpr hm)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]; simp
    have hs_nat : Summable fun k : ℕ ↦ phi ((k + 1 : ℕ) : ℤ) :=
      (summable_int_add hs_phi 1).congr fun k ↦ by push_cast; rfl
    have hphi_split : ∑' m : ℤ, phi m = 2 * ∑' k : ℕ, phi ((k + 1 : ℕ) : ℤ) := by
      have h0 := tsum_int_eq_zero_add_two_mul_tsum_pnat hphi_even hs_phi
      rw [show phi 0 = 0 by simp [phi], zero_add,
        tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ phi (k : ℤ))] at h0
      rw [h0]; push_cast; ring
    have hg : Summable fun k : ℕ ↦ (0.78 * (0.044 : ℝ) ^ 3) * (0.044 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_nat : ∑' k : ℕ, phi ((k + 1 : ℕ) : ℤ) ≤ 0.78 * (0.044 : ℝ) ^ 3 / (1 - 0.044) := by
      refine (hs_nat.tsum_le_tsum (fun k ↦ ?_) hg).trans_eq
        (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring)
      dsimp only [phi]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by positivity))]
      refine (rdQ_pow_mul_exp_le_three_fifths hd1 hd3 hα (by positivity)).trans ?_
      rw [show (0.78 : ℝ) * (0.044 : ℝ) ^ 3 * (0.044 : ℝ) ^ k =
        0.78 * (0.044 : ℝ) ^ (3 + k) by rw [pow_add]; ring]
      refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (by rw [mul_assoc])).trans
        (exp_neg_pi_mul_nat_lt (3 + k)
          (c := (3 / 5 : ℝ) * (4 + (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2)) ?_)) (by norm_num)
      push_cast; nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
    rw [heq_phi, hphi_split]; exact mul_le_mul_of_nonneg_left hle_nat zero_le_two
  have hs_n3 : Summable fun k : ℕ ↦
      ∑' m : ℤ, rdQ ((k + 3 : ℕ) : ℤ) m 1 ^ d *
        Real.exp (-Real.pi * α * rdQ ((k + 3 : ℕ) : ℤ) m 1) :=
    (summable_int_add hs_col 3).congr fun k ↦ by push_cast; rfl
  have hT3 : ∑' k : ℕ, ∑' m : ℤ, rdQ ((k + 3 : ℕ) : ℤ) m 1 ^ d *
      Real.exp (-Real.pi * α * rdQ ((k + 3 : ℕ) : ℤ) m 1) ≤
      (4 * 0.78 * 1.35 * (0.044 : ℝ) ^ 5 / (1 - (0.044 : ℝ) ^ 3) +
        4 * 0.78 * 1.35 * (0.044 : ℝ) ^ 9 / (1 - (0.044 : ℝ) ^ 6)) := by
    let maj : ℕ → ℝ := fun k ↦
      4 * 0.78 * 1.35 * (0.044 : ℝ) ^ (5 + 3 * k) + 4 * 0.78 * 1.35 * (0.044 : ℝ) ^ (9 + 6 * k)
    have ha : Summable fun k : ℕ ↦
        (4 * 0.78 * 1.35 * (0.044 : ℝ) ^ 5) * ((0.044 : ℝ) ^ 3) ^ k :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    have hb : Summable fun k : ℕ ↦
        (4 * 0.78 * 1.35 * (0.044 : ℝ) ^ 9) * ((0.044 : ℝ) ^ 6) ^ k :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    have hmaj_sum : Summable maj :=
      (ha.add hb).congr fun k ↦ by dsimp [maj]; rw [pow_add, pow_add, pow_mul, pow_mul]; ring
    have hrow_maj : ∀ k : ℕ,
        ∑' m : ℤ, rdQ ((k + 3 : ℕ) : ℤ) m 1 ^ d *
          Real.exp (-Real.pi * α * rdQ ((k + 3 : ℕ) : ℤ) m 1) ≤ maj k := by
      intro k; let a : ℝ := (((k + 3 : ℕ) : ℤ) : ℝ) ^ 2; have ha_nn : 0 ≤ a := sq_nonneg _
      have ha_k : (9 + 6 * (k : ℝ)) ≤ a := by
        dsimp [a]; push_cast; nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
      have hs_b := summable_shift_three_fifths_exp (((k + 3 : ℕ) : ℝ) / 2)
      let C₁ : ℝ := 4 * 0.78 * (0.044 : ℝ) ^ (5 + 3 * k)
      let C₂ : ℝ := 4 * 0.78 * (0.044 : ℝ) ^ (9 + 6 * k)
      have hterm_m : ∀ m : ℤ,
          rdQ ((k + 3 : ℕ) : ℤ) m 1 ^ d *
            Real.exp (-Real.pi * α * rdQ ((k + 3 : ℕ) : ℤ) m 1) ≤
          (C₁ + C₂) * Real.exp (-Real.pi * (3 / 5 : ℝ) *
            ((m : ℝ) + ((k + 3 : ℕ) : ℝ) / 2) ^ 2) := by
        intro m; let b : ℝ := ((m : ℝ) + ((k + 3 : ℕ) : ℝ) / 2) ^ 2
        have hb_nn : 0 ≤ b := sq_nonneg _
        have hq : rdQ ((k + 3 : ℕ) : ℤ) m 1 = a + b := by
          rw [rdQ_apply]; dsimp [a, b]; push_cast; ring
        have hexp_ab : Real.exp (-Real.pi * α * (a + b)) =
            Real.exp (-Real.pi * α * a) * Real.exp (-Real.pi * α * b) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp_b35 : Real.exp (-Real.pi * α * b) ≤ Real.exp (-Real.pi * (3 / 5 : ℝ) * b) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : (3 / 5 : ℝ) * b ≤ α * b := mul_le_mul_of_nonneg_right (by linarith) hb_nn
          nlinarith [Real.pi_pos]
        have hexp_a_lt : Real.exp (-Real.pi * (3 / 5 : ℝ) * a) ≤ (0.044 : ℝ) ^ (5 + 3 * k) :=
          (Real.exp_le_exp.mpr (by rw [mul_assoc])).trans
            (exp_neg_pi_mul_nat_lt (5 + 3 * k) (c := (3 / 5 : ℝ) * a) (by push_cast; linarith))
        have hexp_a_full : Real.exp (-Real.pi * α * a) ≤ (0.044 : ℝ) ^ (9 + 6 * k) :=
          (Real.exp_le_exp.mpr (by rw [mul_assoc])).trans
            (exp_neg_pi_mul_nat_lt (9 + 6 * k) (c := α * a) (by push_cast; nlinarith))
        have ha_d := (rdQ_pow_mul_exp_le_three_fifths hd1 hd3 hα ha_nn).trans
          (mul_le_mul_of_nonneg_left hexp_a_lt (by norm_num))
        have hb_d := rdQ_pow_mul_exp_le_three_fifths hd1 hd3 hα hb_nn
        rw [hq, hexp_ab]
        calc (a + b) ^ d * (Real.exp (-Real.pi * α * a) * Real.exp (-Real.pi * α * b))
          _ ≤ 4 * (a ^ d + b ^ d) *
                (Real.exp (-Real.pi * α * a) * Real.exp (-Real.pi * α * b)) :=
              mul_le_mul_of_nonneg_right (add_pow_le_four_mul hd1 hd3 ha_nn hb_nn) (by positivity)
          _ = 4 * (a ^ d * Real.exp (-Real.pi * α * a)) * Real.exp (-Real.pi * α * b) +
                4 * Real.exp (-Real.pi * α * a) * (b ^ d * Real.exp (-Real.pi * α * b)) := by ring
          _ ≤ 4 * (0.78 * (0.044 : ℝ) ^ (5 + 3 * k)) * Real.exp (-Real.pi * (3 / 5 : ℝ) * b) +
                4 * (0.044 : ℝ) ^ (9 + 6 * k) * (0.78 * Real.exp (-Real.pi * (3 / 5 : ℝ) * b)) :=
              add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left ha_d (by norm_num)) hexp_b35
                (Real.exp_pos _).le (by positivity))
                (mul_le_mul (mul_le_mul_of_nonneg_left hexp_a_full (by norm_num)) hb_d
                  (by positivity) (by positivity))
          _ = (C₁ + C₂) * Real.exp (-Real.pi * (3 / 5 : ℝ) * b) := by dsimp only [C₁, C₂]; ring
      have htsum_m := (hs_row ((k + 3 : ℕ) : ℤ)).tsum_le_tsum hterm_m (hs_b.mul_left (C₁ + C₂))
      rw [tsum_mul_left] at htsum_m
      have hC_nn : 0 ≤ C₁ + C₂ := by dsimp [C₁, C₂]; positivity
      exact htsum_m.trans ((mul_le_mul_of_nonneg_left
        (tsum_shift_three_fifths_exp_le (((k + 3 : ℕ) : ℝ) / 2)) hC_nn).trans_eq
        (by dsimp [C₁, C₂, maj]; ring))
    refine (hs_n3.tsum_le_tsum hrow_maj hmaj_sum).trans_eq ?_
    have hmaj_eq : (∑' k : ℕ, maj k) =
        (∑' k : ℕ, (4 * 0.78 * 1.35 * (0.044 : ℝ) ^ 5) * ((0.044 : ℝ) ^ 3) ^ k) +
          (∑' k : ℕ, (4 * 0.78 * 1.35 * (0.044 : ℝ) ^ 9) * ((0.044 : ℝ) ^ 6) ^ k) := by
      rw [← ha.tsum_add hb]
      exact tsum_congr fun k ↦ by dsimp [maj]; rw [pow_add, pow_add, pow_mul, pow_mul]; ring
    rw [hmaj_eq, tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one (by positivity) (by norm_num),
      tsum_geometric_of_lt_one (by positivity) (by norm_num)]; ring
  linarith

private def peelF14 : Finset (ℤ × ℤ) :=
  {(0, 1), (0, -1), (1, 0), (-1, 0), (1, -1), (-1, 1),
   (1, 1), (1, -2), (-1, -1), (-1, 2), (0, 2), (0, -2), (2, -1), (-2, 1)}

private lemma tsum_compl_F14_le {f : ℤ × ℤ → ℝ} {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {α : ℝ} (hα : 1 ≤ α) (hf_sum : Summable f)
    (hdom : ∀ p : ℤ × ℤ, p ∉ peelF14 →
      f p ≤ rdQ p.1 p.2 1 ^ d * Real.exp (-Real.pi * α * rdQ p.1 p.2 1)) :
    ∑' p : ℤ × ℤ, f p ≤ ∑ p ∈ peelF14, f p + 0.00035 := by
  have hα_pos : 0 < α := by linarith
  let h : ℤ × ℤ → ℝ := fun p ↦ rdQ p.1 p.2 1 ^ d * Real.exp (-Real.pi * α * rdQ p.1 p.2 1)
  have hh_nn : ∀ p, 0 ≤ h p := fun p ↦ by dsimp [h]; positivity [rdQ_nonneg p.1 p.2 one_pos]
  have hh_sum : Summable h := summable_rdQ_pow_mul_exp d hα_pos one_pos
  have hf_split := hf_sum.sum_add_tsum_compl (s := peelF14)
  have hh_split := hh_sum.sum_add_tsum_compl (s := peelF14)
  have hcomp : ∑' x : ↑(↑peelF14 : Set (ℤ × ℤ))ᶜ, f x.1 ≤
      ∑' x : ↑(↑peelF14 : Set (ℤ × ℤ))ᶜ, h x.1 :=
    (hf_sum.subtype _).tsum_le_tsum (fun x ↦ hdom x.1 x.2) (hh_sum.subtype _)
  have hsplit := tsum_prod_symm_split hh_nn hh_sum
    (fun n m ↦ by dsimp [h]; simp only [rdQ_apply]; push_cast; congr 2 <;> ring)
    (fun m ↦ by dsimp [h]; simp only [rdQ_apply]; push_cast; congr 2 <;> ring)
    (fun k ↦ by
      dsimp [h]; simp only [rdQ_apply]; push_cast
      rw [show (-((k : ℝ) + 1) + 1 / 2) ^ 2 = ((k : ℝ) + 1 / 2) ^ 2 by ring])
    (by dsimp [h]; simp [rdQ_apply, zero_pow (by omega : d ≠ 0)])
  have hh_F : ∑ p ∈ peelF14, h p =
      2 * h (0, 1) + 4 * h (1, 0) + 2 * h (0, 2) + 4 * h (1, 1) + 2 * h (2, -1) := by
    have sym : ∀ a b c d : ℤ,
        (a : ℝ) ^ 2 + ((b : ℝ) + (a : ℝ) / 2) ^ 2 =
          (c : ℝ) ^ 2 + ((d : ℝ) + (c : ℝ) / 2) ^ 2 → h (a, b) = h (c, d) := by
      intro a b c d hab; dsimp [h]; simp only [rdQ_apply, div_one, one_mul]; rw [hab]
    dsimp [peelF14]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, sym 0 (-1) 0 1 (by norm_num), sym (-1) 0 1 0 (by norm_num),
      sym 1 (-1) 1 0 (by norm_num), sym (-1) 1 1 0 (by norm_num),
      sym 1 (-2) 1 1 (by norm_num), sym (-1) (-1) 1 1 (by norm_num),
      sym (-1) 2 1 1 (by norm_num), sym 0 (-2) 0 2 (by norm_num),
      sym (-2) 1 2 (-1) (by norm_num)]; ring
  obtain ⟨hs_row, hs_col⟩ := (summable_prod_of_nonneg hh_nn).mp hh_sum
  have hp0 : ∑' k : ℕ, h (0, ((k + 2 : ℕ) : ℤ)) =
      h (0, 2) + ∑' k : ℕ, h (0, ((k + 3 : ℕ) : ℤ)) :=
    (summable_int_add (hs_row 0) 2).tsum_eq_zero_add
  have hp1 : ∑' k : ℕ, h (1, ((k + 1 : ℕ) : ℤ)) =
      h (1, 1) + ∑' k : ℕ, h (1, ((k + 2 : ℕ) : ℤ)) :=
    (summable_int_add (hs_row 1) 1).tsum_eq_zero_add
  have hp2 : ∑' k : ℕ, ∑' m : ℤ, h (((k + 2 : ℕ) : ℤ), m) =
      (∑' m : ℤ, h (2, m)) + ∑' k : ℕ, ∑' m : ℤ, h (((k + 3 : ℕ) : ℤ), m) :=
    (summable_int_add hs_col 2).tsum_eq_zero_add
  have hp2m : ∑' m : ℤ, h (2, m) = h (2, -1) + ∑' m : ℤ, if m = -1 then 0 else h (2, m) :=
    (hs_row 2).tsum_eq_add_tsum_ite (-1)
  have htail := tsum_rdQ_tail_y1_le hd1 hd3 hα
  dsimp only [h] at hsplit hh_F hp0 hp1 hp2 hp2m hcomp; linarith

private lemma rdA_mul_rdQ_le_cube (p : ℤ × ℤ) :
    rdA p.1 p.2 1 * rdQ p.1 p.2 1 ≤ rdQ p.1 p.2 1 ^ 3 := by
  rw [rdA_apply, rdQ_apply, div_one, one_pow, div_one, one_mul]
  have hA : ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2) ^ 2 ≤
      ((p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2) ^ 2 := by
    rw [← sq_abs ((p.1 : ℝ) ^ 2 - _)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_le]; constructor <;>
      nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg ((p.2 : ℝ) + (p.1 : ℝ) / 2)]
  calc ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2) ^ 2 *
        ((p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2)
    _ ≤ ((p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2) ^ 2 *
          ((p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2) :=
        mul_le_mul_of_nonneg_right hA (by positivity)
    _ = ((p.1 : ℝ) ^ 2 + ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2) ^ 3 := by ring

/-! ### 3. Section 4.1 Errata: Lemmas 4.6, 4.5, 4.4, and 4.3 -/

private lemma inv_pi_mul_rpow_six_fifths_lt_one :
    (1 / Real.pi) * (6 / 5 : ℝ) ^ (-(5 / 2 : ℝ)) < 1 := by
  have hpow : (1 : ℝ) < (6 / 5 : ℝ) ^ (5 / 2 : ℝ) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  rw [Real.rpow_neg (by norm_num), one_div, ← mul_inv, inv_lt_one_iff₀]
  right; nlinarith

/-- Counterexample to the literal statement of `\label{Lemma46}` (`arXiv:2302.05042v1`,
Section 4.1), which omits the prefactor $\pi^{-1} \alpha^{-5/2}$. -/
theorem lemma46_counterexample :
    ∃ α > (0 : ℝ), ∃ y > (0 : ℝ), ∃ x : ℝ,
      deriv (fun t : ℝ ↦
          W (1 / (2 * Real.pi)) α
            (UpperHalfPlane.ofComplex ((x : ℂ) + (t : ℂ) * Complex.I))) y <
        ((3 / 2) * Real.sqrt y *
            (Real.pi * α ^ 2 *
                ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
                  Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * x) +
              ∑' n : ℤ, Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
                deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t ((n : ℝ) * x)) (y / α)) +
          y ^ (3 / 2 : ℝ) *
            (-Real.pi ^ 2 * α ^ 3 *
                ∑' n : ℤ, (n : ℝ) ^ 4 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
                  Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * x) +
              (1 / α) *
                ∑' n : ℤ, Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
                  deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦
                    Real.jacobiTheta₂Cos u ((n : ℝ) * x)) t) (y / α))) := by
  refine ⟨6 / 5, by norm_num, 1, one_pos, 1 / 2, ?_⟩
  have hpos := lemma42_strict six_fifths_one_mem_regionRb (by norm_num)
  have hrep := lemma46_repaired (by norm_num : (0 : ℝ) < 6 / 5) one_pos (1 / 2)
  have hc_pos : 0 < (1 / Real.pi) * (6 / 5 : ℝ) ^ (-(5 / 2 : ℝ)) := by positivity
  have hfac_lt := inv_pi_mul_rpow_six_fifths_lt_one
  have hB_pos : (0 : ℝ) < _ := (mul_pos_iff_of_pos_left hc_pos).mp (hrep ▸ hpos)
  nlinarith

/-- Counterexample to the literal statement of `\label{Lemma45}` (`arXiv:2302.05042v1`,
Section 4.1), which omits the prefactor $\pi^{-1} \alpha^{-5/2}$. -/
theorem lemma45_counterexample :
    ∃ α > (0 : ℝ), ∃ y > (0 : ℝ),
      deriv (fun t : ℝ ↦
          W (1 / (2 * Real.pi)) α
            (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) y <
        ((3 / 2) * Real.sqrt y *
            (-2 * Real.pi *
                ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
                  (Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y / α) -
                    α ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y * α)) +
              4 * Real.pi *
                ∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 2 *
                  (α ^ 2 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
                      ((m + 1 : ℕ) : ℝ) ^ 2 / α)) -
                    Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
                      ((n + 1 : ℕ) : ℝ) ^ 2 / α)))) +
          y ^ (3 / 2 : ℝ) *
            ((2 * Real.pi ^ 2 / α) *
                ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 4 *
                  (Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y / α) -
                    α ^ 4 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y * α)) +
              (4 * Real.pi ^ 2 / α) *
                ∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 4 *
                  (Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
                      ((n + 1 : ℕ) : ℝ) ^ 2 / α)) -
                    α ^ 4 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
                      ((m + 1 : ℕ) : ℝ) ^ 2 / α))))) := by
  refine ⟨6 / 5, by norm_num, 1, one_pos, ?_⟩
  have hpos := lemma42_strict six_fifths_one_mem_regionRb (by norm_num)
  have hrep := lemma45_repaired (by norm_num : (0 : ℝ) < 6 / 5) one_pos
  have hc_pos : 0 < (1 / Real.pi) * (6 / 5 : ℝ) ^ (-(5 / 2 : ℝ)) := by positivity
  have hfac_lt := inv_pi_mul_rpow_six_fifths_lt_one
  have hB_pos : (0 : ℝ) < _ := (mul_pos_iff_of_pos_left hc_pos).mp (hrep ▸ hpos)
  nlinarith

/-- Explicit numerical upper bound
$\partial_y \mathcal{W}_{1/(2\pi)}(\frac{6}{5}; \frac{1}{2} + i) < 0.022$. -/
theorem deriv_W_half_six_fifths_one_lt :
    deriv (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) (6 / 5)
          (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) 1 < 0.022 := by
  rw [deriv_W_half_im_eq (by norm_num : (0 : ℝ) < 6 / 5) one_pos]
  let term : ℤ × ℤ → ℝ := fun p ↦
    (3 / 2 - Real.pi * (6 / 5) * rdQ p.1 p.2 1) *
      ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / 1 ^ 2) *
      Real.exp (-Real.pi * (6 / 5) * rdQ p.1 p.2 1)
  have hnorm_le : ∀ p : ℤ × ℤ, ‖term p‖ ≤
      (6 * Real.pi / 5) * (rdQ p.1 p.2 1 ^ 2 * Real.exp (-Real.pi * (6 / 5) * rdQ p.1 p.2 1)) := by
    intro p
    rw [Real.norm_eq_abs]
    by_cases hp : p = (0, 0)
    · subst hp; simp [term, rdQ_apply]
    · have hq_ge : 1 ≤ rdQ p.1 p.2 1 := by
        rw [rdQ_apply, div_one]
        by_cases hp1 : p.1 = 0
        · have hp2 : p.2 ≠ 0 := fun h ↦ hp (Prod.ext hp1 h)
          have h2 : (1 : ℝ) ≤ |(p.2 : ℝ)| := by exact_mod_cast Int.one_le_abs hp2
          rw [hp1]; push_cast; nlinarith [sq_abs (p.2 : ℝ)]
        · have h1 : (1 : ℝ) ≤ |(p.1 : ℝ)| := by exact_mod_cast Int.one_le_abs hp1
          nlinarith [sq_abs (p.1 : ℝ), sq_nonneg ((p.2 : ℝ) + (p.1 : ℝ) / 2)]
      have hfac1 : |3 / 2 - Real.pi * (6 / 5) * rdQ p.1 p.2 1| ≤
          (6 * Real.pi / 5) * rdQ p.1 p.2 1 := by
        have hpi := Real.pi_gt_d4; rw [abs_le]; constructor <;> nlinarith
      have hfac2 : |(p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / 1 ^ 2| ≤ rdQ p.1 p.2 1 := by
        rw [rdQ_apply, div_one, one_pow, div_one, abs_le]
        constructor <;> nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg ((p.2 : ℝ) + (p.1 : ℝ) / 2)]
      dsimp only [term]
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      nlinarith [Real.exp_pos (-Real.pi * (6 / 5) * rdQ p.1 p.2 1),
        mul_le_mul hfac1 hfac2 (abs_nonneg _) (by positivity)]
  have hg_sum := (summable_rdQ_pow_mul_exp 2 (by norm_num : (0 : ℝ) < 6 / 5) one_pos).mul_left
    (6 * Real.pi / 5)
  have hterm_sum : Summable term := Summable.of_norm_bounded hg_sum hnorm_le
  let f : ℤ × ℤ → ℝ := fun p ↦ term p / (6 * Real.pi / 5)
  have hc_pos : 0 < 6 * Real.pi / 5 := by positivity
  have hpeel := tsum_compl_F14_le (d := 2) (by norm_num) (by norm_num)
    (by norm_num : (1 : ℝ) ≤ 6 / 5) (hterm_sum.div_const _) fun p _ ↦ by
    rw [div_le_iff₀ hc_pos, mul_comm _ (6 * Real.pi / 5)]
    exact (le_abs_self _).trans (hnorm_le p)
  have hsum_eq : ∑' p : ℤ × ℤ, term p = (6 * Real.pi / 5) * ∑' p : ℤ × ℤ, f p := by
    rw [← tsum_mul_left]; refine tsum_congr fun p ↦ ?_; dsimp [f]; field_simp [hc_pos.ne']
  have hF_eq : (6 * Real.pi / 5) * ∑ p ∈ peelF14, f p = ∑ p ∈ peelF14, term p := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [f]; field_simp [hc_pos.ne']
  have hterm_F : ∑ p ∈ peelF14, term p =
      2 * (6 * Real.pi / 5 - 3 / 2) * Real.exp (-Real.pi * (6 / 5 : ℝ)) -
        4 * ((9 * Real.pi / 8) - 9 / 8) * Real.exp (-Real.pi * (3 / 2 : ℝ)) +
        5 * (39 * Real.pi / 10 - 3 / 2) * Real.exp (-Real.pi * (39 / 10 : ℝ)) := by
    dsimp [peelF14]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp only [term, rdQ_apply]; norm_num; ring_nf
  have hmul := mul_le_mul_of_nonneg_left hpeel hc_pos.le
  rw [← hsum_eq, mul_add, hF_eq, hterm_F] at hmul
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  have he65 := exp_neg_6pi_div_5_lt
  have he32 := exp_neg_3pi_div_2_gt
  have he39 := exp_neg_39pi_div_10_lt
  change ∑' p : ℤ × ℤ, term p < 0.022
  nlinarith

/-- Counterexample to the literal statement of `\label{Lemma44}` (`arXiv:2302.05042v1`,
Section 4.1). -/
theorem lemma44_counterexample :
    ((6 / 5 : ℝ), (1 : ℝ)) ∈ regionRb ∧
      ∀ α₀ ∈ Ioo (5 / 6 : ℝ) (6 / 5 : ℝ),
        (Real.pi * (1 : ℝ) / (6 / 5 : ℝ) - 3 / 2) -
            (Real.pi * 1 * (6 / 5 : ℝ) - 3 / 2) * (6 / 5 : ℝ) ^ 2 *
              Real.exp (-Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ))) +
            (3 * Real.pi * (1 - regionRbB α₀ 1) -
                2 * (1 + regionRbB α₀ 1) * (((6 / 5 : ℝ) ^ 2 + 1) / (6 / 5)) * 1) *
              ((6 / 5 : ℝ) ^ 2 - 1) * Real.exp (-Real.pi * 1 * (6 / 5)) <
          0.316 * ((6 / 5 : ℝ) ^ 2 - 1) := by
  refine ⟨six_fifths_one_mem_regionRb, fun α₀ hα₀ ↦ ?_⟩
  have hα₀_pos : 0 < α₀ := by linarith [hα₀.1]
  have hden_pos : 0 < 1 - 2 ^ 6 * Real.exp (-5 * Real.pi * 1 * α₀) := by
    have hexp : Real.exp (-5 * Real.pi * 1 * α₀) ≤ Real.exp (-Real.pi * (25 / 6 : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [hα₀.1, Real.pi_pos])
    have hexp2 : Real.exp (-Real.pi * (25 / 6 : ℝ)) ≤ (0.044 : ℝ) ^ 4 :=
      (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])).trans (exp_neg_pi_mul_nat_lt 4 le_rfl)
    linarith
  have hnum_ge : (6 / 5 : ℝ) * Real.exp (-3 * Real.pi * 1 * (6 / 5)) ≤
      α₀ * Real.exp (-3 * Real.pi * 1 * α₀) := by
    have hlin : (6 / 5 : ℝ) / α₀ ≤ Real.exp (3 * Real.pi * (6 / 5 - α₀)) := by
      have h1 : (6 / 5 : ℝ) / α₀ = 1 + (6 / 5 - α₀) / α₀ := by field_simp; ring
      have h2 : (6 / 5 - α₀) / α₀ ≤ 3 * Real.pi * (6 / 5 - α₀) := by
        rw [div_le_iff₀ hα₀_pos]
        have : 1 ≤ 3 * Real.pi * α₀ := by nlinarith [hα₀.1, Real.pi_gt_three]
        nlinarith [hα₀.2]
      exact h1.symm ▸ (by linarith [Real.add_one_le_exp (3 * Real.pi * (6 / 5 - α₀))])
    rw [div_le_iff₀ hα₀_pos] at hlin
    have hmul := mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-3 * Real.pi * 1 * (6 / 5))).le
    have hexp : Real.exp (3 * Real.pi * (6 / 5 - α₀)) * α₀ * Real.exp (-3 * Real.pi * 1 * (6 / 5)) =
        α₀ * Real.exp (-3 * Real.pi * 1 * α₀) := by
      rw [mul_comm _ α₀, mul_assoc, ← Real.exp_add,
        show 3 * Real.pi * (6 / 5 - α₀) + -3 * Real.pi * 1 * (6 / 5) = -3 * Real.pi * 1 * α₀ by
          ring]
    linarith
  have hB_ge : 0.00295 < regionRbB α₀ 1 := by
    rw [regionRbB_apply]
    have h1 : 2 ^ 6 * (6 / 5 : ℝ) * Real.pi * 1 * Real.exp (-3 * Real.pi * 1 * (6 / 5)) ≤
        2 ^ 6 * α₀ * Real.pi * 1 * Real.exp (-3 * Real.pi * 1 * α₀) := by
      nlinarith [Real.pi_pos, hnum_ge]
    have h2 : 2 ^ 6 * α₀ * Real.pi * 1 * Real.exp (-3 * Real.pi * 1 * α₀) <
        (2 ^ 6 * α₀ * Real.pi * 1 * Real.exp (-3 * Real.pi * 1 * α₀)) /
          (1 - 2 ^ 6 * Real.exp (-5 * Real.pi * 1 * α₀)) := by
      rw [lt_div_iff₀ hden_pos]
      have hpos_num : 0 < 2 ^ 6 * α₀ * Real.pi * 1 * Real.exp (-3 * Real.pi * 1 * α₀) := by
        positivity
      have hden_lt : 1 - 2 ^ 6 * Real.exp (-5 * Real.pi * 1 * α₀) < 1 := by
        linarith [Real.exp_pos (-5 * Real.pi * 1 * α₀)]
      nlinarith
    have he18 : (0.0230540 : ℝ) ^ 3 < Real.exp (-3 * Real.pi * 1 * (6 / 5)) := by
      rw [show -3 * Real.pi * 1 * (6 / 5 : ℝ) = ((3 : ℕ) : ℝ) * (-Real.pi * (6 / 5)) by
        norm_num; ring, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ exp_neg_6pi_div_5_gt (by norm_num) (by norm_num : 3 ≠ 0)
    have hpi := Real.pi_gt_d6
    have hnum : (0.00295 : ℝ) < 2 ^ 6 * (6 / 5 : ℝ) * 3.141592 * 1 * (0.0230540 : ℝ) ^ 3 := by
      norm_num
    nlinarith
  have hB_lin :
      3 * Real.pi * (1 - regionRbB α₀ 1) -
          2 * (1 + regionRbB α₀ 1) * (((6 / 5 : ℝ) ^ 2 + 1) / (6 / 5)) * 1 ≤
        3 * Real.pi * (1 - 0.00295) -
          2 * (1 + 0.00295) * (((6 / 5 : ℝ) ^ 2 + 1) / (6 / 5)) * 1 := by
    nlinarith [Real.pi_pos]
  have hB_mono' :
      (3 * Real.pi * (1 - regionRbB α₀ 1) -
          2 * (1 + regionRbB α₀ 1) * (((6 / 5 : ℝ) ^ 2 + 1) / (6 / 5)) * 1) *
        ((6 / 5 : ℝ) ^ 2 - 1) * Real.exp (-Real.pi * 1 * (6 / 5)) ≤
      (3 * Real.pi * (1 - 0.00295) -
          2 * (1 + 0.00295) * (((6 / 5 : ℝ) ^ 2 + 1) / (6 / 5)) * 1) *
        ((6 / 5 : ℝ) ^ 2 - 1) * Real.exp (-Real.pi * 1 * (6 / 5)) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hB_lin
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ (6 / 5) ^ 2 - 1) (Real.exp_pos _).le)
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  have he11 : (0.316030 : ℝ) < Real.exp (-Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ))) := by
    rw [show -Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ)) = -Real.pi * (11 / 30 : ℝ) by ring]
    exact exp_neg_11pi_div_30_gt
  have he65 := exp_neg_6pi_div_5_lt
  have ht2_a : (3.26867 : ℝ) < (Real.pi * 1 * (6 / 5 : ℝ) - 3 / 2) * (6 / 5 : ℝ) ^ 2 := by
    nlinarith
  have ht2 : (1.03299 : ℝ) < (Real.pi * 1 * (6 / 5 : ℝ) - 3 / 2) * (6 / 5 : ℝ) ^ 2 *
      Real.exp (-Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ))) := by
    nlinarith [Real.exp_pos (-Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ)))]
  have ht3_a : (3 * Real.pi * (1 - 0.00295) -
      2 * (1 + 0.00295) * (((6 / 5 : ℝ) ^ 2 + 1) / (6 / 5)) * 1) * ((6 / 5 : ℝ) ^ 2 - 1) <
      2.34006 := by nlinarith
  rw [show -Real.pi * 1 * (6 / 5 : ℝ) = -Real.pi * (6 / 5 : ℝ) by ring] at hB_mono' ⊢
  have ht3 : (3 * Real.pi * (1 - 0.00295) -
      2 * (1 + 0.00295) * (((6 / 5 : ℝ) ^ 2 + 1) / (6 / 5)) * 1) * ((6 / 5 : ℝ) ^ 2 - 1) *
      Real.exp (-Real.pi * (6 / 5 : ℝ)) < 0.05395 := by
    nlinarith [Real.exp_pos (-Real.pi * (6 / 5 : ℝ))]
  linarith

/-- Counterexample to the literal statement of `\label{Lemma43}` (`arXiv:2302.05042v1`,
Section 4.1). -/
theorem lemma43_counterexample :
    ((6 / 5 : ℝ), (1 : ℝ)) ∈ regionRb ∧
      ∀ α₀ ∈ Ioo (5 / 6 : ℝ) (6 / 5 : ℝ),
        deriv (fun t : ℝ ↦
            W (1 / (2 * Real.pi)) (6 / 5)
              (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) 1 <
          2 * Real.pi * ((6 / 5 : ℝ) ^ 2 - 1) * Real.sqrt 1 * Real.exp (-Real.pi * 1 / (6 / 5)) *
            ((Real.pi * (1 : ℝ) / (6 / 5 : ℝ) - 3 / 2) -
              (Real.pi * 1 * (6 / 5 : ℝ) - 3 / 2) * (6 / 5 : ℝ) ^ 2 *
                Real.exp (-Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ))) +
              (3 * Real.pi * (1 - regionRbB α₀ 1) -
                  2 * (1 + regionRbB α₀ 1) * (((6 / 5 : ℝ) ^ 2 + 1) / (6 / 5)) * 1) *
                ((6 / 5 : ℝ) ^ 2 - 1) * Real.exp (-Real.pi * 1 * (6 / 5))) := by
  have hRb := six_fifths_one_mem_regionRb
  refine ⟨hRb, fun α₀ hα₀ ↦ ?_⟩
  have hB_le : regionRbB α₀ 1 ≤ 0.07 :=
    regionRbB_le hRb ⟨by linarith [hα₀.1], by linarith [hα₀.2]⟩
  have hB_lin :
      3 * Real.pi * (1 - 0.07) - 2 * (1 + 0.07) * (((6 / 5 : ℝ) ^ 2 + 1) / (6 / 5)) * 1 ≤
        3 * Real.pi * (1 - regionRbB α₀ 1) -
          2 * (1 + regionRbB α₀ 1) * (((6 / 5 : ℝ) ^ 2 + 1) / (6 / 5)) * 1 := by
    nlinarith [Real.pi_pos]
  have hB_lb :
      (3 * Real.pi * (1 - 0.07) - 2 * (1 + 0.07) * (((6 / 5 : ℝ) ^ 2 + 1) / (6 / 5)) * 1) *
        ((6 / 5 : ℝ) ^ 2 - 1) * Real.exp (-Real.pi * 1 * (6 / 5)) ≤
      (3 * Real.pi * (1 - regionRbB α₀ 1) -
          2 * (1 + regionRbB α₀ 1) * (((6 / 5 : ℝ) ^ 2 + 1) / (6 / 5)) * 1) *
        ((6 / 5 : ℝ) ^ 2 - 1) * Real.exp (-Real.pi * 1 * (6 / 5)) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hB_lin
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ (6 / 5) ^ 2 - 1) (Real.exp_pos _).le)
  have hpi1 := Real.pi_gt_d6; have hpi2 := Real.pi_lt_d6
  have he11 : Real.exp (-Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ))) < 0.316031 := by
    rw [show -Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ)) = -Real.pi * (11 / 30 : ℝ) by ring]
    exact exp_neg_11pi_div_30_lt
  have he65 : (0.0230540 : ℝ) < Real.exp (-Real.pi * 1 * (6 / 5 : ℝ)) := by
    rw [mul_one]; exact exp_neg_6pi_div_5_gt
  have he56 : (0.07294 : ℝ) < Real.exp (-Real.pi * 1 / (6 / 5 : ℝ)) := by
    rw [show -Real.pi * 1 / (6 / 5 : ℝ) = -Real.pi * (5 / 6 : ℝ) by ring]
    exact exp_neg_pi_five_sixths_gt
  have ht2_a : (Real.pi * 1 * (6 / 5 : ℝ) - 3 / 2) * (6 / 5 : ℝ) ^ 2 < 3.2687 := by nlinarith
  have ht2 : (Real.pi * 1 * (6 / 5 : ℝ) - 3 / 2) * (6 / 5 : ℝ) ^ 2 *
      Real.exp (-Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ))) < 1.0331 := by
    nlinarith [Real.exp_pos (-Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ)))]
  have ht3_a : (1.94 : ℝ) < (3 * Real.pi * (1 - 0.07) -
      2 * (1 + 0.07) * (((6 / 5 : ℝ) ^ 2 + 1) / (6 / 5)) * 1) * ((6 / 5 : ℝ) ^ 2 - 1) := by
    nlinarith
  have ht3 : 0.044 < (3 * Real.pi * (1 - 0.07) -
      2 * (1 + 0.07) * (((6 / 5 : ℝ) ^ 2 + 1) / (6 / 5)) * 1) * ((6 / 5 : ℝ) ^ 2 - 1) *
      Real.exp (-Real.pi * 1 * (6 / 5)) := by nlinarith [Real.exp_pos (-Real.pi * 1 * (6 / 5 : ℝ))]
  have hLb_gt : 0.128 <
      (Real.pi * (1 : ℝ) / (6 / 5 : ℝ) - 3 / 2) -
        (Real.pi * 1 * (6 / 5 : ℝ) - 3 / 2) * (6 / 5 : ℝ) ^ 2 *
          Real.exp (-Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ))) +
        (3 * Real.pi * (1 - regionRbB α₀ 1) -
            2 * (1 + regionRbB α₀ 1) * (((6 / 5 : ℝ) ^ 2 + 1) / (6 / 5)) * 1) *
          ((6 / 5 : ℝ) ^ 2 - 1) * Real.exp (-Real.pi * 1 * (6 / 5)) := by linarith
  have hpre : 0.201 <
      2 * Real.pi * ((6 / 5 : ℝ) ^ 2 - 1) * Real.sqrt 1 * Real.exp (-Real.pi * 1 / (6 / 5)) := by
    rw [Real.sqrt_one]; nlinarith
  nlinarith [deriv_W_half_six_fifths_one_lt]

/-! ### 4. Section 4.2 Errata: Lemmas 4.12, 4.11, and 4.10 -/

/-- Counterexample to the literal statement of `\label{Lemma412}` (`arXiv:2302.05042v1`,
Section 4.2). -/
theorem lemma412_counterexample :
    ∃ p ∈ regionRc,
      Real.pi * p.2 / p.1 - 3 / 2 -
          (1 + epsC3 p.1 p.2) * p.2 * p.1 ^ 3 *
            Real.exp (-Real.pi * p.2 * (p.1 - 1 / p.1)) -
          2 * (1 + epsC4 p.1 p.2) * (Real.pi * p.2 / p.1) *
            Real.exp (-p.1 * Real.pi * p.2) < 1 / 2 := by
  refine ⟨(6 / 5, 1), (mem_regionRc_iff (6 / 5, 1)).mpr ⟨by norm_num, by norm_num⟩, ?_⟩
  have he3 := epsC3_nonneg (show (5 / 6 : ℝ) ≤ 1 / (6 / 5) by norm_num)
  have he4 := epsC4_nonneg (show (5 / 6 : ℝ) ≤ 1 / (6 / 5) by norm_num)
  have he11 : (0.316030 : ℝ) < Real.exp (-Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ))) := by
    rw [show -Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ)) = -Real.pi * (11 / 30 : ℝ) by ring]
    exact exp_neg_11pi_div_30_gt
  have he65 : (0.0230540 : ℝ) < Real.exp (-(6 / 5 : ℝ) * Real.pi * 1) := by
    rw [show -(6 / 5 : ℝ) * Real.pi * 1 = -Real.pi * (6 / 5 : ℝ) by ring]
    exact exp_neg_6pi_div_5_gt
  have hpi1 := Real.pi_gt_d6; have hpi2 := Real.pi_lt_d6
  have h1 : (6 / 5 : ℝ) ^ 3 * Real.exp (-Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ))) ≤
      (1 + epsC3 (6 / 5) 1) * 1 * (6 / 5 : ℝ) ^ 3 *
        Real.exp (-Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ))) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have h2 : 2 * (Real.pi * 1 / (6 / 5 : ℝ)) * Real.exp (-(6 / 5 : ℝ) * Real.pi * 1) ≤
      2 * (1 + epsC4 (6 / 5) 1) * (Real.pi * 1 / (6 / 5 : ℝ)) *
        Real.exp (-(6 / 5 : ℝ) * Real.pi * 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (Real.exp_pos _).le
  have h1_lb : 0.546 < (6 / 5 : ℝ) ^ 3 * Real.exp (-Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ))) := by
    nlinarith
  have h2_lb : 0.120 < 2 * (Real.pi * 1 / (6 / 5 : ℝ)) * Real.exp (-(6 / 5 : ℝ) * Real.pi * 1) := by
    nlinarith
  dsimp only; linarith

/-- Counterexample to the literal statement of `\label{Lemma411}` (`arXiv:2302.05042v1`,
Section 4.2). -/
theorem lemma411_counterexample :
    ∃ p ∈ regionRc,
      deriv (fun t : ℝ ↦
          W (1 / (2 * Real.pi)) p.1
            (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) p.2 <
        2 * Real.pi * Real.sqrt p.2 * Real.exp (-Real.pi * p.2 / p.1) *
          (Real.pi * p.2 / p.1 - 3 / 2 -
            (1 + epsC3 p.1 p.2) * p.2 * p.1 ^ 3 *
              Real.exp (-Real.pi * p.2 * (p.1 - 1 / p.1)) -
            2 * (1 + epsC4 p.1 p.2) * (Real.pi * p.2 / p.1) *
              Real.exp (-p.1 * Real.pi * p.2)) := by
  have hRc : ((6 / 5 : ℝ), (1 : ℝ)) ∈ regionRc :=
    (mem_regionRc_iff (6 / 5, 1)).mpr ⟨by norm_num, by norm_num⟩
  refine ⟨(6 / 5, 1), hRc, ?_⟩
  have he3 := epsC3_le hRc; have he4 := epsC4_le hRc
  have hpi1 := Real.pi_gt_d6; have hpi2 := Real.pi_lt_d6
  have he11 : Real.exp (-Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ))) < 0.316031 := by
    rw [show -Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ)) = -Real.pi * (11 / 30 : ℝ) by ring]
    exact exp_neg_11pi_div_30_lt
  have he65 : Real.exp (-(6 / 5 : ℝ) * Real.pi * 1) < 0.0230548 := by
    rw [show -(6 / 5 : ℝ) * Real.pi * 1 = -Real.pi * (6 / 5 : ℝ) by ring]
    exact exp_neg_6pi_div_5_lt
  have he56 : (0.07294 : ℝ) < Real.exp (-Real.pi * 1 / (6 / 5 : ℝ)) := by
    rw [show -Real.pi * 1 / (6 / 5 : ℝ) = -Real.pi * (5 / 6 : ℝ) by ring]
    exact exp_neg_pi_five_sixths_gt
  have h3_a : (1 + epsC3 (6 / 5) 1) * 1 * (6 / 5 : ℝ) ^ 3 ≤ 1.732 := by linarith
  have h3_mul : (1 + epsC3 (6 / 5) 1) * 1 * (6 / 5 : ℝ) ^ 3 *
      Real.exp (-Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ))) < 0.5474 := by
    nlinarith [Real.exp_pos (-Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ)))]
  have h4_a : 2 * (1 + epsC4 (6 / 5) 1) * (Real.pi * 1 / (6 / 5 : ℝ)) < 5.2361 := by nlinarith
  have h4_mul : 2 * (1 + epsC4 (6 / 5) 1) * (Real.pi * 1 / (6 / 5 : ℝ)) *
      Real.exp (-(6 / 5 : ℝ) * Real.pi * 1) < 0.1208 := by
    nlinarith [Real.exp_pos (-(6 / 5 : ℝ) * Real.pi * 1)]
  have hbr : 0.44 <
      Real.pi * 1 / (6 / 5 : ℝ) - 3 / 2 -
        (1 + epsC3 (6 / 5) 1) * 1 * (6 / 5 : ℝ) ^ 3 *
          Real.exp (-Real.pi * 1 * (6 / 5 - 1 / (6 / 5 : ℝ))) -
        2 * (1 + epsC4 (6 / 5) 1) * (Real.pi * 1 / (6 / 5 : ℝ)) *
          Real.exp (-(6 / 5 : ℝ) * Real.pi * 1) := by linarith
  have hpre : 0.45 < 2 * Real.pi * Real.sqrt 1 * Real.exp (-Real.pi * 1 / (6 / 5)) := by
    rw [Real.sqrt_one]; nlinarith
  dsimp only; nlinarith [deriv_W_half_six_fifths_one_lt]

private lemma three_fifths_exp_prod_le :
    Summable (fun p : ℤ × ℤ ↦
        Real.exp (-Real.pi * (3 / 5 : ℝ) * (p.1 : ℝ) ^ 2) *
          Real.exp (-Real.pi * (3 / 5 : ℝ) * ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2)) ∧
      ∑' p : ℤ × ℤ,
        Real.exp (-Real.pi * (3 / 5 : ℝ) * (p.1 : ℝ) ^ 2) *
          Real.exp (-Real.pi * (3 / 5 : ℝ) * ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2) ≤ 1.35 * 1.35 := by
  have hcol : Summable fun n : ℤ ↦ Real.exp (-Real.pi * (3 / 5 : ℝ) * (n : ℝ) ^ 2) := by
    simpa using summable_shift_three_fifths_exp 0
  have hE_sum : Summable fun p : ℤ × ℤ ↦
      Real.exp (-Real.pi * (3 / 5 : ℝ) * (p.1 : ℝ) ^ 2) *
        Real.exp (-Real.pi * (3 / 5 : ℝ) * ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2) := by
    rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun n ↦ (summable_shift_three_fifths_exp ((n : ℝ) / 2)).mul_left
      (Real.exp (-Real.pi * (3 / 5 : ℝ) * (n : ℝ) ^ 2)), ?_⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hcol.mul_right 1.35)
    dsimp only; rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (tsum_shift_three_fifths_exp_le _) (Real.exp_pos _).le
  refine ⟨hE_sum, ?_⟩
  rw [hE_sum.tsum_prod]
  have hrow_le : ∑' n : ℤ, ∑' m : ℤ,
        Real.exp (-Real.pi * (3 / 5 : ℝ) * (n : ℝ) ^ 2) *
          Real.exp (-Real.pi * (3 / 5 : ℝ) * ((m : ℝ) + (n : ℝ) / 2) ^ 2) ≤
      ∑' n : ℤ, Real.exp (-Real.pi * (3 / 5 : ℝ) * (n : ℝ) ^ 2) * 1.35 :=
    hE_sum.prod.tsum_le_tsum (fun n ↦ by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (tsum_shift_three_fifths_exp_le _) (Real.exp_pos _).le)
      (hcol.mul_right 1.35)
  rw [tsum_mul_right] at hrow_le
  have h135 : ∑' n : ℤ, Real.exp (-Real.pi * (3 / 5 : ℝ) * (n : ℝ) ^ 2) ≤ 1.35 := by
    simpa using tsum_shift_three_fifths_exp_le 0
  linarith

private lemma deriv_W_half_four_four_lt :
    deriv (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) 4
          (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) 4 < 0.3 := by
  rw [deriv_W_half_im_eq (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 4)]
  let term : ℤ × ℤ → ℝ := fun p ↦
    (3 / 2 - Real.pi * 4 * rdQ p.1 p.2 4) *
      ((p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / 4 ^ 2) *
      Real.exp (-Real.pi * 4 * rdQ p.1 p.2 4)
  have hnorm_le : ∀ p : ℤ × ℤ, ‖term p‖ ≤
      Real.pi * (rdQ p.1 p.2 4 ^ 2 * Real.exp (-Real.pi * 4 * rdQ p.1 p.2 4)) := by
    intro p; rw [Real.norm_eq_abs]
    by_cases hp : p = (0, 0)
    · subst hp; simp [term, rdQ_apply]
    · have hq_ge : (1 / 4 : ℝ) ≤ rdQ p.1 p.2 4 := by
        rw [rdQ_apply]
        by_cases hp1 : p.1 = 0
        · have hp2 : p.2 ≠ 0 := fun h ↦ hp (Prod.ext hp1 h)
          have h2 : (1 : ℝ) ≤ |(p.2 : ℝ)| := by exact_mod_cast Int.one_le_abs hp2
          rw [hp1]; push_cast; nlinarith [sq_abs (p.2 : ℝ)]
        · have h1 : (1 : ℝ) ≤ |(p.1 : ℝ)| := by exact_mod_cast Int.one_le_abs hp1
          nlinarith [sq_abs (p.1 : ℝ),
            div_nonneg (sq_nonneg ((p.2 : ℝ) + (p.1 : ℝ) / 2)) (by norm_num : (0 : ℝ) ≤ 4)]
      have h1 : |3 / 2 - Real.pi * 4 * rdQ p.1 p.2 4| ≤ 4 * Real.pi * rdQ p.1 p.2 4 := by
        have hpi := Real.pi_gt_d4; rw [abs_le]; constructor <;> nlinarith
      have h2 : |(p.1 : ℝ) ^ 2 - ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 / 4 ^ 2| ≤ rdQ p.1 p.2 4 / 4 := by
        rw [rdQ_apply, abs_le]; constructor <;>
          nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg ((p.2 : ℝ) + (p.1 : ℝ) / 2)]
      dsimp only [term]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      nlinarith [Real.exp_pos (-Real.pi * 4 * rdQ p.1 p.2 4),
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)]
  have hmaj_sum := (summable_rdQ_pow_mul_exp 2 (by norm_num : (0 : ℝ) < 4)
    (by norm_num : (0 : ℝ) < 4)).mul_left Real.pi
  have hterm_sum : Summable term := Summable.of_norm_bounded hmaj_sum hnorm_le
  let F3 : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, -1)}
  obtain ⟨hE_sum, hE_tsum⟩ := three_fifths_exp_prod_le
  let B : ℤ × ℤ → ℝ := fun p ↦ Real.pi * 0.78 * 0.0230548 *
    (Real.exp (-Real.pi * (3 / 5 : ℝ) * (p.1 : ℝ) ^ 2) *
      Real.exp (-Real.pi * (3 / 5 : ℝ) * ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2))
  have hB_sum : Summable B := hE_sum.mul_left _
  have hdom : ∀ p : ℤ × ℤ, p ∉ F3 → term p ≤ B p := by
    intro p hp
    have hq1 : 1 ≤ rdQ p.1 p.2 4 := by
      rw [rdQ_apply]
      by_cases hn : p.1 = 0
      · have hm0 : p.2 ≠ 0 := fun h ↦ hp (by have : p = (0, 0) := Prod.ext hn h; simp [F3, this])
        have hm1 : p.2 ≠ 1 := fun h ↦ hp (by have : p = (0, 1) := Prod.ext hn h; simp [F3, this])
        have hmm1 : p.2 ≠ -1 := fun h ↦
          hp (by have : p = (0, -1) := Prod.ext hn h; simp [F3, this])
        rw [hn]; push_cast
        rcases (by omega : 2 ≤ p.2 ∨ p.2 ≤ -2) with h2 | h2
        · have : (2 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast h2
          nlinarith
        · have : (p.2 : ℝ) ≤ -2 := by exact_mod_cast h2
          nlinarith
      · have h1 : (1 : ℝ) ≤ |(p.1 : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        nlinarith [sq_abs (p.1 : ℝ),
          div_nonneg (sq_nonneg ((p.2 : ℝ) + (p.1 : ℝ) / 2)) (by norm_num : (0 : ℝ) ≤ 4)]
    have hq_nn := rdQ_nonneg p.1 p.2 (by norm_num : (0 : ℝ) < 4)
    have hsplit_exp : Real.exp (-Real.pi * 4 * rdQ p.1 p.2 4) =
        Real.exp (-Real.pi * (2 / 5 : ℝ) * rdQ p.1 p.2 4) *
          Real.exp (-Real.pi * (6 / 5 : ℝ) * rdQ p.1 p.2 4) *
          Real.exp (-Real.pi * (12 / 5 : ℝ) * rdQ p.1 p.2 4) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he65 : Real.exp (-Real.pi * (6 / 5 : ℝ) * rdQ p.1 p.2 4) ≤ 0.0230548 :=
      (Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left hq1 (by positivity : 0 ≤ Real.pi * (6 / 5 : ℝ))
        linarith)).trans exp_neg_6pi_div_5_lt.le
    have he125 : Real.exp (-Real.pi * (12 / 5 : ℝ) * rdQ p.1 p.2 4) ≤
        Real.exp (-Real.pi * (3 / 5 : ℝ) * (p.1 : ℝ) ^ 2) *
          Real.exp (-Real.pi * (3 / 5 : ℝ) * ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hlin : (3 / 5 : ℝ) * (p.1 : ℝ) ^ 2 + (3 / 5 : ℝ) * ((p.2 : ℝ) + (p.1 : ℝ) / 2) ^ 2 ≤
          (12 / 5 : ℝ) * rdQ p.1 p.2 4 := by
        rw [rdQ_apply]; linarith [sq_nonneg (p.1 : ℝ)]
      have hpi := mul_le_mul_of_nonneg_left hlin Real.pi_pos.le
      linarith
    have hpow2 := rdQ_pow_mul_exp_le_two_fifths (d := 2) (by norm_num) (by norm_num) hq_nn
    have hA : Real.pi * (rdQ p.1 p.2 4 ^ 2 *
        Real.exp (-Real.pi * (2 / 5 : ℝ) * rdQ p.1 p.2 4)) ≤ Real.pi * 0.78 :=
      mul_le_mul_of_nonneg_left hpow2 Real.pi_pos.le
    have hB : Real.pi * (rdQ p.1 p.2 4 ^ 2 *
        Real.exp (-Real.pi * (2 / 5 : ℝ) * rdQ p.1 p.2 4)) *
        Real.exp (-Real.pi * (6 / 5 : ℝ) * rdQ p.1 p.2 4) ≤ Real.pi * 0.78 * 0.0230548 :=
      mul_le_mul hA he65 (Real.exp_pos _).le (by positivity)
    calc term p ≤ Real.pi * (rdQ p.1 p.2 4 ^ 2 * Real.exp (-Real.pi * 4 * rdQ p.1 p.2 4)) :=
          (le_abs_self _).trans (hnorm_le p)
      _ = (Real.pi * (rdQ p.1 p.2 4 ^ 2 * Real.exp (-Real.pi * (2 / 5 : ℝ) * rdQ p.1 p.2 4)) *
            Real.exp (-Real.pi * (6 / 5 : ℝ) * rdQ p.1 p.2 4)) *
            Real.exp (-Real.pi * (12 / 5 : ℝ) * rdQ p.1 p.2 4) := by rw [hsplit_exp]; ring
      _ ≤ B p := mul_le_mul hB he125 (Real.exp_pos _).le (by positivity)
  have hcomp : ∑' x : ↑(↑F3 : Set (ℤ × ℤ))ᶜ, term x.1 ≤
      ∑' x : ↑(↑F3 : Set (ℤ × ℤ))ᶜ, B x.1 :=
    (hterm_sum.subtype _).tsum_le_tsum (fun x ↦ hdom x.1 x.2) (hB_sum.subtype _)
  have hsplit_t := hterm_sum.sum_add_tsum_compl (s := F3)
  have hB_s := hB_sum.sum_add_tsum_compl (s := F3)
  have hF_nn : 0 ≤ ∑ x ∈ F3, B x := Finset.sum_nonneg fun _ _ ↦ by dsimp [B]; positivity
  have hB_le : ∑' p : ℤ × ℤ, B p ≤ Real.pi * 0.78 * 0.0230548 * (1.35 * 1.35) := by
    dsimp only [B]; rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hE_tsum (by positivity)
  have hterm_F3 : ∑ p ∈ F3, term p = 2 * ((Real.pi - 3 / 2) / 16) * Real.exp (-Real.pi) := by
    dsimp [F3]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp only [term, rdQ_apply]; norm_num; ring_nf
  have hpi2 := Real.pi_lt_d6; have he1 := exp_neg_pi_lt
  have hF3_lt : ∑ p ∈ F3, term p < 0.02 := by
    rw [hterm_F3]; nlinarith [Real.pi_gt_three, Real.exp_pos (-Real.pi)]
  have hB_num : Real.pi * 0.78 * 0.0230548 * (1.35 * 1.35) < 0.12 := by nlinarith
  change ∑' p : ℤ × ℤ, term p < 0.3
  linarith

/-- Counterexample to the literal statement of `\label{Lemma410}` (`arXiv:2302.05042v1`,
Section 4.2), at $(\alpha, y) = (4, 4) \in \mathcal{R}_c$. -/
theorem lemma410_counterexample :
    ∃ p ∈ regionRc,
      deriv (fun t : ℝ ↦
          W (1 / (2 * Real.pi)) p.1
            (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) p.2 <
        (3 / 2) * Real.sqrt p.2 * deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t 0) (p.2 / p.1) +
          p.2 ^ (3 / 2 : ℝ) / p.1 *
            deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u 0) t) (p.2 / p.1) -
          2 * Real.pi ^ 2 * p.2 ^ (3 / 2 : ℝ) * p.1 ^ 3 *
            Real.jacobiTheta₂Cos (p.2 / p.1) (1 / 2) * (1 + epsC3 p.1 p.2) *
            Real.exp (-Real.pi * p.2) +
          2 * p.2 ^ (3 / 2 : ℝ) / p.1 * (1 + epsC4 p.1 p.2) *
            deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u (1 / 2)) t)
              (p.2 / p.1) *
            Real.exp (-p.1 * Real.pi * p.2) := by
  have hRc : ((4 : ℝ), (4 : ℝ)) ∈ regionRc :=
    (mem_regionRc_iff (4, 4)).mpr ⟨by norm_num, by norm_num⟩
  refine ⟨(4, 4), hRc, ?_⟩
  have hW_lt := deriv_W_half_four_four_lt
  have h15 := lemma415 (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 4) (by
    have := Real.pi_gt_three; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have h16 := lemma416 (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 4)
    (by norm_num : (5 / 6 : ℝ) ≤ 4 / 4)
  have he3 := epsC3_le hRc
  have he4 := epsC4_le hRc
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrpow4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hsqrt4, hrpow4] at h15
  have hneg4 : -(2 * Real.pi ^ 2 * Real.exp (-Real.pi)) ≤
      deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u (1 / 2)) t) (4 / 4) := by
    have h0 := (abs_le.mp h16.2.2.1).1
    rwa [show -Real.pi * (4 : ℝ) / 4 = -Real.pi by ring] at h0
  have hpi1 := Real.pi_gt_d6; have hpi2 := Real.pi_lt_d6
  have hpi2_ub : Real.pi ^ 2 < 9.87 := by nlinarith
  have he1 := exp_neg_pi_gt; have he1u := exp_neg_pi_lt
  have he4u : Real.exp (-Real.pi * 4) < 3.4876e-6 := by simpa [mul_comm] using exp_neg_4pi_lt
  have he16u : Real.exp (-4 * Real.pi * 4) ≤ 3.4876e-6 :=
    (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])).trans exp_neg_4pi_lt.le
  have h4p : 0.85 < 2 * Real.pi * 2 * (Real.pi * 4 / 4 - 3 / 2) * Real.exp (-Real.pi * 4 / 4) := by
    rw [show -Real.pi * 4 / 4 = -Real.pi by ring]; nlinarith
  have hth_eps : Real.jacobiTheta₂Cos (4 / 4) (1 / 2) * (1 + epsC3 4 4) *
      Real.exp (-Real.pi * 4) < 3.5e-6 := by
    have hth1 : Real.jacobiTheta₂Cos (4 / 4) (1 / 2) * (1 + epsC3 4 4) ≤ 1.00227 := by
      have hpos := Real.jacobiTheta₂Cos_nonneg (by norm_num : (0 : ℝ) < 4 / 4) (1 / 2)
      nlinarith [h16.1]
    nlinarith [Real.exp_pos (-Real.pi * 4)]
  have h_e4_term :
      2 * Real.pi ^ 2 * 8 * 4 ^ 3 * Real.jacobiTheta₂Cos (4 / 4) (1 / 2) * (1 + epsC3 4 4) *
        Real.exp (-Real.pi * 4) < 0.05 := by
    have h0 : 0 ≤ Real.jacobiTheta₂Cos (4 / 4) (1 / 2) * (1 + epsC3 4 4) *
        Real.exp (-Real.pi * 4) :=
      mul_nonneg (mul_nonneg (Real.jacobiTheta₂Cos_nonneg (by norm_num) (1 / 2))
        (by linarith [epsC3_nonneg (show (5 / 6 : ℝ) ≤ 4 / 4 by norm_num)])) (Real.exp_pos _).le
    nlinarith
  have h_e16_term :
      -(2 * 8 / 4 * (1 + epsC4 4 4) *
        deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u (1 / 2)) t) (4 / 4) *
        Real.exp (-4 * Real.pi * 4)) < 0.001 := by
    have hec4 : 0 ≤ 1 + epsC4 4 4 := by
      linarith [epsC4_nonneg (show (5 / 6 : ℝ) ≤ 4 / 4 by norm_num)]
    have hd2_le : -deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u (1 / 2)) t)
        (4 / 4) ≤ 0.86 := by nlinarith
    have hec_exp : (1 + epsC4 4 4) * Real.exp (-4 * Real.pi * 4) ≤ 3.49e-6 := by
      nlinarith [Real.exp_pos (-4 * Real.pi * 4)]
    nlinarith [mul_nonneg hec4 (Real.exp_pos (-4 * Real.pi * 4)).le]
  dsimp only; rw [hsqrt4, hrpow4]; linarith

/-! ### 5. Section 4.3 Errata: Lemmas 4.25, 4.26, and 4.21 -/

private lemma S_d1_six_fifths_one_lt : S_d1 (6 / 5) 1 < 0.0728 := by
  rw [S_d1_apply]
  let f : ℤ × ℤ → ℝ := fun p ↦
    rdA p.1 p.2 1 * rdQ p.1 p.2 1 * Real.exp (-Real.pi * (6 / 5) * rdQ p.1 p.2 1)
  have hpeel := tsum_compl_F14_le (d := 3) (by norm_num) le_rfl (by norm_num : (1 : ℝ) ≤ 6 / 5)
    (summable_S_d1_term (by norm_num) one_pos)
    fun p _ ↦ mul_le_mul_of_nonneg_right (rdA_mul_rdQ_le_cube p) (Real.exp_pos _).le
  have hf_F : ∑ p ∈ peelF14, f p =
      2 * Real.exp (-Real.pi * (6 / 5 : ℝ)) +
        (45 / 16 : ℝ) * Real.exp (-Real.pi * (3 / 2 : ℝ)) +
        (325 / 16 : ℝ) * Real.exp (-Real.pi * (39 / 10 : ℝ)) +
        256 * Real.exp (-Real.pi * (24 / 5 : ℝ)) := by
    dsimp [peelF14]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp only [f, rdA_apply, rdQ_apply]; norm_num; ring_nf
  have he65 := exp_neg_6pi_div_5_lt; have he32 := exp_neg_3pi_div_2_lt
  have he39 := exp_neg_39pi_div_10_lt; have he24 := exp_neg_24pi_div_5_lt
  simp only [← rdA_apply, ← rdQ_apply]; change ∑' p : ℤ × ℤ, f p < 0.0728; linarith

private lemma S_d2_six_fifths_one_lt : S_d2 (6 / 5) 1 < 0.0375 := by
  rw [S_d2_apply]
  let f : ℤ × ℤ → ℝ := fun p ↦ (p.1 : ℝ) ^ 2 * Real.exp (-Real.pi * (6 / 5) * rdQ p.1 p.2 1)
  have hpeel := tsum_compl_F14_le (d := 3) (by norm_num) le_rfl (by norm_num : (1 : ℝ) ≤ 6 / 5)
    (summable_S_d2_term (by norm_num : (0 : ℝ) < 6 / 5) one_pos) fun p _ ↦ by
    by_cases h0 : p.1 = 0
    · rw [h0]; simp only [Int.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
      exact mul_nonneg (pow_nonneg (rdQ_nonneg _ _ one_pos) 3) (Real.exp_pos _).le
    · have h1 : (1 : ℝ) ≤ |(p.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 := by nlinarith [sq_abs (p.1 : ℝ)]
      have hq_ge : (p.1 : ℝ) ^ 2 ≤ rdQ p.1 p.2 1 := by
        rw [rdQ_apply, one_mul, div_one]; linarith [sq_nonneg ((p.2 : ℝ) + (p.1 : ℝ) / 2)]
      exact mul_le_mul_of_nonneg_right (hq_ge.trans (by nlinarith [sq_nonneg (rdQ p.1 p.2 1)]))
        (Real.exp_pos _).le
  have hf_F : ∑ p ∈ peelF14, f p =
      4 * Real.exp (-Real.pi * (3 / 2 : ℝ)) + 4 * Real.exp (-Real.pi * (39 / 10 : ℝ)) +
        8 * Real.exp (-Real.pi * (24 / 5 : ℝ)) := by
    dsimp [peelF14]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp only [f, rdQ_apply]; norm_num; ring_nf
  have he32 := exp_neg_3pi_div_2_lt; have he39 := exp_neg_39pi_div_10_lt
  have he24 := exp_neg_24pi_div_5_lt
  simp only [← rdQ_apply]; change ∑' p : ℤ × ℤ, f p < 0.0375; linarith

/-- Counterexample to the literal statement of `\label{Lemma425}` (`arXiv:2302.05042v1`,
Section 4.3). -/
theorem lemma425_counterexample :
    ∃ p ∈ regionRd,
      ((1 + 3.92e-4) * (2 / p.2 ^ 4) * Real.exp (-Real.pi * p.1 / p.2) +
          4 * (1 - 1 / (4 * p.2 ^ 2)) ^ 2 * Real.exp (-Real.pi * p.1 * (p.2 + 1 / (4 * p.2))) <
        S_d3 p.1 p.2) ∧
      ((1 + (4 * p.2 ^ 4 * Real.exp (-Real.pi * p.1 * (4 * p.2 - 1 / p.2)) +
              16 * p.2 ^ 4 * Real.exp (-4 * Real.pi * p.1 * p.2))) *
            (2 / p.2 ^ 4) * Real.exp (-Real.pi * p.1 / p.2) +
          4 * (1 - 1 / (4 * p.2 ^ 2)) ^ 2 * Real.exp (-Real.pi * p.1 * (p.2 + 1 / (4 * p.2))) <
        S_d3 p.1 p.2) := by
  refine ⟨(6 / 5, 1), six_fifths_one_mem_regionRd, ?_⟩
  let f : ℤ × ℤ → ℝ := fun p ↦ rdA p.1 p.2 1 * Real.exp (-Real.pi * (6 / 5) * rdQ p.1 p.2 1)
  let F10 : Finset (ℤ × ℤ) :=
    {(0, 1), (0, -1), (1, 0), (1, -1), (-1, 0), (-1, 1), (1, 1), (1, -2), (-1, -1), (-1, 2)}
  have hpeel := (summable_S_d3_term (by norm_num : (0 : ℝ) < 6 / 5) one_pos).sum_le_tsum F10
    fun p _ ↦ mul_nonneg (rdA_nonneg _ _ _) (Real.exp_pos _).le
  have hF10 : ∑ p ∈ F10, f p =
      2 * Real.exp (-Real.pi * (6 / 5 : ℝ)) +
        4 * (3 / 4 : ℝ) ^ 2 * Real.exp (-Real.pi * (3 / 2 : ℝ)) +
        4 * (5 / 4 : ℝ) ^ 2 * Real.exp (-Real.pi * (39 / 10 : ℝ)) := by
    dsimp [F10]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp only [f, rdA_apply, rdQ_apply]; norm_num; ring_nf
  have hge : 2 * Real.exp (-Real.pi * (6 / 5 : ℝ)) +
      4 * (3 / 4 : ℝ) ^ 2 * Real.exp (-Real.pi * (3 / 2 : ℝ)) +
      4 * (5 / 4 : ℝ) ^ 2 * Real.exp (-Real.pi * (39 / 10 : ℝ)) ≤ S_d3 (6 / 5) 1 := by
    rw [S_d3_apply]; simp only [← rdA_apply, ← rdQ_apply]; rw [← hF10]; exact hpeel
  have he65 := exp_neg_6pi_div_5_lt; have he39 := exp_neg_39pi_div_10_gt
  have hdiff1 : 2 * (3.92e-4 : ℝ) * Real.exp (-Real.pi * (6 / 5 : ℝ)) <
      4 * (5 / 4 : ℝ) ^ 2 * Real.exp (-Real.pi * (39 / 10 : ℝ)) := by nlinarith
  have he18 : Real.exp (-Real.pi * (6 / 5 : ℝ) * (4 * 1 - 1 / 1)) < 1.3e-5 := by
    rw [show -Real.pi * (6 / 5 : ℝ) * (4 * 1 - 1 / 1) = ((3 : ℕ) : ℝ) * (-Real.pi * (6 / 5)) by
      norm_num; ring, Real.exp_nat_mul]
    have h0 := pow_le_pow_left₀ (Real.exp_pos _).le he65.le 3
    linarith [show (0.0230548 : ℝ) ^ 3 < 1.3e-5 by norm_num]
  have he24 : Real.exp (-4 * Real.pi * (6 / 5 : ℝ) * 1) < 2.826e-7 := by
    rw [show -4 * Real.pi * (6 / 5 : ℝ) * 1 = -Real.pi * (24 / 5 : ℝ) by ring]
    exact exp_neg_24pi_div_5_lt
  have hdiff2 : 4 * (1 : ℝ) ^ 4 * Real.exp (-Real.pi * (6 / 5) * (4 * 1 - 1 / 1)) +
      16 * (1 : ℝ) ^ 4 * Real.exp (-4 * Real.pi * (6 / 5) * 1) < 3.92e-4 := by nlinarith
  dsimp only
  rw [show -Real.pi * (6 / 5 : ℝ) / 1 = -Real.pi * (6 / 5 : ℝ) by ring,
    show -Real.pi * (6 / 5 : ℝ) * (1 + 1 / (4 * 1)) = -Real.pi * (3 / 2 : ℝ) by ring]
  exact ⟨by linarith, by nlinarith [Real.exp_pos (-Real.pi * (6 / 5 : ℝ))]⟩

/-- Counterexample to the literal statement of `\label{Lemma426}` (`arXiv:2302.05042v1`,
Section 4.3). -/
theorem lemma426_counterexample :
    ∃ p ∈ regionRd,
      (4 * (1 + 9.27e-4) * (p.2 + 1 / (4 * p.2)) *
          Real.exp (-Real.pi * p.1 * (p.2 + 1 / (4 * p.2))) < S_d4 p.1 p.2) ∧
      (4 * (1 + 16 * Real.exp (-3 * Real.pi * p.1 * p.2) *
              (1 + Real.exp (-3 * Real.pi * p.1 / (4 * p.2)))) * (p.2 + 1 / (4 * p.2)) *
          Real.exp (-Real.pi * p.1 * (p.2 + 1 / (4 * p.2))) < S_d4 p.1 p.2) := by
  refine ⟨(6 / 5, 1), six_fifths_one_mem_regionRd, ?_⟩
  let f : ℤ × ℤ → ℝ := fun p ↦
    (p.1 : ℝ) ^ 2 * rdQ p.1 p.2 1 * Real.exp (-Real.pi * (6 / 5) * rdQ p.1 p.2 1)
  let F10 : Finset (ℤ × ℤ) :=
    {(1, 0), (1, -1), (-1, 0), (-1, 1), (1, 1), (1, -2), (-1, -1), (-1, 2), (2, -1), (-2, 1)}
  have hpeel := (summable_S_d4_term (by norm_num : (0 : ℝ) < 6 / 5) one_pos).sum_le_tsum F10
    fun p _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (rdQ_nonneg _ _ one_pos)) (Real.exp_pos _).le
  have hF10 : ∑ p ∈ F10, f p =
      5 * Real.exp (-Real.pi * (3 / 2 : ℝ)) +
        13 * Real.exp (-Real.pi * (39 / 10 : ℝ)) +
        32 * Real.exp (-Real.pi * (24 / 5 : ℝ)) := by
    dsimp [F10]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp only [f, rdQ_apply]; norm_num; ring_nf
  have hge : 5 * Real.exp (-Real.pi * (3 / 2 : ℝ)) +
      13 * Real.exp (-Real.pi * (39 / 10 : ℝ)) +
      32 * Real.exp (-Real.pi * (24 / 5 : ℝ)) ≤ S_d4 (6 / 5) 1 := by
    rw [S_d4_apply]; simp only [← rdQ_apply]; rw [← hF10]; exact hpeel
  have he32 := exp_neg_3pi_div_2_lt; have he39 := exp_neg_39pi_div_10_gt
  have he24 := exp_neg_24pi_div_5_gt
  have he18 : Real.exp (-3 * Real.pi * (6 / 5 : ℝ) * 1) < 1.3e-5 := by
    rw [show -3 * Real.pi * (6 / 5 : ℝ) * 1 = ((3 : ℕ) : ℝ) * (-Real.pi * (6 / 5)) by
      norm_num; ring, Real.exp_nat_mul]
    have h0 := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_6pi_div_5_lt.le 3
    linarith [show (0.0230548 : ℝ) ^ 3 < 1.3e-5 by norm_num]
  have he09 : Real.exp (-3 * Real.pi * (6 / 5 : ℝ) / (4 * 1)) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hdiff1 : 5 * 9.27e-4 * Real.exp (-Real.pi * (3 / 2 : ℝ)) <
      13 * Real.exp (-Real.pi * (39 / 10 : ℝ)) + 32 * Real.exp (-Real.pi * (24 / 5 : ℝ)) := by
    nlinarith
  have hdiff2 : 16 * Real.exp (-3 * Real.pi * (6 / 5 : ℝ) * 1) *
      (1 + Real.exp (-3 * Real.pi * (6 / 5 : ℝ) / (4 * 1))) < 9.27e-4 := by
    nlinarith [Real.exp_pos (-3 * Real.pi * (6 / 5 : ℝ) * 1)]
  dsimp only
  rw [show -Real.pi * (6 / 5 : ℝ) * (1 + 1 / (4 * 1)) = -Real.pi * (3 / 2 : ℝ) by ring]
  exact ⟨by linarith, by nlinarith [Real.exp_pos (-Real.pi * (3 / 2 : ℝ))]⟩

/-- Counterexample to the literal statement of `\label{Lemma421}` (`arXiv:2302.05042v1`,
Section 4.3). -/
theorem lemma421_counterexample :
    ∃ p ∈ regionRd,
      deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) p.1
          (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) t) p.2 +
        (2 / p.2) * deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) p.1
          (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) p.2 <
      Real.pi * p.1 / p.2 ^ 4 * Real.exp (-Real.pi * p.1 / p.2) *
        (2 * Real.pi * p.1 / p.2 - 5 * (1 + 3.92e-4) +
          (4 * Real.pi * p.1 * (p.2 ^ 2 - 1 / 4) ^ 2 * (p.2 + 1 / (4 * p.2)) -
            8 * (1 + 9.27e-4) * p.2 ^ 3 * (p.2 + 1 / (4 * p.2))) *
          Real.exp (-Real.pi * p.1 * (p.2 - 3 / (4 * p.2)))) := by
  refine ⟨(6 / 5, 1), six_fifths_one_mem_regionRd, ?_⟩
  rw [lemma420 (by norm_num : (0 : ℝ) < 6 / 5) one_pos]
  have hSd1 := S_d1_six_fifths_one_lt; have hSd2 := S_d2_six_fifths_one_lt
  have hSd3_ge : 0.0663 < S_d3 (6 / 5) 1 := by
    rw [S_d3_apply]
    let g3 : ℤ × ℤ → ℝ := fun p ↦ rdA p.1 p.2 1 * Real.exp (-Real.pi * (6 / 5) * rdQ p.1 p.2 1)
    have hpeel := (summable_S_d3_term (by norm_num : (0 : ℝ) < 6 / 5) one_pos).sum_le_tsum
      peelF14 fun p _ ↦ mul_nonneg (rdA_nonneg _ _ _) (Real.exp_pos _).le
    have hF3 : ∑ p ∈ peelF14, g3 p =
        2 * Real.exp (-Real.pi * (6 / 5 : ℝ)) +
          (9 / 4 : ℝ) * Real.exp (-Real.pi * (3 / 2 : ℝ)) +
          (25 / 4 : ℝ) * Real.exp (-Real.pi * (39 / 10 : ℝ)) +
          64 * Real.exp (-Real.pi * (24 / 5 : ℝ)) := by
      dsimp [peelF14]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; simp only [g3, rdA_apply, rdQ_apply]; norm_num; ring_nf
    have he65 := exp_neg_6pi_div_5_gt; have he32 := exp_neg_3pi_div_2_gt
    have he39 := exp_neg_39pi_div_10_gt; have he24 := exp_neg_24pi_div_5_gt
    simp only [← rdA_apply, ← rdQ_apply]; change _ < ∑' p, g3 p; linarith [hpeel, hF3]
  have hSd4_ge : 0.0449 < S_d4 (6 / 5) 1 := by
    rw [S_d4_apply]
    let g4 : ℤ × ℤ → ℝ := fun p ↦
      (p.1 : ℝ) ^ 2 * rdQ p.1 p.2 1 * Real.exp (-Real.pi * (6 / 5) * rdQ p.1 p.2 1)
    have hpeel := (summable_S_d4_term (by norm_num : (0 : ℝ) < 6 / 5) one_pos).sum_le_tsum
      peelF14 fun p _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (rdQ_nonneg _ _ one_pos))
        (Real.exp_pos _).le
    have hF4 : ∑ p ∈ peelF14, g4 p =
        5 * Real.exp (-Real.pi * (3 / 2 : ℝ)) + 13 * Real.exp (-Real.pi * (39 / 10 : ℝ)) +
          32 * Real.exp (-Real.pi * (24 / 5 : ℝ)) := by
      dsimp [peelF14]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; simp only [g4, rdQ_apply]; norm_num; ring_nf
    have he32 := exp_neg_3pi_div_2_gt; have he39 := exp_neg_39pi_div_10_gt
    have he24 := exp_neg_24pi_div_5_gt
    simp only [← rdQ_apply]; change _ < ∑' p, g4 p; linarith [hpeel, hF4]
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  have hpi2_ub : Real.pi ^ 2 < 9.87 := by nlinarith
  have hW_lt :
      (Real.pi * (6 / 5)) ^ 2 * S_d1 (6 / 5) 1 + (3 / 1) * S_d2 (6 / 5) 1 -
        (5 / 2) * Real.pi * (6 / 5) * S_d3 (6 / 5) 1 -
        (2 * Real.pi * (6 / 5) / 1) * S_d4 (6 / 5) 1 < 0.20 := by nlinarith
  have he65 := exp_neg_6pi_div_5_gt
  have hcoeff_pos : 0 < 4 * Real.pi * (6 / 5) * (1 ^ 2 - 1 / 4 : ℝ) ^ 2 * (1 + 1 / (4 * 1)) -
      8 * (1 + 9.27e-4) * 1 ^ 3 * (1 + 1 / (4 * 1)) := by nlinarith
  have hprod_pos : 0 ≤ (4 * Real.pi * (6 / 5) * (1 ^ 2 - 1 / 4 : ℝ) ^ 2 * (1 + 1 / (4 * 1)) -
      8 * (1 + 9.27e-4) * 1 ^ 3 * (1 + 1 / (4 * 1))) *
      Real.exp (-Real.pi * (6 / 5) * (1 - 3 / (4 * 1))) :=
    mul_nonneg hcoeff_pos.le (Real.exp_pos _).le
  have hLd : 2.53 <
      2 * Real.pi * (6 / 5 : ℝ) / 1 - 5 * (1 + 3.92e-4) +
        (4 * Real.pi * (6 / 5) * (1 ^ 2 - 1 / 4) ^ 2 * (1 + 1 / (4 * 1)) -
          8 * (1 + 9.27e-4) * 1 ^ 3 * (1 + 1 / (4 * 1))) *
        Real.exp (-Real.pi * (6 / 5) * (1 - 3 / (4 * 1))) := by linarith
  dsimp only
  rw [show -Real.pi * (6 / 5 : ℝ) / 1 = -Real.pi * (6 / 5 : ℝ) by ring]
  have hpre : 0.0869 < Real.pi * (6 / 5 : ℝ) / 1 ^ 4 * Real.exp (-Real.pi * (6 / 5 : ℝ)) := by
    nlinarith
  nlinarith

/-! ### 6. Section 4.4 Errata: Lemmas 4.33 and 4.30 -/

private lemma S_d1_one_one_lt : S_d1 1 1 < 0.1439 := by
  rw [S_d1_apply]
  let f : ℤ × ℤ → ℝ := fun p ↦
    rdA p.1 p.2 1 * rdQ p.1 p.2 1 * Real.exp (-Real.pi * 1 * rdQ p.1 p.2 1)
  have hpeel := tsum_compl_F14_le (d := 3) (by norm_num) le_rfl le_rfl
    (summable_S_d1_term one_pos one_pos)
    fun p _ ↦ mul_le_mul_of_nonneg_right (rdA_mul_rdQ_le_cube p) (Real.exp_pos _).le
  have hf_F : ∑ p ∈ peelF14, f p =
      2 * Real.exp (-Real.pi) + (45 / 16 : ℝ) * Real.exp (-Real.pi * (5 / 4 : ℝ)) +
        (325 / 16 : ℝ) * Real.exp (-Real.pi * (13 / 4 : ℝ)) + 256 * Real.exp (-4 * Real.pi) := by
    dsimp [peelF14]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp only [f, rdA_apply, rdQ_apply]; norm_num; ring_nf
  have he1 := exp_neg_pi_lt; have he54 := exp_neg_5pi_div_4_lt
  have he13 := exp_neg_13pi_div_4_lt; have he4 := exp_neg_4pi_lt
  simp only [← rdA_apply, ← rdQ_apply]; change ∑' p : ℤ × ℤ, f p < 0.1439; linarith

private lemma S_d6_one_one_lt : S_d6 1 1 < 0.1256 := by
  rw [S_d6_apply]
  let f : ℤ × ℤ → ℝ := fun p ↦
    (p.1 : ℝ) ^ 2 * rdQ p.1 p.2 1 ^ 2 * Real.exp (-Real.pi * 1 * rdQ p.1 p.2 1)
  have hpeel := tsum_compl_F14_le (d := 3) (by norm_num) le_rfl le_rfl
    (summable_S_d6_term one_pos one_pos) fun p _ ↦ by
    have hp1 : (p.1 : ℝ) ^ 2 ≤ rdQ p.1 p.2 1 := by
      rw [rdQ_apply, one_mul, div_one]; linarith [sq_nonneg ((p.2 : ℝ) + (p.1 : ℝ) / 2)]
    exact mul_le_mul_of_nonneg_right
      (by calc (p.1 : ℝ) ^ 2 * rdQ p.1 p.2 1 ^ 2 ≤ rdQ p.1 p.2 1 * rdQ p.1 p.2 1 ^ 2 :=
            mul_le_mul_of_nonneg_right hp1 (sq_nonneg _)
          _ = rdQ p.1 p.2 1 ^ 3 := by ring) (Real.exp_pos _).le
  have hf_F : ∑ p ∈ peelF14, f p =
      (25 / 4 : ℝ) * Real.exp (-Real.pi * (5 / 4 : ℝ)) +
        (169 / 4 : ℝ) * Real.exp (-Real.pi * (13 / 4 : ℝ)) + 128 * Real.exp (-4 * Real.pi) := by
    dsimp [peelF14]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp only [f, rdQ_apply]; norm_num; ring_nf
  have he54 := exp_neg_5pi_div_4_lt; have he13 := exp_neg_13pi_div_4_lt; have he4 := exp_neg_4pi_lt
  simp only [← rdQ_apply]; change ∑' p : ℤ × ℤ, f p < 0.1256; linarith

/-- Counterexample to the literal statement of `\label{Lemma433}` (`arXiv:2302.05042v1`,
Section 4.4). -/
theorem lemma433_counterexample :
    ∃ p ∈ regionRa,
      (2 / p.2 ^ 6) * Real.exp (-Real.pi * p.1 / p.2) +
          4 * (1 - 1 / (4 * p.2 ^ 2)) ^ 2 * (p.2 + 1 / (4 * p.2)) ^ 2 *
            Real.exp (-Real.pi * p.1 * (p.2 + 1 / (4 * p.2))) +
          3 * 16 ^ 2 * Real.exp (-4 * Real.pi * p.1 * p.2) < S_d5 p.1 p.2 := by
  refine ⟨(1, 1), one_one_mem_regionRa, ?_⟩
  let f : ℤ × ℤ → ℝ := fun p ↦
    rdA p.1 p.2 1 * rdQ p.1 p.2 1 ^ 2 * Real.exp (-Real.pi * 1 * rdQ p.1 p.2 1)
  let F10 : Finset (ℤ × ℤ) :=
    {(0, 1), (0, -1), (1, 0), (1, -1), (-1, 0), (-1, 1), (2, -1), (-2, 1), (0, 2), (0, -2)}
  have hpeel := (summable_S_d5_term one_pos one_pos).sum_le_tsum F10 fun p _ ↦
    mul_nonneg (mul_nonneg (rdA_nonneg _ _ _) (sq_nonneg _)) (Real.exp_pos _).le
  have hF10 : ∑ p ∈ F10, f p =
      2 * Real.exp (-Real.pi) +
        4 * (1 - 1 / 4 : ℝ) ^ 2 * (1 + 1 / 4 : ℝ) ^ 2 * Real.exp (-Real.pi * (5 / 4 : ℝ)) +
        4 * 16 ^ 2 * Real.exp (-4 * Real.pi) := by
    dsimp [F10]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp only [f, rdA_apply, rdQ_apply]; norm_num; ring_nf
  have hge : 2 * Real.exp (-Real.pi) +
      4 * (1 - 1 / 4 : ℝ) ^ 2 * (1 + 1 / 4 : ℝ) ^ 2 * Real.exp (-Real.pi * (5 / 4 : ℝ)) +
      4 * 16 ^ 2 * Real.exp (-4 * Real.pi) ≤ S_d5 1 1 := by
    rw [S_d5_apply]; simp only [← rdA_apply, ← rdQ_apply]; rw [← hF10]; exact hpeel
  dsimp only
  rw [show (2 / (1 : ℝ) ^ 6) * Real.exp (-Real.pi * 1 / 1) = 2 * Real.exp (-Real.pi) by ring_nf,
    show 4 * (1 - 1 / (4 * (1 : ℝ) ^ 2)) ^ 2 * (1 + 1 / (4 * 1)) ^ 2 *
        Real.exp (-Real.pi * 1 * (1 + 1 / (4 * 1))) =
      4 * (1 - 1 / 4 : ℝ) ^ 2 * (1 + 1 / 4 : ℝ) ^ 2 * Real.exp (-Real.pi * (5 / 4 : ℝ)) by
        ring_nf,
    show 3 * (16 : ℝ) ^ 2 * Real.exp (-4 * Real.pi * 1 * 1) =
      3 * 16 ^ 2 * Real.exp (-4 * Real.pi) by ring_nf]
  linarith [Real.exp_pos (-4 * Real.pi)]

/-- Counterexample to the literal statement of `\label{Lemma430}` (`arXiv:2302.05042v1`,
Section 4.4). -/
theorem lemma430_counterexample :
    ∃ p ∈ regionRa,
      deriv (fun a : ℝ ↦
          deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) a
            (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) t) p.2 +
          (2 / p.2) * deriv (fun u : ℝ ↦ W (1 / (2 * Real.pi)) a
            (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (u : ℂ) * Complex.I))) p.2) p.1 <
        Real.pi / p.2 ^ 4 * Real.exp (-Real.pi * p.1 / p.2) *
          (9 * Real.pi * p.1 / p.2 - 5 - 2 * Real.pi ^ 2 * p.1 ^ 2 / p.2 ^ 2 +
            (18 * Real.pi * p.1 * (p.2 ^ 2 - 1 / 4) ^ 2 * (p.2 + 1 / (4 * p.2)) +
              8 * Real.pi * p.1 * p.2 ^ 3 * (p.2 + 1 / (4 * p.2)) ^ 2 -
              10 * (p.2 ^ 2 - 1 / 4) ^ 2 - 20 * p.2 ^ 3 * (p.2 + 1 / (4 * p.2)) -
              4 * Real.pi ^ 2 * p.1 ^ 2 * (p.2 ^ 2 - 1 / 4) ^ 2 * (p.2 + 1 / (4 * p.2)) ^ 2) *
            Real.exp (-Real.pi * p.1 * (p.2 - 3 / (4 * p.2)))) := by
  refine ⟨(1, 1), one_one_mem_regionRa, ?_⟩
  rw [lemma429 one_pos one_pos]
  have hSd1 := S_d1_one_one_lt; have hSd6 := S_d6_one_one_lt
  have hSd1_nn : 0 ≤ S_d1 1 1 := by rw [S_d1_apply]; exact tsum_nonneg fun p ↦ by positivity
  have hSd6_nn : 0 ≤ S_d6 1 1 := by rw [S_d6_apply]; exact tsum_nonneg fun p ↦ by positivity
  have hSd3_ge : 0.1311 < S_d3 1 1 := by
    rw [S_d3_apply]
    let g3 : ℤ × ℤ → ℝ := fun p ↦ rdA p.1 p.2 1 * Real.exp (-Real.pi * 1 * rdQ p.1 p.2 1)
    have hpeel := (summable_S_d3_term one_pos one_pos).sum_le_tsum peelF14 fun p _ ↦
      mul_nonneg (rdA_nonneg _ _ _) (Real.exp_pos _).le
    have hF3 : ∑ p ∈ peelF14, g3 p =
        2 * Real.exp (-Real.pi) + (9 / 4 : ℝ) * Real.exp (-Real.pi * (5 / 4 : ℝ)) +
          (25 / 4 : ℝ) * Real.exp (-Real.pi * (13 / 4 : ℝ)) + 64 * Real.exp (-4 * Real.pi) := by
      dsimp [peelF14]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; simp only [g3, rdA_apply, rdQ_apply]; norm_num; ring_nf
    have he1 := exp_neg_pi_gt; have he54 := exp_neg_5pi_div_4_gt
    have he13 := exp_neg_13pi_div_4_gt; have he4 := exp_neg_4pi_gt
    simp only [← rdA_apply, ← rdQ_apply]
    exact (show 0.1311 < ∑ p ∈ peelF14, g3 p by rw [hF3]; linarith).trans_le hpeel
  have hSd4_ge : 0.0990 < S_d4 1 1 := by
    rw [S_d4_apply]
    let g4 : ℤ × ℤ → ℝ := fun p ↦
      (p.1 : ℝ) ^ 2 * rdQ p.1 p.2 1 * Real.exp (-Real.pi * 1 * rdQ p.1 p.2 1)
    have hpeel := (summable_S_d4_term one_pos one_pos).sum_le_tsum peelF14 fun p _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (rdQ_nonneg _ _ one_pos)) (Real.exp_pos _).le
    have hF4 : ∑ p ∈ peelF14, g4 p =
        5 * Real.exp (-Real.pi * (5 / 4 : ℝ)) + 13 * Real.exp (-Real.pi * (13 / 4 : ℝ)) +
          32 * Real.exp (-4 * Real.pi) := by
      dsimp [peelF14]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; simp only [g4, rdQ_apply]; norm_num; ring_nf
    have he54 := exp_neg_5pi_div_4_gt; have he13 := exp_neg_13pi_div_4_gt
    have he4 := exp_neg_4pi_gt; simp only [← rdQ_apply]
    exact (show 0.0990 < ∑ p ∈ peelF14, g4 p by rw [hF4]; linarith).trans_le hpeel
  have hSd5_ge : 0.1616 < S_d5 1 1 := by
    rw [S_d5_apply]
    let g5 : ℤ × ℤ → ℝ := fun p ↦
      rdA p.1 p.2 1 * rdQ p.1 p.2 1 ^ 2 * Real.exp (-Real.pi * 1 * rdQ p.1 p.2 1)
    have hpeel := (summable_S_d5_term one_pos one_pos).sum_le_tsum peelF14 fun p _ ↦
      mul_nonneg (mul_nonneg (rdA_nonneg _ _ _) (sq_nonneg _)) (Real.exp_pos _).le
    have hF5 : ∑ p ∈ peelF14, g5 p =
        2 * Real.exp (-Real.pi) + (225 / 64 : ℝ) * Real.exp (-Real.pi * (5 / 4 : ℝ)) +
          (4225 / 64 : ℝ) * Real.exp (-Real.pi * (13 / 4 : ℝ)) +
          1024 * Real.exp (-4 * Real.pi) := by
      dsimp [peelF14]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; simp only [g5, rdA_apply, rdQ_apply]; norm_num; ring_nf
    have he1 := exp_neg_pi_gt; have he54 := exp_neg_5pi_div_4_gt
    have he13 := exp_neg_13pi_div_4_gt; have he4 := exp_neg_4pi_gt
    simp only [← rdA_apply, ← rdQ_apply]
    exact (show 0.1616 < ∑ p ∈ peelF14, g5 p by rw [hF5]; linarith).trans_le hpeel
  have hpi1 := Real.pi_gt_d6; have hpi2 := Real.pi_lt_d6
  have hpi2_lb : 9.8696 < Real.pi ^ 2 := by nlinarith
  have hpi2_ub : Real.pi ^ 2 < 9.8697 := by nlinarith
  have hpi3_lb : 31.006 < Real.pi ^ 3 := by nlinarith
  have ht1 : (9 / 2) * Real.pi ^ 2 * 1 * S_d1 1 1 < 6.392 := by nlinarith
  have ht2 : (2 * Real.pi ^ 2 * 1 / 1) * S_d6 1 1 < 2.480 := by nlinarith
  have ht3 : 1.029 < (5 * Real.pi / 2) * S_d3 1 1 := by nlinarith
  have ht4 : 1.555 < (5 * Real.pi / 1) * S_d4 1 1 := by nlinarith
  have ht5 : 5.010 < Real.pi ^ 3 * 1 ^ 2 * S_d5 1 1 := by nlinarith
  have hW_lt :
      (9 / 2) * Real.pi ^ 2 * 1 * S_d1 1 1 + (2 * Real.pi ^ 2 * 1 / 1) * S_d6 1 1 -
        (5 * Real.pi / 2) * S_d3 1 1 - (5 * Real.pi / 1) * S_d4 1 1 -
        Real.pi ^ 3 * 1 ^ 2 * S_d5 1 1 < 1.28 := by linarith
  have he1 := exp_neg_pi_gt
  have he4q : (0.4559 : ℝ) < Real.exp (-Real.pi * 1 * (1 - 3 / (4 * 1))) := by
    rw [show -Real.pi * 1 * (1 - 3 / (4 * 1 : ℝ)) = -Real.pi * (1 / 4 : ℝ) by ring]
    exact exp_neg_pi_mul_gt_d6 (1 / 4) 0.4559 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hH_gt : 13.70 <
      18 * Real.pi * 1 * ((1 : ℝ) ^ 2 - 1 / 4) ^ 2 * (1 + 1 / (4 * 1)) +
        8 * Real.pi * 1 * 1 ^ 3 * (1 + 1 / (4 * 1)) ^ 2 -
        10 * (1 ^ 2 - 1 / 4) ^ 2 - 20 * 1 ^ 3 * (1 + 1 / (4 * 1)) -
        4 * Real.pi ^ 2 * 1 ^ 2 * (1 ^ 2 - 1 / 4) ^ 2 * (1 + 1 / (4 * 1)) ^ 2 := by nlinarith
  have hLa_gt : 9.78 <
      9 * Real.pi * 1 / 1 - 5 - 2 * Real.pi ^ 2 * 1 ^ 2 / 1 ^ 2 +
        (18 * Real.pi * 1 * ((1 : ℝ) ^ 2 - 1 / 4) ^ 2 * (1 + 1 / (4 * 1)) +
          8 * Real.pi * 1 * 1 ^ 3 * (1 + 1 / (4 * 1)) ^ 2 -
          10 * (1 ^ 2 - 1 / 4) ^ 2 - 20 * 1 ^ 3 * (1 + 1 / (4 * 1)) -
          4 * Real.pi ^ 2 * 1 ^ 2 * (1 ^ 2 - 1 / 4) ^ 2 * (1 + 1 / (4 * 1)) ^ 2) *
        Real.exp (-Real.pi * 1 * (1 - 3 / (4 * 1))) := by
    nlinarith [Real.exp_pos (-Real.pi * 1 * (1 - 3 / (4 * 1)))]
  have hpre : 0.135 < Real.pi / 1 ^ 4 * Real.exp (-Real.pi * 1 / 1) := by
    rw [one_pow, div_one, mul_one, div_one]; nlinarith
  dsimp only; nlinarith

end Papers.arxiv_2302_05042
