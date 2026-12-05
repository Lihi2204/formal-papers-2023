module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell and Paul Levrie, "On two-term
   hypergeometric recursions with free lower parameters", arXiv:2305.00626,
   https://arxiv.org/abs/2305.00626. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00626.CatalanKummerSeeds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rate `4 / 27` Two-Term Hypergeometric Recursion for `(a)_k (b)_k / ((n)_k (2 n)_k)`

This module formalizes Section 4.2 of Campbell and Levrie (`arXiv:2305.00626`), establishing the
Zeilberger-based two-term recursion, general series acceleration of convergence rate `4 / 27`, and
all eight Chu-style hypergeometric series evaluations (Examples 4.13–4.20) for
`F(n, k) = (a)_k (b)_k / ((n)_k (2 n)_k)`.

## Main declarations

* `Papers.arxiv_2305_00626.familyTwoTerm`, `familyTwoG1`, `familyTwoG2`,
  `familyTwo_recurrence`, `familyTwo_acceleration`.
* `Papers.arxiv_2305_00626.example_4_13`, `example_4_14`, `example_4_15`, `example_4_16`,
  `example_4_17`, `example_4_18`, `example_4_19`, `example_4_20`.

## Source correspondence

* `FreeV48.tex` (`arXiv:2305.00626`), Section 4.2: Theorem 4.12 and Examples 4.13–4.20
  (including `\eqref{motivatingsimilarCZ}`, `\eqref{motivatingbbbbbbb}`, and
  `\eqref{motivatingpiroot}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Interval Nat Topology

namespace Papers.arxiv_2305_00626

/-! ### Shared Pochhammer-shift, asymptotic, scaling, and seed helpers -/

section Helpers

private lemma poch_shift_one {x : ℝ} (hx : x ≠ 0) (k : ℕ) :
    poch (x + 1) k = poch x k * (x + (k : ℝ)) / x := by
  have h1 := poch_succ_left x k; have h2 := poch_succ x k
  field_simp [hx] at h1 h2 ⊢; linarith

private lemma poch_shift_two {x : ℝ} (hx0 : x ≠ 0) (hx1 : x + 1 ≠ 0) (k : ℕ) :
    poch (x + 2) k = poch x k * (x + (k : ℝ)) * (x + (k : ℝ) + 1) / (x * (x + 1)) := by
  rw [show x + 2 = (x + 1) + 1 by ring, poch_shift_one hx1 k, poch_shift_one hx0 k]
  field_simp [hx0, hx1]; ring

private lemma ne_zero_shift_one {x : ℝ} (h : ∀ k : ℕ, x + k ≠ 0) (k : ℕ) : (x + 1) + k ≠ 0 := by
  simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using h (k + 1)

private lemma ne_zero_shift_two {x : ℝ} (h : ∀ k : ℕ, x + k ≠ 0) (k : ℕ) : (x + 2) + k ≠ 0 := by
  have h' := h (k + 2); push_cast at h'; intro heq; apply h'; linear_combination heq

private lemma ne_zero_add_nat {x : ℝ} (h : ∀ k : ℕ, x + k ≠ 0) (j k : ℕ) : (x + j) + k ≠ 0 := by
  simpa [add_assoc, Nat.cast_add] using h (j + k)

private lemma tsum_poch_two_div_one_symm_eq_Gamma {a b c : ℝ}
    (hc : ∀ k : ℕ, c + k ≠ 0) (habc : 0 < c - a - b) :
    ∑' k : ℕ, poch a k * poch b k / (poch 1 k * poch c k) =
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
  rw [show ∑' k : ℕ, poch a k * poch b k / (poch 1 k * poch c k) =
      ∑' k : ℕ, poch a k * poch b k / (poch c k * poch 1 k) from tsum_congr fun _ ↦ by ring]
  exact tsum_poch_two_div_one_eq_Gamma hc habc

private lemma tendsto_inv_nat_add_one : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

private lemma tendsto_linear_shift_div (c m n : ℝ) :
    Tendsto (fun j : ℕ ↦ (c + m * (n + (j : ℝ))) / ((j : ℝ) + 1)) atTop (𝓝 m) := by
  have h := (tendsto_const_nhds (x := m)).add (tendsto_inv_nat_add_one.const_mul (c + m * n - m))
  rw [mul_zero, add_zero] at h; refine h.congr fun j ↦ ?_
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hj1]; ring

private lemma tendsto_shift_pow_div_pow (n : ℝ) (r d : ℕ) (hr : r ≤ d) :
    Tendsto (fun j : ℕ ↦ (n + (j : ℝ)) ^ r / ((j : ℝ) + 1) ^ d) atTop
      (𝓝 (if r = d then 1 else 0)) := by
  have h1 : Tendsto (fun j : ℕ ↦ ((n + (j : ℝ)) / ((j : ℝ) + 1)) ^ r) atTop (𝓝 1) := by
    simpa using (tendsto_linear_shift_div 0 1 n).pow r
  have h2 : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹ ^ (d - r)) atTop
      (𝓝 (if r = d then 1 else 0)) := by
    by_cases hrd : r = d
    · subst hrd; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hrd h)]
      have hp := tendsto_inv_nat_add_one.pow (d - r)
      rwa [zero_pow (Nat.sub_pos_of_lt (lt_of_le_of_ne hr hrd)).ne'] at hp
  have hm := h1.mul h2; rw [one_mul] at hm; refine hm.congr fun j ↦ ?_
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hpow : ((j : ℝ) + 1) ^ d = ((j : ℝ) + 1) ^ (d - r) * ((j : ℝ) + 1) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  rw [div_pow, inv_pow, div_mul_eq_mul_div,
    div_eq_div_iff (pow_ne_zero r hj1) (pow_ne_zero d hj1), hpow, ← mul_assoc,
    mul_assoc ((n + (j : ℝ)) ^ r), inv_mul_cancel₀ (pow_ne_zero (d - r) hj1), mul_one]

private lemma exists_bound_quad_div_linear (c0 c1 c2 d : ℝ) :
    ∃ M : ℝ, ∀ᶠ k : ℕ in atTop,
      |(c0 + c1 * (k : ℝ) + c2 * (k : ℝ) ^ 2) / (d + (k : ℝ))| ≤ M * ((k : ℝ) + 1) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * |d| + 1)
  refine ⟨2 * (|c0| + |c1| + |c2|), ?_⟩
  filter_upwards [eventually_ge_atTop K] with (k : ℕ) hk
  have hkK : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hdk_half : (1 / 2 : ℝ) * ((k : ℝ) + 1) ≤ d + k := by linarith [neg_abs_le d, abs_nonneg d]
  have hdk_pos : 0 < d + (k : ℝ) := by linarith
  have hnum : |c0 + c1 * (k : ℝ) + c2 * (k : ℝ) ^ 2| ≤
      (|c0| + |c1| + |c2|) * ((k : ℝ) + 1) ^ 2 := by
    have h1 : |c0 + c1 * (k : ℝ) + c2 * (k : ℝ) ^ 2| ≤
        |c0| + |c1| * (k : ℝ) + |c2| * (k : ℝ) ^ 2 := by
      calc |c0 + c1 * (k : ℝ) + c2 * (k : ℝ) ^ 2|
          ≤ |c0 + c1 * (k : ℝ)| + |c2 * (k : ℝ) ^ 2| := abs_add_le _ _
        _ ≤ |c0| + |c1 * (k : ℝ)| + |c2 * (k : ℝ) ^ 2| := by gcongr; exact abs_add_le _ _
        _ = |c0| + |c1| * (k : ℝ) + |c2| * (k : ℝ) ^ 2 := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hk0]
    nlinarith [abs_nonneg c0, abs_nonneg c1, abs_nonneg c2]
  rw [abs_div, abs_of_pos hdk_pos, div_le_iff₀ hdk_pos]
  calc |c0 + c1 * (k : ℝ) + c2 * (k : ℝ) ^ 2| ≤ (|c0| + |c1| + |c2|) * ((k : ℝ) + 1) ^ 2 := hnum
    _ = (2 * (|c0| + |c1| + |c2|) * ((k : ℝ) + 1)) * ((1 / 2 : ℝ) * ((k : ℝ) + 1)) := by ring
    _ ≤ (2 * (|c0| + |c1| + |c2|) * ((k : ℝ) + 1)) * (d + (k : ℝ)) := by gcongr

private lemma tendsto_sum_range_shift_pow (n : ℝ) (d : ℕ) (c : ℕ → ℝ) :
    ∀ m ≤ d,
      Tendsto (fun j : ℕ ↦ ∑ i ∈ Finset.range (m + 1), c i * ((n + j) ^ i / ((j : ℝ) + 1) ^ d))
        atTop (𝓝 (∑ i ∈ Finset.range (m + 1), c i * (if i = d then (1 : ℝ) else 0)))
  | 0, hm => by
    have h0 := (tendsto_shift_pow_div_pow n 0 d hm).const_mul (c 0)
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_div, eq_comm] at h0 ⊢
    exact h0
  | m + 1, hm => by
    have ih := (tendsto_sum_range_shift_pow n d c m (Nat.le_of_succ_le hm)).add
      ((tendsto_shift_pow_div_pow n (m + 1) d hm).const_mul (c (m + 1)))
    simpa only [Finset.sum_range_succ] using ih

private lemma tendsto_poly_div_poly (n : ℝ) (d : ℕ) (a b : List ℝ) (hb : b.getD d 0 ≠ 0) :
    Tendsto (fun j : ℕ ↦ (∑ i ∈ Finset.range (d + 1), a.getD i 0 * (n + j) ^ i) /
      (∑ i ∈ Finset.range (d + 1), b.getD i 0 * (n + j) ^ i)) atTop
      (𝓝 (a.getD d 0 / b.getD d 0)) := by
  have hterm (c : List ℝ) :
      Tendsto (fun j : ℕ ↦ ∑ i ∈ Finset.range (d + 1),
        c.getD i 0 * ((n + j) ^ i / ((j : ℝ) + 1) ^ d)) atTop (𝓝 (c.getD d 0)) := by
    have hs := tendsto_sum_range_shift_pow n d (fun i ↦ c.getD i 0) d le_rfl
    have hsum : (∑ i ∈ Finset.range (d + 1), c.getD i 0 * (if i = d then (1 : ℝ) else 0)) =
        c.getD d 0 := by simp [mul_ite, Finset.sum_ite_eq']
    rwa [hsum] at hs
  refine ((hterm a).div (hterm b) hb).congr fun j ↦ ?_
  have hj1 : ((j : ℝ) + 1) ^ d ≠ 0 := by positivity
  simp only [Pi.div_apply, ← mul_div_assoc, ← Finset.sum_div, div_div_div_cancel_right₀ hj1]

private lemma exists_bound_poly_div_poly (n : ℝ) (d : ℕ) (a b : List ℝ) (hb : b.getD d 0 ≠ 0) :
    ∃ M : ℝ, ∀ᶠ j : ℕ in atTop,
      |(∑ i ∈ Finset.range (d + 1), a.getD i 0 * (n + j) ^ i) /
        (∑ i ∈ Finset.range (d + 1), b.getD i 0 * (n + j) ^ i)| ≤ M :=
  ⟨|a.getD d 0 / b.getD d 0| + 1,
    (tendsto_poly_div_poly n d a b hb).abs.eventually (ge_mem_nhds (lt_add_one _))⟩

private lemma exists_bound_shifted_poch_two_div_two (a b p1 m1 p2 m2 n : ℝ)
    (hm1 : 0 < m1) (hm2 : 0 < m2) :
    ∃ M : ℝ, ∀ᶠ j : ℕ in atTop,
      |∑' k : ℕ, poch a k * poch b k /
        (poch (p1 + m1 * (n + j)) k * poch (p2 + m2 * (n + j)) k)| ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_tsum_poch_two_div_two a b
  obtain ⟨K, hK⟩ := exists_nat_gt ((max |a| |b| + 2 + |p1| + |p2| + (m1 + m2) * |n|) / min m1 m2)
  refine ⟨M, ?_⟩
  filter_upwards [eventually_ge_atTop K] with (j : ℕ) hj
  have hlt := (div_lt_iff₀ (lt_min hm1 hm2)).mp (lt_of_lt_of_le hK (Nat.cast_le.mpr hj))
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hmj1 : min m1 m2 * j ≤ m1 * j := mul_le_mul_of_nonneg_right (min_le_left _ _) hj0
  have hmj2 : min m1 m2 * j ≤ m2 * j := mul_le_mul_of_nonneg_right (min_le_right _ _) hj0
  have hn1 : -(m1 + m2) * |n| ≤ m1 * n := by nlinarith [neg_abs_le n, abs_nonneg n]
  have hn2 : -(m1 + m2) * |n| ≤ m2 * n := by nlinarith [neg_abs_le n, abs_nonneg n]
  exact hM _ _ (by nlinarith [neg_abs_le p1, abs_nonneg p2])
    (by nlinarith [neg_abs_le p2, abs_nonneg p1])

private lemma accel_of_rat_polys {F : ℝ → ℕ → ℝ} {g1 g2 : ℝ → ℝ} {n : ℝ}
    (hrec : ∀ j : ℕ, (∑' k : ℕ, F (n + j) k) =
      g1 (n + j) + g2 (n + j) * ∑' k : ℕ, F (n + ((j + 1 : ℕ) : ℝ)) k)
    (d2 : ℕ) (a2 b2 : List ℝ) (hb2 : b2.getD d2 0 ≠ 0)
    (hlim2 : a2.getD d2 0 / b2.getD d2 0 = 4 / 27)
    (hg2_eq : ∀ j : ℕ, (∑ i ∈ Finset.range (d2 + 1), a2.getD i 0 * (n + j) ^ i) /
      (∑ i ∈ Finset.range (d2 + 1), b2.getD i 0 * (n + j) ^ i) = g2 (n + j))
    (d1 : ℕ) (a1 b1 : List ℝ) (hb1 : b1.getD d1 0 ≠ 0)
    (hg1_eq : ∀ j : ℕ, (∑ i ∈ Finset.range (d1 + 1), a1.getD i 0 * (n + j) ^ i) /
      (∑ i ∈ Finset.range (d1 + 1), b1.getD i 0 * (n + j) ^ i) = g1 (n + j))
    (hf_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |∑' k : ℕ, F (n + j) k| ≤ M) :
    ∑' j : ℕ, (∏ i ∈ Finset.range j, g2 (n + i)) * g1 (n + j) = ∑' k : ℕ, F n k := by
  have hg2 : Tendsto (fun j : ℕ ↦ g2 (n + j)) atTop (𝓝 (4 / 27 : ℝ)) := by
    have h := tendsto_poly_div_poly n d2 a2 b2 hb2; rw [hlim2] at h; exact h.congr hg2_eq
  have hg1_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |g1 (n + j)| ≤ M := by
    obtain ⟨M, hM⟩ := exists_bound_poly_div_poly n d1 a1 b1 hb1
    refine ⟨M, ?_⟩; filter_upwards [hM] with j hj; rwa [hg1_eq j] at hj
  simpa using tsum_twoTermRecurrence_of_tendsto_g2 hrec hg2 (by norm_num) hf_bdd hg1_bdd

private lemma tsum_pochRatio_of_rat_rec {g1 g2 : ℝ → ℝ} {n scale S rhs : ℝ}
    {u l : List ℝ} {P : ℕ → ℝ} (w : ℕ → ℝ) (hscale : scale ≠ 0) (hw : ∀ i : ℕ, w i ≠ 0)
    (haccel : ∑' j : ℕ, (∏ i ∈ Finset.range j, g2 (n + i)) * g1 (n + j) = S)
    (hg1 : ∀ j : ℕ, (w j / w 0) * g1 (n + j) = scale * P j)
    (hg2 : ∀ i : ℕ, g2 (n + i) = (4 / 27 : ℝ) *
      ((u.map fun a ↦ a + (i : ℝ)).prod / (l.map fun b ↦ b + (i : ℝ)).prod) * (w (i + 1) / w i))
    (hval : S = scale * rhs) :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j * pochRatio u l j * P j = rhs := by
  have h1 : scale * ∑' j : ℕ, (4 / 27 : ℝ) ^ j * pochRatio u l j * P j = scale * rhs := by
    rw [← tsum_mul_left, ← hval, ← haccel]; refine tsum_congr fun j ↦ ?_
    rw [prod_range_eq_pow_mul_pochRatio_mul_div hw hg2 j]
    calc scale * ((4 / 27 : ℝ) ^ j * pochRatio u l j * P j)
        = ((4 / 27 : ℝ) ^ j * pochRatio u l j) * (scale * P j) := by ring
      _ = ((4 / 27 : ℝ) ^ j * pochRatio u l j * (w j / w 0)) * g1 (n + j) := by rw [← hg1 j]; ring
  exact mul_left_cancel₀ hscale h1

private lemma summable_inv_sub_add_one (c : ℝ) (hc : 1 / 3 ≤ c) :
    Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + c) - 1 / ((m : ℝ) + c + 1)) := by
  have hdom : Summable (fun m : ℕ ↦ 9 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).mul_left 9
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hdom
  · have h1 : (0 : ℝ) < (m : ℝ) + c := by positivity
    rw [sub_nonneg, div_le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + c + 1) h1]; linarith
  · have h1 : (0 : ℝ) < (m : ℝ) + c := by positivity
    have h2 : (0 : ℝ) < (m : ℝ) + c + 1 := by positivity
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (mul_pos h1 h2) (by positivity)]
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]

private lemma tsum_inv_sub_add_one (c : ℝ) (hc3 : 1 / 3 ≤ c) :
    ∑' m : ℕ, (1 / ((m : ℝ) + c) - 1 / ((m : ℝ) + c + 1)) = 1 / c := by
  have h0 : Tendsto (fun N : ℕ ↦ 1 / c - 1 / ((N : ℝ) + c)) atTop (𝓝 (1 / c)) := by
    simpa using (tendsto_const_nhds (x := 1 / c)).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := c))))
  refine tendsto_nhds_unique (summable_inv_sub_add_one c hc3).hasSum.tendsto_sum_nat
    (h0.congr fun N ↦ ?_)
  have htel := Finset.sum_range_sub' (fun m : ℕ ↦ 1 / ((m : ℝ) + c)) N
  simp only [Nat.cast_zero, zero_add] at htel
  rw [← htel]; exact Finset.sum_congr rfl fun m _ ↦ by push_cast; ring

private lemma summable_inv_third_sub_two_thirds :
    Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1 / 3) - 1 / ((m : ℝ) + 2 / 3)) := by
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
    (summable_inv_sub_add_one (1 / 3) le_rfl)
  · rw [sub_nonneg, div_le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2 / 3) (by positivity)]
    linarith
  · have h1 : (0 : ℝ) < (m : ℝ) + 1 / 3 := by positivity
    have h2 : (0 : ℝ) < (m : ℝ) + 2 / 3 := by positivity
    have h3 : (0 : ℝ) < (m : ℝ) + 1 / 3 + 1 := by positivity
    rw [div_sub_div _ _ h1.ne' h2.ne', div_sub_div _ _ h1.ne' h3.ne',
      div_le_div_iff₀ (mul_pos h1 h2) (mul_pos h1 h3)]; nlinarith

private lemma tsum_inv_third_sub_two_thirds :
    ∑' m : ℕ, (1 / ((m : ℝ) + 1 / 3) - 1 / ((m : ℝ) + 2 / 3)) = Real.pi / Real.sqrt 3 := by
  have hnonneg : ∀ m : ℕ, 0 ≤ 1 / ((m : ℝ) + 1 / 3) - 1 / ((m : ℝ) + 2 / 3) := fun m ↦ by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2 / 3) (by positivity)]
    linarith
  have hint_m : ∀ m : ℕ, ∫ u in (0 : ℝ)..1, (3 * u ^ (3 * m) - 3 * u ^ (3 * m + 1)) =
      1 / ((m : ℝ) + 1 / 3) - 1 / ((m : ℝ) + 2 / 3) := fun m ↦ by
    rw [intervalIntegral.integral_sub
      (f := fun u : ℝ ↦ 3 * u ^ (3 * m)) (g := fun u : ℝ ↦ 3 * u ^ (3 * m + 1))
      (Continuous.intervalIntegrable (by continuity) _ _)
      (Continuous.intervalIntegrable (by continuity) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow, one_pow, one_pow]
    push_cast; field_simp [(by positivity : 3 * (m : ℝ) + 1 ≠ 0),
      (by positivity : 3 * (m : ℝ) + 2 ≠ 0), (by positivity : (m : ℝ) + 1 / 3 ≠ 0),
      (by positivity : (m : ℝ) + 2 / 3 ≠ 0)]; ring
  let F : ℝ → ℝ := fun u ↦ 2 * Real.sqrt 3 * Real.arctan ((2 * u + 1) / Real.sqrt 3)
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hF_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (3 / (u ^ 2 + u + 1)) u := fun u _ ↦ by
    refine (((Real.hasDerivAt_arctan ((2 * u + 1) / Real.sqrt 3)).comp u
      ((((hasDerivAt_id u).const_mul 2).add_const (1 : ℝ)).div_const (Real.sqrt 3))).const_mul
      (2 * Real.sqrt 3)).congr_deriv ?_
    have hsq : 1 + ((2 * u + 1) / Real.sqrt 3) ^ 2 = 4 * (u ^ 2 + u + 1) / 3 := by
      field_simp [hs3.ne']; nlinarith
    rw [hsq]; field_simp [hs3.ne', (by nlinarith : u ^ 2 + u + 1 ≠ 0),
      (by nlinarith : 4 * (u ^ 2 + u + 1) / 3 ≠ 0)]; nlinarith
  have hFTC : ∫ u in (0 : ℝ)..1, 3 / (u ^ 2 + u + 1) = Real.pi / Real.sqrt 3 := by
    have hcont : Continuous fun u : ℝ ↦ 3 / (u ^ 2 + u + 1) :=
      continuous_const.div (by fun_prop) fun u ↦ by nlinarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable _ _)]
    dsimp only [F]
    rw [show (2 * (1 : ℝ) + 1) / Real.sqrt 3 = Real.sqrt 3 by field_simp [hs3.ne']; nlinarith,
      show (2 * (0 : ℝ) + 1) / Real.sqrt 3 = 1 / Real.sqrt 3 by ring,
      Real.arctan_sqrt_three, ← Real.tan_pi_div_six,
      Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    field_simp [hs3.ne']; nlinarith
  have hsum_int : (∫ u in Ioc (0 : ℝ) 1, ∑' m : ℕ, (3 * u ^ (3 * m) - 3 * u ^ (3 * m + 1))) =
      ∑' m : ℕ, ∫ u in Ioc (0 : ℝ) 1, (3 * u ^ (3 * m) - 3 * u ^ (3 * m + 1)) := by
    refine integral_tsum (fun m ↦ Continuous.aestronglyMeasurable (by continuity)) ?_
    have hnorm_eq : ∀ m : ℕ, (∫⁻ u in Ioc (0 : ℝ) 1, ‖3 * u ^ (3 * m) - 3 * u ^ (3 * m + 1)‖ₑ) =
        ENNReal.ofReal (1 / ((m : ℝ) + 1 / 3) - 1 / ((m : ℝ) + 2 / 3)) := fun m ↦ by
      have hnn : ∀ u ∈ Ioc (0 : ℝ) 1, 0 ≤ 3 * u ^ (3 * m) - 3 * u ^ (3 * m + 1) := fun u hu ↦ by
        have := pow_le_pow_of_le_one hu.1.le hu.2 (Nat.le_add_right (3 * m) 1); linarith
      rw [setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ Real.eNorm_of_nonneg (hnn u hu),
        ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by continuity))
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hnn)),
        ← intervalIntegral.integral_of_le zero_le_one, hint_m m]
    simp_rw [hnorm_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg summable_inv_third_sub_two_thirds]
    exact ENNReal.ofReal_lt_top.ne
  have htsum_eq_ae :
      (fun u : ℝ ↦ ∑' m : ℕ, (3 * u ^ (3 * m) - 3 * u ^ (3 * m + 1))) =ᵐ[volume.restrict (Ioc 0 1)]
        fun u : ℝ ↦ 3 / (u ^ 2 + u + 1) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
    have hmul : (3 - 3 * u) * ∑' m : ℕ, (u ^ 3) ^ m = 3 / (u ^ 2 + u + 1) := by
      have hfac : 1 - u ^ 3 = (1 - u) * (u ^ 2 + u + 1) := by ring
      have hu3 : u ^ 3 < 1 := pow_lt_one₀ hu.1.le hu.2 (by norm_num)
      rw [tsum_geometric_of_lt_one (pow_nonneg hu.1.le 3) hu3,
        ← div_eq_mul_inv, div_eq_div_iff (by linarith) (by nlinarith [hu.1])]
      linear_combination -(3 : ℝ) * hfac
    refine (tsum_congr fun m ↦ ?_).trans (tsum_mul_left.trans hmul)
    rw [← pow_mul, pow_succ u (3 * m)]; ring
  rw [integral_congr_ae htsum_eq_ae, ← intervalIntegral.integral_of_le zero_le_one, hFTC]
    at hsum_int
  exact (tsum_congr fun m ↦ by rw [← hint_m m, intervalIntegral.integral_of_le zero_le_one]).trans
    hsum_int.symm

private lemma zeilberger_diff_shift1_shift2 {a b u v u' v' p1 p2 q0 q1 : ℝ} (k : ℕ)
    (hu : ∀ m : ℕ, u + m ≠ 0) (hv : ∀ m : ℕ, v + m ≠ 0) (hu' : u' = u + 1) (hv' : v' = v + 2)
    (hpoly : p1 * (u * (v * (v + 1))) + p2 * ((u + k) * (v + k) * (v + k + 1)) =
      q1 * ((a + k) * (b + k)) - q0 * ((v + k + 1) * (u + k))) :
    p1 * (poch a k * poch b k / (poch u' k * poch v' k)) +
        p2 * (poch a k * poch b k / (poch u k * poch v k)) =
      (q1 / (v + (k : ℝ) + 1)) *
          (poch a (k + 1) * poch b (k + 1) / (poch u (k + 1) * poch v (k + 1))) -
        (q0 / (v + (k : ℝ))) * (poch a k * poch b k / (poch u k * poch v k)) := by
  obtain ⟨hu0, hv0⟩ : u ≠ 0 ∧ v ≠ 0 := ⟨by simpa using hu 0, by simpa using hv 0⟩
  have hv1 : v + 1 ≠ 0 := by simpa using hv 1
  have hvk1 : v + (k : ℝ) + 1 ≠ 0 := by
    have h := hv (k + 1); push_cast at h; intro heq; apply h; linear_combination heq
  set T := poch a k * poch b k / (poch u k * poch v k)
  have hT1 : poch a k * poch b k / (poch u' k * poch v' k) =
      T * (u * (v * (v + 1)) / ((u + (k : ℝ)) * (v + (k : ℝ)) * (v + (k : ℝ) + 1))) := by
    simp only [T, hu', hv', poch_shift_one hu0 k, poch_shift_two hv0 hv1 k]
    field_simp [hu0, hv0, hv1, hu k, hv k, hvk1]
  have hTk1 : poch a (k + 1) * poch b (k + 1) / (poch u (k + 1) * poch v (k + 1)) =
      T * ((a + (k : ℝ)) * (b + (k : ℝ)) / ((u + (k : ℝ)) * (v + (k : ℝ)))) := by
    simp only [T, poch_succ]; field_simp [hu k, hv k]
  rw [hT1, hTk1, show ∀ p x y : ℝ, p * (T * x) + y * T = T * (p * x + y) from fun _ _ _ ↦ by ring,
    show ∀ w z : ℝ, w * (T * z) - (q0 / (v + (k : ℝ))) * T = T * (w * z - q0 / (v + (k : ℝ))) from
      fun _ _ ↦ by ring]; congr 1
  have hdL : (u + (k : ℝ)) * (v + (k : ℝ)) * (v + (k : ℝ) + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hu k) (hv k)) hvk1
  have hdR1 : (v + (k : ℝ) + 1) * ((u + (k : ℝ)) * (v + (k : ℝ))) ≠ 0 :=
    mul_ne_zero hvk1 (mul_ne_zero (hu k) (hv k))
  rw [← mul_div_assoc, div_add' _ _ _ hdL, div_mul_div_comm,
    div_sub_div _ _ hdR1 (hv k), div_eq_div_iff hdL (mul_ne_zero hdR1 (hv k))]
  linear_combination (v + (k : ℝ)) * ((u + (k : ℝ)) * (v + (k : ℝ)) * (v + (k : ℝ) + 1)) * hpoly

end Helpers

/-! ### Section 4.2: Acceleration based on `(a)_k (b)_k / ((n)_k (2 n)_k)` -/

section FamilyTwo

/-- Hypergeometric summand `F(n, k) = (a)_k (b)_k / ((n)_k (2 n)_k)` (`\eqref{Fakbknk2nk}`). -/
def familyTwoTerm (a b n : ℝ) (k : ℕ) : ℝ := poch a k * poch b k / (poch n k * poch (2 * n) k)

/-- Unfolding lemma for `familyTwoTerm`. -/
theorem familyTwoTerm_def (a b n : ℝ) (k : ℕ) :
    familyTwoTerm a b n k = poch a k * poch b k / (poch n k * poch (2 * n) k) := by
  rw [familyTwoTerm]

/-- Inhomogeneous rational term `g_1(n)` in the two-term recurrence for `familyTwoTerm`. -/
def familyTwoG1 (a b n : ℝ) : ℝ :=
  -((a * n * (2 - b * (2 + 5 * b) + 6 * n + 27 * b * n - 38 * n ^ 2) +
      a ^ 2 * (b ^ 2 - 5 * b * n + 2 * n * (-1 + 4 * n)) +
      2 * n * (b + b * (3 - 19 * n) * n + b ^ 2 * (-1 + 4 * n) +
        n * (-3 + n * (-2 + 23 * n)))) /
    (2 * (-1 + a + b - 3 * n) * (a + b - 3 * n) * (1 + a + b - 3 * n) * n))

/-- Unfolding lemma for `familyTwoG1`. -/
theorem familyTwoG1_def (a b n : ℝ) :
    familyTwoG1 a b n =
      -((a * n * (2 - b * (2 + 5 * b) + 6 * n + 27 * b * n - 38 * n ^ 2) +
          a ^ 2 * (b ^ 2 - 5 * b * n + 2 * n * (-1 + 4 * n)) +
          2 * n * (b + b * (3 - 19 * n) * n + b ^ 2 * (-1 + 4 * n) +
            n * (-3 + n * (-2 + 23 * n)))) /
        (2 * (-1 + a + b - 3 * n) * (a + b - 3 * n) * (1 + a + b - 3 * n) * n)) := by
  rw [familyTwoG1]

/-- Multiplicative rational factor `g_2(n)` in the two-term recurrence for `familyTwoTerm`. -/
def familyTwoG2 (a b n : ℝ) : ℝ :=
  -((a - 2 * n - 1) * (a - 2 * n) * (a - n) * (b - 2 * n - 1) * (b - 2 * n) * (b - n) /
    (2 * n ^ 2 * (2 * n + 1) * (a + b - 3 * n - 1) * (a + b - 3 * n) * (a + b - 3 * n + 1)))

/-- Unfolding lemma for `familyTwoG2`. -/
theorem familyTwoG2_def (a b n : ℝ) :
    familyTwoG2 a b n =
      -((a - 2 * n - 1) * (a - 2 * n) * (a - n) * (b - 2 * n - 1) * (b - 2 * n) * (b - n) /
        (2 * n ^ 2 * (2 * n + 1) *
          (a + b - 3 * n - 1) * (a + b - 3 * n) * (a + b - 3 * n + 1))) := by
  rw [familyTwoG2]

private def familyTwoRNum (a b n k : ℝ) : ℝ :=
  2 * n ^ 2 * (1 + 2 * n) *
    ((-1 + b) * b * (-1 + k) * k +
      (3 * (-1 + k) * k + b ^ 2 * (-2 + 5 * k) + b * (2 + k - 6 * k ^ 2)) * n +
      (-6 + 8 * b ^ 2 + b * (6 - 28 * k) + k * (4 + 9 * k)) * n ^ 2 +
      (-4 - 38 * b + 39 * k) * n ^ 3 + 46 * n ^ 4 +
      a * (-k * (-1 + b + b ^ 2 + k - 2 * b * k) +
        (2 - b * (2 + 5 * b) + k + 13 * b * k - 6 * k ^ 2) * n +
        (6 + 27 * b - 28 * k) * n ^ 2 - 38 * n ^ 3) +
      a ^ 2 * (b ^ 2 + (-1 + k) * k + (-2 + 5 * k) * n + 8 * n ^ 2 - b * (k + 5 * n)))

private def familyTwoR (a b n : ℝ) (k : ℕ) : ℝ := (1 / ((k : ℝ) + 2 * n)) * familyTwoRNum a b n k

private def familyTwoP1 (a b n : ℝ) : ℝ :=
  a ^ 3 * b ^ 3 - 5 * a ^ 3 * b ^ 2 * n + 8 * a ^ 3 * b * n ^ 2 - 4 * a ^ 3 * n ^ 3 -
    5 * a ^ 2 * b ^ 3 * n + 25 * a ^ 2 * b ^ 2 * n ^ 2 - 40 * a ^ 2 * b * n ^ 3 +
    20 * a ^ 2 * n ^ 4 + 8 * a * b ^ 3 * n ^ 2 - 40 * a * b ^ 2 * n ^ 3 + 64 * a * b * n ^ 4 -
    32 * a * n ^ 5 - 4 * b ^ 3 * n ^ 3 + 20 * b ^ 2 * n ^ 4 - 32 * b * n ^ 5 + 16 * n ^ 6 -
    a ^ 3 * b ^ 2 + 3 * a ^ 3 * b * n - 2 * a ^ 3 * n ^ 2 - a ^ 2 * b ^ 3 +
    10 * a ^ 2 * b ^ 2 * n - 23 * a ^ 2 * b * n ^ 2 + 14 * a ^ 2 * n ^ 3 + 3 * a * b ^ 3 * n -
    23 * a * b ^ 2 * n ^ 2 + 48 * a * b * n ^ 3 - 28 * a * n ^ 4 - 2 * b ^ 3 * n ^ 2 +
    14 * b ^ 2 * n ^ 3 - 28 * b * n ^ 4 + 16 * n ^ 5 + a ^ 2 * b ^ 2 - 3 * a ^ 2 * b * n +
    2 * a ^ 2 * n ^ 2 - 3 * a * b ^ 2 * n + 9 * a * b * n ^ 2 - 6 * a * n ^ 3 +
    2 * b ^ 2 * n ^ 2 - 6 * b * n ^ 3 + 4 * n ^ 4

private def familyTwoP2 (a b n : ℝ) : ℝ :=
  -108 * n ^ 6 + 4 * a ^ 3 * n ^ 3 - 36 * a ^ 2 * n ^ 4 + 108 * a * n ^ 5 + 2 * a ^ 3 * n ^ 2 -
    18 * a ^ 2 * n ^ 3 - 54 * n ^ 5 + 6 * a ^ 2 * b * n ^ 2 + 6 * a * b ^ 2 * n ^ 2 -
    36 * a * b * n ^ 3 - 2 * b * n ^ 2 - 4 * b * n ^ 3 + 12 * a * b ^ 2 * n ^ 3 +
    12 * a ^ 2 * b * n ^ 3 - 72 * a * b * n ^ 4 - 2 * a * n ^ 2 + 12 * n ^ 4 + 6 * n ^ 3 +
    4 * b ^ 3 * n ^ 3 - 36 * b ^ 2 * n ^ 4 + 108 * b * n ^ 5 + 2 * b ^ 3 * n ^ 2 -
    18 * b ^ 2 * n ^ 3 + 54 * b * n ^ 4 + 54 * a * n ^ 4 - 4 * a * n ^ 3

private theorem familyTwo_zeilberger_diff {a b n : ℝ}
    (hn : ∀ k : ℕ, n + k ≠ 0) (h2n : ∀ k : ℕ, 2 * n + k ≠ 0) (k : ℕ) :
    familyTwoP1 a b n * familyTwoTerm a b (n + 1) k +
        familyTwoP2 a b n * familyTwoTerm a b n k =
      familyTwoR a b n (k + 1) * familyTwoTerm a b n (k + 1) -
        familyTwoR a b n k * familyTwoTerm a b n k := by
  simpa only [familyTwoTerm, familyTwoR, one_div, inv_mul_eq_div, Nat.cast_succ,
      show (k : ℝ) + 1 + 2 * n = 2 * n + (k : ℝ) + 1 by ring,
      show (k : ℝ) + 2 * n = 2 * n + (k : ℝ) by ring] using
    zeilberger_diff_shift1_shift2 (a := a) (b := b) (u := n) (v := 2 * n)
      (u' := n + 1) (v' := 2 * (n + 1)) (p1 := familyTwoP1 a b n) (p2 := familyTwoP2 a b n)
      (q0 := familyTwoRNum a b n k) (q1 := familyTwoRNum a b n (k + 1)) k hn h2n rfl (by ring)
      (by simp only [familyTwoRNum, familyTwoP1, familyTwoP2]; ring)

/-- Two-term hypergeometric recursion for `F(n, k) = (a)_k (b)_k / ((n)_k (2 n)_k)`
(Theorem 4.12 of `arXiv:2305.00626`). -/
theorem familyTwo_recurrence {a b n : ℝ}
    (hn : ∀ k : ℕ, n + k ≠ 0) (h2n : ∀ k : ℕ, 2 * n + k ≠ 0)
    (hconv : 1 < 3 * n - a - b)
    (h3n : (a + b - 3 * n - 1) * (a + b - 3 * n) * (a + b - 3 * n + 1) ≠ 0) :
    ∑' k : ℕ, familyTwoTerm a b n k =
      familyTwoG1 a b n + familyTwoG2 a b n * ∑' k : ℕ, familyTwoTerm a b (n + 1) k := by
  have hn1 := ne_zero_shift_one hn
  have h2n1 : ∀ k : ℕ, 2 * (n + 1) + k ≠ 0 := by
    rw [show 2 * (n + 1) = 2 * n + 2 by ring]; exact ne_zero_shift_two h2n
  have hn0 : n ≠ 0 := by simpa using hn 0
  have h2n0 : 2 * n ≠ 0 := by simpa using h2n 0
  have hd1' : a + b - 3 * n - 1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h3n)
  have hd2' : a + b - 3 * n ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h3n)
  have hd3' : a + b - 3 * n + 1 ≠ 0 := right_ne_zero_of_mul h3n
  have hp2_fac : familyTwoP2 a b n =
      2 * n ^ 2 * (2 * n + 1) * (a + b - 3 * n - 1) * (a + b - 3 * n) * (a + b - 3 * n + 1) := by
    simp only [familyTwoP2]; ring
  have hp2 : familyTwoP2 a b n ≠ 0 := by
    rw [hp2_fac]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn0)) (by simpa using h2n 1)) hd1') hd2') hd3'
  have hG_lim : Tendsto (fun k : ℕ ↦ familyTwoR a b n k * familyTwoTerm a b n k) atTop (𝓝 0) := by
    let Q : ℝ → ℝ := fun k ↦ familyTwoRNum a b n k
    obtain ⟨M, hM⟩ := exists_bound_quad_div_linear
      (Q 0) (Q 1 - Q 0 - (Q 2 - 2 * Q 1 + Q 0) / 2) ((Q 2 - 2 * Q 1 + Q 0) / 2) (2 * n)
    refine tendsto_poly_mul_poch_two_div_two_zero hn h2n (by linarith) ⟨M, ?_⟩
    filter_upwards [hM] with k hk; refine le_trans (le_of_eq ?_) hk; congr 1
    have hk_2n : (k : ℝ) + 2 * n ≠ 0 := by intro heq; apply h2n k; linear_combination heq
    have hR : familyTwoR a b n k = Q k / (2 * n + k) := by
      simp only [familyTwoR, Q]; rw [one_div, inv_mul_eq_div, div_eq_div_iff hk_2n (h2n k)]; ring
    rw [hR]; congr 1; simp only [Q, familyTwoRNum]; ring
  rw [tsum_zeilberger_recurrence (F_curr := familyTwoTerm a b n)
    (F_next := familyTwoTerm a b (n + 1)) (summable_poch_two_div_two hn h2n (by linarith))
    (summable_poch_two_div_two hn1 h2n1 (by linarith)) hG_lim hp2
    (familyTwo_zeilberger_diff hn h2n)]
  have hp1_fac : familyTwoP1 a b n =
      (a - 2 * n - 1) * (a - 2 * n) * (a - n) * (b - 2 * n - 1) * (b - 2 * n) * (b - n) := by
    simp only [familyTwoP1]; ring
  have hd1 : -1 + a + b - 3 * n ≠ 0 := by intro h; apply hd1'; linear_combination h
  have hd3 : 1 + a + b - 3 * n ≠ 0 := by intro h; apply hd3'; linear_combination h
  have hg1' : -(familyTwoR a b n 0 * familyTwoTerm a b n 0) / familyTwoP2 a b n =
      familyTwoG1 a b n := by
    rw [show familyTwoTerm a b n 0 = 1 by simp [familyTwoTerm], mul_one, hp2_fac,
      familyTwoR, familyTwoRNum, familyTwoG1, Nat.cast_zero, one_div, inv_mul_eq_div, neg_div,
      div_div]
    congr 1
    have hdenL : (0 + 2 * n) * (2 * n ^ 2 * (2 * n + 1) *
        (a + b - 3 * n - 1) * (a + b - 3 * n) * (a + b - 3 * n + 1)) ≠ 0 :=
      mul_ne_zero (by simpa using h2n0) (by rw [← hp2_fac]; exact hp2)
    have hdenR : 2 * (-1 + a + b - 3 * n) * (a + b - 3 * n) * (1 + a + b - 3 * n) * n ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd1) hd2') hd3) hn0
    rw [div_eq_div_iff hdenL hdenR]; ring
  rw [sub_eq_add_neg, hg1', hp1_fac, hp2_fac, familyTwoG2]; ring

/-- General rate-`4 / 27` series acceleration for `F(n, k) = (a)_k (b)_k / ((n)_k (2 n)_k)`. -/
theorem familyTwo_acceleration {a b n : ℝ}
    (hn : ∀ k : ℕ, n + k ≠ 0) (h2n : ∀ k : ℕ, 2 * n + k ≠ 0)
    (hconv : 1 < 3 * n - a - b)
    (h3n : ∀ j : ℕ,
      (a + b - 3 * (n + j) - 1) * (a + b - 3 * (n + j)) * (a + b - 3 * (n + j) + 1) ≠ 0) :
    ∑' j : ℕ, (∏ i ∈ Finset.range j, familyTwoG2 a b (n + i)) * familyTwoG1 a b (n + j) =
      ∑' k : ℕ, familyTwoTerm a b n k :=
  accel_of_rat_polys (F := familyTwoTerm a b)
    (fun j ↦ by
      have h2nj : ∀ k : ℕ, 2 * (n + j) + k ≠ 0 := fun k ↦ by
        have h := h2n (2 * j + k); push_cast at h ⊢; intro heq; apply h; linear_combination heq
      rw [show n + ((j + 1 : ℕ) : ℝ) = (n + j) + 1 by push_cast; ring]
      exact familyTwo_recurrence (ne_zero_add_nat hn j) h2nj
        (by linarith [Nat.cast_nonneg (α := ℝ) j]) (h3n j))
    6 [-a ^ 3 * b ^ 3 + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 - a ^ 2 * b ^ 2,
      5 * a ^ 3 * b ^ 2 + 5 * a ^ 2 * b ^ 3 - 3 * a ^ 3 * b - 10 * a ^ 2 * b ^ 2 -
        3 * a * b ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2,
      -8 * a ^ 3 * b - 25 * a ^ 2 * b ^ 2 - 8 * a * b ^ 3 + 2 * a ^ 3 + 23 * a ^ 2 * b +
        23 * a * b ^ 2 + 2 * b ^ 3 - 2 * a ^ 2 - 9 * a * b - 2 * b ^ 2,
      4 * a ^ 3 + 40 * a ^ 2 * b + 40 * a * b ^ 2 + 4 * b ^ 3 - 14 * a ^ 2 - 48 * a * b -
        14 * b ^ 2 + 6 * a + 6 * b,
      -20 * a ^ 2 - 64 * a * b - 20 * b ^ 2 + 28 * a + 28 * b - 4, 32 * a + 32 * b - 16, -16]
    [0, 0, 2 * a ^ 3 + 6 * a ^ 2 * b + 6 * a * b ^ 2 + 2 * b ^ 3 - 2 * a - 2 * b,
      4 * a ^ 3 + 12 * a ^ 2 * b + 12 * a * b ^ 2 + 4 * b ^ 3 - 18 * a ^ 2 - 36 * a * b -
        18 * b ^ 2 - 4 * a - 4 * b + 6,
      -36 * a ^ 2 - 72 * a * b - 36 * b ^ 2 + 54 * a + 54 * b + 12, 108 * a + 108 * b - 54, -108]
    (by norm_num) (by norm_num) (fun j ↦ by simp [Finset.sum_range_succ, familyTwoG2]; ring)
    4 [-a ^ 2 * b ^ 2,
      -2 * a + 2 * a ^ 2 - 2 * b + 2 * a * b + 5 * a ^ 2 * b + 2 * b ^ 2 + 5 * a * b ^ 2,
      6 - 6 * a - 8 * a ^ 2 - 6 * b - 27 * a * b - 8 * b ^ 2, 4 + 38 * a + 38 * b, -46]
    [0, 2 * a ^ 3 + 6 * a ^ 2 * b + 6 * a * b ^ 2 + 2 * b ^ 3 - 2 * a - 2 * b,
      -18 * a ^ 2 - 36 * a * b - 18 * b ^ 2 + 6, 54 * a + 54 * b, -54] (by norm_num)
    (fun j ↦ by simp [Finset.sum_range_succ, familyTwoG1]; ring)
    (by simpa [familyTwoTerm, zero_add] using
      exists_bound_shifted_poch_two_div_two a b 0 1 0 2 n zero_lt_one zero_lt_two)

private lemma familyTwo_rat_eval {a b n₀ rhs : ℝ} (scale : ℝ) (u l : List ℝ) (P : ℝ → ℝ)
    (wn wd : ℝ → ℝ) (hn₀ : 0 < n₀) (hab : a + b < 3 * n₀ - 1) (hscale : scale ≠ 0)
    (hwn : ∀ i : ℕ, wn i ≠ 0) (hwd : ∀ i : ℕ, wd i ≠ 0) (hl : ∀ y ∈ l, 0 < y)
    (hg1_num : ∀ x : ℝ,
      -(wn x * wd 0 * (a * (n₀ + x) * (2 - b * (2 + 5 * b) + 6 * (n₀ + x) + 27 * b * (n₀ + x) -
          38 * (n₀ + x) ^ 2) +
        a ^ 2 * (b ^ 2 - 5 * b * (n₀ + x) + 2 * (n₀ + x) * (-1 + 4 * (n₀ + x))) +
        2 * (n₀ + x) * (b + b * (3 - 19 * (n₀ + x)) * (n₀ + x) + b ^ 2 * (-1 + 4 * (n₀ + x)) +
          (n₀ + x) * (-3 + (n₀ + x) * (-2 + 23 * (n₀ + x)))))) =
      wd x * wn 0 * scale * P x * (2 * (-1 + a + b - 3 * (n₀ + x)) * (a + b - 3 * (n₀ + x)) *
        (1 + a + b - 3 * (n₀ + x)) * (n₀ + x)))
    (hg2_num : ∀ x : ℝ,
      -(27 * (a - 2 * (n₀ + x) - 1) * (a - 2 * (n₀ + x)) * (a - (n₀ + x)) *
          (b - 2 * (n₀ + x) - 1) * (b - 2 * (n₀ + x)) * (b - (n₀ + x)) *
          (l.map fun y ↦ y + x).prod * wd (x + 1) * wn x) =
      4 * (u.map fun z ↦ z + x).prod * wn (x + 1) * wd x * (2 * (n₀ + x) ^ 2 * (2 * (n₀ + x) + 1) *
        (a + b - 3 * (n₀ + x) - 1) * (a + b - 3 * (n₀ + x)) * (a + b - 3 * (n₀ + x) + 1)))
    (hval : ∑' k : ℕ, familyTwoTerm a b n₀ k = scale * rhs) :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j * pochRatio u l j * P j = rhs := by
  have hwn0 : wn 0 ≠ 0 := by simpa using hwn 0
  refine tsum_pochRatio_of_rat_rec (fun i : ℕ ↦ wn i / wd i) hscale
    (fun i ↦ div_ne_zero (hwn i) (hwd i))
    (familyTwo_acceleration (fun k ↦ by positivity) (fun k ↦ by positivity) (by linarith)
      (fun j ↦ by
        have hj := Nat.cast_nonneg (α := ℝ) j
        exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)))
    (fun j ↦ by
      have hj := Nat.cast_nonneg (α := ℝ) j
      have hden : 2 * (-1 + a + b - 3 * (n₀ + j)) * (a + b - 3 * (n₀ + j)) *
          (1 + a + b - 3 * (n₀ + j)) * (n₀ + j) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith))
          (by linarith)) (by linarith)) (by positivity)
      rw [familyTwoG1_def, div_div_div_eq, mul_neg, div_mul_div_comm, neg_div', Nat.cast_zero,
        div_eq_iff (mul_ne_zero (mul_ne_zero (hwd j) hwn0) hden)]
      convert hg1_num j using 1; ring)
    (fun i ↦ by
      have hi := Nat.cast_nonneg (α := ℝ) i
      have hden : 2 * (n₀ + i) ^ 2 * (2 * (n₀ + i) + 1) * (a + b - 3 * (n₀ + i) - 1) *
          (a + b - 3 * (n₀ + i)) * (a + b - 3 * (n₀ + i) + 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
          (by positivity)) (by positivity)) (by linarith)) (by linarith)) (by linarith)
      have hlprod : 0 < (l.map fun y ↦ y + (i : ℝ)).prod := List.prod_pos fun z hz ↦ by
        rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩; linarith [hl y hy]
      rw [familyTwoG2_def, neg_div', div_div_div_eq, div_mul_div_comm, div_mul_div_comm,
        div_eq_div_iff hden (mul_ne_zero (mul_ne_zero (by norm_num) hlprod.ne')
          (mul_ne_zero (hwd _) (hwn _)))]
      push_cast; convert hg2_num i using 1 <;> ring) hval

private lemma familyTwo_unit_ab_eval {a b scale rhs : ℝ} (u l : List ℝ) (P wn wd : ℝ → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hscale : scale ≠ 0)
    (hwn : ∀ i : ℕ, wn i ≠ 0) (hwd : ∀ i : ℕ, wd i ≠ 0) (hl : ∀ y ∈ l, 0 < y)
    (hg1_num : ∀ x : ℝ,
      -(wn x * wd 0 * (a * (1 + x) * (2 - b * (2 + 5 * b) + 6 * (1 + x) + 27 * b * (1 + x) -
          38 * (1 + x) ^ 2) +
        a ^ 2 * (b ^ 2 - 5 * b * (1 + x) + 2 * (1 + x) * (-1 + 4 * (1 + x))) +
        2 * (1 + x) * (b + b * (3 - 19 * (1 + x)) * (1 + x) + b ^ 2 * (-1 + 4 * (1 + x)) +
          (1 + x) * (-3 + (1 + x) * (-2 + 23 * (1 + x)))))) =
      wd x * wn 0 * scale * P x * (2 * (-1 + a + b - 3 * (1 + x)) * (a + b - 3 * (1 + x)) *
        (1 + a + b - 3 * (1 + x)) * (1 + x)))
    (hg2_num : ∀ x : ℝ,
      -(27 * (a - 2 * (1 + x) - 1) * (a - 2 * (1 + x)) * (a - (1 + x)) *
          (b - 2 * (1 + x) - 1) * (b - 2 * (1 + x)) * (b - (1 + x)) *
          (l.map fun y ↦ y + x).prod * wd (x + 1) * wn x) =
      4 * (u.map fun z ↦ z + x).prod * wn (x + 1) * wd x * (2 * (1 + x) ^ 2 * (2 * (1 + x) + 1) *
        (a + b - 3 * (1 + x) - 1) * (a + b - 3 * (1 + x)) * (a + b - 3 * (1 + x) + 1)))
    (hval : 1 / (a * b * Real.Gamma a * Real.Gamma b) = scale * rhs) :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j * pochRatio u l j * P j = rhs := by
  refine familyTwo_rat_eval scale u l P wn wd zero_lt_one (by linarith) hscale hwn hwd hl
    hg1_num hg2_num ?_
  rw [show familyTwoTerm a b 1 = fun k ↦ poch a k * poch b k / (poch 1 k * poch 2 k) by
      ext k; simp [familyTwoTerm],
    tsum_poch_two_div_one_symm_eq_Gamma (fun k ↦ by positivity) (by linarith),
    Real.Gamma_two, show (2 : ℝ) - a - b = 1 by linarith, Real.Gamma_one, mul_one,
    show (2 : ℝ) - a = b + 1 by linarith, show (2 : ℝ) - b = a + 1 by linarith,
    Real.Gamma_add_one hb.ne', Real.Gamma_add_one ha.ne', ← hval]
  field_simp [ha.ne', hb.ne', (Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hb).ne']

private lemma familyTwo_term_half_eq_Gamma {a b : ℝ} (hab : a + b < 1 / 2) :
    ∑' k : ℕ, familyTwoTerm a b (1 / 2) k =
      Real.Gamma (1 / 2) * Real.Gamma (1 / 2 - a - b) /
        (Real.Gamma (1 / 2 - a) * Real.Gamma (1 / 2 - b)) := by
  rw [show familyTwoTerm a b (1 / 2) = fun k ↦ poch a k * poch b k / (poch 1 k * poch (1 / 2) k) by
      ext k; simp only [familyTwoTerm]; norm_num; ring]
  exact tsum_poch_two_div_one_symm_eq_Gamma (fun k ↦ by positivity) (by linarith)

/-- Example 4.13 of `arXiv:2305.00626`: `(a, b, n) = (1/4, 3/4, 1)` gives `8192 √2 / π`. -/
theorem example_4_13 :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j *
        pochRatio [1 / 4, 5 / 8, 3 / 4, 7 / 8, 9 / 8, 11 / 8] [1, 4 / 3, 3 / 2, 5 / 3, 2, 2] j *
        (11776 * (j : ℝ) ^ 4 + 36352 * (j : ℝ) ^ 3 + 40976 * (j : ℝ) ^ 2 +
          19856 * (j : ℝ) + 3465) = 8192 * Real.sqrt 2 / Real.pi := by
  refine familyTwo_unit_ab_eval (a := 1 / 4) (b := 3 / 4) (scale := 1 / 3072) _ _
    (fun x ↦ 11776 * x ^ 4 + 36352 * x ^ 3 + 40976 * x ^ 2 + 19856 * x + 3465)
    (fun x ↦ (3 * x + 1) * (3 * x + 2) * (x + 1) ^ 2) (fun _ ↦ 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ ↦ by positivity) (fun _ ↦ one_ne_zero) (by simp)
    (fun _ ↦ by ring) (fun _ ↦ by simp [List.prod_cons]; ring) ?_
  rw [mul_assoc (1 / 4 * (3 / 4)), Gamma_one_fourth_mul_Gamma_three_fourths]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2), Real.pi_ne_zero]; nlinarith

/-- Example 4.14 (`\eqref{motivatingsimilarCZ}`) of `arXiv:2305.00626`: `(a, b, n) = (1/2, 1/2, 1)`
gives `768 / π`. -/
theorem example_4_14 :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j *
        pochRatio [1 / 2, 3 / 4, 3 / 4, 5 / 4, 5 / 4] [1, 4 / 3, 5 / 3, 2, 2] j *
        (368 * (j : ℝ) ^ 3 + 952 * (j : ℝ) ^ 2 + 810 * (j : ℝ) + 225) = 768 / Real.pi := by
  refine familyTwo_unit_ab_eval (a := 1 / 2) (b := 1 / 2) (scale := 1 / 192) _ _
    (fun x ↦ 368 * x ^ 3 + 952 * x ^ 2 + 810 * x + 225)
    (fun x ↦ (3 * x + 1) * (3 * x + 2) * (x + 1) ^ 2) (fun x ↦ 2 * x + 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (by simp) (fun _ ↦ by ring) (fun _ ↦ by simp [List.prod_cons]; ring) ?_
  rw [Real.Gamma_one_half_eq]
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_nonneg
  field_simp [Real.pi_ne_zero]; nlinarith

/-- Example 4.15 (`\eqref{motivatingbbbbbbb}`) of `arXiv:2305.00626`: `(a, b, n) = (1/3, 2/3, 1)`
gives `2187 √3 / (4 π)`. -/
theorem example_4_15 :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j *
        pochRatio [1 / 3, 2 / 3, 5 / 6, 7 / 6] [1, 3 / 2, 2, 2] j *
        (621 * (j : ℝ) ^ 3 + 1503 * (j : ℝ) ^ 2 + 1164 * (j : ℝ) + 280) =
      2187 * Real.sqrt 3 / (4 * Real.pi) := by
  refine familyTwo_unit_ab_eval (a := 1 / 3) (b := 2 / 3) (scale := 1 / 243) _ _
    (fun x ↦ 621 * x ^ 3 + 1503 * x ^ 2 + 1164 * x + 280)
    (fun x ↦ (6 * x + 1) * (3 * x + 1) * (x + 1) ^ 2) (fun x ↦ 6 * x + 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by simp)
    (fun _ ↦ by ring) (fun _ ↦ by simp [List.prod_cons]; ring) ?_
  rw [mul_assoc (1 / 3 * (2 / 3)), Gamma_one_third_mul_Gamma_two_thirds]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3), Real.pi_ne_zero]; ring

/-- Example 4.16 of `arXiv:2305.00626`: `(a, b, n) = (1/6, 5/6, 1)` gives `279936 / (5 π)`. -/
theorem example_4_16 :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j *
        pochRatio [1 / 6, 7 / 12, 5 / 6, 11 / 12, 13 / 12, 17 / 12]
          [1, 4 / 3, 3 / 2, 5 / 3, 2, 2] j *
        (59616 * (j : ℝ) ^ 4 + 184032 * (j : ℝ) ^ 3 + 206748 * (j : ℝ) ^ 2 +
          99324 * (j : ℝ) + 17017) = 279936 / (5 * Real.pi) := by
  refine familyTwo_unit_ab_eval (a := 1 / 6) (b := 5 / 6) (scale := 1 / 15552) _ _
    (fun x ↦ 59616 * x ^ 4 + 184032 * x ^ 3 + 206748 * x ^ 2 + 99324 * x + 17017)
    (fun x ↦ (3 * x + 1) * (3 * x + 2) * (x + 1) ^ 2) (fun _ ↦ 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ ↦ by positivity) (fun _ ↦ one_ne_zero) (by simp)
    (fun _ ↦ by ring) (fun _ ↦ by simp [List.prod_cons]; ring) ?_
  rw [mul_assoc (1 / 6 * (5 / 6)), Gamma_one_sixth_mul_Gamma_five_sixths]
  field_simp [Real.pi_ne_zero]; ring

/-- Example 4.17 of `arXiv:2305.00626`: `(a, b, n) = (-3/4, -1/4, 1/2)` gives `3360 √2`. -/
theorem example_4_17 :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j *
        pochRatio [5 / 8, 3 / 4, 7 / 8, 9 / 8, 5 / 4, 11 / 8]
          [1 / 2, 1, 3 / 2, 3 / 2, 11 / 6, 13 / 6] j *
        (11776 * (j : ℝ) ^ 4 + 32256 * (j : ℝ) ^ 3 + 30224 * (j : ℝ) ^ 2 +
          11232 * (j : ℝ) + 1365) = 3360 * Real.sqrt 2 := by
  refine familyTwo_rat_eval (a := -3 / 4) (b := -1 / 4) (n₀ := 1 / 2) (1 / 3360) _ _
    (fun x ↦ 11776 * x ^ 4 + 32256 * x ^ 3 + 30224 * x ^ 2 + 11232 * x + 1365)
    (fun x ↦ (6 * x + 7) * (6 * x + 5) * (6 * x + 3) * (2 * x + 1)) (fun _ ↦ 1) (by norm_num)
    (by norm_num) (by norm_num) (fun _ ↦ by positivity) (fun _ ↦ one_ne_zero) (by simp)
    (fun _ ↦ by ring) (fun _ ↦ by simp [List.prod_cons]; ring) ?_
  rw [familyTwo_term_half_eq_Gamma (by norm_num)]; norm_num [Real.Gamma_one_half_eq]
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), mul_assoc (1 / 4), Gamma_one_fourth_mul_Gamma_three_fourths]
  have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_nonneg
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [Real.pi_ne_zero, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2),
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)).ne',
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)).ne']
  rw [hsqpi, hsq2]; ring

private lemma poch_div_poch_add_two {a : ℝ} (ha1 : ∀ m : ℕ, a + 1 + (m : ℝ) ≠ 0)
    (ha2 : ∀ m : ℕ, a + 2 + (m : ℝ) ≠ 0) (m : ℕ) :
    poch a (m + 1) / poch (a + 2) (m + 1) =
      a * (a + 1) / ((a + (m : ℝ) + 1) * (a + (m : ℝ) + 2)) := by
  have h1 : poch a (m + 2) = a * (a + 1) * poch (a + 2) m := by
    rw [poch_succ_left a (m + 1), poch_succ_left (a + 1) m]; ring
  have h2 : poch a (m + 2) = poch a (m + 1) * (a + (m : ℝ) + 1) := by
    rw [poch_succ a (m + 1)]; push_cast; ring
  have h3 : poch (a + 2) (m + 1) = poch (a + 2) m * (a + (m : ℝ) + 2) := by
    rw [poch_succ (a + 2) m]; ring
  have hden : poch (a + 2) (m + 1) ≠ 0 := poch_ne_zero fun k _ ↦ ha2 k
  rw [div_eq_div_iff hden (mul_ne_zero (by intro h; apply ha1 m; linear_combination h)
    (by intro h; apply ha2 m; linear_combination h))]
  linear_combination (a + (m : ℝ) + 2) * h1 - (a + (m : ℝ) + 2) * h2 - a * (a + 1) * h3

private lemma familyTwo_seed_4_18 :
    ∑' k : ℕ, familyTwoTerm (-2 / 3) (2 / 3) (4 / 3) k = 10 * Real.pi / (21 * Real.sqrt 3) := by
  have hs_all : Summable (familyTwoTerm (-2 / 3) (2 / 3) (4 / 3)) :=
    summable_poch_two_div_two (fun k ↦ by positivity) (fun k ↦ by positivity) (by norm_num)
  have hp1 : ∀ m : ℕ, poch (-2 / 3) (m + 1) / poch (4 / 3) (m + 1) =
      (-2 / 9) / (((m : ℝ) + 1 / 3) * ((m : ℝ) + 4 / 3)) := fun m ↦ by
    have h := poch_div_poch_add_two (a := -2 / 3)
      (fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) (fun _ ↦ by positivity) m
    rw [show (4 / 3 : ℝ) = -2 / 3 + 2 by norm_num, h]; ring
  have hp2 : ∀ m : ℕ, poch (2 / 3) (m + 1) / poch (8 / 3) (m + 1) =
      (10 / 9) / (((m : ℝ) + 5 / 3) * ((m : ℝ) + 8 / 3)) := fun m ↦ by
    have h := poch_div_poch_add_two (a := 2 / 3) (fun _ ↦ by positivity)
      (fun _ ↦ by positivity) m
    rw [show (8 / 3 : ℝ) = 2 / 3 + 2 by norm_num, h]; ring
  have hterm_eq : ∀ m : ℕ, familyTwoTerm (-2 / 3) (2 / 3) (4 / 3) (m + 1) =
      (10 / 21) * (1 / ((m : ℝ) + 1 / 3) - 1 / ((m : ℝ) + 2 / 3)) +
        ((-5 / 9) * (1 / ((m : ℝ) + 1 / 3) - 1 / ((m : ℝ) + 1 / 3 + 1)) +
          ((10 / 21) * (1 / ((m : ℝ) + 2 / 3) - 1 / ((m : ℝ) + 2 / 3 + 1)) +
            (-5 / 63) * (1 / ((m : ℝ) + 5 / 3) - 1 / ((m : ℝ) + 5 / 3 + 1)))) := fun m ↦ by
    rw [show familyTwoTerm (-2 / 3) (2 / 3) (4 / 3) (m + 1) =
          (poch (-2 / 3) (m + 1) / poch (4 / 3) (m + 1)) *
            (poch (2 / 3) (m + 1) / poch (8 / 3) (m + 1)) by
        simp only [familyTwoTerm]; rw [show (2 : ℝ) * (4 / 3) = 8 / 3 by norm_num]; ring,
      hp1, hp2]
    field_simp [(by positivity : (m : ℝ) + 1 / 3 ≠ 0), (by positivity : (m : ℝ) + 2 / 3 ≠ 0),
      (by positivity : (m : ℝ) + 4 / 3 ≠ 0), (by positivity : (m : ℝ) + 5 / 3 ≠ 0),
      (by positivity : (m : ℝ) + 8 / 3 ≠ 0)]; ring
  rw [hs_all.tsum_eq_zero_add]
  have hs1 := Summable.mul_left (10 / 21 : ℝ) summable_inv_third_sub_two_thirds
  have hs2 := Summable.mul_left (-5 / 9 : ℝ) (summable_inv_sub_add_one (1 / 3) (by norm_num))
  have hs3 := Summable.mul_left (10 / 21 : ℝ) (summable_inv_sub_add_one (2 / 3) (by norm_num))
  have hs4 := Summable.mul_left (-5 / 63 : ℝ) (summable_inv_sub_add_one (5 / 3) (by norm_num))
  rw [show familyTwoTerm (-2 / 3) (2 / 3) (4 / 3) 0 = 1 by simp [familyTwoTerm],
    tsum_congr hterm_eq, hs1.tsum_add (hs2.add (hs3.add hs4)),
    hs2.tsum_add (hs3.add hs4), hs3.tsum_add hs4,
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_inv_third_sub_two_thirds, tsum_inv_sub_add_one (1 / 3) (by norm_num),
    tsum_inv_sub_add_one (2 / 3) (by norm_num), tsum_inv_sub_add_one (5 / 3) (by norm_num)]; ring

/-- Example 4.18 (`\eqref{motivatingpiroot}`) of `arXiv:2305.00626`:
`(a, b, n) = (-2/3, 2/3, 4/3)` gives `480 π / (7 √3)`. -/
theorem example_4_18 :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j *
        pochRatio [2 / 3, 1, 3 / 2, 13 / 6] [4 / 3, 11 / 6, 7 / 3, 7 / 3] j *
        (69 * (j : ℝ) ^ 3 + 247 * (j : ℝ) ^ 2 + 284 * (j : ℝ) + 104) =
      480 * Real.pi / (7 * Real.sqrt 3) := by
  refine familyTwo_rat_eval (a := -2 / 3) (b := 2 / 3) (n₀ := 4 / 3) (1 / 144) _ _
    (fun x ↦ 69 * x ^ 3 + 247 * x ^ 2 + 284 * x + 104)
    (fun x ↦ (3 * x + 1) * (x + 1) * (3 * x + 4) ^ 2) (fun x ↦ 3 * x + 1)
    (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (by simp) (fun _ ↦ by ring) (fun _ ↦ by simp [List.prod_cons]; ring) ?_
  rw [familyTwo_seed_4_18]; field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]; ring

/-- Example 4.19 of `arXiv:2305.00626`: `(a, b, n) = (-5/6, -1/6, 1/2)` gives `25515 √3 / 8`. -/
theorem example_4_19 :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j *
        pochRatio [7 / 12, 2 / 3, 11 / 12, 13 / 12, 4 / 3, 17 / 12]
          [1 / 2, 1, 3 / 2, 3 / 2, 11 / 6, 13 / 6] j *
        (14904 * (j : ℝ) ^ 4 + 40824 * (j : ℝ) ^ 3 + 38079 * (j : ℝ) ^ 2 +
          13932 * (j : ℝ) + 1624) = 25515 * Real.sqrt 3 / 8 := by
  refine familyTwo_rat_eval (a := -5 / 6) (b := -1 / 6) (n₀ := 1 / 2) (2 / 8505) _ _
    (fun x ↦ 14904 * x ^ 4 + 40824 * x ^ 3 + 38079 * x ^ 2 + 13932 * x + 1624)
    (fun x ↦ (6 * x + 7) * (6 * x + 5) * (6 * x + 3) * (2 * x + 1)) (fun _ ↦ 1) (by norm_num)
    (by norm_num) (by norm_num) (fun _ ↦ by positivity) (fun _ ↦ one_ne_zero) (by simp)
    (fun _ ↦ by ring) (fun _ ↦ by simp [List.prod_cons]; ring) ?_
  rw [familyTwo_term_half_eq_Gamma (by norm_num)]; norm_num [Real.Gamma_one_half_eq]
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num)]
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_nonneg
  field_simp [Real.pi_ne_zero, hs3,
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).ne',
    (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne']
  calc Real.sqrt Real.pi ^ 2 * 3 * 8505 * 8
      = (2 * Real.pi / Real.sqrt 3) * (Real.sqrt 3 * 102060) := by
          field_simp [hs3]; linear_combination 204120 * hsqpi
    _ = 2 ^ 2 * Real.Gamma (1 / 3) * Real.Gamma (2 / 3) * 25515 * Real.sqrt 3 := by
          rw [mul_assoc (2 ^ 2), Gamma_one_third_mul_Gamma_two_thirds]; ring

/-- Example 4.20 of `arXiv:2305.00626`: `(a, b, n) = (-2/3, -1/6, 1/2)` gives `3360 * 2 ^ (1/3)`. -/
theorem example_4_20 :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j *
        pochRatio [7 / 12, 2 / 3, 5 / 6, 13 / 12, 7 / 6, 4 / 3]
          [1 / 2, 1, 13 / 9, 3 / 2, 16 / 9, 19 / 9] j *
        (14904 * (j : ℝ) ^ 4 + 38772 * (j : ℝ) ^ 3 + 34434 * (j : ℝ) ^ 2 +
          12039 * (j : ℝ) + 1330) = 3360 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  refine familyTwo_rat_eval (a := -2 / 3) (b := -1 / 6) (n₀ := 1 / 2) (1 / 3360) _ _
    (fun x ↦ 14904 * x ^ 4 + 38772 * x ^ 3 + 34434 * x ^ 2 + 12039 * x + 1330)
    (fun x ↦ (9 * x + 10) * (9 * x + 7) * (9 * x + 4) * (2 * x + 1)) (fun _ ↦ 1) (by norm_num)
    (by norm_num) (by norm_num) (fun _ ↦ by positivity) (fun _ ↦ one_ne_zero) (by simp)
    (fun _ ↦ by ring) (fun _ ↦ by simp [List.prod_cons]; ring) ?_
  rw [familyTwo_term_half_eq_Gamma (by norm_num)]; norm_num [Real.Gamma_one_half_eq]
  rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    mul_assoc (1 / 6), Gamma_one_sixth_mul_Gamma_two_thirds]
  have h2pow : (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).ne',
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne',
    (Real.sqrt_ne_zero'.mpr Real.pi_pos)]
  rw [mul_assoc (3 : ℝ), h2pow]; ring

end FamilyTwo

end Papers.arxiv_2305_00626

end
