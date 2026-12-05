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

/-!
# Rate `4 / 27` Accelerations for `(a)_k (b)_k / ((n)_k (a + 2 n)_k)` and `((2 n)_k (a + n)_k)`

This module formalizes Sections 4.6 and 4.7 of Campbell and Levrie (`arXiv:2305.00626`),
establishing the Zeilberger-based two-term recursions, rate-`4 / 27` series accelerations, and all
six Chu-style hypergeometric series evaluations (Examples 4.33–4.38).

## Main declarations

* **Section 4.6 (`(a)_k (b)_k / ((n)_k (a + 2 n)_k)`)**:
  `Papers.arxiv_2305_00626.familySixTerm`, `familySixG1`, `familySixG2`,
  `familySix_recurrence`, `familySix_acceleration`,
  `example_4_33`, `example_4_34`, `example_4_35`.
* **Section 4.7 (`(a)_k (b)_k / ((2 n)_k (a + n)_k)`)**:
  `Papers.arxiv_2305_00626.familySevenTerm`,
  `familySeven_quarter_quarter_recurrence`, `familySeven_quarter_quarter_acceleration`,
  `familySeven_third_third_recurrence`, `familySeven_third_third_acceleration`,
  `familySeven_third_sixth_recurrence`, `familySeven_third_sixth_acceleration`,
  `example_4_36`, `example_4_37`, `example_4_38`.

## Source correspondence

* `FreeV48.tex` (`arXiv:2305.00626`):
  - Section 4.6:
    `familySixTerm`, `familySixG1`, `familySixG2`, `familySix_recurrence`,
    `familySix_acceleration`, and Examples 4.33–4.35.
  - Section 4.7: `familySevenTerm`,
    certified recurrences and accelerations for `(a, b) ∈ {(1/4, 1/4), (1/3, 1/3), (1/3, 1/6)}`,
    and Examples 4.36–4.38 (including `\eqref{45sqrt2}`).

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

/-! ## Section 4.6: `F(n, k) = (a)_k (b)_k / ((n)_k (a + 2 n)_k)` (Theorem 4.32, Ex. 4.33–4.35) -/

section FamilySix

/-- The hypergeometric term `F(n, k) = (a)_k (b)_k / ((n)_k (a + 2 n)_k)`
from Section 4.6 (`\eqref{Fnka2nk}`) of `arXiv:2305.00626`. -/
def familySixTerm (a b n : ℝ) (k : ℕ) : ℝ := poch a k * poch b k / (poch n k * poch (a + 2 * n) k)

/-- Unfolding lemma for `familySixTerm`. -/
theorem familySixTerm_def (a b n : ℝ) (k : ℕ) :
    familySixTerm a b n k = poch a k * poch b k / (poch n k * poch (a + 2 * n) k) := by
  rw [familySixTerm]

/-- The inhomogeneous term `g₁(n)` in Theorem 4.32. -/
def familySixG1 (a b n : ℝ) : ℝ :=
  (a * (-1 + b) * b - (2 * a ^ 2 - 2 * (-1 + b) * b + a * (-3 + b * (3 + b))) * n -
      2 * (-3 + a + 2 * a ^ 2 - 8 * a * b + b * (3 + 4 * b)) * n ^ 2 +
      (4 - 31 * a + 38 * b) * n ^ 3 - 46 * n ^ 4) /
    ((-1 + b - 3 * n) * (b - 3 * n) * (1 + b - 3 * n) * (a + 2 * n))

/-- Unfolding lemma for `familySixG1`. -/
theorem familySixG1_def (a b n : ℝ) :
    familySixG1 a b n =
      (a * (-1 + b) * b - (2 * a ^ 2 - 2 * (-1 + b) * b + a * (-3 + b * (3 + b))) * n -
          2 * (-3 + a + 2 * a ^ 2 - 8 * a * b + b * (3 + 4 * b)) * n ^ 2 +
          (4 - 31 * a + 38 * b) * n ^ 3 - 46 * n ^ 4) /
        ((-1 + b - 3 * n) * (b - 3 * n) * (1 + b - 3 * n) * (a + 2 * n)) := by
  rw [familySixG1]

/-- The recurrence multiplier `g₂(n)` in Theorem 4.32. -/
def familySixG2 (a b n : ℝ) : ℝ :=
  2 * (2 * n + 1) * (a - n) * (n - b) * (a - b + 2 * n) * (a - b + 2 * n + 1) /
    ((a + 2 * n) * (a + 2 * n + 1) * (b - 3 * n - 1) * (b - 3 * n) * (b - 3 * n + 1))

/-- Unfolding lemma for `familySixG2`. -/
theorem familySixG2_def (a b n : ℝ) :
    familySixG2 a b n =
      2 * (2 * n + 1) * (a - n) * (n - b) * (a - b + 2 * n) * (a - b + 2 * n + 1) /
        ((a + 2 * n) * (a + 2 * n + 1) * (b - 3 * n - 1) * (b - 3 * n) * (b - 3 * n + 1)) := by
  rw [familySixG2]

private def familySixRNum (a b n k : ℝ) : ℝ :=
  (a + 2 * n) * (1 + a + 2 * n) *
    ((-1 + b) * b * (-1 + k) * (a + k) +
      (2 * a ^ 2 + 3 * (-1 + k) * k + b ^ 2 * (-2 + 5 * k) +
        a * (-3 + b * (3 + b - 8 * k) + 5 * k) + b * (2 + k - 6 * k ^ 2)) * n +
      (-6 + 4 * a ^ 2 + 8 * b ^ 2 + b * (6 - 28 * k) + k * (4 + 9 * k) +
        a * (2 - 16 * b + 15 * k)) * n ^ 2 +
      (-4 + 31 * a - 38 * b + 39 * k) * n ^ 3 + 46 * n ^ 4)

private def familySixR (a b n : ℝ) (k : ℕ) : ℝ :=
  (1 / (a + (k : ℝ) + 2 * n)) * familySixRNum a b n k

private def familySixP1 (a b n : ℝ) : ℝ :=
  4 * a ^ 3 * b * n - 4 * a ^ 3 * n ^ 2 - 8 * a ^ 2 * b ^ 2 * n + 20 * a ^ 2 * b * n ^ 2 -
    12 * a ^ 2 * n ^ 3 + 4 * a * b ^ 3 * n - 12 * a * b ^ 2 * n ^ 2 + 8 * a * b * n ^ 3 -
    4 * b ^ 3 * n ^ 2 + 20 * b ^ 2 * n ^ 3 - 32 * b * n ^ 4 + 16 * n ^ 5 + 2 * a ^ 3 * b -
    2 * a ^ 3 * n - 4 * a ^ 2 * b ^ 2 + 14 * a ^ 2 * b * n - 10 * a ^ 2 * n ^ 2 + 2 * a * b ^ 3 -
    10 * a * b ^ 2 * n + 12 * a * b * n ^ 2 - 4 * a * n ^ 3 - 2 * b ^ 3 * n + 14 * b ^ 2 * n ^ 2 -
    28 * b * n ^ 3 + 16 * n ^ 4 + 2 * a ^ 2 * b - 2 * a ^ 2 * n - 2 * a * b ^ 2 + 4 * a * b * n -
    2 * a * n ^ 2 + 2 * b ^ 2 * n - 6 * b * n ^ 2 + 4 * n ^ 3

private def familySixP2 (a b n : ℝ) : ℝ :=
  -4 * a * b * n - a ^ 2 * b - 27 * a ^ 2 * n ^ 3 - 108 * n ^ 5 + 27 * a ^ 2 * b * n ^ 2 -
    36 * a * b ^ 2 * n ^ 2 + 108 * a * b * n ^ 3 - 4 * b * n ^ 2 - 18 * b ^ 2 * n ^ 2 +
    54 * b * n ^ 3 - a * b + 2 * b ^ 3 * n + 4 * a * b ^ 3 * n - 9 * a ^ 2 * b ^ 2 * n +
    12 * a * n ^ 2 + 3 * a * n + a * b ^ 3 - 54 * n ^ 4 + 12 * n ^ 3 + 6 * n ^ 2 - 2 * n * b +
    27 * a * b * n ^ 2 - 9 * a * b ^ 2 * n + 3 * a ^ 2 * n + a ^ 2 * b ^ 3 + 4 * b ^ 3 * n ^ 2 -
    36 * b ^ 2 * n ^ 3 + 108 * b * n ^ 4 - 108 * a * n ^ 4 - 27 * a * n ^ 3

private lemma familySix_zeilberger_diff {a b n : ℝ}
    (hn : ∀ k : ℕ, n + k ≠ 0) (ha2n : ∀ k : ℕ, a + 2 * n + k ≠ 0) (k : ℕ) :
    familySixP1 a b n * familySixTerm a b (n + 1) k +
        familySixP2 a b n * familySixTerm a b n k =
      familySixR a b n (k + 1) * familySixTerm a b n (k + 1) -
        familySixR a b n k * familySixTerm a b n k := by
  simpa only [familySixTerm, familySixR, one_div, inv_mul_eq_div, Nat.cast_succ,
      show a + ((k : ℝ) + 1) + 2 * n = a + 2 * n + (k : ℝ) + 1 by ring,
      show a + (k : ℝ) + 2 * n = a + 2 * n + (k : ℝ) by ring] using
    zeilberger_diff_shift1_shift2 (a := a) (b := b) (u := n) (v := a + 2 * n)
      (u' := n + 1) (v' := a + 2 * (n + 1)) (p1 := familySixP1 a b n) (p2 := familySixP2 a b n)
      (q0 := familySixRNum a b n k) (q1 := familySixRNum a b n (k + 1)) k hn ha2n rfl (by ring)
      (by simp only [familySixRNum, familySixP1, familySixP2]; ring)

/-- Two-term hypergeometric recursion for `F(n, k) = (a)_k (b)_k / ((n)_k (a + 2 n)_k)`
(Theorem 4.32 of `arXiv:2305.00626`). -/
theorem familySix_recurrence {a b n : ℝ}
    (hn : ∀ k : ℕ, n + k ≠ 0) (ha2n : ∀ k : ℕ, a + 2 * n + k ≠ 0)
    (hconv : 1 < 3 * n - b)
    (h3n : (b - 3 * n - 1) * (b - 3 * n) * (b - 3 * n + 1) ≠ 0) :
    ∑' k : ℕ, familySixTerm a b n k =
      familySixG1 a b n + familySixG2 a b n * ∑' k : ℕ, familySixTerm a b (n + 1) k := by
  have hn1 := ne_zero_shift_one hn; have ha2n0 : a + 2 * n ≠ 0 := by simpa using ha2n 0
  have ha2n1 : ∀ k : ℕ, a + 2 * (n + 1) + k ≠ 0 := by
    rw [show a + 2 * (n + 1) = (a + 2 * n) + 2 by ring]; exact ne_zero_shift_two ha2n
  have hd1' : b - 3 * n - 1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h3n)
  have hd2' : b - 3 * n ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h3n)
  have hd3' : b - 3 * n + 1 ≠ 0 := right_ne_zero_of_mul h3n
  have hp2_fac : familySixP2 a b n =
      (a + 2 * n) * (a + 2 * n + 1) * (b - 3 * n - 1) * (b - 3 * n) * (b - 3 * n + 1) := by
    simp only [familySixP2]; ring
  have hp2 : familySixP2 a b n ≠ 0 := by
    rw [hp2_fac]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero ha2n0 (by simpa using ha2n 1)) hd1') hd2') hd3'
  have hG_lim : Tendsto (fun k : ℕ ↦ familySixR a b n k * familySixTerm a b n k) atTop (𝓝 0) := by
    let Q : ℝ → ℝ := fun k ↦ familySixRNum a b n k
    obtain ⟨M, hM⟩ := exists_bound_quad_div_linear
      (Q 0) (Q 1 - Q 0 - (Q 2 - 2 * Q 1 + Q 0) / 2) ((Q 2 - 2 * Q 1 + Q 0) / 2) (a + 2 * n)
    refine tendsto_poly_mul_poch_two_div_two_zero hn ha2n (by linarith) ⟨M, ?_⟩
    filter_upwards [hM] with k hk; refine le_trans (le_of_eq ?_) hk; congr 1
    have hd_k : a + (k : ℝ) + 2 * n ≠ 0 := by intro heq; apply ha2n k; linear_combination heq
    have hR : familySixR a b n k = Q k / (a + 2 * n + k) := by
      simp only [familySixR, Q]; rw [one_div, inv_mul_eq_div, div_eq_div_iff hd_k (ha2n k)]; ring
    rw [hR]; congr 1; simp only [Q, familySixRNum]; ring
  rw [tsum_zeilberger_recurrence (F_curr := familySixTerm a b n)
    (F_next := familySixTerm a b (n + 1)) (summable_poch_two_div_two hn ha2n (by linarith))
    (summable_poch_two_div_two hn1 ha2n1 (by linarith)) hG_lim hp2
    (familySix_zeilberger_diff hn ha2n)]
  have hp1_fac : familySixP1 a b n =
      -2 * (2 * n + 1) * (a - n) * (n - b) * (a - b + 2 * n) * (a - b + 2 * n + 1) := by
    simp only [familySixP1]; ring
  have hd1 : -1 + b - 3 * n ≠ 0 := by intro h; apply hd1'; linear_combination h
  have hd3 : 1 + b - 3 * n ≠ 0 := by intro h; apply hd3'; linear_combination h
  have hg1_eq : -(familySixR a b n 0 * familySixTerm a b n 0) / familySixP2 a b n =
      familySixG1 a b n := by
    rw [show familySixTerm a b n 0 = 1 by simp [familySixTerm], mul_one, hp2_fac,
      familySixR, familySixRNum, familySixG1, Nat.cast_zero, one_div, inv_mul_eq_div, neg_div,
      div_div]
    have hdenL : (a + 0 + 2 * n) * ((a + 2 * n) * (a + 2 * n + 1) *
        (b - 3 * n - 1) * (b - 3 * n) * (b - 3 * n + 1)) ≠ 0 :=
      mul_ne_zero (by simpa using ha2n0) (by rw [← hp2_fac]; exact hp2)
    have hdenR : (-1 + b - 3 * n) * (b - 3 * n) * (1 + b - 3 * n) * (a + 2 * n) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2') hd3) ha2n0
    rw [neg_div', div_eq_div_iff hdenL hdenR]; ring
  rw [sub_eq_add_neg, hg1_eq, hp1_fac, hp2_fac, familySixG2]; ring

/-- General rate-`4 / 27` series acceleration for `F(n, k) = (a)_k (b)_k / ((n)_k (a + 2 n)_k)`. -/
theorem familySix_acceleration {a b n : ℝ}
    (hn : ∀ k : ℕ, n + k ≠ 0) (ha2n : ∀ k : ℕ, a + 2 * n + k ≠ 0)
    (hconv : 1 < 3 * n - b)
    (h3n : ∀ j : ℕ, (b - 3 * (n + j) - 1) * (b - 3 * (n + j)) * (b - 3 * (n + j) + 1) ≠ 0) :
    ∑' j : ℕ, (∏ i ∈ Finset.range j, familySixG2 a b (n + i)) * familySixG1 a b (n + j) =
      ∑' k : ℕ, familySixTerm a b n k :=
  accel_of_rat_polys (F := familySixTerm a b)
    (fun j ↦ by
      have ha2nj : ∀ k : ℕ, a + 2 * (n + j) + k ≠ 0 := fun k ↦ by
        have h := ha2n (2 * j + k); push_cast at h ⊢; intro heq; apply h; linear_combination heq
      rw [show n + ((j + 1 : ℕ) : ℝ) = (n + j) + 1 by push_cast; ring]
      exact familySix_recurrence (ne_zero_add_nat hn j) ha2nj
        (by linarith [Nat.cast_nonneg (α := ℝ) j]) (h3n j))
    5 [-2 * a ^ 3 * b + 4 * a ^ 2 * b ^ 2 - 2 * a * b ^ 3 - 2 * a ^ 2 * b + 2 * a * b ^ 2,
      2 * a ^ 3 + 2 * b ^ 3 + 2 * a ^ 2 - 2 * b ^ 2 - 4 * a ^ 3 * b + 8 * a ^ 2 * b ^ 2 -
        4 * a * b ^ 3 - 14 * a ^ 2 * b + 10 * a * b ^ 2 - 4 * a * b,
      4 * a ^ 3 - 20 * a ^ 2 * b + 12 * a * b ^ 2 + 4 * b ^ 3 + 10 * a ^ 2 - 12 * a * b -
        14 * b ^ 2 + 2 * a + 6 * b,
      12 * a ^ 2 - 8 * a * b - 20 * b ^ 2 + 4 * a + 28 * b - 4, 32 * b - 16, -16]
    [a * (a + 1) * (b * (b ^ 2 - 1)),
      (4 * a + 2) * (b * (b ^ 2 - 1)) + a * (a + 1) * (3 - 9 * b ^ 2),
      4 * (b * (b ^ 2 - 1)) + (4 * a + 2) * (3 - 9 * b ^ 2) + a * (a + 1) * (27 * b),
      4 * (3 - 9 * b ^ 2) + (4 * a + 2) * (27 * b) + a * (a + 1) * (-27),
      108 * b + (4 * a + 2) * (-27), -108]
    (by norm_num) (by norm_num) (fun _ ↦ by simp [Finset.sum_range_succ, familySixG2]; ring)
    4 [a * (-1 + b) * b, -(2 * a ^ 2 - 2 * (-1 + b) * b + a * (-3 + b * (3 + b))),
      -2 * (-3 + a + 2 * a ^ 2 - 8 * a * b + b * (3 + 4 * b)), 4 - 31 * a + 38 * b, -46]
    [a * (b * (b ^ 2 - 1)), 2 * (b * (b ^ 2 - 1)) + a * (3 - 9 * b ^ 2),
      2 * (3 - 9 * b ^ 2) + 27 * a * b, 54 * b - 27 * a, -54]
    (by norm_num) (fun _ ↦ by simp [Finset.sum_range_succ, familySixG1]; ring)
    (by simpa [familySixTerm, zero_add] using
      exists_bound_shifted_poch_two_div_two a b 0 1 a 2 n zero_lt_one zero_lt_two)

private lemma familySix_diag_eval (a : ℝ) {rhs : ℝ} (scale : ℝ) (u l : List ℝ) (P : ℝ → ℝ)
    (wn wd : ℝ → ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hscale : scale ≠ 0)
    (hwn : ∀ i : ℕ, 0 < wn i) (hwd : ∀ i : ℕ, 0 < wd i) (hl : ∀ y ∈ l, 0 < y)
    (hg1_num : ∀ x : ℝ,
      wn x * wd 0 * (a * (-1 + a) * a -
        (2 * a ^ 2 - 2 * (-1 + a) * a + a * (-3 + a * (3 + a))) * (1 + x) -
        2 * (-3 + a + 2 * a ^ 2 - 8 * a * a + a * (3 + 4 * a)) * (1 + x) ^ 2 +
        (4 - 31 * a + 38 * a) * (1 + x) ^ 3 - 46 * (1 + x) ^ 4) =
      wd x * wn 0 * scale * P x *
        ((-1 + a - 3 * (1 + x)) * (a - 3 * (1 + x)) * (1 + a - 3 * (1 + x)) * (a + 2 * (1 + x))))
    (hg2_num : ∀ x : ℝ,
      27 * (2 * (2 * (1 + x) + 1) * (a - (1 + x)) * ((1 + x) - a) *
          (a - a + 2 * (1 + x)) * (a - a + 2 * (1 + x) + 1)) *
        (l.map fun y ↦ y + x).prod * wd (x + 1) * wn x =
      4 * (u.map fun z ↦ z + x).prod * wn (x + 1) * wd x *
        ((a + 2 * (1 + x)) * (a + 2 * (1 + x) + 1) *
          (a - 3 * (1 + x) - 1) * (a - 3 * (1 + x)) * (a - 3 * (1 + x) + 1)))
    (hval : a * (a + 1) * (1 - a) * (Real.Gamma a * Real.Gamma (1 - a)) = scale * rhs) :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j * pochRatio u l j * P j = rhs := by
  refine tsum_pochRatio_of_rat_rec (fun i : ℕ ↦ wn i / wd i) hscale
    (fun i ↦ div_ne_zero (hwn i).ne' (hwd i).ne')
    (familySix_acceleration (a := a) (b := a) (n := 1)
      (fun k ↦ by positivity) (fun k ↦ by positivity) (by linarith)
      (fun j ↦ by
        have hj := Nat.cast_nonneg (α := ℝ) j
        exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)))
    (fun j ↦ by
      have hj := Nat.cast_nonneg (α := ℝ) j
      have hden : (-1 + a - 3 * (1 + j)) * (a - 3 * (1 + j)) *
          (1 + a - 3 * (1 + j)) * (a + 2 * (1 + j)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith))
          (by positivity)
      rw [familySixG1, div_div_div_eq, div_mul_div_comm,
        div_eq_iff (mul_ne_zero (mul_ne_zero (hwd j).ne' (hwn 0).ne') hden)]
      convert hg1_num j using 1 <;> ring)
    (fun i ↦ by
      have hi := Nat.cast_nonneg (α := ℝ) i
      have hden : (a + 2 * (1 + i)) * (a + 2 * (1 + i) + 1) *
          (a - 3 * (1 + i) - 1) * (a - 3 * (1 + i)) * (a - 3 * (1 + i) + 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (by positivity))
          (by linarith)) (by linarith)) (by linarith)
      have hlprod : 0 < (l.map fun y ↦ y + (i : ℝ)).prod := List.prod_pos fun z hz ↦ by
        rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩; linarith [hl y hy]
      rw [familySixG2, div_div_div_eq, div_mul_div_comm, div_mul_div_comm,
        div_eq_div_iff hden (mul_ne_zero (mul_ne_zero (by norm_num) hlprod.ne')
          (mul_ne_zero (hwd _).ne' (hwn _).ne'))]
      push_cast; convert hg2_num i using 1 <;> ring) ?_
  rw [show familySixTerm a a 1 = fun k ↦ poch a k * poch a k / (poch 1 k * poch (a + 2) k) by
      ext k; simp only [familySixTerm]; ring,
    tsum_poch_two_div_one_symm_eq_Gamma (fun k ↦ by positivity) (by linarith),
    show a + 2 - a - a = (1 - a) + 1 by ring, show a + 2 - a = 2 by ring,
    Real.Gamma_two, mul_one, div_one, show a + 2 = (a + 1) + 1 by ring,
    Real.Gamma_add_one (by linarith), Real.Gamma_add_one ha0.ne',
    Real.Gamma_add_one (by linarith), ← hval]; ring

/-- Example 4.33 of `arXiv:2305.00626`: `(a, b, n) = (1/4, 1/4, 1)` gives `155925 π / (128 √2)`. -/
theorem example_4_33 :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j *
        pochRatio [3 / 4, 3 / 4, 1, 3 / 2, 3 / 2] [19 / 12, 13 / 8, 23 / 12, 17 / 8, 9 / 4] j *
        (2944 * (j : ℝ) ^ 4 + 11408 * (j : ℝ) ^ 3 + 16288 * (j : ℝ) ^ 2 +
          10125 * (j : ℝ) + 2304) = 155925 * Real.pi / (128 * Real.sqrt 2) := by
  refine familySix_diag_eval (1 / 4) (4 / 10395) _ _
    (fun x ↦ 2944 * x ^ 4 + 11408 * x ^ 3 + 16288 * x ^ 2 + 10125 * x + 2304)
    (fun x ↦ (12 * x + 15) * (12 * x + 11) * (12 * x + 7) * (8 * x + 9)) (fun _ ↦ 1) (by norm_num)
    (by norm_num) (by norm_num) (fun _ ↦ by positivity) (fun _ ↦ zero_lt_one) (by simp)
    (fun _ ↦ by ring) (fun _ ↦ by simp [List.prod_cons]; ring) ?_
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, Gamma_one_fourth_mul_Gamma_three_fourths]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; nlinarith

/-- Example 4.34 of `arXiv:2305.00626`: `(a, b, n) = (1/3, 1/3, 1)` gives `24640 π / (81 √3)`. -/
theorem example_4_34 :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j *
        pochRatio [2 / 3, 1, 3 / 2, 3 / 2] [14 / 9, 17 / 9, 13 / 6, 20 / 9] j *
        (414 * (j : ℝ) ^ 3 + 1323 * (j : ℝ) ^ 2 + 1397 * (j : ℝ) + 486) =
      24640 * Real.pi / (81 * Real.sqrt 3) := by
  refine familySix_diag_eval (1 / 3) (3 / 1540) _ _
    (fun x ↦ 414 * x ^ 3 + 1323 * x ^ 2 + 1397 * x + 486)
    (fun x ↦ (9 * x + 11) * (9 * x + 8) * (9 * x + 5) * (6 * x + 7)) (fun x ↦ 3 * x + 2)
    (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (by simp) (fun _ ↦ by ring) (fun _ ↦ by simp [List.prod_cons]; ring) ?_
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, Gamma_one_third_mul_Gamma_two_thirds]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]; ring

/-- Example 4.35 of `arXiv:2305.00626`: `(a, b, n) = (1/6, 1/6, 1)` gives `1956955 π / 648`. -/
theorem example_4_35 :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j *
        pochRatio [5 / 6, 5 / 6, 1, 3 / 2, 3 / 2]
          [19 / 12, 29 / 18, 35 / 18, 25 / 12, 41 / 18] j *
        (9936 * (j : ℝ) ^ 4 + 38628 * (j : ℝ) ^ 3 + 55236 * (j : ℝ) ^ 2 +
          34315 * (j : ℝ) + 7776) = 1956955 * Real.pi / 648 := by
  refine familySix_diag_eval (1 / 6) (6 / 55913) _ _
    (fun x ↦ 9936 * x ^ 4 + 38628 * x ^ 3 + 55236 * x ^ 2 + 34315 * x + 7776)
    (fun x ↦ (18 * x + 23) * (18 * x + 17) * (18 * x + 11) * (12 * x + 13)) (fun _ ↦ 1)
    (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by positivity) (fun _ ↦ zero_lt_one)
    (by simp) (fun _ ↦ by ring) (fun _ ↦ by simp [List.prod_cons]; ring) ?_
  rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, Gamma_one_sixth_mul_Gamma_five_sixths]; ring

end FamilySix

/-! ## Section 4.7: `F(n, k) = (a)_k (b)_k / ((2 n)_k (a + n)_k)` (Ex. 4.36–4.38) -/

section FamilySeven

/-- The hypergeometric term `F(n, k) = (a)_k (b)_k / ((2 n)_k (a + n)_k)`
from Section 4.7 (`\eqref{Fakbk2nk}`) of `arXiv:2305.00626`. -/
def familySevenTerm (a b n : ℝ) (k : ℕ) : ℝ :=
  poch a k * poch b k / (poch (2 * n) k * poch (a + n) k)

/-- Unfolding lemma for `familySevenTerm`. -/
theorem familySevenTerm_def (a b n : ℝ) (k : ℕ) :
    familySevenTerm a b n k = poch a k * poch b k / (poch (2 * n) k * poch (a + n) k) := by
  rw [familySevenTerm]

private lemma certified_quad_recurrence {a b n : ℝ} {p1 p2 c0 c1 c2 : ℝ → ℝ}
    (h2n : ∀ k : ℕ, 2 * n + k ≠ 0) (han : ∀ k : ℕ, a + n + k ≠ 0)
    (hconv : 1 < 3 * n - b) (hp2 : p2 n ≠ 0)
    (hpoly : ∀ k : ℝ,
      p1 n * (2 * n * (2 * n + 1) * (a + n)) +
          p2 n * ((2 * n + k) * (2 * n + k + 1) * (a + n + k)) =
        -(c0 n + c1 n * (k + 1) + c2 n * (k + 1) ^ 2) * ((a + k) * (b + k)) +
          (c0 n + c1 n * k + c2 n * k ^ 2) * ((2 * n + k + 1) * (a + n + k))) :
    ∑' k : ℕ, familySevenTerm a b n k =
      c0 n / (2 * n * p2 n) + (-p1 n / p2 n) * ∑' k : ℕ, familySevenTerm a b (n + 1) k := by
  have h2n0 : 2 * n ≠ 0 := by simpa using h2n 0
  have h2n1 : ∀ k : ℕ, 2 * (n + 1) + k ≠ 0 := by
    rw [show 2 * (n + 1) = 2 * n + 2 by ring]; exact ne_zero_shift_two h2n
  have han1 : ∀ k : ℕ, a + (n + 1) + k ≠ 0 := by
    rw [show a + (n + 1) = (a + n) + 1 by ring]; exact ne_zero_shift_one han
  let R : ℕ → ℝ := fun k ↦ -(c0 n + c1 n * k + c2 n * (k : ℝ) ^ 2) / (2 * n + k)
  have hG_lim : Tendsto (fun k : ℕ ↦ R k * familySevenTerm a b n k) atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := exists_bound_quad_div_linear (-c0 n) (-c1 n) (-c2 n) (2 * n)
    refine tendsto_poly_mul_poch_two_div_two_zero h2n han (by linarith) ⟨M, ?_⟩
    filter_upwards [hM] with k hk; refine le_trans (le_of_eq ?_) hk; congr 1; simp only [R]; ring
  have hdiff : ∀ k : ℕ,
      p1 n * familySevenTerm a b (n + 1) k + p2 n * familySevenTerm a b n k =
        R (k + 1) * familySevenTerm a b n (k + 1) - R k * familySevenTerm a b n k := fun k ↦ by
    have h := zeilberger_diff_shift1_shift2 (a := a) (b := b) (u := a + n) (v := 2 * n)
      (u' := a + (n + 1)) (v' := 2 * (n + 1)) (p1 := p1 n) (p2 := p2 n)
      (q0 := -(c0 n + c1 n * k + c2 n * (k : ℝ) ^ 2))
      (q1 := -(c0 n + c1 n * ((k : ℝ) + 1) + c2 n * ((k : ℝ) + 1) ^ 2))
      k han h2n (by ring) (by ring) (by linear_combination hpoly k)
    simpa only [familySevenTerm, R, Nat.cast_succ,
      show 2 * n + ((k : ℝ) + 1) = 2 * n + (k : ℝ) + 1 by ring,
      mul_comm (poch (a + _) _) (poch (2 * _) _)] using h
  rw [tsum_zeilberger_recurrence (F_curr := familySevenTerm a b n)
    (F_next := familySevenTerm a b (n + 1)) (summable_poch_two_div_two h2n han (by linarith))
    (summable_poch_two_div_two h2n1 han1 (by linarith)) hG_lim hp2 hdiff]
  have hn0 : n ≠ 0 := by intro h; apply h2n0; simp [h]
  have hg1 : -(R 0 * familySevenTerm a b n 0) / p2 n = c0 n / (2 * n * p2 n) := by
    rw [show familySevenTerm a b n 0 = 1 by simp [familySevenTerm], mul_one]
    simp only [R, Nat.cast_zero]; field_simp [hn0, h2n0, hp2]; ring
  rw [sub_eq_add_neg, hg1]; ring

private lemma familySeven_accel_of_deg6_deg7 {a b n : ℝ} {p1 p2 c0 c1 c2 : ℝ → ℝ}
    (h2n : ∀ k : ℕ, 2 * n + k ≠ 0) (han : ∀ k : ℕ, a + n + k ≠ 0)
    (hconv : 1 < 3 * n - b) (hp2 : ∀ j : ℕ, p2 (n + j) ≠ 0)
    (hpoly : ∀ (j : ℕ) (k : ℝ),
      p1 (n + j) * (2 * (n + j) * (2 * (n + j) + 1) * (a + (n + j))) +
          p2 (n + j) * ((2 * (n + j) + k) * (2 * (n + j) + k + 1) * (a + (n + j) + k)) =
        -(c0 (n + j) + c1 (n + j) * (k + 1) + c2 (n + j) * (k + 1) ^ 2) * ((a + k) * (b + k)) +
          (c0 (n + j) + c1 (n + j) * k + c2 (n + j) * k ^ 2) *
            ((2 * (n + j) + k + 1) * (a + (n + j) + k)))
    (a6 b6 : List ℝ) (hb6 : b6.getD 6 0 ≠ 0) (hlim6 : a6.getD 6 0 / b6.getD 6 0 = 4 / 27)
    (hp1_eq : ∀ j : ℕ, ∑ i ∈ Finset.range 7, a6.getD i 0 * (n + j) ^ i = -p1 (n + j))
    (hp2_eq : ∀ j : ℕ, ∑ i ∈ Finset.range 7, b6.getD i 0 * (n + j) ^ i = p2 (n + j))
    (a7 b7 : List ℝ) (hb7 : b7.getD 7 0 ≠ 0)
    (hc0_eq : ∀ j : ℕ, ∑ i ∈ Finset.range 8, a7.getD i 0 * (n + j) ^ i = c0 (n + j))
    (hden7_eq : ∀ j : ℕ, ∑ i ∈ Finset.range 8, b7.getD i 0 * (n + j) ^ i =
      2 * (n + j) * p2 (n + j)) :
    ∑' j : ℕ, (∏ i ∈ Finset.range j, (-p1 (n + i) / p2 (n + i))) *
        (c0 (n + j) / (2 * (n + j) * p2 (n + j))) = ∑' k : ℕ, familySevenTerm a b n k :=
  accel_of_rat_polys (F := familySevenTerm a b)
    (g1 := fun x ↦ c0 x / (2 * x * p2 x)) (g2 := fun x ↦ -p1 x / p2 x)
    (fun j ↦ by
      have h2nj : ∀ k : ℕ, 2 * (n + j) + k ≠ 0 := fun k ↦ by
        have h := h2n (2 * j + k); push_cast at h ⊢; intro heq; apply h; linear_combination heq
      have hanj : ∀ k : ℕ, a + (n + j) + k ≠ 0 := fun k ↦ by
        have h := han (j + k); push_cast at h ⊢; intro heq; apply h; linear_combination heq
      rw [show n + ((j + 1 : ℕ) : ℝ) = (n + j) + 1 by push_cast; ring]
      exact certified_quad_recurrence h2nj hanj (by linarith [Nat.cast_nonneg (α := ℝ) j])
        (hp2 j) (hpoly j))
    6 a6 b6 hb6 hlim6 (fun j ↦ by rw [hp1_eq j, hp2_eq j]) 7 a7 b7 hb7
    (fun j ↦ by rw [hc0_eq j, hden7_eq j])
    (by simpa [familySevenTerm, zero_add] using
      exists_bound_shifted_poch_two_div_two a b 0 2 a 1 n zero_lt_two zero_lt_one)

private lemma familySeven_rat_eval {a b n₀ rhs : ℝ} (scale : ℝ) {p1 p2 c0 : ℝ → ℝ}
    (u l : List ℝ) (P : ℝ → ℝ) (w : ℝ → ℝ) (hn₀ : 0 < n₀) (hscale : scale ≠ 0)
    (hw : ∀ i : ℕ, 0 < w i) (hl : ∀ y ∈ l, 0 < y) (hp2 : ∀ i : ℕ, 0 < p2 (n₀ + i))
    (haccel : ∑' j : ℕ, (∏ i ∈ Finset.range j, (-p1 (n₀ + i) / p2 (n₀ + i))) *
        (c0 (n₀ + j) / (2 * (n₀ + j) * p2 (n₀ + j))) = ∑' k : ℕ, familySevenTerm a b n₀ k)
    (hg1_num : ∀ x : ℝ, w x * c0 (n₀ + x) = w 0 * scale * P x * (2 * (n₀ + x) * p2 (n₀ + x)))
    (hg2_num : ∀ x : ℝ,
      27 * (-p1 (n₀ + x)) * (l.map fun y ↦ y + x).prod * w x =
        4 * (u.map fun z ↦ z + x).prod * w (x + 1) * p2 (n₀ + x))
    (hval : ∑' k : ℕ, familySevenTerm a b n₀ k = scale * rhs) :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j * pochRatio u l j * P j = rhs :=
  tsum_pochRatio_of_rat_rec (g1 := fun x ↦ c0 x / (2 * x * p2 x))
    (g2 := fun x ↦ -p1 x / p2 x) (fun i : ℕ ↦ w i) hscale (fun i ↦ (hw i).ne') haccel
    (fun j ↦ by
      have hj := Nat.cast_nonneg (α := ℝ) j; have hp := hp2 j
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero (hw 0).ne'
        (mul_ne_zero (mul_ne_zero two_ne_zero (by linarith)) hp.ne'))]
      convert hg1_num j using 1; ring)
    (fun i ↦ by
      have hp := hp2 i
      have hlprod : 0 < (l.map fun y ↦ y + (i : ℝ)).prod := List.prod_pos fun z hz ↦ by
        rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩; linarith [hl y hy]
      rw [div_mul_div_comm, div_mul_div_comm,
        div_eq_div_iff hp.ne' (mul_ne_zero (mul_ne_zero (by norm_num) hlprod.ne') (hw i).ne')]
      push_cast; convert hg2_num i using 1; ring) hval

/-- Numerator polynomial `p₁(n)` for Section 4.7 with `(a, b) = (1/4, 1/4)`. -/
def f7_14_p1 (n : ℝ) : ℝ :=
  9 / 1024 * n - 33 / 256 * n ^ 2 + 1 / 4 * n ^ 3 + 5 / 2 * n ^ 4 - 4 * n ^ 5 - 16 * n ^ 6

/-- Denominator polynomial `p₂(n)` for Section 4.7 with `(a, b) = (1/4, 1/4)`. -/
def f7_14_p2 (n : ℝ) : ℝ :=
  -15 / 512 + 63 / 256 * n + 123 / 64 * n ^ 2 -
    45 / 8 * n ^ 3 - 30 * n ^ 4 + 27 * n ^ 5 + 108 * n ^ 6

/-- Certificate constant term `c₀(n)` for Section 4.7 with `(a, b) = (1/4, 1/4)`. -/
def f7_14_c0 (n : ℝ) : ℝ :=
  -3 / 64 * n + 47 / 128 * n ^ 2 + 199 / 64 * n ^ 3 - 35 / 4 * n ^ 4 -
    197 / 4 * n ^ 5 + 46 * n ^ 6 + 184 * n ^ 7

private def f7_14_c1 (n : ℝ) : ℝ :=
  -3 / 128 + 15 / 64 * n + 39 / 32 * n ^ 2 -
    129 / 16 * n ^ 3 - 93 / 4 * n ^ 4 + 69 * n ^ 5 + 156 * n ^ 6

private def f7_14_c2 (n : ℝ) : ℝ :=
  3 / 128 - 9 / 64 * n - 15 / 8 * n ^ 2 + 24 * n ^ 4 + 36 * n ^ 5

private lemma f7_14_p2_pos {x : ℝ} (hx : 1 / 2 ≤ x) : 0 < f7_14_p2 x := by
  rw [show f7_14_p2 x = 3 / 512 * (2 * x + 1) * (4 * x + 1) ^ 2 *
    (4 * x - 1) * (12 * x - 1) * (12 * x - 5) by simp only [f7_14_p2]; ring]
  have : 0 < 4 * x - 1 ∧ 0 < 12 * x - 1 ∧ 0 < 12 * x - 5 := ⟨by linarith, by linarith, by linarith⟩
  rcases this with ⟨h1, h2, h3⟩; positivity

private lemma f7_14_hpoly (m k : ℝ) :
    f7_14_p1 m * (2 * m * (2 * m + 1) * (1 / 4 + m)) +
      f7_14_p2 m * ((2 * m + k) * (2 * m + k + 1) * (1 / 4 + m + k)) =
    -(f7_14_c0 m + f7_14_c1 m * (k + 1) + f7_14_c2 m * (k + 1) ^ 2) *
        ((1 / 4 + k) * (1 / 4 + k)) +
      (f7_14_c0 m + f7_14_c1 m * k + f7_14_c2 m * k ^ 2) *
        ((2 * m + k + 1) * (1 / 4 + m + k)) := by
  simp only [f7_14_p1, f7_14_p2, f7_14_c0, f7_14_c1, f7_14_c2]; ring

/-- Two-term hypergeometric recursion for `F(n, k) = (1/4)_k (1/4)_k / ((2 n)_k (n + 1/4)_k)`
from Section 4.7 of `arXiv:2305.00626`. -/
theorem familySeven_quarter_quarter_recurrence {n : ℝ}
    (h2n : ∀ k : ℕ, 2 * n + k ≠ 0) (han : ∀ k : ℕ, 1 / 4 + n + k ≠ 0)
    (hconv : 5 / 4 < 3 * n) (hp2 : f7_14_p2 n ≠ 0) :
    ∑' k : ℕ, familySevenTerm (1 / 4) (1 / 4) n k =
      f7_14_c0 n / (2 * n * f7_14_p2 n) +
        (-f7_14_p1 n / f7_14_p2 n) * ∑' k : ℕ, familySevenTerm (1 / 4) (1 / 4) (n + 1) k :=
  certified_quad_recurrence h2n han (by linarith) hp2 (f7_14_hpoly n)

/-- Rate-`4 / 27` series acceleration for `F(n, k) = (1/4)_k (1/4)_k / ((2 n)_k (n + 1/4)_k)`
(`1 / 2 ≤ n`). -/
theorem familySeven_quarter_quarter_acceleration {n : ℝ} (hn : 1 / 2 ≤ n) :
    ∑' j : ℕ, (∏ i ∈ Finset.range j, (-f7_14_p1 (n + i) / f7_14_p2 (n + i))) *
        (f7_14_c0 (n + j) / (2 * (n + j) * f7_14_p2 (n + j))) =
      ∑' k : ℕ, familySevenTerm (1 / 4) (1 / 4) n k :=
  familySeven_accel_of_deg6_deg7 (fun k ↦ by positivity) (fun k ↦ by positivity) (by linarith)
    (fun j ↦ (f7_14_p2_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne')
    (fun j ↦ f7_14_hpoly (n + j)) [0, -9 / 1024, 33 / 256, -1 / 4, -5 / 2, 4, 16]
    [-15 / 512, 63 / 256, 123 / 64, -45 / 8, -30, 27, 108] (by norm_num) (by norm_num)
    (fun _ ↦ by simp [Finset.sum_range_succ, f7_14_p1]; ring)
    (fun _ ↦ by simp [Finset.sum_range_succ, f7_14_p2]; ring)
    [0, -3 / 64, 47 / 128, 199 / 64, -35 / 4, -197 / 4, 46, 184]
    [0, -15 / 256, 63 / 128, 123 / 32, -45 / 4, -60, 54, 216] (by norm_num)
    (fun _ ↦ by simp [Finset.sum_range_succ, f7_14_c0]; ring)
    (fun _ ↦ by simp [Finset.sum_range_succ, f7_14_p2]; ring)

/-- Example 4.36 (`\eqref{45sqrt2}`) of `arXiv:2305.00626`: `(a, b, n) = (1/4, 1/4, 1/2)`
gives `45 √2`. -/
theorem example_4_36 :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j *
        pochRatio [3 / 8, 3 / 8, 1 / 2, 7 / 8, 7 / 8] [3 / 4, 1, 13 / 12, 17 / 12, 7 / 4] j *
        (1472 * (j : ℝ) ^ 3 + 1840 * (j : ℝ) ^ 2 + 618 * (j : ℝ) + 45) = 45 * Real.sqrt 2 := by
  refine familySeven_rat_eval (1 / 45) _ _
    (fun x ↦ 1472 * x ^ 3 + 1840 * x ^ 2 + 618 * x + 45)
    (fun x ↦ (12 * x + 9) * (12 * x + 5) * (12 * x + 1)) (by norm_num) (by norm_num)
    (fun _ ↦ by positivity) (by simp)
    (fun i ↦ f7_14_p2_pos (by linarith [Nat.cast_nonneg (α := ℝ) i]))
    (familySeven_quarter_quarter_acceleration (n := 1 / 2) le_rfl)
    (fun _ ↦ by simp only [f7_14_p2, f7_14_c0]; ring)
    (fun _ ↦ by simp [f7_14_p1, f7_14_p2, List.prod_cons]; ring) ?_
  rw [show familySevenTerm (1 / 4) (1 / 4) (1 / 2) = fun k ↦
        poch (1 / 4) k * poch (1 / 4) k / (poch 1 k * poch (3 / 4) k) by
      ext k; simp only [familySevenTerm]; norm_num,
    tsum_poch_two_div_one_symm_eq_Gamma (fun k ↦ by positivity) (by norm_num)]
  norm_num [Real.Gamma_one_half_eq]
  rw [mul_comm (Real.Gamma (3 / 4)), Gamma_one_fourth_mul_Gamma_three_fourths]
  field_simp [Real.pi_ne_zero]; exact (Real.sq_sqrt Real.pi_nonneg).symm

/-- Numerator polynomial `p₁(n)` for Section 4.7 with `(a, b) = (1/3, 1/3)`. -/
def f7_13_p1 (n : ℝ) : ℝ :=
  4 / 243 * n - 4 / 27 * n ^ 2 - 4 / 27 * n ^ 3 + 28 / 9 * n ^ 4 - 16 * n ^ 6

/-- Denominator polynomial `p₂(n)` for Section 4.7 with `(a, b) = (1/3, 1/3)`. -/
def f7_13_p2 (n : ℝ) : ℝ :=
  -16 / 243 + 76 / 243 * n + 94 / 27 * n ^ 2 -
    130 / 27 * n ^ 3 - 38 * n ^ 4 + 18 * n ^ 5 + 108 * n ^ 6

/-- Certificate constant term `c₀(n)` for Section 4.7 with `(a, b) = (1/3, 1/3)`. -/
def f7_13_c0 (n : ℝ) : ℝ :=
  -8 / 81 * n + 34 / 81 * n ^ 2 + 424 / 81 * n ^ 3 - 70 / 9 * n ^ 4 -
    536 / 9 * n ^ 5 + 36 * n ^ 6 + 184 * n ^ 7

private def f7_13_c1 (n : ℝ) : ℝ :=
  -4 / 81 + 26 / 81 * n + 182 / 81 * n ^ 2 -
    260 / 27 * n ^ 3 - 302 / 9 * n ^ 4 + 182 / 3 * n ^ 5 + 156 * n ^ 6

private def f7_13_c2 (n : ℝ) : ℝ :=
  4 / 81 - 10 / 81 * n - 26 / 9 * n ^ 2 - 26 / 9 * n ^ 3 + 22 * n ^ 4 + 36 * n ^ 5

private lemma f7_13_p2_pos {x : ℝ} (hx : 2 / 3 ≤ x) : 0 < f7_13_p2 x := by
  rw [show f7_13_p2 x = 2 / 243 * (2 * x + 1) * (3 * x + 1) * (3 * x - 1) *
    (9 * x + 2) * (9 * x - 1) * (9 * x - 4) by simp only [f7_13_p2]; ring]
  have : 0 < 3 * x - 1 ∧ 0 < 9 * x - 1 ∧ 0 < 9 * x - 4 := ⟨by linarith, by linarith, by linarith⟩
  rcases this with ⟨h1, h2, h3⟩; positivity

private lemma f7_13_hpoly (m k : ℝ) :
    f7_13_p1 m * (2 * m * (2 * m + 1) * (1 / 3 + m)) +
      f7_13_p2 m * ((2 * m + k) * (2 * m + k + 1) * (1 / 3 + m + k)) =
    -(f7_13_c0 m + f7_13_c1 m * (k + 1) + f7_13_c2 m * (k + 1) ^ 2) *
        ((1 / 3 + k) * (1 / 3 + k)) +
      (f7_13_c0 m + f7_13_c1 m * k + f7_13_c2 m * k ^ 2) *
        ((2 * m + k + 1) * (1 / 3 + m + k)) := by
  simp only [f7_13_p1, f7_13_p2, f7_13_c0, f7_13_c1, f7_13_c2]; ring

/-- Two-term hypergeometric recursion for `F(n, k) = (1/3)_k (1/3)_k / ((2 n)_k (n + 1/3)_k)`
from Section 4.7 of `arXiv:2305.00626`. -/
theorem familySeven_third_third_recurrence {n : ℝ}
    (h2n : ∀ k : ℕ, 2 * n + k ≠ 0) (han : ∀ k : ℕ, 1 / 3 + n + k ≠ 0)
    (hconv : 4 / 3 < 3 * n) (hp2 : f7_13_p2 n ≠ 0) :
    ∑' k : ℕ, familySevenTerm (1 / 3) (1 / 3) n k =
      f7_13_c0 n / (2 * n * f7_13_p2 n) +
        (-f7_13_p1 n / f7_13_p2 n) * ∑' k : ℕ, familySevenTerm (1 / 3) (1 / 3) (n + 1) k :=
  certified_quad_recurrence h2n han (by linarith) hp2 (f7_13_hpoly n)

/-- Rate-`4 / 27` series acceleration for `F(n, k) = (1/3)_k (1/3)_k / ((2 n)_k (n + 1/3)_k)`
(`2 / 3 ≤ n`). -/
theorem familySeven_third_third_acceleration {n : ℝ} (hn : 2 / 3 ≤ n) :
    ∑' j : ℕ, (∏ i ∈ Finset.range j, (-f7_13_p1 (n + i) / f7_13_p2 (n + i))) *
        (f7_13_c0 (n + j) / (2 * (n + j) * f7_13_p2 (n + j))) =
      ∑' k : ℕ, familySevenTerm (1 / 3) (1 / 3) n k :=
  familySeven_accel_of_deg6_deg7 (fun k ↦ by positivity) (fun k ↦ by positivity) (by linarith)
    (fun j ↦ (f7_13_p2_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne')
    (fun j ↦ f7_13_hpoly (n + j)) [0, -4 / 243, 4 / 27, 4 / 27, -28 / 9, 0, 16]
    [-16 / 243, 76 / 243, 94 / 27, -130 / 27, -38, 18, 108] (by norm_num) (by norm_num)
    (fun _ ↦ by simp [Finset.sum_range_succ, f7_13_p1]; ring)
    (fun _ ↦ by simp [Finset.sum_range_succ, f7_13_p2]; ring)
    [0, -8 / 81, 34 / 81, 424 / 81, -70 / 9, -536 / 9, 36, 184]
    [0, -32 / 243, 152 / 243, 188 / 27, -260 / 27, -76, 36, 216] (by norm_num)
    (fun _ ↦ by simp [Finset.sum_range_succ, f7_13_c0]; ring)
    (fun _ ↦ by simp [Finset.sum_range_succ, f7_13_p2]; ring)

/-- Example 4.37 of `arXiv:2305.00626`: `(a, b, n) = (1/3, 1/3, 2/3)` gives `320 π / (9 √3)`. -/
theorem example_4_37 :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j *
        pochRatio [1 / 2, 1 / 2, 2 / 3, 1] [7 / 6, 11 / 9, 14 / 9, 17 / 9] j *
        (414 * (j : ℝ) ^ 3 + 702 * (j : ℝ) ^ 2 + 359 * (j : ℝ) + 54) =
      320 * Real.pi / (9 * Real.sqrt 3) := by
  refine familySeven_rat_eval (3 / 160) _ _
    (fun x ↦ 414 * x ^ 3 + 702 * x ^ 2 + 359 * x + 54)
    (fun x ↦ (9 * x + 8) * (9 * x + 5) * (9 * x + 2)) (by norm_num) (by norm_num)
    (fun _ ↦ by positivity) (by simp)
    (fun i ↦ f7_13_p2_pos (by linarith [Nat.cast_nonneg (α := ℝ) i]))
    (familySeven_third_third_acceleration (n := 2 / 3) le_rfl)
    (fun _ ↦ by simp only [f7_13_p2, f7_13_c0]; ring)
    (fun _ ↦ by simp [f7_13_p1, f7_13_p2, List.prod_cons]; ring) ?_
  rw [show familySevenTerm (1 / 3) (1 / 3) (2 / 3) = fun k ↦
        poch (1 / 3) k * poch (1 / 3) k / (poch 1 k * poch (4 / 3) k) by
      ext k; simp only [familySevenTerm]; norm_num; ring,
    tsum_poch_two_div_one_symm_eq_Gamma (fun k ↦ by positivity) (by norm_num)]
  norm_num [Real.Gamma_one, Real.Gamma_two]
  rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    mul_assoc (1 / 3), Gamma_one_third_mul_Gamma_two_thirds]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]; ring

/-- Numerator polynomial `p₁(n)` for Section 4.7 with `(a, b) = (1/3, 1/6)`. -/
def f7_16_p1 (n : ℝ) : ℝ :=
  5 / 5832 - 7 / 648 * n - 5 / 108 * n ^ 2 + 11 / 18 * n ^ 3 + n ^ 4 - 8 * n ^ 5 - 16 * n ^ 6

/-- Denominator polynomial `p₂(n)` for Section 4.7 with `(a, b) = (1/3, 1/6)`. -/
def f7_16_p2 (n : ℝ) : ℝ :=
  -35 / 1944 + 629 / 1944 * n + 203 / 324 * n ^ 2 -
    275 / 27 * n ^ 3 - 20 * n ^ 4 + 54 * n ^ 5 + 108 * n ^ 6

/-- Certificate constant term `c₀(n)` for Section 4.7 with `(a, b) = (1/3, 1/6)`. -/
def f7_16_c0 (n : ℝ) : ℝ :=
  -31 / 972 * n + 505 / 972 * n ^ 2 + 61 / 54 * n ^ 3 - 446 / 27 * n ^ 4 -
    296 / 9 * n ^ 5 + 92 * n ^ 6 + 184 * n ^ 7

private def f7_16_c1 (n : ℝ) : ℝ :=
  -5 / 324 + 23 / 81 * n + 7 / 108 * n ^ 2 -
    275 / 27 * n ^ 3 - 40 / 9 * n ^ 4 + 316 / 3 * n ^ 5 + 156 * n ^ 6

private def f7_16_c2 (n : ℝ) : ℝ :=
  5 / 324 - 77 / 324 * n - 31 / 27 * n ^ 2 + 52 / 9 * n ^ 3 + 32 * n ^ 4 + 36 * n ^ 5

private lemma f7_16_p2_pos {x : ℝ} (hx : 1 / 2 ≤ x) : 0 < f7_16_p2 x := by
  rw [show f7_16_p2 x = 1 / 1944 * (2 * x + 1) * (3 * x + 1) * (6 * x - 1) *
    (18 * x + 5) * (18 * x - 1) * (18 * x - 7) by simp only [f7_16_p2]; ring]
  have : 0 < 6 * x - 1 ∧ 0 < 18 * x - 1 ∧ 0 < 18 * x - 7 := ⟨by linarith, by linarith, by linarith⟩
  rcases this with ⟨h1, h2, h3⟩; positivity

private lemma f7_16_hpoly (m k : ℝ) :
    f7_16_p1 m * (2 * m * (2 * m + 1) * (1 / 3 + m)) +
      f7_16_p2 m * ((2 * m + k) * (2 * m + k + 1) * (1 / 3 + m + k)) =
    -(f7_16_c0 m + f7_16_c1 m * (k + 1) + f7_16_c2 m * (k + 1) ^ 2) *
        ((1 / 3 + k) * (1 / 6 + k)) +
      (f7_16_c0 m + f7_16_c1 m * k + f7_16_c2 m * k ^ 2) *
        ((2 * m + k + 1) * (1 / 3 + m + k)) := by
  simp only [f7_16_p1, f7_16_p2, f7_16_c0, f7_16_c1, f7_16_c2]; ring

/-- Two-term hypergeometric recursion for `F(n, k) = (1/3)_k (1/6)_k / ((2 n)_k (n + 1/3)_k)`
from Section 4.7 of `arXiv:2305.00626`. -/
theorem familySeven_third_sixth_recurrence {n : ℝ}
    (h2n : ∀ k : ℕ, 2 * n + k ≠ 0) (han : ∀ k : ℕ, 1 / 3 + n + k ≠ 0)
    (hconv : 7 / 6 < 3 * n) (hp2 : f7_16_p2 n ≠ 0) :
    ∑' k : ℕ, familySevenTerm (1 / 3) (1 / 6) n k =
      f7_16_c0 n / (2 * n * f7_16_p2 n) +
        (-f7_16_p1 n / f7_16_p2 n) * ∑' k : ℕ, familySevenTerm (1 / 3) (1 / 6) (n + 1) k :=
  certified_quad_recurrence h2n han (by linarith) hp2 (f7_16_hpoly n)

/-- Rate-`4 / 27` series acceleration for `F(n, k) = (1/3)_k (1/6)_k / ((2 n)_k (n + 1/3)_k)`
(`1 / 2 ≤ n`). -/
theorem familySeven_third_sixth_acceleration {n : ℝ} (hn : 1 / 2 ≤ n) :
    ∑' j : ℕ, (∏ i ∈ Finset.range j, (-f7_16_p1 (n + i) / f7_16_p2 (n + i))) *
        (f7_16_c0 (n + j) / (2 * (n + j) * f7_16_p2 (n + j))) =
      ∑' k : ℕ, familySevenTerm (1 / 3) (1 / 6) n k :=
  familySeven_accel_of_deg6_deg7 (fun k ↦ by positivity) (fun k ↦ by positivity) (by linarith)
    (fun j ↦ (f7_16_p2_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne')
    (fun j ↦ f7_16_hpoly (n + j)) [-5 / 5832, 7 / 648, 5 / 108, -11 / 18, -1, 8, 16]
    [-35 / 1944, 629 / 1944, 203 / 324, -275 / 27, -20, 54, 108] (by norm_num) (by norm_num)
    (fun _ ↦ by simp [Finset.sum_range_succ, f7_16_p1]; ring)
    (fun _ ↦ by simp [Finset.sum_range_succ, f7_16_p2]; ring)
    [0, -31 / 972, 505 / 972, 61 / 54, -446 / 27, -296 / 9, 92, 184]
    [0, -35 / 972, 629 / 972, 203 / 162, -550 / 27, -40, 108, 216] (by norm_num)
    (fun _ ↦ by simp [Finset.sum_range_succ, f7_16_c0]; ring)
    (fun _ ↦ by simp [Finset.sum_range_succ, f7_16_p2]; ring)

/-- Example 4.38 of `arXiv:2305.00626`: `(a, b, n) = (1/3, 1/6, 1/2)` gives `28 * 2 ^ (1/3)`. -/
theorem example_4_38 :
    ∑' j : ℕ, (4 / 27 : ℝ) ^ j *
        pochRatio [1 / 3, 5 / 12, 2 / 3, 11 / 12] [1, 10 / 9, 13 / 9, 16 / 9] j *
        (621 * (j : ℝ) ^ 3 + 828 * (j : ℝ) ^ 2 + 303 * (j : ℝ) + 26) =
      28 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  refine familySeven_rat_eval (1 / 28) _ _
    (fun x ↦ 621 * x ^ 3 + 828 * x ^ 2 + 303 * x + 26)
    (fun x ↦ (9 * x + 7) * (9 * x + 4) * (9 * x + 1)) (by norm_num) (by norm_num)
    (fun _ ↦ by positivity) (by simp)
    (fun i ↦ f7_16_p2_pos (by linarith [Nat.cast_nonneg (α := ℝ) i]))
    (familySeven_third_sixth_acceleration (n := 1 / 2) le_rfl)
    (fun _ ↦ by simp only [f7_16_p2, f7_16_c0]; ring)
    (fun _ ↦ by simp [f7_16_p1, f7_16_p2, List.prod_cons]; ring) ?_
  rw [show familySevenTerm (1 / 3) (1 / 6) (1 / 2) = fun k ↦
        poch (1 / 3) k * poch (1 / 6) k / (poch 1 k * poch (5 / 6) k) by
      ext k; simp only [familySevenTerm]; norm_num,
    tsum_poch_two_div_one_symm_eq_Gamma (fun k ↦ by positivity) (by norm_num)]
  norm_num [Real.Gamma_one_half_eq]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hpi2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_nonneg
  have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) = 2 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hmain : Real.Gamma (5 / 6) * Real.Gamma (1 / 3) /
      (Real.sqrt Real.pi * Real.Gamma (2 / 3)) = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [div_eq_iff (mul_ne_zero hpi (Real.Gamma_pos_of_pos (by norm_num)).ne')]
    refine mul_left_cancel₀ (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 6)).ne' ?_
    calc Real.Gamma (1 / 6) * (Real.Gamma (5 / 6) * Real.Gamma (1 / 3))
        = (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) * Real.Gamma (1 / 3) := by ring
      _ = 2 * Real.pi * Real.Gamma (1 / 3) := by
          rw [Gamma_one_sixth_mul_Gamma_five_sixths]
      _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt Real.pi *
            (Real.Gamma (1 / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt Real.pi) := by
          calc 2 * Real.pi * Real.Gamma (1 / 3)
              = ((2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3)) *
                  Real.sqrt Real.pi ^ 2 * Real.Gamma (1 / 3) := by rw [h2pow, hpi2]
            _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt Real.pi *
                  (Real.Gamma (1 / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt Real.pi) := by ring
      _ = Real.Gamma (1 / 6) * ((2 : ℝ) ^ ((1 : ℝ) / 3) *
            (Real.sqrt Real.pi * Real.Gamma (2 / 3))) := by
          rw [← Gamma_one_sixth_mul_Gamma_two_thirds]; ring
  rw [hmain]; ring

end FamilySeven

end Papers.arxiv_2305_00626

end
