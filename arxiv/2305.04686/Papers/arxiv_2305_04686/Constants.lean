module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Fiedler, Michael Gnewuch, Christian
   Weiß, "New Bounds for the Extreme and the Star Discrepancy of Double-Infinite Matrices",
   arXiv:2305.04686v1, https://arxiv.org/abs/2305.04686v1, DOI:
   https://doi.org/10.1007/978-3-031-59762-6_11. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04686.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Numerical Bounds, Monotonicity, and Comparisons for Discrepancy Constants

This module establishes elementary logarithm/series estimates, explicit numerical upper bounds,
dimension-dependence properties, and comparisons for the discrepancy constants defined in
`Papers.arxiv_2305_04686.Defs`:

1. **Elementary logarithm, square-root, and series helpers** exported for reuse in envelope and
   zeta estimates.
2. **Strict numerical upper bounds**: `constB < 178`, `constAStar 2 ≤ 942`,
   `constAAW 1 ≤ 1165`, and `constAExt 1 ≤ 2548`.
3. **Dimension dependence and comparisons**: uniform bounds `constAStar s ≤ constAStar 2`
   (`s ≥ 2`), `constAExt s ≤ constAExt 1` (`s ≥ 1`), and `constAAW s ≤ constAAW 1` (`s ≥ 1`);
   strict antitonicity of `constAStar` and `constAExt` on `{1, …, 101}` and of `constAAW` on
   `[1, ∞)`; and the comparisons `constAStar 1 = constAAW 1`, `constAStar s < constAAW s`
   (`s ≥ 2`), and `constAStar s < constAExt s` (`s ≥ 1`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_04686

open NumberTheory.BracketingCover

/-! ### 1. Elementary Logarithm, Square Root, and Series Helpers -/

private lemma hasDerivAt_log_one_add_div_one_sub {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    HasDerivAt (fun u : ℝ ↦ Real.log (1 + u) - Real.log (1 - u)) (2 / (1 - x ^ 2)) x := by
  have h1 : 1 + x ≠ 0 := by linarith
  have h2 : 1 - x ≠ 0 := by linarith
  have h12 : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hd1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + x)) x := by
    simpa using ((hasDerivAt_id x).const_add (1 : ℝ)).log h1
  have hd2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1 / (1 - x)) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log h2
  convert hd1.sub hd2 using 1
  field_simp
  ring

/-- Degree-5 odd Taylor lower bound for `log ((1 + t) / (1 - t))` on `[0, 1)`. -/
theorem log_one_add_div_one_sub_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((1 + t) / (1 - t)) := by
  let f : ℝ → ℝ := fun u ↦
    Real.log (1 + u) - Real.log (1 - u) - 2 * (u + u ^ 3 / 3 + u ^ 5 / 5)
  have hf_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt f (2 * u ^ 6 / (1 - u ^ 2)) u := by
    intro u hu
    have hlog := hasDerivAt_log_one_add_div_one_sub (by linarith [hu.1]) (lt_of_le_of_lt hu.2 ht1)
    have hpoly : HasDerivAt (fun v : ℝ ↦ 2 * (v + v ^ 3 / 3 + v ^ 5 / 5))
        (2 * (1 + u ^ 2 + u ^ 4)) u := by
      have h1 := hasDerivAt_id' u
      have h3 := (hasDerivAt_pow 3 u).div_const 3
      have h5 := (hasDerivAt_pow 5 u).div_const 5
      have hsum := ((h1.fun_add h3).fun_add h5).const_mul 2
      convert hsum using 1
      norm_num
    convert hlog.sub hpoly using 1
    have hne : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, lt_of_le_of_lt hu.2 ht1]
    field_simp
    ring
  have hf_mono : MonotoneOn f (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun u hu ↦ (hf_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        have hmem := interior_subset hu
        rw [(hf_deriv u hmem).deriv]
        have hden : 0 < 1 - u ^ 2 := by nlinarith [hmem.1, lt_of_le_of_lt hmem.2 ht1]
        positivity)
  have h0t : f 0 ≤ f t := hf_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hf0 : f 0 = 0 := by simp [f]
  rw [Real.log_div (by linarith) (by linarith)]
  simp only [f] at h0t hf0
  linarith

/-- Degree-5 odd Taylor upper bound for `log ((1 + t) / (1 - t))` on `[0, 1)`. -/
theorem log_one_add_div_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / (5 * (1 - t ^ 2))) := by
  let g : ℝ → ℝ := fun u ↦
    2 * (u + u ^ 3 / 3 + u ^ 5 / (5 * (1 - t ^ 2))) - (Real.log (1 + u) - Real.log (1 - u))
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith
  have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (2 * u ^ 4 * (t ^ 2 - u ^ 2) / ((1 - t ^ 2) * (1 - u ^ 2))) u := by
    intro u hu
    have hlog := hasDerivAt_log_one_add_div_one_sub (by linarith [hu.1]) (lt_of_le_of_lt hu.2 ht1)
    have hpoly : HasDerivAt (fun v : ℝ ↦ 2 * (v + v ^ 3 / 3 + v ^ 5 / (5 * (1 - t ^ 2))))
        (2 * (1 + u ^ 2 + u ^ 4 / (1 - t ^ 2))) u := by
      have h1 := hasDerivAt_id' u
      have h3 := (hasDerivAt_pow 3 u).div_const 3
      have h5 := (hasDerivAt_pow 5 u).div_const (5 * (1 - t ^ 2))
      have hsum := ((h1.fun_add h3).fun_add h5).const_mul 2
      convert hsum using 1
      have hne : 1 - t ^ 2 ≠ 0 := ht2.ne'
      norm_num; field_simp
    convert hpoly.sub hlog using 1
    have hne1 : 1 - t ^ 2 ≠ 0 := ht2.ne'
    have hne2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, lt_of_le_of_lt hu.2 ht1]
    field_simp
    ring
  have hg_mono : MonotoneOn g (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        have hmem := interior_subset hu
        rw [(hg_deriv u hmem).deriv]
        have hnum : 0 ≤ t ^ 2 - u ^ 2 := by nlinarith [hmem.1, hmem.2]
        have hden : 0 < (1 - t ^ 2) * (1 - u ^ 2) := by
          have : 0 < 1 - u ^ 2 := by nlinarith [hmem.1, lt_of_le_of_lt hmem.2 ht1]
          positivity
        positivity)
  have h0t : g 0 ≤ g t := hg_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  rw [Real.log_div (by linarith) (by linarith)]
  simp only [g] at h0t hg0
  linarith

/-- Rational upper bound `log 2 ≤ 693148 / 1000000`. -/
theorem log_two_le_rat : Real.log 2 ≤ 693148 / 1000000 :=
  le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))

/-- Rational lower bound `693147 / 1000000 ≤ log 2`. -/
theorem log_two_ge_rat : (693147 / 1000000 : ℝ) ≤ Real.log 2 :=
  le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)

/-- Rational lower bound `405461 / 1000000 ≤ log (3 / 2)`. -/
theorem log_three_div_two_ge : (405461 / 1000000 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
  have h := log_one_add_div_one_sub_ge (t := 1 / 5) (by norm_num) (by norm_num)
  norm_num at h
  linarith

private lemma log_pi_ge_rat : (114469 / 100000 : ℝ) ≤ Real.log Real.pi := by
  have hpi : (6283 / 2000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d4; norm_num at this ⊢; linarith
  have hlog_pi : Real.log (6283 / 2000 : ℝ) ≤ Real.log Real.pi :=
    Real.log_le_log (by norm_num) hpi.le
  have hlog_split : Real.log (6283 / 2000 : ℝ) =
      Real.log 2 + Real.log (3 / 2 : ℝ) + Real.log (6283 / 6000 : ℝ) := by
    rw [show (6283 / 2000 : ℝ) = 2 * (3 / 2 : ℝ) * (6283 / 6000 : ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hlast := log_one_add_div_one_sub_ge (t := 283 / 12283) (by norm_num) (by norm_num)
  rw [show (1 + (283 / 12283 : ℝ)) / (1 - (283 / 12283 : ℝ)) = 6283 / 6000 by norm_num] at hlast
  have hlast' : (46088 / 1000000 : ℝ) ≤ Real.log (6283 / 6000 : ℝ) := by
    linarith [show (46088 / 1000000 : ℝ) ≤
      2 * ((283 / 12283 : ℝ) + (283 / 12283 : ℝ) ^ 3 / 3 + (283 / 12283 : ℝ) ^ 5 / 5) by norm_num]
  linarith [log_two_ge_rat, log_three_div_two_ge]

private lemma log_eleven_div_ten_le : Real.log (11 / 10 : ℝ) ≤ 1 / 10 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10)]

/-- Rational lower bound `2 / 21 ≤ log (11 / 10)`. -/
theorem log_eleven_div_ten_ge : (2 / 21 : ℝ) ≤ Real.log (11 / 10 : ℝ) := by
  have h := log_one_add_div_one_sub_ge (t := 1 / 21) (by norm_num) (by norm_num)
  rw [show (1 + (1 / 21 : ℝ)) / (1 - (1 / 21 : ℝ)) = 11 / 10 by norm_num] at h
  have hpos : (0 : ℝ) ≤ (1 / 21 : ℝ) ^ 3 / 3 + (1 / 21 : ℝ) ^ 5 / 5 := by positivity
  linarith

private lemma sqrt_two_le_rat : Real.sqrt 2 ≤ 141422 / 100000 := by
  rw [Real.sqrt_le_iff]; constructor <;> norm_num

private lemma inv_sqrt_two_lt_one : 1 / Real.sqrt 2 < 1 := by
  rw [div_lt_one (Real.sqrt_pos.2 (by norm_num)), Real.lt_sqrt (by norm_num)]; norm_num

private lemma norm_inv_sqrt_two_lt_one : ‖(1 / Real.sqrt 2 : ℝ)‖ < 1 := by
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_sqrt_two_lt_one

private lemma sqrt_inv_two_pow (n : ℕ) : Real.sqrt ((1 / 2 : ℝ) ^ n) = (1 / Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih, Real.sqrt_div (by norm_num),
      Real.sqrt_one]

/-- Geometric tail upper bound for `√(bSeq (n + 2 * m))`. -/
theorem sqrt_bSeq_add_two_mul_le (m n : ℕ) :
    Real.sqrt (bSeq ((n + 2 * m : ℕ) : ℤ)) ≤
      (2 * Real.sqrt 2 / (2 : ℝ) ^ m) * (1 / Real.sqrt 2) ^ n := by
  have hb : bSeq ((n + 2 * m : ℕ) : ℤ) ≤ 8 * (2 : ℝ) ^ (-(2 * m : ℤ)) * (1 / 2 : ℝ) ^ n := by
    have h1 := bSeq_le_eight_mul_zpow ((n + 2 * m : ℕ) : ℤ)
    have h2 : (2 : ℝ) ^ (-((n + 2 * m : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-(2 * m : ℤ)) * (1 / 2 : ℝ) ^ n := by
      rw [show -((n + 2 * m : ℕ) : ℤ) = -(2 * m : ℤ) + -(n : ℤ) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg (2 : ℝ) (n : ℤ), zpow_natCast,
        one_div, inv_pow]
    linarith
  have hfac : Real.sqrt (8 * (2 : ℝ) ^ (-(2 * m : ℤ)) * (1 / 2 : ℝ) ^ n) =
      (2 * Real.sqrt 2 / (2 : ℝ) ^ m) * (1 / Real.sqrt 2) ^ n := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), sqrt_inv_two_pow]
    have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have h2m : Real.sqrt ((2 : ℝ) ^ (-(2 * m : ℤ))) = ((2 : ℝ) ^ m)⁻¹ := by
      rw [show (-(2 * m : ℤ)) = -((2 * m : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
        Real.sqrt_inv, show (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 by rw [mul_comm, pow_mul],
        Real.sqrt_sq (by positivity)]
    rw [h8, h2m]
    ring
  exact (Real.sqrt_le_sqrt hb).trans_eq hfac

/-- Closed form `∑' n, (1 / √2) ^ n = 2 + √2`. -/
theorem tsum_inv_sqrt_two_pow :
    ∑' n : ℕ, (1 / Real.sqrt 2) ^ n = 2 + Real.sqrt 2 := by
  rw [tsum_geometric_of_lt_one (by positivity) inv_sqrt_two_lt_one]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hden : 1 - 1 / Real.sqrt 2 ≠ 0 := by linarith [inv_sqrt_two_lt_one]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [inv_eq_iff_eq_inv]
  field_simp
  nlinarith

/-- Closed form `∑' n, n * (1 / √2) ^ n = 4 + 3 * √2`. -/
theorem tsum_coe_mul_inv_sqrt_two_pow :
    ∑' n : ℕ, (n : ℝ) * (1 / Real.sqrt 2) ^ n = 4 + 3 * Real.sqrt 2 := by
  rw [tsum_coe_mul_geometric_of_norm_lt_one norm_inv_sqrt_two_lt_one]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hden : (1 - 1 / Real.sqrt 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [inv_sqrt_two_lt_one])
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_eq_iff hden]
  field_simp
  nlinarith

/-- Summability of `n ↦ n * (1 / √2) ^ n`. -/
theorem summable_coe_mul_inv_sqrt_two_pow :
    Summable (fun n : ℕ ↦ (n : ℝ) * (1 / Real.sqrt 2) ^ n) :=
  (hasSum_coe_mul_geometric_of_norm_lt_one norm_inv_sqrt_two_lt_one).summable

private lemma tsum_sqrt_bSeq_mul_linear_tail {f : ℤ → ℝ} {m : ℕ} {A B R : ℝ}
    (hR : 0 < R) (hA : A ≤ R ^ 2) (hB : 0 ≤ B)
    (hf : ∀ n : ℕ, f ((n + 2 * m : ℕ) : ℤ) ≤ bSeq ((n + 2 * m : ℕ) : ℤ) * (A + B * (n : ℝ))) :
    ∑' n : ℕ, Real.sqrt (f ((n + 2 * m : ℕ) : ℤ)) ≤
      (R * (4 + 4 * Real.sqrt 2) + B / (2 * R) * (12 + 8 * Real.sqrt 2)) / (2 : ℝ) ^ m := by
  have hsumm1 : Summable (fun n : ℕ ↦ (1 / Real.sqrt 2) ^ n) :=
    summable_geometric_of_lt_one (by positivity) inv_sqrt_two_lt_one
  have hsumm2 := summable_coe_mul_inv_sqrt_two_pow
  set c : ℝ := 2 * Real.sqrt 2 / (2 : ℝ) ^ m
  have hsumm_ub : Summable (fun n : ℕ ↦
      c * (R * (1 / Real.sqrt 2) ^ n + B / (2 * R) * ((n : ℝ) * (1 / Real.sqrt 2) ^ n))) :=
    ((hsumm1.mul_left R).add (hsumm2.mul_left (B / (2 * R)))).mul_left c
  have hterm : ∀ n : ℕ, Real.sqrt (f ((n + 2 * m : ℕ) : ℤ)) ≤
      c * (R * (1 / Real.sqrt 2) ^ n + B / (2 * R) * ((n : ℝ) * (1 / Real.sqrt 2) ^ n)) := by
    intro n
    have hlin : Real.sqrt (A + B * (n : ℝ)) ≤ R + B / (2 * R) * (n : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hsq : (R + B / (2 * R) * (n : ℝ)) ^ 2 =
          R ^ 2 + B * (n : ℝ) + (B / (2 * R) * (n : ℝ)) ^ 2 := by field_simp; ring
      nlinarith [sq_nonneg (B / (2 * R) * (n : ℝ))]
    calc Real.sqrt (f ((n + 2 * m : ℕ) : ℤ))
        ≤ Real.sqrt (bSeq ((n + 2 * m : ℕ) : ℤ) * (A + B * (n : ℝ))) := Real.sqrt_le_sqrt (hf n)
      _ = Real.sqrt (bSeq ((n + 2 * m : ℕ) : ℤ)) * Real.sqrt (A + B * (n : ℝ)) :=
          Real.sqrt_mul (bSeq_nonneg _) _
      _ ≤ (c * (1 / Real.sqrt 2) ^ n) * (R + B / (2 * R) * (n : ℝ)) := by
          gcongr; exact sqrt_bSeq_add_two_mul_le m n
      _ = c * (R * (1 / Real.sqrt 2) ^ n + B / (2 * R) * ((n : ℝ) * (1 / Real.sqrt 2) ^ n)) := by
          ring
  have hsumm_lhs : Summable (fun n : ℕ ↦ Real.sqrt (f ((n + 2 * m : ℕ) : ℤ))) :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) hterm hsumm_ub
  calc ∑' n : ℕ, Real.sqrt (f ((n + 2 * m : ℕ) : ℤ))
      ≤ ∑' n : ℕ, c *
          (R * (1 / Real.sqrt 2) ^ n + B / (2 * R) * ((n : ℝ) * (1 / Real.sqrt 2) ^ n)) :=
        hsumm_lhs.tsum_le_tsum hterm hsumm_ub
    _ = c * (R * (∑' n : ℕ, (1 / Real.sqrt 2) ^ n) +
          B / (2 * R) * (∑' n : ℕ, (n : ℝ) * (1 / Real.sqrt 2) ^ n)) := by
        rw [tsum_mul_left, Summable.tsum_add (hsumm1.mul_left R) (hsumm2.mul_left (B / (2 * R))),
          tsum_mul_left, tsum_mul_left]
    _ = (R * (4 + 4 * Real.sqrt 2) + B / (2 * R) * (12 + 8 * Real.sqrt 2)) / (2 : ℝ) ^ m := by
        rw [tsum_inv_sqrt_two_pow, tsum_coe_mul_inv_sqrt_two_pow]
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        simp only [c]
        have hpow_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp
        nlinarith

/-! ### 2. Rational Certificates for Strict Numerical Upper Bounds -/

private noncomputable def log1pUpper (x : ℝ) : ℝ :=
  if (1 / 16 : ℝ) ≤ x then
    let t := x / (x + 2)
    2 * (t + t ^ 3 / 3 + t ^ 5 / (5 * (1 - t ^ 2)))
  else x

private lemma log_one_add_le_log1pUpper {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ log1pUpper x := by
  dsimp only [log1pUpper]
  split_ifs with h16
  · set t : ℝ := x / (x + 2)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hfrac : (1 + t) / (1 - t) = 1 + x := by
      have hne : x + 2 ≠ 0 := by linarith
      simp only [t]
      field_simp
      ring
    have hle := log_one_add_div_one_sub_le ht0 ht1
    rwa [hfrac] at hle
  · linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)]

private noncomputable def bSeqRat (k : ℕ) : ℝ :=
  if k = 0 then 3 else (8 : ℝ) / (2 : ℝ) ^ k * (1 - 1 / (2 : ℝ) ^ k)

private lemma bSeq_eq_bSeqRat (k : ℕ) : bSeq (k : ℤ) = bSeqRat k := by
  rcases k with _ | k
  · simp [bSeqRat, bSeq_zero]
  · simp only [bSeqRat, Nat.succ_ne_zero, ↓reduceIte]
    rw [bSeq_of_pos (by omega), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num, zpow_neg, zpow_natCast]
    ring

private noncomputable def seqUpper (α β c : ℝ) (r k : ℕ) : ℝ :=
  bSeqRat k * (α + β * (k : ℝ) + c * log1pUpper (1 / (2 : ℝ) ^ (k + r)))

private lemma log_two_mul_exp_pow_add_one (c : ℝ) (hc : 0 < c) (m : ℕ) :
    Real.log (c * Real.exp 1 * ((2 : ℝ) ^ m + 1)) =
      Real.log c + 1 + (m : ℝ) * Real.log 2 + Real.log (1 + 1 / (2 : ℝ) ^ m) := by
  have hpow : (2 : ℝ) ^ m + 1 = (2 : ℝ) ^ m * (1 + 1 / (2 : ℝ) ^ m) := by
    have : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
  rw [hpow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul hc.ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  ring

private lemma sumFromNegOne_sqrt_le_split {f : ℤ → ℝ} (h0 : f (-1) = f 0)
    (hsumm : Summable (fun k : ℕ ↦ Real.sqrt (f (k : ℤ))))
    {K : ℕ} (hK : 0 < K) (q : Fin K → ℝ) (hq_nonneg : ∀ k : Fin K, 0 ≤ q k)
    (hq : ∀ k : Fin K, f (k.val : ℤ) ≤ (q k) ^ 2)
    {T : ℝ} (hT : ∑' n : ℕ, Real.sqrt (f ((n + K : ℕ) : ℤ)) ≤ T) :
    sumFromNegOne (fun k ↦ Real.sqrt (f k)) ≤ q ⟨0, hK⟩ + (∑ k : Fin K, q k) + T := by
  rw [sumFromNegOne_def, h0, ← hsumm.sum_add_tsum_nat_add K]
  have hterm : ∀ k : Fin K, Real.sqrt (f (k.val : ℤ)) ≤ q k := fun k ↦
    (Real.sqrt_le_iff).2 ⟨hq_nonneg k, hq k⟩
  have h0_le : Real.sqrt (f 0) ≤ q ⟨0, hK⟩ := by simpa using hterm ⟨0, hK⟩
  have hfin : ∑ k ∈ Finset.range K, Real.sqrt (f (k : ℤ)) ≤ ∑ k : Fin K, q k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ Real.sqrt (f (k : ℤ))) K]
    exact Finset.sum_le_sum fun k _ ↦ hterm k
  linarith

private lemma const_le_of_decomp_cert {f : ℤ → ℝ} {a b α β c R U C : ℝ} {r m : ℕ}
    (h0 : f (-1) = f 0) (hsumm : Summable (fun k : ℕ ↦ Real.sqrt (f (k : ℤ))))
    (hm : 0 < m) (hc : 0 ≤ c) (ha : a ≤ α) (hb : b ≤ β) (hβ : 0 ≤ β) (hR : 0 < R)
    (hA : α + (2 * m : ℝ) * β + c * (1 / (2 : ℝ) ^ (2 * m + r)) ≤ R ^ 2)
    (hdecomp : ∀ k : ℕ, f (k : ℤ) =
      bSeq (k : ℤ) * (a + b * (k : ℝ) + c * Real.log (1 + 1 / (2 : ℝ) ^ (k + r))))
    (q : Fin (2 * m) → ℝ) (hq_nn : ∀ k : Fin (2 * m), 0 ≤ q k)
    (hq_le : ∀ k : Fin (2 * m), seqUpper α β c r k.val ≤ (q k) ^ 2)
    (hsum_le : q ⟨0, by omega⟩ + (∑ k : Fin (2 * m), q k) +
      (R * (4 + 4 * (141422 / 100000 : ℝ)) +
        β / (2 * R) * (12 + 8 * (141422 / 100000 : ℝ))) / (2 : ℝ) ^ m ≤ U)
    (hUC : 2 * U ^ 2 ≤ C) :
    2 * (sumFromNegOne (fun k ↦ Real.sqrt (f k))) ^ 2 ≤ C := by
  have hfin : ∀ k : Fin (2 * m), f (k.val : ℤ) ≤ (q k) ^ 2 := by
    intro k
    have hlog := log_one_add_le_log1pUpper (x := 1 / (2 : ℝ) ^ (k.val + r)) (by positivity)
    have hle : f (k.val : ℤ) ≤ seqUpper α β c r k.val := by
      rw [hdecomp k.val, seqUpper, ← bSeq_eq_bSeqRat]
      apply mul_le_mul_of_nonneg_left _ (bSeq_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) k.val]
    exact hle.trans (hq_le k)
  have htail_bound : ∀ n : ℕ, f ((n + 2 * m : ℕ) : ℤ) ≤
      bSeq ((n + 2 * m : ℕ) : ℤ) *
        ((α + (2 * m : ℝ) * β + c * (1 / (2 : ℝ) ^ (2 * m + r))) + β * (n : ℝ)) := by
    intro n
    rw [hdecomp (n + 2 * m)]
    apply mul_le_mul_of_nonneg_left _ (bSeq_nonneg _)
    have hlog : Real.log (1 + 1 / (2 : ℝ) ^ (n + 2 * m + r)) ≤ 1 / (2 : ℝ) ^ (2 * m + r) := by
      have h1 : Real.log (1 + 1 / (2 : ℝ) ^ (n + 2 * m + r)) ≤ 1 / (2 : ℝ) ^ (n + 2 * m + r) := by
        linarith [Real.log_le_sub_one_of_pos
          (by positivity : (0 : ℝ) < 1 + 1 / (2 : ℝ) ^ (n + 2 * m + r))]
      have h2 : (2 : ℝ) ^ (2 * m + r) ≤ (2 : ℝ) ^ (n + 2 * m + r) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact h1.trans (one_div_le_one_div_of_le (by positivity) h2)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have htail := tsum_sqrt_bSeq_mul_linear_tail hR hA hβ htail_bound
  have htail_rat : ∑' n : ℕ, Real.sqrt (f ((n + 2 * m : ℕ) : ℤ)) ≤
      (R * (4 + 4 * (141422 / 100000 : ℝ)) +
        β / (2 * R) * (12 + 8 * (141422 / 100000 : ℝ))) / (2 : ℝ) ^ m := by
    have hs2 := sqrt_two_le_rat
    have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hcoef : 0 ≤ β / (2 * R) := by positivity
    have hnum : R * (4 + 4 * Real.sqrt 2) + β / (2 * R) * (12 + 8 * Real.sqrt 2) ≤
        R * (4 + 4 * (141422 / 100000 : ℝ)) +
          β / (2 * R) * (12 + 8 * (141422 / 100000 : ℝ)) := by nlinarith
    exact htail.trans (div_le_div_of_nonneg_right hnum hpow.le)
  have hS := (sumFromNegOne_sqrt_le_split h0 hsumm (by omega) q hq_nn hfin htail_rat).trans hsum_le
  have hS_nn := sumFromNegOne_nonneg fun k ↦ Real.sqrt_nonneg (f k)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS_nn hS 2) (by norm_num)).trans hUC

private noncomputable def qConstB : Fin 6 → ℝ :=
  ![1733 / 1000, 1415 / 1000, 1225 / 1000, 936 / 1000, 685 / 1000, 493 / 1000]

/-- Strict upper bound `constB < 178` for the universal discrepancy constant `B`. -/
theorem constB_lt_178 : constB < 178 := by
  rw [constB_def]
  have htail : ∑' n : ℕ, Real.sqrt (bSeq ((n + 6 : ℕ) : ℤ)) ≤
      (4 + 4 * (141422 / 100000 : ℝ)) / 8 := by
    have h := tsum_sqrt_bSeq_mul_linear_tail (f := bSeq) (m := 3) (A := 1) (B := 0) (R := 1)
      (by norm_num) (by norm_num) (by norm_num) (fun n ↦ by simp)
    have hs2 := sqrt_two_le_rat
    norm_num at h ⊢
    linarith
  have hq_nn : ∀ k : Fin 6, 0 ≤ qConstB k := by intro k; fin_cases k <;> norm_num [qConstB]
  have hq_le : ∀ k : Fin 6, bSeq (k.val : ℤ) ≤ (qConstB k) ^ 2 := by
    intro k; rw [bSeq_eq_bSeqRat]; fin_cases k <;> norm_num [qConstB, bSeqRat]
  have hsum := sumFromNegOne_sqrt_le_split (f := bSeq) (by simp) summable_sqrt_bSeq
    (K := 6) (by omega) qConstB hq_nn hq_le htail
  have hS_le : sumFromNegOne (fun k ↦ Real.sqrt (bSeq k)) ≤ 9428 / 1000 := by
    have hnum : qConstB ⟨0, by omega⟩ + (∑ k : Fin 6, qConstB k) +
        (4 + 4 * (141422 / 100000 : ℝ)) / 8 ≤ 9428 / 1000 := by
      norm_num [Fin.sum_univ_succ, qConstB]
    linarith
  have hnn := sumFromNegOne_nonneg fun k ↦ Real.sqrt_nonneg (bSeq k)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hS_le 2) (by norm_num))
    (by norm_num)

private lemma aStar_two_decomp (k : ℕ) :
    aStar (k : ℤ) 2 = bSeq (k : ℤ) *
      ((1 + (13 / 4 : ℝ) * Real.log 2 - (1 / 4 : ℝ) * Real.log Real.pi) +
        ((3 / 2 : ℝ) * Real.log 2) * (k : ℝ) +
        1 * Real.log (1 + 1 / (2 : ℝ) ^ (k + 1))) := by
  rw [aStar_def]
  simp only [Int.toNat_natCast, gpwConstant_eq_one_of_le (by omega : 2 ≤ 101), one_mul]
  have h1 : Real.log ((2 : ℝ) ^ (k + 2) * Real.sqrt (2 / Real.pi)) =
      ((k : ℝ) + 2) * Real.log 2 + (Real.log 2 - Real.log Real.pi) / 2 := by
    rw [Real.log_mul (by positivity) (Real.sqrt_pos.2 (by positivity)).ne',
      Real.log_pow, Real.log_sqrt (by positivity), Real.log_div (by norm_num) Real.pi_pos.ne']
    push_cast; ring
  rw [h1, log_two_mul_exp_pow_add_one 2 (by norm_num) (k + 1)]
  push_cast; ring

private noncomputable def qAStar2 : Fin 18 → ℝ :=
  ![318058 / 100000, 290842 / 100000, 278312 / 100000, 231907 / 100000, 183159 / 100000,
    140759 / 100000, 106471 / 100000, 79721 / 100000, 59273 / 100000, 43842 / 100000,
    32297 / 100000, 23715 / 100000, 17366 / 100000, 12687 / 100000, 9250 / 100000,
    6732 / 100000, 4892 / 100000, 3550 / 100000]

/-- Explicit upper bound `constAStar 2 ≤ 942` for the star discrepancy constant at `s = 2`. -/
theorem constAStar_two_le_942 : constAStar 2 ≤ 942 := by
  rw [constAStar_def]
  refine const_le_of_decomp_cert (aStar_neg_one 2) (summable_sqrt_aStar 2) (m := 9) (r := 1)
    (α := 296656 / 100000) (β := 103973 / 100000) (c := 1) (R := 233 / 50) (U := 21702 / 1000)
    (by omega) (by norm_num) (by linarith [log_two_le_rat, log_pi_ge_rat])
    (by linarith [log_two_le_rat]) (by norm_num) (by norm_num) (by norm_num)
    aStar_two_decomp qAStar2 ?_ ?_ ?_ (by norm_num)
  · intro k; fin_cases k <;> norm_num [qAStar2]
  · intro k; fin_cases k <;> norm_num [qAStar2, seqUpper, bSeqRat, log1pUpper]
  · norm_num [Fin.sum_univ_succ, qAStar2]

private lemma aAW_one_decomp (k : ℕ) :
    aAW (k : ℤ) 1 = bSeq (k : ℤ) *
      ((1 + (9 / 2 : ℝ) * Real.log 2 - (1 / 2 : ℝ) * Real.log Real.pi) +
        (2 * Real.log 2) * (k : ℝ) +
        1 * Real.log (1 + 1 / (2 : ℝ) ^ (k + 1))) := by
  rw [aAW_def]
  simp only [Int.toNat_natCast, Nat.cast_one, div_one]
  have h1 : Real.log ((2 : ℝ) ^ (k + 1) * Real.sqrt (2 / Real.pi)) =
      ((k : ℝ) + 1) * Real.log 2 + (Real.log 2 - Real.log Real.pi) / 2 := by
    rw [Real.log_mul (by positivity) (Real.sqrt_pos.2 (by positivity)).ne',
      Real.log_pow, Real.log_sqrt (by positivity), Real.log_div (by norm_num) Real.pi_pos.ne']
    push_cast; ring
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [h1, log_two_mul_exp_pow_add_one 4 (by norm_num) (k + 1), hlog4]
  push_cast; ring

private noncomputable def qAAW1 : Fin 18 → ℝ :=
  ![344339 / 100000, 321132 / 100000, 310739 / 100000, 260683 / 100000, 206798 / 100000,
    159421 / 100000, 120867 / 100000, 90662 / 100000, 67505 / 100000, 49990 / 100000,
    36863 / 100000, 27091 / 100000, 19852 / 100000, 14513 / 100000, 10587 / 100000,
    7709 / 100000, 5605 / 100000, 4069 / 100000]

/-- Explicit upper bound `constAAW 1 ≤ 1165` for the Aistleitner–Weimar constant at `s = 1`. -/
theorem constAAW_one_le_1165 : constAAW 1 ≤ 1165 := by
  rw [constAAW_def]
  refine const_le_of_decomp_cert (aAW_neg_one 1) (summable_sqrt_aAW 1) (m := 9) (r := 1)
    (α := 354683 / 100000) (β := 138630 / 100000) (c := 1) (R := 267 / 50) (U := 24135 / 1000)
    (by omega) (by norm_num) (by linarith [log_two_le_rat, log_pi_ge_rat])
    (by linarith [log_two_le_rat]) (by norm_num) (by norm_num) (by norm_num)
    aAW_one_decomp qAAW1 ?_ ?_ ?_ (by norm_num)
  · intro k; fin_cases k <;> norm_num [qAAW1]
  · intro k; fin_cases k <;> norm_num [qAAW1, seqUpper, bSeqRat, log1pUpper]
  · norm_num [Fin.sum_univ_succ, qAAW1]

private lemma aExt_one_decomp (k : ℕ) :
    aExt (k : ℤ) 1 = bSeq (k : ℤ) *
      ((2 - Real.log Real.pi + 8 * Real.log 2) +
        (3 * Real.log 2) * (k : ℝ) +
        2 * Real.log (1 + 1 / (2 : ℝ) ^ (k + 2))) := by
  rw [aExt_def]
  simp only [Int.toNat_natCast, Nat.cast_one, div_one,
    gpwConstant_eq_one_of_le (by omega : 1 ≤ 101), one_pow]
  have h1 : Real.log (1 / Real.pi * (2 : ℝ) ^ (k + 2)) =
      ((k : ℝ) + 2) * Real.log 2 - Real.log Real.pi := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by norm_num) Real.pi_pos.ne',
      Real.log_one, Real.log_pow]
    push_cast; ring
  rw [h1, log_two_mul_exp_pow_add_one 2 (by norm_num) (k + 2)]
  push_cast; ring

private noncomputable def qAExt1 : Fin 4 → ℝ :=
  ![454 / 100, 418 / 100, 401 / 100, 334 / 100]

/-- Explicit upper bound `constAExt 1 ≤ 2548` for the extreme discrepancy constant at `s = 1`. -/
theorem constAExt_one_le_2548 : constAExt 1 ≤ 2548 := by
  rw [constAExt_def]
  refine const_le_of_decomp_cert (aExt_neg_one 1) (summable_sqrt_aExt 1) (m := 2) (r := 2)
    (α := 641 / 100) (β := 208 / 100) (c := 2) (R := 77 / 20) (U := 32)
    (by omega) (by norm_num) (by linarith [log_two_le_rat, log_pi_ge_rat])
    (by linarith [log_two_le_rat]) (by norm_num) (by norm_num) (by norm_num)
    aExt_one_decomp qAExt1 ?_ ?_ ?_ (by norm_num)
  · intro k; fin_cases k <;> norm_num [qAExt1]
  · intro k; fin_cases k <;> norm_num [qAExt1, seqUpper, bSeqRat, log1pUpper]
  · norm_num [Fin.sum_univ_succ, qAExt1]

/-! ### 3. Monotonicity, Uniform Upper Bounds, and Section 3 Comparisons -/

private lemma log_gpwConstant_div_le {s : ℕ} (hs : 1 ≤ s) :
    Real.log (gpwConstant s) / (s : ℝ) ≤ Real.log (11 / 10 : ℝ) := by
  by_cases h101 : s ≤ 101
  · rw [gpwConstant_eq_one_of_le h101, Real.log_one, zero_div]
    exact Real.log_nonneg (by norm_num)
  · rw [gpwConstant_eq_zpow_of_ge (by omega), Real.log_zpow]
    have hle : (((s : ℤ) - 101 : ℤ) : ℝ) ≤ (s : ℝ) := by push_cast; linarith
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    rw [div_le_iff₀ hs_pos]
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 11 / 10)]

private lemma const_le_of_pointwise {f g : ℤ → ℝ} (hfg : ∀ k : ℤ, f k ≤ g k)
    (hf : Summable (fun k : ℕ ↦ Real.sqrt (f (k : ℤ))))
    (hg : Summable (fun k : ℕ ↦ Real.sqrt (g (k : ℤ)))) :
    2 * (sumFromNegOne (fun k ↦ Real.sqrt (f k))) ^ 2 ≤
      2 * (sumFromNegOne (fun k ↦ Real.sqrt (g k))) ^ 2 := by
  have hsum := sumFromNegOne_mono (fun k ↦ Real.sqrt_le_sqrt (hfg k)) hf hg
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sumFromNegOne_nonneg fun _ ↦ Real.sqrt_nonneg _) hsum 2) (by norm_num)

private lemma const_lt_of_pointwise_lt {f g : ℤ → ℝ} (hfg : ∀ k : ℤ, f k ≤ g k)
    (hneg : f (-1) < g (-1)) (hf0 : 0 ≤ f (-1))
    (hf : Summable (fun k : ℕ ↦ Real.sqrt (f (k : ℤ))))
    (hg : Summable (fun k : ℕ ↦ Real.sqrt (g (k : ℤ)))) :
    2 * (sumFromNegOne (fun k ↦ Real.sqrt (f k))) ^ 2 <
      2 * (sumFromNegOne (fun k ↦ Real.sqrt (g k))) ^ 2 := by
  have hlt_neg : Real.sqrt (f (-1)) < Real.sqrt (g (-1)) :=
    (Real.sqrt_lt_sqrt_iff_of_pos (lt_of_le_of_lt hf0 hneg)).2 hneg
  have htsum := hf.tsum_le_tsum (fun k : ℕ ↦ Real.sqrt_le_sqrt (hfg k)) hg
  have hsum_lt : sumFromNegOne (fun k ↦ Real.sqrt (f k)) <
      sumFromNegOne (fun k ↦ Real.sqrt (g k)) := by
    rw [sumFromNegOne_def, sumFromNegOne_def]; linarith
  have hnn := sumFromNegOne_nonneg fun k ↦ Real.sqrt_nonneg (f k)
  nlinarith

/-- Uniform lower bound `11 / 10 ≤ log (2 ^ (m + 2) * √(2 / π))` for all `m : ℕ`. -/
theorem log_two_pow_mul_sqrt_pos (m : ℕ) :
    (11 / 10 : ℝ) ≤ Real.log ((2 : ℝ) ^ (m + 2) * Real.sqrt (2 / Real.pi)) := by
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 2) :=
    (show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have harg : (4 : ℝ) * Real.sqrt (2 / Real.pi) ≤ (2 : ℝ) ^ (m + 2) * Real.sqrt (2 / Real.pi) :=
    mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
  have hpi : Real.pi < 31416 / 10000 := by have := Real.pi_lt_d4; norm_num at this ⊢; linarith
  have h4sq : (31 / 10 : ℝ) ≤ 4 * Real.sqrt (2 / Real.pi) := by
    have hsq : (31 / 10 : ℝ) ^ 2 ≤ (4 * Real.sqrt (2 / Real.pi)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity),
        show (4 : ℝ) ^ 2 * (2 / Real.pi) = 32 / Real.pi by ring, le_div_iff₀ Real.pi_pos]
      nlinarith
    nlinarith [Real.sqrt_nonneg (2 / Real.pi)]
  have hlog31 : (11 / 10 : ℝ) ≤ Real.log (31 / 10 : ℝ) := by
    have h := log_one_add_div_one_sub_ge (t := 21 / 41) (by norm_num) (by norm_num)
    rw [show (1 + (21 / 41 : ℝ)) / (1 - (21 / 41 : ℝ)) = 31 / 10 by norm_num] at h
    linarith [show (11 / 10 : ℝ) ≤
      2 * ((21 / 41 : ℝ) + (21 / 41 : ℝ) ^ 3 / 3 + (21 / 41 : ℝ) ^ 5 / 5) by norm_num]
  exact hlog31.trans (Real.log_le_log (by norm_num) (h4sq.trans harg))

/-- Uniform domination `constAStar s ≤ constAStar 2` for all `s ≥ 2`. -/
theorem constAStar_le_constAStar_two {s : ℕ} (hs : 2 ≤ s) :
    constAStar s ≤ constAStar 2 := by
  rw [constAStar_def, constAStar_def]
  refine const_le_of_pointwise (fun k ↦ ?_) (summable_sqrt_aStar s) (summable_sqrt_aStar 2)
  rw [aStar_def, aStar_def, gpwConstant_eq_one_of_le (by omega : 2 ≤ 101), one_mul]
  apply mul_le_mul_of_nonneg_left _ (bSeq_nonneg k)
  have hsplit : Real.log (gpwConstant s * (2 : ℝ) ^ (k.toNat + 2) * Real.sqrt (2 / Real.pi)) =
      Real.log (gpwConstant s) + Real.log ((2 : ℝ) ^ (k.toNat + 2) * Real.sqrt (2 / Real.pi)) := by
    rw [mul_assoc, Real.log_mul (gpwConstant_pos s).ne'
      (mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity))).ne']
  rw [hsplit, add_div]
  set L : ℝ := Real.log ((2 : ℝ) ^ (k.toNat + 2) * Real.sqrt (2 / Real.pi))
  have hL : (11 / 10 : ℝ) ≤ L := log_two_pow_mul_sqrt_pos k.toNat
  by_cases h101 : s ≤ 101
  · rw [gpwConstant_eq_one_of_le h101, Real.log_one, zero_div, zero_add]
    have hdiv := div_le_div_of_nonneg_left (by linarith : 0 ≤ L) (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast hs : (2 : ℝ) ≤ (s : ℝ))
    push_cast; linarith
  · have h1 := (log_gpwConstant_div_le (by omega : 1 ≤ s)).trans log_eleven_div_ten_le
    have h2 := div_le_div_of_nonneg_left (by linarith : 0 ≤ L) (by norm_num : (0 : ℝ) < 102)
      (by exact_mod_cast (show 102 ≤ s by omega) : (102 : ℝ) ≤ (s : ℝ))
    push_cast; linarith

/-- Explicit uniform upper bound `constAStar s ≤ 942` for all `s ≥ 2`. -/
theorem constAStar_le_942 {s : ℕ} (hs : 2 ≤ s) : constAStar s ≤ 942 :=
  (constAStar_le_constAStar_two hs).trans constAStar_two_le_942

/-- Uniform lower bound `24 / 100 ≤ log (2 ^ (m + 2) / π)` for all `m : ℕ`. -/
theorem log_two_pow_div_pi_ge (m : ℕ) :
    (24 / 100 : ℝ) ≤ Real.log ((2 : ℝ) ^ (m + 2) / Real.pi) := by
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 2) :=
    (show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have hpi : Real.pi < 31416 / 10000 := by have := Real.pi_lt_d4; norm_num at this ⊢; linarith
  have harg : (1273 / 1000 : ℝ) ≤ (2 : ℝ) ^ (m + 2) / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]; nlinarith
  have hlog : (24 / 100 : ℝ) ≤ Real.log (1273 / 1000 : ℝ) := by
    have h := log_one_add_div_one_sub_ge (t := 273 / 2273) (by norm_num) (by norm_num)
    rw [show (1 + (273 / 2273 : ℝ)) / (1 - (273 / 2273 : ℝ)) = 1273 / 1000 by norm_num] at h
    linarith [show (24 / 100 : ℝ) ≤
      2 * ((273 / 2273 : ℝ) + (273 / 2273 : ℝ) ^ 3 / 3 + (273 / 2273 : ℝ) ^ 5 / 5) by norm_num]
  exact hlog.trans (Real.log_le_log (by norm_num) harg)

/-- Uniform domination `constAExt s ≤ constAExt 1` for all `s ≥ 1`. -/
theorem constAExt_le_constAExt_one {s : ℕ} (hs : 1 ≤ s) :
    constAExt s ≤ constAExt 1 := by
  rw [constAExt_def, constAExt_def]
  refine const_le_of_pointwise (fun k ↦ ?_) (summable_sqrt_aExt s) (summable_sqrt_aExt 1)
  rw [aExt_def, aExt_def, gpwConstant_eq_one_of_le (by omega : 1 ≤ 101), one_pow]
  apply mul_le_mul_of_nonneg_left _ (bSeq_nonneg k)
  have hsplit : Real.log (gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k.toNat + 2)) =
      2 * Real.log (gpwConstant s) + Real.log ((2 : ℝ) ^ (k.toNat + 2) / Real.pi) := by
    rw [show gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k.toNat + 2) =
        gpwConstant s ^ 2 * ((2 : ℝ) ^ (k.toNat + 2) / Real.pi) by ring,
      Real.log_mul (pow_pos (gpwConstant_pos s) 2).ne' (by positivity), Real.log_pow]
    push_cast; ring
  rw [hsplit, show (1 : ℝ) / Real.pi * (2 : ℝ) ^ (k.toNat + 2) = (2 : ℝ) ^ (k.toNat + 2) / Real.pi
    by ring, add_div]
  set L : ℝ := Real.log ((2 : ℝ) ^ (k.toNat + 2) / Real.pi)
  have hL : (24 / 100 : ℝ) ≤ L := log_two_pow_div_pi_ge k.toNat
  by_cases h101 : s ≤ 101
  · rw [gpwConstant_eq_one_of_le h101, Real.log_one, mul_zero, zero_div, zero_add]
    have hdiv := div_le_div_of_nonneg_left (by linarith : 0 ≤ L) (by norm_num : (0 : ℝ) < 1)
      (by exact_mod_cast hs : (1 : ℝ) ≤ (s : ℝ))
    push_cast; linarith
  · have h1 : 2 * Real.log (gpwConstant s) / (s : ℝ) ≤ 2 / 10 := by
      have h := (log_gpwConstant_div_le (by omega : 1 ≤ s)).trans log_eleven_div_ten_le
      rw [mul_div_assoc]; linarith
    have h2 := div_le_div_of_nonneg_left (by linarith : 0 ≤ L) (by norm_num : (0 : ℝ) < 102)
      (by exact_mod_cast (show 102 ≤ s by omega) : (102 : ℝ) ≤ (s : ℝ))
    push_cast; linarith

/-- Explicit uniform upper bound `constAExt s ≤ 2548` for all `s ≥ 1`. -/
theorem constAExt_le_2548 {s : ℕ} (hs : 1 ≤ s) : constAExt s ≤ 2548 :=
  (constAExt_le_constAExt_one hs).trans constAExt_one_le_2548

/-- Strict antitonicity of `constAAW` on `[1, ∞)`. -/
theorem constAAW_strictAnti {s₁ s₂ : ℕ} (h₁ : 1 ≤ s₁) (h₁₂ : s₁ < s₂) :
    constAAW s₂ < constAAW s₁ := by
  rw [constAAW_def, constAAW_def]
  have hlt_all : ∀ k : ℤ, aAW k s₂ < aAW k s₁ := fun k ↦ by
    rw [aAW_def, aAW_def]
    apply mul_lt_mul_of_pos_left _ (bSeq_pos k)
    have hpos : 0 < Real.log ((2 : ℝ) ^ (k.toNat + 1) * Real.sqrt (2 / Real.pi)) := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k.toNat + 1) :=
        (show (2 : ℝ) = (2 : ℝ) ^ 1 by norm_num).trans_le
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d4 (by norm_num)
      have hhalf : (1 / 2 : ℝ) < 2 / Real.pi := by
        rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith
      have h1lt : 1 < 2 * Real.sqrt (2 / Real.pi) := by
        have hsq : (1 : ℝ) < (2 * Real.sqrt (2 / Real.pi)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
        nlinarith [Real.sqrt_nonneg (2 / Real.pi)]
      exact Real.log_pos (lt_of_lt_of_le h1lt (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)))
    have hdiv := div_lt_div_of_pos_left hpos
      (by exact_mod_cast (by omega : 0 < s₁) : (0 : ℝ) < (s₁ : ℝ))
      (by exact_mod_cast h₁₂ : (s₁ : ℝ) < (s₂ : ℝ))
    linarith
  exact const_lt_of_pointwise_lt (fun k ↦ (hlt_all k).le) (hlt_all (-1))
    (aAW_nonneg (-1) s₂) (summable_sqrt_aAW s₂) (summable_sqrt_aAW s₁)

/-- Uniform domination `constAAW s ≤ constAAW 1` for all `s ≥ 1`. -/
theorem constAAW_le_constAAW_one {s : ℕ} (hs : 1 ≤ s) : constAAW s ≤ constAAW 1 := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · exact le_rfl
  · exact (constAAW_strictAnti le_rfl hlt).le

/-- Explicit uniform upper bound `constAAW s ≤ 1165` for all `s ≥ 1`. -/
theorem constAAW_le_1165 {s : ℕ} (hs : 1 ≤ s) : constAAW s ≤ 1165 :=
  (constAAW_le_constAAW_one hs).trans constAAW_one_le_1165

/-- Strict antitonicity of `constAStar` on `{1, …, 101}`. -/
theorem constAStar_strictAntiOn_le_101 {s₁ s₂ : ℕ} (h₁ : 1 ≤ s₁) (h₁₂ : s₁ < s₂)
    (h₂ : s₂ ≤ 101) : constAStar s₂ < constAStar s₁ := by
  rw [constAStar_def, constAStar_def]
  have hlt_all : ∀ k : ℤ, aStar k s₂ < aStar k s₁ := fun k ↦ by
    rw [aStar_def, aStar_def, gpwConstant_eq_one_of_le (by omega : s₁ ≤ 101),
      gpwConstant_eq_one_of_le h₂]
    simp only [one_mul]
    apply mul_lt_mul_of_pos_left _ (bSeq_pos k)
    have hpos : 0 < Real.log ((2 : ℝ) ^ (k.toNat + 2) * Real.sqrt (2 / Real.pi)) :=
      lt_of_lt_of_le (by norm_num) (log_two_pow_mul_sqrt_pos k.toNat)
    have hdiv := div_lt_div_of_pos_left hpos
      (by exact_mod_cast (by omega : 0 < s₁) : (0 : ℝ) < (s₁ : ℝ))
      (by exact_mod_cast h₁₂ : (s₁ : ℝ) < (s₂ : ℝ))
    linarith
  exact const_lt_of_pointwise_lt (fun k ↦ (hlt_all k).le) (hlt_all (-1))
    (aStar_nonneg (-1) s₂) (summable_sqrt_aStar s₂) (summable_sqrt_aStar s₁)

/-- Strict antitonicity of `constAExt` on `{1, …, 101}`. -/
theorem constAExt_strictAntiOn_le_101 {s₁ s₂ : ℕ} (h₁ : 1 ≤ s₁) (h₁₂ : s₁ < s₂)
    (h₂ : s₂ ≤ 101) : constAExt s₂ < constAExt s₁ := by
  rw [constAExt_def, constAExt_def]
  have hlt_all : ∀ k : ℤ, aExt k s₂ < aExt k s₁ := fun k ↦ by
    rw [aExt_def, aExt_def, gpwConstant_eq_one_of_le (by omega : s₁ ≤ 101),
      gpwConstant_eq_one_of_le h₂, one_pow]
    apply mul_lt_mul_of_pos_left _ (bSeq_pos k)
    rw [show (1 : ℝ) / Real.pi * (2 : ℝ) ^ (k.toNat + 2) =
      (2 : ℝ) ^ (k.toNat + 2) / Real.pi by ring]
    have hpos : 0 < Real.log ((2 : ℝ) ^ (k.toNat + 2) / Real.pi) :=
      lt_of_lt_of_le (by norm_num) (log_two_pow_div_pi_ge k.toNat)
    have hdiv := div_lt_div_of_pos_left hpos
      (by exact_mod_cast (by omega : 0 < s₁) : (0 : ℝ) < (s₁ : ℝ))
      (by exact_mod_cast h₁₂ : (s₁ : ℝ) < (s₂ : ℝ))
    linarith
  exact const_lt_of_pointwise_lt (fun k ↦ (hlt_all k).le) (hlt_all (-1))
    (aExt_nonneg (-1) s₂) (summable_sqrt_aExt s₂) (summable_sqrt_aExt s₁)

/-- Equality `constAStar 1 = constAAW 1` in dimension `s = 1`. -/
theorem constAStar_one_eq_constAAW_one : constAStar 1 = constAAW 1 := by
  rw [constAStar_def, constAAW_def]
  congr 2
  rw [sumFromNegOne_def, sumFromNegOne_def]
  have hterm : ∀ k : ℤ, aStar k 1 = aAW k 1 := fun k ↦ by
    rw [aStar_def, aAW_def, gpwConstant_eq_one_of_le (by omega : 1 ≤ 101), one_mul]
    simp only [Nat.cast_one, div_one]
    congr 1
    have h1 : Real.log ((2 : ℝ) ^ (k.toNat + 2) * Real.sqrt (2 / Real.pi)) =
        Real.log 2 + Real.log ((2 : ℝ) ^ (k.toNat + 1) * Real.sqrt (2 / Real.pi)) := by
      rw [show (2 : ℝ) ^ (k.toNat + 2) * Real.sqrt (2 / Real.pi) =
          2 * ((2 : ℝ) ^ (k.toNat + 1) * Real.sqrt (2 / Real.pi)) by
        rw [show k.toNat + 2 = (k.toNat + 1) + 1 by omega, pow_succ]; ring,
        Real.log_mul (by norm_num) (mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity))).ne']
    have h2 : Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (k.toNat + 1) + 1)) =
        Real.log 2 + Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k.toNat + 1) + 1)) := by
      rw [show 4 * Real.exp 1 * ((2 : ℝ) ^ (k.toNat + 1) + 1) =
          2 * (2 * Real.exp 1 * ((2 : ℝ) ^ (k.toNat + 1) + 1)) by ring,
        Real.log_mul (by norm_num) (by positivity)]
    rw [h1, h2]
    ring
  simp_rw [hterm]

/-- Strict improvement `constAStar s < constAAW s` for all `s ≥ 2`. -/
theorem constAStar_lt_constAAW {s : ℕ} (hs : 2 ≤ s) : constAStar s < constAAW s := by
  rw [constAStar_def, constAAW_def]
  have hlt_all : ∀ k : ℤ, aStar k s < aAW k s := fun k ↦ by
    rw [aStar_def, aAW_def]
    apply mul_lt_mul_of_pos_left _ (bSeq_pos k)
    have h1 : Real.log (gpwConstant s * (2 : ℝ) ^ (k.toNat + 2) * Real.sqrt (2 / Real.pi)) =
        Real.log (gpwConstant s) + Real.log 2 +
          Real.log ((2 : ℝ) ^ (k.toNat + 1) * Real.sqrt (2 / Real.pi)) := by
      rw [show gpwConstant s * (2 : ℝ) ^ (k.toNat + 2) * Real.sqrt (2 / Real.pi) =
          gpwConstant s * (2 * ((2 : ℝ) ^ (k.toNat + 1) * Real.sqrt (2 / Real.pi))) by
        rw [show k.toNat + 2 = (k.toNat + 1) + 1 by omega, pow_succ]; ring,
        Real.log_mul (gpwConstant_pos s).ne'
          (mul_pos (by norm_num) (mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity)))).ne',
        Real.log_mul (by norm_num) (mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity))).ne']
      ring
    have h2 : Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (k.toNat + 1) + 1)) =
        Real.log 2 + Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k.toNat + 1) + 1)) := by
      rw [show 4 * Real.exp 1 * ((2 : ℝ) ^ (k.toNat + 1) + 1) =
          2 * (2 * Real.exp 1 * ((2 : ℝ) ^ (k.toNat + 1) + 1)) by ring,
        Real.log_mul (by norm_num) (by positivity)]
    rw [h1, h2]
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := lt_of_lt_of_le (by norm_num) log_two_ge_rat
    have hdiv2 := div_le_div_of_nonneg_left (by linarith : 0 ≤ Real.log 2)
      (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hs : (2 : ℝ) ≤ (s : ℝ))
    have hgpw := (log_gpwConstant_div_le (by omega : 1 ≤ s)).trans log_eleven_div_ten_le
    rw [add_div, add_div]
    linarith
  exact const_lt_of_pointwise_lt (fun k ↦ (hlt_all k).le) (hlt_all (-1))
    (aStar_nonneg (-1) s) (summable_sqrt_aStar s) (summable_sqrt_aAW s)

/-- Strict comparison `constAStar s < constAExt s` for all `s ≥ 1`. -/
theorem constAStar_lt_constAExt {s : ℕ} (hs : 1 ≤ s) : constAStar s < constAExt s := by
  rw [constAStar_def, constAExt_def]
  have hlt_all : ∀ k : ℤ, aStar k s < aExt k s := fun k ↦ by
    rw [aStar_def, aExt_def]
    apply mul_lt_mul_of_pos_left _ (bSeq_pos k)
    have hC_pos := gpwConstant_pos s
    have hpi_pos := Real.pi_pos
    have hsq_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.2 (by positivity)
    have hdiff1 : Real.log (gpwConstant s * (2 : ℝ) ^ (k.toNat + 2) * Real.sqrt (2 / Real.pi)) -
        Real.log (gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k.toNat + 2)) ≤
        Real.log (2 * Real.pi) / 2 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have hsimp : (gpwConstant s * (2 : ℝ) ^ (k.toNat + 2) * Real.sqrt (2 / Real.pi)) /
          (gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k.toNat + 2)) =
          Real.sqrt (2 * Real.pi) / gpwConstant s := by
        have hC : gpwConstant s ≠ 0 := hC_pos.ne'
        have h2 : (2 : ℝ) ^ (k.toNat + 2) ≠ 0 := by positivity
        have hpi : Real.pi ≠ 0 := hpi_pos.ne'
        have hsq : Real.sqrt (2 / Real.pi) * Real.pi = Real.sqrt (2 * Real.pi) := by
          rw [Real.sqrt_div (by norm_num),
            show Real.sqrt 2 / Real.sqrt Real.pi * Real.pi =
              Real.sqrt 2 * (Real.pi / Real.sqrt Real.pi) by ring,
            Real.div_sqrt, ← Real.sqrt_mul (by norm_num)]
        field_simp
        nlinarith [hsq]
      rw [hsimp, Real.log_div (Real.sqrt_pos.2 (by positivity)).ne' hC_pos.ne',
        Real.log_sqrt (by positivity)]
      linarith [Real.log_nonneg (one_le_gpwConstant s)]
    have hdiv1 : (Real.log (gpwConstant s * (2 : ℝ) ^ (k.toNat + 2) * Real.sqrt (2 / Real.pi)) -
        Real.log (gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k.toNat + 2))) / (s : ℝ) ≤
        Real.log (2 * Real.pi) / 2 := by
      have hlog_nn : 0 ≤ Real.log (2 * Real.pi) / 2 :=
        div_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_d4])) (by norm_num)
      exact (div_le_div_of_nonneg_right hdiff1 (Nat.cast_nonneg s)).trans
        (div_le_self hlog_nn (by exact_mod_cast hs))
    have hmono : Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k.toNat + 1) + 1)) ≤
        Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k.toNat + 2) + 1)) :=
      Real.log_le_log (by positivity)
        (by have : (2 : ℝ) ^ (k.toNat + 1) ≤ (2 : ℝ) ^ (k.toNat + 2) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            nlinarith [Real.exp_pos 1])
    have hgap : Real.log (2 * Real.pi) / 2 <
        Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k.toNat + 2) + 1)) := by
      have hpi_lt : Real.pi < 4 := lt_trans Real.pi_lt_d4 (by norm_num)
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k.toNat + 2) :=
        (show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num).trans_le
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hlog_lt := Real.log_lt_log (by positivity) (by nlinarith :
        2 * Real.pi < 2 * Real.exp 1 * ((2 : ℝ) ^ (k.toNat + 2) + 1))
      have hlog_pos : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_d4])
      linarith
    rw [sub_div] at hdiv1
    linarith
  exact const_lt_of_pointwise_lt (fun k ↦ (hlt_all k).le) (hlt_all (-1))
    (aStar_nonneg (-1) s) (summable_sqrt_aStar s) (summable_sqrt_aExt s)

end Papers.arxiv_2305_04686
