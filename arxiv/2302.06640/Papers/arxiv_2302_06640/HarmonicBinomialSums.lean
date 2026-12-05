module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, "Logarithmic integrals with
   applications to BBP and Euler-type sums", arXiv:2302.06640 (v1),
   https://arxiv.org/abs/2302.06640. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CatalanConstant
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2302_06640.CyclotomicBeta

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2302_06640.HigherDenominatorIntegrals
import TauCeti.Analysis.Calculus.RealCharts

/-!
# Harmonic Central-Binomial Sums, Clausen Series, and Odd-Degree Cauchy Log Integrals

This module formalizes under standard Lean axioms the harmonic central-binomial series identities
(Examples 12, 13, and 15, Ablinger's series, the central-binomial odd-square convolution, and the
inverse-square central-binomial series), Section 2 Theorem 2.9 on odd-degree logarithmic Cauchy
integrals, and Example 16 from Necdet Batir, *Logarithmic integrals with applications to BBP and
Euler-type sums* (`arXiv:2302.06640v1`).

## Main declarations

* `summable_two_pow_mul_harmonic_two_mul_add_one_sub_div_centralBinom`,
  `hasSum_two_pow_mul_harmonic_two_mul_add_one_sub_div_centralBinom`,
  `tsum_two_pow_mul_harmonic_two_mul_add_one_sub_div_centralBinom`,
  `sum_range_centralBinom_mul_div_odd_sq`, `hasSum_centralBinom_div_eight_pow`,
  `tsum_centralBinom_div_eight_pow`, `summable_centralBinom_div_eight_pow_mul_odd_sq`,
  `hasSum_centralBinom_div_eight_pow_mul_odd_sq`, `tsum_centralBinom_div_eight_pow_mul_odd_sq`.
* `summable_two_pow_mul_harmonic_div_centralBinom`,
  `hasSum_two_pow_mul_harmonic_div_centralBinom`, `tsum_two_pow_mul_harmonic_div_centralBinom`,
  `summable_two_pow_mul_harmonic_two_mul_add_one_div_centralBinom`,
  `hasSum_two_pow_mul_harmonic_two_mul_add_one_div_centralBinom`,
  `tsum_two_pow_mul_harmonic_two_mul_add_one_div_centralBinom`.
* `intervalIntegrable_log_pow_add_one_div_sq_add_one`,
  `summable_two_pow_mul_sum_batirCosNode_div_centralBinom`,
  `integral_unit_log_pow_add_one_div_sq_add_one_of_odd`.
* `summable_three_pow_succ_mul_harmonic_two_mul_sub_div_centralBinom`,
  `hasSum_three_pow_succ_mul_harmonic_two_mul_sub_div_centralBinom`,
  `tsum_three_pow_succ_mul_harmonic_two_mul_sub_div_centralBinom`,
  `intervalIntegrable_add_one_mul_log_add_one_div_cube_add_one`,
  `integral_unit_add_one_mul_log_add_one_div_cube_add_one`.

## Source correspondence

* `\label{Theorem2.9}`, `\label{e:44}`: `intervalIntegrable_log_pow_add_one_div_sq_add_one`,
  `summable_two_pow_mul_sum_batirCosNode_div_centralBinom`,
  `integral_unit_log_pow_add_one_div_sq_add_one_of_odd`.
* `\label{Example12}` (`[6, Identity 4.7]`, `[8, Eq. 21]`):
  `sum_range_centralBinom_mul_div_odd_sq`, `hasSum_centralBinom_div_eight_pow`,
  `tsum_centralBinom_div_eight_pow`, `summable_centralBinom_div_eight_pow_mul_odd_sq`,
  `hasSum_centralBinom_div_eight_pow_mul_odd_sq`, `tsum_centralBinom_div_eight_pow_mul_odd_sq`,
  `summable_two_pow_mul_harmonic_two_mul_add_one_sub_div_centralBinom`,
  `hasSum_two_pow_mul_harmonic_two_mul_add_one_sub_div_centralBinom`,
  `tsum_two_pow_mul_harmonic_two_mul_add_one_sub_div_centralBinom`.
* `\label{Example13}` (`[1, Eq. (44)]`): `summable_two_pow_mul_harmonic_div_centralBinom`,
  `hasSum_two_pow_mul_harmonic_div_centralBinom`, `tsum_two_pow_mul_harmonic_div_centralBinom`,
  `summable_two_pow_mul_harmonic_two_mul_add_one_div_centralBinom`,
  `hasSum_two_pow_mul_harmonic_two_mul_add_one_div_centralBinom`,
  `tsum_two_pow_mul_harmonic_two_mul_add_one_div_centralBinom`.
* `\label{Example15}`, `\label{Example16}`:
  `summable_three_pow_succ_mul_harmonic_two_mul_sub_div_centralBinom`,
  `hasSum_three_pow_succ_mul_harmonic_two_mul_sub_div_centralBinom`,
  `tsum_three_pow_succ_mul_harmonic_two_mul_sub_div_centralBinom`,
  `intervalIntegrable_add_one_mul_log_add_one_div_cube_add_one`,
  `integral_unit_add_one_mul_log_add_one_div_cube_add_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_06640

open Filter Finset MeasureTheory Real Set
open scoped Nat Topology

private lemma mul_one_sub_le_quarter (u : ℝ) : u * (1 - u) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (u - 1 / 2)]

private lemma one_sub_two_mul_pos (u : ℝ) : 0 < 1 - 2 * u * (1 - u) := by
  nlinarith [sq_nonneg (2 * u - 1)]

private lemma image_Ioo_and_injOn_of_hasDerivAt_pos (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    {f' : ℝ → ℝ} (hcont : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Ioo a b, 0 < f' x) :
    f '' Ioo a b = Ioo (f a) (f b) ∧ InjOn f (Ioo a b) := by
  have hmono : StrictMonoOn f (Icc a b) := strictMonoOn_of_deriv_pos (convex_Icc a b) hcont
    fun x hx ↦ by rw [interior_Icc] at hx; rw [(hd x hx).deriv]; exact hpos x hx
  refine ⟨Subset.antisymm ?_ (intermediate_value_Ioo hab.le hcont),
    hmono.injOn.mono Ioo_subset_Icc_self⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hmono ⟨le_rfl, hab.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1,
    hmono ⟨hx.1.le, hx.2.le⟩ ⟨hab.le, le_rfl⟩ hx.2⟩

private lemma hasSum_setIntegral_Ioo_of_nonneg {a b : ℝ} {F : ℕ → ℝ → ℝ}
    (hnn : ∀ n, ∀ x ∈ Ioo a b, 0 ≤ F n x)
    (hint : ∀ n, Integrable (F n) (volume.restrict (Ioo a b)))
    (hsum : Summable fun n ↦ ∫ x in Ioo a b, F n x) :
    HasSum (fun n ↦ ∫ x in Ioo a b, F n x) (∫ x in Ioo a b, ∑' n, F n x) :=
  MeasureTheory.hasSum_integral_of_summable_integral_norm hint <|
    hsum.congr fun n ↦ setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      (Real.norm_of_nonneg (hnn n x hx)).symm

/-! ### Part 1: Example 12, Central-Binomial Convolution, and Inverse-Square Series -/

private lemma gamma_sq_div_odd_factorial (n : ℕ) :
    Gamma ((n : ℝ) + 1) * Gamma ((n : ℝ) + 1) / ((2 * n + 1).factorial : ℝ) =
      1 / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) := by
  have hcb := congrArg (Nat.cast (R := ℝ))
    (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n))
  rw [show 2 * n - n = n by omega] at hcb; push_cast at hcb
  rw [Gamma_nat_eq_factorial, Nat.factorial_succ (2 * n)]; push_cast
  rw [← hcb]; field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : n ≤ 2 * n)).ne',
    show (2 * (n : ℝ) + 1) ≠ 0 by positivity]

private lemma batir_two_digamma_one_term (n : ℕ) :
    (2 : ℝ) ^ n * Gamma ((n : ℝ) + 2 - 1 / (1 : ℝ)) * Gamma ((n : ℝ) + 1 / (1 : ℝ)) /
        ((2 * n + 1).factorial : ℝ) *
        (digamma ((n : ℝ) + 2 - 1 / (1 : ℝ)) - digamma (2 * (n : ℝ) + 2)) =
      -((2 : ℝ) ^ n * ((harmonic (2 * n + 1) : ℝ) - (harmonic n : ℝ)) /
        ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) := by
  rw [div_one, show (n : ℝ) + 2 - 1 = (n : ℝ) + 1 by ring,
    show 2 * (n : ℝ) + 2 = ((2 * n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    digamma_nat_add_one_eq, digamma_nat_add_one_eq, mul_assoc ((2 : ℝ) ^ n),
    mul_div_assoc ((2 : ℝ) ^ n), gamma_sq_div_odd_factorial]; ring

private lemma integral_unit_log_add_one_div_sq_add_one :
    (∫ x in (0 : ℝ)..1, log (x + 1) / (x ^ 2 + 1)) = π / 8 * log 2 := by
  let v : ℝ → ℝ := fun x ↦ (1 - x) / (x + 1)
  have hv_mem : ∀ x ∈ Ioo (0 : ℝ) 1, v x ∈ Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨div_pos (sub_pos.mpr hx.2) (by linarith [hx.1]),
      (div_lt_one (by linarith [hx.1])).mpr (by linarith [hx.1])⟩
  have hv_inv : ∀ x ∈ Ioo (0 : ℝ) 1, v (v x) = x := fun x hx ↦ by
    dsimp [v]; field_simp [show x + 1 ≠ 0 by linarith [hx.1]]; ring
  have himg : v '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 :=
    Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hv_mem x hx)
      fun y hy ↦ ⟨v y, hv_mem y hy, hv_inv y hy⟩
  have hinj : InjOn v (Ioo 0 1) := fun x hx y hy hxy ↦ by rw [← hv_inv x hx, hxy, hv_inv y hy]
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt v (-2 / (x + 1) ^ 2) (Ioo 0 1) x :=
    fun x hx ↦ (((hasDerivAt_id' x).const_sub 1).div ((hasDerivAt_id' x).add_const 1)
      (by linarith [hx.1])).congr_deriv (by ring) |>.hasDerivWithinAt
  have hint_f : IntegrableOn (fun x : ℝ ↦ log (x + 1) / (x ^ 2 + 1)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((ContinuousOn.div (ContinuousOn.log (by fun_prop) fun x hx ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hx; linarith [hx.1]) (by fun_prop)
        fun x _ ↦ by positivity).intervalIntegrable)
  have hint_c : IntegrableOn (fun x : ℝ ↦ log 2 / (x ^ 2 + 1)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((ContinuousOn.div continuousOn_const (by fun_prop) fun _ _ ↦ by positivity
        ).intervalIntegrable)
  have hIoo : (∫ x in Ioo (0 : ℝ) 1, log (x + 1) / (x ^ 2 + 1)) =
      (∫ x in Ioo (0 : ℝ) 1, log 2 / (x ^ 2 + 1)) -
        ∫ x in Ioo (0 : ℝ) 1, log (x + 1) / (x ^ 2 + 1) := by
    conv_lhs => rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
      ← integral_sub hint_c hint_f]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx1 : 0 < x + 1 := by linarith [hx.1]
    rw [smul_eq_mul, abs_div, abs_neg, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hx1),
      show v x + 1 = 2 / (x + 1) by dsimp [v]; field_simp [hx1.ne']; ring,
      log_div two_ne_zero hx1.ne',
      show v x ^ 2 + 1 = 2 * (x ^ 2 + 1) / (x + 1) ^ 2 by dsimp [v]; field_simp [hx1.ne']; ring]
    field_simp [hx1.ne', show x ^ 2 + 1 ≠ 0 by positivity]
  have harctan : (∫ x in (0 : ℝ)..1, log 2 / (x ^ 2 + 1)) = log 2 * (π / 4) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ ((hasDerivAt_arctan x).const_mul (log 2)).congr_deriv (by rw [add_comm]; ring))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint_c),
      arctan_one, arctan_zero, mul_zero, sub_zero]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at harctan ⊢
  linarith

/-- Summability of the harmonic central-binomial difference series weighted by `2 ^ n`. -/
theorem summable_two_pow_mul_harmonic_two_mul_add_one_sub_div_centralBinom :
    Summable fun n : ℕ ↦
      (2 : ℝ) ^ n * ((harmonic (2 * n + 1) : ℝ) - (harmonic n : ℝ)) /
        ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) :=
  (summable_batir_two_mul_digamma_series (q := 1) (by norm_num)).neg.congr fun n ↦ by
    rw [batir_two_digamma_one_term, neg_neg]

/-- Closed-form `HasSum` evaluation of the `2 ^ n` harmonic central-binomial difference series
in terms of `π * log 2` and `catalanConstant`. -/
theorem hasSum_two_pow_mul_harmonic_two_mul_add_one_sub_div_centralBinom :
    HasSum (fun n : ℕ ↦ (2 : ℝ) ^ n * ((harmonic (2 * n + 1) : ℝ) - (harmonic n : ℝ)) /
      ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) (π / 4 * log 2 + catalanConstant) := by
  have h27 := integral_unit_rpow_two_mul_log_div_rpow_two_mul_add_one (q := 1) (by norm_num)
  have hlhs : (∫ x in (0 : ℝ)..1,
      (x ^ (2 * (1 : ℝ) - 2) + 1) * log (x ^ (1 : ℝ) + 1) / (x ^ (2 * (1 : ℝ)) + 1)) =
      2 * (π / 8 * log 2) := by
    rw [← integral_unit_log_add_one_div_sq_add_one, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show 2 * (1 : ℝ) - 2 = 0 by ring, rpow_zero, rpow_one,
      show 2 * (1 : ℝ) = (2 : ℕ) by norm_num, rpow_natCast]; ring
  rw [hlhs, show (4 * (1 : ℝ) - 1) / (4 * 1) = 3 / 4 by norm_num,
    show (2 * (1 : ℝ) - 1) / (4 * 1) = 1 / 4 by norm_num,
    polygamma_one_three_fourths_sub_one_fourth, tsum_congr batir_two_digamma_one_term,
    tsum_neg] at h27
  have hval : (∑' n : ℕ, (2 : ℝ) ^ n * ((harmonic (2 * n + 1) : ℝ) - (harmonic n : ℝ)) /
      ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) = π / 4 * log 2 + catalanConstant := by
    linarith
  exact hval ▸ summable_two_pow_mul_harmonic_two_mul_add_one_sub_div_centralBinom.hasSum

/-- Closed-form `tsum` evaluation of the `2 ^ n` harmonic central-binomial difference series
in terms of `π * log 2` and `catalanConstant`. -/
theorem tsum_two_pow_mul_harmonic_two_mul_add_one_sub_div_centralBinom :
    (∑' n : ℕ, (2 : ℝ) ^ n * ((harmonic (2 * n + 1) : ℝ) - (harmonic n : ℝ)) /
      ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) = π / 4 * log 2 + catalanConstant :=
  hasSum_two_pow_mul_harmonic_two_mul_add_one_sub_div_centralBinom.tsum_eq

private noncomputable def centralBinomConv (e m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    centralBinomHalf k * centralBinomHalf (m - k) / (2 * (k : ℝ) + 1) ^ e

private lemma centralBinomConv_step (e m : ℕ) :
    (2 * (m : ℝ) + 3) * centralBinomConv (e + 1) (m + 1) -
      (2 * (m : ℝ) + 2) * centralBinomConv (e + 1) m =
      centralBinomConv e (m + 1) - centralBinomConv e m := by
  have h1 : (2 * (m : ℝ) + 3) * centralBinomConv (e + 1) (m + 1) = centralBinomConv e (m + 1) +
      ∑ k ∈ Finset.range (m + 1), centralBinomHalf k * centralBinomHalf (m - k) *
        (2 * ((m - k : ℕ) : ℝ) + 1) / (2 * (k : ℝ) + 1) ^ (e + 1) := by
    dsimp [centralBinomConv]
    rw [Finset.sum_range_succ (n := m + 1), mul_add, Finset.mul_sum,
      Finset.sum_range_succ (n := m + 1), add_right_comm, ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ ?_) ?_
    · have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.succ_sub hk_le, show (2 * (m : ℝ) + 3) =
        (2 * (k : ℝ) + 1) + 2 * (((m - k : ℕ) : ℝ) + 1) by rw [Nat.cast_sub hk_le]; ring,
        pow_succ]
      field_simp [show (2 * (k : ℝ) + 1) ≠ 0 by positivity]
      linear_combination centralBinomHalf k * two_mul_succ_mul_centralBinomHalf_succ (m - k)
    · rw [show 2 * ((m + 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + 3 by push_cast; ring, pow_succ]
      field_simp [show (2 * (m : ℝ) + 3) ≠ 0 by positivity]
  have h2 : (2 * (m : ℝ) + 2) * centralBinomConv (e + 1) m = centralBinomConv e m +
      ∑ k ∈ Finset.range (m + 1), centralBinomHalf k * centralBinomHalf (m - k) *
        (2 * ((m - k : ℕ) : ℝ) + 1) / (2 * (k : ℝ) + 1) ^ (e + 1) := by
    dsimp [centralBinomConv]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show (2 * (m : ℝ) + 2) = (2 * (k : ℝ) + 1) + (2 * ((m - k : ℕ) : ℝ) + 1) by
      rw [Nat.cast_sub hk_le]; ring, pow_succ]
    field_simp [show (2 * (k : ℝ) + 1) ≠ 0 by positivity]
  linarith

private lemma centralBinomConv_one (m : ℕ) :
    (2 * (m : ℝ) + 1) * centralBinomHalf m * centralBinomConv 1 m = 1 := by
  have hc0 : ∀ n : ℕ, centralBinomConv 0 n = 1 := fun n ↦ by
    simpa [centralBinomConv] using sum_range_centralBinomHalf_mul n
  induction m with
  | zero => simp [centralBinomConv, centralBinomHalf_zero]
  | succ m ih =>
    have hstep := centralBinomConv_step 0 m
    rw [hc0 (m + 1), hc0 m, sub_self, sub_eq_zero] at hstep
    calc (2 * ((m + 1 : ℕ) : ℝ) + 1) * centralBinomHalf (m + 1) * centralBinomConv 1 (m + 1)
        = centralBinomHalf (m + 1) * ((2 * (m : ℝ) + 3) * centralBinomConv 1 (m + 1)) := by
            push_cast; ring
      _ = (2 * ((m : ℝ) + 1) * centralBinomHalf (m + 1)) * centralBinomConv 1 m := by
            rw [hstep]; ring
      _ = 1 := by rw [two_mul_succ_mul_centralBinomHalf_succ, ih]

/-- Finite convolution identity relating central binomial coefficients and odd squares to
harmonic differences. -/
theorem sum_range_centralBinom_mul_div_odd_sq (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      ((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ) / (2 * (k : ℝ) + 1) ^ 2) =
      (16 : ℝ) ^ n * ((harmonic (2 * n + 1) : ℝ) - (harmonic n : ℝ)) /
        ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) := by
  have hU_val : ∀ m : ℕ, (2 * (m : ℝ) + 1) * centralBinomHalf m * centralBinomConv 2 m =
      (harmonic (2 * m + 1) : ℝ) - (harmonic m : ℝ) := fun m ↦ by
    induction m with
    | zero => simp [centralBinomConv, centralBinomHalf_zero]
    | succ m ih =>
      have hrec := two_mul_succ_mul_centralBinomHalf_succ m
      have hW1 : centralBinomHalf (m + 1) * centralBinomConv 1 (m + 1) =
          1 / (2 * (m : ℝ) + 3) := by
        have h := centralBinomConv_one (m + 1)
        rw [eq_div_iff (by positivity)]; push_cast at h; linarith
      have hW0 : centralBinomHalf (m + 1) * centralBinomConv 1 m = 1 / (2 * (m : ℝ) + 2) := by
        rw [eq_div_iff (by positivity)]
        linear_combination centralBinomConv 1 m * hrec + centralBinomConv_one m
      have hh : (harmonic (2 * (m + 1) + 1) : ℝ) - (harmonic (m + 1) : ℝ) =
          ((harmonic (2 * m + 1) : ℝ) - (harmonic m : ℝ)) +
            1 / (2 * (m : ℝ) + 3) - 1 / (2 * (m : ℝ) + 2) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 by omega,
          harmonic_succ (2 * m + 1 + 1), harmonic_succ (2 * m + 1), harmonic_succ m]; push_cast
        field_simp [show (m : ℝ) + 1 ≠ 0 by positivity,
          show 2 * (m : ℝ) + 2 ≠ 0 by positivity, show 2 * (m : ℝ) + 3 ≠ 0 by positivity]; ring
      have hmul : (2 * ((m + 1 : ℕ) : ℝ) + 1) * centralBinomHalf (m + 1) *
          centralBinomConv 2 (m + 1) =
          (2 * ((m : ℝ) + 1) * centralBinomHalf (m + 1)) * centralBinomConv 2 m +
            centralBinomHalf (m + 1) * centralBinomConv 1 (m + 1) -
            centralBinomHalf (m + 1) * centralBinomConv 1 m := by
        push_cast; linear_combination centralBinomHalf (m + 1) * centralBinomConv_step 1 m
      rw [hmul, hrec, ih, hW1, hW0, hh]
  have hcb_eq : ∀ j : ℕ, ((2 * j).choose j : ℝ) = 4 ^ j * centralBinomHalf j := fun j ↦ by
    rw [centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose,
      mul_div_cancel₀ _ (by positivity)]
  have hlhs : (∑ k ∈ Finset.range (n + 1),
      ((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ) / (2 * (k : ℝ) + 1) ^ 2) =
      4 ^ n * centralBinomConv 2 n := by
    dsimp [centralBinomConv]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hcb_eq k, hcb_eq (n - k), show (4 : ℝ) ^ k * centralBinomHalf k *
        ((4 : ℝ) ^ (n - k) * centralBinomHalf (n - k)) / (2 * (k : ℝ) + 1) ^ 2 =
      ((4 : ℝ) ^ k * (4 : ℝ) ^ (n - k)) *
        (centralBinomHalf k * centralBinomHalf (n - k) / (2 * (k : ℝ) + 1) ^ 2) by ring,
      ← pow_add, Nat.add_sub_of_le hk_le]
  rw [hlhs, eq_div_iff (mul_ne_zero (by positivity)
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')), hcb_eq n,
    show (16 : ℝ) ^ n = (4 : ℝ) ^ n * (4 : ℝ) ^ n by rw [← mul_pow]; norm_num]
  linear_combination ((4 : ℝ) ^ n * (4 : ℝ) ^ n) * hU_val n

/-- Closed-form `HasSum` evaluation $\sum_{n=0}^{\infty} \binom{2n}{n} / 8^n = \sqrt{2}$. -/
theorem hasSum_centralBinom_div_eight_pow :
    HasSum (fun n : ℕ ↦ ((2 * n).choose n : ℝ) / (8 : ℝ) ^ n) √2 := by
  have hs := hasSum_centralBinomHalf_mul_pow (r := (1 / 2 : ℝ)) (by norm_num)
  rw [show ((1 : ℝ) - 1 / 2) ^ (-1 / 2 : ℝ) = √2 by
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, inv_rpow zero_le_two,
      ← rpow_neg zero_le_two, show -(-1 / 2 : ℝ) = 1 / 2 by ring, sqrt_eq_rpow]] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, div_pow, one_pow,
    show (8 : ℝ) ^ n = 4 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
  field_simp [show (4 : ℝ) ^ n ≠ 0 by positivity, show (2 : ℝ) ^ n ≠ 0 by positivity]

/-- Closed-form `tsum` evaluation $\sum_{n=0}^{\infty} \binom{2n}{n} / 8^n = \sqrt{2}$. -/
theorem tsum_centralBinom_div_eight_pow :
    (∑' n : ℕ, ((2 * n).choose n : ℝ) / (8 : ℝ) ^ n) = √2 :=
  hasSum_centralBinom_div_eight_pow.tsum_eq

/-- Summability of the central-binomial series weighted by `1 / (8 ^ n * (2 * n + 1) ^ 2)`. -/
theorem summable_centralBinom_div_eight_pow_mul_odd_sq :
    Summable fun n : ℕ ↦ ((2 * n).choose n : ℝ) / ((8 : ℝ) ^ n * (2 * (n : ℝ) + 1) ^ 2) :=
  hasSum_centralBinom_div_eight_pow.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (le_mul_of_one_le_right (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))

/-- Closed-form `HasSum` evaluation of $\sum_{n=0}^{\infty} \binom{2n}{n} / (8^n (2n + 1)^2)$
in terms of `catalanConstant` and `π * log 2`. -/
theorem hasSum_centralBinom_div_eight_pow_mul_odd_sq :
    HasSum (fun n : ℕ ↦ ((2 * n).choose n : ℝ) / ((8 : ℝ) ^ n * (2 * (n : ℝ) + 1) ^ 2))
      (√2 * catalanConstant / 2 + √2 * π * log 2 / 8) := by
  let f : ℕ → ℝ := fun k ↦ ((2 * k).choose k : ℝ) / ((8 : ℝ) ^ k * (2 * (k : ℝ) + 1) ^ 2)
  let g : ℕ → ℝ := fun k ↦ ((2 * k).choose k : ℝ) / (8 : ℝ) ^ k
  have hf : Summable f := summable_centralBinom_div_eight_pow_mul_odd_sq
  have hg : Summable g := hasSum_centralBinom_div_eight_pow.summable
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm'
    (hf.congr fun k ↦ (Real.norm_of_nonneg (by dsimp [f]; positivity)).symm) hf
    (hg.congr fun k ↦ (Real.norm_of_nonneg (by dsimp [g]; positivity)).symm) hg
  have hconv : (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), f k * g (n - k)) =
      π / 4 * log 2 + catalanConstant := by
    rw [← tsum_two_pow_mul_harmonic_two_mul_add_one_sub_div_centralBinom]
    refine tsum_congr fun n ↦ ?_
    have hsum_eq : (∑ k ∈ Finset.range (n + 1), f k * g (n - k)) = (1 / (8 : ℝ) ^ n) *
        ∑ k ∈ Finset.range (n + 1), ((2 * k).choose k : ℝ) *
          ((2 * (n - k)).choose (n - k) : ℝ) / (2 * (k : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp [f, g]
      rw [← show (8 : ℝ) ^ k * (8 : ℝ) ^ (n - k) = (8 : ℝ) ^ n by
        rw [← pow_add, Nat.add_sub_of_le hk_le]]
      field_simp [show (8 : ℝ) ^ k ≠ 0 by positivity, show (8 : ℝ) ^ (n - k) ≠ 0 by positivity,
        show (2 * (k : ℝ) + 1) ^ 2 ≠ 0 by positivity]
    rw [hsum_eq, sum_range_centralBinom_mul_div_odd_sq n,
      show (16 : ℝ) ^ n = (8 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← mul_pow]; norm_num]
    field_simp [show (8 : ℝ) ^ n ≠ 0 by positivity]
  rw [tsum_centralBinom_div_eight_pow, hconv] at hcauchy
  have hmul : (∑' n : ℕ, f n) * (√2 * √2) = (π / 4 * log 2 + catalanConstant) * √2 := by
    linear_combination √2 * hcauchy
  rw [mul_self_sqrt zero_le_two] at hmul
  exact (show (∑' n : ℕ, f n) = √2 * catalanConstant / 2 + √2 * π * log 2 / 8 by linarith) ▸
    hf.hasSum

/-- Closed-form `tsum` evaluation of $\sum_{n=0}^{\infty} \binom{2n}{n} / (8^n (2n + 1)^2)$
in terms of `catalanConstant` and `π * log 2`. -/
theorem tsum_centralBinom_div_eight_pow_mul_odd_sq :
    (∑' n : ℕ, ((2 * n).choose n : ℝ) / ((8 : ℝ) ^ n * (2 * (n : ℝ) + 1) ^ 2)) =
      √2 * catalanConstant / 2 + √2 * π * log 2 / 8 :=
  hasSum_centralBinom_div_eight_pow_mul_odd_sq.tsum_eq

/-! ### Part 2: Ablinger's Harmonic Central-Binomial Series and Example 13 -/

private lemma integral_Ioo_pow_mul_one_sub_pow (n : ℕ) :
    (∫ u in Ioo (0 : ℝ) 1, u ^ n * (1 - u) ^ n) =
      1 / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) := by
  have hcongr : EqOn (fun u : ℝ ↦ u ^ n * (1 - u) ^ n)
      (fun u : ℝ ↦ u ^ (((n : ℝ) + 1) - 1) * (1 - u) ^ (((n : ℝ) + 1) - 1)) (Ioo 0 1) :=
    fun _ _ ↦ by dsimp only; rw [add_sub_cancel_right, rpow_natCast, rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    betaIntegral_eq_gamma_div (by positivity) (by positivity),
    show ((n : ℝ) + 1) + ((n : ℝ) + 1) = (((2 * n + 1 : ℕ) : ℝ) + 1) by push_cast; ring,
    Gamma_nat_eq_factorial (((2 * n + 1 : ℕ))), gamma_sq_div_odd_factorial]

private lemma four_pow_le_odd_mul_centralBinom (n : ℕ) :
    (4 : ℝ) ^ n ≤ (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
  suffices h : 4 ^ n ≤ (2 * n + 1) * n.centralBinom by
    rw [← Nat.centralBinom_eq_two_mul_choose]; exact_mod_cast h
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := Nat.succ_mul_centralBinom_succ n
    rw [pow_succ']
    nlinarith [Nat.zero_le n]

private lemma odd_mul_centralBinom_pos (n : ℕ) :
    0 < (2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ) :=
  lt_of_lt_of_le (by positivity) (four_pow_le_odd_mul_centralBinom n)

private lemma hasSum_pow_div_centralBinom_eq_integral {z : ℝ} (hz0 : 0 ≤ z) (hz2 : z ≤ 2) :
    HasSum (fun n : ℕ ↦ z ^ n / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)))
      (∫ u in Ioo (0 : ℝ) 1, 1 / (1 - z * u * (1 - u))) := by
  let F : ℕ → ℝ → ℝ := fun n u ↦ z ^ n * (u ^ n * (1 - u) ^ n)
  have hF_nn : ∀ n, ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ F n u := fun n u hu ↦
    mul_nonneg (pow_nonneg hz0 n) (mul_nonneg (pow_nonneg hu.1.le n)
      (pow_nonneg (sub_nonneg.mpr hu.2.le) n))
  have hF_int : ∀ n, Integrable (F n) (volume.restrict (Ioo (0 : ℝ) 1)) := fun n ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((by fun_prop : Continuous (F n)).intervalIntegrable 0 1)
  have hval : (fun n : ℕ ↦ ∫ u in Ioo (0 : ℝ) 1, F n u) =
      fun n : ℕ ↦ z ^ n / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) := by
    ext n; dsimp [F]; rw [integral_const_mul, integral_Ioo_pow_mul_one_sub_pow, mul_one_div]
  have hsum : Summable fun n : ℕ ↦ ∫ u in Ioo (0 : ℝ) 1, F n u := by
    rw [hval]
    refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [div_le_iff₀ (odd_mul_centralBinom_pos n)]
    calc z ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ hz0 hz2 n
      _ = (1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      _ ≤ (1 / 2 : ℝ) ^ n * ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) :=
          mul_le_mul_of_nonneg_left (four_pow_le_odd_mul_centralBinom n) (by positivity)
  have hhas := hasSum_setIntegral_Ioo_of_nonneg hF_nn hF_int hsum
  have hpt : (∫ u in Ioo (0 : ℝ) 1, ∑' n : ℕ, F n u) =
      ∫ u in Ioo (0 : ℝ) 1, 1 / (1 - z * u * (1 - u)) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      have hg := (hasSum_geometric_of_lt_one
        (mul_nonneg (mul_nonneg hz0 hu.1.le) (sub_nonneg.mpr hu.2.le))
        (by nlinarith [mul_one_sub_le_quarter u] : z * u * (1 - u) < 1)).congr_fun
        (g := fun n ↦ F n u) fun n ↦ by dsimp [F]; rw [← mul_pow, ← mul_pow, mul_assoc]
      rw [hg.tsum_eq, one_div]
  rwa [hval, hpt] at hhas

private lemma hasSum_four_sin_sq_pow_div_centralBinom {θ : ℝ} (hθ : θ ∈ Ioc 0 (π / 4)) :
    HasSum (fun n : ℕ ↦ (4 * sin θ ^ 2) ^ n / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)))
      (2 * θ / sin (2 * θ)) := by
  have hsin_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [pi_pos, hθ.2])
  have hcos_pos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hθ.1],
    by linarith [pi_pos, hθ.2]⟩
  have h4_le : 4 * sin θ ^ 2 ≤ 2 := by
    have hsq := pow_le_pow_left₀ hsin_pos.le (sin_pi_div_four ▸ sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [pi_pos, hθ.1]) (by linarith [pi_pos]) hθ.2) 2
    rw [div_pow, sq_sqrt zero_le_two] at hsq; linarith
  have hs := hasSum_pow_div_centralBinom_eq_integral (by positivity) h4_le
  suffices h : (∫ u in Ioo (0 : ℝ) 1, 1 / (1 - 4 * sin θ ^ 2 * u * (1 - u))) =
      2 * θ / sin (2 * θ) by rwa [h] at hs
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have htrig : ∀ u : ℝ,
      cos θ ^ 2 + (2 * u - 1) ^ 2 * sin θ ^ 2 = 1 - 4 * sin θ ^ 2 * u * (1 - u) :=
    fun _ ↦ by linear_combination sin_sq_add_cos_sq θ
  let G : ℝ → ℝ := fun u ↦ 1 / sin (2 * θ) * arctan ((2 * u - 1) * tan θ)
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G (1 / (1 - 4 * sin θ ^ 2 * u * (1 - u))) u := fun u _ ↦ by
    refine (((hasDerivAt_arctan ((2 * u - 1) * tan θ)).comp u
      ((((hasDerivAt_id' u).const_mul 2).sub_const 1).mul_const (tan θ))).const_mul
      (1 / sin (2 * θ))).congr_deriv ?_
    have hden : 0 < cos θ ^ 2 + (2 * u - 1) ^ 2 * sin θ ^ 2 := by
      nlinarith [sq_pos_of_pos hcos_pos, sq_nonneg ((2 * u - 1) * sin θ)]
    rw [tan_eq_sin_div_cos, sin_two_mul, ← htrig u]
    field_simp [hsin_pos.ne', hcos_pos.ne', hden.ne']
  have hint : IntervalIntegrable (fun u : ℝ ↦ 1 / (1 - 4 * sin θ ^ 2 * u * (1 - u))) volume 0 1 :=
    (ContinuousOn.div continuousOn_const (by fun_prop) fun u _ ↦ by
      linarith [htrig u, sq_pos_of_pos hcos_pos, sq_nonneg ((2 * u - 1) * sin θ)]
      ).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; dsimp [G]
  rw [show (2 * (1 : ℝ) - 1) * tan θ = tan θ by ring,
    show (2 * (0 : ℝ) - 1) * tan θ = -tan θ by ring, arctan_neg,
    arctan_tan (by linarith [pi_pos, hθ.1]) (by linarith [pi_pos, hθ.2])]; ring

private lemma hasSum_two_pow_div_centralBinom :
    HasSum (fun n : ℕ ↦ (2 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) (π / 2) := by
  have h := hasSum_four_sin_sq_pow_div_centralBinom (θ := π / 4) ⟨by positivity, le_rfl⟩
  rwa [sin_pi_div_four, div_pow, sq_sqrt zero_le_two, show (4 : ℝ) * (2 / 2 ^ 2) = 2 by norm_num,
    show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two, div_one] at h

private lemma harmonic_eq_trig_integral (n : ℕ) :
    (harmonic n : ℝ) = ∫ θ in Ioo (0 : ℝ) (π / 4),
      2 * sin (2 * θ) * (1 - (2 * sin θ ^ 2) ^ n) / cos (2 * θ) := by
  have hy_int : (harmonic n : ℝ) = ∫ y in Ioo (0 : ℝ) 1, (1 - y ^ n) / (1 - y) := by
    have hcongr : EqOn (fun y : ℝ ↦ (1 - y ^ n) / (1 - y))
        (fun y : ℝ ↦ ∑ k ∈ Finset.range n, y ^ k) (Ioo 0 1) := fun y hy ↦ by
      dsimp only
      have h := geom_sum_eq (x := y) (by linarith [hy.2]) n
      rw [eq_div_iff (by linarith [hy.2])] at h; rw [div_eq_iff (by linarith [hy.2])]; linarith
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      integral_finsetSum _ fun k _ ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le
        zero_le_one).mp ((continuous_pow k).intervalIntegrable 0 1), harmonic, Rat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]; simp
  let ψ : ℝ → ℝ := fun θ ↦ 1 - cos (2 * θ)
  have hψ_eq : ∀ θ : ℝ, ψ θ = 2 * sin θ ^ 2 := fun θ ↦ by
    dsimp [ψ]; rw [cos_two_mul']; linear_combination -(sin_sq_add_cos_sq θ)
  have hd : ∀ θ ∈ Ioo (0 : ℝ) (π / 4), HasDerivAt ψ (2 * sin (2 * θ)) θ := fun θ _ ↦
    (((hasDerivAt_id' θ).const_mul 2).cos.const_sub 1).congr_deriv (by ring)
  obtain ⟨himg, hinj⟩ := image_Ioo_and_injOn_of_hasDerivAt_pos ψ (by positivity) (by fun_prop) hd
    fun θ hθ ↦ mul_pos two_pos (sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
      (by linarith [hθ.2, pi_pos]))
  rw [show ψ 0 = 0 by simp [ψ], show ψ (π / 4) = 1 by
    dsimp [ψ]; rw [show 2 * (π / 4) = π / 2 by ring, cos_pi_div_two, sub_zero]] at himg
  rw [hy_int, ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ hθ ↦ (hd θ hθ).hasDerivWithinAt) hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hsin2 : 0 < sin (2 * θ) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
    (by linarith [hθ.2, pi_pos])
  rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * sin (2 * θ)), hψ_eq,
    show 1 - 2 * sin θ ^ 2 = cos (2 * θ) by linarith [hψ_eq θ], mul_div_assoc]

private lemma integral_ablinger_trig :
    (∫ θ in Ioo (0 : ℝ) (π / 4), (π * sin (2 * θ) - 4 * θ) / cos (2 * θ)) =
      2 * catalanConstant - π / 2 * log 2 := by
  obtain ⟨harctan_img, _⟩ := image_Ioo_and_injOn_of_hasDerivAt_pos arctan zero_lt_one
    (by fun_prop) (fun t _ ↦ hasDerivAt_arctan t) fun _ _ ↦ by positivity
  rw [arctan_zero, arctan_one] at harctan_img
  let α : ℝ → ℝ := fun t ↦ π / 4 - arctan t
  have himg : α '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (π / 4) := by
    ext θ; refine ⟨?_, fun hθ ↦ ?_⟩
    · rintro ⟨t, ht, rfl⟩
      have hmem : arctan t ∈ Ioo (0 : ℝ) (π / 4) := harctan_img ▸ ⟨t, ht, rfl⟩
      dsimp [α]; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    · obtain ⟨t, ht, htan⟩ : π / 4 - θ ∈ arctan '' Ioo (0 : ℝ) 1 := by
        rw [harctan_img]; exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      exact ⟨t, ht, by dsimp [α]; linarith⟩
  have hinj : InjOn α (Ioo 0 1) := fun x _ y _ h ↦ arctan_injective (by dsimp [α] at h; linarith)
  have hd_α : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt α (-(1 / (1 + t ^ 2))) (Ioo 0 1) t :=
    fun t _ ↦ ((hasDerivAt_arctan t).const_sub (π / 4)).hasDerivWithinAt
  have hpull : EqOn (fun t : ℝ ↦ |-(1 / (1 + t ^ 2))| •
      ((π * sin (2 * α t) - 4 * α t) / cos (2 * α t)))
      (fun t : ℝ ↦ -π * t / (1 + t ^ 2) + 2 * (arctan t / t)) (Ioo 0 1) := fun t ht ↦ by
    dsimp only [α]; have h1t : 0 < 1 + t ^ 2 := by positivity
    have hsin2 : sin (2 * arctan t) = 2 * t / (1 + t ^ 2) := by
      rw [sin_two_mul, sin_arctan, cos_arctan]
      field_simp [(sqrt_pos.mpr h1t).ne', h1t.ne']; rw [sq_sqrt h1t.le]
    have hcos2 : cos (2 * arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
      rw [cos_two_mul', sin_arctan, cos_arctan]
      field_simp [(sqrt_pos.mpr h1t).ne', h1t.ne']; rw [sq_sqrt h1t.le]
    rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity),
      show 2 * (π / 4 - arctan t) = π / 2 - 2 * arctan t by ring,
      sin_pi_div_two_sub, cos_pi_div_two_sub, hsin2, hcos2]
    field_simp [ht.1.ne', h1t.ne']; ring
  have hint1 : IntegrableOn (fun t : ℝ ↦ -π * t / (1 + t ^ 2)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((ContinuousOn.div (by fun_prop) (by fun_prop) fun _ _ ↦ by positivity).intervalIntegrable)
  have hint2 : IntegrableOn (fun t : ℝ ↦ 2 * (arctan t / t)) (Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      intervalIntegrable_arctan_div_self).const_mul 2
  have hval1 : (∫ t in Ioo (0 : ℝ) 1, -π * t / (1 + t ^ 2)) = -(π / 2) * log 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(π / 2) * log (1 + s ^ 2)) (-π * t / (1 + t ^ 2)) t :=
      fun t _ ↦ ((((hasDerivAt_pow 2 t).const_add 1).log (by positivity)).const_mul
        (-(π / 2))).congr_deriv (by field_simp [show (1 : ℝ) + t ^ 2 ≠ 0 by positivity]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint1)]; norm_num
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd_α hinj,
    setIntegral_congr_fun measurableSet_Ioo hpull, integral_add hint1 hint2, hval1,
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_arctan_div_self]; ring

/-- Summability of Ablinger's harmonic central-binomial series weighted by `2 ^ n`. -/
theorem summable_two_pow_mul_harmonic_div_centralBinom :
    Summable fun n : ℕ ↦
      (2 : ℝ) ^ n * (harmonic n : ℝ) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) := by
  have hh_nn : ∀ n : ℕ, 0 ≤ (harmonic n : ℝ) := fun n ↦ by
    rw [harmonic, Rat.cast_sum]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hgeom : Summable fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ n := by
    simpa only [pow_one] using
      summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
  refine hgeom.of_nonneg_of_le (fun n ↦ div_nonneg (mul_nonneg (by positivity) (hh_nn n))
    (by positivity)) fun n ↦ ?_
  have hh_le : (harmonic n : ℝ) ≤ (n : ℝ) := by
    rw [harmonic, Rat.cast_sum]
    calc (∑ i ∈ Finset.range n, ((((i + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ))
        ≤ ∑ _ ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          push_cast; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos i)
      _ = (n : ℝ) := by simp
  have hbeta_le :
      (2 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
    rw [div_le_iff₀ (odd_mul_centralBinom_pos n),
      show (2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n by rw [← mul_pow]; norm_num]
    exact mul_le_mul_of_nonneg_left (four_pow_le_odd_mul_centralBinom n) (by positivity)
  rw [mul_div_right_comm, mul_comm (n : ℝ)]
  exact mul_le_mul hbeta_le hh_le (hh_nn n) (by positivity)

/-- Closed-form `HasSum` evaluation of Ablinger's harmonic central-binomial series
in terms of `catalanConstant` and `π * log 2`. -/
theorem hasSum_two_pow_mul_harmonic_div_centralBinom :
    HasSum (fun n : ℕ ↦
      (2 : ℝ) ^ n * (harmonic n : ℝ) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)))
      (2 * catalanConstant - π / 2 * log 2) := by
  let a : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))
  let F : ℕ → ℝ → ℝ := fun n θ ↦ a n * (2 * sin (2 * θ) * (1 - (2 * sin θ ^ 2) ^ n) / cos (2 * θ))
  have h1_cos : ∀ θ : ℝ, 1 - 2 * sin θ ^ 2 = cos (2 * θ) := fun θ ↦ by
    rw [cos_two_mul']; linear_combination -(sin_sq_add_cos_sq θ)
  have hF_nn : ∀ n, ∀ θ ∈ Ioo (0 : ℝ) (π / 4), 0 ≤ F n θ := fun n θ hθ ↦ by
    have hsin2 : 0 < sin (2 * θ) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
      (by linarith [hθ.2, pi_pos])
    have hcos2 : 0 < cos (2 * θ) := cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2]⟩
    have h1_nn : 0 ≤ 1 - (2 * sin θ ^ 2) ^ n :=
      sub_nonneg.mpr (pow_le_one₀ (by positivity) (by linarith [h1_cos θ]))
    dsimp [F, a]; positivity
  have hF_int : ∀ n, Integrable (F n) (volume.restrict (Ioo (0 : ℝ) (π / 4))) := fun n ↦ by
    have hbdd : ∀ θ ∈ Ioo (0 : ℝ) (π / 4), ‖F n θ‖ ≤ a n * (2 * (n : ℝ)) := fun θ hθ ↦ by
      rw [Real.norm_of_nonneg (hF_nn n θ hθ)]; dsimp [F]
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp [a]; positivity)
      have hcos2 : 0 < cos (2 * θ) := cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2]⟩
      have hgeom : 1 - (2 * sin θ ^ 2) ^ n =
          cos (2 * θ) * ∑ k ∈ Finset.range n, (2 * sin θ ^ 2) ^ k := by
        have h := geom_sum_eq (x := 2 * sin θ ^ 2) (by linarith [h1_cos θ]) n
        rw [eq_div_iff (by linarith [h1_cos θ])] at h
        calc 1 - (2 * sin θ ^ 2) ^ n = -((2 * sin θ ^ 2) ^ n - 1) := by ring
          _ = -((∑ k ∈ Finset.range n, (2 * sin θ ^ 2) ^ k) * (2 * sin θ ^ 2 - 1)) := by rw [← h]
          _ = cos (2 * θ) * ∑ k ∈ Finset.range n, (2 * sin θ ^ 2) ^ k := by rw [← h1_cos θ]; ring
      rw [hgeom, mul_div_assoc, mul_div_cancel_left₀ _ hcos2.ne']
      have hsum_le : (∑ k ∈ Finset.range n, (2 * sin θ ^ 2) ^ k) ≤ (n : ℝ) :=
        (Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ (by positivity)
          (by linarith [h1_cos θ])).trans_eq (by simp)
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, (2 * sin θ ^ 2) ^ k :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hsin2 : 0 < sin (2 * θ) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
        (by linarith [hθ.2, pi_pos])
      nlinarith [sin_le_one (2 * θ)]
    have hcont : ContinuousOn (F n) (Ioo 0 (π / 4)) := ContinuousOn.mul continuousOn_const
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ ↦
        (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2]⟩).ne')
    exact IntegrableOn.of_bound measure_Ioo_lt_top (hcont.aestronglyMeasurable measurableSet_Ioo)
      (a n * (2 * (n : ℝ))) ((ae_restrict_mem measurableSet_Ioo).mono hbdd)
  have hF_val : (fun n : ℕ ↦ ∫ θ in Ioo (0 : ℝ) (π / 4), F n θ) = fun n : ℕ ↦
      (2 : ℝ) ^ n * (harmonic n : ℝ) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) := by
    ext n; dsimp [F, a]; rw [integral_const_mul, ← harmonic_eq_trig_integral, div_mul_eq_mul_div]
  have hhas := hasSum_setIntegral_Ioo_of_nonneg hF_nn hF_int
    (hF_val.symm ▸ summable_two_pow_mul_harmonic_div_centralBinom)
  have hpt : (∫ θ in Ioo (0 : ℝ) (π / 4), ∑' n : ℕ, F n θ) =
      ∫ θ in Ioo (0 : ℝ) (π / 4), (π * sin (2 * θ) - 4 * θ) / cos (2 * θ) :=
    setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ by
      have hsin2 : sin (2 * θ) ≠ 0 :=
        (sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, pi_pos])).ne'
      have hcos2 : cos (2 * θ) ≠ 0 :=
        (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2]⟩).ne'
      have hcomb := ((hasSum_two_pow_div_centralBinom.sub
        (hasSum_four_sin_sq_pow_div_centralBinom ⟨hθ.1, hθ.2.le⟩)).mul_left
        (2 * sin (2 * θ) / cos (2 * θ))).congr_fun (g := fun n ↦ F n θ) fun n ↦ by
          dsimp [F, a]
          rw [show (4 * sin θ ^ 2) ^ n = (2 : ℝ) ^ n * (2 * sin θ ^ 2) ^ n by
            rw [← mul_pow]; ring]
          ring
      rw [hcomb.tsum_eq]; field_simp [hsin2, hcos2]; ring
  rwa [hF_val, hpt, integral_ablinger_trig] at hhas

/-- Closed-form `tsum` evaluation of Ablinger's harmonic central-binomial series. -/
theorem tsum_two_pow_mul_harmonic_div_centralBinom :
    (∑' n : ℕ, (2 : ℝ) ^ n * (harmonic n : ℝ) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) =
      2 * catalanConstant - π / 2 * log 2 :=
  hasSum_two_pow_mul_harmonic_div_centralBinom.tsum_eq

/-- Summability of the odd-index harmonic central-binomial series weighted by `2 ^ n`. -/
theorem summable_two_pow_mul_harmonic_two_mul_add_one_div_centralBinom :
    Summable fun n : ℕ ↦ (2 : ℝ) ^ n * (harmonic (2 * n + 1) : ℝ) /
      ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) :=
  (summable_two_pow_mul_harmonic_two_mul_add_one_sub_div_centralBinom.add
    summable_two_pow_mul_harmonic_div_centralBinom).congr fun _ ↦ by ring

/-- Closed-form `HasSum` evaluation of $\sum_{n=0}^{\infty} 2^n H_{2n+1} / ((2n+1)\binom{2n}{n})$
in terms of `catalanConstant` and `π * log 2`. -/
theorem hasSum_two_pow_mul_harmonic_two_mul_add_one_div_centralBinom :
    HasSum (fun n : ℕ ↦ (2 : ℝ) ^ n * (harmonic (2 * n + 1) : ℝ) /
      ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) (3 * catalanConstant - π / 4 * log 2) := by
  have h := hasSum_two_pow_mul_harmonic_two_mul_add_one_sub_div_centralBinom.add
    hasSum_two_pow_mul_harmonic_div_centralBinom
  rw [show (π / 4 * log 2 + catalanConstant) + (2 * catalanConstant - π / 2 * log 2) =
    3 * catalanConstant - π / 4 * log 2 by ring] at h
  exact h.congr_fun fun _ ↦ by ring

/-- Closed-form `tsum` evaluation of $\sum_{n=0}^{\infty} 2^n H_{2n+1} / ((2n+1)\binom{2n}{n})$. -/
theorem tsum_two_pow_mul_harmonic_two_mul_add_one_div_centralBinom :
    (∑' n : ℕ, (2 : ℝ) ^ n * (harmonic (2 * n + 1) : ℝ) /
      ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) = 3 * catalanConstant - π / 4 * log 2 :=
  hasSum_two_pow_mul_harmonic_two_mul_add_one_div_centralBinom.tsum_eq

/-! ### Part 3: Section 2, Theorem 2.9 (Odd-Degree Logarithmic Cauchy Integrals) -/

/-- Interval integrability of `log (x ^ m + 1) / (x ^ 2 + 1)` on `[0, 1]`. -/
theorem intervalIntegrable_log_pow_add_one_div_sq_add_one (m : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ log (x ^ m + 1) / (x ^ 2 + 1)) MeasureTheory.volume 0 1 :=
  (continuousOn_log_rpow_add_one_div (α := (m : ℝ)) (β := 2) (Nat.cast_nonneg m)
    zero_le_two).intervalIntegrable.congr fun x _ ↦ by rw [rpow_natCast, rpow_two]

private lemma integral_unit_log_pow_eq_half_pullback (m : ℕ) :
    2 * (∫ x in (0 : ℝ)..1, log (x ^ m + 1) / (x ^ 2 + 1)) =
      (∫ u in Ioo (0 : ℝ) 1, log (((1 - u) / u) ^ m + 1) / (1 - 2 * u * (1 - u))) -
        (m : ℝ) * catalanConstant := by
  have hmain := (integrableOn_and_integral_batirCompKernel (α := (m : ℝ)) (β := 2)
    (Nat.cast_nonneg m) one_lt_two).2
  have hlhs : (∫ x in (0 : ℝ)..1,
      (x ^ ((2 : ℝ) - 2) + 1) * log (x ^ (m : ℝ) + 1) / (x ^ (2 : ℝ) + 1)) =
      2 * ∫ x in (0 : ℝ)..1, log (x ^ m + 1) / (x ^ 2 + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [sub_self, rpow_zero, rpow_natCast, rpow_two]; ring
  have hchart : (fun u : ℝ ↦ u / (1 - u)) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    rw [TauCeti.image_div_one_sub_Ioo (u0 := 0) zero_lt_one]; norm_num
  have hpull : (∫ t in Ioi (0 : ℝ), batirCompKernel (m : ℝ) 2 t) =
      ∫ u in Ioo (0 : ℝ) 1, log (((1 - u) / u) ^ m + 1) / (1 - 2 * u * (1 - u)) := by
    rw [← hchart, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u hu ↦ (TauCeti.hasDerivAt_div_one_sub (ne_of_lt hu.2)).hasDerivWithinAt)
      (TauCeti.strictMonoOn_div_one_sub.injOn.mono Ioo_subset_Iio_self)]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have hsum_pos : 0 < u ^ m + (1 - u) ^ m := add_pos (pow_pos hu.1 m) (pow_pos hu1 m)
    have hlog : log ((u / (1 - u)) ^ (m : ℝ) + 1) - (m : ℝ) * log (u / (1 - u)) =
        log (((1 - u) / u) ^ m + 1) := by
      rw [rpow_natCast, show (u / (1 - u)) ^ m + 1 = (u ^ m + (1 - u) ^ m) / (1 - u) ^ m by
          rw [div_pow]; field_simp [(pow_pos hu1 m).ne'],
        show ((1 - u) / u) ^ m + 1 = (u ^ m + (1 - u) ^ m) / u ^ m by
          rw [div_pow]; field_simp [(pow_pos hu.1 m).ne']; ring,
        log_div hsum_pos.ne' (pow_pos hu1 m).ne', log_div hsum_pos.ne' (pow_pos hu.1 m).ne',
        log_div hu.1.ne' hu1.ne', log_pow, log_pow]; ring
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hu1 2)), batirCompKernel_def, sub_self,
      rpow_zero, one_mul, hlog,
      show (u / (1 - u)) ^ (2 : ℝ) + 1 = (1 - 2 * u * (1 - u)) / (1 - u) ^ 2 by
        rw [rpow_two, div_pow]; field_simp [(pow_pos hu1 2).ne']; ring]
    field_simp [(pow_pos hu1 2).ne', (one_sub_two_mul_pos u).ne']
  rw [hlhs, hpull, show (2 * (2 : ℝ) - 1) / (2 * 2) = 3 / 4 by norm_num,
    show ((2 : ℝ) - 1) / (2 * 2) = 1 / 4 by norm_num,
    polygamma_one_three_fourths_sub_one_fourth] at hmain; linarith

private lemma cauchy_geom_log {c w : ℝ} (hc0 : 0 < c) (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hcw : c * w < 1) :
    Summable (fun r : ℕ ↦ w ^ (r + 1) * ∑ p ∈ Finset.Icc 1 (r + 1), c ^ p / (p : ℝ)) ∧
      (∑' r : ℕ, w ^ (r + 1) * ∑ p ∈ Finset.Icc 1 (r + 1), c ^ p / (p : ℝ)) =
        -log (1 - c * w) / (1 - w) := by
  have hIcc : ∀ r : ℕ, (∑ j ∈ Finset.range (r + 1), c ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) =
      ∑ p ∈ Finset.Icc 1 (r + 1), c ^ p / (p : ℝ) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, ← Finset.sum_Icc_succ_top (Nat.le_add_left 1 (r + 1))]
  let f : ℕ → ℝ := fun i ↦ w ^ i
  let g : ℕ → ℝ := fun j ↦ (c * w) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
  have hf_has : HasSum f ((1 - w)⁻¹) := hasSum_geometric_of_lt_one hw0 hw1
  have hg_has : HasSum g (-log (1 - c * w)) :=
    (Real.hasSum_pow_div_log_of_abs_lt_one
      (abs_lt.mpr ⟨by linarith [mul_nonneg hc0.le hw0], hcw⟩)).congr_fun fun j ↦ by
      dsimp [g]; push_cast; rfl
  have hf_n := hf_has.summable.congr fun i ↦ (Real.norm_of_nonneg (pow_nonneg hw0 i)).symm
  have hg_n := hg_has.summable.congr fun j ↦ (Real.norm_of_nonneg (by dsimp [g]; positivity)).symm
  have hconv_eq : ∀ r : ℕ, (∑ k ∈ Finset.range (r + 1), f k * g (r - k)) =
      w ^ (r + 1) * ∑ p ∈ Finset.Icc 1 (r + 1), c ^ p / (p : ℝ) := fun r ↦ by
    rw [← Finset.sum_range_reflect (fun k ↦ f k * g (r - k)) (r + 1), ← hIcc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    dsimp [f, g]
    rw [show r - (r - j) = j by omega, mul_pow,
      show w ^ (r - j) * (c ^ (j + 1) * w ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) =
        (w ^ (r - j) * w ^ (j + 1)) * (c ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) by ring,
      ← pow_add, show r - j + (j + 1) = r + 1 by omega]
  refine ⟨(summable_sum_mul_range_of_summable_norm' hf_n hf_has.summable hg_n
    hg_has.summable).congr hconv_eq, ?_⟩
  have htsum := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm' hf_n hf_has.summable hg_n
    hg_has.summable
  rw [hf_has.tsum_eq, hg_has.tsum_eq, tsum_congr hconv_eq] at htsum
  rw [← htsum, inv_mul_eq_div]

private lemma summable_and_integral_log_batirCosNode_cauchy {m k : ℕ} (hk : k < m / 2) :
    Summable (fun n : ℕ ↦ (2 : ℝ) ^ n * (∑ p ∈ Finset.Icc 1 n, (batirCosNode m k + 1) ^ p /
      (p : ℝ)) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))) ∧
      (∫ u in Ioo (0 : ℝ) 1,
        log (1 - 2 * u * (1 - u) * (batirCosNode m k + 1)) / (1 - 2 * u * (1 - u))) =
        -∑' n : ℕ, (2 : ℝ) ^ n * (∑ p ∈ Finset.Icc 1 n, (batirCosNode m k + 1) ^ p / (p : ℝ)) /
          ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) := by
  set c : ℝ := batirCosNode m k + 1
  have hc0 : 0 < c := batirCosNode_add_one_pos hk
  have hc2 : c < 2 := batirCosNode_add_one_lt_two hk
  set S : ℕ → ℝ := fun n ↦ ∑ p ∈ Finset.Icc 1 n, c ^ p / (p : ℝ)
  have hS_nn : ∀ n, 0 ≤ S n := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  let F : ℕ → ℝ → ℝ := fun r u ↦ (2 * u * (1 - u)) ^ (r + 1) * S (r + 1)
  have hF_nn : ∀ r, ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ F r u := fun _ u hu ↦
    mul_nonneg (pow_nonneg (mul_nonneg (mul_nonneg zero_le_two hu.1.le)
      (sub_nonneg.mpr hu.2.le)) _) (hS_nn _)
  have hF_int : ∀ r, Integrable (F r) (volume.restrict (Ioo (0 : ℝ) 1)) := fun r ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((by fun_prop : Continuous (F r)).intervalIntegrable 0 1)
  have hF_val : ∀ r : ℕ, (∫ u in Ioo (0 : ℝ) 1, F r u) = (2 : ℝ) ^ (r + 1) * S (r + 1) /
      ((2 * ((r + 1 : ℕ) : ℝ) + 1) * ((2 * (r + 1)).choose (r + 1) : ℝ)) := fun r ↦ by
    have heq : F r =
        fun u ↦ ((2 : ℝ) ^ (r + 1) * S (r + 1)) * (u ^ (r + 1) * (1 - u) ^ (r + 1)) :=
      funext fun _ ↦ by dsimp [F]; rw [mul_pow, mul_pow]; ring
    rw [heq, integral_const_mul, integral_Ioo_pow_mul_one_sub_pow, mul_one_div]
  have hsum_F : Summable fun r : ℕ ↦ ∫ u in Ioo (0 : ℝ) 1, F r u := by
    refine (cauchy_geom_log hc0 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (by linarith : c * (1 / 2) < 1)).1.of_nonneg_of_le
      (fun r ↦ setIntegral_nonneg measurableSet_Ioo (hF_nn r)) fun r ↦ ?_
    rw [hF_val r, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hS_nn _)
    rw [div_le_iff₀ (odd_mul_centralBinom_pos (r + 1)), show (2 : ℝ) ^ (r + 1) =
      (1 / 2 : ℝ) ^ (r + 1) * (4 : ℝ) ^ (r + 1) by rw [← mul_pow]; norm_num]
    exact mul_le_mul_of_nonneg_left (four_pow_le_odd_mul_centralBinom (r + 1)) (by positivity)
  let a : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n * S n / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))
  have ha_sum : Summable a :=
    (summable_nat_add_iff 1).mp (hsum_F.congr hF_val)
  refine ⟨ha_sum, ?_⟩
  have hhas := hasSum_setIntegral_Ioo_of_nonneg hF_nn hF_int hsum_F
  have htsum_eq : (∑' n : ℕ, a n) = ∑' r : ℕ, ∫ u in Ioo (0 : ℝ) 1, F r u := by
    rw [ha_sum.tsum_eq_zero_add, show a 0 = 0 by simp [a, S], zero_add]
    exact tsum_congr fun r ↦ (hF_val r).symm
  have hpt : (∫ u in Ioo (0 : ℝ) 1, ∑' r : ℕ, F r u) =
      -∫ u in Ioo (0 : ℝ) 1, log (1 - 2 * u * (1 - u) * c) / (1 - 2 * u * (1 - u)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hw0 : 0 ≤ 2 * u * (1 - u) :=
      mul_nonneg (mul_nonneg zero_le_two hu.1.le) (sub_nonneg.mpr hu.2.le)
    simpa [F, S, mul_comm c, neg_div] using (cauchy_geom_log hc0 hw0
      (by nlinarith [mul_one_sub_le_quarter u])
      (by nlinarith [mul_one_sub_le_quarter u] : c * (2 * u * (1 - u)) < 1)).2
  have hval := hhas.tsum_eq; rw [hpt] at hval; linarith

/-- Summability of the inner cyclotomic central-binomial series for `k < m / 2`. -/
theorem summable_two_pow_mul_sum_batirCosNode_div_centralBinom {m k : ℕ} (hk : k < m / 2) :
    Summable fun n : ℕ ↦ (2 : ℝ) ^ n * (∑ p ∈ Finset.Icc 1 n, (batirCosNode m k + 1) ^ p /
      (p : ℝ)) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) :=
  (summable_and_integral_log_batirCosNode_cauchy hk).1

/-- Closed-form series evaluation of $\int_0^1 \frac{\log(x^m + 1)}{x^2 + 1}\,\mathrm{d}x$ for
every odd integer $m \ge 1$. -/
theorem integral_unit_log_pow_add_one_div_sq_add_one_of_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    (∫ x in (0 : ℝ)..1, log (x ^ m + 1) / (x ^ 2 + 1)) =
      π * (m : ℝ) / 8 * log 2 - 1 / 2 * ∑ k ∈ Finset.range ((m - 1) / 2), ∑' n : ℕ,
        (2 : ℝ) ^ n * (∑ p ∈ Finset.Icc 1 n, (batirCosNode m k + 1) ^ p / (p : ℝ)) /
          ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) := by
  have hm1 := integral_unit_log_pow_eq_half_pullback 1
  simp only [pow_one, Nat.cast_one, one_mul] at hm1
  have hbase_eq : (∫ u in Ioo (0 : ℝ) 1, -log u / (1 - 2 * u * (1 - u))) =
      π / 4 * log 2 + catalanConstant := by
    have hcongr : (∫ u in Ioo (0 : ℝ) 1, log ((1 - u) / u + 1) / (1 - 2 * u * (1 - u))) =
        ∫ u in Ioo (0 : ℝ) 1, -log u / (1 - 2 * u * (1 - u)) :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [show (1 - u) / u + 1 = u⁻¹ by field_simp [hu.1.ne']; ring, log_inv]
    rw [integral_unit_log_add_one_div_sq_add_one, hcongr] at hm1; linarith
  have hbase_int : IntegrableOn (fun u : ℝ ↦ -log u / (1 - 2 * u * (1 - u))) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (((intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).neg.mul_continuousOn
        (ContinuousOn.inv₀ (by fun_prop) fun u _ ↦ (one_sub_two_mul_pos u).ne')).congr
        fun _ _ ↦ (div_eq_mul_inv _ _).symm)
  have hk_int : ∀ k ∈ Finset.range ((m - 1) / 2), IntegrableOn
      (fun u : ℝ ↦ log (1 - 2 * u * (1 - u) * (batirCosNode m k + 1)) / (1 - 2 * u * (1 - u)))
      (Ioo 0 1) := fun k hk ↦ by
    have hk' : k < m / 2 := (Finset.mem_range.mp hk).trans_le (by omega)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((ContinuousOn.div (ContinuousOn.log (by fun_prop)
        fun u _ ↦ (one_sub_two_mul_batirCosNode_pos hk' u).ne') (by fun_prop)
        fun u _ ↦ (one_sub_two_mul_pos u).ne').intervalIntegrable)
  have hsplit : (∫ u in Ioo (0 : ℝ) 1, log (((1 - u) / u) ^ m + 1) / (1 - 2 * u * (1 - u))) =
      (∑ k ∈ Finset.range ((m - 1) / 2), ∫ u in Ioo (0 : ℝ) 1,
        log (1 - 2 * u * (1 - u) * (batirCosNode m k + 1)) / (1 - 2 * u * (1 - u))) +
        (m : ℝ) * ∫ u in Ioo (0 : ℝ) 1, -log u / (1 - 2 * u * (1 - u)) := by
    have hcongr : EqOn (fun u : ℝ ↦ log (((1 - u) / u) ^ m + 1) / (1 - 2 * u * (1 - u)))
        (fun u : ℝ ↦ (∑ k ∈ Finset.range ((m - 1) / 2),
          log (1 - 2 * u * (1 - u) * (batirCosNode m k + 1)) / (1 - 2 * u * (1 - u))) +
          (m : ℝ) * (-log u / (1 - 2 * u * (1 - u)))) (Ioo 0 1) := fun u hu ↦ by
      dsimp only
      rw [log_one_sub_div_pow_add_one_of_odd hm hodd hu.1, sub_div, Finset.sum_div]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      integral_add (integrable_finsetSum _ hk_int) (hbase_int.const_mul (m : ℝ)),
      integral_finsetSum _ hk_int, integral_const_mul]
  have hsum_val : (∑ k ∈ Finset.range ((m - 1) / 2), ∫ u in Ioo (0 : ℝ) 1,
        log (1 - 2 * u * (1 - u) * (batirCosNode m k + 1)) / (1 - 2 * u * (1 - u))) =
      -∑ k ∈ Finset.range ((m - 1) / 2), ∑' n : ℕ,
        (2 : ℝ) ^ n * (∑ p ∈ Finset.Icc 1 n, (batirCosNode m k + 1) ^ p / (p : ℝ)) /
          ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ (summable_and_integral_log_batirCosNode_cauchy
      ((Finset.mem_range.mp hk).trans_le (by omega))).2
  have hmain := integral_unit_log_pow_eq_half_pullback m
  rw [hsplit, hbase_eq, hsum_val] at hmain; linarith

/-! ### Part 4: Example 15 (Clausen Central-Binomial Harmonic Series) and Example 16 -/

private lemma gamma_succ_mul_gamma_div_even_factorial (p : ℕ) :
    Gamma ((p : ℝ) + 2) * Gamma ((p : ℝ) + 1) / ((2 * p + 2).factorial : ℝ) =
      1 / (((p + 1 : ℕ) : ℝ) * ((2 * (p + 1)).choose (p + 1) : ℝ)) := by
  set n : ℕ := p + 1
  have hcb := congrArg (Nat.cast (R := ℝ))
    (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n))
  rw [show 2 * n - n = n by omega] at hcb; push_cast at hcb
  rw [show (p : ℝ) + 2 = ((p + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Gamma_nat_eq_factorial (p + 1),
    Gamma_nat_eq_factorial p, show 2 * p + 2 = 2 * n by omega]
  change ((n.factorial : ℝ) * (p.factorial : ℝ)) / ((2 * n).factorial : ℝ) =
    1 / ((n : ℝ) * ((2 * n).choose n : ℝ))
  have hn_fac : (n.factorial : ℝ) = (n : ℝ) * (p.factorial : ℝ) := by
    dsimp [n]; rw [Nat.factorial_succ]; push_cast; rfl
  rw [← hcb, hn_fac]; field_simp [Nat.cast_ne_zero.mpr p.factorial_ne_zero,
    (by dsimp [n]; positivity : (n : ℝ) ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : n ≤ 2 * n)).ne']

private lemma batir_three_digamma_one_term (p : ℕ) :
    (3 : ℝ) ^ p * Gamma ((p : ℝ) + 3 - 1 / (1 : ℝ)) * Gamma ((p : ℝ) + 1 / (1 : ℝ)) /
        ((2 * p + 2).factorial : ℝ) *
        (digamma (2 * (p : ℝ) + 3) - digamma ((p : ℝ) + 3 - 1 / (1 : ℝ))) =
      1 / 3 * ((3 : ℝ) ^ (p + 1) * ((harmonic (2 * (p + 1)) : ℝ) - (harmonic (p + 1) : ℝ)) /
        (((p + 1 : ℕ) : ℝ) * ((2 * (p + 1)).choose (p + 1) : ℝ))) := by
  rw [div_one, show (p : ℝ) + 3 - 1 = ((p + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    show 2 * (p : ℝ) + 3 = ((2 * (p + 1) : ℕ) : ℝ) + 1 by push_cast; ring,
    digamma_nat_add_one_eq, digamma_nat_add_one_eq,
    show ((p + 1 : ℕ) : ℝ) + 1 = (p : ℝ) + 2 by push_cast; ring,
    mul_assoc ((3 : ℝ) ^ p), mul_div_assoc ((3 : ℝ) ^ p),
    gamma_succ_mul_gamma_div_even_factorial, pow_succ]; ring

/-- Summability of the `3 ^ (p + 1)` inverse central-binomial harmonic difference series. -/
theorem summable_three_pow_succ_mul_harmonic_two_mul_sub_div_centralBinom :
    Summable fun p : ℕ ↦ (3 : ℝ) ^ (p + 1) * ((harmonic (2 * (p + 1)) : ℝ) -
      (harmonic (p + 1) : ℝ)) / (((p + 1 : ℕ) : ℝ) * ((2 * (p + 1)).choose (p + 1) : ℝ)) :=
  ((summable_batir_three_mul_digamma_series (q := 1) (by norm_num)).mul_left 3).congr fun p ↦ by
    rw [batir_three_digamma_one_term]; ring

private lemma tsum_example15_eq_integral :
    (∑' p : ℕ, (3 : ℝ) ^ (p + 1) * ((harmonic (2 * (p + 1)) : ℝ) - (harmonic (p + 1) : ℝ)) /
      (((p + 1 : ℕ) : ℝ) * ((2 * (p + 1)).choose (p + 1) : ℝ))) =
      ∫ u in Ioo (0 : ℝ) 1, -3 * u * log u / (3 * u ^ 2 - 3 * u + 1) := by
  let F : ℕ → ℝ → ℝ := fun p u ↦ (3 * u * (1 - u)) ^ p * (-3 * u * log u)
  have hF_nn : ∀ p, ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ F p u := fun p u hu ↦
    mul_nonneg (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu.1.le)
      (sub_nonneg.mpr hu.2.le)) p) (by nlinarith [hu.1, log_neg hu.1 hu.2])
  have hcongr : ∀ p, EqOn (F p) (fun u : ℝ ↦ -(3 : ℝ) ^ (p + 1) *
      (u ^ ((p : ℝ) + 2 - 1) * (1 - u) ^ ((p : ℝ) + 1 - 1) * log u)) (Ioo 0 1) := fun p u _ ↦ by
    dsimp [F]; rw [show (p : ℝ) + 2 - 1 = ((p + 1 : ℕ) : ℝ) by push_cast; ring,
      add_sub_cancel_right, rpow_natCast, rpow_natCast, pow_succ u, pow_succ (3 : ℝ), mul_pow,
      mul_pow]; ring
  have hF_int : ∀ p, Integrable (F p) (volume.restrict (Ioo (0 : ℝ) 1)) := fun p ↦
    IntegrableOn.congr_fun ((integrableOn_Ioo_rpow_mul_one_sub_rpow_mul_log (a := (p : ℝ) + 2)
      (b := (p : ℝ) + 1) (by positivity) (by positivity)).const_mul (-(3 : ℝ) ^ (p + 1)))
      (fun _ hu ↦ (hcongr p hu).symm) measurableSet_Ioo
  have hF_val : (fun p : ℕ ↦ ∫ u in Ioo (0 : ℝ) 1, F p u) = fun p : ℕ ↦
      (3 : ℝ) ^ (p + 1) * ((harmonic (2 * (p + 1)) : ℝ) - (harmonic (p + 1) : ℝ)) /
        (((p + 1 : ℕ) : ℝ) * ((2 * (p + 1)).choose (p + 1) : ℝ)) := by
    ext p; rw [setIntegral_congr_fun measurableSet_Ioo (hcongr p), integral_const_mul,
      integral_Ioo_rpow_mul_one_sub_rpow_mul_log (by positivity) (by positivity),
      show ((p : ℝ) + 2) + ((p : ℝ) + 1) = ((2 * p + 2 : ℕ) : ℝ) + 1 by push_cast; ring,
      digamma_nat_add_one_eq,
      show (p : ℝ) + 2 = ((p + 1 : ℕ) : ℝ) + 1 by push_cast; ring, digamma_nat_add_one_eq,
      show ((p + 1 : ℕ) : ℝ) + 1 = (p : ℝ) + 2 by push_cast; ring,
      Gamma_nat_eq_factorial (2 * p + 2), gamma_succ_mul_gamma_div_even_factorial,
      show 2 * p + 2 = 2 * (p + 1) by omega]; ring
  have hhas := hasSum_setIntegral_Ioo_of_nonneg hF_nn hF_int
    (hF_val.symm ▸ summable_three_pow_succ_mul_harmonic_two_mul_sub_div_centralBinom)
  rw [hF_val] at hhas; rw [hhas.tsum_eq]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hg := (hasSum_geometric_of_lt_one
    (mul_nonneg (mul_nonneg (by norm_num) hu.1.le) (sub_nonneg.mpr hu.2.le))
    (by nlinarith [mul_one_sub_le_quarter u] : 3 * u * (1 - u) < 1)).mul_right (-3 * u * log u)
  rw [hg.tsum_eq, show 1 - 3 * u * (1 - u) = 3 * u ^ 2 - 3 * u + 1 by ring, inv_mul_eq_div]

private lemma integrableOn_and_integral_log_one_add_div :
    IntegrableOn (fun w : ℝ ↦ log (1 + w) / w) (Ioo 0 1) ∧
      (∫ w in Ioo (0 : ℝ) 1, log (1 + w) / w) = π ^ 2 / 12 := by
  have hint_on : IntegrableOn (fun w : ℝ ↦ log (1 + w) / w) (Ioo 0 1) := by
    have hcont : ContinuousOn (fun w : ℝ ↦ log (1 + w) / w) (Ioo 0 1) :=
      ContinuousOn.div (ContinuousOn.log (by fun_prop) fun w hw ↦ by linarith [hw.1])
        continuousOn_id fun _ hw ↦ hw.1.ne'
    refine IntegrableOn.of_bound measure_Ioo_lt_top (hcont.aestronglyMeasurable measurableSet_Ioo)
      1 ((ae_restrict_mem measurableSet_Ioo).mono fun w hw ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (log_nonneg (by linarith [hw.1])) hw.1.le)]
    exact (div_le_one hw.1).mpr ((log_le_sub_one_of_pos (by linarith [hw.1])).trans_eq (by ring))
  refine ⟨hint_on, ?_⟩
  have hint : IntervalIntegrable (fun w : ℝ ↦ -log (1 + w) / w) volume 0 1 :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint_on).neg.congr
      fun _ _ ↦ (neg_div _ _).symm
  have hc := Complex.ofRealCLM.intervalIntegral_comp_comm hint
  have hcongr : (∫ w : ℝ in (0 : ℝ)..1, Complex.ofRealCLM (-log (1 + w) / w)) =
      ∫ w : ℝ in (0 : ℝ)..1, (-Complex.log (1 - (w : ℂ) * (-1))) / (w : ℂ) := by
    refine intervalIntegral.integral_congr_ae (ae_iff.mpr (measure_mono_null (fun w hw ↦ ?_)
      measure_empty))
    simp only [Set.mem_ofPred_eq, not_imp, Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at hw
    exact hw.2 (by rw [Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_log (by linarith [hw.1.1]),
      show (1 : ℂ) - (w : ℂ) * (-1) = ((1 + w : ℝ) : ℂ) by push_cast; ring])
  have hp := TauCeti.Polylog.polylog_two_eq_integral (-1)
  rw [TauCeti.Polylog.polylog_two_neg_one, ← hcongr, hc, Complex.ofRealCLM_apply] at hp
  have hre : -(∫ w in (0 : ℝ)..1, log (1 + w) / w) = -(π ^ 2 / 12) := by
    rw [← intervalIntegral.integral_neg]
    exact (intervalIntegral.integral_congr fun _ _ ↦ (neg_div _ _).symm).trans
      (Complex.ofReal_injective (by simpa using hp.symm))
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hre; linarith

private lemma abs_log_cubic_quad_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |log (3 * u ^ 2 - 3 * u + 1)| ≤ 12 * u := by
  set z : ℝ := 3 * u * (1 - u)
  have hz0 : 0 ≤ z := by dsimp [z]; nlinarith
  have hz3 : z ≤ 3 / 4 := by dsimp [z]; nlinarith [mul_one_sub_le_quarter u]
  rw [← show 1 - z = 3 * u ^ 2 - 3 * u + 1 by dsimp [z]; ring,
    abs_of_nonpos (log_nonpos (by linarith) (by linarith)), ← log_inv]
  have hle1 : log ((1 - z)⁻¹) ≤ (1 - z)⁻¹ - 1 := log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
  have hle2 : (1 - z)⁻¹ - 1 ≤ 4 * z := by
    rw [← one_div, div_sub_one (by linarith), div_le_iff₀ (by linarith)]; nlinarith
  have hle3 : 4 * z ≤ 12 * u := by dsimp [z]; nlinarith [mul_nonneg hu0 hu0]
  linarith

private lemma integral_example15_part1 :
    IntegrableOn (fun u : ℝ ↦ (6 * u - 3) * log u / (3 * u ^ 2 - 3 * u + 1)) (Ioo 0 1) ∧
      -1 / 2 * (∫ u in Ioo (0 : ℝ) 1, (6 * u - 3) * log u / (3 * u ^ 2 - 3 * u + 1)) =
        -π ^ 2 / 9 := by
  have hq_pos : ∀ u : ℝ, 0 < 3 * u ^ 2 - 3 * u + 1 := fun u ↦ by nlinarith [sq_nonneg (u - 1 / 2)]
  have hcont_rat : ContinuousOn (fun u : ℝ ↦ (6 * u - 3) / (3 * u ^ 2 - 3 * u + 1)) (uIcc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun u _ ↦ (hq_pos u).ne'
  have hint_a : IntervalIntegrable
      (fun u : ℝ ↦ (6 * u - 3) * log u / (3 * u ^ 2 - 3 * u + 1)) volume 0 1 :=
    ((intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).mul_continuousOn
      hcont_rat).congr fun _ _ ↦ by ring
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_a, ?_⟩
  have hint_b_on : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun u : ℝ ↦ log (3 * u ^ 2 - 3 * u + 1) / u) volume a b := by
    have h01 : IntegrableOn (fun u : ℝ ↦ log (3 * u ^ 2 - 3 * u + 1) / u) (Ioo 0 1) := by
      have hcont : ContinuousOn (fun u : ℝ ↦ log (3 * u ^ 2 - 3 * u + 1) / u) (Ioo 0 1) :=
        ContinuousOn.div (ContinuousOn.log (by fun_prop) fun u _ ↦ (hq_pos u).ne')
          continuousOn_id fun _ hu ↦ hu.1.ne'
      refine IntegrableOn.of_bound measure_Ioo_lt_top
        (hcont.aestronglyMeasurable measurableSet_Ioo) 12
        ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ?_)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hu.1]
      exact (div_le_iff₀ hu.1).mpr (abs_log_cubic_quad_le hu.1.le hu.2.le)
    intro a b ha0 hab hb1
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (h01.mono_set fun u hu ↦ ⟨lt_of_le_of_lt ha0 hu.1, lt_of_lt_of_le hu.2 hb1⟩)
  let H : ℝ → ℝ := fun u ↦ log u * log (3 * u ^ 2 - 3 * u + 1)
  have hH_cont : ContinuousOn H (Icc 0 1) := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · rw [ContinuousWithinAt, show H 0 = 0 by simp [H], tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun x : ℝ ↦ 12 * |x * log x|) (𝓝[Icc 0 1] 0) (𝓝 0) := by
        simpa using ((continuous_mul_log.abs.const_mul 12).tendsto 0).mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.mono self_mem_nhdsWithin fun x hx ↦ ?_)
      dsimp [H]; rw [abs_mul, abs_mul, abs_of_nonneg hx.1]
      exact (mul_le_mul_of_nonneg_left (abs_log_cubic_quad_le hx.1 hx.2)
        (abs_nonneg _)).trans_eq (by ring)
    · exact (ContinuousAt.mul (continuousAt_log hu0.ne')
        ((by fun_prop : Continuous fun t : ℝ ↦ 3 * t ^ 2 - 3 * t + 1).continuousAt.log
          (hq_pos u).ne')).continuousWithinAt
  have hint_b := hint_b_on 0 1 le_rfl zero_le_one le_rfl
  have hibp : (∫ u in (0 : ℝ)..1, (6 * u - 3) * log u / (3 * u ^ 2 - 3 * u + 1)) =
      -∫ u in (0 : ℝ)..1, log (3 * u ^ 2 - 3 * u + 1) / u := by
    have hd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt H
        ((6 * u - 3) * log u / (3 * u ^ 2 - 3 * u + 1) + log (3 * u ^ 2 - 3 * u + 1) / u) u :=
      fun u hu ↦ by
        have hdq : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - 3 * t + 1) (6 * u - 3) u :=
          ((((hasDerivAt_pow 2 u).const_mul 3).sub
            ((hasDerivAt_id' u).const_mul 3)).add_const 1).congr_deriv (by ring)
        exact ((hasDerivAt_log hu.1.ne').mul (hdq.log (hq_pos u).ne')).congr_deriv
          (by field_simp [hu.1.ne', (hq_pos u).ne']; ring)
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hH_cont hd
      (hint_a.add hint_b)
    rw [intervalIntegral.integral_add hint_a hint_b, show H 1 = 0 by simp [H],
      show H 0 = 0 by simp [H], sub_self] at heq; linarith
  have hsymm : (∫ u in (0 : ℝ)..1, log (3 * u ^ 2 - 3 * u + 1) / u) =
      ∫ u in Ioo (0 : ℝ) (1 / 2), log (3 * u ^ 2 - 3 * u + 1) / (u * (1 - u)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_b_on 0 (1 / 2) le_rfl (by norm_num) (by norm_num))
      (hint_b_on (1 / 2) 1 (by norm_num) (by norm_num) le_rfl)]
    have hrefl : (∫ u in (1 / 2 : ℝ)..1, log (3 * u ^ 2 - 3 * u + 1) / u) =
        ∫ u in (0 : ℝ)..(1 / 2), log (3 * u ^ 2 - 3 * u + 1) / (1 - u) := by
      have hc := intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ log (3 * t ^ 2 - 3 * t + 1) / t) 1 (a := (0 : ℝ)) (b := 1 / 2)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, sub_zero] at hc
      exact hc.symm.trans (intervalIntegral.integral_congr fun u _ ↦ by congr 2; ring)
    have hint_r : IntervalIntegrable
        (fun u : ℝ ↦ log (3 * u ^ 2 - 3 * u + 1) / (1 - u)) volume 0 (1 / 2) :=
      (ContinuousOn.div (ContinuousOn.log (by fun_prop) fun u _ ↦ (hq_pos u).ne') (by fun_prop)
        fun u hu ↦ by rw [Set.uIcc_of_le (by norm_num)] at hu; linarith [hu.2]).intervalIntegrable
    rw [hrefl, ← intervalIntegral.integral_add
        (hint_b_on 0 (1 / 2) le_rfl (by norm_num) (by norm_num)) hint_r,
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      field_simp [hu.1.ne', show 1 - u ≠ 0 by linarith [hu.2]]; ring
  have hd_w : ∀ w ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s / (1 + s)) (1 / (1 + w) ^ 2) w :=
    fun w hw ↦ ((hasDerivAt_id' w).div ((hasDerivAt_id' w).const_add 1)
      (by linarith [hw.1])).congr_deriv (by ring)
  obtain ⟨hchart, hinj_w⟩ := image_Ioo_and_injOn_of_hasDerivAt_pos (fun s ↦ s / (1 + s))
    zero_lt_one (ContinuousOn.div continuousOn_id (by fun_prop) fun w hw ↦ by linarith [hw.1])
    hd_w fun w hw ↦ by have := hw.1; positivity
  norm_num at hchart
  obtain ⟨hint_w1, hw1_val⟩ := integrableOn_and_integral_log_one_add_div
  have hd3 : ∀ w ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * w ^ 2) w :=
    fun w _ ↦ by simpa using hasDerivAt_pow 3 w
  obtain ⟨hc3, hi3⟩ := image_Ioo_and_injOn_of_hasDerivAt_pos (fun s ↦ s ^ 3) zero_lt_one
    (by fun_prop) hd3 fun w hw ↦ by have := hw.1; positivity
  norm_num at hc3
  have hp3_eq : EqOn (fun w : ℝ ↦ |3 * w ^ 2| • (log (1 + w ^ 3) / w ^ 3))
      (fun w : ℝ ↦ 3 * (log (1 + w ^ 3) / w)) (Ioo 0 1) := fun w hw ↦ by
    dsimp only; have hw0 := hw.1
    rw [smul_eq_mul, abs_of_pos (by positivity)]; field_simp [hw0.ne']
  have hint_3w3 : IntegrableOn (fun w : ℝ ↦ 3 * (log (1 + w ^ 3) / w)) (Ioo 0 1) :=
    ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun w hw ↦ (hd3 w hw).hasDerivWithinAt) hi3
      (g := fun y : ℝ ↦ log (1 + y) / y)).mp (hc3.symm ▸ hint_w1)).congr_fun
      hp3_eq measurableSet_Ioo
  have hval_3w3 : (∫ w in Ioo (0 : ℝ) 1, 3 * (log (1 + w ^ 3) / w)) = π ^ 2 / 12 := by
    have hp := hw1_val
    conv_lhs at hp => rw [← hc3]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun w hw ↦ (hd3 w hw).hasDerivWithinAt) hi3,
      setIntegral_congr_fun measurableSet_Ioo hp3_eq] at hp
    exact hp
  have hpull_w : (∫ u in Ioo (0 : ℝ) (1 / 2), log (3 * u ^ 2 - 3 * u + 1) / (u * (1 - u))) =
      1 / 3 * (∫ w in Ioo (0 : ℝ) 1, 3 * (log (1 + w ^ 3) / w)) -
        3 * ∫ w in Ioo (0 : ℝ) 1, log (1 + w) / w := by
    rw [← hchart, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun w hw ↦ (hd_w w hw).hasDerivWithinAt) hinj_w, ← integral_const_mul,
      ← integral_const_mul, ← integral_sub (hint_3w3.const_mul _) (hint_w1.const_mul 3)]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    have hw1 : 0 < 1 + w := by linarith [hw.1]
    have hw3_pos : 0 < 1 + w ^ 3 := by linarith [pow_pos hw.1 3]
    rw [smul_eq_mul, abs_of_pos (by positivity),
      show 3 * (w / (1 + w)) ^ 2 - 3 * (w / (1 + w)) + 1 = (1 + w ^ 3) / (1 + w) ^ 3 by
        field_simp [hw1.ne']; ring,
      show w / (1 + w) * (1 - w / (1 + w)) = w / (1 + w) ^ 2 by field_simp [hw1.ne']; ring,
      log_div hw3_pos.ne' (pow_pos hw1 3).ne', log_pow]
    field_simp [hw.1.ne', hw1.ne']; ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hibp,
    hsymm, hpull_w, hval_3w3, hw1_val]; ring

private lemma integral_example15_part2 :
    IntegrableOn (fun u : ℝ ↦ log u / (3 * u ^ 2 - 3 * u + 1)) (Ioo 0 1) ∧
      -3 / 2 * (∫ u in Ioo (0 : ℝ) 1, log u / (3 * u ^ 2 - 3 * u + 1)) =
        √3 * (multipleClausen [2] (2 * π / 3) + π * log 3 / 3) := by
  have hcont2 : ContinuousOn (fun u : ℝ ↦ (3 * u ^ 2 - 3 * u + 1)⁻¹) (uIcc 0 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun u _ ↦ by nlinarith [sq_nonneg (u - 1 / 2)]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (((intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).mul_continuousOn
      hcont2).congr fun _ _ ↦ div_eq_mul_inv _ _), ?_⟩
  let g : ℝ → ℝ := fun w ↦ sin (w / 2) / (√3 * sin ((w + π / 3) / 2))
  have hsin_shift_pos : ∀ w ∈ Icc (0 : ℝ) (4 * π / 3), 0 < sin ((w + π / 3) / 2) := fun w hw ↦
    sin_pos_of_pos_of_lt_pi (by linarith [hw.1, pi_pos]) (by linarith [hw.2, pi_pos])
  have hg_deriv : ∀ w ∈ Ioo (0 : ℝ) (4 * π / 3),
      HasDerivAt g (1 / (4 * √3 * sin ((w + π / 3) / 2) ^ 2)) w := fun w hw ↦ by
    have hsp := hsin_shift_pos w ⟨hw.1.le, hw.2.le⟩
    have hd1 : HasDerivAt (fun t : ℝ ↦ sin (t / 2)) (1 / 2 * cos (w / 2)) w :=
      (((hasDerivAt_id' w).div_const 2).sin).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ √3 * sin ((t + π / 3) / 2))
        (√3 / 2 * cos ((w + π / 3) / 2)) w :=
      (((((hasDerivAt_id' w).add_const (π / 3)).div_const 2).sin).const_mul √3).congr_deriv
        (by ring)
    refine (hd1.div hd2 (by positivity)).congr_deriv ?_
    set α : ℝ := w / 2; set β : ℝ := (w + π / 3) / 2
    have hdiff : cos α * sin β - sin α * cos β = 1 / 2 := by
      have hs := sin_sub β α
      rw [show β - α = π / 6 by dsimp [α, β]; ring, sin_pi_div_six] at hs; linarith
    have hnum : 1 / 2 * cos α * (√3 * sin β) - sin α * (√3 / 2 * cos β) = √3 / 4 := by
      linear_combination (√3 / 2) * hdiff
    rw [hnum, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    field_simp [hsp.ne', (sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    exact sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  obtain ⟨himg, hinj⟩ := image_Ioo_and_injOn_of_hasDerivAt_pos g (by positivity)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw ↦
      (mul_pos (by positivity) (hsin_shift_pos w hw)).ne') hg_deriv
    fun w hw ↦ by have := hsin_shift_pos w ⟨hw.1.le, hw.2.le⟩; positivity
  rw [show g 0 = 0 by simp [g], show g (4 * π / 3) = 1 by
    dsimp [g]; rw [show 4 * π / 3 / 2 = π - π / 3 by ring,
      show (4 * π / 3 + π / 3) / 2 = π - π / 6 by ring, sin_pi_sub, sin_pi_sub,
      sin_pi_div_three, sin_pi_div_six]; field_simp] at himg
  have hpull : (∫ u in Ioo (0 : ℝ) 1, log u / (3 * u ^ 2 - 3 * u + 1)) = 1 / √3 *
      ∫ w in (0 : ℝ)..(4 * π / 3),
        (log |2 * sin (w / 2)| - 1 / 2 * log 3 - log |2 * sin ((w + π / 3) / 2)|) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun w hw ↦ (hg_deriv w hw).hasDerivWithinAt) hinj,
      intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    have hsp := hsin_shift_pos w ⟨hw.1.le, hw.2.le⟩
    have hsw : 0 < sin (w / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hw.1])
      (by linarith [hw.2, pi_pos])
    have hg_def : g w = sin (w / 2) / (√3 * sin ((w + π / 3) / 2)) := rfl
    set α : ℝ := w / 2; set β : ℝ := (w + π / 3) / 2
    have hquad : 3 * g w ^ 2 - 3 * g w + 1 = 1 / (4 * sin β ^ 2) := by
      have hnum : 4 * (sin α ^ 2 - √3 * sin α * sin β + sin β ^ 2) = 1 := by
        rw [show β = α + π / 6 by dsimp [α, β]; ring, sin_add, cos_pi_div_six, sin_pi_div_six]
        ring_nf; rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        linear_combination sin_sq_add_cos_sq α
      rw [hg_def]; field_simp [hsp.ne', (sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
      rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; linear_combination 3 * hnum
    have hlog_g : log (g w) = log |2 * sin α| - 1 / 2 * log 3 - log |2 * sin β| := by
      set u₁ : ℝ := 2 * sin α; set u₂ : ℝ := 2 * sin β
      have hu₁ : 0 < u₁ := by dsimp [u₁]; positivity
      have hu₂ : 0 < u₂ := by dsimp [u₂]; positivity
      rw [hg_def, show sin α / (√3 * sin β) = u₁ / (√3 * u₂) by dsimp [u₁, u₂]; ring,
        abs_of_pos hu₁, abs_of_pos hu₂, log_div hu₁.ne' (by positivity),
        log_mul (by positivity) hu₂.ne', Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 1 / (4 * √3 * sin β ^ 2)), hquad, hlog_g]
    field_simp [hsp.ne', (sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  have hint_ls : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ log |2 * sin (t / 2)|) volume a b :=
    fun a b ↦ (intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 a b).congr
      fun _ _ ↦ by simp
  have hint_sh : IntervalIntegrable (fun w : ℝ ↦ log |2 * sin ((w + π / 3) / 2)|)
      volume 0 (4 * π / 3) := by
    have h := (hint_ls (π / 3) (5 * π / 3)).comp_add_right (π / 3)
    rwa [sub_self, show 5 * π / 3 - π / 3 = 4 * π / 3 by ring] at h
  have hls_eq : ∀ σ : ℝ, (∫ t in (0 : ℝ)..σ, log |2 * sin (t / 2)|) = -multipleClausen [2] σ :=
    fun σ ↦ by
      have h := multipleClausen_two_eq_logSineBasic σ
      rw [logSineBasic_def, logSine_def] at h
      simp only [pow_zero, one_mul, Nat.reduceSub, pow_one] at h; linarith
  have h1 : (∫ w in (0 : ℝ)..(4 * π / 3), log |2 * sin (w / 2)|) =
      multipleClausen [2] (2 * π / 3) := by
    rw [hls_eq, show (4 * π / 3 : ℝ) = -(2 * π / 3) + 2 * π by ring, multipleClausen_add_two_pi,
      multipleClausen_neg]; simp
  have h2 : (∫ _ in (0 : ℝ)..(4 * π / 3), (1 / 2 * log 3 : ℝ)) = 2 * π * log 3 / 3 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have h3 : (∫ w in (0 : ℝ)..(4 * π / 3), log |2 * sin ((w + π / 3) / 2)|) =
      3 * multipleClausen [2] (2 * π / 3) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hint_ls 0 (π / 3))
      (hint_ls (π / 3) (5 * π / 3))
    rw [hls_eq (π / 3), hls_eq (5 * π / 3),
      show multipleClausen [2] (5 * π / 3) = -multipleClausen [2] (π / 3) by
        rw [show (5 * π / 3 : ℝ) = -(π / 3) + 2 * π by ring, multipleClausen_add_two_pi,
          multipleClausen_neg]; simp] at hadj
    rw [intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ log |2 * sin (t / 2)|) (π / 3),
      show (0 : ℝ) + π / 3 = π / 3 by ring, show 4 * π / 3 + π / 3 = 5 * π / 3 by ring]
    linarith [multipleClausen_two_pi_div_three]
  rw [hpull, intervalIntegral.integral_sub (hint_ls 0 (4 * π / 3) |>.sub intervalIntegrable_const)
      hint_sh, intervalIntegral.integral_sub (hint_ls 0 (4 * π / 3)) intervalIntegrable_const,
    h1, h2, h3]
  field_simp [(sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring

/-- Closed-form `HasSum` evaluation of the `3 ^ (p + 1)` inverse central-binomial harmonic
difference series in terms of `multipleClausen [2] (2 * π / 3)` and `log 3`. -/
theorem hasSum_three_pow_succ_mul_harmonic_two_mul_sub_div_centralBinom :
    HasSum (fun p : ℕ ↦ (3 : ℝ) ^ (p + 1) * ((harmonic (2 * (p + 1)) : ℝ) -
      (harmonic (p + 1) : ℝ)) / (((p + 1 : ℕ) : ℝ) * ((2 * (p + 1)).choose (p + 1) : ℝ)))
      (√3 * (multipleClausen [2] (2 * π / 3) + π * log 3 / 3) - π ^ 2 / 9) := by
  obtain ⟨hint1, hval1⟩ := integral_example15_part1
  obtain ⟨hint2, hval2⟩ := integral_example15_part2
  have hsplit : (∫ u in Ioo (0 : ℝ) 1, -3 * u * log u / (3 * u ^ 2 - 3 * u + 1)) =
      -1 / 2 * (∫ u in Ioo (0 : ℝ) 1, (6 * u - 3) * log u / (3 * u ^ 2 - 3 * u + 1)) +
        -3 / 2 * ∫ u in Ioo (0 : ℝ) 1, log u / (3 * u ^ 2 - 3 * u + 1) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint1.const_mul _) (hint2.const_mul _)]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  have htsum : (∑' p : ℕ, (3 : ℝ) ^ (p + 1) * ((harmonic (2 * (p + 1)) : ℝ) -
      (harmonic (p + 1) : ℝ)) / (((p + 1 : ℕ) : ℝ) * ((2 * (p + 1)).choose (p + 1) : ℝ))) =
      √3 * (multipleClausen [2] (2 * π / 3) + π * log 3 / 3) - π ^ 2 / 9 := by
    rw [tsum_example15_eq_integral, hsplit, hval1, hval2]; ring
  exact htsum ▸ summable_three_pow_succ_mul_harmonic_two_mul_sub_div_centralBinom.hasSum

/-- Closed-form `tsum` evaluation of the `3 ^ (p + 1)` inverse central-binomial harmonic
difference series. -/
theorem tsum_three_pow_succ_mul_harmonic_two_mul_sub_div_centralBinom :
    (∑' p : ℕ, (3 : ℝ) ^ (p + 1) * ((harmonic (2 * (p + 1)) : ℝ) - (harmonic (p + 1) : ℝ)) /
      (((p + 1 : ℕ) : ℝ) * ((2 * (p + 1)).choose (p + 1) : ℝ))) =
      √3 * (multipleClausen [2] (2 * π / 3) + π * log 3 / 3) - π ^ 2 / 9 :=
  hasSum_three_pow_succ_mul_harmonic_two_mul_sub_div_centralBinom.tsum_eq

/-- Interval integrability of `(x + 1) * log (x + 1) / (x ^ 3 + 1)` on `[0, 1]`. -/
theorem intervalIntegrable_add_one_mul_log_add_one_div_cube_add_one :
    IntervalIntegrable (fun x : ℝ ↦ (x + 1) * log (x + 1) / (x ^ 3 + 1))
      MeasureTheory.volume 0 1 :=
  (intervalIntegrable_rpow_three_mul_log_div_rpow_three_mul_add_one (q := 1)
    (by norm_num)).congr fun x _ ↦ by
    rw [show 3 * (1 : ℝ) - 2 = 1 by ring, rpow_one,
      show 3 * (1 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast]

/-- Closed-form evaluation of `∫ x in 0..1, (x + 1) * log (x + 1) / (x ^ 3 + 1)` in terms of
`polygamma 1` and `multipleClausen [2] (2 * π / 3)`. -/
theorem integral_unit_add_one_mul_log_add_one_div_cube_add_one :
    (∫ x in (0 : ℝ)..1, (x + 1) * log (x + 1) / (x ^ 3 + 1)) =
      1 / 36 * (polygamma 1 (5 / 6) - polygamma 1 (1 / 3)) +
        √3 / 3 * (multipleClausen [2] (2 * π / 3) + π * log 3 / 3) - π ^ 2 / 27 := by
  have h28 := integral_unit_rpow_three_mul_log_div_rpow_three_mul_add_one (q := 1) (by norm_num)
  have hlhs : (∫ x in (0 : ℝ)..1,
      (x ^ (3 * (1 : ℝ) - 2) + 1) * log (x ^ (1 : ℝ) + 1) / (x ^ (3 * (1 : ℝ)) + 1)) =
      ∫ x in (0 : ℝ)..1, (x + 1) * log (x + 1) / (x ^ 3 + 1) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [show 3 * (1 : ℝ) - 2 = 1 by ring, rpow_one,
        show 3 * (1 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast]
  rw [hlhs, show (6 * (1 : ℝ) - 1) / (6 * 1) = 5 / 6 by norm_num,
    show (3 * (1 : ℝ) - 1) / (6 * 1) = 1 / 3 by norm_num,
    tsum_congr batir_three_digamma_one_term, tsum_mul_left,
    tsum_three_pow_succ_mul_harmonic_two_mul_sub_div_centralBinom] at h28
  linarith

end Papers.arxiv_2302_06640
