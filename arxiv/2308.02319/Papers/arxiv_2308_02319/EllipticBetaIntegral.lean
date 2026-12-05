module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Bridges, Kathrin Bringmann, Johann
   Franke, "On the number of irreducible representations of $\mathfrak{su}(3)$",
   arXiv:2308.02319, https://arxiv.org/abs/2308.02319, DOI:
   https://doi.org/10.4064/aa230813-9-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Jacobian.OneDim

/-!
# Elliptic Tail Integral Expansion and Exact Beta-Gamma Evaluation

This module formalizes the tail integral
$$F(y) = \int_y^{1/2} \frac{2t^{5/2} - t^{-1/2}}{\sqrt{1 + t^3}} \, dt$$
from Section 2 of Bridges–Bringmann–Franke (`arXiv:2308.02319`), together with:
1. Its integrability on $[0, 1/2]$ (`intervalIntegrable_ellipticIntegrand`) and quantitative
   near-zero expansion $|F(y) - F(0) - 2\sqrt{y}| \le \frac{5}{7} y^{7/2}$ for $0 \le y \le 1/2$
   (`abs_ellipticTailIntegral_sub_le`).
2. A direct, unconditional proof under standard Lean axioms (`propext`, `Classical.choice`,
   `Quot.sound`) of the exact evaluation stated in the paper's Remark:
   $$\int_0^{1/2} \frac{2t^{5/2} - t^{-1/2}}{\sqrt{1 + t^3}} \, dt
     = \frac{3}{4} - \frac{2^{2/3}\sqrt{3}\,\Gamma(1/3)^3}{8\pi}.$$

## Main declarations

* `Papers.arxiv_2308_02319.ellipticIntegrand`: integrand
  `(2 * t ^ (5 / 2) - t ^ (-1 / 2)) / √(1 + t ^ 3)`.
* `Papers.arxiv_2308_02319.ellipticTailIntegral`: tail integral `F(y)` on `(y, 1 / 2]`.
* `Papers.arxiv_2308_02319.intervalIntegrable_ellipticIntegrand`: integrability on
  `[0, 1 / 2]`.
* `Papers.arxiv_2308_02319.ellipticTailIntegral_eq_intervalIntegral`: conversion to an
  interval integral.
* `Papers.arxiv_2308_02319.abs_ellipticTailIntegral_sub_le`: quantitative $O(y^{7/2})$ bound.
* `Papers.arxiv_2308_02319.ellipticTailIntegral_zero_eq`,
  `Papers.arxiv_2308_02319.remark_integral_identity`: exact closed-form value at `y = 0`.
-/

public section

namespace Papers.arxiv_2308_02319

open MeasureTheory Set Filter
open scoped Topology

/-- Integrand `(2 * t ^ (5 / 2) - t ^ (-1 / 2)) / √(1 + t ^ 3)` of the tail integral `F(y)`. -/
noncomputable def ellipticIntegrand (t : ℝ) : ℝ :=
  (2 * t ^ ((5 : ℝ) / 2) - t ^ (-(1 : ℝ) / 2)) / Real.sqrt (1 + t ^ 3)

/-- Definitional equation for `ellipticIntegrand`. -/
theorem ellipticIntegrand_def :
    ellipticIntegrand = fun t : ℝ ↦
      (2 * t ^ ((5 : ℝ) / 2) - t ^ (-(1 : ℝ) / 2)) / Real.sqrt (1 + t ^ 3) := by rfl

/-- Evaluation of `ellipticIntegrand`. -/
@[simp]
theorem ellipticIntegrand_apply (t : ℝ) :
    ellipticIntegrand t =
      (2 * t ^ ((5 : ℝ) / 2) - t ^ (-(1 : ℝ) / 2)) / Real.sqrt (1 + t ^ 3) := by rfl

/-- Tail integral `F(y) = ∫ t in Set.Ioc y (1 / 2), ellipticIntegrand t`. -/
noncomputable def ellipticTailIntegral (y : ℝ) : ℝ :=
  ∫ t in Set.Ioc y (1 / 2), ellipticIntegrand t

/-- Definitional equation for `ellipticTailIntegral`. -/
theorem ellipticTailIntegral_def :
    ellipticTailIntegral = fun y : ℝ ↦ ∫ t in Set.Ioc y (1 / 2), ellipticIntegrand t := by rfl

/-- Evaluation of `ellipticTailIntegral`. -/
theorem ellipticTailIntegral_apply (y : ℝ) :
    ellipticTailIntegral y = ∫ t in Set.Ioc y (1 / 2), ellipticIntegrand t := by rfl

/-! ### Integrability and asymptotic expansion near `y = 0⁺` -/

private lemma one_le_sqrt_one_add_cube {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ Real.sqrt (1 + t ^ 3) := by
  have h1 : 1 ≤ 1 + t ^ 3 := le_add_of_nonneg_right (pow_nonneg ht 3)
  simpa using Real.sqrt_le_sqrt h1

private lemma continuousOn_inv_sqrt_one_add_cube :
    ContinuousOn (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 3))⁻¹) (Set.Ici 0) := by
  refine ContinuousOn.inv₀
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 3))).continuousOn
    fun t ht ↦ ?_
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_sqrt_one_add_cube ht))

private lemma continuousOn_inv_sqrt_cube_add_one :
    ContinuousOn (fun r : ℝ ↦ (Real.sqrt (r ^ 3 + 1))⁻¹) (Set.Ici 0) := by
  refine ContinuousOn.inv₀
    (Real.continuous_sqrt.comp ((continuous_pow 3).add continuous_const)).continuousOn
    fun r hr ↦ ?_
  have h1 : 1 ≤ r ^ 3 + 1 := le_add_of_nonneg_left (pow_nonneg hr 3)
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one (by simpa using Real.sqrt_le_sqrt h1))

private lemma intervalIntegrable_rpow_div_sqrt {p a b : ℝ} (hp : -1 < p) (ha : 0 ≤ a)
    (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ p / Real.sqrt (1 + t ^ 3)) volume a b := by
  have hr : IntervalIntegrable (fun t : ℝ ↦ t ^ p) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hc : ContinuousOn (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 3))⁻¹) (Set.uIcc a b) := by
    refine continuousOn_inv_sqrt_one_add_cube.mono ?_
    rw [Set.uIcc_of_le hab]
    exact fun t ht ↦ ha.trans ht.1
  simpa only [div_eq_mul_inv] using hr.mul_continuousOn hc

/-- The integrand `ellipticIntegrand` is interval-integrable on `[0, 1 / 2]`. -/
theorem intervalIntegrable_ellipticIntegrand :
    IntervalIntegrable ellipticIntegrand volume 0 (1 / 2) := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ ((5 : ℝ) / 2) / Real.sqrt (1 + t ^ 3))
      volume 0 (1 / 2) :=
    intervalIntegrable_rpow_div_sqrt (by norm_num) le_rfl (by norm_num)
  have h2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2) / Real.sqrt (1 + t ^ 3))
      volume 0 (1 / 2) :=
    intervalIntegrable_rpow_div_sqrt (by norm_num) le_rfl (by norm_num)
  have h3 := (h1.const_mul 2).sub h2
  refine IntervalIntegrable.congr_ae h3 (ae_of_all _ fun t ↦ ?_)
  rw [ellipticIntegrand_apply]
  ring

/-- For `y ≤ 1 / 2`, `ellipticTailIntegral y` coincides with the interval integral over
`y..(1 / 2)`. -/
theorem ellipticTailIntegral_eq_intervalIntegral {y : ℝ} (hy : y ≤ 1 / 2) :
    ellipticTailIntegral y = ∫ t in y..(1 / 2), ellipticIntegrand t := by
  rw [ellipticTailIntegral_apply, intervalIntegral.integral_of_le hy]

private lemma integrableOn_ellipticIntegrand_Ioc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1 / 2) :
    IntegrableOn ellipticIntegrand (Set.Ioc a b) := by
  have hint : IntegrableOn ellipticIntegrand (Set.Ioc 0 (1 / 2)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
      intervalIntegrable_ellipticIntegrand
  exact hint.mono_set (Set.Ioc_subset_Ioc ha hb)

private lemma ellipticIntegrand_add_rpow_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ellipticIntegrand t + t ^ (-(1 : ℝ) / 2) ∧
      ellipticIntegrand t + t ^ (-(1 : ℝ) / 2) ≤ (5 / 2 : ℝ) * t ^ ((5 : ℝ) / 2) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [ellipticIntegrand_apply, Real.zero_rpow (by norm_num : ((5 : ℝ) / 2) ≠ 0),
      Real.zero_rpow (by norm_num : (-(1 : ℝ) / 2) ≠ 0)]
  · set s : ℝ := Real.sqrt (1 + t ^ 3)
    have hs_ge : 1 ≤ s := one_le_sqrt_one_add_cube ht
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge
    have hs_sq : s ^ 2 = 1 + t ^ 3 := Real.sq_sqrt (by positivity)
    have hpow52 : 0 ≤ t ^ ((5 : ℝ) / 2) := Real.rpow_nonneg ht _
    have hpow_neg : 0 ≤ t ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg ht _
    have hpow_eq : t ^ (-(1 : ℝ) / 2) * t ^ 3 = t ^ ((5 : ℝ) / 2) := by
      have h3 : t ^ 3 = t ^ (3 : ℝ) := (Real.rpow_natCast t 3).symm
      rw [h3, ← Real.rpow_add ht_pos]
      norm_num
    have hsplit : ellipticIntegrand t + t ^ (-(1 : ℝ) / 2) =
        2 * t ^ ((5 : ℝ) / 2) / s + t ^ (-(1 : ℝ) / 2) * (1 - 1 / s) := by
      rw [ellipticIntegrand_apply]
      change (2 * t ^ ((5 : ℝ) / 2) - t ^ (-(1 : ℝ) / 2)) / s + t ^ (-(1 : ℝ) / 2) =
        2 * t ^ ((5 : ℝ) / 2) / s + t ^ (-(1 : ℝ) / 2) * (1 - 1 / s)
      field_simp [hs_pos.ne']
      ring
    have h1_sub : 1 - 1 / s = t ^ 3 / (s * (s + 1)) := by
      have hne : s * (s + 1) ≠ 0 := by positivity
      field_simp [hs_pos.ne', hne]
      linarith [hs_sq]
    have h1_sub_nn : 0 ≤ 1 - 1 / s := by rw [h1_sub]; positivity
    have h1_sub_le : 1 - 1 / s ≤ t ^ 3 / 2 := by
      rw [h1_sub]
      have hden : 2 ≤ s * (s + 1) := by nlinarith
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hterm1_nn : 0 ≤ 2 * t ^ ((5 : ℝ) / 2) / s := by positivity
    have hterm1_le : 2 * t ^ ((5 : ℝ) / 2) / s ≤ 2 * t ^ ((5 : ℝ) / 2) :=
      div_le_self (by positivity) hs_ge
    have hterm2_nn : 0 ≤ t ^ (-(1 : ℝ) / 2) * (1 - 1 / s) := mul_nonneg hpow_neg h1_sub_nn
    have hterm2_le : t ^ (-(1 : ℝ) / 2) * (1 - 1 / s) ≤ (1 / 2 : ℝ) * t ^ ((5 : ℝ) / 2) := by
      calc
        t ^ (-(1 : ℝ) / 2) * (1 - 1 / s)
            ≤ t ^ (-(1 : ℝ) / 2) * (t ^ 3 / 2) := mul_le_mul_of_nonneg_left h1_sub_le hpow_neg
        _ = (1 / 2 : ℝ) * (t ^ (-(1 : ℝ) / 2) * t ^ 3) := by ring
        _ = (1 / 2 : ℝ) * t ^ ((5 : ℝ) / 2) := by rw [hpow_eq]
    rw [hsplit]
    constructor <;> linarith

/-- Quantitative near-zero expansion of `ellipticTailIntegral`: for `0 ≤ y ≤ 1 / 2`,
`|F(y) - F(0) - 2 * √y| ≤ (5 / 7) * y ^ (7 / 2)`. -/
theorem abs_ellipticTailIntegral_sub_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    |ellipticTailIntegral y - ellipticTailIntegral 0 - 2 * Real.sqrt y| ≤
      (5 / 7) * y ^ ((7 : ℝ) / 2) := by
  have hIoc0y : IntegrableOn ellipticIntegrand (Set.Ioc 0 y) :=
    integrableOn_ellipticIntegrand_Ioc le_rfl hy1
  have hIocy : IntegrableOn ellipticIntegrand (Set.Ioc y (1 / 2)) :=
    integrableOn_ellipticIntegrand_Ioc hy0 le_rfl
  have hunion : ellipticTailIntegral 0 =
      (∫ t in Set.Ioc 0 y, ellipticIntegrand t) + ellipticTailIntegral y := by
    rw [ellipticTailIntegral_apply, ellipticTailIntegral_apply,
      ← Set.Ioc_union_Ioc_eq_Ioc hy0 hy1]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hIoc0y hIocy
  have hdiff : ellipticTailIntegral y - ellipticTailIntegral 0 =
      -∫ t in (0 : ℝ)..y, ellipticIntegrand t := by
    rw [intervalIntegral.integral_of_le hy0]
    linarith
  have hsqrt_int : ∫ t in (0 : ℝ)..y, t ^ (-(1 : ℝ) / 2) = 2 * Real.sqrt y := by
    rw [integral_rpow (Or.inl (by norm_num))]
    have hexp : -(1 : ℝ) / 2 + 1 = 1 / 2 := by norm_num
    rw [hexp, Real.zero_rpow (by norm_num), sub_zero, Real.sqrt_eq_rpow]
    ring
  have hf_int : IntervalIntegrable ellipticIntegrand volume 0 y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy0).mpr hIoc0y
  have hr_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2)) volume 0 y :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hg_int : IntervalIntegrable (fun t : ℝ ↦ ellipticIntegrand t + t ^ (-(1 : ℝ) / 2))
      volume 0 y :=
    hf_int.add hr_int
  have hmaj_int : IntervalIntegrable (fun t : ℝ ↦ (5 / 2 : ℝ) * t ^ ((5 : ℝ) / 2))
      volume 0 y :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hcomb : ellipticTailIntegral y - ellipticTailIntegral 0 - 2 * Real.sqrt y =
      -∫ t in (0 : ℝ)..y, (ellipticIntegrand t + t ^ (-(1 : ℝ) / 2)) := by
    rw [hdiff, ← hsqrt_int, intervalIntegral.integral_add hf_int hr_int]
    ring
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..y, (ellipticIntegrand t + t ^ (-(1 : ℝ) / 2)) :=
    intervalIntegral.integral_nonneg hy0 fun t ht ↦
      (ellipticIntegrand_add_rpow_bounds ht.1).1
  have hupper : ∫ t in (0 : ℝ)..y, (ellipticIntegrand t + t ^ (-(1 : ℝ) / 2)) ≤
      ∫ t in (0 : ℝ)..y, (5 / 2 : ℝ) * t ^ ((5 : ℝ) / 2) :=
    intervalIntegral.integral_mono_on hy0 hg_int hmaj_int fun t ht ↦
      (ellipticIntegrand_add_rpow_bounds ht.1).2
  have hmaj_eval : ∫ t in (0 : ℝ)..y, (5 / 2 : ℝ) * t ^ ((5 : ℝ) / 2) =
      (5 / 7 : ℝ) * y ^ ((7 : ℝ) / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    have hexp : (5 : ℝ) / 2 + 1 = 7 / 2 := by norm_num
    rw [hexp, Real.zero_rpow (by norm_num), sub_zero]
    ring
  rw [hcomb, abs_neg, abs_of_nonneg hnonneg]
  exact hupper.trans_eq hmaj_eval

/-! ### Step 1: Antiderivative identity on `[0, 1 / 2]` -/

private lemma hasDerivAt_antideriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2) * Real.sqrt (1 + x ^ 3))
      (ellipticIntegrand t + (3 / 2 : ℝ) * (t ^ (-(1 : ℝ) / 2) / Real.sqrt (1 + t ^ 3))) t := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2))
      (((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 2 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h1t : 1 + t ^ 3 ≠ 0 := by positivity
  have hd2 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 3))
      ((3 * t ^ 2) / (2 * Real.sqrt (1 + t ^ 3))) t := by
    have hp : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 3) (3 * t ^ 2) t := by
      simpa using (hasDerivAt_pow 3 t).const_add (1 : ℝ)
    exact HasDerivAt.sqrt hp h1t
  have hmul := hd1.mul hd2
  refine hmul.congr_deriv ?_
  set s : ℝ := Real.sqrt (1 + t ^ 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + t ^ 3 := Real.sq_sqrt (by positivity)
  have hexp : (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) := by norm_num
  have hpow12 : t ^ ((1 : ℝ) / 2) * t ^ 2 = t ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
    norm_num
  have hpow_neg : t ^ (-(1 / 2 : ℝ)) * t ^ 3 = t ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_natCast t 3, ← Real.rpow_add ht]
    norm_num
  rw [hexp, ellipticIntegrand_apply, neg_div]
  change 1 / 2 * t ^ (-(1 / 2 : ℝ)) * s + t ^ ((1 : ℝ) / 2) * (3 * t ^ 2 / (2 * s)) =
    (2 * t ^ ((5 : ℝ) / 2) - t ^ (-(1 / 2 : ℝ))) / s +
      (3 / 2 : ℝ) * (t ^ (-(1 / 2 : ℝ)) / s)
  field_simp [hs_pos.ne']
  rw [hs_sq, mul_add, hpow_neg]
  rw [mul_assoc, mul_comm 3 (t ^ 2), ← mul_assoc, hpow12]
  ring

private lemma ellipticTailIntegral_zero_eq_sub :
    ellipticTailIntegral 0 =
      3 / 4 - (3 / 2 : ℝ) *
        ∫ t in Set.Ioc (0 : ℝ) (1 / 2), t ^ (-(1 : ℝ) / 2) / Real.sqrt (1 + t ^ 3) := by
  let h : ℝ → ℝ := fun x ↦ x ^ ((1 : ℝ) / 2) * Real.sqrt (1 + x ^ 3)
  have hcont : ContinuousOn h (Set.Icc 0 (1 / 2)) :=
    ((Real.continuous_rpow_const (by norm_num)).continuousOn).mul
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 3))).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt h
        (ellipticIntegrand t + (3 / 2 : ℝ) * (t ^ (-(1 : ℝ) / 2) / Real.sqrt (1 + t ^ 3))) t :=
    fun t ht ↦ hasDerivAt_antideriv ht.1
  have hr_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2) / Real.sqrt (1 + t ^ 3))
      volume 0 (1 / 2) :=
    intervalIntegrable_rpow_div_sqrt (by norm_num) le_rfl (by norm_num)
  have hsum_int := intervalIntegrable_ellipticIntegrand.add (hr_int.const_mul (3 / 2 : ℝ))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont hderiv hsum_int
  have h0 : h 0 = 0 := by simp [h]
  have hhalf : h (1 / 2) = 3 / 4 := by
    dsimp [h]
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
    rw [show (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) ^ 3) = (3 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h0, hhalf, sub_zero, intervalIntegral.integral_add intervalIntegrable_ellipticIntegrand
    (hr_int.const_mul (3 / 2 : ℝ)), intervalIntegral.integral_const_mul] at hftc
  rw [ellipticTailIntegral_eq_intervalIntegral (by norm_num),
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

/-! ### Step 2: Inversion `t = 1 / r` -/

private lemma integral_Ioc_inv_sqrt_eq_Ioi_two :
    ∫ t in Set.Ioc (0 : ℝ) (1 / 2), t ^ (-(1 : ℝ) / 2) / Real.sqrt (1 + t ^ 3) =
      ∫ r in Set.Ioi (2 : ℝ), (Real.sqrt (r ^ 3 + 1))⁻¹ := by
  rw [integral_Ioc_eq_integral_Ioo]
  have himg : (fun r : ℝ ↦ r⁻¹) '' Set.Ioi (2 : ℝ) = Set.Ioo (0 : ℝ) (1 / 2) := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨inv_pos.mpr (by linarith), inv_lt_of_inv_lt₀ (by norm_num) (by linarith)⟩
    · rintro ⟨ht0, ht1⟩
      exact ⟨t⁻¹, lt_inv_of_lt_inv₀ ht0 (by linarith), inv_inv t⟩
  have hderiv : ∀ r ∈ Set.Ioi (2 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(r ^ 2)⁻¹) (Set.Ioi 2) r := by
    intro r hr
    have hr2 : 2 < r := hr
    exact (hasDerivAt_inv (by linarith : r ≠ 0)).hasDerivWithinAt
  have hne : ∀ r ∈ Set.Ioi (2 : ℝ), -(r ^ 2)⁻¹ ≠ 0 := by
    intro r hr
    have hr2 : 2 < r := hr
    have hr0 : r ≠ 0 := by linarith
    simp [hr0]
  have hcv := integral_image_eq_integral_abs_deriv_smul_of_ne_zero (convex_Ioi (2 : ℝ))
    hderiv hne (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 2) / Real.sqrt (1 + t ^ 3))
  rw [himg] at hcv
  rw [hcv]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr2 : 2 < r := hr
  have hr_pos : 0 < r := by linarith
  have habs : |-(r ^ 2)⁻¹| = (r ^ 2)⁻¹ := by
    rw [abs_neg, abs_of_pos (by positivity)]
  have hrpow : (r⁻¹) ^ (-(1 : ℝ) / 2) = Real.sqrt r := by
    rw [← Real.rpow_neg_one, ← Real.rpow_mul hr_pos.le]
    norm_num
    exact (Real.sqrt_eq_rpow r).symm
  have hcube : 1 + (r⁻¹) ^ 3 = (r ^ 3 + 1) / r ^ 3 := by field_simp [hr_pos.ne']
  have hsqrt_cube : Real.sqrt (1 + (r⁻¹) ^ 3) = Real.sqrt (r ^ 3 + 1) / (r * Real.sqrt r) := by
    rw [hcube, Real.sqrt_div (by positivity)]
    have hsq3 : Real.sqrt (r ^ 3) = r * Real.sqrt r := by
      rw [show r ^ 3 = r ^ 2 * r by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hr_pos.le]
    rw [hsq3]
  rw [smul_eq_mul, habs, hrpow, hsqrt_cube]
  have hsr : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr_pos)
  have hdenom : Real.sqrt (r ^ 3 + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp [hr_pos.ne', hsr, hdenom]
  exact Real.sq_sqrt hr_pos.le

/-! ### Step 3: Elliptic curve involution `φ(r) = 2 * (1 + √(r³ + 1)) / r²` -/

private noncomputable def phi (r : ℝ) : ℝ :=
  2 * (1 + Real.sqrt (r ^ 3 + 1)) / r ^ 2

private lemma phi_lt_two_iff_gt_two {r : ℝ} (hr : 0 < r) :
    (2 < phi r ↔ r < 2) ∧ (phi r < 2 ↔ 2 < r) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hsqrt_pos : 0 < Real.sqrt (r ^ 3 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (r ^ 3 + 1) ^ 2 = r ^ 3 + 1 := Real.sq_sqrt (by positivity)
  have hid : (r ^ 3 + 1) - (r ^ 2 - 1) ^ 2 = r ^ 2 * (2 - r) * (r + 1) := by ring
  constructor
  · constructor
    · intro hphi
      have hgt : r ^ 2 - 1 < Real.sqrt (r ^ 3 + 1) := by
        have : 2 * r ^ 2 < 2 * (1 + Real.sqrt (r ^ 3 + 1)) := (lt_div_iff₀ hr2).mp hphi
        linarith
      by_contra hnot
      have hge : 2 ≤ r := le_of_not_gt hnot
      have hle0 : 0 ≤ r ^ 2 - 1 := by nlinarith
      have hsq_lt : (r ^ 2 - 1) ^ 2 < Real.sqrt (r ^ 3 + 1) ^ 2 :=
        sq_lt_sq' (by linarith) hgt
      rw [hsq] at hsq_lt
      have hnonpos : r ^ 2 * (2 - r) * (r + 1) ≤ 0 := by nlinarith
      linarith
    · intro hr_lt
      have hlt : r ^ 2 - 1 < Real.sqrt (r ^ 3 + 1) := by
        rcases le_or_gt (r ^ 2 - 1) 0 with hle | hpos
        · exact lt_of_le_of_lt hle hsqrt_pos
        · have hpos_diff : 0 < r ^ 2 * (2 - r) * (r + 1) := by nlinarith
          have hsq_lt : (r ^ 2 - 1) ^ 2 < Real.sqrt (r ^ 3 + 1) ^ 2 := by rw [hsq]; linarith
          nlinarith
      rw [phi, lt_div_iff₀ hr2]
      linarith
  · constructor
    · intro hphi
      have hlt : Real.sqrt (r ^ 3 + 1) < r ^ 2 - 1 := by
        have : 2 * (1 + Real.sqrt (r ^ 3 + 1)) < 2 * r ^ 2 := (div_lt_iff₀ hr2).mp hphi
        linarith
      have hpos : 0 < r ^ 2 - 1 := lt_trans hsqrt_pos hlt
      have hsq_lt : Real.sqrt (r ^ 3 + 1) ^ 2 < (r ^ 2 - 1) ^ 2 :=
        sq_lt_sq' (by linarith) hlt
      rw [hsq] at hsq_lt
      have hneg : r ^ 2 * (2 - r) * (r + 1) < 0 := by linarith
      nlinarith
    · intro hr_gt
      have hpos : 0 < r ^ 2 - 1 := by nlinarith
      have hneg_diff : r ^ 2 * (2 - r) * (r + 1) < 0 := by nlinarith
      have hsq_lt : Real.sqrt (r ^ 3 + 1) ^ 2 < (r ^ 2 - 1) ^ 2 := by rw [hsq]; linarith
      have hlt : Real.sqrt (r ^ 3 + 1) < r ^ 2 - 1 := by nlinarith
      rw [phi, div_lt_iff₀ hr2]
      linarith

private lemma sqrt_phi_cube_add_one {r : ℝ} (hr : 0 < r) :
    Real.sqrt ((phi r) ^ 3 + 1) =
      (1 + Real.sqrt (r ^ 3 + 1)) * (Real.sqrt (r ^ 3 + 1) + 3) / r ^ 3 := by
  set S : ℝ := Real.sqrt (r ^ 3 + 1)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = r ^ 3 + 1 := Real.sq_sqrt (by positivity)
  have hsq : (phi r) ^ 3 + 1 = ((1 + S) * (S + 3) / r ^ 3) ^ 2 := by
    dsimp [phi]
    change (2 * (1 + S) / r ^ 2) ^ 3 + 1 = ((1 + S) * (S + 3) / r ^ 3) ^ 2
    field_simp [hr.ne']
    rw [show r ^ 6 = (r ^ 3) ^ 2 by ring, show r ^ 3 = S ^ 2 - 1 by linarith]
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

private lemma phi_phi {r : ℝ} (hr : 0 < r) : phi (phi r) = r := by
  set S : ℝ := Real.sqrt (r ^ 3 + 1)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = r ^ 3 + 1 := Real.sq_sqrt (by positivity)
  rw [phi, sqrt_phi_cube_add_one hr]
  change 2 * (1 + (1 + S) * (S + 3) / r ^ 3) / (2 * (1 + S) / r ^ 2) ^ 2 = r
  have hS1_ne : 1 + S ≠ 0 := by linarith
  field_simp [hr.ne', hS1_ne]
  rw [show r ^ 3 = S ^ 2 - 1 by linarith]
  ring

private lemma phi_image_Ioo : phi '' Set.Ioo (0 : ℝ) 2 = Set.Ioi (2 : ℝ) := by
  ext s
  simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
  constructor
  · rintro ⟨r, ⟨hr0, hr2⟩, rfl⟩
    exact (phi_lt_two_iff_gt_two hr0).1.mpr hr2
  · intro hs
    refine ⟨phi s, ⟨?_, ?_⟩, phi_phi (by linarith)⟩
    · dsimp [phi]; positivity
    · exact (phi_lt_two_iff_gt_two (by linarith)).2.mpr hs

private lemma hasDerivAt_phi {r : ℝ} (hr : 0 < r) :
    HasDerivAt phi (-Real.sqrt ((phi r) ^ 3 + 1) / Real.sqrt (r ^ 3 + 1)) r := by
  set S : ℝ := Real.sqrt (r ^ 3 + 1)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = r ^ 3 + 1 := Real.sq_sqrt (by positivity)
  have hd_num : HasDerivAt (fun x : ℝ ↦ 2 * (1 + Real.sqrt (x ^ 3 + 1)))
      (2 * ((3 * r ^ 2) / (2 * S))) r := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 3 + 1) (3 * r ^ 2) r := by
      simpa using (hasDerivAt_pow 3 r).add_const (1 : ℝ)
    exact ((HasDerivAt.sqrt hp (by positivity)).const_add 1).const_mul 2
  have hd_den : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hq := hd_num.div hd_den (pow_ne_zero 2 hr.ne')
  change HasDerivAt ((fun x : ℝ ↦ 2 * (1 + Real.sqrt (x ^ 3 + 1))) / fun x : ℝ ↦ x ^ 2) _ r
  refine hq.congr_deriv ?_
  rw [sqrt_phi_cube_add_one hr]
  change (2 * (3 * r ^ 2 / (2 * S)) * r ^ 2 - 2 * (1 + S) * (2 * r)) / (r ^ 2) ^ 2 =
    -((1 + S) * (S + 3) / r ^ 3) / S
  field_simp [hr.ne', hS_pos.ne']
  rw [show r ^ 3 = S ^ 2 - 1 by linarith]
  ring

private lemma integral_Ioi_two_eq_Ioo :
    ∫ s in Set.Ioi (2 : ℝ), (Real.sqrt (s ^ 3 + 1))⁻¹ =
      ∫ r in Set.Ioo (0 : ℝ) 2, (Real.sqrt (r ^ 3 + 1))⁻¹ := by
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) 2,
      HasDerivWithinAt phi (-Real.sqrt ((phi r) ^ 3 + 1) / Real.sqrt (r ^ 3 + 1))
        (Set.Ioo 0 2) r :=
    fun r hr ↦ (hasDerivAt_phi hr.1).hasDerivWithinAt
  have hne : ∀ r ∈ Set.Ioo (0 : ℝ) 2,
      -Real.sqrt ((phi r) ^ 3 + 1) / Real.sqrt (r ^ 3 + 1) ≠ 0 := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hphi_nn : 0 ≤ phi r := by dsimp [phi]; positivity
    exact div_ne_zero (neg_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity))))
      (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  have hcv := integral_image_eq_integral_abs_deriv_smul_of_ne_zero (convex_Ioo (0 : ℝ) 2)
    hderiv hne (fun s : ℝ ↦ (Real.sqrt (s ^ 3 + 1))⁻¹)
  rw [phi_image_Ioo] at hcv
  rw [hcv]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hr_pos : 0 < r := hr.1
  have hphi_nn : 0 ≤ phi r := by dsimp [phi]; positivity
  have h1 : 0 < Real.sqrt ((phi r) ^ 3 + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sqrt (r ^ 3 + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [smul_eq_mul, abs_div, abs_neg, abs_of_pos h1, abs_of_pos h2]
  field_simp [h1.ne', h2.ne']

private lemma integrableOn_inv_sqrt_Ioi_zero :
    IntegrableOn (fun r : ℝ ↦ (Real.sqrt (r ^ 3 + 1))⁻¹) (Set.Ioi 0) := by
  have hcont : IntegrableOn (fun r : ℝ ↦ (Real.sqrt (r ^ 3 + 1))⁻¹) (Set.Ioc 0 1) := by
    have hc : ContinuousOn (fun r : ℝ ↦ (Real.sqrt (r ^ 3 + 1))⁻¹) (Set.Icc 0 1) :=
      continuousOn_inv_sqrt_cube_add_one.mono fun r hr ↦ hr.1
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hdom : IntegrableOn (fun r : ℝ ↦ r ^ (-(3 : ℝ) / 2)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by norm_num)
  have htail : IntegrableOn (fun r : ℝ ↦ (Real.sqrt (r ^ 3 + 1))⁻¹) (Set.Ioi 1) := by
    refine hdom.mono' ?_ ?_
    · refine (continuousOn_inv_sqrt_cube_add_one.mono fun r hr ↦ ?_).aestronglyMeasurable
        measurableSet_Ioi
      have hr1 : 1 < r := hr
      change 0 ≤ r
      linarith
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_
      have hr1 : 1 < r := hr
      have hr_pos : 0 < r := by linarith
      have hsqrt_pos : 0 < Real.sqrt (r ^ 3 + 1) := Real.sqrt_pos.mpr (by positivity)
      have hpow_pos : 0 < r ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hr_pos _
      have hpow_sq : (r ^ ((3 : ℝ) / 2)) ^ 2 = r ^ 3 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le]
        norm_num
      have hle_sqrt : r ^ ((3 : ℝ) / 2) ≤ Real.sqrt (r ^ 3 + 1) := by
        rw [← Real.sqrt_sq hpow_pos.le, hpow_sq]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
        show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hr_pos.le]
      exact inv_anti₀ hpow_pos hle_sqrt
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
  exact hcont.union htail

private lemma integral_Ioi_two_eq_half_Ioi_zero :
    ∫ r in Set.Ioi (2 : ℝ), (Real.sqrt (r ^ 3 + 1))⁻¹ =
      (1 / 2 : ℝ) * ∫ r in Set.Ioi (0 : ℝ), (Real.sqrt (r ^ 3 + 1))⁻¹ := by
  have hint02 : IntegrableOn (fun r : ℝ ↦ (Real.sqrt (r ^ 3 + 1))⁻¹) (Set.Ioc 0 2) :=
    integrableOn_inv_sqrt_Ioi_zero.mono_set Set.Ioc_subset_Ioi_self
  have hint2 : IntegrableOn (fun r : ℝ ↦ (Real.sqrt (r ^ 3 + 1))⁻¹) (Set.Ioi 2) :=
    integrableOn_inv_sqrt_Ioi_zero.mono_set (Set.Ioi_subset_Ioi (by norm_num))
  have hsplit : ∫ r in Set.Ioi (0 : ℝ), (Real.sqrt (r ^ 3 + 1))⁻¹ =
      (∫ r in Set.Ioc (0 : ℝ) 2, (Real.sqrt (r ^ 3 + 1))⁻¹) +
        (∫ r in Set.Ioi (2 : ℝ), (Real.sqrt (r ^ 3 + 1))⁻¹) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2)]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint02 hint2
  rw [integral_Ioc_eq_integral_Ioo, ← integral_Ioi_two_eq_Ioo] at hsplit
  linarith

/-! ### Step 4: Beta substitution `w(r) = (1 + r³)⁻¹` -/

private lemma integral_Ioi_zero_eq_beta :
    ∫ r in Set.Ioi (0 : ℝ), (Real.sqrt (r ^ 3 + 1))⁻¹ =
      (1 / 3 : ℝ) * (Real.Gamma (1 / 6) * Real.Gamma (1 / 3) / Real.Gamma (1 / 2)) := by
  have hbeta := Real.betaIntegral_eq_gamma_div (by norm_num : (0 : ℝ) < 1 / 6)
    (by norm_num : (0 : ℝ) < 1 / 3)
  rw [show (1 / 6 : ℝ) + 1 / 3 = 1 / 2 by norm_num] at hbeta
  let w : ℝ → ℝ := fun r ↦ (1 + r ^ 3)⁻¹
  have himg : w '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, w]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have h1 : 1 < 1 + r ^ 3 := by nlinarith [pow_pos hr 3]
      exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ h1⟩
    · rintro ⟨hu0, hu1⟩
      have hsub_pos : 0 < u⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hu0).mpr hu1)
      refine ⟨(u⁻¹ - 1) ^ ((1 : ℝ) / 3), Real.rpow_pos_of_pos hsub_pos _, ?_⟩
      have hcube : ((u⁻¹ - 1) ^ ((1 : ℝ) / 3)) ^ 3 = u⁻¹ - 1 := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hsub_pos.le]
        norm_num
      rw [hcube, add_sub_cancel, inv_inv]
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt w (-(3 * r ^ 2) / (1 + r ^ 3) ^ 2) (Set.Ioi 0) r := by
    intro r hr
    have hr_pos : 0 < r := hr
    have hd : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 3) (3 * r ^ 2) r := by
      simpa using (hasDerivAt_pow 3 r).const_add (1 : ℝ)
    exact ((hd.inv (by positivity : 1 + r ^ 3 ≠ 0)).congr_deriv (by ring)).hasDerivWithinAt
  have hne : ∀ r ∈ Set.Ioi (0 : ℝ), -(3 * r ^ 2) / (1 + r ^ 3) ^ 2 ≠ 0 := by
    intro r hr
    have hr_pos : 0 < r := hr
    exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (pow_ne_zero 2 (by positivity))
  have hcv := integral_image_eq_integral_abs_deriv_smul_of_ne_zero (convex_Ioi (0 : ℝ))
    hderiv hne (fun u : ℝ ↦ u ^ ((1 : ℝ) / 6 - 1) * (1 - u) ^ ((1 : ℝ) / 3 - 1))
  rw [himg, hbeta] at hcv
  have hsimp : ∫ r in Set.Ioi (0 : ℝ), |-(3 * r ^ 2) / (1 + r ^ 3) ^ 2| •
      ((w r) ^ ((1 : ℝ) / 6 - 1) * (1 - w r) ^ ((1 : ℝ) / 3 - 1)) =
      3 * ∫ r in Set.Ioi (0 : ℝ), (Real.sqrt (r ^ 3 + 1))⁻¹ := by
    rw [← integral_const_mul 3]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := hr
    set d : ℝ := 1 + r ^ 3
    have hd_pos : 0 < d := by dsimp [d]; positivity
    have habs : |-(3 * r ^ 2) / d ^ 2| = 3 * r ^ 2 / d ^ 2 := by
      rw [abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have hw1 : (w r) ^ ((1 : ℝ) / 6 - 1) = d ^ ((5 : ℝ) / 6) := by
      change (d⁻¹) ^ ((1 : ℝ) / 6 - 1) = d ^ ((5 : ℝ) / 6)
      rw [Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le]
      norm_num
    have hw2_base : 1 - w r = r ^ 3 / d := by
      change 1 - d⁻¹ = r ^ 3 / d
      field_simp [hd_pos.ne']
      dsimp [d]
      ring
    have hw2 : (1 - w r) ^ ((1 : ℝ) / 3 - 1) = (r ^ 2)⁻¹ * d ^ ((2 : ℝ) / 3) := by
      rw [hw2_base, show (1 : ℝ) / 3 - 1 = -(2 : ℝ) / 3 by norm_num,
        Real.div_rpow (pow_nonneg hr_pos.le 3) hd_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hd_pos.le, neg_div, neg_neg]
      have hr3 : (r ^ 3) ^ (-(2 / 3 : ℝ)) = (r ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast r 3, ← Real.rpow_mul hr_pos.le]
        norm_num
      rw [hr3]
    have hsqrt_d : (Real.sqrt (r ^ 3 + 1))⁻¹ = d ^ (-(1 : ℝ) / 2) := by
      rw [show r ^ 3 + 1 = d by dsimp [d]; ring, Real.sqrt_eq_rpow,
        ← Real.rpow_neg hd_pos.le, neg_div]
    rw [smul_eq_mul, habs, hw1, hw2, hsqrt_d]
    have hd_comb : d ^ (-2 : ℝ) * d ^ ((5 : ℝ) / 6) * d ^ ((2 : ℝ) / 3) = d ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
      norm_num
    have hd2_eq : (d ^ 2)⁻¹ = d ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hd_pos.le, Real.rpow_two]
    calc
      3 * r ^ 2 / d ^ 2 * (d ^ ((5 : ℝ) / 6) * ((r ^ 2)⁻¹ * d ^ ((2 : ℝ) / 3)))
          = 3 * (r ^ 2 * (r ^ 2)⁻¹) *
              ((d ^ 2)⁻¹ * d ^ ((5 : ℝ) / 6) * d ^ ((2 : ℝ) / 3)) := by ring
      _ = 3 * ((d ^ 2)⁻¹ * d ^ ((5 : ℝ) / 6) * d ^ ((2 : ℝ) / 3)) := by
          rw [mul_inv_cancel₀ (pow_ne_zero 2 hr_pos.ne'), mul_one]
      _ = 3 * (d ^ (-2 : ℝ) * d ^ ((5 : ℝ) / 6) * d ^ ((2 : ℝ) / 3)) := by rw [hd2_eq]
      _ = 3 * d ^ (-(1 : ℝ) / 2) := by rw [hd_comb]
  rw [hsimp] at hcv
  linarith

/-! ### Step 5: Gamma identities and final evaluation -/

private lemma gamma_combo_eq :
    Real.Gamma (1 / 6) * Real.Gamma (1 / 3) / Real.Gamma (1 / 2) =
      (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi) := by
  have hhalf : Real.Gamma (1 / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 6 : ℝ)
  have hdup' : Real.Gamma (1 / 6) * Real.Gamma (2 / 3) =
      Real.Gamma (1 / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt Real.pi := by
    rw [show (1 / 6 : ℝ) + 1 / 2 = 2 / 3 by norm_num,
      show 2 * (1 / 6 : ℝ) = 1 / 3 by norm_num,
      show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at hdup
    exact hdup
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  have href' : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show Real.pi * (1 / 3) = Real.pi / 3 by ring,
      Real.sin_pi_div_three] at href
    rw [href]
    field_simp
  have hg23 : Real.Gamma (2 / 3) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hspi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h16 : Real.Gamma (1 / 6) =
      Real.Gamma (1 / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt Real.pi / Real.Gamma (2 / 3) :=
    eq_div_of_mul_eq hg23 hdup'
  have h23_inv : (Real.Gamma (2 / 3))⁻¹ =
      Real.Gamma (1 / 3) * Real.sqrt 3 / (2 * Real.pi) := by
    have hmul : Real.Gamma (2 / 3) * (Real.Gamma (1 / 3) * Real.sqrt 3 / (2 * Real.pi)) = 1 := by
      calc
        Real.Gamma (2 / 3) * (Real.Gamma (1 / 3) * Real.sqrt 3 / (2 * Real.pi))
            = (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) * Real.sqrt 3 / (2 * Real.pi) := by ring
        _ = (2 * Real.pi / Real.sqrt 3) * Real.sqrt 3 / (2 * Real.pi) := by rw [href']
        _ = 1 := by field_simp [hs3, hpi]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  rw [hhalf, h16, div_eq_mul_inv _ (Real.Gamma (2 / 3)), h23_inv]
  field_simp [hspi, hpi]

/-- Exact closed-form evaluation of `ellipticTailIntegral 0`:
`F(0) = 3 / 4 - 2 ^ (2 / 3) * √3 * Γ(1 / 3) ^ 3 / (8 * π)`. -/
theorem ellipticTailIntegral_zero_eq :
    ellipticTailIntegral 0 =
      3 / 4 - (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (8 * Real.pi) := by
  rw [ellipticTailIntegral_zero_eq_sub, integral_Ioc_inv_sqrt_eq_Ioi_two,
    integral_Ioi_two_eq_half_Ioi_zero, integral_Ioi_zero_eq_beta, gamma_combo_eq]
  ring

/-- Remark identity from Bridges–Bringmann–Franke (`arXiv:2308.02319`):
`∫ t in 0..(1 / 2), (2 * t ^ (5 / 2) - t ^ (-1 / 2)) / √(1 + t ^ 3) =
  3 / 4 - 2 ^ (2 / 3) * √3 * Γ(1 / 3) ^ 3 / (8 * π)`. -/
theorem remark_integral_identity :
    ∫ t in (0 : ℝ)..(1 / 2),
      (2 * t ^ ((5 : ℝ) / 2) - t ^ (-(1 : ℝ) / 2)) / Real.sqrt (1 + t ^ 3) =
      3 / 4 - (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (8 * Real.pi) := by
  have h := (ellipticTailIntegral_eq_intervalIntegral (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans
    ellipticTailIntegral_zero_eq
  simpa only [ellipticIntegrand_apply] using h

end Papers.arxiv_2308_02319
