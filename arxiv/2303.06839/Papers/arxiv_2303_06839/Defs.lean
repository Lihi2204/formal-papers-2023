module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Narayanaswamy Balakrishnan,
   Raul Matsushita, "A closed-form expression for the variance of truncated distribution and its
   uses", arXiv:2303.06839 (v1), https://arxiv.org/abs/2303.06839. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Truncation

/-!
# Definitions for Truncated Distributions, Shifted CDF Integrals, and Skewing Functions

This module defines the core carriers and auxiliary functions used across the formalization of
Roberto Vila, Narayanaswamy Balakrishnan, and Raul Matsushita, *"A closed-form expression for the
variance of truncated distribution and its uses"* (`arXiv:2303.06839v1`), under standard Lean
axioms.

Given a Stieltjes cumulative distribution function `G : StieltjesFunction ℝ` and truncation bounds
`a < b`, the truncated probability law on `(a, b]` is modeled via Mathlib's conditional measure
`truncatedMeasure G a b = ProbabilityTheory.cond G.measure (Set.Ioc a b)`, whose cumulative
distribution function agrees with `truncatedCdf G a b x = (G x - G a) / (G b - G a)` on `[a, b]`
and matches `MeasureTheory.Measure.cdf_cond_Ioc` from `TauCeti` when `G = ProbabilityTheory.cdf μ`.

## Main declarations

* `Papers.arxiv_2303_06839.truncatedMeasure`, `Papers.arxiv_2303_06839.truncatedCdf`:
  the truncated Stieltjes measure on `(a, b]` and its normalized cumulative distribution function.
* `Papers.arxiv_2303_06839.measureReal_Ioc_eq`,
  `Papers.arxiv_2303_06839.truncatedMeasure_cdf_eq_cond`,
  `Papers.arxiv_2303_06839.cdf_truncatedMeasure_eq_truncatedCdf`,
  `Papers.arxiv_2303_06839.cdf_truncatedMeasure_eq_zero_of_le`,
  `Papers.arxiv_2303_06839.cdf_truncatedMeasure_eq_one_of_ge`,
  `Papers.arxiv_2303_06839.cdf_truncatedMeasure_cdf_eq`:
  measure-theoretic properties of `truncatedMeasure`, full-line cumulative distribution function
  values, and agreement with `MeasureTheory.Measure.cdf_cond_Ioc`.
* `Papers.arxiv_2303_06839.shiftedCdfIntegral`,
  `Papers.arxiv_2303_06839.shiftedCdfNatIntegral`,
  `Papers.arxiv_2303_06839.shiftedCdfLinearIntegral`:
  the auxiliary shifted cumulative distribution integrals $I_G(c; s, t, p)$ and $I_G(\mu; s, t)$.
* `Papers.arxiv_2303_06839.IsSkewingFunction`,
  `Papers.arxiv_2303_06839.symmTruncatedCdf`,
  `Papers.arxiv_2303_06839.skewingConstC`,
  `Papers.arxiv_2303_06839.varianceRatioH`:
  skewing functions ($G(x) \ge 0$, $G(-x) = 1 - G(x)$), symmetric truncated cumulative distribution
  function, skewing constant $C(\ell)$, and variance ratio $H(\ell)$.

## Source correspondence

* Equation (2.1) ↔ `truncatedMeasure`, `truncatedCdf`,
  `cdf_truncatedMeasure_eq_truncatedCdf`, `cdf_truncatedMeasure_eq_zero_of_le`,
  `cdf_truncatedMeasure_eq_one_of_ge`
* Theorem 2.1 auxiliary integral ↔ `shiftedCdfIntegral`,
  `shiftedCdfNatIntegral`
* Equation (2.2) ↔ `shiftedCdfIntegral_add_adjacent`,
  `shiftedCdfNatIntegral_add_adjacent`
* Proposition 2.5 auxiliary integral ↔ `shiftedCdfLinearIntegral`
* Section 2.2 & Equation (2.4) ↔ `IsSkewingFunction`, `symmTruncatedCdf`,
  `truncatedCdf_neg_eq_symmTruncatedCdf`, `skewingConstC`, `varianceRatioH`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_06839

/-! ### Truncated distribution and cumulative distribution function -/

/-- The truncated probability measure associated with a Stieltjes function `G` on the interval
`(a, b]`, defined as the conditional measure `ProbabilityTheory.cond G.measure (Set.Ioc a b)`. -/
noncomputable def truncatedMeasure (G : StieltjesFunction ℝ) (a b : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond G.measure (Set.Ioc a b)

/-- Definitional unfolding of `truncatedMeasure`. -/
theorem truncatedMeasure_def (G : StieltjesFunction ℝ) (a b : ℝ) :
    truncatedMeasure G a b = ProbabilityTheory.cond G.measure (Set.Ioc a b) :=
  rfl

/-- For any probability measure `μ` on `ℝ`, truncating `ProbabilityTheory.cdf μ` recovers the
conditional measure `ProbabilityTheory.cond μ (Set.Ioc a b)`. -/
theorem truncatedMeasure_cdf_eq_cond (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b : ℝ) :
    truncatedMeasure (ProbabilityTheory.cdf μ) a b = ProbabilityTheory.cond μ (Set.Ioc a b) := by
  rw [truncatedMeasure_def, ProbabilityTheory.measure_cdf]

/-- The normalized cumulative distribution function `(G x - G a) / (G b - G a)` of a distribution
with cumulative function `G` truncated to `[a, b]`. -/
noncomputable def truncatedCdf (G : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  (G x - G a) / (G b - G a)

/-- Definitional unfolding of `truncatedCdf`. -/
theorem truncatedCdf_def (G : ℝ → ℝ) (a b x : ℝ) :
    truncatedCdf G a b x = (G x - G a) / (G b - G a) :=
  rfl

/-- Evaluation formula for `truncatedCdf`. -/
@[simp, grind =]
theorem truncatedCdf_apply (G : ℝ → ℝ) (a b x : ℝ) :
    truncatedCdf G a b x = (G x - G a) / (G b - G a) :=
  rfl

/-- At the left endpoint `a`, `truncatedCdf G a b a` vanishes. -/
theorem truncatedCdf_left (G : ℝ → ℝ) (a b : ℝ) :
    truncatedCdf G a b a = 0 := by
  simp [truncatedCdf]

/-- At the right endpoint `b`, `truncatedCdf G a b b = 1` whenever `G a ≠ G b`. -/
theorem truncatedCdf_right {G : ℝ → ℝ} {a b : ℝ} (hG : G a ≠ G b) :
    truncatedCdf G a b b = 1 := by
  rw [truncatedCdf_apply, div_self (sub_ne_zero.mpr hG.symm)]

/-- The Stieltjes measure of `(a, b]` is strictly positive when `G a < G b`. -/
theorem measure_Ioc_pos_of_lt {G : StieltjesFunction ℝ} {a b : ℝ} (hG : G a < G b) :
    0 < G.measure (Set.Ioc a b) := by
  rw [G.measure_Ioc, ENNReal.ofReal_pos, sub_pos]
  exact hG

/-- The real-valued Stieltjes measure of `(a, b]` for `a ≤ b` is `G b - G a`. -/
theorem measureReal_Ioc_eq {G : StieltjesFunction ℝ} {a b : ℝ} (hab : a ≤ b) :
    G.measure.real (Set.Ioc a b) = G b - G a := by
  rw [measureReal_def, G.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (G.mono hab))]

/-- When `G a < G b`, the truncated measure `truncatedMeasure G a b` is a probability measure. -/
theorem isProbabilityMeasure_truncatedMeasure {G : StieltjesFunction ℝ} {a b : ℝ}
    (hG : G a < G b) : IsProbabilityMeasure (truncatedMeasure G a b) := by
  have hne : G.measure (Set.Ioc a b) ≠ 0 := (measure_Ioc_pos_of_lt hG).ne'
  have htop : G.measure (Set.Ioc a b) ≠ ∞ := by
    rw [G.measure_Ioc]
    exact ENNReal.ofReal_ne_top
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite hne htop

/-- When `G b ≤ G a`, the Stieltjes measure of `(a, b]` is zero and `truncatedMeasure G a b = 0`. -/
theorem truncatedMeasure_eq_zero_of_le {G : StieltjesFunction ℝ} {a b : ℝ}
    (hG : G b ≤ G a) : truncatedMeasure G a b = 0 := by
  have hzero : G.measure (Set.Ioc a b) = 0 := by
    rw [G.measure_Ioc, ENNReal.ofReal_eq_zero]
    linarith
  rw [truncatedMeasure_def, ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hzero, smul_zero]

/-- On the interval `[a, b]`, the cumulative distribution function of `truncatedMeasure G a b`
agrees with `truncatedCdf G a b` whenever `G a < G b`. -/
theorem cdf_truncatedMeasure_eq_truncatedCdf {G : StieltjesFunction ℝ} {a b x : ℝ}
    (hG : G a < G b) (hx : x ∈ Set.Icc a b) :
    ProbabilityTheory.cdf (truncatedMeasure G a b) x = truncatedCdf G a b x := by
  have hprob : IsProbabilityMeasure (truncatedMeasure G a b) :=
    isProbabilityMeasure_truncatedMeasure hG
  have hinter : Set.Ioc a b ∩ Set.Iic x = Set.Ioc a x := by
    rw [Set.Ioc_inter_Iic, min_eq_right hx.2]
  rw [ProbabilityTheory.cdf_eq_real, truncatedMeasure_def, measureReal_def,
    ProbabilityTheory.cond_apply measurableSet_Ioc, hinter, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    measureReal_Ioc_eq (hx.1.trans hx.2), measureReal_Ioc_eq hx.1, inv_mul_eq_div,
    truncatedCdf_apply]

/-- To the left of `a`, the cumulative distribution function of `truncatedMeasure G a b` vanishes
whenever `G a < G b`. -/
theorem cdf_truncatedMeasure_eq_zero_of_le {G : StieltjesFunction ℝ} {a b x : ℝ}
    (hG : G a < G b) (hx : x ≤ a) :
    ProbabilityTheory.cdf (truncatedMeasure G a b) x = 0 := by
  have hprob : IsProbabilityMeasure (truncatedMeasure G a b) :=
    isProbabilityMeasure_truncatedMeasure hG
  have hinter : Set.Ioc a b ∩ Set.Iic x = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
    intro hy
    linarith [hy.1.1, hy.2]
  rw [ProbabilityTheory.cdf_eq_real, truncatedMeasure_def, measureReal_def,
    ProbabilityTheory.cond_apply measurableSet_Ioc, hinter, measure_empty, mul_zero,
    ENNReal.toReal_zero]

/-- To the right of `b`, the cumulative distribution function of `truncatedMeasure G a b` equals
`1` whenever `G a < G b`. -/
theorem cdf_truncatedMeasure_eq_one_of_ge {G : StieltjesFunction ℝ} {a b x : ℝ}
    (hG : G a < G b) (hx : b ≤ x) :
    ProbabilityTheory.cdf (truncatedMeasure G a b) x = 1 := by
  have hprob : IsProbabilityMeasure (truncatedMeasure G a b) :=
    isProbabilityMeasure_truncatedMeasure hG
  have hab : a ≤ b := by
    by_contra! hba
    exact hG.not_ge (G.mono hba.le)
  have hinter : Set.Ioc a b ∩ Set.Iic x = Set.Ioc a b :=
    Set.inter_eq_left.mpr fun _ hy ↦ hy.2.trans hx
  rw [ProbabilityTheory.cdf_eq_real, truncatedMeasure_def, measureReal_def,
    ProbabilityTheory.cond_apply measurableSet_Ioc, hinter, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, measureReal_Ioc_eq hab, inv_mul_eq_div,
    div_self (sub_ne_zero.mpr hG.ne')]

/-- For any probability measure `μ` on `ℝ`, the cumulative distribution function of
`truncatedMeasure (ProbabilityTheory.cdf μ) a b` matches `MeasureTheory.Measure.cdf_cond_Ioc`. -/
theorem cdf_truncatedMeasure_cdf_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ}
    (hG : ProbabilityTheory.cdf μ a < ProbabilityTheory.cdf μ b) (x : ℝ) :
    ProbabilityTheory.cdf (truncatedMeasure (ProbabilityTheory.cdf μ) a b) x =
      (min (ProbabilityTheory.cdf μ b) (max (ProbabilityTheory.cdf μ a) (ProbabilityTheory.cdf μ x))
        - ProbabilityTheory.cdf μ a) /
          (ProbabilityTheory.cdf μ b - ProbabilityTheory.cdf μ a) := by
  rw [truncatedMeasure_cdf_eq_cond]
  exact MeasureTheory.Measure.cdf_cond_Ioc μ hG x

/-- Integration against `truncatedMeasure G a b` is the integral over `(a, b]` with respect to
`G.measure` divided by `G b - G a`. -/
theorem integral_truncatedMeasure_eq (G : StieltjesFunction ℝ) (a b : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂truncatedMeasure G a b = (∫ x in Set.Ioc a b, f x ∂G.measure) / (G b - G a) := by
  rcases le_or_gt a b with hab | hba
  · rw [truncatedMeasure_def, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
      G.measure_Ioc, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (G.mono hab)), inv_mul_eq_div]
  · have hemp : Set.Ioc a b = ∅ := Set.Ioc_eq_empty (not_lt.mpr hba.le)
    rw [truncatedMeasure_def, ProbabilityTheory.cond, hemp, Measure.restrict_empty,
      smul_zero, integral_zero_measure, zero_div]

/-! ### Auxiliary shifted CDF integrals -/

/-- The auxiliary integral $I_G(c; s, t, p) = \int_s^t y^{p - 1} G(y + c) \, \mathrm{d}y$ for a
real exponent `p : ℝ`. -/
noncomputable def shiftedCdfIntegral (G : ℝ → ℝ) (c s t p : ℝ) : ℝ :=
  ∫ y in s..t, y ^ (p - 1) * G (y + c)

/-- Definitional unfolding of `shiftedCdfIntegral`. -/
theorem shiftedCdfIntegral_def (G : ℝ → ℝ) (c s t p : ℝ) :
    shiftedCdfIntegral G c s t p = ∫ y in s..t, y ^ (p - 1) * G (y + c) :=
  rfl

/-- Evaluation formula for `shiftedCdfIntegral`. -/
@[simp, grind =]
theorem shiftedCdfIntegral_apply (G : ℝ → ℝ) (c s t p : ℝ) :
    shiftedCdfIntegral G c s t p = ∫ y in s..t, y ^ (p - 1) * G (y + c) :=
  rfl

/-- The auxiliary integral $I_G(c; s, t, p) = \int_s^t y^{p - 1} G(y + c) \, \mathrm{d}y$ for a
natural exponent `p : ℕ`. -/
noncomputable def shiftedCdfNatIntegral (G : ℝ → ℝ) (c s t : ℝ) (p : ℕ) : ℝ :=
  ∫ y in s..t, y ^ (p - 1) * G (y + c)

/-- Definitional unfolding of `shiftedCdfNatIntegral`. -/
theorem shiftedCdfNatIntegral_def (G : ℝ → ℝ) (c s t : ℝ) (p : ℕ) :
    shiftedCdfNatIntegral G c s t p = ∫ y in s..t, y ^ (p - 1) * G (y + c) :=
  rfl

/-- Evaluation formula for `shiftedCdfNatIntegral`. -/
@[simp, grind =]
theorem shiftedCdfNatIntegral_apply (G : ℝ → ℝ) (c s t : ℝ) (p : ℕ) :
    shiftedCdfNatIntegral G c s t p = ∫ y in s..t, y ^ (p - 1) * G (y + c) :=
  rfl

/-- The linear shifted cumulative distribution integral
$I_G(\mu; s, t) = \int_s^t y G(y + \mu) \, \mathrm{d}y$ appearing in the variance formula. -/
noncomputable def shiftedCdfLinearIntegral (G : ℝ → ℝ) (μ s t : ℝ) : ℝ :=
  ∫ y in s..t, y * G (y + μ)

/-- Definitional unfolding of `shiftedCdfLinearIntegral`. -/
theorem shiftedCdfLinearIntegral_def (G : ℝ → ℝ) (μ s t : ℝ) :
    shiftedCdfLinearIntegral G μ s t = ∫ y in s..t, y * G (y + μ) :=
  rfl

/-- Evaluation formula for `shiftedCdfLinearIntegral`. -/
@[simp, grind =]
theorem shiftedCdfLinearIntegral_apply (G : ℝ → ℝ) (μ s t : ℝ) :
    shiftedCdfLinearIntegral G μ s t = ∫ y in s..t, y * G (y + μ) :=
  rfl

/-- At `p = 2`, `shiftedCdfNatIntegral` coincides with `shiftedCdfLinearIntegral`. -/
theorem shiftedCdfNatIntegral_two_eq_shiftedCdfLinearIntegral (G : ℝ → ℝ) (μ s t : ℝ) :
    shiftedCdfNatIntegral G μ s t 2 = shiftedCdfLinearIntegral G μ s t := by
  simp [shiftedCdfNatIntegral, shiftedCdfLinearIntegral]

/-- For a positive natural exponent `0 < p`, the real-exponent `shiftedCdfIntegral` at `(p : ℝ)`
coincides with `shiftedCdfNatIntegral`. -/
theorem shiftedCdfIntegral_natCast_eq_shiftedCdfNatIntegral (G : ℝ → ℝ) (c s t : ℝ) {p : ℕ}
    (hp : 0 < p) : shiftedCdfIntegral G c s t (p : ℝ) = shiftedCdfNatIntegral G c s t p := by
  have hp1 : (p : ℝ) - 1 = ((p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hp, Nat.cast_one]
  simp only [shiftedCdfIntegral_apply, shiftedCdfNatIntegral_apply, hp1, Real.rpow_natCast]

/-- Interval integrability of `y ↦ y ^ (p - 1) * G (y + c)` for a Stieltjes function `G` and
real exponent `p > 0`. -/
theorem intervalIntegrable_rpow_mul_shifted (G : StieltjesFunction ℝ) (c s t : ℝ)
    {p : ℝ} (hp : 0 < p) :
    IntervalIntegrable (fun y : ℝ ↦ y ^ (p - 1) * G (y + c)) volume s t := by
  rw [intervalIntegrable_iff]
  have hrpow : IntegrableOn (fun y : ℝ ↦ y ^ (p - 1)) (Set.uIoc s t) volume :=
    intervalIntegrable_iff.mp (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hG_mono : Monotone (fun y : ℝ ↦ G (y + c)) :=
    G.mono.comp (fun _ _ h ↦ add_le_add_left h c)
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ y ^ (p - 1) * G (y + c))
      (volume.restrict (Set.uIoc s t)) :=
    hrpow.aestronglyMeasurable.mul hG_mono.measurable.aestronglyMeasurable
  let M : ℝ := max ‖G (min s t + c)‖ ‖G (max s t + c)‖
  refine (hrpow.norm.const_mul M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
  have hyIcc : y ∈ Set.Icc (min s t) (max s t) := Set.uIoc_subset_uIcc hy
  have hlo : G (min s t + c) ≤ G (y + c) := hG_mono hyIcc.1
  have hhi : G (y + c) ≤ G (max s t + c) := hG_mono hyIcc.2
  have hbound : ‖G (y + c)‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have : -‖G (min s t + c)‖ ≤ G (min s t + c) := neg_abs_le _
      exact (neg_le_neg (le_max_left _ _)).trans (this.trans hlo)
    · have : G (max s t + c) ≤ ‖G (max s t + c)‖ := le_abs_self _
      exact hhi.trans (this.trans (le_max_right _ _))
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

/-- Interval integrability of `y ↦ y ^ (p - 1) * G (y + c)` for a Stieltjes function `G` and
natural exponent `p : ℕ`. -/
theorem intervalIntegrable_pow_mul_shifted (G : StieltjesFunction ℝ) (c s t : ℝ)
    (p : ℕ) :
    IntervalIntegrable (fun y : ℝ ↦ y ^ (p - 1) * G (y + c)) volume s t := by
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using
    intervalIntegrable_rpow_mul_shifted G c s t
      (p := ((p - 1 : ℕ) : ℝ) + 1) (by positivity)

/-- Decomposition of the real-power auxiliary integral $I_G(c; a - c, b - c, p)$ at $0$. -/
theorem shiftedCdfIntegral_add_adjacent (G : StieltjesFunction ℝ) {a b c p : ℝ} (hp : 0 < p) :
    shiftedCdfIntegral G c (a - c) (b - c) p =
      shiftedCdfIntegral G c (a - c) 0 p + shiftedCdfIntegral G c 0 (b - c) p := by
  simp only [shiftedCdfIntegral_apply]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_rpow_mul_shifted G c (a - c) 0 hp)
    (intervalIntegrable_rpow_mul_shifted G c 0 (b - c) hp)).symm

/-- Decomposition of the natural-power auxiliary integral $I_G(c; a - c, b - c, p)$ at $0$. -/
theorem shiftedCdfNatIntegral_add_adjacent (G : StieltjesFunction ℝ) (a b c : ℝ) (p : ℕ) :
    shiftedCdfNatIntegral G c (a - c) (b - c) p =
      shiftedCdfNatIntegral G c (a - c) 0 p + shiftedCdfNatIntegral G c 0 (b - c) p := by
  simp only [shiftedCdfNatIntegral_apply]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_pow_mul_shifted G c (a - c) 0 p)
    (intervalIntegrable_pow_mul_shifted G c 0 (b - c) p)).symm

/-! ### Skewing functions and symmetric truncation definitions (Section 2.2) -/

/-- A function `G : ℝ → ℝ` is a skewing function if `0 ≤ G x` and `G (-x) = 1 - G x` for all
`x : ℝ`. -/
class IsSkewingFunction (G : ℝ → ℝ) : Prop where
  /-- A skewing function is everywhere nonnegative. -/
  nonneg : ∀ x : ℝ, 0 ≤ G x
  /-- A skewing function satisfies the reflection symmetry `G (-x) = 1 - G x`. -/
  neg_eq : ∀ x : ℝ, G (-x) = 1 - G x

/-- Characterization of `IsSkewingFunction`. -/
@[simp, grind =]
theorem isSkewingFunction_iff (G : ℝ → ℝ) :
    IsSkewingFunction G ↔ (∀ x : ℝ, 0 ≤ G x) ∧ ∀ x : ℝ, G (-x) = 1 - G x :=
  ⟨fun h ↦ ⟨h.nonneg, h.neg_eq⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Any skewing function takes the value `1 / 2` at `0`. -/
theorem IsSkewingFunction.apply_zero {G : ℝ → ℝ} [IsSkewingFunction G] :
    G 0 = 1 / 2 := by
  have h := IsSkewingFunction.neg_eq (G := G) 0
  rw [neg_zero] at h
  linarith

/-- Any skewing function is bounded above by `1`. -/
theorem IsSkewingFunction.le_one {G : ℝ → ℝ} [IsSkewingFunction G] (x : ℝ) :
    G x ≤ 1 := by
  have h1 := IsSkewingFunction.nonneg (G := G) (-x)
  have h2 := IsSkewingFunction.neg_eq (G := G) x
  linarith

/-- The cumulative distribution function `(G x + G ℓ - 1) / (2 * G ℓ - 1)` of a symmetrically
truncated distribution on `(-ℓ, ℓ)` with skewing function `G`. -/
noncomputable def symmTruncatedCdf (G : ℝ → ℝ) (ℓ x : ℝ) : ℝ :=
  (G x + G ℓ - 1) / (2 * G ℓ - 1)

/-- Definitional unfolding of `symmTruncatedCdf`. -/
theorem symmTruncatedCdf_def (G : ℝ → ℝ) (ℓ x : ℝ) :
    symmTruncatedCdf G ℓ x = (G x + G ℓ - 1) / (2 * G ℓ - 1) :=
  rfl

/-- Evaluation formula for `symmTruncatedCdf`. -/
@[simp, grind =]
theorem symmTruncatedCdf_apply (G : ℝ → ℝ) (ℓ x : ℝ) :
    symmTruncatedCdf G ℓ x = (G x + G ℓ - 1) / (2 * G ℓ - 1) :=
  rfl

/-- For a skewing function `G`, `truncatedCdf G (-ℓ) ℓ x` simplifies to `symmTruncatedCdf G ℓ x`. -/
theorem truncatedCdf_neg_eq_symmTruncatedCdf {G : ℝ → ℝ} [IsSkewingFunction G] (ℓ x : ℝ) :
    truncatedCdf G (-ℓ) ℓ x = symmTruncatedCdf G ℓ x := by
  rw [truncatedCdf_apply, symmTruncatedCdf_apply, IsSkewingFunction.neg_eq (G := G) ℓ]
  ring

/-- The constant $C(\ell) = \frac{2}{\ell^2} \int_0^\ell y G(y) \, \mathrm{d}y$ associated with a
skewing function `G` and semi-range `ℓ`. -/
noncomputable def skewingConstC (G : ℝ → ℝ) (ℓ : ℝ) : ℝ :=
  (2 / ℓ ^ 2) * ∫ y in (0 : ℝ)..ℓ, y * G y

/-- Definitional unfolding of `skewingConstC`. -/
theorem skewingConstC_def (G : ℝ → ℝ) (ℓ : ℝ) :
    skewingConstC G ℓ = (2 / ℓ ^ 2) * ∫ y in (0 : ℝ)..ℓ, y * G y :=
  rfl

/-- Evaluation formula for `skewingConstC`. -/
@[simp, grind =]
theorem skewingConstC_apply (G : ℝ → ℝ) (ℓ : ℝ) :
    skewingConstC G ℓ = (2 / ℓ ^ 2) * ∫ y in (0 : ℝ)..ℓ, y * G y :=
  rfl

/-- The variance-to-squared-semi-range ratio
$H(\ell) = 1 - \frac{2 C(\ell) - 1}{2 G(\ell) - 1}$ of a symmetrically truncated distribution. -/
noncomputable def varianceRatioH (G : ℝ → ℝ) (ℓ : ℝ) : ℝ :=
  1 - (2 * skewingConstC G ℓ - 1) / (2 * G ℓ - 1)

/-- Definitional unfolding of `varianceRatioH`. -/
theorem varianceRatioH_def (G : ℝ → ℝ) (ℓ : ℝ) :
    varianceRatioH G ℓ = 1 - (2 * skewingConstC G ℓ - 1) / (2 * G ℓ - 1) :=
  rfl

/-- Evaluation formula for `varianceRatioH`. -/
@[simp, grind =]
theorem varianceRatioH_apply (G : ℝ → ℝ) (ℓ : ℝ) :
    varianceRatioH G ℓ = 1 - (2 * skewingConstC G ℓ - 1) / (2 * G ℓ - 1) :=
  rfl

end Papers.arxiv_2303_06839
