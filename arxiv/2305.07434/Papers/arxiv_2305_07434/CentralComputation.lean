module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Kume, Tomonari Sei, Andrew T. A.
   Wood, "A branch cut approach to the probability density and distribution functions of a
   linear combination of central and non-central Chi-square random variables", arXiv:2305.07434
   (v1), https://arxiv.org/abs/2305.07434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07434.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Integrals.SqrtQuadratic

/-!
# Central Branch-Cut Reparametrizations and Multiplicity Derivatives (`§§2.1–2.2`)

Formalizes the univariate branch-cut reparametrizations, Type-1 coalescence limit, and
multiplicity derivatives from §§2.1–2.2 of Kume, Sei, and Wood, *"A branch cut approach to the
probability density and distribution functions of a linear combination of central and non-central
Chi-square random variables"* (`arXiv:2305.07434v1`, `Univariate_integral_reduced.tex:728-922`).

## Main declarations & source correspondence

* `Univariate_integral_reduced.tex:732-739` (`eqn:uni:repar`): `branchCutIntegral`,
  `integrableOn_branchCutIntegral_Ioo`, `branchCutIntegral_eq_unit_interval`,
  `branchCutIntegral_eq_trig`, `branchCutIntegral_pos`.
* `Univariate_integral_reduced.tex:742` (`eqn:uni:onepair`): `tendsto_branchCutIntegral_onepair`,
  `onepair_limit_pos`, `eq_nine_printed_denom_eq_zero`, `eq_nine_printed_rhs_refuted`,
  `eq_nine_printed_refuted_concrete`, `eq_nine_complex_sqrt_sign_mismatch`.
* `Univariate_integral_reduced.tex:781` (`eqn:uni:repar:inf`): `unboundedBranchCutIntegral`,
  `integrableOn_unboundedBranchCutRepar`, `integrableOn_unboundedBranchCutIntegral`,
  `unboundedBranchCutIntegral_eq`.
* `Univariate_integral_reduced.tex:912-921`: `branchCutIntegralPlus`,
  `branchCutIntegralPlus_eq_branchCutIntegral`, `branchCutIntegralPlus_eq_unit_interval`,
  `integrableOn_branchCutIntegralPlus_Ioo`, `hasFDerivAt_branchCutIntegralPlus`,
  `differentiableAt_branchCutIntegralPlus`, `hasDerivAt_branchCutIntegralPlus_of_ne`,
  `fderiv_branchCutIntegralPlus_apply_of_ne`, `hasDerivAt_branchCutIntegralPlus_left`,
  `fderiv_branchCutIntegralPlus_apply_left`, `hasDerivAt_branchCutIntegralPlus_right`,
  `fderiv_branchCutIntegralPlus_apply_right`, `section_two_two_printed_left_refuted`,
  `section_two_two_printed_right_refuted`, `section_two_two_printed_s_mismatch`.

## Formalization notes

* `eqn:uni:onepair` (`L742`): printed denominator `∏_{i ∉ {2r-1, 2r}} √(θ_i - θ_{2r})` instead of
  `√(∏_{i ∉ {2r-1, 2r}} (θ_i - θ_{2r-1}))`. At `p = 4, r = 2` (`k = 1`), the negative factors for
  `i < 2r - 1` make the real product `0` and flip the complex sign, while the true limit is `> 0`.
* `§2.2` (`L912-921`): `j = θ_{2r-1}` (`L918`) and `j = θ_{2r}` (`L920`) swap and mis-sign
  `(θ_{2r} + t)` vs `-(θ_{2r-1} + t)` and print `-1` for `-s` (with `e^t` on LHS vs `e^{st}` on
  RHS). Refuted at `p = 2, θ = ![1, 2], s = 1` and `p = 3, θ = ![1, 2, 3], s = 2`.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Interval Topology

namespace Papers.arxiv_2305_07434

/-! ### 1. Bounded Branch-Cut Reparametrizations (`§2.1`) -/

section BoundedBranchCut

/-- Univariate branch-cut integral over `(θ_{2k}, θ_{2k+1})`:
`∫ t in Ioo (θ_{2k}) (θ_{2k+1}), exp (-s * t) / √(-∏ i, (θ i - t))` when `2 * k + 1 < p`,
and `0` otherwise. -/
def branchCutIntegral {p : ℕ} (θ : Fin p → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  if hk : 2 * k + 1 < p then
    ∫ t in Ioo (θ ⟨2 * k, by omega⟩) (θ ⟨2 * k + 1, hk⟩),
      Real.exp (-s * t) / Real.sqrt (-∏ i : Fin p, (θ i - t))
  else 0

/-- Unfolding lemma for `branchCutIntegral`. -/
theorem branchCutIntegral_def {p : ℕ} (θ : Fin p → ℝ) (k : ℕ) (s : ℝ) :
    branchCutIntegral θ k s =
      if hk : 2 * k + 1 < p then
        ∫ t in Ioo (θ ⟨2 * k, by omega⟩) (θ ⟨2 * k + 1, hk⟩),
          Real.exp (-s * t) / Real.sqrt (-∏ i : Fin p, (θ i - t))
      else 0 := by rw [branchCutIntegral]

/-- On an in-bounds pair index `2 * k + 1 < p`, `branchCutIntegral` evaluates to the `Ioo`
integral. -/
@[simp]
theorem branchCutIntegral_of_lt {p : ℕ} (θ : Fin p → ℝ) {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) :
    branchCutIntegral θ k s =
      ∫ t in Ioo (θ ⟨2 * k, by omega⟩) (θ ⟨2 * k + 1, hk⟩),
        Real.exp (-s * t) / Real.sqrt (-∏ i : Fin p, (θ i - t)) := by
  simp [branchCutIntegral_def, hk]

/-- When `p ≤ 2 * k + 1`, `branchCutIntegral` vanishes by convention. -/
@[simp]
theorem branchCutIntegral_of_le {p : ℕ} (θ : Fin p → ℝ) {k : ℕ} (hk : p ≤ 2 * k + 1) (s : ℝ) :
    branchCutIntegral θ k s = 0 := by
  simp [branchCutIntegral_def, not_lt_of_ge hk]

private lemma neg_prod_sub_eq {p k : ℕ} (θ : Fin p → ℝ) (hk : 2 * k + 1 < p) (t : ℝ) :
    -(∏ i : Fin p, (θ i - t)) =
      (t - θ ⟨2 * k, by omega⟩) * (θ ⟨2 * k + 1, hk⟩ - t) *
        ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1, (θ i - t) := by
  let i₀ : Fin p := ⟨2 * k, by omega⟩; let i₁ : Fin p := ⟨2 * k + 1, hk⟩
  have hf : (Finset.univ.filter fun i : Fin p ↦ i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1) =
      (Finset.univ.erase i₀).erase i₁ := by ext i; simp [i₀, i₁, Fin.ext_iff]; omega
  have h1 := (Finset.mul_prod_erase Finset.univ (fun i ↦ θ i - t) (Finset.mem_univ i₀)).symm
  have h2 := (Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i ↦ θ i - t)
    (Finset.mem_erase.2 ⟨by simp [i₀, i₁, Fin.ext_iff], Finset.mem_univ i₁⟩)).symm
  rw [h1, h2, ← hf]
  change -((θ i₀ - t) * ((θ i₁ - t) *
    ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1, (θ i - t))) = _; ring

private lemma prod_sub_cos_sin {p k : ℕ} (θ : Fin p → ℝ) (a b v : ℝ) :
    (∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
        (θ i - a * Real.cos v ^ 2 - b * Real.sin v ^ 2)) =
      ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
        (θ i - (a * Real.cos v ^ 2 + b * Real.sin v ^ 2)) :=
  Finset.prod_congr rfl fun _ _ ↦ by ring

private lemma restLowerBound_pos {p k : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hk : 2 * k + 1 < p) :
    0 < (∏ i ∈ Finset.Iio (⟨2 * k, by omega⟩ : Fin p), (θ ⟨2 * k, by omega⟩ - θ i)) *
        (∏ i ∈ Finset.Ioi (⟨2 * k + 1, hk⟩ : Fin p), (θ i - θ ⟨2 * k + 1, hk⟩)) :=
  mul_pos (Finset.prod_pos fun _ hi ↦ sub_pos.2 (hθ (Finset.mem_Iio.1 hi)))
    (Finset.prod_pos fun _ hi ↦ sub_pos.2 (hθ (Finset.mem_Ioi.1 hi)))

private lemma restLowerBound_le_prod {p k : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hk : 2 * k + 1 < p) {t : ℝ} (ht : t ∈ Icc (θ ⟨2 * k, by omega⟩) (θ ⟨2 * k + 1, hk⟩)) :
    (∏ i ∈ Finset.Iio (⟨2 * k, by omega⟩ : Fin p), (θ ⟨2 * k, by omega⟩ - θ i)) *
        (∏ i ∈ Finset.Ioi (⟨2 * k + 1, hk⟩ : Fin p), (θ i - θ ⟨2 * k + 1, hk⟩)) ≤
      ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1, (θ i - t) := by
  have hunion : (Finset.univ.filter fun i : Fin p ↦ i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1) =
      Finset.Iio ⟨2 * k, by omega⟩ ∪ Finset.Ioi ⟨2 * k + 1, hk⟩ := by
    ext i; simp [Fin.lt_def]; omega
  have hdisj : Disjoint (Finset.Iio (⟨2 * k, by omega⟩ : Fin p))
      (Finset.Ioi (⟨2 * k + 1, hk⟩ : Fin p)) := Finset.disjoint_left.2 fun i h1 h2 ↦ by
    have h1' : i < ⟨2 * k, by omega⟩ := Finset.mem_Iio.1 h1
    have h2' : ⟨2 * k + 1, hk⟩ < i := Finset.mem_Ioi.1 h2
    simp only [Fin.lt_def] at h1' h2'; omega
  have hflip : (∏ i ∈ Finset.Iio (⟨2 * k, by omega⟩ : Fin p), (θ i - t)) =
      ∏ i ∈ Finset.Iio (⟨2 * k, by omega⟩ : Fin p), (t - θ i) := by
    rw [show (fun i ↦ θ i - t) = fun i ↦ (-1 : ℝ) * (t - θ i) from funext fun _ ↦ by ring,
      Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Iio, Fin.val_mk, pow_mul, neg_one_sq,
      one_pow, one_mul]
  change _ ≤ ∏ i ∈ Finset.univ.filter _, (θ i - t)
  rw [hunion, Finset.prod_union hdisj, hflip]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun i hi ↦ sub_nonneg.2 (hθ (Finset.mem_Iio.1 hi)).le)
      fun _ _ ↦ by linarith [ht.1])
    (Finset.prod_le_prod₀ (fun i hi ↦ sub_nonneg.2 (hθ (Finset.mem_Ioi.1 hi)).le)
      fun _ _ ↦ by linarith [ht.2])
    (Finset.prod_nonneg fun i hi ↦ sub_nonneg.2 (hθ (Finset.mem_Ioi.1 hi)).le)
    (Finset.prod_nonneg fun i hi ↦ sub_nonneg.2 ((hθ (Finset.mem_Iio.1 hi)).le.trans ht.1))

private lemma rest_prod_pos_of_mem_Icc {p k : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hk : 2 * k + 1 < p) {t : ℝ} (ht : t ∈ Icc (θ ⟨2 * k, by omega⟩) (θ ⟨2 * k + 1, hk⟩)) :
    0 < ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1, (θ i - t) :=
  lt_of_lt_of_le (restLowerBound_pos hθ hk) (restLowerBound_le_prod hθ hk ht)

private lemma mem_Icc_cos_sin_comb {a b : ℝ} (hab : a ≤ b) (v : ℝ) :
    a * Real.cos v ^ 2 + b * Real.sin v ^ 2 ∈ Icc a b := by
  have h1s : Real.cos v ^ 2 = 1 - Real.sin v ^ 2 := by linarith [Real.sin_sq_add_cos_sq v]
  have := sq_nonneg (Real.sin v); have := Real.sin_sq_le_one v
  rw [h1s]; constructor <;> nlinarith

private lemma integrableOn_weighted_branchCut_Ioo {p k : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hk : 2 * k + 1 < p) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (θ ⟨2 * k, by omega⟩) (θ ⟨2 * k + 1, hk⟩))) :
    IntegrableOn (fun t : ℝ ↦ φ t / Real.sqrt (-∏ i : Fin p, (θ i - t)))
      (Ioo (θ ⟨2 * k, by omega⟩) (θ ⟨2 * k + 1, hk⟩)) := by
  let a := θ ⟨2 * k, by omega⟩; let b := θ ⟨2 * k + 1, hk⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  set L := (∏ i ∈ Finset.Iio (⟨2 * k, by omega⟩ : Fin p), (a - θ i)) *
    (∏ i ∈ Finset.Ioi (⟨2 * k + 1, hk⟩ : Fin p), (θ i - b))
  have hL : 0 < L := restLowerBound_pos hθ hk
  refine (((TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub (a := a) (b := b)).1.mono_set
    Ioo_subset_Ioc_self).const_mul (M / Real.sqrt L)).mono'
    (((hφ.mono Ioo_subset_Icc_self).div (Continuous.continuousOn (by fun_prop)) fun t ht ↦
      (Real.sqrt_pos.2 (by
        rw [neg_prod_sub_eq θ hk t]
        exact mul_pos (mul_pos (sub_pos.2 ht.1) (sub_pos.2 ht.2))
          (rest_prod_pos_of_mem_Icc hθ hk (Ioo_subset_Icc_self ht)))).ne').aestronglyMeasurable
      measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hquad : 0 < (t - a) * (b - t) := mul_pos (sub_pos.2 ht.1) (sub_pos.2 ht.2)
  have hden_ge : Real.sqrt ((t - a) * (b - t)) * Real.sqrt L ≤
      Real.sqrt (-∏ i : Fin p, (θ i - t)) := by
    rw [neg_prod_sub_eq θ hk t, Real.sqrt_mul hquad.le]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (restLowerBound_le_prod hθ hk (Ioo_subset_Icc_self ht)))
      (Real.sqrt_nonneg _)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    show (M / Real.sqrt L) * (1 / Real.sqrt ((t - a) * (b - t))) =
      M / (Real.sqrt ((t - a) * (b - t)) * Real.sqrt L) by ring]
  exact div_le_div₀ ((norm_nonneg (φ t)).trans (hM t (Ioo_subset_Icc_self ht)))
    (by simpa [Real.norm_eq_abs] using hM t (Ioo_subset_Icc_self ht))
    (mul_pos (Real.sqrt_pos.2 hquad) (Real.sqrt_pos.2 hL)) hden_ge

private lemma weighted_branchCut_eq_unit_interval {p k : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hk : 2 * k + 1 < p) (φ : ℝ → ℝ) :
    (∫ t in Ioo (θ ⟨2 * k, by omega⟩) (θ ⟨2 * k + 1, hk⟩),
        φ t / Real.sqrt (-∏ i : Fin p, (θ i - t))) =
      ∫ u in (0 : ℝ)..1,
        φ (θ ⟨2 * k, by omega⟩ + u * (θ ⟨2 * k + 1, hk⟩ - θ ⟨2 * k, by omega⟩)) /
          Real.sqrt (u * (1 - u) *
            ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
              (θ i - θ ⟨2 * k, by omega⟩ -
                u * (θ ⟨2 * k + 1, hk⟩ - θ ⟨2 * k, by omega⟩))) := by
  let a := θ ⟨2 * k, by omega⟩; let b := θ ⟨2 * k + 1, hk⟩; let α := b - a
  have hα : 0 < α := sub_pos.2 (hθ (by simp [Fin.lt_def]))
  have hsub := intervalIntegral.integral_comp_mul_add
    (f := fun t ↦ φ t / Real.sqrt (-∏ i : Fin p, (θ i - t))) (a := 0) (b := 1) hα.ne' a
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul, α] at hsub
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : a ≤ b),
    show (∫ t in a..b, φ t / Real.sqrt (-∏ i : Fin p, (θ i - t))) =
      α * ∫ u in (0 : ℝ)..1, φ (α * u + a) / Real.sqrt (-∏ i : Fin p, (θ i - (α * u + a))) by
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul],
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  have hprod : -∏ i : Fin p, (θ i - (α * u + a)) =
      α ^ 2 * (u * (1 - u) * ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
        (θ i - a - u * α)) := by
    rw [neg_prod_sub_eq θ hk (α * u + a),
      Finset.prod_congr rfl (f := fun i ↦ θ i - (α * u + a))
        (g := fun i ↦ θ i - a - u * α) fun _ _ ↦ by ring]
    change ((α * u + a - a) * (b - (α * u + a))) * _ = (b - a) ^ 2 * _
    ring
  rw [hprod, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le,
    show α * u + a = a + u * α by ring, ← mul_div_assoc, mul_div_mul_left _ _ hα.ne']

private lemma weighted_unit_interval_eq_trig {p k : ℕ} {θ : Fin p → ℝ} (hk : 2 * k + 1 < p)
    (φ : ℝ → ℝ) :
    (∫ u in (0 : ℝ)..1,
        φ (θ ⟨2 * k, by omega⟩ + u * (θ ⟨2 * k + 1, hk⟩ - θ ⟨2 * k, by omega⟩)) /
          Real.sqrt (u * (1 - u) *
            ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
              (θ i - θ ⟨2 * k, by omega⟩ -
                u * (θ ⟨2 * k + 1, hk⟩ - θ ⟨2 * k, by omega⟩)))) =
      2 * ∫ v in (0 : ℝ)..(Real.pi / 2),
        φ (θ ⟨2 * k, by omega⟩ * Real.cos v ^ 2 + θ ⟨2 * k + 1, hk⟩ * Real.sin v ^ 2) /
          Real.sqrt (∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
            (θ i - θ ⟨2 * k, by omega⟩ * Real.cos v ^ 2 -
              θ ⟨2 * k + 1, hk⟩ * Real.sin v ^ 2)) := by
  let a := θ ⟨2 * k, by omega⟩; let b := θ ⟨2 * k + 1, hk⟩
  let g : ℝ → ℝ := fun u ↦ φ (a + u * (b - a)) /
    Real.sqrt (u * (1 - u) * ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
      (θ i - a - u * (b - a)))
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := Real.pi / 2)
    (g := g) (f := fun v ↦ Real.sin v ^ 2) (f' := fun v ↦ 2 * Real.sin v * Real.cos v)
    (Continuous.continuousOn (by fun_prop))
    (fun v _ ↦ by
      have hd : HasDerivAt (fun x ↦ Real.sin x ^ 2) (2 * Real.sin v ^ 1 * Real.cos v) v :=
        (hasDerivAt_pow 2 (Real.sin v)).comp v (Real.hasDerivAt_sin v)
      simpa [pow_one, mul_assoc] using hd)
    (fun v hv ↦ by
      rw [min_eq_left hpi2, max_eq_right hpi2] at hv
      exact mul_nonneg (mul_nonneg zero_le_two (Real.sin_pos_of_mem_Ioo
        ⟨hv.1, by linarith [hv.2, Real.pi_pos]⟩).le)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hv.1, Real.pi_pos], hv.2⟩).le)
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.sin_pi_div_two, one_pow] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hpi2,
    intervalIntegral.integral_of_le hpi2, ← restrict_Ioo_eq_restrict_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
  have hsin_pos : 0 < Real.sin v :=
    Real.sin_pos_of_mem_Ioo ⟨hv.1, by linarith [hv.2, Real.pi_pos]⟩
  have hcos_pos : 0 < Real.cos v :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hv.1, Real.pi_pos], hv.2⟩
  have h1s : 1 - Real.sin v ^ 2 = Real.cos v ^ 2 := by linarith [Real.sin_sq_add_cos_sq v]
  have harg : a + Real.sin v ^ 2 * (b - a) = a * Real.cos v ^ 2 + b * Real.sin v ^ 2 := by
    rw [← h1s]; ring
  have hden : Real.sin v ^ 2 * (1 - Real.sin v ^ 2) *
        ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1, (θ i - a - Real.sin v ^ 2 * (b - a)) =
      (Real.sin v * Real.cos v) ^ 2 *
        ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
          (θ i - a * Real.cos v ^ 2 - b * Real.sin v ^ 2) := by
    have hprod : (∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
          (θ i - a - Real.sin v ^ 2 * (b - a))) =
        ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
          (θ i - a * Real.cos v ^ 2 - b * Real.sin v ^ 2) :=
      Finset.prod_congr rfl fun _ _ ↦ by rw [sub_sub, harg, ← sub_sub]
    rw [h1s, hprod]; ring
  dsimp only [Function.comp_apply, g]
  rw [hden, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hsin_pos hcos_pos).le, harg]
  set N := φ (a * Real.cos v ^ 2 + b * Real.sin v ^ 2)
  set D := Real.sqrt (∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
    (θ i - a * Real.cos v ^ 2 - b * Real.sin v ^ 2))
  field_simp [hsin_pos.ne', hcos_pos.ne']

/-- Integrability of the bounded branch-cut integrand on `Ioo (θ_{2k}) (θ_{2k+1})`. -/
theorem integrableOn_branchCutIntegral_Ioo {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) / Real.sqrt (-∏ i : Fin p, (θ i - t)))
      (Ioo (θ ⟨2 * k, by omega⟩) (θ ⟨2 * k + 1, hk⟩)) :=
  integrableOn_weighted_branchCut_Ioo hθ hk (Continuous.continuousOn (by fun_prop))

/-- Unit-interval `[0, 1]` reparametrization of `branchCutIntegral` (`eqn:uni:repar`, first
identity). -/
theorem branchCutIntegral_eq_unit_interval {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) :
    branchCutIntegral θ k s =
      Real.exp (-s * θ ⟨2 * k, by omega⟩) *
        ∫ u in (0 : ℝ)..1,
          Real.exp (-s * u * (θ ⟨2 * k + 1, hk⟩ - θ ⟨2 * k, by omega⟩)) /
            Real.sqrt (u * (1 - u) *
              ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
                (θ i - θ ⟨2 * k, by omega⟩ -
                  u * (θ ⟨2 * k + 1, hk⟩ - θ ⟨2 * k, by omega⟩))) := by
  rw [branchCutIntegral_of_lt θ hk s,
    weighted_branchCut_eq_unit_interval hθ hk (fun t ↦ Real.exp (-s * t)),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [mul_div_assoc', ← Real.exp_add]; congr 2; ring

/-- Trigonometric `[0, π / 2]` reparametrization of `branchCutIntegral` (`eqn:uni:repar`,
second identity). -/
theorem branchCutIntegral_eq_trig {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) :
    branchCutIntegral θ k s =
      2 * Real.exp (-s * θ ⟨2 * k, by omega⟩) *
        ∫ v in (0 : ℝ)..(Real.pi / 2),
          Real.exp (-s * (θ ⟨2 * k + 1, hk⟩ - θ ⟨2 * k, by omega⟩) * Real.sin v ^ 2) /
            Real.sqrt (∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
              (θ i - θ ⟨2 * k, by omega⟩ * Real.cos v ^ 2 -
                θ ⟨2 * k + 1, hk⟩ * Real.sin v ^ 2)) := by
  rw [branchCutIntegral_of_lt θ hk s,
    weighted_branchCut_eq_unit_interval hθ hk (fun t ↦ Real.exp (-s * t)),
    weighted_unit_interval_eq_trig hk (fun t ↦ Real.exp (-s * t)),
    mul_assoc, ← intervalIntegral.integral_const_mul (Real.exp (-s * θ ⟨2 * k, by omega⟩))]
  refine congrArg (2 * ·) (intervalIntegral.integral_congr fun v _ ↦ ?_)
  have hsc : Real.cos v ^ 2 = 1 - Real.sin v ^ 2 := by linarith [Real.sin_sq_add_cos_sq v]
  rw [mul_div_assoc', ← Real.exp_add]; congr 2; rw [hsc]; ring

/-- Strict positivity of `branchCutIntegral θ k s` when `θ` is strictly increasing and
`2 * k + 1 < p`. -/
theorem branchCutIntegral_pos {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) : 0 < branchCutIntegral θ k s := by
  rw [branchCutIntegral_eq_trig hθ hk s]
  refine mul_pos (mul_pos two_pos (Real.exp_pos _)) ?_
  have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
  have hpos : ∀ v : ℝ,
      0 < Real.exp (-s * (θ ⟨2 * k + 1, hk⟩ - θ ⟨2 * k, by omega⟩) * Real.sin v ^ 2) /
        Real.sqrt (∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
          (θ i - θ ⟨2 * k, by omega⟩ * Real.cos v ^ 2 -
            θ ⟨2 * k + 1, hk⟩ * Real.sin v ^ 2)) := fun v ↦ by
    rw [prod_sub_cos_sin]
    exact div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (rest_prod_pos_of_mem_Icc hθ hk
      (mem_Icc_cos_sin_comb (hθ (by simp [Fin.lt_def])).le v)))
  exact intervalIntegral.integral_pos hpi2
    (ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun v _ h0 ↦
      by have h1 := hpos v; simp only [h0, div_zero] at h1; exact lt_irrefl 0 h1)
    (fun v _ ↦ (hpos v).le) ⟨0, left_mem_Icc.2 hpi2.le, hpos 0⟩

end BoundedBranchCut

/-! ### 2. Type-1 Coalescence Limit (`eqn:uni:onepair`) and Printed-Formula Disproofs -/

section CoalescenceLimit

private lemma strictMono_update_right {p k : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hk : 2 * k + 1 < p) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_lt : δ < θ ⟨2 * k + 1, hk⟩ - θ ⟨2 * k, by omega⟩) :
    StrictMono (Function.update θ ⟨2 * k + 1, hk⟩ (θ ⟨2 * k, by omega⟩ + δ)) := by
  let i₀ : Fin p := ⟨2 * k, by omega⟩; let i₁ : Fin p := ⟨2 * k + 1, hk⟩
  intro i j hij
  by_cases hi : i = i₁
  · subst hi; rw [Function.update_self, Function.update_of_ne hij.ne']; linarith [hθ hij]
  · by_cases hj : j = i₁
    · subst hj; rw [Function.update_of_ne hi, Function.update_self]
      have hle : i ≤ i₀ := by change i.val ≤ 2 * k; have : i.val < 2 * k + 1 := hij; omega
      linarith [hθ.monotone hle]
    · rw [Function.update_of_ne hi, Function.update_of_ne hj]; exact hθ hij

/-- Sharp Type-1 coalescence limit for `branchCutIntegral` as `θ_{2k+1} → θ_{2k}⁺`:
the limit equals `π * exp (-s * θ_{2k}) / √(∏_{i ∉ {2k, 2k+1}} (θ i - θ_{2k}))`. -/
theorem tendsto_branchCutIntegral_onepair {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) :
    Tendsto
      (fun δ : ℝ ↦
        branchCutIntegral (Function.update θ ⟨2 * k + 1, hk⟩ (θ ⟨2 * k, by omega⟩ + δ)) k s)
      (𝓝[>] 0)
      (𝓝 (Real.pi * Real.exp (-s * θ ⟨2 * k, by omega⟩) /
        Real.sqrt (∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
          (θ i - θ ⟨2 * k, by omega⟩)))) := by
  let i₀ : Fin p := ⟨2 * k, by omega⟩; let i₁ : Fin p := ⟨2 * k + 1, hk⟩
  let a := θ i₀; let b := θ i₁; let α := b - a
  have hα : 0 < α := sub_pos.2 (hθ (by simp [i₀, i₁, Fin.lt_def]))
  let L := (∏ i ∈ Finset.Iio i₀, (a - θ i)) * (∏ i ∈ Finset.Ioi i₁, (θ i - b))
  have hL : 0 < L := restLowerBound_pos hθ hk
  let F : ℝ → ℝ → ℝ := fun δ v ↦ Real.exp (-s * δ * Real.sin v ^ 2) /
    Real.sqrt (∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1, (θ i - a - δ * Real.sin v ^ 2))
  let f₀ : ℝ → ℝ := fun _ ↦
    1 / Real.sqrt (∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1, (θ i - a))
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hmem : Ioo (0 : ℝ) α ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hα
  have h_pt_icc : ∀ {δ : ℝ}, δ ∈ Ioo (0 : ℝ) α → ∀ v : ℝ, a + δ * Real.sin v ^ 2 ∈ Icc a b :=
    fun hδ v ↦ by
      have := sq_nonneg (Real.sin v); have := Real.sin_sq_le_one v
      constructor <;> nlinarith [hδ.1, hδ.2]
  have h_prod_eq : ∀ δ v : ℝ,
      (∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1, (θ i - a - δ * Real.sin v ^ 2)) =
        ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1, (θ i - (a + δ * Real.sin v ^ 2)) :=
    fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by ring
  have hF_eq : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      branchCutIntegral (Function.update θ i₁ (a + δ)) k s =
        2 * Real.exp (-s * a) * ∫ v in (0 : ℝ)..(Real.pi / 2), F δ v := by
    filter_upwards [hmem] with δ hδ
    rw [branchCutIntegral_eq_trig (strictMono_update_right hθ hk hδ.1 hδ.2) hk s,
      Function.update_of_ne (by simp [i₀, i₁, Fin.ext_iff] : i₀ ≠ i₁), Function.update_self]
    refine congrArg ((2 * Real.exp (-s * a)) * ·) (intervalIntegral.integral_congr fun v _ ↦ ?_)
    have hprod_eq : (∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
          (Function.update θ i₁ (a + δ) i - θ i₀ * Real.cos v ^ 2 - (a + δ) * Real.sin v ^ 2)) =
        ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1, (θ i - a - δ * Real.sin v ^ 2) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (fun heq ↦
        (Finset.mem_filter.1 hi).2.2 (by simp [heq, show i₁.val = 2 * k + 1 from rfl]))]
      change θ i - a * Real.cos v ^ 2 - (a + δ) * Real.sin v ^ 2 = θ i - a - δ * Real.sin v ^ 2
      linear_combination -a * (Real.cos_sq_add_sin_sq v)
    dsimp only [F]
    rw [show (a + δ) - θ i₀ = δ by dsimp [a]; ring, hprod_eq]
  have hint_lim : Tendsto (fun δ : ℝ ↦ ∫ v in (0 : ℝ)..(Real.pi / 2), F δ v)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ v in (0 : ℝ)..(Real.pi / 2), f₀ v)) := by
    simp_rw [intervalIntegral.integral_of_le hpi2]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ Real.exp (|s| * α) / Real.sqrt L) ?_ ?_ (integrableOn_const (by simp)) ?_
    · filter_upwards [hmem] with δ hδ
      refine (ContinuousOn.div (Continuous.continuousOn (by fun_prop))
        (Continuous.continuousOn (by fun_prop))
        fun v _ ↦ (Real.sqrt_pos.2 ?_).ne').aestronglyMeasurable measurableSet_Ioc
      rw [h_prod_eq]; exact rest_prod_pos_of_mem_Icc hθ hk (h_pt_icc hδ v)
    · filter_upwards [hmem] with δ hδ
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v _
      have h1 : -s * (δ * Real.sin v ^ 2) ≤ |s| * (δ * Real.sin v ^ 2) :=
        mul_le_mul_of_nonneg_right (neg_le_abs s) (mul_nonneg hδ.1.le (sq_nonneg _))
      have h2 : |s| * (δ * Real.sin v ^ 2) ≤ |s| * α := mul_le_mul_of_nonneg_left
        (by have := Real.sin_sq_le_one v; nlinarith [hδ.1, hδ.2]) (abs_nonneg s)
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))]
      exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith))
        (Real.sqrt_pos.2 hL) (Real.sqrt_le_sqrt
          (by rw [h_prod_eq]; exact restLowerBound_le_prod hθ hk (h_pt_icc hδ v)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v _
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have hcont : ContinuousAt (fun δ : ℝ ↦ F δ v) 0 := ContinuousAt.div
        (Continuous.continuousAt (by fun_prop)) (Continuous.continuousAt (by fun_prop)) (by
          simpa [F] using (Real.sqrt_pos.2 (rest_prod_pos_of_mem_Icc hθ hk
            (left_mem_Icc.2 (sub_pos.1 hα).le))).ne')
      simpa [F, f₀] using hcont.tendsto
  have hlim_val : 2 * Real.exp (-s * a) * ∫ v in (0 : ℝ)..(Real.pi / 2), f₀ v =
      Real.pi * Real.exp (-s * a) /
        Real.sqrt (∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1, (θ i - a)) := by
    dsimp only [f₀]; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  exact Tendsto.congr' (EventuallyEq.symm hF_eq)
    (hlim_val ▸ hint_lim.const_mul (2 * Real.exp (-s * a)))

/-- Positivity of the sharp Type-1 coalescence limit. -/
theorem onepair_limit_pos {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) :
    0 < Real.pi * Real.exp (-s * θ ⟨2 * k, by omega⟩) /
      Real.sqrt (∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
        (θ i - θ ⟨2 * k, by omega⟩)) :=
  div_pos (mul_pos Real.pi_pos (Real.exp_pos _)) (Real.sqrt_pos.2
    (rest_prod_pos_of_mem_Icc hθ hk (left_mem_Icc.2 (hθ (by simp [Fin.lt_def])).le)))

/-- Disproof of the printed denominator in `eqn:uni:onepair`
(`Univariate_integral_reduced.tex:742`) in `ℝ` for `p = 4, k = 1` (`r = 2`). -/
theorem eq_nine_printed_denom_eq_zero {θ : Fin 4 → ℝ} (hθ : StrictMono θ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∏ i : Fin 4 with i.val ≠ 2 ∧ i.val ≠ 3, Real.sqrt (θ i - (θ 2 + δ))) = 0 :=
  Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ 0, by decide⟩)
    (Real.sqrt_eq_zero_of_nonpos (by linarith [hθ (by decide : (0 : Fin 4) < 2)]))

/-- Formal disproof of printed `eqn:uni:onepair` (`Univariate_integral_reduced.tex:742`) in `ℝ`
at `p = 4, k = 1`: the printed RHS evaluates to `0`, whereas the actual limit is positive. -/
theorem eq_nine_printed_rhs_refuted {θ : Fin 4 → ℝ} (hθ : StrictMono θ) (s : ℝ) :
    ¬ Tendsto
      (fun δ : ℝ ↦ branchCutIntegral (Function.update θ 3 (θ 2 + δ)) 1 s)
      (𝓝[>] 0)
      (𝓝 (Real.pi * Real.exp (-s * θ 2) /
        ∏ i : Fin 4 with i.val ≠ 2 ∧ i.val ≠ 3, Real.sqrt (θ i - θ 2))) := by
  intro hbad
  have heq := tendsto_nhds_unique
    (tendsto_branchCutIntegral_onepair hθ (k := 1) (by omega) s) hbad
  have hden0 : (∏ i : Fin 4 with i.val ≠ 2 ∧ i.val ≠ 3, Real.sqrt (θ i - θ 2)) = 0 := by
    simpa using eq_nine_printed_denom_eq_zero hθ (le_refl 0)
  rw [hden0, div_zero] at heq
  exact (onepair_limit_pos hθ (k := 1) (by omega) s).ne' heq

/-- Concrete standing-hypothesis disproof of printed `eqn:uni:onepair` at `p = 4, k = 1`,
`θ = ![1, 2, 3, 4]`, `s = 1`. -/
theorem eq_nine_printed_refuted_concrete :
    let θ : Fin 4 → ℝ := ![1, 2, 3, 4]
    (∀ i, 0 < θ i) ∧ StrictMono θ ∧ 0 < (1 : ℝ) ∧
      ¬ Tendsto
        (fun δ : ℝ ↦ branchCutIntegral (Function.update θ 3 (θ 2 + δ)) 1 1)
        (𝓝[>] 0)
        (𝓝 (Real.pi * Real.exp (-1 * θ 2) /
          ∏ i : Fin 4 with i.val ≠ 2 ∧ i.val ≠ 3, Real.sqrt (θ i - θ 2))) := by
  let θ : Fin 4 → ℝ := ![1, 2, 3, 4]
  have hθ_mono : StrictMono θ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [θ]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num [θ], hθ_mono, one_pos,
    eq_nine_printed_rhs_refuted hθ_mono 1⟩

/-- Complex principal-branch sign discrepancy in printed `eqn:uni:onepair` at `p = 4, k = 1`. -/
theorem eq_nine_complex_sqrt_sign_mismatch {θ : Fin 4 → ℝ} (hθ : StrictMono θ) (s : ℝ) :
    (∏ i : Fin 4 with i.val ≠ 2 ∧ i.val ≠ 3, ((θ i - θ 2 : ℂ) ^ (1 / 2 : ℂ))) =
        -((Real.sqrt (∏ i : Fin 4 with i.val ≠ 2 ∧ i.val ≠ 3, (θ i - θ 2)) : ℝ) : ℂ) ∧
      ((Real.pi * Real.exp (-s * θ 2) : ℝ) : ℂ) /
          (∏ i : Fin 4 with i.val ≠ 2 ∧ i.val ≠ 3, ((θ i - θ 2 : ℂ) ^ (1 / 2 : ℂ))) =
        -((Real.pi * Real.exp (-s * θ 2) /
          Real.sqrt (∏ i : Fin 4 with i.val ≠ 2 ∧ i.val ≠ 3, (θ i - θ 2)) : ℝ) : ℂ) := by
  have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ i.val ≠ 2 ∧ i.val ≠ 3) = {0, 1} := by decide
  have hcpow_neg : ∀ {x : ℝ}, x < 0 → (x : ℂ) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (-x) : ℝ) : ℂ) * Complex.I := fun {x} hx ↦ by
    rw [Complex.ofReal_cpow_of_nonpos hx.le (1 / 2 : ℂ),
      show (-(x : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (-x) : ℝ) : ℂ) by
        simpa [Real.sqrt_eq_rpow] using (Complex.ofReal_cpow (neg_pos.2 hx).le (1 / 2 : ℝ)).symm,
      show Complex.exp (Real.pi * Complex.I * (1 / 2 : ℂ)) = Complex.I by
        rw [show Real.pi * Complex.I * (1 / 2 : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by ring,
          Complex.exp_mul_I]; simp]
  have h02 : θ 0 - θ 2 < 0 := sub_neg.2 (hθ (by decide : (0 : Fin 4) < 2))
  have hprod_c : (∏ i : Fin 4 with i.val ≠ 2 ∧ i.val ≠ 3, ((θ i - θ 2 : ℂ) ^ (1 / 2 : ℂ))) =
      -((Real.sqrt (∏ i : Fin 4 with i.val ≠ 2 ∧ i.val ≠ 3, (θ i - θ 2)) : ℝ) : ℂ) := by
    rw [hfilt, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1),
      Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1),
      show (θ 0 - θ 2 : ℂ) = ((θ 0 - θ 2 : ℝ) : ℂ) from by push_cast; rfl,
      show (θ 1 - θ 2 : ℂ) = ((θ 1 - θ 2 : ℝ) : ℂ) from by push_cast; rfl,
      hcpow_neg h02, hcpow_neg (sub_neg.2 (hθ (by decide : (1 : Fin 4) < 2)))]
    have hmul : Real.sqrt (-(θ 0 - θ 2)) * Real.sqrt (-(θ 1 - θ 2)) =
        Real.sqrt ((θ 0 - θ 2) * (θ 1 - θ 2)) := by
      rw [← Real.sqrt_mul (neg_pos.2 h02).le]; ring_nf
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, hmul, Complex.I_mul_I]; ring
  exact ⟨hprod_c, by rw [hprod_c, div_neg, ← Complex.ofReal_div]⟩

end CoalescenceLimit

/-! ### 3. Unbounded Branch-Cut Reduction (`§2.1`, Odd `p`) -/

section UnboundedBranchCut

/-- Unbounded branch-cut integral for odd `p = 2 * k + 1`:
`∫ t in Ioi (θ_{2k}), exp (-s * t) / √(-∏ i, (θ i - t))`. -/
def unboundedBranchCutIntegral {k : ℕ} (θ : Fin (2 * k + 1) → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Ioi (θ (Fin.last (2 * k))),
    Real.exp (-s * t) / Real.sqrt (-∏ i : Fin (2 * k + 1), (θ i - t))

/-- Unfolding lemma for `unboundedBranchCutIntegral`. -/
theorem unboundedBranchCutIntegral_def {k : ℕ} (θ : Fin (2 * k + 1) → ℝ) (s : ℝ) :
    unboundedBranchCutIntegral θ s =
      ∫ t in Ioi (θ (Fin.last (2 * k))),
        Real.exp (-s * t) / Real.sqrt (-∏ i : Fin (2 * k + 1), (θ i - t)) := by
  rw [unboundedBranchCutIntegral]

private lemma unbounded_rest_pos {k : ℕ} {θ : Fin (2 * k + 1) → ℝ} (hθ : StrictMono θ) :
    0 < ∏ i : Fin (2 * k + 1) with i ≠ Fin.last (2 * k), (θ (Fin.last (2 * k)) - θ i) :=
  Finset.prod_pos fun i hi ↦
    sub_pos.2 (hθ (lt_of_le_of_ne (Fin.le_last i) (Finset.mem_filter.1 hi).2))

private lemma unbounded_rest_le {k : ℕ} {θ : Fin (2 * k + 1) → ℝ} (hθ : StrictMono θ)
    {v : ℝ} (hv : 0 ≤ v) :
    (∏ i : Fin (2 * k + 1) with i ≠ Fin.last (2 * k), (θ (Fin.last (2 * k)) - θ i)) ≤
      ∏ i : Fin (2 * k + 1) with i ≠ Fin.last (2 * k), (θ (Fin.last (2 * k)) - θ i + v) :=
  Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.2 (hθ.monotone (Fin.le_last i)))
    (fun _ _ ↦ by linarith)

private lemma unbounded_integrand_repar_pointwise {k : ℕ} (θ : Fin (2 * k + 1) → ℝ) (s : ℝ)
    {u : ℝ} (hu : 0 < u) :
    (2 * u) • (Real.exp (-s * (θ (Fin.last (2 * k)) + u ^ 2)) /
        Real.sqrt (-∏ i : Fin (2 * k + 1), (θ i - (θ (Fin.last (2 * k)) + u ^ 2)))) =
      (2 * Real.exp (-s * θ (Fin.last (2 * k)))) *
        (Real.exp (-s * u ^ 2) /
          Real.sqrt (∏ i : Fin (2 * k + 1) with i ≠ Fin.last (2 * k),
            (θ (Fin.last (2 * k)) - θ i + u ^ 2))) := by
  let last : Fin (2 * k + 1) := Fin.last (2 * k); let a := θ last
  have herase : Finset.univ.erase last = Finset.univ.filter (· ≠ last) := by
    ext i; simp [Finset.mem_erase, and_comm]
  have hprod : -∏ i : Fin (2 * k + 1), (θ i - (a + u ^ 2)) =
      u ^ 2 * ∏ i : Fin (2 * k + 1) with i ≠ last, (a - θ i + u ^ 2) := by
    rw [(Finset.mul_prod_erase Finset.univ (fun i ↦ θ i - (a + u ^ 2))
        (Finset.mem_univ last)).symm,
      show ∏ i ∈ Finset.univ.erase last, (θ i - (a + u ^ 2)) =
          ∏ i ∈ Finset.univ.erase last, (a - θ i + u ^ 2) by
        rw [show (fun i ↦ θ i - (a + u ^ 2)) = fun i ↦ (-1 : ℝ) * (a - θ i + u ^ 2) from
            funext fun _ ↦ by ring, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_fin,
          show 2 * k + 1 - 1 = 2 * k by omega, pow_mul, neg_one_sq, one_pow, one_mul],
      herase]
    change -((θ last - (a + u ^ 2)) * ∏ i : Fin (2 * k + 1) with i ≠ last, (a - θ i + u ^ 2)) = _
    dsimp only [a]; ring
  have hexp : Real.exp (-s * (a + u ^ 2)) = Real.exp (-s * a) * Real.exp (-s * u ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [smul_eq_mul]
  change (2 * u) * (Real.exp (-s * (a + u ^ 2)) /
      Real.sqrt (-∏ i : Fin (2 * k + 1), (θ i - (a + u ^ 2)))) = _
  rw [hprod, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.le, hexp]
  field_simp [hu.ne']; dsimp only [a, last]

/-- Integrability of the reparametrized unbounded Gaussian-type integrand on `Ioi 0`. -/
theorem integrableOn_unboundedBranchCutRepar {k : ℕ} {θ : Fin (2 * k + 1) → ℝ}
    (hθ : StrictMono θ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn
      (fun u : ℝ ↦ Real.exp (-s * u ^ 2) /
        Real.sqrt (∏ i : Fin (2 * k + 1) with i ≠ Fin.last (2 * k),
          (θ (Fin.last (2 * k)) - θ i + u ^ 2)))
      (Ioi 0) := by
  let L := ∏ i : Fin (2 * k + 1) with i ≠ Fin.last (2 * k), (θ (Fin.last (2 * k)) - θ i)
  have hL : 0 < L := unbounded_rest_pos hθ
  refine (((integrable_exp_neg_mul_sq hs).integrableOn).const_mul (Real.sqrt L)⁻¹).mono'
    ((ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun u _ ↦
      (Real.sqrt_pos.2 (lt_of_lt_of_le hL
        (unbounded_rest_le hθ (sq_nonneg u)))).ne').aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)),
    show (Real.sqrt L)⁻¹ * Real.exp (-s * u ^ 2) = Real.exp (-s * u ^ 2) / Real.sqrt L by ring]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.2 hL)
    (Real.sqrt_le_sqrt (unbounded_rest_le hθ (sq_nonneg u)))

/-- Integrability of the unbounded branch-cut integrand on `Ioi (θ (Fin.last (2 * k)))`. -/
theorem integrableOn_unboundedBranchCutIntegral {k : ℕ} {θ : Fin (2 * k + 1) → ℝ}
    (hθ : StrictMono θ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) / Real.sqrt (-∏ i : Fin (2 * k + 1), (θ i - t)))
      (Ioi (θ (Fin.last (2 * k)))) := by
  let a := θ (Fin.last (2 * k))
  have him : (fun u : ℝ ↦ a + u ^ 2) '' Ioi 0 = Ioi a := by
    ext t; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, _, he⟩ ↦ by nlinarith, fun ht ↦ ⟨Real.sqrt (t - a),
      Real.sqrt_pos.2 (sub_pos.2 ht), by rw [Real.sq_sqrt (sub_pos.2 ht).le]; ring⟩⟩
  rw [← him]
  refine (MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    (f := fun u : ℝ ↦ a + u ^ 2) (f' := fun u ↦ 2 * u) (s := Ioi 0) measurableSet_Ioi
    (fun u _ ↦ by simpa using ((hasDerivAt_pow 2 u).const_add a).hasDerivWithinAt)
    (fun _ hu _ hv huv ↦ by nlinarith [hu.out, hv.out])
    (g := fun t : ℝ ↦ Real.exp (-s * t) / Real.sqrt (-∏ i : Fin (2 * k + 1), (θ i - t)))).2 ?_
  refine ((integrableOn_unboundedBranchCutRepar hθ hs).const_mul (2 * Real.exp (-s * a))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact (unbounded_integrand_repar_pointwise θ s hu).symm

/-- Unbounded branch-cut reparametrization (`eqn:uni:repar:inf`,
`Univariate_integral_reduced.tex:781`) for odd `p = 2 * k + 1` and `0 < s`. -/
theorem unboundedBranchCutIntegral_eq {k : ℕ} {θ : Fin (2 * k + 1) → ℝ}
    (hθ : StrictMono θ) {s : ℝ} (hs : 0 < s) :
    unboundedBranchCutIntegral θ s =
      2 * Real.exp (-s * θ (Fin.last (2 * k))) *
        ∫ u in Ioi (0 : ℝ),
          Real.exp (-s * u ^ 2) /
            Real.sqrt (∏ i : Fin (2 * k + 1) with i ≠ Fin.last (2 * k),
              (θ (Fin.last (2 * k)) - θ i + u ^ 2)) := by
  let a := θ (Fin.last (2 * k))
  let g : ℝ → ℝ := fun t ↦ Real.exp (-s * t) / Real.sqrt (-∏ i : Fin (2 * k + 1), (θ i - t))
  let h : ℝ → ℝ := fun u ↦ Real.exp (-s * u ^ 2) /
    Real.sqrt (∏ i : Fin (2 * k + 1) with i ≠ Fin.last (2 * k), (a - θ i + u ^ 2))
  have h_eq : ∀ᶠ R : ℝ in atTop,
      (∫ t in a..(a + R ^ 2), g t) = 2 * Real.exp (-s * a) * ∫ u in (0 : ℝ)..R, h u := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := R)
      (g := g) (f := fun u : ℝ ↦ a + u ^ 2) (f' := fun u : ℝ ↦ 2 * u)
      (Continuous.continuousOn (by fun_prop))
      (fun u _ ↦ by simpa using (hasDerivAt_pow 2 u).const_add a)
      (fun _ hu ↦ by
        rw [min_eq_left hR, max_eq_right hR] at hu; exact mul_nonneg zero_le_two hu.1.le)
    rw [show (0 : ℝ) ^ 2 = 0 from by norm_num, add_zero] at hsub
    rw [← hsub, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hR,
      intervalIntegral.integral_of_le hR, ← restrict_Ioo_eq_restrict_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hpt := unbounded_integrand_repar_pointwise θ s hu.1
    dsimp only [smul_eq_mul] at hpt; dsimp only [Function.comp_apply, g, h, a]; linarith
  refine tendsto_nhds_unique ?_ (((intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_unboundedBranchCutRepar hθ hs) tendsto_id).const_mul
    (2 * Real.exp (-s * a))).congr' (EventuallyEq.symm h_eq))
  rw [unboundedBranchCutIntegral_def]
  exact intervalIntegral_tendsto_integral_Ioi a (integrableOn_unboundedBranchCutIntegral hθ hs)
    (Filter.tendsto_atTop_add_const_left atTop a (tendsto_pow_atTop (n := 2) (by norm_num)))

end UnboundedBranchCut

/-! ### 4. Multiplicity Differentiation (`§2.2`) and Printed-Formula Disproofs -/

section MultiplicityDiff

/-- Branch-cut integral in additive `θ + t` coordinates over `(-θ_{2k+1}, -θ_{2k})`:
`∫ t in Ioo (-θ_{2k+1}) (-θ_{2k}), exp (s * t) / √(-∏ i, (θ i + t))` when `2 * k + 1 < p`,
and `0` otherwise. -/
def branchCutIntegralPlus {p : ℕ} (θ : Fin p → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  if hk : 2 * k + 1 < p then
    ∫ t in Ioo (-θ ⟨2 * k + 1, hk⟩) (-θ ⟨2 * k, by omega⟩),
      Real.exp (s * t) / Real.sqrt (-∏ i : Fin p, (θ i + t))
  else 0

/-- Unfolding lemma for `branchCutIntegralPlus`. -/
theorem branchCutIntegralPlus_def {p : ℕ} (θ : Fin p → ℝ) (k : ℕ) (s : ℝ) :
    branchCutIntegralPlus θ k s =
      if hk : 2 * k + 1 < p then
        ∫ t in Ioo (-θ ⟨2 * k + 1, hk⟩) (-θ ⟨2 * k, by omega⟩),
          Real.exp (s * t) / Real.sqrt (-∏ i : Fin p, (θ i + t))
      else 0 := by rw [branchCutIntegralPlus]

/-- On an in-bounds pair index `2 * k + 1 < p`, `branchCutIntegralPlus` evaluates to the `Ioo`
integral. -/
@[simp]
theorem branchCutIntegralPlus_of_lt {p : ℕ} (θ : Fin p → ℝ) {k : ℕ} (hk : 2 * k + 1 < p)
    (s : ℝ) :
    branchCutIntegralPlus θ k s =
      ∫ t in Ioo (-θ ⟨2 * k + 1, hk⟩) (-θ ⟨2 * k, by omega⟩),
        Real.exp (s * t) / Real.sqrt (-∏ i : Fin p, (θ i + t)) := by
  simp [branchCutIntegralPlus_def, hk]

/-- When `p ≤ 2 * k + 1`, `branchCutIntegralPlus` vanishes by convention. -/
@[simp]
theorem branchCutIntegralPlus_of_le {p : ℕ} (θ : Fin p → ℝ) {k : ℕ} (hk : p ≤ 2 * k + 1)
    (s : ℝ) :
    branchCutIntegralPlus θ k s = 0 := by
  simp [branchCutIntegralPlus_def, not_lt_of_ge hk]

private lemma weighted_branchCutPlus_eq_branchCut {p k : ℕ} {θ : Fin p → ℝ}
    (hk : 2 * k + 1 < p) (hle : θ ⟨2 * k, by omega⟩ ≤ θ ⟨2 * k + 1, hk⟩) (ψ : ℝ → ℝ) :
    (∫ t in Ioo (-θ ⟨2 * k + 1, hk⟩) (-θ ⟨2 * k, by omega⟩),
        ψ t / Real.sqrt (-∏ i : Fin p, (θ i + t))) =
      ∫ u in Ioo (θ ⟨2 * k, by omega⟩) (θ ⟨2 * k + 1, hk⟩),
        ψ (-u) / Real.sqrt (-∏ i : Fin p, (θ i - u)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (neg_le_neg hle), ← intervalIntegral.integral_of_le hle,
    ← intervalIntegral.integral_comp_neg (fun t ↦ ψ t / Real.sqrt (-∏ i : Fin p, (θ i + t)))
      (a := θ ⟨2 * k, by omega⟩) (b := θ ⟨2 * k + 1, hk⟩)]
  exact intervalIntegral.integral_congr fun u _ ↦ by
    rw [show (∏ i : Fin p, (θ i + -u)) = ∏ i : Fin p, (θ i - u) from
      Finset.prod_congr rfl fun _ _ ↦ by ring]

/-- Equivalence between `branchCutIntegralPlus` and `branchCutIntegral` via `t ↦ -t`. -/
theorem branchCutIntegralPlus_eq_branchCutIntegral {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (k : ℕ) (s : ℝ) :
    branchCutIntegralPlus θ k s = branchCutIntegral θ k s := by
  by_cases hk : 2 * k + 1 < p
  · rw [branchCutIntegralPlus_of_lt θ hk s, branchCutIntegral_of_lt θ hk s]
    simpa [mul_neg] using weighted_branchCutPlus_eq_branchCut hk
      (hθ (by simp [Fin.lt_def])).le (fun t : ℝ ↦ Real.exp (s * t))
  · simp [branchCutIntegralPlus_of_le θ (not_lt.1 hk) s,
      branchCutIntegral_of_le θ (not_lt.1 hk) s]

/-- Unit-interval `[0, 1]` reparametrization of `branchCutIntegralPlus`. -/
theorem branchCutIntegralPlus_eq_unit_interval {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) :
    branchCutIntegralPlus θ k s =
      Real.exp (-s * θ ⟨2 * k, by omega⟩) *
        ∫ u in (0 : ℝ)..1,
          Real.exp (-s * u * (θ ⟨2 * k + 1, hk⟩ - θ ⟨2 * k, by omega⟩)) /
            Real.sqrt (u * (1 - u) *
              ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
                (θ i - θ ⟨2 * k, by omega⟩ -
                  u * (θ ⟨2 * k + 1, hk⟩ - θ ⟨2 * k, by omega⟩))) := by
  rw [branchCutIntegralPlus_eq_branchCutIntegral hθ k s,
    branchCutIntegral_eq_unit_interval hθ hk s]

/-- Integrability of the `branchCutIntegralPlus` integrand on `Ioo (-θ_{2k+1}) (-θ_{2k})`. -/
theorem integrableOn_branchCutIntegralPlus_Ioo {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (s * t) / Real.sqrt (-∏ i : Fin p, (θ i + t)))
      (Ioo (-θ ⟨2 * k + 1, hk⟩) (-θ ⟨2 * k, by omega⟩)) := by
  let a := θ ⟨2 * k, by omega⟩; let b := θ ⟨2 * k + 1, hk⟩
  have him : (fun u : ℝ ↦ -u) '' Ioo a b = Ioo (-b) (-a) := by
    ext t; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨u, hu, he⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ht ↦ ⟨-t, ⟨by linarith, by linarith⟩, neg_neg t⟩⟩
  rw [← him]
  refine (MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
    (f := fun u : ℝ ↦ -u) (f' := fun _ ↦ -1) (s := Ioo a b) measurableSet_Ioo
    (fun u _ ↦ (hasDerivAt_neg u).hasDerivWithinAt) (fun _ _ _ _ huv ↦ neg_le_neg huv)
    (g := fun t : ℝ ↦ Real.exp (s * t) / Real.sqrt (-∏ i : Fin p, (θ i + t)))).2
    ((integrableOn_branchCutIntegral_Ioo hθ hk s).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
      simp only [neg_neg, one_smul, mul_neg, neg_mul,
        show (∏ i : Fin p, (θ i + -u)) = ∏ i : Fin p, (θ i - u) from
          Finset.prod_congr rfl fun _ _ ↦ by ring]))

private lemma weighted_branchCutPlus_eq_trig {p k : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hk : 2 * k + 1 < p) (ψ : ℝ → ℝ) :
    (∫ t in Ioo (-θ ⟨2 * k + 1, hk⟩) (-θ ⟨2 * k, by omega⟩),
        ψ t / Real.sqrt (-∏ i : Fin p, (θ i + t))) =
      2 * ∫ v in (0 : ℝ)..(Real.pi / 2),
        ψ (-(θ ⟨2 * k, by omega⟩ * Real.cos v ^ 2 + θ ⟨2 * k + 1, hk⟩ * Real.sin v ^ 2)) /
          Real.sqrt (∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
            (θ i - θ ⟨2 * k, by omega⟩ * Real.cos v ^ 2 -
              θ ⟨2 * k + 1, hk⟩ * Real.sin v ^ 2)) := by
  rw [weighted_branchCutPlus_eq_branchCut hk (hθ (by simp [Fin.lt_def])).le ψ,
    weighted_branchCut_eq_unit_interval hθ hk (fun u ↦ ψ (-u)),
    weighted_unit_interval_eq_trig hk (fun u ↦ ψ (-u))]

private lemma isOpen_strictMono (p : ℕ) : IsOpen {θ : Fin p → ℝ | StrictMono θ} := by
  have heq : {θ : Fin p → ℝ | StrictMono θ} =
      ⋂ q : {q : Fin p × Fin p // q.1 < q.2}, {θ : Fin p → ℝ | θ q.1.1 < θ q.1.2} := by
    ext θ; simp [StrictMono]
  rw [heq]
  exact isOpen_iInter_of_finite fun q ↦
    isOpen_lt (continuous_apply q.1.1) (continuous_apply q.1.2)

private noncomputable def cutTrigTimeMap {p : ℕ} (k : ℕ) (hk : 2 * k + 1 < p) (v : ℝ) :
    (Fin p → ℝ) →L[ℝ] ℝ :=
  (Real.cos v ^ 2) • ContinuousLinearMap.proj (R := ℝ) ⟨2 * k, by omega⟩ +
    (Real.sin v ^ 2) • ContinuousLinearMap.proj (R := ℝ) ⟨2 * k + 1, hk⟩

private lemma cutTrigTimeMap_apply {p : ℕ} (k : ℕ) (hk : 2 * k + 1 < p) (v : ℝ)
    (θ : Fin p → ℝ) :
    cutTrigTimeMap k hk v θ =
      θ ⟨2 * k, by omega⟩ * Real.cos v ^ 2 + θ ⟨2 * k + 1, hk⟩ * Real.sin v ^ 2 := by
  simp [cutTrigTimeMap]; ring

private noncomputable def cutTrigIntegrand {p : ℕ} (k : ℕ) (hk : 2 * k + 1 < p) (s : ℝ)
    (θ : Fin p → ℝ) (v : ℝ) : ℝ :=
  Real.exp (-s * cutTrigTimeMap k hk v θ) /
    Real.sqrt (∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
      (θ i - cutTrigTimeMap k hk v θ))

private noncomputable def cutTrigFDeriv {p : ℕ} (k : ℕ) (hk : 2 * k + 1 < p) (s : ℝ)
    (θ : Fin p → ℝ) (v : ℝ) : (Fin p → ℝ) →L[ℝ] ℝ :=
  cutTrigIntegrand k hk s θ v •
    ((-s) • cutTrigTimeMap k hk v -
      (1 / 2 : ℝ) • ∑ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
        (θ i - cutTrigTimeMap k hk v θ)⁻¹ •
          (ContinuousLinearMap.proj (R := ℝ) i - cutTrigTimeMap k hk v))

private lemma cutTrigProd_pos {p k : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hk : 2 * k + 1 < p) (v : ℝ) :
    0 < ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1, (θ i - cutTrigTimeMap k hk v θ) := by
  rw [cutTrigTimeMap_apply]
  exact rest_prod_pos_of_mem_Icc hθ hk (mem_Icc_cos_sin_comb (hθ (by simp [Fin.lt_def])).le v)

private lemma cutTrigFactor_ne_zero {p k : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hk : 2 * k + 1 < p) (v : ℝ) {i : Fin p} (hi : i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1) :
    θ i - cutTrigTimeMap k hk v θ ≠ 0 := fun h0 ↦
  (cutTrigProd_pos hθ hk v).ne'
    (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h0)

private lemma hasFDerivAt_cutTrigIntegrand {p k : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hk : 2 * k + 1 < p) (s : ℝ) (v : ℝ) :
    HasFDerivAt (fun θ' : Fin p → ℝ ↦ cutTrigIntegrand k hk s θ' v)
      (cutTrigFDeriv k hk s θ v) θ := by
  let L_t := cutTrigTimeMap k hk v
  let g_exp : (Fin p → ℝ) → ℝ := fun θ' ↦ Real.exp (-s * L_t θ')
  let g_prod : (Fin p → ℝ) → ℝ := fun θ' ↦
    ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1, (θ' i - L_t θ')
  let g_sqrt : (Fin p → ℝ) → ℝ := fun θ' ↦ Real.sqrt (g_prod θ')
  have hLt : HasFDerivAt (fun θ' ↦ L_t θ') L_t θ := L_t.hasFDerivAt
  have hexp : HasFDerivAt g_exp ((-s * Real.exp (-s * L_t θ)) • L_t) θ := by
    refine ((Real.hasDerivAt_exp (-s * L_t θ)).comp_hasFDerivAt θ
      (hLt.const_mul (-s))).congr_fderiv ?_
    ext η; simp [smul_eq_mul]; ring
  have hprod : HasFDerivAt g_prod
      (g_prod θ • ∑ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
        (θ i - L_t θ)⁻¹ • (ContinuousLinearMap.proj (R := ℝ) i - L_t)) θ := by
    refine (HasFDerivAt.finsetProd (fun i _ ↦
      (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.sub hLt)).congr_fderiv ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp only [g_prod]
    rw [smul_smul, ← Finset.mul_prod_erase _ (fun j ↦ θ j - L_t θ) hi, mul_comm (θ i - L_t θ),
      mul_inv_cancel_right₀ (cutTrigFactor_ne_zero hθ hk v (Finset.mem_filter.1 hi).2)]
  have hP_pos : 0 < g_prod θ := cutTrigProd_pos hθ hk v
  have hS_pos : 0 < g_sqrt θ := Real.sqrt_pos.2 hP_pos
  have h0 := hexp.mul ((hasDerivAt_inv hS_pos.ne').comp_hasFDerivAt θ (hprod.sqrt hP_pos.ne'))
  have hfn : (g_exp * (fun y : ℝ ↦ y⁻¹) ∘ g_sqrt) = fun θ' ↦ cutTrigIntegrand k hk s θ' v := by
    ext θ'; simp [cutTrigIntegrand, g_exp, g_prod, g_sqrt, L_t, div_eq_mul_inv]
  rw [hfn] at h0; refine h0.congr_fderiv ?_; ext η
  simp only [cutTrigFDeriv, cutTrigIntegrand, add_apply, smul_apply, sub_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Function.comp_apply]
  dsimp only [g_exp, g_prod, g_sqrt, L_t]
  set P := ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1, (θ i - cutTrigTimeMap k hk v θ)
  set S := Real.sqrt P; set E := Real.exp (-s * cutTrigTimeMap k hk v θ)
  set sumEta := ∑ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
    (θ i - cutTrigTimeMap k hk v θ)⁻¹ * (η i - cutTrigTimeMap k hk v η)
  change E * (-(S ^ 2)⁻¹ * ((1 / (2 * S)) * (P * sumEta))) +
      S⁻¹ * (-s * E * cutTrigTimeMap k hk v η) =
    E / S * (-s * cutTrigTimeMap k hk v η - 1 / 2 * sumEta)
  have hP_ne : P ≠ 0 := hP_pos.ne'
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hS2 : S ^ 2 = P := Real.sq_sqrt hP_pos.le
  rw [hS2]; field_simp [hS_ne, hP_ne]; ring

private lemma continuousOn_cutTrigFDeriv {p k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ)
    {K : Set (Fin p → ℝ)} (hK : K ⊆ {θ : Fin p → ℝ | StrictMono θ}) :
    ContinuousOn (fun q : (Fin p → ℝ) × ℝ ↦ cutTrigIntegrand k hk s q.1 q.2)
        (K ×ˢ Icc (0 : ℝ) (Real.pi / 2)) ∧
      ContinuousOn (fun q : (Fin p → ℝ) × ℝ ↦ cutTrigFDeriv k hk s q.1 q.2)
        (K ×ˢ Icc (0 : ℝ) (Real.pi / 2)) := by
  let S := K ×ˢ Icc (0 : ℝ) (Real.pi / 2)
  let P₀ : (Fin p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) ⟨2 * k, by omega⟩
  let P₁ : (Fin p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) ⟨2 * k + 1, hk⟩
  have ht : Continuous (fun q : (Fin p → ℝ) × ℝ ↦ cutTrigTimeMap k hk q.2) :=
    (((Real.continuous_cos.comp continuous_snd).pow 2).smul (continuous_const (y := P₀))).add
      (((Real.continuous_sin.comp continuous_snd).pow 2).smul (continuous_const (y := P₁)))
  have hev : Continuous (fun q : (Fin p → ℝ) × ℝ ↦ cutTrigTimeMap k hk q.2 q.1) := by
    have hq : (fun q : (Fin p → ℝ) × ℝ ↦ cutTrigTimeMap k hk q.2 q.1) = fun q ↦
        Real.cos q.2 ^ 2 * q.1 ⟨2 * k, by omega⟩ + Real.sin q.2 ^ 2 * q.1 ⟨2 * k + 1, hk⟩ := by
      ext q; simp [cutTrigTimeMap]
    rw [hq]; fun_prop
  have hprod : Continuous (fun q : (Fin p → ℝ) × ℝ ↦
      ∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
        (q.1 i - cutTrigTimeMap k hk q.2 q.1)) :=
    continuous_finsetProd _ fun i _ ↦ (((continuous_apply i).comp continuous_fst).sub hev)
  have hint : ContinuousOn (fun q : (Fin p → ℝ) × ℝ ↦ cutTrigIntegrand k hk s q.1 q.2) S :=
    ContinuousOn.div
      (Continuous.continuousOn (Real.continuous_exp.comp (continuous_const.mul hev)))
      (Continuous.continuousOn (Real.continuous_sqrt.comp hprod))
      fun q hq ↦ (Real.sqrt_pos.2 (cutTrigProd_pos (hK hq.1) hk q.2)).ne'
  have hsum : ContinuousOn (fun q : (Fin p → ℝ) × ℝ ↦
        ∑ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
          (q.1 i - cutTrigTimeMap k hk q.2 q.1)⁻¹ •
            (ContinuousLinearMap.proj (R := ℝ) i - cutTrigTimeMap k hk q.2)) S :=
    continuousOn_finsetSum _ fun i hi ↦
      (ContinuousOn.inv₀
        (Continuous.continuousOn (s := S) (((continuous_apply i).comp continuous_fst).sub hev))
        fun q hq ↦ cutTrigFactor_ne_zero (hK hq.1) hk q.2 (Finset.mem_filter.1 hi).2).smul
        (Continuous.continuousOn (continuous_const.sub ht))
  refine ⟨hint, hint.smul (ContinuousOn.sub
    (Continuous.continuousOn (Continuous.smul (f := fun _ : (Fin p → ℝ) × ℝ ↦ -s)
      continuous_const ht))
    ((continuousOn_const (c := (1 / 2 : ℝ))).smul hsum))⟩

private lemma hasFDerivAt_branchCutIntegralPlus_aux {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) :
    HasFDerivAt (fun θ' : Fin p → ℝ ↦ branchCutIntegralPlus θ' k s)
      ((2 : ℝ) • ∫ v in (0 : ℝ)..(Real.pi / 2), cutTrigFDeriv k hk s θ v) θ := by
  have hu : {θ' : Fin p → ℝ | StrictMono θ'} ∈ 𝓝 θ := (isOpen_strictMono p).mem_nhds hθ
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hu
  let ε := r / 2
  have hcball : Metric.closedBall θ ε ⊆ {θ' : Fin p → ℝ | StrictMono θ'} :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  obtain ⟨M, hM⟩ := ((isCompact_closedBall θ ε).prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_cutTrigFDeriv hk s hcball).2
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hball_mem : Metric.ball θ ε ∈ 𝓝 θ := Metric.ball_mem_nhds θ (by positivity)
  have huIoc : ∀ (θ' : Fin p → ℝ) {α : Type} [TopologicalSpace α]
      (F : (Fin p → ℝ) → ℝ → α),
      ContinuousOn (fun q : (Fin p → ℝ) × ℝ ↦ F q.1 q.2) ({θ'} ×ˢ Icc 0 (Real.pi / 2)) →
      ContinuousOn (fun v ↦ F θ' v) (uIoc 0 (Real.pi / 2)) := fun θ' {α} _ F hF ↦
    hF.comp (f := fun v ↦ (θ', v)) (Continuous.continuousOn (by fun_prop))
      fun _ hv ↦ ⟨rfl, by rw [uIoc_of_le hpi2] at hv; exact Ioc_subset_Icc_self hv⟩
  have hint_deriv : HasFDerivAt
      (fun θ' : Fin p → ℝ ↦ ∫ v in (0 : ℝ)..(Real.pi / 2), cutTrigIntegrand k hk s θ' v)
      (∫ v in (0 : ℝ)..(Real.pi / 2), cutTrigFDeriv k hk s θ v) θ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
      (s := Metric.ball θ ε) (bound := fun _ ↦ M) hball_mem ?_ ?_ ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [hball_mem] with θ' hθ'
      exact (huIoc θ' (cutTrigIntegrand k hk s) (continuousOn_cutTrigFDeriv hk s (K := {θ'})
          (by simp [hcball (Metric.ball_subset_closedBall hθ')])).1).aestronglyMeasurable
        measurableSet_uIoc
    · exact ((continuousOn_cutTrigFDeriv hk s (K := {θ}) (by simp [hθ])).1.comp
        (f := fun v ↦ (θ, v)) (Continuous.continuousOn (by fun_prop)) (s := uIcc 0 (Real.pi / 2))
        fun _ hv ↦ ⟨rfl, by rwa [uIcc_of_le hpi2] at hv⟩).intervalIntegrable
    · exact (huIoc θ (cutTrigFDeriv k hk s)
        (continuousOn_cutTrigFDeriv hk s (K := {θ}) (by simp [hθ])).2).aestronglyMeasurable
        measurableSet_uIoc
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv θ' hθ'
      rw [uIoc_of_le hpi2] at hv
      exact hM (θ', v) ⟨Metric.ball_subset_closedBall hθ', Ioc_subset_Icc_self hv⟩
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with v _ θ' hθ'
      exact hasFDerivAt_cutTrigIntegrand (hcball (Metric.ball_subset_closedBall hθ')) hk s v
  have hcongr : (fun θ' : Fin p → ℝ ↦ branchCutIntegralPlus θ' k s) =ᶠ[𝓝 θ]
      fun θ' ↦ 2 * ∫ v in (0 : ℝ)..(Real.pi / 2), cutTrigIntegrand k hk s θ' v := by
    filter_upwards [hu] with θ' hθ'
    rw [branchCutIntegralPlus_eq_branchCutIntegral hθ' k s, branchCutIntegral_eq_trig hθ' hk s,
      mul_assoc, ← intervalIntegral.integral_const_mul]
    refine congrArg (2 * ·) (intervalIntegral.integral_congr fun v _ ↦ ?_)
    have hsc : Real.cos v ^ 2 = 1 - Real.sin v ^ 2 := by linarith [Real.sin_sq_add_cos_sq v]
    simp only [cutTrigIntegrand, cutTrigTimeMap_apply, mul_div_assoc', ← Real.exp_add]
    rw [prod_sub_cos_sin]; congr 3; rw [hsc]; ring
  exact (hint_deriv.const_smul (2 : ℝ)).congr_of_eventuallyEq hcongr

private lemma clm_integral_apply_single {p k : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hk : 2 * k + 1 < p) (s : ℝ) (j : Fin p) :
    (∫ v in (0 : ℝ)..(Real.pi / 2), cutTrigFDeriv k hk s θ v) (Pi.single j 1) =
      ∫ v in (0 : ℝ)..(Real.pi / 2), cutTrigFDeriv k hk s θ v (Pi.single j 1) := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hint : IntegrableOn (fun v : ℝ ↦ cutTrigFDeriv k hk s θ v) (Ioc 0 (Real.pi / 2)) :=
    (((continuousOn_cutTrigFDeriv hk s (K := {θ}) (by simp [hθ])).2.comp
      (f := fun v ↦ (θ, v)) (Continuous.continuousOn (by fun_prop))
      fun _ hv ↦ ⟨rfl, hv⟩).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hpi2, intervalIntegral.integral_of_le hpi2,
    ContinuousLinearMap.integral_apply hint]

private lemma cutTrigFDeriv_eval_ne {p k : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hk : 2 * k + 1 < p) (s : ℝ) {j : Fin p} (hj₀ : j.val ≠ 2 * k) (hj₁ : j.val ≠ 2 * k + 1) :
    2 * ∫ v in (0 : ℝ)..(Real.pi / 2), cutTrigFDeriv k hk s θ v (Pi.single j 1) =
      -(1 / 2 : ℝ) *
        ∫ t in Ioo (-θ ⟨2 * k + 1, hk⟩) (-θ ⟨2 * k, by omega⟩),
          Real.exp (s * t) / ((θ j + t) * Real.sqrt (-∏ i : Fin p, (θ i + t))) := by
  have hsimp : (∫ t in Ioo (-θ ⟨2 * k + 1, hk⟩) (-θ ⟨2 * k, by omega⟩),
        Real.exp (s * t) / ((θ j + t) * Real.sqrt (-∏ i : Fin p, (θ i + t)))) =
      ∫ t in Ioo (-θ ⟨2 * k + 1, hk⟩) (-θ ⟨2 * k, by omega⟩),
        (Real.exp (s * t) / (θ j + t)) / Real.sqrt (-∏ i : Fin p, (θ i + t)) :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (div_div _ _ _).symm
  rw [hsimp, weighted_branchCutPlus_eq_trig hθ hk (fun t ↦ Real.exp (s * t) / (θ j + t)),
    mul_left_comm (-(1 / 2 : ℝ)) 2 _]
  conv_rhs => rw [← intervalIntegral.integral_const_mul]
  refine congrArg (2 * ·) (intervalIntegral.integral_congr fun v _ ↦ ?_)
  have hj_ne₀ : (⟨2 * k, by omega⟩ : Fin p) ≠ j := by simp [Fin.ext_iff, hj₀.symm]
  have hj_ne₁ : (⟨2 * k + 1, hk⟩ : Fin p) ≠ j := by simp [Fin.ext_iff, hj₁.symm]
  have htime0 : cutTrigTimeMap k hk v (Pi.single j 1) = 0 := by
    simp [cutTrigTimeMap, Pi.single_eq_of_ne hj_ne₀, Pi.single_eq_of_ne hj_ne₁]
  have hsum : (∑ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
        (θ i - cutTrigTimeMap k hk v θ)⁻¹ * (Pi.single j (1 : ℝ) : Fin p → ℝ) i) =
      (θ j - cutTrigTimeMap k hk v θ)⁻¹ := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro hmem; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj₀, hj₁⟩) hmem
  simp only [cutTrigFDeriv, smul_apply, sub_apply, sum_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, htime0, sub_zero, mul_zero, zero_sub]
  rw [hsum]
  simp only [cutTrigIntegrand, cutTrigTimeMap_apply, prod_sub_cos_sin, ← sub_eq_add_neg]
  ring_nf

private lemma cutTrigFDeriv_eval_endpoint {p k : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hk : 2 * k + 1 < p) (s : ℝ) (isLeft : Bool) :
    let i₀ : Fin p := ⟨2 * k, by omega⟩; let i₁ : Fin p := ⟨2 * k + 1, hk⟩
    let j : Fin p := if isLeft then i₀ else i₁
    let c : ℝ := if isLeft then (θ i₁ - θ i₀)⁻¹ else -((θ i₁ - θ i₀)⁻¹)
    let f : ℝ → ℝ := if isLeft then (fun t ↦ θ i₁ + t) else (fun t ↦ θ i₀ + t)
    2 * ∫ v in (0 : ℝ)..(Real.pi / 2), cutTrigFDeriv k hk s θ v (Pi.single j 1) =
      c * ∫ t in Ioo (-θ i₁) (-θ i₀),
        (f t / Real.sqrt (-∏ i : Fin p, (θ i + t))) * Real.exp (s * t) *
          (-s + (1 / 2 : ℝ) * ∑ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
            (θ i + t)⁻¹) := by
  intro i₀ i₁ j c f
  let ψ : ℝ → ℝ := fun t ↦ f t * Real.exp (s * t) *
    (-s + (1 / 2 : ℝ) * ∑ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1, (θ i + t)⁻¹)
  have hsimp : (∫ t in Ioo (-θ i₁) (-θ i₀),
        (f t / Real.sqrt (-∏ i : Fin p, (θ i + t))) * Real.exp (s * t) *
          (-s + (1 / 2 : ℝ) * ∑ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
            (θ i + t)⁻¹)) =
      ∫ t in Ioo (-θ i₁) (-θ i₀), ψ t / Real.sqrt (-∏ i : Fin p, (θ i + t)) :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [ψ]; ring
  rw [hsimp, weighted_branchCutPlus_eq_trig hθ hk ψ, mul_left_comm c 2 _]
  conv_rhs => rw [← intervalIntegral.integral_const_mul]
  refine congrArg (2 * ·) (intervalIntegral.integral_congr fun v _ ↦ ?_)
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hα : θ i₁ - θ i₀ ≠ 0 := (sub_pos.2 (hθ (by simp [i₀, i₁, Fin.lt_def]))).ne'
  let w : ℝ := if isLeft then Real.cos v ^ 2 else Real.sin v ^ 2
  have htime : cutTrigTimeMap k hk v (Pi.single j 1) = w := by
    cases isLeft <;> simp [cutTrigTimeMap, j, i₀, i₁, w, hne, hne.symm]
  have hsum : (∑ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
        (θ i - cutTrigTimeMap k hk v θ)⁻¹ * ((Pi.single j (1 : ℝ) : Fin p → ℝ) i - w)) =
      -(w * ∑ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
        (θ i - cutTrigTimeMap k hk v θ)⁻¹) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := fun heq ↦ by
      cases isLeft
      · exact (Finset.mem_filter.1 hi).2.2 (by simp [heq, j, i₁])
      · exact (Finset.mem_filter.1 hi).2.1 (by simp [heq, j, i₀])
    simp [Pi.single_eq_of_ne hij]; ring
  have hlin : f (-(θ i₀ * Real.cos v ^ 2 + θ i₁ * Real.sin v ^ 2)) =
      if isLeft then (θ i₁ - θ i₀) * Real.cos v ^ 2 else -((θ i₁ - θ i₀) * Real.sin v ^ 2) := by
    have hsc : Real.cos v ^ 2 + Real.sin v ^ 2 = 1 := Real.cos_sq_add_sin_sq v
    cases isLeft
    · dsimp [f]; rw [show Real.cos v ^ 2 = 1 - Real.sin v ^ 2 by linarith]; ring
    · dsimp [f]; rw [show Real.sin v ^ 2 = 1 - Real.cos v ^ 2 by linarith]; ring
  simp only [cutTrigFDeriv, smul_apply, sub_apply, sum_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, htime, hsum]
  dsimp only [ψ]; rw [hlin]
  simp only [cutTrigIntegrand, cutTrigTimeMap_apply, prod_sub_cos_sin, ← sub_eq_add_neg,
    mul_neg, neg_mul]
  dsimp only [c, w, i₀, i₁] at hα ⊢
  set E := Real.exp (-(s * (θ ⟨2 * k, by omega⟩ * Real.cos v ^ 2 +
    θ ⟨2 * k + 1, hk⟩ * Real.sin v ^ 2)))
  set P := Real.sqrt (∏ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
    (θ i - (θ ⟨2 * k, by omega⟩ * Real.cos v ^ 2 + θ ⟨2 * k + 1, hk⟩ * Real.sin v ^ 2)))
  set S := ∑ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
    (θ i - (θ ⟨2 * k, by omega⟩ * Real.cos v ^ 2 + θ ⟨2 * k + 1, hk⟩ * Real.sin v ^ 2))⁻¹
  cases isLeft <;> simp only [↓reduceIte, Bool.false_eq_true] <;> field_simp [hα] <;> ring

/-- Exact Fréchet derivative of `θ ↦ branchCutIntegralPlus θ k s` on the open simplex
`{θ : Fin p → ℝ | StrictMono θ}` (`§2.2`, `Univariate_integral_reduced.tex:912-921`). -/
theorem hasFDerivAt_branchCutIntegralPlus {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) :
    HasFDerivAt (fun θ' : Fin p → ℝ ↦ branchCutIntegralPlus θ' k s)
      (∑ j : Fin p,
        ((if j.val = 2 * k then
          (θ ⟨2 * k + 1, hk⟩ - θ ⟨2 * k, by omega⟩)⁻¹ *
            ∫ t in Ioo (-θ ⟨2 * k + 1, hk⟩) (-θ ⟨2 * k, by omega⟩),
              (θ ⟨2 * k + 1, hk⟩ + t) / Real.sqrt (-∏ i : Fin p, (θ i + t)) *
                Real.exp (s * t) *
                (-s + (1 / 2 : ℝ) * ∑ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
                  (θ i + t)⁻¹)
        else if j.val = 2 * k + 1 then
          -((θ ⟨2 * k + 1, hk⟩ - θ ⟨2 * k, by omega⟩)⁻¹) *
            ∫ t in Ioo (-θ ⟨2 * k + 1, hk⟩) (-θ ⟨2 * k, by omega⟩),
              (θ ⟨2 * k, by omega⟩ + t) / Real.sqrt (-∏ i : Fin p, (θ i + t)) *
                Real.exp (s * t) *
                (-s + (1 / 2 : ℝ) * ∑ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
                  (θ i + t)⁻¹)
        else
          -(1 / 2 : ℝ) *
            ∫ t in Ioo (-θ ⟨2 * k + 1, hk⟩) (-θ ⟨2 * k, by omega⟩),
              Real.exp (s * t) / ((θ j + t) * Real.sqrt (-∏ i : Fin p, (θ i + t)))) : ℝ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j) θ := by
  refine (hasFDerivAt_branchCutIntegralPlus_aux hθ hk s).congr_fderiv ?_
  ext η
  have hsum_η : η = ∑ j : Fin p, η j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hsum_η]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]; refine congrArg (· * η j) ?_; rw [clm_integral_apply_single hθ hk s j]
  by_cases hj₀ : j.val = 2 * k
  · rw [show j = ⟨2 * k, by omega⟩ from Fin.ext hj₀]
    simpa using cutTrigFDeriv_eval_endpoint hθ hk s true
  · by_cases hj₁ : j.val = 2 * k + 1
    · rw [show j = ⟨2 * k + 1, hk⟩ from Fin.ext hj₁]
      simpa [hj₀] using cutTrigFDeriv_eval_endpoint hθ hk s false
    · simp [hj₀, hj₁, cutTrigFDeriv_eval_ne hθ hk s hj₀ hj₁]

/-- Differentiability of `θ ↦ branchCutIntegralPlus θ k s` on `{θ | StrictMono θ}`. -/
theorem differentiableAt_branchCutIntegralPlus {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) :
    DifferentiableAt ℝ (fun θ' : Fin p → ℝ ↦ branchCutIntegralPlus θ' k s) θ :=
  (hasFDerivAt_branchCutIntegralPlus hθ hk s).differentiableAt

private lemma hasDerivAt_branchCutIntegralPlus_eval {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) (j : Fin p) :
    HasDerivAt (fun x : ℝ ↦ branchCutIntegralPlus (Function.update θ j x) k s)
      (2 * ∫ v in (0 : ℝ)..(Real.pi / 2), cutTrigFDeriv k hk s θ v (Pi.single j 1))
      (θ j) := by
  have hF : HasFDerivAt (fun θ' : Fin p → ℝ ↦ branchCutIntegralPlus θ' k s)
      ((2 : ℝ) • ∫ v in (0 : ℝ)..(Real.pi / 2), cutTrigFDeriv k hk s θ v)
      (Function.update θ j (θ j)) := by
    rw [Function.update_eq_self]; exact hasFDerivAt_branchCutIntegralPlus_aux hθ hk s
  have hcomp := hF.comp_hasDerivAt (θ j) (hasDerivAt_update θ j (θ j))
  rw [smul_apply, smul_eq_mul, clm_integral_apply_single hθ hk s j] at hcomp; exact hcomp

private lemma fderiv_apply_single_eq_of_hasDerivAt {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) {j : Fin p} {d : ℝ}
    (hd : HasDerivAt (fun x : ℝ ↦ branchCutIntegralPlus (Function.update θ j x) k s) d (θ j)) :
    fderiv ℝ (fun θ' : Fin p → ℝ ↦ branchCutIntegralPlus θ' k s) θ (Pi.single j 1) = d := by
  have hf := hasFDerivAt_branchCutIntegralPlus hθ hk s
  have hf' : HasFDerivAt (fun θ' : Fin p → ℝ ↦ branchCutIntegralPlus θ' k s)
      (fderiv ℝ (fun θ' : Fin p → ℝ ↦ branchCutIntegralPlus θ' k s) θ)
      (Function.update θ j (θ j)) := by rw [Function.update_eq_self, hf.fderiv]; exact hf
  exact (hf'.comp_hasDerivAt (θ j) (hasDerivAt_update θ j (θ j))).unique hd

/-- Exact partial derivative of `branchCutIntegralPlus` along an off-pair coordinate
`j ∉ {2k, 2k+1}` (`§2.2`, `Univariate_integral_reduced.tex:917`). -/
theorem hasDerivAt_branchCutIntegralPlus_of_ne {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) {j : Fin p} (hj₀ : j.val ≠ 2 * k)
    (hj₁ : j.val ≠ 2 * k + 1) :
    HasDerivAt (fun x : ℝ ↦ branchCutIntegralPlus (Function.update θ j x) k s)
      (-(1 / 2 : ℝ) *
        ∫ t in Ioo (-θ ⟨2 * k + 1, hk⟩) (-θ ⟨2 * k, by omega⟩),
          Real.exp (s * t) / ((θ j + t) * Real.sqrt (-∏ i : Fin p, (θ i + t))))
      (θ j) :=
  (cutTrigFDeriv_eval_ne hθ hk s hj₀ hj₁) ▸ hasDerivAt_branchCutIntegralPlus_eval hθ hk s j

/-- `fderiv` evaluation along an off-pair coordinate `j ∉ {2k, 2k+1}`. -/
theorem fderiv_branchCutIntegralPlus_apply_of_ne {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) {j : Fin p} (hj₀ : j.val ≠ 2 * k)
    (hj₁ : j.val ≠ 2 * k + 1) :
    fderiv ℝ (fun θ' : Fin p → ℝ ↦ branchCutIntegralPlus θ' k s) θ (Pi.single j 1) =
      -(1 / 2 : ℝ) *
        ∫ t in Ioo (-θ ⟨2 * k + 1, hk⟩) (-θ ⟨2 * k, by omega⟩),
          Real.exp (s * t) / ((θ j + t) * Real.sqrt (-∏ i : Fin p, (θ i + t))) :=
  fderiv_apply_single_eq_of_hasDerivAt hθ hk s
    (hasDerivAt_branchCutIntegralPlus_of_ne hθ hk s hj₀ hj₁)

/-- Exact partial derivative of `branchCutIntegralPlus` with respect to the left endpoint
`θ_{2k}` (`j = θ_{2r-1}` case, repairing `Univariate_integral_reduced.tex:918`). -/
theorem hasDerivAt_branchCutIntegralPlus_left {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ branchCutIntegralPlus (Function.update θ ⟨2 * k, by omega⟩ x) k s)
      ((θ ⟨2 * k + 1, hk⟩ - θ ⟨2 * k, by omega⟩)⁻¹ *
        ∫ t in Ioo (-θ ⟨2 * k + 1, hk⟩) (-θ ⟨2 * k, by omega⟩),
          (θ ⟨2 * k + 1, hk⟩ + t) / Real.sqrt (-∏ i : Fin p, (θ i + t)) *
            Real.exp (s * t) *
            (-s + (1 / 2 : ℝ) * ∑ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
              (θ i + t)⁻¹))
      (θ ⟨2 * k, by omega⟩) := by
  have h := cutTrigFDeriv_eval_endpoint hθ hk s true; dsimp only at h
  exact h ▸ hasDerivAt_branchCutIntegralPlus_eval hθ hk s ⟨2 * k, by omega⟩

/-- `fderiv` evaluation along the left endpoint coordinate `θ_{2k}`. -/
theorem fderiv_branchCutIntegralPlus_apply_left {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) :
    fderiv ℝ (fun θ' : Fin p → ℝ ↦ branchCutIntegralPlus θ' k s) θ
        (Pi.single ⟨2 * k, by omega⟩ 1) =
      (θ ⟨2 * k + 1, hk⟩ - θ ⟨2 * k, by omega⟩)⁻¹ *
        ∫ t in Ioo (-θ ⟨2 * k + 1, hk⟩) (-θ ⟨2 * k, by omega⟩),
          (θ ⟨2 * k + 1, hk⟩ + t) / Real.sqrt (-∏ i : Fin p, (θ i + t)) *
            Real.exp (s * t) *
            (-s + (1 / 2 : ℝ) * ∑ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
              (θ i + t)⁻¹) :=
  fderiv_apply_single_eq_of_hasDerivAt hθ hk s (hasDerivAt_branchCutIntegralPlus_left hθ hk s)

/-- Exact partial derivative of `branchCutIntegralPlus` with respect to the right endpoint
`θ_{2k+1}` (`j = θ_{2r}` case, repairing `Univariate_integral_reduced.tex:920`). -/
theorem hasDerivAt_branchCutIntegralPlus_right {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ branchCutIntegralPlus (Function.update θ ⟨2 * k + 1, hk⟩ x) k s)
      (-((θ ⟨2 * k + 1, hk⟩ - θ ⟨2 * k, by omega⟩)⁻¹) *
        ∫ t in Ioo (-θ ⟨2 * k + 1, hk⟩) (-θ ⟨2 * k, by omega⟩),
          (θ ⟨2 * k, by omega⟩ + t) / Real.sqrt (-∏ i : Fin p, (θ i + t)) *
            Real.exp (s * t) *
            (-s + (1 / 2 : ℝ) * ∑ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
              (θ i + t)⁻¹))
      (θ ⟨2 * k + 1, hk⟩) := by
  have h := cutTrigFDeriv_eval_endpoint hθ hk s false; dsimp only at h
  exact h ▸ hasDerivAt_branchCutIntegralPlus_eval hθ hk s ⟨2 * k + 1, hk⟩

/-- `fderiv` evaluation along the right endpoint coordinate `θ_{2k+1}`. -/
theorem fderiv_branchCutIntegralPlus_apply_right {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {k : ℕ} (hk : 2 * k + 1 < p) (s : ℝ) :
    fderiv ℝ (fun θ' : Fin p → ℝ ↦ branchCutIntegralPlus θ' k s) θ
        (Pi.single ⟨2 * k + 1, hk⟩ 1) =
      -((θ ⟨2 * k + 1, hk⟩ - θ ⟨2 * k, by omega⟩)⁻¹) *
        ∫ t in Ioo (-θ ⟨2 * k + 1, hk⟩) (-θ ⟨2 * k, by omega⟩),
          (θ ⟨2 * k, by omega⟩ + t) / Real.sqrt (-∏ i : Fin p, (θ i + t)) *
            Real.exp (s * t) *
            (-s + (1 / 2 : ℝ) * ∑ i : Fin p with i.val ≠ 2 * k ∧ i.val ≠ 2 * k + 1,
              (θ i + t)⁻¹) :=
  fderiv_apply_single_eq_of_hasDerivAt hθ hk s (hasDerivAt_branchCutIntegralPlus_right hθ hk s)

private lemma fin2_example_props :
    let θ : Fin 2 → ℝ := ![1, 2]
    (∀ i, 0 < θ i) ∧ StrictMono θ := by
  intro θ
  exact ⟨fun i ↦ by fin_cases i <;> norm_num [θ], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij; norm_num [θ]⟩

private lemma fin2_printed_pair_integral (j : Fin 2) :
    let θ : Fin 2 → ℝ := ![1, 2]
    (θ 1 - θ 0)⁻¹ *
        ∫ t in Ioo (-θ 1) (-θ 0),
          (θ j + t) / Real.sqrt (-∏ i : Fin 2, (θ i + t)) * Real.exp (1 * t) *
            (-1 + (1 / 2 : ℝ) * ∑ i : Fin 2 with i.val ≠ 0 ∧ i.val ≠ 1, (θ i + t)⁻¹) =
      if j = 0 then
        2 * ∫ v in (0 : ℝ)..(Real.pi / 2),
          Real.sin v ^ 2 * Real.exp (-(Real.cos v ^ 2 + 2 * Real.sin v ^ 2))
      else
        -(2 * ∫ v in (0 : ℝ)..(Real.pi / 2),
          Real.cos v ^ 2 * Real.exp (-(Real.cos v ^ 2 + 2 * Real.sin v ^ 2))) := by
  intro θ
  have h_empty : (Finset.univ.filter fun i : Fin 2 ↦ i.val ≠ 0 ∧ i.val ≠ 1) = ∅ := by decide
  let ψ : ℝ → ℝ := fun t ↦ (θ j + t) * Real.exp (1 * t) * (-1)
  have hsimp : (∫ t in Ioo (-θ 1) (-θ 0),
        (θ j + t) / Real.sqrt (-∏ i : Fin 2, (θ i + t)) * Real.exp (1 * t) *
          (-1 + (1 / 2 : ℝ) * ∑ i : Fin 2 with i.val ≠ 0 ∧ i.val ≠ 1, (θ i + t)⁻¹)) =
      ∫ t in Ioo (-θ 1) (-θ 0), ψ t / Real.sqrt (-∏ i : Fin 2, (θ i + t)) :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      dsimp [ψ]; rw [h_empty, Finset.sum_empty]; ring
  have htrig := weighted_branchCutPlus_eq_trig fin2_example_props.2 (k := 0) (by omega) ψ
  change (∫ t in Ioo (-θ 1) (-θ 0), ψ t / Real.sqrt (-∏ i : Fin 2, (θ i + t))) = _ at htrig
  have hpe : ∀ f : Fin 2 → ℝ, (∏ i : Fin 2 with i.val ≠ 2 * 0 ∧ i.val ≠ 2 * 0 + 1, f i) = 1 :=
    fun _ ↦ by
      change ∏ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.val ≠ 0 ∧ i.val ≠ 1), _ = 1
      rw [h_empty, Finset.prod_empty]
  have h01 : (![1, 2] : Fin 2 → ℝ) ⟨2 * 0, by omega⟩ = 1 ∧
      (![1, 2] : Fin 2 → ℝ) ⟨2 * 0 + 1, by omega⟩ = 2 := by simp
  rw [hsimp, htrig, show (θ 1 - θ 0)⁻¹ = (1 : ℝ) by norm_num [θ], one_mul, h01.1, h01.2]
  have hexp : ∀ v : ℝ, Real.exp (1 * -(1 * Real.cos v ^ 2 + 2 * Real.sin v ^ 2)) =
      Real.exp (-(Real.cos v ^ 2 + 2 * Real.sin v ^ 2)) := fun _ ↦ congrArg Real.exp (by ring)
  fin_cases j
  · simp only [Fin.zero_eta, ↓reduceIte]
    refine congrArg (2 * ·) (intervalIntegral.integral_congr fun v _ ↦ ?_)
    dsimp [ψ]; rw [hpe, Real.sqrt_one, div_one, show θ 0 = 1 from rfl, hexp]
    linear_combination Real.exp (-(Real.cos v ^ 2 + 2 * Real.sin v ^ 2)) *
      Real.sin_sq_add_cos_sq v
  · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte]
    rw [show -(2 * ∫ v in (0 : ℝ)..(Real.pi / 2),
        Real.cos v ^ 2 * Real.exp (-(Real.cos v ^ 2 + 2 * Real.sin v ^ 2))) =
      2 * ∫ v in (0 : ℝ)..(Real.pi / 2),
        -(Real.cos v ^ 2 * Real.exp (-(Real.cos v ^ 2 + 2 * Real.sin v ^ 2))) by
      rw [intervalIntegral.integral_neg]; ring]
    refine congrArg (2 * ·) (intervalIntegral.integral_congr fun v _ ↦ ?_)
    dsimp [ψ]; rw [hpe, Real.sqrt_one, div_one, show θ 1 = 2 from rfl, hexp]
    linear_combination 2 * Real.exp (-(Real.cos v ^ 2 + 2 * Real.sin v ^ 2)) *
      Real.sin_sq_add_cos_sq v

private lemma fin2_sin_sq_int_lt_cos_sq_int :
    (∫ v in (0 : ℝ)..(Real.pi / 2),
        Real.sin v ^ 2 * Real.exp (-(Real.cos v ^ 2 + 2 * Real.sin v ^ 2))) <
      ∫ v in (0 : ℝ)..(Real.pi / 2),
        Real.cos v ^ 2 * Real.exp (-(Real.cos v ^ 2 + 2 * Real.sin v ^ 2)) := by
  let E : ℝ → ℝ := fun v ↦ Real.exp (-(Real.cos v ^ 2 + 2 * Real.sin v ^ 2))
  let E' : ℝ → ℝ := fun v ↦ Real.exp (-(Real.sin v ^ 2 + 2 * Real.cos v ^ 2))
  let f : ℝ → ℝ := fun v ↦ (Real.cos v ^ 2 - Real.sin v ^ 2) * E v
  change (∫ v in (0 : ℝ)..(Real.pi / 2), Real.sin v ^ 2 * E v) <
    ∫ v in (0 : ℝ)..(Real.pi / 2), Real.cos v ^ 2 * E v
  rw [← sub_pos, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    show (∫ v in (0 : ℝ)..(Real.pi / 2), (Real.cos v ^ 2 * E v - Real.sin v ^ 2 * E v)) =
      ∫ v in (0 : ℝ)..(Real.pi / 2), f v from intervalIntegral.integral_congr fun _ _ ↦ by ring,
    ← intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 4))
      (Continuous.intervalIntegrable (by fun_prop) (Real.pi / 4) (Real.pi / 2))]
  have hfold : (∫ v in (Real.pi / 4)..(Real.pi / 2), f v) =
      ∫ w in (0 : ℝ)..(Real.pi / 4), -((Real.cos w ^ 2 - Real.sin w ^ 2) * E' w) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      f (a := 0) (b := Real.pi / 4) (Real.pi / 2)
    simp only [sub_zero, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring,
      f, E, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at hsub
    rw [← hsub]; refine intervalIntegral.integral_congr fun w _ ↦ by dsimp [E']; ring
  rw [hfold, ← intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    show (∫ w in (0 : ℝ)..(Real.pi / 4), (f w + -((Real.cos w ^ 2 - Real.sin w ^ 2) * E' w))) =
      ∫ w in (0 : ℝ)..(Real.pi / 4), (Real.cos w ^ 2 - Real.sin w ^ 2) * (E w - E' w) from
    intervalIntegral.integral_congr fun _ _ ↦ by dsimp [f]; ring]
  have hpi4 : (0 : ℝ) < Real.pi / 4 := by positivity
  refine intervalIntegral.integral_pos hpi4 (Continuous.continuousOn (by fun_prop))
    (fun w hw ↦ by
      have h2w : 0 ≤ Real.cos (2 * w) := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hw.1, Real.pi_pos], by linarith [hw.2]⟩
      have hcs : 0 ≤ Real.cos w ^ 2 - Real.sin w ^ 2 := by
        linarith [Real.cos_two_mul' w, Real.sin_sq_add_cos_sq w]
      exact mul_nonneg hcs (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))))
    ⟨0, left_mem_Icc.2 hpi4.le, mul_pos (by simp) (sub_pos.2 (Real.exp_lt_exp.2 (by simp)))⟩

private lemma fin2_printed_pair_ineq :
    let θ : Fin 2 → ℝ := ![1, 2]
    let I : Fin 2 → ℝ := fun j ↦ (θ 1 - θ 0)⁻¹ *
      ∫ t in Ioo (-θ 1) (-θ 0),
        (θ j + t) / Real.sqrt (-∏ i : Fin 2, (θ i + t)) * Real.exp (1 * t) *
          (-1 + (1 / 2 : ℝ) * ∑ i : Fin 2 with i.val ≠ 0 ∧ i.val ≠ 1, (θ i + t)⁻¹)
    I 1 ≠ I 0 ∧
      -((θ 1 - θ 0)⁻¹) * ∫ t in Ioo (-θ 1) (-θ 0),
        (θ 0 + t) / Real.sqrt (-∏ i : Fin 2, (θ i + t)) * Real.exp (1 * t) *
          (-1 + (1 / 2 : ℝ) * ∑ i : Fin 2 with i.val ≠ 0 ∧ i.val ≠ 1, (θ i + t)⁻¹) ≠ I 1 := by
  intro θ I
  have hL := fin2_printed_pair_integral 0; have hR := fin2_printed_pair_integral 1
  simp only [↓reduceIte, Fin.reduceEq] at hL hR
  have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
  have hpos : 0 < ∫ v in (0 : ℝ)..(Real.pi / 2),
      Real.sin v ^ 2 * Real.exp (-(Real.cos v ^ 2 + 2 * Real.sin v ^ 2)) :=
    intervalIntegral.integral_pos hpi2 (Continuous.continuousOn (by fun_prop))
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      ⟨Real.pi / 2, right_mem_Icc.2 hpi2.le, by simp [Real.exp_pos]⟩
  have hlt := fin2_sin_sq_int_lt_cos_sq_int
  refine ⟨by dsimp [I]; rw [hR, hL]; linarith, ?_⟩
  dsimp [I]
  rw [show -((θ 1 - θ 0)⁻¹) * ∫ t in Ioo (-θ 1) (-θ 0), _ =
    -((θ 1 - θ 0)⁻¹ * ∫ t in Ioo (-θ 1) (-θ 0), _) by ring, hL, hR]; linarith

/-- Disproof of the printed `j = θ_{2r-1}` derivative formula
(`Univariate_integral_reduced.tex:918`) on `p = 2, θ = ![1, 2], s = 1`. -/
theorem section_two_two_printed_left_refuted :
    let θ : Fin 2 → ℝ := ![1, 2]
    let printedLeft : ℝ := (θ 1 - θ 0)⁻¹ *
      ∫ t in Ioo (-θ 1) (-θ 0),
        (θ 0 + t) / Real.sqrt (-∏ i : Fin 2, (θ i + t)) * Real.exp (1 * t) *
          (-1 + (1 / 2 : ℝ) * ∑ i : Fin 2 with i.val ≠ 0 ∧ i.val ≠ 1, (θ i + t)⁻¹)
    (∀ i, 0 < θ i) ∧ StrictMono θ ∧ 0 < (1 : ℝ) ∧
      ¬ HasDerivAt (fun x : ℝ ↦ branchCutIntegralPlus (Function.update θ 0 x) 0 1)
          printedLeft (θ 0) ∧
        fderiv ℝ (fun θ' : Fin 2 → ℝ ↦ branchCutIntegralPlus θ' 0 1) θ (Pi.single 0 1) ≠
          printedLeft := by
  let θ : Fin 2 → ℝ := ![1, 2]; have ⟨hθ_pos, hθ_mono⟩ := fin2_example_props
  have htrue := hasDerivAt_branchCutIntegralPlus_left hθ_mono (k := 0) (by omega) 1
  have hfdrv := fderiv_branchCutIntegralPlus_apply_left hθ_mono (k := 0) (by omega) 1
  have hneq := fin2_printed_pair_ineq.1; dsimp only at hneq
  refine ⟨hθ_pos, hθ_mono, one_pos, fun hbad ↦ hneq (htrue.unique hbad), ?_⟩
  change fderiv ℝ (fun θ' : Fin 2 → ℝ ↦ branchCutIntegralPlus θ' 0 1) θ
    (Pi.single ⟨2 * 0, by omega⟩ 1) ≠ _; rw [hfdrv]; exact hneq

/-- Disproof of the printed `j = θ_{2r}` derivative formula
(`Univariate_integral_reduced.tex:920`) on `p = 2, θ = ![1, 2], s = 1`. -/
theorem section_two_two_printed_right_refuted :
    let θ : Fin 2 → ℝ := ![1, 2]
    let printedRight : ℝ := (θ 1 - θ 0)⁻¹ *
      ∫ t in Ioo (-θ 1) (-θ 0),
        (θ 1 + t) / Real.sqrt (-∏ i : Fin 2, (θ i + t)) * Real.exp (1 * t) *
          (-1 + (1 / 2 : ℝ) * ∑ i : Fin 2 with i.val ≠ 0 ∧ i.val ≠ 1, (θ i + t)⁻¹)
    (∀ i, 0 < θ i) ∧ StrictMono θ ∧ 0 < (1 : ℝ) ∧
      ¬ HasDerivAt (fun x : ℝ ↦ branchCutIntegralPlus (Function.update θ 1 x) 0 1)
          printedRight (θ 1) ∧
        fderiv ℝ (fun θ' : Fin 2 → ℝ ↦ branchCutIntegralPlus θ' 0 1) θ (Pi.single 1 1) ≠
          printedRight := by
  let θ : Fin 2 → ℝ := ![1, 2]; have ⟨hθ_pos, hθ_mono⟩ := fin2_example_props
  have htrue := hasDerivAt_branchCutIntegralPlus_right hθ_mono (k := 0) (by omega) 1
  have hfdrv := fderiv_branchCutIntegralPlus_apply_right hθ_mono (k := 0) (by omega) 1
  have hneq := fin2_printed_pair_ineq.2; dsimp only at hneq
  refine ⟨hθ_pos, hθ_mono, one_pos, fun hbad ↦ hneq (htrue.unique hbad), ?_⟩
  change fderiv ℝ (fun θ' : Fin 2 → ℝ ↦ branchCutIntegralPlus θ' 0 1) θ
    (Pi.single ⟨2 * 0 + 1, by omega⟩ 1) ≠ _; rw [hfdrv]; exact hneq

/-- Disproof of the `e^t` vs `e^{s t}` mismatch (`Univariate_integral_reduced.tex:912, 917`) on
`p = 3, θ = ![1, 2, 3], k = 0, j = 2, s = 2`. -/
theorem section_two_two_printed_s_mismatch :
    let θ : Fin 3 → ℝ := ![1, 2, 3]
    let printedRHS : ℝ := -(1 / 2 : ℝ) *
      ∫ t in Ioo (-θ 1) (-θ 0),
        Real.exp (2 * t) / ((θ 2 + t) * Real.sqrt (-∏ i : Fin 3, (θ i + t)))
    (∀ i, 0 < θ i) ∧ StrictMono θ ∧ 0 < (2 : ℝ) ∧
      ¬ HasDerivAt (fun x : ℝ ↦ branchCutIntegralPlus (Function.update θ 2 x) 0 1)
          printedRHS (θ 2) ∧
        fderiv ℝ (fun θ' : Fin 3 → ℝ ↦ branchCutIntegralPlus θ' 0 1) θ (Pi.single 2 1) ≠
          printedRHS := by
  let θ : Fin 3 → ℝ := ![1, 2, 3]
  have hθ_pos : ∀ i : Fin 3, 0 < θ i := fun i ↦ by fin_cases i <;> norm_num [θ]
  have hθ_mono : StrictMono θ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [θ]
  have htrue := hasDerivAt_branchCutIntegralPlus_of_ne hθ_mono (k := 0) (by omega) 1
    (j := 2) (by decide) (by decide)
  have hfdrv := fderiv_branchCutIntegralPlus_apply_of_ne hθ_mono (k := 0) (by omega) 1
    (j := 2) (by decide) (by decide)
  let d : ℝ → ℝ := fun v ↦ (3 - (Real.cos v ^ 2 + 2 * Real.sin v ^ 2)) *
    Real.sqrt (3 - (Real.cos v ^ 2 + 2 * Real.sin v ^ 2))
  have hden_pos : ∀ v : ℝ, 0 < d v := fun v ↦ by
    have hb : 0 < 3 - (Real.cos v ^ 2 + 2 * Real.sin v ^ 2) := by
      have := Real.sin_sq_le_one v; linarith [Real.sin_sq_add_cos_sq v]
    exact mul_pos hb (Real.sqrt_pos.2 hb)
  have htrig : ∀ s : ℝ, (∫ t in Ioo (-θ 1) (-θ 0),
        Real.exp (s * t) / ((θ 2 + t) * Real.sqrt (-∏ i : Fin 3, (θ i + t)))) =
      2 * ∫ v in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-s * (Real.cos v ^ 2 + 2 * Real.sin v ^ 2)) / d v := fun s ↦ by
    have htr := weighted_branchCutPlus_eq_trig hθ_mono (k := 0) (by omega)
      (fun t ↦ Real.exp (s * t) / (θ 2 + t))
    change (∫ t in Ioo (-θ 1) (-θ 0),
        (Real.exp (s * t) / (θ 2 + t)) / Real.sqrt (-∏ i : Fin 3, (θ i + t))) = _ at htr
    rw [setIntegral_congr_fun measurableSet_Ioo (fun _ _ ↦ (div_div _ _ _).symm), htr]
    refine congrArg (2 * ·) (intervalIntegral.integral_congr fun v _ ↦ ?_)
    have h012 : θ ⟨2 * 0, by omega⟩ = 1 ∧ θ ⟨2 * 0 + 1, by omega⟩ = 2 ∧ θ 2 = 3 := by simp [θ]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ i.val ≠ 2 * 0 ∧ i.val ≠ 2 * 0 + 1) = {2} :=
      by decide
    rw [hfilt, Finset.prod_singleton, h012.1, h012.2.1, h012.2.2, one_mul]
    simp only [d, div_div, show s * -(Real.cos v ^ 2 + 2 * Real.sin v ^ 2) =
      -s * (Real.cos v ^ 2 + 2 * Real.sin v ^ 2) by ring,
      show (3 : ℝ) - Real.cos v ^ 2 - 2 * Real.sin v ^ 2 =
        3 - (Real.cos v ^ 2 + 2 * Real.sin v ^ 2) by ring,
      show (3 : ℝ) + -(Real.cos v ^ 2 + 2 * Real.sin v ^ 2) =
        3 - (Real.cos v ^ 2 + 2 * Real.sin v ^ 2) by ring]
  have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
  have hcont : ∀ s : ℝ, ContinuousOn
      (fun v ↦ Real.exp (-s * (Real.cos v ^ 2 + 2 * Real.sin v ^ 2)) / d v)
      (Icc 0 (Real.pi / 2)) := fun s ↦ ContinuousOn.div
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
    fun v _ ↦ (hden_pos v).ne'
  have hneq : -(1 / 2 : ℝ) * ∫ t in Ioo (-θ 1) (-θ 0),
        Real.exp (1 * t) / ((θ 2 + t) * Real.sqrt (-∏ i : Fin 3, (θ i + t))) ≠
      -(1 / 2 : ℝ) * ∫ t in Ioo (-θ 1) (-θ 0),
        Real.exp (2 * t) / ((θ 2 + t) * Real.sqrt (-∏ i : Fin 3, (θ i + t))) := by
    have hneg : ∀ x : ℝ, -(1 / 2 : ℝ) * (2 * x) = -x := fun _ ↦ by ring
    rw [htrig 1, htrig 2, hneg, hneg]; apply ne_of_lt
    rw [neg_lt_neg_iff, ← sub_pos, ← intervalIntegral.integral_sub
      ((hcont 1).intervalIntegrable_of_Icc hpi2.le)
      ((hcont 2).intervalIntegrable_of_Icc hpi2.le)]
    refine intervalIntegral.integral_pos hpi2 ((hcont 1).sub (hcont 2))
      (fun v _ ↦ by
        rw [← sub_div]
        have hpos : 0 ≤ Real.cos v ^ 2 + 2 * Real.sin v ^ 2 :=
          add_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (sq_nonneg _))
        exact div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))) (hden_pos v).le)
      ⟨0, left_mem_Icc.2 hpi2.le, by
        rw [← sub_div]; exact div_pos (sub_pos.2 (Real.exp_lt_exp.2 (by simp))) (hden_pos 0)⟩
  exact ⟨hθ_pos, hθ_mono, two_pos, fun hbad ↦ hneq (htrue.unique hbad), hfdrv ▸ hneq⟩

end MultiplicityDiff

end Papers.arxiv_2305_07434
