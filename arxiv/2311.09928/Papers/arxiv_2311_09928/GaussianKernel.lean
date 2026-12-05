module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarice Poon, Gabriel Peyré,
   "Super-resolved Lasso", arXiv:2311.09928v1, https://arxiv.org/abs/2311.09928v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2311_09928.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Gaussian Deconvolution Kernel and `L²(ℝ)` Operator

Formalizes the Gaussian deconvolution operator
`φ(x) = (2 / (π σ²))^{1/4} exp(-(x - ·)² / σ²) ∈ L²(ℝ)`, its translation-invariant kernel
`κ(x) = exp(-x² / (2 σ²))`, normalized Hermite derivatives `κ̃_ℓ` (`0 ≤ ℓ ≤ 4`), `C³` regularity
in `L²(ℝ)`, and exact `L²(ℝ)` norms of `φ, φ', φ'', φ'''`. Lemmas `lem:gauss1` and `lem:gauss2`
are proved in `Papers.arxiv_2311_09928.GaussianKernelBounds`.

## Main declarations

- `gaussianKernel`, `contDiff_gaussianKernel`, `contDiff_four_gaussianKernel`,
  `deriv_gaussianKernel`, `iteratedDeriv_{two,three,four}_gaussianKernel`,
  `gaussianKernel_curvature_ratio`, `normKernel_gaussianKernel_{one,two,three,four,bound}`.
- `gaussianAtom`, `isTranslationInvariantKernel_gaussianAtom`, `contDiff_three_gaussianAtom`,
  `contDiff_two_gaussianAtom`, `contDiff_two_normalizedDeriv_gaussianAtom`,
  `contDiff_two_srAtoms_gaussianAtom`, `norm_gaussianAtom`, `norm_deriv_gaussianAtom`,
  `norm_iteratedDeriv_two_gaussianAtom`, `norm_iteratedDeriv_two_gaussianAtom_le`,
  `norm_iteratedDeriv_three_gaussianAtom`.

## Source correspondence

- `arXiv:2311.09928`, Section 5.3 (`sections/trans-inv-kernels.tex`: L261–311).
-/

namespace Papers.arxiv_2311_09928

open scoped RealInnerProductSpace Topology ContDiff
open MeasureTheory Filter Set

public section

section GaussianKernelBasic

/-- Gaussian deconvolution kernel `κ(x) = exp(-x² / (2 σ²))`. -/
noncomputable def gaussianKernel (σ x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * σ ^ 2))

lemma gaussianKernel_def (σ : ℝ) :
    gaussianKernel σ = fun x ↦ Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by rfl

@[simp]
lemma gaussianKernel_apply (σ x : ℝ) :
    gaussianKernel σ x = Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by rfl

lemma gaussianKernel_zero (σ : ℝ) : gaussianKernel σ 0 = 1 := by simp [gaussianKernel_apply]

lemma gaussianKernel_neg (σ x : ℝ) : gaussianKernel σ (-x) = gaussianKernel σ x := by
  simp [gaussianKernel_apply]

/-- The Gaussian kernel is smooth (`C^∞`). -/
theorem contDiff_gaussianKernel (σ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (gaussianKernel σ) := by
  rw [gaussianKernel_def]
  exact Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const (2 * σ ^ 2))

/-- The Gaussian kernel is `C^4`. -/
theorem contDiff_four_gaussianKernel (σ : ℝ) : ContDiff ℝ 4 (gaussianKernel σ) :=
  (contDiff_gaussianKernel σ).of_le (by simp)

private lemma hasDerivAt_gaussian_poly (σ : ℝ) (hσ : 0 < σ) (P P' : ℝ → ℝ)
    (hP : ∀ x, HasDerivAt P (P' x) x) (x : ℝ) :
    HasDerivAt (fun t ↦ P t * Real.exp (-t ^ 2 / (2 * σ ^ 2)))
      ((P' x - P x * (x / σ ^ 2)) * Real.exp (-x ^ 2 / (2 * σ ^ 2))) x := by
  have hexp : HasDerivAt (fun t ↦ Real.exp (-t ^ 2 / (2 * σ ^ 2)))
      (Real.exp (-x ^ 2 / (2 * σ ^ 2)) * (-(x / σ ^ 2))) x := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * σ ^ 2)) (-(x / σ ^ 2)) x := by
      convert (hp.const_mul (-1)).div_const (2 * σ ^ 2) using 1
      · ext t; ring
      · field_simp [pow_ne_zero 2 hσ.ne']
    exact h1.exp
  convert (hP x).mul hexp using 1; ring

/-- First derivative of `gaussianKernel σ`. -/
theorem deriv_gaussianKernel {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    deriv (gaussianKernel σ) x = -(x / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  have h : HasDerivAt (gaussianKernel σ) (-(x / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2))) x := by
    simpa [gaussianKernel_def] using hasDerivAt_gaussian_poly σ hσ (fun _ ↦ 1) (fun _ ↦ 0)
      (fun t ↦ hasDerivAt_const t (1 : ℝ)) x
  exact h.deriv

/-- Second derivative of `gaussianKernel σ`. -/
theorem iteratedDeriv_two_gaussianKernel {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    iteratedDeriv 2 (gaussianKernel σ) x =
      ((x ^ 2 - σ ^ 2) / σ ^ 4) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (gaussianKernel σ) = fun t ↦ -(t / σ ^ 2) * Real.exp (-t ^ 2 / (2 * σ ^ 2)) from
      funext (deriv_gaussianKernel hσ)]
  have hP : ∀ t, HasDerivAt (fun u : ℝ ↦ -(u / σ ^ 2)) (-(1 / σ ^ 2)) t := fun t ↦ by
    convert ((hasDerivAt_id t).div_const (σ ^ 2)).const_mul (-1) using 1
    · ext u; dsimp [id]; ring
    · ring
  convert (hasDerivAt_gaussian_poly σ hσ _ _ hP x).deriv using 1
  field_simp [pow_ne_zero 2 hσ.ne']; ring

/-- Second derivative of `gaussianKernel σ` at `0` equals `-1 / σ²`. -/
theorem iteratedDeriv_two_gaussianKernel_zero {σ : ℝ} (hσ : 0 < σ) :
    iteratedDeriv 2 (gaussianKernel σ) 0 = -(1 / σ ^ 2) := by
  rw [iteratedDeriv_two_gaussianKernel hσ 0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, neg_zero,
    zero_div, Real.exp_zero, mul_one]
  field_simp [pow_ne_zero 2 hσ.ne']

/-- `|κ''(0)| = 1 / σ²` for `gaussianKernel σ`. -/
theorem abs_iteratedDeriv_two_gaussianKernel_zero {σ : ℝ} (hσ : 0 < σ) :
    |iteratedDeriv 2 (gaussianKernel σ) 0| = 1 / σ ^ 2 := by
  rw [iteratedDeriv_two_gaussianKernel_zero hσ, abs_neg,
    abs_of_pos (div_pos one_pos (sq_pos_of_pos hσ))]

/-- `√|κ''(0)| = 1 / σ` for `gaussianKernel σ`. -/
theorem sqrt_abs_iteratedDeriv_two_gaussianKernel_zero {σ : ℝ} (hσ : 0 < σ) :
    Real.sqrt |iteratedDeriv 2 (gaussianKernel σ) 0| = 1 / σ := by
  rw [abs_iteratedDeriv_two_gaussianKernel_zero hσ, Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_sq hσ.le]

/-- Third derivative of `gaussianKernel σ`. -/
theorem iteratedDeriv_three_gaussianKernel {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    iteratedDeriv 3 (gaussianKernel σ) x =
      ((-x ^ 3 + 3 * σ ^ 2 * x) / σ ^ 6) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  rw [iteratedDeriv_succ,
    show iteratedDeriv 2 (gaussianKernel σ) =
      fun t ↦ ((t ^ 2 - σ ^ 2) / σ ^ 4) * Real.exp (-t ^ 2 / (2 * σ ^ 2)) from
      funext (iteratedDeriv_two_gaussianKernel hσ)]
  have hP : ∀ t, HasDerivAt (fun u : ℝ ↦ (u ^ 2 - σ ^ 2) / σ ^ 4) (2 * t / σ ^ 4) t := fun t ↦
    (by simpa using (hasDerivAt_pow 2 t).sub_const (σ ^ 2) :
      HasDerivAt (fun u : ℝ ↦ u ^ 2 - σ ^ 2) (2 * t) t).div_const (σ ^ 4)
  convert (hasDerivAt_gaussian_poly σ hσ _ _ hP x).deriv using 1
  field_simp [pow_ne_zero 2 hσ.ne']; ring

/-- Fourth derivative of `gaussianKernel σ`. -/
theorem iteratedDeriv_four_gaussianKernel {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    iteratedDeriv 4 (gaussianKernel σ) x =
      ((x ^ 4 - 6 * σ ^ 2 * x ^ 2 + 3 * σ ^ 4) / σ ^ 8) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  rw [iteratedDeriv_succ,
    show iteratedDeriv 3 (gaussianKernel σ) =
      fun t ↦ ((-t ^ 3 + 3 * σ ^ 2 * t) / σ ^ 6) * Real.exp (-t ^ 2 / (2 * σ ^ 2)) from
      funext (iteratedDeriv_three_gaussianKernel hσ)]
  have hP : ∀ t, HasDerivAt (fun u : ℝ ↦ (-u ^ 3 + 3 * σ ^ 2 * u) / σ ^ 6)
      ((-3 * t ^ 2 + 3 * σ ^ 2) / σ ^ 6) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -u ^ 3) (-3 * t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).const_mul (-1) using 1
      · ext u; ring
      · ring
    exact (h1.add (by simpa using (hasDerivAt_id t).const_mul (3 * σ ^ 2))).div_const (σ ^ 6)
  convert (hasDerivAt_gaussian_poly σ hσ _ _ hP x).deriv using 1
  field_simp [pow_ne_zero 2 hσ.ne']; ring

/-- Fourth derivative of `gaussianKernel σ` at `0` equals `3 / σ⁴`. -/
theorem iteratedDeriv_four_gaussianKernel_zero {σ : ℝ} (hσ : 0 < σ) :
    iteratedDeriv 4 (gaussianKernel σ) 0 = 3 / σ ^ 4 := by
  rw [iteratedDeriv_four_gaussianKernel hσ 0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self,
    zero_add, neg_zero, zero_div, Real.exp_zero, mul_one]
  field_simp [pow_ne_zero 2 hσ.ne']

/-- Curvature ratio `κ''(0)² / κ''''(0) = 1 / 3` for the Gaussian kernel. -/
theorem gaussianKernel_curvature_ratio {σ : ℝ} (hσ : 0 < σ) :
    iteratedDeriv 2 (gaussianKernel σ) 0 ^ 2 / iteratedDeriv 4 (gaussianKernel σ) 0 = 1 / 3 := by
  rw [iteratedDeriv_two_gaussianKernel_zero hσ, iteratedDeriv_four_gaussianKernel_zero hσ]
  field_simp [hσ.ne']

/-- The Gaussian curvature ratio satisfies `κ''(0)² / κ''''(0) < (4 / 5)²`. -/
theorem gaussianKernel_curvature_ratio_lt {σ : ℝ} (hσ : 0 < σ) :
    iteratedDeriv 2 (gaussianKernel σ) 0 ^ 2 / iteratedDeriv 4 (gaussianKernel σ) 0 <
      (4 / 5 : ℝ) ^ 2 := by
  rw [gaussianKernel_curvature_ratio hσ]; norm_num

private lemma normKernel_gaussianKernel_eq {σ : ℝ} (hσ : 0 < σ) (j : ℕ) (x : ℝ) :
    normKernel (gaussianKernel σ) j x = iteratedDeriv j (gaussianKernel σ) x * σ ^ j := by
  rw [normKernel_def, abs_iteratedDeriv_two_gaussianKernel_zero hσ]
  have h1 : (1 / σ ^ 2 : ℝ) = σ ^ (-2 : ℝ) := by
    rw [one_div, ← Real.rpow_natCast σ 2, ← Real.rpow_neg hσ.le]; norm_num
  rw [h1, ← Real.rpow_mul hσ.le, show (-2 : ℝ) * (-(j : ℝ) / 2) = (j : ℝ) by ring,
    Real.rpow_natCast]

private lemma neg_sq_div_two_sq {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    -x ^ 2 / (2 * σ ^ 2) = -(x / σ) ^ 2 / 2 := by field_simp [hσ.ne']

/-- Explicit normalized derivatives `κ̃_ℓ` of `gaussianKernel σ` for `ℓ = 1`. -/
theorem normKernel_gaussianKernel_one {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    normKernel (gaussianKernel σ) 1 x = -(x / σ) * Real.exp (-(x / σ) ^ 2 / 2) := by
  rw [normKernel_gaussianKernel_eq hσ 1, iteratedDeriv_one, deriv_gaussianKernel hσ,
    neg_sq_div_two_sq hσ]; field_simp [hσ.ne']

/-- Explicit normalized derivatives `κ̃_ℓ` of `gaussianKernel σ` for `ℓ = 2`. -/
theorem normKernel_gaussianKernel_two {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    normKernel (gaussianKernel σ) 2 x = ((x / σ) ^ 2 - 1) * Real.exp (-(x / σ) ^ 2 / 2) := by
  rw [normKernel_gaussianKernel_eq hσ 2, iteratedDeriv_two_gaussianKernel hσ,
    neg_sq_div_two_sq hσ]; field_simp [hσ.ne']

/-- Explicit normalized derivatives `κ̃_ℓ` of `gaussianKernel σ` for `ℓ = 3`. -/
theorem normKernel_gaussianKernel_three {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    normKernel (gaussianKernel σ) 3 x =
      (-(x / σ) ^ 3 + 3 * (x / σ)) * Real.exp (-(x / σ) ^ 2 / 2) := by
  rw [normKernel_gaussianKernel_eq hσ 3, iteratedDeriv_three_gaussianKernel hσ,
    neg_sq_div_two_sq hσ]; field_simp [hσ.ne']

/-- Explicit normalized derivatives `κ̃_ℓ` of `gaussianKernel σ` for `ℓ = 4`. -/
theorem normKernel_gaussianKernel_four {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    normKernel (gaussianKernel σ) 4 x =
      ((x / σ) ^ 4 - 6 * (x / σ) ^ 2 + 3) * Real.exp (-(x / σ) ^ 2 / 2) := by
  rw [normKernel_gaussianKernel_eq hσ 4, iteratedDeriv_four_gaussianKernel hσ,
    neg_sq_div_two_sq hσ]; field_simp [hσ.ne']

/-- Degree-2 Taylor lower bound `1 + y + y² / 2 ≤ exp(y)` for `y ≥ 0`. -/
lemma exp_ge_poly_two {y : ℝ} (hy : 0 ≤ y) : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 3
  simp [Finset.sum_range_succ, Nat.factorial] at h; linarith

/-- Degree-3 Taylor lower bound `1 + y + y² / 2 + y³ / 6 ≤ exp(y)` for `y ≥ 0`. -/
lemma exp_ge_poly_three {y : ℝ} (hy : 0 ≤ y) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 4
  simp [Finset.sum_range_succ, Nat.factorial] at h; linarith

/-- Uniform `σ`-independent bound `|κ̃_ℓ(x)| ≤ 6` for `0 ≤ ℓ ≤ 4`. -/
theorem normKernel_gaussianKernel_bound {σ : ℝ} (hσ : 0 < σ) {ℓ : ℕ} (hℓ : ℓ ≤ 4) (x : ℝ) :
    |normKernel (gaussianKernel σ) ℓ x| ≤ 6 := by
  set u := x / σ
  have hexp2 := exp_ge_poly_two (show 0 ≤ u ^ 2 / 2 by positivity)
  have hexp3 := exp_ge_poly_three (show 0 ≤ u ^ 2 / 2 by positivity)
  have hmul (c : ℝ) (hc : |c| ≤ 6 * Real.exp (u ^ 2 / 2)) :
      |c * Real.exp (-u ^ 2 / 2)| ≤ 6 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), show Real.exp (-u ^ 2 / 2) =
      (Real.exp (u ^ 2 / 2))⁻¹ by rw [← Real.exp_neg]; congr 1; ring,
      mul_inv_le_iff₀ (Real.exp_pos _)]
    exact hc
  interval_cases ℓ
  · rw [normKernel_zero, gaussianKernel_apply, neg_sq_div_two_sq hσ]
    simpa using hmul 1 (by rw [abs_one]; nlinarith [sq_nonneg u])
  · rw [normKernel_gaussianKernel_one hσ]
    exact hmul (-u) (by rw [abs_neg]; nlinarith [sq_abs u, sq_nonneg (|u| - 1)])
  · rw [normKernel_gaussianKernel_two hσ]
    exact hmul (u ^ 2 - 1) (abs_le.mpr ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u]⟩)
  · rw [normKernel_gaussianKernel_three hσ]
    refine hmul (-u ^ 3 + 3 * u) ?_
    have h1 : |-u ^ 3 + 3 * u| ≤ |u| ^ 3 + 3 * |u| := (abs_add_le _ _).trans_eq
      (by rw [abs_neg, abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)])
    have h2 : |u| ^ 3 + 3 * |u| ≤ 6 * (1 + u ^ 2 / 2 + (u ^ 2 / 2) ^ 2 / 2) := by
      rw [(sq_abs u).symm]
      nlinarith [sq_nonneg (|u| ^ 2 - 2 * |u|), sq_nonneg (|u| - 1), abs_nonneg u]
    nlinarith
  · rw [normKernel_gaussianKernel_four hσ]
    refine hmul (u ^ 4 - 6 * u ^ 2 + 3) (abs_le.mpr ⟨?_, ?_⟩)
    · nlinarith [sq_nonneg (u ^ 2 - 2), sq_nonneg u]
    · have hpoly : u ^ 4 - 6 * u ^ 2 + 3 ≤
          6 * (1 + u ^ 2 / 2 + (u ^ 2 / 2) ^ 2 / 2 + (u ^ 2 / 2) ^ 3 / 6) := by
        nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) (sq_nonneg (u ^ 2 - 1))]
      nlinarith

end GaussianKernelBasic

section GaussianOperatorL2

/-- Normalization constant `(2 / (π σ²))^{1/4}` of the `L²(ℝ)` Gaussian deconvolution atom. -/
noncomputable def gaussianAtomConst (σ : ℝ) : ℝ :=
  (2 / (Real.pi * σ ^ 2)) ^ ((1 : ℝ) / 4)

lemma gaussianAtomConst_pos {σ : ℝ} (hσ : 0 < σ) : 0 < gaussianAtomConst σ :=
  Real.rpow_pos_of_pos (div_pos two_pos (mul_pos Real.pi_pos (sq_pos_of_pos hσ))) _

lemma gaussianAtomConst_sq {σ : ℝ} (hσ : 0 < σ) :
    gaussianAtomConst σ ^ 2 = Real.sqrt (2 / (Real.pi * σ ^ 2)) := by
  rw [gaussianAtomConst, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity : 0 ≤ 2 / (Real.pi * σ ^ 2))]
  norm_num

/-- Pointwise Gaussian atom profile `t ↦ (2 / (π σ²))^{1/4} exp(-(x - t)² / σ²)`. -/
noncomputable def gaussianAtomFun (σ x t : ℝ) : ℝ :=
  gaussianAtomConst σ * Real.exp (-(x - t) ^ 2 / σ ^ 2)

private lemma abs_pow_mul_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (k : ℕ) (u : ℝ) :
    |u| ^ k * Real.exp (-a * u ^ 2) ≤
      (1 + (2 * k : ℝ) / a) ^ k * Real.exp (-(a / 2) * u ^ 2) := by
  have hfactor : Real.exp (-a * u ^ 2) =
      Real.exp (-(a / 2) * u ^ 2) * Real.exp (-(a / 2) * u ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hfactor, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [pow_zero, one_mul, Real.exp_le_one_iff]; nlinarith [sq_nonneg u]
  · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    set c : ℝ := a / (2 * k)
    have hc : 0 < c := div_pos ha (by positivity)
    have hc_inv : 1 / c = (2 * k : ℝ) / a := by simp only [c]; field_simp [ha.ne', hkpos.ne']
    have hstep : |u| * Real.exp (-c * u ^ 2) ≤ 1 + (2 * k : ℝ) / a := by
      have hexp : 1 + c * u ^ 2 ≤ Real.exp (c * u ^ 2) := by
        linarith [Real.add_one_le_exp (c * u ^ 2)]
      rw [show -c * u ^ 2 = -(c * u ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      have hmul : |u| ≤ (1 + (2 * k : ℝ) / a) * (1 + c * u ^ 2) := by
        rw [← hc_inv, show (1 + 1 / c) * (1 + c * u ^ 2) = 1 + 1 / c + c * u ^ 2 + u ^ 2 by
          field_simp [hc.ne']; ring]
        nlinarith [one_div_pos.mpr hc, mul_nonneg hc.le (sq_nonneg u), sq_abs u,
          sq_nonneg (|u| - 1 / 2)]
      exact le_trans hmul (mul_le_mul_of_nonneg_left hexp (by positivity))
    have hpow := pow_le_pow_left₀ (by positivity) hstep k
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    rwa [show (k : ℝ) * (-c * u ^ 2) = -(a / 2) * u ^ 2 by simp only [c]; field_simp [hkpos.ne']]
      at hpow

private lemma integrable_poly_exp_shift {a : ℝ} (ha : 0 < a) (x : ℝ) (k : ℕ) :
    Integrable (fun t : ℝ ↦ |t - x| ^ k * Real.exp (-a * (t - x) ^ 2)) volume := by
  have hbase : Integrable (fun u : ℝ ↦ |u| ^ k * Real.exp (-a * u ^ 2)) volume := by
    have hint : Integrable (fun u : ℝ ↦ (1 + (2 * k : ℝ) / a) ^ k *
        Real.exp (-(a / 2) * u ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (half_pos ha)).const_mul ((1 + (2 * k : ℝ) / a) ^ k)
    refine hint.mono' ((continuous_abs.pow k).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (abs_nonneg u) k),
      abs_of_pos (Real.exp_pos _)]
    exact abs_pow_mul_exp_neg_mul_sq_le ha k u
  exact hbase.comp_sub_right x

private lemma integrable_pow_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun u : ℝ ↦ u ^ k * Real.exp (-a * u ^ 2)) volume := by
  have hint : Integrable (fun u : ℝ ↦ |u| ^ k * Real.exp (-a * u ^ 2)) volume := by
    simpa using integrable_poly_exp_shift ha 0 k
  refine hint.mono' ((continuous_id.pow k).mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]

private lemma integral_pow_add_two_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∫ u : ℝ, u ^ (m + 2) * Real.exp (-a * u ^ 2) =
      ((m + 1 : ℝ) / (2 * a)) * ∫ u : ℝ, u ^ m * Real.exp (-a * u ^ 2) := by
  let F : ℝ → ℝ := fun u ↦ -(u ^ (m + 1) / (2 * a)) * Real.exp (-a * u ^ 2)
  let F' : ℝ → ℝ := fun u ↦ u ^ (m + 2) * Real.exp (-a * u ^ 2) -
    ((m + 1 : ℝ) / (2 * a)) * (u ^ m * Real.exp (-a * u ^ 2))
  have hderiv : ∀ u : ℝ, HasDerivAt F (F' u) u := fun u ↦ by
    have hP : HasDerivAt (fun t : ℝ ↦ -(t ^ (m + 1) / (2 * a)))
        (-((m + 1 : ℝ) * u ^ m / (2 * a))) u := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1)) ((m + 1 : ℝ) * u ^ m) u := by
        simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (m + 1) u
      convert (hp.div_const (2 * a)).const_mul (-1) using 1
      · ext t; ring
      · ring
    have hE : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t ^ 2))
        (Real.exp (-a * u ^ 2) * (-2 * a * u)) u :=
      (by convert (hasDerivAt_pow 2 u).const_mul (-a) using 1; ring :
        HasDerivAt (fun t : ℝ ↦ -a * t ^ 2) (-2 * a * u) u).exp
    convert hP.mul hE using 1; dsimp only [F']; field_simp [ha.ne']; ring
  have hint1 := integrable_pow_mul_exp_neg_mul_sq ha (m + 2)
  have hint2 := (integrable_pow_mul_exp_neg_mul_sq ha m).const_mul ((m + 1 : ℝ) / (2 * a))
  have htop_exp : Tendsto (fun u : ℝ ↦ Real.exp (-(a / 2) * u ^ 2)) atTop (𝓝 0) := by
    rw [show (fun u : ℝ ↦ Real.exp (-(a / 2) * u ^ 2)) =
      Real.exp ∘ fun u : ℝ ↦ -((a / 2) * u ^ 2) by ext u; simp [neg_mul]]
    exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (half_pos ha)))
  have hbot_exp : Tendsto (fun u : ℝ ↦ Real.exp (-(a / 2) * u ^ 2)) atBot (𝓝 0) := by
    rw [show (fun u : ℝ ↦ Real.exp (-(a / 2) * u ^ 2)) =
      (fun u : ℝ ↦ Real.exp (-(a / 2) * u ^ 2)) ∘ Neg.neg by ext u; simp]
    exact htop_exp.comp Filter.tendsto_neg_atBot_atTop
  have htend {l : Filter ℝ} (hl : Tendsto (fun u : ℝ ↦ Real.exp (-(a / 2) * u ^ 2)) l (𝓝 0)) :
      Tendsto F l (𝓝 0) := by
    let C : ℝ := (1 + (2 * (m + 1 : ℕ) : ℝ) / a) ^ (m + 1)
    have h1 : Tendsto (fun u : ℝ ↦ u ^ (m + 1) * Real.exp (-a * u ^ 2)) l (𝓝 0) :=
      squeeze_zero_norm (a := fun u : ℝ ↦ C * Real.exp (-(a / 2) * u ^ 2)) (fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
        exact abs_pow_mul_exp_neg_mul_sq_le ha (m + 1) u)
        (by simpa [mul_zero] using hl.const_mul C)
    rw [show F = fun u ↦ (-(1 / (2 * a))) * (u ^ (m + 1) * Real.exp (-a * u ^ 2)) by
      ext u; dsimp only [F]; ring]
    simpa [mul_zero] using h1.const_mul (-(1 / (2 * a)))
  have hzero : ∫ u : ℝ, F' u = 0 := by
    simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv (hint1.sub hint2)
      (htend hbot_exp) (htend htop_exp)
  have hsub : ∫ u : ℝ, F' u = (∫ u : ℝ, u ^ (m + 2) * Real.exp (-a * u ^ 2)) -
      ((m + 1 : ℝ) / (2 * a)) * ∫ u : ℝ, u ^ m * Real.exp (-a * u ^ 2) := by
    dsimp only [F']; rw [integral_sub hint1 hint2, integral_const_mul]
  linarith

private lemma gaussian_const_sq_mul_sqrt {σ : ℝ} (hσ : 0 < σ) :
    gaussianAtomConst σ ^ 2 * Real.sqrt (Real.pi / (2 / σ ^ 2)) = 1 := by
  rw [gaussianAtomConst_sq hσ, show Real.pi / (2 / σ ^ 2) = Real.pi * σ ^ 2 / 2 by
    field_simp [hσ.ne'], ← Real.sqrt_mul (by positivity)]
  have hne : Real.pi * σ ^ 2 ≠ 0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hσ.ne')
  rw [show (2 / (Real.pi * σ ^ 2)) * (Real.pi * σ ^ 2 / 2) = 1 by field_simp [hne], Real.sqrt_one]

private lemma gaussian_even_poly_integral {σ : ℝ} (hσ : 0 < σ) (c0 c2 c4 c6 : ℝ) :
    gaussianAtomConst σ ^ 2 *
      ∫ u : ℝ, (c0 + c2 * u ^ 2 + c4 * u ^ 4 + c6 * u ^ 6) * Real.exp (-(2 / σ ^ 2) * u ^ 2) =
      c0 + c2 * (σ ^ 2 / 4) + c4 * (3 * σ ^ 4 / 16) + c6 * (15 * σ ^ 6 / 64) := by
  have ha : 0 < 2 / σ ^ 2 := div_pos two_pos (sq_pos_of_pos hσ)
  set S := Real.sqrt (Real.pi / (2 / σ ^ 2))
  let f (k : ℕ) (c u : ℝ) : ℝ := c * (u ^ k * Real.exp (-(2 / σ ^ 2) * u ^ 2))
  have hi (k : ℕ) (c : ℝ) : Integrable (f k c) volume :=
    (integrable_pow_mul_exp_neg_mul_sq ha k).const_mul c
  have h02 : Integrable (fun u ↦ f 0 c0 u + f 2 c2 u) volume := (hi 0 c0).add (hi 2 c2)
  have h024 : Integrable (fun u ↦ f 0 c0 u + f 2 c2 u + f 4 c4 u) volume := h02.add (hi 4 c4)
  have hsplit : (fun u : ℝ ↦ (c0 + c2 * u ^ 2 + c4 * u ^ 4 + c6 * u ^ 6) *
      Real.exp (-(2 / σ ^ 2) * u ^ 2)) =
      fun u ↦ f 0 c0 u + f 2 c2 u + f 4 c4 u + f 6 c6 u := by ext u; dsimp [f]; ring
  rw [hsplit, integral_add h024 (hi 6 c6), integral_add h02 (hi 4 c4),
    integral_add (hi 0 c0) (hi 2 c2)]
  simp only [f, pow_zero, one_mul, integral_const_mul]
  have hm2 : ∫ u : ℝ, u ^ 2 * Real.exp (-(2 / σ ^ 2) * u ^ 2) = (σ ^ 2 / 4) * S := by
    have h := integral_pow_add_two_mul_exp_neg_mul_sq ha 0
    simp only [Nat.cast_zero, zero_add, pow_zero, one_mul, integral_gaussian] at h
    rw [h]; congr 1; field_simp [hσ.ne']; ring
  have hm4 : ∫ u : ℝ, u ^ 4 * Real.exp (-(2 / σ ^ 2) * u ^ 2) = (3 * σ ^ 4 / 16) * S := by
    have h := integral_pow_add_two_mul_exp_neg_mul_sq ha 2
    rw [hm2] at h; rw [show (4 : ℕ) = 2 + 2 by rfl, h, ← mul_assoc]; congr 1
    push_cast; field_simp [hσ.ne']; ring
  have hm6 : ∫ u : ℝ, u ^ 6 * Real.exp (-(2 / σ ^ 2) * u ^ 2) = (15 * σ ^ 6 / 64) * S := by
    have h := integral_pow_add_two_mul_exp_neg_mul_sq ha 4
    rw [hm4] at h; rw [show (6 : ℕ) = 4 + 2 by rfl, h, ← mul_assoc]; congr 1
    push_cast; field_simp [hσ.ne']; ring
  rw [integral_gaussian, hm2, hm4, hm6]
  calc gaussianAtomConst σ ^ 2 *
        (c0 * S + c2 * (σ ^ 2 / 4 * S) + c4 * (3 * σ ^ 4 / 16 * S) + c6 * (15 * σ ^ 6 / 64 * S))
      = (c0 + c2 * (σ ^ 2 / 4) + c4 * (3 * σ ^ 4 / 16) + c6 * (15 * σ ^ 6 / 64)) *
        (gaussianAtomConst σ ^ 2 * S) := by ring
    _ = _ := by rw [gaussian_const_sq_mul_sqrt hσ, mul_one]

private lemma memLp_poly_exp_shift {σ : ℝ} (hσ : 0 < σ) (x c : ℝ) (k : ℕ) :
    MemLp (fun t : ℝ ↦ c * (x - t) ^ k * Real.exp (-(x - t) ^ 2 / σ ^ 2)) 2 volume := by
  have hcont : Continuous (fun t : ℝ ↦ c * (x - t) ^ k * Real.exp (-(x - t) ^ 2 / σ ^ 2)) :=
    ((continuous_const.mul ((continuous_const.sub continuous_id).pow k)).mul
      (Real.continuous_exp.comp (((continuous_const.sub continuous_id).pow 2).neg.div_const _)))
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  have hfun : (fun t : ℝ ↦ (c * (x - t) ^ k * Real.exp (-(x - t) ^ 2 / σ ^ 2)) ^ 2) =
      fun t : ℝ ↦ c ^ 2 * (|t - x| ^ (2 * k) * Real.exp (-(2 / σ ^ 2) * (t - x) ^ 2)) := by
    ext t
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul,
      show ((x - t) ^ k) ^ 2 = |t - x| ^ (2 * k) by
        rw [← pow_mul, mul_comm k 2, pow_mul, ← sq_abs, abs_sub_comm, ← pow_mul],
      show (2 : ℕ) * (-(x - t) ^ 2 / σ ^ 2) = -(2 / σ ^ 2) * (t - x) ^ 2 by push_cast; ring]
    ring
  rw [hfun]
  exact (integrable_poly_exp_shift (div_pos two_pos (sq_pos_of_pos hσ)) x (2 * k)).const_mul _

/-- The Gaussian atom profile belongs to `L²(ℝ)`. -/
theorem memLp_gaussianAtomFun {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    MemLp (gaussianAtomFun σ x) 2 volume := by
  convert memLp_poly_exp_shift hσ x (gaussianAtomConst σ) 0 using 1
  ext t; simp [gaussianAtomFun]

/-- Concrete infinite-dimensional `L²(ℝ)` Gaussian deconvolution atom
`φ(x) = (2 / (π σ²))^{1/4} exp(-(x - ·)² / σ²)`. -/
noncomputable def gaussianAtom (σ : ℝ) (hσ : 0 < σ) (x : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_gaussianAtomFun hσ x).toLp (gaussianAtomFun σ x)

/-- Exact translation-invariant kernel identity
`⟪φ(x), φ(x')⟫_{L²} = exp(-(x - x')² / (2 σ²))`. -/
theorem isTranslationInvariantKernel_gaussianAtom {σ : ℝ} (hσ : 0 < σ) :
    IsTranslationInvariantKernel (gaussianAtom σ hσ) (gaussianKernel σ) := by
  rw [isTranslationInvariantKernel_iff]; intro x x'
  rw [gaussianAtom, gaussianAtom, MeasureTheory.L2.inner_def]
  have hae : (fun t ↦ ⟪(memLp_gaussianAtomFun hσ x).toLp (gaussianAtomFun σ x) t,
      (memLp_gaussianAtomFun hσ x').toLp (gaussianAtomFun σ x') t⟫) =ᵐ[volume]
      fun t ↦ gaussianAtomFun σ x t * gaussianAtomFun σ x' t := by
    filter_upwards [(memLp_gaussianAtomFun hσ x).coeFn_toLp,
      (memLp_gaussianAtomFun hσ x').coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, real_inner_eq_re_inner]; simp [mul_comm]
  rw [integral_congr_ae hae]
  have hfun : (fun t : ℝ ↦ gaussianAtomFun σ x t * gaussianAtomFun σ x' t) =
      fun t : ℝ ↦ (gaussianAtomConst σ ^ 2 * Real.exp (-(x - x') ^ 2 / (2 * σ ^ 2))) *
        Real.exp (-(2 / σ ^ 2) * (t - (x + x') / 2) ^ 2) := by
    ext t; simp only [gaussianAtomFun]
    rw [show gaussianAtomConst σ * Real.exp (-(x - t) ^ 2 / σ ^ 2) *
        (gaussianAtomConst σ * Real.exp (-(x' - t) ^ 2 / σ ^ 2)) =
        gaussianAtomConst σ ^ 2 *
          (Real.exp (-(x - t) ^ 2 / σ ^ 2) * Real.exp (-(x' - t) ^ 2 / σ ^ 2)) by ring,
      ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2; field_simp [pow_ne_zero 2 hσ.ne']; ring
  rw [hfun, integral_const_mul, integral_sub_right_eq_self
    (fun u : ℝ ↦ Real.exp (-(2 / σ ^ 2) * u ^ 2)) ((x + x') / 2), integral_gaussian (2 / σ ^ 2)]
  calc gaussianAtomConst σ ^ 2 * Real.exp (-(x - x') ^ 2 / (2 * σ ^ 2)) *
        Real.sqrt (Real.pi / (2 / σ ^ 2))
      = (gaussianAtomConst σ ^ 2 * Real.sqrt (Real.pi / (2 / σ ^ 2))) *
          Real.exp (-(x - x') ^ 2 / (2 * σ ^ 2)) := by ring
    _ = gaussianKernel σ (x - x') := by rw [gaussian_const_sq_mul_sqrt hσ, one_mul]; rfl

/-- Exact `L²(ℝ)` norm of the Gaussian atom: `‖φ(ξ)‖ = 1`. -/
theorem norm_gaussianAtom {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) : ‖gaussianAtom σ hσ ξ‖ = 1 := by
  have hsq : ‖gaussianAtom σ hσ ξ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,
      (isTranslationInvariantKernel_iff _ _).mp
        (isTranslationInvariantKernel_gaussianAtom hσ) ξ ξ,
      sub_self, gaussianKernel_zero]
  nlinarith [norm_nonneg (gaussianAtom σ hσ ξ)]

private lemma exists_slope_mem_uIcc {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s) (x h : ℝ) :
    ∃ c ∈ Set.uIcc x (x + h), g (x + h) - g x = h * g' c := by
  by_cases hh : h = 0
  · subst hh; exact ⟨x, Set.left_mem_uIcc, by simp⟩
  · rcases lt_or_gt_of_ne hh with hlt | hgt
    · obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : x + h < x)
        (fun s _ ↦ (hg s).continuousAt.continuousWithinAt) (fun s _ ↦ hg s)
      have : g' c * (x - (x + h)) = g x - g (x + h) := heq ▸ div_mul_cancel₀ _ (by linarith)
      have hu : x + h ≤ x := by linarith
      exact ⟨c, Set.uIcc_of_ge hu ▸ Set.Ioo_subset_Icc_self hc, by linarith⟩
    · obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : x < x + h)
        (fun s _ ↦ (hg s).continuousAt.continuousWithinAt) (fun s _ ↦ hg s)
      have : g' c * (x + h - x) = g (x + h) - g x := heq ▸ div_mul_cancel₀ _ (by linarith)
      have hu : x ≤ x + h := by linarith
      exact ⟨c, Set.uIcc_of_le hu ▸ Set.Ioo_subset_Icc_self hc, by linarith⟩

private lemma mvt_abs_sub {g g' : ℝ → ℝ} {x h M : ℝ}
    (hg : ∀ s, HasDerivAt g (g' s) s) (hM : ∀ s ∈ Set.uIcc x (x + h), |g' s| ≤ M) :
    |g (x + h) - g x| ≤ |h| * M := by
  obtain ⟨c, hc, heq⟩ := exists_slope_mem_uIcc hg x h
  rw [heq, abs_mul]; exact mul_le_mul_of_nonneg_left (hM c hc) (abs_nonneg h)

private lemma lagrange_remainder_abs {g g' g'' : ℝ → ℝ} {x h M : ℝ}
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : ∀ s, HasDerivAt g' (g'' s) s)
    (hM : ∀ s ∈ Set.uIcc x (x + h), |g'' s| ≤ M) :
    |g (x + h) - g x - h * g' x| ≤ M * h ^ 2 := by
  obtain ⟨c, hc_mem, heq1⟩ := exists_slope_mem_uIcc hg x h
  rw [show g (x + h) - g x - h * g' x = h * (g' c - g' x) by linarith, abs_mul]
  have hcx_le : |c - x| ≤ |h| := by
    rcases Set.mem_uIcc.mp hc_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hM' : ∀ s ∈ Set.uIcc x (x + (c - x)), |g'' s| ≤ M := fun s hs ↦
    hM s (Set.uIcc_subset_uIcc Set.left_mem_uIcc hc_mem (by simpa [add_sub_cancel] using hs))
  have hg'diff : |g' c - g' x| ≤ |c - x| * M := by
    simpa [add_sub_cancel] using mvt_abs_sub hg' hM'
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM x Set.left_mem_uIcc)
  calc |h| * |g' c - g' x| ≤ |h| * (|h| * M) :=
        mul_le_mul_of_nonneg_left (le_trans hg'diff (by gcongr)) (abs_nonneg h)
    _ = M * h ^ 2 := by rw [← mul_assoc, ← sq, sq_abs, mul_comm]

private lemma norm_toLp_le_of_pointwise {f B : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hB : MemLp B 2 volume) {c : ℝ} (hc : 0 ≤ c) (hBnn : ∀ t, 0 ≤ B t)
    (hpt : ∀ t, |f t| ≤ c * B t) : ‖hf.toLp f‖ ≤ c * ‖hB.toLp B‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (norm_nonneg _))
  rw [MemLp.norm_toLp_sq, mul_pow, MemLp.norm_toLp_sq, ← integral_const_mul]
  have hBint : Integrable (fun t ↦ c ^ 2 * ‖B t‖ ^ 2) volume := by
    convert (hB.integrable_sq).const_mul (c ^ 2) using 1; ext t; rw [Real.norm_eq_abs, sq_abs]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hBint
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have h2 : ‖f t‖ ^ 2 ≤ (c * ‖B t‖) ^ 2 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hBnn t)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hpt t) 2
  simpa [mul_pow] using h2

private lemma hasDerivAt_Lp_of_envelope {F F' : ℝ → ℝ → ℝ}
    (hF : ∀ x, MemLp (F x) 2 volume) (hF' : ∀ x, MemLp (F' x) 2 volume)
    (x : ℝ) {B : ℝ → ℝ} (hB : MemLp B 2 volume) (hBnn : ∀ t, 0 ≤ B t)
    (hbound : ∀ h : ℝ, |h| ≤ 1 → ∀ t : ℝ, |F (x + h) t - F x t - h * F' x t| ≤ h ^ 2 * B t) :
    HasDerivAt (fun y ↦ (hF y).toLp (F y)) ((hF' x).toLp (F' x)) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  have hpos : 0 < ‖hB.toLp B‖ + 1 := by linarith [norm_nonneg (hB.toLp B)]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos (div_pos hc hpos))] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hh1 : |h| ≤ 1 := (lt_of_lt_of_le hh (min_le_left _ _)).le
  have hh2 : |h| * (‖hB.toLp B‖ + 1) ≤ c :=
    (le_div_iff₀ hpos).mp (lt_of_lt_of_le hh (min_le_right _ _)).le
  set diff : ℝ → ℝ := fun t ↦ F (x + h) t - F x t - h * F' x t
  have hdiff_mem : MemLp diff 2 volume := ((hF (x + h)).sub (hF x)).sub ((hF' x).const_mul h)
  have htoLp_eq : (hF (x + h)).toLp (F (x + h)) - (hF x).toLp (F x) -
      h • (hF' x).toLp (F' x) = hdiff_mem.toLp diff := by
    rw [← MemLp.toLp_sub, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]; rfl
  rw [htoLp_eq, Real.norm_eq_abs]
  have hnorm_le := norm_toLp_le_of_pointwise hdiff_mem hB (sq_nonneg h) hBnn (hbound h hh1)
  have hcb : |h| * ‖hB.toLp B‖ ≤ c := by nlinarith [abs_nonneg h]
  calc ‖hdiff_mem.toLp diff‖ ≤ h ^ 2 * ‖hB.toLp B‖ := hnorm_le
    _ = (|h| * ‖hB.toLp B‖) * |h| := by rw [← sq_abs]; ring
    _ ≤ c * |h| := by gcongr

private lemma continuousAt_Lp_of_envelope {F : ℝ → ℝ → ℝ}
    (hF : ∀ x, MemLp (F x) 2 volume) (x : ℝ) {B : ℝ → ℝ} (hB : MemLp B 2 volume)
    (hBnn : ∀ t, 0 ≤ B t)
    (hbound : ∀ h : ℝ, |h| ≤ 1 → ∀ t : ℝ, |F (x + h) t - F x t| ≤ |h| * B t) :
    ContinuousAt (fun y ↦ (hF y).toLp (F y)) x := by
  rw [Metric.continuousAt_iff]; intro ε hε
  have hpos : 0 < ‖hB.toLp B‖ + 1 := by linarith [norm_nonneg (hB.toLp B)]
  refine ⟨min 1 (ε / (‖hB.toLp B‖ + 1)), lt_min one_pos (div_pos hε hpos), fun y hy ↦ ?_⟩
  set h := y - x
  rw [Real.dist_eq] at hy
  have hh1 : |h| ≤ 1 := (lt_of_lt_of_le hy (min_le_left _ _)).le
  have hlt : |h| * (‖hB.toLp B‖ + 1) < ε :=
    (lt_div_iff₀ hpos).mp (lt_of_lt_of_le hy (min_le_right _ _))
  have hdiff_mem : MemLp (fun t ↦ F (x + h) t - F x t) 2 volume := (hF (x + h)).sub (hF x)
  rw [dist_eq_norm, show y = x + h by simp [h], ← MemLp.toLp_sub (hF (x + h)) (hF x)]
  have hnorm_le := norm_toLp_le_of_pointwise hdiff_mem hB (abs_nonneg h) hBnn (hbound h hh1)
  have htoLp_eq : ((hF (x + h)).sub (hF x)).toLp (F (x + h) - F x) =
      hdiff_mem.toLp (fun t ↦ F (x + h) t - F x t) := rfl
  rw [htoLp_eq]; nlinarith [abs_nonneg h]

private noncomputable def gaussianAtomD1Fun (σ x t : ℝ) : ℝ :=
  gaussianAtomConst σ * (-2 / σ ^ 2 * (x - t)) * Real.exp (-(x - t) ^ 2 / σ ^ 2)

private noncomputable def gaussianAtomD2Fun (σ x t : ℝ) : ℝ :=
  gaussianAtomConst σ * (4 / σ ^ 4 * (x - t) ^ 2 - 2 / σ ^ 2) * Real.exp (-(x - t) ^ 2 / σ ^ 2)

private noncomputable def gaussianAtomD3Fun (σ x t : ℝ) : ℝ :=
  gaussianAtomConst σ * (-8 / σ ^ 6 * (x - t) ^ 3 + 12 / σ ^ 4 * (x - t)) *
    Real.exp (-(x - t) ^ 2 / σ ^ 2)

private noncomputable def gaussianAtomD4Fun (σ x t : ℝ) : ℝ :=
  gaussianAtomConst σ * (16 / σ ^ 8 * (x - t) ^ 4 - 48 / σ ^ 6 * (x - t) ^ 2 + 12 / σ ^ 4) *
    Real.exp (-(x - t) ^ 2 / σ ^ 2)

private lemma memLp_gaussianAtomD1Fun {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    MemLp (gaussianAtomD1Fun σ x) 2 volume := by
  convert memLp_poly_exp_shift hσ x (gaussianAtomConst σ * (-2 / σ ^ 2)) 1 using 1
  ext t; simp [gaussianAtomD1Fun]; ring

private lemma memLp_gaussianAtomD2Fun {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    MemLp (gaussianAtomD2Fun σ x) 2 volume := by
  convert (memLp_poly_exp_shift hσ x (gaussianAtomConst σ * (4 / σ ^ 4)) 2).add
    (memLp_poly_exp_shift hσ x (gaussianAtomConst σ * (-2 / σ ^ 2)) 0) using 1
  ext t; simp [gaussianAtomD2Fun]; ring

private lemma memLp_gaussianAtomD3Fun {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    MemLp (gaussianAtomD3Fun σ x) 2 volume := by
  convert (memLp_poly_exp_shift hσ x (gaussianAtomConst σ * (-8 / σ ^ 6)) 3).add
    (memLp_poly_exp_shift hσ x (gaussianAtomConst σ * (12 / σ ^ 4)) 1) using 1
  ext t; simp [gaussianAtomD3Fun]; ring

private lemma hasDerivAt_sub_pow (t x : ℝ) (k : ℕ) :
    HasDerivAt (fun y : ℝ ↦ (y - t) ^ k) ((k : ℝ) * (x - t) ^ (k - 1)) x := by
  have hsub : HasDerivAt (fun y : ℝ ↦ y - t) 1 x := by simpa using (hasDerivAt_id x).sub_const t
  simpa only [Function.comp_def, mul_one] using (hasDerivAt_pow k (x - t)).comp x hsub

private lemma hasDerivAt_gaussianExp {σ : ℝ} (t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-(y - t) ^ 2 / σ ^ 2))
      (Real.exp (-(x - t) ^ 2 / σ ^ 2) * (-2 * (x - t) / σ ^ 2)) x := by
  have hp : HasDerivAt (fun y : ℝ ↦ (y - t) ^ 2) (2 * (x - t)) x := by
    simpa using hasDerivAt_sub_pow t x 2
  have h1 : HasDerivAt (fun y : ℝ ↦ -(y - t) ^ 2 / σ ^ 2) (-2 * (x - t) / σ ^ 2) x := by
    convert (hp.const_mul (-1)).div_const (σ ^ 2) using 1 <;> [ext y; skip] <;> ring
  exact h1.exp

private lemma hasDerivAt_poly_gaussianExp {σ : ℝ} (t x : ℝ) {P : ℝ → ℝ} {P' : ℝ}
    (hP : HasDerivAt P P' x) :
    HasDerivAt (fun y : ℝ ↦ gaussianAtomConst σ * P y * Real.exp (-(y - t) ^ 2 / σ ^ 2))
      (gaussianAtomConst σ * (P' - 2 * (x - t) / σ ^ 2 * P x) *
        Real.exp (-(x - t) ^ 2 / σ ^ 2)) x := by
  convert (hP.const_mul (gaussianAtomConst σ)).mul (hasDerivAt_gaussianExp (σ := σ) t x) using 1
  ring

private lemma hasDerivAt_gaussianAtomFun {σ : ℝ} (t x : ℝ) :
    HasDerivAt (fun y ↦ gaussianAtomFun σ y t) (gaussianAtomD1Fun σ x t) x := by
  convert hasDerivAt_poly_gaussianExp (σ := σ) t x (hasDerivAt_const x (1 : ℝ)) using 1
  · ext y; simp [gaussianAtomFun]
  · dsimp only [gaussianAtomD1Fun]; ring

private lemma hasDerivAt_gaussianAtomD1Fun {σ : ℝ} (hσ : 0 < σ) (t x : ℝ) :
    HasDerivAt (fun y ↦ gaussianAtomD1Fun σ y t) (gaussianAtomD2Fun σ x t) x := by
  have hP := ((hasDerivAt_id x).sub_const t).const_mul (-2 / σ ^ 2)
  convert hasDerivAt_poly_gaussianExp (σ := σ) t x hP using 1
  · ext y; rfl
  · dsimp only [gaussianAtomD2Fun, id]; field_simp [pow_ne_zero 2 hσ.ne']; ring

private lemma hasDerivAt_gaussianAtomD2Fun {σ : ℝ} (hσ : 0 < σ) (t x : ℝ) :
    HasDerivAt (fun y ↦ gaussianAtomD2Fun σ y t) (gaussianAtomD3Fun σ x t) x := by
  have hp : HasDerivAt (fun y : ℝ ↦ (y - t) ^ 2) (2 * (x - t)) x := by
    simpa using hasDerivAt_sub_pow t x 2
  have hP := (hp.const_mul (4 / σ ^ 4)).sub_const (2 / σ ^ 2)
  convert hasDerivAt_poly_gaussianExp (σ := σ) t x hP using 1
  · ext y; rfl
  · dsimp only [gaussianAtomD3Fun]; field_simp [pow_ne_zero 2 hσ.ne']; ring

private lemma hasDerivAt_gaussianAtomD3Fun {σ : ℝ} (hσ : 0 < σ) (t x : ℝ) :
    HasDerivAt (fun y ↦ gaussianAtomD3Fun σ y t) (gaussianAtomD4Fun σ x t) x := by
  have h1 := (by simpa using hasDerivAt_sub_pow t x 3 :
    HasDerivAt (fun y : ℝ ↦ (y - t) ^ 3) (3 * (x - t) ^ 2) x).const_mul (-8 / σ ^ 6)
  have h2 := ((hasDerivAt_id x).sub_const t).const_mul (12 / σ ^ 4)
  convert hasDerivAt_poly_gaussianExp (σ := σ) t x (h1.add h2) using 1
  · ext y; rfl
  · dsimp only [gaussianAtomD4Fun, Pi.add_apply, id]; field_simp [pow_ne_zero 2 hσ.ne']; ring

private lemma abs_sub_mem_uIcc_le_one {x h s : ℝ} (hh : |h| ≤ 1) (hs : s ∈ Set.uIcc x (x + h)) :
    |s - x| ≤ 1 := by
  rw [Set.mem_uIcc] at hs; rw [abs_le]
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [abs_le.mp hh]

private lemma memLp_envelope_half {σ : ℝ} (hσ : 0 < σ) (x C : ℝ) :
    MemLp (fun t : ℝ ↦ C * ((x - t) ^ 4 + 1) * Real.exp (-(x - t) ^ 2 / (2 * σ ^ 2)))
      2 volume := by
  have hσ' : 0 < Real.sqrt 2 * σ := mul_pos (Real.sqrt_pos.mpr two_pos) hσ
  have hsq : (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 := by rw [mul_pow, Real.sq_sqrt two_pos.le]
  convert (memLp_poly_exp_shift hσ' x C 4).add (memLp_poly_exp_shift hσ' x C 0) using 1
  ext t; simp [hsq]; ring

private lemma abs_poly4_mul_gaussianExp_le {σ : ℝ} (hσ : 0 < σ) {x s t : ℝ} (hsx : |s - x| ≤ 1)
    {a0 a1 a2 a3 a4 val : ℝ} (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (ha4 : 0 ≤ a4)
    (hval : |val| ≤ a0 + a1 * |s - t| + a2 * (s - t) ^ 2 + a3 * |s - t| ^ 3 + a4 * (s - t) ^ 4) :
    |gaussianAtomConst σ * val * Real.exp (-(s - t) ^ 2 / σ ^ 2)| ≤
      gaussianAtomConst σ * (8 * (a0 + a1 + a2 + a3 + a4)) * Real.exp (1 / σ ^ 2) *
        ((x - t) ^ 4 + 1) * Real.exp (-(x - t) ^ 2 / (2 * σ ^ 2)) := by
  set u := |x - t|
  have hu1 : 1 ≤ u + 1 := by linarith [abs_nonneg (x - t)]
  have hst : |s - t| ≤ u + 1 := by
    rw [show s - t = (s - x) + (x - t) by ring]; linarith [abs_add_le (s - x) (x - t)]
  have h4eq : u ^ 4 = (x - t) ^ 4 := by
    simp only [u]; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  have hu4 : (u + 1) ^ 4 ≤ 8 * ((x - t) ^ 4 + 1) := by
    rw [← h4eq]; nlinarith [sq_nonneg (u - 1), sq_nonneg (u ^ 2 - 1),
      sq_nonneg (u ^ 2 - 2 * u + 1), abs_nonneg (x - t)]
  have hpow (k : ℕ) (hk : k ≤ 4) : |s - t| ^ k ≤ 8 * ((x - t) ^ 4 + 1) :=
    le_trans (pow_le_pow_left₀ (abs_nonneg _) hst k) (le_trans (pow_le_pow_right₀ hu1 hk) hu4)
  have hq4_eq : (s - t) ^ 4 = |s - t| ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  have hexp : Real.exp (-(s - t) ^ 2 / σ ^ 2) ≤
      Real.exp (1 / σ ^ 2) * Real.exp (-(x - t) ^ 2 / (2 * σ ^ 2)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hs2 : (s - x) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (s - x)]
    have hsq : (x - t) ^ 2 / 2 - 1 ≤ (s - t) ^ 2 := by
      rw [show s - t = (x - t) + (s - x) by ring]; nlinarith [sq_nonneg ((x - t) + 2 * (s - x))]
    rw [show 1 / σ ^ 2 + -(x - t) ^ 2 / (2 * σ ^ 2) = -((x - t) ^ 2 / 2 - 1) / σ ^ 2 by ring]
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) (sq_pos_of_pos hσ).le
  have hpoly : |val| ≤ 8 * (a0 + a1 + a2 + a3 + a4) * ((x - t) ^ 4 + 1) := by
    have h0 := mul_le_mul_of_nonneg_left (by simpa using hpow 0 (by omega)) ha0
    have h1 := mul_le_mul_of_nonneg_left (by simpa using hpow 1 (by omega)) ha1
    have h2 := mul_le_mul_of_nonneg_left ((sq_abs (s - t)).symm ▸ hpow 2 (by omega)) ha2
    have h3 := mul_le_mul_of_nonneg_left (hpow 3 (by omega)) ha3
    have h4 := mul_le_mul_of_nonneg_left (hq4_eq ▸ hpow 4 (by omega)) ha4
    linarith
  rw [abs_mul, abs_mul, abs_of_pos (gaussianAtomConst_pos hσ), abs_of_pos (Real.exp_pos _)]
  calc gaussianAtomConst σ * |val| * Real.exp (-(s - t) ^ 2 / σ ^ 2)
      ≤ gaussianAtomConst σ * (8 * (a0 + a1 + a2 + a3 + a4) * ((x - t) ^ 4 + 1)) *
        (Real.exp (1 / σ ^ 2) * Real.exp (-(x - t) ^ 2 / (2 * σ ^ 2))) := by
        have := gaussianAtomConst_pos hσ; gcongr
    _ = gaussianAtomConst σ * (8 * (a0 + a1 + a2 + a3 + a4)) * Real.exp (1 / σ ^ 2) *
        ((x - t) ^ 4 + 1) * Real.exp (-(x - t) ^ 2 / (2 * σ ^ 2)) := by ring

private lemma abs_gaussianAtomD4Fun_le {σ : ℝ} (hσ : 0 < σ) {x s : ℝ} (hsx : |s - x| ≤ 1)
    (t : ℝ) :
    |gaussianAtomD4Fun σ s t| ≤
      gaussianAtomConst σ * (8 * (12 / σ ^ 4 + 0 + 48 / σ ^ 6 + 0 + 16 / σ ^ 8)) *
        Real.exp (1 / σ ^ 2) * ((x - t) ^ 4 + 1) * Real.exp (-(x - t) ^ 2 / (2 * σ ^ 2)) := by
  refine abs_poly4_mul_gaussianExp_le hσ hsx (by positivity) le_rfl (by positivity) le_rfl
    (by positivity) ?_
  have h4 : 0 ≤ 16 / σ ^ 8 * (s - t) ^ 4 := by positivity
  have h2 : 0 ≤ 48 / σ ^ 6 * (s - t) ^ 2 := by positivity
  have h0 : 0 ≤ 12 / σ ^ 4 := by positivity
  rw [abs_le]; constructor <;> linarith

private lemma hasDerivAt_gaussianAtom_step {σ : ℝ} (hσ : 0 < σ) {F F' F'' : ℝ → ℝ → ℝ}
    (hF : ∀ x, MemLp (F x) 2 volume) (hF' : ∀ x, MemLp (F' x) 2 volume)
    (hd1 : ∀ t s, HasDerivAt (fun y ↦ F y t) (F' s t) s)
    (hd2 : ∀ t s, HasDerivAt (fun y ↦ F' y t) (F'' s t) s) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x s t, |s - x| ≤ 1 →
      |F'' s t| ≤ C * ((x - t) ^ 4 + 1) * Real.exp (-(x - t) ^ 2 / (2 * σ ^ 2))) (x : ℝ) :
    HasDerivAt (fun y ↦ (hF y).toLp (F y)) ((hF' x).toLp (F' x)) x :=
  hasDerivAt_Lp_of_envelope hF hF' x (memLp_envelope_half hσ x C) (fun t ↦ by positivity)
    fun h hh t ↦ by
      have := lagrange_remainder_abs (hd1 t) (hd2 t) (x := x) (h := h)
        (M := C * ((x - t) ^ 4 + 1) * Real.exp (-(x - t) ^ 2 / (2 * σ ^ 2)))
        (fun s hs ↦ hbound x s t (abs_sub_mem_uIcc_le_one hh hs))
      linarith

private lemma hasDerivAt_gaussianAtom {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (gaussianAtom σ hσ) ((memLp_gaussianAtomD1Fun hσ x).toLp (gaussianAtomD1Fun σ x))
      x := by
  refine hasDerivAt_gaussianAtom_step hσ (memLp_gaussianAtomFun hσ) (memLp_gaussianAtomD1Fun hσ)
    (F'' := gaussianAtomD2Fun σ) (fun t s ↦ hasDerivAt_gaussianAtomFun t s)
    (fun t s ↦ hasDerivAt_gaussianAtomD1Fun hσ t s)
    (C := gaussianAtomConst σ * (8 * (2 / σ ^ 2 + 0 + 4 / σ ^ 4 + 0 + 0)) * Real.exp (1 / σ ^ 2))
    (by have := gaussianAtomConst_pos hσ; positivity) (fun x s t hsx ↦ ?_) x
  refine abs_poly4_mul_gaussianExp_le hσ hsx (by positivity) le_rfl (by positivity) le_rfl
    le_rfl ?_
  have h2 : 0 ≤ 4 / σ ^ 4 * (s - t) ^ 2 := by positivity
  have h0 : 0 ≤ 2 / σ ^ 2 := by positivity
  rw [abs_le]; constructor <;> linarith

private lemma hasDerivAt_gaussianAtomD1 {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (fun y ↦ (memLp_gaussianAtomD1Fun hσ y).toLp (gaussianAtomD1Fun σ y))
      ((memLp_gaussianAtomD2Fun hσ x).toLp (gaussianAtomD2Fun σ x)) x := by
  refine hasDerivAt_gaussianAtom_step hσ (memLp_gaussianAtomD1Fun hσ) (memLp_gaussianAtomD2Fun hσ)
    (F'' := gaussianAtomD3Fun σ) (fun t s ↦ hasDerivAt_gaussianAtomD1Fun hσ t s)
    (fun t s ↦ hasDerivAt_gaussianAtomD2Fun hσ t s)
    (C := gaussianAtomConst σ * (8 * (0 + 12 / σ ^ 4 + 0 + 8 / σ ^ 6 + 0)) *
      Real.exp (1 / σ ^ 2))
    (by have := gaussianAtomConst_pos hσ; positivity) (fun x s t hsx ↦ ?_) x
  refine abs_poly4_mul_gaussianExp_le hσ hsx le_rfl (by positivity) le_rfl (by positivity)
    le_rfl ?_
  have h1 : |-8 / σ ^ 6 * (s - t) ^ 3 + 12 / σ ^ 4 * (s - t)| ≤
      |-8 / σ ^ 6 * (s - t) ^ 3| + |12 / σ ^ 4 * (s - t)| := abs_add_le _ _
  have h2 : |-8 / σ ^ 6 * (s - t) ^ 3| = 8 / σ ^ 6 * |s - t| ^ 3 := by
    rw [abs_mul, abs_pow, neg_div, abs_neg, abs_of_pos (by positivity)]
  have h3 : |12 / σ ^ 4 * (s - t)| = 12 / σ ^ 4 * |s - t| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  linarith

private lemma hasDerivAt_gaussianAtomD2 {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (fun y ↦ (memLp_gaussianAtomD2Fun hσ y).toLp (gaussianAtomD2Fun σ y))
      ((memLp_gaussianAtomD3Fun hσ x).toLp (gaussianAtomD3Fun σ x)) x :=
  hasDerivAt_gaussianAtom_step hσ (memLp_gaussianAtomD2Fun hσ) (memLp_gaussianAtomD3Fun hσ)
    (F'' := gaussianAtomD4Fun σ) (fun t s ↦ hasDerivAt_gaussianAtomD2Fun hσ t s)
    (fun t s ↦ hasDerivAt_gaussianAtomD3Fun hσ t s)
    (by have := gaussianAtomConst_pos hσ; positivity)
    (fun _ _ t hsx ↦ abs_gaussianAtomD4Fun_le hσ hsx t) x

private lemma deriv_gaussianAtom_eq {σ : ℝ} (hσ : 0 < σ) :
    deriv (gaussianAtom σ hσ) =
      fun x ↦ (memLp_gaussianAtomD1Fun hσ x).toLp (gaussianAtomD1Fun σ x) :=
  funext fun x ↦ (hasDerivAt_gaussianAtom hσ x).deriv

private lemma iteratedDeriv_two_gaussianAtom_eq {σ : ℝ} (hσ : 0 < σ) :
    iteratedDeriv 2 (gaussianAtom σ hσ) =
      fun x ↦ (memLp_gaussianAtomD2Fun hσ x).toLp (gaussianAtomD2Fun σ x) := by
  funext x; rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_gaussianAtom_eq hσ]
  exact (hasDerivAt_gaussianAtomD1 hσ x).deriv

private lemma iteratedDeriv_three_gaussianAtom_eq {σ : ℝ} (hσ : 0 < σ) :
    iteratedDeriv 3 (gaussianAtom σ hσ) =
      fun x ↦ (memLp_gaussianAtomD3Fun hσ x).toLp (gaussianAtomD3Fun σ x) := by
  funext x; rw [iteratedDeriv_succ, iteratedDeriv_two_gaussianAtom_eq hσ]
  exact (hasDerivAt_gaussianAtomD2 hσ x).deriv

/-- The `L²(ℝ)` Gaussian deconvolution map `x ↦ φ(x)` is `C³`. -/
theorem contDiff_three_gaussianAtom {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ 3 (gaussianAtom σ hσ) := by
  have hd0 : Differentiable ℝ (gaussianAtom σ hσ) :=
    fun x ↦ (hasDerivAt_gaussianAtom hσ x).differentiableAt
  have hd1 : Differentiable ℝ (deriv (gaussianAtom σ hσ)) :=
    deriv_gaussianAtom_eq hσ ▸ fun x ↦ (hasDerivAt_gaussianAtomD1 hσ x).differentiableAt
  have hderiv2 : deriv (deriv (gaussianAtom σ hσ)) = iteratedDeriv 2 (gaussianAtom σ hσ) :=
    funext fun x ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd2 : Differentiable ℝ (deriv (deriv (gaussianAtom σ hσ))) := by
    rw [hderiv2, iteratedDeriv_two_gaussianAtom_eq hσ]
    exact fun x ↦ (hasDerivAt_gaussianAtomD2 hσ x).differentiableAt
  have hc3 : Continuous (deriv (deriv (deriv (gaussianAtom σ hσ)))) := by
    have hderiv3 : deriv (deriv (deriv (gaussianAtom σ hσ))) =
        iteratedDeriv 3 (gaussianAtom σ hσ) :=
      funext fun x ↦ by rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hderiv3, iteratedDeriv_three_gaussianAtom_eq hσ, continuous_iff_continuousAt]; intro x
    set C := gaussianAtomConst σ * (8 * (12 / σ ^ 4 + 0 + 48 / σ ^ 6 + 0 + 16 / σ ^ 8)) *
      Real.exp (1 / σ ^ 2)
    have hCnn : 0 ≤ C := by have := gaussianAtomConst_pos hσ; positivity
    exact continuousAt_Lp_of_envelope (memLp_gaussianAtomD3Fun hσ) x
      (memLp_envelope_half hσ x C) (fun t ↦ by positivity) (fun h hh t ↦
        mvt_abs_sub (hasDerivAt_gaussianAtomD3Fun hσ t)
          (fun s hs ↦ abs_gaussianAtomD4Fun_le hσ (abs_sub_mem_uIcc_le_one hh hs) t))
  exact (show ((2 : ℕ) + 1 : WithTop ℕ∞) = 3 by norm_num) ▸
    contDiff_succ_iff_deriv.mpr ⟨hd0, by simp, contDiff_succ_iff_deriv.mpr
      ⟨hd1, by simp, contDiff_one_iff_deriv.mpr ⟨hd2, hc3⟩⟩⟩

/-- The `L²(ℝ)` Gaussian deconvolution map `x ↦ φ(x)` is `C²`. -/
theorem contDiff_two_gaussianAtom {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ 2 (gaussianAtom σ hσ) :=
  (contDiff_three_gaussianAtom hσ).of_le (by decide)

private lemma norm_toLp_gaussian_poly_sq {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (ξ c0 c2 c4 c6 : ℝ)
    (hfun : ∀ t : ℝ, f t ^ 2 = gaussianAtomConst σ ^ 2 *
      ((c0 + c2 * (t - ξ) ^ 2 + c4 * (t - ξ) ^ 4 + c6 * (t - ξ) ^ 6) *
        Real.exp (-(2 / σ ^ 2) * (t - ξ) ^ 2))) :
    ‖hf.toLp f‖ ^ 2 =
      c0 + c2 * (σ ^ 2 / 4) + c4 * (3 * σ ^ 4 / 16) + c6 * (15 * σ ^ 6 / 64) := by
  rw [MemLp.norm_toLp_sq, show (fun t : ℝ ↦ ‖f t‖ ^ 2) = fun t : ℝ ↦ gaussianAtomConst σ ^ 2 *
      ((c0 + c2 * (t - ξ) ^ 2 + c4 * (t - ξ) ^ 4 + c6 * (t - ξ) ^ 6) *
        Real.exp (-(2 / σ ^ 2) * (t - ξ) ^ 2)) from
      funext fun t ↦ by rw [Real.norm_eq_abs, sq_abs, hfun t],
    integral_const_mul, integral_sub_right_eq_self
      (fun u : ℝ ↦ (c0 + c2 * u ^ 2 + c4 * u ^ 4 + c6 * u ^ 6) *
        Real.exp (-(2 / σ ^ 2) * u ^ 2)) ξ, gaussian_even_poly_integral hσ]

private lemma gaussian_exp_sq_eq (σ ξ t : ℝ) :
    Real.exp (-(ξ - t) ^ 2 / σ ^ 2) ^ 2 = Real.exp (-(2 / σ ^ 2) * (t - ξ) ^ 2) := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- Exact `L²(ℝ)` norm of the first derivative of the Gaussian atom: `‖φ'(ξ)‖_{L²} = 1 / σ`. -/
theorem norm_deriv_gaussianAtom {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    ‖deriv (gaussianAtom σ hσ) ξ‖ = 1 / σ := by
  rw [(hasDerivAt_gaussianAtom hσ ξ).deriv]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_toLp_gaussian_poly_sq hσ (memLp_gaussianAtomD1Fun hσ ξ) ξ 0 (4 / σ ^ 4) 0 0
    (fun t ↦ by rw [gaussianAtomD1Fun, mul_pow, mul_pow, gaussian_exp_sq_eq]; ring)]
  field_simp [hσ.ne']; ring

/-- Simplified formula for the normalized derivative atom `ψ(x) = σ φ'(x)`. -/
theorem normalizedDeriv_gaussianAtom_eq {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    normalizedDeriv (gaussianAtom σ hσ) x = σ • deriv (gaussianAtom σ hσ) x := by
  rw [normalizedDeriv_def, norm_deriv_gaussianAtom hσ x, one_div, inv_inv]

/-- The normalized derivative atom `ψ(x) = φ'(x) / ‖φ'(x)‖` is `C²` in `L²(ℝ)`. -/
theorem contDiff_two_normalizedDeriv_gaussianAtom {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ 2 (normalizedDeriv (gaussianAtom σ hσ)) := by
  rw [show normalizedDeriv (gaussianAtom σ hσ) = fun x ↦ σ • deriv (gaussianAtom σ hσ) x from
    funext (normalizedDeriv_gaussianAtom_eq hσ)]
  exact (contDiff_const (c := σ)).smul
    ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp (contDiff_three_gaussianAtom hσ)).2.2

/-- Both SR-Lasso atoms `(φ, τ ψ)` for the Gaussian operator are `C²` in `L²(ℝ)`. -/
theorem contDiff_two_srAtoms_gaussianAtom {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) (k : Fin 2) :
    ContDiff ℝ 2 (srAtoms (gaussianAtom σ hσ) τ k) := by
  match k with
  | 0 => exact (funext (srAtoms_zero (gaussianAtom σ hσ) τ)).symm ▸ contDiff_two_gaussianAtom hσ
  | 1 =>
    rw [funext (srAtoms_one (gaussianAtom σ hσ) τ)]
    exact (contDiff_const (c := τ)).smul (contDiff_two_normalizedDeriv_gaussianAtom hσ)

/-- Exact `L²(ℝ)` norm of the second derivative of the Gaussian atom: `‖φ''(ξ)‖ = √3 / σ²`. -/
theorem norm_iteratedDeriv_two_gaussianAtom {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    ‖iteratedDeriv 2 (gaussianAtom σ hσ) ξ‖ = Real.sqrt 3 / σ ^ 2 := by
  rw [iteratedDeriv_two_gaussianAtom_eq hσ]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_toLp_gaussian_poly_sq hσ (memLp_gaussianAtomD2Fun hσ ξ) ξ
    (4 / σ ^ 4) (-16 / σ ^ 6) (16 / σ ^ 8) 0
    (fun t ↦ by rw [gaussianAtomD2Fun, mul_pow, mul_pow, gaussian_exp_sq_eq]; ring),
    div_pow, Real.sq_sqrt (by norm_num)]
  field_simp [hσ.ne']; ring

/-- Explicit `L²(ℝ)` norm bound on the second derivative: `‖φ''(ξ)‖ ≤ √3 / σ²`. -/
theorem norm_iteratedDeriv_two_gaussianAtom_le {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    ‖iteratedDeriv 2 (gaussianAtom σ hσ) ξ‖ ≤ Real.sqrt 3 / σ ^ 2 :=
  (norm_iteratedDeriv_two_gaussianAtom hσ ξ).le

/-- Exact `L²(ℝ)` norm of the third derivative of the Gaussian atom: `‖φ'''(ξ)‖ = √15 / σ³`. -/
theorem norm_iteratedDeriv_three_gaussianAtom {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    ‖iteratedDeriv 3 (gaussianAtom σ hσ) ξ‖ = Real.sqrt 15 / σ ^ 3 := by
  rw [iteratedDeriv_three_gaussianAtom_eq hσ]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_toLp_gaussian_poly_sq hσ (memLp_gaussianAtomD3Fun hσ ξ) ξ
    0 (144 / σ ^ 8) (-192 / σ ^ 10) (64 / σ ^ 12)
    (fun t ↦ by rw [gaussianAtomD3Fun, mul_pow, mul_pow, gaussian_exp_sq_eq]; ring),
    div_pow, Real.sq_sqrt (by norm_num)]
  field_simp [hσ.ne']; ring

end GaussianOperatorL2

end

end Papers.arxiv_2311_09928
