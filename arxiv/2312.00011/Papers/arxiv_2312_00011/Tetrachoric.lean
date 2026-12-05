module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janez Komelj, "The Bivariate Normal
   Integral via Owen's T Function as a Modified Euler's Arctangent Series", arXiv:2312.00011
   (v2), https://arxiv.org/abs/2312.00011, DOI: https://doi.org/10.4236/ajcm.2023.134026.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.DoubleFactorial
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Papers.arxiv_2312_00011.BivariateNormal
import PaperLib.Analysis.SpecialFunctions.Mehler
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Tetrachoric Series, Gaussian Tail Bounds, and Rotated-Quadrant Identities

This module establishes the classical, zero-threshold, and dual-correlation accelerated tetrachoric
Hermite series for the bivariate standard normal cumulative distribution function, Gaussian tail
bounds on Owen's $T$ function, the axis-rotation parameters and rotated-quadrant decomposition for
near-singular correlations, and exact benchmark identities at $r = \pm 1$ under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2312.00011».aeval_hermite_eq_rodrigues`,
  `Papers.«arxiv-2312.00011».aeval_hermite_zero_of_odd`,
  `Papers.«arxiv-2312.00011».aeval_hermite_two_mul_zero`,
  `Papers.«arxiv-2312.00011».aeval_hermite_zero_eq_ite`: Rodrigues Gaussian derivative formula and
  origin values of the probabilists' Hermite polynomials.
* `Papers.«arxiv-2312.00011».hasSum_tetrachoric`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_tetrachoric_tsum`: general tetrachoric series
  expansion of $\Phi_\varrho^2(x, y)$ for $|\varrho| < 1$.
* `Papers.«arxiv-2312.00011».hasSum_tetrachoric_zero_right`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_zero_right_eq_tetrachoric_tsum`: even-index
  tetrachoric series for $\Phi_\varrho^2(x, 0)$.
* `Papers.«arxiv-2312.00011».hasSum_tetrachoric_accelerated`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_zero_right_eq_accelerated_tetrachoric`:
  dual-correlation accelerated tetrachoric series for $\Phi_\varrho^2(h, 0)$ across all
  $|\varrho| < 1$ (including $\varrho = 0$).
* `Papers.«arxiv-2312.00011».abs_owensT_le_gaussianPDF_mul_cdf`,
  `Papers.«arxiv-2312.00011».gaussianPDF_mul_cdf_le_div_two`,
  `Papers.«arxiv-2312.00011».strictAntiOn_gaussianPDF_div_two`: Gaussian tail upper bounds on
  $|T(h, r)|$ and strict decrease of $\varphi(u) / (2 u)$ on $(0, \infty)$.
* `Papers.«arxiv-2312.00011».rotCorr`, `Papers.«arxiv-2312.00011».rotCoordY`,
  `Papers.«arxiv-2312.00011».rotCoordZ`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_rotated_star`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_rotated_hat`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_rotated`:
  axis-rotation parameters, quadratic-form and density identities, individual $\varrho^*$ and
  $\hat{\varrho}$ rotated-quadrant decompositions on $|\varrho| < 1$, and the unified
  rotated-quadrant formula.
* `Papers.«arxiv-2312.00011».owen_reduction_benchmark_pos`,
  `Papers.«arxiv-2312.00011».owen_reduction_benchmark_neg`: exact high-precision benchmark
  identities at $\varrho = \pm\sqrt{2} / 2$ and $h = 21 / 10$.

## Source correspondence

* `OwenTjk.tex` (`arXiv:2312.00011v2`), Section 2 (Background
  results, lines 170–196 and 270–278, equations `(8)`, `(9)`, `(18)`) and Section 6 (Numeric issues
  and testing results, lines 653–656, 714–745, and 863, equation `(41)`).
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory Polynomial TauCeti.Probability
open scoped Topology NNReal Nat Real

namespace Papers.arxiv_2312_00011

/-! ### Probabilists' Hermite polynomials: Rodrigues formula and origin values -/

/-- Rodrigues Gaussian derivative formula for the probabilists' Hermite polynomials:
$He_k(x) = (-1)^k e^{\frac{1}{2} x^2} \frac{\mathrm{d}^k}{\mathrm{d}x^k} e^{-\frac{1}{2} x^2}$. -/
theorem aeval_hermite_eq_rodrigues (k : ℕ) (x : ℝ) :
    aeval x (Polynomial.hermite k) =
      (-1 : ℝ) ^ k * Real.exp (1 / 2 * x ^ 2) *
        deriv^[k] (fun t : ℝ ↦ Real.exp (-1 / 2 * t ^ 2)) x := by
  have hfun : (fun t : ℝ ↦ Real.exp (-1 / 2 * t ^ 2)) =
      fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2)) := by
    funext t; congr 1; ring
  have hexp : Real.exp (1 / 2 * x ^ 2) = Real.exp (x ^ 2 / 2) := by congr 1; ring
  rw [Polynomial.hermite_eq_deriv_gaussian' k x, hfun, hexp]; ring

/-- Odd-indexed probabilists' Hermite polynomials vanish at the origin. -/
theorem aeval_hermite_zero_of_odd {k : ℕ} (hk : Odd k) :
    aeval (0 : ℝ) (Polynomial.hermite k) = 0 := by
  rw [← Polynomial.coeff_zero_eq_aeval_zero',
    Polynomial.coeff_hermite_of_odd_add (by simpa using hk), map_zero]

/-- Even-indexed probabilists' Hermite polynomials at the origin satisfy
$He_{2k}(0) = (-1)^k (2k - 1)!!$ (with $(2 \cdot 0 - 1)!! = 0!! = 1$ matching $(-1)!! = 1$). -/
@[scoped simp, scoped grind =]
theorem aeval_hermite_two_mul_zero (k : ℕ) :
    aeval (0 : ℝ) (Polynomial.hermite (2 * k)) = (-1 : ℝ) ^ k * ((2 * k - 1)‼ : ℝ) := by
  have h := Polynomial.coeff_hermite_explicit k 0
  simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
  rw [← Polynomial.coeff_zero_eq_aeval_zero', h]
  push_cast; rfl

/-- Complete parity case split for $He_k(0)$ across all $k \in \mathbb{N}$, using
`Int.doubleFactorial` so $(-1)!! = 1$ at $k = 0$. -/
theorem aeval_hermite_zero_eq_ite (k : ℕ) :
    aeval (0 : ℝ) (Polynomial.hermite k) =
      if Odd k then 0 else (-1 : ℝ) ^ (k / 2) * (Int.doubleFactorial ((k : ℤ) - 1) : ℝ) := by
  split_ifs with hk
  · exact aeval_hermite_zero_of_odd hk
  · obtain ⟨m, rfl⟩ := (Nat.not_odd_iff_even.1 hk).exists_two_nsmul
    rw [smul_eq_mul, aeval_hermite_two_mul_zero m, Nat.mul_div_cancel_left m two_pos,
      Nat.cast_mul, Nat.cast_ofNat, Nat.intDoubleFactorial_two_mul_sub_one]

/-- Natural-number factorial decomposition $(2k)! = 2^k k!\,(2k - 1)!!$ for all $k \in \mathbb{N}$.
-/
theorem factorial_two_mul_eq_doubleFactorial :
    ∀ k : ℕ, (2 * k)! = 2 ^ k * k ! * (2 * k - 1)‼
  | 0 => rfl
  | m + 1 => by
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h1, Nat.factorial_eq_mul_doubleFactorial (2 * m + 1), ← h1,
      Nat.doubleFactorial_two_mul (m + 1), h2]

/-- Real-valued identity $(2k - 1)!! = (2k)! / (2^k k!)$ for all $k \in \mathbb{N}$. -/
theorem doubleFactorial_two_mul_sub_one_eq_div (k : ℕ) :
    ((2 * k - 1)‼ : ℝ) = ((2 * k)! : ℝ) / (2 ^ k * (k ! : ℝ)) := by
  have hfac : ((2 * k)! : ℝ) = 2 ^ k * (k ! : ℝ) * ((2 * k - 1)‼ : ℝ) := by
    exact_mod_cast factorial_two_mul_eq_doubleFactorial k
  have hden : (2 : ℝ) ^ k * (k ! : ℝ) ≠ 0 :=
    mul_ne_zero (by positivity) (Nat.cast_ne_zero.2 k.factorial_ne_zero)
  rw [hfac, mul_div_cancel_left₀ _ hden]

/-! ### Tetrachoric series expansions -/

private theorem one_sub_sq_pos' {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  nlinarith [sq_abs ρ, abs_nonneg ρ]

private theorem gaussianPDFReal_mul_mehlerSum_eq_bivariateNormalPDF {w : ℝ} (hw : |w| < 1)
    (x y : ℝ) :
    gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y *
        (1 / √(1 - w ^ 2) *
          Real.exp (-((w ^ 2 * (x ^ 2 + y ^ 2) - 2 * w * x * y) / (2 * (1 - w ^ 2))))) =
      bivariateNormalPDF w x y := by
  have hpos := one_sub_sq_pos' hw
  have hc : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ * (1 / √(1 - w ^ 2)) =
      (2 * Real.pi * √(1 - w ^ 2))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div, ← mul_inv]
  have hexp : -(x ^ 2 / 2) + -(y ^ 2 / 2) +
        -((w ^ 2 * (x ^ 2 + y ^ 2) - 2 * w * x * y) / (2 * (1 - w ^ 2))) =
      -(x ^ 2 - 2 * w * x * y + y ^ 2) / (2 * (1 - w ^ 2)) := by
    have := hpos.ne'; field_simp; ring
  rw [bivariateNormalPDF_def, gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
  calc (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) *
          ((√(2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2))) *
          (1 / √(1 - w ^ 2) *
            Real.exp (-((w ^ 2 * (x ^ 2 + y ^ 2) - 2 * w * x * y) / (2 * (1 - w ^ 2)))))
      = ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ * (1 / √(1 - w ^ 2))) *
          (Real.exp (-(x ^ 2 / 2)) * Real.exp (-(y ^ 2 / 2)) *
            Real.exp (-((w ^ 2 * (x ^ 2 + y ^ 2) - 2 * w * x * y) / (2 * (1 - w ^ 2))))) := by ring
    _ = (2 * Real.pi * √(1 - w ^ 2))⁻¹ *
          Real.exp (-(x ^ 2 - 2 * w * x * y + y ^ 2) / (2 * (1 - w ^ 2))) := by
        rw [hc, ← Real.exp_add, ← Real.exp_add, hexp]

private theorem summable_mehler_majorant {r₀ : ℝ} (hr₀_pos : 0 ≤ r₀) (hr₀_lt : r₀ < 1)
    (x y : ℝ) :
    Summable fun k : ℕ ↦
      1 / 2 * (r₀ ^ k / (k ! : ℝ) * aeval x (Polynomial.hermite k) ^ 2 +
        r₀ ^ k / (k ! : ℝ) * aeval y (Polynomial.hermite k) ^ 2) := by
  have hr₀ : |r₀| < 1 := by rwa [abs_of_nonneg hr₀_pos]
  have hx : Summable fun k : ℕ ↦ r₀ ^ k / (k ! : ℝ) * aeval x (Polynomial.hermite k) ^ 2 := by
    refine (Real.hasSum_hermite_bilinear hr₀ x x).summable.congr fun k ↦ ?_
    ring
  have hy : Summable fun k : ℕ ↦ r₀ ^ k / (k ! : ℝ) * aeval y (Polynomial.hermite k) ^ 2 := by
    refine (Real.hasSum_hermite_bilinear hr₀ y y).summable.congr fun k ↦ ?_
    ring
  exact (hx.add hy).mul_left (1 / 2)

private theorem norm_hermite_bilinear_le_majorant {w r₀ : ℝ} (hw : |w| ≤ r₀) (x y : ℝ) (k : ℕ) :
    ‖aeval x (Polynomial.hermite k) * aeval y (Polynomial.hermite k) * (w ^ k / (k ! : ℝ))‖ ≤
      1 / 2 * (r₀ ^ k / (k ! : ℝ) * aeval x (Polynomial.hermite k) ^ 2 +
        r₀ ^ k / (k ! : ℝ) * aeval y (Polynomial.hermite k) ^ 2) := by
  have hfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.2 k.factorial_pos
  have hpow : |w| ^ k ≤ r₀ ^ k := pow_le_pow_left₀ (abs_nonneg w) hw k
  have hamgm : |aeval x (Polynomial.hermite k)| * |aeval y (Polynomial.hermite k)| ≤
      1 / 2 * (aeval x (Polynomial.hermite k) ^ 2 + aeval y (Polynomial.hermite k) ^ 2) := by
    have h2 := two_mul_le_add_sq |aeval x (Polynomial.hermite k)| |aeval y (Polynomial.hermite k)|
    rw [sq_abs, sq_abs] at h2
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_of_pos hfac_pos]
  calc |aeval x (Polynomial.hermite k)| * |aeval y (Polynomial.hermite k)| * (|w| ^ k / (k ! : ℝ))
      ≤ (1 / 2 * (aeval x (Polynomial.hermite k) ^ 2 + aeval y (Polynomial.hermite k) ^ 2)) *
          (r₀ ^ k / (k ! : ℝ)) :=
        mul_le_mul hamgm (div_le_div_of_nonneg_right hpow hfac_pos.le) (by positivity)
          (by positivity)
    _ = 1 / 2 * (r₀ ^ k / (k ! : ℝ) * aeval x (Polynomial.hermite k) ^ 2 +
          r₀ ^ k / (k ! : ℝ) * aeval y (Polynomial.hermite k) ^ 2) := by ring

/-- Absolute summability of the tetrachoric series for $|\varrho| < 1$ and all
$x, y \in \mathbb{R}$. -/
theorem summable_norm_tetrachoric {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    Summable fun k : ℕ ↦
      ‖aeval x (Polynomial.hermite k) * aeval y (Polynomial.hermite k) *
        (ρ ^ (k + 1) / ((k + 1)! : ℝ))‖ := by
  set r₀ : ℝ := (|ρ| + 1) / 2
  have hr₀_pos : 0 ≤ r₀ := by dsimp [r₀]; positivity
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have hρ_le : |ρ| ≤ r₀ := by dsimp [r₀]; linarith
  refine (summable_mehler_majorant hr₀_pos hr₀_lt x y).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ ?_
  have hfac : ((k + 1)! : ℝ) = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  have hstep : ‖aeval x (Polynomial.hermite k) * aeval y (Polynomial.hermite k) *
        (ρ ^ (k + 1) / ((k + 1)! : ℝ))‖ ≤
      ‖aeval x (Polynomial.hermite k) * aeval y (Polynomial.hermite k) *
        (ρ ^ k / (k ! : ℝ))‖ := by
    have hrewrite : aeval x (Polynomial.hermite k) * aeval y (Polynomial.hermite k) *
          (ρ ^ (k + 1) / ((k + 1)! : ℝ)) =
        (ρ / ((k + 1 : ℕ) : ℝ)) *
          (aeval x (Polynomial.hermite k) * aeval y (Polynomial.hermite k) *
            (ρ ^ k / (k ! : ℝ))) := by
      rw [pow_succ, hfac]; ring
    have hratio : ‖ρ / ((k + 1 : ℕ) : ℝ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)),
        div_le_one (by positivity)]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      exact hρ.le.trans hk1
    rw [hrewrite, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hratio
  exact hstep.trans (norm_hermite_bilinear_le_majorant hρ_le x y k)

/-- Summability of the tetrachoric series for $|\varrho| < 1$ and all $x, y \in \mathbb{R}$. -/
theorem summable_tetrachoric {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    Summable fun k : ℕ ↦
      aeval x (Polynomial.hermite k) * aeval y (Polynomial.hermite k) *
        (ρ ^ (k + 1) / ((k + 1)! : ℝ)) :=
  (summable_norm_tetrachoric hρ x y).of_norm

/-- `HasSum` form of the tetrachoric expansion of $\Phi_\varrho^2(x, y)$ for $|\varrho| < 1$. -/
theorem hasSum_tetrachoric {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    HasSum
      (fun k : ℕ ↦
        aeval x (Polynomial.hermite k) * aeval y (Polynomial.hermite k) *
          (ρ ^ (k + 1) / ((k + 1)! : ℝ)))
      ((bivariateNormalCDF ρ x y - cdf (gaussianReal 0 1) x * cdf (gaussianReal 0 1) y) /
        (gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y)) := by
  set r₀ : ℝ := (|ρ| + 1) / 2
  have hr₀_pos : 0 ≤ r₀ := by dsimp [r₀]; positivity
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  let F : ℕ → ℝ → ℝ := fun k w ↦
    aeval x (Polynomial.hermite k) * aeval y (Polynomial.hermite k) * (w ^ k / (k ! : ℝ))
  let g : ℝ → ℝ := fun w ↦
    1 / √(1 - w ^ 2) * Real.exp (-((w ^ 2 * (x ^ 2 + y ^ 2) - 2 * w * x * y) / (2 * (1 - w ^ 2))))
  let B : ℕ → ℝ := fun k ↦
    1 / 2 * (r₀ ^ k / (k ! : ℝ) * aeval x (Polynomial.hermite k) ^ 2 +
      r₀ ^ k / (k ! : ℝ) * aeval y (Polynomial.hermite k) ^ 2)
  have hB_sum : Summable B := summable_mehler_majorant hr₀_pos hr₀_lt x y
  have hw_le {w : ℝ} (hw : w ∈ Set.uIoc (0 : ℝ) ρ) : |w| ≤ |ρ| := by
    rcases le_or_gt 0 ρ with h0 | h0
    · rw [uIoc_of_le h0] at hw
      rw [abs_of_pos hw.1, abs_of_nonneg h0]; exact hw.2
    · rw [uIoc_of_ge h0.le] at hw
      rw [abs_of_nonpos hw.2, abs_of_neg h0]; linarith [hw.1]
  have hdct : HasSum (fun k : ℕ ↦ ∫ w in (0 : ℝ)..ρ, F k w) (∫ w in (0 : ℝ)..ρ, g w) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ ↦ B k)
      (fun k ↦ (Continuous.aestronglyMeasurable (by dsimp [F]; fun_prop)))
      (fun k ↦ ae_of_all _ fun w hw ↦
        norm_hermite_bilinear_le_majorant ((hw_le hw).trans (by dsimp [r₀]; linarith)) x y k)
      (ae_of_all _ fun _ _ ↦ hB_sum)
      intervalIntegrable_const
      (ae_of_all _ fun w hw ↦ ?_)
    have hw_lt : |w| < 1 := (hw_le hw).trans_lt hρ
    refine (Real.hasSum_hermite_bilinear hw_lt x y).congr_fun fun k ↦ ?_
    dsimp [F]; ring
  have hint_term (k : ℕ) : ∫ w in (0 : ℝ)..ρ, F k w =
      aeval x (Polynomial.hermite k) * aeval y (Polynomial.hermite k) *
        (ρ ^ (k + 1) / ((k + 1)! : ℝ)) := by
    have hrew : (fun w : ℝ ↦ F k w) = fun w ↦
        (aeval x (Polynomial.hermite k) * aeval y (Polynomial.hermite k) / (k ! : ℝ)) * w ^ k := by
      funext w; dsimp [F]; ring
    have hfac : ((k + 1)! : ℝ) = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow k, zero_pow (Nat.succ_ne_zero k),
      sub_zero, hfac]
    have hk0 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  have hpdf_pos : 0 < gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y :=
    mul_pos (gaussianPDFReal_pos 0 1 x one_ne_zero) (gaussianPDFReal_pos 0 1 y one_ne_zero)
  have hint_rhs : ∫ w in (0 : ℝ)..ρ, g w =
      (bivariateNormalCDF ρ x y - cdf (gaussianReal 0 1) x * cdf (gaussianReal 0 1) y) /
        (gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y) := by
    rw [eq_div_iff hpdf_pos.ne', mul_comm, ← intervalIntegral.integral_const_mul]
    have hcongr : ∫ w in (0 : ℝ)..ρ, gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y * g w =
        ∫ w in (0 : ℝ)..ρ, bivariateNormalPDF w x y :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun w hw ↦
        gaussianPDFReal_mul_mehlerSum_eq_bivariateNormalPDF ((hw_le hw).trans_lt hρ) x y)
    rw [hcongr]
    linarith [bivariateNormalCDF_eq_add_intervalIntegral_pdf hρ.le x y]
  rw [← hint_rhs]
  exact hdct.congr_fun fun k ↦ (hint_term k).symm

/-- Tetrachoric series expansion of the bivariate standard normal cumulative distribution function
for $|\varrho| < 1$ and all $x, y \in \mathbb{R}$. -/
theorem bivariateNormalCDF_eq_tetrachoric_tsum {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    bivariateNormalCDF ρ x y =
      cdf (gaussianReal 0 1) x * cdf (gaussianReal 0 1) y +
        gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y *
          ∑' k : ℕ, aeval x (Polynomial.hermite k) * aeval y (Polynomial.hermite k) *
            (ρ ^ (k + 1) / ((k + 1)! : ℝ)) := by
  have hpdf_ne : gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y ≠ 0 :=
    (mul_pos (gaussianPDFReal_pos 0 1 x one_ne_zero) (gaussianPDFReal_pos 0 1 y one_ne_zero)).ne'
  rw [(hasSum_tetrachoric hρ x y).tsum_eq, mul_div_cancel₀ _ hpdf_ne]
  ring

private theorem tetrachoric_even_term_eq (ρ x : ℝ) (k : ℕ) :
    aeval x (Polynomial.hermite (2 * k)) * aeval (0 : ℝ) (Polynomial.hermite (2 * k)) *
        (ρ ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)) =
      aeval x (Polynomial.hermite (2 * k)) *
        ((-1 : ℝ) ^ k * ρ ^ (2 * k + 1) / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ))) := by
  rw [aeval_hermite_two_mul_zero k]
  have hfac : ((2 * k + 1)! : ℝ) =
      (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ)) * ((2 * k - 1)‼ : ℝ) := by
    have hnat : (2 * k + 1)! = (2 * k + 1) * (2 * k)! := Nat.factorial_succ (2 * k)
    rw [hnat, factorial_two_mul_eq_doubleFactorial k]
    push_cast; ring
  have hdf_ne : ((2 * k - 1)‼ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  have hden_ne : (2 : ℝ) ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (Nat.cast_ne_zero.2 k.factorial_ne_zero))
      (by positivity)
  rw [hfac]
  field_simp

/-- Absolute summability of the specialized $y = 0$ even-index tetrachoric series for
$|\varrho| < 1$. -/
theorem summable_norm_tetrachoric_zero_right {ρ : ℝ} (hρ : |ρ| < 1) (x : ℝ) :
    Summable fun k : ℕ ↦
      ‖aeval x (Polynomial.hermite (2 * k)) *
        ((-1 : ℝ) ^ k * ρ ^ (2 * k + 1) / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ)))‖ := by
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := mul_right_injective₀ two_ne_zero
  refine ((summable_norm_tetrachoric hρ x 0).comp_injective hinj).congr fun k ↦ ?_
  simpa only [Function.comp_apply] using congrArg norm (tetrachoric_even_term_eq ρ x k)

/-- Summability of the specialized $y = 0$ even-index tetrachoric series for $|\varrho| < 1$. -/
theorem summable_tetrachoric_zero_right {ρ : ℝ} (hρ : |ρ| < 1) (x : ℝ) :
    Summable fun k : ℕ ↦
      aeval x (Polynomial.hermite (2 * k)) *
        ((-1 : ℝ) ^ k * ρ ^ (2 * k + 1) / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ))) :=
  (summable_norm_tetrachoric_zero_right hρ x).of_norm

/-- `HasSum` form of the specialized $y = 0$ tetrachoric series for $|\varrho| < 1$. -/
theorem hasSum_tetrachoric_zero_right {ρ : ℝ} (hρ : |ρ| < 1) (x : ℝ) :
    HasSum
      (fun k : ℕ ↦
        aeval x (Polynomial.hermite (2 * k)) *
          ((-1 : ℝ) ^ k * ρ ^ (2 * k + 1) / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ))))
      ((bivariateNormalCDF ρ x 0 - 1 / 2 * cdf (gaussianReal 0 1) x) /
        (gaussianPDFReal 0 1 x / √(2 * Real.pi))) := by
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := mul_right_injective₀ two_ne_zero
  have hfull := hasSum_tetrachoric hρ x 0
  have hvanish : ∀ m : ℕ, m ∉ Set.range (fun k : ℕ ↦ 2 * k) →
      aeval x (Polynomial.hermite m) * aeval (0 : ℝ) (Polynomial.hermite m) *
        (ρ ^ (m + 1) / ((m + 1)! : ℝ)) = 0 := by
    intro m hm
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hodd
    · exact absurd ⟨k, by ring⟩ hm
    · rw [aeval_hermite_zero_of_odd hodd, mul_zero, zero_mul]
  have heven := (hinj.hasSum_iff hvanish).2 hfull
  have hrhs : (bivariateNormalCDF ρ x 0 - cdf (gaussianReal 0 1) x * cdf (gaussianReal 0 1) 0) /
        (gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 0) =
      (bivariateNormalCDF ρ x 0 - 1 / 2 * cdf (gaussianReal 0 1) x) /
        (gaussianPDFReal 0 1 x / √(2 * Real.pi)) := by
    have hpdf0 : gaussianPDFReal 0 1 0 = (√(2 * Real.pi))⁻¹ := by simp
    rw [cdf_gaussianReal_self 0 one_ne_zero, hpdf0, div_eq_mul_inv]
    congr 1; ring
  rw [← hrhs]
  exact heven.congr_fun fun k ↦ (tetrachoric_even_term_eq ρ x k).symm

/-- Specialized $y = 0$ tetrachoric series expansion of $\Phi_\varrho^2(x, 0)$ for $|\varrho| < 1$.
-/
theorem bivariateNormalCDF_zero_right_eq_tetrachoric_tsum {ρ : ℝ} (hρ : |ρ| < 1) (x : ℝ) :
    bivariateNormalCDF ρ x 0 =
      1 / 2 * cdf (gaussianReal 0 1) x +
        gaussianPDFReal 0 1 x / √(2 * Real.pi) *
          ∑' k : ℕ, aeval x (Polynomial.hermite (2 * k)) *
            ((-1 : ℝ) ^ k * ρ ^ (2 * k + 1) / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ))) := by
  have hpre_ne : gaussianPDFReal 0 1 x / √(2 * Real.pi) ≠ 0 :=
    (div_pos (gaussianPDFReal_pos 0 1 x one_ne_zero) (Real.sqrt_pos.2 (by positivity))).ne'
  rw [(hasSum_tetrachoric_zero_right hρ x).tsum_eq, mul_div_cancel₀ _ hpre_ne]
  ring

/-! ### Endpoint arcsine evaluation and accelerated dual-correlation tetrachoric series -/

private theorem hasSum_arcsin_of_abs_lt_one {s : ℝ} (hs : |s| < 1) :
    HasSum
      (fun k : ℕ ↦ ((2 * k - 1)‼ : ℝ) * s ^ (2 * k + 1) / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ)))
      (Real.arcsin s) := by
  have h0 := hasSum_tetrachoric_zero_right hs 0
  have hpdf0 : gaussianPDFReal 0 1 0 / √(2 * Real.pi) = 1 / (2 * Real.pi) := by
    have hc : (√(2 * Real.pi))⁻¹ / √(2 * Real.pi) = 1 / (2 * Real.pi) := by
      rw [div_eq_mul_inv, ← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
    simpa [gaussianPDFReal_zero_one] using hc
  have hrhs : (bivariateNormalCDF s 0 0 - 1 / 2 * cdf (gaussianReal 0 1) 0) /
        (gaussianPDFReal 0 1 0 / √(2 * Real.pi)) = Real.arcsin s := by
    rw [bivariateNormalCDF_zero_zero hs.le, cdf_gaussianReal_self 0 one_ne_zero, hpdf0]
    have := Real.pi_ne_zero; field_simp; ring
  rw [hrhs] at h0
  refine h0.congr_fun fun k ↦ ?_
  rw [aeval_hermite_two_mul_zero k]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  exact (calc (-1 : ℝ) ^ k * ((2 * k - 1)‼ : ℝ) *
          ((-1 : ℝ) ^ k * s ^ (2 * k + 1) / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ)))
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((2 * k - 1)‼ : ℝ) * s ^ (2 * k + 1) /
          (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ)) := by ring
    _ = ((2 * k - 1)‼ : ℝ) * s ^ (2 * k + 1) / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ)) := by
        rw [hsign, one_mul]).symm

/-- Endpoint evaluation $\sum_{k=0}^\infty \frac{(2k - 1)!!}{2^k k!\,(2k + 1)} = \frac{\pi}{2}$
obtained from the $s \to 1^-$ limit of the $x = 0$ tetrachoric series. -/
theorem hasSum_doubleFactorial_div_eq_pi_div_two :
    HasSum (fun k : ℕ ↦ ((2 * k - 1)‼ : ℝ) / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ)))
      (Real.pi / 2) := by
  let c : ℕ → ℝ := fun k ↦ ((2 * k - 1)‼ : ℝ) / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ))
  have hc_nn (k : ℕ) : 0 ≤ c k := by dsimp [c]; positivity
  have hc_sum : Summable c := by
    refine summable_of_sum_le hc_nn (c := Real.pi / 2) fun u ↦ ?_
    have hcont : Continuous fun s : ℝ ↦ ∑ k ∈ u, c k * s ^ (2 * k + 1) := by fun_prop
    have hlim : Tendsto (fun s : ℝ ↦ ∑ k ∈ u, c k * s ^ (2 * k + 1))
        (𝓝[<] (1 : ℝ)) (𝓝 (∑ k ∈ u, c k)) := by
      simpa [c] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    have hs_abs : |s| < 1 := by rw [abs_of_pos hs.1]; exact hs.2
    have h_arcsin : HasSum (fun k : ℕ ↦ c k * s ^ (2 * k + 1)) (Real.arcsin s) := by
      refine (hasSum_arcsin_of_abs_lt_one hs_abs).congr_fun fun k ↦ ?_
      dsimp [c]; ring
    exact (sum_le_hasSum u (fun k _ ↦ mul_nonneg (hc_nn k) (pow_nonneg hs.1.le _))
      h_arcsin).trans (Real.arcsin_le_pi_div_two s)
  have htannery : Tendsto (fun s : ℝ ↦ ∑' k : ℕ, c k * s ^ (2 * k + 1))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑' k : ℕ, c k)) := by
    refine tendsto_tsum_of_dominated_convergence hc_sum (fun k ↦ ?_) ?_
    · have hcont : Continuous fun s : ℝ ↦ c k * s ^ (2 * k + 1) := by fun_prop
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs k
      rw [Real.norm_of_nonneg (mul_nonneg (hc_nn k) (pow_nonneg hs.1.le _))]
      exact mul_le_of_le_one_right (hc_nn k) (pow_le_one₀ hs.1.le hs.2.le)
  have harcsin_lim : Tendsto (fun s : ℝ ↦ ∑' k : ℕ, c k * s ^ (2 * k + 1))
      (𝓝[<] (1 : ℝ)) (𝓝 (Real.pi / 2)) := by
    have hlim : Tendsto Real.arcsin (𝓝[<] (1 : ℝ)) (𝓝 (Real.pi / 2)) := by
      rw [← Real.arcsin_one]
      exact (Real.continuous_arcsin.tendsto 1).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    have hs_abs : |s| < 1 := by rw [abs_of_pos hs.1]; exact hs.2
    have h_arcsin : HasSum (fun k : ℕ ↦ c k * s ^ (2 * k + 1)) (Real.arcsin s) := by
      refine (hasSum_arcsin_of_abs_lt_one hs_abs).congr_fun fun k ↦ ?_
      dsimp [c]; ring
    exact h_arcsin.tsum_eq.symm
  have heq : ∑' k : ℕ, c k = Real.pi / 2 := tendsto_nhds_unique htannery harcsin_lim
  exact heq ▸ hc_sum.hasSum

/-- Dual-correlation reduction bounds: when $\sqrt{2} / 2 < |\varrho| < 1$, the primary slope
satisfies $|r| > 1$ while the dual correlation satisfies $|\overline{\varrho}| < \sqrt{2} / 2$ and
its slope satisfies $|\overline{r}| < 1$. -/
theorem dualCorr_bounds_of_sqrt_two_div_two_lt {ρ : ℝ} (hgt : √2 / 2 < |ρ|) (hlt : |ρ| < 1) :
    1 < |corrToSlope ρ| ∧ |dualCorr ρ| < √2 / 2 ∧ |corrToSlope (dualCorr ρ)| < 1 := by
  have h2pos : (0 : ℝ) < √2 / 2 := by positivity
  have hρ_ne : ρ ≠ 0 := fun h0 ↦ by simp [h0] at hgt; linarith
  have hsq_gt : 1 / 2 < ρ ^ 2 := by
    have h1 : (√2 / 2) ^ 2 < |ρ| ^ 2 := pow_lt_pow_left₀ hgt h2pos.le two_ne_zero
    rw [div_pow, Real.sq_sqrt zero_le_two, sq_abs] at h1
    linarith
  have hpos : 0 < 1 - ρ ^ 2 := one_sub_sq_pos' hlt
  have hslope_gt : 1 < |corrToSlope ρ| := by
    have hsq : 1 < |corrToSlope ρ| ^ 2 := by
      rw [sq_abs, corrToSlope_def, div_pow, Real.sq_sqrt hpos.le, lt_div_iff₀ hpos]
      linarith
    nlinarith [abs_nonneg (corrToSlope ρ)]
  have hdual_lt : |dualCorr ρ| < √2 / 2 := by
    have hsq : |dualCorr ρ| ^ 2 < (√2 / 2) ^ 2 := by
      rw [sq_abs, dualCorr_sq hlt.le, div_pow, Real.sq_sqrt zero_le_two]
      linarith
    nlinarith [abs_nonneg (dualCorr ρ)]
  have hdual_slope : |corrToSlope (dualCorr ρ)| < 1 := by
    rw [corrToSlope_dualCorr hlt hρ_ne, one_div, abs_inv]
    exact inv_lt_one_of_one_lt₀ hslope_gt
  exact ⟨hslope_gt, hdual_lt, hdual_slope⟩

/-- Absolute summability of the dual-correlation accelerated tetrachoric series across all
$|\varrho| < 1$ and $h \in \mathbb{R}$ (including $\varrho = 0$ where $\overline{\varrho} = 1$). -/
theorem summable_norm_tetrachoric_accelerated {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    Summable fun k : ℕ ↦
      ‖aeval (corrToSlope ρ * h) (Polynomial.hermite (2 * k)) *
        ((-1 : ℝ) ^ k * dualCorr ρ ^ (2 * k + 1) / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ)))‖ := by
  rcases eq_or_ne ρ 0 with rfl | hρ0
  · refine hasSum_doubleFactorial_div_eq_pi_div_two.summable.congr fun k ↦ ?_
    simp only [corrToSlope_zero, zero_mul, dualCorr_zero, one_pow, mul_one,
      aeval_hermite_two_mul_zero, Real.norm_eq_abs]
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hrew : (-1 : ℝ) ^ k * ((2 * k - 1)‼ : ℝ) *
          ((-1 : ℝ) ^ k / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ))) =
        ((2 * k - 1)‼ : ℝ) / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ)) := by
      calc (-1 : ℝ) ^ k * ((2 * k - 1)‼ : ℝ) *
              ((-1 : ℝ) ^ k / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ)))
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((2 * k - 1)‼ : ℝ) /
              (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ)) := by ring
        _ = ((2 * k - 1)‼ : ℝ) / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ)) := by rw [hsign, one_mul]
    rw [hrew, abs_of_nonneg (by positivity)]
  · exact summable_norm_tetrachoric_zero_right (abs_dualCorr_lt_one hρ hρ0) (corrToSlope ρ * h)

/-- Summability of the dual-correlation accelerated tetrachoric series across all $|\varrho| < 1$
and $h \in \mathbb{R}$. -/
theorem summable_tetrachoric_accelerated {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    Summable fun k : ℕ ↦
      aeval (corrToSlope ρ * h) (Polynomial.hermite (2 * k)) *
        ((-1 : ℝ) ^ k * dualCorr ρ ^ (2 * k + 1) / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ))) :=
  (summable_norm_tetrachoric_accelerated hρ h).of_norm

/-- `HasSum` form of the dual-correlation accelerated tetrachoric series across all $|\varrho| < 1$
and $h \in \mathbb{R}$. -/
theorem hasSum_tetrachoric_accelerated {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    HasSum
      (fun k : ℕ ↦
        aeval (corrToSlope ρ * h) (Polynomial.hermite (2 * k)) *
          ((-1 : ℝ) ^ k * dualCorr ρ ^ (2 * k + 1) / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ))))
      ((cdf (gaussianReal 0 1) h + 1 / 2 * cdf (gaussianReal 0 1) (corrToSlope ρ * h) -
          cdf (gaussianReal 0 1) h * cdf (gaussianReal 0 1) (corrToSlope ρ * h) -
          signBeta (corrToSlope ρ) - bivariateNormalCDF ρ h 0) /
        (gaussianPDFReal 0 1 (corrToSlope ρ * h) / √(2 * Real.pi))) := by
  rcases eq_or_ne ρ 0 with rfl | hρ0
  · have hpdf0 : gaussianPDFReal 0 1 0 / √(2 * Real.pi) = 1 / (2 * Real.pi) := by
      have hc : (√(2 * Real.pi))⁻¹ / √(2 * Real.pi) = 1 / (2 * Real.pi) := by
        rw [div_eq_mul_inv, ← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
      simpa [gaussianPDFReal_zero_one] using hc
    have hrhs : (cdf (gaussianReal 0 1) h + 1 / 2 * cdf (gaussianReal 0 1) (corrToSlope 0 * h) -
            cdf (gaussianReal 0 1) h * cdf (gaussianReal 0 1) (corrToSlope 0 * h) -
            signBeta (corrToSlope 0) - bivariateNormalCDF 0 h 0) /
          (gaussianPDFReal 0 1 (corrToSlope 0 * h) / √(2 * Real.pi)) = Real.pi / 2 := by
      simp only [corrToSlope_zero, zero_mul, signBeta_zero, bivariateNormalCDF_zero,
        cdf_gaussianReal_self 0 one_ne_zero, hpdf0]
      have := Real.pi_ne_zero; field_simp; ring
    rw [hrhs]
    refine hasSum_doubleFactorial_div_eq_pi_div_two.congr_fun fun k ↦ ?_
    simp only [corrToSlope_zero, zero_mul, dualCorr_zero, one_pow, mul_one,
      aeval_hermite_two_mul_zero]
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    exact (calc ((2 * k - 1)‼ : ℝ) / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((2 * k - 1)‼ : ℝ) /
            (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ)) := by rw [hsign, one_mul]
      _ = (-1 : ℝ) ^ k * ((2 * k - 1)‼ : ℝ) *
            ((-1 : ℝ) ^ k / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ))) := by ring).symm
  · have hdual := hasSum_tetrachoric_zero_right (abs_dualCorr_lt_one hρ hρ0) (corrToSlope ρ * h)
    have hfunc := bivariateNormalCDF_add_dualCorr hρ h
    have hnum : bivariateNormalCDF (dualCorr ρ) (corrToSlope ρ * h) 0 -
          1 / 2 * cdf (gaussianReal 0 1) (corrToSlope ρ * h) =
        cdf (gaussianReal 0 1) h + 1 / 2 * cdf (gaussianReal 0 1) (corrToSlope ρ * h) -
          cdf (gaussianReal 0 1) h * cdf (gaussianReal 0 1) (corrToSlope ρ * h) -
          signBeta (corrToSlope ρ) - bivariateNormalCDF ρ h 0 := by
      linarith
    rwa [hnum] at hdual

/-- Dual-correlation accelerated tetrachoric series representation of $\Phi_\varrho^2(h, 0)$ valid
for all $|\varrho| < 1$ and all $h \in \mathbb{R}$. -/
theorem bivariateNormalCDF_zero_right_eq_accelerated_tetrachoric {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    bivariateNormalCDF ρ h 0 =
      cdf (gaussianReal 0 1) h + 1 / 2 * cdf (gaussianReal 0 1) (corrToSlope ρ * h) -
        cdf (gaussianReal 0 1) h * cdf (gaussianReal 0 1) (corrToSlope ρ * h) -
        gaussianPDFReal 0 1 (corrToSlope ρ * h) / √(2 * Real.pi) *
          (∑' k : ℕ, aeval (corrToSlope ρ * h) (Polynomial.hermite (2 * k)) *
            ((-1 : ℝ) ^ k * dualCorr ρ ^ (2 * k + 1) / (2 ^ k * (k ! : ℝ) * (2 * k + 1 : ℝ)))) -
        signBeta (corrToSlope ρ) := by
  have hpre_ne : gaussianPDFReal 0 1 (corrToSlope ρ * h) / √(2 * Real.pi) ≠ 0 :=
    (div_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) (Real.sqrt_pos.2 (by positivity))).ne'
  rw [(hasSum_tetrachoric_accelerated hρ h).tsum_eq, mul_div_cancel₀ _ hpre_ne]
  ring

/-! ### Gaussian tail bounds on Owen's $T$ function -/

private theorem abs_owensT_eq_owensT_abs (h r : ℝ) :
    |Real.owensT h r| = Real.owensT |h| |r| := by
  have hh : Real.owensT |h| |r| = Real.owensT h |r| := by
    rcases le_or_gt 0 h with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0, Real.owensT_neg_left]
  have hnonneg : 0 ≤ Real.owensT h |r| := by
    rw [Real.owensT_def]
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (abs_nonneg r) fun t _ ↦ by positivity)
  rw [hh]
  rcases le_or_gt 0 r with hr0 | hr0
  · rw [abs_of_nonneg hr0] at hnonneg ⊢
    exact abs_of_nonneg hnonneg
  · have hneg : Real.owensT h r = -Real.owensT h |r| := by
      rw [abs_of_neg hr0, Real.owensT_neg_right, neg_neg]
    rw [hneg, abs_neg, abs_of_nonneg hnonneg]

/-- Sharp Gaussian tail upper bound on Owen's $T$ function: for $h \ne 0$ and all
$r \in \mathbb{R}$, $|T(h, r)| \le \varphi(h)\,(\Phi(|r|\,|h|) - 1 / 2) / |h|$. -/
theorem abs_owensT_le_gaussianPDF_mul_cdf {h : ℝ} (hh : h ≠ 0) (r : ℝ) :
    |Real.owensT h r| ≤
      gaussianPDFReal 0 1 h * (cdf (gaussianReal 0 1) (|r| * |h|) - 1 / 2) / |h| := by
  set u : ℝ := |h|
  set a : ℝ := |r|
  have hu : 0 < u := abs_pos.2 hh
  have ha : 0 ≤ a := abs_nonneg r
  have hpdf_abs : gaussianPDFReal 0 1 u = gaussianPDFReal 0 1 h := by
    simp [u, gaussianPDFReal_zero_one]
  have hsplit (t : ℝ) :
      (2 * Real.pi)⁻¹ * Real.exp (-u ^ 2 * (1 + t ^ 2) / 2) =
        gaussianPDFReal 0 1 u * gaussianPDFReal 0 1 (u * t) := by
    have hc : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hexp : -u ^ 2 * (1 + t ^ 2) / 2 = -(u ^ 2 / 2) + -((u * t) ^ 2 / 2) := by ring
    rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one, hexp, Real.exp_add]
    calc (2 * Real.pi)⁻¹ * (Real.exp (-(u ^ 2 / 2)) * Real.exp (-((u * t) ^ 2 / 2)))
        = ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) *
            (Real.exp (-(u ^ 2 / 2)) * Real.exp (-((u * t) ^ 2 / 2))) := by rw [hc]
      _ = (√(2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) *
            ((√(2 * Real.pi))⁻¹ * Real.exp (-((u * t) ^ 2 / 2))) := by ring
  have hmono : ∫ t in (0 : ℝ)..a, Real.exp (-u ^ 2 * (1 + t ^ 2) / 2) / (1 + t ^ 2) ≤
      ∫ t in (0 : ℝ)..a, Real.exp (-u ^ 2 * (1 + t ^ 2) / 2) := by
    refine intervalIntegral.integral_mono_on ha
      (Continuous.intervalIntegrable (Continuous.div (by fun_prop) (by fun_prop)
        fun _ ↦ by positivity) 0 a)
      (Continuous.intervalIntegrable (by fun_prop) 0 a)
      fun t _ ↦ ?_
    exact div_le_self (Real.exp_nonneg _) (by nlinarith [sq_nonneg t])
  have hmass : u * ∫ t in (0 : ℝ)..a, gaussianPDFReal 0 1 (u * t) =
      cdf (gaussianReal 0 1) (a * u) - 1 / 2 := by
    rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left, mul_zero, mul_comm u a,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
        (integrable_gaussianPDFReal 0 1).intervalIntegrable,
      cdf_gaussianReal_self 0 one_ne_zero]
  have hint_eq : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..a, Real.exp (-u ^ 2 * (1 + t ^ 2) / 2) =
      gaussianPDFReal 0 1 u * (cdf (gaussianReal 0 1) (a * u) - 1 / 2) / u := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [hsplit]
    rw [intervalIntegral.integral_const_mul, eq_div_iff hu.ne', mul_assoc, mul_comm _ u, hmass]
  rw [abs_owensT_eq_owensT_abs, ← hpdf_abs, Real.owensT_def]
  exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq hint_eq

/-- Uniform slope-independent bound
$\varphi(h)\,(\Phi(|r|\,|h|) - 1 / 2) / |h| \le \varphi(h) / (2\,|h|)$ for $h \ne 0$. -/
theorem gaussianPDF_mul_cdf_le_div_two {h : ℝ} (hh : h ≠ 0) (r : ℝ) :
    gaussianPDFReal 0 1 h * (cdf (gaussianReal 0 1) (|r| * |h|) - 1 / 2) / |h| ≤
      gaussianPDFReal 0 1 h / (2 * |h|) := by
  have habs : 0 < |h| := abs_pos.2 hh
  have hcdf : cdf (gaussianReal 0 1) (|r| * |h|) - 1 / 2 ≤ 1 / 2 := by
    linarith [cdf_le_one (gaussianReal 0 1) (|r| * |h|)]
  calc gaussianPDFReal 0 1 h * (cdf (gaussianReal 0 1) (|r| * |h|) - 1 / 2) / |h|
      ≤ gaussianPDFReal 0 1 h * (1 / 2) / |h| :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcdf (gaussianPDFReal_nonneg 0 1 h)) habs.le
    _ = gaussianPDFReal 0 1 h / (2 * |h|) := by ring

/-- Combined slope-independent Gaussian tail bound $|T(h, r)| \le \varphi(h) / (2\,|h|)$ for
$h \ne 0$. -/
theorem abs_owensT_le_gaussianPDF_div_two {h : ℝ} (hh : h ≠ 0) (r : ℝ) :
    |Real.owensT h r| ≤ gaussianPDFReal 0 1 h / (2 * |h|) :=
  (abs_owensT_le_gaussianPDF_mul_cdf hh r).trans (gaussianPDF_mul_cdf_le_div_two hh r)

/-- Strict decrease of the upper bound $u \mapsto \varphi(u) / (2 u)$ on $(0, \infty)$. -/
theorem strictAntiOn_gaussianPDF_div_two :
    StrictAntiOn (fun u : ℝ ↦ gaussianPDFReal 0 1 u / (2 * u)) (Set.Ioi 0) := by
  intro u hu v hv huv
  rw [mem_Ioi] at hu hv
  have hpdf_lt : gaussianPDFReal 0 1 v < gaussianPDFReal 0 1 u := by
    rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) (by positivity)
    have hsq : u ^ 2 < v ^ 2 := pow_lt_pow_left₀ huv hu.le two_ne_zero
    linarith
  have hinv_lt : (2 * v)⁻¹ < (2 * u)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by linarith)
  dsimp only
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul'' hpdf_lt hinv_lt (gaussianPDFReal_nonneg 0 1 v) (by positivity)

/-- Underflow threshold bound: if $0 < \eta < 1$, $|r| \le 1$, and
$\exp(-\frac{1}{2}(1 + r^2) h^2) < \eta$, then $\sqrt{-\log \eta} < |h|$ and
$|T(h, r)| < \varphi(\sqrt{-\log \eta}) / (2 \sqrt{-\log \eta})$. -/
theorem abs_owensT_lt_of_exp_lt {h r η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hr : |r| ≤ 1)
    (hexp : Real.exp (-1 / 2 * (1 + r ^ 2) * h ^ 2) < η) :
    √(-Real.log η) < |h| ∧
      |Real.owensT h r| < gaussianPDFReal 0 1 √(-Real.log η) / (2 * √(-Real.log η)) := by
  have hlog_neg : Real.log η < 0 := Real.log_neg hη0 hη1
  have hmax_pos : 0 < √(-Real.log η) := Real.sqrt_pos.2 (neg_pos.2 hlog_neg)
  have hr2 : 1 + r ^ 2 ≤ 2 := by nlinarith [sq_abs r, abs_nonneg r]
  have hq : -Real.log η < 1 / 2 * (1 + r ^ 2) * h ^ 2 := by
    have h1 := (Real.log_lt_log_iff (Real.exp_pos _) hη0).2 hexp
    rw [Real.log_exp] at h1; linarith
  have hsq_gt : -Real.log η < h ^ 2 := by nlinarith [sq_nonneg h]
  have hh_gt : √(-Real.log η) < |h| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (neg_pos.2 hlog_neg).le hsq_gt
  have hh_ne : h ≠ 0 := abs_pos.1 (hmax_pos.trans hh_gt)
  have hpdf_abs : gaussianPDFReal 0 1 h = gaussianPDFReal 0 1 |h| := by
    simp [gaussianPDFReal_zero_one]
  refine ⟨hh_gt, (abs_owensT_le_gaussianPDF_div_two hh_ne r).trans_lt ?_⟩
  rw [hpdf_abs]
  exact strictAntiOn_gaussianPDF_div_two hmax_pos (hmax_pos.trans hh_gt) hh_gt

/-! ### Axis-rotation parameters, quadratic-form invariance, and rotated-quadrant identities -/

/-- Rotated correlation parameter $\tilde{\varrho} = -\sqrt{(1 - |\varrho|) / 2}$ eliminating the
near-singular regime $|\varrho| \approx 1$. -/
def rotCorr (ρ : ℝ) : ℝ := -√((1 - |ρ|) / 2)

theorem rotCorr_def (ρ : ℝ) : rotCorr ρ = -√((1 - |ρ|) / 2) := by rfl

/-- Sign-adjusted vertical threshold $\tilde{y} = y\,\mathrm{sgn}(\varrho)$. -/
def rotCoordY (ρ y : ℝ) : ℝ := y * sgn ρ

theorem rotCoordY_def (ρ y : ℝ) : rotCoordY ρ y = y * sgn ρ := by rfl

/-- Rotated difference threshold $z = (x - \tilde{y}) / \sqrt{2(1 - |\varrho|)}$. -/
def rotCoordZ (ρ x y : ℝ) : ℝ := (x - rotCoordY ρ y) / √(2 * (1 - |ρ|))

theorem rotCoordZ_def (ρ x y : ℝ) :
    rotCoordZ ρ x y = (x - rotCoordY ρ y) / √(2 * (1 - |ρ|)) := by rfl

@[simp, grind =] theorem rotCorr_zero : rotCorr 0 = -(√2 / 2) := by
  have h : (1 : ℝ) / 2 = (√2 / 2) ^ 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  rw [rotCorr_def, abs_zero, sub_zero, h, Real.sqrt_sq (by positivity)]

@[simp, grind =] theorem rotCorr_neg (ρ : ℝ) : rotCorr (-ρ) = rotCorr ρ := by
  simp [rotCorr_def]

@[simp, grind =] theorem rotCorr_one : rotCorr 1 = 0 := by simp [rotCorr_def]
@[grind =] theorem rotCorr_neg_one : rotCorr (-1) = 0 := by simp [rotCorr_def]

@[simp, grind =] theorem abs_rotCorr (ρ : ℝ) : |rotCorr ρ| = √((1 - |ρ|) / 2) := by
  rw [rotCorr_def, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]

@[simp, grind =] theorem rotCoordY_zero_left (y : ℝ) : rotCoordY 0 y = y := by
  simp [rotCoordY_def]

@[simp, grind =] theorem rotCoordY_zero_right (ρ : ℝ) : rotCoordY ρ 0 = 0 := by
  simp [rotCoordY_def]

@[simp, grind =] theorem rotCoordY_sq (ρ y : ℝ) : rotCoordY ρ y ^ 2 = y ^ 2 := by
  rw [rotCoordY_def, mul_pow, sgn_sq, mul_one]

@[simp, grind =] theorem rotCoordZ_self_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ) :
    rotCoordZ ρ x x = 0 := by
  rw [rotCoordZ_def, rotCoordY_def, sgn_of_nonneg hρ, mul_one, sub_self, zero_div]

theorem rotCorr_sq {ρ : ℝ} (hρ : |ρ| ≤ 1) : rotCorr ρ ^ 2 = (1 - |ρ|) / 2 := by
  rw [rotCorr_def, neg_sq, Real.sq_sqrt (by linarith)]

theorem one_sub_rotCorr_sq {ρ : ℝ} (hρ : |ρ| ≤ 1) : 1 - rotCorr ρ ^ 2 = (1 + |ρ|) / 2 := by
  rw [rotCorr_sq hρ]; ring

/-- For $|\varrho| < 1$, the rotated correlation satisfies $|\tilde{\varrho}| < 1$. -/
theorem abs_rotCorr_lt_one {ρ : ℝ} (hρ : |ρ| < 1) : |rotCorr ρ| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one, rotCorr_sq hρ.le]
  linarith [abs_nonneg ρ]

/-- Worst-case correlation bound $\min\{|\varrho|, \sqrt{(1 - |\varrho|) / 2}\} \le 1 / 2$ for all
$\varrho \in \mathbb{R}$. -/
theorem min_abs_sqrt_one_sub_abs_div_two_le_half (ρ : ℝ) :
    min |ρ| (√((1 - |ρ|) / 2)) ≤ 1 / 2 := by
  rcases le_or_gt |ρ| (1 / 2) with hle | hgt
  · exact min_le_of_left_le hle
  · refine min_le_of_right_le ?_
    rw [Real.sqrt_le_left (by norm_num)]
    linarith

/-- Restated correlation bound $\min\{|\varrho|, |\tilde{\varrho}|\} \le 1 / 2$ for all
$\varrho \in \mathbb{R}$. -/
theorem min_abs_abs_rotCorr_le_half (ρ : ℝ) : min |ρ| |rotCorr ρ| ≤ 1 / 2 := by
  rw [abs_rotCorr]; exact min_abs_sqrt_one_sub_abs_div_two_le_half ρ

private theorem rotCorr_mul_rotCoordZ {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    rotCorr ρ * rotCoordZ ρ x y = -(x - rotCoordY ρ y) / 2 := by
  have h1 : 0 < 1 - |ρ| := sub_pos.2 hρ
  have hs : √(2 * (1 - |ρ|)) = 2 * √((1 - |ρ|) / 2) := by
    have hsq : (2 * √((1 - |ρ|) / 2)) ^ 2 = 2 * (1 - |ρ|) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hs_ne : √((1 - |ρ|) / 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [rotCorr_def, rotCoordZ_def, hs]
  field_simp

/-- Equality of the two rotated quadratic-form numerators:
$\tilde{y}^2 - 2\tilde{\varrho}\tilde{y} z + z^2 = x^2 + 2\tilde{\varrho} x z + z^2$ for
$|\varrho| < 1$. -/
theorem rot_quad_num_eq {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    rotCoordY ρ y ^ 2 - 2 * rotCorr ρ * rotCoordY ρ y * rotCoordZ ρ x y +
        rotCoordZ ρ x y ^ 2 =
      x ^ 2 + 2 * rotCorr ρ * x * rotCoordZ ρ x y + rotCoordZ ρ x y ^ 2 := by
  have hmul := rotCorr_mul_rotCoordZ hρ x y
  calc rotCoordY ρ y ^ 2 - 2 * rotCorr ρ * rotCoordY ρ y * rotCoordZ ρ x y + rotCoordZ ρ x y ^ 2
      = rotCoordY ρ y ^ 2 - 2 * rotCoordY ρ y * (rotCorr ρ * rotCoordZ ρ x y) +
          rotCoordZ ρ x y ^ 2 := by ring
    _ = x * rotCoordY ρ y + rotCoordZ ρ x y ^ 2 := by rw [hmul]; ring
    _ = x ^ 2 + 2 * x * (rotCorr ρ * rotCoordZ ρ x y) + rotCoordZ ρ x y ^ 2 := by rw [hmul]; ring
    _ = x ^ 2 + 2 * rotCorr ρ * x * rotCoordZ ρ x y + rotCoordZ ρ x y ^ 2 := by ring

/-- Quadratic-form invariance $\tilde{q} = q$ for the first rotated branch $(z, \tilde{y})$ when
$|\varrho| < 1$. -/
theorem rot_quad_first_eq {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    (rotCoordY ρ y ^ 2 - 2 * rotCorr ρ * rotCoordY ρ y * rotCoordZ ρ x y +
        rotCoordZ ρ x y ^ 2) / (2 * (1 - rotCorr ρ ^ 2)) =
      (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)) := by
  have h1 : 0 < 1 - |ρ| := sub_pos.2 hρ
  have h2 : 0 < 1 + |ρ| := by linarith [abs_nonneg ρ]
  have hmul := rotCorr_mul_rotCoordZ hρ x y
  have hz2 : rotCoordZ ρ x y ^ 2 = (x - rotCoordY ρ y) ^ 2 / (2 * (1 - |ρ|)) := by
    rw [rotCoordZ_def, div_pow, Real.sq_sqrt (by positivity)]
  have hxy : |ρ| * rotCoordY ρ y = ρ * y := by
    rw [rotCoordY_def, ← mul_assoc, mul_comm |ρ| y, mul_assoc, abs_mul_sgn, mul_comm]
  have hnum : rotCoordY ρ y ^ 2 - 2 * rotCorr ρ * rotCoordY ρ y * rotCoordZ ρ x y +
        rotCoordZ ρ x y ^ 2 =
      (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - |ρ|)) := by
    calc rotCoordY ρ y ^ 2 - 2 * rotCorr ρ * rotCoordY ρ y * rotCoordZ ρ x y +
            rotCoordZ ρ x y ^ 2
        = rotCoordY ρ y ^ 2 - 2 * rotCoordY ρ y * (rotCorr ρ * rotCoordZ ρ x y) +
            rotCoordZ ρ x y ^ 2 := by ring
      _ = x * rotCoordY ρ y + (x - rotCoordY ρ y) ^ 2 / (2 * (1 - |ρ|)) := by
          rw [hmul, hz2]; ring
      _ = (x ^ 2 - 2 * x * (|ρ| * rotCoordY ρ y) + rotCoordY ρ y ^ 2) / (2 * (1 - |ρ|)) := by
          have := h1.ne'; field_simp; ring
      _ = (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - |ρ|)) := by
          rw [hxy, rotCoordY_sq]; ring
  have hden : 1 - ρ ^ 2 = (1 - |ρ|) * (1 + |ρ|) := by rw [← sq_abs]; ring
  rw [hnum, one_sub_rotCorr_sq hρ.le, hden]
  have := h1.ne'; have := h2.ne'; field_simp

/-- Quadratic-form invariance $\tilde{q} = q$ for the second rotated branch $(-z, x)$ when
$|\varrho| < 1$. -/
theorem rot_quad_second_eq {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    (x ^ 2 + 2 * rotCorr ρ * x * rotCoordZ ρ x y + rotCoordZ ρ x y ^ 2) /
        (2 * (1 - rotCorr ρ ^ 2)) =
      (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)) := by
  rw [← rot_quad_num_eq hρ, rot_quad_first_eq hρ]

private theorem two_mul_pi_mul_sqrt_one_sub_rotCorr_sq {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    2 * Real.pi * √(1 - rotCorr ρ ^ 2) = Real.pi * √(2 * (1 + |ρ|)) := by
  have h2 : 0 < 1 + |ρ| := by linarith [abs_nonneg ρ]
  have hsq : 1 - rotCorr ρ ^ 2 = (√(2 * (1 + |ρ|)) / 2) ^ 2 := by
    rw [one_sub_rotCorr_sq hρ, div_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hsq, Real.sqrt_sq (by positivity)]; ring

/-- Rotated bivariate normal density identity on the first branch:
$\varphi_{\tilde{\varrho}}^2(z, \tilde{y}) = e^{-q} / (\pi \sqrt{2(1 + |\varrho|)})$ for
$|\varrho| < 1$. -/
theorem bivariateNormalPDF_rotCorr_first {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    bivariateNormalPDF (rotCorr ρ) (rotCoordZ ρ x y) (rotCoordY ρ y) =
      Real.exp (-((x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))) /
        (Real.pi * √(2 * (1 + |ρ|))) := by
  have hquad : -(rotCoordZ ρ x y ^ 2 - 2 * rotCorr ρ * rotCoordZ ρ x y * rotCoordY ρ y +
        rotCoordY ρ y ^ 2) / (2 * (1 - rotCorr ρ ^ 2)) =
      -((x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) := by
    rw [neg_div, ← rot_quad_first_eq hρ]
    congr 2; ring
  rw [bivariateNormalPDF_def, two_mul_pi_mul_sqrt_one_sub_rotCorr_sq hρ.le, hquad, inv_mul_eq_div]

/-- Rotated bivariate normal density identity on the second branch:
$\varphi_{\tilde{\varrho}}^2(-z, x) = e^{-q} / (\pi \sqrt{2(1 + |\varrho|)})$ for $|\varrho| < 1$.
-/
theorem bivariateNormalPDF_rotCorr_second {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    bivariateNormalPDF (rotCorr ρ) (-rotCoordZ ρ x y) x =
      Real.exp (-((x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))) /
        (Real.pi * √(2 * (1 + |ρ|))) := by
  have hquad : -((-rotCoordZ ρ x y) ^ 2 - 2 * rotCorr ρ * (-rotCoordZ ρ x y) * x + x ^ 2) /
        (2 * (1 - rotCorr ρ ^ 2)) =
      -((x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) := by
    rw [neg_div, ← rot_quad_second_eq hρ]
    congr 2; ring
  rw [bivariateNormalPDF_def, two_mul_pi_mul_sqrt_one_sub_rotCorr_sq hρ.le, hquad, inv_mul_eq_div]

/-- Equality of the two rotated branch densities
$\varphi_{\tilde{\varrho}}^2(z, \tilde{y}) = \varphi_{\tilde{\varrho}}^2(-z, x)$ for
$|\varrho| < 1$. -/
theorem bivariateNormalPDF_rotCorr_eq {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    bivariateNormalPDF (rotCorr ρ) (rotCoordZ ρ x y) (rotCoordY ρ y) =
      bivariateNormalPDF (rotCorr ρ) (-rotCoordZ ρ x y) x := by
  rw [bivariateNormalPDF_rotCorr_first hρ, bivariateNormalPDF_rotCorr_second hρ]

private theorem measure_fst_singleton_bivariateNormalLaw_eq_zero (c a : ℝ) :
    bivariateNormalLaw c ({a} ×ˢ Set.univ) = 0 := by
  let _ := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hpre : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {a} = {a} ×ˢ Set.univ := by ext p; simp
  rw [← hpre, ← Measure.map_apply measurable_fst (measurableSet_singleton a),
    map_fst_bivariateNormalLaw, measure_singleton]

/-- First axis-rotation decomposition: for $|\varrho| < 1$ and all $x, y \in \mathbb{R}$,
$\Phi_\varrho^2(x, y) = \Phi_{\varrho^*}^2\bigl(\frac{x - y}{\sqrt{2(1 - \varrho)}}, y\bigr) +
\Phi_{\varrho^*}^2\bigl(-\frac{x - y}{\sqrt{2(1 - \varrho)}}, x\bigr)$ with
$\varrho^* = -\sqrt{(1 - \varrho) / 2}$. -/
theorem bivariateNormalCDF_eq_rotated_star {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    bivariateNormalCDF ρ x y =
      bivariateNormalCDF (-√((1 - ρ) / 2)) ((x - y) / √(2 * (1 - ρ))) y +
        bivariateNormalCDF (-√((1 - ρ) / 2)) (-((x - y) / √(2 * (1 - ρ)))) x := by
  have ⟨hρ_gt, hρ1⟩ := abs_lt.1 hρ
  let γ := gaussianReal (0 : ℝ) 1
  let μ := γ.prod γ
  set c : ℝ := √((1 + ρ) / 2)
  set s : ℝ := √((1 - ρ) / 2)
  have hc_pos : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hc2 : c ^ 2 = (1 + ρ) / 2 := Real.sq_sqrt (by linarith)
  have hs2 : s ^ 2 = (1 - ρ) / 2 := Real.sq_sqrt (by linarith)
  have hcs_sum : c ^ 2 + s ^ 2 = 1 := by linarith
  have hcs_diff : c ^ 2 - s ^ 2 = ρ := by linarith
  have hc_le : c ≤ 1 := by nlinarith
  have hsqrt_rho : √(1 - ρ ^ 2) = 2 * c * s := by
    have hsq : (2 * c * s) ^ 2 = 1 - ρ ^ 2 := by
      calc (2 * c * s) ^ 2 = 4 * c ^ 2 * s ^ 2 := by ring
        _ = 1 - ρ ^ 2 := by rw [hc2, hs2]; ring
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hsqrt_two : √(2 * (1 - ρ)) = 2 * s := by
    have hsq : (2 * s) ^ 2 = 2 * (1 - ρ) := by rw [mul_pow, hs2]; ring
    rw [← hsq, Real.sqrt_sq (by positivity)]
  let R : ℝ × ℝ → ℝ × ℝ := fun u ↦ (c * u.1 + s * u.2, s * u.1 - c * u.2)
  have hR_map : μ.map R = μ := by
    set θ : ℝ := Real.arccos c
    have hcos : Real.cos θ = c := Real.cos_arccos (by linarith) hc_le
    have hsin : Real.sin θ = s := by
      dsimp [θ]; rw [Real.sin_arccos]
      congr 1; linarith
    simpa [R, μ, γ, hcos, hsin] using
      (TauCeti.Probability.measurePreserving_reflection_gaussianReal θ).map_eq
  let X : ℝ × ℝ → ℝ := fun u ↦ c * u.1 + s * u.2
  let Y : ℝ × ℝ → ℝ := fun u ↦ c * u.1 - s * u.2
  have hlaw_XY : bivariateNormalLaw ρ = μ.map (fun u ↦ (X u, Y u)) := by
    rw [bivariateNormalLaw_def]
    change μ.map (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2)) = _
    conv_lhs => rw [← hR_map, Measure.map_map (by fun_prop) (by fun_prop)]
    apply congrArg (fun f ↦ μ.map f); funext u
    dsimp [R, X, Y]
    ext
    · rfl
    · rw [hsqrt_rho, ← hcs_diff]
      linear_combination (c * u.1 - s * u.2) * hcs_sum
  have hsqrt_s : √(1 - s ^ 2) = c := by
    have h1 : 1 - s ^ 2 = c ^ 2 := by linarith
    rw [h1, Real.sqrt_sq hc_pos.le]
  have hlaw_1 : bivariateNormalLaw (-s) = μ.map (fun u ↦ (u.2, Y u)) := by
    have hswap : μ.map Prod.swap = μ := Measure.prod_swap
    rw [bivariateNormalLaw_def]
    change μ.map (fun p : ℝ × ℝ ↦ (p.1, -s * p.1 + √(1 - (-s) ^ 2) * p.2)) = _
    conv_lhs => rw [← hswap, Measure.map_map (by fun_prop) measurable_swap]
    apply congrArg (fun f ↦ μ.map f); funext u
    simp only [Function.comp_apply, Prod.swap, neg_sq, hsqrt_s, Y]
    ext <;> [rfl; ring]
  have hlaw_2 : bivariateNormalLaw (-s) = μ.map (fun u ↦ (-u.2, X u)) := by
    have hneg_swap : μ.map (fun u : ℝ × ℝ ↦ (-u.2, u.1)) = μ := by
      have hcomp : (fun u : ℝ × ℝ ↦ (-u.2, u.1)) = Prod.map Neg.neg id ∘ Prod.swap := rfl
      rw [hcomp, ← Measure.map_map (measurable_neg.prodMap measurable_id) measurable_swap,
        Measure.prod_swap, ← Measure.map_prod_map _ _ measurable_neg measurable_id,
        gaussianReal_map_neg, neg_zero, Measure.map_id]
    rw [bivariateNormalLaw_def]
    change μ.map (fun p : ℝ × ℝ ↦ (p.1, -s * p.1 + √(1 - (-s) ^ 2) * p.2)) = _
    conv_lhs => rw [← hneg_swap, Measure.map_map (by fun_prop) (by fun_prop)]
    apply congrArg (fun f ↦ μ.map f); funext u
    simp only [Function.comp_apply, neg_sq, hsqrt_s, X]
    ext <;> [rfl; ring]
  set z : ℝ := (x - y) / √(2 * (1 - ρ))
  have hz_mul : 2 * s * z = x - y := by
    dsimp [z]; rw [hsqrt_two]; field_simp [hs_pos.ne']
  have hXY_diff (u : ℝ × ℝ) : X u - Y u = 2 * s * u.2 := by dsimp [X, Y]; ring
  let E : Set (ℝ × ℝ) := (fun u ↦ (X u, Y u)) ⁻¹' (Set.Iic x ×ˢ Set.Iic y)
  let E₁ : Set (ℝ × ℝ) := (fun u ↦ (u.2, Y u)) ⁻¹' (Set.Iic z ×ˢ Set.Iic y)
  let E₂ : Set (ℝ × ℝ) := (fun u ↦ (-u.2, X u)) ⁻¹' (Set.Iio (-z) ×ˢ Set.Iic x)
  have hE₂_meas : MeasurableSet E₂ :=
    (measurableSet_Iio.prod measurableSet_Iic).preimage (by fun_prop)
  have hdisj : Disjoint E₁ E₂ :=
    disjoint_left.2 fun u (hu1 : u.2 ≤ z ∧ _) (hu2 : -u.2 < -z ∧ _) ↦ by linarith
  have hunion : E = E₁ ∪ E₂ := by
    ext u
    simp only [E, E₁, E₂, mem_preimage, mem_prod, mem_Iic, mem_Iio, mem_union]
    have hdiff := hXY_diff u
    rcases le_or_gt u.2 z with huz | huz
    · have hle : 2 * s * u.2 ≤ x - y := by
        nlinarith [mul_le_mul_of_nonneg_left huz (by positivity : (0 : ℝ) ≤ 2 * s)]
      exact ⟨fun ⟨_, hy'⟩ ↦ Or.inl ⟨huz, hy'⟩,
        fun h ↦ h.elim (fun ⟨_, hy'⟩ ↦ ⟨by linarith, hy'⟩) fun ⟨hneg, _⟩ ↦ by linarith⟩
    · have hgt : x - y < 2 * s * u.2 := by
        nlinarith [mul_lt_mul_of_pos_left huz (by positivity : (0 : ℝ) < 2 * s)]
      exact ⟨fun ⟨hx', _⟩ ↦ Or.inr ⟨by linarith, hx'⟩,
        fun h ↦ h.elim (fun ⟨hle, _⟩ ↦ by linarith) fun ⟨_, hx'⟩ ↦ ⟨hx', by linarith⟩⟩
  have hae : (Set.Iio (-z) ×ˢ Set.Iic x : Set (ℝ × ℝ)) =ᵐ[bivariateNormalLaw (-s)]
      Set.Iic (-z) ×ˢ Set.Iic x := by
    have hsub : (Set.Iic (-z) ×ˢ Set.Iic x) \ (Set.Iio (-z) ×ˢ Set.Iic x) ⊆
        {-z} ×ˢ Set.univ := by
      rintro ⟨p, q⟩ ⟨⟨hp, hq⟩, hnot⟩
      simp only [mem_prod, mem_Iio, mem_Iic, not_and] at hnot
      exact ⟨le_antisymm hp (not_lt.1 (fun hp' ↦ hnot hp' hq)), trivial⟩
    exact ((ae_subset.2 (measure_mono_null hsub
      (measure_fst_singleton_bivariateNormalLaw_eq_zero _ _))).antisymm
      (ae_of_all _ fun _ hp ↦ ⟨hp.1.le, hp.2⟩)).symm
  have h1 : μ.real E = bivariateNormalCDF ρ x y := by
    rw [bivariateNormalCDF_def, hlaw_XY,
      map_measureReal_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic)]
  have h2 : μ.real E₁ = bivariateNormalCDF (-s) z y := by
    rw [bivariateNormalCDF_def, hlaw_1,
      map_measureReal_apply (by fun_prop) (measurableSet_Iic.prod measurableSet_Iic)]
  have h3 : μ.real E₂ = bivariateNormalCDF (-s) (-z) x := by
    have hmap2 := map_measureReal_apply (μ := μ) (f := fun u : ℝ × ℝ ↦ (-u.2, X u)) (by fun_prop)
      (s := Set.Iio (-z) ×ˢ Set.Iic x) (measurableSet_Iio.prod measurableSet_Iic)
    rw [bivariateNormalCDF_def, ← measureReal_congr hae, hlaw_2, hmap2]
  rw [← h1, hunion, measureReal_union hdisj hE₂_meas, h2, h3]

/-- Second axis-rotation decomposition: for $|\varrho| < 1$ and all $x, y \in \mathbb{R}$,
$\Phi_\varrho^2(x, y) = \Phi(x) - \Phi_{\hat{\varrho}}^2\bigl(\frac{x + y}{\sqrt{2(1 + \varrho)}},
-y\bigr) - \Phi_{\hat{\varrho}}^2\bigl(-\frac{x + y}{\sqrt{2(1 + \varrho)}}, x\bigr)$ with
$\hat{\varrho} = -\sqrt{(1 + \varrho) / 2}$. -/
theorem bivariateNormalCDF_eq_rotated_hat {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    bivariateNormalCDF ρ x y =
      cdf (gaussianReal 0 1) x -
        bivariateNormalCDF (-√((1 + ρ) / 2)) ((x + y) / √(2 * (1 + ρ))) (-y) -
        bivariateNormalCDF (-√((1 + ρ) / 2)) (-((x + y) / √(2 * (1 + ρ)))) x := by
  have hrefl := bivariateNormalCDF_add_neg_corr_neg_right hρ.le x y
  have hpos := bivariateNormalCDF_eq_rotated_star (ρ := -ρ) (by rwa [abs_neg]) x (-y)
  simp only [sub_neg_eq_add] at hpos
  linarith

/-- Unified rotated-quadrant decomposition of $\Phi_\varrho^2(x, y)$ across all $|\varrho| < 1$ and
$x, y \in \mathbb{R}$:
$\Phi_\varrho^2(x, y) = \frac{1 - \mathrm{sgn}(\varrho)}{2}\,\Phi(x) +
\mathrm{sgn}(\varrho)\,\bigl(\Phi_{\tilde{\varrho}}^2(z, \tilde{y}) +
\Phi_{\tilde{\varrho}}^2(-z, x)\bigr)$. -/
theorem bivariateNormalCDF_eq_rotated {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    bivariateNormalCDF ρ x y =
      (1 - sgn ρ) / 2 * cdf (gaussianReal 0 1) x +
        sgn ρ *
          (bivariateNormalCDF (rotCorr ρ) (rotCoordZ ρ x y) (rotCoordY ρ y) +
            bivariateNormalCDF (rotCorr ρ) (-rotCoordZ ρ x y) x) := by
  rcases le_or_gt 0 ρ with h0 | h0
  · rw [sgn_of_nonneg h0, rotCorr_def, rotCoordZ_def, rotCoordY_def, sgn_of_nonneg h0,
      abs_of_nonneg h0, mul_one, sub_self, zero_div, zero_mul, zero_add, one_mul]
    exact bivariateNormalCDF_eq_rotated_star hρ x y
  · have hsub : 1 - |ρ| = 1 + ρ := by rw [abs_of_neg h0]; ring
    have hy : y * (-1 : ℝ) = -y := by ring
    have hxsub : x - -y = x + y := by ring
    rw [sgn_of_neg h0, rotCorr_def, rotCoordZ_def, rotCoordY_def, sgn_of_neg h0, hsub, hy, hxsub,
      bivariateNormalCDF_eq_rotated_hat hρ x y]
    ring

/-! ### Exact benchmark identities at $\varrho = \pm\sqrt{2} / 2$ -/

private theorem abs_sqrt_two_div_two_lt_one' : |(√2 / 2 : ℝ)| < 1 := by
  rw [abs_of_pos (by positivity)]
  have hpos : (0 : ℝ) < √2 := by positivity
  nlinarith [Real.sq_sqrt zero_le_two]

private theorem abs_neg_sqrt_two_div_two_lt_one' : |(-√2 / 2 : ℝ)| < 1 := by
  rw [show (-√2 / 2 : ℝ) = -(√2 / 2) by ring, abs_neg]
  exact abs_sqrt_two_div_two_lt_one'

/-- For every $h \ne 0$, Owen's two-term reduction at $\varrho = \sqrt{2} / 2$ and $y = 0$ equals
$\Phi(h)\,(1 - \frac{1}{2}\Phi(h))$. -/
theorem owen_reduction_sqrt_two_div_two_zero {h : ℝ} (hh : h ≠ 0) :
    1 / 2 * (cdf (gaussianReal 0 1) h + cdf (gaussianReal 0 1) 0) -
        Real.owensT h (auxSlopeX (√2 / 2) h 0) -
        owensTEReal 0 (auxSlopeYEReal (√2 / 2) h 0) -
        quadrantBeta h 0 =
      cdf (gaussianReal 0 1) h * (1 - 1 / 2 * cdf (gaussianReal 0 1) h) := by
  have hlt := abs_sqrt_two_div_two_lt_one'
  have hmem : (√2 / 2 : ℝ) ∈ Set.Icc (-1) 1 := abs_le.1 hlt.le
  have h00 : ¬(h = 0 ∧ (0 : ℝ) = 0) := fun ⟨h0, _⟩ ↦ hh h0
  have heq := bivariateNormalCDF_eq_owensTEReal hmem h 0
  rw [ite_eq_right h00, auxSlopeXEReal_of_abs_lt_one_of_ne_zero hlt hh 0, owensTEReal_coe,
    bivariateNormalCDF_sqrt_two_div_two_zero] at heq
  exact heq.symm

/-- For every $h \ne 0$, Owen's two-term reduction at $\varrho = -\sqrt{2} / 2$ and $y = 0$ equals
$\frac{1}{2}\,\Phi(h)^2$. -/
theorem owen_reduction_neg_sqrt_two_div_two_zero {h : ℝ} (hh : h ≠ 0) :
    1 / 2 * (cdf (gaussianReal 0 1) h + cdf (gaussianReal 0 1) 0) -
        Real.owensT h (auxSlopeX (-√2 / 2) h 0) -
        owensTEReal 0 (auxSlopeYEReal (-√2 / 2) h 0) -
        quadrantBeta h 0 =
      1 / 2 * cdf (gaussianReal 0 1) h ^ 2 := by
  have hlt := abs_neg_sqrt_two_div_two_lt_one'
  have hmem : (-√2 / 2 : ℝ) ∈ Set.Icc (-1) 1 := abs_le.1 hlt.le
  have h00 : ¬(h = 0 ∧ (0 : ℝ) = 0) := fun ⟨h0, _⟩ ↦ hh h0
  have heq := bivariateNormalCDF_eq_owensTEReal hmem h 0
  rw [ite_eq_right h00, auxSlopeXEReal_of_abs_lt_one_of_ne_zero hlt hh 0, owensTEReal_coe,
    bivariateNormalCDF_neg_sqrt_two_div_two_zero] at heq
  exact heq.symm

/-- Exact benchmark identity for $A = \Phi_{\sqrt{2}/2}^2(21 / 10, 0)$ equating the Owen reduction
formula to $\Phi(21 / 10)\,(1 - \frac{1}{2}\Phi(21 / 10))$. -/
theorem owen_reduction_benchmark_pos :
    1 / 2 * (cdf (gaussianReal 0 1) (21 / 10) + cdf (gaussianReal 0 1) 0) -
        Real.owensT (21 / 10) (auxSlopeX (√2 / 2) (21 / 10) 0) -
        owensTEReal 0 (auxSlopeYEReal (√2 / 2) (21 / 10) 0) -
        quadrantBeta (21 / 10) 0 =
      cdf (gaussianReal 0 1) (21 / 10) * (1 - 1 / 2 * cdf (gaussianReal 0 1) (21 / 10)) :=
  owen_reduction_sqrt_two_div_two_zero (by norm_num)

/-- Exact benchmark identity for $B = \Phi_{-\sqrt{2}/2}^2(21 / 10, 0)$ equating the Owen reduction
formula to $\frac{1}{2}\,\Phi(21 / 10)^2$. -/
theorem owen_reduction_benchmark_neg :
    1 / 2 * (cdf (gaussianReal 0 1) (21 / 10) + cdf (gaussianReal 0 1) 0) -
        Real.owensT (21 / 10) (auxSlopeX (-√2 / 2) (21 / 10) 0) -
        owensTEReal 0 (auxSlopeYEReal (-√2 / 2) (21 / 10) 0) -
        quadrantBeta (21 / 10) 0 =
      1 / 2 * cdf (gaussianReal 0 1) (21 / 10) ^ 2 :=
  owen_reduction_neg_sqrt_two_div_two_zero (by norm_num)

/-- Benchmark value $A = \Phi_{\sqrt{2}/2}^2(21 / 10, 0) =
\Phi(21 / 10)\,(1 - \frac{1}{2}\Phi(21 / 10))$. -/
theorem bivariateNormalCDF_benchmark_pos :
    bivariateNormalCDF (√2 / 2) (21 / 10) 0 =
      cdf (gaussianReal 0 1) (21 / 10) * (1 - 1 / 2 * cdf (gaussianReal 0 1) (21 / 10)) :=
  bivariateNormalCDF_sqrt_two_div_two_zero (21 / 10)

/-- Benchmark value $B = \Phi_{-\sqrt{2}/2}^2(21 / 10, 0) = \frac{1}{2}\,\Phi(21 / 10)^2$. -/
theorem bivariateNormalCDF_benchmark_neg :
    bivariateNormalCDF (-√2 / 2) (21 / 10) 0 =
      1 / 2 * cdf (gaussianReal 0 1) (21 / 10) ^ 2 :=
  bivariateNormalCDF_neg_sqrt_two_div_two_zero (21 / 10)

end Papers.arxiv_2312_00011
