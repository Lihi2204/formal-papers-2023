module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyu Tang, "A Simple Observation on
   Heisenberg-Like Uncertainty Principles", arXiv:2304.13450, https://arxiv.org/abs/2304.13450,
   DOI: https://doi.org/10.1007/s10958-022-06221-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13450.Basic

/-!
# Chirp-Gaussian Test Functions and Explicit Ray Inclusions

This module constructs the complex chirp-Gaussian family
$f_a(x) = \mathrm{e}^{-\pi(a^2 - 1)x^2}\,\mathrm{e}^{-2\pi\mathrm{i} a x^2}$ for $a > 1$ in
$\mathscr{S}(\mathbb{R}, \mathbb{C})$, computes its Fourier transform and exact $L^q$ norms
for $0 < q$, evaluates the uncertainty ratios $F_{q,p}(f_a)$ and $F_q(f_a)$, and deduces the
chirp-Gaussian ray inclusions in the images of $F_{q,p}$ and $F_q$.

## Main declarations

* `Papers.arxiv_2304_13450.chirpGaussian`: the Schwartz chirp-Gaussian $f_a$ for $1 < a$.
* `Papers.arxiv_2304_13450.chirpGaussian_apply`: pointwise evaluation of `chirpGaussian ha`.
* `Papers.arxiv_2304_13450.chirpGaussian_ne_zero`: `chirpGaussian ha` is nonzero in
  $\mathscr{S}(\mathbb{R}, \mathbb{C})$.
* `Papers.arxiv_2304_13450.fourier_chirpGaussian_apply`: the Fourier transform of
  `chirpGaussian ha`.
* `Papers.arxiv_2304_13450.fourier_chirpGaussian_erratum_counterexample`: witness at
  $a = 2, \xi = 1$ distinguishing the Fourier transform from the printed negative-phase formula.
* `Papers.arxiv_2304_13450.norm_toLp_chirpGaussian`: exact $L^q$ norm $\|f_a\|_q$ for $0 < q$.
* `Papers.arxiv_2304_13450.norm_toLp_fourier_chirpGaussian`: exact $L^q$ norm $\|\hat{f}_a\|_q$
  for $0 < q$.
* `Papers.arxiv_2304_13450.heisenbergLpRatio_chirpGaussian`: exact value of $F_{q,p}(f_a)$ for
  $0 < q, p$.
* `Papers.arxiv_2304_13450.heisenbergRatio_chirpGaussian`: exact value of $F_q(f_a)$ for
  $0 < q$.
* `Papers.arxiv_2304_13450.Ioi_subset_image_heisenbergLpRatio_chirp`: ray inclusion
  $((1/q)^{1/q} / (1/p)^{1/p}, \infty) \subseteq \mathrm{Im}(F_{q,p})$ for $0 < q < p$.
* `Papers.arxiv_2304_13450.Ioi_subset_image_heisenbergRatio_of_one_lt_lt_two`: ray inclusion
  $(\sqrt{2}\,(1/q)^{1/q}, \infty) \subseteq \mathrm{Im}(F_q)$ for $1 < q < 2$.
* `Papers.arxiv_2304_13450.Ioo_subset_image_heisenbergRatio_of_two_lt`: interval inclusion
  $(0, \sqrt{2}\,(1/q)^{1/q}) \subseteq \mathrm{Im}(F_q)$ for $2 < q$.

## Source correspondence

Formalizes the chirp-Gaussian calculations of Yiyu Tang,
*A solution to a question by A.Wigderson and Y.Wigderson* (`arXiv:2304.13450v1`):
* Section 2 (lines 114–136) and Proposition 2.3:
  `Papers.arxiv_2304_13450.chirpGaussian`, `Papers.arxiv_2304_13450.chirpGaussian_apply`,
  `Papers.arxiv_2304_13450.chirpGaussian_ne_zero`,
  `Papers.arxiv_2304_13450.fourier_chirpGaussian_apply`,
  `Papers.arxiv_2304_13450.norm_toLp_chirpGaussian`,
  `Papers.arxiv_2304_13450.norm_toLp_fourier_chirpGaussian`,
  `Papers.arxiv_2304_13450.heisenbergRatio_chirpGaussian`,
  `Papers.arxiv_2304_13450.Ioi_subset_image_heisenbergRatio_of_one_lt_lt_two`,
  `Papers.arxiv_2304_13450.Ioo_subset_image_heisenbergRatio_of_two_lt`.
* Section 5 (lines 200–217): `Papers.arxiv_2304_13450.heisenbergLpRatio_chirpGaussian`,
  `Papers.arxiv_2304_13450.Ioi_subset_image_heisenbergLpRatio_chirp`.
* Section 2 line 120 phase-sign discrepancy check:
  `Papers.arxiv_2304_13450.fourier_chirpGaussian_erratum_counterexample`.
-/

public section

namespace Papers.arxiv_2304_13450

open MeasureTheory SchwartzMap
open scoped ENNReal FourierTransform SchwartzMap

private lemma chirpParam_re_pos {a : ℝ} (ha : 1 < a) :
    0 < ((Real.pi : ℂ) * ((a : ℂ) + Complex.I) ^ 2).re := by
  have hre : ((Real.pi : ℂ) * ((a : ℂ) + Complex.I) ^ 2).re = Real.pi * (a ^ 2 - 1) := by
    simp [sq]
  rw [hre]
  exact mul_pos Real.pi_pos (by nlinarith)

/-- For `1 < a`, the complex chirp-Gaussian Schwartz function
`x ↦ exp (-π (a² - 1) x²) * exp (-2πi a x²) = exp (-π (a + i)² x²)`. -/
noncomputable def chirpGaussian {a : ℝ} (ha : 1 < a) : 𝓢(ℝ, ℂ) :=
  gaussian (chirpParam_re_pos ha)

/-- Pointwise value of `chirpGaussian ha` at `x : ℝ`. -/
@[simp]
theorem chirpGaussian_apply {a : ℝ} (ha : 1 < a) (x : ℝ) :
    chirpGaussian ha x =
      Complex.exp (-(Real.pi : ℂ) * (a ^ 2 - 1) * (x : ℂ) ^ 2) *
        Complex.exp (-2 * Real.pi * Complex.I * a * (x : ℂ) ^ 2) := by
  rw [chirpGaussian, gaussian_apply, ← Complex.exp_add]
  congr 1
  rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- For `1 < a`, `chirpGaussian ha` is nonzero in `𝓢(ℝ, ℂ)`. -/
theorem chirpGaussian_ne_zero {a : ℝ} (ha : 1 < a) : chirpGaussian ha ≠ 0 := by
  intro h
  have h0 : chirpGaussian ha 0 = 0 := congrArg (fun f : 𝓢(ℝ, ℂ) ↦ f 0) h
  simp at h0

/-- The Fourier transform of `chirpGaussian ha` at frequency `ξ : ℝ`. -/
theorem fourier_chirpGaussian_apply {a : ℝ} (ha : 1 < a) (ξ : ℝ) :
    𝓕 (chirpGaussian ha) ξ =
      (1 / ((a : ℂ) + Complex.I)) *
        Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2 * (a ^ 2 - 1) / (a ^ 2 + 1) ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) ^ 2 * a / (a ^ 2 + 1) ^ 2) := by
  have hb_re : 0 < (((a : ℂ) + Complex.I) ^ 2).re := by
    have hre : (((a : ℂ) + Complex.I) ^ 2).re = a ^ 2 - 1 := by
      simp [sq]
    rw [hre]
    nlinarith
  have haI_re : 0 < ((a : ℂ) + Complex.I).re := by
    simpa using lt_trans zero_lt_one ha
  have haI_ne : (a : ℂ) + Complex.I ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have ha2_ne : (a : ℂ) ^ 2 + 1 ≠ 0 := by
    have hpos : (0 : ℝ) < a ^ 2 + 1 := by positivity
    have hz : (a : ℂ) ^ 2 + 1 = ((a ^ 2 + 1 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hz, Complex.ofReal_ne_zero]
    exact hpos.ne'
  have hcoe : (⇑(chirpGaussian ha) : ℝ → ℂ) =
      fun x : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * ((a : ℂ) + Complex.I) ^ 2 * (x : ℂ) ^ 2) := by
    ext x
    rw [chirpGaussian, gaussian_apply, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs,
      Complex.ofReal_pow]
    congr 1
    ring
  rw [fourier_coe, hcoe, fourier_gaussian_pi hb_re]
  dsimp only
  have hsqrt : (((a : ℂ) + Complex.I) ^ 2) ^ (1 / 2 : ℂ) = (a : ℂ) + Complex.I := by
    simpa only [one_div] using Complex.sq_cpow_two_inv haI_re
  rw [hsqrt, mul_assoc]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  rw [div_mul_eq_mul_div, ← add_div,
    div_eq_div_iff (pow_ne_zero 2 haI_ne) (pow_ne_zero 2 ha2_ne)]
  ring_nf
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  simp only [Complex.I_sq, hI3]
  ring

/-- Witness at `a = 2`, `ξ = 1` showing that the Fourier transform of `chirpGaussian` differs
from the formula with a negative phase sign. -/
theorem fourier_chirpGaussian_erratum_counterexample :
    𝓕 (chirpGaussian (by norm_num : (1 : ℝ) < 2)) (1 : ℝ) ≠
      (1 / ((2 : ℂ) + Complex.I)) *
        Complex.exp (-(Real.pi : ℂ) * (1 : ℂ) ^ 2 * ((2 : ℂ) ^ 2 - 1) / ((2 : ℂ) ^ 2 + 1) ^ 2) *
        Complex.exp (-2 * Real.pi * Complex.I * (1 : ℂ) ^ 2 * 2 / ((2 : ℂ) ^ 2 + 1) ^ 2) := by
  rw [fourier_chirpGaussian_apply]
  intro h
  push_cast at h
  have hpre : (1 / ((2 : ℂ) + Complex.I)) *
      Complex.exp (-(Real.pi : ℂ) * (1 : ℂ) ^ 2 * ((2 : ℂ) ^ 2 - 1) / ((2 : ℂ) ^ 2 + 1) ^ 2) ≠
      0 := by
    refine mul_ne_zero (one_div_ne_zero ?_) (Complex.exp_ne_zero _)
    intro h0
    have hre := congrArg Complex.re h0
    norm_num at hre
  have hexp := mul_left_cancel₀ hpre h
  have hL : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) ^ 2 * 2 / ((2 : ℂ) ^ 2 + 1) ^ 2 =
      ((4 * Real.pi / 25 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hR : -2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) ^ 2 * 2 / ((2 : ℂ) ^ 2 + 1) ^ 2 =
      ((-(4 * Real.pi / 25) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hL, hR] at hexp
  have him := congrArg Complex.im hexp
  rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him
  have hsin : 0 < Real.sin (4 * Real.pi / 25) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  linarith

/-- Exact `L^q` norm of `chirpGaussian ha` for `0 < q`. -/
theorem norm_toLp_chirpGaussian {a q : ℝ} (ha : 1 < a) (hq : 0 < q) :
    ‖(chirpGaussian ha).toLp (ENNReal.ofReal q) volume‖ =
      (1 / Real.sqrt (q * (a ^ 2 - 1))) ^ (1 / q) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have ha2 : 0 < a ^ 2 - 1 := by nlinarith
  have hfun : (fun x : ℝ ↦ ‖chirpGaussian ha x‖ ^ q) =
      fun x : ℝ ↦ Real.exp (-(Real.pi * (q * (a ^ 2 - 1))) * x ^ 2) := by
    ext x
    rw [chirpGaussian_apply, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-(Real.pi : ℂ) * (a ^ 2 - 1) * (x : ℂ) ^ 2).re =
        -(Real.pi * (a ^ 2 - 1)) * x ^ 2 := by
      simp [← Complex.ofReal_pow]
    have hre2 : (-2 * (Real.pi : ℂ) * Complex.I * a * (x : ℂ) ^ 2).re = 0 := by
      have hz : -2 * (Real.pi : ℂ) * Complex.I * a * (x : ℂ) ^ 2 =
          ((-2 * Real.pi * a * x ^ 2 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hz, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [hre1, hre2, Real.exp_zero, mul_one, ← Real.exp_mul]
    congr 1
    ring
  have harg : Real.pi / (Real.pi * (q * (a ^ 2 - 1))) = 1 / (q * (a ^ 2 - 1)) := by
    field_simp [Real.pi_ne_zero, hq.ne', ha2.ne']
  rw [norm_toLp' hq0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le, hfun,
    integral_gaussian, ← one_div q]
  congr 1
  rw [harg, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Exact `L^q` norm of `𝓕 (chirpGaussian ha)` for `0 < q`. -/
theorem norm_toLp_fourier_chirpGaussian {a q : ℝ} (ha : 1 < a) (hq : 0 < q) :
    ‖(𝓕 (chirpGaussian ha)).toLp (ENNReal.ofReal q) volume‖ =
      (a ^ 2 + 1) ^ (-(1 / 2 : ℝ)) *
        ((a ^ 2 + 1) / Real.sqrt (q * (a ^ 2 - 1))) ^ (1 / q) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have ha2 : 0 < a ^ 2 - 1 := by nlinarith
  have ha1 : 0 < a ^ 2 + 1 := by positivity
  have hnorm_aI : ‖(a : ℂ) + Complex.I‖ = Real.sqrt (a ^ 2 + 1) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [sq]
  have hfun : (fun ξ : ℝ ↦ ‖𝓕 (chirpGaussian ha) ξ‖ ^ q) =
      fun ξ : ℝ ↦
        (Real.sqrt (a ^ 2 + 1))⁻¹ ^ q *
          Real.exp (-(Real.pi * (q * (a ^ 2 - 1) / (a ^ 2 + 1) ^ 2)) * ξ ^ 2) := by
    ext ξ
    rw [fourier_chirpGaussian_apply, norm_mul, norm_mul, norm_div, norm_one, hnorm_aI, one_div,
      Complex.norm_exp, Complex.norm_exp]
    have hre1 :
        (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2 * (a ^ 2 - 1) / (a ^ 2 + 1) ^ 2).re =
          -(Real.pi * (a ^ 2 - 1) / (a ^ 2 + 1) ^ 2) * ξ ^ 2 := by
      have hz : -(Real.pi : ℂ) * (ξ : ℂ) ^ 2 * (a ^ 2 - 1) / (a ^ 2 + 1) ^ 2 =
          ((-(Real.pi * (a ^ 2 - 1) / (a ^ 2 + 1) ^ 2) * ξ ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hz, Complex.ofReal_re]
    have hre2 :
        (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) ^ 2 * a / (a ^ 2 + 1) ^ 2).re = 0 := by
      have hz : 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) ^ 2 * a / (a ^ 2 + 1) ^ 2 =
          (((2 * Real.pi * ξ ^ 2 * a / (a ^ 2 + 1) ^ 2 : ℝ)) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hz, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [hre1, hre2, Real.exp_zero, mul_one,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  rw [norm_toLp' hq0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le, hfun,
    integral_const_mul, integral_gaussian,
    Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
    ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hq.ne', Real.rpow_one, ← one_div q]
  have hpref : (Real.sqrt (a ^ 2 + 1))⁻¹ = (a ^ 2 + 1) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha1.le]
  have hrad : Real.sqrt (Real.pi / (Real.pi * (q * (a ^ 2 - 1) / (a ^ 2 + 1) ^ 2))) =
      (a ^ 2 + 1) / Real.sqrt (q * (a ^ 2 - 1)) := by
    have harg : Real.pi / (Real.pi * (q * (a ^ 2 - 1) / (a ^ 2 + 1) ^ 2)) =
        (a ^ 2 + 1) ^ 2 / (q * (a ^ 2 - 1)) := by
      field_simp [Real.pi_ne_zero, hq.ne', ha2.ne', ha1.ne']
    rw [harg, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq ha1.le]
  rw [hpref, hrad]

private lemma mul_norm_toLp_chirpGaussian {a q : ℝ} (ha : 1 < a) (hq : 0 < q) :
    ‖(chirpGaussian ha).toLp (ENNReal.ofReal q) volume‖ *
        ‖(𝓕 (chirpGaussian ha)).toLp (ENNReal.ofReal q) volume‖ =
      (a ^ 2 + 1) ^ (-(1 / 2 : ℝ)) * (1 / q) ^ (1 / q) *
        ((a ^ 2 + 1) / (a ^ 2 - 1)) ^ (1 / q) := by
  have ha2 : 0 < a ^ 2 - 1 := by nlinarith
  have ha1 : 0 < a ^ 2 + 1 := by positivity
  rw [norm_toLp_chirpGaussian ha hq, norm_toLp_fourier_chirpGaussian ha hq]
  have hprod :
      (1 / Real.sqrt (q * (a ^ 2 - 1))) ^ (1 / q) *
          ((a ^ 2 + 1) / Real.sqrt (q * (a ^ 2 - 1))) ^ (1 / q) =
        (1 / q) ^ (1 / q) * ((a ^ 2 + 1) / (a ^ 2 - 1)) ^ (1 / q) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    have hsq : Real.sqrt (q * (a ^ 2 - 1)) * Real.sqrt (q * (a ^ 2 - 1)) = q * (a ^ 2 - 1) :=
      Real.mul_self_sqrt (mul_pos hq ha2).le
    calc
      (1 / Real.sqrt (q * (a ^ 2 - 1))) * ((a ^ 2 + 1) / Real.sqrt (q * (a ^ 2 - 1))) =
          (a ^ 2 + 1) / (Real.sqrt (q * (a ^ 2 - 1)) * Real.sqrt (q * (a ^ 2 - 1))) := by
        ring
      _ = (a ^ 2 + 1) / (q * (a ^ 2 - 1)) := by rw [hsq]
      _ = (1 / q) * ((a ^ 2 + 1) / (a ^ 2 - 1)) := by field_simp [hq.ne', ha2.ne']
  calc
    (1 / Real.sqrt (q * (a ^ 2 - 1))) ^ (1 / q) *
        ((a ^ 2 + 1) ^ (-(1 / 2 : ℝ)) *
          ((a ^ 2 + 1) / Real.sqrt (q * (a ^ 2 - 1))) ^ (1 / q)) =
        (a ^ 2 + 1) ^ (-(1 / 2 : ℝ)) *
          ((1 / Real.sqrt (q * (a ^ 2 - 1))) ^ (1 / q) *
            ((a ^ 2 + 1) / Real.sqrt (q * (a ^ 2 - 1))) ^ (1 / q)) := by
      ring
    _ = (a ^ 2 + 1) ^ (-(1 / 2 : ℝ)) * (1 / q) ^ (1 / q) *
        ((a ^ 2 + 1) / (a ^ 2 - 1)) ^ (1 / q) := by
      rw [hprod]
      ring

/-- Exact `L^q`-to-`L^p` Heisenberg uncertainty ratio of `chirpGaussian ha` for `0 < q, p`. -/
theorem heisenbergLpRatio_chirpGaussian {a q p : ℝ} (ha : 1 < a) (hq : 0 < q) (hp : 0 < p) :
    heisenbergLpRatio (chirpGaussian ha) (ENNReal.ofReal q) (ENNReal.ofReal p) =
      ((1 / q) ^ (1 / q) / (1 / p) ^ (1 / p)) *
        ((a ^ 2 + 1) / (a ^ 2 - 1)) ^ (1 / q - 1 / p) := by
  have ha2 : 0 < a ^ 2 - 1 := by nlinarith
  have ha1 : 0 < a ^ 2 + 1 := by positivity
  have hbase_pos : 0 < (a ^ 2 + 1) / (a ^ 2 - 1) := div_pos ha1 ha2
  have hpre_ne : (a ^ 2 + 1) ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos ha1 _).ne'
  have hpow :
      ((a ^ 2 + 1) / (a ^ 2 - 1)) ^ (1 / q) / ((a ^ 2 + 1) / (a ^ 2 - 1)) ^ (1 / p) =
        ((a ^ 2 + 1) / (a ^ 2 - 1)) ^ (1 / q - 1 / p) :=
    (Real.rpow_sub hbase_pos (1 / q) (1 / p)).symm
  rw [heisenbergLpRatio_def, mul_norm_toLp_chirpGaussian ha hq, mul_norm_toLp_chirpGaussian ha hp]
  calc
    ((a ^ 2 + 1) ^ (-(1 / 2 : ℝ)) * (1 / q) ^ (1 / q) *
        ((a ^ 2 + 1) / (a ^ 2 - 1)) ^ (1 / q)) /
      ((a ^ 2 + 1) ^ (-(1 / 2 : ℝ)) * (1 / p) ^ (1 / p) *
        ((a ^ 2 + 1) / (a ^ 2 - 1)) ^ (1 / p))
        = ((1 / q) ^ (1 / q) / (1 / p) ^ (1 / p)) *
            (((a ^ 2 + 1) / (a ^ 2 - 1)) ^ (1 / q) /
              ((a ^ 2 + 1) / (a ^ 2 - 1)) ^ (1 / p)) := by
          field_simp [hpre_ne]
    _ = ((1 / q) ^ (1 / q) / (1 / p) ^ (1 / p)) *
          ((a ^ 2 + 1) / (a ^ 2 - 1)) ^ (1 / q - 1 / p) := by
          rw [hpow]

private lemma inv_half_rpow_half : ((1 / 2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ = Real.sqrt 2 := by
  rw [Real.sqrt_eq_rpow, one_div (2 : ℝ), Real.inv_rpow zero_le_two, inv_inv]

/-- Exact `L^q`-to-`L^2` Heisenberg uncertainty ratio of `chirpGaussian ha` for `0 < q`. -/
theorem heisenbergRatio_chirpGaussian {a q : ℝ} (ha : 1 < a) (hq : 0 < q) :
    heisenbergRatio (chirpGaussian ha) (ENNReal.ofReal q) =
      Real.sqrt 2 * (1 / q) ^ (1 / q) *
        ((a ^ 2 + 1) / (a ^ 2 - 1)) ^ (1 / q - 1 / 2) := by
  rw [heisenbergRatio_def, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    heisenbergLpRatio_chirpGaussian ha hq two_pos, div_eq_mul_inv, inv_half_rpow_half]
  ring

private lemma exists_chirpParam_ratio {u : ℝ} (hu : 1 < u) :
    ∃ a : ℝ, 1 < a ∧ (a ^ 2 + 1) / (a ^ 2 - 1) = u := by
  have hu1 : 0 < u - 1 := sub_pos.mpr hu
  have hrad : 1 < (u + 1) / (u - 1) := by
    rw [one_lt_div hu1]
    linarith
  let a : ℝ := Real.sqrt ((u + 1) / (u - 1))
  have ha : 1 < a := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hrad
  refine ⟨a, ha, ?_⟩
  have ha_sq : a ^ 2 = (u + 1) / (u - 1) := Real.sq_sqrt (by positivity)
  rw [ha_sq]
  field_simp [hu1.ne']
  ring

/-- For `0 < q < p`, the chirp-Gaussian family fills the ray
`((1/q)^(1/q) / (1/p)^(1/p), ∞)` in the image of
`heisenbergLpRatio · (ENNReal.ofReal q) (ENNReal.ofReal p)`. -/
theorem Ioi_subset_image_heisenbergLpRatio_chirp {q p : ℝ} (hq : 0 < q) (hqp : q < p) :
    Set.Ioi ((1 / q) ^ (1 / q) / (1 / p) ^ (1 / p)) ⊆
      (fun f : 𝓢(ℝ, ℂ) ↦ heisenbergLpRatio f (ENNReal.ofReal q) (ENNReal.ofReal p)) ''
        ({0} : Set 𝓢(ℝ, ℂ))ᶜ := by
  intro y hy
  have hp : 0 < p := lt_trans hq hqp
  set C : ℝ := (1 / q) ^ (1 / q) / (1 / p) ^ (1 / p)
  have hC : 0 < C := div_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hq) _)
    (Real.rpow_pos_of_pos (one_div_pos.mpr hp) _)
  have hα : 0 < 1 / q - 1 / p := sub_pos.mpr (one_div_lt_one_div_of_lt hq hqp)
  have hr : 1 < y / C := (one_lt_div hC).mpr hy
  set u : ℝ := (y / C) ^ (1 / (1 / q - 1 / p))
  have hu : 1 < u := Real.one_lt_rpow hr (one_div_pos.mpr hα)
  obtain ⟨a, ha, ha_eq⟩ := exists_chirpParam_ratio hu
  refine ⟨chirpGaussian ha, chirpGaussian_ne_zero ha, ?_⟩
  dsimp only
  rw [heisenbergLpRatio_chirpGaussian ha hq hp, ha_eq]
  have hu_pow : u ^ (1 / q - 1 / p) = y / C := by
    dsimp only [u]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
  rw [hu_pow, mul_div_cancel₀ _ hC.ne']

/-- For `1 < q < 2`, the chirp-Gaussian family fills the ray `(√2 * (1/q)^(1/q), ∞)` in the
image of `heisenbergRatio · (ENNReal.ofReal q)`. -/
theorem Ioi_subset_image_heisenbergRatio_of_one_lt_lt_two {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    Set.Ioi (Real.sqrt 2 * (1 / q) ^ (1 / q)) ⊆
      (fun f : 𝓢(ℝ, ℂ) ↦ heisenbergRatio f (ENNReal.ofReal q)) '' ({0} : Set 𝓢(ℝ, ℂ))ᶜ := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  have hC : Real.sqrt 2 * (1 / q) ^ (1 / q) = (1 / q) ^ (1 / q) / (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← inv_half_rpow_half]
    ring
  intro y hy
  rw [hC] at hy
  obtain ⟨f, hf, hfy⟩ := Ioi_subset_image_heisenbergLpRatio_chirp hq0 hq2 hy
  refine ⟨f, hf, ?_⟩
  simpa only [heisenbergRatio_def, ENNReal.ofReal_ofNat] using hfy

/-- For `2 < q`, the chirp-Gaussian family fills the open interval `(0, √2 * (1/q)^(1/q))` in
the image of `heisenbergRatio · (ENNReal.ofReal q)`. -/
theorem Ioo_subset_image_heisenbergRatio_of_two_lt {q : ℝ} (hq : 2 < q) :
    Set.Ioo 0 (Real.sqrt 2 * (1 / q) ^ (1 / q)) ⊆
      (fun f : 𝓢(ℝ, ℂ) ↦ heisenbergRatio f (ENNReal.ofReal q)) '' ({0} : Set 𝓢(ℝ, ℂ))ᶜ := by
  rintro y ⟨hy0, hyC⟩
  have hq0 : 0 < q := lt_trans two_pos hq
  set C : ℝ := Real.sqrt 2 * (1 / q) ^ (1 / q)
  have hC : 0 < C := mul_pos (Real.sqrt_pos.mpr two_pos)
    (Real.rpow_pos_of_pos (one_div_pos.mpr hq0) _)
  have hβ : 0 < 1 / 2 - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt two_pos hq)
  have hr : 1 < C / y := (one_lt_div hy0).mpr hyC
  set u : ℝ := (C / y) ^ (1 / (1 / 2 - 1 / q))
  have hu : 1 < u := Real.one_lt_rpow hr (one_div_pos.mpr hβ)
  obtain ⟨a, ha, ha_eq⟩ := exists_chirpParam_ratio hu
  refine ⟨chirpGaussian ha, chirpGaussian_ne_zero ha, ?_⟩
  dsimp only
  rw [heisenbergRatio_chirpGaussian ha hq0, ha_eq]
  have hu_pow : u ^ (1 / q - 1 / 2) = y / C := by
    have hneg : 1 / q - 1 / 2 = -(1 / 2 - 1 / q) := by ring
    rw [hneg, Real.rpow_neg (by positivity)]
    dsimp only [u]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one, inv_div]
  rw [show Real.sqrt 2 * (1 / q) ^ (1 / q) = C from rfl, hu_pow, mul_div_cancel₀ _ hC.ne']

end Papers.arxiv_2304_13450
