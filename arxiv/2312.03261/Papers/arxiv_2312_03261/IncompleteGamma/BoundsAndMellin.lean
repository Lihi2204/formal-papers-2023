module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, "Series expansions for
   the Riemann zeta function", arXiv:2312.03261v1, https://arxiv.org/abs/2312.03261. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03261.IncompleteGamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed-Right-Half-Plane Bounds and Mellin Transforms of Complex Incomplete Gamma

This module proves horizontal-ray integral representations, uniform closed-right-half-plane
bounds (including on the imaginary boundary rays $u = \ln R \pm \frac{\pi i}{2}$), the
Gradshteyn--Ryzhik 6.455.1 Mellin transform of $x^{-\nu}\Gamma(\nu, x)$, the repaired
Oberhettinger 5.26 Mellin transform of $e^x\Gamma(\nu, x)$ on the sharp strip
$\max(0, -\mathrm{Re}\,\nu) < \mathrm{Re}\,z < 1 - \mathrm{Re}\,\nu$, and a divergence
counterexample refuting the unguarded strip $0 < \mathrm{Re}\,z < 1 - \mathrm{Re}\,\nu$ at
$\nu = -1, z = 1/2$.

## Main declarations

* `Papers.«arxiv-2312.03261».upperIncompleteGammaLog_eq_ray_integral`,
  `Papers.«arxiv-2312.03261».upperIncompleteGammaLog_eq_ibp_ray`: horizontal-ray representation
  on $|\mathrm{Im}\,u| < \pi / 2$ and integrated-by-parts ray identity on
  $|\mathrm{Im}\,u| \le \pi / 2$ for $\mathrm{Re}(s) < 1$.
* `Papers.«arxiv-2312.03261».exists_norm_upperIncompleteGammaLog_rightHalfPlane_le`,
  `Papers.«arxiv-2312.03261».exists_norm_upperIncompleteGamma_rightHalfPlane_le`: uniform
  closed-right-half-plane bounds for $\Gamma(s, e^u)$ and $\Gamma(s, x)$.
* `Papers.«arxiv-2312.03261».hasMellin_cpow_neg_mul_upperIncompleteGamma`,
  `Papers.«arxiv-2312.03261».mellin_cpow_neg_mul_upperIncompleteGamma`: Gradshteyn--Ryzhik 6.455.1
  Mellin transform $\int_0^\infty x^{-\nu}\Gamma(\nu, x) x^{z-1}\,dx = \Gamma(z)/(z - \nu)$ for
  $\mathrm{Re}(z) > 0, \mathrm{Re}(z - \nu) > 0$.
* `Papers.«arxiv-2312.03261».hasMellin_exp_mul_upperIncompleteGamma`,
  `Papers.«arxiv-2312.03261».mellin_exp_mul_upperIncompleteGamma`: repaired Oberhettinger 5.26
  Mellin transform $\int_0^\infty e^x\Gamma(\nu, x) x^{z-1}\,dx =
  \pi\Gamma(z)/(\Gamma(1-\nu)\sin(\pi(\nu+z)))$ for
  $\max(0, -\mathrm{Re}\,\nu) < \mathrm{Re}\,z < 1 - \mathrm{Re}\,\nu$.
* `Papers.«arxiv-2312.03261».not_mellinConvergent_exp_mul_upperIncompleteGamma_neg_one_half`:
  divergence counterexample at $\nu = -1, z = 1/2$.

## Source correspondence

* Equation (3), Proposition 1, Example 1, and Example 3 of `arXiv:2312.03261v1`:
  imaginary-boundary estimates, Mellin transform identity (9) for $x^{-\nu}\Gamma(\nu, x)$, and
  Mellin transform identity for $e^x \Gamma(\nu, x)$.

## Formalization notes

* In Example 3 (`main.tex`, line 469 of `arXiv:2312.03261v1`), the cited Mellin transform condition
  $0 < \mathrm{Re}(z) < 1 - \mathrm{Re}(\nu)$ omits the origin-integrability requirement
  $\mathrm{Re}(z + \nu) > 0$ when $\mathrm{Re}(\nu) < 0$. The sharp convergence strip is
  $\max(0, -\mathrm{Re}(\nu)) < \mathrm{Re}(z) < 1 - \mathrm{Re}(\nu)$, witnessed by
  `not_mellinConvergent_exp_mul_upperIncompleteGamma_neg_one_half` at $\nu = -1, z = 1/2$.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Set
open scoped Nat Topology Interval

namespace Papers.arxiv_2312_03261

/-! ### 1. Horizontal-Ray Representation and Closed-Right-Half-Plane Bounds -/

private lemma integrableOn_exp_neg_Ioi_zero :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi (0 : ℝ)) := by
  simpa using Real.GammaIntegral_convergent zero_lt_one

private lemma integral_exp_neg_Ioi_zero :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) = 1 := by
  have h := Real.Gamma_eq_integral zero_lt_one
  rw [Real.Gamma_one] at h
  simpa using h.symm

private lemma integrableOn_rpow_mul_exp_neg_Ioi_zero {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t)) (Set.Ioi (0 : ℝ)) := by
  refine (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos ha zero_lt_one le_rfl).congr_fun
    (fun t _ ↦ by simp) measurableSet_Ioi

private lemma re_exp_nonneg_of_abs_im_le {u : ℂ} (hu : |u.im| ≤ Real.pi / 2) :
    0 ≤ (Complex.exp u).re := by
  rw [Complex.exp_re]
  exact mul_nonneg (Real.exp_pos _).le
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hu).1], (abs_le.mp hu).2⟩)

private lemma re_exp_pos_of_abs_im_lt {u : ℂ} (hu : |u.im| < Real.pi / 2) :
    0 < (Complex.exp u).re := by
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hu).1], (abs_lt.mp hu).2⟩)

private lemma norm_le_norm_add_ofReal_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖z‖ ≤ ‖z + (t : ℂ)‖ := by
  have hsq : ‖z‖ ^ 2 ≤ ‖z + (t : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    nlinarith
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by nlinarith [norm_nonneg z])

private lemma norm_cpow_shift_le {z w : ℂ} (hz_ne : z ≠ 0) (hz_re : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖(z + (t : ℂ)) ^ w‖ ≤
      Real.exp (Real.pi * |w.im|) * ‖z + (t : ℂ)‖ ^ w.re := by
  have hzt_ne : z + (t : ℂ) ≠ 0 := by
    intro h
    have hnorm : ‖z‖ ≤ ‖z + (t : ℂ)‖ := norm_le_norm_add_ofReal_of_re_nonneg hz_re ht
    rw [h, norm_zero] at hnorm
    exact hz_ne (norm_le_zero_iff.mp hnorm)
  rw [Complex.norm_cpow_of_ne_zero hzt_ne, div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (norm_nonneg _) _)
  have harg : |Complex.arg (z + (t : ℂ))| ≤ Real.pi := Complex.abs_arg_le_pi _
  calc -(Complex.arg (z + (t : ℂ)) * w.im)
      ≤ |Complex.arg (z + (t : ℂ)) * w.im| := neg_le_abs _
    _ = |Complex.arg (z + (t : ℂ))| * |w.im| := abs_mul _ _
    _ ≤ Real.pi * |w.im| := mul_le_mul_of_nonneg_right harg (abs_nonneg _)

private lemma rpow_le_rpow_of_nonpos {x y a : ℝ} (hx : 0 < x) (hxy : x ≤ y) (ha : a ≤ 0) :
    y ^ a ≤ x ^ a := by
  have hy : 0 < y := hx.trans_le hxy
  have h1 : x ^ (-a) ≤ y ^ (-a) := Real.rpow_le_rpow hx.le hxy (neg_nonneg.mpr ha)
  have hx_mul : x ^ a * x ^ (-a) = 1 := by rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  have hy_mul : y ^ a * y ^ (-a) = 1 := by rw [← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero]
  have hy_pos : 0 < y ^ a := Real.rpow_pos_of_pos hy a
  have hx_pos : 0 < x ^ (-a) := Real.rpow_pos_of_pos hx (-a)
  nlinarith

private lemma continuousWithinAt_ray_integrand (z c : ℂ) (hz : 0 < z.re) {t : ℝ} (ht : 0 < t) :
    ContinuousWithinAt
      (fun y : ℝ ↦ (z + (y : ℂ)) ^ c * Complex.exp (-(z + (y : ℂ)))) (Set.Ioi 0) t := by
  have hslit : z + (t : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr
      (Or.inl (by rw [Complex.add_re, Complex.ofReal_re]; linarith))
  have hc1 : ContinuousAt (fun y : ℝ ↦ z + (y : ℂ)) t :=
    continuousAt_const.add Complex.continuous_ofReal.continuousAt
  exact ((hc1.cpow continuousAt_const hslit).mul
    (Complex.continuous_exp.continuousAt.comp hc1.neg)).continuousWithinAt

/-- Horizontal-ray representation on the open strip $|\mathrm{Im}\,u| < \pi / 2$
(where $\mathrm{Re}(e^u) > 0$):
$\Gamma(s, e^u) = \int_0^\infty (e^u + t)^{s - 1} e^{-(e^u + t)}\,dt$. -/
theorem upperIncompleteGammaLog_eq_ray_integral (s : ℂ) {u : ℂ} (hu : |u.im| < Real.pi / 2) :
    upperIncompleteGammaLog s u =
      ∫ t in Set.Ioi (0 : ℝ),
        (Complex.exp u + (t : ℂ)) ^ (s - 1) * Complex.exp (-(Complex.exp u + (t : ℂ))) := by
  let U : Set ℂ := {w : ℂ | |w.im| < Real.pi / 2}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hU_conn : IsPreconnected U := by
    refine Convex.isPreconnected fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_
    simp only [U, Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hw₁ hw₂ ⊢
    calc |a * w₁.im + b * w₂.im|
        ≤ |a * w₁.im| + |b * w₂.im| := abs_add_le _ _
      _ = a * |w₁.im| + b * |w₂.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * (Real.pi / 2) + b * (Real.pi / 2) := by
          rcases ha.eq_or_lt with rfl | ha'
          · rw [zero_add] at hab
            rw [hab, zero_mul, one_mul, zero_add]; simpa using hw₂
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hw₁ ha')
              (mul_le_mul_of_nonneg_left hw₂.le hb)
      _ = Real.pi / 2 := by linear_combination (Real.pi / 2) * hab
  let G : ℂ → ℂ := fun w ↦
    ∫ t in Set.Ioi (0 : ℝ),
      (Complex.exp w + (t : ℂ)) ^ (s - 1) * Complex.exp (-(Complex.exp w + (t : ℂ)))
  have hcont_F : ∀ w : ℂ, 0 < (Complex.exp w).re →
      ContinuousOn (fun t : ℝ ↦ (Complex.exp w + (t : ℂ)) ^ (s - 1) *
        Complex.exp (-(Complex.exp w + (t : ℂ)))) (Set.Ioi 0) :=
    fun w hw _ ht ↦ continuousWithinAt_ray_integrand (Complex.exp w) (s - 1) hw ht
  have hint_F : ∀ w : ℂ, 0 < (Complex.exp w).re →
      IntegrableOn (fun t : ℝ ↦ (Complex.exp w + (t : ℂ)) ^ (s - 1) *
        Complex.exp (-(Complex.exp w + (t : ℂ)))) (Set.Ioi 0) := by
    intro w hw
    let r₀ : ℝ := (Complex.exp w).re
    let R₁ : ℝ := ‖Complex.exp w‖ + 1
    let M : ℝ := max (s.re - 1) 0
    let Cw : ℝ := Real.exp (Real.pi * |(s - 1).im|) * max (r₀ ^ (s.re - 1)) (R₁ ^ (s.re - 1))
    have hmaj : IntegrableOn (fun t : ℝ ↦ Cw * ((1 + t) ^ M * Real.exp (-t))) (Set.Ioi 0) :=
      IntegrableOn.congr_fun
        ((Real.integrableOn_one_add_rpow_mul_pow_exp_neg 0 M (c := 1) zero_lt_one).const_mul Cw)
        (fun t _ ↦ by simp [pow_zero]) measurableSet_Ioi
    refine hmaj.mono' ((hcont_F w hw).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    have hw_ne : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
    have hcpow := norm_cpow_shift_le (w := s - 1) hw_ne hw.le ht_pos.le
    rw [Complex.sub_re, Complex.one_re] at hcpow
    have hnorm_ge : r₀ ≤ ‖Complex.exp w + (t : ℂ)‖ := by
      calc r₀ ≤ (Complex.exp w).re + t := by linarith
        _ = (Complex.exp w + (t : ℂ)).re := by rw [Complex.add_re, Complex.ofReal_re]
        _ ≤ ‖Complex.exp w + (t : ℂ)‖ := Complex.re_le_norm _
    have hnorm_le : ‖Complex.exp w + (t : ℂ)‖ ≤ R₁ * (1 + t) := by
      have hR₁_ge1 : 1 ≤ R₁ := by dsimp [R₁]; linarith [norm_nonneg (Complex.exp w)]
      calc ‖Complex.exp w + (t : ℂ)‖ ≤ ‖Complex.exp w‖ + ‖(t : ℂ)‖ := norm_add_le _ _
        _ ≤ R₁ + t := by
            rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
            dsimp [R₁]; linarith
        _ ≤ R₁ + R₁ * t := by nlinarith
        _ = R₁ * (1 + t) := by ring
    have hrpow : ‖Complex.exp w + (t : ℂ)‖ ^ (s.re - 1) ≤
        max (r₀ ^ (s.re - 1)) (R₁ ^ (s.re - 1)) * (1 + t) ^ M := by
      rcases le_or_gt 0 (s.re - 1) with ha0 | ha0
      · calc ‖Complex.exp w + (t : ℂ)‖ ^ (s.re - 1)
            ≤ (R₁ * (1 + t)) ^ (s.re - 1) := Real.rpow_le_rpow (norm_nonneg _) hnorm_le ha0
          _ = R₁ ^ (s.re - 1) * (1 + t) ^ (s.re - 1) :=
              Real.mul_rpow (by dsimp [R₁]; positivity) (by positivity)
          _ ≤ max (r₀ ^ (s.re - 1)) (R₁ ^ (s.re - 1)) * (1 + t) ^ M :=
              mul_le_mul (le_max_right _ _)
                (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _))
                (by positivity)
                (le_trans (by dsimp [R₁]; positivity) (le_max_right _ _))
      · calc ‖Complex.exp w + (t : ℂ)‖ ^ (s.re - 1)
            ≤ r₀ ^ (s.re - 1) := rpow_le_rpow_of_nonpos hw hnorm_ge ha0.le
          _ = r₀ ^ (s.re - 1) * 1 := (mul_one _).symm
          _ ≤ max (r₀ ^ (s.re - 1)) (R₁ ^ (s.re - 1)) * (1 + t) ^ M :=
              mul_le_mul (le_max_left _ _)
                (Real.one_le_rpow (by linarith) (le_max_right _ _)) zero_le_one
                (le_trans (Real.rpow_pos_of_pos hw _).le (le_max_left _ _))
    have hexp_le : ‖Complex.exp (-(Complex.exp w + (t : ℂ)))‖ ≤ Real.exp (-t) := by
      rw [Complex.norm_exp, Complex.neg_re, Complex.add_re, Complex.ofReal_re]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [norm_mul]
    calc ‖(Complex.exp w + (t : ℂ)) ^ (s - 1)‖ * ‖Complex.exp (-(Complex.exp w + (t : ℂ)))‖
        ≤ (Real.exp (Real.pi * |(s - 1).im|) *
            (max (r₀ ^ (s.re - 1)) (R₁ ^ (s.re - 1)) * (1 + t) ^ M)) * Real.exp (-t) := by
          refine mul_le_mul (hcpow.trans (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le))
            hexp_le (norm_nonneg _) (by
              exact mul_nonneg (Real.exp_pos _).le (mul_nonneg
                (le_trans (Real.rpow_pos_of_pos hw _).le (le_max_left _ _)) (by positivity)))
      _ = Cw * ((1 + t) ^ M * Real.exp (-t)) := by dsimp [Cw]; ring
  have hG_diff : DifferentiableOn ℂ G U := by
    intro w₀ hw₀
    have hre₀ : 0 < (Complex.exp w₀).re := re_exp_pos_of_abs_im_lt hw₀
    let r₀ : ℝ := (Complex.exp w₀).re / 2
    have hr₀_pos : 0 < r₀ := half_pos hre₀
    have hopen1 : IsOpen {w : ℂ | r₀ < (Complex.exp w).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp Complex.continuous_exp)
    have hopen2 : IsOpen {w : ℂ | ‖Complex.exp w‖ < ‖Complex.exp w₀‖ + 1} :=
      isOpen_lt (continuous_norm.comp Complex.continuous_exp) continuous_const
    have hnhds : {w : ℂ | r₀ < (Complex.exp w).re ∧ ‖Complex.exp w‖ < ‖Complex.exp w₀‖ + 1} ∈
        𝓝 w₀ := by
      refine (hopen1.inter hopen2).mem_nhds ?_
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨by dsimp [r₀]; linarith, by linarith⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    let F : ℂ → ℝ → ℂ := fun w t ↦
      (Complex.exp w + (t : ℂ)) ^ (s - 1) * Complex.exp (-(Complex.exp w + (t : ℂ)))
    let F' : ℂ → ℝ → ℂ := fun w t ↦
      ((s - 1) * (Complex.exp w + (t : ℂ)) ^ (s - 2) * Complex.exp w -
        (Complex.exp w + (t : ℂ)) ^ (s - 1) * Complex.exp w) *
        Complex.exp (-(Complex.exp w + (t : ℂ)))
    set R₁ : ℝ := ‖Complex.exp w₀‖ + 1
    set M : ℝ := max (s.re - 1) 0
    set K : ℝ := Real.exp (Real.pi * |(s - 1).im|) * R₁ *
      (‖s - 1‖ * max (r₀ ^ (s.re - 2)) (R₁ ^ (s.re - 2)) +
        max (r₀ ^ (s.re - 1)) (R₁ ^ (s.re - 1)))
    let bound : ℝ → ℝ := fun t ↦ K * ((1 + t) ^ M * Real.exp (-t))
    have hbound_int : IntegrableOn bound (Set.Ioi 0) :=
      IntegrableOn.congr_fun
        ((Real.integrableOn_one_add_rpow_mul_pow_exp_neg 0 M (c := 1) zero_lt_one).const_mul K)
        (fun t _ ↦ by simp [bound, pow_zero]) measurableSet_Ioi
    have hmeasF : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi 0)) := by
      filter_upwards [Metric.ball_mem_nhds w₀ hρ_pos] with w hw
      have hw_mem := hρ_sub hw
      simp only [Set.mem_ofPred_eq] at hw_mem
      exact (hcont_F w (hr₀_pos.trans hw_mem.1)).aestronglyMeasurable measurableSet_Ioi
    have hmeasF' : AEStronglyMeasurable (F' w₀) (volume.restrict (Set.Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      have hslit : Complex.exp w₀ + (t : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr
          (Or.inl (by rw [Complex.add_re, Complex.ofReal_re]; linarith [mem_Ioi.mp ht]))
      have hc1 : ContinuousAt (fun y : ℝ ↦ Complex.exp w₀ + (y : ℂ)) t :=
        continuousAt_const.add Complex.continuous_ofReal.continuousAt
      exact ((((continuousAt_const.mul (hc1.cpow continuousAt_const hslit)).mul
        continuousAt_const).sub
        ((hc1.cpow continuousAt_const hslit).mul continuousAt_const)).mul
        (Complex.continuous_exp.continuousAt.comp hc1.neg)).continuousWithinAt
    have hhasDeriv : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ w ∈ Metric.ball w₀ ρ,
        HasDerivAt (fun z ↦ F z t) (F' w t) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
      have ht0 : 0 < t := ht
      have hw_mem := hρ_sub hw
      simp only [Set.mem_ofPred_eq] at hw_mem
      have hre_pos : 0 < (Complex.exp w + (t : ℂ)).re := by
        rw [Complex.add_re, Complex.ofReal_re]; linarith [hr₀_pos, hw_mem.1]
      have hslit : Complex.exp w + (t : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
      have hd_base : HasDerivAt (fun z : ℂ ↦ Complex.exp z + (t : ℂ)) (Complex.exp w) w :=
        (Complex.hasDerivAt_exp w).add_const (t : ℂ)
      have hd_pow : HasDerivAt (fun z : ℂ ↦ (Complex.exp z + (t : ℂ)) ^ (s - 1))
          ((s - 1) * (Complex.exp w + (t : ℂ)) ^ (s - 2) * Complex.exp w) w := by
        simpa [show s - 1 - 1 = s - 2 by ring] using hd_base.cpow_const (c := s - 1) hslit
      have hd_exp : HasDerivAt (fun z : ℂ ↦ Complex.exp (-(Complex.exp z + (t : ℂ))))
          (Complex.exp (-(Complex.exp w + (t : ℂ))) * (-Complex.exp w)) w :=
        hd_base.neg.cexp
      convert hd_pow.mul hd_exp using 1
      dsimp [F']; ring
    have hdom : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
        ∀ w ∈ Metric.ball w₀ ρ, ‖F' w t‖ ≤ bound t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
      have hw_mem := hρ_sub hw
      simp only [Set.mem_ofPred_eq] at hw_mem
      have ht_pos : 0 < t := ht
      have hw_ne : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
      have hw_re : 0 ≤ (Complex.exp w).re := (hr₀_pos.trans hw_mem.1).le
      have hnorm_ge : r₀ ≤ ‖Complex.exp w + (t : ℂ)‖ := by
        calc r₀ ≤ (Complex.exp w).re + t := by linarith [hw_mem.1]
          _ = (Complex.exp w + (t : ℂ)).re := by rw [Complex.add_re, Complex.ofReal_re]
          _ ≤ ‖Complex.exp w + (t : ℂ)‖ := Complex.re_le_norm _
      have hnorm_le : ‖Complex.exp w + (t : ℂ)‖ ≤ R₁ * (1 + t) := by
        have hR₁_ge1 : 1 ≤ R₁ := by dsimp [R₁]; linarith [norm_nonneg (Complex.exp w₀)]
        calc ‖Complex.exp w + (t : ℂ)‖ ≤ ‖Complex.exp w‖ + ‖(t : ℂ)‖ := norm_add_le _ _
          _ ≤ R₁ + t := by
              rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; linarith [hw_mem.2]
          _ ≤ R₁ + R₁ * t := by nlinarith
          _ = R₁ * (1 + t) := by ring
      have hrpow_bound : ∀ a : ℝ, a ≤ M →
          ‖Complex.exp w + (t : ℂ)‖ ^ a ≤ max (r₀ ^ a) (R₁ ^ a) * (1 + t) ^ M := fun a ha ↦ by
        rcases le_or_gt 0 a with ha0 | ha0
        · calc ‖Complex.exp w + (t : ℂ)‖ ^ a
              ≤ (R₁ * (1 + t)) ^ a := Real.rpow_le_rpow (norm_nonneg _) hnorm_le ha0
            _ = R₁ ^ a * (1 + t) ^ a :=
                Real.mul_rpow (by dsimp [R₁]; positivity) (by positivity)
            _ ≤ max (r₀ ^ a) (R₁ ^ a) * (1 + t) ^ M :=
                mul_le_mul (le_max_right _ _)
                  (Real.rpow_le_rpow_of_exponent_le (by linarith) ha) (by positivity)
                  (le_trans (by dsimp [R₁]; positivity) (le_max_right _ _))
        · calc ‖Complex.exp w + (t : ℂ)‖ ^ a
              ≤ r₀ ^ a := rpow_le_rpow_of_nonpos hr₀_pos hnorm_ge ha0.le
            _ = r₀ ^ a * 1 := (mul_one _).symm
            _ ≤ max (r₀ ^ a) (R₁ ^ a) * (1 + t) ^ M :=
                mul_le_mul (le_max_left _ _)
                  (Real.one_le_rpow (by linarith) (le_max_right _ _)) zero_le_one
                  (le_trans (Real.rpow_pos_of_pos hr₀_pos a).le (le_max_left _ _))
      have hc1 : ‖(Complex.exp w + (t : ℂ)) ^ (s - 2)‖ ≤
          Real.exp (Real.pi * |(s - 1).im|) *
            (max (r₀ ^ (s.re - 2)) (R₁ ^ (s.re - 2)) * (1 + t) ^ M) := by
        have h := norm_cpow_shift_le (w := s - 2) hw_ne hw_re ht_pos.le
        have him : (s - 2).im = (s - 1).im := by simp
        have hre2 : (s - 2).re = s.re - 2 := by simp
        rw [him, hre2] at h
        exact h.trans (mul_le_mul_of_nonneg_left
          (hrpow_bound (s.re - 2) (by dsimp [M]; linarith [le_max_left (s.re - 1) 0]))
          (Real.exp_pos _).le)
      have hc2 : ‖(Complex.exp w + (t : ℂ)) ^ (s - 1)‖ ≤
          Real.exp (Real.pi * |(s - 1).im|) *
            (max (r₀ ^ (s.re - 1)) (R₁ ^ (s.re - 1)) * (1 + t) ^ M) := by
        have h := norm_cpow_shift_le (w := s - 1) hw_ne hw_re ht_pos.le
        rw [Complex.sub_re, Complex.one_re] at h
        exact h.trans (mul_le_mul_of_nonneg_left
          (hrpow_bound (s.re - 1) (le_max_left _ _)) (Real.exp_pos _).le)
      have hexp_le : ‖Complex.exp (-(Complex.exp w + (t : ℂ)))‖ ≤ Real.exp (-t) := by
        rw [Complex.norm_exp, Complex.neg_re, Complex.add_re, Complex.ofReal_re]
        exact Real.exp_le_exp.mpr (by linarith)
      have hw_norm_le : ‖Complex.exp w‖ ≤ R₁ := hw_mem.2.le
      dsimp only [F', bound]
      rw [norm_mul]
      have hsub_le :
          ‖(s - 1) * (Complex.exp w + (t : ℂ)) ^ (s - 2) * Complex.exp w -
              (Complex.exp w + (t : ℂ)) ^ (s - 1) * Complex.exp w‖ ≤
            K * (1 + t) ^ M := by
        calc ‖(s - 1) * (Complex.exp w + (t : ℂ)) ^ (s - 2) * Complex.exp w -
                (Complex.exp w + (t : ℂ)) ^ (s - 1) * Complex.exp w‖
            ≤ ‖(s - 1) * (Complex.exp w + (t : ℂ)) ^ (s - 2) * Complex.exp w‖ +
                ‖(Complex.exp w + (t : ℂ)) ^ (s - 1) * Complex.exp w‖ := norm_sub_le _ _
          _ = ‖s - 1‖ * ‖(Complex.exp w + (t : ℂ)) ^ (s - 2)‖ * ‖Complex.exp w‖ +
                ‖(Complex.exp w + (t : ℂ)) ^ (s - 1)‖ * ‖Complex.exp w‖ := by
              rw [norm_mul, norm_mul, norm_mul]
          _ ≤ ‖s - 1‖ * (Real.exp (Real.pi * |(s - 1).im|) *
                (max (r₀ ^ (s.re - 2)) (R₁ ^ (s.re - 2)) * (1 + t) ^ M)) * R₁ +
              (Real.exp (Real.pi * |(s - 1).im|) *
                (max (r₀ ^ (s.re - 1)) (R₁ ^ (s.re - 1)) * (1 + t) ^ M)) * R₁ := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul (mul_le_mul_of_nonneg_left hc1 (norm_nonneg _)) hw_norm_le
                  (norm_nonneg _) (by
                    exact mul_nonneg (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le
                      (mul_nonneg (le_trans (Real.rpow_pos_of_pos hr₀_pos _).le
                        (le_max_left _ _)) (by positivity))))
              · exact mul_le_mul hc2 hw_norm_le (norm_nonneg _)
                  (mul_nonneg (Real.exp_pos _).le (mul_nonneg
                    (le_trans (Real.rpow_pos_of_pos hr₀_pos _).le (le_max_left _ _))
                    (by positivity)))
          _ = K * (1 + t) ^ M := by dsimp [K]; ring
      have hK_nonneg : 0 ≤ K * (1 + t) ^ M :=
        le_trans (norm_nonneg _) hsub_le
      calc ‖(s - 1) * (Complex.exp w + (t : ℂ)) ^ (s - 2) * Complex.exp w -
              (Complex.exp w + (t : ℂ)) ^ (s - 1) * Complex.exp w‖ *
            ‖Complex.exp (-(Complex.exp w + (t : ℂ)))‖
          ≤ (K * (1 + t) ^ M) * Real.exp (-t) :=
            mul_le_mul hsub_le hexp_le (norm_nonneg _) hK_nonneg
        _ = K * ((1 + t) ^ M * Real.exp (-t)) := by ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hρ_pos)
      hmeasF (hint_F w₀ hre₀) hmeasF' hdom hbound_int hhasDeriv).2.differentiableAt
      |>.differentiableWithinAt
  have hL_ana : AnalyticOnNhd ℂ (fun w ↦ upperIncompleteGammaLog s w) U :=
    (differentiable_upperIncompleteGammaLog.comp
      ((differentiable_const s).prodMk differentiable_id)).differentiableOn.analyticOnNhd hU_open
  have hG_ana : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have hreal : ∀ r : ℝ, upperIncompleteGammaLog s (r : ℂ) = G (r : ℂ) := fun r ↦ by
    let x : ℝ := Real.exp r
    have hx : 0 < x := Real.exp_pos r
    have hr : (r : ℂ) = (Real.log x : ℂ) := by rw [Real.log_exp]
    rw [hr, upperIncompleteGammaLog_ofReal_log s hx]
    dsimp only [G]
    rw [← hr, ← Complex.ofReal_exp, show (Real.exp r : ℂ) = (x : ℂ) from rfl]
    let psi : ℝ → ℂ := Set.indicator (Set.Ioi x)
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t))
    have hshift : ∫ t : ℝ, psi (t + x) = ∫ t : ℝ, psi t :=
      integral_add_right_eq_self psi x
    have hind_eq : (fun t : ℝ ↦ psi (t + x)) =
        Set.indicator (Set.Ioi (0 : ℝ))
          (fun t : ℝ ↦ ((x : ℂ) + (t : ℂ)) ^ (s - 1) * Complex.exp (-((x : ℂ) + (t : ℂ)))) := by
      ext t
      by_cases ht : 0 < t
      · have hxt : x < t + x := by linarith
        simp [psi, Set.mem_Ioi.mpr hxt, Set.mem_Ioi.mpr ht, add_comm]
      · have hxt : ¬ x < t + x := by linarith
        simp [psi, show t + x ∉ Set.Ioi x from hxt, show t ∉ Set.Ioi (0 : ℝ) from ht]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    change ∫ t : ℝ, psi t = _
    rw [← hshift, hind_eq]
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), upperIncompleteGammaLog s w = G w := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, h0W, hWV⟩ := hV
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
    refine ⟨((δ / 2 : ℝ) : ℂ), hWV ⟨hball ?_, Complex.ofReal_ne_zero.mpr (half_pos hδ).ne'⟩,
      hreal (δ / 2)⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ)]
    linarith
  have h0U : (0 : ℂ) ∈ U := by simp [U, Real.pi_pos]
  exact hL_ana.eqOn_of_preconnected_of_frequently_eq hG_ana hU_conn h0U hfreq hu

/-- Integrated-by-parts horizontal-ray formula on the **closed** strip
$|\mathrm{Im}\,u| \le \pi / 2$ (so $\mathrm{Re}(e^u) \ge 0$, including
$u = \ln R \pm \frac{\pi i}{2}$) whenever $\mathrm{Re}(s) < 1$:
$\Gamma(s, e^u) = \exp((s - 1) u - e^u)
  + (s - 1) \int_0^\infty (e^u + t)^{s - 2} e^{-(e^u + t)}\,dt$. -/
theorem upperIncompleteGammaLog_eq_ibp_ray {s : ℂ} (hs : s.re < 1) {u : ℂ}
    (hu : |u.im| ≤ Real.pi / 2) :
    upperIncompleteGammaLog s u =
      Complex.exp ((s - 1) * u - Complex.exp u) +
        (s - 1) * ∫ t in Set.Ioi (0 : ℝ),
          (Complex.exp u + (t : ℂ)) ^ (s - 2) * Complex.exp (-(Complex.exp u + (t : ℂ))) := by
  let H : ℂ → ℂ := fun w ↦
    Complex.exp ((s - 1) * w - Complex.exp w) +
      (s - 1) * ∫ t in Set.Ioi (0 : ℝ),
        (Complex.exp w + (t : ℂ)) ^ (s - 2) * Complex.exp (-(Complex.exp w + (t : ℂ)))
  have hopen_eq : ∀ w : ℂ, |w.im| < Real.pi / 2 → upperIncompleteGammaLog s w = H w := by
    intro w hw
    rw [upperIncompleteGammaLog_eq_ray_integral s hw]
    dsimp only [H]
    let z : ℂ := Complex.exp w
    have hz_re : 0 < z.re := re_exp_pos_of_abs_im_lt hw
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero w
    let Φ : ℝ → ℂ := fun t ↦ -(z + (t : ℂ)) ^ (s - 1) * Complex.exp (-(z + (t : ℂ)))
    let psi : ℝ → ℂ := fun t ↦
      ((z + (t : ℂ)) ^ (s - 1) - (s - 1) * (z + (t : ℂ)) ^ (s - 2)) *
        Complex.exp (-(z + (t : ℂ)))
    have hΦ_cont : ContinuousWithinAt Φ (Set.Ici 0) 0 := by
      have hslit0 : z + ((0 : ℝ) : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hz_re]))
      have hc : ContinuousAt (fun t : ℝ ↦ z + (t : ℂ)) 0 :=
        continuousAt_const.add Complex.continuous_ofReal.continuousAt
      exact ((hc.cpow continuousAt_const hslit0).neg.mul
        (Complex.continuous_exp.continuousAt.comp hc.neg)).continuousWithinAt
    have hΦ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (psi t) t := by
      intro t ht
      have hslit : z + (t : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr
          (Or.inl (by rw [Complex.add_re, Complex.ofReal_re]; linarith [mem_Ioi.mp ht]))
      have hd_base : HasDerivAt (fun y : ℝ ↦ z + (y : ℂ)) 1 t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_add z
      have hd_pow : HasDerivAt (fun y : ℝ ↦ (z + (y : ℂ)) ^ (s - 1))
          ((s - 1) * (z + (t : ℂ)) ^ (s - 2)) t := by
        have hcomp :=
          ((hasDerivAt_id (z + (t : ℂ))).cpow_const (c := s - 1) hslit).comp t hd_base
        exact hcomp.congr_deriv (by dsimp [Function.comp, id]; ring_nf)
      have hd_exp : HasDerivAt (fun y : ℝ ↦ Complex.exp (-(z + (y : ℂ))))
          (Complex.exp (-(z + (t : ℂ))) * (-1)) t :=
        hd_base.neg.cexp
      convert (hd_pow.neg).mul hd_exp using 1
      dsimp [psi]; ring
    have hint1 : IntegrableOn
        (fun t : ℝ ↦ (z + (t : ℂ)) ^ (s - 1) * Complex.exp (-(z + (t : ℂ)))) (Set.Ioi 0) := by
      let C1 : ℝ := Real.exp (Real.pi * |(s - 1).im|) * ‖z‖ ^ (s.re - 1) * Real.exp (-z.re)
      have hmaj : IntegrableOn (fun t : ℝ ↦ C1 * Real.exp (-t)) (Set.Ioi 0) :=
        integrableOn_exp_neg_Ioi_zero.const_mul C1
      refine hmaj.mono'
        (ContinuousOn.aestronglyMeasurable
          (fun _ ht ↦ continuousWithinAt_ray_integrand z (s - 1) hz_re ht) measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      have hcp := norm_cpow_shift_le (w := s - 1) hz_ne hz_re.le ht_pos.le
      rw [Complex.sub_re, Complex.one_re] at hcp
      have hrpow : ‖z + (t : ℂ)‖ ^ (s.re - 1) ≤ ‖z‖ ^ (s.re - 1) :=
        rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz_ne)
          (norm_le_norm_add_ofReal_of_re_nonneg hz_re.le ht_pos.le) (by linarith)
      have hexp : ‖Complex.exp (-(z + (t : ℂ)))‖ = Real.exp (-z.re) * Real.exp (-t) := by
        rw [Complex.norm_exp, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
          neg_add, Real.exp_add]
      rw [norm_mul, hexp]
      calc ‖(z + (t : ℂ)) ^ (s - 1)‖ * (Real.exp (-z.re) * Real.exp (-t))
          ≤ (Real.exp (Real.pi * |(s - 1).im|) * ‖z‖ ^ (s.re - 1)) *
              (Real.exp (-z.re) * Real.exp (-t)) :=
            mul_le_mul_of_nonneg_right
              (hcp.trans (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le)) (by positivity)
        _ = C1 * Real.exp (-t) := by dsimp [C1]; ring
    have hint2 : IntegrableOn
        (fun t : ℝ ↦ (s - 1) * (z + (t : ℂ)) ^ (s - 2) * Complex.exp (-(z + (t : ℂ))))
        (Set.Ioi 0) := by
      let C2 : ℝ := ‖s - 1‖ * Real.exp (Real.pi * |(s - 2).im|) * ‖z‖ ^ (s.re - 2) *
        Real.exp (-z.re)
      have hmaj : IntegrableOn (fun t : ℝ ↦ C2 * Real.exp (-t)) (Set.Ioi 0) :=
        integrableOn_exp_neg_Ioi_zero.const_mul C2
      refine hmaj.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable (fun y hy ↦ ?_) measurableSet_Ioi
        have h2 := continuousWithinAt_ray_integrand z (s - 2) hz_re hy
        have hmul : ContinuousWithinAt
            (fun t : ℝ ↦ (s - 1) * ((z + (t : ℂ)) ^ (s - 2) * Complex.exp (-(z + (t : ℂ)))))
            (Set.Ioi 0) y := continuousWithinAt_const.mul h2
        simpa only [mul_assoc] using hmul
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := ht
        have hcp := norm_cpow_shift_le (w := s - 2) hz_ne hz_re.le ht_pos.le
        have hre2 : (s - 2).re = s.re - 2 := by simp
        rw [hre2] at hcp
        have hrpow : ‖z + (t : ℂ)‖ ^ (s.re - 2) ≤ ‖z‖ ^ (s.re - 2) :=
          rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz_ne)
            (norm_le_norm_add_ofReal_of_re_nonneg hz_re.le ht_pos.le) (by linarith)
        have hexp : ‖Complex.exp (-(z + (t : ℂ)))‖ = Real.exp (-z.re) * Real.exp (-t) := by
          rw [Complex.norm_exp, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
            neg_add, Real.exp_add]
        rw [norm_mul, norm_mul, hexp]
        calc ‖s - 1‖ * ‖(z + (t : ℂ)) ^ (s - 2)‖ * (Real.exp (-z.re) * Real.exp (-t))
            ≤ ‖s - 1‖ * (Real.exp (Real.pi * |(s - 2).im|) * ‖z‖ ^ (s.re - 2)) *
                (Real.exp (-z.re) * Real.exp (-t)) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (hcp.trans (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le))
                  (norm_nonneg _)) (by positivity)
          _ = C2 * Real.exp (-t) := by dsimp [C2]; ring
    have hpsi_eq : psi = fun t : ℝ ↦
        (z + (t : ℂ)) ^ (s - 1) * Complex.exp (-(z + (t : ℂ))) -
          (s - 1) * (z + (t : ℂ)) ^ (s - 2) * Complex.exp (-(z + (t : ℂ))) := by
      ext (t : ℝ); dsimp [psi]; ring
    have hpsi_int : IntegrableOn psi (Set.Ioi 0) := by
      rw [hpsi_eq]; exact hint1.sub hint2
    have hΦ_top : Tendsto Φ atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun t : ℝ ↦
          Real.exp (Real.pi * |(s - 1).im|) * ‖z‖ ^ (s.re - 1) * Real.exp (-z.re) *
            Real.exp (-t)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
          (Real.exp (Real.pi * |(s - 1).im|) * ‖z‖ ^ (s.re - 1) * Real.exp (-z.re)))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [Φ]
      rw [norm_mul, norm_neg, Complex.norm_exp, Complex.neg_re, Complex.add_re,
        Complex.ofReal_re, neg_add, Real.exp_add]
      have hcp := norm_cpow_shift_le (w := s - 1) hz_ne hz_re.le ht
      rw [Complex.sub_re, Complex.one_re] at hcp
      have hrpow : ‖z + (t : ℂ)‖ ^ (s.re - 1) ≤ ‖z‖ ^ (s.re - 1) :=
        rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz_ne)
          (norm_le_norm_add_ofReal_of_re_nonneg hz_re.le ht) (by linarith)
      calc ‖(z + (t : ℂ)) ^ (s - 1)‖ * (Real.exp (-z.re) * Real.exp (-t))
          ≤ (Real.exp (Real.pi * |(s - 1).im|) * ‖z‖ ^ (s.re - 1)) *
              (Real.exp (-z.re) * Real.exp (-t)) :=
            mul_le_mul_of_nonneg_right
              (hcp.trans (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le)) (by positivity)
        _ = Real.exp (Real.pi * |(s - 1).im|) * ‖z‖ ^ (s.re - 1) * Real.exp (-z.re) *
              Real.exp (-t) := by ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hΦ_cont hΦ_deriv hpsi_int hΦ_top
    rw [hpsi_eq, MeasureTheory.integral_sub hint1 hint2] at hftc
    have hΦ0 : (0 : ℂ) - Φ 0 = Complex.exp ((s - 1) * w - z) := by
      dsimp only [Φ, z]
      rw [Complex.ofReal_zero, add_zero, zero_sub, neg_mul_eq_neg_mul, neg_neg]
      have hlog_exp : Complex.log (Complex.exp w) = w :=
        Complex.log_exp (by linarith [(abs_lt.mp hw).1, Real.pi_pos])
          (by linarith [(abs_lt.mp hw).2, Real.pi_pos])
      rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero w), hlog_exp,
        mul_comm w (s - 1), ← Complex.exp_add, ← sub_eq_add_neg]
    rw [hΦ0] at hftc
    have hpull : (∫ t in Set.Ioi (0 : ℝ),
        (s - 1) * (z + (t : ℂ)) ^ (s - 2) * Complex.exp (-(z + (t : ℂ)))) =
      (s - 1) * ∫ t in Set.Ioi (0 : ℝ),
        (z + (t : ℂ)) ^ (s - 2) * Complex.exp (-(z + (t : ℂ))) := by
      simp_rw [mul_assoc]
      exact MeasureTheory.integral_const_mul (s - 1) _
    rw [hpull] at hftc
    exact eq_add_of_sub_eq hftc
  rcases lt_or_eq_of_le hu with hlt | heq
  · exact hopen_eq u hlt
  let wseq : ℕ → ℂ := fun n ↦ (u.re : ℂ) + (((1 - (n + 2 : ℝ)⁻¹) * u.im : ℝ) : ℂ) * Complex.I
  have hwseq_im : ∀ n : ℕ, |(wseq n).im| < Real.pi / 2 := fun n ↦ by
    have hfactor : 0 < 1 - (n + 2 : ℝ)⁻¹ ∧ 1 - (n + 2 : ℝ)⁻¹ < 1 := by
      have hpos : (0 : ℝ) < n + 2 := by positivity
      have hgt1 : (1 : ℝ) < n + 2 := by linarith [n.cast_nonneg (α := ℝ)]
      exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt1), sub_lt_self 1 (inv_pos.mpr hpos)⟩
    have him : (wseq n).im = (1 - (n + 2 : ℝ)⁻¹) * u.im := by
      simp only [wseq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    rw [him, abs_mul, abs_of_pos hfactor.1, heq]
    nlinarith [Real.pi_pos, hfactor.2]
  have hwseq_re : ∀ n : ℕ, (wseq n).re = u.re := fun n ↦ by simp [wseq]
  have hwseq_tendsto : Tendsto wseq atTop (𝓝 u) := by
    have ht0 : Tendsto (fun n : ℕ ↦ 1 - (n + 2 : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_zero] at ht0
    have ht1 : Tendsto (fun n : ℕ ↦ (1 - (n + 2 : ℝ)⁻¹) * u.im) atTop (𝓝 (1 * u.im)) :=
      ht0.mul tendsto_const_nhds
    rw [one_mul] at ht1
    have ht2 : Tendsto wseq atTop (𝓝 ((u.re : ℂ) + (u.im : ℂ) * Complex.I)) :=
      tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto _).comp ht1 |>.mul
        tendsto_const_nhds)
    rwa [Complex.re_add_im] at ht2
  have hLHS_lim : Tendsto (fun n ↦ upperIncompleteGammaLog s (wseq n)) atTop
      (𝓝 (upperIncompleteGammaLog s u)) :=
    ((differentiable_upperIncompleteGammaLog.continuous.comp
      (continuous_const.prodMk continuous_id)).tendsto u).comp hwseq_tendsto
  have hInt_lim : Tendsto
      (fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ),
        (Complex.exp (wseq n) + (t : ℂ)) ^ (s - 2) *
          Complex.exp (-(Complex.exp (wseq n) + (t : ℂ))))
      atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ),
        (Complex.exp u + (t : ℂ)) ^ (s - 2) * Complex.exp (-(Complex.exp u + (t : ℂ))))) := by
    let r : ℝ := Real.exp u.re
    have hr_pos : 0 < r := Real.exp_pos u.re
    let B : ℝ := Real.exp (Real.pi * |(s - 2).im|) * r ^ (s.re - 2)
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun t : ℝ ↦ B * Real.exp (-t)) (fun n ↦ ?_)
      (integrableOn_exp_neg_Ioi_zero.const_mul B) (fun n ↦ ?_) ?_
    · exact ContinuousOn.aestronglyMeasurable
        (fun _ ht ↦ continuousWithinAt_ray_integrand (Complex.exp (wseq n)) (s - 2)
          (re_exp_pos_of_abs_im_lt (hwseq_im n)) ht) measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      have hw_re : 0 ≤ (Complex.exp (wseq n)).re :=
        (re_exp_pos_of_abs_im_lt (hwseq_im n)).le
      have hw_norm : ‖Complex.exp (wseq n)‖ = r := by
        rw [Complex.norm_exp, hwseq_re n]
      have hcp := norm_cpow_shift_le (w := s - 2) (Complex.exp_ne_zero _) hw_re ht_pos.le
      have hre2 : (s - 2).re = s.re - 2 := by simp
      rw [hre2] at hcp
      have hrpow : ‖Complex.exp (wseq n) + (t : ℂ)‖ ^ (s.re - 2) ≤ r ^ (s.re - 2) := by
        rw [← hw_norm]
        exact rpow_le_rpow_of_nonpos (by rw [hw_norm]; exact hr_pos)
          (norm_le_norm_add_ofReal_of_re_nonneg hw_re ht_pos.le) (by linarith)
      have hexp : ‖Complex.exp (-(Complex.exp (wseq n) + (t : ℂ)))‖ ≤ Real.exp (-t) := by
        rw [Complex.norm_exp, Complex.neg_re, Complex.add_re, Complex.ofReal_re]
        exact Real.exp_le_exp.mpr (by linarith)
      rw [norm_mul]
      exact (mul_le_mul (hcp.trans (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le))
        hexp (norm_nonneg _) (by positivity))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      have hu_re : 0 ≤ (Complex.exp u).re := re_exp_nonneg_of_abs_im_le hu
      have hslit_u : Complex.exp u + (t : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr
          (Or.inl (by rw [Complex.add_re, Complex.ofReal_re]; linarith))
      have hc : ContinuousAt
          (fun w : ℂ ↦ (Complex.exp w + (t : ℂ)) ^ (s - 2) *
            Complex.exp (-(Complex.exp w + (t : ℂ)))) u := by
        have hbase : ContinuousAt (fun w : ℂ ↦ Complex.exp w + (t : ℂ)) u :=
          Complex.continuous_exp.continuousAt.add continuousAt_const
        exact (hbase.cpow continuousAt_const hslit_u).mul
          (Complex.continuous_exp.continuousAt.comp hbase.neg)
      exact hc.tendsto.comp hwseq_tendsto
  have hRHS_lim : Tendsto (fun n ↦ H (wseq n)) atTop (𝓝 (H u)) := by
    dsimp only [H]
    have h1 : Tendsto (fun n ↦ Complex.exp ((s - 1) * wseq n - Complex.exp (wseq n))) atTop
        (𝓝 (Complex.exp ((s - 1) * u - Complex.exp u))) := by
      have hc : Continuous (fun w : ℂ ↦ Complex.exp ((s - 1) * w - Complex.exp w)) := by fun_prop
      exact (hc.tendsto u).comp hwseq_tendsto
    exact h1.add (hInt_lim.const_mul (s - 1))
  exact tendsto_nhds_unique hLHS_lim
    (hRHS_lim.congr' (Eventually.of_forall fun n ↦ (hopen_eq (wseq n) (hwseq_im n)).symm))

private lemma exists_norm_upperIncompleteGammaLog_rightHalfPlane_le_of_re_lt_one
    {s : ℂ} (hs : s.re < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ, |u.im| ≤ Real.pi / 2 → 0 ≤ u.re →
      ‖upperIncompleteGammaLog s u‖ ≤
        C * Real.exp ((s.re - 1) * u.re - (Complex.exp u).re) := by
  let C : ℝ := Real.exp (Real.pi * (|s.im| / 2)) +
    ‖s - 1‖ * Real.exp (Real.pi * |(s - 2).im|) + 1
  refine ⟨C, by positivity, fun u hu_im hu_re ↦ ?_⟩
  rw [upperIncompleteGammaLog_eq_ibp_ray hs hu_im]
  let z : ℂ := Complex.exp u
  have hz_re : 0 ≤ z.re := re_exp_nonneg_of_abs_im_le hu_im
  have hz_norm : ‖z‖ = Real.exp u.re := Complex.norm_exp u
  have hz_ge1 : 1 ≤ ‖z‖ := by rw [hz_norm]; exact Real.one_le_exp hu_re
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz_ge1
  have hterm1 : ‖Complex.exp ((s - 1) * u - z)‖ ≤
      Real.exp (Real.pi * (|s.im| / 2)) *
        Real.exp ((s.re - 1) * u.re - z.re) := by
    rw [Complex.norm_exp, Complex.sub_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero]
    have him : -s.im * u.im ≤ Real.pi * (|s.im| / 2) := by
      calc -s.im * u.im ≤ |-s.im * u.im| := le_abs_self _
        _ = |s.im| * |u.im| := by rw [abs_mul, abs_neg]
        _ ≤ |s.im| * (Real.pi / 2) := mul_le_mul_of_nonneg_left hu_im (abs_nonneg _)
        _ = Real.pi * (|s.im| / 2) := by ring
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hterm2 : ‖(s - 1) * ∫ t in Set.Ioi (0 : ℝ),
        (z + (t : ℂ)) ^ (s - 2) * Complex.exp (-(z + (t : ℂ)))‖ ≤
      ‖s - 1‖ * Real.exp (Real.pi * |(s - 2).im|) *
        Real.exp ((s.re - 1) * u.re - z.re) := by
    rw [norm_mul]
    have hint_bound : ‖∫ t in Set.Ioi (0 : ℝ),
          (z + (t : ℂ)) ^ (s - 2) * Complex.exp (-(z + (t : ℂ)))‖ ≤
        Real.exp (Real.pi * |(s - 2).im|) * ‖z‖ ^ (s.re - 2) * Real.exp (-z.re) := by
      let B : ℝ := Real.exp (Real.pi * |(s - 2).im|) * ‖z‖ ^ (s.re - 2) * Real.exp (-z.re)
      have hmaj : IntegrableOn (fun t : ℝ ↦ B * Real.exp (-t)) (Set.Ioi 0) :=
        integrableOn_exp_neg_Ioi_zero.const_mul B
      have hpt : ∀ᵐ (t : ℝ) ∂volume.restrict (Set.Ioi (0 : ℝ)),
          ‖(z + (t : ℂ)) ^ (s - 2) * Complex.exp (-(z + (t : ℂ)))‖ ≤ B * Real.exp (-t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := ht
        have hcp := norm_cpow_shift_le (w := s - 2) (Complex.exp_ne_zero u) hz_re ht_pos.le
        have hre2 : (s - 2).re = s.re - 2 := by simp
        rw [hre2] at hcp
        have hrpow : ‖z + (t : ℂ)‖ ^ (s.re - 2) ≤ ‖z‖ ^ (s.re - 2) :=
          rpow_le_rpow_of_nonpos hz_pos
            (norm_le_norm_add_ofReal_of_re_nonneg hz_re ht_pos.le) (by linarith)
        have hexp : ‖Complex.exp (-(z + (t : ℂ)))‖ = Real.exp (-z.re) * Real.exp (-t) := by
          rw [Complex.norm_exp, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
            neg_add, Real.exp_add]
        rw [norm_mul, hexp]
        calc ‖(z + (t : ℂ)) ^ (s - 2)‖ * (Real.exp (-z.re) * Real.exp (-t))
            ≤ (Real.exp (Real.pi * |(s - 2).im|) * ‖z‖ ^ (s.re - 2)) *
                (Real.exp (-z.re) * Real.exp (-t)) :=
              mul_le_mul_of_nonneg_right
                (hcp.trans (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le)) (by positivity)
          _ = B * Real.exp (-t) := by dsimp [B]; ring
      calc ‖∫ t in Set.Ioi (0 : ℝ),
              (z + (t : ℂ)) ^ (s - 2) * Complex.exp (-(z + (t : ℂ)))‖
          ≤ ∫ t in Set.Ioi (0 : ℝ),
              ‖(z + (t : ℂ)) ^ (s - 2) * Complex.exp (-(z + (t : ℂ)))‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioi (0 : ℝ), B * Real.exp (-t) := by
            by_cases hint_lhs : IntegrableOn
                (fun t : ℝ ↦ ‖(z + (t : ℂ)) ^ (s - 2) * Complex.exp (-(z + (t : ℂ)))‖)
                (Set.Ioi 0)
            · exact MeasureTheory.setIntegral_mono_ae_restrict hint_lhs hmaj hpt
            · rw [MeasureTheory.integral_undef hint_lhs]
              exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t _ ↦
                mul_nonneg (by dsimp [B]; positivity) (Real.exp_pos _).le
        _ = B * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) := MeasureTheory.integral_const_mul B _
        _ = B := by rw [integral_exp_neg_Ioi_zero, mul_one]
    have hrpow_le : ‖z‖ ^ (s.re - 2) ≤ Real.exp ((s.re - 1) * u.re) := by
      calc ‖z‖ ^ (s.re - 2) ≤ ‖z‖ ^ (s.re - 1) :=
            Real.rpow_le_rpow_of_exponent_le hz_ge1 (by linarith)
        _ = (Real.exp u.re) ^ (s.re - 1) := by rw [hz_norm]
        _ = Real.exp (u.re * (s.re - 1)) := (Real.exp_mul _ _).symm
        _ = Real.exp ((s.re - 1) * u.re) := by ring_nf
    calc ‖s - 1‖ * ‖∫ t in Set.Ioi (0 : ℝ),
            (z + (t : ℂ)) ^ (s - 2) * Complex.exp (-(z + (t : ℂ)))‖
        ≤ ‖s - 1‖ * (Real.exp (Real.pi * |(s - 2).im|) * ‖z‖ ^ (s.re - 2) *
            Real.exp (-z.re)) := mul_le_mul_of_nonneg_left hint_bound (norm_nonneg _)
      _ ≤ ‖s - 1‖ * (Real.exp (Real.pi * |(s - 2).im|) *
            Real.exp ((s.re - 1) * u.re) * Real.exp (-z.re)) := by gcongr
      _ = ‖s - 1‖ * Real.exp (Real.pi * |(s - 2).im|) *
            Real.exp ((s.re - 1) * u.re - z.re) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
  calc ‖Complex.exp ((s - 1) * u - z) +
          (s - 1) * ∫ t in Set.Ioi (0 : ℝ),
            (z + (t : ℂ)) ^ (s - 2) * Complex.exp (-(z + (t : ℂ)))‖
      ≤ ‖Complex.exp ((s - 1) * u - z)‖ +
          ‖(s - 1) * ∫ t in Set.Ioi (0 : ℝ),
            (z + (t : ℂ)) ^ (s - 2) * Complex.exp (-(z + (t : ℂ)))‖ := norm_add_le _ _
    _ ≤ Real.exp (Real.pi * (|s.im| / 2)) * Real.exp ((s.re - 1) * u.re - z.re) +
          ‖s - 1‖ * Real.exp (Real.pi * |(s - 2).im|) *
            Real.exp ((s.re - 1) * u.re - z.re) := add_le_add hterm1 hterm2
    _ ≤ C * Real.exp ((s.re - 1) * u.re - z.re) := by
        have hexp_pos : 0 < Real.exp ((s.re - 1) * u.re - z.re) := Real.exp_pos _
        have hC_ge : Real.exp (Real.pi * (|s.im| / 2)) +
            ‖s - 1‖ * Real.exp (Real.pi * |(s - 2).im|) ≤ C := by dsimp [C]; linarith
        nlinarith

/-- Uniform closed-right-half-plane bound on the logarithmic covering: for **every**
$s \in \mathbb{C}$, there exists $C > 0$ such that for all $u \in \mathbb{C}$ with
$|\mathrm{Im}\,u| \le \pi / 2$ and $0 \le \mathrm{Re}\,u$ (including $u = \ln R \pm \frac{\pi i}{2}$
for $R \ge 1$),
$\|\Gamma(s, e^u)\| \le C \exp((\mathrm{Re}\,s - 1)\,\mathrm{Re}\,u - \mathrm{Re}(e^u))$. -/
theorem exists_norm_upperIncompleteGammaLog_rightHalfPlane_le (s : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ, |u.im| ≤ Real.pi / 2 → 0 ≤ u.re →
      ‖upperIncompleteGammaLog s u‖ ≤
        C * Real.exp ((s.re - 1) * u.re - (Complex.exp u).re) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (s.re - 1)
  induction n generalizing s with
  | zero =>
    simp only [Nat.cast_zero] at hn
    exact exists_norm_upperIncompleteGammaLog_rightHalfPlane_le_of_re_lt_one (by linarith)
  | succ n ih =>
    have hs_prev : (s - 1).re - 1 < n := by
      rw [Complex.sub_re, Complex.one_re]; push_cast at hn; linarith
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := ih (s - 1) hs_prev
    let C : ℝ := ‖s - 1‖ * C₀ + Real.exp (Real.pi * (|s.im| / 2)) + 1
    refine ⟨C, by positivity, fun u hu_im hu_re ↦ ?_⟩
    have hrec : upperIncompleteGammaLog s u =
        (s - 1) * upperIncompleteGammaLog (s - 1) u +
          Complex.exp ((s - 1) * u - Complex.exp u) := by
      simpa [sub_add_cancel] using upperIncompleteGammaLog_add_one (s - 1) u
    rw [hrec]
    have h1 := hC₀ u hu_im hu_re
    rw [Complex.sub_re, Complex.one_re] at h1
    have hexp_mono : Real.exp ((s.re - 1 - 1) * u.re - (Complex.exp u).re) ≤
        Real.exp ((s.re - 1) * u.re - (Complex.exp u).re) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : ‖Complex.exp ((s - 1) * u - Complex.exp u)‖ ≤
        Real.exp (Real.pi * (|s.im| / 2)) *
          Real.exp ((s.re - 1) * u.re - (Complex.exp u).re) := by
      rw [Complex.norm_exp, Complex.sub_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im, sub_zero, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have him : -s.im * u.im ≤ Real.pi * (|s.im| / 2) := by
        calc -s.im * u.im ≤ |-s.im * u.im| := le_abs_self _
          _ = |s.im| * |u.im| := by rw [abs_mul, abs_neg]
          _ ≤ |s.im| * (Real.pi / 2) := mul_le_mul_of_nonneg_left hu_im (abs_nonneg _)
          _ = Real.pi * (|s.im| / 2) := by ring
      linarith
    calc ‖(s - 1) * upperIncompleteGammaLog (s - 1) u +
            Complex.exp ((s - 1) * u - Complex.exp u)‖
        ≤ ‖s - 1‖ * ‖upperIncompleteGammaLog (s - 1) u‖ +
            ‖Complex.exp ((s - 1) * u - Complex.exp u)‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖s - 1‖ * (C₀ * Real.exp ((s.re - 1 - 1) * u.re - (Complex.exp u).re)) +
            Real.exp (Real.pi * (|s.im| / 2)) *
              Real.exp ((s.re - 1) * u.re - (Complex.exp u).re) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
      _ ≤ ‖s - 1‖ * (C₀ * Real.exp ((s.re - 1) * u.re - (Complex.exp u).re)) +
            Real.exp (Real.pi * (|s.im| / 2)) *
              Real.exp ((s.re - 1) * u.re - (Complex.exp u).re) := by gcongr
      _ ≤ C * Real.exp ((s.re - 1) * u.re - (Complex.exp u).re) := by
          have hexp_pos : 0 < Real.exp ((s.re - 1) * u.re - (Complex.exp u).re) := Real.exp_pos _
          have hC_ge : ‖s - 1‖ * C₀ + Real.exp (Real.pi * (|s.im| / 2)) ≤ C := by
            dsimp [C]; linarith
          nlinarith

/-- Uniform closed-right-half-plane bound for principal-branch $\Gamma(s, x)$: for **every**
$s \in \mathbb{C}$, there exists $C > 0$ such that for all $x \in \mathrm{slitPlane}$ with
$0 \le \mathrm{Re}\,x$ and $1 \le \|x\|$,
$\|\Gamma(s, x)\| \le C \|x\|^{\mathrm{Re}\,s - 1} e^{-\mathrm{Re}\,x}$. -/
theorem exists_norm_upperIncompleteGamma_rightHalfPlane_le (s : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ, x ∈ Complex.slitPlane → 0 ≤ x.re → 1 ≤ ‖x‖ →
      ‖upperIncompleteGamma s x‖ ≤ C * ‖x‖ ^ (s.re - 1) * Real.exp (-x.re) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_upperIncompleteGammaLog_rightHalfPlane_le s
  refine ⟨C, hC_pos, fun x _ hx_re hx_norm ↦ ?_⟩
  have hx_ne : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx_norm; linarith
  rw [upperIncompleteGamma_of_ne_zero s hx_ne]
  have hlog_im : |(Complex.log x).im| ≤ Real.pi / 2 := by
    rw [Complex.log_im]
    exact Complex.abs_arg_le_pi_div_two_iff.mpr hx_re
  have hlog_re : 0 ≤ (Complex.log x).re := by
    rw [Complex.log_re]
    exact Real.log_nonneg hx_norm
  have hbound := hC (Complex.log x) hlog_im hlog_re
  rw [Complex.exp_log hx_ne, Complex.log_re, sub_eq_add_neg, Real.exp_add,
    mul_comm (s.re - 1) (Real.log ‖x‖), Real.exp_mul,
    Real.exp_log (zero_lt_one.trans_le hx_norm)] at hbound
  linarith

/-! ### 2. Gradshteyn--Ryzhik 6.455.1 Mellin Transform of `x ^ (-ν) * Γ(ν, x)` -/

/-- Gradshteyn--Ryzhik 6.455.1 (`arXiv:2312.03261v1`, Equation (9)): for $\mathrm{Re}(z) > 0$ and
$\mathrm{Re}(z - \nu) > 0$, $x \mapsto x^{-\nu} \Gamma(\nu, x)$ has Mellin transform
$\Gamma(z) / (z - \nu)$ at $z$. -/
theorem hasMellin_cpow_neg_mul_upperIncompleteGamma {ν z : ℂ}
    (hz : 0 < z.re) (hzν : 0 < (z - ν).re) :
    HasMellin (fun x : ℝ ↦ (x : ℂ) ^ (-ν) * upperIncompleteGamma ν (x : ℂ)) z
      (Complex.Gamma z / (z - ν)) := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 < q.2}
  have hS_open : IsOpen S := isOpen_lt continuous_fst continuous_snd
  let F : ℝ × ℝ → ℂ := fun p ↦
    Set.indicator S
      (fun q ↦ (q.1 : ℂ) ^ (z - ν - 1) * (q.2 : ℂ) ^ (ν - 1) * Complex.exp (-q.2)) p
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) := by
    rw [Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
    have hopen : IsOpen ((Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ∩ S) :=
      (isOpen_Ioi.prod isOpen_Ioi).inter hS_open
    have hcont : ContinuousOn
        (fun q : ℝ × ℝ ↦ (q.1 : ℂ) ^ (z - ν - 1) * (q.2 : ℂ) ^ (ν - 1) * Complex.exp (-q.2))
        ((Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ∩ S) := by
      intro p hp
      have hx0 : 0 < p.1 := hp.1.1
      have ht0 : 0 < p.2 := hp.1.2
      exact (((Complex.continuousAt_ofReal_cpow_const p.1 (z - ν - 1) (Or.inr hx0.ne')).comp
        continuousAt_fst).mul
        ((Complex.continuousAt_ofReal_cpow_const p.2 (ν - 1) (Or.inr ht0.ne')).comp
          continuousAt_snd) |>.mul
        ((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).continuousAt.comp
          continuousAt_snd)).continuousWithinAt
    have hind : AEStronglyMeasurable
        (fun q : ℝ × ℝ ↦ (q.1 : ℂ) ^ (z - ν - 1) * (q.2 : ℂ) ^ (ν - 1) * Complex.exp (-q.2))
        ((volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))).restrict S) := by
      rw [Measure.restrict_restrict hS_open.measurableSet, Set.inter_comm]
      exact ContinuousOn.aestronglyMeasurable hcont
        ((measurableSet_Ioi.prod measurableSet_Ioi).inter hS_open.measurableSet)
    exact (aestronglyMeasurable_indicator_iff hS_open.measurableSet).mpr hind
  have hF_int : Integrable F (μ.prod μ) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hslice : (fun x : ℝ ↦ F (x, t)) =
          Set.indicator (Set.Iio t)
            (fun x : ℝ ↦ (x : ℂ) ^ (z - ν - 1) * ((t : ℂ) ^ (ν - 1) * Complex.exp (-t))) := by
        ext x
        by_cases hxt : x < t <;> simp [F, S, hxt, mul_assoc]
      rw [hslice, integrable_indicator_iff measurableSet_Iio]
      have hinter : Set.Iio t ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) t := by
        ext x; simp [and_comm]
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio, hinter]
      have hint_x : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (z - ν - 1)) (Set.Ioc 0 t) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le]
        refine intervalIntegral.intervalIntegrable_cpow' ?_
        rw [Complex.sub_re, Complex.one_re]; linarith
      exact (hint_x.mono_set Set.Ioo_subset_Ioc_self).mul_const _
    · have hnorm_bound : ∀ t ∈ Set.Ioi (0 : ℝ),
          ∫ x : ℝ, ‖F (x, t)‖ ∂μ ≤
            ((z - ν).re)⁻¹ * (t ^ (z.re - 1) * Real.exp (-t)) := by
        intro t ht
        have ht0 : 0 < t := ht
        have hae : (fun x : ℝ ↦ ‖F (x, t)‖) =ᵐ[μ]
            Set.indicator (Set.Iio t)
              (fun x : ℝ ↦ x ^ ((z - ν).re - 1) * (t ^ (ν.re - 1) * Real.exp (-t))) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 < x := hx
          by_cases hxt : x < t
          · have hxtS : (x, t) ∈ S := hxt
            have hxtIio : x ∈ Set.Iio t := hxt
            simp only [F, hxtS, hxtIio, Set.indicator_of_mem, norm_mul]
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
              Complex.sub_re (z - ν) 1, Complex.sub_re ν 1, Complex.one_re,
              ← Complex.ofReal_neg, Complex.norm_exp_ofReal, mul_assoc]
          · simp [F, S, hxt]
        rw [MeasureTheory.integral_congr_ae hae,
          MeasureTheory.integral_indicator measurableSet_Iio,
          Measure.restrict_restrict measurableSet_Iio,
          show Set.Iio t ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) t by ext x; simp [and_comm],
          MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
          MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le ht0.le,
          integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow (by linarith),
          sub_zero, div_eq_inv_mul, mul_assoc, ← mul_assoc (t ^ (z - ν).re),
          ← Real.rpow_add ht0]
        have hexp : (z - ν).re + (ν.re - 1) = z.re - 1 := by
          rw [Complex.sub_re]; ring
        rw [hexp]
      refine ((integrableOn_rpow_mul_exp_neg_Ioi_zero hz).const_mul ((z - ν).re)⁻¹).mono'
        (MeasureTheory.AEStronglyMeasurable.integral_prod_right'
          (hF_meas.norm.comp_quasiMeasurePreserving
            (MeasureTheory.Measure.measurePreserving_swap
              (μ := μ) (ν := μ)).quasiMeasurePreserving))
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hnorm_bound t ht
  have hinner_x : ∀ x ∈ Set.Ioi (0 : ℝ),
      ∫ t : ℝ, F (x, t) ∂μ =
        (x : ℂ) ^ (z - 1) * ((x : ℂ) ^ (-ν) * upperIncompleteGamma ν (x : ℂ)) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hslice : (fun t : ℝ ↦ F (x, t)) =
        Set.indicator (Set.Ioi x)
          (fun t : ℝ ↦ (x : ℂ) ^ (z - ν - 1) * ((t : ℂ) ^ (ν - 1) * Complex.exp (-t))) := by
      ext t
      by_cases hxt : x < t <;> simp [F, S, hxt, mul_assoc]
    rw [hslice, MeasureTheory.integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hx0.le),
      MeasureTheory.integral_const_mul, ← upperIncompleteGamma_ofReal_eq_integral ν hx0]
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have hpow : (x : ℂ) ^ (z - ν - 1) = (x : ℂ) ^ (z - 1) * (x : ℂ) ^ (-ν) := by
      rw [← Complex.cpow_add _ _ hx_ne]; congr 1; ring
    rw [hpow, mul_assoc]
  have hinner_t : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∫ x : ℝ, F (x, t) ∂μ =
        (z - ν)⁻¹ * ((t : ℂ) ^ (z - 1) * Complex.exp (-t)) := by
    intro t ht
    have ht0 : 0 < t := ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hzν_ne : z - ν ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hzν
      exact lt_irrefl 0 hzν
    have hslice : (fun x : ℝ ↦ F (x, t)) =
        Set.indicator (Set.Iio t)
          (fun x : ℝ ↦ (x : ℂ) ^ (z - ν - 1) * ((t : ℂ) ^ (ν - 1) * Complex.exp (-t))) := by
      ext x
      by_cases hxt : x < t <;> simp [F, S, hxt, mul_assoc]
    rw [hslice, MeasureTheory.integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio,
      show Set.Iio t ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) t by ext x; simp [and_comm],
      MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le ht0.le,
      integral_cpow (Or.inl (by rw [Complex.sub_re, Complex.one_re]; linarith)),
      sub_add_cancel, Complex.ofReal_zero, Complex.zero_cpow hzν_ne, sub_zero,
      div_eq_inv_mul, mul_assoc, ← mul_assoc ((t : ℂ) ^ (z - ν)),
      ← Complex.cpow_add _ _ ht_ne]
    congr 2; ring_nf
  have hswap := MeasureTheory.integral_integral_swap (f := fun x t ↦ F (x, t)) hF_int
  have hLHS : ∫ x : ℝ, ∫ t : ℝ, F (x, t) ∂μ ∂μ =
      mellin (fun x : ℝ ↦ (x : ℂ) ^ (-ν) * upperIncompleteGamma ν (x : ℂ)) z := by
    rw [mellin]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [hinner_x x hx, smul_eq_mul]
  have hRHS : ∫ t : ℝ, ∫ x : ℝ, F (x, t) ∂μ ∂μ = Complex.Gamma z / (z - ν) := by
    calc ∫ t : ℝ, ∫ x : ℝ, F (x, t) ∂μ ∂μ
        = ∫ t : ℝ, (z - ν)⁻¹ * ((t : ℂ) ^ (z - 1) * Complex.exp (-t)) ∂μ :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hinner_t
      _ = (z - ν)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * Complex.exp (-t) :=
          MeasureTheory.integral_const_mul _ _
      _ = (z - ν)⁻¹ * Complex.Gamma z := by
          rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral]
          congr 1
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]
      _ = Complex.Gamma z / (z - ν) := by rw [div_eq_mul_inv, mul_comm]
  have hconv : MellinConvergent
      (fun x : ℝ ↦ (x : ℂ) ^ (-ν) * upperIncompleteGamma ν (x : ℂ)) z := by
    refine MeasureTheory.IntegrableOn.congr_fun hF_int.integral_prod_left
      (fun x hx ↦ ?_) measurableSet_Ioi
    rw [hinner_x x hx, smul_eq_mul]
  exact ⟨hconv, by rw [← hLHS, hswap, hRHS]⟩

/-- Value form of Gradshteyn--Ryzhik 6.455.1. -/
theorem mellin_cpow_neg_mul_upperIncompleteGamma {ν z : ℂ}
    (hz : 0 < z.re) (hzν : 0 < (z - ν).re) :
    mellin (fun x : ℝ ↦ (x : ℂ) ^ (-ν) * upperIncompleteGamma ν (x : ℂ)) z =
      Complex.Gamma z / (z - ν) :=
  (hasMellin_cpow_neg_mul_upperIncompleteGamma hz hzν).2

/-! ### 3. Repaired Oberhettinger 5.26 Mellin Transform of `e ^ x * Γ(ν, x)` and Counterexample -/

private lemma ofReal_div_cpow_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    ((a / b : ℝ) : ℂ) ^ w = (a : ℂ) ^ w * (b : ℂ) ^ (-w) := by
  have hab : 0 < a / b := div_pos ha hb
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hab.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'),
    ← Complex.ofReal_log hab.le, ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le,
    Real.log_div ha.ne' hb.ne', Complex.ofReal_sub, ← Complex.exp_add]
  congr 1; ring

private lemma exp_mul_upperIncompleteGamma_ofReal_eq_integral {ν : ℂ}
    {x : ℝ} (hx : 0 < x) :
    Complex.exp (x : ℂ) * upperIncompleteGamma ν (x : ℂ) =
      ∫ t in Set.Ioi (0 : ℝ), ((x : ℂ) + (t : ℂ)) ^ (ν - 1) * Complex.exp (-t) := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [upperIncompleteGamma_of_ne_zero ν hx_ne,
    upperIncompleteGammaLog_eq_ray_integral ν (by
      rw [Complex.log_im, Complex.arg_ofReal_of_nonneg hx.le, abs_zero]
      exact Real.pi_div_two_pos),
    Complex.exp_log hx_ne, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  calc Complex.exp (x : ℂ) * (((x : ℂ) + (t : ℂ)) ^ (ν - 1) * Complex.exp (-((x : ℂ) + (t : ℂ))))
      = ((x : ℂ) + (t : ℂ)) ^ (ν - 1) *
          (Complex.exp (x : ℂ) * Complex.exp (-((x : ℂ) + (t : ℂ)))) := by ring
    _ = ((x : ℂ) + (t : ℂ)) ^ (ν - 1) *
          Complex.exp ((x : ℂ) + -((x : ℂ) + (t : ℂ))) := by rw [← Complex.exp_add]
    _ = ((x : ℂ) + (t : ℂ)) ^ (ν - 1) * Complex.exp (-t) := by
          congr 2; ring

/-- Repaired Oberhettinger 5.26 (`arXiv:2312.03261v1`, Example 3, line 469):
for $\max(0, -\mathrm{Re}\,\nu) < \mathrm{Re}\,z < 1 - \mathrm{Re}\,\nu$, the function
$x \mapsto e^x \Gamma(\nu, x)$ has Mellin transform
$\frac{\pi \Gamma(z)}{\Gamma(1 - \nu)\sin(\pi(\nu + z))}$ at $z$. -/
theorem hasMellin_exp_mul_upperIncompleteGamma {ν z : ℂ}
    (hz : max 0 (-ν.re) < z.re) (hz1 : z.re < 1 - ν.re) :
    HasMellin (fun x : ℝ ↦ Complex.exp (x : ℂ) * upperIncompleteGamma ν (x : ℂ)) z
      (Real.pi * Complex.Gamma z / (Complex.Gamma (1 - ν) * Complex.sin (Real.pi * (ν + z)))) := by
  have hz_pos : 0 < z.re := (le_max_left 0 (-ν.re)).trans_lt hz
  have hnegν_lt : -ν.re < z.re := (le_max_right 0 (-ν.re)).trans_lt hz
  have hzν_pos : 0 < (z + ν).re := by rw [Complex.add_re]; linarith
  have h1zν_pos : 0 < (1 - z - ν).re := by
    rw [Complex.sub_re, Complex.sub_re, Complex.one_re]; linarith
  let μ_s := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let μ_u := volume.restrict (Set.Ioi (0 : ℝ))
  let G : ℝ × ℝ → ℂ := fun p ↦
    ((p.1 : ℂ) ^ (z - 1) * (1 - (p.1 : ℂ)) ^ ((1 - z - ν) - 1)) *
      ((p.2 : ℂ) ^ ((z + ν) - 1) * Complex.exp (-p.2))
  have hG_int : Integrable G (μ_s.prod μ_u) := by
    have h1 :
        Integrable (fun s : ℝ ↦ (s : ℂ) ^ (z - 1) * (1 - (s : ℂ)) ^ ((1 - z - ν) - 1)) μ_s := by
      have hb := Complex.betaIntegral_convergent hz_pos h1zν_pos
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hb
      exact hb.mono_set Set.Ioo_subset_Ioc_self
    have h2 : Integrable (fun u : ℝ ↦ (u : ℂ) ^ ((z + ν) - 1) * Complex.exp (-u)) μ_u :=
      integrableOn_cpow_mul_exp_neg_Ioi_of_re_pos hzν_pos le_rfl
    exact h1.mul_prod h2
  have hinner_u : ∀ u ∈ Set.Ioi (0 : ℝ),
      ∫ s : ℝ, G (s, u) ∂μ_s =
        ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (z - 1) * (((x : ℂ) + (u : ℂ)) ^ (ν - 1) * Complex.exp (-u)) := by
    intro u hu
    have hu0 : 0 < u := hu
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    let phi : ℝ → ℝ := fun s ↦ s * u / (1 - s)
    let phi' : ℝ → ℝ := fun s ↦ u / (1 - s) ^ 2
    let psi : ℝ → ℂ := fun x ↦
      (x : ℂ) ^ (z - 1) * (((x : ℂ) + (u : ℂ)) ^ (ν - 1) * Complex.exp (-u))
    have hphi_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt phi (phi' s) (Set.Ioo 0 1) s := by
      intro s hs
      have h1s : 1 - s ≠ 0 := by linarith [hs.2]
      have hd1 : HasDerivAt (fun t : ℝ ↦ t * u) (1 * u) s := (hasDerivAt_id s).mul_const u
      have hd2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := (hasDerivAt_id s).const_sub 1
      have hquot := hd1.div hd2 h1s
      refine hquot.hasDerivWithinAt.congr_deriv ?_
      dsimp [phi']; field_simp [h1s]; ring
    have hphi_inj : Set.InjOn phi (Set.Ioo (0 : ℝ) 1) := by
      intro s₁ hs₁ s₂ hs₂ h
      have h1 : 0 < 1 - s₁ := by linarith [hs₁.2]
      have h2 : 0 < 1 - s₂ := by linarith [hs₂.2]
      dsimp [phi] at h
      rw [div_eq_div_iff h1.ne' h2.ne'] at h
      nlinarith
    have hphi_image : phi '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
      ext x
      simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
      constructor
      · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
        exact div_pos (mul_pos hs0 hu0) (by linarith)
      · intro hx0
        refine ⟨x / (x + u), ⟨div_pos hx0 (by linarith), ?_⟩, ?_⟩
        · rw [div_lt_one (by linarith)]; linarith
        · have hxu : x + u ≠ 0 := by linarith
          have h1 : 1 - x / (x + u) = u / (x + u) := by field_simp [hxu]; ring
          dsimp [phi]; rw [h1]; field_simp [hxu, hu0.ne']
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hphi_deriv hphi_inj psi
    rw [hphi_image] at hcov
    change (∫ s in Set.Ioo (0 : ℝ) 1, G (s, u)) = ∫ x in Set.Ioi (0 : ℝ), psi x
    rw [hcov]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    obtain ⟨hs0, hs1⟩ := hs
    have h1s0 : 0 < 1 - s := by linarith
    have h1s_ne : ((1 - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1s0.ne'
    have hphi'_pos : 0 < phi' s := div_pos hu0 (sq_pos_of_pos h1s0)
    rw [abs_of_pos hphi'_pos, Complex.real_smul]
    dsimp [G, psi, phi, phi']
    have hsum : ((s * u / (1 - s) : ℝ) : ℂ) + (u : ℂ) = (u : ℂ) / ((1 - s : ℝ) : ℂ) := by
      have h1s_ne' : (1 : ℂ) - (s : ℂ) ≠ 0 := by exact_mod_cast h1s_ne
      push_cast; field_simp [h1s_ne']; ring
    rw [hsum]
    have hp1 : ((s * u / (1 - s) : ℝ) : ℂ) ^ (z - 1) =
        (s : ℂ) ^ (z - 1) * (u : ℂ) ^ (z - 1) * ((1 - s : ℝ) : ℂ) ^ (-(z - 1)) := by
      rw [ofReal_div_cpow_of_pos (mul_pos hs0 hu0) h1s0, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hs0.le hu0.le]
    have hp2 : ((u : ℂ) / ((1 - s : ℝ) : ℂ)) ^ (ν - 1) =
        (u : ℂ) ^ (ν - 1) * ((1 - s : ℝ) : ℂ) ^ (-(ν - 1)) := by
      rw [← Complex.ofReal_div]
      exact ofReal_div_cpow_of_pos hu0 h1s0 (ν - 1)
    have hp3 : ((u / (1 - s) ^ 2 : ℝ) : ℂ) =
        (u : ℂ) * ((1 - s : ℝ) : ℂ) ^ (-2 : ℂ) := by
      push_cast
      rw [div_eq_mul_inv, show (-2 : ℂ) = -(2 : ℕ) by norm_num, Complex.cpow_neg,
        Complex.cpow_natCast]
    rw [hp1, hp2, hp3]
    have hu_comb : (u : ℂ) * ((u : ℂ) ^ (z - 1) * (u : ℂ) ^ (ν - 1)) = (u : ℂ) ^ (z + ν - 1) := by
      conv_lhs => arg 1; rw [← Complex.cpow_one (u : ℂ)]
      rw [← Complex.cpow_add _ _ hu_ne, ← Complex.cpow_add _ _ hu_ne]; congr 1; ring
    have h1s_comb : ((1 - s : ℝ) : ℂ) ^ (-2 : ℂ) *
        (((1 - s : ℝ) : ℂ) ^ (-(z - 1)) * ((1 - s : ℝ) : ℂ) ^ (-(ν - 1))) =
        (1 - (s : ℂ)) ^ (1 - z - ν - 1) := by
      rw [← Complex.cpow_add _ _ h1s_ne, ← Complex.cpow_add _ _ h1s_ne, Complex.ofReal_sub,
        Complex.ofReal_one]
      congr 1; ring
    calc (s : ℂ) ^ (z - 1) * (1 - (s : ℂ)) ^ (1 - z - ν - 1) *
            ((u : ℂ) ^ (z + ν - 1) * Complex.exp (-u))
        = (s : ℂ) ^ (z - 1) *
            (((1 - s : ℝ) : ℂ) ^ (-2 : ℂ) *
              (((1 - s : ℝ) : ℂ) ^ (-(z - 1)) * ((1 - s : ℝ) : ℂ) ^ (-(ν - 1)))) *
            ((u : ℂ) * ((u : ℂ) ^ (z - 1) * (u : ℂ) ^ (ν - 1)) * Complex.exp (-u)) := by
              rw [hu_comb, h1s_comb]
      _ = ((u : ℂ) * ((1 - s : ℝ) : ℂ) ^ (-2 : ℂ)) *
            ((s : ℂ) ^ (z - 1) * (u : ℂ) ^ (z - 1) * ((1 - s : ℝ) : ℂ) ^ (-(z - 1)) *
              ((u : ℂ) ^ (ν - 1) * ((1 - s : ℝ) : ℂ) ^ (-(ν - 1)) * Complex.exp (-u))) := by
              ring
  let H : ℝ × ℝ → ℂ := fun p ↦
    (p.1 : ℂ) ^ (z - 1) * (((p.1 : ℂ) + (p.2 : ℂ)) ^ (ν - 1) * Complex.exp (-p.2))
  have hH_meas : AEStronglyMeasurable H (μ_u.prod μ_u) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable (fun p hp ↦ ?_)
      (measurableSet_Ioi.prod measurableSet_Ioi)
    have hx0 : 0 < p.1 := hp.1
    have hu0 : 0 < p.2 := hp.2
    have hslit : (p.1 : ℂ) + (p.2 : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr
        (Or.inl (by rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]; linarith))
    have hc1 : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 : ℂ)) p :=
      Complex.continuous_ofReal.continuousAt.comp continuousAt_fst
    have hc2 : ContinuousAt (fun q : ℝ × ℝ ↦ (q.2 : ℂ)) p :=
      Complex.continuous_ofReal.continuousAt.comp continuousAt_snd
    exact ((hc1.cpow continuousAt_const (Complex.ofReal_mem_slitPlane.mpr hx0)).mul
      (((hc1.add hc2).cpow continuousAt_const hslit).mul
        (Complex.continuous_exp.continuousAt.comp hc2.neg))).continuousWithinAt
  have hH_int : Integrable H (μ_u.prod μ_u) := by
    refine ⟨hH_meas, ?_⟩
    rw [HasFiniteIntegral,
      MeasureTheory.lintegral_prod _ hH_meas.eNorm,
      MeasureTheory.lintegral_lintegral_swap hH_meas.eNorm]
    have hslice_enorm : ∀ u ∈ Set.Ioi (0 : ℝ),
        ∫⁻ x : ℝ, ‖H (x, u)‖ₑ ∂μ_u = ∫⁻ s : ℝ, ‖G (s, u)‖ₑ ∂μ_s := by
      intro u hu
      have hu0 : 0 < u := hu
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
      let phi : ℝ → ℝ := fun s ↦ s * u / (1 - s)
      let phi' : ℝ → ℝ := fun s ↦ u / (1 - s) ^ 2
      have hphi_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt phi (phi' s) (Set.Ioo 0 1) s := by
        intro s hs
        have h1s : 1 - s ≠ 0 := by linarith [hs.2]
        have hquot := ((hasDerivAt_id s).mul_const u).div ((hasDerivAt_id s).const_sub 1) h1s
        refine hquot.hasDerivWithinAt.congr_deriv ?_
        dsimp [phi']; field_simp [h1s]; ring
      have hphi_inj : Set.InjOn phi (Set.Ioo (0 : ℝ) 1) := by
        intro s₁ hs₁ s₂ hs₂ h
        have h1 : 0 < 1 - s₁ := by linarith [hs₁.2]
        have h2 : 0 < 1 - s₂ := by linarith [hs₂.2]
        dsimp [phi] at h
        rw [div_eq_div_iff h1.ne' h2.ne'] at h
        nlinarith
      have hphi_image : phi '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
        ext x
        simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
        constructor
        · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
          exact div_pos (mul_pos hs0 hu0) (by linarith)
        · intro hx0
          refine ⟨x / (x + u), ⟨div_pos hx0 (by linarith), ?_⟩, ?_⟩
          · rw [div_lt_one (by linarith)]; linarith
          · have hxu : x + u ≠ 0 := by linarith
            have h1 : 1 - x / (x + u) = u / (x + u) := by field_simp [hxu]; ring
            dsimp [phi]; rw [h1]; field_simp [hxu, hu0.ne']
      have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
        measurableSet_Ioo hphi_deriv hphi_inj (fun x : ℝ ↦ ‖H (x, u)‖ₑ)
      rw [hphi_image] at hcov
      change (∫⁻ x in Set.Ioi (0 : ℝ), ‖H (x, u)‖ₑ) = ∫⁻ s in Set.Ioo (0 : ℝ) 1, ‖G (s, u)‖ₑ
      rw [hcov]
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ ?_)
      obtain ⟨hs0, hs1⟩ := hs
      have h1s0 : 0 < 1 - s := by linarith
      have h1s_ne : ((1 - s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1s0.ne'
      have hphi'_pos : 0 < phi' s := div_pos hu0 (sq_pos_of_pos h1s0)
      rw [abs_of_pos hphi'_pos, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul hphi'_pos.le, ← Real.norm_of_nonneg hphi'_pos.le]
      congr 1
      rw [← Complex.norm_real, ← norm_mul]
      congr 1
      dsimp [G, H, phi, phi']
      have hsum : ((s * u / (1 - s) : ℝ) : ℂ) + (u : ℂ) = (u : ℂ) / ((1 - s : ℝ) : ℂ) := by
        have h1s_ne' : (1 : ℂ) - (s : ℂ) ≠ 0 := by exact_mod_cast h1s_ne
        push_cast; field_simp [h1s_ne']; ring
      rw [hsum]
      have hp1 : ((s * u / (1 - s) : ℝ) : ℂ) ^ (z - 1) =
          (s : ℂ) ^ (z - 1) * (u : ℂ) ^ (z - 1) * ((1 - s : ℝ) : ℂ) ^ (-(z - 1)) := by
        rw [ofReal_div_cpow_of_pos (mul_pos hs0 hu0) h1s0, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg hs0.le hu0.le]
      have hp2 : ((u : ℂ) / ((1 - s : ℝ) : ℂ)) ^ (ν - 1) =
          (u : ℂ) ^ (ν - 1) * ((1 - s : ℝ) : ℂ) ^ (-(ν - 1)) := by
        rw [← Complex.ofReal_div]
        exact ofReal_div_cpow_of_pos hu0 h1s0 (ν - 1)
      have hp3 : ((u / (1 - s) ^ 2 : ℝ) : ℂ) =
          (u : ℂ) * ((1 - s : ℝ) : ℂ) ^ (-2 : ℂ) := by
        push_cast
        rw [div_eq_mul_inv, show (-2 : ℂ) = -(2 : ℕ) by norm_num, Complex.cpow_neg,
          Complex.cpow_natCast]
      rw [hp1, hp2, hp3]
      have hu_comb : (u : ℂ) * ((u : ℂ) ^ (z - 1) * (u : ℂ) ^ (ν - 1)) = (u : ℂ) ^ (z + ν - 1) := by
        conv_lhs => arg 1; rw [← Complex.cpow_one (u : ℂ)]
        rw [← Complex.cpow_add _ _ hu_ne, ← Complex.cpow_add _ _ hu_ne]; congr 1; ring
      have h1s_comb : ((1 - s : ℝ) : ℂ) ^ (-2 : ℂ) *
          (((1 - s : ℝ) : ℂ) ^ (-(z - 1)) * ((1 - s : ℝ) : ℂ) ^ (-(ν - 1))) =
          (1 - (s : ℂ)) ^ (1 - z - ν - 1) := by
        rw [← Complex.cpow_add _ _ h1s_ne, ← Complex.cpow_add _ _ h1s_ne, Complex.ofReal_sub,
          Complex.ofReal_one]
        congr 1; ring
      calc ((u : ℂ) * ((1 - s : ℝ) : ℂ) ^ (-2 : ℂ)) *
            ((s : ℂ) ^ (z - 1) * (u : ℂ) ^ (z - 1) * ((1 - s : ℝ) : ℂ) ^ (-(z - 1)) *
              ((u : ℂ) ^ (ν - 1) * ((1 - s : ℝ) : ℂ) ^ (-(ν - 1)) * Complex.exp (-u)))
          = (s : ℂ) ^ (z - 1) *
              (((1 - s : ℝ) : ℂ) ^ (-2 : ℂ) *
                (((1 - s : ℝ) : ℂ) ^ (-(z - 1)) * ((1 - s : ℝ) : ℂ) ^ (-(ν - 1)))) *
              ((u : ℂ) * ((u : ℂ) ^ (z - 1) * (u : ℂ) ^ (ν - 1)) * Complex.exp (-u)) := by ring
        _ = (s : ℂ) ^ (z - 1) * (1 - (s : ℂ)) ^ (1 - z - ν - 1) *
              ((u : ℂ) ^ (z + ν - 1) * Complex.exp (-u)) := by rw [hu_comb, h1s_comb]
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hslice_enorm]
    change ∫⁻ u, (∫⁻ s, ‖G (s, u)‖ₑ ∂μ_s) ∂μ_u < ⊤
    rw [← MeasureTheory.lintegral_lintegral_swap hG_int.aestronglyMeasurable.eNorm,
      ← MeasureTheory.lintegral_prod _ hG_int.aestronglyMeasurable.eNorm]
    exact hG_int.2
  have hinner_x : ∀ x ∈ Set.Ioi (0 : ℝ),
      ∫ u : ℝ, H (x, u) ∂μ_u =
        (x : ℂ) ^ (z - 1) * (Complex.exp (x : ℂ) * upperIncompleteGamma ν (x : ℂ)) := by
    intro x hx
    dsimp [H]
    rw [MeasureTheory.integral_const_mul, exp_mul_upperIncompleteGamma_ofReal_eq_integral hx]
  have hswap := MeasureTheory.integral_integral_swap (f := fun x u ↦ H (x, u)) hH_int
  have hLHS : ∫ x : ℝ, ∫ u : ℝ, H (x, u) ∂μ_u ∂μ_u =
      mellin (fun x : ℝ ↦ Complex.exp (x : ℂ) * upperIncompleteGamma ν (x : ℂ)) z := by
    rw [mellin]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [hinner_x x hx, smul_eq_mul]
  have hRHS_eq : ∫ u : ℝ, ∫ x : ℝ, H (x, u) ∂μ_u ∂μ_u =
      ∫ u : ℝ, ∫ s : ℝ, G (s, u) ∂μ_s ∂μ_u :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ (hinner_u u hu).symm
  have hG_prod : ∫ u : ℝ, ∫ s : ℝ, G (s, u) ∂μ_s ∂μ_u =
      Complex.betaIntegral z (1 - z - ν) * Complex.Gamma (z + ν) := by
    rw [← MeasureTheory.integral_integral_swap (f := fun s u ↦ G (s, u)) hG_int,
      ← MeasureTheory.integral_prod (f := G) hG_int,
      MeasureTheory.integral_prod_mul
        (f := fun s : ℝ ↦ (s : ℂ) ^ (z - 1) * (1 - (s : ℂ)) ^ ((1 - z - ν) - 1))
        (g := fun u : ℝ ↦ (u : ℂ) ^ ((z + ν) - 1) * Complex.exp (-u))]
    congr 1
    · rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
        ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
    · rw [Complex.Gamma_eq_integral hzν_pos, Complex.GammaIntegral]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]
  have hbeta_gamma : Complex.betaIntegral z (1 - z - ν) * Complex.Gamma (z + ν) =
      Real.pi * Complex.Gamma z / (Complex.Gamma (1 - ν) * Complex.sin (Real.pi * (ν + z))) := by
    have h1ν_ne : Complex.Gamma (1 - ν) ≠ 0 := Complex.Gamma_ne_zero fun n h ↦ by
      have := congr_arg Complex.re h
      rw [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
      linarith [n.cast_nonneg (α := ℝ)]
    have hbg := Complex.Gamma_mul_Gamma_eq_betaIntegral hz_pos h1zν_pos
    rw [show z + (1 - z - ν) = 1 - ν by ring] at hbg
    have hrefl := Complex.Gamma_mul_Gamma_one_sub (ν + z)
    rw [show 1 - (ν + z) = 1 - z - ν by ring] at hrefl
    have hbeta : Complex.betaIntegral z (1 - z - ν) =
        Complex.Gamma z * Complex.Gamma (1 - z - ν) / Complex.Gamma (1 - ν) := by
      rw [eq_div_iff h1ν_ne, mul_comm, hbg]
    rw [hbeta, div_mul_eq_mul_div, mul_assoc, add_comm z ν,
      mul_comm (Complex.Gamma (1 - z - ν)) (Complex.Gamma (ν + z)),
      hrefl, mul_div_assoc, div_div]; ring
  have hconv : MellinConvergent
      (fun x : ℝ ↦ Complex.exp (x : ℂ) * upperIncompleteGamma ν (x : ℂ)) z :=
    MeasureTheory.IntegrableOn.congr_fun hH_int.integral_prod_left
      (fun x hx ↦ by rw [hinner_x x hx, smul_eq_mul]) measurableSet_Ioi
  exact ⟨hconv, by rw [← hLHS, hswap, hRHS_eq, hG_prod, hbeta_gamma]⟩

/-- Value form of repaired Oberhettinger 5.26. -/
theorem mellin_exp_mul_upperIncompleteGamma {ν z : ℂ}
    (hz : max 0 (-ν.re) < z.re) (hz1 : z.re < 1 - ν.re) :
    mellin (fun x : ℝ ↦ Complex.exp (x : ℂ) * upperIncompleteGamma ν (x : ℂ)) z =
      Real.pi * Complex.Gamma z / (Complex.Gamma (1 - ν) * Complex.sin (Real.pi * (ν + z))) :=
  (hasMellin_exp_mul_upperIncompleteGamma hz hz1).2

/-- Divergence counterexample (`arXiv:2312.03261v1`, Example 3, line 469): at $\nu = -1$ and
$z = 1/2$, the paper's unguarded strip condition $0 < \mathrm{Re}(z) < 1 - \mathrm{Re}(\nu)$ holds
($0 < 1/2 < 2$), yet $\mathrm{Re}(z + \nu) = -1/2 < 0$, so $x \mapsto e^x \Gamma(-1, x)$ is not
Mellin-convergent at $z = 1/2$. -/
theorem not_mellinConvergent_exp_mul_upperIncompleteGamma_neg_one_half :
    ¬ MellinConvergent (fun x : ℝ ↦ Complex.exp (x : ℂ) * upperIncompleteGamma (-1) (x : ℂ))
      (1 / 2 : ℂ) := by
  intro hconv
  have hsub : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ ((1 / 2 : ℂ) - 1) •
        (Complex.exp (x : ℂ) * upperIncompleteGamma (-1) (x : ℂ)))
      (Set.Ioc (0 : ℝ) (1 / 2)) :=
    hconv.mono_set Set.Ioc_subset_Ioi_self
  have hnorm_int : IntegrableOn
      (fun x : ℝ ↦ ‖(x : ℂ) ^ ((1 / 2 : ℂ) - 1) •
        (Complex.exp (x : ℂ) * upperIncompleteGamma (-1) (x : ℂ))‖)
      (Set.Ioc (0 : ℝ) (1 / 2)) := hsub.norm
  have hlower : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2),
      (Real.exp (-1) / 2) * (x ^ ((0 : ℝ) - 1) * Real.exp (-x)) ≤
        ‖(x : ℂ) ^ ((1 / 2 : ℂ) - 1) •
          (Complex.exp (x : ℂ) * upperIncompleteGamma (-1) (x : ℂ))‖ := by
    intro x hx
    obtain ⟨hx0, hx_half⟩ := hx
    have hx1 : x ≤ 1 := by linarith
    have hΓ_lower : Real.exp (-1) * (2⁻¹ * x⁻¹) ≤ Real.upperIncompleteGamma (-1) x := by
      rw [Real.upperIncompleteGamma_eq_integral hx0.le]
      have hint := Real.integrableOn_rpow_mul_exp_neg_Ioi (s := -1) hx0
      rw [← Set.Ioc_union_Ioi_eq_Ioi hx1,
        MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hx1))]
      have htail_nonneg : 0 ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ ((-1 : ℝ) - 1) * Real.exp (-t) :=
        MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht ↦
          mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _) (Real.exp_pos _).le
      have hhead : Real.exp (-1) * (x⁻¹ - 1) ≤
          ∫ t in Set.Ioc x 1, t ^ ((-1 : ℝ) - 1) * Real.exp (-t) := by
        calc Real.exp (-1) * (x⁻¹ - 1)
            = Real.exp (-1) * ((1 ^ (-1 : ℝ) - x ^ (-1 : ℝ)) / (-1 : ℝ)) := by
              rw [Real.one_rpow, Real.rpow_neg_one]; field_simp; ring
          _ = Real.exp (-1) * ∫ t in x..1, t ^ ((-1 : ℝ) - 1) := by
              rw [integral_rpow (Or.inr ⟨by norm_num, fun h ↦ by
                rw [Set.uIcc_of_le hx1] at h; linarith [h.1]⟩), sub_add_cancel]
          _ = ∫ t in Set.Ioc x 1, Real.exp (-1) * t ^ ((-1 : ℝ) - 1) := by
              rw [intervalIntegral.integral_of_le hx1, MeasureTheory.integral_const_mul]
          _ ≤ ∫ t in Set.Ioc x 1, t ^ ((-1 : ℝ) - 1) * Real.exp (-t) := by
              refine MeasureTheory.setIntegral_mono_on
                ((hint.mono_set Set.Ioc_subset_Ioi_self).mono'
                  (ContinuousOn.aestronglyMeasurable
                    (fun t ht ↦ continuousWithinAt_const.mul
                      ((Real.continuousAt_rpow_const t ((-1 : ℝ) - 1)
                        (Or.inl (hx0.trans ht.1).ne')).continuousWithinAt))
                    measurableSet_Ioc)
                  (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
                      have ht0 : 0 < t := hx0.trans ht.1
                      have h1 : Real.exp (-1) ≤ Real.exp (-t) :=
                        Real.exp_le_exp.mpr (by linarith [ht.2])
                      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
                        (Real.rpow_nonneg ht0.le _))]
                      nlinarith [Real.rpow_nonneg ht0.le ((-1 : ℝ) - 1)]))
                (hint.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc (fun t ht ↦ ?_)
              have ht0 : 0 < t := hx0.trans ht.1
              have hexp : Real.exp (-1) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
              nlinarith [Real.rpow_nonneg ht0.le ((-1 : ℝ) - 1)]
      have hinv_ge : 2⁻¹ * x⁻¹ ≤ x⁻¹ - 1 := by
        have h2 : (2 : ℝ) ≤ x⁻¹ := by rw [le_inv_comm₀ (by norm_num) hx0]; linarith
        linarith
      calc Real.exp (-1) * (2⁻¹ * x⁻¹)
          ≤ Real.exp (-1) * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left hinv_ge (Real.exp_pos _).le
        _ ≤ ∫ t in Set.Ioc x 1, t ^ ((-1 : ℝ) - 1) * Real.exp (-t) := hhead
        _ ≤ (∫ t in Set.Ioc x 1, t ^ ((-1 : ℝ) - 1) * Real.exp (-t)) +
              ∫ t in Set.Ioi (1 : ℝ), t ^ ((-1 : ℝ) - 1) * Real.exp (-t) :=
            le_add_of_nonneg_right htail_nonneg
    have hΓ_nonneg : 0 ≤ Real.upperIncompleteGamma (-1) x :=
      (mul_pos (Real.exp_pos (-1)) (mul_pos (by norm_num) (inv_pos.mpr hx0))).le.trans hΓ_lower
    rw [smul_eq_mul, ← mul_assoc, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      show ((1 / 2 : ℂ) - 1).re = (-1 / 2 : ℝ) by norm_num, Complex.norm_exp, Complex.ofReal_re,
      show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, upperIncompleteGamma_ofReal (-1) hx0,
      Complex.norm_real, Real.norm_of_nonneg hΓ_nonneg]
    have hexp1 : 1 ≤ Real.exp x := Real.one_le_exp hx0.le
    have hexp_neg1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hrpow_ge : x⁻¹ ≤ x ^ (-1 / 2 : ℝ) * x⁻¹ := by
      have h1 : 1 ≤ x ^ (-1 / 2 : ℝ) := by
        have hpos : x ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hx0.le hx1 (by norm_num)
        have hmul : x ^ (-1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = 1 := by rw [← Real.rpow_add hx0]; norm_num
        nlinarith [Real.rpow_pos_of_pos hx0 (1 / 2 : ℝ)]
      nlinarith [inv_pos.mpr hx0]
    rw [zero_sub, Real.rpow_neg_one]
    calc ((Real.exp (-1) / 2) * x⁻¹) * Real.exp (-x)
        ≤ ((Real.exp (-1) / 2) * x⁻¹) * 1 := by gcongr
      _ ≤ (Real.exp (-1) / 2) * (x ^ (-1 / 2 : ℝ) * x⁻¹) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hrpow_ge (by positivity)
      _ = (x ^ (-1 / 2 : ℝ) * 1) * (Real.exp (-1) * (2⁻¹ * x⁻¹)) := by ring
      _ ≤ (x ^ (-1 / 2 : ℝ) * Real.exp x) * Real.upperIncompleteGamma (-1) x := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (Real.rpow_nonneg hx0.le _))
            hΓ_lower (by positivity) (by positivity)
      _ = x ^ (-1 / 2 : ℝ) * (Real.exp x * Real.upperIncompleteGamma (-1) x) := by ring
  have hhead_int : IntegrableOn (fun x : ℝ ↦ x ^ ((0 : ℝ) - 1) * Real.exp (-x))
      (Set.Ioc (0 : ℝ) (1 / 2)) := by
    have hc_pos : 0 < Real.exp (-1) / 2 := by positivity
    refine (hnorm_int.const_mul (Real.exp (-1) / 2)⁻¹).mono'
      (ContinuousOn.aestronglyMeasurable
        (fun x hx ↦ ((Real.continuousAt_rpow_const x ((0 : ℝ) - 1) (Or.inl hx.1.ne')).mul
          (Real.continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt)
        measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.exp_pos _).le)]
    have hl := hlower x hx
    calc x ^ ((0 : ℝ) - 1) * Real.exp (-x)
        = (Real.exp (-1) / 2)⁻¹ * ((Real.exp (-1) / 2) * (x ^ ((0 : ℝ) - 1) * Real.exp (-x))) := by
          field_simp [hc_pos.ne']
      _ ≤ (Real.exp (-1) / 2)⁻¹ *
            ‖(x : ℂ) ^ ((1 / 2 : ℂ) - 1) •
              (Complex.exp (x : ℂ) * upperIncompleteGamma (-1) (x : ℂ))‖ :=
          mul_le_mul_of_nonneg_left hl (by positivity)
  have htail_int : IntegrableOn (fun x : ℝ ↦ x ^ ((0 : ℝ) - 1) * Real.exp (-x))
      (Set.Ioi (1 / 2 : ℝ)) := Real.integrableOn_rpow_mul_exp_neg_Ioi (s := 0) (by norm_num)
  have hall_int : IntegrableOn (fun x : ℝ ↦ x ^ ((0 : ℝ) - 1) * Real.exp (-x)) (Ioi (0 : ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact hhead_int.union htail_int
  exact Real.not_integrableOn_rpow_mul_exp_neg_Ioi_zero le_rfl hall_int

end Papers.arxiv_2312_03261
