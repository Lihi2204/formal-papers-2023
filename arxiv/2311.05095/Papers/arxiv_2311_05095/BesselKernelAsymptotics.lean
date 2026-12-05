module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Fischbacher, Fritz Gesztesy,
   Roger Nichols, "A Bessel Analog of the Riesz Composition Formula", arXiv:2311.05095,
   https://arxiv.org/abs/2311.05095. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05095.BesselKernel

import PaperLib.Analysis.SpecialFunctions.MultipleFresnel.WeberAsymptotics
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Large- and Small-Argument Asymptotics of the Bessel Potential Kernel

This module formalizes the large- and small-argument asymptotic expansions of the complex-order
Macdonald function `macdonaldK` and the Bessel potential kernel `besselPotentialKernel` from
Section 2 of Christoph Fischbacher, Fritz Gesztesy, and Roger Nichols, *"A Bessel Analog of the
Riesz Composition Formula"* (`arXiv:2311.05095v1`, `main.tex`).

## Main declarations

* **Large-argument asymptotics**: `besselLargeArgConst`,
  `tendsto_cpow_half_mul_cexp_mul_macdonaldK`, `besselPotentialKernel_largeArg_tendsto`, and
  `besselPotentialKernel_largeArg_tendsto_cocompact`.
* **Small-argument asymptotics**: `besselSmallArgConst`,
  `tendsto_cpow_mul_macdonaldK_nhdsGT_zero`, `isBigO_macdonaldK_zero_add_log_nhdsGT_zero`,
  `tendsto_macdonaldK_zero_div_neg_log_nhdsGT_zero`, `norm_macdonaldK_pure_imag_le`,
  `besselPotentialKernel_smallArg_re_lt`, `besselPotentialKernel_smallArg_eq`,
  `norm_besselPotentialKernel_le_of_re_eq_im_ne`, `besselPotentialKernel_smallArg_re_eq_im_ne`,
  `besselPotentialKernel_smallArg_re_gt`, and the `α = n / 2` counterexample
  `besselPotentialKernel_ne_printed_smallArg_225`.

## Source correspondence

All references are to `main.tex` (`arXiv:2311.05095v1`):

* Equations `(2.16)`–`(2.17)` (lines 563–577): `besselLargeArgConst*`,
  `besselPotentialKernel_largeArg_tendsto*`.
* Equations `(2.18)`–`(2.20)` (lines 578–605): `besselSmallArgConst*`,
  `tendsto_cpow_mul_macdonaldK_nhdsGT_zero`, `tendsto_macdonaldK_zero_div_neg_log_nhdsGT_zero`,
  `besselPotentialKernel_smallArg_*`.

## Formalization notes

* Equations `(2.19)`–`(2.20)` constant at `α = n / 2` (`arXiv:2311.05095v1`,
  `main.tex` line 600): prints `-π^{-n/2} 2^{1-n} Γ(n/2)`
  instead of `-π^{-n/2} 2^{1-n} Γ(n/2)^{-1}`; repaired in `besselSmallArgConst` and
  `besselPotentialKernel_smallArg_eq`, and witnessed by
  `besselPotentialKernel_ne_printed_smallArg_225`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Asymptotics
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2311_05095

/-! ### Shared complex power and elementary integral helpers -/

private lemma mul_cpow_ofReal_pos' {w : ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) (s : ℂ) :
    (w * (r : ℂ)) ^ s = w ^ s * (r : ℂ) ^ s := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hw hrC), Complex.cpow_def_of_ne_zero hw,
    Complex.cpow_def_of_ne_zero hrC, Complex.log_mul_ofReal r hr w hw, ← Complex.ofReal_log hr.le,
    add_mul, Complex.exp_add, mul_comm]

private lemma ofReal_mul_cpow' {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) (s : ℂ) :
    ((r : ℂ) * w) ^ s = (r : ℂ) ^ s * w ^ s := by
  rw [mul_comm, mul_cpow_ofReal_pos' hw hr s, mul_comm]

private lemma cpow_half_cpow' {w : ℂ} (hw : w ∈ Complex.slitPlane) (s : ℂ) :
    (w ^ (1 / 2 : ℂ)) ^ s = w ^ ((1 / 2 : ℂ) * s) := by
  have him : |w.arg / 2| < Real.pi / 2 := by
    have h1 := (Complex.arg_mem_Ioc w).1
    have h2 := lt_of_le_of_ne (Complex.arg_mem_Ioc w).2 (Complex.slitPlane_arg_ne_pi hw)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hlog : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]; ring
  rw [Complex.cpow_mul s (by rw [hlog]; linarith [(abs_lt.mp him).1, Real.pi_pos])
    (by rw [hlog]; linarith [(abs_lt.mp him).2, Real.pi_pos])]

private lemma two_mul_pi_rpow_split (n : ℕ) :
    (((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
      (2 : ℂ) ^ (-(n : ℂ) / 2) * (Real.pi : ℂ) ^ (-(n : ℂ) / 2) := by
  rw [Real.mul_rpow zero_le_two Real.pi_pos.le, Complex.ofReal_mul,
    Complex.ofReal_cpow zero_le_two, Complex.ofReal_cpow Real.pi_pos.le]
  push_cast; rfl

private lemma norm_complex_cosh_le' (w : ℂ) : ‖Complex.cosh w‖ ≤ Real.cosh w.re := by
  rw [Complex.cosh, Real.cosh_eq, norm_div, Complex.norm_two]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  calc ‖Complex.exp w + Complex.exp (-w)‖ ≤ ‖Complex.exp w‖ + ‖Complex.exp (-w)‖ := norm_add_le _ _
    _ = Real.exp w.re + Real.exp (-w.re) := by simp [Complex.norm_exp]

private lemma integrableOn_macdonaldK' (ν : ℂ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.cosh (ν * (t : ℂ)))
      (Ioi 0) := by
  refine (Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν.re hζ).mono'
    ((by fun_prop : Continuous _).aestronglyMeasurable.restrict) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, Complex.norm_exp, show (-ζ * (Real.cosh t : ℂ)).re = -ζ.re * Real.cosh t by simp]
  exact mul_le_mul_of_nonneg_left (by simpa using norm_complex_cosh_le' (ν * (t : ℂ)))
    (Real.exp_pos _).le

private lemma cosh_sub_quad_bounds' (s : ℝ) :
    0 ≤ Real.cosh s - 1 - s ^ 2 / 2 ∧ Real.cosh s - 1 - s ^ 2 / 2 ≤ s ^ 4 * Real.cosh s := by
  have htail : HasSum (fun k : ℕ ↦ s ^ (2 * (k + 2)) / ((2 * (k + 2)).factorial : ℝ))
      (Real.cosh s - (1 + s ^ 2 / 2)) := by
    have h := (hasSum_nat_add_iff' 2).mpr (Real.hasSum_cosh s)
    simpa [Finset.sum_range_succ, Nat.factorial] using h
  have hev : ∀ j : ℕ, 0 ≤ s ^ (2 * j) := fun j ↦ by rw [pow_mul]; positivity
  refine ⟨by linarith [htail.nonneg fun k ↦ div_nonneg (hev (k + 2)) (by positivity)], ?_⟩
  have hle : Real.cosh s - (1 + s ^ 2 / 2) ≤ s ^ 4 * Real.cosh s := by
    refine hasSum_le (fun k ↦ ?_) htail ((Real.hasSum_cosh s).mul_left (s ^ 4))
    have hpow : s ^ (2 * (k + 2)) = s ^ 4 * s ^ (2 * k) := by rw [← pow_add]; congr 1; omega
    have hfac : ((2 * k).factorial : ℝ) ≤ ((2 * (k + 2)).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    rw [hpow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (hev k) (by positivity) hfac) (by positivity)
  linarith

private lemma cosh_le_exp_abs' (s : ℝ) : Real.cosh s ≤ Real.exp |s| := by
  rw [Real.cosh_eq]
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]; linarith [Real.exp_le_exp.mpr (by linarith : -s ≤ s)]
  · rw [abs_of_neg hs]; linarith [Real.exp_le_exp.mpr (by linarith : s ≤ -s)]

private lemma integrableOn_exp_neg_mul_rpow_Ioi' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-b * u) * u ^ (a - 1)) (Ioi 0) := by
  have hcomp : IntegrableOn (fun u : ℝ ↦ Real.exp (-(b * u)) * (b * u) ^ (a - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (f := fun v : ℝ ↦ Real.exp (-v) * v ^ (a - 1))
      (c := 0) hb).mpr (by simpa using Real.GammaIntegral_convergent ha)
  refine IntegrableOn.congr_fun (hcomp.const_mul (b ^ (-(a - 1)))) (fun u hu ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow hb.le (mem_Ioi.mp hu).le, neg_mul]
  have hbr : b ^ (-(a - 1)) * b ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
  linear_combination Real.exp (-(b * u)) * u ^ (a - 1) * hbr

private lemma integrableOn_exp_neg_mul_Ioi' {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-b * t)) (Ioi 0) := by
  simpa using integrableOn_exp_neg_mul_rpow_Ioi' zero_lt_one hb

private lemma integral_exp_neg_mul_Ioi' {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-b * t) = b⁻¹ := by
  simpa [Real.Gamma_one] using Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hb

private lemma nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h⟩⟩

/-! ### 1. Large-Argument Asymptotics `(2.16)` -/

section LargeArg

/-- Large-argument asymptotic prefactor `c_{α,n} = 2^{(1 - n - 2α)/2} π^{(1 - n)/2} Γ(α)^{-1}`. -/
def besselLargeArgConst (α : ℂ) (n : ℕ) : ℂ :=
  (2 : ℂ) ^ ((1 - (n : ℂ) - 2 * α) / 2) * (Real.pi : ℂ) ^ ((1 - (n : ℂ)) / 2) *
    (Complex.Gamma α)⁻¹

/-- Definitional unfolding of `besselLargeArgConst`. -/
theorem besselLargeArgConst_def (α : ℂ) (n : ℕ) :
    besselLargeArgConst α n =
      (2 : ℂ) ^ ((1 - (n : ℂ) - 2 * α) / 2) * (Real.pi : ℂ) ^ ((1 - (n : ℂ)) / 2) *
        (Complex.Gamma α)⁻¹ := by rfl

/-- Evaluation formula for `besselLargeArgConst`. -/
@[simp, grind =]
theorem besselLargeArgConst_apply (α : ℂ) (n : ℕ) :
    besselLargeArgConst α n =
      (2 : ℂ) ^ ((1 - (n : ℂ) - 2 * α) / 2) * (Real.pi : ℂ) ^ ((1 - (n : ℂ)) / 2) *
        (Complex.Gamma α)⁻¹ := by rfl

/-- Nonvanishing of `besselLargeArgConst α n` for `0 < α.re`. -/
theorem besselLargeArgConst_ne_zero {α : ℂ} (hα : 0 < α.re) (n : ℕ) :
    besselLargeArgConst α n ≠ 0 := by
  rw [besselLargeArgConst_def]
  exact mul_ne_zero
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))))
    (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos hα))

/-- Large-argument asymptotic for complex-order `macdonaldK`: for every `ν : ℂ` and `β : ℂ`
with `0 < β.re`, `(2 * β * r / π)^{1/2} * exp(β * r) * macdonaldK ν (β * r) → 1` as `r → ∞`. -/
theorem tendsto_cpow_half_mul_cexp_mul_macdonaldK (ν : ℂ) {β : ℂ} (hβ : 0 < β.re) :
    Tendsto (fun r : ℝ ↦ ((2 * β * (r : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 : ℂ)) *
        Complex.exp (β * (r : ℂ)) * macdonaldK ν (β * (r : ℂ))) atTop (𝓝 1) := by
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hβ
  let a : ℝ := β.re / 2
  have ha : 0 < a := half_pos hβ
  let M : ℝ := Real.exp (|ν.re| ^ 2 / (4 * a))
  let bound : ℝ → ℝ := fun u ↦ M * Real.exp (-a * (u - |ν.re| / (2 * a)) ^ 2)
  have hb_int : IntegrableOn bound (Ioi 0) :=
    ((integrable_exp_neg_mul_sq ha).comp_sub_right (|ν.re| / (2 * a))).const_mul M |>.integrableOn
  let F : ℝ → ℝ → ℂ := fun r u ↦
    Complex.exp (-β * (r : ℂ) * ((Real.cosh (u / Real.sqrt r) - 1 : ℝ) : ℂ)) *
      Complex.cosh (ν * ((u / Real.sqrt r : ℝ) : ℂ))
  have hF_meas : ∀ᶠ r in atTop, AEStronglyMeasurable (F r) (volume.restrict (Ioi 0)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with _ _
    exact (by fun_prop : Continuous _).aestronglyMeasurable.restrict
  have hF_bound : ∀ᶠ r in atTop, ∀ᵐ u ∂(volume.restrict (Ioi 0)), ‖F r u‖ ≤ bound u := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hsr : 1 ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt hr1
    have hsq : u ^ 2 / 2 ≤ r * (Real.cosh (u / Real.sqrt r) - 1) := by
      have h1 : 1 + (u / Real.sqrt r) ^ 2 / 2 ≤ Real.cosh (u / Real.sqrt r) := by
        linarith [(cosh_sub_quad_bounds' (u / Real.sqrt r)).1]
      have h2 : r * ((u / Real.sqrt r) ^ 2 / 2) = u ^ 2 / 2 := by
        rw [div_pow, Real.sq_sqrt (by linarith)]; field_simp [(by linarith : (0 : ℝ) < r).ne']
      nlinarith [show (0 : ℝ) ≤ r by linarith]
    have hcos_le : ‖Complex.cosh (ν * ((u / Real.sqrt r : ℝ) : ℂ))‖ ≤ Real.exp (|ν.re| * u) := by
      refine (norm_complex_cosh_le' _).trans ((cosh_le_exp_abs' _).trans (Real.exp_le_exp.mpr ?_))
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_mul,
        abs_div, abs_of_pos hu, abs_of_pos (lt_of_lt_of_le zero_lt_one hsr)]
      rw [mul_div_assoc']
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hu.le) (inv_le_one_of_one_le₀ hsr)
    have hre_arg : (-β * (r : ℂ) * ((Real.cosh (u / Real.sqrt r) - 1 : ℝ) : ℂ)).re =
        -β.re * (r * (Real.cosh (u / Real.sqrt r) - 1)) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_re,
        Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
    dsimp only [F, bound]
    rw [norm_mul, Complex.norm_exp, hre_arg]
    calc Real.exp (-β.re * (r * (Real.cosh (u / Real.sqrt r) - 1))) *
          ‖Complex.cosh (ν * ((u / Real.sqrt r : ℝ) : ℂ))‖
        ≤ Real.exp (-a * u ^ 2) * Real.exp (|ν.re| * u) :=
          mul_le_mul (Real.exp_le_exp.mpr (by dsimp [a]; nlinarith)) hcos_le
            (norm_nonneg _) (Real.exp_pos _).le
      _ = M * Real.exp (-a * (u - |ν.re| / (2 * a)) ^ 2) := by
          dsimp only [M]; rw [← Real.exp_add, ← Real.exp_add]; congr 1
          field_simp [ha.ne']; ring
  have hF_lim : ∀ᵐ u ∂(volume.restrict (Ioi 0)),
      Tendsto (fun r : ℝ ↦ F r u) atTop (𝓝 (Complex.exp (-β * (u : ℂ) ^ 2 / 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun x ↦
        (Real.sqrt_eq_rpow x).symm
    have hcosh_lim : Tendsto (fun r : ℝ ↦ Complex.cosh (ν * ((u / Real.sqrt r : ℝ) : ℂ))) atTop
        (𝓝 1) := by
      have hdiv : Tendsto (fun r : ℝ ↦ ν * ((u / Real.sqrt r : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero] using
          ((Complex.continuous_ofReal.tendsto 0).comp
            (tendsto_const_nhds.div_atTop hsqrt_top)).const_mul ν
      simpa only [Function.comp_def, Complex.cosh_zero] using
        (Complex.continuous_cosh.tendsto 0).comp hdiv
    have harg_lim : Tendsto (fun r : ℝ ↦ r * (Real.cosh (u / Real.sqrt r) - 1)) atTop
        (𝓝 (u ^ 2 / 2)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using tendsto_inv_atTop_zero.const_mul (u ^ 4 * Real.cosh 1)))
      filter_upwards [eventually_ge_atTop (max 1 (u ^ 2))] with r hr
      have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
      have hus : |u / Real.sqrt r| ≤ |1| := by
        rw [abs_of_nonneg (div_nonneg hu.le (Real.sqrt_nonneg r)), abs_one,
          div_le_one (Real.sqrt_pos.mpr hr_pos)]
        simpa [Real.sqrt_sq hu.le] using Real.sqrt_le_sqrt ((le_max_right _ _).trans hr)
      have hqb := cosh_sub_quad_bounds' (u / Real.sqrt r)
      have hdiff : r * (Real.cosh (u / Real.sqrt r) - 1) - u ^ 2 / 2 =
          r * (Real.cosh (u / Real.sqrt r) - 1 - (u / Real.sqrt r) ^ 2 / 2) := by
        rw [div_pow, Real.sq_sqrt hr_pos.le]; field_simp [hr_pos.ne']
      rw [Real.norm_eq_abs, hdiff, abs_of_nonneg (mul_nonneg hr_pos.le hqb.1)]
      calc r * (Real.cosh (u / Real.sqrt r) - 1 - (u / Real.sqrt r) ^ 2 / 2)
          ≤ r * ((u / Real.sqrt r) ^ 4 * Real.cosh 1) :=
            mul_le_mul_of_nonneg_left (hqb.2.trans (mul_le_mul_of_nonneg_left
              (Real.cosh_le_cosh.mpr hus) (by positivity))) hr_pos.le
        _ = (u ^ 4 * Real.cosh 1) * r⁻¹ := by
            rw [div_pow, show (Real.sqrt r) ^ 4 = ((Real.sqrt r) ^ 2) ^ 2 by ring,
              Real.sq_sqrt hr_pos.le]; field_simp [hr_pos.ne']
    have hexp_lim : Tendsto
        (fun r : ℝ ↦ Complex.exp (-β * ((r * (Real.cosh (u / Real.sqrt r) - 1) : ℝ) : ℂ)))
        atTop (𝓝 (Complex.exp (-β * (u : ℂ) ^ 2 / 2))) := by
      have hmul : Tendsto (fun r : ℝ ↦ -β * ((r * (Real.cosh (u / Real.sqrt r) - 1) : ℝ) : ℂ))
          atTop (𝓝 (-β * (u : ℂ) ^ 2 / 2)) := by
        have h1 := ((Complex.continuous_ofReal.tendsto (u ^ 2 / 2)).comp harg_lim).const_mul (-β)
        exact h1.trans_eq (by congr 1; push_cast; ring)
      exact ((Complex.continuous_exp.tendsto _).comp hmul).congr (fun _ ↦ rfl)
    have hprod := hexp_lim.mul hcosh_lim
    rw [mul_one] at hprod
    refine hprod.congr' (Eventually.of_forall fun r ↦ ?_)
    dsimp only [F]
    rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, ← mul_assoc]
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hb_int hF_lim
  have hgauss : ∫ u in Ioi (0 : ℝ), Complex.exp (-β * (u : ℂ) ^ 2 / 2) =
      ((Real.pi : ℂ) / (2 * β)) ^ (1 / 2 : ℂ) := by
    have h0 := integral_gaussian_complex_Ioi (b := β / 2) (by simpa using half_pos hβ)
    have hrew : (∫ u in Ioi (0 : ℝ), Complex.exp (-β * (u : ℂ) ^ 2 / 2)) =
        ∫ u in Ioi (0 : ℝ), Complex.exp (-(β / 2) * (u : ℂ) ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by congr 1; ring
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h4h : ((4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    have hhalf : ((2 * (Real.pi : ℂ) / β) ^ (1 / 2 : ℂ)) / 2 =
        ((Real.pi : ℂ) / (2 * β)) ^ (1 / 2 : ℂ) := by
      rw [show 2 * (Real.pi : ℂ) / β = (Real.pi : ℂ) / (2 * β) * ((4 : ℝ) : ℂ) by
          push_cast; field_simp [hβ0]; ring,
        mul_cpow_ofReal_pos' (div_ne_zero hpi_ne (mul_ne_zero two_ne_zero hβ0)) (by norm_num),
        h4h]; ring
    rw [hrew, h0, show (Real.pi : ℂ) / (β / 2) = 2 * (Real.pi : ℂ) / β by field_simp [hβ0], hhalf]
  have hprod_one : ((2 * β / (Real.pi : ℂ)) ^ (1 / 2 : ℂ)) *
      ((Real.pi : ℂ) / (2 * β)) ^ (1 / 2 : ℂ) = 1 := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hw_slit : 2 * β / (Real.pi : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left
      rw [show 2 * β / (Real.pi : ℂ) = ((2 / Real.pi : ℝ) : ℂ) * β by push_cast; ring]
      simpa using mul_pos (div_pos zero_lt_two Real.pi_pos) hβ
    rw [show (Real.pi : ℂ) / (2 * β) = (2 * β / (Real.pi : ℂ))⁻¹ by field_simp [hβ0, hpi_ne],
      Complex.inv_cpow_eq_ite, ite_eq_right (Complex.slitPlane_arg_ne_pi hw_slit),
      ← Complex.cpow_neg, ← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hw_slit),
      add_neg_cancel, Complex.cpow_zero]
  have hscaled := hdct.const_mul ((2 * β / (Real.pi : ℂ)) ^ (1 / 2 : ℂ))
  rw [hgauss, hprod_one] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r (hr : 0 < r)
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have h2βπ : 2 * β / (Real.pi : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hβ0) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hsub : Real.sqrt r • ∫ t in Ioi (0 : ℝ),
      Complex.exp (-β * (r : ℂ) * ((Real.cosh t - 1 : ℝ) : ℂ)) * Complex.cosh (ν * (t : ℂ)) =
      ∫ u in Ioi (0 : ℝ), F r u := by
    have h1 := integral_comp_mul_right_Ioi' (fun t : ℝ ↦
      Complex.exp (-β * (r : ℂ) * ((Real.cosh t - 1 : ℝ) : ℂ)) * Complex.cosh (ν * (t : ℂ)))
      0 (inv_pos.mpr hsr)
    rw [zero_mul] at h1
    have h2 := congrArg ((Real.sqrt r) • ·) h1
    rw [smul_smul, mul_inv_cancel₀ hsr.ne', one_smul] at h2
    exact h2.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      simp only [F, div_eq_mul_inv])
  have hfac : Complex.exp (β * (r : ℂ)) * macdonaldK ν (β * (r : ℂ)) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-β * (r : ℂ) * ((Real.cosh t - 1 : ℝ) : ℂ)) *
        Complex.cosh (ν * (t : ℂ)) := by
    rw [macdonaldK_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hpow_split : (2 * β * (r : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 : ℂ) =
      ((2 * β / (Real.pi : ℂ)) ^ (1 / 2 : ℂ)) * (Real.sqrt r : ℂ) := by
    rw [show 2 * β * (r : ℂ) / (Real.pi : ℂ) = (2 * β / (Real.pi : ℂ)) * (r : ℂ) by ring,
      mul_cpow_ofReal_pos' h2βπ hr, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hr.le, ← Real.sqrt_eq_rpow]
  rw [← hsub, Complex.real_smul, ← hfac, hpow_split]; ring

/-- Large-argument asymptotics of `besselPotentialKernel` along `Filter.comap norm atTop`. -/
theorem besselPotentialKernel_largeArg_tendsto {n : ℕ} (_hn : 1 ≤ n) {α z : ℂ}
    (hα : 0 < α.re) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦
        besselPotentialKernel n α z x /
          (besselLargeArgConst α n * (‖x‖ : ℂ) ^ ((2 * α - (n : ℂ) - 1) / 2) *
            (-z) ^ (((n : ℂ) - 2 * α - 1) / 4) *
            Complex.exp (-(-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))))
      (Filter.comap norm atTop) (𝓝 1) := by
  have hslit : -z ∈ Complex.slitPlane := (neg_mem_slitPlane_iff z).mpr hz
  have hz_ne : -z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hβ : 0 < ((-z) ^ (1 / 2 : ℂ)).re := re_cpow_half_neg_pos hz
  have hβ_ne : (-z) ^ (1 / 2 : ℂ) ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_re] at hβ; exact lt_irrefl _ hβ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlim := (tendsto_cpow_half_mul_cexp_mul_macdonaldK ((n : ℂ) / 2 - α) hβ).comp
    (tendsto_comap : Tendsto (norm : EuclideanSpace ℝ (Fin n) → ℝ) (Filter.comap norm atTop) atTop)
  refine hlim.congr' ?_
  filter_upwards [eventually_comap.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr _ hx ↦
    hx ▸ hr)] with x (hx : 0 < ‖x‖)
  have hx_ne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have harg_ne : 2 * (-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ) / (Real.pi : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hβ_ne) hx_ne) hpi
  have hcpow_split :
      (2 * (-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ) / (Real.pi : ℂ)) ^ (-(1 / 2 : ℂ)) =
        (-z) ^ (-(1 / 4 : ℂ)) * (2 : ℂ) ^ (-(1 / 2 : ℂ)) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
          (‖x‖ : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [show 2 * (-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ) / (Real.pi : ℂ) =
        (-z) ^ (1 / 2 : ℂ) * ((2 * ‖x‖ / Real.pi : ℝ) : ℂ) by push_cast; ring,
      mul_cpow_ofReal_pos' hβ_ne (div_pos (mul_pos zero_lt_two hx) Real.pi_pos),
      cpow_half_cpow' hslit, show (1 / 2 : ℂ) * -(1 / 2 : ℂ) = -(1 / 4 : ℂ) by ring]
    have hr_split : (((2 * ‖x‖ / Real.pi : ℝ) : ℂ)) ^ (-(1 / 2 : ℂ)) =
        (2 : ℂ) ^ (-(1 / 2 : ℂ)) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [show (2 * ‖x‖ / Real.pi : ℝ) = (2 * Real.pi⁻¹) * ‖x‖ by ring, Complex.ofReal_mul,
        mul_cpow_ofReal_pos' (Complex.ofReal_ne_zero.mpr (mul_pos two_pos
          (inv_pos.mpr Real.pi_pos)).ne') hx, Complex.ofReal_mul,
        mul_cpow_ofReal_pos' (Complex.ofReal_ne_zero.mpr two_ne_zero) (inv_pos.mpr Real.pi_pos),
        Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.inv_cpow_eq_ite,
        ite_eq_right (Complex.slitPlane_arg_ne_pi (Complex.ofReal_mem_slitPlane.mpr Real.pi_pos)),
        ← Complex.cpow_neg]
      simp only [neg_neg]
    rw [hr_split]; ring
  have h2_comb : (2 : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (1 - α) * (2 : ℂ) ^ (-(1 / 2 : ℂ)) =
      (2 : ℂ) ^ ((1 - (n : ℂ) - 2 * α) / 2) := by
    rw [← Complex.cpow_add _ _ two_ne_zero, ← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring
  have hpi_comb : (Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) =
      (Real.pi : ℂ) ^ ((1 - (n : ℂ)) / 2) := by
    rw [← Complex.cpow_add _ _ hpi]; congr 1; ring
  have hz_comb : (-z) ^ (((n : ℂ) - 2 * α) / 4) * (-z) ^ (-(1 / 4 : ℂ)) =
      (-z) ^ (((n : ℂ) - 2 * α - 1) / 4) := by
    rw [← Complex.cpow_add _ _ hz_ne]; congr 1; ring
  have hx_comb : (‖x‖ : ℂ) ^ (α - (n : ℂ) / 2) * (‖x‖ : ℂ) ^ (-(1 / 2 : ℂ)) =
      (‖x‖ : ℂ) ^ ((2 * α - (n : ℂ) - 1) / 2) := by
    rw [← Complex.cpow_add _ _ hx_ne]; congr 1; ring
  have hden_ne : besselLargeArgConst α n * (‖x‖ : ℂ) ^ ((2 * α - (n : ℂ) - 1) / 2) *
      (-z) ^ (((n : ℂ) - 2 * α - 1) / 4) * Complex.exp (-(-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (besselLargeArgConst_ne_zero hα n)
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hx_ne)))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hz_ne))) (Complex.exp_ne_zero _)
  have hpow_inv : (2 * (-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 : ℂ) *
      (2 * (-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ) / (Real.pi : ℂ)) ^ (-(1 / 2 : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ harg_ne, add_neg_cancel, Complex.cpow_zero]
  have hexp1 : Complex.exp ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)) *
      Complex.exp (-(-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)) = 1 := by
    rw [← Complex.exp_add, show (-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ) +
      -(-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ) = 0 by ring, Complex.exp_zero]
  dsimp only [Function.comp_apply]
  rw [besselPotentialKernel_def, besselLargeArgConst_def]
  rw [besselLargeArgConst_def] at hden_ne
  let P : ℂ := (2 * (-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 : ℂ) *
    Complex.exp ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))
  let Q : ℂ := (2 * (-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ) / (Real.pi : ℂ)) ^ (-(1 / 2 : ℂ)) *
    Complex.exp (-(-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))
  have hPQ : P * Q = 1 := by
    calc P * Q = ((2 * (-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 : ℂ) *
          (2 * (-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ) / (Real.pi : ℂ)) ^ (-(1 / 2 : ℂ))) *
          (Complex.exp ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)) *
          Complex.exp (-(-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))) := by dsimp [P, Q]; ring
      _ = 1 := by rw [hpow_inv, hexp1, mul_one]
  have hnum :
      (((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (2 : ℂ) ^ (1 - α) *
          (Complex.Gamma α)⁻¹ * (-z) ^ (((n : ℂ) - 2 * α) / 4) *
          (‖x‖ : ℂ) ^ (α - (n : ℂ) / 2) *
          macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)) =
        (P * macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))) *
          ((2 : ℂ) ^ ((1 - (n : ℂ) - 2 * α) / 2) * (Real.pi : ℂ) ^ ((1 - (n : ℂ)) / 2) *
            (Complex.Gamma α)⁻¹ * (‖x‖ : ℂ) ^ ((2 * α - (n : ℂ) - 1) / 2) *
            (-z) ^ (((n : ℂ) - 2 * α - 1) / 4) *
            Complex.exp (-(-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))) := by
    rw [two_mul_pi_rpow_split n, ← h2_comb, ← hpi_comb, ← hz_comb, ← hx_comb]
    calc (2 : ℂ) ^ (-(n : ℂ) / 2) * (Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (1 - α) *
          (Complex.Gamma α)⁻¹ * (-z) ^ (((n : ℂ) - 2 * α) / 4) *
          (‖x‖ : ℂ) ^ (α - (n : ℂ) / 2) *
          macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))
        = (P * Q) * ((2 : ℂ) ^ (-(n : ℂ) / 2) * (Real.pi : ℂ) ^ (-(n : ℂ) / 2) *
            (2 : ℂ) ^ (1 - α) * (Complex.Gamma α)⁻¹ * (-z) ^ (((n : ℂ) - 2 * α) / 4) *
            (‖x‖ : ℂ) ^ (α - (n : ℂ) / 2) *
            macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))) := by
          rw [hPQ, one_mul]
      _ = _ := by dsimp only [P, Q]; rw [hcpow_split]; ring
  rw [hnum, mul_div_cancel_right₀ _ hden_ne]

/-- Large-argument asymptotics along `cocompact (EuclideanSpace ℝ (Fin n))` for `1 ≤ n`. -/
theorem besselPotentialKernel_largeArg_tendsto_cocompact {n : ℕ} (hn : 1 ≤ n) {α z : ℂ}
    (hα : 0 < α.re) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦
        besselPotentialKernel n α z x /
          (besselLargeArgConst α n * (‖x‖ : ℂ) ^ ((2 * α - (n : ℂ) - 1) / 2) *
            (-z) ^ (((n : ℂ) - 2 * α - 1) / 4) *
            Complex.exp (-(-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))))
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 1) :=
  (besselPotentialKernel_largeArg_tendsto hn hα hz).mono_left tendsto_norm_cocompact_atTop.le_comap

end LargeArg

/-! ### 2. Small-Argument Asymptotics `(2.19)`–`(2.20)` and `α = n / 2` Counterexample -/

section SmallArg

/-- Repaired small-argument asymptotic constant `C_{α,n}` for the three regimes
`α.re < n / 2`, `α = n / 2`, and `n / 2 < α.re`. -/
def besselSmallArgConst (α : ℂ) (n : ℕ) : ℂ :=
  if α.re < (n : ℝ) / 2 then
    (Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (-2 * α) * (Complex.Gamma α)⁻¹ *
      Complex.Gamma ((n : ℂ) / 2 - α)
  else if α = (n : ℂ) / 2 then
    -(Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (1 - (n : ℂ)) *
      (Complex.Gamma ((n : ℂ) / 2))⁻¹
  else
    (Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (-(n : ℂ)) * (Complex.Gamma α)⁻¹ *
      Complex.Gamma (α - (n : ℂ) / 2)

/-- Definitional unfolding of `besselSmallArgConst`. -/
theorem besselSmallArgConst_def (α : ℂ) (n : ℕ) :
    besselSmallArgConst α n =
      if α.re < (n : ℝ) / 2 then
        (Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (-2 * α) * (Complex.Gamma α)⁻¹ *
          Complex.Gamma ((n : ℂ) / 2 - α)
      else if α = (n : ℂ) / 2 then
        -(Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (1 - (n : ℂ)) *
          (Complex.Gamma ((n : ℂ) / 2))⁻¹
      else
        (Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (-(n : ℂ)) * (Complex.Gamma α)⁻¹ *
          Complex.Gamma (α - (n : ℂ) / 2) := by rfl

/-- Evaluation formula for `besselSmallArgConst`. -/
@[simp, grind =]
theorem besselSmallArgConst_apply (α : ℂ) (n : ℕ) :
    besselSmallArgConst α n =
      if α.re < (n : ℝ) / 2 then
        (Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (-2 * α) * (Complex.Gamma α)⁻¹ *
          Complex.Gamma ((n : ℂ) / 2 - α)
      else if α = (n : ℂ) / 2 then
        -(Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (1 - (n : ℂ)) *
          (Complex.Gamma ((n : ℂ) / 2))⁻¹
      else
        (Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (-(n : ℂ)) * (Complex.Gamma α)⁻¹ *
          Complex.Gamma (α - (n : ℂ) / 2) := by rfl

/-- Identification of `besselSmallArgConst α n` with `(rieszGamma α n)⁻¹` when `α.re < n / 2`. -/
theorem besselSmallArgConst_eq_rieszGamma_inv {α : ℂ} {n : ℕ} (hαn : α.re < (n : ℝ) / 2) :
    besselSmallArgConst α n = (rieszGamma α n)⁻¹ := by
  rw [besselSmallArgConst_def]; split_ifs
  rw [rieszGamma_def, inv_div, div_eq_mul_inv (Complex.Gamma ((n : ℂ) / 2 - α)), mul_inv, mul_inv,
    ← Complex.cpow_neg (Real.pi : ℂ) ((n : ℂ) / 2), ← Complex.cpow_neg (2 : ℂ) (2 * α),
    neg_div, neg_mul]
  ring

/-- Value of `besselSmallArgConst` at `α = n / 2`. -/
theorem besselSmallArgConst_half (n : ℕ) :
    besselSmallArgConst ((n : ℂ) / 2) n =
      -(Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (1 - (n : ℂ)) *
        (Complex.Gamma ((n : ℂ) / 2))⁻¹ := by
  rw [besselSmallArgConst_def]; split_ifs with h1 <;> simp_all

/-- Value of `besselSmallArgConst` when `n / 2 < α.re`. -/
theorem besselSmallArgConst_of_re_gt {α : ℂ} {n : ℕ} (hαn : (n : ℝ) / 2 < α.re) :
    besselSmallArgConst α n =
      (Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (-(n : ℂ)) * (Complex.Gamma α)⁻¹ *
        Complex.Gamma (α - (n : ℂ) / 2) := by
  rw [besselSmallArgConst_def]; split_ifs with h1 h2
  · linarith
  · simp [h2] at hαn
  · rfl

private lemma integrable_cexp_neg_mul_cosh_mul_cexp_Ioi (ν : ℂ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.exp (ν * (t : ℂ)))
      (Ioi 0) := by
  refine ((Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν.re hζ).const_mul 2).mono'
    ((by fun_prop : Continuous _).aestronglyMeasurable.restrict) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp,
    show (-ζ * (Real.cosh t : ℂ)).re = -ζ.re * Real.cosh t by simp,
    show (ν * (t : ℂ)).re = ν.re * t by simp]
  have hexp : Real.exp (ν.re * t) ≤ 2 * Real.cosh (ν.re * t) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(ν.re * t))]
  nlinarith [Real.exp_pos (-ζ.re * Real.cosh t)]

private lemma macdonaldK_split_exp (ν : ℂ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    macdonaldK ν ζ =
      ((1 / 2 : ℂ) * ∫ t in Ioi (0 : ℝ),
        Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.exp (ν * (t : ℂ))) +
      ((1 / 2 : ℂ) * ∫ t in Ioi (0 : ℝ),
        Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.exp (-ν * (t : ℂ))) := by
  rw [← mul_add, ← integral_add (integrable_cexp_neg_mul_cosh_mul_cexp_Ioi ν hζ)
    (integrable_cexp_neg_mul_cosh_mul_cexp_Ioi (-ν) hζ), ← integral_const_mul, macdonaldK_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Complex.cosh]; field_simp

private lemma macdonaldK_pos_exp_subst (ν β : ℂ) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) ^ ν * ((1 / 2 : ℂ) * ∫ t in Ioi (0 : ℝ),
        Complex.exp (-(β * (r : ℂ)) * (Real.cosh t : ℂ)) * Complex.exp (ν * (t : ℂ))) =
      (2 : ℂ) ^ (ν - 1) * ∫ u in Ioi (0 : ℝ), (Ioi (r / 2)).indicator
        (fun u ↦ Complex.exp (-β * (u : ℂ) - β * ((r ^ 2 / (4 * u) : ℝ) : ℂ)) *
          (u : ℂ) ^ (ν - 1)) u := by
  have hr2 : 0 < r / 2 := half_pos hr
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let h : ℝ → ℂ := fun u ↦
    Complex.exp (-β * (u : ℂ) - β * ((r ^ 2 / (4 * u) : ℝ) : ℂ)) * (u : ℂ) ^ (ν - 1)
  have hsub1 : ∫ t in Ioi (0 : ℝ),
        (Real.exp t : ℝ) • (((r / 2 : ℝ) : ℂ) * h ((r / 2) * Real.exp t)) =
      ∫ y in Ioi (1 : ℝ), ((r / 2 : ℝ) : ℂ) * h ((r / 2) * y) := by
    simpa [Real.exp_zero] using
      (integral_comp_exp_Ioi (fun y : ℝ ↦ ((r / 2 : ℝ) : ℂ) * h ((r / 2) * y)) 0)
  have hsub2 : ((r / 2 : ℝ) : ℂ) * ∫ y in Ioi (1 : ℝ), h ((r / 2) * y) =
      ∫ u in Ioi (r / 2), h u := by
    have hmul := integral_comp_mul_left_Ioi' h 1 hr2
    rwa [mul_one, Complex.real_smul] at hmul
  have hcomb : (2 : ℂ) ^ (ν - 1) * ∫ u in Ioi (r / 2), h u =
      (r : ℂ) ^ ν * ((1 / 2 : ℂ) * ∫ t in Ioi (0 : ℝ),
        Complex.exp (-(β * (r : ℂ)) * (Real.cosh t : ℂ)) * Complex.exp (ν * (t : ℂ))) := by
    rw [← hsub2, ← integral_const_mul ((r / 2 : ℝ) : ℂ), ← hsub1,
      ← integral_const_mul ((2 : ℂ) ^ (ν - 1)), ← mul_assoc ((r : ℂ) ^ ν),
      ← integral_const_mul (((r : ℂ) ^ ν) * (1 / 2 : ℂ))]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hep : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
    have hpow_u : (((r / 2) * Real.exp t : ℝ) : ℂ) ^ (ν - 1) =
        ((r / 2 : ℝ) : ℂ) ^ (ν - 1) * (Complex.exp (ν * (t : ℂ)) * (Real.exp t : ℂ)⁻¹) := by
      rw [Complex.ofReal_mul, ofReal_mul_cpow' hr2 hep, Complex.cpow_sub _ _ hep,
        Complex.cpow_one, Complex.cpow_def_of_ne_zero hep,
        ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, mul_comm (t : ℂ) ν,
        div_eq_mul_inv (Complex.exp (ν * (t : ℂ)))]
    have h2r : (2 : ℂ) ^ (ν - 1) * ((r / 2 : ℝ) : ℂ) * ((r / 2 : ℝ) : ℂ) ^ (ν - 1) =
        (r : ℂ) ^ ν * (1 / 2 : ℂ) := by
      have hr2_eq : ((r / 2 : ℝ) : ℂ) = (r : ℂ) * ((2⁻¹ : ℝ) : ℂ) := by push_cast; ring
      have hr2_pow : ((r / 2 : ℝ) : ℂ) ^ (ν - 1) = (r : ℂ) ^ (ν - 1) * (2 : ℂ) ^ (1 - ν) := by
        rw [hr2_eq, mul_cpow_ofReal_pos' hrC (by norm_num : (0 : ℝ) < 2⁻¹)]
        congr 1
        rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite, ite_eq_right (Complex.slitPlane_arg_ne_pi
          (Complex.ofReal_mem_slitPlane.mpr zero_lt_two)), ← Complex.cpow_neg]
        simp only [Complex.ofReal_ofNat]; congr 1; ring
      have h2p : (2 : ℂ) ^ (ν - 1) * (2 : ℂ) ^ (1 - ν) = 1 := by
        rw [← Complex.cpow_add _ _ two_ne_zero]; simp
      have hrp : (r : ℂ) * (r : ℂ) ^ (ν - 1) = (r : ℂ) ^ ν := by
        conv_rhs => rw [show ν = 1 + (ν - 1) by ring, Complex.cpow_add _ _ hrC, Complex.cpow_one]
      rw [hr2_pow, hr2_eq]
      calc _ = ((2 : ℂ) ^ (ν - 1) * (2 : ℂ) ^ (1 - ν)) * ((r : ℂ) * (r : ℂ) ^ (ν - 1)) *
            ((2⁻¹ : ℝ) : ℂ) := by ring
        _ = (r : ℂ) ^ ν * (1 / 2 : ℂ) := by rw [h2p, hrp, one_mul]; push_cast; norm_num
    have harg : -β * (((r / 2) * Real.exp t : ℝ) : ℂ) -
          β * ((r ^ 2 / (4 * ((r / 2) * Real.exp t)) : ℝ) : ℂ) =
        -(β * (r : ℂ)) * (Real.cosh t : ℂ) := by
      rw [Real.cosh_eq, Real.exp_neg]; push_cast
      field_simp [(Real.exp_pos t).ne', hr.ne']; ring
    dsimp only [h]; rw [Complex.real_smul, harg, hpow_u]
    calc _ = ((2 : ℂ) ^ (ν - 1) * ((r / 2 : ℝ) : ℂ) * ((r / 2 : ℝ) : ℂ) ^ (ν - 1)) *
          ((Real.exp t : ℂ) * (Real.exp t : ℂ)⁻¹) *
          (Complex.exp (-(β * (r : ℂ)) * (Real.cosh t : ℂ)) * Complex.exp (ν * (t : ℂ))) := by ring
      _ = _ := by rw [h2r, mul_inv_cancel₀ hep, mul_one]
  rw [← hcomb]; congr 1
  rw [setIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi hr2.le)]

/-- Small-argument asymptotic for complex-order `macdonaldK` with `0 < ν.re` and `0 < β.re`:
`r^ν * macdonaldK ν (β * r) → 2^(ν - 1) * Γ(ν) * β^(-ν)` as `r → 0⁺`. -/
theorem tendsto_cpow_mul_macdonaldK_nhdsGT_zero {ν β : ℂ} (hν : 0 < ν.re) (hβ : 0 < β.re) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) ^ ν * macdonaldK ν (β * (r : ℂ))) (𝓝[>] 0)
      (𝓝 ((2 : ℂ) ^ (ν - 1) * Complex.Gamma ν * β ^ (-ν))) := by
  have hneg_tail : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ ν * ((1 / 2 : ℂ) * ∫ t in Ioi (0 : ℝ),
        Complex.exp (-(β * (r : ℂ)) * (Real.cosh t : ℂ)) * Complex.exp (-ν * (t : ℂ))))
      (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun r : ℝ ↦ r ^ ν.re * (1 / (2 * ν.re))) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ r ^ ν.re) :=
        continuous_id.rpow_const fun _ ↦ Or.inr hν.le
      simpa [Real.zero_rpow hν.ne'] using ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const _
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hpow)
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hζ : 0 < (β * (r : ℂ)).re := by simpa using mul_pos hβ hr
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr, norm_mul,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
    calc (1 / 2 : ℝ) * ‖∫ t in Ioi (0 : ℝ), Complex.exp (-(β * (r : ℂ)) * (Real.cosh t : ℂ)) *
            Complex.exp (-ν * (t : ℂ))‖
        ≤ (1 / 2 : ℝ) * ∫ t in Ioi (0 : ℝ), ‖Complex.exp (-(β * (r : ℂ)) * (Real.cosh t : ℂ)) *
            Complex.exp (-ν * (t : ℂ))‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ (1 / 2 : ℝ) * ∫ t in Ioi (0 : ℝ), Real.exp (-ν.re * t) := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
            (integrable_cexp_neg_mul_cosh_mul_cexp_Ioi (-ν) hζ).norm
            (integrableOn_exp_neg_mul_Ioi' hν) measurableSet_Ioi fun t _ ↦ ?_) (by positivity)
          rw [norm_mul, Complex.norm_exp, Complex.norm_exp,
            show (-(β * (r : ℂ)) * (Real.cosh t : ℂ)).re = -(β.re * r * Real.cosh t) by simp,
            show (-ν * (t : ℂ)).re = -ν.re * t by simp]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (mul_nonneg (mul_nonneg hβ.le hr.le) (Real.cosh_pos t).le)))
      _ = 1 / (2 * ν.re) := by rw [integral_exp_neg_mul_Ioi' hν]; ring
  let bound : ℝ → ℝ := fun u ↦ Real.exp (-β.re * u) * u ^ (ν.re - 1)
  have hb_int : IntegrableOn bound (Ioi 0) := integrableOn_exp_neg_mul_rpow_Ioi' hν hβ
  let G : ℝ → ℝ → ℂ := fun r u ↦ (Ioi (r / 2)).indicator
    (fun u ↦ Complex.exp (-β * (u : ℂ) - β * ((r ^ 2 / (4 * u) : ℝ) : ℂ)) * (u : ℂ) ^ (ν - 1)) u
  have hG_meas : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G r) (volume.restrict (Ioi 0)) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine ((aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr ?_).restrict
    refine ContinuousOn.aestronglyMeasurable (fun u (hu : u ∈ Ioi (r / 2)) ↦ ?_) measurableSet_Ioi
    have hu0 : 0 < u := lt_trans (half_pos hr) hu
    exact ((Complex.continuous_exp.continuousAt.comp
      ((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).sub
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
            (mul_pos (by norm_num) hu0).ne'))))).mul
      (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Complex.ofReal_mem_slitPlane.mpr hu0))).continuousWithinAt
  have hG_bound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂(volume.restrict (Ioi 0)), ‖G r u‖ ≤ bound u := by
    filter_upwards [self_mem_nhdsWithin] with r _
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    dsimp only [G]
    by_cases hur : u ∈ Ioi (r / 2)
    · rw [indicator_of_mem hur, norm_mul, Complex.norm_exp,
        Complex.norm_cpow_eq_rpow_re_of_pos hu,
        show (-β * (u : ℂ) - β * ((r ^ 2 / (4 * u) : ℝ) : ℂ)).re =
          -β.re * u - β.re * (r ^ 2 / (4 * u)) by
          rw [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero]]
      simp only [Complex.sub_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by linarith [show 0 ≤ β.re * (r ^ 2 / (4 * u)) by positivity]))
        (Real.rpow_nonneg hu.le _)
    · rw [indicator_of_notMem hur, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _)
  have hG_lim : ∀ᵐ u ∂(volume.restrict (Ioi 0)),
      Tendsto (fun r : ℝ ↦ G r u) (𝓝[>] 0)
        (𝓝 ((u : ℂ) ^ (ν - 1) * Complex.exp (-β * (u : ℂ)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hexp_lim : Tendsto
        (fun r : ℝ ↦ Complex.exp (-β * (u : ℂ) - β * ((r ^ 2 / (4 * u) : ℝ) : ℂ)) *
          (u : ℂ) ^ (ν - 1)) (𝓝[>] 0) (𝓝 ((u : ℂ) ^ (ν - 1) * Complex.exp (-β * (u : ℂ)))) := by
      have hc : Continuous (fun r : ℝ ↦
          Complex.exp (-β * (u : ℂ) - β * ((r ^ 2 / (4 * u) : ℝ) : ℂ)) * (u : ℂ) ^ (ν - 1)) := by
        fun_prop
      exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq (by
        simp [mul_comm])
    refine hexp_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (mul_pos two_pos hu)] with r hr
    dsimp only [G]
    rw [indicator_of_mem (by rw [mem_Ioi]; linarith [hr.2] : u ∈ Ioi (r / 2))]
  have hdct := (tendsto_integral_filter_of_dominated_convergence bound hG_meas hG_bound hb_int
    hG_lim).const_mul ((2 : ℂ) ^ (ν - 1))
  rw [Complex.integral_Ioi_cpow_mul_exp_neg_mul hν hβ,
    show (2 : ℂ) ^ (ν - 1) * (β ^ (-ν) * Complex.Gamma ν) =
      (2 : ℂ) ^ (ν - 1) * Complex.Gamma ν * β ^ (-ν) by ring] at hdct
  have hpos_main := hdct.congr' (by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact (macdonaldK_pos_exp_subst ν β hr).symm)
  have hsum := hpos_main.add hneg_tail
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hζ : 0 < (β * (r : ℂ)).re := by simpa using mul_pos hβ hr
  rw [macdonaldK_split_exp ν hζ, mul_add]

private lemma norm_cexp_neg_sub_one_le {w : ℂ} (hw : 0 ≤ w.re) :
    ‖Complex.exp (-w) - 1‖ ≤ ‖w‖ := by
  have hftc : Complex.exp (-w) - 1 = ∫ s in (0 : ℝ)..1, (-w) * Complex.exp (-(s : ℂ) * w) := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * w))
          ((-w) * Complex.exp (-(s : ℂ) * w)) s := by
      intro s _
      have harg : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) * w) (-w) s := by
        simpa using ((hasDerivAt_id s).ofReal_comp.neg.mul_const w)
      exact (harg.cexp).congr_deriv (by ring)
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)).symm
  rw [hftc]
  have hcont : Continuous (fun s : ℝ ↦ ‖(-w) * Complex.exp (-(s : ℂ) * w)‖) := by fun_prop
  calc ‖∫ s in (0 : ℝ)..1, (-w) * Complex.exp (-(s : ℂ) * w)‖
      ≤ ∫ s in (0 : ℝ)..1, ‖(-w) * Complex.exp (-(s : ℂ) * w)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, ‖w‖ := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        refine setIntegral_mono_on
          (hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s hs ↦ ?_
        rw [norm_mul, norm_neg, Complex.norm_exp, show (-(s : ℂ) * w).re = -s * w.re by simp]
        exact mul_le_of_le_one_right (norm_nonneg w) (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))
    _ = ‖w‖ := by simp

private lemma norm_macdonaldK_zero_add_log_r_le {β : ℂ} (hβ : 0 < β.re)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ‖macdonaldK 0 (β * (r : ℂ)) - ((-Real.log r : ℝ) : ℂ)‖ ≤ ‖β‖ + 2 / β.re := by
  set T : ℝ := -Real.log r
  have hT_nn : 0 ≤ T := neg_nonneg.mpr (Real.log_nonpos hr0.le hr1)
  have hint' : IntegrableOn (fun t : ℝ ↦ Complex.exp (-β * (r : ℂ) * (Real.cosh t : ℂ))) (Ioi 0) :=
    (integrableOn_macdonaldK' 0 (by simpa using mul_pos hβ hr0 : 0 < (β * (r : ℂ)).re)).congr_fun
      (fun t _ ↦ by simp [mul_assoc]) measurableSet_Ioi
  have hint1 := hint'.mono_set Ioc_subset_Ioi_self (s := Ioc 0 T)
  have hint2 := hint'.mono_set (Ioi_subset_Ioi hT_nn)
  have hsplit : macdonaldK 0 (β * (r : ℂ)) =
      (∫ t in Ioc (0 : ℝ) T, Complex.exp (-β * (r : ℂ) * (Real.cosh t : ℂ))) +
        ∫ t in Ioi T, Complex.exp (-β * (r : ℂ) * (Real.cosh t : ℂ)) := by
    rw [macdonaldK_def, ← Ioc_union_Ioi_eq_Ioi hT_nn]
    simp only [zero_mul, Complex.cosh_zero, mul_one]
    rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint1.congr_fun (fun t _ ↦ by simp [mul_assoc]) measurableSet_Ioc)
      (hint2.congr_fun (fun t _ ↦ by simp [mul_assoc]) measurableSet_Ioi)]
    congr 1 <;> refine setIntegral_congr_fun
      (by first | exact measurableSet_Ioc | exact measurableSet_Ioi) fun t _ ↦ by simp [mul_assoc]
  have hT_eq : ((T : ℝ) : ℂ) = ∫ _ in Ioc (0 : ℝ) T, (1 : ℂ) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hT_nn, Complex.real_smul, mul_one]
  have hb1 : ‖(∫ t in Ioc (0 : ℝ) T, Complex.exp (-β * (r : ℂ) * (Real.cosh t : ℂ))) - (T : ℂ)‖ ≤
      ‖β‖ := by
    rw [hT_eq, ← integral_sub hint1 (integrableOn_const (hs := measure_Ioc_lt_top.ne))]
    have heval : ∫ t in Ioc (0 : ℝ) T, ‖β‖ * r * Real.exp t = ‖β‖ * (1 - r) := by
      rw [← intervalIntegral.integral_of_le hT_nn, intervalIntegral.integral_const_mul,
        integral_exp, Real.exp_zero, Real.exp_neg, Real.exp_log hr0]; field_simp [hr0.ne']
    calc ‖∫ t in Ioc (0 : ℝ) T, (Complex.exp (-β * (r : ℂ) * (Real.cosh t : ℂ)) - 1)‖
        ≤ ∫ t in Ioc (0 : ℝ) T, ‖Complex.exp (-β * (r : ℂ) * (Real.cosh t : ℂ)) - 1‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc (0 : ℝ) T, ‖β‖ * r * Real.exp t := by
          refine setIntegral_mono_on
            (hint1.sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))).norm
            ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set
              Ioc_subset_Icc_self)
            measurableSet_Ioc fun t ht ↦ ?_
          have hw : 0 ≤ (β * (r : ℂ) * (Real.cosh t : ℂ)).re := by
            simpa using mul_nonneg (mul_nonneg hβ.le hr0.le) (Real.cosh_pos t).le
          calc ‖Complex.exp (-β * (r : ℂ) * (Real.cosh t : ℂ)) - 1‖
              = ‖Complex.exp (-(β * (r : ℂ) * (Real.cosh t : ℂ))) - 1‖ := by congr 3; ring
            _ ≤ ‖β * (r : ℂ) * (Real.cosh t : ℂ)‖ := norm_cexp_neg_sub_one_le hw
            _ = ‖β‖ * r * Real.cosh t := by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg (Real.cosh_pos t).le]
            _ ≤ ‖β‖ * r * Real.exp t := mul_le_mul_of_nonneg_left
                (by simpa [abs_of_pos ht.1] using cosh_le_exp_abs' t) (by positivity)
      _ = ‖β‖ * (1 - r) := heval
      _ ≤ ‖β‖ := mul_le_of_le_one_right (norm_nonneg β) (by linarith)
  have hb2 : ‖∫ t in Ioi T, Complex.exp (-β * (r : ℂ) * (Real.cosh t : ℂ))‖ ≤ 2 / β.re := by
    let g : ℝ → ℝ := fun t ↦ Real.exp (-(β.re / 2) * (t - T))
    have hg_int : IntegrableOn g (Ioi T) := by
      have h : IntegrableOn (fun t : ℝ ↦ Real.exp ((β.re / 2) * T) * Real.exp (-(β.re / 2) * t))
          (Ioi T) := ((integrableOn_exp_neg_mul_Ioi' (half_pos hβ)).mono_set
        (Ioi_subset_Ioi hT_nn)).const_mul _
      exact h.congr_fun (fun t _ ↦ by dsimp [g]; rw [← Real.exp_add]; congr 1; ring)
        measurableSet_Ioi
    have hg_eval : ∫ t in Ioi T, g t = 2 / β.re := by
      let F : ℝ → ℝ := fun t ↦ -(2 / β.re) * Real.exp (-(β.re / 2) * (t - T))
      have hFd : ∀ t ∈ Ici T, HasDerivAt F (g t) t := fun t _ ↦ by
        have hc := ((hasDerivAt_id t).sub_const T).const_mul (-(β.re / 2))
        exact (hc.exp.const_mul (-(2 / β.re))).congr_deriv (by
          dsimp [g]; field_simp [hβ.ne'])
      have hFtop : Tendsto F atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(β.re / 2) * t)) atTop (𝓝 0) := by
          simpa only [neg_mul, Function.comp_def, id_eq] using Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hβ)))
        have h2 := h1.const_mul (-(2 / β.re) * Real.exp ((β.re / 2) * T))
        rw [mul_zero] at h2
        exact h2.congr fun t ↦ by dsimp [F]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hFd hg_int hFtop
      have hF0 : 0 - F T = 2 / β.re := by simp [F]
      exact hftc.trans hF0
    calc ‖∫ t in Ioi T, Complex.exp (-β * (r : ℂ) * (Real.cosh t : ℂ))‖
        ≤ ∫ t in Ioi T, ‖Complex.exp (-β * (r : ℂ) * (Real.cosh t : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi T, g t := by
          refine setIntegral_mono_on hint2.norm hg_int measurableSet_Ioi fun t _ ↦ ?_
          have hre : (-β * (r : ℂ) * (Real.cosh t : ℂ)).re = -(β.re * r * Real.cosh t) := by
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
              Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
              sub_zero]; ring
          have hcosh : Real.exp t / 2 ≤ Real.cosh t := by
            rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
          have hrt : t - T ≤ r * Real.exp t := by
            have h1 : t - T ≤ Real.exp (t - T) := by linarith [Real.add_one_le_exp (t - T)]
            have h2 : Real.exp (t - T) = r * Real.exp t := by
              rw [Real.exp_sub, show Real.exp T = r⁻¹ by rw [Real.exp_neg, Real.exp_log hr0]]
              field_simp [hr0.ne']
            linarith
          rw [Complex.norm_exp, hre]
          exact Real.exp_le_exp.mpr (by
            nlinarith [mul_le_mul_of_nonneg_left hcosh (mul_nonneg hβ.le hr0.le),
              mul_le_mul_of_nonneg_left hrt (half_pos hβ).le])
      _ = 2 / β.re := hg_eval
  rw [hsplit, show ((∫ t in Ioc (0 : ℝ) T, Complex.exp (-β * (r : ℂ) * (Real.cosh t : ℂ))) +
        ∫ t in Ioi T, Complex.exp (-β * (r : ℂ) * (Real.cosh t : ℂ))) - (T : ℂ) =
      ((∫ t in Ioc (0 : ℝ) T, Complex.exp (-β * (r : ℂ) * (Real.cosh t : ℂ))) - (T : ℂ)) +
        ∫ t in Ioi T, Complex.exp (-β * (r : ℂ) * (Real.cosh t : ℂ)) by ring]
  exact (norm_add_le _ _).trans (add_le_add hb1 hb2)

/-- Logarithmic small-argument bound for `macdonaldK 0`:
`macdonaldK 0 (β * r) + Complex.log (β * r) =O[𝓝[>] 0] 1` for `0 < β.re`. -/
theorem isBigO_macdonaldK_zero_add_log_nhdsGT_zero {β : ℂ} (hβ : 0 < β.re) :
    (fun r : ℝ ↦ macdonaldK 0 (β * (r : ℂ)) + Complex.log (β * (r : ℂ))) =O[𝓝[>] 0]
      (1 : ℝ → ℂ) := by
  refine IsBigO.of_bound (‖β‖ + 2 / β.re + ‖Complex.log β‖) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hβ
  rw [Pi.one_apply, norm_one, mul_one,
    Complex.log_mul_ofReal r hr.1 β hβ0,
    show macdonaldK 0 (β * (r : ℂ)) + ((Real.log r : ℂ) + Complex.log β) =
      (macdonaldK 0 (β * (r : ℂ)) - ((-Real.log r : ℝ) : ℂ)) + Complex.log β by
      push_cast; ring]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_macdonaldK_zero_add_log_r_le hβ hr.1 hr.2) le_rfl)

/-- Exact small-argument ratio limit for `macdonaldK 0`:
`macdonaldK 0 (β * r) / (-Complex.log (β * r)) → 1` as `r → 0⁺` for `0 < β.re`. -/
theorem tendsto_macdonaldK_zero_div_neg_log_nhdsGT_zero {β : ℂ} (hβ : 0 < β.re) :
    Tendsto (fun r : ℝ ↦ macdonaldK 0 (β * (r : ℂ)) / (-Complex.log (β * (r : ℂ))))
      (𝓝[>] 0) (𝓝 1) := by
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hβ
  have hnorm_log : Tendsto (fun r : ℝ ↦ ‖-Complex.log (β * (r : ℂ))‖) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [self_mem_nhdsWithin,
      Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot (-B - Real.log ‖β‖)] with r hr hlt
    have hre_eq : (-Complex.log (β * (r : ℂ))).re = -(Real.log ‖β‖ + Real.log r) := by
      rw [Complex.neg_re, Complex.log_re, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le, Real.log_mul (norm_ne_zero_iff.mpr hβ0) hr.ne']
    linarith [Complex.re_le_norm (-Complex.log (β * (r : ℂ)))]
  have hinv_zero : Tendsto (fun r : ℝ ↦ (-Complex.log (β * (r : ℂ)))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Function.comp_def, norm_inv] using tendsto_inv_atTop_zero.comp hnorm_log)
  have hratio_zero : Tendsto (fun r : ℝ ↦
      (macdonaldK 0 (β * (r : ℂ)) + Complex.log (β * (r : ℂ))) *
        (-Complex.log (β * (r : ℂ)))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨C, hC⟩ := (isBigO_macdonaldK_zero_add_log_nhdsGT_zero hβ).bound
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [norm_inv, norm_neg, norm_zero, mul_zero] using hinv_zero.norm.const_mul C))
    filter_upwards [hC] with r hr
    rw [Pi.one_apply, norm_one, mul_one] at hr
    rw [norm_mul, norm_inv, norm_neg]
    exact mul_le_mul_of_nonneg_right hr (inv_nonneg.mpr (norm_nonneg _))
  have hlim := (tendsto_const_nhds (x := (1 : ℂ))).add hratio_zero
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hnorm_log.eventually_gt_atTop (0 : ℝ)] with r hr
  have hne : Complex.log (β * (r : ℂ)) ≠ 0 := neg_ne_zero.mp (norm_pos_iff.mp hr)
  field_simp [hne]; ring

/-- Purely imaginary order bound for `macdonaldK`:
`‖macdonaldK (-(I * y)) ζ‖ ≤ ‖ζ‖ / (|y| * ζ.re)` for `y ≠ 0` and `0 < ζ.re`. -/
theorem norm_macdonaldK_pure_imag_le {y : ℝ} (hy : y ≠ 0) {ζ : ℂ} (hζ : 0 < ζ.re) :
    ‖macdonaldK (-(Complex.I * (y : ℂ))) ζ‖ ≤ ‖ζ‖ / (|y| * ζ.re) := by
  have hcos_eq : ∀ t : ℝ, Complex.cosh (-(Complex.I * (y : ℂ)) * (t : ℂ)) =
      (Real.cos (y * t) : ℂ) := fun t ↦ by
    rw [neg_mul, Complex.cosh_neg, show (Complex.I * (y : ℂ)) * (t : ℂ) =
      ((y * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.cosh_mul_I, Complex.ofReal_cos]
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-ζ * (Real.cosh t : ℂ)) * ((Real.sin (y * t) / y : ℝ) : ℂ)
  let g' : ℝ → ℂ := fun t ↦
    -ζ * (Real.sinh t : ℂ) * Complex.exp (-ζ * (Real.cosh t : ℂ)) *
      ((Real.sin (y * t) / y : ℝ) : ℂ) +
    Complex.exp (-ζ * (Real.cosh t : ℂ)) * (Real.cos (y * t) : ℂ)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (g' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ Complex.exp (-ζ * (Real.cosh u : ℂ)))
        (-ζ * (Real.sinh t : ℂ) * Complex.exp (-ζ * (Real.cosh t : ℂ))) t := by
      have hc : HasDerivAt (fun u : ℝ ↦ -ζ * (Real.cosh u : ℂ)) (-ζ * (Real.sinh t : ℂ)) t := by
        simpa using ((Real.hasDerivAt_cosh t).ofReal_comp.const_mul (-ζ)).congr_deriv (by
          rw [Complex.ofReal_sinh]; ring)
      exact hc.cexp.congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ ((Real.sin (y * u) / y : ℝ) : ℂ))
        (Real.cos (y * t) : ℂ) t := by
      have hs := ((Real.hasDerivAt_sin (y * t)).comp t ((hasDerivAt_id t).const_mul y)).div_const y
      exact (hs.congr_deriv (by simp [hy])).ofReal_comp
    exact h1.mul h2
  have hint_sinh : IntegrableOn (fun t : ℝ ↦ Real.sinh t * Real.exp (-ζ.re * Real.cosh t))
      (Ioi 0) := by
    refine (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 1 hζ).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hle : Real.sinh t ≤ Real.cosh t := by
      rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-t)]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sinh_pos_iff.mpr ht).le (Real.exp_pos _).le),
      mul_comm, one_mul]
    exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  have hnorm_ibp_le : ∀ t : ℝ, 0 < t →
      ‖ζ * (Real.sinh t : ℂ) * Complex.exp (-ζ * (Real.cosh t : ℂ)) *
          ((Real.sin (y * t) / y : ℝ) : ℂ)‖ ≤
        (‖ζ‖ / |y|) * (Real.sinh t * Real.exp (-ζ.re * Real.cosh t)) := fun t ht ↦ by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sinh_pos_iff.mpr ht).le, Complex.norm_exp,
      show (-ζ * (Real.cosh t : ℂ)).re = -ζ.re * Real.cosh t by simp, Real.norm_eq_abs, abs_div]
    calc ‖ζ‖ * Real.sinh t * Real.exp (-ζ.re * Real.cosh t) * (|Real.sin (y * t)| / |y|)
        ≤ ‖ζ‖ * Real.sinh t * Real.exp (-ζ.re * Real.cosh t) * (1 / |y|) := by
          gcongr; exact Real.abs_sin_le_one _
      _ = (‖ζ‖ / |y|) * (Real.sinh t * Real.exp (-ζ.re * Real.cosh t)) := by ring
  have hint_ibp : IntegrableOn (fun t : ℝ ↦ -ζ * (Real.sinh t : ℂ) *
      Complex.exp (-ζ * (Real.cosh t : ℂ)) * ((Real.sin (y * t) / y : ℝ) : ℂ)) (Ioi 0) :=
    (hint_sinh.const_mul (‖ζ‖ / |y|)).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable.restrict
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          simpa only [neg_mul, norm_neg] using hnorm_ibp_le t ht)
  have hint_cos : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-ζ * (Real.cosh t : ℂ)) * (Real.cos (y * t) : ℂ)) (Ioi 0) :=
    (integrableOn_macdonaldK' (-(Complex.I * (y : ℂ))) hζ).congr_fun
      (fun t _ ↦ by dsimp only; rw [hcos_eq]) measurableSet_Ioi
  have hexp_decay : Tendsto (fun t : ℝ ↦ Real.exp (-(ζ.re / 2) * t)) atTop (𝓝 0) := by
    simpa only [neg_mul, Function.comp_def, id_eq] using Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hζ)))
  have hexp_cosh : ∀ t : ℝ, 0 ≤ t → Real.exp (-ζ.re * Real.cosh t) ≤ Real.exp (-(ζ.re / 2) * t) :=
    fun t ht ↦ Real.exp_le_exp.mpr (by
      have hct : t / 2 ≤ Real.cosh t := by
        rw [Real.cosh_eq]; linarith [Real.add_one_le_exp t, Real.exp_pos (-t)]
      nlinarith)
  have htop : Tendsto g atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using hexp_decay.const_mul |y|⁻¹))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [g]
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_div,
      show (-ζ * (Real.cosh t : ℂ)).re = -ζ.re * Real.cosh t by simp]
    calc Real.exp (-ζ.re * Real.cosh t) * (|Real.sin (y * t)| / |y|)
        ≤ Real.exp (-(ζ.re / 2) * t) * (1 / |y|) :=
          mul_le_mul (hexp_cosh t ht) (div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
            (abs_nonneg _)) (by positivity) (Real.exp_pos _).le
      _ = |y|⁻¹ * Real.exp (-(ζ.re / 2) * t) := by ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint_ibp.add hint_cos) htop
  rw [show g 0 = 0 by simp [g], sub_zero, integral_add hint_ibp hint_cos] at hftc
  have hK_eq : macdonaldK (-(Complex.I * (y : ℂ))) ζ =
      ∫ t in Ioi (0 : ℝ), ζ * (Real.sinh t : ℂ) * Complex.exp (-ζ * (Real.cosh t : ℂ)) *
        ((Real.sin (y * t) / y : ℝ) : ℂ) := by
    have hK_cos : macdonaldK (-(Complex.I * (y : ℂ))) ζ =
        ∫ t in Ioi (0 : ℝ), Complex.exp (-ζ * (Real.cosh t : ℂ)) * (Real.cos (y * t) : ℂ) := by
      rw [macdonaldK_def]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [hcos_eq]
    have hneg_eq : ∫ t in Ioi (0 : ℝ), -ζ * (Real.sinh t : ℂ) *
          Complex.exp (-ζ * (Real.cosh t : ℂ)) * ((Real.sin (y * t) / y : ℝ) : ℂ) =
        -(∫ t in Ioi (0 : ℝ), ζ * (Real.sinh t : ℂ) * Complex.exp (-ζ * (Real.cosh t : ℂ)) *
          ((Real.sin (y * t) / y : ℝ) : ℂ)) := by
      rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [hK_cos]; linear_combination hftc - hneg_eq
  have hint_exp_sinh : ∫ t in Ioi (0 : ℝ), Real.sinh t * Real.exp (-ζ.re * Real.cosh t) =
      Real.exp (-ζ.re) / ζ.re := by
    let F : ℝ → ℝ := fun t ↦ -Real.exp (-ζ.re * Real.cosh t) / ζ.re
    have hF_deriv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt F (Real.sinh t * Real.exp (-ζ.re * Real.cosh t)) t := fun t _ ↦
      (((Real.hasDerivAt_cosh t).const_mul (-ζ.re)).exp.neg.div_const ζ.re).congr_deriv
        (by field_simp [hζ.ne'])
    have hF_top : Tendsto F atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [mul_zero] using hexp_decay.const_mul ζ.re⁻¹))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos hζ,
        div_eq_mul_inv, mul_comm _ ζ.re⁻¹]
      exact mul_le_mul_of_nonneg_left (hexp_cosh t ht) (inv_pos.mpr hζ).le
    exact (integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint_sinh hF_top).trans
      (by simp [F, Real.cosh_zero, neg_div])
  rw [hK_eq]
  have hint_pos_ibp : IntegrableOn (fun t : ℝ ↦ ζ * (Real.sinh t : ℂ) *
      Complex.exp (-ζ * (Real.cosh t : ℂ)) * ((Real.sin (y * t) / y : ℝ) : ℂ)) (Ioi 0) :=
    (hint_ibp.neg).congr_fun (fun t _ ↦ by
      simp only [Pi.neg_apply, neg_mul, neg_neg]) measurableSet_Ioi
  calc ‖∫ t in Ioi (0 : ℝ), ζ * (Real.sinh t : ℂ) * Complex.exp (-ζ * (Real.cosh t : ℂ)) *
          ((Real.sin (y * t) / y : ℝ) : ℂ)‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖ζ * (Real.sinh t : ℂ) * Complex.exp (-ζ * (Real.cosh t : ℂ)) *
          ((Real.sin (y * t) / y : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), (‖ζ‖ / |y|) * (Real.sinh t * Real.exp (-ζ.re * Real.cosh t)) :=
        setIntegral_mono_on hint_pos_ibp.norm (hint_sinh.const_mul (‖ζ‖ / |y|))
          measurableSet_Ioi fun t ht ↦ hnorm_ibp_le t ht
    _ = (‖ζ‖ / |y|) * (Real.exp (-ζ.re) / ζ.re) := by rw [integral_const_mul, hint_exp_sinh]
    _ ≤ (‖ζ‖ / |y|) * (1 / ζ.re) := by
        gcongr; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hζ.le)
    _ = ‖ζ‖ / (|y| * ζ.re) := by ring

private lemma tendsto_norm_nhds_ne_zero (n : ℕ) :
    Tendsto (norm : EuclideanSpace ℝ (Fin n) → ℝ) (𝓝[≠] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_norm.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp))
    (eventually_nhdsWithin_of_forall fun _ hx ↦ norm_pos_iff.mpr hx)

/-- Small-argument asymptotics of `besselPotentialKernel` for `0 < α.re < n / 2`:
`‖x‖^(n - 2α) * besselPotentialKernel n α z x → besselSmallArgConst α n` as `x → 0`, `x ≠ 0`. -/
theorem besselPotentialKernel_smallArg_re_lt {n : ℕ} (_hn : 1 ≤ n) {α z : ℂ}
    (_hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦
        (‖x‖ : ℂ) ^ ((n : ℂ) - 2 * α) * besselPotentialKernel n α z x)
      (𝓝[≠] 0) (𝓝 (besselSmallArgConst α n)) := by
  have hslit : -z ∈ Complex.slitPlane := (neg_mem_slitPlane_iff z).mpr hz
  have hβ : 0 < ((-z) ^ (1 / 2 : ℂ)).re := re_cpow_half_neg_pos hz
  have hν : 0 < ((n : ℂ) / 2 - α).re := by simp; linarith
  let A : ℂ := ((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) * (2 : ℂ) ^ (1 - α) *
    (Complex.Gamma α)⁻¹ * (-z) ^ (((n : ℂ) - 2 * α) / 4)
  have hA_lim := ((tendsto_cpow_mul_macdonaldK_nhdsGT_zero hν hβ).comp
    (tendsto_norm_nhds_ne_zero n)).const_mul A
  have hconst_eq : A * ((2 : ℂ) ^ ((n : ℂ) / 2 - α - 1) * Complex.Gamma ((n : ℂ) / 2 - α) *
      ((-z) ^ (1 / 2 : ℂ)) ^ (-((n : ℂ) / 2 - α))) = besselSmallArgConst α n := by
    have hz_pow : (-z) ^ (((n : ℂ) - 2 * α) / 4) *
        ((-z) ^ (1 / 2 : ℂ)) ^ (-((n : ℂ) / 2 - α)) = 1 := by
      rw [cpow_half_cpow' hslit, ← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hslit),
        show ((n : ℂ) - 2 * α) / 4 + 1 / 2 * -((n : ℂ) / 2 - α) = 0 by ring, Complex.cpow_zero]
    have h2_comb : (2 : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (1 - α) *
        (2 : ℂ) ^ ((n : ℂ) / 2 - α - 1) = (2 : ℂ) ^ (-2 * α) := by
      rw [← Complex.cpow_add _ _ two_ne_zero, ← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring
    rw [besselSmallArgConst_def]; split_ifs
    dsimp only [A]; rw [two_mul_pi_rpow_split n]
    calc _ = ((2 : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (1 - α) * (2 : ℂ) ^ ((n : ℂ) / 2 - α - 1)) *
          (Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (Complex.Gamma α)⁻¹ * Complex.Gamma ((n : ℂ) / 2 - α) *
          ((-z) ^ (((n : ℂ) - 2 * α) / 4) * ((-z) ^ (1 / 2 : ℂ)) ^ (-((n : ℂ) / 2 - α))) := by ring
      _ = _ := by rw [h2_comb, hz_pow, mul_one]; ring
  rw [hconst_eq] at hA_lim
  refine hA_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  have hx_ne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  have hpow_x : (‖x‖ : ℂ) ^ ((n : ℂ) - 2 * α) * (‖x‖ : ℂ) ^ (α - (n : ℂ) / 2) =
      (‖x‖ : ℂ) ^ ((n : ℂ) / 2 - α) := by
    rw [← Complex.cpow_add _ _ hx_ne]; congr 1; ring
  dsimp only [Function.comp_apply, A]; rw [besselPotentialKernel_def, ← hpow_x]; ring

/-- Small-argument asymptotics of `besselPotentialKernel` at `α = n / 2` (repaired constant):
`besselPotentialKernel n (n / 2) z x / (besselSmallArgConst (n / 2) n * log ((-z)^{1/2} * ‖x‖)) → 1`
as `x → 0`, `x ≠ 0`. -/
theorem besselPotentialKernel_smallArg_eq {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦
        besselPotentialKernel n ((n : ℂ) / 2) z x /
          (besselSmallArgConst ((n : ℂ) / 2) n *
            Complex.log ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))))
      (𝓝[≠] 0) (𝓝 1) := by
  have hβ : 0 < ((-z) ^ (1 / 2 : ℂ)).re := re_cpow_half_neg_pos hz
  have hlim := (tendsto_macdonaldK_zero_div_neg_log_nhdsGT_zero hβ).comp
    (tendsto_norm_nhds_ne_zero n)
  have h2_comb : (2 : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (1 - (n : ℂ) / 2) =
      (2 : ℂ) ^ (1 - (n : ℂ)) := by
    rw [← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring
  have hpref : (((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (2 : ℂ) ^ (1 - (n : ℂ) / 2) *
      (Complex.Gamma ((n : ℂ) / 2))⁻¹ = -besselSmallArgConst ((n : ℂ) / 2) n := by
    rw [besselSmallArgConst_half, two_mul_pi_rpow_split n]
    calc _ = (Real.pi : ℂ) ^ (-(n : ℂ) / 2) *
          ((2 : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (1 - (n : ℂ) / 2)) *
          (Complex.Gamma ((n : ℂ) / 2))⁻¹ := by ring
      _ = _ := by rw [h2_comb]; ring
  have hB_ne : besselSmallArgConst ((n : ℂ) / 2) n ≠ 0 := by
    rw [besselSmallArgConst_half]
    have hre : 0 < ((n : ℂ) / 2).re := by
      simpa using half_pos (by exact_mod_cast hn : (0 : ℝ) < n)
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)))
      (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos hre))
  refine hlim.congr' (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [besselPotentialKernel_def, show (n : ℂ) / 2 - (n : ℂ) / 2 = 0 by ring,
    show ((n : ℂ) - 2 * ((n : ℂ) / 2)) / 4 = 0 by ring, Complex.cpow_zero, Complex.cpow_zero,
    mul_one, mul_one, hpref]
  field_simp [hB_ne]

/-- Uniform boundedness of `besselPotentialKernel` when `α.re = n / 2` and `α.im ≠ 0`. -/
theorem norm_besselPotentialKernel_le_of_re_eq_im_ne {n : ℕ} {α z : ℂ}
    (hαn : α.re = (n : ℝ) / 2) (him : α.im ≠ 0)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖besselPotentialKernel n α z x‖ ≤ C := by
  have hβ : 0 < ((-z) ^ (1 / 2 : ℂ)).re := re_cpow_half_neg_pos hz
  let A : ℝ := ‖(((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (2 : ℂ) ^ (1 - α) *
    (Complex.Gamma α)⁻¹ * (-z) ^ (((n : ℂ) - 2 * α) / 4)‖
  refine ⟨A * (‖(-z) ^ (1 / 2 : ℂ)‖ / (|α.im| * ((-z) ^ (1 / 2 : ℂ)).re)) + 1, by positivity,
    fun x hx ↦ ?_⟩
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_x : ‖(‖x‖ : ℂ) ^ (α - (n : ℂ) / 2)‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]; simp [hαn]
  have hord : (n : ℂ) / 2 - α = -(Complex.I * (α.im : ℂ)) := by apply Complex.ext <;> simp [hαn]
  have hK := norm_macdonaldK_pure_imag_le him (by simpa using mul_pos hβ hx0 :
    0 < ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)).re)
  rw [← hord] at hK
  have hK' : ‖macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))‖ ≤
      ‖(-z) ^ (1 / 2 : ℂ)‖ / (|α.im| * ((-z) ^ (1 / 2 : ℂ)).re) :=
    hK.trans_eq (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; field_simp [hx0.ne'])
  rw [besselPotentialKernel_def, norm_mul, norm_mul, hnorm_x, mul_one]
  exact (mul_le_mul_of_nonneg_left hK' (norm_nonneg _)).trans (by linarith)

/-- Small-argument boundedness of `besselPotentialKernel` for `α.re = n / 2` and `α.im ≠ 0`:
`besselPotentialKernel n α z =O[𝓝[≠] 0] 1`. -/
theorem besselPotentialKernel_smallArg_re_eq_im_ne {n : ℕ} {α z : ℂ}
    (hαn : α.re = (n : ℝ) / 2) (him : α.im ≠ 0)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    besselPotentialKernel n α z =O[𝓝[≠] 0] (1 : EuclideanSpace ℝ (Fin n) → ℂ) := by
  obtain ⟨C, _, hbd⟩ := norm_besselPotentialKernel_le_of_re_eq_im_ne hαn him hz
  exact IsBigO.of_bound C (eventually_nhdsWithin_of_forall fun x hx ↦ by simpa using hbd x hx)

/-- Small-argument limit of `besselPotentialKernel` for `n / 2 < α.re`:
`besselPotentialKernel n α z x → besselSmallArgConst α n * (-z)^((n - 2α)/2)` as `x → 0`. -/
theorem besselPotentialKernel_smallArg_re_gt {n : ℕ} (_hn : 1 ≤ n) {α z : ℂ}
    (hαn : (n : ℝ) / 2 < α.re) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ besselPotentialKernel n α z x)
      (𝓝[≠] 0) (𝓝 (besselSmallArgConst α n * (-z) ^ (((n : ℂ) - 2 * α) / 2))) := by
  have hslit : -z ∈ Complex.slitPlane := (neg_mem_slitPlane_iff z).mpr hz
  have hβ : 0 < ((-z) ^ (1 / 2 : ℂ)).re := re_cpow_half_neg_pos hz
  have hν : 0 < (α - (n : ℂ) / 2).re := by simp; linarith
  let A : ℂ := ((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) * (2 : ℂ) ^ (1 - α) *
    (Complex.Gamma α)⁻¹ * (-z) ^ (((n : ℂ) - 2 * α) / 4)
  have hA_lim := ((tendsto_cpow_mul_macdonaldK_nhdsGT_zero hν hβ).comp
    (tendsto_norm_nhds_ne_zero n)).const_mul A
  have hconst_eq : A * ((2 : ℂ) ^ (α - (n : ℂ) / 2 - 1) * Complex.Gamma (α - (n : ℂ) / 2) *
      ((-z) ^ (1 / 2 : ℂ)) ^ (-(α - (n : ℂ) / 2))) =
      besselSmallArgConst α n * (-z) ^ (((n : ℂ) - 2 * α) / 2) := by
    have hz_pow : (-z) ^ (((n : ℂ) - 2 * α) / 4) *
        ((-z) ^ (1 / 2 : ℂ)) ^ (-(α - (n : ℂ) / 2)) = (-z) ^ (((n : ℂ) - 2 * α) / 2) := by
      rw [cpow_half_cpow' hslit, ← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hslit)]
      congr 1; ring
    have h2_comb : (2 : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (1 - α) *
        (2 : ℂ) ^ (α - (n : ℂ) / 2 - 1) = (2 : ℂ) ^ (-(n : ℂ)) := by
      rw [← Complex.cpow_add _ _ two_ne_zero, ← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring
    rw [besselSmallArgConst_of_re_gt hαn]
    dsimp only [A]; rw [two_mul_pi_rpow_split n]
    calc _ = ((2 : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (1 - α) * (2 : ℂ) ^ (α - (n : ℂ) / 2 - 1)) *
          (Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (Complex.Gamma α)⁻¹ * Complex.Gamma (α - (n : ℂ) / 2) *
          ((-z) ^ (((n : ℂ) - 2 * α) / 4) * ((-z) ^ (1 / 2 : ℂ)) ^ (-(α - (n : ℂ) / 2))) := by ring
      _ = _ := by rw [h2_comb, hz_pow]; ring
  rw [hconst_eq] at hA_lim
  refine hA_lim.congr' (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply, A]
  rw [besselPotentialKernel_def, show (n : ℂ) / 2 - α = -(α - (n : ℂ) / 2) by ring,
    macdonaldK_neg_left]; ring

/-- Counterexample at `n = 6, α = 3, z = -1` showing that the printed small-argument constant at
`α = n / 2` gives limit `(Γ 3)⁻¹ ^ 2 = 1 / 4 ≠ 1` rather than `1`. -/
theorem besselPotentialKernel_ne_printed_smallArg_225 :
    let printedConst : ℂ :=
      -(Real.pi : ℂ) ^ (-(6 : ℂ) / 2) * (2 : ℂ) ^ (1 - (6 : ℂ)) * Complex.Gamma ((6 : ℂ) / 2)
    Tendsto (fun x : EuclideanSpace ℝ (Fin 6) ↦
        besselPotentialKernel 6 3 (-1) x / (printedConst * Complex.log (‖x‖ : ℂ)))
      (𝓝[≠] 0) (𝓝 ((Complex.Gamma 3)⁻¹ ^ 2)) ∧
      ((Complex.Gamma (3 : ℂ))⁻¹ ^ 2 = (1 / 4 : ℂ)) ∧
      ¬ Tendsto (fun x : EuclideanSpace ℝ (Fin 6) ↦
        besselPotentialKernel 6 3 (-1) x / (printedConst * Complex.log (‖x‖ : ℂ)))
      (𝓝[≠] 0) (𝓝 1) := by
  dsimp only
  have hG3 : Complex.Gamma (3 : ℂ) = 2 := by
    simp [Nat.factorial]
  have hsq : (Complex.Gamma (3 : ℂ))⁻¹ ^ 2 = (1 / 4 : ℂ) := by rw [hG3]; norm_num
  have htrue := besselPotentialKernel_smallArg_eq (n := 6) (by decide)
    (neg_ofReal_notMem_Ici one_pos)
  have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin 6) ↦
      besselPotentialKernel 6 3 (-1) x /
        ((-(Real.pi : ℂ) ^ (-(6 : ℂ) / 2) * (2 : ℂ) ^ (1 - (6 : ℂ)) * Complex.Gamma ((6 : ℂ) / 2)) *
          Complex.log (‖x‖ : ℂ)))
      (𝓝[≠] 0) (𝓝 ((Complex.Gamma 3)⁻¹ ^ 2)) := by
    have hc := htrue.const_mul ((Complex.Gamma (3 : ℂ))⁻¹ ^ 2)
    rw [mul_one] at hc
    refine hc.congr' (Eventually.of_forall fun x ↦ ?_)
    have hz1 : (- -((1 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = 1 := by norm_num
    have hpi : (Real.pi : ℂ) ^ (-(6 : ℂ) / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have h2 : (2 : ℂ) ^ (1 - (6 : ℂ)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
    have hG3' : Complex.Gamma (3 : ℂ) ≠ 0 := by rw [hG3]; exact two_ne_zero
    rw [hz1, one_mul, besselSmallArgConst_half]
    simp only [Nat.cast_ofNat]
    rw [show (6 : ℂ) / 2 = 3 by norm_num]
    field_simp [hpi, h2, hG3']; norm_num
  refine ⟨hlim, hsq, fun h1 ↦ ?_⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 6)) := nontrivial_euclideanSpace_of_pos (by decide)
  have : NeBot (𝓝[≠] (0 : EuclideanSpace ℝ (Fin 6))) := Module.punctured_nhds_neBot ℝ _ _
  have heq := tendsto_nhds_unique hlim h1
  rw [hsq] at heq; norm_num at heq

end SmallArg

end Papers.arxiv_2311_05095
end
